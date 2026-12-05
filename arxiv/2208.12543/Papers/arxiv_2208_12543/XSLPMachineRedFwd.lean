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

public import Papers.arxiv_2208_12543.XSLPMachineRedHelpers
public import Papers.arxiv_2208_12543.XSLPMachineRedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forward Correctness for Lemma `lem:regular-reduction`

Proves the forward direction of Lemma `lem:regular-reduction`: if `a ∈ A` for a regular AROSM `M`
with tree family `Tfam` and bounds `(f, d)`, then `redMap M enc κ Tfam f d a ∈ BinCSPTD`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity

private theorem orderedTree_sizeOf_child {cs : List OrderedTree} {i : ℕ} (hi : i < cs.length) :
    sizeOf cs[i] < sizeOf (OrderedTree.node cs) := by
  have hmem : sizeOf cs[i] < sizeOf cs := List.sizeOf_lt_of_mem (List.getElem_mem hi)
  simp only [OrderedTree.node.sizeOf_spec]
  omega

/-- Non-recursive per-child step for `redForward_univ`: given an internal universal subtree
`sub = .node cs` at `(pre, suf)` and a child index `i < cs.length`, constructs the intermediate
assignment `val_mid` on the `3 * K + 1` slots of child node `vi`, together with the post-existential
configuration `cEnd` and subtree `TEnd`. -/
private theorem redForward_child_mid {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {input : List Bool} {S B L K Alt : ℕ} (hK : 1 ≤ K)
    {T₀ : OrderedTree} (pre suf : List Bool) (cs : List OrderedTree)
    (hw : encOrderedTree T₀ = pre ++ encOrderedTreeAux (.node cs) ++ suf)
    (val₀ : ℕ → DomTuple) (c : M.Config input) (T : ForallCompTree M input c)
    (hcol : T.collectFromUnivBlock = cs)
    (hacc : T.Accepting) (hsupp : SupportedIn S c)
    (hcfg : encodeCfg M S c = (val₀ (redVId K pre.length 0)).cfg)
    (hstk : c.output.length = (val₀ (redVId K pre.length 0)).stackLen)
    (hval_v : (val₀ (redVId K pre.length 0)).IsValid
      (cfgCount (Fintype.card State) k input.length S) L (K * L) B Alt)
    (hsp : T.workingSpace ≤ S) (hst : T.stackSize ≤ K * L)
    (hnd : (val₀ (redVId K pre.length 0)).nE + T.nondeterminism ≤ K * L)
    (hco : (val₀ (redVId K pre.length 0)).nU + T.conondeterminism ≤ B)
    (halt : (val₀ (redVId K pre.length 0)).alt +
      T.alternationAux (domPolToOption (val₀ (redVId K pre.length 0)).pol) ≤ Alt)
    (hchunks : StackChunksOk (encOrderedTree T₀) K val₀ pre.length c.output)
    (hdom_anc : ∀ u1, redIsVertex (encOrderedTree T₀) K u1 = true →
      (u1 = redVId K pre.length 0 ∨ (redVNode K u1 = pre.length ∧ 1 ≤ redVSlot K u1) ∨
        dyckIsProperAnc (encOrderedTree T₀) (redVNode K u1) pre.length = true) →
      (val₀ u1).InRange (cfgCount (Fintype.card State) k input.length S) L (K * L) B Alt ∧
      redInDom M input.length S B (cfgCount (Fintype.card State) k input.length S)
        L (K * L) (K * L) Alt (encOrderedTree T₀) K u1
        (packDom (cfgCount (Fintype.card State) k input.length S) L (K * L) B Alt
          (val₀ u1)) = true)
    (i : ℕ) (hi : i < cs.length) :
    let vi := pre.length + 1 + ((cs.take i).flatMap encOrderedTreeAux).length
    ∃ (val_mid : ℕ → DomTuple) (cEnd : M.Config input) (TEnd : ForallCompTree M input cEnd),
      (∀ u, redVNode K u ≠ vi → val_mid u = val₀ u) ∧
      (∀ u, redVNode K u = vi →
        (val_mid u).IsValid (cfgCount (Fintype.card State) k input.length S) L (K * L) B Alt) ∧
      (∀ u, redIsVertex (encOrderedTree T₀) K u = true → redVNode K u = vi →
        redInDom M input.length S B (cfgCount (Fintype.card State) k input.length S)
          L (K * L) (K * L) Alt (encOrderedTree T₀) K u
          (packDom (cfgCount (Fintype.card State) k input.length S) L (K * L) B Alt
            (val_mid u)) = true) ∧
      (∀ u1 u2, redHasEdge (encOrderedTree T₀) K u1 u2 = true → redVNode K u2 = vi →
        redEdgeAllows M input S B (cfgCount (Fintype.card State) k input.length S)
          L (K * L) (K * L) Alt (encOrderedTree T₀) K u1 u2
          (packDom (cfgCount (Fintype.card State) k input.length S) L (K * L) B Alt (val_mid u1))
          (packDom (cfgCount (Fintype.card State) k input.length S) L (K * L) B Alt
            (val_mid u2)) = true) ∧
      StackChunksOk (encOrderedTree T₀) K val_mid vi cEnd.output ∧
      cs[i] = TEnd.collectFromExistBlock ∧
      (cEnd.state = none ∨ ∃ st, cEnd.state = some st ∧ M.kind st = .univ) ∧
      TEnd.Accepting ∧
      SupportedIn S cEnd ∧
      encodeCfg M S cEnd = (val_mid (redVId K vi 0)).cfg ∧
      cEnd.output.length = (val_mid (redVId K vi 0)).stackLen ∧
      TEnd.workingSpace ≤ S ∧
      TEnd.stackSize ≤ K * L ∧
      (val_mid (redVId K vi 0)).nE + TEnd.nondeterminism ≤ K * L ∧
      (val_mid (redVId K vi 0)).nU + TEnd.conondeterminism ≤ B ∧
      (val_mid (redVId K vi 0)).alt +
        TEnd.alternationAux (domPolToOption (val_mid (redVId K vi 0)).pol) ≤ Alt := by
      dsimp only
      set w := encOrderedTree T₀
      set Ncfg := cfgCount (Fintype.card State) k input.length S
      set qv := val₀ (redVId K pre.length 0)
      have hNpos : 0 < Ncfg := cfgCount_pos (Fintype.card State) k input.length S
      obtain ⟨hleafCnt, hchild_fwd⟩ := univBlock_forward M hK T hsupp hcfg hstk
        hval_v.1.2.2.2.2.2.2 hsp hco hst hnd halt
      rw [hcol] at hleafCnt
      let lo (j : ℕ) : ℕ := pre.length + 1 + ((cs.take j).flatMap encOrderedTreeAux).length
      have hi' : i < T.collectFromUnivBlock.length := by rw [hcol]; exact hi
      obtain ⟨c_i, T_i, qs, hcol_i, hsupp_i, hacc_i, hsp_i, hst_i, hnd_i, hco_i, halt_i,
        hcfg_i, hout_i, hqs_spec⟩ := hchild_fwd i hi'
      have hcol_cs : cs[i] = T_i.collectFromExistBlock := by
        have := hcol_i; simp only [hcol] at this; exact this
      have hTacc_i : T_i.Accepting := hacc_i hacc
      have hdet_i : 0 + T_i.detPrefixLen < Ncfg := by
        simpa using T_i.detPrefixLen_lt_cfgCount hsupp_i hsp_i
      set qK := qs ⟨K - 1, by omega⟩
      have hqK_valid := (hqs_spec ⟨K - 1, by omega⟩).2.1
      obtain ⟨cEnd, TEnd, a, alt1, pol1, ps, hpol1, hst_end, hcol_end, hacc_end, hsp_end,
        hst_end_eq, hnd_end, hco_end, halt_end, hchain⟩ :=
        extractExistBlock_of_forallCompTree T_i hsupp_i hsp_i 0 qK.alt qK.pol hdet_i
          hqK_valid.1.2.2.2.2.2.2
      have hTacc_end : TEnd.Accepting := hacc_end hTacc_i
      have haps_le : a + ps.length ≤ (2 * K + 1 - 1) * L := by
        have ha_le : a ≤ K * L := by omega
        have hps_le : ps.length ≤ K * L := by
          have h1 : cEnd.output.length = c_i.output.length + ps.length := by
            rw [hchain.output_eq, List.length_append]
          have h2 : cEnd.output.length ≤ TEnd.stackSize := by
            cases TEnd <;> simp [ForallCompTree.stackSize_leaf, ForallCompTree.stackSize_det,
              ForallCompTree.stackSize_exist, ForallCompTree.stackSize_univ]
          omega
        have hrew : (2 * K + 1 - 1) * L = K * L + K * L := by rw [Nat.add_sub_cancel]; ring
        omega
      obtain ⟨cs_e, as_e, alts_e, pols_e, pss_e, hcs0, hcsL, hal0, hpo0, halL, hpoL, hpols,
        hsum_a, hflat_ps, hseg⟩ :=
        hchain.split_chunks hNpos (2 * K + 1) (by omega) hqK_valid.1.2.2.2.2.2.2 haps_le
      have hqK_stk : c_i.output.length = qK.stackLen := by
        have htele_u : ∀ m (hm : m < K), (qs ⟨m, hm⟩).stackLen = qv.stackLen +
              ((List.ofFn fun j : Fin K => decPush (qs j).push).take (m + 1)).flatten.length := by
          intro m; induction m with
          | zero =>
            intro hm
            have h0 := (hqs_spec ⟨0, hm⟩).2.2
            simp only [↓reduceDIte] at h0
            rw [h0, List.take_succ_eq_append_getElem (by simp; omega), List.take_zero,
              List.nil_append, List.flatten_singleton, List.getElem_ofFn, decPush_length]
          | succ m ihm =>
            intro hm
            have hm' := (hqs_spec ⟨m + 1, hm⟩).2.2
            simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] at hm'
            rw [List.take_succ_eq_append_getElem (i := m + 1) (by simp; omega),
              List.flatten_append, List.flatten_singleton, List.length_append, List.getElem_ofFn,
              decPush_length, hm', ihm (by omega), Nat.add_assoc]
        have hlast := htele_u (K - 1) (by omega)
        have htake_all : (List.ofFn fun j : Fin K => decPush (qs j).push).take (K - 1 + 1) =
            List.ofFn fun j : Fin K => decPush (qs j).push :=
          List.take_of_length_le (by simp; omega)
        rw [htake_all] at hlast
        rw [hout_i, List.length_append, hstk]; exact hlast.symm
      let sumA (m : ℕ) : ℕ := ((List.range m).map fun t =>
        if h : t < 2 * K + 1 then as_e ⟨t, by omega⟩ else 0).sum
      let sumP (m : ℕ) : ℕ := ((List.range m).map fun t =>
        if h : t < 2 * K + 1 then (pss_e ⟨t, h⟩).length else 0).sum
      have hsumA_succ : ∀ t (ht : t < 2 * K + 1),
          sumA (t + 1) = sumA t + as_e ⟨t, by omega⟩ := fun t ht => by
        dsimp only [sumA]
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        simp only [ht, ↓reduceDIte]
      have hsumP_succ : ∀ t (ht : t < 2 * K + 1),
          sumP (t + 1) = sumP t + (pss_e ⟨t, ht⟩).length := fun t ht => by
        dsimp only [sumP]
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        simp only [ht, ↓reduceDIte]
      have hsumA_le : ∀ m, m ≤ 2 * K + 1 → sumA m ≤ a := by
        intro m hm
        have htot : sumA (2 * K + 1) = a := by
          rw [← hsum_a]
          have hfin : ∀ n (f : Fin n → ℕ),
              ((List.range n).map fun t => if h : t < n then f ⟨t, h⟩ else 0).sum =
                ∑ t : Fin n, f t := by
            intro n f; induction n with
            | zero => simp
            | succ n ihn =>
              rw [Fin.sum_univ_castSucc, List.range_succ, List.map_append, List.sum_append,
                List.map_singleton, List.sum_singleton]
              simp only [Nat.lt_succ_self, ↓reduceDIte]
              have heq : (List.range n).map (fun t => if h : t < n + 1 then f ⟨t, h⟩ else 0) =
                  (List.range n).map (fun t =>
                    if h : t < n then f ⟨t, Nat.lt_succ_of_lt h⟩ else 0) :=
                List.map_congr_left fun t ht => by
                  have hlt := List.mem_range.mp ht
                  simp [hlt, Nat.lt_succ_of_lt hlt]
              rw [heq, ← ihn (fun t => f t.castSucc)]; rfl
          exact hfin (2 * K + 1) (fun t => as_e t.castSucc)
        have hmono : ∀ r, r ≤ 2 * K + 1 → sumA r ≤ sumA (2 * K + 1) := by
          intro r hr
          have hsp : List.range (2 * K + 1) =
              List.range r ++ (List.range (2 * K + 1)).drop r :=
            (List.take_append_drop r _).symm.trans (by
              rw [List.take_range, Nat.min_eq_left hr])
          dsimp only [sumA]; rw [hsp, List.map_append, List.sum_append]; omega
        exact (hmono m hm).trans (le_of_eq htot)
      have hsumP_all : sumP (2 * K + 1) = ps.length := by
        rw [← hflat_ps]
        have hfin : ∀ n (f : Fin n → List Bool),
            ((List.range n).map fun t => if h : t < n then (f ⟨t, h⟩).length else 0).sum =
              (List.ofFn f).flatten.length := by
          intro n f; induction n with
          | zero => simp
          | succ n ihn =>
            have hof : List.ofFn f =
                List.ofFn (fun t : Fin n => f t.castSucc) ++ [f (Fin.last n)] := by
              apply List.ext_getElem
              · simp
              · intro t ht1 ht2
                simp only [List.getElem_ofFn]
                by_cases htn : t < n
                · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact htn),
                    List.getElem_ofFn]; rfl
                · have hteq : t = n := by simp at ht1; omega
                  rw [List.getElem_append_right (by simp; omega)]
                  simp [hteq, Fin.last]
            rw [hof, List.flatten_append, List.flatten_singleton, List.length_append,
              List.range_succ, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton]
            simp only [Nat.lt_succ_self, ↓reduceDIte]
            have heq : (List.range n).map
                (fun t => if h : t < n + 1 then (f ⟨t, h⟩).length else 0) =
                (List.range n).map
                (fun t => if h : t < n then (f ⟨t, Nat.lt_succ_of_lt h⟩).length else 0) :=
              List.map_congr_left fun t ht => by
                have hlt := List.mem_range.mp ht
                simp [hlt, Nat.lt_succ_of_lt hlt]
            rw [heq, ← ihn (fun t => f t.castSucc)]; rfl
        exact hfin (2 * K + 1) pss_e
      have hsumP_le : ∀ m, m ≤ 2 * K + 1 → sumP m ≤ ps.length := by
        intro m hm
        have hsp : List.range (2 * K + 1) = List.range m ++ (List.range (2 * K + 1)).drop m :=
          (List.take_append_drop m _).symm.trans (by rw [List.take_range, Nat.min_eq_left hm])
        rw [← hsumP_all]; dsimp only [sumP]; rw [hsp, List.map_append, List.sum_append]; omega
      have hcs_out : ∀ m (hm : m ≤ 2 * K + 1),
          (cs_e ⟨m, by omega⟩).output.length = qK.stackLen + sumP m := by
        intro m; induction m with
        | zero => intro _; simp [hcs0, sumP, hqK_stk]
        | succ m ihm =>
          intro hm
          have h1 : (cs_e ⟨m + 1, by omega⟩).output =
              (cs_e ⟨m, by omega⟩).output ++ pss_e ⟨m, by omega⟩ :=
            (hseg ⟨m, by omega⟩).2.2.output_eq
          rw [h1, List.length_append, ihm (by omega), hsumP_succ m (by omega), Nat.add_assoc]
      have halts_mono : ∀ m (hm : m ≤ 2 * K + 1), alts_e ⟨m, by omega⟩ ≤ alt1 := by
        have hch_alt : ∀ {c1 c2 : M.Config input} {d1 a1 al1 p1 al2 p2 : ℕ} {ps1 : List Bool},
            ExistChainBounded M input S Ncfg c1 c2 d1 a1 ps1 al1 p1 al2 p2 → al1 ≤ al2 := by
          intro c1 c2 d1 a1 al1 p1 al2 p2 ps1 h; induction h with
          | refl => exact le_rfl
          | det _ _ _ _ _ _ ih => exact ih
          | exist _ _ _ _ _ _ _ ih => exact (Nat.le_add_right _ _).trans ih
        intro m hm
        suffices ∀ r (hr : m + r ≤ 2 * K + 1), alts_e ⟨m, by omega⟩ ≤ alts_e ⟨m + r, by omega⟩ by
          have := this (2 * K + 1 - m) (by omega)
          have hlast : (⟨m + (2 * K + 1 - m), by omega⟩ : Fin (2 * K + 2)) =
              Fin.last (2 * K + 1) := by ext; simp; omega
          rw [hlast, halL] at this; exact this
        intro r; induction r with
        | zero => intro _; exact le_rfl
        | succ r ihr =>
          intro hr
          have hstep := hch_alt (hseg ⟨m + r, by omega⟩).2.2
          exact (ihr (by omega)).trans hstep
      let qe (t : Fin (2 * K + 1)) : DomTuple :=
        { cfg := encodeCfg M S (cs_e t.succ)
          push := encPushWord (pss_e t)
          nE := qK.nE + sumA (t.1 + 1)
          nU := qK.nU
          stackLen := qK.stackLen + sumP (t.1 + 1)
          alt := alts_e t.succ
          pol := pols_e t.succ }
      have hqe_valid : ∀ t : Fin (2 * K + 1), (qe t).IsValid Ncfg L (K * L) B Alt := by
        intro t
        have hst_t := (hseg t).2.2
        have hsupp_t : SupportedIn S (cs_e t.succ) := hst_t.supported_end
        have hcEnd_le : cEnd.output.length ≤ K * L := by
          have h1 : cEnd.output.length ≤ TEnd.stackSize := by
            cases TEnd <;> simp [ForallCompTree.stackSize_leaf, ForallCompTree.stackSize_det,
              ForallCompTree.stackSize_exist, ForallCompTree.stackSize_univ]
          omega
        have hstk_le : qK.stackLen + ps.length ≤ K * L := by
          have h1 : cEnd.output.length = c_i.output.length + ps.length := by
            rw [hchain.output_eq, List.length_append]
          omega
        refine ⟨⟨encodeCfg_lt M hsupp_t, encPush_lt_two_pow (hseg t).2.1,
          by dsimp only [qe]; have := hsumA_le (t.1 + 1) (by omega); omega, hqK_valid.1.2.2.2.1,
          by dsimp only [qe]; have := hsumP_le (t.1 + 1) (by omega); omega,
          by dsimp only [qe]; have := halts_mono (t.1 + 1) (by omega)
             have heq : t.succ = ⟨t.1 + 1, by omega⟩ := rfl
             rw [heq]; omega, hpols t.succ⟩, one_le_encPush (pss_e t), ?_⟩
        dsimp only [qe]; rw [pushLen_encPush, hsumP_succ t.1 t.2]; simp only [Fin.eta]; omega
      set vi := lo i
      let val_mid : ℕ → DomTuple := fun u =>
        if redVNode K u = vi then
          let s := redVSlot K u
          if hs0 : s = 0 then qe ⟨2 * K, by omega⟩
          else if hsK : s ≤ K then qs ⟨s - 1, by omega⟩
          else if hs3K : s ≤ 3 * K then qe ⟨s - K - 1, by omega⟩
          else val₀ u
        else val₀ u
      have hmid_out : ∀ u, redVNode K u ≠ vi → val_mid u = val₀ u := fun u hne => by
        simp [val_mid, hne]
      have hmid_0 : val_mid (redVId K vi 0) = qe ⟨2 * K, by omega⟩ := by
        simp [val_mid, redVNode_redVId (redSlotCount_pos K), redVSlot_redVId (redSlotCount_pos K)]
      have hmid_u : ∀ j : Fin K, val_mid (redVId K vi (j.1 + 1)) = qs j := fun j => by
        have hs : j.1 + 1 < redSlotCount K := by simp only [redSlotCount_eq]; omega
        simp [val_mid, redVNode_redVId hs, redVSlot_redVId hs, show j.1 + 1 ≤ K by omega]
      have hmid_e : ∀ t : Fin (2 * K),
          val_mid (redVId K vi (K + 1 + t.1)) = qe ⟨t.1, by omega⟩ := by
        intro t
        have hs : K + 1 + t.1 < redSlotCount K := by simp only [redSlotCount_eq]; omega
        have hne0 : K + 1 + t.1 ≠ 0 := by omega
        have hgtK : ¬ K + 1 + t.1 ≤ K := by omega
        have hle3K : K + 1 + t.1 ≤ 3 * K := by omega
        simp only [val_mid, redVNode_redVId hs, ↓reduceIte, redVSlot_redVId hs, hne0, ↓reduceDIte,
          hgtK, hle3K]
        congr 1; ext; dsimp only; omega
      have hmid_parent : val_mid (redVId K pre.length 0) = qv := by
        have hne : pre.length ≠ vi := by dsimp only [vi, lo]; omega
        rw [hmid_out _ (by rw [redVNode_redVId (redSlotCount_pos K)]; exact hne)]
      have hmid_vi_valid : ∀ u, redVNode K u = vi → (val_mid u).IsValid Ncfg L (K * L) B Alt := by
        intro u hnu
        have hs_lt := redVSlot_lt K u
        have hu_eq : u = redVId K vi (redVSlot K u) := by rw [← hnu, redVId_decomp]
        by_cases hs0 : redVSlot K u = 0
        · rw [hu_eq, hs0, hmid_0]; exact hqe_valid _
        · by_cases hsK : redVSlot K u ≤ K
          · have hs1 : redVSlot K u = (redVSlot K u - 1) + 1 := by omega
            rw [hu_eq, hs1, hmid_u ⟨redVSlot K u - 1, by omega⟩]
            exact (hqs_spec ⟨redVSlot K u - 1, by omega⟩).2.1
          · have hse : redVSlot K u = K + 1 + (redVSlot K u - K - 1) := by omega
            rw [hu_eq, hse,
              hmid_e ⟨redVSlot K u - K - 1, by simp only [redSlotCount_eq] at hs_lt; omega⟩]
            exact hqe_valid _
      have hmid_chunks : StackChunksOk w K val_mid vi cEnd.output := by
        have hok_mid_pre : StackChunksOk w K val_mid pre.length c.output := by
          have hagr : ∀ u1, redIsVertex w K u1 = true →
              (u1 = redVId K pre.length 0 ∨ (redVNode K u1 = pre.length ∧ 1 ≤ redVSlot K u1) ∨
                dyckIsProperAnc w (redVNode K u1) pre.length = true) →
              val_mid u1 = val₀ u1 := by
            intro u1 _ hanc
            apply hmid_out
            have hlt_vi : pre.length < vi := by dsimp only [vi, lo]; omega
            rcases hanc with rfl | ⟨hn, _⟩ | hpa
            · rw [redVNode_redVId (redSlotCount_pos K)]; omega
            · omega
            · simp only [dyckIsProperAnc_eq, decide_eq_true_eq] at hpa; omega
          refine ⟨fun u1 hu1 hanc => by rw [hagr u1 hu1 hanc]; exact hchunks.1 u1 hu1 hanc,
            fun p hp => (hchunks.2 p hp).trans ⟨fun h u1 hu1 hanc => by
              rw [hagr u1 hu1 hanc]; exact h u1 hu1 hanc, fun h u1 hu1 hanc => by
                rw [← hagr u1 hu1 hanc]; exact h u1 hu1 hanc⟩⟩
        have htele : ∀ j : Fin (3 * K + 1), (val_mid (redVId K vi (redChildSlot K j))).stackLen =
              (if h0 : j.1 = 0 then c.output.length
               else (val_mid (redVId K vi (redChildSlot K ⟨j.1 - 1, by omega⟩))).stackLen) +
                pushLen (val_mid (redVId K vi (redChildSlot K j))).push := by
          intro j
          by_cases hjK : j.1 < K
          · have hs : redChildSlot K j = j.1 + 1 := by
              simp [redChildSlot_eq, show j.1 < 3 * K by omega]
            rw [hs, hmid_u ⟨j.1, hjK⟩]
            have hspec := (hqs_spec ⟨j.1, hjK⟩).2.2
            by_cases hj0 : j.1 = 0
            · simp only [hj0, ↓reduceDIte] at hspec ⊢; rw [hstk]; exact hspec
            · simp only [hj0, ↓reduceDIte] at hspec ⊢
              have hsp : redChildSlot K ⟨j.1 - 1, by omega⟩ = (j.1 - 1) + 1 := by
                simp only [redChildSlot_eq, show j.1 - 1 < 3 * K by omega, ↓reduceIte]
              rw [hsp, hmid_u ⟨j.1 - 1, by omega⟩]; exact hspec
          · by_cases hj3K : j.1 < 3 * K
            · have hne0 : j.1 ≠ 0 := by omega
              simp only [hne0, ↓reduceDIte]
              have hs : redChildSlot K j = K + 1 + (j.1 - K) := by
                simp only [redChildSlot_eq, hj3K, ↓reduceIte]; omega
              rw [hs, hmid_e ⟨j.1 - K, by omega⟩]
              by_cases hjeqK : j.1 = K
              · have hsp : redChildSlot K ⟨j.1 - 1, by omega⟩ = (K - 1) + 1 := by
                  simp only [redChildSlot_eq, show j.1 - 1 < 3 * K by omega, ↓reduceIte]; omega
                rw [hsp, hmid_u ⟨K - 1, by omega⟩]
                simp only [qe, hjeqK, Nat.sub_self, pushLen_encPush]
                rw [show sumP 1 = (pss_e ⟨0, by omega⟩).length by dsimp only [sumP]; simp]
              · have hsp : redChildSlot K ⟨j.1 - 1, by omega⟩ = K + 1 + (j.1 - K - 1) := by
                  simp only [redChildSlot_eq, show j.1 - 1 < 3 * K by omega, ↓reduceIte]; omega
                rw [hsp, hmid_e ⟨j.1 - K - 1, by omega⟩]
                simp only [qe, pushLen_encPush]
                rw [show j.1 - K - 1 + 1 = j.1 - K by omega,
                  hsumP_succ (j.1 - K) (by omega), Nat.add_assoc]
            · have hne0 : j.1 ≠ 0 := by omega
              simp only [hne0, ↓reduceDIte]
              have hs : redChildSlot K j = 0 := by simp [redChildSlot_eq, hj3K]
              have hsp : redChildSlot K ⟨j.1 - 1, by omega⟩ = K + 1 + (2 * K - 1) := by
                simp only [redChildSlot_eq, show j.1 - 1 < 3 * K by omega, ↓reduceIte]; omega
              rw [hs, hmid_0, hsp, hmid_e ⟨2 * K - 1, by omega⟩]
              simp only [qe, pushLen_encPush]
              rw [show 2 * K - 1 + 1 = 2 * K by omega, hsumP_succ (2 * K) (by omega), Nat.add_assoc]
        have hout_eq : cEnd.output = c.output ++
            (List.ofFn fun j : Fin (3 * K + 1) =>
              decPush (val_mid (redVId K vi (redChildSlot K j))).push).flatten := by
          rw [hchain.output_eq, hout_i, List.append_assoc]
          congr 1
          rw [← hflat_ps]
          have hsplit : (List.ofFn fun j : Fin (3 * K + 1) =>
              decPush (val_mid (redVId K vi (redChildSlot K j))).push) =
              (List.ofFn fun j : Fin K => decPush (qs j).push) ++ List.ofFn pss_e := by
            apply List.ext_getElem
            · simp; omega
            · intro t ht1 ht2
              simp only [List.getElem_ofFn]
              by_cases htK : t < K
              · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact htK),
                  List.getElem_ofFn]
                have hs : redChildSlot K ⟨t, by omega⟩ = t + 1 := by
                  simp [redChildSlot_eq, show t < 3 * K by omega]
                rw [hs, hmid_u ⟨t, htK⟩]
              · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
                by_cases ht3K : t < 3 * K
                · have hs : redChildSlot K ⟨t, by omega⟩ = K + 1 + (t - K) := by
                    simp only [redChildSlot_eq, ht3K, ↓reduceIte]; omega
                  rw [hs, hmid_e ⟨t - K, by omega⟩]
                  simp only [qe, decPush_encPush, List.length_ofFn]
                · have hteq : t = 3 * K := by simp at ht1; omega
                  have hs : redChildSlot K ⟨t, by omega⟩ = 0 := by simp [redChildSlot_eq, hteq]
                  rw [hs, hmid_0]
                  simp only [qe, decPush_encPush, List.length_ofFn]
                  congr 1; ext; dsimp only; omega
          rw [hsplit, List.flatten_append]
        rw [hout_eq]
        exact stackChunksOk_extend_child hw hi hok_mid_pre htele
      have hsupp_end : SupportedIn S cEnd := hchain.supported_end
      have hcfg_end : (qe ⟨2 * K, by omega⟩).cfg = encodeCfg M S cEnd := by
        simp only [qe]
        have hlast : (⟨2 * K, by omega⟩ : Fin (2 * K + 1)).succ = Fin.last (2 * K + 1) := by
          ext; simp [Fin.last]
        rw [hlast, hcsL]
      have hstk_end : (qe ⟨2 * K, by omega⟩).stackLen = cEnd.output.length := by
        simp only [qe]
        have h1 := hcs_out (2 * K + 1) le_rfl
        have hlast : (⟨2 * K + 1, by omega⟩ : Fin (2 * K + 2)) = Fin.last (2 * K + 1) := by
          ext; simp [Fin.last]
        rw [hlast, hcsL] at h1; exact h1.symm
      have hleaf_facts : dyckIsLeaf w vi = true →
          cEnd.state = none ∧ cEnd.output.getD (M.finalIndex cEnd) false = true ∧
          M.finalIndex cEnd < cEnd.output.length ∧
          compactFinalIndex (Fintype.card State) input.length S (qe ⟨2 * K, by omega⟩).cfg =
            M.finalIndex cEnd := by
        intro hleaf
        have hcEnd_none : cEnd.state = none := by
          rcases hst_end with hnone | ⟨st, hst', hku⟩
          · exact hnone
          · exfalso
            have hne_cs : cs[i] ≠ .node [] := by
              rw [hcol_cs, ← hcol_end]
              cases TEnd with
              | leaf h => rw [h] at hst'; cases hst'
              | det h hk _ =>
                rw [h] at hst'; cases Option.some.inj hst'; rw [hk] at hku; cases hku
              | exist h hk _ _ =>
                rw [h] at hst'; cases Option.some.inj hst'; rw [hk] at hku; cases hku
              | univ _ _ l r =>
                simp only [ForallCompTree.collectFromExistBlock_univ, ne_eq, OrderedTree.node.injEq]
                intro hnil
                exact collectFromUnivBlock_ne_nil l (List.append_eq_nil_iff.mp hnil).1
            cases hcsi : cs[i] with
            | node cs2 =>
              have hw_i : w = (pre ++ [true] ++ (cs.take i).flatMap encOrderedTreeAux) ++
                  encOrderedTreeAux (.node cs2) ++
                  ((cs.drop (i + 1)).flatMap encOrderedTreeAux ++ [false] ++ suf) := by
                rw [hw, ← hcsi]; exact encOrderedTreeAux_split_child pre suf cs i hi
              have h := dyckIsLeaf_subtree
                (pre ++ [true] ++ (cs.take i).flatMap encOrderedTreeAux)
                ((cs.drop (i + 1)).flatMap encOrderedTreeAux ++ [false] ++ suf) cs2
              rw [← hw_i] at h
              have hlen_eq :
                  (pre ++ [true] ++ (cs.take i).flatMap encOrderedTreeAux).length = vi := by
                simp only [vi, lo, List.length_append, List.length_singleton]
              rw [hlen_eq, hleaf] at h
              have hcs2_nil : cs2 = [] := of_decide_eq_true h.symm
              exact hne_cs (by rw [hcsi, hcs2_nil])
        have hacc_bit : cEnd.output.getD (M.finalIndex cEnd) false = true := by
          cases TEnd with
          | leaf _ => exact hTacc_end.2
          | det h _ _ | exist h _ _ _ | univ h _ _ _ => rw [h] at hcEnd_none; cases hcEnd_none
        have hfi_lt : M.finalIndex cEnd < cEnd.output.length := getD_true_imp_lt_length hacc_bit
        have hfi_eq : compactFinalIndex (Fintype.card State) input.length S
            (qe ⟨2 * K, by omega⟩).cfg = M.finalIndex cEnd := by
          rw [hcfg_end]; exact compactFinalIndex_encodeCfg M hsupp_end
        exact ⟨hcEnd_none, hacc_bit, hfi_lt, hfi_eq⟩
      have hvi_ne0 : vi ≠ 0 := by dsimp only [vi, lo]; omega
      have hmid_dom_vi : ∀ u, redIsVertex w K u = true → redVNode K u = vi →
          redInDom M input.length S B Ncfg L (K * L) (K * L) Alt w K u
            (packDom Ncfg L (K * L) B Alt (val_mid u)) = true := by
        intro u hu_vert hnu
        have hu_eq : u = redVId K vi (redVSlot K u) := by rw [← hnu, redVId_decomp]
        apply redInDom_of_isValid M (hmid_vi_valid u hnu)
        · intro ⟨h0, _⟩; exact absurd (hnu.symm.trans h0) hvi_ne0
        · intro ⟨hs0, hleaf⟩
          rw [hnu] at hleaf
          obtain ⟨hcEnd_none, hacc_bit, hfi_lt, hfi_eq⟩ := hleaf_facts hleaf
          rw [hu_eq, hs0, hmid_0]
          refine ⟨by rw [hcfg_end, compactStateKind_encodeCfg, hcEnd_none],
            by rw [hfi_eq, hstk_end]; exact hfi_lt, ?_⟩
          simp only [relF_eq]; rw [hfi_eq]
          split_ifs with hr
          · have hvert0 : redIsVertex w K (redVId K vi 0) = true := by
              rw [← hs0, ← hu_eq]; exact hu_vert
            have hbit := ((hmid_chunks.2 (M.finalIndex cEnd) hfi_lt).mp hacc_bit)
              (redVId K vi 0) hvert0 (Or.inl rfl)
            rw [hmid_0] at hbit
            exact hbit hr.1 hr.2
          · rfl
      have hmid_edge_vi : ∀ u1 u2, redHasEdge w K u1 u2 = true → redVNode K u2 = vi →
          redEdgeAllows M input S B Ncfg L (K * L) (K * L) Alt w K u1 u2
            (packDom Ncfg L (K * L) B Alt (val_mid u1))
            (packDom Ncfg L (K * L) B Alt (val_mid u2)) = true := by
        intro u1 u2 hedge hnu2
        have hhe := hedge
        simp only [redHasEdge_eq] at hhe; simp only [Bool.and_eq_true] at hhe
        obtain ⟨⟨hv1, hv2⟩, htypes⟩ := hhe
        have hu2_dom := hmid_dom_vi u2 hv2 hnu2
        have hpar_vi : dyckParent w vi = pre.length := by
          have := (dyckParent_childIdx_subtree pre suf cs i hi).1
          dsimp only [vi, lo]; rw [hw]; exact this
        have hcidx_vi : dyckChildIdx w vi = i := by
          have := (dyckParent_childIdx_subtree pre suf cs i hi).2
          dsimp only [vi, lo]; rw [hw]; exact this
        have hdeg_v : dyckDegree w pre.length = cs.length := by
          rw [hw]; exact dyckDegree_subtree pre suf cs
        have hu1_in_anc_or_vi :
            (u1 = redVId K pre.length 0 ∨ (redVNode K u1 = pre.length ∧ 1 ≤ redVSlot K u1) ∨
              dyckIsProperAnc w (redVNode K u1) pre.length = true) ∨ redVNode K u1 = vi := by
          have hv1' := redIsVertex_iff.1 hv1
          have hv1_lt := redVNode_lt_of_lt_redMaxV hv1'.1
          have hiff := dyckIsProperAnc_child_iff hw hi hv1_lt hv1'.2.1
          simp only [Bool.or_eq_true] at htypes
          rcases htypes with (hco | hnd) | hacc_e
          · simp only [redIsConondetEdge_eq] at hco
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hco
            rw [hnu2, hpar_vi] at hco
            exact Or.inl (Or.inl (by rw [← hco.1.1.1.1, hco.2, redVId_decomp]))
          · simp only [redIsNondetEdge_eq] at hnd
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hnd
            exact Or.inr (hnd.1.1.symm.trans hnu2)
          · simp only [redIsAccEdge_eq] at hacc_e
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hacc_e
            rw [hnu2] at hacc_e
            rcases hacc_e.2 with ⟨hn1, _⟩ | hpa
            · exact Or.inr hn1
            · dsimp only at hiff
              rw [hiff] at hpa
              rcases hpa with heq | hpa'
              · by_cases hs0 : redVSlot K u1 = 0
                · exact Or.inl (Or.inl (by rw [← hs0, ← heq, redVId_decomp]))
                · exact Or.inl (Or.inr (Or.inl ⟨heq, by omega⟩))
              · exact Or.inl (Or.inr (Or.inr hpa'))
        have hu1_inRange_and_dom :
            (val_mid u1).InRange Ncfg L (K * L) B Alt ∧
            redInDom M input.length S B Ncfg L (K * L) (K * L) Alt w K u1
              (packDom Ncfg L (K * L) B Alt (val_mid u1)) = true := by
          rcases hu1_in_anc_or_vi with hanc | hn1
          · have hne : redVNode K u1 ≠ vi := by
              have hlt : pre.length < vi := by dsimp only [vi, lo]; omega
              rcases hanc with rfl | ⟨hn, _⟩ | hpa
              · rw [redVNode_redVId (redSlotCount_pos K)]; omega
              · omega
              · simp only [dyckIsProperAnc_eq, decide_eq_true_eq] at hpa; omega
            rw [hmid_out u1 hne]
            exact hdom_anc u1 hv1 hanc
          · exact ⟨(hmid_vi_valid u1 hn1).1, hmid_dom_vi u1 hv1 hn1⟩
        have hu1_unp : unpackDom Ncfg L (K * L) B Alt
            (packDom Ncfg L (K * L) B Alt (val_mid u1)) = val_mid u1 :=
          unpackDom_packDom hu1_inRange_and_dom.1
        have hu2_unp : unpackDom Ncfg L (K * L) B Alt
            (packDom Ncfg L (K * L) B Alt (val_mid u2)) = val_mid u2 :=
          unpackDom_packDom (hmid_vi_valid u2 hnu2).1
        simp only [redEdgeAllows_eq]
        rw [hedge, hu1_inRange_and_dom.2, hu2_dom, hu1_unp, hu2_unp]
        simp only [Bool.and_self, ↓reduceIte, Bool.and_eq_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · -- `coOk`
          split_ifs with hco
          · simp only [redIsConondetEdge_eq] at hco
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hco
            obtain ⟨⟨⟨⟨hs1, hs2_lo⟩, hs2_hi⟩, _⟩, hpar⟩ := hco
            rw [hnu2, hpar_vi] at hpar
            have hu1_eq : u1 = redVId K pre.length 0 := by rw [← hs1, hpar, redVId_decomp]
            have hu2_eq : u2 = redVId K vi ((redVSlot K u2 - 1) + 1) := by
              rw [show redVSlot K u2 - 1 + 1 = redVSlot K u2 by omega, ← hnu2, redVId_decomp]
            rw [← hpar, hdeg_v, hnu2, hcidx_vi, hu1_eq, hmid_parent, hu2_eq,
              hmid_u ⟨redVSlot K u2 - 1, by omega⟩]
            have hg := (hqs_spec ⟨redVSlot K u2 - 1, by omega⟩).1
            rw [show redVSlot K u2 - 1 + 1 = redVSlot K u2 by omega] at hg
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            rw [redVSlot_redVId (by simp only [redSlotCount_eq]; omega),
              show redVSlot K u2 - 1 + 1 = redVSlot K u2 by omega]
            exact ⟨hleafCnt, hg⟩
          · rfl
        · -- `ndOk`
          split_ifs with hnd
          · simp only [redIsNondetEdge_eq] at hnd
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hnd
            obtain ⟨⟨hvn, _⟩, hslots⟩ := hnd
            have hnu1 : redVNode K u1 = vi := hvn.symm.trans hnu2
            have hu1_eq : u1 = redVId K vi (redVSlot K u1) := by rw [← hnu1, redVId_decomp]
            have hu2_eq : u2 = redVId K vi (redVSlot K u2) := by rw [← hnu2, redVId_decomp]
            rcases hslots with ⟨⟨hs1_lo, hs1_hi⟩, hs2_eq⟩ | ⟨hs1_eq, hs2_eq⟩
            · by_cases hs1K : redVSlot K u1 = K
              · have hu1' : u1 = redVId K vi ((K - 1) + 1) := by
                  rw [hu1_eq, hs1K, Nat.sub_add_cancel hK]
                have hu2' : u2 = redVId K vi (K + 1 + 0) := by rw [hu2_eq, hs2_eq, hs1K]
                rw [hu1', hmid_u ⟨K - 1, by omega⟩, hu2', hmid_e ⟨0, by omega⟩]
                have hseg0 := hseg ⟨0, by omega⟩
                have hv0 := (hqe_valid ⟨0, by omega⟩).1
                have hseg0_ch := hseg0.2.2
                have h0cast : (⟨0, by omega⟩ : Fin (2 * K + 1)).castSucc = 0 := rfl
                rw [h0cast, hcs0, hal0, hpo0] at hseg0_ch
                exact relE_of_existChainBounded M hseg0_ch
                  hcfg_i rfl rfl
                  (by dsimp only [qe, sumA, qK]; simp) rfl
                  (by dsimp only [qe, sumP, qK]; simp)
                  rfl rfl rfl rfl hseg0.1 hseg0.2.1 hv0.2.2.1 hv0.2.2.2.1 hv0.2.2.2.2.1
                  hv0.2.2.2.2.2.1 hv0.2.2.2.2.2.2
              · set t := redVSlot K u1 - K
                have ht_pos : 1 ≤ t := by omega
                have ht_lt : t < 2 * K := by omega
                have hu1' : u1 = redVId K vi (K + 1 + (t - 1)) := by
                  rw [hu1_eq]; congr 1; omega
                have hu2' : u2 = redVId K vi (K + 1 + t) := by
                  rw [hu2_eq, hs2_eq]; congr 1; omega
                rw [hu1', hmid_e ⟨t - 1, by omega⟩, hu2', hmid_e ⟨t, ht_lt⟩]
                have hsegt := hseg ⟨t, by omega⟩
                have hvt := (hqe_valid ⟨t, by omega⟩).1
                have hcast_eq : (⟨t - 1, by omega⟩ : Fin (2 * K + 1)).succ =
                    (⟨t, by omega⟩ : Fin (2 * K + 1)).castSucc := by ext; simp; omega
                exact relE_of_existChainBounded M hsegt.2.2
                  (by simp only [qe, hcast_eq]) rfl rfl
                  (by have hteq : t - 1 + 1 = t := by omega
                      simp only [qe, hteq]; rw [hsumA_succ t (by omega)]
                      exact (Nat.add_assoc _ _ _).symm)
                  rfl
                  (by have hteq : t - 1 + 1 = t := by omega
                      simp only [qe, hteq]; rw [hsumP_succ t (by omega)]
                      exact (Nat.add_assoc _ _ _).symm)
                  (by simp only [qe, hcast_eq]) (by simp only [qe, hcast_eq]) rfl rfl
                  hsegt.1 hsegt.2.1 hvt.2.2.1 hvt.2.2.2.1 hvt.2.2.2.2.1 hvt.2.2.2.2.2.1
                  hvt.2.2.2.2.2.2
            · have hu1' : u1 = redVId K vi (K + 1 + (2 * K - 1)) := by
                rw [hu1_eq, hs1_eq]; congr 1; omega
              have hu2' : u2 = redVId K vi 0 := by rw [hu2_eq, hs2_eq]
              rw [hu1', hmid_e ⟨2 * K - 1, by omega⟩, hu2', hmid_0]
              have hsegL := hseg ⟨2 * K, by omega⟩
              have hvL := (hqe_valid ⟨2 * K, by omega⟩).1
              have hcast_eq : (⟨2 * K - 1, by omega⟩ : Fin (2 * K + 1)).succ =
                  (⟨2 * K, by omega⟩ : Fin (2 * K + 1)).castSucc := by ext; simp; omega
              exact relE_of_existChainBounded M hsegL.2.2
                (by simp only [qe, hcast_eq]) rfl rfl
                (by have hteq : 2 * K - 1 + 1 = 2 * K := by omega
                    simp only [qe, hteq]; rw [hsumA_succ (2 * K) (by omega)]
                    exact (Nat.add_assoc _ _ _).symm)
                rfl
                (by have hteq : 2 * K - 1 + 1 = 2 * K := by omega
                    simp only [qe, hteq]; rw [hsumP_succ (2 * K) (by omega)]
                    exact (Nat.add_assoc _ _ _).symm)
                (by simp only [qe, hcast_eq]) (by simp only [qe, hcast_eq]) rfl rfl
                hsegL.1 hsegL.2.1 hvL.2.2.1 hvL.2.2.2.1 hvL.2.2.2.2.1 hvL.2.2.2.2.2.1
                hvL.2.2.2.2.2.2
          · rfl
        · -- `accOk`
          split_ifs with hacc_e
          · simp only [redIsAccEdge_eq] at hacc_e
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hacc_e
            obtain ⟨⟨hs2_0, hleaf2⟩, hanc1⟩ := hacc_e
            rw [hnu2] at hleaf2 hanc1
            obtain ⟨_, hacc_bit, hfi_lt, hfi_eq⟩ := hleaf_facts hleaf2
            have hu2_eq : u2 = redVId K vi 0 := by rw [← hs2_0, ← hnu2, redVId_decomp]
            rw [hu2_eq, hmid_0]
            simp only [relF_eq]; rw [hfi_eq]
            split_ifs with hr
            · exact ((hmid_chunks.2 (M.finalIndex cEnd) hfi_lt).mp hacc_bit) u1 hv1
                (Or.inr hanc1) hr.1 hr.2
            · rfl
          · rfl
      refine ⟨val_mid, cEnd, TEnd, hmid_out, hmid_vi_valid, hmid_dom_vi, hmid_edge_vi,
        hmid_chunks, hcol_cs.trans hcol_end.symm, hst_end, hTacc_end, hsupp_end,
        by rw [hmid_0, hcfg_end], by rw [hmid_0, hstk_end], hsp_end, by omega, ?_, ?_, ?_⟩
      · rw [hmid_0]; dsimp only [qe]; have := hsumA_le (2 * K + 1) le_rfl; omega
      · rw [hmid_0]; dsimp only [qe]; omega
      · rw [hmid_0]; dsimp only [qe]
        have hlast : (⟨2 * K, by omega⟩ : Fin (2 * K + 1)).succ = Fin.last (2 * K + 1) := by
          ext; simp [Fin.last]
        rw [hlast, halL, hpoL]; omega

/-- Core forward structural recursion on any internal universal subtree `sub = .node cs` (`cs ≠ []`)
embedded in `T₀` at `(pre, suf)`. Builds a complete assignment on the strict interior of `sub`,
preserving `val₀` outside `(pre.length, pre.length + (encOrderedTreeAux (.node cs)).length)` and
satisfying `redInDom` and `redEdgeAllows` on all interior vertices and all edges landing strictly
inside `sub`. -/
private theorem redForward_univ {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {input : List Bool} {S B L K Alt : ℕ} (hK : 1 ≤ K)
    {T₀ : OrderedTree} :
    ∀ (sub : OrderedTree) (pre suf : List Bool) (cs : List OrderedTree), sub = .node cs → cs ≠ [] →
      encOrderedTree T₀ = pre ++ encOrderedTreeAux (.node cs) ++ suf →
      ∀ (val₀ : ℕ → DomTuple) (c : M.Config input) (T : ForallCompTree M input c),
        T.collectFromUnivBlock = cs →
        T.Accepting →
        SupportedIn S c →
        encodeCfg M S c = (val₀ (redVId K pre.length 0)).cfg →
        c.output.length = (val₀ (redVId K pre.length 0)).stackLen →
        (val₀ (redVId K pre.length 0)).IsValid
          (cfgCount (Fintype.card State) k input.length S) L (K * L) B Alt →
        T.workingSpace ≤ S →
        T.stackSize ≤ K * L →
        (val₀ (redVId K pre.length 0)).nE + T.nondeterminism ≤ K * L →
        (val₀ (redVId K pre.length 0)).nU + T.conondeterminism ≤ B →
        (val₀ (redVId K pre.length 0)).alt +
          T.alternationAux (domPolToOption (val₀ (redVId K pre.length 0)).pol) ≤ Alt →
        StackChunksOk (encOrderedTree T₀) K val₀ pre.length c.output →
        (∀ u1, redIsVertex (encOrderedTree T₀) K u1 = true →
          (u1 = redVId K pre.length 0 ∨ (redVNode K u1 = pre.length ∧ 1 ≤ redVSlot K u1) ∨
            dyckIsProperAnc (encOrderedTree T₀) (redVNode K u1) pre.length = true) →
          (val₀ u1).InRange (cfgCount (Fintype.card State) k input.length S) L (K * L) B Alt ∧
          redInDom M input.length S B (cfgCount (Fintype.card State) k input.length S)
            L (K * L) (K * L) Alt (encOrderedTree T₀) K u1
            (packDom (cfgCount (Fintype.card State) k input.length S) L (K * L) B Alt
              (val₀ u1)) = true) →
        ∃ val : ℕ → DomTuple, (∀ u, ¬ (pre.length < redVNode K u ∧
              redVNode K u < pre.length + (encOrderedTreeAux (.node cs)).length) →
            val u = val₀ u) ∧
          (∀ u, redIsVertex (encOrderedTree T₀) K u = true →
            pre.length < redVNode K u →
            redVNode K u < pre.length + (encOrderedTreeAux (.node cs)).length →
            redInDom M input.length S B (cfgCount (Fintype.card State) k input.length S)
              L (K * L) (K * L) Alt (encOrderedTree T₀) K u
              (packDom (cfgCount (Fintype.card State) k input.length S) L (K * L) B Alt
                (val u)) = true) ∧
          (∀ u1 u2, redHasEdge (encOrderedTree T₀) K u1 u2 = true →
            pre.length < redVNode K u2 →
            redVNode K u2 < pre.length + (encOrderedTreeAux (.node cs)).length →
            redEdgeAllows M input S B (cfgCount (Fintype.card State) k input.length S)
              L (K * L) (K * L) Alt (encOrderedTree T₀) K u1 u2
              (packDom (cfgCount (Fintype.card State) k input.length S) L (K * L) B Alt (val u1))
              (packDom (cfgCount (Fintype.card State) k input.length S) L (K * L) B Alt
                (val u2)) = true)
  | .node cs, pre, suf, cs', hsub, hne, hw, val₀, c, T, hcol, hacc, hsupp, hcfg, hstk, hval_v,
      hsp, hst, hnd, hco, halt, hchunks, hdom_anc => by
    cases hsub
    set w := encOrderedTree T₀
    set Ncfg := cfgCount (Fintype.card State) k input.length S
    let lo (i : ℕ) : ℕ := pre.length + 1 + ((cs.take i).flatMap encOrderedTreeAux).length
    let len (i : ℕ) : ℕ := if h : i < cs.length then (encOrderedTreeAux cs[i]).length else 0
    have hdisj : ∀ j₁ j₂, j₁ < j₂ → lo j₁ + len j₁ ≤ lo j₂ := by
      intro j₁ j₂ hjlt
      by_cases hj1 : j₁ < cs.length
      · dsimp only [lo, len]; simp only [hj1, ↓reduceDIte]
        have htake : cs.take j₂ =
            cs.take j₁ ++ [cs[j₁]] ++ (cs.drop (j₁ + 1)).take (j₂ - j₁ - 1) := by
          have h1 : cs.take j₂ = (cs.take j₂).take j₁ ++ (cs.take j₂).drop j₁ :=
            (List.take_append_drop j₁ (cs.take j₂)).symm
          rw [List.take_take, Nat.min_eq_left (le_of_lt hjlt)] at h1
          have h2 : (cs.take j₂).drop j₁ = cs[j₁] :: (cs.drop (j₁ + 1)).take (j₂ - j₁ - 1) := by
            apply List.ext_getElem
            · simp; omega
            · intro t ht1 ht2
              cases t with
              | zero => simp [List.getElem_drop, List.getElem_take]
              | succ t' =>
                simp only [List.getElem_cons_succ, List.getElem_drop, List.getElem_take]
                congr 1; omega
          rw [h2] at h1
          exact h1.trans (by simp only [List.append_assoc, List.singleton_append])
        rw [htake]; simp only [List.flatMap_append, List.flatMap_singleton, List.length_append]
        omega
      · dsimp only [lo, len]; simp only [hj1, ↓reduceDIte]
        have h1 : cs.take j₁ = cs := List.take_of_length_le (by omega)
        have h2 : cs.take j₂ = cs := List.take_of_length_le (by omega)
        rw [h1, h2]; omega
    have hlo_bounds : ∀ (i : ℕ) (hi : i < cs.length), pre.length < lo i ∧
          lo i + len i ≤ pre.length + (encOrderedTreeAux (.node cs)).length - 1 := by
      intro i hi
      have hlen_node : (encOrderedTreeAux (.node cs)).length =
          (cs.flatMap encOrderedTreeAux).length + 2 := by simp [encOrderedTreeAux_node]
      have hcs : cs = cs.take i ++ [cs[i]] ++ cs.drop (i + 1) := by
        have h1 := (List.take_append_drop i cs).symm
        rw [List.drop_eq_getElem_cons hi] at h1
        exact h1.trans (by simp only [List.append_assoc, List.singleton_append])
      have hflat : (cs.flatMap encOrderedTreeAux).length =
          ((cs.take i).flatMap encOrderedTreeAux).length + (encOrderedTreeAux cs[i]).length +
            ((cs.drop (i + 1)).flatMap encOrderedTreeAux).length := by
        have h := congrArg (fun l => (l.flatMap encOrderedTreeAux).length) hcs
        simpa only [List.flatMap_append, List.flatMap_singleton, List.length_append] using h
      dsimp only [lo, len]; simp only [hi, ↓reduceDIte]; omega
    have hper_child : ∀ (i : ℕ) (hi : i < cs.length), ∃ val_i : ℕ → DomTuple,
          (∀ u, ¬ (lo i ≤ redVNode K u ∧ redVNode K u < lo i + len i) → val_i u = val₀ u) ∧
          (∀ u, redIsVertex w K u = true →
            lo i ≤ redVNode K u → redVNode K u < lo i + len i →
            redInDom M input.length S B Ncfg L (K * L) (K * L) Alt w K u
              (packDom Ncfg L (K * L) B Alt (val_i u)) = true) ∧
          (∀ u1 u2, redHasEdge w K u1 u2 = true →
            lo i ≤ redVNode K u2 → redVNode K u2 < lo i + len i →
            redEdgeAllows M input S B Ncfg L (K * L) (K * L) Alt w K u1 u2
              (packDom Ncfg L (K * L) B Alt (val_i u1))
              (packDom Ncfg L (K * L) B Alt (val_i u2)) = true) := by
      intro i hi
      set vi := lo i
      obtain ⟨val_mid, cEnd, TEnd, hmid_out, hmid_vi_valid, hmid_dom_vi, hmid_edge_vi,
        hmid_chunks, hcol_cs_end, hst_end, hTacc_end, hsupp_end, hcfg_end, hstk_end,
        hsp_end, hst_end_le, hqend_nE_vi, hqend_nU_vi, hqend_alt_vi⟩ :=
        redForward_child_mid M hK pre suf cs hw val₀ c T hcol hacc hsupp hcfg hstk hval_v
          hsp hst hnd hco halt hchunks hdom_anc i hi
      cases hcsi : cs[i] with
      | node cs_sub =>
        have hlen_i : len i = (encOrderedTreeAux (.node cs_sub)).length := by
          dsimp only [len]; simp only [hi, ↓reduceDIte, hcsi]
        set pre_i := pre ++ [true] ++ (cs.take i).flatMap encOrderedTreeAux
        set suf_i := (cs.drop (i + 1)).flatMap encOrderedTreeAux ++ [false] ++ suf
        have hw_i : w = pre_i ++ encOrderedTreeAux (.node cs_sub) ++ suf_i := by
          dsimp only [pre_i, suf_i]; rw [hw, ← hcsi]
          exact encOrderedTreeAux_split_child pre suf cs i hi
        have hpre_i_len : pre_i.length = vi := by
          simp only [pre_i, vi, lo, List.length_append, List.length_singleton]
        by_cases hsub_nil : cs_sub = []
        · refine ⟨val_mid, fun u hout => hmid_out u (by
              have hlen2 : 2 ≤ len i := by
                rw [hlen_i]; exact encOrderedTreeAux_len_ge_two _
              have hvi_eq :
                  vi = pre.length + 1 + ((cs.take i).flatMap encOrderedTreeAux).length := rfl
              intro hnu; exact hout ⟨by omega, by omega⟩),
            fun u hu_vert hlo hhi => ?_, fun u1 u2 hedge hlo hhi => ?_⟩
          · have hnu : redVNode K u = vi := by
              have hlen2 : len i = 2 := by rw [hlen_i, hsub_nil]; simp [encOrderedTreeAux_node]
              by_contra hne
              have heq1 : redVNode K u = vi + 1 := by omega
              have hfalse : w[vi + 1]? = some false := by
                rw [hw_i, hsub_nil, List.append_assoc, List.getElem?_append_right (by omega),
                  show vi + 1 - pre_i.length = 1 by omega]
                simp [encOrderedTreeAux_node]
              have hnode := (redIsVertex_iff.1 hu_vert).2.1
              simp only [dyckIsNode_eq] at hnode; rw [heq1, hfalse] at hnode; cases hnode
            exact hmid_dom_vi u hu_vert hnu
          · have hnu2 : redVNode K u2 = vi := by
              have hlen2 : len i = 2 := by rw [hlen_i, hsub_nil]; simp [encOrderedTreeAux_node]
              have hv2 : redIsVertex w K u2 = true := by
                simp only [redHasEdge_eq] at hedge; simp only [Bool.and_eq_true] at hedge;
                  exact hedge.1.2
              by_contra hne
              have heq1 : redVNode K u2 = vi + 1 := by omega
              have hfalse : w[vi + 1]? = some false := by
                rw [hw_i, hsub_nil, List.append_assoc, List.getElem?_append_right (by omega),
                  show vi + 1 - pre_i.length = 1 by omega]
                simp [encOrderedTreeAux_node]
              have hnode := (redIsVertex_iff.1 hv2).2.1
              simp only [dyckIsNode_eq] at hnode; rw [heq1, hfalse] at hnode; cases hnode
            exact hmid_edge_vi u1 u2 hedge hnu2
        · -- Internal child `cs_sub ≠ []`: recurse with `redForward_univ` on `cs[i]`!
          have hcol_sub : TEnd.collectFromUnivBlock = cs_sub := by
            have h1 : TEnd.collectFromExistBlock = .node cs_sub := by
              rw [← hcol_cs_end, hcsi]
            rcases hst_end with hnone | ⟨st, hst', hku⟩
            · cases TEnd with
              | leaf _ =>
                simp only [ForallCompTree.collectFromExistBlock_leaf, OrderedTree.node.injEq] at h1
                exact absurd h1.symm hsub_nil
              | det h _ _ | exist h _ _ _ | univ h _ _ _ => rw [h] at hnone; cases hnone
            · cases TEnd with
              | leaf h => rw [h] at hst'; cases hst'
              | det h hk _ =>
                rw [h] at hst'; cases Option.some.inj hst'; rw [hk] at hku; cases hku
              | exist h hk _ _ =>
                rw [h] at hst'; cases Option.some.inj hst'; rw [hk] at hku; cases hku
              | univ h _ l r =>
                simp only [ForallCompTree.collectFromExistBlock_univ,
                    ForallCompTree.collectFromUnivBlock_univ, OrderedTree.node.injEq] at h1 ⊢
                exact h1
          have hqend_valid : (val_mid (redVId K pre_i.length 0)).IsValid Ncfg L (K * L) B Alt := by
            rw [hpre_i_len]
            exact hmid_vi_valid _ (redVNode_redVId (redSlotCount_pos K))
          have hdom_anc_sub : ∀ u1, redIsVertex w K u1 = true →
              (u1 = redVId K pre_i.length 0 ∨ (redVNode K u1 = pre_i.length ∧ 1 ≤ redVSlot K u1) ∨
                dyckIsProperAnc w (redVNode K u1) pre_i.length = true) →
              (val_mid u1).InRange Ncfg L (K * L) B Alt ∧
              redInDom M input.length S B Ncfg L (K * L) (K * L) Alt w K u1
                (packDom Ncfg L (K * L) B Alt (val_mid u1)) = true := by
            intro u1 hv1 hanc
            rw [hpre_i_len] at hanc
            rcases hanc with rfl | ⟨hn1, _⟩ | hpa
            · exact ⟨(hmid_vi_valid _ (redVNode_redVId (redSlotCount_pos K))).1,
                hmid_dom_vi _ hv1 (redVNode_redVId (redSlotCount_pos K))⟩
            · exact ⟨(hmid_vi_valid u1 hn1).1, hmid_dom_vi u1 hv1 hn1⟩
            · have hv1' := redIsVertex_iff.1 hv1
              have hv1_lt := redVNode_lt_of_lt_redMaxV hv1'.1
              have hiff := dyckIsProperAnc_child_iff hw hi hv1_lt hv1'.2.1
              dsimp only at hiff
              rw [hiff] at hpa
              have hanc_pre : u1 = redVId K pre.length 0 ∨
                  (redVNode K u1 = pre.length ∧ 1 ≤ redVSlot K u1) ∨
                  dyckIsProperAnc w (redVNode K u1) pre.length = true := by
                rcases hpa with heq | hpa'
                · by_cases hs0 : redVSlot K u1 = 0
                  · exact Or.inl (by rw [← hs0, ← heq, redVId_decomp])
                  · exact Or.inr (Or.inl ⟨heq, by omega⟩)
                · exact Or.inr (Or.inr hpa')
              have hne : redVNode K u1 ≠ vi := by
                have hlt := (hlo_bounds i hi).1
                rcases hanc_pre with rfl | ⟨hn, _⟩ | hpa'
                · rw [redVNode_redVId (redSlotCount_pos K)]; omega
                · omega
                · simp only [dyckIsProperAnc_eq, decide_eq_true_eq] at hpa'; omega
              rw [hmid_out u1 hne]
              exact hdom_anc u1 hv1 hanc_pre
          obtain ⟨val_i, hvi_out, hvi_dom, hvi_edge⟩ :=
            redForward_univ M hK cs[i] pre_i suf_i cs_sub hcsi hsub_nil hw_i val_mid cEnd TEnd
              hcol_sub hTacc_end hsupp_end
              (by rw [hpre_i_len]; exact hcfg_end)
              (by rw [hpre_i_len]; exact hstk_end)
              hqend_valid hsp_end hst_end_le
              (by rw [hpre_i_len]; exact hqend_nE_vi)
              (by rw [hpre_i_len]; exact hqend_nU_vi)
              (by rw [hpre_i_len]; exact hqend_alt_vi)
              (by rw [hpre_i_len]; exact hmid_chunks) hdom_anc_sub
          refine ⟨val_i, fun u hout => ?_, fun u hu_vert hlo hhi => ?_,
            fun u1 u2 hedge hlo hhi => ?_⟩
          · rw [hvi_out u (by rw [hpre_i_len, ← hlen_i]; omega), hmid_out u (by
                have hlen2 : 2 ≤ len i := by
                  rw [hlen_i]; exact encOrderedTreeAux_len_ge_two _
                have hvi_eq :
                    vi = pre.length + 1 + ((cs.take i).flatMap encOrderedTreeAux).length := rfl
                omega)]
          · by_cases hnu : redVNode K u = vi
            · rw [hvi_out u (by rw [hpre_i_len]; omega)]
              exact hmid_dom_vi u hu_vert hnu
            · exact hvi_dom u hu_vert (by rw [hpre_i_len]; omega)
                (by rw [hpre_i_len, ← hlen_i]; omega)
          · by_cases hnu2 : redVNode K u2 = vi
            · have hu1_le : redVNode K u1 ≤ vi := by
                have hhe := hedge
                simp only [redHasEdge_eq] at hhe; simp only [Bool.and_eq_true,
                  Bool.or_eq_true] at hhe
                rcases hhe.2 with (hco | hnd) | hacc_e
                · simp only [redIsConondetEdge_eq] at hco
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hco
                  have hpar_vi : dyckParent w vi = pre.length := by
                    have := (dyckParent_childIdx_subtree pre suf cs i hi).1
                    dsimp only [vi, lo]; rw [hw]; exact this
                  rw [hnu2, hpar_vi] at hco
                  have := (hlo_bounds i hi).1; omega
                · simp only [redIsNondetEdge_eq] at hnd
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnd
                  omega
                · simp only [redIsAccEdge_eq] at hacc_e
                  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hacc_e
                  rcases hacc_e.2 with ⟨hn1, _⟩ | hpa
                  · omega
                  · simp only [dyckIsProperAnc_eq, decide_eq_true_eq] at hpa; omega
              rw [hvi_out u1 (by rw [hpre_i_len]; omega), hvi_out u2 (by rw [hpre_i_len]; omega)]
              exact hmid_edge_vi u1 u2 hedge hnu2
            · exact hvi_edge u1 u2 hedge (by rw [hpre_i_len]; omega)
                (by rw [hpre_i_len, ← hlen_i]; omega)
    -- Glue all child assignments `val_i` (`i < cs.length`)
    choose vals hvals using fun i : Fin cs.length => hper_child i.1 i.2
    let valsN (i : ℕ) : ℕ → DomTuple := fun u =>
      if h : i < cs.length then vals ⟨i, h⟩ u else val₀ u
    let val : ℕ → DomTuple := glueChildren K val₀ lo len valsN cs.length
    have hfind_node : ∀ u, redIsVertex w K u = true →
        pre.length < redVNode K u →
        redVNode K u < pre.length + (encOrderedTreeAux (.node cs)).length →
        ∃ (i : ℕ) (hi : i < cs.length), lo i ≤ redVNode K u ∧ redVNode K u < lo i + len i := by
      intro u hu hlo hhi
      have hlen_node : (encOrderedTreeAux (.node cs)).length =
          (cs.flatMap encOrderedTreeAux).length + 2 := by simp [encOrderedTreeAux_node]
      have hlt_close : redVNode K u < pre.length + (encOrderedTreeAux (.node cs)).length - 1 := by
        by_contra hge
        have heq : redVNode K u = pre.length + (encOrderedTreeAux (.node cs)).length - 1 := by
          omega
        have hfalse : w[redVNode K u]? = some false := by
          rw [hw, List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_left (by omega)]
          have hsub : redVNode K u - pre.length = (encOrderedTreeAux (.node cs)).length - 1 := by
            omega
          rw [hsub]
          simp only [encOrderedTreeAux_node]
          have h1' : (true :: (cs.flatMap encOrderedTreeAux ++ [false])).length - 1 =
              (cs.flatMap encOrderedTreeAux).length + 1 := by simp
          rw [h1', List.getElem?_cons_succ, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        have hnode := (redIsVertex_iff.1 hu).2.1
        simp only [dyckIsNode_eq] at hnode; rw [hfalse] at hnode; cases hnode
      obtain ⟨i, hi, h1, h2⟩ := dyck_child_find cs (pre ++ [true]) ([false] ++ suf)
        (redVNode K u) (by simp only [List.length_append, List.length_singleton]; omega)
        (by simp only [List.length_append, List.length_singleton]; omega)
      simp only [List.length_append, List.length_singleton] at h1 h2
      refine ⟨i, hi, h1, ?_⟩
      dsimp only [lo, len]; simp only [hi, ↓reduceDIte]; exact h2
    refine ⟨val, fun u hout => ?_, fun u hu hlo hhi => ?_, fun u1 u2 hedge hlo hhi => ?_⟩
    · apply glueChildren_outside
      intro j hj hin
      have hb := hlo_bounds j hj
      exact hout ⟨by omega, by omega⟩
    · obtain ⟨i, hi, h1, h2⟩ := hfind_node u hu hlo hhi
      have heq : val u = vals ⟨i, hi⟩ u := by
        dsimp only [val]
        rw [glueChildren_inside K val₀ lo len valsN hdisj cs.length i hi u ⟨h1, h2⟩]
        simp [valsN, hi]
      rw [heq]
      exact (hvals ⟨i, hi⟩).2.1 u hu h1 h2
    · have hhe := hedge
      simp only [redHasEdge_eq] at hhe; simp only [Bool.and_eq_true] at hhe
      obtain ⟨i, hi, h1, h2⟩ := hfind_node u2 hhe.1.2 hlo hhi
      have heq2 : val u2 = vals ⟨i, hi⟩ u2 := by
        dsimp only [val]
        rw [glueChildren_inside K val₀ lo len valsN hdisj cs.length i hi u2 ⟨h1, h2⟩]
        simp [valsN, hi]
      have heq1 : val u1 = vals ⟨i, hi⟩ u1 := by
        by_cases hin1 : lo i ≤ redVNode K u1 ∧ redVNode K u1 < lo i + len i
        · dsimp only [val]
          rw [glueChildren_inside K val₀ lo len valsN hdisj cs.length i hi u1 hin1]
          simp [valsN, hi]
        · have hle_pre : redVNode K u1 ≤ pre.length := by
            have hsub_anc : ∀ (v1 y : ℕ), redIsVertex w K v1 = true →
                dyckIsProperAnc w (redVNode K v1) y = true → lo i ≤ y → y < lo i + len i →
                (lo i ≤ redVNode K v1 ∧ redVNode K v1 < lo i + len i) ∨
                  redVNode K v1 ≤ pre.length := by
              intro v1 y hv1 hpa hy1 hy2
              set x := redVNode K v1
              by_cases hxin : lo i ≤ x ∧ x < lo i + len i
              · exact Or.inl hxin
              · right
                simp only [dyckIsProperAnc_eq, decide_eq_true_eq] at hpa
                by_contra hgt
                have hgt' : pre.length < x := by omega
                have hlt_end : x < pre.length + (encOrderedTreeAux (.node cs)).length := by
                  have hb := hlo_bounds i hi; omega
                obtain ⟨j, hj, hj1, hj2⟩ := hfind_node v1 hv1 hgt' hlt_end
                have hjne : j ≠ i := fun hji => by subst hji; exact hxin ⟨hj1, hj2⟩
                have hjlt : j < i := by
                  by_contra hge
                  have hij : i < j := by omega
                  have := hdisj i j hij; omega
                set pre_j := pre ++ [true] ++ (cs.take j).flatMap encOrderedTreeAux
                set suf_j := (cs.drop (j + 1)).flatMap encOrderedTreeAux ++ [false] ++ suf
                have hw_j : w = pre_j ++ encOrderedTreeAux cs[j] ++ suf_j := by
                  dsimp only [pre_j, suf_j]; rw [hw]
                  exact encOrderedTreeAux_split_child pre suf cs j hj
                have hpre_j_len : pre_j.length = lo j := by
                  simp only [pre_j, lo, List.length_append, List.length_singleton]
                have hlen_j : len j = (encOrderedTreeAux cs[j]).length := by
                  dsimp only [len]; simp only [hj, ↓reduceDIte]
                have hmc_lo : dyckMatchClose w (lo j) = lo j + len j - 1 := by
                  rw [← hpre_j_len, hw_j, dyckMatchClose_subtree, hpre_j_len, hlen_j]
                by_cases hxeq : x = lo j
                · rw [hxeq, hmc_lo] at hpa
                  have := hdisj j i hjlt; omega
                · have hpa_jx : dyckIsProperAnc w (lo j) x = true := by
                    have hx_lt_cl : x < lo j + len j - 1 := by
                      by_contra hge2
                      have hxe : x = lo j + len j - 1 := by omega
                      have hfalse : w[x]? = some false := by
                        rw [hw_j, List.append_assoc, List.getElem?_append_right (by omega),
                          List.getElem?_append_left (by omega)]
                        have hsub : x - pre_j.length = (encOrderedTreeAux cs[j]).length - 1 := by
                          omega
                        rw [hsub]
                        cases hcsj : cs[j] with
                        | node cs2 =>
                          simp only [encOrderedTreeAux_node]
                          have h1' : (true :: (cs2.flatMap encOrderedTreeAux ++ [false])).length -
                              1 = (cs2.flatMap encOrderedTreeAux).length + 1 := by simp
                          rw [h1', List.getElem?_cons_succ, List.getElem?_append_right le_rfl,
                            Nat.sub_self]; rfl
                      have hnx := (redIsVertex_iff.1 hv1).2.1
                      simp only [dyckIsNode_eq] at hnx; rw [hfalse] at hnx; cases hnx
                    simp only [dyckIsProperAnc_eq, hmc_lo, decide_eq_true_eq]; omega
                  have hnx := (redIsVertex_iff.1 hv1).2.1
                  have hnoj : dyckIsNode w (lo j) = true := by
                    rw [← hpre_j_len, hw_j]; exact dyckIsNode_subtree pre_j suf_j cs[j]
                  have hlo_j_lt : lo j < w.length := by
                    rw [← hpre_j_len, hw_j]; simp only [List.length_append]
                    have := encOrderedTreeAux_len_ge_two cs[j]; omega
                  have hpa_jy : dyckIsProperAnc w (lo j) y = true :=
                    dyckIsProperAnc_trans hlo_j_lt hnoj hnx hpa_jx
                      (by simp only [dyckIsProperAnc_eq, decide_eq_true_eq]; exact hpa)
                  simp only [dyckIsProperAnc_eq, hmc_lo, decide_eq_true_eq] at hpa_jy
                  have := hdisj j i hjlt; omega
            simp only [Bool.or_eq_true] at hhe
            rcases hhe.2 with (hco | hnd) | hacc_e
            · simp only [redIsConondetEdge_eq] at hco
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hco
              have hv2' := redIsVertex_iff.1 hhe.1.2
              have hv2_lt := redVNode_lt_of_lt_redMaxV hv2'.1
              have hpa := dyckParent_properAnc hv2_lt hv2'.2.1 hco.1.2
              rw [hco.2] at hpa
              exact (hsub_anc u1 _ hhe.1.1 hpa h1 h2).resolve_left hin1
            · simp only [redIsNondetEdge_eq] at hnd
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hnd
              exact absurd ⟨by omega, by omega⟩ hin1
            · simp only [redIsAccEdge_eq] at hacc_e
              simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hacc_e
              rcases hacc_e.2 with ⟨hn1, _⟩ | hpa
              · exact absurd ⟨by omega, by omega⟩ hin1
              · exact (hsub_anc u1 _ hhe.1.1 hpa h1 h2).resolve_left hin1
          have hout_all : ∀ j < cs.length,
              ¬ (lo j ≤ redVNode K u1 ∧ redVNode K u1 < lo j + len j) := fun j hj hin => by
            have := (hlo_bounds j hj).1; omega
          dsimp only [val]
          rw [glueChildren_outside K val₀ lo len valsN cs.length u1 hout_all,
            (hvals ⟨i, hi⟩).1 u1 hin1]
      rw [heq1, heq2]
      exact (hvals ⟨i, hi⟩).2.2 u1 u2 hedge h1 h2
termination_by sub => sizeOf sub
decreasing_by exact orderedTree_sizeOf_child hi

/-- Forward correctness of `redMap`: if `a ∈ A` for a regular AROSM `M` with tree family `Tfam`
and bounds `(f, d)`, then `redMap M enc κ Tfam f d a ∈ BinCSPTD`. -/
public theorem redMap_mem_of_mem {k : ℕ} {State α : Type} [Fintype State]
    (M : AROSM k State) {enc : α ↪ List Bool} {κ : α → ℕ} {A : Set α}
    {Tfam : ℕ × ℕ → OrderedTree} {f : ℕ → ℕ} {d : ℕ}
    (hdepth : ∀ n k', (Tfam (n, k')).depth ≤ f k')
    (hcomp : ∀ a : α, a ∈ A →
      ∃ T : ForallCompTree M (enc a) (M.initCfg (enc a)), T.Accepting ∧
        T.contraction = Tfam ((enc a).length, κ a) ∧
        T.workingSpace ≤ f (κ a) + d * (Nat.log2 (enc a).length + 1) ∧
        T.stackSize ≤ f (κ a) * (Nat.log2 (enc a).length + 1) ∧
        T.nondeterminism ≤ f (κ a) * (Nat.log2 (enc a).length + 1) ∧
        T.conondeterminism ≤ f (κ a) + d * (Nat.log2 (enc a).length + 1) ∧
        T.alternation ≤ f (κ a))
    {a : α} (ha : a ∈ A) :
    redMap M enc κ Tfam f d a ∈ BinCSPTD := by
  set input := enc a
  obtain ⟨T, hacc, hcon, hsp, hst, hnd, hco, halt⟩ := hcomp a ha
  set L := Nat.log2 input.length + 1
  set S := f (κ a) + d * L
  set K := max (f (κ a)) 1
  set T₀ := Tfam (input.length, κ a)
  set w := encOrderedTree T₀
  set Ncfg := cfgCount (Fintype.card State) k input.length S
  -- First rule out `f (κ a) = 0`: every accepting tree has a leaf with `finalIndex < stackSize`
  have hf_pos : 1 ≤ f (κ a) := by
    by_contra hlt
    have hf0 : f (κ a) = 0 := by omega
    obtain ⟨c_l, hcl_len, hcl_acc⟩ := forallCompTree_leaf_of_accepting T hacc
    have hfi_lt := getD_true_imp_lt_length hcl_acc
    rw [hf0, zero_mul] at hst
    omega
  have hK_eq : K = f (κ a) := max_eq_left hf_pos
  have hK : 1 ≤ K := by omega
  have hdepth_le : T₀.depth ≤ K := by rw [hK_eq]; exact hdepth input.length (κ a)
  have hI_eq : redMap M enc κ Tfam f d a =
      redBuildBinCSPTD M input S S L K (K * L) K T₀ := by
    simp only [redMap_eq, redOfPair_eq]
    simp only [input, L, S, K, T₀, hK_eq]
  rw [hI_eq]
  refine ⟨redBuildBinCSPTD_forest_isValidFor M input S S L K (K * L) K hK hdepth_le, ?_⟩
  -- Build the initial root assignment `val₀`
  let val₀ : ℕ → DomTuple := fun _ => redInitDom M input.length S
  have hinit_supp : SupportedIn S (M.initCfg input) := supportedIn_init M input S
  have hinit_cfg : encodeCfg M S (M.initCfg input) = (redInitDom M input.length S).cfg :=
    encodeCfg_init M input S
  have hinit_valid : (redInitDom M input.length S).IsValid Ncfg L (K * L) S K := by
    refine ⟨⟨?_, ?_, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      by simp [redInitDom_eq]⟩, le_rfl, by simp [redInitDom_eq, pushLen_eq]⟩
    · rw [← hinit_cfg]; exact encodeCfg_lt M hinit_supp
    · simp only [redInitDom_eq]; have : 1 < 2 ^ 1 := by norm_num
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
  -- Split on `T₀ = .node cs`
  cases hT0 : T₀ with
  | node cs =>
    have hcon_eq : T.contraction = .node cs := hcon.trans hT0
    have hcol_eq : T.collectFromUnivBlock = cs := OrderedTree.node.inj hcon_eq
    have hcs_ne : cs ≠ [] := by rw [← hcol_eq]; exact collectFromUnivBlock_ne_nil T
    have hw_eq : w = [] ++ encOrderedTreeAux (.node cs) ++ [] := by
      simp [w, hT0, encOrderedTree_apply]
    have hnot_leaf0 : dyckIsLeaf w 0 = false := by
      have h := dyckIsLeaf_subtree [] [] cs
      rw [show [] ++ encOrderedTreeAux (.node cs) ++ [] = w from hw_eq.symm] at h
      simpa [hcs_ne] using h
    have hinit_dom : redInDom M input.length S S Ncfg L (K * L) (K * L) K w K (redVId K 0 0)
        (packDom Ncfg L (K * L) S K (redInitDom M input.length S)) = true :=
      redInDom_of_isValid M hinit_valid (fun _ => rfl) (fun ⟨_, hleaf⟩ => by
        rw [redVNode_redVId (redSlotCount_pos K), hnot_leaf0] at hleaf; cases hleaf)
    have hdom_anc0 : ∀ u1, redIsVertex w K u1 = true →
        (u1 = redVId K ([] : List Bool).length 0 ∨
          (redVNode K u1 = ([] : List Bool).length ∧ 1 ≤ redVSlot K u1) ∨
          dyckIsProperAnc w (redVNode K u1) ([] : List Bool).length = true) →
        (val₀ u1).InRange Ncfg L (K * L) S K ∧
        redInDom M input.length S S Ncfg L (K * L) (K * L) K w K u1
          (packDom Ncfg L (K * L) S K (val₀ u1)) = true := by
      intro u1 hu1 hanc
      have hu1' := redIsVertex_iff.1 hu1
      simp only [List.length_nil] at hanc
      rcases hanc with rfl | ⟨hn, hs⟩ | hpa
      · exact ⟨hinit_valid.1, hinit_dom⟩
      · rcases hu1'.2.2 with hne0 | hs0
        · exact absurd hn hne0
        · omega
      · simp [dyckIsProperAnc_eq] at hpa
    have halt0 : (val₀ (redVId K ([] : List Bool).length 0)).alt +
        T.alternationAux (domPolToOption (val₀ (redVId K ([] : List Bool).length 0)).pol) ≤ K := by
      simp only [val₀, redInitDom_eq, domPolToOption_zero, Nat.zero_add]
      rw [hK_eq]; exact halt
    have hst' : T.stackSize ≤ K * L := by rw [hK_eq]; exact hst
    have hnd' : (val₀ (redVId K ([] : List Bool).length 0)).nE + T.nondeterminism ≤ K * L := by
      simp only [val₀, redInitDom_eq, Nat.zero_add]; rw [hK_eq]; exact hnd
    have hco' : (val₀ (redVId K ([] : List Bool).length 0)).nU + T.conondeterminism ≤ S := by
      simp only [val₀, redInitDom_eq, Nat.zero_add]; exact hco
    have hw_root : encOrderedTree (.node cs) = [] ++ encOrderedTreeAux (.node cs) ++ [] := by
      simp [encOrderedTree_apply]
    obtain ⟨val, hval_out, hval_dom, hval_edge⟩ :=
      redForward_univ M hK (T₀ := .node cs) (.node cs) [] [] cs rfl hcs_ne hw_root val₀
        (M.initCfg input) T hcol_eq hacc hinit_supp hinit_cfg rfl hinit_valid hsp hst' hnd' hco'
        halt0 (stackChunksOk_root M rfl) (by simpa [w, hT0] using hdom_anc0)
    have hedge_ok : ∀ u1 u2, redHasEdge (encOrderedTree (.node cs)) K u1 u2 = true →
        ((u1, u2), (packDom Ncfg L (K * L) S K (val u1), packDom Ncfg L (K * L) S K (val u2))) ∈
          (redBuildBinCSPTD M input S S L K (K * L) K (.node cs)).csp.constraints := by
      intro u1 u2 he
      have hhe := he
      simp only [redHasEdge_eq] at hhe; simp only [Bool.and_eq_true, Bool.or_eq_true] at hhe
      have hu2_lt : redVNode K u2 < (encOrderedTreeAux (.node cs)).length := by
        have := redVNode_lt_of_lt_redMaxV (redIsVertex_iff.1 hhe.1.2).1
        simpa [encOrderedTree_apply] using this
      have hu2_pos : 0 < redVNode K u2 := by
        rcases hhe.2 with (hco_e | hnd_e) | hacc_e
        · simp only [redIsConondetEdge_eq] at hco_e
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hco_e; omega
        · simp only [redIsNondetEdge_eq] at hnd_e
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hnd_e; omega
        · simp only [redIsAccEdge_eq] at hacc_e
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc_e
          by_contra h0
          have hnu0 : redVNode K u2 = 0 := by omega
          have hleaf2 := hacc_e.1.2
          rw [hnu0] at hleaf2
          have hnl : dyckIsLeaf (encOrderedTree (.node cs)) 0 = false := by
            simpa [w, hT0] using hnot_leaf0
          rw [hnl] at hleaf2; cases hleaf2
      rw [mem_redBuild_constraints]
      exact hval_edge u1 u2 he (by simp only [List.length_nil]; exact hu2_pos)
        (by simp only [List.length_nil, zero_add]; exact hu2_lt)
    refine ⟨fun u => packDom Ncfg L (K * L) S K (val u), ?_, ?_⟩
    · intro u hu
      rw [mem_redBuild_vertices] at hu
      rw [mem_redBuild_domains]
      refine ⟨hu, ?_⟩
      have hu_lt : redVNode K u < (encOrderedTreeAux (.node cs)).length := by
        have := redVNode_lt_of_lt_redMaxV (redIsVertex_iff.1 hu).1
        simpa [encOrderedTree_apply] using this
      by_cases hnu0 : redVNode K u = 0
      · have hs0 : redVSlot K u = 0 := by
          rcases (redIsVertex_iff.1 hu).2.2 with hne | hs0
          · exact absurd hnu0 hne
          · exact hs0
        have hu_eq : u = redVId K 0 0 := by
          calc u = redVId K (redVNode K u) (redVSlot K u) := (redVId_decomp K u).symm
            _ = redVId K 0 0 := by rw [hnu0, hs0]
        rw [hu_eq]
        dsimp only
        rw [hval_out (redVId K 0 0) (by simp [redVNode_redVId (redSlotCount_pos K)])]
        simpa [w, hT0, val₀] using hinit_dom
      · exact hval_dom u (by simpa [w, hT0] using hu) (by simp; omega)
          (by simp only [List.length_nil, zero_add]; exact hu_lt)
    · intro u1 _ u2 _ hadj
      rw [Graph.toSimpleGraph_adj] at hadj
      rcases hadj.2 with he | he
      · rw [mem_redBuild_edges] at he
        exact Or.inl (hedge_ok u1 u2 he)
      · rw [mem_redBuild_edges] at he
        exact Or.inr (hedge_ok u2 u1 he)

end Papers.arxiv_2208_12543
