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


import Papers.arxiv_2208_06689.Defs
public import Papers.arxiv_2208_06689.HCConstructionState
public import Papers.arxiv_2208_06689.HCConstructionStep

/-!
# Per-Slice State Machine and Invariants for Proposition 10 (`main.tex:173-262`)

This module implements the computable per-slice diagonalization state machine `sliceState`
(interesting and uninteresting steps) and proves preservation of the structural, disjointness,
uncolorability, growth, and edge-completion invariants (`SliceInv`, `sliceState_inv`,
`sliceState_ext`, `sliceState_vp_mono`, `sliceState_v_lt`, `sliceState_e_lt`,
`sliceState_e_true`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2208_06689

/-- Whether every tracked path in `st.paths` currently passes `pathColorOk` under code `t` at
stage `m`. -/
def isInteresting {Δ : ℕ} (L : FinLCL Δ) (t m : ℕ) (st : SliceState) : Bool :=
  st.paths.all (pathColorOk L t m st.g)

private lemma primrec_isInteresting {Δ : ℕ} (L : FinLCL Δ) :
    Primrec (fun a : (ℕ × ℕ) × SliceState ↦ isInteresting L a.1.1 a.1.2 a.2) :=
  hc_primrec_list_all (primrec_sliceState_paths.comp Primrec.snd)
    ((primrec_pathColorOk L).comp (Primrec.pair
      (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (primrec_sliceState_g.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd)).to₂

/-- Collect one vertex of color `d` from each path in `st.paths` that contains one. -/
private def bucketOf {Δ : ℕ} (L : FinLCL Δ) (t m : ℕ) (st : SliceState) (d : ℕ) : List ℕ :=
  st.paths.filterMap fun p ↦ p.1.find? fun v ↦ vertColorIdx L t m st.g v == some d

private lemma primrec_opt_nat_beq : Primrec₂ (fun a b : Option ℕ ↦ a == b) :=
  Primrec.beq.of_eq fun a b ↦ by cases a <;> cases b <;> simp

private lemma primrec_bucketOf {Δ : ℕ} (L : FinLCL Δ) :
    Primrec (fun a : ((ℕ × ℕ) × SliceState) × ℕ ↦ bucketOf L a.1.1.1 a.1.1.2 a.1.2 a.2) :=
  Primrec.listFilterMap (primrec_sliceState_paths.comp (Primrec.snd.comp Primrec.fst))
    (hc_primrec_list_find? (Primrec.fst.comp Primrec.snd)
      (primrec_opt_nat_beq.comp
        ((primrec_vertColorIdx L).comp (Primrec.pair
          (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.pair
            (primrec_sliceState_g.comp
              (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
            Primrec.snd)))
        (Primrec.option_some.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).to₂).to₂

/-- Pick a color `d < L.nV` outside `st.vPrime` maximizing `(bucketOf L t m st d).length`. -/
private def bestFreshColor {Δ : ℕ} (L : FinLCL Δ) (t m : ℕ) (st : SliceState) : ℕ :=
  let cands := (List.range L.nV).filter fun c ↦ !(st.vPrime.any (· == c))
  cands.foldl (fun best c ↦
    if decide ((bucketOf L t m st best).length < (bucketOf L t m st c).length) then c else best)
    ((cands[0]?).getD 0)

private lemma primrec_bestFreshColor {Δ : ℕ} (L : FinLCL Δ) :
    Primrec (fun a : (ℕ × ℕ) × SliceState ↦ bestFreshColor L a.1.1 a.1.2 a.2) := by
  let A := (ℕ × ℕ) × SliceState
  let hcands : Primrec (fun a : A ↦ (List.range L.nV).filter fun c ↦ !(a.2.vPrime.any (· == c))) :=
    hc_primrec_list_filter (Primrec.const (List.range L.nV))
      (Primrec.not.comp (hc_primrec_list_any
        (primrec_sliceState_vPrime.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.beq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂)).to₂
  let hinit := Primrec.option_getD.comp (Primrec.list_getElem?.comp hcands (Primrec.const 0))
    (Primrec.const 0)
  let hstep : Primrec (fun p : A × (ℕ × ℕ) ↦
      if decide ((bucketOf L p.1.1.1 p.1.1.2 p.1.2 p.2.1).length <
        (bucketOf L p.1.1.1 p.1.1.2 p.1.2 p.2.2).length) then p.2.2 else p.2.1) :=
    hc_primrec_ite_bool
      (hc_primrec_nat_lt.comp
        (Primrec.list_length.comp ((primrec_bucketOf L).comp
          (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd))))
        (Primrec.list_length.comp ((primrec_bucketOf L).comp
          (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd)))))
      (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
  exact Primrec.list_foldl hcands hinit hstep.to₂

/-- Total boolean bad-length predicate for unbounded search `findBadLen`. -/
private def isBadLen {Δ : ℕ} (L : FinLCL Δ) (W : BadWitnessTable L)
    (vp : List ℕ) (B l : ℕ) : Bool :=
  if vp.isEmpty || !(vp.all fun c ↦ decide (c < L.nV)) then true
  else
    let q := (W.table[vpMask L.nV vp]?).getD (0, 0, 0, 0)
    decide (B ≤ l) && decide (1 ≤ l) && !(pathColorableDP L vp q.2.1 q.2.2.2 l)

private lemma primrec_isBadLen {Δ : ℕ} (L : FinLCL Δ) (W : BadWitnessTable L) :
    Primrec₂ (fun (p : List ℕ × ℕ) (l : ℕ) ↦ isBadLen L W p.1 p.2 l) := by
  let hvp : Primrec (fun a : (List ℕ × ℕ) × ℕ ↦ a.1.1) := Primrec.fst.comp Primrec.fst
  let hB : Primrec (fun a : (List ℕ × ℕ) × ℕ ↦ a.1.2) := Primrec.snd.comp Primrec.fst
  let hl : Primrec (fun a : (List ℕ × ℕ) × ℕ ↦ a.2) := Primrec.snd
  let hguard := Primrec.or.comp
    (Primrec.beq.comp (Primrec.list_length.comp hvp) (Primrec.const 0))
    (Primrec.not.comp (hc_primrec_list_all hvp
      (hc_primrec_nat_lt.comp Primrec.snd (Primrec.const L.nV)).to₂))
  let hq := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (Primrec.const W.table) ((primrec_vpMask L.nV).comp hvp))
    (Primrec.const (0, 0, 0, 0))
  have hbody := Primrec.and.comp
    (Primrec.and.comp ((Primrec.nat_le.comp hB hl).decide)
      ((Primrec.nat_le.comp (Primrec.const 1) hl).decide))
    (Primrec.not.comp ((primrec_pathColorableDP L).comp
      (Primrec.pair hvp (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp hq))
        (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hq))) hl)))))
  exact (hc_primrec_ite_bool hguard (Primrec.const true) hbody).of_eq fun a ↦ by
    cases h : a.1.1 <;> simp [isBadLen, h]

private lemma exists_isBadLen {Δ : ℕ} (L : FinLCL Δ) (W : BadWitnessTable L)
    (vp : List ℕ) (B : ℕ) : ∃ l, isBadLen L W vp B l = true := by
  by_cases hbad : (vp.isEmpty || !(vp.all fun c ↦ decide (c < L.nV))) = true
  · exact ⟨0, by simp [isBadLen, hbad]⟩
  · have hne : vp ≠ [] := by intro h; subst h; simp at hbad
    have hvp : ∀ c ∈ vp, c < L.nV := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_false, not_or, not_exists,
        not_and] at hbad
      exact fun c hc ↦ of_decide_eq_true (Classical.not_not.mp (hbad.2 c hc))
    obtain ⟨l, hlB, hl1, hdp⟩ := (W.spec vp hne hvp).2.2.2.2 B
    refine ⟨l, ?_⟩
    simp only [isBadLen, hbad, Bool.false_eq_true, ↓reduceIte,
      List.getElem?_eq_getElem (W.table_len.symm ▸ vpMask_lt L.nV vp), Option.getD_some,
      hlB, hl1, decide_true, Bool.true_and, hdp, Bool.not_false]

private noncomputable def findBadLen {Δ : ℕ} (L : FinLCL Δ) (W : BadWitnessTable L)
    (vp : List ℕ) (B : ℕ) : ℕ :=
  Nat.find (exists_isBadLen L W vp B)

private lemma computable_findBadLen {Δ : ℕ} (L : FinLCL Δ) (W : BadWitnessTable L) :
    Computable (fun p : List ℕ × ℕ ↦ findBadLen L W p.1 p.2) :=
  hc_computable_nat_find (primrec_isBadLen L W).to_comp (fun p ↦ exists_isBadLen L W p.1 p.2)

/-- First incident edge of `v` in `g` whose `evalCol` equals `some col`. -/
private def findColEdge (q t m : ℕ) (g : FinGraph) (v col : ℕ) : ℕ :=
  (((g.vEdges[v]?).getD []).find? fun e ↦ evalCol q t m v e == some col).getD 0

private lemma primrec_findColEdge (q : ℕ) :
    Primrec (fun a : ((ℕ × ℕ) × FinGraph) × (ℕ × ℕ) ↦
      findColEdge q a.1.1.1 a.1.1.2 a.1.2 a.2.1 a.2.2) := by
  let ht : Primrec (fun a : ((ℕ × ℕ) × FinGraph) × (ℕ × ℕ) ↦ a.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  let hm : Primrec (fun a : ((ℕ × ℕ) × FinGraph) × (ℕ × ℕ) ↦ a.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let hg : Primrec (fun a : ((ℕ × ℕ) × FinGraph) × (ℕ × ℕ) ↦ a.1.2) :=
    Primrec.snd.comp Primrec.fst
  let hv : Primrec (fun a : ((ℕ × ℕ) × FinGraph) × (ℕ × ℕ) ↦ a.2.1) :=
    Primrec.fst.comp Primrec.snd
  let hcol : Primrec (fun a : ((ℕ × ℕ) × FinGraph) × (ℕ × ℕ) ↦ a.2.2) :=
    Primrec.snd.comp Primrec.snd
  exact Primrec.option_getD.comp (hc_primrec_list_find?
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp (primrec_finGraph_vEdges.comp hg) hv)
      (Primrec.const []))
    (primrec_opt_nat_beq.comp ((primrec_evalCol q).comp (Primrec.pair
      (Primrec.pair (ht.comp Primrec.fst) (hm.comp Primrec.fst))
      (Primrec.pair (hv.comp Primrec.fst) Primrec.snd)))
      (Primrec.option_some.comp (hcol.comp Primrec.fst))).to₂) (Primrec.const 0)

/-- Bridge one pair `(v, w)` starting along half-edges colored `α` and `β`. -/
private noncomputable def bridgeOnePath {Δ : ℕ} (L : FinLCL Δ) (W : BadWitnessTable L)
    (t m : ℕ) (vpNew : List ℕ) (α β : ℕ) (g : FinGraph) (v w : ℕ) :
    FinGraph × (List ℕ × List ℕ) :=
  let e₁ := findColEdge L.q t m g v α
  let e₂ := findColEdge L.q t m g w β
  let w₁ := findVirtualWalk g v e₁
  let w₂ := findVirtualWalk g w e₂
  let l := findBadLen L W vpNew (w₁.2.1.length + w₂.2.1.length + 2)
  let s := l - w₁.2.1.length - w₂.2.1.length - 1
  let br := bridgeVirtual Δ g w₁.2.2 w₂.2.2 s
  (br.1, (w₁.1 ++ br.2.1 ++ w₂.1.reverse, w₁.2.1 ++ br.2.2 ++ w₂.2.1.reverse))

private lemma computable_bridgeOnePath {Δ : ℕ} (L : FinLCL Δ) (W : BadWitnessTable L) :
    Computable (fun a : ((ℕ × ℕ) × (List ℕ × ℕ × ℕ)) × (FinGraph × ℕ × ℕ) ↦
      bridgeOnePath L W a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2.1 a.2.2.1 a.2.2.2) := by
  let htm : Primrec (fun a : ((ℕ × ℕ) × (List ℕ × ℕ × ℕ)) × (FinGraph × ℕ × ℕ) ↦ a.1.1) :=
    Primrec.fst.comp Primrec.fst
  let hvp : Primrec (fun a : ((ℕ × ℕ) × (List ℕ × ℕ × ℕ)) × (FinGraph × ℕ × ℕ) ↦ a.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  let hα : Primrec (fun a : ((ℕ × ℕ) × (List ℕ × ℕ × ℕ)) × (FinGraph × ℕ × ℕ) ↦ a.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  let hβ : Primrec (fun a : ((ℕ × ℕ) × (List ℕ × ℕ × ℕ)) × (FinGraph × ℕ × ℕ) ↦ a.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  let hg : Primrec (fun a : ((ℕ × ℕ) × (List ℕ × ℕ × ℕ)) × (FinGraph × ℕ × ℕ) ↦ a.2.1) :=
    Primrec.fst.comp Primrec.snd
  let hv : Primrec (fun a : ((ℕ × ℕ) × (List ℕ × ℕ × ℕ)) × (FinGraph × ℕ × ℕ) ↦ a.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  let hw : Primrec (fun a : ((ℕ × ℕ) × (List ℕ × ℕ × ℕ)) × (FinGraph × ℕ × ℕ) ↦ a.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  let he₁ := (primrec_findColEdge L.q).comp
    (Primrec.pair (Primrec.pair htm hg) (Primrec.pair hv hα))
  let he₂ := (primrec_findColEdge L.q).comp
    (Primrec.pair (Primrec.pair htm hg) (Primrec.pair hw hβ))
  let hw₁ := primrec_findVirtualWalk.comp (Primrec.pair hg (Primrec.pair hv he₁))
  let hw₂ := primrec_findVirtualWalk.comp (Primrec.pair hg (Primrec.pair hw he₂))
  let hlen₁ := Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp hw₁))
  let hlen₂ := Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp hw₂))
  let hB := Primrec.nat_add.comp (Primrec.nat_add.comp hlen₁ hlen₂) (Primrec.const 2)
  let hl := (computable_findBadLen L W).comp (Computable.pair hvp.to_comp hB.to_comp)
  let hs := Primrec.nat_sub.to_comp.comp (Primrec.nat_sub.to_comp.comp
    (Primrec.nat_sub.to_comp.comp hl hlen₁.to_comp) hlen₂.to_comp) (Computable.const 1)
  let hbr := (primrec_bridgeVirtual Δ).to_comp.comp (Computable.pair hg.to_comp
    (Computable.pair (Primrec.snd.comp (Primrec.snd.comp hw₁)).to_comp
      (Computable.pair (Primrec.snd.comp (Primrec.snd.comp hw₂)).to_comp hs)))
  exact Computable.pair (Computable.fst.comp hbr)
    (Computable.pair
      (Computable.list_append.comp
        (Computable.list_append.comp (Primrec.fst.comp hw₁).to_comp
          (Computable.fst.comp (Computable.snd.comp hbr)))
        (Computable.list_reverse.comp (Primrec.fst.comp hw₂).to_comp))
      (Computable.list_append.comp
        (Computable.list_append.comp (Primrec.fst.comp (Primrec.snd.comp hw₁)).to_comp
          (Computable.snd.comp (Computable.snd.comp hbr)))
        (Computable.list_reverse.comp (Primrec.fst.comp (Primrec.snd.comp hw₂)).to_comp)))

/-- Iteratively bridge the first `k` pairs `(vList[i], wList[i])`. -/
private noncomputable def bridgeLoop {Δ : ℕ} (L : FinLCL Δ) (W : BadWitnessTable L)
    (t m : ℕ) (vpNew : List ℕ) (α β : ℕ) (vList wList : List ℕ) (g : FinGraph) :
    ℕ → FinGraph × List (List ℕ × List ℕ)
  | 0 => (g, [])
  | k + 1 =>
    let prev := bridgeLoop L W t m vpNew α β vList wList g k
    let res := bridgeOnePath L W t m vpNew α β prev.1 ((vList[k]?).getD 0) ((wList[k]?).getD 0)
    (res.1, res.2 :: prev.2)

private lemma computable_bridgeLoop {Δ : ℕ} (L : FinLCL Δ) (W : BadWitnessTable L) :
    Computable (fun a : (((ℕ × ℕ) × (List ℕ × ℕ × ℕ)) × (List ℕ × List ℕ × FinGraph)) × ℕ ↦
      bridgeLoop L W a.1.1.1.1 a.1.1.1.2 a.1.1.2.1 a.1.1.2.2.1 a.1.1.2.2.2
        a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2) := by
  let A := (((ℕ × ℕ) × (List ℕ × ℕ × ℕ)) × (List ℕ × List ℕ × FinGraph)) × ℕ
  let S := FinGraph × List (List ℕ × List ℕ)
  have hstep : Computable (fun p : A × (ℕ × S) ↦
      let res := bridgeOnePath L W p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2.1 p.1.1.1.2.2.1 p.1.1.1.2.2.2
        p.2.2.1 ((p.1.1.2.1[p.2.1]?).getD 0) ((p.1.1.2.2.1[p.2.1]?).getD 0)
      (res.1, res.2 :: p.2.2.2)) := by
    let hp1 : Computable (fun p : A × (ℕ × S) ↦ p.1.1.1) :=
      Computable.fst.comp (Computable.fst.comp Computable.fst)
    let hg : Computable (fun p : A × (ℕ × S) ↦ p.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    let hv : Computable (fun p : A × (ℕ × S) ↦ (p.1.1.2.1[p.2.1]?).getD 0) :=
      Computable.option_getD (Computable.list_getElem?.comp
        (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        (Computable.fst.comp Computable.snd)) (Computable.const 0)
    let hw : Computable (fun p : A × (ℕ × S) ↦ (p.1.1.2.2.1[p.2.1]?).getD 0) :=
      Computable.option_getD (Computable.list_getElem?.comp
        (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
          (Computable.fst.comp Computable.fst))))
        (Computable.fst.comp Computable.snd)) (Computable.const 0)
    let hres := (computable_bridgeOnePath L W).comp
      (Computable.pair hp1 (Computable.pair hg (Computable.pair hv hw)))
    exact Computable.pair (Computable.fst.comp hres)
      (Computable.list_cons.comp (Computable.snd.comp hres)
        (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  refine (Computable.nat_rec Computable.snd
    (Computable.pair (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      Computable.fst))) (Computable.const ([] : List (List ℕ × List ℕ)))) hstep.to₂).of_eq
    fun a ↦ ?_
  suffices ∀ k, Nat.rec (motive := fun _ ↦ S)
      (a.1.2.2.2, []) (fun y ih ↦
        let res := bridgeOnePath L W a.1.1.1.1 a.1.1.1.2 a.1.1.2.1 a.1.1.2.2.1 a.1.1.2.2.2
          ih.1 ((a.1.2.1[y]?).getD 0) ((a.1.2.2.1[y]?).getD 0)
        (res.1, res.2 :: ih.2)) k =
      bridgeLoop L W a.1.1.1.1 a.1.1.1.2 a.1.1.2.1 a.1.1.2.2.1 a.1.1.2.2.2
        a.1.2.1 a.1.2.2.1 a.1.2.2.2 k from this a.2
  intro k; induction k with | zero => rfl | succ k ih => simp [bridgeLoop, ih]

/-- Interesting stage update. -/
private noncomputable def interestingStep {Δ : ℕ} (L : FinLCL Δ) (W : BadWitnessTable L)
    (t m : ℕ) (st : SliceState) : SliceState :=
  let d := bestFreshColor L t m st
  let vpNew := d :: st.vPrime
  let ysAll := st.ys.set d (bucketOf L t m st d)
  let q := (W.table[vpMask L.nV vpNew]?).getD (0, 0, 0, 0)
  let m' := st.paths.length / (3 * L.nV)
  let vList := ((ysAll[q.1]?).getD []).take m'
  let wList := (((ysAll[q.2.2.1]?).getD []).drop m').take m'
  let ysNew := ysAll.map fun l ↦ (l.drop (2 * m')).take m'
  let built := bridgeLoop L W t m vpNew q.2.1 q.2.2.2 vList wList st.g m'
  ⟨built.1, vpNew, built.2, ysNew⟩

private lemma computable_interestingStep {Δ : ℕ} (L : FinLCL Δ) (W : BadWitnessTable L) :
    Computable (fun a : (ℕ × ℕ) × SliceState ↦ interestingStep L W a.1.1 a.1.2 a.2) := by
  let A := (ℕ × ℕ) × SliceState
  let htm : Computable (fun a : A ↦ a.1) := Computable.fst
  let hd : Primrec (fun a : A ↦ bestFreshColor L a.1.1 a.1.2 a.2) := primrec_bestFreshColor L
  let hvpNew : Primrec (fun a : A ↦ bestFreshColor L a.1.1 a.1.2 a.2 :: a.2.vPrime) :=
    Primrec.list_cons.comp hd (primrec_sliceState_vPrime.comp Primrec.snd)
  let hysAll : Primrec (fun a : A ↦
      a.2.ys.set (bestFreshColor L a.1.1 a.1.2 a.2)
        (bucketOf L a.1.1 a.1.2 a.2 (bestFreshColor L a.1.1 a.1.2 a.2))) :=
    Primrec.list_set.comp (primrec_sliceState_ys.comp Primrec.snd)
      (Primrec.pair hd ((primrec_bucketOf L).comp (Primrec.pair Primrec.id hd)))
  let hq := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (Primrec.const W.table) ((primrec_vpMask L.nV).comp hvpNew))
    (Primrec.const (0, 0, 0, 0))
  let hm' : Primrec (fun a : A ↦ a.2.paths.length / (3 * L.nV)) :=
    Primrec.nat_div.comp (Primrec.list_length.comp
      (primrec_sliceState_paths.comp Primrec.snd)) (Primrec.const (3 * L.nV))
  let hvList := Primrec.list_take.comp hm' (Primrec.option_getD.comp
    (Primrec.list_getElem?.comp hysAll (Primrec.fst.comp hq)) (Primrec.const []))
  let hwList := Primrec.list_take.comp hm' (Primrec.list_drop.comp hm' (Primrec.option_getD.comp
    (Primrec.list_getElem?.comp hysAll (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hq))))
    (Primrec.const [])))
  let hysNew := Primrec.list_map hysAll
    (Primrec.list_take.comp (hm'.comp Primrec.fst)
      (Primrec.list_drop.comp (Primrec.nat_mul.comp (Primrec.const 2) (hm'.comp Primrec.fst))
        Primrec.snd)).to₂
  let hbuilt := (computable_bridgeLoop L W).comp (Computable.pair
    (Computable.pair
      (Computable.pair htm
        (Computable.pair hvpNew.to_comp
          (Computable.pair (Primrec.fst.comp (Primrec.snd.comp hq)).to_comp
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hq))).to_comp)))
      (Computable.pair hvList.to_comp
        (Computable.pair hwList.to_comp (primrec_sliceState_g.comp Primrec.snd).to_comp)))
    hm'.to_comp)
  exact computable_sliceState_mk (Computable.fst.comp hbuilt) hvpNew.to_comp
    (Computable.snd.comp hbuilt) hysNew.to_comp

private noncomputable def sliceStep {Δ : ℕ} (L : FinLCL Δ) (W : BadWitnessTable L)
    (t m : ℕ) (st : SliceState) : SliceState :=
  if isInteresting L t m st then interestingStep L W t m st
  else ⟨uninterestingGraph Δ st.g, st.vPrime, st.paths, st.ys⟩

private def sliceInit (Δ : ℕ) (L : FinLCL Δ) : SliceState :=
  let n0 := (3 * L.nV) ^ L.nV
  ⟨initFinGraph Δ n0, [], (List.range n0).map (fun i ↦ ([i], [])), List.replicate L.nV []⟩

/-- The `m`-th diagonalization state in slice `t` for finite LCL `L` and witness table `W`. -/
noncomputable def sliceState {Δ : ℕ} (L : FinLCL Δ) (W : BadWitnessTable L)
    (t : ℕ) : ℕ → SliceState
  | 0 => sliceInit Δ L
  | m + 1 => sliceStep L W t m (sliceState L W t m)

lemma computable_sliceState {Δ : ℕ} (L : FinLCL Δ) (W : BadWitnessTable L) :
    Computable₂ (sliceState L W) := by
  have hstep : Computable (fun a : (ℕ × ℕ) × SliceState ↦ sliceStep L W a.1.1 a.1.2 a.2) :=
    computable_ite_bool (primrec_isInteresting L).to_comp (computable_interestingStep L W)
      (primrec_sliceState_mk ((primrec_uninterestingGraph Δ).comp
          (primrec_sliceState_g.comp Primrec.snd))
        (primrec_sliceState_vPrime.comp Primrec.snd)
        (primrec_sliceState_paths.comp Primrec.snd)
        (primrec_sliceState_ys.comp Primrec.snd)).to_comp
  refine (Computable.nat_rec Computable.snd (Computable.const (sliceInit Δ L))
    (hstep.comp (Computable.pair (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.fst.comp Computable.snd)) (Computable.snd.comp Computable.snd))).to₂).of_eq
    fun p ↦ ?_
  suffices ∀ m, Nat.rec (motive := fun _ ↦ SliceState) (sliceInit Δ L)
      (fun m st ↦ sliceStep L W p.1 m st) m = sliceState L W p.1 m from this p.2
  intro m; induction m with | zero => rfl | succ m ih => simp [sliceState, ih]

/-! ### Part 3b: Per-Slice Invariants and Growth Bounds -/

/-- The tracked connected-component identifier of vertex `v` in finite graph `g`. -/
def compOf (g : FinGraph) (v : ℕ) : ℕ := (g.comp[v]?).getD 0

private lemma compOf_eq {g : FinGraph} {v : ℕ} (hv : v < g.comp.length) :
    compOf g v = g.comp[v]'hv := by
  simp [compOf, List.getElem?_eq_getElem hv]

/-- A simple path `p = (vs, es)` inside a finite graph `g`. -/
structure ValidPath (g : FinGraph) (p : List ℕ × List ℕ) : Prop where
  len : p.1.length = p.2.length + 1
  nodup : p.1.Nodup
  v_lt : ∀ v ∈ p.1, v < g.nextV
  e_lt : ∀ e ∈ p.2, e < g.nextE
  adj : ∀ j (hj : j < p.2.length) (hv1 : j < p.1.length) (hv2 : j + 1 < p.1.length)
    (he : p.2[j]'hj < g.nextE),
    g.eEnds[p.2[j]'hj]'he = (p.1[j]'hv1, some (p.1[j + 1]'hv2)) ∨
    g.eEnds[p.2[j]'hj]'he = (p.1[j + 1]'hv2, some (p.1[j]'hv1))

private lemma ValidPath.mono {g₁ g₂ : FinGraph} {p : List ℕ × List ℕ}
    (hext : FinGraphExt g₁ g₂) (hp : ValidPath g₁ p) : ValidPath g₂ p where
  len := hp.len
  nodup := hp.nodup
  v_lt v hv := Nat.lt_of_lt_of_le (hp.v_lt v hv) hext.nextV_le
  e_lt e he := Nat.lt_of_lt_of_le (hp.e_lt e he) hext.nextE_le
  adj j hj hv1 hv2 he₂ := by
    have he₁ := hp.e_lt _ (List.getElem_mem hj)
    rcases hp.adj j hj hv1 hv2 he₁ with h | h
    · left; exact Prod.ext ((hext.eEnds_fst_eq _ he₁).trans (by rw [h]))
        (hext.eEnds_snd_mono _ he₁ _ (by rw [h]))
    · right; exact Prod.ext ((hext.eEnds_fst_eq _ he₁).trans (by rw [h]))
        (hext.eEnds_snd_mono _ he₁ _ (by rw [h]))

private lemma ValidPath.comp_eq {Δ : ℕ} {g : FinGraph} {p : List ℕ × List ℕ}
    (hg : FinGraphValid Δ g) (hp : ValidPath g p) :
    ∀ v ∈ p.1, compOf g v = compOf g (p.1.headD 0) := by
  have h0 : 0 < p.1.length := by rw [hp.len]; omega
  have hhead : p.1.headD 0 = p.1[0]'h0 := by
    rcases p with ⟨vs, es⟩; cases vs with | nil => simp at h0 | cons _ _ => rfl
  rw [hhead]
  suffices ∀ j (hj : j < p.1.length), compOf g (p.1[j]'hj) = compOf g (p.1[0]'h0) by
    intro v hv; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv; exact this j hj
  intro j; induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hj_e : j < p.2.length := by rw [hp.len] at hj; omega
    have hj_v : j < p.1.length := by omega
    have hv1 : p.1[j]'hj_v < g.comp.length := hg.comp_len ▸ hp.v_lt _ (List.getElem_mem hj_v)
    have hv2 : p.1[j + 1]'hj < g.comp.length := hg.comp_len ▸ hp.v_lt _ (List.getElem_mem hj)
    have hej : p.2[j]'hj_e < g.nextE := hp.e_lt _ (List.getElem_mem hj_e)
    have hcomp_step : g.comp[p.1[j]'hj_v]'hv1 = g.comp[p.1[j + 1]'hj]'hv2 := by
      rcases hp.adj j hj_e hj_v hj hej with h | h
      · exact hg.comp_adj _ hej _ _ h hv1 hv2
      · exact (hg.comp_adj _ hej _ _ h hv2 hv1).symm
    rw [compOf_eq hv2, ← hcomp_step, ← compOf_eq hv1, ih hj_v]

private lemma pathColorOk_vertices {Δ : ℕ} (L : FinLCL Δ) {t m : ℕ} {g : FinGraph}
    {p : List ℕ × List ℕ} (hp : ValidPath g p) (hok : pathColorOk L t m g p = true) :
    (∀ v ∈ p.1, ∃ c < L.nV, vertColorIdx L t m g v = some c) ∧
    (∀ j (hj : j < p.2.length) (hv1 : j < p.1.length) (hv2 : j + 1 < p.1.length),
      ∃ c1 c2, evalCol L.q t m (p.1[j]'hv1) (p.2[j]'hj) = some c1 ∧
        evalCol L.q t m (p.1[j + 1]'hv2) (p.2[j]'hj) = some c2 ∧ L.edgeOk c1 c2 = true) := by
  rw [pathColorOk_eq_true_iff] at hok
  refine ⟨fun v hv ↦ ?_, fun j hj hv1 hv2 ↦ ?_⟩
  · have h1 := hok.1 v hv
    cases hvc : vertColorIdx L t m g v with
    | none => simp [hvc] at h1
    | some c =>
      exact ⟨c, ((vertColorIdx_eq_some_iff L (hp.v_lt v hv)).mp hvc).1, rfl⟩
  · obtain ⟨c1, c2, hc1, hc2, hokE⟩ := hok.2 j hj
    simp only [List.getElem?_eq_getElem hv1, List.getElem?_eq_getElem hv2,
      List.getElem?_eq_getElem hj, Option.getD_some] at hc1 hc2
    exact ⟨c1, c2, hc1, hc2, hokE⟩

private lemma map_filterMap_sublist {α β γ : Type*} (l : List α) (f : α → Option β)
    (g : β → γ) (h : α → γ) (hgh : ∀ a ∈ l, ∀ b, f a = some b → g b = h a) :
    ((l.filterMap f).map g).Sublist (l.map h) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ih' := ih fun x hx b hfb ↦ hgh x (List.mem_cons_of_mem a hx) b hfb
    cases hfa : f a with
    | none => simp only [List.filterMap_cons_none hfa, List.map_cons]; exact List.Sublist.cons _ ih'
    | some b =>
      simp only [List.filterMap_cons_some hfa, List.map_cons]
      rw [hgh a (List.mem_cons_self ..) b hfa]
      exact List.Sublist.cons_cons _ ih'

private lemma sublist_flatMap_of_mem {α β : Type*} {l : List α} {a : α} (ha : a ∈ l)
    (f : α → List β) : (f a).Sublist (l.flatMap f) := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  simp only [List.flatMap_append, List.flatMap_cons]
  exact (List.sublist_append_left (f a) (l₂.flatMap f)).trans (List.sublist_append_right _ _)

private lemma flatMap_append3_perm {α β : Type*} (l : List α) (f₀ f₁ f₂ : α → List β) :
    (l.flatMap fun c ↦ f₀ c ++ f₁ c ++ f₂ c).Perm
      (l.flatMap f₀ ++ l.flatMap f₁ ++ l.flatMap f₂) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.append_assoc] at ih ⊢
    have h1 := ((ih.append_left (f₂ a)).append_left (f₁ a)).append_left (f₀ a)
    refine h1.trans ?_
    have h2 : (f₂ a ++ (rest.flatMap f₀ ++ (rest.flatMap f₁ ++ rest.flatMap f₂))).Perm
        (rest.flatMap f₀ ++ (rest.flatMap f₁ ++ (f₂ a ++ rest.flatMap f₂))) := by
      have h2a := List.perm_append_comm (l₁ := f₂ a) (l₂ := rest.flatMap f₀ ++ rest.flatMap f₁)
      have h2b := h2a.append_right (rest.flatMap f₂)
      have h2c : (f₂ a ++ rest.flatMap f₂).Perm (f₂ a ++ rest.flatMap f₂) := List.Perm.refl _
      simpa [List.append_assoc] using h2b
    have h3 : (f₁ a ++ (rest.flatMap f₀ ++ (rest.flatMap f₁ ++ (f₂ a ++ rest.flatMap f₂)))).Perm
        (rest.flatMap f₀ ++ (f₁ a ++ (rest.flatMap f₁ ++ (f₂ a ++ rest.flatMap f₂)))) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := f₁ a) (l₂ := rest.flatMap f₀)).append_right
          (rest.flatMap f₁ ++ (f₂ a ++ rest.flatMap f₂))
    exact ((h2.append_left _).trans h3).append_left _

private lemma nodup_three_blocks {α : Type*} (vp : List ℕ) (f : ℕ → List α) (g : α → ℕ)
    {a b m' : ℕ} (ha : a ∈ vp) (hb : b ∈ vp) (hnd : ((vp.flatMap f).map g).Nodup) :
    (((f a).take m' ++ ((f b).drop m').take m' ++
      vp.flatMap (fun c ↦ ((f c).drop (2 * m')).take m')).map g).Nodup := by
  let b₀ (c : ℕ) := (f c).take m'
  let b₁ (c : ℕ) := ((f c).drop m').take m'
  let b₂ (c : ℕ) := ((f c).drop (2 * m')).take m'
  have hsub_item : ∀ c, (b₀ c ++ b₁ c ++ b₂ c).Sublist (f c) := fun c ↦ by
    have htake : b₀ c ++ b₁ c ++ b₂ c = (f c).take (3 * m') := by
      dsimp only [b₀, b₁, b₂]
      rw [← List.take_add, show m' + m' = 2 * m' by omega, ← List.take_add,
        show 2 * m' + m' = 3 * m' by omega]
    rw [htake]; exact List.take_sublist _ _
  have hsub_all : (vp.flatMap fun c ↦ b₀ c ++ b₁ c ++ b₂ c).Sublist (vp.flatMap f) := by
    clear ha hb hnd
    induction vp with
    | nil => simp
    | cons x xs ih => simp only [List.flatMap_cons]; exact (hsub_item x).append ih
  have hnd_all : ((vp.flatMap fun c ↦ b₀ c ++ b₁ c ++ b₂ c).map g).Nodup :=
    hnd.sublist (hsub_all.map g)
  have hnd_perm : ((vp.flatMap b₀ ++ vp.flatMap b₁ ++ vp.flatMap b₂).map g).Nodup :=
    ((flatMap_append3_perm vp b₀ b₁ b₂).map g).nodup_iff.mp hnd_all
  have hsub_pick : (b₀ a ++ b₁ b ++ vp.flatMap b₂).Sublist
      (vp.flatMap b₀ ++ vp.flatMap b₁ ++ vp.flatMap b₂) :=
    ((sublist_flatMap_of_mem ha b₀).append (sublist_flatMap_of_mem hb b₁)).append
      (List.Sublist.refl _)
  exact hnd_perm.sublist (hsub_pick.map g)

private lemma bucketOf_spec {Δ : ℕ} (L : FinLCL Δ) {t m d : ℕ} {st : SliceState} {x : ℕ}
    (hx : x ∈ bucketOf L t m st d) :
    ∃ p ∈ st.paths, x ∈ p.1 ∧ vertColorIdx L t m st.g x = some d := by
  simp only [bucketOf, List.mem_filterMap] at hx
  rcases hx with ⟨p, hp, hfind⟩
  have hmem := List.mem_of_find?_eq_some hfind
  have hpred := List.find?_some hfind
  exact ⟨p, hp, hmem, beq_iff_eq.mp hpred⟩

private lemma bucketOf_comp_sublist {Δ : ℕ} (L : FinLCL Δ) {t m d : ℕ} {st : SliceState}
    (hg : FinGraphValid Δ st.g) (hpv : ∀ p ∈ st.paths, ValidPath st.g p) :
    ((bucketOf L t m st d).map (compOf st.g)).Sublist
      (st.paths.map fun p ↦ compOf st.g (p.1.headD 0)) :=
  map_filterMap_sublist st.paths _ (compOf st.g) (fun p ↦ compOf st.g (p.1.headD 0))
    fun p hp x hfind ↦ (hpv p hp).comp_eq hg x (List.mem_of_find?_eq_some hfind)

private lemma sum_filterMap_ge {α β : Type*} (cands : List ℕ) (f : α → ℕ → Option β)
    (ps : List α) (hcov : ∀ p ∈ ps, ∃ c ∈ cands, (f p c).isSome = true) :
    ps.length ≤ (cands.map fun c ↦ (ps.filterMap fun p ↦ f p c).length).sum := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
    have hih := ih fun q hq ↦ hcov q (List.mem_cons_of_mem p hq)
    obtain ⟨c₀, hc₀, hsome⟩ := hcov p (List.mem_cons_self ..)
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hc₀
    have hstep_ge : ∀ l : List ℕ,
        (l.map fun c ↦ (rest.filterMap fun q ↦ f q c).length).sum ≤
        (l.map fun c ↦ ((p :: rest).filterMap fun q ↦ f q c).length).sum := by
      intro l; induction l with
      | nil => simp
      | cons c cs ihc =>
        simp only [List.map_cons, List.sum_cons]
        have h1 : (rest.filterMap fun q ↦ f q c).length ≤
            ((p :: rest).filterMap fun q ↦ f q c).length := by
          cases hfc : f p c <;> simp [hfc]
        omega
    have hinc : (rest.filterMap fun q ↦ f q c₀).length + 1 =
        ((p :: rest).filterMap fun q ↦ f q c₀).length := by
      cases hfc : f p c₀ with
      | none => simp [hfc] at hsome
      | some b => simp [hfc]
    rw [hl] at hih ⊢
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.length_cons]
      at hih ⊢
    have hl1 := hstep_ge l₁; have hl2 := hstep_ge l₂; omega

private lemma bestFreshColor_spec {Δ : ℕ} (L : FinLCL Δ) {t m : ℕ} {st : SliceState}
    (hex : ∃ c < L.nV, c ∉ st.vPrime) :
    let d := bestFreshColor L t m st
    d < L.nV ∧ d ∉ st.vPrime ∧
    ∀ c < L.nV, c ∉ st.vPrime →
      (bucketOf L t m st c).length ≤ (bucketOf L t m st d).length := by
  dsimp only [bestFreshColor]
  set cands := (List.range L.nV).filter fun c ↦ !(st.vPrime.any (· == c))
  have hmem_iff : ∀ c, c ∈ cands ↔ c < L.nV ∧ c ∉ st.vPrime := fun c ↦ by
    simp only [cands, List.mem_filter, List.mem_range, Bool.not_eq_true', List.any_eq_false]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hm ↦ h2 c hm (beq_self_eq_true c)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx hxe ↦ h2 ((beq_iff_eq.mp hxe) ▸ hx)⟩⟩
  obtain ⟨c₀, hc₀_lt, hc₀_n⟩ := hex
  have hne : cands ≠ [] := List.ne_nil_of_mem ((hmem_iff c₀).mpr ⟨hc₀_lt, hc₀_n⟩)
  have hinit_mem : (cands[0]?).getD 0 ∈ cands := by
    cases hc : cands with | nil => exact (hne hc).elim | cons a _ => simp
  have hfold : ∀ (l : List ℕ) (acc : ℕ), acc ∈ cands → (∀ x ∈ l, x ∈ cands) →
      let res := l.foldl (fun best c ↦
        if decide ((bucketOf L t m st best).length < (bucketOf L t m st c).length) then c
        else best) acc
      res ∈ cands ∧ (bucketOf L t m st acc).length ≤ (bucketOf L t m st res).length ∧
      (∀ c ∈ l, (bucketOf L t m st c).length ≤ (bucketOf L t m st res).length) := by
    intro l; induction l with
    | nil => intro acc hacc _; exact ⟨hacc, le_rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
    | cons x xs ih =>
      intro acc hacc hl
      have hx_mem : x ∈ cands := hl x (List.mem_cons_self ..)
      set acc' := if decide ((bucketOf L t m st acc).length < (bucketOf L t m st x).length)
        then x else acc
      have hacc'_mem : acc' ∈ cands := by dsimp [acc']; split_ifs <;> assumption
      have hacc_le : (bucketOf L t m st acc).length ≤ (bucketOf L t m st acc').length := by
        dsimp [acc']; split_ifs with hlt
        · exact Nat.le_of_lt (of_decide_eq_true hlt)
        · exact le_rfl
      have hx_le : (bucketOf L t m st x).length ≤ (bucketOf L t m st acc').length := by
        dsimp [acc']; split_ifs with hlt
        · exact le_rfl
        · exact Nat.le_of_not_lt (fun h ↦ hlt (decide_eq_true h))
      obtain ⟨hm, ha, hxs⟩ := ih acc' hacc'_mem fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
      refine ⟨hm, le_trans hacc_le ha, fun c hc ↦ ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact le_trans hx_le ha
      · exact hxs c hc
  obtain ⟨hd_mem, _, hd_max⟩ := hfold cands ((cands[0]?).getD 0) hinit_mem fun _ h ↦ h
  obtain ⟨hd_lt, hd_n⟩ := (hmem_iff _).mp hd_mem
  exact ⟨hd_lt, hd_n, fun c hc_lt hc_n ↦ hd_max c ((hmem_iff c).mpr ⟨hc_lt, hc_n⟩)⟩

private lemma findColEdge_spec {Δ : ℕ} (L : FinLCL Δ) {t m : ℕ} {g : FinGraph} {v c col : ℕ}
    (hv : v < g.nextV) (hvc : vertColorIdx L t m g v = some c)
    (hc : c < L.nV) (hcol : col ∈ L.vList[c]'(L.vList_len.symm ▸ hc)) :
    findColEdge L.q t m g v col ∈ g.vEdges[v] ∧
    evalCol L.q t m v (findColEdge L.q t m g v col) = some col := by
  obtain ⟨_, hall, hperm⟩ := (vertColorIdx_eq_some_iff L hv).mp hvc
  have hmem_map : col ∈ (g.vEdges[v]).map (fun e ↦ (evalCol L.q t m v e).getD 0) :=
    hperm.mem_iff.mpr hcol
  rcases List.mem_map.mp hmem_map with ⟨e₀, he₀, he₀_col⟩
  have hev₀ : evalCol L.q t m v e₀ = some col := by
    cases h : evalCol L.q t m v e₀ with
    | none => have := hall e₀ he₀; simp [h] at this
    | some x => simp only [h, Option.getD_some] at he₀_col; rw [he₀_col]
  simp only [findColEdge, List.getElem?_eq_getElem hv, Option.getD_some]
  cases hf : (g.vEdges[v]).find? (fun e ↦ evalCol L.q t m v e == some col) with
  | none =>
    exact (List.find?_eq_none.mp hf e₀ he₀ (by simp [hev₀])).elim
  | some e =>
    have hpred := List.find?_some hf
    exact ⟨List.mem_of_find?_eq_some hf, beq_iff_eq.mp hpred⟩

private lemma bridgeOnePath_spec {Δ : ℕ} (hΔ : 2 ≤ Δ) (L : FinLCL Δ) (W : BadWitnessTable L)
    {t m : ℕ} {vpNew : List ℕ} {g : FinGraph} {v w : ℕ}
    (hg : FinGraphValid Δ g) (hne : vpNew ≠ []) (hvp : ∀ c ∈ vpNew, c < L.nV)
    (hv : v < g.nextV) (hw : w < g.nextV)
    (hcomp_ne : compOf g v ≠ compOf g w) :
    let q := W.table[vpMask L.nV vpNew]'(W.table_len.symm ▸ vpMask_lt L.nV vpNew)
    vertColorIdx L t m g v = some q.1 →
    vertColorIdx L t m g w = some q.2.2.1 →
    let res := bridgeOnePath L W t m vpNew q.2.1 q.2.2.2 g v w
    FinGraphValid Δ res.1 ∧ FinGraphExt g res.1 ∧ ValidPath res.1 res.2 ∧
    res.2.1.headD 0 = v ∧
    (∀ x (_hx : x < g.nextV),
      compOf res.1 x = if compOf g x = compOf g w then compOf g v else compOf g x) ∧
    (∀ m' ≥ m, ∀ g'' : FinGraph, FinGraphValid Δ g'' → FinGraphExt res.1 g'' →
      pathColorOk L t m' g'' res.2 = true →
      ∃ z ∈ res.2.1, ∃ c < L.nV, vertColorIdx L t m' g'' z = some c ∧ c ∉ vpNew) := by
  intro q hv_col hw_col
  have hW := W.spec vpNew hne hvp
  obtain ⟨ha_lt, hα_mem⟩ := hW.2.2.1
  obtain ⟨hb_lt, hβ_mem⟩ := hW.2.2.2.1
  dsimp only [bridgeOnePath]
  set e₁ := findColEdge L.q t m g v q.2.1
  set e₂ := findColEdge L.q t m g w q.2.2.2
  have ⟨he₁_inc, he₁_col⟩ := findColEdge_spec L hv hv_col ha_lt hα_mem
  have ⟨he₂_inc, he₂_col⟩ := findColEdge_spec L hw hw_col hb_lt hβ_mem
  set w₁ := findVirtualWalk g v e₁ with hw1_def
  set w₂ := findVirtualWalk g w e₂ with hw2_def
  have hw₁ := findVirtualWalk_spec hΔ hg hv he₁_inc
  have hw₂ := findVirtualWalk_spec hΔ hg hw he₂_inc
  rw [← hw1_def] at hw₁
  rw [← hw2_def] at hw₂
  rcases hw₁ with ⟨hw1_len, hw1_nd, hw1_vlt, hw1_h0, hw1_elt, hw1_adj, ⟨he1_lt, h1_last, he1_end⟩,
    hw1_fe, hw1_comp⟩
  rcases hw₂ with ⟨hw2_len, hw2_nd, hw2_vlt, hw2_h0, hw2_elt, hw2_adj, ⟨he2_lt, h2_last, he2_end⟩,
    hw2_fe, hw2_comp⟩
  set B := w₁.2.1.length + w₂.2.1.length + 2
  set l := findBadLen L W vpNew B
  have hbad_l : isBadLen L W vpNew B l = true := Nat.find_spec (exists_isBadLen L W vpNew B)
  have hguard_f : (vpNew.isEmpty || !(vpNew.all fun c ↦ decide (c < L.nV))) = false := by
    have h1 : vpNew.isEmpty = false := by
      cases vpNew with | nil => exact (hne rfl).elim | cons _ _ => rfl
    have h2 : (vpNew.all fun c ↦ decide (c < L.nV)) = true :=
      List.all_eq_true.mpr fun c hc ↦ decide_eq_true (hvp c hc)
    simp [h1, h2]
  simp only [isBadLen, hguard_f, Bool.false_eq_true, ↓reduceIte,
    List.getElem?_eq_getElem (W.table_len.symm ▸ vpMask_lt L.nV vpNew), Option.getD_some,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hbad_l
  have hl_ge : B ≤ l := hbad_l.1.1
  have hl_dp : pathColorableDP L vpNew q.2.1 q.2.2.2 l = false := hbad_l.2
  set s := l - w₁.2.1.length - w₂.2.1.length - 1
  have hs_ge : 1 ≤ s := by omega
  have hu1_c : w₁.1[w₁.2.1.length]'h1_last < g.comp.length :=
    hg.comp_len ▸ hw1_vlt _ (List.getElem_mem h1_last)
  have hu2_c : w₂.1[w₂.2.1.length]'h2_last < g.comp.length :=
    hg.comp_len ▸ hw2_vlt _ (List.getElem_mem h2_last)
  have hvc : v < g.comp.length := hg.comp_len ▸ hv
  have hwc : w < g.comp.length := hg.comp_len ▸ hw
  have hu1_eq : g.comp[w₁.1[w₁.2.1.length]'h1_last]'hu1_c = g.comp[v]'hvc :=
    hw1_comp _ (List.getElem_mem h1_last) hu1_c hvc
  have hu2_eq : g.comp[w₂.1[w₂.2.1.length]'h2_last]'hu2_c = g.comp[w]'hwc :=
    hw2_comp _ (List.getElem_mem h2_last) hu2_c hwc
  have hu_ne :
      g.comp[w₁.1[w₁.2.1.length]'h1_last]'hu1_c ≠ g.comp[w₂.1[w₂.2.1.length]'h2_last]'hu2_c := by
    rw [hu1_eq, hu2_eq, ← compOf_eq hvc, ← compOf_eq hwc]; exact hcomp_ne
  set br := bridgeVirtual Δ g w₁.2.2 w₂.2.2 s with hbr_def
  have hbr := bridgeVirtual_spec hΔ hg hs_ge he1_lt he2_lt he1_end he2_end hu1_c hu2_c hu_ne
  rw [← hbr_def] at hbr
  rcases hbr with ⟨hbr_val, hbr_ext, hbr_vlen, hbr_elen, hbr_nd, hbr_vbounds, hbr_elt, hbr_e0,
    hbr_es, hbr_end0, hbr_ends, hbr_mid, _, hbr_comp⟩
  set vs := w₁.1 ++ br.2.1 ++ w₂.1.reverse
  set es := w₁.2.1 ++ br.2.2 ++ w₂.2.1.reverse
  have hvs_len : vs.length = es.length + 1 := by
    simp only [vs, es, List.length_append, List.length_reverse, hw1_len, hw2_len, hbr_vlen,
      hbr_elen]
    omega
  have hes_len : es.length = l := by
    simp only [es, List.length_append, List.length_reverse, hbr_elen]; omega
  have hdisj_12 : ∀ x ∈ w₁.1, x ∉ w₂.1.reverse := fun x hx1 hx2 ↦ by
    have hx2' := List.mem_reverse.mp hx2
    have hxc : x < g.comp.length := hg.comp_len ▸ hw1_vlt x hx1
    have h1 := hw1_comp x hx1 hxc hvc
    have h2 := hw2_comp x hx2' hxc hwc
    exact hcomp_ne (by rw [compOf_eq hvc, compOf_eq hwc, ← h1, h2])
  have hvs_nd : vs.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hw1_nd, hbr_nd, fun x hx1 y hy hxy ↦ ?_⟩,
      List.nodup_reverse.mpr hw2_nd, fun x hx y hy hxy ↦ ?_⟩
    · subst hxy; have := hw1_vlt x hx1; have := (hbr_vbounds x hy).1; omega
    · subst hxy
      rcases List.mem_append.mp hx with hx1 | hxbr
      · exact hdisj_12 x hx1 hy
      · have := hw2_vlt x (List.mem_reverse.mp hy); have := (hbr_vbounds x hxbr).1; omega
  have hvs_lt : ∀ x ∈ vs, x < br.1.nextV := fun x hx ↦ by
    simp only [vs, List.mem_append, List.mem_reverse] at hx
    rcases hx with (hx | hx) | hx
    · exact Nat.lt_of_lt_of_le (hw1_vlt x hx) hbr_ext.nextV_le
    · exact (hbr_vbounds x hx).2
    · exact Nat.lt_of_lt_of_le (hw2_vlt x hx) hbr_ext.nextV_le
  have hes_lt : ∀ e ∈ es, e < br.1.nextE := fun e he ↦ by
    simp only [es, List.mem_append, List.mem_reverse] at he
    rcases he with (he | he) | he
    · exact Nat.lt_of_lt_of_le (hw1_elt e he) hbr_ext.nextE_le
    · exact hbr_elt e he
    · exact Nat.lt_of_lt_of_le (hw2_elt e he) hbr_ext.nextE_le
  have hvs_adj : ∀ j (hj : j < es.length) (hv1 : j < vs.length) (hv2 : j + 1 < vs.length)
      (he : es[j]'hj < br.1.nextE),
      br.1.eEnds[es[j]'hj]'he = (vs[j]'hv1, some (vs[j + 1]'hv2)) ∨
      br.1.eEnds[es[j]'hj]'he = (vs[j + 1]'hv2, some (vs[j]'hv1)) := by
    intro j hj hv1 hv2 he
    set r₁ := w₁.2.1.length
    set r₂ := w₂.2.1.length
    by_cases h1 : j < r₁
    · have hve1 : vs[j]'hv1 = w₁.1[j]'(by omega) := by
        simp only [vs, List.append_assoc]; rw [List.getElem_append_left (by omega)]
      have hve2 : vs[j + 1]'hv2 = w₁.1[j + 1]'(by omega) := by
        simp only [vs, List.append_assoc]; rw [List.getElem_append_left (by omega)]
      have hee : es[j]'hj = w₁.2.1[j]'h1 := by
        simp only [es, List.append_assoc]; rw [List.getElem_append_left h1]
      have he_g := hw1_elt _ (List.getElem_mem h1)
      have hadj := hw1_adj j h1 (by omega) (by omega) he_g
      simp only [hve1, hve2, hee] at he ⊢
      rcases hadj with h | h
      · left; exact Prod.ext ((hbr_ext.eEnds_fst_eq _ he_g).trans (by rw [h]))
          (hbr_ext.eEnds_snd_mono _ he_g _ (by rw [h]))
      · right; exact Prod.ext ((hbr_ext.eEnds_fst_eq _ he_g).trans (by rw [h]))
          (hbr_ext.eEnds_snd_mono _ he_g _ (by rw [h]))
    · by_cases h2 : j ≤ r₁ + s
      · have hee : es[j]'hj = br.2.2[j - r₁]'(by omega) := by
          simp only [es]; rw [List.getElem_append_left (by simp [hbr_elen]; omega),
            List.getElem_append_right (by omega)]
        by_cases hj0 : j = r₁
        · subst hj0
          have hve1 : vs[r₁]'hv1 = w₁.1[r₁]'h1_last := by
            simp only [vs, List.append_assoc]; rw [List.getElem_append_left (by omega)]
          have hve2 : vs[r₁ + 1]'hv2 = br.2.1[0]'(by omega) := by
            simp only [vs]; rw [List.getElem_append_left (by simp [hw1_len, hbr_vlen]; omega),
              List.getElem_append_right (by omega)]; simp [hw1_len]
          simp only [Nat.sub_self] at hee
          simp only [hve1, hve2, hee] at he ⊢
          exact Or.inl (hbr_end0 (by omega) (by omega) he)
        · by_cases hjs : j = r₁ + s
          · subst hjs
            have hve1 : vs[r₁ + s]'hv1 = br.2.1[s - 1]'(by omega) := by
              simp only [vs]; rw [List.getElem_append_left (by simp [hw1_len, hbr_vlen]),
                List.getElem_append_right (by omega)]
              congr 1; omega
            have hve2 : vs[r₁ + s + 1]'hv2 = w₂.1[r₂]'h2_last := by
              simp only [vs]; rw [List.getElem_append_right (by simp [hw1_len, hbr_vlen]; omega)]
              have hidx : r₁ + s + 1 - (w₁.1 ++ br.2.1).length = 0 := by
                simp [hw1_len, hbr_vlen]
              simp only [hidx, List.getElem_reverse]; congr 1; omega
            have hsub : r₁ + s - r₁ = s := by omega
            simp only [hsub] at hee
            simp only [hve1, hve2, hee] at he ⊢
            exact Or.inr (hbr_ends (by omega) (by omega) he)
          · have hk : j - r₁ - 1 + 1 < s := by omega
            have hve1 : vs[j]'hv1 = br.2.1[j - r₁ - 1]'(by omega) := by
              simp only [vs]; rw [List.getElem_append_left (by simp [hw1_len, hbr_vlen]; omega),
                List.getElem_append_right (by omega)]
              congr 1; omega
            have hve2 : vs[j + 1]'hv2 = br.2.1[j - r₁ - 1 + 1]'(by omega) := by
              simp only [vs]; rw [List.getElem_append_left (by simp [hw1_len, hbr_vlen]; omega),
                List.getElem_append_right (by omega)]
              congr 1; omega
            obtain ⟨he_m, hmid⟩ := hbr_mid (j - r₁ - 1) hk (by omega) (by omega) (by omega)
            have hee' : es[j]'hj = br.2.2[j - r₁ - 1 + 1]'(by omega) := by
              rw [hee]; congr 1; omega
            simp only [hve1, hve2, hee'] at he ⊢
            exact Or.inl hmid
      · set k := es.length - 1 - j
        have hk : k < r₂ := by
          simp only [es, List.length_append, List.length_reverse, hbr_elen] at hj ⊢; omega
        have hee : es[j]'hj = w₂.2.1[k]'hk := by
          simp only [es]; rw [List.getElem_append_right (by simp [hbr_elen]; omega),
            List.getElem_reverse]
          congr 1; simp only [k, es, List.length_append, List.length_reverse, hbr_elen]; omega
        have hve1 : vs[j]'hv1 = w₂.1[k + 1]'(by omega) := by
          simp only [vs]; rw [List.getElem_append_right (by simp [hw1_len, hbr_vlen]; omega),
            List.getElem_reverse]
          congr 1; simp only [k, es, List.length_append, List.length_reverse, hw1_len, hw2_len,
            hbr_vlen, hbr_elen]; omega
        have hve2 : vs[j + 1]'hv2 = w₂.1[k]'(by omega) := by
          simp only [vs]; rw [List.getElem_append_right (by simp [hw1_len, hbr_vlen]; omega),
            List.getElem_reverse]
          congr 1; simp only [k, es, List.length_append, List.length_reverse, hw1_len, hw2_len,
            hbr_vlen, hbr_elen]; omega
        have he_g := hw2_elt _ (List.getElem_mem hk)
        have hadj := hw2_adj k hk (by omega) (by omega) he_g
        simp only [hve1, hve2, hee] at he ⊢
        rcases hadj with h | h
        · right; exact Prod.ext ((hbr_ext.eEnds_fst_eq _ he_g).trans (by rw [h]))
            (hbr_ext.eEnds_snd_mono _ he_g _ (by rw [h]))
        · left; exact Prod.ext ((hbr_ext.eEnds_fst_eq _ he_g).trans (by rw [h]))
            (hbr_ext.eEnds_snd_mono _ he_g _ (by rw [h]))
  have hvp_path : ValidPath br.1 (vs, es) := ⟨hvs_len, hvs_nd, hvs_lt, hes_lt, hvs_adj⟩
  have hvs0 : vs[0]'(by omega) = v := by
    simp only [vs, List.append_assoc]; rw [List.getElem_append_left (by omega)]
    exact hw1_h0 (by omega)
  have hhead : vs.headD 0 = v := by
    cases h : vs with
    | nil => simp [h] at hvs_len
    | cons a _ => simpa [h] using hvs0
  have hes0 : es[0]'(by omega) = e₁ := by
    by_cases h1 : 0 < w₁.2.1.length
    · simp only [es, List.append_assoc]; rw [List.getElem_append_left h1]
      simpa [h1] using hw1_fe
    · have h10 : w₁.2.1.length = 0 := by omega
      simp only [h1, ↓reduceDIte] at hw1_fe
      simp only [es]; rw [List.getElem_append_left (by simp [hbr_elen]),
        List.getElem_append_right (by omega)]; simp only [h10, Nat.sub_zero]
      rw [hbr_e0 (by omega), hw1_fe]
  have hvs_last : vs[es.length]'(by omega) = w := by
    simp only [vs]; rw [List.getElem_append_right (by simp [hw1_len, hbr_vlen, hes_len]; omega),
      List.getElem_reverse]
    have hidx : w₂.1.length - 1 - (es.length - (w₁.1 ++ br.2.1).length) = 0 := by
      simp only [List.length_append, hw1_len, hw2_len, hbr_vlen, es, List.length_reverse, hbr_elen]
      omega
    simp only [hidx]; exact hw2_h0 (by omega)
  have hes_last : es[es.length - 1]'(by omega) = e₂ := by
    by_cases h2 : 0 < w₂.2.1.length
    · have hge : (w₁.2.1 ++ br.2.2).length ≤ es.length - 1 := by
        simp only [es, List.length_append, List.length_reverse, hbr_elen]; omega
      have hidx : w₂.2.1.length - 1 - (es.length - 1 - (w₁.2.1 ++ br.2.2).length) = 0 := by
        simp only [es, List.length_append, List.length_reverse, hbr_elen]; omega
      have hget : es[es.length - 1]'(by omega) =
          w₂.2.1[w₂.2.1.length - 1 - (es.length - 1 - (w₁.2.1 ++ br.2.2).length)]'(by omega) := by
        change (w₁.2.1 ++ br.2.2 ++ w₂.2.1.reverse)[es.length - 1]'(by
          change es.length - 1 < es.length; omega) = _
        rw [List.getElem_append_right hge, List.getElem_reverse]
      rw [hget]; simp only [hidx]; simpa [h2, e₂] using hw2_fe
    · have h20 : w₂.2.1.length = 0 := by omega
      simp only [h2, ↓reduceDIte] at hw2_fe
      have hlt1 : es.length - 1 < (w₁.2.1 ++ br.2.2).length := by
        simp only [es, List.length_append, List.length_reverse, hbr_elen, h20]; omega
      have hge1 : w₁.2.1.length ≤ es.length - 1 := by
        simp only [es, List.length_append, List.length_reverse, hbr_elen, h20]; omega
      have hidx : es.length - 1 - w₁.2.1.length = s := by
        simp only [es, List.length_append, List.length_reverse, hbr_elen, h20]; omega
      have hget : es[es.length - 1]'(by omega) =
          br.2.2[es.length - 1 - w₁.2.1.length]'(by omega) := by
        change (w₁.2.1 ++ br.2.2 ++ w₂.2.1.reverse)[es.length - 1]'(by
          change es.length - 1 < es.length; omega) = _
        rw [List.getElem_append_left hlt1, List.getElem_append_right hge1]
      rw [hget]; simp only [hidx, hbr_es (by omega), hw2_fe, e₂]; rfl
  refine ⟨hbr_val, hbr_ext, hvp_path, hhead, fun x hx ↦ ?_, fun m' hm' g'' hg'' hext'' hok ↦ ?_⟩
  · have hxc : x < g.comp.length := hg.comp_len ▸ hx
    have hxc' : x < br.1.comp.length := hbr_val.comp_len ▸ Nat.lt_of_lt_of_le hx hbr_ext.nextV_le
    rw [compOf_eq hxc', hbr_comp x hxc hxc', hu2_eq, hu1_eq, compOf_eq hxc, compOf_eq hwc,
      compOf_eq hvc]
    by_cases heq : g.comp[x]'hxc = g.comp[w]'hwc <;> simp [heq]
  · by_contra hno
    push Not at hno
    have hvp'' : ValidPath g'' (vs, es) := hvp_path.mono hext''
    obtain ⟨hverts, hedges⟩ := pathColorOk_vertices L hvp'' hok
    let φ (x e : ℕ) : ℕ := (evalCol L.q t m' x e).getD 0
    have hφ_lt : ∀ x ∈ vs, ∀ hx : x < g''.nextV, ∀ e ∈ g''.vEdges[x]'hx, φ x e < L.q := by
      intro x hx hx_lt e he
      obtain ⟨c, _, hvc⟩ := hverts x hx
      have hall := ((vertColorIdx_eq_some_iff L hx_lt).mp hvc).2.1 e he
      cases hev : evalCol L.q t m' x e with
      | none => simp [hev] at hall
      | some col => simpa [φ, hev] using evalCol_lt hev
    have hφ_V : ∀ x ∈ vs, ∀ hx : x < g''.nextV, ∃ c ∈ vpNew, ∃ hc : c < L.nV,
        ((g''.vEdges[x]'hx).map (φ x)).Perm (L.vList[c]'(L.vList_len.symm ▸ hc)) := by
      intro x hx hx_lt
      obtain ⟨c, hc_lt, hvc⟩ := hverts x hx
      exact ⟨c, hno x hx c hc_lt hvc, hc_lt, ((vertColorIdx_eq_some_iff L hx_lt).mp hvc).2.2⟩
    have hφ_E : ∀ j (hj : j < es.length) (hv1 : j < vs.length) (hv2 : j + 1 < vs.length),
        L.edgeOk (φ (vs[j]'hv1) (es[j]'hj)) (φ (vs[j + 1]'hv2) (es[j]'hj)) = true := by
      intro j hj hv1 hv2
      obtain ⟨c1, c2, h1, h2, hokE⟩ := hedges j hj hv1 hv2
      simpa [φ, h1, h2] using hokE
    have hdp := pathColorableDP_of_graph_path L hg'' hvp hvp''.len (by dsimp; omega) hvp''.v_lt
      hvp''.e_lt hvp''.adj hvp''.nodup φ hφ_lt hφ_V hφ_E
    have hφ0 : φ (vs[0]'(by omega)) (es[0]'(by omega)) = q.2.1 := by
      rw [hvs0, hes0]; dsimp [φ]; rw [evalCol_mono hm' he₁_col]; rfl
    have hφ1 : φ (vs[es.length]'(by omega)) (es[es.length - 1]'(by omega)) = q.2.2.2 := by
      rw [hvs_last, hes_last]; dsimp [φ]; rw [evalCol_mono hm' he₂_col]; rfl
    rw [hφ0, hφ1, hes_len, hl_dp] at hdp; cases hdp

private lemma bridgeLoop_spec {Δ : ℕ} (hΔ : 2 ≤ Δ) (L : FinLCL Δ) (W : BadWitnessTable L)
    {t m : ℕ} {vpNew vList wList ysFlat : List ℕ} {g : FinGraph}
    (hg : FinGraphValid Δ g) (hne : vpNew ≠ []) (hvp : ∀ c ∈ vpNew, c < L.nV)
    {m' : ℕ} (hv_len : vList.length = m') (hw_len : wList.length = m')
    (hnd : ((vList ++ wList ++ ysFlat).map (compOf g)).Nodup)
    (hy_lt : ∀ y ∈ ysFlat, y < g.nextV) :
    let q := W.table[vpMask L.nV vpNew]'(W.table_len.symm ▸ vpMask_lt L.nV vpNew)
    (∀ v ∈ vList, v < g.nextV ∧ vertColorIdx L t m g v = some q.1) →
    (∀ w ∈ wList, w < g.nextV ∧ vertColorIdx L t m g w = some q.2.2.1) →
    ∀ k ≤ m',
      let res := bridgeLoop L W t m vpNew q.2.1 q.2.2.2 vList wList g k
      FinGraphValid Δ res.1 ∧ FinGraphExt g res.1 ∧ res.2.length = k ∧
      (∀ p ∈ res.2, ValidPath res.1 p) ∧
      (∀ p ∈ res.2, ∀ m'' ≥ m, ∀ g'' : FinGraph, FinGraphValid Δ g'' → FinGraphExt res.1 g'' →
        pathColorOk L t m'' g'' p = true →
        ∃ z ∈ p.1, ∃ c < L.nV, vertColorIdx L t m'' g'' z = some c ∧ c ∉ vpNew) ∧
      res.2.map (fun p ↦ p.1.headD 0) = (vList.take k).reverse ∧
      (∀ x ∈ vList ++ wList.drop k ++ ysFlat, compOf res.1 x = compOf g x) := by
  intro q hv_spec hw_spec k
  induction k with
  | zero =>
    intro _
    exact ⟨hg, FinGraphExt.refl g, rfl, fun _ h ↦ (List.not_mem_nil h).elim,
      fun _ h ↦ (List.not_mem_nil h).elim, rfl, fun _ _ ↦ rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨hgk, hextk, hlenk, hpathsk, huncolk, hheadsk, hcompk⟩ := ih (by omega)
    have hvk_lt : k < vList.length := by omega
    have hwk_lt : k < wList.length := by omega
    set vk := vList[k]'hvk_lt
    set wk := wList[k]'hwk_lt
    have hvk_mem : vk ∈ vList := List.getElem_mem hvk_lt
    have hwk_mem : wk ∈ wList := List.getElem_mem hwk_lt
    have hwk_drop : wk ∈ wList.drop k := by
      have : wList.drop k = wk :: wList.drop (k + 1) := List.drop_eq_getElem_cons hwk_lt
      rw [this]; exact List.mem_cons_self ..
    have hvk_g : vk < g.nextV := (hv_spec vk hvk_mem).1
    have hwk_g : wk < g.nextV := (hw_spec wk hwk_mem).1
    set prev := bridgeLoop L W t m vpNew q.2.1 q.2.2.2 vList wList g k
    have hvk_gk : vk < prev.1.nextV := Nat.lt_of_lt_of_le hvk_g hextk.nextV_le
    have hwk_gk : wk < prev.1.nextV := Nat.lt_of_lt_of_le hwk_g hextk.nextV_le
    have hvk_col := vertColorIdx_mono L le_rfl hextk hvk_g (hv_spec vk hvk_mem).2
    have hwk_col := vertColorIdx_mono L le_rfl hextk hwk_g (hw_spec wk hwk_mem).2
    have hcomp_vk : compOf prev.1 vk = compOf g vk :=
      hcompk vk (List.mem_append_left _ (List.mem_append_left _ hvk_mem))
    have hcomp_wk : compOf prev.1 wk = compOf g wk :=
      hcompk wk (List.mem_append_left _ (List.mem_append_right _ hwk_drop))
    have hne_g : ∀ x ∈ vList ++ wList.drop (k + 1) ++ ysFlat, compOf g x ≠ compOf g wk := by
      intro x hx
      have hnd_all := hnd
      simp only [List.map_append, List.nodup_append] at hnd_all
      rcases List.mem_append.mp hx with hx1 | hx3
      · rcases List.mem_append.mp hx1 with hx1 | hx2
        · exact hnd_all.1.2.2 _ (List.mem_map_of_mem hx1) _ (List.mem_map_of_mem hwk_mem)
        · have hnd_w : (wList.map (compOf g)).Nodup := hnd_all.1.2.1
          have hdrop := List.drop_eq_getElem_cons hwk_lt
          have hnd_drop : ((wk :: wList.drop (k + 1)).map (compOf g)).Nodup := by
            rw [← hdrop]; exact hnd_w.sublist ((List.drop_sublist k wList).map _)
          rw [List.map_cons, List.nodup_cons] at hnd_drop
          exact fun h ↦ hnd_drop.1 (h ▸ List.mem_map_of_mem hx2)
      · exact Ne.symm (hnd_all.2.2 _ (List.mem_append_right _ (List.mem_map_of_mem hwk_mem)) _
          (List.mem_map_of_mem hx3))
    have hcomp_ne : compOf prev.1 vk ≠ compOf prev.1 wk := by
      rw [hcomp_vk, hcomp_wk]
      exact hne_g vk (List.mem_append_left _ (List.mem_append_left _ hvk_mem))
    have hget_v : (vList[k]?).getD 0 = vk := by simp [List.getElem?_eq_getElem hvk_lt, vk]
    have hget_w : (wList[k]?).getD 0 = wk := by simp [List.getElem?_eq_getElem hwk_lt, wk]
    obtain ⟨hval1, hext1, hpath1, hhead1, hcomp1, huncol1⟩ :=
      bridgeOnePath_spec hΔ L W hgk hne hvp hvk_gk hwk_gk hcomp_ne hvk_col hwk_col
    simp only [bridgeLoop, hget_v, hget_w]
    refine ⟨hval1, hextk.trans hext1, by rw [List.length_cons, hlenk], fun p hp ↦ ?_,
      fun p hp ↦ ?_, ?_, fun x hx ↦ ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact hpath1
      · exact (hpathsk p hp).mono hext1
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact huncol1
      · exact fun m'' hm'' g'' hg'' hext'' hok ↦
          huncolk p hp m'' hm'' g'' hg'' (hext1.trans hext'') hok
    · rw [List.map_cons, hhead1, hheadsk, List.take_succ_eq_append_getElem hvk_lt,
        List.reverse_append, List.reverse_singleton, List.singleton_append]
    · have hx_prev : x ∈ vList ++ wList.drop k ++ ysFlat := by
        rcases List.mem_append.mp hx with hx1 | hx3
        · rcases List.mem_append.mp hx1 with hx1 | hx2
          · exact List.mem_append_left _ (List.mem_append_left _ hx1)
          · have hdrop := List.drop_eq_getElem_cons hwk_lt
            exact List.mem_append_left _
              (List.mem_append_right _ (hdrop ▸ List.mem_cons_of_mem _ hx2))
        · exact List.mem_append_right _ hx3
      have hx_g : x < g.nextV := by
        rcases List.mem_append.mp hx with hx1 | hx3
        · rcases List.mem_append.mp hx1 with hx1 | hx2
          · exact (hv_spec x hx1).1
          · exact (hw_spec x (List.mem_of_mem_drop hx2)).1
        · exact hy_lt x hx3
      have hx_gk := Nat.lt_of_lt_of_le hx_g hextk.nextV_le
      rw [hcomp1 x hx_gk, hcompk x hx_prev, hcomp_wk]
      simp [hne_g x hx]

/-- Main per-slice invariant maintained at every stage `m` of `sliceState L W t m`. -/
structure SliceInv {Δ : ℕ} (L : FinLCL Δ) (t m : ℕ) (st : SliceState) : Prop where
  valid : FinGraphValid Δ st.g
  vp_nodup : st.vPrime.Nodup
  vp_lt : ∀ c ∈ st.vPrime, c < L.nV
  ys_len : st.ys.length = L.nV
  paths_len : st.paths.length = (3 * L.nV) ^ (L.nV - st.vPrime.length)
  paths_valid : ∀ p ∈ st.paths, ValidPath st.g p
  paths_uncol : ∀ p ∈ st.paths, ∀ m' ≥ m, ∀ g' : FinGraph, FinGraphValid Δ g' →
    FinGraphExt st.g g' → pathColorOk L t m' g' p = true →
    ∃ v ∈ p.1, ∃ c < L.nV, vertColorIdx L t m' g' v = some c ∧ c ∉ st.vPrime
  ys_len_ge : ∀ c ∈ st.vPrime, st.paths.length ≤ ((st.ys[c]?).getD []).length
  ys_spec : ∀ c ∈ st.vPrime, ∀ v ∈ (st.ys[c]?).getD [],
    v < st.g.nextV ∧ vertColorIdx L t m st.g v = some c
  comp_disj : ((st.paths.map (·.1.headD 0) ++
    st.vPrime.flatMap (fun c ↦ (st.ys[c]?).getD [])).map (compOf st.g)).Nodup

lemma sliceInv_vp_le {Δ : ℕ} {L : FinLCL Δ} {t m : ℕ} {st : SliceState}
    (inv : SliceInv L t m st) : st.vPrime.length ≤ L.nV := by
  have hsub : st.vPrime.toFinset ⊆ Finset.range L.nV := fun c hc ↦
    Finset.mem_range.mpr (inv.vp_lt c (List.mem_toFinset.mp hc))
  have hcard := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup inv.vp_nodup, Finset.card_range] at hcard

private lemma sliceInit_inv {Δ : ℕ} (hΔ : 2 ≤ Δ) (L : FinLCL Δ) (t : ℕ) :
    SliceInv L t 0 (sliceInit Δ L) := by
  set n0 := (3 * L.nV) ^ L.nV
  have hval := initFinGraph_valid hΔ n0
  have hnv := initFinGraph_nextV Δ n0
  refine ⟨hval, List.nodup_nil, fun _ h ↦ (List.not_mem_nil h).elim, by simp [sliceInit],
    by simp [sliceInit], fun p hp ↦ ?_, fun p hp m' _ g' _ hext hok ↦ ?_,
    fun _ h ↦ (List.not_mem_nil h).elim, fun _ h ↦ (List.not_mem_nil h).elim, ?_⟩
  · simp only [sliceInit, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨i, hi, rfl⟩
    exact ⟨rfl, List.nodup_singleton i, fun v hv ↦ by
      dsimp only [sliceInit]; rw [List.mem_singleton.mp hv, hnv]; exact hi,
      fun _ h ↦ (List.not_mem_nil h).elim, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
  · simp only [sliceInit, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨i, hi, rfl⟩
    have hvp : ValidPath g' ([i], []) :=
      ⟨rfl, List.nodup_singleton i, fun v hv ↦ by
        rw [List.mem_singleton.mp hv]
        exact Nat.lt_of_lt_of_le (by dsimp only [sliceInit]; rw [hnv]; exact hi) hext.nextV_le,
        fun _ h ↦ (List.not_mem_nil h).elim, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
    obtain ⟨c, hc_lt, hvc⟩ := (pathColorOk_vertices L hvp hok).1 i (List.mem_singleton.mpr rfl)
    exact ⟨i, List.mem_singleton.mpr rfl, c, hc_lt, hvc, List.not_mem_nil⟩
  · simp only [sliceInit, List.flatMap_nil, List.append_nil, List.map_map]
    have hmap : ((List.range n0).map (compOf (initFinGraph Δ n0) ∘
        (fun p : List ℕ × List ℕ ↦ p.1.headD 0) ∘ fun i ↦ ([i], []))) = List.range n0 := by
      apply List.ext_getElem (by simp)
      intro i hi₁ hi₂
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.headD_cons]
      have hic : i < (initFinGraph Δ n0).comp.length := by rw [hval.comp_len, hnv]; simpa using hi₂
      rw [compOf_eq hic, initFinGraph_comp_getElem]
    rw [hmap]; exact List.nodup_range

private lemma sliceStep_inv {Δ : ℕ} (hΔ : 2 ≤ Δ) (L : FinLCL Δ) (W : BadWitnessTable L)
    {t m : ℕ} {st : SliceState} (inv : SliceInv L t m st) :
    SliceInv L t (m + 1) (sliceStep L W t m st) ∧
    FinGraphExt st.g (sliceStep L W t m st).g ∧
    st.vPrime.length ≤ (sliceStep L W t m st).vPrime.length ∧
    (if isInteresting L t m st then
      (sliceStep L W t m st).vPrime.length = st.vPrime.length + 1
    else
      (sliceStep L W t m st).vPrime.length = st.vPrime.length ∧
      st.g.nextV + 1 ≤ (sliceStep L W t m st).g.nextV ∧
      st.g.nextE + 1 ≤ (sliceStep L W t m st).g.nextE ∧
      ∀ e (_ : e < st.g.nextE) (he' : e < (sliceStep L W t m st).g.nextE),
        ((sliceStep L W t m st).g.eEnds[e]'he').2.isSome) := by
  have hpaths_pos : 0 < st.paths.length := by
    rw [inv.paths_len]; exact Nat.pow_pos (by have := L.hnV; omega)
  have hnv_pos : 0 < st.g.nextV := by
    cases hp : st.paths with
    | nil => simp [hp] at hpaths_pos
    | cons p _ =>
      have hvp := inv.paths_valid p (hp ▸ List.mem_cons_self ..)
      have h0 : 0 < p.1.length := by rw [hvp.len]; omega
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hvp.v_lt _ (List.getElem_mem h0))
  by_cases hint : isInteresting L t m st = true
  · simp only [sliceStep, hint, ↓reduceIte]
    have hpath_ok : ∀ p ∈ st.paths, pathColorOk L t m st.g p = true :=
      List.all_eq_true.mp hint
    have hcov : ∀ p ∈ st.paths, ∃ c < L.nV, c ∉ st.vPrime ∧
        (p.1.find? fun v ↦ vertColorIdx L t m st.g v == some c).isSome = true := by
      intro p hp
      obtain ⟨v, hv_mem, c, hc_lt, hvc, hc_n⟩ :=
        inv.paths_uncol p hp m le_rfl st.g inv.valid (FinGraphExt.refl _) (hpath_ok p hp)
      refine ⟨c, hc_lt, hc_n, ?_⟩
      cases hf : p.1.find? (fun x ↦ vertColorIdx L t m st.g x == some c) with
      | none => exact (List.find?_eq_none.mp hf v hv_mem (by simp [hvc])).elim
      | some _ => rfl
    have hex_fresh : ∃ c < L.nV, c ∉ st.vPrime := by
      cases hp : st.paths with
      | nil => simp [hp] at hpaths_pos
      | cons p _ =>
        obtain ⟨c, hc_lt, hc_n, _⟩ := hcov p (hp ▸ List.mem_cons_self ..)
        exact ⟨c, hc_lt, hc_n⟩
    set d := bestFreshColor L t m st
    obtain ⟨hd_lt, hd_n, hd_max⟩ := bestFreshColor_spec L hex_fresh
    have hvp_lt_len : st.vPrime.length < L.nV := by
      have hsub : (d :: st.vPrime).toFinset ⊆ Finset.range L.nV := fun c hc ↦ by
        rw [List.mem_toFinset] at hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Finset.mem_range.mpr hd_lt
        · exact Finset.mem_range.mpr (inv.vp_lt c hc)
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨hd_n, inv.vp_nodup⟩),
        Finset.card_range, List.length_cons] at hcard; omega
    set cands := (List.range L.nV).filter fun c ↦ !(st.vPrime.any (· == c))
    have hcands_mem : ∀ c, c ∈ cands ↔ c < L.nV ∧ c ∉ st.vPrime := fun c ↦ by
      simp only [cands, List.mem_filter, List.mem_range, Bool.not_eq_true', List.any_eq_false]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hm ↦ by simpa [beq_self_eq_true] using h2 c hm⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx hxe ↦ h2 ((beq_iff_eq.mp hxe) ▸ hx)⟩⟩
    have hsum_ge : st.paths.length ≤
        (cands.map fun c ↦ (bucketOf L t m st c).length).sum := by
      simpa only [bucketOf] using
        sum_filterMap_ge cands (fun p c ↦ p.1.find? fun v ↦ vertColorIdx L t m st.g v == some c)
          st.paths fun p hp ↦ by
            obtain ⟨c, hc_lt, hc_n, hs⟩ := hcov p hp
            exact ⟨c, (hcands_mem c).mpr ⟨hc_lt, hc_n⟩, hs⟩
    have hsum_le : (cands.map fun c ↦ (bucketOf L t m st c).length).sum ≤
        cands.length * (bucketOf L t m st d).length := by
      have h1 := List.sum_le_length_nsmul (cands.map fun c ↦ (bucketOf L t m st c).length)
        (bucketOf L t m st d).length fun n hn ↦ by
          rcases List.mem_map.mp hn with ⟨c, hc, rfl⟩
          exact hd_max c ((hcands_mem c).mp hc).1 ((hcands_mem c).mp hc).2
      simpa using h1
    have hcands_len : cands.length ≤ L.nV :=
      (List.length_filter_le _ _).trans (by simp)
    set m' := st.paths.length / (3 * L.nV)
    have hpow_split :
        st.paths.length = (3 * L.nV) * (3 * L.nV) ^ (L.nV - (st.vPrime.length + 1)) := by
      rw [inv.paths_len,
        show L.nV - st.vPrime.length = (L.nV - (st.vPrime.length + 1)) + 1 by omega, pow_succ']
    have hm'_eq : m' = (3 * L.nV) ^ (L.nV - (st.vPrime.length + 1)) := by
      dsimp [m']; rw [hpow_split, Nat.mul_div_right _ (by have := L.hnV; omega)]
    have hbucket_ge : 3 * m' ≤ (bucketOf L t m st d).length := by
      have h1 : 3 * L.nV * m' ≤ L.nV * (bucketOf L t m st d).length :=
        calc 3 * L.nV * m' = st.paths.length := by rw [hm'_eq, hpow_split]
          _ ≤ cands.length * (bucketOf L t m st d).length := le_trans hsum_ge hsum_le
          _ ≤ L.nV * (bucketOf L t m st d).length := Nat.mul_le_mul_right _ hcands_len
      have h2 : L.nV * (3 * m') ≤ L.nV * (bucketOf L t m st d).length := by
        simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h1
      exact Nat.le_of_mul_le_mul_left h2 L.hnV
    dsimp only [interestingStep]
    set vpNew := d :: st.vPrime
    set ysAll := st.ys.set d (bucketOf L t m st d)
    have hysAll_len : ysAll.length = L.nV := by simp [ysAll, inv.ys_len]
    have hysAll_d : (ysAll[d]?).getD [] = bucketOf L t m st d := by
      rw [List.getElem?_eq_getElem (by rw [hysAll_len]; exact hd_lt), Option.getD_some]
      exact List.getElem_set_self (by rw [List.length_set, inv.ys_len]; exact hd_lt)
    have hysAll_old : ∀ c ∈ st.vPrime, (ysAll[c]?).getD [] = (st.ys[c]?).getD [] := fun c hc ↦ by
      have hne_cd : d ≠ c := fun h ↦ (show d ∉ st.vPrime from hd_n) (h ▸ hc)
      have hc_lt := inv.vp_lt c hc
      rw [List.getElem?_eq_getElem (by rw [hysAll_len]; exact hc_lt),
        List.getElem?_eq_getElem (by rw [inv.ys_len]; exact hc_lt), Option.getD_some,
        Option.getD_some]
      exact List.getElem_set_ne hne_cd _
    have hvpNew_ne : vpNew ≠ [] := List.cons_ne_nil d st.vPrime
    have hvpNew_nd : vpNew.Nodup := List.nodup_cons.mpr ⟨hd_n, inv.vp_nodup⟩
    have hvpNew_lt : ∀ c ∈ vpNew, c < L.nV := fun c hc ↦ by
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hd_lt
      · exact inv.vp_lt c hc
    have hysAll_ge : ∀ c ∈ vpNew, 3 * m' ≤ ((ysAll[c]?).getD []).length := fun c hc ↦ by
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [hysAll_d]; exact hbucket_ge
      · rw [hysAll_old c hc]
        calc 3 * m' ≤ 3 * L.nV * m' := by
              have := L.hnV; nlinarith
          _ = st.paths.length := by rw [hm'_eq, hpow_split]
          _ ≤ ((st.ys[c]?).getD []).length := inv.ys_len_ge c hc
    have hysAll_spec : ∀ c ∈ vpNew, ∀ v ∈ (ysAll[c]?).getD [],
        v < st.g.nextV ∧ vertColorIdx L t m st.g v = some c := fun c hc v hv ↦ by
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [hysAll_d] at hv
        obtain ⟨p, hp, hvp_m, hvc⟩ := bucketOf_spec L hv
        exact ⟨(inv.paths_valid p hp).v_lt v hvp_m, hvc⟩
      · rw [hysAll_old c hc] at hv; exact inv.ys_spec c hc v hv
    have hysAll_nd : ((vpNew.flatMap fun c ↦ (ysAll[c]?).getD []).map (compOf st.g)).Nodup := by
      have hfm : vpNew.flatMap (fun c ↦ (ysAll[c]?).getD []) =
          bucketOf L t m st d ++ st.vPrime.flatMap (fun c ↦ (st.ys[c]?).getD []) := by
        simp only [vpNew, List.flatMap_cons, hysAll_d]
        congr 1; exact List.flatMap_congr fun c hc ↦ hysAll_old c hc
      rw [hfm, List.map_append]
      have hsub := bucketOf_comp_sublist L (t := t) (m := m) (d := d) inv.valid inv.paths_valid
      have hsub2 := hsub.append
        (List.Sublist.refl ((st.vPrime.flatMap fun c ↦ (st.ys[c]?).getD []).map (compOf st.g)))
      have hnd0 : (st.paths.map (fun p ↦ compOf st.g (p.1.headD 0)) ++
          (st.vPrime.flatMap fun c ↦ (st.ys[c]?).getD []).map (compOf st.g)).Nodup := by
        simpa [List.map_append, List.map_map, Function.comp_def] using inv.comp_disj
      exact hnd0.sublist hsub2
    set q := W.table[vpMask L.nV vpNew]'(W.table_len.symm ▸ vpMask_lt L.nV vpNew)
    have hq_get : (W.table[vpMask L.nV vpNew]?).getD (0, 0, 0, 0) = q := by
      simp [q, List.getElem?_eq_getElem (W.table_len.symm ▸ vpMask_lt L.nV vpNew)]
    have hW := W.spec vpNew hvpNew_ne hvpNew_lt
    set vList := ((ysAll[q.1]?).getD []).take m'
    set wList := (((ysAll[q.2.2.1]?).getD []).drop m').take m'
    set ysNew := ysAll.map fun l ↦ (l.drop (2 * m')).take m'
    set ysFlat := vpNew.flatMap fun c ↦ (ysNew[c]?).getD []
    have hysNew_len : ysNew.length = L.nV := by simp [ysNew, hysAll_len]
    have hysNew_get :
        ∀ c < L.nV, (ysNew[c]?).getD [] = (((ysAll[c]?).getD []).drop (2 * m')).take m' :=
      fun c hc ↦ by
        rw [List.getElem?_eq_getElem (by rw [hysNew_len]; exact hc),
          List.getElem?_eq_getElem (by rw [hysAll_len]; exact hc), Option.getD_some,
          Option.getD_some]
        simp [ysNew]
    have hysFlat_eq :
        ysFlat = vpNew.flatMap fun c ↦ (((ysAll[c]?).getD []).drop (2 * m')).take m' :=
      List.flatMap_congr fun c hc ↦ hysNew_get c (hvpNew_lt c hc)
    have hvList_len : vList.length = m' := by
      simp only [vList, List.length_take]
      exact Nat.min_eq_left (by have := hysAll_ge q.1 hW.1; omega)
    have hwList_len : wList.length = m' := by
      simp only [wList, List.length_take, List.length_drop]
      exact Nat.min_eq_left (by have := hysAll_ge q.2.2.1 hW.2.1; omega)
    have hnd_3 : ((vList ++ wList ++ ysFlat).map (compOf st.g)).Nodup := by
      rw [hysFlat_eq]
      exact nodup_three_blocks vpNew (fun c ↦ (ysAll[c]?).getD []) (compOf st.g)
        hW.1 hW.2.1 hysAll_nd
    have hyFlat_lt : ∀ y ∈ ysFlat, y < st.g.nextV := fun y hy ↦ by
      rw [hysFlat_eq, List.mem_flatMap] at hy
      rcases hy with ⟨c, hc, hyc⟩
      exact (hysAll_spec c hc y (List.mem_of_mem_drop (List.mem_of_mem_take hyc))).1
    have hvList_spec : ∀ v ∈ vList, v < st.g.nextV ∧ vertColorIdx L t m st.g v = some q.1 :=
      fun v hv ↦ hysAll_spec q.1 hW.1 v (List.mem_of_mem_take hv)
    have hwList_spec : ∀ w ∈ wList, w < st.g.nextV ∧ vertColorIdx L t m st.g w = some q.2.2.1 :=
      fun w hw ↦ hysAll_spec q.2.2.1 hW.2.1 w (List.mem_of_mem_drop (List.mem_of_mem_take hw))
    obtain ⟨hb_val, hb_ext, hb_len, hb_paths, hb_uncol, hb_heads, hb_comp⟩ :=
      bridgeLoop_spec hΔ L W inv.valid hvpNew_ne hvpNew_lt hvList_len hwList_len hnd_3 hyFlat_lt
        hvList_spec hwList_spec m' le_rfl
    simp only [hq_get]
    refine ⟨⟨hb_val, hvpNew_nd, hvpNew_lt, hysNew_len, by rw [hb_len, hm'_eq]; rfl,
      hb_paths,
      fun p hp m'' hm'' g'' hg'' hext'' hok ↦ hb_uncol p hp m'' (by omega) g'' hg'' hext'' hok,
      fun c hc ↦ ?_, fun c hc v hv ↦ ?_, ?_⟩, hb_ext, by simp [vpNew], by simp [vpNew]⟩
    · rw [hb_len, hysNew_get c (hvpNew_lt c hc), List.length_take, List.length_drop]
      have := hysAll_ge c hc; omega
    · rw [hysNew_get c (hvpNew_lt c hc)] at hv
      have hv_orig := hysAll_spec c hc v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
      exact ⟨Nat.lt_of_lt_of_le hv_orig.1 hb_ext.nextV_le,
        vertColorIdx_mono L (Nat.le_succ m) hb_ext hv_orig.1 hv_orig.2⟩
    · have hdrop_nil : wList.drop m' = [] := List.drop_eq_nil_of_le (by omega)
      have htake_all : vList.take m' = vList := List.take_of_length_le (by omega)
      rw [List.map_append, List.map_map]
      have hhead_eq : (bridgeLoop L W t m vpNew q.2.1 q.2.2.2 vList wList st.g m').2.map
          (compOf (bridgeLoop L W t m vpNew q.2.1 q.2.2.2 vList wList st.g m').1 ∘
            fun p ↦ p.1.headD 0) =
          vList.reverse.map (compOf st.g) := by
        rw [← List.map_map, hb_heads, htake_all]
        refine List.map_congr_left fun x hx ↦ hb_comp x ?_
        rw [hdrop_nil, List.append_nil]; exact List.mem_append_left _ (List.mem_reverse.mp hx)
      have hy_eq :
          ysFlat.map (compOf (bridgeLoop L W t m vpNew q.2.1 q.2.2.2 vList wList st.g m').1) =
          ysFlat.map (compOf st.g) :=
        List.map_congr_left fun x hx ↦ hb_comp x (List.mem_append_right _ hx)
      rw [hhead_eq, hy_eq, ← List.map_append]
      have hperm : (vList.reverse ++ ysFlat).Perm (vList ++ ysFlat) :=
        (List.reverse_perm vList).append_right ysFlat
      have hsub : (vList ++ ysFlat).Sublist (vList ++ wList ++ ysFlat) :=
        (List.sublist_append_left vList wList).append (List.Sublist.refl _)
      exact (hperm.map _).nodup_iff.mpr (hnd_3.sublist (hsub.map _))
  · have hint_f : isInteresting L t m st = false := Bool.eq_false_iff.mpr hint
    simp only [sliceStep, hint_f, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hu_val, hu_ext, hu_nv, hu_ne, hu_some, hu_comp⟩ :=
      uninterestingGraph_spec hΔ inv.valid hnv_pos
    refine ⟨⟨hu_val, inv.vp_nodup, inv.vp_lt, inv.ys_len, inv.paths_len,
      fun p hp ↦ (inv.paths_valid p hp).mono hu_ext,
      fun p hp m' hm' g' hg' hext' hok ↦
        inv.paths_uncol p hp m' (by omega) g' hg' (hu_ext.trans hext') hok,
      inv.ys_len_ge,
      fun c hc v hv ↦
        ⟨Nat.lt_of_lt_of_le (inv.ys_spec c hc v hv).1 hu_ext.nextV_le,
          vertColorIdx_mono L (Nat.le_succ m) hu_ext (inv.ys_spec c hc v hv).1
            (inv.ys_spec c hc v hv).2⟩, ?_⟩,
      hu_ext, le_rfl, True.intro, hu_nv, hu_ne, hu_some⟩
    have hlt_all : ∀ x ∈ st.paths.map (·.1.headD 0) ++
        st.vPrime.flatMap (fun c ↦ (st.ys[c]?).getD []), x < st.g.nextV := fun x hx ↦ by
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
        have hvp := inv.paths_valid p hp
        cases h1 : p.1 with
        | nil => have := hvp.len; simp [h1] at this
        | cons a _ => exact hvp.v_lt a (h1 ▸ List.mem_cons_self ..)
      · rcases List.mem_flatMap.mp hx with ⟨c, hc, hv⟩
        exact (inv.ys_spec c hc x hv).1
    have hmap_eq : (st.paths.map (·.1.headD 0) ++
        st.vPrime.flatMap (fun c ↦ (st.ys[c]?).getD [])).map (compOf (uninterestingGraph Δ st.g)) =
        (st.paths.map (·.1.headD 0) ++
        st.vPrime.flatMap (fun c ↦ (st.ys[c]?).getD [])).map (compOf st.g) := by
      refine List.map_congr_left fun x hx ↦ ?_
      have hx1 : x < st.g.comp.length := inv.valid.comp_len ▸ hlt_all x hx
      have hx2 : x < (uninterestingGraph Δ st.g).comp.length :=
        hu_val.comp_len ▸ Nat.lt_of_lt_of_le (hlt_all x hx) hu_ext.nextV_le
      rw [compOf_eq hx2, compOf_eq hx1, hu_comp x hx1 hx2]
    rw [hmap_eq]; exact inv.comp_disj

lemma sliceState_inv {Δ : ℕ} (hΔ : 2 ≤ Δ) (L : FinLCL Δ) (W : BadWitnessTable L)
    (t m : ℕ) : SliceInv L t m (sliceState L W t m) := by
  induction m with
  | zero => exact sliceInit_inv hΔ L t
  | succ m ih => exact (sliceStep_inv hΔ L W ih).1

lemma sliceState_ext {Δ : ℕ} (hΔ : 2 ≤ Δ) (L : FinLCL Δ) (W : BadWitnessTable L)
    (t : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    FinGraphExt (sliceState L W t m₁).g (sliceState L W t m₂).g := by
  induction h with
  | refl => exact FinGraphExt.refl _
  | @step k _ ih => exact ih.trans (sliceStep_inv hΔ L W (sliceState_inv hΔ L W t k)).2.1

lemma sliceState_vp_mono {Δ : ℕ} (hΔ : 2 ≤ Δ) (L : FinLCL Δ) (W : BadWitnessTable L)
    (t : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    (sliceState L W t m₁).vPrime.length ≤ (sliceState L W t m₂).vPrime.length := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih => exact le_trans ih (sliceStep_inv hΔ L W (sliceState_inv hΔ L W t k)).2.2.1

private lemma sliceState_growth {Δ : ℕ} (hΔ : 2 ≤ Δ) (L : FinLCL Δ) (W : BadWitnessTable L)
    (t m : ℕ) :
    1 + (m - (sliceState L W t m).vPrime.length) ≤ (sliceState L W t m).g.nextV ∧
    1 + (m - (sliceState L W t m).vPrime.length) ≤ (sliceState L W t m).g.nextE := by
  induction m with
  | zero =>
    simp only [sliceState, sliceInit, List.length_nil, Nat.sub_zero, add_zero,
      initFinGraph_nextV, initFinGraph_nextE]
    have hpos : 1 ≤ (3 * L.nV) ^ L.nV := Nat.pow_pos (by have := L.hnV; omega)
    exact ⟨hpos, by nlinarith⟩
  | succ m ih =>
    have hstep := sliceStep_inv hΔ L W (sliceState_inv hΔ L W t m)
    by_cases hint : isInteresting L t m (sliceState L W t m) = true
    · have hvp := hstep.2.2.2; simp only [hint, ↓reduceIte] at hvp
      have hnv := hstep.2.1.nextV_le; have hne := hstep.2.1.nextE_le
      simp only [sliceState] at hvp hnv hne ⊢; omega
    · have hint_f : isInteresting L t m (sliceState L W t m) = false := Bool.eq_false_iff.mpr hint
      have hrest := hstep.2.2.2
      simp only [hint_f, Bool.false_eq_true, ↓reduceIte] at hrest
      simp only [sliceState] at hrest ⊢; omega

lemma sliceState_v_lt {Δ : ℕ} (hΔ : 2 ≤ Δ) (L : FinLCL Δ) (W : BadWitnessTable L)
    (t v : ℕ) : v < (sliceState L W t (v + L.nV)).g.nextV := by
  have h1 := (sliceState_growth hΔ L W t (v + L.nV)).1
  have h2 := sliceInv_vp_le (sliceState_inv hΔ L W t (v + L.nV))
  omega

lemma sliceState_e_lt {Δ : ℕ} (hΔ : 2 ≤ Δ) (L : FinLCL Δ) (W : BadWitnessTable L)
    (t e : ℕ) : e < (sliceState L W t (e + L.nV)).g.nextE := by
  have h1 := (sliceState_growth hΔ L W t (e + L.nV)).2
  have h2 := sliceInv_vp_le (sliceState_inv hΔ L W t (e + L.nV))
  omega

lemma sliceState_e_true {Δ : ℕ} (hΔ : 2 ≤ Δ) (L : FinLCL Δ) (W : BadWitnessTable L)
    (t e : ℕ) :
    let m := e + 2 * L.nV + 1
    let g := (sliceState L W t m).g
    ∃ he : e < g.nextE, (g.eEnds[e]'he).2.isSome = true := by
  have he0 := sliceState_e_lt hΔ L W t e
  have heM : e < (sliceState L W t (e + 2 * L.nV + 1)).g.nextE :=
    Nat.lt_of_lt_of_le he0 (sliceState_ext hΔ L W t (by omega)).nextE_le
  refine ⟨heM, ?_⟩
  have hex_unint : ∃ k, e + L.nV ≤ k ∧ k ≤ e + 2 * L.nV ∧
      isInteresting L t k (sliceState L W t k) = false := by
    by_contra hall
    push Not at hall
    have hinc : ∀ j ≤ L.nV + 1,
        (sliceState L W t (e + L.nV)).vPrime.length + j ≤
        (sliceState L W t (e + L.nV + j)).vPrime.length := by
      intro j; induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hstep := (sliceStep_inv hΔ L W (sliceState_inv hΔ L W t (e + L.nV + j))).2.2.2
        have hint : isInteresting L t (e + L.nV + j) (sliceState L W t (e + L.nV + j)) = true :=
          Bool.eq_true_of_not_eq_false (hall (e + L.nV + j) (by omega) (by omega))
        simp only [hint, ↓reduceIte] at hstep
        have := ih (by omega)
        have heq : e + L.nV + (j + 1) = (e + L.nV + j) + 1 := by omega
        rw [heq]; change _ ≤ (sliceStep L W t (e + L.nV + j) _).vPrime.length; omega
    have hbig := hinc (L.nV + 1) le_rfl
    have hle := sliceInv_vp_le (sliceState_inv hΔ L W t (e + L.nV + (L.nV + 1)))
    omega
  obtain ⟨k, hk_lo, hk_hi, hk_unint⟩ := hex_unint
  have hstep := (sliceStep_inv hΔ L W (sliceState_inv hΔ L W t k)).2.2.2
  simp only [hk_unint, Bool.false_eq_true, ↓reduceIte] at hstep
  have he_k : e < (sliceState L W t k).g.nextE :=
    Nat.lt_of_lt_of_le he0 (sliceState_ext hΔ L W t hk_lo).nextE_le
  have he_k1 : e < (sliceState L W t (k + 1)).g.nextE :=
    Nat.lt_of_lt_of_le he_k (sliceState_ext hΔ L W t (Nat.le_succ k)).nextE_le
  have hsome_k1 : ((sliceState L W t (k + 1)).g.eEnds[e]'he_k1).2.isSome = true :=
    hstep.2.2.2 e he_k he_k1
  cases hopt : ((sliceState L W t (k + 1)).g.eEnds[e]'he_k1).2 with
  | none => simp [hopt] at hsome_k1
  | some w =>
    have hext := sliceState_ext hΔ L W t (by omega : k + 1 ≤ e + 2 * L.nV + 1)
    rw [hext.eEnds_snd_mono e he_k1 w hopt]; rfl


lemma isInteresting_eq_true_iff {Δ : ℕ} (L : FinLCL Δ) {t m : ℕ} {st : SliceState} :
    isInteresting L t m st = true ↔ ∀ p ∈ st.paths, pathColorOk L t m st.g p = true := by
  simp [isInteresting, List.all_eq_true]

lemma sliceState_vp_succ_of_interesting {Δ : ℕ} (hΔ : 2 ≤ Δ) (L : FinLCL Δ)
    (W : BadWitnessTable L) {t m : ℕ}
    (hint : isInteresting L t m (sliceState L W t m) = true) :
    (sliceState L W t (m + 1)).vPrime.length = (sliceState L W t m).vPrime.length + 1 := by
  have hstep := (sliceStep_inv hΔ L W (sliceState_inv hΔ L W t m)).2.2.2
  simp only [hint, ↓reduceIte] at hstep
  exact hstep

lemma sliceState_paths_succ_of_not_interesting {Δ : ℕ} (L : FinLCL Δ)
    (W : BadWitnessTable L) {t m : ℕ}
    (hint : isInteresting L t m (sliceState L W t m) = false) :
    (sliceState L W t (m + 1)).paths = (sliceState L W t m).paths := by
  show (sliceState L W t (m + 1)).paths = (sliceState L W t m).paths
  simp [sliceState, sliceStep, hint]

end Papers.arxiv_2208_06689
