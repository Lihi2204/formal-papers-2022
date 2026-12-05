module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Sankar, "Homotopy and the Homomorphism
   Threshold of Odd Cycles", arXiv:2206.07525v1, https://arxiv.org/abs/2206.07525.
   Copyright © 2022 Maya Sankar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07525.BorsukApprox
public import Papers.arxiv_2206_07525.ClosureBound
public import Papers.arxiv_2206_07525.DegenerateRadius
public import Papers.arxiv_2206_07525.OddCycleEars

/-!
# Main Chromatic Number Bound and Borsuk Approximation Sequences

Under standard Lean axioms, this module formalizes the proof of the main discrete-homotopy
chromatic number theorem (`\label{mainthm}`) and the non-existence of finite $C_{2r+1}$-free
homomorphic images for converging $\delta$-approximation sequences to the Borsuk graph
(`\label{thm:approx-seq}`) from Maya Sankar, *Homotopy and the Homomorphism Threshold of Odd
Cycles* (`arXiv:2206.07525v1`), §1.2 (lines 217–219), §4 (lines 523–535), and §5 (lines 870–878).

## Main declarations

* Section 4 $C_4$-closure coloring and main theorem (`\label{mainthm}`):
  `colorable_edgeInducedSubgraph_c4Closure_of_short_odd_cycle`, `mainthm_colorable`, `mainthm`,
  `mainthm_colorable_of_not_injOn_cycle`, `mainthm_of_not_injOn_cycle`.
* Odd-cycle freeness of Borsuk graphs and induced subgraphs:
  `borsukGraph_cycleGraph_free`, `induce_borsukGraph_cycleGraph_free`.
* Section 5 theorem on sequences of $\delta$-approximations (`\label{thm:approx-seq}`):
  `not_exists_not_injOn_cycle_of_isBorsukApproxSet`,
  `not_exists_finite_cycleFree_hom_of_borsukApprox_seq`,
  `not_all_nonempty_hom_of_tendsto_borsukApprox`.

## Source correspondence

* `main.tex`:
  * §1.2 (`\label{mainthm}`, lines 217–219) and §4 (proof of `\label{mainthm}`, lines 523–535):
    `colorable_edgeInducedSubgraph_c4Closure_of_short_odd_cycle`, `mainthm_colorable`, `mainthm`,
    `mainthm_colorable_of_not_injOn_cycle`, `mainthm_of_not_injOn_cycle`.
  * §1.2 (line 203) and §5 (line 732): `borsukGraph_cycleGraph_free`,
    `induce_borsukGraph_cycleGraph_free`.
  * §5, Theorem 5.7 (`\label{thm:approx-seq}`, lines 870–878):
    `not_exists_not_injOn_cycle_of_isBorsukApproxSet`,
    `not_exists_finite_cycleFree_hom_of_borsukApprox_seq`,
    `not_all_nonempty_hom_of_tendsto_borsukApprox`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_07525

open SimpleGraph
open scoped Topology

/-! ### 1. Coloring $C_4$-Closures and Proof of Theorem 1.3 (`\label{mainthm}`) -/

section MainTheorem

/-- A simple path contains no edges of a simple cycle: if every edge of a closed walk `Z` lies in
`P.edges` for a simple path `P`, then `Z` cannot be a simple cycle. -/
private lemma not_isCycle_of_edges_subset_isPath {W : Type*} {H : SimpleGraph W} {a b : W}
    {P : H.Walk a b} (hP : P.IsPath) {u : W} {Z : H.Walk u u} (hZ : Z.IsCycle)
    (hsub : ∀ e ∈ Z.edges, e ∈ P.edges) : False := by
  induction P with
  | nil =>
    cases Z with
    | nil => exact hZ.ne_nil rfl
    | cons _ _ => exact List.not_mem_nil (hsub _ (List.mem_cons_self ..))
  | @cons x y _ hxy Q ih =>
    obtain ⟨hQ, hxQ⟩ := Walk.cons_isPath_iff _ _ |>.mp hP
    have hnot : s(x, y) ∉ Z.edges := fun hxyZ ↦ by
      classical
      have hxZ : x ∈ Z.support := Z.fst_mem_support_of_mem_edges hxyZ
      let Z' : H.Walk x x := Z.rotate x hxZ
      have hZ' : Z'.IsCycle := hZ.rotate hxZ
      have hperm : ∀ e ∈ Z'.edges, e ∈ Z.edges :=
        fun e he ↦ (Z.rotate_edges x hxZ).perm.mem_iff.mp he
      have honly : ∀ {z : W}, s(x, z) ∈ Z'.edges → s(x, z) = s(x, y) := fun hxz ↦
        (List.mem_cons.mp (hsub _ (hperm _ hxz))).elim id fun hmemQ ↦
          False.elim (hxQ (Q.fst_mem_support_of_mem_edges hmemQ))
      rcases hZ'_eq : Z' with _ | @⟨_, z₁, _, h₁, R⟩
      · exact hZ'.ne_nil hZ'_eq
      · obtain ⟨_, hnotR⟩ := (Walk.cons_isCycle_iff R h₁).mp (hZ'_eq ▸ hZ')
        rcases hRrev : R.reverse with _ | @⟨_, z₂, _, h₂, R'⟩
        · exact h₁.ne (Walk.Nil.eq (hRrev ▸ Walk.Nil.nil)).symm
        · have hz₂_rev : s(x, z₂) ∈ R.reverse.edges := by simp [hRrev]
          have hz₂R : s(x, z₂) ∈ R.edges := by simpa using hz₂_rev
          have heq₁ : s(x, z₁) = s(x, y) := honly (by simp [hZ'_eq])
          have heq₂ : s(x, z₂) = s(x, y) := honly (by simp [hZ'_eq, hz₂R])
          exact hnotR (heq₁.trans heq₂.symm ▸ hz₂R)
    exact ih hQ fun e he ↦
      (List.mem_cons.mp (hsub e he)).resolve_left fun heq ↦ hnot (by simpa [heq] using he)

/-- Deleting a single edge `f'` from a simple cycle `C` leaves the edge set of a simple path `P`,
realizing the acyclicity of `E(C) \ {f'}`. -/
private lemma exists_isPath_edges_of_isCycle_erase {W : Type*} {H : SimpleGraph W} {w₀ : W}
    {C : H.Walk w₀ w₀} (hC : C.IsCycle) {f' : Sym2 W} (hf' : f' ∈ C.edges) :
    ∃ (a b : W) (P : H.Walk a b), P.IsPath ∧ ∀ e ∈ C.edges, e ≠ f' → e ∈ P.edges := by
  classical
  induction f' using Sym2.ind with | _ x y =>
    have hx : x ∈ C.support := C.fst_mem_support_of_mem_edges hf'
    let C' : H.Walk x x := C.rotate x hx
    have hC' : C'.IsCycle := hC.rotate hx
    have hperm : ∀ e, e ∈ C.edges ↔ e ∈ C'.edges :=
      fun e ↦ (C.rotate_edges x hx).perm.mem_iff.symm
    have hxyC' : s(x, y) ∈ C'.edges := (hperm _).mp hf'
    rcases hC'_eq : C' with _ | @⟨_, z₁, _, h₁, R⟩
    · exact False.elim (hC'.ne_nil hC'_eq)
    · rw [hC'_eq] at hC' hxyC'
      obtain ⟨hR, _⟩ := (Walk.cons_isCycle_iff R h₁).mp hC'
      rcases List.mem_cons.mp hxyC' with heq | hmemR
      · refine ⟨z₁, x, R, hR, fun e he hne ↦ ?_⟩
        exact (List.mem_cons.mp (by have hm := (hperm e).mp he; rwa [hC'_eq] at hm)).resolve_left
          fun he1 ↦ hne (he1.trans heq.symm)
      · have hRrev_path : R.reverse.IsPath := hR.reverse
        have hxy_rev : s(x, y) ∈ R.reverse.edges := by
          rw [Walk.edges_reverse]; exact List.mem_reverse.mpr hmemR
        rcases hRrev : R.reverse with _ | @⟨_, z₂, _, h₂, R'⟩
        · simp [hRrev] at hxy_rev
        · rw [hRrev, Walk.cons_isPath_iff] at hRrev_path
          have hxy_eq : s(x, y) = s(x, z₂) :=
            (List.mem_cons.mp (by rwa [hRrev] at hxy_rev)).elim id fun hmemR' ↦
              False.elim (hRrev_path.2 (R'.fst_mem_support_of_mem_edges hmemR'))
          have hCrev : (Walk.cons h₂ (R'.concat h₁.symm)).IsCycle := by
            have hc := hC'.reverse; rwa [Walk.reverse_cons, hRrev] at hc
          obtain ⟨hP, _⟩ := (Walk.cons_isCycle_iff (R'.concat h₁.symm) h₂).mp hCrev
          refine ⟨z₂, x, R'.concat h₁.symm, hP, fun e he hne ↦ ?_⟩
          have he_rev : e ∈ (Walk.cons h₂ (R'.concat h₁.symm)).edges := by
            have he' : e ∈ (Walk.cons h₁ R).reverse.edges := by
              rw [Walk.edges_reverse]; exact List.mem_reverse.mpr (hC'_eq ▸ (hperm e).mp he)
            rwa [Walk.reverse_cons, hRrev] at he'
          exact (List.mem_cons.mp he_rev).resolve_left fun he1 ↦ hne (he1.trans hxy_eq.symm)

/-- If `f' ∈ E ∩ c4Closure H f` and `H₁ = SimpleGraph.fromEdgeSet (E ∪ c4Closure H f)` with
`E ⊆ H.edgeSet`, then `c4Closure H₁ f' = c4Closure H f`. -/
private lemma c4Closure_fromEdgeSet_union_eq {W : Type*} {H : SimpleGraph W}
    {E : Set (Sym2 W)} (hE : E ⊆ H.edgeSet) {f f' : Sym2 W}
    (hf'E : f' ∈ E) (hf'cl : f' ∈ c4Closure H f) :
    c4Closure (SimpleGraph.fromEdgeSet (E ∪ c4Closure H f)) f' = c4Closure H f := by
  let H₁ : SimpleGraph W := SimpleGraph.fromEdgeSet (E ∪ c4Closure H f)
  have hH₁_le : H₁ ≤ H := fun u v hadj ↦ by
    rw [fromEdgeSet_adj] at hadj
    exact hadj.1.elim (fun h ↦ hE h) (c4Closure_subset_edgeSet H f ·)
  have hf'_H₁ : f' ∈ H₁.edgeSet := by
    rw [edgeSet_fromEdgeSet]
    induction f' using Sym2.ind with | _ a b => exact ⟨Or.inl hf'E, H.ne_of_adj (hE hf'E)⟩
  refine Set.Subset.antisymm ((c4Closure_mono hH₁_le f').trans (c4Closure_eq_of_mem hf'cl).le)
    fun e he ↦ ?_
  have he' : e ∈ c4Closure H f' := (c4Closure_eq_of_mem hf'cl).symm ▸ he
  refine mem_c4Closure_induct
    (fun _ ↦ self_mem_c4Closure hf'_H₁) (fun ⦃g₁ g₂⦄ _ hs ih ↦ ?_) he'
  obtain ⟨u₀, u₁, u₂, u₃, h₀₁, h₁₂, h₂₃, h₃₀, h02, h13, hg₁, hg₂⟩ :=
    inSameC4_iff_exists_four_vertices.mp hs
  have hmem₁ : ∀ {a b : W}, H.Adj a b →
      s(a, b) ∈ ({s(u₀, u₁), s(u₁, u₂), s(u₂, u₃), s(u₃, u₀)} : Set (Sym2 W)) →
      H₁.Adj a b := fun {a b} hab hs' ↦ by
    have hg₁_cl : g₁ ∈ c4Closure H f :=
      (c4Closure_eq_of_mem hf'cl) ▸ c4Closure_mono hH₁_le f' ih
    have hin : s(a, b) ∈ c4Closure H f := mem_c4Closure_iff.mpr
      ((mem_c4Closure_iff.mp hg₁_cl).trans (C4Equiv.of_inSameC4
        (inSameC4_iff_exists_four_vertices.mpr
          ⟨u₀, u₁, u₂, u₃, h₀₁, h₁₂, h₂₃, h₃₀, h02, h13, hg₁, hs'⟩)))
    rw [fromEdgeSet_adj]; exact ⟨Or.inr hin, hab.ne⟩
  have hs₁ : InSameC4 H₁ g₁ g₂ := inSameC4_iff_exists_four_vertices.mpr
    ⟨u₀, u₁, u₂, u₃, hmem₁ h₀₁ (by simp), hmem₁ h₁₂ (by simp),
      hmem₁ h₂₃ (by simp), hmem₁ h₃₀ (by simp), h02, h13, hg₁, hg₂⟩
  exact mem_c4Closure_iff.mpr ((mem_c4Closure_iff.mp ih).trans (C4Equiv.of_inSameC4 hs₁))

/-- Disjoint-palette ball-cover coloring: if `H₁` is `C_{2r+1}`-free (`r ≥ 1`), `S` is a nonempty
finite vertex set, and every endpoint of an edge in `H₁` lies within extended distance `r` of some
vertex of `S`, then `H₁` is `(|S| * (4 * r))`-colorable. -/
private lemma colorable_of_adj_mem_biUnion_distBall {W : Type*} {H₁ : SimpleGraph W}
    {r : ℕ} (hr : 1 ≤ r) (hfree₁ : (cycleGraph (2 * r + 1)).Free H₁)
    (S : Finset W) (hSne : S.Nonempty)
    (hcov : ∀ {x y : W}, H₁.Adj x y → ∃ u ∈ S, x ∈ distBall H₁ u r) :
    H₁.Colorable (S.card * (4 * r)) := by
  classical
  let colU : ∀ u : W, (H₁.induce (distBall H₁ u r)).Coloring (Fin (4 * r)) :=
    fun u ↦ (colorable_induce_distBall hr hfree₁ u).some
  obtain ⟨u₀, hu₀S⟩ := hSne
  let fn : W → S × Fin (4 * r) := fun x ↦
    if hx : ∃ u ∈ S, x ∈ distBall H₁ u r then
      (⟨Classical.choose hx, (Classical.choose_spec hx).1⟩,
        colU (Classical.choose hx) ⟨x, (Classical.choose_spec hx).2⟩)
    else (⟨u₀, hu₀S⟩, ⟨0, by omega⟩)
  let colH₁ : H₁.Coloring (S × Fin (4 * r)) :=
    Coloring.mk fn fun {x y} hadj heq ↦ by
      have hx : ∃ u ∈ S, x ∈ distBall H₁ u r := hcov hadj
      have hy : ∃ u ∈ S, y ∈ distBall H₁ u r := hcov hadj.symm
      simp only [fn, hx, hy, ↓reduceDIte] at heq
      have hvalid : ∀ (u₁ u₂ : W) (hx₁ : x ∈ distBall H₁ u₁ r) (hy₂ : y ∈ distBall H₁ u₂ r),
          u₁ = u₂ → colU u₁ ⟨x, hx₁⟩ ≍ colU u₂ ⟨y, hy₂⟩ → False := by
        rintro u₁ _ hx₁ hy₂ rfl hc
        exact (colU u₁).valid (v := ⟨x, hx₁⟩) (w := ⟨y, hy₂⟩) hadj (eq_of_heq hc)
      exact hvalid (Classical.choose hx) (Classical.choose hy) (Classical.choose_spec hx).2
        (Classical.choose_spec hy).2 (congrArg (fun p ↦ p.1.1) heq)
        (heq_of_eq (congrArg Prod.snd heq))
  simpa [Fintype.card_prod] using colH₁.colorable

/-- $C_4$-closure coloring bound: if `2 ≤ r`, `H` is `C_{2r+1}`-free, and `f ∈ H.edgeSet` lies on
an odd simple cycle `D` of `H` of length `< 2r + 1`, then
`edgeInducedSubgraph H (c4Closure H f)` is `(8r² - 1)`-colorable. -/
theorem colorable_edgeInducedSubgraph_c4Closure_of_short_odd_cycle {W : Type*} {H : SimpleGraph W}
    {r : ℕ} (hr : 2 ≤ r) (hfree : (cycleGraph (2 * r + 1)).Free H)
    {f : Sym2 W} (hfH : f ∈ H.edgeSet)
    {w₀ : W} {D : H.Walk w₀ w₀} (hDcyc : D.IsCycle) (hDodd : Odd D.length)
    (hfD : f ∈ D.edges) (hDlt : D.length < 2 * r + 1) :
    (edgeInducedSubgraph H (c4Closure H f)).Colorable (8 * r ^ 2 - 1) := by
  classical
  let S : Set ℕ := {n : ℕ | ∃ (w : W) (C : H.Walk w w), C.IsCycle ∧ Odd C.length ∧
    C.length = n ∧ ∃ e ∈ C.edges, e ∈ c4Closure H f}
  have hD_mem : D.length ∈ S := ⟨w₀, D, hDcyc, hDodd, rfl, f, hfD, self_mem_c4Closure hfH⟩
  obtain ⟨w_m, C_min, hCm_cyc, hCm_odd, hCm_len, f', hf'C, hf'cl⟩ := Nat.sInf_mem ⟨D.length, hD_mem⟩
  have hCm_lt : C_min.length < 2 * r + 1 := hCm_len.symm ▸ (Nat.sInf_le hD_mem).trans_lt hDlt
  have hCm_le : C_min.length ≤ 2 * r - 1 := by obtain ⟨k, hk⟩ := hCm_odd; omega
  let EC : Set (Sym2 W) := {e : Sym2 W | e ∈ C_min.edges}
  have hEC_sub : EC ⊆ H.edgeSet := fun _ he ↦ C_min.edges_subset_edgeSet he
  let H₁ : SimpleGraph W := SimpleGraph.fromEdgeSet (EC ∪ c4Closure H f)
  have hH₁_le : H₁ ≤ H := fun u v hadj ↦ by
    rw [fromEdgeSet_adj] at hadj; exact hadj.1.elim (hEC_sub ·) (c4Closure_subset_edgeSet H f ·)
  have hfree₁ : (cycleGraph (2 * r + 1)).Free H₁ :=
    fun hcont ↦ hfree (hcont.trans ⟨⟨Hom.ofLE hH₁_le, Function.injective_id⟩⟩)
  have hC_sub₁ : ∀ e ∈ C_min.edges, e ∈ H₁.edgeSet := fun e he ↦ by
    rw [edgeSet_fromEdgeSet]
    induction e using Sym2.ind with | _ a b => exact ⟨Or.inl he, (C_min.adj_of_mem_edges he).ne⟩
  have hne₁ : C_min.transfer H₁ hC_sub₁ ≠ .nil := by
    cases C_min with | nil => exact False.elim (hCm_cyc.ne_nil rfl) | cons _ _ => intro h; cases h
  let C₁ : H₁.Walk w_m w_m := C_min.transfer H₁ hC_sub₁
  have hC₁_cyc : C₁.IsCycle := (Walk.isCycle_def _).mpr
    ⟨⟨by simpa [C₁] using hCm_cyc.isTrail.edges_nodup⟩, hne₁,
     Walk.support_transfer C_min hC_sub₁ ▸ hCm_cyc.support_nodup⟩
  have hC₁_odd : Odd C₁.length := by simpa [C₁] using hCm_odd
  obtain ⟨_, _, P_acyc, hP_path, hP_edges⟩ := exists_isPath_edges_of_isCycle_erase hCm_cyc hf'C
  have hC₁_short : IsShortestOddCycle C₁ := by
    refine ⟨hC₁_cyc, hC₁_odd, fun u Z hZcyc hZodd ↦ ?_⟩
    let ZH : H.Walk u u := Z.map (Hom.ofLE hH₁_le)
    have hZH_cyc : ZH.IsCycle := hZcyc.map Function.injective_id
    have hex_cl : ∃ e ∈ ZH.edges, e ∈ c4Closure H f := by
      by_contra hno; push Not at hno
      refine not_isCycle_of_edges_subset_isPath hP_path hZH_cyc fun e he ↦ ?_
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp (Walk.edges_map _ _ ▸ he)
      have he₁ : Sym2.map (Hom.ofLE hH₁_le) e₀ ∈ H₁.edgeSet := by
        simpa using Walk.edges_subset_edgeSet Z he₀
      have heC : Sym2.map (Hom.ofLE hH₁_le) e₀ ∈ C_min.edges :=
        ((edgeSet_fromEdgeSet _ ▸ he₁).1).resolve_right (hno _ he)
      exact hP_edges _ heC fun heq ↦ hno _ he (heq ▸ hf'cl)
    obtain ⟨e, heZH, hecl⟩ := hex_cl
    have hmin_le : C_min.length ≤ Z.length := by
      rw [hCm_len]
      exact Nat.sInf_le ⟨u, ZH, hZH_cyc, by simpa [ZH] using hZodd, Walk.length_map _ Z,
        e, heZH, hecl⟩
    rwa [Walk.length_transfer]
  have hcl_eq : c4Closure H₁ f' = c4Closure H f :=
    c4Closure_fromEdgeSet_union_eq hEC_sub hf'C hf'cl
  have hcover_cl : ∀ {e : Sym2 W}, e ∈ c4Closure H f → ∀ {x : W}, x ∈ e →
      ∃ u ∈ C_min.support, H₁.edist u x ≤ ((r - 1 : ℕ) : ℕ∞) := by
    intro e he_cl x hxe
    obtain ⟨z, X, _, hXodd, hXlt, heX, u, huC₁, huX⟩ :=
      exists_short_odd_cycle_of_mem_c4Closure hr hfree₁ hC₁_short
        (by simpa [C₁] using hCm_lt) (by simpa [C₁] using hf'C) (hcl_eq.symm ▸ he_cl)
    have hX_le : X.length ≤ 2 * r - 1 := by obtain ⟨k, hk⟩ := hXodd; omega
    have hxX : x ∈ X.support := by
      induction e using Sym2.ind with | _ a b =>
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact X.fst_mem_support_of_mem_edges heX
        · exact X.snd_mem_support_of_mem_edges heX
    let X' : H₁.Walk u u := X.rotate u huX
    have hx' : x ∈ X'.support := (X.mem_support_rotate_iff u huX).mpr hxX
    have hsum := congrArg Walk.length (X'.take_spec hx')
    rw [Walk.length_append, Walk.length_rotate] at hsum
    refine ⟨u, by simpa [C₁] using huC₁, ?_⟩
    rcases le_or_gt (X'.takeUntil x hx').length (r - 1) with h1 | h1
    · exact (SimpleGraph.edist_le (X'.takeUntil x hx')).trans (ENat.natCast_le_natCast.mpr h1)
    · have h2 : (X'.dropUntil x hx').length ≤ r - 1 := by omega
      exact (SimpleGraph.edist_le (X'.dropUntil x hx').reverse).trans
        (by simpa [Walk.length_reverse] using ENat.natCast_le_natCast.mpr h2)
  let C_supp : Finset W := C_min.support.toFinset
  have hC_ne : C_supp.Nonempty := ⟨w_m, List.mem_toFinset.mpr C_min.start_mem_support⟩
  have hcol_H₁ : H₁.Colorable (C_supp.card * (4 * r)) := by
    refine colorable_of_adj_mem_biUnion_distBall (by omega : 1 ≤ r) hfree₁ C_supp hC_ne ?_
    intro x y hadj; rw [fromEdgeSet_adj] at hadj; rcases hadj.1 with hxC | hxcl
    · exact ⟨x, List.mem_toFinset.mpr (C_min.fst_mem_support_of_mem_edges hxC),
        self_mem_distBall H₁ x r⟩
    · obtain ⟨u, hu, hdist⟩ := hcover_cl hxcl (Sym2.mem_mk_left x y)
      exact ⟨u, List.mem_toFinset.mpr hu,
        hdist.trans (ENat.natCast_le_natCast.mpr (Nat.sub_le r 1))⟩
  have hC_card : C_supp.card = C_min.length := by
    have hnc := ncard_support_of_isCycle hCm_cyc
    rwa [← List.coe_toFinset, Set.ncard_coe_finset] at hnc
  let incl : edgeInducedSubgraph H (c4Closure H f) →g H₁ :=
    ⟨Subtype.val, fun hadj ↦ by rw [fromEdgeSet_adj]; exact ⟨Or.inr hadj.2, hadj.1.ne⟩⟩
  have hcol_cl : (edgeInducedSubgraph H (c4Closure H f)).Colorable (C_min.length * (4 * r)) :=
    (hC_card ▸ hcol_H₁).of_hom incl
  have hr2 : 4 ≤ r ^ 2 := by nlinarith
  have hmul_le : C_min.length * (4 * r) ≤ 8 * r ^ 2 - 1 := by
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ 2 * r),
      Nat.sub_add_cancel (by omega : 1 ≤ 8 * r ^ 2)]
  exact hcol_cl.mono hmul_le

/-- Colorability form of the simply-connected chromatic bound: let `G` be a discretely simply
connected graph and fix `r ≥ 2`. If `φ : G →g H` is a homomorphism into a `C_{2r+1}`-free graph
`H` and some odd simple cycle `C` of `G` satisfies `|φ(V(C))| ≤ 2r + 2`, then `G` is
`(8r² - 1)`-colorable. -/
theorem mainthm_colorable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsSimplyConnected G) {r : ℕ} (hr : 2 ≤ r) (φ : G →g H)
    (hfree : (cycleGraph (2 * r + 1)).Free H)
    (hcyc : ∃ (v₀ : V) (C : G.Walk v₀ v₀), C.IsCycle ∧ Odd C.length ∧
      Set.ncard (φ '' {v | v ∈ C.support}) ≤ 2 * r + 2) :
    G.Colorable (8 * r ^ 2 - 1) := by
  obtain ⟨v₀, C₀, hC₀cyc, hC₀odd, hC₀card⟩ := hcyc
  obtain ⟨f, w₀, D₀, hfH, hD₀cyc, hD₀odd, hfD₀, _, hD₀len, hchi⟩ :=
    exists_edge_odd_cycle_chromaticNumber_le_max_c4Closure_of_isCycle φ hG ⟨hC₀cyc, hC₀odd⟩
  have hD₀_lt : D₀.length < 2 * r + 1 := by
    have hle : D₀.length ≤ 2 * r + 2 := hD₀len.trans hC₀card
    have hne : D₀.length ≠ 2 * r + 1 := fun heq ↦
      hfree ((cycleGraph_isContained_iff (by omega)).mpr ⟨w₀, D₀, hD₀cyc, heq⟩)
    obtain ⟨k, hk⟩ := hD₀odd; omega
  have hcol_cl : (edgeInducedSubgraph H (c4Closure H f)).Colorable (8 * r ^ 2 - 1) :=
    colorable_edgeInducedSubgraph_c4Closure_of_short_odd_cycle hr hfree hfH hD₀cyc hD₀odd hfD₀
      hD₀_lt
  have hr2 : 4 ≤ r ^ 2 := by nlinarith
  exact chromaticNumber_le_iff_colorable.mp <| hchi.trans
    (max_le (ENat.natCast_le_natCast.mpr (by omega : 4 ≤ 8 * r ^ 2 - 1)) hcol_cl.chromaticNumber_le)

/-- Simply-connected chromatic bound: let `G` be a discretely simply connected graph and fix
`r ≥ 2`. If `φ : G →g H` is a homomorphism into a `C_{2r+1}`-free graph `H` and some odd simple
cycle `C` of `G` satisfies `|φ(V(C))| ≤ 2r + 2`, then `G.chromaticNumber < 8r²`. -/
theorem mainthm {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsSimplyConnected G) {r : ℕ} (hr : 2 ≤ r) (φ : G →g H)
    (hfree : (cycleGraph (2 * r + 1)).Free H)
    (hcyc : ∃ (v₀ : V) (C : G.Walk v₀ v₀), C.IsCycle ∧ Odd C.length ∧
      Set.ncard (φ '' {v | v ∈ C.support}) ≤ 2 * r + 2) :
    G.chromaticNumber < ((8 * r ^ 2 : ℕ) : ℕ∞) := by
  have hr2 : 4 ≤ r ^ 2 := by nlinarith
  exact (mainthm_colorable hG hr φ hfree hcyc).chromaticNumber_le.trans_lt
    (ENat.natCast_lt_natCast.mpr (by omega))

/-- If `φ` is not injective on the vertex support of a simple cycle `C`, then the image
`φ '' {v | v ∈ C.support}` has cardinality at most `C.length - 1`. -/
private lemma ncard_image_support_le_pred_of_not_injOn {V W : Type*} {G : SimpleGraph V}
    {v₀ : V} {C : G.Walk v₀ v₀} (hC : C.IsCycle) {φ : V → W}
    (hnotInj : ¬ Set.InjOn φ {v | v ∈ C.support}) :
    Set.ncard (φ '' {v | v ∈ C.support}) ≤ C.length - 1 := by
  classical
  rw [Set.InjOn] at hnotInj; push Not at hnotInj
  obtain ⟨x, hx, y, hy, hφxy, hxy⟩ := hnotInj
  let F : Finset V := C.support.toFinset
  have hF_card : F.card = C.length := by
    have hnc := ncard_support_of_isCycle hC
    rwa [← List.coe_toFinset, Set.ncard_coe_finset] at hnc
  have himg_sub : F.image φ ⊆ (F.erase x).image φ := fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    by_cases hzx : z = x
    · subst hzx; exact Finset.mem_image.mpr
        ⟨y, Finset.mem_erase.mpr ⟨hxy.symm, List.mem_toFinset.mpr hy⟩, hφxy.symm⟩
    · exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzx, hz⟩, rfl⟩
  have hncard_img : Set.ncard (φ '' {v | v ∈ C.support}) = (F.image φ).card := by
    rw [← List.coe_toFinset C.support, ← Finset.coe_image, Set.ncard_coe_finset]
  have hcard_le := (Finset.card_le_card himg_sub).trans Finset.card_image_le
  have herase := Finset.card_erase_add_one (s := F) (List.mem_toFinset.mpr hx)
  omega

/-- Colorability corollary of `mainthm` when `φ : G →g H` is non-injective on a cycle `C` of length
`2r + 3`. -/
theorem mainthm_colorable_of_not_injOn_cycle {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsSimplyConnected G) {r : ℕ} (hr : 2 ≤ r) (φ : G →g H)
    (hfree : (cycleGraph (2 * r + 1)).Free H)
    {v₀ : V} {C : G.Walk v₀ v₀} (hC : C.IsCycle) (hlen : C.length = 2 * r + 3)
    (hnotInj : ¬ Set.InjOn φ {v | v ∈ C.support}) :
    G.Colorable (8 * r ^ 2 - 1) := by
  have hle := ncard_image_support_le_pred_of_not_injOn hC hnotInj
  exact mainthm_colorable hG hr φ hfree ⟨v₀, C, hC, hlen ▸ ⟨r + 1, by omega⟩, by omega⟩

/-- Non-injective `(2r + 3)`-cycle corollary of `mainthm`: if `G` is simply connected, `r ≥ 2`,
`H` is `C_{2r+1}`-free, and `φ : G →g H` is not injective on the support of some simple cycle `C`
of length `2r + 3` in `G`, then `G.chromaticNumber < 8r²`. -/
theorem mainthm_of_not_injOn_cycle {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsSimplyConnected G) {r : ℕ} (hr : 2 ≤ r) (φ : G →g H)
    (hfree : (cycleGraph (2 * r + 1)).Free H)
    {v₀ : V} {C : G.Walk v₀ v₀} (hC : C.IsCycle) (hlen : C.length = 2 * r + 3)
    (hnotInj : ¬ Set.InjOn φ {v | v ∈ C.support}) :
    G.chromaticNumber < ((8 * r ^ 2 : ℕ) : ℕ∞) := by
  have hr2 : 4 ≤ r ^ 2 := by nlinarith
  exact (mainthm_colorable_of_not_injOn_cycle hG hr φ hfree hC hlen hnotInj).chromaticNumber_le
    |>.trans_lt (ENat.natCast_lt_natCast.mpr (by omega))

end MainTheorem

/-! ### 2. Odd-Cycle Freeness of Borsuk Graphs and Induced Subgraphs -/

section BorsukCycleFree

/-- For `r ≥ 1` and `ε ≤ π / (2r + 1)`, the Borsuk graph `borsukGraph n ε` is `C_{2r+1}`-free. -/
theorem borsukGraph_cycleGraph_free (n : ℕ) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ}
    (hε : ε ≤ Real.pi / (2 * r + 1)) : (cycleGraph (2 * r + 1)).Free (borsukGraph n ε) := by
  rw [SimpleGraph.Free, cycleGraph_isContained_iff (by omega : 2 < 2 * r + 1)]
  rintro ⟨x, P, _, hlen⟩
  have hm : ((2 * r + 1 : ℕ) : ℝ) * ε ≤ Real.pi := by
    push_cast
    exact (mul_le_mul_of_nonneg_left hε (by positivity)).trans_eq
      (mul_div_cancel₀ Real.pi (by positivity))
  exact borsukGraph_not_exists_odd_walk_le hm ⟨x, P, hlen ▸ ⟨r, by omega⟩, hlen.le⟩

/-- For `r ≥ 1` and `ε ≤ π / (2r + 1)`, every induced subgraph `(borsukGraph n ε).induce V` is
`C_{2r+1}`-free. -/
theorem induce_borsukGraph_cycleGraph_free (n : ℕ) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ}
    (hε : ε ≤ Real.pi / (2 * r + 1)) (V : Set (Sphere n)) :
    (cycleGraph (2 * r + 1)).Free ((borsukGraph n ε).induce V) := fun ⟨e⟩ ↦
  borsukGraph_cycleGraph_free n hr hε
    ⟨⟨⟨fun i ↦ (e i).1, fun h ↦ e.toHom.map_rel h⟩, Subtype.val_injective.comp e.injective'⟩⟩

end BorsukCycleFree

/-! ### 3. Sequences of Borsuk Approximations (`\label{thm:approx-seq}`) -/

section BorsukApproxSequence

/-- For `r ≥ 2` and `δ < (π / (2r + 1)) / 3`, no `δ`-approximation `G` to
`BG(8r² - 2, π / (2r + 1))` admits a homomorphism `φ : G →g H` into a `C_{2r+1}`-free graph `H`
that is non-injective on a cycle of length `2r + 3`. -/
theorem not_exists_not_injOn_cycle_of_isBorsukApproxSet {r : ℕ} (hr : 2 ≤ r) {δ : ℝ}
    (hδ : δ < (Real.pi / (2 * r + 1)) / 3) {V : Set (Sphere (8 * r ^ 2 - 2))}
    (hV : IsBorsukApproxSet (8 * r ^ 2 - 2) δ (Real.pi / (2 * r + 1)) V)
    {W : Type*} {H : SimpleGraph W} (hfree : (cycleGraph (2 * r + 1)).Free H)
    (φ : (borsukGraph (8 * r ^ 2 - 2) (Real.pi / (2 * r + 1))).induce V →g H) :
    ¬ ∃ (v₀ : V) (C : ((borsukGraph (8 * r ^ 2 - 2) (Real.pi / (2 * r + 1))).induce V).Walk v₀ v₀),
      C.IsCycle ∧ C.length = 2 * r + 3 ∧ ¬ Set.InjOn φ {x | x ∈ C.support} := by
  rintro ⟨v₀, C, hC, hlen, hnotInj⟩
  have hr2 : 4 ≤ r ^ 2 := by nlinarith
  let ε : ℝ := Real.pi / (2 * r + 1)
  have hsc : IsSimplyConnected ((borsukGraph (8 * r ^ 2 - 2) ε).induce V) :=
    isBorsukApprox_isSimplyConnected (by omega) hδ hV
  have hchi_lt := mainthm_of_not_injOn_cycle hsc hr φ hfree hC hlen hnotInj
  have hε_pos : 0 < ε := div_pos Real.pi_pos (by positivity)
  have hε_le_pi : ε ≤ Real.pi :=
    div_le_self Real.pi_pos.le (by exact_mod_cast (show 1 ≤ 2 * r + 1 by omega))
  have hchi_ge := isBorsukApprox_chromaticNumber_ge hV hε_le_pi (by dsimp [ε] at hε_pos ⊢; linarith)
  have hn_add : (8 * r ^ 2 - 2) + 2 = 8 * r ^ 2 := by omega
  exact lt_irrefl _ ((hn_add ▸ hchi_ge).trans_lt hchi_lt)

/-- Fix `r ≥ 2`, set `n = 8r² - 2` and `ε = π / (2r + 1)`, let `ε / 3 > δ₀ > δ₁ > ⋯` be a strictly
decreasing sequence tending to `0`, and let `V k` be a `δ k`-approximation to `BG(n, ε)` for each
`k`. Then the family of induced subgraphs `G_k = BG(n, ε)[V_k]` has no finite `C_{2r+1}`-free
homomorphic image. -/
theorem not_exists_finite_cycleFree_hom_of_borsukApprox_seq {r : ℕ} (hr : 2 ≤ r)
    {δ : ℕ → ℝ} (hδ0 : δ 0 < (Real.pi / (2 * r + 1)) / 3) (hδ_anti : StrictAnti δ)
    (hδ_lim : Filter.Tendsto δ Filter.atTop (𝓝 0))
    {V : ℕ → Set (Sphere (8 * r ^ 2 - 2))}
    (hV : ∀ k, IsBorsukApproxSet (8 * r ^ 2 - 2) (δ k) (Real.pi / (2 * r + 1)) (V k))
    {W : Type*} [Finite W] {H : SimpleGraph W} (hfree : (cycleGraph (2 * r + 1)).Free H) :
    ¬ ∀ k : ℕ,
      Nonempty (((borsukGraph (8 * r ^ 2 - 2) (Real.pi / (2 * r + 1))).induce (V k)) →g H) := by
  intro hhom; let _ : Fintype W := Fintype.ofFinite W; have hr2 : 4 ≤ r ^ 2 := by nlinarith
  have hδ_lt : ∀ k : ℕ, δ k < (Real.pi / (2 * r + 1)) / 3 := fun k ↦ by
    cases k with | zero => exact hδ0 | succ k => exact (hδ_anti (Nat.zero_lt_succ k)).trans hδ0
  obtain ⟨δ₀, hδ₀_pos, _, hnoninj⟩ := exists_delta_isBorsukApprox_not_injOn_cycle_of_fintype
    (n := 8 * r ^ 2 - 2) (by omega : 1 ≤ r) (by omega : 1 ≤ 8 * r ^ 2 - 2) (Fintype.card W)
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (hδ_lim.eventually (Iio_mem_nhds hδ₀_pos))
  obtain ⟨φk⟩ := hhom k
  exact not_exists_not_injOn_cycle_of_isBorsukApproxSet hr (hδ_lt k) (hV k) hfree φk
    (hnoninj (hV k).delta_pos (hk k le_rfl).le (hV k) le_rfl φk)

/-- For `r ≥ 2`, any sequence of `δ k`-approximations `V k` to `BG(8r² - 2, π / (2r + 1))` with
`δ k → 0` admits no finite `C_{2r+1}`-free common homomorphic target `H`. -/
theorem not_all_nonempty_hom_of_tendsto_borsukApprox {r : ℕ} (hr : 2 ≤ r)
    {δ : ℕ → ℝ} (hδ_lim : Filter.Tendsto δ Filter.atTop (𝓝 0))
    {V : ℕ → Set (Sphere (8 * r ^ 2 - 2))}
    (hV : ∀ k, IsBorsukApproxSet (8 * r ^ 2 - 2) (δ k) (Real.pi / (2 * r + 1)) (V k))
    {W : Type*} [Finite W] {H : SimpleGraph W} (hfree : (cycleGraph (2 * r + 1)).Free H) :
    ¬ ∀ k : ℕ,
      Nonempty (((borsukGraph (8 * r ^ 2 - 2) (Real.pi / (2 * r + 1))).induce (V k)) →g H) := by
  intro hhom; let _ : Fintype W := Fintype.ofFinite W; have hr2 : 4 ≤ r ^ 2 := by nlinarith
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt, hnoninj⟩ := exists_delta_isBorsukApprox_not_injOn_cycle_of_fintype
    (n := 8 * r ^ 2 - 2) (by omega : 1 ≤ r) (by omega : 1 ≤ 8 * r ^ 2 - 2) (Fintype.card W)
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (hδ_lim.eventually (Iio_mem_nhds hδ₀_pos))
  have hδk_le : δ k ≤ δ₀ := (hk k le_rfl).le
  have hε_pos : 0 < Real.pi / (2 * r + 1) := div_pos Real.pi_pos (by positivity)
  obtain ⟨φk⟩ := hhom k
  exact not_exists_not_injOn_cycle_of_isBorsukApproxSet hr (by linarith) (hV k) hfree φk
    (hnoninj (hV k).delta_pos hδk_le (hV k) le_rfl φk)

end BorsukApproxSequence

end Papers.arxiv_2206_07525
