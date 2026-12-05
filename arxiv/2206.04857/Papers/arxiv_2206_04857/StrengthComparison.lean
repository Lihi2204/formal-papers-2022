module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brandon Alston, Hamidreza Validi, Illya V.
   Hicks, "Mixed integer linear optimization formulations for learning optimal binary
   classification trees", arXiv:2206.04857 (v2), https://arxiv.org/abs/2206.04857. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04857.Formulations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theoretical Strength Comparison of MILO Formulations

Formalization of Section 4 (`main.tex:533-625`, Appendix `main.tex:1139-1234`) of Alston, Validi,
and Hicks (`arXiv:2206.04857v2`), proving the true polyhedral strength hierarchy among
$\mathrm{CUT2}$, $\mathrm{MCF2}$, $\mathrm{MCF1}$, $\mathrm{CUT1}$, and $\mathrm{FlowOCT}$,
together with standard-Lean-axiom refutations of Lemma `\ref{cut1lemma}` and Theorem
`\ref{strengththeorem}`.

## Main declarations

- `Papers.arxiv_2206_04857.flowOCT_flow_eq_sum_subtree`,
  `Papers.arxiv_2206_04857.mcfOne_flow_eq_sum_subtree`,
  `Papers.arxiv_2206_04857.mcfTwo_flow_eq_sum_subtree_indicator`,
  `Papers.arxiv_2206_04857.mcfTwo_sum_commodities_eq_sum_subtree`: subtree flow-telescoping.
- `Papers.arxiv_2206_04857.cutTwo_eq_projCut_mcfTwo`,
  `Papers.arxiv_2206_04857.mcfTwo_eq_mcfOne_projCut`,
  `Papers.arxiv_2206_04857.cutTwo_eq_projCut_mcfOne`: exact equality
  $\mathscr{P}_{\mathrm{CUT2}} = \mathrm{proj}_X(\mathscr{P}_{\mathrm{MCF2}})
  = \mathrm{proj}_X(\mathscr{P}_{\mathrm{MCF1}})$ (Lemma `\ref{mcf2lemma}` and repair of
  `\ref{cut1lemma}`).
- `Papers.arxiv_2206_04857.cutTwo_subset_cutOne`,
  `Papers.arxiv_2206_04857.badPointOne_mem_cutOne`,
  `Papers.arxiv_2206_04857.badPointOne_notMem_cutTwo`,
  `Papers.arxiv_2206_04857.exists_cutOne_not_mem_cutTwo`,
  `Papers.arxiv_2206_04857.cutOnePolytope_eq_cutTwoPolytope_of_le_one`: Lemma `\ref{cut2lemma}`
  ($\mathscr{P}_{\mathrm{CUT2}} \subsetneq \mathscr{P}_{\mathrm{CUT1}}$ for $h \ge 2$, equal for
  $h \le 1$).
- `Papers.arxiv_2206_04857.mcfOne_projBase_subset_flowOCT`,
  `Papers.arxiv_2206_04857.mcfOne_projCut_subset_liftCut_flowOCT`: Lemma `\ref{mcf1lemma}`.
- `Papers.arxiv_2206_04857.cut1lemma_disproof`,
  `Papers.arxiv_2206_04857.cut1lemma_literal_disproof`,
  `Papers.arxiv_2206_04857.cutOne_projBase_not_subset_flowOCT`,
  `Papers.arxiv_2206_04857.strengththeorem_disproof`,
  `Papers.arxiv_2206_04857.strengththeorem_corrected`: refutations and corrected hierarchy.

## Source correspondence

- `main.tex:536-546`: Theorem `\ref{strengththeorem}` (refuted; `strengththeorem_corrected`).
- `main.tex:550-597`: Lemma `\ref{cut2lemma}` and Figure `\ref{fig:badPointOne}`.
- `main.tex:599-601, 1140-1183`: Lemma `\ref{cut1lemma}` (refuted; true $\supseteq$ half proved
  directly).
- `main.tex:602-604, 1186-1234`: Lemma `\ref{mcf2lemma}` (proved directly without
  `\ref{cut1lemma}`).
- `main.tex:605-625`: Lemma `\ref{mcf1lemma}`.

## Formalization notes

- Lemma `\ref{cut1lemma}` (`main.tex:599-601`, `arXiv:2206.04857v2`) is false for all $h \ge 2$
  ($\mathrm{proj}_X(\mathscr{P}_{\mathrm{MCF2}}) = \mathscr{P}_{\mathrm{CUT2}} \subsetneq
  \mathscr{P}_{\mathrm{CUT1}}$; `\eqref{maxFlow23}` at `main.tex:1162` misapplies max-flow/min-cut).
- Theorem `\ref{strengththeorem}` (`main.tex:536-542`, `arXiv:2206.04857v2`) is doubly false for
  $h \ge 2$: $\mathscr{P}_{\mathrm{CUT1}} \neq \mathrm{proj}_X(\mathscr{P}_{\mathrm{MCF2}})$ and
  $\mathrm{proj}_{(p,b,w,s)}(\mathscr{P}_{\mathrm{CUT1}}) \not\subseteq
  \mathrm{proj}_{(p,b,w,s)}(\mathscr{P}_{\mathrm{FlowOCT}})$.
-/

public section

namespace Papers.arxiv_2206_04857

section FlowTelescoping

private lemma one_le_height_of_mem_nonRootSet {h v : ℕ} (hv : v ∈ nonRootSet h) : 1 ≤ h := by
  rw [mem_nonRootSet] at hv
  by_contra hlt; have hz : h = 0 := by omega
  subst hz; simp at hv; omega

private lemma mem_nonRootSet_of_mem_subtree {h v u : ℕ} (hv : v ∈ nonRootSet h)
    (hu : u ∈ subtree h v) : u ∈ nonRootSet h := by
  rw [mem_nonRootSet] at hv ⊢
  rw [mem_subtree, mem_vertexSet] at hu
  have hle := (mem_pathToRoot_le hu.2).1
  have hvu := (mem_pathToRoot_le hu.2).2
  omega

private lemma subtree_subset_nonRootSet {h v : ℕ} (hv : v ∈ nonRootSet h) :
    subtree h v ⊆ nonRootSet h :=
  fun _ hu ↦ mem_nonRootSet_of_mem_subtree hv hu

private lemma sum_subtree_eq_inflow {h : ℕ} (g : ℕ → ℕ → ℝ) (f : ℕ → ℝ)
    (hg0 : ∀ u w, ¬ isTreeArc h u w → g u w = 0)
    (hcons : ∀ u ∈ nonRootSet h, g (parent u) u = g u (leftChild u) + g u (rightChild u) + f u)
    {v : ℕ} (hv : v ∈ nonRootSet h) :
    g (parent v) v = ∑ u ∈ subtree h v, f u := by
  have hEq : ∑ u ∈ subtree h v, f u = ∑ u ∈ subtree h v,
      (g (parent u) u -
        if u ∈ branchSet h then g u (leftChild u) + g u (rightChild u) else 0) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huCons := hcons u (mem_nonRootSet_of_mem_subtree hv hu)
    split_ifs with huB
    · linarith
    · rw [hg0 u (leftChild u) (by simp [isTreeArc_iff, huB]),
        hg0 u (rightChild u) (by simp [isTreeArc_iff, huB])] at huCons; linarith
  rw [hEq, sum_subtree_net_flow h g (nonRootSet_subset_vertexSet h hv)]

/-- In `flowOCTPolytope`, the flow entering any non-root vertex `v` equals the sum of `s^i_u`
over the subtree rooted at `v`. -/
theorem flowOCT_flow_eq_sum_subtree {I F K : Type*} [Fintype F] [Fintype K] {h : ℕ}
    {x : I → F → Bool} {y : I → K} {pt : BasePoint I F K} {z : I → ℕ → ℕ → ℝ}
    (hp : (pt, z) ∈ flowOCTPolytope h x y) (i : I) {v : ℕ} (hv : v ∈ nonRootSet h) :
    z i (parent v) v = ∑ u ∈ subtree h v, pt.s i u := by
  rw [mem_flowOCTPolytope, isFlowOCT_def] at hp; dsimp only at hp
  exact sum_subtree_eq_inflow (z i) (pt.s i) (hp.2.2.1 i) (hp.2.2.2.2.1 i) hv

/-- In `mcfOnePolytope`, the flow entering any non-root vertex `v` equals the sum of `s^i_u`
over the subtree rooted at `v`. -/
theorem mcfOne_flow_eq_sum_subtree {I F K : Type*} [Fintype F] [Fintype K] {h : ℕ}
    {x : I → F → Bool} {y : I → K} {pt : CutPoint I F K} {qt : I → ℝ} {z : I → ℕ → ℕ → ℝ}
    (hp : (pt, qt, z) ∈ mcfOnePolytope h x y) (i : I) {v : ℕ} (hv : v ∈ nonRootSet h) :
    z i (parent v) v = ∑ u ∈ subtree h v, pt.s i u := by
  rw [mem_mcfOnePolytope, isMCF1_def] at hp; dsimp only at hp
  exact sum_subtree_eq_inflow (z i) (pt.s i) (hp.2.2.2.2.1 i) (hp.2.2.2.2.2.2.1 i) hv

/-- In `mcfTwoPolytope`, the flow of commodity `(i, d)` entering non-root vertex `v` equals
`s^i_d` when `d ∈ subtree h v` and `0` otherwise. -/
theorem mcfTwo_flow_eq_sum_subtree_indicator {I F K : Type*} [Fintype F] [Fintype K] {h : ℕ}
    {x : I → F → Bool} {y : I → K} {pt : CutPoint I F K} {z : I → ℕ → ℕ → ℕ → ℝ}
    (hp : (pt, z) ∈ mcfTwoPolytope h x y) (i : I) {d v : ℕ}
    (hd : d ∈ nonRootSet h) (hv : v ∈ nonRootSet h) :
    z i d (parent v) v = if d ∈ subtree h v then pt.s i d else 0 := by
  have hNetD := mcfTwo_netFlow_dest_eq_s (one_le_height_of_mem_nonRootSet hv) hp i hd
  rw [mem_mcfTwoPolytope, isMCF2_def] at hp; dsimp only at hp
  obtain ⟨_, _, _, hz0, _, hCons, _, _, _, _⟩ := hp
  have hSum := sum_subtree_net_flow h (z i d) (nonRootSet_subset_vertexSet h hv)
  have hzLeaf : ∀ u ∉ branchSet h,
      z i d u (leftChild u) = 0 ∧ z i d u (rightChild u) = 0 := fun u hu ↦
    ⟨hz0 i d u _ (Or.inr fun ha ↦ hu (isTreeArc_iff.mp ha).1),
      hz0 i d u _ (Or.inr fun ha ↦ hu (isTreeArc_iff.mp ha).1)⟩
  have hTermNe : ∀ u ∈ subtree h v, u ≠ d →
      z i d (parent u) u -
        (if u ∈ branchSet h then z i d u (leftChild u) + z i d u (rightChild u) else 0) = 0 := by
    intro u hu hud
    have hc := hCons i d hd u (mem_nonRootSet_of_mem_subtree hv hu) hud
    split_ifs with huB
    · linarith
    · rw [(hzLeaf u huB).1, (hzLeaf u huB).2] at hc; linarith
  have hTermD : z i d (parent d) d -
      (if d ∈ branchSet h then z i d d (leftChild d) + z i d d (rightChild d) else 0) =
      pt.s i d := by
    split_ifs with hdB
    · linarith
    · rw [(hzLeaf d hdB).1, (hzLeaf d hdB).2] at hNetD; linarith
  split_ifs with hdSub
  · rw [← hSum, ← Finset.add_sum_erase _ _ hdSub, hTermD,
      Finset.sum_eq_zero fun u hu ↦
        hTermNe u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu), add_zero]
  · rw [← hSum]
    exact Finset.sum_eq_zero fun u hu ↦ hTermNe u hu fun hud ↦ hdSub (hud ▸ hu)

/-- In `mcfTwoPolytope`, the total commodity flow entering any non-root vertex `v` equals the
sum of `s^i_d` over `subtree h v`. -/
theorem mcfTwo_sum_commodities_eq_sum_subtree {I F K : Type*} [Fintype F] [Fintype K] {h : ℕ}
    {x : I → F → Bool} {y : I → K} {pt : CutPoint I F K} {z : I → ℕ → ℕ → ℕ → ℝ}
    (hp : (pt, z) ∈ mcfTwoPolytope h x y) (i : I) {v : ℕ} (hv : v ∈ nonRootSet h) :
    ∑ d ∈ nonRootSet h, z i d (parent v) v = ∑ d ∈ subtree h v, pt.s i d := by
  have hCongr : ∑ d ∈ nonRootSet h, z i d (parent v) v =
      ∑ d ∈ nonRootSet h, (if d ∈ subtree h v then pt.s i d else 0) :=
    Finset.sum_congr rfl fun d hd ↦ mcfTwo_flow_eq_sum_subtree_indicator hp i hd hv
  rw [hCongr, Finset.sum_ite_mem, Finset.inter_eq_right.mpr (subtree_subset_nonRootSet hv)]

end FlowTelescoping

section EquivalenceCycle

private lemma child_mem_pathToRoot_unique {h v u : ℕ} (hv : v ∈ vertexSet h) (hu : 1 ≤ u)
    (huv : u ∈ pathToRoot v) (hne : u ≠ v) :
    (leftChild u ∈ pathToRoot v ∧ rightChild u ∉ pathToRoot v) ∨
    (rightChild u ∈ pathToRoot v ∧ leftChild u ∉ pathToRoot v) := by
  have hDisj := Finset.disjoint_left.mp (disjoint_subtree_left_right h u)
  rcases mem_pathToRoot_of_child hu huv with rfl | hL | hR
  · exact (hne rfl).elim
  · exact Or.inl ⟨hL, fun hR ↦ hDisj (mem_subtree.mpr ⟨hv, hL⟩) (mem_subtree.mpr ⟨hv, hR⟩)⟩
  · exact Or.inr ⟨hR, fun hL ↦ hDisj (mem_subtree.mpr ⟨hv, hL⟩) (mem_subtree.mpr ⟨hv, hR⟩)⟩

private lemma mem_pathToRoot_of_leftChild {v u : ℕ} (hu : 1 ≤ u)
    (hL : leftChild u ∈ pathToRoot v) : u ∈ pathToRoot v := by
  have huL : u ∈ pathToRoot (leftChild u) := by
    rw [pathToRoot_leftChild hu]
    exact Finset.mem_insert_of_mem (self_mem_pathToRoot hu)
  exact pathToRoot_trans huL hL

private lemma mem_pathToRoot_of_rightChild {v u : ℕ} (hu : 1 ≤ u)
    (hR : rightChild u ∈ pathToRoot v) : u ∈ pathToRoot v := by
  have huR : u ∈ pathToRoot (rightChild u) := by
    rw [pathToRoot_rightChild hu]
    exact Finset.mem_insert_of_mem (self_mem_pathToRoot hu)
  exact pathToRoot_trans huR hR

/-- Every point of `cutTwoPolytope` lifts to `mcfTwoPolytope` by routing flow `s^i_d` along the
unique `1, d`-path (`main.tex:533-625`, independent of refuted Lemma `\ref{cut1lemma}`). -/
theorem cutTwo_subset_projCut_mcfTwo {I F K : Type*} [Fintype F] [Fintype K] {h : ℕ}
    {x : I → F → Bool} {y : I → K} :
    cutTwoPolytope h x y ⊆ projCut (mcfTwoPolytope h x y) := by
  intro pt hpt
  rw [mem_cutTwoPolytope, isCut2_def] at hpt
  obtain ⟨hBase, hQ, hCut, hQB, hSumS⟩ := hpt
  have hBase' := hBase
  rw [isBasePoint_def] at hBase'
  have hsNonneg : ∀ i, ∀ v ∈ vertexSet h, 0 ≤ pt.s i v :=
    fun i v hv ↦ (hBase'.2.2.2.2.2.2.2.1 i v hv).1
  let z : I → ℕ → ℕ → ℕ → ℝ := fun i d u w ↦
    if d ∈ nonRootSet h ∧ w ∈ nonRootPath d ∧ u = parent w then pt.s i d else 0
  have hzAt : ∀ i v, v ∈ nonRootSet h → ∀ w,
      z i v (parent w) w = if w ∈ nonRootPath v then pt.s i v else 0 := by
    intro i v hv w
    dsimp only [z]
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 h1.2.1).elim
    · exact (h1 ⟨hv, h2, rfl⟩).elim
    · rfl
  have hzL : ∀ i v, v ∈ nonRootSet h → ∀ u,
      z i v u (leftChild u) = if leftChild u ∈ nonRootPath v then pt.s i v else 0 := by
    intro i v hv u
    simpa only [parent_leftChild] using hzAt i v hv (leftChild u)
  have hzR : ∀ i v, v ∈ nonRootSet h → ∀ u,
      z i v u (rightChild u) = if rightChild u ∈ nonRootPath v then pt.s i v else 0 := by
    intro i v hv u
    simpa only [parent_rightChild] using hzAt i v hv (rightChild u)
  rw [mem_projCut]
  refine ⟨z, ?_⟩
  rw [mem_mcfTwoPolytope, isMCF2_def]
  dsimp only
  refine ⟨hBase, hQ, ?_, ?_, ?_, ?_, ?_, ?_, hQB, hSumS⟩
  · intro i d u w
    dsimp only [z]
    split_ifs with hCond
    · exact hsNonneg i d (nonRootSet_subset_vertexSet h hCond.1)
    · exact le_rfl
  · intro i d u w hNot
    dsimp only [z]
    split_ifs with hCond
    · exfalso
      rcases hNot with hd | harc
      · exact hd hCond.1
      · have hwNR : w ∈ nonRootSet h := nonRootPath_subset_nonRootSet hCond.1 hCond.2.1
        rw [hCond.2.2] at harc
        exact harc (isTreeArc_parent_self hwNR)
    · rfl
  · intro i v hv
    have hvV := nonRootSet_subset_vertexSet h hv
    have hv1 : 1 ∈ pathToRoot v := one_mem_pathToRoot (mem_vertexSet.mp hvV).1
    have hne : (1 : ℕ) ≠ v := by rw [mem_nonRootSet] at hv; omega
    have h1L : leftChild 1 ≠ 1 := by simp [leftChild_apply]
    have h1R : rightChild 1 ≠ 1 := by simp [rightChild_apply]
    rw [hzL i v hv 1, hzR i v hv 1]
    rcases child_mem_pathToRoot_unique hvV le_rfl hv1 hne with ⟨hL, hR⟩ | ⟨hR, hL⟩
    · rw [ite_eq_left_iff.mpr fun hNeg ↦ (hNeg (mem_nonRootPath.mpr ⟨hL, h1L⟩)).elim,
        ite_eq_right_iff.mpr fun hPos ↦ (hR (mem_nonRootPath.mp hPos).1).elim, add_zero]
    · rw [ite_eq_right_iff.mpr fun hPos ↦ (hL (mem_nonRootPath.mp hPos).1).elim,
        ite_eq_left_iff.mpr fun hNeg ↦ (hNeg (mem_nonRootPath.mpr ⟨hR, h1R⟩)).elim, zero_add]
  · intro i v hv u hu huv
    have hvV := nonRootSet_subset_vertexSet h hv
    have hu1 : 1 ≤ u := by rw [mem_nonRootSet] at hu; omega
    have huNe1 : u ≠ 1 := by rw [mem_nonRootSet] at hu; omega
    have hLNe1 : leftChild u ≠ 1 := by simp only [leftChild_apply]; omega
    have hRNe1 : rightChild u ≠ 1 := by simp only [rightChild_apply]; omega
    rw [hzL i v hv u, hzR i v hv u, hzAt i v hv u]
    by_cases huPath : u ∈ pathToRoot v
    · rcases child_mem_pathToRoot_unique hvV hu1 huPath huv with ⟨hL, hR⟩ | ⟨hR, hL⟩
      · rw [ite_eq_left_iff.mpr fun hNeg ↦ (hNeg (mem_nonRootPath.mpr ⟨hL, hLNe1⟩)).elim,
          ite_eq_right_iff.mpr fun hPos ↦ (hR (mem_nonRootPath.mp hPos).1).elim,
          ite_eq_left_iff.mpr fun hNeg ↦ (hNeg (mem_nonRootPath.mpr ⟨huPath, huNe1⟩)).elim]
        ring
      · rw [ite_eq_right_iff.mpr fun hPos ↦ (hL (mem_nonRootPath.mp hPos).1).elim,
          ite_eq_left_iff.mpr fun hNeg ↦ (hNeg (mem_nonRootPath.mpr ⟨hR, hRNe1⟩)).elim,
          ite_eq_left_iff.mpr fun hNeg ↦ (hNeg (mem_nonRootPath.mpr ⟨huPath, huNe1⟩)).elim]
        ring
    · have hLN : leftChild u ∉ pathToRoot v :=
        fun hL ↦ huPath (mem_pathToRoot_of_leftChild hu1 hL)
      have hRN : rightChild u ∉ pathToRoot v :=
        fun hR ↦ huPath (mem_pathToRoot_of_rightChild hu1 hR)
      rw [ite_eq_right_iff.mpr fun hPos ↦ (hLN (mem_nonRootPath.mp hPos).1).elim,
        ite_eq_right_iff.mpr fun hPos ↦ (hRN (mem_nonRootPath.mp hPos).1).elim,
        ite_eq_right_iff.mpr fun hPos ↦ (huPath (mem_nonRootPath.mp hPos).1).elim]
      ring
  · intro i v hv
    have hv1 : 1 < v := by rw [mem_nonRootSet] at hv; omega
    have hvNe1 : v ≠ 1 := by omega
    have hEq : ∑ u ∈ nonRootSet h, z i u (parent v) v =
        ∑ u ∈ nonRootSet h, (if u ∈ subtree h v then pt.s i u else 0) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [hzAt i u hu v]
      by_cases huv : v ∈ pathToRoot u
      · rw [ite_eq_left_iff.mpr fun hNeg ↦ (hNeg (mem_nonRootPath.mpr ⟨huv, hvNe1⟩)).elim,
          ite_eq_left_iff.mpr fun hNeg ↦
            (hNeg (mem_subtree.mpr ⟨nonRootSet_subset_vertexSet h hu, huv⟩)).elim]
      · rw [ite_eq_right_iff.mpr fun hPos ↦ (huv (mem_nonRootPath.mp hPos).1).elim,
          ite_eq_right_iff.mpr fun hPos ↦ (huv (mem_subtree.mp hPos).2).elim]
    rw [hEq, Finset.sum_ite_mem, Finset.inter_eq_right.mpr (subtree_subset_nonRootSet hv)]
    rw [subtree_eq_insert_descendants (nonRootSet_subset_vertexSet h hv),
      Finset.sum_insert (self_notMem_descendants h v)]
    exact hCut i v hv v (self_mem_nonRootPath hv1)
  · intro i v hv
    have hv1 : 1 < v := by rw [mem_nonRootSet] at hv; omega
    rw [hzAt i v hv v, ite_eq_left_iff.mpr fun hNeg ↦ (hNeg (self_mem_nonRootPath hv1)).elim]

/-- Forward direction of Lemma `\ref{mcf2lemma}` (`main.tex:602-604, 1186-1221`): aggregating
`MCF2` commodities yields a feasible point of `MCF1`. -/
theorem projCut_mcfTwo_subset_projCut_mcfOne {I F K : Type*} [Fintype F] [Fintype K] {h : ℕ}
    {x : I → F → Bool} {y : I → K} :
    projCut (mcfTwoPolytope h x y) ⊆ projCut (mcfOnePolytope h x y) := by
  intro pt hpt; rw [mem_projCut] at hpt ⊢; obtain ⟨z2, hz2⟩ := hpt
  have hz2' := hz2; rw [mem_mcfTwoPolytope, isMCF2_def] at hz2'; dsimp only at hz2'
  obtain ⟨hBase, hQ, hz2Nonneg, hz2Zero, hRoot, hCons, hCap, hArr, hQB, hSumS⟩ := hz2'
  have hBase' := hBase; rw [isBasePoint_def] at hBase'
  let qt : I → ℝ := fun i ↦ ∑ v ∈ vertexSet h, pt.s i v
  let z1 : I → ℕ → ℕ → ℝ := fun i u w ↦ ∑ d ∈ nonRootSet h, z2 i d u w
  refine ⟨(qt, z1), ?_⟩; rw [mem_mcfOnePolytope, isMCF1_def]; dsimp only
  refine ⟨hBase, hQ, ?_, ?_, ?_, hCap, ?_, ?_, hQB⟩
  · exact fun i ↦ ⟨Finset.sum_nonneg fun v hv ↦ (hBase'.2.2.2.2.2.2.2.1 i v hv).1, hSumS i⟩
  · exact fun i u w ↦ Finset.sum_nonneg fun d _ ↦ hz2Nonneg i d u w
  · exact fun i u w harc ↦ Finset.sum_eq_zero fun d _ ↦ hz2Zero i d u w (Or.inr harc)
  · intro i v hv
    have hOut := mcfTwo_outFlow_dest_eq_zero (one_le_height_of_mem_nonRootSet hv) hz2 i hv
    have hRest : ∑ d ∈ (nonRootSet h).erase v,
        (z2 i d (parent v) v - (z2 i d v (leftChild v) + z2 i d v (rightChild v))) = 0 :=
      Finset.sum_eq_zero fun d hd ↦ by
        have hc := hCons i d (Finset.mem_of_mem_erase hd) v hv (Finset.ne_of_mem_erase hd).symm
        linarith
    have hSplit : ∑ d ∈ nonRootSet h,
        (z2 i d (parent v) v - (z2 i d v (leftChild v) + z2 i d v (rightChild v))) =
        pt.s i v := by
      rw [← Finset.add_sum_erase _ _ hv, hRest, add_zero]; linarith [hArr i v hv]
    dsimp only [z1]; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hSplit; linarith
  · intro i
    have hSumRoot : z1 i 1 (leftChild 1) + z1 i 1 (rightChild 1) =
        ∑ v ∈ nonRootSet h, pt.s i v := by
      dsimp only [z1]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v hv ↦ hRoot i v hv
    dsimp only [qt]
    rw [← insert_one_nonRootSet h, Finset.sum_insert (one_notMem_nonRootSet h), hSumRoot]; ring

/-- Every `MCF1` projection belongs to `cutTwoPolytope` via subtree flow telescoping and
monotonicity of `pt.s` sums (`main.tex:533-625`, independent of `\ref{cut1lemma}`). -/
theorem projCut_mcfOne_subset_cutTwo {I F K : Type*} [Fintype F] [Fintype K] {h : ℕ}
    {x : I → F → Bool} {y : I → K} :
    projCut (mcfOnePolytope h x y) ⊆ cutTwoPolytope h x y := by
  intro pt hpt; rw [mem_projCut] at hpt; obtain ⟨⟨qt, z⟩, hz⟩ := hpt
  have hz' := hz; rw [mem_mcfOnePolytope, isMCF1_def] at hz'; dsimp only at hz'
  obtain ⟨hBase, hQ, hqt, _, _, hCap, _, _, hQB⟩ := hz'
  have hBase' := hBase; rw [isBasePoint_def] at hBase'
  have hsNonneg : ∀ i, ∀ u ∈ vertexSet h, 0 ≤ pt.s i u :=
    fun i u hu ↦ (hBase'.2.2.2.2.2.2.2.1 i u hu).1
  rw [mem_cutTwoPolytope, isCut2_def]; refine ⟨hBase, hQ, ?_, hQB, ?_⟩
  · intro i v hv c hc
    have hcNR := nonRootPath_subset_nonRootSet hv hc
    have hFlowC := mcfOne_flow_eq_sum_subtree hz i hcNR
    have hLe : ∑ u ∈ subtree h v, pt.s i u ≤ ∑ u ∈ subtree h c, pt.s i u :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (subtree_subset_of_mem_path (mem_nonRootPath.mp hc).1)
        fun u hu _ ↦ hsNonneg i u (mem_subtree.mp hu).1
    rw [subtree_eq_insert_descendants (nonRootSet_subset_vertexSet h hv),
      Finset.sum_insert (self_notMem_descendants h v)] at hLe
    linarith [hCap i c hcNR]
  · intro i
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · have hV0 : vertexSet 0 = {1} := by
        ext u; simp only [mem_vertexSet, Finset.mem_singleton]; omega
      rw [hV0, Finset.sum_singleton]; exact (hBase'.2.2.2.2.2.2.2.1 i 1 (one_mem_vertexSet 0)).2
    · rw [mcfOne_sum_s_eq_qt hh hz i]; exact (hqt i).2

/-- Lemma `\ref{mcf2lemma}` (`main.tex:602-604`): `MCF2` and `MCF1` have identical `CutPoint`
projections. -/
theorem mcfTwo_eq_mcfOne_projCut {I F K : Type*} [Fintype F] [Fintype K] {h : ℕ}
    {x : I → F → Bool} {y : I → K} :
    projCut (mcfTwoPolytope h x y) = projCut (mcfOnePolytope h x y) :=
  Set.Subset.antisymm projCut_mcfTwo_subset_projCut_mcfOne
    (projCut_mcfOne_subset_cutTwo.trans cutTwo_subset_projCut_mcfTwo)

/-- Sharp repair of Lemma `\ref{cut1lemma}`: `cutTwoPolytope` equals the `CutPoint` projection
of `mcfTwoPolytope`. -/
theorem cutTwo_eq_projCut_mcfTwo {I F K : Type*} [Fintype F] [Fintype K] {h : ℕ}
    {x : I → F → Bool} {y : I → K} :
    cutTwoPolytope h x y = projCut (mcfTwoPolytope h x y) :=
  Set.Subset.antisymm cutTwo_subset_projCut_mcfTwo
    (projCut_mcfTwo_subset_projCut_mcfOne.trans projCut_mcfOne_subset_cutTwo)

/-- `cutTwoPolytope` equals the `CutPoint` projection of `mcfOnePolytope`. -/
theorem cutTwo_eq_projCut_mcfOne {I F K : Type*} [Fintype F] [Fintype K] {h : ℕ}
    {x : I → F → Bool} {y : I → K} :
    cutTwoPolytope h x y = projCut (mcfOnePolytope h x y) :=
  cutTwo_eq_projCut_mcfTwo.trans mcfTwo_eq_mcfOne_projCut

end EquivalenceCycle

section CutComparisonAndStrictness

/-- Lemma `\ref{cut2lemma}` (inclusion part, `main.tex:550-560`): every point of
`cutTwoPolytope` belongs to `cutOnePolytope`. -/
theorem cutTwo_subset_cutOne {I F K : Type*} [Fintype F] [Fintype K] {h : ℕ}
    {x : I → F → Bool} {y : I → K} :
    cutTwoPolytope h x y ⊆ cutOnePolytope h x y := by
  intro pt hpt
  rw [mem_cutTwoPolytope, isCut2_def] at hpt
  obtain ⟨hBase, hQ, hCut2, hQB, hSumS⟩ := hpt
  have hBase' := hBase
  rw [isBasePoint_def] at hBase'
  have hsNonneg : ∀ i, ∀ u ∈ vertexSet h, 0 ≤ pt.s i u :=
    fun i u hu ↦ (hBase'.2.2.2.2.2.2.2.1 i u hu).1
  rw [mem_cutOnePolytope, isCut1_def]
  refine ⟨hBase, hQ, ?_, hQB, hSumS⟩
  intro i v hv c hc
  have hDescNonneg : 0 ≤ ∑ u ∈ descendants h v, pt.s i u :=
    Finset.sum_nonneg fun u hu ↦ hsNonneg i u (mem_descendants.mp hu).1
  linarith [hCut2 i v hv c hc]

/-- True `⊇` half of Lemma `\ref{cut1lemma}`:
`projCut (mcfTwoPolytope h x y) ⊆ cutOnePolytope h x y`. -/
theorem projCut_mcfTwo_subset_cutOne {I F K : Type*} [Fintype F] [Fintype K] {h : ℕ}
    {x : I → F → Bool} {y : I → K} :
    projCut (mcfTwoPolytope h x y) ⊆ cutOnePolytope h x y := by
  rw [← cutTwo_eq_projCut_mcfTwo]
  exact cutTwo_subset_cutOne

/-- Feature vector `x^1 = (0, 0, 0)` for the counterexample of Figure `\ref{fig:badPointOne}`. -/
def badX : Fin 1 → Fin 3 → Bool := fun _ _ ↦ false

/-- Class label `y^1 = 0` (`1`-indexed `1`) for Figure `\ref{fig:badPointOne}`. -/
def badY : Fin 1 → Fin 1 := fun _ ↦ 0

private def badB (v : ℕ) (f : Fin 3) : ℝ :=
  if v = 1 ∧ f = 0 then 0.75
  else if v = 2 ∧ f = 1 then 0.25
  else if v = 4 ∧ f = 2 then 0.1
  else 0

private def badP (v : ℕ) : ℝ :=
  if v = 1 then 0.25
  else if v = 2 then 0.5
  else if v = 3 then 0.75
  else if v = 4 then 0.15
  else if v = 5 then 0.25
  else if v = 8 ∨ v = 9 then 0.1
  else 0

private def badS (v : ℕ) : ℝ :=
  if v = 4 ∨ v = 8 then 0.1 else 0

private def badQ (v : ℕ) : ℝ :=
  if v = 1 then 1
  else if v = 2 then 0.15
  else if v = 4 ∨ v = 8 then 0.1
  else 0

/-- Concrete fractional point from Figure `\ref{fig:badPointOne}` (`main.tex:569-597`) at
height `h = 3`. -/
def badPointOne : CutPoint (Fin 1) (Fin 3) (Fin 1) where
  b := badB
  w v _ := badP v
  p := badP
  s _ v := badS v
  q _ v := badQ v

private lemma sum_pathToRoot_step {v w : ℕ} (hv : 1 < v) (hw : v / 2 = w) (f : ℕ → ℝ) :
    ∑ u ∈ pathToRoot v, f u = f v + ∑ u ∈ pathToRoot w, f u := by
  have hnot : v ∉ pathToRoot w := fun hmem ↦ by
    have := (mem_pathToRoot_le hmem).2
    omega
  rw [pathToRoot_of_one_lt hv, hw, Finset.sum_insert hnot]

private lemma pathToRoot_2 : pathToRoot 2 = {2, 1} := by
  rw [pathToRoot_of_one_lt (by omega), show (2 : ℕ) / 2 = 1 from rfl, pathToRoot_one]

private lemma pathToRoot_3 : pathToRoot 3 = {3, 1} := by
  rw [pathToRoot_of_one_lt (by omega), show (3 : ℕ) / 2 = 1 from rfl, pathToRoot_one]

private lemma pathToRoot_4 : pathToRoot 4 = {4, 2, 1} := by
  rw [pathToRoot_of_one_lt (by omega), show (4 : ℕ) / 2 = 2 from rfl, pathToRoot_2]

private lemma pathToRoot_5 : pathToRoot 5 = {5, 2, 1} := by
  rw [pathToRoot_of_one_lt (by omega), show (5 : ℕ) / 2 = 2 from rfl, pathToRoot_2]

private lemma pathToRoot_6 : pathToRoot 6 = {6, 3, 1} := by
  rw [pathToRoot_of_one_lt (by omega), show (6 : ℕ) / 2 = 3 from rfl, pathToRoot_3]

private lemma pathToRoot_7 : pathToRoot 7 = {7, 3, 1} := by
  rw [pathToRoot_of_one_lt (by omega), show (7 : ℕ) / 2 = 3 from rfl, pathToRoot_3]

private lemma pathToRoot_8 : pathToRoot 8 = {8, 4, 2, 1} := by
  rw [pathToRoot_of_one_lt (by omega), show (8 : ℕ) / 2 = 4 from rfl, pathToRoot_4]

private lemma sum_pathToRoot_badP_567 {v : ℕ} (hv : v = 5 ∨ v = 6 ∨ v = 7) :
    ∑ u ∈ pathToRoot v, badP u = 1 := by
  rcases hv with rfl | rfl | rfl
  · rw [pathToRoot_5, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton]; norm_num [badP]
  · rw [pathToRoot_6, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton]; norm_num [badP]
  · rw [pathToRoot_7, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton]; norm_num [badP]

private lemma badPointOne_base : IsBasePoint 3 badY badPointOne.toBase := by
  rw [isBasePoint_def]
  simp only [CutPoint.toBase_b, CutPoint.toBase_w, CutPoint.toBase_p, CutPoint.toBase_s,
    badPointOne]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv f; rw [mem_vertexSet] at hv; simp only [badB]; split_ifs <;> first | rfl | omega
  · intro v hv _; rw [mem_vertexSet] at hv; simp only [badP]; split_ifs <;> first | rfl | omega
  · intro v hv; rw [mem_vertexSet] at hv; simp only [badP]; split_ifs <;> first | rfl | omega
  · intro _ v hv; rw [mem_vertexSet] at hv; simp only [badS]; split_ifs <;> first | rfl | omega
  · intro v _ f; simp only [badB]; split_ifs <;> norm_num
  · intro v _ _; simp only [badP]; split_ifs <;> norm_num
  · intro v _; simp only [badP]; split_ifs <;> norm_num
  · intro _ v _; simp only [badS]; split_ifs <;> norm_num
  · intro v _; simp
  · intro v hv
    rw [mem_vertexSet] at hv
    rw [Fin.sum_univ_three]
    rcases (by omega : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ (v = 5 ∨ v = 6 ∨ v = 7) ∨
        (v = 8 ∨ v = 9) ∨ (10 ≤ v ∧ v < 16)) with
      rfl | rfl | rfl | rfl | hv57 | hv89 | hvHi
    · simp only [pathToRoot_one, Finset.sum_singleton]; norm_num [badB, badP]
    · rw [pathToRoot_2, Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num [badB, badP]
    · rw [pathToRoot_3, Finset.sum_insert (by simp), Finset.sum_singleton]; norm_num [badB, badP]
    · rw [pathToRoot_4, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_singleton]; norm_num [badB, badP]
    · have hb0 : ∀ f : Fin 3, badB v f = 0 := by rcases hv57 with rfl | rfl | rfl <;> simp [badB]
      rw [hb0 0, hb0 1, hb0 2, sum_pathToRoot_badP_567 hv57]; norm_num
    · have hDiv : v / 2 = 4 := by omega
      have hb0 : ∀ f : Fin 3, badB v f = 0 := by rcases hv89 with rfl | rfl <;> simp [badB]
      have hp : badP v = 0.1 := by rcases hv89 with rfl | rfl <;> norm_num [badP]
      rw [hb0 0, hb0 1, hb0 2, sum_pathToRoot_step (by omega) hDiv, hp, pathToRoot_4,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      norm_num [badP]
    · have hDiv : v / 2 = 5 ∨ v / 2 = 6 ∨ v / 2 = 7 := by omega
      have hb0 : ∀ f : Fin 3, badB v f = 0 := by
        intro f; simp only [badB]; split_ifs <;> first | rfl | omega
      have hp : badP v = 0 := by simp only [badP]; split_ifs <;> first | rfl | omega
      rw [hb0 0, hb0 1, hb0 2, sum_pathToRoot_step (by omega) rfl, hp,
        sum_pathToRoot_badP_567 hDiv]; norm_num
  · intro v hv f; rw [mem_leafSet] at hv; simp only [badB]; split_ifs <;> first | rfl | omega
  · intro _ v _
    rcases eq_or_ne v 4 with rfl | h4
    · norm_num [badS, badP]
    · rcases eq_or_ne v 8 with rfl | h8
      · norm_num [badS, badP]
      · simp only [badS, h4, h8, or_self, ↓reduceIte, badP]; split_ifs <;> norm_num

/-- `badPointOne` belongs to `cutOnePolytope 3 badX badY` (`main.tex:561-597`). -/
theorem badPointOne_mem_cutOne : badPointOne ∈ cutOnePolytope 3 badX badY := by
  rw [mem_cutOnePolytope, isCut1_def]
  refine ⟨badPointOne_base, ?_, ?_, ?_, ?_⟩
  · rw [isValidQ_def]
    constructor
    · intro _ v hv; rw [mem_vertexSet] at hv; simp only [badPointOne, badQ]
      split_ifs <;> first | rfl | omega
    · intro _ v _; simp only [badPointOne, badQ]; split_ifs <;> norm_num
  · intro i v _ c hc
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    by_cases hv4 : v = 4
    · subst hv4
      rw [mem_nonRootPath, pathToRoot_4] at hc
      rcases hc with ⟨hcM, _⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcM
      rcases hcM with rfl | rfl | rfl <;> norm_num [badPointOne, badS, badQ]
    · by_cases hv8 : v = 8
      · subst hv8
        rw [mem_nonRootPath, pathToRoot_8] at hc
        rcases hc with ⟨hcM, _⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcM
        rcases hcM with rfl | rfl | rfl | rfl <;> norm_num [badPointOne, badS, badQ]
      · have hs0 : badPointOne.s 0 v = 0 := by
          simp only [badPointOne, badS]
          rw [ite_eq_right_iff]
          rintro (rfl | rfl) <;> contradiction
        have hq0 : 0 ≤ badPointOne.q 0 c := by
          simp only [badPointOne, badQ]; split_ifs <;> norm_num
        linarith
  · rw [satisfiesQBranching_def]
    intro i v hv
    rw [mem_branchSet] at hv
    have hvCases : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
    have hF : (Finset.univ.filter fun f : Fin 3 ↦ badX i f = false) = Finset.univ := by
      ext f; simp [badX]
    have hT : (Finset.univ.filter fun f : Fin 3 ↦ badX i f = true) = ∅ := by
      ext f; simp [badX]
    rw [hF, hT, Finset.sum_empty, Fin.sum_univ_three]
    rcases hvCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [badPointOne, badQ, badB, leftChild_apply, rightChild_apply]
  · intro _
    have hV3 : vertexSet 3 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} := by
      ext v; simp only [mem_vertexSet, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hV3]
    norm_num [badPointOne, badS]

/-- `badPointOne` fails `cutTwoPolytope 3 badX badY` at `v = 4`, `c = 2`:
`s^0_4 + s^0_8 + s^0_9 = 0.2 > 0.15 = q^0_2` (`main.tex:562-564`). -/
theorem badPointOne_notMem_cutTwo : badPointOne ∉ cutTwoPolytope 3 badX badY := by
  intro hMem
  rw [mem_cutTwoPolytope, isCut2_def] at hMem
  have hv4 : 4 ∈ nonRootSet 3 := by rw [mem_nonRootSet]; decide
  have hc2 : 2 ∈ nonRootPath 4 := by rw [mem_nonRootPath, pathToRoot_4]; decide
  have h8Desc : 8 ∈ descendants 3 4 := by
    rw [mem_descendants, mem_vertexSet, pathToRoot_8]; decide
  have hIne := hMem.2.2.1 0 4 hv4 2 hc2
  have hs8 : badPointOne.s 0 8 ≤ ∑ u ∈ descendants 3 4, badPointOne.s 0 u :=
    Finset.single_le_sum (fun u _ ↦ by simp only [badPointOne, badS]; split_ifs <;> norm_num)
      h8Desc
  have hs4Val : badPointOne.s 0 4 = 0.1 := by norm_num [badPointOne, badS]
  have hs8Val : badPointOne.s 0 8 = 0.1 := by norm_num [badPointOne, badS]
  have hq2Val : badPointOne.q 0 2 = 0.15 := by norm_num [badPointOne, badQ]
  linarith

private def sB (dir : Bool) : ℕ := if dir then 3 else 2
private def sO (dir : Bool) : ℕ := if dir then 2 else 3
private def sC (dir : Bool) : ℕ := if dir then 7 else 4
private def sS (dir : Bool) : ℕ := if dir then 6 else 5

private noncomputable def sP (dir : Bool) (v : ℕ) : ℝ :=
  if v = sO dir then 1 else if v = sB dir ∨ v = sC dir ∨ v = sS dir then (1 / 2 : ℝ) else 0

private noncomputable def strictPt {I F K : Type*} (i₀ : I) (f₀ : F) (k₀ : K) (dir : Bool)
    [DecidableEq I] [DecidableEq F] [DecidableEq K] : CutPoint I F K where
  b v f := if f = f₀ then (if v = 1 then 1 else if v = sB dir then (1 / 2 : ℝ) else 0) else 0
  w v k := if k = k₀ then sP dir v else 0
  p v := sP dir v
  s i v := if i = i₀ ∧ (v = sB dir ∨ v = sC dir) then (1 / 2 : ℝ) else 0
  q i v := if i = i₀ ∧ (v = 1 ∨ v = sB dir ∨ v = sC dir) then (1 / 2 : ℝ) else 0

private lemma sum_path_eq_two {v a b : ℕ} (hab : a ≠ b) (ha : a ∈ pathToRoot v)
    (hb : b ∈ pathToRoot v) (f : ℕ → ℝ) (c : ℝ)
    (hf : ∀ u ∈ pathToRoot v, f u = if u = a ∨ u = b then c else 0) :
    ∑ u ∈ pathToRoot v, f u = c + c := by
  have hEq : ∑ u ∈ pathToRoot v, f u =
      ∑ u ∈ pathToRoot v, ((if u = a then c else 0) + (if u = b then c else 0)) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [hf u hu]
    rcases eq_or_ne u a with rfl | hua
    · simp [hab]
    · rcases eq_or_ne u b with rfl | hub
      · simp [hua]
      · simp [hua, hub]
  rw [hEq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [ha, hb, ↓reduceIte]

private lemma sum_path_eq_one {v a : ℕ} (ha : a ∈ pathToRoot v) (f : ℕ → ℝ) (c : ℝ)
    (hf : ∀ u ∈ pathToRoot v, f u = if u = a then c else 0) :
    ∑ u ∈ pathToRoot v, f u = c := by
  have hEq : ∑ u ∈ pathToRoot v, f u = ∑ u ∈ pathToRoot v, (if u = a then c else 0) :=
    Finset.sum_congr rfl hf
  rw [hEq, Finset.sum_ite_eq']
  simp only [ha, ↓reduceIte]

private lemma sP_path_sum (dir : Bool) {h v : ℕ} (hv : v ∈ vertexSet h) :
    (if v = 1 then (1 : ℝ) else if v = sB dir then 1 / 2 else 0) +
      ∑ u ∈ pathToRoot v, sP dir u = 1 := by
  by_cases hv1 : v = 1
  · subst hv1; rw [pathToRoot_one, Finset.sum_singleton]
    cases dir <;> norm_num [sP, sB, sO, sC, sS]
  · have hU := child_mem_pathToRoot_unique hv le_rfl
      (one_mem_pathToRoot (mem_vertexSet.mp hv).1) (Ne.symm hv1)
    have hSplit1 : (sO dir ∈ pathToRoot v ∧ sB dir ∉ pathToRoot v) ∨
        (sB dir ∈ pathToRoot v ∧ sO dir ∉ pathToRoot v) := by
      cases dir
      · simpa [sO, sB, leftChild_apply, rightChild_apply] using hU.symm
      · simpa [sO, sB, leftChild_apply, rightChild_apply] using hU
    rcases hSplit1 with ⟨hO, hBN⟩ | ⟨hB, hON⟩
    · have hneB : v ≠ sB dir :=
        fun hEq ↦ hBN (hEq ▸ self_mem_pathToRoot (mem_vertexSet.mp hv).1)
      have hCN : sC dir ∉ pathToRoot v := fun hC ↦ hBN <| pathToRoot_trans (by
        cases dir
        · simp [sB, sC, pathToRoot_4]
        · simp [sB, sC, pathToRoot_7]) hC
      have hSN : sS dir ∉ pathToRoot v := fun hS ↦ hBN <| pathToRoot_trans (by
        cases dir
        · simp [sB, sS, pathToRoot_5]
        · simp [sB, sS, pathToRoot_6]) hS
      rw [sum_path_eq_one hO (sP dir) 1 fun u hu ↦ ?_]
      · simp [hv1, hneB]
      · have huB : u ≠ sB dir := fun hEq ↦ hBN (hEq ▸ hu)
        have huC : u ≠ sC dir := fun hEq ↦ hCN (hEq ▸ hu)
        have huS : u ≠ sS dir := fun hEq ↦ hSN (hEq ▸ hu)
        simp [sP, huB, huC, huS]
    · by_cases hvsB : v = sB dir
      · subst hvsB
        have hPath : pathToRoot (sB dir) = {sB dir, 1} := by
          cases dir
          · simp [sB, pathToRoot_2]
          · simp [sB, pathToRoot_3]
        rw [hPath, Finset.sum_insert (by cases dir <;> norm_num [sB]), Finset.sum_singleton]
        cases dir <;> norm_num [sP, sB, sO, sC, sS]
      · have h1B : 1 ≤ sB dir := by cases dir <;> norm_num [sB]
        have hU2 := child_mem_pathToRoot_unique hv h1B hB (Ne.symm hvsB)
        have hSplit2 : (sC dir ∈ pathToRoot v ∧ sS dir ∉ pathToRoot v) ∨
            (sS dir ∈ pathToRoot v ∧ sC dir ∉ pathToRoot v) := by
          cases dir
          · simpa [sB, sC, sS, leftChild_apply, rightChild_apply] using hU2
          · simpa [sB, sC, sS, leftChild_apply, rightChild_apply] using hU2.symm
        rcases hSplit2 with ⟨hC, hSN⟩ | ⟨hS, hCN⟩
        · rw [sum_path_eq_two (by cases dir <;> norm_num [sB, sC]) hB hC (sP dir) (1 / 2)
              fun u hu ↦ ?_]
          · simp [hv1, hvsB]; norm_num
          · have huO : u ≠ sO dir := fun hEq ↦ hON (hEq ▸ hu)
            have huS : u ≠ sS dir := fun hEq ↦ hSN (hEq ▸ hu)
            simp [sP, huO, huS]
        · rw [sum_path_eq_two (by cases dir <;> norm_num [sB, sS]) hB hS (sP dir) (1 / 2)
              fun u hu ↦ ?_]
          · simp [hv1, hvsB]; norm_num
          · have huO : u ≠ sO dir := fun hEq ↦ hON (hEq ▸ hu)
            have huC : u ≠ sC dir := fun hEq ↦ hCN (hEq ▸ hu)
            simp [sP, huO, huC]

private lemma strictPt_base {I F K : Type*} [Fintype F] [Fintype K]
    [DecidableEq I] [DecidableEq F] [DecidableEq K] {h : ℕ} (hh : 2 ≤ h)
    (y : I → K) (i₀ : I) (f₀ : F) (dir : Bool) :
    IsBasePoint h y (strictPt i₀ f₀ (y i₀) dir).toBase := by
  have h4le : 4 ≤ 2 ^ h :=
    le_trans (by decide) (Nat.pow_le_pow_right (by omega) hh)
  have h8le : 8 ≤ 2 ^ (h + 1) := by rw [pow_succ]; omega
  have hMemV : ∀ u ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), u ∈ vertexSet h := fun u hu ↦ by
    rw [mem_vertexSet]; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; omega
  have hsBC_V : sB dir ∈ vertexSet h ∧ sO dir ∈ vertexSet h ∧ sC dir ∈ vertexSet h ∧
      sS dir ∈ vertexSet h := by
    cases dir <;> refine ⟨hMemV _ (by simp [sB]), hMemV _ (by simp [sO]),
      hMemV _ (by simp [sC]), hMemV _ (by simp [sS])⟩
  have hsP0 : ∀ v ∉ vertexSet h, sP dir v = 0 := fun v hv ↦ by
    simp only [sP]; split_ifs with hvO hvBCS
    · exact (hv (hvO ▸ hsBC_V.2.1)).elim
    · rcases hvBCS with rfl | rfl | rfl
      · exact (hv hsBC_V.1).elim
      · exact (hv hsBC_V.2.2.1).elim
      · exact (hv hsBC_V.2.2.2).elim
    · rfl
  rw [isBasePoint_def]
  simp only [CutPoint.toBase_b, CutPoint.toBase_w, CutPoint.toBase_p, CutPoint.toBase_s, strictPt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv f; split_ifs with hf hv1 hvB
    · exact (hv (hv1 ▸ hMemV 1 (by simp))).elim
    · exact (hv (hvB ▸ hsBC_V.1)).elim
    · rfl
    · rfl
  · intro v hv k; split_ifs
    · exact hsP0 v hv
    · rfl
  · exact fun v hv ↦ hsP0 v hv
  · intro i v hv; split_ifs with hCond
    · rcases hCond.2 with rfl | rfl
      · exact (hv hsBC_V.1).elim
      · exact (hv hsBC_V.2.2.1).elim
    · rfl
  · intro v _ f; split_ifs <;> norm_num
  · intro v _ k; simp only [sP]; split_ifs <;> norm_num
  · intro v _; simp only [sP]; split_ifs <;> norm_num
  · intro i v _; split_ifs <;> norm_num
  · intro v _; simp [Finset.sum_ite_eq']
  · intro v hv
    have hSumB : ∑ f : F,
        (if f = f₀ then (if v = 1 then (1 : ℝ) else if v = sB dir then 1 / 2 else 0) else 0) =
        if v = 1 then 1 else if v = sB dir then 1 / 2 else 0 := by simp [Finset.sum_ite_eq']
    rw [hSumB]; exact sP_path_sum dir hv
  · intro v hv f; rw [mem_leafSet] at hv
    have hsBle : sB dir ≤ 3 := by cases dir <;> simp [sB]
    split_ifs <;> first | omega | rfl
  · intro i v _
    rcases eq_or_ne i i₀ with rfl | hi
    · rcases eq_or_ne v (sB dir) with rfl | hB
      · cases dir <;> norm_num [sP, sB, sO, sC, sS]
      · rcases eq_or_ne v (sC dir) with rfl | hC
        · cases dir <;> norm_num [sP, sB, sO, sC, sS]
        · simp only [hB, hC, or_self, and_false, ↓reduceIte, sP]; split_ifs <;> norm_num
    · simp only [hi, false_and, ↓reduceIte, sP]; split_ifs <;> norm_num

private lemma strictPt_le_filter {I F K : Type*} [Fintype F]
    [DecidableEq I] [DecidableEq F] [DecidableEq K]
    (x : I → F → Bool) (y : I → K) (i₀ : I) (f₀ : F) (v : ℕ) (c : Bool)
    (hc : x i₀ f₀ = c) :
    (strictPt i₀ f₀ (y i₀) c).b v f₀ ≤
      ∑ f with x i₀ f = c, (strictPt i₀ f₀ (y i₀) c).b v f :=
  Finset.single_le_sum (fun _ _ ↦ by simp only [strictPt]; split_ifs <;> norm_num)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)

private lemma strictPt_qBranching {I F K : Type*} [Fintype F]
    [DecidableEq I] [DecidableEq F] [DecidableEq K] (h : ℕ)
    (x : I → F → Bool) (y : I → K) (i₀ : I) (f₀ : F) :
    SatisfiesQBranching h x (strictPt i₀ f₀ (y i₀) (x i₀ f₀)).b
      (strictPt i₀ f₀ (y i₀) (x i₀ f₀)).q := by
  classical
  rw [satisfiesQBranching_def]
  intro i v hv
  have hNonneg : ∀ (dir : Bool) (P : F → Prop) [DecidablePred P],
      0 ≤ ∑ f with P f, (strictPt i₀ f₀ (y i₀) dir).b v f := fun _ _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ by simp only [strictPt]; split_ifs <;> norm_num
  rcases eq_or_ne i i₀ with rfl | hi
  · rw [mem_branchSet] at hv; have hv1 : 1 ≤ v := hv.1
    by_cases hvRoot : v = 1
    · subst hvRoot
      have hle := strictPt_le_filter x y i f₀ 1 (x i f₀) rfl
      cases hdir : x i f₀
      · have hval : (strictPt i f₀ (y i) false).b 1 f₀ = 1 := by simp [strictPt]
        have hqL : (strictPt i f₀ (y i) false).q i (leftChild 1) = 1 / 2 := by
          simp [strictPt, leftChild_apply, sB, sC]
        have hqR : (strictPt i f₀ (y i) false).q i (rightChild 1) = 0 := by
          simp [strictPt, rightChild_apply, sB, sC]
        rw [hdir] at hle; rw [hqL, hqR]; exact ⟨by linarith, hNonneg _ _⟩
      · have hval : (strictPt i f₀ (y i) true).b 1 f₀ = 1 := by simp [strictPt]
        have hqL : (strictPt i f₀ (y i) true).q i (leftChild 1) = 0 := by
          simp [strictPt, leftChild_apply, sB, sC]
        have hqR : (strictPt i f₀ (y i) true).q i (rightChild 1) = 1 / 2 := by
          simp [strictPt, rightChild_apply, sB, sC]
        rw [hdir] at hle; rw [hqL, hqR]; exact ⟨hNonneg _ _, by linarith⟩
    · by_cases hvsB : v = sB (x i f₀)
      · have hle := strictPt_le_filter x y i f₀ v (x i f₀) rfl
        cases hdir : x i f₀
        · have hv2 : v = 2 := by simpa [sB, hdir] using hvsB
          subst hv2
          have hval : (strictPt i f₀ (y i) false).b 2 f₀ = 1 / 2 := by simp [strictPt, sB]
          have hqL : (strictPt i f₀ (y i) false).q i (leftChild 2) = 1 / 2 := by
            simp [strictPt, leftChild_apply, sB, sC]
          have hqR : (strictPt i f₀ (y i) false).q i (rightChild 2) = 0 := by
            simp [strictPt, rightChild_apply, sB, sC]
          rw [hdir] at hle; rw [hqL, hqR]; exact ⟨by linarith, hNonneg _ _⟩
        · have hv3 : v = 3 := by simpa [sB, hdir] using hvsB
          subst hv3
          have hval : (strictPt i f₀ (y i) true).b 3 f₀ = 1 / 2 := by simp [strictPt, sB]
          have hqL : (strictPt i f₀ (y i) true).q i (leftChild 3) = 0 := by
            simp [strictPt, leftChild_apply, sB, sC]
          have hqR : (strictPt i f₀ (y i) true).q i (rightChild 3) = 1 / 2 := by
            simp [strictPt, rightChild_apply, sB, sC]
          rw [hdir] at hle; rw [hqL, hqR]; exact ⟨hNonneg _ _, by linarith⟩
      · have hsBPar : parent (sB (x i f₀)) = 1 := by cases x i f₀ <;> simp [sB, parent_apply]
        have hsCPar : parent (sC (x i f₀)) = sB (x i f₀) := by
          cases x i f₀ <;> simp [sC, sB, parent_apply]
        have hqZero : ∀ w, parent w = v → (strictPt i f₀ (y i) (x i f₀)).q i w = 0 := by
          intro w hw; simp only [strictPt]; rw [ite_eq_right_iff]; rintro ⟨_, h1 | hB | hC⟩
          · rw [← hw, h1, parent_apply] at hv1; omega
          · exact (hvRoot (hw ▸ hB ▸ hsBPar)).elim
          · exact (hvsB (hw ▸ hC ▸ hsCPar)).elim
        rw [hqZero (leftChild v) (parent_leftChild v),
          hqZero (rightChild v) (parent_rightChild v)]
        exact ⟨hNonneg _ _, hNonneg _ _⟩
  · simp only [strictPt, hi, false_and, ↓reduceIte]; exact ⟨hNonneg _ _, hNonneg _ _⟩

private lemma mem_nonRootPath_sBC {dir : Bool} {v c : ℕ} (hv : v = sB dir ∨ v = sC dir)
    (hc : c ∈ nonRootPath v) : c = sB dir ∨ c = sC dir := by
  cases dir <;> rcases hv with rfl | rfl <;>
    (rw [mem_nonRootPath] at hc; dsimp only [sB, sC] at hc ⊢; norm_num at hc ⊢)
  · rw [pathToRoot_2] at hc; rcases hc.1 |> Finset.mem_insert.mp with rfl | h
    · exact Or.inl rfl
    · exact (hc.2 (Finset.mem_singleton.mp h)).elim
  · rw [pathToRoot_4] at hc; rcases hc with ⟨hcM, hc1⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcM
    rcases hcM with rfl | rfl | rfl <;> [exact Or.inr rfl; exact Or.inl rfl; exact (hc1 rfl).elim]
  · rw [pathToRoot_3] at hc; rcases hc.1 |> Finset.mem_insert.mp with rfl | h
    · exact Or.inl rfl
    · exact (hc.2 (Finset.mem_singleton.mp h)).elim
  · rw [pathToRoot_7] at hc; rcases hc with ⟨hcM, hc1⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcM
    rcases hcM with rfl | rfl | rfl <;> [exact Or.inr rfl; exact Or.inl rfl; exact (hc1 rfl).elim]

private lemma strictPt_mem_cutOne {I F K : Type*} [Fintype F] [Fintype K]
    [DecidableEq I] [DecidableEq F] [DecidableEq K] {h : ℕ} (hh : 2 ≤ h)
    (x : I → F → Bool) (y : I → K) (i₀ : I) (f₀ : F) :
    strictPt i₀ f₀ (y i₀) (x i₀ f₀) ∈ cutOnePolytope h x y := by
  classical
  have h4le : 4 ≤ 2 ^ h := le_trans (by decide) (Nat.pow_le_pow_right (by omega) hh)
  have h8le : 8 ≤ 2 ^ (h + 1) := by rw [pow_succ]; omega
  have hsV : 1 ∈ vertexSet h ∧ sB (x i₀ f₀) ∈ vertexSet h ∧ sC (x i₀ f₀) ∈ vertexSet h := by
    rw [mem_vertexSet, mem_vertexSet, mem_vertexSet]
    cases x i₀ f₀ <;> simp [sB, sC] <;> omega
  rw [mem_cutOnePolytope, isCut1_def]
  refine ⟨strictPt_base hh y i₀ f₀ (x i₀ f₀), ?_, ?_, strictPt_qBranching h x y i₀ f₀, ?_⟩
  · rw [isValidQ_def]
    refine ⟨?_, ?_⟩
    · intro i v hv; simp only [strictPt]; split_ifs with hCond
      · rcases hCond.2 with rfl | rfl | rfl
        · exact (hv hsV.1).elim
        · exact (hv hsV.2.1).elim
        · exact (hv hsV.2.2).elim
      · rfl
    · intro i v _; simp only [strictPt]; split_ifs <;> norm_num
  · intro i v _ c hc; simp only [strictPt]; split_ifs with hs hq
    · norm_num
    · exact (hq ⟨hs.1, Or.inr (mem_nonRootPath_sBC hs.2 hc)⟩).elim
    · norm_num
    · exact le_rfl
  · intro i; rcases eq_or_ne i i₀ with rfl | hi
    · have hBC : sB (x i f₀) ≠ sC (x i f₀) := by cases x i f₀ <;> simp [sB, sC]
      have hEq : ∑ v ∈ vertexSet h, (strictPt i f₀ (y i) (x i f₀)).s i v =
          ∑ v ∈ vertexSet h,
            ((if v = sB (x i f₀) then (1 / 2 : ℝ) else 0) +
              (if v = sC (x i f₀) then 1 / 2 else 0)) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rcases eq_or_ne v (sB (x i f₀)) with rfl | hB
        · simp [strictPt, hBC]
        · rcases eq_or_ne v (sC (x i f₀)) with rfl | hC
          · simp [strictPt, hB]
          · simp [strictPt, hB, hC]
      rw [hEq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [hsV.2.1, hsV.2.2, ↓reduceIte]; norm_num
    · simp only [strictPt, hi, false_and, ↓reduceIte, Finset.sum_const_zero]; norm_num

private lemma strictPt_notMem_cutTwo {I F K : Type*} [Fintype F] [Fintype K]
    [DecidableEq I] [DecidableEq F] [DecidableEq K] {h : ℕ} (hh : 2 ≤ h)
    (x : I → F → Bool) (y : I → K) (i₀ : I) (f₀ : F) :
    strictPt i₀ f₀ (y i₀) (x i₀ f₀) ∉ cutTwoPolytope h x y := by
  classical
  intro hMem
  rw [mem_cutTwoPolytope, isCut2_def] at hMem
  set dir := x i₀ f₀
  have h4le : 4 ≤ 2 ^ h := le_trans (by decide) (Nat.pow_le_pow_right (by omega) hh)
  have h8le : 8 ≤ 2 ^ (h + 1) := by rw [pow_succ]; omega
  have hsB_NR : sB dir ∈ nonRootSet h := by rw [mem_nonRootSet]; cases dir <;> simp [sB] <;> omega
  have hsC_V : sC dir ∈ vertexSet h := by rw [mem_vertexSet]; cases dir <;> simp [sC] <;> omega
  have hsC_desc : sC dir ∈ descendants h (sB dir) := mem_descendants.mpr ⟨hsC_V,
    by cases dir <;> simp [sB, sC], by cases dir <;> simp [sB, sC, pathToRoot_4, pathToRoot_7]⟩
  have hIne := hMem.2.2.1 i₀ (sB dir) hsB_NR (sB dir)
    (self_mem_nonRootPath (by cases dir <;> simp [sB]))
  have hsC_le : (strictPt i₀ f₀ (y i₀) dir).s i₀ (sC dir) ≤
      ∑ u ∈ descendants h (sB dir), (strictPt i₀ f₀ (y i₀) dir).s i₀ u :=
    Finset.single_le_sum (fun u _ ↦ by simp only [strictPt]; split_ifs <;> norm_num) hsC_desc
  have hsB_val : (strictPt i₀ f₀ (y i₀) dir).s i₀ (sB dir) = 1 / 2 := by simp [strictPt]
  have hsC_val : (strictPt i₀ f₀ (y i₀) dir).s i₀ (sC dir) = 1 / 2 := by simp [strictPt]
  have hqB_val : (strictPt i₀ f₀ (y i₀) dir).q i₀ (sB dir) = 1 / 2 := by simp [strictPt]
  linarith

/-- Strict inclusion part of Lemma `\ref{cut2lemma}` for every height `h ≥ 2` and every
nonempty dataset `(x, y)` (`main.tex:550-597`). -/
theorem exists_cutOne_not_mem_cutTwo {I F K : Type*} [Fintype F] [Fintype K]
    [Nonempty I] [Nonempty F] {h : ℕ} (hh : 2 ≤ h)
    (x : I → F → Bool) (y : I → K) :
    ∃ pt : CutPoint I F K, pt ∈ cutOnePolytope h x y ∧ pt ∉ cutTwoPolytope h x y := by
  classical
  exact ⟨strictPt (Classical.arbitrary I) (Classical.arbitrary F) (y (Classical.arbitrary I))
      (x (Classical.arbitrary I) (Classical.arbitrary F)),
    strictPt_mem_cutOne hh x y (Classical.arbitrary I) (Classical.arbitrary F),
    strictPt_notMem_cutTwo hh x y (Classical.arbitrary I) (Classical.arbitrary F)⟩

/-- For trees of height `h ≤ 1`, every non-root vertex is a leaf so `cutOnePolytope` and
`cutTwoPolytope` coincide. -/
theorem cutOnePolytope_eq_cutTwoPolytope_of_le_one {I F K : Type*} [Fintype F] [Fintype K]
    {h : ℕ} (hh : h ≤ 1) (x : I → F → Bool) (y : I → K) :
    cutOnePolytope h x y = cutTwoPolytope h x y := by
  refine Set.Subset.antisymm ?_ cutTwo_subset_cutOne
  intro pt hpt; rw [mem_cutOnePolytope, isCut1_def] at hpt
  obtain ⟨hBase, hQ, hCut1, hQB, hSumS⟩ := hpt
  rw [mem_cutTwoPolytope, isCut2_def]; refine ⟨hBase, hQ, ?_, hQB, hSumS⟩
  intro i v hv c hc
  have hDesc0 : descendants h v = ∅ := by
    rw [mem_nonRootSet] at hv
    have hh1 : h = 1 := by
      rcases Nat.eq_zero_or_pos h with rfl | _
      · change 2 ≤ v ∧ v < 2 at hv; omega
      · omega
    subst hh1; apply descendants_leaf; rw [mem_leafSet]; norm_num at hv ⊢; omega
  rw [hDesc0, Finset.sum_empty, add_zero]; exact hCut1 i v hv c hc

end CutComparisonAndStrictness

section MCF1AndFlowOCT

/-- Lemma `\ref{mcf1lemma}` (`main.tex:605-625`, base-space projection): the `(p, b, w, s)`
projection of `mcfOnePolytope` is contained in the `(p, b, w, s)` projection of `flowOCTPolytope`.
-/
theorem mcfOne_projBase_subset_flowOCT {I F K : Type*} [Fintype F] [Fintype K] {h : ℕ}
    {x : I → F → Bool} {y : I → K} :
    projBase (projCut (mcfOnePolytope h x y)) ⊆ projFlowBase (flowOCTPolytope h x y) := by
  intro bp hbp; rw [mem_projBase] at hbp; obtain ⟨q, hq⟩ := hbp; rw [mem_projCut] at hq
  obtain ⟨⟨qt, z⟩, hz⟩ := hq; rw [mem_mcfOnePolytope, isMCF1_def] at hz; dsimp only at hz
  obtain ⟨hBase, _, hqt, hzNonneg, hzZero, hCap, hCons, hRoot, hQB⟩ := hz
  rw [satisfiesQBranching_def] at hQB
  have hBaseEq : (⟨bp.b, bp.w, bp.p, bp.s, q⟩ : CutPoint I F K).toBase = bp := rfl
  rw [hBaseEq] at hBase; rw [mem_projFlowBase]; refine ⟨z, ?_⟩
  rw [mem_flowOCTPolytope, isFlowOCT_def]; refine ⟨hBase, hzNonneg, hzZero, ?_, hCons, ?_⟩
  · exact fun i ↦ by linarith [hRoot i, (hqt i).2]
  · intro i v hv
    have hCapL := hCap i (leftChild v) (leftChild_mem_nonRootSet hv)
    have hCapR := hCap i (rightChild v) (rightChild_mem_nonRootSet hv)
    rw [parent_leftChild] at hCapL; rw [parent_rightChild] at hCapR
    exact ⟨hCapL.trans (hQB i v hv).1, hCapR.trans (hQB i v hv).2⟩

/-- Lemma `\ref{mcf1lemma}` (`main.tex:605-625`, lifted `CutPoint` form):
`projCut (mcfOnePolytope h x y)` is contained in
`liftCut h (projFlowBase (flowOCTPolytope h x y))`. -/
theorem mcfOne_projCut_subset_liftCut_flowOCT {I F K : Type*} [Fintype F] [Fintype K] {h : ℕ}
    {x : I → F → Bool} {y : I → K} :
    projCut (mcfOnePolytope h x y) ⊆ liftCut h (projFlowBase (flowOCTPolytope h x y)) := by
  intro pt hpt
  have hBase : pt.toBase ∈ projFlowBase (flowOCTPolytope h x y) :=
    mcfOne_projBase_subset_flowOCT (mem_projBase.mpr ⟨pt.q, by simpa [CutPoint.mk] using hpt⟩)
  rw [mem_projCut] at hpt; obtain ⟨⟨qt, z⟩, hz⟩ := hpt
  rw [mem_mcfOnePolytope, isMCF1_def] at hz; have hQ := hz.2.1; rw [isValidQ_def] at hQ
  exact mem_liftCut.mpr ⟨hBase, hQ.1, hQ.2⟩

end MCF1AndFlowOCT

section DisproofsAndStrengthHierarchy

/-- Refutation of Lemma `\ref{cut1lemma}` (`main.tex:599-601`, `arXiv:2206.04857v2`) for every
nonempty dataset `(x, y)` and every tree height `h ≥ 2`. -/
theorem cut1lemma_disproof {I F K : Type*} [Fintype F] [Fintype K]
    [Nonempty I] [Nonempty F] {h : ℕ} (hh : 2 ≤ h)
    (x : I → F → Bool) (y : I → K) :
    cutOnePolytope h x y ≠ projCut (mcfTwoPolytope h x y) := by
  intro hEq
  obtain ⟨pt, hIn, hNotIn⟩ := exists_cutOne_not_mem_cutTwo hh x y
  rw [cutTwo_eq_projCut_mcfTwo, ← hEq] at hNotIn
  exact hNotIn hIn

/-- Literal standard-Lean-axiom refutation of the universally quantified Lemma `\ref{cut1lemma}`
(`main.tex:599-601`, `arXiv:2206.04857v2`) under all standing hypotheses. -/
theorem cut1lemma_literal_disproof :
    ¬ ∀ (I F K : Type) [Fintype I] [Fintype F] [Fintype K] [Nonempty I] [Nonempty F] [Nonempty K]
        (h : ℕ), 1 ≤ h → ∀ (x : I → F → Bool) (y : I → K),
        cutOnePolytope h x y = projCut (mcfTwoPolytope h x y) := by
  intro hAll
  exact cut1lemma_disproof (I := Fin 1) (F := Fin 1) (K := Fin 1) (by decide)
    (fun _ _ ↦ false) (fun _ ↦ 0)
    (hAll (Fin 1) (Fin 1) (Fin 1) 2 (by decide) (fun _ _ ↦ false) (fun _ ↦ 0))

/-- Feature vector `x^0 = (false, true)` for the `CUT1 ⊈ FlowOCT` base-space counterexample. -/
def badFlowX : Fin 1 → Fin 2 → Bool := fun _ f ↦ if f = 0 then false else true

/-- Class label `y^0 = 0` for the `CUT1 ⊈ FlowOCT` base-space counterexample. -/
def badFlowY : Fin 1 → Fin 1 := fun _ ↦ 0

private def badFlowB (v : ℕ) (f : Fin 2) : ℝ :=
  if v = 1 then 0.5 else if v = 2 ∧ f = 0 then 0.5 else 0

private def badFlowP (v : ℕ) : ℝ :=
  if v = 2 ∨ v = 4 ∨ v = 5 then 0.5 else if v = 3 then 1 else 0

private def badFlowS (v : ℕ) : ℝ :=
  if v = 2 ∨ v = 4 then 0.5 else 0

private def badFlowQ (v : ℕ) : ℝ :=
  if v = 1 then 1 else if v = 2 ∨ v = 4 then 0.5 else 0

/-- Concrete `h = 2` fractional point showing `projBase (cutOnePolytope 2 badFlowX badFlowY)`
is not contained in `projFlowBase (flowOCTPolytope 2 badFlowX badFlowY)`. -/
def badFlowPoint : CutPoint (Fin 1) (Fin 2) (Fin 1) where
  b := badFlowB
  w v _ := badFlowP v
  p := badFlowP
  s _ v := badFlowS v
  q _ v := badFlowQ v

private lemma badFlowPoint_mem_cutOne : badFlowPoint ∈ cutOnePolytope 2 badFlowX badFlowY := by
  rw [mem_cutOnePolytope, isCut1_def]
  have hBase : IsBasePoint 2 badFlowY badFlowPoint.toBase := by
    rw [isBasePoint_def]
    simp only [CutPoint.toBase_b, CutPoint.toBase_w, CutPoint.toBase_p, CutPoint.toBase_s,
      badFlowPoint]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv f; rw [mem_vertexSet] at hv
      simp only [badFlowB]; split_ifs <;> first | rfl | omega
    · intro v hv _; rw [mem_vertexSet] at hv
      simp only [badFlowP]; split_ifs <;> first | rfl | omega
    · intro v hv; rw [mem_vertexSet] at hv
      simp only [badFlowP]; split_ifs <;> first | rfl | omega
    · intro _ v hv; rw [mem_vertexSet] at hv
      simp only [badFlowS]; split_ifs <;> first | rfl | omega
    · intro v _ f; simp only [badFlowB]; split_ifs <;> norm_num
    · intro v _ _; simp only [badFlowP]; split_ifs <;> norm_num
    · intro v _; simp only [badFlowP]; split_ifs <;> norm_num
    · intro _ v _; simp only [badFlowS]; split_ifs <;> norm_num
    · intro v _; simp
    · intro v hv
      rw [mem_vertexSet] at hv
      rw [Fin.sum_univ_two]
      rcases (by omega : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [pathToRoot_one, Finset.sum_singleton]; norm_num [badFlowB, badFlowP]
      · rw [pathToRoot_2, Finset.sum_insert (by simp), Finset.sum_singleton]
        norm_num [badFlowB, badFlowP]
      · rw [pathToRoot_3, Finset.sum_insert (by simp), Finset.sum_singleton]
        norm_num [badFlowB, badFlowP]
      · rw [pathToRoot_4, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_singleton]; norm_num [badFlowB, badFlowP]
      · rw [pathToRoot_5, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_singleton]; norm_num [badFlowB, badFlowP]
      · rw [pathToRoot_6, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_singleton]; norm_num [badFlowB, badFlowP]
      · rw [pathToRoot_7, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_singleton]; norm_num [badFlowB, badFlowP]
    · intro v hv f; rw [mem_leafSet] at hv
      simp only [badFlowB]; split_ifs <;> first | rfl | omega
    · intro _ v _
      rcases eq_or_ne v 2 with rfl | h2
      · norm_num [badFlowS, badFlowP]
      · rcases eq_or_ne v 4 with rfl | h4
        · norm_num [badFlowS, badFlowP]
        · simp only [badFlowS, badFlowP, h2, h4, or_self, ↓reduceIte]; split_ifs <;> norm_num
  refine ⟨hBase, ?_, ?_, ?_, ?_⟩
  · rw [isValidQ_def]; refine ⟨?_, ?_⟩
    · intro _ v hv; rw [mem_vertexSet] at hv; simp only [badFlowPoint, badFlowQ]
      split_ifs <;> first | rfl | omega
    · intro _ v _; simp only [badFlowPoint, badFlowQ]; split_ifs <;> norm_num
  · intro i v _ c hc
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rcases eq_or_ne v 2 with rfl | h2
    · rw [mem_nonRootPath, pathToRoot_2] at hc; rcases hc with ⟨hcM, _⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcM
      rcases hcM with rfl | rfl <;> norm_num [badFlowPoint, badFlowS, badFlowQ]
    · rcases eq_or_ne v 4 with rfl | h4
      · rw [mem_nonRootPath, pathToRoot_4] at hc; rcases hc with ⟨hcM, _⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcM
        rcases hcM with rfl | rfl | rfl <;> norm_num [badFlowPoint, badFlowS, badFlowQ]
      · have hs0 : badFlowPoint.s 0 v = 0 := by simp [badFlowPoint, badFlowS, h2, h4]
        have hq0 : 0 ≤ badFlowPoint.q 0 c := by
          simp only [badFlowPoint, badFlowQ]; split_ifs <;> norm_num
        linarith
  · rw [satisfiesQBranching_def]; intro i v hv
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi; rw [mem_branchSet] at hv
    have hF : (Finset.univ.filter fun f : Fin 2 ↦ badFlowX 0 f = false) = {0} := by decide
    have hT : (Finset.univ.filter fun f : Fin 2 ↦ badFlowX 0 f = true) = {1} := by decide
    rw [hF, hT, Finset.sum_singleton, Finset.sum_singleton]
    rcases (by omega : v = 1 ∨ v = 2 ∨ v = 3) with rfl | rfl | rfl <;>
      norm_num [badFlowPoint, badFlowQ, badFlowB, leftChild_apply, rightChild_apply]
  · intro _
    have hV2 : vertexSet 2 = {1, 2, 3, 4, 5, 6, 7} := by
      ext v; simp only [mem_vertexSet, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hV2]; norm_num [badFlowPoint, badFlowS]

/-- Counterexample showing `projBase (cutOnePolytope 2 badFlowX badFlowY)` is NOT contained in
`projFlowBase (flowOCTPolytope 2 badFlowX badFlowY)`: `badFlowPoint ∈ cutOnePolytope` satisfies
`s^0_2 + s^0_4 = 1 > 0.5 = b_{1,0}`. -/
theorem cutOne_projBase_not_subset_flowOCT :
    ∃ pt : CutPoint (Fin 1) (Fin 2) (Fin 1),
      pt ∈ cutOnePolytope 2 badFlowX badFlowY ∧
      pt.toBase ∉ projFlowBase (flowOCTPolytope 2 badFlowX badFlowY) := by
  refine ⟨badFlowPoint, badFlowPoint_mem_cutOne, ?_⟩
  rintro hMem; rw [mem_projFlowBase] at hMem; obtain ⟨z, hz⟩ := hMem
  have hFlow := flowOCT_flow_eq_sum_subtree hz 0 (v := 2) (by rw [mem_nonRootSet]; decide)
  have hz' := hz; rw [mem_flowOCTPolytope, isFlowOCT_def] at hz'
  have hBr := (hz'.2.2.2.2.2 0 1 (by rw [mem_branchSet]; decide)).1
  have hSub2 : subtree 2 2 = {2, 4, 5} := by
    rw [subtree_branch (by rw [mem_branchSet]; decide), leftChild_apply, rightChild_apply,
      show 2 * 2 = 4 from rfl, show 2 * 2 + 1 = 5 from rfl,
      subtree_leaf (by rw [mem_leafSet]; decide), subtree_leaf (by rw [mem_leafSet]; decide)]
    decide
  have hF : (Finset.univ.filter fun f : Fin 2 ↦ badFlowX 0 f = false) = {0} := by decide
  rw [parent_apply, show (2 : ℕ) / 2 = 1 from rfl, hSub2] at hFlow
  rw [leftChild_apply, show 2 * 1 = 2 from rfl, hF, Finset.sum_singleton] at hBr
  have hSsum : ∑ u ∈ ({2, 4, 5} : Finset ℕ), badFlowPoint.toBase.s 0 u = 1 := by
    norm_num [badFlowPoint, badFlowS]
  have hBval : badFlowPoint.toBase.b 1 0 = 0.5 := by norm_num [badFlowPoint, badFlowB]
  linarith

/-- Literal standard-Lean-axiom refutation of Theorem `\ref{strengththeorem}` (`main.tex:536-542`,
`arXiv:2206.04857v2`). -/
theorem strengththeorem_disproof :
    ¬ ∀ (I F K : Type) [Fintype I] [Fintype F] [Fintype K] [Nonempty I] [Nonempty F] [Nonempty K]
        (h : ℕ), 1 ≤ h → ∀ (x : I → F → Bool) (y : I → K),
        cutTwoPolytope h x y ⊆ cutOnePolytope h x y ∧
        cutOnePolytope h x y = projCut (mcfTwoPolytope h x y) ∧
        projCut (mcfTwoPolytope h x y) = projCut (mcfOnePolytope h x y) ∧
        projCut (mcfOnePolytope h x y) ⊆ liftCut h (projFlowBase (flowOCTPolytope h x y)) := by
  intro hAll
  exact cut1lemma_literal_disproof fun I F K _ _ _ _ _ _ h hh x y ↦
    (hAll I F K h hh x y).2.1

/-- Corrected polyhedral strength hierarchy replacing Theorem `\ref{strengththeorem}`
(`main.tex:536-542`): `cutTwoPolytope = projCut mcfTwoPolytope = projCut mcfOnePolytope` is
strictly contained in `cutOnePolytope` for `h ≥ 2`, and `projCut mcfOnePolytope` projects into
`projFlowBase flowOCTPolytope`. -/
theorem strengththeorem_corrected {I F K : Type*} [Fintype F] [Fintype K]
    (h : ℕ) (x : I → F → Bool) (y : I → K) :
    cutTwoPolytope h x y = projCut (mcfTwoPolytope h x y) ∧
    projCut (mcfTwoPolytope h x y) = projCut (mcfOnePolytope h x y) ∧
    projCut (mcfOnePolytope h x y) ⊆ cutOnePolytope h x y ∧
    projBase (projCut (mcfOnePolytope h x y)) ⊆ projFlowBase (flowOCTPolytope h x y) ∧
    projCut (mcfOnePolytope h x y) ⊆ liftCut h (projFlowBase (flowOCTPolytope h x y)) :=
  ⟨cutTwo_eq_projCut_mcfTwo, mcfTwo_eq_mcfOne_projCut,
    (cutTwo_eq_projCut_mcfOne (h := h) (x := x) (y := y)).symm ▸ cutTwo_subset_cutOne,
    mcfOne_projBase_subset_flowOCT, mcfOne_projCut_subset_liftCut_flowOCT⟩

end DisproofsAndStrengthHierarchy

end Papers.arxiv_2206_04857
