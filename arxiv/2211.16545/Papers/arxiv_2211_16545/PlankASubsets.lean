module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Dow, Klaas Pieter Hart, Jan van Mill,
   and Hans Vermeer, "Some realcompact spaces", arXiv:2211.16545,
   https://arxiv.org/abs/2211.16545. Original paper copyright (c) 2022-2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Papers.arxiv_2211_16545.PlankA

import Mathlib.Analysis.Real.Cardinality

/-!
# Subsets of the Plank $\mathbb{A}$, $|C(\mathbb{A}, \mathbb{R})|$, and $\mathbb{R}^\kappa$

This module formalizes the closing subsections of Section 5 ("Another plank") and Question 1 of
Dow--Hart--van Mill--Vermeer, *Some realcompact spaces*
(`arXiv:2211.16545`), building on `Papers.arxiv_2211_16545.PlankA`: explicit $C$-embedded
branch sets $N_x$ and countable-closure subsets in $R$, infinite subsets and antichains in
$2^{<\omega}$, density of $\mathfrak{C} \times D$, $|C(\mathbb{A}, \mathbb{R})| = \mathfrak{c}$,
embedding of $\mathbb{A}$ into $\mathbb{R}^{\mathfrak{c}}$, and bounds on `minKappaCStarNotCNat`
($\aleph_0 < \kappa \le \mathfrak{c}$, with $\kappa = \aleph_1$ under `ContinuumHypothesis`).

## Main declarations

- `plankARightSubset`, `plankABranchAccumSet`, `isClosedCopyOfNat_plankARightSubset`,
  `isCEmbedded_plankARightSubset_of_countable_branch_closure`, `plankABranchSet`,
  `plankABranchSet_eq_plankARightSubset`, `isClosedCopyOfNat_plankABranchSet`,
  `isCEmbedded_plankABranchSet`, `exists_infinite_subset_isCEmbedded`,
  `exists_infinite_antichain_not_isCEmbedded`: branch sets $N_x$ and antichains in $2^{<\omega}$.
- `dense_cantorLindelof_prod_nodes_plankA`, `mk_continuousMap_plankA_eq_continuum`,
  `exists_closedCopyOfNat_cStar_not_c_in_eval_plankA`,
  `exists_closedCopyOfNat_cStar_not_c_in_pi_real_continuum`, `minKappaCStarNotCNat`,
  `minKappaCStarNotCNat_def`, `mem_minKappaCStarNotCNat_set_iff`,
  `minKappaCStarNotCNat_le_continuum`, `aleph0_lt_minKappaCStarNotCNat`,
  `minKappaCStarNotCNat_eq_aleph_one_of_continuumHypothesis`: $|C(\mathbb{A}, \mathbb{R})| =
  \mathfrak{c}$, $\mathbb{R}^{\mathfrak{c}}$ embedding, and bounds on $\kappa$.

## Source correspondence

- `main.tex` (`\label{sec:another.plank}`, lines 644–673;
  `\label{question.1}`): branch sets `plankABranchSet`, `isCEmbedded_plankABranchSet`,
  `isCEmbedded_plankARightSubset_of_countable_branch_closure`,
  `exists_infinite_subset_isCEmbedded`, `exists_infinite_antichain_not_isCEmbedded`,
  `dense_cantorLindelof_prod_nodes_plankA`, `mk_continuousMap_plankA_eq_continuum`,
  `exists_closedCopyOfNat_cStar_not_c_in_pi_real_continuum`, `minKappaCStarNotCNat`,
  `mem_minKappaCStarNotCNat_set_iff`, `aleph0_lt_minKappaCStarNotCNat`,
  `minKappaCStarNotCNat_le_continuum`, `minKappaCStarNotCNat_eq_aleph_one_of_continuumHypothesis`.

## Formalization notes

- In `main.tex` (`\label{sec:another.plank}`, lines 658–659, after
  the construction of $N_x$), the paper remarks: *"In a similar fashion every infinite antichain in
  $2^{<\omega}$ yields an infinite $C$-embedded subset as well."* Read as asserting that every
  infinite antichain (and more generally every infinite subset) $A \subseteq 2^{<\omega}$ contains
  an infinite subset whose copy in $R$ is $C$-embedded by the horizontal-outside-a-limit-branch
  extension, this holds (`exists_infinite_subset_isCEmbedded`), and `plankARightSubset A` itself is
  $C$-embedded whenever $A$ has at most countably many branch accumulation points in $2^\omega$
  (`isCEmbedded_plankARightSubset_of_countable_branch_closure`). Read literally as asserting that
  the full set $\{\langle \infty, \eta_D(s) \rangle : s \in A\}$ is $C$-embedded for every
  infinite antichain $A \subseteq 2^{<\omega}$, it does not hold: an infinite antichain
  accumulating on the uncountable Cantor set `cantorSplitFrontier` yields a closed copy of
  $\mathbb{N}$ in $R$ that is not $C$-embedded in $\mathbb{A}$
  (`exists_infinite_antichain_not_isCEmbedded`).
-/

public section

namespace Papers.arxiv_2211_16545

open Filter Function Set Topology unitInterval TopologicalSpace
open scoped BoundedContinuousFunction Cardinal Papers.arxiv_2211_16545

/-! ### 1. Explicit $C$-embedded branch sets $N_x$ and infinite antichains in $2^{<\omega}$ -/

/-- Image $\{\langle \infty, \eta_D(s) \rangle \mid s \in S\} \subseteq R$ of a subset
$S \subseteq 2^{<\omega}$ along the right-hand side of `PlankA`. -/
noncomputable def plankARightSubset (S : Set BinarySeq) : Set PlankA :=
  plankARightNode '' S

theorem plankARightSubset_def (S : Set BinarySeq) :
    plankARightSubset S = plankARightNode '' S := by rfl

@[simp, grind =]
theorem mem_plankARightSubset_iff {S : Set BinarySeq} {p : PlankA} :
    p ∈ plankARightSubset S ↔ ∃ s ∈ S, plankARightNode s = p := by rfl

/-- Set of branch accumulation points $\{x \in 2^\omega \mid x \in \overline{S}\}$ of a subset
$S \subseteq 2^{<\omega}$ inside the tree compactification $cD$. -/
def plankABranchAccumSet (S : Set BinarySeq) : Set (ℕ → Bool) :=
  {x : ℕ → Bool | TreeCompactification.branch x ∈ closure (TreeCompactification.node '' S)}

theorem plankABranchAccumSet_def (S : Set BinarySeq) :
    plankABranchAccumSet S =
      {x : ℕ → Bool | TreeCompactification.branch x ∈ closure (TreeCompactification.node '' S)}
        := by
  rfl

@[simp, grind =]
theorem mem_plankABranchAccumSet_iff {S : Set BinarySeq} {x : ℕ → Bool} :
    x ∈ plankABranchAccumSet S ↔
      TreeCompactification.branch x ∈ closure (TreeCompactification.node '' S) := by rfl

/-- For every infinite subset $S \subseteq 2^{<\omega}$, `plankARightSubset S` is a closed copy of
$\mathbb{N}$ in `PlankA`. -/
theorem isClosedCopyOfNat_plankARightSubset {S : Set BinarySeq} (hS : S.Infinite) :
    IsClosedCopyOfNat (plankARightSubset S) := by
  rw [isClosedCopyOfNat_iff_isClosed_discrete_countable_infinite]
  have hsub : plankARightSubset S ⊆ plankARight := by
    rw [plankARight_eq_range_plankARightNode]
    exact Set.image_subset_range _ _
  have himg_eq : (Subtype.val : plankARight → PlankA) ''
      ((Subtype.val : plankARight → PlankA) ⁻¹' plankARightSubset S) = plankARightSubset S := by
    rw [Subtype.image_preimage_coe]
    exact Set.inter_eq_right.mpr hsub
  have hclosed : IsClosed (plankARightSubset S) :=
    himg_eq ▸ isClosed_plankARight.isClosedMap_subtype_val _ (isClosed_discrete _)
  have hdisc : DiscreteTopology ↥(plankARightSubset S) := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨_, s, hsS, rfl⟩
    refine isOpen_induced_iff.mpr ⟨plankASlice s, (isClopen_plankASlice s).isOpen, ?_⟩
    ext ⟨_, t, _, rfl⟩
    simp only [Set.mem_preimage, mem_plankASlice_iff, Set.mem_singleton_iff, Subtype.ext_iff]
    exact ⟨fun hst ↦ congrArg Subtype.val
        (congrArg plankARightNode (isEmbedding_stoneCechUnit.injective hst)),
      fun hst ↦ congrArg Prod.snd hst⟩
  have : Countable BinarySeq := BinarySeq.countable
  exact ⟨hclosed, hdisc, (Set.to_countable S).image _, hS.image plankARightNode_injective.injOn⟩

/-- Any subset $S \subseteq 2^{<\omega}$ whose branch accumulation set `plankABranchAccumSet S` in
$2^\omega$ is countable yields a $C$-embedded subset `plankARightSubset S` in `PlankA`. -/
theorem isCEmbedded_plankARightSubset_of_countable_branch_closure {S : Set BinarySeq}
    (hcnt : (plankABranchAccumSet S).Countable) :
    IsCEmbedded (plankARightSubset S) := by
  rw [isCEmbedded_iff]
  intro f
  classical
  let fBar : BinarySeq → ℝ := fun s ↦
    if hs : s ∈ S then f ⟨plankARightNode s, ⟨s, hs, rfl⟩⟩ else 0
  let U : Set CantorLindelof := (OnePointLindelof.some '' plankABranchAccumSet S)ᶜ
  have hinfU : OnePointLindelof.infty ∈ U := fun ⟨x, _, h⟩ ↦ OnePointLindelof.some_ne_infty x h
  have hUo : IsOpen U := OnePointLindelof.isOpen_iff.mpr fun _ ↦ hcnt.mono fun x hx ↦ by
    obtain ⟨y, hy, hyx⟩ := not_not.mp hx
    exact OnePointLindelof.some_inj.mp hyx ▸ hy
  have hU_clopen : IsClopen U := OnePointLindelof.isClopen_of_isOpen_of_infty_mem hUo hinfU
  let G : PlankA → ℝ := fun p ↦
    if hp : p.1.2 ∈ Set.range (stoneCechUnit : BinarySeq → StoneCech BinarySeq) then
      if p.1.1 ∈ U then fBar (Classical.choose hp) else 0
    else 0
  have hG_slice : ∀ (s : BinarySeq) (q : PlankA), q ∈ plankASlice s →
      G q = if q.1.1 ∈ U then fBar s else 0 := by
    intro s q hq
    rw [mem_plankASlice_iff] at hq
    have hq_range : q.1.2 ∈ Set.range (stoneCechUnit : BinarySeq → StoneCech BinarySeq) :=
      ⟨s, hq.symm⟩
    have hchoose : Classical.choose hq_range = s :=
      isEmbedding_stoneCechUnit.injective ((Classical.choose_spec hq_range).trans hq)
    simp only [G, hq_range, ↓reduceDIte, hchoose]
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p.1.2 ∈ Set.range (stoneCechUnit : BinarySeq → StoneCech BinarySeq)
    · obtain ⟨s, hs⟩ := hp
      let loc : PlankA → ℝ := fun q ↦ if q.1.1 ∈ U then fBar s else 0
      have hloc_cont : Continuous loc := by
        have h2 : loc = (U.indicator (fun _ : CantorLindelof ↦ fBar s)) ∘
            (fun q : PlankA ↦ q.1.1) := by
          funext q; by_cases hqU : q.1.1 ∈ U <;> simp [loc, hqU]
        exact h2 ▸ (hU_clopen.continuous_indicator continuous_const).comp
          (continuous_fst.comp continuous_subtype_val)
      refine hloc_cont.continuousAt.congr ?_
      filter_upwards [(isClopen_plankASlice s).isOpen.mem_nhds hs.symm] with q hq
      exact (hG_slice s q hq).symm
    · obtain ⟨y, hp1, hp2⟩ := mem_plankATop_iff_exists_treeFiber.mp hp
      by_cases hy : y ∈ plankABranchAccumSet S
      · let O : Set PlankA := {q : PlankA | q.1.1 = OnePointLindelof.some y}
        have hOo : IsOpen O := (OnePointLindelof.isClopen_singleton_some y).isOpen.preimage
          (continuous_fst.comp continuous_subtype_val)
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hOo.mem_nhds hp1] with q hqO
        by_cases hqr : q.1.2 ∈ Set.range (stoneCechUnit : BinarySeq → StoneCech BinarySeq)
        · have hnotU : q.1.1 ∉ U := by
            change q.1.1 = OnePointLindelof.some y at hqO
            exact hqO ▸ fun h ↦ h ⟨y, hy, rfl⟩
          simp only [G, hqr, ↓reduceDIte, hnotU, ↓reduceIte]
        · simp only [G, hqr, ↓reduceDIte]
      · rw [mem_plankABranchAccumSet_iff] at hy
        obtain ⟨N, hN⟩ := TreeCompactification.isOpen_iff.mp isClosed_closure.isOpen_compl y hy
        let O : Set PlankA := {q : PlankA | treeStoneCechMap q.1.2 ∈ TreeCompactification.wedge y N}
        have hOo : IsOpen O := (TreeCompactification.isOpen_wedge y N).preimage
          (treeStoneCechMap.continuous.comp (continuous_snd.comp continuous_subtype_val))
        have hpO : p ∈ O := by
          change treeStoneCechMap p.1.2 ∈ TreeCompactification.wedge y N
          rw [mem_treeFiber_iff.mp hp2]; exact TreeCompactification.branch_self_mem_wedge y N
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hOo.mem_nhds hpO] with q hqO
        by_cases hqr : q.1.2 ∈ Set.range (stoneCechUnit : BinarySeq → StoneCech BinarySeq)
        · obtain ⟨s, hs⟩ := hqr
          have hs_not : s ∉ S := fun hsS ↦ by
            have hnw : TreeCompactification.node s ∈ TreeCompactification.wedge y N := by
              change treeStoneCechMap q.1.2 ∈ TreeCompactification.wedge y N at hqO
              rwa [← hs, treeStoneCechMap_stoneCechUnit] at hqO
            exact hN hnw (subset_closure ⟨s, hsS, rfl⟩)
          rw [hG_slice s q hs.symm]; simp [fBar, hs_not]
        · simp only [G, hqr, ↓reduceDIte]
  refine ⟨⟨G, hG_cont⟩, fun ⟨_, s, hsS, rfl⟩ ↦ ?_⟩
  change G (plankARightNode s) = _
  rw [hG_slice s (plankARightNode s) rfl, coe_plankARightNode]
  simp [hinfU, fBar, hsS]

/-- The explicit branch subset
$N_x = \{\langle \infty, \eta_D(x|_n) \rangle \mid n \in \mathbb{N}\}$ along $R$ associated to a
branch $x \in 2^\omega$. -/
def plankABranchSet (x : ℕ → Bool) : Set PlankA :=
  {p | ∃ n : ℕ, p.1 = (OnePointLindelof.infty, stoneCechUnit (BinarySeq.restrict x n))}

theorem plankABranchSet_def (x : ℕ → Bool) :
    plankABranchSet x =
      {p : PlankA |
        ∃ n : ℕ, p.1 = (OnePointLindelof.infty, stoneCechUnit (BinarySeq.restrict x n))} := by rfl

@[simp, grind =]
theorem mem_plankABranchSet_iff {x : ℕ → Bool} {p : PlankA} :
    p ∈ plankABranchSet x ↔
      ∃ n : ℕ, p.1 = (OnePointLindelof.infty, stoneCechUnit (BinarySeq.restrict x n)) := by rfl

/-- `plankABranchSet x` equals `plankARightSubset (Set.range (BinarySeq.restrict x))`. -/
theorem plankABranchSet_eq_plankARightSubset (x : ℕ → Bool) :
    plankABranchSet x = plankARightSubset (Set.range (BinarySeq.restrict x)) := by
  ext p
  rw [mem_plankABranchSet_iff, mem_plankARightSubset_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨BinarySeq.restrict x n, ⟨n, rfl⟩, Subtype.ext hn.symm⟩,
    fun ⟨_, ⟨n, rfl⟩, hp⟩ ↦ ⟨n, hp ▸ coe_plankARightNode (BinarySeq.restrict x n)⟩⟩

/-- For every $x \in 2^\omega$, `plankABranchSet x` is a closed copy of $\mathbb{N}$ in
`PlankA`. -/
theorem isClosedCopyOfNat_plankABranchSet (x : ℕ → Bool) :
    IsClosedCopyOfNat (plankABranchSet x) := by
  rw [plankABranchSet_eq_plankARightSubset]
  exact isClosedCopyOfNat_plankARightSubset
    (Set.infinite_range_of_injective (BinarySeq.restrict_injective x))

private lemma plankABranchAccumSet_subset_singleton_of_tendsto {s : ℕ → BinarySeq}
    {x : ℕ → Bool}
    (htend : Tendsto (fun n ↦ TreeCompactification.node (s n)) atTop
      (𝓝 (TreeCompactification.branch x))) :
    plankABranchAccumSet (Set.range s) ⊆ {x} := by
  intro y hy
  rw [Set.mem_singleton_iff]
  by_contra hyx
  rw [mem_plankABranchAccumSet_iff] at hy
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ :=
    t2_separation (TreeCompactification.branch_injective.ne hyx).symm
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop'.mp htend U (hUo.mem_nhds hxU)
  let F : Set TreeCompactification :=
    (fun k ↦ TreeCompactification.node (s k)) '' (Finset.range N : Set ℕ)
  have hF_closed : IsClosed F := ((Finset.finite_toSet (Finset.range N)).image _).isClosed
  obtain ⟨_, ⟨⟨htV, htF⟩, _, ⟨k, rfl⟩, rfl⟩⟩ :=
    mem_closure_iff.mp hy (V \ F) (hVo.sdiff hF_closed) ⟨hyV, by simp [F]⟩
  by_cases hk : k < N
  · exact htF ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk), rfl⟩
  · exact Set.disjoint_left.mp hUV (hN k (Nat.le_of_not_lt hk)) htV

/-- For every branch $x \in 2^\omega$, the set $N_x = \{\langle \infty, \eta_D(x|_n) \rangle \mid
n \in \mathbb{N}\}$ is $C$-embedded in $\mathbb{A}$. -/
theorem isCEmbedded_plankABranchSet (x : ℕ → Bool) :
    IsCEmbedded (plankABranchSet x) := by
  rw [plankABranchSet_eq_plankARightSubset]
  refine isCEmbedded_plankARightSubset_of_countable_branch_closure ?_
  exact (Set.countable_singleton x).mono
    (plankABranchAccumSet_subset_singleton_of_tendsto
      (TreeCompactification.tendsto_node_restrict x))

private lemma infinite_append_left_or_right {A : Set BinarySeq} {p : List Bool}
    (hinf : {t ∈ A | p <+: t.toList}.Infinite) :
    {t ∈ A | (p ++ [false]) <+: t.toList}.Infinite ∨
      {t ∈ A | (p ++ [true]) <+: t.toList}.Infinite := by
  by_contra! hnot
  rcases hnot with ⟨hf, ht⟩
  have hsub : {t ∈ A | p <+: t.toList} ⊆
      ({BinarySeq.ofList p} : Set BinarySeq) ∪ {t ∈ A | (p ++ [false]) <+: t.toList} ∪
        {t ∈ A | (p ++ [true]) <+: t.toList} := by
    rintro t ⟨htA, r, hr⟩
    cases r with
    | nil =>
      rw [List.append_nil] at hr
      exact Or.inl (Or.inl (BinarySeq.ext (by simpa using hr.symm)))
    | cons b r' =>
      have hp_cons : (p ++ [b]) <+: t.toList := ⟨r', by simpa [List.append_assoc] using hr⟩
      cases b
      · exact Or.inl (Or.inr ⟨htA, hp_cons⟩)
      · exact Or.inr ⟨htA, hp_cons⟩
  exact hinf (((Set.finite_singleton _).union hf |>.union ht).subset hsub)

/-- Every infinite subset $A \subseteq 2^{<\omega}$ (in particular every infinite antichain in
$2^{<\omega}$) contains an infinite subset $S \subseteq A$ with a single branch accumulation point
in $2^\omega$ whose copy `plankARightSubset S` in $R$ is a closed $C$-embedded copy of $\mathbb{N}$
in $\mathbb{A}$. -/
theorem exists_infinite_subset_isCEmbedded {A : Set BinarySeq} (hinf : A.Infinite) :
    ∃ S ⊆ A, S.Infinite ∧ IsClosedCopyOfNat (plankARightSubset S) ∧
      IsCEmbedded (plankARightSubset S) := by
  classical
  have hbase : ([] : List Bool).length = 0 ∧ {t ∈ A | ([] : List Bool) <+: t.toList}.Infinite :=
    ⟨rfl, by convert hinf using 1; ext t; simp⟩
  let step : ∀ (n : ℕ), {p : List Bool // p.length = n ∧ {t ∈ A | p <+: t.toList}.Infinite} →
      {p : List Bool // p.length = n + 1 ∧ {t ∈ A | p <+: t.toList}.Infinite} := fun _ prev ↦
    let hor := infinite_append_left_or_right prev.2.2
    if hf : {t ∈ A | (prev.1 ++ [false]) <+: t.toList}.Infinite then
      ⟨prev.1 ++ [false], by simp [prev.2.1], hf⟩
    else ⟨prev.1 ++ [true], by simp [prev.2.1], hor.resolve_left hf⟩
  let pref : ∀ n : ℕ, {p : List Bool // p.length = n ∧ {t ∈ A | p <+: t.toList}.Infinite} :=
    Nat.rec ⟨[], hbase⟩ step
  let x : ℕ → Bool := fun n ↦
    if {t ∈ A | ((pref n).1 ++ [false]) <+: t.toList}.Infinite then false else true
  have hpref_succ : ∀ n : ℕ, (pref (n + 1)).1 = (pref n).1 ++ [x n] := fun n ↦ by
    change (step n (pref n)).1 = (pref n).1 ++ [x n]
    by_cases hf : {t ∈ A | ((pref n).1 ++ [false]) <+: t.toList}.Infinite <;> simp [step, x, hf]
  have hpref_eq : ∀ n : ℕ, (pref n).1 = (BinarySeq.restrict x n).toList := by
    intro n; induction n with
    | zero => simp [pref]
    | succ n ih => rw [hpref_succ, ih, BinarySeq.restrict_succ, BinarySeq.toList_ofList]
  have hnonempty : ∀ n : ℕ, ∃ t ∈ A, (BinarySeq.restrict x n).IsPrefix t := fun n ↦ by
    obtain ⟨t, htA, hpre⟩ := (pref n).2.2.nonempty
    exact ⟨t, htA, BinarySeq.isPrefix_iff.mpr (hpref_eq n ▸ hpre)⟩
  choose s hsA hs_le using hnonempty
  have hS_inf : (Set.range s).Infinite := by
    intro hS_fin
    obtain ⟨M, hM⟩ := (hS_fin.image BinarySeq.length).bddAbove
    have h1 : (s (M + 1)).length ≤ M := hM ⟨s (M + 1), ⟨M + 1, rfl⟩, rfl⟩
    have h2 : M + 1 ≤ (s (M + 1)).length := by
      have hlen := BinarySeq.length_le_of_isPrefix (hs_le (M + 1))
      rwa [BinarySeq.restrict_length] at hlen
    omega
  have htend : Tendsto (fun n ↦ TreeCompactification.node (s n)) atTop
      (𝓝 (TreeCompactification.branch x)) := by
    intro U hU; obtain ⟨m, hm⟩ := TreeCompactification.mem_nhds_branch_iff.mp hU
    rw [Filter.mem_map, Filter.mem_atTop_sets]
    exact ⟨m, fun n hmn ↦ hm (TreeCompactification.node_mem_wedge_iff.mpr
      ((BinarySeq.restrict_isPrefix_restrict_iff.mpr hmn).trans (hs_le n)))⟩
  refine ⟨Set.range s, Set.range_subset_iff.mpr hsA, hS_inf,
    isClosedCopyOfNat_plankARightSubset hS_inf,
    isCEmbedded_plankARightSubset_of_countable_branch_closure ?_⟩
  exact (Set.countable_singleton x).mono (plankABranchAccumSet_subset_singleton_of_tendsto htend)

private def cantorAntichainNode (t : BinarySeq) : BinarySeq :=
  BinarySeq.ofList (List.ofFn fun i : Fin (2 * t.length + 2) ↦
    if i.1 = 2 * t.length + 1 then true
    else if h : i.1 % 2 = 0 ∧ i.1 / 2 < t.length then
      t.toList[i.1 / 2]'(by rw [← BinarySeq.length_def]; exact h.2)
    else false)

private lemma cantorAntichainNode_length (t : BinarySeq) :
    (cantorAntichainNode t).length = 2 * t.length + 2 := by simp [cantorAntichainNode]

private lemma cantorAntichainNode_getElem? {t : BinarySeq} {m : ℕ} (hm : m < 2 * t.length + 2) :
    (cantorAntichainNode t).toList[m]? =
      some (if m = 2 * t.length + 1 then true
        else if h : m % 2 = 0 ∧ m / 2 < t.length then
          t.toList[m / 2]'(by rw [← BinarySeq.length_def]; exact h.2)
        else false) := by
  have hlen : (cantorAntichainNode t).toList.length = 2 * t.length + 2 := by
    simp [cantorAntichainNode]
  rw [List.getElem?_eq_getElem (hlen ▸ hm)]
  simp only [cantorAntichainNode, BinarySeq.toList_ofList, List.getElem_ofFn]

private lemma cantorAntichainNode_injective : Function.Injective cantorAntichainNode := by
  intro t₁ t₂ h
  have hlen : t₁.length = t₂.length := by
    have := congrArg BinarySeq.length h
    rw [cantorAntichainNode_length, cantorAntichainNode_length] at this; omega
  apply BinarySeq.ext
  refine List.ext_getElem (by simpa [BinarySeq.length_def] using hlen) fun j hj₁ hj₂ ↦ ?_
  have hj_lt₁ : 2 * j < 2 * t₁.length + 2 := by rw [BinarySeq.length_def]; omega
  have hj_lt₂ : 2 * j < 2 * t₂.length + 2 := by rw [BinarySeq.length_def]; omega
  have hget := congrArg (fun s : BinarySeq ↦ s.toList[2 * j]?) h
  rw [cantorAntichainNode_getElem? hj_lt₁, cantorAntichainNode_getElem? hj_lt₂] at hget
  have hne₁ : 2 * j ≠ 2 * t₁.length + 1 := by omega
  have hne₂ : 2 * j ≠ 2 * t₂.length + 1 := by omega
  have hmod : (2 * j) % 2 = 0 := by omega
  have hdiv : (2 * j) / 2 = j := by omega
  have hlt₁ : (2 * j) / 2 < t₁.length := by rw [hdiv, BinarySeq.length_def]; exact hj₁
  have hlt₂ : (2 * j) / 2 < t₂.length := by rw [hdiv, BinarySeq.length_def]; exact hj₂
  simp only [hne₁, hne₂, ↓reduceIte, hmod, hlt₁, hlt₂, and_self, ↓reduceDIte,
    Option.some.injEq] at hget
  simpa [hdiv] using hget

private lemma isAntichain_range_cantorAntichainNode :
    IsAntichain BinarySeq.IsPrefix (Set.range cantorAntichainNode) := by
  rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ hne hle
  have hlen_le : t₁.length ≤ t₂.length := by
    have := BinarySeq.length_le_of_isPrefix hle
    rw [cantorAntichainNode_length, cantorAntichainNode_length] at this; omega
  rcases eq_or_lt_of_le hlen_le with heq | hlt
  · have hsame : (cantorAntichainNode t₁).toList.length =
        (cantorAntichainNode t₂).toList.length := by
      rw [← BinarySeq.length_def, ← BinarySeq.length_def,
        cantorAntichainNode_length, cantorAntichainNode_length, heq]
    exact hne (BinarySeq.ext ((BinarySeq.isPrefix_iff.mp hle).eq_of_length hsame))
  · have hm₁ : 2 * t₁.length + 1 < 2 * t₁.length + 2 := by omega
    have hm₂ : 2 * t₁.length + 1 < 2 * t₂.length + 2 := by omega
    obtain ⟨r, hr⟩ := BinarySeq.isPrefix_iff.mp hle
    have hget : (cantorAntichainNode t₁).toList[2 * t₁.length + 1]? =
        (cantorAntichainNode t₂).toList[2 * t₁.length + 1]? := by
      have hm_len : 2 * t₁.length + 1 < (cantorAntichainNode t₁).toList.length := by
        rw [← BinarySeq.length_def, cantorAntichainNode_length]; exact hm₁
      rw [← hr, List.getElem?_append_left hm_len]
    rw [cantorAntichainNode_getElem? hm₁, cantorAntichainNode_getElem? hm₂] at hget
    have hne₂ : 2 * t₁.length + 1 ≠ 2 * t₂.length + 1 := by omega
    have hmod : ¬ ((2 * t₁.length + 1) % 2 = 0 ∧ (2 * t₁.length + 1) / 2 < t₂.length) :=
      fun h ↦ by omega
    simp only [↓reduceIte, hne₂, hmod, ↓reduceDIte] at hget
    cases hget

/-- Counterexample refuting the literal full-antichain reading: there exists an infinite antichain
$A \subseteq 2^{<\omega}$ such that `plankARightSubset A` is a closed copy of $\mathbb{N}$ in
$\mathbb{A}$ that is *not* $C$-embedded in $\mathbb{A}$. -/
theorem exists_infinite_antichain_not_isCEmbedded :
    ∃ A : Set BinarySeq,
      IsAntichain BinarySeq.IsPrefix A ∧ A.Infinite ∧
        IsClosedCopyOfNat (plankARightSubset A) ∧ ¬ IsCEmbedded (plankARightSubset A) := by
  let A : Set BinarySeq := Set.range cantorAntichainNode
  have hA_inf : A.Infinite := Set.infinite_range_of_injective cantorAntichainNode_injective
  refine ⟨A, isAntichain_range_cantorAntichainNode, hA_inf,
    isClosedCopyOfNat_plankARightSubset hA_inf, ?_⟩
  rw [isCEmbedded_iff]; intro hC
  have : DiscreteTopology ↥(plankARightSubset A) :=
    (isClosedCopyOfNat_iff_isClosed_discrete_countable_infinite.mp
      (isClosedCopyOfNat_plankARightSubset hA_inf)).2.1
  let f : C(plankARightSubset A, ℝ) :=
    ⟨fun a ↦ ((Classical.choose a.2).length : ℝ), continuous_of_discreteTopology⟩
  obtain ⟨g, hg⟩ := hC f
  have hg_right : ∀ t : BinarySeq,
      g (plankARightNode (cantorAntichainNode t)) = (2 * t.length + 2 : ℝ) := fun t ↦ by
    let atNode : ↥(plankARightSubset A) :=
      ⟨plankARightNode (cantorAntichainNode t), ⟨cantorAntichainNode t, ⟨t, rfl⟩, rfl⟩⟩
    have ha := hg atNode
    have hch : Classical.choose atNode.2 = cantorAntichainNode t :=
      plankARightNode_injective (Classical.choose_spec atNode.2).2
    change g (plankARightNode (cantorAntichainNode t)) = ((Classical.choose atNode.2).length : ℝ)
      at ha
    rw [ha, hch, cantorAntichainNode_length]; push_cast; ring
  let bad : BinarySeq → Set (ℕ → Bool) := fun s ↦
    {x : ℕ → Bool | g (plankANode (OnePointLindelof.some x) s) ≠ g (plankARightNode s)}
  have hbad_cnt : (⋃ s : BinarySeq, bad s).Countable := by
    have : Countable BinarySeq := BinarySeq.countable
    exact Set.countable_iUnion fun s ↦ countable_some_ne_infty_of_continuous_cantorLindelof
      ⟨fun y ↦ g (plankANode y s), g.continuous.comp (continuous_plankANode_left s)⟩
  obtain ⟨x, hxF, hx_good⟩ : ∃ x ∈ cantorSplitFrontier, x ∉ ⋃ s : BinarySeq, bad s := by
    by_contra! hall
    exact not_countable_iff.mpr uncountable_cantorSplitFrontier (hbad_cnt.mono hall).to_subtype
  let tk : ℕ → BinarySeq := fun k ↦ BinarySeq.ofList (List.ofFn fun j : Fin k ↦ x (2 * j.1))
  let sk : ℕ → BinarySeq := fun k ↦ cantorAntichainNode (tk k)
  have htk_len : ∀ k : ℕ, (tk k).length = k := fun k ↦ by simp [tk]
  have hres_sk : ∀ k : ℕ, (BinarySeq.restrict x (2 * k)).IsPrefix (sk k) := fun k ↦ by
    rw [BinarySeq.restrict_isPrefix_iff]
    refine ⟨by simp [sk, cantorAntichainNode_length, htk_len], fun m hm ↦ ?_⟩
    have hm_lt : m < 2 * (tk k).length + 2 := by rw [htk_len]; omega
    rw [show sk k = cantorAntichainNode (tk k) from rfl, cantorAntichainNode_getElem? hm_lt]
    have hne : m ≠ 2 * (tk k).length + 1 := by rw [htk_len]; omega
    by_cases hmod : m % 2 = 0
    · have hdiv : m / 2 < (tk k).length := by rw [htk_len]; omega
      have h2m : 2 * (m / 2) = m := by omega
      simp only [hne, ↓reduceIte, hmod, hdiv, and_self, ↓reduceDIte, tk, BinarySeq.toList_ofList,
        List.getElem_ofFn, h2m]
    · have hx_false : x m = false :=
        (by omega : m = 2 * (m / 2) + 1) ▸ (Set.ext_iff.mp cantorSplitFrontier_def x).mp hxF (m / 2)
      have hnot_even : ¬ (m % 2 = 0 ∧ m / 2 < (tk k).length) := fun h ↦ hmod h.1
      simp only [hne, ↓reduceIte, hnot_even, ↓reduceDIte, hx_false]
  obtain ⟨u, hu_cl⟩ : (⋂ n : ℕ, closure (stoneCechUnit '' (sk '' Set.Ici n))).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ closure (stoneCechUnit '' (sk '' Set.Ici n)))
      (fun n ↦ closure_mono
        (Set.image_mono (Set.image_mono (Set.Ici_subset_Ici.mpr (Nat.le_succ n)))))
      (fun n ↦ ⟨stoneCechUnit (sk n), subset_closure ⟨sk n, ⟨n, Set.mem_Ici.mpr le_rfl, rfl⟩, rfl⟩⟩)
      isClosed_closure.isCompact fun _ ↦ isClosed_closure
  have hu_fib : u ∈ treeFiber x := by
    rw [treeFiber_eq_iInter_closure_wedge]
    refine Set.mem_iInter.mpr fun n ↦ closure_mono (Set.image_mono ?_) (Set.mem_iInter.mp hu_cl n)
    rintro _ ⟨k, hk, rfl⟩
    have hnk : n ≤ k := hk
    exact (BinarySeq.restrict_isPrefix_restrict_iff.mpr (by omega : n ≤ 2 * k)).trans (hres_sk k)
  let px : PlankA := ⟨(OnePointLindelof.some x, u), Or.inr ⟨x, rfl, hu_fib⟩⟩
  have hge : ∀ n : ℕ, (n : ℝ) ≤ g px := fun n ↦ by
    have hp_cl : px ∈ closure (plankANode (OnePointLindelof.some x) '' (sk '' Set.Ici n)) :=
      mem_closure_plankA_of_mem_closure_stoneCech hu_fib (Set.mem_iInter.mp hu_cl n)
    refine closure_minimal ?_ (isClosed_le continuous_const g.continuous) hp_cl
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    have hnk_nat : n ≤ k := hk
    have heq : g (plankANode (OnePointLindelof.some x) (sk k)) = g (plankARightNode (sk k)) :=
      not_not.mp fun h ↦ hx_good (Set.mem_iUnion.mpr ⟨sk k, h⟩)
    change (n : ℝ) ≤ g (plankANode (OnePointLindelof.some x) (sk k))
    rw [heq, show sk k = cantorAntichainNode (tk k) from rfl, hg_right (tk k), htk_len]
    exact_mod_cast (by omega : n ≤ 2 * k + 2)
  obtain ⟨N, hN⟩ := exists_nat_gt (g px)
  exact hN.not_ge (hge N)

/-! ### 2. $|C(\mathbb{A})| = \mathfrak{c}$, $\mathbb{R}^{\mathfrak{c}}$, and minimum $\kappa$ -/

/-- The subspace $\mathfrak{C} \times D$ (`{p : PlankA | p.1.2 ∈ Set.range stoneCechUnit}`) is dense
in `PlankA`. -/
theorem dense_cantorLindelof_prod_nodes_plankA :
    Dense {p : PlankA | p.1.2 ∈ Set.range stoneCechUnit} := by
  intro p
  by_cases hp : p.1.2 ∈ Set.range stoneCechUnit
  · exact subset_closure hp
  · rw [mem_closure_iff]
    intro O hOo hpO
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hOo
    obtain ⟨W₁, W₂, _, hW₂o, hp1W₁, hp2W₂, hprod⟩ := isOpen_prod_iff.mp hWo p.1.1 p.1.2 hpO
    obtain ⟨_, ⟨hsW₂, s, rfl⟩⟩ :=
      mem_closure_iff.mp (denseRange_stoneCechUnit p.1.2) W₂ hW₂o hp2W₂
    exact ⟨plankANode p.1.1 s, hprod (Set.mk_mem_prod hp1W₁ hsW₂), ⟨s, rfl⟩⟩

/-- The ring $C(\mathbb{A}, \mathbb{R})$ of continuous real-valued functions on the plank
`PlankA` has cardinality continuum $\mathfrak{c}$. -/
theorem mk_continuousMap_plankA_eq_continuum :
    #(C(PlankA, ℝ)) = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · let res : C(PlankA, ℝ) → (BinarySeq → C(CantorLindelof, ℝ)) := fun F s ↦
      ⟨fun y ↦ F (plankANode y s), F.continuous.comp (continuous_plankANode_left s)⟩
    have hres_inj : Function.Injective res := by
      intro F₁ F₂ h
      have heq_dense : Set.EqOn F₁ F₂ {p : PlankA | p.1.2 ∈ Set.range stoneCechUnit} := by
        rintro p ⟨s, hs⟩
        have hp : p = plankANode p.1.1 s := Subtype.ext (Prod.ext rfl hs.symm)
        simpa [res, ← hp] using DFunLike.congr_fun (congrFun h s) p.1.1
      have hcl : closure {p : PlankA | p.1.2 ∈ Set.range stoneCechUnit} ⊆
          {p : PlankA | F₁ p = F₂ p} :=
        closure_minimal heq_dense (isClosed_eq F₁.continuous F₂.continuous)
      ext p; exact hcl (dense_cantorLindelof_prod_nodes_plankA p)
    have hmk_D : #BinarySeq = Cardinal.aleph0 := by
      rw [Cardinal.eq.mpr ⟨BinarySeq.equivNat⟩, Cardinal.mk_nat]
    calc #(C(PlankA, ℝ))
        ≤ #(BinarySeq → C(CantorLindelof, ℝ)) := Cardinal.mk_le_of_injective hres_inj
      _ = Cardinal.continuum ^ Cardinal.aleph0 := by
          rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id,
            mk_continuousMap_cantorLindelof_eq_continuum, hmk_D]
      _ = Cardinal.continuum := by
          rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]
  · rw [← Cardinal.mk_real]
    exact Cardinal.mk_le_of_injective (f := ContinuousMap.const PlankA)
      fun _ _ h ↦ DFunLike.congr_fun h default

/-- In the canonical evaluation product $\mathbb{R}^{C(\mathbb{A}, \mathbb{R})}$, the image of
`plankARight` is a closed copy of $\mathbb{N}$ that is $C^*$-embedded and not $C$-embedded. -/
theorem exists_closedCopyOfNat_cStar_not_c_in_eval_plankA :
    ∃ N : Set (C(PlankA, ℝ) → ℝ),
      IsClosedCopyOfNat N ∧ IsCStarEmbedded N ∧ ¬ IsCEmbedded N := by
  let ev : PlankA → (C(PlankA, ℝ) → ℝ) := fun p f ↦ f p
  have hev : IsClosedEmbedding ev :=
    isClosedEmbedding_eval_of_isRealcompactSpace isRealcompactSpace_plankA
  have hrange : IsCEmbedded (Set.range ev) :=
    isCEmbedded_range_eval_of_isRealcompactSpace isRealcompactSpace_plankA
  refine ⟨ev '' plankARight, ?_, ?_, ?_⟩
  · obtain ⟨hc, ⟨e⟩⟩ := isClosedCopyOfNat_iff.mp isClosedCopyOfNat_plankARight
    rw [isClosedCopyOfNat_iff]
    exact ⟨hev.isClosedMap plankARight hc,
      ⟨(hev.isEmbedding.homeomorphImage plankARight).symm.trans e⟩⟩
  · exact IsCStarEmbedded.image_of_isEmbedding hev.isEmbedding hrange.isCStarEmbedded
      isCStarEmbedded_plankARight
  · intro hC
    exact not_isCEmbedded_plankARight (IsCEmbedded.of_image_of_isEmbedding hev.isEmbedding hC)

private lemma exists_closedCopyOfNat_cStar_not_c_of_equiv {α β : Type} (e : α ≃ β)
    (h : ∃ N : Set (α → ℝ), IsClosedCopyOfNat N ∧ IsCStarEmbedded N ∧ ¬ IsCEmbedded N) :
    ∃ N : Set (β → ℝ), IsClosedCopyOfNat N ∧ IsCStarEmbedded N ∧ ¬ IsCEmbedded N := by
  obtain ⟨N₀, hcopy, hcstar, hnotc⟩ := h
  let Φ : (α → ℝ) ≃ₜ (β → ℝ) := Homeomorph.piCongrLeft (Y := fun _ : β ↦ ℝ) e
  exact ⟨Φ '' N₀, Φ.isClosedCopyOfNat_image_iff.mpr hcopy,
    Φ.isCStarEmbedded_image_iff.mpr hcstar, mt Φ.isCEmbedded_image_iff.mp hnotc⟩

/-- For every index type $\iota$ of cardinality continuum $\mathfrak{c}$, the Cartesian power
$\mathbb{R}^\iota$ contains a closed copy of $\mathbb{N}$ that is $C^*$-embedded and not
$C$-embedded. -/
theorem exists_closedCopyOfNat_cStar_not_c_in_pi_real_continuum {ι : Type}
    (hι : #ι = Cardinal.continuum) :
    ∃ N : Set (ι → ℝ), IsClosedCopyOfNat N ∧ IsCStarEmbedded N ∧ ¬ IsCEmbedded N := by
  obtain ⟨e⟩ := Cardinal.eq.mp (mk_continuousMap_plankA_eq_continuum.trans hι.symm)
  exact exists_closedCopyOfNat_cStar_not_c_of_equiv e
    exists_closedCopyOfNat_cStar_not_c_in_eval_plankA

/-- The minimum cardinal $\kappa$ such that $\mathbb{R}^\kappa$ (modeled canonically on
`κ.ord.ToType → ℝ`) contains a closed copy of $\mathbb{N}$ that is $C^*$-embedded and not
$C$-embedded. -/
@[expose] noncomputable def minKappaCStarNotCNat : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} |
    ∃ N : Set (κ.ord.ToType → ℝ), IsClosedCopyOfNat N ∧ IsCStarEmbedded N ∧ ¬ IsCEmbedded N}

theorem minKappaCStarNotCNat_def :
    minKappaCStarNotCNat =
      sInf {κ : Cardinal.{0} |
        ∃ N : Set (κ.ord.ToType → ℝ),
          IsClosedCopyOfNat N ∧ IsCStarEmbedded N ∧ ¬ IsCEmbedded N} := rfl

/-- Membership in the defining set of `minKappaCStarNotCNat` is invariant under replacing
`κ.ord.ToType` by any index type `ι : Type` of cardinality `κ`. -/
theorem mem_minKappaCStarNotCNat_set_iff {κ : Cardinal.{0}} {ι : Type} (hι : #ι = κ) :
    (κ ∈ {μ : Cardinal.{0} |
        ∃ N : Set (μ.ord.ToType → ℝ),
          IsClosedCopyOfNat N ∧ IsCStarEmbedded N ∧ ¬ IsCEmbedded N}) ↔
      (∃ N : Set (ι → ℝ), IsClosedCopyOfNat N ∧ IsCStarEmbedded N ∧ ¬ IsCEmbedded N) := by
  obtain ⟨e⟩ := Cardinal.eq.mp ((Cardinal.mk_ord_toType κ).trans hι.symm)
  exact ⟨exists_closedCopyOfNat_cStar_not_c_of_equiv e,
    exists_closedCopyOfNat_cStar_not_c_of_equiv e.symm⟩

/-- Upper bound `minKappaCStarNotCNat ≤ 𝔠`: the plank $\mathbb{A}$ witnesses a closed
$C^*$-embedded non-$C$-embedded copy of $\mathbb{N}$ in $\mathbb{R}^{\mathfrak{c}}$. -/
theorem minKappaCStarNotCNat_le_continuum :
    minKappaCStarNotCNat ≤ Cardinal.continuum :=
  csInf_le (OrderBot.bddBelow _)
    ((mem_minKappaCStarNotCNat_set_iff Cardinal.mk_real).mpr
      (exists_closedCopyOfNat_cStar_not_c_in_pi_real_continuum Cardinal.mk_real))

/-- Strict lower bound `ℵ₀ < minKappaCStarNotCNat`: for $\kappa \le \aleph_0$, the countable
product $\mathbb{R}^\kappa$ is metrizable and hence normal, so every closed subset is
$C$-embedded. -/
theorem aleph0_lt_minKappaCStarNotCNat :
    Cardinal.aleph0 < minKappaCStarNotCNat := by
  let S : Set Cardinal.{0} := {κ : Cardinal.{0} |
    ∃ N : Set (κ.ord.ToType → ℝ), IsClosedCopyOfNat N ∧ IsCStarEmbedded N ∧ ¬ IsCEmbedded N}
  have hne : S.Nonempty :=
    ⟨Cardinal.continuum, (mem_minKappaCStarNotCNat_set_iff Cardinal.mk_real).mpr
      (exists_closedCopyOfNat_cStar_not_c_in_pi_real_continuum Cardinal.mk_real)⟩
  obtain ⟨N, hcopy, -, hnotc⟩ := csInf_mem hne
  change Cardinal.aleph0 < sInf S
  by_contra! hle
  have hmk_le : #((sInf S).ord.ToType) ≤ Cardinal.aleph0 := by simpa using hle
  have : Countable ((sInf S).ord.ToType) := Cardinal.mk_le_aleph0_iff.mp hmk_le
  have : MetrizableSpace ((sInf S).ord.ToType → ℝ) := inferInstance
  exact hnotc (isClosedCopyOfNat_iff.mp hcopy).1.isCEmbedded

/-- Under `Cardinal.ContinuumHypothesis` ($\mathfrak{c} = \aleph_1$), the minimum cardinal
`minKappaCStarNotCNat` equals $\aleph_1$. -/
theorem minKappaCStarNotCNat_eq_aleph_one_of_continuumHypothesis
    (hch : Cardinal.ContinuumHypothesis) :
    minKappaCStarNotCNat = Cardinal.aleph 1 := by
  refine le_antisymm ?_ (Cardinal.aleph_one_le_iff.mpr aleph0_lt_minKappaCStarNotCNat)
  exact minKappaCStarNotCNat_le_continuum.trans (Cardinal.continuumHypothesis_iff.mp hch).le

end Papers.arxiv_2211_16545
