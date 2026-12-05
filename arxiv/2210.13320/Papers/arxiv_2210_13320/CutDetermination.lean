module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Daga, "Edge-Cuts and Rooted Spanning
   Trees", arXiv:2210.13320v1, https://arxiv.org/abs/2210.13320. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13320.Preliminaries
public import Papers.arxiv_2210_13320.PairwiseReduction

/-!
# Determination of $k$-Respecting Edge-Cuts from $1$- and $2$-Respecting Cuts (`arXiv:2210.13320`)

This module formalizes the constructive pairwise evaluator (`sub_parts/charac.tex` §3, unlabeled
lemma at lines 116–118) and the cut-determination theorem (`sub_parts/intro.tex`,
`Theorem \ref{thm:main_sec_2}`) of Mohit Daga's *"Edge-Cuts and Rooted Spanning Trees"*
(`arXiv:2210.13320v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_13320.kWayGammaEval`, `Papers.arxiv_2210_13320.kWayGammaEval_def`,
  `Papers.arxiv_2210_13320.kWayGammaEval_congr`,
  `Papers.arxiv_2210_13320.kWayGammaEval_eq_treeGamma`: constructive evaluation of `k`-wise
  tree `\gamma`-values from pairwise cut sizes and ancestor–descendant relations.
- `Papers.arxiv_2210_13320.treeGamma_eq_of_equiv_of_two_le`,
  `Papers.arxiv_2210_13320.treeGamma_eq_of_equiv`: invariance of `treeGamma` under bijections
  preserving pairwise `\gamma`-values and ancestor–descendant relations.
- `Papers.arxiv_2210_13320.cutSizeEval`, `Papers.arxiv_2210_13320.cutSizeEval_def`,
  `Papers.arxiv_2210_13320.cutSizeEval_congr`: explicit inclusion–exclusion evaluator for
  `|\delta(A)|` from 1-respecting cuts, pairwise intersections, and ancestor relations.
- `Papers.arxiv_2210_13320.card_edgeBoundaryFinset_eq_cutSizeEval`,
  `Papers.arxiv_2210_13320.card_edgeBoundaryFinset_eq_cutSizeEval_of_eq_on`,
  `Papers.arxiv_2210_13320.card_edgeBoundaryFinset_eq_of_equiv`,
  `Papers.arxiv_2210_13320.card_edgeBoundaryFinset_eq_of_eq_on`:
  determination and invariance of `k`-respecting cut sizes from 1-respecting cuts, pairwise
  intersections, and root-to-vertex paths (`Theorem \ref{thm:main_sec_2}`).
- `Papers.arxiv_2210_13320.twoRespecting_symmDiff_descFinset`,
  `Papers.arxiv_2210_13320.card_edgeBoundaryFinset_eq_cutSizeEval_twoRespecting_of_eq_on`,
  `Papers.arxiv_2210_13320.card_edgeBoundaryFinset_eq_of_twoRespecting_equiv`:
  2-respecting property of `x^{\downarrow T} \triangle y^{\downarrow T}` and determination of
  `k`-respecting cut sizes directly from 1- and 2-respecting cuts.

## Formalization notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2210_13320

section EvaluationAndDetermination

private lemma choose_congr {α : Type*} {P₁ P₂ : α → Prop} (hp : P₁ = P₂) (h : Exists P₂) :
    Classical.choose ((congrArg Exists hp).mpr h) = Classical.choose h := by
  subst hp
  rfl

/-- Constructive evaluation of `\gamma(x_1^{\downarrow T}, \ldots, x_k^{\downarrow T})` from
pairwise ancestor relations `anc` and off-diagonal pairwise cut sizes `pairCut` on `S`, defined
by well-founded recursion on `S.card`. -/
@[expose] noncomputable def kWayGammaEval {V : Type*} [DecidableEq V]
    (anc : V → V → Prop) (pairCut : V → V → ℕ) (S : Finset V) : ℕ := by
  classical
  exact if h1 : S.card ≤ 1 then 0
  else if h2 : S.card = 2 then
    let hxy := Finset.card_eq_two.mp h2
    let x := Classical.choose hxy
    let y := Classical.choose (Classical.choose_spec hxy)
    pairCut x y
  else if ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬anc x y ∧ ¬anc y x then 0
  else if hchain : ∃ x'' ∈ S, ∀ y'' ∈ S, anc y'' x'' then
    let p := Classical.choose hchain
    if hmin : ∃ q ∈ S, q ≠ p ∧ ∀ y ∈ S, anc q y then
      pairCut p (Classical.choose hmin)
    else 0
  else if ∃ x' ∈ S, ∀ y' ∈ S, anc x' y' then 0
  else if helim : ∃ a ∈ S,
      (∀ a' ∈ S, anc a' a → a' = a) ∧ (∃ v ∈ S, anc a v ∧ v ≠ a) then
    kWayGammaEval anc pairCut (S.erase (Classical.choose helim))
  else 0
termination_by S.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (Classical.choose_spec helim).1

/-- Definitional unfolding equation for `kWayGammaEval`. -/
theorem kWayGammaEval_def {V : Type*} [DecidableEq V]
    (anc : V → V → Prop) (pairCut : V → V → ℕ) (S : Finset V) :
    kWayGammaEval anc pairCut S = by
      classical
      exact if h1 : S.card ≤ 1 then 0
      else if h2 : S.card = 2 then
        let hxy := Finset.card_eq_two.mp h2
        let x := Classical.choose hxy
        let y := Classical.choose (Classical.choose_spec hxy)
        pairCut x y
      else if ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬anc x y ∧ ¬anc y x then 0
      else if hchain : ∃ x'' ∈ S, ∀ y'' ∈ S, anc y'' x'' then
        let p := Classical.choose hchain
        if hmin : ∃ q ∈ S, q ≠ p ∧ ∀ y ∈ S, anc q y then
          pairCut p (Classical.choose hmin)
        else 0
      else if ∃ x' ∈ S, ∀ y' ∈ S, anc x' y' then 0
      else if helim : ∃ a ∈ S,
          (∀ a' ∈ S, anc a' a → a' = a) ∧ (∃ v ∈ S, anc a v ∧ v ≠ a) then
        kWayGammaEval anc pairCut (S.erase (Classical.choose helim))
      else 0 := by
  rw [kWayGammaEval]

/-- Congruence for `kWayGammaEval`: if `anc₁, anc₂` agree on `S × S` and `pairCut₁, pairCut₂`
agree on distinct pairs in `S`, then
`kWayGammaEval anc₁ pairCut₁ S = kWayGammaEval anc₂ pairCut₂ S`. -/
theorem kWayGammaEval_congr {V : Type*} [DecidableEq V]
    {anc₁ anc₂ : V → V → Prop} {pairCut₁ pairCut₂ : V → V → ℕ} (S : Finset V)
    (hanc : ∀ x ∈ S, ∀ y ∈ S, anc₁ x y ↔ anc₂ x y)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → pairCut₁ x y = pairCut₂ x y) :
    kWayGammaEval anc₁ pairCut₁ S = kWayGammaEval anc₂ pairCut₂ S := by
  classical
  suffices h : ∀ (n : ℕ) (S : Finset V), S.card = n →
      (∀ x ∈ S, ∀ y ∈ S, anc₁ x y ↔ anc₂ x y) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → pairCut₁ x y = pairCut₂ x y) →
      kWayGammaEval anc₁ pairCut₁ S = kWayGammaEval anc₂ pairCut₂ S from
    h S.card S rfl hanc hpair
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hcard hancS hpairS
    have hc1_iff : (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬anc₁ x y ∧ ¬anc₁ y x) ↔
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬anc₂ x y ∧ ¬anc₂ y x) :=
      forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦
        imp_congr Iff.rfl (and_congr (not_congr (hancS x hx y hy)) (not_congr (hancS y hy x hx)))
    have hchain_pred : (fun x'' ↦ x'' ∈ S ∧ ∀ y'' ∈ S, anc₁ y'' x'') =
        (fun x'' ↦ x'' ∈ S ∧ ∀ y'' ∈ S, anc₂ y'' x'') := by
      funext x''
      by_cases hx'' : x'' ∈ S
      · simp only [hx'', true_and]
        exact propext (forall₂_congr fun y'' hy'' ↦ hancS y'' hy'' x'' hx'')
      · simp [hx'']
    have hc3_iff : (∃ x' ∈ S, ∀ y' ∈ S, anc₁ x' y') ↔
        (∃ x' ∈ S, ∀ y' ∈ S, anc₂ x' y') := by
      refine exists_congr fun x' ↦ ?_
      by_cases hx' : x' ∈ S
      · simp only [hx', true_and]
        exact forall₂_congr fun y' hy' ↦ hancS x' hx' y' hy'
      · simp [hx']
    have helim_pred :
        (fun a ↦ a ∈ S ∧ (∀ a' ∈ S, anc₁ a' a → a' = a) ∧ (∃ v ∈ S, anc₁ a v ∧ v ≠ a)) =
        (fun a ↦ a ∈ S ∧ (∀ a' ∈ S, anc₂ a' a → a' = a) ∧ (∃ v ∈ S, anc₂ a v ∧ v ≠ a)) := by
      funext a
      by_cases ha : a ∈ S
      · simp only [ha, true_and]
        refine propext (and_congr
          (forall₂_congr fun a' ha' ↦ imp_congr (hancS a' ha' a ha) Iff.rfl)
          (exists_congr fun v ↦ ?_))
        by_cases hv : v ∈ S
        · simp only [hv, true_and]
          exact and_congr (hancS a ha v hv) Iff.rfl
        · simp [hv]
      · simp [ha]
    rw [kWayGammaEval_def anc₁ pairCut₁ S, kWayGammaEval_def anc₂ pairCut₂ S]
    refine dite_congr rfl (fun _ ↦ rfl) fun _ ↦ ?_
    refine dite_congr rfl (fun h2 ↦ ?_) fun _ ↦ ?_
    · have hxy := Finset.card_eq_two.mp h2
      have hspec := Classical.choose_spec (Classical.choose_spec hxy)
      have hxS : Classical.choose hxy ∈ S :=
        (Finset.ext_iff.mp hspec.2 _).mpr (Finset.mem_insert_self _ _)
      have hyS : Classical.choose (Classical.choose_spec hxy) ∈ S :=
        (Finset.ext_iff.mp hspec.2 _).mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact hpairS _ hxS _ hyS hspec.1
    · refine ite_congr (propext hc1_iff) (fun _ ↦ rfl) fun _ ↦ ?_
      refine dite_congr (congrArg Exists hchain_pred) (fun hchain₂ ↦ ?_) (fun _ ↦ ?_)
      · have hp_eq := choose_congr hchain_pred hchain₂
        have hmin_pred :
            (fun q ↦ q ∈ S ∧ q ≠ Classical.choose ((congrArg Exists hchain_pred).mpr hchain₂) ∧
              ∀ y ∈ S, anc₁ q y) =
            (fun q ↦ q ∈ S ∧ q ≠ Classical.choose hchain₂ ∧ ∀ y ∈ S, anc₂ q y) := by
          funext q
          rw [hp_eq]
          by_cases hq : q ∈ S
          · simp only [hq, true_and]
            exact propext (and_congr Iff.rfl (forall₂_congr fun y hy ↦ hancS q hq y hy))
          · simp [hq]
        refine dite_congr (congrArg Exists hmin_pred) (fun hmin₂ ↦ ?_) (fun _ ↦ rfl)
        rw [choose_congr hmin_pred hmin₂, hp_eq]
        have hspec := Classical.choose_spec hmin₂
        exact hpairS _ (Classical.choose_spec hchain₂).1 _ hspec.1 hspec.2.1.symm
      · refine ite_congr (propext hc3_iff) (fun _ ↦ rfl) fun _ ↦ ?_
        refine dite_congr (congrArg Exists helim_pred) (fun helim₂ ↦ ?_) (fun _ ↦ rfl)
        rw [choose_congr helim_pred helim₂]
        have ha_mem : Classical.choose helim₂ ∈ S := (Classical.choose_spec helim₂).1
        exact ih _ (hcard ▸ Finset.card_erase_lt_of_mem ha_mem) (S.erase _) rfl
          (fun x hx y hy ↦ hancS x (Finset.erase_subset _ S hx) y (Finset.erase_subset _ S hy))
          (fun x hx y hy hne ↦
            hpairS x (Finset.erase_subset _ S hx) y (Finset.erase_subset _ S hy) hne)

/-- Correctness of `kWayGammaEval`: for any `S ⊆ V` with `|S| ≥ 2` and any `pairCut` agreeing
with `pairGamma G hT r` on distinct elements of `S`, `kWayGammaEval` equals `treeGamma G hT r S`. -/
theorem kWayGammaEval_eq_treeGamma {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) (pairCut : V → V → ℕ) {S : Finset V} (hcard : 2 ≤ S.card)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → pairCut x y = pairGamma G hT r x y) :
    kWayGammaEval (fun x y ↦ x ∈ (hT.uniquePath r y).support) pairCut S =
      treeGamma G hT r S := by
  classical
  rw [kWayGammaEval_congr S (fun x _ y _ ↦ (hT.isAncestor_def r x y).symm) hpair]
  suffices h : ∀ (n : ℕ) (S : Finset V), S.card = n → 2 ≤ S.card →
      kWayGammaEval (hT.IsAncestor r) (pairGamma G hT r) S = treeGamma G hT r S from
    h S.card S rfl hcard
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hcardn h2
    rw [kWayGammaEval_def]
    split_ifs with h1 h2_eq hc1 hchain hc3 helim
    · omega
    · have hxy := Finset.card_eq_two.mp h2_eq
      have hSeq := (Classical.choose_spec (Classical.choose_spec hxy)).2
      conv_rhs => rw [hSeq, treeGamma_pair]
    · have hindep : (S : Set V).Pairwise (TreeIndep hT r) :=
        (pairwise_treeIndep_iff_no_ancestor hT r S).mpr fun x hx y hy hne hanc ↦
          (hc1 x hx y hy hne).1 hanc
      exact (treeGamma_eq_zero_of_pairwise_treeIndep G hT r (by omega) hindep).symm
    · dsimp only
      have hchain_anc : ∃ x'' ∈ S, ∀ y'' ∈ S, y'' ∈ hT.ancestorFinset r x'' := by
        obtain ⟨x'', hx'', hy''⟩ := hchain
        exact ⟨x'', hx'', fun z hz ↦ (hT.mem_ancestorFinset_iff).mpr (hy'' z hz)⟩
      split_ifs with hmin
      · have hp_spec := Classical.choose_spec hchain
        have hq_spec := Classical.choose_spec hmin
        exact (treeGamma_eq_pairGamma_of_exists_common_descendant G hT r hp_spec.1
          (fun y hy ↦ hT.vertexLength_le_of_isAncestor (hp_spec.2 y hy)) hq_spec.1
          (fun y hy ↦ hT.vertexLength_le_of_isAncestor (hq_spec.2.2 y hy)) hchain_anc).symm
      · exfalso
        obtain ⟨x', hx', hy'⟩ := case2_subsumes_exists_common_ancestor hT r hchain_anc
        have hne : x' ≠ Classical.choose hchain := by
          intro heq
          obtain ⟨y, hy⟩ := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem hx']; omega : 0 < (S.erase x').card)
          rw [Finset.mem_erase] at hy
          have h1' : hT.IsAncestor r y x' := heq ▸ (Classical.choose_spec hchain).2 y hy.2
          exact hy.1 (hT.isAncestor_antisymm h1' ((mem_descFinset_iff hT).mp (hy' y hy.2)))
        exact hmin ⟨x', hx', hne, fun y hy ↦ (mem_descFinset_iff hT).mp (hy' y hy)⟩
    · have htop : ∃ x' ∈ S, ∀ y' ∈ S, y' ∈ descFinset hT r x' := by
        obtain ⟨x', hx', hy'⟩ := hc3
        exact ⟨x', hx', fun y hy ↦ (mem_descFinset_iff hT).mpr (hy' y hy)⟩
      have hnotchain : ∀ x'' ∈ S, ∃ y'' ∈ S, y'' ∉ hT.ancestorFinset r x'' := by
        push Not at hchain
        intro x'' hx''
        obtain ⟨y'', hy'', hnot⟩ := hchain x'' hx''
        exact ⟨y'', hy'', fun hm ↦ hnot ((hT.mem_ancestorFinset_iff).mp hm)⟩
      exact (treeGamma_eq_zero_of_exists_top_not_chain G hT r htop hnotchain).symm
    · have ha_spec := Classical.choose_spec helim
      have hnottop : ∃ u ∈ S, u ∉ descFinset hT r (Classical.choose helim) := by
        push Not at hc3
        obtain ⟨u, hu, hau⟩ := hc3 (Classical.choose helim) ha_spec.1
        exact ⟨u, hu, fun h ↦ hau ((mem_descFinset_iff hT).mp h)⟩
      rw [treeGamma_eq_erase_of_minimal_ancestor G hT r ha_spec.1 ha_spec.2.1 ha_spec.2.2 hnottop]
      exact ih _ (hcardn ▸ Finset.card_erase_lt_of_mem ha_spec.1) (S.erase _) rfl
        (by rw [Finset.card_erase_of_mem ha_spec.1]; omega)
    · exfalso
      have hnotindep : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬TreeIndep hT r x y := by
        by_contra hno
        push Not at hno
        have hno_anc := (pairwise_treeIndep_iff_no_ancestor hT r S).mp fun x hx y hy hne ↦
          hno x hx y hy hne
        exact hc1 fun x hx y hy hne ↦ ⟨hno_anc x hx y hy hne, hno_anc y hy x hx hne.symm⟩
      exact helim (exists_minimal_ancestor_of_not_pairwise_indep hT r hnotindep)

private def eraseEquiv {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {S₁ : Finset V₁} {S₂ : Finset V₂} (e : S₁ ≃ S₂) {a₁ : V₁} (ha₁ : a₁ ∈ S₁) :
    (S₁.erase a₁ : Finset V₁) ≃ (S₂.erase (e ⟨a₁, ha₁⟩).1 : Finset V₂) where
  toFun x :=
    ⟨(e ⟨x.1, Finset.mem_of_mem_erase x.2⟩).1, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val (e.injective (Subtype.ext h))),
        (e ⟨x.1, Finset.mem_of_mem_erase x.2⟩).2⟩⟩
  invFun y :=
    ⟨(e.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩).1, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp y.2).1 <| by
        simpa using congrArg (fun z : S₁ ↦ (e z).1)
          (Subtype.ext h : e.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩ = ⟨a₁, ha₁⟩),
        (e.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩).2⟩⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)

/-- Across arbitrary graphs `G₁, G₂` and rooted trees `(T₁, r₁), (T₂, r₂)`, any bijection
`e : S₁ ≃ S₂` on sets of cardinality at least `2` preserving off-diagonal `pairGamma` and
ancestor–descendant relations preserves `treeGamma`. -/
theorem treeGamma_eq_of_equiv_of_two_le {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] {T₁ : SimpleGraph V₁} (hT₁ : T₁.IsTree) (r₁ : V₁)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] {T₂ : SimpleGraph V₂} (hT₂ : T₂.IsTree) (r₂ : V₂)
    {S₁ : Finset V₁} {S₂ : Finset V₂} (e : S₁ ≃ S₂) (hcard : 2 ≤ S₁.card)
    (hpair : ∀ x y : S₁, x.1 ≠ y.1 →
      pairGamma G₁ hT₁ r₁ x.1 y.1 = pairGamma G₂ hT₂ r₂ (e x).1 (e y).1)
    (hanc : ∀ x y : S₁,
      (x.1 ∈ (hT₁.uniquePath r₁ y.1).support ↔ (e x).1 ∈ (hT₂.uniquePath r₂ (e y).1).support)) :
    treeGamma G₁ hT₁ r₁ S₁ = treeGamma G₂ hT₂ r₂ S₂ := by
  classical
  suffices h : ∀ (n : ℕ), 2 ≤ n →
      ∀ (S₁ : Finset V₁) (S₂ : Finset V₂) (e : S₁ ≃ S₂), S₁.card = n →
        (∀ x y : S₁, x.1 ≠ y.1 →
          pairGamma G₁ hT₁ r₁ x.1 y.1 = pairGamma G₂ hT₂ r₂ (e x).1 (e y).1) →
        (∀ x y : S₁, hT₁.IsAncestor r₁ x.1 y.1 ↔ hT₂.IsAncestor r₂ (e x).1 (e y).1) →
        treeGamma G₁ hT₁ r₁ S₁ = treeGamma G₂ hT₂ r₂ S₂ from
    h S₁.card hcard S₁ S₂ e rfl hpair fun x y ↦ by
      rw [IsTree.isAncestor_def, IsTree.isAncestor_def]; exact hanc x y
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn S₁ S₂ e hS₁card hpairS hancS
    have hcard_eq : S₁.card = S₂.card := by
      rw [← Fintype.card_coe S₁, ← Fintype.card_coe S₂]; exact Fintype.card_congr e
    have hanc_symm : ∀ u v : S₂,
        hT₂.IsAncestor r₂ u.1 v.1 ↔ hT₁.IsAncestor r₁ (e.symm u).1 (e.symm v).1 := fun u v ↦ by
      have h := hancS (e.symm u) (e.symm v)
      rw [e.apply_symm_apply u, e.apply_symm_apply v] at h
      exact h.symm
    rcases eq_or_lt_of_le hn with rfl | hgt
    · obtain ⟨x, y, hxy, hS₁_eq⟩ := Finset.card_eq_two.mp hS₁card
      have hx : x ∈ S₁ := hS₁_eq ▸ Finset.mem_insert_self x {y}
      have hy : y ∈ S₁ := hS₁_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      have hS₂_eq : S₂ = {(e ⟨x, hx⟩).1, (e ⟨y, hy⟩).1} := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hz ↦ ?_, by rintro (rfl | rfl); exacts [(e ⟨x, hx⟩).2, (e ⟨y, hy⟩).2]⟩
        have hmem : (e.symm ⟨z, hz⟩).1 ∈ ({x, y} : Finset V₁) := by
          rw [← hS₁_eq]; exact (e.symm ⟨z, hz⟩).2
        rcases Finset.mem_insert.mp hmem with hzx | hzy
        · exact Or.inl <| by
            simpa using congrArg (fun w : S₁ ↦ (e w).1) (Subtype.ext hzx : e.symm ⟨z, hz⟩ = ⟨x, hx⟩)
        · exact Or.inr <| by
            simpa using congrArg (fun w : S₁ ↦ (e w).1)
              (Subtype.ext (Finset.mem_singleton.mp hzy) : e.symm ⟨z, hz⟩ = ⟨y, hy⟩)
      rw [hS₁_eq, hS₂_eq, treeGamma_pair, treeGamma_pair]
      exact hpairS ⟨x, hx⟩ ⟨y, hy⟩ hxy
    · by_cases hc1 : (S₁ : Set V₁).Pairwise (TreeIndep hT₁ r₁)
      · have hno₁ := (pairwise_treeIndep_iff_no_ancestor hT₁ r₁ S₁).mp hc1
        have hc2 : (S₂ : Set V₂).Pairwise (TreeIndep hT₂ r₂) :=
          (pairwise_treeIndep_iff_no_ancestor hT₂ r₂ S₂).mpr fun u hu v hv huv hanc2 ↦
            hno₁ _ (e.symm ⟨u, hu⟩).2 _ (e.symm ⟨v, hv⟩).2
              (fun heq ↦ huv (congrArg Subtype.val (e.symm.injective (Subtype.ext heq))))
              ((hanc_symm ⟨u, hu⟩ ⟨v, hv⟩).mp hanc2)
        rw [treeGamma_eq_zero_of_pairwise_treeIndep G₁ hT₁ r₁ (by omega) hc1,
          treeGamma_eq_zero_of_pairwise_treeIndep G₂ hT₂ r₂ (by omega) hc2]
      · have hnotindep₁ : ∃ x ∈ S₁, ∃ y ∈ S₁, x ≠ y ∧ ¬TreeIndep hT₁ r₁ x y := by
          simp only [Set.Pairwise, Finset.mem_coe] at hc1; push Not at hc1; exact hc1
        by_cases hchain₁ : ∃ x'' ∈ S₁, ∀ y'' ∈ S₁, y'' ∈ hT₁.ancestorFinset r₁ x''
        · obtain ⟨p₁, hp₁, hp₁_anc⟩ := hchain₁
          obtain ⟨q₁, hq₁, hq₁_desc⟩ :=
            case2_subsumes_exists_common_ancestor hT₁ r₁ ⟨p₁, hp₁, hp₁_anc⟩
          have hpq : p₁ ≠ q₁ := by
            rintro rfl
            obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
              rw [Finset.card_erase_of_mem hp₁]; omega : 0 < (S₁.erase p₁).card)
            rw [Finset.mem_erase] at hz
            exact hz.1 (hT₁.isAncestor_antisymm
              ((hT₁.mem_ancestorFinset_iff).mp (hp₁_anc z hz.2))
              ((mem_descFinset_iff hT₁).mp (hq₁_desc z hz.2)))
          let p₂ : V₂ := (e ⟨p₁, hp₁⟩).1
          let q₂ : V₂ := (e ⟨q₁, hq₁⟩).1
          have hp₂_anc : ∀ v ∈ S₂, v ∈ hT₂.ancestorFinset r₂ p₂ := fun v hv ↦ by
            rw [hT₂.mem_ancestorFinset_iff, hanc_symm ⟨v, hv⟩ (e ⟨p₁, hp₁⟩)]
            simpa using (hT₁.mem_ancestorFinset_iff).mp (hp₁_anc _ (e.symm ⟨v, hv⟩).2)
          have hq₂_desc : ∀ v ∈ S₂, hT₂.IsAncestor r₂ q₂ v := fun v hv ↦ by
            rw [hanc_symm (e ⟨q₁, hq₁⟩) ⟨v, hv⟩]
            simpa using (mem_descFinset_iff hT₁).mp (hq₁_desc _ (e.symm ⟨v, hv⟩).2)
          rw [treeGamma_eq_pairGamma_of_exists_common_descendant G₁ hT₁ r₁ hp₁
              (fun y hy ↦ hT₁.vertexLength_le_of_isAncestor
                ((hT₁.mem_ancestorFinset_iff).mp (hp₁_anc y hy)))
              hq₁ (fun y hy ↦ hT₁.vertexLength_le_of_isAncestor
                ((mem_descFinset_iff hT₁).mp (hq₁_desc y hy))) ⟨p₁, hp₁, hp₁_anc⟩,
            treeGamma_eq_pairGamma_of_exists_common_descendant G₂ hT₂ r₂ (e ⟨p₁, hp₁⟩).2
              (fun v hv ↦ hT₂.vertexLength_le_of_isAncestor
                ((hT₂.mem_ancestorFinset_iff).mp (hp₂_anc v hv)))
              (e ⟨q₁, hq₁⟩).2 (fun v hv ↦ hT₂.vertexLength_le_of_isAncestor (hq₂_desc v hv))
              ⟨p₂, (e ⟨p₁, hp₁⟩).2, hp₂_anc⟩]
          exact hpairS ⟨p₁, hp₁⟩ ⟨q₁, hq₁⟩ hpq
        · by_cases htop₁ : ∃ x' ∈ S₁, ∀ y' ∈ S₁, y' ∈ descFinset hT₁ r₁ x'
          · obtain ⟨x', hx', hx'_top⟩ := htop₁
            have htop₂ : ∃ u' ∈ S₂, ∀ v' ∈ S₂, v' ∈ descFinset hT₂ r₂ u' := by
              refine ⟨(e ⟨x', hx'⟩).1, (e ⟨x', hx'⟩).2,
                fun v' hv' ↦ (mem_descFinset_iff hT₂).mpr ?_⟩
              rw [hanc_symm (e ⟨x', hx'⟩) ⟨v', hv'⟩]
              simpa using (mem_descFinset_iff hT₁).mp (hx'_top _ (e.symm ⟨v', hv'⟩).2)
            have hnotchain₁ : ∀ x'' ∈ S₁, ∃ y'' ∈ S₁, y'' ∉ hT₁.ancestorFinset r₁ x'' := by
              push Not at hchain₁; exact hchain₁
            have hnotchain₂ : ∀ u'' ∈ S₂, ∃ v'' ∈ S₂, v'' ∉ hT₂.ancestorFinset r₂ u'' := by
              intro u'' hu''
              obtain ⟨y'', hy'', hny⟩ := hnotchain₁ _ (e.symm ⟨u'', hu''⟩).2
              refine ⟨(e ⟨y'', hy''⟩).1, (e ⟨y'', hy''⟩).2, fun hmem ↦ hny ?_⟩
              rw [hT₁.mem_ancestorFinset_iff]
              have h2 := (hanc_symm (e ⟨y'', hy''⟩) ⟨u'', hu''⟩).mp
                ((hT₂.mem_ancestorFinset_iff).mp hmem)
              simpa using h2
            rw [treeGamma_eq_zero_of_exists_top_not_chain G₁ hT₁ r₁ ⟨x', hx', hx'_top⟩ hnotchain₁,
              treeGamma_eq_zero_of_exists_top_not_chain G₂ hT₂ r₂ htop₂ hnotchain₂]
          · have hnottop₁ : ∀ x' ∈ S₁, ∃ y' ∈ S₁, y' ∉ descFinset hT₁ r₁ x' := by
              push Not at htop₁; exact htop₁
            obtain ⟨a₁, ha₁, hmin₁, ⟨v₁, hv₁, ha₁v₁, hv₁a₁⟩⟩ :=
              exists_minimal_ancestor_of_not_pairwise_indep hT₁ r₁ hnotindep₁
            let a₂ : V₂ := (e ⟨a₁, ha₁⟩).1
            have hmin₂ : ∀ b ∈ S₂, hT₂.IsAncestor r₂ b a₂ → b = a₂ := fun b hb hba ↦ by
              have h1 : hT₁.IsAncestor r₁ (e.symm ⟨b, hb⟩).1 a₁ := by
                simpa using (hanc_symm ⟨b, hb⟩ (e ⟨a₁, ha₁⟩)).mp hba
              have hsub : e.symm ⟨b, hb⟩ = ⟨a₁, ha₁⟩ := Subtype.ext (hmin₁ _ (e.symm ⟨b, hb⟩).2 h1)
              simpa [a₂] using congrArg (fun w : S₁ ↦ (e w).1) hsub
            have hdesc₂ : ∃ v₂ ∈ S₂, hT₂.IsAncestor r₂ a₂ v₂ ∧ v₂ ≠ a₂ :=
              ⟨(e ⟨v₁, hv₁⟩).1, (e ⟨v₁, hv₁⟩).2, (hancS ⟨a₁, ha₁⟩ ⟨v₁, hv₁⟩).mp ha₁v₁,
                fun heq ↦ hv₁a₁ (congrArg Subtype.val (e.injective (Subtype.ext heq)))⟩
            have hnotall₂ : ∃ u₂ ∈ S₂, u₂ ∉ descFinset hT₂ r₂ a₂ := by
              obtain ⟨u₁, hu₁, hu₁_not⟩ := hnottop₁ a₁ ha₁
              exact ⟨(e ⟨u₁, hu₁⟩).1, (e ⟨u₁, hu₁⟩).2, fun hmem ↦ hu₁_not <|
                (mem_descFinset_iff hT₁).mpr
                  ((hancS ⟨a₁, ha₁⟩ ⟨u₁, hu₁⟩).mpr ((mem_descFinset_iff hT₂).mp hmem))⟩
            rw [treeGamma_eq_erase_of_minimal_ancestor G₁ hT₁ r₁ ha₁ hmin₁
                ⟨v₁, hv₁, ha₁v₁, hv₁a₁⟩ (hnottop₁ a₁ ha₁),
              treeGamma_eq_erase_of_minimal_ancestor G₂ hT₂ r₂ (e ⟨a₁, ha₁⟩).2 hmin₂ hdesc₂
                hnotall₂]
            exact ih (n - 1) (by omega) (by omega) (S₁.erase a₁) (S₂.erase a₂) (eraseEquiv e ha₁)
              (by rw [Finset.card_erase_of_mem ha₁, hS₁card])
              (fun x y hne ↦ hpairS ⟨x.1, Finset.mem_of_mem_erase x.2⟩
                ⟨y.1, Finset.mem_of_mem_erase y.2⟩ hne)
              (fun x y ↦ hancS ⟨x.1, Finset.mem_of_mem_erase x.2⟩
                ⟨y.1, Finset.mem_of_mem_erase y.2⟩)

/-- Across arbitrary graphs `G₁, G₂` and rooted trees `(T₁, r₁), (T₂, r₂)`, any bijection
`e : S₁ ≃ S₂` preserving all `pairGamma` values (including diagonal `x = y`) and
ancestor–descendant relations preserves `treeGamma`. -/
theorem treeGamma_eq_of_equiv {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] {T₁ : SimpleGraph V₁} (hT₁ : T₁.IsTree) (r₁ : V₁)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] {T₂ : SimpleGraph V₂} (hT₂ : T₂.IsTree) (r₂ : V₂)
    {S₁ : Finset V₁} {S₂ : Finset V₂} (e : S₁ ≃ S₂)
    (hpair : ∀ x y : S₁,
      pairGamma G₁ hT₁ r₁ x.1 y.1 = pairGamma G₂ hT₂ r₂ (e x).1 (e y).1)
    (hanc : ∀ x y : S₁,
      (x.1 ∈ (hT₁.uniquePath r₁ y.1).support ↔ (e x).1 ∈ (hT₂.uniquePath r₂ (e y).1).support)) :
    treeGamma G₁ hT₁ r₁ S₁ = treeGamma G₂ hT₂ r₂ S₂ := by
  have hcard : S₁.card = S₂.card := by
    rw [← Fintype.card_coe S₁, ← Fintype.card_coe S₂]; exact Fintype.card_congr e
  rcases le_or_gt S₁.card 1 with hle1 | hge2
  · rcases (by omega : S₁.card = 0 ∨ S₁.card = 1) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.card_eq_zero.mp (hcard.symm.trans h0),
        treeGamma_empty, treeGamma_empty]
    · obtain ⟨x, hS₁_eq⟩ := Finset.card_eq_one.mp h1
      have hx : x ∈ S₁ := hS₁_eq ▸ Finset.mem_singleton_self x
      have hS₂_eq : S₂ = {(e ⟨x, hx⟩).1} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨(e ⟨x, hx⟩).2, fun z hz ↦ by
          have hsub : e.symm ⟨z, hz⟩ = ⟨x, hx⟩ :=
            Subtype.ext (Finset.mem_singleton.mp (hS₁_eq ▸ (e.symm ⟨z, hz⟩).2))
          simpa using congrArg (fun w : S₁ ↦ (e w).1) hsub⟩
      rw [hS₁_eq, hS₂_eq, treeGamma_singleton, treeGamma_singleton,
        ← pairGamma_self, ← pairGamma_self]
      exact hpair ⟨x, hx⟩ ⟨x, hx⟩
  · exact treeGamma_eq_of_equiv_of_two_le G₁ hT₁ r₁ G₂ hT₂ r₂ e hge2
      (fun x y _ ↦ hpair x y) hanc

/-- Constructive inclusion–exclusion evaluator for the size of a `k`-respecting cut from
1-respecting subtree cut sizes `singleCut`, off-diagonal pairwise cut intersections `pairCut`,
and pairwise ancestor relations `anc`. -/
@[expose] noncomputable def cutSizeEval {V : Type*} [DecidableEq V]
    (S : Finset V) (singleCut : V → ℕ) (pairCut : V → V → ℕ) (anc : V → V → Prop) : ℤ :=
  ∑ l ∈ Finset.Icc 1 S.card,
    (-1 : ℤ) ^ (l - 1) * (2 : ℤ) ^ (l - 1) *
      ∑ S' ∈ S.powersetCard l,
        if l = 1 then ∑ x ∈ S', (singleCut x : ℤ) else (kWayGammaEval anc pairCut S' : ℤ)

/-- Definitional unfolding equation for `cutSizeEval`. -/
theorem cutSizeEval_def {V : Type*} [DecidableEq V]
    (S : Finset V) (singleCut : V → ℕ) (pairCut : V → V → ℕ) (anc : V → V → Prop) :
    cutSizeEval S singleCut pairCut anc =
      ∑ l ∈ Finset.Icc 1 S.card,
        (-1 : ℤ) ^ (l - 1) * (2 : ℤ) ^ (l - 1) *
          ∑ S' ∈ S.powersetCard l,
            if l = 1 then ∑ x ∈ S', (singleCut x : ℤ) else (kWayGammaEval anc pairCut S' : ℤ) :=
  rfl

/-- Congruence for `cutSizeEval`: if `singleCut₁, singleCut₂` agree on `S`, `pairCut₁, pairCut₂`
agree on distinct pairs in `S`, and `anc₁, anc₂` agree on `S × S`, then `cutSizeEval` produces
the same integer value. -/
theorem cutSizeEval_congr {V : Type*} [DecidableEq V] (S : Finset V)
    {singleCut₁ singleCut₂ : V → ℕ} {pairCut₁ pairCut₂ : V → V → ℕ}
    {anc₁ anc₂ : V → V → Prop}
    (hsingle : ∀ x ∈ S, singleCut₁ x = singleCut₂ x)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → pairCut₁ x y = pairCut₂ x y)
    (hanc : ∀ x ∈ S, ∀ y ∈ S, anc₁ x y ↔ anc₂ x y) :
    cutSizeEval S singleCut₁ pairCut₁ anc₁ = cutSizeEval S singleCut₂ pairCut₂ anc₂ := by
  rw [cutSizeEval_def, cutSizeEval_def]
  refine Finset.sum_congr rfl fun l _ ↦ congrArg _ (Finset.sum_congr rfl fun S' hS' ↦ ?_)
  have hsub : S' ⊆ S := (Finset.mem_powersetCard.mp hS').1
  split_ifs with hl
  · exact Finset.sum_congr rfl fun x hx ↦ congrArg Nat.cast (hsingle x (hsub hx))
  · exact congrArg Nat.cast (kWayGammaEval_congr S'
      (fun x hx y hy ↦ hanc x (hsub hx) y (hsub hy))
      (fun x hx y hy hne ↦ hpair x (hsub hx) y (hsub hy) hne))

private lemma card_biUnion_filter_eq_treeGamma {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {S' : Finset V} (hS' : S'.Nonempty) :
    ((S'.biUnion fun v ↦ G.edgeBoundaryFinset (descFinset hT r v)).filter
      fun e ↦ ∀ v ∈ S', e ∈ G.edgeBoundaryFinset (descFinset hT r v)).card =
      treeGamma G hT r S' := by
  rw [treeGamma_of_nonempty G hT r hS']
  congr 1; ext e
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_inf' hS']
  obtain ⟨v₀, hv₀⟩ := hS'
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨v₀, hv₀, h v₀ hv₀⟩, h⟩⟩

/-- Every `k`-respecting cut size `|\delta(A)|` equals `cutSizeEval` evaluated on the 1-respecting
subtree cut sizes `singleGamma`, pairwise intersections `pairGamma`, and tree ancestor relation. -/
theorem card_edgeBoundaryFinset_eq_cutSizeEval {V : Type*} [Fintype V] [DecidableEq V]
    {G T : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTG : T ≤ G) (hT : T.IsTree) (r : V) (A S : Finset V)
    (hcut : T.edgeFinset ∩ G.edgeBoundaryFinset A = S.image (treeEdge hT r)) :
    ((G.edgeBoundaryFinset A).card : ℤ) =
      cutSizeEval S (singleGamma G hT r) (pairGamma G hT r)
        (fun x y ↦ x ∈ (hT.uniquePath r y).support) := by
  rw [card_edgeBoundaryFinset_eq_of_inter_tree_edgeFinset hTG hT r A S hcut, cutSizeEval_def]
  refine Finset.sum_congr rfl fun l hl ↦ congrArg _ (Finset.sum_congr rfl fun S' hS' ↦ ?_)
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  have hS'card : S'.card = l := (Finset.mem_powersetCard.mp hS').2
  rw [card_biUnion_filter_eq_treeGamma G hT r (Finset.card_pos.mp (by omega))]
  split_ifs with heq1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (hS'card.trans heq1)
    simp only [treeGamma_singleton, Finset.sum_singleton]
  · rw [kWayGammaEval_eq_treeGamma G hT r (pairGamma G hT r) (by omega) (fun _ _ _ _ _ ↦ rfl)]

/-- Constructive cut-determination theorem: if `singleCut`, `pairCut`, and `rootPath` agree on `S`
with `singleGamma`, off-diagonal `pairGamma`, and the root-to-vertex tree paths, then `|\delta(A)|`
equals `cutSizeEval S singleCut pairCut (fun x y ↦ x ∈ rootPath y)`. -/
theorem card_edgeBoundaryFinset_eq_cutSizeEval_of_eq_on {V : Type*} [Fintype V] [DecidableEq V]
    {G T : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTG : T ≤ G) (hT : T.IsTree) (r : V) (A S : Finset V)
    (hcut : T.edgeFinset ∩ G.edgeBoundaryFinset A = S.image (treeEdge hT r))
    (singleCut : V → ℕ) (pairCut : V → V → ℕ) (rootPath : V → List V)
    (hsingle : ∀ x ∈ S, singleCut x = singleGamma G hT r x)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → pairCut x y = pairGamma G hT r x y)
    (hpath : ∀ x ∈ S, rootPath x = (hT.uniquePath r x).support) :
    ((G.edgeBoundaryFinset A).card : ℤ) =
      cutSizeEval S singleCut pairCut (fun x y ↦ x ∈ rootPath y) := by
  rw [card_edgeBoundaryFinset_eq_cutSizeEval hTG hT r A S hcut]
  exact cutSizeEval_congr S (fun x hx ↦ (hsingle x hx).symm)
    (fun x hx y hy hne ↦ (hpair x hx y hy hne).symm) (fun _ _ y hy ↦ by rw [hpath y hy])

private def mapSubset {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {S₁ : Finset V₁} {S₂ : Finset V₂} (e : S₁ ≃ S₂) (S' : Finset V₁) : Finset V₂ :=
  (S₁.attach.filter fun x ↦ x.1 ∈ S').image fun x ↦ (e x).1

private lemma mapSubset_subset {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {S₁ : Finset V₁} {S₂ : Finset V₂} (e : S₁ ≃ S₂) (S' : Finset V₁) : mapSubset e S' ⊆ S₂ := by
  intro y hy; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy; exact (e x).2

private lemma mem_mapSubset_iff {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {S₁ : Finset V₁} {S₂ : Finset V₂} (e : S₁ ≃ S₂) (S' : Finset V₁) (y : V₂) :
    y ∈ mapSubset e S' ↔ ∃ hy : y ∈ S₂, (e.symm ⟨y, hy⟩).1 ∈ S' := by
  refine ⟨fun hy ↦ ?_, fun ⟨hy, hx⟩ ↦ Finset.mem_image.mpr
    ⟨e.symm ⟨y, hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx⟩, by simp⟩⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨(e x).2, by simpa using (Finset.mem_filter.mp hx).2⟩

private def mapSubsetEquiv {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {S₁ : Finset V₁} {S₂ : Finset V₂} (e : S₁ ≃ S₂) {S' : Finset V₁} (hsub : S' ⊆ S₁) :
    (S' : Finset V₁) ≃ (mapSubset e S' : Finset V₂) where
  toFun x := ⟨(e ⟨x.1, hsub x.2⟩).1, Finset.mem_image.mpr
    ⟨⟨x.1, hsub x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, x.2⟩, rfl⟩⟩
  invFun y := ⟨(e.symm ⟨y.1, mapSubset_subset e S' y.2⟩).1, ((mem_mapSubset_iff e S' y.1).mp y.2).2⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)

private lemma mapSubset_card {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {S₁ : Finset V₁} {S₂ : Finset V₂} (e : S₁ ≃ S₂) {S' : Finset V₁} (hsub : S' ⊆ S₁) :
    (mapSubset e S').card = S'.card := by
  rw [← Fintype.card_coe (mapSubset e S'), ← Fintype.card_coe S']
  exact (Fintype.card_congr (mapSubsetEquiv e hsub)).symm

private lemma mapSubset_symm_mapSubset {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {S₁ : Finset V₁} {S₂ : Finset V₂} (e : S₁ ≃ S₂) {S' : Finset V₁} (hsub : S' ⊆ S₁) :
    mapSubset e.symm (mapSubset e S') = S' := by
  ext x; rw [mem_mapSubset_iff]
  refine ⟨fun ⟨_, hmem⟩ ↦ ?_, fun hx ↦
    ⟨hsub hx, (mem_mapSubset_iff e S' _).mpr ⟨(e ⟨x, hsub hx⟩).2, by simpa using hx⟩⟩⟩
  obtain ⟨_, hx'⟩ := (mem_mapSubset_iff e S' _).mp hmem; simpa using hx'

/-- Invariance of `k`-respecting cut sizes across graphs and rooted spanning trees: if a bijection
`e : S₁ ≃ S₂` preserves `singleGamma`, off-diagonal `pairGamma`, and ancestor–descendant
relations, then the two cuts have equal cardinality. -/
theorem card_edgeBoundaryFinset_eq_of_equiv {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    {G₁ T₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] [DecidableRel T₁.Adj]
    (hTG₁ : T₁ ≤ G₁) (hT₁ : T₁.IsTree) (r₁ : V₁) (A₁ S₁ : Finset V₁)
    (hcut₁ : T₁.edgeFinset ∩ G₁.edgeBoundaryFinset A₁ = S₁.image (treeEdge hT₁ r₁))
    {G₂ T₂ : SimpleGraph V₂} [DecidableRel G₂.Adj] [DecidableRel T₂.Adj]
    (hTG₂ : T₂ ≤ G₂) (hT₂ : T₂.IsTree) (r₂ : V₂) (A₂ S₂ : Finset V₂)
    (hcut₂ : T₂.edgeFinset ∩ G₂.edgeBoundaryFinset A₂ = S₂.image (treeEdge hT₂ r₂))
    (e : S₁ ≃ S₂)
    (hsingle : ∀ x : S₁, singleGamma G₁ hT₁ r₁ x.1 = singleGamma G₂ hT₂ r₂ (e x).1)
    (hpair : ∀ x y : S₁, x.1 ≠ y.1 →
      pairGamma G₁ hT₁ r₁ x.1 y.1 = pairGamma G₂ hT₂ r₂ (e x).1 (e y).1)
    (hanc : ∀ x y : S₁,
      (x.1 ∈ (hT₁.uniquePath r₁ y.1).support ↔ (e x).1 ∈ (hT₂.uniquePath r₂ (e y).1).support)) :
    (G₁.edgeBoundaryFinset A₁).card = (G₂.edgeBoundaryFinset A₂).card := by
  refine Nat.cast_injective (R := ℤ) ?_
  rw [card_edgeBoundaryFinset_eq_of_inter_tree_edgeFinset hTG₁ hT₁ r₁ A₁ S₁ hcut₁,
    card_edgeBoundaryFinset_eq_of_inter_tree_edgeFinset hTG₂ hT₂ r₂ A₂ S₂ hcut₂]
  have hcard : S₁.card = S₂.card := by
    rw [← Fintype.card_coe S₁, ← Fintype.card_coe S₂]; exact Fintype.card_congr e
  rw [hcard]
  refine Finset.sum_congr rfl fun l hl ↦ congrArg _ ?_
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  refine Finset.sum_nbij' (mapSubset e) (mapSubset e.symm)
    (fun S' hS' ↦ Finset.mem_powersetCard.mpr ⟨mapSubset_subset e S',
      (mapSubset_card e (Finset.mem_powersetCard.mp hS').1).trans
        (Finset.mem_powersetCard.mp hS').2⟩)
    (fun S'' hS'' ↦ Finset.mem_powersetCard.mpr ⟨mapSubset_subset e.symm S'',
      (mapSubset_card e.symm (Finset.mem_powersetCard.mp hS'').1).trans
        (Finset.mem_powersetCard.mp hS'').2⟩)
    (fun S' hS' ↦ mapSubset_symm_mapSubset e (Finset.mem_powersetCard.mp hS').1)
    (fun S'' hS'' ↦ mapSubset_symm_mapSubset e.symm (Finset.mem_powersetCard.mp hS'').1) ?_
  intro S' hS'
  obtain ⟨hsub, hS'card⟩ := Finset.mem_powersetCard.mp hS'
  have hmap_card : (mapSubset e S').card = l := (mapSubset_card e hsub).trans hS'card
  rw [card_biUnion_filter_eq_treeGamma G₁ hT₁ r₁ (Finset.card_pos.mp (by omega)),
    card_biUnion_filter_eq_treeGamma G₂ hT₂ r₂ (Finset.card_pos.mp (by omega))]
  congr 1
  by_cases heq1 : l = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (hS'card.trans heq1)
    have hx : x ∈ S₁ := hsub (Finset.mem_singleton_self x)
    have hmap_eq : mapSubset e {x} = {(e ⟨x, hx⟩).1} := by
      ext y
      rw [mem_mapSubset_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, hm⟩
        have hsub' : e.symm ⟨y, hy⟩ = ⟨x, hx⟩ := Subtype.ext (Finset.mem_singleton.mp hm)
        simpa using congrArg (fun w : S₁ ↦ (e w).1) hsub'
      · rintro rfl
        exact ⟨(e ⟨x, hx⟩).2, by simp⟩
    rw [hmap_eq, treeGamma_singleton, treeGamma_singleton]
    exact hsingle ⟨x, hx⟩
  · exact treeGamma_eq_of_equiv_of_two_le G₁ hT₁ r₁ G₂ hT₂ r₂ (mapSubsetEquiv e hsub) (by omega)
      (fun x y hne ↦ hpair ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩ hne)
      (fun x y ↦ hanc ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩)

/-- Same-vertex-set specialization of `card_edgeBoundaryFinset_eq_of_equiv`: if two cuts `A₁, A₂`
cross the tree edges corresponding to the same set `S` and agree on `singleGamma`, off-diagonal
`pairGamma`, and root-to-vertex paths for `S`, then `|\delta_{G₁}(A₁)| = |\delta_{G₂}(A₂)|`. -/
theorem card_edgeBoundaryFinset_eq_of_eq_on {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ T₁ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel T₁.Adj]
    (hTG₁ : T₁ ≤ G₁) (hT₁ : T₁.IsTree) (r₁ : V) (A₁ : Finset V)
    {G₂ T₂ : SimpleGraph V} [DecidableRel G₂.Adj] [DecidableRel T₂.Adj]
    (hTG₂ : T₂ ≤ G₂) (hT₂ : T₂.IsTree) (r₂ : V) (A₂ : Finset V) (S : Finset V)
    (hcut₁ : T₁.edgeFinset ∩ G₁.edgeBoundaryFinset A₁ = S.image (treeEdge hT₁ r₁))
    (hcut₂ : T₂.edgeFinset ∩ G₂.edgeBoundaryFinset A₂ = S.image (treeEdge hT₂ r₂))
    (hsingle : ∀ x ∈ S, singleGamma G₁ hT₁ r₁ x = singleGamma G₂ hT₂ r₂ x)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → pairGamma G₁ hT₁ r₁ x y = pairGamma G₂ hT₂ r₂ x y)
    (hpath : ∀ x ∈ S, (hT₁.uniquePath r₁ x).support = (hT₂.uniquePath r₂ x).support) :
    (G₁.edgeBoundaryFinset A₁).card = (G₂.edgeBoundaryFinset A₂).card :=
  card_edgeBoundaryFinset_eq_of_equiv hTG₁ hT₁ r₁ A₁ S hcut₁ hTG₂ hT₂ r₂ A₂ S hcut₂
    (Equiv.refl S) (fun x ↦ hsingle x.1 x.2) (fun x y hne ↦ hpair x.1 x.2 y.1 y.2 hne)
    (fun x y ↦ by simp [hpath y.1 y.2])

/-- For any two distinct non-root vertices `x, y ≠ r`, the symmetric-difference cut
`x^{\downarrow T} \triangle y^{\downarrow T}` genuinely 2-respects `T`, intersecting `E(T)` in
precisely `{e_T(x), e_T(y)}`. -/
theorem twoRespecting_symmDiff_descFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G T : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTG : T ≤ G) (hT : T.IsTree) {r x y : V} (hx : x ≠ r) (hy : y ≠ r) (hxy : x ≠ y) :
    T.edgeFinset ∩ G.edgeBoundaryFinset (symmDiff (descFinset hT r x) (descFinset hT r y)) =
      {treeEdge hT r x, treeEdge hT r y} := by
  have hfold : symmDiff (descFinset hT r x) (descFinset hT r y) =
      Finset.symmDiffFold ({x, y} : Finset V) (descFinset hT r) := by
    rw [Finset.symmDiffFold_insert (Finset.notMem_singleton.mpr hxy), Finset.symmDiffFold_singleton]
  have hSr : ({x, y} : Finset V) ⊆ Finset.univ.erase r := fun v hv ↦ Finset.mem_erase.mpr
    ⟨by rcases Finset.mem_insert.mp hv with rfl | hv'; exacts [hx,
      Finset.mem_singleton.mp hv' ▸ hy],
      Finset.mem_univ _⟩
  rw [hfold, tree_edgeFinset_inter_edgeBoundaryFinset_symmDiffFold hTG hT r hSr]
  simp

/-- Determination of `|\delta(A)|` directly from 1-respecting cuts `singleCut`, 2-respecting cuts
`twoCut`, and root-to-vertex paths `rootPath` via the algebraic recovery
`\gamma(x^{\downarrow T}, y^{\downarrow T}) = (|\delta(x^{\downarrow T})| +`
`|\delta(y^{\downarrow T})| - |\delta(x^{\downarrow T} \triangle y^{\downarrow T})|) / 2`. -/
theorem card_edgeBoundaryFinset_eq_cutSizeEval_twoRespecting_of_eq_on
    {V : Type*} [Fintype V] [DecidableEq V]
    {G T : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTG : T ≤ G) (hT : T.IsTree) (r : V) (A S : Finset V)
    (hcut : T.edgeFinset ∩ G.edgeBoundaryFinset A = S.image (treeEdge hT r))
    (singleCut : V → ℕ) (twoCut : V → V → ℕ) (rootPath : V → List V)
    (hsingle : ∀ x ∈ S, singleCut x = singleGamma G hT r x)
    (htwo : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      twoCut x y =
        (G.edgeBoundaryFinset (symmDiff (descFinset hT r x) (descFinset hT r y))).card)
    (hpath : ∀ x ∈ S, rootPath x = (hT.uniquePath r x).support) :
    ((G.edgeBoundaryFinset A).card : ℤ) =
      cutSizeEval S singleCut (fun x y ↦ (singleCut x + singleCut y - twoCut x y) / 2)
        (fun x y ↦ x ∈ rootPath y) := by
  refine card_edgeBoundaryFinset_eq_cutSizeEval_of_eq_on hTG hT r A S hcut
    singleCut (fun x y ↦ (singleCut x + singleCut y - twoCut x y) / 2) rootPath
    hsingle (fun x hx y hy hne ↦ ?_) hpath
  have h1 := hsingle x hx; have h2 := hsingle y hy; have h12 := htwo x hx y hy hne
  have hid := two_mul_pairGamma_add_card_edgeBoundaryFinset_symmDiff G hT r x y
  omega

/-- Invariance of `k`-respecting cut sizes under bijections preserving 1-respecting cuts,
2-respecting symmetric-difference cuts, and ancestor–descendant relations. -/
theorem card_edgeBoundaryFinset_eq_of_twoRespecting_equiv
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ T₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] [DecidableRel T₁.Adj]
    (hTG₁ : T₁ ≤ G₁) (hT₁ : T₁.IsTree) (r₁ : V₁) (A₁ S₁ : Finset V₁)
    (hcut₁ : T₁.edgeFinset ∩ G₁.edgeBoundaryFinset A₁ = S₁.image (treeEdge hT₁ r₁))
    {G₂ T₂ : SimpleGraph V₂} [DecidableRel G₂.Adj] [DecidableRel T₂.Adj]
    (hTG₂ : T₂ ≤ G₂) (hT₂ : T₂.IsTree) (r₂ : V₂) (A₂ S₂ : Finset V₂)
    (hcut₂ : T₂.edgeFinset ∩ G₂.edgeBoundaryFinset A₂ = S₂.image (treeEdge hT₂ r₂))
    (e : S₁ ≃ S₂)
    (hsingle : ∀ x : S₁, singleGamma G₁ hT₁ r₁ x.1 = singleGamma G₂ hT₂ r₂ (e x).1)
    (htwo : ∀ x y : S₁, x.1 ≠ y.1 →
      (G₁.edgeBoundaryFinset (symmDiff (descFinset hT₁ r₁ x.1) (descFinset hT₁ r₁ y.1))).card =
        (G₂.edgeBoundaryFinset
          (symmDiff (descFinset hT₂ r₂ (e x).1) (descFinset hT₂ r₂ (e y).1))).card)
    (hanc : ∀ x y : S₁,
      (x.1 ∈ (hT₁.uniquePath r₁ y.1).support ↔ (e x).1 ∈ (hT₂.uniquePath r₂ (e y).1).support)) :
    (G₁.edgeBoundaryFinset A₁).card = (G₂.edgeBoundaryFinset A₂).card := by
  refine card_edgeBoundaryFinset_eq_of_equiv hTG₁ hT₁ r₁ A₁ S₁ hcut₁ hTG₂ hT₂ r₂ A₂ S₂ hcut₂
    e hsingle (fun x y hne ↦ ?_) hanc
  have hx := hsingle x; have hy := hsingle y; have hxy := htwo x y hne
  have hid₁ := two_mul_pairGamma_add_card_edgeBoundaryFinset_symmDiff G₁ hT₁ r₁ x.1 y.1
  have hid₂ := two_mul_pairGamma_add_card_edgeBoundaryFinset_symmDiff G₂ hT₂ r₂ (e x).1 (e y).1
  omega

end EvaluationAndDetermination

end Papers.arxiv_2210_13320

end
