module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Dahiya, Meena Mahajan, "On (Simple)
   Decision Tree Rank", arXiv:2209.12877, https://arxiv.org/abs/2209.12877, DOI:
   https://doi.org/10.1016/j.tcs.2023.114177. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12877.RankCert

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6: Rank of Composed and Iterated Composed Functions

Formalizes Section 6 (*Rank of Composed and Iterated Composed functions*) of Yogesh Dahiya and
Meena Mahajan, *"On (Simple) Decision Tree Rank"* (`arXiv:2209.12877`), under standard Lean axioms:

* Proposition 6.1 (`prop_depth_compose`): `Depth(f ∘ g) = Depth(f) * Depth(g)`.
* Lemma 6.2 (`lem_compose_rank_example`): `Rank(f ∘ g)` cannot be bounded by `Rank(f)` and
  `Rank(g)` alone.
* Theorem 6.3 (`thm_compose_rank_ub`): `Rank(f ∘ (g_1, …, g_n)) ≤ Depth_w(f, [r_1, …, r_n])`.
* Proposition 6.4 (`prop_compose_rank_max_lb`): `Rank(f ∘ g) ≥ max {Rank(f), Rank(g)}`.
* Theorem 6.5 (`thm_compose_rank_lb`):
  `Rank(f ∘ (g_1, …, g_n)) ≥ Depth_w(f, [r_1 - 1, …, r_n - 1]) + 1` and
  `Depth_w(f, [r_1 - 1, …, r_n - 1]) + 1 ≥ Depth_w(f, [r_1, …, r_n]) - (n - 1)`.
* Theorem 6.6 (`thm_compose_rank_bounds` + tightness + `compose_rank_depth_not_exchangeable`):
  `Depth(f)(Rank(g) - 1) + 1 ≤ Rank(f ∘ g) ≤ Depth(f) Rank(g)`.
* Corollary 6.7 (`cor_symm_compose_rank_bounds`): symmetric outer function bounds.
* Corollary 6.8 (`corr_iterated_rank`): iterated composition rank sandwich.
-/

public section

open scoped BigOperators
open PaperLib Cslib Cslib.BitString Cslib.QueryComplexity

namespace Papers.arxiv_2209_12877

/-! ## Section 6: Depth and Rank of Composed Functions -/

private lemma exists_sensitive_bit {α : Type*} [Finite α] [DecidableEq α]
    {g : (α → Bool) → Bool} (hg : ¬ Function.IsConst g) :
    ∃ (y : α → Bool) (j : α), g (Function.update y j false) ≠ g (Function.update y j true) := by
  let _ : Fintype α := Fintype.ofFinite α
  by_contra! hall
  have hstep : ∀ (z : α → Bool) (j : α), g (Function.update z j (!z j)) = g z := fun z j ↦ by
    have h := hall z j
    have hself : Function.update z j (z j) = z := funext fun k ↦ by
      rcases eq_or_ne k j with rfl | hne <;> simp [*]
    cases hz : z j
    · rw [Bool.not_false]; exact h.symm.trans (congrArg g (by rw [← hz, hself]))
    · rw [Bool.not_true]; exact h.trans (congrArg g (by rw [← hz, hself]))
  refine hg fun x y ↦ ?_
  have hwalk : ∀ (k : ℕ) (z : α → Bool),
      (Finset.univ.filter fun j ↦ z j ≠ y j).card = k → g z = g y := by
    intro k
    induction k with
    | zero =>
      intro z hk
      have heq : z = y := funext fun j ↦ by
        by_contra hne
        have hm : j ∈ Finset.univ.filter (fun l ↦ z l ≠ y l) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
        rw [Finset.card_eq_zero.mp hk] at hm
        exact Finset.notMem_empty j hm
      rw [heq]
    | succ k ihk =>
      intro z hk
      obtain ⟨j₀, hj₀⟩ :=
        Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun j ↦ z j ≠ y j).card)
      have hne₀ : z j₀ ≠ y j₀ := (Finset.mem_filter.mp hj₀).2
      let z' := Function.update z j₀ (!z j₀)
      have hzy : z' j₀ = y j₀ := by
        dsimp [z']; rw [Function.update_self]
        revert hne₀
        cases z j₀ <;> cases y j₀ <;> decide
      have hfilt : (Finset.univ.filter fun j ↦ z' j ≠ y j) =
          (Finset.univ.filter fun j ↦ z j ≠ y j).erase j₀ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        rcases eq_or_ne j j₀ with rfl | hne
        · simp [hzy]
        · simp [z', hne]
      have hcard' : (Finset.univ.filter fun j ↦ z' j ≠ y j).card = k := by
        rw [hfilt]
        have := Finset.card_erase_add_one hj₀; omega
      exact (hstep z j₀).symm.trans (ihk z' hcard')
  exact hwalk _ x rfl

private lemma exists_val_of_not_isConst {α : Type*} {g : (α → Bool) → Bool}
    (hg : ¬ Function.IsConst g) (b : Bool) : ∃ y : α → Bool, g y = b := by
  by_contra! hall
  refine hg fun x y ↦ ?_
  have hx : g x = !b := by have := hall x; revert this; cases g x <;> cases b <;> decide
  have hy : g y = !b := by have := hall y; revert this; cases g y <;> cases b <;> decide
  rw [hx, hy]

private lemma not_isConst_blockComp {ι : Type*} {κ : ι → Type*} {f : (ι → Bool) → Bool}
    (hf : ¬ Function.IsConst f) {g : (i : ι) → (κ i → Bool) → Bool}
    (hg : ∀ i, ¬ Function.IsConst (g i)) : ¬ Function.IsConst (blockComp f g) := by
  intro hconst
  choose yVal hyVal using fun i b ↦ exists_val_of_not_isConst (hg i) b
  refine hf fun x₁ x₂ ↦ ?_
  have h1 : f x₁ = blockComp f g (fun p ↦ yVal p.1 (x₁ p.1) p.2) := by
    rw [blockComp_eq]; congr 1; ext i; exact (hyVal i (x₁ i)).symm
  have h2 : f x₂ = blockComp f g (fun p ↦ yVal p.1 (x₂ p.1) p.2) := by
    rw [blockComp_eq]; congr 1; ext i; exact (hyVal i (x₂ i)).symm
  rw [h1, h2]
  exact hconst _ _

private def planInput {α γ : Type*} (plan : α → Bool ⊕ γ) (z : γ → Bool) (a : α) : Bool :=
  Sum.elim id z (plan a)

@[simp] private lemma planInput_apply {α γ : Type*} (plan : α → Bool ⊕ γ) (z : γ → Bool)
    (a : α) : planInput plan z a = Sum.elim id z (plan a) := by rfl

private lemma eval_pullbackTree_planInput {α γ β : Type*} (plan : α → Bool ⊕ γ)
    (t : Cslib.DecisionTree α β) (z : γ → Bool) :
    (pullbackTree plan t).eval z = t.eval (planInput plan z) := by
  rw [eval_pullbackTree]
  congr 1; ext a
  cases h : plan a <;> simp [planInput, h]

private lemma wDepth_le_depth_blockComp :
    ∀ (N : ℕ) {ι : Type} [Fintype ι]
      (_hN : Fintype.card ι = N) (f : (ι → Bool) → Bool)
      {κ : ι → Type} [∀ i, Finite (κ i)]
      (g : (i : ι) → (κ i → Bool) → Bool) (_hg : ∀ i, ¬ Function.IsConst (g i))
      (Q : Cslib.DecisionTree (Σ i, κ i) Bool) (_hQ : Q.Computes (blockComp f g)),
      wDepth f (fun i ↦ dtDepth (g i)) ≤ Q.depth := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih_N =>
    intro ι _ hN f κ _ g hg Q hQ
    classical
    let _ : ∀ i, Fintype (κ i) := fun i ↦ Fintype.ofFinite (κ i)
    generalize hK : Q.nodeCount = K
    induction K using Nat.strong_induction_on generalizing g Q with
    | ind K ih_K =>
      by_cases hf : Function.IsConst f
      · have hw0 : wDepth f (fun i ↦ dtDepth (g i)) = 0 :=
          Nat.eq_zero_of_le_zero
            ((PaperLib.DecisionTree.weightedComplexity_le_weightedDepth
              (t := .leaf (f fun _ ↦ false))
              (fun x ↦ by rw [Cslib.DecisionTree.eval_leaf]; exact hf _ x) _).trans_eq rfl)
        rw [hw0]; exact Nat.zero_le _
      · cases Q with
        | leaf b =>
          exfalso
          exact not_isConst_blockComp hf hg fun x₁ x₂ ↦ (hQ x₁).symm.trans (hQ x₂)
        | node p Q₀ Q₁ =>
          obtain ⟨i₀, j₀⟩ := p
          let gSub (b : Bool) (y : κ i₀ → Bool) : Bool := g i₀ (Function.update y j₀ b)
          let d₀ := dtDepth (gSub false)
          let d₁ := dtDepth (gSub true)
          have hd_i₀ : dtDepth (g i₀) ≤ max d₀ d₁ + 1 := by
            obtain ⟨u₀, hu₀, hdu₀⟩ :=
              Cslib.DecisionTree.exists_computes_depth_eq_complexity (gSub false)
            obtain ⟨u₁, hu₁, hdu₁⟩ :=
              Cslib.DecisionTree.exists_computes_depth_eq_complexity (gSub true)
            have hcomp : (Cslib.DecisionTree.node j₀ u₀ u₁).Computes (g i₀) := fun y ↦ by
              rw [Cslib.DecisionTree.eval_node]
              cases hy : y j₀
              · simp only [Bool.cond_false]; rw [hu₀]
                dsimp [gSub]; rw [Function.update_eq_self_iff.mpr hy.symm]
              · simp only [Bool.cond_true]; rw [hu₁]
                dsimp [gSub]; rw [Function.update_eq_self_iff.mpr hy.symm]
            exact (Cslib.DecisionTree.complexity_le_depth hcomp).trans_eq
              (by simp [Cslib.DecisionTree.depth_node, hdu₀, hdu₁, d₀, d₁])
          by_cases hmax0 : max d₀ d₁ = 0
          · have hc₀ : Function.IsConst (gSub false) :=
              Cslib.DecisionTree.complexity_eq_zero_iff.mp (show d₀ = 0 by omega)
            have hc₁ : Function.IsConst (gSub true) :=
              Cslib.DecisionTree.complexity_eq_zero_iff.mp (show d₁ = 0 by omega)
            have hd_one : dtDepth (g i₀) ≤ 1 := by omega
            let yDummy : κ i₀ → Bool := fun _ ↦ false
            let c₀ := gSub false yDummy
            let c₁ := gSub true yDummy
            have hc_ne : c₀ ≠ c₁ := fun heq ↦ hg i₀ fun y₁ y₂ ↦ by
              have hv : ∀ y, g i₀ y = c₀ := fun y ↦ by
                cases hy : y j₀
                · have : g i₀ y = gSub false y := by
                    dsimp [gSub]; rw [Function.update_eq_self_iff.mpr hy.symm]
                  exact this.trans (hc₀ y yDummy)
                · have : g i₀ y = gSub true y := by
                    dsimp [gSub]; rw [Function.update_eq_self_iff.mpr hy.symm]
                  exact this.trans ((hc₁ y yDummy).trans heq.symm)
              rw [hv y₁, hv y₂]
            let ι' := {i : ι // i ≠ i₀}
            have hN' : Fintype.card ι' < N := by
              have hcard : Fintype.card ι' + 1 = Fintype.card ι := by
                have h1 : Fintype.card ι' = (Finset.univ.erase i₀).card := by
                  rw [Fintype.card_subtype]; congr 1; ext i; simp
                rw [h1, Finset.card_erase_add_one (Finset.mem_univ i₀), Finset.card_univ]
              omega
            let fSub (c : Bool) (z : ι' → Bool) : Bool :=
              f fun i ↦ if h : i = i₀ then c else z ⟨i, h⟩
            let g' : (i : ι') → (κ i.1 → Bool) → Bool := fun i ↦ g i.1
            choose yDefault _ using fun i ↦ exists_val_of_not_isConst (hg i) false
            let plan (b : Bool) : (Σ i : ι, κ i) → Bool ⊕ (Σ i : ι', κ i.1) := fun ⟨i, j⟩ ↦
              if h : i = i₀ then Sum.inl (Function.update yDummy j₀ b (h ▸ j))
              else Sum.inr ⟨⟨i, h⟩, j⟩
            have hpull_comp : ∀ b : Bool,
                (pullbackTree (plan b) (cond b Q₁ Q₀)).Computes
                  (blockComp (fSub (cond b c₁ c₀)) g') := fun b z ↦ by
              rw [eval_pullbackTree_planInput]
              set y := planInput (plan b) z
              have hy_root : y ⟨i₀, j₀⟩ = b := by simp [y, plan]
              have hQ_y := hQ y
              rw [Cslib.DecisionTree.eval_node, hy_root] at hQ_y
              have hval : (cond b Q₁ Q₀).eval y = blockComp f g y := by
                cases b <;> simpa using hQ_y
              rw [hval, blockComp_eq, blockComp_eq]
              dsimp [fSub, g']
              congr 1; ext i
              by_cases hi : i = i₀
              · subst hi
                simp only [↓reduceDIte]
                have hy_row : (fun j ↦ y ⟨i, j⟩) = Function.update yDummy j₀ b := by
                  ext j; simp [y, plan]
                rw [hy_row]
                cases b <;> rfl
              · simp only [dite_eq_right hi]
                congr 1; ext j
                simp [y, plan, hi]
            have hw_b : ∀ b : Bool,
                wDepth (fSub (cond b c₁ c₀)) (fun i : ι' ↦ dtDepth (g i.1)) ≤
                  (cond b Q₁ Q₀).depth := fun b ↦
              (ih_N (Fintype.card ι') hN' rfl (fSub (cond b c₁ c₀)) g' (fun i ↦ hg i.1)
                (pullbackTree (plan b) (cond b Q₁ Q₀)) (hpull_comp b)).trans
                (depth_pullbackTree_le _ _)
            have hw_false : wDepth (fSub false) (fun i : ι' ↦ dtDepth (g i.1)) ≤
                max Q₀.depth Q₁.depth := by
              cases hc₀_val : c₀
              · have := hw_b false
                rw [Bool.cond_false, hc₀_val] at this
                exact this.trans (le_max_left _ _)
              · have hc₁_val : c₁ = false := by
                  cases hc₁_v : c₁
                  · rfl
                  · exact (hc_ne (hc₀_val.trans hc₁_v.symm)).elim
                have := hw_b true
                rw [Bool.cond_true, hc₁_val] at this
                exact this.trans (le_max_right _ _)
            have hw_true : wDepth (fSub true) (fun i : ι' ↦ dtDepth (g i.1)) ≤
                max Q₀.depth Q₁.depth := by
              cases hc₀_val : c₀
              · have hc₁_val : c₁ = true := by
                  cases hc₁_v : c₁
                  · exact (hc_ne (hc₀_val.trans hc₁_v.symm)).elim
                  · rfl
                have := hw_b true
                rw [Bool.cond_true, hc₁_val] at this
                exact this.trans (le_max_right _ _)
              · have := hw_b false
                rw [Bool.cond_false, hc₀_val] at this
                exact this.trans (le_max_left _ _)
            obtain ⟨tf₀, _, hcf₀, hwf₀⟩ :=
              PaperLib.DecisionTree.exists_isReduced_computes_weightedComplexity (fSub false)
                (fun i : ι' ↦ dtDepth (g i.1))
            obtain ⟨tf₁, _, hcf₁, hwf₁⟩ :=
              PaperLib.DecisionTree.exists_isReduced_computes_weightedComplexity (fSub true)
                (fun i : ι' ↦ dtDepth (g i.1))
            let Tf : Cslib.DecisionTree ι Bool :=
              .node i₀ (tf₀.mapQueries Subtype.val) (tf₁.mapQueries Subtype.val)
            have hTf : Tf.Computes f := fun x ↦ by
              dsimp [Tf]
              rw [Cslib.DecisionTree.eval_mapQueries, Cslib.DecisionTree.eval_mapQueries,
                hcf₀, hcf₁]
              cases hxi : x i₀
              · dsimp [fSub]; simp only [Bool.cond_false]
                congr 1; ext i; by_cases hi : i = i₀ <;> [subst hi; skip] <;> simp [*]
              · dsimp [fSub]; simp only [Bool.cond_true]
                congr 1; ext i; by_cases hi : i = i₀ <;> [subst hi; skip] <;> simp [*]
            refine (PaperLib.DecisionTree.weightedComplexity_le_weightedDepth hTf _).trans ?_
            dsimp [Tf]
            rw [Cslib.DecisionTree.weightedDepth_mapQueries,
              Cslib.DecisionTree.weightedDepth_mapQueries]
            change max (tf₀.weightedDepth fun i : ι' ↦ dtDepth (g i.1))
              (tf₁.weightedDepth fun i : ι' ↦ dtDepth (g i.1)) + dtDepth (g i₀) ≤
              max Q₀.depth Q₁.depth + 1
            rw [hwf₀, hwf₁]
            change PaperLib.DecisionTree.weightedComplexity (fSub false) _ ≤ _ at hw_false
            change PaperLib.DecisionTree.weightedComplexity (fSub true) _ ≤ _ at hw_true
            rcases le_total Q₀.depth Q₁.depth with hQle | hQle
            · rw [max_eq_right hQle] at hw_false hw_true ⊢; omega
            · rw [max_eq_left hQle] at hw_false hw_true ⊢; omega
          · let bMax : Bool := if d₁ ≤ d₀ then false else true
            have hdb_eq : dtDepth (gSub bMax) = max d₀ d₁ := by
              dsimp [bMax]
              split_ifs with h10
              · exact (max_eq_left h10).symm
              · exact (max_eq_right (Nat.le_of_not_le h10)).symm
            have hdb_pos : 1 ≤ dtDepth (gSub bMax) := by omega
            have hnc_b : ¬ Function.IsConst (gSub bMax) := fun hc ↦ by
              have h0 : dtDepth (gSub bMax) = 0 := Cslib.DecisionTree.complexity_eq_zero_iff.mpr hc
              omega
            let g' : (i : ι) → (κ i → Bool) → Bool :=
              fun i ↦ if h : i = i₀ then h ▸ gSub bMax else g i
            have hg' : ∀ i, ¬ Function.IsConst (g' i) := fun i ↦ by
              rcases eq_or_ne i i₀ with rfl | hne
              · simpa [g'] using hnc_b
              · simpa [g', hne] using hg i
            let plan : (Σ i, κ i) → Bool ⊕ (Σ i, κ i) :=
              fun q ↦ if q = ⟨i₀, j₀⟩ then Sum.inl bMax else Sum.inr q
            let Qbranch := cond bMax Q₁ Q₀
            have hcomp' : (pullbackTree plan Qbranch).Computes (blockComp f g') := fun z ↦ by
              rw [eval_pullbackTree_planInput]
              set y := planInput plan z
              have hy_root : y ⟨i₀, j₀⟩ = bMax := by simp [y, plan]
              have hQ_y := hQ y
              rw [Cslib.DecisionTree.eval_node, hy_root] at hQ_y
              have hval : Qbranch.eval y = blockComp f g y := by
                dsimp [Qbranch]
                rcases hb : bMax with _ | _ <;> (rw [hb] at hQ_y; exact hQ_y)
              rw [hval, blockComp_eq, blockComp_eq]
              congr 1; ext i
              rcases eq_or_ne i i₀ with rfl | hne
              · simp only [g', ↓reduceDIte, gSub]
                congr 1; ext j
                rcases eq_or_ne j j₀ with rfl | hjne
                · simp [y, plan]
                · have hq_ne : (⟨i, j⟩ : Σ k, κ k) ≠ ⟨i, j₀⟩ :=
                    fun he ↦ hjne (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
                  simp [y, plan, hq_ne, hjne]
              · simp only [g', dite_eq_right hne]
                congr 1; ext j
                have hq_ne : (⟨i, j⟩ : Σ k, κ k) ≠ ⟨i₀, j₀⟩ :=
                  fun he ↦ hne (Sigma.mk.inj_iff.mp he).1
                simp [y, plan, hq_ne]
            have hK' : (pullbackTree plan Qbranch).nodeCount < K := by
              refine (nodeCount_pullbackTree_le plan Qbranch).trans_lt ?_
              dsimp [Qbranch]
              simp only [Cslib.DecisionTree.nodeCount_node] at hK
              cases bMax <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega
            have ih' := (ih_K _ hK' g' hg' (pullbackTree plan Qbranch) hcomp' rfl).trans
              (depth_pullbackTree_le plan Qbranch)
            have hw_upd : (fun i ↦ dtDepth (g' i)) =
                Function.update (fun i ↦ dtDepth (g i)) i₀ (dtDepth (gSub bMax)) := by
              ext i
              rcases eq_or_ne i i₀ with rfl | hne <;> simp [g', *]
            rw [hw_upd] at ih'
            let w' := Function.update (fun i ↦ dtDepth (g i)) i₀ (dtDepth (gSub bMax))
            have hmono : wDepth f (fun i ↦ dtDepth (g i)) ≤
                wDepth f (Function.update w' i₀ (w' i₀ + 1)) := by
              refine PaperLib.DecisionTree.weightedComplexity_mono f fun i ↦ ?_
              rcases eq_or_ne i i₀ with rfl | hne
              · simp only [Function.update_self, w']
                omega
              · simp [w', hne]
            have hstep := wDepth_update_succ_le f w' i₀
            have hQb_le : Qbranch.depth + 1 ≤ (Cslib.DecisionTree.node ⟨i₀, j₀⟩ Q₀ Q₁).depth := by
              dsimp [Qbranch]
              cases bMax <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega
            exact (hmono.trans (hstep.trans (Nat.add_le_add_right ih' 1))).trans hQb_le

/-- **Proposition 6.1** (, Montanaro 2014):
For every pair of Boolean functions `f : BooleanFunction n` and `g : BooleanFunction m`,
`Depth(f ∘ g) = Depth(f) * Depth(g)`. -/
theorem prop_depth_compose {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m) :
    dtDepth (comp f g) = dtDepth f * dtDepth g := by
  rw [dtDepth_comp_eq_blockComp]
  refine le_antisymm
    (Cslib.DecisionTree.complexity_blockCompose_le_mul f (fun _ : Fin n ↦ g) fun _ ↦ le_rfl) ?_
  by_cases hg : Function.IsConst g
  · have h0 : dtDepth g = 0 := Cslib.DecisionTree.complexity_eq_zero_iff.mpr hg
    rw [h0, Nat.mul_zero]
    exact Nat.zero_le _
  · obtain ⟨Q, hQ, hdQ⟩ :=
      Cslib.DecisionTree.exists_computes_depth_eq_complexity (blockComp f (fun _ : Fin n ↦ g))
    have hdQ' : Q.depth = dtDepth (blockComp f (fun _ : Fin n ↦ g)) := hdQ
    have hwc : wDepth f (fun _ : Fin n ↦ dtDepth g) = dtDepth f * dtDepth g :=
      PaperLib.DecisionTree.weightedComplexity_const f (dtDepth g)
    rw [← hdQ', ← hwc]
    exact wDepth_le_depth_blockComp n (Fintype.card_fin n) f (fun _ ↦ g) (fun _ ↦ hg) Q hQ

/-- **Lemma 6.2**:
`Rank(f ∘ g)` cannot be bounded from above by any function of `Rank(f)` and `Rank(g)` alone. -/
theorem lem_compose_rank_example :
    ¬ ∃ B : ℕ → ℕ → ℕ,
        ∀ {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m),
          dtRank (comp f g) ≤ B (dtRank f) (dtRank g) := by
  rintro ⟨B, hB⟩
  let k := B 1 1 + 2
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have hr_and : dtRank (andFn k) = 1 := (tab_and hk1).2.2.2.2.2
  have hr_or : dtRank (orFn k) = 1 := (tab_or hk1).2.2.2.2.2
  have hr_comp : dtRank (comp (andFn k) (orFn k)) = k :=
    (thm_rank_tribes hk1).1 hk2 |>.2
  have hle := hB (andFn k) (orFn k)
  rw [hr_and, hr_or, hr_comp] at hle
  omega

private lemma rank_bind_bool_le {α : Type*} (u : Cslib.DecisionTree α Bool)
    (k : Bool → Cslib.DecisionTree α Bool) :
    (u.bind k).rank ≤ u.rank + max (k false).rank (k true).rank := by
  induction u with
  | leaf b => cases b <;> simp [Cslib.DecisionTree.leaf_bind]
  | node j u₀ u₁ ih₀ ih₁ =>
    simp only [Cslib.DecisionTree.node_bind, Cslib.DecisionTree.rank_node]
    split_ifs <;> omega

private lemma rank_substitute_le {ι κ : Type*} (t : Cslib.DecisionTree ι Bool)
    (s : ι → Cslib.DecisionTree κ Bool) :
    (t.substitute s).rank ≤ t.weightedDepth (fun i ↦ (s i).rank) := by
  induction t with
  | leaf _ => simp
  | node i l r ihl ihr =>
    rw [Cslib.DecisionTree.substitute_node, Cslib.DecisionTree.weightedDepth_node]
    have hg := rank_bind_bool_le (s i) (fun b ↦ cond b (r.substitute s) (l.substitute s))
    simp only [Bool.cond_false, Bool.cond_true] at hg
    omega

/-- **Theorem 6.3**:
For Boolean functions `f : BooleanFunction n` and `g_1, …, g_n` (`g_i : BooleanFunction (m i)`),
`Rank(f ∘ (g_1, …, g_n)) ≤ Depth_w(f, [Rank(g_1), …, Rank(g_n)])`. -/
theorem thm_compose_rank_ub {n : ℕ} {m : Fin n → ℕ} (f : BooleanFunction n)
    (g : (i : Fin n) → BooleanFunction (m i)) :
    dtRank (hcomp f g) ≤ wDepth f (fun i ↦ dtRank (g i)) := by
  rw [dtRank_hcomp_eq_blockComp]
  obtain ⟨tf, _, hcf, hwf⟩ :=
    PaperLib.DecisionTree.exists_isReduced_computes_weightedComplexity f (fun i ↦ dtRank (g i))
  choose tg _ hcg hrg using
    fun i ↦ PaperLib.DecisionTree.exists_isReduced_computes_rankComplexity (g i)
  let s (i : Fin n) : Cslib.DecisionTree (Σ i, Fin (m i)) Bool :=
    (tg i).mapQueries (Sigma.mk i)
  have hcomp : (tf.substitute s).Computes (blockComp f g) :=
    hcf.substitute fun i x ↦ (Cslib.DecisionTree.eval_mapQueries _ _ _).trans (hcg i _)
  refine (PaperLib.DecisionTree.rankComplexity_le_rank hcomp).trans ?_
  refine (rank_substitute_le tf s).trans_eq ?_
  have hr_eq : (fun i ↦ (s i).rank) = fun i ↦ dtRank (g i) :=
    funext fun i ↦ (Cslib.DecisionTree.rank_mapQueries _ _).trans (hrg i)
  rw [hr_eq, hwf]

/-- **Proposition 6.4**:
For non-constant Boolean functions `f : BooleanFunction n` and `g : BooleanFunction m`,
`max {Rank(f), Rank(g)} ≤ Rank(f ∘ g)`. -/
theorem prop_compose_rank_max_lb {n m : ℕ} {f : BooleanFunction n} {g : BooleanFunction m}
    (hf : ¬ Function.IsConst f) (hg : ¬ Function.IsConst g) :
    max (dtRank f) (dtRank g) ≤ dtRank (comp f g) := by
  obtain ⟨T, _, hT, hrT⟩ :=
    PaperLib.DecisionTree.exists_isReduced_computes_rankComplexity (comp f g)
  refine max_le ?_ ?_
  · obtain ⟨y, j₀, hyj⟩ := exists_sensitive_bit hg
    let cFlip : Bool := g (Function.update y j₀ false)
    have hgj : ∀ b : Bool, g (Function.update y j₀ b) = (cFlip ^^ b) := fun b ↦ by
      cases b
      · simp [cFlip]
      · dsimp [cFlip]
        revert hyj
        cases g (Function.update y j₀ false) <;> cases g (Function.update y j₀ true) <;> decide
    let fSigned : BooleanFunction n := fun x ↦ f fun i ↦ cFlip ^^ x i
    have hplan_comp :
        let plan : Fin (n * m) → Bool ⊕ Fin n := fun k ↦
          let (i, j) := finProdFinEquiv.symm k
          if j = j₀ then Sum.inr i else Sum.inl (y j)
        (pullbackTree plan T).Computes fSigned := by
      intro plan x
      rw [eval_pullbackTree_planInput, hT]
      dsimp [comp, fSigned]
      congr 1; ext i
      have harg : (fun j : Fin m ↦ planInput plan x (finProdFinEquiv (i, j))) =
          Function.update y j₀ (x i) := by
        ext j
        rw [planInput_apply]
        dsimp only [plan]
        rw [finProdFinEquiv.symm_apply_apply]
        by_cases hj : j = j₀ <;> simp [hj]
      rw [harg, hgj (x i)]
    have hrank_signed : dtRank fSigned = dtRank f := by
      cases hc : cFlip
      · have heq : fSigned = f := by ext x; simp [fSigned, hc]
        rw [heq]
      · have heq : fSigned = complFn (dualFn f) := by
          rw [complFn_dualFn]; ext x; simp [fSigned, hc]
        rw [heq, (rem_measures_neg_dual (dualFn f) (fun _ ↦ 1)).2.2.2.2.2.2.1,
          (rem_measures_neg_dual f (fun _ ↦ 1)).2.2.2.2.2.2.2]
    have hrT' : T.rank = dtRank (comp f g) := hrT
    rw [← hrank_signed, ← hrT']
    exact (PaperLib.DecisionTree.rankComplexity_le_rank hplan_comp).trans (rank_pullbackTree_le _ T)
  · obtain ⟨x, i₀, hxi⟩ := exists_sensitive_bit hf
    choose yVal hyVal using fun b ↦ exists_val_of_not_isConst hg b
    let cFlip : Bool := f (Function.update x i₀ false)
    have hfi : ∀ b : Bool, f (Function.update x i₀ b) = (cFlip ^^ b) := fun b ↦ by
      cases b
      · simp [cFlip]
      · dsimp [cFlip]
        revert hxi
        cases f (Function.update x i₀ false) <;> cases f (Function.update x i₀ true) <;> decide
    let gSigned : BooleanFunction m := fun z ↦ cFlip ^^ g z
    let plan : Fin (n * m) → Bool ⊕ Fin m := fun k ↦
      let (i, j) := finProdFinEquiv.symm k
      if i = i₀ then Sum.inr j else Sum.inl (yVal (x i) j)
    have hplan_comp : (pullbackTree plan T).Computes gSigned := fun z ↦ by
      rw [eval_pullbackTree_planInput, hT]
      dsimp [comp, gSigned]
      have harg : (fun i : Fin n ↦ g fun j : Fin m ↦ planInput plan z (finProdFinEquiv (i, j))) =
          Function.update x i₀ (g z) := by
        ext i
        by_cases hi : i = i₀
        · subst hi
          rw [Function.update_self]
          congr 1; ext j
          rw [planInput_apply]
          dsimp only [plan]
          rw [finProdFinEquiv.symm_apply_apply]
          simp
        · rw [Function.update_of_ne hi, ← hyVal (x i)]
          congr 1; ext j
          rw [planInput_apply]
          dsimp only [plan]
          rw [finProdFinEquiv.symm_apply_apply]
          simp [hi]
      rw [harg, hfi (g z)]
    have hrank_signed : dtRank gSigned = dtRank g := by
      cases hc : cFlip
      · have heq : gSigned = g := by ext z; simp [gSigned, hc]
        rw [heq]
      · have heq : gSigned = complFn g := by
          rw [← true_xor_comp_eq_complFn g]; ext z; simp [gSigned, hc]
        rw [heq, (rem_measures_neg_dual g (fun _ ↦ 1)).2.2.2.2.2.2.1]
    have hrT' : T.rank = dtRank (comp f g) := hrT
    rw [← hrank_signed, ← hrT']
    exact (PaperLib.DecisionTree.rankComplexity_le_rank hplan_comp).trans (rank_pullbackTree_le _ T)

/-! ### Theorem 6.5: Lower Bound on Rank of Composed Functions -/

private lemma wDepth_pred_add_one_le_rank_blockComp :
    ∀ (N : ℕ) {ι : Type} [Fintype ι]
      (_hN : Fintype.card ι = N) {f : (ι → Bool) → Bool} (_hf : ¬ Function.IsConst f)
      {κ : ι → Type} [∀ i, Finite (κ i)]
      {g : (i : ι) → (κ i → Bool) → Bool} (_hg : ∀ i, ¬ Function.IsConst (g i))
      (Q : Cslib.DecisionTree (Σ i, κ i) Bool) (_hQ : Q.Computes (blockComp f g)),
      wDepth f (fun i ↦ dtRank (g i) - 1) + 1 ≤ Q.rank := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih_N =>
    intro ι _ hN f hf κ _ g hg Q hQ
    classical
    generalize hK : Q.nodeCount = K
    induction K using Nat.strong_induction_on generalizing g Q with
    | ind K ih_K =>
      cases Q with
      | leaf b =>
        exfalso
        exact not_isConst_blockComp hf hg fun x₁ x₂ ↦ (hQ x₁).symm.trans (hQ x₂)
      | node p Q₀ Q₁ =>
        obtain ⟨i₀, j₀⟩ := p
        let gSub (b : Bool) (y : κ i₀ → Bool) : Bool := g i₀ (Function.update y j₀ b)
        let w : ι → ℕ := fun i ↦ dtRank (g i) - 1
        by_cases hc₀ : Function.IsConst (gSub false)
        · by_cases hc₁ : Function.IsConst (gSub true)
          · let yDummy : κ i₀ → Bool := fun _ ↦ false
            let c₀ := gSub false yDummy
            let c₁ := gSub true yDummy
            have hc_ne : c₀ ≠ c₁ := fun heq ↦ hg i₀ fun y₁ y₂ ↦ by
              have hv : ∀ y, g i₀ y = c₀ := fun y ↦ by
                cases hy : y j₀
                · have : g i₀ y = gSub false y := by
                    dsimp [gSub]; rw [Function.update_eq_self_iff.mpr hy.symm]
                  exact this.trans (hc₀ y yDummy)
                · have : g i₀ y = gSub true y := by
                    dsimp [gSub]; rw [Function.update_eq_self_iff.mpr hy.symm]
                  exact this.trans ((hc₁ y yDummy).trans heq.symm)
              rw [hv y₁, hv y₂]
            have hr_i₀ : dtRank (g i₀) = 1 := by
              refine le_antisymm ?_ ?_
              · have hcomp_gi : (Cslib.DecisionTree.node j₀ (.leaf c₀) (.leaf c₁)).Computes
                    (g i₀) := fun y ↦ by
                  rw [Cslib.DecisionTree.eval_node]
                  cases hy : y j₀
                  · simp only [Bool.cond_false, Cslib.DecisionTree.eval_leaf]
                    have : g i₀ y = gSub false y := by
                      dsimp [gSub]; rw [Function.update_eq_self_iff.mpr hy.symm]
                    exact (this.trans (hc₀ y yDummy)).symm
                  · simp only [Bool.cond_true, Cslib.DecisionTree.eval_leaf]
                    have : g i₀ y = gSub true y := by
                      dsimp [gSub]; rw [Function.update_eq_self_iff.mpr hy.symm]
                    exact (this.trans (hc₁ y yDummy)).symm
                exact (PaperLib.DecisionTree.rankComplexity_le_rank hcomp_gi).trans_eq (by
                  simp [Cslib.DecisionTree.rank_node])
              · exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦
                  hg i₀ (PaperLib.DecisionTree.rankComplexity_eq_zero_iff_isConst.mp h0)
            have hw_i₀ : w i₀ = 0 := by simp [w, hr_i₀]
            let ι' := {i : ι // i ≠ i₀}
            have hN' : Fintype.card ι' < N := by
              have hcard : Fintype.card ι' + 1 = Fintype.card ι := by
                have h1 : Fintype.card ι' = (Finset.univ.erase i₀).card := by
                  rw [Fintype.card_subtype]; congr 1; ext i; simp
                rw [h1, Finset.card_erase_add_one (Finset.mem_univ i₀), Finset.card_univ]
              omega
            let fSub (c : Bool) (z : ι' → Bool) : Bool :=
              f fun i ↦ if h : i = i₀ then c else z ⟨i, h⟩
            let g' : (i : ι') → (κ i.1 → Bool) → Bool := fun i ↦ g i.1
            let w' : ι' → ℕ := fun i ↦ dtRank (g i.1) - 1
            have hw_le_max : wDepth f w ≤ max (wDepth (fSub false) w') (wDepth (fSub true) w') := by
              obtain ⟨tf₀, _, hcf₀, hwf₀⟩ :=
                PaperLib.DecisionTree.exists_isReduced_computes_weightedComplexity (fSub false) w'
              obtain ⟨tf₁, _, hcf₁, hwf₁⟩ :=
                PaperLib.DecisionTree.exists_isReduced_computes_weightedComplexity (fSub true) w'
              let Tf : Cslib.DecisionTree ι Bool :=
                .node i₀ (tf₀.mapQueries Subtype.val) (tf₁.mapQueries Subtype.val)
              have hTf : Tf.Computes f := fun x ↦ by
                dsimp [Tf]
                rw [Cslib.DecisionTree.eval_mapQueries, Cslib.DecisionTree.eval_mapQueries,
                  hcf₀, hcf₁]
                cases hxi : x i₀
                · dsimp [fSub]; simp only [Bool.cond_false]
                  congr 1; ext i; by_cases hi : i = i₀ <;> [subst hi; skip] <;> simp [*]
                · dsimp [fSub]; simp only [Bool.cond_true]
                  congr 1; ext i; by_cases hi : i = i₀ <;> [subst hi; skip] <;> simp [*]
              refine (PaperLib.DecisionTree.weightedComplexity_le_weightedDepth hTf w).trans ?_
              dsimp [Tf]
              rw [Cslib.DecisionTree.weightedDepth_mapQueries,
                Cslib.DecisionTree.weightedDepth_mapQueries, hw_i₀, Nat.add_zero]
              change max (tf₀.weightedDepth w') (tf₁.weightedDepth w') ≤ _
              rw [hwf₀, hwf₁]
            let plan (b : Bool) : (Σ i : ι, κ i) → Bool ⊕ (Σ i : ι', κ i.1) := fun ⟨i, j⟩ ↦
              if h : i = i₀ then Sum.inl (Function.update yDummy j₀ b (h ▸ j))
              else Sum.inr ⟨⟨i, h⟩, j⟩
            have hpull_comp : ∀ b : Bool,
                (pullbackTree (plan b) (cond b Q₁ Q₀)).Computes
                  (blockComp (fSub (cond b c₁ c₀)) g') := fun b z ↦ by
              rw [eval_pullbackTree_planInput]
              set y := planInput (plan b) z
              have hy_root : y ⟨i₀, j₀⟩ = b := by simp [y, plan]
              have hQ_y := hQ y
              rw [Cslib.DecisionTree.eval_node, hy_root] at hQ_y
              have hval : (cond b Q₁ Q₀).eval y = blockComp f g y := by
                cases b <;> simpa using hQ_y
              rw [hval, blockComp_eq, blockComp_eq]
              dsimp [fSub, g']
              congr 1; ext i
              by_cases hi : i = i₀
              · subst hi; simp only [↓reduceDIte]
                have hy_row : (fun j ↦ y ⟨i, j⟩) = Function.update yDummy j₀ b := by
                  ext j; simp [y, plan]
                rw [hy_row]; cases b <;> rfl
              · simp only [dite_eq_right hi]; congr 1; ext j; simp [y, plan, hi]
            have hsub_bound : ∀ b : Bool,
                wDepth (fSub (cond b c₁ c₀)) w' + 1 ≤
                  (Cslib.DecisionTree.node ⟨i₀, j₀⟩ Q₀ Q₁).rank := fun b ↦ by
              by_cases hfc : Function.IsConst (fSub (cond b c₁ c₀))
              · have hw0 : wDepth (fSub (cond b c₁ c₀)) w' = 0 :=
                  Nat.eq_zero_of_le_zero
                    ((PaperLib.DecisionTree.weightedComplexity_le_weightedDepth
                      (t := .leaf (fSub (cond b c₁ c₀) fun _ ↦ false))
                      (fun z ↦ by
                        rw [Cslib.DecisionTree.eval_leaf]; exact hfc (fun _ ↦ false) z) w').trans_eq
                      rfl)
                rw [hw0, Nat.zero_add]
                have := PaperLib.DecisionTree.one_add_min_rank_le_rank_node ⟨i₀, j₀⟩ Q₀ Q₁
                omega
              · have ih_b := (ih_N (Fintype.card ι') hN' rfl hfc (fun i ↦ hg i.1)
                  (pullbackTree (plan b) (cond b Q₁ Q₀)) (hpull_comp b)).trans
                  (rank_pullbackTree_le _ _)
                refine ih_b.trans ?_
                cases b
                · exact Cslib.DecisionTree.rank_left_le_rank_node _ Q₀ Q₁
                · exact Cslib.DecisionTree.rank_right_le_rank_node _ Q₀ Q₁
            have hb_false : wDepth (fSub false) w' + 1 ≤
                (Cslib.DecisionTree.node ⟨i₀, j₀⟩ Q₀ Q₁).rank := by
              cases hc₀_v : c₀
              · simpa [hc₀_v] using hsub_bound false
              · have hc₁_v : c₁ = false := by
                  cases hc₁_w : c₁
                  · rfl
                  · exact (hc_ne (hc₀_v.trans hc₁_w.symm)).elim
                simpa [hc₁_v] using hsub_bound true
            have hb_true : wDepth (fSub true) w' + 1 ≤
                (Cslib.DecisionTree.node ⟨i₀, j₀⟩ Q₀ Q₁).rank := by
              cases hc₀_v : c₀
              · have hc₁_v : c₁ = true := by
                  cases hc₁_w : c₁
                  · exact (hc_ne (hc₀_v.trans hc₁_w.symm)).elim
                  · rfl
                simpa [hc₁_v] using hsub_bound true
              · simpa [hc₀_v] using hsub_bound false
            change wDepth f w + 1 ≤ _
            rcases le_total (wDepth (fSub false) w') (wDepth (fSub true) w') with hle | hle
            · rw [max_eq_right hle] at hw_le_max; omega
            · rw [max_eq_left hle] at hw_le_max; omega
          · have hr_eq : dtRank (gSub true) = dtRank (g i₀) := by
              refine le_antisymm ?_ ?_
              · obtain ⟨t_gi, _, hcgi, hrgi⟩ :=
                  PaperLib.DecisionTree.exists_isReduced_computes_rankComplexity (g i₀)
                let pl : κ i₀ → Bool ⊕ κ i₀ := fun j ↦ if j = j₀ then Sum.inl true else Sum.inr j
                have hpl : (pullbackTree pl t_gi).Computes (gSub true) := fun y ↦ by
                  rw [eval_pullbackTree_planInput, hcgi]
                  dsimp [gSub]; congr 1; ext j
                  rcases eq_or_ne j j₀ with rfl | hne <;> simp [pl, *]
                exact (PaperLib.DecisionTree.rankComplexity_le_rank hpl).trans
                  ((rank_pullbackTree_le pl t_gi).trans_eq hrgi)
              · obtain ⟨t₁, _, hct₁, hrt₁⟩ :=
                  PaperLib.DecisionTree.exists_isReduced_computes_rankComplexity (gSub true)
                let c₀ := gSub false (fun _ ↦ false)
                have hcomp_gi : (Cslib.DecisionTree.node j₀ (.leaf c₀) t₁).Computes (g i₀) :=
                  fun y ↦ by
                    rw [Cslib.DecisionTree.eval_node]
                    cases hy : y j₀
                    · simp only [Bool.cond_false, Cslib.DecisionTree.eval_leaf]
                      have : g i₀ y = gSub false y := by
                        dsimp [gSub]; rw [Function.update_eq_self_iff.mpr hy.symm]
                      exact (this.trans (hc₀ y _)).symm
                    · simp only [Bool.cond_true]
                      rw [hct₁]
                      dsimp [gSub]; rw [Function.update_eq_self_iff.mpr hy.symm]
                have hr1_pos : 1 ≤ t₁.rank := by
                  rw [hrt₁]
                  exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦
                    hc₁ (PaperLib.DecisionTree.rankComplexity_eq_zero_iff_isConst.mp h0)
                refine (PaperLib.DecisionTree.rankComplexity_le_rank hcomp_gi).trans ?_
                rw [Cslib.DecisionTree.rank_node, Cslib.DecisionTree.rank_leaf]
                simp only [Nat.zero_max]
                have hrt₁' : t₁.rank = dtRank (gSub true) := hrt₁
                rw [← hrt₁']
                split_ifs <;> omega
            let g' : (i : ι) → (κ i → Bool) → Bool :=
              fun i ↦ if h : i = i₀ then h ▸ gSub true else g i
            have hg' : ∀ i, ¬ Function.IsConst (g' i) := fun i ↦ by
              rcases eq_or_ne i i₀ with rfl | hne
              · simpa [g'] using hc₁
              · simpa [g', hne] using hg i
            let plan : (Σ i, κ i) → Bool ⊕ (Σ i, κ i) :=
              fun q ↦ if q = ⟨i₀, j₀⟩ then Sum.inl true else Sum.inr q
            have hcomp₁ : (pullbackTree plan Q₁).Computes (blockComp f g') := fun z ↦ by
              rw [eval_pullbackTree_planInput]
              set y := planInput plan z
              have hy_root : y ⟨i₀, j₀⟩ = true := by simp [y, plan]
              have hQ_y := hQ y
              rw [Cslib.DecisionTree.eval_node, hy_root, Bool.cond_true] at hQ_y
              rw [hQ_y, blockComp_eq, blockComp_eq]
              congr 1; ext i
              rcases eq_or_ne i i₀ with rfl | hne
              · simp only [g', ↓reduceDIte, gSub]
                congr 1; ext j
                rcases eq_or_ne j j₀ with rfl | hjne
                · simp [y, plan]
                · have hq_ne : (⟨i, j⟩ : Σ k, κ k) ≠ ⟨i, j₀⟩ :=
                    fun he ↦ hjne (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
                  simp [y, plan, hq_ne, hjne]
              · simp only [g', dite_eq_right hne]
                congr 1; ext j
                have hq_ne : (⟨i, j⟩ : Σ k, κ k) ≠ ⟨i₀, j₀⟩ :=
                  fun he ↦ hne (Sigma.mk.inj_iff.mp he).1
                simp [y, plan, hq_ne]
            have hK' : (pullbackTree plan Q₁).nodeCount < K := by
              have hle := nodeCount_pullbackTree_le plan Q₁
              simp only [Cslib.DecisionTree.nodeCount_node] at hK; omega
            have hw_eq : (fun i ↦ dtRank (g' i) - 1) = w := by
              ext i
              rcases eq_or_ne i i₀ with rfl | hne
              · simp [g', hr_eq, w]
              · simp [g', hne, w]
            have ih₁ := (ih_K _ hK' hg' (pullbackTree plan Q₁) hcomp₁ rfl).trans
              (rank_pullbackTree_le plan Q₁)
            rw [hw_eq] at ih₁
            exact ih₁.trans (Cslib.DecisionTree.rank_right_le_rank_node _ Q₀ Q₁)
        · by_cases hc₁ : Function.IsConst (gSub true)
          · have hr_eq : dtRank (gSub false) = dtRank (g i₀) := by
              refine le_antisymm ?_ ?_
              · obtain ⟨t_gi, _, hcgi, hrgi⟩ :=
                  PaperLib.DecisionTree.exists_isReduced_computes_rankComplexity (g i₀)
                let pl : κ i₀ → Bool ⊕ κ i₀ := fun j ↦ if j = j₀ then Sum.inl false else Sum.inr j
                have hpl : (pullbackTree pl t_gi).Computes (gSub false) := fun y ↦ by
                  rw [eval_pullbackTree_planInput, hcgi]
                  dsimp [gSub]; congr 1; ext j
                  rcases eq_or_ne j j₀ with rfl | hne <;> simp [pl, *]
                exact (PaperLib.DecisionTree.rankComplexity_le_rank hpl).trans
                  ((rank_pullbackTree_le pl t_gi).trans_eq hrgi)
              · obtain ⟨t₀, _, hct₀, hrt₀⟩ :=
                  PaperLib.DecisionTree.exists_isReduced_computes_rankComplexity (gSub false)
                let c₁ := gSub true (fun _ ↦ false)
                have hcomp_gi : (Cslib.DecisionTree.node j₀ t₀ (.leaf c₁)).Computes (g i₀) :=
                  fun y ↦ by
                    rw [Cslib.DecisionTree.eval_node]
                    cases hy : y j₀
                    · simp only [Bool.cond_false]
                      rw [hct₀]; dsimp [gSub]; rw [Function.update_eq_self_iff.mpr hy.symm]
                    · simp only [Bool.cond_true, Cslib.DecisionTree.eval_leaf]
                      have : g i₀ y = gSub true y := by
                        dsimp [gSub]; rw [Function.update_eq_self_iff.mpr hy.symm]
                      exact (this.trans (hc₁ y _)).symm
                have hr0_pos : 1 ≤ t₀.rank := by
                  rw [hrt₀]
                  exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦
                    hc₀ (PaperLib.DecisionTree.rankComplexity_eq_zero_iff_isConst.mp h0)
                refine (PaperLib.DecisionTree.rankComplexity_le_rank hcomp_gi).trans ?_
                rw [Cslib.DecisionTree.rank_node, Cslib.DecisionTree.rank_leaf]
                simp only [Nat.max_zero]
                have hrt₀' : t₀.rank = dtRank (gSub false) := hrt₀
                rw [← hrt₀']
                split_ifs <;> omega
            let g' : (i : ι) → (κ i → Bool) → Bool :=
              fun i ↦ if h : i = i₀ then h ▸ gSub false else g i
            have hg' : ∀ i, ¬ Function.IsConst (g' i) := fun i ↦ by
              rcases eq_or_ne i i₀ with rfl | hne
              · simpa [g'] using hc₀
              · simpa [g', hne] using hg i
            let plan : (Σ i, κ i) → Bool ⊕ (Σ i, κ i) :=
              fun q ↦ if q = ⟨i₀, j₀⟩ then Sum.inl false else Sum.inr q
            have hcomp₀ : (pullbackTree plan Q₀).Computes (blockComp f g') := fun z ↦ by
              rw [eval_pullbackTree_planInput]
              set y := planInput plan z
              have hy_root : y ⟨i₀, j₀⟩ = false := by simp [y, plan]
              have hQ_y := hQ y
              rw [Cslib.DecisionTree.eval_node, hy_root, Bool.cond_false] at hQ_y
              rw [hQ_y, blockComp_eq, blockComp_eq]
              congr 1; ext i
              rcases eq_or_ne i i₀ with rfl | hne
              · simp only [g', ↓reduceDIte, gSub]
                congr 1; ext j
                rcases eq_or_ne j j₀ with rfl | hjne
                · simp [y, plan]
                · have hq_ne : (⟨i, j⟩ : Σ k, κ k) ≠ ⟨i, j₀⟩ :=
                    fun he ↦ hjne (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
                  simp [y, plan, hq_ne, hjne]
              · simp only [g', dite_eq_right hne]
                congr 1; ext j
                have hq_ne : (⟨i, j⟩ : Σ k, κ k) ≠ ⟨i₀, j₀⟩ :=
                  fun he ↦ hne (Sigma.mk.inj_iff.mp he).1
                simp [y, plan, hq_ne]
            have hK' : (pullbackTree plan Q₀).nodeCount < K := by
              have hle := nodeCount_pullbackTree_le plan Q₀
              simp only [Cslib.DecisionTree.nodeCount_node] at hK; omega
            have hw_eq : (fun i ↦ dtRank (g' i) - 1) = w := by
              ext i
              rcases eq_or_ne i i₀ with rfl | hne
              · simp [g', hr_eq, w]
              · simp [g', hne, w]
            have ih₀ := (ih_K _ hK' hg' (pullbackTree plan Q₀) hcomp₀ rfl).trans
              (rank_pullbackTree_le plan Q₀)
            rw [hw_eq] at ih₀
            exact ih₀.trans (Cslib.DecisionTree.rank_left_le_rank_node _ Q₀ Q₁)
          · let r₀ := dtRank (gSub false)
            let r₁ := dtRank (gSub true)
            have hr₀_pos : 1 ≤ r₀ :=
              Nat.one_le_iff_ne_zero.mpr fun h0 ↦
                hc₀ (PaperLib.DecisionTree.rankComplexity_eq_zero_iff_isConst.mp h0)
            have hr₁_pos : 1 ≤ r₁ :=
              Nat.one_le_iff_ne_zero.mpr fun h0 ↦
                hc₁ (PaperLib.DecisionTree.rankComplexity_eq_zero_iff_isConst.mp h0)
            have hr_i₀_le : dtRank (g i₀) ≤ if r₀ = r₁ then r₀ + 1 else max r₀ r₁ := by
              obtain ⟨t₀, _, hct₀, hrt₀⟩ :=
                PaperLib.DecisionTree.exists_isReduced_computes_rankComplexity (gSub false)
              obtain ⟨t₁, _, hct₁, hrt₁⟩ :=
                PaperLib.DecisionTree.exists_isReduced_computes_rankComplexity (gSub true)
              have hcomp_gi : (Cslib.DecisionTree.node j₀ t₀ t₁).Computes (g i₀) := fun y ↦ by
                rw [Cslib.DecisionTree.eval_node]
                cases hy : y j₀
                · simp only [Bool.cond_false]; rw [hct₀]
                  dsimp [gSub]; rw [Function.update_eq_self_iff.mpr hy.symm]
                · simp only [Bool.cond_true]; rw [hct₁]
                  dsimp [gSub]; rw [Function.update_eq_self_iff.mpr hy.symm]
              refine (PaperLib.DecisionTree.rankComplexity_le_rank hcomp_gi).trans_eq ?_
              rw [Cslib.DecisionTree.rank_node, hrt₀, hrt₁]
            let gBranch (b : Bool) : (i : ι) → (κ i → Bool) → Bool :=
              fun i ↦ if h : i = i₀ then h ▸ gSub b else g i
            have hgBranch : ∀ b i, ¬ Function.IsConst (gBranch b i) := fun b i ↦ by
              rcases eq_or_ne i i₀ with rfl | hne
              · cases b <;> simpa [gBranch]
              · simpa [gBranch, hne] using hg i
            let plan (b : Bool) : (Σ i, κ i) → Bool ⊕ (Σ i, κ i) :=
              fun q ↦ if q = ⟨i₀, j₀⟩ then Sum.inl b else Sum.inr q
            have hcompB : ∀ b : Bool,
                (pullbackTree (plan b) (cond b Q₁ Q₀)).Computes (blockComp f (gBranch b)) :=
              fun b z ↦ by
                rw [eval_pullbackTree_planInput]
                set y := planInput (plan b) z
                have hy_root : y ⟨i₀, j₀⟩ = b := by simp [y, plan]
                have hQ_y := hQ y
                rw [Cslib.DecisionTree.eval_node, hy_root] at hQ_y
                have hval : (cond b Q₁ Q₀).eval y = blockComp f g y := by
                  cases b <;> simpa using hQ_y
                rw [hval, blockComp_eq, blockComp_eq]; congr 1; ext i
                rcases eq_or_ne i i₀ with rfl | hne
                · simp only [gBranch, ↓reduceDIte, gSub]; congr 1; ext j
                  rcases eq_or_ne j j₀ with rfl | hjne
                  · simp [y, plan]
                  · have hq_ne : (⟨i, j⟩ : Σ k, κ k) ≠ ⟨i, j₀⟩ :=
                      fun he ↦ hjne (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
                    simp [y, plan, hq_ne, hjne]
                · simp only [gBranch, dite_eq_right hne]; congr 1; ext j
                  have hq_ne : (⟨i, j⟩ : Σ k, κ k) ≠ ⟨i₀, j₀⟩ :=
                    fun he ↦ hne (Sigma.mk.inj_iff.mp he).1
                  simp [y, plan, hq_ne]
            have ihB : ∀ b : Bool,
                wDepth f (Function.update w i₀ (dtRank (gSub b) - 1)) + 1 ≤
                  (cond b Q₁ Q₀).rank := fun b ↦ by
              have hK' : (pullbackTree (plan b) (cond b Q₁ Q₀)).nodeCount < K := by
                refine (nodeCount_pullbackTree_le (plan b) (cond b Q₁ Q₀)).trans_lt ?_
                simp only [Cslib.DecisionTree.nodeCount_node] at hK
                cases b <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega
              have ih' := (ih_K _ hK' (hgBranch b) (pullbackTree (plan b) (cond b Q₁ Q₀))
                (hcompB b) rfl).trans (rank_pullbackTree_le (plan b) (cond b Q₁ Q₀))
              have hw_eq : (fun i ↦ dtRank (gBranch b i) - 1) =
                  Function.update w i₀ (dtRank (gSub b) - 1) := by
                ext i; rcases eq_or_ne i i₀ with rfl | hne <;> simp [gBranch, w, *]
              rwa [hw_eq] at ih'
            by_cases h3b : dtRank (g i₀) ≤ max r₀ r₁
            · by_cases h10 : r₁ ≤ r₀
              · have hr0_ge : dtRank (g i₀) ≤ r₀ := h3b.trans_eq (max_eq_left h10)
                have hmono : wDepth f w ≤ wDepth f (Function.update w i₀ (r₀ - 1)) := by
                  refine PaperLib.DecisionTree.weightedComplexity_mono f fun i ↦ ?_
                  rcases eq_or_ne i i₀ with rfl | hne <;> [(simp [w]; omega); simp [hne]]
                exact (Nat.add_le_add_right hmono 1).trans
                  ((ihB false).trans (Cslib.DecisionTree.rank_left_le_rank_node _ Q₀ Q₁))
              · have hr1_ge : dtRank (g i₀) ≤ r₁ :=
                  h3b.trans_eq (max_eq_right (Nat.le_of_not_le h10))
                have hmono : wDepth f w ≤ wDepth f (Function.update w i₀ (r₁ - 1)) := by
                  refine PaperLib.DecisionTree.weightedComplexity_mono f fun i ↦ ?_
                  rcases eq_or_ne i i₀ with rfl | hne <;> [(simp [w]; omega); simp [hne]]
                exact (Nat.add_le_add_right hmono 1).trans
                  ((ihB true).trans (Cslib.DecisionTree.rank_right_le_rank_node _ Q₀ Q₁))
            · have hreq : r₀ = r₁ := by
                by_contra hne
                rw [ite_eq_right hne] at hr_i₀_le
                exact h3b hr_i₀_le
              rw [ite_eq_left hreq] at hr_i₀_le
              have hr0_eq : r₀ = dtRank (g i₀) - 1 := by
                have : max r₀ r₁ = r₀ := by rw [hreq, max_self]
                omega
              have hr_ge2 : 2 ≤ dtRank (g i₀) := by omega
              let wSub := Function.update w i₀ (r₀ - 1)
              have ih0 := ihB false
              have ih1 := ihB true
              rw [Bool.cond_false] at ih0
              have hreq' : dtRank (gSub false) = dtRank (gSub true) := hreq
              rw [Bool.cond_true, ← hreq'] at ih1
              change wDepth f wSub + 1 ≤ Q₀.rank at ih0
              change wDepth f wSub + 1 ≤ Q₁.rank at ih1
              have hw_step : w = Function.update wSub i₀ (wSub i₀ + 1) := by
                ext i
                rcases eq_or_ne i i₀ with rfl | hne
                · simp only [wSub, Function.update_self, w]
                  omega
                · simp [wSub, hne]
              have hfact := wDepth_update_succ_le f wSub i₀
              rw [← hw_step] at hfact
              have hmin := PaperLib.DecisionTree.one_add_min_rank_le_rank_node ⟨i₀, j₀⟩ Q₀ Q₁
              change wDepth f w + 1 ≤ _
              rcases le_total Q₀.rank Q₁.rank with hQle | hQle
              · rw [min_eq_left hQle] at hmin; omega
              · rw [min_eq_right hQle] at hmin; omega

private lemma wDepth_le_wDepth_pred_add_card {n : ℕ} (f : BooleanFunction n) (r : Fin n → ℕ)
    (hr : ∀ i, 1 ≤ r i) :
    wDepth f r ≤ wDepth f (fun i ↦ r i - 1) + n := by
  have hstep : ∀ (S : Finset (Fin n)),
      wDepth f (fun i ↦ if i ∈ S then r i else r i - 1) ≤
        wDepth f (fun i ↦ r i - 1) + S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      let wS : Fin n → ℕ := fun i ↦ if i ∈ S then r i else r i - 1
      have hupd : (fun i ↦ if i ∈ insert j S then r i else r i - 1) =
          Function.update wS j (wS j + 1) := by
        ext i
        rcases eq_or_ne i j with rfl | hne
        · have := hr i
          simp only [Finset.mem_insert_self, ↓reduceIte, Function.update_self, wS, ite_eq_right hj]
          omega
        · simp [Finset.mem_insert, hne, wS]
      rw [hupd, Finset.card_insert_of_notMem hj]
      have hf := wDepth_update_succ_le f wS j
      change wDepth f wS ≤ _ at ih
      omega
  simpa using hstep Finset.univ

/-- **Theorem 6.5**:
For non-constant Boolean functions `g_1, …, g_n` (`r_i = Rank(g_i)`) and non-constant `n`-variate
Boolean function `f`,
`Rank(f ∘ (g_1, …, g_n)) ≥ Depth_w(f, [r_1 - 1, …, r_n - 1]) + 1` and
`Depth_w(f, [r_1 - 1, …, r_n - 1]) + 1 ≥ Depth_w(f, [r_1, …, r_n]) - (n - 1)`. -/
theorem thm_compose_rank_lb {n : ℕ} {m : Fin n → ℕ} {f : BooleanFunction n}
    (hf : ¬ Function.IsConst f) {g : (i : Fin n) → BooleanFunction (m i)}
    (hg : ∀ i, ¬ Function.IsConst (g i)) :
    wDepth f (fun i ↦ dtRank (g i) - 1) + 1 ≤ dtRank (hcomp f g) ∧
      wDepth f (fun i ↦ dtRank (g i)) - (n - 1) ≤
        wDepth f (fun i ↦ dtRank (g i) - 1) + 1 := by
  have hn_pos : 1 ≤ n := by
    by_contra hn0
    obtain rfl : n = 0 := by omega
    exact hf fun x y ↦ congrArg f (Subsingleton.elim x y)
  have hr_pos : ∀ i, 1 ≤ dtRank (g i) := fun i ↦
    Nat.one_le_iff_ne_zero.mpr fun h0 ↦
      hg i (PaperLib.DecisionTree.rankComplexity_eq_zero_iff_isConst.mp h0)
  refine ⟨?_, ?_⟩
  · rw [dtRank_hcomp_eq_blockComp]
    obtain ⟨Q, _, hQ, hrQ⟩ :=
      PaperLib.DecisionTree.exists_isReduced_computes_rankComplexity (blockComp f g)
    have hrQ' : Q.rank = dtRank (blockComp f g) := hrQ
    rw [← hrQ']
    exact wDepth_pred_add_one_le_rank_blockComp n (Fintype.card_fin n) hf hg Q hQ
  · have hstep := wDepth_le_wDepth_pred_add_card f (fun i ↦ dtRank (g i)) hr_pos
    omega

/-- **Theorem 6.6**:
For non-constant Boolean functions `f : BooleanFunction n` and `g : BooleanFunction m`,
`Depth(f) * (Rank(g) - 1) + 1 ≤ Rank(f ∘ g) ≤ Depth(f) * Rank(g)`. -/
theorem thm_compose_rank_bounds {n m : ℕ} {f : BooleanFunction n} {g : BooleanFunction m}
    (hf : ¬ Function.IsConst f) (hg : ¬ Function.IsConst g) :
    dtDepth f * (dtRank g - 1) + 1 ≤ dtRank (comp f g) ∧
      dtRank (comp f g) ≤ dtDepth f * dtRank g := by
  rw [dtRank_comp_eq_blockComp, ← dtRank_hcomp_eq_blockComp]
  refine ⟨?_, ?_⟩
  · have hlb := (thm_compose_rank_lb hf (g := fun _ : Fin n ↦ g) (fun _ ↦ hg)).1
    have hwc : wDepth f (fun _ : Fin n ↦ dtRank g - 1) = dtDepth f * (dtRank g - 1) :=
      PaperLib.DecisionTree.weightedComplexity_const f (dtRank g - 1)
    rwa [hwc] at hlb
  · exact (thm_compose_rank_ub f (fun _ : Fin n ↦ g)).trans_eq
      (PaperLib.DecisionTree.weightedComplexity_const f (dtRank g))

/-- Tightness of both inequalities in Theorem 6.6 (`AND_n ∘ Parity_m` for the lower bound and
`Tribes_n`, `Tribes^d_n` for the upper bound). -/
theorem thm_compose_rank_bounds_tight {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hn2 : 2 ≤ n) :
    dtRank (comp (andFn n) (parityFn m)) =
        dtDepth (andFn n) * (dtRank (parityFn m) - 1) + 1 ∧
      dtRank (tribesSq n) = dtDepth (orFn n) * dtRank (andFn n) ∧
      dtRank (dualTribesSq n) = dtDepth (andFn n) * dtRank (orFn n) := by
  have hand := tab_and hn
  have hor := tab_or hn
  have hpar := tab_parity hm
  have htribes := (thm_rank_tribes hn).1 hn2
  have hap := (thm_rank_tribes hn).2 hm
  exact ⟨by rw [hap, hand.1, hpar.2.2.2.2.2],
    by rw [htribes.1, hor.1, hand.2.2.2.2.2, Nat.mul_one],
    by rw [htribes.2, hand.1, hor.2.2.2.2.2, Nat.mul_one]⟩

/-- Non-exchangeability of `Depth` and `Rank` in Theorem 6.6 (`submission.tex:1080`): for `n ≥ 2`,
`f = AND_n` and `g = Parity_n` satisfy `Rank(f) Depth(g) < Rank(f ∘ g)` and
`Rank(g ∘ f) < Rank(g) (Depth(f) - 1) + 1`. -/
theorem compose_rank_depth_not_exchangeable {n : ℕ} (hn : 2 ≤ n) :
    dtRank (andFn n) * dtDepth (parityFn n) < dtRank (comp (andFn n) (parityFn n)) ∧
      dtRank (comp (parityFn n) (andFn n)) <
        dtRank (parityFn n) * (dtDepth (andFn n) - 1) + 1 := by
  have hn1 : 1 ≤ n := by omega
  have hand := tab_and hn1
  have hpar := tab_parity hn1
  have hap := (thm_rank_tribes hn1).2 hn1
  have hpa_ub : dtRank (comp (parityFn n) (andFn n)) ≤ n := by
    have hnc_p : ¬ Function.IsConst (parityFn n) := fun hc ↦ by
      have h0 : dtDepth (parityFn n) = 0 := Cslib.DecisionTree.complexity_eq_zero_iff.mpr hc
      rw [hpar.1] at h0; omega
    have hnc_a : ¬ Function.IsConst (andFn n) := fun hc ↦ by
      have h0 : dtDepth (andFn n) = 0 := Cslib.DecisionTree.complexity_eq_zero_iff.mpr hc
      rw [hand.1] at h0; omega
    have hub := (thm_compose_rank_bounds hnc_p hnc_a).2
    rw [hpar.1, hand.2.2.2.2.2, Nat.mul_one] at hub
    exact hub
  have hgt : n < n * (n - 1) + 1 := by
    have hmul : n * 1 ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
    omega
  refine ⟨?_, ?_⟩
  · rw [hand.2.2.2.2.2, hpar.1, hap, Nat.one_mul]
    exact hgt
  · rw [hpar.2.2.2.2.2, hand.1]
    exact hpa_ub.trans_lt hgt

/-- **Corollary 6.7** (`submission.tex:1083-1086`):
For non-constant `g_1, …, g_n` (`r_i = Rank(g_i)`) and non-constant symmetric `f`,
`(∑_i r_i) - (n - 1) ≤ Rank(f ∘ (g_1, …, g_n)) ≤ ∑_i r_i`. -/
theorem cor_symm_compose_rank_bounds {n : ℕ} {m : Fin n → ℕ} {f : BooleanFunction n}
    (hf_symm : IsSymmetric f) (hf_nc : ¬ Function.IsConst f)
    {g : (i : Fin n) → BooleanFunction (m i)} (hg : ∀ i, ¬ Function.IsConst (g i)) :
    (∑ i : Fin n, dtRank (g i)) - (n - 1) ≤ dtRank (hcomp f g) ∧
      dtRank (hcomp f g) ≤ ∑ i : Fin n, dtRank (g i) := by
  have hw := (prop_symm_evasive hf_symm hf_nc).2 (fun i ↦ dtRank (g i))
  have hlb := thm_compose_rank_lb hf_nc hg
  have hub := thm_compose_rank_ub f g
  rw [hw] at hlb hub
  exact ⟨hlb.2.trans hlb.1, hub⟩

/-- Iterated composition preserves non-constancy (`k ≥ 1`) and satisfies
`Depth(f^{⊗ k}) = Depth(f)^k`. -/
theorem not_isConst_and_dtDepth_iterComp {n : ℕ} {f : BooleanFunction n}
    (hf : ¬ Function.IsConst f) {k : ℕ} (hk : 1 ≤ k) :
    ¬ Function.IsConst (iterComp f k) ∧ dtDepth (iterComp f k) = (dtDepth f) ^ k := by
  have hd_pos : 1 ≤ dtDepth f :=
    Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hf (Cslib.DecisionTree.complexity_eq_zero_iff.mp h0)
  have hdepth : ∀ m ≥ 1, dtDepth (iterComp f m) = (dtDepth f) ^ m := by
    intro m hm
    induction m with
    | zero => simp at hm
    | succ m ihm =>
      cases m with
      | zero => simp [pow_one]
      | succ m' =>
        rw [dtDepth_iterComp_succ, prop_depth_compose, ihm (by omega), ← pow_succ']
  have hd_eq := hdepth k hk
  refine ⟨fun hc ↦ ?_, hd_eq⟩
  have h0 : dtDepth (iterComp f k) = 0 := Cslib.DecisionTree.complexity_eq_zero_iff.mpr hc
  rw [hd_eq] at h0
  have : 1 ≤ (dtDepth f) ^ k := Nat.one_le_pow k (dtDepth f) hd_pos
  omega

/-- **Corollary 6.8**:
For `k ≥ 1` and non-constant `f : BooleanFunction n`,
`Depth(f)^{k - 1} * (Rank(f) - 1) + 1 ≤ Rank(f^{⊗ k}) ≤ Depth(f)^{k - 1} * Rank(f)`. -/
theorem corr_iterated_rank {n : ℕ} {f : BooleanFunction n} (hf : ¬ Function.IsConst f)
    {k : ℕ} (hk : 1 ≤ k) :
    (dtDepth f) ^ (k - 1) * (dtRank f - 1) + 1 ≤ dtRank (iterComp f k) ∧
      dtRank (iterComp f k) ≤ (dtDepth f) ^ (k - 1) * dtRank f := by
  induction k with
  | zero => simp at hk
  | succ m ih =>
    cases m with
    | zero =>
      have hr_pos : 1 ≤ dtRank f :=
        Nat.one_le_iff_ne_zero.mpr fun h0 ↦
          hf (PaperLib.DecisionTree.rankComplexity_eq_zero_iff_isConst.mp h0)
      change (dtDepth f) ^ 0 * (dtRank f - 1) + 1 ≤ dtRank (iterComp f 1) ∧
        dtRank (iterComp f 1) ≤ (dtDepth f) ^ 0 * dtRank f
      rw [pow_zero, Nat.one_mul, dtRank_iterComp_one]
      omega
    | succ m' =>
      obtain ⟨ih_lb, ih_ub⟩ := ih (by omega)
      simp only [Nat.add_sub_cancel] at ih_lb ih_ub ⊢
      have hnc_m := (not_isConst_and_dtDepth_iterComp hf (k := m' + 1) (by omega)).1
      obtain ⟨hb_lb, hb_ub⟩ := thm_compose_rank_bounds hf hnc_m
      rw [dtRank_iterComp_succ]
      have hsub_le : (dtDepth f) ^ m' * (dtRank f - 1) ≤ dtRank (iterComp f (m' + 1)) - 1 := by
        omega
      refine ⟨?_, ?_⟩
      · calc (dtDepth f) ^ (m' + 1) * (dtRank f - 1) + 1
            = dtDepth f * ((dtDepth f) ^ m' * (dtRank f - 1)) + 1 := by rw [pow_succ', mul_assoc]
          _ ≤ dtDepth f * (dtRank (iterComp f (m' + 1)) - 1) + 1 :=
              Nat.add_le_add_right (Nat.mul_le_mul_left _ hsub_le) 1
          _ ≤ dtRank (comp f (iterComp f (m' + 1))) := hb_lb
      · calc dtRank (comp f (iterComp f (m' + 1)))
            ≤ dtDepth f * dtRank (iterComp f (m' + 1)) := hb_ub
          _ ≤ dtDepth f * ((dtDepth f) ^ m' * dtRank f) := Nat.mul_le_mul_left _ ih_ub
          _ = (dtDepth f) ^ (m' + 1) * dtRank f := by rw [pow_succ', mul_assoc]

end Papers.arxiv_2209_12877
