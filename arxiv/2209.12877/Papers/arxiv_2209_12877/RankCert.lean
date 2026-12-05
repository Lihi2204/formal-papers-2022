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

public import Papers.arxiv_2209_12877.RankSparsity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2: Relation between Decision Tree Rank and Certificate Complexity

Formalizes Section 5.2 (*Relation between Rank and Certificate Complexity*, except Lemma 5.10 which
uses Section 7's iterated composition bounds and is proved in `ConjDecisionTrees.lean`) of Yogesh
Dahiya and Meena Mahajan, *"On (Simple) Decision Tree Rank"* (`arXiv:2209.12877`), under standard
Lean axioms:

* Proposition 5.3 (`prop_depth_cert`): `C(f) ≤ Depth(f) ≤ C_0(f) C_1(f)` + tightness.
* Lemma 5.4 (`lem_rank_cert`, `lem_rank_cert_int`): `Rank(f) ≤ (C_0(f) - 1)(C_1(f) - 1) + 1` +
  tightness for `AND_n` and `OR_n`.
* Lemma 5.5 (`lem_minC_not_a_lb_for_rank`): `Rank(Maj_n ∨ Parity_n) < min {C_0, C_1}` for `n > 4`.
* Lemma 5.6 (`lem_avgC_not_a_lb_for_rank`): exact `C_avg` formulas and separations against `Rank`.
* Lemma 5.7 (`lem_mincert_rank`): `C_min(f) ≤ Rank(f)` + tightness for `OR_n`.
* Theorem 5.8 (`thm_rank_cert_bounds`):
  `C_min(f) ≤ Rank(f) ≤ (C_0 - 1)(C_1 - 1) + 1 ≤ (C - 1)² + 1`.
* Lemma 5.9 (`lem_symm_cert` + `lem_symm_cert_const_counterexample`): `C(f) = n - Gap_min(f)` and
  `n - C(f) + 1 ≤ Rank(f) ≤ C(f)` for non-constant symmetric `f` (tight for `Maj_{2k+1}`), plus
  counterexample showing `n - C(f) + 1 ≤ Rank(f)` fails for constant symmetric `f` (`n ≥ 1`).
-/

public section

open scoped BigOperators
open PaperLib Cslib Cslib.BitString Cslib.QueryComplexity

namespace Papers.arxiv_2209_12877

/-! ## Section 5.2: Relation between Rank and Certificate Complexity -/

/-- **Proposition 5.3** (, Blum–Impagliazzo / Hartmanis–Hemachandra /
Tardos): For every Boolean function `f : BooleanFunction n`,
`C(f) ≤ Depth(f) ≤ C_0(f) * C_1(f)`. -/
theorem prop_depth_cert {n : ℕ} (f : BooleanFunction n) :
    cert f ≤ dtDepth f ∧ dtDepth f ≤ certZero f * certOne f :=
  ⟨Cslib.DecisionTree.certificateComplexity_le_complexity f,
    Cslib.DecisionTree.complexity_le_certificateComplexityFor_mul f⟩

/-- Tightness of Proposition 5.3: `C(OR_n) = Depth(OR_n)` and `C(AND_n) = Depth(AND_n)` (`1 ≤ n`),
and `Depth(Tribes^d_{n, m}) = C_0(Tribes^d_{n, m}) * C_1(Tribes^d_{n, m}) = m * n` (`n, m ≥ 1`). -/
theorem prop_depth_cert_tight {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    cert (orFn n) = dtDepth (orFn n) ∧
      cert (andFn n) = dtDepth (andFn n) ∧
      certZero (dualTribes n m) = m ∧
      certOne (dualTribes n m) = n ∧
      dtDepth (dualTribes n m) = certZero (dualTribes n m) * certOne (dualTribes n m) := by
  have hor := tab_or hn
  have hand := tab_and hn
  have hcz : certZero (dualTribes n m) = m := by
    refine le_antisymm (Finset.sup_le fun x hx ↦ ?_) ?_
    · have hfalse : ¬ ∀ i : Fin n, ∃ j : Fin m, x (finProdFinEquiv (i, j)) = true := by
        rw [← dualTribes_eq_true_iff]
        simp [(Finset.mem_filter.mp hx).2]
      push Not at hfalse
      obtain ⟨i₀, hi₀⟩ := hfalse
      let S : Finset (Fin (n * m)) :=
        Finset.univ.map ⟨fun j : Fin m ↦ finProdFinEquiv (i₀, j),
          fun j₁ j₂ he ↦ (Prod.mk.inj (finProdFinEquiv.injective he)).2⟩
      refine (certificateComplexityAt_le (S := S) fun y hy ↦ ?_).trans_eq ?_
      · rw [(Finset.mem_filter.mp hx).2, ← Bool.not_eq_true, dualTribes_eq_true_iff]
        push Not
        refine ⟨i₀, fun j ↦ ?_⟩
        have hmem : finProdFinEquiv (i₀, j) ∈ S := Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
        rw [hy _ hmem]
        exact hi₀ j
      · simp [S]
    · let x₀ : BitString (n * m) := fun k ↦ decide ((finProdFinEquiv.symm k).1 ≠ ⟨0, hn⟩)
      have hx₀ : dualTribes n m x₀ = false := by
        rw [← Bool.not_eq_true, dualTribes_eq_true_iff]
        push Not
        exact ⟨⟨0, hn⟩, fun j ↦ by
          simp only [x₀, finProdFinEquiv.symm_apply_apply, ne_self_iff_false, decide_false]
          decide⟩
      let S : Finset (Fin (n * m)) :=
        Finset.univ.map ⟨fun j : Fin m ↦ finProdFinEquiv (⟨0, hn⟩, j),
          fun j₁ j₂ he ↦ (Prod.mk.inj (finProdFinEquiv.injective he)).2⟩
      have hsens : S.card ≤ sensitivityAt (dualTribes n m) x₀ := by
        refine card_le_sensitivityAt fun k hk ↦ ?_
        rcases Finset.mem_map.mp hk with ⟨j, _, rfl⟩
        unfold IsSensitiveCoord
        rw [hx₀]
        have htrue : dualTribes n m
            (Function.update x₀ (finProdFinEquiv (⟨0, hn⟩, j))
              (!x₀ (finProdFinEquiv (⟨0, hn⟩, j)))) = true := by
          rw [dualTribes_eq_true_iff]
          intro i
          by_cases hi : i = ⟨0, hn⟩
          · subst hi
            exact ⟨j, by
              simp only [Function.update_self, x₀, finProdFinEquiv.symm_apply_apply,
                ne_self_iff_false, decide_false, Bool.not_false]⟩
          · refine ⟨⟨0, hm⟩, ?_⟩
            have hne_k : finProdFinEquiv (i, ⟨0, hm⟩) ≠ finProdFinEquiv (⟨0, hn⟩, j) :=
              fun he ↦ hi (Prod.mk.inj (finProdFinEquiv.injective he)).1
            simp only [Function.update_of_ne hne_k, x₀, finProdFinEquiv.symm_apply_apply, ne_eq,
              hi, not_false_eq_true, decide_true]
        change dualTribes n m
          (Function.update x₀ (finProdFinEquiv (⟨0, hn⟩, j))
            (!x₀ (finProdFinEquiv (⟨0, hn⟩, j)))) ≠ false
        rw [htrue]
        decide
      have hcard : S.card = m := by simp [S]
      exact (hcard ▸ hsens).trans ((sensitivityAt_le_blockSensitivityAt _ x₀).trans
        ((blockSensitivityAt_le_certificateComplexityAt _ x₀).trans
          (certificateComplexityAt_le_certificateComplexityFor hx₀)))
  have hco : certOne (dualTribes n m) = n := by
    refine le_antisymm (Finset.sup_le fun x hx ↦ ?_) ?_
    · have htrue := (dualTribes_eq_true_iff).mp (Finset.mem_filter.mp hx).2
      choose f hf using htrue
      let S : Finset (Fin (n * m)) :=
        Finset.univ.map ⟨fun i : Fin n ↦ finProdFinEquiv (i, f i),
          fun i₁ i₂ he ↦ (Prod.mk.inj (finProdFinEquiv.injective he)).1⟩
      refine (certificateComplexityAt_le (S := S) fun y hy ↦ ?_).trans_eq (by simp [S])
      rw [(Finset.mem_filter.mp hx).2, dualTribes_eq_true_iff]
      intro i
      refine ⟨f i, ?_⟩
      rw [hy (finProdFinEquiv (i, f i)) (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)]
      exact hf i
    · let x₁ : BitString (n * m) := fun k ↦ decide ((finProdFinEquiv.symm k).2 = ⟨0, hm⟩)
      have hx₁ : dualTribes n m x₁ = true :=
        (dualTribes_eq_true_iff).mpr fun i ↦ ⟨⟨0, hm⟩, by
          simp only [x₁, finProdFinEquiv.symm_apply_apply, decide_true]⟩
      let S : Finset (Fin (n * m)) :=
        Finset.univ.map ⟨fun i : Fin n ↦ finProdFinEquiv (i, ⟨0, hm⟩),
          fun i₁ i₂ he ↦ (Prod.mk.inj (finProdFinEquiv.injective he)).1⟩
      have hsens : S.card ≤ sensitivityAt (dualTribes n m) x₁ := by
        refine card_le_sensitivityAt fun k hk ↦ ?_
        rcases Finset.mem_map.mp hk with ⟨i, _, rfl⟩
        unfold IsSensitiveCoord
        rw [hx₁]
        have hfalse : dualTribes n m
            (Function.update x₁ (finProdFinEquiv (i, ⟨0, hm⟩))
              (!x₁ (finProdFinEquiv (i, ⟨0, hm⟩)))) = false := by
          rw [← Bool.not_eq_true, dualTribes_eq_true_iff]
          push Not
          refine ⟨i, fun j ↦ ?_⟩
          by_cases hj : j = ⟨0, hm⟩
          · subst hj
            simp only [Function.update_self, x₁, finProdFinEquiv.symm_apply_apply, decide_true,
              Bool.not_true]
            decide
          · have hne_k : finProdFinEquiv (i, j) ≠ finProdFinEquiv (i, ⟨0, hm⟩) :=
              fun he ↦ hj (Prod.mk.inj (finProdFinEquiv.injective he)).2
            simp only [Function.update_of_ne hne_k, x₁, finProdFinEquiv.symm_apply_apply, hj,
              decide_false]
            decide
        change dualTribes n m
          (Function.update x₁ (finProdFinEquiv (i, ⟨0, hm⟩))
            (!x₁ (finProdFinEquiv (i, ⟨0, hm⟩)))) ≠ true
        rw [hfalse]
        decide
      have hcard : S.card = n := by simp [S]
      exact (hcard ▸ hsens).trans ((sensitivityAt_le_blockSensitivityAt _ x₁).trans
        ((blockSensitivityAt_le_certificateComplexityAt _ x₁).trans
          (certificateComplexityAt_le_certificateComplexityFor hx₁)))
  have hd : dtDepth (dualTribes n m) = m * n := by
    refine le_antisymm ?_ ?_
    · exact (Cslib.DecisionTree.complexity_le_certificateComplexityFor_mul _).trans_eq
        (by change certZero (dualTribes n m) * certOne (dualTribes n m) = m * n; rw [hcz, hco])
    · suffices hev : ∀ (t : Cslib.DecisionTree (Fin (n * m)) Bool),
          t.Computes (dualTribes n m) → n * m ≤ t.depth by
        obtain ⟨t, ht, hdt⟩ :=
          Cslib.DecisionTree.exists_computes_depth_eq_complexity (dualTribes n m)
        have := hev t ht
        have hdt' : t.depth = dtDepth (dualTribes n m) := hdt
        rw [← hdt', Nat.mul_comm]
        exact this
      intro t ht
      have hinv : ∀ (u : Cslib.DecisionTree (Fin (n * m)) Bool) (S : Finset (Fin (n * m)))
          (a : BitString (n * m)),
          (∀ x : BitString (n * m), (∀ k ∉ S, x k = a k) → u.eval x = dualTribes n m x) →
          (∀ i : Fin n,
            ((Finset.univ.filter fun j : Fin m ↦ finProdFinEquiv (i, j) ∈ S).Nonempty ∧
              ∀ j : Fin m, finProdFinEquiv (i, j) ∉ S → a (finProdFinEquiv (i, j)) = false) ∨
            ((Finset.univ.filter fun j : Fin m ↦ finProdFinEquiv (i, j) ∈ S) = ∅ ∧
              ∃ j : Fin m, a (finProdFinEquiv (i, j)) = true)) →
          S.card ≤ u.depth := by
        intro u
        induction u with
        | leaf b =>
          intro S a hu hrows
          rcases S.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
          · simp
          · exfalso
            let i₀ := (finProdFinEquiv.symm k₀).1
            let xTrue : BitString (n * m) := fun k ↦ if k ∈ S then true else a k
            let xFalse : BitString (n * m) :=
              fun k ↦ if k ∈ S then decide ((finProdFinEquiv.symm k).1 ≠ i₀) else a k
            have ht1 : dualTribes n m xTrue = true := by
              rw [dualTribes_eq_true_iff]
              intro i
              rcases hrows i with ⟨⟨j, hj⟩, _⟩ | ⟨_, ⟨j, hj⟩⟩
              · have hmem := (Finset.mem_filter.mp hj).2
                exact ⟨j, by simp [xTrue, hmem]⟩
              · by_cases hmem : finProdFinEquiv (i, j) ∈ S
                · exact ⟨j, by simp [xTrue, hmem]⟩
                · exact ⟨j, by simp [xTrue, hmem, hj]⟩
            have ht0 : dualTribes n m xFalse = false := by
              rw [← Bool.not_eq_true, dualTribes_eq_true_iff]
              push Not
              refine ⟨i₀, fun j ↦ ?_⟩
              rcases hrows i₀ with ⟨_, hall0⟩ | ⟨hemp_i₀, _⟩
              · by_cases hmem : finProdFinEquiv (i₀, j) ∈ S
                · simp only [xFalse, hmem, ↓reduceIte, finProdFinEquiv.symm_apply_apply,
                    ne_self_iff_false, decide_false]
                  decide
                · simp [xFalse, hmem, hall0 j hmem]
              · exfalso
                have hmem_f : (finProdFinEquiv.symm k₀).2 ∈
                    Finset.univ.filter (fun j' : Fin m ↦ finProdFinEquiv (i₀, j') ∈ S) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    dsimp only [i₀]; rwa [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]⟩
                exact Finset.notMem_empty _ (hemp_i₀ ▸ hmem_f)
            have hb1 := (hu xTrue fun k hk ↦ by simp [xTrue, hk]).trans ht1
            have hb0 := (hu xFalse fun k hk ↦ by simp [xFalse, hk]).trans ht0
            rw [Cslib.DecisionTree.eval_leaf] at hb1 hb0
            exact Bool.false_ne_true (hb0.symm.trans hb1)
        | node k l r ihl ihr =>
          intro S a hu hrows
          rw [Cslib.DecisionTree.depth_node]
          by_cases hkS : k ∈ S
          · let i₀ := (finProdFinEquiv.symm k).1
            let j₀ := (finProdFinEquiv.symm k).2
            have hk_eq : finProdFinEquiv (i₀, j₀) = k := finProdFinEquiv.apply_symm_apply k
            let rowFree := Finset.univ.filter fun j : Fin m ↦ finProdFinEquiv (i₀, j) ∈ S.erase k
            have hcard_S : (S.erase k).card + 1 = S.card := Finset.card_erase_add_one hkS
            by_cases hrf : rowFree.Nonempty
            · have hl_le := ihl (S.erase k) (Function.update a k false)
                (fun x hx ↦ by
                  have hxk : x k = false := by simpa using hx k (Finset.notMem_erase k S)
                  have hx_a : ∀ q ∉ S, x q = a q := fun q hq ↦ by
                    have hqk : q ≠ k := fun he ↦ hq (he ▸ hkS)
                    simpa [Function.update_of_ne hqk] using
                      hx q (fun hm ↦ hq (Finset.mem_of_mem_erase hm))
                  have := hu x hx_a
                  rwa [Cslib.DecisionTree.eval_node, hxk, Bool.cond_false] at this)
                (fun i ↦ by
                  rcases eq_or_ne i i₀ with rfl | hne
                  · refine Or.inl ⟨hrf, fun j hj_not ↦ ?_⟩
                    rcases hrows i₀ with ⟨_, hall0⟩ | ⟨hemp_i, _⟩
                    · rcases eq_or_ne (finProdFinEquiv (i₀, j)) k with heq_k | hne_k
                      · rw [heq_k, Function.update_self]
                      · have hjS : finProdFinEquiv (i₀, j) ∉ S :=
                          fun hs ↦ hj_not (Finset.mem_erase.mpr ⟨hne_k, hs⟩)
                        rw [Function.update_of_ne hne_k]
                        exact hall0 j hjS
                    · exfalso
                      have : j₀ ∈ Finset.univ.filter (fun j' ↦ finProdFinEquiv (i₀, j') ∈ S) :=
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_eq.symm ▸ hkS⟩
                      exact Finset.notMem_empty _ (hemp_i ▸ this)
                  · have hne_k_of : ∀ j : Fin m, finProdFinEquiv (i, j) ≠ k := fun j he ↦
                      hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hk_eq.symm))).1
                    have hsame : (Finset.univ.filter fun j : Fin m ↦
                        finProdFinEquiv (i, j) ∈ S.erase k) =
                        Finset.univ.filter fun j : Fin m ↦ finProdFinEquiv (i, j) ∈ S := by
                      ext j
                      simp [Finset.mem_erase, hne_k_of j]
                    rcases hrows i with ⟨hne_r, hall0⟩ | ⟨hemp_r, ⟨j, hj1⟩⟩
                    · refine Or.inl ⟨hsame.symm ▸ hne_r, fun j hj_not ↦ ?_⟩
                      have hjS : finProdFinEquiv (i, j) ∉ S :=
                        fun hs ↦ hj_not (Finset.mem_erase.mpr ⟨hne_k_of j, hs⟩)
                      rw [Function.update_of_ne (hne_k_of j)]
                      exact hall0 j hjS
                    · refine Or.inr ⟨hsame.symm ▸ hemp_r, j, ?_⟩
                      rw [Function.update_of_ne (hne_k_of j)]
                      exact hj1)
              omega
            · rw [Finset.not_nonempty_iff_eq_empty] at hrf
              have hr_le := ihr (S.erase k) (Function.update a k true)
                (fun x hx ↦ by
                  have hxk : x k = true := by simpa using hx k (Finset.notMem_erase k S)
                  have hx_a : ∀ q ∉ S, x q = a q := fun q hq ↦ by
                    have hqk : q ≠ k := fun he ↦ hq (he ▸ hkS)
                    simpa [Function.update_of_ne hqk] using
                      hx q (fun hm ↦ hq (Finset.mem_of_mem_erase hm))
                  have := hu x hx_a
                  rwa [Cslib.DecisionTree.eval_node, hxk, Bool.cond_true] at this)
                (fun i ↦ by
                  rcases eq_or_ne i i₀ with rfl | hne
                  · exact Or.inr ⟨hrf, j₀, by rw [hk_eq, Function.update_self]⟩
                  · have hne_k_of : ∀ j : Fin m, finProdFinEquiv (i, j) ≠ k := fun j he ↦
                      hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hk_eq.symm))).1
                    have hsame : (Finset.univ.filter fun j : Fin m ↦
                        finProdFinEquiv (i, j) ∈ S.erase k) =
                        Finset.univ.filter fun j : Fin m ↦ finProdFinEquiv (i, j) ∈ S := by
                      ext j
                      simp [Finset.mem_erase, hne_k_of j]
                    rcases hrows i with ⟨hne_r, hall0⟩ | ⟨hemp_r, ⟨j, hj1⟩⟩
                    · refine Or.inl ⟨hsame.symm ▸ hne_r, fun j hj_not ↦ ?_⟩
                      have hjS : finProdFinEquiv (i, j) ∉ S :=
                        fun hs ↦ hj_not (Finset.mem_erase.mpr ⟨hne_k_of j, hs⟩)
                      rw [Function.update_of_ne (hne_k_of j)]
                      exact hall0 j hjS
                    · refine Or.inr ⟨hsame.symm ▸ hemp_r, j, ?_⟩
                      rw [Function.update_of_ne (hne_k_of j)]
                      exact hj1)
              omega
          · cases hak : a k
            · have := ihl S a (fun x hx ↦ by
                have := hu x hx
                rwa [Cslib.DecisionTree.eval_node, hx k hkS, hak, Bool.cond_false] at this) hrows
              omega
            · have := ihr S a (fun x hx ↦ by
                have := hu x hx
                rwa [Cslib.DecisionTree.eval_node, hx k hkS, hak, Bool.cond_true] at this) hrows
              omega
      simpa using hinv t Finset.univ (fun _ ↦ false) (fun x _ ↦ ht x) fun i ↦
        Or.inl ⟨⟨⟨0, hm⟩, by simp⟩, fun _ h ↦ (h (Finset.mem_univ _)).elim⟩
  exact ⟨hor.2.2.2.1.trans hor.1.symm, hand.2.2.2.1.trans hand.1.symm, hcz, hco,
    by rw [hd, hcz, hco]⟩

/-! ### Lemma 5.4: Rank Upper Bound via One-Sided Certificate Complexity -/

private def depCoords {n : ℕ} (f : BooleanFunction n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ ∃ x : BitString n, f (Function.update x i (!x i)) ≠ f x

private lemma rank_le_one_of_certOne_le_one {n : ℕ} :
    ∀ (d : ℕ) (f : BooleanFunction n),
      (depCoords f).card ≤ d → certOne f ≤ 1 → dtRank f ≤ 1 := by
  intro d
  induction d with
  | zero =>
    intro f hd _
    have hconst : Function.IsConst f := by
      by_contra hnc
      unfold Function.IsConst at hnc
      push Not at hnc
      obtain ⟨x, y, hxy⟩ := hnc
      have hsens0 : ∀ z : BitString n, ∀ i : Fin n, f (Function.update z i (!z i)) = f z := by
        intro z i
        by_contra hne
        have hmem : i ∈ depCoords f := Finset.mem_filter.mpr ⟨Finset.mem_univ i, z, hne⟩
        have h0 : depCoords f = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
        exact Finset.notMem_empty i (h0 ▸ hmem)
      have hwalk : ∀ (k : ℕ) (z : BitString n),
          (Finset.univ.filter fun i ↦ z i ≠ y i).card = k → f z = f y := by
        intro k
        induction k with
        | zero =>
          intro z hk
          have heq : z = y := by
            ext i
            by_contra hne
            have hm : i ∈ Finset.univ.filter (fun j ↦ z j ≠ y j) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
            rw [Finset.card_eq_zero.mp hk] at hm
            exact Finset.notMem_empty i hm
          rw [heq]
        | succ k ihk =>
          intro z hk
          have hpos_c : 0 < (Finset.univ.filter fun i ↦ z i ≠ y i).card := by omega
          obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos_c
          have hne_i₀ : z i₀ ≠ y i₀ := (Finset.mem_filter.mp hi₀).2
          let z' := Function.update z i₀ (!z i₀)
          have hzy : z' i₀ = y i₀ := by
            dsimp [z']; rw [Function.update_self]
            revert hne_i₀
            cases z i₀ <;> cases y i₀ <;> decide
          have hfilt_eq : (Finset.univ.filter fun i ↦ z' i ≠ y i) =
              (Finset.univ.filter fun i ↦ z i ≠ y i).erase i₀ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            rcases eq_or_ne i i₀ with rfl | hne
            · simp [hzy]
            · simp [z', hne]
          have hcard' : (Finset.univ.filter fun i ↦ z' i ≠ y i).card = k := by
            rw [hfilt_eq]
            have := Finset.card_erase_add_one hi₀
            omega
          exact (hsens0 z i₀).symm.trans (ihk z' hcard')
      exact hxy (hwalk _ x rfl)
    have h0 : dtRank f = 0 := PaperLib.DecisionTree.rankComplexity_eq_zero_iff_isConst.mpr hconst
    omega
  | succ d ih =>
    intro f hd hco
    by_cases hnc : Function.IsConst f
    · have h0 : dtRank f = 0 := PaperLib.DecisionTree.rankComplexity_eq_zero_iff_isConst.mpr hnc
      omega
    · have hex1 : ∃ a : BitString n, f a = true := by
        by_contra! hall0
        exact hnc fun x y ↦ by simp [hall0 x, hall0 y]
      have hex0 : ∃ b : BitString n, f b = false := by
        by_contra! hall1
        exact hnc fun x y ↦ by
          have hx : f x = true := Bool.eq_true_of_not_eq_false (hall1 x)
          have hy : f y = true := Bool.eq_true_of_not_eq_false (hall1 y)
          rw [hx, hy]
      obtain ⟨a, ha⟩ := hex1
      obtain ⟨b, hb⟩ := hex0
      obtain ⟨S, hS, hScard⟩ := exists_isCertificate_card_eq f a
      have hSle1 : S.card ≤ 1 :=
        hScard.trans_le ((certificateComplexityAt_le_certificateComplexityFor ha).trans hco)
      have hSne : S.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        subst hemp
        have := hS b (fun _ h ↦ (Finset.notMem_empty _ h).elim)
        exact Bool.false_ne_true (hb.symm.trans (this.trans ha))
      obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hSle1 (Finset.one_le_card.mpr hSne))
      have hi₀_dep : i₀ ∈ depCoords f := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, b, ?_⟩
        have hbi : b i₀ = !a i₀ := by
          by_contra hbe
          have hba : b i₀ = a i₀ := by
            revert hbe
            cases b i₀ <;> cases a i₀ <;> decide
          have := hS b (fun j hj ↦ (Finset.mem_singleton.mp hj) ▸ hba)
          exact Bool.false_ne_true (hb.symm.trans (this.trans ha))
        have hupd : (!b i₀) = a i₀ := by rw [hbi, Bool.not_not]
        rw [hupd]
        have hf_upd : f (Function.update b i₀ (a i₀)) = true :=
          (hS (Function.update b i₀ (a i₀)) fun j hj ↦ by
            obtain rfl := Finset.mem_singleton.mp hj
            simp).trans ha
        rw [hf_upd, hb]
        decide
      let f' : BooleanFunction n := fun x ↦ f (({i₀} : Finset (Fin n)).piecewise (fun _ ↦ !a i₀) x)
      have hco' : certOne f' ≤ 1 :=
        (certificateComplexityFor_restrict_le {i₀} (fun _ ↦ !a i₀) true).trans hco
      have hdep_sub : depCoords f' ⊆ (depCoords f).erase i₀ := fun j hj ↦ by
        obtain ⟨_, x, hne⟩ := Finset.mem_filter.mp hj
        have hj_ne : j ≠ i₀ := by
          rintro rfl
          apply hne
          dsimp [f']
          congr 1; ext k
          by_cases hk : k = j <;> simp [Finset.piecewise, hk]
        refine Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          ({i₀} : Finset (Fin n)).piecewise (fun _ ↦ !a i₀) x, ?_⟩⟩
        have hpw : ({i₀} : Finset (Fin n)).piecewise (fun _ ↦ !a i₀)
            (Function.update x j (!x j)) =
            Function.update (({i₀} : Finset (Fin n)).piecewise (fun _ ↦ !a i₀) x) j
              (!(({i₀} : Finset (Fin n)).piecewise (fun _ ↦ !a i₀) x j)) := by
          ext k
          by_cases hkj : k = j
          · subst hkj; simp [Finset.piecewise, hj_ne]
          · by_cases hki : k = i₀
            · subst hki; simp [Finset.piecewise, hkj]
            · simp [Finset.piecewise, hkj, hki]
        rwa [← hpw]
      have hcard' : (depCoords f').card ≤ d := by
        have h1 := Finset.card_le_card hdep_sub
        have h2 := Finset.card_erase_add_one hi₀_dep
        omega
      have hrk' : dtRank f' ≤ 1 := ih f' hcard' hco'
      obtain ⟨t', _, hct', hrt'⟩ :=
        PaperLib.DecisionTree.exists_isReduced_computes_rankComplexity f'
      let T : Cslib.DecisionTree (Fin n) Bool :=
        if a i₀ = true then .node i₀ t' (.leaf true) else .node i₀ (.leaf true) t'
      have hT : T.Computes f := fun x ↦ by
        dsimp [T]
        have hpw_eq : ∀ (hnot : x i₀ = !a i₀),
            ({i₀} : Finset (Fin n)).piecewise (fun _ ↦ !a i₀) x = x := fun hnot ↦ by
          ext k
          by_cases hk : k = i₀
          · subst hk; simp [hnot]
          · simp [hk]
        by_cases hai : a i₀ = true
        · rw [ite_eq_left hai, Cslib.DecisionTree.eval_node]
          cases hxi : x i₀
          · simp only [Bool.cond_false]
            rw [hct' x]
            dsimp [f']
            rw [hpw_eq (by simp [hai, hxi])]
          · simp only [Bool.cond_true, Cslib.DecisionTree.eval_leaf]
            exact ((hS x fun j hj ↦ by
              obtain rfl := Finset.mem_singleton.mp hj
              rw [hxi, hai]).trans ha).symm
        · have hai0 : a i₀ = false := Bool.eq_false_iff.mpr hai
          rw [ite_eq_right hai, Cslib.DecisionTree.eval_node]
          cases hxi : x i₀
          · simp only [Bool.cond_false, Cslib.DecisionTree.eval_leaf]
            exact ((hS x fun j hj ↦ by
              obtain rfl := Finset.mem_singleton.mp hj
              rw [hxi, hai0]).trans ha).symm
          · simp only [Bool.cond_true]
            rw [hct' x]
            dsimp [f']
            rw [hpw_eq (by simp [hai0, hxi])]
      refine (PaperLib.DecisionTree.rankComplexity_le_rank hT).trans ?_
      dsimp [T]
      have hrt'_le : t'.rank ≤ 1 := hrt'.trans_le hrk'
      split_ifs <;>
        (rw [Cslib.DecisionTree.rank_node, Cslib.DecisionTree.rank_leaf]; split_ifs <;> omega)

private lemma rank_graft_le_add {ι β : Type*} [DecidableEq ι] (vars : List ι)
    (cont : (ι → Bool) → Cslib.DecisionTree ι β) (acc : ι → Bool) {R : ℕ}
    (hub : ∀ acc', (cont acc').rank ≤ R) :
    (Cslib.DecisionTree.graft vars cont acc).rank ≤ R + vars.length := by
  induction vars generalizing acc with
  | nil => simpa [Cslib.DecisionTree.graft_nil] using hub acc
  | cons i rest ih =>
    simp only [Cslib.DecisionTree.graft_cons, Cslib.DecisionTree.rank_node,
      List.length_cons] at ih ⊢
    have hf := ih (Function.update acc i false)
    have ht := ih (Function.update acc i true)
    split_ifs <;> omega

private lemma rank_graft_le_of_exists_rank_zero {ι β : Type*} [DecidableEq ι]
    {vars : List ι} (hlen : 1 ≤ vars.length) {R : ℕ} (hR : 1 ≤ R)
    {cont : (ι → Bool) → Cslib.DecisionTree ι β} (hub : ∀ acc', (cont acc').rank ≤ R)
    (acc : ι → Bool)
    (hzero : ∃ x₀ : ι → Bool, (cont (fun i ↦ if i ∈ vars then x₀ i else acc i)).rank = 0) :
    (Cslib.DecisionTree.graft vars cont acc).rank ≤ R + vars.length - 1 := by
  induction vars generalizing acc with
  | nil => simp at hlen
  | cons j rest ih =>
    obtain ⟨x₀, hx₀⟩ := hzero
    cases rest with
    | nil =>
      have h_eq : (fun i ↦ if i ∈ [j] then x₀ i else acc i) = Function.update acc j (x₀ j) := by
        ext k
        rcases eq_or_ne k j with rfl | hne <;> simp [*]
      rw [h_eq] at hx₀
      rw [Cslib.DecisionTree.graft_cons, Cslib.DecisionTree.graft_nil,
        Cslib.DecisionTree.graft_nil, Cslib.DecisionTree.rank_node, List.length_singleton]
      have hf := hub (Function.update acc j false)
      have ht := hub (Function.update acc j true)
      cases hxj : x₀ j <;> rw [hxj] at hx₀ <;> (split_ifs <;> omega)
    | cons j₂ rest₂ =>
      have h_eq : (fun i ↦ if i ∈ j :: j₂ :: rest₂ then x₀ i else acc i) =
          (fun i ↦ if i ∈ j₂ :: rest₂ then x₀ i else Function.update acc j (x₀ j) i) := by
        ext k
        rcases eq_or_ne k j with rfl | hne <;> simp [*]
      rw [h_eq] at hx₀
      have hz := ih (by simp) (Function.update acc j (x₀ j)) ⟨x₀, hx₀⟩
      have ho := rank_graft_le_add (j₂ :: rest₂) cont (Function.update acc j (!x₀ j)) hub
      rw [Cslib.DecisionTree.graft_cons, Cslib.DecisionTree.rank_node]
      simp only [List.length_cons] at hz ho ⊢
      cases hxj : x₀ j <;> rw [hxj] at hz ho
      · simp only [Bool.not_false] at ho
        split_ifs <;> omega
      · simp only [Bool.not_true] at ho
        split_ifs <;> omega

/-- **Lemma 5.4**:
For every Boolean function `f : BooleanFunction n`,
`Rank(f) ≤ (C_0(f) - 1)(C_1(f) - 1) + 1`, with equality for `AND_n` and `OR_n` (`1 ≤ n`). -/
theorem lem_rank_cert {n : ℕ} (f : BooleanFunction n) :
    dtRank f ≤ (certZero f - 1) * (certOne f - 1) + 1 := by
  suffices h : ∀ (m : ℕ) (g : BooleanFunction n),
      certOne g ≤ m → dtRank g ≤ (certZero g - 1) * (m - 1) + 1 from h _ f le_rfl
  intro m
  induction m with
  | zero =>
    intro g hg
    have hc : Function.IsConst g := certOne_eq_zero_iff_isConst.mp (Nat.eq_zero_of_le_zero hg)
    have h0 : dtRank g = 0 := PaperLib.DecisionTree.rankComplexity_eq_zero_iff_isConst.mpr hc
    omega
  | succ m ih =>
    cases m with
    | zero =>
      intro g hg
      simpa using rank_le_one_of_certOne_le_one (depCoords g).card g le_rfl hg
    | succ k =>
      intro g hg
      by_cases hnc : Function.IsConst g
      · have h0 : dtRank g = 0 := PaperLib.DecisionTree.rankComplexity_eq_zero_iff_isConst.mpr hnc
        omega
      · have hex0 : ∃ a : BitString n, g a = false := by
          by_contra! hall1
          exact hnc fun x y ↦ by
            rw [Bool.eq_true_of_not_eq_false (hall1 x), Bool.eq_true_of_not_eq_false (hall1 y)]
        have hex1 : ∃ b : BitString n, g b = true := by
          by_contra! hall0
          exact hnc fun x y ↦ by simp [hall0 x, hall0 y]
        obtain ⟨a, ha⟩ := hex0
        obtain ⟨b, hb⟩ := hex1
        obtain ⟨S, hS, hScard⟩ := exists_isCertificate_card_eq g a
        have hSne : S.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
          have hgb : g a = true := (hS b fun _ h ↦ (Finset.notMem_empty _ h).elim).symm.trans hb
          exact Bool.false_ne_true (ha.symm.trans hgb)
        have hSle : S.card ≤ certZero g :=
          hScard.trans_le (certificateComplexityAt_le_certificateComplexityFor ha)
        let f_acc (acc : BitString n) : BooleanFunction n := fun y ↦ g (S.piecewise acc y)
        let R : ℕ := (certZero g - 1) * k + 1
        have hR_pos : 1 ≤ R := by dsimp [R]; omega
        have hrk_acc : ∀ acc : BitString n, dtRank (f_acc acc) ≤ R := fun acc ↦ by
          have hco_acc : certOne (f_acc acc) ≤ k + 1 := by
            refine Finset.sup_le fun z hz ↦ ?_
            have hfz : g (S.piecewise acc z) = true := (Finset.mem_filter.mp hz).2
            obtain ⟨T, hT, hTcard⟩ := exists_isCertificate_card_eq g (S.piecewise acc z)
            have hle_diff : certificateComplexityAt (f_acc acc) z ≤ (T \ S).card :=
              certificateComplexityAt_le hT.restrict
            obtain ⟨idx, hidx, _⟩ := hS.exists_mem_inter_ne hT (by rw [ha, hfz]; decide)
            have hcard_inter : 1 ≤ (T ∩ S).card := Finset.one_le_card.mpr ⟨idx, hidx⟩
            have hsplit := Finset.card_sdiff_add_card_inter T S
            have hT_le : T.card ≤ k + 2 :=
              (hTcard.trans_le (certificateComplexityAt_le_certificateComplexityFor hfz)).trans hg
            omega
          have hcz_acc : certZero (f_acc acc) ≤ certZero g :=
            certificateComplexityFor_restrict_le S acc false
          refine (ih (f_acc acc) hco_acc).trans ?_
          dsimp [R]
          simpa using Nat.add_le_add_right
            (Nat.mul_le_mul_right k (Nat.sub_le_sub_right hcz_acc 1)) 1
        choose cont _ hcont_comp hcont_rk using
          fun acc ↦ PaperLib.DecisionTree.exists_isReduced_computes_rankComplexity (f_acc acc)
        let T := Cslib.DecisionTree.graft S.toList cont (fun _ ↦ false)
        have hT_comp : T.Computes g := fun x ↦ by
          dsimp [T]
          rw [Cslib.DecisionTree.eval_graft, hcont_comp]
          dsimp [f_acc]
          congr 1; ext j
          by_cases hj : j ∈ S <;> simp [hj]
        have hzero : ∃ x₀ : BitString n,
            (cont (fun i ↦ if i ∈ S.toList then x₀ i else false)).rank = 0 := by
          refine ⟨a, ?_⟩
          rw [hcont_rk]
          refine PaperLib.DecisionTree.rankComplexity_eq_zero_iff_isConst.mpr fun y₁ y₂ ↦ ?_
          have hval : ∀ y : BitString n,
              f_acc (fun i ↦ if i ∈ S.toList then a i else false) y = false := fun y ↦
            (hS _ fun j hj ↦ by simp [hj]).trans ha
          rw [hval y₁, hval y₂]
        have hT_rk : T.rank ≤ R + S.toList.length - 1 :=
          rank_graft_le_of_exists_rank_zero
            (by rw [Finset.length_toList]; exact Finset.one_le_card.mpr hSne) hR_pos
            (fun acc' ↦ (hcont_rk acc').trans_le (hrk_acc acc')) (fun _ ↦ false) hzero
        rw [Finset.length_toList] at hT_rk
        refine (PaperLib.DecisionTree.rankComplexity_le_rank hT_comp).trans (hT_rk.trans ?_)
        dsimp [R]
        have h1 : 1 ≤ certZero g := (Finset.one_le_card.mpr hSne).trans hSle
        calc (certZero g - 1) * k + 1 + S.card - 1
            ≤ (certZero g - 1) * k + 1 + certZero g - 1 := by omega
          _ = (certZero g - 1) * k + (certZero g - 1) + 1 := by omega
          _ = (certZero g - 1) * (k + 1) + 1 := by ring

/-- Integer-arithmetic statement of Lemma 5.4 (avoiding `ℕ` truncated subtraction): for every
non-constant `f : BooleanFunction n`,
`(Rank(f) : ℤ) ≤ (C_0(f) - 1)(C_1(f) - 1) + 1`. -/
theorem lem_rank_cert_int {n : ℕ} {f : BooleanFunction n} (hf : ¬ Function.IsConst f) :
    (dtRank f : ℤ) ≤ ((certZero f : ℤ) - 1) * ((certOne f : ℤ) - 1) + 1 := by
  have hz : 1 ≤ certZero f :=
    Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hf (certZero_eq_zero_iff_isConst.mp h0)
  have ho : 1 ≤ certOne f :=
    Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hf (certOne_eq_zero_iff_isConst.mp h0)
  have hnat := lem_rank_cert f
  have hcast : ((certZero f - 1 : ℕ) : ℤ) = (certZero f : ℤ) - 1 := Nat.cast_sub hz
  have hcast1 : ((certOne f - 1 : ℕ) : ℤ) = (certOne f : ℤ) - 1 := Nat.cast_sub ho
  have hle_z : (dtRank f : ℤ) ≤ (((certZero f - 1) * (certOne f - 1) + 1 : ℕ) : ℤ) :=
    Nat.cast_le.mpr hnat
  push_cast at hle_z
  rwa [hcast, hcast1] at hle_z

/-- Tightness of Lemma 5.4 for `AND_n` and `OR_n` (`1 ≤ n`). -/
theorem lem_rank_cert_tight {n : ℕ} (hn : 1 ≤ n) :
    dtRank (andFn n) = (certZero (andFn n) - 1) * (certOne (andFn n) - 1) + 1 ∧
      dtRank (orFn n) = (certZero (orFn n) - 1) * (certOne (orFn n) - 1) + 1 := by
  obtain ⟨_, hcz_a, _, _, _, hrk_a⟩ := tab_and hn
  obtain ⟨_, _, hco_o, _, _, hrk_o⟩ := tab_or hn
  exact ⟨by rw [hrk_a, hcz_a]; simp, by rw [hrk_o, hco_o]; simp⟩

/-! ### Lemma 5.5, Lemma 5.6, Lemma 5.7, Theorem 5.8, and Lemma 5.9 -/

/-- **Lemma 5.5**:
For `n > 4`, the symmetric function `f = Maj_n ∨ Parity_n` satisfies
`Rank(f) < min {C_0(f), C_1(f)}`. -/
theorem lem_minC_not_a_lb_for_rank {n : ℕ} (hn : 4 < n) :
    dtRank (majOrParity n) < min (certZero (majOrParity n)) (certOne (majOrParity n)) := by
  have hcz : certZero (majOrParity n) = n := by
    refine le_antisymm (Finset.sup_le fun x _ ↦ certificateComplexityAt_le_card _ x) ?_
    let x0 : BitString n := fun _ ↦ false
    have hx0 : majOrParity n x0 = false := by
      rw [majOrParity_eq_or, Bool.or_eq_false_iff]
      exact ⟨majFn_eq_false_iff.mpr (by simp [weight, x0]),
        by rw [parityFn_eq_decide_weight]; simp [weight, x0]⟩
    have hsens : n ≤ sensitivityAt (majOrParity n) x0 := by
      refine (Fintype.card_fin n).symm.trans_le
        (card_le_sensitivityAt (S := Finset.univ) fun i _ ↦ ?_)
      unfold IsSensitiveCoord
      rw [hx0]
      have hw0 : weight x0 = 0 := by simp [weight, x0]
      have hw1 : weight (Function.update x0 i (!x0 i)) = 1 := by
        change weight (Function.update x0 i true) = 1
        rw [weight_update_true (x := x0) rfl, hw0]
      have hp1 : parityFn n (Function.update x0 i (!x0 i)) = true := by
        rw [parityFn_eq_decide_weight, hw1]; rfl
      rw [majOrParity_eq_or, hp1, Bool.or_true]
      decide
    exact hsens.trans ((sensitivityAt_le_blockSensitivityAt _ x0).trans
      ((blockSensitivityAt_le_certificateComplexityAt _ x0).trans
        (certificateComplexityAt_le_certificateComplexityFor hx0)))
  have hco : certOne (majOrParity n) = n := by
    refine le_antisymm (Finset.sup_le fun x _ ↦ certificateComplexityAt_le_card _ x) ?_
    let x1 := canonicalInput n 1
    have hw1 : weight x1 = 1 := weight_canonicalInput (by omega)
    have hx1 : majOrParity n x1 = true := by
      have hp1 : parityFn n x1 = true := by
        rw [parityFn_eq_decide_weight, hw1]; rfl
      rw [majOrParity_eq_or, hp1, Bool.or_true]
    have hsens : n ≤ sensitivityAt (majOrParity n) x1 := by
      refine (Fintype.card_fin n).symm.trans_le
        (card_le_sensitivityAt (S := Finset.univ) fun i _ ↦ ?_)
      unfold IsSensitiveCoord
      rw [hx1]
      cases hxi : x1 i
      · simp only [Bool.not_false]
        have hw2 : weight (Function.update x1 i true) = 2 := by
          rw [weight_update_true hxi, hw1]
        have hm0 : majFn n (Function.update x1 i true) = false :=
          majFn_eq_false_iff.mpr (by rw [hw2]; omega)
        have hp0 : parityFn n (Function.update x1 i true) = false := by
          rw [parityFn_eq_decide_weight, hw2]; rfl
        rw [majOrParity_eq_or, hm0, hp0]
        decide
      · simp only [Bool.not_true]
        have hw0 : weight (Function.update x1 i false) = 0 := by
          have := weight_update_false hxi
          omega
        have hm0 : majFn n (Function.update x1 i false) = false :=
          majFn_eq_false_iff.mpr (by rw [hw0]; omega)
        have hp0 : parityFn n (Function.update x1 i false) = false := by
          rw [parityFn_eq_decide_weight, hw0]; rfl
        rw [majOrParity_eq_or, hm0, hp0]
        decide
    exact hsens.trans ((sensitivityAt_le_blockSensitivityAt _ x1).trans
      ((blockSensitivityAt_le_certificateComplexityAt _ x1).trans
        (certificateComplexityAt_le_certificateComplexityFor hx1)))
  have hgap : n - (n / 2 + 1) ≤ symmGap (majOrParity n) := by
    refine sub_le_symmGap ⟨by omega, le_rfl, fun k hk1 hkn ↦ ?_⟩
    have hv : ∀ w, n / 2 + 1 ≤ w → w ≤ n → symmEval (majOrParity n) w = true := fun w hw1 hwn ↦ by
      rw [symmEval_canonical, majOrParity_eq_or]
      have hm : majFn n (canonicalInput n w) = true := by
        rw [majFn_eq_true_iff, weight_canonicalInput hwn]
        omega
      rw [hm, Bool.true_or]
    rw [hv k hk1 hkn, hv (n / 2 + 1) le_rfl (by omega)]
  rw [hcz, hco, min_self, lem_ABDORU (isSymmetric_majOrParity n)]
  omega

/-- Exact `C_avg(AND_n)` formula from the proof of Lemma 5.6 (`n ≥ 1`). -/
theorem avgCert_andFn {n : ℕ} (_hn : 1 ≤ n) :
    avgCert (andFn n) = 1 + (2 : ℝ)⁻¹ ^ n * ((n : ℝ) - 1) := by
  let allTrue : BitString n := fun _ ↦ true
  have hcert_true : certAt (andFn n) allTrue = n := by
    have hs : sensitivityAt (andFn n) allTrue = n :=
      sensitivityAt_threshold_of_weight_eq (by simp [allTrue, weight])
    exact le_antisymm (certificateComplexityAt_le_card _ _)
      (hs.symm.trans_le ((sensitivityAt_le_blockSensitivityAt _ _).trans
        (blockSensitivityAt_le_certificateComplexityAt _ _)))
  have hcert_other : ∀ x : BitString n, x ≠ allTrue → certAt (andFn n) x = 1 := fun x hx ↦ by
    have hex0 : ∃ i : Fin n, x i = false := by
      by_contra! hall
      exact hx (funext fun i ↦ Bool.eq_true_of_not_eq_false (hall i))
    obtain ⟨i₀, hi₀⟩ := hex0
    refine le_antisymm ?_ ?_
    · refine (certificateComplexityAt_le (S := {i₀}) fun y hy ↦ ?_).trans (by simp)
      have hy0 : y i₀ = false := (hy i₀ (Finset.mem_singleton_self i₀)).trans hi₀
      have hfx : andFn n x = false := andFn_eq_false_iff.mpr ⟨i₀, hi₀⟩
      have hfy : andFn n y = false := andFn_eq_false_iff.mpr ⟨i₀, hy0⟩
      rw [hfx, hfy]
    · refine le_certificateComplexityAt fun S hS ↦ Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_
      obtain rfl := Finset.card_eq_zero.mp h0
      have hft : andFn n allTrue = true := andFn_eq_true_iff.mpr fun _ ↦ rfl
      have hfx : andFn n x = false := andFn_eq_false_iff.mpr ⟨i₀, hi₀⟩
      have := hS allTrue fun _ h ↦ (Finset.notMem_empty _ h).elim
      exact Bool.false_ne_true (hfx.symm.trans (this.symm.trans hft))
  rw [avgCert_eq_inv_pow_mul_sum]
  rw [← Finset.add_sum_erase Finset.univ (fun a ↦ (certAt (andFn n) a : ℝ))
    (Finset.mem_univ allTrue), hcert_true]
  have hrest : ∑ a ∈ Finset.univ.erase allTrue, (certAt (andFn n) a : ℝ) =
      ((2 : ℝ) ^ n - 1) := by
    have hcongr : ∑ a ∈ Finset.univ.erase allTrue, (certAt (andFn n) a : ℝ) =
        ∑ _a ∈ Finset.univ.erase allTrue, (1 : ℝ) :=
      Finset.sum_congr rfl fun a ha ↦ by rw [hcert_other a (Finset.mem_erase.mp ha).1, Nat.cast_one]
    rw [hcongr, Finset.sum_const, nsmul_one]
    have hcard := Finset.card_erase_add_one (Finset.mem_univ allTrue)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
    have hcard_r : ((Finset.univ.erase allTrue).card : ℝ) + 1 = (2 : ℝ) ^ n := by
      exact_mod_cast hcard
    linarith
  rw [hrest]
  have h2inv : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  linarith

/-- Exact `C_avg(Tribes^d_{n, 2})` formula from the proof of Lemma 5.6 (`n ≥ 1`). -/
theorem avgCert_dualTribes_two {n : ℕ} (hn : 1 ≤ n) :
    avgCert (dualTribes n 2) = (3 / 4 : ℝ) ^ n * (n : ℝ) + (1 - (3 / 4 : ℝ) ^ n) * 2 := by
  have hcert1 : ∀ x : BitString (n * 2), dualTribes n 2 x = true → certAt (dualTribes n 2) x = n :=
    fun x hx ↦ by
      refine le_antisymm ?_ ?_
      · exact (certificateComplexityAt_le_certificateComplexityFor hx).trans
          (prop_depth_cert_tight hn (by norm_num : 1 ≤ 2)).2.2.2.1.le
      · refine le_certificateComplexityAt fun S hS ↦ ?_
        let rowSet (i : Fin n) : Finset (Fin (n * 2)) :=
          Finset.univ.map ⟨fun j : Fin 2 ↦ finProdFinEquiv (i, j),
            fun j₁ j₂ he ↦ (Prod.mk.inj (finProdFinEquiv.injective he)).2⟩
        have hmeet : ∀ i : Fin n, (rowSet i ∩ S).Nonempty := fun i ↦ by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          let y : BitString (n * 2) :=
            fun k ↦ if (finProdFinEquiv.symm k).1 = i then false else x k
          have hyS : ∀ k ∈ S, y k = x k := fun k hk ↦ by
            have hni : (finProdFinEquiv.symm k).1 ≠ i := fun hi ↦ by
              have hkr : k ∈ rowSet i := Finset.mem_map.mpr
                ⟨(finProdFinEquiv.symm k).2, Finset.mem_univ _, by
                  change finProdFinEquiv (i, (finProdFinEquiv.symm k).2) = k
                  rw [← hi, Prod.mk.eta, finProdFinEquiv.apply_symm_apply]⟩
              exact Finset.notMem_empty k (hemp ▸ Finset.mem_inter.mpr ⟨hkr, hk⟩)
            simp only [y, hni, ↓reduceIte]
          have hfy : dualTribes n 2 y = false := by
            rw [← Bool.not_eq_true, dualTribes_eq_true_iff]
            push Not
            exact ⟨i, fun j ↦ by
              simp only [y, finProdFinEquiv.symm_apply_apply, ↓reduceIte]
              decide⟩
          exact Bool.false_ne_true (hfy.symm.trans ((hS y hyS).trans hx))
        have hdisj :
            ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
              fun i ↦ rowSet i ∩ S :=
          fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
            rcases Finset.mem_map.mp (Finset.mem_inter.mp hk₁).1 with ⟨j₁, _, hk₁_eq⟩
            rcases Finset.mem_map.mp (Finset.mem_inter.mp hk₂).1 with ⟨j₂, _, hk₂_eq⟩
            exact hne (Prod.mk.inj (finProdFinEquiv.injective (hk₁_eq.trans hk₂_eq.symm))).1
        calc n = ∑ _i : Fin n, 1 := by simp
          _ ≤ ∑ i : Fin n, (rowSet i ∩ S).card :=
              Finset.sum_le_sum fun i _ ↦ Finset.one_le_card.mpr (hmeet i)
          _ = (Finset.univ.biUnion fun i ↦ rowSet i ∩ S).card := (Finset.card_biUnion hdisj).symm
          _ ≤ S.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦
              Finset.inter_subset_right)
  have hcert0 : ∀ x : BitString (n * 2), dualTribes n 2 x = false → certAt (dualTribes n 2) x = 2 :=
    fun x hx ↦ by
      refine le_antisymm ?_ ?_
      · exact (certificateComplexityAt_le_certificateComplexityFor hx).trans
          (prop_depth_cert_tight hn (by norm_num : 1 ≤ 2)).2.2.1.le
      · refine le_certificateComplexityAt fun S hS ↦ ?_
        by_contra! hlt2
        let y : BitString (n * 2) := fun k ↦ if k ∈ S then x k else true
        have hyS : ∀ k ∈ S, y k = x k := fun k hk ↦ by simp [y, hk]
        have hfy : dualTribes n 2 y = true := by
          rw [dualTribes_eq_true_iff]
          intro i
          by_cases h0 : finProdFinEquiv (i, 0) ∈ S
          · by_cases h1 : finProdFinEquiv (i, 1) ∈ S
            · exfalso
              have hne01 : finProdFinEquiv (i, (0 : Fin 2)) ≠ finProdFinEquiv (i, 1) := fun he ↦ by
                have h2 := (Prod.mk.inj (finProdFinEquiv.injective he)).2
                revert h2
                decide
              have hcard2 : 2 ≤ S.card := by
                have hsub : ({finProdFinEquiv (i, 0), finProdFinEquiv (i, 1)} : Finset _) ⊆ S := by
                  intro k hk
                  rcases Finset.mem_insert.mp hk with rfl | hk1
                  · exact h0
                  · exact (Finset.mem_singleton.mp hk1) ▸ h1
                exact (Finset.card_pair hne01).symm.trans_le (Finset.card_le_card hsub)
              omega
            · exact ⟨1, by simp [y, h1]⟩
          · exact ⟨0, by simp [y, h0]⟩
        exact Bool.false_ne_true (hx.symm.trans ((hS y hyS).symm.trans hfy))
  let trueInputs := Finset.univ.filter fun x : BitString (n * 2) ↦ dualTribes n 2 x = true
  let falseInputs := Finset.univ.filter fun x : BitString (n * 2) ↦ dualTribes n 2 x = false
  have hcard1 : (trueInputs.card : ℝ) = (3 : ℝ) ^ n := by
    have hexp := Cslib.BitString.expect_bitVal_tribes 2 n
    have hnot : trueInputs.card =
        (Finset.univ.filter fun z : BitString (n * 2) ↦ tribes n 2 z = false).card := by
      refine Finset.card_bij (fun x _ ↦ fun k ↦ !x k) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ he ↦ ?_)
        (fun z hz ↦ ⟨fun k ↦ !z k, ?_, funext fun k ↦ Bool.not_not (z k)⟩)
      · have hxt := (Finset.mem_filter.mp hx).2
        rw [dualTribes_eq_dualFn_tribes, dualFn_eq_true_iff] at hxt
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxt⟩
      · ext k; exact Bool.not_inj (congrFun he k)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [dualTribes_eq_dualFn_tribes, dualFn_eq_true_iff]
        have hzf := (Finset.mem_filter.mp hz).2
        simpa [Bool.not_not] using hzf
    rw [hnot]
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at hexp
    let trTrue := Finset.univ.filter fun z : BitString (n * 2) ↦ tribes n 2 z = true
    let trFalse := Finset.univ.filter fun z : BitString (n * 2) ↦ tribes n 2 z = false
    have hsum_bit : (∑ x : BitString (n * 2), bitVal ℝ (tribes n 2 x)) = (trTrue.card : ℝ) := by
      dsimp [trTrue]
      rw [Finset.card_filter]
      push_cast
      exact Finset.sum_congr rfl fun x _ ↦ by cases tribes n 2 x <;> simp
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (BitString (n * 2)))) (p := fun z ↦ tribes n 2 z = true)
    have hnot_eq : (Finset.univ.filter fun z : BitString (n * 2) ↦ ¬tribes n 2 z = true) =
        trFalse := by ext z; simp [trFalse]
    rw [hnot_eq, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hpart
    have hpart_r : (trTrue.card : ℝ) + (trFalse.card : ℝ) = (2 : ℝ) ^ (n * 2) := by
      exact_mod_cast hpart
    rw [hsum_bit, Nat.cast_pow, Nat.cast_ofNat] at hexp
    have h2pow : (2 : ℝ) ^ (n * 2) = (4 : ℝ) ^ n := by
      rw [Nat.mul_comm, pow_mul]; norm_num
    rw [h2pow] at hexp hpart_r
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    have htrue_r : (trTrue.card : ℝ) = ((4 : ℝ) ^ n) * (1 - (3 / 4 : ℝ) ^ n) := by
      have hbase : (1 - (2⁻¹ : ℝ) ^ 2) = (3 / 4 : ℝ) := by norm_num
      rw [hbase] at hexp
      have hdiv := (div_eq_iff h4pos.ne').mp hexp
      linarith
    have h34 : (4 : ℝ) ^ n * (3 / 4 : ℝ) ^ n = (3 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    linarith
  have hcard0 : (falseInputs.card : ℝ) = (4 : ℝ) ^ n - (3 : ℝ) ^ n := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (BitString (n * 2)))) (p := fun x ↦ dualTribes n 2 x = true)
    have hnot_eq : (Finset.univ.filter fun x : BitString (n * 2) ↦ ¬dualTribes n 2 x = true) =
        falseInputs := by ext x; simp [falseInputs]
    rw [hnot_eq, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hpart
    have hpart_r : (trueInputs.card : ℝ) + (falseInputs.card : ℝ) = (4 : ℝ) ^ n := by
      have hr : ((2 ^ (n * 2) : ℕ) : ℝ) = (4 : ℝ) ^ n := by
        push_cast; rw [Nat.mul_comm, pow_mul]; norm_num
      rw [← hr]
      exact_mod_cast hpart
    linarith
  rw [avgCert_eq_inv_pow_mul_sum]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (BitString (n * 2)))
    (fun x ↦ dualTribes n 2 x = true) (fun x ↦ (certAt (dualTribes n 2) x : ℝ))
  have hnot_eq : (Finset.univ.filter fun x : BitString (n * 2) ↦ ¬dualTribes n 2 x = true) =
      falseInputs := by ext x; simp [falseInputs]
  rw [hnot_eq] at hsplit
  rw [← hsplit]
  have hs1 : ∑ x ∈ trueInputs, (certAt (dualTribes n 2) x : ℝ) = (3 : ℝ) ^ n * (n : ℝ) := by
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [hcert1 x (Finset.mem_filter.mp hx).2],
      Finset.sum_const, nsmul_eq_mul, hcard1]
  have hs0 : ∑ x ∈ falseInputs, (certAt (dualTribes n 2) x : ℝ) =
      ((4 : ℝ) ^ n - (3 : ℝ) ^ n) * 2 := by
    rw [Finset.sum_congr rfl fun x hx ↦ by
        rw [hcert0 x (Finset.mem_filter.mp hx).2, Nat.cast_ofNat],
      Finset.sum_const, nsmul_eq_mul, hcard0]
  change (2 : ℝ)⁻¹ ^ (n * 2) *
    ((∑ x ∈ trueInputs, (certAt (dualTribes n 2) x : ℝ)) +
      ∑ x ∈ falseInputs, (certAt (dualTribes n 2) x : ℝ)) = _
  rw [hs1, hs0]
  have h2inv : (2 : ℝ)⁻¹ ^ (n * 2) = (4⁻¹ : ℝ) ^ n := by
    rw [Nat.mul_comm, pow_mul]; norm_num
  have h34 : (4⁻¹ : ℝ) ^ n * (3 : ℝ) ^ n = (3 / 4 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  have h44 : (4⁻¹ : ℝ) ^ n * (4 : ℝ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  rw [h2inv]
  calc (4⁻¹ : ℝ) ^ n * ((3 : ℝ) ^ n * (n : ℝ) + ((4 : ℝ) ^ n - (3 : ℝ) ^ n) * 2)
      = ((4⁻¹ : ℝ) ^ n * (3 : ℝ) ^ n) * (n : ℝ) +
          ((4⁻¹ : ℝ) ^ n * (4 : ℝ) ^ n - (4⁻¹ : ℝ) ^ n * (3 : ℝ) ^ n) * 2 := by ring
    _ = (3 / 4 : ℝ) ^ n * (n : ℝ) + (1 - (3 / 4 : ℝ) ^ n) * 2 := by rw [h34, h44]

/-- **Lemma 5.6**:
Average certificate complexity is neither an upper bound nor a lower bound on rank:
for `n ≥ 2`, `Rank(AND_n) < C_avg(AND_n)`, and for `n > 2`,
`C_avg(Tribes^d_{n, 2}) < Rank(Tribes^d_{n, 2})`. -/
theorem lem_avgC_not_a_lb_for_rank :
    (∀ {n : ℕ}, 2 ≤ n → (dtRank (andFn n) : ℝ) < avgCert (andFn n)) ∧
      (∀ {n : ℕ}, 2 < n → avgCert (dualTribes n 2) < (dtRank (dualTribes n 2) : ℝ)) := by
  refine ⟨fun {n} hn ↦ ?_, fun {n} hn ↦ ?_⟩
  · rw [(tab_and (by omega)).2.2.2.2.2, Nat.cast_one, avgCert_andFn (by omega)]
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n * ((n : ℝ) - 1) := by
      refine mul_pos (by positivity) ?_
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      linarith
    linarith
  · rw [(thm_rank_tribes (by omega)).1 (le_refl 2) |>.2, avgCert_dualTribes_two (by omega)]
    have hlt1 : (3 / 4 : ℝ) ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hn_gt2 : (0 : ℝ) < (n : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hrew : (3 / 4 : ℝ) ^ n * (n : ℝ) + (1 - (3 / 4 : ℝ) ^ n) * 2 =
        2 + (3 / 4 : ℝ) ^ n * ((n : ℝ) - 2) := by ring
    rw [hrew]
    have hmul : (3 / 4 : ℝ) ^ n * ((n : ℝ) - 2) < 1 * ((n : ℝ) - 2) :=
      mul_lt_mul_of_pos_right hlt1 hn_gt2
    linarith

private lemma allLeavesDepthGE_of_isReducedAux {n : ℕ} {seen : Finset (Fin n)}
    {t : Cslib.DecisionTree (Fin n) Bool}
    (ht : PaperLib.DecisionTree.IsReducedAux (seen : Set (Fin n)) t)
    (acc : BitString n) (f : BooleanFunction n)
    (heval : ∀ x : BitString n, (∀ i ∈ seen, x i = acc i) → t.eval x = f x) :
    PaperLib.DecisionTree.AllLeavesDepthGE (minCert f - seen.card) t := by
  induction t generalizing seen acc with
  | leaf b =>
    have hcert : IsCertificate f acc seen := fun y hy ↦
      (heval y hy).symm.trans (heval acc fun _ _ ↦ rfl)
    have hle : minCert f ≤ seen.card :=
      (minCert_le_certAt f acc).trans (certificateComplexityAt_le hcert)
    rw [Nat.sub_eq_zero_of_le hle]
    trivial
  | node i l r ihl ihr =>
    obtain ⟨hi_not, hfl, hfr⟩ := ht
    have hi_fin : i ∉ seen := by simpa using hi_not
    have hcoe : ((insert i seen : Finset (Fin n)) : Set (Fin n)) =
        insert i (seen : Set (Fin n)) := by simp
    rw [← hcoe] at hfl hfr
    have hcard_ins : (insert i seen).card = seen.card + 1 := Finset.card_insert_of_notMem hi_fin
    have hl := ihl hfl (Function.update acc i false) fun x hx ↦ by
      have hxi : x i = false := by simpa using hx i (Finset.mem_insert_self i seen)
      have hx_seen : ∀ j ∈ seen, x j = acc j := fun j hj ↦ by
        have hji : j ≠ i := fun he ↦ hi_fin (he ▸ hj)
        simpa [Function.update_of_ne hji] using hx j (Finset.mem_insert_of_mem hj)
      have := heval x hx_seen
      rwa [Cslib.DecisionTree.eval_node, hxi, Bool.cond_false] at this
    have hr := ihr hfr (Function.update acc i true) fun x hx ↦ by
      have hxi : x i = true := by simpa using hx i (Finset.mem_insert_self i seen)
      have hx_seen : ∀ j ∈ seen, x j = acc j := fun j hj ↦ by
        have hji : j ≠ i := fun he ↦ hi_fin (he ▸ hj)
        simpa [Function.update_of_ne hji] using hx j (Finset.mem_insert_of_mem hj)
      have := heval x hx_seen
      rwa [Cslib.DecisionTree.eval_node, hxi, Bool.cond_true] at this
    rw [hcard_ins] at hl hr
    rcases Nat.eq_zero_or_pos (minCert f - seen.card) with h0 | hpos
    · rw [h0]; trivial
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hm]
      have hsub : minCert f - (seen.card + 1) = m := by omega
      rw [hsub] at hl hr
      exact ⟨hl, hr⟩

/-- **Lemma 5.7**:
For every Boolean function `f : BooleanFunction n`, `C_min(f) ≤ Rank(f)`, and equality holds for
`OR_n`. -/
theorem lem_mincert_rank {n : ℕ} (f : BooleanFunction n) :
    minCert f ≤ dtRank f ∧ minCert (orFn n) = dtRank (orFn n) := by
  have hlb : ∀ g : BooleanFunction n, minCert g ≤ dtRank g := fun g ↦ by
    obtain ⟨t, hred, hc, hr⟩ := PaperLib.DecisionTree.exists_isReduced_computes_rankComplexity g
    have hr' : t.rank = dtRank g := hr
    rw [← hr']
    have hall := allLeavesDepthGE_of_isReducedAux (seen := ∅)
      (by rw [Finset.coe_empty]; exact hred) (fun _ ↦ false) g (fun x _ ↦ hc x)
    simpa using prop_rank_tree_leaf_depth hall
  refine ⟨hlb f, le_antisymm (hlb (orFn n)) ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hc0 : Function.IsConst (orFn 0) := fun x y ↦ by
      rw [Bool.eq_iff_iff, orFn_eq_true_iff, orFn_eq_true_iff]; simp
    have h0 : dtRank (orFn 0) = 0 :=
      PaperLib.DecisionTree.rankComplexity_eq_zero_iff_isConst.mpr hc0
    omega
  · rw [(tab_or hn).2.2.2.2.2]
    refine le_minCert fun x ↦ le_certificateComplexityAt fun S hS ↦
      Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_
    obtain rfl := Finset.card_eq_zero.mp h0
    have h0_val : orFn n (fun _ ↦ false) = false := orFn_eq_false_iff.mpr fun _ ↦ rfl
    have h1_val : orFn n (fun _ ↦ true) = true := orFn_eq_true_iff.mpr ⟨⟨0, hn⟩, rfl⟩
    have heq0 := hS (fun _ ↦ false) fun _ h ↦ (Finset.notMem_empty _ h).elim
    have heq1 := hS (fun _ ↦ true) fun _ h ↦ (Finset.notMem_empty _ h).elim
    exact Bool.false_ne_true (h0_val.symm.trans (heq0.trans (heq1.symm.trans h1_val)))

/-- **Theorem 5.8**:
`C_min(f) ≤ Rank(f) ≤ (C_0(f) - 1)(C_1(f) - 1) + 1 ≤ (C(f) - 1)² + 1`. -/
theorem thm_rank_cert_bounds {n : ℕ} (f : BooleanFunction n) :
    minCert f ≤ dtRank f ∧
      dtRank f ≤ (certZero f - 1) * (certOne f - 1) + 1 ∧
      (certZero f - 1) * (certOne f - 1) + 1 ≤ (cert f - 1) ^ 2 + 1 := by
  refine ⟨(lem_mincert_rank f).1, lem_rank_cert f, ?_⟩
  rw [sq]
  exact Nat.add_le_add_right
    (Nat.mul_le_mul
      (Nat.sub_le_sub_right (certificateComplexityFor_le_certificateComplexity f false) 1)
      (Nat.sub_le_sub_right (certificateComplexityFor_le_certificateComplexity f true) 1)) 1

/-! ### Lemma 5.9: Certificate Complexity and Rank of Symmetric Functions -/

private lemma certAt_eq_of_mem_isMaxConstInterval {n : ℕ} {f : BooleanFunction n}
    (hf : IsSymmetric f) {a b : ℕ} (hmax : IsMaxConstInterval f a b) {x : BitString n}
    (hax : a ≤ weight x) (hxb : weight x ≤ b) :
    certAt f x = n - (b - a) := by
  have hbn : b ≤ n := hmax.1.2.1
  have hab : a ≤ b := hmax.1.1
  refine le_antisymm ?_ ?_
  · obtain ⟨S₁, hS₁, hcard₁⟩ :=
      Finset.exists_subset_card_eq (s := Finset.univ.filter fun i ↦ x i = true) (n := a)
        (by rwa [← weight])
    obtain ⟨S₀, hS₀, hcard₀⟩ :=
      Finset.exists_subset_card_eq (s := Finset.univ.filter fun i ↦ x i = false) (n := n - b)
        (by rw [card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin]; omega)
    have hdisj : Disjoint S₁ S₀ := Finset.disjoint_left.mpr fun i hi₁ hi₀ ↦ by
      have h1 := (Finset.mem_filter.mp (hS₁ hi₁)).2
      have h0 := (Finset.mem_filter.mp (hS₀ hi₀)).2
      exact Bool.false_ne_true (h0.symm.trans h1)
    refine (certificateComplexityAt_le (S := S₁ ∪ S₀) fun y hy ↦ ?_).trans ?_
    · have hwy_lo : a ≤ weight y := by
        rw [← hcard₁]
        exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          (hy i (Finset.mem_union_left S₀ hi)).trans (Finset.mem_filter.mp (hS₁ hi)).2⟩
      have hwy_hi : weight y ≤ b := by
        have hfalse_lo : n - b ≤ (Finset.univ.filter fun i ↦ y i = false).card := by
          rw [← hcard₀]
          exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i,
            (hy i (Finset.mem_union_right S₁ hi)).trans (Finset.mem_filter.mp (hS₀ hi)).2⟩
        rw [card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin] at hfalse_lo
        have := weight_le_length y
        omega
      rw [← symmEval_weight hf y, ← symmEval_weight hf x,
        hmax.1.2.2 (weight y) hwy_lo hwy_hi, hmax.1.2.2 (weight x) hax hxb]
    · rw [Finset.card_union_of_disjoint hdisj, hcard₁, hcard₀]
      omega
  · refine le_certificateComplexityAt fun S hS ↦ ?_
    let onesS := S.filter fun i ↦ x i = true
    let zerosS := S.filter fun i ↦ x i = false
    have hS_part : onesS.card + zerosS.card = S.card := by
      have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun i ↦ x i = true)
      have hnot : (S.filter fun i ↦ ¬x i = true) = zerosS := by ext i; simp [zerosS]
      rwa [hnot] at h
    have hones_ge : a ≤ onesS.card := by
      by_contra! hlt
      have ha_pos : 0 < a := by omega
      let freeOnes := (Finset.univ \ S).filter fun i ↦ x i = true
      have hfree_card : weight x - onesS.card = freeOnes.card := by
        have hunion : (Finset.univ.filter fun i ↦ x i = true) = onesS ∪ freeOnes := by
          ext i
          by_cases hiS : i ∈ S <;> simp [onesS, freeOnes, hiS]
        have hdisj : Disjoint onesS freeOnes := Finset.disjoint_left.mpr fun i h1 h2 ↦
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
        have hc : weight x = onesS.card + freeOnes.card := by
          rw [weight, hunion, Finset.card_union_of_disjoint hdisj]
        omega
      obtain ⟨F, hF, hFcard⟩ :=
        Finset.exists_subset_card_eq (s := freeOnes) (n := weight x - (a - 1)) (by omega)
      let y : BitString n := fun i ↦ if i ∈ F then false else x i
      have hyS : ∀ i ∈ S, y i = x i := fun i hi ↦ by
        have hiF : i ∉ F := fun hm ↦
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hF hm)).1).2 hi
        simp [y, hiF]
      have hwy : weight y = a - 1 := by
        have hfilt : (Finset.univ.filter fun i ↦ y i = true) =
            (Finset.univ.filter fun i ↦ x i = true) \ F := by
          ext i
          by_cases hiF : i ∈ F <;> simp [y, hiF]
        have hF_sub : F ⊆ Finset.univ.filter fun i ↦ x i = true := fun i hi ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp (hF hi)).2⟩
        rw [weight, hfilt, Finset.card_sdiff_of_subset hF_sub, ← weight, hFcard]
        omega
      have hfy_eq := hS y hyS
      rw [← symmEval_weight hf y, ← symmEval_weight hf x, hwy,
        hmax.1.2.2 (weight x) hax hxb] at hfy_eq
      exact hmax.2.1 ha_pos hfy_eq
    have hzeros_ge : n - b ≤ zerosS.card := by
      by_contra! hlt
      have hb_lt : b < n := by omega
      let freeZeros := (Finset.univ \ S).filter fun i ↦ x i = false
      have hfree_card : (n - weight x) - zerosS.card = freeZeros.card := by
        have hunion : (Finset.univ.filter fun i ↦ x i = false) = zerosS ∪ freeZeros := by
          ext i
          by_cases hiS : i ∈ S <;> simp [zerosS, freeZeros, hiS]
        have hdisj : Disjoint zerosS freeZeros := Finset.disjoint_left.mpr fun i h1 h2 ↦
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
        have hc : n - weight x = zerosS.card + freeZeros.card := by
          have h0 := card_filter_eq_false_eq_card_sub_weight x
          rw [Fintype.card_fin] at h0
          rw [← h0, hunion, Finset.card_union_of_disjoint hdisj]
        omega
      obtain ⟨F, hF, hFcard⟩ :=
        Finset.exists_subset_card_eq (s := freeZeros) (n := (b + 1) - weight x) (by omega)
      let z : BitString n := fun i ↦ if i ∈ F then true else x i
      have hzS : ∀ i ∈ S, z i = x i := fun i hi ↦ by
        have hiF : i ∉ F := fun hm ↦
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hF hm)).1).2 hi
        simp [z, hiF]
      have hwz : weight z = b + 1 := by
        have hfilt : (Finset.univ.filter fun i ↦ z i = true) =
            (Finset.univ.filter fun i ↦ x i = true) ∪ F := by
          ext i
          by_cases hiF : i ∈ F <;> simp [z, hiF]
        have hdisj : Disjoint (Finset.univ.filter fun i ↦ x i = true) F :=
          Finset.disjoint_left.mpr fun i hx1 hiF ↦ by
            have hx0 := (Finset.mem_filter.mp (hF hiF)).2
            exact Bool.false_ne_true (hx0.symm.trans (Finset.mem_filter.mp hx1).2)
        rw [weight, hfilt, Finset.card_union_of_disjoint hdisj, ← weight, hFcard]
        omega
      have hfz_eq := hS z hzS
      rw [← symmEval_weight hf z, ← symmEval_weight hf x, hwz,
        hmax.1.2.2 (weight x) hax hxb, ← hmax.1.2.2 b hab le_rfl] at hfz_eq
      exact hmax.2.2 hb_lt hfz_eq.symm
    omega

/-- Unconditional identity `C(f) = n - Gap_min(f)` and upper bound `Rank(f) ≤ C(f)` for every
symmetric Boolean function `f : BooleanFunction n` (for both constant and non-constant `f`). -/
theorem cert_eq_sub_symmMinGap {n : ℕ} {f : BooleanFunction n} (hf : IsSymmetric f) :
    cert f = n - symmMinGap f ∧ dtRank f ≤ cert f := by
  have hcert : cert f = n - symmMinGap f := by
    refine le_antisymm (Finset.sup_le fun x _ ↦ ?_) ?_
    · obtain ⟨a, b, hax, hxb, hmax⟩ := exists_isMaxConstInterval_of_le f (weight_le_length x)
      change certAt f x ≤ n - symmMinGap f
      rw [certAt_eq_of_mem_isMaxConstInterval hf hmax hax hxb]
      have hle := symmMinGap_le_sub hmax
      omega
    · obtain ⟨a, b, hmax, hba⟩ := exists_isMaxConstInterval_symmMinGap f
      let x := canonicalInput n a
      have hwx : weight x = a := weight_canonicalInput (hmax.1.1.trans hmax.1.2.1)
      have hcx := certAt_eq_of_mem_isMaxConstInterval hf hmax hwx.ge (hwx.trans_le hmax.1.1)
      rw [← hba, ← hcx]
      exact certificateComplexityAt_le_certificateComplexity f x
  refine ⟨hcert, ?_⟩
  rw [lem_ABDORU hf, hcert]
  obtain ⟨a, b, hmax, hba⟩ := exists_isMaxConstInterval_symmMinGap f
  have hle : symmMinGap f ≤ symmGap f := hba ▸ sub_le_symmGap hmax.1
  omega

/-- **Lemma 5.9** (, repaired with non-constancy for the lower bound):
For every symmetric Boolean function `f : BooleanFunction n`, `C(f) = n - Gap_min(f)`, and when `f`
is non-constant, `n - C(f) + 1 ≤ Rank(f) ≤ C(f)`, with both inequalities tight for `Maj_{2k+1}`. -/
theorem lem_symm_cert {n : ℕ} {f : BooleanFunction n} (hf : IsSymmetric f)
    (hnc : ¬ Function.IsConst f) :
    cert f = n - symmMinGap f ∧
      n - cert f + 1 ≤ dtRank f ∧
      dtRank f ≤ cert f := by
  obtain ⟨hcert, hub⟩ := cert_eq_sub_symmMinGap hf
  refine ⟨hcert, ?_, hub⟩
  obtain ⟨a₀, b₀, hci₀, hgap_eq⟩ := exists_isConstInterval_symmGap f
  obtain ⟨a₁, b₁, ha₁_le, hb₀_le, hmax₁⟩ := exists_isMaxConstInterval_containing f hci₀
  have hb₁a₁ : b₁ - a₁ = symmGap f :=
    le_antisymm (sub_le_symmGap hmax₁.1) (by omega)
  have hnot_full : ¬ (a₁ = 0 ∧ b₁ = n) := by
    rintro ⟨rfl, rfl⟩
    refine hnc fun x y ↦ ?_
    rw [← symmEval_weight hf x, ← symmEval_weight hf y,
      hmax₁.1.2.2 (weight x) (Nat.zero_le _) (weight_le_length x),
      hmax₁.1.2.2 (weight y) (Nat.zero_le _) (weight_le_length y)]
  have hn_pos : 1 ≤ n := by
    by_contra hn0
    obtain rfl : n = 0 := by omega
    exact hnc fun x y ↦ congrArg f (Subsingleton.elim x y)
  have hsum_le : symmGap f + symmMinGap f ≤ n - 1 := by
    by_cases ha₁_pos : 0 < a₁
    · obtain ⟨a₂, b₂, _, hxb₂, hmax₂⟩ :=
        exists_isMaxConstInterval_of_le f (w := a₁ - 1)
          (by have := hmax₁.1.1; have := hmax₁.1.2.1; omega)
      have hb₂_lt : b₂ < a₁ := by
        by_contra! hge
        have heq1 := hmax₂.1.2.2 a₁ (by omega) hge
        have heq2 := hmax₂.1.2.2 (a₁ - 1) (by omega) hxb₂
        exact hmax₁.2.1 ha₁_pos (heq2.trans heq1.symm)
      have hmin_le := symmMinGap_le_sub hmax₂
      have := hmax₁.1.1
      have := hmax₁.1.2.1
      have := hmax₂.1.1
      omega
    · have ha₁_zero : a₁ = 0 := by omega
      have hb₁_lt : b₁ < n := by
        have := hmax₁.1.2.1
        by_contra hge
        exact hnot_full ⟨ha₁_zero, by omega⟩
      obtain ⟨a₂, b₂, ha₂_le, _, hmax₂⟩ :=
        exists_isMaxConstInterval_of_le f (w := b₁ + 1) (by omega)
      have hb₁_lt_a₂ : b₁ < a₂ := by
        by_contra! hle
        have heq1 := hmax₂.1.2.2 b₁ hle (by omega)
        have heq2 := hmax₂.1.2.2 (b₁ + 1) ha₂_le (by omega)
        exact hmax₁.2.2 hb₁_lt (heq1.trans heq2.symm)
      have hmin_le := symmMinGap_le_sub hmax₂
      have := hmax₁.1.1
      have := hmax₂.1.1
      have := hmax₂.1.2.1
      omega
  have hmin_le_n : symmMinGap f ≤ n := by
    obtain ⟨a, b, hmax, hba⟩ := exists_isMaxConstInterval_symmMinGap f
    have := hmax.1.2.1; omega
  rw [hcert, lem_ABDORU hf]
  omega

/-- Tightness of both rank inequalities in Lemma 5.9 for `Maj_{2k+1}`. -/
theorem lem_symm_cert_tight_maj_odd (k : ℕ) :
    (2 * k + 1) - cert (majFn (2 * k + 1)) + 1 = dtRank (majFn (2 * k + 1)) ∧
      dtRank (majFn (2 * k + 1)) = cert (majFn (2 * k + 1)) := by
  obtain ⟨_, _, _, hc, _, hrk⟩ := tab_maj_odd k
  rw [hc, hrk]
  omega

/-- Counterexample for `## Formalization Notes` on Lemma 5.9: on `n = 3` variables, the constant
symmetric function `constFn 3 false` satisfies `C(f) = 0` and `Rank(f) = 0`, violating the lower
bound `n - C(f) + 1 ≤ Rank(f)` (`4 ≤ 0`) when non-constancy is omitted. -/
theorem lem_symm_cert_const_counterexample :
    IsSymmetric (constFn 3 false) ∧
      cert (constFn 3 false) = 0 ∧
      dtRank (constFn 3 false) = 0 ∧
      ¬ (3 - cert (constFn 3 false) + 1 ≤ dtRank (constFn 3 false)) := by
  obtain ⟨_, _, _, hc, _, hrk⟩ := tab_const 3 false
  exact ⟨fun _ _ _ ↦ rfl, hc, hrk, by rw [hc, hrk]; decide⟩

end Papers.arxiv_2209_12877
