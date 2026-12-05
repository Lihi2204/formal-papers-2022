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

public import Papers.arxiv_2209_12877.ComposedFunctions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 5.10 & Section 7: Applications, Leaf-Size Lower Bounds, and `CONJ` Decision Trees

Formalizes Lemma 5.10 and Section 7 (*Applications*, including tight
`log DTSize` lower bounds and `CONJ` / `(AND, OR)` decision trees) of Yogesh Dahiya and Meena
Mahajan, *"On (Simple) Decision Tree Rank"* (`arXiv:2209.12877`), under standard Lean axioms:

* Corollary 7.1 (`corr_examples`): tight `log₂ DTSize` lower bounds for `Maj_3^{⊗ k}` and
  `(AND_2 ∘ OR_2)^{⊗ k}`.
* Corollary 7.2 (`cor_logb_dtSize_compose_lb`): general `log₂ DTSize` lower bounds for composed and
  iterated composed functions.
* Lemma 5.10 (`lem_cert_not_ub`): quadratic separation `Rank(f) ≥ C(f)² / 4 + 1` for
  `f = (AND_2 ∘ OR_2)^{⊗ k}`.
* Proposition 7.3 (`prop_conj_andOr_depth`): `Depth_{∧̄}(f) ≤ Depth_{∧, ∨}(f) ≤ 2 Depth_{∧̄}(f)`.
* Theorem 7.4 (`thm_simple_conj_relation` with sharp base-`3/2` logarithm matching
  `D(s) ≤ 1 + D(⌊2s/3⌋)` + `exactOneThree_conj_counterexample` refuting base-`2`).
-/

public section

open scoped BigOperators
open PaperLib Cslib Cslib.BitString Cslib.QueryComplexity

namespace Papers.arxiv_2209_12877

/-! ## Section 7.1 & Lemma 5.10: Tight `log DTSize` Lower Bounds and Certificate Separation -/

/-- **Corollary 7.1**:
For `k ≥ 1`,
`3^k / 3 + 1 ≤ Rank(Maj_3^{⊗ k}) ≤ log₂ DTSize(Maj_3^{⊗ k})` and
`4^k / 4 + 1 ≤ Rank((AND_2 ∘ OR_2)^{⊗ k}) ≤ log₂ DTSize((AND_2 ∘ OR_2)^{⊗ k})`. -/
theorem corr_examples {k : ℕ} (hk : 1 ≤ k) :
    (3 ^ k / 3 + 1 ≤ dtRank (iterComp (majFn 3) k) ∧
      (dtRank (iterComp (majFn 3) k) : ℝ) ≤ Real.logb 2 (dtSize (iterComp (majFn 3) k) : ℝ)) ∧
    (4 ^ k / 4 + 1 ≤ dtRank (iterComp andOrTwo k) ∧
      (dtRank (iterComp andOrTwo k) : ℝ) ≤ Real.logb 2 (dtSize (iterComp andOrTwo k) : ℝ)) := by
  have hmaj := tab_maj_odd 1
  have hnc_maj : ¬ Function.IsConst (majFn 3) := fun hc ↦ by
    have h0 : dtDepth (majFn (2 * 1 + 1)) = 0 := Cslib.DecisionTree.complexity_eq_zero_iff.mpr hc
    rw [hmaj.1] at h0; omega
  have hiter_maj : 3 ^ (k - 1) + 1 ≤ dtRank (iterComp (majFn 3) k) := by
    have h := (corr_iterated_rank hnc_maj hk).1
    change dtDepth (majFn (2 * 1 + 1)) ^ (k - 1) * (dtRank (majFn (2 * 1 + 1)) - 1) + 1 ≤ _ at h
    rw [hmaj.1, hmaj.2.2.2.2.2] at h
    simpa using h
  have h3pow : 3 ^ k / 3 = 3 ^ (k - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp [pow_succ]
  have hd_ao : dtDepth andOrTwo = 4 :=
    (prop_depth_cert_tight (n := 2) (m := 2) (by omega) (by omega)).2.2.2.2.trans
      (by rw [(prop_depth_cert_tight (n := 2) (m := 2) (by omega) (by omega)).2.2.1,
        (prop_depth_cert_tight (n := 2) (m := 2) (by omega) (by omega)).2.2.2.1])
  have hr_ao : dtRank andOrTwo = 2 :=
    (thm_rank_tribes (n := 2) (by omega)).1 (m := 2) (le_refl 2) |>.2
  have hnc_ao : ¬ Function.IsConst andOrTwo := fun hc ↦ by
    have h0 : dtDepth andOrTwo = 0 := Cslib.DecisionTree.complexity_eq_zero_iff.mpr hc
    rw [hd_ao] at h0; omega
  have hiter_ao : 4 ^ (k - 1) + 1 ≤ dtRank (iterComp andOrTwo k) := by
    have h := (corr_iterated_rank hnc_ao hk).1
    rw [hd_ao, hr_ao] at h
    simpa using h
  have h4pow : 4 ^ k / 4 = 4 ^ (k - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp [pow_succ]
  rw [h3pow, h4pow]
  exact ⟨⟨hiter_maj, PaperLib.DecisionTree.rankComplexity_le_logb_sizeComplexity _⟩,
    ⟨hiter_ao, PaperLib.DecisionTree.rankComplexity_le_logb_sizeComplexity _⟩⟩

/-- **Corollary 7.2** (`submission.tex:1143-1148`):
For `k ≥ 1` and non-constant Boolean functions `f` and `g`,
`log₂ DTSize(f ∘ g) ≥ Depth(f) * (Rank(g) - 1) + 1` and
`log₂ DTSize(f^{⊗ k}) ≥ Depth(f)^{k - 1} * (Rank(f) - 1) + 1`. -/
theorem cor_logb_dtSize_compose_lb {n m k : ℕ} (hk : 1 ≤ k) {f : BooleanFunction n}
    {g : BooleanFunction m} (hf : ¬ Function.IsConst f) (hg : ¬ Function.IsConst g) :
    ((dtDepth f * (dtRank g - 1) + 1 : ℕ) : ℝ) ≤ Real.logb 2 (dtSize (comp f g) : ℝ) ∧
      (((dtDepth f) ^ (k - 1) * (dtRank f - 1) + 1 : ℕ) : ℝ) ≤
        Real.logb 2 (dtSize (iterComp f k) : ℝ) :=
  ⟨(Nat.cast_le.mpr (thm_compose_rank_bounds hf hg).1).trans
      (PaperLib.DecisionTree.rankComplexity_le_logb_sizeComplexity _),
    (Nat.cast_le.mpr (corr_iterated_rank hf hk).1).trans
      (PaperLib.DecisionTree.rankComplexity_le_logb_sizeComplexity _)⟩

private lemma certBit_comp_andOrTwo_le {m : ℕ} (G : BooleanFunction m) (b : Bool) :
    certBit (comp andOrTwo G) b ≤ 2 * certBit G b := by
  refine Finset.sup_le fun x hx ↦ ?_
  have hfx : comp andOrTwo G x = b := (Finset.mem_filter.mp hx).2
  let blockIn (i : Fin 4) : BitString m := fun j ↦ x (finProdFinEquiv (i, j))
  obtain ⟨S₀, hS₀, hc₀⟩ := exists_isCertificate_card_eq G (blockIn 0)
  obtain ⟨S₁, hS₁, hc₁⟩ := exists_isCertificate_card_eq G (blockIn 1)
  obtain ⟨S₂, hS₂, hc₂⟩ := exists_isCertificate_card_eq G (blockIn 2)
  obtain ⟨S₃, hS₃, hc₃⟩ := exists_isCertificate_card_eq G (blockIn 3)
  let lift (i : Fin 4) (S : Finset (Fin m)) : Finset (Fin (4 * m)) :=
    S.map ⟨fun j ↦ finProdFinEquiv (i, j),
      fun j₁ j₂ he ↦ (Prod.mk.inj (finProdFinEquiv.injective he)).2⟩
  have handOr : ∀ z : BitString 4, andOrTwo z = ((z 0 || z 1) && (z 2 || z 3)) := by
    intro z
    rw [Bool.eq_iff_iff, dualTribes_eq_true_iff]
    simp only [Fin.forall_fin_two, Fin.exists_fin_two, Bool.and_eq_true, Bool.or_eq_true]
    rfl
  cases b
  · have hval := hfx
    dsimp [comp] at hval
    rw [handOr] at hval
    rcases Bool.and_eq_false_iff.mp hval with h01 | h23
    · obtain ⟨hg0, hg1⟩ := Bool.or_eq_false_iff.mp h01
      refine (certificateComplexityAt_le (S := lift 0 S₀ ∪ lift 1 S₁) fun y hy ↦ ?_).trans ?_
      · rw [hfx]; dsimp [comp]; rw [handOr]
        have hy0 : G (fun j ↦ y (finProdFinEquiv (0, j))) = false :=
          (hS₀ _ fun j hj ↦
            hy _ (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j, hj, rfl⟩))).trans hg0
        have hy1 : G (fun j ↦ y (finProdFinEquiv (1, j))) = false :=
          (hS₁ _ fun j hj ↦
            hy _ (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, hj, rfl⟩))).trans hg1
        simp [hy0, hy1]
      · have h0_le : S₀.card ≤ certBit G false :=
          hc₀.trans_le (certificateComplexityAt_le_certificateComplexityFor hg0)
        have h1_le : S₁.card ≤ certBit G false :=
          hc₁.trans_le (certificateComplexityAt_le_certificateComplexityFor hg1)
        refine (Finset.card_union_le _ _).trans ?_
        simp only [lift, Finset.card_map]; omega
    · obtain ⟨hg2, hg3⟩ := Bool.or_eq_false_iff.mp h23
      refine (certificateComplexityAt_le (S := lift 2 S₂ ∪ lift 3 S₃) fun y hy ↦ ?_).trans ?_
      · rw [hfx]; dsimp [comp]; rw [handOr]
        have hy2 : G (fun j ↦ y (finProdFinEquiv (2, j))) = false :=
          (hS₂ _ fun j hj ↦
            hy _ (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j, hj, rfl⟩))).trans hg2
        have hy3 : G (fun j ↦ y (finProdFinEquiv (3, j))) = false :=
          (hS₃ _ fun j hj ↦
            hy _ (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, hj, rfl⟩))).trans hg3
        simp [hy2, hy3]
      · have h2_le : S₂.card ≤ certBit G false :=
          hc₂.trans_le (certificateComplexityAt_le_certificateComplexityFor hg2)
        have h3_le : S₃.card ≤ certBit G false :=
          hc₃.trans_le (certificateComplexityAt_le_certificateComplexityFor hg3)
        refine (Finset.card_union_le _ _).trans ?_
        simp only [lift, Finset.card_map]; omega
  · have hval := hfx
    dsimp [comp] at hval
    rw [handOr] at hval
    obtain ⟨h01, h23⟩ := Bool.and_eq_true_iff.mp hval
    let iL : Fin 4 := if G (blockIn 0) = true then 0 else 1
    let SL : Finset (Fin m) := if G (blockIn 0) = true then S₀ else S₁
    have hgL : G (blockIn iL) = true := by
      dsimp [iL]; split_ifs with h0
      · exact h0
      · rcases Bool.or_eq_true_iff.mp h01 with h | h <;> [exact (h0 h).elim; exact h]
    have hSL_cert : IsCertificate G (blockIn iL) SL ∧ SL.card ≤ certBit G true := by
      dsimp [iL, SL]; split_ifs with h0
      · exact ⟨hS₀, hc₀.trans_le (certificateComplexityAt_le_certificateComplexityFor h0)⟩
      · exact ⟨hS₁, hc₁.trans_le (certificateComplexityAt_le_certificateComplexityFor (by
          rcases Bool.or_eq_true_iff.mp h01 with h | h <;> [exact (h0 h).elim; exact h]))⟩
    let iR : Fin 4 := if G (blockIn 2) = true then 2 else 3
    let SR : Finset (Fin m) := if G (blockIn 2) = true then S₂ else S₃
    have hgR : G (blockIn iR) = true := by
      dsimp [iR]; split_ifs with h2
      · exact h2
      · rcases Bool.or_eq_true_iff.mp h23 with h | h <;> [exact (h2 h).elim; exact h]
    have hSR_cert : IsCertificate G (blockIn iR) SR ∧ SR.card ≤ certBit G true := by
      dsimp [iR, SR]; split_ifs with h2
      · exact ⟨hS₂, hc₂.trans_le (certificateComplexityAt_le_certificateComplexityFor h2)⟩
      · exact ⟨hS₃, hc₃.trans_le (certificateComplexityAt_le_certificateComplexityFor (by
          rcases Bool.or_eq_true_iff.mp h23 with h | h <;> [exact (h2 h).elim; exact h]))⟩
    refine (certificateComplexityAt_le (S := lift iL SL ∪ lift iR SR) fun y hy ↦ ?_).trans ?_
    · rw [hfx]; dsimp [comp]; rw [handOr]
      have hyL : G (fun j ↦ y (finProdFinEquiv (iL, j))) = true :=
        (hSL_cert.1 _ fun j hj ↦
          hy _ (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j, hj, rfl⟩))).trans hgL
      have hyR : G (fun j ↦ y (finProdFinEquiv (iR, j))) = true :=
        (hSR_cert.1 _ fun j hj ↦
          hy _ (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, hj, rfl⟩))).trans hgR
      have h01_y : (G (fun j ↦ y (finProdFinEquiv (0, j))) ||
          G (fun j ↦ y (finProdFinEquiv (1, j)))) = true := by
        dsimp [iL] at hyL; split_ifs at hyL <;> simp [hyL]
      have h23_y : (G (fun j ↦ y (finProdFinEquiv (2, j))) ||
          G (fun j ↦ y (finProdFinEquiv (3, j)))) = true := by
        dsimp [iR] at hyR; split_ifs at hyR <;> simp [hyR]
      simp [h01_y, h23_y]
    · refine (Finset.card_union_le _ _).trans ?_
      simp only [lift, Finset.card_map]
      have := hSL_cert.2; have := hSR_cert.2; omega

private lemma certBit_comp_equiv {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂) (f : BooleanFunction n₁)
    (b : Bool) : certBit (fun y : BitString n₂ ↦ f (y ∘ e)) b = certBit f b := by
  have hle : ∀ {a₁ a₂ : ℕ} (σ : Fin a₁ ≃ Fin a₂) (g : BooleanFunction a₁),
      certBit (fun y : BitString a₂ ↦ g (y ∘ σ)) b ≤ certBit g b := by
    intro a₁ a₂ σ g
    refine Finset.sup_le fun y hy ↦ ?_
    have hgy : g (y ∘ σ) = b := (Finset.mem_filter.mp hy).2
    obtain ⟨S, hS, hSc⟩ := exists_isCertificate_card_eq g (y ∘ σ)
    refine (certificateComplexityAt_le (S := S.map σ.toEmbedding) fun z hz ↦ ?_).trans ?_
    · exact hS (z ∘ σ) fun i hi ↦ hz (σ i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
    · rw [Finset.card_map]
      exact hSc.trans_le (certificateComplexityAt_le_certificateComplexityFor hgy)
  exact le_antisymm (hle e f) (by simpa [Function.comp_def] using hle e.symm fun y ↦ f (y ∘ e))

/-- **Lemma 5.10**:
For `k ≥ 1`, `f = (AND_2 ∘ OR_2)^{⊗ k}` on `n = 4^k` variables satisfies
`C_0(f) = C_1(f) = C(f) = 2^k` and `Rank(f) ≥ C(f)² / 4 + 1`
(hence `Rank(f) > C(f)` for `k ≥ 2`). -/
theorem lem_cert_not_ub {k : ℕ} (hk : 1 ≤ k) :
    certZero (iterComp andOrTwo k) = 2 ^ k ∧
      certOne (iterComp andOrTwo k) = 2 ^ k ∧
      cert (iterComp andOrTwo k) = 2 ^ k ∧
      (cert (iterComp andOrTwo k)) ^ 2 / 4 + 1 ≤ dtRank (iterComp andOrTwo k) := by
  have hub_b : ∀ (m : ℕ), m ≥ 1 → ∀ b : Bool, certBit (iterComp andOrTwo m) b ≤ 2 ^ m := by
    intro m hm
    induction m with
    | zero => simp at hm
    | succ m ihm =>
      cases m with
      | zero =>
        intro b
        rw [iterComp_one_eq, certBit_comp_equiv]
        have hpt := prop_depth_cert_tight (n := 2) (m := 2) (by omega) (by omega)
        cases b
        · exact hpt.2.2.1.le
        · exact hpt.2.2.2.1.le
      | succ m' =>
        intro b
        rw [iterComp_succ, certBit_comp_equiv]
        refine (certBit_comp_andOrTwo_le _ b).trans ?_
        exact (Nat.mul_le_mul_left 2 (ihm (by omega) b)).trans_eq (pow_succ' 2 (m' + 1)).symm
  have hcz_le : certZero (iterComp andOrTwo k) ≤ 2 ^ k := hub_b k hk false
  have hco_le : certOne (iterComp andOrTwo k) ≤ 2 ^ k := hub_b k hk true
  have hd_ao : dtDepth andOrTwo = 4 :=
    (prop_depth_cert_tight (n := 2) (m := 2) (by omega) (by omega)).2.2.2.2.trans
      (by rw [(prop_depth_cert_tight (n := 2) (m := 2) (by omega) (by omega)).2.2.1,
        (prop_depth_cert_tight (n := 2) (m := 2) (by omega) (by omega)).2.2.2.1])
  have hnc_ao : ¬ Function.IsConst andOrTwo := fun hc ↦ by
    have h0 : dtDepth andOrTwo = 0 := Cslib.DecisionTree.complexity_eq_zero_iff.mpr hc
    rw [hd_ao] at h0; omega
  have hd_iter : dtDepth (iterComp andOrTwo k) = 4 ^ k := by
    rw [(not_isConst_and_dtDepth_iterComp hnc_ao hk).2, hd_ao]
  have hprod_ge : 4 ^ k ≤ certZero (iterComp andOrTwo k) * certOne (iterComp andOrTwo k) :=
    hd_iter.symm.trans_le (prop_depth_cert (iterComp andOrTwo k)).2
  have h4eq : 2 ^ k * 2 ^ k = 4 ^ k := by
    rw [← Nat.mul_pow]
  have hcz_eq : certZero (iterComp andOrTwo k) = 2 ^ k := by
    by_contra hne
    have hlt : certZero (iterComp andOrTwo k) < 2 ^ k := lt_of_le_of_ne hcz_le hne
    have hmul_lt : certZero (iterComp andOrTwo k) * certOne (iterComp andOrTwo k) < 2 ^ k * 2 ^ k :=
      calc certZero (iterComp andOrTwo k) * certOne (iterComp andOrTwo k)
          ≤ certZero (iterComp andOrTwo k) * 2 ^ k := Nat.mul_le_mul_left _ hco_le
        _ < 2 ^ k * 2 ^ k := Nat.mul_lt_mul_of_pos_right hlt (by positivity)
    omega
  have hco_eq : certOne (iterComp andOrTwo k) = 2 ^ k := by
    by_contra hne
    have hlt : certOne (iterComp andOrTwo k) < 2 ^ k := lt_of_le_of_ne hco_le hne
    have hmul_lt : certZero (iterComp andOrTwo k) * certOne (iterComp andOrTwo k) < 2 ^ k * 2 ^ k :=
      calc certZero (iterComp andOrTwo k) * certOne (iterComp andOrTwo k)
          ≤ 2 ^ k * certOne (iterComp andOrTwo k) := Nat.mul_le_mul_right _ hcz_le
        _ < 2 ^ k * 2 ^ k := Nat.mul_lt_mul_of_pos_left hlt (by positivity)
    omega
  have hc_eq : cert (iterComp andOrTwo k) = 2 ^ k := by
    rw [cert_eq_max_certZero_certOne, hcz_eq, hco_eq, max_self]
  have hrk_lb := (corr_examples hk).2.1
  have hsq : (cert (iterComp andOrTwo k)) ^ 2 = 4 ^ k := by rw [hc_eq, sq, h4eq]
  exact ⟨hcz_eq, hco_eq, hc_eq, by rw [hsq]; exact hrk_lb⟩

/-! ## Section 7.2: `CONJ` and `(AND, OR)` Decision Trees -/

/-- Literal conjunction query `⋀_{(i, b) ∈ Q} (x_i = b)` in a `CONJ` decision tree. -/
abbrev LitConj (ι : Type*) : Type _ :=
  List (ι × Bool)

/-- Evaluates a literal conjunction `Q` on `x : ι → Bool`. -/
def evalLitConj {ι : Type*} (Q : LitConj ι) (x : ι → Bool) : Bool :=
  Q.all fun p ↦ x p.1 == p.2

/-- `CONJ` decision tree over variables `ι`, querying conjunctions of literals at internal nodes. -/
inductive ConjDTree (ι : Type*) where
  /-- Constant Boolean output leaf. -/
  | leaf (b : Bool) : ConjDTree ι
  /-- Query literal conjunction `Q`, branching to `ifFalse` on `0` and `ifTrue` on `1`. -/
  | node (Q : LitConj ι) (ifFalse ifTrue : ConjDTree ι) : ConjDTree ι

/-- Evaluation of a `ConjDTree`. -/
def ConjDTree.eval {ι : Type*} : ConjDTree ι → (ι → Bool) → Bool
  | .leaf b, _ => b
  | .node Q l r, x => cond (evalLitConj Q x) (r.eval x) (l.eval x)

/-- Depth of a `ConjDTree`. -/
def ConjDTree.depth {ι : Type*} : ConjDTree ι → ℕ
  | .leaf _ => 0
  | .node _ l r => max l.depth r.depth + 1

/-- Predicate asserting `T : ConjDTree ι` computes `f`. -/
def ConjDTree.Computes {ι : Type*} (T : ConjDTree ι) (f : (ι → Bool) → Bool) : Prop :=
  ∀ x, T.eval x = f x

/-- Query complexity `Depth_{∧̄}(f)` in the `CONJ` decision tree model. -/
noncomputable def conjDepth {ι : Type*} (f : (ι → Bool) → Bool) : ℕ :=
  sInf {d : ℕ | ∃ T : ConjDTree ι, T.Computes f ∧ T.depth = d}

/-- Query in an `(AND, OR)` decision tree: either an unnegated conjunction `⋀_{i ∈ S} x_i` or an
unnegated disjunction `⋁_{i ∈ S} x_i`. -/
inductive AndOrQuery (ι : Type*) where
  /-- Conjunction `⋀_{i ∈ S} x_i` of a subset of variables. -/
  | conj (vars : Finset ι) : AndOrQuery ι
  /-- Disjunction `⋁_{i ∈ S} x_i` of a subset of variables. -/
  | disj (vars : Finset ι) : AndOrQuery ι

/-- Evaluates an `AndOrQuery` on `x : ι → Bool`. -/
def AndOrQuery.eval {ι : Type*} : AndOrQuery ι → (ι → Bool) → Bool
  | .conj S, x => decide (∀ i ∈ S, x i = true)
  | .disj S, x => decide (∃ i ∈ S, x i = true)

/-- `(AND, OR)` decision tree over variables `ι`. -/
inductive AndOrDTree (ι : Type*) where
  /-- Constant Boolean output leaf. -/
  | leaf (b : Bool) : AndOrDTree ι
  /-- Query `Q : AndOrQuery ι`, branching to `ifFalse` on `0` and `ifTrue` on `1`. -/
  | node (Q : AndOrQuery ι) (ifFalse ifTrue : AndOrDTree ι) : AndOrDTree ι

/-- Evaluation of an `AndOrDTree`. -/
def AndOrDTree.eval {ι : Type*} : AndOrDTree ι → (ι → Bool) → Bool
  | .leaf b, _ => b
  | .node Q l r, x => cond (Q.eval x) (r.eval x) (l.eval x)

/-- Depth of an `AndOrDTree`. -/
def AndOrDTree.depth {ι : Type*} : AndOrDTree ι → ℕ
  | .leaf _ => 0
  | .node _ l r => max l.depth r.depth + 1

/-- Predicate asserting `T : AndOrDTree ι` computes `f`. -/
def AndOrDTree.Computes {ι : Type*} (T : AndOrDTree ι) (f : (ι → Bool) → Bool) : Prop :=
  ∀ x, T.eval x = f x

/-- Query complexity `Depth_{∧, ∨}(f)` in the `(AND, OR)` decision tree model. -/
noncomputable def andOrDepth {ι : Type*} (f : (ι → Bool) → Bool) : ℕ :=
  sInf {d : ℕ | ∃ T : AndOrDTree ι, T.Computes f ∧ T.depth = d}

private lemma conjDepth_le_depth {ι : Type*} {T : ConjDTree ι} {f : (ι → Bool) → Bool}
    (hT : T.Computes f) : conjDepth f ≤ T.depth :=
  Nat.sInf_le (s := {d : ℕ | ∃ T : ConjDTree ι, T.Computes f ∧ T.depth = d}) ⟨T, hT, rfl⟩

private lemma andOrDepth_le_depth {ι : Type*} {T : AndOrDTree ι} {f : (ι → Bool) → Bool}
    (hT : T.Computes f) : andOrDepth f ≤ T.depth :=
  Nat.sInf_le (s := {d : ℕ | ∃ T : AndOrDTree ι, T.Computes f ∧ T.depth = d}) ⟨T, hT, rfl⟩

private def simpleToConj {ι : Type*} : Cslib.DecisionTree ι Bool → ConjDTree ι
  | .leaf b => .leaf b
  | .node i l r => .node [(i, true)] (simpleToConj l) (simpleToConj r)

private lemma eval_simpleToConj {ι : Type*} (u : Cslib.DecisionTree ι Bool) (x : ι → Bool) :
    (simpleToConj u).eval x = u.eval x := by
  induction u with
  | leaf _ => rfl
  | node i l r ihl ihr =>
    dsimp [simpleToConj, ConjDTree.eval, evalLitConj]
    cases x i
    · exact ihl
    · exact ihr

private lemma exists_conjDTree_computes {ι : Type*} [Finite ι] (f : (ι → Bool) → Bool) :
    ∃ T : ConjDTree ι, T.Computes f ∧ T.depth = conjDepth f := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨t₀, ht₀, _⟩ := Cslib.DecisionTree.exists_computes f
  have hc₀ : (simpleToConj t₀).Computes f := fun x ↦ (eval_simpleToConj t₀ x).trans (ht₀ x)
  obtain ⟨T, hT, hd⟩ :=
    Nat.sInf_mem (s := {d : ℕ | ∃ T : ConjDTree ι, T.Computes f ∧ T.depth = d})
      ⟨(simpleToConj t₀).depth, simpleToConj t₀, hc₀, rfl⟩
  exact ⟨T, hT, hd⟩

private noncomputable def andOrToConj {ι : Type*} : AndOrDTree ι → ConjDTree ι
  | .leaf b => .leaf b
  | .node (.conj S) l r => .node (S.toList.map (·, true)) (andOrToConj l) (andOrToConj r)
  | .node (.disj S) l r => .node (S.toList.map (·, false)) (andOrToConj r) (andOrToConj l)

private lemma eval_andOrToConj {ι : Type*} (T : AndOrDTree ι) (x : ι → Bool) :
    (andOrToConj T).eval x = T.eval x := by
  induction T with
  | leaf _ => rfl
  | node Q l r ihl ihr =>
    cases Q with
    | conj S =>
      dsimp [andOrToConj, ConjDTree.eval, AndOrDTree.eval, AndOrQuery.eval]
      have hq : evalLitConj (S.toList.map (·, true)) x = decide (∀ i ∈ S, x i = true) := by
        rw [Bool.eq_iff_iff]
        simp [evalLitConj]
      rw [hq]; cases decide (∀ i ∈ S, x i = true) <;> simp [ihl, ihr]
    | disj S =>
      dsimp [andOrToConj, ConjDTree.eval, AndOrDTree.eval, AndOrQuery.eval]
      have hq : evalLitConj (S.toList.map (·, false)) x = !decide (∃ i ∈ S, x i = true) := by
        rw [Bool.eq_iff_iff]
        simp [evalLitConj]
      rw [hq]; cases decide (∃ i ∈ S, x i = true) <;> simp [ihl, ihr]

private lemma depth_andOrToConj {ι : Type*} (T : AndOrDTree ι) :
    (andOrToConj T).depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | node Q l r ihl ihr =>
    cases Q <;> simp [andOrToConj, ConjDTree.depth, AndOrDTree.depth, ihl, ihr, max_comm]

private def conjToAndOr {ι : Type*} [DecidableEq ι] : ConjDTree ι → AndOrDTree ι
  | .leaf b => .leaf b
  | .node Q l r =>
    let S₁ : Finset ι := ((Q.filter fun p ↦ p.2 == true).map Prod.fst).toFinset
    let S₀ : Finset ι := ((Q.filter fun p ↦ p.2 == false).map Prod.fst).toFinset
    let l' := conjToAndOr l
    let r' := conjToAndOr r
    .node (.conj S₁) l' (.node (.disj S₀) r' l')

private lemma eval_conjToAndOr {ι : Type*} [DecidableEq ι] (T : ConjDTree ι) (x : ι → Bool) :
    (conjToAndOr T).eval x = T.eval x := by
  induction T with
  | leaf _ => rfl
  | node Q l r ihl ihr =>
    dsimp [conjToAndOr, AndOrDTree.eval, ConjDTree.eval, AndOrQuery.eval]
    let S₁ : Finset ι := ((Q.filter fun p ↦ p.2 == true).map Prod.fst).toFinset
    let S₀ : Finset ι := ((Q.filter fun p ↦ p.2 == false).map Prod.fst).toFinset
    have hsplit : evalLitConj Q x =
        (decide (∀ i ∈ S₁, x i = true) && !decide (∃ i ∈ S₀, x i = true)) := by
      rw [Bool.eq_iff_iff]
      simp only [evalLitConj, List.all_eq_true, beq_iff_eq, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_exists, not_and,
        Bool.not_eq_true, S₁, S₀, List.mem_toFinset, List.mem_map, List.mem_filter, Prod.exists]
      refine ⟨fun h ↦ ⟨fun i ⟨a, b, ⟨hQ, hb⟩, hai⟩ ↦ hai ▸ (h (a, b) hQ).trans hb,
          fun i ⟨a, b, ⟨hQ, hb⟩, hai⟩ ↦ hai ▸ (h (a, b) hQ).trans hb⟩,
        fun ⟨h1, h0⟩ ⟨i, b⟩ hQ ↦ ?_⟩
      cases b
      · exact h0 i ⟨i, false, ⟨hQ, rfl⟩, rfl⟩
      · exact h1 i ⟨i, true, ⟨hQ, rfl⟩, rfl⟩
    rw [hsplit]
    cases decide (∀ i ∈ S₁, x i = true) <;> cases decide (∃ i ∈ S₀, x i = true) <;>
      simp [ihl, ihr]

private lemma depth_conjToAndOr_le {ι : Type*} [DecidableEq ι] (T : ConjDTree ι) :
    (conjToAndOr T).depth ≤ 2 * T.depth := by
  induction T with
  | leaf _ => simp [conjToAndOr, AndOrDTree.depth, ConjDTree.depth]
  | node Q l r ihl ihr =>
    simp only [conjToAndOr, AndOrDTree.depth, ConjDTree.depth]
    omega

/-- **Proposition 7.3** (`submission.tex:1161-1164`):
For every Boolean function `f : {0, 1}^ι → Bool`,
`Depth_{∧̄}(f) ≤ Depth_{∧, ∨}(f) ≤ 2 Depth_{∧̄}(f)`. -/
theorem prop_conj_andOr_depth {ι : Type*} [Finite ι] (f : (ι → Bool) → Bool) :
    conjDepth f ≤ andOrDepth f ∧ andOrDepth f ≤ 2 * conjDepth f := by
  classical
  obtain ⟨Tc, hTc, hdc⟩ := exists_conjDTree_computes f
  have hc_conj : (conjToAndOr Tc).Computes f :=
    fun x ↦ (eval_conjToAndOr Tc x).trans (hTc x)
  have hd_conj : (conjToAndOr Tc).depth ≤ 2 * conjDepth f :=
    (depth_conjToAndOr_le Tc).trans_eq (congrArg (2 * ·) hdc)
  obtain ⟨Tao, hTao, hdao⟩ :=
    Nat.sInf_mem (s := {d : ℕ | ∃ T : AndOrDTree ι, T.Computes f ∧ T.depth = d})
      ⟨(conjToAndOr Tc).depth, conjToAndOr Tc, hc_conj, rfl⟩
  refine ⟨?_, ?_⟩
  · have hc_ao : (andOrToConj Tao).Computes f :=
      fun x ↦ (eval_andOrToConj Tao x).trans (hTao x)
    exact (conjDepth_le_depth hc_ao).trans_eq ((depth_andOrToConj Tao).trans hdao)
  · exact (andOrDepth_le_depth hc_conj).trans hd_conj

/-! ### Theorem 7.4: `CONJ` Decision Tree Depth vs. Rank and Leaf Size -/

private def expandLitConj {ι : Type*} : LitConj ι → Cslib.DecisionTree ι Bool →
    Cslib.DecisionTree ι Bool → Cslib.DecisionTree ι Bool
  | [], _, t₁ => t₁
  | (i, false) :: rest, t₀, t₁ => .node i (expandLitConj rest t₀ t₁) t₀
  | (i, true) :: rest, t₀, t₁ => .node i t₀ (expandLitConj rest t₀ t₁)

private lemma eval_expandLitConj {ι : Type*} (Q : LitConj ι) (t₀ t₁ : Cslib.DecisionTree ι Bool)
    (x : ι → Bool) :
    (expandLitConj Q t₀ t₁).eval x = cond (evalLitConj Q x) (t₁.eval x) (t₀.eval x) := by
  induction Q with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, b⟩ := p
    cases b <;> cases hxi : x i <;> simp [expandLitConj, evalLitConj, hxi, ih]

private lemma rank_expandLitConj_le {ι : Type*} (Q : LitConj ι)
    (t₀ t₁ : Cslib.DecisionTree ι Bool) :
    (expandLitConj Q t₀ t₁).rank ≤ 1 + max t₀.rank t₁.rank := by
  induction Q with
  | nil =>
    dsimp [expandLitConj]
    have := le_max_right t₀.rank t₁.rank
    omega
  | cons p rest ih =>
    obtain ⟨i, b⟩ := p
    cases b <;>
      (dsimp [expandLitConj]; rw [Cslib.DecisionTree.rank_node]; split_ifs <;> omega)

private def conjToSimple {ι : Type*} : ConjDTree ι → Cslib.DecisionTree ι Bool
  | .leaf b => .leaf b
  | .node Q l r => expandLitConj Q (conjToSimple l) (conjToSimple r)

private lemma eval_conjToSimple {ι : Type*} (T : ConjDTree ι) (x : ι → Bool) :
    (conjToSimple T).eval x = T.eval x := by
  induction T with
  | leaf _ => rfl
  | node Q l r ihl ihr =>
    dsimp [conjToSimple, ConjDTree.eval]
    rw [eval_expandLitConj, ihl, ihr]

private lemma rank_conjToSimple_le {ι : Type*} (T : ConjDTree ι) :
    (conjToSimple T).rank ≤ T.depth := by
  induction T with
  | leaf _ => rfl
  | node Q l r ihl ihr =>
    dsimp [conjToSimple, ConjDTree.depth]
    exact (rank_expandLitConj_le Q _ _).trans (by omega)

/-- Lower bound of Theorem 7.4: `Rank(f) ≤ Depth_{∧̄}(f)` for every `f`. -/
theorem dtRank_le_conjDepth {ι : Type*} [Finite ι] (f : (ι → Bool) → Bool) :
    dtRank f ≤ conjDepth f := by
  obtain ⟨T, hT, hd⟩ := exists_conjDTree_computes f
  exact (PaperLib.DecisionTree.rankComplexity_le_rank
    (t := conjToSimple T) fun x ↦ (eval_conjToSimple T x).trans (hT x)).trans
    ((rank_conjToSimple_le T).trans_eq hd)

/-- Balanced tree splitting lemma (`submission.tex:1200-1211`): every binary decision tree `t` with
`s = t.leafCount ≥ 2` admits a path `Q : LitConj ι`, an extracted subtree `t_v`, and a pruned tree
`t_rem` such that:
1. `t.eval x = cond (evalLitConj Q x) (t_v.eval x) (t_rem.eval x)` for all `x`,
2. `t_v.leafCount ≤ (2 * s) / 3`, and
3. `t_rem.leafCount ≤ (2 * s) / 3`. -/
private lemma exists_balanced_conj_split {ι : Type*} (t : Cslib.DecisionTree ι Bool)
    (hs : 2 ≤ t.leafCount) :
    ∃ (Q : LitConj ι) (tv trem : Cslib.DecisionTree ι Bool),
      (∀ x, t.eval x = cond (evalLitConj Q x) (tv.eval x) (trem.eval x)) ∧
        tv.leafCount ≤ (2 * t.leafCount) / 3 ∧
        trem.leafCount ≤ (2 * t.leafCount) / 3 := by
  set B := (2 * t.leafCount) / 3
  suffices hwalk : ∀ (u : Cslib.DecisionTree ι Bool), B < u.leafCount →
      ∃ (Q : LitConj ι) (tv urem : Cslib.DecisionTree ι Bool),
        (∀ x, u.eval x = cond (evalLitConj Q x) (tv.eval x) (urem.eval x)) ∧
          tv.leafCount ≤ B ∧
          B < 2 * tv.leafCount ∧
          tv.leafCount + urem.leafCount = u.leafCount by
    have hB_lt_t : B < t.leafCount := by dsimp [B]; omega
    obtain ⟨Q, tv, trem, heval, htv_le, h2tv, hsum⟩ := hwalk t hB_lt_t
    refine ⟨Q, tv, trem, heval, htv_le, ?_⟩
    have h2s_lt : 2 * t.leafCount < 3 * (2 * tv.leafCount) := by
      dsimp [B] at h2tv
      omega
    omega
  intro u hu
  induction u with
  | leaf _ =>
    exfalso
    have hB_ge1 : 1 ≤ B := by dsimp [B]; omega
    simp [Cslib.DecisionTree.leafCount] at hu
    omega
  | node i l r ihl ihr =>
    have hulr : (Cslib.DecisionTree.node i l r).leafCount = l.leafCount + r.leafCount := by rfl
    by_cases hlr : r.leafCount ≤ l.leafCount
    · by_cases hlB : l.leafCount ≤ B
      · refine ⟨[(i, false)], l, r, fun x ↦ ?_, hlB, by omega, by rw [hulr]⟩
        dsimp [evalLitConj]; cases x i <;> simp
      · obtain ⟨Q, tv, lrem, heval, htv_le, h2tv, hsum⟩ := ihl (by omega)
        refine ⟨(i, false) :: Q, tv, .node i lrem r, fun x ↦ ?_, htv_le, h2tv, ?_⟩
        · rw [Cslib.DecisionTree.eval_node]
          cases hxi : x i
          · rw [Bool.cond_false, heval x]; simp [evalLitConj, hxi]
          · simp [evalLitConj, hxi, Cslib.DecisionTree.eval_node]
        · simp only [Cslib.DecisionTree.leafCount] at hsum ⊢; omega
    · by_cases hrB : r.leafCount ≤ B
      · refine ⟨[(i, true)], r, l, fun x ↦ ?_, hrB, by omega, by rw [hulr, add_comm]⟩
        dsimp [evalLitConj]; cases x i <;> simp
      · obtain ⟨Q, tv, rrem, heval, htv_le, h2tv, hsum⟩ := ihr (by omega)
        refine ⟨(i, true) :: Q, tv, .node i l rrem, fun x ↦ ?_, htv_le, h2tv, ?_⟩
        · rw [Cslib.DecisionTree.eval_node]
          cases hxi : x i
          · simp [evalLitConj, hxi, Cslib.DecisionTree.eval_node]
          · rw [Bool.cond_true, heval x]; simp [evalLitConj, hxi]
        · simp only [Cslib.DecisionTree.leafCount] at hsum ⊢; omega

private lemma exists_conjDTree_depth_le_logb_three_halves {ι : Type*} :
    ∀ (s : ℕ) (t : Cslib.DecisionTree ι Bool), t.leafCount ≤ s → 1 ≤ s →
      ∃ T : ConjDTree ι, (∀ x, T.eval x = t.eval x) ∧
        (T.depth : ℝ) ≤ Real.logb (3 / 2) (s : ℝ) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro t hts hs1
    by_cases ht1 : t.leafCount ≤ 1
    · cases t with
      | leaf b =>
        refine ⟨.leaf b, fun _ ↦ rfl, ?_⟩
        simp only [ConjDTree.depth, Nat.cast_zero]
        exact Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr hs1)
      | node _ l r =>
        have := l.leafCount_pos; have := r.leafCount_pos
        simp [Cslib.DecisionTree.leafCount] at ht1; omega
    · have hs2 : 2 ≤ t.leafCount := by omega
      obtain ⟨Q, tv, trem, heval, htv_le, htrem_le⟩ := exists_balanced_conj_split t hs2
      let s' := (2 * s) / 3
      have hs'_pos : 1 ≤ s' := by dsimp [s']; omega
      have hs'_lt : s' < s := by dsimp [s']; omega
      have hsub_le : (2 * t.leafCount) / 3 ≤ s' := Nat.div_le_div_right (by omega)
      obtain ⟨Tv, hTv_eval, hTv_d⟩ := ih s' hs'_lt tv (htv_le.trans hsub_le) hs'_pos
      obtain ⟨Trem, hTrem_eval, hTrem_d⟩ := ih s' hs'_lt trem (htrem_le.trans hsub_le) hs'_pos
      refine ⟨.node Q Trem Tv, fun x ↦ ?_, ?_⟩
      · dsimp [ConjDTree.eval]
        rw [heval x]
        cases evalLitConj Q x <;> simp [hTv_eval, hTrem_eval]
      · simp only [ConjDTree.depth, Nat.cast_add, Nat.cast_max, Nat.cast_one]
        have hmax_le : max (Trem.depth : ℝ) (Tv.depth : ℝ) ≤ Real.logb (3 / 2) (s' : ℝ) :=
          max_le hTrem_d hTv_d
        have hs'_real : (s' : ℝ) ≤ (2 / 3 : ℝ) * (s : ℝ) := by
          have hmul : 3 * s' ≤ 2 * s := Nat.mul_div_le (2 * s) 3
          have hmul_r : (3 : ℝ) * (s' : ℝ) ≤ (2 : ℝ) * (s : ℝ) := by exact_mod_cast hmul
          linarith
        have hs'_pos_r : (0 : ℝ) < (s' : ℝ) := Nat.cast_pos.mpr hs'_pos
        have hs_pos_r : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlog_step : Real.logb (3 / 2) ((2 / 3 : ℝ) * (s : ℝ)) =
            Real.logb (3 / 2) (s : ℝ) - 1 := by
          have h23 : (2 / 3 : ℝ) * (s : ℝ) = (s : ℝ) / (3 / 2 : ℝ) := by ring
          rw [h23, Real.logb_div hs_pos_r.ne' (by norm_num),
            Real.logb_self_eq_one (by norm_num)]
        have hlog_le : Real.logb (3 / 2) (s' : ℝ) ≤ Real.logb (3 / 2) (s : ℝ) - 1 :=
          (Real.logb_le_logb_of_le (by norm_num) hs'_pos_r hs'_real).trans_eq hlog_step
        linarith

/-- **Theorem 7.4** (, repaired with base-`3/2` logarithm matching
`D(s) ≤ 1 + D(⌊2s/3⌋)`):
For every Boolean function `f : {0, 1}^ι → Bool`,
`Rank(f) ≤ Depth_{∧̄}(f) ≤ log_{3/2} DTSize(f)`, and when `f` is non-constant,
`log₂ DTSize(f) ≤ Rank(f) * log₂(e * |ι| / Rank(f))`. -/
theorem thm_simple_conj_relation {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) :
    dtRank f ≤ conjDepth f ∧
      (conjDepth f : ℝ) ≤ Real.logb (3 / 2) (dtSize f : ℝ) ∧
      (¬ Function.IsConst f →
        Real.logb 2 (dtSize f : ℝ) ≤
          (dtRank f : ℝ) *
            Real.logb 2 (Real.exp 1 * (Fintype.card ι : ℝ) / (dtRank f : ℝ))) := by
  refine ⟨dtRank_le_conjDepth f, ?_, fun hf ↦ (prop_rank_size hf).2⟩
  obtain ⟨t, _, ht, hs⟩ := PaperLib.DecisionTree.exists_isReduced_computes_sizeComplexity f
  obtain ⟨T, hT_eval, hT_d⟩ :=
    exists_conjDTree_depth_le_logb_three_halves (dtSize f) t hs.le
      (PaperLib.DecisionTree.one_le_sizeComplexity f)
  have hcomp : T.Computes f := fun x ↦ (hT_eval x).trans (ht x)
  exact (Nat.cast_le.mpr (conjDepth_le_depth hcomp)).trans hT_d

/-! ### Exact-One-of-Three Counterexample to Base-`2` in Theorem 7.4 -/

/-- Exact-1-of-3 Boolean function `exactOneThree : BooleanFunction 3` (`1` iff Hamming weight is
`1`), witnessing `DTSize = 7` (`log₂ 7 < 3`) and `Depth_{∧̄} = 3`. -/
def exactOneThree : BooleanFunction 3 :=
  fun x ↦ decide (weight x = 1)

private lemma dtSize_exactOneThree_le_seven : dtSize exactOneThree ≤ 7 := by
  let t : Cslib.DecisionTree (Fin 3) Bool :=
    .node 0
      (.node 1
        (.node 2 (.leaf false) (.leaf true))
        (.node 2 (.leaf true) (.leaf false)))
      (.node 1
        (.node 2 (.leaf true) (.leaf false))
        (.leaf false))
  have ht : t.Computes exactOneThree := by
    intro x
    have hx : ∀ (b0 b1 b2 : Bool), x 0 = b0 → x 1 = b1 → x 2 = b2 →
        t.eval x = exactOneThree x := by
      intro b0 b1 b2 h0 h1 h2
      have hxeq : x = fun i : Fin 3 ↦ match i with | 0 => b0 | 1 => b1 | 2 => b2 := by
        ext i; fin_cases i <;> assumption
      subst hxeq
      cases b0 <;> cases b1 <;> cases b2 <;> rfl
    exact hx (x 0) (x 1) (x 2) rfl rfl rfl
  exact (PaperLib.DecisionTree.sizeComplexity_le_leafCount ht).trans_eq rfl

private def unitBit (a : Fin 3) : BitString 3 :=
  fun i ↦ decide (i = a)

private def pairBit (a b : Fin 3) : BitString 3 :=
  fun i ↦ decide (i = a ∨ i = b)

private lemma pairBit_comm (a b : Fin 3) : pairBit a b = pairBit b a := by
  ext i; simp [pairBit, or_comm]

private lemma exactOneThree_unitBit (a : Fin 3) : exactOneThree (unitBit a) = true := by
  fin_cases a <;> decide

private lemma exactOneThree_zero : exactOneThree (fun _ ↦ false) = false := by
  decide

private lemma exactOneThree_pairBit {a b : Fin 3} (hab : a ≠ b) :
    exactOneThree (pairBit a b) = false := by
  have h : ∀ x y : Fin 3, x ≠ y → exactOneThree (pairBit x y) = false := by decide
  exact h a b hab

private lemma evalLitConj_true_quad_of_units {Q : LitConj (Fin 3)} {a b : Fin 3} (hab : a ≠ b)
    (ha : evalLitConj Q (unitBit a) = true) (hb : evalLitConj Q (unitBit b) = true) :
    evalLitConj Q (fun _ ↦ false) = true ∧ evalLitConj Q (pairBit a b) = true := by
  simp only [evalLitConj, List.all_eq_true, beq_iff_eq] at ha hb ⊢
  refine ⟨fun ⟨i, v⟩ hQ ↦ ?_, fun ⟨i, v⟩ hQ ↦ ?_⟩
  · have h1 := ha (i, v) hQ
    have h2 := hb (i, v) hQ
    by_cases hia : i = a
    · subst hia
      have hv1 : true = v := by simpa [unitBit] using h1
      have hv2 : false = v := by simpa [unitBit, hab] using h2
      exact (Bool.false_ne_true (hv2.trans hv1.symm)).elim
    · simpa [unitBit, hia] using h1
  · have h1 := ha (i, v) hQ
    have h2 := hb (i, v) hQ
    by_cases hia : i = a
    · subst hia; simpa [pairBit, unitBit] using h1
    · by_cases hib : i = b
      · subst hib; simpa [pairBit, unitBit] using h2
      · simpa [pairBit, unitBit, hia, hib] using h1

private lemma evalLitConj_true_units_of_zero_and_pair {Q : LitConj (Fin 3)} {a b : Fin 3}
    (hz : evalLitConj Q (fun _ ↦ false) = true) (hp : evalLitConj Q (pairBit a b) = true) :
    evalLitConj Q (unitBit a) = true := by
  simp only [evalLitConj, List.all_eq_true, beq_iff_eq] at hz hp ⊢
  intro ⟨i, v⟩ hQ
  have h1 := hz (i, v) hQ
  have h2 := hp (i, v) hQ
  by_cases hia : i = a
  · subst hia; simpa [unitBit, pairBit] using h2
  · simpa [unitBit, hia] using h1

private lemma not_depth_le_one_on_parity_quad {T : ConjDTree (Fin 3)} (hd : T.depth ≤ 1)
    {a b : Fin 3} (hab : a ≠ b)
    (hea : T.eval (unitBit a) = true) (heb : T.eval (unitBit b) = true)
    (hz : T.eval (fun _ ↦ false) = false) (hp : T.eval (pairBit a b) = false) : False := by
  cases T with
  | leaf v =>
    dsimp [ConjDTree.eval] at hea hz
    exact Bool.false_ne_true (hz.symm.trans hea)
  | node Q l r =>
    simp only [ConjDTree.depth] at hd
    cases l with
    | node _ _ _ => simp [ConjDTree.depth] at hd
    | leaf bl =>
      cases r with
      | node _ _ _ => simp [ConjDTree.depth] at hd
      | leaf br =>
        dsimp [ConjDTree.eval] at hea heb hz hp
        cases bl <;> cases br
        · cases evalLitConj Q (unitBit a) <;> simp at hea
        · have hqa : evalLitConj Q (unitBit a) = true := by
            cases h : evalLitConj Q (unitBit a) <;> simp_all
          have hqb : evalLitConj Q (unitBit b) = true := by
            cases h : evalLitConj Q (unitBit b) <;> simp_all
          have hqz := (evalLitConj_true_quad_of_units hab hqa hqb).1
          rw [hqz] at hz; simp at hz
        · have hqz : evalLitConj Q (fun _ ↦ false) = true := by
            cases h : evalLitConj Q (fun _ ↦ false) <;> simp_all
          have hqp : evalLitConj Q (pairBit a b) = true := by
            cases h : evalLitConj Q (pairBit a b) <;> simp_all
          have hqa := evalLitConj_true_units_of_zero_and_pair hqz hqp
          rw [hqa] at hea; simp at hea
        · cases evalLitConj Q (fun _ ↦ false) <;> simp at hz

private lemma not_depth_le_one_on_pair_and_triad {T : ConjDTree (Fin 3)} (hd : T.depth ≤ 1)
    {a b : Fin 3} (hab : a ≠ b)
    (hea : T.eval (unitBit a) = true) (heb : T.eval (unitBit b) = true)
    (h01 : T.eval (pairBit 0 1) = false) (h02 : T.eval (pairBit 0 2) = false)
    (h12 : T.eval (pairBit 1 2) = false) : False := by
  cases T with
  | leaf v =>
    dsimp [ConjDTree.eval] at hea h01
    exact Bool.false_ne_true (h01.symm.trans hea)
  | node Q l r =>
    simp only [ConjDTree.depth] at hd
    cases l with
    | node _ _ _ => simp [ConjDTree.depth] at hd
    | leaf bl =>
      cases r with
      | node _ _ _ => simp [ConjDTree.depth] at hd
      | leaf br =>
        have hpab : (ConjDTree.node Q (.leaf bl) (.leaf br)).eval (pairBit a b) = false := by
          fin_cases a <;> fin_cases b
          · exact (hab rfl).elim
          · exact h01
          · exact h02
          · rw [pairBit_comm]; exact h01
          · exact (hab rfl).elim
          · exact h12
          · rw [pairBit_comm]; exact h02
          · rw [pairBit_comm]; exact h12
          · exact (hab rfl).elim
        dsimp [ConjDTree.eval] at hea heb h01 h02 h12 hpab
        cases bl <;> cases br
        · cases evalLitConj Q (unitBit a) <;> simp at hea
        · have hqa : evalLitConj Q (unitBit a) = true := by
            cases h : evalLitConj Q (unitBit a) <;> simp_all
          have hqb : evalLitConj Q (unitBit b) = true := by
            cases h : evalLitConj Q (unitBit b) <;> simp_all
          have hqp := (evalLitConj_true_quad_of_units hab hqa hqb).2
          rw [hqp] at hpab; simp at hpab
        · have hq01 : evalLitConj Q (pairBit 0 1) = true := by
            cases h : evalLitConj Q (pairBit 0 1) <;> simp_all
          have hq02 : evalLitConj Q (pairBit 0 2) = true := by
            cases h : evalLitConj Q (pairBit 0 2) <;> simp_all
          have hq12 : evalLitConj Q (pairBit 1 2) = true := by
            cases h : evalLitConj Q (pairBit 1 2) <;> simp_all
          have hq_nil : evalLitConj Q (unitBit a) = true := by
            simp only [evalLitConj, List.all_eq_true, beq_iff_eq] at hq01 hq02 hq12 ⊢
            intro ⟨i, v⟩ hQ
            have u1 := hq01 (i, v) hQ
            have u2 := hq02 (i, v) hQ
            have u3 := hq12 (i, v) hQ
            fin_cases i <;> dsimp only at u1 u2 u3
            · exact absurd (u3.trans u1.symm) (by decide)
            · exact absurd (u2.trans u1.symm) (by decide)
            · exact absurd (u1.trans u2.symm) (by decide)
          rw [hq_nil] at hea; simp at hea
        · cases evalLitConj Q (pairBit 0 1) <;> simp at h01

private lemma three_le_conjDepth_exactOneThree : 3 ≤ conjDepth exactOneThree := by
  obtain ⟨T, hT, hd⟩ := exists_conjDTree_computes exactOneThree
  rw [← hd]
  by_contra! hlt
  cases T with
  | leaf v =>
    have h0 := (hT (fun _ ↦ false)).trans exactOneThree_zero
    have h1 := (hT (unitBit 0)).trans (exactOneThree_unitBit 0)
    dsimp [ConjDTree.eval] at h0 h1
    exact Bool.false_ne_true (h0.symm.trans h1)
  | node Q l r =>
    simp only [ConjDTree.depth] at hlt
    have hdl : l.depth ≤ 1 := by omega
    have hdr : r.depth ≤ 1 := by omega
    let q0 := evalLitConj Q (unitBit 0)
    let q1 := evalLitConj Q (unitBit 1)
    let q2 := evalLitConj Q (unitBit 2)
    have htwo : ∃ a b : Fin 3, a ≠ b ∧ evalLitConj Q (unitBit a) = evalLitConj Q (unitBit b) := by
      cases h0 : q0 <;> cases h1 : q1 <;> cases h2 : q2
      · exact ⟨0, 1, by decide, h0.trans h1.symm⟩
      · exact ⟨0, 1, by decide, h0.trans h1.symm⟩
      · exact ⟨0, 2, by decide, h0.trans h2.symm⟩
      · exact ⟨1, 2, by decide, h1.trans h2.symm⟩
      · exact ⟨1, 2, by decide, h1.trans h2.symm⟩
      · exact ⟨0, 2, by decide, h0.trans h2.symm⟩
      · exact ⟨0, 1, by decide, h0.trans h1.symm⟩
      · exact ⟨0, 1, by decide, h0.trans h1.symm⟩
    obtain ⟨a, b, hab, hqab⟩ := htwo
    cases hqa : evalLitConj Q (unitBit a)
    · have hqb : evalLitConj Q (unitBit b) = false := hqab.symm.trans hqa
      have hla : l.eval (unitBit a) = true := by
        have := (hT (unitBit a)).trans (exactOneThree_unitBit a)
        dsimp [ConjDTree.eval] at this; rwa [hqa, Bool.cond_false] at this
      have hlb : l.eval (unitBit b) = true := by
        have := (hT (unitBit b)).trans (exactOneThree_unitBit b)
        dsimp [ConjDTree.eval] at this; rwa [hqb, Bool.cond_false] at this
      cases hqz : evalLitConj Q (fun _ ↦ false)
      · cases hqp : evalLitConj Q (pairBit a b)
        · have hlz : l.eval (fun _ ↦ false) = false := by
            have := (hT (fun _ ↦ false)).trans exactOneThree_zero
            dsimp [ConjDTree.eval] at this; rwa [hqz, Bool.cond_false] at this
          have hlp : l.eval (pairBit a b) = false := by
            have := (hT (pairBit a b)).trans (exactOneThree_pairBit hab)
            dsimp [ConjDTree.eval] at this; rwa [hqp, Bool.cond_false] at this
          exact not_depth_le_one_on_parity_quad hdl hab hla hlb hlz hlp
        · have hhas_b : ∃ p ∈ Q, p.1 = b ∧ p.2 = true := by
            by_contra! hall
            have htrue_a : evalLitConj Q (unitBit a) = true := by
              simp only [evalLitConj, List.all_eq_true, beq_iff_eq] at hqp ⊢
              intro ⟨i, v⟩ hQ
              have hp_iv := hqp (i, v) hQ
              by_cases hib : i = b
              · subst hib
                have hv_t : true = v := by simpa [pairBit] using hp_iv
                exact (hall (i, v) hQ rfl hv_t.symm).elim
              · have heq_i : unitBit a i = pairBit a b i := by
                  by_cases hia : i = a <;> simp [unitBit, pairBit, hia, hib]
                rwa [heq_i]
            exact Bool.false_ne_true (hqa.symm.trans htrue_a)
          have hex_c : ∀ x y : Fin 3, x ≠ y → ∃ c : Fin 3, x ≠ c ∧ y ≠ c := by decide
          obtain ⟨c, hac, hbc⟩ := hex_c a b hab
          have hfalse_of_xb0 : ∀ x : BitString 3, x b = false → evalLitConj Q x = false :=
            fun x hxb ↦ by
              obtain ⟨⟨i, v⟩, hQ, rfl, rfl⟩ := hhas_b
              rw [← Bool.not_eq_true]
              simp only [evalLitConj, List.all_eq_true, beq_iff_eq, not_forall]
              exact ⟨(i, true), hQ, by simp [hxb]⟩
          have hqc : evalLitConj Q (unitBit c) = false :=
            hfalse_of_xb0 _ (by simp [unitBit, hbc])
          have hqac : evalLitConj Q (pairBit a c) = false :=
            hfalse_of_xb0 _ (by simp [pairBit, hbc, hab.symm])
          have hlc : l.eval (unitBit c) = true := by
            have := (hT (unitBit c)).trans (exactOneThree_unitBit c)
            dsimp [ConjDTree.eval] at this; rwa [hqc, Bool.cond_false] at this
          have hlz : l.eval (fun _ ↦ false) = false := by
            have := (hT (fun _ ↦ false)).trans exactOneThree_zero
            dsimp [ConjDTree.eval] at this; rwa [hqz, Bool.cond_false] at this
          have hlac : l.eval (pairBit a c) = false := by
            have := (hT (pairBit a c)).trans (exactOneThree_pairBit hac)
            dsimp [ConjDTree.eval] at this; rwa [hqac, Bool.cond_false] at this
          exact not_depth_le_one_on_parity_quad hdl hac hla hlc hlz hlac
      · have hhas_af : (a, false) ∈ Q := by
          by_contra hnot
          have htrue_a : evalLitConj Q (unitBit a) = true := by
            simp only [evalLitConj, List.all_eq_true, beq_iff_eq] at hqz ⊢
            intro ⟨i, v⟩ hQ
            have hz_iv := hqz (i, v) hQ
            subst hz_iv
            by_cases hia : i = a
            · subst hia; exact (hnot hQ).elim
            · simp [unitBit, hia]
          exact Bool.false_ne_true (hqa.symm.trans htrue_a)
        have hhas_bf : (b, false) ∈ Q := by
          by_contra hnot
          have htrue_b : evalLitConj Q (unitBit b) = true := by
            simp only [evalLitConj, List.all_eq_true, beq_iff_eq] at hqz ⊢
            intro ⟨i, v⟩ hQ
            have hz_iv := hqz (i, v) hQ
            subst hz_iv
            by_cases hib : i = b
            · subst hib; exact (hnot hQ).elim
            · simp [unitBit, hib]
          exact Bool.false_ne_true (hqb.symm.trans htrue_b)
        have hpair_false : ∀ u v : Fin 3, u ≠ v → evalLitConj Q (pairBit u v) = false :=
          fun u v huv ↦ by
            have hit_lem : ∀ x y u' v' : Fin 3, x ≠ y → u' ≠ v' →
                x = u' ∨ x = v' ∨ y = u' ∨ y = v' := by decide
            have hit := hit_lem a b u v hab huv
            rw [← Bool.not_eq_true]
            simp only [evalLitConj, List.all_eq_true, beq_iff_eq, not_forall]
            rcases hit with rfl | rfl | rfl | rfl
            · exact ⟨(a, false), hhas_af, by simp [pairBit]⟩
            · exact ⟨(a, false), hhas_af, by simp [pairBit]⟩
            · exact ⟨(b, false), hhas_bf, by simp [pairBit]⟩
            · exact ⟨(b, false), hhas_bf, by simp [pairBit]⟩
        have hl_pair : ∀ u v : Fin 3, u ≠ v → l.eval (pairBit u v) = false := fun u v huv ↦ by
          have := (hT (pairBit u v)).trans (exactOneThree_pairBit huv)
          dsimp [ConjDTree.eval] at this
          rwa [hpair_false u v huv, Bool.cond_false] at this
        exact not_depth_le_one_on_pair_and_triad hdl hab hla hlb
          (hl_pair 0 1 (by decide)) (hl_pair 0 2 (by decide)) (hl_pair 1 2 (by decide))
    · have hqb : evalLitConj Q (unitBit b) = true := hqab.symm.trans hqa
      obtain ⟨hqz, hqp⟩ := evalLitConj_true_quad_of_units hab hqa hqb
      have hra : r.eval (unitBit a) = true := by
        have := (hT (unitBit a)).trans (exactOneThree_unitBit a)
        dsimp [ConjDTree.eval] at this; rwa [hqa, Bool.cond_true] at this
      have hrb : r.eval (unitBit b) = true := by
        have := (hT (unitBit b)).trans (exactOneThree_unitBit b)
        dsimp [ConjDTree.eval] at this; rwa [hqb, Bool.cond_true] at this
      have hrz : r.eval (fun _ ↦ false) = false := by
        have := (hT (fun _ ↦ false)).trans exactOneThree_zero
        dsimp [ConjDTree.eval] at this; rwa [hqz, Bool.cond_true] at this
      have hrp : r.eval (pairBit a b) = false := by
        have := (hT (pairBit a b)).trans (exactOneThree_pairBit hab)
        dsimp [ConjDTree.eval] at this; rwa [hqp, Bool.cond_true] at this
      exact not_depth_le_one_on_parity_quad hdr hab hra hrb hrz hrp

/-- Counterexample for `## Formalization Notes` on Theorem 7.4: `exactOneThree : BooleanFunction 3`
has `DTSize(exactOneThree) ≤ 7` (`log₂ DTSize < 3`) and `Depth_{∧̄}(exactOneThree) = 3`, so
`¬ ((Depth_{∧̄}(exactOneThree) : ℝ) ≤ Real.logb 2 (DTSize(exactOneThree) : ℝ))` when base `2` is
written instead of base `3 / 2`. -/
theorem exactOneThree_conj_counterexample :
    dtSize exactOneThree ≤ 7 ∧
      conjDepth exactOneThree = 3 ∧
      ¬ ((conjDepth exactOneThree : ℝ) ≤ Real.logb 2 (dtSize exactOneThree : ℝ)) := by
  have hs7 := dtSize_exactOneThree_le_seven
  have hc_ge3 := three_le_conjDepth_exactOneThree
  have hc_le3 : conjDepth exactOneThree ≤ 3 := by
    obtain ⟨t₃, ht₃, hd₃⟩ := Cslib.DecisionTree.exists_computes exactOneThree
    have hc₃ : (simpleToConj t₃).Computes exactOneThree :=
      fun x ↦ (eval_simpleToConj t₃ x).trans (ht₃ x)
    have hdepth_eq : ∀ u : Cslib.DecisionTree (Fin 3) Bool, (simpleToConj u).depth = u.depth := by
      intro u; induction u with
      | leaf _ => rfl
      | node _ _ _ ihl ihr => simp [simpleToConj, ConjDTree.depth, ihl, ihr]
    exact (conjDepth_le_depth hc₃).trans
      ((hdepth_eq t₃).trans_le (hd₃.trans_eq (Fintype.card_fin 3)))
  have hc_eq3 : conjDepth exactOneThree = 3 := le_antisymm hc_le3 hc_ge3
  refine ⟨hs7, hc_eq3, ?_⟩
  rw [hc_eq3, Nat.cast_ofNat]
  intro hbad
  have hs_pos : (0 : ℝ) < (dtSize exactOneThree : ℝ) :=
    Nat.cast_pos.mpr (PaperLib.DecisionTree.one_le_sizeComplexity exactOneThree)
  have h8 : 8 ≤ dtSize exactOneThree := by
    have hpow := (Real.le_logb_iff_rpow_le (by norm_num) hs_pos).mp hbad
    norm_num at hpow
    exact hpow
  omega

end Papers.arxiv_2209_12877
