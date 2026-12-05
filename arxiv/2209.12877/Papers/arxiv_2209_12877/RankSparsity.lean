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

public import CslibFrontier.Computability.DecisionTree.Granularity
public import Papers.arxiv_2209_12877.NaturalAndTribes

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 2.3 & Section 5.1: Rank, Depth, Subcube Kill Number, and Fourier Sparsity

Formalizes Proposition 2.3 and Section 5.1 (*Relation between Rank
and Depth*) of Yogesh Dahiya and Meena Mahajan, *"On (Simple) Decision Tree Rank"*
(`arXiv:2209.12877`), under standard Lean axioms:

* Proposition 2.3 (`prop_depth_sparsity`): `log₂ spar(f) ≤ log₂ DTSize(f) + Depth(f) ≤ 2 Depth(f)`.
* Lemma 5.1 (`lemma_kill`): `K(f) ≤ max_J K(f|J) ≤ Rank(f)`.
* Theorem 5.2 (`thm_rank_sparsity_depth`, `thm_rank_nonemptySparsity_depth`,
  `thm_rank_pmSparsity_depth`, plus `parityFn_sparsity_tightness`):
  `Depth(f) ≤ Rank(f) * (1 + log₂ spar(f))` and sharp nonempty/`±1` variants.
-/

public section

open scoped BigOperators
open PaperLib Cslib Cslib.BitString Cslib.QueryComplexity

namespace Papers.arxiv_2209_12877

/-! ## Proposition 2.3: Sparsity, Leaf Size, and Depth -/

/-- **Proposition 2.3** (, O'Donnell Proposition 3.16):
For every Boolean function `f : {0, 1}^ι → Bool`,
`log₂ spar(f) ≤ log₂ DTSize(f) + Depth(f) ≤ 2 Depth(f)`. -/
theorem prop_depth_sparsity {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) :
    Real.logb 2 (spar f : ℝ) ≤ Real.logb 2 (dtSize f : ℝ) + (dtDepth f : ℝ) ∧
      Real.logb 2 (dtSize f : ℝ) + (dtDepth f : ℝ) ≤ 2 * (dtDepth f : ℝ) := by
  classical
  have hs_pos : (0 : ℝ) < (dtSize f : ℝ) :=
    Nat.cast_pos.mpr (PaperLib.DecisionTree.one_le_sizeComplexity f)
  have hs_ge1 : (1 : ℝ) ≤ (dtSize f : ℝ) :=
    Nat.one_le_cast.mpr (PaperLib.DecisionTree.one_le_sizeComplexity f)
  have hlog_s_le_d : Real.logb 2 (dtSize f : ℝ) ≤ (dtDepth f : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hs_pos, Real.rpow_natCast]
    exact_mod_cast PaperLib.DecisionTree.sizeComplexity_le_two_pow_complexity f
  refine ⟨?_, by linarith⟩
  rcases Nat.eq_zero_or_pos (spar f) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.logb_zero]
    have hlog_nonneg : 0 ≤ Real.logb 2 (dtSize f : ℝ) := Real.logb_nonneg (by norm_num) hs_ge1
    have hd_nonneg : (0 : ℝ) ≤ (dtDepth f : ℝ) := Nat.cast_nonneg _
    linarith
  · obtain ⟨t₁, _, ht₁, hs₁⟩ := PaperLib.DecisionTree.exists_isReduced_computes_sizeComplexity f
    obtain ⟨t₂, ht₂, hd₂⟩ := Cslib.DecisionTree.exists_computes_depth_eq_complexity f
    have hl1 : ∑ S : Finset ι, |boolFourierCoeff f S| ≤ (dtSize f : ℝ) := by
      have hspec := Cslib.DecisionTree.sum_abs_fourierCoeff_le_leafCount
        (fun b : Bool ↦ bitVal ℝ b) (fun b ↦ by cases b <;> simp) t₁
      have heq_f : (fun x ↦ bitVal ℝ (t₁.eval x)) = fun x ↦ bitVal ℝ (f x) :=
        funext fun x ↦ congrArg (bitVal ℝ) (ht₁ x)
      rw [heq_f, hs₁] at hspec
      simp_rw [boolFourierCoeff_eq_fourierCoeff]
      exact hspec
    have hgran : ∀ S ∈ fourierSupport f,
        (1 : ℝ) ≤ (2 : ℝ) ^ dtDepth f * |boolFourierCoeff f S| := by
      intro S hS
      have hne0 := mem_fourierSupport_iff.mp hS
      obtain ⟨m, hm⟩ := Cslib.DecisionTree.exists_fourierCoeff_eq_intCast_div_two_pow_depth
        (fun b : Bool ↦ (b.toNat : ℤ)) t₂ S
      have heq_f : (fun x ↦ ((t₂.eval x).toNat : ℤ) |> (Int.cast : ℤ → ℝ)) =
          fun x ↦ bitVal ℝ (f x) := funext fun x ↦ by
        rw [ht₂ x]
        cases f x <;> simp
      change fourierCoeff (fun x ↦ (((t₂.eval x).toNat : ℤ) : ℝ)) S = _ at hm
      rw [heq_f, hd₂, ← boolFourierCoeff_eq_fourierCoeff f S] at hm
      dsimp only [dtDepth] at hm ⊢
      have hm_ne : m ≠ 0 := fun hmz ↦ hne0 (by rw [hm, hmz, Int.cast_zero, zero_div])
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ Cslib.DecisionTree.complexity f := by positivity
      rw [hm, abs_div, abs_of_pos h2pos, mul_div_cancel₀ _ h2pos.ne']
      exact_mod_cast Int.one_le_abs hm_ne
    have hspar_le : (spar f : ℝ) ≤ (dtSize f : ℝ) * (2 : ℝ) ^ dtDepth f := by
      calc (spar f : ℝ)
          = ∑ _S ∈ fourierSupport f, (1 : ℝ) := by
            dsimp only [spar]
            rw [← card_fourierSupport]
            simp
        _ ≤ ∑ S ∈ fourierSupport f,
              (2 : ℝ) ^ dtDepth f * |boolFourierCoeff f S| :=
            Finset.sum_le_sum hgran
        _ ≤ ∑ S : Finset ι,
              (2 : ℝ) ^ dtDepth f * |boolFourierCoeff f S| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity
        _ = (2 : ℝ) ^ dtDepth f * ∑ S : Finset ι,
              |boolFourierCoeff f S| := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 : ℝ) ^ dtDepth f * (dtSize f : ℝ) :=
            mul_le_mul_of_nonneg_left hl1 (by positivity)
        _ = (dtSize f : ℝ) * (2 : ℝ) ^ dtDepth f := mul_comm _ _
    have hspar_pos : (0 : ℝ) < (spar f : ℝ) := Nat.cast_pos.mpr hpos
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hspar_pos hspar_le
    rw [Real.logb_mul hs_pos.ne' (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    exact hlog

/-! ## Section 5.1: Subcube Kill Number and Rank–Sparsity–Depth Bound -/

private lemma subcube_restrict_eq {ι α : Type*} [DecidableEq ι] (f : (ι → Bool) → α)
    (J : Subcube ι) :
    J.restrict f = subcubeRestrict f J.fixedSet J.assign := by
  funext y
  let x : ι → Bool := fun i ↦ if hi : i ∈ J.fixedSet then J.assign ⟨i, hi⟩ else y ⟨i, hi⟩
  exact (Subcube.restrict_congr_arg f J y (x := x)
    (fun i ↦ dite_eq_left i.2) (fun j ↦ dite_eq_right j.2)).trans
    (subcubeRestrict_congr_arg f J.fixedSet J.assign y (x := x)
      (fun i ↦ dite_eq_left i.2) (fun j ↦ dite_eq_right j.2)).symm

private lemma exists_killing_subcube_of_isReducedAux {α : Type*}
    {seen : Set α} {t : Cslib.DecisionTree α Bool}
    (ht : PaperLib.DecisionTree.IsReducedAux seen t) :
    ∃ (J : Subcube α) (c : Bool),
      Disjoint (J.fixedSet : Set α) seen ∧ J.codim ≤ t.rank ∧
        ∀ x : α → Bool, (∀ i : J.fixedSet, x i.1 = J.assign i) → t.eval x = c := by
  classical
  induction t generalizing seen with
  | leaf c =>
    exact ⟨Subcube.empty α, c, by simp, by simp, fun _ _ ↦ rfl⟩
  | node i l r ihl ihr =>
    obtain ⟨hi_not, hfl, hfr⟩ := ht
    by_cases hlr : l.rank ≤ r.rank
    · obtain ⟨J₀, c, hdisj₀, hcodim₀, heval₀⟩ := ihl hfl
      have hi_not_J₀ : i ∉ J₀.fixedSet := fun hiJ ↦
        Set.disjoint_left.mp hdisj₀ hiJ (Set.mem_insert i seen)
      let J : Subcube α :=
        { fixedSet := insert i J₀.fixedSet
          assign := fun j ↦
            if h : j.1 = i then false
            else J₀.assign ⟨j.1, by
              rcases Finset.mem_insert.mp j.2 with hji | hj₀
              · exact (h hji).elim
              · exact hj₀⟩ }
      refine ⟨J, c, ?_, ?_, fun x hx ↦ ?_⟩
      · rw [Finset.coe_insert, Set.disjoint_insert_left]
        exact ⟨hi_not, hdisj₀.mono_right (Set.subset_insert i seen)⟩
      · dsimp [J]
        rw [Subcube.codim_mk, Finset.card_insert_of_notMem hi_not_J₀]
        have hmin := PaperLib.DecisionTree.one_add_min_rank_le_rank_node i l r
        rw [min_eq_left hlr] at hmin
        rw [Subcube.codim_eq_card_fixedSet] at hcodim₀
        omega
      · have hxi : x i = false := by
          have := hx ⟨i, Finset.mem_insert_self i J₀.fixedSet⟩
          simpa [J] using this
        rw [Cslib.DecisionTree.eval_node, hxi, Bool.cond_false]
        refine heval₀ x fun k ↦ ?_
        have hk := hx ⟨k.1, Finset.mem_insert_of_mem k.2⟩
        have hkne : k.1 ≠ i := fun he ↦ hi_not_J₀ (he ▸ k.2)
        simpa [J, hkne] using hk
    · obtain ⟨J₀, c, hdisj₀, hcodim₀, heval₀⟩ := ihr hfr
      have hi_not_J₀ : i ∉ J₀.fixedSet := fun hiJ ↦
        Set.disjoint_left.mp hdisj₀ hiJ (Set.mem_insert i seen)
      let J : Subcube α :=
        { fixedSet := insert i J₀.fixedSet
          assign := fun j ↦
            if h : j.1 = i then true
            else J₀.assign ⟨j.1, by
              rcases Finset.mem_insert.mp j.2 with hji | hj₀
              · exact (h hji).elim
              · exact hj₀⟩ }
      refine ⟨J, c, ?_, ?_, fun x hx ↦ ?_⟩
      · rw [Finset.coe_insert, Set.disjoint_insert_left]
        exact ⟨hi_not, hdisj₀.mono_right (Set.subset_insert i seen)⟩
      · dsimp [J]
        rw [Subcube.codim_mk, Finset.card_insert_of_notMem hi_not_J₀]
        have hmin := PaperLib.DecisionTree.one_add_min_rank_le_rank_node i l r
        rw [min_eq_right (Nat.le_of_not_le hlr)] at hmin
        rw [Subcube.codim_eq_card_fixedSet] at hcodim₀
        omega
      · have hxi : x i = true := by
          have := hx ⟨i, Finset.mem_insert_self i J₀.fixedSet⟩
          simpa [J] using this
        rw [Cslib.DecisionTree.eval_node, hxi, Bool.cond_true]
        refine heval₀ x fun k ↦ ?_
        have hk := hx ⟨k.1, Finset.mem_insert_of_mem k.2⟩
        have hkne : k.1 ≠ i := fun he ↦ hi_not_J₀ (he ▸ k.2)
        simpa [J, hkne] using hk

/-- For every Boolean function `g` on a finite coordinate set `α`, `K(g) ≤ Rank(g)`. -/
theorem subcubeKillNumber_le_dtRank {α : Type*} [Finite α] [DecidableEq α]
    (g : (α → Bool) → Bool) : subcubeKillNumber g ≤ dtRank g := by
  obtain ⟨t, hred, hc, hr⟩ := PaperLib.DecisionTree.exists_isReduced_computes_rankComplexity g
  obtain ⟨J, c, _, hcodim, heval⟩ := exists_killing_subcube_of_isReducedAux hred
  have hconst : Function.IsConst (J.restrict g) :=
    Subcube.isConst_restrict_of_forall_eq fun x hx ↦ (hc x).symm.trans (heval x hx)
  exact (subcubeKillNumber_le_of_isConst hconst).trans (hcodim.trans_eq hr)

private lemma pullConst_subcube_equiv {γ δ : Type*} [DecidableEq γ] [DecidableEq δ] (σ : γ ≃ δ)
    (h : (γ → Bool) → Bool) (J : Subcube γ) (hJ : Function.IsConst (J.restrict h)) :
    ∃ J' : Subcube δ,
      Function.IsConst (J'.restrict (fun y : δ → Bool ↦ h (y ∘ σ))) ∧ J'.codim = J.codim := by
  let J' : Subcube δ :=
    { fixedSet := J.fixedSet.map σ.toEmbedding
      assign := fun j ↦ J.assign ⟨σ.symm j.1, by
        rcases Finset.mem_map.mp j.2 with ⟨i, hi, hij⟩
        change σ i = j.1 at hij
        rw [← hij, σ.symm_apply_apply]
        exact hi⟩ }
  refine ⟨J', fun z₁ z₂ ↦ ?_, ?_⟩
  · let pull (z : {j : δ // j ∉ J'.fixedSet} → Bool) : {i : γ // i ∉ J.fixedSet} → Bool :=
      fun i ↦ z ⟨σ i.1, fun hmem ↦ by
        rcases Finset.mem_map.mp hmem with ⟨k, hk, hki⟩
        exact i.2 ((σ.injective hki) ▸ hk)⟩
    have heq : ∀ z, J'.restrict (fun y : δ → Bool ↦ h (y ∘ σ)) z = J.restrict h (pull z) :=
      fun z ↦ by
        let x : δ → Bool := fun k ↦ if hk : k ∈ J'.fixedSet then J'.assign ⟨k, hk⟩ else z ⟨k, hk⟩
        refine (Subcube.restrict_congr_arg (fun y : δ → Bool ↦ h (y ∘ σ)) J' z (x := x)
          (fun j ↦ dite_eq_left j.2) (fun j ↦ dite_eq_right j.2)).trans
          (Subcube.restrict_congr_arg h J (pull z) (x := x ∘ σ) (fun i ↦ ?_) (fun i ↦ ?_)).symm
        · simp [x, J']
        · have hσi : σ i.1 ∉ J'.fixedSet := fun hmem ↦ by
            rcases Finset.mem_map.mp hmem with ⟨k, hk, hki⟩
            exact i.2 ((σ.injective hki) ▸ hk)
          simp [x, hσi, pull]
    rw [heq z₁, heq z₂]
    exact hJ (pull z₁) (pull z₂)
  · dsimp [J']
    rw [Subcube.codim_mk, Finset.card_map, ← Subcube.codim_eq_card_fixedSet]

private lemma subcubeKillNumber_comp_equiv_le {γ δ : Type*} [Finite γ] [DecidableEq γ]
    [DecidableEq δ] (σ : γ ≃ δ) (h : (γ → Bool) → Bool) :
    subcubeKillNumber (fun y : δ → Bool ↦ h (y ∘ σ)) ≤ subcubeKillNumber h := by
  obtain ⟨J, hJ, hcod⟩ := exists_subcube_isConst_codim_eq h
  obtain ⟨J', hJ'_const, hJ'_cod⟩ := pullConst_subcube_equiv σ h J hJ
  exact (subcubeKillNumber_le_of_isConst hJ'_const).trans (hJ'_cod.trans hcod).le

private lemma subcubeKillNumber_comp_equiv {α β : Type*} [Finite α] [Finite β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (g : (α → Bool) → Bool) :
    subcubeKillNumber (fun y : β → Bool ↦ g (y ∘ e)) = subcubeKillNumber g := by
  refine le_antisymm (subcubeKillNumber_comp_equiv_le e g) ?_
  have hback := subcubeKillNumber_comp_equiv_le e.symm (fun y : β → Bool ↦ g (y ∘ e))
  have hcomp_eq : (fun x : α → Bool ↦ (fun y : β → Bool ↦ g (y ∘ e)) (x ∘ e.symm)) = g :=
    funext fun x ↦ congrArg g (funext fun i ↦ by simp)
  rwa [hcomp_eq] at hback

/-- **Lemma 5.1**:
For every Boolean function `f : {0, 1}^ι → Bool`,
`K(f) ≤ max_{subcube J} K(f|J) ≤ Rank(f)`. -/
theorem lemma_kill {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) :
    subcubeKillNumber f ≤
        (Finset.univ : Finset (Subcube ι)).sup (fun J ↦ subcubeKillNumber (J.restrict f)) ∧
      (Finset.univ : Finset (Subcube ι)).sup (fun J ↦ subcubeKillNumber (J.restrict f)) ≤
        dtRank f := by
  refine ⟨?_, Finset.sup_le fun J _ ↦
    (subcubeKillNumber_le_dtRank (J.restrict f)).trans
      (by rw [subcube_restrict_eq]; exact prop_rank_subfn f J.fixedSet J.assign)⟩
  let e : ι ≃ {i : ι // i ∉ (Subcube.empty ι).fixedSet} :=
    { toFun := fun i ↦ ⟨i, by simp⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have heq : (Subcube.empty ι).restrict f = fun z ↦ f (z ∘ e) := by
    ext z
    exact Subcube.restrict_congr_arg f (Subcube.empty ι) z
      (fun ⟨val, hmem⟩ ↦ by
        rw [Subcube.fixedSet_empty] at hmem
        exact (Finset.notMem_empty _ hmem).elim) (fun _ ↦ rfl)
  have hk_eq : subcubeKillNumber f = subcubeKillNumber ((Subcube.empty ι).restrict f) := by
    rw [heq, subcubeKillNumber_comp_equiv e f]
  rw [hk_eq]
  exact Finset.le_sup (f := fun J : Subcube ι ↦ subcubeKillNumber (J.restrict f))
    (Finset.mem_univ (Subcube.empty ι))

private lemma dtDepth_le_rank_mul_nonemptySparsity_aux.{u} :
    ∀ (s : ℕ) {α : Type u} [Fintype α] (g : (α → Bool) → Bool),
      ¬ Function.IsConst g → sparNonempty g ≤ s →
      (dtDepth g : ℝ) ≤ (dtRank g : ℝ) * (1 + Real.logb 2 (s : ℝ)) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro α _ g hnc hs
    classical
    have hs_pos : 1 ≤ s :=
      (one_le_nonemptyFourierSparsity_of_not_isConst hnc).trans hs
    obtain ⟨J, hJconst, hJcodim⟩ := exists_subcube_isConst_codim_eq g
    rw [subcube_restrict_eq] at hJconst
    have hcod_le : J.fixedSet.card ≤ dtRank g := by
      rw [← Subcube.codim_eq_card_fixedSet, hJcodim]
      exact subcubeKillNumber_le_dtRank g
    by_cases hs2 : s < 2
    · have hs1 : s = 1 := by omega
      have hd_le : dtDepth g ≤ J.fixedSet.card := by
        simpa using Cslib.DecisionTree.complexity_le_card_add J.fixedSet (d := 0) fun a ↦ by
          let ρ' : J.fixedSet → Bool := fun i ↦ a i.1
          have hhalf :=
            two_mul_nonemptyFourierSparsity_subcubeRestrict_le g
              J.fixedSet J.assign ρ' hJconst
          have h0 : nonemptyFourierSparsity (subcubeRestrict g J.fixedSet ρ') = 0 := by
            have hs_le : nonemptyFourierSparsity g ≤ s := hs
            omega
          have hconst' :=
            (nonemptyFourierSparsity_eq_zero_iff_isConst _).mp h0
          refine (Cslib.DecisionTree.complexity_eq_zero_iff.mpr fun y₁ y₂ ↦ ?_).le
          have heq : ∀ y : α → Bool, g (J.fixedSet.piecewise a y) =
              subcubeRestrict g J.fixedSet ρ' (fun j ↦ y j.1) :=
            fun y ↦ (subcubeRestrict_eq_piecewise g J.fixedSet a y).symm
          rw [heq y₁, heq y₂]
          exact hconst' _ _
      subst hs1
      rw [Nat.cast_one, Real.logb_one, add_zero, mul_one]
      exact_mod_cast hd_le.trans hcod_le
    · let s' : ℕ := s / 2
      have hs'_pos : 1 ≤ s' := by dsimp [s']; omega
      have hs'_lt : s' < s := Nat.div_lt_self (by omega) (by norm_num)
      obtain ⟨D_sub, hD_sub⟩ : ∃ D : ℕ,
          (∀ a : α → Bool,
            Cslib.DecisionTree.complexity (fun y ↦ g (J.fixedSet.piecewise a y)) ≤ D) ∧
          (D : ℝ) ≤ (dtRank g : ℝ) * (1 + Real.logb 2 (s' : ℝ)) := by
        let fn (a : α → Bool) :=
          Cslib.DecisionTree.complexity (fun y ↦ g (J.fixedSet.piecewise a y))
        refine ⟨Finset.univ.sup fn, ⟨fun a ↦ Finset.le_sup (f := fn) (Finset.mem_univ a), ?_⟩⟩
        obtain ⟨a₀, _, ha₀⟩ :=
          Finset.exists_mem_eq_sup Finset.univ ⟨fun _ ↦ false, Finset.mem_univ _⟩ fn
        rw [ha₀]
        let ρ' : J.fixedSet → Bool := fun i ↦ a₀ i.1
        let g' := subcubeRestrict g J.fixedSet ρ'
        have hdepth_le : fn a₀ ≤ dtDepth g' := by
          obtain ⟨u, hu, hdu⟩ := Cslib.DecisionTree.exists_computes_depth_eq_complexity g'
          have hcomp : (u.mapQueries Subtype.val).Computes
              (fun y ↦ g (J.fixedSet.piecewise a₀ y)) := fun y ↦ by
            rw [Cslib.DecisionTree.eval_mapQueries, hu]
            exact subcubeRestrict_eq_piecewise g J.fixedSet a₀ y
          exact (Cslib.DecisionTree.complexity_le_depth hcomp).trans_eq
            ((Cslib.DecisionTree.depth_mapQueries Subtype.val u).trans hdu)
        by_cases hc' : Function.IsConst g'
        · have hd0 : dtDepth g' = 0 := Cslib.DecisionTree.complexity_eq_zero_iff.mpr hc'
          have hf0 : fn a₀ = 0 := Nat.eq_zero_of_le_zero (hdepth_le.trans_eq hd0)
          rw [hf0, Nat.cast_zero]
          have hlog_nn : 0 ≤ Real.logb 2 (s' : ℝ) :=
            Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr hs'_pos)
          have hr_nn : (0 : ℝ) ≤ (dtRank g : ℝ) := Nat.cast_nonneg _
          nlinarith
        · have hhalf :=
            two_mul_nonemptyFourierSparsity_subcubeRestrict_le g
              J.fixedSet J.assign ρ' hJconst
          have hsp_le : sparNonempty g' ≤ s' := by
            have hhalf' : 2 * sparNonempty g' ≤ sparNonempty g := hhalf
            dsimp only [s']
            omega
          have ih' := ih s' hs'_lt g' hc' hsp_le
          have hrk_le : (dtRank g' : ℝ) ≤ (dtRank g : ℝ) :=
            Nat.cast_le.mpr (prop_rank_subfn g J.fixedSet ρ')
          have hlog_nn : 0 ≤ 1 + Real.logb 2 (s' : ℝ) := by
            have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (Nat.one_le_cast.mpr hs'_pos)
            linarith
          exact (Nat.cast_le.mpr hdepth_le).trans
            (ih'.trans (mul_le_mul_of_nonneg_right hrk_le hlog_nn))
      have hd_tot : dtDepth g ≤ J.fixedSet.card + D_sub :=
        Cslib.DecisionTree.complexity_le_card_add J.fixedSet hD_sub.1
      have hs'_real : (s' : ℝ) ≤ (s : ℝ) / 2 := by
        have hmul : 2 * s' ≤ s := Nat.mul_div_le s 2
        have hmul_r : (2 : ℝ) * (s' : ℝ) ≤ (s : ℝ) := by exact_mod_cast hmul
        linarith
      have hs'_pos_r : (0 : ℝ) < (s' : ℝ) := Nat.cast_pos.mpr hs'_pos
      have hs_pos_r : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
      have hlog_s' : Real.logb 2 (s' : ℝ) ≤ Real.logb 2 (s : ℝ) - 1 := by
        calc Real.logb 2 (s' : ℝ)
            ≤ Real.logb 2 ((s : ℝ) / 2) :=
              Real.logb_le_logb_of_le (by norm_num) hs'_pos_r hs'_real
          _ = Real.logb 2 (s : ℝ) - 1 := by
              rw [Real.logb_div hs_pos_r.ne' two_ne_zero, Real.logb_self_eq_one (by norm_num)]
      have hcard_r : (J.fixedSet.card : ℝ) ≤ (dtRank g : ℝ) := Nat.cast_le.mpr hcod_le
      have hr_nn : (0 : ℝ) ≤ (dtRank g : ℝ) := Nat.cast_nonneg _
      calc (dtDepth g : ℝ)
          ≤ (J.fixedSet.card : ℝ) + (D_sub : ℝ) := by exact_mod_cast hd_tot
        _ ≤ (dtRank g : ℝ) + (dtRank g : ℝ) * (1 + Real.logb 2 (s' : ℝ)) :=
            add_le_add hcard_r hD_sub.2
        _ ≤ (dtRank g : ℝ) + (dtRank g : ℝ) * (1 + (Real.logb 2 (s : ℝ) - 1)) := by
            gcongr
        _ = (dtRank g : ℝ) * (1 + Real.logb 2 (s : ℝ)) := by ring

/-- Sharp nonempty-frequency Fourier sparsity bound from the proof of Theorem 5.2
(`submission.tex:789`): `Depth(f) ≤ Rank(f) * (1 + log₂ spar̃(f))`. -/
theorem thm_rank_nonemptySparsity_depth {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → Bool) :
    (dtDepth f : ℝ) ≤ (dtRank f : ℝ) * (1 + Real.logb 2 (sparNonempty f : ℝ)) := by
  by_cases hf : Function.IsConst f
  · dsimp only [dtDepth, dtRank]
    rw [Cslib.DecisionTree.complexity_eq_zero_iff.mpr hf,
      PaperLib.DecisionTree.rankComplexity_eq_zero_iff_isConst.mpr hf,
      Nat.cast_zero, zero_mul]
  · exact dtDepth_le_rank_mul_nonemptySparsity_aux (sparNonempty f) f hf le_rfl

/-- **Theorem 5.2**:
For every Boolean function `f : {0, 1}^ι → Bool`,
`Depth(f) ≤ Rank(f) * (1 + log₂ spar(f))`. -/
theorem thm_rank_sparsity_depth {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → Bool) :
    (dtDepth f : ℝ) ≤ (dtRank f : ℝ) * (1 + Real.logb 2 (spar f : ℝ)) := by
  by_cases hf : Function.IsConst f
  · dsimp only [dtDepth, dtRank]
    rw [Cslib.DecisionTree.complexity_eq_zero_iff.mpr hf,
      PaperLib.DecisionTree.rankComplexity_eq_zero_iff_isConst.mpr hf,
      Nat.cast_zero, zero_mul]
  · refine (thm_rank_nonemptySparsity_depth f).trans ?_
    have hsp_pos : (0 : ℝ) < (sparNonempty f : ℝ) :=
      Nat.cast_pos.mpr (one_le_nonemptyFourierSparsity_of_not_isConst hf)
    have hsp_le : (sparNonempty f : ℝ) ≤ (spar f : ℝ) :=
      Nat.cast_le.mpr (nonemptyFourierSparsity_le_fourierSparsity f)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hsp_pos hsp_le
    have hr_nn : (0 : ℝ) ≤ (dtRank f : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- `±1`-encoding Fourier sparsity companion to Theorem 5.2:
`Depth(f) ≤ Rank(f) * (1 + log₂ spar̂(f))`. -/
theorem thm_rank_pmSparsity_depth {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → Bool) :
    (dtDepth f : ℝ) ≤ (dtRank f : ℝ) * (1 + Real.logb 2 (pmSpar f : ℝ)) := by
  by_cases hf : Function.IsConst f
  · dsimp only [dtDepth, dtRank]
    rw [Cslib.DecisionTree.complexity_eq_zero_iff.mpr hf,
      PaperLib.DecisionTree.rankComplexity_eq_zero_iff_isConst.mpr hf,
      Nat.cast_zero, zero_mul]
  · refine (thm_rank_nonemptySparsity_depth f).trans ?_
    have hsp_pos : (0 : ℝ) < (sparNonempty f : ℝ) :=
      Nat.cast_pos.mpr (one_le_nonemptyFourierSparsity_of_not_isConst hf)
    have hsp_le : (sparNonempty f : ℝ) ≤ (pmSpar f : ℝ) :=
      Nat.cast_le.mpr (nonemptyFourierSparsity_le_signFourierSparsity f)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hsp_pos hsp_le
    have hr_nn : (0 : ℝ) ≤ (dtRank f : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- Exact Fourier-sparsity evaluation of `Parity_n` (`1 ≤ n`) for `## Formalization Notes` on
Theorem 5.2: `spar̃(Parity_n) = spar̂(Parity_n) = 1` gives exact equality
`Depth(Parity_n) = n = Rank(Parity_n) * (1 + log₂ 1)`, whereas `{0, 1}`-valued `spar(Parity_n) = 2`
gives `Rank(Parity_n) * (1 + log₂ spar(Parity_n)) = 2n > n = Depth(Parity_n)`. -/
theorem parityFn_sparsity_tightness {n : ℕ} (hn : 1 ≤ n) :
    spar (parityFn n) = 2 ∧
      sparNonempty (parityFn n) = 1 ∧
      pmSpar (parityFn n) = 1 ∧
      (dtDepth (parityFn n) : ℝ) =
        (dtRank (parityFn n) : ℝ) * (1 + Real.logb 2 (sparNonempty (parityFn n) : ℝ)) ∧
      (dtDepth (parityFn n) : ℝ) =
        (dtRank (parityFn n) : ℝ) * (1 + Real.logb 2 (pmSpar (parityFn n) : ℝ)) ∧
      (dtDepth (parityFn n) : ℝ) <
        (dtRank (parityFn n) : ℝ) * (1 + Real.logb 2 (spar (parityFn n) : ℝ)) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hpar_eq : parityFn n = parityOn (Finset.univ : Finset (Fin n)) :=
    funext (parityFn_eq_parityOn n)
  have hsp : spar (parityFn n) = 2 := by
    rw [hpar_eq]
    exact fourierSparsity_parityOn hne
  have hspn : sparNonempty (parityFn n) = 1 := by
    rw [hpar_eq]
    exact nonemptyFourierSparsity_parityOn hne
  have hpm : pmSpar (parityFn n) = 1 := by
    rw [hpar_eq]
    exact signFourierSparsity_parityOn Finset.univ
  obtain ⟨hd, _, _, _, _, hrk⟩ := tab_parity hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨hsp, hspn, hpm, ?_, ?_, ?_⟩
  · rw [hd, hrk, hspn, Nat.cast_one, Real.logb_one, add_zero, mul_one]
  · rw [hd, hrk, hpm, Nat.cast_one, Real.logb_one, add_zero, mul_one]
  · rw [hd, hrk, hsp, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
    linarith

end Papers.arxiv_2209_12877
