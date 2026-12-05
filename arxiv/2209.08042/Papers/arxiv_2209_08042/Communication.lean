module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chugh, Supartha Podder, Swagato
   Sanyal, "Decision Tree Complexity versus Block Sensitivity and Degree", arXiv:2209.08042,
   https://arxiv.org/abs/2209.08042. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.QueryComplexity.Degree
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2209_08042.Basic
public import Papers.arxiv_2209_08042.CommunicationModels
import CslibFrontier.Computability.Communication.Lifting.Gadget
import CslibFrontier.Computability.Communication.Lifting.Simulation
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.QueryComplexity.Relations
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Composition laws, deterministic lifting, and communication-to-query implications

This module formalizes Section 1.1.2 (Theorems `thm:cc-deg-bs-implications` and
`thm:corollary_of_main_cc`) and Section 6 (Theorem `proposition:lifting-gpw` and Proposition
`proposition:tal-deg-compositon1`) of `arXiv:2209.08042`.

All lifting results are proved unconditionally under standard Lean axioms by instantiating the
index-gadget deterministic lifting theorem `Cslib.Communication.Lifting.depth_mul_logb_le`
already formalized in `CslibFrontier`.

## Main definitions

* `liftingAddrBits`, `liftingBipartition`: explicit logarithmic address-bit count and
  address/target bi-partition for the lifted function `f ∘ IND_{k + 2^k}`.

## Main results

* `prop_tal_deg_composition`: `deg(f ∘ g) = deg(f) * deg(g)`.
* `degree_indexFunc`: `deg(IND_{m + 2^m}) = m + 1`.
* `blockSensitivity_compose_indexFunc_le`: `bs(f ∘ IND_{m + 2^m}) ≤ (m + 1) * fbs(f)`.
* `thm_lifting_gpw`: `D(f) * k ≤ 4 * CC(f ∘ IND_{k + 2^k})` and
  `CC(f ∘ IND_{k + 2^k}) ≤ D(f) * (k + 1)` with `k = 6 ⌈log₂ n⌉ + 28 = Θ(log n)`.
* `thm_cc_deg_implication`, `thm_cc_bs_implication`: Theorem `thm:cc-deg-bs-implications`.
* `thm_corollary_of_main_cc_rank`, `thm_corollary_of_main_cc_pdt`:
  Theorem `thm:corollary_of_main_cc`.
-/

public section

namespace Papers.arxiv_2209_08042

open Cslib Cslib.BitString Cslib.QueryComplexity Cslib.DecisionTree Cslib.Communication Finset

/-! ### Tal's degree composition theorem (`proposition:tal-deg-compositon1`) and `deg(IND)` -/

/-- **Proposition `proposition:tal-deg-compositon1`** (Tal 2013):
for any Boolean functions `f : {0,1}^m → {0,1}` and `g : {0,1}^n → {0,1}`,
`deg(f ∘ g) = deg(f) * deg(g)`. -/
theorem prop_tal_deg_composition {m n : ℕ} (f : BooleanFunction m) (g : BooleanFunction n) :
    degree (compose f g) = degree f * degree g := by
  classical
  -- Step 1: Upper bound `deg(f ∘ g) ≤ deg(f) * deg(g)` by substituting `g` into each monomial.
  have hle : degree (compose f g) ≤ degree f * degree g := by
    rw [degree_le_iff_mem_lowDegree]
    have hgi (i : Fin m) :
        (fun x : BitString (m * n) ↦ bitVal ℝ (g fun j ↦ x (finProdFinEquiv (i, j)))) ∈
          lowDegree ℝ (Fin (m * n)) (degree g) := by
      have hsub :
          (fun x : BitString (m * n) ↦ bitVal ℝ (g fun j ↦ x (finProdFinEquiv (i, j)))) =
          fun x ↦ bitVal ℝ (g (substInput (fun j ↦ .inr (finProdFinEquiv (i, j))) x)) := by
        funext x; congr 2; funext j; rw [substInput_apply]
      rw [hsub]
      exact degree_le_iff_mem_lowDegree.1 (degree_comp_substInput_le g _)
    have hfmem : (fun y : BitString m ↦ bitVal ℝ (f y)) ∈ lowDegree ℝ (Fin m) (degree f) :=
      mem_lowDegree_totalDegree _
    have hstep : ∀ p : BitString m → ℝ, p ∈ lowDegree ℝ (Fin m) (degree f) →
        (fun x : BitString (m * n) ↦ p (fun i ↦ g fun j ↦ x (finProdFinEquiv (i, j)))) ∈
          lowDegree ℝ (Fin (m * n)) (degree f * degree g) := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem q hq =>
        obtain ⟨S, hS, rfl⟩ := hq
        have hmon : (fun x : BitString (m * n) ↦
            monomial ℝ S (fun i ↦ g fun j ↦ x (finProdFinEquiv (i, j)))) =
            ∏ i ∈ S, fun x : BitString (m * n) ↦
              bitVal ℝ (g fun j ↦ x (finProdFinEquiv (i, j))) := by
          funext x
          simp [monomial, Finset.prod_apply]
        rw [hmon]
        exact lowDegree_mono (Nat.mul_le_mul_right (degree g) hS)
          (prod_mem_lowDegree S fun i _ ↦ hgi i)
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
      | smul a _ _ ih => exact Submodule.smul_mem _ a ih
    have hcomp_eq : (fun x : BitString (m * n) ↦ bitVal ℝ (compose f g x)) =
        fun x ↦ bitVal ℝ (f fun i ↦ g fun j ↦ x (finProdFinEquiv (i, j))) := by
      funext x; rw [compose_apply]
    rw [hcomp_eq]
    exact hstep _ hfmem
  -- Step 2: Lower bound `deg(f) * deg(g) ≤ deg(f ∘ g)` via top Fourier coefficients on blocks.
  refine le_antisymm hle ?_
  by_cases hf0 : degree f = 0
  · simp [hf0]
  by_cases hg0 : degree g = 0
  · simp [hg0]
  obtain ⟨T₀, hT₀card, hT₀coeff⟩ :=
    exists_card_eq_totalDegree_fourierCoeff_ne_zero (f := fun y ↦ signVal (f y))
      (by rwa [← degree_eq_totalDegree_signVal])
  obtain ⟨U₀, hU₀card, hU₀coeff⟩ :=
    exists_card_eq_totalDegree_fourierCoeff_ne_zero (f := fun z ↦ signVal (g z))
      (by rwa [← degree_eq_totalDegree_signVal])
  rw [← degree_eq_totalDegree_signVal] at hT₀card hU₀card
  have hU₀ne : U₀.Nonempty := card_pos.1 (by omega)
  let W : Finset (Fin (m * n)) := (T₀ ×ˢ U₀).image finProdFinEquiv
  have hWcard : #W = degree f * degree g := by
    rw [card_image_of_injective _ finProdFinEquiv.injective, card_product, hT₀card, hU₀card]
  -- Compute the Fourier coefficient of `signVal ∘ (f ∘ g)` at `W` as `f̂(T₀) * ĝ(U₀)^{|T₀|} ≠ 0`.
  have hWcoeff : fourierCoeff (fun x ↦ signVal (compose f g x)) W =
      fourierCoeff (fun y ↦ signVal (f y)) T₀ *
        (fourierCoeff (fun z ↦ signVal (g z)) U₀) ^ #T₀ := by
    -- Expand `signVal (f y) = ∑ T, f̂(T) * ∏_{i ∈ T} signVal (y_i)` and factor over blocks.
    have hexpand (x : BitString (m * n)) :
        signVal (compose f g x) =
          ∑ T : Finset (Fin m), fourierCoeff (fun y ↦ signVal (f y)) T *
            ∏ i ∈ T, signVal (g fun j ↦ x (finProdFinEquiv (i, j))) := by
      rw [compose_apply]
      have h := sum_fourierCoeff_mul_chi (fun y ↦ signVal (f y))
        (fun i ↦ g fun j ↦ x (finProdFinEquiv (i, j)))
      rw [← h]
      refine sum_congr rfl fun T _ ↦ ?_
      rw [chi_eq_prod_signVal]
    have hWprod (x : BitString (m * n)) :
        chi ℝ W x = ∏ i ∈ T₀, chi ℝ U₀ (fun j ↦ x (finProdFinEquiv (i, j))) := by
      rw [chi_eq_prod_signVal, prod_image (fun _ _ _ _ h ↦ finProdFinEquiv.injective h),
        prod_product]
      refine prod_congr rfl fun i _ ↦ ?_
      rw [chi_eq_prod_signVal]
    -- Re-index `BitString (m * n)` as `Fin m → BitString n` to factor the expectation over blocks.
    let eBlock : (Fin m → BitString n) ≃ BitString (m * n) :=
      (Equiv.curry (Fin m) (Fin n) Bool).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl Bool))
    have heBlock (X : Fin m → BitString n) (i : Fin m) (j : Fin n) :
        eBlock X (finProdFinEquiv (i, j)) = X i j := by
      simp [eBlock]
    have hterm (T : Finset (Fin m)) :
        (∑ x : BitString (m * n),
          (∏ i ∈ T, signVal (g fun j ↦ x (finProdFinEquiv (i, j)))) *
            (∏ i ∈ T₀, chi ℝ U₀ (fun j ↦ x (finProdFinEquiv (i, j))))) / (2 : ℝ) ^ (m * n) =
        ∏ i : Fin m,
          ((∑ z : BitString n,
            (if i ∈ T then signVal (g z) else 1) * (if i ∈ T₀ then chi ℝ U₀ z else 1)) /
              (2 : ℝ) ^ n) := by
      rw [← Fintype.sum_equiv eBlock (fun X ↦
        (∏ i ∈ T, signVal (g (X i))) * (∏ i ∈ T₀, chi ℝ U₀ (X i))) _ (fun X ↦ by
          simp only [heBlock])]
      have hprod_eq (X : Fin m → BitString n) :
          (∏ i ∈ T, signVal (g (X i))) * (∏ i ∈ T₀, chi ℝ U₀ (X i)) =
          ∏ i : Fin m, (if i ∈ T then signVal (g (X i)) else 1) *
            (if i ∈ T₀ then chi ℝ U₀ (X i) else 1) := by
        rw [prod_mul_distrib, prod_ite, prod_const_one, mul_one, prod_ite, prod_const_one, mul_one]
        congr 1 <;> [congr 1; congr 1] <;> ext i <;> simp
      simp_rw [hprod_eq]
      rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm n m,
        Fintype.prod_sum]
    rw [fourierCoeff_eq_sum]
    simp only [Fintype.card_fin]
    have hsum1 : ∑ x : BitString (m * n), signVal (compose f g x) * chi ℝ W x =
        ∑ T : Finset (Fin m), fourierCoeff (fun y ↦ signVal (f y)) T *
          ∑ x : BitString (m * n),
            (∏ i ∈ T, signVal (g fun j ↦ x (finProdFinEquiv (i, j)))) *
              (∏ i ∈ T₀, chi ℝ U₀ (fun j ↦ x (finProdFinEquiv (i, j)))) := by
      simp_rw [hexpand, hWprod, sum_mul, mul_assoc]
      rw [sum_comm]
      refine sum_congr rfl fun T _ ↦ (mul_sum _ _ _).symm
    rw [hsum1, sum_div]
    have hdiv_term (T : Finset (Fin m)) :
        fourierCoeff (fun y ↦ signVal (f y)) T *
          (∑ x : BitString (m * n),
            (∏ i ∈ T, signVal (g fun j ↦ x (finProdFinEquiv (i, j)))) *
              (∏ i ∈ T₀, chi ℝ U₀ (fun j ↦ x (finProdFinEquiv (i, j))))) / (2 : ℝ) ^ (m * n) =
        if T = T₀ then
          fourierCoeff (fun y ↦ signVal (f y)) T₀ *
            (fourierCoeff (fun z ↦ signVal (g z)) U₀) ^ #T₀
        else 0 := by
      rw [mul_div_assoc, hterm]
      by_cases hT : T = T₀
      · subst hT
        simp only [↓reduceIte]
        congr 1
        have hfac (i : Fin m) :
            (∑ z : BitString n,
              (if i ∈ T then signVal (g z) else 1) * (if i ∈ T then chi ℝ U₀ z else 1)) /
                (2 : ℝ) ^ n =
            if i ∈ T then fourierCoeff (fun z ↦ signVal (g z)) U₀ else 1 := by
          by_cases hi : i ∈ T
          · simp only [hi, ↓reduceIte, fourierCoeff_eq_sum, Fintype.card_fin]
          · simp only [hi, ↓reduceIte, mul_one, sum_const, card_univ, BitString.card, nsmul_eq_mul,
              Nat.cast_pow, Nat.cast_ofNat]
            exact div_self (pow_ne_zero n two_ne_zero)
        simp_rw [hfac, prod_ite, prod_const_one, mul_one, prod_const]
        congr 2
        ext i
        simp
      · simp only [hT, ↓reduceIte]
        by_cases hsub : T₀ ⊆ T
        · have hssub : T₀ ⊂ T := Finset.ssubset_iff_subset_ne.2 ⟨hsub, Ne.symm hT⟩
          have hfT : fourierCoeff (fun y ↦ signVal (f y)) T = 0 :=
            fourierCoeff_eq_zero_of_mem_lowDegree
              (degree_eq_totalDegree_signVal f ▸ mem_lowDegree_totalDegree (fun y ↦ signVal (f y)))
              (hT₀card.symm.trans_lt (card_lt_card hssub))
          rw [hfT, zero_mul]
        · obtain ⟨i₀, hi₀T₀, hi₀T⟩ := Finset.not_subset.1 hsub
          have h0 : (∑ z : BitString n,
              (if i₀ ∈ T then signVal (g z) else 1) *
                (if i₀ ∈ T₀ then chi ℝ U₀ z else 1)) / (2 : ℝ) ^ n = 0 := by
            simp only [hi₀T, hi₀T₀, ↓reduceIte, one_mul]
            have hchi0 : fourierCoeff (fun _ : BitString n ↦ (1 : ℝ)) U₀ = 0 := by
              have h1 : (fun _ : BitString n ↦ (1 : ℝ)) = chi ℝ ∅ := funext fun _ ↦ by simp
              have hne : (∅ : Finset (Fin n)) ≠ U₀ := Ne.symm hU₀ne.ne_empty
              simp only [h1, fourierCoeff_chi, hne, ↓reduceIte]
            simpa [fourierCoeff_eq_sum, Fintype.card_fin] using hchi0
          rw [prod_eq_zero (mem_univ i₀) h0, mul_zero]
    rw [sum_congr rfl fun T _ ↦ hdiv_term T, sum_ite_eq']
    simp
  have hWne : fourierCoeff (fun x ↦ signVal (compose f g x)) W ≠ 0 := by
    rw [hWcoeff]
    exact mul_ne_zero hT₀coeff (pow_ne_zero _ hU₀coeff)
  exact hWcard ▸ card_le_degree_of_fourierCoeff_ne_zero hWne

/-- **`deg(IND_{m + 2^m}) = m + 1`**: the indexing function on `m` address bits and `2^m` target
bits has exact polynomial degree `m + 1`. -/
theorem degree_indexFunc (m : ℕ) : degree (indexFunc m) = m + 1 := by
  apply le_antisymm
  · -- Upper bound: a decision tree queries the `m` address bits and then `1` target bit.
    have hdt : DecisionTree.complexity (indexFunc m) ≤ m + 1 := by
      let addrs : List (Fin (m + 2 ^ m)) :=
        (List.finRange m).map (Fin.castAdd (2 ^ m))
      let k : BitString (m + 2 ^ m) → DecisionTree (Fin (m + 2 ^ m)) Bool := fun a ↦
        .node (Fin.natAdd m (BitString.equivFin m (BitString.fstBits a)))
          (.leaf false) (.leaf true)
      refine (complexity_le_depth (t := graft addrs k (fun _ ↦ false)) fun x ↦ ?_).trans ?_
      · rw [eval_graft]
        have hfst : BitString.fstBits
            (fun j : Fin (m + 2 ^ m) ↦ if j ∈ addrs then x j else false) =
            BitString.fstBits x := by
          funext i
          have hmem : Fin.castAdd (2 ^ m) i ∈ addrs :=
            List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
          simp [BitString.fstBits, hmem]
        simp only [k, hfst, eval_node, eval_leaf, indexFunc_apply, BitString.sndBits_apply]
        cases x (Fin.natAdd m (BitString.equivFin m (BitString.fstBits x))) <;> rfl
      · refine (depth_graft_le addrs k (fun _ ↦ false) (d := 1) fun _ ↦ by
          simp [k, depth_node]).trans_eq ?_
        simp [addrs]
    exact (degree_le_complexity (indexFunc m)).trans hdt
  · -- Lower bound: fixing all target bits except `1^m` to `false` yields `AND_{m + 1}`.
    let lastIdx : Fin (2 ^ m) := BitString.equivFin m (fun _ ↦ true)
    let ψ : Fin (m + 2 ^ m) → Bool ⊕ Fin (m + 1) := fun i ↦
      if h : i.val < m then .inr ⟨i.val, by omega⟩
      else if i = Fin.natAdd m lastIdx then .inr ⟨m, by omega⟩
      else .inl false
    have hAND : indexFunc m ∘ substInput ψ = threshold (m + 1) (m + 1) := by
      funext z
      simp only [Function.comp_apply, threshold_self, indexFunc_apply, BitString.sndBits_apply]
      have hfst : BitString.fstBits (substInput ψ z) = fun i : Fin m ↦ z ⟨i.val, by omega⟩ := by
        funext i
        simp [BitString.fstBits, substInput_apply, ψ]
      rw [hfst]
      by_cases hall : ∀ j : Fin (m + 1), z j = true
      · have haddr : (fun i : Fin m ↦ z ⟨i.val, by omega⟩) = fun _ ↦ true :=
          funext fun i ↦ hall ⟨i.val, by omega⟩
        rw [haddr, decide_eq_true hall]
        simp [substInput_apply, ψ, lastIdx, hall ⟨m, by omega⟩]
      · rw [decide_eq_false hall]
        by_cases haddr : (fun i : Fin m ↦ z ⟨i.val, by omega⟩) = fun _ ↦ true
        · have hm : z ⟨m, by omega⟩ = false := by
            by_contra hne
            have hmt : z ⟨m, by omega⟩ = true := by cases h : z ⟨m, by omega⟩ <;> simp_all
            apply hall
            intro j
            by_cases hj : j.val < m
            · exact congrFun haddr ⟨j.val, hj⟩
            · have hjlt := j.isLt
              have : j = ⟨m, by omega⟩ := Fin.ext (by change j.val = m; omega)
              rw [this, hmt]
          rw [haddr]
          simp [substInput_apply, ψ, lastIdx, hm]
        · have hne_idx : BitString.equivFin m (fun i : Fin m ↦ z ⟨i.val, by omega⟩) ≠ lastIdx :=
            fun h ↦ haddr ((BitString.equivFin m).injective h)
          have hne_fin :
              Fin.natAdd m (BitString.equivFin m (fun i : Fin m ↦ z ⟨i.val, by omega⟩)) ≠
              Fin.natAdd m lastIdx := fun h ↦ hne_idx ((Fin.natAdd_inj m).1 h)
          simp [substInput_apply, ψ, hne_fin]
    have h := degree_comp_substInput_le (indexFunc m) ψ
    rwa [hAND, degree_threshold_self] at h

/-! ### Block sensitivity of `f ∘ IND_{m + 2^m}` (proof of `thm:cc-deg-bs-implications` (2)) -/

/-- **Key composition inequality (Section 6, proof of `thm:cc-deg-bs-implications` (2))**:
for every `f : {0,1}^n → {0,1}` and every `m`,
`bs(f ∘ IND_{m + 2^m}) ≤ (m + 1) * fbs(f)`. -/
theorem blockSensitivity_compose_indexFunc_le {n m : ℕ} (f : BooleanFunction n) :
    (blockSensitivity (compose f (indexFunc m)) : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) * fractionalBlockSensitivity f := by
  classical
  set F : BooleanFunction (n * (m + 2 ^ m)) := compose f (indexFunc m)
  obtain ⟨x, -, hx⟩ := exists_mem_eq_sup univ univ_nonempty (blockSensitivityAt F)
  obtain ⟨ℬ₀, hℬ₀_mem, hℬ₀_card⟩ := exists_mem_eq_sup (sensitiveFamilies F x)
    ⟨∅, mem_sensitiveFamilies.2 ⟨by simp, by simp⟩⟩ card
  rw [mem_sensitiveFamilies] at hℬ₀_mem
  -- Replace each block in `ℬ₀` by a minimal sensitive subblock while preserving cardinality and
  -- pairwise disjointness.
  let shrink : Block (n * (m + 2 ^ m)) → Block (n * (m + 2 ^ m)) := fun B ↦
    if h : IsSensitiveBlock F x B then (h.exists_isMinimalSensitiveBlock_subset).choose else ∅
  have hshrink_sub (B : Block (n * (m + 2 ^ m))) (hB : B ∈ ℬ₀) : shrink B ⊆ B := by
    have hs := hℬ₀_mem.1 B hB
    simp only [shrink, hs, ↓reduceDIte]
    exact hs.exists_isMinimalSensitiveBlock_subset.choose_spec.1
  have hshrink_min (B : Block (n * (m + 2 ^ m))) (hB : B ∈ ℬ₀) :
      IsMinimalSensitiveBlock F x (shrink B) := by
    have hs := hℬ₀_mem.1 B hB
    simp only [shrink, hs, ↓reduceDIte]
    exact hs.exists_isMinimalSensitiveBlock_subset.choose_spec.2
  have hshrink_inj : Set.InjOn shrink (ℬ₀ : Set (Block (n * (m + 2 ^ m)))) := by
    intro B₁ hB₁ B₂ hB₂ heq
    by_contra hne
    obtain ⟨i, hi⟩ := (hshrink_min B₁ hB₁).1.nonempty
    exact disjoint_left.1 (hℬ₀_mem.2 hB₁ hB₂ hne) (hshrink_sub B₁ hB₁ hi)
      (hshrink_sub B₂ hB₂ (heq ▸ hi))
  set ℬ := ℬ₀.image shrink
  have hℬ_card : #ℬ = blockSensitivity F := by
    have hbs_eq : blockSensitivity F = #ℬ₀ := hx.trans hℬ₀_card
    rw [hbs_eq]
    exact card_image_of_injOn hshrink_inj
  have hℬ_min : ∀ B ∈ ℬ, IsMinimalSensitiveBlock F x B := by
    intro B hB
    obtain ⟨B₀, hB₀, rfl⟩ := mem_image.1 hB
    exact hshrink_min B₀ hB₀
  have hℬ_disj : (ℬ : Set (Block (n * (m + 2 ^ m)))).PairwiseDisjoint id := by
    rw [coe_image]
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨B₁, hB₁, rfl⟩ := hC₁
    obtain ⟨B₂, hB₂, rfl⟩ := hC₂
    exact Disjoint.mono (hshrink_sub B₁ hB₁) (hshrink_sub B₂ hB₂)
      (hℬ₀_mem.2 hB₁ hB₂ fun h ↦ hne (congrArg shrink h))
  -- Slice `x` into `n` blocks `xBlk i : BitString (m + 2^m)` and evaluate `y i = IND(xBlk i)`.
  let xBlk (i : Fin n) : BitString (m + 2 ^ m) := fun j ↦ x (finProdFinEquiv (i, j))
  let y : BitString n := fun i ↦ indexFunc m (xBlk i)
  let blockCoords (i : Fin n) : Block (n * (m + 2 ^ m)) :=
    univ.image fun j : Fin (m + 2 ^ m) ↦ finProdFinEquiv (i, j)
  -- The `m + 1` critical coordinates of block `i`: its `m` address bits plus its addressed target.
  let critCoords (i : Fin n) : Block (n * (m + 2 ^ m)) :=
    insert (finProdFinEquiv (i, Fin.natAdd m (BitString.equivFin m (BitString.fstBits (xBlk i)))))
      (univ.image fun j : Fin m ↦ finProdFinEquiv (i, Fin.castAdd (2 ^ m) j))
  have hcrit_card (i : Fin n) : #(critCoords i) ≤ m + 1 := by
    refine (card_insert_le _ _).trans ?_
    have h1 : #(univ.image fun j : Fin m ↦ finProdFinEquiv (i, Fin.castAdd (2 ^ m) j)) ≤ m :=
      card_image_le.trans (by simp)
    omega
  -- For any minimal block `B ∈ ℬ`, if `B` meets block `i`, flipping `B` flips `IND` on block `i`,
  -- and therefore `B` must meet `critCoords i`.
  let proj (B : Block (n * (m + 2 ^ m))) : Block n :=
    univ.filter fun i : Fin n ↦ (B ∩ blockCoords i).Nonempty
  have hflip_blk (B : Block (n * (m + 2 ^ m))) (hB : B ∈ ℬ) (i : Fin n) :
      indexFunc m (fun j ↦ flipBlock B x (finProdFinEquiv (i, j))) =
        if i ∈ proj B then !(y i) else y i := by
    by_cases hi : i ∈ proj B
    · simp only [hi, ↓reduceIte]
      by_contra hsame
      have heq_out : indexFunc m (fun j ↦ flipBlock B x (finProdFinEquiv (i, j))) = y i := by
        cases h1 : indexFunc m (fun j ↦ flipBlock B x (finProdFinEquiv (i, j))) <;>
          cases h2 : y i <;> simp_all
      -- Dropping `B ∩ blockCoords i` yields a strict subblock still flipping `F`, contradiction.
      have hne_inter : (B ∩ blockCoords i).Nonempty := (mem_filter.1 hi).2
      let B' := B \ blockCoords i
      have hssub : B' ⊂ B := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨sdiff_subset, fun heq ↦ ?_⟩
        obtain ⟨c, hc⟩ := hne_inter
        have : c ∈ B' := heq.symm ▸ (mem_inter.1 hc).1
        exact (mem_sdiff.1 this).2 (mem_inter.1 hc).2
      have hsame_F : F (flipBlock B' x) = F (flipBlock B x) := by
        simp only [F, compose_apply]
        congr 1
        funext ℓ
        by_cases hℓ : ℓ = i
        · subst hℓ
          have hno : (fun j ↦ flipBlock B' x (finProdFinEquiv (ℓ, j))) = xBlk ℓ := by
            funext j
            have hnot : finProdFinEquiv (ℓ, j) ∉ B' := fun h ↦
              (mem_sdiff.1 h).2 (mem_image.2 ⟨j, mem_univ j, rfl⟩)
            simp [xBlk, flipBlock_apply_of_notMem hnot]
          rw [hno]
          exact heq_out.symm
        · congr 1
          funext j
          have hnot_blk : finProdFinEquiv (ℓ, j) ∉ blockCoords i := by
            intro hmem
            obtain ⟨j', -, heq'⟩ := mem_image.1 hmem
            exact hℓ (congrArg Prod.fst (finProdFinEquiv.injective heq')).symm
          by_cases hmemB : finProdFinEquiv (ℓ, j) ∈ B
          · have hmemB' : finProdFinEquiv (ℓ, j) ∈ B' := mem_sdiff.2 ⟨hmemB, hnot_blk⟩
            simp [hmemB, hmemB']
          · have hnotB' : finProdFinEquiv (ℓ, j) ∉ B' := fun h ↦ hmemB (sdiff_subset h)
            simp [hmemB, hnotB']
      have hsens' : IsSensitiveBlock F x B' := by
        change F (flipBlock B' x) ≠ F x
        rw [hsame_F]
        exact (hℬ_min B hB).1
      exact (hℬ_min B hB).2 B' hssub hsens'
    · simp only [hi, ↓reduceIte]
      have hempty : B ∩ blockCoords i = ∅ :=
        not_nonempty_iff_eq_empty.1 (by simpa [proj] using hi)
      have hno : (fun j ↦ flipBlock B x (finProdFinEquiv (i, j))) = xBlk i := by
        funext j
        have hnot : finProdFinEquiv (i, j) ∉ B := fun hBmem ↦
          notMem_empty _ (hempty ▸ mem_inter.2 ⟨hBmem, mem_image.2 ⟨j, mem_univ j, rfl⟩⟩)
        simp [xBlk, flipBlock_apply_of_notMem hnot]
      rw [hno]
  -- Every block `B ∈ ℬ` with `i ∈ proj B` intersects `critCoords i`.
  have hmeet_crit (B : Block (n * (m + 2 ^ m))) (hB : B ∈ ℬ) (i : Fin n) (hi : i ∈ proj B) :
      (B ∩ critCoords i).Nonempty := by
    by_contra hdisj
    rw [not_nonempty_iff_eq_empty] at hdisj
    have hfst_eq : BitString.fstBits (fun j ↦ flipBlock B x (finProdFinEquiv (i, j))) =
        BitString.fstBits (xBlk i) := by
      funext a
      have hnot : finProdFinEquiv (i, Fin.castAdd (2 ^ m) a) ∉ B := fun hmem ↦
        notMem_empty _ (hdisj ▸ mem_inter.2 ⟨hmem, mem_insert_of_mem
          (mem_image.2 ⟨a, mem_univ a, rfl⟩)⟩)
      simp [BitString.fstBits, xBlk, flipBlock_apply_of_notMem hnot]
    have htgt_not :
        finProdFinEquiv (i, Fin.natAdd m (BitString.equivFin m (BitString.fstBits (xBlk i)))) ∉ B :=
      fun hmem ↦ notMem_empty _ (hdisj ▸ mem_inter.2 ⟨hmem, mem_insert_self _ _⟩)
    have hsame : indexFunc m (fun j ↦ flipBlock B x (finProdFinEquiv (i, j))) = y i := by
      simp only [indexFunc_apply, y, hfst_eq, BitString.sndBits_apply, xBlk,
        flipBlock_apply_of_notMem htgt_not]
    have hflip := hflip_blk B hB i
    simp only [hi, ↓reduceIte] at hflip
    rw [hsame] at hflip
    cases hy : y i <;> rw [hy] at hflip <;> exact Bool.noConfusion hflip
  -- Hence at most `m + 1` blocks in `ℬ` contain `i` in their projection `proj B`.
  have hdeg_le (i : Fin n) : #(ℬ.filter fun B ↦ i ∈ proj B) ≤ m + 1 := by
    calc #(ℬ.filter fun B ↦ i ∈ proj B)
        ≤ #((ℬ.filter fun B ↦ i ∈ proj B).biUnion fun B ↦ B ∩ critCoords i) :=
          card_le_card_biUnion
            (fun B₁ hB₁ B₂ hB₂ hne ↦ Disjoint.mono inter_subset_left inter_subset_left
              (hℬ_disj (mem_filter.1 hB₁).1 (mem_filter.1 hB₂).1 hne))
            (fun B hB ↦ hmeet_crit B (mem_filter.1 hB).1 i (mem_filter.1 hB).2)
      _ ≤ #(critCoords i) := card_le_card (biUnion_subset.2 fun _ _ ↦ inter_subset_right)
      _ ≤ m + 1 := hcrit_card i
  -- Each `proj B` is a sensitive block of `f` at `y`.
  have hproj_sens (B : Block (n * (m + 2 ^ m))) (hB : B ∈ ℬ) :
      IsSensitiveBlock f y (proj B) := by
    have h1 := (hℬ_min B hB).1
    have hvec : (fun i ↦ indexFunc m (fun j ↦ flipBlock B x (finProdFinEquiv (i, j)))) =
        flipBlock (proj B) y := by
      funext i
      rw [hflip_blk B hB i]
      by_cases hi : i ∈ proj B <;> simp [hi]
    change f (flipBlock (proj B) y) ≠ f y
    change F (flipBlock B x) ≠ F x at h1
    rw [← hvec]
    simpa only [F, compose_apply] using h1
  -- Define the feasible LP weights `w A = #{B ∈ ℬ | proj B = A} / (m + 1)`.
  let w : Block n → ℝ := fun A ↦
    (#(ℬ.filter fun B ↦ proj B = A) : ℝ) / ((m + 1 : ℕ) : ℝ)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hw_nonneg (A : Block n) : 0 ≤ w A := div_nonneg (Nat.cast_nonneg _) hm1_pos.le
  have hw_unsens (A : Block n) (hA : ¬ IsSensitiveBlock f y A) : w A = 0 := by
    have hempty : ℬ.filter (fun B ↦ proj B = A) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun B hB ↦ ?_
      obtain ⟨hBℬ, rfl⟩ := mem_filter.1 hB
      exact hA (hproj_sens B hBℬ)
    simp [w, hempty]
  have hw_coord (i : Fin n) :
      ∑ A ∈ univ.filter (fun A : Block n ↦ i ∈ A), w A ≤ 1 := by
    have hsum_eq : ∑ A ∈ univ.filter (fun A : Block n ↦ i ∈ A),
        (#(ℬ.filter fun B ↦ proj B = A) : ℝ) = (#(ℬ.filter fun B ↦ i ∈ proj B) : ℝ) := by
      exact_mod_cast (show ∑ A ∈ univ.filter (fun A : Block n ↦ i ∈ A),
          #(ℬ.filter fun B ↦ proj B = A) = #(ℬ.filter fun B ↦ i ∈ proj B) by
        rw [← card_biUnion]
        · congr 1
          ext B
          simp only [mem_biUnion, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨A, hiA, hB, hEq⟩ ↦ ⟨hB, hEq.symm ▸ hiA⟩,
            fun ⟨hB, hi⟩ ↦ ⟨proj B, hi, hB, rfl⟩⟩
        · intro A₁ _ A₂ _ hne
          exact disjoint_left.2 fun B hB₁ hB₂ ↦
            hne ((mem_filter.1 hB₁).2.symm.trans (mem_filter.1 hB₂).2))
    simp only [w, ← sum_div, hsum_eq]
    exact (div_le_one hm1_pos).2 (by exact_mod_cast hdeg_le i)
  have hw_le_one (A : Block n) : w A ≤ 1 := by
    by_cases hA : IsSensitiveBlock f y A
    · obtain ⟨i, hi⟩ := hA.nonempty
      exact (single_le_sum (f := w) (fun D _ ↦ hw_nonneg D)
        (mem_filter.2 ⟨mem_univ A, hi⟩)).trans (hw_coord i)
    · rw [hw_unsens A hA]
      exact zero_le_one
  have htotal : ∑ A : Block n, w A = (blockSensitivity F : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    simp only [w, ← sum_div]
    congr 1
    rw [← hℬ_card]
    exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter ℬ univ proj |>.trans (by simp)
  have hfeas : IsFeasibleFbsWeight f y w :=
    isFeasibleFbsWeight_iff.2 ⟨fun A ↦ ⟨hw_nonneg A, hw_le_one A⟩, hw_unsens, hw_coord⟩
  have hfbs := (sum_le_fractionalBlockSensitivityAt hfeas).trans
    (fractionalBlockSensitivityAt_le_fractionalBlockSensitivity f y)
  rw [htotal] at hfbs
  have := (div_le_iff₀ hm1_pos).1 hfbs
  linarith

/-! ### GPW Index-Gadget Lifting Theorem (`proposition:lifting-gpw`) -/

/-- Explicit logarithmic number of address bits `k(n) = 6 ⌈log₂ n⌉ + 28` per copy of the index
gadget, ensuring `m = 2^{k(n)}` satisfies all hypotheses of `Cslib.Communication.Lifting`
for every `n ≥ 2`. -/
def liftingAddrBits (n : ℕ) : ℕ :=
  6 * Nat.clog 2 n + 28

/-- The address/target bi-partition of `n * (m + 2^m)` input bits of `f ∘ IND_{m + 2^m}`:
Alice holds the `m` address bits of every copy, and Bob holds the `2^m` target bits. -/
def liftingBipartition (n m : ℕ) : Finset (Fin (n * (m + 2 ^ m))) :=
  univ.filter fun idx ↦ (finProdFinEquiv.symm idx).2.val < m

private theorem six_mul_add_le_pow (t : ℕ) (ht : 1 ≤ t) : 6 * t + 29 ≤ 35 * 2 ^ t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht'
    · decide
    · have := ih ht'
      rw [pow_succ]
      omega

private theorem lifting_param_ineq (n : ℕ) (hn : 2 ≤ n) :
    let k := liftingAddrBits n
    16 ≤ 2 ^ k ∧ 320 * (n : ℝ) ^ 2 * (Nat.log 2 (2 ^ k) + 1) ≤ Real.sqrt ((2 ^ k : ℕ) : ℝ) := by
  set ℓ := Nat.clog 2 n
  have hℓ1 : 1 ≤ ℓ := Nat.clog_pos (by decide) (by omega)
  have hn_le : n ≤ 2 ^ ℓ := Nat.le_pow_clog (by decide) n
  set h := 3 * ℓ + 14
  have hk_eq : liftingAddrBits n = 2 * h := by simp only [liftingAddrBits, h, ℓ]; omega
  constructor
  · rw [hk_eq]
    have h4 : 4 ≤ 2 * h := by omega
    exact le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) h4)
  · rw [Nat.log_pow (by decide : 1 < 2), hk_eq]
    have hsqrt : Real.sqrt ((2 ^ (2 * h) : ℕ) : ℝ) = ((2 ^ h : ℕ) : ℝ) := by
      have hsq : ((2 ^ (2 * h) : ℕ) : ℝ) = ((2 ^ h : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast (show 2 ^ (2 * h) = (2 ^ h) ^ 2 by rw [← pow_mul, mul_comm])
      rw [hsq, Real.sqrt_sq (Nat.cast_nonneg _)]
    rw [hsqrt]
    -- Show `320 * n^2 * (2 * h + 1) ≤ 2^h` in `ℕ`.
    suffices hnat : 320 * n ^ 2 * (2 * h + 1) ≤ 2 ^ h by
      exact_mod_cast hnat
    have hlin : 6 * ℓ + 29 ≤ 35 * 2 ^ ℓ := six_mul_add_le_pow ℓ hℓ1
    have h14 : 2 ^ 14 = 16384 := by decide
    calc 320 * n ^ 2 * (2 * h + 1)
        = 320 * n ^ 2 * (6 * ℓ + 29) := by simp only [h]; ring
      _ ≤ 320 * (2 ^ ℓ) ^ 2 * (35 * 2 ^ ℓ) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 320 (Nat.pow_le_pow_left hn_le 2)) hlin
      _ = 11200 * 2 ^ (3 * ℓ) := by
          rw [← pow_mul, mul_comm ℓ 2]
          have : 2 ^ (2 * ℓ) * 2 ^ ℓ = 2 ^ (3 * ℓ) := by rw [← pow_add]; congr 1; omega
          linarith [this]
      _ ≤ 16384 * 2 ^ (3 * ℓ) := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ h := by rw [show h = 3 * ℓ + 14 from rfl, pow_add, h14, mul_comm]

/-- Parametrized GPW lifting reduction with opaque `k : ℕ` so `whnf` never reduces `2 ^ k`. -/
private theorem lifting_comm_bounds {n k : ℕ} (f : BooleanFunction n)
    (hm16 : 16 ≤ 2 ^ k)
    (hsqrt : 320 * (n : ℝ) ^ 2 * (Nat.log 2 (2 ^ k) + 1) ≤ Real.sqrt ((2 ^ k : ℕ) : ℝ)) :
    let F := compose f (indexFunc k)
    let S := liftingBipartition n k
    DecisionTree.complexity f * k ≤ 4 * commComplexity F S ∧
    commComplexity F S ≤ DecisionTree.complexity f * (k + 1) := by
  intro F S
  -- Explicit input maps translating between `Cslib.Communication.Lifting.ind` and
  -- `mergeBipartition S`.
  have hmemA (i : Fin n) (j : Fin k) : finProdFinEquiv (i, Fin.castAdd (2 ^ k) j) ∈ S := by
    simp only [S, liftingBipartition, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
    simp
  have hmemB (i : Fin n) (a : Fin (2 ^ k)) : finProdFinEquiv (i, Fin.natAdd k a) ∉ S := by
    simp only [S, liftingBipartition, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
    simp
  let toA : (Fin n → Fin (2 ^ k)) → ({idx : Fin (n * (k + 2 ^ k)) // idx ∈ S} → Bool) :=
    fun x idx ↦
      let p := finProdFinEquiv.symm idx.1
      have hlt : p.2.val < k := (mem_filter.1 idx.2).2
      (BitString.equivFin k).symm (x p.1) ⟨p.2.val, hlt⟩
  let toB : (Fin n → Fin (2 ^ k) → Bool) → ({idx : Fin (n * (k + 2 ^ k)) // idx ∉ S} → Bool) :=
    fun y idx ↦
      let p := finProdFinEquiv.symm idx.1
      have hge : k ≤ p.2.val := Nat.le_of_not_lt (by simpa [S, liftingBipartition, p] using idx.2)
      y p.1 ⟨p.2.val - k, by omega⟩
  let ofA : ({idx : Fin (n * (k + 2 ^ k)) // idx ∈ S} → Bool) → (Fin n → Fin (2 ^ k)) :=
    fun xA i ↦ BitString.equivFin k fun j : Fin k ↦
      xA ⟨finProdFinEquiv (i, Fin.castAdd (2 ^ k) j), hmemA i j⟩
  let ofB : ({idx : Fin (n * (k + 2 ^ k)) // idx ∉ S} → Bool) → (Fin n → Fin (2 ^ k) → Bool) :=
    fun xB i a ↦ xB ⟨finProdFinEquiv (i, Fin.natAdd k a), hmemB i a⟩
  have hmerge_to (x : Fin n → Fin (2 ^ k)) (y : Fin n → Fin (2 ^ k) → Bool) :
      F (mergeBipartition S (toA x) (toB y)) = f (Lifting.ind x y) := by
    simp only [F, compose_apply]
    congr 1
    funext i
    have hfst : BitString.fstBits
        (fun j : Fin (k + 2 ^ k) ↦ mergeBipartition S (toA x) (toB y) (finProdFinEquiv (i, j))) =
        (BitString.equivFin k).symm (x i) := by
      funext j
      change mergeBipartition S (toA x) (toB y) (finProdFinEquiv (i, Fin.castAdd (2 ^ k) j)) = _
      rw [mergeBipartition_apply_of_mem _ _ (hmemA i j)]
      simp only [toA, Equiv.symm_apply_apply]
      congr 1
    simp only [indexFunc_apply, Lifting.ind, BitString.sndBits_apply, hfst, Equiv.apply_symm_apply]
    rw [mergeBipartition_apply_of_notMem _ _ (hmemB i (x i))]
    simp only [toB, Equiv.symm_apply_apply]
    congr 1
    ext
    simp
  have hmerge_of (xA : {idx : Fin (n * (k + 2 ^ k)) // idx ∈ S} → Bool)
      (xB : {idx : Fin (n * (k + 2 ^ k)) // idx ∉ S} → Bool) :
      f (Lifting.ind (ofA xA) (ofB xB)) = F (mergeBipartition S xA xB) := by
    simp only [F, compose_apply]
    congr 1
    funext i
    have hfst : BitString.fstBits
        (fun j : Fin (k + 2 ^ k) ↦ mergeBipartition S xA xB (finProdFinEquiv (i, j))) =
        fun j : Fin k ↦ xA ⟨finProdFinEquiv (i, Fin.castAdd (2 ^ k) j), hmemA i j⟩ := by
      funext j
      simp only [BitString.fstBits]
      exact mergeBipartition_apply_of_mem xA xB (hmemA i j)
    simp only [indexFunc_apply, Lifting.ind, BitString.sndBits_apply, hfst]
    exact (mergeBipartition_apply_of_notMem xA xB (hmemB i (ofA xA i))).symm
  constructor
  · -- Lower bound via `Cslib.Communication.Lifting.depth_mul_logb_le`.
    obtain ⟨p, hp_run, hp_depth⟩ := exists_protocol_depth_eq_commComplexity F S
    let p' : Protocol (Fin n → Fin (2 ^ k)) (Fin n → Fin (2 ^ k) → Bool) Bool := p.comap toA toB
    have hp'_solves : p'.Solves (Lifting.lift (fun z o ↦ o = f z)) Set.univ Set.univ := by
      intro x _ y _
      simp only [Lifting.lift, p', Protocol.run_comap, hp_run, hmerge_to]
    obtain ⟨t, ht, hbound⟩ := Lifting.depth_mul_logb_le hm16 hsqrt hp'_solves
    have hlog : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = (k : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
        mul_one]
    rw [hlog, Protocol.depth_comap] at hbound
    have hdt_le : DecisionTree.complexity f ≤ t.depth := DecisionTree.complexity_le_depth ht
    have hnat : t.depth * k ≤ 4 * p.depth := by exact_mod_cast hbound
    calc DecisionTree.complexity f * k ≤ t.depth * k := Nat.mul_le_mul_right k hdt_le
      _ ≤ 4 * p.depth := hnat
      _ ≤ 4 * commComplexity F S := Nat.mul_le_mul_left 4 hp_depth
  · -- Upper bound via `Cslib.Communication.Lifting.ecomplexity_lift_le`.
    obtain ⟨t, ht, htd⟩ := exists_computes_depth_eq_complexity f
    have hup := Lifting.ecomplexity_lift_le (m := 2 ^ k) (R := fun z o ↦ o = f z) ht
    have hclog : Nat.clog 2 (2 ^ k) = k := Nat.clog_pow 2 k (by decide)
    rw [hclog, htd] at hup
    have hcomap : Protocol.ecomplexityFun (fun xA xB ↦ F (mergeBipartition S xA xB)) ≤
        Protocol.ecomplexityFun (fun x y ↦ f (Lifting.ind (m := 2 ^ k) x y)) := by
      have heq : (fun xA xB ↦ F (mergeBipartition S xA xB)) =
          fun xA xB ↦ f (Lifting.ind (m := 2 ^ k) (ofA xA) (ofB xB)) :=
        funext₂ fun xA xB ↦ (hmerge_of xA xB).symm
      rw [heq]
      exact Protocol.ecomplexityFun_comap_le (fun x y ↦ f (Lifting.ind (m := 2 ^ k) x y)) ofA ofB
    have hrel : Protocol.ecomplexityFun (fun x y ↦ f (Lifting.ind (m := 2 ^ k) x y)) =
        Protocol.ecomplexity (Lifting.lift (m := 2 ^ k) (fun z o ↦ o = f z)) Set.univ Set.univ := by
      simp only [Protocol.ecomplexityFun]
      congr 1
      funext x y o
      simp only [Lifting.lift]
      exact propext eq_comm
    have hfin : (commComplexity F S : ℕ∞) ≤ (DecisionTree.complexity f * (k + 1) : ℕ) := by
      rw [coe_commComplexity]
      exact hcomap.trans (hrel ▸ hup)
    exact_mod_cast hfin

/-- **Theorem `proposition:lifting-gpw`** (Göös–Pitassi–Watson / Raz–McKenzie lifting):
for `k = liftingAddrBits n = 6 ⌈log₂ n⌉ + 28`, every `n ≥ 2`, and every Boolean function
`f : {0,1}^n → {0,1}`, the communication complexity of `f ∘ IND_{k + 2^k}` under the
address/target bi-partition satisfies
`D(f) * k ≤ 4 * CC(f ∘ IND_{k + 2^k})` and `CC(f ∘ IND_{k + 2^k}) ≤ D(f) * (k + 1)`. -/
theorem thm_lifting_gpw {n : ℕ} (hn : 2 ≤ n) (f : BooleanFunction n) :
    let k := liftingAddrBits n
    let F := compose f (indexFunc k)
    let S := liftingBipartition n k
    DecisionTree.complexity f * k ≤ 4 * commComplexity F S ∧
    commComplexity F S ≤ DecisionTree.complexity f * (k + 1) := by
  obtain ⟨hm16, hsqrt⟩ := lifting_param_ineq n hn
  exact lifting_comm_bounds f hm16 hsqrt

/-! ### Main implications: Theorems `thm:cc-deg-bs-implications` and `thm:corollary_of_main_cc` -/

/-- Logarithmic comparison estimates for the lifted dimension `N = n * (k + 2^k)` with
`k = liftingAddrBits n` and `n ≥ 2`. -/
private theorem lifting_log_estimates {n : ℕ} (hn : 2 ≤ n) :
    let k := liftingAddrBits n
    let N := n * (k + 2 ^ k)
    2 ≤ N ∧
    (1 : ℝ) ≤ Real.logb 2 (n : ℝ) ∧
    (k + 1 : ℝ) ^ 2 / (k : ℝ) ≤ 45 * Real.logb 2 (n : ℝ) ∧
    Real.logb 2 (N : ℝ) ≤ 45 * Real.logb 2 (n : ℝ) := by
  intro k N
  have hlogn_ge : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (show 0 < n by omega))]
    norm_num
    exact_mod_cast hn
  have hclog_le : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
    have hpos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
      by_contra hle
      push Not at hle
      have : Nat.clog 2 n ≤ Nat.clog 2 n - 1 := (Nat.clog_le_iff_le_pow (by decide)).2 hle
      omega
    have hreal : (2 : ℝ) ^ (Nat.clog 2 n - 1 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hlt.le
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hreal
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hpos
    linarith
  have hk_ge : 28 ≤ k := by simp [k, liftingAddrBits]
  have hk_le : (k : ℝ) ≤ 6 * Real.logb 2 (n : ℝ) + 34 := by
    simp only [k, liftingAddrBits, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hratio : (k + 1 : ℝ) ^ 2 / (k : ℝ) ≤ 45 * Real.logb 2 (n : ℝ) := by
    rw [div_le_iff₀ hk_pos]
    have h1 : (k : ℝ) ≥ 28 := by exact_mod_cast hk_ge
    have h2 : (k : ℝ) + 3 ≤ 45 * Real.logb 2 (n : ℝ) := by linarith
    nlinarith
  have hN_ge : 2 ≤ N := by
    have hk_pos_nat : 0 < k := by have := hk_ge; omega
    exact le_trans hn (Nat.le_mul_of_pos_right n (Nat.add_pos_left hk_pos_nat _))
  have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ (45 * Real.logb 2 (n : ℝ)) := by
    -- `N = n * (k + 2^k) ≤ n * 2^(k + 1) = 2^(log₂ n + k + 1) ≤ 2^(45 * log₂ n)`.
    have hk_lt_pow : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
    have hN_nat : N ≤ n * (2 ^ (k + 1)) := by
      calc N = n * (k + 2 ^ k) := rfl
        _ ≤ n * (2 ^ k + 2 ^ k) := Nat.mul_le_mul_left n (Nat.add_le_add_right hk_lt_pow _)
        _ = n * 2 ^ (k + 1) := by rw [pow_succ, mul_two]
    have hn_eq : (n : ℝ) = (2 : ℝ) ^ (Real.logb 2 (n : ℝ)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast (show 0 < n by omega))).symm
    calc (N : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (k + 1 : ℕ) := by exact_mod_cast hN_nat
      _ = (2 : ℝ) ^ (Real.logb 2 (n : ℝ)) * (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) := by
            conv_lhs => rw [hn_eq]
            rw [Real.rpow_natCast]
      _ = (2 : ℝ) ^ (Real.logb 2 (n : ℝ) + ((k + 1 : ℕ) : ℝ)) :=
            (Real.rpow_add (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ (45 * Real.logb 2 (n : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            push_cast
            linarith
  have hlogN : Real.logb 2 (N : ℝ) ≤ 45 * Real.logb 2 (n : ℝ) := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (by exact_mod_cast (show 0 < N by omega)) hN_le
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
  exact ⟨hN_ge, hlogn_ge, hratio, hlogN⟩

/-- **Theorem `thm:cc-deg-bs-implications` (1)**: if for all Boolean functions `f` (on `N ≥ 2`
bits) and all bi-partitions `S`, `CC(f, S) = O(deg(f)^2 · polylog(N))`, then for all Boolean
functions `f` (on `n ≥ 2` bits), `D(f) = O(deg(f)^2 · polylog(n))`. -/
theorem thm_cc_deg_implication
    (hCC : ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (f : BooleanFunction N) (S : Finset (Fin N)),
        (commComplexity f S : ℝ) ≤ C * (degree f : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ d) :
    ∃ (C' : ℝ) (d' : ℕ), 0 ≤ C' ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (f : BooleanFunction n),
        (DecisionTree.complexity f : ℝ) ≤
          C' * (degree f : ℝ) ^ 2 * (Real.logb 2 (n : ℝ)) ^ d' := by
  obtain ⟨C, d, hC, hbound⟩ := hCC
  refine ⟨4 * C * 45 ^ (d + 1), d + 1, by positivity, fun n hn f ↦ ?_⟩
  let k := liftingAddrBits n
  let F := compose f (indexFunc k)
  let S := liftingBipartition n k
  let N := n * (k + 2 ^ k)
  obtain ⟨hN2, hlogn1, hratio, hlogN⟩ := lifting_log_estimates hn
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hN2)
  have hlift_nat : DecisionTree.complexity f * k ≤ 4 * commComplexity F S :=
    (thm_lifting_gpw hn f).1
  have hlift : (DecisionTree.complexity f : ℝ) * (k : ℝ) ≤ 4 * (commComplexity F S : ℝ) := by
    exact_mod_cast hlift_nat
  have hccF := hbound N hN2 F S
  have hdegF_nat : degree F = degree f * (k + 1) := by
    have h1 := prop_tal_deg_composition f (indexFunc k)
    rwa [degree_indexFunc] at h1
  have hdegF : (degree F : ℝ) = (degree f : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast hdegF_nat
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 28 ≤ k := by simp [k, liftingAddrBits]
    exact_mod_cast (show 0 < k by omega)
  have hlogN_pow : (Real.logb 2 (N : ℝ)) ^ d ≤ 45 ^ d * (Real.logb 2 (n : ℝ)) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Real.logb_nonneg (by norm_num) hN1) hlogN d
  calc (DecisionTree.complexity f : ℝ)
      ≤ 4 * (commComplexity F S : ℝ) / (k : ℝ) := (le_div_iff₀ hk_pos).2 hlift
    _ ≤ 4 * (C * (degree F : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ d) / (k : ℝ) := by gcongr
    _ = 4 * C * (degree f : ℝ) ^ 2 *
          (((k + 1 : ℝ) ^ 2 / (k : ℝ)) * (Real.logb 2 (N : ℝ)) ^ d) := by
        rw [hdegF]
        push_cast
        ring
    _ ≤ 4 * C * (degree f : ℝ) ^ 2 *
          ((45 * Real.logb 2 (n : ℝ)) * (45 ^ d * (Real.logb 2 (n : ℝ)) ^ d)) := by
        have hlogN_nn : 0 ≤ (Real.logb 2 (N : ℝ)) ^ d :=
          pow_nonneg (Real.logb_nonneg (by norm_num) hN1) d
        have h1 : (k + 1 : ℝ) ^ 2 / (k : ℝ) * (Real.logb 2 (N : ℝ)) ^ d ≤
            (45 * Real.logb 2 (n : ℝ)) * (45 ^ d * (Real.logb 2 (n : ℝ)) ^ d) :=
          mul_le_mul hratio hlogN_pow hlogN_nn (by positivity)
        have h2 : 0 ≤ 4 * C * (degree f : ℝ) ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_left h1 h2
    _ = (4 * C * 45 ^ (d + 1)) * (degree f : ℝ) ^ 2 * (Real.logb 2 (n : ℝ)) ^ (d + 1) := by
        rw [pow_succ, pow_succ]
        ring

/-- **Theorem `thm:cc-deg-bs-implications` (2)**: if for all Boolean functions `f` (on `N ≥ 2`
bits) and all bi-partitions `S`, `CC(f, S) = O(bs(f)^2 · polylog(N))`, then for all Boolean
functions `f` (on `n ≥ 2` bits), `D(f) = O(fbs(f)^2 · polylog(n))`. -/
theorem thm_cc_bs_implication
    (hCC : ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (f : BooleanFunction N) (S : Finset (Fin N)),
        (commComplexity f S : ℝ) ≤
          C * (blockSensitivity f : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ d) :
    ∃ (C' : ℝ) (d' : ℕ), 0 ≤ C' ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (f : BooleanFunction n),
        (DecisionTree.complexity f : ℝ) ≤
          C' * (fractionalBlockSensitivity f) ^ 2 * (Real.logb 2 (n : ℝ)) ^ d' := by
  obtain ⟨C, d, hC, hbound⟩ := hCC
  refine ⟨4 * C * 45 ^ (d + 1), d + 1, by positivity, fun n hn f ↦ ?_⟩
  let k := liftingAddrBits n
  let F := compose f (indexFunc k)
  let S := liftingBipartition n k
  let N := n * (k + 2 ^ k)
  obtain ⟨hN2, hlogn1, hratio, hlogN⟩ := lifting_log_estimates hn
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hN2)
  have hlift_nat : DecisionTree.complexity f * k ≤ 4 * commComplexity F S :=
    (thm_lifting_gpw hn f).1
  have hlift : (DecisionTree.complexity f : ℝ) * (k : ℝ) ≤ 4 * (commComplexity F S : ℝ) := by
    exact_mod_cast hlift_nat
  have hccF := hbound N hN2 F S
  have hbsF : (blockSensitivity F : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * fractionalBlockSensitivity f :=
    blockSensitivity_compose_indexFunc_le f
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 28 ≤ k := by simp [k, liftingAddrBits]
    exact_mod_cast (show 0 < k by omega)
  have hlogN_pow : (Real.logb 2 (N : ℝ)) ^ d ≤ 45 ^ d * (Real.logb 2 (n : ℝ)) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Real.logb_nonneg (by norm_num) hN1) hlogN d
  have hlogN_nn : 0 ≤ (Real.logb 2 (N : ℝ)) ^ d :=
    pow_nonneg (Real.logb_nonneg (by norm_num) hN1) d
  calc (DecisionTree.complexity f : ℝ)
      ≤ 4 * (commComplexity F S : ℝ) / (k : ℝ) := (le_div_iff₀ hk_pos).2 hlift
    _ ≤ 4 * (C * (blockSensitivity F : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ d) / (k : ℝ) := by gcongr
    _ ≤ 4 * (C * ((((k + 1 : ℕ) : ℝ) * fractionalBlockSensitivity f) ^ 2) *
          (Real.logb 2 (N : ℝ)) ^ d) / (k : ℝ) := by gcongr
    _ = 4 * C * (fractionalBlockSensitivity f) ^ 2 *
          (((k + 1 : ℝ) ^ 2 / (k : ℝ)) * (Real.logb 2 (N : ℝ)) ^ d) := by
        push_cast
        ring
    _ ≤ 4 * C * (fractionalBlockSensitivity f) ^ 2 *
          ((45 * Real.logb 2 (n : ℝ)) * (45 ^ d * (Real.logb 2 (n : ℝ)) ^ d)) := by
        have h1 : (k + 1 : ℝ) ^ 2 / (k : ℝ) * (Real.logb 2 (N : ℝ)) ^ d ≤
            (45 * Real.logb 2 (n : ℝ)) * (45 ^ d * (Real.logb 2 (n : ℝ)) ^ d) :=
          mul_le_mul hratio hlogN_pow hlogN_nn (by positivity)
        have h2 : 0 ≤ 4 * C * (fractionalBlockSensitivity f) ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_left h1 h2
    _ = (4 * C * 45 ^ (d + 1)) * (fractionalBlockSensitivity f) ^ 2 *
          (Real.logb 2 (n : ℝ)) ^ (d + 1) := by
        rw [pow_succ, pow_succ]
        ring

/-- Helper bound `CC(f, S) ≤ 4 * rank(f) * log₂ n` for `n ≥ 2`. -/
private theorem commComplexity_le_four_mul_rank_logb {n : ℕ} (hn : 2 ≤ n)
    (f : BooleanFunction n) (S : Finset (Fin n)) :
    (commComplexity f S : ℝ) ≤ 4 * (decisionTreeRank f : ℝ) * Real.logb 2 (n : ℝ) := by
  have h1 := (prop_lifting_cc_subcube_dt f S).1
  have h2 := (prop_lifting_rank_subcube f).2
  have hnat : commComplexity f S ≤ 2 * (decisionTreeRank f * (Nat.log 2 n + 1)) :=
    h1.trans (Nat.mul_le_mul_left 2 h2)
  have hlogn : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (show 0 < n by omega))]
    norm_num
    exact_mod_cast hn
  calc (commComplexity f S : ℝ)
      ≤ 2 * ((decisionTreeRank f : ℝ) * ((Nat.log 2 n : ℝ) + 1)) := by exact_mod_cast hnat
    _ ≤ 2 * ((decisionTreeRank f : ℝ) * (2 * Real.logb 2 (n : ℝ))) := by
        have hr : 0 ≤ (decisionTreeRank f : ℝ) := Nat.cast_nonneg _
        nlinarith
    _ = 4 * (decisionTreeRank f : ℝ) * Real.logb 2 (n : ℝ) := by ring

/-- **Theorem `thm:corollary_of_main_cc` (for `rank`)**: polylog-quadratic upper bounds on
decision tree rank in terms of `deg` (resp. `bs`) imply polylog-quadratic upper bounds on `D`
in terms of `deg` (resp. `fbs`). -/
theorem thm_corollary_of_main_cc_rank :
    ((∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧
        ∀ (N : ℕ), 2 ≤ N → ∀ (f : BooleanFunction N),
          (decisionTreeRank f : ℝ) ≤ C * (degree f : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ d) →
      ∃ (C' : ℝ) (d' : ℕ), 0 ≤ C' ∧
        ∀ (n : ℕ), 2 ≤ n → ∀ (f : BooleanFunction n),
          (DecisionTree.complexity f : ℝ) ≤
            C' * (degree f : ℝ) ^ 2 * (Real.logb 2 (n : ℝ)) ^ d') ∧
    ((∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧
        ∀ (N : ℕ), 2 ≤ N → ∀ (f : BooleanFunction N),
          (decisionTreeRank f : ℝ) ≤
            C * (blockSensitivity f : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ d) →
      ∃ (C' : ℝ) (d' : ℕ), 0 ≤ C' ∧
        ∀ (n : ℕ), 2 ≤ n → ∀ (f : BooleanFunction n),
          (DecisionTree.complexity f : ℝ) ≤
            C' * (fractionalBlockSensitivity f) ^ 2 * (Real.logb 2 (n : ℝ)) ^ d') := by
  constructor
  · rintro ⟨C, d, hC, hbound⟩
    refine thm_cc_deg_implication ⟨4 * C, d + 1, by positivity, fun N hN f S ↦ ?_⟩
    have hlogN : 0 ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
    calc (commComplexity f S : ℝ)
        ≤ 4 * (decisionTreeRank f : ℝ) * Real.logb 2 (N : ℝ) :=
          commComplexity_le_four_mul_rank_logb hN f S
      _ ≤ 4 * (C * (degree f : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ d) * Real.logb 2 (N : ℝ) := by
          gcongr
          exact hbound N hN f
      _ = (4 * C) * (degree f : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ (d + 1) := by
          rw [pow_succ]; ring
  · rintro ⟨C, d, hC, hbound⟩
    refine thm_cc_bs_implication ⟨4 * C, d + 1, by positivity, fun N hN f S ↦ ?_⟩
    have hlogN : 0 ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
    calc (commComplexity f S : ℝ)
        ≤ 4 * (decisionTreeRank f : ℝ) * Real.logb 2 (N : ℝ) :=
          commComplexity_le_four_mul_rank_logb hN f S
      _ ≤ 4 * (C * (blockSensitivity f : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ d) *
            Real.logb 2 (N : ℝ) := by
          gcongr
          exact hbound N hN f
      _ = (4 * C) * (blockSensitivity f : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ (d + 1) := by
          rw [pow_succ]; ring

/-- **Theorem `thm:corollary_of_main_cc` (for `PDT`)**: polylog-quadratic upper bounds on
parity decision tree complexity in terms of `deg` (resp. `bs`) imply polylog-quadratic upper
bounds on `D` in terms of `deg` (resp. `fbs`). -/
theorem thm_corollary_of_main_cc_pdt :
    ((∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧
        ∀ (N : ℕ), 2 ≤ N → ∀ (f : BooleanFunction N),
          (parityDecisionTreeComplexity f : ℝ) ≤
            C * (degree f : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ d) →
      ∃ (C' : ℝ) (d' : ℕ), 0 ≤ C' ∧
        ∀ (n : ℕ), 2 ≤ n → ∀ (f : BooleanFunction n),
          (DecisionTree.complexity f : ℝ) ≤
            C' * (degree f : ℝ) ^ 2 * (Real.logb 2 (n : ℝ)) ^ d') ∧
    ((∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧
        ∀ (N : ℕ), 2 ≤ N → ∀ (f : BooleanFunction N),
          (parityDecisionTreeComplexity f : ℝ) ≤
            C * (blockSensitivity f : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ d) →
      ∃ (C' : ℝ) (d' : ℕ), 0 ≤ C' ∧
        ∀ (n : ℕ), 2 ≤ n → ∀ (f : BooleanFunction n),
          (DecisionTree.complexity f : ℝ) ≤
            C' * (fractionalBlockSensitivity f) ^ 2 * (Real.logb 2 (n : ℝ)) ^ d') := by
  constructor
  · rintro ⟨C, d, hC, hbound⟩
    refine thm_cc_deg_implication ⟨2 * C, d, by positivity, fun N hN f S ↦ ?_⟩
    calc (commComplexity f S : ℝ)
        ≤ 2 * (parityDecisionTreeComplexity f : ℝ) := by
          exact_mod_cast commComplexity_le_two_mul_pdt f S
      _ ≤ 2 * (C * (degree f : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ d) := by
          gcongr
          exact hbound N hN f
      _ = (2 * C) * (degree f : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ d := by ring
  · rintro ⟨C, d, hC, hbound⟩
    refine thm_cc_bs_implication ⟨2 * C, d, by positivity, fun N hN f S ↦ ?_⟩
    calc (commComplexity f S : ℝ)
        ≤ 2 * (parityDecisionTreeComplexity f : ℝ) := by
          exact_mod_cast commComplexity_le_two_mul_pdt f S
      _ ≤ 2 * (C * (blockSensitivity f : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ d) := by
          gcongr
          exact hbound N hN f
      _ = (2 * C) * (blockSensitivity f : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ d := by ring

end Papers.arxiv_2209_08042
