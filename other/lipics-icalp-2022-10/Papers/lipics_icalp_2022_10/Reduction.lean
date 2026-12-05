/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Alrabiah, Eshan Chattopadhyay, Jesse
   Goodman, Xin Li, and João Ribeiro, "Low-Degree Polynomials Extract From Local Sources",
   lipics-icalp-2022-10, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.10. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2022_10.ReductionLocal
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.MinEntropy.ChainRule
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Depolarizing Local NOBF Sources (Lemma 4.6, Theorem 4.1 / Theorem 2)

Formalizes:
* `lemma_4_6`: reducing any `(δ, k')`-biased `d`-local NOBF source to an `ε`-close convex
  combination of `(0, k'')`-biased `d`-local NOBF sources (`k'' ≥ (1 - δ) k' / 4`,
  `ε = 2 ^ (-k'' / 4)`).
* `theorem_4_1` / `theorem_2`: full reduction from `d`-local sources to `d`-local NOBF sources.
-/

public section

namespace Papers.lipics_icalp_2022_10

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open Finset
open scoped ENNReal

/-! ### Lemma 4.6 (Depolarizing a Biased Local NOBF Source via Chernoff) -/

/-- **Lemma 4.6**: Any `(δ, k')`-biased `d`-local NOBF source (`δ ≥ 0`) is `ε`-close to a convex
combination of `(0, k'')`-biased `d`-local NOBF sources where `k'' = Nat.ceil ((1 - δ) * k' / 4)`
satisfies `k'' ≥ (1 - δ) * k' / 4` and `ε = 2 ^ (-k'' / 4)`. -/
theorem lemma_4_6 {n d k' : ℕ} {δ : ℝ} (_hδ : 0 ≤ δ) {X : PMF (BitString n)}
    (hX : IsBiasedLocalNOBFSource δ d k' X) :
    let k'' := Nat.ceil ((1 - δ) * (k' : ℝ) / 4)
    ∃ Y : PMF (BitString n),
      dist X Y ≤ (2 : ℝ) ^ (-(k'' : ℝ) / 4) ∧
      InConvexHull Y {Z : PMF (BitString n) | IsBiasedLocalNOBFSource 0 d k'' Z} := by
  classical
  rcases hX with ⟨S, p, g, hSk, hp, hgood, hbad, rfl⟩
  let μ₀ : ℝ := (1 - δ) * (k' : ℝ)
  let k'' : ℕ := Nat.ceil (μ₀ / 4)
  change ∃ Y, dist ((PMF.pi p).map g) Y ≤ (2 : ℝ) ^ (-(k'' : ℝ) / 4) ∧
    InConvexHull Y {Z : PMF (BitString n) | IsBiasedLocalNOBFSource 0 d k'' Z}
  by_cases hμ0 : μ₀ ≤ 0
  · have hμ4 : μ₀ / 4 ≤ 0 := by linarith
    have hk0 : k'' = 0 := Nat.ceil_eq_zero.mpr hμ4
    refine ⟨(PMF.pi p).map g, by simp [hk0], ?_⟩
    refine ⟨S → Bool, inferInstance, PMF.pi p, fun y => PMF.pure (g y), ?_, rfl⟩
    intro y _
    change IsLocalNOBFSource d k'' (PMF.pure (g y))
    rw [isLocalNOBFSource_iff_uniform]
    refine ⟨∅, fun _ => g y, by simp [hk0], fun _ i => False.elim (Finset.notMem_empty _ i.2),
      fun j _ => ⟨∅, by simp, fun _ _ _ => rfl⟩, (PMF.map_const _ (g y)).symm⟩
  push Not at hμ0
  have h1δ_pos : 0 < 1 - δ := by
    by_contra hle; push Not at hle
    exact (mul_nonpos_of_nonpos_of_nonneg hle (Nat.cast_nonneg _)).not_gt hμ0
  have hk'_pos : 1 ≤ k' := by
    by_contra hlt
    have hk0 : k' = 0 := by omega
    simp [μ₀, hk0] at hμ0
  have hS_ne : S.Nonempty := Finset.card_pos.mp (hSk ▸ hk'_pos)
  let s₀ : Fin n := hS_ne.choose
  have hs₀ : s₀ ∈ S := hS_ne.choose_spec
  let i₀ : S := ⟨s₀, hs₀⟩
  let S' := {i : S // i ≠ i₀}
  have hpi_factor (q : PMF Bool) :
      PMF.pi (fun i : S => if i = i₀ then q else p i) =
        (PMF.pi (fun i : S' => p i.1)).bind fun y' => q.map fun b i =>
          if h : i = i₀ then b else y' ⟨i, h⟩ := by
    ext y
    rw [PMF.pi_apply, PMF.bind_apply, tsum_fintype]
    have hprod_split :
        (∏ i : S, (if i = i₀ then q else p i) (y i)) =
          q (y i₀) * ∏ i : S', p i.1 (y i.1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp only [ite_true]
      congr 1
      refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
      · rintro ⟨i, hi⟩ _; exact ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩
      · intro i hi; simp [(Finset.mem_erase.mp hi).1]
    have hterm (y' : S' → Bool) :
        PMF.pi (fun i : S' => p i.1) y' * (q.map fun b i => if h : i = i₀ then b else y' ⟨i, h⟩) y =
          if y' = (fun i : S' => y i.1) then q (y i₀) * ∏ i : S', p i.1 (y i.1) else 0 := by
      by_cases hy' : y' = (fun i : S' => y i.1)
      · subst hy'
        simp only [ite_true, PMF.map_apply, tsum_fintype, Fintype.sum_bool, PMF.pi_apply]
        cases hyi : y i₀
        · have hne : (fun i => if h : i = i₀ then true else y i) ≠ y := by
            intro h; have := congrFun h i₀; simp [hyi] at this
          have heq : (fun i => if h : i = i₀ then false else y i) = y := by
            funext i; split_ifs with hi
            · subst hi; exact hyi.symm
            · rfl
          by_cases h1 : y = fun i => if h : i = i₀ then true else y i
          · exact False.elim (hne h1.symm)
          · by_cases h2 : y = fun i => if h : i = i₀ then false else y i
            · rw [eq_false h1, eq_true h2]; simp [mul_comm]
            · exact False.elim (h2 heq.symm)
        · have heq : (fun i => if h : i = i₀ then true else y i) = y := by
            funext i; split_ifs with hi
            · subst hi; exact hyi.symm
            · rfl
          have hne : (fun i => if h : i = i₀ then false else y i) ≠ y := by
            intro h; have := congrFun h i₀; simp [hyi] at this
          by_cases h1 : y = fun i => if h : i = i₀ then true else y i
          · by_cases h2 : y = fun i => if h : i = i₀ then false else y i
            · exact False.elim (hne h2.symm)
            · rw [eq_true h1, eq_false h2]; simp [mul_comm]
          · exact False.elim (h1 heq.symm)
      · simp only [hy', ite_false, mul_eq_zero, PMF.map_apply, tsum_fintype]
        right
        exact Finset.sum_eq_zero fun b _ => by
          have hne : y ≠ fun i => if h : i = i₀ then b else y' ⟨i, h⟩ := by
            intro heq; apply hy'; funext ⟨i, hi⟩; simpa [hi] using (congrFun heq i).symm
          simp [hne]
    simp_rw [hterm]
    rw [Finset.sum_eq_single (fun i : S' => y i.1)]
    · simpa [hprod_split]
    · intro y' _ hy'; simp [hy']
    · intro hy'; exact False.elim (hy' (Finset.mem_univ _))
  -- Case 2: `0 < μ₀ < 4`, so `k'' = 1`.
  by_cases hμ4 : μ₀ < 4
  · have hk1 : k'' = 1 := (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by linarith, by linarith⟩
    let p' : S → PMF Bool := fun i => if i = i₀ then PMF.uniformOfFintype Bool else p i
    refine ⟨(PMF.pi p').map g, ?_, ?_⟩
    · have hdist_p : dist (PMF.pi p) (PMF.pi p') ≤ 1 / 2 := by
        have hp_l : PMF.pi p = PMF.pi (fun i => if i = i₀ then p i₀ else p i) := by
          congr 1; funext i; split_ifs with h <;> simp [h]
        rw [hp_l, hpi_factor (p i₀), hpi_factor (PMF.uniformOfFintype Bool)]
        have h12 : dist (p i₀) (PMF.uniformOfFintype Bool) ≤ 1 / 2 := by
          rw [dist_uniformOfFintype_bool]
          have hsum1 : ((p i₀) true).toReal + ((p i₀) false).toReal = 1 := by
            have := sum_toReal (p i₀); simpa [Fintype.sum_bool] using this
          have h0 : 0 ≤ ((p i₀) true).toReal := ENNReal.toReal_nonneg
          have h0' : 0 ≤ ((p i₀) false).toReal := ENNReal.toReal_nonneg
          rw [abs_le]; constructor <;> linarith
        refine (dist_bind_le_of_compl_le (PMF.pi fun i : S' => p i.1) _ _ Set.univ (δ := 0)
          (ε := 1 / 2) (by positivity) (by simp) fun y' _ _ => ?_).trans (by simp)
        exact (dist_map_le _ _ _).trans h12
      have hdist_g := (dist_map_le (PMF.pi p) (PMF.pi p') g).trans hdist_p
      refine hdist_g.trans ?_
      rw [hk1]
      have h2pow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 4) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      linarith
    · refine ⟨S' → Bool, inferInstance, PMF.pi (fun i : S' => p i.1),
        fun y' => (PMF.uniformOfFintype (({s₀} : Finset (Fin n)) → Bool)).map
          (fun b => g (fun i => if h : i = i₀ then b ⟨s₀, Finset.mem_singleton_self _⟩
            else y' ⟨i, h⟩)), ?_, ?_⟩
      · intro y' _
        change IsLocalNOBFSource d k'' _
        rw [isLocalNOBFSource_iff_uniform]
        refine ⟨{s₀}, fun b => g (fun i => if h : i = i₀ then b ⟨s₀, Finset.mem_singleton_self _⟩
            else y' ⟨i, h⟩), by simp [hk1], ?_, ?_, rfl⟩
        · intro b ⟨i, hi⟩
          have heq : i = s₀ := Finset.mem_singleton.mp hi
          subst heq
          change g (fun i => if h : i = i₀ then b ⟨s₀, Finset.mem_singleton_self _⟩
            else y' ⟨i, h⟩) i₀.1 = b ⟨s₀, hi⟩
          rw [hgood _ i₀]
          simp [i₀]
        · intro j hj
          by_cases hjS : j ∈ S
          · have hne : (⟨j, hjS⟩ : S) ≠ i₀ := fun h => hj
              (Finset.mem_singleton.mpr (congrArg Subtype.val h))
            refine ⟨∅, by simp, fun b₁ b₂ _ => ?_⟩
            change g (fun i => if h : i = i₀ then b₁ ⟨s₀, Finset.mem_singleton_self _⟩
              else y' ⟨i, h⟩) (⟨j, hjS⟩ : S).1 =
              g (fun i => if h : i = i₀ then b₂ ⟨s₀, Finset.mem_singleton_self _⟩
                else y' ⟨i, h⟩) (⟨j, hjS⟩ : S).1
            rw [hgood _ ⟨j, hjS⟩, hgood _ ⟨j, hjS⟩]
            simp [hne]
          · obtain ⟨T, hTd, hdepT⟩ := hbad j hjS
            by_cases hsT : i₀ ∈ T
            · have h1d : 1 ≤ d := Nat.succ_le_of_lt ((Finset.card_pos.mpr ⟨i₀, hsT⟩).trans_le hTd)
              refine ⟨{⟨s₀, Finset.mem_singleton_self _⟩}, by simpa using h1d, fun b₁ b₂ hb => ?_⟩
              refine hdepT _ _ fun s hs => ?_
              by_cases hsi : s = i₀
              · subst hsi; simp [hb ⟨s₀, Finset.mem_singleton_self _⟩ (Finset.mem_singleton_self _)]
              · simp [hsi]
            · refine ⟨∅, by simp, fun b₁ b₂ _ => ?_⟩
              refine hdepT _ _ fun s hs => ?_
              have hsi : s ≠ i₀ := fun h => hsT (h ▸ hs)
              simp [hsi]
      · have hp' : PMF.pi p' =
            (PMF.pi (fun i : S' => p i.1)).bind fun y' =>
              (PMF.uniformOfFintype (({s₀} : Finset (Fin n)) → Bool)).map fun b i =>
                if h : i = i₀ then b ⟨s₀, Finset.mem_singleton_self _⟩ else y' ⟨i, h⟩ := by
          rw [show p' = fun i => if i = i₀ then PMF.uniformOfFintype Bool else p i from rfl,
            hpi_factor]
          congr 1
          funext y'
          let e₀ : (({s₀} : Finset (Fin n)) → Bool) ≃ Bool :=
            { toFun := fun b => b ⟨s₀, Finset.mem_singleton_self _⟩
              invFun := fun x _ => x
              left_inv := fun b => funext fun ⟨x, hx⟩ => by
                have := Finset.mem_singleton.mp hx; subst this; rfl
              right_inv := fun _ => rfl }
          rw [← PMF.uniformOfFintype_map_equiv e₀, PMF.map_comp]
          rfl
        rw [hp', PMF.map_bind]
        congr 1; funext y'; rw [PMF.map_comp]; rfl
  -- Case 3: `4 ≤ μ₀`. Two-stage coin coupling + Chernoff bound.
  push Not at hμ4
  let q : S → ℝ := fun i => min ((p i true).toReal) ((p i false).toReal)
  have hsum_p (i : S) : (p i true).toReal + (p i false).toReal = 1 := by
    have := sum_toReal (p i); simpa [Fintype.sum_bool] using this
  have hq_nonneg (i : S) : 0 ≤ q i := le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hq_2ge (i : S) : 1 - δ ≤ 2 * q i := by
    have hmin_id : 2 * q i = (p i true).toReal + (p i false).toReal -
        |(p i true).toReal - (p i false).toReal| := by
      simp only [q]
      cases le_total ((p i true).toReal) ((p i false).toReal) with
      | inl h =>
        rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      | inr h =>
        rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    have hb := hp i
    linarith [hsum_p i]
  have hp_sub_q (i : S) (b : Bool) : 0 ≤ (p i b).toReal - q i := by
    cases b <;> [exact sub_nonneg.mpr (min_le_right _ _); exact sub_nonneg.mpr (min_le_left _ _)]
  let J : ∀ _ : S, PMF (Option Bool × Bool) := fun i =>
    PMF.ofFintype (fun (x : Option Bool × Bool) => match x.1 with
      | none => ENNReal.ofReal (q i)
      | some b => if b = x.2 then ENNReal.ofReal ((p i b).toReal - q i) else 0) (by
      rw [Fintype.sum_prod_type, Fintype.sum_option]
      simp only [Fintype.sum_bool, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false]
      rw [add_zero, zero_add, ← ENNReal.ofReal_add (hq_nonneg i) (hq_nonneg i),
        ← ENNReal.ofReal_add (hp_sub_q i true) (hp_sub_q i false),
        ← ENNReal.ofReal_add (by linarith [hq_nonneg i])
          (by linarith [hp_sub_q i true, hp_sub_q i false])]
      have htot : q i + q i + (((p i true).toReal - q i) + ((p i false).toReal - q i)) = 1 := by
        linarith [hsum_p i]
      rw [htot, ENNReal.ofReal_one])
  let coin : S → PMF (Option Bool) := fun i => (J i).map Prod.fst
  have hcoin_none (i : S) : (coin i none).toReal = 2 * q i := by
    dsimp only [coin]
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool]
    simp only [ite_true, ite_false, Finset.sum_const_zero, add_zero, reduceCtorEq]
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    simp [J, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq_nonneg i), two_mul]
  have hJ_snd (i : S) : (J i).map Prod.snd = p i := by
    ext b
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool]
    cases b <;>
      simp [J, PMF.ofFintype_apply, ← ENNReal.ofReal_add (hq_nonneg i) (hp_sub_q i _),
        ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  have hk''_le_k' : k'' ≤ k' := by
    have h1δ_le : 1 - δ ≤ 1 := by
      have := hp i₀; have := hsum_p i₀
      have : 0 ≤ (p i₀ true).toReal := ENNReal.toReal_nonneg
      have : 0 ≤ (p i₀ false).toReal := ENNReal.toReal_nonneg
      linarith
    have hlt_k' : μ₀ / 4 + 1 ≤ k' := by
      have hμ_le : μ₀ ≤ k' := mul_le_of_le_one_left (Nat.cast_nonneg _) h1δ_le
      have hk4 : (4 : ℝ) ≤ k' := hμ4.trans hμ_le
      linarith
    exact_mod_cast (Nat.ceil_lt_add_one (by positivity : 0 ≤ μ₀ / 4)).le.trans hlt_k'
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq (hSk.symm ▸ hk''_le_k')
  let nobf₀ : PMF (BitString n) :=
    (PMF.uniformOfFintype (S₀ → Bool)).map fun y i =>
      if hi : i ∈ S₀ then y ⟨i, hi⟩ else false
  have hnobf₀ : IsBiasedLocalNOBFSource 0 d k'' nobf₀ := by
    change IsLocalNOBFSource d k'' nobf₀
    rw [isLocalNOBFSource_iff_uniform]
    exact ⟨S₀, _, hS₀_card, fun y ⟨i, hi⟩ => by simp [hi], fun j hj => ⟨∅, by simp,
      fun _ _ _ => by simp [hj]⟩, rfl⟩
  let kernel (c : S → Option Bool) : PMF (BitString n) :=
    (PMF.pi (fun i => conditionalSnd (J i) (c i))).map g
  have hbind_eq : (PMF.pi coin).bind kernel = (PMF.pi p).map g := by
    have hpi : (PMF.pi coin).bind (fun c => PMF.pi fun i => conditionalSnd (J i) (c i)) =
        PMF.pi p := by
      ext y
      rw [PMF.bind_apply, tsum_fintype, PMF.pi_apply]
      have hterm (c : S → Option Bool) :
          PMF.pi coin c * PMF.pi (fun i => conditionalSnd (J i) (c i)) y =
            ∏ i : S, coin i (c i) * conditionalSnd (J i) (c i) (y i) := by
        rw [PMF.pi_apply, PMF.pi_apply, Finset.prod_mul_distrib]
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (i : S) (ci : Option Bool) =>
        coin i ci * conditionalSnd (J i) ci (y i))]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hmarg : ∑ ci : Option Bool, coin i ci * conditionalSnd (J i) ci (y i) =
          (J i).map Prod.snd (y i) := by
        rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ci _ => ?_
        by_cases hci : coin i ci = 0
        · simp only [hci, zero_mul]
          have hzero_ci : ∀ b : Bool, J i (ci, b) = 0 := by
            have hcoin_zero :
                ∑ a : Option Bool, ∑ b : Bool, (if ci = a then J i (a, b) else 0) = 0 := by
              have h1 : (∑ x : Option Bool × Bool, if ci = x.1 then J i x else 0) = coin i ci := by
                dsimp only [coin]
                rw [PMF.map_apply, tsum_fintype]
                convert rfl
              rw [Fintype.sum_prod_type] at h1
              exact h1.trans hci
            rw [Finset.sum_eq_single ci] at hcoin_zero
            · simp only [ite_true, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left]
                at hcoin_zero
              exact hcoin_zero
            · intro a _ ha; simp [ha.symm]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          symm
          exact Finset.sum_eq_zero fun b _ => by simp [hzero_ci b]
        · rw [Fintype.sum_bool]
          have hmul_c := fun b => marginal_mul_conditionalSnd (J i) ci b
          cases hyi : y i
          · simpa [coin, hyi] using hmul_c false
          · simpa [coin, hyi] using hmul_c true
      rw [hmarg, hJ_snd i]
    rw [← hpi, PMF.map_bind]
  let goodCoords (c : S → Option Bool) : Finset S := Finset.univ.filter fun i => c i = none
  let Y : PMF (BitString n) :=
    (PMF.pi coin).bind fun c => if k'' ≤ (goodCoords c).card then kernel c else nobf₀
  refine ⟨Y, ?_, ?_⟩
  · -- Distance bound via `dist_bind_le_of_compl_le` + `pi_sum_le_one_sub_mul`.
    rw [← hbind_eq]
    refine (dist_bind_le_of_compl_le (PMF.pi coin) kernel
      (fun c => if k'' ≤ (goodCoords c).card then kernel c else nobf₀)
      {c | k'' ≤ (goodCoords c).card} (δ := (2 : ℝ) ^ (-(k'' : ℝ) / 4)) (ε := 0)
      le_rfl ?_ ?_).trans_eq (add_zero _)
    · let score : S → Option Bool → ℝ := fun _ o => match o with | none => 1 | some _ => 0
      have hscore : ∀ (i : S) (o : Option Bool), o ∈ (coin i).support →
          score i o ∈ Set.Icc 0 1 := by
        intro i o _
        cases o <;> simp [score]
      have hmean : μ₀ ≤ ∑ i : S, ∑ o : Option Bool, (coin i o).toReal * score i o := by
        have hsum_i (i : S) : ∑ o : Option Bool, (coin i o).toReal * score i o = 2 * q i := by
          rw [Fintype.sum_option]
          simp [score, hcoin_none i]
        simp_rw [hsum_i]
        calc
          μ₀ = ∑ _i : S, (1 - δ) := by simp [μ₀, hSk]; ring
          _ ≤ ∑ i : S, 2 * q i := Finset.sum_le_sum fun i _ => hq_2ge i
      have hsub : {c : S → Option Bool | k'' ≤ (goodCoords c).card}ᶜ ⊆
          {c : S → Option Bool | ∑ i : S, score i (c i) ≤ (1 - 1 / 2) * μ₀} := by
        intro c hc
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hc ⊢
        have hsum_c : ∑ i : S, score i (c i) = ((goodCoords c).card : ℝ) := by
          have : ∀ i : S, score i (c i) = if c i = none then (1 : ℝ) else 0 := fun i => by
            cases c i <;> simp [score]
          simp_rw [this, Finset.sum_boole, goodCoords]
        have hk_le_half : ((goodCoords c).card : ℝ) ≤ (k'' : ℝ) - 1 := by
          have : (goodCoords c).card + 1 ≤ k'' := hc
          have h1 : ((goodCoords c).card : ℝ) + 1 ≤ k'' := by exact_mod_cast this
          linarith
        have hceil : (k'' : ℝ) - 1 < μ₀ / 4 := by
          have := Nat.ceil_lt_add_one (by positivity : 0 ≤ μ₀ / 4)
          linarith
        linarith
      have hchern := (MeasureTheory.measure_mono (μ := (PMF.pi coin).toOuterMeasure) hsub)
      have htoR : ((PMF.pi coin).toOuterMeasure {c | k'' ≤ (goodCoords c).card}ᶜ).toReal ≤
          ((PMF.pi coin).toOuterMeasure
            {c | ∑ i : S, score i (c i) ≤ (1 - 1 / 2) * μ₀}).toReal :=
        ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) hchern
      refine htoR.trans ((pi_sum_le_one_sub_mul coin score hscore hmean (by norm_num)).trans ?_)
      have hexp : -((1 / 2 : ℝ) ^ 2 * μ₀ / 2) ≤ -(k'' : ℝ) / 4 := by
        have hk_bound : (k'' : ℝ) ≤ μ₀ / 4 + 1 :=
          (Nat.ceil_lt_add_one (by positivity : 0 ≤ μ₀ / 4)).le
        linarith
      have h2exp : Real.exp (-(k'' : ℝ) / 4) ≤ (2 : ℝ) ^ (-(k'' : ℝ) / 4) := by
        rw [Real.rpow_def_of_pos two_pos, Real.exp_le_exp]
        have hlog2 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos two_pos]
        have hk0 : 0 ≤ (k'' : ℝ) := Nat.cast_nonneg _
        nlinarith
      exact (Real.exp_le_exp.mpr hexp).trans h2exp
    · intro c hc _
      simp [Set.mem_ofPred_eq.mp hc]
  · -- Show `InConvexHull Y (IsBiasedLocalNOBFSource 0 d k'')`.
    refine inConvexHull_bind fun c hc => ?_
    by_cases hkc : k'' ≤ (goodCoords c).card
    · simp only [hkc, ite_true]
      obtain ⟨H, hH_sub, hH_card⟩ := Finset.exists_subset_card_eq hkc
      let H_fin : Finset (Fin n) := H.image Subtype.val
      have hH_fin_card : H_fin.card = k'' :=
        (Finset.card_image_of_injective _ Subtype.val_injective).trans hH_card
      let fixSet : Finset S := Finset.univ \ H
      let y_fixed (i : fixSet) : PMF Bool := conditionalSnd (J i.1) (c i.1)
      have hnone_unif (i : H) : conditionalSnd (J i.1) (c i.1) = PMF.uniformOfFintype Bool := by
        have hiG : c i.1 = none := (Finset.mem_filter.mp (hH_sub i.2)).2
        rw [hiG]
        ext b
        have hpos_q : 0 < q i.1 := by linarith [hq_2ge i.1]
        have hne0 : coin i.1 none ≠ 0 := by
          intro h0
          have := hcoin_none i.1
          rw [h0, ENNReal.toReal_zero] at this
          linarith
        have hsupp : none ∈ ((J i.1).map Prod.fst).support := (PMF.mem_support_iff _ _).mpr hne0
        rw [conditionalSnd_apply _ none hsupp, PMF.uniformOfFintype_apply]
        have hcoin_val : coin i.1 none = ENNReal.ofReal (2 * q i.1) := by
          have := hcoin_none i.1
          rw [← this, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
        have hJ_val : J i.1 (none, b) = ENNReal.ofReal (q i.1) := by
          cases b <;> simp [J, PMF.ofFintype_apply]
        rw [show (J i.1).map Prod.fst = coin i.1 from rfl, hcoin_val, hJ_val,
          ← ENNReal.ofReal_div_of_pos (by linarith)]
        have hhalf : q i.1 / (2 * q i.1) = 1 / 2 := by field_simp [hpos_q.ne']
        rw [hhalf]
        simp [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      let stitch_c (yF : fixSet → Bool) (yH : H_fin → Bool) : S → Bool := fun i =>
        if hi : i ∈ H then yH ⟨i.1, Finset.mem_image_of_mem Subtype.val hi⟩
        else yF ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩
      have hpi_c : PMF.pi (fun i => conditionalSnd (J i) (c i)) =
          (PMF.pi y_fixed).bind fun yF =>
            (PMF.uniformOfFintype (H_fin → Bool)).map (stitch_c yF) := by
        ext y
        rw [PMF.pi_apply, PMF.bind_apply, tsum_fintype]
        have hprod_split :
            (∏ i : S, conditionalSnd (J i) (c i) (y i)) =
              (∏ i : H, conditionalSnd (J i.1) (c i.1) (y i.1)) *
                ∏ i : fixSet, y_fixed i (y i.1) := by
          rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun i : S => i ∈ H)]
          congr 1
          · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
              ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a₁ _ a₂ _ h; exact congrArg Subtype.val h
            · rintro ⟨i, hi⟩ _; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
            · intro _ _; rfl
          · refine Finset.prod_bij (fun i hi => ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hi).2⟩⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a₁ _ a₂ _ h; exact congrArg Subtype.val h
            · rintro ⟨i, hi⟩ _
              exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hi).2⟩, rfl⟩
            · intro _ _; rfl
        have hterm (yF : fixSet → Bool) :
            PMF.pi y_fixed yF * ((PMF.uniformOfFintype (H_fin → Bool)).map (stitch_c yF)) y =
              if yF = (fun i : fixSet => y i.1) then
                (∏ i : fixSet, y_fixed i (y i.1)) * ((2 ^ H_fin.card : ℕ) : ENNReal)⁻¹
              else 0 := by
          by_cases hyF : yF = (fun i : fixSet => y i.1)
          · subst hyF
            simp only [ite_true, PMF.pi_apply, PMF.map_apply, tsum_fintype]
            let yH0 : H_fin → Bool := fun j => y ⟨j.1, by
              obtain ⟨i, _, heq⟩ := Finset.mem_image.mp j.2
              exact heq ▸ i.2⟩
            have hy_eq : stitch_c (fun i : fixSet => y i.1) yH0 = y := by
              funext i; by_cases hi : i ∈ H <;> simp [stitch_c, yH0, hi]
            rw [Finset.sum_eq_single yH0]
            · simp [hy_eq, PMF.uniformOfFintype_apply]
            · intro yH _ hyH
              have hne : y ≠ stitch_c (fun i : fixSet => y i.1) yH := by
                intro heq; apply hyH; funext ⟨j, hj⟩
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
                simpa [stitch_c, yH0, hi] using (congrFun heq i).symm
              simp [hne]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · simp only [hyF, ite_false, mul_eq_zero, PMF.map_apply, tsum_fintype]
            right
            exact Finset.sum_eq_zero fun yH _ => by
              have hne : y ≠ stitch_c yF yH := by
                intro heq; apply hyF; funext ⟨i, hi⟩
                have := (Finset.mem_sdiff.mp hi).2
                simpa [stitch_c, this] using (congrFun heq i).symm
              simp [hne]
        simp_rw [hterm]
        rw [Finset.sum_eq_single (fun i : fixSet => y i.1)]
        · simp only [ite_true]
          rw [hprod_split, mul_comm]
          congr 1
          have huni : ∏ i : H, conditionalSnd (J i.1) (c i.1) (y i.1) =
              ((2 ^ H_fin.card : ℕ) : ENNReal)⁻¹ := by
            have hterm' (i : H) : conditionalSnd (J i.1) (c i.1) (y i.1) = (2 : ENNReal)⁻¹ := by
              rw [hnone_unif i, PMF.uniformOfFintype_apply]; simp
            have hcardH : (Finset.univ : Finset H).card = H_fin.card := by
              rw [Finset.card_univ, Fintype.card_coe, hH_card, hH_fin_card]
            rw [Finset.prod_congr rfl fun i _ => hterm' i, Finset.prod_const, hcardH]
            induction H_fin.card with
            | zero => simp
            | succ k ih =>
              rw [pow_succ, pow_succ, ih, Nat.cast_mul, ENNReal.mul_inv (by norm_num) (by simp)]
              simp
          rw [huni]
        · intro yF _ hyF; simp [hyF]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      dsimp only [kernel]
      rw [hpi_c, PMF.map_bind]
      refine ⟨fixSet → Bool, inferInstance, PMF.pi y_fixed,
        fun yF => (PMF.uniformOfFintype (H_fin → Bool)).map (fun yH => g (stitch_c yF yH)),
        ?_, ?_⟩
      · intro yF _
        change IsLocalNOBFSource d k'' _
        rw [isLocalNOBFSource_iff_uniform]
        refine ⟨H_fin, fun yH => g (stitch_c yF yH), hH_fin_card, ?_, ?_, rfl⟩
        · intro yH ⟨j, hj⟩
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          change g (stitch_c yF yH) i.1 = yH ⟨i.1, hj⟩
          rw [hgood _ i]
          simp [stitch_c, hi]
        · intro j hj
          by_cases hjS : j ∈ S
          · have hjH : (⟨j, hjS⟩ : S) ∉ H := fun h => hj (Finset.mem_image_of_mem Subtype.val h)
            refine ⟨∅, by simp, fun y₁ y₂ _ => ?_⟩
            change g (stitch_c yF y₁) (⟨j, hjS⟩ : S).1 = g (stitch_c yF y₂) (⟨j, hjS⟩ : S).1
            rw [hgood _ ⟨j, hjS⟩, hgood _ ⟨j, hjS⟩]
            simp [stitch_c, hjH]
          · obtain ⟨T, hTd, hdepT⟩ := hbad j hjS
            let T' : Finset H_fin := Finset.univ.filter fun u : H_fin => ∃ s ∈ T, s.1 = u.1
            have hT'_sub : T'.image Subtype.val ⊆ T.image Subtype.val := by
              rintro x hx
              obtain ⟨⟨x, _⟩, hx', rfl⟩ := Finset.mem_image.mp hx
              obtain ⟨s, hs, hsx⟩ := (Finset.mem_filter.mp hx').2
              exact hsx ▸ Finset.mem_image_of_mem _ hs
            have hT'_le : #T' ≤ d := by
              have h1 : #T' = #(T'.image Subtype.val) :=
                (Finset.card_image_of_injective _ Subtype.val_injective).symm
              exact (h1.trans_le
                ((Finset.card_le_card hT'_sub).trans Finset.card_image_le)).trans hTd
            refine ⟨T', hT'_le, fun y₁ y₂ hy => ?_⟩
            refine hdepT _ _ fun s hs => ?_
            by_cases hHs : s ∈ H
            · have hsH : s.1 ∈ H_fin := Finset.mem_image_of_mem Subtype.val hHs
              have hsT' : (⟨s.1, hsH⟩ : H_fin) ∈ T' :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, rfl⟩
              simp only [stitch_c, hHs, dite_true]
              exact hy ⟨s.1, hsH⟩ hsT'
            · simp [stitch_c, hHs]
      · congr 1
        funext yF
        exact PMF.map_comp _ _ _
    · simp only [hkc, ite_false]
      exact mem_inConvexHull hnobf₀

/-! ### Theorem 4.1 / Theorem 2 (Full Local -> Local NOBF Reduction) -/

/-- **Theorem 4.1 / Theorem 2**: There is a universal constant `c > 0` (`c = 1/32`) such that for
all `n, d : ℕ` (`d ≥ 1`) and any `d`-local source `X` with `minEntropy X ≥ k`, `X` is `ε`-close to
a convex combination of `d`-local NOBF sources with `k' = ⌊c * k / (2^d * d^2)⌋` good bits and
`ε = 2 ^ (-c * k')`. -/
theorem theorem_4_1 : ∃ c : ℝ, 0 < c ∧ ∀ (n d : ℕ), 1 ≤ d → ∀ (X : PMF (BitString n)) (k : ℝ),
    IsLocalSource d X → k ≤ minEntropy X →
    let k' := Nat.floor (c * k / ((2 : ℝ) ^ d * (d : ℝ) ^ 2))
    ∃ Y : PMF (BitString n),
      dist X Y ≤ (2 : ℝ) ^ (-c * (k' : ℝ)) ∧
      InConvexHull Y {Z : PMF (BitString n) | IsLocalNOBFSource d k' Z} := by
  refine ⟨(1 : ℝ) / 32, by norm_num, fun n d hd X k hX hk => ?_⟩
  let k' := Nat.floor ((1 / 32 : ℝ) * k / ((2 : ℝ) ^ d * (d : ℝ) ^ 2))
  by_cases hk0 : k ≤ 0
  · have hk'0 : k' = 0 := Nat.floor_eq_zero.mpr (by
      have hdiv : (1 / 32 : ℝ) * k / ((2 : ℝ) ^ d * (d : ℝ) ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hk0)
          (by positivity)
      exact hdiv.trans_lt (by norm_num))
    change ∃ Y : PMF (BitString n),
      dist X Y ≤ (2 : ℝ) ^ (-(1 / 32 : ℝ) * (k' : ℝ)) ∧
      InConvexHull Y {Z : PMF (BitString n) | IsLocalNOBFSource d k' Z}
    refine ⟨X, by simp [hk'0], ?_⟩
    refine ⟨BitString n, inferInstance, X, fun x => PMF.pure x, ?_, (PMF.bind_pure X).symm⟩
    intro x _
    rw [hk'0]
    change IsLocalNOBFSource d 0 _
    rw [isLocalNOBFSource_iff_uniform]
    exact ⟨∅, fun _ => x, by simp, fun _ i => False.elim (Finset.notMem_empty _ i.2),
      fun j _ => ⟨∅, by simp, fun _ _ _ => rfl⟩, (PMF.map_const _ x).symm⟩
  push Not at hk0
  have hk0' : 0 ≤ k := hk0.le
  have h45 := lemma_4_5 hd hX hk
  rcases h45 with ⟨ι, _, μ, F, hF, rfl⟩
  let t : ℕ := Nat.floor (k / (2 * (d : ℝ) ^ 2))
  let k'' : ℕ := Nat.ceil ((1 - (1 - (2 : ℝ)⁻¹ ^ d)) * (t : ℝ) / 4)
  have h46 : ∀ i ∈ μ.support, ∃ Yi : PMF (BitString n),
      dist (F i) Yi ≤ (2 : ℝ) ^ (-(k'' : ℝ) / 4) ∧
      InConvexHull Yi {Z : PMF (BitString n) | IsBiasedLocalNOBFSource 0 d k'' Z} := by
    intro i hi
    have hδ0 : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ d := by
      have : (2 : ℝ)⁻¹ ^ d ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith
    exact lemma_4_6 hδ0 (hF i hi)
  have h46' : ∀ i : ι, ∃ Yi : PMF (BitString n),
      i ∈ μ.support → dist (F i) Yi ≤ (2 : ℝ) ^ (-(k'' : ℝ) / 4) ∧
        InConvexHull Yi {Z : PMF (BitString n) | IsBiasedLocalNOBFSource 0 d k'' Z} := by
    intro i
    by_cases hi : i ∈ μ.support
    · obtain ⟨Yi, h1, h2⟩ := h46 i hi; exact ⟨Yi, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨F i, fun h => False.elim (hi h)⟩
  choose G hG using h46'
  have hk'_le_k'' : k' ≤ k'' := by
    by_cases hksmall : k < 2 * (d : ℝ) ^ 2
    · have hk'0 : k' = 0 := by
        apply Nat.floor_eq_zero.mpr
        rw [div_lt_one (by positivity)]
        have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.le_self_pow (by omega : d ≠ 0) 2
        nlinarith [show (0 : ℝ) ≤ (d : ℝ) ^ 2 by positivity]
      simp [hk'0]
    · push Not at hksmall
      have ht_ge : k / (4 * (d : ℝ) ^ 2) ≤ (t : ℝ) := by
        have h1le : 1 ≤ k / (2 * (d : ℝ) ^ 2) := (one_le_div (by positivity)).mpr hksmall
        by_cases h2lt : k / (2 * (d : ℝ) ^ 2) < 2
        · have ht1 : 1 ≤ t := Nat.floor_pos.mpr h1le
          have ht1r : (1 : ℝ) ≤ t := by exact_mod_cast ht1
          linarith [show k / (4 * (d : ℝ) ^ 2) = k / (2 * (d : ℝ) ^ 2) / 2 by ring]
        · push Not at h2lt
          have hlt : k / (2 * (d : ℝ) ^ 2) - 1 < t := Nat.sub_one_lt_floor _
          linarith [show k / (4 * (d : ℝ) ^ 2) = k / (2 * (d : ℝ) ^ 2) / 2 by ring]
      have hk''_ge : k / (16 * (2 : ℝ) ^ d * (d : ℝ) ^ 2) ≤ k'' := by
        have hpow : 1 - (1 - (2 : ℝ)⁻¹ ^ d) = ((2 : ℝ) ^ d)⁻¹ := by rw [sub_sub_cancel, inv_pow]
        have hle_ceil : ((1 - (1 - (2 : ℝ)⁻¹ ^ d)) * (t : ℝ) / 4) ≤ (k'' : ℝ) := Nat.le_ceil _
        rw [hpow] at hle_ceil
        have hpos2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
        calc
          k / (16 * (2 : ℝ) ^ d * (d : ℝ) ^ 2)
            = ((2 : ℝ) ^ d)⁻¹ * (k / (4 * (d : ℝ) ^ 2)) / 4 := by field_simp; ring
          _ ≤ ((2 : ℝ) ^ d)⁻¹ * (t : ℝ) / 4 := by gcongr
          _ ≤ (k'' : ℝ) := hle_ceil
      have hk'_le_r : (k' : ℝ) ≤ k / (32 * (2 : ℝ) ^ d * (d : ℝ) ^ 2) := by
        have hfl : (k' : ℝ) ≤ (1 / 32 : ℝ) * k / ((2 : ℝ) ^ d * (d : ℝ) ^ 2) :=
          Nat.floor_le (by positivity)
        linarith [show (1 / 32 : ℝ) * k / ((2 : ℝ) ^ d * (d : ℝ) ^ 2) =
          k / (32 * (2 : ℝ) ^ d * (d : ℝ) ^ 2) by ring]
      have hdiv_le : k / (32 * (2 : ℝ) ^ d * (d : ℝ) ^ 2) ≤
          k / (16 * (2 : ℝ) ^ d * (d : ℝ) ^ 2) := by
        have hpos16 : (0 : ℝ) < 16 * (2 : ℝ) ^ d * (d : ℝ) ^ 2 := by positivity
        have h16_32 : 16 * (2 : ℝ) ^ d * (d : ℝ) ^ 2 ≤ 32 * (2 : ℝ) ^ d * (d : ℝ) ^ 2 := by
          linarith
        gcongr
      exact_mod_cast hk'_le_r.trans (hdiv_le.trans hk''_ge)
  have hmono_k : ∀ Z : PMF (BitString n),
      IsBiasedLocalNOBFSource 0 d k'' Z →
        InConvexHull Z {W : PMF (BitString n) | IsLocalNOBFSource d k' W} := by
    rintro Z hZ
    change IsLocalNOBFSource d k'' Z at hZ
    rw [isLocalNOBFSource_iff_uniform] at hZ
    rcases hZ with ⟨S, g, hSk'', hgood, hbad, rfl⟩
    obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq (hSk''.symm ▸ hk'_le_k'')
    let S_rem := {i : S // i.1 ∉ S'}
    refine ⟨S_rem → Bool, inferInstance, PMF.uniformOfFintype (S_rem → Bool),
      fun yR => (PMF.uniformOfFintype (S' → Bool)).map
        (fun y' => g (fun i => if hi : i.1 ∈ S' then y' ⟨i.1, hi⟩ else yR ⟨i, hi⟩)),
      ?_, ?_⟩
    · intro yR _
      change IsLocalNOBFSource d k' _
      rw [isLocalNOBFSource_iff_uniform]
      refine ⟨S', _, hS'_card, fun y' ⟨i, hi⟩ => by
        have hiS := hS'_sub hi
        rw [hgood _ ⟨i, hiS⟩]
        simp [hi], fun j hj => ?_, rfl⟩
      by_cases hjS : j ∈ S
      · refine ⟨∅, by simp, fun y₁ y₂ _ => ?_⟩
        change g (fun i => if hi : i.1 ∈ S' then y₁ ⟨i.1, hi⟩ else yR ⟨i, hi⟩) (⟨j, hjS⟩ : S).1 =
          g (fun i => if hi : i.1 ∈ S' then y₂ ⟨i.1, hi⟩ else yR ⟨i, hi⟩) (⟨j, hjS⟩ : S).1
        rw [hgood _ ⟨j, hjS⟩, hgood _ ⟨j, hjS⟩]
        simp [hj]
      · obtain ⟨T, hTd, hdepT⟩ := hbad j hjS
        let T' : Finset S' := Finset.univ.filter fun u : S' => ∃ s ∈ T, s.1 = u.1
        have hT'_sub : T'.image Subtype.val ⊆ T.image Subtype.val := by
          rintro x hx
          obtain ⟨⟨x, _⟩, hx', rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨s, hs, hsx⟩ := (Finset.mem_filter.mp hx').2
          exact hsx ▸ Finset.mem_image_of_mem _ hs
        have hT'_le : #T' ≤ d := by
          have h1 : #T' = #(T'.image Subtype.val) :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
          exact (h1.trans_le ((Finset.card_le_card hT'_sub).trans Finset.card_image_le)).trans hTd
        refine ⟨T', hT'_le, fun y₁ y₂ hy => ?_⟩
        refine hdepT _ _ fun s hs => ?_
        by_cases hss : s.1 ∈ S'
        · have hsT' : (⟨s.1, hss⟩ : S') ∈ T' :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, rfl⟩
          simp [hss, hy _ hsT']
        · simp [hss]
    · have hbij : Function.Bijective (fun p : (S_rem → Bool) × (S' → Bool) =>
          (fun i : S => if hi : i.1 ∈ S' then p.2 ⟨i.1, hi⟩ else p.1 ⟨i, hi⟩)) := by
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
        · rintro ⟨w₁, y₁⟩ ⟨w₂, y₂⟩ heq
          have hw : w₁ = w₂ := funext fun ⟨i, hi⟩ => by simpa [hi] using congrFun heq i
          have hy : y₁ = y₂ := funext fun ⟨i, hi⟩ => by
            simpa [hi] using congrFun heq ⟨i, hS'_sub hi⟩
          exact Prod.ext hw hy
        · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
            ← pow_add]
          congr 1
          rw [← Fintype.card_coe (s := S')]
          simpa [S_rem] using (Fintype.card_sum (α := S_rem) (β := S')).symm.trans
            (Fintype.card_congr
              { toFun := Sum.elim Subtype.val (fun i => ⟨i.1, hS'_sub i.2⟩)
                invFun := fun i => if hi : i.1 ∈ S' then Sum.inr ⟨i.1, hi⟩ else Sum.inl ⟨i, hi⟩
                left_inv := fun x => by rcases x with ⟨i, hi⟩ | ⟨i, hi⟩ <;> simp [hi]
                right_inv := fun i => by by_cases hi : i.1 ∈ S' <;> simp [hi] })
      let eqv := Equiv.ofBijective _ hbij
      have hprod : ((PMF.uniformOfFintype (S_rem → Bool)).bind fun yR =>
          (PMF.uniformOfFintype (S' → Bool)).map fun y' i =>
            if hi : i.1 ∈ S' then y' ⟨i.1, hi⟩ else yR ⟨i, hi⟩) =
          PMF.uniformOfFintype (S → Bool) := by
        rw [← PMF.uniformOfFintype_map_equiv eqv]
        ext y
        rw [PMF.bind_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun yR _ => ?_
        rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ => ?_
        simp only [eqv, PMF.uniformOfFintype_apply, Equiv.ofBijective_apply, Fintype.card_prod,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, mul_ite, mul_zero]
        split_ifs
        · have hne0 : ((2 ^ Fintype.card S_rem : ℕ) : ENNReal) ≠ 0 := by positivity
          have htop : ((2 ^ Fintype.card S_rem : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
          rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl hne0) (Or.inl htop)]
        · rfl
      rw [← hprod, PMF.map_bind]
      congr 1; funext yR; rw [PMF.map_comp]; rfl
  refine ⟨μ.bind G, ?_, ?_⟩
  · refine (dist_bind_le_of_compl_le μ F G Set.univ (δ := 0) (ε := (2 : ℝ) ^ (-(k'' : ℝ) / 4))
      (by positivity) (by simp) fun i _ hi => (hG i hi).1).trans ?_
    simp only [zero_add]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hk'k'' : (k' : ℝ) ≤ (k'' : ℝ) := by exact_mod_cast hk'_le_k''
    linarith [show (0 : ℝ) ≤ (k'' : ℝ) by positivity]
  · refine inConvexHull_bind fun i hi => ?_
    rcases (hG i hi).2 with ⟨ι', _, ν, H, hH, hbind⟩
    rw [hbind]
    exact inConvexHull_bind fun j hj => hmono_k (H j) (hH j hj)

/-- **Theorem 2**: Re-export of `theorem_4_1`. -/
theorem theorem_2 : ∃ c : ℝ, 0 < c ∧ ∀ (n d : ℕ), 1 ≤ d → ∀ (X : PMF (BitString n)) (k : ℝ),
    IsLocalSource d X → k ≤ minEntropy X →
    let k' := Nat.floor (c * k / ((2 : ℝ) ^ d * (d : ℝ) ^ 2))
    ∃ Y : PMF (BitString n),
      dist X Y ≤ (2 : ℝ) ^ (-c * (k' : ℝ)) ∧
      InConvexHull Y {Z : PMF (BitString n) | IsLocalNOBFSource d k' Z} :=
  theorem_4_1

end Papers.lipics_icalp_2022_10
