module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Fusy, Gregory Kucherov, "Phase
   transition in count approximation by Count-Min sketch with conservative updates",
   arXiv:2203.15496, https://arxiv.org/abs/2203.15496, DOI:
   https://doi.org/10.1007/978-3-031-30448-4_17. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15496.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration Inequalities and Balanced Model Transfer (`arXiv:2203.15496`)

This module proves the probabilistic concentration and Stirling conditioning lemmas used across
Sections 4 and 5 of `arXiv:2203.15496`, unconditionally under standard Lean axioms:

- **Hoeffding's lemma & Doob maximal inequality** (`bernoulli_mgf_le`,
  `doob_hoeffding_occCount`, `doob_hoeffding_uniformModel`): for an i.i.d. uniform sequence of
  edges in `E` (`|E| = m`), `P(max_{t ≤ Nm} |o_e(t) - t / m| ≥ x √N) ≤ 2 exp(-2 x² / m)`.
- **Exact cardinality & Stirling lower bound for the `N`-balanced event**
  (`card_balancedSeqs_mul_factorial`, `balancedEvent_prob_lower_bound`,
  `tendsto_balanced_of_exp_decay_uniform`): transfers exponential tail bounds from the
  `N`-uniform model to the `N`-balanced model via Stirling's formula.
-/

public section

namespace Papers.arxiv_2203_15496

open Finset Filter Topology

/-! ### Hoeffding's lemma for Bernoulli random variables -/

section Hoeffding

/-- **Hoeffding's lemma for Bernoulli(`p`)**: for all `p ∈ [0, 1]` and `θ ∈ ℝ`,
`(1 - p) * exp (-θ * p) + p * exp (θ * (1 - p)) ≤ exp (θ ^ 2 / 8)`. -/
theorem bernoulli_mgf_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (θ : ℝ) :
    (1 - p) * Real.exp (-θ * p) + p * Real.exp (θ * (1 - p)) ≤ Real.exp (θ ^ 2 / 8) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · simp only [sub_zero, one_mul, mul_zero, Real.exp_zero, zero_mul, add_zero]
    exact Real.one_le_exp (by positivity)
  rcases eq_or_lt_of_le hp1 with rfl | hp1'
  · simp only [sub_self, zero_mul, zero_add, one_mul, mul_zero, Real.exp_zero]
    exact Real.one_le_exp (by positivity)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1'
  let D : ℝ → ℝ := fun t ↦ (1 - p) + p * Real.exp t
  have hDpos : ∀ t, 0 < D t := fun t ↦ by dsimp only [D]; positivity
  let φ : ℝ → ℝ := fun t ↦ -t * p + Real.log (D t)
  let q : ℝ → ℝ := fun t ↦ p * Real.exp t / D t
  let g : ℝ → ℝ := fun t ↦ t ^ 2 / 8 - φ t
  let g' : ℝ → ℝ := fun t ↦ t / 4 - (-p + q t)
  have hDderiv : ∀ t, HasDerivAt D (p * Real.exp t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x ↦ (1 - p) + p * Real.exp x) (0 + p * Real.exp t) t :=
      (hasDerivAt_const t (1 - p)).add ((Real.hasDerivAt_exp t).const_mul p)
    simpa only [zero_add] using h1
  have hφderiv : ∀ t, HasDerivAt φ (-p + q t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x ↦ -x * p) (-p) t := by
      simpa using ((hasDerivAt_id t).neg.mul_const p)
    have h2 : HasDerivAt (fun x ↦ Real.log (D x)) (p * Real.exp t / D t) t :=
      (hDderiv t).log (hDpos t).ne'
    exact h1.add h2
  have hgderiv : ∀ t, HasDerivAt g (g' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x ↦ x ^ 2 / 8) (t / 4) t := by
      have hsq := (hasDerivAt_pow 2 t).div_const (8 : ℝ)
      convert hsq using 1
      ring
    exact h1.sub (hφderiv t)
  have hqderiv : ∀ t, HasDerivAt q (q t * (1 - q t)) t := fun t ↦ by
    have hnum : HasDerivAt (fun x ↦ p * Real.exp x) (p * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul p
    have hdiv := hnum.div (hDderiv t) (hDpos t).ne'
    convert hdiv using 1
    have hDne : D t ≠ 0 := (hDpos t).ne'
    dsimp only [q, D] at hDne ⊢
    field_simp [hDne]
  have hg'deriv : ∀ t, HasDerivAt g' (1 / 4 - q t * (1 - q t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x ↦ x / 4) (1 / 4) t := by
      simpa using (hasDerivAt_id t).div_const (4 : ℝ)
    have h2 : HasDerivAt (fun x ↦ -p + q x) (0 + q t * (1 - q t)) t :=
      (hasDerivAt_const t (-p)).add (hqderiv t)
    exact h1.sub (by simpa only [zero_add] using h2)
  have hg'mono : Monotone g' := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hg'deriv t).differentiableAt) fun t ↦ ?_
    rw [(hg'deriv t).deriv]
    nlinarith [sq_nonneg (q t - 1 / 2)]
  have hg'0 : g' 0 = 0 := by
    dsimp only [g', q, D]
    simp
  have hg0 : g 0 = 0 := by
    dsimp only [g, φ, D]
    simp
  have hg_nonneg : 0 ≤ g θ := by
    rcases le_total 0 θ with hθ | hθ
    · have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ ↦ (hgderiv t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hgderiv t).differentiableAt.differentiableWithinAt)
          fun t ht ↦ by
            rw [(hgderiv t).deriv]
            rw [interior_Ici] at ht
            rw [← hg'0]
            exact hg'mono ht.le
      rw [← hg0]
      exact hmono (Set.mem_Ici.mpr le_rfl) hθ hθ
    · have hanti : AntitoneOn g (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun t _ ↦ (hgderiv t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hgderiv t).differentiableAt.differentiableWithinAt)
          fun t ht ↦ by
            rw [(hgderiv t).deriv]
            rw [interior_Iic] at ht
            rw [← hg'0]
            exact hg'mono ht.le
      rw [← hg0]
      exact hanti hθ (Set.mem_Iic.mpr le_rfl) hθ
  have hφ_le : φ θ ≤ θ ^ 2 / 8 := sub_nonneg.mp hg_nonneg
  have hexp_eq : Real.exp (φ θ) = (1 - p) * Real.exp (-θ * p) + p * Real.exp (θ * (1 - p)) := by
    dsimp only [φ]
    rw [Real.exp_add, Real.exp_log (hDpos θ)]
    dsimp only [D]
    rw [mul_add, mul_comm (Real.exp (-θ * p)) (1 - p)]
    congr 1
    rw [← mul_assoc, mul_comm (Real.exp (-θ * p)) p, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [← hexp_eq]
  exact Real.exp_le_exp.mpr hφ_le

/-- Elementary Jensen lower bound for Bernoulli(`p`) MGF. -/
private lemma one_le_bernoulli_mgf {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : ℝ) :
    1 ≤ (1 - p) * Real.exp (-a * p) + p * Real.exp (a * (1 - p)) := by
  have h1 : -a * p + 1 ≤ Real.exp (-a * p) := Real.add_one_le_exp (-a * p)
  have h2 : a * (1 - p) + 1 ≤ Real.exp (a * (1 - p)) := Real.add_one_le_exp (a * (1 - p))
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  nlinarith

end Hoeffding

/-! ### Finite-sum Doob maximal inequality + Hoeffding bound -/

section DoobHoeffding

variable {V E : Type*}

/-- Coordinate splitting bijection `(Fin T → α) ≃ (Fin t → α) × (Fin (T - t) → α)` for `t ≤ T`. -/
def splitFinFun {α : Type*} {T t : ℕ} (ht : t ≤ T) :
    (Fin T → α) ≃ (Fin t → α) × (Fin (T - t) → α) where
  toFun s := (fun i ↦ s ⟨i.1, lt_of_lt_of_le i.2 ht⟩, fun j ↦ s ⟨t + j.1, by omega⟩)
  invFun p i :=
    if h : i.1 < t then p.1 ⟨i.1, h⟩
    else p.2 ⟨i.1 - t, by omega⟩
  left_inv s := by
    ext i
    dsimp only
    split_ifs with h
    · rfl
    · congr 1
      ext
      dsimp only
      omega
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · dsimp only
      simp only [i.2, ↓reduceDIte]
    · dsimp only
      have hnot : ¬ t + j.1 < t := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1
      exact Fin.ext (by simp)

/-- `seqToList` of `(splitFinFun ht).symm (p₁, p₂)` equals `seqToList p₁ ++ seqToList p₂`. -/
theorem seqToList_splitFinFun_symm {E : Type*} {E_set : Finset E} {T t : ℕ} (ht : t ≤ T)
    (p₁ : Fin t → E_set) (p₂ : Fin (T - t) → E_set) :
    seqToList ((splitFinFun ht).symm (p₁, p₂)) = seqToList p₁ ++ seqToList p₂ := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [length_seqToList] at h1
    rw [seqToList_getElem]
    by_cases hi : i < t
    · rw [List.getElem_append_left (by simp [hi]), seqToList_getElem]
      simp [splitFinFun, hi]
    · rw [List.getElem_append_right (by simp; omega), seqToList_getElem]
      simp [splitFinFun, hi]

/-- Helper congruence lemma for `Finset.orderIsoOfFin` values when two finsets are equal. -/
theorem orderIsoOfFin_val_congr {n m : ℕ} {I₁ I₂ : Finset (Fin n)} (h : I₁ = I₂)
    (h₁ : I₁.card = m) (h₂ : I₂.card = m) (j : Fin m) :
    (I₁.orderIsoOfFin h₁ j).1 = (I₂.orderIsoOfFin h₂ j).1 := by
  subst h
  rfl

/-- One-step exponential sum over `E_set` for indicator `1_{x = e} - 1 / m`. -/
private lemma sum_exp_step_eq [DecidableEq E] {E_set : Finset E} (hm : 0 < E_set.card)
    (e : E_set) (a : ℝ) :
    (∑ x : E_set, Real.exp (a * ((if x = e then (1 : ℝ) else 0) - 1 / (E_set.card : ℝ)))) =
      (E_set.card : ℝ) *
        ((1 - 1 / (E_set.card : ℝ)) * Real.exp (-a * (1 / (E_set.card : ℝ))) +
          (1 / (E_set.card : ℝ)) * Real.exp (a * (1 - 1 / (E_set.card : ℝ)))) := by
  have hmpos : (0 : ℝ) < E_set.card := by exact_mod_cast hm
  have hsum : ∑ x : E_set,
      Real.exp (a * ((if x = e then (1 : ℝ) else 0) - 1 / (E_set.card : ℝ))) =
      Real.exp (a * (1 - 1 / (E_set.card : ℝ))) +
        ((E_set.card - 1 : ℕ) : ℝ) * Real.exp (-a * (1 / (E_set.card : ℝ))) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e)]
    simp only [↓reduceIte]
    congr 1
    have hconst : ∀ x ∈ Finset.univ.erase e,
        Real.exp (a * ((if x = e then (1 : ℝ) else 0) - 1 / (E_set.card : ℝ))) =
          Real.exp (-a * (1 / (E_set.card : ℝ))) := fun x hx ↦ by
      have hne : x ≠ e := (Finset.mem_erase.mp hx).1
      simp only [hne, ↓reduceIte, zero_sub]
      congr 1
      ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem
      (Finset.mem_univ e), Finset.card_univ, Fintype.card_coe]
  rw [hsum, Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_one]
  field_simp [hmpos.ne']
  ring

/-- Product-of-sums exponential identity over `Fin L → E_set`. -/
private lemma sum_exp_count_eq_pow [DecidableEq E] {E_set : Finset E} (L : ℕ) (e : E_set) (a : ℝ) :
    (∑ s : Fin L → E_set,
      Real.exp (a * (((Finset.univ.filter fun i : Fin L ↦ s i = e).card : ℝ) -
        (L : ℝ) / (E_set.card : ℝ)))) =
      (∑ x : E_set,
        Real.exp (a * ((if x = e then (1 : ℝ) else 0) - 1 / (E_set.card : ℝ)))) ^ L := by
  have hterm : ∀ s : Fin L → E_set,
      Real.exp (a * (((Finset.univ.filter fun i : Fin L ↦ s i = e).card : ℝ) -
        (L : ℝ) / (E_set.card : ℝ))) =
      ∏ i : Fin L, Real.exp (a * ((if s i = e then (1 : ℝ) else 0) - 1 / (E_set.card : ℝ))) := by
    intro s
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin L) (x : E_set) ↦
    Real.exp (a * ((if x = e then (1 : ℝ) else 0) - 1 / (E_set.card : ℝ)))),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- One-sided Doob + Hoeffding maximal inequality for i.i.d. uniform sequences `Fin T → E_set`. -/
private lemma doob_hoeffding_one_sided {E_set : Finset E} (hm : 0 < E_set.card)
    {T : ℕ} (hT : 0 < T) (e : E_set) (sign : ℝ) (hsign : sign ^ 2 = 1) {M : ℝ} (hM : 0 < M) :
    finsetProb (Finset.univ : Finset (Fin T → E_set))
      (fun s ↦ ∃ t ≤ T, M ≤ sign * ((occCount (seqToList s) t e.1 : ℝ) -
        (t : ℝ) / (E_set.card : ℝ))) ≤
      Real.exp (-(2 * M ^ 2 / (T : ℝ))) := by
  classical
  set m := E_set.card
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hp0 : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  have hp1 : (1 : ℝ) / (m : ℝ) ≤ 1 := by
    rw [div_le_one hmpos]
    exact_mod_cast Nat.succ_le_of_lt hm
  let Z : (Fin T → E_set) → ℕ → ℝ := fun s t ↦
    sign * ((occCount (seqToList s) t e.1 : ℝ) - (t : ℝ) / (m : ℝ))
  let θ : ℝ := 4 * M / (T : ℝ)
  have hθpos : 0 < θ := div_pos (by linarith) hTpos
  let A : Finset (Fin T → E_set) := Finset.univ.filter fun s ↦ ∃ t ≤ T, M ≤ Z s t
  let At : ℕ → Finset (Fin T → E_set) := fun t ↦
    Finset.univ.filter fun s ↦ M ≤ Z s t ∧ ∀ r < t, Z s r < M
  have hdisj : Set.PairwiseDisjoint (Finset.range (T + 1) : Set ℕ) At := by
    intro t₁ _ t₂ _ hne
    change Disjoint (At t₁) (At t₂)
    rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [At, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_le_of_gt (h2.2 t₁ hlt) h1.1
    · exact not_le_of_gt (h1.2 t₂ hgt) h2.1
  have hbiUnion : (Finset.range (T + 1)).biUnion At = A := by
    ext s
    simp only [Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff, At, A,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ht, hM_t, _⟩
      exact ⟨t, ht, hM_t⟩
    · intro hex
      let t₀ := Nat.find hex
      have ht₀ : t₀ ≤ T ∧ M ≤ Z s t₀ := Nat.find_spec hex
      refine ⟨t₀, ht₀.1, ht₀.2, fun r hr ↦ ?_⟩
      by_contra hnot
      push Not at hnot
      exact Nat.find_min hex hr ⟨hr.le.trans ht₀.1, hnot⟩
  have hAt_bound : ∀ t ∈ Finset.range (T + 1),
      Real.exp (θ * M) * ((At t).card : ℝ) ≤ ∑ s ∈ At t, Real.exp (θ * Z s T) := by
    intro t ht_mem
    have ht : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_mem)
    let eqv := splitFinFun (α := E_set) ht
    let Z₁ : (Fin t → E_set) → ℕ → ℝ := fun s₁ r ↦
      sign * ((occCount (seqToList s₁) r e.1 : ℝ) - (r : ℝ) / (m : ℝ))
    let B₁ : Finset (Fin t → E_set) :=
      Finset.univ.filter fun s₁ ↦ M ≤ Z₁ s₁ t ∧ ∀ r < t, Z₁ s₁ r < M
    have hZ_prefix : ∀ (s : Fin T → E_set) (r : ℕ), r ≤ t → Z s r = Z₁ (eqv s).1 r := by
      intro s r hr
      dsimp only [Z, Z₁]
      congr 2
      congr 1
      rw [occCount_seqToList_eq_card_filter s (hr.trans ht) e.2,
        occCount_seqToList_eq_card_filter (eqv s).1 hr e.2]
      refine Finset.card_bij
        (fun i hi ↦ ⟨i.1, lt_of_lt_of_le (Finset.mem_filter.mp hi).2.1 hr⟩)
        (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨hi.1, hi.2⟩)
        (fun i₁ h1 i₂ h2 h ↦ Fin.ext (by simpa using congrArg (Fin.val : Fin t → ℕ) h))
        (fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨j.1, lt_of_lt_of_le j.2 ht⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hj.1, hj.2⟩)
    have hZ_split : ∀ s : Fin T → E_set,
        Z s T = Z₁ (eqv s).1 t +
          sign * ((((Finset.univ.filter fun j : Fin (T - t) ↦ (eqv s).2 j = e).card : ℝ) -
            ((T - t : ℕ) : ℝ) / (m : ℝ))) := by
      intro s
      have hcnt : occCount (seqToList s) T e.1 =
          occCount (seqToList (eqv s).1) t e.1 +
            (Finset.univ.filter fun j : Fin (T - t) ↦ (eqv s).2 j = e).card := by
        rw [occCount_seqToList_eq_card_filter s le_rfl e.2,
          occCount_seqToList_eq_card_filter (eqv s).1 le_rfl e.2]
        have hpart :
            (Finset.univ.filter fun i : Fin T ↦ i.1 < T ∧ s i = e) =
            (Finset.univ.filter fun i : Fin T ↦ i.1 < t ∧ s i = e) ∪
              (Finset.univ.filter fun i : Fin T ↦ t ≤ i.1 ∧ s i = e) := by
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, i.2]
          constructor
          · intro h; rcases lt_or_ge i.1 t with hlt | hge
            · exact Or.inl ⟨hlt, h⟩
            · exact Or.inr ⟨hge, h⟩
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        have hdisj_i : Disjoint
            (Finset.univ.filter fun i : Fin T ↦ i.1 < t ∧ s i = e)
            (Finset.univ.filter fun i : Fin T ↦ t ≤ i.1 ∧ s i = e) := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          simp only [Finset.mem_filter] at h1 h2
          omega
        rw [hpart, Finset.card_union_of_disjoint hdisj_i]
        congr 1
        · refine Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2.1⟩)
            (fun i hi ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact ⟨hi.1, hi.2⟩)
            (fun i₁ h1 i₂ h2 h ↦ Fin.ext (by simpa using congrArg (Fin.val : Fin t → ℕ) h))
            (fun j hj ↦ ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨j.1, lt_of_lt_of_le j.2 ht⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨j.2, hj.2⟩
        · refine Finset.card_bij
            (fun i hi ↦ ⟨i.1 - t, by have := (Finset.mem_filter.mp hi).2.1; omega⟩)
            (fun i hi ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              have hval : (⟨t + (i.1 - t), by omega⟩ : Fin T) = i := Fin.ext (by dsimp; omega)
              simpa [eqv, splitFinFun, hval] using hi.2)
            (fun i₁ h1 i₂ h2 h ↦ by
              simp only [Finset.mem_filter] at h1 h2
              have hv : i₁.1 - t = i₂.1 - t := congrArg Fin.val h
              exact Fin.ext (by omega))
            (fun j hj ↦ ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨t + j.1, by omega⟩, ?_, Fin.ext (by simp)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨Nat.le_add_right t j.1, hj⟩
      dsimp only [Z, Z₁]
      rw [hcnt, Nat.cast_add, Nat.cast_sub ht]
      ring
    have hmem_iff : ∀ s : Fin T → E_set, s ∈ At t ↔ (eqv s).1 ∈ B₁ := fun s ↦ by
      simp only [At, B₁, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hZ_prefix s t le_rfl]
      exact and_congr_right fun _ ↦ forall_congr' fun r ↦ imp_congr_right fun hr ↦ by
        rw [hZ_prefix s r hr.le]
    have hcard_At : (At t).card = B₁.card * m ^ (T - t) := by
      have hbij : (At t).card = (B₁ ×ˢ (Finset.univ : Finset (Fin (T - t) → E_set))).card := by
        refine Finset.card_bij (fun s _ ↦ eqv s) (fun s hs ↦ ?_)
          (fun s₁ _ s₂ _ h ↦ eqv.injective h) (fun p hp ↦ ?_)
        · rw [Finset.mem_product]
          exact ⟨(hmem_iff s).mp hs, Finset.mem_univ _⟩
        · rw [Finset.mem_product] at hp
          refine ⟨eqv.symm p, ?_, eqv.apply_symm_apply p⟩
          rw [hmem_iff, eqv.apply_symm_apply]
          exact hp.1
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
        Fintype.card_fin]
    have hsum_eq :
        ∑ s ∈ At t, Real.exp (θ * Z s T) =
          (∑ s₁ ∈ B₁, Real.exp (θ * Z₁ s₁ t)) *
            (∑ s₂ : Fin (T - t) → E_set,
              Real.exp ((θ * sign) *
                (((Finset.univ.filter fun j : Fin (T - t) ↦ s₂ j = e).card : ℝ) -
                  ((T - t : ℕ) : ℝ) / (m : ℝ)))) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_bij (fun s _ ↦ eqv s) (fun s hs ↦ ?_)
        (fun s₁ _ s₂ _ h ↦ eqv.injective h) (fun p hp ↦ ?_) (fun s _ ↦ ?_)
      · rw [Finset.mem_product]
        exact ⟨(hmem_iff s).mp hs, Finset.mem_univ _⟩
      · rw [Finset.mem_product] at hp
        refine ⟨eqv.symm p, ?_, eqv.apply_symm_apply p⟩
        rw [hmem_iff, eqv.apply_symm_apply]
        exact hp.1
      · rw [hZ_split s, mul_add, Real.exp_add]
        congr 2
        ring
    have htail_ge : (m : ℝ) ^ (T - t) ≤
        ∑ s₂ : Fin (T - t) → E_set,
          Real.exp ((θ * sign) *
            (((Finset.univ.filter fun j : Fin (T - t) ↦ s₂ j = e).card : ℝ) -
              ((T - t : ℕ) : ℝ) / (m : ℝ))) := by
      rw [sum_exp_count_eq_pow, sum_exp_step_eq hm e (θ * sign)]
      have h1 : (m : ℝ) ≤ (m : ℝ) *
          ((1 - 1 / (m : ℝ)) * Real.exp (-(θ * sign) * (1 / (m : ℝ))) +
            (1 / (m : ℝ)) * Real.exp ((θ * sign) * (1 - 1 / (m : ℝ)))) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (one_le_bernoulli_mgf hp0 hp1 (θ * sign)) hmpos.le
      exact pow_le_pow_left₀ hmpos.le h1 (T - t)
    have hpref_ge : (B₁.card : ℝ) * Real.exp (θ * M) ≤ ∑ s₁ ∈ B₁, Real.exp (θ * Z₁ s₁ t) := by
      calc (B₁.card : ℝ) * Real.exp (θ * M)
          = ∑ _s₁ ∈ B₁, Real.exp (θ * M) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ s₁ ∈ B₁, Real.exp (θ * Z₁ s₁ t) :=
            Finset.sum_le_sum fun s₁ hs₁ ↦
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                (Finset.mem_filter.mp hs₁).2.1 hθpos.le)
    rw [hsum_eq, hcard_At, Nat.cast_mul, Nat.cast_pow]
    calc Real.exp (θ * M) * ((B₁.card : ℝ) * (m : ℝ) ^ (T - t))
        = ((B₁.card : ℝ) * Real.exp (θ * M)) * (m : ℝ) ^ (T - t) := by ring
      _ ≤ (∑ s₁ ∈ B₁, Real.exp (θ * Z₁ s₁ t)) * _ :=
          mul_le_mul hpref_ge htail_ge (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hA_le_total : Real.exp (θ * M) * (A.card : ℝ) ≤
      ∑ s : Fin T → E_set, Real.exp (θ * Z s T) := by
    have h1 : Real.exp (θ * M) * (A.card : ℝ) ≤ ∑ s ∈ A, Real.exp (θ * Z s T) := by
      rw [← hbiUnion, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.mul_sum,
        Finset.sum_biUnion hdisj]
      exact Finset.sum_le_sum hAt_bound
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      fun _ _ _ ↦ (Real.exp_pos _).le)
  have htotal_le : ∑ s : Fin T → E_set, Real.exp (θ * Z s T) ≤
      (m : ℝ) ^ T * Real.exp ((T : ℝ) * θ ^ 2 / 8) := by
    have hZ_eq : ∀ s : Fin T → E_set,
        θ * Z s T = (θ * sign) *
          (((Finset.univ.filter fun i : Fin T ↦ s i = e).card : ℝ) - (T : ℝ) / (m : ℝ)) := by
      intro s
      dsimp only [Z]
      rw [occCount_seqToList_eq_card_filter s le_rfl e.2]
      have hfilt : (Finset.univ.filter fun i : Fin T ↦ i.1 < T ∧ s i = e) =
          Finset.univ.filter fun i : Fin T ↦ s i = e := by
        ext i; simp
      rw [hfilt]
      ring
    simp_rw [hZ_eq]
    rw [sum_exp_count_eq_pow, sum_exp_step_eq hm e (θ * sign)]
    have hstep : (m : ℝ) *
        ((1 - 1 / (m : ℝ)) * Real.exp (-(θ * sign) * (1 / (m : ℝ))) +
          (1 / (m : ℝ)) * Real.exp ((θ * sign) * (1 - 1 / (m : ℝ)))) ≤
        (m : ℝ) * Real.exp (θ ^ 2 / 8) := by
      refine mul_le_mul_of_nonneg_left ?_ hmpos.le
      have hhoef := bernoulli_mgf_le hp0 hp1 (θ * sign)
      have hsq : (θ * sign) ^ 2 / 8 = θ ^ 2 / 8 := by rw [mul_pow, hsign, mul_one]
      rwa [hsq] at hhoef
    calc ((m : ℝ) * _) ^ T
        ≤ ((m : ℝ) * Real.exp (θ ^ 2 / 8)) ^ T :=
          pow_le_pow_left₀ (by positivity) hstep T
      _ = (m : ℝ) ^ T * (Real.exp (θ ^ 2 / 8)) ^ T := mul_pow _ _ _
      _ = (m : ℝ) ^ T * Real.exp ((T : ℝ) * θ ^ 2 / 8) := by
          rw [← Real.exp_nat_mul]
          congr 2
          ring
  have hcard_univ : ((Finset.univ : Finset (Fin T → E_set)).card : ℝ) = (m : ℝ) ^ T := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
  rw [finsetProb_eq_div, hcard_univ]
  have hcomb : Real.exp (θ * M) * (A.card : ℝ) ≤ (m : ℝ) ^ T * Real.exp ((T : ℝ) * θ ^ 2 / 8) :=
    hA_le_total.trans htotal_le
  have hexp_opt : (T : ℝ) * θ ^ 2 / 8 - θ * M = -(2 * M ^ 2 / (T : ℝ)) := by
    dsimp only [θ]
    field_simp [hTpos.ne']
    ring
  rw [div_le_iff₀ (pow_pos hmpos T), ← hexp_opt, Real.exp_sub, div_mul_eq_mul_div,
    le_div_iff₀ (Real.exp_pos _)]
  have hA_eq :
      (Finset.univ.filter fun s : Fin T → E_set ↦
        ∃ t ≤ T, M ≤ sign * ((occCount (seqToList s) t e.1 : ℝ) - (t : ℝ) / (m : ℝ))) = A := rfl
  rw [hA_eq]
  linarith

/-- **Two-sided Doob + Hoeffding maximal inequality** (`main.tex:549–553`):
for any finite nonempty edge set `E_set` (`m = |E_set| ≥ 1`), length `T ≥ 1`, `e ∈ E_set`,
and `M > 0`,
`P(max_{t ≤ T} |o_e(t) - t / m| ≥ M) ≤ 2 exp(-2 M² / T)`. -/
theorem doob_hoeffding_occCount {E_set : Finset E} (hm : 0 < E_set.card) {T : ℕ} (hT : 0 < T)
    {e : E} (he : e ∈ E_set) {M : ℝ} (hM : 0 < M) :
    finsetProb (Finset.univ : Finset (Fin T → E_set))
      (fun s ↦ ∃ t ≤ T, M ≤ |(occCount (seqToList s) t e : ℝ) -
        (t : ℝ) / (E_set.card : ℝ)|) ≤
      2 * Real.exp (-(2 * M ^ 2 / (T : ℝ))) := by
  have hpos := doob_hoeffding_one_sided hm hT ⟨e, he⟩ 1 (by norm_num) hM
  have hneg := doob_hoeffding_one_sided hm hT ⟨e, he⟩ (-1) (by norm_num) hM
  have hmono :
      finsetProb (Finset.univ : Finset (Fin T → E_set))
        (fun s ↦ ∃ t ≤ T, M ≤ |(occCount (seqToList s) t e : ℝ) -
          (t : ℝ) / (E_set.card : ℝ)|) ≤
      finsetProb (Finset.univ : Finset (Fin T → E_set))
        (fun s ↦ (∃ t ≤ T, M ≤ 1 * ((occCount (seqToList s) t e : ℝ) -
            (t : ℝ) / (E_set.card : ℝ))) ∨
          (∃ t ≤ T, M ≤ (-1) * ((occCount (seqToList s) t e : ℝ) -
            (t : ℝ) / (E_set.card : ℝ)))) := by
    refine finsetProb_mono _ fun s _ ⟨t, ht, habs⟩ ↦ ?_
    rcases le_abs.mp habs with h1 | h2
    · exact Or.inl ⟨t, ht, by linarith⟩
    · exact Or.inr ⟨t, ht, by linarith⟩
  have hunion := finsetProb_or_le (Finset.univ : Finset (Fin T → E_set))
    (fun s ↦ ∃ t ≤ T, M ≤ 1 * ((occCount (seqToList s) t e : ℝ) - (t : ℝ) / (E_set.card : ℝ)))
    (fun s ↦ ∃ t ≤ T, M ≤ (-1) * ((occCount (seqToList s) t e : ℝ) - (t : ℝ) / (E_set.card : ℝ)))
  linarith [hmono.trans hunion]

/-- **Section 4.1.1 specialization (`main.tex:551–553`)**:
in the `N`-uniform model on `H` (`m = |H.edges| ≥ 1`, `N ≥ 1`, `x > 0`),
`P(max_{t ≤ N * m} |o_e(t) - t / m| ≥ x √N) ≤ 2 exp(-2 x² / m)`. -/
theorem doob_hoeffding_uniformModel (H : MultiHypergraph V E) (hm : 0 < H.edges.card)
    {N : ℕ} (hN : 1 ≤ N) {e : E} (he : e ∈ H.edges) {x : ℝ} (hx : 0 < x) :
    uniformModelProb H N
      (fun seq ↦ ∃ t ≤ N * H.edges.card, x * Real.sqrt N ≤
        |(occCount seq t e : ℝ) - (t : ℝ) / (H.edges.card : ℝ)|) ≤
      2 * Real.exp (-(2 * x ^ 2 / (H.edges.card : ℝ))) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hmpos : (0 : ℝ) < H.edges.card := by exact_mod_cast hm
  have hT : 0 < N * H.edges.card := Nat.mul_pos (by omega) hm
  have hM : 0 < x * Real.sqrt N := mul_pos hx (Real.sqrt_pos.mpr hNpos)
  have h := doob_hoeffding_occCount hm hT he hM
  have hexp : 2 * (x * Real.sqrt N) ^ 2 / ((N * H.edges.card : ℕ) : ℝ) =
      2 * x ^ 2 / (H.edges.card : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hNpos.le, Nat.cast_mul]
    field_simp [hNpos.ne', hmpos.ne']
  rw [uniformModelProb_eq_finsetProb]
  simpa only [hexp] using h

end DoobHoeffding

/-! ### Exact cardinality and Stirling lower bound for the `N`-balanced model -/

section BalancedTransfer

variable {V E : Type*}

/-- Core bijection: for any `E' ⊆ E_set`, any `L : ℕ`, and any subset `I ⊆ Fin L` of size `k`,
sequences `s : Fin L → E_set` whose `E'`-positions equal `I` biject with
`(Fin k → E') × (Fin (L - k) → {e // e ∈ E_set \ E'})`. -/
def fiberSplitEquiv [DecidableEq E] {E_set E' : Finset E} (hsub : E' ⊆ E_set)
    {L k : ℕ} (I : Finset (Fin L)) (hI : I.card = k) :
    {s : Fin L → E_set // (Finset.univ.filter fun i ↦ (s i).1 ∈ E') = I} ≃
      (Fin k → E') × (Fin (L - k) → {e : E // e ∈ E_set \ E'}) :=
  let hcompl : Iᶜ.card = L - k := by rw [Finset.card_compl, Fintype.card_fin, hI]
  let emb₁ := I.orderIsoOfFin hI
  let emb₂ := Iᶜ.orderIsoOfFin hcompl
  { toFun := fun ⟨s, hs⟩ ↦
      have hmemI : ∀ i : Fin L, (s i).1 ∈ E' ↔ i ∈ I := fun i ↦ by
        have h := Finset.ext_iff.mp hs i
        simpa [Finset.mem_filter] using h
      (fun j ↦ ⟨(s (emb₁ j).1).1, (hmemI (emb₁ j).1).mpr (emb₁ j).2⟩,
       fun j ↦ ⟨(s (emb₂ j).1).1, Finset.mem_sdiff.mpr ⟨(s (emb₂ j).1).2, fun hmem ↦
          (Finset.mem_compl.mp (emb₂ j).2) ((hmemI (emb₂ j).1).mp hmem)⟩⟩)
    invFun := fun ⟨g₁, g₂⟩ ↦
      ⟨fun i ↦
        if hi : i ∈ I then ⟨(g₁ (emb₁.symm ⟨i, hi⟩)).1, hsub (g₁ _).2⟩
        else ⟨(g₂ (emb₂.symm ⟨i, Finset.mem_compl.mpr hi⟩)).1,
          (Finset.mem_sdiff.mp (g₂ _).2).1⟩, by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hi
        · simp [hi, (g₁ _).2]
        · simp [hi, (Finset.mem_sdiff.mp (g₂ _).2).2]⟩
    left_inv := fun ⟨s, hs⟩ ↦ by
      apply Subtype.ext
      funext i
      dsimp only
      split_ifs with hi
      · apply Subtype.ext
        simp
      · apply Subtype.ext
        simp
    right_inv := fun ⟨g₁, g₂⟩ ↦ by
      refine Prod.ext (funext fun j ↦ Subtype.ext ?_) (funext fun j ↦ Subtype.ext ?_)
      · dsimp only
        simp only [(emb₁ j).2, ↓reduceDIte]
        simp
      · dsimp only
        have hnot : (emb₂ j).1 ∉ I := Finset.mem_compl.mp (emb₂ j).2
        simp only [hnot, ↓reduceDIte]
        simp }

/-- `filterSeq E' (seqToList s)` equals `seqToList` of the first component of `fiberSplitEquiv`. -/
theorem filterSeq_eq_fiberSplit_fst [DecidableEq E] {E_set E' : Finset E} (hsub : E' ⊆ E_set)
    {L k : ℕ} (I : Finset (Fin L)) (hI : I.card = k)
    (s : Fin L → E_set) (hs : (Finset.univ.filter fun i ↦ (s i).1 ∈ E') = I) :
    filterSeq E' (seqToList s) = seqToList (fiberSplitEquiv hsub I hI ⟨s, hs⟩).1 := by
  let emb₁ := I.orderIsoOfFin hI
  rw [seqToList_eq_map_finRange s, seqToList_eq_map_finRange, filterSeq_eq_filter, List.filter_map]
  have hcomp :
      ((fun e ↦ decide (e ∈ E')) ∘ fun i : Fin L ↦ (s i).1) =
      (fun i : Fin L ↦ decide (i ∈ I)) := by
    funext i
    dsimp only [Function.comp]
    have hiff : (s i).1 ∈ E' ↔ i ∈ I := by
      have h := Finset.ext_iff.mp hs i
      simpa [Finset.mem_filter] using h
    by_cases h : i ∈ I
    · rw [decide_eq_true h, decide_eq_true (hiff.mpr h)]
    · rw [decide_eq_false h, decide_eq_false (fun h' ↦ h (hiff.mp h'))]
  rw [hcomp]
  have hlist_eq : (List.finRange L).filter (fun i ↦ decide (i ∈ I)) =
      (List.finRange k).map (fun j ↦ (emb₁ j).1) := by
    have hnd1 : ((List.finRange L).filter (fun i ↦ decide (i ∈ I))).Nodup :=
      (List.nodup_finRange _).filter _
    have hsort1 :
        ((List.finRange L).filter (fun i ↦ decide (i ∈ I))).Pairwise (· < ·) :=
      (List.pairwise_lt_finRange _).filter _
    have hsort2 : ((List.finRange k).map (fun j ↦ (emb₁ j).1)).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact (List.pairwise_lt_finRange _).imp fun h ↦ emb₁.strictMono h
    have hperm : List.Perm ((List.finRange L).filter (fun i ↦ decide (i ∈ I)))
        ((List.finRange k).map (fun j ↦ (emb₁ j).1)) := by
      have hnd2 : ((List.finRange k).map (fun j ↦ (emb₁ j).1)).Nodup :=
        (List.nodup_finRange _).map fun j₁ j₂ h ↦ emb₁.injective (Subtype.ext h)
      refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun i ↦ ?_
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
      exact ⟨fun hi ↦ ⟨emb₁.symm ⟨i, hi⟩, by simp⟩, fun ⟨j, hj⟩ ↦ hj ▸ (emb₁ j).2⟩
    have heq_pw : ∀ (l₁ l₂ : List (Fin L)), List.Perm l₁ l₂ →
        l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁ = l₂ := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ hp _ _; exact (List.perm_nil.mp hp.symm).symm
      | cons a t₁ ih =>
        intro l₂ hp hs1 hs2
        cases l₂ with
        | nil => exact False.elim (List.cons_ne_nil a t₁ (List.perm_nil.mp hp))
        | cons b t₂ =>
          have hab : a = b := by
            have ha : a ∈ b :: t₂ := hp.subset (List.mem_cons_self)
            have hb : b ∈ a :: t₁ := hp.symm.subset (List.mem_cons_self)
            rw [List.mem_cons] at ha hb
            rcases ha with rfl | ha'
            · rfl
            · rcases hb with rfl | hb'
              · rfl
              · exact absurd ((List.pairwise_cons.mp hs1).1 b hb')
                  (not_lt_of_gt ((List.pairwise_cons.mp hs2).1 a ha'))
          subst hab
          congr 1
          exact ih t₂ ((List.perm_cons a).mp hp) (List.pairwise_cons.mp hs1).2
            (List.pairwise_cons.mp hs2).2
    exact heq_pw _ _ hperm hsort1 hsort2
  rw [hlist_eq, List.map_map]
  rfl

/-- Counts of elements in `E'` match between `s` and `(fiberSplitEquiv hsub I hI ⟨s, hs⟩).1`. -/
theorem card_filter_eq_fiberSplit_fst [DecidableEq E] {E_set E' : Finset E} (hsub : E' ⊆ E_set)
    {L k : ℕ} (I : Finset (Fin L)) (hI : I.card = k)
    (s : Fin L → E_set) (hs : (Finset.univ.filter fun i ↦ (s i).1 ∈ E') = I) (e : E') :
    (Finset.univ.filter fun i : Fin L ↦ s i = ⟨e.1, hsub e.2⟩).card =
      (Finset.univ.filter fun j : Fin k ↦ (fiberSplitEquiv hsub I hI ⟨s, hs⟩).1 j = e).card := by
  let emb₁ := I.orderIsoOfFin hI
  refine Finset.card_bij
    (fun i hi ↦
      have hiI : i ∈ I := by
        rw [← hs]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (congrArg Subtype.val (Finset.mem_filter.mp hi).2) ▸ e.2⟩
      emb₁.symm ⟨i, hiI⟩)
    (fun i hi ↦ by
      have his : s i = ⟨e.1, hsub e.2⟩ := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Subtype.ext ?_⟩
      change (s (emb₁ (emb₁.symm _)).1).1 = e.1
      have hval : (emb₁ (emb₁.symm ⟨i, by
        rw [← hs]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (congrArg Subtype.val his) ▸ e.2⟩⟩)).1 = i := by simp
      rw [hval]
      exact congrArg Subtype.val his)
    (fun _ _ _ _ h ↦ congrArg Subtype.val (emb₁.symm.injective h))
    (fun j hj ↦ by
      have hje : (fiberSplitEquiv hsub I hI ⟨s, hs⟩).1 j = e := (Finset.mem_filter.mp hj).2
      refine ⟨(emb₁ j).1, ?_, by simp⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Subtype.ext (congrArg (Subtype.val : E' → E) hje)⟩)

/-- Counts of elements in `E_set \ E'` match between `s` and
`(fiberSplitEquiv hsub I hI ⟨s, hs⟩).2`. -/
theorem card_filter_eq_fiberSplit_snd [DecidableEq E] {E_set E' : Finset E} (hsub : E' ⊆ E_set)
    {L k : ℕ} (I : Finset (Fin L)) (hI : I.card = k)
    (s : Fin L → E_set) (hs : (Finset.univ.filter fun i ↦ (s i).1 ∈ E') = I)
    (e : {e : E // e ∈ E_set \ E'}) :
    (Finset.univ.filter fun i : Fin L ↦ s i = ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩).card =
      (Finset.univ.filter fun j : Fin (L - k) ↦
        (fiberSplitEquiv hsub I hI ⟨s, hs⟩).2 j = e).card := by
  have hcompl : Iᶜ.card = L - k := by rw [Finset.card_compl, Fintype.card_fin, hI]
  let emb₂ := Iᶜ.orderIsoOfFin hcompl
  have heNot : e.1 ∉ E' := (Finset.mem_sdiff.mp e.2).2
  refine Finset.card_bij
    (fun i hi ↦
      have hiC : i ∈ Iᶜ := Finset.mem_compl.mpr fun hiI ↦ by
        rw [← hs, Finset.mem_filter] at hiI
        exact heNot ((congrArg Subtype.val (Finset.mem_filter.mp hi).2) ▸ hiI.2)
      emb₂.symm ⟨i, hiC⟩)
    (fun i hi ↦ by
      have his : s i = ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩ := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Subtype.ext ?_⟩
      change (s (emb₂ (emb₂.symm _)).1).1 = e.1
      have hval : (emb₂ (emb₂.symm ⟨i, Finset.mem_compl.mpr fun hiI ↦ by
        rw [← hs, Finset.mem_filter] at hiI
        exact heNot ((congrArg Subtype.val his) ▸ hiI.2)⟩)).1 = i := by simp
      rw [hval]
      exact congrArg Subtype.val his)
    (fun _ _ _ _ h ↦ congrArg Subtype.val (emb₂.symm.injective h))
    (fun j hj ↦ by
      have hje : (fiberSplitEquiv hsub I hI ⟨s, hs⟩).2 j = e := (Finset.mem_filter.mp hj).2
      refine ⟨(emb₂ j).1, ?_, by simp⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _,
        Subtype.ext (congrArg (Subtype.val : {e : E // e ∈ E_set \ E'} → E) hje)⟩)

/-- Fiber cardinality of balanced sequences with fixed `E'`-position set `I` (`|I| = N * |E'|`)
and event `Q` on the `E'`-subsequence. -/
theorem card_balanced_fiber_eq [DecidableEq E] {E_set E' : Finset E} (hsub : E' ⊆ E_set) (N : ℕ)
    (I : Finset (Fin (N * E_set.card))) (hI : I.card = N * E'.card) (Q : List E → Prop)
    [DecidablePred Q] :
    ((balancedSeqs E_set N).filter fun s : UniformSeq E_set N ↦
      (Finset.univ.filter fun i ↦ (s i).1 ∈ E') = I ∧ Q (filterSeq E' (seqToList s))).card =
    ((balancedSeqs E' N).filter fun s' ↦ Q (seqToList s')).card *
      (balancedSeqs (E_set \ E') N).card := by
  have hsub_len : N * E_set.card - N * E'.card = N * (E_set \ E').card := by
    have hsplit : (E_set \ E').card + E'.card = E_set.card :=
      Finset.card_sdiff_add_card_eq_card hsub
    rw [← hsplit, mul_add]
    omega
  let castFin : Fin (N * E_set.card - N * E'.card) ≃ Fin (N * (E_set \ E').card) :=
    finCongr hsub_len
  let eqv := fiberSplitEquiv hsub I hI
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun s hs ↦
      let p := eqv ⟨s, (Finset.mem_filter.mp hs).2.1⟩
      (p.1, fun j ↦ p.2 (castFin.symm j)))
    (fun s hs ↦ ?_) (fun s₁ h1 s₂ h2 heq ↦ ?_) (fun q hq ↦ ?_)
  · rcases Finset.mem_filter.mp hs with ⟨hsB, hpos, hQ⟩
    rw [Finset.mem_product, Finset.mem_filter]
    refine ⟨⟨mem_balancedSeqs_iff.mpr fun e ↦ ?_, ?_⟩, mem_balancedSeqs_iff.mpr fun e ↦ ?_⟩
    · rw [← card_filter_eq_fiberSplit_fst hsub I hI s hpos e]
      exact (mem_balancedSeqs_iff.mp hsB) ⟨e.1, hsub e.2⟩
    · rwa [← filterSeq_eq_fiberSplit_fst hsub I hI s hpos]
    · have hcnt := card_filter_eq_fiberSplit_snd hsub I hI s hpos e
      have hbal : (Finset.univ.filter fun i ↦ s i = ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩).card = N :=
        (mem_balancedSeqs_iff.mp hsB) ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩
      refine Eq.trans ?_ (hcnt.symm.trans hbal)
      refine Finset.card_bij (fun j _ ↦ castFin.symm j)
        (fun j hj ↦ by simpa using hj)
        (fun _ _ _ _ h ↦ castFin.symm.injective h)
        (fun j hj ↦ ⟨castFin j, by simpa using hj, by simp⟩)
  · simp only [Prod.mk.injEq] at heq
    have hp2 : (eqv ⟨s₁, (Finset.mem_filter.mp h1).2.1⟩).2 =
        (eqv ⟨s₂, (Finset.mem_filter.mp h2).2.1⟩).2 := by
      funext j
      have h := congrFun heq.2 (castFin j)
      simpa using h
    have hp_eq : eqv ⟨s₁, (Finset.mem_filter.mp h1).2.1⟩ =
        eqv ⟨s₂, (Finset.mem_filter.mp h2).2.1⟩ := Prod.ext heq.1 hp2
    exact congrArg Subtype.val (eqv.injective hp_eq)
  · rcases q with ⟨g₁, g₂⟩
    rw [Finset.mem_product, Finset.mem_filter] at hq
    rcases hq with ⟨⟨hg₁, hQ₁⟩, hg₂⟩
    let p : (Fin (N * E'.card) → E') ×
        (Fin (N * E_set.card - N * E'.card) → {e : E // e ∈ E_set \ E'}) :=
      (g₁, fun j ↦ g₂ (castFin j))
    let ssub := eqv.symm p
    have hspos : (Finset.univ.filter fun i ↦ (ssub.1 i).1 ∈ E') = I := ssub.2
    have heqv_s : eqv ⟨ssub.1, hspos⟩ = p := eqv.apply_symm_apply p
    have hsB : ssub.1 ∈ balancedSeqs E_set N := by
      rw [mem_balancedSeqs_iff]
      intro e
      by_cases he : e.1 ∈ E'
      · have h1 := card_filter_eq_fiberSplit_fst hsub I hI ssub.1 hspos ⟨e.1, he⟩
        have he_eq : (⟨e.1, hsub he⟩ : E_set) = e := Subtype.ext rfl
        rw [he_eq] at h1
        rw [h1, heqv_s]
        exact (mem_balancedSeqs_iff.mp hg₁) ⟨e.1, he⟩
      · have heS : e.1 ∈ E_set \ E' := Finset.mem_sdiff.mpr ⟨e.2, he⟩
        have h2 := card_filter_eq_fiberSplit_snd hsub I hI ssub.1 hspos ⟨e.1, heS⟩
        have he_eq : (⟨e.1, (Finset.mem_sdiff.mp heS).1⟩ : E_set) = e := Subtype.ext rfl
        rw [he_eq] at h2
        rw [h2, heqv_s]
        have hbal : (Finset.univ.filter fun j ↦ g₂ j = ⟨e.1, heS⟩).card = N :=
          (mem_balancedSeqs_iff.mp hg₂) ⟨e.1, heS⟩
        refine Eq.trans ?_ hbal
        refine Finset.card_bij (fun j _ ↦ castFin j) (fun j hj ↦ by simpa [p] using hj)
          (fun _ _ _ _ h ↦ castFin.injective h) (fun j hj ↦ ⟨castFin.symm j, by simpa [p] using hj,
            by simp⟩)
    have hQs : Q (filterSeq E' (seqToList ssub.1)) := by
      rw [filterSeq_eq_fiberSplit_fst hsub I hI ssub.1 hspos, heqv_s]
      exact hQ₁
    refine ⟨ssub.1, Finset.mem_filter.mpr ⟨hsB, hspos, hQs⟩, ?_⟩
    dsimp only
    rw [heqv_s]
    refine Prod.ext rfl (funext fun j ↦ by simp [p])

/-- For any `E' ⊆ E_set` and `s ∈ balancedSeqs E_set N`, the set of `E'`-positions has size
`N * |E'|`. -/
theorem card_pos_of_mem_balancedSeqs [DecidableEq E] {E_set E' : Finset E} (hsub : E' ⊆ E_set)
    {N : ℕ} {s : UniformSeq E_set N} (hs : s ∈ balancedSeqs E_set N) :
    (Finset.univ.filter fun i : Fin (N * E_set.card) ↦ (s i).1 ∈ E').card = N * E'.card := by
  have hsum :
      (Finset.univ.filter fun i : Fin (N * E_set.card) ↦ (s i).1 ∈ E').card =
      ∑ e : E', (Finset.univ.filter fun i ↦ s i = ⟨e.1, hsub e.2⟩).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun hi ↦ ⟨⟨(s i).1, hi⟩, Subtype.ext rfl⟩,
        fun ⟨e, he⟩ ↦ (congrArg Subtype.val he) ▸ e.2⟩
    · intro e₁ _ e₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (Subtype.ext (congrArg (Subtype.val : E_set → E) (h1.2.symm.trans h2.2)))
  rw [hsum]
  have hconst : ∀ e : E', (Finset.univ.filter fun i ↦ s i = ⟨e.1, hsub e.2⟩).card = N :=
    fun e ↦ (mem_balancedSeqs_iff.mp hs) ⟨e.1, hsub e.2⟩
  simp [hconst, mul_comm]

/-- Counting balanced sequences filtered by `Q (filterSeq E' (seqToList s))` via position fibers. -/
theorem card_balancedSeqs_filter_eq [DecidableEq E] {E_set E' : Finset E} (hsub : E' ⊆ E_set)
    (N : ℕ) (Q : List E → Prop) [DecidablePred Q] :
    ((balancedSeqs E_set N).filter fun s ↦ Q (filterSeq E' (seqToList s))).card =
    (N * E_set.card).choose (N * E'.card) *
      (((balancedSeqs E' N).filter fun s' ↦ Q (seqToList s')).card *
        (balancedSeqs (E_set \ E') N).card) := by
  let Pos := (Finset.univ : Finset (Fin (N * E_set.card))).powersetCard (N * E'.card)
  have hdisj : Set.PairwiseDisjoint (Pos : Set (Finset (Fin (N * E_set.card))))
      (fun I ↦ (balancedSeqs E_set N).filter fun s ↦
        (Finset.univ.filter fun i ↦ (s i).1 ∈ E') = I ∧ Q (filterSeq E' (seqToList s))) := by
    intro I₁ _ I₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.1.symm.trans h2.2.1)
  have hbiU :
      ((balancedSeqs E_set N).filter fun s ↦ Q (filterSeq E' (seqToList s))) =
      Pos.biUnion (fun I ↦ (balancedSeqs E_set N).filter fun s ↦
        (Finset.univ.filter fun i ↦ (s i).1 ∈ E') = I ∧ Q (filterSeq E' (seqToList s))) := by
    ext s
    simp only [Finset.mem_biUnion, Pos, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨hsB, hQ⟩
      exact ⟨_, card_pos_of_mem_balancedSeqs hsub hsB, hsB, rfl, hQ⟩
    · rintro ⟨_, _, hsB, _, hQ⟩
      exact ⟨hsB, hQ⟩
  rw [hbiU, Finset.card_biUnion hdisj]
  have hconst : ∀ I ∈ Pos,
      ((balancedSeqs E_set N).filter fun s ↦
        (Finset.univ.filter fun i ↦ (s i).1 ∈ E') = I ∧ Q (filterSeq E' (seqToList s))).card =
      ((balancedSeqs E' N).filter fun s' ↦ Q (seqToList s')).card *
        (balancedSeqs (E_set \ E') N).card := fun I hI ↦
    card_balanced_fiber_eq hsub N I (Finset.mem_powersetCard.mp hI).2 Q
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Exact multinomial count of `N`-balanced sequences**:
`#(balancedSeqs E_set N) * (N !)^|E_set| = (N * |E_set|)!`. -/
theorem card_balancedSeqs_mul_factorial (E_set : Finset E) (N : ℕ) :
    (balancedSeqs E_set N).card * (Nat.factorial N) ^ E_set.card =
      Nat.factorial (N * E_set.card) := by
  classical
  induction E_set using Finset.induction with
  | empty =>
    have hcard : (balancedSeqs (∅ : Finset E) N).card = 1 := by
      have huniv : balancedSeqs (∅ : Finset E) N = Finset.univ := by
        ext s; simp [mem_balancedSeqs_iff]
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Finset.card_empty,
        Fintype.card_fin, mul_zero, pow_zero]
    simp [hcard]
  | insert a s ha ih =>
    have hsub : ({a} : Finset E) ⊆ insert a s := Finset.singleton_subset_iff.mpr
      (Finset.mem_insert_self a s)
    have hbal_all := card_balancedSeqs_filter_eq hsub N (fun _ ↦ True)
    simp only [Finset.filter_true] at hbal_all
    have hsdiff : insert a s \ {a} = s := by
      rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert ha]
    have hsing : (balancedSeqs ({a} : Finset E) N).card = 1 := by
      have huniv : balancedSeqs ({a} : Finset E) N = Finset.univ := by
        ext f
        simp only [Finset.mem_univ, iff_true]
        rw [mem_balancedSeqs_iff]
        intro e
        have he : e = ⟨a, Finset.mem_singleton_self a⟩ := Subtype.ext (Finset.mem_singleton.mp e.2)
        have hfilt : (Finset.univ.filter fun i : Fin (N * ({a} : Finset E).card) ↦ f i = e) =
            Finset.univ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact (Subtype.ext (Finset.mem_singleton.mp (f i).2)).trans he.symm
        rw [hfilt, Finset.card_univ, Fintype.card_fin, Finset.card_singleton, mul_one]
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Finset.card_singleton,
        one_pow]
    rw [hsdiff, hsing, one_mul, Finset.card_singleton, mul_one] at hbal_all
    rw [hbal_all, Finset.card_insert_of_notMem ha, pow_succ']
    have hmul_eq : (N * (s.card + 1)).choose N * (balancedSeqs s N).card *
        (Nat.factorial N * (Nat.factorial N) ^ s.card) =
        (N * (s.card + 1)).choose N * Nat.factorial N *
          ((balancedSeqs s N).card * (Nat.factorial N) ^ s.card) := by ring
    rw [hmul_eq, ih]
    have hadd : N * (s.card + 1) = N + N * s.card := by ring
    rw [hadd]
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right N (N * s.card))
    rw [Nat.add_sub_cancel_left] at hch
    exact hch

/-- `balancedSeqs E_set N` is always nonempty. -/
theorem balancedSeqs_nonempty (E_set : Finset E) (N : ℕ) :
    (balancedSeqs E_set N).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have h := card_balancedSeqs_mul_factorial E_set N
  rw [hemp, Finset.card_empty, zero_mul] at h
  exact (Nat.factorial_pos _).ne' h.symm

/-- Stirling upper bound on `N!`: for `N ≥ 1`, `N! ≤ exp 1 * √N * (N / exp 1)^N`. -/
private lemma factorial_le_stirling_upper {N : ℕ} (hN : 1 ≤ N) :
    (Nat.factorial N : ℝ) ≤
      Real.exp 1 * Real.sqrt N * ((N : ℝ) / Real.exp 1) ^ N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hst : Stirling.stirlingSeq N ≤ Stirling.stirlingSeq 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  rw [Stirling.stirlingSeq_one] at hst
  have hdef : Stirling.stirlingSeq N =
      (Nat.factorial N : ℝ) / (Real.sqrt (2 * N) * ((N : ℝ) / Real.exp 1) ^ N) := by
    simp [Stirling.stirlingSeq]
  rw [hdef] at hst
  have hden_pos : 0 < Real.sqrt (2 * (N : ℝ)) * ((N : ℝ) / Real.exp 1) ^ N := by positivity
  rw [div_le_iff₀ hden_pos] at hst
  calc (Nat.factorial N : ℝ)
      ≤ Real.exp 1 / Real.sqrt 2 * (Real.sqrt (2 * (N : ℝ)) * ((N : ℝ) / Real.exp 1) ^ N) := hst
    _ = Real.exp 1 * Real.sqrt N * ((N : ℝ) / Real.exp 1) ^ N := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hsq2]

/-- **Stirling lower bound on the probability of the `N`-balanced event** (`main.tex:592`):
for `m = |E_set| ≥ 1` and `N ≥ 1`,
`1 / ((e * √N)^m) ≤ P_unif(s ∈ balancedSeqs E_set N)`. -/
theorem balancedEvent_prob_lower_bound {E_set : Finset E} (hm : 0 < E_set.card)
    {N : ℕ} (hN : 1 ≤ N) :
    (1 : ℝ) / ((Real.exp 1 * Real.sqrt N) ^ E_set.card) ≤
      finsetProb (Finset.univ : Finset (UniformSeq E_set N)) (· ∈ balancedSeqs E_set N) := by
  classical
  set m := E_set.card
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hfilt : (Finset.univ : Finset (UniformSeq E_set N)).filter (· ∈ balancedSeqs E_set N) =
      balancedSeqs E_set N := by
    ext s; simp
  rw [finsetProb_eq_div, hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin, Nat.cast_pow]
  have hmult : ((balancedSeqs E_set N).card : ℝ) * ((Nat.factorial N : ℝ) ^ m) =
      (Nat.factorial (N * m) : ℝ) := by
    exact_mod_cast card_balancedSeqs_mul_factorial E_set N
  have hfac_pos : 0 < (Nat.factorial N : ℝ) ^ m := by positivity
  have hbal_eq : ((balancedSeqs E_set N).card : ℝ) / (m : ℝ) ^ (N * m) =
      (Nat.factorial (N * m) : ℝ) / ((Nat.factorial N : ℝ) ^ m * (m : ℝ) ^ (N * m)) := by
    have hcard_eq : ((balancedSeqs E_set N).card : ℝ) =
        (Nat.factorial (N * m) : ℝ) / (Nat.factorial N : ℝ) ^ m := by
      rw [eq_div_iff hfac_pos.ne']
      exact hmult
    rw [hcard_eq, div_div]
  rw [hbal_eq]
  have hnum : 1 * (((N * m : ℕ) : ℝ) / Real.exp 1) ^ (N * m) ≤ (Nat.factorial (N * m) : ℝ) := by
    have hst := Stirling.le_factorial_stirling (N * m)
    have hsq_ge : 1 ≤ Real.sqrt (2 * Real.pi * ((N * m : ℕ) : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have hNm1 : (1 : ℝ) ≤ ((N * m : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (by omega) hm
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    calc 1 * (((N * m : ℕ) : ℝ) / Real.exp 1) ^ (N * m)
        ≤ Real.sqrt (2 * Real.pi * ((N * m : ℕ) : ℝ)) *
            (((N * m : ℕ) : ℝ) / Real.exp 1) ^ (N * m) :=
          mul_le_mul_of_nonneg_right hsq_ge (by positivity)
      _ ≤ (Nat.factorial (N * m) : ℝ) := hst
  have hden : (Nat.factorial N : ℝ) ^ m * (m : ℝ) ^ (N * m) ≤
      (Real.exp 1 * Real.sqrt N) ^ m * (((N * m : ℕ) : ℝ) / Real.exp 1) ^ (N * m) := by
    have h1 : (Nat.factorial N : ℝ) ^ m ≤
        (Real.exp 1 * Real.sqrt N * ((N : ℝ) / Real.exp 1) ^ N) ^ m :=
      pow_le_pow_left₀ (by positivity) (factorial_le_stirling_upper hN) m
    rw [mul_pow, ← pow_mul] at h1
    calc (Nat.factorial N : ℝ) ^ m * (m : ℝ) ^ (N * m)
        ≤ (Real.exp 1 * Real.sqrt N) ^ m * ((N : ℝ) / Real.exp 1) ^ (N * m) *
            (m : ℝ) ^ (N * m) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (Real.exp 1 * Real.sqrt N) ^ m * (((N * m : ℕ) : ℝ) / Real.exp 1) ^ (N * m) := by
          rw [mul_assoc, ← mul_pow, Nat.cast_mul, div_mul_eq_mul_div]
  have hpow_pos : 0 < (((N * m : ℕ) : ℝ) / Real.exp 1) ^ (N * m) := by positivity
  calc (1 : ℝ) / (Real.exp 1 * Real.sqrt N) ^ m
      = (1 * (((N * m : ℕ) : ℝ) / Real.exp 1) ^ (N * m)) /
          ((Real.exp 1 * Real.sqrt N) ^ m * (((N * m : ℕ) : ℝ) / Real.exp 1) ^ (N * m)) := by
        rw [mul_div_mul_right _ _ hpow_pos.ne']
    _ ≤ (Nat.factorial (N * m) : ℝ) /
          ((Nat.factorial N : ℝ) ^ m * (m : ℝ) ^ (N * m)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden

/-- Conditioning bound relating `balancedModelProb` to `uniformModelProb`. -/
theorem balancedModelProb_le_uniformModelProb (H : MultiHypergraph V E) {N : ℕ}
    (hN : 1 ≤ N) (hm : 0 < H.edges.card) (P : List E → Prop) :
    balancedModelProb H N P ≤
      (Real.exp 1 * Real.sqrt N) ^ H.edges.card * uniformModelProb H N P := by
  rw [balancedModelProb_eq_finsetProb, uniformModelProb_eq_finsetProb]
  have hsub := finsetProb_subset_le_div (Finset.subset_univ (balancedSeqs H.edges N))
    (balancedSeqs_nonempty H.edges N) (fun s ↦ P (seqToList s))
  have hlb := balancedEvent_prob_lower_bound hm hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hpos : 0 < (1 : ℝ) / (Real.exp 1 * Real.sqrt N) ^ H.edges.card := by positivity
  calc finsetProb (balancedSeqs H.edges N) (fun s ↦ P (seqToList s))
      ≤ finsetProb (Finset.univ : Finset (UniformSeq H.edges N)) (fun s ↦ P (seqToList s)) /
          finsetProb (Finset.univ : Finset (UniformSeq H.edges N)) (· ∈ balancedSeqs H.edges N) :=
        hsub
    _ ≤ finsetProb (Finset.univ : Finset (UniformSeq H.edges N)) (fun s ↦ P (seqToList s)) /
          ((1 : ℝ) / (Real.exp 1 * Real.sqrt N) ^ H.edges.card) :=
        div_le_div_of_nonneg_left (finsetProb_nonneg _ _) hpos hlb
    _ = (Real.exp 1 * Real.sqrt N) ^ H.edges.card *
          finsetProb (Finset.univ : Finset (UniformSeq H.edges N)) (fun s ↦ P (seqToList s)) := by
        rw [one_div, div_inv_eq_mul, mul_comm]

/-- Exponential decay in the `N`-uniform model implies vanishing probability in the
`N`-balanced model as `N → ∞`. -/
theorem tendsto_balanced_of_exp_decay_uniform (H : MultiHypergraph V E) (hm : 0 < H.edges.card)
    (P : ℕ → List E → Prop) {a b : ℝ} (hb : 0 < b)
    (hdec : ∀ N ≥ 1, uniformModelProb H N (P N) ≤ a * Real.exp (-b * (N : ℝ))) :
    Tendsto (fun N ↦ balancedModelProb H N (P N)) atTop (𝓝 0) := by
  set m := H.edges.card
  let C : ℝ := max a 0 * (Real.exp 1) ^ m
  have hupper : Tendsto (fun N : ℕ ↦ C * ((N : ℝ) ^ m * Real.exp (-b * (N : ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ m * Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
    have h2 : Tendsto (fun N : ℕ ↦ b * (N : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hb tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun N : ℕ ↦ (b * (N : ℝ)) ^ m * Real.exp (-(b * (N : ℝ)))) atTop (𝓝 0) :=
      h1.comp h2
    have h4 : Tendsto (fun N : ℕ ↦ (C / b ^ m) * ((b * (N : ℝ)) ^ m * Real.exp (-(b * (N : ℝ)))))
        atTop (𝓝 0) := by
      simpa using h3.const_mul (C / b ^ m)
    refine h4.congr fun N ↦ ?_
    rw [mul_pow, neg_mul]
    have hbne : b ^ m ≠ 0 := (pow_pos hb m).ne'
    field_simp [hbne]
  refine squeeze_zero_norm' ?_ hupper
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [Real.norm_of_nonneg (balancedModelProb_nonneg H N (P N))]
  have h1 := balancedModelProb_le_uniformModelProb H hN hm (P N)
  have h2 := hdec N hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsq_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = (N : ℝ) := Real.sqrt_sq (by linarith)
  have hpow_le : (Real.exp 1 * Real.sqrt (N : ℝ)) ^ m ≤ (Real.exp 1) ^ m * (N : ℝ) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hsq_le (Real.exp_pos 1).le) m
  have ha_le : a ≤ max a 0 := le_max_left a 0
  calc balancedModelProb H N (P N)
      ≤ (Real.exp 1 * Real.sqrt N) ^ m * uniformModelProb H N (P N) := h1
    _ ≤ (Real.exp 1 * Real.sqrt N) ^ m * (a * Real.exp (-b * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ ((Real.exp 1) ^ m * (N : ℝ) ^ m) * (max a 0 * Real.exp (-b * (N : ℝ))) := by
        have hstep1 : (Real.exp 1 * Real.sqrt N) ^ m * (a * Real.exp (-b * (N : ℝ))) ≤
            (Real.exp 1 * Real.sqrt N) ^ m * (max a 0 * Real.exp (-b * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ha_le (Real.exp_pos _).le) (by positivity)
        exact hstep1.trans (mul_le_mul_of_nonneg_right hpow_le (by positivity))
    _ = C * ((N : ℝ) ^ m * Real.exp (-b * (N : ℝ))) := by
        dsimp only [C]; ring

end BalancedTransfer

end Papers.arxiv_2203_15496
