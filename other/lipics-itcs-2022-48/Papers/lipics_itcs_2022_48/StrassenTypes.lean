module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Christandl, Omar Fawzi, Hoang Ta,
   and Jeroen Zuiddam, "Larger Corner-Free Sets from Combinatorial Degenerations",
   lipics-itcs-2022-48, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import Papers.lipics_itcs_2022_48.InducedMatching

import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal

/-!
# Type-Class Bounds and Strassen Upper Bound Helpers

This module provides entropy subadditivity, the upper bound direction of Strassen's induced
matching theorem (`strassen_upper_bound`), multinomial type-class lower bounds
(`histFinset_card_ge_rpow_entropy`), empirical rounding convergence, and permutation fiber
helpers used in `Strassen.lean`.
-/

namespace Papers.lipics_itcs_2022_48

open Filter Topology Cslib.Probability.PMF
open scoped ENNReal NNReal

section EntropyHelpers

public lemma entropy_le_add_marginals {α β : Type*} [Finite α] [Finite β]
    (joint : PMF (α × β)) :
    entropy joint ≤ entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) := by
  let _ := Fintype.ofFinite α
  have hcond := conditionalEntropy_eq_sum joint
  have hmix : ∑ a, ((joint.map Prod.fst) a).toReal * entropy (conditionalSnd joint a) ≤
      entropy ((joint.map Prod.fst).bind (conditionalSnd joint)) :=
    sum_mul_entropy_le_entropy_bind (joint.map Prod.fst) (conditionalSnd joint)
  have hsnd : (joint.map Prod.fst).bind (conditionalSnd joint) = joint.map Prod.snd := by
    have h := congrArg (PMF.map Prod.snd) (bind_conditionalSnd joint)
    simp only [PMF.map_bind, PMF.map_comp] at h
    change (joint.map Prod.fst).bind (fun a => PMF.map id (conditionalSnd joint a)) =
      joint.map Prod.snd at h
    simpa only [PMF.map_id] using h
  rw [hsnd, ← hcond] at hmix
  have hdef : conditionalEntropy joint = entropy joint - entropy (joint.map Prod.fst) := rfl
  linarith

public lemma entropy_pi_fin_le_sum {V : Type*} [Finite V] :
    ∀ (n : ℕ) (p : PMF (Fin n → V)),
      entropy p ≤ ∑ t : Fin n, entropy (p.map (fun x => x t))
  | 0, p => by
    have h0 : entropy p = 0 := entropy_eq_zero_of_subsingleton_support p fun x _ y _ =>
      Subsingleton.elim x y
    simp [h0]
  | n + 1, p => by
    let e : (Fin (n + 1) → V) ≃ V × (Fin n → V) :=
      { toFun := fun x => (x 0, fun t => x t.succ)
        invFun := fun y => Fin.cons y.1 y.2
        left_inv := fun x => by
          ext t
          refine Fin.cases rfl (fun j => rfl) t
        right_inv := fun ⟨_, _⟩ => rfl }
    have he := entropy_map_of_injective p e.injective
    have hsplit := entropy_le_add_marginals (p.map e)
    have hfst : (p.map e).map Prod.fst = p.map (fun x => x 0) := by
      simp [PMF.map_comp, Function.comp_def, e]
    have hsnd : (p.map e).map Prod.snd = p.map (fun x (t : Fin n) => x t.succ) := by
      simp [PMF.map_comp, Function.comp_def, e]
    have hrec := entropy_pi_fin_le_sum n ((p.map e).map Prod.snd)
    rw [hsnd] at hrec hsplit
    simp only [PMF.map_comp, Function.comp_def] at hrec
    rw [he, hfst] at hsplit
    have hsum : (∑ t : Fin (n + 1), entropy (p.map (fun x => x t))) =
        entropy (p.map (fun x => x 0)) +
          ∑ t : Fin n, entropy (p.map (fun x => x t.succ)) :=
      Fin.sum_univ_succ _
    linarith

public lemma entropy_marginal_eq_log_card {k : ℕ} {I : Fin k → Type*} [∀ i, Finite (I i)]
    {Φ : Set (∀ i : Fin k, I i)} {D : Finset (∀ i : Fin k, I i)}
    (hD : IsInducedMatching Φ D) (hDne : D.Nonempty) (i : Fin k) :
    let _ : Nonempty D := hDne.to_subtype
    entropy ((uniformOfFintype D).map (fun x => x.1 i)) = Real.logb 2 D.card := by
  intro _
  have hinj : Function.Injective (fun x : D => x.1 i) := by
    intro a b hab
    by_contra hne
    exact hD.1 a.2 b.2 (fun h => hne (Subtype.ext h)) i hab
  rw [entropy_map_of_injective _ hinj, entropy_uniform, Fintype.card_coe]

end EntropyHelpers

section StrassenUpper

public lemma strassen_upper_bound {I : Fin 3 → Type*} [∀ i, Finite (I i)]
    {Φ : Set (∀ i : Fin 3, I i)} (hΦ : Φ.Nonempty) :
    asympInducedMatchingNum Φ ≤
      ⨆ (P : {P : PMF (∀ i : Fin 3, I i) // P.support ⊆ Φ}),
        min (min ((2 : ℝ) ^ entropy (P.1.map (· 0)))
                 ((2 : ℝ) ^ entropy (P.1.map (· 1))))
            ((2 : ℝ) ^ entropy (P.1.map (· 2))) := by
  classical
  let _ := Fintype.ofFinite (I 0)
  let _ := Fintype.ofFinite (I 1)
  let _ := Fintype.ofFinite (I 2)
  have hbdd : BddAbove (Set.range fun (P : {P : PMF (∀ i : Fin 3, I i) // P.support ⊆ Φ}) =>
      min (min ((2 : ℝ) ^ entropy (P.1.map (· 0)))
               ((2 : ℝ) ^ entropy (P.1.map (· 1))))
          ((2 : ℝ) ^ entropy (P.1.map (· 2)))) := by
    refine ⟨(Fintype.card (I 0) : ℝ), ?_⟩
    rintro _ ⟨P, rfl⟩
    refine le_trans (min_le_left _ _) (le_trans (min_le_left _ _) ?_)
    have hcard : 0 < Fintype.card (I 0) :=
      Fintype.card_pos_iff.2 ⟨(P.1.support_nonempty.some) 0⟩
    calc (2 : ℝ) ^ entropy (P.1.map (· 0))
        ≤ (2 : ℝ) ^ Real.logb 2 (Fintype.card (I 0)) := by
          gcongr
          · norm_num
          · exact entropy_le_log_card _
      _ = Fintype.card (I 0) := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  refine ciSup_le fun n => ?_
  obtain ⟨D, hD, hDc⟩ := exists_isInducedMatching_card_eq (by omega) (suppPow Φ (n + 1))
  rw [← hDc]
  have hDne : D.Nonempty := by
    by_contra hDe
    rw [Finset.not_nonempty_iff_eq_empty] at hDe
    have h1 : 1 ≤ inducedMatchingNum (suppPow Φ (n + 1)) := by
      refine one_le_inducedMatchingNum_of_nonempty (by omega) ?_
      obtain ⟨a₀, ha₀⟩ := hΦ
      exact ⟨fun _ _ => a₀ _, fun _ => ha₀⟩
    rw [← hDc, hDe, Finset.card_empty] at h1
    omega
  let _ : Nonempty D := hDne.to_subtype
  let Q : PMF D := uniformOfFintype D
  let P0 : PMF (∀ i : Fin 3, I i) :=
    (uniformOfFintype (Fin (n + 1))).bind (fun t => Q.map (fun (x : D) i => x.1 i t))
  have hP0supp : P0.support ⊆ Φ := by
    intro a ha
    have ha' : a ∈ ((uniformOfFintype (Fin (n + 1))).bind
        (fun t => Q.map (fun (x : D) i => x.1 i t))).support := ha
    obtain ⟨t, -, hQt⟩ := (PMF.mem_support_bind_iff _ _ _).mp ha'
    obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hQt
    exact hD.2.1 x.2 t
  have hcard_le : ∀ i : Fin 3, (D.card : ℝ) ^ ((n + 1 : ℝ)⁻¹) ≤
      (2 : ℝ) ^ entropy (P0.map (· i)) := by
    intro i
    have hlog : Real.logb 2 D.card = entropy (Q.map (fun x => x.1 i)) :=
      (entropy_marginal_eq_log_card hD hDne i).symm
    have hsub := entropy_pi_fin_le_sum (n + 1) (Q.map (fun x => x.1 i))
    have hmix : (∑ t : Fin (n + 1),
          ((uniformOfFintype (Fin (n + 1))) t).toReal *
            entropy (Q.map (fun x => x.1 i t))) ≤
        entropy ((uniformOfFintype (Fin (n + 1))).bind
          (fun t => Q.map (fun x => x.1 i t))) :=
      sum_mul_entropy_le_entropy_bind _ _
    have hP0i : P0.map (· i) = (uniformOfFintype (Fin (n + 1))).bind
        (fun t => Q.map (fun x => x.1 i t)) := by
      simp [P0, PMF.map_bind, PMF.map_comp, Function.comp_def]
    have hLHS : (∑ t : Fin (n + 1),
          ((uniformOfFintype (Fin (n + 1))) t).toReal *
            entropy (Q.map (fun x => x.1 i t))) =
        ((n + 1 : ℝ)⁻¹) * ∑ t : Fin (n + 1), entropy (Q.map (fun x => x.1 i t)) := by
      have hterm : ∀ t : Fin (n + 1),
          ((uniformOfFintype (Fin (n + 1))) t).toReal = (n + 1 : ℝ)⁻¹ := fun t => by
        rw [uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          Nat.cast_add, Nat.cast_one]
      simp_rw [hterm, ← Finset.mul_sum]
    have hcoord : ∀ t : Fin (n + 1), (Q.map (fun x => x.1 i)).map (fun y => y t) =
        Q.map (fun x => x.1 i t) := by
      intro t; simp [PMF.map_comp, Function.comp_def]
    simp only [hcoord] at hsub
    have hent : ((n + 1 : ℝ)⁻¹) * Real.logb 2 D.card ≤ entropy (P0.map (· i)) := by
      rw [hP0i]
      calc ((n + 1 : ℝ)⁻¹) * Real.logb 2 D.card
          = ((n + 1 : ℝ)⁻¹) * entropy (Q.map (fun x => x.1 i)) := by rw [hlog]
        _ ≤ ((n + 1 : ℝ)⁻¹) * ∑ t : Fin (n + 1), entropy (Q.map (fun x => x.1 i t)) := by
            gcongr
        _ = ∑ t : Fin (n + 1),
              ((uniformOfFintype (Fin (n + 1))) t).toReal *
                entropy (Q.map (fun x => x.1 i t)) := hLHS.symm
        _ ≤ entropy ((uniformOfFintype (Fin (n + 1))).bind
              (fun t => Q.map (fun x => x.1 i t))) := hmix
    have hDpos : (0 : ℝ) < D.card := Nat.cast_pos.2 hDne.card_pos
    calc (D.card : ℝ) ^ ((n + 1 : ℝ)⁻¹)
        = (2 : ℝ) ^ Real.logb 2 ((D.card : ℝ) ^ ((n + 1 : ℝ)⁻¹)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ = (2 : ℝ) ^ (((n + 1 : ℝ)⁻¹) * Real.logb 2 D.card) := by
          congr 1; simp only [Real.logb, Real.log_rpow hDpos]; ring
      _ ≤ (2 : ℝ) ^ entropy (P0.map (· i)) := by gcongr; norm_num
  refine le_trans ?_ (le_ciSup hbdd ⟨P0, hP0supp⟩)
  simpa [Nat.cast_add, Nat.cast_one] using
    le_min (le_min (hcard_le 0) (hcard_le 1)) (hcard_le 2)

end StrassenUpper

section TypeClassHelpers

public lemma nat_factorial_mul_pow_le (m k : ℕ) :
    Nat.factorial m * m ^ k ≤ Nat.factorial k * m ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · cases k <;> simp
  · rcases le_total k m with hkm | hmk
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
      clear hkm
      have ih' : ∀ j ≤ d,
          Nat.factorial (k + j) * (k + d) ^ k ≤ Nat.factorial k * (k + d) ^ (k + j) := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ihj =>
          have hj' : j ≤ d := Nat.le_of_succ_le hj
          calc Nat.factorial (k + (j + 1)) * (k + d) ^ k
              = (k + j + 1) * (Nat.factorial (k + j) * (k + d) ^ k) := by
                  rw [← add_assoc, Nat.factorial_succ, mul_assoc]
            _ ≤ (k + j + 1) * (Nat.factorial k * (k + d) ^ (k + j)) :=
                Nat.mul_le_mul_left _ (ihj hj')
            _ ≤ (k + d) * (Nat.factorial k * (k + d) ^ (k + j)) :=
                Nat.mul_le_mul_right _ (by omega)
            _ = Nat.factorial k * (k + d) ^ (k + (j + 1)) := by
                rw [← add_assoc, pow_succ']; ring
      exact ih' d le_rfl
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
      clear hmk
      induction d with
      | zero => simp
      | succ d ih =>
        calc Nat.factorial m * m ^ (m + (d + 1))
            = m * (Nat.factorial m * m ^ (m + d)) := by rw [← add_assoc, pow_succ']; ring
          _ ≤ m * (Nat.factorial (m + d) * m ^ m) := Nat.mul_le_mul_left m ih
          _ ≤ (m + d + 1) * (Nat.factorial (m + d) * m ^ m) := by gcongr; omega
          _ = Nat.factorial (m + (d + 1)) * m ^ m := by
              rw [← add_assoc, Nat.factorial_succ, mul_assoc]

/-- Finset of length-`n` words over `α` whose symbol frequency histogram equals `h`. -/
@[expose] public def histFinset {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (h : α → ℕ) :
    Finset (Fin n → α) :=
  Finset.univ.filter fun x => ∀ a, (Finset.univ.filter fun t => x t = a).card = h a

public lemma mem_histFinset_iff {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} {h : α → ℕ}
    {x : Fin n → α} :
    x ∈ histFinset n h ↔ ∀ a, (Finset.univ.filter fun t => x t = a).card = h a := by
  simp only [histFinset, Finset.mem_filter, Finset.mem_univ, true_and]

public lemma histFinset_card_mul_prod_factorial {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (n : ℕ) (h : α → ℕ), (∑ a, h a = n) →
      (histFinset n h).card * ∏ a, Nat.factorial (h a) = Nat.factorial n
  | 0, h, hsum => by
    have hzero : ∀ a, h a = 0 := fun a =>
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ a)).trans hsum.le)
    have huniv : histFinset 0 h = Finset.univ := by
      ext x
      simp only [histFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro a
      simp [hzero a]
    simp [huniv, hzero]
  | n + 1, h, hsum => by
    have hfib : (histFinset (n + 1) h).card = ∑ a₀ : α,
        if 1 ≤ h a₀ then (histFinset n (Function.update h a₀ (h a₀ - 1))).card else 0 := by
      have hpart := Finset.card_eq_sum_card_fiberwise
        (f := fun x : Fin (n + 1) → α => x 0) (s := histFinset (n + 1) h)
        (t := (Finset.univ : Finset α)) (fun x _ => Finset.mem_univ _)
      rw [hpart]
      refine Finset.sum_congr rfl fun a₀ _ => ?_
      by_cases ha : 1 ≤ h a₀
      · rw [ite_eq_left_iff.mpr fun hm => absurd ha hm]
        refine Finset.card_bij (fun x _ t => x t.succ) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, histFinset, Finset.mem_univ, true_and] at hx ⊢
          rcases hx with ⟨hx, rfl⟩
          intro a
          have hcons : (Finset.univ.filter fun t : Fin (n + 1) => x t = a).card =
              (if x 0 = a then 1 else 0) +
                (Finset.univ.filter fun t : Fin n => x t.succ = a).card := by
            simp only [Finset.card_filter, Fin.sum_univ_succ]
          rw [hx a] at hcons
          by_cases haa : a = x 0
          · subst haa; simp [Function.update_self] at hcons ⊢; omega
          · simp only [Ne.symm haa, ite_false, zero_add] at hcons
            simp only [Function.update_of_ne haa]
            exact hcons.symm
        · intro x₁ hx₁ x₂ hx₂ hsucc
          simp only [Finset.mem_filter] at hx₁ hx₂
          ext t
          refine Fin.cases (hx₁.2.trans hx₂.2.symm) (fun j => congrFun hsucc j) t
        · intro y hy
          simp only [histFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          refine ⟨Fin.cons a₀ y, Finset.mem_filter.mpr ⟨?_, rfl⟩, ?_⟩
          · simp only [histFinset, Finset.mem_filter, Finset.mem_univ, true_and]
            intro a
            simp only [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
            have hy' := hy a
            simp only [Finset.card_filter] at hy'
            by_cases haa : a = a₀
            · subst haa
              simp only [Function.update_self] at hy'
              simp only [ite_true]
              omega
            · simp only [Function.update_of_ne haa] at hy'
              simp only [Ne.symm haa, ite_false, zero_add]
              exact hy'
          · ext t; rfl
      · rw [ite_eq_right_iff.mpr fun hm => absurd hm ha]
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x hx hxa₀ => ?_)
        simp only [histFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hpos : 0 < (Finset.univ.filter fun t : Fin (n + 1) => x t = a₀).card :=
          Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hxa₀⟩⟩
        rw [hx a₀] at hpos
        omega
    rw [hfib, Finset.sum_mul]
    have hstep : ∀ a₀ : α, (if 1 ≤ h a₀ then
          (histFinset n (Function.update h a₀ (h a₀ - 1))).card else 0) *
            (∏ a, Nat.factorial (h a)) =
        h a₀ * Nat.factorial n := by
      intro a₀
      by_cases ha : 1 ≤ h a₀
      · rw [ite_eq_left_iff.mpr fun hm => absurd ha hm]
        have hsum' : (∑ a, Function.update h a₀ (h a₀ - 1) a) = n := by
          have h1 := Finset.add_sum_erase Finset.univ h (Finset.mem_univ a₀)
          have h2 := Finset.add_sum_erase Finset.univ (Function.update h a₀ (h a₀ - 1))
            (Finset.mem_univ a₀)
          have her : ∑ a ∈ Finset.univ.erase a₀, Function.update h a₀ (h a₀ - 1) a =
              ∑ a ∈ Finset.univ.erase a₀, h a :=
            Finset.sum_congr rfl fun a haa =>
              Function.update_of_ne (Finset.ne_of_mem_erase haa) _ h
          rw [Function.update_self, her] at h2
          omega
        have hprod' : ∏ a, Nat.factorial (h a) =
            h a₀ * ∏ a, Nat.factorial (Function.update h a₀ (h a₀ - 1) a) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun a => Nat.factorial (h a))
              (Finset.mem_univ a₀),
            ← Finset.mul_prod_erase Finset.univ
              (fun a => Nat.factorial (Function.update h a₀ (h a₀ - 1) a)) (Finset.mem_univ a₀)]
          have her : ∏ a ∈ Finset.univ.erase a₀,
                Nat.factorial (Function.update h a₀ (h a₀ - 1) a) =
              ∏ a ∈ Finset.univ.erase a₀, Nat.factorial (h a) :=
            Finset.prod_congr rfl fun a haa => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase haa)]
          have ha0 : h a₀ ≠ 0 := by omega
          rw [Function.update_self, her, ← mul_assoc, mul_comm (h a₀),
            ← Nat.mul_factorial_pred ha0, mul_comm (Nat.factorial (h a₀ - 1)) (h a₀)]
        rw [hprod', ← mul_assoc, mul_comm _ (h a₀), mul_assoc,
          histFinset_card_mul_prod_factorial n _ hsum']
      · rw [ite_eq_right_iff.mpr (fun hm => absurd hm ha), zero_mul]
        have hz : h a₀ = 0 := by omega
        simp [hz]
    rw [Finset.sum_congr rfl fun a₀ _ => hstep a₀, ← Finset.sum_mul, hsum, Nat.factorial_succ]

/-- Empirical probability distribution `c / n` on `α` for count function `c` summing to `n ≥ 1`. -/
@[expose] public noncomputable def empiricalPMF {α : Type*} [Fintype α]
    (n : ℕ) (hn : 1 ≤ n) (c : α → ℕ) (hsum : ∑ a, c a = n) : PMF α :=
  ⟨fun a => (((c a : ℝ) / n).toNNReal : ℝ≥0∞), by
    have hsum_nn : ∑ a : α, ((c a : ℝ) / n).toNNReal = 1 := by
      apply NNReal.coe_injective
      push_cast
      have hnn : ∀ a : α, 0 ≤ (c a : ℝ) / n := fun a => by positivity
      simp only [Real.coe_toNNReal _ (hnn _), ← Finset.sum_div, ← Nat.cast_sum, hsum]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      exact div_self hn0
    have hs := hasSum_fintype (fun a : α => (((c a : ℝ) / n).toNNReal : ℝ≥0∞))
    have hsum_enn : ∑ a : α, (((c a : ℝ) / n).toNNReal : ℝ≥0∞) = 1 := by
      have h1 : (∑ a : α, ((c a : ℝ) / n).toNNReal : ℝ≥0∞) = 1 := by
        exact_mod_cast congrArg ENNReal.ofNNReal hsum_nn
      simpa [ENNReal.coe_natCast] using h1
    exact hsum_enn ▸ hs⟩

public lemma empiricalPMF_toReal {α : Type*} [Fintype α]
    (n : ℕ) (hn : 1 ≤ n) (c : α → ℕ) (hsum : ∑ a, c a = n) (a : α) :
    ((empiricalPMF n hn c hsum) a).toReal = (c a : ℝ) / n := by
  change ((((c a : ℝ) / n).toNNReal : ℝ≥0) : ℝ≥0∞).toReal = _
  rw [ENNReal.coe_toReal]
  exact Real.coe_toNNReal _ (by positivity)

public lemma histFinset_card_ge_rpow_entropy {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (hn : 1 ≤ n) (c : α → ℕ) (hsum : ∑ a, c a = n) :
    ((2 : ℝ) ^ ((n : ℝ) * entropy (empiricalPMF n hn c hsum))) /
        ((n + 1 : ℝ) ^ Fintype.card α) ≤
      (histFinset n c).card := by
  let q := empiricalPMF n hn c hsum
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hq_real : ∀ a, (q a).toReal = (c a : ℝ) / n := empiricalPMF_toReal n hn c hsum
  have hcomp : ∀ h : α → ℕ, (∑ a, h a = n) →
      ((histFinset n h).card : ℝ) * ∏ a, (q a).toReal ^ h a ≤
        ((histFinset n c).card : ℝ) * ∏ a, (q a).toReal ^ c a := by
    intro h hhsum
    have hnat : (histFinset n h).card * ∏ a, (c a) ^ h a ≤
        (histFinset n c).card * ∏ a, (c a) ^ c a := by
      have hfac := histFinset_card_mul_prod_factorial n h hhsum
      have hfac_c := histFinset_card_mul_prod_factorial n c hsum
      have hpow : (∏ a, Nat.factorial (c a)) * ∏ a, (c a) ^ h a ≤
          (∏ a, Nat.factorial (h a)) * ∏ a, (c a) ^ c a := by
        simpa only [← Finset.prod_mul_distrib] using
          Finset.prod_le_prod fun a _ => nat_factorial_mul_pow_le (c a) (h a)
      have hHC_pos : 0 < (∏ a, Nat.factorial (h a)) * ∏ a, Nat.factorial (c a) :=
        Nat.mul_pos (Finset.prod_pos fun a _ => Nat.factorial_pos _)
          (Finset.prod_pos fun a _ => Nat.factorial_pos _)
      refine Nat.le_of_mul_le_mul_right ?_ hHC_pos
      calc ((histFinset n h).card * ∏ a, (c a) ^ h a) *
            ((∏ a, Nat.factorial (h a)) * ∏ a, Nat.factorial (c a))
          = ((histFinset n h).card * ∏ a, Nat.factorial (h a)) *
              ((∏ a, Nat.factorial (c a)) * ∏ a, (c a) ^ h a) := by ring
        _ = Nat.factorial n * ((∏ a, Nat.factorial (c a)) * ∏ a, (c a) ^ h a) := by rw [hfac]
        _ ≤ Nat.factorial n * ((∏ a, Nat.factorial (h a)) * ∏ a, (c a) ^ c a) :=
            Nat.mul_le_mul_left _ hpow
        _ = ((histFinset n c).card * ∏ a, (c a) ^ c a) *
              ((∏ a, Nat.factorial (h a)) * ∏ a, Nat.factorial (c a)) := by rw [← hfac_c]; ring
    have hprod_eq : ∀ f : α → ℕ, (∑ a, f a = n) →
        ∏ a, (q a).toReal ^ f a = (∏ a, ((c a : ℝ) ^ f a)) / (n : ℝ) ^ n := by
      intro f hfs
      simp only [hq_real, div_pow, Finset.prod_div_distrib]
      congr 1
      rw [Finset.prod_pow_eq_pow_sum, hfs]
    rw [hprod_eq h hhsum, hprod_eq c hsum, ← mul_div_assoc, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast hnat
  have hmultinom : (1 : ℝ) = ∑ x : Fin n → α, ∏ t : Fin n, (q (x t)).toReal := by
    have h1 : (∑ a : α, (q a).toReal) = 1 := by
      simp only [hq_real, ← Finset.sum_div, ← Nat.cast_sum, hsum]
      exact div_self hnpos.ne'
    calc (1 : ℝ) = (∑ a : α, (q a).toReal) ^ n := by rw [h1, one_pow]
      _ = ∏ _t : Fin n, ∑ a : α, (q a).toReal := by
          simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∑ x : Fin n → α, ∏ t : Fin n, (q (x t)).toReal := Fintype.prod_sum _
  have hgroup : (∑ x : Fin n → α, ∏ t : Fin n, (q (x t)).toReal) ≤
      ((n + 1 : ℝ) ^ Fintype.card α) *
        (((histFinset n c).card : ℝ) * ∏ a, (q a).toReal ^ c a) := by
    let histOf : (Fin n → α) → (α → Fin (n + 1)) := fun x a =>
      ⟨(Finset.univ.filter fun t => x t = a).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin n))⟩
    have hfiber : ∀ x : Fin n → α, ∏ t : Fin n, (q (x t)).toReal =
        ∏ a : α, (q a).toReal ^ (histOf x a : ℕ) := by
      intro x
      have hprod := Fintype.prod_fiberwise (fun t : Fin n => x t) (fun t => (q (x t)).toReal)
      rw [← hprod]
      refine Finset.prod_congr rfl fun a _ => ?_
      have hcongr : ∏ t : {t : Fin n // x t = a}, (q (x t.1)).toReal =
          ∏ _t : {t : Fin n // x t = a}, (q a).toReal :=
        Finset.prod_congr rfl fun t _ => by rw [t.2]
      rw [hcongr, Finset.prod_const, Finset.card_univ]
      congr 1
      change Fintype.card {t : Fin n // x t = a} = (Finset.univ.filter fun t => x t = a).card
      exact Fintype.card_subtype _
    rw [Finset.sum_congr rfl (fun x _ => hfiber x)]
    have hsum_hist : (∑ x : Fin n → α, ∏ a : α, (q a).toReal ^ (histOf x a : ℕ)) =
        ∑ h : α → Fin (n + 1), if ∑ a, (h a : ℕ) = n then
          ((histFinset n (fun a => (h a : ℕ))).card : ℝ) *
            ∏ a : α, (q a).toReal ^ (h a : ℕ) else 0 := by
      have hfw : (∑ h : α → Fin (n + 1), ∑ x ∈ Finset.univ.filter (fun x => histOf x = h),
            ∏ a : α, (q a).toReal ^ (histOf x a : ℕ)) =
          ∑ x : Fin n → α, ∏ a : α, (q a).toReal ^ (histOf x a : ℕ) :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      rw [← hfw]
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hhn : ∑ a, (h a : ℕ) = n
      · rw [ite_eq_left_iff.mpr fun hm => absurd hhn hm]
        have hfib_eq : Finset.univ.filter (fun x : Fin n → α => histOf x = h) =
            histFinset n (fun a => (h a : ℕ)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, histFinset]
          simp only [funext_iff, Fin.ext_iff, histOf]
        rw [hfib_eq]
        have hconst : ∀ x ∈ histFinset n (fun a => (h a : ℕ)),
            (∏ a : α, (q a).toReal ^ (histOf x a : ℕ)) =
              ∏ a : α, (q a).toReal ^ (h a : ℕ) := by
          intro x hx
          simp only [histFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          refine Finset.prod_congr rfl fun a _ => ?_
          change (q a).toReal ^ (Finset.univ.filter fun t => x t = a).card = _
          rw [hx a]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      · rw [ite_eq_right_iff.mpr fun hm => absurd hm hhn]
        refine Finset.sum_eq_zero fun x hx => ?_
        exfalso
        rw [Finset.mem_filter] at hx
        apply hhn
        have hpart := (Finset.card_eq_sum_card_fiberwise (f := x)
          (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset α))
          (fun _ _ => Finset.mem_univ _)).symm
        calc ∑ a : α, (h a : ℕ)
            = ∑ a : α, (histOf x a : ℕ) := by rw [← hx.2]
          _ = (Finset.univ : Finset (Fin n)).card := hpart
          _ = n := Finset.card_fin n
    rw [hsum_hist]
    calc ∑ h : α → Fin (n + 1), (if ∑ a, (h a : ℕ) = n then
            ((histFinset n (fun a => (h a : ℕ))).card : ℝ) *
              ∏ a : α, (q a).toReal ^ (h a : ℕ) else 0)
        ≤ ∑ _h : α → Fin (n + 1),
            (((histFinset n c).card : ℝ) * ∏ a, (q a).toReal ^ c a) := by
          refine Finset.sum_le_sum fun h _ => ?_
          split_ifs with hhn
          · exact hcomp (fun a => (h a : ℕ)) hhn
          · positivity
      _ = ((n + 1 : ℝ) ^ Fintype.card α) *
            (((histFinset n c).card : ℝ) * ∏ a, (q a).toReal ^ c a) := by
          simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin]
  have hpow_ent : ∏ a : α, (q a).toReal ^ c a = (2 : ℝ) ^ (-((n : ℝ) * entropy q)) := by
    have hsum_terms : (∑ a : α, (c a : ℝ) * Real.logb 2 (q a).toReal) = -((n : ℝ) * entropy q) := by
      simp only [entropy_eq_sum, Real.negMulLog, Real.logb, hq_real, Finset.sum_div, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      field_simp [hnpos.ne']
    have hprod_split : ∏ a : α, (q a).toReal ^ c a =
        ∏ a : α, (2 : ℝ) ^ ((c a : ℝ) * Real.logb 2 (q a).toReal) := by
      refine Finset.prod_congr rfl fun a _ => ?_
      by_cases hca : c a = 0
      · simp [hca]
      · have hqa : 0 < (q a).toReal := by
          rw [hq_real]
          exact div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hca)) hnpos
        calc (q a).toReal ^ c a
            = ((2 : ℝ) ^ Real.logb 2 (q a).toReal) ^ (c a : ℕ) := by
              rw [Real.rpow_logb (by norm_num) (by norm_num) hqa]
          _ = (2 : ℝ) ^ (Real.logb 2 (q a).toReal * (c a : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          _ = (2 : ℝ) ^ ((c a : ℝ) * Real.logb 2 (q a).toReal) := by rw [mul_comm]
    rw [hprod_split, ← Real.rpow_sum_of_pos (by norm_num), hsum_terms]
  rw [← hmultinom, hpow_ent] at hgroup
  rw [div_le_iff₀ (by positivity)]
  calc (2 : ℝ) ^ ((n : ℝ) * entropy q)
      = ((2 : ℝ) ^ ((n : ℝ) * entropy q)) * 1 := (mul_one _).symm
    _ ≤ ((2 : ℝ) ^ ((n : ℝ) * entropy q)) * (((n + 1 : ℝ) ^ Fintype.card α) *
          (((histFinset n c).card : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * entropy q)))) := by gcongr
    _ = ((histFinset n c).card : ℝ) * ((n + 1 : ℝ) ^ Fintype.card α) *
          ((2 : ℝ) ^ ((n : ℝ) * entropy q) * (2 : ℝ) ^ (-((n : ℝ) * entropy q))) := by ring
    _ = ((histFinset n c).card : ℝ) * ((n + 1 : ℝ) ^ Fintype.card α) := by
          rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, mul_one]

end TypeClassHelpers

section RoundingAndFibers

/-- Integer type-class counts approximating `n * P` by flooring non-pivot entries and assigning
the remainder to pivot `a₀`. -/
@[expose] public noncomputable def roundCounts {α : Type*} [Fintype α] [DecidableEq α]
    (P : PMF α) (a₀ : α) (n : ℕ) (a : α) : ℕ :=
  if a = a₀ then
    n - ∑ b ∈ Finset.univ.erase a₀, Nat.floor ((n : ℝ) * (P b).toReal)
  else
    Nat.floor ((n : ℝ) * (P a).toReal)

public lemma sum_floor_erase_le {α : Type*} [Fintype α] [DecidableEq α]
    (P : PMF α) (a₀ : α) (n : ℕ) :
    ∑ b ∈ Finset.univ.erase a₀, Nat.floor ((n : ℝ) * (P b).toReal) ≤ n := by
  have hr : ((∑ b ∈ Finset.univ.erase a₀, Nat.floor ((n : ℝ) * (P b).toReal) : ℕ) : ℝ) ≤ n := by
    push_cast
    calc ∑ b ∈ Finset.univ.erase a₀, (Nat.floor ((n : ℝ) * (P b).toReal) : ℝ)
        ≤ ∑ b ∈ Finset.univ.erase a₀, (n : ℝ) * (P b).toReal :=
          Finset.sum_le_sum fun b _ => Nat.floor_le (by positivity)
      _ ≤ ∑ b : α, (n : ℝ) * (P b).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity
      _ = (n : ℝ) * ∑ b : α, (P b).toReal := (Finset.mul_sum _ _ _).symm
      _ = n := by rw [sum_toReal P, mul_one]
  exact_mod_cast hr

public lemma sum_roundCounts {α : Type*} [Fintype α] [DecidableEq α]
    (P : PMF α) (a₀ : α) (n : ℕ) : ∑ a, roundCounts P a₀ n a = n := by
  rw [← Finset.add_sum_erase Finset.univ (roundCounts P a₀ n) (Finset.mem_univ a₀)]
  have her : ∑ a ∈ Finset.univ.erase a₀, roundCounts P a₀ n a =
      ∑ b ∈ Finset.univ.erase a₀, Nat.floor ((n : ℝ) * (P b).toReal) :=
    Finset.sum_congr rfl fun a ha => by
      simp [roundCounts, Finset.ne_of_mem_erase ha]
  have hle := sum_floor_erase_le P a₀ n
  rw [her]
  simp only [roundCounts, ite_true]
  omega

public lemma roundCounts_support {α : Type*} [Fintype α] [DecidableEq α]
    (P : PMF α) {a₀ : α} (ha₀ : a₀ ∈ P.support) (n : ℕ) {a : α}
    (ha : roundCounts P a₀ n a ≠ 0) : a ∈ P.support := by
  by_cases haa : a = a₀
  · exact haa ▸ ha₀
  · simp only [roundCounts, haa, ite_false] at ha
    intro h0
    have hfl : Nat.floor ((n : ℝ) * (P a).toReal) = 0 := by simp [h0]
    exact ha hfl

public lemma abs_roundCounts_sub_le {α : Type*} [Fintype α] [DecidableEq α]
    (P : PMF α) (a₀ : α) (n : ℕ) (hn : 1 ≤ n) (a : α) :
    |(roundCounts P a₀ n a : ℝ) / n - (P a).toReal| ≤ (Fintype.card α : ℝ) / n := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hdiff_le : |(roundCounts P a₀ n a : ℝ) - (n : ℝ) * (P a).toReal| ≤ Fintype.card α := by
    by_cases haa : a = a₀
    · subst haa
      have hle := sum_floor_erase_le P a n
      simp only [roundCounts, ite_true]
      rw [Nat.cast_sub hle]
      have hpa : (n : ℝ) * (P a).toReal =
          (n : ℝ) - ∑ b ∈ Finset.univ.erase a, (n : ℝ) * (P b).toReal := by
        have hsum1 : ∑ b : α, (n : ℝ) * (P b).toReal = n := by
          rw [← Finset.mul_sum, sum_toReal P, mul_one]
        rw [← Finset.add_sum_erase Finset.univ (fun b => (n : ℝ) * (P b).toReal)
          (Finset.mem_univ a)] at hsum1
        linarith
      rw [hpa]
      push_cast
      have hsub : ((n : ℝ) - ∑ b ∈ Finset.univ.erase a, ↑⌊↑n * (P b).toReal⌋₊) -
          ((n : ℝ) - ∑ b ∈ Finset.univ.erase a, ↑n * (P b).toReal) =
          ∑ b ∈ Finset.univ.erase a, ((n : ℝ) * (P b).toReal - ↑⌊↑n * (P b).toReal⌋₊) := by
        have hdiff : ((n : ℝ) - ∑ b ∈ Finset.univ.erase a, (⌊↑n * (P b).toReal⌋₊ : ℝ)) -
            ((n : ℝ) - ∑ b ∈ Finset.univ.erase a, ↑n * (P b).toReal) =
            (∑ b ∈ Finset.univ.erase a, ↑n * (P b).toReal) -
              ∑ b ∈ Finset.univ.erase a, (⌊↑n * (P b).toReal⌋₊ : ℝ) := by ring
        rw [hdiff, ← Finset.sum_sub_distrib]
      rw [hsub, abs_of_nonneg]
      · calc ∑ b ∈ Finset.univ.erase a, ((n : ℝ) * (P b).toReal - ↑⌊↑n * (P b).toReal⌋₊)
            ≤ ∑ _b ∈ Finset.univ.erase a, (1 : ℝ) := by
              refine Finset.sum_le_sum fun b _ => ?_
              linarith [Nat.lt_floor_add_one ((n : ℝ) * (P b).toReal)]
          _ ≤ (Finset.univ : Finset α).card := by
              simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
              exact_mod_cast (Finset.card_erase_le : (Finset.univ.erase a).card ≤ _)
      · refine Finset.sum_nonneg fun b _ => ?_
        linarith [Nat.floor_le (by positivity : 0 ≤ (n : ℝ) * (P b).toReal)]
    · simp only [roundCounts, haa, ite_false]
      have h1 : (Nat.floor ((n : ℝ) * (P a).toReal) : ℝ) ≤ (n : ℝ) * (P a).toReal :=
        Nat.floor_le (by positivity)
      have h2 : (n : ℝ) * (P a).toReal < (Nat.floor ((n : ℝ) * (P a).toReal) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have habs : |(Nat.floor ((n : ℝ) * (P a).toReal) : ℝ) - (n : ℝ) * (P a).toReal| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hcard : (1 : ℝ) ≤ Fintype.card α := by
        exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
      exact habs.trans hcard
  calc |(roundCounts P a₀ n a : ℝ) / n - (P a).toReal|
      = |((roundCounts P a₀ n a : ℝ) - (n : ℝ) * (P a).toReal) / n| := by
        congr 1; field_simp
    _ = |(roundCounts P a₀ n a : ℝ) - (n : ℝ) * (P a).toReal| / n := by
        rw [abs_div, abs_of_pos hnpos]
    _ ≤ (Fintype.card α : ℝ) / n := div_le_div_of_nonneg_right hdiff_le hnpos.le

public lemma tendsto_empirical_marginal_entropy {I : Fin 3 → Type*} [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] (P : PMF (∀ i : Fin 3, I i))
    (a₀ : ∀ i : Fin 3, I i) (i : Fin 3) :
    Tendsto (fun n => entropy
        ((empiricalPMF (n + 1) (Nat.succ_pos n) (roundCounts P a₀ (n + 1))
          (sum_roundCounts P a₀ (n + 1))).map (· i)))
      atTop (𝓝 (entropy (P.map (· i)))) := by
  let q := fun n => empiricalPMF (n + 1) (Nat.succ_pos n) (roundCounts P a₀ (n + 1))
    (sum_roundCounts P a₀ (n + 1))
  have hpt : ∀ a : ∀ j : Fin 3, I j,
      Tendsto (fun n => (q n a).toReal) atTop (𝓝 (P a).toReal) := by
    intro a
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero (g := fun n : ℕ => (Fintype.card (∀ j : Fin 3, I j) : ℝ) / ((n : ℝ) + 1))
      (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · rw [Real.norm_eq_abs, empiricalPMF_toReal]
      simpa only [Nat.cast_add, Nat.cast_one] using
        abs_roundCounts_sub_le P a₀ (n + 1) (Nat.succ_pos n) a
    · exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hmarg : ∀ b : I i,
      Tendsto (fun n => ((q n).map (· i) b).toReal) atTop (𝓝 ((P.map (· i) b).toReal)) := by
    intro b
    have hsum_eq : ∀ p : PMF (∀ j : Fin 3, I j),
        (p.map (· i) b).toReal = ∑ a ∈ Finset.univ.filter (fun a => a i = b), (p a).toReal := by
      intro p
      have hsum_flt : p.map (· i) b =
          ∑ a ∈ Finset.univ.filter (fun a : ∀ j : Fin 3, I j => a i = b), p a := by
        rw [PMF.map_apply,
          tsum_eq_sum (s := Finset.univ) (fun a ha => (ha (Finset.mem_univ a)).elim)]
        symm
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hab : a i = b
        · simp [hab]
        · simp [hab, Ne.symm hab]
      rw [hsum_flt, ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a)]
    simp_rw [hsum_eq]
    exact tendsto_finsetSum _ fun a _ => hpt a
  simp only [entropy_eq_sum]
  refine (tendsto_finsetSum _ fun b _ => ?_).div_const _
  exact Real.continuous_negMulLog.continuousAt.tendsto.comp (hmarg b)

public lemma exists_permutation_of_same_hist {α : Type*} [Finite α] [DecidableEq α] {n : ℕ}
    {y₁ y₂ : Fin n → α} (h : ∀ b, (Finset.univ.filter fun t => y₁ t = b).card =
      (Finset.univ.filter fun t => y₂ t = b).card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ t, y₁ (σ t) = y₂ t := by
  let _ := Fintype.ofFinite α
  have heq_card : ∀ b : α, Fintype.card {t : Fin n // y₁ t = b} =
      Fintype.card {t : Fin n // y₂ t = b} := by
    intro b
    simpa [Fintype.card_subtype] using h b
  let e : (Σ b : α, {t : Fin n // y₂ t = b}) ≃ (Σ b : α, {t : Fin n // y₁ t = b}) :=
    Equiv.sigmaCongrRight fun b => (Fintype.equivOfCardEq (heq_card b)).symm
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sigmaFiberEquiv y₂).symm.trans (e.trans (Equiv.sigmaFiberEquiv y₁))
  refine ⟨σ, fun t => ?_⟩
  change y₁ ((Equiv.sigmaFiberEquiv y₁) (e ⟨y₂ t, ⟨t, rfl⟩⟩)) = y₂ t
  set z := e ⟨y₂ t, ⟨t, rfl⟩⟩
  have hz1 : z.1 = y₂ t := rfl
  have hz2 : y₁ ((Equiv.sigmaFiberEquiv y₁) z) = z.1 := by
    cases z with
    | mk b p => exact p.2
  exact hz2.trans hz1

public lemma perm_histFinset_mem {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    {h : α → ℕ} {y : Fin n → α} (hy : y ∈ histFinset n h) (σ : Equiv.Perm (Fin n)) :
    (fun t => y (σ t)) ∈ histFinset n h := by
  simp only [histFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  intro a
  rw [← hy a]
  refine Finset.card_bij (fun t _ => σ t) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ht
  · intro t₁ _ t₂ _ hσ
    exact σ.injective hσ
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨σ.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply s⟩
    simpa using hs

end RoundingAndFibers

end Papers.lipics_itcs_2022_48
