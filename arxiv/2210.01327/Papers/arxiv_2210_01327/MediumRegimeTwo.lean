/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work): Deepak Bal, Alan Frieze, and Paweł Prałat,
"Rainbow spanning trees in randomly coloured $G_{k-out}$", arXiv:2210.01327 (v2),
https://arxiv.org/abs/2210.01327. Copyright © 2022 Deepak Bal, Alan Frieze, and Paweł Prałat.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). This Lean 4 formalization is an
AI-generated adaptation with modifications of the original preprint, provided without warranties
(CC BY 4.0 Section 5) and without endorsement by the authors.
-/

public import Papers.arxiv_2210_01327.Defs
public import Papers.arxiv_2210_01327.BadColorEvents
public import Papers.arxiv_2210_01327.ExpansionSmall

import Papers.arxiv_2210_01327.CyclesAndStructure
import Papers.arxiv_2210_01327.GammaTwo
import Papers.arxiv_2210_01327.OutGraphProb
import Papers.arxiv_2210_01327.SmallBadColors
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Medium Bad-Colour Regime for $k = 2$ via $\Gamma_2$ and $V_2$ Avoidance

Formalizes Section 3.2 of Deepak Bal, Alan Frieze, and Paweł Prałat, *Rainbow spanning trees in
randomly coloured $G_{k-out}$* (`arXiv:2210.01327v2`), showing via $\Gamma_2$ configuration counts
and $V_2$ subset-avoidance bounds that for $k = 2$ and $q \in \{n - 1, n\}$, w.h.p. no minimal bad
colour event $\mathcal{A}_\ell \setminus \mathcal{A}_{\ell - 1}$ occurs in the medium regime
$\lfloor n / 20 \rfloor + 1 \le \ell \le n - m_0(n, 2)$ (`medium_regime_two_tendsto_zero`,
`not_mem_badColorEvent_medium_two_whp`).

## Source correspondence

- `Rkout.tex` (Section 3.2, lines 450–483).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Graph

namespace Papers.arxiv_2210_01327

open Graph
open scoped Papers.arxiv_2210_01327

section MediumRegimeTwo

private lemma log_growth_bounds {n : ℕ} (hn : 100 ≤ n) (hL : 10 ≤ Real.log (Real.log (n : ℝ))) :
    let G := Real.log (n : ℝ); let X := (n : ℝ) * Real.log G / G
    0 < (n : ℝ) ∧ 0 < G ∧ 50 ≤ G ∧ 400 ≤ (n : ℝ) / G ∧ 4000 ≤ X ∧ G ^ 2 ≤ X ∧
      5001 * X - 1 < (mZero n 2 : ℝ) := by
  intro G X; have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hG_pos : 0 < G := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hG50 : 50 ≤ G := by
    have hsq := Real.pow_div_factorial_le_exp (x := Real.log G) (by linarith) 2
    rw [Real.exp_log hG_pos] at hsq; norm_num [Nat.factorial] at hsq; nlinarith
  have hG3 : G ^ 3 / 6 ≤ (n : ℝ) := by
    have h3 := Real.pow_div_factorial_le_exp (x := G) hG_pos.le 3
    rw [Real.exp_log hn_pos] at h3; norm_num [Nat.factorial] at h3; linarith
  have hnG : 400 ≤ (n : ℝ) / G := by rw [le_div_iff₀ hG_pos]; nlinarith [sq_nonneg (G - 50)]
  have hX4000 : 4000 ≤ X := by
    dsimp [X]; linarith [show (n : ℝ) * Real.log G / G = ((n : ℝ) / G) * Real.log G by ring,
      show (4000 : ℝ) ≤ ((n : ℝ) / G) * Real.log G by nlinarith]
  have hG2 : G ^ 2 ≤ X := by dsimp [X]; rw [le_div_iff₀ hG_pos]; nlinarith
  have hm_raw : 10002 * (n : ℝ) * Real.log G / ((2 : ℝ) * G) < (mZero n 2 : ℝ) + 1 := by
    rw [mZero_def]; exact Nat.lt_floor_add_one _
  have hm_gt : 5001 * X - 1 < (mZero n 2 : ℝ) := by
    dsimp [X]; linarith [show 10002 * (n : ℝ) * Real.log G / ((2 : ℝ) * G) =
      5001 * ((n : ℝ) * Real.log G / G) by ring]
  exact ⟨hn_pos, hG_pos, hG50, hnG, hX4000, hG2, hm_gt⟩

private def rightEdges {n : ℕ} (ρ : Equiv.Perm (Fin n × Fin 2)) (I' : Finset (Fin n)) :
    Finset (Fin n × Fin 2) := univ.filter fun e ↦ (ρ e).1 ∈ I'
private abbrev isTauInv {n : ℕ} (ρ : Equiv.Perm (Fin n × Fin 2)) (S' : Finset (Fin n × Fin 2)) :
    Prop := ∀ e : Fin n × Fin 2, toFPFI ρ e ∈ S' ↔ e ∈ S'
private lemma isTauInv_rightEdges {n : ℕ} (ρ : Equiv.Perm (Fin n × Fin 2)) (I' : Finset (Fin n)) :
    isTauInv ρ (rightEdges ρ I') := fun e ↦ by simp [rightEdges, toFPFI_apply, flipLeft_apply]
private lemma card_rightEdges {n : ℕ} (ρ : Equiv.Perm (Fin n × Fin 2)) (I' : Finset (Fin n)) :
    (rightEdges ρ I').card = 2 * I'.card := by
  rw [card_bij (s := rightEdges ρ I') (t := I' ×ˢ (univ : Finset (Fin 2))) (fun e _ ↦ ρ e)
    (fun e he ↦ mem_product.mpr ⟨(mem_filter.mp he).2, mem_univ _⟩) (fun _ _ _ _ h ↦ ρ.injective h)
    (fun p hp ↦ ⟨ρ.symm p, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_product.mp hp).1⟩,
      by simp⟩), card_product, card_univ, Fintype.card_fin, mul_comm]

private def tokenToRightStubEq (n : ℕ) (hn : 1 ≤ n) : Fin (2 * n) ≃ Fin n × Fin 2 where
  toFun i := (⟨i.1 % n, Nat.mod_lt _ hn⟩, ⟨i.1 / n, Nat.div_lt_of_lt_mul (by omega)⟩)
  invFun p := ⟨p.2.1 * n + p.1.1, by have := Nat.mul_le_mul_right n (by omega : p.2.1 ≤ 1); omega⟩
  left_inv i := Fin.ext (Nat.div_add_mod' i.1 n)
  right_inv p := Prod.ext
    (Fin.ext ((Nat.mul_add_mod' p.2.1 n p.1.1).trans (Nat.mod_eq_of_lt p.1.2)))
    (Fin.ext (by change (p.2.1 * n + p.1.1) / n = p.2.1
                 rw [mul_comm p.2.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt p.1.2, add_zero]))
private def gamma2EquivEq (n : ℕ) (hn : 1 ≤ n) : ColorAssign n 2 ≃ Equiv.Perm (Fin n × Fin 2) where
  toFun π := π.symm.trans (tokenToRightStubEq n hn)
  invFun ρ := (tokenToRightStubEq n hn).trans ρ.symm
  left_inv _ := Equiv.ext fun _ ↦ by simp
  right_inv _ := Equiv.ext fun _ ↦ by simp

private lemma exists_gamma2_routing {n q : ℕ} (hn : 4 ≤ n) (hq : 0 < q) (hq_c : q = n - 1 ∨ q = n) :
    ∃ φ : ColorAssign n 2 ≃ Equiv.Perm (Fin n × Fin 2),
      (colorAssignProb n 2).map φ = bipartite2RegProb n ∧
      ∀ (π : ColorAssign n 2) (I : Finset (Fin q)), ∃ I' : Finset (Fin n), I'.card = I.card ∧
        ∀ e ∈ rightEdges (φ π) I', equitableColor (2 * n) q hq (π.symm e) ∈ I := by
  rcases hq_c with hq_eq | hq_eq <;> subst q
  · refine ⟨gamma2Equiv n hn, map_gamma2Equiv_colorAssignProb n hn, fun π I ↦ ?_⟩
    let emb : Fin (n - 1) ↪ Fin n := ⟨fun c ↦ ⟨c.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    refine ⟨I.map emb, card_map emb, fun e he ↦ ?_⟩
    obtain ⟨c, hcI, hce⟩ := mem_map.mp (mem_filter.mp he).2
    have hv : ((gamma2Equiv n hn π) e).1.1 = c.1 := (congrArg Fin.val hce).symm
    have heq := (gamma2Equiv_color_eq n hn π).1 e (by omega)
    have hfin : equitableColor (2 * n) (n - 1) hq (π.symm e) = c := Fin.ext (by
      rw [equitableColor_val, ← equitableColor_val (2 * n) (n - 1) (by omega), ← heq, hv])
    rwa [hfin]
  · have hn1 : 1 ≤ n := by omega
    refine ⟨gamma2EquivEq n hn1, ?_, fun π I ↦ ⟨I, rfl, fun e he ↦ ?_⟩⟩
    · rw [colorAssignProb_def, bipartite2RegProb_def]
      exact (gamma2EquivEq n hn1).map_uniformOn_univ
    · have hfin : equitableColor (2 * n) n hq (π.symm e) = (gamma2EquivEq n hn1 π e).1 :=
        Fin.ext rfl
      rw [hfin]; exact (mem_filter.mp he).2

private def leftBoundary (n : ℕ) (S' : Finset (Fin n × Fin 2)) : Finset (Fin n × Fin 2) :=
  S'.filter fun e ↦ flipLeft n e ∉ S'
private def leftDeg {n : ℕ} (S' : Finset (Fin n × Fin 2)) (v : Fin n) : ℕ :=
  (univ.filter fun j : Fin 2 ↦ (v, j) ∈ S').card
private def vZero {n : ℕ} (S' : Finset (Fin n × Fin 2)) : Finset (Fin n) :=
  univ.filter fun v ↦ 1 ≤ leftDeg S' v
private def vOne {n : ℕ} (S' : Finset (Fin n × Fin 2)) : Finset (Fin n) := univ \ vZero S'
private lemma mem_vZero_iff {n : ℕ} (S' : Finset (Fin n × Fin 2)) (v : Fin n) :
    v ∈ vZero S' ↔ ∃ j : Fin 2, (v, j) ∈ S' := by
  simp only [vZero, leftDeg, mem_filter, mem_univ, true_and, one_le_card]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, (mem_filter.mp hj).2⟩,
    fun ⟨j, hj⟩ ↦ ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩⟩
private lemma card_prod_fin2_eq_sum {n : ℕ} (T : Finset (Fin n × Fin 2)) :
    T.card = ∑ v : Fin n, (univ.filter fun j : Fin 2 ↦ (v, j) ∈ T).card := by
  conv_lhs => rw [show T = univ.filter (· ∈ T) from by ext e; simp]
  rw [card_filter, Fintype.sum_prod_type]; exact sum_congr rfl fun v _ ↦ (card_filter _ _).symm
private lemma leftBoundary_fiber_le_one {n : ℕ} (S' : Finset (Fin n × Fin 2)) (v : Fin n) :
    (univ.filter fun j : Fin 2 ↦ (v, j) ∈ leftBoundary n S').card ≤ 1 := by
  rw [card_filter, Fin.sum_univ_two]; simp only [leftBoundary, mem_filter,
    show flipLeft n (v, 0) = (v, 1) from rfl, show flipLeft n (v, 1) = (v, 0) from rfl]
  by_cases h0 : (v, (0 : Fin 2)) ∈ S' <;> by_cases h1 : (v, (1 : Fin 2)) ∈ S' <;> simp [h0, h1]

private lemma leftDeg_and_boundary_identities {n ℓ : ℕ} {S' : Finset (Fin n × Fin 2)}
    (hcard : S'.card = 2 * ℓ) :
    (leftBoundary n S').card = 2 * ((leftBoundary n S').card / 2) ∧
      (vZero S').card = ℓ + (leftBoundary n S').card / 2 ∧
      (vOne S').card = n - ℓ - (leftBoundary n S').card / 2 ∧
      ℓ + (leftBoundary n S').card / 2 ≤ n := by
  let d1 (v : Fin n) : ℕ := if leftDeg S' v = 1 then 1 else 0
  let d2 (v : Fin n) : ℕ := if leftDeg S' v = 2 then 1 else 0
  have hpt (v : Fin n) : (univ.filter fun j : Fin 2 ↦ (v, j) ∈ leftBoundary n S').card = d1 v ∧
      leftDeg S' v = d1 v + 2 * d2 v ∧ (if 1 ≤ leftDeg S' v then 1 else 0) = d1 v + d2 v := by
    dsimp only [d1, d2, leftDeg]; simp only [card_filter, Fin.sum_univ_two, leftBoundary,
      mem_filter, show flipLeft n (v, 0) = (v, 1) from rfl,
      show flipLeft n (v, 1) = (v, 0) from rfl]
    by_cases h0 : (v, (0 : Fin 2)) ∈ S' <;> by_cases h1 : (v, (1 : Fin 2)) ∈ S' <;> simp [h0, h1]
  have hb : (leftBoundary n S').card = ∑ v : Fin n, d1 v :=
    (card_prod_fin2_eq_sum (leftBoundary n S')).trans (sum_congr rfl fun v _ ↦ (hpt v).1)
  have hS : S'.card = (∑ v : Fin n, d1 v) + 2 * (∑ v : Fin n, d2 v) := by
    rw [card_prod_fin2_eq_sum S', mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ ↦ (hpt v).2.1
  have hv0 : (vZero S').card = (∑ v : Fin n, d1 v) + (∑ v : Fin n, d2 v) := by
    rw [vZero, card_filter, ← sum_add_distrib]; exact sum_congr rfl fun v _ ↦ (hpt v).2.2
  have hv0_le : (vZero S').card ≤ n := by simpa [Fintype.card_fin] using (vZero S').card_le_univ
  have hv1 : (vOne S').card = n - (vZero S').card := by
    rw [vOne, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  omega

private lemma card_validBoundary_le (n m : ℕ) :
    ((univ : Finset (Finset (Fin n × Fin 2))).filter fun B ↦
      B.card = m ∧ ∀ v : Fin n, (univ.filter fun j : Fin 2 ↦ (v, j) ∈ B).card ≤ 1).card ≤
      n.choose m * 2 ^ m := by classical
  let VB := (univ : Finset (Finset (Fin n × Fin 2))).filter fun B ↦
    B.card = m ∧ ∀ v : Fin n, (univ.filter fun j : Fin 2 ↦ (v, j) ∈ B).card ≤ 1
  have hinj_fst {B : Finset (Fin n × Fin 2)} (hB : B ∈ VB) :
      (B : Set (Fin n × Fin 2)).InjOn Prod.fst := fun e₁ he₁ e₂ he₂ hfst ↦
    Prod.ext hfst (card_le_one.mp ((mem_filter.mp hB).2.2 e₁.1) e₁.2
      (mem_filter.mpr ⟨mem_univ _, he₁⟩) e₂.2 (mem_filter.mpr ⟨mem_univ _, hfst ▸ he₂⟩))
  rw [card_eq_sum_card_fiberwise (t := (univ : Finset (Fin n)).powersetCard m) fun B hB ↦
    mem_powersetCard.mpr ⟨subset_univ _,
      (card_image_of_injOn (hinj_fst hB)).trans (mem_filter.mp hB).2.1⟩]
  refine (sum_le_sum (g := fun _ ↦ 2 ^ m) fun A hA ↦ ?_).trans_eq
    (by rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul])
  let Fib := VB.filter fun B ↦ B.image Prod.fst = A
  let g (B : ↥Fib) : ↥A → Bool := fun v ↦ decide ((v.1, (1 : Fin 2)) ∈ B.1)
  have hsub {B₁ B₂ : ↥Fib} (hg : g B₁ = g B₂) : B₁.1 ⊆ B₂.1 := fun ⟨v, j⟩ h1 ↦ by
    have hvA : v ∈ A := (mem_filter.mp B₁.2).2 ▸ mem_image_of_mem Prod.fst h1
    obtain ⟨⟨w, j'⟩, h2, hw⟩ := mem_image.mp ((mem_filter.mp B₂.2).2.symm ▸ hvA)
    dsimp at hw; subst w
    have hbit : ((v, (1 : Fin 2)) ∈ B₁.1) ↔ ((v, (1 : Fin 2)) ∈ B₂.1) := by
      simpa [g] using congrFun hg ⟨v, hvA⟩
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;>
      rcases (by fin_cases j' <;> simp : j' = 0 ∨ j' = 1) with rfl | rfl
    · exact h2
    · cases hinj_fst (mem_filter.mp B₁.2).1 h1 (hbit.mpr h2) rfl
    · exact hbit.mp h1
    · exact h2
  have hle : Fib.card ≤ Fintype.card (↥A → Bool) := by
    rw [← Fintype.card_coe]; exact Fintype.card_le_of_injective g fun B₁ B₂ hg ↦
      Subtype.ext (Subset.antisymm (hsub hg) (hsub hg.symm))
  simpa [Fintype.card_coe, (mem_powersetCard.mp hA).2] using hle

private lemma eq_of_isTauInv_of_leftBoundary_eq {n : ℕ} (ρ : Equiv.Perm (Fin n × Fin 2))
    {S₁ S₂ : Finset (Fin n × Fin 2)} (hτ₁ : isTauInv ρ S₁) (hτ₂ : isTauInv ρ S₂)
    (hb : leftBoundary n S₁ = leftBoundary n S₂)
    (horb : ∀ C : Quotient (orbitSetoid (flipLeft n) (toFPFI ρ)),
      (Quotient.out C ∈ S₁) ↔ (Quotient.out C ∈ S₂)) : S₁ = S₂ := by
  let f : Fin n × Fin 2 → Bool := fun x ↦ bne (decide (x ∈ S₁)) (decide (x ∈ S₂))
  have hf_α (x : Fin n × Fin 2) : f (flipLeft n x) = f x := by
    have hbx : x ∈ leftBoundary n S₁ ↔ x ∈ leftBoundary n S₂ := by rw [hb]
    have hbf : flipLeft n x ∈ leftBoundary n S₁ ↔ flipLeft n x ∈ leftBoundary n S₂ := by rw [hb]
    simp only [leftBoundary, mem_filter, (flipLeft n).apply_apply] at hbx hbf
    by_cases a1 : x ∈ S₁ <;> by_cases a2 : flipLeft n x ∈ S₁ <;>
      by_cases b1 : x ∈ S₂ <;> by_cases b2 : flipLeft n x ∈ S₂ <;> simp_all [f]
  have hf_τ (x : Fin n × Fin 2) : f (toFPFI ρ x) = f x := by simp only [f, hτ₁ x, hτ₂ x]
  have hf_rel {x y : Fin n × Fin 2} (h : (orbitSetoid (flipLeft n) (toFPFI ρ)).r x y) :
      f x = f y := by
    rw [orbitSetoid_r] at h; induction h with
    | rel _ _ hab => rcases hab with rfl | rfl <;> [exact (hf_α _).symm; exact (hf_τ _).symm]
    | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
  ext e; let C : Quotient (orbitSetoid (flipLeft n) (toFPFI ρ)) := Quotient.mk _ e
  simpa [f] using (hf_rel (Quotient.exact (Quotient.out_eq C))).symm.trans
    (by simpa [f] using horb C : f (Quotient.out C) = false)

private lemma card_tauInv_boundary_eq_le {n : ℕ} (ρ : Equiv.Perm (Fin n × Fin 2)) (s : ℕ) :
    ((univ : Finset (Finset (Fin n × Fin 2))).filter fun S' ↦
      isTauInv ρ S' ∧ (leftBoundary n S').card = 2 * s).card ≤
      n.choose (2 * s) * 2 ^ (2 * s) * 2 ^ (bipartite2RegGraph ρ).componentCount := by classical
  let Orbs := Quotient (orbitSetoid (flipLeft n) (toFPFI ρ))
  have _ : Fintype Orbs := Fintype.ofFinite Orbs
  let VB := (univ : Finset (Finset (Fin n × Fin 2))).filter fun B ↦
    B.card = 2 * s ∧ ∀ v : Fin n, (univ.filter fun j : Fin 2 ↦ (v, j) ∈ B).card ≤ 1
  let Src := (univ : Finset (Finset (Fin n × Fin 2))).filter fun S' ↦
    isTauInv ρ S' ∧ (leftBoundary n S').card = 2 * s
  let Φ (S' : ↥Src) : ↥VB × (Orbs → Bool) := (⟨leftBoundary n S'.1, mem_filter.mpr
    ⟨mem_univ _, (mem_filter.mp S'.2).2.2, leftBoundary_fiber_le_one S'.1⟩⟩,
    fun C ↦ decide (Quotient.out C ∈ S'.1))
  have hle : Src.card ≤ Fintype.card (↥VB × (Orbs → Bool)) := by
    rw [← Fintype.card_coe]; exact Fintype.card_le_of_injective Φ fun S₁ S₂ hΦ ↦ Subtype.ext <|
      eq_of_isTauInv_of_leftBoundary_eq ρ (mem_filter.mp S₁.2).2.1 (mem_filter.mp S₂.2).2.1
        (congrArg (fun p ↦ p.1.1) hΦ) (fun C ↦ by simpa [Φ] using congrFun (congrArg Prod.snd hΦ) C)
  have horb : Fintype.card Orbs = (bipartite2RegGraph ρ).componentCount := by
    rw [componentCount_bipartite2RegGraph, orbitCount_def, Nat.card_eq_fintype_card]
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, horb] at hle
  exact hle.trans (Nat.mul_le_mul_right _ (card_validBoundary_le n (2 * s)))

private lemma card_validConfigs_le {n : ℕ} (hn : 100 ≤ n)
    (hL : 10 ≤ Real.log (Real.log (n : ℝ))) (ρ : Equiv.Perm (Fin n × Fin 2))
    (hcomp : ((bipartite2RegGraph ρ).componentCount : ℝ) ≤ (Real.log (n : ℝ)) ^ 2) :
    (((univ : Finset (Finset (Fin n × Fin 2))).filter fun S' ↦ isTauInv ρ S' ∧
      ∃ s ≤ Nat.floor (5 * (n : ℝ) / Real.log (n : ℝ)), (leftBoundary n S').card = 2 * s).card : ℝ)
      ≤ Real.exp (15 * (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by classical
  obtain ⟨hn_pos, hG_pos, hG_ge50, hnG_ge, -, hG2_le, -⟩ := log_growth_bounds hn hL
  let G := Real.log (n : ℝ); let L := Real.log G; let X := (n : ℝ) * L / G
  let sMax := Nat.floor (5 * (n : ℝ) / G); let R := (bipartite2RegGraph ρ).componentCount
  let AllS := (univ : Finset (Finset (Fin n × Fin 2))).filter fun S' ↦
    isTauInv ρ S' ∧ ∃ s ≤ sMax, (leftBoundary n S').card = 2 * s
  have hsMax_le : (sMax : ℝ) ≤ 5 * (n : ℝ) / G := Nat.floor_le (by positivity)
  have hsMax_ge : 4 * (n : ℝ) / G ≤ (sMax : ℝ) := by
    linarith [Nat.lt_floor_add_one (5 * (n : ℝ) / G),
      show 5 * (n : ℝ) / G - 4 * (n : ℝ) / G = (n : ℝ) / G by ring]
  have hsMax_pos : 1 ≤ sMax := by exact_mod_cast (show (1 : ℝ) ≤ (sMax : ℝ) by
    linarith [show 4 * (n : ℝ) / G = 4 * ((n : ℝ) / G) by ring])
  have h4sMax_le_n : 2 * (2 * sMax) ≤ n := by
    have h1 := mul_le_mul_of_nonneg_right hsMax_le hG_pos.le
    rw [div_mul_cancel₀ _ hG_pos.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_right (by linarith : (20 : ℝ) ≤ G) hn_pos.le
    exact_mod_cast (show ((2 * (2 * sMax) : ℕ) : ℝ) ≤ (n : ℝ) by push_cast; nlinarith)
  let F (s : ℕ) := (univ : Finset (Finset (Fin n × Fin 2))).filter fun S' ↦
    isTauInv ρ S' ∧ (leftBoundary n S').card = 2 * s
  have hsub : AllS ⊆ (range (sMax + 1)).biUnion F := fun S' hS' ↦ by
    obtain ⟨h1, s, hs, h2⟩ := (mem_filter.mp hS').2
    exact mem_biUnion.mpr ⟨s, mem_range.mpr (by omega), mem_filter.mpr ⟨mem_univ _, h1, h2⟩⟩
  have hcard_nat : AllS.card ≤ (sMax + 1) * (n.choose (2 * sMax) * 2 ^ (2 * sMax) * 2 ^ R) :=
    calc AllS.card ≤ ((range (sMax + 1)).biUnion F).card := card_le_card hsub
      _ ≤ ∑ s ∈ range (sMax + 1), (F s).card := card_biUnion_le
      _ ≤ ∑ _s ∈ range (sMax + 1), (n.choose (2 * sMax) * 2 ^ (2 * sMax) * 2 ^ R) :=
          sum_le_sum fun s hs ↦ (card_tauInv_boundary_eq_le ρ s).trans <| Nat.mul_le_mul_right _
            (Nat.mul_le_mul (nat_choose_mono_le_half (M := 2 * sMax)
              (by have := mem_range.mp hs; omega) h4sMax_le_n)
              (Nat.pow_le_pow_right (by decide : 0 < 2) (by have := mem_range.mp hs; omega)))
      _ = (sMax + 1) * (n.choose (2 * sMax) * 2 ^ (2 * sMax) * 2 ^ R) := by
          rw [sum_const, card_range, smul_eq_mul]
  have hcard_sum : (AllS.card : ℝ) ≤ ((sMax + 1 : ℕ) : ℝ) *
      ((n.choose (2 * sMax) : ℝ) * (2 : ℝ) ^ (2 * sMax) * (2 : ℝ) ^ R) := by
    exact_mod_cast hcard_nat
  have hch : (n.choose (2 * sMax) : ℝ) * (2 : ℝ) ^ (2 * sMax) ≤ Real.exp (10 * X) := by
    have hs_pos : (0 : ℝ) < (sMax : ℝ) := by exact_mod_cast hsMax_pos
    have hbase : Real.exp 1 * (n : ℝ) / (sMax : ℝ) ≤ G := by
      rw [div_le_iff₀ hs_pos]; nlinarith [(div_le_iff₀ hG_pos).mp hsMax_ge, Real.exp_one_lt_d9]
    calc (n.choose (2 * sMax) : ℝ) * (2 : ℝ) ^ (2 * sMax)
        ≤ (Real.exp 1 * (n : ℝ) / ((2 * sMax : ℕ) : ℝ)) ^ (2 * sMax) * (2 : ℝ) ^ (2 * sMax) := by
          gcongr; exact nat_choose_le_exp_pow n (2 * sMax) (by omega)
      _ = (Real.exp 1 * (n : ℝ) / (sMax : ℝ)) ^ (2 * sMax) := by
          rw [← mul_pow]; congr 1; push_cast; field_simp [hs_pos.ne']
      _ ≤ G ^ (2 * sMax) := pow_le_pow_left₀ (by positivity) hbase _
      _ = Real.exp (((2 * sMax : ℕ) : ℝ) * L) := by
          rw [show G = Real.exp L from (Real.exp_log hG_pos).symm, ← Real.exp_nat_mul, mul_comm]
      _ ≤ Real.exp (10 * X) := Real.exp_le_exp.mpr <| by
          push_cast; dsimp [X]; linarith [mul_le_mul_of_nonneg_right hsMax_le (by linarith : 0 ≤ L),
            show 2 * (5 * (n : ℝ) / G * L) = 10 * ((n : ℝ) * L / G) by ring]
  have hs1_le : ((sMax + 1 : ℕ) : ℝ) ≤ Real.exp (G ^ 2) := by
    have hn100r : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h5 : 5 * (n : ℝ) / G ≤ (n : ℝ) / 10 := by
      rw [div_le_div_iff₀ hG_pos (by norm_num)]; nlinarith
    calc ((sMax + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
      _ = Real.exp G := (Real.exp_log hn_pos).symm
      _ ≤ Real.exp (G ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
  have h2R_le : (2 : ℝ) ^ R ≤ Real.exp (G ^ 2) := calc
    (2 : ℝ) ^ R ≤ (Real.exp 1) ^ R :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 : ℝ)]) R
    _ = Real.exp (R : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ Real.exp (G ^ 2) := Real.exp_le_exp.mpr hcomp
  calc (AllS.card : ℝ) ≤ ((sMax + 1 : ℕ) : ℝ) *
          ((n.choose (2 * sMax) : ℝ) * (2 : ℝ) ^ (2 * sMax) * (2 : ℝ) ^ R) := hcard_sum
    _ ≤ Real.exp (G ^ 2) * (Real.exp (10 * X) * Real.exp (G ^ 2)) := by gcongr
    _ = Real.exp (10 * X + 2 * G ^ 2) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (15 * (n : ℝ) * L / G) := Real.exp_le_exp.mpr <| by
        have : 0 ≤ X := by positivity
        linarith [show 15 * (n : ℝ) * L / G = 15 * X by dsimp [X]; ring]

private def vTwo {n : ℕ} (f : OutInjChoice n 2) (S' : Finset (Fin n × Fin 2)) : Finset (Fin n) :=
  (vOne S').filter fun w ↦ ∃ e ∈ S', (f e.1 e.2).1 = w

private lemma card_filter_fin2_avoid_le {n : ℕ} (hn : 3 ≤ n) (v : Fin n) (U : Finset (Fin n))
    (A : Finset (Fin 2)) (hvU : A.Nonempty → v ∉ U) :
    ((univ.filter fun g : Fin 2 ↪ {u : Fin n // u ≠ v} ↦ ∀ j ∈ A, (g j).1 ∉ U).card : ℝ) /
      (((n - 1).descFactorial 2 : ℕ) : ℝ) ≤ Real.exp (- (A.card : ℝ) * (U.card : ℝ) / (n : ℝ)) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp only [notMem_empty, IsEmpty.forall_iff, implies_true, filter_true, card_univ,
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, card_empty, Nat.cast_zero, neg_zero, zero_mul, zero_div,
      Real.exp_zero]
    exact (div_self (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne')).le
  have hvU' := hvU hAne; let β := {u : Fin n // u ≠ v}
  have hcard_β : Fintype.card β = n - 1 := by
    dsimp [β]; rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  let T : Finset β := univ.filter fun u ↦ u.1 ∉ U; let D := T.image fun x ↦ (x, x)
  have hD_card : D.card = T.card := card_image_of_injective T fun _ _ h ↦ (Prod.mk.inj h).1
  have hsubU : U ⊆ univ.erase v := fun x hx ↦ mem_erase.mpr ⟨fun h ↦ hvU' (h ▸ hx), mem_univ _⟩
  have hT_le : T.card ≤ n - 1 - U.card := by
    have hinj := card_le_card_of_injOn (s := T) (t := (univ.erase v) \ U) Subtype.val
      (fun u hu ↦ mem_sdiff.mpr ⟨mem_erase.mpr ⟨u.2, mem_univ _⟩, (mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
    rwa [card_sdiff_of_subset hsubU, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
      at hinj
  have hU_le : U.card ≤ n - 1 := by simpa [card_erase_of_mem (mem_univ v)] using card_le_card hsubU
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hrat_exp : ((T.card : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤ Real.exp (- (U.card : ℝ) / (n : ℝ)) := by
    have ht : (T.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) - (U.card : ℝ) := by
      rw [← Nat.cast_sub hU_le]; exact_mod_cast hT_le
    have h1 : (T.card : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 1 - (U.card : ℝ) / ((n - 1 : ℕ) : ℝ) := by
      rw [le_sub_iff_add_le, ← add_div, div_le_one hn1_pos]; linarith
    have h2 : (U.card : ℝ) / (n : ℝ) ≤ (U.card : ℝ) / ((n - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn1_pos (by exact_mod_cast Nat.sub_le n 1)
    linarith [Real.add_one_le_exp (- (U.card : ℝ) / (n : ℝ)),
      show - (U.card : ℝ) / (n : ℝ) = - ((U.card : ℝ) / (n : ℝ)) by ring]
  have hpair_inj (j₀ : Fin 2) : Function.Injective (fun g : Fin 2 ↪ β ↦ (g j₀, g (1 - j₀))) :=
    fun g₁ g₂ h ↦ DFunLike.ext' <| funext fun j ↦ by
      obtain ⟨ha, hb⟩ := Prod.mk.inj h; fin_cases j₀ <;> fin_cases j <;> assumption
  have hnotD {g : Fin 2 ↪ β} {j₁ j₂ : Fin 2} (hne : j₁ ≠ j₂) : (g j₁, g j₂) ∉ D := fun hd ↦ by
    obtain ⟨x, -, hx⟩ := mem_image.mp hd
    exact hne (g.injective ((Prod.mk.inj hx).1.symm.trans (Prod.mk.inj hx).2))
  have hA_le : A.card ≤ 2 := by simpa using A.card_le_univ
  have hA_pos : 1 ≤ A.card := one_le_card.mpr hAne
  rcases (by omega : A.card = 1 ∨ A.card = 2) with h1 | h2
  · obtain ⟨j₀, rfl⟩ := card_eq_one.mp h1
    have hinj := card_le_card_of_injOn
      (s := univ.filter fun g : Fin 2 ↪ β ↦ ∀ j ∈ ({j₀} : Finset (Fin 2)), (g j).1 ∉ U)
      (t := (T ×ˢ univ) \ D) (fun g ↦ (g j₀, g (1 - j₀))) (fun g hg ↦ mem_sdiff.mpr
        ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
          (mem_filter.mp hg).2 j₀ (mem_singleton_self j₀)⟩, mem_univ _⟩,
          hnotD (by fin_cases j₀ <;> decide)⟩) (hpair_inj j₀).injOn
    have hD_sub : D ⊆ T ×ˢ univ := image_subset_iff.mpr fun x hx ↦ mem_product.mpr ⟨hx, mem_univ x⟩
    rw [card_sdiff_of_subset hD_sub, card_product, card_univ, hcard_β, hD_card,
      show n - 1 = (n - 2) + 1 by omega, mul_add, mul_one, Nat.add_sub_cancel] at hinj
    have hdesc : (n - 1).descFactorial 2 = (n - 1) * (n - 2) := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_one, show n - 1 - 1 = n - 2 by omega, mul_comm]
    have hn2_ne : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc _ ≤ ((T.card * (n - 2) : ℕ) : ℝ) / (((n - 1) * (n - 2) : ℕ) : ℝ) := by rw [hdesc]; gcongr
      _ = (T.card : ℝ) / ((n - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hn2_ne]
      _ ≤ Real.exp (- (({j₀} : Finset (Fin 2)).card : ℝ) * (U.card : ℝ) / (n : ℝ)) := by
          simpa using hrat_exp
  · have hA_univ : A = univ := eq_univ_of_card A (by simpa using h2)
    have hinj := card_le_card_of_injOn
      (s := univ.filter fun g : Fin 2 ↪ β ↦ ∀ j ∈ A, (g j).1 ∉ U) (t := (T ×ˢ T) \ D)
      (fun g ↦ (g 0, g (1 - 0))) (fun g hg ↦ mem_sdiff.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hg).2 0 (hA_univ ▸ mem_univ 0)⟩,
         mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hg).2 (1 - 0) (hA_univ ▸ mem_univ _)⟩⟩,
        hnotD (by decide)⟩) (hpair_inj 0).injOn
    have hDT : D ⊆ T ×ˢ T := image_subset_iff.mpr fun x hx ↦ mem_product.mpr ⟨hx, hx⟩
    have hdescT : T.card * T.card - T.card = T.card.descFactorial 2 := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.sub_one_mul]
    rw [card_sdiff_of_subset hDT, card_product, hD_card, hdescT] at hinj
    calc _ ≤ (T.card.descFactorial 2 : ℝ) / ((n - 1).descFactorial 2 : ℝ) := by gcongr
      _ ≤ ((T.card : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ 2 :=
          descFactorial_div_le_pow (hT_le.trans (Nat.sub_le _ _)) (by omega)
      _ ≤ (Real.exp (- (U.card : ℝ) / (n : ℝ))) ^ 2 := pow_le_pow_left₀ (by positivity) hrat_exp 2
      _ = Real.exp (- (A.card : ℝ) * (U.card : ℝ) / (n : ℝ)) := by
          rw [h2, ← Real.exp_nat_mul]; push_cast; ring_nf

private lemma kOutInjProb_avoid_subset_le {n : ℕ} (hn : 3 ≤ n)
    (S' : Finset (Fin n × Fin 2)) (U : Finset (Fin n)) (hU : U ⊆ vOne S') :
    (kOutInjProb n 2).real {f : OutInjChoice n 2 | ∀ e ∈ S', (f e.1 e.2).1 ∉ U} ≤
      Real.exp (- (S'.card : ℝ) * (U.card : ℝ) / (n : ℝ)) := by classical
  let P (v : Fin n) (g : Fin 2 ↪ {u : Fin n // u ≠ v}) : Prop :=
    ∀ j ∈ univ.filter (fun j : Fin 2 ↦ (v, j) ∈ S'), (g j).1 ∉ U
  have heq : {f : OutInjChoice n 2 | ∀ e ∈ S', (f e.1 e.2).1 ∉ U} = {f | ∀ v, P v (f v)} := by
    ext f; simp only [Set.mem_ofPred_eq, P, mem_filter, mem_univ, true_and]
    exact ⟨fun h v j hj ↦ h (v, j) hj, fun h ⟨v, j⟩ hj ↦ h v j hj⟩
  rw [heq]; refine (kOutInjProb_pi_le (by omega) P _ fun v ↦
    card_filter_fin2_avoid_le hn v U _ fun ⟨j, hj⟩ hv ↦ (mem_sdiff.mp (hU hv)).2
      ((mem_vZero_iff S' v).mpr ⟨j, (mem_filter.mp hj).2⟩)).trans_eq ?_
  rw [← Real.exp_sum]; congr 1
  simp_rw [neg_mul, neg_div, sum_neg_distrib, ← sum_div, ← sum_mul]
  rw [← Nat.cast_sum, ← card_prod_fin2_eq_sum]

private lemma kOutInjProb_vTwo_small_le {n ℓ : ℕ} (hn : 100 ≤ n)
    (hL : 10 ≤ Real.log (Real.log (n : ℝ))) (S' : Finset (Fin n × Fin 2)) (hS' : S'.card = 2 * ℓ)
    (hℓ : n / 20 + 1 ≤ ℓ) (hv1 : 5000 * (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤
      ((vOne S').card : ℝ)) :
    (kOutInjProb n 2).real {f : OutInjChoice n 2 | (vTwo f S').card ≤ (vOne S').card / 100} ≤
      Real.exp (- 195 * (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by classical
  obtain ⟨hn_pos, -, -, -, hX_ge, -, -⟩ := log_growth_bounds hn hL
  let G := Real.log (n : ℝ); let L := Real.log G; let X := (n : ℝ) * L / G
  let v1 := (vOne S').card; let M' := v1 / 100; let K := v1 - M'
  have hv1_X : 5000 * X ≤ (v1 : ℝ) := by
    linarith [hv1, show 5000 * (n : ℝ) * L / G = 5000 * X by dsimp [X]; ring]
  have hv1_ge : 10000 ≤ v1 := by exact_mod_cast (show (10000 : ℝ) ≤ (v1 : ℝ) by linarith)
  have hM'_ge : 100 ≤ M' := by dsimp [M']; omega
  have hsub_union : {f : OutInjChoice n 2 | (vTwo f S').card ≤ M'} ⊆
      ⋃ U ∈ (vOne S').powersetCard K, {f | ∀ e ∈ S', (f e.1 e.2).1 ∉ U} := fun f hf ↦ by
    have hv2_sub : vTwo f S' ⊆ vOne S' := filter_subset _ _
    have hdiff_ge : K ≤ (vOne S' \ vTwo f S').card := by
      rw [card_sdiff_of_subset hv2_sub]; have hf' : (vTwo f S').card ≤ M' := hf; omega
    obtain ⟨U, hU_sub, hU_card⟩ := exists_subset_card_eq hdiff_ge
    refine Set.mem_biUnion (mem_powersetCard.mpr ⟨hU_sub.trans sdiff_subset, hU_card⟩)
      fun e he hmemU ↦ ?_
    have hm := mem_sdiff.mp (hU_sub hmemU); exact hm.2 (mem_filter.mpr ⟨hm.1, e, he, rfl⟩)
  have := isProbabilityMeasure_kOutInjProb (n := n) (k := 2) (by omega)
  have hunion_le : (kOutInjProb n 2).real {f : OutInjChoice n 2 | (vTwo f S').card ≤ M'} ≤
      (v1.choose M' : ℝ) * Real.exp (- (99 / 1000 : ℝ) * (v1 : ℝ)) :=
    calc (kOutInjProb n 2).real {f : OutInjChoice n 2 | (vTwo f S').card ≤ M'}
        ≤ ∑ U ∈ (vOne S').powersetCard K,
            (kOutInjProb n 2).real {f | ∀ e ∈ S', (f e.1 e.2).1 ∉ U} :=
          (measureReal_mono hsub_union (measure_ne_top _ _)).trans
            (measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ _U ∈ (vOne S').powersetCard K, Real.exp (- (99 / 1000 : ℝ) * (v1 : ℝ)) :=
          sum_le_sum fun U hU ↦ by
            have hU_mem := mem_powersetCard.mp hU
            refine (kOutInjProb_avoid_subset_le (by omega) S' U hU_mem.1).trans
              (Real.exp_le_exp.mpr ?_)
            have h2ℓ : (n : ℝ) / 10 ≤ (S'.card : ℝ) := by
              have hr : (n : ℝ) ≤ 20 * (ℓ : ℝ) := by exact_mod_cast (by omega : n ≤ 20 * ℓ)
              rw [hS']; push_cast; linarith
            have hK_ge : (99 / 100 : ℝ) * (v1 : ℝ) ≤ (U.card : ℝ) := by
              rw [hU_mem.2, show K = v1 - M' from rfl, Nat.cast_sub (Nat.div_le_self v1 100)]
              linarith [Nat.cast_div_le (m := v1) (n := 100) (α := ℝ)]
            have hdiv := div_le_div_of_nonneg_right
              (mul_le_mul h2ℓ hK_ge (by positivity) (by positivity)) hn_pos.le
            have hsimp : (n : ℝ) / 10 * ((99 / 100 : ℝ) * (v1 : ℝ)) / (n : ℝ) =
                (99 / 1000 : ℝ) * (v1 : ℝ) := by field_simp [hn_pos.ne']; ring
            linarith [show - (S'.card : ℝ) * (U.card : ℝ) / (n : ℝ) =
              - ((S'.card : ℝ) * (U.card : ℝ) / (n : ℝ)) by ring]
      _ = (v1.choose M' : ℝ) * Real.exp (- (99 / 1000 : ℝ) * (v1 : ℝ)) := by
          rw [sum_const, card_powersetCard, nsmul_eq_mul]; congr 2
          exact Nat.choose_symm (Nat.div_le_self v1 100)
  have hchoose_le : (v1.choose M' : ℝ) ≤ Real.exp ((60 / 1000 : ℝ) * (v1 : ℝ)) := by
    have hM'_pos : (0 : ℝ) < (M' : ℝ) := by exact_mod_cast (by omega : 0 < M')
    have hv1_div : (v1 : ℝ) / (M' : ℝ) ≤ 101 := by
      rw [div_le_iff₀ hM'_pos]; exact_mod_cast (show v1 ≤ 101 * M' by dsimp [M']; omega)
    have h101e : Real.exp 1 * 101 ≤ (Real.exp 1) ^ 6 := by
      have hpow : (2.71 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 6
      linarith [Real.exp_one_lt_d9, show (2.72 : ℝ) * 101 ≤ (2.71 : ℝ) ^ 6 by norm_num]
    calc (v1.choose M' : ℝ) ≤ (Real.exp 1 * ((v1 : ℝ) / (M' : ℝ))) ^ M' := by
          rw [← mul_div_assoc]; exact nat_choose_le_exp_pow v1 M' (by omega)
      _ ≤ (Real.exp 1 * 101) ^ M' := pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hv1_div (Real.exp_pos 1).le) M'
      _ ≤ ((Real.exp 1) ^ 6) ^ M' := pow_le_pow_left₀ (by positivity) h101e M'
      _ = Real.exp (6 * (M' : ℝ)) := by rw [← pow_mul, ← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ Real.exp ((60 / 1000 : ℝ) * (v1 : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith [Nat.cast_div_le (m := v1) (n := 100) (α := ℝ)])
  calc (kOutInjProb n 2).real {f : OutInjChoice n 2 | (vTwo f S').card ≤ M'}
      ≤ Real.exp ((60 / 1000 : ℝ) * (v1 : ℝ)) * Real.exp (- (99 / 1000 : ℝ) * (v1 : ℝ)) :=
        hunion_le.trans (by gcongr)
    _ = Real.exp (- (39 / 1000 : ℝ) * (v1 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (- 195 * (n : ℝ) * L / G) := Real.exp_le_exp.mpr <| by
        linarith [hv1_X, show - 195 * (n : ℝ) * L / G = - (195 * X) by dsimp [X]; ring]

private def cycGoodEvent (n : ℕ) : Set (OutChoice n 2) :=
  {S | ∀ F : Finset (Finset (Fin n)), (F : Set (Finset (Fin n))).PairwiseDisjoint id →
    (∀ C ∈ F, ∃ (v : Fin n) (p : (outGraph S).Walk v v), p.IsCycle ∧ p.support.toFinset ⊆ C) →
    (F.card : ℝ) ≤ 3 * (n : ℝ) * Real.log (2 * (2 : ℝ)) / Real.log (n : ℝ)}

private lemma three_mul_log_four_lt_five : 3 * Real.log (2 * (2 : ℝ)) < 5 := by
  have he : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 1) 4
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h; linarith
  have hpow : ((2 * (2 : ℝ)) ^ 3) < Real.exp 5 := calc
    ((2 * (2 : ℝ)) ^ 3) = 64 := by norm_num
    _ < (8 / 3 : ℝ) ^ 5 := by norm_num
    _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he 5
    _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_exp] at hlog; push_cast at hlog; linarith

private lemma componentCount_le_sdiff_add_nonTrivial {n : ℕ} (S : OutChoice n 2)
    (H : Graph (Fin n) (Fin n × Fin 2)) (hle : H ≤ outGraph S) (hV : V(H) = Set.univ)
    (f : OutInjChoice n 2) (S' : Finset (Fin n × Fin 2))
    (hlink : ∀ e ∈ S', H.IsLink (injEdgePerm f e) e.1 (f e.1 e.2).1) :
    H.componentCount ≤ (vOne S').card - (vTwo f S').card +
      {C : H.ConnectedComponent | 2 ≤ V(C.1).ncard}.ncard := by classical
  have _ : Finite V(H) := by rw [hV]; infer_instance
  have _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let isoCs : Finset H.ConnectedComponent := univ.filter fun C ↦ V(C.1).ncard = 1
  let ge2Cs : Finset H.ConnectedComponent := univ.filter fun C ↦ 2 ≤ V(C.1).ncard
  have hge2_eq : {C : H.ConnectedComponent | 2 ≤ V(C.1).ncard}.ncard = ge2Cs.card := by
    rw [show {C : H.ConnectedComponent | 2 ≤ V(C.1).ncard} = (ge2Cs : Set _) from by
      ext C; simp [ge2Cs], Set.ncard_coe_finset]
  have hpart : (univ : Finset H.ConnectedComponent) = isoCs ∪ ge2Cs := by
    ext C; simp only [isoCs, ge2Cs, mem_union, mem_filter, mem_univ, true_and, true_iff]
    obtain ⟨x, hx⟩ := C.property.nonempty
    have := (Set.ncard_pos ((Set.toFinite V(H)).subset C.property.le.vertexSet_mono)).mpr ⟨x, hx⟩
    omega
  rw [hge2_eq, componentCount_def, Nat.card_eq_fintype_card, ← card_univ, hpart,
    card_union_of_disjoint (disjoint_left.mpr fun C h1 h2 ↦ by
      have a := (mem_filter.mp h1).2; have b := (mem_filter.mp h2).2; omega)]
  refine Nat.add_le_add_right ?_ _; have hv2_sub : vTwo f S' ⊆ vOne S' := filter_subset _ _
  let Rem : Finset (Fin n) := vOne S' \ vTwo f S'; rw [← card_sdiff_of_subset hv2_sub]
  let pickV (C : ↥isoCs) : ↥Rem := by
    let x : Fin n := Classical.choose C.1.property.nonempty
    have hxC : x ∈ V(C.1.1) := Classical.choose_spec C.1.property.nonempty
    have hx_not_nt : x ∉ nonTrivialVerts H := fun hnt ↦ by
      obtain ⟨e, y, hlk⟩ := (mem_nonTrivialVerts_iff H x).mp hnt
      have hxy : x ≠ y := fun heq ↦ (instLooplessOutGraph S).not_isLoopAt e x
        (isLink_self_iff.mpr (Graph.IsLink.mono hle (heq ▸ hlk)))
      have hyC : y ∈ V(C.1.1) := C.1.eq_connectedComponentOf hxC ▸
        (mem_vertexSet_connectedComponentOf_iff (hV ▸ Set.mem_univ x)).mpr hlk.reachable
      have h2 : 2 ≤ V(C.1.1).ncard := (Set.ncard_pair hxy).symm.le.trans
        (Set.ncard_le_ncard (fun z hz ↦ by rcases hz with rfl | rfl <;> assumption)
          ((Set.toFinite V(H)).subset C.1.property.le.vertexSet_mono))
      have h1 := (mem_filter.mp C.2).2; omega
    refine ⟨x, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hv0 ↦ ?_⟩, fun hv2 ↦ ?_⟩⟩
    · obtain ⟨j, hj⟩ := (mem_vZero_iff S' x).mp hv0
      exact hx_not_nt ((mem_nonTrivialVerts_iff H x).mpr
        ⟨injEdgePerm f (x, j), (hlink (x, j) hj).inc_left⟩)
    · obtain ⟨_, e, he, hxe⟩ := mem_filter.mp hv2
      exact hx_not_nt ((mem_nonTrivialVerts_iff H x).mpr
        ⟨injEdgePerm f e, hxe ▸ (hlink e he).inc_right⟩)
  rw [← Fintype.card_coe isoCs, ← Fintype.card_coe Rem]
  exact Fintype.card_le_of_injective pickV fun C₁ C₂ heq ↦ Subtype.ext <| by
    have hx1 : (pickV C₁).1 ∈ V(C₁.1.1) := Classical.choose_spec C₁.1.property.nonempty
    have hx2 : (pickV C₂).1 ∈ V(C₂.1.1) := Classical.choose_spec C₂.1.property.nonempty
    rw [Subtype.ext_iff.mp heq] at hx1
    exact (C₁.1.eq_connectedComponentOf hx1).trans (C₂.1.eq_connectedComponentOf hx2).symm

private lemma extract_valid_config {n q ℓ : ℕ} (hn : 100 ≤ n)
    (hL : 10 ≤ Real.log (Real.log (n : ℝ))) (hq : 0 < q) (hq_cases : q = n - 1 ∨ q = n)
    (hℓ_mem : ℓ ∈ Icc (n / 20 + 1) (n - mZero n 2)) {f : OutInjChoice n 2}
    {π : ColorAssign n 2} (hcyc : forgetOrder f ∈ cycGoodEvent n)
    (hbad : forgetOrderConfig (f, π) ∈ badColorEvent n 2 q ℓ hq \ badColorEvent n 2 q (ℓ - 1) hq)
    {ρ : Equiv.Perm (Fin n × Fin 2)}
    (hroute : ∀ I : Finset (Fin q), ∃ I' : Finset (Fin n), I'.card = I.card ∧
      ∀ e ∈ rightEdges ρ I', equitableColor (2 * n) q hq (π.symm e) ∈ I) :
    ∃ S' : Finset (Fin n × Fin 2), isTauInv ρ S' ∧ S'.card = 2 * ℓ ∧
      ∃ s ≤ Nat.floor (5 * (n : ℝ) / Real.log (n : ℝ)), (leftBoundary n S').card = 2 * s ∧
        5000 * (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ ((vOne S').card : ℝ) ∧
        (vTwo f S').card ≤ (vOne S').card / 100 := by classical
  obtain ⟨hn_pos, hG_pos, -, hnG_ge, hX_ge, -, hm_gt⟩ := log_growth_bounds hn hL
  let ω := forgetOrderConfig (f, π); let G := Real.log (n : ℝ); let L := Real.log G
  let Y := (n : ℝ) / G; let X := (n : ℝ) * L / G; have hXY : X = Y * L := by dsimp [X, Y]; ring
  have hℓ_bounds := mem_Icc.mp hℓ_mem
  obtain ⟨⟨I, hI_card, hcomp_ge⟩, hnot_prev⟩ := hbad; obtain ⟨I', hI'_card, hI'_sub⟩ := hroute I
  let S' := rightEdges ρ I'
  have hS'_card : S'.card = 2 * ℓ := by rw [card_rightEdges, hI'_card, hI_card]
  obtain ⟨hb_even, -, hv1_card, hℓs_le_n⟩ := leftDeg_and_boundary_identities hS'_card
  let s := (leftBoundary n S').card / 2
  change (vOne S').card = n - ℓ - s at hv1_card; change ℓ + s ≤ n at hℓs_le_n
  let H := (outGraph ω.1).restrict
    ((outGraph ω.1).colorEdges (colouredOutColoring hq ω) (I : Set _))
  have hnb := no_bridges_of_min_badColorEvent hq (by omega) ω hnot_prev hI_card hcomp_ge
  have hη_bound := ncard_nonTrivialComponents_le_of_bridgeless ω.1 H restrict_le hnb hcyc
  let η := {C : H.ConnectedComponent | 2 ≤ V(C.1).ncard}.ncard
  have hS'_link : ∀ e ∈ S', H.IsLink (injEdgePerm f e) e.1 (f e.1 e.2).1 := fun e he ↦ by
    have hcI : colouredOutColoring hq ω (injEdgePerm f e) ∈ I := by
      rw [colouredOutColoring_forgetOrderConfig]; exact hI'_sub e he
    change (outGraph ω.1).restrict _ |>.IsLink _ _ _; rw [restrict_isLink]
    refine ⟨mem_colorEdges_iff.mpr ⟨by simp, hcI⟩, ?_⟩; rw [forgetOrderConfig_fst, outGraph_isLink]
    exact Or.inl ⟨rfl, (outNeighbor_forgetOrder_injOrderPerm f e.1 e.2).symm⟩
  have hcomp_ub : H.componentCount ≤ n - ℓ - s - (vTwo f S').card + η := by
    rw [← hv1_card]; exact componentCount_le_sdiff_add_nonTrivial ω.1 H restrict_le
      (by rw [vertexSet_restrict, vertexSet_outGraph]) f S' hS'_link
  have hcomp_lb : n - ℓ + 1 ≤ H.componentCount := by
    change q - I.card + 2 ≤ H.componentCount at hcomp_ge
    rw [hI_card] at hcomp_ge; rcases hq_cases with hq_eq | hq_eq <;> omega
  have hη_lt_5 : (η : ℝ) < 5 * Y := by
    have hlt := hη_bound.trans_lt ((div_lt_div_iff_of_pos_right hG_pos).mpr
      (by nlinarith [three_mul_log_four_lt_five] :
        3 * (n : ℝ) * Real.log (2 * (2 : ℝ)) < 5 * (n : ℝ)))
    linarith [show 5 * (n : ℝ) / G = 5 * Y by dsimp [Y]; ring]
  have hs_le : s ≤ Nat.floor (5 * (n : ℝ) / G) := by
    by_contra hgt; push Not at hgt
    have hfl : 5 * (n : ℝ) / G < (s : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt)
    have hs_gt : 5 * Y < (s : ℝ) := by linarith [show 5 * (n : ℝ) / G = 5 * Y by dsimp [Y]; ring]
    have : η < s := by exact_mod_cast (hη_lt_5.trans hs_gt)
    omega
  have hv1_ge : 5000 * X ≤ ((vOne S').card : ℝ) := by
    have hm0_le : mZero n 2 ≤ n - ℓ := by omega
    have hfl : (s : ℝ) ≤ 5 * (n : ℝ) / G :=
      (by exact_mod_cast hs_le : (s : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    have hs_real_le : (s : ℝ) ≤ 5 * Y := by
      linarith [show 5 * (n : ℝ) / G = 5 * Y by dsimp [Y]; ring]
    have h5Y_le : 5 * Y + 1 ≤ X := by rw [hXY]; nlinarith
    have : s < mZero n 2 := by exact_mod_cast (show (s : ℝ) < (mZero n 2 : ℝ) by linarith)
    rw [hv1_card, Nat.cast_sub (by omega : s ≤ n - ℓ)]
    linarith [(by exact_mod_cast hm0_le : (mZero n 2 : ℝ) ≤ ((n - ℓ : ℕ) : ℝ))]
  have hv2_le : (vTwo f S').card ≤ (vOne S').card / 100 := by
    by_contra hgt; push Not at hgt
    have hr : ((vOne S').card : ℝ) < 100 * (((vOne S').card / 100 : ℕ) : ℝ) + 100 := by
      exact_mod_cast (by omega : (vOne S').card < 100 * ((vOne S').card / 100) + 100)
    have h5Y_lt : 5 * Y < 49 * X := by rw [hXY]; nlinarith
    have : η < (vOne S').card / 100 := by
      exact_mod_cast (show (η : ℝ) < (((vOne S').card / 100 : ℕ) : ℝ) by linarith)
    have : (vTwo f S').card ≤ n - ℓ - s := hv1_card ▸ card_le_card (filter_subset _ _)
    omega
  refine ⟨S', isTauInv_rightEdges ρ I', hS'_card, s, hs_le, hb_even, ?_, hv2_le⟩
  linarith [hv1_ge, show 5000 * (n : ℝ) * L / G = 5000 * X by dsimp [X]; ring]

private lemma colouredOutInjProb_real_snd {n k : ℕ} (hk : k ≤ n - 1) (P : ColorAssign n k → Prop) :
    (colouredOutInjProb n k).real {ω | P ω.2} = (colorAssignProb n k).real {π | P π} := by classical
  rw [colouredOutInjProb_real_setOf hk,
    show {π : ColorAssign n k | P π} = ((univ.filter P : Finset _) : Set _) from by
      ext π; simp, colorAssignProb_real_finset,
    show (univ.filter fun ω : ColouredOutInjConfig n k ↦ P ω.2) =
      (univ : Finset (OutInjChoice n k)) ×ˢ (univ.filter P) from by ext ⟨_, _⟩; simp,
    card_product, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, card_univ]
  exact mul_div_mul_left _ _
    (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr (nonempty_outInjChoice hk)).ne')

private lemma medium_regime_prob_le {n q : ℕ} (hn : 100 ≤ n)
    (hL : 10 ≤ Real.log (Real.log (n : ℝ))) (hq : 0 < q) (hq_cases : q = n - 1 ∨ q = n) :
    (colouredOutProb n 2).real (⋃ ℓ ∈ Icc (n / 20 + 1) (n - mZero n 2),
      badColorEvent n 2 q ℓ hq \ badColorEvent n 2 q (ℓ - 1) hq) ≤
      (1 - (kOutProb n 2).real (cycGoodEvent n)) + (1 - (bipartite2RegProb n).real
        {ρ | ((bipartite2RegGraph ρ).componentCount : ℝ) ≤ (Real.log (n : ℝ)) ^ 2}) +
      Real.exp (- 180 * (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by classical
  have hk : 2 ≤ n - 1 := by omega
  have := isProbabilityMeasure_colouredOutProb hk; have := isProbabilityMeasure_kOutProb hk
  have := isProbabilityMeasure_colouredOutInjProb hk; have := isProbabilityMeasure_kOutInjProb hk
  let Bad := ⋃ ℓ ∈ Icc (n / 20 + 1) (n - mZero n 2),
    badColorEvent n 2 q ℓ hq \ badColorEvent n 2 q (ℓ - 1) hq
  let GammaGood : Set (Equiv.Perm (Fin n × Fin 2)) :=
    {ρ | ((bipartite2RegGraph ρ).componentCount : ℝ) ≤ (Real.log (n : ℝ)) ^ 2}
  obtain ⟨φ, hφ_map, hφ_route⟩ := exists_gamma2_routing (by omega) hq hq_cases
  let Core : ColouredOutInjConfig n 2 → Prop := fun ω' ↦
    φ ω'.2 ∈ GammaGood ∧ forgetOrder ω'.1 ∈ cycGoodEvent n ∧ forgetOrderConfig ω' ∈ Bad
  have hpull_any (E : Set (ColouredOutConfig n 2)) :
      (colouredOutProb n 2).real E = (colouredOutInjProb n 2).real (forgetOrderConfig ⁻¹' E) := by
    rw [← map_forgetOrderConfig_colouredOutInjProb hk]
    simp only [measureReal_def,
      Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete]
  have h_sub : forgetOrderConfig ⁻¹' Bad ⊆
      (forgetOrderConfig ⁻¹' {ω : ColouredOutConfig n 2 | ω.1 ∉ cycGoodEvent n}) ∪
      ({ω' | φ ω'.2 ∉ GammaGood} ∪ {ω' | Core ω'}) := fun ω' hω' ↦
    if hc : forgetOrder ω'.1 ∈ cycGoodEvent n then
      if hg : φ ω'.2 ∈ GammaGood then Or.inr (Or.inr ⟨hg, hc, hω'⟩) else Or.inr (Or.inl hg)
    else Or.inl hc
  have h1_cyc : (colouredOutInjProb n 2).real
      (forgetOrderConfig ⁻¹' {ω : ColouredOutConfig n 2 | ω.1 ∉ cycGoodEvent n}) =
      1 - (kOutProb n 2).real (cycGoodEvent n) := by
    rw [← hpull_any, colouredOutProb_real_fst hk (fun S ↦ S ∉ cycGoodEvent n),
      show {S : OutChoice n 2 | S ∉ cycGoodEvent n} = (cycGoodEvent n)ᶜ from rfl,
      measureReal_compl MeasurableSet.of_discrete, measureReal_def, measure_univ,
      ENNReal.toReal_one]
  have h2_gamma : (colouredOutInjProb n 2).real {ω' | φ ω'.2 ∉ GammaGood} =
      1 - (bipartite2RegProb n).real GammaGood := by
    rw [colouredOutInjProb_real_snd hk (fun π ↦ φ π ∉ GammaGood)]
    have hmap_eq : (colorAssignProb n 2).real {π | φ π ∉ GammaGood} =
        (bipartite2RegProb n).real GammaGoodᶜ := by
      rw [← hφ_map]; simp only [measureReal_def,
        Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete]; rfl
    rw [hmap_eq, measureReal_compl MeasurableSet.of_discrete, measureReal_def, measure_univ,
      ENNReal.toReal_one]
  let G := Real.log (n : ℝ); let L := Real.log G
  have h3_core : (colouredOutInjProb n 2).real {ω' | Core ω'} ≤
      Real.exp (- 180 * (n : ℝ) * L / G) := by
    refine colouredOutInjProb_real_le_of_forall_colorAssign hk Core _ fun π ↦ ?_
    by_cases hg : φ π ∈ GammaGood
    · let AllTau := (univ : Finset (Finset (Fin n × Fin 2))).filter fun S' ↦
        isTauInv (φ π) S' ∧ ∃ s ≤ Nat.floor (5 * (n : ℝ) / G), (leftBoundary n S').card = 2 * s
      let Valid := AllTau.filter fun S' ↦
        (∃ ℓ ∈ Icc (n / 20 + 1) (n - mZero n 2), S'.card = 2 * ℓ) ∧
        5000 * (n : ℝ) * L / G ≤ ((vOne S').card : ℝ)
      have hf_sub : {f : OutInjChoice n 2 | Core (f, π)} ⊆
          ⋃ S' ∈ Valid, {f | (vTwo f S').card ≤ (vOne S').card / 100} := by
        rintro f ⟨-, hcyc, hbad⟩; obtain ⟨ℓ, hℓ_mem, hbad_ℓ⟩ := Set.mem_iUnion₂.mp hbad
        obtain ⟨S', hτ, hS'_card, s, hs_le, hb_eq, hv1_ge, hv2_le⟩ :=
          extract_valid_config hn hL hq hq_cases hℓ_mem hcyc hbad_ℓ (hφ_route π)
        exact Set.mem_biUnion (mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_univ _, hτ, s, hs_le, hb_eq⟩, ⟨ℓ, hℓ_mem, hS'_card⟩, hv1_ge⟩) hv2_le
      calc (kOutInjProb n 2).real {f | Core (f, π)}
          ≤ ∑ S' ∈ Valid, (kOutInjProb n 2).real {f | (vTwo f S').card ≤ (vOne S').card / 100} :=
            (measureReal_mono hf_sub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
        _ ≤ ∑ _S' ∈ Valid, Real.exp (- 195 * (n : ℝ) * L / G) := sum_le_sum fun S' hS' ↦ by
            obtain ⟨⟨ℓ, hℓ_mem, hS'_card⟩, hv1_ge⟩ := (mem_filter.mp hS').2
            exact kOutInjProb_vTwo_small_le hn hL S' hS'_card (mem_Icc.mp hℓ_mem).1 hv1_ge
        _ = (Valid.card : ℝ) * Real.exp (- 195 * (n : ℝ) * L / G) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (AllTau.card : ℝ) * Real.exp (- 195 * (n : ℝ) * L / G) := by
            gcongr; exact filter_subset _ _
        _ ≤ Real.exp (15 * (n : ℝ) * L / G) * Real.exp (- 195 * (n : ℝ) * L / G) := by
            gcongr; exact card_validConfigs_le hn hL (φ π) hg
        _ = Real.exp (- 180 * (n : ℝ) * L / G) := by rw [← Real.exp_add]; congr 1; ring
    · have hemp : {f : OutInjChoice n 2 | Core (f, π)} = ∅ := by ext f; simp [Core, hg]
      rw [hemp, measureReal_empty]; positivity
  have hunion := (measureReal_mono h_sub (measure_ne_top (colouredOutInjProb n 2) _)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
  rw [hpull_any Bad]; rw [h1_cyc, h2_gamma] at hunion; linarith [h3_core]

/-- Uniformly over $q \in \{n - 1, n\}$, the probability in $G_{2, q}(n)$ of the union of minimal
bad-colour events $\mathcal{A}_\ell \setminus \mathcal{A}_{\ell - 1}$ across the medium regime
$\lfloor n / 20 \rfloor + 1 \le \ell \le n - m_0(n, 2)$ tends to $0$ as $n \to \infty$. -/
theorem medium_regime_two_tendsto_zero : Filter.Tendsto
    (fun n : ℕ ↦ sSup {p : ℝ | ∃ (q : ℕ) (hq : 0 < q), (q = n - 1 ∨ q = n) ∧
      p = (colouredOutProb n 2).real (⋃ ℓ ∈ Finset.Icc (n / 20 + 1) (n - mZero n 2),
        badColorEvent n 2 q ℓ hq \ badColorEvent n 2 q (ℓ - 1) hq)}) Filter.atTop (nhds 0) := by
  have hcyc0 : Tendsto (fun n : ℕ ↦ 1 - (kOutProb n 2).real (cycGoodEvent n)) atTop (nhds 0) := by
    simpa [cycGoodEvent] using
      tendsto_const_nhds (x := (1 : ℝ)) |>.sub (disjoint_cycles_bound_whp 2 (by decide))
  have hgam0 : Tendsto (fun n : ℕ ↦ 1 - (bipartite2RegProb n).real
      {ρ | ((bipartite2RegGraph ρ).componentCount : ℝ) ≤ (Real.log (n : ℝ)) ^ 2})
      atTop (nhds 0) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub gamma2_componentCount_le_log_sq_whp
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hexp0 : Tendsto (fun n : ℕ ↦
      Real.exp (- 180 * (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
      atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp
      (tendsto_atBot_mono' _ ?_ (tendsto_neg_atTop_atBot.comp hlog))
    filter_upwards [eventually_ge_atTop 100, hloglog.eventually_ge_atTop 10] with n hn hL
    obtain ⟨-, -, hG50, -, -, hG2, -⟩ := log_growth_bounds hn hL
    let G := Real.log (n : ℝ); let X := (n : ℝ) * Real.log G / G; have : 0 ≤ X := by positivity
    change - 180 * (n : ℝ) * Real.log G / G ≤ - G
    linarith [hG2, show G ≤ G ^ 2 by nlinarith,
      show - 180 * (n : ℝ) * Real.log G / G = - (180 * X) by dsimp [X]; ring]
  have hsum0 := by simpa only [add_zero] using (hcyc0.add hgam0).add hexp0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum0 ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have := isProbabilityMeasure_colouredOutProb (n := n) (k := 2) (by omega)
    refine le_trans measureReal_nonneg (le_csSup ⟨1, ?_⟩ ⟨n, by omega, Or.inr rfl, rfl⟩)
    rintro p ⟨q, hq, -, rfl⟩; exact measureReal_le_one
  · filter_upwards [eventually_ge_atTop 100, hloglog.eventually_ge_atTop 10] with n hn hL
    refine csSup_le ⟨_, ⟨n, by omega, Or.inr rfl, rfl⟩⟩ ?_
    rintro p ⟨q, hq, hq_cases, rfl⟩; exact medium_regime_prob_le hn hL hq hq_cases

/-- For any positive colour sequence $q(n)$ eventually taking values in $\{n - 1, n\}$, with high
probability $G_{2, q(n)}(n)$ avoids $\bigcup_{\ell = \lfloor n / 20 \rfloor + 1}^{n - m_0(n, 2)}
(\mathcal{A}_\ell \setminus \mathcal{A}_{\ell - 1})$. -/
theorem not_mem_badColorEvent_medium_two_whp (qn : ℕ → ℕ) (hqn : ∀ n, 0 < qn n)
    (hq_eq : ∀ᶠ n in Filter.atTop, qn n = n - 1 ∨ qn n = n) :
    Whp fun n ↦ (colouredOutProb n 2).real (⋃ ℓ ∈ Finset.Icc (n / 20 + 1) (n - mZero n 2),
      badColorEvent n 2 (qn n) ℓ (hqn n) \ badColorEvent n 2 (qn n) (ℓ - 1) (hqn n))ᶜ := by
  apply Whp.of_one_sub_tendsto_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    medium_regime_two_tendsto_zero ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have := isProbabilityMeasure_colouredOutProb (n := n) (k := 2) (by omega)
    exact sub_nonneg.mpr measureReal_le_one
  · filter_upwards [eventually_ge_atTop 4, hq_eq] with n hn hq_n
    have := isProbabilityMeasure_colouredOutProb (n := n) (k := 2) (by omega)
    rw [measureReal_compl MeasurableSet.of_discrete, measureReal_def, measure_univ,
      ENNReal.toReal_one, sub_sub_cancel]
    refine le_csSup ⟨1, ?_⟩ ⟨qn n, hqn n, hq_n, rfl⟩
    rintro p ⟨q, hq, -, rfl⟩; exact measureReal_le_one

end MediumRegimeTwo

end Papers.arxiv_2210_01327
