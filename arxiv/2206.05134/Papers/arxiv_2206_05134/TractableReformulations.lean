module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Costa, Garud N. Iyengar,
   "Distributionally Robust End-to-End Portfolio Construction", arXiv:2206.05134 (v1),
   https://arxiv.org/abs/2206.05134. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05134.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tractable Conic and Linear Reformulations (Appendices D and E)

Formalization of Appendix D (tractable reformulations of the distributionally robust decision
layer under squared Hellinger and total variation divergences) and Appendix E (maximum squared
Hellinger radius and initialization bounds) of Giorgio Costa and Garud N. Iyengar,
*Distributionally Robust End-to-End Portfolio Construction* (`arXiv:2206.05134v1`,
`MyBib.tex:1919-2098`):

1. **Squared Hellinger divergence and RSOCP reformulation (Appendix D.1, `MyBib.tex:1947-2013`)**:
   - `hellingerDivergence_eq_sum_sq_sqrt`: closed-form sum of squared square-root differences.
   - `hellinger_conjugate_formula`, `hellinger_perspConjugate_formula`,
     `hellinger_perspConjugate_zero_formula`: Fenchel and perspective conjugates of $\phi_H$.
   - `hellinger_rsocp_cone_equiv` and `hellinger_socp_norm_equiv`: equivalence between the
     hyperbolic constraint $\lambda^2 \le \beta_j \tau_j$ ($\beta_j, \tau_j \ge 0$) and the
     rotated second-order cone inequality $(2\lambda)^2 + (\beta_j - \tau_j)^2 \le (\beta_j +
     \tau_j)^2$.
   - `drDualObj_hellinger_eq_sInf_rsocp`, `drLayer_hellinger_inner_eq_sInf_rsocp`,
     `drLayer_hellinger_full_eq_sInf_rsocp`, and `drLayer_hellinger_minimax_c_eq_sInf_rsocp`:
     exact RSOCP reformulations of the Hellinger DR decision layer.
2. **Maximum squared Hellinger radius (Appendix E, `MyBib.tex:2088-2096`)**:
   - `hellinger_max_radius_le`, `hellinger_max_radius_attained`, and `hellinger_init_bounds_pos`.
3. **Total variation divergence and LP reformulation (Appendix D.2, `MyBib.tex:2018-2056`)**:
   - `variationDivergence_eq_sum_abs`: $\ell_1$ distance representation.
   - `variation_conjugate_formula` and `variation_perspConjugate_formula`: Fenchel and perspective
     conjugates of $\phi_V$.
   - `drDualObj_variation_eq_sInf_lp`, `drLayer_variation_inner_eq_sInf_lp`,
     `drLayer_variation_full_eq_sInf_lp`, and `drLayer_variation_minimax_c_eq_sInf_lp`:
     exact linear programming reformulations of the variation-distance DR decision layer.
4. **Explicit two-scenario witness**:
   - `tractable_reformulations_witness` on `Fin 2`.
-/

public section

noncomputable section

open Finset Matrix ProbabilityTheory Set Optimization

namespace Papers.arxiv_2206_05134

/-! ### Private `EReal` and infimum helpers -/

private lemma coe_finset_sum_tr {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ j ∈ s, f j : ℝ) : EReal) = ∑ j ∈ s, (f j : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, EReal.coe_add, ih]

private lemma ereal_sub_coe_add_coe (x : EReal) (a : ℝ) :
    (x - (a : EReal)) + (a : EReal) = x := by
  induction x with
  | bot => simp
  | top => simp
  | coe r =>
    rw [← EReal.coe_sub, ← EReal.coe_add]
    congr 1
    ring

private lemma ereal_add_coe_sub_coe (x : EReal) (a : ℝ) :
    (x + (a : EReal)) - (a : EReal) = x := by
  induction x with
  | bot => simp
  | top => simp
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_sub]
    congr 1
    ring

private lemma ereal_le_sub_coe_iff (y x : EReal) (a : ℝ) :
    y ≤ x - (a : EReal) ↔ y + (a : EReal) ≤ x := by
  constructor
  · intro h
    calc
      y + (a : EReal) ≤ (x - (a : EReal)) + (a : EReal) :=
        add_le_add_left h (a : EReal)
      _ = x := ereal_sub_coe_add_coe x a
  · intro h
    calc
      y = (y + (a : EReal)) - (a : EReal) := (ereal_add_coe_sub_coe y a).symm
      _ ≤ x - (a : EReal) := EReal.sub_le_sub h le_rfl

private lemma sInf_sub_coe (S : Set EReal) (a : ℝ) :
    sInf S - (a : EReal) = sInf {val : EReal | ∃ x ∈ S, val = x - (a : EReal)} := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.sub_le_sub (sInf_le hx) le_rfl
  · rw [ereal_le_sub_coe_iff]
    refine le_sInf fun x hx ↦ ?_
    have hmem : x - (a : EReal) ∈ {val : EReal | ∃ y ∈ S, val = y - (a : EReal)} :=
      ⟨x, hx, rfl⟩
    have hle : sInf {val : EReal | ∃ y ∈ S, val = y - (a : EReal)} ≤ x - (a : EReal) :=
      sInf_le hmem
    calc
      sInf {val : EReal | ∃ y ∈ S, val = y - (a : EReal)} + (a : EReal)
          ≤ (x - (a : EReal)) + (a : EReal) :=
            add_le_add_left hle (a : EReal)
      _ = x := ereal_sub_coe_add_coe x a

private lemma iInf_pair_eq_sInf {α β : Type*} (P : α → Prop) (f : α → β → EReal)
    (S : α → β → Set EReal) (h : ∀ a, P a → ∀ b, f a b = sInf (S a b)) :
    (⨅ a, ⨅ (_ : P a), ⨅ b : β, f a b) =
      sInf {val : EReal | ∃ a b, P a ∧ val ∈ S a b} := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro val ⟨a, b, ha, hval⟩
    refine (iInf₂_le a ha).trans ((iInf_le (f a) b).trans ?_)
    rw [h a ha b]
    exact sInf_le hval
  · refine le_iInf₂ fun a ha ↦ le_iInf fun b ↦ ?_
    rw [h a ha b]
    refine le_sInf fun val hval ↦ sInf_le ⟨a, b, ha, hval⟩

private lemma uniformDist_pos {τ : Type*} [Fintype τ] [Nonempty τ] (j : τ) :
    0 < uniformDist τ j := by
  rw [uniformDist_apply]
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

private lemma uniformDist_sum_eq_one {τ : Type*} [Fintype τ] [Nonempty τ] :
    ∑ j : τ, uniformDist τ j = 1 := by
  simp only [uniformDist_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne : (Fintype.card τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_inv_cancel₀ hne

/-! ### 1. Squared Hellinger divergence and RSOCP reformulation (Appendix D.1) -/

section HellingerReformulation

/-- Closed-form squared Hellinger divergence `I_φ^H(p, q) = ∑ j, (√(p j) - √(q j))^2`
for `p ≥ 0` and `q > 0` (Appendix D.1, `MyBib.tex:1952-1955`). -/
theorem hellingerDivergence_eq_sum_sq_sqrt {τ : Type*} [Fintype τ]
    {p q : τ → ℝ} (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 < q j) :
    Optimization.discretePhiDiv Optimization.hellingerPhi p q =
      ((∑ j, (√(p j) - √(q j)) ^ 2 : ℝ) : EReal) := by
  rw [Optimization.discretePhiDiv_apply, coe_finset_sum_tr]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdiv_nn : 0 ≤ p j / q j := div_nonneg (hp j) (hq j).le
  rw [Optimization.hellingerPhi_of_nonneg hdiv_nn, ← EReal.coe_mul]
  congr 1
  rw [Real.sqrt_div (hp j)]
  have hsqrt_q_pos : 0 < √(q j) := Real.sqrt_pos.mpr (hq j)
  have hsqrt_q_ne : √(q j) ≠ 0 := hsqrt_q_pos.ne'
  calc
    q j * (√(p j) / √(q j) - 1) ^ 2
        = √(q j) ^ 2 * (√(p j) / √(q j) - 1) ^ 2 := by rw [Real.sq_sqrt (hq j).le]
    _ = (√(q j) * (√(p j) / √(q j) - 1)) ^ 2 := by ring
    _ = (√(p j) - √(q j)) ^ 2 := by
          congr 1
          field_simp

/-- Fenchel conjugate of the squared Hellinger generator `φ_H(w) = (√w - 1)^2` on `[0, ∞)`
(Appendix D.1, `MyBib.tex:1957-1962`). -/
theorem hellinger_conjugate_formula (s : ℝ) :
    Optimization.posFenchelConjugate Optimization.hellingerPhi s =
      if s < 1 then ((s / (1 - s) : ℝ) : EReal) else ⊤ :=
  Optimization.posFenchelConjugate_hellingerPhi s

/-- Perspective conjugate of `φ_H` for `0 < lam` (`MyBib.tex:1979-1986`). -/
theorem hellinger_perspConjugate_formula {lam : ℝ} (hlam : 0 < lam) (w : ℝ) :
    Optimization.posPerspConjugate Optimization.hellingerPhi lam w =
      if w < lam then (((lam * w) / (lam - w) : ℝ) : EReal) else ⊤ :=
  Optimization.posPerspConjugate_hellingerPhi hlam w

/-- Recession perspective conjugate of `φ_H` at `lam = 0`. -/
theorem hellinger_perspConjugate_zero_formula (w : ℝ) :
    Optimization.posPerspConjugate Optimization.hellingerPhi 0 w =
      if w ≤ 0 then 0 else ⊤ :=
  Optimization.posPerspConjugate_hellingerPhi_zero w

/-- Equivalence between the hyperbolic constraint `lam^2 ≤ β * τ` (`β, τ ≥ 0`) and the
rotated second-order cone quadratic inequality `(2 * lam)^2 + (β - τ)^2 ≤ (β + τ)^2`
(Appendix D.1, `MyBib.tex:2011-2012`). -/
theorem hellinger_rsocp_cone_equiv (lam β τ : ℝ) :
    (0 ≤ β ∧ 0 ≤ τ ∧ lam ^ 2 ≤ β * τ) ↔
      (0 ≤ β ∧ 0 ≤ τ ∧ (2 * lam) ^ 2 + (β - τ) ^ 2 ≤ (β + τ) ^ 2) := by
  have hid : (2 * lam) ^ 2 + (β - τ) ^ 2 = (β + τ) ^ 2 + 4 * (lam ^ 2 - β * τ) := by ring
  constructor
  · rintro ⟨hβ, hτ, hquad⟩
    exact ⟨hβ, hτ, by linarith⟩
  · rintro ⟨hβ, hτ, hcone⟩
    exact ⟨hβ, hτ, by linarith⟩

/-- Equivalence between the hyperbolic constraint `lam^2 ≤ β * τ` (`β, τ ≥ 0`) and the
standard second-order cone norm inequality `√((2 * lam)^2 + (β - τ)^2) ≤ β + τ`
(Appendix D.1, `MyBib.tex:2011-2012`). -/
theorem hellinger_socp_norm_equiv (lam β τ : ℝ) :
    (0 ≤ β ∧ 0 ≤ τ ∧ lam ^ 2 ≤ β * τ) ↔
      (0 ≤ β ∧ 0 ≤ τ ∧ √((2 * lam) ^ 2 + (β - τ) ^ 2) ≤ β + τ) := by
  rw [hellinger_rsocp_cone_equiv]
  constructor
  · rintro ⟨hβ, hτ, hcone⟩
    refine ⟨hβ, hτ, Real.sqrt_le_iff.mpr ⟨by linarith, hcone⟩⟩
  · rintro ⟨hβ, hτ, hnorm⟩
    exact ⟨hβ, hτ, (Real.sqrt_le_iff.mp hnorm).2⟩

/-- Pointwise RSOCP reformulation of the squared Hellinger dual objective
`drDualObj hellingerPhi` at fixed `(z, c, lam, xi)` for all `0 ≤ lam`
(Appendix D.1, `MyBib.tex:1993-2009`). -/
theorem drDualObj_hellinger_eq_sInf_rsocp {τ ι : Type*} [Fintype τ] [Nonempty τ] [Fintype ι]
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) (δ γ : ℝ) (yhat z : ι → ℝ)
    (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (xi : ℝ) :
    drDualObj Optimization.hellingerPhi R ε δ γ yhat z c lam xi =
      sInf {val : EReal | ∃ β τv : τ → ℝ,
        Optimization.IsHellingerRSOCPFeasible (fun j ↦ R (dotProduct (ε j) z - c)) lam xi β τv ∧
        val = ((xi + (δ - 1) * lam +
          (Fintype.card τ : ℝ)⁻¹ * ∑ j, β j - γ * dotProduct yhat z : ℝ) : EReal)} := by
  rw [drDualObj_def, drDualRisk_def,
    Optimization.phiDivDualObj_hellinger_eq_sInf_rsocp uniformDist_pos uniformDist_sum_eq_one
      δ (fun j ↦ R (dotProduct (ε j) z - c)) hlam xi,
    sInf_sub_coe]
  congr 1
  ext val
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨β, τv, hfeas, rfl⟩, rfl⟩
    refine ⟨β, τv, hfeas, ?_⟩
    rw [← EReal.coe_sub]
    congr 1
    simp only [uniformDist_apply, ← Finset.mul_sum]
  · rintro ⟨β, τv, hfeas, rfl⟩
    refine ⟨_, ⟨β, τv, hfeas, rfl⟩, ?_⟩
    rw [← EReal.coe_sub]
    congr 1
    simp only [uniformDist_apply, ← Finset.mul_sum]

/-- Inner worst-case squared Hellinger RSOCP reformulation at fixed `(z, c)` for all `0 ≤ δ`
(Appendix D.1, `MyBib.tex:1993-2009`). -/
theorem drLayer_hellinger_inner_eq_sInf_rsocp {τ ι : Type*} [Fintype τ] [Nonempty τ] [Fintype ι]
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (γ : ℝ) (yhat z : ι → ℝ) (c : ℝ) :
    (⨆ p ∈ ambiguitySet Optimization.hellingerPhi δ,
        ((weightedDeviationObj R ε c z p : ℝ) : EReal)) - ((γ * dotProduct yhat z : ℝ) : EReal) =
      sInf {val : EReal | ∃ (lam xi : ℝ) (β τv : τ → ℝ),
        0 ≤ lam ∧
        Optimization.IsHellingerRSOCPFeasible (fun j ↦ R (dotProduct (ε j) z - c)) lam xi β τv ∧
        val = ((xi + (δ - 1) * lam +
          (Fintype.card τ : ℝ)⁻¹ * ∑ j, β j - γ * dotProduct yhat z : ℝ) : EReal)} := by
  have hinner := Optimization.iSup_phiDivAmbiguityBall_hellinger_eq_sInf_rsocp
    (hq_prob := ⟨fun j ↦ (uniformDist_pos j).le, uniformDist_sum_eq_one⟩)
    (hq_pos := uniformDist_pos) hδ (fun j ↦ R (dotProduct (ε j) z - c))
  have hobj : (⨆ p ∈ ambiguitySet Optimization.hellingerPhi δ,
      ((weightedDeviationObj R ε c z p : ℝ) : EReal)) =
      ⨆ p ∈ Optimization.phiDivAmbiguityBall Optimization.hellingerPhi (uniformDist τ) δ,
        ((∑ j, p j * R (dotProduct (ε j) z - c) : ℝ) : EReal) := rfl
  rw [hobj, hinner, sInf_sub_coe]
  congr 1
  ext val
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨lam, xi, β, τv, hlam, hfeas, rfl⟩, rfl⟩
    refine ⟨lam, xi, β, τv, hlam, hfeas, ?_⟩
    rw [← EReal.coe_sub]
    congr 1
    simp only [uniformDist_apply, ← Finset.mul_sum]
  · rintro ⟨lam, xi, β, τv, hlam, hfeas, rfl⟩
    refine ⟨_, ⟨lam, xi, β, τv, hlam, hfeas, rfl⟩, ?_⟩
    rw [← EReal.coe_sub]
    congr 1
    simp only [uniformDist_apply, ← Finset.mul_sum]

/-- Full joint RSOCP reformulation of the dualized squared Hellinger decision layer over
`z ∈ portfolioSimplex ι`, `lam ≥ 0`, `xi`, `c`, `β`, and `τv`
(Appendix D.1, `MyBib.tex:1993-2009`). -/
theorem drLayer_hellinger_full_eq_sInf_rsocp {τ ι : Type*} [Fintype τ] [Nonempty τ] [Fintype ι]
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) (δ γ : ℝ) (yhat : ι → ℝ) :
    (⨅ z ∈ portfolioSimplex ι, ⨅ c : ℝ, ⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ,
        drDualObj Optimization.hellingerPhi R ε δ γ yhat z c lam xi) =
      sInf {val : EReal | ∃ (z : ι → ℝ) (lam xi c : ℝ) (β τv : τ → ℝ),
        z ∈ portfolioSimplex ι ∧ 0 ≤ lam ∧
        Optimization.IsHellingerRSOCPFeasible (fun j ↦ R (dotProduct (ε j) z - c)) lam xi β τv ∧
        val = ((xi + (δ - 1) * lam +
          (Fintype.card τ : ℝ)⁻¹ * ∑ j, β j - γ * dotProduct yhat z : ℝ) : EReal)} := by
  have hinner : ∀ z : ι → ℝ,
      (⨅ c : ℝ, ⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ,
        drDualObj Optimization.hellingerPhi R ε δ γ yhat z c lam xi) =
      sInf {val : EReal | ∃ (lam xi c : ℝ) (β τv : τ → ℝ),
        0 ≤ lam ∧
        Optimization.IsHellingerRSOCPFeasible (fun j ↦ R (dotProduct (ε j) z - c)) lam xi β τv ∧
        val = ((xi + (δ - 1) * lam +
          (Fintype.card τ : ℝ)⁻¹ * ∑ j, β j - γ * dotProduct yhat z : ℝ) : EReal)} := by
    intro z
    refine le_antisymm ?_ ?_
    · refine le_sInf ?_
      rintro _ ⟨lam, xi, c, β, τv, hlam, hfeas, rfl⟩
      refine (iInf_le _ c).trans ((iInf₂_le lam hlam).trans ((iInf_le _ xi).trans ?_))
      rw [drDualObj_hellinger_eq_sInf_rsocp R ε δ γ yhat z c hlam xi]
      exact sInf_le ⟨β, τv, hfeas, rfl⟩
    · refine le_iInf fun c ↦ le_iInf₂ fun lam hlam ↦ le_iInf fun xi ↦ ?_
      rw [drDualObj_hellinger_eq_sInf_rsocp R ε δ γ yhat z c hlam xi]
      refine le_sInf ?_
      rintro _ ⟨β, τv, hfeas, rfl⟩
      exact sInf_le ⟨lam, xi, c, β, τv, hlam, hfeas, rfl⟩
  simp_rw [hinner]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨z, lam, xi, c, β, τv, hz, hlam, hfeas, rfl⟩
    exact (iInf₂_le z hz).trans (sInf_le ⟨lam, xi, c, β, τv, hlam, hfeas, rfl⟩)
  · refine le_iInf₂ fun z hz ↦ le_sInf ?_
    rintro _ ⟨lam, xi, c, β, τv, hlam, hfeas, rfl⟩
    exact sInf_le ⟨z, lam, xi, c, β, τv, hz, hlam, hfeas, rfl⟩

/-- Minimax-over-`c` to full RSOCP reformulation of the squared Hellinger decision layer
for all `0 ≤ δ` (Appendix D.1, `MyBib.tex:1993-2009`). -/
theorem drLayer_hellinger_minimax_c_eq_sInf_rsocp {τ ι : Type*} [Fintype τ] [Nonempty τ] [Fintype ι]
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (γ : ℝ) (yhat : ι → ℝ) :
    (⨅ z ∈ portfolioSimplex ι, ⨅ c : ℝ,
        ((⨆ p ∈ ambiguitySet Optimization.hellingerPhi δ,
          ((weightedDeviationObj R ε c z p : ℝ) : EReal)) -
            ((γ * dotProduct yhat z : ℝ) : EReal))) =
      sInf {val : EReal | ∃ (z : ι → ℝ) (lam xi c : ℝ) (β τv : τ → ℝ),
        z ∈ portfolioSimplex ι ∧ 0 ≤ lam ∧
        Optimization.IsHellingerRSOCPFeasible (fun j ↦ R (dotProduct (ε j) z - c)) lam xi β τv ∧
        val = ((xi + (δ - 1) * lam +
          (Fintype.card τ : ℝ)⁻¹ * ∑ j, β j - γ * dotProduct yhat z : ℝ) : EReal)} := by
  simp_rw [drLayer_hellinger_inner_eq_sInf_rsocp R ε hδ γ yhat]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨z, lam, xi, c, β, τv, hz, hlam, hfeas, rfl⟩
    exact (iInf₂_le z hz).trans ((iInf_le _ c).trans (sInf_le ⟨lam, xi, β, τv, hlam, hfeas, rfl⟩))
  · refine le_iInf₂ fun z hz ↦ le_iInf fun c ↦ le_sInf ?_
    rintro _ ⟨lam, xi, β, τv, hlam, hfeas, rfl⟩
    exact sInf_le ⟨z, lam, xi, c, β, τv, hz, hlam, hfeas, rfl⟩

end HellingerReformulation

/-! ### 2. Maximum squared Hellinger radius (Appendix E) -/

section HellingerMaxRadius

/-- Sharp upper bound `δ_max = 2 * (1 - 1 / √T)` on the squared Hellinger divergence from the
uniform distribution `uniformDist τ` to any probability distribution `p ∈ probSimplex τ`
(Appendix E, `MyBib.tex:2089-2091`). -/
theorem hellinger_max_radius_le {τ : Type*} [Fintype τ] [Nonempty τ]
    {p : τ → ℝ} (hp : p ∈ probSimplex τ) :
    Optimization.discretePhiDiv Optimization.hellingerPhi p (uniformDist τ) ≤
      ((2 * (1 - 1 / √(Fintype.card τ : ℝ)) : ℝ) : EReal) :=
  Optimization.discretePhiDiv_hellinger_uniform_le hp

/-- Attainment of the maximum squared Hellinger radius `2 * (1 - 1 / √T)` on `probSimplex τ`
(Appendix E, `MyBib.tex:2089-2091`). -/
theorem hellinger_max_radius_attained (τ : Type*) [Fintype τ] [Nonempty τ] :
    ∃ pStar ∈ probSimplex τ,
      Optimization.discretePhiDiv Optimization.hellingerPhi pStar (uniformDist τ) =
        ((2 * (1 - 1 / √(Fintype.card τ : ℝ)) : ℝ) : EReal) := by
  obtain ⟨pStar, hpStar, heq⟩ :=
    Optimization.exists_isGreatest_discretePhiDiv_hellinger_uniform (ι := τ)
  exact ⟨pStar, hpStar, heq⟩

/-- Positivity and strict ordering `0 < 0.05 * δ_max < 0.25 * δ_max < δ_max` of the Appendix E
initialization interval `[δ_lo, δ_up]` for `δ_max = 2 * (1 - 1 / √T)` whenever `2 ≤ T`
(Appendix E, `MyBib.tex:2094-2096`). -/
theorem hellinger_init_bounds_pos {τ : Type*} [Fintype τ] (hcard : 2 ≤ Fintype.card τ) :
    let δmax : ℝ := 2 * (1 - 1 / √(Fintype.card τ : ℝ))
    0 < 0.05 * δmax ∧ 0.05 * δmax < 0.25 * δmax ∧ 0.25 * δmax < δmax := by
  intro δmax
  have hT_gt_one : (1 : ℝ) < (Fintype.card τ : ℝ) := by
    have h2 : (2 : ℝ) ≤ (Fintype.card τ : ℝ) := Nat.ofNat_le_cast.mpr hcard
    linarith
  have hsqrt_gt_one : 1 < √(Fintype.card τ : ℝ) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  have hinv_lt_one : 1 / √(Fintype.card τ : ℝ) < 1 :=
    (div_lt_one (zero_lt_one.trans hsqrt_gt_one)).mpr hsqrt_gt_one
  have hδmax_pos : 0 < δmax := by
    dsimp [δmax]
    linarith
  exact ⟨by linarith, by linarith, by linarith⟩

end HellingerMaxRadius

/-! ### 3. Total variation divergence and LP reformulation (Appendix D.2) -/

section VariationReformulation

/-- Closed-form total variation divergence `I_φ^V(p, q) = ∑ j, |p j - q j|` for `p ≥ 0` and
`q > 0` (Appendix D.2, `MyBib.tex:2021-2024`). -/
theorem variationDivergence_eq_sum_abs {τ : Type*} [Fintype τ]
    {p q : τ → ℝ} (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 < q j) :
    Optimization.discretePhiDiv Optimization.variationPhi p q =
      ((∑ j, |p j - q j| : ℝ) : EReal) := by
  rw [Optimization.discretePhiDiv_apply, coe_finset_sum_tr]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdiv_nn : 0 ≤ p j / q j := div_nonneg (hp j) (hq j).le
  rw [Optimization.variationPhi_of_nonneg hdiv_nn, ← EReal.coe_mul]
  congr 1
  calc
    q j * |p j / q j - 1| = |q j| * |p j / q j - 1| := by rw [abs_of_pos (hq j)]
    _ = |q j * (p j / q j - 1)| := (abs_mul _ _).symm
    _ = |p j - q j| := by
          congr 1
          rw [mul_sub, mul_div_cancel₀ _ (hq j).ne', mul_one]

/-- Fenchel conjugate of the total variation generator `φ_V(w) = |w - 1|` on `[0, ∞)`
(Appendix D.2, `MyBib.tex:2031-2036`). -/
theorem variation_conjugate_formula (s : ℝ) :
    Optimization.posFenchelConjugate Optimization.variationPhi s =
      if s ≤ -1 then ((-1 : ℝ) : EReal) else if s ≤ 1 then (s : EReal) else ⊤ :=
  Optimization.posFenchelConjugate_variationPhi s

/-- Perspective conjugate of `φ_V` for all `0 ≤ lam`. -/
theorem variation_perspConjugate_formula {lam : ℝ} (hlam : 0 ≤ lam) (w : ℝ) :
    Optimization.posPerspConjugate Optimization.variationPhi lam w =
      if w ≤ lam then ((max (-lam) w : ℝ) : EReal) else ⊤ :=
  Optimization.posPerspConjugate_variationPhi hlam w

/-- Pointwise LP reformulation of the total variation dual objective `drDualObj variationPhi`
at fixed `(z, c, lam, xi)` for all `0 ≤ lam` (Appendix D.2, `MyBib.tex:2041-2055`). -/
theorem drDualObj_variation_eq_sInf_lp {τ ι : Type*} [Fintype τ] [Nonempty τ] [Fintype ι]
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) (δ γ : ℝ) (yhat z : ι → ℝ)
    (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (xi : ℝ) :
    drDualObj Optimization.variationPhi R ε δ γ yhat z c lam xi =
      sInf {val : EReal | ∃ β : τ → ℝ,
        Optimization.IsVariationLPFeasible (fun j ↦ R (dotProduct (ε j) z - c)) lam xi β ∧
        val = ((xi + δ * lam +
          (Fintype.card τ : ℝ)⁻¹ * ∑ j, β j - γ * dotProduct yhat z : ℝ) : EReal)} := by
  rw [drDualObj_def, drDualRisk_def,
    Optimization.phiDivDualObj_variation_eq_sInf_lp uniformDist_pos
      δ (fun j ↦ R (dotProduct (ε j) z - c)) hlam xi,
    sInf_sub_coe]
  congr 1
  ext val
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨β, hfeas, rfl⟩, rfl⟩
    refine ⟨β, hfeas, ?_⟩
    rw [← EReal.coe_sub]
    congr 1
    simp only [uniformDist_apply, ← Finset.mul_sum]
  · rintro ⟨β, hfeas, rfl⟩
    refine ⟨_, ⟨β, hfeas, rfl⟩, ?_⟩
    rw [← EReal.coe_sub]
    congr 1
    simp only [uniformDist_apply, ← Finset.mul_sum]

/-- Inner worst-case total variation LP reformulation at fixed `(z, c)` for all `0 ≤ δ`
(Appendix D.2, `MyBib.tex:2041-2055`). -/
theorem drLayer_variation_inner_eq_sInf_lp {τ ι : Type*} [Fintype τ] [Nonempty τ] [Fintype ι]
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (γ : ℝ) (yhat z : ι → ℝ) (c : ℝ) :
    (⨆ p ∈ ambiguitySet Optimization.variationPhi δ,
        ((weightedDeviationObj R ε c z p : ℝ) : EReal)) - ((γ * dotProduct yhat z : ℝ) : EReal) =
      sInf {val : EReal | ∃ (lam xi : ℝ) (β : τ → ℝ),
        0 ≤ lam ∧
        Optimization.IsVariationLPFeasible (fun j ↦ R (dotProduct (ε j) z - c)) lam xi β ∧
        val = ((xi + δ * lam +
          (Fintype.card τ : ℝ)⁻¹ * ∑ j, β j - γ * dotProduct yhat z : ℝ) : EReal)} := by
  have hinner := Optimization.iSup_phiDivAmbiguityBall_variation_eq_sInf_lp
    (hq_prob := ⟨fun j ↦ (uniformDist_pos j).le, uniformDist_sum_eq_one⟩)
    (hq_pos := uniformDist_pos) hδ (fun j ↦ R (dotProduct (ε j) z - c))
  have hobj : (⨆ p ∈ ambiguitySet Optimization.variationPhi δ,
      ((weightedDeviationObj R ε c z p : ℝ) : EReal)) =
      ⨆ p ∈ Optimization.phiDivAmbiguityBall Optimization.variationPhi (uniformDist τ) δ,
        ((∑ j, p j * R (dotProduct (ε j) z - c) : ℝ) : EReal) := rfl
  rw [hobj, hinner, sInf_sub_coe]
  congr 1
  ext val
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨lam, xi, β, hlam, hfeas, rfl⟩, rfl⟩
    refine ⟨lam, xi, β, hlam, hfeas, ?_⟩
    rw [← EReal.coe_sub]
    congr 1
    simp only [uniformDist_apply, ← Finset.mul_sum]
  · rintro ⟨lam, xi, β, hlam, hfeas, rfl⟩
    refine ⟨_, ⟨lam, xi, β, hlam, hfeas, rfl⟩, ?_⟩
    rw [← EReal.coe_sub]
    congr 1
    simp only [uniformDist_apply, ← Finset.mul_sum]

/-- Full joint LP reformulation of the dualized total variation decision layer over
`z ∈ portfolioSimplex ι`, `lam ≥ 0`, `xi`, `c`, and `β`
(Appendix D.2, `MyBib.tex:2041-2055`). -/
theorem drLayer_variation_full_eq_sInf_lp {τ ι : Type*} [Fintype τ] [Nonempty τ] [Fintype ι]
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) (δ γ : ℝ) (yhat : ι → ℝ) :
    (⨅ z ∈ portfolioSimplex ι, ⨅ c : ℝ, ⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ,
        drDualObj Optimization.variationPhi R ε δ γ yhat z c lam xi) =
      sInf {val : EReal | ∃ (z : ι → ℝ) (lam xi c : ℝ) (β : τ → ℝ),
        z ∈ portfolioSimplex ι ∧ 0 ≤ lam ∧
        Optimization.IsVariationLPFeasible (fun j ↦ R (dotProduct (ε j) z - c)) lam xi β ∧
        val = ((xi + δ * lam +
          (Fintype.card τ : ℝ)⁻¹ * ∑ j, β j - γ * dotProduct yhat z : ℝ) : EReal)} := by
  have hinner : ∀ z : ι → ℝ,
      (⨅ c : ℝ, ⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ,
        drDualObj Optimization.variationPhi R ε δ γ yhat z c lam xi) =
      sInf {val : EReal | ∃ (lam xi c : ℝ) (β : τ → ℝ),
        0 ≤ lam ∧
        Optimization.IsVariationLPFeasible (fun j ↦ R (dotProduct (ε j) z - c)) lam xi β ∧
        val = ((xi + δ * lam +
          (Fintype.card τ : ℝ)⁻¹ * ∑ j, β j - γ * dotProduct yhat z : ℝ) : EReal)} := by
    intro z
    refine le_antisymm ?_ ?_
    · refine le_sInf ?_
      rintro _ ⟨lam, xi, c, β, hlam, hfeas, rfl⟩
      refine (iInf_le _ c).trans ((iInf₂_le lam hlam).trans ((iInf_le _ xi).trans ?_))
      rw [drDualObj_variation_eq_sInf_lp R ε δ γ yhat z c hlam xi]
      exact sInf_le ⟨β, hfeas, rfl⟩
    · refine le_iInf fun c ↦ le_iInf₂ fun lam hlam ↦ le_iInf fun xi ↦ ?_
      rw [drDualObj_variation_eq_sInf_lp R ε δ γ yhat z c hlam xi]
      refine le_sInf ?_
      rintro _ ⟨β, hfeas, rfl⟩
      exact sInf_le ⟨lam, xi, c, β, hlam, hfeas, rfl⟩
  simp_rw [hinner]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨z, lam, xi, c, β, hz, hlam, hfeas, rfl⟩
    exact (iInf₂_le z hz).trans (sInf_le ⟨lam, xi, c, β, hlam, hfeas, rfl⟩)
  · refine le_iInf₂ fun z hz ↦ le_sInf ?_
    rintro _ ⟨lam, xi, c, β, hlam, hfeas, rfl⟩
    exact sInf_le ⟨z, lam, xi, c, β, hz, hlam, hfeas, rfl⟩

/-- Minimax-over-`c` to full LP reformulation of the total variation decision layer
for all `0 ≤ δ` (Appendix D.2, `MyBib.tex:2041-2055`). -/
theorem drLayer_variation_minimax_c_eq_sInf_lp {τ ι : Type*} [Fintype τ] [Nonempty τ] [Fintype ι]
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (γ : ℝ) (yhat : ι → ℝ) :
    (⨅ z ∈ portfolioSimplex ι, ⨅ c : ℝ,
        ((⨆ p ∈ ambiguitySet Optimization.variationPhi δ,
          ((weightedDeviationObj R ε c z p : ℝ) : EReal)) -
            ((γ * dotProduct yhat z : ℝ) : EReal))) =
      sInf {val : EReal | ∃ (z : ι → ℝ) (lam xi c : ℝ) (β : τ → ℝ),
        z ∈ portfolioSimplex ι ∧ 0 ≤ lam ∧
        Optimization.IsVariationLPFeasible (fun j ↦ R (dotProduct (ε j) z - c)) lam xi β ∧
        val = ((xi + δ * lam +
          (Fintype.card τ : ℝ)⁻¹ * ∑ j, β j - γ * dotProduct yhat z : ℝ) : EReal)} := by
  simp_rw [drLayer_variation_inner_eq_sInf_lp R ε hδ γ yhat]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨z, lam, xi, c, β, hz, hlam, hfeas, rfl⟩
    exact (iInf₂_le z hz).trans ((iInf_le _ c).trans (sInf_le ⟨lam, xi, β, hlam, hfeas, rfl⟩))
  · refine le_iInf₂ fun z hz ↦ le_iInf fun c ↦ le_sInf ?_
    rintro _ ⟨lam, xi, β, hlam, hfeas, rfl⟩
    exact sInf_le ⟨z, lam, xi, c, β, hz, hlam, hfeas, rfl⟩

end VariationReformulation

/-! ### 4. Concrete two-scenario RSOCP and LP witness -/

section TractableWitness

/-- Concrete non-degenerate two-asset, two-scenario witness (`τ = Fin 2`, `ι = Fin 2`)
verifying portfolio simplex membership, Hellinger RSOCP feasibility and exact objective value
`22 / 25`, and total variation LP feasibility and exact objective value `13 / 20`. -/
theorem tractable_reformulations_witness :
    let R : ℝ → ℝ := fun x ↦ x
    let ε : Fin 2 → Fin 2 → ℝ := ![ ![0, 0], ![1, 1] ]
    let z : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let yhat : Fin 2 → ℝ := ![1, 0]
    let γ : ℝ := 1 / 5
    let βH : Fin 2 → ℝ := ![7 / 150, 49 / 150]
    let τH : Fin 2 → ℝ := ![7 / 6, 1 / 6]
    let βV : Fin 2 → ℝ := ![-1 / 2, 1 / 2]
    z ∈ portfolioSimplex (Fin 2) ∧
      Optimization.IsHellingerRSOCPFeasible
        (fun j ↦ R (dotProduct (ε j) z - 0)) (7 / 30) (14 / 15) βH τH ∧
      ((14 / 15 + (2 / 5 - 1) * (7 / 30) +
          (Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ j, βH j - γ * dotProduct yhat z : ℝ) : EReal) =
        ((22 / 25 : ℝ) : EReal) ∧
      ((⨆ p ∈ ambiguitySet Optimization.hellingerPhi (2 / 5),
          ((weightedDeviationObj R ε 0 z p : ℝ) : EReal)) - ((γ * dotProduct yhat z : ℝ) : EReal)) =
        ((22 / 25 : ℝ) : EReal) ∧
      Optimization.IsVariationLPFeasible
        (fun j ↦ R (dotProduct (ε j) z - 0)) (1 / 2) (1 / 2) βV ∧
      ((1 / 2 + (1 / 2) * (1 / 2) +
          (Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ j, βV j - γ * dotProduct yhat z : ℝ) : EReal) =
        ((13 / 20 : ℝ) : EReal) ∧
      ((⨆ p ∈ ambiguitySet Optimization.variationPhi (1 / 2),
          ((weightedDeviationObj R ε 0 z p : ℝ) : EReal)) - ((γ * dotProduct yhat z : ℝ) : EReal)) =
        ((13 / 20 : ℝ) : EReal) := by
  intro R ε z yhat γ βH τH βV
  have hz_mem : z ∈ portfolioSimplex (Fin 2) := by
    refine ⟨fun i ↦ ?_, by simp [z, Fin.sum_univ_two]; norm_num⟩
    fin_cases i <;> norm_num [z]
  have hu_eq : (fun j : Fin 2 ↦ R (dotProduct (ε j) z - 0)) = ![0, 1] := by
    ext j
    fin_cases j <;> simp [R, ε, z, dotProduct, Fin.sum_univ_two]; norm_num
  have hu_apply : ∀ j : Fin 2, R (dotProduct (ε j) z - 0) = (![0, 1] : Fin 2 → ℝ) j :=
    fun j ↦ congr_fun hu_eq j
  have hret_eq : γ * dotProduct yhat z = 1 / 10 := by
    simp only [γ, yhat, z, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hH_feas : Optimization.IsHellingerRSOCPFeasible
      (fun j ↦ R (dotProduct (ε j) z - 0)) (7 / 30) (14 / 15) βH τH := by
    rw [hu_eq]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;>
      fin_cases j <;> norm_num [βH, τH]
  have hH_obj :
      ((14 / 15 + (2 / 5 - 1) * (7 / 30) +
          (Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ j, βH j - γ * dotProduct yhat z : ℝ) : EReal) =
        ((22 / 25 : ℝ) : EReal) := by
    rw [hret_eq]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, βH]
    norm_num
  have hH_sup :
      ((⨆ p ∈ ambiguitySet Optimization.hellingerPhi (2 / 5),
          ((weightedDeviationObj R ε 0 z p : ℝ) : EReal)) - ((γ * dotProduct yhat z : ℝ) : EReal)) =
        ((22 / 25 : ℝ) : EReal) := by
    have hw := Optimization.hellinger_dro_fin2_witness
    dsimp only at hw
    have hunif : uniformDist (Fin 2) = ![1 / 2, 1 / 2] := by
      ext j
      fin_cases j <;> simp [uniformDist_apply]
    have hsup1 : (⨆ p ∈ ambiguitySet Optimization.hellingerPhi (2 / 5),
        ((weightedDeviationObj R ε 0 z p : ℝ) : EReal)) = ((49 / 50 : ℝ) : EReal) := by
      have heq : (⨆ p ∈ ambiguitySet Optimization.hellingerPhi (2 / 5),
          ((weightedDeviationObj R ε 0 z p : ℝ) : EReal)) =
          ⨆ p ∈ Optimization.phiDivAmbiguityBall Optimization.hellingerPhi
            (![1 / 2, 1 / 2] : Fin 2 → ℝ) (2 / 5),
            ((∑ j, p j * (![0, 1] : Fin 2 → ℝ) j : ℝ) : EReal) := by
        change (⨆ p ∈ Optimization.phiDivAmbiguityBall Optimization.hellingerPhi
            (uniformDist (Fin 2)) (2 / 5),
            ((weightedDeviationObj R ε 0 z p : ℝ) : EReal)) = _
        simp only [hunif, weightedDeviationObj_apply]
        simp_rw [hu_apply]
      rw [heq, hw.2.2.2.2.1]
    rw [hsup1, hret_eq, ← EReal.coe_sub]
    norm_num
  have hV_feas : Optimization.IsVariationLPFeasible
      (fun j ↦ R (dotProduct (ε j) z - 0)) (1 / 2) (1 / 2) βV := by
    rw [hu_eq]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;>
      fin_cases j <;> norm_num [βV]
  have hV_obj :
      ((1 / 2 + (1 / 2) * (1 / 2) +
          (Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ j, βV j - γ * dotProduct yhat z : ℝ) : EReal) =
        ((13 / 20 : ℝ) : EReal) := by
    rw [hret_eq]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, βV]
    norm_num
  have hV_sup :
      ((⨆ p ∈ ambiguitySet Optimization.variationPhi (1 / 2),
          ((weightedDeviationObj R ε 0 z p : ℝ) : EReal)) - ((γ * dotProduct yhat z : ℝ) : EReal)) =
        ((13 / 20 : ℝ) : EReal) := by
    have hw := Optimization.variation_dro_fin2_witness
    dsimp only at hw
    have hunif : uniformDist (Fin 2) = ![1 / 2, 1 / 2] := by
      ext j
      fin_cases j <;> simp [uniformDist_apply]
    have hsup1 : (⨆ p ∈ ambiguitySet Optimization.variationPhi (1 / 2),
        ((weightedDeviationObj R ε 0 z p : ℝ) : EReal)) = ((3 / 4 : ℝ) : EReal) := by
      have heq : (⨆ p ∈ ambiguitySet Optimization.variationPhi (1 / 2),
          ((weightedDeviationObj R ε 0 z p : ℝ) : EReal)) =
          ⨆ p ∈ Optimization.phiDivAmbiguityBall Optimization.variationPhi
            (![1 / 2, 1 / 2] : Fin 2 → ℝ) (1 / 2),
            ((∑ j, p j * (![0, 1] : Fin 2 → ℝ) j : ℝ) : EReal) := by
        change (⨆ p ∈ Optimization.phiDivAmbiguityBall Optimization.variationPhi
            (uniformDist (Fin 2)) (1 / 2),
            ((weightedDeviationObj R ε 0 z p : ℝ) : EReal)) = _
        simp only [hunif, weightedDeviationObj_apply]
        simp_rw [hu_apply]
      rw [heq, hw.2.2.2.2.1]
    rw [hsup1, hret_eq, ← EReal.coe_sub]
    norm_num
  exact ⟨hz_mem, hH_feas, hH_obj, hH_sup, hV_feas, hV_obj, hV_sup⟩

end TractableWitness

end Papers.arxiv_2206_05134

end
