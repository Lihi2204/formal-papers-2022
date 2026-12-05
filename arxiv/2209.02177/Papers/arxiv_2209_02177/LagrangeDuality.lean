module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: The Hung Tran, Ewa Bednarczuk, "Duality for
   Composite Optimization Problem within the Framework of Abstract Convexity", arXiv:2209.02177v1,
   https://arxiv.org/abs/2209.02177v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02177.Preliminaries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.EReal.Operations

/-!
# Lagrange Duality and the Intersection Property (`arXiv:2209.02177`, Section 6)

Formalizes Section 6 of The Hung Tran and Ewa Bednarczuk, *Duality for Composite Optimization
Problem within the Framework of Abstract Convexity* (`arXiv:2209.02177`), including the Lagrangian
primal-dual pair, weak duality, characterizations of zero duality gap via the intersection
property, lower semicontinuity of the optimal value function, and sharp repairs with explicit
counterexamples where the compiled statements omit boundary hypotheses.

## Main declarations

* Definitions & bridges: `lagrangian`, `lagrangeDualVal`, `lagrangePrimalVal`, `optValFun`,
  `LagrangeHasIntersectionProp`, `lagrangePrimalVal_eq_iInf_biconjugate`,
  `lagrangePrimalVal_le_primalVal`, `lagrangeDualVal_eq_dualVal`, `lagrangian_concave_second`.
* Section 6 theorems & repairs: `lagrangeDualVal_le_lagrangePrimalVal` (Theorem 6.1),
  `isPhiConvexAt_of_primal_eq_lagrangePrimal_of_isMin` (Proposition 6.2),
  `lagrangeZeroGap_iff_intersectionProperty`, `thm_intersection_id` (Theorem 6.3),
  `intersectionProperty_iff_exists_convexComb_ge` (Lemma 6.4),
  `intersectionProperty_of_epsSubdiff`, `epsSubdiff_of_intersectionProperty`,
  `lowerSemicontinuousAt_optValFun_of_intersectionProperty`,
  `intersectionProperty_of_optValFun_phiConvexAt_zero` (Theorem 6.5),
  `lagrangeZeroGap_iff_intersectionProperty_of_cpEqLp` (Proposition 6.6),
  `cpEqLp_iff_forall_eps_exists_lt` (Lemma 6.7), `cor_lagrangeBest_ii_iff_iii`,
  `cor_lagrangeBest_ii_to_i`, `cor_lagrangeBest_repaired_tfae` (Corollary 6.8),
  `lagrangeZeroGap_of_support_witness` (Proposition 6.9),
  `zeroDualityGap_of_support_witness_nonpos` (Remark following Proposition 6.9).
* Counterexamples: `prop_lagrangePrimal_isPhiConvexAt_counterexample`,
  `thm_lagrangeIntersection_ii_to_i_counterexample`,
  `thm_lagrangeIntersection_ii_to_iii_counterexample`,
  `thm_lagrangeIntersection_iii_to_ii_counterexample`,
  `lemma_cpEqLp_zero_eps_counterexample`, `lemma_cpEqLp_bot_counterexample`,
  `cor_lagrangeBest_i_to_iii_counterexample`.

## Source correspondence

Corresponds to `paper3_main.tex` (`arXiv:2209.02177`, Section 6,
labels `\label{eq:Lagrangian}`, `\label{prob:LD}`, `\label{prob:LP}`,
`\label{thm:Lagrange weak dual}`, Proposition 6.2, `\label{thm:intersection-1}`,
`\label{lm:intersection prop}`, `\label{thm:Lagrange intersection}`, `\label{prop:intersection-1}`,
`\label{lm:LP intersection prop 2}`, `\label{cor:Lagrange zero gap best}`, and
`\label{prop:new intersection}`). Explicit counterexamples and sharp repairs are formalized for
Proposition 6.2 (`f x₀ = ⊤`), Theorem 6.5 `(ii) ⇒ (i)` (`val(CP) = -∞`), `(ii) ⇒ (iii)`
(non-uniform lower semicontinuity of `Ψ`), `(iii) ⇒ (ii)` (nonconvex `f`), Lemma 6.7 (`ε = 0` and
`val(CP) = -∞`), and Corollary 6.8 `(i) ⇒ (iii)`.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2209_02177

/-! ### Section 6.1: Construction of Lagrangian Primal-Dual Problems -/

section DefinitionsAndBridges

variable {X Y : Type*}

/-- The abstract Lagrangian `ℒ(x, ψ) = f(x) + ψ(L x) - g^*(ψ)` (`\label{eq:Lagrangian}`). -/
def lagrangian (f : X → EReal) (g : Y → EReal) (L : X → Y) (x : X) (ψ : Y → ℝ) : EReal :=
  f x + (ψ (L x) : EReal) - Convex.phiConjugate g ψ

/-- Definitional expansion of `lagrangian`. -/
theorem lagrangian_def (f : X → EReal) (g : Y → EReal) (L : X → Y) (x : X) (ψ : Y → ℝ) :
    lagrangian f g L x ψ = f x + (ψ (L x) : EReal) - Convex.phiConjugate g ψ := by
  unfold lagrangian; rfl

/-- The Lagrangian dual value `val(LD) = ⨆ ψ ∈ Ψ, ⨅ x, ℒ(x, ψ)` (`\label{prob:LD}`). -/
def lagrangeDualVal (f : X → EReal) (g : Y → EReal) (L : X → Y) (Ψ : Set (Y → ℝ)) : EReal :=
  ⨆ ψ ∈ Ψ, ⨅ x : X, lagrangian f g L x ψ

/-- Definitional expansion of `lagrangeDualVal`. -/
theorem lagrangeDualVal_def (f : X → EReal) (g : Y → EReal) (L : X → Y) (Ψ : Set (Y → ℝ)) :
    lagrangeDualVal f g L Ψ = ⨆ ψ ∈ Ψ, ⨅ x : X, lagrangian f g L x ψ := by
  unfold lagrangeDualVal; rfl

/-- The Lagrangian primal value `val(LP) = ⨅ x, ⨆ ψ ∈ Ψ, ℒ(x, ψ)` (`\label{prob:LP}`). -/
def lagrangePrimalVal (f : X → EReal) (g : Y → EReal) (L : X → Y) (Ψ : Set (Y → ℝ)) : EReal :=
  ⨅ x : X, ⨆ ψ ∈ Ψ, lagrangian f g L x ψ

/-- Definitional expansion of `lagrangePrimalVal`. -/
theorem lagrangePrimalVal_def (f : X → EReal) (g : Y → EReal) (L : X → Y) (Ψ : Set (Y → ℝ)) :
    lagrangePrimalVal f g L Ψ = ⨅ x : X, ⨆ ψ ∈ Ψ, lagrangian f g L x ψ := by
  unfold lagrangePrimalVal; rfl

/-- The optimal value function `V(y) = ⨅ x, β(x, y)` (Section 6.2). -/
def optValFun [Add Y] (f : X → EReal) (g : Y → EReal) (L : X → Y) (y : Y) : EReal :=
  ⨅ x : X, perturbFun f g L x y

/-- Definitional expansion of `optValFun`. -/
theorem optValFun_def [Add Y] (f : X → EReal) (g : Y → EReal) (L : X → Y) (y : Y) :
    optValFun f g L y = ⨅ x : X, perturbFun f g L x y := by
  unfold optValFun; rfl

/-- The Lagrangian intersection property for `(f, g, L, Φ, Ψ)`: for every real `α < val(LP)`,
there exist `ψ₁, ψ₂ ∈ Ψ` and `Φ`-minorants `φ₁ ≤ ℒ(·, ψ₁)`, `φ₂ ≤ ℒ(·, ψ₂)` having the
intersection property at level `α` (`\label{thm:intersection-1}`,
`\label{thm:Lagrange intersection}`). -/
def LagrangeHasIntersectionProp (f : X → EReal) (g : Y → EReal) (L : X → Y)
    (Φ : Set (X → ℝ)) (Ψ : Set (Y → ℝ)) : Prop :=
  ∀ α : ℝ, (α : EReal) < lagrangePrimalVal f g L Ψ →
    ∃ ψ₁ ∈ Ψ, ∃ ψ₂ ∈ Ψ,
      ∃ φ₁ ∈ Convex.phiSupport Φ (fun x ↦ lagrangian f g L x ψ₁),
      ∃ φ₂ ∈ Convex.phiSupport Φ (fun x ↦ lagrangian f g L x ψ₂),
        Convex.HasIntersectionProperty φ₁ φ₂ α

/-- Definitional expansion of `LagrangeHasIntersectionProp`. -/
theorem lagrangeHasIntersectionProp_def (f : X → EReal) (g : Y → EReal) (L : X → Y)
    (Φ : Set (X → ℝ)) (Ψ : Set (Y → ℝ)) :
    LagrangeHasIntersectionProp f g L Φ Ψ ↔
      ∀ α : ℝ, (α : EReal) < lagrangePrimalVal f g L Ψ →
        ∃ ψ₁ ∈ Ψ, ∃ ψ₂ ∈ Ψ,
          ∃ φ₁ ∈ Convex.phiSupport Φ (fun x ↦ lagrangian f g L x ψ₁),
          ∃ φ₂ ∈ Convex.phiSupport Φ (fun x ↦ lagrangian f g L x ψ₂),
            Convex.HasIntersectionProperty φ₁ φ₂ α := Iff.rfl

/-- Helper: adding a finite real on the left commutes with `⨆` in `EReal`. -/
private theorem ereal_iSup_coe_add {ι : Sort*} (r : ℝ) (h : ι → EReal) :
    (⨆ i, ((r : EReal) + h i)) = (r : EReal) + ⨆ i, h i := by
  have hsub (a : EReal) : (r : EReal) + a = a - ((-r : ℝ) : EReal) := by
    cases a with
    | bot => simp [sub_eq_add_neg]
    | top => simp [sub_eq_add_neg]
    | coe s => norm_cast; ring
  simp_rw [hsub]
  rw [EReal.iSup_sub_coe]

/-- Helper: `f x + g^{**}_Ψ(L x) = ⨆ ψ ∈ Ψ, ℒ(x, ψ)` whenever `f x ≠ ⊥`. -/
private theorem iSup_lagrangian_eq_add_phiBiconjugate {f : X → EReal} {g : Y → EReal}
    {L : X → Y} {Ψ : Set (Y → ℝ)} {x : X} (hx : f x ≠ ⊥) :
    (⨆ ψ ∈ Ψ, lagrangian f g L x ψ) = f x + Convex.phiBiconjugate Ψ g (L x) := by
  rw [Convex.phiBiconjugate_def]
  cases hfx : f x with
  | bot => exact absurd hfx hx
  | coe r =>
    have hpt (ψ : Y → ℝ) :
        lagrangian f g L x ψ = (r : EReal) + ((ψ (L x) : EReal) - Convex.phiConjugate g ψ) := by
      rw [lagrangian_def, hfx]
      cases Convex.phiConjugate g ψ with
      | bot => simp [sub_eq_add_neg]
      | top => simp [sub_eq_add_neg]
      | coe c => norm_cast; ring
    simp_rw [hpt, ereal_iSup_coe_add]
  | top =>
    by_cases hne : ∃ ψ ∈ Ψ, Convex.phiConjugate g ψ ≠ ⊤
    · obtain ⟨ψ₀, hψ₀, hconj⟩ := hne
      have hterm_top : lagrangian f g L x ψ₀ = ⊤ := by
        rw [lagrangian_def, hfx, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        cases hc : Convex.phiConjugate g ψ₀ with
        | top => exact absurd hc hconj
        | bot => simp [sub_eq_add_neg]
        | coe c => simp [sub_eq_add_neg]
      have hbi_ne : (⨆ ψ ∈ Ψ, ((ψ (L x) : EReal) - Convex.phiConjugate g ψ)) ≠ ⊥ := by
        have hlt : (⊥ : EReal) < (ψ₀ (L x) : EReal) - Convex.phiConjugate g ψ₀ := by
          cases hc : Convex.phiConjugate g ψ₀ with
          | top => exact absurd hc hconj
          | bot => simp [sub_eq_add_neg]
          | coe c => rw [← EReal.coe_sub]; exact EReal.bot_lt_coe _
        exact ne_of_gt (hlt.trans_le
          (le_biSup (fun ψ : Y → ℝ ↦ (ψ (L x) : EReal) - Convex.phiConjugate g ψ) hψ₀))
      rw [EReal.top_add_of_ne_bot hbi_ne]
      exact le_antisymm le_top (hterm_top ▸ le_biSup (fun ψ : Y → ℝ ↦ lagrangian f g L x ψ) hψ₀)
    · push Not at hne
      have hlhs : (⨆ ψ ∈ Ψ, lagrangian f g L x ψ) = ⊥ := by
        refine le_antisymm (iSup₂_le fun ψ hψ ↦ ?_) bot_le
        rw [lagrangian_def, hne ψ hψ, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
      have hrhs : (⨆ ψ ∈ Ψ, ((ψ (L x) : EReal) - Convex.phiConjugate g ψ)) = ⊥ := by
        refine le_antisymm (iSup₂_le fun ψ hψ ↦ ?_) bot_le
        rw [hne ψ hψ, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
      rw [hlhs, hrhs, EReal.add_bot]

/-- Bridge identity (Section 6.1): `val(LP) = ⨅ x, (f x + g^{**}_Ψ (L x))`. -/
theorem lagrangePrimalVal_eq_iInf_biconjugate {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (L : X → Y) (Ψ : Set (Y → ℝ)) :
    lagrangePrimalVal f g L Ψ = ⨅ x : X, (f x + Convex.phiBiconjugate Ψ g (L x)) := by
  rw [lagrangePrimalVal_def]
  exact iInf_congr fun x ↦ iSup_lagrangian_eq_add_phiBiconjugate (hf_bot x)

/-- Bridge inequality (Section 6.1): `val(LP) ≤ val(CP)`. -/
theorem lagrangePrimalVal_le_primalVal {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (L : X → Y) (Ψ : Set (Y → ℝ)) :
    lagrangePrimalVal f g L Ψ ≤ primalVal f g L := by
  rw [lagrangePrimalVal_eq_iInf_biconjugate hf_bot, primalVal_def]
  exact iInf_mono fun x ↦ add_le_add le_rfl (Convex.phiBiconjugate_le Ψ hg_bot (L x))

/-- Bridge identity (Section 6.1): the Lagrange dual value coincides with the conjugate dual value
`val(LD) = val(DCP)` for proper `f, g` on an additive group `Y`. -/
theorem lagrangeDualVal_eq_dualVal [AddCommGroup Y] [Nonempty X] {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥)
    (hf_prop : Convex.IsProper f) (hg_prop : Convex.IsProper g)
    (L : X → Y) (Ψ : Set (Y → ℝ)) :
    lagrangeDualVal f g L Ψ = dualVal f g L Ψ := by
  rw [lagrangeDualVal_def, dualVal_def]
  refine iSup_congr fun ψ ↦ iSup_congr fun _ ↦ ?_
  rw [neg_couplingConjugate_zero_eq hf_bot hg_bot hf_prop hg_prop L ψ, Convex.phiConjugate_zero,
    neg_neg]
  simp_rw [lagrangian_def]
  cases hc : Convex.phiConjugate g ψ with
  | bot => exact absurd hc (hg_prop.phiConjugate_ne_bot ψ)
  | coe r => exact EReal.iInf_sub_coe (fun x ↦ f x + (ψ (L x) : EReal)) r
  | top =>
    simp only [sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
    exact ciInf_const

/-- Concavity of the Lagrangian in its dual variable `ψ` (Section 6.2,
`\label{eq:Lagrange intersection 3}`). -/
theorem lagrangian_concave_second {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_prop : Convex.IsProper g) (L : X → Y) (x : X)
    (ψ₁ ψ₂ : Y → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (t : EReal) * lagrangian f g L x ψ₁ + ((1 - t : ℝ) : EReal) * lagrangian f g L x ψ₂ ≤
      lagrangian f g L x (fun y ↦ t * ψ₁ y + (1 - t) * ψ₂ y) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simp
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have hconv := Convex.phiConjugate_convexComb_le g ψ₁ ψ₂ ht.1 ht.2
  have hc_ne_bot := hg_prop.phiConjugate_ne_bot (fun y ↦ t * ψ₁ y + (1 - t) * ψ₂ y)
  rw [lagrangian_def, lagrangian_def, lagrangian_def]
  cases hc1 : Convex.phiConjugate g ψ₁ with
  | bot => exact absurd hc1 (hg_prop.phiConjugate_ne_bot ψ₁)
  | top =>
    rw [sub_eq_add_neg _ ⊤, EReal.neg_top, EReal.add_bot, EReal.coe_mul_bot_of_pos ht0,
      EReal.bot_add]
    exact bot_le
  | coe c1 =>
    cases hc2 : Convex.phiConjugate g ψ₂ with
    | bot => exact absurd hc2 (hg_prop.phiConjugate_ne_bot ψ₂)
    | top =>
      rw [sub_eq_add_neg _ ⊤, EReal.neg_top, EReal.add_bot, EReal.coe_mul_bot_of_pos h1t,
        EReal.add_bot]
      exact bot_le
    | coe c2 =>
      rw [hc1, hc2, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hconv
      have htop : Convex.phiConjugate g (fun y ↦ t * ψ₁ y + (1 - t) * ψ₂ y) ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top _) hconv
      cases hc : Convex.phiConjugate g (fun y ↦ t * ψ₁ y + (1 - t) * ψ₂ y) with
      | bot => exact absurd hc hc_ne_bot
      | top => exact absurd hc htop
      | coe c =>
        rw [hc, EReal.coe_le_coe_iff] at hconv
        cases hfx : f x with
        | bot => exact absurd hfx (hf_bot x)
        | top =>
          have htop : (⊤ : EReal) + ((t * ψ₁ (L x) + (1 - t) * ψ₂ (L x) : ℝ) : EReal) -
              (c : EReal) = ⊤ := by
            rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), sub_eq_add_neg, ← EReal.coe_neg,
              EReal.top_add_of_ne_bot (EReal.coe_ne_bot (-c))]
          exact htop.symm ▸ le_top
        | coe r =>
          simp only [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff]
          linarith

/-- **Theorem 6.1 (`\label{thm:Lagrange weak dual}`)**: weak duality for the Lagrangian pair,
`val(LD) ≤ val(LP)`, holding unconditionally for any `f, g, L, Ψ`. -/
theorem lagrangeDualVal_le_lagrangePrimalVal (f : X → EReal) (g : Y → EReal)
    (L : X → Y) (Ψ : Set (Y → ℝ)) :
    lagrangeDualVal f g L Ψ ≤ lagrangePrimalVal f g L Ψ := by
  rw [lagrangeDualVal_def, lagrangePrimalVal_def]
  exact iSup₂_le fun ψ hψ ↦ le_iInf fun x ↦
    (iInf_le (fun z : X ↦ lagrangian f g L z ψ) x).trans
      (le_biSup (fun ψ' : Y → ℝ ↦ lagrangian f g L x ψ') hψ)

/-- **Proposition 6.2 (repaired with `f x₀ ≠ ⊤`)**: if `Ψ` is closed under addition of constants,
`val(LP) = val(CP)`, and `x₀` minimizes `f + g ∘ L` with `f x₀ ≠ ⊤`, then `g` is `Ψ`-convex at
`L x₀`. -/
theorem isPhiConvexAt_of_primal_eq_lagrangePrimal_of_isMin {f : X → EReal} {g : Y → EReal}
    {L : X → Y} {Ψ : Set (Y → ℝ)} (hΨ_cl : Convex.IsClosedUnderAddConst Ψ)
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥)
    (heq : lagrangePrimalVal f g L Ψ = primalVal f g L) {x₀ : X}
    (hmin : f x₀ + g (L x₀) ≤ primalVal f g L) (hx₀ : f x₀ ≠ ⊤) :
    Convex.IsPhiConvexAt Ψ g (L x₀) := by
  rw [Convex.isPhiConvexAt_iff_phiBiconjugate_eq hΨ_cl hg_bot]
  have hle : f x₀ + g (L x₀) ≤ f x₀ + Convex.phiBiconjugate Ψ g (L x₀) := by
    calc f x₀ + g (L x₀) ≤ primalVal f g L := hmin
      _ = lagrangePrimalVal f g L Ψ := heq.symm
      _ = ⨅ x : X, (f x + Convex.phiBiconjugate Ψ g (L x)) :=
          lagrangePrimalVal_eq_iInf_biconjugate hf_bot L Ψ
      _ ≤ f x₀ + Convex.phiBiconjugate Ψ g (L x₀) :=
          iInf_le (fun x : X ↦ f x + Convex.phiBiconjugate Ψ g (L x)) x₀
  refine le_antisymm ?_ (Convex.phiBiconjugate_le Ψ hg_bot (L x₀))
  cases hfx : f x₀ with
  | bot => exact absurd hfx (hf_bot x₀)
  | top => exact absurd hfx hx₀
  | coe r =>
    rw [hfx] at hle
    have hsub := EReal.sub_le_sub hle (le_refl (r : EReal))
    simpa only [add_comm (r : EReal), EReal.add_sub_cancel_right] using hsub

private theorem strongDual_real_apply (u : StrongDual ℝ ℝ) (z : ℝ) : u z = z * u 1 := by
  simpa [smul_eq_mul] using u.map_smul z (1 : ℝ)

private theorem optValFun_zero [AddMonoid Y] (f : X → EReal) (g : Y → EReal) (L : X → Y) :
    optValFun f g L 0 = primalVal f g L := by
  rw [optValFun_def, primalVal_def]; simp_rw [perturbFun_def, add_zero]

/-- **Counterexample to unamended Proposition 6.2**: without `f x₀ ≠ ⊤`, even for proper `f, g`
and `Ψ = phiConv ℝ` with `val(LP) = val(CP)` and `f x₀ + g (L x₀) ≤ val(CP)`, `g` can fail to be
`Ψ`-convex at `L x₀`. -/
theorem prop_lagrangePrimal_isPhiConvexAt_counterexample :
    ∃ (f g : ℝ → EReal) (x₀ : ℝ),
      (∀ x, f x ≠ ⊥) ∧ (∀ y, g y ≠ ⊥) ∧ Convex.IsProper f ∧ Convex.IsProper g ∧
      lagrangePrimalVal f g id (phiConv ℝ) = primalVal f g id ∧
      f x₀ + g (id x₀) ≤ primalVal f g id ∧
      ¬ Convex.IsPhiConvexAt (phiConv ℝ) g (id x₀) := by
  let f : ℝ → EReal := fun x ↦ if 0 < x then ((0 : ℝ) : EReal) else ⊤
  let g : ℝ → EReal :=
    fun y ↦ if 0 < y then ⊤ else if y = 0 then ((1 : ℝ) : EReal) else ((0 : ℝ) : EReal)
  have hf_bot : ∀ x, f x ≠ ⊥ := fun x ↦ by dsimp only [f]; split_ifs <;> simp
  have hg_bot : ∀ y, g y ≠ ⊥ := fun y ↦ by
    dsimp only [g]; split_ifs
    · exact top_ne_bot
    · exact EReal.coe_ne_bot 1
    · exact EReal.coe_ne_bot 0
  have hprimal : primalVal f g id = ⊤ := by
    rw [primalVal_def, iInf_eq_top]; intro x
    by_cases hx : 0 < x
    · simp [f, g, hx]
    · simp only [f, id_eq, ite_eq_right_iff.2 fun h ↦ absurd h hx]
      exact EReal.top_add_of_ne_bot (hg_bot x)
  have hbi_ge_zero (y : ℝ) : ((0 : ℝ) : EReal) ≤ Convex.phiBiconjugate (phiConv ℝ) g y := by
    rw [Convex.phiBiconjugate_eq_iSup_phiSupport (isClosedUnderAddConst_phiConv ℝ) hg_bot]
    refine le_biSup (fun φ : ℝ → ℝ ↦ (φ y : EReal)) (Convex.mem_phiSupport_iff.2
      ⟨zero_mem_phiConv ℝ, fun z ↦ by dsimp only [g]; split_ifs <;> simp⟩)
  have hbi_pos (y : ℝ) (hy : 0 < y) : Convex.phiBiconjugate (phiConv ℝ) g y = ⊤ := by
    rw [Convex.phiBiconjugate_eq_iSup_phiSupport (isClosedUnderAddConst_phiConv ℝ) hg_bot,
      EReal.eq_top_iff_forall_lt]
    intro r
    let a : ℝ := max 0 ((r + 1) / y)
    have hφ_mem : (fun z : ℝ ↦ a * z) ∈ Convex.phiSupport (phiConv ℝ) g := by
      refine Convex.mem_phiSupport_iff.2 ⟨mem_phiConv_iff.2 ⟨a • ContinuousLinearMap.id ℝ ℝ, 0,
        by ext z; simp⟩, fun z ↦ ?_⟩
      dsimp only [g]; split_ifs with hz1 hz2
      · exact le_top
      · subst hz2; simp
      · exact EReal.coe_le_coe_iff.2 (mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _)
          (not_lt.1 hz1))
    have hlt : (r : EReal) < ((a * y : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.2 (by linarith [(div_le_iff₀ hy).1 (le_max_right 0 ((r + 1) / y))])
    exact hlt.trans_le (le_biSup (fun ψ : ℝ → ℝ ↦ (ψ y : EReal)) hφ_mem)
  have hlp : lagrangePrimalVal f g id (phiConv ℝ) = ⊤ := by
    rw [lagrangePrimalVal_eq_iInf_biconjugate hf_bot, iInf_eq_top]; intro x
    by_cases hx : 0 < x
    · simp only [f, id_eq, ite_eq_left_iff.2 fun h ↦ absurd hx h, hbi_pos x hx, EReal.coe_zero,
        zero_add]
    · simp only [f, id_eq, ite_eq_right_iff.2 fun h ↦ absurd h hx]
      exact EReal.top_add_of_ne_bot
        (fun hbot ↦ EReal.coe_ne_bot 0 (le_bot_iff.1 (hbot ▸ hbi_ge_zero x)))
  have hg0 : g 0 = ((1 : ℝ) : EReal) := by simp [g]
  refine ⟨f, g, 0, hf_bot, hg_bot, ⟨1, by simp [f]⟩,
    ⟨0, hg0 ▸ EReal.coe_ne_bot 1, hg0 ▸ EReal.coe_ne_top 1⟩, by rw [hlp, hprimal],
    by rw [hprimal]; exact le_top, fun heq ↦ ?_⟩
  rw [Convex.isPhiConvexAt_def, id_eq, hg0] at heq
  have hsup_le : (⨆ φ ∈ Convex.phiSupport (phiConv ℝ) g, (φ 0 : EReal)) ≤ ((0 : ℝ) : EReal) := by
    refine iSup₂_le fun φ hφ ↦ ?_
    rcases mem_phiConv_iff.1 (Convex.mem_phiSupport_iff.1 hφ).1 with ⟨u, c, rfl⟩
    have hc : c ≤ 0 := by
      by_contra! hcpos
      let z : ℝ := -(c / (|u 1| + 1))
      have hz_neg : z < 0 := neg_lt_zero.2 (div_pos hcpos (by positivity))
      have hpt := (Convex.mem_phiSupport_iff.1 hφ).2 z
      have hgz : g z = ((0 : ℝ) : EReal) := by dsimp only [g]; split_ifs <;> first | rfl | linarith
      rw [hgz, EReal.coe_le_coe_iff, strongDual_real_apply] at hpt
      have hden : 0 < |u 1| + 1 := by positivity
      have hmul : z * (|u 1| + 1) = -c := by dsimp only [z]; field_simp [hden.ne']
      have habs : u 1 ≤ |u 1| := le_abs_self _
      nlinarith
    simpa [EReal.coe_le_coe_iff] using hc
  linarith [EReal.coe_le_coe_iff.1 (heq ▸ hsup_le)]

end DefinitionsAndBridges

/-! ### Section 6.2: Lagrange Zero Duality Gap and the Intersection Property -/

section IntersectionAndZeroGap

variable {X Y : Type*}

/-- Helper: `EReal` lower bound from all strictly smaller real numbers. -/
private theorem ereal_le_of_forall_coe_lt {a b : EReal}
    (h : ∀ α : ℝ, (α : EReal) < a → (α : EReal) ≤ b) : a ≤ b := by
  cases a with
  | bot => exact bot_le
  | top =>
    rw [top_le_iff, EReal.eq_top_iff_forall_lt]
    intro r
    exact (EReal.coe_lt_coe_iff.2 (lt_add_one r)).trans_le (h (r + 1) (EReal.coe_lt_top _))
  | coe r =>
    cases b with
    | top => exact le_top
    | bot =>
      have hle := h (r - 1) (EReal.coe_lt_coe_iff.2 (sub_one_lt r))
      exact absurd hle (not_le_of_gt (EReal.bot_lt_coe _))
    | coe s =>
      rw [EReal.coe_le_coe_iff]
      by_contra! hsr
      have hmid := h ((r + s) / 2) (EReal.coe_lt_coe_iff.2 (by linarith))
      rw [EReal.coe_le_coe_iff] at hmid
      linarith

/-- Helper: from `LagrangeHasIntersectionProp` and convexity of `Ψ`, every real `α < val(LP)` is
uniformly minorized by `ℒ(·, ψ₀)` for a single `ψ₀ ∈ Ψ`. -/
private theorem exists_le_lagrangian_of_hip {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_prop : Convex.IsProper g) {L : X → Y}
    {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)} (hΨ_conv : Convex ℝ Ψ)
    (hip : LagrangeHasIntersectionProp f g L Φ Ψ) {α : ℝ}
    (hα : (α : EReal) < lagrangePrimalVal f g L Ψ) :
    ∃ ψ₀ ∈ Ψ, ∀ x : X, (α : EReal) ≤ lagrangian f g L x ψ₀ := by
  obtain ⟨ψ₁, hψ₁, ψ₂, hψ₂, φ₁, hφ₁, φ₂, hφ₂, hinter⟩ := hip α hα
  obtain ⟨t₀, ht₀, hge⟩ := (Convex.hasIntersectionProperty_iff_exists_convexComb_ge φ₁ φ₂ α).1
    hinter
  let ψ₀ : Y → ℝ := fun y ↦ t₀ * ψ₁ y + (1 - t₀) * ψ₂ y
  have hψ₀ : ψ₀ ∈ Ψ := by
    have hmem := hΨ_conv hψ₁ hψ₂ ht₀.1 (sub_nonneg.2 ht₀.2) (add_sub_cancel t₀ 1)
    have hcomb : t₀ • ψ₁ + (1 - t₀) • ψ₂ = ψ₀ :=
      funext fun y ↦ by simp [ψ₀, smul_eq_mul]
    rwa [hcomb] at hmem
  refine ⟨ψ₀, hψ₀, fun x ↦ ?_⟩
  have h1 : (t₀ : EReal) * (φ₁ x : EReal) ≤ (t₀ : EReal) * lagrangian f g L x ψ₁ := by
    rcases eq_or_lt_of_le ht₀.1 with h0 | hpos
    · simp [← h0]
    · exact (EReal.coe_mul_le_coe_mul_iff hpos _ _).2 ((Convex.mem_phiSupport_iff.1 hφ₁).2 x)
  have h2 : ((1 - t₀ : ℝ) : EReal) * (φ₂ x : EReal) ≤
      ((1 - t₀ : ℝ) : EReal) * lagrangian f g L x ψ₂ := by
    rcases eq_or_lt_of_le (sub_nonneg.2 ht₀.2) with h0 | hpos
    · simp [← h0]
    · exact (EReal.coe_mul_le_coe_mul_iff hpos _ _).2 ((Convex.mem_phiSupport_iff.1 hφ₂).2 x)
  calc (α : EReal) ≤ ((t₀ * φ₁ x + (1 - t₀) * φ₂ x : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.2 (hge x)
    _ = (t₀ : EReal) * (φ₁ x : EReal) + ((1 - t₀ : ℝ) : EReal) * (φ₂ x : EReal) := by
        simp [EReal.coe_add, EReal.coe_mul]
    _ ≤ (t₀ : EReal) * lagrangian f g L x ψ₁ +
          ((1 - t₀ : ℝ) : EReal) * lagrangian f g L x ψ₂ := add_le_add h1 h2
    _ ≤ lagrangian f g L x ψ₀ := lagrangian_concave_second hf_bot hg_prop L x ψ₁ ψ₂ ht₀

/-- **Theorem 6.3 (`\label{thm:intersection-1}`)**: under convexity of `Ψ`, properness of `g`, and
constant functions in `Φ`, the Lagrangian intersection property holds if and only if
`val(LP) = val(LD)`. -/
theorem lagrangeZeroGap_iff_intersectionProperty {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_prop : Convex.IsProper g)
    {L : X → Y} {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)}
    (hΨ_conv : Convex ℝ Ψ) (hΦ_const : ∀ c : ℝ, (fun _ : X ↦ c) ∈ Φ) :
    LagrangeHasIntersectionProp f g L Φ Ψ ↔
      lagrangePrimalVal f g L Ψ = lagrangeDualVal f g L Ψ := by
  constructor
  · intro hip
    refine le_antisymm (ereal_le_of_forall_coe_lt fun α hα ↦ ?_)
      (lagrangeDualVal_le_lagrangePrimalVal f g L Ψ)
    obtain ⟨ψ₀, hψ₀, hlow⟩ := exists_le_lagrangian_of_hip hf_bot hg_prop hΨ_conv hip hα
    rw [lagrangeDualVal_def]
    exact (le_iInf hlow).trans (le_biSup (fun ψ : Y → ℝ ↦ ⨅ x : X, lagrangian f g L x ψ) hψ₀)
  · intro heq α hα
    rw [heq, lagrangeDualVal_def] at hα
    obtain ⟨ψ, hψ_lt⟩ := lt_iSup_iff.1 hα
    have hψ : ψ ∈ Ψ := by
      by_contra hnot
      simp [hnot] at hψ_lt
    have hinf_lt : (α : EReal) < ⨅ x : X, lagrangian f g L x ψ := by
      simpa [hψ] using hψ_lt
    have hsupp : (fun _ : X ↦ α) ∈ Convex.phiSupport Φ (fun x ↦ lagrangian f g L x ψ) :=
      Convex.mem_phiSupport_iff.2 ⟨hΦ_const α, fun x ↦
        (hinf_lt.le).trans (iInf_le (fun z : X ↦ lagrangian f g L z ψ) x)⟩
    exact ⟨ψ, hψ, ψ, hψ, fun _ ↦ α, hsupp, fun _ ↦ α, hsupp,
      Convex.hasIntersectionProperty_of_ge fun _ ↦ le_rfl⟩

/-- **Theorem 6.3 (`\label{thm:intersection-1}`, identity specialization)**: the case `X = Y`,
`L = id`, and `Φ = Ψ`. -/
theorem thm_intersection_id {f g : X → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hg_prop : Convex.IsProper g)
    {Φ : Set (X → ℝ)} (hΦ_conv : Convex ℝ Φ) (hΦ_const : ∀ c : ℝ, (fun _ : X ↦ c) ∈ Φ) :
    LagrangeHasIntersectionProp f g id Φ Φ ↔
      lagrangePrimalVal f g id Φ = lagrangeDualVal f g id Φ :=
  lagrangeZeroGap_iff_intersectionProperty hf_bot hg_prop hΦ_conv hΦ_const

/-- **Lemma 6.4 (`\label{lm:intersection prop}`)**: two real-valued functions have the intersection
property at level `α` if and only if some convex combination is uniformly `≥ α`. -/
theorem intersectionProperty_iff_exists_convexComb_ge (φ₁ φ₂ : X → ℝ) (α : ℝ) :
    Convex.HasIntersectionProperty φ₁ φ₂ α ↔
      ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, ∀ x, α ≤ t₀ * φ₁ x + (1 - t₀) * φ₂ x :=
  Convex.hasIntersectionProperty_iff_exists_convexComb_ge φ₁ φ₂ α

/-- Helper: from `ψ ∈ ∂_{ε, Ψ} g(L x)` and `0 ∈ ∂_{ε, Φ} (f + ψ ∘ L)(x)`, extract finiteness at `x`
and the uniform Lagrangian bound `f x + g (L x) - 2ε ≤ ℒ(z, ψ)`. -/
private theorem le_lagrangian_of_epsSubdiff {f : X → EReal} {g : Y → EReal} {L : X → Y}
    {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)} {ε : ℝ} {x : X} {ψ : Y → ℝ}
    (hψ : ψ ∈ Convex.phiEpsSubdiff Ψ g ε (L x))
    (h0 : (0 : X → ℝ) ∈ Convex.phiEpsSubdiff Φ (fun z ↦ f z + (ψ (L z) : EReal)) ε x) :
    ψ ∈ Ψ ∧ x ∈ Convex.effectiveDomain f ∧ L x ∈ Convex.effectiveDomain g ∧
      ∀ z : X, f x + g (L x) - ((2 * ε : ℝ) : EReal) ≤ lagrangian f g L z ψ := by
  have hψ' := Convex.mem_phiEpsSubdiff_iff.1 hψ
  have h0' := Convex.mem_phiEpsSubdiff_iff.1 h0
  have hfx_dom : x ∈ Convex.effectiveDomain f := by
    have hdom := h0'.2.1; rw [Convex.mem_effectiveDomain_iff] at hdom ⊢
    exact ⟨(EReal.add_ne_bot_iff.1 hdom.1).1,
      fun htop ↦ hdom.2 (by rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)])⟩
  have hgx_dom : L x ∈ Convex.effectiveDomain g := hψ'.2.1
  have hfy := (mem_phiEpsSubdiff_iff_fenchel hgx_dom hψ'.1).1 hψ
  obtain ⟨rf, hrf⟩ : ∃ rf : ℝ, f x = (rf : EReal) :=
    ⟨_, (EReal.coe_toReal hfx_dom.2 hfx_dom.1).symm⟩
  obtain ⟨rg, hrg⟩ : ∃ rg : ℝ, g (L x) = (rg : EReal) :=
    ⟨_, (EReal.coe_toReal hgx_dom.2 hgx_dom.1).symm⟩
  have hc_top : Convex.phiConjugate g ψ ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.add_top_of_ne_bot hgx_dom.1, ← EReal.coe_add] at hfy
    exact absurd hfy (not_le_of_gt (EReal.coe_lt_top _))
  obtain ⟨c, hc⟩ : ∃ c : ℝ, Convex.phiConjugate g ψ = (c : EReal) :=
    ⟨_, (EReal.coe_toReal hc_top (Convex.phiConjugate_ne_bot_of_ne_top hgx_dom.2 ψ)).symm⟩
  rw [hrg, hc, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hfy
  refine ⟨hψ'.1, hfx_dom, hgx_dom, fun z ↦ ?_⟩
  have hz := h0'.2.2 z; rw [hrf] at hz; rw [hrf, lagrangian_def, hrg, hc]
  have hsub : ((rf + rg - 2 * ε : ℝ) : EReal) ≤
      ((rf + ψ (L x) - ε : ℝ) : EReal) - (c : EReal) := by
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
  have h0z : ((rf + ψ (L x) - ε : ℝ) : EReal) ≤ f z + (ψ (L z) : EReal) := by
    simp only [Pi.zero_apply, sub_self, zero_sub, ← EReal.coe_add] at hz
    rwa [← sub_eq_add_neg] at hz
  simpa only [← EReal.coe_add, ← EReal.coe_sub] using
    hsub.trans (EReal.sub_le_sub h0z (le_refl (c : EReal)))

/-- Helper: from `f x₀ + g (L x₀) < v + δ` and `∀ z, v - δ ≤ ℒ(z, ψ)`, build `2δ`-subgradients. -/
private theorem epsSubdiff_of_le_lagrangian {f : X → EReal} {g : Y → EReal} {L : X → Y}
    {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)} (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥)
    (h0Φ : (0 : X → ℝ) ∈ Φ) {x₀ : X} {ψ : Y → ℝ} (hψ : ψ ∈ Ψ) {v δ : ℝ}
    (hx₀ : f x₀ + g (L x₀) < ((v + δ : ℝ) : EReal))
    (hL : ∀ z : X, ((v - δ : ℝ) : EReal) ≤ lagrangian f g L z ψ) :
    ψ ∈ Convex.phiEpsSubdiff Ψ g (2 * δ) (L x₀) ∧
      (0 : X → ℝ) ∈ Convex.phiEpsSubdiff Φ (fun z ↦ f z + (ψ (L z) : EReal)) (2 * δ) x₀ := by
  have hst : f x₀ + g (L x₀) ≠ ⊤ := ne_top_of_lt hx₀
  have hft : f x₀ ≠ ⊤ := fun h ↦ hst (by rw [h, EReal.top_add_of_ne_bot (hg_bot _)])
  have hgt : g (L x₀) ≠ ⊤ := fun h ↦ hst (by rw [h, EReal.add_top_of_ne_bot (hf_bot _)])
  obtain ⟨rf, hrf⟩ : ∃ rf : ℝ, f x₀ = (rf : EReal) := ⟨_, (EReal.coe_toReal hft (hf_bot x₀)).symm⟩
  obtain ⟨rg, hrg⟩ : ∃ rg : ℝ, g (L x₀) = (rg : EReal) :=
    ⟨_, (EReal.coe_toReal hgt (hg_bot _)).symm⟩
  have hfg : rf + rg < v + δ := by rwa [hrf, hrg, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hx₀
  have hcb : Convex.phiConjugate g ψ ≠ ⊥ := Convex.phiConjugate_ne_bot_of_ne_top hgt ψ
  have hL0 := hL x₀; rw [lagrangian_def, hrf] at hL0
  have hct : Convex.phiConjugate g ψ ≠ ⊤ := fun htop ↦ by
    rw [htop, sub_eq_add_neg _ ⊤, EReal.neg_top, EReal.add_bot] at hL0
    exact absurd hL0 (not_le_of_gt (EReal.bot_lt_coe _))
  obtain ⟨c, hc⟩ : ∃ c : ℝ, Convex.phiConjugate g ψ = (c : EReal) :=
    ⟨_, (EReal.coe_toReal hct hcb).symm⟩
  rw [hc, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hL0
  have hfy : ψ (L x₀) ≤ rg + c := by
    have h := Convex.le_add_phiConjugate (hg_bot (L x₀)) hcb (φ := ψ)
    rwa [hrg, hc, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  refine ⟨(mem_phiEpsSubdiff_iff_fenchel ⟨hg_bot _, hgt⟩ hψ).2 ?_,
    Convex.mem_phiEpsSubdiff_iff.2 ⟨h0Φ, ?_, fun z ↦ ?_⟩⟩
  · rw [hrg, hc, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  · rw [Convex.mem_effectiveDomain_iff, hrf, ← EReal.coe_add]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  · have hLz := hL z; rw [lagrangian_def, hc] at hLz
    cases hfz : f z with
    | bot => exact absurd hfz (hf_bot z)
    | top => rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    | coe rz =>
      rw [hfz, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hLz; rw [hrf]
      simp only [Pi.zero_apply, sub_self, zero_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

/-- Helper: properties of the unbounded linear example `f x = x`, `g = 0` on `ℝ`. -/
private theorem linearZero_primal_bot :
    let f : ℝ → EReal := fun x ↦ (x : EReal)
    let g : ℝ → EReal := fun _ ↦ ((0 : ℝ) : EReal)
    (∀ x, f x ≠ ⊥) ∧ (∀ y, g y ≠ ⊥) ∧
    primalVal f g id = ⊥ ∧ lagrangePrimalVal f g id (phiConv ℝ) = ⊥ := by
  dsimp only
  let f : ℝ → EReal := fun x ↦ (x : EReal)
  let g : ℝ → EReal := fun _ ↦ ((0 : ℝ) : EReal)
  have hf : ∀ x, f x ≠ ⊥ := fun x ↦ EReal.coe_ne_bot x
  have hg : ∀ y, g y ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot 0
  have hp : primalVal f g id = ⊥ := by
    rw [primalVal_def, iInf_eq_bot]; intro a ha
    cases a with
    | bot => exact absurd rfl ha.ne
    | top => exact ⟨0, by simp [f, g]⟩
    | coe r =>
      refine ⟨r - 1, ?_⟩
      simp only [f, g, EReal.coe_zero, add_zero, EReal.coe_lt_coe_iff]; linarith
  exact ⟨hf, hg, hp, le_bot_iff.1 ((lagrangePrimalVal_le_primalVal hf hg id _).trans_eq hp)⟩

/-- Helper: `f + g ∘ L` approximate subdifferential optimality implies `val(CP) = val(LP) = val(LD)`
and `val(CP) < ⊤` whenever `val(CP) ≠ ⊥`. -/
private theorem zeroGap_of_epsSubdiff {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) {L : X → Y}
    {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)} (hfin_bot : primalVal f g L ≠ ⊥)
    (hi : ∀ ε > (0 : ℝ), ∃ x : X, ∃ ψ ∈ Convex.phiEpsSubdiff Ψ g ε (L x),
      (0 : X → ℝ) ∈ Convex.phiEpsSubdiff Φ (fun z ↦ f z + (ψ (L z) : EReal)) ε x) :
    primalVal f g L = lagrangePrimalVal f g L Ψ ∧
      lagrangePrimalVal f g L Ψ = lagrangeDualVal f g L Ψ ∧ primalVal f g L < ⊤ := by
  obtain ⟨x₁, ψ₁, hψ₁, h0₁⟩ := hi 1 zero_lt_one
  obtain ⟨_, hfx₁, hgx₁, _⟩ := le_lagrangian_of_epsSubdiff hψ₁ h0₁
  have hptop : primalVal f g L < ⊤ :=
    (by rw [primalVal_def]; exact iInf_le _ x₁ : primalVal f g L ≤ f x₁ + g (L x₁)).trans_lt
      (lt_top_iff_ne_top.2 (EReal.add_ne_top hfx₁.2 hgx₁.2))
  obtain ⟨v, hv⟩ : ∃ v : ℝ, primalVal f g L = (v : EReal) :=
    ⟨_, (EReal.coe_toReal hptop.ne hfin_bot).symm⟩
  have hple : primalVal f g L ≤ lagrangeDualVal f g L Ψ := by
    refine ereal_le_of_forall_coe_lt fun α hα ↦ ?_
    have hαv : α < v := EReal.coe_lt_coe_iff.1 (hv ▸ hα)
    let ε : ℝ := (v - α) / 2
    obtain ⟨x, ψ, hψ, h0⟩ := hi ε (by dsimp only [ε]; linarith)
    obtain ⟨hψΨ, _, _, hbound⟩ := le_lagrangian_of_epsSubdiff hψ h0
    have hv_le : (v : EReal) ≤ f x + g (L x) := by rw [← hv, primalVal_def]; exact iInf_le _ x
    have hα_eq : (α : EReal) = (v : EReal) - ((2 * ε : ℝ) : EReal) := by
      rw [← EReal.coe_sub, EReal.coe_eq_coe_iff]; dsimp only [ε]; ring
    rw [lagrangeDualVal_def]
    exact (le_iInf fun z ↦ hα_eq.le.trans ((EReal.sub_le_sub hv_le le_rfl).trans
      (hbound z))).trans (le_biSup (fun ψ' : Y → ℝ ↦ ⨅ z : X, lagrangian f g L z ψ') hψΨ)
  have h1 := lagrangeDualVal_le_lagrangePrimalVal f g L Ψ
  have h2 := lagrangePrimalVal_le_primalVal hf_bot hg_bot L Ψ
  exact ⟨le_antisymm (hple.trans h1) h2, le_antisymm (h2.trans hple) h1, hptop⟩

/-- Helper: zero gap with finite `val(CP)` yields `(ε, Φ)/(ε, Ψ)`-subgradient witnesses. -/
private theorem epsSubdiff_of_zeroGap {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) {L : X → Y}
    {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)} (h0Φ : (0 : X → ℝ) ∈ Φ)
    (hfin_bot : primalVal f g L ≠ ⊥) (hcpLp : primalVal f g L = lagrangePrimalVal f g L Ψ)
    (hlpLd : lagrangePrimalVal f g L Ψ = lagrangeDualVal f g L Ψ) (hptop : primalVal f g L < ⊤) :
    ∀ ε > (0 : ℝ), ∃ x : X, ∃ ψ ∈ Convex.phiEpsSubdiff Ψ g ε (L x),
      (0 : X → ℝ) ∈ Convex.phiEpsSubdiff Φ (fun z ↦ f z + (ψ (L z) : EReal)) ε x := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ, primalVal f g L = (v : EReal) :=
    ⟨_, (EReal.coe_toReal hptop.ne hfin_bot).symm⟩
  intro ε hε
  let δ : ℝ := ε / 2
  have hlt_p : primalVal f g L < ((v + δ : ℝ) : EReal) := by
    rw [hv, EReal.coe_lt_coe_iff]; dsimp only [δ]; linarith
  rw [primalVal_def, iInf_lt_iff] at hlt_p; obtain ⟨x₀, hx₀⟩ := hlt_p
  have hlt_d : ((v - δ : ℝ) : EReal) < lagrangeDualVal f g L Ψ := by
    rw [← hlpLd, ← hcpLp, hv, EReal.coe_lt_coe_iff]; dsimp only [δ]; linarith
  rw [lagrangeDualVal_def] at hlt_d; obtain ⟨ψ, hψ_lt⟩ := lt_iSup_iff.1 hlt_d
  have hψΨ : ψ ∈ Ψ := by by_contra hnot; simp [hnot] at hψ_lt
  have hlow : ∀ z : X, ((v - δ : ℝ) : EReal) ≤ lagrangian f g L z ψ := fun z ↦
    ((by simpa [hψΨ] using hψ_lt : ((v - δ : ℝ) : EReal) < _).le).trans
      (iInf_le (fun w : X ↦ lagrangian f g L w ψ) z)
  obtain ⟨h1, h2⟩ := epsSubdiff_of_le_lagrangian hf_bot hg_bot h0Φ hψΨ hx₀ hlow
  have h2δ : 2 * δ = ε := by dsimp only [δ]; ring
  rw [h2δ] at h1 h2; exact ⟨x₀, ψ, h1, h2⟩

/-- **Theorem 6.5, `(i) ⇒ (ii)` (`\label{thm:Lagrange intersection}`)**: approximate subdifferential
optimality implies the Lagrangian intersection property whenever `Φ` contains all constants. -/
theorem intersectionProperty_of_epsSubdiff {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) {L : X → Y}
    {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)} (hΦ_const : ∀ c : ℝ, (fun _ : X ↦ c) ∈ Φ)
    (hi : ∀ ε > (0 : ℝ), ∃ x : X, ∃ ψ ∈ Convex.phiEpsSubdiff Ψ g ε (L x),
      (0 : X → ℝ) ∈ Convex.phiEpsSubdiff Φ (fun z ↦ f z + (ψ (L z) : EReal)) ε x) :
    LagrangeHasIntersectionProp f g L Φ Ψ := by
  intro α hα
  have hpbot : primalVal f g L ≠ ⊥ := ne_of_gt
    ((EReal.bot_lt_coe α).trans (hα.trans_le (lagrangePrimalVal_le_primalVal hf_bot hg_bot L Ψ)))
  have hlpLd := (zeroGap_of_epsSubdiff hf_bot hg_bot hpbot hi).2.1
  rw [hlpLd, lagrangeDualVal_def] at hα
  obtain ⟨ψ, hψ_lt⟩ := lt_iSup_iff.1 hα
  have hψ : ψ ∈ Ψ := by by_contra hnot; simp [hnot] at hψ_lt
  have hinf : (α : EReal) < ⨅ x : X, lagrangian f g L x ψ := by simpa [hψ] using hψ_lt
  have hsupp : (fun _ : X ↦ α) ∈ Convex.phiSupport Φ (fun x ↦ lagrangian f g L x ψ) :=
    Convex.mem_phiSupport_iff.2 ⟨hΦ_const α, fun x ↦ hinf.le.trans (iInf_le _ x)⟩
  exact ⟨ψ, hψ, ψ, hψ, fun _ ↦ α, hsupp, fun _ ↦ α, hsupp,
    Convex.hasIntersectionProperty_of_ge fun _ ↦ le_rfl⟩

/-- **Theorem 6.5, `(ii) ⇒ (i)` (repaired with `val(CP) ≠ ⊥`)**: under `val(LP) = val(CP)` and
finiteness `val(CP) ≠ ⊥`, the intersection property implies approximate subdifferential
optimality. -/
theorem epsSubdiff_of_intersectionProperty {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) {L : X → Y}
    (hfeas : ∃ x : X, x ∈ Convex.effectiveDomain f ∧ L x ∈ Convex.effectiveDomain g)
    {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)} (hΨ_conv : Convex ℝ Ψ) (h0Φ : (0 : X → ℝ) ∈ Φ)
    (hcpLp : lagrangePrimalVal f g L Ψ = primalVal f g L) (hfin : primalVal f g L ≠ ⊥)
    (hip : LagrangeHasIntersectionProp f g L Φ Ψ) :
    ∀ ε > (0 : ℝ), ∃ x : X, ∃ ψ ∈ Convex.phiEpsSubdiff Ψ g ε (L x),
      (0 : X → ℝ) ∈ Convex.phiEpsSubdiff Φ (fun z ↦ f z + (ψ (L z) : EReal)) ε x := by
  obtain ⟨xf, hxf_f, hxf_g⟩ := hfeas
  have hptop : primalVal f g L < ⊤ :=
    (by rw [primalVal_def]; exact iInf_le _ xf : primalVal f g L ≤ f xf + g (L xf)).trans_lt
      (lt_top_iff_ne_top.2 (EReal.add_ne_top hxf_f.2 hxf_g.2))
  have hlpLd : lagrangePrimalVal f g L Ψ = lagrangeDualVal f g L Ψ := by
    refine le_antisymm (ereal_le_of_forall_coe_lt fun α hα ↦ ?_)
      (lagrangeDualVal_le_lagrangePrimalVal f g L Ψ)
    obtain ⟨ψ₀, hψ₀, hlow⟩ := exists_le_lagrangian_of_hip hf_bot ⟨L xf, hxf_g⟩ hΨ_conv hip hα
    rw [lagrangeDualVal_def]
    exact (le_iInf hlow).trans (le_biSup (fun ψ : Y → ℝ ↦ ⨅ x : X, lagrangian f g L x ψ) hψ₀)
  exact epsSubdiff_of_zeroGap hf_bot hg_bot h0Φ hfin hcpLp.symm hlpLd hptop

/-- **Counterexample to unamended Theorem 6.5 `(ii) ⇒ (i)`**: when `val(CP) = ⊥`, condition `(ii)`
holds vacuously while `(i)` fails for `f x = x`, `g = 0`, `Φ = Ψ = phiConv ℝ`. -/
theorem thm_lagrangeIntersection_ii_to_i_counterexample :
    ∃ (f g : ℝ → EReal),
      (∀ x, f x ≠ ⊥) ∧ (∀ y, g y ≠ ⊥) ∧
      (∃ x : ℝ, x ∈ Convex.effectiveDomain f ∧ id x ∈ Convex.effectiveDomain g) ∧
      lagrangePrimalVal f g id (phiConv ℝ) = primalVal f g id ∧
      primalVal f g id < ⊤ ∧
      LagrangeHasIntersectionProp f g id (phiConv ℝ) (phiConv ℝ) ∧
      ¬ (∀ ε > (0 : ℝ), ∃ x : ℝ, ∃ ψ ∈ Convex.phiEpsSubdiff (phiConv ℝ) g ε (id x),
        (0 : ℝ → ℝ) ∈ Convex.phiEpsSubdiff (phiConv ℝ)
          (fun z ↦ f z + (ψ (id z) : EReal)) ε x) := by
  let f : ℝ → EReal := fun x ↦ (x : EReal)
  let g : ℝ → EReal := fun _ ↦ ((0 : ℝ) : EReal)
  obtain ⟨hf_bot, hg_bot, hprimal, hlp⟩ := linearZero_primal_bot
  refine ⟨f, g, hf_bot, hg_bot, ⟨0, by simp [f], by simp [g]⟩, by rw [hlp, hprimal],
    by rw [hprimal]; exact bot_lt_top, fun α hα ↦ absurd (hlp ▸ hα) not_lt_bot, fun hi ↦ ?_⟩
  obtain ⟨x, ψ, hψ, h0⟩ := hi 1 zero_lt_one
  rcases mem_phiConv_iff.1 (Convex.mem_phiEpsSubdiff_iff.1 hψ).1 with ⟨u, c, rfl⟩
  have hu0 : u 1 = 0 := by
    have hbd (y : ℝ) : (y - x) * u 1 ≤ 1 := by
      have hy := (Convex.mem_phiEpsSubdiff_iff.1 hψ).2.2 y; dsimp only [g, id_eq] at hy
      rw [← EReal.coe_add, zero_add, EReal.coe_le_coe_iff,
        strongDual_real_apply u y, strongDual_real_apply u x] at hy
      linarith
    by_contra hne
    have h1 := hbd (x + 2 / u 1)
    have : (x + 2 / u 1 - x) * u 1 = 2 := by field_simp [hne]; ring
    linarith
  have h0z := (Convex.mem_phiEpsSubdiff_iff.1 h0).2.2 (x - 2); dsimp only [f, id_eq] at h0z
  rw [strongDual_real_apply u x, strongDual_real_apply u (x - 2), hu0] at h0z
  simp only [Pi.zero_apply, sub_self, zero_sub, mul_zero, zero_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h0z
  linarith

/-- **Theorem 6.5, `(ii) ⇒ (iii)` (repaired with uniform lower semicontinuity of `Ψ`)**: if
`val(LP) = val(CP)`, `Ψ` is convex and uniformly lower semicontinuous under translation, and the
intersection property holds, then `optValFun f g L` is lower semicontinuous at `0`. -/
theorem lowerSemicontinuousAt_optValFun_of_intersectionProperty
    [AddCommGroup Y] [TopologicalSpace Y] {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (hg_prop : Convex.IsProper g)
    {L : X → Y} {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)} (hΨ_conv : Convex ℝ Ψ)
    (hcpLp : lagrangePrimalVal f g L Ψ = primalVal f g L)
    (hΨ_ulsc : ∀ ψ ∈ Ψ, ∀ ε > (0 : ℝ), ∃ W ∈ 𝓝 (0 : Y), ∀ z : Y, ∀ y ∈ W, ψ z - ε ≤ ψ (z + y))
    (hip : LagrangeHasIntersectionProp f g L Φ Ψ) :
    LowerSemicontinuousAt (optValFun f g L) 0 := by
  intro b hb
  rw [optValFun_zero, ← hcpLp] at hb
  have hex : ∃ α ε : ℝ, 0 < ε ∧ b < ((α - ε : ℝ) : EReal) ∧
      (α : EReal) < lagrangePrimalVal f g L Ψ := by
    cases hlp : lagrangePrimalVal f g L Ψ with
    | bot => rw [hlp] at hb; exact absurd hb not_lt_bot
    | top =>
      cases b with
      | top => rw [hlp] at hb; exact absurd hb (lt_irrefl _)
      | bot => exact ⟨1, 1, zero_lt_one, EReal.bot_lt_coe _, EReal.coe_lt_top _⟩
      | coe r => exact ⟨r + 2, 1, zero_lt_one, EReal.coe_lt_coe_iff.2 (by linarith),
          EReal.coe_lt_top _⟩
    | coe v =>
      rw [hlp] at hb
      cases b with
      | top => exact absurd hb (not_lt_of_ge le_top)
      | bot => exact ⟨v - 1, 1, zero_lt_one, EReal.bot_lt_coe _,
          EReal.coe_lt_coe_iff.2 (by linarith)⟩
      | coe r =>
        have hrv : r < v := EReal.coe_lt_coe_iff.1 hb
        exact ⟨(r + 2 * v) / 3, (v - r) / 3, by linarith,
          EReal.coe_lt_coe_iff.2 (by linarith), EReal.coe_lt_coe_iff.2 (by linarith)⟩
  obtain ⟨α, ε, hε, hb_lt, hα⟩ := hex
  obtain ⟨ψ₀, hψ₀, hlow⟩ := exists_le_lagrangian_of_hip hf_bot hg_prop hΨ_conv hip hα
  obtain ⟨W, hW, hW_le⟩ := hΨ_ulsc ψ₀ hψ₀ ε hε
  filter_upwards [hW] with y hy
  refine hb_lt.trans_le ?_
  rw [optValFun_def]
  refine le_iInf fun x ↦ ?_
  rw [perturbFun_def]
  have hstep : lagrangian f g L x ψ₀ + ((ψ₀ (L x + y) - ψ₀ (L x) : ℝ) : EReal) ≤
      f x + g (L x + y) := by
    rw [lagrangian_def]
    have hconj := Convex.sub_le_phiConjugate g ψ₀ (L x + y)
    cases hfx : f x with
    | bot => exact absurd hfx (hf_bot x)
    | top => rw [EReal.top_add_of_ne_bot (hg_bot _)]; exact le_top
    | coe rf =>
      cases hgy : g (L x + y) with
      | bot => exact absurd hgy (hg_bot _)
      | top => rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
      | coe rg =>
        cases hc : Convex.phiConjugate g ψ₀ with
        | bot => exact absurd hc (hg_prop.phiConjugate_ne_bot ψ₀)
        | top => simp [sub_eq_add_neg]
        | coe c =>
          rw [hgy, hc, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hconj
          simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
  have hshift : ((-ε : ℝ) : EReal) ≤ ((ψ₀ (L x + y) - ψ₀ (L x) : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.2 (by linarith [hW_le (L x) y hy])
  calc ((α - ε : ℝ) : EReal) = (α : EReal) + ((-ε : ℝ) : EReal) := by
        rw [← EReal.coe_add, sub_eq_add_neg]
    _ ≤ lagrangian f g L x ψ₀ + ((ψ₀ (L x + y) - ψ₀ (L x) : ℝ) : EReal) :=
        add_le_add (hlow x) hshift
    _ ≤ f x + g (L x + y) := hstep

/-- **Counterexample to unamended Theorem 6.5 `(ii) ⇒ (iii)`**: with `Ψ = Φ = phiQuadNeg ℝ`
(composed of continuous functions), `f x = x²`, `g y = -y²`, `L = id`, every hypothesis and `(ii)`
hold while `optValFun 0 = 0` and `optValFun y = ⊥` for all `y ≠ 0`, so `optValFun` is not lower
semicontinuous at `0`. -/
theorem thm_lagrangeIntersection_ii_to_iii_counterexample :
    ∃ (f g : ℝ → EReal),
      (∀ x, f x ≠ ⊥) ∧ (∀ y, g y ≠ ⊥) ∧
      (∃ x : ℝ, x ∈ Convex.effectiveDomain f ∧ id x ∈ Convex.effectiveDomain g) ∧
      Convex ℝ (phiQuadNeg ℝ) ∧ (0 : ℝ → ℝ) ∈ phiQuadNeg ℝ ∧
      (∀ ψ ∈ phiQuadNeg ℝ, Continuous ψ) ∧
      lagrangePrimalVal f g id (phiQuadNeg ℝ) = primalVal f g id ∧
      primalVal f g id < ⊤ ∧
      LagrangeHasIntersectionProp f g id (phiQuadNeg ℝ) (phiQuadNeg ℝ) ∧
      ¬ LowerSemicontinuousAt (optValFun f g id) 0 := by
  let f : ℝ → EReal := fun x ↦ ((x ^ 2 : ℝ) : EReal)
  let g : ℝ → EReal := fun y ↦ ((-(y ^ 2) : ℝ) : EReal)
  let ψg : ℝ → ℝ := fun y ↦ -(y ^ 2)
  have hf_bot : ∀ x, f x ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hg_bot : ∀ y, g y ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hψg_mem : ψg ∈ phiQuadNeg ℝ :=
    mem_phiQuadNeg_iff.2 ⟨-1, 0, 0, by norm_num, by ext y; simp [ψg]⟩
  have hconj_ψg : Convex.phiConjugate g ψg = ((0 : ℝ) : EReal) := by
    rw [Convex.phiConjugate_def]
    refine le_antisymm (iSup_le fun y ↦ by dsimp only [g, ψg]; rw [← EReal.coe_sub]; simp)
      (le_trans (by dsimp only [g, ψg]; rw [← EReal.coe_sub]; simp)
        (le_iSup (fun y : ℝ ↦ (ψg y : EReal) - g y) 0))
  have hprimal : primalVal f g id = ((0 : ℝ) : EReal) := by
    rw [primalVal_def]
    have h0 (x : ℝ) : f x + g (id x) = ((0 : ℝ) : EReal) := by
      dsimp only [f, g, id_eq]; rw [← EReal.coe_add]; simp
    simp_rw [h0]; exact ciInf_const
  have hlag_ψg (x : ℝ) : lagrangian f g id x ψg = ((0 : ℝ) : EReal) := by
    rw [lagrangian_def, hconj_ψg]; dsimp only [f, ψg, id_eq]
    rw [← EReal.coe_add, ← EReal.coe_sub]; simp
  have hlp : lagrangePrimalVal f g id (phiQuadNeg ℝ) = ((0 : ℝ) : EReal) := by
    refine le_antisymm ((lagrangePrimalVal_le_primalVal hf_bot hg_bot id _).trans_eq hprimal) ?_
    rw [lagrangePrimalVal_def]
    exact le_iInf fun x ↦ (hlag_ψg x).symm.le.trans
      (le_biSup (fun ψ : ℝ → ℝ ↦ lagrangian f g id x ψ) hψg_mem)
  have hip : LagrangeHasIntersectionProp f g id (phiQuadNeg ℝ) (phiQuadNeg ℝ) := fun α hα ↦ by
    rw [hlp, EReal.coe_lt_coe_iff] at hα
    have hconst : (fun _ : ℝ ↦ α) ∈ Convex.phiSupport (phiQuadNeg ℝ)
        (fun x ↦ lagrangian f g id x ψg) := Convex.mem_phiSupport_iff.2
      ⟨mem_phiQuadNeg_iff.2 ⟨0, 0, α, le_rfl, by ext x; simp⟩,
        fun x ↦ by rw [hlag_ψg x, EReal.coe_le_coe_iff]; exact hα.le⟩
    exact ⟨ψg, hψg_mem, ψg, hψg_mem, fun _ ↦ α, hconst, fun _ ↦ α, hconst,
      Convex.hasIntersectionProperty_of_ge fun _ ↦ le_rfl⟩
  have hV_ne (y : ℝ) (hy : y ≠ 0) : optValFun f g id y = ⊥ := by
    rw [optValFun_def, iInf_eq_bot]; intro a ha
    cases a with
    | bot => exact absurd rfl ha.ne
    | top =>
      refine ⟨0, ?_⟩
      rw [perturbFun_def]; dsimp only [f, g, id_eq]; rw [← EReal.coe_add]; exact EReal.coe_lt_top _
    | coe r =>
      refine ⟨(1 - r - y ^ 2) / (2 * y), ?_⟩
      rw [perturbFun_def]; dsimp only [f, g, id_eq]; rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
      have : (1 - r - y ^ 2) / (2 * y) * (2 * y) = 1 - r - y ^ 2 :=
        div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hy)
      nlinarith
  refine ⟨f, g, hf_bot, hg_bot, ⟨0, by simp [f], by simp [g]⟩, convex_phiQuadNeg ℝ,
    mem_phiQuadNeg_iff.2 ⟨0, 0, 0, le_rfl, by ext x; simp⟩, fun ψ hψ ↦ by
      rcases mem_phiQuadNeg_iff.1 hψ with ⟨a, u, c, _, rfl⟩
      exact ((continuous_const.mul (continuous_norm.pow 2)).add
        (continuous_const.inner continuous_id)).add continuous_const,
    by rw [hlp, hprimal], by rw [hprimal]; exact EReal.coe_lt_top 0, hip, fun hlsc ↦ ?_⟩
  have hev := hlsc ((-1 : ℝ) : EReal) (by
    dsimp only; rw [gt_iff_lt, optValFun_zero, hprimal, EReal.coe_lt_coe_iff]; norm_num)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hev
  have hy_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith
  have hlt : ((-1 : ℝ) : EReal) < optValFun f g id (δ / 2) := hsub hy_mem
  rw [hV_ne (δ / 2) (ne_of_gt (half_pos hδ))] at hlt; exact not_lt_bot hlt

/-- **Sharp repair of Theorem 6.5 `(iii) ⇒ (ii)`**: on an additive group `Y`, if `Ψ` is
translation-additive (`ψ (z + y) - ψ z = ψ y - ψ 0`), `Φ` contains all constants,
`val(LP) = val(CP)`, and `optValFun f g L` is `Ψ`-convex at `0`, then the intersection property
holds. -/
theorem intersectionProperty_of_optValFun_phiConvexAt_zero [AddCommGroup Y]
    {f : X → EReal} {g : Y → EReal} {L : X → Y} {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)}
    (hΨ_trans : ∀ ψ ∈ Ψ, ∀ z y : Y, ψ (z + y) - ψ z = ψ y - ψ 0)
    (hΦ_const : ∀ c : ℝ, (fun _ : X ↦ c) ∈ Φ)
    (hcpLp : lagrangePrimalVal f g L Ψ = primalVal f g L)
    (hV : Convex.IsPhiConvexAt Ψ (optValFun f g L) 0) :
    LagrangeHasIntersectionProp f g L Φ Ψ := by
  intro α hα
  have hα' : (α : EReal) < ⨆ ψ ∈ Convex.phiSupport Ψ (optValFun f g L), (ψ 0 : EReal) := by
    rwa [hcpLp, ← optValFun_zero, (Convex.isPhiConvexAt_def Ψ (optValFun f g L) 0).1 hV] at hα
  obtain ⟨ψ, hψ_lt⟩ := lt_iSup_iff.1 hα'
  have hψ_supp : ψ ∈ Convex.phiSupport Ψ (optValFun f g L) := by
    by_contra hnot; simp [hnot] at hψ_lt
  have hα_lt : (α : EReal) < (ψ 0 : EReal) := by simpa [hψ_supp] using hψ_lt
  have hψΨ : ψ ∈ Ψ := (Convex.mem_phiSupport_iff.1 hψ_supp).1
  have htop_lag (ψ' : Y → ℝ) (hc : Convex.phiConjugate g ψ' ≠ ⊤) (x : X) (hx : f x = ⊤) :
      (α : EReal) ≤ lagrangian f g L x ψ' := by
    rw [lagrangian_def, hx, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    cases hc' : Convex.phiConjugate g ψ' with
    | top => exact absurd hc' hc
    | bot => simp [sub_eq_add_neg]
    | coe c =>
      rw [sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_of_ne_bot (EReal.coe_ne_bot (-c))]
      exact le_top
  have mk_witness (ψ' : Y → ℝ) (hψ' : ψ' ∈ Ψ) (hle : ∀ x, (α : EReal) ≤ lagrangian f g L x ψ') :
      ∃ ψ₁ ∈ Ψ, ∃ ψ₂ ∈ Ψ,
        ∃ φ₁ ∈ Convex.phiSupport Φ (fun x ↦ lagrangian f g L x ψ₁),
        ∃ φ₂ ∈ Convex.phiSupport Φ (fun x ↦ lagrangian f g L x ψ₂),
          Convex.HasIntersectionProperty φ₁ φ₂ α :=
    let hs := Convex.mem_phiSupport_iff.2 ⟨hΦ_const α, hle⟩
    ⟨ψ', hψ', ψ', hψ', fun _ ↦ α, hs, fun _ ↦ α, hs,
      Convex.hasIntersectionProperty_of_ge fun _ ↦ le_rfl⟩
  by_cases hf_dom : ∃ x₀ : X, f x₀ ≠ ⊤
  · have hle_pt (x : X) (z : Y) : (ψ (z - L x) : EReal) ≤ f x + g z := by
      have hVle := (Convex.mem_phiSupport_iff.1 hψ_supp).2 (z - L x)
      rw [optValFun_def] at hVle
      simpa [perturbFun_def, add_sub_cancel] using hVle.trans (iInf_le _ x)
    have hf_bot (x : X) : f x ≠ ⊥ := fun hbot ↦ by
      have h0 := hle_pt x 0; rw [hbot, EReal.bot_add] at h0
      exact absurd h0 (not_le_of_gt (EReal.bot_lt_coe _))
    have hbound (x : X) (r : ℝ) (hr : f x = (r : EReal)) :
        Convex.phiConjugate g ψ ≤ ((r + ψ (L x) - ψ 0 : ℝ) : EReal) := by
      refine Convex.phiConjugate_le_iff.2 fun z ↦ ?_
      have hz := hle_pt x z; rw [hr] at hz
      have htr := hΨ_trans ψ hψΨ (L x) (z - L x); rw [add_sub_cancel] at htr
      cases hgz : g z with
      | bot => rw [hgz, EReal.add_bot] at hz; exact absurd hz (not_le_of_gt (EReal.bot_lt_coe _))
      | top => simp [sub_eq_add_neg]
      | coe rg =>
        rw [hgz, ← EReal.coe_add, EReal.coe_le_coe_iff] at hz
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
    obtain ⟨x₀, hx₀⟩ := hf_dom
    have hconj_ne_top : Convex.phiConjugate g ψ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _)
      (hbound x₀ (f x₀).toReal (EReal.coe_toReal hx₀ (hf_bot x₀)).symm)
    refine mk_witness ψ hψΨ fun x ↦ ?_
    cases hfx : f x with
    | bot => exact absurd hfx (hf_bot x)
    | top => exact htop_lag ψ hconj_ne_top x hfx
    | coe rf =>
      have hbx := hbound x rf hfx; rw [lagrangian_def, hfx]
      cases hc : Convex.phiConjugate g ψ with
      | top => exact absurd hc hconj_ne_top
      | bot => simp [sub_eq_add_neg]
      | coe c =>
        rw [hc, EReal.coe_le_coe_iff] at hbx
        rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith [EReal.coe_lt_coe_iff.1 hα_lt]
  · push Not at hf_dom
    by_cases hX : Nonempty X
    · obtain ⟨x₀⟩ := hX
      obtain ⟨ψ', hψ'_lt⟩ := lt_iSup_iff.1
        (hα.trans_le (by rw [lagrangePrimalVal_def]; exact iInf_le _ x₀))
      have hψ'Ψ : ψ' ∈ Ψ := by by_contra hnot; simp [hnot] at hψ'_lt
      have hlt' : (α : EReal) < lagrangian f g L x₀ ψ' := by simpa [hψ'Ψ] using hψ'_lt
      have hconj_ne_top : Convex.phiConjugate g ψ' ≠ ⊤ := fun htop ↦ by
        rw [lagrangian_def, htop, sub_eq_add_neg, EReal.neg_top, EReal.add_bot] at hlt'
        exact not_lt_bot hlt'
      exact mk_witness ψ' hψ'Ψ fun x ↦ htop_lag ψ' hconj_ne_top x (hf_dom x)
    · exact mk_witness ψ hψΨ fun x ↦ (hX ⟨x⟩).elim

/-- Helper: properties of the quartic-quadratic witness `f x = (x² - 1)²`, `g y = 2 y²` on `ℝ`
with `Φ = Ψ = phiConv ℝ`, reused in Theorem 6.5 `(iii) ⇒ (ii)` and Corollary 6.8 `(i) ⇒ (iii)`. -/
private theorem quarticQuad_properties :
    let f : ℝ → EReal := fun x ↦ (((x ^ 2 - 1) ^ 2 : ℝ) : EReal)
    let g : ℝ → EReal := fun y ↦ ((2 * y ^ 2 : ℝ) : EReal)
    (∀ x, f x ≠ ⊥) ∧ (∀ y, g y ≠ ⊥) ∧
    (∀ y, Convex.phiBiconjugate (phiConv ℝ) g y = g y) ∧
    primalVal f g id = ((1 : ℝ) : EReal) ∧
    lagrangePrimalVal f g id (phiConv ℝ) = ((1 : ℝ) : EReal) ∧
    lagrangeDualVal f g id (phiConv ℝ) ≤ ((0 : ℝ) : EReal) ∧
    (∀ y : ℝ, |y| ≤ 1 → ((1 - 8 * |y| : ℝ) : EReal) ≤ optValFun f g id y) := by
  dsimp only
  let f : ℝ → EReal := fun x ↦ (((x ^ 2 - 1) ^ 2 : ℝ) : EReal)
  let g : ℝ → EReal := fun y ↦ ((2 * y ^ 2 : ℝ) : EReal)
  have hf_bot : ∀ x, f x ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hg_bot : ∀ y, g y ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hg_biconj (y : ℝ) : Convex.phiBiconjugate (phiConv ℝ) g y = g y := by
    refine le_antisymm (Convex.phiBiconjugate_le (phiConv ℝ) hg_bot y) ?_
    rw [Convex.phiBiconjugate_eq_iSup_phiSupport (isClosedUnderAddConst_phiConv ℝ) hg_bot]
    have hφ_mem : (fun z : ℝ ↦ 4 * y * z + -(2 * y ^ 2)) ∈ Convex.phiSupport (phiConv ℝ) g :=
      Convex.mem_phiSupport_iff.2 ⟨mem_phiConv_iff.2
        ⟨(4 * y) • ContinuousLinearMap.id ℝ ℝ, -(2 * y ^ 2), by ext z; simp⟩,
        fun z ↦ by dsimp only [g]; rw [EReal.coe_le_coe_iff]; nlinarith [sq_nonneg (z - y)]⟩
    have hval : g y = (((4 * y * y + -(2 * y ^ 2) : ℝ)) : EReal) := by
      dsimp only [g]; rw [EReal.coe_eq_coe_iff]; ring
    exact hval.le.trans (le_biSup (fun ψ : ℝ → ℝ ↦ (ψ y : EReal)) hφ_mem)
  have hprimal : primalVal f g id = ((1 : ℝ) : EReal) := by
    rw [primalVal_def]
    refine le_antisymm ((iInf_le (fun x : ℝ ↦ f x + g (id x)) 0).trans_eq (by
        dsimp only [f, g, id_eq]; rw [← EReal.coe_add, EReal.coe_eq_coe_iff]; ring))
      (le_iInf fun x ↦ by
        dsimp only [f, g, id_eq]; rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        nlinarith [sq_nonneg (x ^ 2)])
  have hlp : lagrangePrimalVal f g id (phiConv ℝ) = ((1 : ℝ) : EReal) := by
    rw [lagrangePrimalVal_eq_iInf_biconjugate hf_bot]
    simp_rw [hg_biconj]; rw [← primalVal_def]; exact hprimal
  have hld : lagrangeDualVal f g id (phiConv ℝ) ≤ ((0 : ℝ) : EReal) := by
    rw [lagrangeDualVal_def]; refine iSup₂_le fun ψ hψ ↦ ?_
    rcases mem_phiConv_iff.1 hψ with ⟨u, c, rfl⟩
    let a : ℝ := u 1
    have hconj_ge : ((a ^ 2 / 8 + c : ℝ) : EReal) ≤ Convex.phiConjugate g (fun z ↦ u z + c) := by
      have hsub := Convex.sub_le_phiConjugate g (fun z ↦ u z + c) (a / 4)
      dsimp only [g] at hsub; rw [← EReal.coe_sub] at hsub
      refine le_trans ?_ hsub
      rw [EReal.coe_le_coe_iff, strongDual_real_apply u (a / 4)]; dsimp only [a]; ring_nf; rfl
    have hpt (x₀ : ℝ) (hx0 : (x₀ ^ 2 - 1) ^ 2 = 0) (hle : x₀ * a - a ^ 2 / 8 ≤ 0) :
        lagrangian f g id x₀ (fun z ↦ u z + c) ≤ ((0 : ℝ) : EReal) := by
      rw [lagrangian_def]; dsimp only [f, id_eq]; rw [hx0, strongDual_real_apply u x₀]
      cases hc : Convex.phiConjugate g (fun z ↦ u z + c) with
      | bot => exact absurd hc (ne_of_gt ((EReal.bot_lt_coe _).trans_le hconj_ge))
      | top => simp [sub_eq_add_neg]
      | coe r =>
        rw [hc, EReal.coe_le_coe_iff] at hconj_ge
        rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        dsimp only [a] at hconj_ge hle; linarith
    rcases le_total a 0 with ha | ha
    · exact (iInf_le _ (1 : ℝ)).trans (hpt 1 (by norm_num) (by nlinarith [sq_nonneg a]))
    · exact (iInf_le _ (-1 : ℝ)).trans (hpt (-1) (by norm_num) (by nlinarith [sq_nonneg a]))
  have hV_low (y : ℝ) (hy : |y| ≤ 1) : ((1 - 8 * |y| : ℝ) : EReal) ≤ optValFun f g id y := by
    rw [optValFun_def]; refine le_iInf fun x ↦ ?_
    rw [perturbFun_def]; dsimp only [f, g, id_eq]; rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hxy : -(|x| * |y|) ≤ x * y := by rw [← abs_mul]; exact neg_abs_le (x * y)
    rcases le_total |x| 2 with hx2 | hx2
    · have : |x| * |y| ≤ 2 * |y| := mul_le_mul_of_nonneg_right hx2 (abs_nonneg y)
      nlinarith [sq_nonneg (x ^ 2), sq_nonneg y]
    · have h1 : |x| * |y| ≤ |x| := mul_le_of_le_one_right (abs_nonneg x) hy
      have hsq : 4 ≤ |x| ^ 2 := by nlinarith
      have h2 : 4 * |x| ≤ |x| ^ 4 := by nlinarith [sq_nonneg |x|]
      have hx4 : x ^ 4 = |x| ^ 4 := by
        calc x ^ 4 = (x ^ 2) ^ 2 := by ring
          _ = (|x| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |x| ^ 4 := by ring
      nlinarith [abs_nonneg y, sq_nonneg y]
  exact ⟨hf_bot, hg_bot, hg_biconj, hprimal, hlp, hld, hV_low⟩

/-- **Counterexample to unamended Theorem 6.5 `(iii) ⇒ (ii)`**: for `f x = (x² - 1)²`,
`g y = 2 y²`, `L = id`, `Φ = Ψ = phiConv ℝ`, we have `g^{**}_Ψ = g`, condition
`\label{eq:CP-LP cond 2}` holds for every `y`, every `ψ ∈ Ψ` is continuous, and `optValFun` is
lower semicontinuous at `0`, yet `val(LD) ≤ 0 < 1 = val(LP)`, so the intersection property fails.
-/
theorem thm_lagrangeIntersection_iii_to_ii_counterexample :
    ∃ (f g : ℝ → EReal),
      (∀ x, f x ≠ ⊥) ∧ (∀ y, g y ≠ ⊥) ∧
      (∃ x : ℝ, x ∈ Convex.effectiveDomain f ∧ id x ∈ Convex.effectiveDomain g) ∧
      (∀ ψ ∈ phiConv ℝ, Continuous ψ) ∧
      (∀ y : ℝ, Convex.phiBiconjugate (phiConv ℝ) g y = g y) ∧
      (∀ y : ℝ, (⨅ x : ℝ, (f x + Convex.phiBiconjugate (phiConv ℝ) g (id x + y))) =
        optValFun f g id y) ∧
      primalVal f g id < ⊤ ∧
      LowerSemicontinuousAt (optValFun f g id) 0 ∧
      lagrangeDualVal f g id (phiConv ℝ) < lagrangePrimalVal f g id (phiConv ℝ) ∧
      ¬ LagrangeHasIntersectionProp f g id (phiConv ℝ) (phiConv ℝ) := by
  let f : ℝ → EReal := fun x ↦ (((x ^ 2 - 1) ^ 2 : ℝ) : EReal)
  let g : ℝ → EReal := fun y ↦ ((2 * y ^ 2 : ℝ) : EReal)
  obtain ⟨hf_bot, hg_bot, hg_bi, hprimal, hlp, hld, hV_low⟩ := quarticQuad_properties
  have hlsc : LowerSemicontinuousAt (optValFun f g id) 0 := by
    intro b hb
    rw [optValFun_zero, hprimal] at hb
    have hex : ∃ ε : ℝ, 0 < ε ∧ b < ((1 - ε : ℝ) : EReal) := by
      cases b with
      | top => exact absurd hb (not_lt_of_ge le_top)
      | bot => exact ⟨1 / 2, by norm_num, EReal.bot_lt_coe _⟩
      | coe r =>
        have hr : r < 1 := EReal.coe_lt_coe_iff.1 hb
        exact ⟨(1 - r) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    obtain ⟨ε, hε, hb_lt⟩ := hex
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one (by linarith : 0 < ε / 8))]
      with y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    have hy1 : |y| ≤ 1 := le_of_lt (lt_of_lt_of_le hy (min_le_left _ _))
    have hy8 : 8 * |y| < ε := by linarith [lt_of_lt_of_le hy (min_le_right _ _)]
    exact hb_lt.trans_le ((EReal.coe_le_coe_iff.2 (by linarith)).trans (hV_low y hy1))
  have hgap : lagrangeDualVal f g id (phiConv ℝ) < lagrangePrimalVal f g id (phiConv ℝ) :=
    hld.trans_lt (hlp.symm ▸ EReal.coe_lt_coe_iff.2 zero_lt_one)
  refine ⟨f, g, hf_bot, hg_bot,
    ⟨0, ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩⟩,
    fun ψ hψ ↦ by
      rcases mem_phiConv_iff.1 hψ with ⟨u, c, rfl⟩
      exact u.continuous.add continuous_const,
    hg_bi, fun y ↦ by rw [optValFun_def]; congr 1; ext x; rw [perturbFun_def, hg_bi],
    by rw [hprimal]; exact EReal.coe_lt_top 1, hlsc, hgap, fun hip ↦ ?_⟩
  have hconst (c : ℝ) : (fun _ : ℝ ↦ c) ∈ phiConv ℝ :=
    (isClosedUnderAddConst_phiConv ℝ).const_mem (zero_mem_phiConv ℝ) c
  exact hgap.ne ((lagrangeZeroGap_iff_intersectionProperty hf_bot ⟨0, by simp [g]⟩
    (convex_phiConv ℝ) hconst).1 hip).symm

/-- **Proposition 6.6 (`\label{prop:intersection-1}`)**: under feasibility, convexity of `Ψ`,
constant functions in `Φ`, and `val(LP) = val(CP)`, the intersection property is equivalent to
zero duality gap `val(CP) = val(LP) = val(LD) < ⊤`. -/
theorem lagrangeZeroGap_iff_intersectionProperty_of_cpEqLp {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) {L : X → Y}
    (hfeas : ∃ x : X, x ∈ Convex.effectiveDomain f ∧ L x ∈ Convex.effectiveDomain g)
    {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)} (hΨ_conv : Convex ℝ Ψ)
    (hΦ_const : ∀ c : ℝ, (fun _ : X ↦ c) ∈ Φ)
    (hcpLp : lagrangePrimalVal f g L Ψ = primalVal f g L) :
    LagrangeHasIntersectionProp f g L Φ Ψ ↔
      (primalVal f g L = lagrangePrimalVal f g L Ψ ∧
        lagrangePrimalVal f g L Ψ = lagrangeDualVal f g L Ψ ∧ primalVal f g L < ⊤) := by
  obtain ⟨xf, hxf_f, hxf_g⟩ := hfeas
  have hptop : primalVal f g L < ⊤ :=
    (by rw [primalVal_def]; exact iInf_le _ xf : primalVal f g L ≤ f xf + g (L xf)).trans_lt
      (lt_top_iff_ne_top.2 (EReal.add_ne_top hxf_f.2 hxf_g.2))
  rw [lagrangeZeroGap_iff_intersectionProperty hf_bot ⟨L xf, hxf_g⟩ hΨ_conv hΦ_const]
  exact ⟨fun h ↦ ⟨hcpLp.symm, h, hptop⟩, fun h ↦ h.2.1⟩

private theorem ereal_sub_lt_coe_of_lt_add {a : EReal} {v ε : ℝ}
    (h : a < ((v + ε : ℝ) : EReal)) : a - (ε : EReal) < (v : EReal) := by
  cases a with
  | bot => simp [sub_eq_add_neg]
  | top => exact absurd h (not_lt_of_ge le_top)
  | coe s =>
    rw [EReal.coe_lt_coe_iff] at h; rw [← EReal.coe_sub, EReal.coe_lt_coe_iff]; linarith

/-- **Lemma 6.7 (repaired with `ε > 0` and `val(CP) ≠ ⊥`)**: when `val(CP)` is finite,
`val(CP) = val(LP)` if and only if for every `ε > 0`, some `x` satisfies
`f x + g (L x) - ε < val(LP)`. -/
theorem cpEqLp_iff_forall_eps_exists_lt {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (L : X → Y) (Ψ : Set (Y → ℝ))
    (hfin_top : primalVal f g L < ⊤) (hfin_bot : primalVal f g L ≠ ⊥) :
    primalVal f g L = lagrangePrimalVal f g L Ψ ↔
      ∀ ε > (0 : ℝ), ∃ x : X, f x + g (L x) - (ε : EReal) < lagrangePrimalVal f g L Ψ := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ, primalVal f g L = (v : EReal) :=
    ⟨_, (EReal.coe_toReal hfin_top.ne hfin_bot).symm⟩
  constructor
  · intro heq ε hε
    have hlt : primalVal f g L < ((v + ε : ℝ) : EReal) := by
      rw [hv, EReal.coe_lt_coe_iff]; linarith
    rw [primalVal_def, iInf_lt_iff] at hlt; obtain ⟨x, hx⟩ := hlt
    exact ⟨x, heq ▸ hv ▸ ereal_sub_lt_coe_of_lt_add hx⟩
  · intro h
    refine le_antisymm (ereal_le_of_forall_coe_lt fun α hα ↦ ?_)
      (lagrangePrimalVal_le_primalVal hf_bot hg_bot L Ψ)
    have hαv : α < v := EReal.coe_lt_coe_iff.1 (hv ▸ hα)
    obtain ⟨x, hx⟩ := h (v - α) (by linarith)
    have hv_le : (v : EReal) ≤ f x + g (L x) := by rw [← hv, primalVal_def]; exact iInf_le _ x
    have hα_eq : (α : EReal) = (v : EReal) - ((v - α : ℝ) : EReal) := by
      rw [← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring
    exact hα_eq.le.trans ((EReal.sub_le_sub hv_le le_rfl).trans hx.le)

/-- **Counterexample to Lemma 6.7 at `ε = 0`**: for `f = g = 0`, `val(CP) = val(LP) = 0`, yet
no `x` satisfies `f x + g x - 0 < val(LP)`. -/
theorem lemma_cpEqLp_zero_eps_counterexample :
    ∃ (f g : ℝ → EReal),
      (∀ x, f x ≠ ⊥) ∧ (∀ y, g y ≠ ⊥) ∧ primalVal f g id < ⊤ ∧ primalVal f g id ≠ ⊥ ∧
      primalVal f g id = lagrangePrimalVal f g id (phiConv ℝ) ∧
      ¬ (∃ x : ℝ, f x + g (id x) - ((0 : ℝ) : EReal) < lagrangePrimalVal f g id (phiConv ℝ)) := by
  let f : ℝ → EReal := fun _ ↦ ((0 : ℝ) : EReal)
  let g : ℝ → EReal := fun _ ↦ ((0 : ℝ) : EReal)
  have hprimal : primalVal f g id = ((0 : ℝ) : EReal) := by
    rw [primalVal_def]
    have h0 (x : ℝ) : f x + g (id x) = ((0 : ℝ) : EReal) := by
      dsimp only [f, g, id_eq]; rw [← EReal.coe_add]; simp
    simp_rw [h0]; exact ciInf_const
  have hconj0 : Convex.phiConjugate g (0 : ℝ → ℝ) = ((0 : ℝ) : EReal) := by
    rw [Convex.phiConjugate_def]
    have h0 (y : ℝ) : ((0 : ℝ → ℝ) y : EReal) - g y = ((0 : ℝ) : EReal) := by
      dsimp only [g]; rw [Pi.zero_apply, ← EReal.coe_sub]; simp
    simp_rw [h0]; exact ciSup_const
  have hlp : lagrangePrimalVal f g id (phiConv ℝ) = ((0 : ℝ) : EReal) := by
    refine le_antisymm ((lagrangePrimalVal_le_primalVal (fun _ ↦ EReal.coe_ne_bot _)
      (fun _ ↦ EReal.coe_ne_bot _) id _).trans_eq hprimal) ?_
    rw [lagrangePrimalVal_def]
    refine le_iInf fun x ↦ le_trans ?_
      (le_biSup (fun ψ : ℝ → ℝ ↦ lagrangian f g id x ψ) (zero_mem_phiConv ℝ))
    rw [lagrangian_def, hconj0]; dsimp only [f]
    rw [Pi.zero_apply, ← EReal.coe_add, ← EReal.coe_sub]; simp
  refine ⟨f, g, fun _ ↦ EReal.coe_ne_bot _, fun _ ↦ EReal.coe_ne_bot _,
    by rw [hprimal]; exact EReal.coe_lt_top 0, by rw [hprimal]; exact EReal.coe_ne_bot 0,
    by rw [hprimal, hlp], fun ⟨x, hx⟩ ↦ ?_⟩
  rw [hlp] at hx; dsimp only [f, g, id_eq] at hx
  rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hx; linarith

/-- **Counterexample to Lemma 6.7 at `val(CP) = ⊥`**: for `f x = x`, `g = 0`, we have
`val(CP) = val(LP) = ⊥ < ⊤`, yet no `x` satisfies `f x + g x - 1 < ⊥`. -/
theorem lemma_cpEqLp_bot_counterexample :
    ∃ (f g : ℝ → EReal),
      (∀ x, f x ≠ ⊥) ∧ (∀ y, g y ≠ ⊥) ∧ primalVal f g id < ⊤ ∧
      primalVal f g id = lagrangePrimalVal f g id (phiConv ℝ) ∧
      ¬ (∀ ε > (0 : ℝ), ∃ x : ℝ,
        f x + g (id x) - (ε : EReal) < lagrangePrimalVal f g id (phiConv ℝ)) := by
  let f : ℝ → EReal := fun x ↦ (x : EReal)
  let g : ℝ → EReal := fun _ ↦ ((0 : ℝ) : EReal)
  obtain ⟨hf_bot, hg_bot, hprimal, hlp⟩ := linearZero_primal_bot
  refine ⟨f, g, hf_bot, hg_bot, by rw [hprimal]; exact bot_lt_top, by rw [hprimal, hlp],
    fun h ↦ by obtain ⟨_, hx⟩ := h 1 zero_lt_one; rw [hlp] at hx; exact not_lt_bot hx⟩

/-- **Corollary 6.8, `(ii) ⇔ (iii)` (repaired with `val(CP) ≠ ⊥`)**: approximate subdifferential
optimality is equivalent to zero duality gap `val(CP) = val(LP) = val(LD) < ⊤`. -/
theorem cor_lagrangeBest_ii_iff_iii {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) {L : X → Y}
    {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)} (h0Φ : (0 : X → ℝ) ∈ Φ)
    (hfin_bot : primalVal f g L ≠ ⊥) :
    (∀ ε > (0 : ℝ), ∃ x : X, ∃ ψ ∈ Convex.phiEpsSubdiff Ψ g ε (L x),
      (0 : X → ℝ) ∈ Convex.phiEpsSubdiff Φ (fun z ↦ f z + (ψ (L z) : EReal)) ε x) ↔
      (primalVal f g L = lagrangePrimalVal f g L Ψ ∧
        lagrangePrimalVal f g L Ψ = lagrangeDualVal f g L Ψ ∧ primalVal f g L < ⊤) :=
  ⟨zeroGap_of_epsSubdiff hf_bot hg_bot hfin_bot,
    fun ⟨h1, h2, h3⟩ ↦ epsSubdiff_of_zeroGap hf_bot hg_bot h0Φ hfin_bot h1 h2 h3⟩

/-- **Corollary 6.8, `(ii) ⇒ (i)` (`\label{cor:Lagrange zero gap best}`)**: approximate
subdifferential optimality implies condition `(i)` unconditionally. -/
theorem cor_lagrangeBest_ii_to_i {f : X → EReal} {g : Y → EReal} {L : X → Y}
    {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)}
    (hii : ∀ ε > (0 : ℝ), ∃ x : X, ∃ ψ ∈ Convex.phiEpsSubdiff Ψ g ε (L x),
      (0 : X → ℝ) ∈ Convex.phiEpsSubdiff Φ (fun z ↦ f z + (ψ (L z) : EReal)) ε x) :
    ∀ ε > (0 : ℝ), ∃ x : X, f x + g (L x) - (ε : EReal) ≤ lagrangePrimalVal f g L Ψ := by
  intro ε hε
  obtain ⟨x, ψ, hψ, h0⟩ := hii (ε / 2) (half_pos hε)
  obtain ⟨hψΨ, _, _, hbound⟩ := le_lagrangian_of_epsSubdiff hψ h0
  have h2 : (2 * (ε / 2) : ℝ) = ε := by ring
  rw [h2] at hbound
  refine ⟨x, (le_iInf hbound).trans ?_⟩
  exact (by rw [lagrangeDualVal_def]; exact le_biSup (fun ψ' ↦ ⨅ z, lagrangian f g L z ψ') hψΨ :
    _ ≤ lagrangeDualVal f g L Ψ).trans (lagrangeDualVal_le_lagrangePrimalVal f g L Ψ)

/-- **Counterexample to unamended Corollary 6.8 `(i) ⇒ (iii)` and `(i) ⇒ (ii)`**: for
`f x = (x² - 1)²`, `g y = 2 y²`, `L = id`, `Φ = Ψ = phiConv ℝ`, condition `(i)` holds for every
`ε > 0`, yet `val(LD) < val(LP)` so both `(iii)` and `(ii)` fail. -/
theorem cor_lagrangeBest_i_to_iii_counterexample :
    ∃ (f g : ℝ → EReal),
      (∀ x, f x ≠ ⊥) ∧ (∀ y, g y ≠ ⊥) ∧
      (∃ x : ℝ, x ∈ Convex.effectiveDomain f ∧ id x ∈ Convex.effectiveDomain g) ∧
      primalVal f g id < ⊤ ∧ primalVal f g id ≠ ⊥ ∧
      (∀ ε > (0 : ℝ), ∃ x : ℝ,
        f x + g (id x) - (ε : EReal) ≤ lagrangePrimalVal f g id (phiConv ℝ)) ∧
      ¬ (primalVal f g id = lagrangePrimalVal f g id (phiConv ℝ) ∧
        lagrangePrimalVal f g id (phiConv ℝ) = lagrangeDualVal f g id (phiConv ℝ) ∧
        primalVal f g id < ⊤) ∧
      ¬ (∀ ε > (0 : ℝ), ∃ x : ℝ, ∃ ψ ∈ Convex.phiEpsSubdiff (phiConv ℝ) g ε (id x),
        (0 : ℝ → ℝ) ∈ Convex.phiEpsSubdiff (phiConv ℝ)
          (fun z ↦ f z + (ψ (id z) : EReal)) ε x) := by
  let f : ℝ → EReal := fun x ↦ (((x ^ 2 - 1) ^ 2 : ℝ) : EReal)
  let g : ℝ → EReal := fun y ↦ ((2 * y ^ 2 : ℝ) : EReal)
  obtain ⟨hf_bot, hg_bot, _, hprimal, hlp, hld, _⟩ := quarticQuad_properties
  have hnot_iii : ¬ (primalVal f g id = lagrangePrimalVal f g id (phiConv ℝ) ∧
      lagrangePrimalVal f g id (phiConv ℝ) = lagrangeDualVal f g id (phiConv ℝ) ∧
      primalVal f g id < ⊤) := fun h ↦
    (hld.trans_lt (hlp.symm ▸ EReal.coe_lt_coe_iff.2 zero_lt_one)).ne h.2.1.symm
  have hne_bot : primalVal f g id ≠ ⊥ := by rw [hprimal]; exact EReal.coe_ne_bot 1
  refine ⟨f, g, hf_bot, hg_bot,
    ⟨0, ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩⟩,
    by rw [hprimal]; exact EReal.coe_lt_top 1, hne_bot, fun ε hε ↦ ⟨0, ?_⟩, hnot_iii,
    fun hii ↦ hnot_iii ((cor_lagrangeBest_ii_iff_iii hf_bot hg_bot (zero_mem_phiConv ℝ) hne_bot).1
      hii)⟩
  rw [hlp]; dsimp only [f, g, id_eq]
  rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith

/-- **Sharp repair of Corollary 6.8**: replacing `val(LP)` with `val(LD)` in condition `(i)`
restores the full 3-way equivalence `(i') ⇔ (ii) ⇔ (iii)` whenever `val(CP) ≠ ⊥` and feasibility
holds. -/
theorem cor_lagrangeBest_repaired_tfae {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) {L : X → Y}
    (hfeas : ∃ x : X, x ∈ Convex.effectiveDomain f ∧ L x ∈ Convex.effectiveDomain g)
    {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)} (h0Φ : (0 : X → ℝ) ∈ Φ)
    (hfin_bot : primalVal f g L ≠ ⊥) :
    ((∀ ε > (0 : ℝ), ∃ x : X, f x + g (L x) - (ε : EReal) ≤ lagrangeDualVal f g L Ψ) ↔
      (∀ ε > (0 : ℝ), ∃ x : X, ∃ ψ ∈ Convex.phiEpsSubdiff Ψ g ε (L x),
        (0 : X → ℝ) ∈ Convex.phiEpsSubdiff Φ (fun z ↦ f z + (ψ (L z) : EReal)) ε x)) ∧
    ((∀ ε > (0 : ℝ), ∃ x : X, ∃ ψ ∈ Convex.phiEpsSubdiff Ψ g ε (L x),
        (0 : X → ℝ) ∈ Convex.phiEpsSubdiff Φ (fun z ↦ f z + (ψ (L z) : EReal)) ε x) ↔
      (primalVal f g L = lagrangePrimalVal f g L Ψ ∧
        lagrangePrimalVal f g L Ψ = lagrangeDualVal f g L Ψ ∧ primalVal f g L < ⊤)) := by
  have h23 := cor_lagrangeBest_ii_iff_iii (L := L) (Ψ := Ψ) hf_bot hg_bot h0Φ hfin_bot
  refine ⟨?_, h23⟩; rw [h23]
  obtain ⟨xf, hxf_f, hxf_g⟩ := hfeas
  have hptop : primalVal f g L < ⊤ :=
    (by rw [primalVal_def]; exact iInf_le _ xf : primalVal f g L ≤ f xf + g (L xf)).trans_lt
      (lt_top_iff_ne_top.2 (EReal.add_ne_top hxf_f.2 hxf_g.2))
  obtain ⟨v, hv⟩ : ∃ v : ℝ, primalVal f g L = (v : EReal) :=
    ⟨_, (EReal.coe_toReal hptop.ne hfin_bot).symm⟩
  constructor
  · intro hi'
    have hple : primalVal f g L ≤ lagrangeDualVal f g L Ψ := by
      refine ereal_le_of_forall_coe_lt fun α hα ↦ ?_
      have hαv : α < v := EReal.coe_lt_coe_iff.1 (hv ▸ hα)
      obtain ⟨x, hx⟩ := hi' (v - α) (by linarith)
      have hv_le : (v : EReal) ≤ f x + g (L x) := by rw [← hv, primalVal_def]; exact iInf_le _ x
      have hα_eq : (α : EReal) = (v : EReal) - ((v - α : ℝ) : EReal) := by
        rw [← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring
      exact hα_eq.le.trans ((EReal.sub_le_sub hv_le le_rfl).trans hx)
    have h1 := lagrangeDualVal_le_lagrangePrimalVal f g L Ψ
    have h2 := lagrangePrimalVal_le_primalVal hf_bot hg_bot L Ψ
    exact ⟨le_antisymm (hple.trans h1) h2, le_antisymm (h2.trans hple) h1, hptop⟩
  · rintro ⟨hcpLp, hlpLd, _⟩ ε hε
    have hlt : primalVal f g L < ((v + ε : ℝ) : EReal) := by
      rw [hv, EReal.coe_lt_coe_iff]; linarith
    rw [primalVal_def, iInf_lt_iff] at hlt; obtain ⟨x, hx⟩ := hlt
    exact ⟨x, (ereal_sub_lt_coe_of_lt_add hx).le.trans_eq (by rw [← hv, hcpLp, hlpLd])⟩

private theorem le_lagrangeDualVal_of_support {f : X → EReal} {g : Y → EReal}
    (hg_bot : ∀ y, g y ≠ ⊥) {L : X → Y} {Ψ : Set (Y → ℝ)} {α : ℝ} {ψ : Y → ℝ}
    (hψ : ψ ∈ Convex.phiSupport Ψ g)
    (hinf : (α : EReal) ≤ ⨅ x : X, (f x + (ψ (L x) : EReal))) :
    (α : EReal) ≤ lagrangeDualVal f g L Ψ := by
  have hc : Convex.phiConjugate g ψ ≤ 0 :=
    ((Convex.mem_phiSupport_iff_phiConjugate_le_zero hg_bot).1 hψ).2
  have hle_sub (a : EReal) : a ≤ a - Convex.phiConjugate g ψ := by
    cases h : Convex.phiConjugate g ψ with
    | top => rw [h] at hc; exact absurd hc (not_le_of_gt (EReal.coe_lt_top 0))
    | bot => cases a <;> simp [sub_eq_add_neg]
    | coe r =>
      have hr : r ≤ 0 := EReal.coe_le_coe_iff.1 (h ▸ hc)
      cases a with
      | bot => exact bot_le
      | top =>
        rw [sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_of_ne_bot (EReal.coe_ne_bot (-r))]
      | coe s => rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
  rw [lagrangeDualVal_def]
  exact (hinf.trans (iInf_mono fun x ↦ by rw [lagrangian_def]; exact hle_sub _)).trans
    (le_biSup (fun ψ' : Y → ℝ ↦ ⨅ x : X, lagrangian f g L x ψ') (Convex.mem_phiSupport_iff.1 hψ).1)

/-- **Proposition 6.9 (`\label{prop:new intersection}`)**: if `α : ℝ`, `ψ ∈ supp_Ψ g`, and
`x₀ ∈ A = {x | ∀ φ ∈ Ψ, φ(L x) ≤ g^*(φ)}` satisfy `α ≤ ⨅ x, (f x + ψ(L x))` and `f x₀ ≤ α`,
then `val(LP) = val(LD)`. -/
theorem lagrangeZeroGap_of_support_witness {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) {L : X → Y} {Ψ : Set (Y → ℝ)}
    {α : ℝ} {ψ : Y → ℝ} (hψ : ψ ∈ Convex.phiSupport Ψ g) {x₀ : X}
    (hA : ∀ φ ∈ Ψ, (φ (L x₀) : EReal) ≤ Convex.phiConjugate g φ)
    (hinf : (α : EReal) ≤ ⨅ x : X, (f x + (ψ (L x) : EReal))) (hfx₀ : f x₀ ≤ (α : EReal)) :
    lagrangePrimalVal f g L Ψ = lagrangeDualVal f g L Ψ := by
  have hbi_le : Convex.phiBiconjugate Ψ g (L x₀) ≤ 0 := by
    rw [Convex.phiBiconjugate_def]; refine iSup₂_le fun φ hφ ↦ ?_
    have hle := hA φ hφ
    cases hc : Convex.phiConjugate g φ with
    | bot => rw [hc] at hle; exact absurd hle (not_le_of_gt (EReal.bot_lt_coe _))
    | top => simp [sub_eq_add_neg]
    | coe c =>
      rw [hc, EReal.coe_le_coe_iff] at hle
      rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]; linarith
  have hlp_le : lagrangePrimalVal f g L Ψ ≤ (α : EReal) := by
    rw [lagrangePrimalVal_eq_iInf_biconjugate hf_bot]
    exact (iInf_le (fun x : X ↦ f x + Convex.phiBiconjugate Ψ g (L x)) x₀).trans
      ((add_le_add le_rfl hbi_le).trans (by rw [add_zero]; exact hfx₀))
  exact le_antisymm (hlp_le.trans (le_lagrangeDualVal_of_support hg_bot hψ hinf))
    (lagrangeDualVal_le_lagrangePrimalVal f g L Ψ)

/-- **Remark following Proposition 6.9 (Section 6.2)**: replacing `x₀ ∈ A` with `g (L x₀) ≤ 0`
yields zero duality gap across all three values `val(CP) = val(LP) = val(LD)`. -/
theorem zeroDualityGap_of_support_witness_nonpos {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) {L : X → Y} {Ψ : Set (Y → ℝ)}
    {α : ℝ} {ψ : Y → ℝ} (hψ : ψ ∈ Convex.phiSupport Ψ g) {x₀ : X}
    (hg₀ : g (L x₀) ≤ 0) (hinf : (α : EReal) ≤ ⨅ x : X, (f x + (ψ (L x) : EReal)))
    (hfx₀ : f x₀ ≤ (α : EReal)) :
    primalVal f g L = lagrangePrimalVal f g L Ψ ∧
      lagrangePrimalVal f g L Ψ = lagrangeDualVal f g L Ψ := by
  have hα_le := le_lagrangeDualVal_of_support hg_bot hψ hinf
  have hp_le : primalVal f g L ≤ (α : EReal) := by
    rw [primalVal_def]
    exact (iInf_le (fun x : X ↦ f x + g (L x)) x₀).trans
      ((add_le_add le_rfl hg₀).trans (by rw [add_zero]; exact hfx₀))
  have h1 := lagrangeDualVal_le_lagrangePrimalVal f g L Ψ
  have h2 := lagrangePrimalVal_le_primalVal hf_bot hg_bot L Ψ
  exact ⟨le_antisymm ((hp_le.trans hα_le).trans h1) h2,
    le_antisymm ((h2.trans hp_le).trans hα_le) h1⟩

end IntersectionAndZeroGap

end Papers.arxiv_2209_02177

end
