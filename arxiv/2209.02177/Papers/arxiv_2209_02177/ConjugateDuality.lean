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
import TauCeti.Data.EReal.Operations

/-!
# Zero Duality Gap for the Conjugate Dual (`arXiv:2209.02177`, Section 4)

Formalizes Section 4 of The Hung Tran and Ewa Bednarczuk, *Duality for Composite Optimization
Problem within the Framework of Abstract Convexity* (`arXiv:2209.02177`), under standard Lean
axioms.

## Main declarations

* Theorem 4.1 (`\label{thm:CP weak dual}`, `\label{eq:weak duality}`):
  `phiConjugate_add_comp_le_iInf`, `dualVal_le_primalVal`.
* Theorem 4.2 (`\label{thm:CP zero gap}`):
  `zero_mem_phiEpsSubdiff_iff_phiConjugate_zero_le`, `neg_comp_mem_phiEpsSubdiff_iff`,
  `zeroDualityGap_iff_exists_epsSubdiff`, `zeroDualityGap_iff_exists_zero_mem_phiEpsSubdiff`,
  `dualVal_eq_primalVal_iff_exists_epsSubdiff`.
* Theorem 4.3 (`\label{thm:CP zero gap v2}`):
  `zeroDualityGap_of_exists_epsSubdiff_pair`, `zeroDualityGap_iff_exists_epsSubdiff_pair`.
* Theorem 4.4 (`\label{thm:CP-strong dual}`) and Remark (`\label{eq: phi + psi L =0}`):
  `zeroDualityGap_and_isMin_of_exists_epsSubdiff_pair`,
  `zeroDualityGap_and_isMin_iff_exists_epsSubdiff_pair`,
  `zeroDualityGap_of_exact_cancellation`, `zeroDualityGap_and_isMin_of_exact_cancellation`.
* Proposition 4.5: `isWeaklyConvex_sub_mul_norm_comp_sq`.
* Corollary 4.6 (with counterexample and repair):
  `iInf_phiQuadHom_eq_iInf_vec`, `cor_quad_forward`, `cor_quad_iff_of_zero`,
  `cor_quad_converse_counterexample`.

## Source correspondence

Corresponds to `paper3_main.tex` (`arXiv:2209.02177`, Section 4,
lines 493--873).

## Formalization notes

* In Theorem 4.4 (`\label{thm:CP-strong dual}`), the domain membership is stated as
  `x ∈ dom g ∩ L(dom f)` (intended: `x ∈ dom f` and `L x ∈ dom g`) and condition (ii) writes
  `= val(DCP)` (intended: `= -val(DCP)`).
* In Corollary 4.6, `(i) ⇒ (ii)` holds for all `a, b ∈ ℝ` (fixing the typo `b_ε` → `b` without
  relying on the unforced step `u_ε = -L^* v_ε`), while `(ii) ⇒ (i)` fails for `a > 0` when
  `c = d = 0` (`cor_quad_converse_counterexample`) and holds sharply for `a = 0`
  (`cor_quad_iff_of_zero`).
-/

public section

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2209_02177

/-! ### Private `EReal` Arithmetic Helpers -/

section Helpers

private theorem ereal_le_of_forall_pos_le_add {a : EReal} {m : ℝ}
    (h : ∀ ε > (0 : ℝ), a ≤ (m : EReal) + (ε : EReal)) : a ≤ (m : EReal) := by
  cases a with
  | bot => exact bot_le
  | top =>
    have h1 := h 1 zero_lt_one
    rw [← EReal.coe_add] at h1
    exact absurd h1 (not_le_of_gt (EReal.coe_lt_top _))
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε' := h ε hε
    rwa [← EReal.coe_add, EReal.coe_le_coe_iff] at hε'

private theorem phiConjugate_add_comp_ne_bot_of_feas {X Y : Type*} {f : X → EReal} {g : Y → EReal}
    {L : X → Y} (hfeas : (Convex.effectiveDomain g ∩ L '' Convex.effectiveDomain f).Nonempty)
    (φ : X → ℝ) : Convex.phiConjugate (fun x ↦ f x + g (L x)) φ ≠ ⊥ := by
  rcases hfeas with ⟨_, hgL, x₀, hf₀, rfl⟩
  exact Convex.phiConjugate_ne_bot_of_ne_top (x := x₀) (EReal.add_ne_top hf₀.2 hgL.2) φ

private theorem exists_coe_of_mem_phiEpsSubdiff {X : Type*} {Φ : Set (X → ℝ)} {f : X → EReal}
    {ε : ℝ} {x : X} {φ : X → ℝ} (hφ : φ ∈ Convex.phiEpsSubdiff Φ f ε x) :
    ∃ rf sf : ℝ, f x = (rf : EReal) ∧ Convex.phiConjugate f φ = (sf : EReal) ∧
      rf + sf ≤ φ x + ε := by
  have hφ' := Convex.mem_phiEpsSubdiff_iff.1 hφ
  obtain ⟨rf, hrf⟩ : ∃ rf : ℝ, f x = (rf : EReal) :=
    ⟨(f x).toReal, (EReal.coe_toReal hφ'.2.1.2 hφ'.2.1.1).symm⟩
  have hfen := (mem_phiEpsSubdiff_iff_fenchel hφ'.2.1 hφ'.1).1 hφ
  have hne_bot : Convex.phiConjugate f φ ≠ ⊥ :=
    Convex.phiConjugate_ne_bot_of_ne_top (f := f) (x := x) hφ'.2.1.2 φ
  cases hc : Convex.phiConjugate f φ with
  | bot => exact absurd hc hne_bot
  | top =>
    rw [hrf, hc, EReal.add_top_of_ne_bot (EReal.coe_ne_bot rf), ← EReal.coe_add] at hfen
    exact absurd hfen (not_le_of_gt (EReal.coe_lt_top _))
  | coe sf =>
    rw [hrf, hc, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hfen
    exact ⟨rf, sf, hrf, rfl, hfen⟩

private theorem ne_top_of_phiConjugate_add_le {X Y : Type*} {f : X → EReal} {g : Y → EReal}
    {L : X → Y} {ψ : Y → ℝ} {ε : ℝ} {x : X}
    (hfeas : (Convex.effectiveDomain g ∩ L '' Convex.effectiveDomain f).Nonempty)
    (hle : Convex.phiConjugate (fun z ↦ f z + (ψ (L z) : EReal)) 0 ≤
      -f x - (ψ (L x) : EReal) + (ε : EReal)) : f x ≠ ⊤ := by
  intro htop
  rw [htop] at hle
  have hbot_rhs : -(⊤ : EReal) - (ψ (L x) : EReal) + (ε : EReal) = ⊥ := by simp [sub_eq_add_neg]
  rw [hbot_rhs] at hle
  rcases hfeas with ⟨_, _, x₀, hf₀, _⟩
  exact Convex.phiConjugate_ne_bot_of_ne_top (x := x₀)
    (EReal.add_ne_top hf₀.2 (EReal.coe_ne_top _)) 0 (le_bot_iff.1 hle)

private theorem add_lt_of_sub_lt_coe {a : EReal} {r m : ℝ}
    (h : a - (r : EReal) < (m : EReal)) : a < ((m + r : ℝ) : EReal) := by
  cases a with
  | bot => exact EReal.bot_lt_coe _
  | top => rw [EReal.top_sub_coe] at h; exact absurd h not_top_lt
  | coe s =>
    rw [← EReal.coe_sub, EReal.coe_lt_coe_iff] at h
    rw [EReal.coe_lt_coe_iff]
    linarith

private theorem exists_finite_point_of_phiConjugate_zero_eq_coe {X Y : Type*} {f : X → EReal}
    {g : Y → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) {L : X → Y} {m : ℝ}
    (hm : Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 = (m : EReal)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (x : X) (rf rg : ℝ), f x = (rf : EReal) ∧ g (L x) = (rg : EReal) ∧
      m - δ < -(rf + rg) := by
  have hlt : ((m - δ : ℝ) : EReal) < Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 := by
    rw [hm, EReal.coe_lt_coe_iff]; linarith
  rw [Convex.phiConjugate_def, lt_iSup_iff] at hlt
  obtain ⟨x, hxlt⟩ := hlt
  simp only [Pi.zero_apply, EReal.coe_zero, zero_sub] at hxlt
  cases hfx : f x with
  | bot => exact absurd hfx (hf_bot x)
  | top =>
    rw [hfx, EReal.top_add_of_ne_bot (hg_bot (L x)), EReal.neg_top] at hxlt
    exact absurd hxlt not_lt_bot
  | coe rf =>
    cases hgx : g (L x) with
    | bot => exact absurd hgx (hg_bot (L x))
    | top =>
      rw [hfx, hgx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot rf), EReal.neg_top] at hxlt
      exact absurd hxlt not_lt_bot
    | coe rg =>
      rw [hfx, hgx, ← EReal.coe_add, ← EReal.coe_neg, EReal.coe_lt_coe_iff] at hxlt
      exact ⟨x, rf, rg, hfx, hgx, hxlt⟩

private theorem exists_epsSubdiff_of_sum_lt {X Y : Type*} {f : X → EReal} {g : Y → EReal}
    {L : X → Y} {Ψ : Set (Y → ℝ)} {x : X} {rf rg ε : ℝ}
    (hfx : f x = (rf : EReal)) (hgx : g (L x) = (rg : EReal)) {ψ : Y → ℝ} (hψ : ψ ∈ Ψ)
    (hsum : Convex.phiConjugate (fun z ↦ f z + (ψ (L z) : EReal)) 0 + Convex.phiConjugate g ψ <
      ((ε - (rf + rg) : ℝ) : EReal)) :
    ψ ∈ Convex.phiEpsSubdiff Ψ g ε (L x) ∧
      Convex.phiConjugate (fun z ↦ f z + (ψ (L z) : EReal)) 0 ≤
        -f x - (ψ (L x) : EReal) + (ε : EReal) := by
  have hc1_bot : Convex.phiConjugate (fun z ↦ f z + (ψ (L z) : EReal)) 0 ≠ ⊥ := by
    refine Convex.phiConjugate_ne_bot_of_ne_top (x := x) ?_ 0
    rw [hfx, ← EReal.coe_add]; exact EReal.coe_ne_top _
  have hc2_bot : Convex.phiConjugate g ψ ≠ ⊥ := by
    refine Convex.phiConjugate_ne_bot_of_ne_top (x := L x) ?_ ψ
    rw [hgx]; exact EReal.coe_ne_top _
  cases hc1 : Convex.phiConjugate (fun z ↦ f z + (ψ (L z) : EReal)) 0 with
  | bot => exact absurd hc1 hc1_bot
  | top => rw [hc1, EReal.top_add_of_ne_bot hc2_bot] at hsum; exact absurd hsum not_top_lt
  | coe sf =>
    cases hc2 : Convex.phiConjugate g ψ with
    | bot => exact absurd hc2 hc2_bot
    | top =>
      rw [hc1, hc2, EReal.add_top_of_ne_bot (EReal.coe_ne_bot sf)] at hsum
      exact absurd hsum not_top_lt
    | coe sg =>
      rw [hc1, hc2, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hsum
      have hlb1 := Convex.sub_le_phiConjugate (fun z ↦ f z + (ψ (L z) : EReal)) 0 x
      rw [hc1, hfx, Pi.zero_apply, EReal.coe_zero, zero_sub, ← EReal.coe_add, ← EReal.coe_neg,
        EReal.coe_le_coe_iff] at hlb1
      have hlb2 := Convex.sub_le_phiConjugate g ψ (L x)
      rw [hc2, hgx, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hlb2
      have hgx_dom : L x ∈ Convex.effectiveDomain g := by
        rw [Convex.mem_effectiveDomain_iff, hgx]
        exact ⟨EReal.coe_ne_bot rg, EReal.coe_ne_top rg⟩
      refine ⟨(mem_phiEpsSubdiff_iff_fenchel hgx_dom hψ).2 ?_, ?_⟩
      · rw [hgx, hc2, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
      · rw [hfx, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

private theorem phiConjugate_add_le_of_epsSubdiff_pair {X Y : Type*} {f : X → EReal}
    {g : Y → EReal} {L : X → Y} {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)} {ε : ℝ} {x : X}
    {φ : X → ℝ} {ψ : Y → ℝ}
    (hφ : φ ∈ Convex.phiEpsSubdiff Φ f ε x) (hψ : ψ ∈ Convex.phiEpsSubdiff Ψ g ε (L x))
    (hge : ∀ z, -ε ≤ φ z + ψ (L z)) (hle : φ x + ψ (L x) ≤ ε) :
    Convex.phiConjugate (fun z ↦ f z + (ψ (L z) : EReal)) 0 ≤
      -f x - (ψ (L x) : EReal) + ((3 * ε : ℝ) : EReal) ∧
    Convex.phiConjugate (fun z ↦ f z + (ψ (L z) : EReal)) 0 + Convex.phiConjugate g ψ ≤
      -f x - g (L x) + ((4 * ε : ℝ) : EReal) := by
  obtain ⟨rf, sf, hrf, hsf, hfen_f⟩ := exists_coe_of_mem_phiEpsSubdiff hφ
  obtain ⟨rg, sg, hrg, hsg, hfen_g⟩ := exists_coe_of_mem_phiEpsSubdiff hψ
  have hmono : Convex.phiConjugate (fun z ↦ f z + (ψ (L z) : EReal)) 0 ≤
      ((sf + ε : ℝ) : EReal) := by
    rw [Convex.phiConjugate_add_coe]
    have hstep : Convex.phiConjugate f (fun z ↦ (0 : X → ℝ) z - ψ (L z)) ≤
        Convex.phiConjugate f (fun z ↦ φ z + ε) :=
      Convex.phiConjugate_mono_elem f fun z ↦ by
        simp only [Pi.zero_apply, zero_sub]
        linarith [hge z]
    rwa [Convex.phiConjugate_add_const, hsf, ← EReal.coe_add] at hstep
  refine ⟨hmono.trans ?_, (add_le_add hmono hsg.le).trans ?_⟩
  · rw [hrf, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  · rw [hrf, hrg, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    linarith

end Helpers

/-! ### Theorem 4.1: Weak Duality -/

section Theorem41

variable {X Y : Type*}

/-- **Theorem 4.1 (`\label{thm:CP weak dual}`)**: for any `f : X → EReal`, `g : Y → EReal`
avoiding `⊥`, `L : X → Y`, `Ψ : Set (Y → ℝ)`, and `φ : X → ℝ`,
`(f + g ∘ L)^*(φ) ≤ ⨅ ψ ∈ Ψ, ((f + ψ ∘ L)^*(φ) + g^*(ψ))`. -/
theorem phiConjugate_add_comp_le_iInf {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (L : X → Y) (Ψ : Set (Y → ℝ)) (φ : X → ℝ) :
    Convex.phiConjugate (fun x ↦ f x + g (L x)) φ ≤
      ⨅ ψ ∈ Ψ, (Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) φ +
        Convex.phiConjugate g ψ) := by
  refine le_iInf₂ fun ψ _ ↦ Convex.phiConjugate_le_iff.2 fun x ↦ ?_
  cases hfx : f x with
  | bot => exact absurd hfx (hf_bot x)
  | top =>
    rw [EReal.top_add_of_ne_bot (hg_bot (L x))]
    simp [sub_eq_add_neg]
  | coe rf =>
    cases hgx : g (L x) with
    | bot => exact absurd hgx (hg_bot (L x))
    | top =>
      rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot rf)]
      simp [sub_eq_add_neg]
    | coe rg =>
      have h1 := Convex.sub_le_phiConjugate (fun z ↦ f z + (ψ (L z) : EReal)) φ x
      have h2 := Convex.sub_le_phiConjugate g ψ (L x)
      rw [hfx, ← EReal.coe_add, ← EReal.coe_sub] at h1
      rw [hgx, ← EReal.coe_sub] at h2
      refine le_trans ?_ (add_le_add h1 h2)
      rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

/-- **Weak duality (`\label{eq:weak duality}`)**: `val(DCP) ≤ val(CP)` on an additive group `Y`. -/
theorem dualVal_le_primalVal [AddCommGroup Y] {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (L : X → Y) (Ψ : Set (Y → ℝ)) :
    dualVal f g L Ψ ≤ primalVal f g L := by
  rw [dualVal_eq_neg_iInf hf_bot hg_bot L Ψ, primalVal_eq_neg_phiConjugate_zero]
  exact EReal.neg_le_neg_iff.2 (phiConjugate_add_comp_le_iInf hf_bot hg_bot L Ψ 0)

end Theorem41

/-! ### Theorem 4.2: First Zero Duality Gap Characterization -/

section Theorem42

variable {X Y : Type*}

/-- Equivalence between `0 ∈ ∂_{ε, Φ}(f + ψ ∘ L)(x)` and the conjugate inequality
`(f + ψ ∘ L)^*(0) ≤ -f(x) - ψ(L x) + ε` at `x ∈ dom f` when `0 ∈ Φ`. -/
theorem zero_mem_phiEpsSubdiff_iff_phiConjugate_zero_le {Φ : Set (X → ℝ)} {f : X → EReal}
    {L : X → Y} {ψ : Y → ℝ} {ε : ℝ} {x : X}
    (hx : x ∈ Convex.effectiveDomain f) (h0Φ : (0 : X → ℝ) ∈ Φ) :
    (0 : X → ℝ) ∈ Convex.phiEpsSubdiff Φ (fun z ↦ f z + (ψ (L z) : EReal)) ε x ↔
      Convex.phiConjugate (fun z ↦ f z + (ψ (L z) : EReal)) 0 ≤
        -f x - (ψ (L x) : EReal) + (ε : EReal) := by
  obtain ⟨rf, hrf⟩ : ∃ rf : ℝ, f x = (rf : EReal) :=
    ⟨(f x).toReal, (EReal.coe_toReal hx.2 hx.1).symm⟩
  have hx' : x ∈ Convex.effectiveDomain (fun z ↦ f z + (ψ (L z) : EReal)) := by
    rw [Convex.mem_effectiveDomain_iff, hrf, ← EReal.coe_add]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  rw [mem_phiEpsSubdiff_iff_fenchel hx' h0Φ, hrf, Pi.zero_apply, EReal.coe_zero, zero_add]
  cases hc : Convex.phiConjugate (fun z ↦ f z + (ψ (L z) : EReal)) 0 with
  | bot => simp [← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add]
  | top =>
    rw [← EReal.coe_add, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), ← EReal.coe_neg,
      ← EReal.coe_sub, ← EReal.coe_add]
    exact iff_of_false (not_le_of_gt (EReal.coe_lt_top _)) (not_le_of_gt (EReal.coe_lt_top _))
  | coe sf =>
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add,
      EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

/-- Equivalence between `-ψ ∘ L ∈ ∂_{ε, Φ} f(x)` and `(f + ψ ∘ L)^*(0) ≤ -f(x) - ψ(L x) + ε`
when `x ∈ dom f` and `-ψ ∘ L ∈ Φ` (Remark following Theorem 4.2). -/
theorem neg_comp_mem_phiEpsSubdiff_iff {Φ : Set (X → ℝ)} {f : X → EReal} {L : X → Y}
    {ψ : Y → ℝ} {ε : ℝ} {x : X} (hx : x ∈ Convex.effectiveDomain f)
    (hneg : (fun z ↦ -ψ (L z)) ∈ Φ) :
    (fun z ↦ -ψ (L z)) ∈ Convex.phiEpsSubdiff Φ f ε x ↔
      Convex.phiConjugate (fun z ↦ f z + (ψ (L z) : EReal)) 0 ≤
        -f x - (ψ (L x) : EReal) + (ε : EReal) := by
  obtain ⟨rf, hrf⟩ : ∃ rf : ℝ, f x = (rf : EReal) :=
    ⟨(f x).toReal, (EReal.coe_toReal hx.2 hx.1).symm⟩
  rw [mem_phiEpsSubdiff_iff_fenchel hx hneg, Convex.phiConjugate_add_coe]
  have hfun : (fun z ↦ (0 : X → ℝ) z - ψ (L z)) = (fun z ↦ -ψ (L z)) := by ext z; simp
  rw [hfun, hrf]
  cases hc : Convex.phiConjugate f (fun z ↦ -ψ (L z)) with
  | bot => simp [← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add]
  | top =>
    rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), ← EReal.coe_neg, ← EReal.coe_sub,
      ← EReal.coe_add, ← EReal.coe_add]
    exact iff_of_false (not_le_of_gt (EReal.coe_lt_top _)) (not_le_of_gt (EReal.coe_lt_top _))
  | coe sf =>
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add,
      EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

/-- **Theorem 4.2 (`\label{thm:CP zero gap}`)**: characterization of zero duality gap with finite
optimal value via `(ε, Ψ)`-subgradients of `g`. -/
theorem zeroDualityGap_iff_exists_epsSubdiff {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (L : X → Y) (Ψ : Set (Y → ℝ))
    (hfeas : (Convex.effectiveDomain g ∩ L '' Convex.effectiveDomain f).Nonempty) :
    (∀ ε > (0 : ℝ), ∃ x : X, ∃ ψ ∈ Convex.phiEpsSubdiff Ψ g ε (L x),
        Convex.phiConjugate (fun z ↦ f z + (ψ (L z) : EReal)) 0 ≤
          -f x - (ψ (L x) : EReal) + (ε : EReal)) ↔
      (Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 =
          (⨅ ψ ∈ Ψ, (Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) 0 +
            Convex.phiConjugate g ψ)) ∧
        Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 < ⊤) := by
  have hne_bot := phiConjugate_add_comp_ne_bot_of_feas hfeas (0 : X → ℝ)
  constructor
  · intro h
    have hstep : ∀ ε > (0 : ℝ), ∃ r : ℝ,
        (⨅ ψ ∈ Ψ, (Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) 0 +
          Convex.phiConjugate g ψ)) ≤ (r : EReal) ∧
        (r : EReal) ≤ Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 + ((2 * ε : ℝ) : EReal) := by
      intro ε hε
      obtain ⟨x, ψ, hψ, hle⟩ := h ε hε
      obtain ⟨rg, sg, hrg, hsg, hfen⟩ := exists_coe_of_mem_phiEpsSubdiff hψ
      have hfx_top := ne_top_of_phiConjugate_add_le hfeas hle
      obtain ⟨rf, hrf⟩ : ∃ rf : ℝ, f x = (rf : EReal) :=
        ⟨(f x).toReal, (EReal.coe_toReal hfx_top (hf_bot x)).symm⟩
      refine ⟨-rf - rg + 2 * ε, ?_, ?_⟩
      · refine (biInf_le (fun ψ' : Y → ℝ ↦
          Convex.phiConjugate (fun z ↦ f z + (ψ' (L z) : EReal)) 0 + Convex.phiConjugate g ψ')
          (Convex.mem_phiEpsSubdiff_iff.1 hψ).1).trans ?_
        rw [hsg]
        refine (add_le_add hle (le_refl (sg : EReal))).trans ?_
        rw [hrf, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff]
        linarith
      · have hlb := Convex.sub_le_phiConjugate (fun z ↦ f z + g (L z)) 0 x
        rw [hrf, hrg, Pi.zero_apply, EReal.coe_zero, zero_sub, ← EReal.coe_add,
          ← EReal.coe_neg] at hlb
        refine le_trans ?_ (add_le_add hlb (le_refl ((2 * ε : ℝ) : EReal)))
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
    have hlt_top : Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 < ⊤ := by
      obtain ⟨r, hr, _⟩ := hstep 1 zero_lt_one
      exact (phiConjugate_add_comp_le_iInf hf_bot hg_bot L Ψ 0).trans_lt
        (hr.trans_lt (EReal.coe_lt_top r))
    obtain ⟨m, hm⟩ : ∃ m : ℝ, Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 = (m : EReal) :=
      ⟨(Convex.phiConjugate (fun x ↦ f x + g (L x)) 0).toReal,
        (EReal.coe_toReal hlt_top.ne hne_bot).symm⟩
    refine ⟨le_antisymm (phiConjugate_add_comp_le_iInf hf_bot hg_bot L Ψ 0) ?_, hlt_top⟩
    rw [hm]
    refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨r, hr1, hr2⟩ := hstep (ε / 2) (by positivity)
    rw [hm, show (2 * (ε / 2) : ℝ) = ε by ring] at hr2
    exact hr1.trans hr2
  · rintro ⟨heq, hlt_top⟩ ε hε
    obtain ⟨m, hm⟩ : ∃ m : ℝ, Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 = (m : EReal) :=
      ⟨(Convex.phiConjugate (fun x ↦ f x + g (L x)) 0).toReal,
        (EReal.coe_toReal hlt_top.ne hne_bot).symm⟩
    obtain ⟨x, rf, rg, hfx, hgx, hxlt⟩ :=
      exists_finite_point_of_phiConjugate_zero_eq_coe hf_bot hg_bot hm (by positivity : 0 < ε / 2)
    have hinf_lt : (⨅ ψ ∈ Ψ, (Convex.phiConjugate (fun z ↦ f z + (ψ (L z) : EReal)) 0 +
        Convex.phiConjugate g ψ)) < ((m + ε / 2 : ℝ) : EReal) := by
      rw [← heq, hm, EReal.coe_lt_coe_iff]; linarith
    rw [iInf_lt_iff] at hinf_lt
    obtain ⟨ψ, hψ_lt⟩ := hinf_lt
    rw [iInf_lt_iff] at hψ_lt
    obtain ⟨hψ, hsum⟩ := hψ_lt
    exact ⟨x, ψ, exists_epsSubdiff_of_sum_lt hfx hgx hψ
      (hsum.trans (EReal.coe_lt_coe_iff.2 (by linarith)))⟩

/-- **Theorem 4.2 (`\label{thm:CP zero gap}`, `0 ∈ ∂_{ε, Φ}` form)**: restating condition (i) in
terms of `(0 : X → ℝ) ∈ Convex.phiEpsSubdiff Φ (fun z ↦ f z + (ψ (L z) : EReal)) ε x`. -/
theorem zeroDualityGap_iff_exists_zero_mem_phiEpsSubdiff {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)}
    {f : X → EReal} {g : Y → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥)
    (L : X → Y) (hfeas : (Convex.effectiveDomain g ∩ L '' Convex.effectiveDomain f).Nonempty)
    (h0Φ : (0 : X → ℝ) ∈ Φ) :
    (∀ ε > (0 : ℝ), ∃ x : X, ∃ ψ ∈ Convex.phiEpsSubdiff Ψ g ε (L x),
        (0 : X → ℝ) ∈ Convex.phiEpsSubdiff Φ (fun z ↦ f z + (ψ (L z) : EReal)) ε x) ↔
      (Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 =
          (⨅ ψ ∈ Ψ, (Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) 0 +
            Convex.phiConjugate g ψ)) ∧
        Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 < ⊤) := by
  rw [← zeroDualityGap_iff_exists_epsSubdiff hf_bot hg_bot L Ψ hfeas]
  refine forall_congr' fun ε ↦ imp_congr_right fun _ ↦
    exists_congr fun x ↦ exists_congr fun ψ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h0
    have hdom := (Convex.mem_phiEpsSubdiff_iff.1 h0).2.1
    have hx_dom : x ∈ Convex.effectiveDomain f := by
      rw [Convex.mem_effectiveDomain_iff] at hdom ⊢
      refine ⟨hf_bot x, fun htop ↦ hdom.2 ?_⟩
      rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact (zero_mem_phiEpsSubdiff_iff_phiConjugate_zero_le hx_dom h0Φ).1 h0
  · intro hle
    exact (zero_mem_phiEpsSubdiff_iff_phiConjugate_zero_le
      ⟨hf_bot x, ne_top_of_phiConjugate_add_le hfeas hle⟩ h0Φ).2 hle

/-- **Theorem 4.2 (`\label{thm:CP zero gap}`, primal–dual value chain)**: on an additive group `Y`,
equating `-val(CP) = (f + g ∘ L)^*(0) = ⨅ ψ ∈ Ψ, ((f + ψ ∘ L)^*(0) + g^*(ψ)) = -val(DCP) < ⊤`. -/
theorem dualVal_eq_primalVal_iff_exists_epsSubdiff [AddCommGroup Y] {f : X → EReal}
    {g : Y → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (L : X → Y)
    (Ψ : Set (Y → ℝ))
    (hfeas : (Convex.effectiveDomain g ∩ L '' Convex.effectiveDomain f).Nonempty) :
    (∀ ε > (0 : ℝ), ∃ x : X, ∃ ψ ∈ Convex.phiEpsSubdiff Ψ g ε (L x),
        Convex.phiConjugate (fun z ↦ f z + (ψ (L z) : EReal)) 0 ≤
          -f x - (ψ (L x) : EReal) + (ε : EReal)) ↔
      (-primalVal f g L = Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 ∧
        Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 =
          (⨅ ψ ∈ Ψ, (Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) 0 +
            Convex.phiConjugate g ψ)) ∧
        (⨅ ψ ∈ Ψ, (Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) 0 +
          Convex.phiConjugate g ψ)) = -dualVal f g L Ψ ∧
        -dualVal f g L Ψ < ⊤) := by
  have hp : -primalVal f g L = Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 := by
    rw [primalVal_eq_neg_phiConjugate_zero, neg_neg]
  have hd : (⨅ ψ ∈ Ψ, (Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) 0 +
      Convex.phiConjugate g ψ)) = -dualVal f g L Ψ := by
    rw [dualVal_eq_neg_iInf hf_bot hg_bot L Ψ, neg_neg]
  rw [zeroDualityGap_iff_exists_epsSubdiff hf_bot hg_bot L Ψ hfeas]
  exact ⟨fun ⟨heq, hlt⟩ ↦ ⟨hp, heq, hd, by rwa [← hd, ← heq]⟩,
    fun ⟨_, heq, _, hlt⟩ ↦ ⟨heq, by rwa [heq, hd]⟩⟩

end Theorem42

/-! ### Theorem 4.3: Zero Duality Gap via Coupled `ε`-Subgradients -/

section Theorem43

variable {X Y : Type*}

/-- **Theorem 4.3 (`\label{thm:CP zero gap v2}`, `(i) ⇒ (ii)`)**: existence of coupled
`(ε, Φ)`- and `(ε, Ψ)`-subgradients implies zero duality gap with finite optimal value. -/
theorem zeroDualityGap_of_exists_epsSubdiff_pair {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (L : X → Y)
    (Φ : Set (X → ℝ)) (Ψ : Set (Y → ℝ))
    (h : ∀ ε > (0 : ℝ), ∃ x : X,
      ∃ φ ∈ Convex.phiEpsSubdiff Φ f ε x, ∃ ψ ∈ Convex.phiEpsSubdiff Ψ g ε (L x),
        (∀ z : X, -ε ≤ φ z + ψ (L z)) ∧ φ x + ψ (L x) ≤ ε) :
    Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 =
        (⨅ ψ ∈ Ψ, (Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) 0 +
          Convex.phiConjugate g ψ)) ∧
      Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 < ⊤ := by
  have hfeas : (Convex.effectiveDomain g ∩ L '' Convex.effectiveDomain f).Nonempty := by
    obtain ⟨x₀, φ₀, hφ₀, ψ₀, hψ₀, _, _⟩ := h 1 zero_lt_one
    exact ⟨L x₀, (Convex.mem_phiEpsSubdiff_iff.1 hψ₀).2.1,
      ⟨x₀, (Convex.mem_phiEpsSubdiff_iff.1 hφ₀).2.1, rfl⟩⟩
  refine (zeroDualityGap_iff_exists_epsSubdiff hf_bot hg_bot L Ψ hfeas).1 fun ε hε ↦ ?_
  obtain ⟨x, φ, hφ, ψ, hψ, hge, hle⟩ := h (ε / 3) (by positivity)
  have hbound := (phiConjugate_add_le_of_epsSubdiff_pair hφ hψ hge hle).1
  rw [show (3 * (ε / 3) : ℝ) = ε by ring] at hbound
  exact ⟨x, ψ, Convex.phiEpsSubdiff_mono (by linarith) (L x) hψ, hbound⟩

/-- **Theorem 4.3 (`\label{thm:CP zero gap v2}`, `(i) ⇔ (ii)`)**: full equivalence under the
near-minimizer closure assumption `-ψ_ε ∘ L ∈ Φ`. -/
theorem zeroDualityGap_iff_exists_epsSubdiff_pair {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (L : X → Y)
    (Φ : Set (X → ℝ)) (Ψ : Set (Y → ℝ))
    (hfeas : (Convex.effectiveDomain g ∩ L '' Convex.effectiveDomain f).Nonempty)
    (hnear : ∀ ε > (0 : ℝ), ∃ ψ ∈ Ψ,
      (Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) 0 + Convex.phiConjugate g ψ) -
        ((ε / 2 : ℝ) : EReal) <
        (⨅ ψ' ∈ Ψ, (Convex.phiConjugate (fun x ↦ f x + (ψ' (L x) : EReal)) 0 +
          Convex.phiConjugate g ψ')) ∧
      (fun x ↦ -ψ (L x)) ∈ Φ) :
    (∀ ε > (0 : ℝ), ∃ x : X,
        ∃ φ ∈ Convex.phiEpsSubdiff Φ f ε x, ∃ ψ ∈ Convex.phiEpsSubdiff Ψ g ε (L x),
          (∀ z : X, -ε ≤ φ z + ψ (L z)) ∧ φ x + ψ (L x) ≤ ε) ↔
      (Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 =
          (⨅ ψ ∈ Ψ, (Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) 0 +
            Convex.phiConjugate g ψ)) ∧
        Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 < ⊤) := by
  refine ⟨zeroDualityGap_of_exists_epsSubdiff_pair hf_bot hg_bot L Φ Ψ, ?_⟩
  rintro ⟨heq, hlt_top⟩ ε hε
  have hne_bot := phiConjugate_add_comp_ne_bot_of_feas hfeas (0 : X → ℝ)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 = (m : EReal) :=
    ⟨(Convex.phiConjugate (fun x ↦ f x + g (L x)) 0).toReal,
      (EReal.coe_toReal hlt_top.ne hne_bot).symm⟩
  obtain ⟨x, rf, rg, hfx, hgx, hxlt⟩ :=
    exists_finite_point_of_phiConjugate_zero_eq_coe hf_bot hg_bot hm (by positivity : 0 < ε / 2)
  obtain ⟨ψ, hψ, hψ_lt, hneg⟩ := hnear ε hε
  rw [← heq, hm] at hψ_lt
  have hsum : Convex.phiConjugate (fun z ↦ f z + (ψ (L z) : EReal)) 0 + Convex.phiConjugate g ψ <
      ((ε - (rf + rg) : ℝ) : EReal) :=
    (add_lt_of_sub_lt_coe hψ_lt).trans (EReal.coe_lt_coe_iff.2 (by linarith))
  obtain ⟨hψ_sub, hconj_le⟩ := exists_epsSubdiff_of_sum_lt hfx hgx hψ hsum
  have hx_dom : x ∈ Convex.effectiveDomain f := by
    rw [Convex.mem_effectiveDomain_iff, hfx]
    exact ⟨EReal.coe_ne_bot rf, EReal.coe_ne_top rf⟩
  exact ⟨x, fun z ↦ -ψ (L z), (neg_comp_mem_phiEpsSubdiff_iff hx_dom hneg).2 hconj_le,
    ψ, hψ_sub, fun z ↦ by linarith, by linarith⟩

end Theorem43

/-! ### Theorem 4.4: Zero Duality Gap with Primal Optimal Solution -/

section Theorem44

variable {X Y : Type*}

/-- **Theorem 4.4 (`\label{thm:CP-strong dual}`, `(i) ⇒ (ii)`)**: coupled `ε`-subgradients at a
fixed feasible point `x` imply zero duality gap with finite value and primal optimality of `x`. -/
theorem zeroDualityGap_and_isMin_of_exists_epsSubdiff_pair {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (L : X → Y)
    (Φ : Set (X → ℝ)) (Ψ : Set (Y → ℝ)) {x : X}
    (hx : x ∈ Convex.effectiveDomain f ∧ L x ∈ Convex.effectiveDomain g)
    (h : ∀ ε > (0 : ℝ),
      ∃ φ ∈ Convex.phiEpsSubdiff Φ f ε x, ∃ ψ ∈ Convex.phiEpsSubdiff Ψ g ε (L x),
        (∀ z : X, -ε ≤ φ z + ψ (L z)) ∧ φ x + ψ (L x) ≤ ε) :
    Convex.phiConjugate (fun z ↦ f z + g (L z)) 0 =
        (⨅ ψ ∈ Ψ, (Convex.phiConjugate (fun z ↦ f z + (ψ (L z) : EReal)) 0 +
          Convex.phiConjugate g ψ)) ∧
      Convex.phiConjugate (fun z ↦ f z + g (L z)) 0 < ⊤ ∧
      primalVal f g L = f x + g (L x) := by
  obtain ⟨hgap, hlt_top⟩ := zeroDualityGap_of_exists_epsSubdiff_pair hf_bot hg_bot L Φ Ψ
    (fun ε hε ↦ ⟨x, h ε hε⟩)
  refine ⟨hgap, hlt_top, le_antisymm (by rw [primalVal_def]; exact iInf_le _ x) ?_⟩
  obtain ⟨rf, hrf⟩ : ∃ rf : ℝ, f x = (rf : EReal) :=
    ⟨(f x).toReal, (EReal.coe_toReal hx.1.2 hx.1.1).symm⟩
  obtain ⟨rg, hrg⟩ : ∃ rg : ℝ, g (L x) = (rg : EReal) :=
    ⟨(g (L x)).toReal, (EReal.coe_toReal hx.2.2 hx.2.1).symm⟩
  have hconj_le : Convex.phiConjugate (fun z ↦ f z + g (L z)) 0 ≤ ((-rf - rg : ℝ) : EReal) := by
    refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨φ, hφ, ψ, hψ, hge, hle⟩ := h (ε / 4) (by positivity)
    have hsum := (phiConjugate_add_le_of_epsSubdiff_pair hφ hψ hge hle).2
    rw [hrf, hrg, ← EReal.coe_neg, ← EReal.coe_sub, show (4 * (ε / 4) : ℝ) = ε by ring] at hsum
    have hinf_le := biInf_le (fun ψ' : Y → ℝ ↦
      Convex.phiConjugate (fun z ↦ f z + (ψ' (L z) : EReal)) 0 + Convex.phiConjugate g ψ')
      (Convex.mem_phiEpsSubdiff_iff.1 hψ).1
    exact (phiConjugate_add_comp_le_iInf hf_bot hg_bot L Ψ 0).trans (hinf_le.trans hsum)
  rw [primalVal_eq_neg_phiConjugate_zero, hrf, hrg, ← EReal.coe_add]
  refine (EReal.neg_le_neg_iff.2 hconj_le).trans_eq' ?_
  rw [← EReal.coe_neg]
  congr 1
  ring

/-- **Theorem 4.4 (`\label{thm:CP-strong dual}`, `(i) ⇔ (ii)`)**: full equivalence at a fixed
feasible point `x` under the near-minimizer closure assumption `-ψ_ε ∘ L ∈ Φ`. -/
theorem zeroDualityGap_and_isMin_iff_exists_epsSubdiff_pair {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (L : X → Y)
    (Φ : Set (X → ℝ)) (Ψ : Set (Y → ℝ)) {x : X}
    (hx : x ∈ Convex.effectiveDomain f ∧ L x ∈ Convex.effectiveDomain g)
    (hnear : ∀ ε > (0 : ℝ), ∃ ψ ∈ Ψ,
      (Convex.phiConjugate (fun z ↦ f z + (ψ (L z) : EReal)) 0 + Convex.phiConjugate g ψ) -
        ((ε / 2 : ℝ) : EReal) <
        (⨅ ψ' ∈ Ψ, (Convex.phiConjugate (fun z ↦ f z + (ψ' (L z) : EReal)) 0 +
          Convex.phiConjugate g ψ')) ∧
      (fun z ↦ -ψ (L z)) ∈ Φ) :
    (∀ ε > (0 : ℝ),
        ∃ φ ∈ Convex.phiEpsSubdiff Φ f ε x, ∃ ψ ∈ Convex.phiEpsSubdiff Ψ g ε (L x),
          (∀ z : X, -ε ≤ φ z + ψ (L z)) ∧ φ x + ψ (L x) ≤ ε) ↔
      (Convex.phiConjugate (fun z ↦ f z + g (L z)) 0 =
          (⨅ ψ ∈ Ψ, (Convex.phiConjugate (fun z ↦ f z + (ψ (L z) : EReal)) 0 +
            Convex.phiConjugate g ψ)) ∧
        Convex.phiConjugate (fun z ↦ f z + g (L z)) 0 < ⊤ ∧
        primalVal f g L = f x + g (L x)) := by
  refine ⟨zeroDualityGap_and_isMin_of_exists_epsSubdiff_pair hf_bot hg_bot L Φ Ψ hx, ?_⟩
  rintro ⟨heq, _, hmin⟩ ε hε
  obtain ⟨rf, hrf⟩ : ∃ rf : ℝ, f x = (rf : EReal) :=
    ⟨(f x).toReal, (EReal.coe_toReal hx.1.2 hx.1.1).symm⟩
  obtain ⟨rg, hrg⟩ : ∃ rg : ℝ, g (L x) = (rg : EReal) :=
    ⟨(g (L x)).toReal, (EReal.coe_toReal hx.2.2 hx.2.1).symm⟩
  have hm : Convex.phiConjugate (fun z ↦ f z + g (L z)) 0 = ((-(rf + rg) : ℝ) : EReal) := by
    have hp := primalVal_eq_neg_phiConjugate_zero f g L
    rw [hmin, hrf, hrg, ← EReal.coe_add] at hp
    calc Convex.phiConjugate (fun z ↦ f z + g (L z)) 0
        = -(-Convex.phiConjugate (fun z ↦ f z + g (L z)) 0) := (neg_neg _).symm
      _ = -((rf + rg : ℝ) : EReal) := by rw [← hp]
      _ = ((-(rf + rg) : ℝ) : EReal) := (EReal.coe_neg _).symm
  obtain ⟨ψ, hψ, hψ_lt, hneg⟩ := hnear ε hε
  rw [← heq, hm] at hψ_lt
  have hsum : Convex.phiConjugate (fun z ↦ f z + (ψ (L z) : EReal)) 0 + Convex.phiConjugate g ψ <
      ((ε - (rf + rg) : ℝ) : EReal) :=
    (add_lt_of_sub_lt_coe hψ_lt).trans (EReal.coe_lt_coe_iff.2 (by linarith))
  obtain ⟨hψ_sub, hconj_le⟩ := exists_epsSubdiff_of_sum_lt hrf hrg hψ hsum
  exact ⟨fun z ↦ -ψ (L z), (neg_comp_mem_phiEpsSubdiff_iff hx.1 hneg).2 hconj_le,
    ψ, hψ_sub, fun z ↦ by linarith, by linarith⟩

/-- **Remark following Theorem 4.4 (`\label{eq: phi + psi L =0}`)**: exact cancellation
`φ_ε(z) + ψ_ε(L z) = 0` for all `z` implies condition (i) of Theorem 4.3 and hence zero duality
gap. -/
theorem zeroDualityGap_of_exact_cancellation {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (L : X → Y)
    (Φ : Set (X → ℝ)) (Ψ : Set (Y → ℝ))
    (h : ∀ ε > (0 : ℝ), ∃ x : X,
      ∃ φ ∈ Convex.phiEpsSubdiff Φ f ε x, ∃ ψ ∈ Convex.phiEpsSubdiff Ψ g ε (L x),
        ∀ z : X, φ z + ψ (L z) = 0) :
    Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 =
        (⨅ ψ ∈ Ψ, (Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) 0 +
          Convex.phiConjugate g ψ)) ∧
      Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 < ⊤ :=
  zeroDualityGap_of_exists_epsSubdiff_pair hf_bot hg_bot L Φ Ψ fun ε hε ↦ by
    obtain ⟨x, φ, hφ, ψ, hψ, hzero⟩ := h ε hε
    exact ⟨x, φ, hφ, ψ, hψ, fun z ↦ by linarith [hzero z], by linarith [hzero x]⟩

/-- Fixed-point form of the exact-cancellation remark (`\label{eq: phi + psi L =0}`) for
Theorem 4.4. -/
theorem zeroDualityGap_and_isMin_of_exact_cancellation {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (L : X → Y)
    (Φ : Set (X → ℝ)) (Ψ : Set (Y → ℝ)) {x : X}
    (hx : x ∈ Convex.effectiveDomain f ∧ L x ∈ Convex.effectiveDomain g)
    (h : ∀ ε > (0 : ℝ),
      ∃ φ ∈ Convex.phiEpsSubdiff Φ f ε x, ∃ ψ ∈ Convex.phiEpsSubdiff Ψ g ε (L x),
        ∀ z : X, φ z + ψ (L z) = 0) :
    Convex.phiConjugate (fun z ↦ f z + g (L z)) 0 =
        (⨅ ψ ∈ Ψ, (Convex.phiConjugate (fun z ↦ f z + (ψ (L z) : EReal)) 0 +
          Convex.phiConjugate g ψ)) ∧
      Convex.phiConjugate (fun z ↦ f z + g (L z)) 0 < ⊤ ∧
      primalVal f g L = f x + g (L x) :=
  zeroDualityGap_and_isMin_of_exists_epsSubdiff_pair hf_bot hg_bot L Φ Ψ hx fun ε hε ↦ by
    obtain ⟨φ, hφ, ψ, hψ, hzero⟩ := h ε hε
    exact ⟨φ, hφ, ψ, hψ, fun z ↦ by linarith [hzero z], by linarith [hzero x]⟩

end Theorem44

/-! ### Section 4.1: Proposition 4.5 and Corollary 4.6 (Weakly Convex / Quadratic Classes) -/

section Section41

/-- **Proposition 4.5**: on real inner product spaces `X, Y` with continuous linear
`L : X →L[ℝ] Y`, if `f : X → EReal` avoids `⊥` and is `a`-weakly convex and `b ≥ 0`, then
`x ↦ f x - b * ‖L x‖^2` is `(a + b * ‖L‖^2)`-weakly convex. -/
theorem isWeaklyConvex_sub_mul_norm_comp_sq {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (L : X →L[ℝ] Y) {a b : ℝ} (hb : 0 ≤ b) {f : X → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hf : IsWeaklyConvex a f) :
    IsWeaklyConvex (a + b * ‖L‖ ^ 2) (fun x ↦ f x - ((b * ‖L x‖ ^ 2 : ℝ) : EReal)) := by
  have hbot' : ∀ x, f x - ((b * ‖L x‖ ^ 2 : ℝ) : EReal) ≠ ⊥ := fun x ↦ by
    cases hfx : f x with
    | bot => exact absurd hfx (hf_bot x)
    | top => rw [EReal.top_sub_coe]; exact top_ne_bot
    | coe r => rw [← EReal.coe_sub]; exact EReal.coe_ne_bot _
  obtain ⟨ha, hsec⟩ := (isWeaklyConvex_iff_secant_hilbert hf_bot).1 hf
  rw [isWeaklyConvex_iff_secant_hilbert hbot']
  refine ⟨by positivity, fun x₁ x₂ t ht0 ht1 ↦ ?_⟩
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · simp
  have h1t : 0 < 1 - t := sub_pos.2 ht1'
  cases hx1 : f x₁ with
  | bot => exact absurd hx1 (hf_bot x₁)
  | top =>
    rw [EReal.top_sub_coe, EReal.coe_mul_top_of_pos ht0']
    have hne : ((1 - t : ℝ) : EReal) * (f x₂ - ((b * ‖L x₂‖ ^ 2 : ℝ) : EReal)) ≠ ⊥ := by
      cases hx2 : f x₂ with
      | bot => exact absurd hx2 (hf_bot x₂)
      | top => rw [EReal.top_sub_coe, EReal.coe_mul_top_of_pos h1t]; exact top_ne_bot
      | coe r₂ => rw [← EReal.coe_sub, ← EReal.coe_mul]; exact EReal.coe_ne_bot _
    rw [EReal.top_add_of_ne_bot hne, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  | coe r₁ =>
    cases hx2 : f x₂ with
    | bot => exact absurd hx2 (hf_bot x₂)
    | top =>
      rw [EReal.top_sub_coe, EReal.coe_mul_top_of_pos h1t, ← EReal.coe_sub, ← EReal.coe_mul,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    | coe r₂ =>
      have hsec' := hsec x₁ x₂ ht0 ht1
      rw [hx1, hx2, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add] at hsec'
      cases hxm : f (t • x₁ + (1 - t) • x₂) with
      | bot => exact absurd hxm (hf_bot _)
      | top => rw [hxm] at hsec'; exact absurd hsec' (not_le_of_gt (EReal.coe_lt_top _))
      | coe rm =>
        rw [hxm, EReal.coe_le_coe_iff] at hsec'
        simp only [← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
        have hnsq : ‖L (t • x₁ + (1 - t) • x₂)‖ ^ 2 =
            t * ‖L x₁‖ ^ 2 + (1 - t) * ‖L x₂‖ ^ 2 - t * (1 - t) * ‖L x₁ - L x₂‖ ^ 2 := by
          rw [map_add, map_smul, map_smul, norm_convexComb_sq (L x₁) (L x₂) t]
        have hop : ‖L x₁ - L x₂‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖x₁ - x₂‖ ^ 2 := by
          rw [← map_sub, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (x₁ - x₂)) 2
        have hmul : b * (t * (1 - t)) * ‖L x₁ - L x₂‖ ^ 2 ≤
            b * (t * (1 - t)) * (‖L‖ ^ 2 * ‖x₁ - x₂‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hop (by positivity)
        nlinarith [hsec', hnsq, hmul]

/-- Indexing equivalence between the dual infimum over `ψ ∈ phiQuadHom Y b` and the vector
infimum over `v : Y` in Corollary 4.6(ii). -/
theorem iInf_phiQuadHom_eq_iInf_vec {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (L : X →L[ℝ] Y) (f : X → EReal) (g : Y → EReal) (b : ℝ) :
    (⨅ ψ ∈ phiQuadHom Y b,
        (Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) 0 + Convex.phiConjugate g ψ)) =
      ⨅ v : Y,
        (Convex.phiConjugate (fun x ↦ f x + ((b * ‖L x‖ ^ 2 : ℝ) : EReal))
          (fun x ↦ -⟪ContinuousLinearMap.adjoint L v, x⟫) +
          Convex.phiConjugate g (fun y ↦ b * ‖y‖ ^ 2 + ⟪v, y⟫)) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun v ↦ ?_
    have hmem : (fun y ↦ b * ‖y‖ ^ 2 + ⟪v, y⟫) ∈ phiQuadHom Y b :=
      mem_phiQuadHom_iff.2 ⟨v, rfl⟩
    have hle := biInf_le (fun ψ : Y → ℝ ↦
      Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) 0 + Convex.phiConjugate g ψ) hmem
    have hq := phiConjugate_quad_comp_eq L f b v 0
    simp only [add_zero, sub_zero] at hq
    rwa [hq] at hle
  · refine le_iInf₂ fun ψ hψ ↦ ?_
    rcases mem_phiQuadHom_iff.1 hψ with ⟨v, rfl⟩
    have hq := phiConjugate_quad_comp_eq L f b v 0
    simp only [add_zero, sub_zero] at hq
    rw [hq]
    exact iInf_le (fun w : Y ↦
      Convex.phiConjugate (fun x ↦ f x + ((b * ‖L x‖ ^ 2 : ℝ) : EReal))
        (fun x ↦ -⟪ContinuousLinearMap.adjoint L w, x⟫) +
        Convex.phiConjugate g (fun y ↦ b * ‖y‖ ^ 2 + ⟪w, y⟫)) v

/-- **Corollary 4.6 (`(i) ⇒ (ii)`)**: on Hilbert spaces `X, Y` with continuous linear
`L : X →L[ℝ] Y`, condition (i) implies zero duality gap with finite value for all `a, b : ℝ`
(fixing the typo `b_ε` → `b` and without assuming `u_ε = -L^* v_ε`). -/
theorem cor_quad_forward {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (L : X →L[ℝ] Y) (a b : ℝ) {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥)
    (h : ∀ ε > (0 : ℝ), ∃ x : X,
      ∃ ψ ∈ Convex.phiEpsSubdiff (phiQuadHom Y b) g ε (L x),
      ∃ φ ∈ Convex.phiEpsSubdiff (phiQuadHom X a)
        (fun z ↦ f z + ((b * ‖L z‖ ^ 2 : ℝ) : EReal)) ε x,
        (∀ z : X, b * ‖L z‖ ^ 2 - ε ≤ φ z + ψ (L z)) ∧
        φ x + ψ (L x) ≤ b * ‖L x‖ ^ 2 + ε) :
    Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 =
        (⨅ v : Y,
          (Convex.phiConjugate (fun x ↦ f x + ((b * ‖L x‖ ^ 2 : ℝ) : EReal))
            (fun x ↦ -⟪ContinuousLinearMap.adjoint L v, x⟫) +
            Convex.phiConjugate g (fun y ↦ b * ‖y‖ ^ 2 + ⟪v, y⟫))) ∧
      Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 < ⊤ := by
  have hfeas : (Convex.effectiveDomain g ∩ L '' Convex.effectiveDomain f).Nonempty := by
    obtain ⟨x₀, ψ₀, hψ₀, φ₀, hφ₀, _, _⟩ := h 1 zero_lt_one
    have hx₀ : x₀ ∈ Convex.effectiveDomain f := by
      have hdom := (Convex.mem_phiEpsSubdiff_iff.1 hφ₀).2.1
      rw [Convex.mem_effectiveDomain_iff] at hdom ⊢
      refine ⟨hf_bot x₀, fun htop ↦ hdom.2 ?_⟩
      rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact ⟨L x₀, (Convex.mem_phiEpsSubdiff_iff.1 hψ₀).2.1, ⟨x₀, hx₀, rfl⟩⟩
  rw [← iInf_phiQuadHom_eq_iInf_vec L f g b]
  refine (zeroDualityGap_iff_exists_epsSubdiff hf_bot hg_bot L (phiQuadHom Y b) hfeas).1 ?_
  intro ε hε
  obtain ⟨x, ψ, hψ, φ, hφ, hge, hle⟩ := h (ε / 3) (by positivity)
  rcases mem_phiQuadHom_iff.1 (Convex.mem_phiEpsSubdiff_iff.1 hψ).1 with ⟨v, rfl⟩
  obtain ⟨rfb, sf, hrfb, hsf, hfen_f⟩ := exists_coe_of_mem_phiEpsSubdiff hφ
  have hfx_top : f x ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hrfb
    exact EReal.coe_ne_top rfb hrfb.symm
  obtain ⟨rf, hrf⟩ : ∃ rf : ℝ, f x = (rf : EReal) :=
    ⟨(f x).toReal, (EReal.coe_toReal hfx_top (hf_bot x)).symm⟩
  have hrfb_eq : rf + b * ‖L x‖ ^ 2 = rfb := by
    rw [hrf, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hrfb
    exact hrfb
  have hq := phiConjugate_quad_comp_eq L f b v 0
  simp only [add_zero, sub_zero] at hq
  have hmono : Convex.phiConjugate (fun z ↦ f z + ((b * ‖L z‖ ^ 2 + ⟪v, L z⟫ : ℝ) : EReal)) 0 ≤
      ((sf + ε / 3 : ℝ) : EReal) := by
    rw [hq]
    have hstep : Convex.phiConjugate (fun z ↦ f z + ((b * ‖L z‖ ^ 2 : ℝ) : EReal))
        (fun z ↦ -⟪ContinuousLinearMap.adjoint L v, z⟫) ≤
        Convex.phiConjugate (fun z ↦ f z + ((b * ‖L z‖ ^ 2 : ℝ) : EReal))
          (fun z ↦ φ z + ε / 3) :=
      Convex.phiConjugate_mono_elem _ fun z ↦ by
        have hadj : ⟪v, L z⟫ = ⟪ContinuousLinearMap.adjoint L v, z⟫ := by
          rw [ContinuousLinearMap.adjoint_inner_left]
        linarith [hge z, hadj]
    rwa [Convex.phiConjugate_add_const, hsf, ← EReal.coe_add] at hstep
  refine ⟨x, fun y ↦ b * ‖y‖ ^ 2 + ⟪v, y⟫,
    Convex.phiEpsSubdiff_mono (by linarith) (L x) hψ, hmono.trans ?_⟩
  rw [hrf, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- **Corollary 4.6 (sharp repair at `a = 0`)**: when `a = 0`, the full equivalence `(i) ⇔ (ii)`
holds for all `b : ℝ` on Hilbert spaces `X, Y`. -/
theorem cor_quad_iff_of_zero {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (L : X →L[ℝ] Y) (b : ℝ) {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥)
    (hfeas : (Convex.effectiveDomain g ∩ L '' Convex.effectiveDomain f).Nonempty) :
    (∀ ε > (0 : ℝ), ∃ x : X,
      ∃ ψ ∈ Convex.phiEpsSubdiff (phiQuadHom Y b) g ε (L x),
      ∃ φ ∈ Convex.phiEpsSubdiff (phiQuadHom X 0)
        (fun z ↦ f z + ((b * ‖L z‖ ^ 2 : ℝ) : EReal)) ε x,
        (∀ z : X, b * ‖L z‖ ^ 2 - ε ≤ φ z + ψ (L z)) ∧
        φ x + ψ (L x) ≤ b * ‖L x‖ ^ 2 + ε) ↔
      (Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 =
          (⨅ v : Y,
            (Convex.phiConjugate (fun x ↦ f x + ((b * ‖L x‖ ^ 2 : ℝ) : EReal))
              (fun x ↦ -⟪ContinuousLinearMap.adjoint L v, x⟫) +
              Convex.phiConjugate g (fun y ↦ b * ‖y‖ ^ 2 + ⟪v, y⟫))) ∧
        Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 < ⊤) := by
  refine ⟨cor_quad_forward L 0 b hf_bot hg_bot, ?_⟩
  rw [← iInf_phiQuadHom_eq_iInf_vec L f g b,
    ← zeroDualityGap_iff_exists_epsSubdiff hf_bot hg_bot L (phiQuadHom Y b) hfeas]
  intro h ε hε
  obtain ⟨x, ψ, hψ, hle⟩ := h ε hε
  rcases mem_phiQuadHom_iff.1 (Convex.mem_phiEpsSubdiff_iff.1 hψ).1 with ⟨v, rfl⟩
  have hfx_top :=
    ne_top_of_phiConjugate_add_le (ψ := fun y ↦ b * ‖y‖ ^ 2 + ⟪v, y⟫) hfeas hle
  obtain ⟨rf, hrf⟩ : ∃ rf : ℝ, f x = (rf : EReal) :=
    ⟨(f x).toReal, (EReal.coe_toReal hfx_top (hf_bot x)).symm⟩
  let φ : X → ℝ := fun z ↦ -⟪ContinuousLinearMap.adjoint L v, z⟫
  have hφ_mem : φ ∈ phiQuadHom X 0 :=
    mem_phiQuadHom_iff.2 ⟨-ContinuousLinearMap.adjoint L v, by ext z; simp [φ]⟩
  have hx_dom : x ∈ Convex.effectiveDomain (fun z ↦ f z + ((b * ‖L z‖ ^ 2 : ℝ) : EReal)) := by
    rw [Convex.mem_effectiveDomain_iff, hrf, ← EReal.coe_add]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  have hq := phiConjugate_quad_comp_eq L f b v 0
  simp only [add_zero, sub_zero] at hq
  have hadj (z : X) : ⟪v, L z⟫ = ⟪ContinuousLinearMap.adjoint L v, z⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
  have hφ_sub : φ ∈ Convex.phiEpsSubdiff (phiQuadHom X 0)
      (fun z ↦ f z + ((b * ‖L z‖ ^ 2 : ℝ) : EReal)) ε x := by
    refine (mem_phiEpsSubdiff_iff_fenchel hx_dom hφ_mem).2 ?_
    change f x + ((b * ‖L x‖ ^ 2 : ℝ) : EReal) +
        Convex.phiConjugate (fun z ↦ f z + ((b * ‖L z‖ ^ 2 : ℝ) : EReal))
          (fun z ↦ -⟪ContinuousLinearMap.adjoint L v, z⟫) ≤
      ((-⟪ContinuousLinearMap.adjoint L v, x⟫ : ℝ) : EReal) + (ε : EReal)
    rw [← hq, hrf]
    rw [hrf] at hle
    cases hc : Convex.phiConjugate (fun z ↦ f z + ((b * ‖L z‖ ^ 2 + ⟪v, L z⟫ : ℝ) : EReal)) 0 with
    | bot => simp
    | top =>
      rw [hc, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add] at hle
      exact absurd hle (not_le_of_gt (EReal.coe_lt_top _))
    | coe s =>
      rw [hc, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
      rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [hadj x]
  refine ⟨x, fun y ↦ b * ‖y‖ ^ 2 + ⟪v, y⟫, hψ, φ, hφ_sub,
    fun z ↦ by dsimp only [φ]; linarith [hadj z], by dsimp only [φ]; linarith [hadj x]⟩

/-- **Counterexample to Corollary 4.6 `(ii) ⇒ (i)` when `a > 0`**: on `X = Y = ℝ`, `L = id`,
`a = 1`, `b = 0`, `f(x) = 2(x - 1)^2` (convex and `Φ_{Q, 1}`-convex), and `g(y) = 0`, all
hypotheses of Corollary 4.6 and condition (ii) hold, yet condition (i) fails at `ε = 1 / 100`. -/
theorem cor_quad_converse_counterexample :
    let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let f : ℝ → EReal := fun x ↦ ((2 * (x - 1) ^ 2 : ℝ) : EReal)
    let g : ℝ → EReal := fun _ ↦ (0 : EReal)
    (∀ x, f x ≠ ⊥) ∧ (∀ y, g y ≠ ⊥) ∧
      (Convex.effectiveDomain g ∩ L '' Convex.effectiveDomain f).Nonempty ∧
      IsWeaklyConvex 0 f ∧ Convex.IsPhiConvex (phiQuad ℝ 1) f ∧
      (Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 =
          (⨅ v : ℝ,
            (Convex.phiConjugate (fun x ↦ f x + ((0 * ‖L x‖ ^ 2 : ℝ) : EReal))
              (fun x ↦ -⟪ContinuousLinearMap.adjoint L v, x⟫) +
              Convex.phiConjugate g (fun y ↦ 0 * ‖y‖ ^ 2 + ⟪v, y⟫))) ∧
        Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 < ⊤) ∧
      ¬ (∀ ε > (0 : ℝ), ∃ x : ℝ,
          ∃ ψ ∈ Convex.phiEpsSubdiff (phiQuadHom ℝ 0) g ε (L x),
          ∃ φ ∈ Convex.phiEpsSubdiff (phiQuadHom ℝ 1)
            (fun z ↦ f z + ((0 * ‖L z‖ ^ 2 : ℝ) : EReal)) ε x,
            (∀ z : ℝ, 0 * ‖L z‖ ^ 2 - ε ≤ φ z + ψ (L z)) ∧
            φ x + ψ (L x) ≤ 0 * ‖L x‖ ^ 2 + ε) := by
  dsimp only
  set L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  set f : ℝ → EReal := fun x ↦ ((2 * (x - 1) ^ 2 : ℝ) : EReal)
  set g : ℝ → EReal := fun _ ↦ (0 : EReal)
  have hf_bot : ∀ x, f x ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hg_bot : ∀ y, g y ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hfeas : (Convex.effectiveDomain g ∩ L '' Convex.effectiveDomain f).Nonempty :=
    ⟨0, ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
      ⟨0, ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, rfl⟩⟩
  have hwc : IsWeaklyConvex 0 f := by
    rw [isWeaklyConvex_zero_iff, Convex.convex_epigraph_coe_iff]
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
    simp only [smul_eq_mul]
    have ht_eq : t = 1 - s := by linarith
    subst ht_eq
    have hdiff : s * (2 * (x - 1) ^ 2) + (1 - s) * (2 * (y - 1) ^ 2) -
        2 * (s * x + (1 - s) * y - 1) ^ 2 = 2 * s * (1 - s) * (x - y) ^ 2 := by ring
    nlinarith [sq_nonneg (x - y), mul_nonneg hs ht]
  have hphi : Convex.IsPhiConvex (phiQuad ℝ 1) f := by
    rw [Convex.isPhiConvex_def]
    intro x₀
    refine le_antisymm ?_ (iSup₂_le fun φ hφ ↦ (Convex.mem_phiSupport_iff.1 hφ).2 x₀)
    let φ₀ : ℝ → ℝ := fun x ↦ 1 * ‖x‖ ^ 2 + ⟪2 * x₀ - 4, x⟫ + (2 - x₀ ^ 2)
    have hmem : φ₀ ∈ Convex.phiSupport (phiQuad ℝ 1) f := by
      refine Convex.mem_phiSupport_iff.2 ⟨mem_phiQuad_iff.2 ⟨2 * x₀ - 4, 2 - x₀ ^ 2, rfl⟩, ?_⟩
      intro x
      rw [EReal.coe_le_coe_iff]
      simp only [φ₀, Real.norm_eq_abs, sq_abs, Real.inner_apply]
      nlinarith [sq_nonneg (x - x₀)]
    refine le_trans ?_ (le_biSup (fun φ : ℝ → ℝ ↦ (φ x₀ : EReal)) hmem)
    rw [EReal.coe_le_coe_iff]
    simp only [φ₀, Real.norm_eq_abs, sq_abs, Real.inner_apply]
    nlinarith
  have hconj0 : Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 = (0 : EReal) := by
    refine le_antisymm ?_ ?_
    · refine Convex.phiConjugate_le_iff.2 fun x ↦ ?_
      simp only [f, g, Pi.zero_apply, EReal.coe_zero, add_zero, zero_sub, ← EReal.coe_neg]
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg (x - 1)]
    · have h1 := Convex.sub_le_phiConjugate (fun x ↦ f x + g (L x)) 0 1
      have hval : ((0 : ℝ → ℝ) 1 : EReal) - (f 1 + g (L 1)) = (0 : EReal) := by
        simp only [f, g, Pi.zero_apply, add_zero, EReal.coe_zero, zero_sub]
        norm_num
      rwa [hval] at h1
  have hii : Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 =
        (⨅ v : ℝ,
          (Convex.phiConjugate (fun x ↦ f x + ((0 * ‖L x‖ ^ 2 : ℝ) : EReal))
            (fun x ↦ -⟪ContinuousLinearMap.adjoint L v, x⟫) +
            Convex.phiConjugate g (fun y ↦ 0 * ‖y‖ ^ 2 + ⟪v, y⟫))) ∧
      Convex.phiConjugate (fun x ↦ f x + g (L x)) 0 < ⊤ := by
    refine ⟨le_antisymm ?_ ?_, by rw [hconj0]; exact EReal.coe_lt_top 0⟩
    · rw [← iInf_phiQuadHom_eq_iInf_vec L f g 0]
      exact phiConjugate_add_comp_le_iInf hf_bot hg_bot L (phiQuadHom ℝ 0) 0
    · refine (iInf_le (fun v : ℝ ↦
        Convex.phiConjugate (fun x ↦ f x + ((0 * ‖L x‖ ^ 2 : ℝ) : EReal))
          (fun x ↦ -⟪ContinuousLinearMap.adjoint L v, x⟫) +
          Convex.phiConjugate g (fun y ↦ 0 * ‖y‖ ^ 2 + ⟪v, y⟫)) 0).trans ?_
      have hf0 : Convex.phiConjugate (fun x ↦ f x + ((0 * ‖L x‖ ^ 2 : ℝ) : EReal))
          (fun x ↦ -⟪ContinuousLinearMap.adjoint L 0, x⟫) = (0 : EReal) := by
        have heq1 : (fun x : ℝ ↦ f x + ((0 * ‖L x‖ ^ 2 : ℝ) : EReal)) =
            (fun x : ℝ ↦ f x + g (L x)) := by ext x; simp [g]
        have heq2 : (fun x : ℝ ↦ -⟪ContinuousLinearMap.adjoint L 0, x⟫) = (0 : ℝ → ℝ) := by
          ext x; simp
        rw [heq1, heq2, hconj0]
      have hg0 : Convex.phiConjugate g (fun y ↦ 0 * ‖y‖ ^ 2 + ⟪(0 : ℝ), y⟫) = (0 : EReal) := by
        refine le_antisymm (Convex.phiConjugate_le_iff.2 fun y ↦ by simp [g]) ?_
        have h0 := Convex.sub_le_phiConjugate g (fun y ↦ 0 * ‖y‖ ^ 2 + ⟪(0 : ℝ), y⟫) 0
        have hval : ((0 * ‖(0 : ℝ)‖ ^ 2 + ⟪(0 : ℝ), (0 : ℝ)⟫ : ℝ) : EReal) - g 0 = (0 : EReal) := by
          simp [g]
        rwa [hval] at h0
      rw [hf0, hg0, add_zero, hconj0]
  refine ⟨hf_bot, hg_bot, hfeas, hwc, hphi, hii, ?_⟩
  intro hcont
  obtain ⟨x, ψ, hψ, φ, hφ, hge, hle⟩ := hcont (1 / 100) (by norm_num)
  have hψ' := Convex.mem_phiEpsSubdiff_iff.1 hψ
  have hφ' := Convex.mem_phiEpsSubdiff_iff.1 hφ
  rcases mem_phiQuadHom_iff.1 hψ'.1 with ⟨v, rfl⟩
  rcases mem_phiQuadHom_iff.1 hφ'.1 with ⟨u, rfl⟩
  have hv : v = 0 := by
    by_contra hv0
    have hsub := hψ'.2.2 (L x + v⁻¹)
    simp only [g, zero_mul, zero_add, Real.inner_apply] at hsub
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hsub
    have hinv : v * (L x + v⁻¹) - v * L x = 1 := by
      rw [mul_add, mul_inv_cancel₀ hv0]
      ring
    linarith
  subst hv
  have hu_sq : u ^ 2 ≤ 1 / 25 := by
    have hmid := hge (-u / 2)
    simp only [L, ContinuousLinearMap.id_apply, zero_mul, one_mul, Real.norm_eq_abs,
      sq_abs, Real.inner_apply, add_zero] at hmid
    nlinarith
  have hu_ge : -(1 / 5 : ℝ) ≤ u := by nlinarith
  have hφx : x ^ 2 + u * x ≤ 1 / 100 := by
    simpa only [L, ContinuousLinearMap.id_apply, zero_mul, zero_add, one_mul, Real.norm_eq_abs,
      sq_abs, Real.inner_apply, add_zero] using hle
  have hsub1 := hφ'.2.2 1
  simp only [L, ContinuousLinearMap.id_apply, zero_mul, EReal.coe_zero, add_zero, one_mul,
    Real.norm_eq_abs, sq_abs, Real.inner_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, ← EReal.coe_add] at hsub1
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hsub1
  nlinarith [sq_nonneg (x - 1)]

end Section41

end Papers.arxiv_2209_02177

end
