module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ewa Bednarczuk, Giovanni Bruccola, Gabriele Scrivanti, The Hung Tran, "Calculus rules for proximal
ε-subdifferentials and inexact proximity operators for weakly convex functions", arXiv:2211.14525v2
(2024-04-23), https://arxiv.org/abs/2211.14525. Original paper copyright (c) 2022 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2211_14525.ProximalSubdiff

import PaperLib.Analysis.Convex.FenchelRockafellar
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Calculus Rules for Proximal $\varepsilon$-Subdifferentials of Weakly Convex Functions

Formalization of Section 3 of Bednarczuk–Bruccola–Scrivanti–Tran,
*Calculus rules for proximal $\varepsilon$-subdifferentials and inexact proximity operators for
weakly convex functions* (`arXiv:2211.14525v2`), covering the $\rho$-conjugate, Rockafellar's
duality and subdifferential sum theorem, the $\rho$-conjugate infimal decomposition, exact sum
rules for global proximal $\varepsilon$-subdifferentials of sums of weakly convex functions, and the
sum inclusion for a differentiable function with $L_0$-Lipschitz gradient plus a weakly convex
function.

## Main declarations

* `Papers.arxiv_2211_14525.rhoConjugate`,
  `Papers.arxiv_2211_14525.rhoConjugate_eq_fenchelConjugate`,
  `Papers.arxiv_2211_14525.mem_proxEpsSubdiff_iff_add_rhoConjugate_le`:
  the $\rho$-conjugate `(f)^*_ρ` and its Fenchel–Young $\varepsilon$-slack characterization.
* `Papers.arxiv_2211_14525.rockafellar_fenchelConjugate_add_eq`,
  `Papers.arxiv_2211_14525.rockafellar_subdifferential_add_eq`:
  Rockafellar's conjugate infimal-convolution and subdifferential sum rules.
* `Papers.arxiv_2211_14525.rhoConjugate_add_eq`,
  `Papers.arxiv_2211_14525.rhoConjugate_add_eq_infimalConv`:
  infimal decomposition of `(f₀ + f₁)^*_{ρ₀ + ρ₁}`.
* `Papers.arxiv_2211_14525.proxEpsSubdiff_add_subset`,
  `Papers.arxiv_2211_14525.proxEpsSubdiff_add_eq_biUnion`,
  `Papers.arxiv_2211_14525.proxEpsSubdiff_add_eq_biUnion_eq`:
  unconditional inclusion and exact sum rule for global proximal $\varepsilon$-subdifferentials
  ( and Remark 4).
* `Papers.arxiv_2211_14525.proxEpsSubdiff_coe_add_subset_of_hasLipschitzGrad`,
  `Papers.arxiv_2211_14525.proxEpsSubdiff_add_subset_of_hasLipschitzGrad`,
  `Papers.arxiv_2211_14525.epsSubdifferential_coe_add_subset_of_hasLipschitzGrad`:
  sum inclusion for $L_0$-smooth plus weakly convex functions ( and
  Remark 5).

## Source correspondence

* $\rho$-conjugate definition (`eccarx.tex` lines 480–487): `rhoConjugate`, `rhoConjugate_zero`.
*  (`eccarx.tex` lines 491–502):
  `rockafellar_fenchelConjugate_add_eq`, `rockafellar_subdifferential_add_eq`.
*  (`eccarx.tex` lines 516–552):
  `rhoConjugate_add_eq`, `rhoConjugate_add_eq_infimalConv`.
*  and Remark 4 (`eccarx.tex` lines 558–648):
  `proxEpsSubdiff_add_subset`, `proxEpsSubdiff_add_eq_biUnion`,
  `proxEpsSubdiff_add_eq_biUnion_eq`.
*  and Remark 5 (`eccarx.tex` lines 652–699):
  `proxEpsSubdiff_coe_add_subset_of_hasLipschitzGrad`,
  `proxEpsSubdiff_add_subset_of_hasLipschitzGrad`,
  `epsSubdifferential_coe_add_subset_of_hasLipschitzGrad`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2211_14525

/-! ### The `ρ`-conjugate (`eccarx.tex` lines 480–487) -/

section RhoConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **`ρ`-conjugate** `(f)^*_ρ` of `f : H → EReal`:
`(f)^*_ρ(u) = \sup_{y ∈ H} \{ -(\rho/2) ‖y‖^2 + ⟨u, y⟩ - f y \}`. -/
@[expose] def rhoConjugate (ρ : ℝ) (f : H → EReal) (u : H) : EReal :=
  ⨆ y : H, (((⟪u, y⟫ - ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal) - f y)

/-- Definitional formula for `rhoConjugate`. -/
theorem rhoConjugate_def (ρ : ℝ) (f : H → EReal) (u : H) :
    rhoConjugate ρ f u = ⨆ y : H, (((⟪u, y⟫ - ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal) - f y) := rfl

/-- Pointwise defining formula for `rhoConjugate`. -/
@[simp, grind =]
theorem rhoConjugate_apply (ρ : ℝ) (f : H → EReal) (u : H) :
    rhoConjugate ρ f u = ⨆ y : H, (((⟪u, y⟫ - ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal) - f y) := rfl

/-- At `ρ = 0`, `rhoConjugate 0 f` equals `TauCeti.fenchelConjugate (innerₗ H) f`. -/
@[simp, grind =]
theorem rhoConjugate_zero (f : H → EReal) :
    rhoConjugate 0 f = TauCeti.fenchelConjugate (innerₗ H) f := by
  ext u
  rw [rhoConjugate_apply, TauCeti.fenchelConjugate_apply]
  refine iSup_congr fun y ↦ ?_
  simp [innerₗ_apply_apply, real_inner_comm]

/-- Identification of `rhoConjugate ρ f` with the Fenchel conjugate of `y ↦ f y + (ρ/2)‖y‖²`. -/
theorem rhoConjugate_eq_fenchelConjugate (ρ : ℝ) (f : H → EReal) (u : H) :
    rhoConjugate ρ f u =
      TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ f y + ((ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) u := by
  rw [rhoConjugate_apply, TauCeti.fenchelConjugate_apply]
  refine iSup_congr fun y ↦ ?_
  induction f y using EReal.rec with
  | bot => rw [EReal.coe_sub_bot, EReal.bot_add, EReal.coe_sub_bot]
  | top => rw [EReal.sub_top, EReal.top_add_coe, EReal.sub_top]
  | coe r =>
    simp only [innerₗ_apply_apply, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff,
      real_inner_comm y u]
    ring

/-- The `ρ`-conjugate never takes the value `⊥` if `f x₀ ≠ ⊤` at some point `x₀`. -/
theorem rhoConjugate_ne_bot (ρ : ℝ) {f : H → EReal} {x₀ : H} (hx₀ : f x₀ ≠ ⊤) (u : H) :
    rhoConjugate ρ f u ≠ ⊥ := by
  rw [rhoConjugate_eq_fenchelConjugate]
  exact TauCeti.fenchelConjugate_ne_bot (innerₗ H) (EReal.add_ne_top hx₀ (EReal.coe_ne_top _)) u

/-- Real-valued `ρ`-Fenchel–Young inequality at points where `f x` and `(f)^*_ρ p` are finite. -/
theorem le_toReal_add_toReal_rhoConjugate {ρ : ℝ} {f : H → EReal} {x p : H}
    (hx : f x ≠ ⊤) (hp : rhoConjugate ρ f p ≠ ⊤) :
    ⟪p, x⟫ - ρ / 2 * ‖x‖ ^ 2 ≤ (f x).toReal + (rhoConjugate ρ f p).toReal := by
  rw [rhoConjugate_eq_fenchelConjugate] at hp ⊢
  have hle := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ H)
    (x := x) (y := p) (EReal.add_ne_top hx (EReal.coe_ne_top _)) hp
  have hbot : f x ≠ ⊥ := fun hb ↦ hp (by
    rw [TauCeti.fenchelConjugate_eq_top_of_eq_bot (innerₗ H) (x := x) (by simp [hb]) p])
  have hx_coe : (f x + ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)).toReal =
      (f x).toReal + ρ / 2 * ‖x‖ ^ 2 := by
    conv_lhs => rw [← EReal.coe_toReal hx hbot, ← EReal.coe_add, EReal.toReal_coe]
  rw [hx_coe, innerₗ_apply_apply, real_inner_comm] at hle
  linarith

/-- Bednarczuk–Syga `ρ`-conjugate characterization of proximal `ε`-subgradients
(`\cite[Theo. 2.4.ii, Eq. (5)]{Bednarczuk2021_OnDuality}`, used at `eccarx.tex` lines 580–618):
`u ∈ \partial^ε_{(2, ρ/2)} f(x)` iff `f x` is finite and
`f x + (f)^*_ρ(u + ρ • x) ≤ -(ρ/2)‖x‖² + ⟨u + ρ • x, x⟩ + ε`. -/
theorem mem_proxEpsSubdiff_iff_add_rhoConjugate_le (ρ : ℝ) (f : H → EReal) (ε : ℝ)
    (x u : H) :
    u ∈ VariationalAnalysis.proxEpsSubdiff (ρ / 2) ε f x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
        f x + rhoConjugate ρ f (u + ρ • x) ≤
          ((-(ρ / 2 * ‖x‖ ^ 2) + ⟪u + ρ • x, x⟫ + ε : ℝ) : EReal) := by
  rw [mem_proxEpsSubdiff_iff_add_smul_mem_epsSubdifferential,
    TauCeti.mem_epsSubdifferential_iff_add_fenchelConjugate_le, ← rhoConjugate_eq_fenchelConjugate]
  rcases eq_or_ne (f x) ⊥ with hbot | hbot
  · simp [hbot, EReal.bot_add]
  rcases eq_or_ne (f x) ⊤ with htop | htop
  · simp only [htop, ne_eq, not_true_eq_false, false_and, and_false, EReal.top_add_coe]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal htop hbot).symm⟩
  simp only [hr, ← EReal.coe_add, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, true_and, innerₗ_apply_apply, real_inner_comm x (u + ρ • x)]
  induction hrc : rhoConjugate ρ f (u + ρ • x) using EReal.rec with
  | bot => simp only [EReal.add_bot, bot_le]
  | top =>
    simp only [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), top_le_iff, EReal.coe_ne_top]
  | coe s =>
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

end RhoConjugate

/-! ### Private qualification and continuity helpers -/

section PrivateHelpers

private lemma eventually_le_of_continuousAt_ne_top {H : Type*} [TopologicalSpace H]
    {f : H → EReal} {x₀ : H} (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤) (hc : ContinuousAt f x₀) :
    ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, f w ≤ (M : EReal) := by
  refine ⟨(f x₀).toReal + 1, ?_⟩
  have hlt : f x₀ < (((f x₀).toReal + 1 : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal htop hbot]
    rw [EReal.coe_lt_coe_iff]
    linarith
  exact Filter.Eventually.mono (hc.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt)) fun _ hw ↦ hw.le

private lemma continuousAt_add_half_norm_sq_iff {H : Type*} [NormedAddCommGroup H]
    (ρ : ℝ) {f : H → EReal} {x₀ : H} :
    ContinuousAt (fun z : H ↦ f z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) x₀ ↔ ContinuousAt f x₀ := by
  constructor
  · intro hc
    have hneg : Continuous (fun z : H ↦ ((-(ρ / 2 * ‖z‖ ^ 2) : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp (continuous_const.mul (continuous_norm.pow 2)).neg
    have hadd : ContinuousAt
        (fun z : H ↦ (f z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) +
          ((-(ρ / 2 * ‖z‖ ^ 2) : ℝ) : EReal)) x₀ := by
      refine (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).comp
        (hc.prodMk hneg.continuousAt)
    refine hadd.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    induction f z using EReal.rec with
    | bot => rw [EReal.bot_add, EReal.bot_add]
    | top => rw [EReal.top_add_coe, EReal.top_add_coe]
    | coe s =>
      rw [← EReal.coe_add, ← EReal.coe_add]
      congr 1
      ring
  · intro hc
    have hpos : Continuous (fun z : H ↦ ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp (continuous_const.mul (continuous_norm.pow 2))
    exact (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).comp
      (hc.prodMk hpos.continuousAt)

private lemma infimalConv_eq_of_comm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f₀ f₁ : H → EReal}
    (h : TauCeti.fenchelConjugate (innerₗ H) (f₁ + f₀) =
      TauCeti.infimalConv (TauCeti.fenchelConjugate (innerₗ H) f₁)
        (TauCeti.fenchelConjugate (innerₗ H) f₀)) :
    TauCeti.fenchelConjugate (innerₗ H) (f₀ + f₁) =
      TauCeti.infimalConv (TauCeti.fenchelConjugate (innerₗ H) f₀)
        (TauCeti.fenchelConjugate (innerₗ H) f₁) := by
  rwa [add_comm f₀ f₁, TauCeti.infimalConv_comm (TauCeti.fenchelConjugate (innerₗ H) f₀)]

end PrivateHelpers

/-! ### Rockafellar's duality and sum rule -/

section RockafellarTheorem3

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma fenchelConjugate_add_eq_infimalConv_symm {f₀ f₁ : H → EReal}
    (hf₀_prop : TauCeti.IsProper f₀) (hf₁_prop : TauCeti.IsProper f₁)
    (hf₀_conv : Convex ℝ {p : H × ℝ | f₀ p.1 ≤ p.2})
    (hf₁_conv : Convex ℝ {p : H × ℝ | f₁ p.1 ≤ p.2})
    (hqual : ∃ x₀ : H, f₀ x₀ ≠ ⊤ ∧ f₁ x₀ ≠ ⊤ ∧ (ContinuousAt f₀ x₀ ∨ ContinuousAt f₁ x₀)) :
    TauCeti.fenchelConjugate (innerₗ H) (f₀ + f₁) =
        TauCeti.infimalConv (TauCeti.fenchelConjugate (innerₗ H) f₀)
          (TauCeti.fenchelConjugate (innerₗ H) f₁) ∧
      ∀ s : H, TauCeti.fenchelConjugate (innerₗ H) (f₀ + f₁) s ≠ ⊤ →
        TauCeti.IsExactInfimalConv (TauCeti.fenchelConjugate (innerₗ H) f₀)
          (TauCeti.fenchelConjugate (innerₗ H) f₁) s := by
  obtain ⟨x₀, hx₀0, hx₀1, hc⟩ := hqual
  rcases hc with hc0 | hc1
  · obtain ⟨M, hM⟩ := eventually_le_of_continuousAt_ne_top (hf₀_prop.ne_bot x₀) hx₀0 hc0
    obtain ⟨hconv, hex⟩ := TauCeti.fenchelConjugate_innerₗ_add_eq_infimalConv hf₁_conv hf₀_conv
      hf₁_prop.ne_bot hf₀_prop.ne_bot ⟨x₀, hx₀1, hx₀0, M, hM⟩
    refine ⟨infimalConv_eq_of_comm hconv, fun s hs ↦ ?_⟩
    rw [add_comm f₁ f₀] at hex
    exact (TauCeti.isExactInfimalConv_comm).1 (hex s hs)
  · obtain ⟨M, hM⟩ := eventually_le_of_continuousAt_ne_top (hf₁_prop.ne_bot x₀) hx₀1 hc1
    exact TauCeti.fenchelConjugate_innerₗ_add_eq_infimalConv hf₀_conv hf₁_conv
      hf₀_prop.ne_bot hf₁_prop.ne_bot ⟨x₀, hx₀0, hx₀1, M, hM⟩

/-- **Rockafellar's conjugate infimal-convolution theorem** (,
part (a)): on a Hilbert space `H`, if `f₀, f₁ : H → EReal` are proper convex functions and either
`f₀` or `f₁` is continuous at some `x₀ ∈ \dom f₀ ∩ \dom f₁`, then for every `s : H`,
`(f₀ + f₁)^*(s) = \min_{p₀ + p₁ = s} \{ f₀^*(p₀) + f₁^*(p₁) \}` (both as `infimalConv` and with
attained minimizers `(p₀, p₁)`). -/
theorem rockafellar_fenchelConjugate_add_eq {f₀ f₁ : H → EReal}
    (hf₀_prop : TauCeti.IsProper f₀) (hf₁_prop : TauCeti.IsProper f₁)
    (hf₀_conv : Convex ℝ {p : H × ℝ | f₀ p.1 ≤ p.2})
    (hf₁_conv : Convex ℝ {p : H × ℝ | f₁ p.1 ≤ p.2})
    (hqual : ∃ x₀ : H, f₀ x₀ ≠ ⊤ ∧ f₁ x₀ ≠ ⊤ ∧ (ContinuousAt f₀ x₀ ∨ ContinuousAt f₁ x₀))
    (s : H) :
    ∃ p₀ p₁ : H, p₀ + p₁ = s ∧
      TauCeti.fenchelConjugate (innerₗ H) (f₀ + f₁) s =
        TauCeti.fenchelConjugate (innerₗ H) f₀ p₀ + TauCeti.fenchelConjugate (innerₗ H) f₁ p₁ ∧
      ∀ q₀ q₁ : H, q₀ + q₁ = s →
        TauCeti.fenchelConjugate (innerₗ H) (f₀ + f₁) s ≤
          TauCeti.fenchelConjugate (innerₗ H) f₀ q₀ +
            TauCeti.fenchelConjugate (innerₗ H) f₁ q₁ := by
  obtain ⟨hconv, hex⟩ :=
    fenchelConjugate_add_eq_infimalConv_symm hf₀_prop hf₁_prop hf₀_conv hf₁_conv hqual
  have hmin : ∀ q₀ q₁ : H, q₀ + q₁ = s →
      TauCeti.fenchelConjugate (innerₗ H) (f₀ + f₁) s ≤
        TauCeti.fenchelConjugate (innerₗ H) f₀ q₀ +
          TauCeti.fenchelConjugate (innerₗ H) f₁ q₁ := by
    intro q₀ q₁ hq
    rw [hconv]
    have hle := TauCeti.infimalConv_le (TauCeti.fenchelConjugate (innerₗ H) f₀)
      (TauCeti.fenchelConjugate (innerₗ H) f₁) s q₀
    rwa [show s - q₀ = q₁ by rw [← hq]; abel] at hle
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ H) (f₀ + f₁) s) ⊤ with htop | hntop
  · refine ⟨s, 0, add_zero s, ?_, hmin⟩
    have hle := hmin s 0 (add_zero s)
    rw [htop] at hle ⊢
    exact le_antisymm hle le_top
  · obtain ⟨p₀, hp₀⟩ := TauCeti.isExactInfimalConv_iff.1 (hex s hntop)
    refine ⟨p₀, s - p₀, add_sub_cancel p₀ s, ?_, hmin⟩
    rw [hconv]
    exact hp₀

/-- **Rockafellar's subdifferential sum rule** (, part (b)):
under the same qualification, `\partial_0 (f₀ + f₁)(x) = \partial_0 f₀(x) + \partial_0 f₁(x)`. -/
theorem rockafellar_subdifferential_add_eq {f₀ f₁ : H → EReal}
    (hf₀_prop : TauCeti.IsProper f₀) (hf₁_prop : TauCeti.IsProper f₁)
    (hf₀_conv : Convex ℝ {p : H × ℝ | f₀ p.1 ≤ p.2})
    (hf₁_conv : Convex ℝ {p : H × ℝ | f₁ p.1 ≤ p.2})
    (hqual : ∃ x₀ : H, f₀ x₀ ≠ ⊤ ∧ f₁ x₀ ≠ ⊤ ∧ (ContinuousAt f₀ x₀ ∨ ContinuousAt f₁ x₀))
    (x : H) :
    TauCeti.subdifferential (innerₗ H) (f₀ + f₁) x =
      TauCeti.subdifferential (innerₗ H) f₀ x + TauCeti.subdifferential (innerₗ H) f₁ x := by
  obtain ⟨x₀, hx₀0, hx₀1, hc⟩ := hqual
  rcases hc with hc0 | hc1
  · obtain ⟨M, hM⟩ := eventually_le_of_continuousAt_ne_top (hf₀_prop.ne_bot x₀) hx₀0 hc0
    have h := TauCeti.subdifferential_innerₗ_add_eq hf₁_conv hf₀_conv hf₁_prop.ne_bot
      hf₀_prop.ne_bot ⟨x₀, hx₀1, hx₀0, M, hM⟩ x
    rwa [add_comm f₁ f₀, add_comm (TauCeti.subdifferential (innerₗ H) f₁ x)] at h
  · obtain ⟨M, hM⟩ := eventually_le_of_continuousAt_ne_top (hf₁_prop.ne_bot x₀) hx₀1 hc1
    exact TauCeti.subdifferential_innerₗ_add_eq hf₀_conv hf₁_conv hf₀_prop.ne_bot
      hf₁_prop.ne_bot ⟨x₀, hx₀0, hx₀1, M, hM⟩ x

end RockafellarTheorem3

/-! ### `ρ`-conjugate infimal decomposition -/

section RhoConjugateDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma add_half_norm_sq_add {ρ₀ ρ₁ : ℝ} (f₀ f₁ : H → EReal) :
    (fun z : H ↦ f₀ z + ((ρ₀ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) +
        (fun z : H ↦ f₁ z + ((ρ₁ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) =
      fun z : H ↦ (f₀ + f₁) z + (((ρ₀ + ρ₁) / 2 * ‖z‖ ^ 2 : ℝ) : EReal) := by
  ext z
  simp only [Pi.add_apply]
  induction f₀ z using EReal.rec with
  | bot => simp only [EReal.bot_add]
  | top =>
    induction f₁ z using EReal.rec with
    | bot => simp only [EReal.top_add_coe, EReal.add_bot, EReal.bot_add]
    | coe _ => simp only [← EReal.coe_add, EReal.top_add_coe]
    | top => simp only [EReal.top_add_coe, EReal.top_add_top]
  | coe r₀ =>
    induction f₁ z using EReal.rec with
    | bot => simp only [EReal.add_bot, EReal.bot_add]
    | top => simp only [← EReal.coe_add, EReal.top_add_coe, EReal.coe_add_top]
    | coe r₁ =>
      simp only [← EReal.coe_add, EReal.coe_eq_coe_iff]
      ring

/-- **Infimal-convolution identity for `ρ`-conjugates**:
if `f₀, f₁ : H → EReal` are `ρ₀`- and `ρ₁`-weakly convex (never taking `⊥`) and either `f₀` or `f₁`
is continuous at some `x₀ ∈ \dom f₀ ∩ \dom f₁`, then
`(f₀ + f₁)^*_{ρ₀ + ρ₁} = (f₀)^*_{ρ₀} □ (f₁)^*_{ρ₁}`. -/
theorem rhoConjugate_add_eq_infimalConv {ρ₀ ρ₁ : ℝ} {f₀ f₁ : H → EReal}
    (hbot₀ : ∀ x : H, f₀ x ≠ ⊥) (hf₀ : VariationalAnalysis.IsWeaklyConvexEReal ρ₀ f₀)
    (hbot₁ : ∀ x : H, f₁ x ≠ ⊥) (hf₁ : VariationalAnalysis.IsWeaklyConvexEReal ρ₁ f₁)
    (hqual : ∃ x₀ : H, f₀ x₀ ≠ ⊤ ∧ f₁ x₀ ≠ ⊤ ∧ (ContinuousAt f₀ x₀ ∨ ContinuousAt f₁ x₀)) :
    rhoConjugate (ρ₀ + ρ₁) (f₀ + f₁) =
      TauCeti.infimalConv (rhoConjugate ρ₀ f₀) (rhoConjugate ρ₁ f₁) := by
  obtain ⟨x₀, hx₀0, hx₀1, hc⟩ := hqual
  set g₀ : H → EReal := fun z ↦ f₀ z + ((ρ₀ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)
  set g₁ : H → EReal := fun z ↦ f₁ z + ((ρ₁ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)
  have hg₀_prop : TauCeti.IsProper g₀ := TauCeti.isProper_iff.2
    ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨hbot₀ z, EReal.coe_ne_bot _⟩,
      x₀, EReal.add_ne_top hx₀0 (EReal.coe_ne_top _)⟩
  have hg₁_prop : TauCeti.IsProper g₁ := TauCeti.isProper_iff.2
    ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨hbot₁ z, EReal.coe_ne_bot _⟩,
      x₀, EReal.add_ne_top hx₀1 (EReal.coe_ne_top _)⟩
  have hqual_g : ∃ z₀ : H, g₀ z₀ ≠ ⊤ ∧ g₁ z₀ ≠ ⊤ ∧ (ContinuousAt g₀ z₀ ∨ ContinuousAt g₁ z₀) := by
    refine ⟨x₀, EReal.add_ne_top hx₀0 (EReal.coe_ne_top _),
      EReal.add_ne_top hx₀1 (EReal.coe_ne_top _), ?_⟩
    rcases hc with hc0 | hc1
    · exact Or.inl ((continuousAt_add_half_norm_sq_iff ρ₀).2 hc0)
    · exact Or.inr ((continuousAt_add_half_norm_sq_iff ρ₁).2 hc1)
  have hg₀_conv : Convex ℝ {p : H × ℝ | g₀ p.1 ≤ p.2} :=
    ((VariationalAnalysis.isWeaklyConvexEReal_iff_convex_epigraph_add hbot₀).1 hf₀).2
  have hg₁_conv : Convex ℝ {p : H × ℝ | g₁ p.1 ≤ p.2} :=
    ((VariationalAnalysis.isWeaklyConvexEReal_iff_convex_epigraph_add hbot₁).1 hf₁).2
  have hrock :=
    (fenchelConjugate_add_eq_infimalConv_symm hg₀_prop hg₁_prop hg₀_conv hg₁_conv hqual_g).1
  ext s
  have hg_sum : g₀ + g₁ = fun z ↦ (f₀ + f₁) z + (((ρ₀ + ρ₁) / 2 * ‖z‖ ^ 2 : ℝ) : EReal) :=
    add_half_norm_sq_add f₀ f₁
  rw [rhoConjugate_eq_fenchelConjugate, ← hg_sum, hrock]
  simp only [TauCeti.infimalConv_apply, rhoConjugate_eq_fenchelConjugate]
  rfl

/-- **Attained `ρ`-conjugate decomposition**: under the same assumptions,
for every `s : H` there exist `p₀, p₁ : H` with `s = p₀ + p₁` and
`(f₀ + f₁)^*_{ρ₀ + ρ₁}(s) = (f₀)^*_{ρ₀}(p₀) + (f₁)^*_{ρ₁}(p₁)`. -/
theorem rhoConjugate_add_eq {ρ₀ ρ₁ : ℝ} {f₀ f₁ : H → EReal}
    (hbot₀ : ∀ x : H, f₀ x ≠ ⊥) (hf₀ : VariationalAnalysis.IsWeaklyConvexEReal ρ₀ f₀)
    (hbot₁ : ∀ x : H, f₁ x ≠ ⊥) (hf₁ : VariationalAnalysis.IsWeaklyConvexEReal ρ₁ f₁)
    (hqual : ∃ x₀ : H, f₀ x₀ ≠ ⊤ ∧ f₁ x₀ ≠ ⊤ ∧ (ContinuousAt f₀ x₀ ∨ ContinuousAt f₁ x₀))
    (s : H) :
    ∃ p₀ p₁ : H, s = p₀ + p₁ ∧
      rhoConjugate (ρ₀ + ρ₁) (f₀ + f₁) s = rhoConjugate ρ₀ f₀ p₀ + rhoConjugate ρ₁ f₁ p₁ := by
  obtain ⟨x₀, hx₀0, hx₀1, hc⟩ := hqual
  set g₀ : H → EReal := fun z ↦ f₀ z + ((ρ₀ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)
  set g₁ : H → EReal := fun z ↦ f₁ z + ((ρ₁ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)
  have hg₀_prop : TauCeti.IsProper g₀ := TauCeti.isProper_iff.2
    ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨hbot₀ z, EReal.coe_ne_bot _⟩,
      x₀, EReal.add_ne_top hx₀0 (EReal.coe_ne_top _)⟩
  have hg₁_prop : TauCeti.IsProper g₁ := TauCeti.isProper_iff.2
    ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨hbot₁ z, EReal.coe_ne_bot _⟩,
      x₀, EReal.add_ne_top hx₀1 (EReal.coe_ne_top _)⟩
  have hqual_g : ∃ z₀ : H, g₀ z₀ ≠ ⊤ ∧ g₁ z₀ ≠ ⊤ ∧ (ContinuousAt g₀ z₀ ∨ ContinuousAt g₁ z₀) := by
    refine ⟨x₀, EReal.add_ne_top hx₀0 (EReal.coe_ne_top _),
      EReal.add_ne_top hx₀1 (EReal.coe_ne_top _), ?_⟩
    rcases hc with hc0 | hc1
    · exact Or.inl ((continuousAt_add_half_norm_sq_iff ρ₀).2 hc0)
    · exact Or.inr ((continuousAt_add_half_norm_sq_iff ρ₁).2 hc1)
  have hg₀_conv : Convex ℝ {p : H × ℝ | g₀ p.1 ≤ p.2} :=
    ((VariationalAnalysis.isWeaklyConvexEReal_iff_convex_epigraph_add hbot₀).1 hf₀).2
  have hg₁_conv : Convex ℝ {p : H × ℝ | g₁ p.1 ≤ p.2} :=
    ((VariationalAnalysis.isWeaklyConvexEReal_iff_convex_epigraph_add hbot₁).1 hf₁).2
  obtain ⟨p₀, p₁, hsum, heq, -⟩ :=
    rockafellar_fenchelConjugate_add_eq hg₀_prop hg₁_prop hg₀_conv hg₁_conv hqual_g s
  refine ⟨p₀, p₁, hsum.symm, ?_⟩
  rw [rhoConjugate_eq_fenchelConjugate, ← add_half_norm_sq_add f₀ f₁, heq,
    rhoConjugate_eq_fenchelConjugate, rhoConjugate_eq_fenchelConjugate]

end RhoConjugateDecomposition

/-! ### Sum rules for proximal `ε`-subdifferentials -/

section SumRuleMReps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Unconditional sum inclusion for proximal `ε`-subdifferentials**
(`\eqref{eq: inclusion MR: eps}`): for any `ε₀ + ε₁ ≤ ε` and `ρ₀ + ρ₁ ≤ ρ`,
`\partial^{ε₀}_{(2, ρ₀/2)} f₀(x) + \partial^{ε₁}_{(2, ρ₁/2)} f₁(x)` is contained in
`\partial^ε_{(2, ρ/2)} (f₀ + f₁)(x)`. -/
theorem proxEpsSubdiff_add_subset (f₀ f₁ : H → EReal) {ε₀ ε₁ ε ρ₀ ρ₁ ρ : ℝ}
    (hε : ε₀ + ε₁ ≤ ε) (hρ : ρ₀ + ρ₁ ≤ ρ) (x : H) :
    VariationalAnalysis.proxEpsSubdiff (ρ₀ / 2) ε₀ f₀ x +
        VariationalAnalysis.proxEpsSubdiff (ρ₁ / 2) ε₁ f₁ x ⊆
      VariationalAnalysis.proxEpsSubdiff (ρ / 2) ε (f₀ + f₁) x := by
  rintro _ ⟨w, hw, v, hv, rfl⟩
  have hbot : (f₀ + f₁) x ≠ ⊥ := by
    rw [Pi.add_apply, EReal.add_ne_bot_iff]
    exact ⟨hw.1, hv.1⟩
  have htop : (f₀ + f₁) x ≠ ⊤ := EReal.add_ne_top hw.2.1 hv.2.1
  refine ⟨hbot, htop, fun y ↦ ?_⟩
  rcases eq_or_ne (f₀ y) ⊤ with hy0 | hy0
  · simp only [Pi.add_apply, hy0]
    rw [EReal.top_add_of_ne_bot (VariationalAnalysis.apply_ne_bot_of_mem_proxEpsSubdiff hv y)]
    exact le_top
  rcases eq_or_ne (f₁ y) ⊤ with hy1 | hy1
  · simp only [Pi.add_apply, hy1]
    rw [EReal.add_top_of_ne_bot (VariationalAnalysis.apply_ne_bot_of_mem_proxEpsSubdiff hw y)]
    exact le_top
  have h0 := toReal_add_sub_le_toReal_of_mem_proxEpsSubdiff hw hy0
  have h1 := toReal_add_sub_le_toReal_of_mem_proxEpsSubdiff hv hy1
  have hy0_bot := VariationalAnalysis.apply_ne_bot_of_mem_proxEpsSubdiff hw y
  have hy1_bot := VariationalAnalysis.apply_ne_bot_of_mem_proxEpsSubdiff hv y
  rw [Pi.add_apply, Pi.add_apply,
    ← EReal.coe_toReal hw.2.1 hw.1, ← EReal.coe_toReal hv.2.1 hv.1,
    ← EReal.coe_toReal hy0 hy0_bot, ← EReal.coe_toReal hy1 hy1_bot,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  simp only [inner_add_left] at h0 h1 ⊢
  have hsq : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
  nlinarith

/-- **Exact sum rule for proximal `ε`-subdifferentials** (,
`\eqref{eq: equality MR: eps}`): if `f₀, f₁ : H → EReal` are `ρ₀`- and `ρ₁`-weakly convex (never
taking `⊥`) on a Hilbert space `H` and either `f₀ + (ρ₀/2)‖·‖²` or `f₁ + (ρ₁/2)‖·‖²` is
continuous at some `x₀ ∈ \dom f₀ ∩ \dom f₁`, then `\partial^ε_{(2, (ρ₀ + ρ₁)/2)} (f₀ + f₁)(x)`
equals `⋃_{ε₀ ≥ 0, ε₁ ≥ 0, ε₀ + ε₁ ≤ ε} (\partial^{ε₀}_{(2, ρ₀/2)} f₀(x) +`
`\partial^{ε₁}_{(2, ρ₁/2)} f₁(x))`. -/
theorem proxEpsSubdiff_add_eq_biUnion [CompleteSpace H] {ρ₀ ρ₁ : ℝ} {f₀ f₁ : H → EReal}
    (hbot₀ : ∀ x : H, f₀ x ≠ ⊥) (hf₀ : VariationalAnalysis.IsWeaklyConvexEReal ρ₀ f₀)
    (hbot₁ : ∀ x : H, f₁ x ≠ ⊥) (hf₁ : VariationalAnalysis.IsWeaklyConvexEReal ρ₁ f₁)
    (hqual : ∃ x₀ : H, f₀ x₀ ≠ ⊤ ∧ f₁ x₀ ≠ ⊤ ∧
      (ContinuousAt (fun z : H ↦ f₀ z + ((ρ₀ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) x₀ ∨
        ContinuousAt (fun z : H ↦ f₁ z + ((ρ₁ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) x₀))
    (ε : ℝ) (x : H) :
    VariationalAnalysis.proxEpsSubdiff ((ρ₀ + ρ₁) / 2) ε (f₀ + f₁) x =
      ⋃ (ε₀ : ℝ) (_ : 0 ≤ ε₀) (ε₁ : ℝ) (_ : 0 ≤ ε₁) (_ : ε₀ + ε₁ ≤ ε),
        (VariationalAnalysis.proxEpsSubdiff (ρ₀ / 2) ε₀ f₀ x +
          VariationalAnalysis.proxEpsSubdiff (ρ₁ / 2) ε₁ f₁ x) := by
  refine Subset.antisymm (fun u hu ↦ ?_) ?_
  · have hbot_sum := hu.1
    have htop_sum := hu.2.1
    rw [Pi.add_apply, EReal.add_ne_bot_iff] at hbot_sum
    have hx₀_top : f₀ x ≠ ⊤ := fun ht ↦ htop_sum (by
      rw [Pi.add_apply, ht, EReal.top_add_of_ne_bot (hbot₁ x)])
    have hx₁_top : f₁ x ≠ ⊤ := fun ht ↦ htop_sum (by
      rw [Pi.add_apply, ht, EReal.add_top_of_ne_bot (hbot₀ x)])
    have hconj_ineq :=
      ((mem_proxEpsSubdiff_iff_add_rhoConjugate_le (ρ₀ + ρ₁) (f₀ + f₁) ε x u).1 hu).2.2
    obtain ⟨x₀, hx₀0, hx₀1, hc⟩ := hqual
    have hqual' : ∃ z₀ : H, f₀ z₀ ≠ ⊤ ∧ f₁ z₀ ≠ ⊤ ∧ (ContinuousAt f₀ z₀ ∨ ContinuousAt f₁ z₀) := by
      refine ⟨x₀, hx₀0, hx₀1, ?_⟩
      rcases hc with hc0 | hc1
      · exact Or.inl ((continuousAt_add_half_norm_sq_iff ρ₀).1 hc0)
      · exact Or.inr ((continuousAt_add_half_norm_sq_iff ρ₁).1 hc1)
    obtain ⟨p₀, p₁, hsum_p, hdecomp⟩ :=
      rhoConjugate_add_eq hbot₀ hf₀ hbot₁ hf₁ hqual' (u + (ρ₀ + ρ₁) • x)
    rw [hdecomp] at hconj_ineq
    have hne_top_sum : (f₀ + f₁) x +
        (rhoConjugate ρ₀ f₀ p₀ + rhoConjugate ρ₁ f₁ p₁) ≠ ⊤ := fun ht ↦ by
      rw [ht] at hconj_ineq
      exact absurd (top_le_iff.1 hconj_ineq) (EReal.coe_ne_top _)
    have hp₀_bot : rhoConjugate ρ₀ f₀ p₀ ≠ ⊥ := rhoConjugate_ne_bot ρ₀ hx₀0 p₀
    have hp₁_bot : rhoConjugate ρ₁ f₁ p₁ ≠ ⊥ := rhoConjugate_ne_bot ρ₁ hx₀1 p₁
    have hp₀_top : rhoConjugate ρ₀ f₀ p₀ ≠ ⊤ := fun ht ↦ hne_top_sum (by
      rw [ht, EReal.top_add_of_ne_bot hp₁_bot,
        EReal.add_top_of_ne_bot (by rw [Pi.add_apply, EReal.add_ne_bot_iff]; exact hbot_sum)])
    have hp₁_top : rhoConjugate ρ₁ f₁ p₁ ≠ ⊤ := fun ht ↦ hne_top_sum (by
      rw [ht, EReal.add_top_of_ne_bot hp₀_bot,
        EReal.add_top_of_ne_bot (by rw [Pi.add_apply, EReal.add_ne_bot_iff]; exact hbot_sum)])
    set ε₀ : ℝ := (f₀ x).toReal + (rhoConjugate ρ₀ f₀ p₀).toReal - ⟪p₀, x⟫ + ρ₀ / 2 * ‖x‖ ^ 2
    set ε₁ : ℝ := (f₁ x).toReal + (rhoConjugate ρ₁ f₁ p₁).toReal - ⟪p₁, x⟫ + ρ₁ / 2 * ‖x‖ ^ 2
    have hε₀_nn : 0 ≤ ε₀ := by
      have hle := le_toReal_add_toReal_rhoConjugate hx₀_top hp₀_top
      dsimp only [ε₀]; linarith
    have hε₁_nn : 0 ≤ ε₁ := by
      have hle := le_toReal_add_toReal_rhoConjugate hx₁_top hp₁_top
      dsimp only [ε₁]; linarith
    have hconj_real : (f₀ x).toReal + (f₁ x).toReal + (rhoConjugate ρ₀ f₀ p₀).toReal +
        (rhoConjugate ρ₁ f₁ p₁).toReal ≤
        -((ρ₀ + ρ₁) / 2 * ‖x‖ ^ 2) + ⟪u + (ρ₀ + ρ₁) • x, x⟫ + ε := by
      rw [Pi.add_apply, ← EReal.coe_toReal hx₀_top (hbot₀ x),
        ← EReal.coe_toReal hx₁_top (hbot₁ x),
        ← EReal.coe_toReal hp₀_top hp₀_bot, ← EReal.coe_toReal hp₁_top hp₁_bot,
        ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hconj_ineq
      linarith
    have hε_sum : ε₀ + ε₁ ≤ ε := by
      have hlin : ⟪u + (ρ₀ + ρ₁) • x, x⟫ = ⟪p₀, x⟫ + ⟪p₁, x⟫ := by
        rw [hsum_p, inner_add_left]
      dsimp only [ε₀, ε₁]
      linarith
    have hw₀ : p₀ - ρ₀ • x ∈ VariationalAnalysis.proxEpsSubdiff (ρ₀ / 2) ε₀ f₀ x := by
      rw [mem_proxEpsSubdiff_iff_add_rhoConjugate_le]
      refine ⟨hbot₀ x, hx₀_top, ?_⟩
      rw [sub_add_cancel, ← EReal.coe_toReal hx₀_top (hbot₀ x),
        ← EReal.coe_toReal hp₀_top hp₀_bot, ← EReal.coe_add, EReal.coe_le_coe_iff]
      dsimp only [ε₀]; linarith
    have hw₁ : p₁ - ρ₁ • x ∈ VariationalAnalysis.proxEpsSubdiff (ρ₁ / 2) ε₁ f₁ x := by
      rw [mem_proxEpsSubdiff_iff_add_rhoConjugate_le]
      refine ⟨hbot₁ x, hx₁_top, ?_⟩
      rw [sub_add_cancel, ← EReal.coe_toReal hx₁_top (hbot₁ x),
        ← EReal.coe_toReal hp₁_top hp₁_bot, ← EReal.coe_add, EReal.coe_le_coe_iff]
      dsimp only [ε₁]; linarith
    have hu_eq : (p₀ - ρ₀ • x) + (p₁ - ρ₁ • x) = u := by
      calc (p₀ - ρ₀ • x) + (p₁ - ρ₁ • x)
          = (p₀ + p₁) - (ρ₀ • x + ρ₁ • x) := by abel
        _ = (u + (ρ₀ + ρ₁) • x) - (ρ₀ + ρ₁) • x := by rw [← hsum_p, add_smul]
        _ = u := add_sub_cancel_right u _
    simp only [mem_iUnion, exists_prop]
    exact ⟨ε₀, hε₀_nn, ε₁, hε₁_nn, hε_sum, p₀ - ρ₀ • x, hw₀, p₁ - ρ₁ • x, hw₁, hu_eq⟩
  · simp only [iUnion_subset_iff]
    intro ε₀ _ ε₁ _ hε_sum
    exact proxEpsSubdiff_add_subset f₀ f₁ hε_sum le_rfl x

/-- Exact-budget decomposition for the proximal `ε`-subdifferential sum rule (Remark 4,
`eccarx.tex` lines 634–648): the union in the exact sum rule can be taken over exact
decompositions `ε₀ + ε₁ = ε` with `ε₀, ε₁ ≥ 0`. -/
theorem proxEpsSubdiff_add_eq_biUnion_eq [CompleteSpace H] {ρ₀ ρ₁ : ℝ}
    {f₀ f₁ : H → EReal}
    (hbot₀ : ∀ x : H, f₀ x ≠ ⊥) (hf₀ : VariationalAnalysis.IsWeaklyConvexEReal ρ₀ f₀)
    (hbot₁ : ∀ x : H, f₁ x ≠ ⊥) (hf₁ : VariationalAnalysis.IsWeaklyConvexEReal ρ₁ f₁)
    (hqual : ∃ x₀ : H, f₀ x₀ ≠ ⊤ ∧ f₁ x₀ ≠ ⊤ ∧
      (ContinuousAt (fun z : H ↦ f₀ z + ((ρ₀ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) x₀ ∨
        ContinuousAt (fun z : H ↦ f₁ z + ((ρ₁ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) x₀))
    (ε : ℝ) (x : H) :
    VariationalAnalysis.proxEpsSubdiff ((ρ₀ + ρ₁) / 2) ε (f₀ + f₁) x =
      ⋃ (ε₀ : ℝ) (_ : 0 ≤ ε₀) (ε₁ : ℝ) (_ : 0 ≤ ε₁) (_ : ε₀ + ε₁ = ε),
        (VariationalAnalysis.proxEpsSubdiff (ρ₀ / 2) ε₀ f₀ x +
          VariationalAnalysis.proxEpsSubdiff (ρ₁ / 2) ε₁ f₁ x) := by
  rw [proxEpsSubdiff_add_eq_biUnion hbot₀ hf₀ hbot₁ hf₁ hqual ε x]
  refine Subset.antisymm ?_ ?_
  · simp only [iUnion_subset_iff]
    intro ε₀ hε₀ ε₁ hε₁ hle u ⟨w, hw, v, hv, hwv⟩
    have hε₀' : 0 ≤ ε - ε₁ := by linarith
    have hw' : w ∈ VariationalAnalysis.proxEpsSubdiff (ρ₀ / 2) (ε - ε₁) f₀ x :=
      proxEpsSubdiff_mono (by linarith) le_rfl hw
    simp only [mem_iUnion, exists_prop]
    exact ⟨ε - ε₁, hε₀', ε₁, hε₁, sub_add_cancel ε ε₁, w, hw', v, hv, hwv⟩
  · simp only [iUnion_subset_iff]
    intro ε₀ hε₀ ε₁ hε₁ heq u hu
    simp only [mem_iUnion, exists_prop]
    exact ⟨ε₀, hε₀, ε₁, hε₁, heq.le, hu⟩

end SumRuleMReps

/-! ### Smooth + weakly convex sum inclusion -/

section SmoothPlusWeaklyConvex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Smooth + weakly convex proximal `ε`-subdifferential inclusion**:
if `f₀ : H → ℝ` has `L₀`-Lipschitz gradient `g₀` on `H`, then for any `f₁ : H → EReal` and
`ρ, ε : ℝ`, `\partial^ε_{(2, ρ/2)}(f₀ + f₁)(x) ⊆ \{g₀ x\} + \partial^ε_{(2, ρ/2 + L₀/2)} f₁(x)`. -/
theorem proxEpsSubdiff_coe_add_subset_of_hasLipschitzGrad {L₀ : ℝ} {f₀ : H → ℝ}
    {g₀ : H → H} (hL₀ : TauCeti.HasLipschitzGrad L₀ f₀ g₀) (f₁ : H → EReal) (ρ ε : ℝ) (x : H) :
    VariationalAnalysis.proxEpsSubdiff (ρ / 2) ε (fun z ↦ (f₀ z : EReal) + f₁ z) x ⊆
      {g₀ x} + VariationalAnalysis.proxEpsSubdiff (ρ / 2 + L₀ / 2) ε f₁ x := by
  intro v hv
  have hbot₁ : f₁ x ≠ ⊥ := by
    have hb := hv.1
    rw [EReal.add_ne_bot_iff] at hb
    exact hb.2
  have htop₁ : f₁ x ≠ ⊤ := fun ht ↦ hv.2.1 (by dsimp only; rw [ht, EReal.coe_add_top])
  refine ⟨g₀ x, mem_singleton (g₀ x), v - g₀ x, ⟨hbot₁, htop₁, fun y ↦ ?_⟩, add_sub_cancel _ _⟩
  have hsub := hv.2.2 y
  rcases eq_or_ne (f₁ y) ⊤ with hy₁ | hy₁
  · rw [hy₁]; exact le_top
  have hy₁_bot : f₁ y ≠ ⊥ := by
    have hyb := VariationalAnalysis.apply_ne_bot_of_mem_proxEpsSubdiff hv y
    rw [EReal.add_ne_bot_iff] at hyb
    exact hyb.2
  have hdesc := hL₀.apply_le_add_inner_add_div_norm_sq x y
  dsimp only at hsub ⊢
  rw [← EReal.coe_toReal htop₁ hbot₁, ← EReal.coe_toReal hy₁ hy₁_bot,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hsub
  rw [← EReal.coe_toReal htop₁ hbot₁, ← EReal.coe_toReal hy₁ hy₁_bot,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  simp only [inner_sub_left] at hsub ⊢
  linarith

/-- Extended-real wrapper for  when `f₀ : H → EReal` is finite everywhere
with `L₀`-Lipschitz gradient `g₀`. -/
theorem proxEpsSubdiff_add_subset_of_hasLipschitzGrad {L₀ : ℝ} {f₀ f₁ : H → EReal}
    {g₀ : H → H} (hf₀_fin : ∀ z : H, f₀ z ≠ ⊥ ∧ f₀ z ≠ ⊤)
    (hL₀ : TauCeti.HasLipschitzGrad L₀ (fun z ↦ (f₀ z).toReal) g₀) (ρ ε : ℝ) (x : H) :
    VariationalAnalysis.proxEpsSubdiff (ρ / 2) ε (f₀ + f₁) x ⊆
      {g₀ x} + VariationalAnalysis.proxEpsSubdiff (ρ / 2 + L₀ / 2) ε f₁ x := by
  have heq : f₀ + f₁ = fun z ↦ (((f₀ z).toReal : ℝ) : EReal) + f₁ z := by
    ext z
    rw [Pi.add_apply, EReal.coe_toReal (hf₀_fin z).2 (hf₀_fin z).1]
  rw [heq]
  exact proxEpsSubdiff_coe_add_subset_of_hasLipschitzGrad hL₀ f₁ ρ ε x

/-- Convex specialization (`ρ = 0`) of the smooth sum inclusion (Remark 5, `eccarx.tex` lines
689–699): `\partial^ε_0 (f₀ + f₁)(x) ⊆ \{g₀ x\} + \partial^ε_{(2, L₀/2)} f₁(x)`. -/
theorem epsSubdifferential_coe_add_subset_of_hasLipschitzGrad {L₀ : ℝ} {f₀ : H → ℝ} {g₀ : H → H}
    (hL₀ : TauCeti.HasLipschitzGrad L₀ f₀ g₀) (f₁ : H → EReal) (ε : ℝ) (x : H) :
    TauCeti.epsSubdifferential (innerₗ H) (fun z ↦ (f₀ z : EReal) + f₁ z) ε x ⊆
      {g₀ x} + VariationalAnalysis.proxEpsSubdiff (L₀ / 2) ε f₁ x := by
  simpa using proxEpsSubdiff_coe_add_subset_of_hasLipschitzGrad hL₀ f₁ 0 ε x

end SmoothPlusWeaklyConvex

end Papers.arxiv_2211_14525

end

end
