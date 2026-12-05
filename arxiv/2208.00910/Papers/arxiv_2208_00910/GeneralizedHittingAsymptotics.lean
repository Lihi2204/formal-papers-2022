module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Casadio Tarabusi, Massimo A.
   Picardello, "Spherical functions and spectrum of the Laplacian on semi-homogeneous trees",
   arXiv:2208.00910, https://arxiv.org/abs/2208.00910, DOI:
   https://doi.org/10.1007/s11118-025-10244-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.Topology.Bornology.Basic
public import Papers.arxiv_2208_00910.GeneralizedHitting

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Basic.Real.ConjExponents
import TauCeti.Analysis.Complex.Sqrt

/-!
# Asymptotics of Generalized Hitting Probabilities and Spectral Ellipses

Completion of Section 6.1–6.2 (`prop:F_nonzero_eccetto_a_0`,
`prop:what_happens_to_F^pm_for_gamma<>0`, band-endpoint characterizations) and Section 7.5
(`prop:spectra` and Section 8's $\Sigma_p$ elliptical geometry `prop:spectrum_of_M1^2`) of
Casadio Tarabusi and Picardello (arXiv:2208.00910v1), proved under standard Lean axioms:
1. Coupled quadratic limit laws along arbitrary filters (`prop:F_nonzero_eccetto_a_0` (iii)–(vii)).
2. Continuity of $F^\pm$, $\mathfrak{B}$, and $\|F^\pm\|$, $q_+ \leftrightarrow q_-$ swap
   symmetries, $\gamma \to 0$ and cobounded ($\gamma \to \infty$) limits, homogeneous directional
   limits at $0$, and global modulus bounds $\|F^\mp(\gamma)\| \le \|\widetilde{F}^\mp(\gamma)\|$
   (`prop:what_happens_to_F^pm_for_gamma<>0`).
3. Band-endpoint characterizations ($\mathcal{R}(\gamma) = 0$, $\mathfrak{B}(\gamma) = \pm 1$,
   $\|\mathfrak{B}(\gamma)\| \le 1$, $\|\mathfrak{B}(\gamma)\| = 1$) and explicit endpoint values
   $F^\pm(b)$, $F^\pm(a)$.
4. Normalized spectral parameter `deltaParam` ($\delta$), exponent `tauExp`, and the spectral
   ellipse `sigmaEllipse` ($\Sigma_p$) with its focal-sum, $\mathfrak{B}$-modulus, $p = 2$
   interval, Cartesian semi-axis, closedness, and origin-membership characterizations.

## Source correspondence

`ArxiV-Semihomogeneous_spectra_2022-12-18.tex` (Sections 6.1–6.2,
7.5, and 8): `prop:F_nonzero_eccetto_a_0`, `prop:what_happens_to_F^pm_for_gamma<>0`,
`eq:F^+(0)_and_F^-(0)_for_q+<q-`, `eq:behavior_of_F^+F^-(gamma)_near_gamma=0`,
`eq:behavior_of_F(gamma)_near_gamma=0`, `eq:B(gamma)=+1`, `eq:B(gamma)=-1`, `eq:qmean_Fmean`,
`prop:spectra`, `eq:the_identity_that_makes_the_spectrum_an_ellipse`, `eq:spectrum_of_M1^2`, and
`prop:spectrum_of_M1^2`.
-/

public section

open Filter Topology Bornology
open scoped ENNReal

namespace Papers.arxiv_2208_00910

/-! ### 1. Coupled Quadratic Limit Laws -/

section CoupledLimitLaws

private lemma tendsto_mul_rhs_of_quad {α : Type*} {l : Filter α} {q : ℕ} {g f₁ f₂ : α → ℂ} {M : ℂ}
    (hQuad : ∀ᶠ x in l, g x * f₁ x = (1 + (q : ℂ) * f₁ x * f₂ x) / ((q : ℂ) + 1))
    (hM : Tendsto (fun x ↦ f₁ x * f₂ x) l (𝓝 M)) :
    Tendsto (fun x ↦ g x * f₁ x) l (𝓝 ((1 + (q : ℂ) * M) / ((q : ℂ) + 1))) := by
  rw [tendsto_congr' hQuad]
  simpa [mul_assoc] using (tendsto_const_nhds.add (hM.const_mul (q : ℂ))).div_const ((q : ℂ) + 1)

private lemma tendsto_mul_rhs_of_quad_right {α : Type*} {l : Filter α} {q : ℕ} {g f₁ f₂ : α → ℂ}
    {M : ℂ} (hQuad : ∀ᶠ x in l, g x * f₂ x = (1 + (q : ℂ) * f₁ x * f₂ x) / ((q : ℂ) + 1))
    (hM : Tendsto (fun x ↦ f₁ x * f₂ x) l (𝓝 M)) :
    Tendsto (fun x ↦ g x * f₂ x) l (𝓝 ((1 + (q : ℂ) * M) / ((q : ℂ) + 1))) := by
  rw [tendsto_congr' hQuad]
  simpa [mul_assoc] using (tendsto_const_nhds.add (hM.const_mul (q : ℂ))).div_const ((q : ℂ) + 1)

private lemma tendsto_of_quad_and_mul {α : Type*} {l : Filter α} {q : ℕ} {g f₁ f₂ : α → ℂ}
    {γ M : ℂ} (hγ : γ ≠ 0) (hg : Tendsto g l (𝓝 γ))
    (hQuad : ∀ᶠ x in l, g x * f₁ x = (1 + (q : ℂ) * f₁ x * f₂ x) / ((q : ℂ) + 1))
    (hM : Tendsto (fun x ↦ f₁ x * f₂ x) l (𝓝 M)) :
    Tendsto f₁ l (𝓝 (((1 + (q : ℂ) * M) / ((q : ℂ) + 1)) / γ)) := by
  refine ((tendsto_mul_rhs_of_quad hQuad hM).div hg hγ).congr' ?_
  filter_upwards [hg.eventually_ne hγ] with x hx; exact mul_div_cancel_left₀ (f₁ x) hx

private lemma tendsto_mul_of_quad_step {α : Type*} {l : Filter α} {q : ℕ} (hq : 0 < q)
    {g f₁ f₂ : α → ℂ} {M : ℂ}
    (hQuad : ∀ᶠ x in l, g x * f₁ x = (1 + (q : ℂ) * f₁ x * f₂ x) / ((q : ℂ) + 1))
    (hgf : Tendsto (fun x ↦ g x * f₁ x) l (𝓝 M)) :
    Tendsto (fun x ↦ f₁ x * f₂ x) l (𝓝 ((((q : ℂ) + 1) * M - 1) / (q : ℂ))) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hq1 : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  have hev : ∀ᶠ x in l, f₁ x * f₂ x = (((q : ℂ) + 1) * (g x * f₁ x) - 1) / (q : ℂ) := by
    filter_upwards [hQuad] with x hx; field_simp [hq0, hq1] at hx ⊢; linear_combination -hx
  rw [tendsto_congr' hev]; exact ((hgf.const_mul ((q : ℂ) + 1)).sub tendsto_const_nhds).div_const _

/-- Along any filter where $g \to \gamma$ and $f_+, f_-$ satisfy the coupled quadratic recurrence,
any finite limit $L$ of $f_+ f_-$ is nonzero (`prop:F_nonzero_eccetto_a_0` (iii)). -/
theorem coupled_limit_mul_ne_zero {α : Type*} {l : Filter α} [l.NeBot] {qPlus qMinus : ℕ}
    {g fPlus fMinus : α → ℂ} {γ L : ℂ} (hg : Tendsto g l (𝓝 γ))
    (hPlus : ∀ᶠ x in l,
      g x * fPlus x = (1 + (qPlus : ℂ) * fPlus x * fMinus x) / ((qPlus : ℂ) + 1))
    (hMinus : ∀ᶠ x in l,
      g x * fMinus x = (1 + (qMinus : ℂ) * fPlus x * fMinus x) / ((qMinus : ℂ) + 1))
    (hL : Tendsto (fun x ↦ fPlus x * fMinus x) l (𝓝 L)) : L ≠ 0 := by
  rintro rfl
  have hp1 : (qPlus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qPlus
  have hm1 : (qMinus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qMinus
  have hgp : Tendsto (fun x ↦ g x * fPlus x) l (𝓝 (1 / ((qPlus : ℂ) + 1))) := by
    simpa using tendsto_mul_rhs_of_quad hPlus hL
  have hgm : Tendsto (fun x ↦ g x * fMinus x) l (𝓝 (1 / ((qMinus : ℂ) + 1))) := by
    simpa using tendsto_mul_rhs_of_quad_right hMinus hL
  have hprod2 : Tendsto (fun x ↦ (g x * fPlus x) * (g x * fMinus x)) l (𝓝 0) := by
    simpa using (Tendsto.congr (fun x ↦ by ring) ((hg.mul hg).mul hL) :
      Tendsto (fun x ↦ (g x * fPlus x) * (g x * fMinus x)) l (𝓝 ((γ * γ) * 0)))
  exact mul_ne_zero (one_div_ne_zero hp1) (one_div_ne_zero hm1)
    (tendsto_nhds_unique (hgp.mul hgm) hprod2)

/-- For $\gamma \neq 0$, if $f_+$ has a finite limit along $l$, that limit is nonzero
(`prop:F_nonzero_eccetto_a_0` (iv)). -/
theorem coupled_limit_ne_zero_of_gamma_ne_zero {α : Type*} {l : Filter α} [l.NeBot]
    {qPlus qMinus : ℕ} (hp : 0 < qPlus) {g fPlus fMinus : α → ℂ} {γ L : ℂ} (hγ : γ ≠ 0)
    (hg : Tendsto g l (𝓝 γ))
    (hPlus : ∀ᶠ x in l,
      g x * fPlus x = (1 + (qPlus : ℂ) * fPlus x * fMinus x) / ((qPlus : ℂ) + 1))
    (hMinus : ∀ᶠ x in l,
      g x * fMinus x = (1 + (qMinus : ℂ) * fPlus x * fMinus x) / ((qMinus : ℂ) + 1))
    (hL : Tendsto fPlus l (𝓝 L)) : L ≠ 0 := by
  rintro rfl
  have hp0 : (qPlus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hgf : Tendsto (fun x ↦ g x * fPlus x) l (𝓝 0) := by simpa using hg.mul hL
  have hprod : Tendsto (fun x ↦ fPlus x * fMinus x) l (𝓝 (-1 / (qPlus : ℂ))) := by
    simpa [zero_sub] using tendsto_mul_of_quad_step hp hPlus hgf
  have hfm := tendsto_of_quad_and_mul (f₁ := fMinus) (f₂ := fPlus) hγ hg
    (by filter_upwards [hMinus] with x hx; rw [hx]; ring) (hprod.congr fun _ ↦ mul_comm _ _)
  exact div_ne_zero (by norm_num) hp0 (tendsto_nhds_unique hprod (by simpa using hL.mul hfm))

/-- For $\gamma \neq 0$, existence of a finite limit along $l$ is equivalent for $f_+$, $f_-$,
and $f_+ f_-$ (`prop:F_nonzero_eccetto_a_0` (iv)). -/
theorem coupled_limit_finite_tfae {α : Type*} {l : Filter α} {qPlus qMinus : ℕ}
    (hp : 0 < qPlus) (hm : 0 < qMinus) {g fPlus fMinus : α → ℂ} {γ : ℂ} (hγ : γ ≠ 0)
    (hg : Tendsto g l (𝓝 γ))
    (hPlus : ∀ᶠ x in l,
      g x * fPlus x = (1 + (qPlus : ℂ) * fPlus x * fMinus x) / ((qPlus : ℂ) + 1))
    (hMinus : ∀ᶠ x in l,
      g x * fMinus x = (1 + (qMinus : ℂ) * fPlus x * fMinus x) / ((qMinus : ℂ) + 1)) :
    ((∃ L, Tendsto fPlus l (𝓝 L)) ↔ (∃ L, Tendsto (fun x ↦ fPlus x * fMinus x) l (𝓝 L))) ∧
      ((∃ L, Tendsto fMinus l (𝓝 L)) ↔ (∃ L, Tendsto (fun x ↦ fPlus x * fMinus x) l (𝓝 L))) ∧
      ((∃ L, Tendsto fPlus l (𝓝 L)) ↔ (∃ L, Tendsto fMinus l (𝓝 L))) := by
  have hMS : ∀ᶠ x in l,
      g x * fMinus x = (1 + (qMinus : ℂ) * fMinus x * fPlus x) / ((qMinus : ℂ) + 1) := by
    filter_upwards [hMinus] with x hx; rw [hx]; ring
  have h1 : (∃ L, Tendsto fPlus l (𝓝 L)) ↔ (∃ L, Tendsto (fun x ↦ fPlus x * fMinus x) l (𝓝 L)) :=
    ⟨fun ⟨_, hL⟩ ↦ ⟨_, tendsto_mul_of_quad_step hp hPlus (hg.mul hL)⟩,
      fun ⟨_, hM⟩ ↦ ⟨_, tendsto_of_quad_and_mul hγ hg hPlus hM⟩⟩
  have h2 : (∃ L, Tendsto fMinus l (𝓝 L)) ↔ (∃ L, Tendsto (fun x ↦ fPlus x * fMinus x) l (𝓝 L)) :=
    ⟨fun ⟨_, hL⟩ ↦ ⟨_, (tendsto_mul_of_quad_step hm hMS (hg.mul hL)).congr fun _ ↦ mul_comm _ _⟩,
      fun ⟨_, hM⟩ ↦ ⟨_, tendsto_of_quad_and_mul hγ hg hMS (hM.congr fun _ ↦ mul_comm _ _)⟩⟩
  exact ⟨h1, h2, h1.trans h2.symm⟩

/-- Strictly semi-homogeneous zero-limit trichotomy (`prop:F_nonzero_eccetto_a_0` (v)). -/
theorem coupled_limit_zero_strict_semihom {α : Type*} {l : Filter α} [l.NeBot]
    {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hne : qPlus ≠ qMinus) {g fPlus fMinus : α → ℂ}
    (hg : Tendsto g l (𝓝 0))
    (hPlus : ∀ᶠ x in l,
      g x * fPlus x = (1 + (qPlus : ℂ) * fPlus x * fMinus x) / ((qPlus : ℂ) + 1))
    (hMinus : ∀ᶠ x in l,
      g x * fMinus x = (1 + (qMinus : ℂ) * fPlus x * fMinus x) / ((qMinus : ℂ) + 1)) :
    (∀ L : ℂ, Tendsto fPlus l (𝓝 L) → L = 0) ∧
      (Tendsto fPlus l (𝓝 0) →
        Tendsto (fun x ↦ fPlus x * fMinus x) l (𝓝 (-1 / (qPlus : ℂ))) ∧
          Tendsto (fun x ↦ ‖fMinus x‖) l atTop) ∧
      (IsBoundedUnder (· ≤ ·) l (fun x ↦ ‖fPlus x‖) → Tendsto fPlus l (𝓝 0)) := by
  have hp0 : (qPlus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hm1 : (qMinus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qMinus
  have hprod_of_gf0 : Tendsto (fun x ↦ g x * fPlus x) l (𝓝 0) →
      Tendsto (fun x ↦ fPlus x * fMinus x) l (𝓝 (-1 / (qPlus : ℂ))) := fun hgf ↦ by
    simpa [zero_sub] using tendsto_mul_of_quad_step hp hPlus hgf
  have hgm_ne : (1 + (qMinus : ℂ) * (-1 / (qPlus : ℂ))) / ((qMinus : ℂ) + 1) ≠ 0 := by
    refine div_ne_zero ?_ hm1
    rw [show 1 + (qMinus : ℂ) * (-1 / (qPlus : ℂ)) =
      ((qPlus : ℂ) - (qMinus : ℂ)) / (qPlus : ℂ) by field_simp [hp0]; ring]
    exact div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne)) hp0
  have hdiv_atTop : Tendsto (fun x ↦ fPlus x * fMinus x) l (𝓝 (-1 / (qPlus : ℂ))) →
      Tendsto (fun x ↦ ‖fMinus x‖) l atTop := fun hprod ↦ by
    have hgm := tendsto_mul_rhs_of_quad_right hMinus hprod
    have hg_ne : ∀ᶠ x in l, g x ≠ 0 := by
      filter_upwards [hgm.eventually_ne hgm_ne] with x hx hxg; exact hx (by simp [hxg])
    have hgnorm_pos : Tendsto (fun x ↦ ‖g x‖) l (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hg.norm.trans (by simp),
        by filter_upwards [hg_ne] with x hx; exact norm_pos_iff.mpr hx⟩
    refine (Filter.Tendsto.pos_mul_atTop (norm_pos_iff.mpr hgm_ne) hgm.norm
      (Tendsto.inv_tendsto_nhdsGT_zero hgnorm_pos)).congr' ?_
    filter_upwards [hg_ne] with x hx; dsimp only [Pi.inv_apply]
    rw [norm_mul, mul_comm ‖g x‖, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), mul_one]
  have hbd : IsBoundedUnder (· ≤ ·) l (fun x ↦ ‖fPlus x‖) → Tendsto fPlus l (𝓝 0) :=
      fun ⟨C, hC⟩ ↦ by
    rw [eventually_map] at hC
    have hmaj : Tendsto (fun x ↦ ‖g x‖ * max C 0) l (𝓝 0) := by
      simpa using hg.norm.mul_const (max C 0)
    have hgf0 : Tendsto (fun x ↦ g x * fPlus x) l (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (by
          filter_upwards [hC] with x hx; rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hx.trans (le_max_left C 0)) (norm_nonneg _)) hmaj
    have hprod := hprod_of_gf0 hgf0; have hfm_inf := hdiv_atTop hprod
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      ((by simpa using hprod.norm.mul hfm_inf.inv_tendsto_atTop :
        Tendsto (fun x ↦ ‖fPlus x * fMinus x‖ * ‖fMinus x‖⁻¹) l (𝓝 0)).congr' ?_)
    filter_upwards [hfm_inf.eventually_gt_atTop 0] with x hx
    rw [norm_mul, mul_assoc, mul_inv_cancel₀ hx.ne', mul_one]
  exact ⟨fun L hL ↦ tendsto_nhds_unique hL (hbd hL.norm.isBoundedUnder_le),
    fun hL0 ↦ let hp := hprod_of_gf0 (by simpa using hg.mul hL0); ⟨hp, hdiv_atTop hp⟩, hbd⟩

/-- Homogeneous zero-limit law (`prop:F_nonzero_eccetto_a_0` (vi)): if $g(x) f(x) \to 0$, then
$f(x)^2 \to -1/q$ and any finite limit $L$ of $f$ equals $\pm i / \sqrt{q}$. -/
theorem coupled_limit_zero_hom {α : Type*} {l : Filter α} [l.NeBot] {q : ℕ} (hq : 0 < q)
    {g f : α → ℂ} (hf_quad : ∀ᶠ x in l, g x * f x = (1 + (q : ℂ) * f x * f x) / ((q : ℂ) + 1))
    (hgf : Tendsto (fun x ↦ g x * f x) l (𝓝 0)) :
    Tendsto (fun x ↦ f x ^ 2) l (𝓝 (-1 / (q : ℂ))) ∧
      ∀ L : ℂ, Tendsto f l (𝓝 L) →
        L = Complex.I / Real.sqrt q ∨ L = -Complex.I / Real.sqrt q := by
  have hsq : Tendsto (fun x ↦ f x ^ 2) l (𝓝 (-1 / (q : ℂ))) := by
    simpa [sq, zero_sub] using tendsto_mul_of_quad_step hq hf_quad hgf
  refine ⟨hsq, fun L hL ↦ ?_⟩
  have hLsq : L ^ 2 = -1 / (q : ℂ) := tendsto_nhds_unique (by simpa [sq] using hL.mul hL) hsq
  have hrhs : (Complex.I / (Real.sqrt q : ℂ)) ^ 2 = -1 / (q : ℂ) := by
    rw [div_pow, Complex.I_sq]; congr 1; exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg q)
  rcases mul_eq_zero.mp (by linear_combination hLsq - hrhs :
      (L - Complex.I / Real.sqrt q) * (L + Complex.I / Real.sqrt q) = 0) with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (by rw [neg_div]; exact eq_neg_of_add_eq_zero_left h2)

/-- Ratio limit characterization for $\gamma \neq 0$ and $q_+ \neq q_-$
(`prop:F_nonzero_eccetto_a_0` (vii)). -/
theorem coupled_limit_ratio_iff {α : Type*} {l : Filter α} [l.NeBot] {qPlus qMinus : ℕ}
    (hp : 0 < qPlus) (hm : 0 < qMinus) (hne : qPlus ≠ qMinus) {g fPlus fMinus : α → ℂ}
    {γ : ℂ} (hγ : γ ≠ 0) (hg : Tendsto g l (𝓝 γ))
    (hPlus : ∀ᶠ x in l,
      g x * fPlus x = (1 + (qPlus : ℂ) * fPlus x * fMinus x) / ((qPlus : ℂ) + 1))
    (hMinus : ∀ᶠ x in l,
      g x * fMinus x = (1 + (qMinus : ℂ) * fPlus x * fMinus x) / ((qMinus : ℂ) + 1))
    (hfMinus_ne : ∀ᶠ x in l, fMinus x ≠ 0) :
    (∃ R : ℂ, Tendsto (fun x ↦ fPlus x / fMinus x) l (𝓝 R)) ↔
      (∃ L : ℂ, Tendsto fMinus l (𝓝 L) ∧ L ≠ 0) := by
  have hp0 : (qPlus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hm0 : (qMinus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hp1 : (qPlus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qPlus
  have hm1 : (qMinus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qMinus
  have halg : ∀ᶠ x in l, (qPlus : ℂ) * ((qMinus : ℂ) + 1) * g x -
      (qMinus : ℂ) * ((qPlus : ℂ) + 1) * g x * (fPlus x / fMinus x) =
      ((qPlus : ℂ) - (qMinus : ℂ)) / fMinus x := by
    filter_upwards [hPlus, hMinus, hfMinus_ne] with x hxp hxm hfm
    field_simp [hp0, hm0, hp1, hm1, hfm] at hxp hxm ⊢
    linear_combination (qPlus : ℂ) * hxm - (qMinus : ℂ) * hxp
  constructor
  · rintro ⟨R, hR⟩
    set W := (qPlus : ℂ) * ((qMinus : ℂ) + 1) * γ - (qMinus : ℂ) * ((qPlus : ℂ) + 1) * γ * R
    have hdiff : (qPlus : ℂ) - (qMinus : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    have hinv : Tendsto (fun x ↦ (fMinus x)⁻¹) l (𝓝 (W / ((qPlus : ℂ) - (qMinus : ℂ)))) :=
      (((Tendsto.congr' halg ((hg.const_mul _).sub ((hg.const_mul _).mul hR))).div_const
        ((qPlus : ℂ) - (qMinus : ℂ)))).congr' (Eventually.of_forall fun _ ↦ by field_simp [hdiff])
    have hev : ∀ᶠ x in l, fPlus x = (((qMinus : ℂ) + 1) * g x - (fMinus x)⁻¹) / (qMinus : ℂ) := by
      filter_upwards [hMinus, hfMinus_ne] with x hxm hfm
      field_simp [hm0, hm1, hfm] at hxm ⊢; linear_combination -hxm
    have hfp : Tendsto fPlus l
        (𝓝 ((((qMinus : ℂ) + 1) * γ - W / ((qPlus : ℂ) - (qMinus : ℂ))) / (qMinus : ℂ))) := by
      rw [tendsto_congr' hev]; exact ((hg.const_mul _).sub hinv).div_const _
    obtain ⟨L, hL⟩ := (coupled_limit_finite_tfae hp hm hγ hg hPlus hMinus).2.2.mp ⟨_, hfp⟩
    exact ⟨L, hL, coupled_limit_ne_zero_of_gamma_ne_zero (qPlus := qMinus) (qMinus := qPlus)
      (fPlus := fMinus) (fMinus := fPlus) hm hγ hg
      (by filter_upwards [hMinus] with x hx; rw [hx]; ring)
      (by filter_upwards [hPlus] with x hx; rw [hx]; ring) hL⟩
  · rintro ⟨L, hL, hL0⟩
    obtain ⟨M, hM⟩ := (coupled_limit_finite_tfae hp hm hγ hg hPlus hMinus).2.2.mpr ⟨L, hL⟩
    exact ⟨M / L, hM.div hL hL0⟩

end CoupledLimitLaws

/-! ### 2. Swap Symmetries, Continuity, Asymptotics, and Modulus Comparison -/

section SwapContinuityAndAsymptotics

/-- Symmetry of `qmean` under $q_+ \leftrightarrow q_-$. -/
theorem qmean_swap (qPlus qMinus : ℕ) : qmean qPlus qMinus = qmean qMinus qPlus := by
  rw [qmean_def, qmean_def, mul_comm]

/-- Symmetry of `bandInner` under $q_+ \leftrightarrow q_-$. -/
theorem bandInner_swap (qPlus qMinus : ℕ) : bandInner qPlus qMinus = bandInner qMinus qPlus := by
  rw [bandInner_def, bandInner_def, abs_sub_comm, mul_comm]

/-- Symmetry of `bandOuter` under $q_+ \leftrightarrow q_-$. -/
theorem bandOuter_swap (qPlus qMinus : ℕ) : bandOuter qPlus qMinus = bandOuter qMinus qPlus := by
  rw [bandOuter_def, bandOuter_def, add_comm, mul_comm]

private lemma gammaSqParam_swap (qPlus qMinus : ℕ) (γ : ℂ) :
    gammaSqParam qPlus qMinus γ = gammaSqParam qMinus qPlus γ := by
  rw [gammaSqParam_def, gammaSqParam_def]; ring

private lemma cutRoot_swap (qPlus qMinus : ℕ) (γ : ℂ) :
    cutRoot qPlus qMinus γ = cutRoot qMinus qPlus γ := by
  have hu₁ : (((Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 : ℝ) : ℂ) =
      (((Real.sqrt qMinus - Real.sqrt qPlus) ^ 2 : ℝ) : ℂ) := by congr 1; ring
  have hu₂ : (((Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 : ℝ) : ℂ) =
      (((Real.sqrt qMinus + Real.sqrt qPlus) ^ 2 : ℝ) : ℂ) := by congr 1; ring
  simp only [cutRoot_def, gammaSqParam_swap qPlus qMinus, hu₁, hu₂]

/-- Interchanging $q_+$ and $q_-$ maps $F^-$ to $F^+$. -/
theorem genHitMinus_eq_genHitPlus_swap (qPlus qMinus : ℕ) (γ : ℂ) :
    genHitMinus qPlus qMinus γ = genHitPlus qMinus qPlus γ := by
  rw [genHitMinus_def, genHitPlus_def, gammaSqParam_swap, cutRoot_swap]; ring

/-- Interchanging $q_+$ and $q_-$ maps $\widetilde{F}^-$ to $\widetilde{F}^+$. -/
theorem genHitMinusTilde_eq_genHitPlusTilde_swap (qPlus qMinus : ℕ) (γ : ℂ) :
    genHitMinusTilde qPlus qMinus γ = genHitPlusTilde qMinus qPlus γ := by
  rw [genHitMinusTilde_def, genHitPlusTilde_def, gammaSqParam_swap, cutRoot_swap]; ring

/-- Symmetry of `hitProdB` under $q_+ \leftrightarrow q_-$. -/
theorem hitProdB_swap (qPlus qMinus : ℕ) (γ : ℂ) :
    hitProdB qPlus qMinus γ = hitProdB qMinus qPlus γ := by
  rw [hitProdB_eq, hitProdB_eq, gammaSqParam_swap, cutRoot_swap, qmean_swap qPlus qMinus]; ring

/-- Symmetry of `hitProdBTilde` under $q_+ \leftrightarrow q_-$. -/
theorem hitProdBTilde_swap (qPlus qMinus : ℕ) (γ : ℂ) :
    hitProdBTilde qPlus qMinus γ = hitProdBTilde qMinus qPlus γ := by
  rw [hitProdBTilde_eq, hitProdBTilde_eq, gammaSqParam_swap, cutRoot_swap, qmean_swap qPlus]; ring

private lemma continuous_gammaSqParam (qPlus qMinus : ℕ) :
    Continuous (gammaSqParam qPlus qMinus) := by rw [funext (gammaSqParam_def _ _)]; fun_prop

private lemma continuous_discPoly (qPlus qMinus : ℕ) : Continuous (discPoly qPlus qMinus) := by
  have := continuous_gammaSqParam qPlus qMinus; rw [funext (discPoly_def _ _)]; fun_prop

/-- Continuity of `hitProdB` on $\mathbb{C} \setminus ([-b, -a] \cup [a, b])$ (including $0$). -/
theorem continuousOn_hitProdB (qPlus qMinus : ℕ) :
    ContinuousOn (hitProdB qPlus qMinus) {γ : ℂ | γ.im ≠ 0 ∨ |γ.re| < bandInner qPlus qMinus ∨
      bandOuter qPlus qMinus < |γ.re|} := by rw [funext (hitProdB_eq qPlus qMinus)]; exact
  (((continuous_gammaSqParam qPlus qMinus).continuousOn.sub continuousOn_const).sub
    (continuousOn_cutRoot qPlus qMinus)).div_const _

/-- Continuity of `hitProdBTilde` on $\mathbb{C} \setminus ([-b, -a] \cup [a, b])$. -/
theorem continuousOn_hitProdBTilde (qPlus qMinus : ℕ) :
    ContinuousOn (hitProdBTilde qPlus qMinus) {γ : ℂ | γ.im ≠ 0 ∨ |γ.re| < bandInner qPlus qMinus ∨
      bandOuter qPlus qMinus < |γ.re|} := by rw [funext (hitProdBTilde_eq qPlus qMinus)]; exact
  (((continuous_gammaSqParam qPlus qMinus).continuousOn.sub continuousOn_const).add
    (continuousOn_cutRoot qPlus qMinus)).div_const _

/-- Continuity of $F^+(\gamma)$ on $\mathbb{C} \setminus ([-b, -a] \cup \{0\} \cup [a, b])$
(`prop:what_happens_to_F^pm_for_gamma<>0` (i)). -/
theorem continuousOn_genHitPlus (qPlus qMinus : ℕ) :
    ContinuousOn (genHitPlus qPlus qMinus) {γ : ℂ | γ ≠ 0 ∧ (γ.im ≠ 0 ∨
      |γ.re| < bandInner qPlus qMinus ∨ bandOuter qPlus qMinus < |γ.re|)} := by
  by_cases hm : qMinus = 0
  · subst hm
    rw [show genHitPlus qPlus 0 = fun _ ↦ 0 by ext; simp [genHitPlus_def]]; exact continuousOn_const
  · rw [funext (genHitPlus_def qPlus qMinus)]
    have hcut : ContinuousOn (cutRoot qPlus qMinus) {γ : ℂ | γ ≠ 0 ∧ (γ.im ≠ 0 ∨
        |γ.re| < bandInner qPlus qMinus ∨ bandOuter qPlus qMinus < |γ.re|)} :=
      (continuousOn_cutRoot qPlus qMinus).mono fun _ h ↦ h.2
    refine (((continuous_gammaSqParam qPlus qMinus).continuousOn.sub continuousOn_const).sub
      hcut).div (continuousOn_const.mul continuousOn_id) fun γ hγ ↦
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hm))
        (by exact_mod_cast Nat.succ_ne_zero qPlus)) hγ.1

/-- Continuity of $F^-(\gamma)$ on $\mathbb{C} \setminus ([-b, -a] \cup \{0\} \cup [a, b])$
(`prop:what_happens_to_F^pm_for_gamma<>0` (i)). -/
theorem continuousOn_genHitMinus (qPlus qMinus : ℕ) :
    ContinuousOn (genHitMinus qPlus qMinus) {γ : ℂ | γ ≠ 0 ∧ (γ.im ≠ 0 ∨
      |γ.re| < bandInner qPlus qMinus ∨ bandOuter qPlus qMinus < |γ.re|)} := by
  rw [funext (genHitMinus_eq_genHitPlus_swap qPlus qMinus), bandInner_swap, bandOuter_swap]
  exact continuousOn_genHitPlus qMinus qPlus

private lemma norm_sub_sq_add_norm_add_sq (a b : ℂ) :
    ‖a - b‖ ^ 2 + ‖a + b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im]; ring

private lemma sq_sub_le_sq_sub_of_mul_eq_sq {u v c : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c)
    (h : u * v = c ^ 2) : (u - c) ^ 2 ≤ (u - v) ^ 2 := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hc0 : c = 0 := sq_eq_zero_iff.mp (by simpa using h.symm); subst hc0; simp [sq_nonneg]
  · rcases le_total u c with huc | hcu
    · nlinarith [le_of_mul_le_mul_left (by nlinarith : u * c ≤ u * v) hu_pos]
    · nlinarith [le_of_mul_le_mul_left (by nlinarith : u * v ≤ u * c) hu_pos]

private lemma norm_genHitPlus_mul_tilde_eq_sq {qPlus qMinus : ℕ} (hm : 0 < qMinus) {γ : ℂ}
    (hγ : γ ≠ 0) : ‖genHitPlus qPlus qMinus γ‖ * ‖genHitPlusTilde qPlus qMinus γ‖ =
      (Real.sqrt (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) /
        (Real.sqrt qMinus * ((qPlus : ℝ) + 1))) ^ 2 := by
  have hsq : (Real.sqrt (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) /
      (Real.sqrt qMinus * ((qPlus : ℝ) + 1))) ^ 2 =
      ((qMinus : ℝ) + 1) / ((qMinus : ℝ) * ((qPlus : ℝ) + 1)) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg _)]
    field_simp [(Nat.cast_pos.mpr hm).ne']
  have hp := congrArg norm (genHitPlus_mul_tilde (qPlus := qPlus) hm hγ)
  rw [norm_mul, show ((qMinus : ℂ) + 1) / ((qMinus : ℂ) * ((qPlus : ℂ) + 1)) =
    ((((qMinus : ℝ) + 1) / ((qMinus : ℝ) * ((qPlus : ℝ) + 1)) : ℝ) : ℂ) by push_cast; rfl,
    ← hsq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hp
  exact hp

/-- Constant modulus of $\widetilde{F}^+(\gamma)$ along $[-b, -a] \cup [a, b] \setminus \{0\}$
(`prop:what_happens_to_F^pm_for_gamma<>0` (vii)). -/
theorem norm_genHitPlusTilde_of_mem_band {qPlus qMinus : ℕ} (hm : 0 < qMinus) {γ : ℝ}
    (hγ0 : γ ≠ 0) (hγ : |γ| ∈ Set.Icc (bandInner qPlus qMinus) (bandOuter qPlus qMinus)) :
    ‖genHitPlusTilde qPlus qMinus (γ : ℂ)‖ =
      Real.sqrt (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) /
        (Real.sqrt qMinus * ((qPlus : ℝ) + 1)) := by
  have hprod := norm_genHitPlus_mul_tilde_eq_sq (qPlus := qPlus) hm (Complex.ofReal_ne_zero.mpr hγ0)
  rw [norm_genHitPlus_of_mem_band hm hγ0 hγ, sq] at hprod
  exact mul_left_cancel₀ (div_pos (Real.sqrt_pos.mpr (by positivity))
    (mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)) (by positivity))).ne' hprod

/-- Constant modulus of $\widetilde{F}^-(\gamma)$ along $[-b, -a] \cup [a, b] \setminus \{0\}$
(`prop:what_happens_to_F^pm_for_gamma<>0` (vii)). -/
theorem norm_genHitMinusTilde_of_mem_band {qPlus qMinus : ℕ} (hp : 0 < qPlus) {γ : ℝ}
    (hγ0 : γ ≠ 0) (hγ : |γ| ∈ Set.Icc (bandInner qPlus qMinus) (bandOuter qPlus qMinus)) :
    ‖genHitMinusTilde qPlus qMinus (γ : ℂ)‖ =
      Real.sqrt (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) /
        (Real.sqrt qPlus * ((qMinus : ℝ) + 1)) := by
  rw [genHitMinusTilde_eq_genHitPlusTilde_swap,
    norm_genHitPlusTilde_of_mem_band hp hγ0 (by rwa [bandInner_swap, bandOuter_swap] at hγ)]
  congr 2; ring

/-- Continuity of $\|F^+(\gamma)\|$ on $\mathbb{C} \setminus \{0\}$
(`prop:what_happens_to_F^pm_for_gamma<>0` (ii), (vii)). -/
theorem continuousOn_norm_genHitPlus (qPlus qMinus : ℕ) :
    ContinuousOn (fun γ : ℂ ↦ ‖genHitPlus qPlus qMinus γ‖) {γ : ℂ | γ ≠ 0} := by
  by_cases hm0 : qMinus = 0
  · subst hm0
    rw [show (fun γ : ℂ ↦ ‖genHitPlus qPlus 0 γ‖) = fun _ ↦ 0 by ext; simp [genHitPlus_def]]
    exact continuousOn_const
  · have hm : 0 < qMinus := Nat.pos_of_ne_zero hm0
    intro γ₀ hγ₀; rw [Set.mem_ofPred_eq] at hγ₀
    by_cases hoff : γ₀.im ≠ 0 ∨ |γ₀.re| < bandInner qPlus qMinus ∨
        bandOuter qPlus qMinus < |γ₀.re|
    · have hopen : IsOpen {γ : ℂ | γ ≠ 0 ∧ (γ.im ≠ 0 ∨ |γ.re| < bandInner qPlus qMinus ∨
          bandOuter qPlus qMinus < |γ.re|)} :=
        isOpen_ne.inter ((isOpen_ne.preimage Complex.continuous_im).union
          ((isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).union
            (isOpen_lt continuous_const (continuous_abs.comp Complex.continuous_re))))
      exact (((continuousOn_genHitPlus qPlus qMinus).continuousAt
        (hopen.mem_nhds ⟨hγ₀, hoff⟩)).norm).continuousWithinAt
    · push Not at hoff; obtain ⟨him0, ha, hb⟩ := hoff
      have hγ₀_eq : γ₀ = (γ₀.re : ℂ) := Complex.ext rfl him0
      have hre0 : γ₀.re ≠ 0 := fun h0 ↦ hγ₀ (by rw [hγ₀_eq, h0, Complex.ofReal_zero])
      set C := Real.sqrt (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) /
        (Real.sqrt qMinus * ((qPlus : ℝ) + 1))
      have hu₀ : ‖genHitPlus qPlus qMinus γ₀‖ = C :=
        hγ₀_eq ▸ norm_genHitPlus_of_mem_band hm hre0 ⟨ha, hb⟩
      have hv₀ : ‖genHitPlusTilde qPlus qMinus γ₀‖ = C :=
        hγ₀_eq ▸ norm_genHitPlusTilde_of_mem_band hm hre0 ⟨ha, hb⟩
      set S : ℂ → ℝ := fun γ ↦
        2 * (‖gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) - (qMinus : ℂ))‖ ^ 2 +
          ‖discPoly qPlus qMinus γ‖) / ‖2 * (qMinus : ℂ) * ((qPlus : ℂ) + 1) * γ‖ ^ 2
      have hS_eq : ∀ γ : ℂ,
          ‖genHitPlus qPlus qMinus γ‖ ^ 2 + ‖genHitPlusTilde qPlus qMinus γ‖ ^ 2 = S γ := fun γ ↦ by
        rw [genHitPlus_def, genHitPlusTilde_def, norm_div, norm_div, div_pow, div_pow, ← add_div,
          norm_sub_sq_add_norm_add_sq]; congr 3; rw [← norm_pow, cutRoot_sq]
      have hden_ne : ‖2 * (qMinus : ℂ) * ((qPlus : ℂ) + 1) * γ₀‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero
          (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hm0))
          (by exact_mod_cast Nat.succ_ne_zero qPlus)) hγ₀))
      have hS_cont : ContinuousAt S γ₀ := ContinuousAt.div
        ((continuous_const.mul (((((continuous_gammaSqParam qPlus qMinus).sub
          continuous_const).norm.pow 2)).add (continuous_discPoly qPlus qMinus).norm)).continuousAt)
        (((continuous_const.mul continuous_id).norm.pow 2).continuousAt) hden_ne
      have hmaj := hS_cont.tendsto.sub_const (2 * C ^ 2)
      rw [show S γ₀ = 2 * C ^ 2 by rw [← hS_eq γ₀, hu₀, hv₀]; ring, sub_self] at hmaj
      have hsq0 : Tendsto (fun γ : ℂ ↦ (‖genHitPlus qPlus qMinus γ‖ - C) ^ 2) (𝓝 γ₀) (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hmaj
        filter_upwards [eventually_ne_nhds hγ₀] with γ hγ
        refine (sq_sub_le_sq_sub_of_mul_eq_sq (norm_nonneg _) (by positivity)
          (norm_genHitPlus_mul_tilde_eq_sq hm hγ)).trans_eq ?_
        rw [← hS_eq γ, ← norm_genHitPlus_mul_tilde_eq_sq hm hγ]; ring
      have habs0 : Tendsto (fun γ : ℂ ↦ |‖genHitPlus qPlus qMinus γ‖ - C|) (𝓝 γ₀) (𝓝 0) :=
        (Real.sqrt_zero ▸ (Real.continuous_sqrt.tendsto 0).comp hsq0).congr fun _ ↦
          Real.sqrt_sq_eq_abs _
      rw [ContinuousWithinAt, hu₀]
      exact (tendsto_iff_norm_sub_tendsto_zero.mpr
        (by simpa [Real.norm_eq_abs] using habs0)).mono_left nhdsWithin_le_nhds

/-- Continuity of $\|F^-(\gamma)\|$ on $\mathbb{C} \setminus \{0\}$
(`prop:what_happens_to_F^pm_for_gamma<>0` (ii), (vii)). -/
theorem continuousOn_norm_genHitMinus (qPlus qMinus : ℕ) :
    ContinuousOn (fun γ : ℂ ↦ ‖genHitMinus qPlus qMinus γ‖) {γ : ℂ | γ ≠ 0} := by
  simpa only [genHitMinus_eq_genHitPlus_swap] using continuousOn_norm_genHitPlus qMinus qPlus

/-- Continuity of $\|\widetilde{F}^+(\gamma)\|$ on $\mathbb{C} \setminus \{0\}$
(`prop:what_happens_to_F^pm_for_gamma<>0` (vii)). -/
theorem continuousOn_norm_genHitPlusTilde (qPlus qMinus : ℕ) :
    ContinuousOn (fun γ : ℂ ↦ ‖genHitPlusTilde qPlus qMinus γ‖) {γ : ℂ | γ ≠ 0} := by
  by_cases hm0 : qMinus = 0
  · subst hm0
    rw [show (fun γ : ℂ ↦ ‖genHitPlusTilde qPlus 0 γ‖) = fun _ ↦ 0 by
      ext; simp [genHitPlusTilde_def]]; exact continuousOn_const
  · have hm : 0 < qMinus := Nat.pos_of_ne_zero hm0
    set K : ℝ := ‖((qMinus : ℂ) + 1) / ((qMinus : ℂ) * ((qPlus : ℂ) + 1))‖
    refine ((continuousOn_const (c := K)).div (continuousOn_norm_genHitPlus qPlus qMinus) fun γ hγ ↦
      norm_ne_zero_iff.mpr (genHitPlus_ne_zero hm hγ)).congr fun γ hγ ↦ ?_
    have hp := congrArg norm (genHitPlus_mul_tilde (qPlus := qPlus) hm hγ)
    rw [norm_mul] at hp
    exact eq_div_of_mul_eq (norm_ne_zero_iff.mpr (genHitPlus_ne_zero hm hγ))
      (mul_comm _ _ |>.trans hp)

/-- Continuity of $\|\widetilde{F}^-(\gamma)\|$ on $\mathbb{C} \setminus \{0\}$
(`prop:what_happens_to_F^pm_for_gamma<>0` (vii)). -/
theorem continuousOn_norm_genHitMinusTilde (qPlus qMinus : ℕ) :
    ContinuousOn (fun γ : ℂ ↦ ‖genHitMinusTilde qPlus qMinus γ‖) {γ : ℂ | γ ≠ 0} := by
  simpa only [genHitMinusTilde_eq_genHitPlusTilde_swap] using
    continuousOn_norm_genHitPlusTilde qMinus qPlus

/-- Pole residue of $F^-(\gamma)$ at $\gamma = 0$ when $q_- < q_+$
(`eq:F^+(0)_and_F^-(0)_for_q+<q-`). -/
theorem tendsto_mul_genHitMinus_zero_of_gt {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hgt : qMinus < qPlus) :
    Tendsto (fun γ : ℝ ↦ (γ : ℂ) * genHitMinus qPlus qMinus (γ : ℂ))
      (𝓝[≠] 0) (𝓝 (((qPlus : ℂ) - (qMinus : ℂ)) / ((qPlus : ℂ) * ((qMinus : ℂ) + 1)))) := by
  simpa only [genHitMinus_eq_genHitPlus_swap] using tendsto_mul_genHitPlus_zero_of_lt hp hgt

/-- Divergence of $\|F^-(\gamma)\|$ as $\gamma \to 0$ when $q_- < q_+$
(`eq:F^+(0)_and_F^-(0)_for_q+<q-`). -/
theorem tendsto_norm_genHitMinus_zero_of_gt {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hgt : qMinus < qPlus) :
    Tendsto (fun γ : ℝ ↦ ‖genHitMinus qPlus qMinus (γ : ℂ)‖) (𝓝[≠] 0) atTop := by
  simpa only [genHitMinus_eq_genHitPlus_swap] using tendsto_norm_genHitPlus_zero_of_lt hp hgt

/-- Linear vanishing of $F^+(\gamma)$ as $\gamma \to 0$ when $q_- < q_+$
(`eq:F^+(0)_and_F^-(0)_for_q+<q-`). -/
theorem tendsto_genHitPlus_div_zero_of_gt {qPlus qMinus : ℕ} (hm : 0 < qMinus)
    (hgt : qMinus < qPlus) :
    Tendsto (fun γ : ℝ ↦ genHitPlus qPlus qMinus (γ : ℂ) / (γ : ℂ))
      (𝓝[≠] 0) (𝓝 (-(((qMinus : ℂ) + 1) / ((qPlus : ℂ) - (qMinus : ℂ))))) := by
  simpa only [← genHitMinus_eq_genHitPlus_swap] using tendsto_genHitMinus_div_zero_of_lt hm hgt

/-- Vanishing of $F^+(\gamma)$ at $\gamma = 0$ when $q_- < q_+$
(`eq:F^+(0)_and_F^-(0)_for_q+<q-`). -/
theorem tendsto_genHitPlus_zero_of_gt {qPlus qMinus : ℕ} (hm : 0 < qMinus) (hgt : qMinus < qPlus) :
    Tendsto (fun γ : ℝ ↦ genHitPlus qPlus qMinus (γ : ℂ)) (𝓝 0) (𝓝 0) := by
  simpa only [← genHitMinus_eq_genHitPlus_swap] using tendsto_genHitMinus_zero_of_lt hm hgt

private lemma continuousAt_cutRoot_zero (qPlus qMinus : ℕ) :
    ContinuousAt (cutRoot qPlus qMinus) 0 := by
  by_cases hne : qPlus = qMinus
  · subst hne
    rw [ContinuousAt, cutRoot_zero, sub_self, abs_zero, Complex.ofReal_zero, neg_zero]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hcont : Continuous (fun γ : ℂ ↦ Real.sqrt ‖discPoly qPlus qPlus γ‖) :=
      Real.continuous_sqrt.comp (continuous_discPoly qPlus qPlus).norm
    have h0 : Real.sqrt ‖discPoly qPlus qPlus 0‖ = 0 := by simp [discPoly_def, gammaSqParam_zero]
    refine (hcont.tendsto 0).congr' (Eventually.of_forall fun γ ↦ ?_) |>.trans (by simp [h0])
    rw [← cutRoot_sq, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  · have ha : 0 < bandInner qPlus qMinus := (bandInner_pos_iff qPlus qMinus).mpr hne
    have hopen : IsOpen {γ : ℂ | |γ.re| < bandInner qPlus qMinus} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
    exact (continuousOn_cutRoot qPlus qMinus).continuousAt <|
      Filter.mem_of_superset (hopen.mem_nhds (by simpa using ha)) fun _ hγ ↦ Or.inr (Or.inl hγ)

private lemma continuousAt_hitProdB_zero (qPlus qMinus : ℕ) :
    ContinuousAt (hitProdB qPlus qMinus) 0 := by
  rw [funext (hitProdB_eq qPlus qMinus)]
  exact (((continuous_gammaSqParam qPlus qMinus).continuousAt.sub continuousAt_const).sub
    (continuousAt_cutRoot_zero qPlus qMinus)).div_const _

/-- Divergence of $\|\widetilde{F}^+(\gamma)\|$ as $\gamma \to 0$ in $\mathbb{C} \setminus \{0\}$
when $q_- < q_+$ (`prop:what_happens_to_F^pm_for_gamma<>0` (vi)). -/
theorem tendsto_norm_genHitPlusTilde_zero_of_gt {qPlus qMinus : ℕ} (hm : 0 < qMinus)
    (hgt : qMinus < qPlus) :
    Tendsto (fun γ : ℂ ↦ ‖genHitPlusTilde qPlus qMinus γ‖) (𝓝[≠] 0) atTop := by
  set D : ℂ := 2 * (qMinus : ℂ) * ((qPlus : ℂ) + 1)
  have hΓ0 : Tendsto (gammaSqParam qPlus qMinus) (𝓝 0) (𝓝 0) := by
    simpa [gammaSqParam_zero] using (continuous_gammaSqParam qPlus qMinus).tendsto 0
  have hnum_lim : Tendsto (fun γ : ℂ ↦
      (gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) - (qMinus : ℂ)) + cutRoot qPlus qMinus γ) / D)
      (𝓝 0) (𝓝 ((0 - ((qPlus : ℂ) - (qMinus : ℂ)) + cutRoot qPlus qMinus 0) / D)) :=
    ((hΓ0.sub tendsto_const_nhds).add (continuousAt_cutRoot_zero qPlus qMinus).tendsto).div_const D
  have hval_ne : (0 - ((qPlus : ℂ) - (qMinus : ℂ)) + cutRoot qPlus qMinus 0) / D ≠ 0 := by
    rw [cutRoot_zero, abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt : (qMinus : ℝ) < qPlus))]
    push_cast
    refine div_ne_zero ?_ (mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hm.ne'))
      (by exact_mod_cast Nat.succ_ne_zero qPlus))
    rw [show 0 - ((qPlus : ℂ) - (qMinus : ℂ)) + -((qPlus : ℂ) - (qMinus : ℂ)) =
      -2 * ((qPlus : ℂ) - (qMinus : ℂ)) by ring]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (by exact_mod_cast hgt.ne'))
  have hgnorm : Tendsto (fun γ : ℂ ↦ ‖γ‖⁻¹) (𝓝[≠] 0) atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero <| tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds |>.trans (by simp),
        by filter_upwards [self_mem_nhdsWithin] with γ hγ; exact norm_pos_iff.mpr hγ⟩
  refine (Filter.Tendsto.pos_mul_atTop (norm_pos_iff.mpr hval_ne)
    (hnum_lim.norm.mono_left nhdsWithin_le_nhds) hgnorm).congr fun γ ↦ ?_
  rw [genHitPlusTilde_def, show 2 * (qMinus : ℂ) * ((qPlus : ℂ) + 1) * γ = D * γ from rfl,
    ← div_div _ D γ, norm_div (_ / D) γ, ← div_eq_mul_inv]

/-- Divergence of $\|\widetilde{F}^-(\gamma)\|$ as $\gamma \to 0$ in $\mathbb{C} \setminus \{0\}$
when $q_+ < q_-$ (`prop:what_happens_to_F^pm_for_gamma<>0` (vi)). -/
theorem tendsto_norm_genHitMinusTilde_zero_of_lt {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hlt : qPlus < qMinus) :
    Tendsto (fun γ : ℂ ↦ ‖genHitMinusTilde qPlus qMinus γ‖) (𝓝[≠] 0) atTop := by
  simpa only [genHitMinusTilde_eq_genHitPlusTilde_swap] using
    tendsto_norm_genHitPlusTilde_zero_of_gt hp hlt

/-- Product limit $\lim_{\gamma \to 0} F^+(\gamma) F^-(\gamma) = -1 / \max\{q_+, q_-\}$ across
$\mathbb{C} \setminus \{0\}$ (`prop:what_happens_to_F^pm_for_gamma<>0` (iv)). -/
theorem tendsto_genHitPlus_mul_genHitMinus_zero {qPlus qMinus : ℕ}
    (hp : 0 < qPlus) (hm : 0 < qMinus) :
    Tendsto (fun γ : ℂ ↦ genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ)
      (𝓝[≠] 0) (𝓝 (-1 / ((max qPlus qMinus : ℕ) : ℂ))) := by
  have hqm_ne : (qmean qPlus qMinus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (qmean_pos hp hm).ne'
  have hev : ∀ᶠ γ : ℂ in 𝓝[≠] 0, genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ =
      hitProdB qPlus qMinus γ / (qmean qPlus qMinus : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    rw [hitProdB_eq_qmean_mul_genHit hp hm hγ, mul_assoc, mul_div_cancel_left₀ _ hqm_ne]
  rw [tendsto_congr' hev]
  have hlim : hitProdB qPlus qMinus 0 / (qmean qPlus qMinus : ℂ) =
      -1 / ((max qPlus qMinus : ℕ) : ℂ) := by
    have hmax_ne : ((max qPlus qMinus : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (lt_of_lt_of_le hp (le_max_left _ _)).ne'
    have hqmsq : (qmean qPlus qMinus : ℂ) ^ 2 = (qPlus : ℂ) * (qMinus : ℂ) := by
      exact_mod_cast qmean_sq qPlus qMinus
    have hminmax : ((min qPlus qMinus : ℕ) : ℂ) * ((max qPlus qMinus : ℕ) : ℂ) =
        (qPlus : ℂ) * (qMinus : ℂ) := by exact_mod_cast min_mul_max qPlus qMinus
    rw [hitProdB_zero_eq hp hm, Complex.ofReal_div, Complex.ofReal_natCast]
    field_simp [hqm_ne, hmax_ne]; linear_combination -hminmax + hqmsq
  exact hlim ▸ ((continuousAt_hitProdB_zero qPlus qMinus).tendsto.div_const _).mono_left
    nhdsWithin_le_nhds

private lemma sqrt_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite]; simp [Complex.norm_real, Real.norm_of_nonneg hx]

/-- Homogeneous imaginary-axis upper limit $\lim_{t \to 0^+} F(it) = -i / \sqrt{q}$
(`eq:behavior_of_F(gamma)_near_gamma=0`). -/
theorem tendsto_genHitPlus_diag_imag_nhdsGT {q : ℕ} (hq : 0 < q) :
    Tendsto (fun t : ℝ ↦ genHitPlus q q ((t : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (-Complex.I / Real.sqrt q)) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hq1 : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  have hsq_ne : (Real.sqrt q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)).ne'
  set g : ℝ → ℂ := fun t ↦ (-((((q : ℝ) + 1) * t : ℝ) : ℂ) +
    (Real.sqrt ((((q : ℝ) + 1) * t) ^ 2 + 4 * (q : ℝ)) : ℂ)) / (2 * (q : ℂ) * Complex.I)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, genHitPlus q q ((t : ℂ) * Complex.I) = g t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_Ioi] at ht; set s : ℝ := ((q : ℝ) + 1) * t
    have hs_pos : 0 < s := mul_pos (by positivity) ht
    have hd_pos : 0 < s ^ 2 + 4 * (q : ℝ) := by positivity
    have hΓ : gammaSqParam q q ((t : ℂ) * Complex.I) = -((s ^ 2 : ℝ) : ℂ) := by
      rw [gammaSqParam_def]; push_cast [s]; rw [mul_pow, Complex.I_sq]; ring
    have hcut : cutRoot q q ((t : ℂ) * Complex.I) =
        -((s * Real.sqrt (s ^ 2 + 4 * (q : ℝ)) : ℝ) : ℂ) := by
      rw [cutRoot_def, hΓ]
      have hu₂ : (((Real.sqrt q + Real.sqrt q) ^ 2 : ℝ) : ℂ) = ((4 * (q : ℝ) : ℝ) : ℂ) := by
        congr 1; linear_combination 4 * Real.sq_sqrt (Nat.cast_nonneg q)
      dsimp only; rw [show (((Real.sqrt q - Real.sqrt q) ^ 2 : ℝ) : ℂ) = 0 by simp, hu₂, sub_zero]
      have hdiv : (-((s ^ 2 : ℝ) : ℂ)) / (-((s ^ 2 : ℝ) : ℂ) - ((4 * (q : ℝ) : ℝ) : ℂ)) =
          (((s ^ 2 / (s ^ 2 + 4 * (q : ℝ)) : ℝ)) : ℂ) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_sub, ← Complex.ofReal_div]
        congr 1; field_simp [hd_pos.ne', (by linarith : -s ^ 2 - 4 * (q : ℝ) ≠ 0)]; ring
      rw [hdiv, sqrt_ofReal_nonneg (div_nonneg (sq_nonneg s) hd_pos.le), ← Complex.ofReal_neg,
        ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
      congr 1; rw [Real.sqrt_div (sq_nonneg s), Real.sqrt_sq hs_pos.le]
      field_simp [hd_pos.ne', (Real.sqrt_pos.mpr hd_pos).ne']; rw [Real.sq_sqrt hd_pos.le]; ring
    dsimp only [g]; rw [genHitPlus_def, hΓ, hcut, sub_self, sub_zero]
    push_cast [s]; field_simp [hq0, hq1, Complex.ofReal_ne_zero.mpr ht.ne', Complex.I_ne_zero]; ring
  rw [tendsto_congr' hev]
  have hcont : Continuous g := by dsimp only [g]; fun_prop
  have hval : g 0 = -Complex.I / Real.sqrt q := by
    dsimp only [g]
    have h4q : Real.sqrt ((((q : ℝ) + 1) * 0) ^ 2 + 4 * (q : ℝ)) = 2 * Real.sqrt q := by
      rw [mul_zero, sq, mul_zero, zero_add, Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4q, mul_zero, Complex.ofReal_zero, neg_zero, zero_add]; push_cast
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hq0) Complex.I_ne_zero) hsq_ne]
    have hsq_q : (Real.sqrt q : ℂ) ^ 2 = (q : ℂ) := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg q)
    linear_combination 2 * hsq_q + 2 * (q : ℂ) * Complex.I_sq
  exact hval ▸ (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Homogeneous imaginary-axis lower limit $\lim_{t \to 0^-} F(it) = i / \sqrt{q}$
(`eq:behavior_of_F(gamma)_near_gamma=0`). -/
theorem tendsto_genHitPlus_diag_imag_nhdsLT {q : ℕ} (hq : 0 < q) :
    Tendsto (fun t : ℝ ↦ genHitPlus q q ((t : ℂ) * Complex.I))
      (𝓝[<] 0) (𝓝 (Complex.I / Real.sqrt q)) := by
  have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[<] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with _ ht; exact neg_pos.mpr ht⟩
  refine (show -(-Complex.I / (Real.sqrt q : ℂ)) = Complex.I / (Real.sqrt q : ℂ) by ring) ▸
    (((tendsto_genHitPlus_diag_imag_nhdsGT hq).comp hneg).neg).congr fun t ↦ ?_
  dsimp only [Function.comp_def]; rw [Complex.ofReal_neg, neg_mul, genHitPlus_neg, neg_neg]

/-- Vanishing of $\mathfrak{B}(\gamma)$ at infinity:
$\lim_{\|\gamma\| \to \infty} \mathfrak{B}(\gamma) = 0$. -/
theorem tendsto_hitProdB_cobounded {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) :
    Tendsto (hitProdB qPlus qMinus) (cobounded ℂ) (𝓝 0) := by
  set u₁ : ℂ := (((Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 : ℝ) : ℂ)
  set u₂ : ℂ := (((Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 : ℝ) : ℂ)
  have hqm_ne : (qmean qPlus qMinus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (qmean_pos hp hm).ne'
  have hsum_u : u₁ + u₂ = 2 * ((qPlus : ℂ) + (qMinus : ℂ)) := by
    have hr : (Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 + (Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 =
        2 * ((qPlus : ℝ) + (qMinus : ℝ)) := by
      linear_combination 2 * Real.sq_sqrt (Nat.cast_nonneg qPlus) +
        2 * Real.sq_sqrt (Nat.cast_nonneg qMinus)
    simpa [u₁, u₂] using congrArg Complex.ofReal hr
  have hdiff_u : u₂ - u₁ = 4 * (qmean qPlus qMinus : ℂ) := by
    have hr : (Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 - (Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 =
        4 * qmean qPlus qMinus := by rw [qmean_def, Real.sqrt_mul (Nat.cast_nonneg _)]; ring
    simpa [u₁, u₂] using congrArg Complex.ofReal hr
  have hnorm_Γ : Tendsto (fun γ : ℂ ↦ ‖gammaSqParam qPlus qMinus γ‖) (cobounded ℂ) atTop := by
    refine (Filter.Tendsto.const_mul_atTop
      (by positivity : 0 < ((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        tendsto_norm_cobounded_atTop)).congr fun γ ↦ ?_
    dsimp only [Function.comp_def]; rw [gammaSqParam_def, norm_mul, norm_mul, norm_pow]
    have hp1 : ‖(qPlus : ℂ) + 1‖ = (qPlus : ℝ) + 1 := by
      exact_mod_cast Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (qPlus : ℝ) + 1)
    have hm1 : ‖(qMinus : ℂ) + 1‖ = (qMinus : ℝ) + 1 := by
      exact_mod_cast Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (qMinus : ℝ) + 1)
    rw [hp1, hm1]
  have hΓ_inv : Tendsto (fun γ : ℂ ↦ (gammaSqParam qPlus qMinus γ - u₂)⁻¹) (cobounded ℂ) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by filter_upwards [hnorm_Γ.eventually_gt_atTop ‖u₂‖] with γ hγ
          rw [norm_inv]; exact inv_anti₀ (sub_pos.mpr hγ) (norm_sub_norm_le _ _))
      (Filter.Tendsto.atTop_add hnorm_Γ tendsto_const_nhds).inv_tendsto_atTop
  have hratio : Tendsto (fun γ : ℂ ↦
      (gammaSqParam qPlus qMinus γ - u₁) / (gammaSqParam qPlus qMinus γ - u₂))
      (cobounded ℂ) (𝓝 1) := by
    refine (by simpa using tendsto_const_nhds.add (hΓ_inv.const_mul (u₂ - u₁)) :
      Tendsto (fun γ ↦ 1 + (u₂ - u₁) * (gammaSqParam qPlus qMinus γ - u₂)⁻¹)
        (cobounded ℂ) (𝓝 1)).congr' ?_
    filter_upwards [hnorm_Γ.eventually_gt_atTop ‖u₂‖] with γ hγ
    have hne : gammaSqParam qPlus qMinus γ - u₂ ≠ 0 :=
      sub_ne_zero.mpr fun heq ↦ hγ.ne' (congrArg norm heq)
    field_simp [hne]; ring
  set w : ℂ → ℂ := fun γ ↦
    Complex.sqrt ((gammaSqParam qPlus qMinus γ - u₁) / (gammaSqParam qPlus qMinus γ - u₂))
  have hw_lim : Tendsto w (cobounded ℂ) (𝓝 1) := (show Complex.sqrt 1 = 1 by simp [Complex.sqrt]) ▸
    (@continuousAt_cpow_const _ (2⁻¹ : ℂ) Complex.one_mem_slitPlane).tendsto.comp hratio
  have hw_add := hw_lim.add (tendsto_const_nhds (x := (1 : ℂ)))
  have hcay := (hw_lim.sub (tendsto_const_nhds (x := (1 : ℂ)))).div hw_add (by norm_num)
  rw [sub_self, zero_div] at hcay; refine hcay.congr' ?_
  filter_upwards [hnorm_Γ.eventually_gt_atTop ‖u₂‖,
    hw_add.eventually_ne (by norm_num : (1 : ℂ) + 1 ≠ 0)] with γ hγ hw
  have hne : gammaSqParam qPlus qMinus γ - u₂ ≠ 0 :=
    sub_ne_zero.mpr fun heq ↦ hγ.ne' (congrArg norm heq)
  rw [hitProdB_eq, cutRoot_def]
  change (w γ - 1) / (w γ + 1) = (gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ)) -
    (gammaSqParam qPlus qMinus γ - u₂) * w γ) / (2 * (qmean qPlus qMinus : ℂ))
  rw [div_eq_div_iff hw (mul_ne_zero two_ne_zero hqm_ne)]
  have hmul_w :
      (gammaSqParam qPlus qMinus γ - u₂) * w γ ^ 2 = gammaSqParam qPlus qMinus γ - u₁ := by
    dsimp only [w]; rw [Complex.sq_sqrt, mul_div_cancel₀ _ hne]
  linear_combination hmul_w - ((w γ + 1) / 2) * hsum_u - ((w γ - 1) / 2) * hdiff_u

/-- Vanishing of $F^+(\gamma)$ at infinity (`prop:what_happens_to_F^pm_for_gamma<>0` (iii)). -/
theorem tendsto_genHitPlus_cobounded {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) :
    Tendsto (genHitPlus qPlus qMinus) (cobounded ℂ) (𝓝 0) := by
  have hqm_ne : (qmean qPlus qMinus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (qmean_pos hp hm).ne'
  have hev : ∀ᶠ γ : ℂ in cobounded ℂ, γ * genHitPlus qPlus qMinus γ =
      (1 + (qPlus : ℂ) * (hitProdB qPlus qMinus γ / (qmean qPlus qMinus : ℂ))) /
        ((qPlus : ℂ) + 1) := by
    filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with γ hγ1
    have hγ0 : γ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hγ1)
    rw [genHitPlus_quadratic_eq hp hm hγ0, hitProdB_eq_qmean_mul_genHit hp hm hγ0]
    congr 1; field_simp [hqm_ne]
  have hmul_lim : Tendsto (fun γ : ℂ ↦ γ * genHitPlus qPlus qMinus γ) (cobounded ℂ)
      (𝓝 ((1 + (qPlus : ℂ) * (0 / (qmean qPlus qMinus : ℂ))) / ((qPlus : ℂ) + 1))) := by
    rw [tendsto_congr' hev]
    exact (tendsto_const_nhds.add (((tendsto_hitProdB_cobounded hp hm).div_const _).const_mul
      _)).div_const _
  have hinv0 : Tendsto (fun γ : ℂ ↦ γ⁻¹) (cobounded ℂ) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      ((tendsto_norm_cobounded_atTop.inv_tendsto_atTop).congr fun _ ↦ (norm_inv _).symm)
  refine (by simpa using hmul_lim.mul hinv0 :
      Tendsto (fun γ ↦ (γ * genHitPlus qPlus qMinus γ) * γ⁻¹) (cobounded ℂ) (𝓝 0)).congr' ?_
  filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with γ hγ1
  rw [mul_comm γ, mul_assoc, mul_inv_cancel₀ (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hγ1)),
    mul_one]

/-- Vanishing of $F^-(\gamma)$ at infinity (`prop:what_happens_to_F^pm_for_gamma<>0` (iii)). -/
theorem tendsto_genHitMinus_cobounded {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) :
    Tendsto (genHitMinus qPlus qMinus) (cobounded ℂ) (𝓝 0) :=
  funext (genHitMinus_eq_genHitPlus_swap qPlus qMinus) ▸ tendsto_genHitPlus_cobounded hm hp

/-- Divergence of $\|\widetilde{F}^+(\gamma)\|$ at infinity
(`prop:what_happens_to_F^pm_for_gamma<>0` (vi)). -/
theorem tendsto_norm_genHitPlusTilde_cobounded {qPlus qMinus : ℕ}
    (hp : 0 < qPlus) (hm : 0 < qMinus) :
    Tendsto (fun γ : ℂ ↦ ‖genHitPlusTilde qPlus qMinus γ‖) (cobounded ℂ) atTop := by
  set c : ℂ := ((qMinus : ℂ) + 1) / ((qMinus : ℂ) * ((qPlus : ℂ) + 1))
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr (div_ne_zero
    (by exact_mod_cast Nat.succ_ne_zero qMinus)
    (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (by exact_mod_cast Nat.succ_ne_zero qPlus)))
  have hF_pos : Tendsto (fun γ : ℂ ↦ ‖genHitPlus qPlus qMinus γ‖) (cobounded ℂ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_genHitPlus_cobounded hp hm).norm.trans (by simp), by
      filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with γ hγ1
      exact norm_pos_iff.mpr (genHitPlus_ne_zero hm
        (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hγ1)))⟩
  refine (Filter.Tendsto.const_mul_atTop hc_pos (Tendsto.inv_tendsto_nhdsGT_zero hF_pos)).congr' ?_
  filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with γ hγ1
  have hγ0 : γ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hγ1)
  have hprod := congrArg norm (genHitPlus_mul_tilde (qPlus := qPlus) hm hγ0)
  rw [norm_mul] at hprod; dsimp only [Pi.inv_apply]
  rw [← hprod, mul_comm ‖genHitPlus qPlus qMinus γ‖, mul_assoc,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (genHitPlus_ne_zero hm hγ0)), mul_one]

/-- Divergence of $\|\widetilde{F}^-(\gamma)\|$ at infinity
(`prop:what_happens_to_F^pm_for_gamma<>0` (vi)). -/
theorem tendsto_norm_genHitMinusTilde_cobounded {qPlus qMinus : ℕ}
    (hp : 0 < qPlus) (hm : 0 < qMinus) :
    Tendsto (fun γ : ℂ ↦ ‖genHitMinusTilde qPlus qMinus γ‖) (cobounded ℂ) atTop := by
  simpa only [genHitMinusTilde_eq_genHitPlusTilde_swap] using
    tendsto_norm_genHitPlusTilde_cobounded hm hp

private lemma norm_sub_mul_le_norm_add_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {w : ℂ} (hw : 0 ≤ w.re) : ‖(a : ℂ) - (b : ℂ) * w‖ ≤ ‖(a : ℂ) + (b : ℂ) * w‖ := by
  rw [← Real.sqrt_sq (norm_nonneg ((a : ℂ) - _)), ← Real.sqrt_sq (norm_nonneg ((a : ℂ) + _)),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  refine Real.sqrt_le_sqrt ?_
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.mul_im, add_zero,
    Complex.add_re, Complex.add_im]
  nlinarith [mul_nonneg (mul_nonneg ha hb) hw]

/-- Global modulus comparison $\|F^-(\gamma)\| \le \|\widetilde{F}^-(\gamma)\|$ when $q_+ \le q_-$
(`prop:what_happens_to_F^pm_for_gamma<>0` (viii)). -/
theorem norm_genHitMinus_le_tilde_of_le {qPlus qMinus : ℕ}
    (hp : 0 < qPlus) (hm : 0 < qMinus) (hle : qPlus ≤ qMinus) (γ : ℂ) :
    ‖genHitMinus qPlus qMinus γ‖ ≤ ‖genHitMinusTilde qPlus qMinus γ‖ := by
  rw [genHitMinus_def, genHitMinusTilde_def, norm_div, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  set Γ := gammaSqParam qPlus qMinus γ
  set u₁ : ℂ := (((Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 : ℝ) : ℂ)
  set u₂ : ℂ := (((Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 : ℝ) : ℂ)
  by_cases hΓ : Γ - u₂ = 0
  · have hcut0 : cutRoot qPlus qMinus γ = 0 := by
      rw [cutRoot_def]; change (Γ - u₂) * _ = 0; rw [hΓ, zero_mul]
    simp [hcut0]
  · set w : ℂ := Complex.sqrt ((Γ - u₁) / (Γ - u₂))
    set s₁ : ℝ := Real.sqrt qMinus - Real.sqrt qPlus
    set s₂ : ℝ := Real.sqrt qMinus + Real.sqrt qPlus
    have hmul_w : (Γ - u₂) * w ^ 2 = Γ - u₁ := by rw [Complex.sq_sqrt, mul_div_cancel₀ _ hΓ]
    have hw_sq_ne : (1 : ℂ) - w ^ 2 ≠ 0 := fun h0 ↦ by
      rw [(sub_eq_zero.mp h0).symm, mul_one] at hmul_w
      have hr_eq := Complex.ofReal_injective (by linear_combination hmul_w : u₁ = u₂)
      exact mul_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)).ne'
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne' (by linear_combination -hr_eq / 4)
    have hsq_p : (Real.sqrt qPlus : ℂ) ^ 2 = (qPlus : ℂ) := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg qPlus)
    have hsq_m : (Real.sqrt qMinus : ℂ) ^ 2 = (qMinus : ℂ) := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg qMinus)
    have hu₁_eq : u₁ = (s₁ : ℂ) ^ 2 := by dsimp only [u₁, s₁]; push_cast; ring
    have hu₂_eq : u₂ = (s₂ : ℂ) ^ 2 := by dsimp only [u₂, s₂]; push_cast; ring
    have hdiff_q : (qPlus : ℂ) - (qMinus : ℂ) = -(s₁ : ℂ) * (s₂ : ℂ) := by
      dsimp only [s₁, s₂]; push_cast; linear_combination -hsq_p + hsq_m
    have h1w_Γ : (1 - w ^ 2) * Γ = u₁ - u₂ * w ^ 2 := by linear_combination -hmul_w
    have h1w_cut : (1 - w ^ 2) * ((Γ - u₂) * w) = (u₁ - u₂) * w := by linear_combination -w * hmul_w
    have hw_re : 0 ≤ w.re := Complex.sqrt_re_nonneg _
    have hle1 := norm_sub_mul_le_norm_add_mul zero_le_one zero_le_one hw_re
    have hle2 := norm_sub_mul_le_norm_add_mul (a := s₁) (b := s₂)
      (sub_nonneg.mpr (Real.sqrt_le_sqrt (Nat.cast_le.mpr hle))) (by positivity) hw_re
    have hm1 : (1 - w ^ 2) * (Γ + ((qPlus : ℂ) - (qMinus : ℂ)) - (Γ - u₂) * w) =
        ((s₁ : ℂ) - (s₂ : ℂ)) * ((1 : ℂ) - (1 : ℂ) * w) * ((s₁ : ℂ) - (s₂ : ℂ) * w) := by
      rw [mul_sub, mul_add, h1w_Γ, h1w_cut, hu₁_eq, hu₂_eq, hdiff_q]; ring
    have hm2 : (1 - w ^ 2) * (Γ + ((qPlus : ℂ) - (qMinus : ℂ)) + (Γ - u₂) * w) =
        ((s₁ : ℂ) - (s₂ : ℂ)) * ((1 : ℂ) + (1 : ℂ) * w) * ((s₁ : ℂ) + (s₂ : ℂ) * w) := by
      rw [mul_add, mul_add, h1w_Γ, h1w_cut, hu₁_eq, hu₂_eq, hdiff_q]; ring
    have hprod_le : ‖(1 - w ^ 2) * (Γ + ((qPlus : ℂ) - (qMinus : ℂ)) - cutRoot qPlus qMinus γ)‖ ≤
        ‖(1 - w ^ 2) * (Γ + ((qPlus : ℂ) - (qMinus : ℂ)) + cutRoot qPlus qMinus γ)‖ := by
      rw [cutRoot_def qPlus qMinus γ, show (gammaSqParam qPlus qMinus γ - u₂) * w = (Γ - u₂) * w
        from rfl, hm1, hm2, norm_mul, norm_mul, norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hle1 (norm_nonneg _)) hle2
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [norm_mul, norm_mul] at hprod_le
    exact le_of_mul_le_mul_left hprod_le (norm_pos_iff.mpr hw_sq_ne)

/-- Global modulus comparison $\|F^+(\gamma)\| \le \|\widetilde{F}^+(\gamma)\|$ when $q_- \le q_+$
(`prop:what_happens_to_F^pm_for_gamma<>0` (viii)). -/
theorem norm_genHitPlus_le_tilde_of_ge {qPlus qMinus : ℕ}
    (hp : 0 < qPlus) (hm : 0 < qMinus) (hge : qMinus ≤ qPlus) (γ : ℂ) :
    ‖genHitPlus qPlus qMinus γ‖ ≤ ‖genHitPlusTilde qPlus qMinus γ‖ := by
  rw [← genHitMinus_eq_genHitPlus_swap, ← genHitMinusTilde_eq_genHitPlusTilde_swap]
  exact norm_genHitMinus_le_tilde_of_le hm hp hge γ

end SwapContinuityAndAsymptotics

/-! ### 3. Band-Endpoint and Unit-Circle Characterizations -/

section BandEndpoints

private lemma mul_bandInner_sq_real (qPlus qMinus : ℕ) :
    ((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1) * bandInner qPlus qMinus ^ 2 =
      (Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 := by
  rw [bandInner_sq, mul_div_cancel₀ _ (by positivity)]

private lemma mul_bandOuter_sq_real (qPlus qMinus : ℕ) :
    ((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1) * bandOuter qPlus qMinus ^ 2 =
      (Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 := by
  rw [bandOuter_sq, mul_div_cancel₀ _ (by positivity)]

/-- Characterization of the zeros of `cutRoot`: $\mathcal{R}(\gamma) = 0$ if and only if
$\gamma \in \{\pm b, \pm a\}$. -/
theorem cutRoot_eq_zero_iff {qPlus qMinus : ℕ} {γ : ℂ} :
    cutRoot qPlus qMinus γ = 0 ↔
      γ = bandOuter qPlus qMinus ∨ γ = -bandOuter qPlus qMinus ∨
        γ = bandInner qPlus qMinus ∨ γ = -bandInner qPlus qMinus := by
  have hc_ne : ((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (by positivity : 0 < ((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)).ne'
  have hu₁ : (((Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 : ℝ) : ℂ) =
      ((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1) * (bandInner qPlus qMinus : ℂ) ^ 2 := by
    exact_mod_cast (mul_bandInner_sq_real qPlus qMinus).symm
  have hu₂ : (((Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 : ℝ) : ℂ) =
      ((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1) * (bandOuter qPlus qMinus : ℂ) ^ 2 := by
    exact_mod_cast (mul_bandOuter_sq_real qPlus qMinus).symm
  rw [← sq_eq_zero_iff, cutRoot_sq, discPoly_eq_sub_branchRoots, gammaSqParam_def, hu₁, hu₂,
    ← mul_sub, ← mul_sub, mul_eq_zero, mul_eq_zero_iff_left hc_ne, mul_eq_zero_iff_left hc_ne,
    sub_eq_zero, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg, sq_eq_sq_iff_eq_or_eq_neg]; tauto

private lemma cutRoot_eq_zero_of_hitProdB_eq_self {qPlus qMinus : ℕ}
    (hp : 0 < qPlus) (hm : 0 < qMinus) {γ : ℂ}
    (h : hitProdBTilde qPlus qMinus γ = hitProdB qPlus qMinus γ) :
    cutRoot qPlus qMinus γ = 0 := by
  have hqm_ne : (qmean qPlus qMinus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (qmean_pos hp hm).ne'
  have hdiff : hitProdBTilde qPlus qMinus γ - hitProdB qPlus qMinus γ = 0 := sub_eq_zero.mpr h
  rw [hitProdBTilde_eq, hitProdB_eq] at hdiff; field_simp [hqm_ne] at hdiff
  linear_combination hdiff / 2

/-- Characterization $\mathfrak{B}(\gamma) = 1 \iff \gamma = \pm b$ (`eq:B(gamma)=+1`). -/
theorem hitProdB_eq_one_iff {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) {γ : ℂ} :
    hitProdB qPlus qMinus γ = 1 ↔ γ = bandOuter qPlus qMinus ∨ γ = -bandOuter qPlus qMinus := by
  have hqm_ne : (qmean qPlus qMinus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (qmean_pos hp hm).ne'
  have hc_ne : ((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (by positivity : 0 < ((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)).ne'
  have hb_u₂ : ((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1) * (bandOuter qPlus qMinus : ℂ) ^ 2 =
      ((qPlus : ℂ) + (qMinus : ℂ)) + 2 * (qmean qPlus qMinus : ℂ) := by
    exact_mod_cast (show ((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1) * bandOuter qPlus qMinus ^ 2 =
        (qPlus : ℝ) + (qMinus : ℝ) + 2 * qmean qPlus qMinus by
      rw [mul_bandOuter_sq_real, qmean_def, Real.sqrt_mul (Nat.cast_nonneg _)]
      linear_combination
        Real.sq_sqrt (Nat.cast_nonneg qPlus) + Real.sq_sqrt (Nat.cast_nonneg qMinus))
  constructor
  · intro hB
    have hBt : hitProdBTilde qPlus qMinus γ = 1 := by simpa [hB] using hitProdB_mul_tilde hp hm γ
    have hcut0 := cutRoot_eq_zero_of_hitProdB_eq_self hp hm (hBt.trans hB.symm)
    rw [hitProdB_eq, hcut0, sub_zero, div_eq_iff (mul_ne_zero two_ne_zero hqm_ne), one_mul] at hB
    have hΓ : gammaSqParam qPlus qMinus γ =
        ((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1) * (bandOuter qPlus qMinus : ℂ) ^ 2 := by
      rw [hb_u₂]; linear_combination hB
    rw [gammaSqParam_def] at hΓ; exact sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hc_ne hΓ)
  · intro hγ
    rw [hitProdB_eq, cutRoot_eq_zero_iff.mpr (hγ.imp id Or.inl), sub_zero, gammaSqParam_def,
      sq_eq_sq_iff_eq_or_eq_neg.mpr hγ, hb_u₂]; field_simp [hqm_ne]; ring

/-- Characterization $\mathfrak{B}(\gamma) = -1 \iff \gamma = \pm a$ (`eq:B(gamma)=-1`). -/
theorem hitProdB_eq_neg_one_iff {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) {γ : ℂ} :
    hitProdB qPlus qMinus γ = -1 ↔ γ = bandInner qPlus qMinus ∨ γ = -bandInner qPlus qMinus := by
  have hqm_ne : (qmean qPlus qMinus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (qmean_pos hp hm).ne'
  have hc_ne : ((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (by positivity : 0 < ((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)).ne'
  have ha_u₁ : ((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1) * (bandInner qPlus qMinus : ℂ) ^ 2 =
      ((qPlus : ℂ) + (qMinus : ℂ)) - 2 * (qmean qPlus qMinus : ℂ) := by
    exact_mod_cast (show ((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1) * bandInner qPlus qMinus ^ 2 =
        (qPlus : ℝ) + (qMinus : ℝ) - 2 * qmean qPlus qMinus by
      rw [mul_bandInner_sq_real, qmean_def, Real.sqrt_mul (Nat.cast_nonneg _)]
      linear_combination
        Real.sq_sqrt (Nat.cast_nonneg qPlus) + Real.sq_sqrt (Nat.cast_nonneg qMinus))
  constructor
  · intro hB
    have hBt : hitProdBTilde qPlus qMinus γ = -1 := by
      have hm1 := hitProdB_mul_tilde hp hm γ
      rw [hB, neg_one_mul, neg_eq_iff_eq_neg] at hm1; exact hm1
    have hcut0 := cutRoot_eq_zero_of_hitProdB_eq_self hp hm (hBt.trans hB.symm)
    rw [hitProdB_eq, hcut0, sub_zero,
      div_eq_iff (mul_ne_zero two_ne_zero hqm_ne), neg_one_mul] at hB
    have hΓ : gammaSqParam qPlus qMinus γ =
        ((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1) * (bandInner qPlus qMinus : ℂ) ^ 2 := by
      rw [ha_u₁]; linear_combination hB
    rw [gammaSqParam_def] at hΓ; exact sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hc_ne hΓ)
  · intro hγ
    rw [hitProdB_eq, cutRoot_eq_zero_iff.mpr (Or.inr (Or.inr hγ)), sub_zero, gammaSqParam_def,
      sq_eq_sq_iff_eq_or_eq_neg.mpr hγ, ha_u₁]; field_simp [hqm_ne]; ring

/-- Branch coincidence $\mathfrak{B}(\gamma) = \widetilde{\mathfrak{B}}(\gamma)$ holds if and only
if $\mathfrak{B}(\gamma) = \pm 1$. -/
theorem hitProdB_eq_tilde_iff {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) {γ : ℂ} :
    hitProdB qPlus qMinus γ = hitProdBTilde qPlus qMinus γ ↔
      hitProdB qPlus qMinus γ = 1 ∨ hitProdB qPlus qMinus γ = -1 := by
  rw [← sq_eq_one_iff, sq]; refine ⟨fun h ↦ by nth_rw 2 [h]; exact hitProdB_mul_tilde hp hm γ,
    fun h ↦ let hm1 := hitProdB_mul_tilde hp hm γ
      mul_left_cancel₀ (fun h0 ↦ by simp [h0] at hm1) (h.trans hm1.symm)⟩

/-- Global contraction $\|\mathfrak{B}(\gamma)\| \le 1$ on all of $\mathbb{C}$. -/
theorem norm_hitProdB_le_one {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) (γ : ℂ) :
    ‖hitProdB qPlus qMinus γ‖ ≤ 1 := by
  by_cases him : γ.im = 0
  · by_cases hmem : |γ.re| ∈ Set.Icc (bandInner qPlus qMinus) (bandOuter qPlus qMinus)
    · rw [show γ = (γ.re : ℂ) from Complex.ext rfl him,
        norm_hitProdB_eq_one_of_mem_band hp hm hmem]
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
      exact (norm_hitProdB_lt_one_off_band hp hm (Or.inr hmem)).le
  · exact (norm_hitProdB_lt_one_off_band hp hm (Or.inl him)).le

/-- Exact characterization of the unit-modulus locus $\|\mathfrak{B}(\gamma)\| = 1$: it is
precisely the real two-band set $[-b, -a] \cup [a, b]$. -/
theorem norm_hitProdB_eq_one_iff {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) {γ : ℂ} :
    ‖hitProdB qPlus qMinus γ‖ = 1 ↔
      γ.im = 0 ∧ |γ.re| ∈ Set.Icc (bandInner qPlus qMinus) (bandOuter qPlus qMinus) := by
  refine ⟨fun h1 ↦ ?_, fun ⟨him, hmem⟩ ↦ ?_⟩
  · by_contra hnot
    rcases not_and_or.mp hnot with him | hmem
    · exact (norm_hitProdB_lt_one_off_band hp hm (Or.inl him)).ne h1
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
      exact (norm_hitProdB_lt_one_off_band hp hm (Or.inr hmem)).ne h1
  · rw [show γ = (γ.re : ℂ) from Complex.ext rfl him,
      norm_hitProdB_eq_one_of_mem_band hp hm hmem]

private lemma endpoint_ratio_sqrt_eq {qPlus qMinus : ℕ} (hp : 0 < qPlus) {t : ℝ} (ht : t ≠ 0) :
    (2 * Real.sqrt qPlus * t) / (2 * (qPlus : ℝ) * ((qMinus : ℝ) + 1) *
        (t / Real.sqrt (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)))) =
      Real.sqrt (((qPlus : ℝ) + 1) / ((qPlus : ℝ) * ((qMinus : ℝ) + 1))) := by
  rw [Real.sqrt_mul (by positivity : 0 ≤ (qPlus : ℝ) + 1),
    Real.sqrt_div (by positivity : 0 ≤ (qPlus : ℝ) + 1), Real.sqrt_mul (Nat.cast_nonneg qPlus)]
  field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)).ne', ht,
    (Real.sqrt_pos.mpr (by positivity : 0 < (qMinus : ℝ) + 1)).ne', (Nat.cast_pos.mpr hp).ne']
  rw [Real.sq_sqrt (Nat.cast_nonneg qPlus), Real.sq_sqrt (by positivity : 0 ≤ (qMinus : ℝ) + 1)]

/-- Explicit value of $F^-(b)$ at the outer spectral endpoint $b$. -/
theorem genHitMinus_bandOuter {qPlus qMinus : ℕ} (hp : 0 < qPlus) :
    genHitMinus qPlus qMinus (bandOuter qPlus qMinus) =
      Real.sqrt (((qPlus : ℝ) + 1) / ((qPlus : ℝ) * ((qMinus : ℝ) + 1))) := by
  have hΓ : gammaSqParam qPlus qMinus (bandOuter qPlus qMinus) =
      (((Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 : ℝ) : ℂ) := by
    rw [gammaSqParam_ofReal, gammaSqParamReal_def, mul_bandOuter_sq_real]
  rw [genHitMinus_def, cutRoot_eq_zero_iff.mpr (Or.inl rfl), sub_zero, hΓ, bandOuter_def]
  have hnum : (Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 + ((qPlus : ℝ) - (qMinus : ℝ)) =
      2 * Real.sqrt qPlus * (Real.sqrt qPlus + Real.sqrt qMinus) := by
    linear_combination -Real.sq_sqrt (Nat.cast_nonneg qPlus) + Real.sq_sqrt (Nat.cast_nonneg qMinus)
  have hsum_pos : 0 < Real.sqrt qPlus + Real.sqrt qMinus :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)) (Real.sqrt_nonneg _)
  have hr := endpoint_ratio_sqrt_eq (qMinus := qMinus) hp hsum_pos.ne'
  rw [← hnum] at hr; exact_mod_cast hr

/-- Explicit value of $F^+(b)$ at the outer spectral endpoint $b$. -/
theorem genHitPlus_bandOuter {qPlus qMinus : ℕ} (hm : 0 < qMinus) :
    genHitPlus qPlus qMinus (bandOuter qPlus qMinus) =
      Real.sqrt (((qMinus : ℝ) + 1) / ((qMinus : ℝ) * ((qPlus : ℝ) + 1))) := by
  rw [← genHitMinus_eq_genHitPlus_swap, bandOuter_swap, genHitMinus_bandOuter hm]

/-- Explicit value of $F^-(a)$ at the inner spectral endpoint $a$ when $q_+ \neq q_-$. -/
theorem genHitMinus_bandInner {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hne : qPlus ≠ qMinus) :
    genHitMinus qPlus qMinus (bandInner qPlus qMinus) =
      (if qMinus < qPlus then (1 : ℂ) else -1) *
        Real.sqrt (((qPlus : ℝ) + 1) / ((qPlus : ℝ) * ((qMinus : ℝ) + 1))) := by
  have hΓ : gammaSqParam qPlus qMinus (bandInner qPlus qMinus) =
      (((Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 : ℝ) : ℂ) := by
    rw [gammaSqParam_ofReal, gammaSqParamReal_def, mul_bandInner_sq_real]
  rw [genHitMinus_def, cutRoot_eq_zero_iff.mpr (Or.inr (Or.inr (Or.inl rfl))), sub_zero, hΓ,
    bandInner_def]
  have hnum : (Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 + ((qPlus : ℝ) - (qMinus : ℝ)) =
      2 * Real.sqrt qPlus * (Real.sqrt qPlus - Real.sqrt qMinus) := by
    linear_combination -Real.sq_sqrt (Nat.cast_nonneg qPlus) + Real.sq_sqrt (Nat.cast_nonneg qMinus)
  split_ifs with hgt
  · have hdiff_pos : 0 < Real.sqrt qPlus - Real.sqrt qMinus :=
      sub_pos.mpr (Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (Nat.cast_lt.mpr hgt))
    have hpos_eq : ((Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 + ((qPlus : ℝ) - (qMinus : ℝ))) /
        (2 * (qPlus : ℝ) * ((qMinus : ℝ) + 1) * (|Real.sqrt qPlus - Real.sqrt qMinus| /
          Real.sqrt (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)))) =
        Real.sqrt (((qPlus : ℝ) + 1) / ((qPlus : ℝ) * ((qMinus : ℝ) + 1))) := by
      rw [hnum, abs_of_pos hdiff_pos, endpoint_ratio_sqrt_eq hp hdiff_pos.ne']
    rw [one_mul]; exact_mod_cast hpos_eq
  · have hlt : qPlus < qMinus := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hgt) hne
    have hdiff_pos : 0 < Real.sqrt qMinus - Real.sqrt qPlus :=
      sub_pos.mpr (Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (Nat.cast_lt.mpr hlt))
    have hneg_eq : ((Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 + ((qPlus : ℝ) - (qMinus : ℝ))) /
        (2 * (qPlus : ℝ) * ((qMinus : ℝ) + 1) * (|Real.sqrt qPlus - Real.sqrt qMinus| /
          Real.sqrt (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)))) =
        -Real.sqrt (((qPlus : ℝ) + 1) / ((qPlus : ℝ) * ((qMinus : ℝ) + 1))) := by
      rw [hnum, abs_sub_comm, abs_of_pos hdiff_pos, ← endpoint_ratio_sqrt_eq hp hdiff_pos.ne']; ring
    rw [neg_one_mul, ← Complex.ofReal_neg]; exact_mod_cast hneg_eq

/-- Explicit value of $F^+(a)$ at the inner spectral endpoint $a$ when $q_+ \neq q_-$. -/
theorem genHitPlus_bandInner {qPlus qMinus : ℕ} (hm : 0 < qMinus) (hne : qPlus ≠ qMinus) :
    genHitPlus qPlus qMinus (bandInner qPlus qMinus) =
      (if qMinus < qPlus then (-1 : ℂ) else 1) *
        Real.sqrt (((qMinus : ℝ) + 1) / ((qMinus : ℝ) * ((qPlus : ℝ) + 1))) := by
  rw [← genHitMinus_eq_genHitPlus_swap, bandInner_swap, genHitMinus_bandInner hm hne.symm]
  congr 1; split_ifs with h1 h2 h2
  · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  · rfl
  · rfl
  · exact absurd (Nat.le_antisymm (Nat.le_of_not_lt h1) (Nat.le_of_not_lt h2)) hne.symm

end BandEndpoints

/-! ### 4. Normalized Parameter `deltaParam` and Spectral Ellipse `sigmaEllipse` -/

section SpectralEllipse

/-- Normalized affine spectral variable
$\delta(w) = ((q_+ + 1)(q_- + 1)w - (q_+ + q_-)) / (2\mathfrak{q})$ (`eq:qmean_Fmean`). -/
noncomputable def deltaParam (qPlus qMinus : ℕ) (w : ℂ) : ℂ :=
  ((((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1)) * w - ((qPlus : ℂ) + (qMinus : ℂ))) /
    (2 * (qmean qPlus qMinus : ℂ))

/-- Definitional unfolding of `deltaParam`. -/
theorem deltaParam_def (qPlus qMinus : ℕ) (w : ℂ) : deltaParam qPlus qMinus w =
    ((((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1)) * w - ((qPlus : ℂ) + (qMinus : ℂ))) /
      (2 * (qmean qPlus qMinus : ℂ)) := by rfl

/-- Evaluation of `deltaParam` on $\gamma^2$ in terms of `gammaSqParam` (`eq:qmean_Fmean`). -/
theorem deltaParam_sq_eq (qPlus qMinus : ℕ) (γ : ℂ) : deltaParam qPlus qMinus (γ ^ 2) =
    (gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ))) /
      (2 * (qmean qPlus qMinus : ℂ)) := by rw [deltaParam_def, gammaSqParam_def]

/-- Sum identity $\mathfrak{B}(\gamma) + \widetilde{\mathfrak{B}}(\gamma) = 2\delta(\gamma^2)$. -/
theorem hitProdB_add_tilde (qPlus qMinus : ℕ) (γ : ℂ) :
    hitProdB qPlus qMinus γ + hitProdBTilde qPlus qMinus γ =
      2 * deltaParam qPlus qMinus (γ ^ 2) := by
  rw [hitProdB_eq, hitProdBTilde_eq, deltaParam_sq_eq, ← add_div, ← mul_div_assoc]; congr 1; ring

/-- Complex Joukowski-ellipse identity (`eq:the_identity_that_makes_the_spectrum_an_ellipse`):
for $z \neq 0$ and $z + z^{-1} = 2\delta$, we have
$\|z\| + \|z^{-1}\| = \|\delta + 1\| + \|\delta - 1\|$. -/
theorem norm_add_norm_inv_eq_norm_add_one_add_norm_sub_one {δ z : ℂ}
    (hz : z ≠ 0) (hδ : z + z⁻¹ = 2 * δ) : ‖z‖ + ‖z⁻¹‖ = ‖δ + 1‖ + ‖δ - 1‖ := by
  have hz2 : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz
  have hadd : δ + 1 = (z + 1) ^ 2 / (2 * z) := by
    rw [eq_div_iff hz2]; linear_combination -z * hδ + mul_inv_cancel₀ hz
  have hsub : δ - 1 = (z - 1) ^ 2 / (2 * z) := by
    rw [eq_div_iff hz2]; linear_combination -z * hδ + mul_inv_cancel₀ hz
  rw [hadd, hsub, norm_div, norm_div, norm_pow, norm_pow, norm_mul,
    show ‖(2 : ℂ)‖ = 2 by norm_num, ← add_div, add_comm (‖z + 1‖ ^ 2),
    norm_sub_sq_add_norm_add_sq, norm_one, one_pow, norm_inv]
  field_simp [norm_ne_zero_iff.mpr hz]

/-- Exponent $\tau(p) = |2/p - 1|$ governing the $\ell^p$-spectral strip width. -/
noncomputable def tauExp (p : ℝ≥0∞) : ℝ := |2 / p.toReal - 1|

/-- Definitional unfolding of `tauExp`. -/
theorem tauExp_def (p : ℝ≥0∞) : tauExp p = |2 / p.toReal - 1| := by rfl

/-- Nonnegativity $0 \le \tau(p)$. -/
theorem tauExp_nonneg (p : ℝ≥0∞) : 0 ≤ tauExp p := abs_nonneg _

/-- Upper bound $\tau(p) \le 1$ for $1 \le p \le \infty$. -/
theorem tauExp_le_one {p : ℝ≥0∞} (hp : 1 ≤ p) : tauExp p ≤ 1 := by
  rw [tauExp_def]; rcases eq_or_ne p ∞ with rfl | htop
  · simp
  · have hp1 : 1 ≤ p.toReal := by
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).mpr hp
    exact abs_le.mpr ⟨by linarith [show 0 ≤ 2 / p.toReal by positivity],
      by linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 2) hp1]⟩

/-- At $p = 2$, $\tau(2) = 0$. -/
@[simp] theorem tauExp_two : tauExp 2 = 0 := by rw [tauExp_def, ENNReal.toReal_ofNat]; norm_num

/-- At $p = 1$, $\tau(1) = 1$. -/
@[simp] theorem tauExp_one : tauExp 1 = 1 := by rw [tauExp_def, ENNReal.toReal_one]; norm_num

/-- At $p = \infty$, $\tau(\infty) = 1$. -/
@[simp] theorem tauExp_top : tauExp ∞ = 1 := by rw [tauExp_def, ENNReal.toReal_top]; norm_num

/-- Strict positivity $0 < \tau(p)$ for $1 \le p$ with $p \neq 2$. -/
theorem tauExp_pos_of_ne_two {p : ℝ≥0∞} (hp : 1 ≤ p) (hne : p ≠ 2) : 0 < tauExp p := by
  rcases eq_or_ne p ∞ with rfl | htop
  · simp
  · rw [tauExp_def, abs_pos, sub_ne_zero]; intro heq
    have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' htop
    have hpr2 : p.toReal = 2 := by linarith [(div_eq_iff hpr_pos.ne').mp heq]
    exact hne (by rw [← ENNReal.ofReal_toReal htop, hpr2]; norm_num)

/-- Duality invariance $\tau(p) = \tau(q)$ for Hölder conjugate exponents $p, q \in [1, \infty]$. -/
theorem tauExp_holderConjugate {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] :
    tauExp p = tauExp q := by
  have hconj : p⁻¹ + q⁻¹ = 1 := ENNReal.holderConjugate_iff.mp ‹_›
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp only [ENNReal.inv_top, zero_add] at hconj
    rw [ENNReal.inv_eq_one.mp hconj, tauExp_top, tauExp_one]
  rcases eq_or_ne q ∞ with rfl | hq_top
  · simp only [ENNReal.inv_top, add_zero] at hconj
    rw [ENNReal.inv_eq_one.mp hconj, tauExp_one, tauExp_top]
  have hreal := ENNReal.HolderConjugate.toReal_of_ne_top (p := p) (q := q) hp_top hq_top
  have hsum : p.toReal⁻¹ + q.toReal⁻¹ = 1 := by simpa using hreal.inv_add_inv_eq_inv
  rw [tauExp_def, tauExp_def, show 2 / q.toReal - 1 = -(2 / p.toReal - 1) by
    rw [div_eq_mul_inv, div_eq_mul_inv]; linear_combination 2 * hsum, abs_neg]

/-- Center $\eta = (q_+ + q_-)/((q_+ + 1)(q_- + 1))$ of $\Sigma_p$ (`prop:spectrum_of_M1^2`). -/
noncomputable def sigmaCenter (qPlus qMinus : ℕ) : ℝ :=
  ((qPlus : ℝ) + (qMinus : ℝ)) / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))

/-- Definitional unfolding of `sigmaCenter`. -/
theorem sigmaCenter_def (qPlus qMinus : ℕ) : sigmaCenter qPlus qMinus =
    ((qPlus : ℝ) + (qMinus : ℝ)) / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) := by rfl

/-- Horizontal semi-major axis $\alpha$ of $\Sigma_p$ (`prop:spectrum_of_M1^2`). -/
noncomputable def sigmaSemiMajor (qPlus qMinus : ℕ) (p : ℝ≥0∞) : ℝ :=
  ((qmean qPlus qMinus) ^ (1 + tauExp p) + (qmean qPlus qMinus) ^ (1 - tauExp p)) /
    (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))

/-- Definitional unfolding of `sigmaSemiMajor`. -/
theorem sigmaSemiMajor_def (qPlus qMinus : ℕ) (p : ℝ≥0∞) : sigmaSemiMajor qPlus qMinus p =
    ((qmean qPlus qMinus) ^ (1 + tauExp p) + (qmean qPlus qMinus) ^ (1 - tauExp p)) /
      (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) := by rfl

/-- Vertical semi-minor axis $\beta$ of $\Sigma_p$ (`prop:spectrum_of_M1^2`). -/
noncomputable def sigmaSemiMinor (qPlus qMinus : ℕ) (p : ℝ≥0∞) : ℝ :=
  ((qmean qPlus qMinus) ^ (1 + tauExp p) - (qmean qPlus qMinus) ^ (1 - tauExp p)) /
    (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))

/-- Definitional unfolding of `sigmaSemiMinor`. -/
theorem sigmaSemiMinor_def (qPlus qMinus : ℕ) (p : ℝ≥0∞) : sigmaSemiMinor qPlus qMinus p =
    ((qmean qPlus qMinus) ^ (1 + tauExp p) - (qmean qPlus qMinus) ^ (1 - tauExp p)) /
      (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) := by rfl

/-- Elliptical region $\Sigma_p = \{w \in \mathbb{C} : \|\delta(w) + 1\| + \|\delta(w) - 1\| \le
\mathfrak{q}^{\tau(p)} + \mathfrak{q}^{-\tau(p)}\}$ (`prop:spectra`, `eq:spectrum_of_M1^2`). -/
def sigmaEllipse (qPlus qMinus : ℕ) (p : ℝ≥0∞) : Set ℂ :=
  {w : ℂ | ‖deltaParam qPlus qMinus w + 1‖ + ‖deltaParam qPlus qMinus w - 1‖ ≤
    (qmean qPlus qMinus) ^ tauExp p + (qmean qPlus qMinus) ^ (-tauExp p)}

/-- Definitional unfolding of `sigmaEllipse`. -/
theorem sigmaEllipse_def (qPlus qMinus : ℕ) (p : ℝ≥0∞) : sigmaEllipse qPlus qMinus p =
    {w : ℂ | ‖deltaParam qPlus qMinus w + 1‖ + ‖deltaParam qPlus qMinus w - 1‖ ≤
      (qmean qPlus qMinus) ^ tauExp p + (qmean qPlus qMinus) ^ (-tauExp p)} := by rfl

private lemma one_le_qmean {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) :
    1 ≤ qmean qPlus qMinus := by
  rw [qmean_def, Real.le_sqrt zero_le_one (by positivity), one_pow]
  exact_mod_cast le_trans hp (Nat.le_mul_of_pos_right qPlus hm)

private lemma add_inv_le_iff_Icc {t c : ℝ} (ht : 0 < t) (hc : 1 ≤ c) :
    t + t⁻¹ ≤ c + c⁻¹ ↔ c⁻¹ ≤ t ∧ t ≤ c := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hcinv_le : c⁻¹ ≤ c := (inv_le_one_of_one_le₀ hc).trans hc
  have hfac : (t + t⁻¹) - (c + c⁻¹) = (t - c) * (t - c⁻¹) / t := by
    field_simp [ht.ne', hc0.ne']; ring
  constructor
  · intro h
    have hle0 : (t - c) * (t - c⁻¹) ≤ 0 :=
      (div_nonpos_iff.mp (by linarith : (t - c) * (t - c⁻¹) / t ≤ 0)).resolve_left
        (fun h1 ↦ absurd ht (not_lt.mpr h1.2)) |>.1
    refine ⟨?_, ?_⟩ <;> by_contra hlt <;> push Not at hlt
    · linarith [mul_pos_of_neg_of_neg (by linarith : t - c < 0) (by linarith : t - c⁻¹ < 0)]
    · linarith [mul_pos (by linarith : 0 < t - c) (by linarith : 0 < t - c⁻¹)]
  · rintro ⟨h1, h2⟩
    linarith [div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith : t - c ≤ 0) (by linarith : 0 ≤ t - c⁻¹)) ht.le]

/-- Equivalence between $\gamma^2 \in \Sigma_p$ and
$\mathfrak{q}^{-\tau(p)} \le \|\mathfrak{B}(\gamma)\| \le \mathfrak{q}^{\tau(p)}$
(`prop:spectra`). -/
theorem sq_mem_sigmaEllipse_iff_norm_hitProdB_Icc {qPlus qMinus : ℕ}
    (hp : 0 < qPlus) (hm : 0 < qMinus) {p : ℝ≥0∞} {γ : ℂ} :
    γ ^ 2 ∈ sigmaEllipse qPlus qMinus p ↔
      (qmean qPlus qMinus) ^ (-tauExp p) ≤ ‖hitProdB qPlus qMinus γ‖ ∧
        ‖hitProdB qPlus qMinus γ‖ ≤ (qmean qPlus qMinus) ^ tauExp p := by
  have hmul := hitProdB_mul_tilde hp hm γ
  have hz_ne : hitProdB qPlus qMinus γ ≠ 0 := fun h0 ↦ by simp [h0] at hmul
  have hsum := hitProdB_add_tilde qPlus qMinus γ
  rw [← inv_eq_of_mul_eq_one_right hmul] at hsum
  rw [sigmaEllipse_def, Set.mem_ofPred_eq,
    ← norm_add_norm_inv_eq_norm_add_one_add_norm_sub_one hz_ne hsum, norm_inv,
    Real.rpow_neg (qmean_nonneg qPlus qMinus) (tauExp p)]
  exact add_inv_le_iff_Icc (norm_pos_iff.mpr hz_ne)
    (Real.one_le_rpow (one_le_qmean hp hm) (tauExp_nonneg p))

/-- Branch invariance (`prop:spectra`): $\gamma^2 \in \Sigma_p$ is equivalent to the same bound on
$\|\widetilde{\mathfrak{B}}(\gamma)\|$. -/
theorem sq_mem_sigmaEllipse_iff_norm_hitProdBTilde_Icc {qPlus qMinus : ℕ}
    (hp : 0 < qPlus) (hm : 0 < qMinus) {p : ℝ≥0∞} {γ : ℂ} :
    γ ^ 2 ∈ sigmaEllipse qPlus qMinus p ↔
      (qmean qPlus qMinus) ^ (-tauExp p) ≤ ‖hitProdBTilde qPlus qMinus γ‖ ∧
        ‖hitProdBTilde qPlus qMinus γ‖ ≤ (qmean qPlus qMinus) ^ tauExp p := by
  have hmul := hitProdB_mul_tilde hp hm γ
  have hz_pos : 0 < ‖hitProdB qPlus qMinus γ‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hmul
  have hc_pos : 0 < (qmean qPlus qMinus) ^ tauExp p :=
    zero_lt_one.trans_le (Real.one_le_rpow (one_le_qmean hp hm) (tauExp_nonneg p))
  rw [sq_mem_sigmaEllipse_iff_norm_hitProdB_Icc hp hm,
    show ‖hitProdBTilde qPlus qMinus γ‖ = ‖hitProdB qPlus qMinus γ‖⁻¹ by
      rw [← norm_inv, inv_eq_of_mul_eq_one_right hmul],
    Real.rpow_neg (qmean_nonneg qPlus qMinus) (tauExp p),
    inv_le_inv₀ hc_pos hz_pos, inv_le_comm₀ hz_pos hc_pos, and_comm]

/-- Simplified criterion $\gamma^2 \in \Sigma_p \iff \mathfrak{q}^{-\tau(p)} \le \|\mathfrak{B}\|$
(`prop:spectra`). -/
theorem sq_mem_sigmaEllipse_iff_norm_hitProdB {qPlus qMinus : ℕ}
    (hp : 0 < qPlus) (hm : 0 < qMinus) {p : ℝ≥0∞} {γ : ℂ} :
    γ ^ 2 ∈ sigmaEllipse qPlus qMinus p ↔
      (qmean qPlus qMinus) ^ (-tauExp p) ≤ ‖hitProdB qPlus qMinus γ‖ := by
  rw [sq_mem_sigmaEllipse_iff_norm_hitProdB_Icc hp hm, and_iff_left_iff_imp]
  exact fun _ ↦ (norm_hitProdB_le_one hp hm γ).trans
    (Real.one_le_rpow (one_le_qmean hp hm) (tauExp_nonneg p))

private lemma deltaParam_re (qPlus qMinus : ℕ) (w : ℂ) : (deltaParam qPlus qMinus w).re =
    ((((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) * w.re - ((qPlus : ℝ) + (qMinus : ℝ))) /
      (2 * qmean qPlus qMinus) := by
  rw [deltaParam_def,
    show 2 * (qmean qPlus qMinus : ℂ) = ((2 * qmean qPlus qMinus : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_re]; congr 1; simp [Complex.mul_re]

private lemma deltaParam_im (qPlus qMinus : ℕ) (w : ℂ) : (deltaParam qPlus qMinus w).im =
    ((((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) * w.im) / (2 * qmean qPlus qMinus) := by
  rw [deltaParam_def,
    show 2 * (qmean qPlus qMinus : ℂ) = ((2 * qmean qPlus qMinus : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_im]; congr 1; simp [Complex.mul_im]

/-- Degeneration of $\Sigma_2$ to the real focal segment $[a^2, b^2]$ (`prop:spectrum_of_M1^2`). -/
theorem sigmaEllipse_two_eq {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) :
    sigmaEllipse qPlus qMinus 2 = {w : ℂ | w.im = 0 ∧
      w.re ∈ Set.Icc (bandInner qPlus qMinus ^ 2) (bandOuter qPlus qMinus ^ 2)} := by
  ext w
  rw [sigmaEllipse_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq, tauExp_two, neg_zero, Real.rpow_zero,
    show (1 : ℝ) + 1 = 2 by norm_num]
  set δ := deltaParam qPlus qMinus w
  have hqm_pos : 0 < qmean qPlus qMinus := qmean_pos hp hm
  have hc_pos : 0 < ((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1) := by positivity
  have ha_sq : bandInner qPlus qMinus ^ 2 = ((qPlus : ℝ) + (qMinus : ℝ) - 2 * qmean qPlus qMinus) /
      (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) := by
    rw [bandInner_sq, qmean_def, Real.sqrt_mul (Nat.cast_nonneg _)]; congr 1
    linear_combination Real.sq_sqrt (Nat.cast_nonneg qPlus) + Real.sq_sqrt (Nat.cast_nonneg qMinus)
  have hb_sq : bandOuter qPlus qMinus ^ 2 = ((qPlus : ℝ) + (qMinus : ℝ) + 2 * qmean qPlus qMinus) /
      (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) := by
    rw [bandOuter_sq, qmean_def, Real.sqrt_mul (Nat.cast_nonneg _)]; congr 1
    linear_combination Real.sq_sqrt (Nat.cast_nonneg qPlus) + Real.sq_sqrt (Nat.cast_nonneg qMinus)
  have hfocal : ‖δ + 1‖ + ‖δ - 1‖ ≤ 2 ↔ δ.im = 0 ∧ -1 ≤ δ.re ∧ δ.re ≤ 1 := by
    refine ⟨fun hle ↦ ?_, fun ⟨him0, hge, hle⟩ ↦ ?_⟩
    · have hre1 : |δ.re + 1| ≤ ‖δ + 1‖ := by simpa using Complex.abs_re_le_norm (δ + 1)
      have hre2 : |δ.re - 1| ≤ ‖δ - 1‖ := by simpa using Complex.abs_re_le_norm (δ - 1)
      have him0 : δ.im = 0 := by
        by_contra him
        have hsq_lt : (δ.re + 1) ^ 2 < ‖δ + 1‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp
          nlinarith [sq_pos_of_ne_zero him]
        have hlt1 : |δ.re + 1| < ‖δ + 1‖ := by
          nlinarith [norm_nonneg (δ + 1), abs_nonneg (δ.re + 1), sq_abs (δ.re + 1)]
        linarith [le_abs_self (δ.re + 1), neg_le_abs (δ.re - 1)]
      exact ⟨him0, by linarith [neg_le_abs (δ.re + 1), neg_le_abs (δ.re - 1)],
        by linarith [le_abs_self (δ.re + 1), le_abs_self (δ.re - 1)]⟩
    · rw [show δ = (δ.re : ℂ) from Complex.ext rfl him0,
        show (δ.re : ℂ) + 1 = ((δ.re + 1 : ℝ) : ℂ) by push_cast; rfl,
        show (δ.re : ℂ) - 1 = ((δ.re - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
  rw [hfocal, Set.mem_Icc, ha_sq, hb_sq, deltaParam_im, deltaParam_re, div_eq_zero_iff,
    or_iff_left (by positivity : 2 * qmean qPlus qMinus ≠ 0), mul_eq_zero_iff_left hc_pos.ne',
    le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), div_le_iff₀ hc_pos,
    le_div_iff₀ hc_pos]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (abs_le_of_sq_le_sq' h hb).2

private lemma focal_le_iff_cartesian {δ : ℂ} {A B : ℝ}
    (hA : 1 < A) (hB : 0 < B) (hAB : A ^ 2 - B ^ 2 = 1) :
    ‖δ + 1‖ + ‖δ - 1‖ ≤ 2 * A ↔ (δ.re / A) ^ 2 + (δ.im / B) ^ 2 ≤ 1 := by
  set x := δ.re; set y := δ.im; set r₁ := ‖δ + 1‖; set r₂ := ‖δ - 1‖
  have hr₁_sq : r₁ ^ 2 = (x + 1) ^ 2 + y ^ 2 := by
    dsimp only [r₁]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [x, y]; ring
  have hr₂_sq : r₂ ^ 2 = (x - 1) ^ 2 + y ^ 2 := by
    dsimp only [r₂]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [x, y]; ring
  have hA0 : 0 < A := zero_lt_one.trans hA
  rw [div_pow, div_pow, div_add_div _ _ (sq_pos_of_pos hA0).ne' (sq_pos_of_pos hB).ne',
    div_le_one (by positivity : 0 < A ^ 2 * B ^ 2)]
  have hid2 : (A ^ 2 - x) ^ 2 - (A * r₂) ^ 2 = A ^ 2 * B ^ 2 - (x ^ 2 * B ^ 2 + A ^ 2 * y ^ 2) := by
    rw [mul_pow, hr₂_sq]; linear_combination (A ^ 2 - x ^ 2) * hAB
  constructor
  · intro hsum
    have hsq1 : r₁ ^ 2 ≤ (2 * A - r₂) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    have hAr₂ : A * r₂ ≤ A ^ 2 - x := by
      have : 4 * (A * r₂ - (A ^ 2 - x)) = r₁ ^ 2 - (2 * A - r₂) ^ 2 := by
        rw [hr₁_sq, show (2 * A - r₂) ^ 2 = 4 * A ^ 2 - 4 * A * r₂ + r₂ ^ 2 by ring, hr₂_sq]; ring
      linarith
    linarith [pow_le_pow_left₀ (mul_nonneg hA0.le (norm_nonneg _)) hAr₂ 2]
  · intro hcart
    have hx_sq : |x| ^ 2 ≤ A ^ 2 := by
      rw [sq_abs]; refine sub_nonpos.mp (nonpos_of_mul_nonpos_left ?_ (sq_pos_of_pos hB))
      linarith [mul_nonneg (sq_nonneg A) (sq_nonneg y)]
    have hx_le : |x| ≤ A := le_of_sq_le_sq_nonneg hA0.le hx_sq
    have hA2_gt_A : A < A ^ 2 := by nlinarith
    have hAr₁_sq : (A * r₁) ^ 2 ≤ (A ^ 2 + x) ^ 2 := by
      have : (A ^ 2 + x) ^ 2 - (A * r₁) ^ 2 = A ^ 2 * B ^ 2 - (x ^ 2 * B ^ 2 + A ^ 2 * y ^ 2) := by
        rw [mul_pow, hr₁_sq]; linear_combination (A ^ 2 - x ^ 2) * hAB
      linarith
    have hAr₁ := le_of_sq_le_sq_nonneg (by linarith [neg_le_abs x]) hAr₁_sq
    have hAr₂ := le_of_sq_le_sq_nonneg (by linarith [le_abs_self x])
      (by linarith : (A * r₂) ^ 2 ≤ (A ^ 2 - x) ^ 2)
    exact le_of_mul_le_mul_left (by linarith : A * (r₁ + r₂) ≤ A * (2 * A)) hA0

/-- Cartesian equation of the spectral ellipse $\Sigma_p$ for $1 < q_+, q_-$ and $1 \le p \neq 2$
(`prop:spectrum_of_M1^2`). -/
theorem mem_sigmaEllipse_iff_cartesian {qPlus qMinus : ℕ}
    (hp : 1 < qPlus) (hm : 1 < qMinus) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hne : p ≠ 2) {w : ℂ} :
    w ∈ sigmaEllipse qPlus qMinus p ↔
      ((w.re - sigmaCenter qPlus qMinus) / sigmaSemiMajor qPlus qMinus p) ^ 2 +
        (w.im / sigmaSemiMinor qPlus qMinus p) ^ 2 ≤ 1 := by
  have hqm_gt1 : 1 < qmean qPlus qMinus := by
    rw [qmean_def, Real.lt_sqrt zero_le_one, one_pow]
    exact_mod_cast lt_of_lt_of_le hp (Nat.le_mul_of_pos_right qPlus (zero_lt_one.trans hm))
  have hqm_pos : 0 < qmean qPlus qMinus := zero_lt_one.trans hqm_gt1
  set u : ℝ := (qmean qPlus qMinus) ^ tauExp p
  have hu_gt1 : 1 < u := Real.one_lt_rpow hqm_gt1 (tauExp_pos_of_ne_two hp1 hne)
  have hu_pos : 0 < u := zero_lt_one.trans hu_gt1
  have hu_inv : (qmean qPlus qMinus) ^ (-tauExp p) = u⁻¹ := Real.rpow_neg hqm_pos.le (tauExp p)
  set A : ℝ := (u + u⁻¹) / 2; set B : ℝ := (u - u⁻¹) / 2
  have hB_pos : 0 < B := by dsimp only [B]; linarith [inv_lt_one_of_one_lt₀ hu_gt1]
  have hA_gt1 : 1 < A := by
    have : A - 1 = (u - 1) ^ 2 / (2 * u) := by dsimp only [A]; field_simp [hu_pos.ne']; ring
    linarith [div_pos (sq_pos_of_pos (by linarith : 0 < u - 1)) (by positivity : 0 < 2 * u)]
  have hAB : A ^ 2 - B ^ 2 = 1 := by dsimp only [A, B]; field_simp [hu_pos.ne']; ring
  have hc_pos : 0 < ((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1) := by positivity
  have hrpow_add : (qmean qPlus qMinus) ^ (1 + tauExp p) = qmean qPlus qMinus * u := by
    rw [Real.rpow_add hqm_pos, Real.rpow_one]
  have hrpow_sub : (qmean qPlus qMinus) ^ (1 - tauExp p) = qmean qPlus qMinus * u⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hqm_pos, Real.rpow_one, hu_inv]
  have hα : sigmaSemiMajor qPlus qMinus p =
      (2 * qmean qPlus qMinus * A) / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) := by
    rw [sigmaSemiMajor_def, hrpow_add, hrpow_sub]; dsimp only [A]; ring
  have hβ : sigmaSemiMinor qPlus qMinus p =
      (2 * qmean qPlus qMinus * B) / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) := by
    rw [sigmaSemiMinor_def, hrpow_add, hrpow_sub]; dsimp only [B]; ring
  have hδ_re_div : (deltaParam qPlus qMinus w).re / A =
      (w.re - sigmaCenter qPlus qMinus) / sigmaSemiMajor qPlus qMinus p := by
    rw [deltaParam_re, sigmaCenter_def, hα]
    field_simp [hqm_pos.ne', hc_pos.ne', (zero_lt_one.trans hA_gt1).ne']
  have hδ_im_div : (deltaParam qPlus qMinus w).im / B = w.im / sigmaSemiMinor qPlus qMinus p := by
    rw [deltaParam_im, hβ]; field_simp [hqm_pos.ne', hc_pos.ne', hB_pos.ne']
  rw [sigmaEllipse_def, Set.mem_ofPred_eq, show (qmean qPlus qMinus) ^ tauExp p +
      (qmean qPlus qMinus) ^ (-tauExp p) = 2 * A by rw [hu_inv]; dsimp only [A]; ring,
    focal_le_iff_cartesian hA_gt1 hB_pos hAB, hδ_re_div, hδ_im_div]

/-- Closedness of the spectral ellipse $\Sigma_p$ in $\mathbb{C}$. -/
theorem isClosed_sigmaEllipse (qPlus qMinus : ℕ) (p : ℝ≥0∞) :
    IsClosed (sigmaEllipse qPlus qMinus p) := by
  have hd : Continuous (deltaParam qPlus qMinus) := by
    rw [funext (deltaParam_def qPlus qMinus)]; fun_prop
  rw [sigmaEllipse_def]
  exact isClosed_le (((hd.add continuous_const).norm).add ((hd.sub continuous_const).norm))
    continuous_const

/-- Criterion for the origin $0$ to lie in $\Sigma_p$:
$0 \in \Sigma_p \iff \mathfrak{q}^{1 - \tau(p)} \le \min\{q_+, q_-\}$
(`Fig:semi-homogeneous_bounded_spherical_functions`). -/
theorem zero_mem_sigmaEllipse_iff {qPlus qMinus : ℕ}
    (hp : 0 < qPlus) (hm : 0 < qMinus) {p : ℝ≥0∞} :
    (0 : ℂ) ∈ sigmaEllipse qPlus qMinus p ↔
      (qmean qPlus qMinus) ^ (1 - tauExp p) ≤ (min qPlus qMinus : ℝ) := by
  have hqm_pos : 0 < qmean qPlus qMinus := qmean_pos hp hm
  rw [show (0 : ℂ) = (0 : ℂ) ^ 2 by simp, sq_mem_sigmaEllipse_iff_norm_hitProdB hp hm,
    hitProdB_zero_eq hp hm, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    le_div_iff₀ hqm_pos, show (qmean qPlus qMinus) ^ (-tauExp p) * qmean qPlus qMinus =
      (qmean qPlus qMinus) ^ (1 - tauExp p) by
      rw [sub_eq_add_neg, Real.rpow_add hqm_pos, Real.rpow_one, mul_comm], Nat.cast_min]

end SpectralEllipse

end Papers.arxiv_2208_00910
