module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Blas, M. Cerna Maguiña, L. F. dos
   Santos, "Modified AKNS model, Riccati-type pseudo-potential approach and infinite towers of
   quasi-conservation laws", arXiv:2203.14745 (v2), https://arxiv.org/abs/2203.14745, DOI:
   https://doi.org/10.1142/S0217979222500709. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14745.Defs
public import Papers.arxiv_2203_14745.RiccatiTower
public import Papers.arxiv_2203_14745.RiccatiCharges
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# Section 2: Improper Spatial & Spacetime Integrals and Asymptotic Conservation

This module formalizes the improper integrals `∫_{-∞}^∞ dx` and `∫_{-∞}^∞ dt ∫_{-∞}^∞ dx` of
Section 2 (`sec:riccati`, `n1nor`–`charge5a1`) of `arXiv:2203.14745v2` with explicit spatial decay
and integrability hypotheses (guarding Bochner integral totalization):

* Orders `n = 1, 2, 3`: vanishing improper spatial integrals of `∂ₜ ρ` and Leibniz time
  derivatives `d/dt ∫_{-∞}^∞ ρ dx = 0` for field normalization `N`, momentum `P`, and energy
  `H_MNLS` under equal asymptotic flux limits at `±∞`.
* Order `n = 4`: triviality of the fourth-order charge `Q^{(4)} = 0` after subtracting `χ₃ᵗ`
  (`main.tex:626`), improper spatial identity `(d/dt) Q^{(4)}_a = -8 ∫_{-∞}^∞ χ_3 dx`,
  surface-term reduction `-8 ∫_{-∞}^∞ χ_3 dx = -∫_{-∞}^∞ [3 (q̄ q)² X + q̄ q ∂ₓ² X - 3 ∂ₓ q̄ ∂ₓ q`
  `X] dx`, vanishing improper spacetime integrals `∫ dt ∫ dx χ_3 = 0`, and asymptotic
  conservation `Q^{(4)}_a(+∞) = Q^{(4)}_a(-∞)`.
* Order `n = 5`: improper spatial identity `(d/dt) Q^{(5)}_a = ∫_{-∞}^∞ β_1 dx`, vanishing
  improper spacetime integral `∫ dt ∫ dx β_1 = 0`, and asymptotic conservation
  `Q^{(5)}_a(+∞) = Q^{(5)}_a(-∞)`.
* Joint non-vacuity witnesses for spatial improper conservation (smooth `sech` bright 1-soliton
  for `aknsPotential`) and odd spacetime improper integrability (`x exp(-x² - t²)`).

## Main declarations

* `Papers.arxiv_2203_14745.makns_norm_improper_integral`,
  `Papers.arxiv_2203_14745.makns_norm_hasDerivAt`,
  `Papers.arxiv_2203_14745.makns_momentum_improper_integral`,
  `Papers.arxiv_2203_14745.makns_momentum_hasDerivAt`,
  `Papers.arxiv_2203_14745.makns_energy_improper_integral`,
  `Papers.arxiv_2203_14745.makns_energy_hasDerivAt`: exact improper conservation at `n = 1, 2, 3`.
* `Papers.arxiv_2203_14745.makns_order_four_trivial_charge`,
  `Papers.arxiv_2203_14745.chiSeq_three_anomaly_improper_integral`,
  `Papers.arxiv_2203_14745.makns_charge4a_improper_integral`,
  `Papers.arxiv_2203_14745.makns_charge4a_hasDerivAt`,
  `Papers.arxiv_2203_14745.makns_charge5a_improper_integral`,
  `Papers.arxiv_2203_14745.makns_charge5a_hasDerivAt`: fourth- and fifth-order improper
  quasi-conservation laws.
* `Papers.arxiv_2203_14745.spacetime_improper_integral_eq_zero_of_isParityOdd`,
  `Papers.arxiv_2203_14745.spacetime_improper_integral_chiSeq_three_anomaly_eq_zero`,
  `Papers.arxiv_2203_14745.spacetime_improper_integral_chiSeq_three_eq_zero`,
  `Papers.arxiv_2203_14745.spacetime_improper_integral_beta1_eq_zero`,
  `Papers.arxiv_2203_14745.asymptotic_conservation_of_integral_zero`,
  `Papers.arxiv_2203_14745.asymptotic_conservation_charge4a`,
  `Papers.arxiv_2203_14745.asymptotic_conservation_charge5a`: improper spacetime anomaly vanishing
  and asymptotic charge conservation.
-/

public section

namespace Papers.arxiv_2203_14745

open Complex Filter MeasureTheory
open scoped Topology

/-! ### Private Improper Integral & Leibniz Differentiation Helpers -/

private lemma diffX_cd {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1 := differentiableAt_x_of_contDiff hf p

private lemma diffT_cd {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2 := differentiableAt_t_of_contDiff hf p

private lemma daX_comp_rho {F : ℂ → ℂ} {F' : ℂ} {q qb : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hF : HasDerivAt F F' (qb p * q p)) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) :
    DifferentiableAt ℝ (fun y ↦ F (qb (y, p.2) * q (y, p.2))) p.1 :=
  (hF.scomp p.1 ((diffX_cd hqb p).fun_mul (diffX_cd hq p)).hasDerivAt).differentiableAt

private lemma cdX_iter {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (partialX^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => simpa only [Function.iterate_succ_apply'] using contDiff_partialX_infty ih

private lemma improper_integral_partialX_eq_sub {J : ℝ × ℝ → ℂ} {t : ℝ} {L₁ L₂ : ℂ}
    (hJx : ∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ J (y, t)) x)
    (hJ'_int : Integrable (fun x ↦ partialX J (x, t)))
    (hbot : Tendsto (fun x ↦ J (x, t)) atBot (𝓝 L₁))
    (htop : Tendsto (fun x ↦ J (x, t)) atTop (𝓝 L₂)) :
    ∫ x : ℝ, partialX J (x, t) = L₂ - L₁ := by
  refine integral_of_hasDerivAt_of_tendsto (fun x ↦ ?_) hJ'_int hbot htop
  have hd := (hJx x).hasDerivAt
  rwa [← partialX_apply J (x, t)] at hd

private lemma improper_integral_partialT_eq_zero {ρ J : ℝ × ℝ → ℂ} {t : ℝ} {L : ℂ}
    (hJx : ∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ J (y, t)) x)
    (hpde : ∀ x : ℝ, partialT ρ (x, t) = partialX J (x, t))
    (hρ_int : Integrable (fun x ↦ partialT ρ (x, t)))
    (hbot : Tendsto (fun x ↦ J (x, t)) atBot (𝓝 L))
    (htop : Tendsto (fun x ↦ J (x, t)) atTop (𝓝 L)) :
    ∫ x : ℝ, partialT ρ (x, t) = 0 := by
  have hJ'_int : Integrable (fun x ↦ partialX J (x, t)) := by
    simpa only [← funext hpde] using hρ_int
  rw [show (fun x ↦ partialT ρ (x, t)) = fun x ↦ partialX J (x, t) from funext hpde,
    improper_integral_partialX_eq_sub hJx hJ'_int hbot htop, sub_self]

private lemma improper_integral_partialT_eq_source {ρ S J : ℝ × ℝ → ℂ} {t : ℝ} {L : ℂ}
    (hJx : ∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ J (y, t)) x)
    (hpde : ∀ x : ℝ, partialT ρ (x, t) = S (x, t) + partialX J (x, t))
    (hρ_int : Integrable (fun x ↦ partialT ρ (x, t)))
    (hS_int : Integrable (fun x ↦ S (x, t)))
    (hbot : Tendsto (fun x ↦ J (x, t)) atBot (𝓝 L))
    (htop : Tendsto (fun x ↦ J (x, t)) atTop (𝓝 L)) :
    ∫ x : ℝ, partialT ρ (x, t) = ∫ x : ℝ, S (x, t) := by
  have hJ'_eq : (fun x ↦ partialX J (x, t)) = fun x ↦ partialT ρ (x, t) - S (x, t) :=
    funext fun x ↦ by linear_combination -(hpde x)
  have hJ'_int : Integrable (fun x ↦ partialX J (x, t)) := by
    rw [hJ'_eq]; exact hρ_int.sub hS_int
  have hJ_zero : ∫ x : ℝ, partialX J (x, t) = 0 := by
    rw [improper_integral_partialX_eq_sub hJx hJ'_int hbot htop, sub_self]
  rw [show (fun x ↦ partialT ρ (x, t)) = fun x ↦ S (x, t) + partialX J (x, t) from funext hpde,
    integral_add hS_int hJ'_int, hJ_zero, add_zero]

private lemma hasDerivAt_improper_integral_of_dominated {ρ : ℝ × ℝ → ℂ} {t₀ : ℝ} {s : Set ℝ}
    {bound : ℝ → ℝ} (hρ_cont : Continuous ρ)
    (hρt_cont : Continuous (partialT ρ))
    (hρ_diffT : ∀ x t : ℝ, DifferentiableAt ℝ (fun s' ↦ ρ (x, s')) t)
    (hs : s ∈ 𝓝 t₀) (hρ_int : Integrable (fun x ↦ ρ (x, t₀)))
    (hb_int : Integrable bound)
    (h_bound : ∀ x : ℝ, ∀ t ∈ s, ‖partialT ρ (x, t)‖ ≤ bound x) :
    Integrable (fun x ↦ partialT ρ (x, t₀)) ∧
      HasDerivAt (fun t ↦ ∫ x : ℝ, ρ (x, t)) (∫ x : ℝ, partialT ρ (x, t₀)) t₀ := by
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t x ↦ ρ (x, t))
    (F' := fun t x ↦ partialT ρ (x, t)) hs
    (Eventually.of_forall fun t ↦
      (hρ_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    hρ_int
    (hρt_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (ae_of_all _ h_bound) hb_int (ae_of_all _ fun x t _ ↦ ?_)
  have hd := (hρ_diffT x t).hasDerivAt
  rwa [← partialT_apply ρ (x, t)] at hd

/-! ### Improper Spatial Conservation Laws (`n = 1, 2, 3`) -/

/-- Improper spatial integral conservation law for field normalization (`n1nor`):
`∫_{-∞}^∞ ∂ₜ(q̄ q) dx = 0` when `∂ₜ(q̄ q)` is integrable and the flux
`i (q̄ ∂ₓ q - q ∂ₓ q̄)` approaches a common limit `L` as `x → ±∞`. -/
theorem makns_norm_improper_integral {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} {t : ℝ} {L : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hmakns : IsMaknsSolution V' q qb)
    (hint : Integrable (fun x ↦ partialT (fun z ↦ qb z * q z) (x, t)))
    (hbot : Tendsto (fun x ↦ I * (qb (x, t) * partialX q (x, t) -
      q (x, t) * partialX qb (x, t))) atBot (𝓝 L))
    (htop : Tendsto (fun x ↦ I * (qb (x, t) * partialX q (x, t) -
      q (x, t) * partialX qb (x, t))) atTop (𝓝 L)) :
    ∫ x : ℝ, partialT (fun z ↦ qb z * q z) (x, t) = 0 := by
  let J : ℝ × ℝ → ℂ := fun z ↦ I * (qb z * partialX q z - q z * partialX qb z)
  have hJ_cd : ContDiff ℝ (⊤ : ℕ∞) J :=
    contDiff_const.mul ((hqb.mul (contDiff_partialX_infty hq)).sub
      (hq.mul (contDiff_partialX_infty hqb)))
  refine improper_integral_partialT_eq_zero (J := J) (fun x ↦ diffX_cd hJ_cd (x, t))
    (fun x ↦ ?_) hint hbot htop
  have h1 := makns_order_one hq hqb hmakns (x, t)
  have hrho : (fun z ↦ (1 / 2 : ℂ) * qb z * q z) = fun z ↦ (1 / 2 : ℂ) * (qb z * q z) :=
    funext fun _ ↦ by ring
  have hJ2 : (fun z ↦ (1 / 2 : ℂ) * I * qb z * partialX q z -
      (1 / 2 : ℂ) * I * q z * partialX qb z) = fun z ↦ (1 / 2 : ℂ) * J z :=
    funext fun _ ↦ by dsimp [J]; ring
  rw [hrho, hJ2, partialT_const_mul, partialX_const_mul] at h1
  linear_combination 2 * h1

/-- Time-derivative conservation of the improper normalization charge
`N(t) = ∫_{-∞}^∞ q̄(x, t) q(x, t) dx` (`n1nor`): `dN/dt = 0`. -/
theorem makns_norm_hasDerivAt {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} {t₀ : ℝ} {s : Set ℝ}
    {bound : ℝ → ℝ} {L : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hmakns : IsMaknsSolution V' q qb)
    (hs : s ∈ 𝓝 t₀) (h_int : Integrable (fun x ↦ qb (x, t₀) * q (x, t₀)))
    (hb_int : Integrable bound)
    (h_bound : ∀ x : ℝ, ∀ t ∈ s, ‖partialT (fun z ↦ qb z * q z) (x, t)‖ ≤ bound x)
    (hbot : Tendsto (fun x ↦ I * (qb (x, t₀) * partialX q (x, t₀) -
      q (x, t₀) * partialX qb (x, t₀))) atBot (𝓝 L))
    (htop : Tendsto (fun x ↦ I * (qb (x, t₀) * partialX q (x, t₀) -
      q (x, t₀) * partialX qb (x, t₀))) atTop (𝓝 L)) :
    HasDerivAt (fun t ↦ ∫ x : ℝ, qb (x, t) * q (x, t)) 0 t₀ := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ qb z * q z) := hqb.mul hq
  obtain ⟨hdt_int, hd⟩ := hasDerivAt_improper_integral_of_dominated hcd.continuous
    (contDiff_partialT_infty hcd).continuous (fun x t ↦ diffT_cd hcd (x, t)) hs h_int
    hb_int h_bound
  rwa [makns_norm_improper_integral hq hqb hmakns hdt_int hbot htop] at hd

/-- Improper spatial integral conservation law for momentum (`n2mo`):
`∫_{-∞}^∞ ∂ₜ(i (q̄ ∂ₓ q - q ∂ₓ q̄)) dx = 0` when integrable and the momentum flux approaches a
common limit `L` as `x → ±∞`. -/
theorem makns_momentum_improper_integral {V V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} {t : ℝ} {L : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hV : ∀ x : ℝ, HasDerivAt V (V' (qb (x, t) * q (x, t))) (qb (x, t) * q (x, t)))
    (hmakns : IsMaknsSolution V' q qb)
    (hint : Integrable
      (fun x ↦ partialT (fun z ↦ I * (qb z * partialX q z - q z * partialX qb z)) (x, t)))
    (hbot : Tendsto (fun x ↦ qb (x, t) * partialX (partialX q) (x, t) +
      q (x, t) * partialX (partialX qb) (x, t) -
      2 * partialX qb (x, t) * partialX q (x, t) -
      2 * qb (x, t) * q (x, t) * V' (qb (x, t) * q (x, t)) +
      2 * V (qb (x, t) * q (x, t))) atBot (𝓝 L))
    (htop : Tendsto (fun x ↦ qb (x, t) * partialX (partialX q) (x, t) +
      q (x, t) * partialX (partialX qb) (x, t) -
      2 * partialX qb (x, t) * partialX q (x, t) -
      2 * qb (x, t) * q (x, t) * V' (qb (x, t) * q (x, t)) +
      2 * V (qb (x, t) * q (x, t))) atTop (𝓝 L)) :
    ∫ x : ℝ, partialT (fun z ↦ I * (qb z * partialX q z - q z * partialX qb z)) (x, t) = 0 := by
  let flux : ℝ × ℝ → ℂ := fun z ↦
    qb z * partialX (partialX q) z + q z * partialX (partialX qb) z -
      2 * partialX qb z * partialX q z - 2 * qb z * q z * V' (qb z * q z) +
      2 * V (qb z * q z)
  refine improper_integral_partialT_eq_zero (J := fun z ↦ -flux z) (fun x ↦ ?_) (fun x ↦ ?_)
    hint hbot.neg htop.neg
  · have hqxx : DifferentiableAt ℝ (fun y ↦ partialX (partialX q) (y, t)) x :=
      diffX_cd (cdX_iter hq 2) (x, t)
    have hqbxx : DifferentiableAt ℝ (fun y ↦ partialX (partialX qb) (y, t)) x :=
      diffX_cd (cdX_iter hqb 2) (x, t)
    have hVx := daX_comp_rho (hV x) hqb hq
    have hV'x := diffX_cd hV' (x, t)
    have hqx := diffX_cd (contDiff_partialX_infty hq) (x, t)
    have hqbx := diffX_cd (contDiff_partialX_infty hqb) (x, t)
    have hq_d := diffX_cd hq (x, t)
    have hqb_d := diffX_cd hqb (x, t)
    dsimp [flux]
    exact (((((hqb_d.fun_mul hqxx).fun_add (hq_d.fun_mul hqbxx)).fun_sub
      ((hqbx.const_mul 2).fun_mul hqx)).fun_sub
      ((((hqb_d.const_mul 2).fun_mul hq_d).fun_mul hV'x))).fun_add
      (hVx.const_mul 2)).fun_neg
  · rw [partialX_neg]
    linear_combination makns_momentum_conservation (p := (x, t)) hq hqb hV' (hV x) hmakns

/-- Time-derivative conservation of the improper momentum charge
`P(t) = i ∫_{-∞}^∞ (q̄ ∂ₓ q - q ∂ₓ q̄) dx` (`n2mo`): `dP/dt = 0`. -/
theorem makns_momentum_hasDerivAt {V V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} {t₀ : ℝ} {s : Set ℝ}
    {bound : ℝ → ℝ} {L : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hV : ∀ x : ℝ, HasDerivAt V (V' (qb (x, t₀) * q (x, t₀))) (qb (x, t₀) * q (x, t₀)))
    (hmakns : IsMaknsSolution V' q qb) (hs : s ∈ 𝓝 t₀)
    (h_int : Integrable (fun x ↦ I * (qb (x, t₀) * partialX q (x, t₀) -
      q (x, t₀) * partialX qb (x, t₀))))
    (hb_int : Integrable bound)
    (h_bound : ∀ x : ℝ, ∀ t ∈ s,
      ‖partialT (fun z ↦ I * (qb z * partialX q z - q z * partialX qb z)) (x, t)‖ ≤ bound x)
    (hbot : Tendsto (fun x ↦ qb (x, t₀) * partialX (partialX q) (x, t₀) +
      q (x, t₀) * partialX (partialX qb) (x, t₀) -
      2 * partialX qb (x, t₀) * partialX q (x, t₀) -
      2 * qb (x, t₀) * q (x, t₀) * V' (qb (x, t₀) * q (x, t₀)) +
      2 * V (qb (x, t₀) * q (x, t₀))) atBot (𝓝 L))
    (htop : Tendsto (fun x ↦ qb (x, t₀) * partialX (partialX q) (x, t₀) +
      q (x, t₀) * partialX (partialX qb) (x, t₀) -
      2 * partialX qb (x, t₀) * partialX q (x, t₀) -
      2 * qb (x, t₀) * q (x, t₀) * V' (qb (x, t₀) * q (x, t₀)) +
      2 * V (qb (x, t₀) * q (x, t₀))) atTop (𝓝 L)) :
    HasDerivAt
      (fun t ↦ ∫ x : ℝ, I * (qb (x, t) * partialX q (x, t) - q (x, t) * partialX qb (x, t)))
      0 t₀ := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ I * (qb z * partialX q z - q z * partialX qb z)) :=
    contDiff_const.mul ((hqb.mul (contDiff_partialX_infty hq)).sub
      (hq.mul (contDiff_partialX_infty hqb)))
  obtain ⟨hdt_int, hd⟩ := hasDerivAt_improper_integral_of_dominated hcd.continuous
    (contDiff_partialT_infty hcd).continuous (fun x t ↦ diffT_cd hcd (x, t)) hs h_int
    hb_int h_bound
  rwa [makns_momentum_improper_integral hq hqb hV' hV hmakns hdt_int hbot htop] at hd

/-- Improper spatial integral conservation law for energy (`energy`):
`∫_{-∞}^∞ ∂ₜ(∂ₓ q̄ ∂ₓ q + V(q̄ q)) dx = 0` when integrable and the energy flux approaches a
common limit `L` as `x → ±∞`. -/
theorem makns_energy_improper_integral {V V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} {t : ℝ} {L : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hV : ∀ x : ℝ, HasDerivAt V (V' (qb (x, t) * q (x, t))) (qb (x, t) * q (x, t)))
    (hmakns : IsMaknsSolution V' q qb)
    (hint : Integrable
      (fun x ↦ partialT (fun z ↦ partialX qb z * partialX q z + V (qb z * q z)) (x, t)))
    (hbot : Tendsto (fun x ↦ I * (partialX qb (x, t) * partialX (partialX q) (x, t) -
        partialX q (x, t) * partialX (partialX qb) (x, t)) -
      I * V' (qb (x, t) * q (x, t)) *
        (partialX qb (x, t) * q (x, t) - qb (x, t) * partialX q (x, t))) atBot (𝓝 L))
    (htop : Tendsto (fun x ↦ I * (partialX qb (x, t) * partialX (partialX q) (x, t) -
        partialX q (x, t) * partialX (partialX qb) (x, t)) -
      I * V' (qb (x, t) * q (x, t)) *
        (partialX qb (x, t) * q (x, t) - qb (x, t) * partialX q (x, t))) atTop (𝓝 L)) :
    ∫ x : ℝ, partialT (fun z ↦ partialX qb z * partialX q z + V (qb z * q z)) (x, t) = 0 := by
  let flux : ℝ × ℝ → ℂ := fun z ↦
    I * (partialX qb z * partialX (partialX q) z - partialX q z * partialX (partialX qb) z) -
      I * V' (qb z * q z) * (partialX qb z * q z - qb z * partialX q z)
  have hflux_cd : ContDiff ℝ (⊤ : ℕ∞) flux :=
    (contDiff_const.mul (((contDiff_partialX_infty hqb).mul (cdX_iter hq 2)).sub
      ((contDiff_partialX_infty hq).mul (cdX_iter hqb 2)))).sub
      ((contDiff_const.mul hV').mul
        (((contDiff_partialX_infty hqb).mul hq).sub (hqb.mul (contDiff_partialX_infty hq))))
  refine improper_integral_partialT_eq_zero (J := flux) (fun x ↦ diffX_cd hflux_cd (x, t))
    (fun x ↦ ?_) hint hbot htop
  linear_combination makns_energy_conservation (p := (x, t)) hq hqb hV' (hV x) hmakns

/-- Time-derivative conservation of the improper Hamiltonian energy
`H_MNLS(t) = ∫_{-∞}^∞ (∂ₓ q̄ ∂ₓ q + V(q̄ q)) dx` (`energy`): `dH/dt = 0`. -/
theorem makns_energy_hasDerivAt {V V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} {t₀ : ℝ} {s : Set ℝ}
    {bound : ℝ → ℝ} {L : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V (qb z * q z)))
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hV : ∀ x : ℝ, HasDerivAt V (V' (qb (x, t₀) * q (x, t₀))) (qb (x, t₀) * q (x, t₀)))
    (hmakns : IsMaknsSolution V' q qb) (hs : s ∈ 𝓝 t₀)
    (h_int : Integrable (fun x ↦ partialX qb (x, t₀) * partialX q (x, t₀) +
      V (qb (x, t₀) * q (x, t₀))))
    (hb_int : Integrable bound)
    (h_bound : ∀ x : ℝ, ∀ t ∈ s,
      ‖partialT (fun z ↦ partialX qb z * partialX q z + V (qb z * q z)) (x, t)‖ ≤ bound x)
    (hbot : Tendsto (fun x ↦ I * (partialX qb (x, t₀) * partialX (partialX q) (x, t₀) -
        partialX q (x, t₀) * partialX (partialX qb) (x, t₀)) -
      I * V' (qb (x, t₀) * q (x, t₀)) *
        (partialX qb (x, t₀) * q (x, t₀) - qb (x, t₀) * partialX q (x, t₀))) atBot (𝓝 L))
    (htop : Tendsto (fun x ↦ I * (partialX qb (x, t₀) * partialX (partialX q) (x, t₀) -
        partialX q (x, t₀) * partialX (partialX qb) (x, t₀)) -
      I * V' (qb (x, t₀) * q (x, t₀)) *
        (partialX qb (x, t₀) * q (x, t₀) - qb (x, t₀) * partialX q (x, t₀))) atTop (𝓝 L)) :
    HasDerivAt
      (fun t ↦ ∫ x : ℝ, partialX qb (x, t) * partialX q (x, t) + V (qb (x, t) * q (x, t)))
      0 t₀ := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ partialX qb z * partialX q z + V (qb z * q z)) :=
    ((contDiff_partialX_infty hqb).mul (contDiff_partialX_infty hq)).add hV_cd
  obtain ⟨hdt_int, hd⟩ := hasDerivAt_improper_integral_of_dominated hcd.continuous
    (contDiff_partialT_infty hcd).continuous (fun x t ↦ diffT_cd hcd (x, t)) hs h_int
    hb_int h_bound
  rwa [makns_energy_improper_integral hq hqb hV' hV hmakns hdt_int hbot htop] at hd

/-! ### Improper Spatial Quasi-Conservation Laws (`n = 4, 5`) -/

/-- Fourth-order trivial charge `Q^{(4)} = 0` (`main.tex:626`): subtracting `χ₃ᵗ` from the
order-4 density of `charge4` leaves the pure surface term `-(i / 32) ∂ₓ((q̄ q)²)`, whose
improper spatial integral vanishes when `(q̄ q)²` approaches a common limit at `±∞`. -/
theorem makns_order_four_trivial_charge {q qb : ℝ × ℝ → ℂ} {t : ℝ} {L : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hint : Integrable (fun x ↦ partialX (fun w ↦ (qb w * q w) ^ 2) (x, t)))
    (hbot : Tendsto (fun x ↦ (qb (x, t) * q (x, t)) ^ 2) atBot (𝓝 L))
    (htop : Tendsto (fun x ↦ (qb (x, t) * q (x, t)) ^ 2) atTop (𝓝 L)) :
    ∫ x : ℝ, ((-(3 / 16 : ℂ) * I * qb (x, t) ^ 2 * q (x, t) * partialX q (x, t) -
        (1 / 32 : ℂ) * I * partialX (fun w ↦ (qb w * q w) ^ 2) (x, t) -
        (1 / 16 : ℂ) * I * qb (x, t) * partialX^[3] q (x, t)) -
      chi3t q qb (x, t)) = 0 := by
  have hrho2 : ContDiff ℝ (⊤ : ℕ∞) (fun w ↦ (qb w * q w) ^ 2) := (hqb.mul hq).pow 2
  have hzero : ∫ x : ℝ, partialX (fun w ↦ (qb w * q w) ^ 2) (x, t) = 0 := by
    rw [improper_integral_partialX_eq_sub (fun x ↦ diffX_cd hrho2 (x, t)) hint hbot htop,
      sub_self]
  have hsimp : (fun x : ℝ ↦ ((-(3 / 16 : ℂ) * I * qb (x, t) ^ 2 * q (x, t) * partialX q (x, t) -
        (1 / 32 : ℂ) * I * partialX (fun w ↦ (qb w * q w) ^ 2) (x, t) -
        (1 / 16 : ℂ) * I * qb (x, t) * partialX^[3] q (x, t)) -
      chi3t q qb (x, t))) =
      fun x : ℝ ↦ (-(1 / 32 : ℂ) * I) * partialX (fun w ↦ (qb w * q w) ^ 2) (x, t) := by
    ext x; rw [chi3t_apply]; ring
  rw [hsimp, integral_const_mul, hzero, mul_zero]

/-- Surface-term reduction of `-8 ∫_{-∞}^∞ χ_3 dx` to the parity-odd bulk anomaly integral
(`qa441`–`qa442`) under equal asymptotic limits of `q̄ ∂ₓ q X` as `x → ±∞`. -/
theorem chiSeq_three_anomaly_improper_integral {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} {t : ℝ} {L : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hchi_int : Integrable (fun x ↦ chiSeq V' q qb 3 (x, t)))
    (hbulk_int : Integrable (fun x ↦
      3 * (qb (x, t) * q (x, t)) ^ 2 * deformationAnomalyX V' q qb (x, t) +
        qb (x, t) * q (x, t) * partialX (partialX (deformationAnomalyX V' q qb)) (x, t) -
        3 * partialX qb (x, t) * partialX q (x, t) * deformationAnomalyX V' q qb (x, t)))
    (hbot : Tendsto (fun x ↦
      qb (x, t) * partialX q (x, t) * deformationAnomalyX V' q qb (x, t)) atBot (𝓝 L))
    (htop : Tendsto (fun x ↦
      qb (x, t) * partialX q (x, t) * deformationAnomalyX V' q qb (x, t)) atTop (𝓝 L)) :
    -8 * ∫ x : ℝ, chiSeq V' q qb 3 (x, t) =
      -(∫ x : ℝ, (3 * (qb (x, t) * q (x, t)) ^ 2 * deformationAnomalyX V' q qb (x, t) +
        qb (x, t) * q (x, t) * partialX (partialX (deformationAnomalyX V' q qb)) (x, t) -
        3 * partialX qb (x, t) * partialX q (x, t) * deformationAnomalyX V' q qb (x, t))) := by
  let X : ℝ × ℝ → ℂ := deformationAnomalyX V' q qb
  let surf : ℝ × ℝ → ℂ := fun z ↦ qb z * partialX q z * X z
  let bulk : ℝ × ℝ → ℂ := fun z ↦
    3 * (qb z * q z) ^ 2 * X z + qb z * q z * partialX (partialX X) z -
      3 * partialX qb z * partialX q z * X z
  have hX_cd := contDiff_deformationAnomalyX hq hqb hV'
  have hsurf_cd : ContDiff ℝ (⊤ : ℕ∞) surf :=
    (hqb.mul (contDiff_partialX_infty hq)).mul hX_cd
  have hdec : ∀ x : ℝ, -8 * chiSeq V' q qb 3 (x, t) =
      -3 * partialX surf (x, t) - bulk (x, t) :=
    fun x ↦ chiSeq_three_anomaly_decomp hq hqb hV' (x, t)
  have hsurf_dx : (fun x ↦ partialX surf (x, t)) =
      fun x ↦ (1 / 3 : ℂ) * (8 * chiSeq V' q qb 3 (x, t) - bulk (x, t)) := funext fun x ↦ by
    linear_combination (1 / 3 : ℂ) * hdec x
  have hsurf_int : Integrable (fun x ↦ partialX surf (x, t)) := by
    rw [hsurf_dx]
    exact ((hchi_int.const_mul (8 : ℂ)).sub hbulk_int).const_mul (1 / 3 : ℂ)
  have hsurf_zero : ∫ x : ℝ, partialX surf (x, t) = 0 := by
    rw [improper_integral_partialX_eq_sub (fun x ↦ diffX_cd hsurf_cd (x, t)) hsurf_int hbot htop,
      sub_self]
  rw [← integral_const_mul, funext hdec, integral_sub (hsurf_int.const_mul (-3 : ℂ)) hbulk_int,
    integral_const_mul, hsurf_zero, mul_zero, zero_sub]

/-- Improper spatial balance for `Q^{(4)}_a` (`qa441`):
`∫_{-∞}^∞ ∂ₜ q4aDensity dx = -8 ∫_{-∞}^∞ χ_3 dx` under integrability and asymptotic flux limits. -/
theorem makns_charge4a_improper_integral {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} {t : ℝ} {L : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hmakns : IsMaknsSolution V' q qb)
    (hdens_int : Integrable (fun x ↦ partialT (q4aDensity q qb) (x, t)))
    (hchi_int : Integrable (fun x ↦ chiSeq V' q qb 3 (x, t)))
    (hbot : Tendsto (fun x ↦ q4aFlux V' q qb (x, t)) atBot (𝓝 L))
    (htop : Tendsto (fun x ↦ q4aFlux V' q qb (x, t)) atTop (𝓝 L)) :
    ∫ x : ℝ, partialT (q4aDensity q qb) (x, t) = -8 * ∫ x : ℝ, chiSeq V' q qb 3 (x, t) := by
  have hX_cd := contDiff_deformationAnomalyX hq hqb hV'
  have hflux_cd : ContDiff ℝ (⊤ : ℕ∞) (q4aFlux V' q qb) := by
    rw [q4aFlux_def]
    have h1 := (contDiff_const (c := (1 / 4 : ℂ))).mul
      ((((contDiff_partialX_infty hqb).mul (cdX_iter hq 3)).add
        ((contDiff_partialX_infty hq).mul (cdX_iter hqb 3))).sub
        (hqb.mul (cdX_iter hq 4)) |>.sub (hq.mul (cdX_iter hqb 4)))
    have h2 := ((contDiff_const (c := (3 / 2 : ℂ))).mul hX_cd).mul
      ((hq.mul (contDiff_partialX_infty hqb)).sub (hqb.mul (contDiff_partialX_infty hq)))
    have h3 := ((hqb.mul hq).pow 3)
    have h4 := (contDiff_const (c := (7 / 4 : ℂ))).mul
      (((hqb.pow 2).mul hq |>.mul (cdX_iter hq 2)).add
        ((hq.pow 2).mul hqb |>.mul (cdX_iter hqb 2)))
    have h5 := ((hqb.pow 2).mul ((contDiff_partialX_infty hq).pow 2)).add
      ((hq.pow 2).mul ((contDiff_partialX_infty hqb).pow 2)) |>.add
      (((hqb.mul hq).mul (contDiff_partialX_infty hqb)).mul (contDiff_partialX_infty hq))
    exact (((h1.sub h2).sub h3).sub h4).sub h5
  have h := improper_integral_partialT_eq_source (ρ := q4aDensity q qb)
    (S := fun z ↦ -8 * chiSeq V' q qb 3 z) (J := q4aFlux V' q qb)
    (fun x ↦ diffX_cd hflux_cd (x, t))
    (fun x ↦ makns_charge4a hq hqb hV' hmakns (x, t))
    hdens_int (hchi_int.const_mul (-8 : ℂ)) hbot htop
  simpa only [integral_const_mul] using h

/-- Time-derivative quasi-conservation for `Q^{(4)}_a(t) = ∫_{-∞}^∞ q4aDensity(x, t) dx`
(`qa441`): `d/dt Q^{(4)}_a = -8 ∫_{-∞}^∞ χ_3 dx`. -/
theorem makns_charge4a_hasDerivAt {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} {t₀ : ℝ} {s : Set ℝ}
    {bound : ℝ → ℝ} {L : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hmakns : IsMaknsSolution V' q qb) (hs : s ∈ 𝓝 t₀)
    (h_int : Integrable (fun x ↦ q4aDensity q qb (x, t₀)))
    (hchi_int : Integrable (fun x ↦ chiSeq V' q qb 3 (x, t₀)))
    (hb_int : Integrable bound)
    (h_bound : ∀ x : ℝ, ∀ t ∈ s, ‖partialT (q4aDensity q qb) (x, t)‖ ≤ bound x)
    (hbot : Tendsto (fun x ↦ q4aFlux V' q qb (x, t₀)) atBot (𝓝 L))
    (htop : Tendsto (fun x ↦ q4aFlux V' q qb (x, t₀)) atTop (𝓝 L)) :
    HasDerivAt (fun t ↦ ∫ x : ℝ, q4aDensity q qb (x, t))
      (-8 * ∫ x : ℝ, chiSeq V' q qb 3 (x, t₀)) t₀ := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (q4aDensity q qb) := by
    rw [q4aDensity_def]
    exact contDiff_const.mul ((((((contDiff_const.mul hqb).mul hq).mul
      ((hqb.mul (contDiff_partialX_infty hq)).sub (hq.mul (contDiff_partialX_infty hqb)))).add
      (hqb.mul (cdX_iter hq 3)))).sub (hq.mul (cdX_iter hqb 3)))
  obtain ⟨hdt_int, hd⟩ := hasDerivAt_improper_integral_of_dominated hcd.continuous
    (contDiff_partialT_infty hcd).continuous (fun x t ↦ diffT_cd hcd (x, t)) hs h_int
    hb_int h_bound
  rwa [makns_charge4a_improper_integral hq hqb hV' hmakns hdt_int hchi_int hbot htop] at hd

/-- Improper spatial balance for `Q^{(5)}_a` (`charge5a`):
`∫_{-∞}^∞ ∂ₜ q5aDensity dx = ∫_{-∞}^∞ β₁ dx` under integrability and asymptotic flux limits. -/
theorem makns_charge5a_improper_integral {V' V'' Z Z₁ : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} {t : ℝ} {L : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hV'' : ∀ z : ℝ × ℝ, HasDerivAt V' (V'' (qb z * q z)) (qb z * q z))
    (hZ : ∀ x : ℝ, HasDerivAt Z (Z₁ (qb (x, t) * q (x, t))) (qb (x, t) * q (x, t)))
    (hZ₁ : ∀ x : ℝ, HasDerivAt Z₁
      (6 * (qb (x, t) * q (x, t)) * (V'' (qb (x, t) * q (x, t)) / 2 + 1))
      (qb (x, t) * q (x, t)))
    (hmakns : IsMaknsSolution V' q qb)
    (hdens_int : Integrable (fun x ↦ partialT (q5aDensity Z q qb) (x, t)))
    (hbeta_int : Integrable (fun x ↦ beta1 V' q qb (x, t)))
    (hbot : Tendsto (fun x ↦ q5aFlux V' V'' Z₁ q qb (x, t)) atBot (𝓝 L))
    (htop : Tendsto (fun x ↦ q5aFlux V' V'' Z₁ q qb (x, t)) atTop (𝓝 L)) :
    ∫ x : ℝ, partialT (q5aDensity Z q qb) (x, t) = ∫ x : ℝ, beta1 V' q qb (x, t) := by
  have hX_cd := contDiff_deformationAnomalyX hq hqb hV'
  have hW_cd : ContDiff ℝ (⊤ : ℕ∞) (q5aSurfaceW q qb) := by
    rw [q5aSurfaceW_def]
    exact contDiff_const.mul ((((((contDiff_partialX_infty hqb).mul (cdX_iter hq 2)).sub
      (hqb.mul (cdX_iter hq 3))).sub
      (((contDiff_const.mul (hqb.pow 2)).mul hq).mul (contDiff_partialX_infty hq)))).sub
      (((hq.pow 2).mul hqb).mul (contDiff_partialX_infty hqb)))
  have hat5_cd : ContDiff ℝ (⊤ : ℕ∞) (maknsAt q qb 5) := by
    rw [maknsAt_def]; simp only [show (5 : ℕ) ≠ 0 by omega, ↓reduceIte, sub_zero]
    exact (((contDiff_const.mul hqb).mul (contDiff_uSeq hq hqb 6)).add
      ((contDiff_partialX_infty hqb).mul (contDiff_uSeq hq hqb 5))).neg
  refine improper_integral_partialT_eq_source (ρ := q5aDensity Z q qb)
    (S := beta1 V' q qb) (J := q5aFlux V' V'' Z₁ q qb) (fun x ↦ ?_)
    (fun x ↦ makns_charge5a hq hqb hV' hV'' (hZ x) (hZ₁ x) hmakns)
    hdens_int hbeta_int hbot htop
  rw [q5aFlux_def]
  have hchi4x_dx : DifferentiableAt ℝ (fun y ↦ chi4x V' V'' Z₁ q qb (y, t)) x := by
    have hrho := hqb.mul hq
    have hqbqx := hqb.mul (contDiff_partialX_infty hq)
    have hqbqxx := hqb.mul (cdX_iter hq 2)
    have hZ1x := daX_comp_rho (hZ₁ x) hqb hq
    have hV'x := diffX_cd hV' (x, t)
    have hX_eq : deformationAnomalyX V' q qb =
        fun z ↦ -((1 / 2 : ℂ) * V'' (qb z * q z) + 1) * partialX (fun w ↦ qb w * q w) z := by
      ext z
      rw [deformationAnomalyX_apply,
        partialX_add ((diffX_cd hV' z).const_mul _) ((diffX_cd hqb z).fun_mul (diffX_cd hq z)),
        partialX_const_mul]
      have hdV' := ((hV'' z).scomp z.1
        ((diffX_cd hqb z).fun_mul (diffX_cd hq z)).hasDerivAt).deriv
      rw [partialX_apply]
      change -(1 / 2 * deriv (V' ∘ fun y : ℝ ↦ qb (y, z.2) * q (y, z.2)) z.1 +
        partialX (fun z ↦ qb z * q z) z) = _
      rw [hdV', smul_eq_mul, mul_comm, ← partialX_apply (fun w ↦ qb w * q w) z,
        partialX_mul (diffX_cd hqb z) (diffX_cd hq z)]
      ring
    rw [show chi4x V' V'' Z₁ q qb = fun z ↦ (I / 16 : ℂ) *
        (Z₁ (qb z * q z) * (q z * partialX qb z - qb z * partialX q z) +
          6 * qb z * partialX^[2] q z * deformationAnomalyX V' q qb z +
          4 * qb z * partialX q z * partialX (deformationAnomalyX V' q qb) z -
          4 * partialX (fun w ↦ qb w * partialX q w) z * deformationAnomalyX V' q qb z -
          partialX (fun w ↦ qb w * q w) z * partialX (deformationAnomalyX V' q qb) z +
          partialX^[2] (fun w ↦ qb w * q w) z * deformationAnomalyX V' q qb z +
          qb z * q z * partialX^[2] (deformationAnomalyX V' q qb) z -
          ((1 / 2 : ℂ) * V' (qb z * q z) + qb z * q z) *
            (-6 * partialX (fun w ↦ qb w * partialX^[2] q w) z +
              4 * partialX^[2] (fun w ↦ qb w * partialX q w) z + 4 * qb z * partialX^[3] q z -
              partialX^[3] (fun w ↦ qb w * q w) z) +
          5 * (qb z * q z) ^ 2 * deformationAnomalyX V' q qb z) from by
        ext z; rw [chi4x_apply, hX_eq]; ring]
    have h1 := hZ1x.fun_mul ((diffX_cd hq (x, t)).fun_mul (diffX_cd (contDiff_partialX_infty hqb)
      (x, t)) |>.fun_sub ((diffX_cd hqb (x, t)).fun_mul (diffX_cd (contDiff_partialX_infty hq)
      (x, t))))
    have h2 :=
      (((diffX_cd hqb (x, t)).const_mul 6).fun_mul (diffX_cd (cdX_iter hq 2) (x, t))).fun_mul
        (diffX_cd hX_cd (x, t))
    have h3 := (((diffX_cd hqb (x, t)).const_mul 4).fun_mul
      (diffX_cd (contDiff_partialX_infty hq) (x, t))).fun_mul
      (diffX_cd (contDiff_partialX_infty hX_cd) (x, t))
    have h4 := ((diffX_cd (contDiff_partialX_infty hqbqx) (x, t)).const_mul 4).fun_mul
      (diffX_cd hX_cd (x, t))
    have h5 := (diffX_cd (contDiff_partialX_infty hrho) (x, t)).fun_mul
      (diffX_cd (contDiff_partialX_infty hX_cd) (x, t))
    have h6 := (diffX_cd (cdX_iter hrho 2) (x, t)).fun_mul (diffX_cd hX_cd (x, t))
    have h7 := ((diffX_cd hqb (x, t)).fun_mul (diffX_cd hq (x, t))).fun_mul
      (diffX_cd (cdX_iter hX_cd 2) (x, t))
    have h8 := ((hV'x.const_mul (1 / 2 : ℂ)).fun_add ((diffX_cd hqb (x, t)).fun_mul
      (diffX_cd hq (x, t)))).fun_mul
      ((((diffX_cd (contDiff_partialX_infty hqbqxx) (x, t)).const_mul (-6 : ℂ)).fun_add
        ((diffX_cd (cdX_iter hqbqx 2) (x, t)).const_mul 4)).fun_add
        ((diffX_cd hqb (x, t)).const_mul 4 |>.fun_mul (diffX_cd (cdX_iter hq 3) (x, t)))
        |>.fun_sub (diffX_cd (cdX_iter hrho 3) (x, t)))
    have h9 := ((((diffX_cd hqb (x, t)).fun_mul (diffX_cd hq (x, t))).pow 2).const_mul 5).fun_mul
      (diffX_cd hX_cd (x, t))
    exact (((((((((h1.fun_add h2).fun_add h3).fun_sub h4).fun_sub h5).fun_add h6).fun_add
      h7).fun_sub h8).fun_add h9).const_mul (I / 16 : ℂ))
  exact (hchi4x_dx.fun_sub (diffX_cd hat5_cd (x, t))).fun_add
    (diffX_cd (contDiff_partialT_infty hW_cd) (x, t))

/-- Time-derivative quasi-conservation for `Q^{(5)}_a(t) = ∫_{-∞}^∞ q5aDensity(x, t) dx`
(`charge5a`): `d/dt Q^{(5)}_a = ∫_{-∞}^∞ β₁ dx`. -/
theorem makns_charge5a_hasDerivAt {V' V'' Z Z₁ : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ} {t₀ : ℝ}
    {s : Set ℝ} {bound : ℝ → ℝ} {L : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hZ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ Z (qb z * q z)))
    (hV'' : ∀ z : ℝ × ℝ, HasDerivAt V' (V'' (qb z * q z)) (qb z * q z))
    (hZ : ∀ x : ℝ, HasDerivAt Z (Z₁ (qb (x, t₀) * q (x, t₀))) (qb (x, t₀) * q (x, t₀)))
    (hZ₁ : ∀ x : ℝ, HasDerivAt Z₁
      (6 * (qb (x, t₀) * q (x, t₀)) * (V'' (qb (x, t₀) * q (x, t₀)) / 2 + 1))
      (qb (x, t₀) * q (x, t₀)))
    (hmakns : IsMaknsSolution V' q qb) (hs : s ∈ 𝓝 t₀)
    (h_int : Integrable (fun x ↦ q5aDensity Z q qb (x, t₀)))
    (hbeta_int : Integrable (fun x ↦ beta1 V' q qb (x, t₀)))
    (hb_int : Integrable bound)
    (h_bound : ∀ x : ℝ, ∀ t ∈ s, ‖partialT (q5aDensity Z q qb) (x, t)‖ ≤ bound x)
    (hbot : Tendsto (fun x ↦ q5aFlux V' V'' Z₁ q qb (x, t₀)) atBot (𝓝 L))
    (htop : Tendsto (fun x ↦ q5aFlux V' V'' Z₁ q qb (x, t₀)) atTop (𝓝 L)) :
    HasDerivAt (fun t ↦ ∫ x : ℝ, q5aDensity Z q qb (x, t))
      (∫ x : ℝ, beta1 V' q qb (x, t₀)) t₀ := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (q5aDensity Z q qb) := by
    rw [q5aDensity_def]
    exact contDiff_const.mul ((((((contDiff_const.mul ((hqb.mul hq).pow 3)).sub
      ((((contDiff_const.mul hqb).mul hq).mul (contDiff_partialX_infty hq)).mul
        (contDiff_partialX_infty hqb))).sub
      ((hqb.pow 2).mul ((contDiff_partialX_infty hq).pow 2))).sub
      ((hq.pow 2).mul ((contDiff_partialX_infty hqb).pow 2))).add
      ((cdX_iter hqb 2).mul (cdX_iter hq 2))).sub (contDiff_const.mul hZ_cd))
  obtain ⟨hdt_int, hd⟩ := hasDerivAt_improper_integral_of_dominated hcd.continuous
    (contDiff_partialT_infty hcd).continuous (fun x t ↦ diffT_cd hcd (x, t)) hs h_int
    hb_int h_bound
  rwa [makns_charge5a_improper_integral hq hqb hV' hV'' hZ hZ₁ hmakns hdt_int hbeta_int hbot htop]
    at hd

/-! ### Improper Spacetime Integrals `∫ dt ∫ dx = 0` & Asymptotic Conservation -/

/-- Any continuous parity-odd field `f` with integrable spatial slices and integrable spatial
integral has vanishing improper spacetime integral `∫_{-∞}^∞ dt ∫_{-∞}^∞ dx f(x, t) = 0`. -/
theorem spacetime_improper_integral_eq_zero_of_isParityOdd {x₀ t₀ : ℝ} {f : ℝ × ℝ → ℂ}
    (hf : Continuous f) (hodd : IsParityOdd x₀ t₀ f)
    (hx_int : ∀ t : ℝ, Integrable (fun x ↦ f (x, t)))
    (ht_int : Integrable (fun t ↦ ∫ x : ℝ, f (x, t))) :
    ∫ t : ℝ, (∫ x : ℝ, f (x, t)) = 0 := by
  let G : ℝ → ℂ := fun t ↦ ∫ x : ℝ, f (x, t)
  have hG_odd : ∀ t : ℝ, G (2 * t₀ - t) = -G t := fun t ↦ by
    have hx_bot : Tendsto (fun L : ℝ ↦ x₀ - L) atTop atBot :=
      Filter.tendsto_atTop_atBot.mpr fun b ↦ ⟨x₀ - b, fun L hL ↦ by linarith⟩
    have hx_top : Tendsto (fun L : ℝ ↦ x₀ + L) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b - x₀, fun L hL ↦ by linarith⟩
    have hL₁ : Tendsto (fun L : ℝ ↦ ∫ x in (x₀ - L)..(x₀ + L), f (x, 2 * t₀ - t)) atTop
        (𝓝 (G (2 * t₀ - t))) :=
      intervalIntegral_tendsto_integral (hx_int (2 * t₀ - t)) hx_bot hx_top
    have hL₂ : Tendsto (fun L : ℝ ↦ -(∫ x in (x₀ - L)..(x₀ + L), f (x, t))) atTop
        (𝓝 (-G t)) :=
      (intervalIntegral_tendsto_integral (hx_int t) hx_bot hx_top).neg
    have heq : ∀ L : ℝ,
        (∫ x in (x₀ - L)..(x₀ + L), f (x, 2 * t₀ - t)) =
          -(∫ x in (x₀ - L)..(x₀ + L), f (x, t)) := fun L ↦ by
      have hf_int : IntervalIntegrable (fun x ↦ f (x, t)) volume (x₀ - L) (x₀ + L) :=
        (hf.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
      have hx := intervalIntegral.integral_comp_sub_left (fun x ↦ f (x, 2 * t₀ - t)) (2 * x₀)
        (a := x₀ - L) (b := x₀ + L)
      rw [show 2 * x₀ - (x₀ + L) = x₀ - L by ring,
        show 2 * x₀ - (x₀ - L) = x₀ + L by ring] at hx
      have hsum : (∫ x in (x₀ - L)..(x₀ + L), f (x, 2 * t₀ - t)) +
          (∫ x in (x₀ - L)..(x₀ + L), f (x, t)) = 0 := by
        rw [← hx, show (fun x : ℝ ↦ f (2 * x₀ - x, 2 * t₀ - t)) =
            (-fun x ↦ f (x, t)) from funext fun x ↦ by
              simpa only [Pi.neg_apply, shiftedParity_apply] using
                (isParityOdd_iff x₀ t₀ f).mp hodd (x, t),
          ← intervalIntegral.integral_add hf_int.neg hf_int]; simp
      linear_combination hsum
    exact tendsto_nhds_unique (hL₁.congr fun L ↦ heq L) hL₂
  have ht_bot : Tendsto (fun T : ℝ ↦ t₀ - T) atTop atBot :=
    Filter.tendsto_atTop_atBot.mpr fun b ↦ ⟨t₀ - b, fun T hT ↦ by linarith⟩
  have ht_top : Tendsto (fun T : ℝ ↦ t₀ + T) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b - t₀, fun T hT ↦ by linarith⟩
  have hT_lim : Tendsto (fun T : ℝ ↦ ∫ t in (t₀ - T)..(t₀ + T), G t) atTop
      (𝓝 (∫ t : ℝ, G t)) :=
    intervalIntegral_tendsto_integral ht_int ht_bot ht_top
  have hT_zero : ∀ T : ℝ, (∫ t in (t₀ - T)..(t₀ + T), G t) = 0 := fun T ↦ by
    have ht := intervalIntegral.integral_comp_sub_left G (2 * t₀) (a := t₀ - T) (b := t₀ + T)
    rw [show 2 * t₀ - (t₀ + T) = t₀ - T by ring, show 2 * t₀ - (t₀ - T) = t₀ + T by ring,
      funext hG_odd, intervalIntegral.integral_neg] at ht
    linear_combination -(1 / 2 : ℂ) * ht
  exact tendsto_nhds_unique hT_lim (tendsto_const_nhds.congr fun T ↦ (hT_zero T).symm)

/-- Vanishing improper spacetime integral of the fourth-order bulk anomaly density (`qa442`) for
any shifted-parity conjugate pair `(q, q̄)`. -/
theorem spacetime_improper_integral_chiSeq_three_anomaly_eq_zero {x₀ t₀ : ℝ} {V' : ℂ → ℂ}
    {q qb : ℝ × ℝ → ℂ} (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hp : IsParityConjugatePair x₀ t₀ q qb)
    (hx_int : ∀ t : ℝ, Integrable (fun x ↦
      3 * (qb (x, t) * q (x, t)) ^ 2 * deformationAnomalyX V' q qb (x, t) +
        qb (x, t) * q (x, t) * partialX (partialX (deformationAnomalyX V' q qb)) (x, t) -
        3 * partialX qb (x, t) * partialX q (x, t) * deformationAnomalyX V' q qb (x, t)))
    (ht_int : Integrable (fun t ↦ ∫ x : ℝ,
      3 * (qb (x, t) * q (x, t)) ^ 2 * deformationAnomalyX V' q qb (x, t) +
        qb (x, t) * q (x, t) * partialX (partialX (deformationAnomalyX V' q qb)) (x, t) -
        3 * partialX qb (x, t) * partialX q (x, t) * deformationAnomalyX V' q qb (x, t))) :
    let X := deformationAnomalyX V' q qb;
    ∫ t : ℝ, (∫ x : ℝ, (3 * (qb (x, t) * q (x, t)) ^ 2 * X (x, t) +
      qb (x, t) * q (x, t) * partialX (partialX X) (x, t) -
      3 * partialX qb (x, t) * partialX q (x, t) * X (x, t))) = 0 := by
  intro X
  have hX := contDiff_deformationAnomalyX hq hqb hV'
  exact spacetime_improper_integral_eq_zero_of_isParityOdd
    (((((contDiff_const.mul ((hqb.mul hq).pow 2)).mul hX).add
      (((hqb.mul hq).mul (contDiff_partialX_infty (contDiff_partialX_infty hX))))).sub
      ((((contDiff_const.mul (contDiff_partialX_infty hqb)).mul
        (contDiff_partialX_infty hq)).mul hX))).continuous)
    (isParityOdd_chiSeq_three_anomaly hq hqb hV' hp) hx_int ht_int

/-- Vanishing improper spacetime integral `∫_{-∞}^∞ dt ∫_{-∞}^∞ dx χ_3 = 0` (`qa442`) under
spatial boundary decay of `q̄ ∂ₓ q X` and integrability. -/
theorem spacetime_improper_integral_chiSeq_three_eq_zero {x₀ t₀ : ℝ} {V' : ℂ → ℂ}
    {q qb : ℝ × ℝ → ℂ} (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hp : IsParityConjugatePair x₀ t₀ q qb)
    (hchi_int : ∀ t : ℝ, Integrable (fun x ↦ chiSeq V' q qb 3 (x, t)))
    (hx_bulk : ∀ t : ℝ, Integrable (fun x ↦
      3 * (qb (x, t) * q (x, t)) ^ 2 * deformationAnomalyX V' q qb (x, t) +
        qb (x, t) * q (x, t) * partialX (partialX (deformationAnomalyX V' q qb)) (x, t) -
        3 * partialX qb (x, t) * partialX q (x, t) * deformationAnomalyX V' q qb (x, t)))
    (ht_bulk : Integrable (fun t ↦ ∫ x : ℝ,
      3 * (qb (x, t) * q (x, t)) ^ 2 * deformationAnomalyX V' q qb (x, t) +
        qb (x, t) * q (x, t) * partialX (partialX (deformationAnomalyX V' q qb)) (x, t) -
        3 * partialX qb (x, t) * partialX q (x, t) * deformationAnomalyX V' q qb (x, t)))
    (hsurf : ∀ t : ℝ, ∃ L : ℂ,
      Tendsto (fun x ↦ qb (x, t) * partialX q (x, t) * deformationAnomalyX V' q qb (x, t))
        atBot (𝓝 L) ∧
      Tendsto (fun x ↦ qb (x, t) * partialX q (x, t) * deformationAnomalyX V' q qb (x, t))
        atTop (𝓝 L)) :
    ∫ t : ℝ, (∫ x : ℝ, chiSeq V' q qb 3 (x, t)) = 0 := by
  have hslice : ∀ t : ℝ, (∫ x : ℝ, chiSeq V' q qb 3 (x, t)) =
      (1 / 8 : ℂ) * ∫ x : ℝ,
        (3 * (qb (x, t) * q (x, t)) ^ 2 * deformationAnomalyX V' q qb (x, t) +
          qb (x, t) * q (x, t) * partialX (partialX (deformationAnomalyX V' q qb)) (x, t) -
          3 * partialX qb (x, t) * partialX q (x, t) * deformationAnomalyX V' q qb (x, t)) :=
    fun t ↦ by
      obtain ⟨L, hbot, htop⟩ := hsurf t
      have h := chiSeq_three_anomaly_improper_integral hq hqb hV' (hchi_int t) (hx_bulk t)
        hbot htop
      linear_combination -(1 / 8 : ℂ) * h
  rw [funext hslice, integral_const_mul,
    spacetime_improper_integral_chiSeq_three_anomaly_eq_zero hq hqb hV' hp hx_bulk ht_bulk,
    mul_zero]

/-- Vanishing improper spacetime integral `∫_{-∞}^∞ dt ∫_{-∞}^∞ dx β₁ = 0` (`charge5a1`) for any
shifted-parity conjugate pair `(q, q̄)`. -/
theorem spacetime_improper_integral_beta1_eq_zero {x₀ t₀ : ℝ} {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hp : IsParityConjugatePair x₀ t₀ q qb)
    (hx_int : ∀ t : ℝ, Integrable (fun x ↦ beta1 V' q qb (x, t)))
    (ht_int : Integrable (fun t ↦ ∫ x : ℝ, beta1 V' q qb (x, t))) :
    ∫ t : ℝ, (∫ x : ℝ, beta1 V' q qb (x, t)) = 0 := by
  have hbeta_cd : ContDiff ℝ (⊤ : ℕ∞) (beta1 V' q qb) := by
    rw [beta1_def]
    exact (contDiff_const.mul (((contDiff_const.mul hqb).mul hq).add hV')).mul
      ((hqb.mul (cdX_iter hq 4)).sub (hq.mul (cdX_iter hqb 4)))
  exact spacetime_improper_integral_eq_zero_of_isParityOdd hbeta_cd.continuous
    (isParityOdd_beta1 hq hqb hp) hx_int ht_int

/-- Abstract asymptotic conservation lemma: any charge `Q(t)` with `Q'(t) = dQdt(t)`, integrable
`dQdt` having `∫_{-∞}^∞ dQdt(t) dt = 0`, and asymptotic limits `Q(∓∞) = Q₋, Q₊` satisfies
`Q₊ = Q₋`. -/
theorem asymptotic_conservation_of_integral_zero {Q dQdt : ℝ → ℂ} {Q_minus Q_plus : ℂ}
    (hderiv : ∀ t : ℝ, HasDerivAt Q (dQdt t) t) (hd_int : Integrable dQdt)
    (hzero : ∫ t : ℝ, dQdt t = 0)
    (hbot : Tendsto Q atBot (𝓝 Q_minus)) (htop : Tendsto Q atTop (𝓝 Q_plus)) :
    Q_plus = Q_minus := by
  have hsub : ∫ t : ℝ, dQdt t = Q_plus - Q_minus :=
    integral_of_hasDerivAt_of_tendsto hderiv hd_int hbot htop
  rw [hzero] at hsub
  linear_combination -hsub

/-- Asymptotic conservation of `Q^{(4)}_a` (`qa441`–`qa442`): under parity conjugacy, spatial
integrability/domination, boundary decay, and spacetime integrability of `χ_3`,
`Q^{(4)}_a(+∞) = Q^{(4)}_a(-∞)`. -/
theorem asymptotic_conservation_charge4a {x₀ t₀ : ℝ} {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    {Q_minus Q_plus : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hmakns : IsMaknsSolution V' q qb) (hp : IsParityConjugatePair x₀ t₀ q qb)
    (h_dom : ∀ t : ℝ, ∃ s ∈ 𝓝 t, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ x : ℝ, ∀ t' ∈ s, ‖partialT (q4aDensity q qb) (x, t')‖ ≤ bound x)
    (h_int : ∀ t : ℝ, Integrable (fun x ↦ q4aDensity q qb (x, t)))
    (hchi_int : ∀ t : ℝ, Integrable (fun x ↦ chiSeq V' q qb 3 (x, t)))
    (hflux : ∀ t : ℝ, ∃ L : ℂ,
      Tendsto (fun x ↦ q4aFlux V' q qb (x, t)) atBot (𝓝 L) ∧
      Tendsto (fun x ↦ q4aFlux V' q qb (x, t)) atTop (𝓝 L))
    (hx_bulk : ∀ t : ℝ, Integrable (fun x ↦
      3 * (qb (x, t) * q (x, t)) ^ 2 * deformationAnomalyX V' q qb (x, t) +
        qb (x, t) * q (x, t) * partialX (partialX (deformationAnomalyX V' q qb)) (x, t) -
        3 * partialX qb (x, t) * partialX q (x, t) * deformationAnomalyX V' q qb (x, t)))
    (ht_bulk : Integrable (fun t ↦ ∫ x : ℝ,
      3 * (qb (x, t) * q (x, t)) ^ 2 * deformationAnomalyX V' q qb (x, t) +
        qb (x, t) * q (x, t) * partialX (partialX (deformationAnomalyX V' q qb)) (x, t) -
        3 * partialX qb (x, t) * partialX q (x, t) * deformationAnomalyX V' q qb (x, t)))
    (hsurf : ∀ t : ℝ, ∃ L : ℂ,
      Tendsto (fun x ↦ qb (x, t) * partialX q (x, t) * deformationAnomalyX V' q qb (x, t))
        atBot (𝓝 L) ∧
      Tendsto (fun x ↦ qb (x, t) * partialX q (x, t) * deformationAnomalyX V' q qb (x, t))
        atTop (𝓝 L))
    (hbot : Tendsto (fun t ↦ ∫ x : ℝ, q4aDensity q qb (x, t)) atBot (𝓝 Q_minus))
    (htop : Tendsto (fun t ↦ ∫ x : ℝ, q4aDensity q qb (x, t)) atTop (𝓝 Q_plus)) :
    Q_plus = Q_minus := by
  have ht_chi : Integrable (fun t ↦ -8 * ∫ x : ℝ, chiSeq V' q qb 3 (x, t)) := by
    have hslice : (fun t ↦ -8 * ∫ x : ℝ, chiSeq V' q qb 3 (x, t)) = fun t ↦
        -(∫ x : ℝ,
          3 * (qb (x, t) * q (x, t)) ^ 2 * deformationAnomalyX V' q qb (x, t) +
            qb (x, t) * q (x, t) * partialX (partialX (deformationAnomalyX V' q qb)) (x, t) -
            3 * partialX qb (x, t) * partialX q (x, t) * deformationAnomalyX V' q qb (x, t)) :=
      funext fun t ↦ by
        obtain ⟨L, hbot_s, htop_s⟩ := hsurf t
        exact chiSeq_three_anomaly_improper_integral hq hqb hV' (hchi_int t) (hx_bulk t)
          hbot_s htop_s
    rw [hslice]
    exact ht_bulk.neg
  refine asymptotic_conservation_of_integral_zero (fun t ↦ ?_) ht_chi ?_ hbot htop
  · obtain ⟨s, hs, bound, hb_int, h_bound⟩ := h_dom t
    obtain ⟨L, hfl_bot, hfl_top⟩ := hflux t
    exact makns_charge4a_hasDerivAt hq hqb hV' hmakns hs (h_int t) (hchi_int t)
      hb_int h_bound hfl_bot hfl_top
  · rw [integral_const_mul,
      spacetime_improper_integral_chiSeq_three_eq_zero hq hqb hV' hp hchi_int hx_bulk ht_bulk
        hsurf,
      mul_zero]

/-- Asymptotic conservation of `Q^{(5)}_a` (`charge5a`–`charge5a1`): under parity conjugacy,
spatial integrability/domination, boundary decay, and spacetime integrability of `β₁`,
`Q^{(5)}_a(+∞) = Q^{(5)}_a(-∞)`. -/
theorem asymptotic_conservation_charge5a {x₀ t₀ : ℝ} {V' V'' Z Z₁ : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    {Q_minus Q_plus : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hZ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ Z (qb z * q z)))
    (hV'' : ∀ z : ℝ × ℝ, HasDerivAt V' (V'' (qb z * q z)) (qb z * q z))
    (hZ : ∀ z : ℝ × ℝ, HasDerivAt Z (Z₁ (qb z * q z)) (qb z * q z))
    (hZ₁ : ∀ z : ℝ × ℝ, HasDerivAt Z₁
      (6 * (qb z * q z) * (V'' (qb z * q z) / 2 + 1)) (qb z * q z))
    (hmakns : IsMaknsSolution V' q qb) (hp : IsParityConjugatePair x₀ t₀ q qb)
    (h_dom : ∀ t : ℝ, ∃ s ∈ 𝓝 t, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ x : ℝ, ∀ t' ∈ s, ‖partialT (q5aDensity Z q qb) (x, t')‖ ≤ bound x)
    (h_int : ∀ t : ℝ, Integrable (fun x ↦ q5aDensity Z q qb (x, t)))
    (hbeta_int : ∀ t : ℝ, Integrable (fun x ↦ beta1 V' q qb (x, t)))
    (ht_beta : Integrable (fun t ↦ ∫ x : ℝ, beta1 V' q qb (x, t)))
    (hflux : ∀ t : ℝ, ∃ L : ℂ,
      Tendsto (fun x ↦ q5aFlux V' V'' Z₁ q qb (x, t)) atBot (𝓝 L) ∧
      Tendsto (fun x ↦ q5aFlux V' V'' Z₁ q qb (x, t)) atTop (𝓝 L))
    (hbot : Tendsto (fun t ↦ ∫ x : ℝ, q5aDensity Z q qb (x, t)) atBot (𝓝 Q_minus))
    (htop : Tendsto (fun t ↦ ∫ x : ℝ, q5aDensity Z q qb (x, t)) atTop (𝓝 Q_plus)) :
    Q_plus = Q_minus := by
  refine asymptotic_conservation_of_integral_zero (fun t ↦ ?_) ht_beta ?_ hbot htop
  · obtain ⟨s, hs, bound, hb_int, h_bound⟩ := h_dom t
    obtain ⟨L, hfl_bot, hfl_top⟩ := hflux t
    exact makns_charge5a_hasDerivAt hq hqb hV' hZ_cd hV'' (fun x ↦ hZ (x, t))
      (fun x ↦ hZ₁ (x, t)) hmakns hs (h_int t) (hbeta_int t) hb_int h_bound hfl_bot hfl_top
  · exact spacetime_improper_integral_beta1_eq_zero hq hqb hV' hp hbeta_int ht_beta

/-! ### Non-Vacuity Witnesses for Spatial & Spacetime Improper Integrals -/

private lemma cosh_inv_le_two_exp_neg_abs (x : ℝ) : (Real.cosh x)⁻¹ ≤ 2 * Real.exp (-|x|) := by
  have hpos : 0 < Real.cosh x := Real.cosh_pos x
  rw [inv_le_comm₀ hpos (by positivity)]
  have hexp : Real.exp |x| ≤ 2 * Real.cosh x := by
    rw [Real.cosh_eq]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]
  rw [Real.exp_neg, mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
  linarith

/-- Non-vacuity witness for the spatial improper integral conservation law: the smooth decaying
bright 1-soliton `q(x, t) = (cosh x)⁻¹ exp(i t)` satisfies `IsMaknsSolution (deriv aknsPotential)`,
has integrable `q̄ q` and `∂ₜ(q̄ q)`, decaying normalization flux `i (q̄ ∂ₓ q - q ∂ₓ q̄) → 0` as
`x → ±∞`, and `d/dt ∫_{-∞}^∞ q̄ q dx = 0`. -/
example (t₀ : ℝ) :
    let q : ℝ × ℝ → ℂ := fun p ↦ ((Real.cosh p.1 : ℂ))⁻¹ * Complex.exp (I * p.2);
    let qb : ℝ × ℝ → ℂ := fun p ↦ ((Real.cosh p.1 : ℂ))⁻¹ * Complex.exp (-I * p.2);
    ContDiff ℝ (⊤ : ℕ∞) q ∧ ContDiff ℝ (⊤ : ℕ∞) qb ∧
      IsMaknsSolution (deriv aknsPotential) q qb ∧
      (∫ x : ℝ, partialT (fun z ↦ qb z * q z) (x, t₀) = 0) ∧
      HasDerivAt (fun t ↦ ∫ x : ℝ, qb (x, t) * q (x, t)) 0 t₀ := by
  intro q qb
  have hsech : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ ((Real.cosh p.1 : ℂ))⁻¹) := by
    have hcosh : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (Real.cosh p.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_cosh.comp contDiff_fst)
    exact contDiff_iff_contDiffAt.mpr fun z ↦
      ((contDiffAt_inv ℂ (Complex.ofReal_ne_zero.mpr (Real.cosh_pos z.1).ne')).restrict_scalars
        ℝ).comp z hcosh.contDiffAt
  have hexp1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ Complex.exp (I * p.2)) :=
    (Complex.contDiff_exp (𝕜 := ℝ) (n := (⊤ : ℕ∞))).comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))
  have hexp2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ Complex.exp (-I * p.2)) :=
    (Complex.contDiff_exp (𝕜 := ℝ) (n := (⊤ : ℕ∞))).comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := hsech.mul hexp1
  have hqb : ContDiff ℝ (⊤ : ℕ∞) qb := hsech.mul hexp2
  have hprod : ∀ z : ℝ × ℝ, qb z * q z = ((Real.cosh z.1 : ℂ))⁻¹ ^ 2 := fun z ↦ by
    dsimp [q, qb]
    calc
      ((Real.cosh z.1 : ℂ))⁻¹ * Complex.exp (-I * z.2) *
          (((Real.cosh z.1 : ℂ))⁻¹ * Complex.exp (I * z.2))
        = ((Real.cosh z.1 : ℂ))⁻¹ ^ 2 * (Complex.exp (-I * z.2) * Complex.exp (I * z.2)) := by
            ring
      _ = ((Real.cosh z.1 : ℂ))⁻¹ ^ 2 := by
            rw [← Complex.exp_add, show -I * (z.2 : ℂ) + I * (z.2 : ℂ) = 0 by ring,
              Complex.exp_zero, mul_one]
  have hqx : ∀ z : ℝ × ℝ, partialX q z = -(Real.sinh z.1 / Real.cosh z.1 : ℝ) * q z := fun z ↦ by
    have hcosh_ne : Real.cosh z.1 ≠ 0 := (Real.cosh_pos z.1).ne'
    have hdx_r : HasDerivAt (fun x : ℝ ↦ (Real.cosh x)⁻¹)
        (-(Real.sinh z.1 / Real.cosh z.1) * (Real.cosh z.1)⁻¹) z.1 := by
      have hd := (Real.hasDerivAt_cosh z.1).inv hcosh_ne
      convert hd using 1; field_simp [hcosh_ne]
    have hdx_c : HasDerivAt (fun x : ℝ ↦ (Real.cosh x : ℂ)⁻¹)
        (((-(Real.sinh z.1 / Real.cosh z.1) * (Real.cosh z.1)⁻¹ : ℝ) : ℂ)) z.1 := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_inv] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.1 hdx_r
    have hmul := hdx_c.mul_const (Complex.exp (I * z.2))
    rw [partialX_apply]
    change deriv (fun x : ℝ ↦ ((Real.cosh x : ℂ))⁻¹ * Complex.exp (I * (z.2 : ℂ))) z.1 = _
    rw [hmul.deriv]; dsimp [q]; push_cast; ring
  have hqbx : ∀ z : ℝ × ℝ, partialX qb z = -(Real.sinh z.1 / Real.cosh z.1 : ℝ) * qb z :=
    fun z ↦ by
      have hcosh_ne : Real.cosh z.1 ≠ 0 := (Real.cosh_pos z.1).ne'
      have hdx_r : HasDerivAt (fun x : ℝ ↦ (Real.cosh x)⁻¹)
          (-(Real.sinh z.1 / Real.cosh z.1) * (Real.cosh z.1)⁻¹) z.1 := by
        have hd := (Real.hasDerivAt_cosh z.1).inv hcosh_ne
        convert hd using 1; field_simp [hcosh_ne]
      have hdx_c : HasDerivAt (fun x : ℝ ↦ (Real.cosh x : ℂ)⁻¹)
          (((-(Real.sinh z.1 / Real.cosh z.1) * (Real.cosh z.1)⁻¹ : ℝ) : ℂ)) z.1 := by
        simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_inv] using
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.1 hdx_r
      have hmul := hdx_c.mul_const (Complex.exp (-I * z.2))
      rw [partialX_apply]
      change deriv (fun x : ℝ ↦ ((Real.cosh x : ℂ))⁻¹ * Complex.exp (-I * (z.2 : ℂ))) z.1 = _
      rw [hmul.deriv]; dsimp [qb]; push_cast; ring
  have hmakns : IsMaknsSolution (deriv aknsPotential) q qb := by
    rw [isMaknsSolution_iff]; intro p
    have hsech_deriv : HasDerivAt (fun x : ℝ ↦ -(Real.sinh x / Real.cosh x))
        (-(Real.cosh p.1)⁻¹ ^ 2) p.1 := by
      have hcosh_ne : Real.cosh p.1 ≠ 0 := (Real.cosh_pos p.1).ne'
      have hd := ((Real.hasDerivAt_sinh p.1).div (Real.hasDerivAt_cosh p.1) hcosh_ne).neg
      convert hd using 1
      have hid := Real.cosh_sq_sub_sinh_sq p.1
      field_simp [hcosh_ne]; linarith
    have hth_hc : HasDerivAt (fun y : ℝ ↦ -((Real.sinh y / Real.cosh y : ℝ) : ℂ))
        ((-(Real.cosh p.1)⁻¹ ^ 2 : ℝ) : ℂ) p.1 := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_neg] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.1 hsech_deriv
    have hd1 : partialX (fun z ↦ -((Real.sinh z.1 / Real.cosh z.1 : ℝ) : ℂ)) p =
        ((-(Real.cosh p.1)⁻¹ ^ 2 : ℝ) : ℂ) := by
      rw [partialX_apply]
      change deriv (fun y : ℝ ↦ -((Real.sinh y / Real.cosh y : ℝ) : ℂ)) p.1 = _
      exact hth_hc.deriv
    have hqxx : partialX (partialX q) p =
        (-2 * (Real.cosh p.1)⁻¹ ^ 2 + 1 : ℝ) * q p := by
      have hfn : partialX q = fun z ↦ ((-(Real.sinh z.1 / Real.cosh z.1 : ℝ) : ℂ) * q z) :=
        funext hqx
      rw [hfn, partialX_mul hth_hc.differentiableAt (diffX_cd hq p), hd1, hqx p]
      have hid := Real.cosh_sq_sub_sinh_sq p.1
      have hcosh_ne : Real.cosh p.1 ≠ 0 := (Real.cosh_pos p.1).ne'
      have hc_ne : (Real.cosh p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcosh_ne
      have hidC : (Real.cosh p.1 : ℂ) ^ 2 - (Real.sinh p.1 : ℂ) ^ 2 = 1 := by exact_mod_cast hid
      have halg : (-((Real.sinh p.1 : ℂ) / (Real.cosh p.1 : ℂ))) ^ 2 -
          ((Real.cosh p.1 : ℂ))⁻¹ ^ 2 = -2 * ((Real.cosh p.1 : ℂ))⁻¹ ^ 2 + 1 := by
        field_simp [hc_ne]
        linear_combination -hidC
      push_cast
      have halgC : (-(Complex.sinh (p.1 : ℂ) / Complex.cosh (p.1 : ℂ))) ^ 2 -
          (Complex.cosh (p.1 : ℂ))⁻¹ ^ 2 =
          -2 * (Complex.cosh (p.1 : ℂ))⁻¹ ^ 2 + 1 := by
        simpa only [Complex.ofReal_sinh, Complex.ofReal_cosh] using halg
      calc
        (-(Complex.cosh (p.1 : ℂ))⁻¹ ^ 2) * q p +
            (-(Complex.sinh (p.1 : ℂ) / Complex.cosh (p.1 : ℂ))) *
              (-(Complex.sinh (p.1 : ℂ) / Complex.cosh (p.1 : ℂ)) * q p)
          = ((-(Complex.sinh (p.1 : ℂ) / Complex.cosh (p.1 : ℂ))) ^ 2 -
              (Complex.cosh (p.1 : ℂ))⁻¹ ^ 2) * q p := by ring
        _ = (-2 * (Complex.cosh (p.1 : ℂ))⁻¹ ^ 2 + 1) * q p := by rw [halgC]
    have hqbxx : partialX (partialX qb) p =
        (-2 * (Real.cosh p.1)⁻¹ ^ 2 + 1 : ℝ) * qb p := by
      have hfn : partialX qb = fun z ↦ ((-(Real.sinh z.1 / Real.cosh z.1 : ℝ) : ℂ) * qb z) :=
        funext hqbx
      rw [hfn, partialX_mul hth_hc.differentiableAt (diffX_cd hqb p), hd1, hqbx p]
      have hid := Real.cosh_sq_sub_sinh_sq p.1
      have hcosh_ne : Real.cosh p.1 ≠ 0 := (Real.cosh_pos p.1).ne'
      have hc_ne : (Real.cosh p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcosh_ne
      have hidC : (Real.cosh p.1 : ℂ) ^ 2 - (Real.sinh p.1 : ℂ) ^ 2 = 1 := by exact_mod_cast hid
      have halg : (-((Real.sinh p.1 : ℂ) / (Real.cosh p.1 : ℂ))) ^ 2 -
          ((Real.cosh p.1 : ℂ))⁻¹ ^ 2 = -2 * ((Real.cosh p.1 : ℂ))⁻¹ ^ 2 + 1 := by
        field_simp [hc_ne]
        linear_combination -hidC
      push_cast
      have halgC : (-(Complex.sinh (p.1 : ℂ) / Complex.cosh (p.1 : ℂ))) ^ 2 -
          (Complex.cosh (p.1 : ℂ))⁻¹ ^ 2 =
          -2 * (Complex.cosh (p.1 : ℂ))⁻¹ ^ 2 + 1 := by
        simpa only [Complex.ofReal_sinh, Complex.ofReal_cosh] using halg
      calc
        (-(Complex.cosh (p.1 : ℂ))⁻¹ ^ 2) * qb p +
            (-(Complex.sinh (p.1 : ℂ) / Complex.cosh (p.1 : ℂ))) *
              (-(Complex.sinh (p.1 : ℂ) / Complex.cosh (p.1 : ℂ)) * qb p)
          = ((-(Complex.sinh (p.1 : ℂ) / Complex.cosh (p.1 : ℂ))) ^ 2 -
              (Complex.cosh (p.1 : ℂ))⁻¹ ^ 2) * qb p := by ring
        _ = (-2 * (Complex.cosh (p.1 : ℂ))⁻¹ ^ 2 + 1) * qb p := by rw [halgC]
    have hqt : partialT q p = I * q p := by
      have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 p.2 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_id p.2)
      have he := (Complex.hasDerivAt_exp _).scomp p.2 (hid.const_mul I)
      have hm := he.const_mul (((Real.cosh p.1 : ℂ))⁻¹)
      rw [partialT_apply]
      change deriv (fun s : ℝ ↦ ((Real.cosh p.1 : ℂ))⁻¹ *
        (Complex.exp ∘ fun y : ℝ ↦ I * (y : ℂ)) s) p.2 = _
      rw [hm.deriv]; dsimp [q, smul_eq_mul]; ring
    have hqbt : partialT qb p = -I * qb p := by
      have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 p.2 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_id p.2)
      have he := (Complex.hasDerivAt_exp _).scomp p.2 (hid.const_mul (-I))
      have hm := he.const_mul (((Real.cosh p.1 : ℂ))⁻¹)
      rw [partialT_apply]
      change deriv (fun s : ℝ ↦ ((Real.cosh p.1 : ℂ))⁻¹ *
        (Complex.exp ∘ fun y : ℝ ↦ -I * (y : ℂ)) s) p.2 = _
      rw [hm.deriv]; dsimp [qb, smul_eq_mul]; ring
    rw [hqt, hqbt, hqxx, hqbxx, hprod p, deriv_aknsPotential]
    constructor <;> (push_cast; ring_nf; simp only [Complex.I_sq]; ring)
  have hflux_zero : ∀ x : ℝ, I * (qb (x, t₀) * partialX q (x, t₀) -
      q (x, t₀) * partialX qb (x, t₀)) = 0 := fun x ↦ by
    rw [hqx (x, t₀), hqbx (x, t₀)]; ring
  have hdt_zero : ∀ p : ℝ × ℝ, partialT (fun z ↦ qb z * q z) p = 0 := fun p ↦ by
    rw [funext hprod, partialT_apply]
    change deriv (fun _ : ℝ ↦ ((Real.cosh p.1 : ℂ))⁻¹ ^ 2) p.2 = 0
    exact deriv_const p.2 _
  have h_rho_int : Integrable (fun x : ℝ ↦ qb (x, t₀) * q (x, t₀)) := by
    have hbound : Integrable (fun x : ℝ ↦ (Real.cosh x)⁻¹ ^ 2) := by
      have hIoi : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi 0) := by
        refine integrableOn_Ioi_deriv_of_nonneg (a := (0 : ℝ)) (g := fun x ↦ -Real.exp (-x))
          (Real.continuous_exp.comp continuous_neg).neg.continuousWithinAt
          (fun x _ ↦ ?_) (fun x _ ↦ (Real.exp_pos (-x)).le)
          (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg)
        have hd := ((Real.hasDerivAt_exp (-x)).scomp x (hasDerivAt_neg x)).neg
        convert hd using 1
        · rfl
        · simp
      have hIio : IntegrableOn (fun x : ℝ ↦ Real.exp x) (Set.Iio 0) := by
        have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
        have hcomp := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
          (Homeomorph.neg ℝ).measurableEmbedding).2 hIoi
        rw [hpre] at hcomp
        exact hcomp.congr_fun (fun x _ ↦ by simp) measurableSet_Iio
      have hsum : Integrable (fun x : ℝ ↦ Real.exp (-|x|)) := by
        have huniv : Set.Iio (0 : ℝ) ∪ Set.Ioi 0 ∪ {0} = Set.univ := by
          ext x; rcases lt_trichotomy x 0 with h | h | h <;> simp [h]
        rw [← integrableOn_univ, ← huniv]
        refine (IntegrableOn.union ?_ ?_).union (integrableOn_singleton (hx := by simp))
        · refine hIio.congr_fun (fun x hx ↦ ?_) measurableSet_Iio
          rw [abs_of_neg hx, neg_neg]
        · refine hIoi.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
          rw [abs_of_pos hx]
      refine (hsum.const_mul 4).mono'
        (((Real.continuous_cosh.inv₀ fun x ↦ (Real.cosh_pos x).ne').pow 2).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      have hpos : 0 ≤ (Real.cosh x)⁻¹ ^ 2 := by positivity
      rw [Real.norm_of_nonneg hpos]
      have hle := cosh_inv_le_two_exp_neg_abs x
      have hexp_le : Real.exp (-2 * |x|) ≤ Real.exp (-|x|) := by
        rw [Real.exp_le_exp]; linarith [abs_nonneg x]
      calc (Real.cosh x)⁻¹ ^ 2 ≤ (2 * Real.exp (-|x|)) ^ 2 := by
            gcongr
        _ = 4 * Real.exp (-2 * |x|) := by
            rw [mul_pow, ← Real.exp_nat_mul]; norm_num
        _ ≤ 4 * Real.exp (-|x|) := by linarith
    have hfun : (fun x : ℝ ↦ qb (x, t₀) * q (x, t₀)) =
        fun x : ℝ ↦ (((Real.cosh x)⁻¹ ^ 2 : ℝ) : ℂ) := by
      ext x; rw [hprod (x, t₀)]; push_cast; rfl
    rw [hfun]
    exact Complex.ofRealCLM.integrable_comp hbound
  refine ⟨hq, hqb, hmakns, ?_, ?_⟩
  · exact makns_norm_improper_integral hq hqb hmakns
      (by simp only [hdt_zero]; exact integrable_zero _ _ _)
      (tendsto_const_nhds.congr fun x ↦ (hflux_zero x).symm)
      (tendsto_const_nhds.congr fun x ↦ (hflux_zero x).symm)
  · exact makns_norm_hasDerivAt hq hqb hmakns Filter.univ_mem h_rho_int
      (integrable_zero ℝ ℝ volume)
      (fun x t _ ↦ by simp only [hdt_zero, norm_zero, Pi.zero_apply, le_refl])
      (tendsto_const_nhds.congr fun x ↦ (hflux_zero x).symm)
      (tendsto_const_nhds.congr fun x ↦ (hflux_zero x).symm)

/-- Non-vacuity witness for `spacetime_improper_integral_eq_zero_of_isParityOdd`: the smooth,
non-zero, exponentially decaying parity-odd field `f(x, t) = x exp(-x² - t²)` satisfies all
continuity, parity-oddness, and slice/iterated integrability hypotheses, with
`∫_{-∞}^∞ dt ∫_{-∞}^∞ dx f(x, t) = 0`. -/
example :
    let f : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Real.exp (-(p.1 ^ 2) - p.2 ^ 2);
    Continuous f ∧ IsParityOdd 0 0 f ∧ f (1, 0) ≠ 0 ∧
      (∀ t : ℝ, Integrable (fun x ↦ f (x, t))) ∧
      Integrable (fun t ↦ ∫ x : ℝ, f (x, t)) ∧
      (∫ t : ℝ, ∫ x : ℝ, f (x, t)) = 0 := by
  intro f
  have hf_cont : Continuous f := by
    dsimp [f]
    exact Complex.continuous_ofReal.comp continuous_fst |>.mul
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp ((continuous_fst.pow 2).neg.sub (continuous_snd.pow 2))))
  have hf_odd : IsParityOdd 0 0 f := by
    rw [isParityOdd_iff]; intro p
    simp only [f, shiftedParity_apply]
    push_cast; ring_nf
  have hf_ne : f (1, 0) ≠ 0 := by
    simp [f]
  have hx_int : ∀ t : ℝ, Integrable (fun x ↦ f (x, t)) := fun t ↦ by
    have hrx : Integrable (fun x : ℝ ↦ x * Real.exp (-(x ^ 2))) := by
      have h := integrable_mul_exp_neg_mul_sq (b := (1 : ℝ)) one_pos
      simpa using h
    have hc : (fun x : ℝ ↦ f (x, t)) =
        fun x ↦ ((Real.exp (-(t ^ 2)) : ℝ) : ℂ) * ((x * Real.exp (-(x ^ 2)) : ℝ) : ℂ) := by
      ext x; dsimp [f]
      rw [show -(x ^ 2) - t ^ 2 = -(x ^ 2) + -(t ^ 2) by ring, Real.exp_add]
      push_cast; ring
    rw [hc]
    exact (Complex.ofRealCLM.integrable_comp hrx).const_mul _
  have hslice_zero : ∀ t : ℝ, (∫ x : ℝ, f (x, t)) = 0 := fun t ↦ by
    have heq : (∫ x : ℝ, f (x, t)) = -(∫ x : ℝ, f (x, t)) := by
      have hL₁ : Tendsto (fun L : ℝ ↦ ∫ x in (-L)..L, f (x, t)) atTop
          (𝓝 (∫ x : ℝ, f (x, t))) :=
        intervalIntegral_tendsto_integral (hx_int t) tendsto_neg_atTop_atBot tendsto_id
      have hL₂ : Tendsto (fun L : ℝ ↦ -(∫ x in (-L)..L, f (x, t))) atTop
          (𝓝 (-(∫ x : ℝ, f (x, t)))) := hL₁.neg
      have hsym : ∀ L : ℝ, (∫ x in (-L)..L, f (x, t)) = -(∫ x in (-L)..L, f (x, t)) := fun L ↦ by
        have hc := intervalIntegral.integral_comp_neg (fun x ↦ f (x, t)) (a := -L) (b := L)
        have hfneg : (fun x : ℝ ↦ f (-x, t)) = fun x ↦ -f (x, t) := funext fun x ↦ by
          dsimp [f]; push_cast; ring_nf
        rw [neg_neg, hfneg, intervalIntegral.integral_neg] at hc
        exact hc.symm
      exact tendsto_nhds_unique hL₁ (hL₂.congr fun L ↦ (hsym L).symm)
    linear_combination (1 / 2 : ℂ) * heq
  have ht_int : Integrable (fun t : ℝ ↦ ∫ x : ℝ, f (x, t)) := by
    simp only [hslice_zero]; exact integrable_zero _ _ _
  refine ⟨hf_cont, hf_odd, hf_ne, hx_int, ht_int,
    spacetime_improper_integral_eq_zero_of_isParityOdd hf_cont hf_odd hx_int ht_int⟩

end Papers.arxiv_2203_14745
