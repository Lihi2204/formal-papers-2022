module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hennes Hajduk, Dmitri Kuzmin,
   "Bound-preserving and entropy-stable algebraic flux correction schemes for the shallow water
   equations with topography", arXiv:2207.07261, https://arxiv.org/abs/2207.07261v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07261.ConservationLawAFC
public import Papers.arxiv_2207_07261.ContinuousAndTargetSWE
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wetting and Drying Algorithms, Flat-Bottom Entropy Bounds, and Boundary-Layer Friction Fix

Formalizes Section 4 of `arXiv:2207.07261v1` (`iccfd11-3003.tex`):

1. **Ricchiuto–Bollermann, AGP, and KP velocity fixes**: `rbVelocityFix`, `agpVelocityFix`,
`kpVelocityFix`, `kpDischargeUpdate`,
   continuity (`continuousOn_agpVelocityFix`, `continuousOn_kpVelocityFix`), threshold recovery,
   and sharp $O(1/\epsilon)$ velocity bounds (`norm_agpVelocityFix_le`, `norm_kpVelocityFix_le`).
2. **Flat-bottom entropy convexity and discrete bounds**:
   `sweFlatEntropy`, convexity on `{u | 0 < u.1}` (`convexOn_sweFlatEntropy`) and its dry
   extension (`convexOn_sweFlatEntropy_admissible`), forward-Euler bar-state bound
   (`sweFlatEntropy_barState_bound`), and SSP2/SSP3 extensions (`sweFlatEntropy_heunStep_bound`,
   `sweFlatEntropy_shuOsherStages_bound`, `sweFlatEntropy_shuOsherRK3_bound`).
3. **Entropy velocity fix and Erratum 2**: `entropyFixQ`, verbatim paper formula
   `entropyVelocityFixPaper`, counterexample `erratum2_entropyVelocityFixPaper_violates_bound`,
   and repaired formulas `entropyVelocityFix`, `entropyDischargeUpdate` satisfying
   `sweFlatEntropy_entropyDischargeUpdate_le`.
4. **Boundary-layer friction fix**:
   `blFrictionVelocity`, `blVelocityFix`, `blDischargeUpdate`, continuous transition at
   $h = \delta$ (`blVelocityFix_continuousOn`, `blVelocityFix_eq_of_ge`), and lake-at-rest
   preservation (`blVelocityFix_eq_zero_of_isDiscreteLakeAtRest`).

## Main declarations

- `Papers.arxiv_2207_07261.rbVelocityFix`, `Papers.arxiv_2207_07261.agpVelocityFix`,
  `Papers.arxiv_2207_07261.continuousOn_agpVelocityFix`,
  `Papers.arxiv_2207_07261.norm_agpVelocityFix_le`, `Papers.arxiv_2207_07261.kpVelocityFix`,
  `Papers.arxiv_2207_07261.kpDischargeUpdate`,
  `Papers.arxiv_2207_07261.continuousOn_kpVelocityFix`,
  `Papers.arxiv_2207_07261.norm_kpVelocityFix_le`.
- `Papers.arxiv_2207_07261.sweFlatEntropy`,
  `Papers.arxiv_2207_07261.convexOn_sweFlatEntropy`,
  `Papers.arxiv_2207_07261.convexOn_sweFlatEntropy_admissible`,
  `Papers.arxiv_2207_07261.sweFlatEntropy_barState_bound`,
  `Papers.arxiv_2207_07261.sweFlatEntropy_heunStep_bound`,
  `Papers.arxiv_2207_07261.sweFlatEntropy_shuOsherStages_bound`,
  `Papers.arxiv_2207_07261.sweFlatEntropy_shuOsherRK3_bound`.
- `Papers.arxiv_2207_07261.entropyFixQ`,
  `Papers.arxiv_2207_07261.entropyVelocityFixPaper`,
  `Papers.arxiv_2207_07261.erratum2_entropyVelocityFixPaper_violates_bound`,
  `Papers.arxiv_2207_07261.entropyVelocityFix`,
  `Papers.arxiv_2207_07261.entropyDischargeUpdate`,
  `Papers.arxiv_2207_07261.sweFlatEntropy_entropyDischargeUpdate_le`.
- `Papers.arxiv_2207_07261.blFrictionVelocity`, `Papers.arxiv_2207_07261.blVelocityFix`,
  `Papers.arxiv_2207_07261.blDischargeUpdate`,
  `Papers.arxiv_2207_07261.blVelocityFix_eq_of_ge`,
  `Papers.arxiv_2207_07261.blVelocityFix_continuousOn`,
  `Papers.arxiv_2207_07261.blVelocityFix_eq_zero_of_isDiscreteLakeAtRest`.

## Source correspondence

- `iccfd11-3003.tex`, Section 4 (`\label{sec:wad}`, lines 891–993).

## Formalization notes

- **Section 4 entropy velocity fix (`iccfd11-3003.tex`, lines 946–950)**: the unnumbered entropy
  velocity fix tests $|\widetilde{(h\mathbf{v})}_i| \le h_i Q_i$ against the old water height $h_i$
  instead of the updated height $\tilde{h}_i$. When $\tilde{h}_i < h_i$, `entropyVelocityFixPaper`
  fails to clamp and violates `\label{eq-entropy-bound}`
  (`erratum2_entropyVelocityFixPaper_violates_bound`). The sharp repair `entropyVelocityFix` checks
  $|\widetilde{(h\mathbf{v})}_i| \le \tilde{h}_i Q_i$ (and guards $\tilde{h}_i \le 0$ and negative
  radicands), giving `sweFlatEntropy_entropyDischargeUpdate_le`.
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2207_07261

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Ricchiuto–Bollermann, AGP, and KP Velocity Fixes -/

section ClassicalVelocityFixes

variable {d : ℕ}

/-- Ricchiuto–Bollermann dry-cell velocity cutoff (`L894`): sets velocity to `0` when `h < tol`,
and computes `h⁻¹ • hv` otherwise. -/
def rbVelocityFix (tol h : ℝ) (hv : Euc[d]) : Euc[d] :=
  if h < tol then 0 else h⁻¹ • hv

@[grind =]
theorem rbVelocityFix_apply (tol h : ℝ) (hv : Euc[d]) :
    rbVelocityFix tol h hv = if h < tol then 0 else h⁻¹ • hv := by
  unfold rbVelocityFix; rfl

theorem rbVelocityFix_eq_zero_of_lt {tol h : ℝ} (hlt : h < tol) (hv : Euc[d]) :
    rbVelocityFix tol h hv = 0 := by
  rw [rbVelocityFix_apply, ite_eq_left_iff.mpr fun hge ↦ (hge hlt).elim]

theorem rbVelocityFix_eq_inv_smul_of_le {tol h : ℝ} (hle : tol ≤ h) (hv : Euc[d]) :
    rbVelocityFix tol h hv = h⁻¹ • hv := by
  rw [rbVelocityFix_apply, ite_eq_right_iff.mpr fun hlt ↦ (not_lt_of_ge hle hlt).elim]

theorem rbVelocityFix_zero {tol : ℝ} (htol : 0 < tol) (hv : Euc[d]) :
    rbVelocityFix tol 0 hv = 0 :=
  rbVelocityFix_eq_zero_of_lt htol hv

/-- Azerad–Guermond–Popov (AGP) regularized velocity fix:
$\tilde{\mathbf{v}} = \frac{2 h (h\mathbf{v})}{h^2 + \max\{h, \epsilon\}^2}$. -/
def agpVelocityFix (eps h : ℝ) (hv : Euc[d]) : Euc[d] :=
  (2 * h / (h ^ 2 + (max h eps) ^ 2)) • hv

@[grind =]
theorem agpVelocityFix_apply (eps h : ℝ) (hv : Euc[d]) :
    agpVelocityFix eps h hv = (2 * h / (h ^ 2 + (max h eps) ^ 2)) • hv := by
  unfold agpVelocityFix; rfl

theorem agpVelocityFix_eq_inv_smul_of_le {eps h : ℝ} (heps : 0 < eps) (hle : eps ≤ h)
    (hv : Euc[d]) :
    agpVelocityFix eps h hv = h⁻¹ • hv := by
  rw [agpVelocityFix_apply, max_eq_left hle]
  congr 1
  have hh : h ≠ 0 := (heps.trans_le hle).ne'
  field_simp; ring

theorem agpVelocityFix_zero {eps : ℝ} (heps : 0 < eps) (hv : Euc[d]) :
    agpVelocityFix eps 0 hv = 0 := by
  have hden : (0 : ℝ) ^ 2 + (max 0 eps) ^ 2 ≠ 0 := by
    have : 0 < max 0 eps := lt_of_lt_of_le heps (le_max_right 0 eps)
    positivity
  rw [agpVelocityFix_apply, mul_zero, (div_eq_iff (c := (0 : ℝ)) hden).mpr (by ring), zero_smul]

/-- For `eps > 0`, `agpVelocityFix` depends continuously on `(h, hv)` on `{u | 0 ≤ u.1}`. -/
theorem continuousOn_agpVelocityFix {eps : ℝ} (heps : 0 < eps) :
    ContinuousOn (fun u : ℝ × Euc[d] ↦ agpVelocityFix eps u.1 u.2) {u | 0 ≤ u.1} := by
  simp_rw [agpVelocityFix_apply]
  have hden : Continuous (fun u : ℝ × Euc[d] ↦ u.1 ^ 2 + (max u.1 eps) ^ 2) :=
    (continuous_fst.pow 2).add ((continuous_fst.max continuous_const).pow 2)
  have hne : ∀ u : ℝ × Euc[d], u.1 ^ 2 + (max u.1 eps) ^ 2 ≠ 0 := fun u ↦ by
    have : 0 < max u.1 eps := lt_of_lt_of_le heps (le_max_right u.1 eps)
    positivity
  exact ((Continuous.div (continuous_const.mul continuous_fst) hden hne).smul
    continuous_snd).continuousOn

/-- Height-variable continuity of `agpVelocityFix` on `[0, ∞)` for `eps > 0`. -/
theorem continuousOn_agpVelocityFix_height {eps : ℝ} (heps : 0 < eps) (hv : Euc[d]) :
    ContinuousOn (fun h ↦ agpVelocityFix eps h hv) (Set.Ici 0) :=
  (continuousOn_agpVelocityFix heps).comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hh ↦ hh)

/-- For `eps > 0`, `‖agpVelocityFix eps h hv‖ ≤ ‖hv‖ / eps`, showing $O(1/\epsilon)$
velocity amplification near $h = \epsilon$ when `hv` stays bounded away from `0`. -/
theorem norm_agpVelocityFix_le {eps : ℝ} (heps : 0 < eps) (h : ℝ) (hv : Euc[d]) :
    ‖agpVelocityFix eps h hv‖ ≤ ‖hv‖ / eps := by
  rw [agpVelocityFix_apply, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos two_pos]
  have hmax : eps ≤ max h eps := le_max_right h eps
  have hden_pos : 0 < h ^ 2 + (max h eps) ^ 2 := by
    have : 0 < max h eps := lt_of_lt_of_le heps hmax; positivity
  rw [abs_of_pos hden_pos]
  have hsq_max : eps ^ 2 ≤ (max h eps) ^ 2 := sq_le_sq' (by linarith) hmax
  have ham : 2 * |h| * eps ≤ h ^ 2 + eps ^ 2 := by nlinarith [sq_nonneg (|h| - eps), sq_abs h]
  have hfrac : 2 * |h| / (h ^ 2 + (max h eps) ^ 2) ≤ 1 / eps := by
    rw [div_le_div_iff₀ hden_pos heps, one_mul]; linarith
  calc (2 * |h| / (h ^ 2 + (max h eps) ^ 2)) * ‖hv‖
      ≤ (1 / eps) * ‖hv‖ := mul_le_mul_of_nonneg_right hfrac (norm_nonneg hv)
    _ = ‖hv‖ / eps := by ring

theorem norm_agpVelocityFix_eps {eps : ℝ} (heps : 0 < eps) (hv : Euc[d]) :
    ‖agpVelocityFix eps eps hv‖ = ‖hv‖ / eps := by
  rw [agpVelocityFix_eq_inv_smul_of_le heps le_rfl, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos heps, inv_mul_eq_div]

/-- Kurganov–Petrova (KP) regularized velocity fix:
$\tilde{\mathbf{v}} = \frac{\sqrt{2}\, h\, (h\mathbf{v})}{\sqrt{h^4 + \max\{h, \epsilon\}^4}}$. -/
def kpVelocityFix (eps h : ℝ) (hv : Euc[d]) : Euc[d] :=
  (Real.sqrt 2 * h / Real.sqrt (h ^ 4 + (max h eps) ^ 4)) • hv

@[grind =]
theorem kpVelocityFix_apply (eps h : ℝ) (hv : Euc[d]) :
    kpVelocityFix eps h hv = (Real.sqrt 2 * h / Real.sqrt (h ^ 4 + (max h eps) ^ 4)) • hv := by
  unfold kpVelocityFix; rfl

/-- Kurganov–Petrova adjusted discharge `h • kpVelocityFix eps h hv` (`L914`). -/
def kpDischargeUpdate (eps h : ℝ) (hv : Euc[d]) : Euc[d] :=
  h • kpVelocityFix eps h hv

@[grind =]
theorem kpDischargeUpdate_apply (eps h : ℝ) (hv : Euc[d]) :
    kpDischargeUpdate eps h hv = h • kpVelocityFix eps h hv := by
  unfold kpDischargeUpdate; rfl

theorem kpVelocityFix_eq_inv_smul_of_le {eps h : ℝ} (heps : 0 < eps) (hle : eps ≤ h)
    (hv : Euc[d]) :
    kpVelocityFix eps h hv = h⁻¹ • hv := by
  rw [kpVelocityFix_apply, max_eq_left hle]
  congr 1
  have hh : h ≠ 0 := (heps.trans_le hle).ne'
  rw [show h ^ 4 + h ^ 4 = 2 * (h ^ 2) ^ 2 by ring, Real.sqrt_mul zero_le_two,
    Real.sqrt_sq (sq_nonneg h)]
  have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  field_simp

theorem kpDischargeUpdate_eq_of_le {eps h : ℝ} (heps : 0 < eps) (hle : eps ≤ h) (hv : Euc[d]) :
    kpDischargeUpdate eps h hv = hv := by
  rw [kpDischargeUpdate_apply, kpVelocityFix_eq_inv_smul_of_le heps hle, smul_smul,
    mul_inv_cancel₀ (heps.trans_le hle).ne', one_smul]

theorem kpVelocityFix_zero {eps : ℝ} (heps : 0 < eps) (hv : Euc[d]) :
    kpVelocityFix eps 0 hv = 0 := by
  have hden : Real.sqrt ((0 : ℝ) ^ 4 + (max 0 eps) ^ 4) ≠ 0 := by
    have : 0 < max 0 eps := lt_of_lt_of_le heps (le_max_right 0 eps)
    exact Real.sqrt_ne_zero'.mpr (by positivity)
  rw [kpVelocityFix_apply, mul_zero, (div_eq_iff (c := (0 : ℝ)) hden).mpr (by ring), zero_smul]

theorem kpDischargeUpdate_zero (eps : ℝ) (hv : Euc[d]) : kpDischargeUpdate eps 0 hv = 0 := by
  simp [kpDischargeUpdate_apply]

/-- For `eps > 0`, `kpVelocityFix` depends continuously on `(h, hv)` on `{u | 0 ≤ u.1}`. -/
theorem continuousOn_kpVelocityFix {eps : ℝ} (heps : 0 < eps) :
    ContinuousOn (fun u : ℝ × Euc[d] ↦ kpVelocityFix eps u.1 u.2) {u | 0 ≤ u.1} := by
  simp_rw [kpVelocityFix_apply]
  have hden : Continuous (fun u : ℝ × Euc[d] ↦ Real.sqrt (u.1 ^ 4 + (max u.1 eps) ^ 4)) :=
    ((continuous_fst.pow 4).add ((continuous_fst.max continuous_const).pow 4)).sqrt
  have hne : ∀ u : ℝ × Euc[d], Real.sqrt (u.1 ^ 4 + (max u.1 eps) ^ 4) ≠ 0 := fun u ↦ by
    have : 0 < max u.1 eps := lt_of_lt_of_le heps (le_max_right u.1 eps)
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  exact ((Continuous.div (continuous_const.mul continuous_fst) hden hne).smul
    continuous_snd).continuousOn

/-- Height-variable continuity of `kpVelocityFix` on `[0, ∞)` for `eps > 0`. -/
theorem continuousOn_kpVelocityFix_height {eps : ℝ} (heps : 0 < eps) (hv : Euc[d]) :
    ContinuousOn (fun h ↦ kpVelocityFix eps h hv) (Set.Ici 0) :=
  (continuousOn_kpVelocityFix heps).comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hh ↦ hh)

/-- For `eps > 0`, `‖kpVelocityFix eps h hv‖ ≤ ‖hv‖ / eps`, attained at `h = eps`. -/
theorem norm_kpVelocityFix_le {eps : ℝ} (heps : 0 < eps) (h : ℝ) (hv : Euc[d]) :
    ‖kpVelocityFix eps h hv‖ ≤ ‖hv‖ / eps := by
  rw [kpVelocityFix_apply, norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg 2)]
  have hmax : eps ≤ max h eps := le_max_right h eps
  have hpow_max : eps ^ 4 ≤ (max h eps) ^ 4 := pow_le_pow_left₀ heps.le hmax 4
  have hden_pos : 0 < Real.sqrt (h ^ 4 + (max h eps) ^ 4) :=
    Real.sqrt_pos.mpr (by have : 0 < max h eps := lt_of_lt_of_le heps hmax; positivity)
  rw [abs_of_pos hden_pos]
  have hfrac : Real.sqrt 2 * |h| / Real.sqrt (h ^ 4 + (max h eps) ^ 4) ≤ 1 / eps := by
    rw [div_le_div_iff₀ hden_pos heps, one_mul,
      ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * |h| * eps)]
    apply Real.sqrt_le_sqrt
    have hsq2 : (Real.sqrt 2 * |h| * eps) ^ 2 = 2 * h ^ 2 * eps ^ 2 := by
      calc (Real.sqrt 2 * |h| * eps) ^ 2
          = (Real.sqrt 2) ^ 2 * |h| ^ 2 * eps ^ 2 := by ring
        _ = 2 * h ^ 2 * eps ^ 2 := by rw [Real.sq_sqrt zero_le_two, sq_abs]
    have ham : 2 * h ^ 2 * eps ^ 2 ≤ h ^ 4 + eps ^ 4 := by nlinarith [sq_nonneg (h ^ 2 - eps ^ 2)]
    linarith
  calc (Real.sqrt 2 * |h| / Real.sqrt (h ^ 4 + (max h eps) ^ 4)) * ‖hv‖
      ≤ (1 / eps) * ‖hv‖ := mul_le_mul_of_nonneg_right hfrac (norm_nonneg hv)
    _ = ‖hv‖ / eps := by ring

theorem norm_kpVelocityFix_eps {eps : ℝ} (heps : 0 < eps) (hv : Euc[d]) :
    ‖kpVelocityFix eps eps hv‖ = ‖hv‖ / eps := by
  rw [kpVelocityFix_eq_inv_smul_of_le heps le_rfl, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos heps, inv_mul_eq_div]

end ClassicalVelocityFixes

/-! ### 2. Flat-Bottom Entropy Convexity and SSP RK Bounds -/

section FlatBottomEntropy

variable {d : ℕ}

/-- Flat-bottom shallow-water mathematical entropy
$\eta(h, h\mathbf{v}) = \frac{1}{2}\big(g h^2 + h^{-1} \|h\mathbf{v}\|^2\big)$
(`\label{eq-entropypair}` with $b \equiv 0$, `L929-933`). -/
def sweFlatEntropy (g h : ℝ) (hv : Euc[d]) : ℝ :=
  1 / 2 * (g * h ^ 2 + h⁻¹ * ‖hv‖ ^ 2)

@[grind =]
theorem sweFlatEntropy_apply (g h : ℝ) (hv : Euc[d]) :
    sweFlatEntropy g h hv = 1 / 2 * (g * h ^ 2 + h⁻¹ * ‖hv‖ ^ 2) := by
  unfold sweFlatEntropy; rfl

theorem sweFlatEntropy_zero_zero (g : ℝ) : sweFlatEntropy (d := d) g 0 0 = 0 := by
  simp [sweFlatEntropy_apply]

theorem sweFlatEntropy_eq_of_eq_smul (g h : ℝ) {hv v : Euc[d]} (hhv : hv = h • v) :
    sweFlatEntropy g h hv = 1 / 2 * (g * h ^ 2 + h * ‖v‖ ^ 2) := by
  rw [sweFlatEntropy_apply, hhv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1
  by_cases hh : h = 0
  · simp [hh]
  · field_simp

private lemma perspective_norm_sq_identity {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (a b : ℝ) (m₁ m₂ : Euc[d]) :
    (a * ‖m₁‖ ^ 2 / h₁ + b * ‖m₂‖ ^ 2 / h₂) * (a * h₁ + b * h₂) - ‖a • m₁ + b • m₂‖ ^ 2 =
      (a * b / (h₁ * h₂)) * ‖h₂ • m₁ - h₁ • m₂‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
  field_simp; ring

/-- For `0 ≤ g`, `sweFlatEntropy g` is convex on the open positive-height half-space
`{u : ℝ × Euc[d] | 0 < u.1}`. -/
theorem convexOn_sweFlatEntropy {g : ℝ} (hg : 0 ≤ g) :
    ConvexOn ℝ {u : ℝ × Euc[d] | 0 < u.1} (fun u ↦ sweFlatEntropy g u.1 u.2) := by
  refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, fun x hx y hy a b ha hb hab ↦ ?_⟩
  · change 0 < a * x.1 + b * y.1
    rcases ha.eq_or_lt with rfl | ha_pos
    · rw [zero_add] at hab; rw [hab, zero_mul, zero_add, one_mul]; exact hy
    · nlinarith [show 0 < x.1 from hx, show 0 < y.1 from hy]
  · change sweFlatEntropy g (a * x.1 + b * y.1) (a • x.2 + b • y.2) ≤
      a * sweFlatEntropy g x.1 x.2 + b * sweFlatEntropy g y.1 y.2
    have hx1 : 0 < x.1 := hx; have hy1 : 0 < y.1 := hy
    have hh : 0 < a * x.1 + b * y.1 := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · rw [zero_add] at hab; rw [hab]; simpa using hy1
      · nlinarith
    have hpot : g * (a * x.1 + b * y.1) ^ 2 ≤ a * (g * x.1 ^ 2) + b * (g * y.1 ^ 2) := by
      have hdiff : a * x.1 ^ 2 + b * y.1 ^ 2 - (a * x.1 + b * y.1) ^ 2 =
          a * b * (x.1 - y.1) ^ 2 := by
        calc a * x.1 ^ 2 + b * y.1 ^ 2 - (a * x.1 + b * y.1) ^ 2
            = (a + b) * (a * x.1 ^ 2 + b * y.1 ^ 2) - (a * x.1 + b * y.1) ^ 2 := by
              rw [hab, one_mul]
          _ = a * b * (x.1 - y.1) ^ 2 := by ring
      have hsq : (a * x.1 + b * y.1) ^ 2 ≤ a * x.1 ^ 2 + b * y.1 ^ 2 := by
        nlinarith [mul_nonneg ha hb, sq_nonneg (x.1 - y.1)]
      nlinarith
    have hid := perspective_norm_sq_identity hx1.ne' hy1.ne' a b x.2 y.2
    have hrhs_nn : 0 ≤ (a * b / (x.1 * y.1)) * ‖y.1 • x.2 - x.1 • y.2‖ ^ 2 := by positivity
    have hkin : (a * x.1 + b * y.1)⁻¹ * ‖a • x.2 + b • y.2‖ ^ 2 ≤
        a * (x.1⁻¹ * ‖x.2‖ ^ 2) + b * (y.1⁻¹ * ‖y.2‖ ^ 2) := by
      rw [inv_mul_le_iff₀ hh]
      calc ‖a • x.2 + b • y.2‖ ^ 2
          ≤ (a * ‖x.2‖ ^ 2 / x.1 + b * ‖y.2‖ ^ 2 / y.1) * (a * x.1 + b * y.1) := by linarith
        _ = (a * x.1 + b * y.1) * (a * (x.1⁻¹ * ‖x.2‖ ^ 2) + b * (y.1⁻¹ * ‖y.2‖ ^ 2)) := by ring
    rw [sweFlatEntropy_apply, sweFlatEntropy_apply, sweFlatEntropy_apply]; linarith

/-- For `0 ≤ g`, `sweFlatEntropy g` remains convex on the dry-inclusive admissible set
`{u : ℝ × Euc[d] | 0 < u.1 ∨ (u.1 = 0 ∧ u.2 = 0)}`. -/
theorem convexOn_sweFlatEntropy_admissible {g : ℝ} (hg : 0 ≤ g) :
    ConvexOn ℝ {u : ℝ × Euc[d] | 0 < u.1 ∨ (u.1 = 0 ∧ u.2 = 0)}
      (fun u ↦ sweFlatEntropy g u.1 u.2) := by
  have hconv_open := convexOn_sweFlatEntropy (d := d) hg
  have hzero_case : ∀ {w : ℝ × Euc[d]}, 0 < w.1 → ∀ {a b : ℝ},
      0 ≤ a → 0 ≤ b → a + b = 1 →
      (0 < b * w.1 ∨ (b * w.1 = 0 ∧ b • w.2 = 0)) ∧
        sweFlatEntropy g (b * w.1) (b • w.2) ≤ b * sweFlatEntropy g w.1 w.2 := by
    intro w hw a b ha hb hab
    rcases hb.eq_or_lt with rfl | hb_pos
    · simp [sweFlatEntropy_zero_zero]
    · refine ⟨Or.inl (mul_pos hb_pos hw), ?_⟩
      have hbb : b ^ 2 ≤ b := by nlinarith
      rw [sweFlatEntropy_apply, sweFlatEntropy_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos hb_pos, mul_pow, mul_pow, mul_inv]
      rw [show b⁻¹ * w.1⁻¹ * (b ^ 2 * ‖w.2‖ ^ 2) = b * (w.1⁻¹ * ‖w.2‖ ^ 2) by
        field_simp [hb_pos.ne']]
      have hpot : g * (b ^ 2 * w.1 ^ 2) ≤ b * (g * w.1 ^ 2) := by
        nlinarith [mul_nonneg hg (sq_nonneg w.1)]
      linarith
  refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, fun x hx y hy a b ha hb hab ↦ ?_⟩
  · rcases hx with hx_pos | ⟨hx0, hxm0⟩
    · rcases hy with hy_pos | ⟨hy0, hym0⟩
      · exact Or.inl (hconv_open.1 hx_pos hy_pos ha hb hab)
      · simpa [Prod.smul_mk, smul_eq_mul, hy0, hym0, add_comm] using
          (hzero_case hx_pos hb ha (add_comm b a ▸ hab)).1
    · rcases hy with hy_pos | ⟨hy0, hym0⟩
      · simpa [Prod.smul_mk, smul_eq_mul, hx0, hxm0] using (hzero_case hy_pos ha hb hab).1
      · exact Or.inr ⟨by simp [hx0, hy0], by simp [hxm0, hym0]⟩
  · change sweFlatEntropy g (a * x.1 + b * y.1) (a • x.2 + b • y.2) ≤
      a * sweFlatEntropy g x.1 x.2 + b * sweFlatEntropy g y.1 y.2
    rcases hx with hx_pos | ⟨hx0, hxm0⟩
    · rcases hy with hy_pos | ⟨hy0, hym0⟩
      · exact hconv_open.2 hx_pos hy_pos ha hb hab
      · simpa [hy0, hym0, sweFlatEntropy_zero_zero] using
          (hzero_case hx_pos hb ha (add_comm b a ▸ hab)).2
    · rcases hy with hy_pos | ⟨hy0, hym0⟩
      · simpa [hx0, hxm0, sweFlatEntropy_zero_zero] using (hzero_case hy_pos ha hb hab).2
      · simp [hx0, hxm0, hy0, hym0, sweFlatEntropy_zero_zero]

/-- **Forward-Euler flat-bottom entropy bound**: under the CFL
condition $1 - \frac{\Delta t}{m_i} \sum_{j \in s} 2 d_{ij} \ge 0$, admissible states yield an
admissible forward-Euler update satisfying $\eta(u_i^{\mathrm{FE}}) \le \eta_i^{\max}$. -/
theorem sweFlatEntropy_barState_bound {ι : Type*} {g : ℝ} (hg : 0 ≤ g)
    (s : Finset ι) (d_coeff : ι → ℝ) (m_i dt : ℝ)
    (u_i : ℝ × Euc[d]) (ubar : ι → ℝ × Euc[d])
    (hdt : 0 ≤ dt) (hm : 0 < m_i) (hd : ∀ j ∈ s, 0 ≤ d_coeff j)
    (hcfl : 0 ≤ 1 - (dt / m_i) * ∑ j ∈ s, 2 * d_coeff j)
    (hu : 0 < u_i.1 ∨ (u_i.1 = 0 ∧ u_i.2 = 0))
    (hbar : ∀ j ∈ s, 0 < (ubar j).1 ∨ ((ubar j).1 = 0 ∧ (ubar j).2 = 0)) :
    let u_FE := u_i + (dt / m_i) • ∑ j ∈ s, (2 * d_coeff j) • (ubar j - u_i)
    (0 < u_FE.1 ∨ (u_FE.1 = 0 ∧ u_FE.2 = 0)) ∧
      sweFlatEntropy g u_FE.1 u_FE.2 ≤
        (1 - (dt / m_i) * ∑ j ∈ s, 2 * d_coeff j) * sweFlatEntropy g u_i.1 u_i.2 +
          (dt / m_i) * ∑ j ∈ s, (2 * d_coeff j) * sweFlatEntropy g (ubar j).1 (ubar j).2 := by
  intro u_FE
  have hconv := convexOn_sweFlatEntropy_admissible (d := d) hg
  refine ⟨forwardEuler_barState_mem_convex hconv.1 hdt hm hd hcfl hu hbar, ?_⟩
  rw [show u_FE = (1 - (dt / m_i) * ∑ j ∈ s, 2 * d_coeff j) • u_i +
      ∑ j ∈ s, (dt / m_i * (2 * d_coeff j)) • ubar j from
    forwardEuler_barState_eq_convexComb s d_coeff m_i dt u_i ubar]
  set S : ℝ := dt / m_i * ∑ j ∈ s, 2 * d_coeff j
  have hS_nn : 0 ≤ S :=
    mul_nonneg (div_nonneg hdt hm.le) (Finset.sum_nonneg fun j hj ↦ by linarith [hd j hj])
  by_cases hS0 : S = 0
  · have hterm_zero : ∀ j ∈ s, dt / m_i * (2 * d_coeff j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
        mul_nonneg (div_nonneg hdt hm.le) (by linarith [hd j hj])).mp
        (by rw [← Finset.mul_sum]; exact hS0)
    have hsum_vec : ∑ j ∈ s, (dt / m_i * (2 * d_coeff j)) • ubar j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hterm_zero j hj, zero_smul]
    rw [hS0, sub_zero, one_smul, hsum_vec, add_zero, one_mul]
    by_cases hdtm : dt / m_i = 0
    · rw [hdtm, zero_mul, add_zero]
    · have hsum_ent : ∑ j ∈ s, (2 * d_coeff j) * sweFlatEntropy g (ubar j).1 (ubar j).2 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [(mul_eq_zero.mp (hterm_zero j hj)).resolve_left hdtm, zero_mul]
      rw [hsum_ent, mul_zero, add_zero]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    let w : ι → ℝ := fun j ↦ (dt / m_i * (2 * d_coeff j)) / S
    have hw_nn : ∀ j ∈ s, 0 ≤ w j := fun j hj ↦
      div_nonneg (mul_nonneg (div_nonneg hdt hm.le) (by linarith [hd j hj])) hS_pos.le
    have hw_sum : ∑ j ∈ s, w j = 1 := by
      simp_rw [w, ← Finset.sum_div, show ∑ j ∈ s, dt / m_i * (2 * d_coeff j) = S by
        rw [← Finset.mul_sum]]
      exact div_self hS_pos.ne'
    let y : ℝ × Euc[d] := ∑ j ∈ s, w j • ubar j
    have hy_eq : S • y = ∑ j ∈ s, (dt / m_i * (2 * d_coeff j)) • ubar j := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hS_pos.ne']
    have hjensen : sweFlatEntropy g y.1 y.2 ≤
        ∑ j ∈ s, w j * sweFlatEntropy g (ubar j).1 (ubar j).2 := by
      simpa [smul_eq_mul] using hconv.map_sum_le hw_nn hw_sum hbar
    have hcomb := hconv.2 hu (hconv.1.sum_mem hw_nn hw_sum hbar) hcfl hS_nn (by ring)
    rw [← hy_eq]
    refine hcomb.trans (add_le_add le_rfl ?_)
    calc S * sweFlatEntropy g y.1 y.2
        ≤ S * ∑ j ∈ s, w j * sweFlatEntropy g (ubar j).1 (ubar j).2 :=
          mul_le_mul_of_nonneg_left hjensen hS_pos.le
      _ = ∑ j ∈ s, (dt / m_i) * ((2 * d_coeff j) * sweFlatEntropy g (ubar j).1 (ubar j).2) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp only [w]; field_simp [hS_pos.ne']
      _ = (dt / m_i) * ∑ j ∈ s, (2 * d_coeff j) * sweFlatEntropy g (ubar j).1 (ubar j).2 :=
          (Finset.mul_sum _ _ _).symm

/-- The dry-inclusive admissible sublevel set `{u | ∀ k, u k ∈ A ∧ η(u k) ≤ M k}` is convex. -/
theorem convex_sweFlatEntropy_sublevel {ι : Type*} {g : ℝ} (hg : 0 ≤ g) (M : ι → ℝ) :
    Convex ℝ {u : ι → ℝ × Euc[d] |
      ∀ k, (0 < (u k).1 ∨ ((u k).1 = 0 ∧ (u k).2 = 0)) ∧
        sweFlatEntropy g (u k).1 (u k).2 ≤ M k} := by
  have hconv := convexOn_sweFlatEntropy_admissible (d := d) hg
  intro u hu v hv a b ha hb hab k
  refine ⟨hconv.1 (hu k).1 (hv k).1 ha hb hab, ?_⟩
  have hle : sweFlatEntropy g (a * (u k).1 + b * (v k).1) (a • (u k).2 + b • (v k).2) ≤
      a * sweFlatEntropy g (u k).1 (u k).2 + b * sweFlatEntropy g (v k).1 (v k).2 :=
    hconv.2 (hu k).1 (hv k).1 ha hb hab
  have h1 := mul_le_mul_of_nonneg_left (hu k).2 ha
  have h2 := mul_le_mul_of_nonneg_left (hv k).2 hb
  have hM : a * M k + b * M k = M k := by rw [← add_mul, hab, one_mul]
  change sweFlatEntropy g (a * (u k).1 + b * (v k).1) (a • (u k).2 + b • (v k).2) ≤ M k
  linarith

/-- **SSP2 (Heun) flat-bottom entropy bound** (`L952`): using `heunStep_eq_convexComb`, if
forward Euler maps admissible states into admissible states bounded by `η_bound u`, then
`heunStep L dt u₀` remains admissible with
`η(heunStep L dt u₀ i) ≤ 1/2 * η(u₀ i) + 1/2 * η_bound (E_dt u₀) i`. -/
theorem sweFlatEntropy_heunStep_bound {ι : Type*} {g : ℝ} (hg : 0 ≤ g)
    {L : (ι → ℝ × Euc[d]) → (ι → ℝ × Euc[d])} {dt : ℝ}
    {η_bound : (ι → ℝ × Euc[d]) → ι → ℝ} {u₀ : ι → ℝ × Euc[d]}
    (hu₀ : ∀ k, 0 < (u₀ k).1 ∨ ((u₀ k).1 = 0 ∧ (u₀ k).2 = 0))
    (hFE : ∀ u : ι → ℝ × Euc[d],
      (∀ k, 0 < (u k).1 ∨ ((u k).1 = 0 ∧ (u k).2 = 0)) →
      ∀ k, (0 < (forwardEulerStep L dt u k).1 ∨
          ((forwardEulerStep L dt u k).1 = 0 ∧ (forwardEulerStep L dt u k).2 = 0)) ∧
        sweFlatEntropy g (forwardEulerStep L dt u k).1 (forwardEulerStep L dt u k).2 ≤
          η_bound u k)
    (i : ι) :
    (0 < (heunStep L dt u₀ i).1 ∨
        ((heunStep L dt u₀ i).1 = 0 ∧ (heunStep L dt u₀ i).2 = 0)) ∧
      sweFlatEntropy g (heunStep L dt u₀ i).1 (heunStep L dt u₀ i).2 ≤
        (1 / 2 : ℝ) * sweFlatEntropy g (u₀ i).1 (u₀ i).2 +
          (1 / 2 : ℝ) * η_bound (forwardEulerStep L dt u₀) i := by
  have hconv := convexOn_sweFlatEntropy_admissible (d := d) hg
  have hu₂ := hFE (forwardEulerStep L dt u₀) (fun k ↦ (hFE u₀ hu₀ k).1) i
  rw [heunStep_eq_convexComb, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
  refine ⟨hconv.1 (hu₀ i) hu₂.1 (by norm_num) (by norm_num) (by norm_num), ?_⟩
  have hle : sweFlatEntropy g
        ((1 / 2 : ℝ) * (u₀ i).1 +
          (1 / 2 : ℝ) * (forwardEulerStep L dt (forwardEulerStep L dt u₀) i).1)
        ((1 / 2 : ℝ) • (u₀ i).2 +
          (1 / 2 : ℝ) • (forwardEulerStep L dt (forwardEulerStep L dt u₀) i).2) ≤
      (1 / 2 : ℝ) * sweFlatEntropy g (u₀ i).1 (u₀ i).2 +
        (1 / 2 : ℝ) * sweFlatEntropy g
          (forwardEulerStep L dt (forwardEulerStep L dt u₀) i).1
          (forwardEulerStep L dt (forwardEulerStep L dt u₀) i).2 :=
    hconv.2 (hu₀ i) hu₂.1 (by norm_num) (by norm_num) (by norm_num)
  change sweFlatEntropy g
      ((1 / 2 : ℝ) * (u₀ i).1 +
        (1 / 2 : ℝ) * (forwardEulerStep L dt (forwardEulerStep L dt u₀) i).1)
      ((1 / 2 : ℝ) • (u₀ i).2 +
        (1 / 2 : ℝ) • (forwardEulerStep L dt (forwardEulerStep L dt u₀) i).2) ≤ _
  linarith [hu₂.2]

private lemma shuOsher_step_time_mem {α β : ℕ → ℕ → ℝ} {τ_FE Δt : ℝ} {s m : ℕ} (hm : m + 1 ≤ s)
    (hα_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ α i k)
    (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α i k) = 1)
    (hβ_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ β i k) (hΔt : 0 ≤ Δt)
    (hcfl : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, Δt * β i k ≤ τ_FE * α i k) (k : Fin (m + 1)) :
    (if α (m + 1) k = 0 then 0 else Δt * β (m + 1) k / α (m + 1) k) ∈ Set.Icc 0 τ_FE := by
  have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
  by_cases hα0 : α (m + 1) k = 0
  · have h0_le : 0 ≤ τ_FE := by
      by_contra hneg; push Not at hneg
      have hsum1 := hα_sum (m + 1) hm1 hm
      have hj_ex : ∃ j : Fin (m + 1), 0 < α (m + 1) j := by
        by_contra hall; push Not at hall
        have : ∑ j : Fin (m + 1), α (m + 1) j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hall j
        linarith
      obtain ⟨j, _⟩ := hj_ex
      have := mul_nonneg hΔt (hβ_nonneg (m + 1) hm1 hm j)
      have := hcfl (m + 1) hm1 hm j
      nlinarith
    rw [ite_eq_left_iff.mpr fun h ↦ (h hα0).elim]; exact ⟨le_rfl, h0_le⟩
  · have hα_pos : 0 < α (m + 1) k := lt_of_le_of_ne (hα_nonneg (m + 1) hm1 hm k) (Ne.symm hα0)
    rw [ite_eq_right_iff.mpr fun h ↦ (hα0 h).elim]
    exact ⟨div_nonneg (mul_nonneg hΔt (hβ_nonneg (m + 1) hm1 hm k)) hα_pos.le,
      (div_le_iff₀ hα_pos).mpr (hcfl (m + 1) hm1 hm k)⟩

/-- **General Shu–Osher SSP stagewise flat-bottom entropy bound** (`L952`): for any Shu–Osher
parameters `(α, β)` satisfying convex combination and CFL conditions, every stage stays
admissible and obeys the convex-combination entropy estimate over its forward-Euler substeps. -/
theorem sweFlatEntropy_shuOsherStages_bound {ι : Type*} {g : ℝ} (hg : 0 ≤ g)
    {L : (ι → ℝ × Euc[d]) → (ι → ℝ × Euc[d])} {α β : ℕ → ℕ → ℝ} {τ_FE Δt : ℝ} {s : ℕ}
    {η_bound : ℝ → (ι → ℝ × Euc[d]) → ι → ℝ} {u₀ : ι → ℝ × Euc[d]}
    (hu₀ : ∀ k, 0 < (u₀ k).1 ∨ ((u₀ k).1 = 0 ∧ (u₀ k).2 = 0))
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : ι → ℝ × Euc[d],
      (∀ k, 0 < (u k).1 ∨ ((u k).1 = 0 ∧ (u k).2 = 0)) →
      ∀ k, (0 < (forwardEulerStep L τ u k).1 ∨
          ((forwardEulerStep L τ u k).1 = 0 ∧ (forwardEulerStep L τ u k).2 = 0)) ∧
        sweFlatEntropy g (forwardEulerStep L τ u k).1 (forwardEulerStep L τ u k).2 ≤
          η_bound τ u k)
    (hα_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ α i k)
    (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α i k) = 1)
    (hβ_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ β i k) (hΔt : 0 ≤ Δt)
    (hcfl : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, Δt * β i k ≤ τ_FE * α i k) :
    (∀ m ≤ s, ∀ i, 0 < (shuOsherStages α β L Δt u₀ m i).1 ∨
        ((shuOsherStages α β L Δt u₀ m i).1 = 0 ∧ (shuOsherStages α β L Δt u₀ m i).2 = 0)) ∧
      ∀ m, m + 1 ≤ s → ∀ i,
        sweFlatEntropy g (shuOsherStages α β L Δt u₀ (m + 1) i).1
            (shuOsherStages α β L Δt u₀ (m + 1) i).2 ≤
          ∑ k : Fin (m + 1), α (m + 1) k *
            η_bound (if α (m + 1) k = 0 then 0 else Δt * β (m + 1) k / α (m + 1) k)
              (shuOsherStages α β L Δt u₀ k) i := by
  have hconv := convexOn_sweFlatEntropy_admissible (d := d) hg
  let S : Set (ι → ℝ × Euc[d]) := {u | ∀ k, 0 < (u k).1 ∨ ((u k).1 = 0 ∧ (u k).2 = 0)}
  have hS : Convex ℝ S := fun x hx y hy a b ha hb hab k ↦ hconv.1 (hx k) (hy k) ha hb hab
  have hadm : ∀ m ≤ s, ∀ i, 0 < (shuOsherStages α β L Δt u₀ m i).1 ∨
      ((shuOsherStages α β L Δt u₀ m i).1 = 0 ∧ (shuOsherStages α β L Δt u₀ m i).2 = 0) :=
    fun m hm i ↦ shuOsherStages_mem_convex hS (fun τ hτ u hu k ↦ (hFE τ hτ u hu k).1)
      hα_nonneg hα_sum hβ_nonneg hΔt hcfl hu₀ m hm i
  refine ⟨hadm, fun m hm i ↦ ?_⟩
  have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
  let τ : Fin (m + 1) → ℝ := fun k ↦
    if α (m + 1) k = 0 then 0 else Δt * β (m + 1) k / α (m + 1) k
  let v : Fin (m + 1) → ℝ × Euc[d] :=
    fun k ↦ forwardEulerStep L (τ k) (shuOsherStages α β L Δt u₀ k) i
  have hτ_mem := shuOsher_step_time_mem hm hα_nonneg hα_sum hβ_nonneg hΔt hcfl
  have hstage_eq : shuOsherStages α β L Δt u₀ (m + 1) i =
      ∑ k : Fin (m + 1), α (m + 1) k • v k := by
    have hterm : ∀ k : Fin (m + 1),
        α (m + 1) k • shuOsherStages α β L Δt u₀ k +
            (Δt * β (m + 1) k) • L (shuOsherStages α β L Δt u₀ k) =
          α (m + 1) k • forwardEulerStep L (τ k) (shuOsherStages α β L Δt u₀ k) := fun k ↦ by
      by_cases hα0 : α (m + 1) k = 0
      · have hΔβ0 : Δt * β (m + 1) k = 0 := le_antisymm
          (by simpa [hα0] using hcfl (m + 1) hm1 hm k)
          (mul_nonneg hΔt (hβ_nonneg (m + 1) hm1 hm k))
        simp [τ, hα0, hΔβ0]
      · simp only [τ, hα0, ↓reduceIte, forwardEulerStep_apply, smul_add, smul_smul]
        rw [mul_div_cancel₀ _ hα0]
    have hsum : shuOsherStages α β L Δt u₀ (m + 1) =
        ∑ k : Fin (m + 1),
          α (m + 1) k • forwardEulerStep L (τ k) (shuOsherStages α β L Δt u₀ k) :=
      (shuOsherStages_succ α β L Δt u₀ m).trans (Finset.sum_congr rfl fun k _ ↦ hterm k)
    simpa only [Finset.sum_apply, Pi.smul_apply] using congrFun hsum i
  have hv_adm : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))),
      0 < (v k).1 ∨ ((v k).1 = 0 ∧ (v k).2 = 0) := fun k _ ↦
    (hFE (τ k) (hτ_mem k) _ (fun j ↦ hadm k
      ((Nat.le_of_lt_succ k.2).trans (Nat.le_of_succ_le hm)) j) i).1
  rw [hstage_eq]
  have hjensen : sweFlatEntropy g (∑ k : Fin (m + 1), α (m + 1) k • v k).1
        (∑ k : Fin (m + 1), α (m + 1) k • v k).2 ≤
      ∑ k : Fin (m + 1), α (m + 1) k * sweFlatEntropy g (v k).1 (v k).2 := by
    simpa [smul_eq_mul] using hconv.map_sum_le
      (fun k _ ↦ hα_nonneg (m + 1) hm1 hm k) (hα_sum (m + 1) hm1 hm) hv_adm
  exact hjensen.trans (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
    (hFE (τ k) (hτ_mem k) _ (fun j ↦ hadm k
      ((Nat.le_of_lt_succ k.2).trans (Nat.le_of_succ_le hm)) j) i).2
    (hα_nonneg (m + 1) hm1 hm k))

/-- **SSP3 (Shu–Osher RK3) flat-bottom entropy bound** (`L952`): under `0 ≤ Δt ≤ τ_FE`, if
forward Euler preserves the dry-inclusive admissible sublevel set `{u | ∀ k, u k ∈ A ∧
sweFlatEntropy g (u k).1 (u k).2 ≤ M k}`, then all Shu–Osher RK3 stages `0 ≤ m ≤ 3` and the
`shuOsherRK3Tableau` readout preserve admissibility and the entropy bound `M`. -/
theorem sweFlatEntropy_shuOsherRK3_bound {ι : Type*} {g : ℝ} (hg : 0 ≤ g)
    {L : (ι → ℝ × Euc[d]) → (ι → ℝ × Euc[d])} {τ_FE Δt : ℝ} {M : ι → ℝ}
    {u₀ : ι → ℝ × Euc[d]} (hΔt : 0 ≤ Δt) (hΔt_le : Δt ≤ τ_FE)
    (hu₀ : ∀ k, (0 < (u₀ k).1 ∨ ((u₀ k).1 = 0 ∧ (u₀ k).2 = 0)) ∧
      sweFlatEntropy g (u₀ k).1 (u₀ k).2 ≤ M k)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : ι → ℝ × Euc[d],
      (∀ k, (0 < (u k).1 ∨ ((u k).1 = 0 ∧ (u k).2 = 0)) ∧
        sweFlatEntropy g (u k).1 (u k).2 ≤ M k) →
      ∀ k, (0 < (forwardEulerStep L τ u k).1 ∨
          ((forwardEulerStep L τ u k).1 = 0 ∧ (forwardEulerStep L τ u k).2 = 0)) ∧
        sweFlatEntropy g (forwardEulerStep L τ u k).1 (forwardEulerStep L τ u k).2 ≤ M k) :
    let stages := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀
    let u_out := shuOsherRK3Tableau.stageOut L Δt u₀ (fun i : Fin 3 ↦ stages i)
    (∀ m ≤ 3, ∀ k, (0 < (stages m k).1 ∨ ((stages m k).1 = 0 ∧ (stages m k).2 = 0)) ∧
      sweFlatEntropy g (stages m k).1 (stages m k).2 ≤ M k) ∧
    ∀ k, (0 < (u_out k).1 ∨ ((u_out k).1 = 0 ∧ (u_out k).2 = 0)) ∧
      sweFlatEntropy g (u_out k).1 (u_out k).2 ≤ M k :=
  shuOsherRK3_mem_convex (convex_sweFlatEntropy_sublevel hg M)
    (fun τ hτ u hu k ↦ hFE τ hτ u hu k) hΔt hΔt_le hu₀

private lemma rk3_coeff_props (i k : ℕ) :
    0 ≤ shuOsherRK3Alpha i k ∧ 0 ≤ shuOsherRK3Beta i k ∧
      shuOsherRK3Beta i k ≤ shuOsherRK3Alpha i k := by
  match i, k with
  | 1, 0 => rw [show shuOsherRK3Alpha 1 0 = 1 from rfl,
      show shuOsherRK3Beta 1 0 = 1 from rfl]; norm_num
  | 2, 0 => rw [show shuOsherRK3Alpha 2 0 = 3 / 4 from rfl,
      show shuOsherRK3Beta 2 0 = 0 from rfl]; norm_num
  | 2, 1 => rw [show shuOsherRK3Alpha 2 1 = 1 / 4 from rfl,
      show shuOsherRK3Beta 2 1 = 1 / 4 from rfl]; norm_num
  | 3, 0 => rw [show shuOsherRK3Alpha 3 0 = 1 / 3 from rfl,
      show shuOsherRK3Beta 3 0 = 0 from rfl]; norm_num
  | 3, 1 => rw [show shuOsherRK3Alpha 3 1 = 0 from rfl,
      show shuOsherRK3Beta 3 1 = 0 from rfl]; norm_num
  | 3, 2 => rw [show shuOsherRK3Alpha 3 2 = 2 / 3 from rfl,
      show shuOsherRK3Beta 3 2 = 2 / 3 from rfl]; norm_num
  | 0, k => rw [show shuOsherRK3Alpha 0 k = 0 from rfl,
      show shuOsherRK3Beta 0 k = 0 from rfl]; norm_num
  | 1, k + 1 => rw [show shuOsherRK3Alpha 1 (k + 1) = 0 from rfl,
      show shuOsherRK3Beta 1 (k + 1) = 0 from rfl]; norm_num
  | 2, k + 2 => rw [show shuOsherRK3Alpha 2 (k + 2) = 0 from rfl,
      show shuOsherRK3Beta 2 (k + 2) = 0 from rfl]; norm_num
  | 3, k + 3 => rw [show shuOsherRK3Alpha 3 (k + 3) = 0 from rfl,
      show shuOsherRK3Beta 3 (k + 3) = 0 from rfl]; norm_num
  | i + 4, k => rw [show shuOsherRK3Alpha (i + 4) k = 0 from rfl,
      show shuOsherRK3Beta (i + 4) k = 0 from rfl]; norm_num

private lemma rk3_alpha_sum {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    (∑ k : Fin i, shuOsherRK3Alpha i k) = 1 := by
  have h10 : shuOsherRK3Alpha 1 0 = 1 := rfl
  have h20 : shuOsherRK3Alpha 2 0 = 3 / 4 := rfl
  have h21 : shuOsherRK3Alpha 2 1 = 1 / 4 := rfl
  have h30 : shuOsherRK3Alpha 3 0 = 1 / 3 := rfl
  have h31 : shuOsherRK3Alpha 3 1 = 0 := rfl
  have h32 : shuOsherRK3Alpha 3 2 = 2 / 3 := rfl
  interval_cases i
  · simp [h10]
  · simp [Fin.sum_univ_two, h20, h21]; norm_num
  · simp [Fin.sum_univ_three, h30, h31, h32]; norm_num

/-- **SSP3 (Shu–Osher RK3) stagewise flat-bottom entropy bound** (`L952`): under `0 ≤ Δt ≤ τ_FE`,
if every forward-Euler substep `τ ∈ [0, τ_FE]` maps admissible states to admissible states bounded
by `η_bound τ u`, then stage 3 stays admissible with
`η(u^{(3)}_i) ≤ 1/3 * η_bound 0 u₀ i + 2/3 * η_bound Δt u^{(2)} i`. -/
theorem sweFlatEntropy_shuOsherRK3_stagewise_bound {ι : Type*} {g : ℝ} (hg : 0 ≤ g)
    {L : (ι → ℝ × Euc[d]) → (ι → ℝ × Euc[d])} {τ_FE Δt : ℝ}
    {η_bound : ℝ → (ι → ℝ × Euc[d]) → ι → ℝ} {u₀ : ι → ℝ × Euc[d]}
    (hΔt : 0 ≤ Δt) (hΔt_le : Δt ≤ τ_FE)
    (hu₀ : ∀ k, 0 < (u₀ k).1 ∨ ((u₀ k).1 = 0 ∧ (u₀ k).2 = 0))
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : ι → ℝ × Euc[d],
      (∀ k, 0 < (u k).1 ∨ ((u k).1 = 0 ∧ (u k).2 = 0)) →
      ∀ k, (0 < (forwardEulerStep L τ u k).1 ∨
          ((forwardEulerStep L τ u k).1 = 0 ∧ (forwardEulerStep L τ u k).2 = 0)) ∧
        sweFlatEntropy g (forwardEulerStep L τ u k).1 (forwardEulerStep L τ u k).2 ≤
          η_bound τ u k) (i : ι) :
    let stages := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀
    (∀ m ≤ 3, ∀ k, 0 < (stages m k).1 ∨ ((stages m k).1 = 0 ∧ (stages m k).2 = 0)) ∧
      sweFlatEntropy g (stages 3 i).1 (stages 3 i).2 ≤
        (1 / 3 : ℝ) * η_bound 0 u₀ i + (2 / 3 : ℝ) * η_bound Δt (stages 2) i := by
  have hgen := sweFlatEntropy_shuOsherStages_bound hg hu₀ hFE
    (fun j _ _ k ↦ (rk3_coeff_props j k).1) (fun _ hj1 hj3 ↦ rk3_alpha_sum hj1 hj3)
    (fun j _ _ k ↦ (rk3_coeff_props j k).2.1) hΔt
    (fun j _ _ k ↦ (mul_le_mul_of_nonneg_right hΔt_le (rk3_coeff_props j k).2.1).trans
      (mul_le_mul_of_nonneg_left (rk3_coeff_props j k).2.2 (hΔt.trans hΔt_le)))
  refine ⟨hgen.1, ?_⟩
  have h3 := hgen.2 2 le_rfl i
  rw [Fin.sum_univ_three] at h3
  have ha0 : shuOsherRK3Alpha 3 0 = 1 / 3 := rfl
  have hb0 : shuOsherRK3Beta 3 0 = 0 := rfl
  have ha1 : shuOsherRK3Alpha 3 1 = 0 := rfl
  have ha2 : shuOsherRK3Alpha 3 2 = 2 / 3 := rfl
  have hb2 : shuOsherRK3Beta 3 2 = 2 / 3 := rfl
  simpa [Fin.val_zero, Fin.val_one, Fin.val_two, ha0, hb0, ha1, ha2, hb2,
    shuOsherStages_zero] using h3

end FlatBottomEntropy

/-! ### 3. Entropy Velocity Fix and Erratum 2 (`L946-950`) -/

section EntropyVelocityFix

variable {d : ℕ}

/-- Entropy velocity bound $Q_i := \sqrt{\frac{2 \eta_i^{\max}}{\tilde{h}_i} - g \tilde{h}_i}$
(`L949`). -/
def entropyFixQ (g h_tilde η_max : ℝ) : ℝ :=
  Real.sqrt (2 * η_max / h_tilde - g * h_tilde)

@[grind =]
theorem entropyFixQ_apply (g h_tilde η_max : ℝ) :
    entropyFixQ g h_tilde η_max = Real.sqrt (2 * η_max / h_tilde - g * h_tilde) := by
  unfold entropyFixQ; rfl

/-- Verbatim entropy velocity fix from `iccfd11-3003.tex` (`L946-950`), checking
`‖hv_tilde‖ ≤ h_old * Q_i` against the previous water height `h_old`. -/
def entropyVelocityFixPaper (g h_old h_tilde η_max : ℝ) (hv_tilde : Euc[d]) : Euc[d] :=
  if ‖hv_tilde‖ ≤ h_old * entropyFixQ g h_tilde η_max then h_tilde⁻¹ • hv_tilde
  else (entropyFixQ g h_tilde η_max / ‖hv_tilde‖) • hv_tilde

@[grind =]
theorem entropyVelocityFixPaper_apply (g h_old h_tilde η_max : ℝ) (hv_tilde : Euc[d]) :
    entropyVelocityFixPaper g h_old h_tilde η_max hv_tilde =
      if ‖hv_tilde‖ ≤ h_old * entropyFixQ g h_tilde η_max then h_tilde⁻¹ • hv_tilde
      else (entropyFixQ g h_tilde η_max / ‖hv_tilde‖) • hv_tilde := by
  unfold entropyVelocityFixPaper; rfl

/-- **Erratum 2** (`iccfd11-3003.tex`, lines 946–950): testing `‖hv_tilde‖ ≤ h_old * Q_i` with
`h_old = 2` instead of `h_tilde = 1` fails to limit `hv_tilde = (3/2) • e₀` at `g = 1, η_max = 1`,
violating `\label{eq-entropy-bound}` (`13/8 > 1`). -/
theorem erratum2_entropyVelocityFixPaper_violates_bound :
    let e₀ : Euc[1] := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let g : ℝ := 1; let h_old : ℝ := 2; let h_tilde : ℝ := 1; let η_max : ℝ := 1
    let hv_tilde : Euc[1] := (3 / 2 : ℝ) • e₀
    0 < g ∧ 0 < h_old ∧ 0 < h_tilde ∧ 1 / 2 * g * h_tilde ^ 2 ≤ η_max ∧
      ‖hv_tilde‖ ≤ h_old * entropyFixQ g h_tilde η_max ∧
      η_max < sweFlatEntropy g h_tilde
        (h_tilde • entropyVelocityFixPaper g h_old h_tilde η_max hv_tilde) := by
  intro e₀ g h_old h_tilde η_max hv_tilde
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm : ‖hv_tilde‖ = 3 / 2 := by
    simp only [hv_tilde, norm_smul, Real.norm_eq_abs, he₀, mul_one]; norm_num
  have hQ : entropyFixQ g h_tilde η_max = 1 := by
    rw [entropyFixQ_apply]; norm_num [g, h_tilde, η_max]
  have hcond : ‖hv_tilde‖ ≤ h_old * entropyFixQ g h_tilde η_max := by
    rw [hnorm, hQ]; norm_num [h_old]
  have hv_fix : entropyVelocityFixPaper g h_old h_tilde η_max hv_tilde = hv_tilde := by
    rw [entropyVelocityFixPaper_apply, ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]; simp [h_tilde]
  refine ⟨by norm_num [g], by norm_num [h_old], by norm_num [h_tilde],
    by norm_num [g, h_tilde, η_max], hcond, ?_⟩
  rw [hv_fix, sweFlatEntropy_apply]
  simp only [h_tilde, one_smul, hnorm]
  norm_num [g, η_max]

/-- Repaired entropy velocity fix (`L946-950`): guards `h_tilde ≤ 0` and negative radicands, and
compares `‖hv_tilde‖` against `h_tilde * entropyFixQ g h_tilde η_max`. -/
def entropyVelocityFix (g h_tilde η_max : ℝ) (hv_tilde : Euc[d]) : Euc[d] :=
  if h_tilde ≤ 0 ∨ 2 * η_max / h_tilde - g * h_tilde < 0 then 0
  else if ‖hv_tilde‖ ≤ h_tilde * entropyFixQ g h_tilde η_max then h_tilde⁻¹ • hv_tilde
  else (entropyFixQ g h_tilde η_max / ‖hv_tilde‖) • hv_tilde

@[grind =]
theorem entropyVelocityFix_apply (g h_tilde η_max : ℝ) (hv_tilde : Euc[d]) :
    entropyVelocityFix g h_tilde η_max hv_tilde =
      if h_tilde ≤ 0 ∨ 2 * η_max / h_tilde - g * h_tilde < 0 then 0
      else if ‖hv_tilde‖ ≤ h_tilde * entropyFixQ g h_tilde η_max then h_tilde⁻¹ • hv_tilde
      else (entropyFixQ g h_tilde η_max / ‖hv_tilde‖) • hv_tilde := by
  unfold entropyVelocityFix; rfl

/-- Repaired entropy discharge update `h_tilde • entropyVelocityFix g h_tilde η_max hv_tilde`
(`L951`). -/
def entropyDischargeUpdate (g h_tilde η_max : ℝ) (hv_tilde : Euc[d]) : Euc[d] :=
  h_tilde • entropyVelocityFix g h_tilde η_max hv_tilde

@[grind =]
theorem entropyDischargeUpdate_apply (g h_tilde η_max : ℝ) (hv_tilde : Euc[d]) :
    entropyDischargeUpdate g h_tilde η_max hv_tilde =
      h_tilde • entropyVelocityFix g h_tilde η_max hv_tilde := by
  unfold entropyDischargeUpdate; rfl

private lemma entropyFixQ_rad_nonneg {g h_tilde η_max : ℝ} (hh : 0 < h_tilde)
    (hη : 1 / 2 * g * h_tilde ^ 2 ≤ η_max) : 0 ≤ 2 * η_max / h_tilde - g * h_tilde := by
  have hmul : g * h_tilde ^ 2 ≤ 2 * η_max := by linarith
  have : g * h_tilde ≤ 2 * η_max / h_tilde := by rw [le_div_iff₀ hh]; nlinarith
  linarith

theorem entropyDischargeUpdate_eq_of_le {g h_tilde η_max : ℝ} (hh : 0 < h_tilde)
    (hη : 1 / 2 * g * h_tilde ^ 2 ≤ η_max) (hv_tilde : Euc[d])
    (hlim : ‖hv_tilde‖ ≤ h_tilde * entropyFixQ g h_tilde η_max) :
    entropyDischargeUpdate g h_tilde η_max hv_tilde = hv_tilde := by
  have hrad := entropyFixQ_rad_nonneg hh hη
  rw [entropyDischargeUpdate_apply, entropyVelocityFix_apply,
    ite_eq_right_iff.mpr fun h ↦ ((not_or.mpr ⟨not_le_of_gt hh, not_lt_of_ge hrad⟩) h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hlim).elim, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]

theorem norm_entropyVelocityFix_le {g h_tilde η_max : ℝ} (hh : 0 < h_tilde)
    (hη : 1 / 2 * g * h_tilde ^ 2 ≤ η_max) (hv_tilde : Euc[d]) :
    ‖entropyVelocityFix g h_tilde η_max hv_tilde‖ ≤ entropyFixQ g h_tilde η_max := by
  have hrad := entropyFixQ_rad_nonneg hh hη
  rw [entropyVelocityFix_apply,
    ite_eq_right_iff.mpr fun h ↦ ((not_or.mpr ⟨not_le_of_gt hh, not_lt_of_ge hrad⟩) h).elim]
  by_cases hlim : ‖hv_tilde‖ ≤ h_tilde * entropyFixQ g h_tilde η_max
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hlim).elim, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hh]
    calc h_tilde⁻¹ * ‖hv_tilde‖
        ≤ h_tilde⁻¹ * (h_tilde * entropyFixQ g h_tilde η_max) :=
          mul_le_mul_of_nonneg_left hlim (inv_nonneg.mpr hh.le)
      _ = entropyFixQ g h_tilde η_max := by field_simp
  · have hQ_nn : 0 ≤ entropyFixQ g h_tilde η_max := by
      rw [entropyFixQ_apply]; exact Real.sqrt_nonneg _
    have hnorm_pos : 0 < ‖hv_tilde‖ := by
      linarith [lt_of_not_ge hlim, mul_nonneg hh.le hQ_nn]
    rw [ite_eq_right_iff.mpr fun h ↦ (hlim h).elim, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_nonneg hQ_nn, abs_norm, div_mul_cancel₀ _ hnorm_pos.ne']

/-- **Sharp flat-bottom entropy enforcement**: for `0 ≤ h_tilde` and `1 / 2 * g * h_tilde ^ 2 ≤
η_max` (including dry states `h_tilde = 0` when `0 ≤ η_max`), `entropyDischargeUpdate` stays
admissible and satisfies `sweFlatEntropy g h_tilde (entropyDischargeUpdate ...) ≤ η_max`. -/
theorem sweFlatEntropy_entropyDischargeUpdate_le {g h_tilde η_max : ℝ} (hh : 0 ≤ h_tilde)
    (hη : 1 / 2 * g * h_tilde ^ 2 ≤ η_max) (hv_tilde : Euc[d]) :
    (0 < h_tilde ∨ (h_tilde = 0 ∧ entropyDischargeUpdate g h_tilde η_max hv_tilde = 0)) ∧
      sweFlatEntropy g h_tilde (entropyDischargeUpdate g h_tilde η_max hv_tilde) ≤ η_max := by
  rcases hh.eq_or_lt with rfl | hh_pos
  · refine ⟨Or.inr ⟨rfl, by simp [entropyDischargeUpdate_apply]⟩, ?_⟩
    simp only [entropyDischargeUpdate_apply, zero_smul, sweFlatEntropy_zero_zero]; linarith
  · refine ⟨Or.inl hh_pos, ?_⟩
    rw [entropyDischargeUpdate_apply, sweFlatEntropy_eq_of_eq_smul g h_tilde rfl]
    have hQ_nn : 0 ≤ entropyFixQ g h_tilde η_max := by
      rw [entropyFixQ_apply]; exact Real.sqrt_nonneg _
    have hsq_le : ‖entropyVelocityFix g h_tilde η_max hv_tilde‖ ^ 2 ≤
        (entropyFixQ g h_tilde η_max) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hQ_nn).mpr (norm_entropyVelocityFix_le hh_pos hη hv_tilde)
    rw [entropyFixQ_apply, Real.sq_sqrt (entropyFixQ_rad_nonneg hh_pos hη)] at hsq_le
    have hmul_le := mul_le_mul_of_nonneg_left hsq_le hh_pos.le
    have hid :
        1 / 2 * (g * h_tilde ^ 2 + h_tilde * (2 * η_max / h_tilde - g * h_tilde)) = η_max := by
      field_simp; ring
    linarith

end EntropyVelocityFix

/-! ### 4. Boundary-Layer Friction Wetting and Drying Fix -/

section BoundaryLayerFix

variable {ι : Type*} {d : ℕ}

/-- Boundary-layer friction velocity $\mathbf{v}_i^{\mathrm{BL}}$ from `\eqref{eq-bl-fix}`:
$m_i \mathbf{v}_i^{\mathrm{BL}} = -\frac{g}{\sigma} h_i \sum_{j \in \mathcal{N}_i}
H_j \mathbf{c}_{ij}$ with $H_j = h_j + b_j$. -/
def blFrictionVelocity (g σ : ℝ) (mLump : ι → ℝ) (stencil : ι → Finset ι)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (i : ι) : Euc[d] :=
  (-(g * h i / (σ * mLump i))) • ∑ j ∈ stencil i, (h j + b j) • c i j

@[grind =]
theorem blFrictionVelocity_apply (g σ : ℝ) (mLump : ι → ℝ) (stencil : ι → Finset ι)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (i : ι) :
    blFrictionVelocity g σ mLump stencil c h b i =
      (-(g * h i / (σ * mLump i))) • ∑ j ∈ stencil i, (h j + b j) • c i j := by
  unfold blFrictionVelocity; rfl

theorem blFrictionVelocity_mul_eq {g σ : ℝ} (hσ : σ ≠ 0) {mLump : ι → ℝ} {i : ι}
    (hm : mLump i ≠ 0) (stencil : ι → Finset ι) (c : ι → ι → Euc[d]) (h b : ι → ℝ) :
    mLump i • blFrictionVelocity g σ mLump stencil c h b i =
      (-(g / σ) * h i) • ∑ j ∈ stencil i, (h j + b j) • c i j := by
  rw [blFrictionVelocity_apply, smul_smul]; congr 1; field_simp

/-- Boundary-layer blended velocity fix:
$\tilde{\mathbf{v}}_i = \frac{(h\mathbf{v})_i}{\max\{h_i, \delta\}} +
\max\big\{0, \frac{\delta - h_i}{\delta}\big\} \mathbf{v}_i^{\mathrm{BL}}$. -/
def blVelocityFix (δ h : ℝ) (hv vBL : Euc[d]) : Euc[d] :=
  (max h δ)⁻¹ • hv + max 0 ((δ - h) / δ) • vBL

@[grind =]
theorem blVelocityFix_apply (δ h : ℝ) (hv vBL : Euc[d]) :
    blVelocityFix δ h hv vBL = (max h δ)⁻¹ • hv + max 0 ((δ - h) / δ) • vBL := by
  unfold blVelocityFix; rfl

/-- Boundary-layer adjusted discharge `h • blVelocityFix δ h hv vBL` (`L978`). -/
def blDischargeUpdate (δ h : ℝ) (hv vBL : Euc[d]) : Euc[d] :=
  h • blVelocityFix δ h hv vBL

@[grind =]
theorem blDischargeUpdate_apply (δ h : ℝ) (hv vBL : Euc[d]) :
    blDischargeUpdate δ h hv vBL = h • blVelocityFix δ h hv vBL := by
  unfold blDischargeUpdate; rfl

/-- For `0 < δ ≤ h`, `blVelocityFix` reduces exactly to the inviscid SWE velocity `h⁻¹ • hv`. -/
theorem blVelocityFix_eq_of_ge {δ h : ℝ} (hδ : 0 < δ) (hle : δ ≤ h) (hv vBL : Euc[d]) :
    blVelocityFix δ h hv vBL = h⁻¹ • hv := by
  have hnonpos : (δ - h) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hδ.le
  rw [blVelocityFix_apply, max_eq_left hle, max_eq_left hnonpos, zero_smul, add_zero]

theorem blDischargeUpdate_eq_of_ge {δ h : ℝ} (hδ : 0 < δ) (hle : δ ≤ h) (hv vBL : Euc[d]) :
    blDischargeUpdate δ h hv vBL = hv := by
  rw [blDischargeUpdate_apply, blVelocityFix_eq_of_ge hδ hle, smul_smul,
    mul_inv_cancel₀ (lt_of_lt_of_le hδ hle).ne', one_smul]

theorem blDischargeUpdate_zero (δ : ℝ) (hv vBL : Euc[d]) :
    blDischargeUpdate δ 0 hv vBL = 0 := by
  simp [blDischargeUpdate_apply]

/-- Continuous transition in `h` on `[0, ∞)` for `δ > 0`, agreeing continuously at `h = δ` with
`h⁻¹ • hv`. -/
theorem blVelocityFix_continuousOn {δ : ℝ} (hδ : 0 < δ) (hv vBL : Euc[d]) :
    ContinuousOn (fun h ↦ blVelocityFix δ h hv vBL) (Set.Ici 0) := by
  simp_rw [blVelocityFix_apply]
  have ht1 : Continuous (fun h : ℝ ↦ (max h δ)⁻¹ • hv) :=
    ((continuous_id.max continuous_const).inv₀ fun h ↦
      (lt_of_lt_of_le hδ (le_max_right h δ)).ne').smul continuous_const
  have ht2 : Continuous (fun h : ℝ ↦ max 0 ((δ - h) / δ) • vBL) :=
    (continuous_const.max ((continuous_const.sub continuous_id).div_const δ)).smul
      continuous_const
  exact (ht1.add ht2).continuousOn

theorem blVelocityFix_at_delta {δ : ℝ} (hδ : 0 < δ) (hv vBL : Euc[d]) :
    blVelocityFix δ δ hv vBL = δ⁻¹ • hv :=
  blVelocityFix_eq_of_ge hδ le_rfl hv vBL

/-- Exact discrete lake-at-rest preservation (`L971-978`): under
`IsDiscreteLakeAtRest` and local partition-of-unity gradient cancellation
`∑ j ∈ stencil i, c i j = 0`, `blFrictionVelocity`, `blVelocityFix`, and `blDischargeUpdate`
vanish identically at every node `i` (including dry nodes and wet-dry shoreline interfaces). -/
theorem blVelocityFix_eq_zero_of_isDiscreteLakeAtRest [DecidableEq ι] {g σ δ : ℝ}
    {mLump : ι → ℝ} {stencil : ι → Finset ι} {c : ι → ι → Euc[d]}
    {h b : ι → ℝ} {hv v : ι → Euc[d]}
    (hLAR : IsDiscreteLakeAtRest stencil h b hv v)
    (hc_sum : ∀ i, ∑ j ∈ stencil i, c i j = 0) (i : ι)
    (hσ : 0 < σ) (hδ : 0 < δ) (hm : 0 < mLump i) :
    blFrictionVelocity g σ mLump stencil c h b i = 0 ∧
      blVelocityFix δ (h i) (hv i) (blFrictionVelocity g σ mLump stencil c h b i) = 0 ∧
      blDischargeUpdate δ (h i) (hv i) (blFrictionVelocity g σ mLump stencil c h b i) = 0 ∧
      0 < max (h i) δ := by
  rcases isDiscreteLakeAtRest_iff.mp hLAR with ⟨_, hhv, _, hwb⟩
  have hvBL : blFrictionVelocity g σ mLump stencil c h b i = 0 := by
    rw [blFrictionVelocity_apply]
    by_cases hi0 : h i = 0
    · have hden : σ * mLump i ≠ 0 := mul_ne_zero hσ.ne' hm.ne'
      rw [hi0, mul_zero, (div_eq_iff (c := (0 : ℝ)) hden).mpr (by ring), neg_zero, zero_smul]
    · have hconst : ∀ j ∈ stencil i, h j + b j = h i + b i := fun j hj ↦ by
        by_cases hji : j = i
        · subst hji; rfl
        · rcases hwb i j (Finset.mem_erase.mpr ⟨hji, hj⟩) with ⟨hi0', _⟩ | hH
          · exact (hi0 hi0').elim
          · exact hH.symm
      have hsum : ∑ j ∈ stencil i, (h j + b j) • c i j = 0 := by
        calc ∑ j ∈ stencil i, (h j + b j) • c i j
            = ∑ j ∈ stencil i, (h i + b i) • c i j :=
              Finset.sum_congr rfl fun j hj ↦ by rw [hconst j hj]
          _ = (h i + b i) • ∑ j ∈ stencil i, c i j := (Finset.smul_sum).symm
          _ = 0 := by rw [hc_sum i, smul_zero]
      rw [hsum, smul_zero]
  refine ⟨hvBL, ?_, ?_, lt_of_lt_of_le hδ (le_max_right (h i) δ)⟩
  · rw [blVelocityFix_apply, hhv i, hvBL, smul_zero, smul_zero, add_zero]
  · rw [blDischargeUpdate_apply, blVelocityFix_apply, hhv i, hvBL,
      smul_zero, smul_zero, add_zero, smul_zero]

end BoundaryLayerFix

end Papers.arxiv_2207_07261

end
