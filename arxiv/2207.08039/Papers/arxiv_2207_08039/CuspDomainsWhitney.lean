module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shusen Ding, Dylan Helliwell, Gavin Pandya,
   Arya Yae, "Further Study on Domains and Quasihyperbolic Distances", arXiv:2207.08039v1,
   https://arxiv.org/abs/2207.08039. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08039.CuspDomainsBasic
public import Papers.arxiv_2207_08039.WhitneySubdivision

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Cusp Domains: Generalized Whitney Subdivision and Sufficiency

Formalization of the generalized Whitney subdivision of cusp domains $\Omega_\alpha$
($\alpha > 1$), diameter/boundary-distance/quasihyperbolic/volume estimates, cap domain $S_0$,
and the full $L^s$-averaging characterization (Theorem ) in Section 5
(, `domains.tex` lines 492–746) of Ding, Helliwell, Pandya, and Yae (*Further
Study on Domains and Quasihyperbolic Distances*, `arXiv:2207.08039v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_08039.cuspLayer`, `Papers.arxiv_2207_08039.cuspCell`,
  `Papers.arxiv_2207_08039.cuspCellHorizWidth`,
  `Papers.arxiv_2207_08039.cuspCellRadialThickness`: layer $\ell = \lfloor\log_2 m\rfloor + 1$,
  subdivision cells $S_{j,m}$, horizontal width $d_x$, and radial thickness $d_r$.
* `Papers.arxiv_2207_08039.cuspCellRadialThickness_lt_two_mul_horizWidth`: radial-to-horizontal
  diameter comparison $d_r < 2 d_x$.
* `Papers.arxiv_2207_08039.boundaryDist_cuspCell_ge`,
  `Papers.arxiv_2207_08039.subdivisionBoundaryDist_cuspCell_ge`: boundary-distance lower bound
  $\delta(S_{j,m}) \ge C(\alpha)\,2^{-(\alpha j + \ell)}$.
* `Papers.arxiv_2207_08039.cuspBasepoint`,
  `Papers.arxiv_2207_08039.quasihyperbolicDist_cuspCell_le`: quasihyperbolic upper bound
  $k(z, z_0; \Omega_\alpha) \le C(\alpha)(1 + \ell)\,2^{(\alpha - 1) j}$ on $S_{j,m}$.
* `Papers.arxiv_2207_08039.volume_cuspCell_le`: Lebesgue measure bound
  $|S_{j,m}| \le C(\alpha, n)\,2^{-j[\alpha(n - 1) + 1]}\,2^{-2\ell}$.
* `Papers.arxiv_2207_08039.cuspCap`, `Papers.arxiv_2207_08039.isJohnDomain_cuspCap`,
  `Papers.arxiv_2207_08039.lintegral_quasihyperbolicDist_cuspCap_lt_top`: John property and
  quasihyperbolic integrability on $S_0 = \Omega_\alpha \cap \{z_0 > 1/4\}$.
* `Papers.arxiv_2207_08039.isLsAveraging_cuspDomain_of_lt`,
  `Papers.arxiv_2207_08039.isLsAveraging_cuspDomain_iff`: sufficiency and full characterization
  of $L^s$-averaging cusp domains.

## Source correspondence

* Section 5 (, `domains.tex` lines 463 and
  492–746):
  - Subdivision cells and layer index (`domains.tex` lines 504–506, 559, 577–589): `cuspLayer`,
    `cuspCell`, `cuspCellHorizWidth`, `cuspCellRadialThickness`, `cuspCap`.
  - Lemma  (`domains.tex` line 567):
    `cuspCellRadialThickness_lt_two_mul_horizWidth`.
  - Lemma  (`domains.tex` line 612): `boundaryDist_cuspCell_ge`,
    `subdivisionBoundaryDist_cuspCell_ge`.
  - Quasihyperbolic cell bound (`domains.tex` line 640): `cuspBasepoint`,
    `quasihyperbolicDist_cuspCell_le`.
  - Volume cell bound (`domains.tex` line 687): `volume_cuspCell_le`.
  - Cap John property and Theorem  (`domains.tex` lines 463, 559, 724):
    `isJohnDomain_cuspCap`, `lintegral_quasihyperbolicDist_cuspCap_lt_top`,
    `isLsAveraging_cuspDomain_of_lt`, `isLsAveraging_cuspDomain_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set TauCeti Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2207_08039

/-! ### 1. Subdivision Cells, Diameter Comparison, and Boundary Distance -/

section SubdivisionAndBoundaryDist

/-- Layer index $\ell = \lfloor \log_2 m \rfloor + 1$ for $m \ge 1$. -/
def cuspLayer (m : ℕ) : ℕ := Nat.log 2 m + 1
theorem cuspLayer_def (m : ℕ) : cuspLayer m = Nat.log 2 m + 1 := rfl
theorem one_le_cuspLayer (m : ℕ) : 1 ≤ cuspLayer m := Nat.succ_le_succ (Nat.zero_le _)
theorem two_pow_pred_cuspLayer_le {m : ℕ} (hm : 1 ≤ m) : 2 ^ (cuspLayer m - 1) ≤ m := by
  rw [cuspLayer_def, Nat.add_sub_cancel]; exact Nat.pow_log_le_self 2 (by omega)
theorem lt_two_pow_cuspLayer (m : ℕ) : m < 2 ^ cuspLayer m :=
  Nat.lt_pow_succ_log_self one_lt_two m

/-- Subdivision cell $S_{j,m} \subseteq \Omega_\alpha$. -/
def cuspCell (n : ℕ) (α : ℝ) (j m : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∃ h : 0 < n,
    (m : ℝ) / (2 : ℝ) ^ (j + cuspLayer m) ≤ z ⟨0, h⟩ ∧
    z ⟨0, h⟩ ≤ (m + 1 : ℝ) / (2 : ℝ) ^ (j + cuspLayer m) ∧
    (1 - 1 / (2 : ℝ) ^ (cuspLayer m - 1)) * z ⟨0, h⟩ ^ α ≤ cuspCylRadius z ∧
    cuspCylRadius z ≤ (1 - 1 / (2 : ℝ) ^ cuspLayer m) * z ⟨0, h⟩ ^ α}

theorem mem_cuspCell_of_pos {n : ℕ} (hn : 1 ≤ n) {α : ℝ} {j m : ℕ}
    {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ cuspCell n α j m ↔
      (m : ℝ) / (2 : ℝ) ^ (j + cuspLayer m) ≤ z ⟨0, hn⟩ ∧
      z ⟨0, hn⟩ ≤ (m + 1 : ℝ) / (2 : ℝ) ^ (j + cuspLayer m) ∧
      (1 - 1 / (2 : ℝ) ^ (cuspLayer m - 1)) * z ⟨0, hn⟩ ^ α ≤ cuspCylRadius z ∧
      cuspCylRadius z ≤ (1 - 1 / (2 : ℝ) ^ cuspLayer m) * z ⟨0, hn⟩ ^ α :=
  ⟨fun ⟨_, h⟩ ↦ h, (⟨hn, ·⟩)⟩

/-- Horizontal width $d_x(S_{j,m}) = 2^{-(j + \ell)}$. -/
noncomputable def cuspCellHorizWidth (j m : ℕ) : ℝ := 1 / (2 : ℝ) ^ (j + cuspLayer m)

/-- Radial thickness $d_r(S_{j,m}) = ((m + 1)/2^{j + \ell})^\alpha / 2^\ell$. -/
noncomputable def cuspCellRadialThickness (α : ℝ) (j m : ℕ) : ℝ :=
  (((m + 1 : ℝ) / (2 : ℝ) ^ (j + cuspLayer m)) ^ α) / (2 : ℝ) ^ cuspLayer m

theorem cuspCellHorizWidth_pos (j m : ℕ) : 0 < cuspCellHorizWidth j m := by
  dsimp [cuspCellHorizWidth]; positivity

/-- Radial thickness of $S_{j,m}$ is strictly bounded by twice its horizontal width (`d_r < 2 d_x`)
whenever `1 ≤ α`. -/
theorem cuspCellRadialThickness_lt_two_mul_horizWidth {α : ℝ} (hα : 1 ≤ α) (j m : ℕ) :
    cuspCellRadialThickness α j m < 2 * cuspCellHorizWidth j m := by
  have hm_le : (m + 1 : ℝ) ≤ (2 : ℝ) ^ cuspLayer m := by
    exact_mod_cast Nat.succ_le_of_lt (lt_two_pow_cuspLayer m)
  have hfrac : (m + 1 : ℝ) / (2 : ℝ) ^ (j + cuspLayer m) ≤ 1 / (2 : ℝ) ^ j := by
    rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (two_pos (α := ℝ)) j]
  have hfrac1 : (m + 1 : ℝ) / (2 : ℝ) ^ (j + cuspLayer m) ≤ 1 :=
    hfrac.trans (div_le_one (by positivity) |>.mpr (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  have hrpow : ((m + 1 : ℝ) / (2 : ℝ) ^ (j + cuspLayer m)) ^ α ≤ 1 / (2 : ℝ) ^ j :=
    (Real.rpow_le_rpow_of_exponent_ge' (by positivity) hfrac1 (by linarith) hα).trans
      (by rw [Real.rpow_one]; exact hfrac)
  have hdr : cuspCellRadialThickness α j m ≤ cuspCellHorizWidth j m := by
    dsimp [cuspCellRadialThickness, cuspCellHorizWidth]
    exact (div_le_div_of_nonneg_right hrpow (by positivity)).trans_eq (by rw [div_div, ← pow_add])
  linarith [cuspCellHorizWidth_pos j m]

theorem cuspCell_subset_cuspDomain {n : ℕ} {α : ℝ} {j m : ℕ} (hj : 1 ≤ j) (hm : 1 ≤ m) :
    cuspCell n α j m ⊆ cuspDomain n α := by
  intro z ⟨hn, hx_lo, hx_hi, _, hr_hi⟩
  have hm_le : (m + 1 : ℝ) ≤ (2 : ℝ) ^ cuspLayer m := by
    exact_mod_cast Nat.succ_le_of_lt (lt_two_pow_cuspLayer m)
  have hx_pos : 0 < z ⟨0, hn⟩ := lt_of_lt_of_le (by positivity) hx_lo
  have h2j : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
  have hx_half : z ⟨0, hn⟩ ≤ 1 / 2 := hx_hi.trans <| by
    rw [pow_add, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_pos (two_pos (α := ℝ)) (cuspLayer m)]
  exact (mem_cuspDomain_of_pos hn).mpr ⟨hx_pos, by linarith, hr_hi.trans_lt
    (mul_lt_of_lt_one_left (Real.rpow_pos_of_pos hx_pos α)
      (by linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ cuspLayer m by positivity]))⟩

theorem cuspCell_nonempty {n : ℕ} (hn : 2 ≤ n) (α : ℝ) (j m : ℕ) :
    (cuspCell n α j m).Nonempty := by
  let x₀ : ℝ := (m : ℝ) / (2 : ℝ) ^ (j + cuspLayer m)
  let r₀ : ℝ := (1 - 1 / (2 : ℝ) ^ cuspLayer m) * x₀ ^ α
  have hx₀ : 0 ≤ x₀ := by positivity
  have hr₀ : 0 ≤ r₀ := mul_nonneg (sub_nonneg.mpr
    (div_le_one (by positivity) |>.mpr (one_le_pow₀ (by norm_num)))) (Real.rpow_nonneg hx₀ α)
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  let y : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun i ↦ if i.1 = 0 then r₀ else 0)
  have hy : ‖y‖ = r₀ := by
    rw [EuclideanSpace.norm_eq, Finset.sum_eq_single ⟨0, hk⟩
      (fun i _ hi ↦ by have hne : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0); simp [y, hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [y, Real.norm_eq_abs, sq_abs, Real.sqrt_sq hr₀]
  refine ⟨splitFirstEquiv k (x₀, y), (mem_cuspCell_of_pos (by omega)).mpr ?_⟩
  rw [show splitFirstEquiv k (x₀, y) ⟨0, by omega⟩ = x₀ from rfl,
    cuspCylRadius_splitFirstEquiv, hy]
  have h1 : 1 / (2 : ℝ) ^ cuspLayer m ≤ 1 / (2 : ℝ) ^ (cuspLayer m - 1) :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le (cuspLayer m) 1))
  exact ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) (by positivity),
    mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx₀ α), le_rfl⟩

/-- Interior boundary-distance lower bound on `cuspDomain n α` for `z 0 ≤ 3 / 4`. -/
theorem boundaryDist_cuspDomain_ge_gap {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 1 ≤ α)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ cuspDomain n α) (hx_hi : z ⟨0, hn⟩ ≤ 3 / 4) :
    min (1 / 4) (1 / (2 * α)) * (z ⟨0, hn⟩ ^ α - cuspCylRadius z) ≤
      boundaryDist (cuspDomain n α) z := by
  obtain ⟨hx0, hx1, hrz⟩ := (mem_cuspDomain_of_pos hn).mp hz
  set g : ℝ := z ⟨0, hn⟩ ^ α - cuspCylRadius z; have hg_pos : 0 < g := sub_pos.mpr hrz
  set c₁ : ℝ := min (1 / 4) (1 / (2 * α))
  rw [boundaryDist_def, le_infDist (cuspDomain_compl_nonempty n α)]
  intro w hw; by_contra! hdist
  have hdx : |w ⟨0, hn⟩ - z ⟨0, hn⟩| < c₁ * g :=
    (by rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - z) ⟨0, hn⟩ :
      |w ⟨0, hn⟩ - z ⟨0, hn⟩| ≤ dist w z).trans_lt (by rwa [dist_comm])
  have hdr : |cuspCylRadius w - cuspCylRadius z| < c₁ * g :=
    (abs_cuspCylRadius_sub_le w z).trans_lt (by rwa [dist_comm])
  have hc₁_q : c₁ ≤ 1 / 4 := min_le_left _ _; have hc₁_a : c₁ ≤ 1 / (2 * α) := min_le_right _ _
  have hz_rpow_le1 : z ⟨0, hn⟩ ^ α ≤ 1 := Real.rpow_le_one hx0.le hx1.le (by linarith)
  have hg_le1 : g ≤ 1 := by dsimp [g]; linarith [cuspCylRadius_nonneg z]
  have hw0_lt1 : w ⟨0, hn⟩ < 1 := by
    linarith [(abs_lt.mp hdx).2, mul_le_mul_of_nonneg_right hc₁_q hg_pos.le]
  have hw0_pos : 0 < w ⟨0, hn⟩ := by
    have hzx : g ≤ z ⟨0, hn⟩ := by
      have : z ⟨0, hn⟩ ^ α ≤ z ⟨0, hn⟩ := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le hα
      dsimp [g]; linarith [cuspCylRadius_nonneg z]
    linarith [(abs_lt.mp hdx).1, mul_le_mul_of_nonneg_right hc₁_q hg_pos.le]
  have hrpow_gap : z ⟨0, hn⟩ ^ α - w ⟨0, hn⟩ ^ α ≤ g / 2 := by
    rcases le_total (z ⟨0, hn⟩) (w ⟨0, hn⟩) with hle | hle
    · have := Real.rpow_le_rpow hx0.le hle (by linarith : 0 ≤ α); linarith
    · have hmvt := rpow_sub_rpow_le_mul hα hw0_pos.le hle hx1.le
      have hsub : z ⟨0, hn⟩ - w ⟨0, hn⟩ ≤ (1 / (2 * α)) * g := by
        linarith [(abs_lt.mp hdx).1, mul_le_mul_of_nonneg_right hc₁_a hg_pos.le]
      have hmul := mul_le_mul_of_nonneg_left hsub (by linarith : 0 ≤ α)
      have hsimp : α * (1 / (2 * α) * g) = g / 2 := by field_simp [show α ≠ 0 by linarith]
      linarith
  have hrw : cuspCylRadius w < w ⟨0, hn⟩ ^ α := by
    have hc₁g : c₁ * g ≤ g / 2 := by nlinarith [hc₁_q]
    have h1 := (abs_lt.mp hdr).2; dsimp [g] at hrpow_gap hc₁g h1; linarith
  exact hw ((mem_cuspDomain_of_pos hn).mpr ⟨hw0_pos, hw0_lt1, hrw⟩)

/-- Pointwise boundary-distance lower bound on `cuspCell n α j m` relative to `cuspDomain n α`. -/
theorem boundaryDist_cuspCell_ge {α : ℝ} (hα : 1 ≤ α) :
    ∃ C > 0, ∀ {n j m : ℕ}, 1 ≤ j → 1 ≤ m → ∀ z ∈ cuspCell n α j m,
      C / (2 : ℝ) ^ (α * (j : ℝ) + (cuspLayer m : ℝ)) ≤ boundaryDist (cuspDomain n α) z := by
  let c₁ : ℝ := min (1 / 4) (1 / (2 * α))
  have hc₁ : 0 < c₁ := lt_min (by norm_num) (by positivity)
  refine ⟨c₁ / (2 : ℝ) ^ α, by positivity, fun {n j m} hj hm z hz ↦ ?_⟩
  have hzD := cuspCell_subset_cuspDomain hj hm hz; rcases hz with ⟨hn, hx_lo, hx_hi, _, hr_hi⟩
  have hm_le : (m + 1 : ℝ) ≤ (2 : ℝ) ^ cuspLayer m := by
    exact_mod_cast Nat.succ_le_of_lt (lt_two_pow_cuspLayer m)
  have h2j : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
  have hx_34 : z ⟨0, hn⟩ ≤ 3 / 4 := hx_hi.trans <|
    (le_trans · (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)) <| by
      rw [pow_add, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [pow_pos (two_pos (α := ℝ)) (cuspLayer m)]
  have hm_ge : (2 : ℝ) ^ (cuspLayer m - 1) ≤ (m : ℝ) := by
    exact_mod_cast two_pow_pred_cuspLayer_le hm
  have hx_ge : 1 / (2 : ℝ) ^ (j + 1) ≤ z ⟨0, hn⟩ := le_trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      show j + cuspLayer m = (j + 1) + (cuspLayer m - 1) by have := one_le_cuspLayer m; omega,
      pow_add]
    nlinarith [pow_pos (two_pos (α := ℝ)) (j + 1)]) hx_lo
  have hrpow : 1 / ((2 : ℝ) ^ α * (2 : ℝ) ^ (α * (j : ℝ))) ≤ z ⟨0, hn⟩ ^ α := by
    have h1 : (1 / (2 : ℝ) ^ (j + 1)) ^ α = 1 / ((2 : ℝ) ^ α * (2 : ℝ) ^ (α * (j : ℝ))) := by
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), Nat.cast_add, Nat.cast_one,
        show (j + 1 : ℝ) * α = α + α * (j : ℝ) by ring, Real.rpow_add two_pos, one_div]
    exact h1 ▸ Real.rpow_le_rpow (by positivity) hx_ge (by linarith)
  have hgap : z ⟨0, hn⟩ ^ α / (2 : ℝ) ^ cuspLayer m ≤ z ⟨0, hn⟩ ^ α - cuspCylRadius z := by
    linarith [hr_hi, show (1 - 1 / (2 : ℝ) ^ cuspLayer m) * z ⟨0, hn⟩ ^ α +
      z ⟨0, hn⟩ ^ α / (2 : ℝ) ^ cuspLayer m = z ⟨0, hn⟩ ^ α by ring]
  calc (c₁ / (2 : ℝ) ^ α) / (2 : ℝ) ^ (α * (j : ℝ) + (cuspLayer m : ℝ))
    _ = c₁ * ((1 / ((2 : ℝ) ^ α * (2 : ℝ) ^ (α * (j : ℝ)))) / (2 : ℝ) ^ cuspLayer m) := by
        rw [Real.rpow_add two_pos, Real.rpow_natCast]; field_simp
    _ ≤ c₁ * (z ⟨0, hn⟩ ^ α / (2 : ℝ) ^ cuspLayer m) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrpow (by positivity)) hc₁.le
    _ ≤ c₁ * (z ⟨0, hn⟩ ^ α - cuspCylRadius z) := mul_le_mul_of_nonneg_left hgap hc₁.le
    _ ≤ boundaryDist (cuspDomain n α) z := boundaryDist_cuspDomain_ge_gap hn hα hzD hx_34

/-- Set-level boundary-distance lower bound `subdivisionBoundaryDist` on `cuspCell n α j m`. -/
theorem subdivisionBoundaryDist_cuspCell_ge {α : ℝ} (hα : 1 ≤ α) :
    ∃ C > 0, ∀ {n j m : ℕ}, 2 ≤ n → 1 ≤ j → 1 ≤ m →
      C / (2 : ℝ) ^ (α * (j : ℝ) + (cuspLayer m : ℝ)) ≤
        subdivisionBoundaryDist (cuspDomain n α) (cuspCell n α j m) := by
  obtain ⟨C, hC, hpt⟩ := boundaryDist_cuspCell_ge hα
  refine ⟨C, hC, fun {n j m} hn hj hm ↦
    le_subdivisionBoundaryDist (cuspCell_nonempty hn α j m)
      (frontier_nonempty_of_isOpen (isOpen_cuspDomain n α) (cuspDomain_nonempty (by omega) α)
        (cuspDomain_compl_nonempty n α)) fun z hz w hw ↦ (hpt hj hm z hz).trans
          (boundaryDist_le_dist_of_notMem (((isOpen_cuspDomain n α).frontier_eq ▸ hw).2))⟩

end SubdivisionAndBoundaryDist

/-! ### 2. Quasihyperbolic Distance and Cell Volume Estimates -/

section QuasihyperbolicAndVolume

/-- Basepoint $z_0 = (1/3, 0, \dots, 0) \in \Omega_\alpha$. -/
noncomputable def cuspBasepoint (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ if i.1 = 0 then (1 / 3 : ℝ) else 0)

@[simp, grind =] theorem cuspBasepoint_apply (n : ℕ) (i : Fin n) :
    cuspBasepoint n i = if i.1 = 0 then (1 / 3 : ℝ) else 0 := rfl
@[simp, grind =] theorem cuspCylRadius_cuspBasepoint (n : ℕ) :
    cuspCylRadius (cuspBasepoint n) = 0 :=
  cuspCylRadius_eq_zero_of_forall fun i hi ↦ by simp [hi]
theorem cuspBasepoint_mem_cuspDomain {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    cuspBasepoint n ∈ cuspDomain n α := by
  rw [mem_cuspDomain_of_pos hn, cuspBasepoint_apply, cuspCylRadius_cuspBasepoint]
  simp only [↓reduceIte]; exact ⟨by norm_num, by norm_num, Real.rpow_pos_of_pos (by norm_num) α⟩

private noncomputable def cuspAxisPt (n : ℕ) (x : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ if i.1 = 0 then x else 0)
private lemma cuspAxisPt_apply (n : ℕ) (x : ℝ) (i : Fin n) :
    cuspAxisPt n x i = if i.1 = 0 then x else 0 := rfl
private lemma cuspCylRadius_cuspAxisPt (n : ℕ) (x : ℝ) : cuspCylRadius (cuspAxisPt n x) = 0 :=
  cuspCylRadius_eq_zero_of_forall fun i hi ↦ by simp [cuspAxisPt_apply, hi]
private lemma cuspAxisPt_mem_cuspDomain {n : ℕ} (hn : 1 ≤ n) (α : ℝ) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) : cuspAxisPt n x ∈ cuspDomain n α := by
  rw [mem_cuspDomain_of_pos hn, cuspAxisPt_apply, cuspCylRadius_cuspAxisPt]
  simp only [↓reduceIte]; exact ⟨hx0, hx1, Real.rpow_pos_of_pos hx0 α⟩
private lemma dist_cuspAxisPt {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) :
    dist (cuspAxisPt n x) (cuspAxisPt n y) = |x - y| := by
  rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),
    norm_sq_eq_sq_add_cuspCylRadius_sq hn, sq_abs,
    cuspCylRadius_eq_zero_of_forall fun i hi ↦ by simp [cuspAxisPt_apply, hi]]
  simp [cuspAxisPt_apply]

private lemma quasihyperbolicDist_axis_step {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 1 ≤ α)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a) (hb34 : b ≤ 3 / 4) :
    quasihyperbolicDist (cuspDomain n α) (cuspAxisPt n b) (cuspAxisPt n a) ≤
      1 / (min (1 / 4) (1 / (2 * α)) * a ^ (α - 1)) := by
  let c₁ : ℝ := min (1 / 4) (1 / (2 * α))
  have hc₁ : 0 < c₁ := lt_min (by norm_num) (by positivity)
  have hseg_eq : ∀ t : ℝ, (1 - t) • cuspAxisPt n b + t • cuspAxisPt n a =
      cuspAxisPt n ((1 - t) * b + t * a) := fun t ↦ by
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cuspAxisPt_apply]
    split_ifs <;> ring
  have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • cuspAxisPt n b + t • cuspAxisPt n a ∈ cuspDomain n α := fun t ht ↦ by
    rw [hseg_eq]; exact cuspAxisPt_mem_cuspDomain hn α (by nlinarith [ht.1, ht.2])
      (by nlinarith [ht.1, ht.2])
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, c₁ * a ^ α ≤
      boundaryDist (cuspDomain n α) ((1 - t) • cuspAxisPt n b + t • cuspAxisPt n a) :=
    fun t ht ↦ by
      have hmem := hseg_mem t ht; rw [hseg_eq] at hmem ⊢
      have hg := boundaryDist_cuspDomain_ge_gap hn hα hmem
        (by simp only [cuspAxisPt_apply, ↓reduceIte]; nlinarith [ht.1, ht.2])
      simp only [cuspCylRadius_cuspAxisPt, sub_zero, cuspAxisPt_apply, ↓reduceIte] at hg
      exact (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ha.le (by nlinarith [ht.1, ht.2]) (by linarith)) hc₁.le).trans hg
  have hstep := quasihyperbolicDist_segment_le (isOpen_cuspDomain n α)
    (cuspDomain_compl_nonempty n α) (mul_pos hc₁ (Real.rpow_pos_of_pos ha α)) hseg_mem hbd
  rw [dist_cuspAxisPt hn, abs_of_nonneg (sub_nonneg.mpr hab)] at hstep
  refine hstep.trans ((div_le_div_of_nonneg_right (by linarith : b - a ≤ a)
    (by positivity)).trans_eq ?_)
  have ha_split : a ^ α = a * a ^ (α - 1) := by
    rw [← Real.rpow_one_add' ha.le (by linarith)]; congr 1; ring
  change a / (c₁ * a ^ α) = 1 / (c₁ * a ^ (α - 1))
  rw [ha_split]; field_simp [ha.ne', hc₁.ne', (Real.rpow_pos_of_pos ha (α - 1)).ne']

private lemma quasihyperbolicDist_axis_to_basepoint {n j : ℕ} (hn : 1 ≤ n) {α x : ℝ}
    (hα : 1 < α) (hj : 1 ≤ j) (hx_lo : 1 / (2 : ℝ) ^ (j + 1) ≤ x) (hx_hi : x ≤ 1 / (2 : ℝ) ^ j) :
    quasihyperbolicDist (cuspDomain n α) (cuspBasepoint n) (cuspAxisPt n x) ≤
      ((3 ^ (α - 1) + 2 * ((2 : ℝ) ^ (α - 1)) ^ 2 / ((2 : ℝ) ^ (α - 1) - 1)) /
        min (1 / 4) (1 / (2 * α))) * ((2 : ℝ) ^ (α - 1)) ^ j := by
  let c₁ : ℝ := min (1 / 4) (1 / (2 * α))
  have hc₁ : 0 < c₁ := lt_min (by norm_num) (by positivity)
  let q : ℝ := (2 : ℝ) ^ (α - 1); have hq1 : 1 < q := Real.one_lt_rpow one_lt_two (sub_pos.mpr hα)
  have hconn := isConnected_cuspDomain hn (zero_lt_one.trans hα).le
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_lo
  have hx_half : x ≤ 1 / 2 := hx_hi.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)
  have hpow_inv : ∀ k : ℕ, (1 / (2 : ℝ) ^ k) ^ (α - 1) = (q ^ k)⁻¹ := fun k ↦ by
    dsimp [q]
    rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
      mul_comm (k : ℝ)]
  have h01 : quasihyperbolicDist (cuspDomain n α) (cuspBasepoint n) (cuspAxisPt n (1 / 2)) ≤
      3 ^ (α - 1) / c₁ := by
    change quasihyperbolicDist _ (cuspAxisPt n (1 / 3)) _ ≤ _; rw [quasihyperbolicDist_comm]
    refine (quasihyperbolicDist_axis_step hn hα.le (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).trans_eq ?_
    change 1 / (c₁ * (1 / 3 : ℝ) ^ (α - 1)) = 3 ^ (α - 1) / c₁
    rw [show (1 / 3 : ℝ) ^ (α - 1) = (3 ^ (α - 1))⁻¹ by
      rw [one_div, Real.inv_rpow (by norm_num)]]; field_simp [hc₁.ne']
  let p : Fin (j + 1) → EuclideanSpace ℝ (Fin n) := fun i ↦ cuspAxisPt n (1 / (2 : ℝ) ^ (i.1 + 1))
  have hp_mem : ∀ i, p i ∈ cuspDomain n α := fun i ↦
    cuspAxisPt_mem_cuspDomain hn α (by positivity)
      (div_lt_one (by positivity) |>.mpr (one_lt_pow₀ one_lt_two (by omega)))
  have hp0 : p 0 = cuspAxisPt n (1 / 2) := by simp [p]
  have hpl : p (Fin.last j) = cuspAxisPt n (1 / (2 : ℝ) ^ (j + 1)) := by simp [p, Fin.last]
  have hmid : quasihyperbolicDist (cuspDomain n α) (cuspAxisPt n (1 / 2))
      (cuspAxisPt n (1 / (2 : ℝ) ^ (j + 1))) ≤ (q ^ 2 / (c₁ * (q - 1))) * q ^ j := by
    have hch := quasihyperbolicDist_chain_le (isOpen_cuspDomain n α) hconn
      (cuspDomain_compl_nonempty n α) p hp_mem
    rw [hp0, hpl] at hch
    have hst : ∀ i : Fin j, quasihyperbolicDist (cuspDomain n α) (p i.castSucc) (p i.succ) ≤
        (q ^ 2 / c₁) * q ^ i.1 := fun i ↦ by
      have hi1 : (2 : ℝ) ≤ (2 : ℝ) ^ (i.1 + 1) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ i.1 + 1)
      have hb34 : 1 / (2 : ℝ) ^ (i.1 + 1) ≤ 3 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h2a : 1 / (2 : ℝ) ^ (i.1 + 1) ≤ 2 * (1 / (2 : ℝ) ^ (i.1 + 2)) := by
        rw [pow_succ]; ring_nf; rfl
      have hstep := quasihyperbolicDist_axis_step hn hα.le
        (a := 1 / (2 : ℝ) ^ (i.1 + 2)) (b := 1 / (2 : ℝ) ^ (i.1 + 1)) (by positivity)
        (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)))
        h2a hb34
      refine hstep.trans_eq ?_
      change 1 / (c₁ * (1 / (2 : ℝ) ^ (i.1 + 2)) ^ (α - 1)) = (q ^ 2 / c₁) * q ^ i.1
      rw [hpow_inv (i.1 + 2), pow_add]; field_simp [hc₁.ne']
    calc quasihyperbolicDist (cuspDomain n α) (cuspAxisPt n (1 / 2))
          (cuspAxisPt n (1 / (2 : ℝ) ^ (j + 1)))
      _ ≤ ∑ i : Fin j, ((q ^ 2 / c₁) * q ^ i.1) := hch.trans (Finset.sum_le_sum fun i _ ↦ hst i)
      _ = (q ^ 2 / c₁) * ∑ k ∈ Finset.range j, q ^ k := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ q ^ k)]
      _ ≤ (q ^ 2 / c₁) * (q ^ j / (q - 1)) := by
          rw [geom_sum_eq hq1.ne']
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith)
            (sub_nonneg.mpr hq1.le)) (by positivity)
      _ = (q ^ 2 / (c₁ * (q - 1))) * q ^ j := by field_simp [hc₁.ne', (sub_pos.mpr hq1).ne']
  have hend : quasihyperbolicDist (cuspDomain n α) (cuspAxisPt n (1 / (2 : ℝ) ^ (j + 1)))
      (cuspAxisPt n x) ≤ (q / c₁) * q ^ j := by
    rw [quasihyperbolicDist_comm]
    refine (quasihyperbolicDist_axis_step hn hα.le (by positivity) hx_lo
      (hx_hi.trans_eq (by rw [pow_succ]; ring)) (by linarith)).trans_eq ?_
    change 1 / (c₁ * (1 / (2 : ℝ) ^ (j + 1)) ^ (α - 1)) = (q / c₁) * q ^ j
    rw [hpow_inv (j + 1), pow_succ]; field_simp [hc₁.ne']
  have hpx_mem := cuspAxisPt_mem_cuspDomain hn α hx_pos (by linarith)
  have ht1 := quasihyperbolicDist_triangle (isOpen_cuspDomain n α) hconn
    (cuspDomain_compl_nonempty n α) (cuspBasepoint_mem_cuspDomain hn α) (hp_mem 0) hpx_mem
  have ht2 := quasihyperbolicDist_triangle (isOpen_cuspDomain n α) hconn
    (cuspDomain_compl_nonempty n α) (hp_mem 0) (hp_mem (Fin.last j)) hpx_mem
  rw [hp0] at ht1 ht2; rw [hpl] at ht2
  have hq_div : q / c₁ ≤ q ^ 2 / (c₁ * (q - 1)) :=
    (div_le_div_iff₀ hc₁ (mul_pos hc₁ (sub_pos.mpr hq1))).mpr (by nlinarith [hq1])
  have h1_le : 3 ^ (α - 1) / c₁ ≤ (3 ^ (α - 1) / c₁) * q ^ j :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq1.le)
  calc quasihyperbolicDist (cuspDomain n α) (cuspBasepoint n) (cuspAxisPt n x)
    _ ≤ 3 ^ (α - 1) / c₁ + (q ^ 2 / (c₁ * (q - 1))) * q ^ j + (q / c₁) * q ^ j := by linarith
    _ ≤ (3 ^ (α - 1) / c₁) * q ^ j + 2 * (q ^ 2 / (c₁ * (q - 1))) * q ^ j := by
        nlinarith [mul_le_mul_of_nonneg_right hq_div (pow_nonneg (zero_le_one.trans hq1.le) j)]
    _ = ((3 ^ (α - 1) + 2 * q ^ 2 / (q - 1)) / c₁) * q ^ j := by
        field_simp [hc₁.ne', (sub_pos.mpr hq1).ne']

private lemma quasihyperbolicDist_axis_to_point {n ℓ : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 1 < α)
    {z : EuclideanSpace ℝ (Fin n)} (hzD : z ∈ cuspDomain n α) (hx_half : z ⟨0, hn⟩ ≤ 1 / 2)
    (hr_hi : cuspCylRadius z ≤ (1 - 1 / (2 : ℝ) ^ ℓ) * z ⟨0, hn⟩ ^ α) :
    quasihyperbolicDist (cuspDomain n α) (cuspAxisPt n (z ⟨0, hn⟩)) z ≤
      (2 * (1 + (ℓ : ℝ))) / min (1 / 4) (1 / (2 * α)) := by
  let c₁ : ℝ := min (1 / 4) (1 / (2 * α))
  have hc₁ : 0 < c₁ := lt_min (by norm_num) (by positivity)
  set x : ℝ := z ⟨0, hn⟩; let p_x := cuspAxisPt n x
  have hx_pos : 0 < x := ((mem_cuspDomain_of_pos hn).mp hzD).1
  have hconn := isConnected_cuspDomain hn (zero_lt_one.trans hα).le
  have hdist_px : dist z p_x = cuspCylRadius z := by
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (cuspCylRadius_nonneg z),
      norm_sq_eq_sq_add_cuspCylRadius_sq hn]
    have h0 : (z - p_x) ⟨0, hn⟩ = 0 := by simp [p_x, cuspAxisPt_apply, x]
    have hr : cuspCylRadius (z - p_x) = cuspCylRadius z := by
      have hsub : z - p_x = (-1 : ℝ) • p_x + (1 : ℝ) • z := by
        ext i; simp [sub_eq_add_neg, add_comm]
      rw [hsub, cuspCylRadius_affine_zero (cuspCylRadius_cuspAxisPt n x) zero_le_one, one_mul]
    rw [h0, hr]; ring
  have hv_ray : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (1 - s) • p_x + s • z ∈ cuspDomain n α :=
    fun s hs0 hs1 ↦ by
      rw [mem_cuspDomain_of_pos hn, show ((1 - s) • p_x + s • z) ⟨0, hn⟩ = x by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, p_x, cuspAxisPt_apply,
          ↓reduceIte, x]; ring, cuspCylRadius_affine_zero (cuspCylRadius_cuspAxisPt n x) hs0]
      exact ⟨hx_pos, by linarith, (mul_le_of_le_one_left (cuspCylRadius_nonneg z) hs1).trans_lt
        ((mem_cuspDomain_of_pos hn).mp hzD).2.2⟩
  have hray_step : ∀ s₁ s₂ δs : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 1 → 0 < δs →
      (s₂ - s₁) * cuspCylRadius z ≤ δs → δs ≤ x ^ α - s₂ * cuspCylRadius z →
      quasihyperbolicDist (cuspDomain n α) ((1 - s₁) • p_x + s₁ • z) ((1 - s₂) • p_x + s₂ • z) ≤
        1 / c₁ := fun s₁ s₂ δs hs₁ hs12 hs₂ hδs hlen hgap ↦ by
    have haff : ∀ t : ℝ, (1 - t) • ((1 - s₁) • p_x + s₁ • z) + t • ((1 - s₂) • p_x + s₂ • z) =
        (1 - ((1 - t) * s₁ + t * s₂)) • p_x + ((1 - t) * s₁ + t * s₂) • z := fun _ ↦ by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hsm : ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - t) • ((1 - s₁) • p_x + s₁ • z) + t • ((1 - s₂) • p_x + s₂ • z) ∈ cuspDomain n α :=
      fun t ht ↦ haff t ▸ hv_ray _ (by nlinarith [ht.1, ht.2]) (by nlinarith [ht.1, ht.2])
    have hbd : ∀ t ∈ Icc (0 : ℝ) 1, c₁ * δs ≤ boundaryDist (cuspDomain n α)
        ((1 - t) • ((1 - s₁) • p_x + s₁ • z) + t • ((1 - s₂) • p_x + s₂ • z)) := fun t ht ↦ by
      have hm := hsm t ht; set u := (1 - t) * s₁ + t * s₂
      have hu0 : 0 ≤ u := by dsimp [u]; nlinarith [ht.1, ht.2]
      have hu2 : u ≤ s₂ := by dsimp [u]; nlinarith [ht.1, ht.2]
      have h0c : ((1 - t) • ((1 - s₁) • p_x + s₁ • z) + t • ((1 - s₂) • p_x + s₂ • z)) ⟨0, hn⟩ =
          x := by
        rw [haff]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, p_x, cuspAxisPt_apply,
          ↓reduceIte, x]; ring
      have hg := boundaryDist_cuspDomain_ge_gap hn hα.le hm (by rw [h0c]; linarith)
      have hru : cuspCylRadius ((1 - t) • ((1 - s₁) • p_x + s₁ • z) +
          t • ((1 - s₂) • p_x + s₂ • z)) = u * cuspCylRadius z := by
        rw [haff]; exact cuspCylRadius_affine_zero (cuspCylRadius_cuspAxisPt n x) hu0
      rw [h0c, hru] at hg
      have hgap_u : δs ≤ x ^ α - u * cuspCylRadius z :=
        hgap.trans (by linarith [mul_le_mul_of_nonneg_right hu2 (cuspCylRadius_nonneg z)])
      exact (mul_le_mul_of_nonneg_left hgap_u hc₁.le).trans hg
    have hd : dist ((1 - s₁) • p_x + s₁ • z) ((1 - s₂) • p_x + s₂ • z) ≤ δs := by
      have hdiff : ((1 - s₁) • p_x + s₁ • z) - ((1 - s₂) • p_x + s₂ • z) =
          (s₂ - s₁) • (p_x - z) := by
        ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs12),
        ← dist_eq_norm, dist_comm p_x z, hdist_px]; exact hlen
    exact (quasihyperbolicDist_segment_le (isOpen_cuspDomain n α) (cuspDomain_compl_nonempty n α)
      (mul_pos hc₁ hδs) hsm hbd).trans ((div_le_div_of_nonneg_right hd (by positivity)).trans_eq
        (by field_simp [hc₁.ne', hδs.ne']))
  let v : Fin (ℓ + 1) → EuclideanSpace ℝ (Fin n) := fun k ↦
    (1 - (1 - (2 : ℝ)⁻¹ ^ k.1)) • p_x + (1 - (2 : ℝ)⁻¹ ^ k.1) • z
  have hv_mem : ∀ k, v k ∈ cuspDomain n α := fun k ↦ hv_ray _
    (by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (n := k.1)])
    (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) k.1])
  have hch := quasihyperbolicDist_chain_le (isOpen_cuspDomain n α) hconn
    (cuspDomain_compl_nonempty n α) v hv_mem
  have hv0 : v 0 = p_x := by simp [v]
  rw [hv0] at hch
  have hrz_le : cuspCylRadius z ≤ x ^ α := ((mem_cuspDomain_of_pos hn).mp hzD).2.2.le
  have hst_v : ∀ k : Fin ℓ,
      quasihyperbolicDist (cuspDomain n α) (v k.castSucc) (v k.succ) ≤ 1 / c₁ := fun k ↦ by
    have hpow_le : (2 : ℝ)⁻¹ ^ (k.1 + 1) ≤ (2 : ℝ)⁻¹ ^ k.1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k.1)
    have hpow1 : (2 : ℝ)⁻¹ ^ (k.1 + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hsub_eq :
        (1 - (2 : ℝ)⁻¹ ^ (k.1 + 1)) - (1 - (2 : ℝ)⁻¹ ^ k.1) = (2 : ℝ)⁻¹ ^ (k.1 + 1) := by
      rw [pow_succ]; ring
    refine hray_step (1 - (2 : ℝ)⁻¹ ^ k.1) (1 - (2 : ℝ)⁻¹ ^ (k.1 + 1))
      ((2 : ℝ)⁻¹ ^ (k.1 + 1) * x ^ α)
      (by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (n := k.1)])
      (by linarith) (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (k.1 + 1)])
      (by positivity)
      (by rw [hsub_eq]; exact mul_le_mul_of_nonneg_left hrz_le (by positivity)) ?_
    have hle := mul_le_mul_of_nonneg_left hrz_le (show 0 ≤ 1 - (2 : ℝ)⁻¹ ^ (k.1 + 1) by linarith)
    linarith
  have hfin_v : quasihyperbolicDist (cuspDomain n α) (v (Fin.last ℓ)) z ≤ 1 / c₁ := by
    have hz_eq : (1 - (1 : ℝ)) • p_x + (1 : ℝ) • z = z := by simp
    rw [← hz_eq]
    have hsub_1 : 1 - (1 - (2 : ℝ)⁻¹ ^ ℓ) = (2 : ℝ)⁻¹ ^ ℓ := by ring
    refine hray_step (1 - (2 : ℝ)⁻¹ ^ ℓ) 1 ((2 : ℝ)⁻¹ ^ ℓ * x ^ α)
      (by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (n := ℓ)])
      (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) ℓ]) le_rfl (by positivity)
      (by rw [hsub_1]; exact mul_le_mul_of_nonneg_left hrz_le (by positivity)) ?_
    have hr' : 1 * cuspCylRadius z ≤ (1 - (2 : ℝ)⁻¹ ^ ℓ) * x ^ α := by
      simpa [one_div, inv_pow] using hr_hi
    linarith
  have htri := quasihyperbolicDist_triangle (isOpen_cuspDomain n α) hconn
    (cuspDomain_compl_nonempty n α) (hv_mem 0) (hv_mem (Fin.last ℓ)) hzD
  rw [hv0] at htri
  have hsum_v : ∑ k : Fin ℓ, quasihyperbolicDist (cuspDomain n α) (v k.castSucc) (v k.succ) ≤
      (ℓ : ℝ) / c₁ :=
    (Finset.sum_le_sum fun k _ ↦ hst_v k).trans_eq (by simp [div_eq_mul_inv])
  have : (ℓ : ℝ) / c₁ + 1 / c₁ ≤ (2 * (1 + (ℓ : ℝ))) / c₁ :=
    (add_div _ _ _).symm.trans_le (div_le_div_of_nonneg_right
      (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]) hc₁.le)
  linarith

/-- Quasihyperbolic distance upper bound `k(z, z_0; Ω_α) ≤ C(α) * (1 + ℓ) * 2 ^ ((α - 1) * j)` on
each subdivision cell `cuspCell n α j m`. -/
theorem quasihyperbolicDist_cuspCell_le {α : ℝ} (hα : 1 < α) :
    ∃ C > 0, ∀ {n j m : ℕ}, 1 ≤ j → 1 ≤ m → ∀ z ∈ cuspCell n α j m,
      quasihyperbolicDist (cuspDomain n α) z (cuspBasepoint n) ≤
        C * (1 + (cuspLayer m : ℝ)) * (2 : ℝ) ^ ((α - 1) * (j : ℝ)) := by
  let c₁ : ℝ := min (1 / 4) (1 / (2 * α))
  have hc₁ : 0 < c₁ := lt_min (by norm_num) (by positivity)
  let q : ℝ := (2 : ℝ) ^ (α - 1); have hq1 : 1 < q := Real.one_lt_rpow one_lt_two (sub_pos.mpr hα)
  let C_x : ℝ := (3 ^ (α - 1) + 2 * q ^ 2 / (q - 1)) / c₁
  let C : ℝ := max (C_x + 2 / c₁) (2 / c₁)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun {n j m} hj hm z hz ↦ ?_⟩
  have hzD := cuspCell_subset_cuspDomain hj hm hz; rcases hz with ⟨hn, hx_lo, hx_hi, _, hr_hi⟩
  set x : ℝ := z ⟨0, hn⟩; set ℓ : ℕ := cuspLayer m
  have hm_le : (m + 1 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    exact_mod_cast Nat.succ_le_of_lt (lt_two_pow_cuspLayer m)
  have hm_ge : (2 : ℝ) ^ (ℓ - 1) ≤ (m : ℝ) := by exact_mod_cast two_pow_pred_cuspLayer_le hm
  have hx_lo_pow : 1 / (2 : ℝ) ^ (j + 1) ≤ x := le_trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      show j + ℓ = (j + 1) + (ℓ - 1) by have := one_le_cuspLayer m; omega, pow_add]
    nlinarith [pow_pos (two_pos (α := ℝ)) (j + 1)]) hx_lo
  have hx_hi_pow : x ≤ 1 / (2 : ℝ) ^ j := hx_hi.trans (by
    rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (two_pos (α := ℝ)) j])
  have hx_half : x ≤ 1 / 2 := hx_hi_pow.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)
  have hleg1 : quasihyperbolicDist (cuspDomain n α) (cuspBasepoint n) (cuspAxisPt n x) ≤
      C_x * q ^ j := quasihyperbolicDist_axis_to_basepoint hn hα hj hx_lo_pow hx_hi_pow
  have hleg2 : quasihyperbolicDist (cuspDomain n α) (cuspAxisPt n x) z ≤
      (2 * (1 + (ℓ : ℝ))) / c₁ := quasihyperbolicDist_axis_to_point hn hα hzD hx_half hr_hi
  have htri := quasihyperbolicDist_triangle (isOpen_cuspDomain n α)
    (isConnected_cuspDomain hn (zero_lt_one.trans hα).le) (cuspDomain_compl_nonempty n α)
    hzD (cuspAxisPt_mem_cuspDomain hn α (lt_of_lt_of_le (by positivity) hx_lo_pow) (by linarith))
    (cuspBasepoint_mem_cuspDomain hn α)
  rw [quasihyperbolicDist_comm (cuspDomain n α) z (cuspAxisPt n x),
    quasihyperbolicDist_comm (cuspDomain n α) (cuspAxisPt n x) (cuspBasepoint n)] at htri
  have hqj_eq : q ^ j = (2 : ℝ) ^ ((α - 1) * (j : ℝ)) := by
    dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  have hleg2_q : (2 * (1 + (ℓ : ℝ))) / c₁ ≤ (2 / c₁) * (1 + (ℓ : ℝ)) * q ^ j := by
    rw [show (2 * (1 + (ℓ : ℝ))) / c₁ = (2 / c₁) * (1 + (ℓ : ℝ)) * 1 by ring]
    exact mul_le_mul_of_nonneg_left (one_le_pow₀ hq1.le) (by positivity)
  have hcomb : C_x + (2 / c₁) * (1 + (ℓ : ℝ)) ≤ C * (1 + (ℓ : ℝ)) := by
    nlinarith [le_max_left (C_x + 2 / c₁) (2 / c₁), le_max_right (C_x + 2 / c₁) (2 / c₁),
      Nat.cast_nonneg (α := ℝ) ℓ]
  rw [← hqj_eq]
  calc quasihyperbolicDist (cuspDomain n α) z (cuspBasepoint n)
    _ ≤ (C_x + (2 / c₁) * (1 + (ℓ : ℝ))) * q ^ j := by linarith
    _ ≤ C * (1 + (ℓ : ℝ)) * q ^ j := mul_le_mul_of_nonneg_right hcomb (by positivity)

/-- Lebesgue volume upper bound on each subdivision cell `cuspCell n α j m`. -/
theorem volume_cuspCell_le {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ j m : ℕ,
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (cuspCell n α j m) ≤
        ENNReal.ofReal
          (C / (2 : ℝ) ^ ((j : ℝ) * (α * (n - 1 : ℝ) + 1) + 2 * (cuspLayer m : ℝ))) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) := ⟨⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin k) ↦ v ⟨0, hk⟩) h; norm_num at h0⟩⟩
  have hbal : (volume : Measure (EuclideanSpace ℝ (Fin k))) (ball 0 1) =
      ENNReal.ofReal (unitBallVol k) := by
    rw [unitBallVol_def, Measure.real, ENNReal.ofReal_toReal isBounded_ball.measure_lt_top.ne]
  have hCv_pos : 0 < (k : ℝ) * unitBallVol k + 1 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith [mul_pos hk_pos (unitBallVol_pos k)]
  refine ⟨(k : ℝ) * unitBallVol k + 1, hCv_pos, fun j m ↦ ?_⟩
  set ℓ : ℕ := cuspLayer m
  let a : ℝ := (m : ℝ) / (2 : ℝ) ^ (j + ℓ); let b : ℝ := (m + 1 : ℝ) / (2 : ℝ) ^ (j + ℓ)
  let S : Set (ℝ × EuclideanSpace ℝ (Fin k)) :=
    {p | a ≤ p.1 ∧ p.1 ≤ b ∧ (1 - 1 / (2 : ℝ) ^ (ℓ - 1)) * p.1 ^ α ≤ ‖p.2‖ ∧
      ‖p.2‖ ≤ (1 - 1 / (2 : ℝ) ^ ℓ) * p.1 ^ α}
  have hS_closed : IsClosed S := by
    have hcont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦ p.1 ^ α) {p | a ≤ p.1} :=
      continuous_fst.continuousOn.rpow_const fun _ _ ↦ Or.inr hα
    have hS_eq : S = ({p : ℝ × EuclideanSpace ℝ (Fin k) | a ≤ p.1} ∩ {p | p.1 ≤ b}) ∩
        ({p | a ≤ p.1 ∧ (1 - 1 / (2 : ℝ) ^ (ℓ - 1)) * p.1 ^ α ≤ ‖p.2‖} ∩
          {p | a ≤ p.1 ∧ ‖p.2‖ ≤ (1 - 1 / (2 : ℝ) ^ ℓ) * p.1 ^ α}) := by
      ext p; simp only [S, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [hS_eq]
    refine ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_const)).inter (IsClosed.inter ?_ ?_)
    · exact (isClosed_le continuous_const continuous_fst).isClosed_le
        (continuousOn_const.mul hcont) continuous_snd.norm.continuousOn
    · exact (isClosed_le continuous_const continuous_fst).isClosed_le
        continuous_snd.norm.continuousOn (continuousOn_const.mul hcont)
  have hpre : splitFirstEquiv k ⁻¹' cuspCell (k + 1) α j m = S := by
    ext ⟨x, y⟩
    simp only [mem_preimage, mem_cuspCell_of_pos (by omega : 1 ≤ k + 1),
      show splitFirstEquiv k (x, y) ⟨0, by omega⟩ = x from rfl, cuspCylRadius_splitFirstEquiv,
      S, mem_ofPred_eq, a, b, ℓ]
  rw [← (measurePreserving_splitFirstEquiv k).measure_preimage_emb
    (splitFirstEquiv k).measurableEmbedding, hpre]
  change (volume.prod volume) S ≤ _
  rw [Measure.prod_apply hS_closed.measurableSet]
  have hm_le : (m + 1 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    exact_mod_cast Nat.succ_le_of_lt (lt_two_pow_cuspLayer m)
  have hb_le : b ≤ 1 / (2 : ℝ) ^ j := by
    dsimp [b]; rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (two_pos (α := ℝ)) j]
  let sliceBd : ℝ := (k : ℝ) * unitBallVol k * (1 / (2 : ℝ) ^ ℓ) * (1 / (2 : ℝ) ^ j) ^ (α * k)
  have hslice_le : ∀ x : ℝ, (volume : Measure (EuclideanSpace ℝ (Fin k))) (Prod.mk x ⁻¹' S) ≤
      (Icc a b).indicator (fun _ ↦ ENNReal.ofReal sliceBd) x := fun x ↦ by
    by_cases hx : x ∈ Icc a b
    · rw [indicator_of_mem hx]
      have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
      let c₁ := 1 - 1 / (2 : ℝ) ^ (ℓ - 1); let c₂ := 1 - 1 / (2 : ℝ) ^ ℓ
      have hc₁_nn : 0 ≤ c₁ := sub_nonneg.mpr
        (div_le_one (by positivity) |>.mpr (one_le_pow₀ (by norm_num)))
      have hc₁₂ : c₁ ≤ c₂ := by
        dsimp [c₁, c₂]; linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 ^ (ℓ - 1))
          (pow_le_pow_right₀ (by norm_num) (Nat.sub_le ℓ 1))]
      have hc₂_le1 : c₂ ≤ 1 := by dsimp [c₂]; linarith [show (0 : ℝ) < 1 / 2 ^ ℓ by positivity]
      let r₁ := c₁ * x ^ α; let r₂ := c₂ * x ^ α
      have hr₁_nn : 0 ≤ r₁ := mul_nonneg hc₁_nn (Real.rpow_nonneg hx0 α)
      have hr₁₂ : r₁ ≤ r₂ := mul_le_mul_of_nonneg_right hc₁₂ (Real.rpow_nonneg hx0 α)
      have hsub : Prod.mk x ⁻¹' S ⊆ closedBall 0 r₂ \ ball 0 r₁ := fun y hy ↦
        ⟨mem_closedBall_zero_iff.mpr hy.2.2.2,
          fun hb ↦ not_lt_of_ge hy.2.2.1 (mem_ball_zero_iff.mp hb)⟩
      have hann : (volume : Measure (EuclideanSpace ℝ (Fin k))) (closedBall 0 r₂ \ ball 0 r₁) =
          ENNReal.ofReal (r₂ ^ k - r₁ ^ k) * ENNReal.ofReal (unitBallVol k) := by
        rw [measure_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall hr₁₂))
          measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
          Measure.addHaar_closedBall volume 0 (hr₁_nn.trans hr₁₂),
          Measure.addHaar_ball volume 0 hr₁_nn, finrank_euclideanSpace_fin, hbal,
          ← ENNReal.sub_mul (fun _ _ ↦ ENNReal.ofReal_ne_top),
          ENNReal.ofReal_sub _ (pow_nonneg hr₁_nn k)]
      refine (measure_mono hsub).trans (hann.trans_le ?_)
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr (pow_le_pow_left₀ hr₁_nn hr₁₂ k))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcdiff : c₂ - c₁ = 1 / (2 : ℝ) ^ ℓ := by
        dsimp [c₁, c₂]
        have hℓ_eq : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
          conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by have := one_le_cuspLayer m; omega]
          rw [pow_succ']
        rw [hℓ_eq]; field_simp; ring
      have hpow_diff : r₂ ^ k - r₁ ^ k ≤ (k : ℝ) * (1 / (2 : ℝ) ^ ℓ) * (x ^ α) ^ k := by
        dsimp [r₁, r₂]; rw [mul_pow, mul_pow, ← sub_mul]
        exact (mul_le_mul_of_nonneg_right (pow_sub_pow_le_mul_sub_of_le_one hc₁_nn hc₁₂ hc₂_le1 k)
          (pow_nonneg (Real.rpow_nonneg hx0 α) k)).trans_eq (by rw [hcdiff])
      have hx_pow : (x ^ α) ^ k ≤ (1 / (2 : ℝ) ^ j) ^ (α * k) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
        exact Real.rpow_le_rpow hx0 (hx.2.trans hb_le) (mul_nonneg hα (Nat.cast_nonneg k))
      calc (r₂ ^ k - r₁ ^ k) * unitBallVol k
        _ ≤ ((k : ℝ) * (1 / (2 : ℝ) ^ ℓ) * (1 / (2 : ℝ) ^ j) ^ (α * k)) * unitBallVol k :=
            mul_le_mul_of_nonneg_right (hpow_diff.trans
              (mul_le_mul_of_nonneg_left hx_pow (by positivity))) (unitBallVol_pos k).le
        _ = sliceBd := by dsimp [sliceBd]; ring
    · rw [indicator_of_notMem hx]
      have hemp : Prod.mk x ⁻¹' S = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦
        hx ⟨hy.1, hy.2.1⟩
      simp [hemp]
  have hba_eq : b - a = 1 / (2 : ℝ) ^ (j + ℓ) := by dsimp [a, b]; ring
  have hsliceBd_nn : 0 ≤ sliceBd := by
    dsimp [sliceBd]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (unitBallVol_pos k).le)
      (by positivity)) (Real.rpow_nonneg (by positivity) _)
  calc ∫⁻ x, (volume : Measure (EuclideanSpace ℝ (Fin k))) (Prod.mk x ⁻¹' S) ∂volume
    _ ≤ ∫⁻ x, (Icc a b).indicator (fun _ ↦ ENNReal.ofReal sliceBd) x ∂volume :=
        lintegral_mono hslice_le
    _ = ENNReal.ofReal sliceBd * ENNReal.ofReal (1 / (2 : ℝ) ^ (j + ℓ)) := by
        rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, hba_eq]
    _ = ENNReal.ofReal (sliceBd * (1 / (2 : ℝ) ^ (j + ℓ))) :=
        (ENNReal.ofReal_mul hsliceBd_nn).symm
    _ ≤ ENNReal.ofReal (((k : ℝ) * unitBallVol k + 1) /
          (2 : ℝ) ^ ((j : ℝ) * (α * ((k + 1 : ℕ) - 1 : ℝ) + 1) + 2 * (ℓ : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (1 / (2 : ℝ) ^ j) ^ (α * k) = 1 / (2 : ℝ) ^ ((j : ℝ) * (α * k)) := by
          rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul two_pos.le, one_div]
        have h2 : (2 : ℝ) ^ ((j : ℝ) * (α * ((k + 1 : ℕ) - 1 : ℝ) + 1) + 2 * (ℓ : ℝ)) =
            (2 : ℝ) ^ ℓ * (2 : ℝ) ^ ((j : ℝ) * (α * k)) * (2 : ℝ) ^ (j + ℓ) := by
          rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
            show (j : ℝ) * (α * k + 1) + 2 * (ℓ : ℝ) =
              (ℓ : ℝ) + (j : ℝ) * (α * k) + ((j : ℝ) + (ℓ : ℝ)) by ring,
            Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_natCast, ← Nat.cast_add,
            Real.rpow_natCast]
        rw [h2, show sliceBd * (1 / (2 : ℝ) ^ (j + ℓ)) = ((k : ℝ) * unitBallVol k) /
          ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ ((j : ℝ) * (α * k)) * (2 : ℝ) ^ (j + ℓ)) by
            dsimp [sliceBd]; rw [h1]; ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end QuasihyperbolicAndVolume

/-! ### 3. Cap Domain `cuspCap` ($S_0$) and $L^s$-Averaging Characterization -/

section CapAndSufficiency

/-- Cap domain $S_0 = \Omega_\alpha \cap \{z_0 > 1/4\}$. -/
def cuspCap (n : ℕ) (α : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  cuspDomain n α ∩ {z | ∃ h : 0 < n, 1 / 4 < z ⟨0, h⟩}

theorem mem_cuspCap_of_pos {n : ℕ} (hn : 1 ≤ n) {α : ℝ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ cuspCap n α ↔ z ∈ cuspDomain n α ∧ 1 / 4 < z ⟨0, hn⟩ :=
  ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hn, h2⟩⟩

theorem isOpen_cuspCap (n : ℕ) (α : ℝ) : IsOpen (cuspCap n α) := by
  by_cases hn : 1 ≤ n
  · have heq : cuspCap n α = cuspDomain n α ∩ {z | 1 / 4 < z ⟨0, hn⟩} := by
      ext z; exact mem_cuspCap_of_pos hn
    rw [heq]; exact (isOpen_cuspDomain n α).inter
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨0, hn⟩))
  · exact (by ext z; exact ⟨fun ⟨⟨h, _⟩, _⟩ ↦ absurd h (by omega), False.elim⟩ :
      cuspCap n α = ∅) ▸ isOpen_empty

theorem cuspCap_compl_nonempty (n : ℕ) (α : ℝ) : (cuspCap n α)ᶜ.Nonempty :=
  (cuspDomain_compl_nonempty n α).mono (compl_subset_compl.mpr inter_subset_left)

theorem cuspStarCenter_mem_cuspCap {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    cuspStarCenter n α ∈ cuspCap n α := by
  refine (mem_cuspCap_of_pos hn).mpr ⟨cuspStarCenter_mem_cuspDomain hn α, ?_⟩
  simp only [cuspStarCenter_apply, ↓reduceIte]
  have hle : 1 / (2 * max α 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [le_max_right α 1])
  linarith

theorem cuspBasepoint_mem_cuspCap {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    cuspBasepoint n ∈ cuspCap n α := by
  refine (mem_cuspCap_of_pos hn).mpr ⟨cuspBasepoint_mem_cuspDomain hn α, ?_⟩
  simp only [cuspBasepoint_apply, ↓reduceIte]; norm_num

private lemma rpow_sub_ge_mul_of_ge {α a b c : ℝ} (hα : 1 ≤ α) (hc : 0 < c) (hca : c ≤ a)
    (hab : a < b) : α * c ^ (α - 1) * (b - a) ≤ b ^ α - a ^ α := by
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ α) (Icc a b) :=
    continuousOn_id.rpow_const fun u hu ↦ Or.inr (by linarith [hu.1])
  have hder : ∀ u ∈ Ioo a b, HasDerivAt (fun v : ℝ ↦ v ^ α) (α * u ^ (α - 1)) u :=
    fun u hu ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [hu.1]))
  obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ α)
    (fun u : ℝ ↦ α * u ^ (α - 1)) hab hcont hder
  have hξ_lb : α * c ^ (α - 1) ≤ α * ξ ^ (α - 1) := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hc.le (hca.trans hξ.1.le) (sub_nonneg.mpr hα)) (by linarith)
  exact (le_div_iff₀ (sub_pos.mpr hab)).mp (hsl ▸ hξ_lb)

private lemma ray_boundaryDist_cuspCap {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 1 ≤ α) :
    ∃ δ₀ > 0, ∀ z ∈ cuspCap n α, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • cuspStarCenter n α + t • z ∈ cuspCap n α ∧
        (1 - t) * δ₀ ≤ boundaryDist (cuspCap n α) ((1 - t) • cuspStarCenter n α + t • z) := by
  let δ₀ : ℝ := min (1 / 8) (min (1 / (4 * α)) ((1 / 4) * (1 / 32 : ℝ) ^ α))
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ8 : δ₀ ≤ 1 / 8 := min_le_left _ _
  have hδ4α : δ₀ ≤ 1 / (4 * α) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ32 : δ₀ ≤ (1 / 4) * (1 / 32 : ℝ) ^ α := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ₀, hδ₀, fun z hz t ht ↦ ?_⟩
  obtain ⟨hzD, hx_gt⟩ := (mem_cuspCap_of_pos hn).mp hz
  obtain ⟨hx0, hx1, hrz⟩ := (mem_cuspDomain_of_pos hn).mp hzD
  let c := cuspStarCenter n α; let p := (1 - t) • c + t • z
  have hc0 : c ⟨0, hn⟩ = 1 - 1 / (2 * α) := by simp [c, cuspStarCenter_apply, max_eq_left hα]
  have hp0 : p ⟨0, hn⟩ = (1 - t) * (1 - 1 / (2 * α)) + t * z ⟨0, hn⟩ := by simp [p, hc0]
  have h2α : 1 / (2 * α) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hp_mem : p ∈ cuspCap n α := (mem_cuspCap_of_pos hn).mpr
    ⟨starConvex_cuspDomain hn (zero_le_one.trans hα) hzD (sub_nonneg.mpr ht.2) ht.1 (by ring),
      by rw [hp0]; nlinarith [ht.1, ht.2]⟩
  refine ⟨hp_mem, ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
  · simp [boundaryDist_nonneg]
  have hs_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
  rw [boundaryDist_def, le_infDist (cuspCap_compl_nonempty n α)]
  intro w hw; by_contra! hdist
  have hdx : |w ⟨0, hn⟩ - p ⟨0, hn⟩| < (1 - t) * δ₀ :=
    (by rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - p) ⟨0, hn⟩ :
      |w ⟨0, hn⟩ - p ⟨0, hn⟩| ≤ dist w p).trans_lt (by rwa [dist_comm])
  have hdr : |cuspCylRadius w - cuspCylRadius p| < (1 - t) * δ₀ :=
    (abs_cuspCylRadius_sub_le w p).trans_lt (by rwa [dist_comm])
  have hpr : cuspCylRadius p = t * cuspCylRadius z :=
    cuspCylRadius_affine_zero (cuspCylRadius_cuspStarCenter n α) ht.1
  have hw_gt14 : 1 / 4 < w ⟨0, hn⟩ := by
    have h1 := (abs_lt.mp hdx).1; have h2 := mul_le_mul_of_nonneg_left hδ8 hs_pos.le
    nlinarith [ht.1, ht.2]
  have hw_lt1 : w ⟨0, hn⟩ < 1 := by
    have hlt : δ₀ < 1 / (2 * α) :=
      hδ4α.trans_lt (div_lt_div_of_pos_left one_pos (by positivity) (by linarith))
    have h1 := (abs_lt.mp hdx).2; have h2 := mul_lt_mul_of_pos_left hlt hs_pos
    nlinarith [ht.1, ht.2]
  have hrw : cuspCylRadius w < w ⟨0, hn⟩ ^ α := by
    by_cases ht_small : t ≤ (1 / 8 : ℝ) ^ α
    · have hrz1 : cuspCylRadius z < 1 :=
        hrz.trans_le (Real.rpow_le_one hx0.le hx1.le (by linarith))
      have hpr_le : cuspCylRadius p ≤ (1 / 8 : ℝ) ^ α := by
        rw [hpr]; nlinarith [ht.1, cuspCylRadius_nonneg z]
      have h8_4 : (1 / 8 : ℝ) ^ α ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ α := by
        rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) * (1 / 4 : ℝ) by norm_num,
          Real.mul_rpow (by norm_num) (by norm_num)]
        exact mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα).trans_eq
            (Real.rpow_one _)) (by positivity)
      have h32_4 : (1 / 32 : ℝ) ^ α ≤ (1 / 4 : ℝ) ^ α :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith)
      have h4_w : (1 / 4 : ℝ) ^ α < w ⟨0, hn⟩ ^ α :=
        Real.rpow_lt_rpow (by norm_num) hw_gt14 (by linarith)
      have hδ_le : (1 - t) * δ₀ ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ α :=
        (mul_le_mul (by linarith [ht.1]) hδ32 hδ₀.le zero_le_one).trans (by linarith)
      linarith [(abs_lt.mp hdr).2]
    · push Not at ht_small
      have ht_pos : 0 < t := lt_trans (by positivity) ht_small
      let a : ℝ := t ^ α⁻¹ * z ⟨0, hn⟩
      have ht_inv_gt : 1 / 8 < t ^ α⁻¹ := by
        have h := Real.rpow_lt_rpow (by positivity) ht_small (inv_pos.mpr (by linarith : 0 < α))
        rwa [Real.rpow_rpow_inv (by norm_num) (by linarith : α ≠ 0)] at h
      have ha_gt : 1 / 32 < a := by dsimp [a]; nlinarith
      have hgap := rpow_inv_mul_add_gap_le hα hx0 hx1.le ht.1 ht.2
      have hwa_diff : (1 - t) / (4 * α) < w ⟨0, hn⟩ - a := by
        have hδ_s : (1 - t) * δ₀ ≤ (1 - t) / (4 * α) := by
          simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hδ4α hs_pos.le
        have h1 := (abs_lt.mp hdx).1
        have h2 : (1 - t) / (2 * α) - (1 - t) / (4 * α) = (1 - t) / (4 * α) := by ring
        dsimp [a]; linarith
      have haw_lt : a < w ⟨0, hn⟩ := by linarith [div_pos hs_pos (by positivity : 0 < 4 * α)]
      have hmvt := rpow_sub_ge_mul_of_ge hα (by norm_num : (0 : ℝ) < 1 / 32) ha_gt.le haw_lt
      have hrpow_lb : (1 / 4 : ℝ) * (1 / 32 : ℝ) ^ (α - 1) * (1 - t) ≤ w ⟨0, hn⟩ ^ α - a ^ α := by
        have h2 : α * (1 / 32 : ℝ) ^ (α - 1) * ((1 - t) / (4 * α)) =
            (1 / 4 : ℝ) * (1 / 32 : ℝ) ^ (α - 1) * (1 - t) := by
          field_simp [show α ≠ 0 by linarith]
        have hmul := mul_le_mul_of_nonneg_left hwa_diff.le
          (show 0 ≤ α * (1 / 32 : ℝ) ^ (α - 1) by positivity)
        linarith
      have ha_pow : a ^ α = t * z ⟨0, hn⟩ ^ α := by
        dsimp [a]
        rw [Real.mul_rpow (by positivity) hx0.le, Real.rpow_inv_rpow ht.1 (by linarith)]
      have hpr_lt : cuspCylRadius p < a ^ α := by
        rw [hpr, ha_pow]; exact mul_lt_mul_of_pos_left hrz ht_pos
      have h32_lt : (1 / 32 : ℝ) ^ α ≤ (1 / 32 : ℝ) ^ (α - 1) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      have hδ_le : (1 - t) * δ₀ ≤ (1 / 4 : ℝ) * (1 / 32 : ℝ) ^ (α - 1) * (1 - t) := by
        have h1 := mul_le_mul_of_nonneg_left hδ32 hs_pos.le
        have h2 := mul_le_mul_of_nonneg_right h32_lt hs_pos.le
        nlinarith
      linarith [(abs_lt.mp hdr).2]
  exact hw ((mem_cuspCap_of_pos hn).mpr
    ⟨(mem_cuspDomain_of_pos hn).mpr ⟨by linarith, hw_lt1, hrw⟩, hw_gt14⟩)

/-- `cuspCap n α` ($S_0$) is a John domain for `1 ≤ n` and `1 ≤ α`. -/
theorem isJohnDomain_cuspCap {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 1 ≤ α) :
    ∃ A : ℝ, IsJohnDomain (cuspCap n α) A := by
  obtain ⟨δ₀, hδ₀, hray⟩ := ray_boundaryDist_cuspCap hn hα
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp
    ((isBounded_cuspDomain (n := n) (zero_le_one.trans hα)).subset inter_subset_left)
  have hdist : ∀ z ∈ cuspCap n α, dist (cuspStarCenter n α) z ≤ 2 * max R₀ 1 := fun z hz ↦ by
    linarith [hR₀ z hz, hR₀ _ (cuspStarCenter_mem_cuspCap hn α),
      dist_le_norm_add_norm (cuspStarCenter n α) z, le_max_left R₀ 1]
  exact ⟨_, (isJohnDomainWithCenter_of_ray_boundaryDist (cuspStarCenter_mem_cuspCap hn α)
    hδ₀ hdist hray).isJohnDomain⟩

private lemma quasihyperbolicDist_le_of_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) {c z : E} (hz : z ∈ Ω) {D δ₀ : ℝ}
    (hD : 0 < D) (hδ₀ : 0 < δ₀) (hdist : dist z c ≤ D)
    (hray : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • c + t • z ∈ Ω ∧
      (1 - t) * δ₀ ≤ boundaryDist Ω ((1 - t) • c + t • z)) :
    quasihyperbolicDist Ω z c ≤
      1 + (D / δ₀) * (Real.log 2 + max 0 (Real.log (2 * D / boundaryDist Ω z))) := by
  let δ := boundaryDist Ω z; have hδ := boundaryDist_pos_of_isOpen hΩ hΩc hz
  let γ : ℝ → E := fun t ↦ (1 - t) • c + t • z
  have hγ_pc1 : TauCeti.IsPiecewiseC1On γ 0 1 := TauCeti.IsPiecewiseC1On.of_contDiffOn
    (((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)).contDiffOn
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ht ↦ (hray t ht).1
  have hderiv : ∀ t : ℝ, deriv γ t = z - c := fun t ↦ by
    have hd := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const c).add
      ((hasDerivAt_id t).smul_const z)
    change HasDerivAt γ ((0 - 1) • c + 1 • z) t at hd; rw [hd.deriv]; module
  let τ : ℝ := min (1 / 2) (δ / (2 * D))
  have hτ_pos : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ_half : τ ≤ 1 / 2 := min_le_left _ _
  have hτ_δ : τ * D ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le).trans_eq (by field_simp [hD.ne'])
  have hint := intervalIntegrable_quasihyperbolicSpeed_of_isPiecewiseC1On hΩ hΩc hγ_pc1
    (uIcc_of_le (zero_le_one' ℝ) ▸ hγ_mem)
  rw [quasihyperbolicDist_comm]
  refine (quasihyperbolicDist_le_quasihyperbolicLength (by simp [γ]) (by simp [γ])
    hγ_pc1 hγ_mem).trans ?_
  rw [← quasihyperbolicLength_add (b := 1 - τ)
    (uIcc_of_le (zero_le_one' ℝ) ▸ ⟨by linarith, by linarith⟩) hint]
  have h1 : quasihyperbolicLength Ω γ 0 (1 - τ) ≤ (D / δ₀) * (-Real.log τ) := by
    have h01τ : (0 : ℝ) ≤ 1 - τ := by linarith
    rw [quasihyperbolicLength_def, TauCeti.densityLength_def, uIcc_of_le h01τ,
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    let g : ℝ → ℝ := fun t ↦ (D / δ₀) * (1 - t)⁻¹
    have hg_pos : ∀ t ∈ Icc (0 : ℝ) (1 - τ), 0 < 1 - t := fun t ht ↦ by linarith [ht.2]
    have hg_cont : ContinuousOn g (Icc 0 (1 - τ)) :=
      continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀ fun t ht ↦
        (hg_pos t ht).ne')
    let F : ℝ → ℝ := fun t ↦ -(D / δ₀) * Real.log (1 - t)
    have hF : ∀ t ∈ Icc (0 : ℝ) (1 - τ), HasDerivAt F (g t) t := fun t ht ↦ by
      refine (((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log
        (hg_pos t ht).ne')).const_mul (-(D / δ₀))).congr_deriv ?_
      dsimp [g]; ring
    have hpt : ∀ t ∈ Ioc (0 : ℝ) (1 - τ), quasihyperbolicDensity Ω (γ t) * ‖deriv γ t‖ ≤ g t :=
      fun t ht ↦ by
        have ht_cc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, by linarith [ht.2]⟩
        have hpos_t : 0 < 1 - t := hg_pos t ⟨ht.1.le, ht.2⟩
        rw [quasihyperbolicDensity_def, hderiv t, ← dist_eq_norm]
        exact (mul_le_mul (inv_anti₀ (mul_pos hpos_t hδ₀) (hray t ht_cc).2)
          hdist dist_nonneg (by positivity)).trans_eq (by dsimp [g]; field_simp [hδ₀.ne'])
    have hint1 : IntervalIntegrable (fun t ↦ quasihyperbolicDensity Ω (γ t) * ‖deriv γ t‖)
        volume 0 (1 - τ) := hint.mono_set (by
      rw [uIcc_of_le h01τ, uIcc_of_le (zero_le_one' ℝ)]; exact Icc_subset_Icc_right (by linarith))
    refine (setIntegral_mono_on hint1.1 (hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      measurableSet_Ioc hpt).trans_eq ?_
    rw [← intervalIntegral.integral_of_le h01τ, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hF t (uIcc_of_le h01τ ▸ ht)) (uIcc_of_le h01τ ▸ hg_cont).intervalIntegrable]
    dsimp [F]; simp [sub_sub_cancel]
  have h2 : quasihyperbolicLength Ω γ (1 - τ) 1 ≤ 1 := by
    have hτ1 : 1 - τ ≤ 1 := by linarith
    rw [quasihyperbolicLength_def, TauCeti.densityLength_def, uIcc_of_le hτ1,
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hpt : ∀ t ∈ Ioc (1 - τ) 1, quasihyperbolicDensity Ω (γ t) * ‖deriv γ t‖ ≤ 2 * D / δ :=
      fun t ht ↦ by
        have hd_γz : dist (γ t) z ≤ δ / 2 := by
          rw [dist_eq_norm, show γ t - z = (1 - t) • (c - z) by dsimp [γ]; module, norm_smul,
            Real.norm_of_nonneg (sub_nonneg.mpr ht.2), ← dist_eq_norm, dist_comm c z]
          exact (mul_le_mul (by linarith [ht.1] : 1 - t ≤ τ)
            hdist dist_nonneg hτ_pos.le).trans hτ_δ
        have hbd_γ : δ / 2 ≤ boundaryDist Ω (γ t) := by
          have hlip := (le_abs_self _).trans (abs_boundaryDist_sub_le Ω z (γ t))
          rw [dist_comm] at hd_γz; linarith
        rw [quasihyperbolicDensity_def, hderiv t, ← dist_eq_norm]
        exact (mul_le_mul (inv_anti₀ (half_pos hδ) hbd_γ) hdist dist_nonneg
          (by positivity)).trans_eq (by ring)
    have hint2 : IntervalIntegrable (fun t ↦ quasihyperbolicDensity Ω (γ t) * ‖deriv γ t‖)
        volume (1 - τ) 1 := hint.mono_set (by
      rw [uIcc_of_le hτ1, uIcc_of_le (zero_le_one' ℝ)]; exact Icc_subset_Icc_left (by linarith))
    refine (setIntegral_mono_on hint2.1 (integrableOn_const (hs := by simp))
      measurableSet_Ioc hpt).trans ?_
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hτ1, sub_sub_cancel, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
      (by field_simp [hD.ne', hδ.ne']; exact div_self hδ.ne')
  have hlog_τ : -Real.log τ ≤ Real.log 2 + max 0 (Real.log (2 * D / δ)) := by
    rcases min_cases (1 / 2 : ℝ) (δ / (2 * D)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [show τ = 1 / 2 from hmin, one_div, Real.log_inv, neg_neg]
      linarith [le_max_left (0 : ℝ) (Real.log (2 * D / δ))]
    · rw [show τ = δ / (2 * D) from hmin, Real.log_div hδ.ne' (by positivity),
        Real.log_div (by positivity) hδ.ne']
      linarith [Real.log_nonneg one_le_two, le_max_right (0 : ℝ) (Real.log (2 * D) - Real.log δ)]
  linarith [mul_le_mul_of_nonneg_left hlog_τ (div_nonneg hD.le hδ₀.le)]

/-- Quasihyperbolic $L^s$-integrability on the cap domain `cuspCap n α`. -/
theorem lintegral_quasihyperbolicDist_cuspCap_lt_top {n : ℕ} (hn : 1 ≤ n) {α s : ℝ}
    (hα : 1 ≤ α) (hs : 1 ≤ s) :
    ∫⁻ z in cuspCap n α,
      ENNReal.ofReal (quasihyperbolicDist (cuspCap n α) z (cuspBasepoint n)) ^ s ∂volume < ⊤ := by
  obtain ⟨δ₀, hδ₀, hray⟩ := ray_boundaryDist_cuspCap hn hα
  let c := cuspStarCenter n α
  have hc_mem := cuspStarCenter_mem_cuspCap hn α
  have hzb_mem := cuspBasepoint_mem_cuspCap hn α
  have hcap_open := isOpen_cuspCap n α
  have hcap_compl := cuspCap_compl_nonempty n α
  have hcap_bdd : Bornology.IsBounded (cuspCap n α) :=
    (isBounded_cuspDomain (zero_le_one.trans hα)).subset inter_subset_left
  have hcap_conn : IsConnected (cuspCap n α) := by
    have hstar : StarConvex ℝ c (cuspCap n α) := fun z hz a b ha hb hab ↦ by
      rw [show a = 1 - b by linarith]; exact (hray z hz b ⟨hb, by linarith⟩).1
    exact (hstar.isPathConnected hc_mem).isConnected
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hdist_c : ∀ z ∈ cuspCap n α, dist z c ≤ 4 := fun z hz ↦ by
    have h2 : ∀ w ∈ cuspDomain n α, ‖w‖ ≤ 2 := fun w ⟨hnw, hw0, hwr⟩ ↦ by
      have hr1 : cuspCylRadius w ≤ 1 :=
        hwr.le.trans (Real.rpow_le_one hw0.1.le hw0.2.le (by linarith))
      have hsq : ‖w‖ ^ 2 ≤ 2 ^ 2 := by
        rw [norm_sq_eq_sq_add_cuspCylRadius_sq hnw]
        nlinarith [hw0.1, hw0.2, cuspCylRadius_nonneg w]
      nlinarith [norm_nonneg w]
    linarith [dist_le_norm_add_norm z c, h2 z hz.1, h2 c hc_mem.1]
  let S : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    cuspCap n α \ ((fun y ↦ c + (1 - (2 : ℝ)⁻¹ ^ k) • (y - c)) '' cuspCap n α)
  have hμS_le : ∀ k ≥ 1, (volume : Measure (EuclideanSpace ℝ (Fin n))) (S k) ≤
      ENNReal.ofReal ((n : ℝ) * (2 : ℝ)⁻¹ ^ k) * volume (cuspCap n α) := fun k hk ↦ by
    let r : ℝ := 1 - (2 : ℝ)⁻¹ ^ k
    have hpow_le : (2 : ℝ)⁻¹ ^ k ≤ 2⁻¹ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk |>.trans_eq (pow_one _)
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hr_le1 : r ≤ 1 := by dsimp [r]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) k]
    let T_img := (fun y : EuclideanSpace ℝ (Fin n) ↦ c + r • (y - c)) '' cuspCap n α
    have hT_sub : T_img ⊆ cuspCap n α := by
      rintro z ⟨y, hy, rfl⟩
      dsimp only
      rw [show c + r • (y - c) = (1 - r) • c + r • y by module]
      exact (hray y hy r ⟨hr_pos.le, hr_le1⟩).1
    have hT_open : IsOpen T_img := by
      let e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
        (Homeomorph.smul (Units.mk0 r hr_pos.ne')).trans (Homeomorph.addLeft c)
      have himg : T_img = (fun y ↦ c + r • y) '' ((fun y ↦ y - c) '' cuspCap n α) := by
        ext z; simp [T_img, image_image]
      rw [himg]; exact e.isOpenMap _ ((Homeomorph.subRight c).isOpenMap _ hcap_open)
    have hT_meas : volume T_img = ENNReal.ofReal (r ^ n) * volume (cuspCap n α) := by
      have himg_eq : T_img = (fun y ↦ c + y) '' (r • ((fun y ↦ -c + y) '' cuspCap n α)) := by
        ext z; simp only [T_img, mem_image]
        exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨r • (-c + y), Set.smul_mem_smul_set ⟨y, hy, rfl⟩, by
            simpa [show -c + y = y - c by abel] using h⟩,
          fun ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, h⟩ ↦
            ⟨y, hy, by simpa [show y - c = -c + y by abel] using h⟩⟩
      rw [himg_eq, image_add_left, measure_preimage_add, Measure.addHaar_smul volume r,
        finrank_euclideanSpace_fin, abs_of_pos (pow_pos hr_pos _), image_add_left,
        measure_preimage_add]
    have hΩ_top : (volume : Measure (EuclideanSpace ℝ (Fin n))) (cuspCap n α) ≠ ∞ :=
      hcap_bdd.measure_lt_top.ne
    have hT_top : volume T_img ≠ ∞ := ((measure_mono hT_sub).trans_lt hcap_bdd.measure_lt_top).ne
    rw [measure_sdiff hT_sub hT_open.measurableSet.nullMeasurableSet hT_top, hT_meas]
    conv_lhs => arg 1; rw [← one_mul (volume (cuspCap n α)), ← ENNReal.ofReal_one]
    rw [← ENNReal.sub_mul (fun _ _ ↦ hΩ_top), ← ENNReal.ofReal_sub _ (pow_nonneg hr_pos.le _)]
    have hpow := pow_sub_pow_le_mul_sub_of_le_one hr_pos.le hr_le1 le_rfl n
    simp only [one_pow, r, sub_sub_cancel] at hpow; gcongr
  let A : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    if k = 0 then {z ∈ cuspCap n α | (2 : ℝ)⁻¹ * δ₀ ≤ boundaryDist (cuspCap n α) z}
    else {z ∈ cuspCap n α | (2 : ℝ)⁻¹ ^ (k + 1) * δ₀ ≤ boundaryDist (cuspCap n α) z ∧
      boundaryDist (cuspCap n α) z < (2 : ℝ)⁻¹ ^ k * δ₀}
  have hA_eq : ∀ k ≥ 1, A k = {z ∈ cuspCap n α | (2 : ℝ)⁻¹ ^ (k + 1) * δ₀ ≤
      boundaryDist (cuspCap n α) z ∧ boundaryDist (cuspCap n α) z < (2 : ℝ)⁻¹ ^ k * δ₀} :=
    fun k hk ↦ by dsimp [A]; split_ifs with h <;> [omega; rfl]
  have hcov : cuspCap n α ⊆ ⋃ k : ℕ, A k := fun z hz ↦ by
    by_cases h0 : (2 : ℝ)⁻¹ * δ₀ ≤ boundaryDist (cuspCap n α) z
    · exact mem_iUnion.mpr ⟨0, by dsimp [A]; exact ⟨hz, h0⟩⟩
    · push Not at h0
      have hδz := boundaryDist_pos_of_isOpen hcap_open hcap_compl hz
      have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k * δ₀) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
          (by norm_num) (by norm_num)).mul_const δ₀
      have hex : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ k * δ₀ ≤ boundaryDist (cuspCap n α) z :=
        ((htend.eventually (gt_mem_nhds hδz)).mono fun _ h ↦ h.le).exists
      classical set m := Nat.find hex
      have hm2 : 2 ≤ m := by
        by_contra hlt; have hs_m : (2 : ℝ)⁻¹ ^ m * δ₀ ≤ boundaryDist (cuspCap n α) z :=
          Nat.find_spec hex
        have : m = 0 ∨ m = 1 := by omega
        rcases this with hm0 | hm1
        · rw [hm0, pow_zero, one_mul] at hs_m; linarith
        · rw [hm1, pow_one] at hs_m; linarith
      refine mem_iUnion.mpr ⟨m - 1, ?_⟩; rw [hA_eq (m - 1) (by omega)]
      exact ⟨hz, by rw [Nat.sub_add_cancel (by omega)]; exact Nat.find_spec hex,
        not_le.mp (Nat.find_min hex (Nat.sub_lt (by omega) Nat.one_pos))⟩
  have hA_sub_S : ∀ k ≥ 1, A k ⊆ S k := fun k hk z hz ↦ by
    rw [hA_eq k hk] at hz; refine ⟨hz.1, fun ⟨y, hy, hyeq⟩ ↦ ?_⟩
    have hpow_le : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    have hbd := (hray y hy (1 - (2 : ℝ)⁻¹ ^ k) ⟨by linarith, by linarith⟩).2
    change c + (1 - (2 : ℝ)⁻¹ ^ k) • (y - c) = z at hyeq
    rw [show (1 - (1 - (2 : ℝ)⁻¹ ^ k)) • c + (1 - (2 : ℝ)⁻¹ ^ k) • y =
      c + (1 - (2 : ℝ)⁻¹ ^ k) • (y - c) by module, hyeq, sub_sub_cancel] at hbd
    linarith [hz.2.2]
  let B₀ : ℝ := 1 + (4 / δ₀) * (Real.log 2 + max 0 (Real.log (8 / δ₀)))
  let M : ℝ := B₀ + (4 / δ₀) * Real.log 2 + 1
  have hM_pos : 0 < M := by
    have hB0_nn : 0 ≤ B₀ := add_nonneg zero_le_one (mul_nonneg (by positivity)
      (add_nonneg (Real.log_nonneg one_le_two) (le_max_left _ _)))
    have h4_nn : 0 ≤ (4 / δ₀) * Real.log 2 :=
      mul_nonneg (by positivity) (Real.log_nonneg one_le_two)
    dsimp [M]; linarith
  have hk_bound : ∀ k : ℕ, ∀ z ∈ A k,
      quasihyperbolicDist (cuspCap n α) z c ≤ M * (k + 1 : ℝ) := fun k z hz ↦ by
    have hzC : z ∈ cuspCap n α := by
      rcases eq_or_ne k 0 with rfl | hk0; · exact hz.1
      rw [hA_eq k (by omega)] at hz; exact hz.1
    have hδz := boundaryDist_pos_of_isOpen hcap_open hcap_compl hzC
    have hkr := quasihyperbolicDist_le_of_ray hcap_open hcap_compl hzC (by norm_num : (0 : ℝ) < 4)
      hδ₀ (hdist_c z hzC) (hray z hzC)
    have hratio : 2 * 4 / boundaryDist (cuspCap n α) z ≤ (8 / δ₀) * 2 ^ (k + 1) := by
      have hlb : (2 : ℝ)⁻¹ ^ (k + 1) * δ₀ ≤ boundaryDist (cuspCap n α) z := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simpa [A] using hz.2
        · rw [hA_eq k (by omega)] at hz; exact hz.2.1
      rw [div_le_iff₀ hδz]
      calc (2 : ℝ) * 4 = (8 / δ₀) * (2 : ℝ) ^ (k + 1) * ((2 : ℝ)⁻¹ ^ (k + 1) * δ₀) := by
            rw [inv_pow]; field_simp [hδ₀.ne']; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hlb (by positivity)
    have hlog_le : Real.log (2 * 4 / boundaryDist (cuspCap n α) z) ≤
        Real.log (8 / δ₀) + (k + 1 : ℝ) * Real.log 2 := by
      refine (Real.log_le_log (by positivity) hratio).trans_eq ?_
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; rfl
    have hmax_le : max 0 (Real.log (2 * 4 / boundaryDist (cuspCap n α) z)) ≤
        max 0 (Real.log (8 / δ₀)) + (k + 1 : ℝ) * Real.log 2 :=
      max_le (add_nonneg (le_max_left _ _)
          (mul_nonneg (by positivity) (Real.log_nonneg one_le_two)))
        (hlog_le.trans (add_le_add_left (le_max_right _ _) _))
    have hstep1 : quasihyperbolicDist (cuspCap n α) z c ≤
        B₀ + ((4 / δ₀) * Real.log 2) * (k + 1 : ℝ) := by
      have h1 : 1 + (4 / δ₀) *
          (Real.log 2 + max 0 (Real.log (2 * 4 / boundaryDist (cuspCap n α) z))) ≤
          1 + (4 / δ₀) *
            (Real.log 2 + (max 0 (Real.log (8 / δ₀)) + (k + 1 : ℝ) * Real.log 2)) := by
        gcongr
      have h2 := hkr.trans h1
      dsimp [B₀]; linarith
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hB0_nn : 0 ≤ B₀ := add_nonneg zero_le_one (mul_nonneg (by positivity)
      (add_nonneg (Real.log_nonneg one_le_two) (le_max_left _ _)))
    dsimp [M]; nlinarith [mul_nonneg (show 0 ≤ 4 / δ₀ by positivity) (Real.log_nonneg one_le_two)]
  have hsum_c : ∫⁻ z in cuspCap n α, ENNReal.ofReal (quasihyperbolicDist (cuspCap n α) z c) ^ s
      ∂volume < ⊤ := by
    have h0 : ∫⁻ z in A 0, ENNReal.ofReal (quasihyperbolicDist (cuspCap n α) z c) ^ s ∂volume ≤
        ENNReal.ofReal (M ^ s) * volume (cuspCap n α) := by
      refine (setLIntegral_mono measurable_const fun z hz ↦ ?_).trans
        (by rw [setLIntegral_const]; gcongr; exact fun w hw ↦ hw.1)
      rw [← ENNReal.ofReal_rpow_of_nonneg hM_pos.le hs0.le]
      exact ENNReal.rpow_le_rpow
        (ENNReal.ofReal_le_ofReal (by simpa using hk_bound 0 z hz)) hs0.le
    have hk_term : ∀ k : ℕ, ∫⁻ z in A (k + 1),
        ENNReal.ofReal (quasihyperbolicDist (cuspCap n α) z c) ^ s ∂volume ≤
        ENNReal.ofReal ((n : ℝ) * M ^ s * (((k + 1 + 1 : ℕ) : ℝ) ^ s * (2 : ℝ)⁻¹ ^ (k + 1))) *
          volume (cuspCap n α) := fun k ↦ by
      have hpt : ∀ z ∈ A (k + 1), ENNReal.ofReal (quasihyperbolicDist (cuspCap n α) z c) ^ s ≤
          ENNReal.ofReal ((M * (((k + 1 + 1 : ℕ) : ℝ))) ^ s) := fun z hz ↦ by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0.le]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
          (by simpa [Nat.cast_add, Nat.cast_one] using hk_bound (k + 1) z hz)) hs0.le
      calc ∫⁻ z in A (k + 1), ENNReal.ofReal (quasihyperbolicDist (cuspCap n α) z c) ^ s ∂volume
        _ ≤ ENNReal.ofReal ((M * ((k + 1 + 1 : ℕ) : ℝ)) ^ s) * volume (A (k + 1)) :=
            (setLIntegral_mono measurable_const hpt).trans_eq (setLIntegral_const _ _)
        _ ≤ ENNReal.ofReal ((M * ((k + 1 + 1 : ℕ) : ℝ)) ^ s) *
              (ENNReal.ofReal ((n : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1)) * volume (cuspCap n α)) := by
            gcongr; exact (measure_mono (hA_sub_S (k + 1) (Nat.le_add_left 1 k))).trans
              (hμS_le (k + 1) (Nat.le_add_left 1 k))
        _ = _ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              Real.mul_rpow hM_pos.le (Nat.cast_nonneg _)]
            congr 2; ring
    have hsumm : Summable (fun k : ℕ ↦ ((k + 1 + 1 : ℕ) : ℝ) ^ s * (2 : ℝ)⁻¹ ^ (k + 1)) := by
      have h := (summable_nat_add_iff 1).mpr
        (summable_nat_add_one_rpow_mul_pow (α := s) (q := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
      exact h.congr fun k ↦ by push_cast; ring
    calc ∫⁻ z in cuspCap n α, ENNReal.ofReal (quasihyperbolicDist (cuspCap n α) z c) ^ s ∂volume
      _ ≤ ∑' k : ℕ, ∫⁻ z in A k, ENNReal.ofReal (quasihyperbolicDist (cuspCap n α) z c) ^ s
            ∂volume := (lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)
      _ = (∫⁻ z in A 0, ENNReal.ofReal (quasihyperbolicDist (cuspCap n α) z c) ^ s ∂volume) +
            ∑' k : ℕ, ∫⁻ z in A (k + 1),
              ENNReal.ofReal (quasihyperbolicDist (cuspCap n α) z c) ^ s ∂volume :=
          tsum_eq_zero_add' CompleteLattice.summable
      _ ≤ ENNReal.ofReal (M ^ s) * volume (cuspCap n α) +
            (∑' k : ℕ, ENNReal.ofReal ((n : ℝ) * M ^ s *
              (((k + 1 + 1 : ℕ) : ℝ) ^ s * (2 : ℝ)⁻¹ ^ (k + 1)))) * volume (cuspCap n α) := by
          rw [← ENNReal.tsum_mul_right]; exact add_le_add h0 (tsum_le_tsum hk_term)
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          hcap_bdd.measure_lt_top, ENNReal.mul_lt_top (by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsumm.mul_left _)]
            exact ENNReal.ofReal_lt_top) hcap_bdd.measure_lt_top⟩
  let K₀ : ℝ := quasihyperbolicDist (cuspCap n α) c (cuspBasepoint n)
  have hshift : ∫⁻ z in cuspCap n α,
      ENNReal.ofReal (quasihyperbolicDist (cuspCap n α) z (cuspBasepoint n)) ^ s ∂volume ≤
      (2 : ℝ≥0∞) ^ s * ((∫⁻ z in cuspCap n α,
        ENNReal.ofReal (quasihyperbolicDist (cuspCap n α) z c) ^ s ∂volume) +
        ENNReal.ofReal K₀ ^ s * volume (cuspCap n α)) := by
    calc ∫⁻ z in cuspCap n α,
          ENNReal.ofReal (quasihyperbolicDist (cuspCap n α) z (cuspBasepoint n)) ^ s ∂volume
      _ ≤ ∫⁻ z in cuspCap n α, (2 : ℝ≥0∞) ^ s *
            (ENNReal.ofReal (quasihyperbolicDist (cuspCap n α) z c) ^ s +
              ENNReal.ofReal K₀ ^ s) ∂volume := by
          refine setLIntegral_mono_ae' hcap_open.measurableSet (.of_forall fun z hz ↦ ?_)
          have htri :=
            quasihyperbolicDist_triangle hcap_open hcap_conn hcap_compl hz hc_mem hzb_mem
          exact (ENNReal.rpow_le_rpow ((ENNReal.ofReal_le_ofReal htri).trans
            (ENNReal.ofReal_add (quasihyperbolicDist_nonneg _ _ _)
              (quasihyperbolicDist_nonneg _ _ _)).le) hs0.le).trans
            (ennreal_add_rpow_le_two_rpow_mul_of_nonneg hs0.le)
      _ = _ := by
          rw [lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofNat_ne_top),
            lintegral_add_right _ measurable_const, setLIntegral_const]
  exact hshift.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hs0.le ENNReal.ofNat_ne_top)
    (ENNReal.add_lt_top.mpr ⟨hsum_c, ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hs0.le ENNReal.ofReal_ne_top) hcap_bdd.measure_lt_top⟩))

/-- For `2 ≤ n`, `1 < α`, and `1 ≤ s`, if `(α - 1) * (s - n + 1) < n`, then `cuspDomain n α` is
$L^s$-averaging. -/
theorem isLsAveraging_cuspDomain_of_lt {n : ℕ} (hn : 2 ≤ n) {α s : ℝ} (hα : 1 < α) (hs : 1 ≤ s)
    (hcond : (α - 1) * (s - n + 1) < n) :
    IsLsAveraging (volume : Measure (EuclideanSpace ℝ (Fin n))) (cuspDomain n α) s := by
  have hn1 : 1 ≤ n := by omega
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
  have hopen := isOpen_cuspDomain n α
  have hconn := isConnected_cuspDomain hn1 hα0
  have hbdd := isBounded_cuspDomain (n := n) hα0
  have hcompl := cuspDomain_compl_nonempty n α
  have hzb := cuspBasepoint_mem_cuspDomain hn1 α
  rw [isLsAveraging_iff_lintegral_quasihyperbolicDist_lt_top_haar volume hs hopen hconn hbdd
    hcompl hzb]
  let Z_axis : Set (EuclideanSpace ℝ (Fin n)) := {z | cuspCylRadius z = 0}
  have hZ_null : (volume : Measure (EuclideanSpace ℝ (Fin n))) Z_axis = 0 := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
    have hk : 1 ≤ k := by omega
    have : Nontrivial (EuclideanSpace ℝ (Fin k)) := ⟨⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun h ↦ by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin k) ↦ v ⟨0, hk⟩) h; norm_num at h0⟩⟩
    have hpre : splitFirstEquiv k ⁻¹' Z_axis =
        (univ : Set ℝ) ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin k))) := by
      ext ⟨x, y⟩; simp [Z_axis, norm_eq_zero]
    rw [← (measurePreserving_splitFirstEquiv k).measure_preimage_emb
      (splitFirstEquiv k).measurableEmbedding, hpre]
    change (volume.prod volume) ((univ : Set ℝ) ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin k)))) = 0
    rw [Measure.prod_prod]
    have hsing : (volume : Measure (EuclideanSpace ℝ (Fin k))) {0} = 0 := by
      have : ({0} : Set (EuclideanSpace ℝ (Fin k))) = closedBall 0 0 := by simp
      rw [this, Measure.addHaar_closedBall volume 0 le_rfl, finrank_euclideanSpace_fin,
        zero_pow (by omega), ENNReal.ofReal_zero, zero_mul]
    rw [hsing, mul_zero]
  have hcov : cuspDomain n α ⊆
      cuspCap n α ∪ Z_axis ∪ ⋃ p : ℕ × ℕ, cuspCell n α (p.1 + 1) (p.2 + 1) := by
    intro z hz
    by_cases hcap : 1 / 4 < z ⟨0, hn1⟩
    · exact Or.inl (Or.inl ((mem_cuspCap_of_pos hn1).mpr ⟨hz, hcap⟩))
    by_cases hax : cuspCylRadius z = 0
    · exact Or.inl (Or.inr hax)
    push Not at hcap
    obtain ⟨hx0, _, hrz⟩ := (mem_cuspDomain_of_pos hn1).mp hz
    have hgap_pos : 0 < 1 - cuspCylRadius z / z ⟨0, hn1⟩ ^ α :=
      sub_pos.mpr ((div_lt_one (Real.rpow_pos_of_pos hx0 α)).mpr hrz)
    have htend_r : Tendsto (fun d : ℕ ↦ (2 : ℝ)⁻¹ ^ d) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hex_ℓ : ∃ d : ℕ, (2 : ℝ)⁻¹ ^ d ≤ 1 - cuspCylRadius z / z ⟨0, hn1⟩ ^ α :=
      ((htend_r.eventually (gt_mem_nhds hgap_pos)).mono fun _ h ↦ h.le).exists
    classical
    set d := Nat.find hex_ℓ
    have hd_spec : (2 : ℝ)⁻¹ ^ d ≤ 1 - cuspCylRadius z / z ⟨0, hn1⟩ ^ α := Nat.find_spec hex_ℓ
    have hd_pos : 1 ≤ d := by
      by_contra h0; have hd0 : d = 0 := by omega
      rw [hd0, pow_zero] at hd_spec
      have hdiv_pos : 0 < cuspCylRadius z / z ⟨0, hn1⟩ ^ α :=
        div_pos (lt_of_le_of_ne (cuspCylRadius_nonneg z) (Ne.symm hax))
          (Real.rpow_pos_of_pos hx0 α)
      linarith
    have hr_lo : (1 - 1 / (2 : ℝ) ^ (d - 1)) * z ⟨0, hn1⟩ ^ α ≤ cuspCylRadius z := by
      have hlt : 1 - cuspCylRadius z / z ⟨0, hn1⟩ ^ α < (2 : ℝ)⁻¹ ^ (d - 1) :=
        not_le.mp (Nat.find_min hex_ℓ (Nat.sub_lt (by omega) Nat.one_pos))
      rw [one_div, ← inv_pow]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hx0 α)).mp (by linarith)
    have hr_hi : cuspCylRadius z ≤ (1 - 1 / (2 : ℝ) ^ d) * z ⟨0, hn1⟩ ^ α := by
      rw [one_div, ← inv_pow]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hx0 α)).mp (by linarith)
    have hex_j : ∃ j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) ≤ z ⟨0, hn1⟩ :=
      (((htend_r.comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds hx0)).mono
        fun _ h ↦ h.le).exists
    set j := Nat.find hex_j
    have hj_spec : (2 : ℝ)⁻¹ ^ (j + 1) ≤ z ⟨0, hn1⟩ := Nat.find_spec hex_j
    have hj_pos : 1 ≤ j := by
      by_contra h0; have hj0 : j = 0 := by omega
      rw [hj0, zero_add, pow_one] at hj_spec; linarith
    have hx_lo_j : 1 / (2 : ℝ) ^ (j + 1) ≤ z ⟨0, hn1⟩ := by
      simpa [one_div, inv_pow] using hj_spec
    have hx_hi_j : z ⟨0, hn1⟩ < 1 / (2 : ℝ) ^ j := by
      have hlt : z ⟨0, hn1⟩ < (2 : ℝ)⁻¹ ^ (j - 1 + 1) :=
        not_le.mp (Nat.find_min hex_j (Nat.sub_lt (by omega) Nat.one_pos))
      rw [Nat.sub_add_cancel hj_pos, inv_pow, ← one_div] at hlt; exact hlt
    let m : ℕ := Nat.floor (z ⟨0, hn1⟩ * (2 : ℝ) ^ (j + d))
    have hm_ge_pow : 2 ^ (d - 1) ≤ m := by
      refine Nat.le_floor ?_
      rw [Nat.cast_pow, Nat.cast_ofNat, show j + d = (j + 1) + (d - 1) by omega, pow_add]
      have h1 := mul_le_mul_of_nonneg_right hx_lo_j
        (by positivity : (0 : ℝ) ≤ 2 ^ (j + 1) * 2 ^ (d - 1))
      calc (2 : ℝ) ^ (d - 1)
        _ = 1 / (2 : ℝ) ^ (j + 1) * ((2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (d - 1)) := by field_simp
        _ ≤ _ := h1
    have hm_lt_pow : m < 2 ^ d := by
      have hfloor : (m : ℝ) ≤ z ⟨0, hn1⟩ * (2 : ℝ) ^ (j + d) := Nat.floor_le (by positivity)
      have hlt : z ⟨0, hn1⟩ * (2 : ℝ) ^ (j + d) < (2 : ℝ) ^ d := by
        rw [pow_add]
        calc z ⟨0, hn1⟩ * ((2 : ℝ) ^ j * (2 : ℝ) ^ d)
          _ < (1 / (2 : ℝ) ^ j) * ((2 : ℝ) ^ j * (2 : ℝ) ^ d) :=
              mul_lt_mul_of_pos_right hx_hi_j (by positivity)
          _ = (2 : ℝ) ^ d := by field_simp
      exact_mod_cast hfloor.trans_lt hlt
    have hm_pos : 1 ≤ m := le_trans (Nat.one_le_pow _ _ two_pos) hm_ge_pow
    have hlayer_eq : cuspLayer m = d := by
      rw [cuspLayer_def, show d = (d - 1) + 1 by omega]
      congr 1; rw [Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩), Nat.sub_add_cancel hd_pos]
      exact ⟨hm_ge_pow, hm_lt_pow⟩
    refine Or.inr (mem_iUnion.mpr ⟨(j - 1, m - 1), ?_⟩)
    rw [Nat.sub_add_cancel hj_pos, Nat.sub_add_cancel hm_pos, mem_cuspCell_of_pos hn1, hlayer_eq]
    exact ⟨(div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity)),
      (le_div_iff₀ (by positivity)).mpr (Nat.lt_floor_add_one _).le, hr_lo, hr_hi⟩
  have hcap_int : ∫⁻ z in cuspCap n α,
      ENNReal.ofReal
        (quasihyperbolicDist (cuspDomain n α) z (cuspBasepoint n)) ^ s ∂volume < ⊤ := by
    have hcap_conn : IsConnected (cuspCap n α) := by
      obtain ⟨_, _, hray⟩ := ray_boundaryDist_cuspCap hn1 hα.le
      have hstar : StarConvex ℝ (cuspStarCenter n α) (cuspCap n α) := fun z hz a b ha hb hab ↦ by
        rw [show a = 1 - b by linarith]; exact (hray z hz b ⟨hb, by linarith⟩).1
      exact (hstar.isPathConnected (cuspStarCenter_mem_cuspCap hn1 α)).isConnected
    refine (setLIntegral_mono_ae' (isOpen_cuspCap n α).measurableSet
        (.of_forall fun z hz ↦ ?_)).trans_lt
      (lintegral_quasihyperbolicDist_cuspCap_lt_top hn1 hα.le hs)
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (quasihyperbolicDist_mono_of_subset_of_isConnected (isOpen_cuspCap n α) hcap_conn hopen
        hcompl inter_subset_left hz (cuspBasepoint_mem_cuspCap hn1 α))) hs0.le
  obtain ⟨Ck, hCk, hk_cell⟩ := quasihyperbolicDist_cuspCell_le hα
  obtain ⟨Cv, hCv, hv_cell⟩ := volume_cuspCell_le hn hα0
  let q_j : ℝ := (2 : ℝ) ^ ((α - 1) * s - (α * (n - 1 : ℝ) + 1))
  have hqj_pos : 0 < q_j := Real.rpow_pos_of_pos two_pos _
  have hqj_lt1 : q_j < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith)
  have hcell_int : ∀ j m : ℕ,
      ∫⁻ z in cuspCell n α (j + 1) (m + 1),
        ENNReal.ofReal (quasihyperbolicDist (cuspDomain n α) z (cuspBasepoint n)) ^ s ∂volume ≤
      ENNReal.ofReal (Ck ^ s * Cv) * ENNReal.ofReal (q_j ^ (j + 1)) *
        ENNReal.ofReal
          ((1 + (cuspLayer (m + 1) : ℝ)) ^ s / (2 : ℝ) ^ (2 * cuspLayer (m + 1))) := by
    intro j m; set ℓ : ℕ := cuspLayer (m + 1)
    have hpt : ∀ z ∈ cuspCell n α (j + 1) (m + 1),
        ENNReal.ofReal (quasihyperbolicDist (cuspDomain n α) z (cuspBasepoint n)) ^ s ≤
          ENNReal.ofReal ((Ck * (1 + (ℓ : ℝ)) * (2 : ℝ) ^ ((α - 1) * ((j + 1 : ℕ) : ℝ))) ^ s) :=
      fun z hz ↦ by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0.le]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
          (hk_cell (Nat.succ_pos j) (Nat.succ_pos m) z hz)) hs0.le
    calc ∫⁻ z in cuspCell n α (j + 1) (m + 1),
          ENNReal.ofReal (quasihyperbolicDist (cuspDomain n α) z (cuspBasepoint n)) ^ s ∂volume
      _ ≤ ENNReal.ofReal ((Ck * (1 + (ℓ : ℝ)) * (2 : ℝ) ^ ((α - 1) * ((j + 1 : ℕ) : ℝ))) ^ s) *
            volume (cuspCell n α (j + 1) (m + 1)) :=
          (setLIntegral_mono measurable_const hpt).trans_eq (setLIntegral_const _ _)
      _ ≤ ENNReal.ofReal ((Ck * (1 + (ℓ : ℝ)) * (2 : ℝ) ^ ((α - 1) * ((j + 1 : ℕ) : ℝ))) ^ s) *
            ENNReal.ofReal (Cv / (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (α * (n - 1 : ℝ) + 1) +
              2 * (ℓ : ℝ))) :=
          mul_le_mul_right (hv_cell (j + 1) (m + 1)) _
      _ = ENNReal.ofReal (Ck ^ s * Cv) * ENNReal.ofReal (q_j ^ (j + 1)) *
            ENNReal.ofReal ((1 + (ℓ : ℝ)) ^ s / (2 : ℝ) ^ (2 * ℓ)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hCk.le (by positivity),
            ← Real.rpow_mul two_pos.le, Real.rpow_add two_pos,
            show (2 : ℝ) ^ (2 * (ℓ : ℝ)) = (2 : ℝ) ^ (2 * ℓ) by
              rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]]
          have hq_pow : q_j ^ (j + 1) = (2 : ℝ) ^ ((α - 1) * ((j + 1 : ℕ) : ℝ) * s) /
              (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (α * (n - 1 : ℝ) + 1)) := by
            dsimp [q_j]; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
              ← Real.rpow_sub two_pos]; congr 1; ring
          rw [hq_pow]; ring
  have hsum_m : (∑' m : ℕ, ENNReal.ofReal
      ((1 + (cuspLayer (m + 1) : ℝ)) ^ s / (2 : ℝ) ^ (2 * cuspLayer (m + 1)))) < ⊤ := by
    rw [← tsum_fiberwise _ (fun m : ℕ ↦ Nat.log 2 (m + 1))]
    have hfib : ∀ d : ℕ, (∑' b : (fun m : ℕ ↦ Nat.log 2 (m + 1)) ⁻¹' {d},
        ENNReal.ofReal ((1 + (cuspLayer (b.1 + 1) : ℝ)) ^ s /
          (2 : ℝ) ^ (2 * cuspLayer (b.1 + 1)))) ≤
        ENNReal.ofReal (((d + 2 : ℝ) ^ s) * (2 : ℝ)⁻¹ ^ d) := fun d ↦ by
      let F : Finset ℕ := Finset.Ico (2 ^ d - 1) (2 ^ (d + 1) - 1)
      have hsub : ((fun m : ℕ ↦ Nat.log 2 (m + 1)) ⁻¹' {d}) ⊆ (F : Set ℕ) := fun m hm ↦ by
        have hiff := (Nat.log_eq_iff (Or.inr ⟨one_lt_two, Nat.succ_ne_zero m⟩)).mp hm
        rw [Finset.mem_coe, Finset.mem_Ico]; omega
      have hval : ∀ b : (fun m : ℕ ↦ Nat.log 2 (m + 1)) ⁻¹' {d},
          ENNReal.ofReal ((1 + (cuspLayer (b.1 + 1) : ℝ)) ^ s /
            (2 : ℝ) ^ (2 * cuspLayer (b.1 + 1))) =
          ENNReal.ofReal (((d + 2 : ℝ) ^ s) / (2 : ℝ) ^ (2 * (d + 1))) := fun b ↦ by
        have hl : cuspLayer (b.1 + 1) = d + 1 := by
          rw [cuspLayer_def, show Nat.log 2 (b.1 + 1) = d from b.2]
        rw [hl, show (1 : ℝ) + ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 2 by push_cast; ring]
      have hcard : F.card ≤ 2 ^ d := by
        dsimp [F]; rw [Nat.card_Ico]; have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ two_pos
        rw [pow_succ]; omega
      have hfin : ((fun m : ℕ ↦ Nat.log 2 (m + 1)) ⁻¹' {d}).Finite := F.finite_toSet.subset hsub
      let _ : Fintype ((fun m : ℕ ↦ Nat.log 2 (m + 1)) ⁻¹' {d}) := hfin.fintype
      rw [tsum_fintype]
      have hcard_le : Fintype.card ((fun m : ℕ ↦ Nat.log 2 (m + 1)) ⁻¹' {d}) ≤ F.card := by
        simpa only [Fintype.card_coe] using Fintype.card_le_of_injective
          (fun b : (fun m : ℕ ↦ Nat.log 2 (m + 1)) ⁻¹' {d} ↦ (⟨b.1, hsub b.2⟩ : F))
          (fun a b h ↦ Subtype.ext (congr_arg (Subtype.val : F → ℕ) h))
      calc ∑ b : (fun m : ℕ ↦ Nat.log 2 (m + 1)) ⁻¹' {d}, _
        _ = (Fintype.card ((fun m : ℕ ↦ Nat.log 2 (m + 1)) ⁻¹' {d}) : ℝ≥0∞) *
              ENNReal.ofReal (((d + 2 : ℝ) ^ s) / (2 : ℝ) ^ (2 * (d + 1))) := by simp [hval]
        _ ≤ (F.card : ℝ≥0∞) * ENNReal.ofReal (((d + 2 : ℝ) ^ s) / (2 : ℝ) ^ (2 * (d + 1))) := by
            gcongr
        _ ≤ ((2 ^ d : ℕ) : ℝ≥0∞) *
              ENNReal.ofReal (((d + 2 : ℝ) ^ s) / (2 : ℝ) ^ (2 * (d + 1))) := by
            gcongr
        _ ≤ ENNReal.ofReal (((d + 2 : ℝ) ^ s) * (2 : ℝ)⁻¹ ^ d) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Nat.cast_pow, Nat.cast_ofNat, inv_pow, show 2 * (d + 1) = d + d + 2 by omega,
              pow_add, pow_add]
            have h1 : (2 : ℝ) ^ d *
                ((d + 2 : ℝ) ^ s / ((2 : ℝ) ^ d * (2 : ℝ) ^ d * (2 : ℝ) ^ 2)) =
                ((d + 2 : ℝ) ^ s * ((2 : ℝ) ^ d)⁻¹) / 4 := by
              rw [show (2 : ℝ) ^ 2 = 4 by norm_num]; field_simp
            rw [h1]; linarith [show 0 ≤ (d + 2 : ℝ) ^ s * ((2 : ℝ) ^ d)⁻¹ by positivity]
    have hsumm_d : Summable (fun d : ℕ ↦ ((d + 2 : ℝ) ^ s) * (2 : ℝ)⁻¹ ^ d) := by
      have h := ((summable_nat_add_iff 1).mpr
        (summable_nat_add_one_rpow_mul_pow (α := s) (q := (2 : ℝ)⁻¹) (by norm_num)
          (by norm_num))).mul_right 2
      exact h.congr fun d ↦ by
        rw [Nat.cast_add, Nat.cast_one, pow_succ, mul_assoc, mul_assoc,
          inv_mul_cancel₀ two_ne_zero, mul_one, add_assoc, one_add_one_eq_two]
    exact (tsum_le_tsum hfib).trans_lt (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm_d]
      exact ENNReal.ofReal_lt_top)
  have hsum_j : (∑' j : ℕ, ENNReal.ofReal (q_j ^ (j + 1))) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hqj_pos.le hqj_lt1))]
    exact ENNReal.ofReal_lt_top
  have hcells_lt : (∑' p : ℕ × ℕ, ∫⁻ z in cuspCell n α (p.1 + 1) (p.2 + 1),
      ENNReal.ofReal
        (quasihyperbolicDist (cuspDomain n α) z (cuspBasepoint n)) ^ s ∂volume) < ⊤ := by
    rw [tsum_prod']
    calc ∑' j : ℕ, ∑' m : ℕ, ∫⁻ z in cuspCell n α (j + 1) (m + 1),
          ENNReal.ofReal (quasihyperbolicDist (cuspDomain n α) z (cuspBasepoint n)) ^ s ∂volume
      _ ≤ ∑' j : ℕ, ∑' m : ℕ, (ENNReal.ofReal (Ck ^ s * Cv) * ENNReal.ofReal (q_j ^ (j + 1)) *
            ENNReal.ofReal ((1 + (cuspLayer (m + 1) : ℝ)) ^ s /
              (2 : ℝ) ^ (2 * cuspLayer (m + 1)))) :=
          tsum_le_tsum fun j ↦ tsum_le_tsum fun m ↦ hcell_int j m
      _ = ENNReal.ofReal (Ck ^ s * Cv) * (∑' j : ℕ, ENNReal.ofReal (q_j ^ (j + 1))) *
            (∑' m : ℕ, ENNReal.ofReal ((1 + (cuspLayer (m + 1) : ℝ)) ^ s /
              (2 : ℝ) ^ (2 * cuspLayer (m + 1)))) := by
          simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsum_j) hsum_m
  calc ∫⁻ z in cuspDomain n α,
        ENNReal.ofReal (quasihyperbolicDist (cuspDomain n α) z (cuspBasepoint n)) ^ s ∂volume
    _ ≤ ∫⁻ z in cuspCap n α ∪ Z_axis ∪ ⋃ p : ℕ × ℕ, cuspCell n α (p.1 + 1) (p.2 + 1),
          ENNReal.ofReal (quasihyperbolicDist (cuspDomain n α) z (cuspBasepoint n)) ^ s ∂volume :=
        lintegral_mono_set hcov
    _ ≤ (∫⁻ z in cuspCap n α,
          ENNReal.ofReal (quasihyperbolicDist (cuspDomain n α) z (cuspBasepoint n)) ^ s ∂volume) +
        (∫⁻ z in Z_axis,
          ENNReal.ofReal (quasihyperbolicDist (cuspDomain n α) z (cuspBasepoint n)) ^ s ∂volume) +
        (∑' p : ℕ × ℕ, ∫⁻ z in cuspCell n α (p.1 + 1) (p.2 + 1),
          ENNReal.ofReal
            (quasihyperbolicDist (cuspDomain n α) z (cuspBasepoint n)) ^ s ∂volume) :=
        (lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _)
          (lintegral_iUnion_le _ _))
    _ < ⊤ := by
        rw [setLIntegral_measure_zero Z_axis _ hZ_null, add_zero]
        exact ENNReal.add_lt_top.mpr ⟨hcap_int, hcells_lt⟩

/-- For `2 ≤ n`, `0 ≤ α`, and `1 ≤ s`, the cusp domain `cuspDomain n α` is $L^s$-averaging if and
only if `(α - 1) * (s - n + 1) < n`. -/
theorem isLsAveraging_cuspDomain_iff {n : ℕ} (hn : 2 ≤ n) {α s : ℝ} (hα : 0 ≤ α) (hs : 1 ≤ s) :
    IsLsAveraging (volume : Measure (EuclideanSpace ℝ (Fin n))) (cuspDomain n α) s ↔
      (α - 1) * (s - n + 1) < n := by
  rcases le_or_gt α 1 with hα1 | hα1
  · refine ⟨fun _ ↦ ?_, fun _ ↦ isLsAveraging_cuspDomain_of_le_one (by omega) hα hα1 hs⟩
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    by_cases hsn : (n : ℝ) ≤ s + 1
    · have : (α - 1) * (s - n + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      linarith
    · have : (α - 1) * (s - n + 1) ≤ (1 - α) * (n - 2 : ℝ) := by nlinarith
      nlinarith
  · exact ⟨fun havg ↦ lt_of_not_ge fun hge ↦
        not_isLsAveraging_cuspDomain_of_ge hn hα1 hs hge havg,
      isLsAveraging_cuspDomain_of_lt hn hα1 hs⟩

end CapAndSufficiency

end Papers.arxiv_2207_08039

end
