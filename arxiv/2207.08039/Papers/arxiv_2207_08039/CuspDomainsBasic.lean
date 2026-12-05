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

public import PaperLib.Analysis.GromovHyperbolicDomains.UniformDomains
public import Papers.arxiv_2207_08039.EssentialTubesCore

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Cusp Domains: Geometry, Poincaré Property, Small-Exponent Case, and Tube Lower Bounds

Formalization of the basic geometry, star-convexity, Poincaré property, small-exponent convexity,
and essential-tube necessity argument for cusp domains $\Omega_\alpha$ in Section 5 of Ding,
Helliwell, Pandya, and Yae (*Further Study on Domains and
Quasihyperbolic Distances*, `arXiv:2207.08039v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_08039.cuspCylRadius`, `Papers.arxiv_2207_08039.cuspDomain`,
  `Papers.arxiv_2207_08039.cuspStarCenter`, `Papers.arxiv_2207_08039.starConvex_cuspDomain`,
  `Papers.arxiv_2207_08039.isPoincareDomain_cuspDomain`: cylindrical transverse radius, cusp
  domain $\Omega_\alpha$, star-convexity, and $p$-Poincaré property ($1 \le p < \infty$).
* `Papers.arxiv_2207_08039.convex_cuspDomain`,
  `Papers.arxiv_2207_08039.isJohnDomain_cuspDomain`,
  `Papers.arxiv_2207_08039.isLsAveraging_cuspDomain_of_le_one`: convexity, John property, and
  $L^s$-averaging property when $0 \le \alpha \le 1$.
* `Papers.arxiv_2207_08039.not_isLsAveraging_cuspDomain_of_ge`: necessity of
  $(\alpha - 1)(s - n + 1) < n$ when $\alpha > 1$ via pairwise-disjoint essential tubes.
* `Papers.arxiv_2207_08039.cuspDomain_fin_two_eq_iInter_john`: planar cusp domain $\Omega_\alpha$
  ($n = 2$, $\alpha \ge 0$) expressed as a finite intersection of John domains.

## Source correspondence

* Section 5 (, `domains.tex` lines 458–490 and
  748): `cuspDomain`, `isJohnDomain_cuspDomain`, `isLsAveraging_cuspDomain_of_le_one`,
  `not_isLsAveraging_cuspDomain_of_ge` (necessity half of Theorem ),
  `cuspDomain_fin_two_eq_iInter_john` (Comment 1), `isPoincareDomain_cuspDomain` (Comment 2).

## Formalization Notes

* In the necessity proof of Theorem  (`domains.tex` lines 478–490), consecutive
  intervals $[a_j, a_{j-1}] = [2^{-j}, 2^{-(j-1)}]$ ($j \ge 3$, line 481) share endpoints at
  $x_1 = 2^{-j}$, and line 479 writes $c = (a/b)^{\alpha n}$ whereas the $(n - 1)$-dimensional
  cross-sectional volume ratio at $x_1 = a$ vs. tube radius $r = b^\alpha$ is
  $(a^\alpha / b^\alpha)^{n-1} = (a/b)^{\alpha(n-1)}$; `not_isLsAveraging_cuspDomain_of_ge` uses
  pairwise-disjoint even-indexed intervals $[2^{-(2k+4)}, 2^{-(2k+3)}]$ with constant
  $(1/2)^{\alpha(n-1)}$, yielding the exact same divergence threshold
  $(\alpha - 1)(s - n + 1) \ge n$.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set TauCeti Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2207_08039

/-! ### 1. Cusp Domains, Cylindrical Radius, and Star-Convexity -/

section CuspBasicDefs

/-- Cylindrical transverse radius $\sqrt{\sum_{i \neq 0} z_i^2}$ in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def cuspCylRadius {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  √(∑ i : Fin n, if i.1 = 0 then 0 else z i ^ 2)

theorem cuspCylRadius_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    cuspCylRadius z = √(∑ i : Fin n, if i.1 = 0 then 0 else z i ^ 2) := rfl
theorem cuspCylRadius_nonneg {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : 0 ≤ cuspCylRadius z :=
  Real.sqrt_nonneg _
theorem cuspCylRadius_sq {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    cuspCylRadius z ^ 2 = ∑ i : Fin n, if i.1 = 0 then 0 else z i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)

theorem cuspCylRadius_eq_norm_splitFirstLIE {m : ℕ} (z : EuclideanSpace ℝ (Fin (m + 1))) :
    cuspCylRadius z = ‖((splitFirstLIE m).symm z).snd‖ := by
  rw [cuspCylRadius_def, EuclideanSpace.norm_eq, Fin.sum_univ_succ]; simp [splitFirstLIE_symm_snd]

@[simp, grind =] theorem cuspCylRadius_splitFirstEquiv {m : ℕ} (x : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : cuspCylRadius (splitFirstEquiv m (x, y)) = ‖y‖ := by
  rw [cuspCylRadius_def, EuclideanSpace.norm_eq, Fin.sum_univ_succ]; simp

@[simp, grind =] theorem cuspCylRadius_fin_two (z : EuclideanSpace ℝ (Fin 2)) :
    cuspCylRadius z = |z 1| := by
  rw [cuspCylRadius_def, Fin.sum_univ_two]; simp [Real.sqrt_sq_eq_abs]

theorem cuspCylRadius_le_norm {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : cuspCylRadius z ≤ ‖z‖ := by
  rw [cuspCylRadius_def, EuclideanSpace.norm_eq]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ by
    split_ifs <;> simp [sq_nonneg, Real.norm_eq_abs, sq_abs])

theorem norm_sq_eq_sq_add_cuspCylRadius_sq {n : ℕ} (hn : 1 ≤ n) (z : EuclideanSpace ℝ (Fin n)) :
    ‖z‖ ^ 2 = z ⟨0, hn⟩ ^ 2 + cuspCylRadius z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, cuspCylRadius_sq]
  have h0 : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.add_sum_erase Finset.univ _ h0, ← Finset.add_sum_erase Finset.univ _ h0]
  simp only [Real.norm_eq_abs, sq_abs, ↓reduceIte, zero_add]
  exact congr_arg _ (Finset.sum_congr rfl fun i hi ↦
    (ite_eq_right_iff.mpr fun h0' ↦ absurd (Fin.ext h0') (Finset.mem_erase.mp hi).1).symm)

theorem cuspCylRadius_smul {n : ℕ} (c : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    cuspCylRadius (c • z) = |c| * cuspCylRadius z := by
  rw [cuspCylRadius_def, cuspCylRadius_def, ← Real.sqrt_sq_eq_abs c,
    ← Real.sqrt_mul (sq_nonneg c), Finset.mul_sum]
  exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp [mul_pow])

theorem cuspCylRadius_add_le {n : ℕ} (w z : EuclideanSpace ℝ (Fin n)) :
    cuspCylRadius (w + z) ≤ cuspCylRadius w + cuspCylRadius z := by
  cases n with
  | zero => simp [cuspCylRadius]
  | succ m =>
    rw [cuspCylRadius_eq_norm_splitFirstLIE, cuspCylRadius_eq_norm_splitFirstLIE,
      cuspCylRadius_eq_norm_splitFirstLIE]
    exact (show ((splitFirstLIE m).symm (w + z)).snd =
      ((splitFirstLIE m).symm w).snd + ((splitFirstLIE m).symm z).snd by ext j; simp) ▸
        norm_add_le _ _

theorem abs_cuspCylRadius_sub_le {n : ℕ} (w z : EuclideanSpace ℝ (Fin n)) :
    |cuspCylRadius w - cuspCylRadius z| ≤ dist w z := by
  have h1 := cuspCylRadius_add_le (w - z) z; rw [sub_add_cancel] at h1
  have h2 := cuspCylRadius_add_le (z - w) w
  rw [sub_add_cancel, show z - w = (-1 : ℝ) • (w - z) by module, cuspCylRadius_smul] at h2
  norm_num at h2
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans
    ((cuspCylRadius_le_norm (w - z)).trans_eq (dist_eq_norm w z).symm)

@[continuity, fun_prop] theorem continuous_cuspCylRadius (n : ℕ) :
    Continuous (cuspCylRadius (n := n)) :=
  Metric.continuous_iff.mpr fun z ε hε ↦
    ⟨ε, hε, fun w hw ↦ by rw [Real.dist_eq]; exact (abs_cuspCylRadius_sub_le w z).trans_lt hw⟩

theorem cuspCylRadius_eq_zero_of_forall {n : ℕ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : ∀ i : Fin n, i.1 ≠ 0 → z i = 0) : cuspCylRadius z = 0 := by
  rw [cuspCylRadius_def, show (∑ i : Fin n, if i.1 = 0 then (0 : ℝ) else z i ^ 2) = 0 from
    Finset.sum_eq_zero fun i _ ↦ by split_ifs with h <;> simp [hz i, *], Real.sqrt_zero]

theorem cuspCylRadius_affine_zero {n : ℕ} {c z : EuclideanSpace ℝ (Fin n)}
    (hc : cuspCylRadius c = 0) {a b : ℝ} (hb : 0 ≤ b) :
    cuspCylRadius (a • c + b • z) = b * cuspCylRadius z := by
  refine le_antisymm ((cuspCylRadius_add_le _ _).trans ?_) ?_
  · rw [cuspCylRadius_smul, cuspCylRadius_smul, hc, mul_zero, zero_add, abs_of_nonneg hb]
  · have h := cuspCylRadius_add_le (a • c + b • z) (-(a • c))
    rw [show a • c + b • z + -(a • c) = b • z by module, cuspCylRadius_smul, ← neg_smul,
      cuspCylRadius_smul, hc, mul_zero, add_zero, abs_of_nonneg hb] at h; exact h

/-- The cusp domain $\Omega_\alpha = \{z \in \mathbb{R}^n : 0 < z_0 < 1, r(z) < z_0^\alpha\}$. -/
def cuspDomain (n : ℕ) (α : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∃ h : 0 < n, z ⟨0, h⟩ ∈ Ioo (0 : ℝ) 1 ∧ cuspCylRadius z < z ⟨0, h⟩ ^ α}
theorem cuspDomain_def (n : ℕ) (α : ℝ) :
    cuspDomain n α = {z : EuclideanSpace ℝ (Fin n) |
      ∃ h : 0 < n, z ⟨0, h⟩ ∈ Ioo (0 : ℝ) 1 ∧ cuspCylRadius z < z ⟨0, h⟩ ^ α} := rfl
theorem mem_cuspDomain_of_pos {n : ℕ} (hn : 1 ≤ n) {α : ℝ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ cuspDomain n α ↔ 0 < z ⟨0, hn⟩ ∧ z ⟨0, hn⟩ < 1 ∧ cuspCylRadius z < z ⟨0, hn⟩ ^ α := by
  simp only [cuspDomain, mem_ofPred_eq, mem_Ioo, and_assoc]; exact ⟨fun ⟨_, h⟩ ↦ h, (⟨hn, ·⟩)⟩
@[simp, grind =] theorem mem_cuspDomain {n : ℕ} [NeZero n] {α : ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ cuspDomain n α ↔ 0 < z 0 ∧ z 0 < 1 ∧ cuspCylRadius z < z 0 ^ α :=
  mem_cuspDomain_of_pos (NeZero.pos n)

theorem isOpen_cuspDomain (n : ℕ) (α : ℝ) : IsOpen (cuspDomain n α) := by
  by_cases hn : 1 ≤ n
  · rw [isOpen_iff_mem_nhds]; intro z hz; obtain ⟨h0, h1, hr⟩ := (mem_cuspDomain_of_pos hn).mp hz
    have hcx := PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨0, hn⟩
    filter_upwards [(isOpen_Ioo.preimage hcx).mem_nhds ⟨h0, h1⟩,
      ((continuous_cuspCylRadius n).continuousAt.eventually_lt
        (hcx.continuousAt.rpow_const (Or.inl h0.ne'))) hr] with w hw1 hw2
    exact (mem_cuspDomain_of_pos hn).mpr ⟨hw1.1, hw1.2, hw2⟩
  · exact (by ext z; exact ⟨fun ⟨h, _⟩ ↦ absurd h (by omega), False.elim⟩ :
      cuspDomain n α = ∅) ▸ isOpen_empty

theorem isBounded_cuspDomain {n : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    Bornology.IsBounded (cuspDomain n α) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨2, fun z ⟨hn, hz0, hr⟩ ↦ ?_⟩
  have hr1 : cuspCylRadius z ≤ 1 := hr.le.trans (Real.rpow_le_one hz0.1.le hz0.2.le hα)
  have hsq : ‖z‖ ^ 2 ≤ 2 ^ 2 := by
    rw [norm_sq_eq_sq_add_cuspCylRadius_sq hn]; nlinarith [hz0.1, hz0.2, cuspCylRadius_nonneg z]
  nlinarith [norm_nonneg z]

theorem cuspDomain_compl_nonempty (n : ℕ) (α : ℝ) : (cuspDomain n α)ᶜ.Nonempty :=
  ⟨0, fun ⟨_, hz0, _⟩ ↦ by simp at hz0⟩

/-- Explicit star center `((1 - 1 / (2 * max α 1)), 0, ..., 0)` for `cuspDomain n α`. -/
noncomputable def cuspStarCenter (n : ℕ) (α : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ if i.1 = 0 then 1 - 1 / (2 * max α 1) else 0)

@[simp, grind =] theorem cuspStarCenter_apply (n : ℕ) (α : ℝ) (i : Fin n) :
    cuspStarCenter n α i = if i.1 = 0 then 1 - 1 / (2 * max α 1) else 0 := rfl
@[simp, grind =] theorem cuspCylRadius_cuspStarCenter (n : ℕ) (α : ℝ) :
    cuspCylRadius (cuspStarCenter n α) = 0 :=
  cuspCylRadius_eq_zero_of_forall fun i hi ↦ by simp [hi]

theorem cuspStarCenter_mem_cuspDomain {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    cuspStarCenter n α ∈ cuspDomain n α := by
  rw [mem_cuspDomain_of_pos hn, cuspStarCenter_apply, cuspCylRadius_cuspStarCenter]
  have hm : (1 : ℝ) ≤ max α 1 := le_max_right α 1
  have h1 : 0 < 1 - 1 / (2 * max α 1) :=
    sub_pos.mpr (div_lt_one (by positivity) |>.mpr (by linarith))
  simp only [↓reduceIte]; exact ⟨h1, by linarith [show (0 : ℝ) < 1 / (2 * max α 1) by positivity],
    Real.rpow_pos_of_pos h1 α⟩

/-- Lower bound `t ^ α⁻¹ * x + (1 - t) / (2 * α) ≤ (1 - t) * (1 - 1 / (2 * α)) + t * x`. -/
theorem rpow_inv_mul_add_gap_le {α x t : ℝ} (hα : 1 ≤ α) (hx0 : 0 < x) (hx1 : x ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ^ α⁻¹ * x + (1 - t) / (2 * α) ≤ (1 - t) * (1 - 1 / (2 * α)) + t * x := by
  have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - α⁻¹) (w₂ := α⁻¹)
    (p₁ := 1) (p₂ := t) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hα)) (by positivity)
    zero_le_one ht0 (by ring)
  rw [Real.one_rpow, one_mul] at hgm
  have hmul := mul_le_mul_of_nonneg_right (by linarith : t ^ α⁻¹ ≤ (1 - t) * (1 - α⁻¹) + t) hx0.le
  have hgap : (1 - t) * (1 - α⁻¹) + (1 - t) / (2 * α) = (1 - t) * (1 - 1 / (2 * α)) := by
    have : 0 < α := zero_lt_one.trans_le hα; field_simp; ring
  nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hα))]

/-- `cuspDomain n α` is star-convex about `cuspStarCenter n α` for all `1 ≤ n` and `0 ≤ α`. -/
theorem starConvex_cuspDomain {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 ≤ α) :
    StarConvex ℝ (cuspStarCenter n α) (cuspDomain n α) := by
  intro z hz a b ha hb hab; have ha_eq : a = 1 - b := by linarith
  subst ha_eq; have hb1 : b ≤ 1 := by linarith
  rw [mem_cuspDomain_of_pos hn] at hz ⊢; rcases hz with ⟨hx0, hx1, hr⟩
  set x₀ : ℝ := 1 - 1 / (2 * max α 1)
  have hx₀_mem := (mem_cuspDomain_of_pos hn).mp (cuspStarCenter_mem_cuspDomain hn α)
  simp only [cuspStarCenter_apply, ↓reduceIte] at hx₀_mem
  have hx₀_pos : 0 < x₀ := hx₀_mem.1; have hx₀_lt1 : x₀ < 1 := hx₀_mem.2.1
  rw [show ((1 - b) • cuspStarCenter n α + b • z) ⟨0, hn⟩ = (1 - b) * x₀ + b * z ⟨0, hn⟩ by
    simp [x₀], cuspCylRadius_affine_zero (cuspCylRadius_cuspStarCenter n α) hb]
  rcases hb.eq_or_lt with rfl | hb_pos
  · simpa using ⟨hx₀_pos, hx₀_lt1, Real.rpow_pos_of_pos hx₀_pos α⟩
  refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg ha hx₀_pos.le) (mul_pos hb_pos hx0), by nlinarith,
    (mul_lt_mul_of_pos_left hr hb_pos).trans_le ?_⟩
  rcases le_or_gt α 1 with hα1 | hα1
  · have hconc := (Real.concaveOn_rpow hα hα1).2 hx₀_pos.le hx0.le ha hb (by ring)
    simp only [smul_eq_mul] at hconc
    exact le_trans (by linarith [mul_nonneg ha (Real.rpow_nonneg hx₀_pos.le α)]) hconc
  · have hgap := rpow_inv_mul_add_gap_le hα1.le hx0 hx1.le hb hb1
    have hbase : b ^ α⁻¹ * z ⟨0, hn⟩ ≤ (1 - b) * x₀ + b * z ⟨0, hn⟩ := by
      simp only [x₀, max_eq_left hα1.le]; linarith [div_nonneg ha (by linarith : 0 ≤ 2 * α)]
    have hrpow := Real.rpow_le_rpow (by positivity) hbase hα
    rwa [Real.mul_rpow (Real.rpow_nonneg hb _) hx0.le,
      Real.rpow_inv_rpow hb (one_pos.trans hα1).ne'] at hrpow

theorem cuspDomain_nonempty {n : ℕ} (hn : 1 ≤ n) (α : ℝ) : (cuspDomain n α).Nonempty :=
  ⟨cuspStarCenter n α, cuspStarCenter_mem_cuspDomain hn α⟩

theorem isConnected_cuspDomain {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 ≤ α) :
    IsConnected (cuspDomain n α) :=
  ((starConvex_cuspDomain hn hα).isPathConnected (cuspStarCenter_mem_cuspDomain hn α)).isConnected

/-- For all `1 ≤ n`, `α ≥ 0`, and `1 ≤ p < ∞`, `cuspDomain n α` is a $p$-Poincaré domain. -/
theorem isPoincareDomain_cuspDomain {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 ≤ α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    IsPoincareDomain (volume : Measure (EuclideanSpace ℝ (Fin n)))
      ⟨cuspDomain n α, isOpen_cuspDomain n α⟩ p :=
  isPoincareDomain_of_starConvex (isBounded_cuspDomain hα)
    (cuspStarCenter_mem_cuspDomain hn α) (starConvex_cuspDomain hn hα) hp

end CuspBasicDefs

/-! ### 2. Linear-Cone Ray Helper and the Case `0 ≤ α ≤ 1` -/

section SmallExponent

/-- If straight rays from `x₀ ∈ Ω` stay in `Ω`, have Euclidean length `≤ R`, and satisfy
`(1 - t) * δ₀ ≤ boundaryDist Ω ((1 - t) • x₀ + t • x)`, then `Ω` is a John domain around `x₀`. -/
theorem isJohnDomainWithCenter_of_ray_boundaryDist {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set E} {x₀ : E} (hx₀ : x₀ ∈ Ω) {R δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hdist : ∀ x ∈ Ω, dist x₀ x ≤ R)
    (hseg : ∀ x ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x₀ + t • x ∈ Ω ∧
      (1 - t) * δ₀ ≤ boundaryDist Ω ((1 - t) • x₀ + t • x)) :
    IsJohnDomainWithCenter Ω x₀ (max 1 (R / δ₀)) := by
  let A : ℝ := max 1 (R / δ₀)
  refine isJohnDomainWithCenter_iff.mpr ⟨le_max_left 1 _, hx₀, fun x hx ↦ ?_⟩
  let γ : ℝ → E := AffineMap.lineMap x₀ x; have hgs := isGeodesicSegment_lineMap x₀ x
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ht ↦ by
    simpa [γ, AffineMap.lineMap_apply_module] using (hseg x hx t ht).1
  refine ⟨γ, isJohnCurve_iff.mpr ⟨le_max_left 1 _, hgs.isCurveJoining, hmem, fun t ht ↦ ?_⟩⟩
  rw [hgs.eVariationOn_eq_edist ht (right_mem_Icc.mpr zero_le_one) ht.2, hgs.target, edist_dist,
    hgs.dist_apply_target ht]
  have hbd : (1 - t) * δ₀ ≤ boundaryDist Ω (γ t) := by
    simpa [γ, AffineMap.lineMap_apply_module] using (hseg x hx t ht).2
  exact ENNReal.ofReal_le_ofReal (calc (1 - t) * dist x₀ x
    _ ≤ (1 - t) * R := mul_le_mul_of_nonneg_left (hdist x hx) (sub_nonneg.mpr ht.2)
    _ = (R / δ₀) * ((1 - t) * δ₀) := by field_simp [hδ₀.ne']
    _ ≤ A * ((1 - t) * δ₀) :=
        mul_le_mul_of_nonneg_right (le_max_right 1 _) (mul_nonneg (sub_nonneg.mpr ht.2) hδ₀.le)
    _ ≤ A * boundaryDist Ω (γ t) :=
        mul_le_mul_of_nonneg_left hbd (zero_le_one.trans (le_max_left 1 _)))

private lemma isJohnDomainWithCenter_of_convex_subset_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩc : Ωᶜ.Nonempty) {x₀ : E} (hx₀ : x₀ ∈ Ω) {R : ℝ} (hΩR : Ω ⊆ ball x₀ R) :
    IsJohnDomainWithCenter Ω x₀ (max 1 (R / boundaryDist Ω x₀)) :=
  isJohnDomainWithCenter_of_ray_boundaryDist hx₀ (boundaryDist_pos_of_isOpen hΩ_open hΩc hx₀)
    (fun x hx ↦ by rw [dist_comm]; exact (mem_ball.mp (hΩR hx)).le) fun x hx t ht ↦
      ⟨hΩ_conv hx₀ hx (sub_nonneg.mpr ht.2) ht.1 (by ring),
        by linarith [le_boundaryDist_affineCombination_of_convex hΩ_open hΩ_conv hΩc hx₀ hx ht,
          mul_nonneg ht.1 (boundaryDist_nonneg Ω x)]⟩

/-- For `0 ≤ α ≤ 1`, `cuspDomain n α` is convex. -/
theorem convex_cuspDomain (n : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Convex ℝ (cuspDomain n α) := by
  by_cases hn : 1 ≤ n
  · intro x hx y hy a b ha hb hab; rw [mem_cuspDomain_of_pos hn] at hx hy ⊢
    rcases ha.eq_or_lt with rfl | ha_pos; · simpa [show b = 1 by linarith] using hy
    rcases hb.eq_or_lt with rfl | hb_pos; · simpa [show a = 1 by linarith] using hx
    rw [show (a • x + b • y) ⟨0, hn⟩ = a * x ⟨0, hn⟩ + b * y ⟨0, hn⟩ by simp]
    refine ⟨add_pos (mul_pos ha_pos hx.1) (mul_pos hb_pos hy.1),
      by nlinarith [hx.2.1, hy.2.1], ?_⟩
    have hrad : cuspCylRadius (a • x + b • y) ≤ a * cuspCylRadius x + b * cuspCylRadius y :=
      (cuspCylRadius_add_le _ _).trans (by
        rw [cuspCylRadius_smul, cuspCylRadius_smul, abs_of_nonneg ha, abs_of_nonneg hb])
    have hconc := (Real.concaveOn_rpow hα0 hα1).2 hx.1.le hy.1.le ha hb hab
    simp only [smul_eq_mul] at hconc
    exact hrad.trans_lt ((add_lt_add (mul_lt_mul_of_pos_left hx.2.2 ha_pos)
      (mul_lt_mul_of_pos_left hy.2.2 hb_pos)).trans_le hconc)
  · exact (by ext z; exact ⟨fun ⟨h, _⟩ ↦ absurd h (by omega), False.elim⟩ :
      cuspDomain n α = ∅) ▸ convex_empty

/-- For `1 ≤ n` and `0 ≤ α ≤ 1`, `cuspDomain n α` is a John domain. -/
theorem isJohnDomain_cuspDomain {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ A : ℝ, IsJohnDomain (cuspDomain n α) A := by
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp (isBounded_cuspDomain (n := n) hα0)
  have hΩR : cuspDomain n α ⊆ ball (cuspStarCenter n α) (2 * max R₀ 1 + 1) := fun z hz ↦ by
    rw [mem_ball]; linarith [hR₀ z hz, hR₀ _ (cuspStarCenter_mem_cuspDomain hn α),
      dist_le_norm_add_norm z (cuspStarCenter n α), le_max_left R₀ 1, le_max_right R₀ 1]
  exact ⟨_, (isJohnDomainWithCenter_of_convex_subset_ball (isOpen_cuspDomain n α)
    (convex_cuspDomain n hα0 hα1) (cuspDomain_compl_nonempty n α)
    (cuspStarCenter_mem_cuspDomain hn α) hΩR).isJohnDomain⟩

/-- For `1 ≤ n`, `0 ≤ α ≤ 1`, and `1 ≤ s`, `cuspDomain n α` is $L^s$-averaging. -/
theorem isLsAveraging_cuspDomain_of_le_one {n : ℕ} (hn : 1 ≤ n) {α s : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hs : 1 ≤ s) :
    IsLsAveraging (volume : Measure (EuclideanSpace ℝ (Fin n))) (cuspDomain n α) s :=
  isLsAveraging_of_convex volume hs (isOpen_cuspDomain n α) (cuspDomain_nonempty hn α)
    (isBounded_cuspDomain hα0) (cuspDomain_compl_nonempty n α) (convex_cuspDomain n hα0 hα1)

end SmallExponent

/-! ### 3. Necessity for `1 < α` via Disjoint Essential Tubes (`domains.tex:478–490`) -/

section Necessity

private noncomputable def cuspTubeA (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (2 * k + 4)

private lemma cuspTubeA_pos (k : ℕ) : 0 < cuspTubeA k := by dsimp [cuspTubeA]; positivity

private lemma two_mul_cuspTubeA_lt_one (k : ℕ) : 2 * cuspTubeA k < 1 := by
  dsimp [cuspTubeA]; rw [show 2 * k + 4 = (2 * k + 3) + 1 by omega, pow_succ', ← mul_assoc]
  norm_num; exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

private lemma two_mul_cuspTubeA_succ_lt (k : ℕ) : 2 * cuspTubeA (k + 1) < cuspTubeA k := by
  have h := cuspTubeA_pos k
  have heq : 2 * cuspTubeA (k + 1) = (1 / 2 : ℝ) * cuspTubeA k := by
    dsimp [cuspTubeA]; rw [show 2 * (k + 1) + 4 = (2 * k + 4) + 2 by omega, pow_add]; ring
  linarith

private noncomputable def cuspTube (m : ℕ) (α : ℝ) (k : ℕ) : Tube m where
  l := cuspTubeA k
  r := (2 * cuspTubeA k) ^ α
  hl := cuspTubeA_pos k
  hr := Real.rpow_pos_of_pos (by linarith [cuspTubeA_pos k]) α
  origin := splitFirstEquiv m (cuspTubeA k, 0)
  orient := LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin (m + 1)))

private lemma cuspTube_localCoord {m : ℕ} (α : ℝ) (k : ℕ) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    (cuspTube m α k).localCoord z = (z 0 - cuspTubeA k, ((splitFirstLIE m).symm z).snd) := by
  rw [Tube.localCoord_apply]
  change (splitFirstEquiv m).symm (z - splitFirstEquiv m (cuspTubeA k, 0)) = _
  exact Prod.ext (by simp) (by ext j; simp)

private lemma isEssentialTube_cuspTube {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    IsEssentialTube (cuspDomain (m + 1) α) (cuspTube m α k)
      ((cuspTube m α k).toSet ∩ cuspDomain (m + 1) α) ((1 / 2 : ℝ) ^ (α * m)) := by
  let T := cuspTube m α k; let ΩT := T.toSet ∩ cuspDomain (m + 1) α
  let b_k : ℝ := 2 * cuspTubeA k; have ha_pos := cuspTubeA_pos k
  have hb_pos : 0 < b_k := by dsimp [b_k]; positivity
  have hmem : ∀ z : EuclideanSpace ℝ (Fin (m + 1)),
      cuspTubeA k ≤ z 0 → z 0 ≤ b_k → cuspCylRadius z < z 0 ^ α → z ∈ ΩT := fun z hlo hhi hr ↦ by
    have hx_pos : 0 < z 0 := ha_pos.trans_le hlo
    refine ⟨T.mem_toSet.mpr ⟨⟨by rw [cuspTube_localCoord]; dsimp; linarith,
      by rw [cuspTube_localCoord]; dsimp [T, cuspTube, b_k] at *; linarith⟩, ?_⟩,
      mem_cuspDomain.mpr ⟨hx_pos, hhi.trans_lt (two_mul_cuspTubeA_lt_one k), hr⟩⟩
    rw [cuspTube_localCoord, mem_closedBall, dist_zero_right,
      ← cuspCylRadius_eq_norm_splitFirstLIE]
    exact hr.le.trans (Real.rpow_le_rpow hx_pos.le hhi hα)
  have h_center_mem : splitFirstEquiv m (b_k, 0) ∈ ΩT :=
    hmem _ (by simp only [splitFirstEquiv_apply, Fin.cons_zero]; dsimp [b_k]; linarith)
      (by simp only [splitFirstEquiv_apply, Fin.cons_zero, le_refl])
      (by simp [Real.rpow_pos_of_pos hb_pos α])
  have h_star : StarConvex ℝ (splitFirstEquiv m (b_k, 0)) ΩT := by
    intro z hz a b ha hb hab; have ha_eq : a = 1 - b := by linarith
    subst ha_eq; have hzT := T.mem_toSet.mp hz.1; have hzD := mem_cuspDomain.mp hz.2
    rw [cuspTube_localCoord] at hzT; dsimp only [mem_Icc, T, cuspTube] at hzT
    have hpt0 : ((1 - b) • splitFirstEquiv m (b_k, 0) + b • z) 0 = (1 - b) * b_k + b * z 0 := by
      simp
    refine hmem _ (by rw [hpt0]; dsimp [b_k]; nlinarith [hzT.1.1])
      (by rw [hpt0]; dsimp [b_k]; nlinarith [hzT.1.2]) ?_
    rw [hpt0, cuspCylRadius_affine_zero (by simp) hb]
    exact (mul_le_of_le_one_left (cuspCylRadius_nonneg z) (by linarith)).trans_lt
      (hzD.2.2.trans_le (Real.rpow_le_rpow hzD.1.le (by dsimp [b_k]; nlinarith [hzT.1.2]) hα))
  refine isEssentialTube_iff.mpr ⟨Subset.rfl, (h_star.isPathConnected h_center_mem).isConnected,
    fun C hC _ hsub ↦ Subset.antisymm hC hsub, ?_, Real.rpow_pos_of_pos (by norm_num) _,
    fun t ht ↦ ?_⟩
  · rw [Set.disjoint_left]; intro z hz hw
    have hzT := T.mem_toSet.mp hz.1; have hzD := mem_cuspDomain.mp hz.2
    have hwW := T.mem_wall.mp hw; rw [cuspTube_localCoord] at hzT hwW
    dsimp only [mem_Icc, T, cuspTube] at hzT
    have hr_lt : ‖((splitFirstLIE m).symm z).snd‖ < T.r := by
      rw [← cuspCylRadius_eq_norm_splitFirstLIE]
      exact hzD.2.2.trans_le (Real.rpow_le_rpow hzD.1.le (by linarith [hzT.1.2]) hα)
    rw [mem_sphere, dist_zero_right] at hwW; linarith [hwW.2]
  · change t ∈ Icc 0 (cuspTubeA k) at ht
    have hsub_ball : ball (0 : EuclideanSpace ℝ (Fin m)) (cuspTubeA k ^ α) ⊆ T.slice ΩT t :=
      fun y hy ↦ by
        rw [mem_ball_zero_iff] at hy; rw [Tube.mem_slice,
          show T.localCoord.symm (t, y) = splitFirstEquiv m (cuspTubeA k + t, y) by
            rw [Tube.localCoord_symm_apply]; ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;>
              simp [T, cuspTube]]
        exact hmem _ (by simp only [splitFirstEquiv_apply, Fin.cons_zero,
            le_add_iff_nonneg_right, ht.1])
          (by simp only [splitFirstEquiv_apply, Fin.cons_zero]; dsimp [b_k]; linarith [ht.2])
          (by simpa using hy.trans_le (Real.rpow_le_rpow ha_pos.le (by linarith [ht.1]) hα))
    have : Nontrivial (EuclideanSpace ℝ (Fin m)) := ⟨⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun h ↦ by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v ⟨0, hm⟩) h; norm_num at h0⟩⟩
    have hbal : (volume : Measure (EuclideanSpace ℝ (Fin m))) (ball 0 1) =
        ENNReal.ofReal (unitBallVol m) := by
      rw [unitBallVol_def, Measure.real, ENNReal.ofReal_toReal isBounded_ball.measure_lt_top.ne]
    have hvol : ENNReal.ofReal ((1 / 2 : ℝ) ^ (α * m) * unitBallVol m * T.r ^ m) =
        volume (ball (0 : EuclideanSpace ℝ (Fin m)) (cuspTubeA k ^ α)) := by
      rw [Measure.addHaar_ball volume 0 (Real.rpow_pos_of_pos ha_pos α).le,
        finrank_euclideanSpace_fin, hbal,
        ← ENNReal.ofReal_mul (pow_nonneg (Real.rpow_nonneg ha_pos.le α) m)]
      congr 1
      have h1 : (cuspTubeA k ^ α) ^ m = ((1 / 2 : ℝ) * b_k) ^ (α * m) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le]; dsimp [b_k]; congr 1; ring
      have h2 : T.r ^ m = b_k ^ (α * m) := by
        dsimp [T, cuspTube, b_k]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le]
      rw [h1, h2, Real.mul_rpow (by norm_num) hb_pos.le]; ring
    exact hvol ▸ measure_mono hsub_ball

/-- For `2 ≤ n`, `1 < α`, and `1 ≤ s`, if `n ≤ (α - 1) * (s - n + 1)`, then `cuspDomain n α` is
not $L^s$-averaging. -/
theorem not_isLsAveraging_cuspDomain_of_ge {n : ℕ} (hn : 2 ≤ n) {α s : ℝ} (hα : 1 < α)
    (hs : 1 ≤ s) (hcond : (n : ℝ) ≤ (α - 1) * (s - n + 1)) :
    ¬ IsLsAveraging (volume : Measure (EuclideanSpace ℝ (Fin n))) (cuspDomain n α) s := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  let T := fun k : ℕ ↦ cuspTube m α k; let ΩT := fun k : ℕ ↦ (T k).toSet ∩ cuspDomain (m + 1) α
  let c : ℝ := (1 / 2 : ℝ) ^ (α * m); let C₀ : ℝ := (1 / 2 : ℝ) ^ (α * m + (s + 1))
  have hdisj : Pairwise fun i j ↦ Disjoint (ΩT i) (ΩT j) := by
    intro i j hij; wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    rw [Set.disjoint_left]; intro z hzi hzj
    have hziT := (T i).mem_toSet.mp hzi.1; have hzjT := (T j).mem_toSet.mp hzj.1
    rw [cuspTube_localCoord] at hziT hzjT; dsimp only [mem_Icc, T, cuspTube] at hziT hzjT
    have hj_le : cuspTubeA j ≤ cuspTubeA (i + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [hziT.1.1, hzjT.1.2, two_mul_cuspTubeA_succ_lt i]
  have hterm_ge : ∀ k : ℕ,
      C₀ ≤ c * (T k).r ^ (m + 1) * ((T k).l / (T k).r) ^ (s + 1) := fun k ↦ by
    let b_k : ℝ := 2 * cuspTubeA k
    have hb_pos : 0 < b_k := by dsimp [b_k]; linarith [cuspTubeA_pos k]
    have htl : (T k).l = (1 / 2 : ℝ) * b_k := by dsimp [T, cuspTube, b_k]; ring
    have htr : (T k).r = b_k ^ α := rfl
    have hdiv : ((T k).l / (T k).r) ^ (s + 1) =
        (1 / 2 : ℝ) ^ (s + 1) * (b_k ^ (1 - α)) ^ (s + 1) := by
      rw [htl, htr, mul_div_assoc, Real.mul_rpow (by norm_num)
        (div_nonneg hb_pos.le (by positivity)), Real.rpow_sub hb_pos, Real.rpow_one]
    have h1 : (b_k ^ α) ^ (m + 1 : ℕ) = b_k ^ (α * (m + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le]; push_cast; rfl
    have h2 : (b_k ^ (1 - α)) ^ (s + 1) = b_k ^ (-(α - 1) * (s + 1)) := by
      rw [← Real.rpow_mul hb_pos.le]; congr 1; ring
    have hc0 : c * (1 / 2 : ℝ) ^ (s + 1) = C₀ := by
      dsimp [c, C₀]; rw [← Real.rpow_add (by norm_num)]
    have hexp_eq : c * (T k).r ^ (m + 1) * ((T k).l / (T k).r) ^ (s + 1) =
        C₀ * b_k ^ (α * (m + 1) - (α - 1) * (s + 1)) := by
      rw [hdiv, htr, h1, h2, show c * b_k ^ (α * (m + 1)) *
        ((1 / 2 : ℝ) ^ (s + 1) * b_k ^ (-(α - 1) * (s + 1))) =
        (c * (1 / 2 : ℝ) ^ (s + 1)) * (b_k ^ (α * (m + 1)) *
          b_k ^ (-(α - 1) * (s + 1))) by ring, hc0, ← Real.rpow_add hb_pos]
      congr 2; ring
    rw [hexp_eq]; have h' : ((m + 1 : ℕ) : ℝ) ≤ (α - 1) * (s - (m + 1 : ℕ) + 1) := hcond
    push_cast at h'
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb_pos (two_mul_cuspTubeA_lt_one k).le
        (by nlinarith))
  exact not_isLsAveraging_of_essentialTubes hm (isOpen_cuspDomain (m + 1) α)
    (isConnected_cuspDomain (by omega) (zero_lt_one.trans hα).le)
    (isBounded_cuspDomain (zero_lt_one.trans hα).le) (cuspDomain_compl_nonempty (m + 1) α)
    hs T ΩT (fun _ ↦ c) (fun k ↦ isEssentialTube_cuspTube hm (zero_lt_one.trans hα).le k)
    hdisj fun hsum ↦ by
      have hle := ge_of_tendsto hsum.tendsto_atTop_zero (.of_forall hterm_ge)
      linarith [show 0 < C₀ by positivity]

end Necessity

/-! ### 4. Finite Intersection of John Domains in Dimension Two (`domains.tex:748`) -/

section PlanarJohnIntersection

/-- Mean-value upper bound `b ^ α - a ^ α ≤ α * (b - a)` for `1 ≤ α` and `0 ≤ a ≤ b ≤ 1`. -/
theorem rpow_sub_rpow_le_mul {α a b : ℝ} (hα : 1 ≤ α) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) : b ^ α - a ^ α ≤ α * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt; · simp
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ α) (Icc a b) :=
    continuousOn_id.rpow_const fun t ht ↦ Or.inr (by linarith [ha, ht.1])
  have hderiv : ∀ t ∈ Ioo a b, HasDerivAt (fun t : ℝ ↦ t ^ α) (α * t ^ (α - 1)) t := fun t ht ↦ by
    simpa [mul_comm] using (hasDerivAt_id t).rpow_const (Or.inl (ha.trans_lt ht.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ α)
    (fun t : ℝ ↦ α * t ^ (α - 1)) hlt hcont hderiv
  exact (div_le_iff₀ (sub_pos.mpr hlt)).mp (hslope ▸ mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one (ha.trans hc.1.le) (hc.2.le.trans hb) (sub_nonneg.mpr hα)))

private lemma abs_rpow_sub_rpow_le_mul {α a b : ℝ} (hα : 1 ≤ α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) : |a ^ α - b ^ α| ≤ α * |a - b| := by
  rcases le_total a b with hle | hle
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha hle (by linarith))),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact rpow_sub_rpow_le_mul hα ha hle hb1
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hle (by linarith))),
      abs_of_nonneg (sub_nonneg.mpr hle)]
    exact rpow_sub_rpow_le_mul hα hb hle ha1

private lemma convex_openBox {n : ℕ} (a b : Fin n → ℝ) : Convex ℝ (openBox a b) := by
  intro w hw u hu c d hc hd hcd i; have hwi := hw i; have hui := hu i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases hc.eq_or_lt with rfl | hc_pos; · simpa [show d = 1 by linarith] using hui
  rcases hd.eq_or_lt with rfl | hd_pos; · simpa [show c = 1 by linarith] using hwi
  exact ⟨by linarith [mul_lt_mul_of_pos_left hwi.1 hc_pos, mul_lt_mul_of_pos_left hui.1 hd_pos,
      show a i = c * a i + d * a i by rw [← add_mul, hcd, one_mul]],
    by linarith [mul_lt_mul_of_pos_left hwi.2 hc_pos, mul_lt_mul_of_pos_left hui.2 hd_pos,
      show b i = c * b i + d * b i by rw [← add_mul, hcd, one_mul]]⟩

private lemma abs_coord_sub_le_dist {n : ℕ} (w z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |w i - z i| ≤ dist w z := by
  rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - z) i

private lemma isJohnDomain_oneSidedCusp {α : ℝ} (hα : 1 < α) {σ : ℝ} (hσ : |σ| = 1) :
    ∃ A : ℝ, IsJohnDomain (openBox ![-1, -(2 * α + 2)] ![1, 2 * α + 2] ∩
      {z : EuclideanSpace ℝ (Fin 2) | z 0 < 0 ∨ σ * z 1 < z 0 ^ α}) A := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := openBox ![-1, -(2 * α + 2)] ![1, 2 * α + 2]
  let Jσ : Set (EuclideanSpace ℝ (Fin 2)) := B ∩ {z | z 0 < 0 ∨ σ * z 1 < z 0 ^ α}
  have hmemB : ∀ u : EuclideanSpace ℝ (Fin 2), u ∈ B ↔
      (-1 < u 0 ∧ u 0 < 1) ∧ (-(2 * α + 2) < u 1 ∧ u 1 < 2 * α + 2) := fun u ↦ by
    simp [B, mem_openBox, Fin.forall_fin_two]
  have hσ2 : σ * σ = 1 := by rw [← sq, ← sq_abs, hσ, one_pow]
  let c : EuclideanSpace ℝ (Fin 2) := !₂[-1 / 2, -2 * α * σ]
  have hc0 : c 0 = -1 / 2 := rfl; have hc1 : c 1 = -2 * α * σ := rfl
  have hB_open := isOpen_openBox ![-1, -(2 * α + 2)] ![1, 2 * α + 2]
  have hB_conv := convex_openBox ![-1, -(2 * α + 2)] ![1, 2 * α + 2]
  have hc1_abs : |c 1| = 2 * α := by
    rw [hc1, abs_mul, hσ, mul_one, abs_of_neg (by linarith)]; ring
  have hc_B : c ∈ B := (hmemB c).mpr ⟨by rw [hc0]; norm_num,
    ⟨by linarith [neg_abs_le (c 1)], by linarith [le_abs_self (c 1)]⟩⟩
  have hc_J : c ∈ Jσ := ⟨hc_B, Or.inl (by rw [hc0]; norm_num)⟩
  have hB_compl : Bᶜ.Nonempty := ⟨!₂[2, 0], fun h ↦ by have := (h 0).2; norm_num at this⟩
  have hJ_compl : Jσᶜ.Nonempty := ⟨0, fun h ↦ by
    rcases h.2 with h' | h'; · exact lt_irrefl 0 h'
    simp [Real.zero_rpow (by linarith : α ≠ 0)] at h'⟩
  have hdist_cz : ∀ z ∈ Jσ, dist c z ≤ 4 * α + 6 := fun z hz ↦ by
    obtain ⟨hz0, hz1⟩ := (hmemB z).mp hz.1
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : |c 0 - z 0| ≤ 2 := abs_le.mpr ⟨by linarith [hc0], by linarith [hc0]⟩
    have h1 : |c 1 - z 1| ≤ 4 * α + 2 := abs_le.mpr
      ⟨by linarith [neg_abs_le (c 1)], by linarith [le_abs_self (c 1)]⟩
    have hsq : ‖(c - z) 0‖ ^ 2 + ‖(c - z) 1‖ ^ 2 ≤ (4 * α + 6) ^ 2 := by
      simp only [PiLp.sub_apply, Real.norm_eq_abs]
      nlinarith [abs_nonneg (c 0 - z 0), abs_nonneg (c 1 - z 1)]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith))
  have hbd_Bc : (1 / 2 : ℝ) ≤ boundaryDist B c := by
    rw [boundaryDist_def, le_infDist hB_compl]; intro w hw
    simp only [mem_compl_iff, hmemB, not_and_or, not_lt] at hw
    rcases hw with (h | h) | (h | h) <;>
      linarith [le_abs_self (c 0 - w 0), neg_le_abs (c 0 - w 0), abs_coord_sub_le_dist c w 0,
        le_abs_self (c 1 - w 1), neg_le_abs (c 1 - w 1), abs_coord_sub_le_dist c w 1,
        hc0, neg_abs_le (c 1), le_abs_self (c 1), hc1_abs]
  refine ⟨_, (isJohnDomainWithCenter_of_ray_boundaryDist hc_J (δ₀ := 1 / 4) (by norm_num)
    hdist_cz fun z hz t ht ↦ ?_).isJohnDomain⟩
  obtain ⟨hz0, _⟩ := (hmemB z).mp hz.1
  let s : ℝ := 1 - t; let p : EuclideanSpace ℝ (Fin 2) := (1 - t) • c + t • z
  have hs0 : 0 ≤ s := sub_nonneg.mpr ht.2; have ht0 := ht.1
  have hp_B : p ∈ B := hB_conv hc_B hz.1 hs0 ht0 (by ring)
  have hp0 : p 0 = s * (-1 / 2) + t * z 0 := by simp [p, c, s]
  have hσp1 : σ * p 1 = s * (-2 * α) + t * (σ * z 1) := by
    change σ * ((1 - t) * (-2 * α * σ) + t * z 1) = _; dsimp [s]
    calc σ * ((1 - t) * (-2 * α * σ) + t * z 1)
      _ = (1 - t) * (-2 * α) * (σ * σ) + t * (σ * z 1) := by ring
      _ = (1 - t) * (-2 * α) + t * (σ * z 1) := by rw [hσ2, mul_one]
  have hconc := le_boundaryDist_affineCombination_of_convex hB_open hB_conv hB_compl hc_B hz.1 ht
  have hbd_B : s / 2 ≤ boundaryDist B p := by
    dsimp [p, s]; nlinarith [mul_nonneg ht0 (boundaryDist_nonneg B z)]
  have hsub1 : ∀ w : EuclideanSpace ℝ (Fin 2), s / 4 ≤ σ * w 1 - σ * p 1 → s / 4 ≤ dist p w :=
    fun w hd ↦ by
      have habs : |σ * w 1 - σ * p 1| = |p 1 - w 1| := by
        rw [← mul_sub, abs_mul, hσ, one_mul, abs_sub_comm]
      linarith [le_abs_self (σ * w 1 - σ * p 1), abs_coord_sub_le_dist p w 1]
  have hcore : (p 0 < 0 ∨ σ * p 1 < p 0 ^ α) ∧
      ∀ w ∈ B, ¬ (w 0 < 0 ∨ σ * w 1 < w 0 ^ α) → s / 4 ≤ dist p w := by
    by_cases hm : z 0 < 0 ∨ σ * z 1 < 0
    · refine ⟨?_, fun w _ hw ↦ ?_⟩
      · rcases hs0.eq_or_lt with h0 | hs_pos
        · simpa [p, show t = 1 by dsimp [s] at h0; linarith] using hz.2
        rcases hm with hx | hy
        · exact Or.inl (by rw [hp0]; nlinarith)
        · by_cases hp0_neg : p 0 < 0; · exact Or.inl hp0_neg
          exact Or.inr ((by rw [hσp1]; nlinarith : σ * p 1 < 0).trans_le
            (Real.rpow_nonneg (not_lt.mp hp0_neg) α))
      · have hwn : 0 ≤ w 0 ∧ w 0 ^ α ≤ σ * w 1 := not_or.mp hw |>.imp not_lt.mp not_lt.mp
        rcases hm with hx | hy
        · linarith [neg_le_abs (p 0 - w 0), abs_coord_sub_le_dist p w 0, hp0, hwn.1,
            mul_nonpos_of_nonneg_of_nonpos ht0 hx.le]
        · exact hsub1 w (by rw [hσp1]; nlinarith [Real.rpow_nonneg hwn.1 α])
    · obtain ⟨hx_nn, hy_nn⟩ := not_or.mp hm; push Not at hx_nn hy_nn
      have hz_lt : σ * z 1 < z 0 ^ α := hz.2.resolve_left (not_lt.mpr hx_nn)
      have hpow_le : z 0 ^ α ≤ z 0 := by
        rcases hx_nn.eq_or_lt with h0 | hpos; · rw [← h0, Real.zero_rpow (by linarith)]
        simpa using Real.rpow_le_rpow_of_exponent_ge hpos hz0.2.le hα.le
      by_cases hp0_neg : p 0 < 0
      · refine ⟨Or.inl hp0_neg, fun w _ hw ↦ ?_⟩
        have hwn : 0 ≤ w 0 ∧ w 0 ^ α ≤ σ * w 1 := not_or.mp hw |>.imp not_lt.mp not_lt.mp
        have hxs : t * z 0 ≤ s / 2 := by rw [hp0] at hp0_neg; linarith
        exact hsub1 w (by rw [hσp1]; nlinarith [Real.rpow_nonneg hwn.1 α])
      · push Not at hp0_neg
        have hp0_le : p 0 ≤ z 0 := by rw [hp0]; nlinarith
        have hrpow := rpow_sub_rpow_le_mul hα.le hp0_neg hp0_le hz0.2.le
        have hdiff : z 0 - p 0 ≤ s * (3 / 2) := by rw [hp0]; nlinarith
        have hp1_le : σ * p 1 ≤ p 0 ^ α - α * s / 2 := by rw [hσp1]; nlinarith
        refine ⟨?_, fun w hwB hw ↦ ?_⟩
        · rcases hs0.eq_or_lt with h0 | hs_pos
          · simpa [p, show t = 1 by dsimp [s] at h0; linarith] using hz.2
          · exact Or.inr (by rw [hσp1]; nlinarith [mul_pos (zero_lt_one.trans hα) hs_pos])
        · obtain ⟨hw0, _⟩ := (hmemB w).mp hwB
          have hwn : 0 ≤ w 0 ∧ w 0 ^ α ≤ σ * w 1 := not_or.mp hw |>.imp not_lt.mp not_lt.mp
          by_cases hdx : s / 4 ≤ |p 0 - w 0|
          · exact hdx.trans (abs_coord_sub_le_dist p w 0)
          · push Not at hdx
            have hr2 := (abs_rpow_sub_rpow_le_mul hα.le hp0_neg hwn.1
              (hp0_le.trans hz0.2.le) hw0.2.le).trans
                (mul_le_mul_of_nonneg_left hdx.le (by linarith))
            exact hsub1 w
              (by linarith [abs_le.mp hr2, hwn.2, hp1_le, le_mul_of_one_le_left hs0 hα.le])
  refine ⟨⟨hp_B, hcore.1⟩, ?_⟩
  change (1 - t) * (1 / 4 : ℝ) ≤ boundaryDist Jσ p
  rw [show (1 - t) * (1 / 4 : ℝ) = s / 4 by dsimp [s]; ring, boundaryDist_def,
    le_infDist hJ_compl]
  intro w hw; by_cases hwB : w ∈ B
  · exact hcore.2 w hwB fun h ↦ hw ⟨hwB, h⟩
  · linarith [show boundaryDist B p ≤ dist p w by
      rw [boundaryDist_def]; exact Metric.infDist_le_dist_of_mem hwB]

/-- For `n = 2` and `α ≥ 0`, `cuspDomain 2 α` is a finite intersection of John domains. -/
theorem cuspDomain_fin_two_eq_iInter_john {α : ℝ} (hα : 0 ≤ α) :
    ∃ (I : Finset ℕ) (J : ℕ → Set (EuclideanSpace ℝ (Fin 2))),
      (∀ i ∈ I, ∃ A : ℝ, IsJohnDomain (J i) A) ∧ cuspDomain 2 α = ⋂ i ∈ I, J i := by
  by_cases hα1 : α ≤ 1
  · exact ⟨{0}, fun _ ↦ cuspDomain 2 α, fun _ _ ↦ isJohnDomain_cuspDomain (by omega) hα hα1,
      by simp⟩
  · have hα_gt : 1 < α := lt_of_not_ge hα1
    let B : Set (EuclideanSpace ℝ (Fin 2)) := openBox ![-1, -(2 * α + 2)] ![1, 2 * α + 2]
    let J0 : Set (EuclideanSpace ℝ (Fin 2)) := openBox ![0, -1] ![1, 1]
    have hmemB : ∀ u : EuclideanSpace ℝ (Fin 2), u ∈ B ↔
        (-1 < u 0 ∧ u 0 < 1) ∧ (-(2 * α + 2) < u 1 ∧ u 1 < 2 * α + 2) := fun u ↦ by
      simp [B, mem_openBox, Fin.forall_fin_two]
    have hmemJ0 : ∀ u : EuclideanSpace ℝ (Fin 2), u ∈ J0 ↔
        (0 < u 0 ∧ u 0 < 1) ∧ (-1 < u 1 ∧ u 1 < 1) := fun u ↦ by
      simp [J0, mem_openBox, Fin.forall_fin_two]
    let J : ℕ → Set (EuclideanSpace ℝ (Fin 2))
      | 0 => J0
      | 1 => B ∩ {z | z 0 < 0 ∨ 1 * z 1 < z 0 ^ α}
      | _ => B ∩ {z | z 0 < 0 ∨ (-1) * z 1 < z 0 ^ α}
    have hJ0_john : ∃ A : ℝ, IsJohnDomain J0 A := by
      let c0 : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 0]
      have hc0 : c0 ∈ J0 := (hmemJ0 c0).mpr
        ⟨by change 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1; norm_num,
          by change -1 < (0 : ℝ) ∧ (0 : ℝ) < 1; norm_num⟩
      have hJ0_compl : J0ᶜ.Nonempty := ⟨0, fun h ↦ lt_irrefl 0 ((hmemJ0 0).mp h).1.1⟩
      have hJ0_ball : J0 ⊆ ball c0 3 := fun w hw ↦ by
        obtain ⟨hw0, hw1⟩ := (hmemJ0 w).mp hw
        rw [mem_ball, dist_comm, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        have hsq : ‖(c0 - w) 0‖ ^ 2 + ‖(c0 - w) 1‖ ^ 2 < 3 ^ 2 := by
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          change ((1 / 2 : ℝ) - w 0) ^ 2 + ((0 : ℝ) - w 1) ^ 2 < 3 ^ 2
          nlinarith [hw0.1, hw0.2, hw1.1, hw1.2]
        exact (Real.sqrt_lt_sqrt (by positivity) hsq).trans_eq
          (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3))
      exact ⟨_, (isJohnDomainWithCenter_of_convex_subset_ball (isOpen_openBox _ _)
        (convex_openBox _ _) hJ0_compl hc0 hJ0_ball).isJohnDomain⟩
    refine ⟨{0, 1, 2}, J, fun i hi ↦ ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact hJ0_john
      · exact isJohnDomain_oneSidedCusp hα_gt (by norm_num)
      · exact isJohnDomain_oneSidedCusp hα_gt (by norm_num)
    · ext z
      simp only [mem_cuspDomain, cuspCylRadius_fin_two, mem_iInter, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun ⟨hz0, hz01, hrz⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hz1_b := abs_lt.mp (hrz.trans_le (Real.rpow_le_one hz0.le hz01.le hα))
        have hzB : z ∈ B := (hmemB z).mpr ⟨⟨by linarith, hz01⟩, ⟨by linarith, by linarith⟩⟩
        rintro i (rfl | rfl | rfl)
        · exact (hmemJ0 z).mpr ⟨⟨hz0, hz01⟩, hz1_b⟩
        · exact ⟨hzB, Or.inr (by simpa using (le_abs_self (z 1)).trans_lt hrz)⟩
        · exact ⟨hzB, Or.inr (by simpa using (neg_le_abs (z 1)).trans_lt hrz)⟩
      · obtain ⟨hz0, _⟩ := (hmemJ0 z).mp (h 0 (Or.inl rfl))
        have hlt1 := (h 1 (Or.inr (Or.inl rfl))).2.resolve_left (not_lt.mpr hz0.1.le)
        have hlt2 := (h 2 (Or.inr (Or.inr rfl))).2.resolve_left (not_lt.mpr hz0.1.le)
        exact ⟨hz0.1, hz0.2, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

end PlanarJohnIntersection

end Papers.arxiv_2207_08039

end
