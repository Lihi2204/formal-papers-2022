module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Edelsbrunner, Alexey Garber,
   Mohadese Ghafari, Teresa Heiss, Morteza Saghafian, Mathijs Wintraecken, "Brillouin Zones of
   Integer Lattices and Their Perturbations", arXiv:2204.01077,
   https://arxiv.org/abs/2204.01077, DOI: https://doi.org/10.1137/22m1489071. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01077.LatticeCounting

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic

/-!
# Brillouin Zone Distance and Width Bounds (`arXiv:2204.01077`, §3 & App. A)

Formalization of the non-spherical radial boundary lemma for cumulative Brillouin domains of
$\mathbb{Z}^d$ ($d \ge 2$), the main distance and width bounds for integer lattices (§3.1) and
bounded perturbations (§3.2), the exact $1$-dimensional formulas, and the planar cutoff-radius
lemma (Appendix A) together with explicit errata counterexamples.

## Main declarations

- `exists_domRayRadius_ne`, `zoneMinDist_lt_ballRadius`, `ballRadius_lt_zoneMaxDist`
- `width_for_integer_lattices`, `width_for_integer_lattices_at`,
  `width_for_integer_lattices_of_one_le`
- `zoneMinDist_intLattice_one`, `zoneMaxDist_intLattice_one`, `zoneWidth_intLattice_one`
- `width_for_perturbed_integer_lattices`, `width_for_perturbed_integer_lattices_one_le`
- `intCubeCutoff`, `perturbedCutoffSet`, `correct_Brillouin_zones`

## Source correspondence

- `Brillouin_20240318.tex`: Section 3.1 (lines 494–550,
  ), Section 3.2 (lines 552–575,
  ), and Appendix A (lines 1402–1434,
  ).

## Formalization Notes

- : the strict upper bound
  $r_k < \sqrt[d]{(k-1)/\nu_d}$ requires $k \ge 2$ (at $k = 1$, $r_1 = 0$), and the strict
  inequalities on $r_k$ and the lower bound on $R_k$ and $W_k$ require $d \ge 2$ (at $d = 1$,
  $r_k = (k - 1)/2$, $R_k = k/2$, and $W_k = 1/2$ attain equality).
- : strict inequalities require $d \ge 2$
  (for $d = 1$ with $\tau = 0$ and $\psi = \mathrm{intVec}$, equality holds in the lower bound).
- : requires $m \ge 1$, $k \ge 1$, and
  $0 \le m + 1 - \sqrt{2} - (2\sqrt{2} + 1)\tau$ prior to squaring (disproved at $m = 1$,
  $\tau = 2$, $k = 1$).
-/

public section

namespace Papers.arxiv_2204_01077

open MeasureTheory
open scoped ENNReal Pointwise RealInnerProductSpace

section RpowHelpers

private lemma lt_rpow_one_div_iff {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a < b ^ (1 / (d : ℝ)) ↔ a ^ d < b := by
  rw [one_div, Real.lt_rpow_inv_iff_of_pos ha hb (Nat.cast_pos.2 hd), Real.rpow_natCast]

private lemma rpow_one_div_lt_iff {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b ^ (1 / (d : ℝ)) < a ↔ b < a ^ d := by
  rw [one_div, Real.rpow_inv_lt_iff_of_pos hb ha (Nat.cast_pos.2 hd), Real.rpow_natCast]

private lemma le_rpow_one_div_iff {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ b ^ (1 / (d : ℝ)) ↔ a ^ d ≤ b := by
  rw [one_div, Real.le_rpow_inv_iff_of_pos ha hb (Nat.cast_pos.2 hd), Real.rpow_natCast]

private lemma rpow_one_div_le_iff {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b ^ (1 / (d : ℝ)) ≤ a ↔ b ≤ a ^ d := by
  rw [one_div, Real.rpow_inv_le_iff_of_pos hb ha (Nat.cast_pos.2 hd), Real.rpow_natCast]

private lemma zero_mem_brillouinDom_of_pos {d m : ℕ} (hm : 1 ≤ m)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ brillouinDom m 0 A := fun S hS ↦ by
  have hSe : S = ∅ := Finset.eq_empty_of_forall_notMem fun a ha ↦
    (by simpa using (hS ha).2 : dist (0 : EuclideanSpace ℝ (Fin d)) a < 0).not_ge dist_nonneg
  rw [hSe, Finset.card_empty]; exact hm

end RpowHelpers

section NonSphericalBoundary

private lemma exists_mem_intLattice_dist_eq_of_domRayRadius_eq {d m : ℕ} (hm : 1 ≤ m)
    {c : ℝ} (hc : 0 < c) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hru : domRayRadius m (intLattice d) u = c) :
    ∃ a ∈ intLattice d \ {0}, dist (c • u) a = c := by
  classical
  by_contra! hne
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  let F := ((isLocallyFinitePointSet_intLattice (0 : EuclideanSpace ℝ (Fin d))
    (2 * c + 2)).sdiff (t := {0})).toFinset
  let G := F.filter fun a ↦ c < dist (c • u) a
  let δ : ℝ := min (1 / 2)
    (if hG : G.Nonempty then G.inf' hG (fun a ↦ (dist (c • u) a - c) / 2) else 1)
  have hδ_pos : 0 < δ := by
    refine lt_min (by norm_num) ?_
    split_ifs with hG
    · exact (Finset.lt_inf'_iff hG).2 fun a ha ↦ by linarith [(Finset.mem_filter.1 ha).2]
    · exact one_pos
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hnot : (c + δ) • u ∉ brillouinDom m 0 (intLattice d) := fun hmem ↦ by
    have := (mem_brillouinDom_smul_iff isCoarselyDense_intLattice hm hu (by positivity)).1 hmem
    linarith [hru]
  rw [mem_brillouinDom_iff] at hnot; push Not at hnot
  obtain ⟨S, hS_sub, hS_card⟩ := hnot
  have hmem_c : c • u ∈ brillouinDom m 0 (intLattice d) :=
    (mem_brillouinDom_smul_iff isCoarselyDense_intLattice hm hu hc.le).2 hru.ge
  have hS_lt : (S : Set (EuclideanSpace ℝ (Fin d))) ⊆
      {a ∈ intLattice d \ {0} | dist (c • u) a < dist (c • u) 0} := by
    intro a ha; have ha' := hS_sub ha
    have hda : dist ((c + δ) • u) a < c + δ := by
      simpa [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ c + δ),
        hu_norm] using ha'.2
    have hcu_dist : dist (c • u) 0 = c := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le, hu_norm, mul_one]
    have hstep : dist (c • u) ((c + δ) • u) = δ := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
        show c - (c + δ) = -δ by ring, abs_neg, abs_of_pos hδ_pos, hu_norm, mul_one]
    have hle_c : dist (c • u) a ≤ c := by
      by_contra hgt; push Not at hgt
      have ha_norm : ‖a‖ ≤ 2 * c + 2 := by
        have htri : dist a 0 ≤ dist ((c + δ) • u) a + dist ((c + δ) • u) 0 := by
          rw [dist_comm ((c + δ) • u) a]; exact dist_triangle _ _ _
        have hcd0 : dist ((c + δ) • u) 0 = c + δ := by
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
        rw [dist_zero_right] at htri; linarith
      have haG : a ∈ G := Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2
        ⟨⟨ha'.1.1, Metric.mem_closedBall.2 (by simpa [dist_zero_right] using ha_norm)⟩,
          ha'.1.2⟩, hgt⟩
      have hδ_le : δ ≤ (dist (c • u) a - c) / 2 := (min_le_right _ _).trans (by
        rw [dite_eq_left ⟨a, haG⟩]; exact Finset.inf'_le _ haG)
      linarith [dist_triangle (c • u) ((c + δ) • u) a]
    exact ⟨ha'.1, by rw [hcu_dist]; exact hle_c.lt_of_ne (hne a ha'.1)⟩
  have := hmem_c S hS_lt; omega

/-- For $d \ge 2$, $m \ge 1$, and $c > 0$, the cumulative Brillouin domain boundary
$\partial \mathrm{dom}_m(0, \mathbb{Z}^d)$ is not a sphere of radius $c$. -/
theorem exists_domRayRadius_ne {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c) :
    ∃ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      domRayRadius m (intLattice d) u ≠ c := by
  classical
  by_contra! hconst
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he₀₁ : inner ℝ e₀ e₁ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_right, hi₀₁]
  let u : ℝ → EuclideanSpace ℝ (Fin d) := fun θ ↦ Real.cos θ • e₀ + Real.sin θ • e₁
  have hu_sphere : ∀ θ : ℝ, u θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := fun θ ↦ by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖u θ‖ ^ 2 = 1 := by
      dsimp [u]
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        he₀₁, he₀_norm, he₁_norm, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [mul_one, mul_zero, add_zero, sq_abs]
      exact Real.cos_sq_add_sin_sq θ
    nlinarith [norm_nonneg (u θ)]
  let F := ((isLocallyFinitePointSet_intLattice (0 : EuclideanSpace ℝ (Fin d))
    (2 * c)).sdiff (t := {0})).toFinset
  let S : EuclideanSpace ℝ (Fin d) → Set ℝ :=
    fun a ↦ {θ ∈ Set.Icc (0 : ℝ) Real.pi | 2 * c * inner ℝ (u θ) a = ‖a‖ ^ 2}
  have hS_fin : ∀ a ∈ F, (S a).Finite := fun a ha ↦ by
    have ha0 : a ≠ 0 := by
      rw [Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_singleton_iff] at ha; exact ha.2
    let α := inner ℝ e₀ a; let β := inner ℝ e₁ a; let γ := ‖a‖ ^ 2 / (2 * c)
    have hγ_pos : 0 < γ := div_pos (sq_pos_of_pos (norm_pos_iff.2 ha0)) (by positivity)
    by_contra hinf_not
    have hinf : (S a).Infinite := hinf_not
    obtain ⟨θ₁, hθ₁⟩ := hinf.nonempty
    obtain ⟨θ₂, hθ₂, hθ₁₂⟩ := (hinf.sdiff (Set.finite_singleton θ₁)).nonempty
    obtain ⟨θ₃, hθ₃, hθ₃'⟩ := (hinf.sdiff ({θ₁, θ₂} : Finset ℝ).finite_toSet).nonempty
    have hlin : ∀ θ ∈ S a, α * Real.cos θ + β * Real.sin θ = γ := fun θ hθ ↦ by
      have hin : inner ℝ (u θ) a = α * Real.cos θ + β * Real.sin θ := by
        dsimp [u, α, β]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
      have heq := hθ.2; rw [hin] at heq
      dsimp [γ]; rw [eq_div_iff (by positivity)]; linarith
    have hαβ : 0 < α ^ 2 + β ^ 2 := by
      by_contra hle; push Not at hle
      have hα0 : α = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
      have hβ0 : β = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
      have hl := hlin θ₁ hθ₁; rw [hα0, hβ0, zero_mul, zero_mul, add_zero] at hl; linarith
    have hq : ∀ θ ∈ S a, (α ^ 2 + β ^ 2) * Real.cos θ ^ 2 - 2 * α * γ * Real.cos θ +
        (γ ^ 2 - β ^ 2) = 0 := fun θ hθ ↦ by
      have hl : β * Real.sin θ - (γ - α * Real.cos θ) = 0 := by linarith [hlin θ hθ]
      linear_combination -(β * Real.sin θ + (γ - α * Real.cos θ)) * hl +
        β ^ 2 * Real.cos_sq_add_sin_sq θ
    have hq₁ := hq θ₁ hθ₁; have hq₂ := hq θ₂ hθ₂; have hq₃ := hq θ₃ hθ₃
    have ht₁₂ : Real.cos θ₁ ≠ Real.cos θ₂ := fun heq ↦
      hθ₁₂ (by simpa using Real.strictAntiOn_cos.injOn hθ₂.1 hθ₁.1 heq.symm)
    have ht₁₃ : Real.cos θ₁ ≠ Real.cos θ₃ := fun heq ↦
      hθ₃' (by simp [Real.strictAntiOn_cos.injOn hθ₃.1 hθ₁.1 heq.symm])
    have ht₂₃ : Real.cos θ₂ ≠ Real.cos θ₃ := fun heq ↦
      hθ₃' (by simp [Real.strictAntiOn_cos.injOn hθ₃.1 hθ₂.1 heq.symm])
    have hp₁₂ : ((α ^ 2 + β ^ 2) * (Real.cos θ₁ + Real.cos θ₂) - 2 * α * γ) *
        (Real.cos θ₁ - Real.cos θ₂) = 0 := by linear_combination hq₁ - hq₂
    have hp₁₃ : ((α ^ 2 + β ^ 2) * (Real.cos θ₁ + Real.cos θ₃) - 2 * α * γ) *
        (Real.cos θ₁ - Real.cos θ₃) = 0 := by linear_combination hq₁ - hq₃
    have hs₁₂ := (mul_eq_zero.1 hp₁₂).resolve_right (sub_ne_zero.2 ht₁₂)
    have hs₁₃ := (mul_eq_zero.1 hp₁₃).resolve_right (sub_ne_zero.2 ht₁₃)
    have hprod : (α ^ 2 + β ^ 2) * (Real.cos θ₂ - Real.cos θ₃) = 0 := by
      linear_combination hs₁₂ - hs₁₃
    rcases mul_eq_zero.1 hprod with h0 | h0
    · linarith
    · exact ht₂₃ (sub_eq_zero.1 h0)
  have hcov : Set.Icc (0 : ℝ) Real.pi ⊆ ⋃ a ∈ F, S a := fun θ hθ ↦ by
    obtain ⟨a, ha, hdist⟩ := exists_mem_intLattice_dist_eq_of_domRayRadius_eq hm hc
      (hu_sphere θ) (hconst (u θ) (hu_sphere θ))
    have haF : a ∈ F := by
      rw [Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_inter_iff, Metric.mem_closedBall,
        dist_zero_right, Set.mem_singleton_iff]
      have htri : dist a 0 ≤ dist (c • u θ) a + dist (c • u θ) 0 := by
        rw [dist_comm (c • u θ) a]; exact dist_triangle _ _ _
      have hu1 : ‖u θ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sphere θ
      have hcu0 : dist (c • u θ) 0 = c := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le, hu1, mul_one]
      rw [dist_zero_right] at htri; exact ⟨⟨ha.1, by linarith⟩, ha.2⟩
    have hin_eq : 2 * c * inner ℝ (u θ) a = ‖a‖ ^ 2 := by
      have hu1 : ‖u θ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sphere θ
      have hsq : dist (c • u θ) a ^ 2 = c ^ 2 := by rw [hdist]
      rw [dist_eq_norm, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hc.le, hu1, mul_one,
        real_inner_smul_left] at hsq
      linarith
    exact Set.mem_biUnion haF ⟨hθ, hin_eq⟩
  exact (Set.Icc_infinite Real.pi_pos).not_finite ((F.finite_toSet.biUnion hS_fin).subset hcov)

/-- For $d \ge 2$ and $m \ge 1$, some ray direction has cumulative domain radius strictly below
$(m / \nu_d)^{1/d}$. -/
theorem exists_domRayRadius_lt_ballRadius {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) :
    ∃ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      domRayRadius m (intLattice d) u < ((m : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) := by
  let ρ : ℝ := ((m : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos
    (div_pos (Nat.cast_pos.2 hm) (unitBallVolume_pos d)) _
  have hpow : unitBallVolume d * ρ ^ d = (m : ℝ) := by
    have hdiv : 0 ≤ (m : ℝ) / unitBallVolume d :=
      div_nonneg (Nat.cast_nonneg m) (unitBallVolume_pos d).le
    have hp : ρ ^ d = (m : ℝ) / unitBallVolume d := by
      dsimp [ρ]; rw [one_div, Real.rpow_inv_natCast_pow hdiv (by omega)]
    rw [hp, mul_div_cancel₀ _ (unitBallVolume_pos d).ne']
  by_contra! hall
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ⊆
      brillouinDom m 0 (intLattice d) := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact zero_mem_brillouinDom_of_pos hm _
    · have hxn := norm_pos_iff.2 hx0; let u := ‖x‖⁻¹ • x
      have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hxn.le), inv_mul_cancel₀ hxn.ne']
      have hx_eq : x = ‖x‖ • u := by
        dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
      rw [hx_eq, mem_brillouinDom_smul_iff isCoarselyDense_intLattice hm hu hxn.le]
      exact hx.trans (hall u hu)
  obtain ⟨u₀, hu₀, hne⟩ := exists_domRayRadius_ne hd hm hρ_pos
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀
  have hlt_u₀ : ρ < domRayRadius m (intLattice d) u₀ := (hall u₀ hu₀).lt_of_ne hne.symm
  let r₀ := (ρ + domRayRadius m (intLattice d) u₀) / 2
  let t' := (r₀ + domRayRadius m (intLattice d) u₀) / 2
  have hr₀_gt : ρ < r₀ := by dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := hρ_pos.trans hr₀_gt
  have ht'_gt : r₀ < t' := by dsimp [r₀, t']; linarith
  have ht'_le : t' ≤ domRayRadius m (intLattice d) u₀ := by dsimp [r₀, t']; linarith
  have ht'_mem : t' • u₀ ∈ brillouinDom m 0 (intLattice d) :=
    (mem_brillouinDom_smul_iff isCoarselyDense_intLattice hm hu₀
      (hr₀_pos.trans ht'_gt).le).2 ht'_le
  let F := ((isLocallyFinitePointSet_intLattice (r₀ • u₀) (r₀ + 1)).sdiff (t := {0})).toFinset
  let G := F.filter fun a ↦ r₀ < dist (r₀ • u₀) a
  let δ : ℝ := min (1 / 2) (min ((r₀ - ρ) / 2)
    (if hG : G.Nonempty then G.inf' hG (fun a ↦ (dist (r₀ • u₀) a - r₀) / 2) else 1))
  have hδ_pos : 0 < δ := by
    refine lt_min (by norm_num) (lt_min (by linarith) ?_)
    split_ifs with hG
    · exact (Finset.lt_inf'_iff hG).2 fun a ha ↦ by linarith [(Finset.mem_filter.1 ha).2]
    · exact one_pos
  have hball_sub : Metric.ball (r₀ • u₀) δ ⊆
      brillouinDom m 0 (intLattice d) \ Metric.closedBall 0 ρ := by
    intro y hy; rw [Metric.mem_ball] at hy
    refine ⟨fun S hS ↦ ht'_mem S fun a ha ↦ ⟨(hS ha).1, ?_⟩, fun hyc ↦ ?_⟩
    · have hy_dist : dist (r₀ • u₀) y < δ := dist_comm y (r₀ • u₀) ▸ hy
      have hr₀_dist : dist (r₀ • u₀) 0 = r₀ := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr₀_pos.le, hu₀_norm, mul_one]
      have ht'_dist : dist (t' • u₀) 0 = t' := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (hr₀_pos.trans ht'_gt).le,
          hu₀_norm, mul_one]
      have hle_r₀ : dist (r₀ • u₀) a ≤ r₀ := by
        by_contra hgt; push Not at hgt
        have hδ2 : 2 * δ < dist (r₀ • u₀) a - r₀ := by
          by_cases ha1 : dist (r₀ • u₀) a ≤ r₀ + 1
          · have haG : a ∈ G := Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2
              ⟨⟨(hS ha).1.1, Metric.mem_closedBall.2 (by rwa [dist_comm])⟩, (hS ha).1.2⟩, hgt⟩
            have hle_g : δ ≤ (dist (r₀ • u₀) a - r₀) / 2 := (min_le_right _ _).trans
              ((min_le_right _ _).trans (by
                rw [dite_eq_left ⟨a, haG⟩]; exact Finset.inf'_le _ haG))
            have hlt_tri : dist (r₀ • u₀) a < r₀ + 2 * δ := by
              have := dist_triangle (r₀ • u₀) y a
              have := dist_triangle y (r₀ • u₀) 0
              linarith [(hS ha).2]
            linarith
          · push Not at ha1
            have hhalf : δ ≤ 1 / 2 := min_le_left _ _
            linarith
        have := dist_triangle (r₀ • u₀) y a
        have := dist_triangle y (r₀ • u₀) 0
        linarith [(hS ha).2]
      have hcross := (dist_smul_le_iff_rayCrossing_le hu₀_norm hr₀_pos (hS ha).1.2).1 hle_r₀
      rw [ht'_dist]
      exact (dist_smul_lt_iff_rayCrossing_lt hu₀_norm (hr₀_pos.trans ht'_gt) (hS ha).1.2).2
        ⟨hcross.1, hcross.2.trans_lt ht'_gt⟩
    · rw [Metric.mem_closedBall, dist_zero_right] at hyc
      have hr₀0 : dist (r₀ • u₀) 0 = r₀ := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr₀_pos.le, hu₀_norm, mul_one]
      have htri := dist_triangle (r₀ • u₀) y 0
      rw [dist_comm (r₀ • u₀) y, dist_zero_right, dist_zero_right] at htri
      rw [dist_zero_right] at hr₀0
      have hδ_le : δ ≤ (r₀ - ρ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
  have hdom_vol : volume (brillouinDom m 0 (intLattice d)) = (m : ENNReal) :=
    volume_brillouinDom_intLattice (by omega) m
  have hcb_vol : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ) = (m : ENNReal) := by
    rw [volume_closedBall_eq_unitBallVolume (by omega) 0 hρ_pos.le, hpow,
      ENNReal.ofReal_natCast]
  have hlt := measure_toReal_lt_of_ball_subset_sdiff (by omega) hsub
    Metric.isClosed_closedBall.measurableSet isClosed_brillouinDom.measurableSet
    (hcb_vol ▸ ENNReal.natCast_ne_top _) (hdom_vol ▸ ENNReal.natCast_ne_top _) hδ_pos hball_sub
  rw [hcb_vol, hdom_vol, ENNReal.toReal_natCast] at hlt
  exact lt_irrefl _ hlt

/-- For $d \ge 2$ and $m \ge 1$, some ray direction has cumulative domain radius strictly above
$(m / \nu_d)^{1/d}$. -/
theorem exists_ballRadius_lt_domRayRadius {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) :
    ∃ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ((m : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) < domRayRadius m (intLattice d) u := by
  let ρ : ℝ := ((m : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos
    (div_pos (Nat.cast_pos.2 hm) (unitBallVolume_pos d)) _
  have hpow : unitBallVolume d * ρ ^ d = (m : ℝ) := by
    have hdiv : 0 ≤ (m : ℝ) / unitBallVolume d :=
      div_nonneg (Nat.cast_nonneg m) (unitBallVolume_pos d).le
    have hp : ρ ^ d = (m : ℝ) / unitBallVolume d := by
      dsimp [ρ]; rw [one_div, Real.rpow_inv_natCast_pow hdiv (by omega)]
    rw [hp, mul_div_cancel₀ _ (unitBallVolume_pos d).ne']
  by_contra! hall
  have hsub : brillouinDom m 0 (intLattice d) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases eq_or_ne x 0 with rfl | hx0
    · simpa using hρ_pos.le
    · have hxn := norm_pos_iff.2 hx0; let u := ‖x‖⁻¹ • x
      have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hxn.le), inv_mul_cancel₀ hxn.ne']
      have hx_eq : x = ‖x‖ • u := by
        dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
      have hle := (mem_brillouinDom_smul_iff isCoarselyDense_intLattice hm hu hxn.le).1
        (hx_eq ▸ hx)
      exact hle.trans (hall u hu)
  obtain ⟨u₀, hu₀, hne⟩ := exists_domRayRadius_ne hd hm hρ_pos
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀
  have hlt_u₀ : domRayRadius m (intLattice d) u₀ < ρ := (hall u₀ hu₀).lt_of_ne hne
  let r₁ := (domRayRadius m (intLattice d) u₀ + ρ) / 2
  have hr₁_gt : domRayRadius m (intLattice d) u₀ < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt : r₁ < ρ := by dsimp [r₁]; linarith
  have hr₁_pos : 0 < r₁ :=
    (domRayRadius_pos isLocallyFinitePointSet_intLattice isCoarselyDense_intLattice
      zero_mem_intLattice hm hu₀).trans hr₁_gt
  have hopen : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ ∩
      (brillouinDom m 0 (intLattice d))ᶜ) :=
    Metric.isOpen_ball.inter isClosed_brillouinDom.isOpen_compl
  have hr₁_mem : r₁ • u₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ ∩
      (brillouinDom m 0 (intLattice d))ᶜ := by
    refine ⟨?_, fun hmem ↦ ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr₁_pos.le,
        hu₀_norm, mul_one]; exact hr₁_lt
    · have := (mem_brillouinDom_smul_iff isCoarselyDense_intLattice hm hu₀ hr₁_pos.le).1 hmem
      linarith
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.1 hopen (r₁ • u₀) hr₁_mem
  have hball_sub : Metric.ball (r₁ • u₀) δ ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ brillouinDom m 0 (intLattice d) :=
    fun y hy ↦ ⟨Metric.ball_subset_closedBall (hball hy).1, (hball hy).2⟩
  have hdom_vol : volume (brillouinDom m 0 (intLattice d)) = (m : ENNReal) :=
    volume_brillouinDom_intLattice (by omega) m
  have hcb_vol : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ) = (m : ENNReal) := by
    rw [volume_closedBall_eq_unitBallVolume (by omega) 0 hρ_pos.le, hpow,
      ENNReal.ofReal_natCast]
  have hlt := measure_toReal_lt_of_ball_subset_sdiff (by omega) hsub
    isClosed_brillouinDom.measurableSet Metric.isClosed_closedBall.measurableSet
    (hdom_vol ▸ ENNReal.natCast_ne_top _) (hcb_vol ▸ ENNReal.natCast_ne_top _) hδ_pos hball_sub
  rw [hdom_vol, hcb_vol, ENNReal.toReal_natCast] at hlt
  exact lt_irrefl _ hlt

/-- For any bounded perturbation `ψ`, `k ≥ 1`, and unit direction `u`, the point
`domRayRadius k (Set.range ψ) u • u` belongs to `brillouinZone k 0 (Set.range ψ)`. -/
theorem mem_brillouinZone_at_domRayRadius {d k : ℕ} (hk : 1 ≤ k)
    {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} (hψ : IsBoundedPerturbation ψ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    domRayRadius k (Set.range ψ) u • u ∈ brillouinZone k 0 (Set.range ψ) := by
  have hlf := hψ.isLocallyFinitePointSet; have hcd := hψ.isCoarselyDense
  have hr_pos := domRayRadius_pos hlf hcd hψ.1.zero_mem_range hk hu
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hdom := (mem_brillouinDom_smul_iff hcd le_rfl hu hr_pos.le).2 le_rfl
    refine ⟨fun S hS ↦ Nat.le_of_lt_succ (hdom S hS), ⟨∅, by simp⟩⟩
  · rw [mem_brillouinZone_smul_iff hlf hcd hψ.1.zero_mem_range hk2 hu hr_pos.le]
    exact ⟨domRayRadius_mono (Nat.sub_le k 1) hlf hcd hψ.1.zero_mem_range (by omega) hu, le_rfl⟩

/-- Upper bound `r_k < ((k - 1) / ν_d)^(1/d)` for `d ≥ 2` and `k ≥ 2`. -/
theorem zoneMinDist_lt_ballRadius {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    zoneMinDist k 0 (intLattice d) <
      (((k - 1 : ℕ) : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) := by
  obtain ⟨u, hu, hlt⟩ := exists_domRayRadius_lt_ballRadius hd (by omega : 1 ≤ k - 1)
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  have hr_pos := domRayRadius_pos isLocallyFinitePointSet_intLattice isCoarselyDense_intLattice
    zero_mem_intLattice (by omega : 1 ≤ k - 1) hu
  have hmem : domRayRadius (k - 1) (intLattice d) u • u ∈ brillouinZone k 0 (intLattice d) := by
    rw [mem_brillouinZone_smul_iff isLocallyFinitePointSet_intLattice isCoarselyDense_intLattice
      zero_mem_intLattice hk hu hr_pos.le]
    exact ⟨le_rfl, domRayRadius_mono (Nat.sub_le k 1) isLocallyFinitePointSet_intLattice
      isCoarselyDense_intLattice zero_mem_intLattice (by omega) hu⟩
  have hdist : dist (domRayRadius (k - 1) (intLattice d) u • u) 0 =
      domRayRadius (k - 1) (intLattice d) u := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le, hu_norm, mul_one]
  rw [← hdist] at hlt
  exact (zoneMinDist_le_dist hmem).trans_lt hlt

/-- Lower bound `(k / ν_d)^(1/d) < R_k` for `d ≥ 2` and `k ≥ 1`. -/
theorem ballRadius_lt_zoneMaxDist {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) < zoneMaxDist k 0 (intLattice d) := by
  obtain ⟨u, hu, hlt⟩ := exists_ballRadius_lt_domRayRadius hd hk
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  have hr_pos := domRayRadius_pos isLocallyFinitePointSet_intLattice isCoarselyDense_intLattice
    zero_mem_intLattice hk hu
  have hmem := mem_brillouinZone_at_domRayRadius hk (isBoundedPerturbation_intVec d) hu
  rw [range_intVec] at hmem
  have hdist : dist (domRayRadius k (intLattice d) u • u) 0 =
      domRayRadius k (intLattice d) u := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le, hu_norm, mul_one]
  have hle := dist_le_zoneMaxDist (by omega) hk (isBoundedPerturbation_intVec d)
    (range_intVec.symm ▸ hmem)
  rw [range_intVec, hdist] at hle
  exact hlt.trans_le hle

end NonSphericalBoundary

section IntegerLatticeWidth

private lemma card_closedBall_ge_of_mem_brillouinZone {d k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsLocallyFinitePointSet A)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ A) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ brillouinZone k 0 A) :
    k ≤ (A ∩ Metric.closedBall x ‖x‖).ncard := by
  have heq : A ∩ Metric.closedBall x ‖x‖ =
      insert 0 {b ∈ A \ {0} | dist x b ≤ dist x 0} := by
    ext b; simp only [Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_insert_iff,
      Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, dist_zero_right]
    constructor
    · rintro ⟨hbA, hbd⟩
      rcases eq_or_ne b 0 with rfl | hb0
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hbA, hb0⟩, dist_comm x b ▸ hbd⟩
    · rintro (rfl | ⟨⟨hbA, _⟩, hbd⟩)
      · exact ⟨h0, by rw [dist_zero_left]⟩
      · exact ⟨hbA, dist_comm x b ▸ hbd⟩
  have hfin : ({b ∈ A \ {0} | dist x b ≤ dist x 0}).Finite :=
    (hA x (dist x 0)).subset fun b ⟨⟨hbA, _⟩, hbd⟩ ↦
      ⟨hbA, Metric.mem_closedBall.2 (dist_comm x b ▸ hbd)⟩
  have hnot : (0 : EuclideanSpace ℝ (Fin d)) ∉ {b ∈ A \ {0} | dist x b ≤ dist x 0} :=
    fun h ↦ h.1.2 rfl
  have hnc := ((mem_brillouinZone_iff_ncard hA).1 hx).2
  rw [heq, Set.ncard_insert_of_notMem hnot hfin]; omega

private lemma card_ball_lt_of_mem_brillouinZone {d k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsLocallyFinitePointSet A)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ brillouinZone k 0 A) :
    (A ∩ Metric.ball x ‖x‖).ncard ≤ k - 1 := by
  have hsub : A ∩ Metric.ball x ‖x‖ ⊆ {a ∈ A \ {0} | dist x a < dist x 0} := by
    intro a ⟨haA, haB⟩
    rw [Metric.mem_ball, dist_comm] at haB
    refine ⟨⟨haA, ?_⟩, by simpa [dist_zero_right] using haB⟩
    rintro rfl; rw [dist_zero_right] at haB; exact lt_irrefl _ haB
  have hfin : ({a ∈ A \ {0} | dist x a < dist x 0}).Finite :=
    (hA x (dist x 0)).subset fun a ⟨⟨haA, _⟩, hlt⟩ ↦
      ⟨haA, Metric.mem_closedBall.2 (dist_comm x a ▸ hlt.le)⟩
  exact (Set.ncard_le_ncard hsub hfin).trans ((mem_brillouinZone_iff_ncard hA).1 hx).1

/-- For every dimension `d`, the first Brillouin zone of `0` in `ℤᵈ` has minimum distance `0`. -/
@[simp]
theorem zoneMinDist_one_intLattice (d : ℕ) : zoneMinDist 1 0 (intLattice d) = 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ brillouinZone 1 0 (intLattice d) := by
    rw [brillouinZone_one_eq_voronoiCell zero_mem_intLattice]
    exact Metric.self_mem_voronoiCell _ _
  exact le_antisymm (by simpa using zoneMinDist_le_dist h0) (zoneMinDist_nonneg 0 (intLattice d))

/-- Lower bound `(k / ν_d)^(1/d) - √d / 2 < r_k` for `d ≥ 2` and `k ≥ 1`. -/
theorem ballRadius_sub_lt_zoneMinDist {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) - Real.sqrt d / 2 <
      zoneMinDist k 0 (intLattice d) := by
  have hmin := exists_norm_eq_zoneMinDist (by omega) hk (isBoundedPerturbation_intVec d)
  rw [range_intVec] at hmin
  obtain ⟨x, hx, hxn⟩ := hmin
  have hcard : (k : ℝ) ≤ ((intLattice d ∩ Metric.closedBall x ‖x‖).ncard : ℝ) := by
    exact_mod_cast card_closedBall_ge_of_mem_brillouinZone isLocallyFinitePointSet_intLattice
      zero_mem_intLattice hx
  have hlt := hcard.trans_lt (card_intLattice_inter_closedBall_lt hd x (norm_nonneg x))
  rw [← div_lt_iff₀' (unitBallVolume_pos d)] at hlt
  have hdiv_nn : 0 ≤ (k : ℝ) / unitBallVolume d :=
    div_nonneg (Nat.cast_nonneg k) (unitBallVolume_pos d).le
  have hrpow := (rpow_one_div_lt_iff (by omega) (by positivity) hdiv_nn).2 hlt
  linarith

/-- Upper bound `R_k < (k / ν_d)^(1/d) + √d / 2` for `d ≥ 2` and `k ≥ 1`. -/
theorem zoneMaxDist_lt_ballRadius_add {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    zoneMaxDist k 0 (intLattice d) <
      ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) + Real.sqrt d / 2 := by
  have hmax := exists_norm_eq_zoneMaxDist (by omega) hk (isBoundedPerturbation_intVec d)
  rw [range_intVec] at hmax
  obtain ⟨x, hx, hxn⟩ := hmax
  have hr_pos : 0 < ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) :=
    Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.2 hk) (unitBallVolume_pos d)) _
  by_cases hle : ‖x‖ ≤ Real.sqrt d / 2
  · linarith
  · push Not at hle
    have hcard : ((intLattice d ∩ Metric.ball x ‖x‖).ncard : ℝ) < (k : ℝ) := by
      have h1 : ((intLattice d ∩ Metric.ball x ‖x‖).ncard : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast card_ball_lt_of_mem_brillouinZone isLocallyFinitePointSet_intLattice hx
      have h2 : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast Nat.sub_lt hk one_pos
      exact h1.trans_lt h2
    have hlt := (lt_card_intLattice_inter_ball hd x hle).trans hcard
    rw [← lt_div_iff₀' (unitBallVolume_pos d)] at hlt
    have hdiv_nn : 0 ≤ (k : ℝ) / unitBallVolume d :=
      div_nonneg (Nat.cast_nonneg k) (unitBallVolume_pos d).le
    have hrpow := (lt_rpow_one_div_iff (by omega) (sub_pos.2 hle).le hdiv_nn).2 hlt
    linarith

/-- **Theorem (Width for Integer Lattices)**:
for $d \ge 2$ and $k \ge 2$, the minimum distance, maximum distance, and width of
$\mathrm{Zone}_k(0, \mathbb{Z}^d)$ satisfy strict bounds in terms of $\nu_d$ and $\sqrt{d}$. -/
theorem width_for_integer_lattices {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    (((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) - Real.sqrt d / 2 <
        zoneMinDist k 0 (intLattice d) ∧
      zoneMinDist k 0 (intLattice d) <
        (((k - 1 : ℕ) : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ))) ∧
    (((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) < zoneMaxDist k 0 (intLattice d) ∧
      zoneMaxDist k 0 (intLattice d) <
        ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) + Real.sqrt d / 2) ∧
    (((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) -
        (((k - 1 : ℕ) : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) < zoneWidth k 0 (intLattice d) ∧
      zoneWidth k 0 (intLattice d) < Real.sqrt d) := by
  have hr_lo := ballRadius_sub_lt_zoneMinDist hd (by omega : 1 ≤ k)
  have hr_hi := zoneMinDist_lt_ballRadius hd hk
  have hR_lo := ballRadius_lt_zoneMaxDist hd (by omega : 1 ≤ k)
  have hR_hi := zoneMaxDist_lt_ballRadius_add hd (by omega : 1 ≤ k)
  rw [zoneWidth_def]
  exact ⟨⟨hr_lo, hr_hi⟩, ⟨hR_lo, hR_hi⟩, ⟨by linarith, by linarith⟩⟩

/-- Translation-invariant form of `width_for_integer_lattices` at any lattice point
$a \in \mathbb{Z}^d$. -/
theorem width_for_integer_lattices_at {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ intLattice d) :
    (((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) - Real.sqrt d / 2 <
        zoneMinDist k a (intLattice d) ∧
      zoneMinDist k a (intLattice d) <
        (((k - 1 : ℕ) : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ))) ∧
    (((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) < zoneMaxDist k a (intLattice d) ∧
      zoneMaxDist k a (intLattice d) <
        ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) + Real.sqrt d / 2) ∧
    (((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) -
        (((k - 1 : ℕ) : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) < zoneWidth k a (intLattice d) ∧
      zoneWidth k a (intLattice d) < Real.sqrt d) := by
  simpa only [zoneMinDist_intLattice k ha, zoneMaxDist_intLattice k ha,
    zoneWidth_intLattice k ha] using width_for_integer_lattices hd hk

/-- Version of `width_for_integer_lattices` valid for all $d \ge 2$ and $k \ge 1$ (including
$k = 1$, where $r_1 = 0 = (((1 - 1 : \mathbb{N}) : \mathbb{R}) / \nu_d)^{1/d}$). -/
theorem width_for_integer_lattices_of_one_le {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    (((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) - Real.sqrt d / 2 <
        zoneMinDist k 0 (intLattice d) ∧
      zoneMinDist k 0 (intLattice d) ≤
        (((k - 1 : ℕ) : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ))) ∧
    (((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) < zoneMaxDist k 0 (intLattice d) ∧
      zoneMaxDist k 0 (intLattice d) <
        ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) + Real.sqrt d / 2) ∧
    (((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) -
        (((k - 1 : ℕ) : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) < zoneWidth k 0 (intLattice d) ∧
      zoneWidth k 0 (intLattice d) < Real.sqrt d) := by
  have hr_lo := ballRadius_sub_lt_zoneMinDist hd hk
  have hR_lo := ballRadius_lt_zoneMaxDist hd hk
  have hR_hi := zoneMaxDist_lt_ballRadius_add hd hk
  have hr_hi : zoneMinDist k 0 (intLattice d) ≤
      (((k - 1 : ℕ) : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [zoneMinDist_one_intLattice, Nat.sub_self, Nat.cast_zero, zero_div,
        Real.zero_rpow (by positivity)]
    · exact (zoneMinDist_lt_ballRadius hd hk2).le
  rw [zoneWidth_def]
  exact ⟨⟨hr_lo, hr_hi⟩, ⟨hR_lo, hR_hi⟩, ⟨by linarith, by linarith⟩⟩

private lemma norm_finOne (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
    Real.sqrt_sq (abs_nonneg _)]

private lemma mem_intSign_range_of_dist_le {x a : EuclideanSpace ℝ (Fin 1)}
    (haL : a ∈ intLattice 1) (ha0 : a ≠ 0) (hle : dist x a ≤ dist x 0) :
    ∃ n : ℕ, 1 ≤ n ∧
      a = intVec (fun _ : Fin 1 ↦ if 0 ≤ x 0 then (n : ℤ) else -(n : ℤ)) := by
  rw [← range_intVec] at haL; obtain ⟨z, rfl⟩ := haL
  have hz0 : z 0 ≠ 0 := fun h ↦ ha0 (by ext i; rw [Fin.eq_zero i]; simp [h])
  have hsq : (x 0 - (z 0 : ℝ)) ^ 2 ≤ (x 0) ^ 2 := by
    rw [dist_eq_norm, dist_zero_right, norm_finOne, norm_finOne, PiLp.sub_apply,
      intVec_apply] at hle
    exact sq_le_sq.2 hle
  by_cases hx : 0 ≤ x 0
  · have hz_pos : 0 < z 0 := by
      by_contra hle'; push Not at hle'
      have : (z 0 : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (hle'.lt_of_ne hz0)
      nlinarith
    refine ⟨(z 0).toNat, by omega, ?_⟩
    ext i; rw [Fin.eq_zero i]
    simp only [intVec_apply, hx, ↓reduceIte, Int.toNat_of_nonneg hz_pos.le]
  · have hx' : x 0 < 0 := lt_of_not_ge hx
    have hz_neg : z 0 < 0 := by
      by_contra hge; push Not at hge
      have : (1 : ℝ) ≤ (z 0 : ℝ) := by exact_mod_cast hge.lt_of_ne (Ne.symm hz0)
      nlinarith
    refine ⟨(-z 0).toNat, by omega, ?_⟩
    ext i; rw [Fin.eq_zero i]
    simp only [intVec_apply, hx, ↓reduceIte, Int.toNat_of_nonneg (by omega : 0 ≤ -z 0)]
    push_cast; ring

private lemma intLattice_one_closer_ncard_lt (x : EuclideanSpace ℝ (Fin 1)) :
    ({a ∈ intLattice 1 \ {0} | dist x a < dist x 0}).ncard =
      ({n : ℕ | 1 ≤ n ∧ (n : ℝ) < 2 * |x 0|}).ncard := by
  let φ : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦
    intVec (fun _ : Fin 1 ↦ if 0 ≤ x 0 then (n : ℤ) else -(n : ℤ))
  have hφ_inj : Function.Injective φ := fun n₁ n₂ h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp only [φ, intVec_apply] at h0
    split_ifs at h0 <;> have h0' := Int.cast_injective (α := ℝ) h0 <;> omega
  have himg : {a ∈ intLattice 1 \ {0} | dist x a < dist x 0} =
      φ '' {n : ℕ | 1 ≤ n ∧ (n : ℝ) < 2 * |x 0|} := by
    ext a; constructor
    · rintro ⟨⟨haL, ha0⟩, hlt⟩
      obtain ⟨n, hn1, rfl⟩ := mem_intSign_range_of_dist_le haL ha0 hlt.le
      refine ⟨n, ⟨hn1, ?_⟩, rfl⟩
      rw [dist_eq_norm, dist_zero_right, norm_finOne, norm_finOne, PiLp.sub_apply,
        intVec_apply, ← sq_lt_sq] at hlt
      by_cases hx : 0 ≤ x 0
      · simp only [hx, ↓reduceIte, Int.cast_natCast] at hlt
        rw [abs_of_nonneg hx]; nlinarith
      · have hx' : x 0 < 0 := lt_of_not_ge hx
        simp only [hx, ↓reduceIte, Int.cast_neg, Int.cast_natCast] at hlt
        rw [abs_of_neg hx']; nlinarith
    · rintro ⟨n, ⟨hn1, hn_lt⟩, rfl⟩
      have hne0 : φ n ≠ 0 := fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
        simp only [φ, intVec_apply, PiLp.zero_apply] at h0
        have h0z := Int.cast_eq_zero.1 h0
        split_ifs at h0z <;> omega
      refine ⟨⟨intVec_mem_intLattice _, hne0⟩, ?_⟩
      rw [dist_eq_norm, dist_zero_right, norm_finOne, norm_finOne, PiLp.sub_apply]
      dsimp only [φ]; rw [intVec_apply, ← sq_lt_sq]
      have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      by_cases hx : 0 ≤ x 0
      · simp only [hx, ↓reduceIte, Int.cast_natCast]; rw [abs_of_nonneg hx] at hn_lt; nlinarith
      · have hx' : x 0 < 0 := lt_of_not_ge hx
        simp only [hx, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
        rw [abs_of_neg hx'] at hn_lt; nlinarith
  rw [himg, Set.ncard_image_of_injective _ hφ_inj]

private lemma intLattice_one_closer_ncard_le (x : EuclideanSpace ℝ (Fin 1)) :
    ({b ∈ intLattice 1 \ {0} | dist x b ≤ dist x 0}).ncard =
      ({n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ 2 * |x 0|}).ncard := by
  let φ : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦
    intVec (fun _ : Fin 1 ↦ if 0 ≤ x 0 then (n : ℤ) else -(n : ℤ))
  have hφ_inj : Function.Injective φ := fun n₁ n₂ h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp only [φ, intVec_apply] at h0
    split_ifs at h0 <;> have h0' := Int.cast_injective (α := ℝ) h0 <;> omega
  have himg : {b ∈ intLattice 1 \ {0} | dist x b ≤ dist x 0} =
      φ '' {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ 2 * |x 0|} := by
    ext a; constructor
    · rintro ⟨⟨haL, ha0⟩, hle⟩
      obtain ⟨n, hn1, rfl⟩ := mem_intSign_range_of_dist_le haL ha0 hle
      refine ⟨n, ⟨hn1, ?_⟩, rfl⟩
      rw [dist_eq_norm, dist_zero_right, norm_finOne, norm_finOne, PiLp.sub_apply,
        intVec_apply, ← sq_le_sq] at hle
      by_cases hx : 0 ≤ x 0
      · simp only [hx, ↓reduceIte, Int.cast_natCast] at hle
        rw [abs_of_nonneg hx]; nlinarith
      · have hx' : x 0 < 0 := lt_of_not_ge hx
        simp only [hx, ↓reduceIte, Int.cast_neg, Int.cast_natCast] at hle
        rw [abs_of_neg hx']; nlinarith
    · rintro ⟨n, ⟨hn1, hn_le⟩, rfl⟩
      have hne0 : φ n ≠ 0 := fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
        simp only [φ, intVec_apply, PiLp.zero_apply] at h0
        have h0z := Int.cast_eq_zero.1 h0
        split_ifs at h0z <;> omega
      refine ⟨⟨intVec_mem_intLattice _, hne0⟩, ?_⟩
      rw [dist_eq_norm, dist_zero_right, norm_finOne, norm_finOne, PiLp.sub_apply]
      dsimp only [φ]; rw [intVec_apply, ← sq_le_sq]
      have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      by_cases hx : 0 ≤ x 0
      · simp only [hx, ↓reduceIte, Int.cast_natCast]; rw [abs_of_nonneg hx] at hn_le; nlinarith
      · have hx' : x 0 < 0 := lt_of_not_ge hx
        simp only [hx, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
        rw [abs_of_neg hx'] at hn_le; nlinarith
  rw [himg, Set.ncard_image_of_injective _ hφ_inj]

/-- Exact characterization of the $k$-th Brillouin zone of $0$ in $1$ dimension ($k \ge 1$):
$x \in \mathrm{Zone}_k(0, \mathbb{Z})$ iff $(k - 1)/2 \le |x_0| \le k/2$. -/
theorem brillouinZone_intLattice_one {k : ℕ} (hk : 1 ≤ k) (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ brillouinZone k 0 (intLattice 1) ↔
      ((k : ℝ) - 1) / 2 ≤ |x 0| ∧ |x 0| ≤ (k : ℝ) / 2 := by
  rw [mem_brillouinZone_iff_ncard isLocallyFinitePointSet_intLattice,
    intLattice_one_closer_ncard_lt, intLattice_one_closer_ncard_le]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      rcases eq_or_lt_of_le hk with rfl | hk2
      · linarith [abs_nonneg (x 0)]
      · have hsub : {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ 2 * |x 0|} ⊆
            (Finset.Ico 1 (k - 1) : Set ℕ) := fun n ⟨hn1, hn_le⟩ ↦ by
          rw [Finset.mem_coe, Finset.mem_Ico]
          refine ⟨hn1, ?_⟩
          have : (n : ℝ) < (k - 1 : ℕ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
          exact_mod_cast this
        have hle := (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans
          (by rw [Set.ncard_coe_finset, Nat.card_Ico])
        omega
    · by_contra hlt; push Not at hlt
      have hsub : (Finset.Icc 1 k : Set ℕ) ⊆ {n : ℕ | 1 ≤ n ∧ (n : ℝ) < 2 * |x 0|} :=
        fun n hn ↦ by
          rw [Finset.mem_coe, Finset.mem_Icc] at hn
          exact ⟨hn.1, (by exact_mod_cast hn.2 : (n : ℝ) ≤ k).trans_lt (by linarith)⟩
      have hfin : ({n : ℕ | 1 ≤ n ∧ (n : ℝ) < 2 * |x 0|}).Finite :=
        (Set.finite_Iio (Nat.ceil (2 * |x 0|) + 1)).subset fun n ⟨_, hn⟩ ↦
          lt_of_lt_of_le (Nat.lt_ceil.2 hn) (Nat.le_succ _)
      have hle := (Set.ncard_le_ncard hsub hfin).trans h1
      rw [Set.ncard_coe_finset, Nat.card_Icc] at hle; omega
  · rintro ⟨hlo, hhi⟩
    have hsub1 : {n : ℕ | 1 ≤ n ∧ (n : ℝ) < 2 * |x 0|} ⊆ (Finset.Ico 1 k : Set ℕ) :=
      fun n ⟨hn1, hn_lt⟩ ↦ by
        rw [Finset.mem_coe, Finset.mem_Ico]
        exact ⟨hn1, by exact_mod_cast (hn_lt.trans_le (by linarith) : (n : ℝ) < k)⟩
    have hsub2 : (Finset.Icc 1 (k - 1) : Set ℕ) ⊆ {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ 2 * |x 0|} :=
      fun n hn ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at hn
        refine ⟨hn.1, (by exact_mod_cast hn.2 : (n : ℝ) ≤ (k - 1 : ℕ)).trans ?_⟩
        rw [Nat.cast_sub hk, Nat.cast_one]; linarith
    have hfin2 : ({n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ 2 * |x 0|}).Finite :=
      (Set.finite_Iic (Nat.floor (2 * |x 0|))).subset fun n ⟨_, hn⟩ ↦ Nat.le_floor hn
    have hc1 := (Set.ncard_le_ncard hsub1 (Finset.finite_toSet _)).trans_eq
      (by rw [Set.ncard_coe_finset, Nat.card_Ico])
    have hc2 := (Set.ncard_le_ncard hsub2 hfin2).trans_eq'
      (by rw [Set.ncard_coe_finset, Nat.card_Icc])
    exact ⟨hc1, hc2⟩

/-- Exact $1$-dimensional minimum distance: $r_k(0, \mathbb{Z}) = (k - 1) / 2$ for $k \ge 1$. -/
theorem zoneMinDist_intLattice_one {k : ℕ} (hk : 1 ≤ k) :
    zoneMinDist k 0 (intLattice 1) = ((k : ℝ) - 1) / 2 := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ ((k : ℝ) - 1) / 2
  have hx₀ : x₀ ∈ brillouinZone k 0 (intLattice 1) := (brillouinZone_intLattice_one hk x₀).2
    (by have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
        simp [x₀, abs_of_nonneg (by linarith : 0 ≤ ((k : ℝ) - 1) / 2)]; linarith)
  refine le_antisymm ?_ ?_
  · have := zoneMinDist_le_dist hx₀
    rw [dist_zero_right, norm_finOne] at this
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simpa [x₀, abs_of_nonneg (by linarith : 0 ≤ ((k : ℝ) - 1) / 2)] using this
  · rw [zoneMinDist_def]
    refine le_csInf ⟨dist x₀ 0, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only; rw [dist_zero_right, norm_finOne]
    exact ((brillouinZone_intLattice_one hk y).1 hy).1

/-- Exact $1$-dimensional maximum distance: $R_k(0, \mathbb{Z}) = k / 2$ for $k \ge 1$. -/
theorem zoneMaxDist_intLattice_one {k : ℕ} (hk : 1 ≤ k) :
    zoneMaxDist k 0 (intLattice 1) = (k : ℝ) / 2 := by
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (k : ℝ) / 2
  have hx₁ : x₁ ∈ brillouinZone k 0 (intLattice 1) := (brillouinZone_intLattice_one hk x₁).2
    (by have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
        simp [x₁, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) / 2)]; linarith)
  refine le_antisymm ?_ ?_
  · rw [zoneMaxDist_def]
    refine csSup_le ⟨dist x₁ 0, x₁, hx₁, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only; rw [dist_zero_right, norm_finOne]
    exact ((brillouinZone_intLattice_one hk y).1 hy).2
  · have := dist_le_zoneMaxDist le_rfl hk (isBoundedPerturbation_intVec 1)
      (range_intVec.symm ▸ hx₁)
    rw [range_intVec, dist_zero_right, norm_finOne] at this
    simpa [x₁, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) / 2)] using this

/-- Exact $1$-dimensional zone width: $W_k(0, \mathbb{Z}) = 1 / 2$ for $k \ge 1$. -/
theorem zoneWidth_intLattice_one {k : ℕ} (hk : 1 ≤ k) :
    zoneWidth k 0 (intLattice 1) = 1 / 2 := by
  rw [zoneWidth_def, zoneMinDist_intLattice_one hk, zoneMaxDist_intLattice_one hk]; ring

/-- Source erratum witness ( at $k = 1$, $d \ge 2$):
the strict inequality $r_1 < ((1 - 1)/\nu_d)^{1/d}$ fails since both sides equal $0$. -/
theorem not_zoneMinDist_lt_at_one {d : ℕ} (hd : 2 ≤ d) :
    ¬ (zoneMinDist 1 0 (intLattice d) <
      (((1 - 1 : ℕ) : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ))) := by
  rw [zoneMinDist_one_intLattice, Nat.sub_self, Nat.cast_zero, zero_div,
    Real.zero_rpow (by positivity)]
  exact lt_irrefl 0

/-- Source erratum witness ( at $d = 1$):
at $d = 1$ and $k \ge 1$, all four strict lower/upper bounds on $r_k$, $R_k$ lower, and $W_k$
lower attain exact equality, so strict `<` fails. -/
theorem not_strict_width_bounds_intLattice_one_dim {k : ℕ} (hk : 1 ≤ k) :
    ¬ (((k : ℝ) / unitBallVolume 1) ^ (1 / (1 : ℝ)) - Real.sqrt 1 / 2 <
        zoneMinDist k 0 (intLattice 1)) ∧
    ¬ (zoneMinDist k 0 (intLattice 1) <
        (((k - 1 : ℕ) : ℝ) / unitBallVolume 1) ^ (1 / (1 : ℝ))) ∧
    ¬ (((k : ℝ) / unitBallVolume 1) ^ (1 / (1 : ℝ)) < zoneMaxDist k 0 (intLattice 1)) ∧
    ¬ (((k : ℝ) / unitBallVolume 1) ^ (1 / (1 : ℝ)) -
        (((k - 1 : ℕ) : ℝ) / unitBallVolume 1) ^ (1 / (1 : ℝ)) <
          zoneWidth k 0 (intLattice 1)) := by
  simp only [unitBallVolume_one, Nat.cast_one, div_one, Real.rpow_one, Real.sqrt_one,
    Nat.cast_sub hk, zoneMinDist_intLattice_one hk,
    zoneMaxDist_intLattice_one hk, zoneWidth_intLattice_one hk]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end IntegerLatticeWidth

section PerturbedLatticeWidth

private lemma card_intLattice_closedBall_ge_perturbed {d k : ℕ}
    {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} (hψ : IsBoundedPerturbation ψ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ brillouinZone k 0 (Set.range ψ)) :
    k ≤ (intLattice d ∩ Metric.closedBall x (‖x‖ + perturbationMagnitude ψ)).ncard := by
  have h1 := card_closedBall_ge_of_mem_brillouinZone hψ.isLocallyFinitePointSet
    hψ.1.zero_mem_range hx
  let T : Set (Fin d → ℤ) := {a | ψ a ∈ Metric.closedBall x ‖x‖}
  have himg_ψ : ψ '' T = Set.range ψ ∩ Metric.closedBall x ‖x‖ := by
    ext y; constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, rfl⟩, ha⟩
    · rintro ⟨⟨a, rfl⟩, hy⟩; exact ⟨a, hy, rfl⟩
  have himg_int : intVec '' T ⊆
      intLattice d ∩ Metric.closedBall x (‖x‖ + perturbationMagnitude ψ) := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨intVec_mem_intLattice a, Metric.mem_closedBall.2 ?_⟩
    have htri := dist_triangle (intVec a) (ψ a) x
    have ha' := Metric.mem_closedBall.1 ha
    linarith [dist_intVec_le_perturbationMagnitude hψ a]
  have hfin := isLocallyFinitePointSet_intLattice x (‖x‖ + perturbationMagnitude ψ)
  rw [← himg_ψ, Set.ncard_image_of_injective T hψ.1.1,
    ← Set.ncard_image_of_injective T intVec_injective] at h1
  exact h1.trans (Set.ncard_le_ncard himg_int hfin)

private lemma card_intLattice_ball_lt_perturbed {d k : ℕ}
    {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} (hψ : IsBoundedPerturbation ψ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ brillouinZone k 0 (Set.range ψ)) :
    (intLattice d ∩ Metric.ball x (‖x‖ - perturbationMagnitude ψ)).ncard ≤ k - 1 := by
  have h1 := card_ball_lt_of_mem_brillouinZone hψ.isLocallyFinitePointSet hx
  let T : Set (Fin d → ℤ) :=
    {a | intVec a ∈ Metric.ball x (‖x‖ - perturbationMagnitude ψ)}
  have himg_int : intVec '' T = intLattice d ∩ Metric.ball x (‖x‖ - perturbationMagnitude ψ) := by
    ext y; constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨intVec_mem_intLattice a, ha⟩
    · rintro ⟨haL, hy⟩; rw [← range_intVec] at haL; obtain ⟨a, rfl⟩ := haL; exact ⟨a, hy, rfl⟩
  have himg_ψ : ψ '' T ⊆ Set.range ψ ∩ Metric.ball x ‖x‖ := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨⟨a, rfl⟩, Metric.mem_ball.2 ?_⟩
    have htri := dist_triangle (ψ a) (intVec a) x
    have ha' := Metric.mem_ball.1 ha
    rw [dist_comm (ψ a) (intVec a)] at htri
    linarith [dist_intVec_le_perturbationMagnitude hψ a]
  have hfin : (Set.range ψ ∩ Metric.ball x ‖x‖).Finite :=
    (hψ.isLocallyFinitePointSet x ‖x‖).subset
      (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall)
  rw [← himg_int, Set.ncard_image_of_injective T intVec_injective,
    ← Set.ncard_image_of_injective T hψ.1.1]
  exact (Set.ncard_le_ncard himg_ψ hfin).trans h1

/-- Lower bound `(k / ν_d)^(1/d) - √d / 2 - τ < r_k(0)` for `d ≥ 2`, `k ≥ 1`. -/
theorem zoneMinDist_gt_perturbed {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} (hψ : IsBoundedPerturbation ψ) :
    ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) - Real.sqrt d / 2 -
      perturbationMagnitude ψ < zoneMinDist k 0 (Set.range ψ) := by
  obtain ⟨x, hx, hxn⟩ := exists_norm_eq_zoneMinDist (by omega) hk hψ
  have hτ := perturbationMagnitude_nonneg hψ
  have hcard : (k : ℝ) ≤
      ((intLattice d ∩ Metric.closedBall x (‖x‖ + perturbationMagnitude ψ)).ncard : ℝ) := by
    exact_mod_cast card_intLattice_closedBall_ge_perturbed hψ hx
  have hlt := hcard.trans_lt
    (card_intLattice_inter_closedBall_lt hd x (add_nonneg (norm_nonneg x) hτ))
  rw [← div_lt_iff₀' (unitBallVolume_pos d)] at hlt
  have hdiv_nn : 0 ≤ (k : ℝ) / unitBallVolume d :=
    div_nonneg (Nat.cast_nonneg k) (unitBallVolume_pos d).le
  have hrpow := (rpow_one_div_lt_iff (by omega)
    (by linarith [Real.sqrt_nonneg d, norm_nonneg x]) hdiv_nn).2 hlt
  linarith

/-- Upper bound `R_k(0) < (k / ν_d)^(1/d) + √d / 2 + τ` for `d ≥ 2`, `k ≥ 1`. -/
theorem zoneMaxDist_lt_perturbed {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} (hψ : IsBoundedPerturbation ψ) :
    zoneMaxDist k 0 (Set.range ψ) <
      ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) + Real.sqrt d / 2 +
        perturbationMagnitude ψ := by
  obtain ⟨x, hx, hxn⟩ := exists_norm_eq_zoneMaxDist (by omega) hk hψ
  have hr_pos : 0 < ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) :=
    Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.2 hk) (unitBallVolume_pos d)) _
  by_cases hle : ‖x‖ - perturbationMagnitude ψ ≤ Real.sqrt d / 2
  · linarith
  · push Not at hle
    have hcard : ((intLattice d ∩ Metric.ball x (‖x‖ - perturbationMagnitude ψ)).ncard : ℝ) <
        (k : ℝ) := by
      have h1 : ((intLattice d ∩ Metric.ball x (‖x‖ - perturbationMagnitude ψ)).ncard : ℝ) ≤
          ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast card_intLattice_ball_lt_perturbed hψ hx
      have h2 : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast Nat.sub_lt hk one_pos
      exact h1.trans_lt h2
    have hlt := (lt_card_intLattice_inter_ball hd x hle).trans hcard
    rw [← lt_div_iff₀' (unitBallVolume_pos d)] at hlt
    have hdiv_nn : 0 ≤ (k : ℝ) / unitBallVolume d :=
      div_nonneg (Nat.cast_nonneg k) (unitBallVolume_pos d).le
    have hrpow := (lt_rpow_one_div_iff (by omega) (sub_pos.2 hle).le hdiv_nn).2 hlt
    linarith

/-- **Theorem (Width for Perturbed Integer Lattices)**: for $d \ge 2$, $k \ge 1$, and any bounded
perturbation $\psi$ of $\mathbb{Z}^d$ with magnitude $\tau$, the minimum distance, maximum
distance, and width satisfy strict inequalities. -/
theorem width_for_perturbed_integer_lattices {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} (hψ : IsBoundedPerturbation ψ) :
    let τ := perturbationMagnitude ψ
    ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) - Real.sqrt d / 2 - τ <
        zoneMinDist k 0 (Set.range ψ) ∧
      zoneMinDist k 0 (Set.range ψ) < zoneMaxDist k 0 (Set.range ψ) ∧
      zoneMaxDist k 0 (Set.range ψ) <
        ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) + Real.sqrt d / 2 + τ ∧
      zoneWidth k 0 (Set.range ψ) < Real.sqrt d + 2 * τ := by
  have hlo := zoneMinDist_gt_perturbed hd hk hψ
  have hsep := zoneMinDist_lt_zoneMaxDist (by omega) hk hψ
  have hhi := zoneMaxDist_lt_perturbed hd hk hψ
  rw [zoneWidth_def]
  exact ⟨hlo, hsep, hhi, by linarith⟩

/-- Non-strict version of `width_for_perturbed_integer_lattices` valid for all $d \ge 1$ and
$k \ge 1$ (including $d = 1$). -/
theorem width_for_perturbed_integer_lattices_one_le {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} (hψ : IsBoundedPerturbation ψ) :
    let τ := perturbationMagnitude ψ
    ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) - Real.sqrt d / 2 - τ ≤
        zoneMinDist k 0 (Set.range ψ) ∧
      zoneMinDist k 0 (Set.range ψ) < zoneMaxDist k 0 (Set.range ψ) ∧
      zoneMaxDist k 0 (Set.range ψ) ≤
        ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) + Real.sqrt d / 2 + τ ∧
      zoneWidth k 0 (Set.range ψ) ≤ Real.sqrt d + 2 * τ := by
  have hτ := perturbationMagnitude_nonneg hψ
  have hdiv_nn : 0 ≤ (k : ℝ) / unitBallVolume d :=
    div_nonneg (Nat.cast_nonneg k) (unitBallVolume_pos d).le
  have hlo : ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) - Real.sqrt d / 2 -
      perturbationMagnitude ψ ≤ zoneMinDist k 0 (Set.range ψ) := by
    obtain ⟨x, hx, hxn⟩ := exists_norm_eq_zoneMinDist hd hk hψ
    have hcard : (k : ℝ) ≤
        ((intLattice d ∩ Metric.closedBall x (‖x‖ + perturbationMagnitude ψ)).ncard : ℝ) := by
      exact_mod_cast card_intLattice_closedBall_ge_perturbed hψ hx
    have hle := hcard.trans
      (card_intLattice_inter_closedBall_le hd x (add_nonneg (norm_nonneg x) hτ))
    rw [← div_le_iff₀' (unitBallVolume_pos d)] at hle
    have hrpow := (rpow_one_div_le_iff hd
      (by linarith [Real.sqrt_nonneg d, norm_nonneg x]) hdiv_nn).2 hle
    linarith
  have hhi : zoneMaxDist k 0 (Set.range ψ) ≤
      ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) + Real.sqrt d / 2 +
        perturbationMagnitude ψ := by
    obtain ⟨x, hx, hxn⟩ := exists_norm_eq_zoneMaxDist hd hk hψ
    have hr_nonneg : 0 ≤ ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) :=
      Real.rpow_nonneg hdiv_nn _
    by_cases hle : ‖x‖ - perturbationMagnitude ψ < Real.sqrt d / 2
    · linarith
    · push Not at hle
      have hcard : ((intLattice d ∩ Metric.ball x (‖x‖ - perturbationMagnitude ψ)).ncard : ℝ) ≤
          (k : ℝ) := by
        have h1 : ((intLattice d ∩ Metric.ball x (‖x‖ - perturbationMagnitude ψ)).ncard : ℝ) ≤
            ((k - 1 : ℕ) : ℝ) := by
          exact_mod_cast card_intLattice_ball_lt_perturbed hψ hx
        have h2 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        exact h1.trans h2
      have hle2 := (le_card_intLattice_inter_ball hd x hle).trans hcard
      rw [← le_div_iff₀' (unitBallVolume_pos d)] at hle2
      have hrpow := (le_rpow_one_div_iff hd (sub_nonneg.2 hle) hdiv_nn).2 hle2
      linarith
  have hsep := zoneMinDist_lt_zoneMaxDist hd hk hψ
  rw [zoneWidth_def]
  exact ⟨hlo, hsep, hhi, by linarith⟩

/-- Source erratum witness ( at $d = 1$,
$\tau = 0$, $\psi = \mathrm{intVec}$): the strict lower bound fails in dimension $1$. -/
theorem not_strict_perturbed_lower_bound_one_dim {k : ℕ} (hk : 1 ≤ k) :
    ¬ (((k : ℝ) / unitBallVolume 1) ^ (1 / (1 : ℝ)) - Real.sqrt 1 / 2 -
        perturbationMagnitude (intVec (d := 1)) <
          zoneMinDist k 0 (Set.range (intVec (d := 1)))) := by
  rw [range_intVec, perturbationMagnitude_intVec]
  simpa only [sub_zero] using (not_strict_width_bounds_intLattice_one_dim hk).1

end PerturbedLatticeWidth

section CutoffZones

/-- The closed integer square cutoff $[-m, m]^2 \cap \mathbb{Z}^2$. -/
def intCubeCutoff (m : ℕ) : Set (Fin 2 → ℤ) :=
  {a | ∀ i : Fin 2, |(a i : ℤ)| ≤ (m : ℤ)}

/-- Definitional unfolding of `intCubeCutoff`. -/
lemma intCubeCutoff_def (m : ℕ) :
    intCubeCutoff m = {a | ∀ i : Fin 2, |(a i : ℤ)| ≤ (m : ℤ)} := by rfl

/-- Membership characterization for `intCubeCutoff`. -/
@[simp, grind =]
theorem mem_intCubeCutoff_iff {m : ℕ} {a : Fin 2 → ℤ} :
    a ∈ intCubeCutoff m ↔ ∀ i : Fin 2, |(a i : ℤ)| ≤ (m : ℤ) := by rfl

/-- The truncated perturbed point set
$\psi([-m, m]^2 \cap \mathbb{Z}^2) \subseteq \mathbb{R}^2$. -/
def perturbedCutoffSet (ψ : (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ψ '' intCubeCutoff m

/-- Definitional unfolding of `perturbedCutoffSet`. -/
lemma perturbedCutoffSet_def (ψ : (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    perturbedCutoffSet ψ m = ψ '' intCubeCutoff m := by rfl

/-- Membership characterization for `perturbedCutoffSet`. -/
@[simp, grind =]
theorem mem_perturbedCutoffSet_iff {ψ : (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin 2)} {m : ℕ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ perturbedCutoffSet ψ m ↔ ∃ a ∈ intCubeCutoff m, ψ a = x := by rfl

/-- If `ψ` has perturbation strength `τ`, then `perturbationMagnitude ψ ≤ √d * τ`. -/
theorem perturbationMagnitude_le_of_hasPerturbationStrength {d : ℕ}
    {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} {τ : ℝ}
    (hψ : HasPerturbationStrength ψ τ) :
    perturbationMagnitude ψ ≤ Real.sqrt d * τ := by
  rw [perturbationMagnitude_def]
  refine csSup_le ⟨0, 0, by simp [hψ.1.2]⟩ ?_
  rintro _ ⟨a, rfl⟩
  dsimp only
  by_cases ha : a = 0
  · subst ha; rw [intVec_zero, hψ.1.2, dist_self]; exact mul_nonneg (Real.sqrt_nonneg d) hψ.2.1
  · have hsq : dist (intVec a) (ψ a) ^ 2 ≤ (Real.sqrt d * τ) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg d)]
      calc ∑ i : Fin d, ‖(intVec a - ψ a) i‖ ^ 2
          = ∑ i : Fin d, |ψ a i - (a i : ℝ)| ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
            simp only [PiLp.sub_apply, intVec_apply, Real.norm_eq_abs, sq_abs, abs_sub_comm]
        _ ≤ ∑ _i : Fin d, τ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have := hψ.2.2 a ha i; gcongr
        _ = (d : ℝ) * τ ^ 2 := by simp
    nlinarith [dist_nonneg (x := intVec a) (y := ψ a), mul_nonneg (Real.sqrt_nonneg d) hψ.2.1]

/-- **Lemma (#Correct Brillouin Zones)**:
for $m \in \mathbb{N}$, $k \ge 1$, and a perturbation $\psi : \mathbb{Z}^2 \to \mathbb{R}^2$ of
strength $\tau$, if $0 \le m + 1 - \sqrt{2} - (2\sqrt{2} + 1)\tau$ (which forces $m \ge 1$) and
$k < \frac{\pi}{4}[m + 1 - \sqrt{2} - (2\sqrt{2} + 1)\tau]^2$, then the $k$-th Brillouin zone
of $0$ relative to the cutoff set $\psi([-m, m]^2 \cap \mathbb{Z}^2)$ equals the $k$-th
Brillouin zone of $0$ relative to $\psi(\mathbb{Z}^2)$. -/
theorem correct_Brillouin_zones {m k : ℕ} (hk : 1 ≤ k)
    {ψ : (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin 2)} {τ : ℝ}
    (hψ : HasPerturbationStrength ψ τ)
    (hnonneg : 0 ≤ (m : ℝ) + 1 - Real.sqrt 2 - (2 * Real.sqrt 2 + 1) * τ)
    (hk_lt : (k : ℝ) <
      (Real.pi / 4) * ((m : ℝ) + 1 - Real.sqrt 2 - (2 * Real.sqrt 2 + 1) * τ) ^ 2) :
    brillouinZone k 0 (perturbedCutoffSet ψ m) = brillouinZone k 0 (Set.range ψ) := by
  have hψb := hψ.isBoundedPerturbation
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hR_cut_pos : 0 < ((m : ℝ) + 1 - τ) / 2 := by nlinarith [hψ.2.1, hsq2]
  let Rcut : ℝ := ((m : ℝ) + 1 - τ) / 2
  have hfar : ∀ b ∉ intCubeCutoff m, 2 * Rcut ≤ ‖ψ b‖ := fun b hb ↦ by
    rw [mem_intCubeCutoff_iff] at hb; push Not at hb; obtain ⟨i, hi⟩ := hb
    have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hi; omega
    have hbi_ge : (m : ℝ) + 1 ≤ |(b i : ℝ)| := by exact_mod_cast Int.add_one_le_of_lt hi
    have hstr := hψ.2.2 b hb0 i
    have htri := abs_sub_abs_le_abs_sub (b i : ℝ) (ψ b i)
    rw [abs_sub_comm] at htri
    have hnorm : |ψ b i| ≤ ‖ψ b‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ψ b) i
    dsimp [Rcut]; linarith
  have hno_closer : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ < Rcut →
      ∀ b ∉ intCubeCutoff m, dist x 0 < dist x (ψ b) := fun x hx b hb ↦ by
    have htri : dist (ψ b) 0 ≤ dist (ψ b) x + dist x 0 := dist_triangle _ _ _
    rw [dist_zero_right, dist_zero_right, dist_comm (ψ b) x] at htri
    rw [dist_zero_right]; linarith [hfar b hb]
  have hagree : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ < Rcut →
      (x ∈ brillouinZone k 0 (perturbedCutoffSet ψ m) ↔
        x ∈ brillouinZone k 0 (Set.range ψ)) := fun x hx ↦ by
    have hsub_cut : perturbedCutoffSet ψ m ⊆ Set.range ψ := by
      rintro _ ⟨b, _, rfl⟩; exact ⟨b, rfl⟩
    have heq_lt : {a ∈ perturbedCutoffSet ψ m \ {0} | dist x a < dist x 0} =
        {a ∈ Set.range ψ \ {0} | dist x a < dist x 0} := by
      ext a; refine ⟨fun ⟨⟨ha, ha0⟩, hlt⟩ ↦ ⟨⟨hsub_cut ha, ha0⟩, hlt⟩, ?_⟩
      rintro ⟨⟨⟨b, rfl⟩, hb0⟩, hlt⟩
      refine ⟨⟨⟨b, ?_, rfl⟩, hb0⟩, hlt⟩
      by_contra hb_not; exact (hno_closer x hx b hb_not).not_gt hlt
    have heq_le : {b ∈ perturbedCutoffSet ψ m \ {0} | dist x b ≤ dist x 0} =
        {b ∈ Set.range ψ \ {0} | dist x b ≤ dist x 0} := by
      ext a; refine ⟨fun ⟨⟨ha, ha0⟩, hle⟩ ↦ ⟨⟨hsub_cut ha, ha0⟩, hle⟩, ?_⟩
      rintro ⟨⟨⟨b, rfl⟩, hb0⟩, hle⟩
      refine ⟨⟨⟨b, ?_, rfl⟩, hb0⟩, hle⟩
      by_contra hb_not; exact (hno_closer x hx b hb_not).not_ge hle
    have hlf_cut : IsLocallyFinitePointSet (perturbedCutoffSet ψ m) :=
      hψb.isLocallyFinitePointSet.subset hsub_cut
    rw [mem_brillouinZone_iff_ncard hlf_cut,
      mem_brillouinZone_iff_ncard hψb.isLocallyFinitePointSet, heq_lt, heq_le]
  have hRmax_lt : zoneMaxDist k 0 (Set.range ψ) < Rcut := by
    let S : ℝ := (m : ℝ) + 1 - Real.sqrt 2 - (2 * Real.sqrt 2 + 1) * τ
    have hM := (width_for_perturbed_integer_lattices (by norm_num : 2 ≤ 2) hk hψb).2.2.1
    have hτ_le := perturbationMagnitude_le_of_hasPerturbationStrength hψ
    have hdiv_nn : 0 ≤ (k : ℝ) / unitBallVolume 2 :=
      div_nonneg (Nat.cast_nonneg k) (unitBallVolume_pos 2).le
    have hrad_lt : ((k : ℝ) / unitBallVolume 2) ^ (1 / ((2 : ℕ) : ℝ)) < S / 2 := by
      rw [rpow_one_div_lt_iff (by norm_num) (by dsimp [S]; linarith) hdiv_nn,
        unitBallVolume_two, div_lt_iff₀ Real.pi_pos]
      dsimp [S] at hk_lt ⊢; linarith
    norm_num at hM hτ_le hrad_lt
    dsimp [Rcut, S] at hrad_lt ⊢; linarith
  ext x; constructor
  · intro hx_cut
    suffices hx_norm : ‖x‖ < Rcut from (hagree x hx_norm).1 hx_cut
    by_contra hx_ge; push Not at hx_ge
    let r : ℝ := (zoneMaxDist k 0 (Set.range ψ) + Rcut) / 2
    have hRmax_pos : 0 < zoneMaxDist k 0 (Set.range ψ) :=
      (zoneMinDist_nonneg 0 _).trans_lt (zoneMinDist_lt_zoneMaxDist (by norm_num) hk hψb)
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hr_gt : zoneMaxDist k 0 (Set.range ψ) < r := by dsimp [r]; linarith
    have hr_lt : r < Rcut := by dsimp [r]; linarith
    have hx_pos : 0 < ‖x‖ := hr_pos.trans_le (hr_lt.le.trans hx_ge)
    let u := ‖x‖⁻¹ • x
    have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
    have hdom_le : domRayRadius k (Set.range ψ) u ≤ zoneMaxDist k 0 (Set.range ψ) := by
      have hmem := mem_brillouinZone_at_domRayRadius hk hψb hu
      have hd_pos := domRayRadius_pos hψb.isLocallyFinitePointSet hψb.isCoarselyDense
        hψ.1.zero_mem_range hk hu
      have hle := dist_le_zoneMaxDist (by norm_num) hk hψb hmem
      rwa [dist_zero_right, norm_smul, Real.norm_of_nonneg hd_pos.le, hu_norm, mul_one] at hle
    have hnot_dom : r • u ∉ brillouinDom k 0 (Set.range ψ) := fun hmem ↦ by
      have := (mem_brillouinDom_smul_iff hψb.isCoarselyDense hk hu hr_pos.le).1 hmem
      linarith
    rw [mem_brillouinDom_iff] at hnot_dom; push Not at hnot_dom
    obtain ⟨S, hS_sub, hS_card⟩ := hnot_dom
    have hru_norm : ‖r • u‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hu_norm, mul_one]
    have hx_eq : x = ‖x‖ • u := by
      dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
    have hS_cut : (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        {a ∈ perturbedCutoffSet ψ m \ {0} | dist x a < dist x 0} := by
      intro a ha; have ha' := hS_sub ha
      obtain ⟨b, rfl⟩ := ha'.1.1
      have hb_in : b ∈ intCubeCutoff m := by
        by_contra hb_not
        have hnc := hno_closer (r • u) (hru_norm.symm ▸ hr_lt) b hb_not
        exact hnc.not_gt ha'.2
      have ha_lt : dist (r • u) (ψ b) < r := by
        simpa [dist_zero_right, hru_norm] using ha'.2
      have hcross := (dist_smul_lt_iff_rayCrossing_lt hu_norm hr_pos ha'.1.2).1 ha_lt
      have hlt_x : dist (‖x‖ • u) (ψ b) < ‖x‖ :=
        (dist_smul_lt_iff_rayCrossing_lt hu_norm hx_pos ha'.1.2).2
          ⟨hcross.1, hcross.2.trans_le (hr_lt.le.trans hx_ge)⟩
      refine ⟨⟨⟨b, hb_in, rfl⟩, ha'.1.2⟩, ?_⟩
      rw [dist_zero_right, hx_eq, norm_smul, Real.norm_of_nonneg hx_pos.le, hu_norm, mul_one]
      exact hlt_x
    have hle := hx_cut.1 S hS_cut; omega
  · intro hx_full
    have hx_norm : ‖x‖ < Rcut := by
      have hle := dist_le_zoneMaxDist (by norm_num) hk hψb hx_full
      rw [dist_zero_right] at hle
      exact hle.trans_lt hRmax_lt
    exact (hagree x hx_norm).2 hx_full

/-- Source erratum witness: without the nonnegativity
guard $0 \le m + 1 - \sqrt{2} - (2\sqrt{2} + 1)\tau$, the squared condition holds vacuously at
$m = 1$, $\tau = 2$, $k = 1$ while the conclusion fails. -/
theorem not_correct_Brillouin_zones_without_nonneg :
    let m : ℕ := 1; let τ : ℝ := 2; let k : ℕ := 1
    let a₂ : Fin 2 → ℤ := fun i ↦ if i = 0 then 2 else 0
    let ψ : (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin 2) := fun a ↦
      if a = a₂ then WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else 0)
      else intVec a
    HasPerturbationStrength ψ τ ∧
      (k : ℝ) < (Real.pi / 4) * ((m : ℝ) + 1 - Real.sqrt 2 - (2 * Real.sqrt 2 + 1) * τ) ^ 2 ∧
      brillouinZone k 0 (perturbedCutoffSet ψ m) ≠ brillouinZone k 0 (Set.range ψ) := by
  intro m τ k a₂ ψ
  have ha₂0 : a₂ ≠ 0 := fun h ↦ by
    have := congrFun h 0; simp [a₂] at this
  have hψ0 : ψ 0 = 0 := by simp [ψ, ha₂0.symm]
  have hψ_inj : Function.Injective ψ := fun a b hab ↦ by
    have hnot_int : ∀ c : Fin 2 → ℤ, ψ a₂ ≠ intVec c := fun c heq ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      simp only [ψ, ↓reduceIte, intVec_apply] at h0
      have : (1 : ℤ) = 2 * c 0 := by
        exact_mod_cast (by linarith : (1 : ℝ) = 2 * (c 0 : ℝ))
      omega
    dsimp only [ψ] at hab; split_ifs at hab with ha hb
    · exact ha.trans hb.symm
    · exact absurd hab (hnot_int b)
    · exact absurd hab.symm (hnot_int a)
    · exact intVec_injective hab
  have hstr : HasPerturbationStrength ψ τ := by
    refine ⟨⟨hψ_inj, hψ0⟩, by norm_num, fun a _ i ↦ ?_⟩
    by_cases ha : a = a₂
    · subst ha; fin_cases i
      · simp [ψ, a₂, τ]; norm_num
      · simp [ψ, a₂, τ]
    · simp [ψ, ha, τ]
  have hk_lt : (k : ℝ) <
      (Real.pi / 4) * ((m : ℝ) + 1 - Real.sqrt 2 - (2 * Real.sqrt 2 + 1) * τ) ^ 2 := by
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hexpr : ((m : ℝ) + 1 - Real.sqrt 2 - (2 * Real.sqrt 2 + 1) * τ) ^ 2 = 50 := by
      dsimp [m, τ]; ring_nf; rw [Real.sq_sqrt zero_le_two]; norm_num
    rw [hexpr]; dsimp [k]; norm_num; linarith
  have hne : brillouinZone k 0 (perturbedCutoffSet ψ m) ≠ brillouinZone k 0 (Set.range ψ) := by
    let x : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (3 / 10 : ℝ) else 0
    have hx_in : x ∈ brillouinZone k 0 (perturbedCutoffSet ψ m) := by
      rw [mem_brillouinZone_iff]; refine ⟨fun S hS ↦ ?_, ⟨∅, by dsimp [k]; simp⟩⟩
      dsimp [k]; rw [Nat.le_zero, Finset.card_eq_zero]
      refine Finset.eq_empty_of_forall_notMem fun y hy ↦ ?_
      have hy' := hS hy
      obtain ⟨a, ha_cut, rfl⟩ := (mem_perturbedCutoffSet_iff.1 hy'.1.1)
      have ha_ne : a ≠ a₂ := fun h ↦ by
        have h0 := (mem_intCubeCutoff_iff.1 ha_cut) 0; rw [h] at h0; simp [a₂, m] at h0
      have hψa : ψ a = intVec a := by simp [ψ, ha_ne]
      rw [hψa] at hy'
      have h0 : dist x 0 ^ 2 = 9 / 100 := by
        rw [dist_zero_right, EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
        simp [x]; norm_num
      have hnn1 : 0 ≤ dist x (intVec a) := dist_nonneg
      have hnn2 : 0 ≤ dist x 0 := dist_nonneg
      have hdist_sq : dist x (intVec a) ^ 2 < dist x 0 ^ 2 := by nlinarith [hy'.2]
      rw [h0, dist_eq_norm, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two] at hdist_sq
      simp only [PiLp.sub_apply, intVec_apply, Real.norm_eq_abs, sq_abs, x, ↓reduceIte,
        Fin.isValue, show (1 : Fin 2) ≠ 0 by decide] at hdist_sq
      have h10 : |(a 0 : ℤ)| ≤ 1 := by simpa [m] using mem_intCubeCutoff_iff.1 ha_cut 0
      have h11 : |(a 1 : ℤ)| ≤ 1 := by simpa [m] using mem_intCubeCutoff_iff.1 ha_cut 1
      rw [abs_le] at h10 h11
      have ha_cases : a 0 = -1 ∨ a 0 = 0 ∨ a 0 = 1 := by omega
      have hb_cases : a 1 = -1 ∨ a 1 = 0 ∨ a 1 = 1 := by omega
      rcases ha_cases with h0' | h0' | h0' <;> rcases hb_cases with h1' | h1' | h1' <;>
        (simp only [h0', h1'] at hdist_sq; norm_num at hdist_sq)
    have hx_out : x ∉ brillouinZone k 0 (Set.range ψ) := fun hx ↦ by
      have hne0 : ψ a₂ ≠ 0 := fun h ↦ by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
        simp [ψ] at this
      have hlt : dist x (ψ a₂) < dist x 0 := by
        have hsq : dist x (ψ a₂) ^ 2 < dist x 0 ^ 2 := by
          rw [dist_eq_norm, dist_zero_right, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            Fin.sum_univ_two, Fin.sum_univ_two]
          simp [x, ψ]; norm_num
        have hnn1 : 0 ≤ dist x (ψ a₂) := dist_nonneg
        have hnn2 : 0 ≤ dist x 0 := dist_nonneg
        nlinarith
      have hcard := hx.1 {ψ a₂} fun y hy ↦ by
        rw [Finset.mem_coe, Finset.mem_singleton] at hy; subst hy
        exact ⟨⟨⟨a₂, rfl⟩, hne0⟩, hlt⟩
      dsimp [k] at hcard; norm_num at hcard
    intro heq; rw [heq] at hx_in; exact hx_out hx_in
  exact ⟨hstr, hk_lt, hne⟩

end CutoffZones

end Papers.arxiv_2204_01077

end
