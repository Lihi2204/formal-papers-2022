module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raoul Müller, Anita Schöbel, Dominic
   Schuhmacher, "Location problems with cutoff", arXiv:2203.00910 (v1),
   https://arxiv.org/abs/2203.00910. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Free
public import Papers.arxiv_2203_00910.Defs

/-!
# Planar Norm-Ball Geometry: Sphere Intersections and Sliding-Ball Localization

This module proves the two-dimensional geometric foundations underlying Drezner's planar
candidate-set reduction (`arXiv:2203.00910v1`, Sections 3.1 and 5):

* Two-sphere intersection bound (`sphereInter_no_three_distinct`,
  `sphereInter_finite_and_ncard_le_two`, `sphereInterFinset`): in any 2D strictly convex real
  normed space (`Module.finrank ℝ E = 2`, `[StrictConvexSpace ℝ E]`), the intersection of two
  spheres of radius $r > 0$ around distinct centers $p_1 \ne p_2$ contains at most two points.
* Two-dimensional sliding-ball active-set localization
  (`exists_two_sphere_center_activePts_sdiff_subset`
  and `exists_two_sphere_center_activePts_mem_four`): any point $\xi$ with
  $|\mathrm{active}_C(\xi)| \ge 2$ admits distinct $p_1, p_2 \in \mathcal{A}$ with
  $d(p_1, p_2)^q \le 2^q C$ and $c \in \partial B(p_1, C^{1/q}) \cap \partial B(p_2, C^{1/q})$
  such that $\mathrm{active}_C(\xi) \subseteq \mathrm{active}_C(c)$ and
  $\mathrm{active}_C(c) \setminus \mathrm{active}_C(\xi) \subseteq \{a \in \mathcal{A} :
  d(c, a) = C^{1/q}\}$.
-/

public section

open Filter Finset Metric Set Topology

namespace Papers.arxiv_2203_00910

/-! ### 1. Two-Sphere Intersections in 2D Strictly Convex Normed Spaces -/

section SphereIntersection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Core same-side impossibility lemma: in a strictly convex normed space, if $0 < \|u\| < r$,
$\|y_1 + u\| = \|y_1 - u\| = r$, and $y_2 = \alpha u + \beta y_1 \ne y_1$ with $\alpha \ge 0$ and
$0 < \beta \le 1$, then $y_2$ cannot simultaneously satisfy $\|y_2 + u\| = r$ and
$\|y_2 - u\| = r$. -/
private lemma not_both_norm_eq_of_cone {u y₁ y₂ : E} {r α β : ℝ} [StrictConvexSpace ℝ E]
    (hu_pos : 0 < ‖u‖) (hu_lt : ‖u‖ < r) (hy₁_ne : y₂ ≠ y₁)
    (hα : 0 ≤ α) (hβ_pos : 0 < β) (hβ_le : β ≤ 1)
    (hy₂_eq : y₂ = α • u + β • y₁)
    (h1p : ‖y₁ + u‖ = r) (h1m : ‖y₁ - u‖ = r)
    (h2p : ‖y₂ + u‖ = r) (h2m : ‖y₂ - u‖ = r) : False := by
  have hr_pos : 0 < r := hu_pos.trans hu_lt
  by_cases hsum : α + β ≤ 1
  · let c₁ : ℝ := (1 - α - β) / 2
    let c₂ : ℝ := (1 - α + β) / 2
    have hc₁_nn : 0 ≤ c₁ := by dsimp [c₁]; linarith
    have hc₂_pos : 0 < c₂ := by dsimp [c₂]; linarith
    have hcomb : y₂ - u = c₁ • (-(y₁ + u)) + c₂ • (y₁ - u) := by
      have hcu : α - 1 = -(c₁ + c₂) := by dsimp [c₁, c₂]; ring
      have hcy : β = c₂ - c₁ := by dsimp [c₁, c₂]; ring
      have h1 : y₂ - u = (α - 1) • u + β • y₁ := by
        rw [hy₂_eq, sub_smul, one_smul]; abel
      have h2 : c₁ • (-(y₁ + u)) + c₂ • (y₁ - u) = -(c₁ + c₂) • u + (c₂ - c₁) • y₁ := by
        simp only [neg_add_rev, smul_add, smul_sub, smul_neg, add_smul, sub_smul, neg_smul]
        abel
      rw [h1, h2, hcu, hcy]
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ_lt1 : β < 1 := lt_of_le_of_ne hβ_le fun h1 ↦ by
        subst h1; exact hy₁_ne (by simp [hy₂_eq])
      have hc₁_pos : 0 < c₁ := by dsimp [c₁]; linarith
      have hc_sum : c₁ + c₂ = 1 := by dsimp [c₁, c₂]; ring
      have hne_pts : -(y₁ + u) ≠ y₁ - u := by
        intro heq
        have hy₁0 : (2 : ℝ) • y₁ = 0 := by
          calc (2 : ℝ) • y₁ = y₁ + y₁ := two_smul ℝ y₁
            _ = (y₁ - u) - (-(y₁ + u)) := by abel
            _ = 0 := by rw [heq, sub_self]
        have hy₁_eq0 : y₁ = 0 := (smul_eq_zero.mp hy₁0).resolve_left (by norm_num)
        rw [hy₁_eq0, zero_add] at h1p
        linarith
      have hlt := norm_combo_lt_of_ne
        (by rw [norm_neg, h1p] : ‖-(y₁ + u)‖ ≤ r) h1m.le hne_pts hc₁_pos hc₂_pos hc_sum
      rw [← hcomb, h2m] at hlt
      exact lt_irrefl r hlt
    · have htri : ‖y₂ - u‖ ≤ (1 - α) * r := by
        rw [hcomb]
        calc
          ‖c₁ • (-(y₁ + u)) + c₂ • (y₁ - u)‖ ≤ ‖c₁ • (-(y₁ + u))‖ + ‖c₂ • (y₁ - u)‖ :=
            norm_add_le _ _
          _ = c₁ * r + c₂ * r := by
            rw [norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg hc₁_nn,
              Real.norm_of_nonneg hc₂_pos.le, h1p, h1m]
          _ = (1 - α) * r := by dsimp [c₁, c₂]; ring
      rw [h2m] at htri
      nlinarith
  · push Not at hsum
    have hden_pos : 0 < α + β + 1 := by linarith
    let θ : ℝ := (α + β - 1) / (α + β + 1)
    have hθ_pos : 0 < θ := div_pos (by linarith) hden_pos
    have h1θ_pos : 0 < 1 - θ := by
      have h1 : 1 - θ = 2 / (α + β + 1) := by dsimp [θ]; field_simp [hden_pos.ne']; ring
      rw [h1]
      exact div_pos (by norm_num) hden_pos
    have hcomb : y₂ - u = (1 - θ) • (β • (y₁ - u)) + θ • (y₂ + u) := by
      have hu_coeff : α - 1 = θ * α + θ - (1 - θ) * β := by
        dsimp [θ]; field_simp [hden_pos.ne']; ring
      have hy_coeff : β = (1 - θ) * β + θ * β := by ring
      have h1 : y₂ - u = (α - 1) • u + β • y₁ := by
        rw [hy₂_eq, sub_smul, one_smul]; abel
      have h2 : (1 - θ) • (β • (y₁ - u)) + θ • (y₂ + u) =
          (θ * α + θ - (1 - θ) * β) • u + ((1 - θ) * β + θ * β) • y₁ := by
        rw [hy₂_eq]
        simp only [smul_sub, smul_add, smul_smul, sub_smul, add_smul]
        abel
      rw [h1, h2, ← hu_coeff, ← hy_coeff]
    rcases eq_or_lt_of_le hβ_le with rfl | hβ_lt1
    · rw [one_smul] at hcomb
      have hne_pts : y₁ - u ≠ y₂ + u := by
        intro heq
        have hu_zero : (α + 2) • u = 0 := by
          calc (α + 2) • u = (α • u + (1 : ℝ) • y₁ + u) - (y₁ - u) := by
                rw [add_smul, two_smul, one_smul]; abel
            _ = (y₂ + u) - (y₁ - u) := by rw [← hy₂_eq]
            _ = 0 := by rw [heq, sub_self]
        have hu_eq0 : u = 0 := (smul_eq_zero.mp hu_zero).resolve_left (by linarith)
        simp [hu_eq0] at hu_pos
      have hlt := norm_combo_lt_of_ne h1m.le h2p.le hne_pts h1θ_pos hθ_pos (by ring)
      rw [← hcomb, h2m] at hlt
      exact lt_irrefl r hlt
    · have hz1 : ‖β • (y₁ - u)‖ = β * r := by
        rw [norm_smul, Real.norm_of_nonneg hβ_pos.le, h1m]
      have htri : ‖y₂ - u‖ ≤ (1 - θ) * (β * r) + θ * r := by
        rw [hcomb]
        calc
          ‖(1 - θ) • (β • (y₁ - u)) + θ • (y₂ + u)‖ ≤
              ‖(1 - θ) • (β • (y₁ - u))‖ + ‖θ • (y₂ + u)‖ := norm_add_le _ _
          _ = (1 - θ) * (β * r) + θ * r := by
            rw [norm_smul, Real.norm_of_nonneg h1θ_pos.le, hz1, norm_smul,
              Real.norm_of_nonneg hθ_pos.le, h2p]
      have hstrict : (1 - θ) * (β * r) + θ * r < (1 - θ) * r + θ * r := by
        have : β * r < r := by nlinarith
        nlinarith
      rw [h2m] at htri
      linarith

/-- Any three points in the intersection of two spheres of radius $r > 0$ around distinct centers
$p_1 \ne p_2$ in a 2D strictly convex real normed space cannot be pairwise distinct. -/
theorem sphereInter_no_three_distinct [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {p₁ p₂ : E} (hp : p₁ ≠ p₂) {r : ℝ} (_hr : 0 < r)
    {c₁ c₂ c₃ : E}
    (hc₁ : c₁ ∈ Metric.sphere p₁ r ∩ Metric.sphere p₂ r)
    (hc₂ : c₂ ∈ Metric.sphere p₁ r ∩ Metric.sphere p₂ r)
    (hc₃ : c₃ ∈ Metric.sphere p₁ r ∩ Metric.sphere p₂ r) :
    c₁ = c₂ ∨ c₁ = c₃ ∨ c₂ = c₃ := by
  by_contra hdistinct
  push Not at hdistinct
  rcases hdistinct with ⟨hne12, hne13, hne23⟩
  let pm : E := (1 / 2 : ℝ) • (p₁ + p₂)
  let u : E := (1 / 2 : ℝ) • (p₂ - p₁)
  have hu_ne : u ≠ 0 := smul_ne_zero (by norm_num) (sub_ne_zero.mpr hp.symm)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let x₁ : E := c₁ - pm
  let x₂ : E := c₂ - pm
  let x₃ : E := c₃ - pm
  have hx12 : x₁ ≠ x₂ := fun h ↦ hne12 (sub_left_inj.mp h)
  have hx13 : x₁ ≠ x₃ := fun h ↦ hne13 (sub_left_inj.mp h)
  have hx23 : x₂ ≠ x₃ := fun h ↦ hne23 (sub_left_inj.mp h)
  have hshift : ∀ c : E, c ∈ Metric.sphere p₁ r ∩ Metric.sphere p₂ r →
      ‖(c - pm) + u‖ = r ∧ ‖(c - pm) - u‖ = r := by
    intro c ⟨hs1, hs2⟩
    rw [mem_sphere_iff_norm] at hs1 hs2
    have heq1 : (c - pm) + u = c - p₁ := by
      dsimp [pm, u]
      rw [smul_add, smul_sub]
      calc c - ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) + ((1 / 2 : ℝ) • p₂ - (1 / 2 : ℝ) • p₁) =
            c - ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • p₁ := by rw [add_smul]; abel
        _ = c - p₁ := by norm_num
    have heq2 : (c - pm) - u = c - p₂ := by
      dsimp [pm, u]
      rw [smul_add, smul_sub]
      calc c - ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) - ((1 / 2 : ℝ) • p₂ - (1 / 2 : ℝ) • p₁) =
            c - ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • p₂ := by rw [add_smul]; abel
        _ = c - p₂ := by norm_num
    exact ⟨heq1.symm ▸ hs1, heq2.symm ▸ hs2⟩
  obtain ⟨hx1p, hx1m⟩ := hshift c₁ hc₁
  obtain ⟨hx2p, hx2m⟩ := hshift c₂ hc₂
  obtain ⟨hx3p, hx3m⟩ := hshift c₃ hc₃
  have hu_le : ‖u‖ ≤ r := by
    have h2u : (2 : ℝ) • u = (x₁ + u) - (x₁ - u) := by rw [two_smul]; abel
    have htri : ‖(2 : ℝ) • u‖ ≤ 2 * r := by
      rw [h2u]
      calc ‖(x₁ + u) - (x₁ - u)‖ ≤ ‖x₁ + u‖ + ‖x₁ - u‖ := norm_sub_le _ _
        _ = 2 * r := by rw [hx1p, hx1m]; ring
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at htri
    linarith
  have hu_lt : ‖u‖ < r := lt_of_le_of_ne hu_le fun hu_eq ↦ by
    have hx_zero : ∀ x : E, ‖x + u‖ = r → ‖x - u‖ = r → x = 0 := by
      intro x hxp hxm
      by_contra hx0
      have hne_pair : x + u ≠ u - x := by
        intro heq
        have : (2 : ℝ) • x = 0 := by
          calc (2 : ℝ) • x = x + x := two_smul ℝ x
            _ = (x + u) - (u - x) := by abel
            _ = 0 := by rw [heq, sub_self]
        exact hx0 ((smul_eq_zero.mp this).resolve_left (by norm_num))
      have hux : ‖u - x‖ = r := by rw [← norm_neg, neg_sub]; exact hxm
      have hmid : (1 / 2 : ℝ) • (x + u) + (1 / 2 : ℝ) • (u - x) = u := by
        calc (1 / 2 : ℝ) • (x + u) + (1 / 2 : ℝ) • (u - x) =
              ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • u := by rw [smul_add, smul_sub, add_smul]; abel
          _ = u := by norm_num
      have hlt := norm_combo_lt_of_ne hxp.le hux.le hne_pair
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by ring)
      rw [hmid, hu_eq] at hlt
      exact lt_irrefl r hlt
    exact hx12 (by rw [hx_zero x₁ hx1p hx1m, hx_zero x₂ hx2p hx2m])
  let b := Module.finBasisOfFinrankEq ℝ E hdim
  have hb_sum : ∀ z : E, z = b.repr z 0 • b 0 + b.repr z 1 • b 1 := by
    intro z
    have h := (b.sum_repr z).symm
    rwa [Fin.sum_univ_two] at h
  let u₀ : ℝ := b.repr u 0
  let u₁ : ℝ := b.repr u 1
  have hu_coord : u₀ ≠ 0 ∨ u₁ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hu_ne
    rw [hb_sum u]
    dsimp [u₀, u₁] at hboth
    rw [hboth.1, hboth.2, zero_smul, zero_smul, add_zero]
  let ψ : E → ℝ := fun v ↦ u₁ * b.repr v 0 - u₀ * b.repr v 1
  have hψ_ker : ∀ v : E, ψ v = 0 → ∃ t : ℝ, v = t • u := by
    intro v hψv
    dsimp [ψ] at hψv
    rcases hu_coord with hu0 | hu1
    · refine ⟨b.repr v 0 / u₀, ?_⟩
      have hv1 : b.repr v 1 = (b.repr v 0 / u₀) * u₁ := by field_simp [hu0]; linarith
      apply b.repr.injective
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact (div_mul_cancel₀ _ hu0).symm
      · simp only [Fin.mk_one, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact hv1
    · refine ⟨b.repr v 1 / u₁, ?_⟩
      have hv0 : b.repr v 0 = (b.repr v 1 / u₁) * u₀ := by field_simp [hu1]; linarith
      apply b.repr.injective
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact hv0
      · simp only [Fin.mk_one, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact (div_mul_cancel₀ _ hu1).symm
  have hψ_ne : ∀ x : E, ‖x + u‖ = r → ‖x - u‖ = r → ψ x ≠ 0 := by
    intro x hxp hxm h0
    obtain ⟨t, rfl⟩ := hψ_ker x h0
    have h1 : |t + 1| * ‖u‖ = r := by
      have : t • u + u = (t + 1) • u := by rw [add_smul, one_smul]
      rw [this, norm_smul, Real.norm_eq_abs] at hxp
      exact hxp
    have h2 : |t - 1| * ‖u‖ = r := by
      have : t • u - u = (t - 1) • u := by rw [sub_smul, one_smul]
      rw [this, norm_smul, Real.norm_eq_abs] at hxm
      exact hxm
    have habs_eq : |t + 1| = |t - 1| := mul_right_cancel₀ hu_pos.ne' (h1.trans h2.symm)
    have hsq : (t + 1) ^ 2 = (t - 1) ^ 2 := by rw [← sq_abs, ← sq_abs (t - 1), habs_eq]
    have ht0 : t = 0 := by linarith
    rw [ht0] at h1
    norm_num at h1
    linarith
  have hψ1 := hψ_ne x₁ hx1p hx1m
  have hψ2 := hψ_ne x₂ hx2p hx2m
  have hψ3 := hψ_ne x₃ hx3p hx3m
  have h_same_side : ∀ y₁ y₂ : E, y₁ ≠ y₂ →
      ‖y₁ + u‖ = r → ‖y₁ - u‖ = r → ‖y₂ + u‖ = r → ‖y₂ - u‖ = r →
      0 < ψ y₁ * ψ y₂ → False := by
    intro y₁ y₂ hy_ne hy1p hy1m hy2p hy2m hprod
    have hstep : ∀ z₁ z₂ : E, z₁ ≠ z₂ →
        ‖z₁ + u‖ = r → ‖z₁ - u‖ = r → ‖z₂ + u‖ = r → ‖z₂ - u‖ = r →
        ψ z₁ ≠ 0 → 0 < ψ z₂ / ψ z₁ → ψ z₂ / ψ z₁ ≤ 1 → False := by
      intro z₁ z₂ hz_ne hz1p hz1m hz2p hz2m hψz1 hβ_pos hβ_le
      let β : ℝ := ψ z₂ / ψ z₁
      have hker : ψ (z₂ - β • z₁) = 0 := by
        dsimp [ψ, β] at hψz1 ⊢
        simp only [map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
        field_simp [hψz1]
        ring
      obtain ⟨α, hα_eq⟩ := hψ_ker (z₂ - β • z₁) hker
      have hz₂_eq : z₂ = α • u + β • z₁ := eq_add_of_sub_eq hα_eq
      rcases le_or_gt 0 α with hα_nn | hα_neg
      · exact not_both_norm_eq_of_cone hu_pos hu_lt hz_ne.symm hα_nn hβ_pos hβ_le hz₂_eq
          hz1p hz1m hz2p hz2m
      · have hu_neg_pos : 0 < ‖-u‖ := by rwa [norm_neg]
        have hu_neg_lt : ‖-u‖ < r := by rwa [norm_neg]
        have hz₂_eq' : z₂ = (-α) • (-u) + β • z₁ := by simp [hz₂_eq]
        exact not_both_norm_eq_of_cone hu_neg_pos hu_neg_lt hz_ne.symm (by linarith) hβ_pos hβ_le
          hz₂_eq' (by simpa [sub_eq_add_neg] using hz1m) (by simpa using hz1p)
          (by simpa [sub_eq_add_neg] using hz2m) (by simpa using hz2p)
    have hψy1 : ψ y₁ ≠ 0 := fun h ↦ by simp [h] at hprod
    have hψy2 : ψ y₂ ≠ 0 := fun h ↦ by simp [h] at hprod
    rcases le_total |ψ y₂| |ψ y₁| with hle | hle
    · have hdiv_pos : 0 < ψ y₂ / ψ y₁ := div_pos_iff.mpr
        (mul_pos_iff.mp (by rwa [mul_comm] at hprod))
      have hdiv_le : ψ y₂ / ψ y₁ ≤ 1 := by
        have habs : |ψ y₂ / ψ y₁| ≤ 1 := by
          rw [abs_div]
          exact (div_le_one (abs_pos.mpr hψy1)).mpr hle
        exact (le_abs_self _).trans habs
      exact hstep y₁ y₂ hy_ne hy1p hy1m hy2p hy2m hψy1 hdiv_pos hdiv_le
    · have hdiv_pos : 0 < ψ y₁ / ψ y₂ := div_pos_iff.mpr (mul_pos_iff.mp hprod)
      have hdiv_le : ψ y₁ / ψ y₂ ≤ 1 := by
        have habs : |ψ y₁ / ψ y₂| ≤ 1 := by
          rw [abs_div]
          exact (div_le_one (abs_pos.mpr hψy2)).mpr hle
        exact (le_abs_self _).trans habs
      exact hstep y₂ y₁ hy_ne.symm hy2p hy2m hy1p hy1m hψy2 hdiv_pos hdiv_le
  rcases lt_or_gt_of_ne hψ1 with s1 | s1
  · rcases lt_or_gt_of_ne hψ2 with s2 | s2
    · exact h_same_side x₁ x₂ hx12 hx1p hx1m hx2p hx2m (mul_pos_of_neg_of_neg s1 s2)
    · rcases lt_or_gt_of_ne hψ3 with s3 | s3
      · exact h_same_side x₁ x₃ hx13 hx1p hx1m hx3p hx3m (mul_pos_of_neg_of_neg s1 s3)
      · exact h_same_side x₂ x₃ hx23 hx2p hx2m hx3p hx3m (mul_pos s2 s3)
  · rcases lt_or_gt_of_ne hψ2 with s2 | s2
    · rcases lt_or_gt_of_ne hψ3 with s3 | s3
      · exact h_same_side x₂ x₃ hx23 hx2p hx2m hx3p hx3m (mul_pos_of_neg_of_neg s2 s3)
      · exact h_same_side x₁ x₃ hx13 hx1p hx1m hx3p hx3m (mul_pos s1 s3)
    · exact h_same_side x₁ x₂ hx12 hx1p hx1m hx2p hx2m (mul_pos s1 s2)

/-- In any 2D strictly convex real normed space, the intersection of two spheres of radius $r > 0$
around distinct points $p_1 \ne p_2$ is finite and contains at most two centers. -/
theorem sphereInter_finite_and_ncard_le_two [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {p₁ p₂ : E} (hp : p₁ ≠ p₂) {r : ℝ} (hr : 0 < r) :
    (Metric.sphere p₁ r ∩ Metric.sphere p₂ r).Finite ∧
      (Metric.sphere p₁ r ∩ Metric.sphere p₂ r).ncard ≤ 2 := by
  set S := Metric.sphere p₁ r ∩ Metric.sphere p₂ r
  rcases S.eq_empty_or_nonempty with h_emp | ⟨c₁, hc₁⟩
  · rw [h_emp]
    exact ⟨finite_empty, by simp⟩
  · by_cases h_sub : S ⊆ {c₁}
    · have hfin : S.Finite := (finite_singleton c₁).subset h_sub
      exact ⟨hfin, (Set.ncard_le_ncard h_sub (finite_singleton c₁)).trans (by simp)⟩
    · obtain ⟨c₂, hc₂, hc2_ne⟩ : ∃ c₂ ∈ S, c₂ ≠ c₁ := by
        by_contra hall
        push Not at hall
        exact h_sub fun x hx ↦ mem_singleton_iff.mpr (hall x hx)
      have h_pair : S ⊆ ({c₁, c₂} : Set E) := by
        intro c₃ hc₃
        rcases sphereInter_no_three_distinct hdim hp hr hc₁ hc₂ hc₃ with h12 | h13 | h23
        · exact (hc2_ne h12.symm).elim
        · exact mem_insert_iff.mpr (Or.inl h13.symm)
        · exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr h23.symm))
      have hfin_pair : ({c₁, c₂} : Set E).Finite := (finite_singleton c₂).insert c₁
      have hfin : S.Finite := hfin_pair.subset h_pair
      refine ⟨hfin, (Set.ncard_le_ncard h_pair hfin_pair).trans ?_⟩
      exact (Set.ncard_insert_le c₁ {c₂}).trans (by simp)

/-- Finite set of sphere-intersection centers $\partial B(p_1, r) \cap \partial B(p_2, r)$
(empty if infinite). -/
noncomputable def sphereInterFinset (p₁ p₂ : E) (r : ℝ) : Finset E :=
  by classical exact if h : (Metric.sphere p₁ r ∩ Metric.sphere p₂ r).Finite then h.toFinset else ∅

lemma mem_sphereInterFinset_iff [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {p₁ p₂ : E} (hp : p₁ ≠ p₂) {r : ℝ} (hr : 0 < r) (c : E) :
    c ∈ sphereInterFinset p₁ p₂ r ↔ c ∈ Metric.sphere p₁ r ∩ Metric.sphere p₂ r := by
  classical
  have hfin := (sphereInter_finite_and_ncard_le_two hdim hp hr).1
  simp only [sphereInterFinset, hfin, ↓reduceDIte, Set.Finite.mem_toFinset]

lemma card_sphereInterFinset_le_two [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {p₁ p₂ : E} (hp : p₁ ≠ p₂) {r : ℝ} (hr : 0 < r) :
    (sphereInterFinset p₁ p₂ r).card ≤ 2 := by
  classical
  obtain ⟨hfin, hncard⟩ := sphereInter_finite_and_ncard_le_two hdim hp hr
  simp only [sphereInterFinset, hfin, ↓reduceDIte]
  rwa [Set.ncard_eq_toFinset_card _ hfin] at hncard

end SphereIntersection

/-! ### 2. Two-Dimensional Sliding-Ball Active-Set Localization -/

section SlidingBall

/-- Continuous maximal-prefix exit principle on $[0, M]$: if $\gamma : \mathbb{R} \to E$ is
continuous, $F \subseteq E$ is closed with $\gamma(0) \in F$, and every valid prefix $[0, t]$ has
$t \le M$, then there is a maximal prefix endpoint $t_* \in [0, M]$ with $\gamma([0, t_*]) \subseteq
F$ such that if $t_* < M$, every right neighborhood of $t_*$ in $[0, M]$ leaves $F$. -/
private lemma continuous_prefix_exit {E : Type*} [MetricSpace E] {F : Set E} (hF : IsClosed F)
    {γ : ℝ → E} (hγ : Continuous γ) (h0 : γ 0 ∈ F) {M : ℝ} (_hM : 0 ≤ M)
    (hbdd : ∀ t : ℝ, 0 ≤ t → (∀ s ∈ Icc 0 t, γ s ∈ F) → t ≤ M) :
    ∃ t_star ∈ Icc 0 M, (∀ s ∈ Icc 0 t_star, γ s ∈ F) ∧
      (t_star < M → ∀ ε : ℝ, 0 < ε → ∃ s ∈ Icc t_star (min M (t_star + ε)), γ s ∉ F) := by
  let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∀ s ∈ Icc 0 t, γ s ∈ F}
  have h0_T : (0 : ℝ) ∈ T := ⟨le_rfl, fun s hs ↦ by
    have : s = 0 := le_antisymm hs.2 hs.1
    rwa [this]⟩
  have hT_ne : T.Nonempty := ⟨0, h0_T⟩
  have hT_bdd : BddAbove T := ⟨M, fun t ht ↦ hbdd t ht.1 ht.2⟩
  let t_star : ℝ := sSup T
  have ht_nn : 0 ≤ t_star := le_csSup hT_bdd h0_T
  have ht_le : t_star ≤ M := csSup_le hT_ne fun t ht ↦ hbdd t ht.1 ht.2
  have h_lt_mem : ∀ s : ℝ, 0 ≤ s → s < t_star → γ s ∈ F := by
    intro s hs_nn hs_lt
    obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup hT_ne hs_lt
    exact ht.2 s ⟨hs_nn, hst.le⟩
  have ht_mem_F : γ t_star ∈ F := by
    rcases eq_or_lt_of_le ht_nn with ht0 | ht_pos
    · rwa [← ht0]
    · by_contra hnot
      have hopen : IsOpen (γ ⁻¹' Fᶜ) := hF.isOpen_compl.preimage hγ
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen t_star hnot
      let step : ℝ := min (δ / 2) (t_star / 2)
      have hstep_pos : 0 < step := lt_min (half_pos hδ_pos) (half_pos ht_pos)
      let u : ℝ := t_star - step
      have hu_nn : 0 ≤ u := by
        have : step ≤ t_star / 2 := min_le_right _ _
        dsimp [u]; linarith
      have hu_lt : u < t_star := by dsimp [u]; linarith
      have hu_dist : dist u t_star < δ := by
        rw [Real.dist_eq]
        have : |u - t_star| = step := by dsimp [u]; rw [abs_of_neg (by linarith)]; ring
        rw [this]
        exact (min_le_left _ _).trans_lt (by linarith)
      exact hball hu_dist (h_lt_mem u hu_nn hu_lt)
  have hall_Icc : ∀ s ∈ Icc 0 t_star, γ s ∈ F := by
    rintro s ⟨hs0, hst⟩
    rcases eq_or_lt_of_le hst with rfl | hslt
    · exact ht_mem_F
    · exact h_lt_mem s hs0 hslt
  refine ⟨t_star, ⟨ht_nn, ht_le⟩, hall_Icc, fun ht_lt_M ε hε ↦ ?_⟩
  by_contra hno
  push Not at hno
  let t' : ℝ := min M (t_star + ε / 2)
  have ht'_gt : t_star < t' := lt_min ht_lt_M (by linarith)
  have ht'_T : t' ∈ T := by
    refine ⟨ht_nn.trans ht'_gt.le, fun s ⟨hs0, hst'⟩ ↦ ?_⟩
    rcases le_or_gt s t_star with hle | hgt
    · exact hall_Icc s ⟨hs0, hle⟩
    · refine hno s ⟨hgt.le, hst'.trans ?_⟩
      exact min_le_min_left M (by linarith)
  exact not_le_of_gt ht'_gt (le_csSup hT_bdd ht'_T)

/-- Closedness of the active/inactive separation region
$F = \{c \in E : (\forall a \in B,\; d(c, a) \le r) \land (\forall a \in \mathcal{A} \setminus B,\;
r \le d(c, a))\}$. -/
private lemma isClosed_forall_finset {α β : Type*} [TopologicalSpace β] (S : Finset α)
    {P : α → β → Prop} (hP : ∀ a ∈ S, IsClosed {x : β | P a x}) :
    IsClosed {x : β | ∀ a ∈ S, P a x} := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    have heq : {x : β | ∀ b ∈ insert a s, P b x} =
        {x : β | P a x} ∩ {x : β | ∀ b ∈ s, P b x} := by
      ext x; simp
    rw [heq]
    exact (hP a (Finset.mem_insert_self a s)).inter
      (ih fun b hb ↦ hP b (Finset.mem_insert_of_mem hb))

private lemma isOpen_forall_finset {α β : Type*} [TopologicalSpace β] (S : Finset α)
    {P : α → β → Prop} (hP : ∀ a ∈ S, IsOpen {x : β | P a x}) :
    IsOpen {x : β | ∀ a ∈ S, P a x} := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    have heq : {x : β | ∀ b ∈ insert a s, P b x} =
        {x : β | P a x} ∩ {x : β | ∀ b ∈ s, P b x} := by
      ext x; simp
    rw [heq]
    exact (hP a (Finset.mem_insert_self a s)).inter
      (ih fun b hb ↦ hP b (Finset.mem_insert_of_mem hb))

private lemma isClosed_activeRegion {E : Type*} [MetricSpace E] (A B : Finset E) (r : ℝ) :
    IsClosed {c : E | (∀ a ∈ B, dist c a ≤ r) ∧ (∀ a ∈ A, a ∉ B → r ≤ dist c a)} := by
  classical
  have h1 : IsClosed {c : E | ∀ a ∈ B, dist c a ≤ r} :=
    isClosed_forall_finset B fun _ _ ↦
      isClosed_le (continuous_id.dist continuous_const) continuous_const
  have h2 : IsClosed {c : E | ∀ a ∈ A, a ∉ B → r ≤ dist c a} := by
    have heq : {c : E | ∀ a ∈ A, a ∉ B → r ≤ dist c a} =
        {c : E | ∀ a ∈ A \ B, r ≤ dist c a} := by ext c; simp
    rw [heq]
    exact isClosed_forall_finset (A \ B) fun _ _ ↦
      isClosed_le continuous_const (continuous_id.dist continuous_const)
  exact h1.inter h2

/-- General 2D sliding-ball active-set localization (valid without any general-position hypothesis):
if $\mathrm{finrank}_{\mathbb{R}} E = 2$, $q > 0$, $C > 0$, and $|\mathrm{active}_C(\xi)| \ge 2$,
then there exist distinct points $p_1, p_2 \in \mathcal{A}$ with $d(p_1, p_2)^q \le 2^q C$ and a
center $c \in \partial B(p_1, C^{1/q}) \cap \partial B(p_2, C^{1/q})$ such that
$\mathrm{active}_C(\xi) \subseteq \mathrm{active}_C(c)$ and every extra point in
$\mathrm{active}_C(c) \setminus \mathrm{active}_C(\xi)$ lies on the boundary sphere
$d(c, a) = C^{1/q}$. -/
theorem exists_two_sphere_center_activePts_sdiff_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {q C : ℝ} (hq : 0 < q) (hC : 0 < C)
    (A : Finset E) (ξ : E) (hcard : 2 ≤ (activePts q C A ξ).card) :
    ∃ p₁ ∈ A, ∃ p₂ ∈ A, ∃ c : E,
      p₁ ≠ p₂ ∧
      dist p₁ p₂ ^ q ≤ 2 ^ q * C ∧
      c ∈ Metric.sphere p₁ (C ^ (1 / q)) ∩ Metric.sphere p₂ (C ^ (1 / q)) ∧
      activePts q C A ξ ⊆ activePts q C A c ∧
      (∀ a ∈ A, a ∈ activePts q C A c → a ∉ activePts q C A ξ → dist c a = C ^ (1 / q)) := by
  classical
  set B := activePts q C A ξ
  set r : ℝ := C ^ (1 / q)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hC (1 / q)
  obtain ⟨b₀, hb₀B⟩ := Finset.card_pos.mp (lt_of_lt_of_le zero_lt_two hcard)
  let F : Set E := {c : E | (∀ a ∈ B, dist c a ≤ r) ∧ (∀ a ∈ A, a ∉ B → r ≤ dist c a)}
  have hF_closed : IsClosed F := isClosed_activeRegion A B r
  have hξ_F : ξ ∈ F := by
    refine ⟨fun a ha ↦ (dist_rpow_le_iff hq hC.le ξ a).mp (mem_activePts_iff.mp ha).2, ?_⟩
    intro a haA ha_not
    by_contra hlt
    push Not at hlt
    exact ha_not (mem_activePts_iff.mpr ⟨haA, (dist_rpow_le_iff hq hC.le ξ a).mpr hlt.le⟩)
  let b := Module.finBasisOfFinrankEq ℝ E hdim
  have hb_sum : ∀ z : E, z = b.repr z 0 • b 0 + b.repr z 1 • b 1 := by
    intro z
    have h := (b.sum_repr z).symm
    rwa [Fin.sum_univ_two] at h
  -- Step 1: slide from ξ along b 0 until hitting a first sphere ∂B(p₁, r)
  let v : E := b 0
  have hv_ne : v ≠ 0 := b.ne_zero 0
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let M₁ : ℝ := 2 * r / ‖v‖ + 1
  have hM₁_pos : 0 < M₁ := by positivity
  let γ₁ : ℝ → E := fun t ↦ ξ + t • v
  have hγ₁_cont : Continuous γ₁ := continuous_const.add (continuous_id.smul continuous_const)
  have hM₁_out : γ₁ M₁ ∉ F := by
    intro hmem
    have hd_c : dist (γ₁ M₁) b₀ ≤ r := hmem.1 b₀ hb₀B
    have hd_ξ : dist ξ b₀ ≤ r := hξ_F.1 b₀ hb₀B
    have hnorm : M₁ * ‖v‖ ≤ 2 * r := by
      calc M₁ * ‖v‖ = ‖M₁ • v‖ := by rw [norm_smul, Real.norm_of_nonneg hM₁_pos.le]
        _ = dist (γ₁ M₁) ξ := by simp [γ₁, dist_eq_norm]
        _ ≤ dist (γ₁ M₁) b₀ + dist b₀ ξ := dist_triangle _ _ _
        _ = dist (γ₁ M₁) b₀ + dist ξ b₀ := by rw [dist_comm b₀ ξ]
        _ ≤ 2 * r := by linarith
    have : (2 * r / ‖v‖ + 1) * ‖v‖ = 2 * r + ‖v‖ := by field_simp [hv_pos.ne']
    dsimp [M₁] at hnorm
    linarith
  obtain ⟨t₁, ⟨ht₁_nn, ht₁_le⟩, ht₁_in, ht₁_exit⟩ :=
    continuous_prefix_exit hF_closed hγ₁_cont (by simpa [γ₁] using hξ_F) hM₁_pos.le
      fun t _ hsub ↦ by
      by_contra hgt
      push Not at hgt
      exact hM₁_out (hsub M₁ ⟨hM₁_pos.le, hgt.le⟩)
  let c₁ : E := γ₁ t₁
  have hc₁_F : c₁ ∈ F := ht₁_in t₁ ⟨ht₁_nn, le_rfl⟩
  have ht₁_lt : t₁ < M₁ := lt_of_le_of_ne ht₁_le fun heq ↦ hM₁_out (heq ▸ hc₁_F)
  obtain ⟨p₁, hp₁A, hp₁_dist⟩ : ∃ p₁ ∈ A, dist c₁ p₁ = r := by
    by_contra hnone
    push Not at hnone
    have hopen_B : IsOpen {s : ℝ | ∀ a ∈ B, dist (γ₁ s) a < r} :=
      isOpen_forall_finset B fun _ _ ↦
        isOpen_lt (hγ₁_cont.dist continuous_const) continuous_const
    have hopen_out : IsOpen {s : ℝ | ∀ a ∈ A, a ∉ B → r < dist (γ₁ s) a} := by
      have heq : {s : ℝ | ∀ a ∈ A, a ∉ B → r < dist (γ₁ s) a} =
          {s : ℝ | ∀ a ∈ A \ B, r < dist (γ₁ s) a} := by ext s; simp
      rw [heq]
      exact isOpen_forall_finset (A \ B) fun _ _ ↦
        isOpen_lt continuous_const (hγ₁_cont.dist continuous_const)
    have ht₁_strict : t₁ ∈ {s : ℝ | ∀ a ∈ B, dist (γ₁ s) a < r} ∩
        {s : ℝ | ∀ a ∈ A, a ∉ B → r < dist (γ₁ s) a} := by
      refine ⟨fun a ha ↦ lt_of_le_of_ne (hc₁_F.1 a ha) (hnone a (activePts_subset q C A ξ ha)),
        fun a haA ha_not ↦ lt_of_le_of_ne (hc₁_F.2 a haA ha_not) (Ne.symm (hnone a haA))⟩
    obtain ⟨ε, hε_pos, hball⟩ :=
      Metric.isOpen_iff.mp (hopen_B.inter hopen_out) t₁ ht₁_strict
    obtain ⟨s, ⟨hs_lo, hs_hi⟩, hs_out⟩ := ht₁_exit ht₁_lt (ε / 2) (half_pos hε_pos)
    have hs_ball : dist s t₁ < ε := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_lo)]
      have : s ≤ t₁ + ε / 2 := hs_hi.trans (min_le_right _ _)
      linarith
    obtain ⟨hs1, hs2⟩ := hball hs_ball
    exact hs_out ⟨fun a ha ↦ (hs1 a ha).le, fun a haA ha_not ↦ (hs2 a haA ha_not).le⟩
  -- Step 2: slide along ∂B(p₁, r) in 2D toward p₁ + (r / ‖p₁ - q_*‖) • (p₁ - q_*) ∉ F
  obtain ⟨q_star, hqB, hq_ne⟩ : ∃ q_star ∈ B, q_star ≠ p₁ := by
    by_cases hp₁B : p₁ ∈ B
    · have hcard_er : 1 ≤ (B.erase p₁).card := by
        have := Finset.card_erase_add_one hp₁B
        omega
      obtain ⟨q_star, hq_er⟩ := Finset.card_pos.mp hcard_er
      exact ⟨q_star, Finset.mem_of_mem_erase hq_er, Finset.ne_of_mem_erase hq_er⟩
    · exact ⟨b₀, hb₀B, fun heq ↦ hp₁B (heq ▸ hb₀B)⟩
  let w₀ : E := c₁ - p₁
  have hw₀_norm : ‖w₀‖ = r := by simpa [w₀, dist_eq_norm] using hp₁_dist
  have hw₀_ne : w₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hw₀_norm; linarith
  let w_out : E := p₁ - q_star
  have hw_out_ne : w_out ≠ 0 := sub_ne_zero.mpr hq_ne.symm
  have hw_out_pos : 0 < ‖w_out‖ := norm_pos_iff.mpr hw_out_ne
  let x₀ : ℝ := b.repr w₀ 0
  let x₁ : ℝ := b.repr w₀ 1
  have hx_sq_pos : 0 < x₀ ^ 2 + x₁ ^ 2 := by
    by_contra hle
    push Not at hle
    have hx0 : x₀ = 0 := by nlinarith [sq_nonneg x₀, sq_nonneg x₁]
    have hx1 : x₁ = 0 := by nlinarith [sq_nonneg x₀, sq_nonneg x₁]
    apply hw₀_ne
    rw [hb_sum w₀]
    dsimp [x₀, x₁] at hx0 hx1
    rw [hx0, hx1, zero_smul, zero_smul, add_zero]
  let w₁ : E := (-x₁) • b 0 + x₀ • b 1
  let y₀ : ℝ := b.repr w_out 0
  let y₁ : ℝ := b.repr w_out 1
  let w_perp : E := if 0 ≤ -x₁ * y₀ + x₀ * y₁ then w₁ else -w₁
  let u_raw : ℝ → E := fun t ↦
    if t ≤ 1 then (1 - t) • w₀ + t • w_perp else (2 - t) • w_perp + (t - 1) • w_out
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min 2 t)
  let u : ℝ → E := fun t ↦ u_raw (clamp t)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hu_raw_cont : Continuous u_raw := by
    refine Continuous.if_le
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
      (((continuous_const.sub continuous_id).smul continuous_const).add
        ((continuous_id.sub continuous_const).smul continuous_const))
      continuous_id continuous_const fun t ht ↦ ?_
    subst ht
    norm_num
  have hu_cont : Continuous u := hu_raw_cont.comp hclamp_cont
  -- Verify u t ≠ 0 for all t : ℝ via b-coordinate inner products
  let ip : E → E → ℝ := fun z₁ z₂ ↦ b.repr z₁ 0 * b.repr z₂ 0 + b.repr z₁ 1 * b.repr z₂ 1
  have hip_zero : ∀ z : E, ip 0 z = 0 := fun z ↦ by simp [ip]
  have hip_lin : ∀ (α β : ℝ) (z₁ z₂ z₃ : E),
      ip (α • z₁ + β • z₂) z₃ = α * ip z₁ z₃ + β * ip z₂ z₃ := by
    intro α β z₁ z₂ z₃
    simp only [ip, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hw₁_0 : b.repr w₁ 0 = -x₁ := by simp [w₁]
  have hw₁_1 : b.repr w₁ 1 = x₀ := by simp [w₁]
  have hip_perp_w₀ : ip w_perp w₀ = 0 := by
    dsimp [w_perp]
    split_ifs <;> simp [ip, hw₁_0, hw₁_1, x₀, x₁] <;> ring
  have hip_perp_self : ip w_perp w_perp = x₀ ^ 2 + x₁ ^ 2 := by
    dsimp [w_perp]
    split_ifs <;> simp [ip, hw₁_0, hw₁_1] <;> ring
  have hip_out_perp : 0 ≤ ip w_out w_perp := by
    dsimp [w_perp]
    split_ifs with hsign
    · simp only [ip, hw₁_0, hw₁_1]; linarith
    · simp only [ip, map_neg, Finsupp.coe_neg, Pi.neg_apply, hw₁_0, hw₁_1]; linarith
  have hu_ne_zero : ∀ t : ℝ, u t ≠ 0 := by
    intro t ht0
    set s := clamp t
    have hs0 : 0 ≤ s := le_max_left _ _
    have hs2 : s ≤ 2 := max_le (by norm_num) (min_le_left _ _)
    have hur : u_raw s = 0 := ht0
    dsimp [u_raw] at hur
    split_ifs at hur with hs1
    · rcases eq_or_lt_of_le hs1 with hs_eq1 | hslt1
      · rw [hs_eq1] at hur
        simp only [sub_self, zero_smul, one_smul, zero_add] at hur
        have : ip w_perp w_perp = 0 := by rw [hur, hip_zero]
        linarith [hip_perp_self]
      · have hval : ip ((1 - s) • w₀ + s • w_perp) w₀ = (1 - s) * (x₀ ^ 2 + x₁ ^ 2) := by
          rw [hip_lin, hip_perp_w₀]
          dsimp [ip, x₀, x₁]
          ring
        rw [hur, hip_zero] at hval
        nlinarith
    · push Not at hs1
      rcases eq_or_lt_of_le hs2 with hs_eq2 | hslt2
      · rw [hs_eq2] at hur
        simp only [sub_self, zero_smul, zero_add, show (2 : ℝ) - 1 = 1 by ring, one_smul] at hur
        exact hw_out_ne hur
      · have hval : 0 < ip ((2 - s) • w_perp + (s - 1) • w_out) w_perp := by
          rw [hip_lin, hip_perp_self]
          have h1 : 0 < (2 - s) * (x₀ ^ 2 + x₁ ^ 2) := mul_pos (by linarith) hx_sq_pos
          have h2 : 0 ≤ (s - 1) * ip w_out w_perp := mul_nonneg (by linarith) hip_out_perp
          linarith
        rw [hur, hip_zero] at hval
        exact lt_irrefl 0 hval
  let γ₂ : ℝ → E := fun t ↦ p₁ + (r / ‖u t‖) • u t
  have hγ₂_cont : Continuous γ₂ :=
    continuous_const.add
      ((continuous_const.div hu_cont.norm fun t ↦ norm_ne_zero_iff.mpr (hu_ne_zero t)).smul
        hu_cont)
  have hγ₂_sphere : ∀ t : ℝ, dist (γ₂ t) p₁ = r := by
    intro t
    have hut_pos : 0 < ‖u t‖ := norm_pos_iff.mpr (hu_ne_zero t)
    simp only [γ₂, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_pos hr_pos hut_pos).le]
    exact div_mul_cancel₀ r hut_pos.ne'
  have hγ₂_0 : γ₂ 0 = c₁ := by
    have hu0 : u 0 = w₀ := by simp [u, clamp, u_raw]
    simp only [γ₂, hu0, hw₀_norm, div_self hr_pos.ne', one_smul]
    dsimp [w₀]
    abel
  have hγ₂_2_not_F : γ₂ 2 ∉ F := by
    intro hmem
    have hu2 : u 2 = w_out := by norm_num [u, clamp, u_raw]
    have hd_q : dist (γ₂ 2) q_star ≤ r := hmem.1 q_star hqB
    have hd_calc : dist (γ₂ 2) q_star = ‖w_out‖ + r := by
      simp only [γ₂, hu2, dist_eq_norm]
      have hvec : p₁ + (r / ‖w_out‖) • w_out - q_star = (1 + r / ‖w_out‖) • w_out := by
        dsimp [w_out]
        rw [add_smul, one_smul]
        abel
      rw [hvec, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp [hw_out_pos.ne']
    linarith
  obtain ⟨t₂, ⟨ht₂_nn, ht₂_le⟩, ht₂_in, ht₂_exit⟩ :=
    continuous_prefix_exit hF_closed hγ₂_cont (hγ₂_0.symm ▸ hc₁_F) (by norm_num : (0 : ℝ) ≤ 2)
      fun t _ hsub ↦ by
        by_contra hgt
        push Not at hgt
        exact hγ₂_2_not_F (hsub 2 ⟨by norm_num, hgt.le⟩)
  let c : E := γ₂ t₂
  have hc_F : c ∈ F := ht₂_in t₂ ⟨ht₂_nn, le_rfl⟩
  have ht₂_lt : t₂ < 2 := lt_of_le_of_ne ht₂_le fun heq ↦ hγ₂_2_not_F (heq ▸ hc_F)
  have hc_p₁ : dist c p₁ = r := hγ₂_sphere t₂
  obtain ⟨p₂, hp₂A, hp₂_ne, hp₂_dist⟩ : ∃ p₂ ∈ A, p₂ ≠ p₁ ∧ dist c p₂ = r := by
    by_contra hnone
    push Not at hnone
    let B' := B.erase p₁
    let Out' := (A \ B).erase p₁
    have hopen_B : IsOpen {s : ℝ | ∀ a ∈ B', dist (γ₂ s) a < r} :=
      isOpen_forall_finset B' fun _ _ ↦
        isOpen_lt (hγ₂_cont.dist continuous_const) continuous_const
    have hopen_out : IsOpen {s : ℝ | ∀ a ∈ Out', r < dist (γ₂ s) a} :=
      isOpen_forall_finset Out' fun _ _ ↦
        isOpen_lt continuous_const (hγ₂_cont.dist continuous_const)
    have ht₂_strict : t₂ ∈ {s : ℝ | ∀ a ∈ B', dist (γ₂ s) a < r} ∩
        {s : ℝ | ∀ a ∈ Out', r < dist (γ₂ s) a} := by
      refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
      · have haB := Finset.mem_of_mem_erase ha
        have hne := Finset.ne_of_mem_erase ha
        exact lt_of_le_of_ne (hc_F.1 a haB) (hnone a (activePts_subset q C A ξ haB) hne)
      · have ha_sd := Finset.mem_of_mem_erase ha
        have hne := Finset.ne_of_mem_erase ha
        rw [Finset.mem_sdiff] at ha_sd
        exact lt_of_le_of_ne (hc_F.2 a ha_sd.1 ha_sd.2) (Ne.symm (hnone a ha_sd.1 hne))
    obtain ⟨ε, hε_pos, hball⟩ :=
      Metric.isOpen_iff.mp (hopen_B.inter hopen_out) t₂ ht₂_strict
    obtain ⟨s, ⟨hs_lo, hs_hi⟩, hs_out⟩ := ht₂_exit ht₂_lt (ε / 2) (half_pos hε_pos)
    have hs_ball : dist s t₂ < ε := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_lo)]
      have : s ≤ t₂ + ε / 2 := hs_hi.trans (min_le_right _ _)
      linarith
    obtain ⟨hs1, hs2⟩ := hball hs_ball
    refine hs_out ⟨fun a haB ↦ ?_, fun a haA ha_not ↦ ?_⟩
    · by_cases hap : a = p₁
      · rw [hap, hγ₂_sphere s]
      · exact (hs1 a (Finset.mem_erase.mpr ⟨hap, haB⟩)).le
    · by_cases hap : a = p₁
      · rw [hap, hγ₂_sphere s]
      · exact (hs2 a (Finset.mem_erase.mpr ⟨hap, Finset.mem_sdiff.mpr ⟨haA, ha_not⟩⟩)).le
  -- Conclude properties of (p₁, p₂, c)
  have htri_p : dist p₁ p₂ ≤ 2 * r := by
    calc dist p₁ p₂ ≤ dist p₁ c + dist c p₂ := dist_triangle _ _ _
      _ = dist c p₁ + dist c p₂ := by rw [dist_comm p₁ c]
      _ = 2 * r := by rw [hc_p₁, hp₂_dist]; ring
  have hpow_p : dist p₁ p₂ ^ q ≤ 2 ^ q * C := by
    calc dist p₁ p₂ ^ q ≤ (2 * r) ^ q := Real.rpow_le_rpow dist_nonneg htri_p hq.le
      _ = 2 ^ q * r ^ q := Real.mul_rpow (by norm_num) hr_pos.le
      _ = 2 ^ q * C := by
        dsimp [r]
        rw [← Real.rpow_mul hC.le, one_div_mul_cancel hq.ne', Real.rpow_one]
  have hsub_act : B ⊆ activePts q C A c := by
    intro a haB
    exact mem_activePts_iff.mpr
      ⟨activePts_subset q C A ξ haB, (dist_rpow_le_iff hq hC.le c a).mpr (hc_F.1 a haB)⟩
  have hbdry : ∀ a ∈ A, a ∈ activePts q C A c → a ∉ B → dist c a = r := by
    intro a haA ha_c ha_not
    have hle : dist c a ≤ r := (dist_rpow_le_iff hq hC.le c a).mp (mem_activePts_iff.mp ha_c).2
    exact le_antisymm hle (hc_F.2 a haA ha_not)
  exact ⟨p₁, hp₁A, p₂, hp₂A, c, hp₂_ne.symm, hpow_p,
    ⟨mem_sphere.mpr hc_p₁, mem_sphere.mpr hp₂_dist⟩, hsub_act, hbdry⟩

/-- General $r$-sphere position of a finite demand set $\mathcal{A}$: at most two points of
$\mathcal{A}$ lie on any sphere of radius $r$. -/
@[expose] def InGeneralSpherePosition {E : Type*} [MetricSpace E] (r : ℝ) (A : Finset E) : Prop :=
  ∀ z : E, ((A : Set E) ∩ Metric.sphere z r).ncard ≤ 2

/-- Four candidate subsets $S, S \setminus \{p_1\}, S \setminus \{p_2\},
S \setminus \{p_1, p_2\}$ tested at each sphere-intersection center in Line 11 of Algorithm 1. -/
noncomputable def fourCandSubsets {E : Type*} (S : Finset E) (p₁ p₂ : E) : List (Finset E) :=
  by classical exact [S, S.erase p₁, S.erase p₂, (S.erase p₁).erase p₂]

@[simp]
lemma length_fourCandSubsets {E : Type*} (S : Finset E) (p₁ p₂ : E) :
    (fourCandSubsets S p₁ p₂).length = 4 := by
  classical
  simp [fourCandSubsets]

lemma mem_fourCandSubsets_symm {E : Type*} {B S : Finset E} {p₁ p₂ : E}
    (h : B ∈ fourCandSubsets S p₁ p₂) :
    B ∈ fourCandSubsets S p₂ p₁ := by
  classical
  simp only [fourCandSubsets, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rw [Finset.erase_right_comm]
  tauto

/-- Membership characterization for `fourCandSubsets S p₁ p₂`. -/
lemma mem_fourCandSubsets_iff {E : Type*} [DecidableEq E] {B S : Finset E} {p₁ p₂ : E} :
    B ∈ fourCandSubsets S p₁ p₂ ↔
      B = S ∨ B = S.erase p₁ ∨ B = S.erase p₂ ∨ B = (S.erase p₁).erase p₂ := by
  classical
  simp only [fourCandSubsets, List.mem_cons, List.not_mem_nil, or_false]
  convert Iff.rfl

/-- Under `InGeneralSpherePosition (C ^ (1 / q)) A`, the active set of any point $\xi$ with
$|\mathrm{active}_C(\xi)| \ge 2$ belongs to `fourCandSubsets (activePts q C A c) p₁ p₂` as in
Line 11 of Algorithm 1. -/
theorem exists_two_sphere_center_activePts_mem_four
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {q C : ℝ} (hq : 0 < q) (hC : 0 < C)
    {A : Finset E} (hgp : InGeneralSpherePosition (C ^ (1 / q)) A)
    (ξ : E) (hcard : 2 ≤ (activePts q C A ξ).card) :
    ∃ p₁ ∈ A, ∃ p₂ ∈ A, ∃ c : E,
      p₁ ≠ p₂ ∧
      dist p₁ p₂ ^ q ≤ 2 ^ q * C ∧
      c ∈ Metric.sphere p₁ (C ^ (1 / q)) ∩ Metric.sphere p₂ (C ^ (1 / q)) ∧
      activePts q C A ξ ⊆ activePts q C A c ∧
      activePts q C A ξ ∈ fourCandSubsets (activePts q C A c) p₁ p₂ := by
  classical
  obtain ⟨p₁, hp₁A, p₂, hp₂A, c, hne, hpow, hcsph, hsub, hbdry⟩ :=
    exists_two_sphere_center_activePts_sdiff_subset hdim hq hC A ξ hcard
  set r := C ^ (1 / q)
  set S := activePts q C A c
  set B := activePts q C A ξ
  have hfin_inter : ((A : Set E) ∩ Metric.sphere c r).Finite :=
    A.finite_toSet.subset inter_subset_left
  have hpair_sub : ({p₁, p₂} : Set E) ⊆ (A : Set E) ∩ Metric.sphere c r := by
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | hx2
    · exact ⟨hp₁A, mem_sphere.mpr (by rw [dist_comm]; exact mem_sphere.mp hcsph.1)⟩
    · rw [mem_singleton_iff.mp hx2]
      exact ⟨hp₂A, mem_sphere.mpr (by rw [dist_comm]; exact mem_sphere.mp hcsph.2)⟩
  have hpair_eq : (A : Set E) ∩ Metric.sphere c r = {p₁, p₂} :=
    (Set.eq_of_subset_of_ncard_le hpair_sub
      ((hgp c).trans_eq (Set.ncard_pair hne).symm) hfin_inter).symm
  have hsdiff_sub : ∀ a ∈ S, a ∉ B → a = p₁ ∨ a = p₂ := by
    intro a haS ha_not
    have haA : a ∈ A := activePts_subset q C A c haS
    have hmem : a ∈ (A : Set E) ∩ Metric.sphere c r :=
      ⟨haA, mem_sphere.mpr (by rw [dist_comm]; exact hbdry a haA haS ha_not)⟩
    rw [hpair_eq] at hmem
    simpa using hmem
  refine ⟨p₁, hp₁A, p₂, hp₂A, c, hne, hpow, hcsph, hsub, ?_⟩
  change B ∈ [S, S.erase p₁, S.erase p₂, (S.erase p₁).erase p₂]
  by_cases hp1B : p₁ ∈ B <;> by_cases hp2B : p₂ ∈ B
  · have hBS : B = S := by
      refine Subset.antisymm hsub fun a haS ↦ ?_
      by_contra ha_not
      rcases hsdiff_sub a haS ha_not with rfl | rfl
      · exact ha_not hp1B
      · exact ha_not hp2B
    rw [hBS]; simp
  · have hBS : B = S.erase p₂ := by
      ext a
      simp only [Finset.mem_erase]
      constructor
      · intro haB
        exact ⟨fun h ↦ hp2B (h ▸ haB), hsub haB⟩
      · rintro ⟨hne2, haS⟩
        by_contra ha_not
        rcases hsdiff_sub a haS ha_not with rfl | rfl
        · exact ha_not hp1B
        · exact hne2 rfl
    rw [hBS]; simp
  · have hBS : B = S.erase p₁ := by
      ext a
      simp only [Finset.mem_erase]
      constructor
      · intro haB
        exact ⟨fun h ↦ hp1B (h ▸ haB), hsub haB⟩
      · rintro ⟨hne1, haS⟩
        by_contra ha_not
        rcases hsdiff_sub a haS ha_not with rfl | rfl
        · exact hne1 rfl
        · exact ha_not hp2B
    rw [hBS]; simp
  · have hBS : B = (S.erase p₁).erase p₂ := by
      ext a
      simp only [Finset.mem_erase]
      constructor
      · intro haB
        exact ⟨fun h ↦ hp2B (h ▸ haB), fun h ↦ hp1B (h ▸ haB), hsub haB⟩
      · rintro ⟨hne2, hne1, haS⟩
        by_contra ha_not
        rcases hsdiff_sub a haS ha_not with rfl | rfl
        · exact hne1 rfl
        · exact hne2 rfl
    rw [hBS]; simp

/-- Any finite set of at most two points in a metric space is automatically in general $r$-sphere
position. -/
theorem inGeneralSpherePosition_of_card_le_two {E : Type*} [MetricSpace E] (r : ℝ)
    {A : Finset E} (hcard : A.card ≤ 2) :
    InGeneralSpherePosition r A := by
  intro z
  calc ((A : Set E) ∩ Metric.sphere z r).ncard
    _ ≤ (A : Set E).ncard := Set.ncard_le_ncard Set.inter_subset_left A.finite_toSet
    _ = A.card := Set.ncard_coe_finset A
    _ ≤ 2 := hcard

private lemma not_collinear_strict_between_on_sphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E] (x₀ z : E) {v : E} (hv : v ≠ 0) {r a b d : ℝ}
    (hab : a < b) (hbd : b < d)
    (ha : x₀ + a • v ∈ Metric.sphere z r)
    (hb : x₀ + b • v ∈ Metric.sphere z r)
    (hd : x₀ + d • v ∈ Metric.sphere z r) : False := by
  have hda_pos : 0 < d - a := by linarith
  let θ : ℝ := (b - a) / (d - a)
  have hθ_pos : 0 < θ := div_pos (by linarith) hda_pos
  have h1θ_pos : 0 < 1 - θ := by
    have h1 : 1 - θ = (d - b) / (d - a) := by dsimp [θ]; field_simp [hda_pos.ne']; ring
    rw [h1]
    exact div_pos (by linarith) hda_pos
  let wa : E := (x₀ + a • v) - z
  let wb : E := (x₀ + b • v) - z
  let wd : E := (x₀ + d • v) - z
  have hwa : ‖wa‖ = r := by simpa [wa, dist_eq_norm] using mem_sphere.mp ha
  have hwb : ‖wb‖ = r := by simpa [wb, dist_eq_norm] using mem_sphere.mp hb
  have hwd : ‖wd‖ = r := by simpa [wd, dist_eq_norm] using mem_sphere.mp hd
  have hne : wa ≠ wd := by
    intro heq
    have hzero : (d - a) • v = 0 := by
      calc (d - a) • v = wd - wa := by dsimp [wa, wd]; rw [sub_smul]; abel
        _ = 0 := by rw [heq, sub_self]
    exact hv ((smul_eq_zero.mp hzero).resolve_left hda_pos.ne')
  have hcomb : wb = (1 - θ) • wa + θ • wd := by
    have hcoeff : b = (1 - θ) * a + θ * d := by dsimp [θ]; field_simp [hda_pos.ne']; ring
    have h1 : (1 - θ) • wa + θ • wd =
        (1 - θ + θ) • (x₀ - z) + ((1 - θ) * a + θ * d) • v := by
      dsimp [wa, wd]
      simp only [smul_sub, smul_add, smul_smul, add_smul]
      abel
    have h2 : wb = (1 : ℝ) • (x₀ - z) + b • v := by dsimp [wb]; rw [one_smul]; abel
    rw [h1, h2, ← hcoeff]
    have hsum1 : 1 - θ + θ = 1 := by ring
    rw [hsum1]
  have hlt := norm_combo_lt_of_ne hwa.le hwd.le hne h1θ_pos hθ_pos (by ring)
  rw [← hcomb, hwb] at hlt
  exact lt_irrefl r hlt

/-- Any collinear finite point set $\mathcal{A} \subseteq \{x_0 + t v : t \in \mathbb{R}\}$
($v \ne 0$) in a strictly convex real normed space is in general $r$-sphere position for every
radius $r \in \mathbb{R}$ (since a line intersects any strictly convex sphere in at most two
points). -/
theorem inGeneralSpherePosition_of_collinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] (x₀ : E) {v : E} (hv : v ≠ 0) (r : ℝ) {A : Finset E}
    (hcol : ∀ p ∈ A, ∃ t : ℝ, p = x₀ + t • v) :
    InGeneralSpherePosition r A := by
  intro z
  set S : Set E := (A : Set E) ∩ Metric.sphere z r
  have hno_three : ∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ p₃ ∈ S, p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃ := by
    intro p₁ hp₁ p₂ hp₂ p₃ hp₃
    by_contra hdist
    push Not at hdist
    rcases hdist with ⟨hne12, hne13, hne23⟩
    obtain ⟨t₁, ht₁⟩ := hcol p₁ (Finset.mem_coe.mp hp₁.1)
    obtain ⟨t₂, ht₂⟩ := hcol p₂ (Finset.mem_coe.mp hp₂.1)
    obtain ⟨t₃, ht₃⟩ := hcol p₃ (Finset.mem_coe.mp hp₃.1)
    have ht12 : t₁ ≠ t₂ := fun h ↦ hne12 (by rw [ht₁, ht₂, h])
    have ht13 : t₁ ≠ t₃ := fun h ↦ hne13 (by rw [ht₁, ht₃, h])
    have ht23 : t₂ ≠ t₃ := fun h ↦ hne23 (by rw [ht₂, ht₃, h])
    have hs1 : x₀ + t₁ • v ∈ Metric.sphere z r := ht₁ ▸ hp₁.2
    have hs2 : x₀ + t₂ • v ∈ Metric.sphere z r := ht₂ ▸ hp₂.2
    have hs3 : x₀ + t₃ • v ∈ Metric.sphere z r := ht₃ ▸ hp₃.2
    rcases lt_or_gt_of_ne ht12 with h12 | h21
    · rcases lt_or_gt_of_ne ht23 with h23 | h32
      · exact not_collinear_strict_between_on_sphere x₀ z hv h12 h23 hs1 hs2 hs3
      · rcases lt_or_gt_of_ne ht13 with h13 | h31
        · exact not_collinear_strict_between_on_sphere x₀ z hv h13 h32 hs1 hs3 hs2
        · exact not_collinear_strict_between_on_sphere x₀ z hv h31 h12 hs3 hs1 hs2
    · rcases lt_or_gt_of_ne ht13 with h13 | h31
      · exact not_collinear_strict_between_on_sphere x₀ z hv h21 h13 hs2 hs1 hs3
      · rcases lt_or_gt_of_ne ht23 with h23 | h32
        · exact not_collinear_strict_between_on_sphere x₀ z hv h23 h31 hs2 hs3 hs1
        · exact not_collinear_strict_between_on_sphere x₀ z hv h32 h21 hs3 hs2 hs1
  rcases S.eq_empty_or_nonempty with h_emp | ⟨c₁, hc₁⟩
  · rw [h_emp]; simp
  · by_cases h_sub : S ⊆ {c₁}
    · calc S.ncard ≤ ({c₁} : Set E).ncard := Set.ncard_le_ncard h_sub (finite_singleton c₁)
        _ = 1 := Set.ncard_singleton c₁
        _ ≤ 2 := by omega
    · obtain ⟨c₂, hc₂, hc2_ne⟩ : ∃ c₂ ∈ S, c₂ ≠ c₁ := by
        by_contra hall; push Not at hall
        exact h_sub fun x hx ↦ mem_singleton_iff.mpr (hall x hx)
      have h_pair : S ⊆ ({c₁, c₂} : Set E) := by
        intro c₃ hc₃
        rcases hno_three c₁ hc₁ c₂ hc₂ c₃ hc₃ with h12 | h13 | h23
        · exact (hc2_ne h12.symm).elim
        · exact mem_insert_iff.mpr (Or.inl h13.symm)
        · exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr h23.symm))
      have hfin_pair : ({c₁, c₂} : Set E).Finite := (finite_singleton c₂).insert c₁
      calc S.ncard ≤ ({c₁, c₂} : Set E).ncard := Set.ncard_le_ncard h_pair hfin_pair
        _ ≤ ({c₂} : Set E).ncard + 1 := Set.ncard_insert_le c₁ {c₂}
        _ = 2 := by rw [Set.ncard_singleton]

end SlidingBall

end Papers.arxiv_2203_00910
