module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "Mock theta functions and
   indefinite modular forms II", arXiv:2210.02280, https://arxiv.org/abs/2210.02280. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_02280.ZwegersCompletionPoles

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# $S$-Transformation of Zwegers's Completion $\widetilde{\Phi}^{[m,0]\,\ast}$ (Section 8.1)

This module completes the proof of Lemma 2.1 of `\cite{W2022c}`, cited in Section 8.1 of Minoru
Wakimoto, *Mock theta functions and indefinite modular forms II* (`arXiv:2210.02280v2`):

$$
\widetilde{\Phi}^{[m,0]\,\ast}\!\left(-\frac{1}{\tau}, \frac{z_1}{\tau}, \frac{z_2}{\tau},
0\right)
= \tau \, e^{\frac{2\pi i m}{\tau} z_1 z_2} \,
\widetilde{\Phi}^{[m,0]\,\ast}(\tau, z_1, z_2, 0).
$$

## Proof architecture

1. **Entire continuation**: Combining local boundedness near $0$
   (`completionDiff_bddAbove_near_zero`), lattice quasi-periodicity (`completionDiff_add_lattice`),
   and `Complex.differentiableOn_update_limUnder_of_bddAbove`, `completionDiff` extends to an
   entire function `completionExt`.
2. **Liouville for real $z_2 \in (0, 1)$**: The quasi-periodicity factor has unit norm when
   $z_2 \in \mathbb{R}$, so `completionExt` is bounded on $\mathbb{C}$, constant by Liouville's
   theorem (`Differentiable.exists_eq_const_of_bounded`), and zero by antisymmetry at $z_1 = z_2$.
3. **Identity Theorem**: Fixing $z_1 \notin \mathbb{Z}\tau + \mathbb{Z}$ and applying
   `AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero` on the connected domain
   $\mathbb{C} \setminus (\mathbb{Z}\tau + \mathbb{Z})$ gives `completionDiff_eq_zero` and
   `phiTildeAst_S_transform`.

## Source correspondence

Corresponds to `\cite{W2022c}`, Lemma 2.1, cited in `main.tex`
(`arXiv:2210.02280v2`), Section 8.1, lines 4036--4091.

## Formalization Notes

None.
-/

public section

open Complex Filter
open scoped BigOperators Real Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

/-! ### Entire continuation, Liouville, and Identity Theorem -/

private noncomputable def completionExt (m : ℕ) {τ : ℂ} (hτ : 0 < τ.im) (z2 z1 : ℂ) : ℂ :=
  @ite _ (z1 ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) (Classical.propDecidable _)
    (limUnder (𝓝[≠] z1) (fun u ↦ completionDiff m τ u z2))
    (completionDiff m τ z1 z2)

private lemma completionExt_of_mem (m : ℕ) {τ : ℂ} (hτ : 0 < τ.im) (z2 : ℂ) {z1 : ℂ}
    (hz1 : z1 ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    completionExt m hτ z2 z1 = limUnder (𝓝[≠] z1) (fun u ↦ completionDiff m τ u z2) := by
  dsimp only [completionExt]
  split_ifs
  rfl

private lemma completionExt_of_notMem (m : ℕ) {τ : ℂ} (hτ : 0 < τ.im) (z2 : ℂ) {z1 : ℂ}
    (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    completionExt m hτ z2 z1 = completionDiff m τ z1 z2 := by
  dsimp only [completionExt]
  split_ifs
  rfl

private lemma differentiable_completionExt {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {z2 : ℂ} (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    Differentiable ℂ (completionExt m hτ z2) := by
  intro w₀
  by_cases hw₀ : w₀ ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice
  · obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hw₀
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hab
    obtain ⟨δ, C, hδ, hδ_half, _, hC⟩ := completionDiff_bddAbove_near_zero hm hτ hz2
    let s : Set ℂ := Metric.ball w₀ δ
    have hs_mem : s ∈ 𝓝 w₀ := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)
    have hnotMem : ∀ u ∈ s \ {w₀}, u ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
      intro u ⟨hu_ball, hu_ne⟩ hu_lat
      have hv_ne : u - w₀ ≠ 0 := sub_ne_zero.mpr hu_ne
      have hv_lat : u - w₀ ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := sub_mem hu_lat hw₀
      have hge := mem_lattice_norm_ge hτ hv_lat hv_ne
      have hlt : ‖u - w₀‖ < δ := by simpa [s, Metric.mem_ball, Complex.dist_eq] using hu_ball
      have hm_lt : δ < min τ.im 1 := lt_of_le_of_lt hδ_half (half_lt_self (lt_min hτ zero_lt_one))
      linarith
    have hdiff_on : DifferentiableOn ℂ (fun u ↦ completionDiff m τ u z2) (s \ {w₀}) := fun u hu ↦
      (differentiableAt_completionDiff_fst hm hτ (hnotMem u hu) hz2).differentiableWithinAt
    have hbdd : BddAbove (norm ∘ (fun u ↦ completionDiff m τ u z2) '' (s \ {w₀})) := by
      refine ⟨‖cexp (-2 * π * I * m * a * z2)‖ * C, ?_⟩
      rintro y ⟨u, hu, rfl⟩
      have hv_ball : u - w₀ ∈ Metric.ball (0 : ℂ) δ \ {0} :=
        ⟨by simpa [s, Metric.mem_ball, Complex.dist_eq] using hu.1, sub_ne_zero.mpr hu.2⟩
      have hv_not : u - w₀ ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := fun hv_lat ↦
        hnotMem u hu (by simpa using add_mem hv_lat hw₀)
      have hu_eq : u = (u - w₀) + a * τ + b := by rw [← hab]; ring
      have hsh := completionDiff_add_lattice hm hτ hv_not hz2 a b
      rw [← hu_eq] at hsh
      change ‖completionDiff m τ u z2‖ ≤ _
      rw [hsh, norm_mul]
      exact mul_le_mul_of_nonneg_left (hC (u - w₀) hv_ball) (norm_nonneg _)
    have hupd := Complex.differentiableOn_update_limUnder_of_bddAbove hs_mem hdiff_on hbdd
    have hcongr : Set.EqOn (completionExt m hτ z2)
        (Function.update (fun u ↦ completionDiff m τ u z2) w₀
          (limUnder (𝓝[≠] w₀) (fun u ↦ completionDiff m τ u z2))) s := by
      intro u hu
      by_cases hu0 : u = w₀
      · subst hu0; simp [completionExt_of_mem m hτ z2 hw₀]
      · have hu_not : u ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := hnotMem u ⟨hu, hu0⟩
        rw [completionExt_of_notMem m hτ z2 hu_not, Function.update_of_ne hu0]
    exact (hupd.congr hcongr).differentiableAt hs_mem
  · have hopen : IsOpen ((UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice : Set ℂ)ᶜ :=
      isOpen_compl_lattice hτ
    have hev : completionExt m hτ z2 =ᶠ[𝓝 w₀] fun u ↦ completionDiff m τ u z2 :=
      Filter.eventually_of_mem (hopen.mem_nhds hw₀) fun u hu ↦
        completionExt_of_notMem m hτ z2 hu
    exact (differentiableAt_completionDiff_fst hm hτ hw₀ hz2).congr_of_eventuallyEq hev

private lemma ofReal_notMem_lattice {τ : ℂ} (hτ : 0 < τ.im) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (x : ℂ) ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  intro hx
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hx
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hab
  have him := congrArg Complex.im hab
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.ofReal_im] at him
  have ha : a = 0 := by
    have : (a : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right hτ.ne'
    exact_mod_cast this
  have hre := congrArg Complex.re hab
  rw [ha] at hre
  simp only [Int.cast_zero, zero_mul, zero_add, Complex.intCast_re, Complex.ofReal_re] at hre
  have h1 : (0 : ℤ) < b := by
    have : (0 : ℝ) < (b : ℝ) := by linarith
    exact_mod_cast this
  have h2 : b < 1 := by
    have : (b : ℝ) < 1 := by linarith
    exact_mod_cast this
  omega

private lemma completionDiff_eq_zero_of_real {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {z1 : ℂ}
    (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    completionDiff m τ z1 (x : ℂ) = 0 := by
  have hx_not : (x : ℂ) ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
    ofReal_notMem_lattice hτ hx0 hx1
  let F : ℂ → ℂ := completionExt m hτ (x : ℂ)
  have hF_diff : Differentiable ℂ F := differentiable_completionExt hm hτ hx_not
  let K : Set ℂ := (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * τ + (p.2 : ℂ)) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨M, hM⟩ := (hK_compact.image hF_diff.continuous.norm).bddAbove
  have hnot_bd : ∀ z : ℂ, z ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice → ‖F z‖ ≤ M := by
    intro z hz
    let a : ℤ := ⌊z.im / τ.im⌋
    let s : ℝ := z.im / τ.im - a
    let b : ℤ := ⌊z.re - (a + s) * τ.re⌋
    let t : ℝ := z.re - (a + s) * τ.re - b
    let w : ℂ := (s : ℂ) * τ + (t : ℂ)
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le _), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le⟩
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le _), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le⟩
    have hwK : w ∈ K := ⟨(s, t), ⟨hs_mem, ht_mem⟩, rfl⟩
    have hz_eq : z = w + a * τ + b := by
      apply Complex.ext
      · dsimp [w, s, t]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.intCast_re, Complex.intCast_im]
        ring
      · dsimp [w, s, t]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.intCast_re, Complex.intCast_im]
        field_simp [hτ.ne']; ring
    have hw_not : w ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := fun hw_lat ↦ by
      have habL : (a : ℂ) * τ + b ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
        refine PeriodPair.mem_lattice.mpr ⟨a, b, ?_⟩
        simp [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂]
      exact hz (by rw [hz_eq, add_assoc]; exact add_mem hw_lat habL)
    have hsh := completionDiff_add_lattice hm hτ hw_not hx_not a b
    rw [← hz_eq] at hsh
    have hunit : ‖cexp (-2 * π * I * m * a * (x : ℂ))‖ = 1 := by
      have hre : (-2 * π * I * (m : ℂ) * (a : ℂ) * (x : ℂ)).re = 0 := by
        rw [show -2 * π * I * (m : ℂ) * (a : ℂ) * (x : ℂ) =
            ((-2 * π * m * a * x : ℝ) : ℂ) * I by push_cast; ring,
          Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    have hFw : ‖F w‖ ≤ M := hM ⟨w, hwK, rfl⟩
    have hFz_eq : F z = completionDiff m τ z (x : ℂ) := completionExt_of_notMem m hτ (x : ℂ) hz
    have hFw_eq : F w = completionDiff m τ w (x : ℂ) := completionExt_of_notMem m hτ (x : ℂ) hw_not
    rw [hFz_eq, hsh, norm_mul, hunit, one_mul, ← hFw_eq]
    exact hFw
  have hall_bd : ∀ z : ℂ, ‖F z‖ ≤ M := by
    intro z
    by_cases hz_lat : z ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice
    · by_contra! hgt
      let ε : ℝ := (‖F z‖ - M) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ :=
        Metric.continuousAt_iff.mp (hF_diff.continuous.continuousAt (x := z)) ε hε
      let r : ℝ := min δ₁ (min τ.im 1) / 2
      have hr : 0 < r := div_pos (lt_min hδ₁ (lt_min hτ zero_lt_one)) zero_lt_two
      let w : ℂ := z + (r : ℂ)
      have hwr : dist w z < δ₁ := by
        dsimp only [w]
        rw [Complex.dist_eq, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le]
        calc r ≤ δ₁ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_lt_two.le
          _ < δ₁ := half_lt_self hδ₁
      have hw_not : w ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
        intro hw_lat
        have hdiff_lat : (r : ℂ) ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
          simpa [w] using sub_mem hw_lat hz_lat
        have hge := mem_lattice_norm_ge hτ hdiff_lat (Complex.ofReal_ne_zero.mpr hr.ne')
        rw [Complex.norm_real, Real.norm_of_nonneg hr.le] at hge
        have hr_lt : r < min τ.im 1 :=
          calc r ≤ min τ.im 1 / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_lt_two.le
            _ < min τ.im 1 := half_lt_self (lt_min hτ zero_lt_one)
        linarith
      have hFw_le : ‖F w‖ ≤ M := hnot_bd w hw_not
      have hdist : ‖F w - F z‖ < (‖F z‖ - M) / 2 := by
        simpa [Complex.dist_eq, ε] using hδ₁_bd hwr
      have htri := norm_sub_norm_le (F z) (F w)
      rw [norm_sub_rev] at htri
      linarith
    · exact hnot_bd z hz_lat
  have hrange_bd : Bornology.IsBounded (Set.range F) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨M, ?_⟩
    rintro y ⟨z, rfl⟩
    simpa [Metric.mem_closedBall, Complex.dist_eq] using hall_bd z
  obtain ⟨c, hc⟩ := hF_diff.exists_const_forall_eq_of_bounded hrange_bd
  have hanti := completionDiff_antisymm hm hτ hx_not hx_not
  have hzero_x : completionDiff m τ (x : ℂ) (x : ℂ) = 0 := by
    have h2 : 2 * completionDiff m τ (x : ℂ) (x : ℂ) = 0 := by linear_combination hanti
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hFz1 : F z1 = completionDiff m τ z1 (x : ℂ) := completionExt_of_notMem m hτ (x : ℂ) hz1
  have hFx : F (x : ℂ) = completionDiff m τ (x : ℂ) (x : ℂ) :=
    completionExt_of_notMem m hτ (x : ℂ) hx_not
  calc completionDiff m τ z1 (x : ℂ) = F z1 := hFz1.symm
    _ = c := hc z1
    _ = F (x : ℂ) := (hc (x : ℂ)).symm
    _ = 0 := hFx.trans hzero_x

/-- Vanishing of `completionDiff` off the period lattice $\mathbb{Z}\tau + \mathbb{Z}$. -/
theorem completionDiff_eq_zero {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    completionDiff m τ z1 z2 = 0 := by
  let U : Set ℂ := ((UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice : Set ℂ)ᶜ
  have hU_open : IsOpen U := isOpen_compl_lattice hτ
  have hU_pre : IsPreconnected U := (isPathConnected_compl_lattice hτ).isConnected.isPreconnected
  let g : ℂ → ℂ := fun w ↦ completionDiff m τ z1 w
  have hg_diff : DifferentiableOn ℂ g U := by
    intro w hw
    have h1 : DifferentiableAt ℂ (fun u ↦ -completionDiff m τ u z1) w :=
      (differentiableAt_completionDiff_fst hm hτ hw hz1).neg
    have heq : ∀ u ∈ U, g u = -completionDiff m τ u z1 := fun u hu ↦ by
      dsimp [g]; rw [completionDiff_antisymm hm hτ hu hz1]
    exact (h1.differentiableWithinAt).congr (fun u hu ↦ heq u hu) (heq w hw)
  have hg_an : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd hU_open
  have hhalf : (1 / 2 : ℂ) ∈ U := by
    have h := ofReal_notMem_lattice hτ
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    push_cast at h
    exact h
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 / 2 : ℂ), g w = 0 := by
    rw [Filter.frequently_iff]
    intro s hs
    obtain ⟨u, hu_open, hu_mem, hu_sub⟩ := mem_nhdsWithin.mp hs
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu_open (1 / 2 : ℂ) hu_mem
    let t : ℝ := min (ε / 2) (1 / 4)
    have ht : 0 < t := lt_min (half_pos hε) (by norm_num)
    have ht1 : (1 / 2 : ℝ) + t < 1 := by
      have : t ≤ 1 / 4 := min_le_right _ _
      linarith
    let w : ℂ := ((1 / 2 + t : ℝ) : ℂ)
    have hw_ne : w ≠ 1 / 2 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [w, Complex.ofReal_re, one_div, Complex.inv_re, Complex.re_ofNat,
        Complex.normSq_ofNat] at hre
      linarith
    have hw_ball : w ∈ Metric.ball (1 / 2 : ℂ) ε := by
      rw [Metric.mem_ball, Complex.dist_eq]
      have hsub : w - 1 / 2 = (t : ℂ) := by dsimp [w]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    refine ⟨w, hu_sub ⟨hball hw_ball, hw_ne⟩, ?_⟩
    exact completionDiff_eq_zero_of_real hm hτ (by linarith) ht1 hz1
  exact hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_pre hhalf hfreq hz2

/-- $S$-transformation of Zwegers's completion $\widetilde{\Phi}^{[m,0]\,\ast}$
(`\cite{W2022c}`, Lemma 2.1, cited in Section 8.1): for $m \in \mathbb{N}_+$,
$\mathrm{Im}\,\tau > 0$, and $z_1, z_2 \notin \mathbb{Z}\tau + \mathbb{Z}$,
$$
\widetilde{\Phi}^{[m,0]\,\ast}\!\left(-\frac{1}{\tau}, \frac{z_1}{\tau}, \frac{z_2}{\tau},
0\right)
= \tau \, e^{\frac{2\pi i m}{\tau} z_1 z_2} \,
\widetilde{\Phi}^{[m,0]\,\ast}(\tau, z_1, z_2, 0).
$$ -/
theorem phiTildeAst_S_transform {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    phiTildeAst m (-1 / τ) (z1 / τ) (z2 / τ) =
      τ * cexp (2 * π * I * m * z1 * z2 / τ) * phiTildeAst m τ z1 z2 := by
  have hτ0 : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  have hdiff := completionDiff_eq_zero hm hτ hz1 hz2
  rw [completionDiff_def, sub_eq_zero] at hdiff
  have hex : τ * cexp (2 * π * I * m * z1 * z2 / τ) *
      (τ⁻¹ * cexp (-2 * π * I * m * z1 * z2 / τ)) = 1 := by
    rw [mul_assoc, mul_left_comm (cexp _), ← mul_assoc τ, mul_inv_cancel₀ hτ0, one_mul,
      ← Complex.exp_add, show 2 * π * I * m * z1 * z2 / τ + -2 * π * I * m * z1 * z2 / τ = 0 by
        ring,
      Complex.exp_zero]
  calc
    phiTildeAst m (-1 / τ) (z1 / τ) (z2 / τ)
      = (τ * cexp (2 * π * I * m * z1 * z2 / τ) * (τ⁻¹ * cexp (-2 * π * I * m * z1 * z2 / τ))) *
          phiTildeAst m (-1 / τ) (z1 / τ) (z2 / τ) := by rw [hex, one_mul]
    _ = τ * cexp (2 * π * I * m * z1 * z2 / τ) *
          (τ⁻¹ * cexp (-2 * π * I * m * z1 * z2 / τ) *
            phiTildeAst m (-1 / τ) (z1 / τ) (z2 / τ)) := by ring
    _ = τ * cexp (2 * π * I * m * z1 * z2 / τ) * phiTildeAst m τ z1 z2 := by rw [hdiff]

end Papers.arxiv_2210_02280
