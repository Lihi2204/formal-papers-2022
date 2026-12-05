module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Gupta, Sanjay Kumar Pant, "A note on
   squeezing function and its generalizations", arXiv:2211.14971,
   https://arxiv.org/abs/2211.14971. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14971.CaratheodoryBharali

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Sharp Circumradius Bounds and Bharali's Lempert Estimate for $d$-Balanced Domains

Sharp circumradius inclusions and the self-contained proof of Bharali's lower bound
(`arXiv:0601107`, Theorem 1.6) for bounded $d$-balanced domains, supporting Sections 2–3 of
Naveen Gupta and Sanjay Kumar Pant, *A note on squeezing function and its generalizations*
(`arXiv:2211.14971`):

* Sharp circumradius bound for arbitrary bounded $d$-balanced domains ($d_i \ge 1$):
  $\Omega \subseteq \mathbb{B}^n\!\left(0, \sqrt{2\!\left(1 - \frac{1}{L+1}\right)}\,
  R(\Omega)\right) \subseteq \mathbb{B}^n(0, \sqrt{2}\, R(\Omega))$, where $L = \max_i d_i$ and
  $R(\Omega) = \frac{1}{2}\mathrm{diam}(\Omega)$.
* Odd-weight circumradius bound $\Omega \subseteq \mathbb{B}^n(0, R(\Omega))$ when every weight
  $d_i$ is odd.
* Bharali's Lempert estimate (`arXiv:0601107`, Theorem 1.6 Half A) on bounded, convex,
  $d$-balanced domains: $h_{d,\Omega}(z)^L \le \tanh l_\Omega(0, z)$ for all $z \in \Omega$, and
  $h_{d,\Omega}(u)^L \le \|u\| / \alpha(\Omega)$ on $\mathbb{B}^n(0, \alpha(\Omega))$.

## Main declarations

* `Papers.arxiv_2211_14971.subset_ball_sqrt_one_sub_inv_mul_halfDiam`,
  `Papers.arxiv_2211_14971.subset_ball_sqrt_two_mul_halfDiam`,
  `Papers.arxiv_2211_14971.subset_ball_halfDiam_of_odd`: sharp circumradius bounds.
* `Papers.arxiv_2211_14971.dMinkowskiFunction_pow_le_tanh_lempertDistOn`:
  Bharali's Lempert lower bound $h_{d,\Omega}(z)^L \le \tanh l_\Omega(0, z)$.
* `Papers.arxiv_2211_14971.dMinkowskiFunction_pow_le_norm_div_innerBoundaryDist`:
  boundary-distance corollary $h_{d,\Omega}(u)^L \le \|u\| / \alpha(\Omega)$ on
  $\mathbb{B}^n(0, \alpha(\Omega))$.

## Source correspondence

In `main.tex`:

* Section 3 (lines 298–300, 320, 330–332, 439): $\Omega \subseteq \mathbb{B}^n(0, P)$ and
  Bharali's Theorem 1.6 Half A ($h_{d,\Omega}(z)^L \le \tanh l_\Omega(0, z)$ and
  $h_{d,\Omega}(u)^L \le \frac{1}{\alpha}\|u\|$).

## Formalization Notes

None.
-/

public section

open Filter Metric Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace Papers.arxiv_2211_14971

section CircumradiusBounds

variable {n : ℕ}

private lemma exists_mem_norm_lt [NeZero n] {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hopen : IsOpen Ω) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) :
    ∃ w ∈ Ω, ‖z‖ < ‖w‖ := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hopen z hz
  by_cases hz0 : z = 0
  · subst hz0
    let w : EuclideanSpace ℂ (Fin n) := ((δ / 2 : ℝ) : ℂ) • EuclideanSpace.single 0 1
    have hw_norm : ‖w‖ = δ / 2 := by
      dsimp [w]
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        PiLp.norm_single, norm_one, mul_one]
    refine ⟨w, hδ (by simpa [mem_ball_zero_iff, hw_norm] using half_lt_self hδ_pos), ?_⟩
    rw [norm_zero, hw_norm]
    exact half_pos hδ_pos
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let c : ℝ := 1 + δ / (2 * ‖z‖)
    have hc_pos : 0 < c := by positivity
    have hc_gt : 1 < c := by dsimp [c]; linarith [show 0 < δ / (2 * ‖z‖) by positivity]
    let w : EuclideanSpace ℂ (Fin n) := (c : ℂ) • z
    have hw_mem : w ∈ Ω := by
      refine hδ ?_
      rw [mem_ball, dist_eq_norm]
      have hsub : w - z = ((c - 1 : ℝ) : ℂ) • z := by
        change (c : ℂ) • z - z = ((c - 1 : ℝ) : ℂ) • z
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hc_gt.le)]
      have hc1 : c - 1 = δ / (2 * ‖z‖) := by dsimp [c]; ring
      rw [hc1]
      calc δ / (2 * ‖z‖) * ‖z‖ = δ / 2 := by field_simp [hz_pos.ne']
        _ < δ := half_lt_self hδ_pos
    have hw_norm : ‖w‖ = c * ‖z‖ := by
      dsimp [w]
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    refine ⟨w, hw_mem, ?_⟩
    rw [hw_norm]
    nlinarith

private lemma norm_sq_le_of_isDBalanced [NeZero n] {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hbdd : Bornology.IsBounded Ω) (hbal : IsDBalanced d Ω)
    {w : EuclideanSpace ℂ (Fin n)} (hw : w ∈ Ω) :
    ‖w‖ ^ 2 ≤ 2 * (1 - 1 / (((Finset.univ.sup d : ℕ) : ℝ) + 1)) * (halfDiam Ω) ^ 2 := by
  let L : ℕ := Finset.univ.sup d
  have hL_pos : 1 ≤ L := le_trans (hd 0) (Finset.le_sup (Finset.mem_univ (0 : Fin n)))
  let M : ℕ := L + 1
  have hM_ne : M ≠ 0 := by omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / M)
  have hζ_prim : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M hM_ne
  have hζ_norm : ‖ζ‖ = 1 := by
    have heq : 2 * Real.pi * Complex.I / (M : ℂ) = (((2 * Real.pi / M : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    dsimp [ζ]
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hpow_sum : ∀ i : Fin n, ∑ k ∈ Finset.range M, (ζ ^ k) ^ d i = 0 := fun i ↦ by
    have hdi_ne : d i ≠ 0 := by have := hd i; omega
    have hdi_lt : d i < M := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
    have hr_ne : ζ ^ d i ≠ 1 := hζ_prim.pow_ne_one_of_pos_of_lt hdi_ne hdi_lt
    have hr_pow : (ζ ^ d i) ^ M = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ_prim.pow_eq_one, one_pow]
    have hgeom := geom_sum_mul (ζ ^ d i) M
    rw [hr_pow, sub_self] at hgeom
    have hsum0 : ∑ k ∈ Finset.range M, (ζ ^ d i) ^ k = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr_ne)
    refine hsum0.symm ▸ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_mul, mul_comm k (d i), pow_mul]
  let z_ : ℕ → EuclideanSpace ℂ (Fin n) := fun k ↦ dBalancedDilate d (ζ ^ k) w
  have hz_mem : ∀ k : ℕ, z_ k ∈ Ω := fun k ↦
    hbal w hw (ζ ^ k) (by rw [norm_pow, hζ_norm, one_pow])
  have hz_norm : ∀ k : ℕ, ‖z_ k‖ = ‖w‖ := fun k ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [z_]
    rw [norm_mul, norm_pow, norm_pow, hζ_norm, one_pow, one_pow, one_mul]
  have hz_sum : ∑ k ∈ Finset.range M, z_ k = 0 := by
    ext i
    have hproj := map_sum (EuclideanSpace.proj (𝕜 := ℂ) i) z_ (Finset.range M)
    simp only [PiLp.proj_apply] at hproj
    rw [hproj, PiLp.zero_apply]
    have hterm : ∀ k : ℕ, z_ k i = (ζ ^ k) ^ d i * w i := fun k ↦ dBalancedDilate_apply d _ w i
    simp_rw [hterm, ← Finset.sum_mul, hpow_sum i, zero_mul]
  have hdouble_eq : ∑ k ∈ Finset.range M, ∑ ℓ ∈ Finset.range M, ‖z_ k - z_ ℓ‖ ^ 2 =
      2 * (M : ℝ) ^ 2 * ‖w‖ ^ 2 := by
    have hexp : ∀ k ℓ : ℕ, ‖z_ k - z_ ℓ‖ ^ 2 =
        ‖w‖ ^ 2 - 2 * (⟪z_ k, z_ ℓ⟫_ℂ).re + ‖w‖ ^ 2 := fun k ℓ ↦ by
      rw [norm_sub_sq (𝕜 := ℂ), hz_norm k, hz_norm ℓ]
      rfl
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    have hinner_zero : ∑ k ∈ Finset.range M, ∑ ℓ ∈ Finset.range M,
        2 * (⟪z_ k, z_ ℓ⟫_ℂ).re = 0 := by
      simp_rw [← Finset.mul_sum]
      have hre : (∑ k ∈ Finset.range M, ∑ ℓ ∈ Finset.range M, (⟪z_ k, z_ ℓ⟫_ℂ).re) =
          (⟪∑ k ∈ Finset.range M, z_ k, ∑ ℓ ∈ Finset.range M, z_ ℓ⟫_ℂ).re := by
        rw [sum_inner]
        simp_rw [inner_sum, Complex.re_sum]
      rw [hre, hz_sum, inner_zero_left, Complex.zero_re, mul_zero]
    rw [hinner_zero]
    ring
  have hdouble_le : ∑ k ∈ Finset.range M, ∑ ℓ ∈ Finset.range M, ‖z_ k - z_ ℓ‖ ^ 2 ≤
      (M : ℝ) * ((M : ℝ) - 1) * (4 * (halfDiam Ω) ^ 2) := by
    have hrow : ∀ k ∈ Finset.range M, ∑ ℓ ∈ Finset.range M, ‖z_ k - z_ ℓ‖ ^ 2 ≤
        ((M : ℝ) - 1) * (4 * (halfDiam Ω) ^ 2) := fun k hk ↦ by
      rw [← Finset.add_sum_erase _ _ hk, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
      have hterm_le : ∀ ℓ ∈ (Finset.range M).erase k,
          ‖z_ k - z_ ℓ‖ ^ 2 ≤ 4 * (halfDiam Ω) ^ 2 := fun ℓ _ ↦ by
        have hdist : ‖z_ k - z_ ℓ‖ ≤ 2 * halfDiam Ω := by
          rw [halfDiam_def, mul_div_cancel₀ _ two_ne_zero, ← dist_eq_norm]
          exact Metric.dist_le_diam_of_mem hbdd (hz_mem k) (hz_mem ℓ)
        calc ‖z_ k - z_ ℓ‖ ^ 2 ≤ (2 * halfDiam Ω) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hdist 2
          _ = 4 * (halfDiam Ω) ^ 2 := by ring
      have hsum_le := Finset.sum_le_sum hterm_le
      rw [Finset.sum_const, Finset.card_erase_of_mem hk, Finset.card_range, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one] at hsum_le
      exact hsum_le
    calc ∑ k ∈ Finset.range M, ∑ ℓ ∈ Finset.range M, ‖z_ k - z_ ℓ‖ ^ 2
        ≤ ∑ _k ∈ Finset.range M, ((M : ℝ) - 1) * (4 * (halfDiam Ω) ^ 2) :=
          Finset.sum_le_sum hrow
      _ = (M : ℝ) * ((M : ℝ) - 1) * (4 * (halfDiam Ω) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : 2 * (M : ℝ) ^ 2 * ‖w‖ ^ 2 ≤ (M : ℝ) * ((M : ℝ) - 1) * (4 * (halfDiam Ω) ^ 2) :=
    hdouble_eq ▸ hdouble_le
  rw [← le_div_iff₀' (by positivity : 0 < 2 * (M : ℝ) ^ 2)] at hle
  refine hle.trans_eq ?_
  have hM_eq : (M : ℝ) = ((Finset.univ.sup d : ℕ) : ℝ) + 1 := by
    dsimp [M, L]; push_cast; rfl
  rw [← hM_eq]
  field_simp [hM_pos.ne']
  ring

/-- Sharp circumradius inclusion for bounded open $d$-balanced domains ($d_i \ge 1$):
$\Omega \subseteq \mathbb{B}^n(0, \sqrt{2(1 - 1/(L+1))}\, R(\Omega))$
where $L = \max_i d_i$ and $R(\Omega) = \frac{1}{2}\mathrm{diam}(\Omega)$. -/
theorem subset_ball_sqrt_one_sub_inv_mul_halfDiam [NeZero n] {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) (hbal : IsDBalanced d Ω) :
    Ω ⊆ ball (0 : EuclideanSpace ℂ (Fin n))
      (Real.sqrt (2 * (1 - 1 / (((Finset.univ.sup d : ℕ) : ℝ) + 1))) * halfDiam Ω) := by
  intro z hz
  rw [mem_ball_zero_iff]
  have h0_mem : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω := zero_mem_of_isDBalanced hd hne hbal
  have hR_nn : 0 ≤ halfDiam Ω := by
    rw [halfDiam_def]
    exact div_nonneg Metric.diam_nonneg (by norm_num)
  have hL_pos : 1 ≤ Finset.univ.sup d :=
    le_trans (hd 0) (Finset.le_sup (Finset.mem_univ (0 : Fin n)))
  have hcoef_pos : 0 < 2 * (1 - 1 / (((Finset.univ.sup d : ℕ) : ℝ) + 1)) := by
    have hL1 : (1 : ℝ) ≤ (Finset.univ.sup d : ℕ) := by exact_mod_cast hL_pos
    have h1 : 1 / (((Finset.univ.sup d : ℕ) : ℝ) + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  by_cases hz0 : z = 0
  · subst hz0
    rw [norm_zero]
    obtain ⟨w₀, hw₀_mem, hw₀_pos⟩ := exists_mem_norm_lt hopen h0_mem
    have hsq₀ := norm_sq_le_of_isDBalanced hd hbdd hbal hw₀_mem
    rw [norm_zero] at hw₀_pos
    have hR_pos : 0 < halfDiam Ω := by
      refine lt_of_le_of_ne hR_nn fun hzero ↦ ?_
      rw [← hzero, zero_pow two_ne_zero, mul_zero] at hsq₀
      nlinarith [sq_nonneg ‖w₀‖, hw₀_pos]
    exact mul_pos (Real.sqrt_pos.mpr hcoef_pos) hR_pos
  · obtain ⟨w, hw_mem, hzw⟩ := exists_mem_norm_lt hopen hz
    have hsq := norm_sq_le_of_isDBalanced hd hbdd hbal hw_mem
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg w), Real.sqrt_mul hcoef_pos.le, Real.sqrt_sq hR_nn] at hsqrt
    exact hzw.trans_le hsqrt

/-- Universal $\sqrt{2}\, R(\Omega)$ circumradius bound for bounded open $d$-balanced domains
($d_i \ge 1$): $\Omega \subseteq \mathbb{B}^n(0, \sqrt{2}\, R(\Omega))$. -/
theorem subset_ball_sqrt_two_mul_halfDiam [NeZero n] {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbdd : Bornology.IsBounded Ω) (hbal : IsDBalanced d Ω) :
    Ω ⊆ ball (0 : EuclideanSpace ℂ (Fin n)) (Real.sqrt 2 * halfDiam Ω) := by
  have hsub := subset_ball_sqrt_one_sub_inv_mul_halfDiam hd hopen hne hbdd hbal
  refine hsub.trans (ball_subset_ball ?_)
  have hR_nn : 0 ≤ halfDiam Ω := by
    rw [halfDiam_def]; exact div_nonneg Metric.diam_nonneg (by norm_num)
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hR_nn
  have hinv_nn : 0 ≤ 1 / (((Finset.univ.sup d : ℕ) : ℝ) + 1) := by positivity
  linarith

/-- Odd-weight circumradius bound: when every weight $d_i$ is odd, any open bounded
$d$-balanced set satisfies $\Omega \subseteq \mathbb{B}^n(0, R(\Omega))$. -/
theorem subset_ball_halfDiam_of_odd [NeZero n] {d : Fin n → ℕ} (hd_odd : ∀ i, Odd (d i))
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hbal : IsDBalanced d Ω) :
    Ω ⊆ ball (0 : EuclideanSpace ℂ (Fin n)) (halfDiam Ω) := by
  intro z hz
  rw [mem_ball_zero_iff]
  obtain ⟨w, hw_mem, hzw⟩ := exists_mem_norm_lt hopen hz
  have hneg : -w ∈ Ω := by
    have heq : dBalancedDilate d (-1) w = -w := by
      ext i
      rw [dBalancedDilate_apply, (hd_odd i).neg_one_pow, neg_one_mul, PiLp.neg_apply]
    rw [← heq]
    exact hbal w hw_mem (-1) (by simp)
  have hdiam : dist w (-w) ≤ Metric.diam Ω := Metric.dist_le_diam_of_mem hbdd hw_mem hneg
  have hdist : dist w (-w) = 2 * ‖w‖ := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ w, norm_smul, Real.norm_of_nonneg (by norm_num)]
  rw [halfDiam_def]
  linarith

end CircumradiusBounds

/-! ### Bharali's Lempert Estimate (`arXiv:0601107`, Theorem 1.6 Half A) -/

section BharaliHalfA

variable {n : ℕ}

private lemma dBalancedDilate_mem_of_mem_closure {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbal : IsDBalanced d Ω) (hconv : Convex ℝ Ω) {w : EuclideanSpace ℂ (Fin n)}
    (hw : w ∈ closure Ω) {c : ℂ} (hc : ‖c‖ < 1) :
    dBalancedDilate d c w ∈ Ω := by
  by_contra hnot
  obtain ⟨f, hf⟩ := RCLike.geometric_hahn_banach_open_point (𝕜 := ℂ) hconv hopen hnot
  have hf_re : ∀ a ∈ Ω, (f a).re < (f (dBalancedDilate d c w)).re := hf
  let g : ℂ → ℂ := fun ζ ↦ f (dBalancedDilate d ζ w)
  let h : ℂ → ℂ := fun ζ ↦ Complex.exp (g ζ)
  have hg_diff : Differentiable ℂ g :=
    f.differentiable.comp (differentiable_dBalancedDilate_scalar d w)
  have hh_diff : Differentiable ℂ h := Complex.differentiable_exp.comp hg_diff
  have hre_le : ∀ ζ ∈ ball (0 : ℂ) 1, (g ζ).re ≤ (g c).re := fun ζ hζ ↦ by
    have hclosed : IsClosed {a : EuclideanSpace ℂ (Fin n) |
        (f (dBalancedDilate d ζ a)).re ≤ (g c).re} :=
      isClosed_Iic.preimage
        (Complex.continuous_re.comp
          (f.continuous.comp (differentiable_dBalancedDilate_vec d ζ).continuous))
    refine hclosed.closure_subset_iff.mpr (fun a ha ↦ ?_) hw
    exact (hf_re _ (hbal a ha ζ (mem_ball_zero_iff.mp hζ).le)).le
  have hmax : IsMaxOn (norm ∘ h) (ball (0 : ℂ) 1) c := fun ζ hζ ↦ by
    change ‖Complex.exp (g ζ)‖ ≤ ‖Complex.exp (g c)‖
    rw [Complex.norm_exp, Complex.norm_exp]
    exact Real.exp_le_exp.mpr (hre_le ζ hζ)
  have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hh_diff.differentiableOn
    (mem_ball_zero_iff.mpr hc) hmax (mem_ball_self zero_lt_one)
  have hnorm_eq : ‖h 0‖ = ‖h c‖ := congrArg norm heq
  have h0_mem : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω := zero_mem_of_isDBalanced hd hne hbal
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [dBalancedDilate_zero_scalar hd, map_zero]
  have hpos : 0 < (g c).re := by
    simpa using hf_re 0 h0_mem
  have hnorm0 : ‖h 0‖ = 1 := by simp [h, hg0]
  have hnormc : ‖h c‖ = Real.exp (g c).re := by simp [h, Complex.norm_exp]
  rw [hnorm0, hnormc] at hnorm_eq
  linarith [Real.one_lt_exp_iff.mpr hpos]

private lemma dMinkowskiFunction_le_one_of_mem_closure {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbal : IsDBalanced d Ω) (hconv : Convex ℝ Ω) {w : EuclideanSpace ℂ (Fin n)}
    (hw : w ∈ closure Ω) :
    dMinkowskiFunction d Ω w ≤ 1 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let t : ℝ := 1 + ε
  have ht_gt : 1 < t := by dsimp [t]; linarith
  have ht_pos : 0 < t := zero_lt_one.trans ht_gt
  have hnorm_inv : ‖((t : ℂ)⁻¹)‖ < 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    exact inv_lt_one_of_one_lt₀ ht_gt
  have hmem := dBalancedDilate_mem_of_mem_closure hd hopen hne hbal hconv hw hnorm_inv
  have hle : dMinkowskiFunction d Ω w ≤ t := by
    rw [dMinkowskiFunction_def]
    exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨ht_pos, hmem⟩
  exact hle

private lemma dMinkowskiFunction_pow_le_of_isHolomorphicDisc [NeZero n] {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) (hbal : IsDBalanced d Ω)
    (hconv : Convex ℝ Ω) {z : EuclideanSpace ℂ (Fin n)} {φ : ℂ → EuclideanSpace ℂ (Fin n)}
    (hφ : Complex.IsHolomorphicDisc Ω φ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (hφ0 : φ 0 = 0) (hφr : φ (r : ℂ) = z) :
    (dMinkowskiFunction d Ω z) ^ (Finset.univ.sup d) ≤ r := by
  let L : ℕ := Finset.univ.sup d
  have hL_pos : 1 ≤ L := le_trans (hd 0) (Finset.le_sup (Finset.mem_univ (0 : Fin n)))
  have hL_real_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have h0_mem : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω := zero_mem_of_isDBalanced hd hne hbal
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · have hz0 : z = 0 := by simpa [hφ0] using hφr.symm
    subst hz0
    rw [dMinkowskiFunction_zero d h0_mem, zero_pow (by omega)]
  · have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := (Complex.isHolomorphicDisc_iff.mp hφ).1
    have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) Ω := (Complex.isHolomorphicDisc_iff.mp hφ).2
    let ψ : Fin n → ℂ → ℂ := fun i ↦ dslope (fun ζ ↦ φ ζ i) 0
    have hψ_diff : ∀ i : Fin n, DifferentiableOn ℂ (ψ i) (ball (0 : ℂ) 1) := fun i ↦
      (Complex.differentiableOn_dslope (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)).mpr
        ((EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.comp_differentiableOn hφ_diff)
    have hψ_mul : ∀ (i : Fin n) (ζ : ℂ), ζ * ψ i ζ = φ ζ i := fun i ζ ↦ by
      have h0i : (fun w : ℂ ↦ φ w i) 0 = 0 := by simp [hφ0]
      simpa [ψ, smul_eq_mul] using sub_smul_dslope_of_zero (f := fun w : ℂ ↦ φ w i) h0i ζ
    let G : ℂ → EuclideanSpace ℂ (Fin n) :=
      fun ζ ↦ WithLp.toLp 2 (fun i ↦ ζ ^ (L - d i) * ψ i (ζ ^ L))
    have hpow_maps : MapsTo (fun ζ : ℂ ↦ ζ ^ L) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
      fun ζ hζ ↦ by
        rw [mem_ball_zero_iff, norm_pow]
        exact pow_lt_one₀ (norm_nonneg ζ) (mem_ball_zero_iff.mp hζ) (by omega)
    have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) 1) := by
      have hpi : DifferentiableOn ℂ (fun ζ : ℂ ↦ fun i : Fin n ↦ ζ ^ (L - d i) * ψ i (ζ ^ L))
          (ball (0 : ℂ) 1) :=
        differentiableOn_pi.mpr fun i ↦
          (differentiable_id.pow (L - d i)).differentiableOn.mul
            ((hψ_diff i).comp (differentiable_id.pow L).differentiableOn hpow_maps)
      exact (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toContinuousLinearEquiv
        |>.differentiable.comp_differentiableOn hpi
    have hG_dilate : ∀ ζ : ℂ, dBalancedDilate d ζ (G ζ) = φ (ζ ^ L) := fun ζ ↦ by
      ext i
      rw [dBalancedDilate_apply]
      have hdi : d i ≤ L := Finset.le_sup (Finset.mem_univ i)
      change ζ ^ d i * (ζ ^ (L - d i) * ψ i (ζ ^ L)) = φ (ζ ^ L) i
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hdi, hψ_mul i (ζ ^ L)]
    obtain ⟨C0, hC0⟩ := hbdd.subset_closedBall 0
    let C : ℝ := max C0 0
    have hC_nn : 0 ≤ C := le_max_right _ _
    have hΩ_C : ∀ w ∈ Ω, ‖w‖ ≤ C := fun w hw ↦
      (mem_closedBall_zero_iff.mp (hC0 hw)).trans (le_max_left _ _)
    let M : ℝ := Real.sqrt n * (2 * C)
    have hM_nn : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) (by positivity)
    have hG_norm : ∀ ζ ∈ ball (0 : ℂ) 1, 1 / 2 ≤ ‖ζ‖ ^ L → ‖G ζ‖ ≤ M :=
      fun ζ hζ hhalf ↦ by
        have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
        have hφ_le : ‖φ (ζ ^ L)‖ ≤ C := hΩ_C _ (hφ_maps (hpow_maps hζ))
        have hcoord : ∀ i : Fin n, ‖G ζ i‖ ≤ 2 * C := fun i ↦ by
          have hφi : ‖φ (ζ ^ L) i‖ ≤ C := (PiLp.norm_apply_le _ i).trans hφ_le
          have hψ_le : ‖ψ i (ζ ^ L)‖ ≤ 2 * C := by
            have hmul : (1 / 2 : ℝ) * ‖ψ i (ζ ^ L)‖ ≤ ‖ζ‖ ^ L * ‖ψ i (ζ ^ L)‖ :=
              mul_le_mul_of_nonneg_right hhalf (norm_nonneg _)
            have heq : ‖ζ‖ ^ L * ‖ψ i (ζ ^ L)‖ = ‖φ (ζ ^ L) i‖ := by
              rw [← norm_pow, ← norm_mul, hψ_mul i (ζ ^ L)]
            linarith
          have hpow_le : ‖ζ ^ (L - d i)‖ ≤ 1 := by
            rw [norm_pow]
            exact pow_le_one₀ (norm_nonneg ζ) hζ_lt.le
          change ‖ζ ^ (L - d i) * ψ i (ζ ^ L)‖ ≤ 2 * C
          rw [norm_mul]
          calc ‖ζ ^ (L - d i)‖ * ‖ψ i (ζ ^ L)‖ ≤ 1 * (2 * C) :=
                mul_le_mul hpow_le hψ_le (norm_nonneg _) zero_le_one
            _ = 2 * C := one_mul _
        have hsq : ‖G ζ‖ ^ 2 ≤ M ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hsum : ∑ i : Fin n, ‖G ζ i‖ ^ 2 ≤ ∑ _i : Fin n, (2 * C) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
          refine hsum.trans_eq ?_
          dsimp [M]
          conv_rhs => rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        exact le_of_sq_le_sq hsq hM_nn
    have hG_cl : ∀ ζ₀ ∈ ball (0 : ℂ) 1, G ζ₀ ∈ closure Ω := fun ζ₀ hζ₀ ↦ by
      by_contra hnot
      obtain ⟨f, u, hfu, huG⟩ :=
        RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hconv.closure isClosed_closure hnot
      let ε : ℝ := (f (G ζ₀)).re - u
      have hε_pos : 0 < ε := sub_pos.mpr huG
      let δ : ℝ := min (1 / 2) (ε / (‖f‖ * M + 1))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
      have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
      have hδ_mul : ‖f‖ * M * δ < ε := by
        have hfm_nn : 0 ≤ ‖f‖ * M := mul_nonneg (norm_nonneg f) hM_nn
        have h1 : ‖f‖ * M * δ ≤ ‖f‖ * M * (ε / (‖f‖ * M + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hfm_nn
        have h2 : ‖f‖ * M * (ε / (‖f‖ * M + 1)) < (‖f‖ * M + 1) * (ε / (‖f‖ * M + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε_pos (by positivity))
        rw [mul_div_cancel₀ _ (by positivity)] at h2
        exact h1.trans_lt h2
      have hcont : ContinuousAt (fun ρ : ℝ ↦ ρ ^ L) 1 := (continuous_pow L).continuousAt
      obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp
        (hcont.tendsto.eventually (Ioi_mem_nhds (by simp only [one_pow]; linarith : 1 - δ < 1 ^ L)))
      let ρ : ℝ := max ((‖ζ₀‖ + 1) / 2) (1 - min η (1 / 2) / 2)
      have hζ₀_lt1 : ‖ζ₀‖ < 1 := mem_ball_zero_iff.mp hζ₀
      have hζ₀_lt_ρ : ‖ζ₀‖ < ρ :=
        lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hρ_pos : 0 < ρ := lt_of_le_of_lt (norm_nonneg ζ₀) hζ₀_lt_ρ
      have hρ_lt1 : ρ < 1 := by
        refine max_lt (by linarith) ?_
        have : 0 < min η (1 / 2) := lt_min hη_pos (by norm_num)
        linarith
      have hρ_pow_gt : 1 - δ < ρ ^ L := by
        refine hη ?_
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hρ_lt1), neg_sub]
        have h1 : 1 - min η (1 / 2) / 2 ≤ ρ := le_max_right _ _
        have h2 : min η (1 / 2) ≤ η := min_le_left _ _
        linarith
      have hρ_half : 1 / 2 ≤ ρ ^ L := by linarith
      let H : ℂ → ℂ := fun ζ ↦ Complex.exp (f (G ζ))
      have hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ) 1) :=
        Complex.differentiable_exp.comp_differentiableOn
          (f.differentiable.comp_differentiableOn hG_diff)
      have hH_dc : DiffContOnCl ℂ H (ball (0 : ℂ) ρ) :=
        ⟨hH_diff.mono (ball_subset_ball hρ_lt1.le),
          hH_diff.continuousOn.mono
            ((closure_ball (0 : ℂ) hρ_pos.ne').trans_subset (closedBall_subset_ball hρ_lt1))⟩
      have hH_front : ∀ ζ ∈ frontier (ball (0 : ℂ) ρ),
          ‖H ζ‖ ≤ Real.exp (u + ‖f‖ * M * δ) := fun ζ hζ ↦ by
        rw [frontier_ball (0 : ℂ) hρ_pos.ne', mem_sphere_zero_iff_norm] at hζ
        have hζ_ball : ζ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hζ ▸ hρ_lt1)
        have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact hρ_pos.ne')
        let v : EuclideanSpace ℂ (Fin n) := dBalancedDilate d ((ρ : ℂ) / ζ) (φ (ζ ^ L))
        have hv_mem : v ∈ Ω := by
          refine hbal _ (hφ_maps (hpow_maps hζ_ball)) ((ρ : ℂ) / ζ) ?_
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, hζ, div_self hρ_pos.ne']
        have hv_eq : v = dBalancedDilate d (ρ : ℂ) (G ζ) := by
          dsimp [v]
          rw [← hG_dilate ζ, dBalancedDilate_mul, div_mul_cancel₀ _ hζ_ne]
        have hdiff_norm : ‖G ζ - v‖ ≤ M * (1 - ρ ^ L) := by
          have hcoord : ∀ i : Fin n, ‖(G ζ - v) i‖ ≤ (1 - ρ ^ L) * ‖G ζ i‖ := fun i ↦ by
            rw [PiLp.sub_apply, hv_eq, dBalancedDilate_apply]
            have hfac : G ζ i - (ρ : ℂ) ^ d i * G ζ i = (1 - (ρ : ℂ) ^ d i) * G ζ i := by ring
            rw [hfac, norm_mul]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hpow_le1 : ρ ^ d i ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt1.le
            have hpow_ge : ρ ^ L ≤ ρ ^ d i :=
              pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le (Finset.le_sup (Finset.mem_univ i))
            have hnorm_sub : ‖(1 : ℂ) - (ρ : ℂ) ^ d i‖ = 1 - ρ ^ d i := by
              have heq : (1 : ℂ) - (ρ : ℂ) ^ d i = ((1 - ρ ^ d i : ℝ) : ℂ) := by push_cast; rfl
              rw [heq, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hpow_le1)]
            rw [hnorm_sub]
            linarith
          have hsq : ‖G ζ - v‖ ^ 2 ≤ (M * (1 - ρ ^ L)) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            calc ∑ i : Fin n, ‖(G ζ - v) i‖ ^ 2
                ≤ ∑ i : Fin n, ((1 - ρ ^ L) * ‖G ζ i‖) ^ 2 :=
                  Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
              _ = (1 - ρ ^ L) ^ 2 * ‖G ζ‖ ^ 2 := by
                  simp_rw [mul_pow, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]
              _ ≤ (1 - ρ ^ L) ^ 2 * M ^ 2 := by
                  have hG_bd : ‖G ζ‖ ≤ M := hG_norm ζ hζ_ball (by rw [hζ]; exact hρ_half)
                  exact mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (norm_nonneg _) hG_bd 2) (sq_nonneg _)
              _ = (M * (1 - ρ ^ L)) ^ 2 := by ring
          exact le_of_sq_le_sq hsq
            (mul_nonneg hM_nn (sub_nonneg.mpr (pow_le_one₀ hρ_pos.le hρ_lt1.le)))
        have hre_diff : (f (G ζ)).re - (f v).re ≤ ‖f‖ * M * δ := by
          have h1 : (f (G ζ)).re - (f v).re = (f (G ζ - v)).re := by
            rw [map_sub, Complex.sub_re]
          rw [h1]
          calc (f (G ζ - v)).re ≤ ‖f (G ζ - v)‖ := Complex.re_le_norm _
            _ ≤ ‖f‖ * ‖G ζ - v‖ := f.le_opNorm _
            _ ≤ ‖f‖ * (M * (1 - ρ ^ L)) := mul_le_mul_of_nonneg_left hdiff_norm (norm_nonneg f)
            _ = ‖f‖ * M * (1 - ρ ^ L) := by ring
            _ ≤ ‖f‖ * M * δ :=
                mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (norm_nonneg f) hM_nn)
        have hfu_v : (f v).re < u := hfu v (subset_closure hv_mem)
        change ‖Complex.exp (f (G ζ))‖ ≤ Real.exp (u + ‖f‖ * M * δ)
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.mpr (by linarith)
      have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hH_dc
        hH_front (subset_closure (mem_ball_zero_iff.mpr hζ₀_lt_ρ))
      change ‖Complex.exp (f (G ζ₀))‖ ≤ Real.exp (u + ‖f‖ * M * δ) at hmax
      rw [Complex.norm_exp, Real.exp_le_exp] at hmax
      dsimp [ε] at hδ_mul
      linarith
    let s₀ : ℝ := r ^ ((L : ℝ)⁻¹)
    have hs₀_pos : 0 < s₀ := Real.rpow_pos_of_pos hr_pos _
    have hs₀_lt1 : s₀ < 1 := Real.rpow_lt_one hr_pos.le hr.2 (inv_pos.mpr hL_real_pos)
    have hs₀_pow : s₀ ^ L = r := by
      dsimp [s₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, inv_mul_cancel₀ hL_real_pos.ne',
        Real.rpow_one]
    have hs₀_cpow : (s₀ : ℂ) ^ L = (r : ℂ) := by
      rw [← Complex.ofReal_pow, hs₀_pow]
    have hs₀_ball : (s₀ : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hs₀_pos.le]
      exact hs₀_lt1
    have hz_eq : z = dBalancedDilate d (s₀ : ℂ) (G (s₀ : ℂ)) := by
      rw [hG_dilate (s₀ : ℂ), hs₀_cpow, hφr]
    have hGs₀_le : dMinkowskiFunction d Ω (G (s₀ : ℂ)) ≤ 1 :=
      dMinkowskiFunction_le_one_of_mem_closure hd hopen hne hbal hconv (hG_cl (s₀ : ℂ) hs₀_ball)
    have hmink_le : dMinkowskiFunction d Ω z ≤ s₀ := by
      rw [hz_eq, dMinkowskiFunction_dBalancedDilate hd hopen hne hbal (s₀ : ℂ) (G (s₀ : ℂ)),
        Complex.norm_real, Real.norm_of_nonneg hs₀_pos.le]
      exact mul_le_of_le_one_right hs₀_pos.le hGs₀_le
    calc (dMinkowskiFunction d Ω z) ^ L ≤ s₀ ^ L :=
          pow_le_pow_left₀ (dMinkowskiFunction_nonneg d Ω z) hmink_le L
      _ = r := hs₀_pow

/-- Bharali's Lempert estimate: for any open, nonempty, bounded, $d$-balanced,
convex set $\Omega \subseteq \mathbb{C}^n$ ($n \ge 1$, $d_i \ge 1$) and $z \in \Omega$,
$h_{d,\Omega}(z)^L \le \tanh l_\Omega(0, z)$ where $L = \max_i d_i$. -/
theorem dMinkowskiFunction_pow_le_tanh_lempertDistOn [NeZero n] {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) (hbal : IsDBalanced d Ω)
    (hconv : Convex ℝ Ω) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) :
    (dMinkowskiFunction d Ω z) ^ (Finset.univ.sup d) ≤
      Real.tanh (Complex.lempertDistOn Ω 0 z) := by
  let L : ℕ := Finset.univ.sup d
  have hL_pos : 1 ≤ L := le_trans (hd 0) (Finset.le_sup (Finset.mem_univ (0 : Fin n)))
  have hz_lt1 : dMinkowskiFunction d Ω z < 1 :=
    (mem_iff_dMinkowskiFunction_lt_one hd hopen hne hbal z).mp hz
  have hpow_nn : 0 ≤ (dMinkowskiFunction d Ω z) ^ L :=
    pow_nonneg (dMinkowskiFunction_nonneg d Ω z) L
  have hpow_lt1 : (dMinkowskiFunction d Ω z) ^ L < 1 :=
    pow_lt_one₀ (dMinkowskiFunction_nonneg d Ω z) hz_lt1 (by omega)
  let t : ℝ := (dMinkowskiFunction d Ω z + 1) / 2
  have ht_gt : dMinkowskiFunction d Ω z < t := by dsimp [t]; linarith
  have ht_lt1 : t < 1 := by dsimp [t]; linarith
  obtain ⟨s, ⟨hs_pos, hsu⟩, hst⟩ :=
    exists_lt_of_csInf_lt (dMinkowskiFunction_set_nonempty hd hopen hne hbal z) ht_gt
  have ht_pos : 0 < t := hs_pos.trans hst
  let w : EuclideanSpace ℂ (Fin n) := dBalancedDilate d ((t : ℂ)⁻¹) z
  have hw_mem : w ∈ Ω := by
    have heq : w = dBalancedDilate d (((s / t : ℝ) : ℂ)) (dBalancedDilate d ((s : ℂ)⁻¹) z) := by
      change dBalancedDilate d ((t : ℂ)⁻¹) z =
        dBalancedDilate d (((s / t : ℝ) : ℂ)) (dBalancedDilate d ((s : ℂ)⁻¹) z)
      rw [dBalancedDilate_mul]
      congr 1
      simp only [Complex.ofReal_div]
      field_simp [hs_pos.ne', ht_pos.ne']
    rw [heq]
    refine hbal _ hsu (((s / t : ℝ) : ℂ)) ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hs_pos.le ht_pos.le)]
    exact (div_le_one ht_pos).mpr hst.le
  let φ₀ : ℂ → EuclideanSpace ℂ (Fin n) := fun ζ ↦ dBalancedDilate d ζ w
  have hφ₀ : Complex.IsHolomorphicDisc Ω φ₀ :=
    ⟨(differentiable_dBalancedDilate_scalar d w).differentiableOn,
      fun ζ hζ ↦ hbal w hw_mem ζ (mem_ball_zero_iff.mp hζ).le⟩
  have hφ₀0 : φ₀ 0 = 0 := dBalancedDilate_zero_scalar hd w
  have hφ₀t : φ₀ (t : ℂ) = z := by
    dsimp [φ₀, w]
    rw [dBalancedDilate_mul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
      dBalancedDilate_one_scalar]
  have hne_set : {d' : ℝ | ∃ (φ : ℂ → EuclideanSpace ℂ (Fin n)) (r : ℝ),
      Complex.IsHolomorphicDisc Ω φ ∧ r ∈ Ico (0 : ℝ) 1 ∧ φ 0 = 0 ∧ φ (r : ℂ) = z ∧
      d' = Real.artanh r}.Nonempty :=
    ⟨Real.artanh t, φ₀, t, hφ₀, ⟨ht_pos.le, ht_lt1⟩, hφ₀0, hφ₀t, rfl⟩
  have hart_le : Real.artanh ((dMinkowskiFunction d Ω z) ^ L) ≤ Complex.lempertDistOn Ω 0 z := by
    rw [Complex.lempertDistOn_def]
    refine le_csInf hne_set ?_
    rintro _ ⟨φ, r, hφ, hr, hφ0, hφr, rfl⟩
    have hpow_le := dMinkowskiFunction_pow_le_of_isHolomorphicDisc hd hopen hne hbdd hbal hconv
      hφ hr hφ0 hφr
    exact Real.artanh_le_artanh (by linarith) hr.2 hpow_le
  have htanh := Real.tanh_strictMono.monotone hart_le
  rwa [Real.tanh_artanh ⟨by linarith, hpow_lt1⟩] at htanh

/-- Boundary-distance form of Bharali's Lempert estimate: on any open, nonempty, bounded,
$d$-balanced, convex set $\Omega \subseteq \mathbb{C}^n$ ($n \ge 1$, $d_i \ge 1$), every
$u \in \mathbb{B}^n(0, \alpha(\Omega))$ satisfies
$h_{d,\Omega}(u)^L \le \|u\| / \alpha(\Omega)$. -/
theorem dMinkowskiFunction_pow_le_norm_div_innerBoundaryDist [NeZero n] {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) (hbal : IsDBalanced d Ω)
    (hconv : Convex ℝ Ω) {u : EuclideanSpace ℂ (Fin n)}
    (hu : u ∈ ball (0 : EuclideanSpace ℂ (Fin n)) (innerBoundaryDist Ω)) :
    (dMinkowskiFunction d Ω u) ^ (Finset.univ.sup d) ≤ ‖u‖ / innerBoundaryDist Ω := by
  have h0_mem : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω := zero_mem_of_isDBalanced hd hne hbal
  have hα_pos : 0 < innerBoundaryDist Ω := innerBoundaryDist_pos hopen hbdd h0_mem
  have hu_lt : ‖u‖ < innerBoundaryDist Ω := mem_ball_zero_iff.mp hu
  let L : ℕ := Finset.univ.sup d
  have hL_pos : 1 ≤ L := le_trans (hd 0) (Finset.le_sup (Finset.mem_univ (0 : Fin n)))
  by_cases hu0 : u = 0
  · subst hu0
    rw [dMinkowskiFunction_zero d h0_mem, zero_pow (by omega), norm_zero, zero_div]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let α : ℝ := innerBoundaryDist Ω
    let r : ℝ := ‖u‖ / α
    have hr_nn : 0 ≤ r := div_nonneg hu_pos.le hα_pos.le
    have hr_lt1 : r < 1 := (div_lt_one hα_pos).mpr hu_lt
    let φ : ℂ → EuclideanSpace ℂ (Fin n) := fun ζ ↦ (ζ * ((α / ‖u‖ : ℝ) : ℂ)) • u
    have hφ_disc : Complex.IsHolomorphicDisc Ω φ := by
      refine ⟨((differentiable_id.mul_const _).smul_const u).differentiableOn, fun ζ hζ ↦ ?_⟩
      refine ball_innerBoundaryDist_subset hopen h0_mem (mem_ball_zero_iff.mpr ?_)
      have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
      dsimp [φ]
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc ‖ζ‖ * (α / ‖u‖) * ‖u‖ = ‖ζ‖ * α := by field_simp [hu_pos.ne']
        _ < 1 * α := mul_lt_mul_of_pos_right hζ_lt hα_pos
        _ = α := one_mul α
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφr : φ (r : ℂ) = u := by
      dsimp [φ, r]
      rw [← Complex.ofReal_mul]
      have hα_ne : α ≠ 0 := hα_pos.ne'
      have hmul : (‖u‖ / α) * (α / ‖u‖) = 1 := by field_simp [hα_ne, hu_pos.ne']
      rw [hmul, Complex.ofReal_one, one_smul]
    exact dMinkowskiFunction_pow_le_of_isHolomorphicDisc hd hopen hne hbdd hbal hconv
      hφ_disc ⟨hr_nn, hr_lt1⟩ hφ0 hφr

end BharaliHalfA

end Papers.arxiv_2211_14971
