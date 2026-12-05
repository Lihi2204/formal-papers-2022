module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thais de Lima Silva, Lucas Borges, Leandro
   Aolita, "Fourier-based quantum signal processing", arXiv:2206.02826,
   https://arxiv.org/abs/2206.02826. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02826.Defs
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# Complementary Fourier Series (Fejér–Riesz Factorization)

This module proves **Lemma 4** (`lem:complementary`, `main.tex:399-456`) of Thais de Lima Silva,
Lucas Borges, and Leandro Aolita, *Fourier-based quantum signal processing* (`arXiv:2206.02826`):
given any complex trigonometric polynomial $\tilde{g}_q(x) = \sum_{m=-q/2}^{q/2} c_m e^{imx}$
($q = 2d$ even) satisfying $|\tilde{g}_q(x)| \le 1$ on $[-\pi, \pi]$, there exists a complementary
Fourier series $\tilde{h}_q(x) = \sum_{m=-q/2}^{q/2} b_m e^{imx}$ of the same order such that
$U_{\tilde{g}_q \tilde{h}_q}(x) \in SU(2)$ for all $x \in \mathbb{R}$.

We also prove the real-coefficients specialization needed in Appendix A (`app:proofFourier`) when
the autocorrelation trigonometric polynomial has real symmetric coefficients.

## Main results

- `Papers.arxiv_2206_02826.fejer_riesz_factorization`: Fejér–Riesz spectral factorization for
  any Hermitian-symmetric nonnegative trigonometric polynomial, preserving reality of coefficients
  when the input is real and even.
- `Papers.arxiv_2206_02826.complementary_fourier_series`: **Lemma 4** (`lem:complementary`).
- `Papers.arxiv_2206_02826.real_fejer_riesz_cosine_sine`: real-coefficient cosine/sine
  complement used in Appendix A.
-/

public section

namespace Papers.arxiv_2206_02826

open Polynomial Filter Topology

/-! ### Autocorrelation Laurent coefficients and $2\pi$-periodicity -/

/-- Autocorrelation Laurent coefficients $a_k$ of $G(e^{ix}) = 1 - |\tilde{g}_{2d}(x)|^2$
(`main.tex:418-422`). -/
noncomputable def autocorrCoeff (d : ℕ) (c : ℤ → ℂ) (k : ℤ) : ℂ :=
  (if k = 0 then 1 else 0) -
    ∑ l ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
      if -(d : ℤ) ≤ l - k ∧ l - k ≤ (d : ℤ) then c l * star (c (l - k)) else 0

/-- Periodicity of `fourierSeries`: adding $2\pi$ does not change $\tilde{g}_{2d}(x)$. -/
theorem fourierSeries_add_two_pi (d : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    fourierSeries d c (x + 2 * Real.pi) = fourierSeries d c x := by
  rw [fourierSeries_eq, fourierSeries_eq]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  have hper : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
      (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [hper, mul_one]

/-- Every real number is congruent modulo $2\pi$ to a point in $[-\pi, \pi]$. -/
theorem exists_mem_Icc_pi_add_int_mul_two_pi (x : ℝ) :
    ∃ y ∈ Set.Icc (-Real.pi) Real.pi, ∃ n : ℤ, x = y + n * (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let n : ℤ := ⌊(x + Real.pi) / (2 * Real.pi)⌋
  refine ⟨x - n * (2 * Real.pi), ?_, n, by ring⟩
  have h1 : (n : ℝ) ≤ (x + Real.pi) / (2 * Real.pi) := Int.floor_le _
  have h2 : (x + Real.pi) / (2 * Real.pi) < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have h1' : (n : ℝ) * (2 * Real.pi) ≤ x + Real.pi := (le_div_iff₀ h2pi).mp h1
  have h2' : x + Real.pi < ((n : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp h2
  constructor <;> linarith

/-- A uniform bound on $[-\pi, \pi]$ extends to all $x \in \mathbb{R}$ by $2\pi$-periodicity. -/
theorem norm_fourierSeries_le_all {d : ℕ} {c : ℤ → ℂ} {M : ℝ}
    (hM : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, ‖fourierSeries d c x‖ ≤ M) (x : ℝ) :
    ‖fourierSeries d c x‖ ≤ M := by
  obtain ⟨y, hy, n, rfl⟩ := exists_mem_Icc_pi_add_int_mul_two_pi x
  have hper : fourierSeries d c (y + n * (2 * Real.pi)) = fourierSeries d c y := by
    rw [fourierSeries_eq, fourierSeries_eq]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
    have hexp : Complex.exp (Complex.I * (m : ℂ) * ((n * (2 * Real.pi) : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (m : ℂ) * ((n * (2 * Real.pi) : ℝ) : ℂ) =
        ((m * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (m * n)
    rw [hexp, mul_one]
  rw [hper]
  exact hM y hy

theorem autocorrCoeff_neg (d : ℕ) (c : ℤ → ℂ) (k : ℤ) :
    autocorrCoeff d c (-k) = star (autocorrCoeff d c k) := by
  unfold autocorrCoeff
  rw [star_sub]
  congr 1
  · by_cases hk : k = 0
    · simp [hk]
    · have hnk : -k ≠ 0 := by omega
      simp [hk, hnk]
  · rw [star_sum]
    have hstar_ite : ∀ l : ℤ,
        star (if -(d : ℤ) ≤ l - k ∧ l - k ≤ (d : ℤ) then c l * star (c (l - k)) else 0) =
        if -(d : ℤ) ≤ l - k ∧ l - k ≤ (d : ℤ) then star (c l * star (c (l - k))) else 0 := by
      intro l; split_ifs <;> simp
    simp only [hstar_ite]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun l _ ↦ l + k) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_Icc, sub_neg_eq_add] at hl ⊢
      omega
    · intro _ _ _ _ h; omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      refine ⟨m - k, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc, sub_neg_eq_add]
      omega
    · intro l _
      simp [star_mul]

/-- Expansion $1 - |\tilde{g}_{2d}(x)|^2 = \sum_{k=-2d}^{2d} a_k e^{ikx}$
(`main.tex:416-423`). -/
theorem one_sub_norm_sq_fourierSeries (d : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    ((1 - ‖fourierSeries d c x‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ Finset.Icc (-(2 * (d : ℤ))) (2 * (d : ℤ)),
        autocorrCoeff d c k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  have hnorm : ((‖fourierSeries d c x‖ ^ 2 : ℝ) : ℂ) =
      fourierSeries d c x * star (fourierSeries d c x) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_sub, Complex.ofReal_one, hnorm]
  have h1 : ∑ k ∈ Finset.Icc (-(2 * (d : ℤ))) (2 * (d : ℤ)),
      (if k = 0 then (1 : ℂ) else 0) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) = 1 := by
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h0
      exact (h0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim
  simp only [autocorrCoeff, sub_mul, Finset.sum_sub_distrib, h1]
  congr 1
  rw [fourierSeries_eq, star_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, star_mul, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_ofReal, map_intCast]
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun m _ ↦ l - m) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_Icc] at hm
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  · intro _ _ _ _ h; omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    refine ⟨l - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro m hm
    rw [Finset.mem_Icc] at hm
    simp only [sub_sub_cancel, ← Complex.star_def]
    rw [show c l * Complex.exp (Complex.I * ↑l * ↑x) *
        (Complex.exp (-Complex.I * ↑m * ↑x) * star (c m)) =
      c l * star (c m) * (Complex.exp (Complex.I * ↑l * ↑x) *
        Complex.exp (-Complex.I * ↑m * ↑x)) by ring, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-! ### Fejér–Riesz spectral factorization theorem -/

private noncomputable def invConj (z : ℂ) : ℂ := (star z)⁻¹

private lemma invConj_invConj (z : ℂ) : invConj (invConj z) = z := by
  unfold invConj
  rw [star_inv₀, star_star, inv_inv]

private lemma norm_invConj (z : ℂ) : ‖invConj z‖ = ‖z‖⁻¹ := by
  simp [invConj]

private lemma invConj_eq_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : invConj z = z := by
  have hmul : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  unfold invConj
  exact (eq_inv_of_mul_eq_one_left hmul).symm

private lemma exp_I_mul_invConj (x : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) = (Complex.exp (Complex.I * (x : ℂ)))⁻¹ := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  simp

private lemma multiset_prod_ne_zero_of_forall {s : Multiset ℂ} (hs : ∀ z ∈ s, z ≠ 0) :
    s.prod ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact mul_ne_zero (hs a (Multiset.mem_cons_self a s))
      (ih fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz))

private lemma star_multiset_prod_complex (s : Multiset ℂ) :
    star s.prod = (s.map star).prod := by
  simp only [Complex.star_def, map_multiset_prod]

/-- A polynomial over $\mathbb{C}$ vanishing at $e^{ix}$ for all $x \in \mathbb{R}$ is zero. -/
theorem poly_eq_zero_of_eval_exp_eq_zero {P : ℂ[X]}
    (h : ∀ x : ℝ, P.eval (Complex.exp (Complex.I * (x : ℂ))) = 0) : P = 0 := by
  by_contra hP
  let f : ℕ → ℂ := fun n ↦ Complex.exp (Complex.I * ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ))
  have hfin : (Set.range f).Finite := by
    refine (P.roots.toFinset.finite_toSet).subset ?_
    rintro z ⟨n, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact h ((n + 1 : ℕ) : ℝ)⁻¹
  have hinj : Function.Injective f := by
    intro a b hab
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hab
    have h1 : (Complex.I * ((((a + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)).im = ((a + 1 : ℕ) : ℝ)⁻¹ := by
      rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have h2 : (Complex.I * ((((b + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im =
        ((b + 1 : ℕ) : ℝ)⁻¹ + (k : ℝ) * (2 * Real.pi) := by
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) = (((2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [h2pi, Complex.add_im, Complex.mul_im, Complex.mul_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im]
      ring
    have him : ((a + 1 : ℕ) : ℝ)⁻¹ = ((b + 1 : ℕ) : ℝ)⁻¹ + (k : ℝ) * (2 * Real.pi) := by
      rw [← h1, ← h2, hk]
    have ha_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ)⁻¹ := by positivity
    have hb_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ)⁻¹ := by positivity
    have ha_le : ((a + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_cast; omega)
    have hb_le : ((b + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_cast; omega)
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hk0 : k = 0 := by
      by_contra hk_ne
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
        nlinarith
    subst hk0
    simp only [Int.cast_zero, zero_mul, add_zero] at him
    have hinv : ((a + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) := inv_injective him
    have hab' : a + 1 = b + 1 := by exact_mod_cast hinv
    omega
  exact (Set.infinite_range_of_injective hinj) hfin

/-- Any root on the unit circle of a polynomial associated to a nonnegative trigonometric
polynomial has even multiplicity. -/
private lemma even_rootMultiplicity_unit_circle {m : ℕ} {P : ℂ[X]} (hP0 : P ≠ 0)
    (hnonneg : ∀ x : ℝ,
      (Complex.exp (-(Complex.I * (m : ℂ) * (x : ℂ))) *
        P.eval (Complex.exp (Complex.I * (x : ℂ)))).im = 0 ∧
      0 ≤ (Complex.exp (-(Complex.I * (m : ℂ) * (x : ℂ))) *
        P.eval (Complex.exp (Complex.I * (x : ℂ)))).re)
    {r : ℂ} (hr : ‖r‖ = 1) : Even (P.rootMultiplicity r) := by
  by_contra hnot
  have hodd : Odd (P.rootMultiplicity r) := Nat.not_even_iff_odd.mp hnot
  set k := P.rootMultiplicity r
  obtain ⟨Q, hPQ, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 r
  have hQr : Q.eval r ≠ 0 := fun h0 ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  set θ : ℝ := Complex.arg r
  have hr_eq : Complex.exp (Complex.I * (θ : ℂ)) = r := by
    have h := Complex.norm_mul_exp_arg_mul_I r
    rw [hr, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h
  let g : ℝ → ℂ := fun t ↦
    Complex.exp (-(Complex.I * (m : ℂ) * ((θ + t : ℝ) : ℂ))) *
      P.eval (Complex.exp (Complex.I * ((θ + t : ℝ) : ℂ)))
  let f : ℝ → ℂ := fun t ↦ g t / ((t : ℂ) ^ k)
  let L : ℂ := Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ))) *
    (r * Complex.I) ^ k * Q.eval r
  have hL_ne : L ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero k ?_)) hQr
    refine mul_ne_zero ?_ Complex.I_ne_zero
    intro h0; simp [h0] at hr
  have hquot : Tendsto (fun t : ℝ ↦ (Complex.exp (Complex.I * (t : ℂ)) - 1) / (t : ℂ))
      (𝓝[≠] (0 : ℝ)) (𝓝 Complex.I) := by
    have hexp_slope : Tendsto (fun z : ℂ ↦ (Complex.exp z - 1) / z) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      have hslope := (Complex.hasDerivAt_exp 0).tendsto_slope_zero
      rw [Complex.exp_zero] at hslope
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z _
      simp only [zero_add, smul_eq_mul, div_eq_inv_mul]
    have hmap : Tendsto (fun t : ℝ ↦ Complex.I * (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun t : ℝ ↦ Complex.I * (t : ℂ)) := by fun_prop
        simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left
          (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht)
    have hcomp := (hexp_slope.comp hmap).const_mul Complex.I
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp only [Function.comp_apply]
    field_simp [Complex.I_ne_zero, htC]
  have hcont_exp : Tendsto (fun t : ℝ ↦ Complex.exp (-(Complex.I * (m : ℂ) * ((θ + t : ℝ) : ℂ))))
      (𝓝[≠] (0 : ℝ)) (𝓝 (Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ))))) := by
    have hc : Continuous (fun t : ℝ ↦
        Complex.exp (-(Complex.I * (m : ℂ) * ((θ + t : ℝ) : ℂ)))) := by
      fun_prop
    have h0 := hc.continuousAt (x := (0 : ℝ))
    simpa using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have hcont_Q : Tendsto (fun t : ℝ ↦ Q.eval (Complex.exp (Complex.I * ((θ + t : ℝ) : ℂ))))
      (𝓝[≠] (0 : ℝ)) (𝓝 (Q.eval r)) := by
    have hc : Continuous (fun t : ℝ ↦ Q.eval (Complex.exp (Complex.I * ((θ + t : ℝ) : ℂ)))) :=
      Q.continuous.comp (by fun_prop)
    have h0 := hc.continuousAt (x := (0 : ℝ))
    simpa [hr_eq] using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have hf_tendsto : Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 L) := by
    have hprod : Tendsto (fun t : ℝ ↦
        Complex.exp (-(Complex.I * (m : ℂ) * ((θ + t : ℝ) : ℂ))) *
          (r * ((Complex.exp (Complex.I * (t : ℂ)) - 1) / (t : ℂ))) ^ k *
          Q.eval (Complex.exp (Complex.I * ((θ + t : ℝ) : ℂ))))
        (𝓝[≠] (0 : ℝ)) (𝓝 L) :=
      (hcont_exp.mul ((hquot.const_mul r).pow k)).mul hcont_Q
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    dsimp only [f, g]
    rw [hPQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    have hexp_split : Complex.exp (Complex.I * ((θ + t : ℝ) : ℂ)) - r =
        r * (Complex.exp (Complex.I * (t : ℂ)) - 1) := by
      rw [Complex.ofReal_add, mul_add, Complex.exp_add, hr_eq]; ring
    rw [hexp_split]
    change _ = _ / (t : ℂ) ^ k
    rw [show P.rootMultiplicity r = k from rfl, ← mul_div_assoc, div_pow]
    field_simp [pow_ne_zero k htC]
  have hre_tendsto_pos : Tendsto (fun t : ℝ ↦ (f t).re) (𝓝[>] (0 : ℝ)) (𝓝 L.re) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (hf_tendsto.mono_left (nhdsWithin_mono _ (fun _ ht ↦ ne_of_gt ht)))
  have hre_tendsto_neg : Tendsto (fun t : ℝ ↦ (f t).re) (𝓝[<] (0 : ℝ)) (𝓝 L.re) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (hf_tendsto.mono_left (nhdsWithin_mono _ (fun _ ht ↦ ne_of_lt ht)))
  have him_tendsto : Tendsto (fun t : ℝ ↦ (f t).im) (𝓝[>] (0 : ℝ)) (𝓝 L.im) :=
    Complex.continuous_im.continuousAt.tendsto.comp
      (hf_tendsto.mono_left (nhdsWithin_mono _ (fun _ ht ↦ ne_of_gt ht)))
  have hf_val : ∀ t : ℝ, f t = (((g t).re / t ^ k : ℝ) : ℂ) := by
    intro t
    have hgim : (g t).im = 0 := (hnonneg (θ + t)).1
    have hgeq : g t = ((g t).re : ℂ) := Complex.ext rfl (by simp [hgim])
    dsimp only [f]
    conv_lhs => rw [hgeq]
    rw [Complex.ofReal_div, Complex.ofReal_pow]
  have hL_im : L.im = 0 := by
    have hzero : (fun t : ℝ ↦ (f t).im) = fun _ ↦ (0 : ℝ) := by
      ext t; rw [hf_val t, Complex.ofReal_im]
    rw [hzero] at him_tendsto
    exact tendsto_nhds_unique him_tendsto tendsto_const_nhds
  have hL_re_nonneg : 0 ≤ L.re := by
    refine ge_of_tendsto hre_tendsto_pos ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hf_val t, Complex.ofReal_re]
    exact div_nonneg (hnonneg (θ + t)).2 (pow_nonneg (le_of_lt ht) k)
  have hL_re_nonpos : L.re ≤ 0 := by
    refine le_of_tendsto hre_tendsto_neg ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hf_val t, Complex.ofReal_re]
    exact div_nonpos_of_nonneg_of_nonpos (hnonneg (θ + t)).2 (le_of_lt (hodd.pow_neg ht))
  have hL_re : L.re = 0 := le_antisymm hL_re_nonpos hL_re_nonneg
  exact hL_ne (Complex.ext hL_re hL_im)

/-- There exists a real angle $x_0$ at which a nonzero polynomial does not vanish on $e^{ix_0}$. -/
private lemma exists_real_eval_exp_ne_zero {q : ℂ[X]} (hq : q ≠ 0) :
    ∃ x : ℝ, q.eval (Complex.exp (Complex.I * (x : ℂ))) ≠ 0 := by
  by_contra h
  push Not at h
  exact hq (poly_eq_zero_of_eval_exp_eq_zero h)

/-- **Fejér–Riesz spectral factorization** (complex and real-even cases):
every Hermitian-symmetric nonnegative trigonometric polynomial
$G(x) = \sum_{k=-D}^{D} a_k e^{ikx}$ factors as $G(x) = |Q(e^{ix})|^2$ for a polynomial
$Q \in \mathbb{C}[X]$ of degree $\le D$; moreover, if all $a_k$ are real (so $a_{-k} = a_k$),
then $Q$ has real coefficients. -/
theorem fejer_riesz_factorization (D : ℕ) (a : ℤ → ℂ)
    (hconj : ∀ k : ℤ, a (-k) = star (a k))
    (hnonneg : ∀ x : ℝ,
      (∑ k ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
        a k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))).im = 0 ∧
      0 ≤ (∑ k ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
        a k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))).re) :
    ∃ Q : ℂ[X], Q.natDegree ≤ D ∧
      (∀ x : ℝ, ((‖Q.eval (Complex.exp (Complex.I * (x : ℂ)))‖ ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
          a k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) ∧
      ((∀ k : ℤ, (a k).im = 0) → ∀ j : ℕ, (Q.coeff j).im = 0) := by
  classical
  let nz : Finset ℕ := (Finset.range (D + 1)).filter (fun m ↦ a (m : ℤ) ≠ 0)
  by_cases hnz : nz.Nonempty
  · set m : ℕ := nz.max' hnz
    have hm_mem : m ∈ nz := Finset.max'_mem nz hnz
    have hm_le : m ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
    have ham_ne : a (m : ℤ) ≠ 0 := (Finset.mem_filter.mp hm_mem).2
    have ha_zero_gt : ∀ k : ℤ, (m : ℤ) < k → k ≤ (D : ℤ) → a k = 0 := by
      intro k hmk hkD
      lift k to ℕ using (by omega)
      by_contra hne
      have hk_mem : k ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
      have := Finset.le_max' nz k hk_mem
      omega
    have ha_zero_lt : ∀ k : ℤ, -(D : ℤ) ≤ k → k < -(m : ℤ) → a k = 0 := by
      intro k hkD hkm
      have hpos := ha_zero_gt (-k) (by omega) (by omega)
      have hstar := hconj (-k)
      rw [neg_neg, hpos, star_zero] at hstar
      exact hstar
    have hsum_trim : ∀ x : ℝ,
        ∑ k ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), a k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
        ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), a k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
      intro x
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) ?_
      intro k hkD hkm
      rw [Finset.mem_Icc] at hkD hkm
      have hak : a k = 0 := by
        by_cases h1 : (m : ℤ) < k
        · exact ha_zero_gt k h1 hkD.2
        · exact ha_zero_lt k hkD.1 (by omega)
      simp [hak]
    -- Define the degree-2m polynomial P(z) = z^m * G(z).
    let P : ℂ[X] := ∑ j ∈ Finset.range (2 * m + 1),
      Polynomial.C (a ((j : ℤ) - (m : ℤ))) * Polynomial.X ^ j
    have hP_coeff : ∀ j : ℕ, P.coeff j =
        if j ≤ 2 * m then a ((j : ℤ) - (m : ℤ)) else 0 := by
      intro j
      change (Polynomial.lcoeff ℂ j) P = _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      by_cases hj : j ≤ 2 * m
      · simp only [hj, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij.symm]
        · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
      · simp only [hj, ↓reduceIte]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi' := Finset.mem_range.mp hi
        simp [show j ≠ i by omega]
    have hP_deg : P.natDegree = 2 * m := by
      refine le_antisymm ?_ ?_
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro n hn
        rw [hP_coeff]
        simp [show ¬(n ≤ 2 * m) by omega]
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [hP_coeff]
        simp only [le_rfl, ↓reduceIte]
        have h2m : ((2 * m : ℕ) : ℤ) - (m : ℤ) = (m : ℤ) := by omega
        rwa [h2m]
    have hP_lead : P.leadingCoeff = a (m : ℤ) := by
      rw [Polynomial.leadingCoeff, hP_deg, hP_coeff]
      simp only [le_rfl, ↓reduceIte]
      congr 1; omega
    have hP_ne : P ≠ 0 := by
      intro h0
      rw [h0, Polynomial.leadingCoeff_zero] at hP_lead
      exact ham_ne hP_lead.symm
    have hP_eval_zero : P.eval 0 ≠ 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, hP_coeff]
      simp only [Nat.zero_le, ↓reduceIte, Nat.cast_zero, zero_sub, hconj]
      exact star_ne_zero.mpr ham_ne
    have hP_roots_ne_zero : ∀ r ∈ P.roots, r ≠ 0 := by
      intro r hr h0
      subst h0
      exact hP_eval_zero ((Polynomial.mem_roots hP_ne).mp hr)
    have hP_splits : P.Splits := IsAlgClosed.splits P
    have hP_card : P.roots.card = 2 * m := by
      rw [← hP_deg, hP_splits.natDegree_eq_card_roots]
    have hP_factor : Polynomial.C (a (m : ℤ)) *
        (P.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod = P := by
      rw [← hP_lead]
      exact Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (by rw [hP_card, hP_deg])
    have hP_eval_sum : ∀ z : ℂ,
        P.eval z = ∑ j ∈ Finset.range (2 * m + 1), a ((j : ℤ) - (m : ℤ)) * z ^ j := by
      intro z
      change (Polynomial.evalRingHom z) P = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    have hP_eval_exp : ∀ x : ℝ,
        Complex.exp (-(Complex.I * (m : ℂ) * (x : ℂ))) *
          P.eval (Complex.exp (Complex.I * (x : ℂ))) =
        ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          a k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
      intro x
      rw [hP_eval_sum, Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ (j : ℤ) - (m : ℤ)) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc]; omega
      · intro _ _ _ _ h; omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        refine ⟨(k + (m : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _
        rw [← Complex.exp_nat_mul,
          show Complex.exp (-(Complex.I * ↑m * ↑x)) *
            (a (↑j - ↑m) * Complex.exp (↑j * (Complex.I * ↑x))) =
            a (↑j - ↑m) * (Complex.exp (-(Complex.I * ↑m * ↑x)) *
              Complex.exp (↑j * (Complex.I * ↑x))) by ring,
          ← Complex.exp_add]
        congr 2
        push_cast
        ring
    -- Reciprocal-conjugate identity for P(z) for all z ≠ 0.
    have hP_recip : ∀ z : ℂ, z ≠ 0 →
        z ^ (2 * m) * star (P.eval (invConj z)) = P.eval z := by
      intro z hz
      rw [hP_eval_sum, hP_eval_sum, star_sum, Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ 2 * m - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range] at hj₁ hj₂; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨2 * m - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_range] at hj
        simp only [star_mul, star_pow, invConj, star_inv₀, star_star]
        have hsub : ((2 * m - j : ℕ) : ℤ) - (m : ℤ) = -((j : ℤ) - (m : ℤ)) := by omega
        rw [hsub, hconj, inv_pow]
        rw [show z ^ (2 * m) * ((z ^ j)⁻¹ * star (a ((j : ℤ) - (m : ℤ)))) =
            star (a ((j : ℤ) - (m : ℤ))) * (z ^ (2 * m) * (z ^ j)⁻¹) by ring]
        congr 1
        rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero j hz), ← pow_add,
          Nat.sub_add_cancel (by omega)]
    -- Deduce P.roots.map invConj = P.roots!
    have hP_roots_invConj : P.roots.map invConj = P.roots := by
      let cRec : ℂ := star (a (m : ℤ)) * (P.roots.map fun r ↦ -(star r)).prod
      have hcRec_ne : cRec ≠ 0 := by
        refine mul_ne_zero (star_ne_zero.mpr ham_ne) (multiset_prod_ne_zero_of_forall fun w hw ↦ ?_)
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hw
        exact neg_ne_zero.mpr (star_ne_zero.mpr (hP_roots_ne_zero r hr))
      let Qrec : ℂ[X] := Polynomial.C cRec *
        ((P.roots.map invConj).map fun r ↦ Polynomial.X - Polynomial.C r).prod
      have hQrec_eq : Qrec = P := by
        have hdiff : ∀ z : ℂ, z ≠ 0 → Qrec.eval z = P.eval z := by
          intro z hz
          rw [← hP_recip z hz]
          have hfac := congr_arg (Polynomial.eval (invConj z)) hP_factor.symm
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
            Multiset.map_map] at hfac
          rw [hfac, star_mul, star_multiset_prod_complex, Multiset.map_map]
          simp only [Qrec, cRec, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
            Polynomial.eval_sub, Polynomial.eval_X]
          rw [← hP_card, ← Multiset.prod_replicate]
          have hprod_eq : (P.roots.map fun _ ↦ z).prod *
              (P.roots.map fun r ↦ star (invConj z - r)).prod =
              (P.roots.map fun r ↦ -(star r)).prod *
                (P.roots.map fun r ↦ z - invConj r).prod := by
            have h1 : ∀ s : Multiset ℂ, (∀ r ∈ s, r ≠ 0) →
                (s.map fun _ ↦ z).prod * (s.map fun r ↦ star (invConj z - r)).prod =
                (s.map fun r ↦ -(star r)).prod * (s.map fun r ↦ z - invConj r).prod := by
              intro s
              induction s using Multiset.induction_on with
              | empty => intro _; simp
              | cons r s ih =>
                intro hs
                have hr0 : r ≠ 0 := hs r (Multiset.mem_cons_self r s)
                have hs0 : ∀ u ∈ s, u ≠ 0 := fun u hu ↦ hs u (Multiset.mem_cons_of_mem hu)
                simp only [Multiset.map_cons, Multiset.prod_cons]
                have hstep : z * star (invConj z - r) = -(star r) * (z - invConj r) := by
                  unfold invConj
                  rw [star_sub, star_inv₀, star_star]
                  have hsr : star r ≠ 0 := star_ne_zero.mpr hr0
                  field_simp [hz, hsr]
                  ring
                calc
                  z * (s.map fun _ ↦ z).prod *
                      (star (invConj z - r) * (s.map fun u ↦ star (invConj z - u)).prod)
                    = (z * star (invConj z - r)) *
                        ((s.map fun _ ↦ z).prod *
                          (s.map fun u ↦ star (invConj z - u)).prod) := by ring
                  _ = (-(star r) * (z - invConj r)) *
                        ((s.map fun u ↦ -(star u)).prod *
                          (s.map fun u ↦ z - invConj u).prod) := by rw [hstep, ih hs0]
                  _ = -(star r) * (s.map fun u ↦ -(star u)).prod *
                        ((z - invConj r) * (s.map fun u ↦ z - invConj u).prod) := by ring
            exact h1 P.roots hP_roots_ne_zero
          have hrep : (Multiset.replicate P.roots.card z).prod = (P.roots.map fun _ ↦ z).prod := by
            simp only [Multiset.map_const']
          rw [hrep]
          linear_combination -star (a (m : ℤ)) * hprod_eq
        exact sub_eq_zero.mp (poly_eq_zero_of_eval_exp_eq_zero fun x ↦ by
          rw [Polynomial.eval_sub, hdiff _ (Complex.exp_ne_zero _), sub_self])
      have hroots_eq := congr_arg Polynomial.roots hQrec_eq
      rw [Polynomial.roots_C_mul _ hcRec_ne, Polynomial.roots_multiset_prod_X_sub_C] at hroots_eq
      exact hroots_eq
    -- Even multiplicity for unit-circle roots.
    have heven_unit : ∀ r : ℂ, ‖r‖ = 1 → Even (P.roots.count r) := by
      intro r hr
      rw [Polynomial.count_roots]
      exact even_rootMultiplicity_unit_circle hP_ne
        (fun x ↦ by rw [hP_eval_exp x, ← hsum_trim x]; exact hnonneg x) hr
    -- Half-multiset S of roots.
    let halfCount : ℂ → ℕ := fun r ↦
      if ‖r‖ < 1 then P.roots.count r
      else if ‖r‖ = 1 then P.roots.count r / 2
      else 0
    let S : Multiset ℂ := P.roots.toFinset.val.bind (fun r ↦ Multiset.replicate (halfCount r) r)
    have hS_count : ∀ r : ℂ, S.count r = halfCount r := by
      intro r
      have hbind : ∀ s : Finset ℂ,
          (s.val.bind fun u ↦ Multiset.replicate (halfCount u) u).count r =
            if r ∈ s then halfCount r else 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.insert_val_of_notMem ha, Multiset.cons_bind, Multiset.count_add, ih,
            Multiset.count_replicate]
          by_cases hra : a = r
          · subst hra; simp [ha]
          · simp [hra, Ne.symm hra]
      rw [hbind P.roots.toFinset]
      by_cases hr : r ∈ P.roots.toFinset
      · simp [hr]
      · simp only [hr, ↓reduceIte]
        have h0 : P.roots.count r = 0 :=
          Multiset.count_eq_zero.mpr (fun hmem ↦ hr (Multiset.mem_toFinset.mpr hmem))
        dsimp only [halfCount]
        rw [h0]
        split_ifs <;> rfl
    have hS_ne_zero : ∀ r ∈ S, r ≠ 0 := by
      intro r hr
      have hpos : 0 < S.count r := Multiset.count_pos.mpr hr
      rw [hS_count] at hpos
      have hpr : 0 < P.roots.count r := by
        simp only [halfCount] at hpos
        split_ifs at hpos <;> omega
      exact hP_roots_ne_zero r (Multiset.count_pos.mp hpr)
    have hP_count_invConj : ∀ r : ℂ, P.roots.count (invConj r) = P.roots.count r := by
      intro r
      have hmap : (P.roots.map invConj).count (invConj r) = P.roots.count (invConj r) := by
        rw [hP_roots_invConj]
      rw [← hmap]
      symm
      rw [Multiset.count_eq_card_filter_eq, Multiset.count_eq_card_filter_eq, Multiset.filter_map,
        Multiset.card_map]
      congr 1
      refine Multiset.filter_congr fun u _ ↦ ?_
      simp only [Function.comp_apply]
      constructor
      · intro h; rw [h]
      · intro h
        have := congr_arg invConj h
        rwa [invConj_invConj, invConj_invConj] at this
    have hS_map_count : ∀ r : ℂ, (S.map invConj).count r = S.count (invConj r) := by
      intro r
      rw [Multiset.count_eq_card_filter_eq, Multiset.count_eq_card_filter_eq, Multiset.filter_map,
        Multiset.card_map]
      congr 1
      refine Multiset.filter_congr fun u _ ↦ ?_
      simp only [Function.comp_apply]
      constructor
      · intro h
        have := congr_arg invConj h
        rwa [invConj_invConj] at this
      · intro h
        have := congr_arg invConj h
        rwa [invConj_invConj] at this
    have hS_split : S + S.map invConj = P.roots := by
      ext r
      rw [Multiset.count_add, hS_map_count r, hS_count r, hS_count (invConj r)]
      by_cases hr0 : r = 0
      · subst hr0
        have h1 : P.roots.count 0 = 0 :=
          Multiset.count_eq_zero.mpr (fun h ↦ hP_roots_ne_zero 0 h rfl)
        have h2 : invConj 0 = 0 := by simp [invConj]
        rw [h2]
        dsimp only [halfCount]
        rw [h1]
        split_ifs <;> rfl
      · rcases lt_trichotomy ‖r‖ 1 with hlt | heq | hgt
        · have hpos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
          have hinv_gt : 1 < ‖invConj r‖ := by
            rw [norm_invConj]; exact (one_lt_inv₀ hpos).mpr hlt
          simp [halfCount, hlt, not_lt_of_gt hinv_gt, ne_of_gt hinv_gt]
        · have hinv_eq : invConj r = r := invConj_eq_self_of_norm_eq_one heq
          have hev := heven_unit r heq
          rw [hinv_eq]
          simp only [halfCount, lt_irrefl, ↓reduceIte, heq]
          obtain ⟨t, ht⟩ := hev
          omega
        · have hinv_lt : ‖invConj r‖ < 1 := by
            rw [norm_invConj]; exact inv_lt_one_of_one_lt₀ hgt
          simp only [halfCount, not_lt_of_gt hgt, ne_of_gt hgt, ↓reduceIte, hinv_lt, zero_add]
          exact hP_count_invConj r
    have hS_card : S.card = m := by
      have hcard := congr_arg Multiset.card hS_split
      rw [Multiset.card_add, Multiset.card_map, hP_card] at hcard
      omega
    -- Construct the monic factor q₀(z) = ∏_{r ∈ S} (z - r).
    let q₀ : ℂ[X] := (S.map fun r ↦ Polynomial.X - Polynomial.C r).prod
    have hq₀_monic : q₀.Monic :=
      Polynomial.monic_multiset_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C r
    have hq₀_ne : q₀ ≠ 0 := hq₀_monic.ne_zero
    have hq₀_deg : q₀.natDegree = m := by
      have hdeg_gen : ∀ T : Multiset ℂ,
          (T.map fun r ↦ Polynomial.X - Polynomial.C r).prod.natDegree = T.card := by
        intro T
        induction T using Multiset.induction_on with
        | empty => simp
        | cons r T ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
          have hmon : (T.map fun u ↦ Polynomial.X - Polynomial.C u).prod.Monic :=
            Polynomial.monic_multiset_prod_of_monic _ _ fun u _ ↦ Polynomial.monic_X_sub_C u
          rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C r).ne_zero hmon.ne_zero,
            Polynomial.natDegree_X_sub_C, ih, add_comm]
      rw [hdeg_gen S, hS_card]
    -- Compute G(x) = C₀ * |q₀(e^{ix})|^2.
    let denom : ℂ := (S.map fun r ↦ -(star r)).prod
    have hdenom_ne : denom ≠ 0 := by
      refine multiset_prod_ne_zero_of_forall fun w hw ↦ ?_
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hw
      exact neg_ne_zero.mpr (star_ne_zero.mpr (hS_ne_zero r hr))
    let C₀ : ℂ := a (m : ℤ) / denom
    have hG_eq_C0 : ∀ x : ℝ,
        ∑ k ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
          a k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
        C₀ * ((‖q₀.eval (Complex.exp (Complex.I * (x : ℂ)))‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      set z : ℂ := Complex.exp (Complex.I * (x : ℂ))
      have hz0 : z ≠ 0 := Complex.exp_ne_zero _
      have hz_inv : star z = z⁻¹ := exp_I_mul_invConj x
      rw [hsum_trim x, ← hP_eval_exp x]
      have hfac := congr_arg (Polynomial.eval z) hP_factor.symm
      rw [← hS_split, Multiset.map_add, Multiset.prod_add, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
        Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map] at hfac
      rw [hfac]
      have hnorm_q0 : ((‖q₀.eval z‖ ^ 2 : ℝ) : ℂ) = q₀.eval z * star (q₀.eval z) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hnorm_q0]
      simp only [q₀, Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [star_multiset_prod_complex, Multiset.map_map]
      have hpair : (S.map (star ∘ fun r ↦ z - r)).prod =
          denom * (z ^ m)⁻¹ * (S.map fun r ↦ z - invConj r).prod := by
        have hgen : ∀ T : Multiset ℂ, (∀ r ∈ T, r ≠ 0) →
            (T.map fun r ↦ star (z - r)).prod * z ^ T.card =
              (T.map fun r ↦ -(star r)).prod * (T.map fun r ↦ z - invConj r).prod := by
          intro T
          induction T using Multiset.induction_on with
          | empty => intro _; simp
          | cons r T ih =>
            intro hT
            have hr0 := hT r (Multiset.mem_cons_self r T)
            have hT0 : ∀ u ∈ T, u ≠ 0 := fun u hu ↦ hT u (Multiset.mem_cons_of_mem hu)
            simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
            have hstep : star (z - r) * z = -(star r) * (z - invConj r) := by
              rw [star_sub, hz_inv]
              unfold invConj
              have hsr : star r ≠ 0 := star_ne_zero.mpr hr0
              field_simp [hz0, hsr]
              ring
            calc
              star (z - r) * (T.map fun u ↦ star (z - u)).prod * (z ^ T.card * z)
                = (star (z - r) * z) * ((T.map fun u ↦ star (z - u)).prod * z ^ T.card) := by ring
              _ = (-(star r) * (z - invConj r)) *
                    ((T.map fun u ↦ -(star u)).prod *
                      (T.map fun u ↦ z - invConj u).prod) := by rw [hstep, ih hT0]
              _ = -(star r) * (T.map fun u ↦ -(star u)).prod *
                    ((z - invConj r) * (T.map fun u ↦ z - invConj u).prod) := by ring
        have hS_gen := hgen S hS_ne_zero
        rw [hS_card] at hS_gen
        have hzm : z ^ m ≠ 0 := pow_ne_zero m hz0
        calc
          (S.map (star ∘ fun r ↦ z - r)).prod
            = ((S.map fun r ↦ star (z - r)).prod * z ^ m) * (z ^ m)⁻¹ := by
                rw [mul_inv_cancel_right₀ hzm]; rfl
          _ = denom * (z ^ m)⁻¹ * (S.map fun r ↦ z - invConj r).prod := by
                rw [hS_gen]; dsimp only [denom]; ring
      have hexp_inv : Complex.exp (-(Complex.I * (m : ℂ) * (x : ℂ))) = (z ^ m)⁻¹ := by
        simp only [z, ← Complex.exp_nat_mul, ← Complex.exp_neg]
        congr 1; ring
      rw [hpair, hexp_inv]
      dsimp only [C₀]
      field_simp [hdenom_ne, pow_ne_zero m hz0]
    -- Show C₀ is real and nonnegative by evaluating at a non-root x₀ of q₀.
    obtain ⟨x₀, hx₀⟩ := exists_real_eval_exp_ne_zero hq₀_ne
    have hnorm_pos : 0 < ‖q₀.eval (Complex.exp (Complex.I * (x₀ : ℂ)))‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hx₀)
    have hGx₀ := hnonneg x₀
    have hC0_eq : C₀ =
        (((∑ k ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
            a k * Complex.exp (Complex.I * (k : ℂ) * (x₀ : ℂ))).re /
          ‖q₀.eval (Complex.exp (Complex.I * (x₀ : ℂ)))‖ ^ 2 : ℝ) : ℂ) := by
      have heq := hG_eq_C0 x₀
      have hGreal :
          (∑ k ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
            a k * Complex.exp (Complex.I * (k : ℂ) * (x₀ : ℂ))) =
          ((∑ k ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
            a k * Complex.exp (Complex.I * (k : ℂ) * (x₀ : ℂ))).re : ℂ) :=
        Complex.ext rfl (by simp [hGx₀.1])
      rw [hGreal] at heq
      have hne : ((‖q₀.eval (Complex.exp (Complex.I * (x₀ : ℂ)))‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_pos)
      rw [Complex.ofReal_div]
      exact eq_div_of_mul_eq hne heq.symm
    have hC0_re_nonneg : 0 ≤ C₀.re := by
      rw [hC0_eq, Complex.ofReal_re]
      exact div_nonneg hGx₀.2 (le_of_lt hnorm_pos)
    have hC0_im : C₀.im = 0 := by rw [hC0_eq, Complex.ofReal_im]
    have hC0_ofReal : (C₀.re : ℂ) = C₀ := Complex.ext rfl (by simp [hC0_im])
    let Q : ℂ[X] := Polynomial.C (Real.sqrt C₀.re : ℂ) * q₀
    refine ⟨Q, ?_, ?_, ?_⟩
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by omega)
    · intro x
      rw [hG_eq_C0 x]
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hC0_re_nonneg, Complex.ofReal_mul,
        hC0_ofReal]
    · intro hreal j
      have hP_map_conj : P.map (starRingEnd ℂ) = P := by
        ext n
        rw [Polynomial.coeff_map, hP_coeff]
        split_ifs with hn
        · exact Complex.conj_eq_iff_im.mpr (hreal _)
        · exact map_zero (starRingEnd ℂ)
      have hP_roots_conj : P.roots.map star = P.roots := by
        have h1 := congr_arg (Polynomial.map (starRingEnd ℂ)) hP_factor
        rw [hP_map_conj, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
          Multiset.map_map] at h1
        have h2 : (P.roots.map ((Polynomial.map (starRingEnd ℂ)) ∘
            fun r ↦ Polynomial.X - Polynomial.C r)).prod =
            ((P.roots.map star).map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
          rw [Multiset.map_map]
          congr 1
          refine Multiset.map_congr rfl fun r _ ↦ ?_
          change (Polynomial.X - Polynomial.C r).map (starRingEnd ℂ) =
            Polynomial.X - Polynomial.C (star r)
          rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.star_def]
        rw [h2] at h1
        have hroots := congr_arg Polynomial.roots h1
        have hstar_ne : (starRingEnd ℂ) (a (m : ℤ)) ≠ 0 := by
          rw [← Complex.star_def]
          exact star_ne_zero.mpr ham_ne
        rw [Polynomial.roots_C_mul _ hstar_ne, Polynomial.roots_multiset_prod_X_sub_C] at hroots
        exact hroots
      have hP_count_conj : ∀ r : ℂ, P.roots.count (star r) = P.roots.count r := by
        intro r
        have hmap : (P.roots.map star).count (star r) = P.roots.count (star r) := by
          rw [hP_roots_conj]
        rw [← hmap]
        symm
        rw [Multiset.count_eq_card_filter_eq, Multiset.count_eq_card_filter_eq, Multiset.filter_map,
          Multiset.card_map]
        congr 1
        refine Multiset.filter_congr fun u _ ↦ ?_
        simp only [Function.comp_apply]
        exact ⟨fun h ↦ by rw [h], fun h ↦ star_injective h⟩
      have hS_conj : S.map star = S := by
        ext r
        have hmc : (S.map star).count r = S.count (star r) := by
          rw [Multiset.count_eq_card_filter_eq, Multiset.count_eq_card_filter_eq,
            Multiset.filter_map, Multiset.card_map]
          congr 1
          refine Multiset.filter_congr fun u _ ↦ ?_
          simp only [Function.comp_apply]
          exact ⟨fun h ↦ by rw [h, star_star], fun h ↦ by rw [← h, star_star]⟩
        rw [hmc, hS_count (star r), hS_count r]
        simp only [halfCount, norm_star, hP_count_conj]
      have hq₀_map_conj : q₀.map (starRingEnd ℂ) = q₀ := by
        dsimp only [q₀]
        rw [Polynomial.map_multiset_prod, Multiset.map_map]
        have h2 : (S.map ((Polynomial.map (starRingEnd ℂ)) ∘
            fun r ↦ Polynomial.X - Polynomial.C r)).prod =
            ((S.map star).map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
          rw [Multiset.map_map]
          congr 1
          refine Multiset.map_congr rfl fun r _ ↦ ?_
          change (Polynomial.X - Polynomial.C r).map (starRingEnd ℂ) =
            Polynomial.X - Polynomial.C (star r)
          rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.star_def]
        rw [h2, hS_conj]
      have hq₀_im : (q₀.coeff j).im = 0 := by
        have hc := congr_arg (fun f : ℂ[X] ↦ f.coeff j) hq₀_map_conj
        rw [Polynomial.coeff_map] at hc
        exact Complex.conj_eq_iff_im.mp hc
      dsimp only [Q]
      rw [Polynomial.coeff_C_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hq₀_im]
      ring
  · -- Degenerate case: all a_k = 0 for |k| ≤ D.
    refine ⟨0, by simp, ?_, fun _ _ ↦ by simp⟩
    intro x
    have hall : ∀ k ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), a k = 0 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      by_cases hk0 : 0 ≤ k
      · lift k to ℕ using hk0
        by_contra hne
        exact hnz ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩⟩
      · have hpos : 0 ≤ -k := by omega
        lift -k to ℕ using hpos with n hn
        have han : a (n : ℤ) = 0 := by
          by_contra hne
          exact hnz ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩⟩
        have hc := hconj (n : ℤ)
        rw [hn, neg_neg] at hc
        rw [← hn, han, star_zero] at hc
        exact hc
    simp only [Polynomial.eval_zero, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ by simp [hall k hk]

/-! ### Lemma 4 (`lem:complementary`, `main.tex:399-456`) -/

/-- **Lemma 4** (`lem:complementary`, `main.tex:399-410`):
Given a finite Fourier series $\tilde{g}_{2d}(x) = \sum_{m=-d}^{d} c_m e^{imx}$ ($q = 2d$ even)
satisfying $|\tilde{g}_{2d}(x)| \le 1$ for all $x \in [-\pi, \pi]$, there exists a complementary
Fourier series $\tilde{h}_{2d}(x) = \sum_{m=-d}^{d} b_m e^{imx}$ of the same order $d$ such that
$$U_{\tilde{g}_{2d}\tilde{h}_{2d}}(x) = \begin{pmatrix} \tilde{g}_{2d}(x) & \tilde{h}_{2d}(x) \\
-\tilde{h}_{2d}^*(x) & \tilde{g}_{2d}^*(x) \end{pmatrix} \in SU(2)$$
for all $x \in \mathbb{R}$. -/
theorem complementary_fourier_series (d : ℕ) (c : ℤ → ℂ)
    (hbound : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, ‖fourierSeries d c x‖ ≤ 1) :
    ∃ b : ℤ → ℂ, ∀ x : ℝ,
      su2Matrix (fourierSeries d c x) (fourierSeries d b x) ∈
        Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hall : ∀ x : ℝ, ‖fourierSeries d c x‖ ≤ 1 := norm_fourierSeries_le_all hbound
  have hnonneg : ∀ x : ℝ,
      (∑ k ∈ Finset.Icc (-(2 * d : ℤ)) (2 * d : ℤ),
        autocorrCoeff d c k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))).im = 0 ∧
      0 ≤ (∑ k ∈ Finset.Icc (-(2 * d : ℤ)) (2 * d : ℤ),
        autocorrCoeff d c k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))).re := by
    intro x
    rw [← one_sub_norm_sq_fourierSeries d c x]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    have h1 := hall x
    nlinarith [norm_nonneg (fourierSeries d c x)]
  obtain ⟨Q, hQdeg, hQeval, -⟩ :=
    fejer_riesz_factorization (2 * d) (autocorrCoeff d c) (autocorrCoeff_neg d c)
      (by simpa using hnonneg)
  let b : ℤ → ℂ := fun m ↦ if -(d : ℤ) ≤ m ∧ m ≤ (d : ℤ) then Q.coeff (m + d).toNat else 0
  refine ⟨b, fun x ↦ ?_⟩
  rw [su2Matrix_mem_specialUnitaryGroup_iff]
  have hQ_eq_fourier : fourierSeries d b x =
      Complex.exp (-(Complex.I * (d : ℂ) * (x : ℂ))) *
        Q.eval (Complex.exp (Complex.I * (x : ℂ))) := by
    rw [fourierSeries_eq, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQdeg), Finset.mul_sum]
    refine Finset.sum_bij (fun m _ ↦ (m + d).toNat) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
    · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨(j : ℤ) - (d : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      simp only [b, hm.1, hm.2, and_self, ↓reduceIte, ← Complex.exp_nat_mul]
      rw [show Complex.exp (-(Complex.I * ↑d * ↑x)) *
          (Q.coeff (m + ↑d).toNat * Complex.exp (↑(m + ↑d).toNat * (Complex.I * ↑x))) =
        Q.coeff (m + ↑d).toNat *
          (Complex.exp (-(Complex.I * ↑d * ↑x)) *
            Complex.exp (↑(m + ↑d).toNat * (Complex.I * ↑x))) by ring, ← Complex.exp_add]
      congr 2
      have hcast : ((m + (d : ℤ)).toNat : ℂ) = (m : ℂ) + (d : ℂ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m + (d : ℤ))
      rw [hcast]; ring
  have hnorm_b : ‖fourierSeries d b x‖ ^ 2 = ‖Q.eval (Complex.exp (Complex.I * (x : ℂ)))‖ ^ 2 := by
    rw [hQ_eq_fourier, norm_mul,
      show -(Complex.I * (d : ℂ) * (x : ℂ)) = ((-(d * x : ℝ) : ℝ) : ℂ) * Complex.I by
        rw [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_natCast]; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hnorm_b]
  have heq := hQeval x
  rw [show ((2 * d : ℕ) : ℤ) = 2 * (d : ℤ) by push_cast; ring,
    ← one_sub_norm_sq_fourierSeries d c x] at heq
  have hre : ‖Q.eval (Complex.exp (Complex.I * (x : ℂ)))‖ ^ 2 = 1 - ‖fourierSeries d c x‖ ^ 2 := by
    exact_mod_cast heq
  linarith

/-! ### Real-coefficient Fejér–Riesz specialization for Appendix A -/

/-- Real-coefficient Fejér–Riesz factorization for an even nonnegative real trigonometric
polynomial $1 - f(x)^2$ of order $2d$: yields real Fourier coefficients $r_m \in \mathbb{R}$
($|m| \le d$) such that $|\sum_{m=-d}^{d} r_m e^{imx}|^2 = 1 - f(x)^2$. -/
theorem real_fejer_riesz_cosine_sine (d : ℕ) (a : ℤ → ℝ)
    (heven : ∀ k : ℤ, a (-k) = a k)
    (hnonneg : ∀ x : ℝ,
      0 ≤ (∑ k ∈ Finset.Icc (-(2 * d : ℤ)) (2 * d : ℤ),
        (a k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))).re) :
    ∃ r : ℤ → ℝ, ∀ x : ℝ,
      (∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), r m * Real.cos (m * x)) ^ 2 +
      (∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), r m * Real.sin (m * x)) ^ 2 =
      (∑ k ∈ Finset.Icc (-(2 * d : ℤ)) (2 * d : ℤ),
        (a k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))).re := by
  have hconj : ∀ k : ℤ, ((a (-k) : ℝ) : ℂ) = star ((a k : ℝ) : ℂ) := fun k ↦ by
    rw [heven k]; simp
  have him : ∀ x : ℝ,
      (∑ k ∈ Finset.Icc (-(2 * d : ℤ)) (2 * d : ℤ),
        (a k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))).im = 0 := by
    intro x
    set S := ∑ k ∈ Finset.Icc (-(2 * d : ℤ)) (2 * d : ℤ),
      (a k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
    have hSconj : (starRingEnd ℂ) S = S := by
      simp only [S, map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
        map_intCast]
      refine Finset.sum_bij (fun k _ ↦ -k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      · intro _ _ _ _ h; omega
      · intro k hk; exact ⟨-k, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; omega), by omega⟩
      · intro k _
        rw [heven k]
        congr 2
        push_cast; ring
    exact Complex.conj_eq_iff_im.mp hSconj
  obtain ⟨Q, hQdeg, hQeval, hQreal⟩ :=
    fejer_riesz_factorization (2 * d) (fun k ↦ (a k : ℂ)) hconj
      (fun x ↦ ⟨by simpa using him x, by simpa using hnonneg x⟩)
  have hQim : ∀ j : ℕ, (Q.coeff j).im = 0 := hQreal (fun k ↦ Complex.ofReal_im (a k))
  let r : ℤ → ℝ := fun m ↦ if -(d : ℤ) ≤ m ∧ m ≤ (d : ℤ) then (Q.coeff (m + d).toNat).re else 0
  refine ⟨r, fun x ↦ ?_⟩
  have hS_eq : fourierSeries d (fun m ↦ (r m : ℂ)) x =
      Complex.exp (-(Complex.I * (d : ℂ) * (x : ℂ))) *
        Q.eval (Complex.exp (Complex.I * (x : ℂ))) := by
    rw [fourierSeries_eq, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQdeg), Finset.mul_sum]
    refine Finset.sum_bij (fun m _ ↦ (m + d).toNat) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
    · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨(j : ℤ) - (d : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have hcoeff : ((r m : ℝ) : ℂ) = Q.coeff (m + d).toNat := by
        simp only [r, hm.1, hm.2, and_self, ↓reduceIte]
        exact Complex.ext rfl (by simp [hQim])
      rw [hcoeff, ← Complex.exp_nat_mul]
      rw [show Complex.exp (-(Complex.I * ↑d * ↑x)) *
          (Q.coeff (m + ↑d).toNat * Complex.exp (↑(m + ↑d).toNat * (Complex.I * ↑x))) =
        Q.coeff (m + ↑d).toNat *
          (Complex.exp (-(Complex.I * ↑d * ↑x)) *
            Complex.exp (↑(m + ↑d).toNat * (Complex.I * ↑x))) by ring, ← Complex.exp_add]
      congr 2
      have hcast : ((m + (d : ℤ)).toNat : ℂ) = (m : ℂ) + (d : ℂ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m + (d : ℤ))
      rw [hcast]; ring
  have hre_f : (fourierSeries d (fun m ↦ (r m : ℂ)) x).re =
      ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), r m * Real.cos (m * x) := by
    rw [fourierSeries_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show Complex.I * (m : ℂ) * (x : ℂ) = (((m * x : ℝ) : ℂ) * Complex.I) by
      rw [Complex.ofReal_mul, Complex.ofReal_intCast]; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one]
  have him_f : (fourierSeries d (fun m ↦ (r m : ℂ)) x).im =
      ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), r m * Real.sin (m * x) := by
    rw [fourierSeries_eq, Complex.im_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show Complex.I * (m : ℂ) * (x : ℂ) = (((m * x : ℝ) : ℂ) * Complex.I) by
      rw [Complex.ofReal_mul, Complex.ofReal_intCast]; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, mul_one, zero_add]
  rw [← hre_f, ← him_f, sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hS_eq,
    norm_mul,
    show -(Complex.I * (d : ℂ) * (x : ℂ)) = ((-(d * x : ℝ) : ℝ) : ℂ) * Complex.I by
      rw [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_natCast]; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  have heq := congr_arg Complex.re (hQeval x)
  rw [Complex.ofReal_re] at heq
  simpa using heq

end Papers.arxiv_2206_02826
