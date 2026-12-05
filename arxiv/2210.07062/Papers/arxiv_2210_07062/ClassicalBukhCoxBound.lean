module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
   "Non-Archimedean Welch Bounds and Non-Archimedean Zauner Conjecture",
   arXiv:2210.07062 (v1), https://arxiv.org/abs/2210.07062. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_07062.ClassicalFrameBounds

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Bukh–Cox Frame Lower Bound (`arXiv:2210.07062v1`, Theorem 3.4(i))

This module formalizes Theorem 3.4(i) (`\label{LEVENSTEINBOUND}`, `WELCH.tex:259-262`) of
K. Mahesh Krishna, *"Non-Archimedean Welch Bounds and Non-Archimedean Zauner Conjecture"*
(`arXiv:2210.07062v1`), unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), over any `K` with `[RCLike K]`:

For $n > d$ and unit vectors $\tau_1, \dots, \tau_n \in \mathbb{K}^d$ with
$m = \dim_{\mathbb{R}}(\mathbb{K})/2$,
$$
  \max_{1 \le j, k \le n,\ j \neq k} |\langle \tau_j, \tau_k \rangle| \ge
  \frac{\mathcal{Z}(n - d, \mathbb{K})}
    {n(1 + m(n - d - 1)\sqrt{m^{-1} + n - d}) - \mathcal{Z}(n - d, \mathbb{K})}.
$$
The proof constructs a Naimark complement Parseval frame in `EuclideanSpace K (Fin (n - d))` from
an orthonormal basis of the synthesis kernel, applies the weighted second-order Welch inequality
`weighted_second_welch`, and majorizes $t \mapsto t$ on $[0, 1]$ by an even quartic polynomial
tangent at $t = (m^{-1} + n - d)^{-1/2}$ and matching at $t = 1$. We also establish
`bukhCoxLowerBound_le_one` and `levensteinLowerBound_le_one` for non-Archimedean comparisons.

## Main declarations

- `Papers.arxiv_2210_07062.bukhCox_frame_bound`
- `Papers.arxiv_2210_07062.bukhCoxLowerBound_le_one`
- `Papers.arxiv_2210_07062.levensteinLowerBound_le_one`

## Source correspondence

- Theorem 3.4(i) (`\label{LEVENSTEINBOUND}`, `WELCH.tex:259-262`):
  `Papers.arxiv_2210_07062.bukhCox_frame_bound`.
-/

public section

namespace Papers.arxiv_2210_07062

section BukhCoxBound

/-! ### 1. `RCLike` Dimension Cases and Dimension Positivity -/

private lemma finrank_eq_one_of_I_eq_zero {K : Type*} [RCLike K]
    (hI : (RCLike.I : K) = 0) : Module.finrank ℝ K = 1 :=
  (RCLike.realLinearIsometryEquiv hI).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℝ)

private noncomputable def toComplexEquiv {K : Type*} [RCLike K]
    (hI : RCLike.im (RCLike.I : K) = 1) : K ≃ₗ[ℝ] ℂ where
  toFun := RCLike.map K ℂ
  invFun z := (z.re : K) + (z.im : K) * RCLike.I
  left_inv x := by
    simp only [RCLike.map_apply]
    have hre : (RCLike.re x + RCLike.im x * Complex.I).re = RCLike.re x := by simp
    have him : (RCLike.re x + RCLike.im x * Complex.I).im = RCLike.im x := by simp
    change (((RCLike.re x + RCLike.im x * Complex.I).re : ℝ) : K) +
        (((RCLike.re x + RCLike.im x * Complex.I).im : ℝ) : K) * RCLike.I = x
    rw [hre, him]
    exact RCLike.re_add_im x
  right_inv z := by
    apply Complex.ext
    · simp [RCLike.I_re]
    · simp [hI]
  map_add' x y := (RCLike.map K ℂ).map_add x y
  map_smul' r x := (RCLike.map K ℂ).map_smul r x

private lemma finrank_eq_two_of_im_I_eq_one {K : Type*} [RCLike K]
    (hI : RCLike.im (RCLike.I : K) = 1) : Module.finrank ℝ K = 2 :=
  (toComplexEquiv hI).finrank_eq.trans Complex.finrank_real_complex

private lemma rclike_cases (K : Type*) [RCLike K] :
    ((Module.finrank ℝ K : ℝ) / 2 = 1 / 2 ∧ ∀ m, gerzonBound K m = m * (m + 1) / 2) ∨
    ((Module.finrank ℝ K : ℝ) / 2 = 1 ∧ ∀ m, gerzonBound K m = m ^ 2) := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := K) with hI | hI
  · left
    have hf := finrank_eq_one_of_I_eq_zero hI
    refine ⟨by rw [hf]; norm_num, fun m ↦ ?_⟩
    rw [gerzonBound_def, hf]
    rfl
  · right
    have hf := finrank_eq_two_of_im_I_eq_one hI
    refine ⟨by rw [hf]; norm_num, fun m ↦ ?_⟩
    rw [gerzonBound_def, hf]
    rfl

private lemma dim_pos_of_unit_vectors_lt {K : Type*} [RCLike K] {d n : ℕ} (hdn : d < n)
    (τ : Fin n → EuclideanSpace K (Fin d)) (hτ : ∀ j, ‖τ j‖ = 1) : 1 ≤ d := by
  by_contra hd0
  have hde : d = 0 := by omega
  subst hde
  have hsub : τ ⟨0, hdn⟩ = 0 := Subsingleton.elim _ _
  have h0 := hτ ⟨0, hdn⟩
  rw [hsub, norm_zero] at h0
  exact zero_ne_one h0

/-! ### 2. Naimark Complement Parseval Frame and Off-Diagonal Kernel Inequality -/

private lemma naimark_kernel_vectors {K : Type*} [RCLike K] {d n : ℕ} (hdn : d < n)
    (τ : Fin n → EuclideanSpace K (Fin d)) :
    ∃ w : Fin n → EuclideanSpace K (Fin (n - d)),
      (∑ j : Fin n, ‖w j‖ ^ 2 = ((n - d : ℕ) : ℝ)) ∧
      (∀ v : EuclideanSpace K (Fin (n - d)), ∑ j : Fin n, ‖inner K v (w j)‖ ^ 2 = ‖v‖ ^ 2) ∧
      (∀ l : Fin n, ∑ j : Fin n, inner K (τ l) (τ j) * inner K (w l) (w j) = 0) := by
  classical
  let T : EuclideanSpace K (Fin n) →ₗ[K] EuclideanSpace K (Fin d) :=
    { toFun := fun x ↦ ∑ j : Fin n, x j • τ j
      map_add' := fun x y ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hrr := LinearMap.finrank_range_add_finrank_ker T
  have hrange_le : Module.finrank K (LinearMap.range T) ≤ d := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (LinearMap.range T)
  have hker_ge : n - d ≤ Module.finrank K (LinearMap.ker T) := by
    rw [finrank_euclideanSpace_fin] at hrr
    omega
  let b := stdOrthonormalBasis K (LinearMap.ker T)
  let e : Fin (n - d) → EuclideanSpace K (Fin n) :=
    fun a ↦ (b ⟨a.1, by omega⟩ : EuclideanSpace K (Fin n))
  have he_orth : Orthonormal K e := by
    rw [orthonormal_iff_ite]
    intro a₁ a₂
    have h := (orthonormal_iff_ite.mp b.orthonormal) ⟨a₁.1, by omega⟩ ⟨a₂.1, by omega⟩
    change inner K (b ⟨a₁.1, by omega⟩) (b ⟨a₂.1, by omega⟩) = _
    rw [h]
    by_cases ha : a₁ = a₂
    · subst ha; simp
    · have hne : (⟨a₁.1, by omega⟩ : Fin (Module.finrank K (LinearMap.ker T))) ≠
          ⟨a₂.1, by omega⟩ := fun h' ↦ by
        have hval : (⟨a₁.1, by omega⟩ : Fin (Module.finrank K (LinearMap.ker T))).1 = a₂.1 :=
          congrArg Fin.val h'
        exact ha (Fin.ext hval)
      simp [ha, hne]
  have he_ker : ∀ a : Fin (n - d), ∑ j : Fin n, e a j • τ j = 0 := fun a ↦ by
    change T (e a) = 0
    exact (b ⟨a.1, by omega⟩).2
  let w : Fin n → EuclideanSpace K (Fin (n - d)) :=
    fun j ↦ WithLp.toLp 2 (fun a : Fin (n - d) ↦ e a j)
  refine ⟨w, ?_, ?_, ?_⟩
  · have hnorm : ∀ a : Fin (n - d), (∑ j : Fin n, ‖e a j‖ ^ 2) = 1 := fun a ↦ by
      rw [← EuclideanSpace.norm_sq_eq (e a), he_orth.1 a, one_pow]
    simp_rw [EuclideanSpace.norm_sq_eq]
    change ∑ j : Fin n, ∑ a : Fin (n - d), ‖e a j‖ ^ 2 = ((n - d : ℕ) : ℝ)
    rw [Finset.sum_comm]
    simp [hnorm]
  · intro v
    let x : EuclideanSpace K (Fin n) := ∑ a : Fin (n - d), star (v a) • e a
    have hx_coord : ∀ j : Fin n, x j = inner K v (w j) := fun j ↦ by
      rw [PiLp.inner_apply]
      dsimp only [x]
      induction (Finset.univ : Finset (Fin (n - d))) using Finset.induction_on with
      | empty => simp [w]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, ih, RCLike.inner_apply, RCLike.star_def]
        simp [w, mul_comm]
    have hx_sq : ((‖x‖ ^ 2 : ℝ) : K) = ((‖v‖ ^ 2 : ℝ) : K) := by
      have hx_inner : ((‖x‖ ^ 2 : ℝ) : K) = inner K x x := by
        rw [inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      rw [hx_inner]
      have hee : ∀ a : Fin (n - d), inner K (e a) (e a) = 1 := fun a ↦ by
        simpa using (orthonormal_iff_ite.mp he_orth) a a
      have horth_expand : inner K x x = ∑ a : Fin (n - d), ((‖v a‖ ^ 2 : ℝ) : K) := by
        dsimp only [x]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [inner_sum]
        rw [Finset.sum_eq_single a]
        · rw [inner_smul_left, inner_smul_right, hee a, mul_one, starRingEnd_apply,
            star_star, RCLike.star_def, RCLike.mul_conj]
          push_cast
          rfl
        · intro b _ hba
          rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp he_orth) a b,
            ite_eq_right hba.symm, mul_zero, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_univ a) hmem
      rw [horth_expand, ← RCLike.ofReal_sum, ← EuclideanSpace.norm_sq_eq v]
    have hx_real : ‖x‖ ^ 2 = ‖v‖ ^ 2 := RCLike.ofReal_inj.mp hx_sq
    rw [← hx_real, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hx_coord j]
  · intro l
    have hinner_w : ∀ j : Fin n,
        inner K (w l) (w j) = ∑ a : Fin (n - d), star (e a l) * e a j := fun j ↦ by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [RCLike.inner_apply, RCLike.star_def, mul_comm]
    simp_rw [hinner_w, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hfactor :
        (∑ j : Fin n, inner K (τ l) (τ j) * (star (e a l) * e a j)) =
          star (e a l) * inner K (τ l) (∑ j : Fin n, e a j • τ j) := by
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right]
      ring
    rw [hfactor, he_ker a, inner_zero_right, mul_zero]

private lemma naimark_offDiag_ineq {K : Type*} [RCLike K] {d n : ℕ} (hn2 : 2 ≤ n)
    (τ : Fin n → EuclideanSpace K (Fin d)) (hτ : ∀ j, ‖τ j‖ = 1)
    (w : Fin n → EuclideanSpace K (Fin (n - d)))
    (hsum_sq : ∑ j : Fin n, ‖w j‖ ^ 2 = ((n - d : ℕ) : ℝ))
    (hker : ∀ l : Fin n, ∑ j : Fin n, inner K (τ l) (τ j) * inner K (w l) (w j) = 0) :
    (1 + offDiagMax hn2 (fun j k ↦ ‖inner K (τ j) (τ k)‖)) * ((n - d : ℕ) : ℝ) ≤
      offDiagMax hn2 (fun j k ↦ ‖inner K (τ j) (τ k)‖) *
        ∑ l : Fin n, ∑ j : Fin n, ‖inner K (w l) (w j)‖ := by
  set μ := offDiagMax hn2 (fun j k ↦ ‖inner K (τ j) (τ k)‖)
  have hrow : ∀ l : Fin n,
      (1 + μ) * ‖w l‖ ^ 2 ≤ μ * ∑ j : Fin n, ‖inner K (w l) (w j)‖ := by
    intro l
    have hl := hker l
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hl
    have hdiag_t : inner K (τ l) (τ l) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hτ l]; simp
    have hdiag_w : inner K (w l) (w l) = ((‖w l‖ ^ 2 : ℝ) : K) := by
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have heq : ((‖w l‖ ^ 2 : ℝ) : K) =
        - ∑ j ∈ Finset.univ.erase l, inner K (τ l) (τ j) * inner K (w l) (w j) := by
      rw [hdiag_t, one_mul, hdiag_w] at hl
      exact eq_neg_of_add_eq_zero_left hl
    have hnorm_eq : ‖w l‖ ^ 2 =
        ‖- ∑ j ∈ Finset.univ.erase l, inner K (τ l) (τ j) * inner K (w l) (w j)‖ := by
      rw [← heq, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _)]
    have hle_sum : ‖w l‖ ^ 2 ≤
        μ * ∑ j ∈ Finset.univ.erase l, ‖inner K (w l) (w j)‖ := by
      rw [hnorm_eq, norm_neg]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [norm_mul]
      have hlj : l ≠ j := (Finset.ne_of_mem_erase hj).symm
      exact mul_le_mul_of_nonneg_right
        (le_offDiagMax hn2 (fun a b ↦ ‖inner K (τ a) (τ b)‖) hlj) (norm_nonneg _)
    have hdiag_norm : ‖inner K (w l) (w l)‖ = ‖w l‖ ^ 2 := by
      rw [hdiag_w, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _)]
    have hsplit_sum : (∑ j : Fin n, ‖inner K (w l) (w j)‖) =
        ‖w l‖ ^ 2 + ∑ j ∈ Finset.univ.erase l, ‖inner K (w l) (w j)‖ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), hdiag_norm]
    have hmul : μ * ∑ j : Fin n, ‖inner K (w l) (w j)‖ =
        μ * ‖w l‖ ^ 2 + μ * ∑ j ∈ Finset.univ.erase l, ‖inner K (w l) (w j)‖ := by
      rw [hsplit_sum, mul_add]
    linarith
  have hsum := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ hrow l
  simp only [← Finset.mul_sum] at hsum
  rwa [hsum_sq] at hsum

/-! ### 3. Quartic Polynomial Majorization and Bukh–Cox Algebraic Identities -/

private lemma quartic_majorization {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    t ≤ t₀ * (1 + 2 * t₀) / (2 * (1 + t₀) ^ 2) +
        (1 + 2 * t₀ + 3 * t₀ ^ 2) / (2 * t₀ * (1 + t₀) ^ 2) * t ^ 2 -
        1 / (2 * t₀ * (1 + t₀) ^ 2) * t ^ 4 := by
  have hden : 0 < 2 * t₀ * (1 + t₀) ^ 2 := by positivity
  have h1t₀ : (1 + t₀) ^ 2 ≠ 0 := by positivity
  have hfact :
      t₀ * (1 + 2 * t₀) / (2 * (1 + t₀) ^ 2) +
          (1 + 2 * t₀ + 3 * t₀ ^ 2) / (2 * t₀ * (1 + t₀) ^ 2) * t ^ 2 -
          1 / (2 * t₀ * (1 + t₀) ^ 2) * t ^ 4 - t =
        (1 - t) * (t - t₀) ^ 2 * (t + 1 + 2 * t₀) / (2 * t₀ * (1 + t₀) ^ 2) := by
    field_simp [ht₀.ne', h1t₀]
    ring
  have hnn : 0 ≤ (1 - t) * (t - t₀) ^ 2 * (t + 1 + 2 * t₀) / (2 * t₀ * (1 + t₀) ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (sq_nonneg _)) (by linarith))
      hden.le
  linarith

private lemma bukhCox_algebraic_identity {K : Type*} [RCLike K] {k : ℕ} (hk : 2 ≤ k) :
    let r : ℝ := (Module.finrank ℝ K : ℝ) / 2
    let t₀ : ℝ := 1 / Real.sqrt (r⁻¹ + (k : ℝ))
    let a : ℝ := t₀ * (1 + 2 * t₀) / (2 * (1 + t₀) ^ 2)
    let b : ℝ := (1 + 2 * t₀ + 3 * t₀ ^ 2) / (2 * t₀ * (1 + t₀) ^ 2)
    let c : ℝ := 1 / (2 * t₀ * (1 + t₀) ^ 2)
    (0 ≤ a - c * ((r + 1) / ((k : ℝ) * (r * (k : ℝ) + 1)))) ∧
      ((k : ℝ) * a + b - c * ((r + 1) / (r * (k : ℝ) + 1)) =
        (k : ℝ) * (1 + r * ((k : ℝ) - 1) * Real.sqrt (r⁻¹ + (k : ℝ))) /
          (gerzonBound K k : ℝ)) := by
  intro r t₀ a b c
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rcases rclike_cases K with ⟨hr, hgb⟩ | ⟨hr, hgb⟩
  · have hr' : r = 1 / 2 := hr
    have hrad : 0 < (2 : ℝ) + k := by positivity
    have hsq_pos : 0 < Real.sqrt (2 + (k : ℝ)) := Real.sqrt_pos.mpr hrad
    have ht₀_eq : t₀ = 1 / Real.sqrt (2 + (k : ℝ)) := by
      dsimp only [t₀]; rw [hr']; norm_num
    have hsq2 : Real.sqrt (2 + (k : ℝ)) ^ 2 = 2 + (k : ℝ) := Real.sq_sqrt hrad.le
    have ht₀_sq : t₀ ^ 2 = 1 / (2 + (k : ℝ)) := by
      rw [ht₀_eq, div_pow, one_pow, hsq2]
    have ht₀_pos : 0 < t₀ := by rw [ht₀_eq]; positivity
    have h1t₀ : 1 + t₀ ≠ 0 := by positivity
    have h2t₀ : 2 * t₀ * (1 + t₀) ^ 2 ≠ 0 := by positivity
    have hk2_ne : (2 : ℝ) + k ≠ 0 := by positivity
    have hrk_ne : (1 / 2 : ℝ) * k + 1 ≠ 0 := by positivity
    have hgb_val : (gerzonBound K k : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
      rw [hgb k]
      have hdvd : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
      rw [Nat.cast_div hdvd (by positivity)]
      push_cast
      rfl
    have hcoeff_nn : 0 ≤ a - c * ((r + 1) / ((k : ℝ) * (r * (k : ℝ) + 1))) := by
      have heq : a - c * ((r + 1) / ((k : ℝ) * (r * (k : ℝ) + 1))) =
          t₀ ^ 2 * ((k : ℝ) * (1 + 2 * t₀) - 3) / ((k : ℝ) * (2 * t₀ * (1 + t₀) ^ 2)) := by
        dsimp only [a, c]
        rw [hr']
        have h3 : (((1 / 2 : ℝ) + 1) / ((k : ℝ) * ((1 / 2 : ℝ) * (k : ℝ) + 1))) =
            3 * t₀ ^ 2 / (k : ℝ) := by
          rw [ht₀_sq]
          field_simp [hk_pos.ne', hk2_ne, hrk_ne]
          ring
        rw [h3]
        field_simp [ht₀_pos.ne', h1t₀, hk_pos.ne']
      have hsub_nn : 0 ≤ (k : ℝ) * (1 + 2 * t₀) - 3 := by
        have h3k : 3 ≤ (k : ℝ) * (1 + 2 * t₀) := by
          rcases eq_or_lt_of_le hk with rfl | hk3
          · have hsqrt4 : Real.sqrt (2 + ((2 : ℕ) : ℝ)) = 2 := by
              rw [show (2 + ((2 : ℕ) : ℝ)) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [ht₀_eq, hsqrt4]
            norm_num
          · have hk3r : (3 : ℝ) ≤ k := by exact_mod_cast hk3
            nlinarith [ht₀_pos]
        linarith
      rw [heq]
      exact div_nonneg (mul_nonneg (sq_nonneg _) hsub_nn) (by positivity)
    refine ⟨hcoeff_nn, ?_⟩
    rw [hr', hgb_val]
    have hstep1 :
        (k : ℝ) * a + b - c * (((1 / 2 : ℝ) + 1) / ((1 / 2 : ℝ) * (k : ℝ) + 1)) =
          (1 + t₀ - 2 * t₀ ^ 2) / (t₀ * (1 + t₀)) := by
      dsimp only [a, b, c]
      have hk_rel : (k : ℝ) * t₀ ^ 2 = 1 - 2 * t₀ ^ 2 := by
        rw [ht₀_sq]; field_simp [hk2_ne]; ring
      have hid :
          ((k : ℝ) * (t₀ * (1 + 2 * t₀) / (2 * (1 + t₀) ^ 2)) +
              (1 + 2 * t₀ + 3 * t₀ ^ 2) / (2 * t₀ * (1 + t₀) ^ 2) -
              1 / (2 * t₀ * (1 + t₀) ^ 2) *
                (((1 / 2 : ℝ) + 1) / ((1 / 2 : ℝ) * (k : ℝ) + 1))) *
            (2 * t₀ * (1 + t₀) ^ 2) =
          ((1 + t₀ - 2 * t₀ ^ 2) / (t₀ * (1 + t₀))) * (2 * t₀ * (1 + t₀) ^ 2) := by
        have hlhs :
            ((k : ℝ) * (t₀ * (1 + 2 * t₀) / (2 * (1 + t₀) ^ 2)) +
                (1 + 2 * t₀ + 3 * t₀ ^ 2) / (2 * t₀ * (1 + t₀) ^ 2) -
                1 / (2 * t₀ * (1 + t₀) ^ 2) *
                  (((1 / 2 : ℝ) + 1) / ((1 / 2 : ℝ) * (k : ℝ) + 1))) *
              (2 * t₀ * (1 + t₀) ^ 2) =
            (k : ℝ) * t₀ ^ 2 * (1 + 2 * t₀) + (1 + 2 * t₀ + 3 * t₀ ^ 2) -
              3 / ((k : ℝ) + 2) := by
          field_simp [ht₀_pos.ne', h1t₀, hrk_ne, hk2_ne]
          ring
        have h3_eq : 3 / ((k : ℝ) + 2) = 3 * t₀ ^ 2 := by
          rw [ht₀_sq, add_comm (k : ℝ) 2]
          field_simp [hk2_ne]
        rw [hlhs, h3_eq, hk_rel]
        field_simp [ht₀_pos.ne', h1t₀]
        ring
      exact mul_right_cancel₀ h2t₀ hid
    rw [hstep1]
    set s : ℝ := Real.sqrt (2 + (k : ℝ))
    have hs_pos : 0 < s := hsq_pos
    have hs_sq : s ^ 2 = 2 + (k : ℝ) := hsq2
    have hnum_ne : (s + 1) * (k : ℝ) * ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [show (1 / 2 : ℝ)⁻¹ + (k : ℝ) = 2 + (k : ℝ) by norm_num]
    change (1 + t₀ - 2 * t₀ ^ 2) / (t₀ * (1 + t₀)) =
      (k : ℝ) * (1 + (1 / 2 : ℝ) * ((k : ℝ) - 1) * s) / ((k : ℝ) * ((k : ℝ) + 1) / 2)
    rw [ht₀_eq]
    field_simp [hs_pos.ne', hk_pos.ne', show s + 1 ≠ 0 by positivity,
      show (k : ℝ) + 1 ≠ 0 by positivity]
    nlinarith [hs_sq]
  · have hr' : r = 1 := hr
    have hrad : 0 < (1 : ℝ) + k := by positivity
    have hsq_pos : 0 < Real.sqrt (1 + (k : ℝ)) := Real.sqrt_pos.mpr hrad
    have ht₀_eq : t₀ = 1 / Real.sqrt (1 + (k : ℝ)) := by
      dsimp only [t₀]; rw [hr']; norm_num
    have hsq2 : Real.sqrt (1 + (k : ℝ)) ^ 2 = 1 + (k : ℝ) := Real.sq_sqrt hrad.le
    have ht₀_sq : t₀ ^ 2 = 1 / (1 + (k : ℝ)) := by
      rw [ht₀_eq, div_pow, one_pow, hsq2]
    have ht₀_pos : 0 < t₀ := by rw [ht₀_eq]; positivity
    have h1t₀ : 1 + t₀ ≠ 0 := by positivity
    have h2t₀ : 2 * t₀ * (1 + t₀) ^ 2 ≠ 0 := by positivity
    have hk1_ne : (1 : ℝ) + k ≠ 0 := by positivity
    have hgb_val : (gerzonBound K k : ℝ) = (k : ℝ) ^ 2 := by
      rw [hgb k]; push_cast; ring
    have hcoeff_nn : 0 ≤ a - c * ((r + 1) / ((k : ℝ) * (r * (k : ℝ) + 1))) := by
      have heq : a - c * ((r + 1) / ((k : ℝ) * (r * (k : ℝ) + 1))) =
          t₀ ^ 2 * ((k : ℝ) * (1 + 2 * t₀) - 2) / ((k : ℝ) * (2 * t₀ * (1 + t₀) ^ 2)) := by
        dsimp only [a, c]
        rw [hr']
        have h2 : (((1 : ℝ) + 1) / ((k : ℝ) * ((1 : ℝ) * (k : ℝ) + 1))) =
            2 * t₀ ^ 2 / (k : ℝ) := by
          rw [ht₀_sq]
          field_simp [hk_pos.ne', hk1_ne]
          ring
        rw [h2]
        field_simp [ht₀_pos.ne', h1t₀, hk_pos.ne']
      have hsub_nn : 0 ≤ (k : ℝ) * (1 + 2 * t₀) - 2 := by nlinarith [ht₀_pos]
      rw [heq]
      exact div_nonneg (mul_nonneg (sq_nonneg _) hsub_nn) (by positivity)
    refine ⟨hcoeff_nn, ?_⟩
    rw [hr', hgb_val]
    have hstep1 :
        (k : ℝ) * a + b - c * (((1 : ℝ) + 1) / ((1 : ℝ) * (k : ℝ) + 1)) =
          (1 + t₀ - t₀ ^ 2) / (t₀ * (1 + t₀)) := by
      dsimp only [a, b, c]
      have hk_rel : (k : ℝ) * t₀ ^ 2 = 1 - t₀ ^ 2 := by
        rw [ht₀_sq]; field_simp [hk1_ne]; ring
      have hid :
          ((k : ℝ) * (t₀ * (1 + 2 * t₀) / (2 * (1 + t₀) ^ 2)) +
              (1 + 2 * t₀ + 3 * t₀ ^ 2) / (2 * t₀ * (1 + t₀) ^ 2) -
              1 / (2 * t₀ * (1 + t₀) ^ 2) *
                (((1 : ℝ) + 1) / ((1 : ℝ) * (k : ℝ) + 1))) *
            (2 * t₀ * (1 + t₀) ^ 2) =
          ((1 + t₀ - t₀ ^ 2) / (t₀ * (1 + t₀))) * (2 * t₀ * (1 + t₀) ^ 2) := by
        have hlhs :
            ((k : ℝ) * (t₀ * (1 + 2 * t₀) / (2 * (1 + t₀) ^ 2)) +
                (1 + 2 * t₀ + 3 * t₀ ^ 2) / (2 * t₀ * (1 + t₀) ^ 2) -
                1 / (2 * t₀ * (1 + t₀) ^ 2) *
                  (((1 : ℝ) + 1) / ((1 : ℝ) * (k : ℝ) + 1))) *
              (2 * t₀ * (1 + t₀) ^ 2) =
            (k : ℝ) * t₀ ^ 2 * (1 + 2 * t₀) + (1 + 2 * t₀ + 3 * t₀ ^ 2) -
              2 / ((k : ℝ) + 1) := by
          field_simp [ht₀_pos.ne', h1t₀, hk1_ne]
          ring
        have h2_eq : 2 / ((k : ℝ) + 1) = 2 * t₀ ^ 2 := by
          rw [ht₀_sq, add_comm (k : ℝ) 1]
          field_simp [hk1_ne]
        rw [hlhs, h2_eq, hk_rel]
        field_simp [ht₀_pos.ne', h1t₀]
        ring
      exact mul_right_cancel₀ h2t₀ hid
    rw [hstep1]
    set s : ℝ := Real.sqrt (1 + (k : ℝ))
    have hs_pos : 0 < s := hsq_pos
    have hs_sq : s ^ 2 = 1 + (k : ℝ) := hsq2
    rw [show (1 : ℝ)⁻¹ + (k : ℝ) = 1 + (k : ℝ) by norm_num]
    change (1 + t₀ - t₀ ^ 2) / (t₀ * (1 + t₀)) =
      (k : ℝ) * (1 + (1 : ℝ) * ((k : ℝ) - 1) * s) / (k : ℝ) ^ 2
    rw [ht₀_eq]
    field_simp [hs_pos.ne', hk_pos.ne', show s + 1 ≠ 0 by positivity]
    nlinarith [hs_sq]

/-! ### 4. Denominator Positivity and `[0, 1]` Upper Bounds -/

private lemma bukhCox_two_mul_gerzon_le {K : Type*} [RCLike K] {d n : ℕ}
    (hd : 1 ≤ d) (hdn : d < n) :
    let r : ℝ := (Module.finrank ℝ K : ℝ) / 2
    let z : ℕ := gerzonBound K (n - d)
    2 * (z : ℝ) ≤
      (n : ℝ) * (1 + r * ((n : ℝ) - (d : ℝ) - 1) * Real.sqrt (r⁻¹ + (n : ℝ) - (d : ℝ))) := by
  intro r z
  set k : ℕ := n - d
  have hk1 : 1 ≤ k := by omega
  have hkn : (k : ℝ) + 1 ≤ n := by
    have : k + 1 ≤ n := by omega
    exact_mod_cast this
  have hkd_eq : (n : ℝ) - (d : ℝ) = k := by
    have : d + k = n := by omega
    have : (d : ℝ) + k = n := by exact_mod_cast this
    linarith
  rw [add_sub_assoc, hkd_eq]
  rcases rclike_cases K with ⟨hr, hgb⟩ | ⟨hr, hgb⟩
  · have hr' : r = 1 / 2 := hr
    rw [hr']
    have hz_val : (z : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
      dsimp only [z]; rw [hgb k]
      have hdvd : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
      rw [Nat.cast_div hdvd (by positivity)]
      push_cast
      rfl
    rw [hz_val, show (1 / 2 : ℝ)⁻¹ + (k : ℝ) = 2 + (k : ℝ) by norm_num]
    have hfactor : 0 ≤ 1 + (1 / 2 : ℝ) * ((k : ℝ) - 1) * Real.sqrt (2 + (k : ℝ)) := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      positivity
    have h1 : ((k : ℝ) + 1) * (1 + (1 / 2 : ℝ) * ((k : ℝ) - 1) * Real.sqrt (2 + (k : ℝ))) ≤
        (n : ℝ) * (1 + (1 / 2 : ℝ) * ((k : ℝ) - 1) * Real.sqrt (2 + (k : ℝ))) :=
      mul_le_mul_of_nonneg_right hkn hfactor
    have h2 : (k : ℝ) ≤ 1 + (1 / 2 : ℝ) * ((k : ℝ) - 1) * Real.sqrt (2 + (k : ℝ)) := by
      rcases eq_or_lt_of_le hk1 with hk_eq | hk2
      · rw [← hk_eq]; norm_num
      · have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (2 + (k : ℝ)) := by
          conv_lhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by linarith)
        nlinarith
    have h3 : 2 * ((k : ℝ) * ((k : ℝ) + 1) / 2) ≤
        ((k : ℝ) + 1) * (1 + (1 / 2 : ℝ) * ((k : ℝ) - 1) * Real.sqrt (2 + (k : ℝ))) := by
      nlinarith
    exact h3.trans h1
  · have hr' : r = 1 := hr
    rw [hr']
    have hz_val : (z : ℝ) = (k : ℝ) ^ 2 := by
      dsimp only [z]; rw [hgb k]; push_cast; ring
    rw [hz_val, show (1 : ℝ)⁻¹ + (k : ℝ) = 1 + (k : ℝ) by norm_num]
    have hfactor : 0 ≤ 1 + (1 : ℝ) * ((k : ℝ) - 1) * Real.sqrt (1 + (k : ℝ)) := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      positivity
    have h1 : ((k : ℝ) + 1) * (1 + (1 : ℝ) * ((k : ℝ) - 1) * Real.sqrt (1 + (k : ℝ))) ≤
        (n : ℝ) * (1 + (1 : ℝ) * ((k : ℝ) - 1) * Real.sqrt (1 + (k : ℝ))) :=
      mul_le_mul_of_nonneg_right hkn hfactor
    have h3 : 2 * (k : ℝ) ^ 2 ≤
        ((k : ℝ) + 1) * (1 + (1 : ℝ) * ((k : ℝ) - 1) * Real.sqrt (1 + (k : ℝ))) := by
      rcases eq_or_lt_of_le hk1 with hk_eq | hk2
      · rw [← hk_eq]; norm_num
      · rcases eq_or_lt_of_le (by omega : 2 ≤ k) with hk_eq2 | hk3
        · have hsqrt3 : (5 : ℝ) / 3 ≤ Real.sqrt (1 + ((2 : ℕ) : ℝ)) := by
            conv_lhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3)]
            exact Real.sqrt_le_sqrt (by norm_num)
          rw [← hk_eq2]
          norm_num at hsqrt3 ⊢
          nlinarith
        · have hk3r : (3 : ℝ) ≤ k := by exact_mod_cast hk3
          have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (1 + (k : ℝ)) := by
            conv_lhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
            exact Real.sqrt_le_sqrt (by linarith)
          have hlin : 1 + 2 * ((k : ℝ) - 1) ≤
              1 + (1 : ℝ) * ((k : ℝ) - 1) * Real.sqrt (1 + (k : ℝ)) := by nlinarith
          nlinarith
    exact h3.trans h1

/-- For `K` with `[RCLike K]` and $1 \le d < n$, the Bukh–Cox lower bound formula is at most $1$. -/
theorem bukhCoxLowerBound_le_one (K : Type*) [RCLike K] {d n : ℕ}
    (hd : 1 ≤ d) (hdn : d < n) :
    bukhCoxLowerBound ((Module.finrank ℝ K : ℝ) / 2) d n (gerzonBound K (n - d)) ≤ 1 := by
  have hz1 : (1 : ℝ) ≤ (gerzonBound K (n - d) : ℝ) := by
    exact_mod_cast one_le_gerzonBound K (by omega : 1 ≤ n - d)
  have h2 := bukhCox_two_mul_gerzon_le (K := K) hd hdn
  have hden_pos :
      0 < (n : ℝ) * (1 + ((Module.finrank ℝ K : ℝ) / 2) * ((n : ℝ) - (d : ℝ) - 1) *
        Real.sqrt (((Module.finrank ℝ K : ℝ) / 2)⁻¹ + (n : ℝ) - (d : ℝ))) -
        (gerzonBound K (n - d) : ℝ) := by linarith
  rw [bukhCoxLowerBound_def, div_le_one hden_pos]
  linarith

/-- For $0 \le m$ and $1 \le d < n$, the Levenstein lower bound formula is at most $1$. -/
theorem levensteinLowerBound_le_one {m : ℝ} (hm : 0 ≤ m) {d n : ℕ}
    (hd : 1 ≤ d) (hdn : d < n) :
    levensteinLowerBound m d n ≤ 1 := by
  rw [levensteinLowerBound_def, Real.sqrt_le_one]
  have hdn_pos : 0 < (n : ℝ) - (d : ℝ) := by
    have : (d : ℝ) < n := by exact_mod_cast hdn
    linarith
  have hmd1_pos : 0 < m * (d : ℝ) + 1 := by positivity
  have hden_pos : 0 < ((n : ℝ) - (d : ℝ)) * (m * (d : ℝ) + 1) := mul_pos hdn_pos hmd1_pos
  rw [div_le_one hden_pos]
  have h1d : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_nonneg (mul_nonneg hn0 hm) (sub_nonneg.mpr h1d)]

/-! ### 5. Main Bukh–Cox Frame Lower Bound (Theorem 3.4(i)) -/

/-- **Bukh–Cox frame lower bound (Theorem 3.4(i), `\label{LEVENSTEINBOUND}`,
`WELCH.tex:259-262`)**:
for any $n > d$ and unit vectors $\tau_1, \dots, \tau_n \in \mathbb{K}^d$
($\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$), with $m = \dim_{\mathbb{R}}(\mathbb{K})/2$,
$$
  \max_{1 \le j, k \le n,\ j \neq k} |\langle \tau_j, \tau_k \rangle| \ge
  \frac{\mathcal{Z}(n - d, \mathbb{K})}
    {n(1 + m(n - d - 1)\sqrt{m^{-1} + n - d}) - \mathcal{Z}(n - d, \mathbb{K})}.
$$ -/
theorem bukhCox_frame_bound {K : Type*} [RCLike K] {d n : ℕ} (hdn : d < n)
    (τ : Fin n → EuclideanSpace K (Fin d)) (hτ : ∀ j, ‖τ j‖ = 1) :
    bukhCoxLowerBound ((Module.finrank ℝ K : ℝ) / 2) d n (gerzonBound K (n - d)) ≤
      offDiagMax (by
        have hd : 1 ≤ d := dim_pos_of_unit_vectors_lt hdn τ hτ
        omega : 2 ≤ n)
        (fun j k ↦ ‖inner K (τ j) (τ k)‖) := by
  have hd : 1 ≤ d := dim_pos_of_unit_vectors_lt hdn τ hτ
  have hn2 : 2 ≤ n := by omega
  set μ : ℝ := offDiagMax hn2 (fun j k ↦ ‖inner K (τ j) (τ k)‖)
  have hμ_nn : 0 ≤ μ := (norm_nonneg _).trans
    (le_offDiagMax hn2 (fun j k ↦ ‖inner K (τ j) (τ k)‖)
      (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by simp [Fin.ext_iff]))
  obtain ⟨w, hsum_sq, hparseval, hker⟩ := naimark_kernel_vectors hdn τ
  have hineq := naimark_offDiag_ineq hn2 τ hτ w hsum_sq hker
  have hk1 : 1 ≤ n - d := by omega
  set r : ℝ := (Module.finrank ℝ K : ℝ) / 2
  have h2gerz := bukhCox_two_mul_gerzon_le (K := K) hd hdn
  dsimp only at h2gerz
  have hden_pos :
      0 < (n : ℝ) * (1 + r * ((n : ℝ) - (d : ℝ) - 1) * Real.sqrt (r⁻¹ + (n : ℝ) - (d : ℝ))) -
        (gerzonBound K (n - d) : ℝ) := by
    have hz1 : (1 : ℝ) ≤ (gerzonBound K (n - d) : ℝ) := by
      exact_mod_cast one_le_gerzonBound K hk1
    dsimp only [r]
    linarith
  have hgoal_equiv :
      (1 + μ) * (gerzonBound K (n - d) : ℝ) ≤
        μ * ((n : ℝ) * (1 + r * ((n : ℝ) - (d : ℝ) - 1) *
          Real.sqrt (r⁻¹ + (n : ℝ) - (d : ℝ)))) →
      bukhCoxLowerBound r d n (gerzonBound K (n - d)) ≤ μ := by
    intro hmul
    rw [bukhCoxLowerBound_def, div_le_iff₀ hden_pos]
    linarith
  refine hgoal_equiv ?_
  have hkd_eq : (n : ℝ) - (d : ℝ) = ((n - d : ℕ) : ℝ) := by
    rw [Nat.cast_sub hdn.le]
  rw [add_sub_assoc, hkd_eq]
  rcases eq_or_lt_of_le hk1 with hk_eq1 | hk2
  · have hnd1 : n - d = 1 := hk_eq1.symm
    have hnd_cast : ((n - d : ℕ) : ℝ) = 1 := by rw [hnd1, Nat.cast_one]
    have hgb1 : (gerzonBound K (n - d) : ℝ) = 1 := by
      have hgb_nat : gerzonBound K (n - d) = 1 := by
        rw [hnd1]
        rcases rclike_cases K with ⟨_, hgb⟩ | ⟨_, hgb⟩ <;> simp [hgb 1]
      rw [hgb_nat, Nat.cast_one]
    have hsum_bound : (∑ l : Fin n, ∑ j : Fin n, ‖inner K (w l) (w j)‖) ≤ (n : ℝ) := by
      have hcs : (∑ l : Fin n, ∑ j : Fin n, ‖inner K (w l) (w j)‖) ≤
          (∑ j : Fin n, ‖w j‖) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ norm_inner_le_norm (w l) (w j)
      have hsq_le : (∑ j : Fin n, ‖w j‖) ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, ‖w j‖ ^ 2 := by
        simpa [Finset.card_univ, Fintype.card_fin] using
          sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin n ↦ ‖w j‖)
      rw [hsum_sq, hnd_cast, mul_one] at hsq_le
      exact hcs.trans hsq_le
    rw [hnd_cast, mul_one] at hineq
    rw [hgb1, hnd_cast]
    have hzero : ((1 : ℝ) - 1) = 0 := by norm_num
    rw [hzero, mul_zero, zero_mul, add_zero, mul_one, mul_one]
    have h1mu : 1 + μ ≤ μ * (n : ℝ) := hineq.trans (mul_le_mul_of_nonneg_left hsum_bound hμ_nn)
    linarith
  · let i0 : Fin (n - d) := ⟨0, by omega⟩
    let u0 : EuclideanSpace K (Fin (n - d)) :=
      WithLp.toLp 2 (Pi.single (M := fun _ ↦ K) i0 (1 : K))
    have hu0_norm : ‖u0‖ = 1 := by
      have hsq : ‖u0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        change ∑ a : Fin (n - d), ‖Pi.single (M := fun _ ↦ K) i0 (1 : K) a‖ ^ 2 = 1
        rw [Finset.sum_eq_single i0]
        · simp
        · intro a _ ha
          simp [Pi.single_eq_of_ne ha]
        · intro hmem
          exact absurd (Finset.mem_univ i0) hmem
      nlinarith [norm_nonneg u0]
    let α : Fin n → ℝ := fun j ↦ ‖w j‖
    let u : Fin n → EuclideanSpace K (Fin (n - d)) :=
      fun j ↦ if w j = 0 then u0 else ((‖w j‖⁻¹ : ℝ) : K) • w j
    have hu_norm : ∀ j : Fin n, ‖u j‖ = 1 := fun j ↦ by
      dsimp only [u]
      split_ifs with hj
      · exact hu0_norm
      · have hj_pos : 0 < ‖w j‖ := norm_pos_iff.mpr hj
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hj_pos),
          inv_mul_cancel₀ hj_pos.ne']
    have hw_eq : ∀ j : Fin n, w j = ((α j : ℝ) : K) • u j := fun j ↦ by
      dsimp only [α, u]
      split_ifs with hj
      · simp [hj]
      · have hj_ne : ‖w j‖ ≠ 0 := norm_ne_zero_iff.mpr hj
        rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hj_ne, RCLike.ofReal_one, one_smul]
    have hinner_w_eq : ∀ l j : Fin n,
        ‖inner K (w l) (w j)‖ = α l * α j * ‖inner K (u l) (u j)‖ := fun l j ↦ by
      conv_lhs => rw [hw_eq l, hw_eq j]
      rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj,
        RCLike.norm_ofReal, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      ring
    have hinner_sq_sum :
        (∑ l : Fin n, ∑ j : Fin n, α l * α j * ‖inner K (u l) (u j)‖ ^ 2) ≤ (n : ℝ) := by
      have hterm : ∀ l j : Fin n,
          α l * α j * ‖inner K (u l) (u j)‖ ^ 2 ≤
            (1 / 2 : ℝ) * (‖inner K (u j) (w l)‖ ^ 2 + ‖inner K (u l) (w j)‖ ^ 2) := by
        intro l j
        have h1 : ‖inner K (u j) (w l)‖ = α l * ‖inner K (u l) (u j)‖ := by
          conv_lhs => rw [hw_eq l]
          rw [inner_smul_right, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
            norm_inner_symm]
        have h2 : ‖inner K (u l) (w j)‖ = α j * ‖inner K (u l) (u j)‖ := by
          conv_lhs => rw [hw_eq j]
          rw [inner_smul_right, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
        have ham : ‖inner K (u j) (w l)‖ * ‖inner K (u l) (w j)‖ ≤
            (1 / 2 : ℝ) * (‖inner K (u j) (w l)‖ ^ 2 + ‖inner K (u l) (w j)‖ ^ 2) := by
          nlinarith [sq_nonneg (‖inner K (u j) (w l)‖ - ‖inner K (u l) (w j)‖)]
        have hprod : α l * α j * ‖inner K (u l) (u j)‖ ^ 2 =
            ‖inner K (u j) (w l)‖ * ‖inner K (u l) (w j)‖ := by
          rw [h1, h2]; ring
        linarith
      calc
        (∑ l : Fin n, ∑ j : Fin n, α l * α j * ‖inner K (u l) (u j)‖ ^ 2) ≤
            ∑ l : Fin n, ∑ j : Fin n,
              (1 / 2 : ℝ) * (‖inner K (u j) (w l)‖ ^ 2 + ‖inner K (u l) (w j)‖ ^ 2) :=
          Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun j _ ↦ hterm l j
        _ = (1 / 2 : ℝ) * ((∑ j : Fin n, ∑ l : Fin n, ‖inner K (u j) (w l)‖ ^ 2) +
              (∑ l : Fin n, ∑ j : Fin n, ‖inner K (u l) (w j)‖ ^ 2)) := by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_comm]
        _ = (n : ℝ) := by
            have h1 : (∑ j : Fin n, ∑ l : Fin n, ‖inner K (u j) (w l)‖ ^ 2) = (n : ℝ) := by
              simp_rw [hparseval (u _), hu_norm, one_pow, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, mul_one]
            rw [h1]
            ring
    have hr_pos : 0 < r := by
      rcases rclike_cases K with ⟨hr, _⟩ | ⟨hr, _⟩ <;>
        · dsimp only [r]; rw [hr]; norm_num
    set t₀ : ℝ := 1 / Real.sqrt (r⁻¹ + ((n - d : ℕ) : ℝ))
    have ht₀_pos : 0 < t₀ := by positivity
    set a : ℝ := t₀ * (1 + 2 * t₀) / (2 * (1 + t₀) ^ 2)
    set b : ℝ := (1 + 2 * t₀ + 3 * t₀ ^ 2) / (2 * t₀ * (1 + t₀) ^ 2)
    set c : ℝ := 1 / (2 * t₀ * (1 + t₀) ^ 2)
    have hb_nn : 0 ≤ b := by positivity
    have hc_nn : 0 ≤ c := by positivity
    set S : ℝ := ∑ j : Fin n, α j
    have hmaj_sum :
        (∑ l : Fin n, ∑ j : Fin n, ‖inner K (w l) (w j)‖) ≤
          a * S ^ 2 + b * (∑ l : Fin n, ∑ j : Fin n, α l * α j * ‖inner K (u l) (u j)‖ ^ 2) -
            c * (∑ l : Fin n, ∑ j : Fin n, α l * α j * ‖inner K (u l) (u j)‖ ^ 4) := by
      have hpt : ∀ l j : Fin n,
          ‖inner K (w l) (w j)‖ ≤
            a * (α l * α j) + b * (α l * α j * ‖inner K (u l) (u j)‖ ^ 2) -
              c * (α l * α j * ‖inner K (u l) (u j)‖ ^ 4) := by
        intro l j
        have ht1 : ‖inner K (u l) (u j)‖ ≤ 1 := by
          simpa [hu_norm l, hu_norm j] using norm_inner_le_norm (u l) (u j)
        have hq := quartic_majorization ht₀_pos (norm_nonneg (inner K (u l) (u j))) ht1
        have hα_nn : 0 ≤ α l * α j := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        rw [hinner_w_eq l j]
        have hmul := mul_le_mul_of_nonneg_left hq hα_nn
        linarith
      have hsum_le := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦
        Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpt l j
      have ha_eq : (∑ l : Fin n, ∑ j : Fin n, a * (α l * α j)) = a * S ^ 2 := by
        calc
          (∑ l : Fin n, ∑ j : Fin n, a * (α l * α j)) =
              a * ∑ l : Fin n, (α l * ∑ j : Fin n, α j) := by
                simp_rw [← Finset.mul_sum]
          _ = a * S ^ 2 := by
                rw [← Finset.sum_mul]; dsimp only [S]; ring
      have hb_eq : (∑ l : Fin n, ∑ j : Fin n, b * (α l * α j * ‖inner K (u l) (u j)‖ ^ 2)) =
          b * ∑ l : Fin n, ∑ j : Fin n, α l * α j * ‖inner K (u l) (u j)‖ ^ 2 := by
        simp_rw [← Finset.mul_sum]
      have hc_eq : (∑ l : Fin n, ∑ j : Fin n, c * (α l * α j * ‖inner K (u l) (u j)‖ ^ 4)) =
          c * ∑ l : Fin n, ∑ j : Fin n, α l * α j * ‖inner K (u l) (u j)‖ ^ 4 := by
        simp_rw [← Finset.mul_sum]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_le
      linarith
    have hw2 := weighted_second_welch (by omega : 1 ≤ n - d) hu_norm α
    rcases bukhCox_algebraic_identity (K := K) (k := n - d) (by omega) with ⟨hcoeff_nn, hid_alg⟩
    have hS_sq : S ^ 2 ≤ (n : ℝ) * ((n - d : ℕ) : ℝ) := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin n ↦ α j)
      simpa [S, α, Finset.card_univ, Fintype.card_fin, hsum_sq] using hcs
    have hstep_comb :
        (∑ l : Fin n, ∑ j : Fin n, ‖inner K (w l) (w j)‖) ≤
          (a - c * ((r + 1) / (((n - d : ℕ) : ℝ) * (r * ((n - d : ℕ) : ℝ) + 1)))) * S ^ 2 +
            b * (n : ℝ) := by
      have hw2' :
          c * (((r + 1) / (((n - d : ℕ) : ℝ) * (r * ((n - d : ℕ) : ℝ) + 1))) * S ^ 2) ≤
            c * (∑ l : Fin n, ∑ j : Fin n, α l * α j * ‖inner K (u l) (u j)‖ ^ 4) :=
        mul_le_mul_of_nonneg_left hw2 hc_nn
      have hb' :
          b * (∑ l : Fin n, ∑ j : Fin n, α l * α j * ‖inner K (u l) (u j)‖ ^ 2) ≤ b * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hinner_sq_sum hb_nn
      linarith
    have hstep_n :
        (∑ l : Fin n, ∑ j : Fin n, ‖inner K (w l) (w j)‖) ≤
          (n : ℝ) * (((n - d : ℕ) : ℝ) * a + b - c * ((r + 1) / (r * ((n - d : ℕ) : ℝ) + 1))) := by
      have hmul_S :
          (a - c * ((r + 1) / (((n - d : ℕ) : ℝ) * (r * ((n - d : ℕ) : ℝ) + 1)))) * S ^ 2 ≤
            (a - c * ((r + 1) / (((n - d : ℕ) : ℝ) * (r * ((n - d : ℕ) : ℝ) + 1)))) *
              ((n : ℝ) * ((n - d : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hS_sq hcoeff_nn
      have hk_ne : ((n - d : ℕ) : ℝ) ≠ 0 := by positivity
      have hid_n :
          (a - c * ((r + 1) / (((n - d : ℕ) : ℝ) * (r * ((n - d : ℕ) : ℝ) + 1)))) *
              ((n : ℝ) * ((n - d : ℕ) : ℝ)) + b * (n : ℝ) =
            (n : ℝ) * (((n - d : ℕ) : ℝ) * a + b -
              c * ((r + 1) / (r * ((n - d : ℕ) : ℝ) + 1))) := by
        field_simp [hk_ne]
        ring
      linarith
    change ((n - d : ℕ) : ℝ) * a + b - c * ((r + 1) / (r * ((n - d : ℕ) : ℝ) + 1)) =
        ((n - d : ℕ) : ℝ) * (1 + r * (((n - d : ℕ) : ℝ) - 1) *
          Real.sqrt (r⁻¹ + ((n - d : ℕ) : ℝ))) / (gerzonBound K (n - d) : ℝ) at hid_alg
    rw [hid_alg] at hstep_n
    have hupper := hineq.trans (mul_le_mul_of_nonneg_left hstep_n hμ_nn)
    have hgb_pos : (0 : ℝ) < (gerzonBound K (n - d) : ℝ) := by
      exact_mod_cast one_le_gerzonBound K hk1
    have hk_pos : (0 : ℝ) < ((n - d : ℕ) : ℝ) := by positivity
    have hdiv_k :
        1 + μ ≤
          μ * ((n : ℝ) * (1 + r * (((n - d : ℕ) : ℝ) - 1) *
            Real.sqrt (r⁻¹ + ((n - d : ℕ) : ℝ))) / (gerzonBound K (n - d) : ℝ)) := by
      have hfactor :
          μ * ((n : ℝ) * (((n - d : ℕ) : ℝ) * (1 + r * (((n - d : ℕ) : ℝ) - 1) *
            Real.sqrt (r⁻¹ + ((n - d : ℕ) : ℝ))) / (gerzonBound K (n - d) : ℝ))) =
          (μ * ((n : ℝ) * (1 + r * (((n - d : ℕ) : ℝ) - 1) *
            Real.sqrt (r⁻¹ + ((n - d : ℕ) : ℝ))) / (gerzonBound K (n - d) : ℝ))) *
            ((n - d : ℕ) : ℝ) := by ring
      rw [hfactor] at hupper
      exact le_of_mul_le_mul_right hupper hk_pos
    have hfin := mul_le_mul_of_nonneg_right hdiv_k hgb_pos.le
    rw [mul_assoc, div_mul_cancel₀ _ hgb_pos.ne'] at hfin
    exact hfin

end BukhCoxBound

end Papers.arxiv_2210_07062
