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

public import Papers.arxiv_2210_02280.ZwegersCompletionWirtinger

import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# $\bar\partial$-Cancellation and Holomorphy of the $S$-Completion Difference (Section 8.1)

This module proves that the non-holomorphic Zwegers completion correction difference
`S_phiAdd m τ z1 z2 - phiAdd m τ z1 z2` is entire in $z_1$ by verifying that its Wirtinger
$\bar\partial_{z_1}$-derivative vanishes identically, and deduces holomorphy of `completionDiff`
in $z_1$ away from the period lattice $\mathbb{Z}\tau + \mathbb{Z}$.

## Main declarations

- `sum_range_cexp_orthog`: discrete Fourier orthogonality on `Finset.range M`.
- `S_phiAdd`, `completionDiff`: normalized $S$-transform difference for $\Phi_{\rm add}$ and
  $\widetilde{\Phi}^{[m,0]\,\ast}$.
- `antiPart_S_phiAdd_sub_phiAdd`: exact cancellation of the $\bar\partial_{z_1}$-derivatives of
  `S_phiAdd` and `phiAdd` via the theta $S$-transformations.
- `differentiable_S_phiAdd_sub_phiAdd`: `z1 ↦ S_phiAdd m τ z1 z2 - phiAdd m τ z1 z2` is entire.
- `differentiableAt_completionDiff_fst`: `z1 ↦ completionDiff m τ z1 z2` is holomorphic away from
  $\mathbb{Z}\tau + \mathbb{Z}$.

## Source correspondence

Corresponds to the holomorphy step in `\cite{W2022c}`, Lemma 2.1, cited in Section 8.1 of
Minoru Wakimoto, *Mock theta functions and indefinite modular forms II* (`arXiv:2210.02280v2`),
lines 4036--4091.

## Formalization Notes

None.
-/

public section

open Complex Filter
open scoped BigOperators Real Topology UpperHalfPlane ComplexConjugate

namespace Papers.arxiv_2210_02280

/-! ### Discrete Fourier orthogonality and $S$-completion definitions -/

/-- Discrete Fourier orthogonality over `Finset.range M`. -/
theorem sum_range_cexp_orthog {M : ℕ} (hM : 0 < M) (a : ℤ) :
    (∑ j ∈ Finset.range M, cexp (2 * π * I * j * a / M)) =
      if (a % (M : ℤ) = 0) then (M : ℂ) else 0 := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let w : ℂ := cexp (2 * π * I * a / M)
  have hpow : ∀ j : ℕ, cexp (2 * π * I * j * a / M) = w ^ j := fun j ↦ by
    dsimp [w]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hpow]
  by_cases hdiv : a % (M : ℤ) = 0
  · simp only [hdiv, ↓reduceIte]
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hdiv
    have hw1 : w = 1 := by
      dsimp [w]
      rw [show 2 * π * I * (a : ℂ) / M = ((q : ℂ) * (2 * π * I)) by
        rw [hq]; push_cast; field_simp [hM0], Complex.exp_int_mul_two_pi_mul_I]
    simp [hw1]
  · simp only [hdiv, ↓reduceIte]
    have hw_ne : w ≠ 1 := by
      intro hw1
      have hexp : cexp (2 * π * I * a / M) = cexp 0 := by rw [← Complex.exp_zero] at hw1; exact hw1
      obtain ⟨q, hq⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      have ha_eq : (a : ℂ) = (M * q : ℤ) := by
        push_cast
        have h1 : 2 * π * I * (a : ℂ) / M = q * (2 * π * I) := by linear_combination hq
        have h2 := congrArg (· * (M : ℂ)) h1
        field_simp [hM0] at h2
        exact h2
      have ha_int : a = (M : ℤ) * q := by exact_mod_cast ha_eq
      exact hdiv (Int.emod_eq_zero_of_dvd ⟨q, ha_int⟩)
    have hgeom : (∑ j ∈ Finset.range M, w ^ j) * (w - 1) = w ^ M - 1 := geom_sum_mul w M
    have hwM : w ^ M = 1 := by
      dsimp [w]
      rw [← Complex.exp_nat_mul, show (M : ℂ) * (2 * π * I * a / M) = a * (2 * π * I) by
        field_simp [hM0], Complex.exp_int_mul_two_pi_mul_I]
    rw [hwM, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw_ne)

/-- Normalized $S$-transform of Zwegers's correction $\Phi_{\rm add}^{[m,0]\,\ast}$:
$\tau^{-1} e^{-\frac{2\pi i m}{\tau} z_1 z_2}
\Phi_{\rm add}^{[m,0]\,\ast}(-1/\tau, z_1/\tau, z_2/\tau)$. -/
noncomputable def S_phiAdd (m : ℕ) (τ z1 z2 : ℂ) : ℂ :=
  τ⁻¹ * cexp (-2 * π * I * m * z1 * z2 / τ) * phiAdd m (-1 / τ) (z1 / τ) (z2 / τ)

theorem S_phiAdd_def (m : ℕ) (τ z1 z2 : ℂ) :
    S_phiAdd m τ z1 z2 =
      τ⁻¹ * cexp (-2 * π * I * m * z1 * z2 / τ) * phiAdd m (-1 / τ) (z1 / τ) (z2 / τ) := by
  rfl

/-- Modular discrepancy between the normalized $S$-transform of $\widetilde{\Phi}^{[m,0]\,\ast}$
and $\widetilde{\Phi}^{[m,0]\,\ast}(\tau, z_1, z_2, 0)$. -/
noncomputable def completionDiff (m : ℕ) (τ z1 z2 : ℂ) : ℂ :=
  τ⁻¹ * cexp (-2 * π * I * m * z1 * z2 / τ) *
      phiTildeAst m (-1 / τ) (z1 / τ) (z2 / τ) - phiTildeAst m τ z1 z2

theorem completionDiff_def (m : ℕ) (τ z1 z2 : ℂ) :
    completionDiff m τ z1 z2 =
      τ⁻¹ * cexp (-2 * π * I * m * z1 * z2 / τ) *
        phiTildeAst m (-1 / τ) (z1 / τ) (z2 / τ) - phiTildeAst m τ z1 z2 := by
  rfl

/-! ### Wirtinger $\bar\partial_{z_1}$ of `phiAdd` and `S_phiAdd` -/

private lemma antiPart_zero : antiPart (0 : ℂ →L[ℝ] ℂ) = 0 := by
  have h : (0 : ℂ →L[ℝ] ℂ) = (0 : ℂ) • (0 : ℂ →L[ℝ] ℂ) := by simp
  rw [h, antiPart_smul, zero_mul]

private lemma antiPart_sum {ι : Type*} (s : Finset ι) (f : ι → (ℂ →L[ℝ] ℂ)) :
    antiPart (∑ i ∈ s, f i) = ∑ i ∈ s, antiPart (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [antiPart_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, antiPart_add, ih]

private lemma hasFDerivAt_phiAdd_fst {m : ℕ} (hm : 0 < m) {s : ℂ} (hs : 0 < s.im) (z2 w : ℂ) :
    ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun v ↦ phiAdd m s v z2) L w ∧
      antiPart L =
        -(1 / 4 : ℂ) * I * (Real.sqrt (4 * m / s.im) : ℂ) *
          Real.exp (-4 * π * m * ((w - z2) / 2).im ^ 2 / s.im) *
          ∑ j ∈ Finset.range (2 * m),
            thetaPlus (j : ℝ) m (-conj s) (conj w - conj z2) *
              (thetaPlus (j : ℝ) m s (w + z2) + thetaPlus (-j : ℝ) m s (w + z2)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  choose L hL_fderiv hL_anti using fun j : ℕ ↦
    antiPart_zwegersR (j : ℝ) hm_pos hs ((w - z2) / 2)
  let df_j : ℕ → (ℂ →L[ℝ] ℂ) := fun j ↦
    (L j).comp (((1 / 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ)
  have hlin_u : HasDerivAt (fun v : ℂ ↦ (v - z2) / 2) (1 / 2) w := by
    have h1 : HasDerivAt (fun v : ℂ ↦ (v - z2) * (1 / 2)) (1 * (1 / 2)) w :=
      ((hasDerivAt_id w).sub_const z2).mul_const (1 / 2)
    simpa [div_eq_mul_inv] using h1
  have hlin_u' : HasFDerivAt (fun v : ℂ ↦ (v - z2) / 2)
      (((1 / 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ) w :=
    (hlin_u.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by
      ext v; simp [smul_eq_mul, mul_comm])
  have hf_j : ∀ j : ℕ, HasFDerivAt (fun v ↦ zwegersR j m s ((v - z2) / 2)) (df_j j) w :=
    fun j ↦ (hL_fderiv j).comp w hlin_u'
  let g_j : ℕ → ℂ → ℂ := fun j v ↦ thetaPlus j m s (v + z2) + thetaPlus (-j) m s (v + z2)
  have hg_diff : ∀ j : ℕ, DifferentiableAt ℂ (g_j j) w := fun j ↦
    ((differentiable_thetaPlus_z j hm_ne hs).comp (differentiable_id.add_const z2) w).add
      ((differentiable_thetaPlus_z (-j) hm_ne hs).comp (differentiable_id.add_const z2) w)
  let dg_j : ℕ → (ℂ →L[ℝ] ℂ) := fun j ↦
    ((deriv (g_j j) w • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ)
  have hg_fderiv : ∀ j : ℕ, HasFDerivAt (g_j j) (dg_j j) w := fun j ↦
    ((hg_diff j).hasDerivAt.hasFDerivAt).restrictScalars ℝ |>.congr_fderiv (by
      ext v; dsimp [dg_j]; simp [smul_eq_mul, mul_comm])
  let hterm : ℕ → (ℂ →L[ℝ] ℂ) := fun j ↦
    g_j j w • df_j j + zwegersR j m s ((w - z2) / 2) • dg_j j
  have hprod : ∀ j : ℕ,
      HasFDerivAt (fun v ↦ zwegersR j m s ((v - z2) / 2) * g_j j v) (hterm j) w :=
    fun j ↦ ((hf_j j).fun_mul (hg_fderiv j)).congr_fderiv (by dsimp [hterm]; rw [add_comm])
  let Ltot : ℂ →L[ℝ] ℂ := -(1 / 2 : ℂ) • (∑ j ∈ Finset.range (2 * m), hterm j)
  have hLtot : HasFDerivAt (fun v ↦ phiAdd m s v z2) Ltot w := by
    have heq : (fun v ↦ phiAdd m s v z2) =
        fun v ↦ -(1 / 2 : ℂ) * ∑ j ∈ Finset.range (2 * m),
          zwegersR j m s ((v - z2) / 2) * g_j j v := by
      ext v; rw [phiAdd_def]
    rw [heq]
    exact (HasFDerivAt.fun_sum fun j _ ↦ hprod j).const_smul (-(1 / 2 : ℂ))
  refine ⟨Ltot, hLtot, ?_⟩
  have hdg_anti : ∀ j : ℕ, antiPart (dg_j j) = 0 := fun j ↦
    antiPart_of_differentiableAt (hg_fderiv j) (hg_diff j)
  have hconj_half : conj (1 / 2 : ℂ) = (1 / 2 : ℂ) := Complex.conj_eq_iff_im.mpr (by simp)
  have hconj_two : conj (2 : ℂ) = 2 := Complex.conj_eq_iff_im.mpr (by simp)
  have hdf_anti : ∀ j : ℕ, antiPart (df_j j) = (1 / 2 : ℂ) * antiPart (L j) := fun j ↦ by
    have hsm : df_j j = (L j).comp (((1 / 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ) := rfl
    rw [hsm, antiPart_comp_complex, hconj_half]
  have hterm_anti : ∀ j : ℕ, antiPart (hterm j) =
      (1 / 2 : ℂ) * I * (Real.sqrt (4 * m / s.im) : ℂ) *
        Real.exp (-4 * π * m * ((w - z2) / 2).im ^ 2 / s.im) *
        (thetaPlus j m (-conj s) (conj w - conj z2) * g_j j w) := fun j ↦ by
    dsimp [hterm]
    rw [antiPart_add, antiPart_smul, antiPart_smul, hdg_anti, mul_zero, add_zero, hdf_anti,
      hL_anti]
    have h2conj : 2 * conj ((w - z2) / 2) = conj w - conj z2 := by
      rw [map_div₀, map_sub, hconj_two]; ring
    rw [h2conj]
    ring
  dsimp [Ltot]
  rw [antiPart_smul, antiPart_sum]
  simp_rw [hterm_anti, ← Finset.mul_sum]
  dsimp [g_j]
  push_cast
  ring

private lemma cexp_S_cancel_factors {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (w z2 : ℂ) :
    let τ₁ : ℂ := -1 / τ
    let σ : ℂ := -conj τ
    let Z : ℂ := -(conj w - conj z2)
    τ⁻¹ * conj τ⁻¹ * (Real.sqrt (4 * m / τ₁.im) : ℂ) *
        (-I * σ) ^ (1 / 2 : ℂ) * (-I * τ) ^ (1 / 2 : ℂ) =
      (Real.sqrt (4 * m / τ.im) : ℂ) ∧
      cexp (-2 * π * I * m * w * z2 / τ) *
        ((Real.exp (-4 * π * m * ((w / τ - z2 / τ) / 2).im ^ 2 / τ₁.im) : ℝ) : ℂ) *
        cexp (π * I * m * Z ^ 2 / (2 * σ)) *
        cexp (π * I * m * (w + z2) ^ 2 / (2 * τ)) =
      (Real.exp (-4 * π * m * ((w - z2) / 2).im ^ 2 / τ.im) : ℝ) := by
  intro τ₁ σ Z
  have hτ0 : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  have hτconj0 : conj τ ≠ 0 := star_ne_zero.mpr hτ0
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hτ₁ : 0 < τ₁.im := inv_neg_im_pos hτ
  have hτ_im_c : τ - conj τ ≠ 0 := by
    have h1 : τ - conj τ = 2 * I * (τ.im : ℂ) := by apply Complex.ext <;> simp; ring
    rw [h1]
    exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (Complex.ofReal_ne_zero.mpr hτ.ne')
  have hσ0 : σ ≠ 0 := neg_ne_zero.mpr hτconj0
  have hnormSq : Complex.normSq τ = ‖τ‖ ^ 2 := Complex.normSq_eq_norm_sq τ
  have hτ₁_im : τ₁.im = τ.im / ‖τ‖ ^ 2 := by
    dsimp [τ₁]
    rw [neg_div, Complex.neg_im, Complex.div_im, Complex.one_im, Complex.one_re, zero_mul,
      one_mul, zero_div, zero_sub, neg_neg, hnormSq]
  have hsqrt : Real.sqrt (4 * m / τ₁.im) = ‖τ‖ * Real.sqrt (4 * m / τ.im) := by
    rw [hτ₁_im, div_div_eq_mul_div, show 4 * m * ‖τ‖ ^ 2 / τ.im = ‖τ‖ ^ 2 * (4 * m / τ.im) by
      ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hinv_conj : τ⁻¹ * conj τ⁻¹ = ((‖τ‖ ^ 2)⁻¹ : ℝ) := by
    have hmul : τ * conj τ = ((‖τ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, hnormSq]
    have h1 : τ⁻¹ * conj τ⁻¹ = (conj τ * τ)⁻¹ := by
      rw [map_inv₀, mul_inv_rev]
    rw [h1, mul_comm, hmul, Complex.ofReal_inv]
  have hcpow : (-I * σ) ^ (1 / 2 : ℂ) * (-I * τ) ^ (1 / 2 : ℂ) = (‖τ‖ : ℂ) := by
    have hre : 0 < (-I * τ).re := by
      rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]; exact hτ
    have hconj_arg : conj (-I * τ) = -I * σ := by
      dsimp [σ]; simp only [map_mul, map_neg, Complex.conj_I]; ring
    have hconj_half : conj (1 / 2 : ℂ) = (1 / 2 : ℂ) := Complex.conj_eq_iff_im.mpr (by simp)
    have hconj_cpow : (-I * σ) ^ (1 / 2 : ℂ) = conj ((-I * τ) ^ (1 / 2 : ℂ)) := by
      rw [← hconj_arg, Complex.conj_cpow _ _ (Complex.arg_lt_pi_iff.mpr (Or.inl hre.le)).ne,
        hconj_half]
    rw [hconj_cpow, Complex.conj_mul']
    norm_cast
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real,
      ← Real.sqrt_eq_rpow, Real.sq_sqrt (norm_nonneg _), norm_mul, norm_neg,
      Complex.norm_I, one_mul]
  constructor
  · calc
      τ⁻¹ * conj τ⁻¹ * (Real.sqrt (4 * m / τ₁.im) : ℂ) *
          (-I * σ) ^ (1 / 2 : ℂ) * (-I * τ) ^ (1 / 2 : ℂ)
        = (τ⁻¹ * conj τ⁻¹) * (Real.sqrt (4 * m / τ₁.im) : ℂ) *
            ((-I * σ) ^ (1 / 2 : ℂ) * (-I * τ) ^ (1 / 2 : ℂ)) := by ring
      _ = ((‖τ‖ ^ 2)⁻¹ : ℝ) * ((‖τ‖ * Real.sqrt (4 * m / τ.im) : ℝ) : ℂ) * (‖τ‖ : ℂ) := by
          rw [hinv_conj, hsqrt, hcpow]
      _ = (Real.sqrt (4 * m / τ.im) : ℂ) := by
          have hτnorm : (‖τ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hτ0)
          push_cast; field_simp [hτnorm]
  · rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    have hconj_two : conj (2 : ℂ) = 2 := Complex.conj_eq_iff_im.mpr (by simp)
    have him_eq : ∀ x : ℂ, (x.im : ℂ) = (x - conj x) / (2 * I) := fun x ↦ by
      apply Complex.ext <;> simp [div_eq_mul_inv, Complex.inv_I]
      ring
    have hτ₁_im_c : (τ₁.im : ℂ) = (τ - conj τ) / (2 * I * τ * conj τ) := by
      rw [him_eq τ₁]
      dsimp [τ₁]
      simp only [map_div₀, map_neg, map_one]
      field_simp [hτ0, hτconj0, Complex.I_ne_zero]
      ring
    have hu1_im : (((w / τ - z2 / τ) / 2).im : ℂ) =
        ((w - z2) / τ - (conj w - conj z2) / conj τ) / (4 * I) := by
      rw [him_eq ((w / τ - z2 / τ) / 2)]
      simp only [map_div₀, map_sub, hconj_two]
      ring
    have hu2_im : (((w - z2) / 2).im : ℂ) = (w - z2 - (conj w - conj z2)) / (4 * I) := by
      rw [him_eq ((w - z2) / 2)]
      simp only [map_div₀, map_sub, hconj_two]
      ring
    push_cast
    rw [hτ₁_im_c, hu1_im, hu2_im, him_eq τ]
    dsimp [σ, Z]
    field_simp [hτ0, hτconj0, hτ_im_c, Complex.I_ne_zero]
    ring_nf
    simp only [Complex.I_sq]
    ring

/-- The $\bar\partial_{z_1}$-derivative of `z1 ↦ S_phiAdd m τ z1 z2 - phiAdd m τ z1 z2`
vanishes identically for all $m \in \mathbb{N}_+$, $\mathrm{Im}\,\tau > 0$,
and $z_2, w \in \mathbb{C}$. -/
theorem antiPart_S_phiAdd_sub_phiAdd {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (z2 w : ℂ) :
    ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun v ↦ S_phiAdd m τ v z2 - phiAdd m τ v z2) L w ∧ antiPart L = 0 := by
  have hτ0 : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  have hτ₁ : 0 < (-1 / τ).im := inv_neg_im_pos hτ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  let τ₁ : ℂ := -1 / τ
  let σ : ℂ := -conj τ
  have hσ : 0 < σ.im := by
    have h : σ.im = τ.im := by dsimp [σ]; simp
    simpa [h] using hτ
  let Z : ℂ := -(conj w - conj z2)
  obtain ⟨L₁, hL₁_fd, hL₁_anti⟩ := hasFDerivAt_phiAdd_fst hm hτ₁ (z2 / τ) (w / τ)
  obtain ⟨L₂, hL₂_fd, hL₂_anti⟩ := hasFDerivAt_phiAdd_fst hm hτ z2 w
  let E : ℂ → ℂ := fun v ↦ τ⁻¹ * cexp (-2 * π * I * m * v * z2 / τ)
  have hE_diff : DifferentiableAt ℂ E w := by
    dsimp [E]; fun_prop
  let dE : ℂ →L[ℝ] ℂ := ((deriv E w • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ)
  have hdE : HasFDerivAt E dE w :=
    ((hE_diff.hasDerivAt.hasFDerivAt).restrictScalars ℝ).congr_fderiv (by
      ext v; dsimp [dE]; simp [smul_eq_mul, mul_comm])
  let g₁ : ℂ → ℂ := fun v ↦ phiAdd m τ₁ (v / τ) (z2 / τ)
  let dg₁ : ℂ →L[ℝ] ℂ := L₁.comp ((τ⁻¹ • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ)
  have hdiv_fd : HasDerivAt (fun v : ℂ ↦ v / τ) τ⁻¹ w := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id w).mul_const τ⁻¹
  have hdiv_fd' : HasFDerivAt (fun v : ℂ ↦ v / τ)
      ((τ⁻¹ • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ) w :=
    (hdiv_fd.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by
      ext v; simp [smul_eq_mul, mul_comm])
  have hdg₁ : HasFDerivAt g₁ dg₁ w := by
    change HasFDerivAt ((fun v ↦ phiAdd m (-1 / τ) v (z2 / τ)) ∘ fun v ↦ v / τ) dg₁ w
    exact hL₁_fd.comp w hdiv_fd'
  let L_S : ℂ →L[ℝ] ℂ := E w • dg₁ + g₁ w • dE
  have hL_S : HasFDerivAt (fun v ↦ S_phiAdd m τ v z2) L_S w := by
    have heq : (fun v ↦ S_phiAdd m τ v z2) = fun v ↦ E v * g₁ v := by
      ext v; rw [S_phiAdd_def]
    rw [heq]
    exact hdE.fun_mul hdg₁
  refine ⟨L_S - L₂, hL_S.sub hL₂_fd, ?_⟩
  rw [antiPart_sub, sub_eq_zero]
  have hdE_anti : antiPart dE = 0 := antiPart_of_differentiableAt hdE hE_diff
  have hdg₁_anti : antiPart dg₁ = conj τ⁻¹ * antiPart L₁ := antiPart_comp_complex τ⁻¹
  have hL_S_anti : antiPart L_S = E w * conj τ⁻¹ * antiPart L₁ := by
    dsimp [L_S]
    rw [antiPart_add, antiPart_smul, antiPart_smul, hdE_anti, mul_zero, add_zero, hdg₁_anti]
    ring
  rw [hL_S_anti, hL₁_anti, hL₂_anti]
  have hneg_conj : -conj τ₁ = -1 / σ := by
    dsimp [τ₁, σ]; simp [map_div₀, map_neg, map_one]; ring
  have hconj_diff : conj (w / τ) - conj (z2 / τ) = Z / σ := by
    dsimp [σ, Z]; simp [map_div₀]; ring
  have hwz_div : w / τ + z2 / τ = (w + z2) / τ := by ring
  have hreidx_sum :
      (∑ j ∈ Finset.range (2 * m),
          thetaPlus (j : ℝ) m (-conj τ₁) (conj (w / τ) - conj (z2 / τ)) *
            (thetaPlus (j : ℝ) m τ₁ (w / τ + z2 / τ) +
              thetaPlus (-j : ℝ) m τ₁ (w / τ + z2 / τ))) =
        (-I * σ) ^ (1 / 2 : ℂ) * (-I * τ) ^ (1 / 2 : ℂ) *
          cexp (π * I * m * Z ^ 2 / (2 * σ)) * cexp (π * I * m * (w + z2) ^ 2 / (2 * τ)) *
          ∑ k ∈ Finset.range (2 * m),
            thetaPlus (k : ℝ) m (-conj τ) (conj w - conj z2) *
              (thetaPlus (k : ℝ) m τ (w + z2) + thetaPlus (-k : ℝ) m τ (w + z2)) := by
    rw [hneg_conj, hconj_diff, hwz_div]
    have h2m_pos : 0 < 2 * m := by positivity
    have h2m_ne : (2 * m : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
    have hS1 : ∀ j : ℕ, thetaPlus (j : ℝ) m (-1 / σ) (Z / σ) =
        (-I * σ) ^ (1 / 2 : ℂ) / (Real.sqrt (2 * m) : ℂ) *
          cexp (π * I * m * Z ^ 2 / (2 * σ)) *
          ∑ k' ∈ Finset.range (2 * m),
            cexp (-2 * π * I * j * k' / (2 * m)) * thetaPlus (k' : ℝ) m σ Z := fun j ↦ by
      have h := thetaPlus_S_transform_int h2m_pos (j : ℤ) hσ Z
      push_cast at h ⊢
      rw [show (2 * (m : ℝ) / 2) = (m : ℝ) by ring,
        show (2 * (m : ℂ) / 2) = (m : ℂ) by ring] at h
      exact h
    have hS2 : ∀ j : ℕ, thetaPlus (j : ℝ) m τ₁ ((w + z2) / τ) +
          thetaPlus (-j : ℝ) m τ₁ ((w + z2) / τ) =
        (-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt (2 * m) : ℂ) *
          cexp (π * I * m * (w + z2) ^ 2 / (2 * τ)) *
          ∑ k ∈ Finset.range (2 * m),
            cexp (-2 * π * I * j * k / (2 * m)) *
              (thetaPlus (k : ℝ) m τ (w + z2) + thetaPlus (-k : ℝ) m τ (w + z2)) := fun j ↦ by
      have h := thetaPlus_symm_S_transform h2m_pos (j : ℤ) hτ (w + z2)
      push_cast at h ⊢
      rw [show (2 * (m : ℝ) / 2) = (m : ℝ) by ring,
        show (2 * (m : ℂ) / 2) = (m : ℂ) by ring] at h
      dsimp only [τ₁]
      exact h
    have hinner :
        (∑ j ∈ Finset.range (2 * m),
            (∑ k' ∈ Finset.range (2 * m),
                cexp (-2 * π * I * j * k' / (2 * m)) * thetaPlus (k' : ℝ) m σ Z) *
              (∑ k ∈ Finset.range (2 * m),
                cexp (-2 * π * I * j * k / (2 * m)) *
                  (thetaPlus (k : ℝ) m τ (w + z2) + thetaPlus (-k : ℝ) m τ (w + z2)))) =
          (2 * m : ℂ) *
            ∑ k ∈ Finset.range (2 * m),
              thetaPlus (k : ℝ) m (-conj τ) (conj w - conj z2) *
                (thetaPlus (k : ℝ) m τ (w + z2) + thetaPlus (-k : ℝ) m τ (w + z2)) := by
      have hswap :
          (∑ j ∈ Finset.range (2 * m),
              (∑ k' ∈ Finset.range (2 * m),
                  cexp (-2 * π * I * j * k' / (2 * m)) * thetaPlus (k' : ℝ) m σ Z) *
                (∑ k ∈ Finset.range (2 * m),
                  cexp (-2 * π * I * j * k / (2 * m)) *
                    (thetaPlus (k : ℝ) m τ (w + z2) + thetaPlus (-k : ℝ) m τ (w + z2)))) =
            ∑ k ∈ Finset.range (2 * m), ∑ k' ∈ Finset.range (2 * m),
              (∑ j ∈ Finset.range (2 * m),
                cexp (2 * π * I * j * (-(k' + k : ℤ) : ℤ) / (2 * m))) *
                (thetaPlus (k' : ℝ) m σ Z *
                  (thetaPlus (k : ℝ) m τ (w + z2) + thetaPlus (-k : ℝ) m τ (w + z2))) := by
        have hLHS :
            (∑ j ∈ Finset.range (2 * m),
                (∑ k' ∈ Finset.range (2 * m),
                    cexp (-2 * π * I * j * k' / (2 * m)) * thetaPlus (k' : ℝ) m σ Z) *
                  (∑ k ∈ Finset.range (2 * m),
                    cexp (-2 * π * I * j * k / (2 * m)) *
                      (thetaPlus (k : ℝ) m τ (w + z2) +
                        thetaPlus (-k : ℝ) m τ (w + z2)))) =
              ∑ j ∈ Finset.range (2 * m), ∑ k' ∈ Finset.range (2 * m),
                ∑ k ∈ Finset.range (2 * m),
                  cexp (-2 * π * I * j * k' / (2 * m)) * thetaPlus (k' : ℝ) m σ Z *
                    (cexp (-2 * π * I * j * k / (2 * m)) *
                      (thetaPlus (k : ℝ) m τ (w + z2) +
                        thetaPlus (-k : ℝ) m τ (w + z2))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k' _ ↦ Finset.mul_sum _ _ _
        rw [hLHS, Finset.sum_comm]
        have h1 : ∀ k' : ℕ,
            (∑ j ∈ Finset.range (2 * m), ∑ k ∈ Finset.range (2 * m),
              cexp (-2 * π * I * j * k' / (2 * m)) * thetaPlus (k' : ℝ) m σ Z *
                (cexp (-2 * π * I * j * k / (2 * m)) *
                  (thetaPlus (k : ℝ) m τ (w + z2) + thetaPlus (-k : ℝ) m τ (w + z2)))) =
            ∑ k ∈ Finset.range (2 * m),
              (∑ j ∈ Finset.range (2 * m),
                cexp (2 * π * I * j * (-(k' + k : ℤ) : ℤ) / (2 * m))) *
                (thetaPlus (k' : ℝ) m σ Z *
                  (thetaPlus (k : ℝ) m τ (w + z2) + thetaPlus (-k : ℝ) m τ (w + z2))) := by
          intro k'
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hex : cexp (-2 * π * I * j * k' / (2 * m)) *
              cexp (-2 * π * I * j * k / (2 * m)) =
              cexp (2 * π * I * j * (-(k' + k : ℤ) : ℤ) / (2 * m)) := by
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
          calc
            cexp (-2 * π * I * j * k' / (2 * m)) * thetaPlus (k' : ℝ) m σ Z *
                (cexp (-2 * π * I * j * k / (2 * m)) *
                  (thetaPlus (k : ℝ) m τ (w + z2) + thetaPlus (-k : ℝ) m τ (w + z2)))
              = (cexp (-2 * π * I * j * k' / (2 * m)) * cexp (-2 * π * I * j * k / (2 * m))) *
                  (thetaPlus (k' : ℝ) m σ Z *
                    (thetaPlus (k : ℝ) m τ (w + z2) +
                      thetaPlus (-k : ℝ) m τ (w + z2))) := by ring
            _ = _ := by rw [hex]
        simp_rw [h1]
        exact Finset.sum_comm
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      let k₀ : ℕ := if k = 0 then 0 else 2 * m - k
      have hk₀_mem : k₀ ∈ Finset.range (2 * m) := by
        rw [Finset.mem_range]; dsimp [k₀]; split_ifs <;> omega
      have hsing : ∀ k' ∈ Finset.range (2 * m),
          (∑ j ∈ Finset.range (2 * m),
            cexp (2 * π * I * j * (-(k' + k : ℤ) : ℤ) / (2 * m))) *
            (thetaPlus (k' : ℝ) m σ Z *
              (thetaPlus (k : ℝ) m τ (w + z2) + thetaPlus (-k : ℝ) m τ (w + z2))) =
          if k' = k₀ then
            (2 * m : ℂ) * (thetaPlus (k : ℝ) m (-conj τ) (conj w - conj z2) *
              (thetaPlus (k : ℝ) m τ (w + z2) + thetaPlus (-k : ℝ) m τ (w + z2)))
          else 0 := by
        intro k' hk'
        rw [Finset.mem_range] at hk'
        have horth := sum_range_cexp_orthog h2m_pos (-(k' + k : ℤ))
        simp_rw [Nat.cast_mul, Nat.cast_ofNat] at horth
        rw [horth]
        have hmod_iff : ((-(k' + k : ℤ)) % (2 * m : ℤ) = 0) ↔ k' = k₀ := by
          dsimp [k₀]
          constructor
          · intro h
            obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h
            have hm_z : (0 : ℤ) < m := Int.natCast_pos.mpr hm
            have hb1 : -(4 * (m : ℤ)) < -((k' : ℤ) + k) := by omega
            have hb2 : -((k' : ℤ) + k) ≤ 0 := by omega
            have hq_ge : -1 ≤ q := by nlinarith
            have hq_le : q ≤ 0 := by nlinarith
            have hq_rng : q = 0 ∨ q = -1 := by omega
            rcases hq_rng with rfl | rfl <;> split_ifs <;> omega
          · intro h
            subst h
            split_ifs with hk0
            · subst hk0; simp
            · exact Int.emod_eq_zero_of_dvd ⟨-1, by omega⟩
        by_cases hkk' : k' = k₀
        · have hmod : (-(k' + k : ℤ)) % (2 * m : ℤ) = 0 := hmod_iff.mpr hkk'
          simp only [hmod, ↓reduceIte]
          simp only [hkk', ↓reduceIte]
          have hth_eq : thetaPlus (k₀ : ℝ) m σ Z =
              thetaPlus (k : ℝ) m (-conj τ) (conj w - conj z2) := by
            have hnegZ : conj w - conj z2 = -Z := by dsimp [Z]; ring
            rw [hnegZ, ← thetaPlus_neg_index (k : ℝ) m (-conj τ) Z]
            change thetaPlus (k₀ : ℝ) m σ Z = thetaPlus (-k : ℝ) m σ Z
            dsimp [k₀]
            split_ifs with hk0
            · subst hk0; simp
            · rw [show ((2 * m - k : ℕ) : ℝ) = (-k : ℝ) + 2 * (1 : ℤ) * m by
                rw [Nat.cast_sub hk.le]; push_cast; ring, thetaPlus_shift_index _ hm_ne 1]
          rw [hth_eq]
        · have hmod : ¬ ((-(k' + k : ℤ)) % (2 * m : ℤ) = 0) := mt hmod_iff.mp hkk'
          simp only [hmod, ↓reduceIte]
          simp only [hkk', ↓reduceIte, zero_mul]
      rw [Finset.sum_congr rfl hsing, Finset.sum_ite_eq']
      simp only [hk₀_mem, ↓reduceIte]
    calc
      ∑ j ∈ Finset.range (2 * m),
          thetaPlus (j : ℝ) m (-1 / σ) (Z / σ) *
            (thetaPlus (j : ℝ) m τ₁ ((w + z2) / τ) +
              thetaPlus (-j : ℝ) m τ₁ ((w + z2) / τ))
        = ((-I * σ) ^ (1 / 2 : ℂ) / (Real.sqrt (2 * m) : ℂ) *
              cexp (π * I * m * Z ^ 2 / (2 * σ))) *
            ((-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt (2 * m) : ℂ) *
              cexp (π * I * m * (w + z2) ^ 2 / (2 * τ))) *
            ∑ j ∈ Finset.range (2 * m),
              (∑ k' ∈ Finset.range (2 * m),
                  cexp (-2 * π * I * j * k' / (2 * m)) * thetaPlus (k' : ℝ) m σ Z) *
                (∑ k ∈ Finset.range (2 * m),
                  cexp (-2 * π * I * j * k / (2 * m)) *
                    (thetaPlus (k : ℝ) m τ (w + z2) + thetaPlus (-k : ℝ) m τ (w + z2))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hS1 j, hS2 j]
            ring
      _ = ((-I * σ) ^ (1 / 2 : ℂ) * (-I * τ) ^ (1 / 2 : ℂ) *
              cexp (π * I * m * Z ^ 2 / (2 * σ)) * cexp (π * I * m * (w + z2) ^ 2 / (2 * τ))) *
            ((2 * m : ℂ) / ((Real.sqrt (2 * m) : ℂ) * (Real.sqrt (2 * m) : ℂ))) *
            ∑ k ∈ Finset.range (2 * m),
              thetaPlus (k : ℝ) m (-conj τ) (conj w - conj z2) *
                (thetaPlus (k : ℝ) m τ (w + z2) + thetaPlus (-k : ℝ) m τ (w + z2)) := by
            rw [hinner]; ring
      _ = _ := by
            have hsq : (Real.sqrt (2 * m) : ℂ) * (Real.sqrt (2 * m) : ℂ) = (2 * m : ℂ) := by
              exact_mod_cast Real.mul_self_sqrt (by positivity : 0 ≤ 2 * (m : ℝ))
            rw [hsq, div_self h2m_ne, mul_one]
  obtain ⟨hc1, hc2⟩ := cexp_S_cancel_factors hm hτ w z2
  have h1 : E w * conj τ⁻¹ *
        (-(1 / 4 : ℂ) * I * (Real.sqrt (4 * m / τ₁.im) : ℂ) *
          Real.exp (-4 * π * m * ((w / τ - z2 / τ) / 2).im ^ 2 / τ₁.im) *
          ∑ j ∈ Finset.range (2 * m),
            thetaPlus (j : ℝ) m (-conj τ₁) (conj (w / τ) - conj (z2 / τ)) *
              (thetaPlus (j : ℝ) m τ₁ (w / τ + z2 / τ) +
                thetaPlus (-j : ℝ) m τ₁ (w / τ + z2 / τ))) =
      -(1 / 4 : ℂ) * I * (Real.sqrt (4 * m / τ.im) : ℂ) *
        Real.exp (-4 * π * m * ((w - z2) / 2).im ^ 2 / τ.im) *
        ∑ k ∈ Finset.range (2 * m),
          thetaPlus (k : ℝ) m (-conj τ) (conj w - conj z2) *
            (thetaPlus (k : ℝ) m τ (w + z2) + thetaPlus (-k : ℝ) m τ (w + z2)) := by
    rw [hreidx_sum]
    dsimp [E]
    calc
      τ⁻¹ * cexp (-2 * π * I * m * w * z2 / τ) * conj τ⁻¹ *
          (-(1 / 4 : ℂ) * I * (Real.sqrt (4 * m / τ₁.im) : ℂ) *
            Real.exp (-4 * π * m * ((w / τ - z2 / τ) / 2).im ^ 2 / τ₁.im) *
            ((-I * σ) ^ (1 / 2 : ℂ) * (-I * τ) ^ (1 / 2 : ℂ) *
              cexp (π * I * m * Z ^ 2 / (2 * σ)) * cexp (π * I * m * (w + z2) ^ 2 / (2 * τ)) *
              ∑ k ∈ Finset.range (2 * m),
                thetaPlus (k : ℝ) m (-conj τ) (conj w - conj z2) *
                  (thetaPlus (k : ℝ) m τ (w + z2) + thetaPlus (-k : ℝ) m τ (w + z2))))
        = -(1 / 4 : ℂ) * I *
            (τ⁻¹ * conj τ⁻¹ * (Real.sqrt (4 * m / τ₁.im) : ℂ) *
              (-I * σ) ^ (1 / 2 : ℂ) * (-I * τ) ^ (1 / 2 : ℂ)) *
            (cexp (-2 * π * I * m * w * z2 / τ) *
              ((Real.exp (-4 * π * m * ((w / τ - z2 / τ) / 2).im ^ 2 / τ₁.im) : ℝ) : ℂ) *
              cexp (π * I * m * Z ^ 2 / (2 * σ)) * cexp (π * I * m * (w + z2) ^ 2 / (2 * τ))) *
            ∑ k ∈ Finset.range (2 * m),
              thetaPlus (k : ℝ) m (-conj τ) (conj w - conj z2) *
                (thetaPlus (k : ℝ) m τ (w + z2) + thetaPlus (-k : ℝ) m τ (w + z2)) := by ring
      _ = _ := by rw [hc1, hc2]
  exact h1

/-- The non-holomorphic difference `z1 ↦ S_phiAdd m τ z1 z2 - phiAdd m τ z1 z2` is entire. -/
theorem differentiable_S_phiAdd_sub_phiAdd {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (z2 : ℂ) : Differentiable ℂ (fun z1 ↦ S_phiAdd m τ z1 z2 - phiAdd m τ z1 z2) := by
  intro w
  obtain ⟨L, hL, hanti⟩ := antiPart_S_phiAdd_sub_phiAdd hm hτ z2 w
  exact (hasDerivAt_of_hasFDerivAt_antiPart_zero hL hanti).differentiableAt

/-- For $z_2 \notin \mathbb{Z}\tau + \mathbb{Z}$, $z_1 \mapsto \text{completionDiff}\ m\ \tau\
z_1\ z_2$ is complex differentiable at every $z_1 \notin \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem differentiableAt_completionDiff_fst {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    DifferentiableAt ℂ (fun w ↦ completionDiff m τ w z2) z1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hτ₁ : 0 < (-1 / τ).im := inv_neg_im_pos hτ
  have hz1' : z1 / τ ∉ (UpperHalfPlane.periodPair ⟨-1 / τ, hτ₁⟩).lattice :=
    (notMem_lattice_div_iff hτ z1).mpr hz1
  have hz2' : z2 / τ ∉ (UpperHalfPlane.periodPair ⟨-1 / τ, hτ₁⟩).lattice :=
    (notMem_lattice_div_iff hτ z2).mpr hz2
  have hphi1 := differentiableAt_phiAst_z1 (norm_one : ‖(1 : ℂ)‖ = 1) hm_pos 0 hτ hz1 hz2 0
  have hphi2_base :=
    differentiableAt_phiAst_z1 (norm_one : ‖(1 : ℂ)‖ = 1) hm_pos 0 hτ₁ hz1' hz2' 0
  have hphi2 : DifferentiableAt ℂ (fun w ↦ phiAst 1 m 0 (-1 / τ) (w / τ) (z2 / τ) 0) z1 := by
    have hcomp := hphi2_base.comp z1 (differentiable_id.div_const τ z1)
    simpa only [Function.comp_def, id_eq] using hcomp
  have hpref : DifferentiableAt ℂ (fun w ↦ τ⁻¹ * cexp (-2 * π * I * m * w * z2 / τ)) z1 := by
    fun_prop
  have hadd := differentiable_S_phiAdd_sub_phiAdd hm hτ z2 z1
  have heq : (fun w ↦ completionDiff m τ w z2) =
      fun w ↦ (τ⁻¹ * cexp (-2 * π * I * m * w * z2 / τ) *
          phiAst 1 m 0 (-1 / τ) (w / τ) (z2 / τ) 0 - phiAst 1 m 0 τ w z2 0) +
        (S_phiAdd m τ w z2 - phiAdd m τ w z2) := by
    ext w
    rw [completionDiff_def, S_phiAdd_def, phiTildeAst_def, phiTildeAst_def]
    ring
  rw [heq]
  exact ((hpref.mul hphi2).sub hphi1).add hadd

end Papers.arxiv_2210_02280
