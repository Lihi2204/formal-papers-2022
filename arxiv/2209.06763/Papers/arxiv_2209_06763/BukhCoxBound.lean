module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "p-adic Welch Bounds and
   p-adic Zauner Conjecture", arXiv:2209.06763, https://arxiv.org/abs/2209.06763, DOI:
   https://doi.org/10.1134/S207004662403004X. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.SpherePacking.ComplexEquiangular
public import Papers.arxiv_2209_06763.WelchBounds

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Gerzon's Bound, `RCLike` Reduction, and the Bukh–Cox Bound

Formalization of Gerzon's bound `gerzonBound d 𝕜` and Theorem 3.6(i) (the Bukh–Cox bound) of
K. Mahesh Krishna, *"p-adic Welch Bounds and p-adic Zauner Conjecture"* (`arXiv:2209.06763v1`),
together with `ℝ`/`ℂ` isometric reduction lemmas for `EuclideanSpace 𝕜 (Fin d)` used by the
remaining classical companion bounds.

## Main declarations

- `Papers.arxiv_2209_06763.gerzonBound`: `d^2` over `ℂ` and `d * (d + 1) / 2` over `ℝ`.
- `Papers.arxiv_2209_06763.gerzonMultiplier`: `Module.finrank ℝ 𝕜 / 2` (`1/2` for `ℝ`,
  `1` for `ℂ`).
- `Papers.arxiv_2209_06763.bukh_cox_bound`: Theorem 3.6(i) (Bukh–Cox bound for `n > d`).

## Source correspondence

- `P-ADIC_WELCH.tex`:
  - Definition 3.5 (`P-ADIC_WELCH.tex:295-304`): `Papers.arxiv_2209_06763.gerzonBound`.
  - Theorem 3.6(i) (`P-ADIC_WELCH.tex:305-311`): `Papers.arxiv_2209_06763.bukh_cox_bound`.
-/

public section

namespace Papers.arxiv_2209_06763

section GerzonDefinition

/-- **Gerzon's bound** `𝓩(d, 𝕜)`: `d^2` when `Module.finrank ℝ 𝕜 = 2` (`𝕜 = ℂ`) and
`d * (d + 1) / 2` when `Module.finrank ℝ 𝕜 = 1` (`𝕜 = ℝ`). -/
@[expose] noncomputable def gerzonBound (d : ℕ) (𝕜 : Type*) [RCLike 𝕜] : ℕ :=
  if Module.finrank ℝ 𝕜 = 2 then d ^ 2 else d * (d + 1) / 2

theorem gerzonBound_def (d : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    gerzonBound d 𝕜 = if Module.finrank ℝ 𝕜 = 2 then d ^ 2 else d * (d + 1) / 2 := rfl

@[simp, grind =]
theorem gerzonBound_real (d : ℕ) : gerzonBound d ℝ = d * (d + 1) / 2 := by
  simp [gerzonBound_def]

@[simp, grind =]
theorem gerzonBound_complex (d : ℕ) : gerzonBound d ℂ = d ^ 2 := by
  simp [gerzonBound_def]

/-- Dimension multiplier `m = dim_ℝ(𝕜) / 2` (`1 / 2` for `ℝ`, `1` for `ℂ`). -/
@[expose] noncomputable def gerzonMultiplier (𝕜 : Type*) [RCLike 𝕜] : ℝ :=
  (Module.finrank ℝ 𝕜 : ℝ) / 2

theorem gerzonMultiplier_def (𝕜 : Type*) [RCLike 𝕜] :
    gerzonMultiplier 𝕜 = (Module.finrank ℝ 𝕜 : ℝ) / 2 := rfl

@[simp, grind =]
theorem gerzonMultiplier_real : gerzonMultiplier ℝ = 1 / 2 := by
  simp [gerzonMultiplier_def]

@[simp, grind =]
theorem gerzonMultiplier_complex : gerzonMultiplier ℂ = 1 := by
  simp [gerzonMultiplier_def]

end GerzonDefinition

section RCLikeReduction

private noncomputable def complexRingEquiv {𝕜 : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) ≠ 0) : 𝕜 ≃+* ℂ where
  toFun z := ⟨RCLike.re z, RCLike.im z⟩
  invFun w := (w.re : 𝕜) + (w.im : 𝕜) * RCLike.I
  left_inv z := by
    change (RCLike.re z : 𝕜) + (RCLike.im z : 𝕜) * RCLike.I = z
    rw [RCLike.re_add_im]
  right_inv w := by
    have him : RCLike.im (RCLike.I : 𝕜) = 1 :=
      RCLike.I_eq_zero_or_im_I_eq_one.resolve_left hI
    apply Complex.ext
    · simp only [map_add, RCLike.ofReal_re, RCLike.mul_re, RCLike.ofReal_im, zero_mul, sub_zero,
        RCLike.I_re, mul_zero, add_zero]
    · simp only [map_add, RCLike.ofReal_im, RCLike.mul_im, RCLike.ofReal_re, him, mul_one,
        zero_mul, add_zero, zero_add]
  map_add' z w := by apply Complex.ext <;> simp
  map_mul' z w := by
    have him : RCLike.im (RCLike.I : 𝕜) = 1 :=
      RCLike.I_eq_zero_or_im_I_eq_one.resolve_left hI
    have hII : (RCLike.I : 𝕜) * RCLike.I = -1 := RCLike.I_mul_I_of_ne_zero hI
    have hz : z = (RCLike.re z : 𝕜) + (RCLike.im z : 𝕜) * RCLike.I := (RCLike.re_add_im z).symm
    have hw : w = (RCLike.re w : 𝕜) + (RCLike.im w : 𝕜) * RCLike.I := (RCLike.re_add_im w).symm
    have hprod : z * w = ((RCLike.re z * RCLike.re w - RCLike.im z * RCLike.im w : ℝ) : 𝕜) +
        ((RCLike.re z * RCLike.im w + RCLike.im z * RCLike.re w : ℝ) : 𝕜) * RCLike.I := by
      conv_lhs => rw [hz, hw]
      calc ((RCLike.re z : 𝕜) + (RCLike.im z : 𝕜) * RCLike.I) *
            ((RCLike.re w : 𝕜) + (RCLike.im w : 𝕜) * RCLike.I)
          = (RCLike.re z : 𝕜) * (RCLike.re w : 𝕜) +
            ((RCLike.im z : 𝕜) * (RCLike.im w : 𝕜)) * ((RCLike.I : 𝕜) * RCLike.I) +
            ((RCLike.re z : 𝕜) * (RCLike.im w : 𝕜) +
              (RCLike.im z : 𝕜) * (RCLike.re w : 𝕜)) * RCLike.I := by ring
        _ = _ := by rw [hII]; push_cast; ring
    apply Complex.ext
    · rw [hprod]
      simp only [map_add, RCLike.ofReal_re, RCLike.mul_re, RCLike.ofReal_im, RCLike.I_re,
        mul_zero, zero_mul, sub_zero, add_zero, Complex.mul_re]
    · rw [hprod]
      simp only [map_add, RCLike.ofReal_im, RCLike.mul_im, RCLike.ofReal_re, him, mul_one,
        zero_mul, add_zero, zero_add, Complex.mul_im]

private lemma complexRingEquiv_norm {𝕜 : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) ≠ 0) (z : 𝕜) : ‖complexRingEquiv hI z‖ = ‖z‖ := by
  rw [Complex.norm_def, ← RCLike.sqrt_normSq_eq_norm, Complex.normSq_apply, RCLike.normSq_apply]
  rfl

private lemma complexRingEquiv_star {𝕜 : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) ≠ 0) (z : 𝕜) :
    complexRingEquiv hI (star z) = star (complexRingEquiv hI z) := by
  apply Complex.ext <;> simp [complexRingEquiv, RCLike.star_def]

private noncomputable def complexLinearIsometryEquiv {𝕜 : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) ≠ 0) : 𝕜 ≃ₗᵢ[ℝ] ℂ where
  toFun := complexRingEquiv hI
  invFun := (complexRingEquiv hI).symm
  left_inv := (complexRingEquiv hI).left_inv
  right_inv := (complexRingEquiv hI).right_inv
  map_add' := (complexRingEquiv hI).map_add
  map_smul' r z := by
    apply Complex.ext <;> simp [complexRingEquiv, RCLike.smul_re, RCLike.smul_im]
  norm_map' := complexRingEquiv_norm hI

private lemma finrank_rclike_eq_one {𝕜 : Type*} [RCLike 𝕜] (hI : (RCLike.I : 𝕜) = 0) :
    Module.finrank ℝ 𝕜 = 1 := by
  rw [(RCLike.realLinearIsometryEquiv hI).finrank_eq, Module.finrank_self]

private lemma finrank_rclike_eq_two {𝕜 : Type*} [RCLike 𝕜] (hI : (RCLike.I : 𝕜) ≠ 0) :
    Module.finrank ℝ 𝕜 = 2 := by
  rw [(complexLinearIsometryEquiv hI).finrank_eq]
  exact Complex.finrank_real_complex

/-- When `(RCLike.I : 𝕜) = 0`, `gerzonBound d 𝕜 = gerzonBound d ℝ` and
`gerzonMultiplier 𝕜 = gerzonMultiplier ℝ`. -/
theorem gerzon_eq_real_of_I_eq_zero {𝕜 : Type*} [RCLike 𝕜] (hI : (RCLike.I : 𝕜) = 0) (d : ℕ) :
    gerzonBound d 𝕜 = gerzonBound d ℝ ∧ gerzonMultiplier 𝕜 = gerzonMultiplier ℝ := by
  have hf := finrank_rclike_eq_one hI
  simp [gerzonBound_def, gerzonMultiplier_def, hf]

/-- When `(RCLike.I : 𝕜) ≠ 0`, `gerzonBound d 𝕜 = gerzonBound d ℂ` and
`gerzonMultiplier 𝕜 = gerzonMultiplier ℂ`. -/
theorem gerzon_eq_complex_of_I_ne_zero {𝕜 : Type*} [RCLike 𝕜] (hI : (RCLike.I : 𝕜) ≠ 0)
    (d : ℕ) :
    gerzonBound d 𝕜 = gerzonBound d ℂ ∧ gerzonMultiplier 𝕜 = gerzonMultiplier ℂ := by
  have hf := finrank_rclike_eq_two hI
  simp [gerzonBound_def, gerzonMultiplier_def, hf]

/-- Isometric transfer of `Fin n → EuclideanSpace 𝕜 (Fin d)` to `EuclideanSpace ℝ (Fin d)` when
`(RCLike.I : 𝕜) = 0`. -/
theorem exists_real_isometric_family {𝕜 : Type*} [RCLike 𝕜] (hI : (RCLike.I : 𝕜) = 0)
    {n d : ℕ} (τ : Fin n → EuclideanSpace 𝕜 (Fin d)) :
    ∃ τ' : Fin n → EuclideanSpace ℝ (Fin d),
      (∀ j, ‖τ' j‖ = ‖τ j‖) ∧ ∀ j k, ‖inner ℝ (τ' j) (τ' k)‖ = ‖inner 𝕜 (τ j) (τ k)‖ := by
  let τ' : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ WithLp.toLp 2 fun a : Fin d ↦ RCLike.re (τ j a)
  refine ⟨τ', fun j ↦ ?_, fun j k ↦ ?_⟩
  · have hsq : ‖τ' j‖ ^ 2 = ‖τ j‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have ha : ‖RCLike.re (τ j a)‖ = ‖τ j a‖ :=
        (RCLike.realLinearIsometryEquiv hI).norm_map (τ j a)
      simp [τ', ha]
    nlinarith [norm_nonneg (τ' j), norm_nonneg (τ j)]
  · have hnorm : ∀ z : 𝕜, ‖(RCLike.realLinearIsometryEquiv hI) z‖ = ‖z‖ :=
      (RCLike.realLinearIsometryEquiv hI).norm_map
    rw [← hnorm (inner 𝕜 (τ j) (τ k))]
    congr 1
    change inner ℝ (τ' j) (τ' k) = RCLike.re (inner 𝕜 (τ j) (τ k))
    simp only [PiLp.inner_apply, RCLike.inner_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change RCLike.re (τ k a) * RCLike.re (τ j a) =
      RCLike.re (τ k a * (starRingEnd 𝕜) (τ j a))
    have him := RCLike.im_eq_zero hI (τ k a)
    have himj := RCLike.im_eq_zero hI ((starRingEnd 𝕜) (τ j a))
    rw [RCLike.mul_re, him, himj, mul_zero, sub_zero]
    congr 1
    exact (RCLike.conj_re (τ j a)).symm

/-- Isometric transfer of `Fin n → EuclideanSpace 𝕜 (Fin d)` to `EuclideanSpace ℂ (Fin d)` when
`(RCLike.I : 𝕜) ≠ 0`. -/
theorem exists_complex_isometric_family {𝕜 : Type*} [RCLike 𝕜] (hI : (RCLike.I : 𝕜) ≠ 0)
    {n d : ℕ} (τ : Fin n → EuclideanSpace 𝕜 (Fin d)) :
    ∃ τ' : Fin n → EuclideanSpace ℂ (Fin d),
      (∀ j, ‖τ' j‖ = ‖τ j‖) ∧ ∀ j k, ‖inner ℂ (τ' j) (τ' k)‖ = ‖inner 𝕜 (τ j) (τ k)‖ := by
  let τ' : Fin n → EuclideanSpace ℂ (Fin d) :=
    fun j ↦ WithLp.toLp 2 fun a : Fin d ↦ complexRingEquiv hI (τ j a)
  refine ⟨τ', fun j ↦ ?_, fun j k ↦ ?_⟩
  · have hsq : ‖τ' j‖ ^ 2 = ‖τ j‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [τ', complexRingEquiv_norm hI]
    nlinarith [norm_nonneg (τ' j), norm_nonneg (τ j)]
  · rw [← complexRingEquiv_norm hI (inner 𝕜 (τ j) (τ k))]
    congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    rw [map_sum (complexRingEquiv hI)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul (complexRingEquiv hI)]
    change complexRingEquiv hI (τ k a) * star (complexRingEquiv hI (τ j a)) =
      complexRingEquiv hI (τ k a) * complexRingEquiv hI (star (τ j a))
    rw [complexRingEquiv_star hI]

private lemma pos_dim_and_one_lt_of_lt {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hdn : d < n)
    {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1) : 0 < d ∧ 1 < n := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hdn
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
    subst hd_eq
    have h0 := hτ ⟨0, hn_pos⟩
    have hzero : τ ⟨0, hn_pos⟩ = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero] at h0
    exact zero_ne_one h0
  exact ⟨hd_pos, by omega⟩

/-- For `gerzonBound d 𝕜 < n` with unit vectors in `𝕜^d`, `0 < d`. -/
theorem pos_dim_of_gerzon_lt {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hdn : gerzonBound d 𝕜 < n)
    {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1) : 0 < d := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hdn
  by_contra hd0
  have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
  subst hd_eq
  have h0 := hτ ⟨0, hn_pos⟩
  have hzero : τ ⟨0, hn_pos⟩ = 0 := Subsingleton.elim _ _
  rw [hzero, norm_zero] at h0
  exact zero_ne_one h0

/-- For all `d : ℕ`, `d ≤ gerzonBound d 𝕜`. -/
theorem dim_le_gerzonBound {𝕜 : Type*} [RCLike 𝕜] (d : ℕ) : d ≤ gerzonBound d 𝕜 := by
  rw [gerzonBound_def]
  split_ifs
  · exact Nat.le_self_pow two_ne_zero d
  · rcases d with _ | d
    · norm_num
    · have h2 : 2 * (d + 1) ≤ (d + 1) * (d + 1 + 1) := by nlinarith
      omega

end RCLikeReduction

section BukhCoxBound

private lemma bukh_cox_gram_setup {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hdn : d < n)
    {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1) :
    ∃ u : Fin n → EuclideanSpace 𝕜 (Fin (n - d)),
      (∑ j : Fin n, ‖u j‖ ^ 2 = ((n - d : ℕ) : ℝ)) ∧
      (∀ j : Fin n, ∑ k : Fin n, ‖inner 𝕜 (u j) (u k)‖ ^ 2 = ‖u j‖ ^ 2) ∧
      ((1 + maxOffDiag (fun j k ↦ ‖inner 𝕜 (τ j) (τ k)‖)) * ((n - d : ℕ) : ℝ) ≤
        maxOffDiag (fun j k ↦ ‖inner 𝕜 (τ j) (τ k)‖) *
          ∑ j : Fin n, ∑ k : Fin n, ‖inner 𝕜 (u j) (u k)‖) := by
  classical
  let q : ℕ := n - d
  let T : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin d) :=
    { toFun := fun a ↦ ∑ j : Fin n, a j • τ j
      map_add' := fun a b ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum,
          RingHom.id_apply] }
  have hrk : Module.finrank 𝕜 (LinearMap.range T) + Module.finrank 𝕜 (LinearMap.ker T) = n := by
    have h := LinearMap.finrank_range_add_finrank_ker T
    simpa [finrank_euclideanSpace_fin] using h
  have hr_le : Module.finrank 𝕜 (LinearMap.range T) ≤ d := by
    calc Module.finrank 𝕜 (LinearMap.range T)
        ≤ Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin d)) := Submodule.finrank_le _
      _ = d := finrank_euclideanSpace_fin
  have hker_ge : q ≤ Module.finrank 𝕜 (LinearMap.ker T) := by omega
  let b := stdOrthonormalBasis 𝕜 (LinearMap.ker T)
  let w : Fin q → EuclideanSpace 𝕜 (Fin n) := fun i ↦
    (b (Fin.castLE hker_ge i) : EuclideanSpace 𝕜 (Fin n))
  have hw_ortho : Orthonormal 𝕜 w := by
    have hb : Orthonormal 𝕜 fun r ↦ (b r : EuclideanSpace 𝕜 (Fin n)) :=
      b.orthonormal.comp_linearIsometry (LinearMap.ker T).subtypeₗᵢ
    exact hb.comp (Fin.castLE hker_ge) (Fin.castLE_injective hker_ge)
  have hw_ker : ∀ i : Fin q, ∑ j : Fin n, w i j • τ j = 0 := fun i ↦ by
    have hmem := (b (Fin.castLE hker_ge i)).2
    rw [LinearMap.mem_ker] at hmem
    exact hmem
  let u : Fin n → EuclideanSpace 𝕜 (Fin q) := fun j ↦ WithLp.toLp 2 fun i : Fin q ↦ w i j
  have hsum_p : ∑ j : Fin n, ‖u j‖ ^ 2 = (q : ℝ) := by
    simp only [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_comm]
    have hi : ∀ i : Fin q, ∑ j : Fin n, ‖w i j‖ ^ 2 = 1 := fun i ↦ by
      rw [← EuclideanSpace.norm_sq_eq, hw_ortho.1 i, one_pow]
    simp [u, hi]
  have hrow_sq : ∀ j : Fin n, ∑ k : Fin n, ‖inner 𝕜 (u j) (u k)‖ ^ 2 = ‖u j‖ ^ 2 := fun j ↦ by
    have hcomplex : ((∑ k : Fin n, ‖inner 𝕜 (u j) (u k)‖ ^ 2 : ℝ) : 𝕜) =
        ((‖u j‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.ofReal_sum]
      have hid : ∀ z : 𝕜, ((‖z‖ ^ 2 : ℝ) : 𝕜) = z * star z := fun z ↦ by
        push_cast; rw [← RCLike.mul_conj]; rfl
      simp_rw [hid]
      have hinner : ∀ a b : Fin n, inner 𝕜 (u a) (u b) =
          ∑ i : Fin q, star (w i a) * w i b := fun a b ↦ by
        simp only [PiLp.inner_apply, RCLike.inner_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by
          change w i b * star (w i a) = star (w i a) * w i b; ring
      simp_rw [hinner, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hswap : ∀ i : Fin q,
          (∑ k : Fin n, ∑ i' : Fin q, (star (w i j) * w i k) * (star (w i' k) * w i' j)) =
          ∑ i' : Fin q, (star (w i j) * w i' j) * ∑ k : Fin n, (star (w i' k) * w i k) :=
        fun i ↦ by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [Finset.sum_congr rfl fun i _ ↦ hswap i]
      have hdot : ∀ i i' : Fin q, (∑ k : Fin n, star (w i' k) * w i k) =
          if i' = i then (1 : 𝕜) else 0 := fun i i' ↦ by
        have h1 : (∑ k : Fin n, star (w i' k) * w i k) = inner 𝕜 (w i') (w i) := by
          simp only [PiLp.inner_apply, RCLike.inner_apply]
          exact Finset.sum_congr rfl fun k _ ↦ by
            change star (w i' k) * w i k = w i k * star (w i' k); ring
        rw [h1]
        by_cases h : i' = i
        · subst h; simp [hw_ortho.1 i']
        · simp [h, hw_ortho.2 h]
      simp_rw [hdot]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [EuclideanSpace.norm_sq_eq, RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast; rw [← RCLike.conj_mul]; rfl
    exact RCLike.ofReal_inj.mp hcomplex
  let c : ℝ := maxOffDiag (fun j k ↦ ‖inner 𝕜 (τ j) (τ k)‖)
  have hrel : ∀ j : Fin n, (1 + c) * ‖u j‖ ^ 2 ≤ c * ∑ k : Fin n, ‖inner 𝕜 (u j) (u k)‖ :=
    fun j ↦ by
      have hsum_zero : ∑ k : Fin n, inner 𝕜 (u j) (u k) • τ k = 0 := by
        have hinner : ∀ k : Fin n, inner 𝕜 (u j) (u k) =
            ∑ i : Fin q, star (w i j) * w i k := fun k ↦ by
          simp only [PiLp.inner_apply, RCLike.inner_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by
            change w i k * star (w i j) = star (w i j) * w i k; ring
        simp_rw [hinner, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp_rw [← smul_smul, ← Finset.smul_sum, hw_ker i, smul_zero]
      have hsplit : inner 𝕜 (u j) (u j) • τ j +
          ∑ k ∈ Finset.univ.erase j, inner 𝕜 (u j) (u k) • τ k = 0 := by
        rwa [← Finset.add_sum_erase Finset.univ (fun k ↦ inner 𝕜 (u j) (u k) • τ k)
          (Finset.mem_univ j)] at hsum_zero
      have heq : inner 𝕜 (u j) (u j) • τ j =
          - ∑ k ∈ Finset.univ.erase j, inner 𝕜 (u j) (u k) • τ k :=
        eq_neg_of_add_eq_zero_left hsplit
      have hidot := congrArg (inner 𝕜 (τ j)) heq
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K (u j),
        inner_self_eq_norm_sq_to_K (τ j), hτ j, inner_neg_right, inner_sum] at hidot
      simp only [one_pow, RCLike.ofReal_one, mul_one, inner_smul_right] at hidot
      have hnorm : ‖u j‖ ^ 2 =
          ‖- ∑ k ∈ Finset.univ.erase j, inner 𝕜 (u j) (u k) * inner 𝕜 (τ j) (τ k)‖ := by
        have hlhs : ‖((‖u j‖ : 𝕜) ^ 2)‖ = ‖u j‖ ^ 2 := by
          rw [norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
        rw [← hlhs, hidot]
      rw [norm_neg] at hnorm
      have hle : ‖u j‖ ^ 2 ≤ c * ∑ k ∈ Finset.univ.erase j, ‖inner 𝕜 (u j) (u k)‖ := by
        calc ‖u j‖ ^ 2
            = ‖∑ k ∈ Finset.univ.erase j, inner 𝕜 (u j) (u k) * inner 𝕜 (τ j) (τ k)‖ := hnorm
          _ ≤ ∑ k ∈ Finset.univ.erase j, ‖inner 𝕜 (u j) (u k) * inner 𝕜 (τ j) (τ k)‖ :=
              norm_sum_le _ _
          _ = ∑ k ∈ Finset.univ.erase j, ‖inner 𝕜 (u j) (u k)‖ * ‖inner 𝕜 (τ j) (τ k)‖ := by
              refine Finset.sum_congr rfl fun k _ ↦ norm_mul _ _
          _ ≤ ∑ k ∈ Finset.univ.erase j, ‖inner 𝕜 (u j) (u k)‖ * c := by
              refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
                (le_maxOffDiag (fun a b ↦ ‖inner 𝕜 (τ a) (τ b)‖)
                  (Finset.ne_of_mem_erase hk).symm)
                (norm_nonneg _)
          _ = c * ∑ k ∈ Finset.univ.erase j, ‖inner 𝕜 (u j) (u k)‖ := by
              rw [← Finset.sum_mul, mul_comm]
      have hsub : ‖u j‖ ^ 2 + ∑ k ∈ Finset.univ.erase j, ‖inner 𝕜 (u j) (u k)‖ =
          ∑ k : Fin n, ‖inner 𝕜 (u j) (u k)‖ := by
        have hjj : ‖inner 𝕜 (u j) (u j)‖ = ‖u j‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
            abs_of_nonneg (norm_nonneg _)]
        rw [← hjj, Finset.add_sum_erase Finset.univ (fun k ↦ ‖inner 𝕜 (u j) (u k)‖)
          (Finset.mem_univ j)]
      nlinarith [show 0 ≤ c by
        obtain ⟨_, hn_gt⟩ := pos_dim_and_one_lt_of_lt hdn hτ
        have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
        exact (norm_nonneg _).trans
          (le_maxOffDiag (fun a b ↦ ‖inner 𝕜 (τ a) (τ b)‖) h01)]
  refine ⟨u, hsum_p, hrow_sq, ?_⟩
  have hsum_rel : ∑ j : Fin n, (1 + c) * ‖u j‖ ^ 2 ≤
      ∑ j : Fin n, c * ∑ k : Fin n, ‖inner 𝕜 (u j) (u k)‖ :=
    Finset.sum_le_sum fun j _ ↦ hrel j
  rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_p] at hsum_rel
  exact hsum_rel

private lemma bukh_cox_sum_pow_two_le {𝕜 : Type*} [RCLike 𝕜] {n q : ℕ}
    (u : Fin n → EuclideanSpace 𝕜 (Fin q))
    (hrow : ∀ j : Fin n, ∑ k : Fin n, ‖inner 𝕜 (u j) (u k)‖ ^ 2 = ‖u j‖ ^ 2)
    (s : Finset (Fin n)) (hs : ∀ j ∈ s, 0 < ‖u j‖) :
    ∑ j ∈ s, ∑ k ∈ s, (‖u j‖ * ‖u k‖) *
        ‖inner 𝕜 (((‖u j‖⁻¹ : ℝ) : 𝕜) • u j) (((‖u k‖⁻¹ : ℝ) : 𝕜) • u k)‖ ^ 2 ≤
      (s.card : ℝ) := by
  have hterm : ∀ j ∈ s, ∀ k ∈ s,
      (‖u j‖ * ‖u k‖) *
        ‖inner 𝕜 (((‖u j‖⁻¹ : ℝ) : 𝕜) • u j) (((‖u k‖⁻¹ : ℝ) : 𝕜) • u k)‖ ^ 2 ≤
      ‖inner 𝕜 (u j) (u k)‖ ^ 2 * ((‖u j‖ ^ 2)⁻¹ + (‖u k‖ ^ 2)⁻¹) / 2 := fun j hj k hk ↦ by
    have hj0 : 0 < ‖u j‖ := hs j hj
    have hk0 : 0 < ‖u k‖ := hs k hk
    have hjj : 0 < ‖u j‖ ^ 2 := sq_pos_of_pos hj0
    have hkk : 0 < ‖u k‖ ^ 2 := sq_pos_of_pos hk0
    have hinner : ‖inner 𝕜 (((‖u j‖⁻¹ : ℝ) : 𝕜) • u j) (((‖u k‖⁻¹ : ℝ) : 𝕜) • u k)‖ =
        (‖u j‖ * ‖u k‖)⁻¹ * ‖inner 𝕜 (u j) (u k)‖ := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal, norm_mul, norm_mul,
        RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hj0),
        abs_of_pos (inv_pos.mpr hk0)]
      ring
    rw [hinner, mul_pow, inv_pow, mul_pow, ← mul_assoc]
    have hfrac : (‖u j‖ * ‖u k‖) * (‖u j‖ ^ 2 * ‖u k‖ ^ 2)⁻¹ = (‖u j‖ * ‖u k‖)⁻¹ := by
      field_simp [hj0.ne', hk0.ne']
    rw [hfrac]
    have ham : 2 * (‖u j‖ * ‖u k‖) ≤ ‖u j‖ ^ 2 + ‖u k‖ ^ 2 := by
      nlinarith [sq_nonneg (‖u j‖ - ‖u k‖)]
    have hinv : (‖u j‖ * ‖u k‖)⁻¹ ≤ ((‖u j‖ ^ 2)⁻¹ + (‖u k‖ ^ 2)⁻¹) / 2 := by
      rw [le_div_iff₀ (by norm_num), inv_mul_le_iff₀ (mul_pos hj0 hk0)]
      have hsum : (‖u j‖ ^ 2)⁻¹ + (‖u k‖ ^ 2)⁻¹ =
          (‖u j‖ ^ 2 + ‖u k‖ ^ 2) / (‖u j‖ ^ 2 * ‖u k‖ ^ 2) := by
        field_simp [hjj.ne', hkk.ne']; ring
      rw [hsum]
      calc (2 : ℝ) = (2 * (‖u j‖ * ‖u k‖)) * (‖u j‖ * ‖u k‖) / (‖u j‖ ^ 2 * ‖u k‖ ^ 2) := by
            field_simp [hj0.ne', hk0.ne']
        _ ≤ (‖u j‖ ^ 2 + ‖u k‖ ^ 2) * (‖u j‖ * ‖u k‖) / (‖u j‖ ^ 2 * ‖u k‖ ^ 2) := by
            gcongr
        _ = (‖u j‖ * ‖u k‖) * ((‖u j‖ ^ 2 + ‖u k‖ ^ 2) / (‖u j‖ ^ 2 * ‖u k‖ ^ 2)) := by ring
    exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _) |>.trans_eq (by ring)
  have hsum := Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ hterm j hj k hk
  have hsplit : (∑ j ∈ s, ∑ k ∈ s, ‖inner 𝕜 (u j) (u k)‖ ^ 2 *
        ((‖u j‖ ^ 2)⁻¹ + (‖u k‖ ^ 2)⁻¹) / 2) =
      (∑ j ∈ s, (‖u j‖ ^ 2)⁻¹ * ∑ k ∈ s, ‖inner 𝕜 (u j) (u k)‖ ^ 2) := by
    have hsym : ∀ j k : Fin n, ‖inner 𝕜 (u j) (u k)‖ ^ 2 = ‖inner 𝕜 (u k) (u j)‖ ^ 2 :=
      fun j k ↦ by rw [← inner_conj_symm (u k) (u j), RCLike.norm_conj]
    have h1 : (∑ j ∈ s, ∑ k ∈ s, ‖inner 𝕜 (u j) (u k)‖ ^ 2 * (‖u j‖ ^ 2)⁻¹) =
        ∑ j ∈ s, (‖u j‖ ^ 2)⁻¹ * ∑ k ∈ s, ‖inner 𝕜 (u j) (u k)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have h2 : (∑ j ∈ s, ∑ k ∈ s, ‖inner 𝕜 (u j) (u k)‖ ^ 2 * (‖u k‖ ^ 2)⁻¹) =
        ∑ j ∈ s, (‖u j‖ ^ 2)⁻¹ * ∑ k ∈ s, ‖inner 𝕜 (u j) (u k)‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hsym j k, mul_comm]
    simp_rw [mul_add, add_div, Finset.sum_add_distrib, ← Finset.sum_div, h1, h2]
    ring
  have hrow_le : ∑ j ∈ s, (‖u j‖ ^ 2)⁻¹ * ∑ k ∈ s, ‖inner 𝕜 (u j) (u k)‖ ^ 2 ≤ (s.card : ℝ) := by
    calc ∑ j ∈ s, (‖u j‖ ^ 2)⁻¹ * ∑ k ∈ s, ‖inner 𝕜 (u j) (u k)‖ ^ 2
        ≤ ∑ j ∈ s, (‖u j‖ ^ 2)⁻¹ * ∑ k : Fin n, ‖inner 𝕜 (u j) (u k)‖ ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun k ↦ sq_nonneg _)
            (inv_nonneg.mpr (sq_nonneg _))
      _ = ∑ j ∈ s, (‖u j‖ ^ 2)⁻¹ * ‖u j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [hrow j]
      _ = ∑ _j ∈ s, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j hj ↦ inv_mul_cancel₀ (sq_pos_of_pos (hs j hj)).ne'
      _ = (s.card : ℝ) := by simp
  exact hsum.trans (hsplit ▸ hrow_le)

private lemma weighted_second_welch_complex {n q : ℕ} (hq : 0 < q)
    (z : Fin n → EuclideanSpace ℂ (Fin q)) :
    2 * (∑ j : Fin n, ‖z j‖ ^ 4) ^ 2 ≤
      (q : ℝ) * ((q : ℝ) + 1) * ∑ j : Fin n, ∑ k : Fin n, ‖inner ℂ (z j) (z k)‖ ^ 4 := by
  let v : Fin n → Fin q × Fin q → ℂ := fun j p ↦ z j p.1 * z j p.2
  have hinner_eq : ∀ j k : Fin n, ‖inner ℂ (z j) (z k)‖ ^ 4 =
      ‖∑ p : Fin q × Fin q, star (v j p) * v k p‖ ^ 2 := fun j k ↦ by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ← norm_pow]
    congr 2
    have hjk : inner ℂ (z j) (z k) = ∑ a : Fin q, star (z j a) * z k a := by
      simp only [PiLp.inner_apply, RCLike.inner_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hjk, sq, Finset.sum_mul]
    simp only [Finset.mul_sum, Fintype.sum_prod_type, v, star_mul']
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hinner_eq]
  have hmul_conj : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z ↦ by
    rw [Complex.sq_norm]
    apply Complex.ext <;> simp [Complex.normSq_apply]; ring
  have hnorm_sum : ∀ {κ : Type} [Fintype κ] (f : κ → ℂ),
      ‖∑ a : κ, f a‖ ^ 2 = (∑ a : κ, ∑ b : κ, star (f a) * f b).re := fun f ↦ by
    rw [← Complex.ofReal_re (‖∑ a, f a‖ ^ 2), hmul_conj, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact congrArg Complex.re (Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ mul_comm _ _)
  have hcorr :
      (∑ j : Fin n, ∑ k : Fin n, ‖∑ p : Fin q × Fin q, star (v j p) * v k p‖ ^ 2) =
      ∑ p : Fin q × Fin q, ∑ r : Fin q × Fin q,
        ‖∑ j : Fin n, star (v j p) * v j r‖ ^ 2 := by
    have hL : (∑ j : Fin n, ∑ k : Fin n, ‖∑ p : Fin q × Fin q, star (v j p) * v k p‖ ^ 2) =
        (∑ j : Fin n, ∑ k : Fin n, ∑ p : Fin q × Fin q, ∑ r : Fin q × Fin q,
          v j p * star (v k p) * (star (v j r) * v k r)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hnorm_sum]
      refine congrArg Complex.re (Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_)
      rw [star_mul', star_star]
    have hR : (∑ p : Fin q × Fin q, ∑ r : Fin q × Fin q,
        ‖∑ j : Fin n, star (v j p) * v j r‖ ^ 2) =
        (∑ p : Fin q × Fin q, ∑ r : Fin q × Fin q, ∑ j : Fin n, ∑ k : Fin n,
          v j p * star (v j r) * (star (v k p) * v k r)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hnorm_sum]
      refine congrArg Complex.re (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [star_mul', star_star]
    rw [hL, hR]
    refine congrArg Complex.re ?_
    have s1 : ∀ j : Fin n, (∑ k : Fin n, ∑ p : Fin q × Fin q, ∑ r : Fin q × Fin q,
        v j p * star (v k p) * (star (v j r) * v k r)) =
        ∑ p : Fin q × Fin q, ∑ k : Fin n, ∑ r : Fin q × Fin q,
          v j p * star (v k p) * (star (v j r) * v k r) := fun _ ↦ Finset.sum_comm
    simp_rw [s1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have s2 : ∀ j : Fin n, (∑ k : Fin n, ∑ r : Fin q × Fin q,
        v j p * star (v k p) * (star (v j r) * v k r)) =
        ∑ r : Fin q × Fin q, ∑ k : Fin n,
          v j p * star (v k p) * (star (v j r) * v k r) := fun _ ↦ Finset.sum_comm
    simp_rw [s2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcorr]
  let w : Fin q → Fin q → ℝ := fun a b ↦ ∑ j : Fin n, ‖z j a‖ ^ 2 * ‖z j b‖ ^ 2
  have hrow : ∀ p : Fin q × Fin q,
      (if p.1 = p.2 then (1 : ℝ) else 2) * (w p.1 p.2) ^ 2 ≤
        ∑ r : Fin q × Fin q, ‖∑ j : Fin n, star (v j p) * v j r‖ ^ 2 := fun p ↦ by
    have hsub : ∀ r : Fin q × Fin q, (r = p ∨ r = p.swap) →
        (w p.1 p.2) ^ 2 ≤ ‖∑ j : Fin n, star (v j p) * v j r‖ ^ 2 := fun r hr ↦ by
      have hre := Complex.abs_re_le_norm (∑ j : Fin n, star (v j p) * v j r)
      have hnn : 0 ≤ w p.1 p.2 := Finset.sum_nonneg fun _ _ ↦ by positivity
      have hval : (∑ j : Fin n, star (v j p) * v j r).re = w p.1 p.2 := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmul : star (v j p) * v j r =
            ((‖z j p.1‖ ^ 2 : ℝ) : ℂ) * ((‖z j p.2‖ ^ 2 : ℝ) : ℂ) := by
          simp only [v, star_mul']
          rw [hmul_conj (z j p.1), hmul_conj (z j p.2)]
          rcases hr with rfl | rfl <;>
            simp only [Prod.fst_swap, Prod.snd_swap] <;> ring
        rw [hmul, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hval, abs_of_nonneg hnn] at hre
      nlinarith
    by_cases hp : p.1 = p.2
    · obtain ⟨a, b⟩ := p
      dsimp at hp ⊢
      subst hp
      simp only [↓reduceIte, one_mul]
      exact (hsub (a, a) (Or.inl rfl)).trans (Finset.single_le_sum
        (f := fun r : Fin q × Fin q ↦ ‖∑ j : Fin n, star (v j (a, a)) * v j r‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (a, a)))
    · simp only [hp, ↓reduceIte]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {p, p.swap})
        (f := fun r : Fin q × Fin q ↦ ‖∑ j : Fin n, star (v j p) * v j r‖ ^ 2)
        (fun _ _ _ ↦ sq_nonneg _)
      rw [Finset.sum_pair (fun h ↦ hp (congrArg Prod.fst h))] at hle
      linarith [hsub p (Or.inl rfl), hsub p.swap (Or.inr rfl)]
  have hsum_w : ∑ a : Fin q, ∑ b : Fin q, w a b = ∑ j : Fin n, ‖z j‖ ^ 4 := by
    dsimp [w]
    rw [Finset.sum_comm]
    have hsw : ∀ b : Fin q, (∑ a : Fin q, ∑ j : Fin n, ‖z j a‖ ^ 2 * ‖z j b‖ ^ 2) =
        ∑ j : Fin n, ∑ a : Fin q, ‖z j a‖ ^ 2 * ‖z j b‖ ^ 2 := fun _ ↦ Finset.sum_comm
    simp_rw [hsw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    have hsq : ‖z j‖ ^ 4 = (‖z j‖ ^ 2) ^ 2 := by ring
    rw [hsq, EuclideanSpace.norm_sq_eq, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [Finset.mul_sum]
  let S : ℝ := ∑ a : Fin q, ∑ b : Fin q, w a b
  let N : ℝ := (q : ℝ) * ((q : ℝ) + 1)
  let α : Fin q → Fin q → ℝ := fun a b ↦ if a = b then 1 else 2
  let β : Fin q → Fin q → ℝ := fun a b ↦ if a = b then 2 else 1
  have hnn : 0 ≤ ∑ a : Fin q, ∑ b : Fin q, α a b * (N * w a b - β a b * S) ^ 2 :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
      mul_nonneg (by by_cases h : a = b <;> simp [α, h]) (sq_nonneg _)
  have hexp : ∑ a : Fin q, ∑ b : Fin q, α a b * (N * w a b - β a b * S) ^ 2 =
      N ^ 2 * (∑ a : Fin q, ∑ b : Fin q, α a b * w a b ^ 2) - 4 * N * S ^ 2 +
        2 * S ^ 2 * (∑ a : Fin q, ∑ b : Fin q, β a b) := by
    have hpt : ∀ a b : Fin q, α a b * (N * w a b - β a b * S) ^ 2 =
        N ^ 2 * (α a b * w a b ^ 2) - 4 * N * S * w a b + 2 * S ^ 2 * β a b := fun a b ↦ by
      by_cases h : a = b <;> simp only [α, β, h, ↓reduceIte] <;> ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp [S]
    ring
  have hsumβ : ∑ a : Fin q, ∑ b : Fin q, β a b = N := by
    have hrowβ : ∀ a : Fin q, ∑ b : Fin q, β a b = (q : ℝ) + 1 := fun a ↦ by
      rw [← Finset.add_sum_erase Finset.univ (β a) (Finset.mem_univ a)]
      have haa : β a a = 2 := by simp [β]
      have hab : ∑ b ∈ Finset.univ.erase a, β a b = ((q - 1 : ℕ) : ℝ) := by
        calc ∑ b ∈ Finset.univ.erase a, β a b
            = ∑ _b ∈ Finset.univ.erase a, (1 : ℝ) :=
              Finset.sum_congr rfl fun b hb ↦ ite_eq_right_iff.mpr fun h ↦
                False.elim ((Finset.ne_of_mem_erase hb).symm h)
          _ = ((q - 1 : ℕ) : ℝ) := by simp
      rw [haa, hab, Nat.cast_sub hq, Nat.cast_one]
      ring
    simp_rw [hrowβ]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hexp, hsumβ] at hnn
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have h2S : 2 * S ^ 2 ≤ N * ∑ a : Fin q, ∑ b : Fin q, α a b * w a b ^ 2 := by nlinarith
  dsimp [S] at h2S
  rw [hsum_w] at h2S
  refine h2S.trans (mul_le_mul_of_nonneg_left ?_ hN_pos.le)
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hrow (a, b)

private lemma real_gegenbauer_four_eval {q : ℕ} (hq : 2 ≤ q) (t : ℝ) :
    (Polynomial.sphericalGegenbauerPoly ℝ q 4).eval t =
      (((q : ℝ) + 4) * ((q : ℝ) + 2) * t ^ 4 - 6 * ((q : ℝ) + 2) * t ^ 2 + 3) /
        (((q : ℝ) + 1) * ((q : ℝ) - 1)) := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have hqp1 : (q : ℝ) + 1 ≠ 0 := by linarith
  have hp2 : (Polynomial.sphericalGegenbauerPoly ℝ q 2).eval t =
      ((q : ℝ) * t ^ 2 - 1) / ((q : ℝ) - 1) := by
    rw [Polynomial.sphericalGegenbauerPoly_two]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, div_eq_mul_inv]
  have hp3 : (Polynomial.sphericalGegenbauerPoly ℝ q 3).eval t =
      (((q : ℝ) + 2) * t ^ 3 - 3 * t) / ((q : ℝ) - 1) := by
    rw [Polynomial.sphericalGegenbauerPoly_add_two ℝ q 1]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.sphericalGegenbauerPoly_one, hp2, Nat.cast_one]
    rw [show (1 : ℝ) + (q : ℝ) - 1 = (q : ℝ) by ring]
    field_simp [hq1, hq0]
    ring
  rw [Polynomial.sphericalGegenbauerPoly_add_two ℝ q 2]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    hp3, hp2, Nat.cast_ofNat]
  rw [show (2 : ℝ) + (q : ℝ) - 1 = (q : ℝ) + 1 by ring]
  field_simp [hq1, hqp1]
  ring

private lemma real_t_pow_four_ge_gegenbauer_sum {n q : ℕ} (hq : 2 ≤ q)
    (s : Finset (Fin n)) (a : Fin n → ℝ) (v : Fin n → EuclideanSpace ℝ (Fin q))
    (hv : ∀ j ∈ s, ‖v j‖ = 1) :
    3 / ((q : ℝ) * ((q : ℝ) + 2)) * (∑ j ∈ s, a j) ^ 2 ≤
      ∑ j ∈ s, ∑ k ∈ s, (a j * a k) * ‖inner ℝ (v j) (v k)‖ ^ 4 := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1_nn : 0 ≤ (q : ℝ) - 1 := by linarith
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin q)) := by
    simpa [finrank_euclideanSpace_fin] using hq
  have hP4 := InnerProductSpace.sum_sphericalGegenbauerPoly_nonneg
    (E := EuclideanSpace ℝ (Fin q)) hdim 4 s a v hv
  have hP2 := InnerProductSpace.sum_sphericalGegenbauerPoly_nonneg
    (E := EuclideanSpace ℝ (Fin q)) hdim 2 s a v hv
  simp only [finrank_euclideanSpace_fin] at hP4 hP2
  let A : ℝ := ((q : ℝ) + 1) * ((q : ℝ) - 1) / (((q : ℝ) + 4) * ((q : ℝ) + 2))
  let B : ℝ := 6 * ((q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) + 4))
  let C : ℝ := 3 / ((q : ℝ) * ((q : ℝ) + 2))
  have hA : 0 ≤ A := by
    dsimp [A]
    exact div_nonneg (mul_nonneg (by linarith) hq1_nn) (by positivity)
  have hB : 0 ≤ B := by
    dsimp [B]
    exact div_nonneg (mul_nonneg (by norm_num) hq1_nn) (by positivity)
  have hid : ∀ t : ℝ, t ^ 4 =
      A * (Polynomial.sphericalGegenbauerPoly ℝ q 4).eval t +
      B * (Polynomial.sphericalGegenbauerPoly ℝ q 2).eval t + C := fun t ↦ by
    rw [real_gegenbauer_four_eval hq, Polynomial.sphericalGegenbauerPoly_two]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    dsimp [A, B, C]
    field_simp [show (q : ℝ) - 1 ≠ 0 by linarith, show (q : ℝ) ≠ 0 by linarith,
      show (q : ℝ) + 4 ≠ 0 by linarith, show (q : ℝ) + 2 ≠ 0 by linarith,
      show (q : ℝ) + 1 ≠ 0 by linarith]
    ring
  have hge : 0 ≤ A * (∑ j ∈ s, ∑ k ∈ s, a j * a k *
        (Polynomial.sphericalGegenbauerPoly ℝ q 4).eval (inner ℝ (v j) (v k))) +
      B * (∑ j ∈ s, ∑ k ∈ s, a j * a k *
        (Polynomial.sphericalGegenbauerPoly ℝ q 2).eval (inner ℝ (v j) (v k))) :=
    add_nonneg (mul_nonneg hA hP4) (mul_nonneg hB hP2)
  have hrhs : (∑ j ∈ s, ∑ k ∈ s, (a j * a k) * ‖inner ℝ (v j) (v k)‖ ^ 4) =
      A * (∑ j ∈ s, ∑ k ∈ s, a j * a k *
        (Polynomial.sphericalGegenbauerPoly ℝ q 4).eval (inner ℝ (v j) (v k))) +
      B * (∑ j ∈ s, ∑ k ∈ s, a j * a k *
        (Polynomial.sphericalGegenbauerPoly ℝ q 2).eval (inner ℝ (v j) (v k))) +
      C * (∑ j ∈ s, a j) ^ 2 := by
    have hnorm4 : ∀ t : ℝ, ‖t‖ ^ 4 = t ^ 4 := fun t ↦ by
      rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    have hpt : ∀ j k : Fin n, (a j * a k) * ‖inner ℝ (v j) (v k)‖ ^ 4 =
        A * (a j * a k * (Polynomial.sphericalGegenbauerPoly ℝ q 4).eval (inner ℝ (v j) (v k))) +
        B * (a j * a k * (Polynomial.sphericalGegenbauerPoly ℝ q 2).eval (inner ℝ (v j) (v k))) +
        C * (a j * a k) := fun j k ↦ by
      rw [hnorm4, hid]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
  linarith

private lemma bukh_cox_poly_ineq_nonneg {t t0 : ℝ} (ht0_nn : 0 ≤ t) (ht1 : t ≤ 1)
    (ht0 : 0 < t0) :
    2 * t0 * (1 + t0) ^ 2 * t ≤
      (1 + 2 * t0) * t0 ^ 2 + (1 + 2 * t0 + 3 * t0 ^ 2) * t ^ 2 - t ^ 4 := by
  have hpoly : 0 ≤ (1 - t) * (t + 1 + 2 * t0) * (t - t0) ^ 2 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (by linarith)) (sq_nonneg _)
  linarith

private lemma bukh_cox_sum_u_le {𝕜 : Type*} [RCLike 𝕜] {n q : ℕ} (hq2 : 2 ≤ q)
    (u : Fin n → EuclideanSpace 𝕜 (Fin q)) (hsum_p : ∑ j : Fin n, ‖u j‖ ^ 2 = (q : ℝ))
    (hrow_sq : ∀ j : Fin n, ∑ k : Fin n, ‖inner 𝕜 (u j) (u k)‖ ^ 2 = ‖u j‖ ^ 2)
    (hW2 : ∀ (s : Finset (Fin n)) (a : Fin n → ℝ), (∀ j ∈ s, 0 ≤ a j) →
      ∀ (v : Fin n → EuclideanSpace 𝕜 (Fin q)), (∀ j ∈ s, ‖v j‖ = 1) →
      ((if Module.finrank ℝ 𝕜 = 2 then (2 : ℝ) / ((q : ℝ) * ((q : ℝ) + 1))
        else (3 : ℝ) / ((q : ℝ) * ((q : ℝ) + 2))) * (∑ j ∈ s, a j) ^ 2) ≤
      ∑ j ∈ s, ∑ k ∈ s, (a j * a k) * ‖inner 𝕜 (v j) (v k)‖ ^ 4)
    (hW2_ge : (if Module.finrank ℝ 𝕜 = 2 then (2 : ℝ) / ((q : ℝ) * ((q : ℝ) + 1))
        else (3 : ℝ) / ((q : ℝ) * ((q : ℝ) + 2))) ≤
      (1 + 2 * (Real.sqrt ((gerzonMultiplier 𝕜)⁻¹ + (q : ℝ)))⁻¹) *
        ((Real.sqrt ((gerzonMultiplier 𝕜)⁻¹ + (q : ℝ)))⁻¹) ^ 2)
    (hAlg :
      let m := gerzonMultiplier 𝕜
      let Z := (gerzonBound q 𝕜 : ℝ)
      let R := Real.sqrt (m⁻¹ + q)
      let t0 := R⁻¹
      let W2 := if Module.finrank ℝ 𝕜 = 2 then (2 : ℝ) / ((q : ℝ) * ((q : ℝ) + 1))
        else (3 : ℝ) / ((q : ℝ) * ((q : ℝ) + 2))
      (((1 + 2 * t0) * t0 ^ 2 - W2) * (q : ℝ) + (1 + 2 * t0 + 3 * t0 ^ 2)) /
        (2 * t0 * (1 + t0) ^ 2) =
      (q : ℝ) / Z * (1 + m * ((q : ℝ) - 1) * R)) :
    ∑ j : Fin n, ∑ k : Fin n, ‖inner 𝕜 (u j) (u k)‖ ≤
      (n : ℝ) * ((q : ℝ) / (gerzonBound q 𝕜 : ℝ) *
        (1 + gerzonMultiplier 𝕜 * ((q : ℝ) - 1) * Real.sqrt ((gerzonMultiplier 𝕜)⁻¹ + q))) := by
  classical
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ u j ≠ 0
  have hs_pos : ∀ j ∈ s, 0 < ‖u j‖ := fun j hj ↦ norm_pos_iff.mpr (Finset.mem_filter.mp hj).2
  let v : Fin n → EuclideanSpace 𝕜 (Fin q) := fun j ↦ ((‖u j‖⁻¹ : ℝ) : 𝕜) • u j
  have hv_norm : ∀ j ∈ s, ‖v j‖ = 1 := fun j hj ↦ by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (hs_pos j hj)),
      inv_mul_cancel₀ (hs_pos j hj).ne']
  let a : Fin n → ℝ := fun j ↦ ‖u j‖
  have ha_nn : ∀ j ∈ s, 0 ≤ a j := fun j _ ↦ norm_nonneg _
  let R : ℝ := Real.sqrt ((gerzonMultiplier 𝕜)⁻¹ + (q : ℝ))
  have hm_pos : 0 < gerzonMultiplier 𝕜 := by
    rw [gerzonMultiplier_def]
    rcases (RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)) with h0 | h1
    · rw [finrank_rclike_eq_one h0]; norm_num
    · have hne : (RCLike.I : 𝕜) ≠ 0 := fun h ↦ by simp [h] at h1
      rw [finrank_rclike_eq_two hne]; norm_num
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (add_pos (inv_pos.mpr hm_pos) hq_pos)
  let t0 : ℝ := R⁻¹
  have ht0_pos : 0 < t0 := inv_pos.mpr hR_pos
  let c0 : ℝ := (1 + 2 * t0) * t0 ^ 2
  let c1 : ℝ := 2 * t0 * (1 + t0) ^ 2
  let c2 : ℝ := 1 + 2 * t0 + 3 * t0 ^ 2
  have hc1_pos : 0 < c1 := by dsimp [c1]; positivity
  have hsum_s : ∑ j : Fin n, ∑ k : Fin n, ‖inner 𝕜 (u j) (u k)‖ =
      ∑ j ∈ s, ∑ k ∈ s, a j * a k * ‖inner 𝕜 (v j) (v k)‖ := by
    have hzero : ∀ j k : Fin n, (j ∉ s ∨ k ∉ s) → ‖inner 𝕜 (u j) (u k)‖ = 0 := by
      rintro j k (hj | hk)
      · have hj0 : u j = 0 := by
          by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        simp [hj0]
      · have hk0 : u k = 0 := by
          by_contra hne; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
        simp [hk0]
    have h1 : ∑ j : Fin n, ∑ k : Fin n, ‖inner 𝕜 (u j) (u k)‖ =
        ∑ j ∈ s, ∑ k ∈ s, ‖inner 𝕜 (u j) (u k)‖ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j ∈ s)]
      have htail1 : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ s),
          ∑ k : Fin n, ‖inner 𝕜 (u j) (u k)‖ = 0 :=
        Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun k _ ↦
          hzero j k (Or.inl (Finset.mem_filter.mp hj).2)
      have hfilt : Finset.univ.filter (fun j : Fin n ↦ j ∈ s) = s := by ext j; simp
      rw [htail1, add_zero, hfilt]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ k ∈ s)]
      have htail2 : ∑ k ∈ Finset.univ.filter (fun k ↦ k ∉ s),
          ‖inner 𝕜 (u j) (u k)‖ = 0 :=
        Finset.sum_eq_zero fun k hk ↦ hzero j k (Or.inr (Finset.mem_filter.mp hk).2)
      rw [htail2, add_zero, hfilt]
    rw [h1]
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    have hj0 := hs_pos j hj
    have hk0 := hs_pos k hk
    dsimp [a, v]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal, norm_mul, norm_mul,
      RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hj0),
      abs_of_pos (inv_pos.mpr hk0)]
    field_simp [hj0.ne', hk0.ne']
  have hpoly_sum :
      c1 * (∑ j ∈ s, ∑ k ∈ s, a j * a k * ‖inner 𝕜 (v j) (v k)‖) ≤
      c0 * (∑ j ∈ s, a j) ^ 2 +
      c2 * (∑ j ∈ s, ∑ k ∈ s, a j * a k * ‖inner 𝕜 (v j) (v k)‖ ^ 2) -
      (∑ j ∈ s, ∑ k ∈ s, a j * a k * ‖inner 𝕜 (v j) (v k)‖ ^ 4) := by
    have hterm : ∀ j ∈ s, ∀ k ∈ s,
        c1 * (a j * a k * ‖inner 𝕜 (v j) (v k)‖) ≤
        c0 * (a j * a k) + c2 * (a j * a k * ‖inner 𝕜 (v j) (v k)‖ ^ 2) -
        (a j * a k * ‖inner 𝕜 (v j) (v k)‖ ^ 4) := fun j hj k hk ↦ by
      have ht_nn : 0 ≤ ‖inner 𝕜 (v j) (v k)‖ := norm_nonneg _
      have ht_le : ‖inner 𝕜 (v j) (v k)‖ ≤ 1 := by
        calc ‖inner 𝕜 (v j) (v k)‖
            ≤ ‖v j‖ * ‖v k‖ := norm_inner_le_norm _ _
          _ = 1 := by rw [hv_norm j hj, hv_norm k hk, mul_one]
      have hpi := bukh_cox_poly_ineq_nonneg ht_nn ht_le ht0_pos
      have hm := mul_le_mul_of_nonneg_left hpi (mul_nonneg (ha_nn j hj) (ha_nn k hk))
      dsimp only [c0, c1, c2]
      linarith
    have hsum := Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ hterm j hj k hk
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← sq] at hsum
    exact hsum
  have h4 := hW2 s a ha_nn v hv_norm
  have h2 := bukh_cox_sum_pow_two_le u hrow_sq s hs_pos
  have ha_sum_sq : (∑ j ∈ s, a j) ^ 2 ≤ (n : ℝ) * (q : ℝ) := by
    have hcs : (∑ j ∈ s, a j) ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, a j ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hsc : (s.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
    have hsum_as : ∑ j ∈ s, a j ^ 2 ≤ (q : ℝ) := by
      rw [← hsum_p]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun _ _ _ ↦ sq_nonneg _
    calc (∑ j ∈ s, a j) ^ 2
        ≤ (s.card : ℝ) * ∑ j ∈ s, a j ^ 2 := hcs
      _ ≤ (n : ℝ) * (q : ℝ) := mul_le_mul hsc hsum_as (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Nat.cast_nonneg n)
  have hsc : (s.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
  set W2 : ℝ := if Module.finrank ℝ 𝕜 = 2 then (2 : ℝ) / ((q : ℝ) * ((q : ℝ) + 1))
    else (3 : ℝ) / ((q : ℝ) * ((q : ℝ) + 2))
  have hdiff_nn : 0 ≤ c0 - W2 := sub_nonneg.mpr hW2_ge
  have hc2_nn : 0 ≤ c2 := by dsimp [c2]; positivity
  have hcomb_s : c1 * (∑ j ∈ s, ∑ k ∈ s, a j * a k * ‖inner 𝕜 (v j) (v k)‖) ≤
      (n : ℝ) * ((c0 - W2) * (q : ℝ) + c2) := by
    calc c1 * (∑ j ∈ s, ∑ k ∈ s, a j * a k * ‖inner 𝕜 (v j) (v k)‖)
        ≤ c0 * (∑ j ∈ s, a j) ^ 2 +
          c2 * (∑ j ∈ s, ∑ k ∈ s, a j * a k * ‖inner 𝕜 (v j) (v k)‖ ^ 2) -
          W2 * (∑ j ∈ s, a j) ^ 2 := by linarith
      _ = (c0 - W2) * (∑ j ∈ s, a j) ^ 2 +
          c2 * (∑ j ∈ s, ∑ k ∈ s, a j * a k * ‖inner 𝕜 (v j) (v k)‖ ^ 2) := by ring
      _ ≤ (c0 - W2) * ((n : ℝ) * (q : ℝ)) + c2 * (s.card : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left ha_sum_sq hdiff_nn)
            (mul_le_mul_of_nonneg_left h2 hc2_nn)
      _ ≤ (c0 - W2) * ((n : ℝ) * (q : ℝ)) + c2 * (n : ℝ) := by gcongr
      _ = (n : ℝ) * ((c0 - W2) * (q : ℝ) + c2) := by ring
  rw [hsum_s, ← hAlg, ← mul_div_assoc, le_div_iff₀ hc1_pos, mul_comm _ c1]
  exact hcomb_s

private lemma bukh_cox_core {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hdn : d < n)
    {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1)
    (hW2 : ∀ {q : ℕ}, 2 ≤ q → ∀ (s : Finset (Fin n)) (a : Fin n → ℝ),
      (∀ j ∈ s, 0 ≤ a j) → ∀ (v : Fin n → EuclideanSpace 𝕜 (Fin q)),
      (∀ j ∈ s, ‖v j‖ = 1) →
      ((if Module.finrank ℝ 𝕜 = 2 then (2 : ℝ) / ((q : ℝ) * ((q : ℝ) + 1))
        else (3 : ℝ) / ((q : ℝ) * ((q : ℝ) + 2))) * (∑ j ∈ s, a j) ^ 2) ≤
      ∑ j ∈ s, ∑ k ∈ s, (a j * a k) * ‖inner 𝕜 (v j) (v k)‖ ^ 4)
    (hW2_ge : ∀ q : ℕ, 2 ≤ q →
      let m := gerzonMultiplier 𝕜
      let t0 := (Real.sqrt (m⁻¹ + q))⁻¹
      (if Module.finrank ℝ 𝕜 = 2 then (2 : ℝ) / ((q : ℝ) * ((q : ℝ) + 1))
        else (3 : ℝ) / ((q : ℝ) * ((q : ℝ) + 2))) ≤ (1 + 2 * t0) * t0 ^ 2)
    (hAlg : ∀ q : ℕ, 2 ≤ q →
      let m := gerzonMultiplier 𝕜
      let Z := (gerzonBound q 𝕜 : ℝ)
      let R := Real.sqrt (m⁻¹ + q)
      let t0 := R⁻¹
      let W2 := if Module.finrank ℝ 𝕜 = 2 then (2 : ℝ) / ((q : ℝ) * ((q : ℝ) + 1))
        else (3 : ℝ) / ((q : ℝ) * ((q : ℝ) + 2))
      (((1 + 2 * t0) * t0 ^ 2 - W2) * (q : ℝ) + (1 + 2 * t0 + 3 * t0 ^ 2)) /
        (2 * t0 * (1 + t0) ^ 2) =
      (q : ℝ) / Z * (1 + m * ((q : ℝ) - 1) * R))
    (hDen_pos : ∀ q : ℕ, 1 ≤ q → q + 1 ≤ n →
      (gerzonBound q 𝕜 : ℝ) <
        (n : ℝ) * (1 + gerzonMultiplier 𝕜 * ((q : ℝ) - 1) *
          Real.sqrt ((gerzonMultiplier 𝕜)⁻¹ + q))) :
    let Z : ℝ := (gerzonBound (n - d) 𝕜 : ℝ)
    let m : ℝ := gerzonMultiplier 𝕜
    Z / ((n : ℝ) * (1 + m * ((n : ℝ) - (d : ℝ) - 1) *
        Real.sqrt (m⁻¹ + (n : ℝ) - (d : ℝ))) - Z) ≤
      maxOffDiag (fun j k ↦ ‖inner 𝕜 (τ j) (τ k)‖) := by
  classical
  obtain ⟨_, hn_gt⟩ := pos_dim_and_one_lt_of_lt hdn hτ
  obtain ⟨u, hsum_p, hrow_sq, hrel⟩ := bukh_cox_gram_setup hdn hτ
  set c : ℝ := maxOffDiag (fun j k ↦ ‖inner 𝕜 (τ j) (τ k)‖)
  have hq_cast : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := by
    rw [Nat.cast_sub (Nat.le_of_lt hdn)]
  have hc_nn : 0 ≤ c := by
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    exact (norm_nonneg _).trans (le_maxOffDiag (fun j k ↦ ‖inner 𝕜 (τ j) (τ k)‖) h01)
  rcases eq_or_lt_of_le (by omega : 1 ≤ n - d) with hq1 | hq2
  · have hq1_r : ((n - d : ℕ) : ℝ) = 1 := by exact_mod_cast hq1.symm
    have hZ1 : (gerzonBound (n - d) 𝕜 : ℝ) = 1 := by
      rw [← hq1, gerzonBound_def]; split_ifs <;> norm_num
    have hsum_le : ∑ j : Fin n, ∑ k : Fin n, ‖inner 𝕜 (u j) (u k)‖ ≤ (n : ℝ) := by
      have h1 : ∀ j k : Fin n, ‖inner 𝕜 (u j) (u k)‖ = ‖u j‖ * ‖u k‖ := fun j k ↦ by
        let e : Fin (n - d) ≃ Fin 1 := Equiv.cast (by rw [← hq1])
        have hin : inner 𝕜 (u j) (u k) = star (u j (e.symm 0)) * u k (e.symm 0) := by
          simp only [PiLp.inner_apply, RCLike.inner_apply]
          rw [← e.symm.sum_comp]; simp [mul_comm]
        have hnj : ‖u j‖ = ‖u j (e.symm 0)‖ := by
          have hsq : ‖u j‖ ^ 2 = ‖u j (e.symm 0)‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, ← e.symm.sum_comp]; simp
          nlinarith [norm_nonneg (u j), norm_nonneg (u j (e.symm 0))]
        have hnk : ‖u k‖ = ‖u k (e.symm 0)‖ := by
          have hsq : ‖u k‖ ^ 2 = ‖u k (e.symm 0)‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, ← e.symm.sum_comp]; simp
          nlinarith [norm_nonneg (u k), norm_nonneg (u k (e.symm 0))]
        rw [hin, norm_mul, norm_star, hnj, hnk]
      simp_rw [h1]
      have hsq : (∑ j : Fin n, ∑ k : Fin n, ‖u j‖ * ‖u k‖) = (∑ j : Fin n, ‖u j‖) ^ 2 := by
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
      rw [hsq]
      calc (∑ j : Fin n, ‖u j‖) ^ 2
          ≤ (Finset.univ : Finset (Fin n)).card * ∑ j : Fin n, ‖u j‖ ^ 2 :=
              sq_sum_le_card_mul_sum_sq
        _ = (n : ℝ) * ((n - d : ℕ) : ℝ) := by rw [Finset.card_univ, Fintype.card_fin, hsum_p]
        _ = (n : ℝ) := by rw [hq1_r, mul_one]
    have hrel1 : 1 + c ≤ c * (n : ℝ) := by
      rw [hq1_r, mul_one] at hrel
      exact hrel.trans (mul_le_mul_of_nonneg_left hsum_le hc_nn)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (1 : ℝ) < n := by exact_mod_cast hn_gt
      linarith
    have hden_eq : (n : ℝ) * (1 + gerzonMultiplier 𝕜 * ((n : ℝ) - (d : ℝ) - 1) *
        Real.sqrt ((gerzonMultiplier 𝕜)⁻¹ + (n : ℝ) - (d : ℝ))) -
        (gerzonBound (n - d) 𝕜 : ℝ) = (n : ℝ) - 1 := by
      rw [← hq_cast, hq1_r, hZ1]; ring
    dsimp only
    rw [hZ1] at hden_eq ⊢
    rw [hden_eq, div_le_iff₀ hn1_pos]
    linarith
  · have hsum_ub := bukh_cox_sum_u_le hq2 u hsum_p hrow_sq
      (fun s a ha v hv ↦ hW2 hq2 s a ha v hv) (hW2_ge (n - d) hq2) (hAlg (n - d) hq2)
    have hq_pos : (0 : ℝ) < ((n - d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - d)
    have hZ_pos : (0 : ℝ) < (gerzonBound (n - d) 𝕜 : ℝ) := by
      have := dim_le_gerzonBound (𝕜 := 𝕜) (n - d)
      exact_mod_cast (by omega : 0 < gerzonBound (n - d) 𝕜)
    have hrel_q : (1 + c) * ((n - d : ℕ) : ℝ) ≤
        c * ((n : ℝ) * (((n - d : ℕ) : ℝ) / (gerzonBound (n - d) 𝕜 : ℝ) *
          (1 + gerzonMultiplier 𝕜 * (((n - d : ℕ) : ℝ) - 1) *
            Real.sqrt ((gerzonMultiplier 𝕜)⁻¹ + ((n - d : ℕ) : ℝ))))) :=
      hrel.trans (mul_le_mul_of_nonneg_left hsum_ub hc_nn)
    have hmul_Z : (1 + c) * (gerzonBound (n - d) 𝕜 : ℝ) ≤
        c * ((n : ℝ) * (1 + gerzonMultiplier 𝕜 * (((n - d : ℕ) : ℝ) - 1) *
          Real.sqrt ((gerzonMultiplier 𝕜)⁻¹ + ((n - d : ℕ) : ℝ)))) := by
      have hq_ne : ((n - d : ℕ) : ℝ) ≠ 0 := hq_pos.ne'
      have hZ_ne : (gerzonBound (n - d) 𝕜 : ℝ) ≠ 0 := hZ_pos.ne'
      have hrew : ((n - d : ℕ) : ℝ) * ((1 + c) * (gerzonBound (n - d) 𝕜 : ℝ)) ≤
          ((n - d : ℕ) : ℝ) * (c * ((n : ℝ) * (1 + gerzonMultiplier 𝕜 *
            (((n - d : ℕ) : ℝ) - 1) *
              Real.sqrt ((gerzonMultiplier 𝕜)⁻¹ + ((n - d : ℕ) : ℝ))))) := by
        have hid : c * ((n : ℝ) * (((n - d : ℕ) : ℝ) / (gerzonBound (n - d) 𝕜 : ℝ) *
            (1 + gerzonMultiplier 𝕜 * (((n - d : ℕ) : ℝ) - 1) *
              Real.sqrt ((gerzonMultiplier 𝕜)⁻¹ + ((n - d : ℕ) : ℝ))))) *
            (gerzonBound (n - d) 𝕜 : ℝ) =
            ((n - d : ℕ) : ℝ) * (c * ((n : ℝ) * (1 + gerzonMultiplier 𝕜 *
              (((n - d : ℕ) : ℝ) - 1) *
                Real.sqrt ((gerzonMultiplier 𝕜)⁻¹ + ((n - d : ℕ) : ℝ))))) := by
          field_simp [hZ_ne]
        nlinarith [mul_le_mul_of_nonneg_right hrel_q hZ_pos.le]
      exact le_of_mul_le_mul_left hrew hq_pos
    have hden_pos := hDen_pos (n - d) (by omega) (by omega)
    dsimp only
    rw [← hq_cast, show (gerzonMultiplier 𝕜)⁻¹ + (n : ℝ) - (d : ℝ) =
      (gerzonMultiplier 𝕜)⁻¹ + ((n - d : ℕ) : ℝ) by rw [hq_cast]; ring]
    rw [div_le_iff₀ (sub_pos.mpr hden_pos)]
    linarith

private lemma bukh_cox_real {n d : ℕ} (hdn : d < n)
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1) :
    let Z : ℝ := (gerzonBound (n - d) ℝ : ℝ)
    let m : ℝ := gerzonMultiplier ℝ
    Z / ((n : ℝ) * (1 + m * ((n : ℝ) - (d : ℝ) - 1) *
        Real.sqrt (m⁻¹ + (n : ℝ) - (d : ℝ))) - Z) ≤
      maxOffDiag (fun j k ↦ ‖inner ℝ (τ j) (τ k)‖) := by
  refine bukh_cox_core hdn hτ ?_ ?_ ?_ ?_
  · intro q hq s a _ v hv
    simp only [Module.finrank_self, OfNat.one_ne_ofNat, ↓reduceIte]
    exact real_t_pow_four_ge_gegenbauer_sum hq s a v hv
  · intro q hq
    simp only [Module.finrank_self, OfNat.one_ne_ofNat, ↓reduceIte, gerzonMultiplier_real]
    have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hR2 : Real.sqrt ((1 / 2 : ℝ)⁻¹ + (q : ℝ)) ^ 2 = (q : ℝ) + 2 := by
      rw [Real.sq_sqrt (by positivity)]; ring
    have hR_pos : 0 < Real.sqrt ((1 / 2 : ℝ)⁻¹ + (q : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hR_le : Real.sqrt ((1 / 2 : ℝ)⁻¹ + (q : ℝ)) ≤ q := by
      conv_rhs => rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ q)]
      apply Real.sqrt_le_sqrt
      have : (2 : ℝ) + (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      linarith [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
    have hnum : (3 : ℝ) / (q : ℝ) ≤ 1 + 2 * (Real.sqrt ((1 / 2 : ℝ)⁻¹ + (q : ℝ)))⁻¹ := by
      have h1 : (2 : ℝ) / q ≤ 2 * (Real.sqrt ((1 / 2 : ℝ)⁻¹ + (q : ℝ)))⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by linarith) hR_pos).mpr hR_le) (by norm_num)
      have h2 : (3 : ℝ) / q ≤ 1 + 2 / q := by
        rw [← sub_nonneg]; field_simp; linarith
      linarith
    calc (if (1 : ℕ) = 2 then 2 / ((q : ℝ) * ((q : ℝ) + 1)) else 3 / ((q : ℝ) * ((q : ℝ) + 2)))
        = 3 / ((q : ℝ) * ((q : ℝ) + 2)) := by simp
      _ = (3 / (q : ℝ)) / ((q : ℝ) + 2) := (div_div _ _ _).symm
      _ ≤ (1 + 2 * (Real.sqrt ((1 / 2 : ℝ)⁻¹ + (q : ℝ)))⁻¹) / ((q : ℝ) + 2) :=
          div_le_div_of_nonneg_right hnum (by linarith)
      _ = (1 + 2 * (Real.sqrt ((1 / 2 : ℝ)⁻¹ + (q : ℝ)))⁻¹) *
            ((Real.sqrt ((1 / 2 : ℝ)⁻¹ + (q : ℝ)))⁻¹) ^ 2 := by
          rw [inv_pow, hR2, div_eq_mul_inv]
  · intro q hq
    simp only [Module.finrank_self, OfNat.one_ne_ofNat, ↓reduceIte, gerzonMultiplier_real,
      gerzonBound_real]
    have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
    set R := Real.sqrt ((1 / 2 : ℝ)⁻¹ + (q : ℝ))
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hR2 : R ^ 2 = (q : ℝ) + 2 := by
      rw [Real.sq_sqrt (by positivity)]; ring
    have hq_eq : (q : ℝ) = R ^ 2 - 2 := by linarith
    have hZ_cast : ((q * (q + 1) / 2 : ℕ) : ℝ) = (q : ℝ) * ((q : ℝ) + 1) / 2 := by
      have hdvd : 2 ∣ q * (q + 1) := by
        rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
      rw [Nat.cast_div hdvd (by norm_num)]
      push_cast; ring
    rw [hZ_cast]
    have hq0 : (q : ℝ) ≠ 0 := by linarith
    have hqp1 : (q : ℝ) + 1 ≠ 0 := by linarith
    have hqp2 : (q : ℝ) + 2 ≠ 0 := by linarith
    have hRp1 : R + 1 ≠ 0 := by linarith
    rw [show (R⁻¹ : ℝ) = 1 / R by rw [one_div]]
    field_simp [hq0, hqp1, hqp2, hR_pos.ne', hRp1]
    rw [hq_eq]
    ring
  · intro q hq1 hqn
    rw [gerzonBound_real, gerzonMultiplier_real]
    have hZ_cast : ((q * (q + 1) / 2 : ℕ) : ℝ) = (q : ℝ) * ((q : ℝ) + 1) / 2 := by
      have hdvd : 2 ∣ q * (q + 1) := by
        rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
      rw [Nat.cast_div hdvd (by norm_num)]
      push_cast; ring
    rw [hZ_cast]
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hnR : (q : ℝ) + 1 ≤ n := by exact_mod_cast hqn
    rcases eq_or_lt_of_le hq1 with h1 | h2
    · subst h1; norm_num; linarith
    · have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast h2
      have hR_ge : 2 ≤ Real.sqrt ((1 / 2 : ℝ)⁻¹ + (q : ℝ)) := by
        conv_lhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        apply Real.sqrt_le_sqrt
        linarith [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
      have hmult : (q : ℝ) ≤ 1 + 1 / 2 * ((q : ℝ) - 1) *
          Real.sqrt ((1 / 2 : ℝ)⁻¹ + (q : ℝ)) := by nlinarith
      have hZ_le : (q : ℝ) * ((q : ℝ) + 1) / 2 < ((q : ℝ) + 1) * (q : ℝ) := by nlinarith
      calc (q : ℝ) * ((q : ℝ) + 1) / 2
          < ((q : ℝ) + 1) * (q : ℝ) := hZ_le
        _ ≤ (n : ℝ) * (1 + 1 / 2 * ((q : ℝ) - 1) *
              Real.sqrt ((1 / 2 : ℝ)⁻¹ + (q : ℝ))) := by gcongr

private lemma bukh_cox_complex {n d : ℕ} (hdn : d < n)
    {τ : Fin n → EuclideanSpace ℂ (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1) :
    let Z : ℝ := (gerzonBound (n - d) ℂ : ℝ)
    let m : ℝ := gerzonMultiplier ℂ
    Z / ((n : ℝ) * (1 + m * ((n : ℝ) - (d : ℝ) - 1) *
        Real.sqrt (m⁻¹ + (n : ℝ) - (d : ℝ))) - Z) ≤
      maxOffDiag (fun j k ↦ ‖inner ℂ (τ j) (τ k)‖) := by
  refine bukh_cox_core hdn hτ ?_ ?_ ?_ ?_
  · intro q hq s a ha v hv
    simp only [Complex.finrank_real_complex, ↓reduceIte]
    let z : Fin n → EuclideanSpace ℂ (Fin q) := fun j ↦
      if hj : j ∈ s then ((Real.sqrt (Real.sqrt (a j)) : ℝ) : ℂ) • v j else 0
    have hz4 : ∀ j : Fin n, ‖z j‖ ^ 4 = if j ∈ s then a j else 0 := fun j ↦ by
      by_cases hj : j ∈ s
      · simp only [z, hj, ↓reduceDIte, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), hv j hj, mul_one, ↓reduceIte]
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
          Real.sq_sqrt (ha j hj)]
      · simp [z, hj]
    have hinner4 : ∀ j k : Fin n, ‖inner ℂ (z j) (z k)‖ ^ 4 =
        if j ∈ s ∧ k ∈ s then (a j * a k) * ‖inner ℂ (v j) (v k)‖ ^ 4 else 0 := fun j k ↦ by
      by_cases hj : j ∈ s <;> by_cases hk : k ∈ s
      · simp only [z, hj, hk, and_self, ↓reduceDIte, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← mul_assoc, ↓reduceIte]
        have h4 : ∀ x : ℝ, 0 ≤ x → Real.sqrt (Real.sqrt x) ^ 4 = x := fun x hx ↦ by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
            Real.sq_sqrt hx]
        rw [h4 (a j) (ha j hj), h4 (a k) (ha k hk), mul_comm (a j) (a k)]
      · simp [z, hj, hk]
      · simp [z, hj, hk]
      · simp [z, hj, hk]
    have hW := weighted_second_welch_complex (by omega : 0 < q) z
    have hsum1 : ∑ j : Fin n, ‖z j‖ ^ 4 = ∑ j ∈ s, a j := by
      simp_rw [hz4, ← Finset.sum_filter]
      congr 1; ext j; simp
    have hsum2 : ∑ j : Fin n, ∑ k : Fin n, ‖inner ℂ (z j) (z k)‖ ^ 4 =
        ∑ j ∈ s, ∑ k ∈ s, (a j * a k) * ‖inner ℂ (v j) (v k)‖ ^ 4 := by
      simp_rw [hinner4]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j ∈ s)]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ s), ∑ k : Fin n,
          (if j ∈ s ∧ k ∈ s then a j * a k * ‖inner ℂ (v j) (v k)‖ ^ 4 else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun k _ ↦ by
          simp [(Finset.mem_filter.mp hj).2]
      rw [h0, add_zero]
      have hfilt : Finset.univ.filter (fun j : Fin n ↦ j ∈ s) = s := by ext j; simp
      rw [hfilt]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ k ∈ s)]
      have h0k : ∑ k ∈ Finset.univ.filter (fun k ↦ k ∉ s),
          (if j ∈ s ∧ k ∈ s then a j * a k * ‖inner ℂ (v j) (v k)‖ ^ 4 else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
      rw [h0k, add_zero, hfilt]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [hj, hk]
    have hq_pos : (0 : ℝ) < (q : ℝ) * ((q : ℝ) + 1) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀' hq_pos, ← hsum1, ← hsum2]
    exact hW.trans_eq (by ring)
  · intro q hq
    simp only [Complex.finrank_real_complex, ↓reduceIte, gerzonMultiplier_complex]
    have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hR2 : Real.sqrt ((1 : ℝ)⁻¹ + (q : ℝ)) ^ 2 = (q : ℝ) + 1 := by
      rw [Real.sq_sqrt (by positivity)]; ring
    have hnum : (2 : ℝ) / (q : ℝ) ≤ 1 + 2 * (Real.sqrt ((1 : ℝ)⁻¹ + (q : ℝ)))⁻¹ := by
      have h1 : (2 : ℝ) / q ≤ 1 := by rw [div_le_one (by linarith)]; exact hqR
      have h2 : 0 ≤ 2 * (Real.sqrt ((1 : ℝ)⁻¹ + (q : ℝ)))⁻¹ := by positivity
      linarith
    calc 2 / ((q : ℝ) * ((q : ℝ) + 1))
        = (2 / (q : ℝ)) / ((q : ℝ) + 1) := (div_div _ _ _).symm
      _ ≤ (1 + 2 * (Real.sqrt ((1 : ℝ)⁻¹ + (q : ℝ)))⁻¹) / ((q : ℝ) + 1) :=
          div_le_div_of_nonneg_right hnum (by linarith)
      _ = (1 + 2 * (Real.sqrt ((1 : ℝ)⁻¹ + (q : ℝ)))⁻¹) *
            ((Real.sqrt ((1 : ℝ)⁻¹ + (q : ℝ)))⁻¹) ^ 2 := by
          rw [inv_pow, hR2, div_eq_mul_inv]
  · intro q hq
    simp only [Complex.finrank_real_complex, ↓reduceIte, gerzonMultiplier_complex,
      gerzonBound_complex]
    have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
    set R := Real.sqrt ((1 : ℝ)⁻¹ + (q : ℝ))
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hR2 : R ^ 2 = (q : ℝ) + 1 := by
      rw [Real.sq_sqrt (by positivity)]; ring
    have hq_eq : (q : ℝ) = R ^ 2 - 1 := by linarith
    push_cast
    have hq0 : (q : ℝ) ≠ 0 := by linarith
    have hqp1 : (q : ℝ) + 1 ≠ 0 := by linarith
    have hRp1 : R + 1 ≠ 0 := by linarith
    rw [show (R⁻¹ : ℝ) = 1 / R by rw [one_div]]
    field_simp [hq0, hqp1, hR_pos.ne', hRp1]
    rw [hq_eq]
    ring
  · intro q hq1 hqn
    rw [gerzonBound_complex, gerzonMultiplier_complex]
    push_cast
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hnR : (q : ℝ) + 1 ≤ n := by exact_mod_cast hqn
    rcases eq_or_lt_of_le hq1 with h1 | h2
    · subst h1; norm_num; linarith
    · have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast h2
      have hR_ge : 1 ≤ Real.sqrt ((1 : ℝ)⁻¹ + (q : ℝ)) := by
        conv_lhs => rw [← Real.sqrt_one]
        apply Real.sqrt_le_sqrt
        linarith [show (1 : ℝ)⁻¹ = 1 by norm_num]
      have hmult : (q : ℝ) ≤ 1 + 1 * ((q : ℝ) - 1) *
          Real.sqrt ((1 : ℝ)⁻¹ + (q : ℝ)) := by nlinarith
      calc (q : ℝ) ^ 2
          < ((q : ℝ) + 1) * (q : ℝ) := by nlinarith
        _ ≤ (n : ℝ) * (1 + 1 * ((q : ℝ) - 1) *
              Real.sqrt ((1 : ℝ)⁻¹ + (q : ℝ))) := by gcongr

/-- **Bukh–Cox bound**: for `n > d` and unit vectors `τ₁, …, τₙ ∈ 𝕜^d` (`𝕜 = ℝ` or `ℂ`),
`max_{j ≠ k} ‖⟪τ_j, τ_k⟫‖ ≥ 𝓩(n - d, 𝕜) / (n*(1 + m*(n - d - 1)*√(m⁻¹ + n - d)) - 𝓩(n - d, 𝕜))`,
where `m = dim_ℝ(𝕜) / 2`. -/
theorem bukh_cox_bound {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hdn : d < n)
    {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1) :
    (gerzonBound (n - d) 𝕜 : ℝ) /
        ((n : ℝ) * (1 + gerzonMultiplier 𝕜 * ((n : ℝ) - (d : ℝ) - 1) *
          Real.sqrt ((gerzonMultiplier 𝕜)⁻¹ + (n : ℝ) - (d : ℝ))) -
          (gerzonBound (n - d) 𝕜 : ℝ)) ≤
      maxOffDiag (fun j k ↦ ‖inner 𝕜 (τ j) (τ k)‖) := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h0 | h1
  · obtain ⟨hZ, hm⟩ := gerzon_eq_real_of_I_eq_zero h0 (n - d)
    obtain ⟨τ', hτ', hinner⟩ := exists_real_isometric_family h0 τ
    have hb := bukh_cox_real hdn (τ := τ') (fun j ↦ (hτ' j).trans (hτ j))
    dsimp only at hb
    rw [hZ, hm]
    refine hb.trans_eq (congrArg maxOffDiag (funext fun j ↦ funext fun k ↦ hinner j k))
  · have hne : (RCLike.I : 𝕜) ≠ 0 := fun h ↦ by simp [h] at h1
    obtain ⟨hZ, hm⟩ := gerzon_eq_complex_of_I_ne_zero hne (n - d)
    obtain ⟨τ', hτ', hinner⟩ := exists_complex_isometric_family hne τ
    have hb := bukh_cox_complex hdn (τ := τ') (fun j ↦ (hτ' j).trans (hτ j))
    dsimp only at hb
    rw [hZ, hm]
    refine hb.trans_eq (congrArg maxOffDiag (funext fun j ↦ funext fun k ↦ hinner j k))

end BukhCoxBound

end Papers.arxiv_2209_06763

