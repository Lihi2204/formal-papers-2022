module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger,
"Skew Dyck paths without up--down--left", arXiv:2203.10516 (v1),
https://arxiv.org/abs/2203.10516. Original paper copyright (c) 2022 Helmut Prodinger,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md.
-/

public import Papers.arxiv_2203_10516.Defs
public import Papers.arxiv_2203_10516.AlgebraicCurve
public import Mathlib.Basic.Complex.Basic

/-!
# Kernel Method and Level Generating Functions for Skew Dyck Paths Avoiding Up--Down--Left

Section 2 kernel-method enumeration of skew Dyck paths avoiding contiguous `up--down--left`
(`up--down--red`) subwords (`arXiv:2203.10516v1`), connecting the combinatorial 4-layer path counts
and geometric 2D lattice walks of `Defs.lean` to the algebraic kernel roots, OEIS A128729 cubic
generating function, and fourth-order polynomial recurrence of `AlgebraicCurve.lean`.

## Main declarations

* **Level-`n` layer and total generating functions**: `Papers.arxiv_2203_10516.avoidLayerGF`,
  `Papers.arxiv_2203_10516.avoidLevelGF`, `Papers.arxiv_2203_10516.avoidGeomLevelGF`,
  `avoidGeomLevelGF_eq_avoidLevelGF`, `avoidLevelGF_eq_sum_layers`,
  `Papers.arxiv_2203_10516.avoidLayerGF_zero_f`, `Papers.arxiv_2203_10516.avoidLayerGF_succ_f`,
  `avoidLayerGF_g`, `avoidLayerGF_h`, `avoidLayerGF_k`.
* **Bivariate generating functions and uncancelled linear system**: `avoidBivarGF`,
  `avoidTotalBivarGF`, `avoidTotalBivarGF_eq_sum_layers`,
  `Papers.arxiv_2203_10516.avoidBivarGF_f_eq`, `Papers.arxiv_2203_10516.avoidBivarGF_g_eq`,
  `Papers.arxiv_2203_10516.avoidBivarGF_h_eq`, `Papers.arxiv_2203_10516.avoidBivarGF_k_eq`,
  `avoidKernelDenom`, `avoidNumerF`, `avoidNumerG`,
  `Papers.arxiv_2203_10516.avoidNumerH`, `Papers.arxiv_2203_10516.avoidNumerK`, and
  `Papers.arxiv_2203_10516.avoidKernelDenom_mul_avoidBivarGF_*`.
* **Kernel cancellation, boundary series, and level-`k` generating function**:
  `kernelRootU1_ne_zero`, `kernelRootU1_sub_X_ne_zero`,
  `avoidBivarGF_*_laurent_cancelled`, `avoidLayerGF_zero_*_laurent`,
  `Papers.arxiv_2203_10516.one_add_avoidLayerGF_zero_sum_eq_mid`,
  `Papers.arxiv_2203_10516.one_add_avoidLayerGF_zero_sum_eq`,
  `Papers.arxiv_2203_10516.avoidLevelGF_zero_eq_skewAvoidEvenSeries`,
  `avoidTotalBivarGF_laurent_cancelled`, `avoidTotalBivarGF_laurent_eq`,
  `avoidLevelGF_laurent_eq`, and `avoidGeomLevelGF_laurent_eq`.
* **Root characterization and OEIS A128729 combinatorial bridge**:
  `Papers.arxiv_2203_10516.exists_real_coeff_kernelCubic_root_ne_u1`,
  `Papers.arxiv_2203_10516.eq_kernelRootU1_iff_bivariate_inv`,
  `Papers.arxiv_2203_10516.coeff_skewAvoidHalfSeries_eq_skewDyckAvoidSeq`,
  `Papers.arxiv_2203_10516.mk_skewDyckAvoidSeq_eq_skewAvoidHalfSeries`,
  `mk_skewDyckAvoidSeq_cubic`, `skewDyckAvoidSeq_recurrence`, and
  `Papers.arxiv_2203_10516.skewDyckAvoidSeq_five`..`Papers.arxiv_2203_10516.skewDyckAvoidSeq_eight`.

## Source correspondence

* `main.tex` (`arXiv:2203.10516v1`), Section 2:
  * Lines 313–320: `avoidLayerGF`, `avoidLevelGF`, `avoidGeomLevelGF`, and `avoidLayerGF_*`.
  * Lines 321–353: `avoidBivarGF_*_eq`, `avoidKernelDenom`, `avoidNumer*`, and
    `avoidKernelDenom_mul_avoidBivarGF_*`.
  * Lines 354–405: `avoidBivarGF_*_laurent_cancelled`, `avoidLayerGF_zero_*_laurent`,
    `one_add_avoidLayerGF_zero_sum_eq_mid`, `one_add_avoidLayerGF_zero_sum_eq`,
    `avoidTotalBivarGF_laurent_eq`, `avoidLevelGF_laurent_eq`, `avoidGeomLevelGF_laurent_eq`,
    `exists_real_coeff_kernelCubic_root_ne_u1`, and `eq_kernelRootU1_iff_bivariate_inv`.
  * Lines 407–445: `coeff_skewAvoidHalfSeries_eq_skewDyckAvoidSeq`,
    `mk_skewDyckAvoidSeq_eq_skewAvoidHalfSeries`, `mk_skewDyckAvoidSeq_cubic`,
    `skewDyckAvoidSeq_recurrence`, and `skewDyckAvoidSeq_five`..`skewDyckAvoidSeq_eight`.
-/

@[expose] public section

namespace Papers.arxiv_2203_10516

open scoped Polynomial PowerSeries LaurentSeries

/-! ### 1. Level-`n` layer and total generating functions -/

/-- Generating function in `ℚ⟦z⟧` counting `up--down--left`-avoiding partial skew Dyck paths ending
at height `n` in automaton layer `L` by step length `m`. -/
noncomputable def avoidLayerGF (n : ℕ) (L : SkewLayer4) : PowerSeries ℚ :=
  PowerSeries.mk fun m ↦ (avoidSkewWalkCount m n L : ℚ)
theorem avoidLayerGF_def (n : ℕ) (L : SkewLayer4) :
    avoidLayerGF n L = PowerSeries.mk fun m ↦ (avoidSkewWalkCount m n L : ℚ) := rfl
@[simp, grind =] theorem coeff_avoidLayerGF (m n : ℕ) (L : SkewLayer4) :
    PowerSeries.coeff m (avoidLayerGF n L) = (avoidSkewWalkCount m n L : ℚ) :=
  PowerSeries.coeff_mk m _

/-- Generating function in `ℚ⟦z⟧` counting `up--down--left`-avoiding partial skew Dyck paths in the
red-black step model ending at height `k` by step length `m`. -/
noncomputable def avoidLevelGF (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m ↦ (Fintype.card (AvoidUDLSkewDyckPath m k) : ℚ)
theorem avoidLevelGF_def (k : ℕ) :
    avoidLevelGF k = PowerSeries.mk fun m ↦ (Fintype.card (AvoidUDLSkewDyckPath m k) : ℚ) := rfl
@[simp, grind =] theorem coeff_avoidLevelGF (m k : ℕ) :
    PowerSeries.coeff m (avoidLevelGF k) = (Fintype.card (AvoidUDLSkewDyckPath m k) : ℚ) :=
  PowerSeries.coeff_mk m _

/-- Generating function in `ℚ⟦z⟧` counting geometric 2D skew Dyck lattice paths in `ℤ × ℤ` avoiding
contiguous `[.up, .down, .left]` subwords and ending at height `k` by step length `m`. -/
noncomputable def avoidGeomLevelGF (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m ↦ (Fintype.card { p : GeometricSkewDyckPath m k // AvoidsGeomUDL p.1 } : ℚ)
theorem avoidGeomLevelGF_def (k : ℕ) : avoidGeomLevelGF k = PowerSeries.mk fun m ↦
    (Fintype.card { p : GeometricSkewDyckPath m k // AvoidsGeomUDL p.1 } : ℚ) := rfl
@[simp, grind =] theorem coeff_avoidGeomLevelGF (m k : ℕ) :
    PowerSeries.coeff m (avoidGeomLevelGF k) =
      (Fintype.card { p : GeometricSkewDyckPath m k // AvoidsGeomUDL p.1 } : ℚ) :=
  PowerSeries.coeff_mk m _

/-- The geometric skew Dyck level-`k` generating function coincides with the red-black model
level-`k` generating function. -/
theorem avoidGeomLevelGF_eq_avoidLevelGF (k : ℕ) : avoidGeomLevelGF k = avoidLevelGF k := by
  ext m; simp only [coeff_avoidGeomLevelGF, coeff_avoidLevelGF]
  exact congrArg Nat.cast (Fintype.card_congr (avoidGeomUDLSkewDyckPathEquiv m k))

/-- Partition of the level-`k` generating function across the four ending-state layers `.f`, `.g`,
`.h`, and `.k`. -/
theorem avoidLevelGF_eq_sum_layers (k : ℕ) :
    avoidLevelGF k =
      avoidLayerGF k .f + avoidLayerGF k .g + avoidLayerGF k .h + avoidLayerGF k .k := by
  ext m; have hpart := sum_avoidSkewWalkCount_layer m k; rw [SkewLayer4.sum_univ] at hpart
  simp only [coeff_avoidLevelGF, map_add, coeff_avoidLayerGF, ← hpart]; push_cast; rfl

/-- Base condition for layer `.f` at level `0`: only the empty walk ends at height `0` in layer
`.f`, so `f₀(z) = 1`. -/
@[simp, grind =] theorem avoidLayerGF_zero_f : avoidLayerGF 0 .f = 1 := by
  ext (_ | m) <;> simp [PowerSeries.coeff_one]

/-- Level recursion for layer `.f` at height `n + 1`:
`f_{n+1}(z) = z f_n(z) + z g_n(z) + z h_n(z)`. -/
theorem avoidLayerGF_succ_f (n : ℕ) :
    avoidLayerGF (n + 1) .f = PowerSeries.X * avoidLayerGF n .f +
      PowerSeries.X * avoidLayerGF n .g + PowerSeries.X * avoidLayerGF n .h := by
  ext (_ | m)
  · simp [avoidSkewWalkCount_zero_eq_zero (n := n + 1) (L := .f) (Or.inl (Nat.succ_ne_zero n))]
  · simp [PowerSeries.coeff_succ_X_mul, avoidSkewWalkCount_succ_succ_f]

/-- Level recursion for layer `.g` at height `n`: `g_n(z) = z f_{n+1}(z)`. -/
theorem avoidLayerGF_g (n : ℕ) : avoidLayerGF n .g = PowerSeries.X * avoidLayerGF (n + 1) .f := by
  ext (_ | m) <;> [simp [avoidSkewWalkCount_zero_eq_zero (n := n) (L := .g) (Or.inr (by decide))];
    simp [PowerSeries.coeff_succ_X_mul, avoidSkewWalkCount_succ_g]]

/-- Level recursion for layer `.h` at height `n`:
`h_n(z) = z g_{n+1}(z) + z h_{n+1}(z) + z k_{n+1}(z)`. -/
theorem avoidLayerGF_h (n : ℕ) :
    avoidLayerGF n .h = PowerSeries.X * avoidLayerGF (n + 1) .g +
      PowerSeries.X * avoidLayerGF (n + 1) .h + PowerSeries.X * avoidLayerGF (n + 1) .k := by
  ext (_ | m) <;> [simp [avoidSkewWalkCount_zero_eq_zero (n := n) (L := .h) (Or.inr (by decide))];
    simp [PowerSeries.coeff_succ_X_mul, avoidSkewWalkCount_succ_h]]

/-- Level recursion for layer `.k` at height `n` when `up--down--red` transitions are forbidden:
`k_n(z) = z h_{n+1}(z) + z k_{n+1}(z)`. -/
theorem avoidLayerGF_k (n : ℕ) :
    avoidLayerGF n .k =
      PowerSeries.X * avoidLayerGF (n + 1) .h + PowerSeries.X * avoidLayerGF (n + 1) .k := by
  ext (_ | m) <;> [simp [avoidSkewWalkCount_zero_eq_zero (n := n) (L := .k) (Or.inr (by decide))];
    simp [PowerSeries.coeff_succ_X_mul, avoidSkewWalkCount_succ_k]]

/-! ### 2. Bivariate generating functions and uncancelled linear system -/

/-- Bivariate generating function `∑_{n ≥ 0} avoidLayerGF n L · u^n` in `(ℚ⟦z⟧)⟦u⟧` for automaton
layer `L`. -/
noncomputable def avoidBivarGF (L : SkewLayer4) : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun n ↦ avoidLayerGF n L
theorem avoidBivarGF_def (L : SkewLayer4) :
    avoidBivarGF L = PowerSeries.mk fun n ↦ avoidLayerGF n L := rfl
@[simp, grind =] theorem coeff_avoidBivarGF (n : ℕ) (L : SkewLayer4) :
    PowerSeries.coeff n (avoidBivarGF L) = avoidLayerGF n L := PowerSeries.coeff_mk n _
@[simp, grind =] theorem constantCoeff_avoidBivarGF (L : SkewLayer4) :
    PowerSeries.constantCoeff (avoidBivarGF L) = avoidLayerGF 0 L := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_avoidBivarGF]

/-- Total bivariate generating function `∑_{k ≥ 0} avoidLevelGF k · u^k` in `(ℚ⟦z⟧)⟦u⟧` summing
all `up--down--left`-avoiding partial skew Dyck paths by step length `z` and ending height `u`. -/
noncomputable def avoidTotalBivarGF : PowerSeries (PowerSeries ℚ) := PowerSeries.mk avoidLevelGF
theorem avoidTotalBivarGF_def : avoidTotalBivarGF = PowerSeries.mk avoidLevelGF := rfl
@[simp, grind =] theorem coeff_avoidTotalBivarGF (k : ℕ) :
    PowerSeries.coeff k avoidTotalBivarGF = avoidLevelGF k := PowerSeries.coeff_mk k _
@[simp, grind =] theorem constantCoeff_avoidTotalBivarGF :
    PowerSeries.constantCoeff avoidTotalBivarGF = avoidLevelGF 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_avoidTotalBivarGF]

/-- Decomposition of the total bivariate generating function into the four layer series
`F(u) + G(u) + H(u) + K(u)`. -/
theorem avoidTotalBivarGF_eq_sum_layers :
    avoidTotalBivarGF = avoidBivarGF .f + avoidBivarGF .g + avoidBivarGF .h + avoidBivarGF .k := by
  ext k m; simp [avoidLevelGF_eq_sum_layers]

private lemma coeff_succ_C_mul_X_mul {R : Type*} [CommRing R] (c : R) (Φ : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.C c * PowerSeries.X * Φ) =
      c * PowerSeries.coeff n Φ := by
  rw [show PowerSeries.C c * PowerSeries.X * Φ = PowerSeries.X * (PowerSeries.C c * Φ) by ring,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]

/-- Bivariate functional equation for `F(u) = avoidBivarGF .f`:
`F(u) = 1 + z u F(u) + z u G(u) + z u H(u)`. -/
theorem avoidBivarGF_f_eq :
    avoidBivarGF .f = 1 + PowerSeries.C PowerSeries.X * PowerSeries.X * avoidBivarGF .f +
      PowerSeries.C PowerSeries.X * PowerSeries.X * avoidBivarGF .g +
      PowerSeries.C PowerSeries.X * PowerSeries.X * avoidBivarGF .h := by
  apply PowerSeries.ext; rintro (_ | n); · simp
  simp only [coeff_avoidBivarGF, map_add, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
    zero_add, coeff_succ_C_mul_X_mul, avoidLayerGF_succ_f]

/-- Bivariate functional equation for `G(u) = avoidBivarGF .g`: `u G(u) = z F(u) - z`. -/
theorem avoidBivarGF_g_eq :
    PowerSeries.X * avoidBivarGF .g =
      PowerSeries.C PowerSeries.X * avoidBivarGF .f - PowerSeries.C PowerSeries.X := by
  apply PowerSeries.ext; rintro (_ | n) <;> simp [PowerSeries.coeff_succ_X_mul, avoidLayerGF_g]

/-- Bivariate functional equation for `H(u) = avoidBivarGF .h`:
`u H(u) = z G(u) - z g₀ + z H(u) - z h₀ + z K(u) - z k₀`. -/
theorem avoidBivarGF_h_eq :
    PowerSeries.X * avoidBivarGF .h = PowerSeries.C PowerSeries.X * avoidBivarGF .g -
      PowerSeries.C PowerSeries.X * PowerSeries.C (avoidLayerGF 0 .g) +
      PowerSeries.C PowerSeries.X * avoidBivarGF .h -
      PowerSeries.C PowerSeries.X * PowerSeries.C (avoidLayerGF 0 .h) +
      PowerSeries.C PowerSeries.X * avoidBivarGF .k -
      PowerSeries.C PowerSeries.X * PowerSeries.C (avoidLayerGF 0 .k) := by
  apply PowerSeries.ext; rintro (_ | n); · simp
  rw [PowerSeries.coeff_succ_X_mul, coeff_avoidBivarGF, avoidLayerGF_h]; simp

/-- Bivariate functional equation for `K(u) = avoidBivarGF .k`:
`u K(u) = z H(u) - z h₀ + z K(u) - z k₀`. -/
theorem avoidBivarGF_k_eq :
    PowerSeries.X * avoidBivarGF .k = PowerSeries.C PowerSeries.X * avoidBivarGF .h -
      PowerSeries.C PowerSeries.X * PowerSeries.C (avoidLayerGF 0 .h) +
      PowerSeries.C PowerSeries.X * avoidBivarGF .k -
      PowerSeries.C PowerSeries.X * PowerSeries.C (avoidLayerGF 0 .k) := by
  apply PowerSeries.ext; rintro (_ | n); · simp
  rw [PowerSeries.coeff_succ_X_mul, coeff_avoidBivarGF, avoidLayerGF_k]; simp

/-- Kernel cubic denominator `-u² + z u³ + 2 z u - u² z² - u z³ - z⁴` in `(ℚ⟦z⟧)⟦u⟧`. -/
noncomputable def avoidKernelDenom : PowerSeries (PowerSeries ℚ) :=
  -PowerSeries.X ^ 2 + PowerSeries.C PowerSeries.X * PowerSeries.X ^ 3 +
    2 * PowerSeries.C PowerSeries.X * PowerSeries.X -
    PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 -
    PowerSeries.X * PowerSeries.C PowerSeries.X ^ 3 - PowerSeries.C PowerSeries.X ^ 4
theorem avoidKernelDenom_def :
    avoidKernelDenom = -PowerSeries.X ^ 2 + PowerSeries.C PowerSeries.X * PowerSeries.X ^ 3 +
      2 * PowerSeries.C PowerSeries.X * PowerSeries.X -
      PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 -
      PowerSeries.X * PowerSeries.C PowerSeries.X ^ 3 - PowerSeries.C PowerSeries.X ^ 4 := rfl

/-- Uncancelled numerator of `F(u)` in the bivariate linear system over `(ℚ⟦z⟧)⟦u⟧`. -/
noncomputable def avoidNumerF : PowerSeries (PowerSeries ℚ) :=
  let u := (PowerSeries.X : PowerSeries (PowerSeries ℚ))
  let z := PowerSeries.C (PowerSeries.X : PowerSeries ℚ)
  u ^ 2 * z ^ 2 * PowerSeries.C (avoidLayerGF 0 .g) +
    u ^ 2 * z ^ 2 * PowerSeries.C (avoidLayerGF 0 .h) +
    u ^ 2 * z ^ 2 * PowerSeries.C (avoidLayerGF 0 .k) - u * z ^ 3 + 2 * z * u - u ^ 2 +
    u ^ 2 * z ^ 2 - u * z ^ 3 * PowerSeries.C (avoidLayerGF 0 .g) - z ^ 4
theorem avoidNumerF_def : avoidNumerF =
    PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (avoidLayerGF 0 .g) +
      PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (avoidLayerGF 0 .h) +
      PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (avoidLayerGF 0 .k) -
      PowerSeries.X * PowerSeries.C PowerSeries.X ^ 3 +
      2 * PowerSeries.C PowerSeries.X * PowerSeries.X - PowerSeries.X ^ 2 +
      PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 -
      PowerSeries.X * PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.C (avoidLayerGF 0 .g) -
      PowerSeries.C PowerSeries.X ^ 4 := rfl

/-- Uncancelled numerator of `G(u)` in the bivariate linear system over `(ℚ⟦z⟧)⟦u⟧`. -/
noncomputable def avoidNumerG : PowerSeries (PowerSeries ℚ) :=
  let u := (PowerSeries.X : PowerSeries (PowerSeries ℚ))
  let z := PowerSeries.C (PowerSeries.X : PowerSeries ℚ)
  z ^ 2 * (u * z * PowerSeries.C (avoidLayerGF 0 .g) + u * z * PowerSeries.C (avoidLayerGF 0 .h) +
    u * z * PowerSeries.C (avoidLayerGF 0 .k) + 2 * z * u -
    z ^ 2 * PowerSeries.C (avoidLayerGF 0 .g) - u ^ 2)
theorem avoidNumerG_def : avoidNumerG = PowerSeries.C PowerSeries.X ^ 2 *
    (PowerSeries.X * PowerSeries.C PowerSeries.X * PowerSeries.C (avoidLayerGF 0 .g) +
      PowerSeries.X * PowerSeries.C PowerSeries.X * PowerSeries.C (avoidLayerGF 0 .h) +
      PowerSeries.X * PowerSeries.C PowerSeries.X * PowerSeries.C (avoidLayerGF 0 .k) +
      2 * PowerSeries.C PowerSeries.X * PowerSeries.X -
      PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (avoidLayerGF 0 .g) -
      PowerSeries.X ^ 2) := rfl

/-- Uncancelled numerator of `H(u)` in the bivariate linear system over `(ℚ⟦z⟧)⟦u⟧`. -/
noncomputable def avoidNumerH : PowerSeries (PowerSeries ℚ) :=
  let u := (PowerSeries.X : PowerSeries (PowerSeries ℚ))
  let z := PowerSeries.C (PowerSeries.X : PowerSeries ℚ)
  let g₀ := PowerSeries.C (avoidLayerGF 0 .g)
  let h₀ := PowerSeries.C (avoidLayerGF 0 .h)
  let k₀ := PowerSeries.C (avoidLayerGF 0 .k);
  -z * (u * z ^ 2 - z ^ 3 - g₀ * u - h₀ * u - k₀ * u + z * g₀ + z * u ^ 2 * g₀ + u ^ 2 * z * h₀ +
    u ^ 2 * z * k₀ + u * z ^ 2 * h₀ + u * z ^ 2 * k₀ - z ^ 3 * g₀)
theorem avoidNumerH_def : avoidNumerH = -PowerSeries.C PowerSeries.X *
    (PowerSeries.X * PowerSeries.C PowerSeries.X ^ 2 - PowerSeries.C PowerSeries.X ^ 3 -
      PowerSeries.C (avoidLayerGF 0 .g) * PowerSeries.X -
      PowerSeries.C (avoidLayerGF 0 .h) * PowerSeries.X -
      PowerSeries.C (avoidLayerGF 0 .k) * PowerSeries.X +
      PowerSeries.C PowerSeries.X * PowerSeries.C (avoidLayerGF 0 .g) +
      PowerSeries.C PowerSeries.X * PowerSeries.X ^ 2 * PowerSeries.C (avoidLayerGF 0 .g) +
      PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X * PowerSeries.C (avoidLayerGF 0 .h) +
      PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X * PowerSeries.C (avoidLayerGF 0 .k) +
      PowerSeries.X * PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (avoidLayerGF 0 .h) +
      PowerSeries.X * PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (avoidLayerGF 0 .k) -
      PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.C (avoidLayerGF 0 .g)) := rfl

/-- Uncancelled numerator of `K(u)` in the bivariate linear system over `(ℚ⟦z⟧)⟦u⟧`. -/
noncomputable def avoidNumerK : PowerSeries (PowerSeries ℚ) :=
  let u := (PowerSeries.X : PowerSeries (PowerSeries ℚ))
  let z := PowerSeries.C (PowerSeries.X : PowerSeries ℚ)
  let g₀ := PowerSeries.C (avoidLayerGF 0 .g)
  let h₀ := PowerSeries.C (avoidLayerGF 0 .h)
  let k₀ := PowerSeries.C (avoidLayerGF 0 .k);
  -(u ^ 2 * z * k₀ + u ^ 2 * z * h₀ - h₀ * u + u * z ^ 2 * g₀ - k₀ * u + u * z ^ 2 * k₀ +
    u * z ^ 2 * h₀ - z * g₀ + z ^ 3 + z ^ 3 * g₀ + k₀ * z ^ 3 + h₀ * z ^ 3) * z
theorem avoidNumerK_def : avoidNumerK =
    -(PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X * PowerSeries.C (avoidLayerGF 0 .k) +
        PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X * PowerSeries.C (avoidLayerGF 0 .h) -
        PowerSeries.C (avoidLayerGF 0 .h) * PowerSeries.X +
        PowerSeries.X * PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (avoidLayerGF 0 .g) -
        PowerSeries.C (avoidLayerGF 0 .k) * PowerSeries.X +
        PowerSeries.X * PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (avoidLayerGF 0 .k) +
        PowerSeries.X * PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (avoidLayerGF 0 .h) -
        PowerSeries.C PowerSeries.X * PowerSeries.C (avoidLayerGF 0 .g) +
        PowerSeries.C PowerSeries.X ^ 3 +
        PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.C (avoidLayerGF 0 .g) +
        PowerSeries.C (avoidLayerGF 0 .k) * PowerSeries.C PowerSeries.X ^ 3 +
        PowerSeries.C (avoidLayerGF 0 .h) * PowerSeries.C PowerSeries.X ^ 3) *
      PowerSeries.C PowerSeries.X := rfl
private lemma X_mul_left_cancel {R : Type*} [Semiring R] {a b : PowerSeries R}
    (h : PowerSeries.X * a = PowerSeries.X * b) : a = b := by
  ext n; simpa only [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (n + 1)) h

/-- Uncancelled kernel equation for `F(u)`: `avoidKernelDenom * F(u) = avoidNumerF`. -/
theorem avoidKernelDenom_mul_avoidBivarGF_f : avoidKernelDenom * avoidBivarGF .f = avoidNumerF := by
  let u : PowerSeries (PowerSeries ℚ) := PowerSeries.X
  let z : PowerSeries (PowerSeries ℚ) := PowerSeries.C PowerSeries.X
  rw [avoidKernelDenom_def, avoidNumerF_def]
  linear_combination (2 * u * z - u ^ 2) * avoidBivarGF_f_eq +
    (z ^ 3 + u * z ^ 2 - u ^ 2 * z) * avoidBivarGF_g_eq +
    (u * z ^ 2 - u ^ 2 * z) * avoidBivarGF_h_eq + (-u * z ^ 2) * avoidBivarGF_k_eq

/-- Uncancelled kernel equation for `G(u)`: `avoidKernelDenom * G(u) = avoidNumerG`. -/
theorem avoidKernelDenom_mul_avoidBivarGF_g : avoidKernelDenom * avoidBivarGF .g = avoidNumerG := by
  let u : PowerSeries (PowerSeries ℚ) := PowerSeries.X
  let z : PowerSeries (PowerSeries ℚ) := PowerSeries.C PowerSeries.X
  rw [avoidKernelDenom_def, avoidNumerG_def]
  linear_combination (2 * z ^ 2 - u * z) * avoidBivarGF_f_eq +
    (2 * z - u - 2 * u * z ^ 2 + u ^ 2 * z) * avoidBivarGF_g_eq +
    (z ^ 3 - u * z ^ 2) * avoidBivarGF_h_eq + (-z ^ 3) * avoidBivarGF_k_eq

/-- Uncancelled kernel equation for `H(u)`: `avoidKernelDenom * H(u) = avoidNumerH`. -/
theorem avoidKernelDenom_mul_avoidBivarGF_h : avoidKernelDenom * avoidBivarGF .h = avoidNumerH := by
  apply X_mul_left_cancel
  let u : PowerSeries (PowerSeries ℚ) := PowerSeries.X
  let z : PowerSeries (PowerSeries ℚ) := PowerSeries.C PowerSeries.X
  rw [avoidKernelDenom_def, avoidNumerH_def]
  linear_combination (-u * z ^ 2 + z ^ 3) * avoidBivarGF_f_eq +
    (-u * z - u * z ^ 3 + u ^ 2 * z ^ 2 + z ^ 2) * avoidBivarGF_g_eq +
    (u * z - u * z ^ 3 - u ^ 2 + u ^ 3 * z) * avoidBivarGF_h_eq +
    (-u * z + u * z ^ 3 + u ^ 2 * z ^ 2) * avoidBivarGF_k_eq

/-- Uncancelled kernel equation for `K(u)`: `avoidKernelDenom * K(u) = avoidNumerK`. -/
theorem avoidKernelDenom_mul_avoidBivarGF_k : avoidKernelDenom * avoidBivarGF .k = avoidNumerK := by
  apply X_mul_left_cancel
  let u : PowerSeries (PowerSeries ℚ) := PowerSeries.X
  let z : PowerSeries (PowerSeries ℚ) := PowerSeries.C PowerSeries.X
  rw [avoidKernelDenom_def, avoidNumerK_def]
  linear_combination (-z ^ 3) * avoidBivarGF_f_eq + (u * z ^ 3 - z ^ 2) * avoidBivarGF_g_eq +
    (-u * z + u * z ^ 3 + u ^ 2 * z ^ 2) * avoidBivarGF_h_eq +
    (u * z - u ^ 2 + u ^ 3 * z) * avoidBivarGF_k_eq

/-! ### 3. Bivariate specialization, kernel cancellation, and level-`k` formula -/

private lemma exists_X_mul_of_constantCoeff_zero {A : Type*} [CommRing A] {r : PowerSeries A}
    (hr : PowerSeries.constantCoeff r = 0) : ∃ q : PowerSeries A, r = PowerSeries.X * q :=
  ⟨PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) r, by
    ext (_ | m) <;> simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hr,
      PowerSeries.coeff_succ_X_mul]⟩
private lemma coeff_mul_pow_eq_zero_of_lt {A : Type*} [CommRing A] {r : PowerSeries A}
    (hr : PowerSeries.constantCoeff r = 0) (f : PowerSeries A) {m n : ℕ} (hmn : m < n) :
    PowerSeries.coeff m (f * r ^ n) = 0 := by
  obtain ⟨q, rfl⟩ := exists_X_mul_of_constantCoeff_zero hr
  rw [show f * (PowerSeries.X * q) ^ n = PowerSeries.X ^ n * (f * q ^ n) by ring,
    PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
private noncomputable def evalBivarFun {A : Type*} [CommRing A] (r : PowerSeries A)
    (Φ : PowerSeries (PowerSeries A)) : PowerSeries A :=
  PowerSeries.mk fun m ↦
    ∑ n ∈ Finset.range (m + 1), PowerSeries.coeff m (PowerSeries.coeff n Φ * r ^ n)
private lemma coeff_evalBivarFun_eq_sum_range {A : Type*} [CommRing A] {r : PowerSeries A}
    (hr : PowerSeries.constantCoeff r = 0) (Φ : PowerSeries (PowerSeries A)) {k N : ℕ}
    (hkN : k ≤ N) : PowerSeries.coeff k (evalBivarFun r Φ) =
      PowerSeries.coeff k (∑ n ∈ Finset.range (N + 1), PowerSeries.coeff n Φ * r ^ n) := by
  rw [evalBivarFun, PowerSeries.coeff_mk, map_sum]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkN)) fun n _ hnk ↦ ?_
  rw [Finset.mem_range] at hnk; exact coeff_mul_pow_eq_zero_of_lt hr _ (by omega)
private lemma coeff_mul_congr_le {A : Type*} [CommRing A] {f₁ f₂ g₁ g₂ : PowerSeries A} {m : ℕ}
    (hf : ∀ k ≤ m, PowerSeries.coeff k f₁ = PowerSeries.coeff k f₂)
    (hg : ∀ k ≤ m, PowerSeries.coeff k g₁ = PowerSeries.coeff k g₂) :
    PowerSeries.coeff m (f₁ * g₁) = PowerSeries.coeff m (f₂ * g₂) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hle := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [hf ij.1 (by omega), hg ij.2 (by omega)]

private noncomputable def evalBivarAt {A : Type*} [CommRing A] (r : PowerSeries A)
    (hr : PowerSeries.constantCoeff r = 0) : PowerSeries (PowerSeries A) →+* PowerSeries A where
  toFun := evalBivarFun r
  map_zero' := by ext m; simp [evalBivarFun]
  map_one' := by
    ext m; rw [evalBivarFun, PowerSeries.coeff_mk,
      Finset.sum_eq_single 0 (fun n _ hn ↦ by simp [PowerSeries.coeff_one, hn])
        (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h0)]; simp
  map_add' Φ Ψ := by ext m; simp [evalBivarFun, add_mul, Finset.sum_add_distrib]
  map_mul' Φ Ψ := by
    ext m
    rw [coeff_mul_congr_le (f₂ := ∑ i ∈ Finset.range (m + 1), PowerSeries.coeff i Φ * r ^ i)
        (g₂ := ∑ j ∈ Finset.range (m + 1), PowerSeries.coeff j Ψ * r ^ j)
        (fun k hk ↦ coeff_evalBivarFun_eq_sum_range hr Φ hk)
        (fun k hk ↦ coeff_evalBivarFun_eq_sum_range hr Ψ hk),
      coeff_evalBivarFun_eq_sum_range hr (Φ * Ψ) le_rfl, Finset.sum_mul_sum]
    simp only [map_sum]
    have hdisj : ((Finset.range (m + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        Finset.HasAntidiagonal.antidiagonal := fun i _ j _ hij ↦
      Finset.disjoint_left.mpr fun p hp1 hp2 ↦ hij
        ((Finset.HasAntidiagonal.mem_antidiagonal.mp hp1).symm.trans
          (Finset.HasAntidiagonal.mem_antidiagonal.mp hp2))
    have hRHS :
        (∑ x ∈ Finset.range (m + 1), PowerSeries.coeff m (PowerSeries.coeff x (Φ * Ψ) * r ^ x)) =
          ∑ p ∈ (Finset.range (m + 1)).biUnion Finset.HasAntidiagonal.antidiagonal,
            PowerSeries.coeff m ((PowerSeries.coeff p.1 Φ * r ^ p.1) *
              (PowerSeries.coeff p.2 Ψ * r ^ p.2)) := by
      rw [Finset.sum_biUnion hdisj]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [PowerSeries.coeff_mul n Φ Ψ, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
      exact congrArg (PowerSeries.coeff m) (by ring)
    rw [hRHS, ← Finset.sum_product']
    refine Finset.sum_subset (fun p hp ↦ ?_) (fun p _ hnot ↦ ?_)
    · rcases Finset.mem_biUnion.mp hp with ⟨n, hn, hpn⟩
      have h1 := Finset.mem_range.mp hn; have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hpn
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩
    · have hgt : m < p.1 + p.2 := by
        by_contra hle; exact hnot (Finset.mem_biUnion.mpr
          ⟨p.1 + p.2, Finset.mem_range.mpr (by omega),
            Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩)
      rw [show (PowerSeries.coeff p.1 Φ * r ^ p.1) * (PowerSeries.coeff p.2 Ψ * r ^ p.2) =
          (PowerSeries.coeff p.1 Φ * PowerSeries.coeff p.2 Ψ) * r ^ (p.1 + p.2) by ring]
      exact coeff_mul_pow_eq_zero_of_lt hr _ hgt

private lemma evalBivarAt_C {A : Type*} [CommRing A] {r : PowerSeries A}
    (hr : PowerSeries.constantCoeff r = 0) (f : PowerSeries A) :
    evalBivarAt r hr (PowerSeries.C f) = f := by
  ext m; change PowerSeries.coeff m (evalBivarFun r (PowerSeries.C f)) = PowerSeries.coeff m f
  rw [evalBivarFun, PowerSeries.coeff_mk,
    Finset.sum_eq_single 0 (fun n _ hn ↦ by simp [PowerSeries.coeff_C, hn])
      (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h0)]; simp
private lemma evalBivarAt_X {A : Type*} [CommRing A] {r : PowerSeries A}
    (hr : PowerSeries.constantCoeff r = 0) : evalBivarAt r hr PowerSeries.X = r := by
  ext m; change PowerSeries.coeff m (evalBivarFun r PowerSeries.X) = PowerSeries.coeff m r
  rw [evalBivarFun, PowerSeries.coeff_mk]; rcases m with _ | m
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hr]
  · rw [Finset.sum_eq_single 1 (fun n _ hn ↦ by simp [PowerSeries.coeff_X, hn])
        (fun h1 ↦ absurd (Finset.mem_range.mpr (by omega)) h1)]; simp
private lemma evalBivarAt_avoidKernelDenom_eq_zero {r : PowerSeries ℚ}
    (hr : PowerSeries.constantCoeff r = 0)
    (hcub : -r ^ 2 + PowerSeries.X * r ^ 3 + 2 * PowerSeries.X * r -
      r ^ 2 * PowerSeries.X ^ 2 - r * PowerSeries.X ^ 3 - PowerSeries.X ^ 4 = 0) :
    evalBivarAt r hr avoidKernelDenom = 0 := by
  rw [avoidKernelDenom_def]
  simp only [map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat, evalBivarAt_X, evalBivarAt_C]
  exact hcub

private lemma quadratic_factor_of_evalBivarAt_eq_zero {D : Type*} [CommRing D] [IsDomain D]
    {a₂ a₁ a₀ r₂ r₃ : PowerSeries D}
    (hr₂ : PowerSeries.constantCoeff r₂ = 0) (hr₃ : PowerSeries.constantCoeff r₃ = 0)
    (hne : r₂ ≠ r₃) {P : PowerSeries (PowerSeries D)}
    (hP : P = PowerSeries.C a₂ * PowerSeries.X ^ 2 + PowerSeries.C a₁ * PowerSeries.X +
      PowerSeries.C a₀)
    (h₂ : evalBivarAt r₂ hr₂ P = 0) (h₃ : evalBivarAt r₃ hr₃ P = 0) :
    P = PowerSeries.C a₂ * (PowerSeries.X - PowerSeries.C r₂) *
      (PowerSeries.X - PowerSeries.C r₃) := by
  rw [hP] at h₂ h₃ ⊢; simp only [map_add, map_mul, map_pow, evalBivarAt_C, evalBivarAt_X] at h₂ h₃
  let b₁ : PowerSeries D := a₁ + a₂ * (r₂ + r₃); let b₀ : PowerSeries D := a₀ - a₂ * r₂ * r₃
  have hb₂ : b₁ * r₂ + b₀ = 0 := by dsimp [b₁, b₀]; linear_combination h₂
  have hb₃ : b₁ * r₃ + b₀ = 0 := by dsimp [b₁, b₀]; linear_combination h₃
  have hb₁ : b₁ = 0 := (mul_eq_zero.mp (show b₁ * (r₂ - r₃) = 0 by linear_combination hb₂ - hb₃)
    ).resolve_right (sub_ne_zero.mpr hne)
  have hb₀ : b₀ = 0 := by rw [hb₁, zero_mul, zero_add] at hb₂; exact hb₂
  rw [show a₁ = -a₂ * (r₂ + r₃) by dsimp [b₁] at hb₁; linear_combination hb₁,
    show a₀ = a₂ * r₂ * r₃ by dsimp [b₀] at hb₀; linear_combination hb₀]
  simp only [map_neg, map_add, map_mul]; ring
private lemma kernelRootU2_ne_kernelRootU3 : kernelRootU2 ≠ kernelRootU3 := fun h ↦ by
  have hc := congrArg (PowerSeries.coeff 1) h; simp at hc
private lemma avoidNumer_factor {P : PowerSeries (PowerSeries ℚ)} {a₂ a₁ a₀ : PowerSeries ℚ}
    (hBiv : avoidKernelDenom * P =
      PowerSeries.C a₂ * PowerSeries.X ^ 2 + PowerSeries.C a₁ * PowerSeries.X + PowerSeries.C a₀) :
    avoidKernelDenom * P = PowerSeries.C a₂ * (PowerSeries.X - PowerSeries.C kernelRootU2) *
      (PowerSeries.X - PowerSeries.C kernelRootU3) := by
  refine quadratic_factor_of_evalBivarAt_eq_zero constantCoeff_kernelRootU2
    constantCoeff_kernelRootU3 kernelRootU2_ne_kernelRootU3 hBiv ?_ ?_
  · rw [map_mul, evalBivarAt_avoidKernelDenom_eq_zero constantCoeff_kernelRootU2 kernelRootU2_eq,
      zero_mul]
  · rw [map_mul, evalBivarAt_avoidKernelDenom_eq_zero constantCoeff_kernelRootU3 kernelRootU3_eq,
      zero_mul]

private lemma avoidKernelDenom_laurent_factorization :
    PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) avoidKernelDenom =
      PowerSeries.C ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) *
        (PowerSeries.X - PowerSeries.C kernelRootU1) *
        (PowerSeries.X - PowerSeries.C (kernelRootU2 : LaurentSeries ℚ)) *
        (PowerSeries.X - PowerSeries.C (kernelRootU3 : LaurentSeries ℚ)) := by
  have h := congrArg (Polynomial.eval₂RingHom PowerSeries.C PowerSeries.X) kernelPoly_factorization
  simp only [map_sub, map_add, map_neg, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X, Polynomial.eval₂_C] at h
  rw [avoidKernelDenom_def]
  simp only [map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
    PowerSeries.map_C]
  simpa only [map_mul, map_ofNat] using h
private lemma X_sub_C_ne_zero {R : Type*} [CommRing R] [Nontrivial R] (c : R) :
    (PowerSeries.X - PowerSeries.C c : PowerSeries R) ≠ 0 := fun h ↦ by
  have hc := congrArg (PowerSeries.coeff 1) h; simp [PowerSeries.coeff_X] at hc
private lemma coe_X_laurent_ne_zero {R : Type*} [Ring R] [Nontrivial R] :
    ((PowerSeries.X : PowerSeries R) : LaurentSeries R) ≠ 0 := by
  rw [PowerSeries.coe_X]; exact HahnSeries.single_ne_zero one_ne_zero

/-- The large Laurent root `kernelRootU1` is nonzero in `ℚ⸨z⸩`. -/
theorem kernelRootU1_ne_zero : kernelRootU1 ≠ 0 := fun h ↦ by
  have hc := congrArg (fun x : LaurentSeries ℚ ↦ x.coeff (-1)) h; simp at hc
/-- The denominator factor `kernelRootU1 - z` is nonzero in `ℚ⸨z⸩`. -/
theorem kernelRootU1_sub_X_ne_zero :
    kernelRootU1 - ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ≠ 0 := fun h ↦ by
  have hc := congrArg (fun x : LaurentSeries ℚ ↦ x.coeff (-1)) h; simp at hc

private lemma cancel_bad_factors {Φ : PowerSeries (PowerSeries ℚ)} {a₂ a₁ a₀ : PowerSeries ℚ}
    (hquad : avoidKernelDenom * Φ =
      PowerSeries.C a₂ * PowerSeries.X ^ 2 + PowerSeries.C a₁ * PowerSeries.X + PowerSeries.C a₀) :
    PowerSeries.C ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) *
        (PowerSeries.X - PowerSeries.C kernelRootU1) *
        PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) Φ =
      PowerSeries.C (a₂ : LaurentSeries ℚ) := by
  have hfac := congrArg (PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ)) (avoidNumer_factor hquad)
  simp only [map_mul, map_sub, PowerSeries.map_X, PowerSeries.map_C] at hfac
  rw [avoidKernelDenom_laurent_factorization] at hfac
  let bad : PowerSeries (LaurentSeries ℚ) :=
    (PowerSeries.X - PowerSeries.C (kernelRootU2 : LaurentSeries ℚ)) *
      (PowerSeries.X - PowerSeries.C (kernelRootU3 : LaurentSeries ℚ))
  have hbad : bad ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  have heq : (PowerSeries.C ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) *
        (PowerSeries.X - PowerSeries.C kernelRootU1) *
        PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) Φ -
      PowerSeries.C (a₂ : LaurentSeries ℚ)) * bad = 0 := by dsimp [bad]; linear_combination hfac
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hbad)
private lemma cancel_z_and_bad_factors {Φ : PowerSeries (PowerSeries ℚ)}
    {b₂ a₁ a₀ : PowerSeries ℚ}
    (hquad : avoidKernelDenom * Φ = PowerSeries.C (PowerSeries.X * b₂) * PowerSeries.X ^ 2 +
      PowerSeries.C a₁ * PowerSeries.X + PowerSeries.C a₀) :
    (PowerSeries.X - PowerSeries.C kernelRootU1) *
        PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) Φ =
      PowerSeries.C (b₂ : LaurentSeries ℚ) := by
  have hc := cancel_bad_factors hquad; rw [PowerSeries.coe_mul, map_mul] at hc
  have hCz : (PowerSeries.C ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) :
      PowerSeries (LaurentSeries ℚ)) ≠ 0 := fun h0 ↦
    coe_X_laurent_ne_zero (R := ℚ) (by simpa using congrArg PowerSeries.constantCoeff h0)
  have heq : PowerSeries.C ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) *
      ((PowerSeries.X - PowerSeries.C kernelRootU1) *
        PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) Φ -
        PowerSeries.C (b₂ : LaurentSeries ℚ)) = 0 := by linear_combination hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hCz)

/-- Cancelled kernel equation for `F(u)` in `(ℚ⸨z⸩)⟦u⟧`:
`z (u - u₁) F(u) = z² g₀ + z² h₀ + z² k₀ - 1 + z²`. -/
theorem avoidBivarGF_f_laurent_cancelled :
    PowerSeries.C ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) *
        (PowerSeries.X - PowerSeries.C kernelRootU1) *
        PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) (avoidBivarGF .f) =
      PowerSeries.C (((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2 *
          (avoidLayerGF 0 .g : LaurentSeries ℚ) +
        ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2 *
          (avoidLayerGF 0 .h : LaurentSeries ℚ) +
        ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2 *
          (avoidLayerGF 0 .k : LaurentSeries ℚ) - 1 +
        ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2) := by
  let z := (PowerSeries.X : PowerSeries ℚ); let g₀ := avoidLayerGF 0 .g
  let h₀ := avoidLayerGF 0 .h; let k₀ := avoidLayerGF 0 .k
  have hq : avoidKernelDenom * avoidBivarGF .f =
      PowerSeries.C (z ^ 2 * g₀ + z ^ 2 * h₀ + z ^ 2 * k₀ - 1 + z ^ 2) * PowerSeries.X ^ 2 +
        PowerSeries.C (2 * z - z ^ 3 - z ^ 3 * g₀) * PowerSeries.X + PowerSeries.C (-z ^ 4) := by
    rw [avoidKernelDenom_mul_avoidBivarGF_f, avoidNumerF_def]
    simp only [z, g₀, h₀, k₀, map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat]; ring
  simpa only [z, g₀, h₀, k₀, PowerSeries.coe_add, PowerSeries.coe_sub, PowerSeries.coe_mul,
    PowerSeries.coe_pow, PowerSeries.coe_one] using cancel_bad_factors hq

/-- Cancelled kernel equation for `G(u)` in `(ℚ⸨z⸩)⟦u⟧`: `(u - u₁) G(u) = -z`. -/
theorem avoidBivarGF_g_laurent_cancelled :
    (PowerSeries.X - PowerSeries.C kernelRootU1) *
        PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) (avoidBivarGF .g) =
      PowerSeries.C (-((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ)) := by
  let z := (PowerSeries.X : PowerSeries ℚ); let g₀ := avoidLayerGF 0 .g
  let h₀ := avoidLayerGF 0 .h; let k₀ := avoidLayerGF 0 .k
  have hq : avoidKernelDenom * avoidBivarGF .g = PowerSeries.C (z * (-z)) * PowerSeries.X ^ 2 +
      PowerSeries.C (z ^ 3 * (g₀ + h₀ + k₀ + 2)) * PowerSeries.X + PowerSeries.C (-z ^ 4 * g₀) := by
    rw [avoidKernelDenom_mul_avoidBivarGF_g, avoidNumerG_def]
    simp only [z, g₀, h₀, k₀, map_add, map_neg, map_mul, map_pow, map_ofNat]; ring
  simpa only [z, PowerSeries.coe_neg] using cancel_z_and_bad_factors hq

/-- Cancelled kernel equation for `H(u)` in `(ℚ⸨z⸩)⟦u⟧`: `(u - u₁) H(u) = -z (g₀ + h₀ + k₀)`. -/
theorem avoidBivarGF_h_laurent_cancelled :
    (PowerSeries.X - PowerSeries.C kernelRootU1) *
        PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) (avoidBivarGF .h) =
      PowerSeries.C (-((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) *
        ((avoidLayerGF 0 .g : LaurentSeries ℚ) + (avoidLayerGF 0 .h : LaurentSeries ℚ) +
          (avoidLayerGF 0 .k : LaurentSeries ℚ))) := by
  let z := (PowerSeries.X : PowerSeries ℚ); let g₀ := avoidLayerGF 0 .g
  let h₀ := avoidLayerGF 0 .h; let k₀ := avoidLayerGF 0 .k
  have hq : avoidKernelDenom * avoidBivarGF .h =
      PowerSeries.C (z * (-z * (g₀ + h₀ + k₀))) * PowerSeries.X ^ 2 +
        PowerSeries.C (-z * (z ^ 2 - g₀ - h₀ - k₀ + z ^ 2 * h₀ + z ^ 2 * k₀)) * PowerSeries.X +
        PowerSeries.C (-z * (-z ^ 3 + z * g₀ - z ^ 3 * g₀)) := by
    rw [avoidKernelDenom_mul_avoidBivarGF_h, avoidNumerH_def]
    simp only [z, g₀, h₀, k₀, map_add, map_sub, map_neg, map_mul, map_pow]; ring
  simpa only [z, g₀, h₀, k₀, PowerSeries.coe_neg, PowerSeries.coe_mul, PowerSeries.coe_add] using
    cancel_z_and_bad_factors hq

/-- Cancelled kernel equation for `K(u)` in `(ℚ⸨z⸩)⟦u⟧`: `(u - u₁) K(u) = -z (h₀ + k₀)`. -/
theorem avoidBivarGF_k_laurent_cancelled :
    (PowerSeries.X - PowerSeries.C kernelRootU1) *
        PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) (avoidBivarGF .k) =
      PowerSeries.C (-((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) *
        ((avoidLayerGF 0 .h : LaurentSeries ℚ) + (avoidLayerGF 0 .k : LaurentSeries ℚ))) := by
  let z := (PowerSeries.X : PowerSeries ℚ); let g₀ := avoidLayerGF 0 .g
  let h₀ := avoidLayerGF 0 .h; let k₀ := avoidLayerGF 0 .k
  have hq : avoidKernelDenom * avoidBivarGF .k =
      PowerSeries.C (z * (-z * (h₀ + k₀))) * PowerSeries.X ^ 2 +
        PowerSeries.C (-z * (-h₀ + z ^ 2 * g₀ - k₀ + z ^ 2 * k₀ + z ^ 2 * h₀)) * PowerSeries.X +
        PowerSeries.C (-z * (-z * g₀ + z ^ 3 + z ^ 3 * g₀ + k₀ * z ^ 3 + h₀ * z ^ 3)) := by
    rw [avoidKernelDenom_mul_avoidBivarGF_k, avoidNumerK_def]
    simp only [z, g₀, h₀, k₀, map_add, map_sub, map_neg, map_mul, map_pow]; ring
  simpa only [z, h₀, k₀, PowerSeries.coe_neg, PowerSeries.coe_mul, PowerSeries.coe_add] using
    cancel_z_and_bad_factors hq

private lemma constantCoeff_map_laurent_avoidBivarGF (L : SkewLayer4) :
    PowerSeries.constantCoeff (PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) (avoidBivarGF L)) =
      (avoidLayerGF 0 L : LaurentSeries ℚ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, coeff_avoidBivarGF]

/-- Explicit Laurent formula for the boundary series `g₀(z) = z / u₁(z)`. -/
theorem avoidLayerGF_zero_g_laurent :
    (avoidLayerGF 0 .g : LaurentSeries ℚ) =
      ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) / kernelRootU1 := by
  have hc := congrArg PowerSeries.constantCoeff avoidBivarGF_g_laurent_cancelled
  simp only [map_mul, map_sub, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C,
    constantCoeff_map_laurent_avoidBivarGF, zero_sub] at hc
  rw [eq_div_iff kernelRootU1_ne_zero]; linear_combination -hc

/-- Closed-form sum `1 + g₀ + h₀ + k₀ = (1 - z u₁) / z²` in `ℚ⸨z⸩`. -/
theorem one_add_avoidLayerGF_zero_sum_eq :
    1 + (avoidLayerGF 0 .g : LaurentSeries ℚ) + (avoidLayerGF 0 .h : LaurentSeries ℚ) +
        (avoidLayerGF 0 .k : LaurentSeries ℚ) =
      (1 - ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) * kernelRootU1) /
        ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2 := by
  have hc := congrArg PowerSeries.constantCoeff avoidBivarGF_f_laurent_cancelled
  simp only [map_mul, map_sub, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C,
    constantCoeff_map_laurent_avoidBivarGF, avoidLayerGF_zero_f, PowerSeries.coe_one,
    zero_sub, mul_one] at hc
  rw [eq_div_iff (pow_ne_zero 2 (coe_X_laurent_ne_zero (R := ℚ)))]; linear_combination -hc

/-- Explicit Laurent formula for the boundary series `h₀(z) = (1 - z² - z u₁) / (z u₁)`. -/
theorem avoidLayerGF_zero_h_laurent :
    (avoidLayerGF 0 .h : LaurentSeries ℚ) =
      (1 - ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2 -
        ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) * kernelRootU1) /
        (((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) * kernelRootU1) := by
  have hc := congrArg PowerSeries.constantCoeff avoidBivarGF_h_laurent_cancelled
  simp only [map_mul, map_sub, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C,
    constantCoeff_map_laurent_avoidBivarGF, zero_sub] at hc
  have hsum := (eq_div_iff (pow_ne_zero 2 (coe_X_laurent_ne_zero (R := ℚ)))).mp
    one_add_avoidLayerGF_zero_sum_eq
  rw [eq_div_iff (mul_ne_zero (coe_X_laurent_ne_zero (R := ℚ)) kernelRootU1_ne_zero)]
  linear_combination -((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) * hc + hsum

/-- Explicit Laurent formula for the boundary series `k₀(z) = (1 - z² - z u₁) / (u₁ (u₁ - z))`. -/
theorem avoidLayerGF_zero_k_laurent :
    (avoidLayerGF 0 .k : LaurentSeries ℚ) =
      (1 - ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2 -
        ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) * kernelRootU1) /
        (kernelRootU1 * (kernelRootU1 - ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ))) := by
  have hc := congrArg PowerSeries.constantCoeff avoidBivarGF_k_laurent_cancelled
  simp only [map_mul, map_sub, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C,
    constantCoeff_map_laurent_avoidBivarGF, zero_sub] at hc
  have hh := (eq_div_iff (mul_ne_zero (coe_X_laurent_ne_zero (R := ℚ)) kernelRootU1_ne_zero)).mp
    avoidLayerGF_zero_h_laurent
  rw [eq_div_iff (mul_ne_zero kernelRootU1_ne_zero kernelRootU1_sub_X_ne_zero)]
  linear_combination -kernelRootU1 * hc + hh

/-- Intermediate rational expression in `u₁` and `z` for the boundary sum:
`1 + g₀ + h₀ + k₀ = (u₁ - z² u₁ - z³) / (z u₁ (u₁ - z))`. -/
theorem one_add_avoidLayerGF_zero_sum_eq_mid :
    1 + (avoidLayerGF 0 .g : LaurentSeries ℚ) + (avoidLayerGF 0 .h : LaurentSeries ℚ) +
        (avoidLayerGF 0 .k : LaurentSeries ℚ) =
      (kernelRootU1 - ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2 * kernelRootU1 -
        ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ 3) /
        (((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) * kernelRootU1 *
          (kernelRootU1 - ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ))) := by
  have hz := coe_X_laurent_ne_zero (R := ℚ); have hu1 := kernelRootU1_ne_zero
  have huz := kernelRootU1_sub_X_ne_zero
  rw [avoidLayerGF_zero_g_laurent, avoidLayerGF_zero_h_laurent, avoidLayerGF_zero_k_laurent]
  field_simp; ring

/-- The level-`0` generating function `avoidLevelGF 0` equals the step-length even series
`skewAvoidEvenSeries = S(z²)`. -/
theorem avoidLevelGF_zero_eq_skewAvoidEvenSeries : avoidLevelGF 0 = skewAvoidEvenSeries := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [avoidLevelGF_eq_sum_layers 0, avoidLayerGF_zero_f, PowerSeries.coe_add, PowerSeries.coe_add,
    PowerSeries.coe_add, PowerSeries.coe_one, one_add_avoidLayerGF_zero_sum_eq,
    one_sub_X_mul_kernelRootU1_div_X_sq]

/-- Cancelled equation for the total bivariate generating function `(F + G + H + K)(u)` in
`(ℚ⸨z⸩)⟦u⟧`: `(u - u₁) (F + G + H + K)(u) = -u₁ (1 - z u₁) / z²`. -/
theorem avoidTotalBivarGF_laurent_cancelled :
    (PowerSeries.X - PowerSeries.C kernelRootU1) *
        PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) avoidTotalBivarGF =
      PowerSeries.C (-kernelRootU1 *
        (1 - ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) * kernelRootU1) /
          ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2) := by
  let z : LaurentSeries ℚ := ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ)
  have hz : z ≠ 0 := coe_X_laurent_ne_zero
  have hsum := (eq_div_iff (pow_ne_zero 2 hz)).mp one_add_avoidLayerGF_zero_sum_eq
  have hg0 := (eq_div_iff kernelRootU1_ne_zero).mp avoidLayerGF_zero_g_laurent
  have hf_cancel : (PowerSeries.X - PowerSeries.C kernelRootU1) *
      PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) (avoidBivarGF .f) =
      PowerSeries.C (-kernelRootU1) := by
    have hCz : (PowerSeries.C z : PowerSeries (LaurentSeries ℚ)) ≠ 0 := fun h0 ↦
      hz (by simpa using congrArg PowerSeries.constantCoeff h0)
    have hRHS : z ^ 2 * (avoidLayerGF 0 .g : LaurentSeries ℚ) +
        z ^ 2 * (avoidLayerGF 0 .h : LaurentSeries ℚ) +
        z ^ 2 * (avoidLayerGF 0 .k : LaurentSeries ℚ) - 1 + z ^ 2 = z * (-kernelRootU1) := by
      linear_combination hsum
    have hf0 := avoidBivarGF_f_laurent_cancelled
    change PowerSeries.C z * (PowerSeries.X - PowerSeries.C kernelRootU1) *
        PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) (avoidBivarGF .f) =
      PowerSeries.C (z ^ 2 * (avoidLayerGF 0 .g : LaurentSeries ℚ) +
        z ^ 2 * (avoidLayerGF 0 .h : LaurentSeries ℚ) +
        z ^ 2 * (avoidLayerGF 0 .k : LaurentSeries ℚ) - 1 + z ^ 2) at hf0
    rw [hRHS, map_mul] at hf0
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show PowerSeries.C z *
      ((PowerSeries.X - PowerSeries.C kernelRootU1) *
        PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) (avoidBivarGF .f) -
        PowerSeries.C (-kernelRootU1)) = 0 by linear_combination hf0)).resolve_left hCz)
  rw [avoidTotalBivarGF_eq_sum_layers, map_add, map_add, map_add, mul_add, mul_add, mul_add,
    hf_cancel, avoidBivarGF_g_laurent_cancelled, avoidBivarGF_h_laurent_cancelled,
    avoidBivarGF_k_laurent_cancelled, ← map_add, ← map_add, ← map_add]
  congr 1; rw [eq_div_iff (pow_ne_zero 2 hz)]; apply mul_left_cancel₀ kernelRootU1_ne_zero
  have hcub : -kernelRootU1 ^ 2 + z * kernelRootU1 ^ 3 + 2 * z * kernelRootU1 -
      kernelRootU1 ^ 2 * z ^ 2 - kernelRootU1 * z ^ 3 - z ^ 4 = 0 := kernelRootU1_eq
  linear_combination -2 * z * kernelRootU1 * hsum + z ^ 3 * hg0 - hcub

/-- Explicit inverse-factor formula for the total bivariate generating function `(F + G + H + K)(u)`
in `(ℚ⸨z⸩)⟦u⟧` via `invSubKernelRootU1`. -/
theorem avoidTotalBivarGF_laurent_eq :
    PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) avoidTotalBivarGF =
      PowerSeries.C (-kernelRootU1 *
        (1 - ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) * kernelRootU1) /
          ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2) *
        PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) invSubKernelRootU1 := by
  have hi := invSubKernelRootU1_mul_X_sub_C
  calc PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) avoidTotalBivarGF
      = ((PowerSeries.X - PowerSeries.C kernelRootU1) *
          PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) avoidTotalBivarGF) *
          PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) invSubKernelRootU1 := by
          linear_combination -PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) avoidTotalBivarGF * hi
    _ = _ := by rw [avoidTotalBivarGF_laurent_cancelled]

/-- **Generating function for `up--down--left`-avoiding skew Dyck paths ending at level `k`**:
in `ℚ⸨z⸩`, `(avoidLevelGF k : LaurentSeries ℚ) = (1 - z u₁) / (z² u₁^k)`. -/
theorem avoidLevelGF_laurent_eq (k : ℕ) :
    (avoidLevelGF k : LaurentSeries ℚ) =
      (1 - ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) * kernelRootU1) /
        (((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2 * kernelRootU1 ^ k) := by
  induction k with
  | zero => rw [pow_zero, mul_one, avoidLevelGF_zero_eq_skewAvoidEvenSeries,
      one_sub_X_mul_kernelRootU1_div_X_sq]
  | succ k ih =>
    have hc := congrArg (PowerSeries.coeff (k + 1)) avoidTotalBivarGF_laurent_cancelled
    rw [sub_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_avoidTotalBivarGF,
      coeff_avoidTotalBivarGF, PowerSeries.coeff_C,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), sub_eq_zero] at hc
    change (avoidLevelGF k : LaurentSeries ℚ) =
      kernelRootU1 * (avoidLevelGF (k + 1) : LaurentSeries ℚ) at hc
    rw [(eq_div_iff kernelRootU1_ne_zero).mpr ((mul_comm _ _).trans hc.symm), ih, div_div,
      mul_assoc, ← pow_succ]

/-- **Geometric skew Dyck path level-`k` generating function**: the generating function of 2D
skew Dyck lattice walks in `ℤ × ℤ` avoiding `[.up, .down, .left]` and ending at height `k` equals
`(1 - z u₁) / (z² u₁^k)` in `ℚ⸨z⸩`. -/
theorem avoidGeomLevelGF_laurent_eq (k : ℕ) :
    (avoidGeomLevelGF k : LaurentSeries ℚ) =
      (1 - ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) * kernelRootU1) /
        (((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2 * kernelRootU1 ^ k) := by
  rw [avoidGeomLevelGF_eq_avoidLevelGF, avoidLevelGF_laurent_eq]

/-! ### 4. Root-characterization counterexample, repaired uniqueness, and OEIS A128729 bridge -/

private noncomputable def laurentMapHom {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    LaurentSeries R →+* LaurentSeries S :=
  { toFun := fun f ↦ f.map φ, map_one' := HahnSeries.map_one φ.toMonoidWithZeroHom,
    map_zero' := HahnSeries.map_zero φ.toZeroHom, map_add' := fun _ _ ↦
      HahnSeries.map_add φ.toAddMonoidHom, map_mul' := fun _ _ ↦
      HahnSeries.map_mul φ.toNonUnitalRingHom }
private lemma laurentMapHom_coe {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (f : PowerSeries R) : laurentMapHom φ (f : LaurentSeries R) =
      ((PowerSeries.map φ f : PowerSeries S) : LaurentSeries S) := by
  ext (n | n)
  · rw [Int.ofNat_eq_natCast]; change φ ((f : LaurentSeries R).coeff (n : ℕ)) =
      ((PowerSeries.map φ f : PowerSeries S) : LaurentSeries S).coeff (n : ℕ)
    rw [LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
      PowerSeries.coeff_map]
  · change φ ((f : LaurentSeries R).coeff (Int.negSucc n)) = _
    simp only [PowerSeries.coeff_coe, Int.negSucc_lt_zero, ↓reduceIte, map_zero]

/-- **Counterexample to selecting `u₁` by real Laurent coefficients**: over `ℂ⸨z⸩`, the second
kernel root `u₂` satisfies the kernel cubic `-u² + z u³ + 2 z u - u² z² - u z³ - z⁴ = 0`, has
purely real Laurent coefficients (`im = 0` at every exponent `n : ℤ`), is distinct from `u₁`, and
fails to produce the level-`0` generating function `(1 - z u) / z² = f₀ + g₀ + h₀ + k₀`. -/
theorem exists_real_coeff_kernelCubic_root_ne_u1 :
    ∃ u : LaurentSeries ℂ,
      -u ^ 2 + ((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) * u ^ 3 +
          2 * ((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) * u -
          u ^ 2 * ((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) ^ 2 -
          u * ((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) ^ 3 -
          ((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) ^ 4 = 0 ∧
        (∀ n : ℤ, (u.coeff n).im = 0) ∧ u ≠ kernelRootU1.map (Rat.castHom ℂ) ∧
        (1 - ((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) * u) /
            ((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) ^ 2 ≠
          ((PowerSeries.map (Rat.castHom ℂ) (avoidLevelGF 0) : PowerSeries ℂ) :
            LaurentSeries ℂ) := by
  let u₂C : PowerSeries ℂ := PowerSeries.map (Rat.castHom ℂ) kernelRootU2
  refine ⟨(u₂C : LaurentSeries ℂ), ?_, ?_, ?_, ?_⟩
  · have h2 := congrArg (HahnSeries.ofPowerSeries ℤ ℂ)
      (congrArg (PowerSeries.map (Rat.castHom ℂ)) kernelRootU2_eq)
    simpa only [u₂C, map_zero, map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat,
      PowerSeries.map_X, PowerSeries.coe_zero, PowerSeries.coe_sub, PowerSeries.coe_add,
      PowerSeries.coe_neg, PowerSeries.coe_mul, PowerSeries.coe_pow] using h2
  · rintro (k | k) <;> [simp [Int.ofNat_eq_natCast, LaurentSeries.coeff_coe_powerSeries, u₂C];
      simp [PowerSeries.coeff_coe]]
  · intro heq; have hc := congrArg (fun x : LaurentSeries ℂ ↦ x.coeff (-1)) heq
    simp [PowerSeries.coeff_coe] at hc
  · intro hgf
    have hmul := (div_eq_iff (pow_ne_zero 2 (coe_X_laurent_ne_zero (R := ℂ)))).mp hgf
    have hcoe : ((1 - PowerSeries.X * u₂C : PowerSeries ℂ) : LaurentSeries ℂ) =
        ((PowerSeries.map (Rat.castHom ℂ) (avoidLevelGF 0) * PowerSeries.X ^ 2 :
          PowerSeries ℂ) : LaurentSeries ℂ) := by
      simpa only [PowerSeries.coe_sub, PowerSeries.coe_one, PowerSeries.coe_mul,
        PowerSeries.coe_pow] using hmul
    have hc0 := congrArg PowerSeries.constantCoeff (HahnSeries.ofPowerSeries_injective hcoe)
    simp at hc0

/-- **Unique characterization of `u₁` over any characteristic-zero field `K`**: a Laurent series
`u : K⸨z⸩` satisfies both the kernel cubic `-u² + z u³ + 2 z u - u² z² - u z³ - z⁴ = 0` and
bivariate power-series invertibility of `X - C u` around `(0, 0)` if and only if `u` is the image
of `kernelRootU1`. -/
theorem eq_kernelRootU1_iff_bivariate_inv {K : Type*} [Field K] [CharZero K]
    (u : LaurentSeries K) :
    (-u ^ 2 + ((PowerSeries.X : PowerSeries K) : LaurentSeries K) * u ^ 3 +
          2 * ((PowerSeries.X : PowerSeries K) : LaurentSeries K) * u -
          u ^ 2 * ((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ 2 -
          u * ((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ 3 -
          ((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ 4 = 0 ∧
        ∃ g : PowerSeries (PowerSeries K),
          (PowerSeries.X - PowerSeries.C u) *
            PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) g = 1) ↔
      u = kernelRootU1.map (Rat.castHom K) := by
  refine ⟨fun ⟨hu, hg⟩ ↦ ?_, ?_⟩
  · rcases eq_u1_or_u2_or_u3_of_kernelCubic hu with rfl | rfl | rfl
    · rfl
    · exact absurd hg not_exists_bivariate_inv_X_sub_C_kernelRootU2
    · exact absurd hg not_exists_bivariate_inv_X_sub_C_kernelRootU3
  · rintro rfl
    refine ⟨?_, PowerSeries.map (PowerSeries.map (Rat.castHom K)) invSubKernelRootU1, ?_⟩
    · have hc := congrArg (laurentMapHom (Rat.castHom K)) kernelRootU1_eq
      have hz : laurentMapHom (Rat.castHom K)
          ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) =
          ((PowerSeries.X : PowerSeries K) : LaurentSeries K) := by
        rw [laurentMapHom_coe, PowerSeries.map_X]
      have hu1 : laurentMapHom (Rat.castHom K) kernelRootU1 =
          kernelRootU1.map (Rat.castHom K) := rfl
      simpa only [map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat, map_zero, hz, hu1]
        using hc
    · have hi := congrArg (PowerSeries.map (laurentMapHom (Rat.castHom K)))
        invSubKernelRootU1_mul_X_sub_C
      simp only [map_mul, map_sub, PowerSeries.map_X, PowerSeries.map_C, map_one] at hi
      refine Eq.trans ?_ hi; congr 1; ext k; simp only [PowerSeries.coeff_map, ← laurentMapHom_coe]

/-- **Combinatorial identification of `skewAvoidHalfSeries` (OEIS A128729)**: the `n`-th
coefficient of `skewAvoidHalfSeries` equals the number `skewDyckAvoidSeq n` of `up--down--left`-
avoiding skew Dyck excursions of semilength `n`. -/
@[grind =] theorem coeff_skewAvoidHalfSeries_eq_skewDyckAvoidSeq (n : ℕ) :
    PowerSeries.coeff n skewAvoidHalfSeries = (skewDyckAvoidSeq n : ℚ) := by
  rw [← coeff_two_mul_skewAvoidEvenSeries, ← avoidLevelGF_zero_eq_skewAvoidEvenSeries,
    coeff_avoidLevelGF, ← skewDyckAvoidSeq_def]

/-- The formal power series `∑_{n ≥ 0} skewDyckAvoidSeq n · Z^n` equals `skewAvoidHalfSeries`. -/
theorem mk_skewDyckAvoidSeq_eq_skewAvoidHalfSeries :
    PowerSeries.mk (fun n ↦ (skewDyckAvoidSeq n : ℚ)) = skewAvoidHalfSeries := by
  ext n; simp [coeff_skewAvoidHalfSeries_eq_skewDyckAvoidSeq]

/-- **OEIS A128729 cubic equation** satisfied directly by the combinatorial excursion generating
function `S(Z) = ∑_{n ≥ 0} skewDyckAvoidSeq n · Z^n`. -/
theorem mk_skewDyckAvoidSeq_cubic :
    let S : PowerSeries ℚ := PowerSeries.mk fun n ↦ (skewDyckAvoidSeq n : ℚ)
    PowerSeries.X ^ 2 * S ^ 3 - PowerSeries.X * (2 - PowerSeries.X) * S ^ 2 +
      (1 - PowerSeries.X ^ 2) * S - 1 + PowerSeries.X + PowerSeries.X ^ 2 = 0 := by
  dsimp only; rw [mk_skewDyckAvoidSeq_eq_skewAvoidHalfSeries]; exact skewAvoidHalfSeries_cubic

/-- **Fourth-order polynomial linear recurrence in `ℤ`** for the excursion counts
`s_n = skewDyckAvoidSeq n` (OEIS A128729) for all `n : ℕ`. -/
theorem skewDyckAvoidSeq_recurrence (n : ℕ) :
    -44 * (n : ℤ) * (n + 1) * (skewDyckAvoidSeq n : ℤ) -
      2 * (n + 1) * (10 * (n : ℤ) - 7) * (skewDyckAvoidSeq (n + 1) : ℤ) +
      3 * (115 + 106 * (n : ℤ) + 23 * (n : ℤ) ^ 2) * (skewDyckAvoidSeq (n + 2) : ℤ) -
      32 * ((n : ℤ) + 4) * ((n : ℤ) + 3) * (skewDyckAvoidSeq (n + 3) : ℤ) +
      4 * ((n : ℤ) + 5) * ((n : ℤ) + 4) * (skewDyckAvoidSeq (n + 4) : ℤ) = 0 := by
  have hq := skewAvoidHalfSeries_coeff_recurrence n
  simp only [coeff_skewAvoidHalfSeries_eq_skewDyckAvoidSeq] at hq; exact_mod_cast hq

/-- Exact count of `up--down--left`-avoiding skew Dyck excursions of semilength `5`. -/
theorem skewDyckAvoidSeq_five : skewDyckAvoidSeq 5 = 71 := by
  exact_mod_cast (coeff_skewAvoidHalfSeries_eq_skewDyckAvoidSeq 5).symm.trans
    coeff_five_skewAvoidHalfSeries
/-- Exact count of `up--down--left`-avoiding skew Dyck excursions of semilength `6`. -/
theorem skewDyckAvoidSeq_six : skewDyckAvoidSeq 6 = 262 := by
  exact_mod_cast (coeff_skewAvoidHalfSeries_eq_skewDyckAvoidSeq 6).symm.trans
    coeff_six_skewAvoidHalfSeries
/-- Exact count of `up--down--left`-avoiding skew Dyck excursions of semilength `7`. -/
theorem skewDyckAvoidSeq_seven : skewDyckAvoidSeq 7 = 994 := by
  exact_mod_cast (coeff_skewAvoidHalfSeries_eq_skewDyckAvoidSeq 7).symm.trans
    coeff_seven_skewAvoidHalfSeries
/-- Exact count of `up--down--left`-avoiding skew Dyck excursions of semilength `8`. -/
theorem skewDyckAvoidSeq_eight : skewDyckAvoidSeq 8 = 3852 := by
  exact_mod_cast (coeff_skewAvoidHalfSeries_eq_skewDyckAvoidSeq 8).symm.trans
    coeff_eight_skewAvoidHalfSeries

end Papers.arxiv_2203_10516
