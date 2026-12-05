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

/-!
# Refined Kernel Method for Skew Dyck Paths Counting Up--Down--Red Subwords

This module formalizes the `t`-refined kernel-method derivation counting partial and full skew Dyck
paths according to length `z`, ending height `u`, and the number `t` of contiguous
`up--down--red` (`up--down--left`) configurations (`arXiv:2203.10516v1`, Section 3).

## Main declarations

* `skewWalkPoly`, `skewLevelPoly`, `skewGeomLevelPoly`,
  `skewGeomLevelPoly_eq_skewLevelPoly`, `coeff_skewWalkPoly`,
  `coeff_skewLevelPoly`, `skewLevelPoly_eq_sum_layers`: refined
  `up--down--red` counting polynomials in `ℚ[t]` across the red-black, geometric, and 4-layer
  models.
* `Papers.arxiv_2203_10516.refinedLayerGF`, `Papers.arxiv_2203_10516.refinedLevelGF`,
  `Papers.arxiv_2203_10516.refinedLayerGF_zero_f`, `Papers.arxiv_2203_10516.refinedLayerGF_succ_f`,
  `Papers.arxiv_2203_10516.refinedLayerGF_g`, `Papers.arxiv_2203_10516.refinedLayerGF_h`,
  `refinedLayerGF_k`: layer series in `(ℚ[t])⟦z⟧` and exact `t`-refined recursions.
* `Papers.arxiv_2203_10516.refinedBivarGF`, `Papers.arxiv_2203_10516.refinedTotalBivarGF`,
  `Papers.arxiv_2203_10516.refinedBivarGF_f_eq`, `Papers.arxiv_2203_10516.refinedBivarGF_g_eq`,
  `Papers.arxiv_2203_10516.refinedBivarGF_h_eq`, `Papers.arxiv_2203_10516.refinedBivarGF_k_eq`,
  `refinedKernelDenom`, `refinedNumerF`, `refinedNumerG`,
  `Papers.arxiv_2203_10516.refinedNumerH`, `Papers.arxiv_2203_10516.refinedNumerK`,
  `Papers.arxiv_2203_10516.refinedKernelDenom_mul_refinedBivarGF_f`,
  `Papers.arxiv_2203_10516.refinedKernelDenom_mul_refinedBivarGF_g`,
  `Papers.arxiv_2203_10516.refinedKernelDenom_mul_refinedBivarGF_h`,
  `refinedKernelDenom_mul_refinedBivarGF_k`: bivariate functional equations and
  algebraic elimination over the refined kernel cubic.
* `refinedNumerF_factorization`, `refinedNumerG_factorization`,
  `refinedNumerH_factorization`, `refinedNumerK_factorization`,
  `kernelRootU1Refined_ne_zero`, `kernelRootU1Refined_add_sub_ne_zero`,
  `invSubKernelRootU1Refined`, `invSubKernelRootU1Refined_mul_X_sub_C`,
  `refinedBivarGF_f_laurent_eq`, `refinedBivarGF_g_laurent_eq`,
  `refinedBivarGF_h_laurent_eq`, `refinedBivarGF_k_laurent_eq`:
  factorization and cancellation of `(u - u₂)(u - u₃)`.
* `refinedLayerGF_zero_g_laurent`, `refinedLayerGF_zero_h_laurent`,
  `Papers.arxiv_2203_10516.refinedLayerGF_zero_k_laurent`,
  `Papers.arxiv_2203_10516.one_add_refinedLayerGF_zero_sum_eq_mid`,
  `Papers.arxiv_2203_10516.one_add_refinedLayerGF_zero_sum_eq`,
  `Papers.arxiv_2203_10516.refinedTotalBivarGF_laurent_eq_mid`,
  `refinedTotalBivarGF_laurent_eq`, `refinedLevelGF_laurent_eq`:
  closed forms for `g₀, h₀, k₀`, `1 + g₀ + h₀ + k₀`, `F + G + H + K`, and `[u^k](F + G + H + K)`.
* `Papers.arxiv_2203_10516.refinedLevelGF_zero_eq_skewRefinedEvenSeries`,
  `Papers.arxiv_2203_10516.coeff_skewRefinedHalfSeries_eq_skewLevelPoly`,
  `Papers.arxiv_2203_10516.coeff_coeff_skewRefinedHalfSeries_eq_card`,
  `skewLevelPoly_zero_zero` through `skewLevelPoly_twelve_zero`,
  `mk_skewLevelPoly_even_zero_cubic`: combinatorial identification with OEIS A128728,
  initial refined excursion polynomials, and cubic equation on the combinatorial series.

## Source correspondence

* Section 3 (`main.tex`, `arXiv:2203.10516v1`, lines 472–553).
-/

@[expose] public section

namespace Papers.arxiv_2203_10516

open scoped Polynomial PowerSeries LaurentSeries

/-! ### 1. Refined `up--down--red` counting polynomials and layer generating functions -/

/-- Refined polynomial in `ℚ[t]` counting partial skew Dyck paths of length `m` ending at height
`n` in automaton layer `L`, weighted by `t ^ countUDL`. -/
noncomputable def skewWalkPoly (m n : ℕ) (L : SkewLayer4) : Polynomial ℚ :=
  ∑ c ∈ Finset.range (m + 1), Polynomial.C (skewWalkCount m n L c : ℚ) * Polynomial.X ^ c

theorem skewWalkPoly_def (m n : ℕ) (L : SkewLayer4) :
    skewWalkPoly m n L =
      ∑ c ∈ Finset.range (m + 1), Polynomial.C (skewWalkCount m n L c : ℚ) * Polynomial.X ^ c := rfl

@[simp, grind =]
theorem coeff_skewWalkPoly (m n : ℕ) (L : SkewLayer4) (c : ℕ) :
    (skewWalkPoly m n L).coeff c = (skewWalkCount m n L c : ℚ) := by
  rw [skewWalkPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hc : c ≤ m
  · rw [Finset.sum_ite_eq (Finset.range (m + 1)) c]; simp [Finset.mem_range, Nat.lt_succ_of_le hc]
  · rw [Finset.sum_eq_zero (fun i hi ↦ ite_eq_right_iff.mpr fun _ ↦ by
        rw [Finset.mem_range] at hi; omega),
      skewWalkCount_eq_zero_of_lt m n L (by omega), Nat.cast_zero]

/-- Refined polynomial in `ℚ[t]` counting red-black partial skew Dyck paths of length `m` ending at
height `k`, weighted by `t ^ countUDL`. -/
noncomputable def skewLevelPoly (m k : ℕ) : Polynomial ℚ :=
  ∑ p : PartialSkewDyckPath m k, Polynomial.X ^ countUDL p.1

theorem skewLevelPoly_def (m k : ℕ) :
    skewLevelPoly m k = ∑ p : PartialSkewDyckPath m k, Polynomial.X ^ countUDL p.1 := rfl

/-- Refined polynomial in `ℚ[t]` counting geometric 2D skew Dyck paths of length `m` ending at
height `k`, weighted by `t ^ countGeomUDL`. -/
noncomputable def skewGeomLevelPoly (m k : ℕ) : Polynomial ℚ :=
  ∑ p : GeometricSkewDyckPath m k, Polynomial.X ^ countGeomUDL p.1

theorem skewGeomLevelPoly_def (m k : ℕ) :
    skewGeomLevelPoly m k = ∑ p : GeometricSkewDyckPath m k, Polynomial.X ^ countGeomUDL p.1 := rfl

/-- Equality of refined counting polynomials between the geometric 2D lattice model and the
red-black Dyck model. -/
theorem skewGeomLevelPoly_eq_skewLevelPoly (m k : ℕ) :
    skewGeomLevelPoly m k = skewLevelPoly m k := by
  rw [skewGeomLevelPoly_def, skewLevelPoly_def]
  exact Fintype.sum_equiv (geometricSkewDyckPathEquiv m k) _ _ fun p ↦ by
    rw [countUDL_geometricSkewDyckPathEquiv]

@[simp, grind =]
theorem coeff_skewLevelPoly (m k c : ℕ) :
    (skewLevelPoly m k).coeff c =
      (Fintype.card { p : PartialSkewDyckPath m k // countUDL p.1 = c } : ℚ) := by
  classical
  rw [skewLevelPoly_def, Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_X_pow]
  have hsum : (∑ x : PartialSkewDyckPath m k, if c = countUDL x.1 then (1 : ℚ) else 0) =
      ((Finset.univ.filter fun p : PartialSkewDyckPath m k ↦ countUDL p.1 = c).card : ℚ) := by
    rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp_all
  rw [hsum, Fintype.card_of_subtype
    (Finset.univ.filter fun p : PartialSkewDyckPath m k ↦ countUDL p.1 = c) (by simp)]

/-- Decomposition of the refined level polynomial across the four automaton layers. -/
theorem skewLevelPoly_eq_sum_layers (m k : ℕ) :
    skewLevelPoly m k = ∑ L : SkewLayer4, skewWalkPoly m k L := by
  ext c; rw [coeff_skewLevelPoly, Polynomial.finsetSum_coeff]
  simp only [coeff_skewWalkPoly, ← Nat.cast_sum, sum_skewWalkCount_layer]

/-- Vanishing of the refined excursion polynomial at odd walk lengths `2 * n + 1`. -/
@[simp, grind =]
theorem skewLevelPoly_odd_zero (n : ℕ) : skewLevelPoly (2 * n + 1) 0 = 0 := by
  rw [skewLevelPoly_eq_sum_layers]; refine Finset.sum_eq_zero fun L _ ↦ ?_
  ext c; simp [skewWalkCount_odd_zero]

/-- Generating function `f_n(z, t), g_n(z, t), h_n(z, t), k_n(z, t) ∈ (ℚ[t])⟦z⟧` of partial skew
Dyck paths ending at height `n` in layer `L`. -/
noncomputable def refinedLayerGF (n : ℕ) (L : SkewLayer4) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun m ↦ skewWalkPoly m n L

theorem refinedLayerGF_def (n : ℕ) (L : SkewLayer4) :
    refinedLayerGF n L = PowerSeries.mk fun m ↦ skewWalkPoly m n L := rfl

@[simp, grind =]
theorem coeff_refinedLayerGF (m n : ℕ) (L : SkewLayer4) :
    PowerSeries.coeff m (refinedLayerGF n L) = skewWalkPoly m n L := PowerSeries.coeff_mk _ _

/-- Generating function in `(ℚ[t])⟦z⟧` of all partial skew Dyck paths ending at height `k`. -/
noncomputable def refinedLevelGF (k : ℕ) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun m ↦ skewLevelPoly m k

theorem refinedLevelGF_def (k : ℕ) :
    refinedLevelGF k = PowerSeries.mk fun m ↦ skewLevelPoly m k := rfl

@[simp, grind =]
theorem coeff_refinedLevelGF (m k : ℕ) :
    PowerSeries.coeff m (refinedLevelGF k) = skewLevelPoly m k := PowerSeries.coeff_mk _ _

/-- Decomposition of `refinedLevelGF k` as the sum over the four automaton layers. -/
theorem refinedLevelGF_eq_sum_layers (k : ℕ) :
    refinedLevelGF k = ∑ L : SkewLayer4, refinedLayerGF k L := by
  apply PowerSeries.ext; intro m; simp [skewLevelPoly_eq_sum_layers]

private lemma skewWalkPoly_zero_zero_f : skewWalkPoly 0 0 .f = 1 := by
  ext c; rcases c with _ | c
  · simp
  · rw [coeff_skewWalkPoly, skewWalkCount_zero_eq_zero (Or.inr (Or.inr (Nat.succ_ne_zero c))),
      Nat.cast_zero, Polynomial.coeff_one, ite_eq_right_iff.mpr fun h ↦ by omega]

private lemma skewWalkPoly_zero_eq_zero (n : ℕ) (L : SkewLayer4) (h : n ≠ 0 ∨ L ≠ .f) :
    skewWalkPoly 0 n L = 0 := by
  ext c; rw [coeff_skewWalkPoly, skewWalkCount_zero_eq_zero (h.imp_right Or.inl), Nat.cast_zero,
    Polynomial.coeff_zero]

/-- Boundary generating function `f₀(z, t) = 1` in layer `.f` at height `0`. -/
@[simp, grind =]
theorem refinedLayerGF_zero_f : refinedLayerGF 0 .f = 1 := by
  apply PowerSeries.ext; intro m; rcases m with _ | m
  · simp [skewWalkPoly_zero_zero_f]
  · rw [coeff_refinedLayerGF, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)]; ext c; simp

/-- Refined level recursion `f_{n+1} = z f_n + z g_n + z h_n` in `(ℚ[t])⟦z⟧`. -/
theorem refinedLayerGF_succ_f (n : ℕ) :
    refinedLayerGF (n + 1) .f =
      PowerSeries.X * refinedLayerGF n .f + PowerSeries.X * refinedLayerGF n .g +
        PowerSeries.X * refinedLayerGF n .h := by
  apply PowerSeries.ext; intro m; rcases m with _ | m
  · simp [skewWalkPoly_zero_eq_zero (n + 1) .f (Or.inl (Nat.succ_ne_zero n))]
  · simp only [map_add, coeff_refinedLayerGF, PowerSeries.coeff_succ_X_mul]
    ext c; simp [skewWalkCount_succ_succ_f]

/-- Refined level recursion `g_n = z f_{n+1}` in `(ℚ[t])⟦z⟧`. -/
theorem refinedLayerGF_g (n : ℕ) :
    refinedLayerGF n .g = PowerSeries.X * refinedLayerGF (n + 1) .f := by
  apply PowerSeries.ext; intro m; rcases m with _ | m
  · simp [skewWalkPoly_zero_eq_zero n .g (Or.inr (by decide))]
  · simp only [coeff_refinedLayerGF, PowerSeries.coeff_succ_X_mul]
    ext c; simp [skewWalkCount_succ_g]

/-- Refined level recursion `h_n = z g_{n+1} + z h_{n+1} + z k_{n+1}` in `(ℚ[t])⟦z⟧`. -/
theorem refinedLayerGF_h (n : ℕ) :
    refinedLayerGF n .h =
      PowerSeries.X * refinedLayerGF (n + 1) .g + PowerSeries.X * refinedLayerGF (n + 1) .h +
        PowerSeries.X * refinedLayerGF (n + 1) .k := by
  apply PowerSeries.ext; intro m; rcases m with _ | m
  · simp [skewWalkPoly_zero_eq_zero n .h (Or.inr (by decide))]
  · simp only [map_add, coeff_refinedLayerGF, PowerSeries.coeff_succ_X_mul]
    ext c; simp [skewWalkCount_succ_h]

/-- Refined level recursion `k_n = z t g_{n+1} + z h_{n+1} + z k_{n+1}` in `(ℚ[t])⟦z⟧`, where the
magenta transition `.g → .k` carries weight `t`. -/
theorem refinedLayerGF_k (n : ℕ) :
    refinedLayerGF n .k =
      PowerSeries.X * PowerSeries.C Polynomial.X * refinedLayerGF (n + 1) .g +
        PowerSeries.X * refinedLayerGF (n + 1) .h +
        PowerSeries.X * refinedLayerGF (n + 1) .k := by
  apply PowerSeries.ext; intro m; rcases m with _ | m
  · rw [coeff_refinedLayerGF, skewWalkPoly_zero_eq_zero n .k (Or.inr (by decide)),
      mul_assoc PowerSeries.X]; simp
  · rw [mul_assoc PowerSeries.X]
    simp only [map_add, coeff_refinedLayerGF, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    ext c; rcases c with _ | c
    · simp [skewWalkCount_succ_k_zero]
    · simp [Polynomial.coeff_X_mul, skewWalkCount_succ_k_succ]

/-! ### 2. Trivariate generating functions `F(u), G(u), H(u), K(u)` and linear system -/

/-- Bivariate layer generating function `F(u), G(u), H(u), K(u) ∈ ((ℚ[t])⟦z⟧)⟦u⟧` summing
`refinedLayerGF n L * u ^ n` over all ending heights `n ≥ 0`. -/
noncomputable def refinedBivarGF (L : SkewLayer4) : PowerSeries (PowerSeries (Polynomial ℚ)) :=
  PowerSeries.mk fun n ↦ refinedLayerGF n L

theorem refinedBivarGF_def (L : SkewLayer4) :
    refinedBivarGF L = PowerSeries.mk fun n ↦ refinedLayerGF n L := rfl

@[simp, grind =]
theorem coeff_refinedBivarGF (n : ℕ) (L : SkewLayer4) :
    PowerSeries.coeff n (refinedBivarGF L) = refinedLayerGF n L := PowerSeries.coeff_mk _ _

@[simp, grind =]
theorem constantCoeff_refinedBivarGF (L : SkewLayer4) :
    PowerSeries.constantCoeff (refinedBivarGF L) = refinedLayerGF 0 L := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_refinedBivarGF]

/-- Triple generating function `F(u) + G(u) + H(u) + K(u) ∈ ((ℚ[t])⟦z⟧)⟦u⟧` counting all partial
skew Dyck paths by ending height `u`, walk length `z`, and `up--down--red` count `t`. -/
noncomputable def refinedTotalBivarGF : PowerSeries (PowerSeries (Polynomial ℚ)) :=
  PowerSeries.mk refinedLevelGF

theorem refinedTotalBivarGF_def : refinedTotalBivarGF = PowerSeries.mk refinedLevelGF := rfl

@[simp, grind =]
theorem coeff_refinedTotalBivarGF (k : ℕ) :
    PowerSeries.coeff k refinedTotalBivarGF = refinedLevelGF k := PowerSeries.coeff_mk _ _

/-- Decomposition of `refinedTotalBivarGF` across the four automaton layers. -/
theorem refinedTotalBivarGF_eq_sum_layers :
    refinedTotalBivarGF = ∑ L : SkewLayer4, refinedBivarGF L := by
  apply PowerSeries.ext; intro k; simp [refinedLevelGF_eq_sum_layers]

/-- Functional equation `F(u) = 1 + z u F(u) + z u G(u) + z u H(u)` in `((ℚ[t])⟦z⟧)⟦u⟧`. -/
theorem refinedBivarGF_f_eq :
    refinedBivarGF .f =
      1 + PowerSeries.C PowerSeries.X * PowerSeries.X * refinedBivarGF .f +
        PowerSeries.C PowerSeries.X * PowerSeries.X * refinedBivarGF .g +
        PowerSeries.C PowerSeries.X * PowerSeries.X * refinedBivarGF .h := by
  have hcomm (P : PowerSeries (PowerSeries (Polynomial ℚ))) :
      PowerSeries.C PowerSeries.X * PowerSeries.X * P =
        PowerSeries.X * (PowerSeries.C PowerSeries.X * P) := by ring
  rw [hcomm (refinedBivarGF .f), hcomm (refinedBivarGF .g), hcomm (refinedBivarGF .h)]
  apply PowerSeries.ext; intro n; rcases n with _ | n <;> simp [refinedLayerGF_succ_f]

/-- Functional equation `u G(u) = z F(u) - z` in `((ℚ[t])⟦z⟧)⟦u⟧`. -/
theorem refinedBivarGF_g_eq :
    PowerSeries.X * refinedBivarGF .g =
      PowerSeries.C PowerSeries.X * refinedBivarGF .f - PowerSeries.C PowerSeries.X := by
  apply PowerSeries.ext; intro n; rcases n with _ | n <;> simp [refinedLayerGF_g]

/-- Functional equation `u H(u) = z G(u) - z g₀ + z H(u) - z h₀ + z K(u) - z k₀` in
`((ℚ[t])⟦z⟧)⟦u⟧`. -/
theorem refinedBivarGF_h_eq :
    PowerSeries.X * refinedBivarGF .h =
      PowerSeries.C PowerSeries.X * refinedBivarGF .g -
        PowerSeries.C PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .g) +
      PowerSeries.C PowerSeries.X * refinedBivarGF .h -
        PowerSeries.C PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .h) +
      PowerSeries.C PowerSeries.X * refinedBivarGF .k -
        PowerSeries.C PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .k) := by
  apply PowerSeries.ext; intro n; rcases n with _ | n
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_add, map_mul,
      PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, constantCoeff_refinedBivarGF]; ring
  · simp only [← map_mul, map_sub, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n), sub_zero,
      coeff_refinedBivarGF]
    exact refinedLayerGF_h n

/-- Functional equation `u K(u) = z t G(u) - z t g₀ + z H(u) - z h₀ + z K(u) - z k₀` in
`((ℚ[t])⟦z⟧)⟦u⟧`. -/
theorem refinedBivarGF_k_eq :
    PowerSeries.X * refinedBivarGF .k =
      PowerSeries.C PowerSeries.X * PowerSeries.C (PowerSeries.C Polynomial.X) *
          refinedBivarGF .g -
        PowerSeries.C PowerSeries.X * PowerSeries.C (PowerSeries.C Polynomial.X) *
          PowerSeries.C (refinedLayerGF 0 .g) +
      PowerSeries.C PowerSeries.X * refinedBivarGF .h -
        PowerSeries.C PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .h) +
      PowerSeries.C PowerSeries.X * refinedBivarGF .k -
        PowerSeries.C PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .k) := by
  apply PowerSeries.ext; intro n; rcases n with _ | n
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_add, map_mul,
      PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, constantCoeff_refinedBivarGF]; ring
  · rw [mul_assoc (PowerSeries.C PowerSeries.X) (PowerSeries.C (PowerSeries.C Polynomial.X))
      (refinedBivarGF .g)]
    simp only [← map_mul, map_sub, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n), sub_zero,
      coeff_refinedBivarGF]
    simpa only [mul_assoc] using refinedLayerGF_k n

/-- The `t`-refined kernel cubic denominator
`2 z u - z⁴ - u² + z⁴ t - u z³ + z u³ - u² z²` in `((ℚ[t])⟦z⟧)⟦u⟧`. -/
noncomputable def refinedKernelDenom : PowerSeries (PowerSeries (Polynomial ℚ)) :=
  2 * PowerSeries.C PowerSeries.X * PowerSeries.X - PowerSeries.C PowerSeries.X ^ 4 -
    PowerSeries.X ^ 2 +
    PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (PowerSeries.C Polynomial.X) -
    PowerSeries.X * PowerSeries.C PowerSeries.X ^ 3 +
    PowerSeries.C PowerSeries.X * PowerSeries.X ^ 3 -
    PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2

theorem refinedKernelDenom_def :
    refinedKernelDenom =
      2 * PowerSeries.C PowerSeries.X * PowerSeries.X - PowerSeries.C PowerSeries.X ^ 4 -
        PowerSeries.X ^ 2 +
        PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (PowerSeries.C Polynomial.X) -
        PowerSeries.X * PowerSeries.C PowerSeries.X ^ 3 +
        PowerSeries.C PowerSeries.X * PowerSeries.X ^ 3 -
        PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 := rfl

/-- Unfactored numerator `\mathscr{F}` of `F(u)` over `refinedKernelDenom` in `((ℚ[t])⟦z⟧)⟦u⟧`. -/
noncomputable def refinedNumerF : PowerSeries (PowerSeries (Polynomial ℚ)) :=
  PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (refinedLayerGF 0 .h) +
    PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.X *
      PowerSeries.C (PowerSeries.C Polynomial.X) * PowerSeries.C (refinedLayerGF 0 .g) +
    2 * PowerSeries.C PowerSeries.X * PowerSeries.X - PowerSeries.X ^ 2 +
    PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (PowerSeries.C Polynomial.X) -
    PowerSeries.C PowerSeries.X ^ 4 +
    PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (refinedLayerGF 0 .k) +
    PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 -
    PowerSeries.X * PowerSeries.C PowerSeries.X ^ 3 +
    PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (refinedLayerGF 0 .g) -
    PowerSeries.X * PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.C (refinedLayerGF 0 .g)

theorem refinedNumerF_def :
    refinedNumerF =
      PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (refinedLayerGF 0 .h) +
        PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.X *
          PowerSeries.C (PowerSeries.C Polynomial.X) * PowerSeries.C (refinedLayerGF 0 .g) +
        2 * PowerSeries.C PowerSeries.X * PowerSeries.X - PowerSeries.X ^ 2 +
        PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (PowerSeries.C Polynomial.X) -
        PowerSeries.C PowerSeries.X ^ 4 +
        PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (refinedLayerGF 0 .k) +
        PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 -
        PowerSeries.X * PowerSeries.C PowerSeries.X ^ 3 +
        PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (refinedLayerGF 0 .g) -
        PowerSeries.X * PowerSeries.C PowerSeries.X ^ 3 *
          PowerSeries.C (refinedLayerGF 0 .g) := rfl

/-- Unfactored numerator `\mathscr{G}` of `G(u)` over `refinedKernelDenom` in `((ℚ[t])⟦z⟧)⟦u⟧`. -/
noncomputable def refinedNumerG : PowerSeries (PowerSeries (Polynomial ℚ)) :=
  PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .h) +
    PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (refinedLayerGF 0 .g) *
      PowerSeries.C (PowerSeries.C Polynomial.X) +
    PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .k) +
    2 * PowerSeries.X * PowerSeries.C PowerSeries.X ^ 3 +
    PowerSeries.X * PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.C (refinedLayerGF 0 .g) -
    PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (refinedLayerGF 0 .g) -
    PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2

theorem refinedNumerG_def :
    refinedNumerG =
      PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .h) +
        PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (refinedLayerGF 0 .g) *
          PowerSeries.C (PowerSeries.C Polynomial.X) +
        PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .k) +
        2 * PowerSeries.X * PowerSeries.C PowerSeries.X ^ 3 +
        PowerSeries.X * PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.C (refinedLayerGF 0 .g) -
        PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (refinedLayerGF 0 .g) -
        PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 := rfl

/-- Unfactored numerator `\mathscr{H}` of `H(u)` over `refinedKernelDenom` in `((ℚ[t])⟦z⟧)⟦u⟧`. -/
noncomputable def refinedNumerH : PowerSeries (PowerSeries (Polynomial ℚ)) :=
  PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (PowerSeries.C Polynomial.X) *
      PowerSeries.C (refinedLayerGF 0 .g) -
    PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.X *
      PowerSeries.C (PowerSeries.C Polynomial.X) * PowerSeries.C (refinedLayerGF 0 .g) -
    PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (refinedLayerGF 0 .g) *
      PowerSeries.C (PowerSeries.C Polynomial.X) +
    PowerSeries.C PowerSeries.X ^ 4 - PowerSeries.X * PowerSeries.C PowerSeries.X ^ 3 -
    PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (refinedLayerGF 0 .h) -
    PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (PowerSeries.C Polynomial.X) +
    PowerSeries.X * PowerSeries.C PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .g) +
    PowerSeries.X * PowerSeries.C PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .h) +
    PowerSeries.X * PowerSeries.C PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .k) -
    PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (refinedLayerGF 0 .g) -
    PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (refinedLayerGF 0 .k) -
    PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (refinedLayerGF 0 .g) -
    PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .h) -
    PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .k) +
    PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (refinedLayerGF 0 .g)

theorem refinedNumerH_def :
    refinedNumerH =
      PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (PowerSeries.C Polynomial.X) *
          PowerSeries.C (refinedLayerGF 0 .g) -
        PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.X *
          PowerSeries.C (PowerSeries.C Polynomial.X) * PowerSeries.C (refinedLayerGF 0 .g) -
        PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (refinedLayerGF 0 .g) *
          PowerSeries.C (PowerSeries.C Polynomial.X) +
        PowerSeries.C PowerSeries.X ^ 4 - PowerSeries.X * PowerSeries.C PowerSeries.X ^ 3 -
        PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (refinedLayerGF 0 .h) -
        PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (PowerSeries.C Polynomial.X) +
        PowerSeries.X * PowerSeries.C PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .g) +
        PowerSeries.X * PowerSeries.C PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .h) +
        PowerSeries.X * PowerSeries.C PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .k) -
        PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (refinedLayerGF 0 .g) -
        PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (refinedLayerGF 0 .k) -
        PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (refinedLayerGF 0 .g) -
        PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .h) -
        PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .k) +
        PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (refinedLayerGF 0 .g) := rfl

/-- Unfactored numerator `\mathscr{K}` of `K(u)` over `refinedKernelDenom` in `((ℚ[t])⟦z⟧)⟦u⟧`. -/
noncomputable def refinedNumerK : PowerSeries (PowerSeries (Polynomial ℚ)) :=
  PowerSeries.X * PowerSeries.C PowerSeries.X * PowerSeries.C (PowerSeries.C Polynomial.X) *
      PowerSeries.C (refinedLayerGF 0 .g) -
    PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.X ^ 2 *
      PowerSeries.C (PowerSeries.C Polynomial.X) * PowerSeries.C (refinedLayerGF 0 .g) -
    PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (PowerSeries.C Polynomial.X) *
      PowerSeries.C (refinedLayerGF 0 .g) +
    PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (refinedLayerGF 0 .g) *
      PowerSeries.C (PowerSeries.C Polynomial.X) +
    PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (refinedLayerGF 0 .h) *
      PowerSeries.C (PowerSeries.C Polynomial.X) +
    PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (refinedLayerGF 0 .k) *
      PowerSeries.C (PowerSeries.C Polynomial.X) -
    PowerSeries.C PowerSeries.X ^ 4 -
    PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.X * PowerSeries.C (PowerSeries.C Polynomial.X) +
    PowerSeries.X * PowerSeries.C PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .h) +
    PowerSeries.X * PowerSeries.C PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .k) +
    PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (refinedLayerGF 0 .g) -
    PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (refinedLayerGF 0 .g) -
    PowerSeries.X * PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.C (refinedLayerGF 0 .g) -
    PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (refinedLayerGF 0 .h) -
    PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .h) -
    PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (refinedLayerGF 0 .h) -
    PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (refinedLayerGF 0 .k) -
    PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .k) -
    PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (refinedLayerGF 0 .k) +
    PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (PowerSeries.C Polynomial.X)

theorem refinedNumerK_def :
    refinedNumerK =
      PowerSeries.X * PowerSeries.C PowerSeries.X * PowerSeries.C (PowerSeries.C Polynomial.X) *
          PowerSeries.C (refinedLayerGF 0 .g) -
        PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.X ^ 2 *
          PowerSeries.C (PowerSeries.C Polynomial.X) * PowerSeries.C (refinedLayerGF 0 .g) -
        PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (PowerSeries.C Polynomial.X) *
          PowerSeries.C (refinedLayerGF 0 .g) +
        PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (refinedLayerGF 0 .g) *
          PowerSeries.C (PowerSeries.C Polynomial.X) +
        PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (refinedLayerGF 0 .h) *
          PowerSeries.C (PowerSeries.C Polynomial.X) +
        PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (refinedLayerGF 0 .k) *
          PowerSeries.C (PowerSeries.C Polynomial.X) -
        PowerSeries.C PowerSeries.X ^ 4 -
        PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.X *
          PowerSeries.C (PowerSeries.C Polynomial.X) +
        PowerSeries.X * PowerSeries.C PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .h) +
        PowerSeries.X * PowerSeries.C PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .k) +
        PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (refinedLayerGF 0 .g) -
        PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (refinedLayerGF 0 .g) -
        PowerSeries.X * PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.C (refinedLayerGF 0 .g) -
        PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (refinedLayerGF 0 .h) -
        PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .h) -
        PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (refinedLayerGF 0 .h) -
        PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (refinedLayerGF 0 .k) -
        PowerSeries.C PowerSeries.X ^ 3 * PowerSeries.X * PowerSeries.C (refinedLayerGF 0 .k) -
        PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X ^ 2 * PowerSeries.C (refinedLayerGF 0 .k) +
        PowerSeries.C PowerSeries.X ^ 4 * PowerSeries.C (PowerSeries.C Polynomial.X) := rfl

private lemma eq_of_X_mul_eq {R : Type*} [Semiring R] {p q : PowerSeries R}
    (h : PowerSeries.X * p = PowerSeries.X * q) : p = q := by
  apply PowerSeries.ext; intro n; simpa using congrArg (PowerSeries.coeff (n + 1)) h

/-- Algebraic elimination equation `refinedKernelDenom * F(u) = \mathscr{F}` in
`((ℚ[t])⟦z⟧)⟦u⟧`. -/
theorem refinedKernelDenom_mul_refinedBivarGF_f :
    refinedKernelDenom * refinedBivarGF .f = refinedNumerF := by
  rw [refinedKernelDenom_def, refinedNumerF_def]
  let u := (PowerSeries.X : PowerSeries (PowerSeries (Polynomial ℚ)))
  let z : PowerSeries (PowerSeries (Polynomial ℚ)) := PowerSeries.C PowerSeries.X
  let t : PowerSeries (PowerSeries (Polynomial ℚ)) := PowerSeries.C (PowerSeries.C Polynomial.X)
  linear_combination (2 * u * z - u ^ 2) * refinedBivarGF_f_eq +
    (-t * z ^ 3 + z ^ 3 + u * z ^ 2 - u ^ 2 * z) * refinedBivarGF_g_eq +
    (u * z ^ 2 - u ^ 2 * z) * refinedBivarGF_h_eq + (-u * z ^ 2) * refinedBivarGF_k_eq

/-- Algebraic elimination equation `refinedKernelDenom * G(u) = \mathscr{G}` in
`((ℚ[t])⟦z⟧)⟦u⟧`. -/
theorem refinedKernelDenom_mul_refinedBivarGF_g :
    refinedKernelDenom * refinedBivarGF .g = refinedNumerG := by
  rw [refinedKernelDenom_def, refinedNumerG_def]
  let u := (PowerSeries.X : PowerSeries (PowerSeries (Polynomial ℚ)))
  let z : PowerSeries (PowerSeries (Polynomial ℚ)) := PowerSeries.C PowerSeries.X
  linear_combination (2 * z ^ 2 - u * z) * refinedBivarGF_f_eq +
    (2 * z - u - 2 * u * z ^ 2 + u ^ 2 * z) * refinedBivarGF_g_eq +
    (z ^ 3 - u * z ^ 2) * refinedBivarGF_h_eq + (-z ^ 3) * refinedBivarGF_k_eq

/-- Algebraic elimination equation `refinedKernelDenom * H(u) = \mathscr{H}` in
`((ℚ[t])⟦z⟧)⟦u⟧`. -/
theorem refinedKernelDenom_mul_refinedBivarGF_h :
    refinedKernelDenom * refinedBivarGF .h = refinedNumerH := by
  refine eq_of_X_mul_eq ?_; rw [refinedKernelDenom_def, refinedNumerH_def]
  let u := (PowerSeries.X : PowerSeries (PowerSeries (Polynomial ℚ)))
  let z : PowerSeries (PowerSeries (Polynomial ℚ)) := PowerSeries.C PowerSeries.X
  let t : PowerSeries (PowerSeries (Polynomial ℚ)) := PowerSeries.C (PowerSeries.C Polynomial.X)
  linear_combination (-t * z ^ 3 - u * z ^ 2 + z ^ 3) * refinedBivarGF_f_eq +
    (t * u * z ^ 3 - t * z ^ 2 - u * z - u * z ^ 3 + u ^ 2 * z ^ 2 + z ^ 2) * refinedBivarGF_g_eq +
    (u * z - u * z ^ 3 - u ^ 2 + u ^ 3 * z) * refinedBivarGF_h_eq +
    (-u * z + u * z ^ 3 + u ^ 2 * z ^ 2) * refinedBivarGF_k_eq

/-- Algebraic elimination equation `refinedKernelDenom * K(u) = \mathscr{K}` in
`((ℚ[t])⟦z⟧)⟦u⟧`. -/
theorem refinedKernelDenom_mul_refinedBivarGF_k :
    refinedKernelDenom * refinedBivarGF .k = refinedNumerK := by
  refine eq_of_X_mul_eq ?_; rw [refinedKernelDenom_def, refinedNumerK_def]
  let u := (PowerSeries.X : PowerSeries (PowerSeries (Polynomial ℚ)))
  let z : PowerSeries (PowerSeries (Polynomial ℚ)) := PowerSeries.C PowerSeries.X
  let t : PowerSeries (PowerSeries (Polynomial ℚ)) := PowerSeries.C (PowerSeries.C Polynomial.X)
  linear_combination (-t * u * z ^ 2 + t * z ^ 3 - z ^ 3) * refinedBivarGF_f_eq +
    (-t * u * z - t * u * z ^ 3 + t * u ^ 2 * z ^ 2 + t * z ^ 2 + u * z ^ 3 - z ^ 2) *
      refinedBivarGF_g_eq +
    (-t * u * z ^ 3 - u * z + u * z ^ 3 + u ^ 2 * z ^ 2) * refinedBivarGF_h_eq +
    (u * z - u ^ 2 + u ^ 3 * z) * refinedBivarGF_k_eq

/-! ### 3. Kernel cancellation, `t`-refined boundary series, triple GF, and OEIS A128728 -/

section KernelCancellation

private lemma coeff_mul_range {A : Type*} [Semiring A] (f g : PowerSeries A) (m : ℕ) :
    PowerSeries.coeff m (f * g) =
      ∑ i ∈ Finset.range (m + 1), PowerSeries.coeff i f * PowerSeries.coeff (m - i) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j g) m]

private lemma coeff_mul_pow_eq_zero_of_lt {A : Type*} [CommRing A] {w : PowerSeries A}
    (hw : PowerSeries.constantCoeff w = 0) (f : PowerSeries A) {m n : ℕ} (hmn : m < n) :
    PowerSeries.coeff m (f * w ^ n) = 0 := by
  induction n generalizing m f with
  | zero => omega
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, coeff_mul_range]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rcases eq_or_ne (m - i) 0 with h0 | hne
    · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hw, mul_zero]
    · rw [ih f (by omega), zero_mul]

private lemma sum_triangle_eq_sum_sq {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ → ℕ → M)
    (hg : ∀ a b, m < a + b → g a b = 0) :
    (∑ n ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (n + 1), g a (n - a)) =
      ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), g a b := by
  have hpoint (a b : ℕ) :
      g a b = ∑ n ∈ Finset.range (m + 1), if a + b = n then g a b else 0 := by
    by_cases hle : a + b ≤ m
    · rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦
        absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) h]
    · rw [Finset.sum_eq_zero fun n hn ↦
        ite_eq_right_iff.mpr fun hab ↦ by rw [Finset.mem_range] at hn; omega, hg a b (by omega)]
  have h1 : (∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), g a b) =
      ∑ n ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (m + 1),
        ∑ b ∈ Finset.range (m + 1), if a + b = n then g a b else 0 :=
    (Finset.sum_congr rfl fun a _ ↦
      (Finset.sum_congr rfl fun b _ ↦ hpoint a b).trans Finset.sum_comm).trans Finset.sum_comm
  rw [h1]; refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_range] at hn
  refine (Finset.sum_congr rfl fun a ha ↦ ?_).trans
    (Finset.sum_subset (Finset.range_mono (by omega)) fun a _ hna ↦ ?_)
  · rw [Finset.mem_range] at ha; symm; rw [Finset.sum_eq_single (n - a)]
    · exact ite_eq_left_iff.mpr fun h ↦ absurd (show a + (n - a) = n by omega) h
    · intro b _ hba; exact ite_eq_right_iff.mpr fun hab ↦ absurd (show b = n - a by omega) hba
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [Finset.mem_range] at hna
    exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun hab ↦ by omega

private noncomputable def evalRefinedBivarAt (w : PowerSeries (Polynomial ℚ))
    (hw : PowerSeries.constantCoeff w = 0) :
    PowerSeries (PowerSeries (Polynomial ℚ)) →+* PowerSeries (Polynomial ℚ) where
  toFun P := PowerSeries.mk fun m ↦
    ∑ n ∈ Finset.range (m + 1), PowerSeries.coeff m (PowerSeries.coeff n P * w ^ n)
  map_one' := by
    apply PowerSeries.ext; intro m; rw [PowerSeries.coeff_mk, Finset.sum_eq_single 0]
    · simp
    · intro n _ hn; simp [PowerSeries.coeff_one, hn]
    · simp
  map_zero' := by apply PowerSeries.ext; intro m; simp
  map_add' P Q := by
    apply PowerSeries.ext; intro m
    simp only [PowerSeries.coeff_mk, map_add, add_mul, Finset.sum_add_distrib]
  map_mul' P Q := by
    apply PowerSeries.ext; intro m; rw [PowerSeries.coeff_mk, coeff_mul_range]
    have hlhs :
        (∑ n ∈ Finset.range (m + 1), PowerSeries.coeff m (PowerSeries.coeff n (P * Q) * w ^ n)) =
        ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
          PowerSeries.coeff m
            ((PowerSeries.coeff a P * w ^ a) * (PowerSeries.coeff b Q * w ^ b)) := by
      have h1 : ∀ n ∈ Finset.range (m + 1),
          PowerSeries.coeff m (PowerSeries.coeff n (P * Q) * w ^ n) =
          ∑ a ∈ Finset.range (n + 1), PowerSeries.coeff m
            ((PowerSeries.coeff a P * w ^ a) * (PowerSeries.coeff (n - a) Q * w ^ (n - a))) := by
        intro n _; rw [coeff_mul_range P Q n, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.mem_range] at ha; congr 1
        have hw_split : w ^ n = w ^ a * w ^ (n - a) := by
          rw [← pow_add, show a + (n - a) = n by omega]
        rw [hw_split]; ring
      rw [Finset.sum_congr rfl h1]
      exact sum_triangle_eq_sum_sq m
        (fun a b ↦ PowerSeries.coeff m
          ((PowerSeries.coeff a P * w ^ a) * (PowerSeries.coeff b Q * w ^ b)))
        fun a b hab ↦ by
          have hrew : (PowerSeries.coeff a P * w ^ a) * (PowerSeries.coeff b Q * w ^ b) =
              (PowerSeries.coeff a P * PowerSeries.coeff b Q) * w ^ (a + b) := by
            rw [pow_add]; ring
          rw [hrew, coeff_mul_pow_eq_zero_of_lt hw _ hab]
    rw [hlhs]; symm
    have hrhs : ∀ i ∈ Finset.range (m + 1),
        (PowerSeries.coeff i (PowerSeries.mk fun k ↦ ∑ a ∈ Finset.range (k + 1),
            PowerSeries.coeff k (PowerSeries.coeff a P * w ^ a))) *
          (PowerSeries.coeff (m - i) (PowerSeries.mk fun k ↦ ∑ b ∈ Finset.range (k + 1),
            PowerSeries.coeff k (PowerSeries.coeff b Q * w ^ b))) =
        ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
          PowerSeries.coeff i (PowerSeries.coeff a P * w ^ a) *
            PowerSeries.coeff (m - i) (PowerSeries.coeff b Q * w ^ b) := by
      intro i hi; rw [Finset.mem_range] at hi; simp only [PowerSeries.coeff_mk]
      have hext1 :
          (∑ a ∈ Finset.range (i + 1), PowerSeries.coeff i (PowerSeries.coeff a P * w ^ a)) =
          ∑ a ∈ Finset.range (m + 1), PowerSeries.coeff i (PowerSeries.coeff a P * w ^ a) :=
        Finset.sum_subset (Finset.range_mono (by omega)) fun a _ hna ↦
          coeff_mul_pow_eq_zero_of_lt hw _ (by rw [Finset.mem_range] at hna; omega)
      have hext2 :
          (∑ b ∈ Finset.range (m - i + 1),
            PowerSeries.coeff (m - i) (PowerSeries.coeff b Q * w ^ b)) =
          ∑ b ∈ Finset.range (m + 1),
            PowerSeries.coeff (m - i) (PowerSeries.coeff b Q * w ^ b) :=
        Finset.sum_subset (Finset.range_mono (by omega)) fun b _ hnb ↦
          coeff_mul_pow_eq_zero_of_lt hw _ (by rw [Finset.mem_range] at hnb; omega)
      rw [hext1, hext2, Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl hrhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [← coeff_mul_range]

private lemma evalRefinedBivarAt_C (w : PowerSeries (Polynomial ℚ))
    (hw : PowerSeries.constantCoeff w = 0) (f : PowerSeries (Polynomial ℚ)) :
    evalRefinedBivarAt w hw (PowerSeries.C f) = f := by
  apply PowerSeries.ext; intro m
  change PowerSeries.coeff m (PowerSeries.mk fun k ↦ ∑ n ∈ Finset.range (k + 1),
    PowerSeries.coeff k (PowerSeries.coeff n (PowerSeries.C f) * w ^ n)) = PowerSeries.coeff m f
  rw [PowerSeries.coeff_mk, Finset.sum_eq_single 0]
  · simp
  · intro n _ hn; simp [PowerSeries.coeff_C, hn]
  · simp

private lemma evalRefinedBivarAt_X (w : PowerSeries (Polynomial ℚ))
    (hw : PowerSeries.constantCoeff w = 0) :
    evalRefinedBivarAt w hw PowerSeries.X = w := by
  apply PowerSeries.ext; intro m
  change PowerSeries.coeff m (PowerSeries.mk fun k ↦ ∑ n ∈ Finset.range (k + 1),
    PowerSeries.coeff k (PowerSeries.coeff n PowerSeries.X * w ^ n)) = PowerSeries.coeff m w
  rw [PowerSeries.coeff_mk]; rcases m with _ | m
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hw]
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro n _ hn; simp [PowerSeries.coeff_X, hn]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem

private lemma evalRefinedBivarAt_eq_zero_of_denom_mul {w : PowerSeries (Polynomial ℚ)}
    (hw : PowerSeries.constantCoeff w = 0)
    (hcub : 2 * PowerSeries.X * w - PowerSeries.X ^ 4 - w ^ 2 +
      PowerSeries.X ^ 4 * PowerSeries.C Polynomial.X - w * PowerSeries.X ^ 3 +
      PowerSeries.X * w ^ 3 - w ^ 2 * PowerSeries.X ^ 2 = 0)
    {P N : PowerSeries (PowerSeries (Polynomial ℚ))} (hPN : refinedKernelDenom * P = N) :
    evalRefinedBivarAt w hw N = 0 := by
  have hev := congrArg (evalRefinedBivarAt w hw) hPN
  rw [map_mul, refinedKernelDenom_def] at hev
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, evalRefinedBivarAt_C,
    evalRefinedBivarAt_X] at hev
  rw [hcub, zero_mul] at hev; exact hev.symm

private lemma kernelRootU2Refined_ne_kernelRootU3Refined :
    kernelRootU2Refined ≠ kernelRootU3Refined := by
  intro h; have hc := congrArg (PowerSeries.coeff 1) h; simp at hc

private lemma quadratic_factor_of_evalRefined_eq_zero
    {a₂ a₁ a₀ : PowerSeries (Polynomial ℚ)} {N : PowerSeries (PowerSeries (Polynomial ℚ))}
    (hquad : N = PowerSeries.C a₂ * PowerSeries.X ^ 2 + PowerSeries.C a₁ * PowerSeries.X +
      PowerSeries.C a₀)
    (hPN : ∃ P, refinedKernelDenom * P = N) :
    N = PowerSeries.C a₂ * (PowerSeries.X - PowerSeries.C kernelRootU2Refined) *
      (PowerSeries.X - PowerSeries.C kernelRootU3Refined) := by
  rcases hPN with ⟨P, hPN⟩
  have hr₂ : a₂ * kernelRootU2Refined ^ 2 + a₁ * kernelRootU2Refined + a₀ = 0 := by
    have h0 := evalRefinedBivarAt_eq_zero_of_denom_mul constantCoeff_kernelRootU2Refined
      kernelRootU2Refined_eq hPN
    rw [hquad] at h0; simpa [evalRefinedBivarAt_C, evalRefinedBivarAt_X] using h0
  have hr₃ : a₂ * kernelRootU3Refined ^ 2 + a₁ * kernelRootU3Refined + a₀ = 0 := by
    have h0 := evalRefinedBivarAt_eq_zero_of_denom_mul constantCoeff_kernelRootU3Refined
      kernelRootU3Refined_eq hPN
    rw [hquad] at h0; simpa [evalRefinedBivarAt_C, evalRefinedBivarAt_X] using h0
  have hdiff : (kernelRootU2Refined - kernelRootU3Refined) *
      (a₂ * (kernelRootU2Refined + kernelRootU3Refined) + a₁) = 0 := by linear_combination hr₂ - hr₃
  have hsum : a₂ * (kernelRootU2Refined + kernelRootU3Refined) + a₁ = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr kernelRootU2Refined_ne_kernelRootU3Refined)
  have ha₁ : a₁ = -(a₂ * (kernelRootU2Refined + kernelRootU3Refined)) := by linear_combination hsum
  have ha₀ : a₀ = a₂ * kernelRootU2Refined * kernelRootU3Refined := by
    linear_combination hr₂ - kernelRootU2Refined * hsum
  rw [hquad, ha₁, ha₀]; simp only [map_neg, map_add, map_mul]; ring

/-- Factorization of `\mathscr{F}` displaying the bad kernel factors `(u - u₂)(u - u₃)` in
`((ℚ[t])⟦z⟧)⟦u⟧`. -/
theorem refinedNumerF_factorization :
    refinedNumerF =
      PowerSeries.C (PowerSeries.X ^ 2 * refinedLayerGF 0 .g +
        PowerSeries.X ^ 2 * refinedLayerGF 0 .h +
        PowerSeries.X ^ 2 * refinedLayerGF 0 .k - 1 + PowerSeries.X ^ 2) *
      (PowerSeries.X - PowerSeries.C kernelRootU2Refined) *
      (PowerSeries.X - PowerSeries.C kernelRootU3Refined) := by
  refine quadratic_factor_of_evalRefined_eq_zero
    (a₁ := PowerSeries.X ^ 3 * PowerSeries.C Polynomial.X * refinedLayerGF 0 .g +
      2 * PowerSeries.X - PowerSeries.X ^ 3 - PowerSeries.X ^ 3 * refinedLayerGF 0 .g)
    (a₀ := PowerSeries.X ^ 4 * PowerSeries.C Polynomial.X - PowerSeries.X ^ 4)
    ?_ ⟨refinedBivarGF .f, refinedKernelDenom_mul_refinedBivarGF_f⟩
  rw [refinedNumerF_def]; simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]; ring

/-- Factorization of `\mathscr{G}` displaying the bad kernel factors `(u - u₂)(u - u₃)` in
`((ℚ[t])⟦z⟧)⟦u⟧`. -/
theorem refinedNumerG_factorization :
    refinedNumerG =
      PowerSeries.C (-PowerSeries.X ^ 2) *
      (PowerSeries.X - PowerSeries.C kernelRootU2Refined) *
      (PowerSeries.X - PowerSeries.C kernelRootU3Refined) := by
  refine quadratic_factor_of_evalRefined_eq_zero
    (a₁ := PowerSeries.X ^ 3 * refinedLayerGF 0 .h + PowerSeries.X ^ 3 * refinedLayerGF 0 .k +
      2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 3 * refinedLayerGF 0 .g)
    (a₀ := PowerSeries.X ^ 4 * refinedLayerGF 0 .g * PowerSeries.C Polynomial.X -
      PowerSeries.X ^ 4 * refinedLayerGF 0 .g)
    ?_ ⟨refinedBivarGF .g, refinedKernelDenom_mul_refinedBivarGF_g⟩
  rw [refinedNumerG_def]; simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]; ring

/-- Factorization of `\mathscr{H}` displaying the bad kernel factors `(u - u₂)(u - u₃)` in
`((ℚ[t])⟦z⟧)⟦u⟧`. -/
theorem refinedNumerH_factorization :
    refinedNumerH =
      PowerSeries.C (-PowerSeries.X ^ 2 *
        (refinedLayerGF 0 .g + refinedLayerGF 0 .h + refinedLayerGF 0 .k)) *
      (PowerSeries.X - PowerSeries.C kernelRootU2Refined) *
      (PowerSeries.X - PowerSeries.C kernelRootU3Refined) := by
  refine quadratic_factor_of_evalRefined_eq_zero
    (a₁ := -PowerSeries.X ^ 3 * PowerSeries.C Polynomial.X * refinedLayerGF 0 .g -
      PowerSeries.X ^ 3 + PowerSeries.X * refinedLayerGF 0 .g +
      PowerSeries.X * refinedLayerGF 0 .h + PowerSeries.X * refinedLayerGF 0 .k -
      PowerSeries.X ^ 3 * refinedLayerGF 0 .h - PowerSeries.X ^ 3 * refinedLayerGF 0 .k)
    (a₀ := PowerSeries.X ^ 2 * PowerSeries.C Polynomial.X * refinedLayerGF 0 .g -
      PowerSeries.X ^ 4 * refinedLayerGF 0 .g * PowerSeries.C Polynomial.X +
      PowerSeries.X ^ 4 - PowerSeries.X ^ 4 * PowerSeries.C Polynomial.X -
      PowerSeries.X ^ 2 * refinedLayerGF 0 .g + PowerSeries.X ^ 4 * refinedLayerGF 0 .g)
    ?_ ⟨refinedBivarGF .h, refinedKernelDenom_mul_refinedBivarGF_h⟩
  rw [refinedNumerH_def]; simp only [map_add, map_sub, map_neg, map_mul, map_pow]; ring

/-- Factorization of `\mathscr{K}` displaying the bad kernel factors `(u - u₂)(u - u₃)` in
`((ℚ[t])⟦z⟧)⟦u⟧`. -/
theorem refinedNumerK_factorization :
    refinedNumerK =
      PowerSeries.C (-PowerSeries.X ^ 2 *
        (PowerSeries.C Polynomial.X * refinedLayerGF 0 .g +
          refinedLayerGF 0 .h + refinedLayerGF 0 .k)) *
      (PowerSeries.X - PowerSeries.C kernelRootU2Refined) *
      (PowerSeries.X - PowerSeries.C kernelRootU3Refined) := by
  refine quadratic_factor_of_evalRefined_eq_zero
    (a₁ := PowerSeries.X * PowerSeries.C Polynomial.X * refinedLayerGF 0 .g -
      PowerSeries.X ^ 3 * PowerSeries.C Polynomial.X +
      PowerSeries.X * refinedLayerGF 0 .h + PowerSeries.X * refinedLayerGF 0 .k -
      PowerSeries.X ^ 3 * refinedLayerGF 0 .g - PowerSeries.X ^ 3 * refinedLayerGF 0 .h -
      PowerSeries.X ^ 3 * refinedLayerGF 0 .k)
    (a₀ := -PowerSeries.X ^ 2 * PowerSeries.C Polynomial.X * refinedLayerGF 0 .g +
      PowerSeries.X ^ 4 * refinedLayerGF 0 .g * PowerSeries.C Polynomial.X +
      PowerSeries.X ^ 4 * refinedLayerGF 0 .h * PowerSeries.C Polynomial.X +
      PowerSeries.X ^ 4 * refinedLayerGF 0 .k * PowerSeries.C Polynomial.X -
      PowerSeries.X ^ 4 + PowerSeries.X ^ 2 * refinedLayerGF 0 .g -
      PowerSeries.X ^ 4 * refinedLayerGF 0 .g - PowerSeries.X ^ 4 * refinedLayerGF 0 .h -
      PowerSeries.X ^ 4 * refinedLayerGF 0 .k + PowerSeries.X ^ 4 * PowerSeries.C Polynomial.X)
    ?_ ⟨refinedBivarGF .k, refinedKernelDenom_mul_refinedBivarGF_k⟩
  rw [refinedNumerK_def]; simp only [map_add, map_sub, map_neg, map_mul, map_pow]; ring

private noncomputable abbrev zLaurent : LaurentSeries (RatFunc ℚ) :=
  ((PowerSeries.X : PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ))

private noncomputable abbrev refinedLaurentLift :
    PowerSeries (Polynomial ℚ) →+* LaurentSeries (RatFunc ℚ) :=
  (HahnSeries.ofPowerSeries ℤ (RatFunc ℚ)).comp
    (PowerSeries.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)))

private lemma refinedLaurentLift_X : refinedLaurentLift PowerSeries.X = zLaurent := by
  simp [refinedLaurentLift, zLaurent]

private lemma refinedLaurentLift_C_X :
    refinedLaurentLift (PowerSeries.C Polynomial.X) = HahnSeries.C RatFunc.X := by
  simp [refinedLaurentLift, RatFunc.algebraMap_X]

private lemma coe_X_laurent_ratFunc_ne_zero : zLaurent ≠ 0 := by
  rw [zLaurent, PowerSeries.coe_X]; exact HahnSeries.single_ne_zero one_ne_zero

@[simp, grind =]
theorem coeff_neg_one_kernelRootU1Refined : kernelRootU1Refined.coeff (-1) = 1 := by
  rw [kernelRootU1Refined_def]
  have hc := HahnSeries.coeff_single_mul_add (r := (1 : RatFunc ℚ))
    (x := ((1 - PowerSeries.X ^ 2 *
      PowerSeries.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)) skewRefinedEvenSeries :
      PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ))) (a := (0 : ℤ)) (b := (-1 : ℤ))
  rw [zero_add, one_mul] at hc; rw [hc]
  change (((1 - PowerSeries.X ^ 2 *
    PowerSeries.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)) skewRefinedEvenSeries :
    PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ)).coeff (0 : ℕ)) = 1
  rw [LaurentSeries.coeff_coe_powerSeries]; simp

/-- The large `t`-refined kernel root `u₁(z, t)` is nonzero in `ℚ(t)⸨z⸩`. -/
theorem kernelRootU1Refined_ne_zero : kernelRootU1Refined ≠ 0 := by
  intro h; have hc := congrArg (fun x : LaurentSeries (RatFunc ℚ) ↦ x.coeff (-1)) h; simp at hc

/-- Non-vanishing of `u₁ + t z - z` in `ℚ(t)⸨z⸩`, guarding denominators in `k₀` and the triple
generating function. -/
theorem kernelRootU1Refined_add_sub_ne_zero :
    kernelRootU1Refined +
      HahnSeries.C RatFunc.X *
        ((PowerSeries.X : PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ)) -
      ((PowerSeries.X : PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ)) ≠ 0 := by
  intro h; have hc := congrArg (fun x : LaurentSeries (RatFunc ℚ) ↦ x.coeff (-1)) h
  have hps : HahnSeries.C RatFunc.X * zLaurent - zLaurent =
      ((PowerSeries.C RatFunc.X * PowerSeries.X - PowerSeries.X : PowerSeries (RatFunc ℚ)) :
        LaurentSeries (RatFunc ℚ)) := by simp [zLaurent, PowerSeries.coe_sub, PowerSeries.coe_mul]
  rw [add_sub_assoc, hps] at hc
  simp only [HahnSeries.coeff_add, coeff_neg_one_kernelRootU1Refined, PowerSeries.coeff_coe,
    show (-1 : ℤ) < 0 by decide, ↓reduceIte, add_zero, HahnSeries.coeff_zero] at hc
  exact one_ne_zero hc

/-- Explicit bivariate power series inverse of `u - u₁(z, t)` in `((ℚ[t])⟦z⟧)⟦u⟧`. -/
noncomputable def invSubKernelRootU1Refined : PowerSeries (PowerSeries (Polynomial ℚ)) :=
  PowerSeries.mk fun k ↦
    -(PowerSeries.X *
      PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2 * skewRefinedEvenSeries) 1) ^ (k + 1)

theorem invSubKernelRootU1Refined_def :
    invSubKernelRootU1Refined = PowerSeries.mk fun k ↦
      -(PowerSeries.X *
        PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2 * skewRefinedEvenSeries) 1) ^ (k + 1) := rfl

@[simp, grind =]
theorem coeff_invSubKernelRootU1Refined (k : ℕ) :
    PowerSeries.coeff k invSubKernelRootU1Refined =
      -(PowerSeries.X *
        PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2 * skewRefinedEvenSeries) 1) ^ (k + 1) :=
  PowerSeries.coeff_mk _ _

private lemma refinedLaurentLift_inv_u1 :
    refinedLaurentLift (PowerSeries.X *
      PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2 * skewRefinedEvenSeries) 1) =
    kernelRootU1Refined⁻¹ := by
  let V : PowerSeries (Polynomial ℚ) := 1 - PowerSeries.X ^ 2 * skewRefinedEvenSeries
  let W : PowerSeries (Polynomial ℚ) := PowerSeries.invOfUnit V 1
  have hVW : V * W = 1 := PowerSeries.mul_invOfUnit V 1 (by simp [V])
  have hφV : refinedLaurentLift V = ((1 - PowerSeries.X ^ 2 *
      PowerSeries.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)) skewRefinedEvenSeries :
      PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ)) := by
    simp [refinedLaurentLift, V, PowerSeries.coe_sub, PowerSeries.coe_one, PowerSeries.coe_mul,
      PowerSeries.coe_pow]
  have hsingle : (HahnSeries.single (1 : ℤ) (1 : RatFunc ℚ)) * HahnSeries.single (-1 : ℤ) 1 = 1 :=
    by rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [kernelRootU1Refined_def, ← hφV, map_mul, refinedLaurentLift_X, zLaurent, PowerSeries.coe_X]
  calc (HahnSeries.single 1 1 * refinedLaurentLift W) *
        (HahnSeries.single (-1) 1 * refinedLaurentLift V)
      = (HahnSeries.single 1 (1 : RatFunc ℚ) * HahnSeries.single (-1) 1) *
          (refinedLaurentLift V * refinedLaurentLift W) := by ring
    _ = 1 * refinedLaurentLift (V * W) := by rw [hsingle, ← map_mul]
    _ = 1 := by rw [hVW, map_one, one_mul]

/-- In `(ℚ(t)⸨z⸩)⟦u⟧`, `u - u₁(z, t)` has explicit bivariate power-series inverse
`invSubKernelRootU1Refined`. -/
theorem invSubKernelRootU1Refined_mul_X_sub_C :
    (PowerSeries.X - PowerSeries.C kernelRootU1Refined) *
      PowerSeries.map ((HahnSeries.ofPowerSeries ℤ (RatFunc ℚ)).comp
        (PowerSeries.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)))) invSubKernelRootU1Refined =
      1 := by
  let r : LaurentSeries (RatFunc ℚ) := kernelRootU1Refined⁻¹
  have hr_u1 : r * kernelRootU1Refined = 1 := inv_mul_cancel₀ kernelRootU1Refined_ne_zero
  have hmap : PowerSeries.map refinedLaurentLift invSubKernelRootU1Refined =
      PowerSeries.mk fun k ↦ -(r ^ (k + 1)) := by
    apply PowerSeries.ext; intro k
    rw [PowerSeries.coeff_map, coeff_invSubKernelRootU1Refined, PowerSeries.coeff_mk,
      map_neg, map_pow, refinedLaurentLift_inv_u1]
  change (PowerSeries.X - PowerSeries.C kernelRootU1Refined) *
      PowerSeries.map refinedLaurentLift invSubKernelRootU1Refined = 1
  rw [hmap]; apply PowerSeries.ext; intro k; cases k with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_sub,
      PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_sub,
      PowerSeries.constantCoeff_mk, map_one]
    rw [pow_one]; linear_combination hr_u1
  | succ k =>
    rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)),
      sub_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
    linear_combination r ^ (k + 1) * hr_u1

/-- In `(ℚ(t)⸨z⸩)⟦u⟧`, `u - u₁(z, t)` is a unit. -/
theorem isUnit_X_sub_C_kernelRootU1Refined :
    IsUnit (PowerSeries.X - PowerSeries.C kernelRootU1Refined) :=
  ⟨⟨PowerSeries.X - PowerSeries.C kernelRootU1Refined,
      PowerSeries.map refinedLaurentLift invSubKernelRootU1Refined,
      invSubKernelRootU1Refined_mul_X_sub_C,
      (mul_comm _ _).trans invSubKernelRootU1Refined_mul_X_sub_C⟩, rfl⟩

private lemma map_refinedKernelDenom_factorization :
    PowerSeries.map refinedLaurentLift refinedKernelDenom =
      PowerSeries.C zLaurent * (PowerSeries.X - PowerSeries.C kernelRootU1Refined) *
        (PowerSeries.X - PowerSeries.C (refinedLaurentLift kernelRootU2Refined)) *
        (PowerSeries.X - PowerSeries.C (refinedLaurentLift kernelRootU3Refined)) := by
  have hfac := congrArg
    (fun p : Polynomial (LaurentSeries (RatFunc ℚ)) ↦
      (p : PowerSeries (LaurentSeries (RatFunc ℚ)))) kernelPolyRefined_factorization
  simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_C, Polynomial.coe_X] at hfac
  rw [refinedKernelDenom_def]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X, PowerSeries.map_C,
    refinedLaurentLift_X, refinedLaurentLift_C_X]
  simp only [zLaurent, map_mul, map_pow, map_ofNat] at hfac ⊢
  exact hfac

private lemma bad_factors_refined_ne_zero :
    (PowerSeries.X - PowerSeries.C (refinedLaurentLift kernelRootU2Refined)) *
      (PowerSeries.X - PowerSeries.C (refinedLaurentLift kernelRootU3Refined)) ≠ 0 := by
  intro h; have hc := congrArg (PowerSeries.coeff 2) h
  have hexp :
      (PowerSeries.X - PowerSeries.C (refinedLaurentLift kernelRootU2Refined)) *
        (PowerSeries.X - PowerSeries.C (refinedLaurentLift kernelRootU3Refined)) =
      PowerSeries.X ^ 2 -
        PowerSeries.C (refinedLaurentLift kernelRootU2Refined +
          refinedLaurentLift kernelRootU3Refined) * PowerSeries.X +
        PowerSeries.C (refinedLaurentLift kernelRootU2Refined *
          refinedLaurentLift kernelRootU3Refined) := by
    rw [PowerSeries.C.map_add, PowerSeries.C.map_mul]; ring
  rw [hexp, map_add, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X, PowerSeries.coeff_C, map_zero] at hc
  simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 0 by decide,
    mul_zero, sub_zero, add_zero] at hc
  exact one_ne_zero hc

private lemma cancel_bad_factors_refined {L : SkewLayer4} {A : PowerSeries (Polynomial ℚ)}
    {N : PowerSeries (PowerSeries (Polynomial ℚ))}
    (hLN : refinedKernelDenom * refinedBivarGF L = N)
    (hN : N = PowerSeries.C A * (PowerSeries.X - PowerSeries.C kernelRootU2Refined) *
      (PowerSeries.X - PowerSeries.C kernelRootU3Refined)) :
    PowerSeries.C zLaurent * (PowerSeries.X - PowerSeries.C kernelRootU1Refined) *
        PowerSeries.map refinedLaurentLift (refinedBivarGF L) =
      PowerSeries.C (refinedLaurentLift A) := by
  have hm := congrArg (PowerSeries.map refinedLaurentLift) (hLN.trans hN)
  rw [map_mul, map_refinedKernelDenom_factorization] at hm
  simp only [map_mul, map_sub, PowerSeries.map_X, PowerSeries.map_C] at hm
  let B := (PowerSeries.X - PowerSeries.C (refinedLaurentLift kernelRootU2Refined)) *
    (PowerSeries.X - PowerSeries.C (refinedLaurentLift kernelRootU3Refined))
  have hm' : (PowerSeries.C zLaurent * (PowerSeries.X - PowerSeries.C kernelRootU1Refined) *
      PowerSeries.map refinedLaurentLift (refinedBivarGF L)) * B =
      PowerSeries.C (refinedLaurentLift A) * B := by linear_combination hm
  exact mul_right_cancel₀ bad_factors_refined_ne_zero hm'

private lemma C_z_laurent_ne_zero : PowerSeries.C zLaurent ≠ 0 := fun h0 ↦
  coe_X_laurent_ratFunc_ne_zero (by simpa using congrArg PowerSeries.constantCoeff h0)

private lemma refinedBivarGF_f_mul_laurent :
    PowerSeries.map refinedLaurentLift (refinedBivarGF .f) *
      (PowerSeries.C zLaurent * (PowerSeries.X - PowerSeries.C kernelRootU1Refined)) =
      PowerSeries.C (zLaurent ^ 2 * refinedLaurentLift (refinedLayerGF 0 .g) +
        zLaurent ^ 2 * refinedLaurentLift (refinedLayerGF 0 .h) +
        zLaurent ^ 2 * refinedLaurentLift (refinedLayerGF 0 .k) - 1 + zLaurent ^ 2) := by
  have hc := cancel_bad_factors_refined refinedKernelDenom_mul_refinedBivarGF_f
    refinedNumerF_factorization
  rw [mul_comm]; simpa [map_add, map_sub, map_mul, map_pow, map_one, refinedLaurentLift_X] using hc

private lemma refinedBivarGF_g_mul_laurent :
    PowerSeries.map refinedLaurentLift (refinedBivarGF .g) *
        (PowerSeries.X - PowerSeries.C kernelRootU1Refined) =
      PowerSeries.C (-zLaurent) := by
  have hc := cancel_bad_factors_refined refinedKernelDenom_mul_refinedBivarGF_g
    refinedNumerG_factorization
  refine mul_left_cancel₀ C_z_laurent_ne_zero ?_
  rw [show PowerSeries.C zLaurent * (PowerSeries.map refinedLaurentLift (refinedBivarGF .g) *
        (PowerSeries.X - PowerSeries.C kernelRootU1Refined)) =
      PowerSeries.C zLaurent * (PowerSeries.X - PowerSeries.C kernelRootU1Refined) *
        PowerSeries.map refinedLaurentLift (refinedBivarGF .g) by ring, hc, ← map_mul]
  congr 1; simp only [map_neg, map_pow, refinedLaurentLift_X]; ring

private lemma refinedBivarGF_h_mul_laurent :
    PowerSeries.map refinedLaurentLift (refinedBivarGF .h) *
        (PowerSeries.X - PowerSeries.C kernelRootU1Refined) =
      PowerSeries.C (-zLaurent * (refinedLaurentLift (refinedLayerGF 0 .g) +
        refinedLaurentLift (refinedLayerGF 0 .h) + refinedLaurentLift (refinedLayerGF 0 .k))) := by
  have hc := cancel_bad_factors_refined refinedKernelDenom_mul_refinedBivarGF_h
    refinedNumerH_factorization
  refine mul_left_cancel₀ C_z_laurent_ne_zero ?_
  rw [show PowerSeries.C zLaurent * (PowerSeries.map refinedLaurentLift (refinedBivarGF .h) *
        (PowerSeries.X - PowerSeries.C kernelRootU1Refined)) =
      PowerSeries.C zLaurent * (PowerSeries.X - PowerSeries.C kernelRootU1Refined) *
        PowerSeries.map refinedLaurentLift (refinedBivarGF .h) by ring, hc, ← map_mul]
  congr 1; simp only [map_mul, map_neg, map_add, map_pow, refinedLaurentLift_X]; ring

private lemma refinedBivarGF_k_mul_laurent :
    PowerSeries.map refinedLaurentLift (refinedBivarGF .k) *
        (PowerSeries.X - PowerSeries.C kernelRootU1Refined) =
      PowerSeries.C (-zLaurent *
        (HahnSeries.C RatFunc.X * refinedLaurentLift (refinedLayerGF 0 .g) +
          refinedLaurentLift (refinedLayerGF 0 .h) + refinedLaurentLift (refinedLayerGF 0 .k))) :=
    by
  have hc := cancel_bad_factors_refined refinedKernelDenom_mul_refinedBivarGF_k
    refinedNumerK_factorization
  refine mul_left_cancel₀ C_z_laurent_ne_zero ?_
  rw [show PowerSeries.C zLaurent * (PowerSeries.map refinedLaurentLift (refinedBivarGF .k) *
        (PowerSeries.X - PowerSeries.C kernelRootU1Refined)) =
      PowerSeries.C zLaurent * (PowerSeries.X - PowerSeries.C kernelRootU1Refined) *
        PowerSeries.map refinedLaurentLift (refinedBivarGF .k) by ring, hc, ← map_mul]
  congr 1
  simp only [map_mul, map_neg, map_add, map_pow, refinedLaurentLift_X, refinedLaurentLift_C_X]; ring

private lemma constantCoeff_C_mul_X_sub_u1_ne_zero {c : LaurentSeries (RatFunc ℚ)} (hc : c ≠ 0) :
    PowerSeries.constantCoeff
      (PowerSeries.C c * (PowerSeries.X - PowerSeries.C kernelRootU1Refined)) ≠ 0 := by
  rw [map_mul, map_sub, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
    PowerSeries.constantCoeff_C, zero_sub]
  exact mul_ne_zero hc (neg_ne_zero.mpr kernelRootU1Refined_ne_zero)

/-- Cancelled rational form `F(u) = (z² g₀ + z² h₀ + z² k₀ - 1 + z²) / (z (u - u₁))` in
`(ℚ(t)⸨z⸩)⟦u⟧`. -/
theorem refinedBivarGF_f_laurent_eq :
    PowerSeries.map ((HahnSeries.ofPowerSeries ℤ (RatFunc ℚ)).comp
        (PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)))) (refinedBivarGF .f) =
      PowerSeries.C (((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) ^ 2 *
          ((PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) (refinedLayerGF 0 .g) :
            (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) +
        ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) ^ 2 *
          ((PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) (refinedLayerGF 0 .h) :
            (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) +
        ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) ^ 2 *
          ((PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) (refinedLayerGF 0 .k) :
            (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) - 1 +
        ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) ^ 2) *
      (PowerSeries.C ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) *
        (PowerSeries.X - PowerSeries.C kernelRootU1Refined))⁻¹ :=
  (PowerSeries.eq_mul_inv_iff_mul_eq
    (constantCoeff_C_mul_X_sub_u1_ne_zero coe_X_laurent_ratFunc_ne_zero)).mpr
    refinedBivarGF_f_mul_laurent

/-- Cancelled rational form `G(u) = -z / (u - u₁)` in `(ℚ(t)⸨z⸩)⟦u⟧`. -/
theorem refinedBivarGF_g_laurent_eq :
    PowerSeries.map ((HahnSeries.ofPowerSeries ℤ (RatFunc ℚ)).comp
        (PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)))) (refinedBivarGF .g) =
      PowerSeries.C (-((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩)) *
        (PowerSeries.X - PowerSeries.C kernelRootU1Refined)⁻¹ :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [kernelRootU1Refined_ne_zero])).mpr
    refinedBivarGF_g_mul_laurent

/-- Cancelled rational form `H(u) = -z (g₀ + h₀ + k₀) / (u - u₁)` in `(ℚ(t)⸨z⸩)⟦u⟧`. -/
theorem refinedBivarGF_h_laurent_eq :
    PowerSeries.map ((HahnSeries.ofPowerSeries ℤ (RatFunc ℚ)).comp
        (PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)))) (refinedBivarGF .h) =
      PowerSeries.C (-((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) *
        (((PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) (refinedLayerGF 0 .g) :
            (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) +
          ((PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) (refinedLayerGF 0 .h) :
            (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) +
          ((PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) (refinedLayerGF 0 .k) :
            (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩))) *
        (PowerSeries.X - PowerSeries.C kernelRootU1Refined)⁻¹ :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [kernelRootU1Refined_ne_zero])).mpr
    refinedBivarGF_h_mul_laurent

/-- Cancelled rational form `K(u) = -z (t g₀ + h₀ + k₀) / (u - u₁)` in `(ℚ(t)⸨z⸩)⟦u⟧`. -/
theorem refinedBivarGF_k_laurent_eq :
    PowerSeries.map ((HahnSeries.ofPowerSeries ℤ (RatFunc ℚ)).comp
        (PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)))) (refinedBivarGF .k) =
      PowerSeries.C (-((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) *
        (HahnSeries.C RatFunc.X *
            ((PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) (refinedLayerGF 0 .g) :
              (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) +
          ((PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) (refinedLayerGF 0 .h) :
            (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) +
          ((PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) (refinedLayerGF 0 .k) :
            (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩))) *
        (PowerSeries.X - PowerSeries.C kernelRootU1Refined)⁻¹ :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [kernelRootU1Refined_ne_zero])).mpr
    refinedBivarGF_k_mul_laurent

private lemma constantCoeff_map_refinedBivarGF (L : SkewLayer4) :
    PowerSeries.constantCoeff (PowerSeries.map refinedLaurentLift (refinedBivarGF L)) =
      refinedLaurentLift (refinedLayerGF 0 L) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, coeff_refinedBivarGF]

private lemma z_sq_mul_zero_sum_laurent :
    zLaurent ^ 2 * (refinedLaurentLift (refinedLayerGF 0 .g) +
        refinedLaurentLift (refinedLayerGF 0 .h) + refinedLaurentLift (refinedLayerGF 0 .k)) =
      1 - zLaurent ^ 2 - zLaurent * kernelRootU1Refined := by
  have hc := congrArg PowerSeries.constantCoeff refinedBivarGF_f_mul_laurent
  rw [map_mul, map_mul, map_sub, constantCoeff_map_refinedBivarGF, refinedLayerGF_zero_f, map_one,
    PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_C] at hc
  linear_combination -hc

private lemma zero_g_mul_u1_laurent :
    refinedLaurentLift (refinedLayerGF 0 .g) * kernelRootU1Refined = zLaurent := by
  have hc := congrArg PowerSeries.constantCoeff refinedBivarGF_g_mul_laurent
  rw [map_mul, map_sub, constantCoeff_map_refinedBivarGF, PowerSeries.constantCoeff_X,
    PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C] at hc
  linear_combination -hc

private lemma zero_h_mul_z_u1_laurent :
    refinedLaurentLift (refinedLayerGF 0 .h) * (zLaurent * kernelRootU1Refined) =
      1 - zLaurent ^ 2 - zLaurent * kernelRootU1Refined := by
  have hc := congrArg PowerSeries.constantCoeff refinedBivarGF_h_mul_laurent
  rw [map_mul, map_sub, constantCoeff_map_refinedBivarGF, PowerSeries.constantCoeff_X,
    PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C] at hc
  linear_combination -zLaurent * hc + z_sq_mul_zero_sum_laurent

private lemma zero_k_mul_den_laurent :
    refinedLaurentLift (refinedLayerGF 0 .k) * (zLaurent * kernelRootU1Refined *
        (kernelRootU1Refined + HahnSeries.C RatFunc.X * zLaurent - zLaurent)) =
      (1 - zLaurent ^ 2 - zLaurent * kernelRootU1Refined) *
        (HahnSeries.C RatFunc.X * kernelRootU1Refined - HahnSeries.C RatFunc.X * zLaurent +
          zLaurent) := by
  let d₀ := kernelRootU1Refined + HahnSeries.C RatFunc.X * zLaurent - zLaurent
  refine mul_left_cancel₀ coe_X_laurent_ratFunc_ne_zero ?_
  linear_combination kernelRootU1Refined * d₀ * z_sq_mul_zero_sum_laurent -
    zLaurent ^ 2 * d₀ * zero_g_mul_u1_laurent - zLaurent * d₀ * zero_h_mul_z_u1_laurent -
    kernelRootU1Refined_eq

/-- Closed form `g₀ = z / u₁` in `ℚ(t)⸨z⸩` obtained by evaluating `G(u)` at `u = 0`. -/
theorem refinedLayerGF_zero_g_laurent :
    ((PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) (refinedLayerGF 0 .g) :
        (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) =
      ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) / kernelRootU1Refined :=
  (eq_div_iff kernelRootU1Refined_ne_zero).mpr zero_g_mul_u1_laurent

/-- Closed form `h₀ = (1 - z² - z u₁) / (z u₁)` in `ℚ(t)⸨z⸩` obtained by evaluating `H(u)` at
`u = 0`. -/
theorem refinedLayerGF_zero_h_laurent :
    ((PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) (refinedLayerGF 0 .h) :
        (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) =
      (1 - ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) ^ 2 -
        ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) * kernelRootU1Refined) /
        (((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) * kernelRootU1Refined) :=
  (eq_div_iff (mul_ne_zero coe_X_laurent_ratFunc_ne_zero kernelRootU1Refined_ne_zero)).mpr
    zero_h_mul_z_u1_laurent

/-- Closed form `k₀ = (1 - z² - z u₁)(t u₁ - t z + z) / (z u₁ (u₁ + t z - z))` in `ℚ(t)⸨z⸩`. -/
theorem refinedLayerGF_zero_k_laurent :
    ((PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) (refinedLayerGF 0 .k) :
        (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) =
      (1 - ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) ^ 2 -
          ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) * kernelRootU1Refined) *
        (HahnSeries.C RatFunc.X * kernelRootU1Refined -
          HahnSeries.C RatFunc.X * ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) +
          ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩)) /
        (((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) * kernelRootU1Refined *
          (kernelRootU1Refined +
            HahnSeries.C RatFunc.X * ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) -
            ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩))) :=
  (eq_div_iff (mul_ne_zero (mul_ne_zero coe_X_laurent_ratFunc_ne_zero kernelRootU1Refined_ne_zero)
    kernelRootU1Refined_add_sub_ne_zero)).mpr zero_k_mul_den_laurent

/-- Intermediate rational form for the total excursion generating function `1 + g₀ + h₀ + k₀` in
`ℚ(t)⸨z⸩`. -/
theorem one_add_refinedLayerGF_zero_sum_eq_mid :
    1 + ((PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) (refinedLayerGF 0 .g) :
          (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) +
        ((PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) (refinedLayerGF 0 .h) :
          (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) +
        ((PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) (refinedLayerGF 0 .k) :
          (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) =
      (-HahnSeries.C RatFunc.X * ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) *
          kernelRootU1Refined ^ 2 + HahnSeries.C RatFunc.X * kernelRootU1Refined +
        ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) ^ 3 * HahnSeries.C RatFunc.X -
        ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) ^ 2 * kernelRootU1Refined -
        ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) ^ 3 + kernelRootU1Refined) /
        (((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) * kernelRootU1Refined *
          (kernelRootU1Refined +
            HahnSeries.C RatFunc.X * ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) -
            ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩))) := by
  rw [eq_div_iff (mul_ne_zero
    (mul_ne_zero coe_X_laurent_ratFunc_ne_zero kernelRootU1Refined_ne_zero)
    kernelRootU1Refined_add_sub_ne_zero)]
  let d₀ := kernelRootU1Refined + HahnSeries.C RatFunc.X * zLaurent - zLaurent
  change (1 + refinedLaurentLift (refinedLayerGF 0 .g) + refinedLaurentLift (refinedLayerGF 0 .h) +
    refinedLaurentLift (refinedLayerGF 0 .k)) * (zLaurent * kernelRootU1Refined * d₀) = _
  linear_combination zLaurent * d₀ * zero_g_mul_u1_laurent + d₀ * zero_h_mul_z_u1_laurent +
    zero_k_mul_den_laurent

/-- Simplified closed form `1 + g₀ + h₀ + k₀ = (1 - z u₁) / z²` in `ℚ(t)⸨z⸩`. -/
theorem one_add_refinedLayerGF_zero_sum_eq :
    1 + ((PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) (refinedLayerGF 0 .g) :
          (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) +
        ((PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) (refinedLayerGF 0 .h) :
          (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) +
        ((PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) (refinedLayerGF 0 .k) :
          (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) =
      (1 - ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) * kernelRootU1Refined) /
        ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) ^ 2 := by
  rw [one_add_refinedLayerGF_zero_sum_eq_mid, div_eq_div_iff
    (mul_ne_zero (mul_ne_zero coe_X_laurent_ratFunc_ne_zero kernelRootU1Refined_ne_zero)
      kernelRootU1Refined_add_sub_ne_zero)
    (pow_ne_zero 2 coe_X_laurent_ratFunc_ne_zero)]
  linear_combination zLaurent * kernelRootU1Refined_eq

private lemma refinedTotalBivarGF_mul_laurent_sum :
    PowerSeries.map refinedLaurentLift refinedTotalBivarGF *
      (PowerSeries.C zLaurent * (PowerSeries.X - PowerSeries.C kernelRootU1Refined)) =
      PowerSeries.C (-1 - zLaurent ^ 2 *
        (HahnSeries.C RatFunc.X * refinedLaurentLift (refinedLayerGF 0 .g) +
          refinedLaurentLift (refinedLayerGF 0 .h) +
          refinedLaurentLift (refinedLayerGF 0 .k))) := by
  rw [refinedTotalBivarGF_eq_sum_layers, SkewLayer4.sum_univ]; simp only [map_add]
  have hf := refinedBivarGF_f_mul_laurent
  have hg := congrArg (PowerSeries.C zLaurent * ·) refinedBivarGF_g_mul_laurent
  have hh := congrArg (PowerSeries.C zLaurent * ·) refinedBivarGF_h_mul_laurent
  have hk := congrArg (PowerSeries.C zLaurent * ·) refinedBivarGF_k_mul_laurent
  rw [← PowerSeries.C.map_mul] at hg hh hk
  have hcomb :
      (PowerSeries.map refinedLaurentLift (refinedBivarGF .f) +
        PowerSeries.map refinedLaurentLift (refinedBivarGF .g) +
        PowerSeries.map refinedLaurentLift (refinedBivarGF .h) +
        PowerSeries.map refinedLaurentLift (refinedBivarGF .k)) *
      (PowerSeries.C zLaurent * (PowerSeries.X - PowerSeries.C kernelRootU1Refined)) =
      PowerSeries.map refinedLaurentLift (refinedBivarGF .f) *
        (PowerSeries.C zLaurent * (PowerSeries.X - PowerSeries.C kernelRootU1Refined)) +
      PowerSeries.C zLaurent * (PowerSeries.map refinedLaurentLift (refinedBivarGF .g) *
        (PowerSeries.X - PowerSeries.C kernelRootU1Refined)) +
      PowerSeries.C zLaurent * (PowerSeries.map refinedLaurentLift (refinedBivarGF .h) *
        (PowerSeries.X - PowerSeries.C kernelRootU1Refined)) +
      PowerSeries.C zLaurent * (PowerSeries.map refinedLaurentLift (refinedBivarGF .k) *
        (PowerSeries.X - PowerSeries.C kernelRootU1Refined)) := by ring
  rw [hcomb, hf, hg, hh, hk]; simp only [← PowerSeries.C.map_add]; congr 1; ring

/-- Intermediate rational form for the triple generating function `F(u) + G(u) + H(u) + K(u)` in
`(ℚ(t)⸨z⸩)⟦u⟧`. -/
theorem refinedTotalBivarGF_laurent_eq_mid :
    PowerSeries.map ((HahnSeries.ofPowerSeries ℤ (RatFunc ℚ)).comp
        (PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)))) refinedTotalBivarGF =
      PowerSeries.C (((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) ^ 4 *
          HahnSeries.C RatFunc.X - kernelRootU1Refined ^ 2 +
        HahnSeries.C RatFunc.X * ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) ^ 2 *
          kernelRootU1Refined ^ 2 +
        ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) ^ 3 * kernelRootU1Refined +
        ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) ^ 2 * kernelRootU1Refined ^ 2 -
        2 * kernelRootU1Refined * HahnSeries.C RatFunc.X *
          ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) -
        HahnSeries.C RatFunc.X ^ 2 * ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) ^ 4) *
        (PowerSeries.C (kernelRootU1Refined *
          (kernelRootU1Refined +
            HahnSeries.C RatFunc.X * ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) -
            ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩)) *
          ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩)) *
          (PowerSeries.X - PowerSeries.C kernelRootU1Refined))⁻¹ := by
  let t_L : LaurentSeries (RatFunc ℚ) := HahnSeries.C RatFunc.X
  let d₀ := kernelRootU1Refined + t_L * zLaurent - zLaurent
  let d := kernelRootU1Refined * d₀
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (constantCoeff_C_mul_X_sub_u1_ne_zero
    (mul_ne_zero (mul_ne_zero kernelRootU1Refined_ne_zero kernelRootU1Refined_add_sub_ne_zero)
      coe_X_laurent_ratFunc_ne_zero))]
  have hmul := congrArg (PowerSeries.C d * ·) refinedTotalBivarGF_mul_laurent_sum
  change PowerSeries.map refinedLaurentLift refinedTotalBivarGF *
    (PowerSeries.C (d * zLaurent) * (PowerSeries.X - PowerSeries.C kernelRootU1Refined)) = _
  rw [show PowerSeries.map refinedLaurentLift refinedTotalBivarGF *
        (PowerSeries.C (d * zLaurent) * (PowerSeries.X - PowerSeries.C kernelRootU1Refined)) =
      PowerSeries.C d * (PowerSeries.map refinedLaurentLift refinedTotalBivarGF *
        (PowerSeries.C zLaurent * (PowerSeries.X - PowerSeries.C kernelRootU1Refined))) by
      rw [PowerSeries.C.map_mul]; ring, hmul, ← PowerSeries.C.map_mul]
  congr 1; refine mul_left_cancel₀ coe_X_laurent_ratFunc_ne_zero ?_
  dsimp only [d, d₀, t_L]
  linear_combination -zLaurent ^ 3 * t_L * d₀ * zero_g_mul_u1_laurent -
    zLaurent ^ 2 * d₀ * zero_h_mul_z_u1_laurent - zLaurent ^ 2 * zero_k_mul_den_laurent

private lemma refinedTotalBivarGF_mul_laurent :
    PowerSeries.map refinedLaurentLift refinedTotalBivarGF *
      (PowerSeries.C (zLaurent ^ 2) * (PowerSeries.X - PowerSeries.C kernelRootU1Refined)) =
      PowerSeries.C (kernelRootU1Refined * (zLaurent * kernelRootU1Refined - 1)) := by
  have hmul := congrArg (PowerSeries.C zLaurent * ·) refinedTotalBivarGF_mul_laurent_sum
  rw [show PowerSeries.map refinedLaurentLift refinedTotalBivarGF *
        (PowerSeries.C (zLaurent ^ 2) * (PowerSeries.X - PowerSeries.C kernelRootU1Refined)) =
      PowerSeries.C zLaurent * (PowerSeries.map refinedLaurentLift refinedTotalBivarGF *
        (PowerSeries.C zLaurent * (PowerSeries.X - PowerSeries.C kernelRootU1Refined))) by
      rw [sq, PowerSeries.C.map_mul]; ring, hmul, ← PowerSeries.C.map_mul]
  congr 1; refine mul_left_cancel₀ kernelRootU1Refined_ne_zero ?_
  linear_combination -zLaurent * kernelRootU1Refined * z_sq_mul_zero_sum_laurent -
    zLaurent ^ 3 * (HahnSeries.C RatFunc.X - 1) * zero_g_mul_u1_laurent - kernelRootU1Refined_eq

/-- Simplified closed form `F(u) + G(u) + H(u) + K(u) = u₁ (z u₁ - 1) / (z² (u - u₁))` in
`(ℚ(t)⸨z⸩)⟦u⟧`. -/
theorem refinedTotalBivarGF_laurent_eq :
    PowerSeries.map ((HahnSeries.ofPowerSeries ℤ (RatFunc ℚ)).comp
        (PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)))) refinedTotalBivarGF =
      PowerSeries.C (kernelRootU1Refined *
        (((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) * kernelRootU1Refined - 1)) *
        (PowerSeries.C (((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) ^ 2) *
          (PowerSeries.X - PowerSeries.C kernelRootU1Refined))⁻¹ :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (constantCoeff_C_mul_X_sub_u1_ne_zero
    (pow_ne_zero 2 coe_X_laurent_ratFunc_ne_zero))).mpr refinedTotalBivarGF_mul_laurent

/-- Coefficient extraction `[u^k] (F(u) + G(u) + H(u) + K(u)) = (1 - z u₁) / (z² u₁ᵏ)` for the
generating function of partial skew Dyck paths ending at level `k`. -/
theorem refinedLevelGF_laurent_eq (k : ℕ) :
    ((PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) (refinedLevelGF k) :
        (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) =
      (1 - ((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) * kernelRootU1Refined) /
        (((PowerSeries.X : (RatFunc ℚ)⟦X⟧) : (RatFunc ℚ)⸨X⸩) ^ 2 * kernelRootU1Refined ^ k) := by
  have hz2 : zLaurent ^ 2 ≠ 0 := pow_ne_zero 2 coe_X_laurent_ratFunc_ne_zero
  have hu := kernelRootU1Refined_ne_zero
  have hprod : PowerSeries.map refinedLaurentLift refinedTotalBivarGF =
      PowerSeries.C
        (kernelRootU1Refined * (zLaurent * kernelRootU1Refined - 1) * (zLaurent ^ 2)⁻¹) *
        PowerSeries.map refinedLaurentLift invSubKernelRootU1Refined := by
    have hmul := congrArg
      (· * (PowerSeries.C ((zLaurent ^ 2)⁻¹) *
        PowerSeries.map refinedLaurentLift invSubKernelRootU1Refined))
      refinedTotalBivarGF_mul_laurent
    have hunit :
        (PowerSeries.C (zLaurent ^ 2) * (PowerSeries.X - PowerSeries.C kernelRootU1Refined)) *
          (PowerSeries.C ((zLaurent ^ 2)⁻¹) *
            PowerSeries.map refinedLaurentLift invSubKernelRootU1Refined) = 1 := by
      calc (PowerSeries.C (zLaurent ^ 2) * (PowerSeries.X - PowerSeries.C kernelRootU1Refined)) *
            (PowerSeries.C ((zLaurent ^ 2)⁻¹) *
              PowerSeries.map refinedLaurentLift invSubKernelRootU1Refined)
          = (PowerSeries.C (zLaurent ^ 2) * PowerSeries.C ((zLaurent ^ 2)⁻¹)) *
              ((PowerSeries.X - PowerSeries.C kernelRootU1Refined) *
                PowerSeries.map refinedLaurentLift invSubKernelRootU1Refined) := by ring
        _ = PowerSeries.C (zLaurent ^ 2 * (zLaurent ^ 2)⁻¹) * 1 := by
            rw [← PowerSeries.C.map_mul, invSubKernelRootU1Refined_mul_X_sub_C]
        _ = 1 := by rw [mul_inv_cancel₀ hz2, map_one, mul_one]
    rw [mul_assoc, hunit, mul_one, ← mul_assoc, ← PowerSeries.C.map_mul] at hmul; exact hmul
  have htot := congrArg (PowerSeries.coeff k) hprod
  rw [PowerSeries.coeff_map, coeff_refinedTotalBivarGF, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_map, coeff_invSubKernelRootU1Refined, map_neg, map_pow,
    refinedLaurentLift_inv_u1] at htot
  change refinedLaurentLift (refinedLevelGF k) = _
  rw [htot, eq_div_iff (mul_ne_zero hz2 (pow_ne_zero k hu))]
  have hz_inv : (zLaurent ^ 2)⁻¹ * zLaurent ^ 2 = 1 := inv_mul_cancel₀ hz2
  have hu_inv : kernelRootU1Refined * (kernelRootU1Refined⁻¹ ^ (k + 1) * kernelRootU1Refined ^ k) =
      1 := by
    rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ hu, one_pow, mul_one, mul_inv_cancel₀ hu]
  calc kernelRootU1Refined * (zLaurent * kernelRootU1Refined - 1) * (zLaurent ^ 2)⁻¹ *
        -(kernelRootU1Refined⁻¹ ^ (k + 1)) * (zLaurent ^ 2 * kernelRootU1Refined ^ k)
      = (1 - zLaurent * kernelRootU1Refined) * ((zLaurent ^ 2)⁻¹ * zLaurent ^ 2) *
          (kernelRootU1Refined * (kernelRootU1Refined⁻¹ ^ (k + 1) * kernelRootU1Refined ^ k)) := by
          ring
    _ = 1 - zLaurent * kernelRootU1Refined := by rw [hz_inv, hu_inv, mul_one, mul_one]

/-! ### 4. OEIS A128728 combinatorial bridge and initial refined excursion polynomials -/

/-- Exact identification of the combinatorial level-`0` generating function `refinedLevelGF 0` with
the algebraic series `skewRefinedEvenSeries` in `(ℚ[t])⟦z⟧`. -/
theorem refinedLevelGF_zero_eq_skewRefinedEvenSeries :
    refinedLevelGF 0 = skewRefinedEvenSeries := by
  have h0 := refinedLevelGF_laurent_eq 0
  rw [pow_zero, mul_one, one_sub_X_mul_kernelRootU1Refined_div_X_sq] at h0
  exact PowerSeries.map_injective _ (FaithfulSMul.algebraMap_injective (Polynomial ℚ) (RatFunc ℚ))
    (HahnSeries.ofPowerSeries_injective h0)

/-- Combinatorial identification of `[Z^n] skewRefinedHalfSeries` with the refined excursion
polynomial `skewLevelPoly (2 * n) 0` (OEIS A128728). -/
@[grind =]
theorem coeff_skewRefinedHalfSeries_eq_skewLevelPoly (n : ℕ) :
    PowerSeries.coeff n skewRefinedHalfSeries = skewLevelPoly (2 * n) 0 := by
  rw [← coeff_two_mul_skewRefinedEvenSeries, ← refinedLevelGF_zero_eq_skewRefinedEvenSeries,
    coeff_refinedLevelGF]

/-- Coefficient `[t^c][Z^n]` of `skewRefinedHalfSeries` counts skew Dyck excursions of semilength
`n` with exactly `c` contiguous `up--down--red` configurations (OEIS A128728). -/
theorem coeff_coeff_skewRefinedHalfSeries_eq_card (n c : ℕ) :
    (PowerSeries.coeff n skewRefinedHalfSeries).coeff c =
      (Fintype.card { p : SkewDyckPath n // countUDL p.1 = c } : ℚ) := by
  rw [coeff_skewRefinedHalfSeries_eq_skewLevelPoly, coeff_skewLevelPoly]

/-- Initial refined excursion polynomial at walk length `0`: `1`. -/
@[simp, grind =]
theorem skewLevelPoly_zero_zero : skewLevelPoly 0 0 = 1 := by
  simpa [coeff_skewRefinedHalfSeries_eq_skewLevelPoly] using coeff_zero_skewRefinedHalfSeries

/-- Initial refined excursion polynomial at walk length `2`: `1`. -/
@[simp, grind =]
theorem skewLevelPoly_two_zero : skewLevelPoly 2 0 = 1 := by
  simpa [coeff_skewRefinedHalfSeries_eq_skewLevelPoly] using coeff_one_skewRefinedHalfSeries

/-- Initial refined excursion polynomial at walk length `4`: `2 + t`. -/
theorem skewLevelPoly_four_zero : skewLevelPoly 4 0 = 2 + Polynomial.X := by
  simpa [coeff_skewRefinedHalfSeries_eq_skewLevelPoly] using coeff_two_skewRefinedHalfSeries

/-- Initial refined excursion polynomial at walk length `6`: `6 + 4 t`. -/
theorem skewLevelPoly_six_zero : skewLevelPoly 6 0 = 6 + 4 * Polynomial.X := by
  simpa [coeff_skewRefinedHalfSeries_eq_skewLevelPoly] using coeff_three_skewRefinedHalfSeries

/-- Initial refined excursion polynomial at walk length `8`: `20 + 16 t`. -/
theorem skewLevelPoly_eight_zero : skewLevelPoly 8 0 = 20 + 16 * Polynomial.X := by
  simpa [coeff_skewRefinedHalfSeries_eq_skewLevelPoly] using coeff_four_skewRefinedHalfSeries

/-- Initial refined excursion polynomial at walk length `10`: `71 + 64 t + 2 t²`. -/
theorem skewLevelPoly_ten_zero :
    skewLevelPoly 10 0 = 71 + 64 * Polynomial.X + 2 * Polynomial.X ^ 2 := by
  simpa [coeff_skewRefinedHalfSeries_eq_skewLevelPoly] using coeff_five_skewRefinedHalfSeries

/-- Initial refined excursion polynomial at walk length `12`: `262 + 261 t + 20 t²`. -/
theorem skewLevelPoly_twelve_zero :
    skewLevelPoly 12 0 = 262 + 261 * Polynomial.X + 20 * Polynomial.X ^ 2 := by
  simpa [coeff_skewRefinedHalfSeries_eq_skewLevelPoly] using coeff_six_skewRefinedHalfSeries

/-- The formal power series of half-length refined excursion polynomials coincides with
`skewRefinedHalfSeries`. -/
theorem mk_skewLevelPoly_even_zero_eq_skewRefinedHalfSeries :
    (PowerSeries.mk fun n ↦ skewLevelPoly (2 * n) 0) = skewRefinedHalfSeries := by
  apply PowerSeries.ext; intro n; simp [coeff_skewRefinedHalfSeries_eq_skewLevelPoly]

/-- The combinatorial half-length refined excursion generating function satisfies the OEIS A128728
cubic algebraic equation `Z² R³ - Z (2 - Z) R² + (1 - Z²) R - 1 + Z + Z² - t Z² = 0`. -/
theorem mk_skewLevelPoly_even_zero_cubic :
    PowerSeries.X ^ 2 * (PowerSeries.mk fun n ↦ skewLevelPoly (2 * n) 0) ^ 3 -
      PowerSeries.X * (2 - PowerSeries.X) *
        (PowerSeries.mk fun n ↦ skewLevelPoly (2 * n) 0) ^ 2 +
      (1 - PowerSeries.X ^ 2) * (PowerSeries.mk fun n ↦ skewLevelPoly (2 * n) 0) -
      1 + PowerSeries.X + PowerSeries.X ^ 2 -
      PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 = 0 := by
  rw [mk_skewLevelPoly_even_zero_eq_skewRefinedHalfSeries]
  exact skewRefinedHalfSeries_cubic

end KernelCancellation

end Papers.arxiv_2203_10516
