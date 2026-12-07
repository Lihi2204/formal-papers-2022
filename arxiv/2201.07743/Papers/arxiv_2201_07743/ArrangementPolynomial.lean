module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Evan Schwartz, "Conway's Nightmare:
   Brahmagupta and Butterflies", arXiv:2201.07743 (v4), https://arxiv.org/abs/2201.07743.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07743.LineArrangement
public import Mathlib.Algebra.MvPolynomial.Degrees

import TauCeti.Algebra.MvPolynomial.Fin.Two

/-!
# Polynomial Degree, Root-Multiplicity Proportionality, and Constancy on $L(\rho, \sigma)$

This module formalizes the polynomial degree and root-multiplicity argument from Richard Evan
Schwartz's *Conway's Nightmare: Brahmagupta and Butterflies* (`arXiv:2201.07743v4`, `brahma.tex`
lines 196--216):

* **Bivariate polynomials on `L(ρ, σ) ≅ ℝ²`**: `signedSideAPoly`, `signedSideDPoly`,
  `signedSideCPoly`, `signedSideBPoly` are degree-`≤ 1` polynomials evaluating to the signed side
  lengths; `signedAreaPoly` (built from determinants of vertex coordinate polynomials) has total
  degree `≤ 2`; and `signedBrahmaguptaMvPoly` has total degree `≤ 4`.
* **Root-multiplicity proportionality (`brahma.tex` lines 211--216)**: any bivariate real
  polynomial of total degree `≤ m + k` divisible by `X 0 ^ m * X 1 ^ k` is a scalar multiple of
  `X 0 ^ m * X 1 ^ k`. Vanishing along `x = 0` and `y = 0` (the butterfly lines) therefore forces
  `A(x, y) ∝ x * y` and `B ^ 2(x, y) ∝ (x * y) ^ 2` without computing coefficients, implying that
  `brahmaguptaRatio` is constant across the convex chamber of `L(ρ, σ)`.

## Main declarations

* `Papers.arxiv_2201_07743.signedAreaPoly`: degree-`≤ 2` signed-area polynomial on `L(ρ, σ)`.
* `Papers.arxiv_2201_07743.signedBrahmaguptaMvPoly`: degree-`≤ 4` Brahmagupta polynomial.
* `Papers.arxiv_2201_07743.mvPoly_X_zero_dvd_of_eval_zero`,
  `Papers.arxiv_2201_07743.mvPoly_X_one_dvd_of_eval_zero`,
  `Papers.arxiv_2201_07743.mvPoly_eq_C_mul_X_pow`: bivariate root-multiplicity proportionality.
* `Papers.arxiv_2201_07743.signedAreaPoly_eq_C_mul_X_mul_X`,
  `Papers.arxiv_2201_07743.signedBrahmaguptaMvPoly_eq_C_mul_X_sq`: proportionality of `A` and
  `B ^ 2` to `x * y` and `(x * y) ^ 2`.
* `Papers.arxiv_2201_07743.brahmaguptaRatio_arrangementQuad_reverse_const`: constancy of
  `brahmaguptaRatio` on the convex chamber of `L(ρ, σ)`.

## Source correspondence

* `brahma.tex` lines 196--216:
  `signedSideAPoly`, `signedSideDPoly`, `signedSideCPoly`, `signedSideBPoly`,
  `signedAreaPoly`, `signedBrahmaguptaMvPoly`, `mvPoly_X_zero_dvd_of_eval_zero`,
  `mvPoly_X_one_dvd_of_eval_zero`, `mvPoly_eq_C_mul_X_pow`, `signedAreaPoly_eq_C_mul_X_mul_X`,
  `signedBrahmaguptaMvPoly_eq_C_mul_X_sq`, `brahmaguptaRatio_arrangementQuad_reverse_const`.

## Formalization Notes

None.
-/

public section

open EuclideanGeometry

namespace Papers.arxiv_2201_07743

private noncomputable def coordPoly (c₀ cx cy : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C c₀ + MvPolynomial.C cx * MvPolynomial.X 0 + MvPolynomial.C cy * MvPolynomial.X 1

private lemma totalDegree_sub_le (p q : MvPolynomial (Fin 2) ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  have hneg : (-q).totalDegree = q.totalDegree := by
    have hsupp : (-q).support = q.support := by
      ext s; simp [MvPolynomial.mem_support_iff]
    simp only [MvPolynomial.totalDegree, hsupp]
  rw [sub_eq_add_neg, ← hneg]
  exact MvPolynomial.totalDegree_add p (-q)

private lemma totalDegree_coordPoly_le_one (c₀ cx cy : ℝ) :
    (coordPoly c₀ cx cy).totalDegree ≤ 1 := by
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · simp
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
  · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)

/-- Linear signed side-length polynomial `a(x, y)` on `L(ρ, σ) ≅ ℝ²`. -/
noncomputable def signedSideAPoly (ρ σ : ℝ) : MvPolynomial (Fin 2) ℝ :=
  coordPoly 0 (-(2 * σ * Real.sqrt (1 + ρ ^ 2) / (σ ^ 2 - ρ ^ 2) * ρ))
    (2 * σ * Real.sqrt (1 + ρ ^ 2) / (σ ^ 2 - ρ ^ 2))

/-- Linear signed side-length polynomial `d(x, y)` on `L(ρ, σ) ≅ ℝ²`. -/
noncomputable def signedSideDPoly (ρ σ : ℝ) : MvPolynomial (Fin 2) ℝ :=
  coordPoly 0 (2 * ρ * Real.sqrt (1 + σ ^ 2) / (σ ^ 2 - ρ ^ 2) * σ)
    (2 * ρ * Real.sqrt (1 + σ ^ 2) / (σ ^ 2 - ρ ^ 2))

/-- Linear signed side-length polynomial `c(x, y)` on `L(ρ, σ) ≅ ℝ²`. -/
noncomputable def signedSideCPoly (ρ σ : ℝ) : MvPolynomial (Fin 2) ℝ :=
  coordPoly 0 (2 * σ * Real.sqrt (1 + ρ ^ 2) / (σ ^ 2 - ρ ^ 2) * ρ)
    (2 * σ * Real.sqrt (1 + ρ ^ 2) / (σ ^ 2 - ρ ^ 2))

/-- Linear signed side-length polynomial `b(x, y)` on `L(ρ, σ) ≅ ℝ²`. -/
noncomputable def signedSideBPoly (ρ σ : ℝ) : MvPolynomial (Fin 2) ℝ :=
  coordPoly 0 (2 * ρ * Real.sqrt (1 + σ ^ 2) / (σ ^ 2 - ρ ^ 2) * σ)
    (-(2 * ρ * Real.sqrt (1 + σ ^ 2) / (σ ^ 2 - ρ ^ 2)))

/-- Degree-`≤ 2` signed-area polynomial `A(x, y)` on `L(ρ, σ) ≅ ℝ²`, formed from determinants of
the linear vertex coordinate polynomials of `arrangementQuad`. -/
noncomputable def signedAreaPoly (ρ σ : ℝ) : MvPolynomial (Fin 2) ℝ :=
  let vx0 := coordPoly 0 (σ / (σ - ρ)) (-1 / (σ - ρ))
  let vy0 := coordPoly 0 (ρ * (σ / (σ - ρ))) (ρ * (-1 / (σ - ρ)))
  let vx1 := coordPoly 0 (σ / (σ + ρ)) (1 / (σ + ρ))
  let vy1 := coordPoly 0 (ρ * (σ / (σ + ρ))) (ρ * (1 / (σ + ρ)))
  let vx2 := coordPoly 0 (σ / (σ - ρ)) (1 / (σ - ρ))
  let vy2 := coordPoly 0 (-ρ * (σ / (σ - ρ))) (-ρ * (1 / (σ - ρ)))
  let vx3 := coordPoly 0 (σ / (σ + ρ)) (-1 / (σ + ρ))
  let vy3 := coordPoly 0 (-ρ * (σ / (σ + ρ))) (-ρ * (-1 / (σ + ρ)))
  MvPolynomial.C (2⁻¹ : ℝ) * ((vx2 - vx0) * (vy3 - vy1) - (vy2 - vy0) * (vx3 - vx1))

/-- Degree-`≤ 4` Brahmagupta polynomial `B ^ 2(x, y) = (s - a)(s - d)(s - c)(s - b)` on
`L(ρ, σ) ≅ ℝ²`. -/
noncomputable def signedBrahmaguptaMvPoly (ρ σ : ℝ) : MvPolynomial (Fin 2) ℝ :=
  let s := MvPolynomial.C (2⁻¹ : ℝ) *
    (signedSideAPoly ρ σ + signedSideDPoly ρ σ + signedSideCPoly ρ σ + signedSideBPoly ρ σ)
  (s - signedSideAPoly ρ σ) * (s - signedSideDPoly ρ σ) *
    (s - signedSideCPoly ρ σ) * (s - signedSideBPoly ρ σ)

/-- Evaluation of `signedAreaPoly ρ σ` at `(x, y)` equals `(arrangementQuad ρ σ x y).signedArea`. -/
@[simp] theorem eval_signedAreaPoly {ρ σ : ℝ} (h : σ ^ 2 ≠ ρ ^ 2) (x y : ℝ) :
    MvPolynomial.eval ![x, y] (signedAreaPoly ρ σ) =
      (arrangementQuad ρ σ x y).signedArea stdPlaneOrientation := by
  have hsub : σ - ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ + ρ) * h0)
  have hadd : σ + ρ ≠ 0 := fun h0 ↦ h (by linear_combination (σ - ρ) * h0)
  rw [Polygon.signedArea_four_eq_diag, stdPlaneOrientation_areaForm_apply]
  simp only [signedAreaPoly, coordPoly, map_mul, map_sub, map_add, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, vsub_eq_sub,
    PiLp.sub_apply, arrangementQuad_zero, arrangementQuad_one, arrangementQuad_two,
    arrangementQuad_three]
  field_simp [hsub, hadd]
  ring

/-- Evaluation of `signedBrahmaguptaMvPoly ρ σ` at `(x, y)` equals
`signedBrahmaguptaPoly ρ σ x y`. -/
@[simp] theorem eval_signedBrahmaguptaMvPoly {ρ σ : ℝ} (h : σ ^ 2 ≠ ρ ^ 2) (x y : ℝ) :
    MvPolynomial.eval ![x, y] (signedBrahmaguptaMvPoly ρ σ) = signedBrahmaguptaPoly ρ σ x y := by
  simp only [signedBrahmaguptaMvPoly, signedBrahmaguptaPoly_def, signedSideAPoly,
    signedSideDPoly, signedSideCPoly, signedSideBPoly, coordPoly, map_mul, map_sub, map_add,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, signedSideA_eq h, signedSideD_eq h, signedSideC_eq h, signedSideB_eq h]
  ring

private lemma finsupp_single_add_sub_eq_iff {s t : Fin 2 →₀ ℕ} (hs0 : 0 < s 0) :
    Finsupp.single 0 1 + (s - Finsupp.single 0 1) = t ↔ s = t := by
  have h : Finsupp.single 0 1 + (s - Finsupp.single 0 1) = s := by
    ext i
    fin_cases i <;> dsimp only [Fin.reduceFinMk, Fin.isValue]
    · simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same]
      omega
    · simp
  rw [h]

/-- Vanishing of a bivariate real polynomial along `x = 0` forces `X 0 ∣ P`. -/
theorem mvPoly_X_zero_dvd_of_eval_zero {P : MvPolynomial (Fin 2) ℝ}
    (h : ∀ y : ℝ, MvPolynomial.eval ![0, y] P = 0) :
    MvPolynomial.X 0 ∣ P := by
  classical
  let p0 : Polynomial ℝ :=
    ∑ s ∈ P.support with s 0 = 0, Polynomial.C (P.coeff s) * Polynomial.X ^ s 1
  have hp0 : ∀ y : ℝ, p0.eval y = 0 := by
    intro y
    rw [← h y]
    dsimp only [p0]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, MvPolynomial.eval_eq]
    rw [← Finset.sum_filter_add_sum_filter_not P.support (fun s : Fin 2 →₀ ℕ ↦ s 0 = 0)]
    have hkill :
        (∑ s ∈ P.support with ¬ s 0 = 0,
          P.coeff s * ∏ i ∈ s.support, ![0, y] i ^ s i) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hs0 : s 0 ≠ 0 := (Finset.mem_filter.mp hs).2
      have h0mem : (0 : Fin 2) ∈ s.support := Finsupp.mem_support_iff.mpr hs0
      rw [← Finset.mul_prod_erase s.support _ h0mem, Matrix.cons_val_zero, zero_pow hs0,
        zero_mul, mul_zero]
    rw [hkill, add_zero]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs0 : s 0 = 0 := (Finset.mem_filter.mp hs).2
    have hprod : (∏ i ∈ s.support, ![0, y] i ^ s i) = y ^ s 1 := by
      by_cases hs1 : s 1 = 0
      · have hse : s = 0 := by ext i; fin_cases i <;> [exact hs0; exact hs1]
        simp [hse]
      · have hsup : s.support = {1} := by
          ext i; fin_cases i <;> simp [Finsupp.mem_support_iff, hs0, hs1]
        simp [hsup]
    rw [hprod]
  have hp0_eq : p0 = 0 := Polynomial.funext fun y ↦ by simp [hp0 y]
  have hcoeff0 : ∀ s : Fin 2 →₀ ℕ, s 0 = 0 → P.coeff s = 0 := by
    intro s hs0
    by_contra hc
    have hsmem : s ∈ P.support.filter (fun t : Fin 2 →₀ ℕ ↦ t 0 = 0) :=
      Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hc, hs0⟩
    have hcp : p0.coeff (s 1) = P.coeff s := by
      change (Polynomial.lcoeff ℝ (s 1)) p0 = P.coeff s
      dsimp only [p0]
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single_of_mem s hsmem]
      · simp
      · intro t ht hts
        have ht0 : t 0 = 0 := (Finset.mem_filter.mp ht).2
        simp only [ite_eq_right_iff]
        intro ht1
        exfalso; apply hts
        ext i; fin_cases i
        · exact ht0.trans hs0.symm
        · exact ht1.symm
    rw [hp0_eq, Polynomial.coeff_zero] at hcp
    exact hc hcp.symm
  refine ⟨∑ s ∈ P.support with 0 < s 0,
    MvPolynomial.monomial (s - Finsupp.single 0 1) (P.coeff s), ?_⟩
  ext t
  rw [Finset.mul_sum]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  by_cases ht0 : t 0 = 0
  · rw [hcoeff0 t ht0]
    symm
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro heq
    have hpos : 0 < s 0 := (Finset.mem_filter.mp hs).2
    have hst := (finsupp_single_add_sub_eq_iff hpos).mp heq
    rw [hst] at hpos
    omega
  · have htpos : 0 < t 0 := Nat.pos_of_ne_zero ht0
    by_cases htc : P.coeff t = 0
    · rw [htc]
      symm
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro heq
      have hpos : 0 < s 0 := (Finset.mem_filter.mp hs).2
      rw [(finsupp_single_add_sub_eq_iff hpos).mp heq]
      exact htc
    · have htmem : t ∈ P.support.filter (fun s : Fin 2 →₀ ℕ ↦ 0 < s 0) :=
        Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr htc, htpos⟩
      symm
      rw [Finset.sum_eq_single_of_mem t htmem]
      · simp only [MvPolynomial.coeff_monomial, finsupp_single_add_sub_eq_iff htpos, ↓reduceIte]
      · intro s hs hst
        have hspos : 0 < s 0 := (Finset.mem_filter.mp hs).2
        simp only [MvPolynomial.coeff_monomial, finsupp_single_add_sub_eq_iff hspos]
        split_ifs with heq
        · exact absurd heq hst
        · rfl

/-- Vanishing of a bivariate real polynomial along `y = 0` forces `X 1 ∣ P`. -/
theorem mvPoly_X_one_dvd_of_eval_zero {P : MvPolynomial (Fin 2) ℝ}
    (h : ∀ x : ℝ, MvPolynomial.eval ![x, 0] P = 0) :
    MvPolynomial.X 1 ∣ P := by
  let sw : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
  have hsw : ∀ y : ℝ, MvPolynomial.eval ![0, y] (sw P) = 0 := by
    intro y
    rw [MvPolynomial.eval_rename]
    have hev : (![0, y] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![y, 0] := by
      ext i; fin_cases i <;> simp
    rw [hev]
    exact h y
  obtain ⟨q, hq⟩ := mvPoly_X_zero_dvd_of_eval_zero hsw
  refine ⟨sw q, ?_⟩
  have hinv := congrArg sw hq
  have hswap_self : sw (sw P) = P := by
    change MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
      (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P) = P
    rw [MvPolynomial.rename_rename, show (⇑(Equiv.swap (0 : Fin 2) 1) ∘
      ⇑(Equiv.swap (0 : Fin 2) 1)) = id by ext i; simp, MvPolynomial.rename_id,
      AlgHom.id_apply]
  have hX : sw (MvPolynomial.X 0) = MvPolynomial.X 1 := by simp [sw]
  rw [hswap_self, map_mul, hX] at hinv
  exact hinv

/-- **Polynomial root-multiplicity proportionality (`brahma.tex` lines 211--216)**: a bivariate
polynomial of total degree `≤ m + k` divisible by `X 0 ^ m * X 1 ^ k` is a scalar multiple of
`X 0 ^ m * X 1 ^ k`. -/
theorem mvPoly_eq_C_mul_X_pow {P : MvPolynomial (Fin 2) ℝ} {m k : ℕ}
    (hdeg : P.totalDegree ≤ m + k)
    (hdvd : MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ k ∣ P) :
    ∃ c : ℝ, P = MvPolynomial.C c * (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ k) := by
  obtain ⟨q, hq⟩ := hdvd
  by_cases hq0 : q = 0
  · refine ⟨0, by rw [hq, hq0, mul_zero, map_zero, zero_mul]⟩
  · obtain ⟨s, hs, hsdeg⟩ := MvPolynomial.exists_mem_support_add_eq_totalDegree hq0
    let u : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 k
    have hmon : (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ k : MvPolynomial (Fin 2) ℝ) =
        MvPolynomial.monomial u 1 := by
      simp [u, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
    have hcoeff : P.coeff (u + s) = q.coeff s := by
      rw [hq, hmon, MvPolynomial.coeff_monomial_mul, one_mul]
    have hus_mem : u + s ∈ P.support :=
      MvPolynomial.mem_support_iff.mpr (hcoeff ▸ MvPolynomial.mem_support_iff.mp hs)
    have hle := MvPolynomial.add_le_totalDegree_of_mem_support hus_mem
    have hu0 : u 0 = m := by simp [u]
    have hu1 : u 1 = k := by simp [u]
    have hqdeg : q.totalDegree = 0 := by
      have : (u + s) 0 + (u + s) 1 ≤ m + k := le_trans hle hdeg
      simp only [Finsupp.coe_add, Pi.add_apply, hu0, hu1] at this
      omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hqdeg] at hq
    exact ⟨q.coeff 0, by rw [hq, mul_comm]⟩

/-- Purely from degree `≤ 2` and vanishing on butterfly lines `x = 0` and `y = 0`,
`signedAreaPoly ρ σ` is a constant multiple of `X 0 * X 1` (`brahma.tex` lines 197--204). -/
theorem signedAreaPoly_eq_C_mul_X_mul_X (ρ σ : ℝ) :
    ∃ cA : ℝ, signedAreaPoly ρ σ =
      MvPolynomial.C cA * (MvPolynomial.X 0 * MvPolynomial.X 1) := by
  have hdeg : (signedAreaPoly ρ σ).totalDegree ≤ 1 + 1 := by
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp only [MvPolynomial.totalDegree_C, zero_add]
    refine le_trans (totalDegree_sub_le _ _) (max_le ?_ ?_) <;>
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_ <;>
      exact add_le_add
        (le_trans (totalDegree_sub_le _ _)
          (max_le (totalDegree_coordPoly_le_one _ _ _) (totalDegree_coordPoly_le_one _ _ _)))
        (le_trans (totalDegree_sub_le _ _)
          (max_le (totalDegree_coordPoly_le_one _ _ _) (totalDegree_coordPoly_le_one _ _ _)))
  have hx0 : MvPolynomial.X 0 ∣ signedAreaPoly ρ σ := by
    refine mvPoly_X_zero_dvd_of_eval_zero fun y ↦ ?_
    simp only [signedAreaPoly, coordPoly, map_mul, map_sub, map_add, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    ring
  have hxy : ∀ x : ℝ, MvPolynomial.eval ![x, 0] (signedAreaPoly ρ σ) = 0 := by
    intro x
    simp only [signedAreaPoly, coordPoly, map_mul, map_sub, map_add, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    ring
  obtain ⟨q, hq⟩ := hx0
  have hq0 : ∀ x : ℝ, MvPolynomial.eval ![x, 0] q = 0 := by
    let u : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 0] q
    have hu : ∀ x : ℝ, Polynomial.eval x u = MvPolynomial.eval ![x, 0] q := by
      intro x
      change Polynomial.evalRingHom x (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 0] q) =
        MvPolynomial.eval₂ (RingHom.id ℝ) ![x, 0] q
      rw [MvPolynomial.hom_eval₂]
      congr 1
      · ext r; simp
      · ext i; fin_cases i <;> simp
    have hux : Polynomial.X * u = 0 := by
      refine Polynomial.funext fun x ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_X, hu, Polynomial.eval_zero]
      have hx := hxy x
      rw [hq, map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero] at hx
      exact hx
    have hu0 : u = 0 := (mul_eq_zero.mp hux).resolve_left Polynomial.X_ne_zero
    intro x
    rw [← hu x, hu0, Polynomial.eval_zero]
  obtain ⟨r, hr⟩ := mvPoly_X_one_dvd_of_eval_zero hq0
  have hdvd : MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 1 ∣ signedAreaPoly ρ σ :=
    ⟨r, by rw [hq, hr, pow_one, pow_one]; ring⟩
  simpa using mvPoly_eq_C_mul_X_pow hdeg hdvd

/-- Purely from degree `≤ 4` and double vanishing along `x = 0` and `y = 0`,
`signedBrahmaguptaMvPoly ρ σ` is a constant multiple of `(X 0 * X 1) ^ 2`
(`brahma.tex` lines 196--204). -/
theorem signedBrahmaguptaMvPoly_eq_C_mul_X_sq (ρ σ : ℝ) :
    ∃ cB : ℝ, signedBrahmaguptaMvPoly ρ σ =
      MvPolynomial.C cB * (MvPolynomial.X 0 * MvPolynomial.X 1) ^ 2 := by
  let a := signedSideAPoly ρ σ
  let d := signedSideDPoly ρ σ
  let c := signedSideCPoly ρ σ
  let b := signedSideBPoly ρ σ
  let s := MvPolynomial.C (2⁻¹ : ℝ) * (a + d + c + b)
  have ha_deg : a.totalDegree ≤ 1 := totalDegree_coordPoly_le_one _ _ _
  have hd_deg : d.totalDegree ≤ 1 := totalDegree_coordPoly_le_one _ _ _
  have hc_deg : c.totalDegree ≤ 1 := totalDegree_coordPoly_le_one _ _ _
  have hb_deg : b.totalDegree ≤ 1 := totalDegree_coordPoly_le_one _ _ _
  have hsdeg : s.totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp only [MvPolynomial.totalDegree_C, zero_add]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ hb_deg)
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ hc_deg)
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le ha_deg hd_deg)
  have hsa_deg : (s - a).totalDegree ≤ 1 := le_trans (totalDegree_sub_le _ _) (max_le hsdeg ha_deg)
  have hsd_deg : (s - d).totalDegree ≤ 1 := le_trans (totalDegree_sub_le _ _) (max_le hsdeg hd_deg)
  have hsc_deg : (s - c).totalDegree ≤ 1 := le_trans (totalDegree_sub_le _ _) (max_le hsdeg hc_deg)
  have hsb_deg : (s - b).totalDegree ≤ 1 := le_trans (totalDegree_sub_le _ _) (max_le hsdeg hb_deg)
  have hdeg : (signedBrahmaguptaMvPoly ρ σ).totalDegree ≤ 2 + 2 := by
    have h12 : ((s - a) * (s - d)).totalDegree ≤ 2 :=
      le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
    have h123 : ((s - a) * (s - d) * (s - c)).totalDegree ≤ 3 :=
      le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
    have h1234 : ((s - a) * (s - d) * (s - c) * (s - b)).totalDegree ≤ 4 :=
      le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
    exact h1234
  have ha0 : MvPolynomial.X 0 ∣ s - a := by
    refine mvPoly_X_zero_dvd_of_eval_zero fun y ↦ ?_
    simp only [s, a, d, c, b, signedSideAPoly, signedSideDPoly, signedSideCPoly,
      signedSideBPoly, coordPoly, map_mul, map_sub, map_add, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    ring
  have hc0 : MvPolynomial.X 0 ∣ s - c := by
    refine mvPoly_X_zero_dvd_of_eval_zero fun y ↦ ?_
    simp only [s, a, d, c, b, signedSideAPoly, signedSideDPoly, signedSideCPoly,
      signedSideBPoly, coordPoly, map_mul, map_sub, map_add, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    ring
  have hd1 : MvPolynomial.X 1 ∣ s - d := by
    refine mvPoly_X_one_dvd_of_eval_zero fun x ↦ ?_
    simp only [s, a, d, c, b, signedSideAPoly, signedSideDPoly, signedSideCPoly,
      signedSideBPoly, coordPoly, map_mul, map_sub, map_add, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    ring
  have hb1 : MvPolynomial.X 1 ∣ s - b := by
    refine mvPoly_X_one_dvd_of_eval_zero fun x ↦ ?_
    simp only [s, a, d, c, b, signedSideAPoly, signedSideDPoly, signedSideCPoly,
      signedSideBPoly, coordPoly, map_mul, map_sub, map_add, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    ring
  obtain ⟨qa, hqa⟩ := ha0
  obtain ⟨qc, hqc⟩ := hc0
  obtain ⟨qd, hqd⟩ := hd1
  obtain ⟨qb, hqb⟩ := hb1
  have hdvd : MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 ∣ signedBrahmaguptaMvPoly ρ σ := by
    refine ⟨qa * qd * qc * qb, ?_⟩
    change (s - a) * (s - d) * (s - c) * (s - b) =
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * (qa * qd * qc * qb)
    rw [hqa, hqd, hqc, hqb]
    ring
  obtain ⟨cB, hcB⟩ := mvPoly_eq_C_mul_X_pow hdeg hdvd
  exact ⟨cB, by rw [hcB]; ring⟩

/-- **Constancy of `brahmaguptaRatio` on `L(ρ, σ)` (`brahma.tex` lines 204--206)**: any two
convex-chamber quadrilaterals `(arrangementQuad ρ σ x₁ y₁).reverse` and
`(arrangementQuad ρ σ x₂ y₂).reverse` in the same `L(ρ, σ)` have identical `brahmaguptaRatio`. -/
theorem brahmaguptaRatio_arrangementQuad_reverse_const {ρ σ x₁ y₁ x₂ y₂ : ℝ}
    (hρ : 0 < ρ) (hρσ : ρ < σ) (hx₁ : 0 < x₁) (hlo₁ : ρ * x₁ < y₁) (hhi₁ : y₁ < σ * x₁)
    (hx₂ : 0 < x₂) (hlo₂ : ρ * x₂ < y₂) (hhi₂ : y₂ < σ * x₂) :
    brahmaguptaRatio (arrangementQuad ρ σ x₁ y₁).reverse =
      brahmaguptaRatio (arrangementQuad ρ σ x₂ y₂).reverse := by
  have hden : 0 < σ ^ 2 - ρ ^ 2 := by nlinarith
  have hne : σ ^ 2 ≠ ρ ^ 2 := sub_ne_zero.mp (ne_of_gt hden)
  have hy₁ : 0 < y₁ := lt_trans (mul_pos hρ hx₁) hlo₁
  have hy₂ : 0 < y₂ := lt_trans (mul_pos hρ hx₂) hlo₂
  obtain ⟨cA, hcA⟩ := signedAreaPoly_eq_C_mul_X_mul_X ρ σ
  obtain ⟨cB, hcB⟩ := signedBrahmaguptaMvPoly_eq_C_mul_X_sq ρ σ
  have hhelper : ∀ (x y : ℝ), 0 < x → ρ * x < y → y < σ * x →
      brahmaguptaRatio (arrangementQuad ρ σ x y).reverse =
        (cA * (x * y)) ^ 2 / (cB * (x * y) ^ 2) := by
    intro x y hx hlo hhi
    rw [brahmaguptaRatio_reverse, brahmaguptaRatio_def]
    obtain ⟨_, ea, ed, ec, eb⟩ := signedSides_pos_of_chamber hρ hρσ hx hlo hhi
    have hperim : (arrangementQuad ρ σ x y).semiperimeter =
        (signedSideA ρ σ x y + signedSideD ρ σ x y +
          signedSideC ρ σ x y + signedSideB ρ σ x y) / 2 := by
      rw [Polygon.semiperimeter_def, Polygon.perimeter_def, Fin.sum_univ_four, ea, ed, ec, eb]
      ring
    have hB : brahmaguptaB2 (arrangementQuad ρ σ x y) = signedBrahmaguptaPoly ρ σ x y := by
      rw [brahmaguptaB2_def, Fin.prod_univ_four, hperim, ← ea, ← ed, ← ec, ← eb,
        signedBrahmaguptaPoly_def]
    rw [hB, ← eval_signedAreaPoly hne, ← eval_signedBrahmaguptaMvPoly hne, hcA, hcB]
    simp
  rw [hhelper x₁ y₁ hx₁ hlo₁ hhi₁, hhelper x₂ y₂ hx₂ hlo₂ hhi₂]
  have hxy₁ : (x₁ * y₁) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (ne_of_gt hx₁) (ne_of_gt hy₁))
  have hxy₂ : (x₂ * y₂) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (ne_of_gt hx₂) (ne_of_gt hy₂))
  calc (cA * (x₁ * y₁)) ^ 2 / (cB * (x₁ * y₁) ^ 2)
      = (cA ^ 2 * (x₁ * y₁) ^ 2) / (cB * (x₁ * y₁) ^ 2) := by ring
    _ = cA ^ 2 / cB := mul_div_mul_right _ _ hxy₁
    _ = (cA ^ 2 * (x₂ * y₂) ^ 2) / (cB * (x₂ * y₂) ^ 2) := (mul_div_mul_right _ _ hxy₂).symm
    _ = (cA * (x₂ * y₂)) ^ 2 / (cB * (x₂ * y₂) ^ 2) := by ring

end Papers.arxiv_2201_07743
