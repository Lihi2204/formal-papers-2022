module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu Liu, Liming Ma, Ting-Yi Wu, Chaoping
   Xing, "A New Construction of Nonlinear Codes via Algebraic Function Fields",
   arXiv:2208.14569, https://arxiv.org/abs/2208.14569, DOI:
   https://doi.org/10.1109/tit.2023.3280345. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14569.EllipticCodes
public import Papers.arxiv_2208_14569.MaximalFields
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.WorkedExamples

/-!
# Elliptic Numerical Examples and Tables I--II (`arXiv:2208.14569`)

Formalization of Subsection 4.3 (`Numerical examples`, `\label{ex:4.4}`, Table I, `\label{ex:4.5}`,
and Table II, compiled lines 608--691) of Shu Liu, Liming Ma, Ting-Yi Wu, and Chaoping Xing, *A new
construction of nonlinear codes via algebraic function fields* (`arXiv:2208.14569v1`), proved inside
`namespace Papers.arxiv_2208_14569` under standard Lean axioms:
* **Quartic Kummer model $y^2 = a x^4 + 1$ via $Y^2 = X^3 - 4aX$**: `quarticEllipticCurve`,
  `isElliptic_quarticEllipticCurve`, `exists_quarticCoordinates_quarticEllipticCurve`.
* **Example 4.4 (`\label{ex:4.4}`) & Table I ($q = 5, n = 10$)**: `ex4_4Curve`, `Ex4_4Field`,
  `ex4_4_quarticModel`, `ex4_4_invariants`, `zetaPolynomial_ex4_4`, `effectiveDivisorCount_ex4_4`,
  `ex4_4_codes`, `ex4_4Bound`, `ex4_4_d4_propagation`, `ex4_4_table_one`, `ex4_4_d8_boundary`.
* **Example 4.5 (`\label{ex:4.5}`) & Table II ($q = 9, n = 16$)**: `ex4_5Curve`, `Ex4_5Field`,
  `ex4_5Curve_eq_baseChange_curveX3SubX`, `ex4_5_quarticModel`, `ex4_5_invariants`,
  `zetaPolynomial_ex4_5`, `effectiveDivisorCount_ex4_5`, `ex4_5_codes`, `ex4_5Bound`,
  `ex4_5_table_two`, `ex4_5_d14_boundary`.

## Source correspondence

* Kummer quartic model (`\cite{NX97}`, lines 612, 652): `quarticEllipticCurve`,
  `isElliptic_quarticEllipticCurve`, `exists_quarticCoordinates_quarticEllipticCurve`.
* `\label{ex:4.4}` & `\label{table:1}` (lines 611--648): `ex4_4_quarticModel`, `ex4_4_invariants`,
  `zetaPolynomial_ex4_4`, `effectiveDivisorCount_ex4_4`, `ex4_4_codes`, `ex4_4_d4_propagation`,
  `ex4_4_table_one`, `ex4_4_d8_boundary`.
* `\label{ex:4.5}` & `\label{table:2}` (lines 651--691): `ex4_5_quarticModel`, `ex4_5_invariants`,
  `zetaPolynomial_ex4_5`, `effectiveDivisorCount_ex4_5`, `ex4_5_codes`, `ex4_5_table_two`,
  `ex4_5_d14_boundary`.
-/

public section

namespace Papers.arxiv_2208_14569

open scoped BigOperators IntermediateField
open Polynomial TauCeti Coding FunctionField WeierstrassCurve TauCeti.AlgebraicGeometry

/-! ### 1. Quartic Kummer model $y^2 = a x^4 + 1$ and genus-one helpers -/

section QuarticModel

/-- Short Weierstrass model $W : Y^2 = X^3 - 4 a X$ for the Kummer quartic $y^2 = a x^4 + 1$. -/
def quarticEllipticCurve (k : Type*) [Field k] (a : k) : WeierstrassCurve k := ⟨0, 0, 0, -4 * a, 0⟩

/-- Definitional expansion of `quarticEllipticCurve`. -/
theorem quarticEllipticCurve_def (k : Type*) [Field k] (a : k) :
    quarticEllipticCurve k a = ⟨0, 0, 0, -4 * a, 0⟩ := by rfl

/-- Discriminant $\Delta = 4096 a^3$ of `quarticEllipticCurve k a`. -/
@[simp] theorem Δ_quarticEllipticCurve (k : Type*) [Field k] (a : k) :
    (quarticEllipticCurve k a).Δ = 4096 * a ^ 3 := by
  rw [quarticEllipticCurve_def]
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring

private lemma equation_quarticEllipticCurve_iff {k : Type*} [Field k] (a x y : k) :
    (quarticEllipticCurve k a).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - 4 * a * x := by
  rw [quarticEllipticCurve_def, WeierstrassCurve.Affine.equation_iff]; simp only
  constructor <;> intro h <;> linear_combination h

/-- Over any field $k$ with $2 \neq 0$ and $a \neq 0$, `quarticEllipticCurve k a` is elliptic. -/
theorem isElliptic_quarticEllipticCurve {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) {a : k}
    (ha : a ≠ 0) : (quarticEllipticCurve k a).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, Δ_quarticEllipticCurve, isUnit_iff_ne_zero,
    show (4096 : k) = (2 : k) ^ 12 by norm_num]
  exact mul_ne_zero (pow_ne_zero 12 h2) (pow_ne_zero 3 ha)

/-- **Birational quartic Kummer coordinates**: for $2 \neq 0$ and $a \neq 0$ in $k$, $F = k(W)$
for $W = \mathrm{quarticEllipticCurve}\; k\; a$ contains $x = 2 X / Y$ and $y = 2 X^3 / Y^2 - 1$
with $x$ transcendental over $k$, $k(x, y) = F$, and $y^2 = a x^4 + 1$. -/
theorem exists_quarticCoordinates_quarticEllipticCurve {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    {a : k} (ha : a ≠ 0) :
    ∃ x y : (quarticEllipticCurve k a).toAffine.FunctionField, Transcendental k x ∧
      IntermediateField.adjoin k
        ({x, y} : Set (quarticEllipticCurve k a).toAffine.FunctionField) = ⊤ ∧
      y ^ 2 = algebraMap k (quarticEllipticCurve k a).toAffine.FunctionField a * x ^ 4 + 1 := by
  let W := quarticEllipticCurve k a
  have _ : W.toAffine.IsElliptic := isElliptic_quarticEllipticCurve h2 ha
  let F := W.toAffine.FunctionField; let X₀ : F := W.toAffine.genericX
  let Y₀ : F := W.toAffine.genericY; have hY₀ : Y₀ ≠ 0 := W.toAffine.genericY_ne_zero
  have hX₀ : X₀ ≠ 0 := by simpa only [map_zero] using W.toAffine.genericX_ne_algebraMap (0 : k)
  have h2F : (2 : F) ≠ 0 := by simpa [map_ofNat] using (algebraMap k F).injective.ne h2
  have hWY : Y₀ ^ 2 = X₀ ^ 3 - 4 * algebraMap k F a * X₀ := by
    have heq := (WeierstrassCurve.Affine.equation_iff ..).mp W.toAffine.equation_genericX_genericY
    change Y₀ ^ 2 + (W.baseChange F).a₁ * X₀ * Y₀ + (W.baseChange F).a₃ * Y₀ =
      X₀ ^ 3 + (W.baseChange F).a₂ * X₀ ^ 2 + (W.baseChange F).a₄ * X₀ + (W.baseChange F).a₆ at heq
    simp only [W, quarticEllipticCurve_def, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      map_zero, map_neg, map_mul, map_ofNat] at heq; linear_combination heq
  let x : F := 2 * X₀ / Y₀; let y : F := 2 * X₀ ^ 3 / Y₀ ^ 2 - 1
  have hy_sq : y ^ 2 = algebraMap k F a * x ^ 4 + 1 := by
    dsimp only [x, y]; field_simp [hY₀]; linear_combination -4 * X₀ ^ 3 * hWY
  have hX_inv : X₀ = 2 * (y + 1) / x ^ 2 := by dsimp only [x, y]; field_simp [hY₀, hX₀, h2F]; ring
  have hY_inv : Y₀ = 2 * X₀ / x := by dsimp only [x]; field_simp [hY₀, hX₀, h2F]
  have hadj : IntermediateField.adjoin k ({x, y} : Set F) = ⊤ := by
    let L := IntermediateField.adjoin k ({x, y} : Set F)
    have hxL : x ∈ L := IntermediateField.subset_adjoin k ({x, y} : Set F) (by simp)
    have hyL : y ∈ L := IntermediateField.subset_adjoin k ({x, y} : Set F) (by simp)
    have h2L : (2 : F) ∈ L := by simpa only [map_ofNat] using L.algebraMap_mem 2
    have hX₀L : X₀ ∈ L := hX_inv ▸ div_mem (mul_mem h2L (add_mem hyL L.one_mem)) (pow_mem hxL 2)
    have hY₀L : Y₀ ∈ L := hY_inv ▸ div_mem (mul_mem h2L hX₀L) hxL
    have hsub : Algebra.adjoin k ({X₀, Y₀} : Set F) ≤ L.toSubalgebra :=
      Algebra.adjoin_le (by rintro _ (rfl | rfl) <;> assumption)
    rw [eq_top_iff]; intro u _
    obtain ⟨⟨num, den⟩, hsurj⟩ := IsLocalization.surj (nonZeroDivisors W.toAffine.CoordinateRing) u
    rw [eq_div_of_mul_eq (IsLocalization.map_units F den).ne_zero hsurj]
    exact div_mem (hsub (W.toAffine.algebraMap_mem_adjoin_genericX_genericY num))
      (hsub (W.toAffine.algebraMap_mem_adjoin_genericX_genericY den))
  refine ⟨x, y, fun hx_alg ↦ ?_, hadj, hy_sq⟩
  have _ : FiniteDimensional k k⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx_alg.isIntegral
  let c : k⟮x⟯ := ⟨algebraMap k F a * x ^ 4 + 1, add_mem (mul_mem (k⟮x⟯.algebraMap_mem a)
    (pow_mem (IntermediateField.mem_adjoin_simple_self k x) 4)) k⟮x⟯.one_mem⟩
  have hy_int : IsIntegral k⟮x⟯ y := ⟨X ^ 2 - C c, Polynomial.monic_X_pow_sub_C _ two_ne_zero, by
    rw [← Polynomial.aeval_def, map_sub, map_pow, aeval_X, aeval_C,
      IntermediateField.algebraMap_apply]; exact sub_eq_zero.mpr hy_sq⟩
  have hadj_xy : k⟮x⟯⟮y⟯ = ⊤ := IntermediateField.restrictScalars_injective k <| by
    rw [IntermediateField.adjoin_simple_adjoin_simple, hadj, IntermediateField.restrictScalars_top]
  have hfd : FiniteDimensional k⟮x⟯ k⟮x⟯⟮y⟯ := IntermediateField.adjoin.finiteDimensional hy_int
  rw [hadj_xy] at hfd
  have _ : FiniteDimensional k⟮x⟯ F := IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have _ : FiniteDimensional k F := Module.Finite.trans k⟮x⟯ F
  exact W.toAffine.transcendental_genericX (Algebra.IsAlgebraic.isAlgebraic X₀)

private lemma card_constructionCode_zero_one {k F : Type*} [Field k] [Finite k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg : genus k F = 1) {n : ℕ} (hn : 1 ≤ n) (P : Fin n → Place k F) (hP : ∀ i, (P i).degree = 1) :
    (constructionCode P hP (0 : Divisor k F) 1).card = Nat.card k + 1 := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  have hconst_le :
      LinearMap.range (Algebra.linearMap k F) ≤ riemannRochSpace (0 : Divisor k F) := by
    rintro _ ⟨c, rfl⟩; rw [Algebra.linearMap_apply, mem_riemannRochSpace_iff]; intro Q
    simp [WeilDivisor.coeff_zero, Q.mem_integers_iff.mp (Q.algebraMap_mem_integers c)]
  have hfin_c : Module.finrank k (LinearMap.range (Algebra.linearMap k F)) = 1 := by
    rw [LinearMap.finrank_range_of_inj (RingHom.injective (algebraMap k F)), Module.finrank_self]
  have hrr1 : ∀ E : Divisor k F, 0 ≤ E → Divisor.degree E = 1 →
      riemannRochSpace E = LinearMap.range (Algebra.linearMap k F) := fun E hE hEdeg ↦ by
    let _ := finiteDimensional_riemannRochSpace hF E
    have hdim := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      hF hex (D := E) (by rw [hg, hEdeg]; omega)
    rw [hg, hEdeg, Divisor.dim_def] at hdim
    exact (Submodule.eq_of_le_of_finrank_le (hconst_le.trans (riemannRochSpace_mono hE))
      (by omega)).symm
  have hrr0 : riemannRochSpace (0 : Divisor k F) = LinearMap.range (Algebra.linearMap k F) := by
    refine le_antisymm ?_ hconst_le
    have h1 := hrr1 _ (WeilDivisor.ofPoint_nonneg (P ⟨0, hn⟩))
      (by rw [Divisor.degree_ofPoint, hP ⟨0, hn⟩, Nat.cast_one])
    exact h1 ▸ riemannRochSpace_mono (WeilDivisor.ofPoint_nonneg (P ⟨0, hn⟩))
  have hshell : constructionShellUnion (0 : Divisor k F) 1 = Set.range (algebraMap k F) := by
    ext f; rw [mem_constructionShellUnion_iff]; constructor
    · rintro ⟨G, hG0, hGdeg, hfG⟩; rcases eq_or_ne G 0 with rfl | hGne
      · rw [riemannRochShell_zero, SetLike.mem_coe, hrr0, LinearMap.mem_range] at hfG
        rw [Set.mem_range]; simpa only [Algebra.linearMap_apply] using hfG
      · exfalso; obtain ⟨Q, hQsupp⟩ := Finsupp.support_nonempty_iff.mpr hGne
        have hH : 0 ≤ G - WeilDivisor.ofPoint Q := WeilDivisor.le_iff.mpr fun R ↦ by
          rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_sub]; rcases eq_or_ne R Q with rfl | hRQ
          · have := WeilDivisor.coeff_nonneg hG0 R; have := WeilDivisor.mem_support_iff.mp hQsupp
            rw [WeilDivisor.coeff_ofPoint_self]; omega
          · rw [WeilDivisor.coeff_ofPoint_of_ne hRQ, sub_zero]; exact WeilDivisor.coeff_nonneg hG0 R
        have hHdeg := Divisor.degree_nonneg hH; rw [map_sub, Divisor.degree_ofPoint] at hHdeg
        have hQ1 : (1 : ℤ) ≤ Q.degree := by exact_mod_cast Q.one_le_degree_of_isFunctionField hF
        obtain ⟨hf_in, hf_not⟩ := mem_riemannRochShell_iff.mp hfG
        rw [zero_add, hrr1 G hG0 (by omega)] at hf_in
        exact hf_not Q hQsupp (by rw [zero_add]; exact riemannRochSpace_mono hH (hrr0.symm ▸ hf_in))
    · rintro ⟨c, rfl⟩; refine ⟨0, le_rfl, by simp, ?_⟩
      rw [riemannRochShell_zero, SetLike.mem_coe, hrr0, LinearMap.mem_range]; exact ⟨c, rfl⟩
  have heval_const : ∀ c : k,
      constructionEvalMap P hP (algebraMap k F c) = Function.const (Fin n) (some c) := fun c ↦
    funext fun i ↦ (constructionEvalMap_apply P hP _ i).trans (evalOption_algebraMap (hP i) c)
  have hcode : constructionCode P hP (0 : Divisor k F) 1 = repetitionFinset (Fin n) (Option k) := by
    rw [← Finset.coe_inj, coe_constructionCode, hshell, repetitionFinset_def]; ext w
    simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_range, exists_exists_eq_and,
      Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact ⟨by rintro (rfl | ⟨c, rfl⟩); exacts [⟨none, rfl⟩, ⟨some c, (heval_const c).symm⟩],
           by rintro ⟨(_ | c), rfl⟩; exacts [Or.inl rfl, Or.inr ⟨c, heval_const c⟩]⟩
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [hcode, card_repetitionFinset, Fintype.card_option, Nat.card_eq_fintype_card]

private lemma effectiveDivisorCount_weierstrass_range {k : Type*} [Field k] [Finite k]
    (W : WeierstrassCurve k) [W.IsElliptic] {q m : ℕ} (hq : Nat.card k = q) (hm : q = m + 1)
    (hmpos : 1 ≤ m) (i : ℕ) :
    (m : ℤ) * (Divisor.effectiveDivisorCount k W.toAffine.FunctionField i : ℤ) =
      ∑ j ∈ Finset.range (i + 1),
        ((q : ℤ) ^ (i + 1 - j) - 1) * (zetaPolynomial k W.toAffine.FunctionField).coeff j ∧
    (Divisor.effectiveDivisorCount k W.toAffine.FunctionField i : ℝ) =
      ∑ j ∈ Finset.range (i + 1), ((q : ℝ) ^ (i + 1 - j) - 1) *
        ((zetaPolynomial k W.toAffine.FunctionField).coeff j : ℝ) / (m : ℝ) := by
  let _ : W.toAffine.IsElliptic := inferInstance
  obtain ⟨_, _, _, haj⟩ := coeff_zetaPolynomial_functionField W
  have hZ : (m : ℤ) * (Divisor.effectiveDivisorCount k W.toAffine.FunctionField i : ℤ) =
      ∑ j ∈ Finset.range (i + 1),
        ((q : ℤ) ^ (i + 1 - j) - 1) * (zetaPolynomial k W.toAffine.FunctionField).coeff j := by
    have hid := intCast_card_sub_one_mul_effectiveDivisorCount_eq_sum_lpoly
      W.toAffine.isFunctionField W.toAffine.isIntegrallyClosedIn_functionField i
    have hqm : ((Nat.card k : ℤ) - 1) = (m : ℤ) := by omega
    rw [hqm, hq, W.toAffine.genus_functionField, mul_one] at hid; rw [hid]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left i 2)))
      fun j h1 h2 ↦ ?_
    simp only [Finset.mem_range, not_lt] at h1 h2; rw [haj j (by omega), mul_zero]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact ⟨hZ, by rw [← Finset.sum_div, eq_div_iff hm_ne, mul_comm]; exact_mod_cast hZ⟩

end QuarticModel

/-! ### 2. Example 4.4 (`\label{ex:4.4}`) and Table I ($q = 5, n = 10$) -/

section Example4_4

/-- Primality witness for `ZMod 5` in Example 4.4. -/
local instance instFactPrimeFiveEx4_4 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Weierstrass curve $W : Y^2 = X^3 + 3X$ over $\mathbb{F}_5$ (`\label{ex:4.4}`). -/
abbrev ex4_4Curve : WeierstrassCurve (ZMod 5) := quarticEllipticCurve (ZMod 5) 3

/-- `ex4_4Curve` is an elliptic curve over `ZMod 5`. -/
instance isElliptic_ex4_4Curve : ex4_4Curve.IsElliptic :=
  isElliptic_quarticEllipticCurve (by decide) (by decide)

/-- The elliptic function field $E / \mathbb{F}_5$ of Example 4.4 (`\label{ex:4.4}`). -/
abbrev Ex4_4Field : Type := ex4_4Curve.toAffine.FunctionField

/-- Type of $6$-ary nonlinear codes of block length $10$ over `Option (ZMod 5)`. -/
abbrev Ex4_4Code : Type := Finset (Fin 10 → Option (ZMod 5))

/-- Quartic Kummer model $E = \mathbb{F}_5(x, y)$ with $y^2 = 3(x^4 + 2)$ (`main.tex` l. 612). -/
theorem ex4_4_quarticModel :
    (∃ x y : Ex4_4Field, Transcendental (ZMod 5) x ∧
      IntermediateField.adjoin (ZMod 5) ({x, y} : Set Ex4_4Field) = ⊤ ∧
      y ^ 2 = algebraMap (ZMod 5) Ex4_4Field 3 * (x ^ 4 + 2)) ∧
    (∀ c : ZMod 5, ∃ b : ZMod 5, b ≠ 0 ∧ b ^ 2 = 3 * (c ^ 4 + 2)) ∧ ¬ IsSquare (3 : ZMod 5) := by
  refine ⟨?_, by decide, by decide⟩
  obtain ⟨x, y, htr, hadj, hsq⟩ :=
    exists_quarticCoordinates_quarticEllipticCurve (k := ZMod 5) (a := 3) (by decide) (by decide)
  have h32 : algebraMap (ZMod 5) Ex4_4Field 3 * 2 = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg (algebraMap (ZMod 5) Ex4_4Field) (by decide : (3 * 2 : ZMod 5) = 1)
  exact ⟨x, y, htr, hadj, by linear_combination hsq - h32⟩

/-- Example 4.4 (`main.tex` line 614): $g = 1$ and $N_1(E / \mathbb{F}_5) = 10 = N_5(1)$. -/
theorem ex4_4_invariants :
    ex4_4Curve.pointCount = 10 ∧ genus (ZMod 5) Ex4_4Field = 1 ∧
      closedPointCount (ZMod 5) Ex4_4Field 1 = maxRationalPlaceCount 5 1 ∧
      closedPointCount (ZMod 5) Ex4_4Field 1 = 10 ∧ IsSerreMaximal (ZMod 5) Ex4_4Field := by
  let _ : ex4_4Curve.toAffine.IsElliptic := inferInstance
  have hpt : ex4_4Curve.pointCount = 10 := by
    rw [WeierstrassCurve.pointCount_def, Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun P : ZMod 5 × ZMod 5 ↦ P.2 ^ 2 = P.1 ^ 3 - 4 * 3 * P.1) fun P ↦
        equation_quarticEllipticCurve_iff 3 P.1 P.2), Nat.card_eq_fintype_card]; decide
  have hg : genus (ZMod 5) Ex4_4Field = 1 := ex4_4Curve.toAffine.genus_functionField
  have hcnt : closedPointCount (ZMod 5) Ex4_4Field 1 = 10 :=
    (closedPointCount_functionField_eq_pointCount ex4_4Curve).trans hpt
  have hsqrt : Nat.sqrt (4 * 5) = 4 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  refine ⟨hpt, hg, by rw [hcnt, maxRationalPlaceCount_five_one], hcnt, ?_⟩
  rw [isSerreMaximal_iff, ← closedPointCount_def, hcnt, hg, Nat.card_zmod, hsqrt]

/-- Example 4.4 (`main.tex` line 615): $L(t) = 1 + 4 t + 5 t^2$. -/
theorem zetaPolynomial_ex4_4 :
    zetaPolynomial (ZMod 5) Ex4_4Field = 1 + C 4 * X + C 5 * X ^ 2 ∧
      (zetaPolynomial (ZMod 5) Ex4_4Field).coeff 0 = 1 ∧
      (zetaPolynomial (ZMod 5) Ex4_4Field).coeff 1 = 4 ∧
      (zetaPolynomial (ZMod 5) Ex4_4Field).coeff 2 = 5 ∧
      ∀ j, 3 ≤ j → (zetaPolynomial (ZMod 5) Ex4_4Field).coeff j = 0 := by
  obtain ⟨c0, c1, c2, cj⟩ := coeff_zetaPolynomial_functionField ex4_4Curve
  exact ⟨by rw [zetaPolynomial_functionField_eq ex4_4Curve, ex4_4_invariants.1, Nat.card_zmod]
            norm_num, c0, by rw [c1, ex4_4_invariants.1, Nat.card_zmod]; norm_num,
    by rw [c2, Nat.card_zmod]; norm_num, cj⟩

/-- Example 4.4 (`main.tex` line 615): $A_i = \sum_{j = 0}^i (5^{i + 1 - j} - 1) a_j / 4$
($i \le 3$). -/
theorem effectiveDivisorCount_ex4_4 :
    (∀ i : ℕ, 4 * (Divisor.effectiveDivisorCount (ZMod 5) Ex4_4Field i : ℤ) =
      ∑ j ∈ Finset.range (i + 1),
        ((5 : ℤ) ^ (i + 1 - j) - 1) * (zetaPolynomial (ZMod 5) Ex4_4Field).coeff j) ∧
    (∀ i : ℕ, (Divisor.effectiveDivisorCount (ZMod 5) Ex4_4Field i : ℝ) =
      ∑ j ∈ Finset.range (i + 1),
        ((5 : ℝ) ^ (i + 1 - j) - 1) * ((zetaPolynomial (ZMod 5) Ex4_4Field).coeff j : ℝ) / 4) ∧
    Divisor.effectiveDivisorCount (ZMod 5) Ex4_4Field 0 = 1 ∧
    Divisor.effectiveDivisorCount (ZMod 5) Ex4_4Field 1 = 10 ∧
    Divisor.effectiveDivisorCount (ZMod 5) Ex4_4Field 2 = 60 ∧
    Divisor.effectiveDivisorCount (ZMod 5) Ex4_4Field 3 = 310 := by
  obtain ⟨_, ha0, ha1, ha2, _⟩ := zetaPolynomial_ex4_4
  have hZR := effectiveDivisorCount_weierstrass_range ex4_4Curve (Nat.card_zmod 5) rfl (by decide)
  have h0 := (hZR 0).1; have h1 := (hZR 1).1
  have h2 := (hZR (1 + 1)).1; have h3 := (hZR (1 + 1 + 1)).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ha0, ha1, ha2] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  dsimp only [Ex4_4Field]
  exact ⟨fun i ↦ by simpa using (hZR i).1, fun i ↦ by simpa using (hZR i).2,
    by omega, by omega, by omega, by omega⟩

/-- **Example 4.4 (`\label{ex:4.4}`, lines 617--619)**: $6$-ary $(10, M, d)$ codes
($2 \le d \le 9$). -/
theorem ex4_4_codes {d : ℕ} (hd_low : 2 ≤ d) (hd_high : d ≤ 9) :
    ∃ C : Ex4_4Code, 2 ≤ C.card ∧ (C : Set (Fin 10 → Option (ZMod 5))).hammingMinDist = d ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ 10 - d → 1 + ∑ i ∈ Finset.range ((10 - d - m) / 2 + 1),
        4 ^ i * 5 ^ m * Divisor.effectiveDivisorCount (ZMod 5) Ex4_4Field i ≤ C.card := by
  obtain ⟨C, hC2, hCd, hCnat, _⟩ :=
    exists_code_weierstrass_exact_dist ex4_4Curve (n := 10) (d := d)
      (by rw [Nat.card_zmod]; decide) (by rw [ex4_4_invariants.1]) hd_low hd_high
  rw [Nat.card_zmod] at hCnat; exact ⟨C, hC2, hCd, hCnat⟩

/-- Example 4.4 bound $1 + \sum_{i = 0}^{\lfloor(10 - d - m) / 2\rfloor} 4^i \cdot 5^m A_i$. -/
noncomputable def ex4_4Bound (d m : ℕ) : ℕ :=
  1 + ∑ i ∈ Finset.range ((10 - d - m) / 2 + 1),
    4 ^ i * 5 ^ m * Divisor.effectiveDivisorCount (ZMod 5) Ex4_4Field i

/-- Definitional expansion of `ex4_4Bound`. -/
theorem ex4_4Bound_def (d m : ℕ) : ex4_4Bound d m = 1 + ∑ i ∈ Finset.range ((10 - d - m) / 2 + 1),
    4 ^ i * 5 ^ m * Divisor.effectiveDivisorCount (ZMod 5) Ex4_4Field i := by rfl

private def ex4_4Ai : ℕ → ℕ | 0 => 1 | 1 => 10 | 2 => 60 | 3 => 310 | _ => 0
private def ex4_4BoundClosed (d m : ℕ) : ℕ :=
  1 + ∑ i ∈ Finset.range ((10 - d - m) / 2 + 1), 4 ^ i * 5 ^ m * ex4_4Ai i
private lemma ex4_4Bound_eq_closed {d m : ℕ} (hd : 4 ≤ d) :
    ex4_4Bound d m = ex4_4BoundClosed d m := by
  obtain ⟨_, _, hA0, hA1, hA2, hA3⟩ := effectiveDivisorCount_ex4_4
  rw [ex4_4Bound_def, ex4_4BoundClosed]; congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi3 : i ≤ 3 := by have := Finset.mem_range.mp hi; omega
  interval_cases i <;> simp [ex4_4Ai, hA0, hA1, hA2, hA3]
private lemma ex4_4_row {d m₀ M c₁ c₂ c₃ : ℕ} (hd4 : 4 ≤ d := by decide) (hd9 : d ≤ 9 := by decide)
    (hm₀ : m₀ ∈ Finset.Icc 1 (10 - d) := by decide) (hv : ex4_4BoundClosed d m₀ = M := by decide)
    (hsup : (Finset.Icc 1 (10 - d)).sup' ⟨m₀, hm₀⟩ (ex4_4BoundClosed d) = M := by decide)
    (hc₁ : c₁ < M := by decide) (hc₂ : c₂ < M := by decide) (hc₃ : c₃ < M := by decide) :
    (Finset.Icc 1 (10 - d)).sup' ⟨m₀, hm₀⟩ (ex4_4Bound d) = M ∧ ex4_4Bound d m₀ = M ∧
      ∃ C : Ex4_4Code, (C : Set (Fin 10 → Option (ZMod 5))).hammingMinDist = d ∧
        M ≤ C.card ∧ c₁ < C.card ∧ c₂ < C.card ∧ c₃ < C.card := by
  have hv' : ex4_4Bound d m₀ = M := (ex4_4Bound_eq_closed hd4).trans hv
  obtain ⟨C, _, hd, hb⟩ := ex4_4_codes (by omega) hd9
  have hM : M ≤ C.card := hv' ▸ hb m₀ (Finset.mem_Icc.mp hm₀).1 (Finset.mem_Icc.mp hm₀).2
  exact ⟨by rwa [Finset.sup'_congr ⟨m₀, hm₀⟩ rfl (fun _ _ ↦ ex4_4Bound_eq_closed hd4)], hv', C, hd,
    hM, hc₁.trans_le hM, hc₂.trans_le hM, hc₃.trans_le hM⟩

/-- Propagation formulas at $d = 4$ (`main.tex` lines 624--625). -/
theorem ex4_4_d4_propagation :
    5 ^ 6 = 15625 ∧ Nat.ceil ((7 : ℚ) ^ 6 * (6 / 7 : ℚ) ^ 10) = 25184 ∧ 2 ^ 5 * 3 ^ 6 = 23328 ∧
    ∀ (C₁ : Finset (Fin 10 → ZMod 2)) (C₂ : Finset (Fin 10 → ZMod 3)),
      C₁.card = 2 ^ 5 → (C₁ : Set (Fin 10 → ZMod 2)).hammingMinDist = 4 →
      C₂.card = 3 ^ 6 → (C₂ : Set (Fin 10 → ZMod 3)).hammingMinDist = 4 →
      (Coding.alphabetMulCode 2 3 C₁ C₂).card = 23328 ∧
        (Coding.alphabetMulCode 2 3 C₁ C₂ : Set (Fin 10 → ZMod (2 * 3))).hammingMinDist = 4 := by
  refine ⟨by norm_num, by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num, by norm_num,
    fun C₁ C₂ h1 hd1 h2 hd2 ↦ ?_⟩
  obtain ⟨hc, hd⟩ := alphabetMultiplication_code (r := 2) (s := 3) (C₁ := C₁) (C₂ := C₂)
    (by decide) (by decide)
    (Finset.one_lt_card_iff_nontrivial.mp (by omega))
    (Finset.one_lt_card_iff_nontrivial.mp (by omega))
  rw [h1, h2] at hc; rw [hd1, hd2, min_self] at hd; exact ⟨by omega, hd⟩

/-- **Table I verification for $4 \le d \le 7$ (`\label{table:1}`, lines 637--644)**. -/
theorem ex4_4_table_one :
    ((Finset.Icc 1 6).sup' ⟨4, by decide⟩ (ex4_4Bound 4) = 25626 ∧ ex4_4Bound 4 4 = 25626 ∧
      ∃ C : Ex4_4Code, (C : Set (Fin 10 → Option (ZMod 5))).hammingMinDist = 4 ∧ 25626 ≤ C.card ∧
        15625 < C.card ∧ 25184 < C.card ∧ 23328 < C.card) ∧
    ((Finset.Icc 1 5).sup' ⟨3, by decide⟩ (ex4_4Bound 5) = 5126 ∧ ex4_4Bound 5 3 = 5126 ∧
      ∃ C : Ex4_4Code, (C : Set (Fin 10 → Option (ZMod 5))).hammingMinDist = 5 ∧ 5126 ≤ C.card ∧
        3125 < C.card ∧ 3598 < C.card ∧ 1000 < C.card) ∧
    ((Finset.Icc 1 4).sup' ⟨2, by decide⟩ (ex4_4Bound 6) = 1026 ∧ ex4_4Bound 6 2 = 1026 ∧
      ∃ C : Ex4_4Code, (C : Set (Fin 10 → Option (ZMod 5))).hammingMinDist = 6 ∧ 1026 ≤ C.card ∧
        625 < C.card ∧ 514 < C.card ∧ 324 < C.card) ∧
    ((Finset.Icc 1 3).sup' ⟨1, by decide⟩ (ex4_4Bound 7) = 206 ∧ ex4_4Bound 7 1 = 206 ∧
      ∃ C : Ex4_4Code, (C : Set (Fin 10 → Option (ZMod 5))).hammingMinDist = 7 ∧ 206 ≤ C.card ∧
        125 < C.card ∧ 74 < C.card ∧ 18 < C.card) :=
  ⟨ex4_4_row, ex4_4_row, ex4_4_row, ex4_4_row⟩

/-- **Table I $d = 8$ boundary (`\label{table:1}`, line 646)**: valid maximum $26$ over
$1 \le m \le 2$ vs. `ex4_4Bound 8 0 = 42` at $m = 0$, where `constructionCode` has size $6$. -/
theorem ex4_4_d8_boundary :
    (Finset.Icc 1 2).sup' ⟨2, by decide⟩ (ex4_4Bound 8) = 26 ∧ ex4_4Bound 8 2 = 26 ∧
    ex4_4Bound 8 0 = 42 ∧
    (∃ C : Ex4_4Code, (C : Set (Fin 10 → Option (ZMod 5))).hammingMinDist = 8 ∧ 26 ≤ C.card ∧
      25 < C.card ∧ 11 < C.card ∧ 6 < C.card) ∧
    (∀ (P : Fin 10 → Place (ZMod 5) Ex4_4Field) (hP : ∀ i, (P i).degree = 1),
      (constructionCode P hP (0 : Divisor (ZMod 5) Ex4_4Field) 1).card = 6) := by
  let _ : ex4_4Curve.toAffine.IsElliptic := inferInstance
  obtain ⟨hsup, hv2, C8, hd8, hc8, h25, h11, h6⟩ :=
    ex4_4_row (d := 8) (m₀ := 2) (M := 26) (c₁ := 25) (c₂ := 11) (c₃ := 6)
  refine ⟨hsup, hv2, (ex4_4Bound_eq_closed (by decide)).trans (by decide),
    ⟨C8, hd8, hc8, h25, h11, h6⟩, fun P hP ↦ ?_⟩
  rw [card_constructionCode_zero_one ex4_4Curve.toAffine.isFunctionField
    ex4_4Curve.toAffine.isIntegrallyClosedIn_functionField ex4_4_invariants.2.1 (by decide) P hP,
    Nat.card_zmod]

end Example4_4

/-! ### 3. Example 4.5 (`\label{ex:4.5}`) and Table II ($q = 9, n = 16$) -/

section Example4_5

/-- Classical decidable equality on `GaloisField 3 2` for finite-code constructions. -/
noncomputable local instance instDecGF9 : DecidableEq (GaloisField 3 2) := Classical.decEq _

/-- Weierstrass curve $W : Y^2 = X^3 - X$ over $\mathbb{F}_9$ (`\label{ex:4.5}`). -/
noncomputable abbrev ex4_5Curve : WeierstrassCurve (GaloisField 3 2) := quarticEllipticCurve _ 1

/-- `ex4_5Curve` coincides with `(CurveX3SubX.curve (ZMod 3)).baseChange (GaloisField 3 2)`. -/
theorem ex4_5Curve_eq_baseChange_curveX3SubX :
    ex4_5Curve = (CurveX3SubX.curve (ZMod 3)).baseChange (GaloisField 3 2) := by
  change quarticEllipticCurve (GaloisField 3 2) 1 = _
  rw [quarticEllipticCurve_def, WeierstrassCurve.baseChange, CurveX3SubX.map_curve]
  ext <;> simp only [CurveX3SubX.curve_a₁, CurveX3SubX.curve_a₂, CurveX3SubX.curve_a₃,
    CurveX3SubX.curve_a₄, CurveX3SubX.curve_a₆, mul_one]
  linear_combination -(CharP.cast_eq_zero (GaloisField 3 2) 3)

private lemma two_ne_zero_galoisField_nine : (2 : GaloisField 3 2) ≠ 0 := fun h0 ↦
  one_ne_zero (by linear_combination CharP.cast_eq_zero (GaloisField 3 2) 3 - h0)

/-- `ex4_5Curve` is an elliptic curve over `GaloisField 3 2`. -/
instance isElliptic_ex4_5Curve : ex4_5Curve.IsElliptic :=
  isElliptic_quarticEllipticCurve two_ne_zero_galoisField_nine one_ne_zero

/-- The maximal elliptic function field $E / \mathbb{F}_9$ of Example 4.5 (`\label{ex:4.5}`). -/
abbrev Ex4_5Field : Type := ex4_5Curve.toAffine.FunctionField

/-- Type of $10$-ary nonlinear codes of block length $16$ over `Option (GaloisField 3 2)`. -/
abbrev Ex4_5Code : Type := Finset (Fin 16 → Option (GaloisField 3 2))

/-- Quartic Kummer realization of Example 4.5 (`main.tex` line 652): $y^2 = x^4 + 1$. -/
theorem ex4_5_quarticModel :
    ∃ x y : Ex4_5Field, Transcendental (GaloisField 3 2) x ∧
      IntermediateField.adjoin (GaloisField 3 2) ({x, y} : Set Ex4_5Field) = ⊤ ∧
      y ^ 2 = x ^ 4 + 1 := by
  obtain ⟨x, y, htr, hadj, hsq⟩ := exists_quarticCoordinates_quarticEllipticCurve
    two_ne_zero_galoisField_nine (one_ne_zero (α := GaloisField 3 2))
  rw [map_one, one_mul] at hsq; exact ⟨x, y, htr, hadj, hsq⟩

/-- Example 4.5 (`main.tex` line 653): $g = 1$ and $N_1(E / \mathbb{F}_9) = 16 = N_9(1)$. -/
theorem ex4_5_invariants :
    ex4_5Curve.pointCount = 16 ∧ genus (GaloisField 3 2) Ex4_5Field = 1 ∧
      closedPointCount (GaloisField 3 2) Ex4_5Field 1 = 16 ∧
      closedPointCount (GaloisField 3 2) Ex4_5Field 1 = maxRationalPlaceCount 9 1 ∧
      IsMaximalFunctionField (GaloisField 3 2) Ex4_5Field := by
  let _ : ex4_5Curve.toAffine.IsElliptic := inferInstance
  have hcard : Nat.card (GaloisField 3 2) = 9 := GaloisField.card 3 2 (by decide)
  have hpt : ex4_5Curve.pointCount = 16 := by
    have htr := TauCeti.WorkedExamples.frobeniusTrace_baseChange_curveX3SubX (GaloisField 3 2) hcard
    rw [← ex4_5Curve_eq_baseChange_curveX3SubX, ex4_5Curve.frobeniusTrace_def, hcard] at htr; omega
  have hg : genus (GaloisField 3 2) Ex4_5Field = 1 := ex4_5Curve.toAffine.genus_functionField
  have hcnt : closedPointCount (GaloisField 3 2) Ex4_5Field 1 = 16 :=
    (closedPointCount_functionField_eq_pointCount ex4_5Curve).trans hpt
  have hsqrt9 : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hpt, hg, hcnt, by rw [hcnt, maxRationalPlaceCount_nine_one], ?_⟩
  rw [isMaximalFunctionField_iff, hcnt, hg, hcard]; norm_num [hsqrt9]

/-- Example 4.5 (`main.tex` line 653): $L(t) = 1 + 6 t + 9 t^2$. -/
theorem zetaPolynomial_ex4_5 :
    zetaPolynomial (GaloisField 3 2) Ex4_5Field = 1 + C 6 * X + C 9 * X ^ 2 ∧
      (zetaPolynomial (GaloisField 3 2) Ex4_5Field).coeff 0 = 1 ∧
      (zetaPolynomial (GaloisField 3 2) Ex4_5Field).coeff 1 = 6 ∧
      (zetaPolynomial (GaloisField 3 2) Ex4_5Field).coeff 2 = 9 ∧
      ∀ j, 3 ≤ j → (zetaPolynomial (GaloisField 3 2) Ex4_5Field).coeff j = 0 := by
  have hcard : Nat.card (GaloisField 3 2) = 9 := GaloisField.card 3 2 (by decide)
  obtain ⟨hc0, hc1, hc2, hcj⟩ := coeff_zetaPolynomial_functionField ex4_5Curve
  refine ⟨by rw [zetaPolynomial_functionField_eq ex4_5Curve, ex4_5_invariants.1, hcard]; norm_num,
    hc0, by rw [hc1, ex4_5_invariants.1, hcard]; norm_num, by rw [hc2, hcard]; norm_num, hcj⟩

/-- Example 4.5 (`main.tex` line 654): $A_i = \sum_{j = 0}^i (9^{i + 1 - j} - 1) a_j / 8$
($i \le 4$). -/
theorem effectiveDivisorCount_ex4_5 :
    (∀ i : ℕ, 8 * (Divisor.effectiveDivisorCount (GaloisField 3 2) Ex4_5Field i : ℤ) =
      ∑ j ∈ Finset.range (i + 1),
        ((9 : ℤ) ^ (i + 1 - j) - 1) * (zetaPolynomial (GaloisField 3 2) Ex4_5Field).coeff j) ∧
    (∀ i : ℕ, (Divisor.effectiveDivisorCount (GaloisField 3 2) Ex4_5Field i : ℝ) =
      ∑ j ∈ Finset.range (i + 1), ((9 : ℝ) ^ (i + 1 - j) - 1) *
        ((zetaPolynomial (GaloisField 3 2) Ex4_5Field).coeff j : ℝ) / 8) ∧
    Divisor.effectiveDivisorCount (GaloisField 3 2) Ex4_5Field 0 = 1 ∧
    Divisor.effectiveDivisorCount (GaloisField 3 2) Ex4_5Field 1 = 16 ∧
    Divisor.effectiveDivisorCount (GaloisField 3 2) Ex4_5Field 2 = 160 ∧
    Divisor.effectiveDivisorCount (GaloisField 3 2) Ex4_5Field 3 = 1456 ∧
    Divisor.effectiveDivisorCount (GaloisField 3 2) Ex4_5Field 4 = 13120 := by
  have hcard : Nat.card (GaloisField 3 2) = 9 := GaloisField.card 3 2 (by decide)
  obtain ⟨_, ha0, ha1, ha2, _⟩ := zetaPolynomial_ex4_5
  have hZR := effectiveDivisorCount_weierstrass_range ex4_5Curve hcard rfl (by decide)
  have h0 := (hZR 0).1; have h1 := (hZR 1).1; have h2 := (hZR (1 + 1)).1
  have h3 := (hZR (1 + 1 + 1)).1; have h4 := (hZR (1 + 1 + 1 + 1)).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ha0, ha1, ha2] at h0 h1 h2 h3 h4
  norm_num at h0 h1 h2 h3 h4
  dsimp only [Ex4_5Field]
  exact ⟨fun i ↦ by simpa using (hZR i).1, fun i ↦ by simpa using (hZR i).2,
    by omega, by omega, by omega, by omega, by omega⟩

/-- **Example 4.5 (`\label{ex:4.5}`, lines 655--658)**: $10$-ary $(16, M, d)$ codes
($2 \le d \le 15$). -/
theorem ex4_5_codes {d : ℕ} (hd_low : 2 ≤ d) (hd_high : d ≤ 15) :
    ∃ C : Ex4_5Code, 2 ≤ C.card ∧
      (C : Set (Fin 16 → Option (GaloisField 3 2))).hammingMinDist = d ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ 16 - d → 1 + ∑ i ∈ Finset.range ((16 - d - m) / 2 + 1),
        8 ^ i * 9 ^ m * Divisor.effectiveDivisorCount (GaloisField 3 2) Ex4_5Field i ≤ C.card := by
  have hcard : Nat.card (GaloisField 3 2) = 9 := GaloisField.card 3 2 (by decide)
  obtain ⟨C, hC2, hCd, hCnat, _⟩ :=
    exists_code_weierstrass_exact_dist ex4_5Curve (n := 16) (d := d)
      (by rw [hcard]; decide) (by rw [ex4_5_invariants.1]) hd_low hd_high
  rw [hcard] at hCnat; exact ⟨C, hC2, hCd, hCnat⟩

/-- Example 4.5 bound $1 + \sum_{i = 0}^{\lfloor(16 - d - m) / 2\rfloor} 8^i \cdot 9^m A_i$. -/
noncomputable def ex4_5Bound (d m : ℕ) : ℕ :=
  1 + ∑ i ∈ Finset.range ((16 - d - m) / 2 + 1),
    8 ^ i * 9 ^ m * Divisor.effectiveDivisorCount (GaloisField 3 2) Ex4_5Field i

/-- Definitional expansion of `ex4_5Bound`. -/
theorem ex4_5Bound_def (d m : ℕ) : ex4_5Bound d m = 1 + ∑ i ∈ Finset.range ((16 - d - m) / 2 + 1),
    8 ^ i * 9 ^ m * Divisor.effectiveDivisorCount (GaloisField 3 2) Ex4_5Field i := by rfl

private def ex4_5Ai : ℕ → ℕ | 0 => 1 | 1 => 16 | 2 => 160 | 3 => 1456 | 4 => 13120 | _ => 0
private def ex4_5BoundClosed (d m : ℕ) : ℕ :=
  1 + ∑ i ∈ Finset.range ((16 - d - m) / 2 + 1), 8 ^ i * 9 ^ m * ex4_5Ai i
private lemma ex4_5Bound_eq_closed {d m : ℕ} (hd : 7 ≤ d) :
    ex4_5Bound d m = ex4_5BoundClosed d m := by
  obtain ⟨_, _, hA0, hA1, hA2, hA3, hA4⟩ := effectiveDivisorCount_ex4_5
  rw [ex4_5Bound_def, ex4_5BoundClosed]; congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi4 : i ≤ 4 := by have := Finset.mem_range.mp hi; omega
  interval_cases i <;> simp [ex4_5Ai, hA0, hA1, hA2, hA3, hA4]
private lemma ex4_5_row {d m₀ M c₁ c₂ : ℕ} (hd7 : 7 ≤ d := by decide) (hd15 : d ≤ 15 := by decide)
    (hm₀ : m₀ ∈ Finset.Icc 1 (16 - d) := by decide) (hv : ex4_5BoundClosed d m₀ = M := by decide)
    (hsup : (Finset.Icc 1 (16 - d)).sup' ⟨m₀, hm₀⟩ (ex4_5BoundClosed d) = M := by decide)
    (hc₁ : c₁ < M := by decide) (hc₂ : c₂ < M := by decide) :
    (Finset.Icc 1 (16 - d)).sup' ⟨m₀, hm₀⟩ (ex4_5Bound d) = M ∧ ex4_5Bound d m₀ = M ∧
      ∃ C : Ex4_5Code, (C : Set (Fin 16 → Option (GaloisField 3 2))).hammingMinDist = d ∧
        M ≤ C.card ∧ c₁ < C.card ∧ c₂ < C.card := by
  have hv' : ex4_5Bound d m₀ = M := (ex4_5Bound_eq_closed hd7).trans hv
  obtain ⟨C, _, hd, hb⟩ := ex4_5_codes (by omega) hd15
  have hM : M ≤ C.card := hv' ▸ hb m₀ (Finset.mem_Icc.mp hm₀).1 (Finset.mem_Icc.mp hm₀).2
  exact ⟨by rwa [Finset.sup'_congr ⟨m₀, hm₀⟩ rfl (fun _ _ ↦ ex4_5Bound_eq_closed hd7)], hv', C, hd,
    hM, hc₁.trans_le hM, hc₂.trans_le hM⟩

/-- **Table II verification for $7 \le d \le 13$ (`\label{table:2}`, lines 673--685)**. -/
theorem ex4_5_table_two :
    ((Finset.Icc 1 9).sup' ⟨7, by decide⟩ (ex4_5Bound 7) = 617003002 ∧ ex4_5Bound 7 7 = 617003002 ∧
      ∃ C : Ex4_5Code, (C : Set (Fin 16 → Option (GaloisField 3 2))).hammingMinDist = 7 ∧
        617003002 ≤ C.card ∧ 387420489 < C.card ∧ 513158119 < C.card) ∧
    ((Finset.Icc 1 8).sup' ⟨6, by decide⟩ (ex4_5Bound 8) = 68555890 ∧ ex4_5Bound 8 6 = 68555890 ∧
      ∃ C : Ex4_5Code, (C : Set (Fin 16 → Option (GaloisField 3 2))).hammingMinDist = 8 ∧
        68555890 ≤ C.card ∧ 43046721 < C.card ∧ 46650739 < C.card) ∧
    ((Finset.Icc 1 7).sup' ⟨5, by decide⟩ (ex4_5Bound 9) = 7617322 ∧ ex4_5Bound 9 5 = 7617322 ∧
      ∃ C : Ex4_5Code, (C : Set (Fin 16 → Option (GaloisField 3 2))).hammingMinDist = 9 ∧
        7617322 ≤ C.card ∧ 4782969 < C.card ∧ 4240977 < C.card) ∧
    ((Finset.Icc 1 6).sup' ⟨4, by decide⟩ (ex4_5Bound 10) = 846370 ∧ ex4_5Bound 10 4 = 846370 ∧
      ∃ C : Ex4_5Code, (C : Set (Fin 16 → Option (GaloisField 3 2))).hammingMinDist = 10 ∧
        846370 ≤ C.card ∧ 531441 < C.card ∧ 385544 < C.card) ∧
    ((Finset.Icc 1 5).sup' ⟨3, by decide⟩ (ex4_5Bound 11) = 94042 ∧ ex4_5Bound 11 3 = 94042 ∧
      ∃ C : Ex4_5Code, (C : Set (Fin 16 → Option (GaloisField 3 2))).hammingMinDist = 11 ∧
        94042 ≤ C.card ∧ 59049 < C.card ∧ 35050 < C.card) ∧
    ((Finset.Icc 1 4).sup' ⟨2, by decide⟩ (ex4_5Bound 12) = 10450 ∧ ex4_5Bound 12 2 = 10450 ∧
      ∃ C : Ex4_5Code, (C : Set (Fin 16 → Option (GaloisField 3 2))).hammingMinDist = 12 ∧
        10450 ≤ C.card ∧ 6561 < C.card ∧ 3187 < C.card) ∧
    ((Finset.Icc 1 3).sup' ⟨1, by decide⟩ (ex4_5Bound 13) = 1162 ∧ ex4_5Bound 13 1 = 1162 ∧
      ∃ C : Ex4_5Code, (C : Set (Fin 16 → Option (GaloisField 3 2))).hammingMinDist = 13 ∧
        1162 ≤ C.card ∧ 729 < C.card ∧ 290 < C.card) :=
  ⟨ex4_5_row, ex4_5_row, ex4_5_row, ex4_5_row, ex4_5_row, ex4_5_row, ex4_5_row⟩

/-- **Table II $d = 14$ boundary (`\label{table:2}`, line 687)**: valid maximum $82$ over
$1 \le m \le 2$ vs. `ex4_5Bound 14 0 = 130` at $m = 0$, where `constructionCode` has size $10$. -/
theorem ex4_5_d14_boundary :
    (Finset.Icc 1 2).sup' ⟨2, by decide⟩ (ex4_5Bound 14) = 82 ∧ ex4_5Bound 14 2 = 82 ∧
    ex4_5Bound 14 0 = 130 ∧
    (∃ C : Ex4_5Code, (C : Set (Fin 16 → Option (GaloisField 3 2))).hammingMinDist = 14 ∧
      82 ≤ C.card ∧ 81 < C.card ∧ 27 < C.card) ∧
    (∀ (P : Fin 16 → Place (GaloisField 3 2) Ex4_5Field) (hP : ∀ i, (P i).degree = 1),
      (constructionCode P hP (0 : Divisor (GaloisField 3 2) Ex4_5Field) 1).card = 10) := by
  let _ : ex4_5Curve.toAffine.IsElliptic := inferInstance
  have hcard : Nat.card (GaloisField 3 2) = 9 := GaloisField.card 3 2 (by decide)
  obtain ⟨hsup, hv2, C14, hd14, hc14, h81, h27⟩ :=
    ex4_5_row (d := 14) (m₀ := 2) (M := 82) (c₁ := 81) (c₂ := 27)
  refine ⟨hsup, hv2, (ex4_5Bound_eq_closed (by decide)).trans (by decide),
    ⟨C14, hd14, hc14, h81, h27⟩, fun P hP ↦ ?_⟩
  rw [card_constructionCode_zero_one ex4_5Curve.toAffine.isFunctionField
    ex4_5Curve.toAffine.isIntegrallyClosedIn_functionField ex4_5_invariants.2.1 (by decide) P hP,
    hcard]

end Example4_5

end Papers.arxiv_2208_14569
