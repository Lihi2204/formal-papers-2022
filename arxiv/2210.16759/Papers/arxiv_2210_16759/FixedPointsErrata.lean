module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachna Aggarwal, Krishnendu Gongopadhyay,
   Mukund Madhav Mishra, "Fixed points and normal automorphisms of the unit ball of bounded
   operators on $\mathbb{C}^n$", arXiv:2210.16759 (v4), https://arxiv.org/abs/2210.16759, DOI:
   https://doi.org/10.1007/s43037-023-00255-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Papers.arxiv_2210_16759.FixedPoints
public import Papers.arxiv_2210_16759.HilbertDimension

/-!
# Errata Counterexamples for Section 5 Generic Fixed-Point Statements

Provides three explicit compiling counterexamples on Euclidean spaces satisfying the standing
unequal-dimension assumption `HasDifferentHilbertDim` for `arXiv:2210.16759v4`:
1. `fixedPoints_unitary_zero_counterexample` (Theorem `\label{y}`): a unitary operator
   `blockOp (Complex.I • 1) 0 0 1` on $\mathbb{C}^2 \oplus \mathbb{C}^1$ with $k = 0$ has
   a unique $2^0$-element generic fixed point $F = 0$, showing `0 < k` is essential and
   generic fixed points need not lie on $\partial\mathcal{B}$ when $k = 0$.
2. `fixedPoints_shared_eigenvalue_counterexample` (Lemma `\label{l1}`, Theorem `\label{y}`):
   a non-unitary normal operator on $\mathbb{C}^3 \oplus \mathbb{C}^2$ with $k = 1$ where
   $U|_{(\mathrm{ran}\,C)^\perp}$ and $V|_{K'^\perp}$ share eigenvalue `1` admits a
   $2^2$-element generic fixed-point family ($q = 2 > k$) violating $y_m \in \mathrm{ran}\,C$,
   showing `HasDistinctGenericEigenvalues` is required.
3. `fixedPoints_infinite_generic_counterexample` (Theorems `\label{g}`, `\label{y}`): a
   non-unitary normal operator on $\mathbb{C}^3 \oplus \mathbb{C}^2$ with $k = 2$ and
   degenerate `V`-eigenvalues admits infinitely many distinct generic fixed points across
   varying orthonormal eigenbases.

## Main declarations
* `Papers.arxiv_2210_16759.fixedPoints_unitary_zero_counterexample`
* `Papers.arxiv_2210_16759.fixedPoints_shared_eigenvalue_counterexample`
* `Papers.arxiv_2210_16759.fixedPoints_infinite_generic_counterexample`

## Source correspondence
* Theorem `\label{y}`, Theorem `\label{g}`, and Lemma `\label{l1}` (`main.tex` lines 153–158,
  791–888).

## Formalization notes
All three statements are boundary counterexamples documenting exact side hypotheses needed for
Theorem `\label{y}`, Theorem `\label{g}`, and Lemma `\label{l1}`.
-/

public section

open ContinuousLinearMap Filter Function InnerProductSpace Metric Set Submodule
open scoped InnerProductSpace InnerProduct

namespace Papers.arxiv_2210_16759

noncomputable section

local notation "L[" X ", " Y "]" => X →L[ℂ] Y
local notation "Lp₂[" H ", " K "]" => WithLp 2 (H × K)
local notation "End₂[" H ", " K "]" => WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)

section ErrataHelpers

private lemma one_comp_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (f : L[F, E]) :
    (1 : L[E, E]) ∘L f = f := ContinuousLinearMap.id_comp f

private lemma comp_one_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (f : L[F, E]) :
    f ∘L (1 : L[F, F]) = f := ContinuousLinearMap.comp_id f

private lemma rankOne_comp_rankOne_eq {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (y₁ : G) (x₁ : F) (y₂ : F) (x₂ : E) :
    rankOne ℂ y₁ x₁ ∘L rankOne ℂ y₂ x₂ = ⟪x₁, y₂⟫_ℂ • rankOne ℂ y₁ x₂ := by
  ext z
  simp only [ContinuousLinearMap.comp_apply, rankOne_apply, inner_smul_right,
    smul_apply, smul_smul, mul_comm ⟪x₁, y₂⟫_ℂ]

private lemma isPositive_and_isUnit_one_add_proj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {P : L[E, E]} (hP_sa : P† = P)
    (hP_idem : P ∘L P = P) {c : ℝ} (hc : 0 ≤ c) :
    ((1 : L[E, E]) + (c : ℂ) • P).IsPositive ∧ IsUnit ((1 : L[E, E]) + (c : ℂ) • P) := by
  have hBsa : ((1 : L[E, E]) + (c : ℂ) • P)† = (1 : L[E, E]) + (c : ℂ) • P := by
    rw [map_add, adjoint_one, map_smulₛₗ, Complex.conj_ofReal, hP_sa]
  have hpos : ((1 : L[E, E]) + (c : ℂ) • P).IsPositive := by
    refine ContinuousLinearMap.isPositive_def'.mpr
      ⟨ContinuousLinearMap.isSelfAdjoint_iff'.mpr hBsa, fun x ↦ ?_⟩
    have hP_re : RCLike.re ⟪P x, x⟫_ℂ = ‖P x‖ ^ 2 := by
      have h1 : ⟪P x, x⟫_ℂ = ⟪P (P x), x⟫_ℂ := by
        have h := congr($hP_idem x); exact congrArg (⟪·, x⟫_ℂ) h.symm
      rw [h1, ← adjoint_inner_right P (P x) x, hP_sa, inner_self_eq_norm_sq]
    rw [reApplyInnerSelf_apply, add_apply, one_apply_eq_self, smul_apply, inner_add_left,
      inner_smul_left, Complex.conj_ofReal, map_add, inner_self_eq_norm_sq,
      RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, ← RCLike.re_eq_complex_re, hP_re]
    positivity
  have hc1R : c + 1 ≠ 0 := by linarith
  have hc1C : (c : ℂ) + 1 ≠ 0 := by exact_mod_cast hc1R
  let d : ℂ := ((c / (c + 1) : ℝ) : ℂ)
  let inv : L[E, E] := (1 : L[E, E]) - d • P
  have hmul : (c : ℂ) - d - (c : ℂ) * d = 0 := by
    dsimp [d]; push_cast; field_simp [hc1C]; ring
  have hL : ((1 : L[E, E]) + (c : ℂ) • P) ∘L inv = 1 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hPPx : P (P x) = P x := congr($hP_idem x)
    have h1 : (((1 : L[E, E]) + (c : ℂ) • P) ∘L inv) x =
        x + ((c : ℂ) - d - (c : ℂ) * d) • P x := by
      simp only [inv, ContinuousLinearMap.comp_apply, add_apply, sub_apply, one_apply_eq_self,
        smul_apply, map_sub, map_smul, hPPx]
      module
    rw [h1, hmul, zero_smul, add_zero]; rfl
  have hR : inv ∘L ((1 : L[E, E]) + (c : ℂ) • P) = 1 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hPPx : P (P x) = P x := congr($hP_idem x)
    have h1 : (inv ∘L ((1 : L[E, E]) + (c : ℂ) • P)) x =
        x + ((c : ℂ) - d - (c : ℂ) * d) • P x := by
      simp only [inv, ContinuousLinearMap.comp_apply, sub_apply, add_apply, one_apply_eq_self,
        smul_apply, map_add, map_smul, hPPx]
      module
    rw [h1, hmul, zero_smul, add_zero]; rfl
  exact ⟨hpos, ⟨⟨(1 : L[E, E]) + (c : ℂ) • P, inv, hL, hR⟩, rfl⟩⟩

private lemma rankOne_diag_sa_idem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {e : E} (he : ‖e‖ = 1) :
    (rankOne ℂ e e)† = rankOne ℂ e e ∧ rankOne ℂ e e ∘L rankOne ℂ e e = rankOne ℂ e e := by
  have hee : ⟪e, e⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, he]
  exact ⟨adjoint_rankOne e e, by rw [rankOne_comp_rankOne_eq, hee, one_smul]⟩

private abbrev ce3H := EuclideanSpace ℂ (Fin 3)
private abbrev ce3K := EuclideanSpace ℂ (Fin 2)
private def ce3_e : OrthonormalBasis (Fin 3) ℂ ce3H :=
  EuclideanSpace.basisFun (Fin 3) ℂ
private def ce3_f : OrthonormalBasis (Fin 2) ℂ ce3K :=
  EuclideanSpace.basisFun (Fin 2) ℂ
private def ce3_cR (m : ℕ) : ℝ := (((m : ℝ) + 1) ^ 2 - 1) / (((m : ℝ) + 1) ^ 2 + 1)
private def ce3_sR (m : ℕ) : ℝ := (2 * ((m : ℝ) + 1)) / (((m : ℝ) + 1) ^ 2 + 1)

private lemma ce3_cs_sq (m : ℕ) : ce3_cR m ^ 2 + ce3_sR m ^ 2 = 1 := by
  have hden : ((m : ℝ) + 1) ^ 2 + 1 ≠ 0 := by positivity
  dsimp [ce3_cR, ce3_sR]; field_simp [hden]; ring

private def ce3_zvec (m : ℕ) : Fin 2 → ce3K :=
  ![(ce3_cR m : ℂ) • ce3_f 0 + (ce3_sR m : ℂ) • ce3_f 1,
    -(ce3_sR m : ℂ) • ce3_f 0 + (ce3_cR m : ℂ) • ce3_f 1]

private def ce3_yvec (m : ℕ) : Fin 2 → ce3H :=
  ![(ce3_cR m : ℂ) • ce3_e 0 + (ce3_sR m : ℂ) • ce3_e 1,
    -(ce3_sR m : ℂ) • ce3_e 0 + (ce3_cR m : ℂ) • ce3_e 1]

private lemma ce3_zvec_orthonormal (m : ℕ) : Orthonormal ℂ (ce3_zvec m) := by
  have hf00 : ⟪ce3_f 0, ce3_f 0⟫_ℂ = 1 := ce3_f.inner_eq_one 0
  have hf11 : ⟪ce3_f 1, ce3_f 1⟫_ℂ = 1 := ce3_f.inner_eq_one 1
  have hf01 : ⟪ce3_f 0, ce3_f 1⟫_ℂ = 0 := ce3_f.inner_eq_zero (by decide)
  have hf10 : ⟪ce3_f 1, ce3_f 0⟫_ℂ = 0 := ce3_f.inner_eq_zero (by decide)
  have hcsC : (ce3_cR m : ℂ) * ce3_cR m + (ce3_sR m : ℂ) * ce3_sR m = 1 := by
    exact_mod_cast (by simpa [sq] using ce3_cs_sq m)
  rw [orthonormal_iff_ite]; intro i j
  fin_cases i <;> fin_cases j <;> dsimp only [ce3_zvec]
  · simp only [Fin.zero_eta, ↓reduceIte, Matrix.cons_val_zero, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, hf00, hf11, hf01, hf10, mul_one,
      mul_zero, add_zero, zero_add]
    exact hcsC
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hf00, hf11, hf01, hf10, mul_one, mul_zero, add_zero, zero_add]
    ring
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_one,
      Matrix.cons_val_zero, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      map_neg, Complex.conj_ofReal, hf00, hf11, hf01, hf10, mul_one, mul_zero, add_zero,
      zero_add]
    ring
  · simp only [Fin.mk_one, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, map_neg,
      Complex.conj_ofReal, hf00, hf11, hf01, hf10, mul_one, mul_zero, add_zero, zero_add]
    rw [mul_neg, neg_mul, neg_neg, add_comm]
    exact hcsC

private lemma ce3_yvec_ne_zero (m : ℕ) (r : Fin 2) : ce3_yvec m r ≠ 0 := fun h0 ↦ by
  have he00 : ⟪ce3_e 0, ce3_e 0⟫_ℂ = 1 := ce3_e.inner_eq_one 0
  have he11 : ⟪ce3_e 1, ce3_e 1⟫_ℂ = 1 := ce3_e.inner_eq_one 1
  have he01 : ⟪ce3_e 0, ce3_e 1⟫_ℂ = 0 := ce3_e.inner_eq_zero (by decide)
  have he10 : ⟪ce3_e 1, ce3_e 0⟫_ℂ = 0 := ce3_e.inner_eq_zero (by decide)
  have hcsC : (ce3_cR m : ℂ) * ce3_cR m + (ce3_sR m : ℂ) * ce3_sR m = 1 := by
    exact_mod_cast (by simpa [sq] using ce3_cs_sq m)
  have hnorm : ⟪ce3_yvec m r, ce3_yvec m r⟫_ℂ = 1 := by
    fin_cases r <;> dsimp only [ce3_yvec]
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal, he00, he11, he01, he10, mul_one,
        mul_zero, add_zero, zero_add]
      exact hcsC
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, inner_add_left,
        inner_add_right, inner_smul_left, inner_smul_right, map_neg, Complex.conj_ofReal, he00,
        he11, he01, he10, mul_one, mul_zero, add_zero, zero_add]
      rw [mul_neg, neg_mul, neg_neg, add_comm]
      exact hcsC
  rw [h0, inner_zero_left] at hnorm
  exact zero_ne_one hnorm

private def ce3_zONB (m : ℕ) : OrthonormalBasis (Fin 2) ℂ ce3K :=
  Module.Basis.toOrthonormalBasis
    (basisOfLinearIndependentOfCardEqFinrank (ce3_zvec_orthonormal m).linearIndependent
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin]))
    (by
      have hcard : Fintype.card (Fin 2) = Module.finrank ℂ ce3K := by
        rw [Fintype.card_fin, finrank_euclideanSpace_fin]
      rw [coe_basisOfLinearIndependentOfCardEqFinrank
        (ce3_zvec_orthonormal m).linearIndependent hcard]
      exact ce3_zvec_orthonormal m)

private lemma ce3_zONB_apply (m : ℕ) (r : Fin 2) : ce3_zONB m r = ce3_zvec m r := by
  have hcard : Fintype.card (Fin 2) = Module.finrank ℂ ce3K := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  simp only [ce3_zONB, Module.Basis.coe_toOrthonormalBasis]
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank
    (ce3_zvec_orthonormal m).linearIndependent hcard) r

private lemma ce3_strictMono : StrictMono (fun m : ℕ ↦ ce3_cR m ^ 2 - ce3_sR m ^ 2) := by
  intro m₁ m₂ hm
  have hdiff_eq : ∀ m : ℕ, ce3_cR m ^ 2 - ce3_sR m ^ 2 =
      1 - 8 * (((m : ℝ) + 1) ^ 2) / ((((m : ℝ) + 1) ^ 2 + 1) ^ 2) := fun m ↦ by
    have hden : ((m : ℝ) + 1) ^ 2 + 1 ≠ 0 := by positivity
    dsimp [ce3_cR, ce3_sR]; field_simp [hden]; ring
  dsimp only
  rw [hdiff_eq m₁, hdiff_eq m₂]
  set u₁ : ℝ := ((m₁ : ℝ) + 1) ^ 2
  set u₂ : ℝ := ((m₂ : ℝ) + 1) ^ 2
  have hu1 : 1 ≤ u₁ := by
    have h : (1 : ℝ) ≤ (m₁ : ℝ) + 1 := by linarith
    nlinarith
  have hm' : (m₁ : ℝ) < (m₂ : ℝ) := Nat.cast_lt.mpr hm
  have hu12 : u₁ < u₂ := by nlinarith
  have hu1u2 : 1 < u₁ * u₂ := by nlinarith
  have hden1 : (u₁ + 1) ^ 2 ≠ 0 := by positivity
  have hden2 : (u₂ + 1) ^ 2 ≠ 0 := by positivity
  have hpos_diff : 0 < u₁ / (u₁ + 1) ^ 2 - u₂ / (u₂ + 1) ^ 2 := by
    have hid : u₁ / (u₁ + 1) ^ 2 - u₂ / (u₂ + 1) ^ 2 =
        ((u₂ - u₁) * (u₁ * u₂ - 1)) / ((u₁ + 1) ^ 2 * (u₂ + 1) ^ 2) := by
      rw [div_sub_div _ _ hden1 hden2]
      congr 1; ring
    rw [hid]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  have h8 : 8 * u₁ / (u₁ + 1) ^ 2 - 8 * u₂ / (u₂ + 1) ^ 2 =
      8 * (u₁ / (u₁ + 1) ^ 2 - u₂ / (u₂ + 1) ^ 2) := by ring
  linarith

end ErrataHelpers

section Counterexamples

/-- **Counterexample 1 (`k = 0` unitary case in Theorem `\label{y}`)**:
For $H = \mathbb{C}^2$ and $K = \mathbb{C}^1$ (`HasDifferentHilbertDim`), the unitary operator
$T = \mathrm{diag}(i I, I)$ satisfies $k = \dim(\mathrm{ran}\,C) = 0$ and has the unique
$2^0$-element generic fixed point $F = 0$, yet $T$ is not non-unitary normal and
$0 \notin \partial\mathcal{B}$. -/
theorem fixedPoints_unitary_zero_counterexample :
    let H := EuclideanSpace ℂ (Fin 2)
    let K := EuclideanSpace ℂ (Fin 1)
    let T : End₂[H, K] := blockOp (Complex.I • (1 : L[H, H])) 0 0 (1 : L[K, K])
    HasDifferentHilbertDim H K ∧ IsPseudoUnitary T ∧ T ∈ unitary (End₂[H, K]) ∧
      ¬ IsNonUnitaryNormal T ∧
      Module.finrank ℂ (LinearMap.range (polarC T : K →ₗ[ℂ] H)) = 0 ∧
      {F : L[K, H] | IsGenericFixedPoint T F} = {0} ∧
      (∀ F : L[K, H], IsGenericFixedPoint T F → F ∉ operatorUnitSphere H K) := by
  intro H K T
  have hdim : HasDifferentHilbertDim H K := hasDifferentHilbertDim_euclidean_iff.mpr (by decide)
  have hU : Complex.I • (1 : L[H, H]) ∈ unitary L[H, H] := by
    rw [Unitary.mem_iff]
    constructor
    · change (Complex.I • (1 : L[H, H]))† ∘L (Complex.I • (1 : L[H, H])) = 1
      rw [map_smulₛₗ, adjoint_one, smul_comp, comp_smul, one_comp_eq, smul_smul,
        Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    · change (Complex.I • (1 : L[H, H])) ∘L (Complex.I • (1 : L[H, H]))† = 1
      rw [map_smulₛₗ, adjoint_one, smul_comp, comp_smul, one_comp_eq, smul_smul,
        Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hTu_both : IsPseudoUnitary T ∧ T ∈ unitary (End₂[H, K]) :=
    isPseudoUnitary_and_mem_unitary_iff.mpr ⟨Complex.I • 1, hU, 1, one_mem _, rfl⟩
  have hT : IsPseudoUnitary T := hTu_both.1
  have hTu : T ∈ unitary (End₂[H, K]) := hTu_both.2
  have hC0 : polarC T = 0 := hT.mem_unitary_iff_polarC_eq_zero.mp hTu
  have hk0 : Module.finrank ℂ (LinearMap.range (polarC T : K →ₗ[ℂ] H)) = 0 := by
    have hr0 : LinearMap.range (polarC T : K →ₗ[ℂ] H) = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨w, rfl⟩; simp [hC0]
    rw [hr0, finrank_bot]
  have hzero_gen : IsGenericFixedPoint T (0 : L[K, H]) := by
    refine isGenericFixedPoint_iff.mpr
      ⟨0, EuclideanSpace.basisFun (Fin 1) ℂ, Fin.elim0, Fin.elim0,
        isGenericFixedPointFamily_iff.mpr ⟨by omega, fun m ↦ m.elim0, fun θ r ↦ ⟨1, ?_⟩⟩, ?_⟩
    · rw [genericFixedPointMap_apply_ge _ _ _ (Nat.zero_le r.1)]
      apply WithLp.ofLp_injective 2; ext <;> simp [T]
    · refine ContinuousLinearMap.ext fun x ↦ ?_
      have hx : x = x 0 • EuclideanSpace.basisFun (Fin 1) ℂ 0 := by
        simpa [Fin.sum_univ_one] using
          ((EuclideanSpace.basisFun (Fin 1) ℂ).sum_repr x).symm
      symm
      rw [hx, map_smul, genericFixedPointMap_apply_ge (q := 0) _ _ _ (Nat.zero_le (0 : Fin 1).1),
        smul_zero]
      simp
  have hgen_eq_zero : ∀ F : L[K, H], IsGenericFixedPoint T F → F = 0 := by
    intro F hF
    obtain ⟨q, z', y', θ', hfam, hF⟩ := isGenericFixedPoint_iff.mp hF
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · rw [hF]
      refine ContinuousLinearMap.ext fun x ↦ ?_
      have hx : x = ((z'.repr x) 0) • z' 0 := by
        simpa [Fin.sum_univ_one] using (z'.sum_repr x).symm
      rw [hx, map_smul, genericFixedPointMap_apply_ge _ _ _ (Nat.zero_le 0), smul_zero,
        zero_apply]
    · exfalso
      have hfam' := isGenericFixedPointFamily_iff.mp hfam
      let m₀ : Fin q := ⟨0, hq_pos⟩
      obtain ⟨lam1, h1⟩ := hfam'.2.2 (fun _ ↦ true) (Fin.castLE hfam'.1 m₀)
      rw [genericFixedPointMap_apply_castLE hfam'.1] at h1
      simp only [↓reduceIte, one_smul] at h1
      have h1_fst := congrArg (fun v : Lp₂[H, K] ↦ v.ofLp.1) h1
      have h1_snd := congrArg (fun v : Lp₂[H, K] ↦ v.ofLp.2) h1
      simp only [T, blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp,
        zero_apply, add_zero, smul_apply, one_apply_eq_self, WithLp.ofLp_smul,
        Prod.smul_fst] at h1_fst
      simp only [T, blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp,
        zero_apply, zero_add, one_apply_eq_self, WithLp.ofLp_smul, Prod.smul_snd] at h1_snd
      have hI : Complex.I = lam1 := smul_left_injective ℂ (hfam'.2.1 m₀) h1_fst
      have h1_eq : (1 : ℂ) = lam1 :=
        smul_left_injective ℂ (z'.orthonormal.ne_zero (Fin.castLE hfam'.1 m₀))
          (by simpa [one_smul] using h1_snd)
      have hI1 : Complex.I = 1 := hI.trans h1_eq.symm
      have him := congrArg Complex.im hI1
      norm_num at him
  have hset : {F : L[K, H] | IsGenericFixedPoint T F} = {0} := by
    ext F
    exact ⟨fun hF ↦ hgen_eq_zero F hF, fun h0 ↦ by rw [mem_singleton_iff.mp h0]; exact hzero_gen⟩
  refine ⟨hdim, hT, hTu, fun hnu ↦ (isNonUnitaryNormal_iff.mp hnu).2 hTu, hk0, hset,
    fun F hF hsph ↦ ?_⟩
  rw [hgen_eq_zero F hF, mem_operatorUnitSphere_iff, norm_zero] at hsph
  norm_num at hsph

/-- **Counterexample 2 (shared boundary eigenvalue in Lemma `\label{l1}` & Theorem `\label{y}`)**:
For $H = \mathbb{C}^3$ and $K = \mathbb{C}^2$ (`HasDifferentHilbertDim`), a non-unitary normal
$T \in \mathcal{G}$ with $k = 1$ where $U|_{(\mathrm{ran}\,C)^\perp} = I$ and
$V|_{K'^\perp} = I$ share eigenvalue `1` admits a `2 ^ 2`-element generic fixed-point family
with $q = 2 > 1 = k$ and $y_1 \notin \mathrm{ran}\,C$, showing `HasDistinctGenericEigenvalues`
cannot be dropped. -/
theorem fixedPoints_shared_eigenvalue_counterexample :
    let H := EuclideanSpace ℂ (Fin 3)
    let K := EuclideanSpace ℂ (Fin 2)
    let e := EuclideanSpace.basisFun (Fin 3) ℂ
    let f := EuclideanSpace.basisFun (Fin 2) ℂ
    let B : L[H, H] := (1 : L[H, H]) + ((1 / 4 : ℝ) : ℂ) • rankOne ℂ (e 0) (e 0)
    let E : L[K, K] := (1 : L[K, K]) + ((1 / 4 : ℝ) : ℂ) • rankOne ℂ (f 0) (f 0)
    let C : L[K, H] := ((3 / 4 : ℝ) : ℂ) • rankOne ℂ (e 0) (f 0)
    let T : End₂[H, K] := blockOp B C (C†) E
    let y : Fin 2 → H := ![e 0, e 1]
    HasDifferentHilbertDim H K ∧ IsPseudoUnitary T ∧ IsNonUnitaryNormal T ∧
      Module.finrank ℂ (LinearMap.range (polarC T : K →ₗ[ℂ] H)) = 1 ∧
      IsGenericFixedPointFamily T f y ∧
      (Set.range (genericFixedPointMap f y)).ncard = 2 ^ 2 ∧
      y 1 ∉ LinearMap.range (polarC T : K →ₗ[ℂ] H) ∧
      ¬ HasDistinctGenericEigenvalues (le_rfl : 2 ≤ 2) T f y := by
  intro H K e f B E C T y
  have he0n : ‖e 0‖ = 1 := e.orthonormal.1 0
  have hf0n : ‖f 0‖ = 1 := f.orthonormal.1 0
  have he00 : ⟪e 0, e 0⟫_ℂ = 1 := e.inner_eq_one 0
  have he01 : ⟪e 0, e 1⟫_ℂ = 0 := e.inner_eq_zero (by decide)
  have hf00 : ⟪f 0, f 0⟫_ℂ = 1 := f.inner_eq_one 0
  have hf01 : ⟪f 0, f 1⟫_ℂ = 0 := f.inner_eq_zero (by decide)
  have hPe := rankOne_diag_sa_idem he0n
  have hPf := rankOne_diag_sa_idem hf0n
  have ⟨hBpos, hBu⟩ :=
    isPositive_and_isUnit_one_add_proj hPe.1 hPe.2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have ⟨hEpos, hEu⟩ :=
    isPositive_and_isUnit_one_add_proj hPf.1 hPf.2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hBsa : B† = B := hBpos.isSelfAdjoint.adjoint_eq
  have hEsa : E† = E := hEpos.isSelfAdjoint.adjoint_eq
  have hCCadj : C ∘L C† = ((9 / 16 : ℝ) : ℂ) • rankOne ℂ (e 0) (e 0) := by
    simp only [C, map_smulₛₗ, Complex.conj_ofReal, adjoint_rankOne, smul_comp, comp_smul,
      rankOne_comp_rankOne_eq, hf00, one_smul, smul_smul]
    congr 1; push_cast; norm_num
  have hCadjC : C† ∘L C = ((9 / 16 : ℝ) : ℂ) • rankOne ℂ (f 0) (f 0) := by
    simp only [C, map_smulₛₗ, Complex.conj_ofReal, adjoint_rankOne, smul_comp, comp_smul,
      rankOne_comp_rankOne_eq, he00, one_smul, smul_smul]
    congr 1; push_cast; norm_num
  have hBB_sub : B ∘L B - C ∘L C† = 1 := by
    simp only [B, add_comp, comp_add, one_comp_eq, comp_one_eq, smul_comp, comp_smul,
      hPe.2, hCCadj]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [sub_apply, add_apply, one_apply_eq_self, smul_apply]
    have hsc : ((1 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * ((1 / 4 : ℝ) : ℂ) -
        ((9 / 16 : ℝ) : ℂ) = 0 := by push_cast; norm_num
    calc _ = x + (((1 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) +
            ((1 / 4 : ℝ) : ℂ) * ((1 / 4 : ℝ) : ℂ) - ((9 / 16 : ℝ) : ℂ)) •
            rankOne ℂ (e 0) (e 0) x := by module
      _ = x := by rw [hsc, zero_smul, add_zero]
  have hEE_sub : E ∘L E - C† ∘L C = 1 := by
    simp only [E, add_comp, comp_add, one_comp_eq, comp_one_eq, smul_comp, comp_smul,
      hPf.2, hCadjC]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [sub_apply, add_apply, one_apply_eq_self, smul_apply]
    have hsc : ((1 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * ((1 / 4 : ℝ) : ℂ) -
        ((9 / 16 : ℝ) : ℂ) = 0 := by push_cast; norm_num
    calc _ = x + (((1 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) +
            ((1 / 4 : ℝ) : ℂ) * ((1 / 4 : ℝ) : ℂ) - ((9 / 16 : ℝ) : ℂ)) •
            rankOne ℂ (f 0) (f 0) x := by module
      _ = x := by rw [hsc, zero_smul, add_zero]
  have hCE : C† ∘L B = E ∘L C† := by
    simp only [B, E, C, map_smulₛₗ, Complex.conj_ofReal, adjoint_rankOne, add_comp, comp_add,
      one_comp_eq, comp_one_eq, smul_comp, comp_smul, smul_smul, rankOne_comp_rankOne_eq,
      he00, hf00, one_smul]
    rw [smul_add, smul_smul, mul_comm ((1 / 4 : ℝ) : ℂ) ((3 / 4 : ℝ) : ℂ)]
  have hT : IsPseudoUnitary T := by
    rw [isPseudoUnitary_iff_block_relations]
    simp only [T, blockEntry11_blockOp, blockEntry12_blockOp, blockEntry21_blockOp,
      blockEntry22_blockOp, adjoint_adjoint, hBsa, hEsa]
    refine ⟨hBB_sub, hEE_sub, ?_, hBB_sub, hEE_sub, ?_⟩
    · rw [hCE, sub_self]
    · rw [← hCE, sub_self]
  have hT_eq : T = blockOp (B ∘L 1) (C ∘L 1) (C† ∘L 1) (E ∘L 1) := by
    simp only [T, comp_one_eq]
  obtain ⟨_, _, _, _, hpC⟩ := polar_unique hBpos hBu hEpos hEu (one_mem _) (one_mem _) hT_eq
  have hT_sa : IsSelfAdjoint T := by
    dsimp only [T]
    rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_blockOp, hBsa, hEsa, adjoint_adjoint]
  have hN : IsStarNormal T := hT_sa.isStarNormal
  have hC_ne : C ≠ 0 := fun h0 ↦ by
    have hval := DFunLike.congr_fun h0 (f 0)
    simp only [C, smul_apply, rankOne_apply, hf00, one_smul, zero_apply, smul_eq_zero] at hval
    rcases hval with hsc | he0
    · norm_num at hsc
    · exact (e.orthonormal.ne_zero 0) he0
  have hnu : IsNonUnitaryNormal T :=
    hT.isNonUnitaryNormal_iff.mpr ⟨hN, by rwa [hpC]⟩
  have hrange_eq : LinearMap.range (polarC T : K →ₗ[ℂ] H) = Submodule.span ℂ {e 0} := by
    rw [hpC]; refine le_antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      change C w ∈ Submodule.span ℂ {e 0}
      simp only [C, smul_apply, rankOne_apply]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨((4 / 3 : ℝ) : ℂ) • f 0, ?_⟩
      change C (((4 / 3 : ℝ) : ℂ) • f 0) = e 0
      simp only [C, smul_apply, rankOne_apply, inner_smul_right, hf00, mul_one, smul_smul]
      rw [show ((3 / 4 : ℝ) : ℂ) * ((4 / 3 : ℝ) : ℂ) = 1 by push_cast; norm_num, one_smul]
  have hk1 : Module.finrank ℂ (LinearMap.range (polarC T : K →ₗ[ℂ] H)) = 1 := by
    rw [hrange_eq, finrank_span_singleton (e.orthonormal.ne_zero 0)]
  have hy_ne : ∀ m : Fin 2, y m ≠ 0 := fun m ↦ by
    fin_cases m <;> [exact e.orthonormal.ne_zero 0; exact e.orthonormal.ne_zero 1]
  have hCady1 : (C†) (e 1) = 0 := by
    have hCadj : C† = ((3 / 4 : ℝ) : ℂ) • rankOne ℂ (f 0) (e 0) := by
      simp only [C, map_smulₛₗ, Complex.conj_ofReal, adjoint_rankOne]
    rw [hCadj, smul_apply, rankOne_apply, he01, zero_smul, smul_zero]
  have hBe1 : B (e 1) = e 1 := by
    simp only [B, add_apply, one_apply_eq_self, smul_apply, rankOne_apply, he01, zero_smul,
      smul_zero, add_zero]
  have hCf1 : C (f 1) = 0 := by
    simp only [C, smul_apply, rankOne_apply, hf01, zero_smul, smul_zero]
  have hEf1 : E (f 1) = f 1 := by
    simp only [E, add_apply, one_apply_eq_self, smul_apply, rankOne_apply, hf01, zero_smul,
      smul_zero, add_zero]
  have hfam : IsGenericFixedPointFamily T f y := by
    rw [isGenericFixedPointFamily_iff]
    refine ⟨le_rfl, hy_ne, fun θ r ↦ ?_⟩
    fin_cases r <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · have h0 := genericFixedPointMap_apply_castLE (le_rfl : 2 ≤ 2) f y θ 0
      change genericFixedPointMap f y θ (f 0) = _ at h0
      rw [h0]
      cases θ 0
      · refine ⟨(1 / 2 : ℂ), ?_⟩
        apply WithLp.ofLp_injective 2; apply Prod.ext <;>
          simp only [T, blockOp_apply, B, E, C, y, Matrix.cons_val_zero, map_smulₛₗ,
            Complex.conj_ofReal, adjoint_rankOne, Bool.false_eq_true, ↓reduceIte, neg_smul,
            one_smul, map_neg, add_apply, one_apply_eq_self, smul_apply, rankOne_apply, he00,
            hf00, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp, WithLp.ofLp_smul,
            Prod.smul_fst, Prod.smul_snd]
        · have hsc : -((1 : ℂ) + ((1 / 4 : ℝ) : ℂ)) + ((3 / 4 : ℝ) : ℂ) = -(1 / 2 : ℂ) := by
            push_cast; norm_num
          calc _ = (-((1 : ℂ) + ((1 / 4 : ℝ) : ℂ)) + ((3 / 4 : ℝ) : ℂ)) • e 0 := by module
            _ = (-(1 / 2 : ℂ)) • e 0 := by rw [hsc]
            _ = (1 / 2 : ℂ) • -e 0 := by module
        · have hsc : -((3 / 4 : ℝ) : ℂ) + (1 + ((1 / 4 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
            push_cast; norm_num
          calc _ = (-((3 / 4 : ℝ) : ℂ) + (1 + ((1 / 4 : ℝ) : ℂ))) • f 0 := by module
            _ = (1 / 2 : ℂ) • f 0 := by rw [hsc]
      · refine ⟨(2 : ℂ), ?_⟩
        apply WithLp.ofLp_injective 2; apply Prod.ext <;>
          simp only [T, blockOp_apply, B, E, C, y, Matrix.cons_val_zero, map_smulₛₗ,
            Complex.conj_ofReal, adjoint_rankOne, ↓reduceIte, one_smul, add_apply,
            one_apply_eq_self, smul_apply, rankOne_apply, he00, hf00, WithLp.toLp_fst,
            WithLp.toLp_snd, WithLp.ofLp_toLp, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd]
        · have hsc : (1 : ℂ) + ((1 / 4 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ) = 2 := by
            push_cast; norm_num
          calc _ = ((1 : ℂ) + ((1 / 4 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ)) • e 0 := by module
            _ = (2 : ℂ) • e 0 := by rw [hsc]
        · have hsc : ((3 / 4 : ℝ) : ℂ) + (1 + ((1 / 4 : ℝ) : ℂ)) = 2 := by
            push_cast; norm_num
          calc _ = (((3 / 4 : ℝ) : ℂ) + (1 + ((1 / 4 : ℝ) : ℂ))) • f 0 := by module
            _ = (2 : ℂ) • f 0 := by rw [hsc]
    · have h1 := genericFixedPointMap_apply_castLE (le_rfl : 2 ≤ 2) f y θ 1
      change genericFixedPointMap f y θ (f 1) = _ at h1
      rw [h1]
      refine ⟨1, ?_⟩
      cases θ 1
      · apply WithLp.ofLp_injective 2; apply Prod.ext <;>
          simp [T, y, hBe1, hCf1, hCady1, hEf1]
      · apply WithLp.ofLp_injective 2; apply Prod.ext <;>
          simp [T, y, hBe1, hCf1, hCady1, hEf1]
  have hy1_not : y 1 ∉ LinearMap.range (polarC T : K →ₗ[ℂ] H) := by
    rw [hrange_eq, Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    have hc0 : c = 0 := by
      have hi := congrArg (fun v : H ↦ ⟪e 0, v⟫_ℂ) hc
      simp only [y, Matrix.cons_val_one, Matrix.cons_val_zero, inner_smul_right, he00, mul_one,
        he01] at hi
      exact hi
    rw [hc0, zero_smul] at hc
    exact e.orthonormal.ne_zero 1 hc.symm
  have hnot_sep : ¬ HasDistinctGenericEigenvalues (le_rfl : 2 ≤ 2) T f y := by
    intro hsep
    have he1p : T (WithLp.toLp 2 (y 1, f (Fin.castLE le_rfl 1))) =
        (1 : ℂ) • WithLp.toLp 2 (y 1, f (Fin.castLE le_rfl 1)) := by
      apply WithLp.ofLp_injective 2; apply Prod.ext <;>
        simp [T, y, hBe1, hCf1, hCady1, hEf1]
    have he1m : T (WithLp.toLp 2 (-y 1, f (Fin.castLE le_rfl 1))) =
        (1 : ℂ) • WithLp.toLp 2 (-y 1, f (Fin.castLE le_rfl 1)) := by
      apply WithLp.ofLp_injective 2; apply Prod.ext <;>
        simp [T, y, hBe1, hCf1, hCady1, hEf1]
    exact (hasDistinctGenericEigenvalues_iff le_rfl).mp hsep 1 1 1 he1p he1m rfl
  exact ⟨hasDifferentHilbertDim_euclidean_iff.mpr (by decide), hT, hnu, hk1, hfam,
    ncard_range_genericFixedPointMap le_rfl f hy_ne, hy1_not, hnot_sep⟩

/-- **Counterexample 3 (non-uniqueness across eigenbases when $k \ge 2$ in Theorems `\label{g}`
and `\label{y}`)**:
For $H = \mathbb{C}^3$ and $K = \mathbb{C}^2$ (`HasDifferentHilbertDim`), a non-unitary normal
$T \in \mathcal{G}$ with $k = 2$ and degenerate active eigenvalue has infinitely many distinct
separated generic fixed points on `operatorUnitSphere` obtained by rotating the eigenbasis of
$V|_{K_1}$ and $U|_{M_1}$. -/
theorem fixedPoints_infinite_generic_counterexample :
    let H := EuclideanSpace ℂ (Fin 3)
    let K := EuclideanSpace ℂ (Fin 2)
    let e := EuclideanSpace.basisFun (Fin 3) ℂ
    let f := EuclideanSpace.basisFun (Fin 2) ℂ
    let B : L[H, H] := (1 : L[H, H]) +
      ((1 / 4 : ℝ) : ℂ) • (rankOne ℂ (e 0) (e 0) + rankOne ℂ (e 1) (e 1))
    let E : L[K, K] := ((5 / 4 : ℝ) : ℂ) • (1 : L[K, K])
    let C : L[K, H] := ((3 / 4 : ℝ) : ℂ) • (rankOne ℂ (e 0) (f 0) + rankOne ℂ (e 1) (f 1))
    let T : End₂[H, K] := blockOp B C (C†) E
    HasDifferentHilbertDim H K ∧ IsPseudoUnitary T ∧ IsNonUnitaryNormal T ∧
      Module.finrank ℂ (LinearMap.range (polarC T : K →ₗ[ℂ] H)) = 2 ∧
      Set.Infinite {F : L[K, H] | IsGenericFixedPoint T F ∧ F ∈ operatorUnitSphere H K} := by
  change
    let B : L[ce3H, ce3H] := (1 : L[ce3H, ce3H]) +
      ((1 / 4 : ℝ) : ℂ) • (rankOne ℂ (ce3_e 0) (ce3_e 0) + rankOne ℂ (ce3_e 1) (ce3_e 1))
    let E : L[ce3K, ce3K] := ((5 / 4 : ℝ) : ℂ) • (1 : L[ce3K, ce3K])
    let C : L[ce3K, ce3H] := ((3 / 4 : ℝ) : ℂ) •
      (rankOne ℂ (ce3_e 0) (ce3_f 0) + rankOne ℂ (ce3_e 1) (ce3_f 1))
    let T : End₂[ce3H, ce3K] := blockOp B C (C†) E
    HasDifferentHilbertDim ce3H ce3K ∧ IsPseudoUnitary T ∧ IsNonUnitaryNormal T ∧
      Module.finrank ℂ (LinearMap.range (polarC T : ce3K →ₗ[ℂ] ce3H)) = 2 ∧
      Set.Infinite
        {F : L[ce3K, ce3H] | IsGenericFixedPoint T F ∧ F ∈ operatorUnitSphere ce3H ce3K}
  intro B E C T
  have he0n : ‖ce3_e 0‖ = 1 := ce3_e.orthonormal.1 0
  have he1n : ‖ce3_e 1‖ = 1 := ce3_e.orthonormal.1 1
  have he00 : ⟪ce3_e 0, ce3_e 0⟫_ℂ = 1 := ce3_e.inner_eq_one 0
  have he11 : ⟪ce3_e 1, ce3_e 1⟫_ℂ = 1 := ce3_e.inner_eq_one 1
  have he01 : ⟪ce3_e 0, ce3_e 1⟫_ℂ = 0 := ce3_e.inner_eq_zero (by decide)
  have he10 : ⟪ce3_e 1, ce3_e 0⟫_ℂ = 0 := ce3_e.inner_eq_zero (by decide)
  have hf00 : ⟪ce3_f 0, ce3_f 0⟫_ℂ = 1 := ce3_f.inner_eq_one 0
  have hf11 : ⟪ce3_f 1, ce3_f 1⟫_ℂ = 1 := ce3_f.inner_eq_one 1
  have hf01 : ⟪ce3_f 0, ce3_f 1⟫_ℂ = 0 := ce3_f.inner_eq_zero (by decide)
  have hf10 : ⟪ce3_f 1, ce3_f 0⟫_ℂ = 0 := ce3_f.inner_eq_zero (by decide)
  let PH : L[ce3H, ce3H] := rankOne ℂ (ce3_e 0) (ce3_e 0) + rankOne ℂ (ce3_e 1) (ce3_e 1)
  have hPH_sa : PH† = PH := by simp [PH]
  have hPH_idem : PH ∘L PH = PH := by
    simp only [PH, add_comp, comp_add, rankOne_comp_rankOne_eq, he00, he11, he01, he10,
      one_smul, zero_smul, add_zero, zero_add]
  have ⟨hBpos, hBu⟩ := isPositive_and_isUnit_one_add_proj hPH_sa hPH_idem
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hEpos : E.IsPositive := by
    refine ContinuousLinearMap.isPositive_def'.mpr
      ⟨ContinuousLinearMap.isSelfAdjoint_iff'.mpr (by
        dsimp only [E]; rw [map_smulₛₗ, Complex.conj_ofReal, adjoint_one]), fun x ↦ ?_⟩
    rw [reApplyInnerSelf_apply, smul_apply, one_apply_eq_self, inner_smul_left,
      Complex.conj_ofReal, RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    positivity
  have hEu : IsUnit E := by
    let Einv : L[ce3K, ce3K] := ((4 / 5 : ℝ) : ℂ) • (1 : L[ce3K, ce3K])
    have hL : E ∘L Einv = 1 := by
      simp only [E, Einv, smul_comp, comp_smul, one_comp_eq, smul_smul]
      rw [show ((4 / 5 : ℝ) : ℂ) * ((5 / 4 : ℝ) : ℂ) = 1 by push_cast; norm_num, one_smul]
    have hR : Einv ∘L E = 1 := by
      simp only [E, Einv, smul_comp, comp_smul, one_comp_eq, smul_smul]
      rw [show ((5 / 4 : ℝ) : ℂ) * ((4 / 5 : ℝ) : ℂ) = 1 by push_cast; norm_num, one_smul]
    exact ⟨⟨E, Einv, hL, hR⟩, rfl⟩
  have hBsa : B† = B := hBpos.isSelfAdjoint.adjoint_eq
  have hEsa : E† = E := hEpos.isSelfAdjoint.adjoint_eq
  have hCCadj : C ∘L C† = ((9 / 16 : ℝ) : ℂ) • PH := by
    simp only [C, PH, map_add, map_smulₛₗ, Complex.conj_ofReal, adjoint_rankOne, smul_comp,
      comp_smul, add_comp, comp_add, rankOne_comp_rankOne_eq, hf00, hf11, hf01, hf10,
      one_smul, zero_smul, add_zero, zero_add]
    rw [← smul_add, smul_smul,
      show ((3 / 4 : ℝ) : ℂ) * ((3 / 4 : ℝ) : ℂ) = ((9 / 16 : ℝ) : ℂ) by push_cast; norm_num]
  have hCadjC : C† ∘L C = ((9 / 16 : ℝ) : ℂ) • (1 : L[ce3K, ce3K]) := by
    simp only [C, map_add, map_smulₛₗ, Complex.conj_ofReal, adjoint_rankOne, smul_comp,
      comp_smul, add_comp, comp_add, rankOne_comp_rankOne_eq, he00, he11, he01, he10,
      one_smul, zero_smul, add_zero, zero_add]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hx : x = ⟪ce3_f 0, x⟫_ℂ • ce3_f 0 + ⟪ce3_f 1, x⟫_ℂ • ce3_f 1 := by
      simpa [Fin.sum_univ_two, ce3_f.repr_apply_apply] using (ce3_f.sum_repr x).symm
    simp only [smul_apply, add_apply, rankOne_apply, one_apply_eq_self, smul_add]
    have hsc : ((3 / 4 : ℝ) : ℂ) * ((3 / 4 : ℝ) : ℂ) = ((9 / 16 : ℝ) : ℂ) := by
      push_cast; norm_num
    calc _ = (((3 / 4 : ℝ) : ℂ) * ((3 / 4 : ℝ) : ℂ)) •
            (⟪ce3_f 0, x⟫_ℂ • ce3_f 0 + ⟪ce3_f 1, x⟫_ℂ • ce3_f 1) := by module
      _ = ((9 / 16 : ℝ) : ℂ) • x := by rw [hsc, ← hx]
  have hBB_sub : B ∘L B - C ∘L C† = 1 := by
    have hB_def : B = (1 : L[ce3H, ce3H]) + ((1 / 4 : ℝ) : ℂ) • PH := rfl
    rw [hB_def]
    simp only [add_comp, comp_add, one_comp_eq, comp_one_eq, smul_comp, comp_smul,
      hPH_idem, hCCadj]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [sub_apply, add_apply, one_apply_eq_self, smul_apply]
    have hsc : ((1 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * ((1 / 4 : ℝ) : ℂ) -
        ((9 / 16 : ℝ) : ℂ) = 0 := by push_cast; norm_num
    calc _ = x + (((1 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) +
            ((1 / 4 : ℝ) : ℂ) * ((1 / 4 : ℝ) : ℂ) - ((9 / 16 : ℝ) : ℂ)) • PH x := by module
      _ = x := by rw [hsc, zero_smul, add_zero]
  have hEE_sub : E ∘L E - C† ∘L C = 1 := by
    simp only [E, smul_comp, comp_smul, one_comp_eq, smul_smul, hCadjC]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [sub_apply, smul_apply, one_apply_eq_self]
    rw [← sub_smul]
    have hsc : ((5 / 4 : ℝ) : ℂ) * ((5 / 4 : ℝ) : ℂ) - ((9 / 16 : ℝ) : ℂ) = 1 := by
      push_cast; norm_num
    rw [hsc, one_smul]
  have hCE : C† ∘L B = E ∘L C† := by
    simp only [B, E, C, map_add, map_smulₛₗ, Complex.conj_ofReal, adjoint_rankOne,
      add_comp, comp_add, one_comp_eq, comp_one_eq, smul_comp, comp_smul,
      rankOne_comp_rankOne_eq, he00, he11, he01, he10, one_smul, zero_smul, add_zero, zero_add]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [smul_apply, add_apply, rankOne_apply]
    have hsc : ((3 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * ((3 / 4 : ℝ) : ℂ) =
        ((5 / 4 : ℝ) : ℂ) * ((3 / 4 : ℝ) : ℂ) := by push_cast; norm_num
    calc _ = (((3 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * ((3 / 4 : ℝ) : ℂ)) •
            (⟪ce3_e 0, x⟫_ℂ • ce3_f 0 + ⟪ce3_e 1, x⟫_ℂ • ce3_f 1) := by
          simp only [smul_add, smul_smul]; module
      _ = ((5 / 4 : ℝ) : ℂ) • ((3 / 4 : ℝ) : ℂ) •
            (⟪ce3_e 0, x⟫_ℂ • ce3_f 0 + ⟪ce3_e 1, x⟫_ℂ • ce3_f 1) := by
          rw [hsc, smul_smul]
      _ = _ := by
          simp only [smul_add, smul_smul]
          module
  have hT : IsPseudoUnitary T := by
    rw [isPseudoUnitary_iff_block_relations]
    simp only [T, blockEntry11_blockOp, blockEntry12_blockOp, blockEntry21_blockOp,
      blockEntry22_blockOp, adjoint_adjoint, hBsa, hEsa]
    refine ⟨hBB_sub, hEE_sub, ?_, hBB_sub, hEE_sub, ?_⟩
    · rw [hCE, sub_self]
    · rw [← hCE, sub_self]
  have hT_eq : T = blockOp (B ∘L 1) (C ∘L 1) (C† ∘L 1) (E ∘L 1) := by
    simp only [T, comp_one_eq]
  obtain ⟨_, _, _, _, hpC⟩ := polar_unique hBpos hBu hEpos hEu (one_mem _) (one_mem _) hT_eq
  have hT_sa : IsSelfAdjoint T := by
    dsimp only [T]
    rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_blockOp, hBsa, hEsa, adjoint_adjoint]
  have hN : IsStarNormal T := hT_sa.isStarNormal
  have hC_ne : C ≠ 0 := fun h0 ↦ by
    have hval := DFunLike.congr_fun h0 (ce3_f 0)
    simp only [C, smul_apply, add_apply, rankOne_apply, hf00, hf10, one_smul, zero_smul,
      add_zero, zero_apply, smul_eq_zero] at hval
    rcases hval with hsc | he0
    · norm_num at hsc
    · exact (ce3_e.orthonormal.ne_zero 0) he0
  have hnu : IsNonUnitaryNormal T := hT.isNonUnitaryNormal_iff.mpr ⟨hN, by rwa [hpC]⟩
  have hrange_eq : LinearMap.range (polarC T : ce3K →ₗ[ℂ] ce3H) =
      Submodule.span ℂ (Set.range ![ce3_e 0, ce3_e 1]) := by
    rw [hpC]; refine le_antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      change C w ∈ Submodule.span ℂ (Set.range ![ce3_e 0, ce3_e 1])
      simp only [C, smul_apply, add_apply, rankOne_apply]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · refine ⟨((4 / 3 : ℝ) : ℂ) • ce3_f 0, ?_⟩
        change C (((4 / 3 : ℝ) : ℂ) • ce3_f 0) = ![ce3_e 0, ce3_e 1] 0
        simp only [C, smul_apply, add_apply, rankOne_apply, inner_smul_right, hf00, hf10,
          mul_one, mul_zero, zero_smul, add_zero, smul_smul, Matrix.cons_val_zero]
        rw [show ((3 / 4 : ℝ) : ℂ) * ((4 / 3 : ℝ) : ℂ) = 1 by push_cast; norm_num, one_smul]
      · refine ⟨((4 / 3 : ℝ) : ℂ) • ce3_f 1, ?_⟩
        change C (((4 / 3 : ℝ) : ℂ) • ce3_f 1) = ![ce3_e 0, ce3_e 1] 1
        simp only [C, smul_apply, add_apply, rankOne_apply, inner_smul_right, hf01, hf11,
          mul_zero, mul_one, zero_smul, zero_add, smul_smul, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        rw [show ((3 / 4 : ℝ) : ℂ) * ((4 / 3 : ℝ) : ℂ) = 1 by push_cast; norm_num, one_smul]
  have hk2 : Module.finrank ℂ (LinearMap.range (polarC T : ce3K →ₗ[ℂ] ce3H)) = 2 := by
    have horth_e : Orthonormal ℂ (![ce3_e 0, ce3_e 1] : Fin 2 → ce3H) := by
      rw [orthonormal_iff_ite]; intro i j
      fin_cases i <;> fin_cases j <;> simp [he01, he10]
    rw [hrange_eq, finrank_span_eq_card horth_e.linearIndependent, Fintype.card_fin]
  let θ₀ : Fin 2 → Bool := ![true, false]
  let Ffam : ℕ → L[ce3K, ce3H] := fun m ↦ genericFixedPointMap (ce3_zONB m) (ce3_yvec m) θ₀
  have hT_pm : ∀ (m : ℕ) (r : Fin 2),
      T (WithLp.toLp 2 (ce3_yvec m r, ce3_zvec m r)) =
        (2 : ℂ) • WithLp.toLp 2 (ce3_yvec m r, ce3_zvec m r) ∧
      T (WithLp.toLp 2 (-ce3_yvec m r, ce3_zvec m r)) =
        (1 / 2 : ℂ) • WithLp.toLp 2 (-ce3_yvec m r, ce3_zvec m r) := fun m r ↦ by
    have hBy : B (ce3_yvec m r) = ((5 / 4 : ℝ) : ℂ) • ce3_yvec m r := by
      fin_cases r <;> dsimp only [ce3_yvec]
      · simp only [Fin.zero_eta, B, add_apply, one_apply_eq_self, smul_apply, rankOne_apply]
        simp only [Matrix.cons_val_zero, inner_add_right, inner_smul_right, he00, he11, he01, he10,
          mul_one, mul_zero, add_zero, zero_add, smul_add, smul_smul]
        push_cast; module
      · simp only [Fin.mk_one, B, add_apply, one_apply_eq_self, smul_apply, rankOne_apply]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, inner_add_right, inner_smul_right,
          he00, he11, he01, he10, mul_one, mul_zero, add_zero, zero_add, smul_add, smul_smul]
        push_cast; module
    have hCz : C (ce3_zvec m r) = ((3 / 4 : ℝ) : ℂ) • ce3_yvec m r := by
      fin_cases r <;> dsimp only [ce3_zvec, ce3_yvec]
      · simp only [Fin.zero_eta, C, smul_apply, add_apply, rankOne_apply]
        simp only [Matrix.cons_val_zero, inner_add_right, inner_smul_right, hf00, hf11, hf01, hf10,
          mul_one, mul_zero, add_zero, zero_add, smul_add, smul_smul]
      · simp only [Fin.mk_one, C, smul_apply, add_apply, rankOne_apply]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, inner_add_right, inner_smul_right,
          hf00, hf11, hf01, hf10, mul_one, mul_zero, add_zero, zero_add, smul_add, smul_smul]
    have hCady : (C†) (ce3_yvec m r) = ((3 / 4 : ℝ) : ℂ) • ce3_zvec m r := by
      fin_cases r <;> dsimp only [ce3_zvec, ce3_yvec]
      · simp only [Fin.zero_eta, C, map_add, map_smulₛₗ, Complex.conj_ofReal, adjoint_rankOne,
          smul_apply, add_apply, rankOne_apply]
        simp only [Matrix.cons_val_zero, inner_add_right, inner_smul_right, he00, he11, he01, he10,
          mul_one, mul_zero, add_zero, zero_add, smul_add, smul_smul]
      · simp only [Fin.mk_one, C, map_add, map_smulₛₗ, Complex.conj_ofReal, adjoint_rankOne,
          smul_apply, add_apply, rankOne_apply]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, inner_add_right, inner_smul_right,
          he00, he11, he01, he10, mul_one, mul_zero, add_zero, zero_add, smul_add, smul_smul]
    have hEz : E (ce3_zvec m r) = ((5 / 4 : ℝ) : ℂ) • ce3_zvec m r := by
      simp only [E, smul_apply, one_apply_eq_self]
    have hsc_p : ((5 / 4 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ) = 2 := by push_cast; norm_num
    have hsc_m1 : -((5 / 4 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ) = -(1 / 2 : ℂ) := by push_cast; norm_num
    have hsc_m2 : -((3 / 4 : ℝ) : ℂ) + ((5 / 4 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; norm_num
    constructor
    · apply WithLp.ofLp_injective 2; apply Prod.ext
      · simp only [T, blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp,
          WithLp.ofLp_smul, Prod.smul_fst, hBy, hCz]
        rw [← add_smul, hsc_p]
      · simp only [T, blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp,
          WithLp.ofLp_smul, Prod.smul_snd, hCady, hEz]
        rw [← add_smul, add_comm ((3 / 4 : ℝ) : ℂ), hsc_p]
    · apply WithLp.ofLp_injective 2; apply Prod.ext
      · simp only [T, blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp,
          WithLp.ofLp_smul, Prod.smul_fst, map_neg, hBy, hCz, smul_neg]
        calc -(((5 / 4 : ℝ) : ℂ) • ce3_yvec m r) + ((3 / 4 : ℝ) : ℂ) • ce3_yvec m r
            = (-((5 / 4 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ)) • ce3_yvec m r := by module
          _ = -((1 / 2 : ℂ) • ce3_yvec m r) := by rw [hsc_m1, neg_smul]
      · simp only [T, blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp,
          WithLp.ofLp_smul, Prod.smul_snd, map_neg, hCady, hEz]
        calc -(((3 / 4 : ℝ) : ℂ) • ce3_zvec m r) + ((5 / 4 : ℝ) : ℂ) • ce3_zvec m r
            = (-((3 / 4 : ℝ) : ℂ) + ((5 / 4 : ℝ) : ℂ)) • ce3_zvec m r := by module
          _ = (1 / 2 : ℂ) • ce3_zvec m r := by rw [hsc_m2]
  have hfam_sub : ∀ m : ℕ, Ffam m ∈
      {F : L[ce3K, ce3H] | IsGenericFixedPoint T F ∧ F ∈ operatorUnitSphere ce3H ce3K} := fun m ↦ by
    have hfam : IsGenericFixedPointFamily T (ce3_zONB m) (ce3_yvec m) := by
      rw [isGenericFixedPointFamily_iff]
      refine ⟨le_rfl, ce3_yvec_ne_zero m, fun θ r ↦ ?_⟩
      have hFr := genericFixedPointMap_apply_castLE (le_rfl : 2 ≤ 2) (ce3_zONB m) (ce3_yvec m) θ r
      change genericFixedPointMap (ce3_zONB m) (ce3_yvec m) θ (ce3_zONB m r) = _ at hFr
      rw [hFr, ce3_zONB_apply m r]
      cases θ r
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul]
        exact ⟨_, (hT_pm m r).2⟩
      · simp only [↓reduceIte, one_smul]
        exact ⟨_, (hT_pm m r).1⟩
    have hsep : HasDistinctGenericEigenvalues (le_rfl : 2 ≤ 2) T (ce3_zONB m) (ce3_yvec m) := by
      rw [hasDistinctGenericEigenvalues_iff]
      intro r lam1 lam2 h1 h2
      change T (WithLp.toLp 2 (ce3_yvec m r, ce3_zONB m (Fin.castLE le_rfl r))) = _ at h1
      change T (WithLp.toLp 2 (-ce3_yvec m r, ce3_zONB m (Fin.castLE le_rfl r))) = _ at h2
      simp only [Fin.castLE_rfl, ce3_zONB_apply] at h1 h2
      have hne1 : WithLp.toLp 2 (ce3_yvec m r, ce3_zvec m r) ≠ 0 := fun h0 ↦
        ce3_yvec_ne_zero m r (congrArg (fun v : Lp₂[ce3H, ce3K] ↦ v.ofLp.1) h0)
      have hne2 : WithLp.toLp 2 (-ce3_yvec m r, ce3_zvec m r) ≠ 0 := fun h0 ↦
        neg_ne_zero.mpr (ce3_yvec_ne_zero m r)
          (congrArg (fun v : Lp₂[ce3H, ce3K] ↦ v.ofLp.1) h0)
      have hl1 : lam1 = 2 := smul_left_injective ℂ hne1 (h1.symm.trans (hT_pm m r).1)
      have hl2 : lam2 = 1 / 2 := smul_left_injective ℂ hne2 (h2.symm.trans (hT_pm m r).2)
      rw [hl1, hl2]; norm_num
    refine ⟨isGenericFixedPoint_iff.mpr ⟨2, ce3_zONB m, ce3_yvec m, θ₀, hfam, rfl⟩,
      hT.norm_genericFixedPointMap_eq_one_of_distinct (by decide : 0 < 2) hfam hsep θ₀⟩
  have hval : ∀ m : ℕ, (⟪ce3_e 0, Ffam m (ce3_f 0)⟫_ℂ).re = ce3_cR m ^ 2 - ce3_sR m ^ 2 :=
    fun m ↦ by
    have hf0_eq : ce3_f 0 = (ce3_cR m : ℂ) • ce3_zONB m 0 + (-ce3_sR m : ℂ) • ce3_zONB m 1 := by
      rw [ce3_zONB_apply m 0, ce3_zONB_apply m 1]
      have hcsC : (ce3_cR m : ℂ) * ce3_cR m + (ce3_sR m : ℂ) * ce3_sR m = 1 := by
        exact_mod_cast (by simpa [sq] using ce3_cs_sq m)
      simp only [ce3_zvec, Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_smul]
      symm
      calc _ = ((ce3_cR m : ℂ) * (ce3_cR m : ℂ) + (ce3_sR m : ℂ) * (ce3_sR m : ℂ)) • ce3_f 0 +
            ((ce3_cR m : ℂ) * (ce3_sR m : ℂ) - (ce3_sR m : ℂ) * (ce3_cR m : ℂ)) • ce3_f 1 := by
            module
        _ = ce3_f 0 := by
            rw [hcsC, one_smul, mul_comm (ce3_cR m : ℂ), sub_self, zero_smul, add_zero]
    have hF0 : Ffam m (ce3_zONB m 0) = ce3_yvec m 0 := by
      have h := genericFixedPointMap_apply_castLE (le_rfl : 2 ≤ 2) (ce3_zONB m) (ce3_yvec m) θ₀ 0
      simpa [θ₀] using h
    have hF1 : Ffam m (ce3_zONB m 1) = -ce3_yvec m 1 := by
      have h := genericFixedPointMap_apply_castLE (le_rfl : 2 ≤ 2) (ce3_zONB m) (ce3_yvec m) θ₀ 1
      simpa [θ₀] using h
    have hFf0 : Ffam m (ce3_f 0) =
        ((ce3_cR m ^ 2 - ce3_sR m ^ 2 : ℝ) : ℂ) • ce3_e 0 +
          ((2 * ce3_cR m * ce3_sR m : ℝ) : ℂ) • ce3_e 1 := by
      rw [hf0_eq, map_add, map_smul, map_smul, hF0, hF1]
      simp only [ce3_yvec, Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_neg,
        smul_smul, neg_smul]
      push_cast; module
    rw [hFf0, inner_add_right, inner_smul_right, inner_smul_right, he00, he01, mul_one, mul_zero,
      add_zero, Complex.ofReal_re]
  have hinj : Function.Injective Ffam := fun m₁ m₂ heq ↦ ce3_strictMono.injective (by
    have h := congrArg (fun F : L[ce3K, ce3H] ↦ (⟪ce3_e 0, F (ce3_f 0)⟫_ℂ).re) heq
    rwa [hval m₁, hval m₂] at h)
  exact ⟨hasDifferentHilbertDim_euclidean_iff.mpr (by decide), hT, hnu, hk2,
    (Set.infinite_range_of_injective hinj).mono (Set.range_subset_iff.mpr hfam_sub)⟩

end Counterexamples

end

end Papers.arxiv_2210_16759
