module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, J. R. Partington,
   "Boundedness and compactness of weighted composition operators and monomial operators",
   arXiv:2212.02172, https://arxiv.org/abs/2212.02172, DOI:
   https://doi.org/10.1007/s00013-023-01909-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02172.AffineIndex

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2–3 Source Discrepancy Disproofs

Formalizes the four remaining compiled-TeX discrepancies in Chalendar and Partington
(`arXiv:2212.02172v1`), supplementing the two $\beta \le 0$ counterexamples in `AffineIndex.lean`:
1. `main.tex:172, 183` (`eq:phih`): missing conjugation on $p_n$ in $(T_0^* G)(n + 1/2)$ and
   $\varphi(n + 1/2)$, and non-uniqueness of $\varphi$ when $c_n \equiv 0$.
2. `main.tex:188`: $\varphi(s) = a s + b$ fails interpolation for $a \ne 1$ (unlike
   $\varphi_{a, b}(s) = a s + b + (1 - a)/2$).
3. `main.tex:399`: the Hardy operator $x^n \mapsto (n + 1)^{-1} x^n$ has $(a, b) = (1, 0)$
   ($a \ne 0$, $\beta = 0$), refuting `"since a = 0"`.
4. `main.tex:426`: literal $f(t) = (\sqrt{t}\,\log t)^{-1}$ fails $L^2(0, 1)$ near $t = 1^-$.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02172

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace

/-! ### 1. Missing Conjugation and `c_n ≠ 0` Condition (`main.tex:172, 183`) -/

private lemma one_mem_rhp : (1 : ℂ) ∈ openRightHalfPlane :=
  mem_openRightHalfPlane_iff.mpr (by norm_num)

private lemma two_mem_rhp : (2 : ℂ) ∈ openRightHalfPlane :=
  mem_openRightHalfPlane_iff.mpr (by norm_num)

private lemma nat_add_half_mem_rhp (n : ℕ) : ((n : ℂ) + 1 / 2) ∈ openRightHalfPlane :=
  mem_openRightHalfPlane_iff.mpr (by
    simp only [add_re, natCast_re, one_div, inv_re, re_ofNat, normSq_ofNat]; positivity)

/-- Bounded rank-one monomial operator $T f = \langle U^{-1} k_1, f \rangle\, x^i$ on
$L^2(0, 1)$, satisfying $T(x^n) = (n + 3/2)^{-1} x^i$. -/
def rankOneImaginaryOp : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure :=
  (innerSL ℂ (unitIntervalToHardyEquiv.symm (HalfPlaneH2Space.reproducingKernel 1))).smulRight
    (monomialLp Complex.I (by simp; norm_num))

/-- Definitional formula for `rankOneImaginaryOp`. -/
theorem rankOneImaginaryOp_def :
    rankOneImaginaryOp =
      (innerSL ℂ (unitIntervalToHardyEquiv.symm (HalfPlaneH2Space.reproducingKernel 1))).smulRight
        (monomialLp Complex.I (by simp; norm_num)) := by rfl

/-- Evaluation formula for `rankOneImaginaryOp`. -/
@[simp]
theorem rankOneImaginaryOp_apply (f : Lp ℂ 2 unitIntervalMeasure) :
    rankOneImaginaryOp f =
      ⟪unitIntervalToHardyEquiv.symm (HalfPlaneH2Space.reproducingKernel 1), f⟫_ℂ •
        monomialLp Complex.I (by simp; norm_num) := by rfl

/-- `rankOneImaginaryOp` is a bounded monomial operator with $c_n = (n + 3/2)^{-1}$ and
$p_n = i$. -/
theorem isMonomialOperator_rankOneImaginaryOp :
    IsMonomialOperator rankOneImaginaryOp (fun n : ℕ ↦ ((n : ℂ) + 3 / 2)⁻¹)
      (fun _ : ℕ ↦ Complex.I) (fun _ ↦ by simp; norm_num) := by
  rw [isMonomialOperator_iff]; intro n; rw [rankOneImaginaryOp_apply]; congr 1
  rw [← unitIntervalToHardyEquiv.inner_map_map, unitIntervalToHardyEquiv.apply_symm_apply,
    unitIntervalToHardyEquiv_natMonomialLp,
    HalfPlaneH2Space.inner_reproducingKernel_left one_mem_rhp,
    HalfPlaneH2Space.reproducingKernel_eval (nat_add_half_mem_rhp n) one_mem_rhp]
  congr 1
  simp only [star_add, star_natCast, star_div₀, star_one, show star (2 : ℂ) = 2 by norm_num]; ring

/-- True adjoint evaluation formula for `rankOneImaginaryOp`:
$(T_0^* G)(n + 1/2) = \overline{c_n}\, G(-i + 1/2)$. -/
theorem hardyConj_adjoint_eval_rankOneImaginaryOp (G : HalfPlaneH2Space) (n : ℕ) :
    HalfPlaneH2Space.eval ((hardyConj rankOneImaginaryOp).adjoint G) ((n : ℂ) + 1 / 2) =
      star (((n : ℂ) + 3 / 2)⁻¹) * HalfPlaneH2Space.eval G (star Complex.I + 1 / 2) :=
  hardyConj_adjoint_eval_nat_add_half
    (isMonomialOperator_iff.mp isMonomialOperator_rankOneImaginaryOp n) G

/-- Counterexample to the unconjugated adjoint evaluation identity: `rankOneImaginaryOp` has
every $c_n \ne 0$, yet for $G = k_1$ and all $n \in \mathbb{N}$,
$(T_0^* G)(n + 1/2) \ne \overline{c_n}\, G(p_n + 1/2)$. -/
theorem exists_monomialOperator_adjoint_ne_unconjugated :
    ∃ (T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure)
      (c p : ℕ → ℂ) (hp : ∀ n : ℕ, -1 / 2 < (p n).re),
      IsMonomialOperator T c p hp ∧ (∀ n : ℕ, c n ≠ 0) ∧
        ∃ G : HalfPlaneH2Space, ∀ n : ℕ,
          HalfPlaneH2Space.eval ((hardyConj T).adjoint G) ((n : ℂ) + 1 / 2) ≠
            star (c n) * HalfPlaneH2Space.eval G (p n + 1 / 2) := by
  let c : ℕ → ℂ := fun n ↦ ((n : ℂ) + 3 / 2)⁻¹
  have hc_ne : ∀ n : ℕ, c n ≠ 0 := fun n ↦ inv_ne_zero fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [add_re, natCast_re, div_eq_mul_inv, mul_re, re_ofNat, inv_re, normSq_ofNat,
      im_ofNat, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨rankOneImaginaryOp, c, fun _ ↦ Complex.I, (fun _ ↦ by simp; norm_num),
    isMonomialOperator_rankOneImaginaryOp, hc_ne, HalfPlaneH2Space.reproducingKernel 1,
    fun n heq ↦ ?_⟩
  have hstar_I : star Complex.I + 1 / 2 ∈ openRightHalfPlane := by
    rw [mem_openRightHalfPlane_iff]; simp
  have hI : Complex.I + 1 / 2 ∈ openRightHalfPlane := by rw [mem_openRightHalfPlane_iff]; simp
  rw [hardyConj_adjoint_eval_rankOneImaginaryOp,
    HalfPlaneH2Space.reproducingKernel_eval one_mem_rhp hstar_I,
    HalfPlaneH2Space.reproducingKernel_eval one_mem_rhp hI] at heq
  have him := congrArg Complex.im (inv_inj.mp (mul_left_cancel₀ (star_ne_zero.mpr (hc_ne n)) heq))
  simp only [add_im, star_def, conj_im, I_im, one_div, inv_im, im_ofNat, neg_zero, zero_div,
    add_zero, star_one, one_im] at him
  norm_num at him

/-- No weighted composition symbol `(h, φ)` satisfying the unconjugated interpolation
$\varphi(n + 1/2) = i + 1/2$ can represent `(hardyConj rankOneImaginaryOp).adjoint` on
$\mathbb{C}_+$. -/
theorem not_exists_unconjugated_phi_for_rankOne :
    ¬ ∃ h φ : ℂ → ℂ,
      IsHalfPlaneCompositionSymbol φ ∧
        (∀ n : ℕ, φ ((n : ℂ) + 1 / 2) = Complex.I + 1 / 2) ∧
        (∀ F : HalfPlaneH2Space, ∀ s ∈ openRightHalfPlane,
          HalfPlaneH2Space.eval ((hardyConj rankOneImaginaryOp).adjoint F) s =
            h s * HalfPlaneH2Space.eval F (φ s)) := by
  rintro ⟨h, φ, _, hφ_interp, hrep⟩
  have hs0 : (0 : ℂ) + 1 / 2 ∈ openRightHalfPlane := by rw [mem_openRightHalfPlane_iff]; norm_num
  have hstar_I : star Complex.I + 1 / 2 ∈ openRightHalfPlane := by
    rw [mem_openRightHalfPlane_iff]; simp
  have hI : Complex.I + 1 / 2 ∈ openRightHalfPlane := by rw [mem_openRightHalfPlane_iff]; simp
  have hk : ∀ w ∈ openRightHalfPlane,
      (3 / 2 : ℂ)⁻¹ * (star Complex.I + 1 / 2 + star w)⁻¹ =
        h ((0 : ℂ) + 1 / 2) * (Complex.I + 1 / 2 + star w)⁻¹ := fun w hw ↦ by
    have h := hrep (HalfPlaneH2Space.reproducingKernel w) ((0 : ℂ) + 1 / 2) hs0
    rw [show (0 : ℂ) + 1 / 2 = ((0 : ℕ) : ℂ) + 1 / 2 by simp,
      hardyConj_adjoint_eval_rankOneImaginaryOp, hφ_interp 0,
      HalfPlaneH2Space.reproducingKernel_eval hw hstar_I,
      HalfPlaneH2Space.reproducingKernel_eval hw hI,
      show star ((((0 : ℕ) : ℂ) + 3 / 2)⁻¹) = (3 / 2 : ℂ)⁻¹ by
        simp only [Nat.cast_zero, zero_add, star_inv₀, star_div₀,
          show star (3 : ℂ) = 3 by norm_num, show star (2 : ℂ) = 2 by norm_num]] at h
    simpa only [Nat.cast_zero] using h
  have h1 := hk 1 one_mem_rhp; have h2 := hk 2 two_mem_rhp
  have hmul : (star Complex.I + 1 / 2 + star (1 : ℂ))⁻¹ *
      (Complex.I + 1 / 2 + star (2 : ℂ))⁻¹ =
      (star Complex.I + 1 / 2 + star (2 : ℂ))⁻¹ * (Complex.I + 1 / 2 + star (1 : ℂ))⁻¹ := by
    refine mul_left_cancel₀ (by norm_num : (3 / 2 : ℂ)⁻¹ ≠ 0) ?_
    linear_combination (Complex.I + 1 / 2 + star (2 : ℂ))⁻¹ * h1 -
      (Complex.I + 1 / 2 + star (1 : ℂ))⁻¹ * h2
  rw [← mul_inv, ← mul_inv, inv_inj] at hmul
  have him := congrArg Complex.im hmul
  simp only [mul_im, add_im, add_re, star_def, conj_re, conj_im, I_re, I_im, one_div, inv_re,
    inv_im, re_ofNat, im_ofNat, normSq_ofNat, one_re, one_im] at him
  norm_num at him

private lemma isHalfPlaneCompositionSymbol_const {c : ℂ} (hc : c ∈ openRightHalfPlane) :
    IsHalfPlaneCompositionSymbol (fun _ : ℂ ↦ c) :=
  isHalfPlaneCompositionSymbol_iff.mpr ⟨differentiableOn_const c, fun _ _ ↦ hc,
    aestronglyMeasurable_const,
    fun _ _ _ ↦ ⟨id, strictMono_id, Filter.Eventually.of_forall fun _ ↦ tendsto_const_nhds⟩⟩

/-- When $c_n = 0$ identically, `IsMonomialSymbolPair` admits distinct composition symbols
$\varphi_1 \equiv 1$ and $\varphi_2 \equiv 2$ both representing the zero operator, and
$\varphi_1(1/2) = 1 \ne \overline{p_0} + 1/2 = 1/2$ for $p_n \equiv 0$. -/
theorem exists_distinct_symbolPairs_of_coeff_zero :
    ∃ h φ₁ φ₂ : ℂ → ℂ,
      IsMonomialOperator (0 : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ by norm_num) ∧
      IsMonomialSymbolPair (fun _ ↦ 0) (fun _ ↦ 0) h φ₁ ∧
      IsMonomialSymbolPair (fun _ ↦ 0) (fun _ ↦ 0) h φ₂ ∧
      (∀ G : HalfPlaneH2Space, ∀ s ∈ openRightHalfPlane,
        HalfPlaneH2Space.eval ((hardyConj 0).adjoint G) s =
          h s * HalfPlaneH2Space.eval G (φ₁ s) ∧
        HalfPlaneH2Space.eval ((hardyConj 0).adjoint G) s =
          h s * HalfPlaneH2Space.eval G (φ₂ s)) ∧
      φ₁ (1 / 2) ≠ φ₂ (1 / 2) ∧ φ₁ (1 / 2) ≠ star (0 : ℂ) + 1 / 2 := by
  let h : ℂ → ℂ := fun _ ↦ 0; let φ₁ : ℂ → ℂ := fun _ ↦ 1; let φ₂ : ℂ → ℂ := fun _ ↦ 2
  have hT0 : IsMonomialOperator
      (0 : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ by norm_num) := isMonomialOperator_iff.mpr fun _ ↦ by simp
  have hp : ∀ c₀ ∈ openRightHalfPlane, IsMonomialSymbolPair (fun _ ↦ 0) (fun _ ↦ 0) h fun _ ↦ c₀ :=
    fun _ hc₀ ↦ isMonomialSymbolPair_iff.mpr ⟨isInHalfPlaneSmirnov_const 0,
      isHalfPlaneCompositionSymbol_const hc₀, fun _ ↦ by simp [h], fun _ h0 ↦ absurd rfl h0⟩
  exact ⟨h, φ₁, φ₂, hT0, hp 1 one_mem_rhp, hp 2 two_mem_rhp, fun G s hs ↦
    ⟨hardyConj_adjoint_eval_eq_weightedComp hT0 (hp 1 one_mem_rhp) G hs,
      hardyConj_adjoint_eval_eq_weightedComp hT0 (hp 2 two_mem_rhp) G hs⟩,
    by norm_num [φ₁, φ₂], by norm_num [φ₁]⟩

/-! ### 2. Affine-Index Symbol Shift $\beta = b + (1 - a)/2$ (`main.tex:188`) -/

/-- Whenever $a \ne 1$, the literal formula $\varphi(s) = a s + b$ fails the interpolation
condition $\varphi(n + 1/2) = a n + b + 1/2$ for every $n \in \mathbb{N}$, whereas
`affineMonomialSymbolPhi a b` satisfies it. -/
theorem not_affine_literal_symbol_interpolation {a b : ℝ} (ha : a ≠ 1) (n : ℕ) :
    (fun s : ℂ ↦ (a : ℂ) * s + (b : ℂ)) ((n : ℂ) + 1 / 2) ≠
      ((a * (n : ℝ) + b : ℝ) : ℂ) + 1 / 2 ∧
      affineMonomialSymbolPhi a b ((n : ℂ) + 1 / 2) =
        ((a * (n : ℝ) + b : ℝ) : ℂ) + 1 / 2 := by
  refine ⟨fun h ↦ ha ?_, affineMonomialSymbolPhi_nat_add_half a b n⟩
  have hre := congrArg Complex.re h
  simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, natCast_re, one_div,
    inv_re, re_ofNat, normSq_ofNat] at hre
  linarith

/-- Concrete specialization at $(a, b) = (3, 1)$: $\varphi(s) = 3 s + 1$ fails interpolation at
every $n \in \mathbb{N}$ and cannot form a symbol pair for $c_n = (n + 3/2)^{-1}$,
$p_n = 3 n + 1$. -/
theorem not_affine_literal_symbol_three_one (n : ℕ) :
    (fun s : ℂ ↦ (3 : ℂ) * s + 1) ((n : ℂ) + 1 / 2) ≠
      ((3 * (n : ℝ) + 1 : ℝ) : ℂ) + 1 / 2 ∧
      ¬ ∃ h : ℂ → ℂ, IsMonomialSymbolPair (fun k : ℕ ↦ ((k : ℂ) + 3 / 2)⁻¹)
        (fun k : ℕ ↦ ((3 * (k : ℝ) + 1 : ℝ) : ℂ)) h (fun s : ℂ ↦ (3 : ℂ) * s + 1) := by
  refine ⟨(not_affine_literal_symbol_interpolation (a := 3) (b := 1) (by norm_num) n).1, ?_⟩
  rintro ⟨h, hpair⟩
  have hphi := (isMonomialSymbolPair_iff.mp hpair).2.2.2 0 (by norm_num)
  norm_num at hphi

/-! ### 3. Hardy Operator Affine-Index Parameters $(a, b) = (1, 0)$ (`main.tex:399`) -/

/-- Existence (non-vacuity) of the bounded Hardy monomial operator
$T(x^n) = (n + 1)^{-1} x^n$ on $L^2(0, 1)$ with affine-index parameters $(a, b) = (1, 0)$. -/
theorem exists_hardyMonomialOperator :
    ∃ T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure,
      (∀ n : ℕ, T (natMonomialLp n) = ((n : ℂ) + 1)⁻¹ • natMonomialLp n) ∧
      IsAffineIndexMonomialOperator T (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) 1 0
        (by norm_num) (by norm_num) := by
  let c : ℕ → ℂ := fun n ↦ ((n : ℂ) + 1)⁻¹; let p : ℕ → ℂ := fun n ↦ (n : ℂ)
  let h : ℂ → ℂ := HalfPlaneH2Space.canonicalExt (HalfPlaneH2Space.reproducingKernel (1 / 2 : ℂ))
  let φ : ℂ → ℂ := affineMonomialSymbolPhi 1 0
  have hhalf_mem : (1 / 2 : ℂ) ∈ openRightHalfPlane := mem_openRightHalfPlane_iff.mpr (by norm_num)
  have hφ : IsHalfPlaneCompositionSymbol φ :=
    (isHalfPlaneCompositionSymbol_affineMonomialSymbolPhi_iff 1 0).mpr
      ⟨by norm_num, by norm_num, Or.inl zero_lt_one⟩
  have hpair : IsMonomialSymbolPair c p h φ := by
    refine isMonomialSymbolPair_iff.mpr
      ⟨HalfPlaneH2Space.isInHalfPlaneSmirnov_canonicalExt _, hφ, fun n ↦ ?_, fun n _ ↦ ?_⟩
    · rw [show h ((n : ℂ) + 1 / 2) = ((n : ℂ) + 1 / 2 + star (1 / 2 : ℂ))⁻¹ from
        HalfPlaneH2Space.reproducingKernel_canonicalExt hhalf_mem
          (openRightHalfPlane_subset_closedRightHalfPlane (nat_add_half_mem_rhp n))]
      simp only [c, star_inv₀, star_add, star_natCast, star_one, star_div₀,
        show star (2 : ℂ) = 2 by norm_num]; congr 1; ring
    · dsimp only [φ]; rw [affineMonomialSymbolPhi_nat_add_half]; simp [p]
  have hcarl : IsHalfPlaneCarlesonMeasure (weightedCompMeasure h φ) := by
    refine IsHalfPlaneCarlesonMeasureWith.isHalfPlaneCarlesonMeasure (C := 4)
      (isHalfPlaneCarlesonMeasureWith_iff.mpr
        ⟨weightedCompMeasure_compl_closedRightHalfPlane h hφ, fun t L _ ↦ ?_⟩)
    rw [weightedCompMeasure_apply h hφ (measurableSet_halfPlaneCarlesonSquare t L)]
    have hsub : {ω : ℝ | φ (I * (ω : ℂ)) ∈ halfPlaneCarlesonSquare t L} ⊆ Icc (t - L) (t + L) := by
      intro ω hω; rcases mem_halfPlaneCarlesonSquare_iff.mp hω with ⟨_, _, him1, him2⟩
      rw [show (φ (I * (ω : ℂ))).im = ω by simp [φ, affineMonomialSymbolPhi_apply]] at him1 him2
      exact ⟨him1, him2⟩
    have hbd : ∀ ω : ℝ, ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) ≤ 4 := fun ω ↦ by
      rw [show h (I * (ω : ℂ)) = (I * (ω : ℂ) + star (1 / 2 : ℂ))⁻¹ from
        HalfPlaneH2Space.reproducingKernel_canonicalExt hhalf_mem
          (mem_closedRightHalfPlane_iff.mpr (by simp)),
        norm_inv, inv_pow, Complex.sq_norm, Complex.normSq_apply,
        show (I * (ω : ℂ) + star (1 / 2 : ℂ)).re = 1 / 2 by simp [one_div, star_inv₀, star_ofNat],
        show (I * (ω : ℂ) + star (1 / 2 : ℂ)).im = ω by simp [one_div, star_inv₀, star_ofNat],
        show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
      exact ENNReal.ofReal_le_ofReal ((inv_anti₀ (by norm_num)
        (by nlinarith [sq_nonneg ω] : (4⁻¹ : ℝ) ≤ 1 / 2 * (1 / 2) + ω * ω)).trans_eq
        (by norm_num))
    calc ∫⁻ ω in {ω : ℝ | φ (I * (ω : ℂ)) ∈ halfPlaneCarlesonSquare t L},
          ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2)
        ≤ ∫⁻ _ in Icc (t - L) (t + L), (4 : ℝ≥0∞) :=
          (lintegral_mono_set hsub).trans (setLIntegral_mono_ae' measurableSet_Icc
            (Filter.Eventually.of_forall fun ω _ ↦ hbd ω))
      _ = ↑(4 : ℝ≥0) * ENNReal.ofReal (2 * L) := by
          rw [setLIntegral_const, Real.volume_Icc]; ring_nf; rfl
  obtain ⟨T, hT⟩ := (exists_monomialOperator_iff_isHalfPlaneCarlesonMeasure
    (fun n ↦ by simp only [p, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n]) hpair).mpr hcarl
  have hT_hardy : ∀ n : ℕ, T (natMonomialLp n) = ((n : ℂ) + 1)⁻¹ • natMonomialLp n := fun n ↦ by
    rw [isMonomialOperator_iff.mp hT n, natMonomialLp_def]
  exact ⟨T, hT_hardy, isAffineIndexMonomialOperator_iff.mpr
    fun n ↦ by simpa [p, natMonomialLp_def] using hT_hardy n⟩

/-- Any affine-index representation $T(x^n) = c_n x^{a n + b}$ of the Hardy operator
$T(x^n) = (n + 1)^{-1} x^n$ forces $a = 1$ and $b = 0$ (hence $a \ne 0$ and
$\beta = b + (1 - a)/2 = 0$, refuting the prose claim `"since a = 0"`). -/
theorem hardy_affineIndex_params_eq_one_zero
    {T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure}
    (hT_hardy : ∀ n : ℕ, T (natMonomialLp n) = ((n : ℂ) + 1)⁻¹ • natMonomialLp n)
    {c : ℕ → ℂ} {a b : ℝ} {ha : 0 ≤ a} {hb : -1 / 2 < b}
    (hT : IsAffineIndexMonomialOperator T c a b ha hb) :
    a = 1 ∧ b = 0 := by
  have hlin : ∀ n : ℕ, a * (n : ℝ) + b = (n : ℝ) := fun n ↦ by
    have hinner : ∀ m : ℕ, ((n : ℂ) + 1)⁻¹ * ((m : ℂ) + (n : ℂ) + 1)⁻¹ =
        c n * ((m : ℂ) + ((a * (n : ℝ) + b : ℝ) : ℂ) + 1)⁻¹ := fun m ↦ by
      have h := congrArg (fun u ↦ ⟪natMonomialLp m, u⟫_ℂ)
        ((hT_hardy n).symm.trans (isAffineIndexMonomialOperator_iff.mp hT n))
      rw [inner_smul_right, inner_smul_right, inner_natMonomialLp, natMonomialLp_def m,
        inner_monomialLp (hq := by rw [ofReal_re]; nlinarith [Nat.cast_nonneg (α := ℝ) n])] at h
      simpa using h
    have h0 := hinner 0; have h1 := hinner 1
    simp only [Nat.cast_zero, zero_add, Nat.cast_one] at h0 h1
    have hcross : ((n : ℂ) + 1)⁻¹ * (((n : ℂ) + 1)⁻¹ *
        (1 + ((a * (n : ℝ) + b : ℝ) : ℂ) + 1)⁻¹) = ((n : ℂ) + 1)⁻¹ * ((1 + (n : ℂ) + 1)⁻¹ *
        (((a * (n : ℝ) + b : ℝ) : ℂ) + 1)⁻¹) := by
      calc _ = (c n * (((a * (n : ℝ) + b : ℝ) : ℂ) + 1)⁻¹) *
              (1 + ((a * (n : ℝ) + b : ℝ) : ℂ) + 1)⁻¹ := by rw [← mul_assoc, h0]
        _ = _ := by rw [mul_right_comm, ← h1]; ring
    have hn1_ne : ((n : ℂ) + 1)⁻¹ ≠ 0 := inv_ne_zero fun hz ↦ by
      have := congrArg Complex.re hz; simp only [add_re, natCast_re, one_re, zero_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hcancel := mul_left_cancel₀ hn1_ne hcross
    rw [← mul_inv, ← mul_inv, inv_inj] at hcancel
    have hre := congrArg Complex.re hcancel
    simp only [mul_re, add_re, natCast_re, one_re, ofReal_re, add_im, natCast_im, one_im,
      ofReal_im, add_zero, mul_zero, sub_zero] at hre
    linarith
  have hb0 : b = 0 := by simpa using hlin 0
  exact ⟨by simpa [hb0] using hlin 1, hb0⟩

/-! ### 4. Non-$L^2$ Witness $f(t) = (\sqrt{t}\,\log t)^{-1}$ (`main.tex:426`) -/

/-- The literal function $f(t) = (\sqrt{t}\,\log t)^{-1}$ fails to belong to $L^2(0, 1)$ because
$\|f(t)\|^2 \ge (4 (1 - t)^2)^{-1}$ on $(1/2, 1)$. -/
theorem not_memLp_inv_sqrt_mul_log :
    ¬ MemLp (fun t : ℝ ↦ ((Real.sqrt t * Real.log t : ℝ) : ℂ)⁻¹) 2 unitIntervalMeasure := by
  let f : ℝ → ℂ := fun t ↦ ((Real.sqrt t * Real.log t : ℝ) : ℂ)⁻¹
  intro hf
  have hf_on : IntegrableOn (fun t : ℝ ↦ ‖f t‖ ^ 2) (Icc (0 : ℝ) 1) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  let M : ℝ := ∫ t : ℝ, ‖f t‖ ^ 2 ∂unitIntervalMeasure
  let δ : ℝ := (4 * max M 0 + 10)⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr (by linarith [le_max_right M 0])
  have hδ_lt : δ < 1 / 2 := by
    simpa [δ, one_div] using inv_strictAnti₀ zero_lt_two
      (by linarith [le_max_right M 0] : (2 : ℝ) < 4 * max M 0 + 10)
  have hhalf_le : (1 / 2 : ℝ) ≤ 1 - δ := by linarith
  let g : ℝ → ℝ := fun t ↦ (4 * (1 - t) ^ 2)⁻¹
  have hg_cont : ContinuousOn g (Icc (1 / 2 : ℝ) (1 - δ)) :=
    ContinuousOn.inv₀ (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2))
      fun t ht ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (by linarith [ht.2]))
  have hg_deriv : ∀ t ∈ uIcc (1 / 2 : ℝ) (1 - δ),
      HasDerivAt (fun x : ℝ ↦ 4⁻¹ * (1 - x)⁻¹) (g t) t := fun t ht ↦ by
    rw [uIcc_of_le hhalf_le] at ht; have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    exact ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).inv h1t).const_mul
      (4⁻¹ : ℝ)).congr_deriv (by
        change 4⁻¹ * (-(0 - 1) / ((fun x : ℝ ↦ 1) t - id t) ^ 2) = g t
        dsimp only [g, id_eq]; field_simp [h1t]; ring)
  have hint_eq : ∫ t in (1 / 2 : ℝ)..(1 - δ), g t = (δ⁻¹ - 2) / 4 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hhalf_le).mpr hg_cont.integrableOn_Icc),
      show (1 : ℝ) - (1 - δ) = δ by ring, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, inv_inv]; ring
  have hpt : ∀ t ∈ Icc (1 / 2 : ℝ) (1 - δ), g t ≤ ‖f t‖ ^ 2 := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    have ht_lt1 : t < 1 := by linarith [ht.2]
    have hlog_sq : (Real.log t) ^ 2 ≤ 4 * (1 - t) ^ 2 := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
      rw [Real.log_inv, show t⁻¹ - 1 = (1 - t) / t by field_simp [ht_pos.ne']] at h1
      have h2 : -Real.log t ≤ 2 * (1 - t) := by
        linarith [div_le_div_of_nonneg_left (a := 1 - t) (by linarith) (by norm_num) ht.1]
      nlinarith [Real.log_neg ht_pos ht_lt1]
    have hsq : (Real.sqrt t * Real.log t) ^ 2 = t * (Real.log t) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ht_pos.le]
    rw [show ‖f t‖ ^ 2 = (t * (Real.log t) ^ 2)⁻¹ by
      dsimp [f]; rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs, hsq]]
    exact (inv_le_inv₀
      (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr ht_lt1)))
      (mul_pos ht_pos (sq_pos_of_neg (Real.log_neg ht_pos ht_lt1)))).mpr
      (by nlinarith [sq_nonneg (Real.log t)])
  have hsub : Icc (1 / 2 : ℝ) (1 - δ) ⊆ Icc (0 : ℝ) 1 :=
    fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hbound : (δ⁻¹ - 2) / 4 ≤ M := calc
    (δ⁻¹ - 2) / 4 = ∫ t in Icc (1 / 2 : ℝ) (1 - δ), g t := by
        rw [← hint_eq, intervalIntegral.integral_of_le hhalf_le, integral_Icc_eq_integral_Ioc]
    _ ≤ ∫ t in Icc (1 / 2 : ℝ) (1 - δ), ‖f t‖ ^ 2 :=
        setIntegral_mono_on hg_cont.integrableOn_Icc (hf_on.mono_set hsub) measurableSet_Icc hpt
    _ ≤ M := setIntegral_mono_set hf_on
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hsub.eventuallySubset
  linarith [show δ⁻¹ = 4 * max M 0 + 10 by simp [δ], le_max_left M 0]

/-- Guarded `(0, 1)`-indicator variant of `not_memLp_inv_sqrt_mul_log`. -/
theorem not_memLp_inv_sqrt_mul_log_indicator :
    ¬ MemLp
      (fun t : ℝ ↦ if 0 < t ∧ t < 1 then ((Real.sqrt t * Real.log t : ℝ) : ℂ)⁻¹ else 0)
      2 unitIntervalMeasure := by
  intro hmem
  have h01 : ({0, 1} : Set ℝ)ᶜ ∈ ae unitIntervalMeasure := by
    rw [compl_mem_ae_iff, Measure.restrict_apply ((measurableSet_singleton 1).insert 0)]
    exact measure_mono_null Set.inter_subset_left
      (measure_union_null Real.volume_singleton Real.volume_singleton)
  have hae : (fun t : ℝ ↦ if 0 < t ∧ t < 1 then ((Real.sqrt t * Real.log t : ℝ) : ℂ)⁻¹ else 0)
      =ᵐ[unitIntervalMeasure] fun t : ℝ ↦ ((Real.sqrt t * Real.log t : ℝ) : ℂ)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, h01] with t ht ht01
    exact ite_eq_left_iff.mpr (absurd ⟨lt_of_le_of_ne ht.1 fun h ↦ ht01 (Or.inl h.symm),
      lt_of_le_of_ne ht.2 fun h ↦ ht01 (Or.inr h)⟩)
  exact not_memLp_inv_sqrt_mul_log ((memLp_congr_ae hae).mp hmem)

end Papers.arxiv_2212_02172

end
