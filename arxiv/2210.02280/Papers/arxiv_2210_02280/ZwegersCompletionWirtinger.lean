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

public import Papers.arxiv_2210_02280.ZwegersCompletionShifts

import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Wirtinger $\bar\partial$-Calculus for Zwegers's $R_{j,m}$ (Section 8.1)

This module develops the real Fréchet derivative and Wirtinger $\bar\partial$ calculus needed in
Section 8.1 (`\cite{W2022c}`, Lemma 2.1) of Minoru Wakimoto, *Mock theta functions and indefinite
modular forms II* (`arXiv:2210.02280v1`):

- **Wirtinger operators on $\mathbb{R}$-linear maps $\mathbb{C} \to_{\mathbb{R}} \mathbb{C}$**:
  `holoPart`, `antiPart`, `antiPartCLM`, linearity rules, chain rule for holomorphic compositions,
  and `hasDerivAt_of_hasFDerivAt_antiPart_zero`.
- **Real Fréchet differentiability of $R_{j,m}(\tau, u)$** via uniform derivative bounds on
  balls: `hasFDerivAt_zwegersR`.
- **Exact Wirtinger $\bar\partial$ of $R_{j,m}(\tau, u)$**: `antiPart_zwegersR`, expressing
  $\bar\partial_u R_{j,m}(\tau, u)$ in terms of $\theta_{j,m}(-\bar\tau, 2\bar u)$.

## Source correspondence

Corresponds to the $\bar\partial$-differentiation of Zwegers's non-holomorphic completion $R_{j,m}$
in `\cite{W2022c}`, Lemma 2.1, used in Section 8.1 of `main.tex`
(`arXiv:2210.02280v1`), lines 4036--4091.

## Formalization Notes

None.
-/

public section

open Complex Filter
open scoped BigOperators Real Topology UpperHalfPlane ComplexConjugate

namespace Papers.arxiv_2210_02280

/-! ### Wirtinger calculus for $\mathbb{R}$-differentiable maps $\mathbb{C} \to \mathbb{C}$ -/

/-- Holomorphic part $\partial f = \frac12(L(1) - i L(i))$ of $L : \mathbb{C} \to_{\mathbb{R}}
\mathbb{C}$. -/
noncomputable def holoPart (L : ℂ →L[ℝ] ℂ) : ℂ := (L 1 - I * L I) / 2

/-- Antiholomorphic part $\bar\partial f = \frac12(L(1) + i L(i))$ of $L : \mathbb{C}
\to_{\mathbb{R}} \mathbb{C}$. -/
noncomputable def antiPart (L : ℂ →L[ℝ] ℂ) : ℂ := (L 1 + I * L I) / 2

/-- `antiPart` packaged as a continuous $\mathbb{C}$-linear map `(ℂ →L[ℝ] ℂ) →L[ℂ] ℂ`. -/
noncomputable def antiPartCLM : (ℂ →L[ℝ] ℂ) →L[ℂ] ℂ where
  toFun := antiPart
  map_add' L₁ L₂ := by
    simp only [antiPart, add_apply]; ring
  map_smul' c L := by
    simp only [antiPart, smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  cont := by
    refine Continuous.div_const (Continuous.add ?_ (continuous_const.mul ?_)) 2
    · exact ContinuousLinearMap.apply ℝ ℂ (1 : ℂ) |>.continuous
    · exact ContinuousLinearMap.apply ℝ ℂ I |>.continuous

private lemma apply_eq_holo_add_anti (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    L z = holoPart L * z + antiPart L * conj z := by
  have hz : z = (z.re : ℝ) • (1 : ℂ) + (z.im : ℝ) • I := by apply Complex.ext <;> simp
  conv_lhs => rw [hz, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hconj : conj z = (z.re : ℂ) - (z.im : ℂ) * I := by apply Complex.ext <;> simp
  have hzC : z = (z.re : ℂ) + (z.im : ℂ) * I := by apply Complex.ext <;> simp
  rw [hconj, hzC, holoPart, antiPart]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- An $\mathbb{R}$-differentiable map $\mathbb{C} \to \mathbb{C}$ with vanishing $\bar\partial$
is $\mathbb{C}$-differentiable with derivative `holoPart L`. -/
theorem hasDerivAt_of_hasFDerivAt_antiPart_zero {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z : ℂ}
    (hf : HasFDerivAt f L z) (hanti : antiPart L = 0) :
    HasDerivAt f (holoPart L) z := by
  rw [hasDerivAt_iff_isLittleO]
  have hL : ∀ w : ℂ, L w = holoPart L * w := fun w ↦ by
    rw [apply_eq_holo_add_anti L w, hanti, zero_mul, add_zero]
  simpa only [smul_eq_mul, mul_comm _ (holoPart L), ← hL] using hf.isLittleO

private lemma antiPart_complexLinear (c : ℂ) :
    antiPart (c • ((1 : ℂ →L[ℂ] ℂ).restrictScalars ℝ)) = 0 := by
  simp only [antiPart, smul_apply, ContinuousLinearMap.coe_restrictScalars',
    one_apply_eq_self, smul_eq_mul, mul_one, mul_comm c I, ← mul_assoc,
    Complex.I_mul_I, neg_one_mul, add_neg_cancel, zero_div]

private lemma antiPart_ofReal_im :
    antiPart (Complex.ofRealCLM.comp Complex.imCLM) = I / 2 := by
  simp only [antiPart, ContinuousLinearMap.comp_apply, Complex.imCLM_apply, Complex.one_im,
    Complex.ofRealCLM_apply, Complex.ofReal_zero, Complex.I_im, Complex.ofReal_one, mul_one,
    zero_add]

/-- Composition of an $\mathbb{R}$-linear map with multiplication by $g' \in \mathbb{C}$ multiplies
`antiPart` by $\overline{g'}$. -/
theorem antiPart_comp_complex {Lf : ℂ →L[ℝ] ℂ} (g' : ℂ) :
    antiPart (Lf.comp ((g' • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ)) = conj g' * antiPart Lf := by
  have hg' : ∀ w : ℂ, ((g' • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ) w = g' * w := fun w ↦ by simp
  simp only [antiPart, ContinuousLinearMap.comp_apply, hg', mul_one]
  have h1 : Lf g' = holoPart Lf * g' + antiPart Lf * conj g' := apply_eq_holo_add_anti Lf g'
  have h2 : Lf (g' * I) = holoPart Lf * (g' * I) + antiPart Lf * conj (g' * I) :=
    apply_eq_holo_add_anti Lf (g' * I)
  rw [h1, h2, map_mul, Complex.conj_I]
  ring_nf
  simp only [antiPart, Complex.I_sq]
  ring

theorem antiPart_add (L₁ L₂ : ℂ →L[ℝ] ℂ) : antiPart (L₁ + L₂) = antiPart L₁ + antiPart L₂ :=
  antiPartCLM.map_add L₁ L₂

theorem antiPart_sub (L₁ L₂ : ℂ →L[ℝ] ℂ) : antiPart (L₁ - L₂) = antiPart L₁ - antiPart L₂ :=
  antiPartCLM.map_sub L₁ L₂

theorem antiPart_smul (c : ℂ) (L : ℂ →L[ℝ] ℂ) : antiPart (c • L) = c * antiPart L :=
  antiPartCLM.map_smul c L

/-- A $\mathbb{C}$-differentiable map has vanishing `antiPart`. -/
theorem antiPart_of_differentiableAt {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z : ℂ}
    (hf : HasFDerivAt f L z) (hC : DifferentiableAt ℂ f z) : antiPart L = 0 := by
  have h1 : HasFDerivAt f ((deriv f z • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ) z := by
    convert (hC.hasDerivAt.hasFDerivAt).restrictScalars ℝ using 1
    ext w; simp [smul_eq_mul, mul_comm]
  have hsmul : ((deriv f z • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ) =
      deriv f z • ((1 : ℂ →L[ℂ] ℂ).restrictScalars ℝ) := by
    ext w; simp [smul_eq_mul]
  rw [hf.unique h1, hsmul, antiPart_complexLinear]

/-! ### Fréchet differentiability and $\bar\partial$ of $R_{j,m}(\tau, u)$ -/

private noncomputable def zwegersRCoef (j m : ℝ) (τ : ℂ) (n : ℤ) (u : ℂ) : ℂ :=
  ((Real.sign ((n : ℝ) + 1 / 2) -
    zwegersE (((n : ℝ) + j / (2 * m) - u.im / τ.im) * Real.sqrt (4 * m * τ.im)) : ℝ) : ℂ)

private noncomputable def zwegersRExp (j m : ℝ) (τ : ℂ) (n : ℤ) (u : ℂ) : ℂ :=
  cexp (-2 * π * I * τ * m * ((n : ℂ) + j / (2 * m)) ^ 2 +
    4 * π * I * m * ((n : ℂ) + j / (2 * m)) * u)

private lemma norm_zwegersRExp (j m : ℝ) (τ : ℂ) (n : ℤ) (u : ℂ) :
    ‖zwegersRExp j m τ n u‖ =
      Real.exp (2 * π * τ.im * m * ((n : ℝ) + j / (2 * m)) ^ 2 -
        4 * π * m * ((n : ℝ) + j / (2 * m)) * u.im) := by
  rw [zwegersRExp, Complex.norm_exp, Complex.add_re]
  set y : ℝ := (n : ℝ) + j / (2 * m)
  have h1 : (-2 * π * I * τ * (m : ℂ) * (y : ℂ) ^ 2).re = 2 * π * τ.im * m * y ^ 2 := by
    rw [show -2 * π * I * τ * (m : ℂ) * (y : ℂ) ^ 2 =
        ((-2 * π * m * y ^ 2 : ℝ) : ℂ) * τ * I by push_cast; ring,
      Complex.mul_I_re, Complex.im_ofReal_mul]
    ring
  have h2 : (4 * π * I * (m : ℂ) * (y : ℂ) * u).re = -4 * π * m * y * u.im := by
    rw [show 4 * π * I * (m : ℂ) * (y : ℂ) * u = ((4 * π * m * y : ℝ) : ℂ) * u * I by
        push_cast; ring,
      Complex.mul_I_re, Complex.im_ofReal_mul]
    ring
  have hcast : ((n : ℂ) + (j : ℂ) / (2 * (m : ℂ))) = (y : ℂ) := by dsimp [y]; push_cast; rfl
  rw [hcast, h1, h2]
  congr 1; ring

private lemma hasFDerivAt_zwegersRCoef (j : ℝ) {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (n : ℤ) (u : ℂ) :
    HasFDerivAt (zwegersRCoef j m τ n)
      (((2 * Real.sqrt (4 * m * τ.im) / τ.im *
        Real.exp (-4 * π * m * τ.im * ((n : ℝ) + j / (2 * m) - u.im / τ.im) ^ 2) : ℝ) : ℂ) •
        (Complex.ofRealCLM.comp Complex.imCLM)) u := by
  let rt : ℝ := Real.sqrt (4 * m * τ.im)
  let g : ℂ → ℝ := fun w ↦ ((n : ℝ) + j / (2 * m) - w.im / τ.im) * rt
  have hg : HasFDerivAt g ((-(rt / τ.im)) • Complex.imCLM) u := by
    have him : HasFDerivAt (fun w : ℂ ↦ w.im) Complex.imCLM u := Complex.imCLM.hasFDerivAt
    have hsub :=
      ((hasFDerivAt_const ((n : ℝ) + j / (2 * m)) u).sub (him.mul_const τ.im⁻¹)).mul_const rt
    have hfn : g =
        (fun y ↦ ((fun _ : ℂ ↦ (n : ℝ) + j / (2 * m)) y - y.im * τ.im⁻¹) * rt) := by
      ext w; simp only [g, div_eq_mul_inv]
    have hder : (-(rt / τ.im)) • Complex.imCLM = rt • (0 - τ.im⁻¹ • Complex.imCLM) := by
      ext w; simp [div_eq_mul_inv]; ring
    rw [hfn, hder]
    exact hsub
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have herf : HasDerivAt (fun x : ℝ ↦ Real.sign ((n : ℝ) + 1 / 2) - zwegersE x)
      (-2 * Real.exp (-π * (g u) ^ 2)) (g u) := by
    have h1 := ((TauCeti.Real.hasDerivAt_erf (Real.sqrt π * g u)).comp (g u)
      ((hasDerivAt_id (g u)).const_mul (Real.sqrt π))).const_sub (Real.sign ((n : ℝ) + 1 / 2))
    have heq : (fun x : ℝ ↦ Real.sign ((n : ℝ) + 1 / 2) - zwegersE x) =
        (fun x : ℝ ↦ Real.sign ((n : ℝ) + 1 / 2) -
          (TauCeti.Real.erf ∘ HMul.hMul (Real.sqrt π)) x) := by
      funext x; rw [zwegersE_def]; rfl
    have hsq' : (Real.sqrt π * g u) ^ 2 = π * (g u) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
    have hder : -2 * Real.exp (-π * (g u) ^ 2) =
        -(2 / Real.sqrt π * Real.exp (-(Real.sqrt π * g u) ^ 2) * (Real.sqrt π * 1)) := by
      rw [hsq']
      field_simp [hπ.ne']
    rw [heq, hder]
    exact h1
  have hcomp := Complex.ofRealCLM.hasFDerivAt.comp u (herf.comp_hasFDerivAt u hg)
  have heq_f : zwegersRCoef j m τ n =
      (⇑Complex.ofRealCLM ∘ (fun x : ℝ ↦ Real.sign ((n : ℝ) + 1 / 2) - zwegersE x) ∘ g) := rfl
  have hsq : -π * (g u) ^ 2 = -4 * π * m * τ.im * ((n : ℝ) + j / (2 * m) - u.im / τ.im) ^ 2 := by
    dsimp [g, rt]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hder :
      (((2 * Real.sqrt (4 * m * τ.im) / τ.im *
        Real.exp (-4 * π * m * τ.im * ((n : ℝ) + j / (2 * m) - u.im / τ.im) ^ 2) : ℝ) : ℂ) •
        (Complex.ofRealCLM.comp Complex.imCLM)) =
      Complex.ofRealCLM.comp
        ((-2 * Real.exp (-π * (g u) ^ 2)) • (-(rt / τ.im) • Complex.imCLM)) := by
    ext w
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.imCLM_apply,
      smul_apply, smul_eq_mul, hsq]
    push_cast
    dsimp [rt]
    ring
  rw [heq_f, hder]
  exact hcomp

private lemma hasDerivAt_zwegersRExp (j m : ℝ) (τ : ℂ) (n : ℤ) (u : ℂ) :
    HasDerivAt (zwegersRExp j m τ n)
      (4 * π * I * m * ((n : ℂ) + j / (2 * m)) * zwegersRExp j m τ n u) u := by
  have he : HasDerivAt (fun w : ℂ ↦ -2 * π * I * τ * m * ((n : ℂ) + j / (2 * m)) ^ 2 +
      4 * π * I * m * ((n : ℂ) + j / (2 * m)) * w)
      (4 * π * I * m * ((n : ℂ) + j / (2 * m))) u := by
    simpa using
      ((hasDerivAt_id u).const_mul (4 * π * I * m * ((n : ℂ) + j / (2 * m)))).const_add
        (-2 * π * I * τ * m * ((n : ℂ) + j / (2 * m)) ^ 2)
  change HasDerivAt (fun w ↦ cexp (-2 * π * I * τ * m * ((n : ℂ) + j / (2 * m)) ^ 2 +
      4 * π * I * m * ((n : ℂ) + j / (2 * m)) * w)) _ u
  convert he.cexp using 1
  rw [zwegersRExp]; ring

private noncomputable def zwegersRDeriv (j m : ℝ) (τ : ℂ) (n : ℤ) (u : ℂ) : ℂ →L[ℝ] ℂ :=
  zwegersRExp j m τ n u •
      (((2 * Real.sqrt (4 * m * τ.im) / τ.im *
        Real.exp (-4 * π * m * τ.im * ((n : ℝ) + j / (2 * m) - u.im / τ.im) ^ 2) : ℝ) : ℂ) •
        (Complex.ofRealCLM.comp Complex.imCLM)) +
    zwegersRCoef j m τ n u •
      ((4 * π * I * m * ((n : ℂ) + j / (2 * m)) * zwegersRExp j m τ n u) •
        (1 : ℂ →L[ℂ] ℂ).restrictScalars ℝ)

private lemma hasFDerivAt_zwegersRTerm (j : ℝ) {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (n : ℤ) (u : ℂ) :
    HasFDerivAt (fun w ↦ zwegersRTerm j m τ w n) (zwegersRDeriv j m τ n u) u := by
  have hc := hasFDerivAt_zwegersRCoef j hm hτ n u
  have he := ((hasDerivAt_zwegersRExp j m τ n u).hasFDerivAt).restrictScalars ℝ
  have hmul := hc.mul he
  have hfun : (fun w ↦ zwegersRTerm j m τ w n) =
      fun w ↦ zwegersRCoef j m τ n w * zwegersRExp j m τ n w := by
    funext w; rw [zwegersRTerm_def]; rfl
  rw [hfun]
  convert hmul using 1
  ext w
  simp [zwegersRDeriv, smul_eq_mul]
  ring

private lemma antiPart_zwegersRDeriv (j : ℝ) {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (n : ℤ) (u : ℂ) :
    antiPart (zwegersRDeriv j m τ n u) =
      I * (Real.sqrt (4 * m / τ.im) : ℂ) * Real.exp (-4 * π * m * u.im ^ 2 / τ.im) *
        thetaPlusTerm j m (-conj τ) (2 * conj u) n := by
  rw [zwegersRDeriv, antiPart_add, antiPart_smul (zwegersRCoef j m τ n u),
    antiPart_complexLinear, mul_zero, add_zero, antiPart_smul, antiPart_smul, antiPart_ofReal_im]
  have hrt : Real.sqrt (4 * m * τ.im) / τ.im = Real.sqrt (4 * m / τ.im) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hτ.ne']
  rw [thetaPlusTerm_def]
  have hexp :
      ((Real.exp (-4 * π * m * τ.im * ((n : ℝ) + j / (2 * m) - u.im / τ.im) ^ 2) : ℝ) : ℂ) *
          cexp (-2 * π * I * τ * m * ((n : ℂ) + j / (2 * m)) ^ 2 +
            4 * π * I * m * ((n : ℂ) + j / (2 * m)) * u) =
        ((Real.exp (-4 * π * m * u.im ^ 2 / τ.im) : ℝ) : ℂ) *
          cexp (2 * π * I * (-conj τ) * m * ((n : ℂ) + j / (2 * m)) ^ 2 +
            2 * π * I * m * ((n : ℂ) + j / (2 * m)) * (2 * conj u)) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hτ_eq : conj τ = τ - 2 * I * (τ.im : ℂ) := by apply Complex.ext <;> simp; ring
    have hu_eq : conj u = u - 2 * I * (u.im : ℂ) := by apply Complex.ext <;> simp; ring
    rw [hτ_eq, hu_eq]
    push_cast
    field_simp [hτ.ne']
    ring_nf
    simp only [Complex.I_sq]
    ring
  calc
    zwegersRExp j m τ n u *
        (((2 * Real.sqrt (4 * m * τ.im) / τ.im *
          Real.exp (-4 * π * m * τ.im * ((n : ℝ) + j / (2 * m) - u.im / τ.im) ^ 2) : ℝ) : ℂ) *
          (I / 2))
      = I * ((Real.sqrt (4 * m * τ.im) / τ.im : ℝ) : ℂ) *
          (((Real.exp (-4 * π * m * τ.im * ((n : ℝ) + j / (2 * m) - u.im / τ.im) ^ 2) : ℝ) : ℂ) *
            cexp (-2 * π * I * τ * m * ((n : ℂ) + j / (2 * m)) ^ 2 +
              4 * π * I * m * ((n : ℂ) + j / (2 * m)) * u)) := by
        rw [zwegersRExp]; push_cast; ring
    _ = I * (Real.sqrt (4 * m / τ.im) : ℂ) *
          (((Real.exp (-4 * π * m * u.im ^ 2 / τ.im) : ℝ) : ℂ) *
            cexp (2 * π * I * (-conj τ) * m * ((n : ℂ) + j / (2 * m)) ^ 2 +
              2 * π * I * m * ((n : ℂ) + j / (2 * m)) * (2 * conj u))) := by
        rw [hrt, hexp]
    _ = _ := by push_cast; ring

private lemma summable_exp_mul_quad_abs {a : ℝ} (ha : 0 < a) (C D : ℝ) (hD : 0 ≤ D) :
    Summable fun n : ℤ ↦ (|(n : ℝ)| + D) * Real.exp (-a * (n : ℝ) ^ 2 + C * |(n : ℝ)|) := by
  have hmax : Summable fun n : ℤ ↦
      (1 + D) * Real.exp (-a * (n : ℝ) ^ 2 + (C + 1) * |(n : ℝ)|) :=
    (summable_exp_neg_quad_abs ha (C + 1)).mul_left (1 + D)
  refine hmax.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (Real.exp_pos _).le) fun n ↦ ?_
  have h1 : |(n : ℝ)| + D ≤ (1 + D) * (|(n : ℝ)| + 1) := by nlinarith [abs_nonneg (n : ℝ)]
  have h2 : |(n : ℝ)| + 1 ≤ Real.exp |(n : ℝ)| := Real.add_one_le_exp _
  calc
    (|(n : ℝ)| + D) * Real.exp (-a * (n : ℝ) ^ 2 + C * |(n : ℝ)|)
      ≤ (1 + D) * Real.exp |(n : ℝ)| * Real.exp (-a * (n : ℝ) ^ 2 + C * |(n : ℝ)|) :=
        mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
          (Real.exp_pos _).le
    _ = (1 + D) * Real.exp (-a * (n : ℝ) ^ 2 + (C + 1) * |(n : ℝ)|) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma zwegersRTerm_eq_PTerm_of_large {j m : ℝ} {τ : ℂ} (hτ : 0 < τ.im)
    {u₀ u : ℂ} (hu : u ∈ Metric.ball u₀ 1) {n : ℤ}
    (hn : |j / (2 * m)| + (|u₀.im| + 1) / τ.im + 1 < |(n : ℝ)|) :
    zwegersRTerm j m τ u n = zwegersPTerm j m τ u n := by
  have huim : |u.im| ≤ |u₀.im| + 1 := by
    have h1 : |u.im - u₀.im| ≤ ‖u - u₀‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (u - u₀)
    have h2 : |u.im - u₀.im| < 1 := h1.trans_lt (by simpa [Complex.dist_eq] using hu)
    have := abs_add_le (u.im - u₀.im) u₀.im
    rw [sub_add_cancel] at this; linarith
  have hbound : |j / (2 * m) - u.im / τ.im| + 1 < |(n : ℝ)| := by
    have htri := abs_sub (j / (2 * m)) (u.im / τ.im)
    have hdiv : |u.im / τ.im| = |u.im| / τ.im := by rw [abs_div, abs_of_pos hτ]
    have hdiv_le : |u.im| / τ.im ≤ (|u₀.im| + 1) / τ.im :=
      div_le_div_of_nonneg_right huim hτ.le
    linarith
  have hq : zwegersQTerm j m τ u n = 0 := by
    rw [zwegersQTerm_def, mul_eq_zero]
    left
    rcases abs_cases (n : ℝ) with ⟨habs, _⟩ | ⟨habs, _⟩
    · have hlt : (n : ℝ) > |j / (2 * m) - u.im / τ.im| + 1 := by linarith
      have h1 : (0 : ℝ) < (n : ℝ) + 1 / 2 := by
        have := abs_nonneg (j / (2 * m) - u.im / τ.im); linarith
      have h2 : (0 : ℝ) < (n : ℝ) + j / (2 * m) - u.im / τ.im := by
        have := neg_abs_le (j / (2 * m) - u.im / τ.im); linarith
      rw [Real.sign_of_pos h1, Real.sign_of_pos h2, sub_self, Complex.ofReal_zero]
    · have hgt : -(n : ℝ) > |j / (2 * m) - u.im / τ.im| + 1 := by linarith
      have h1 : (n : ℝ) + 1 / 2 < 0 := by
        have := abs_nonneg (j / (2 * m) - u.im / τ.im); linarith
      have h2 : (n : ℝ) + j / (2 * m) - u.im / τ.im < 0 := by
        have := le_abs_self (j / (2 * m) - u.im / τ.im); linarith
      rw [Real.sign_of_neg h1, Real.sign_of_neg h2, sub_self, Complex.ofReal_zero]
  rw [zwegersRTerm_eq_P_add_Q, hq, add_zero]

private lemma norm_zwegersRDeriv_tail_le (j : ℝ) {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (u₀ : ℂ) :
    ∃ (N₀ : ℕ) (B C D : ℝ), 0 ≤ B ∧ 0 ≤ D ∧
      ∀ n : ℤ, n ∉ Finset.Icc (-N₀ : ℤ) N₀ → ∀ u ∈ Metric.ball u₀ 1,
        ‖zwegersRDeriv j m τ n u‖ ≤
          B * ((|(n : ℝ)| + D) *
            Real.exp (-2 * π * m * τ.im * (n : ℝ) ^ 2 + C * |(n : ℝ)|)) := by
  let M : ℝ := |j / (2 * m)| + (|u₀.im| + 1) / τ.im
  let N₀ : ℕ := Nat.ceil (M + 1)
  let B : ℝ := 2 * Real.sqrt (4 * m * τ.im) / τ.im + 4 * π * m
  let C : ℝ := 4 * π * m * τ.im * M
  let D : ℝ := max 1 (|j / (2 * m)|)
  refine ⟨N₀, B, C, D, by positivity, by positivity, fun n hn u hu ↦ ?_⟩
  have hn_abs : M + 1 < |(n : ℝ)| := by
    have hlt : N₀ < n.natAbs := by simp only [Finset.mem_Icc, not_and, not_le] at hn; omega
    have hnat : (n.natAbs : ℝ) = |(n : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact (Nat.le_ceil _).trans_lt (hnat ▸ (by exact_mod_cast hlt))
  have huim : |u.im| ≤ |u₀.im| + 1 := by
    have h1 : |u.im - u₀.im| ≤ ‖u - u₀‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (u - u₀)
    have h2 : |u.im - u₀.im| < 1 := h1.trans_lt (by simpa [Complex.dist_eq] using hu)
    have := abs_add_le (u.im - u₀.im) u₀.im
    rw [sub_add_cancel] at this; linarith
  have hcM : |j / (2 * m) - u.im / τ.im| ≤ M := by
    have htri := abs_sub (j / (2 * m)) (u.im / τ.im)
    have hdiv : |u.im / τ.im| = |u.im| / τ.im := by rw [abs_div, abs_of_pos hτ]
    have hdiv_le : |u.im| / τ.im ≤ (|u₀.im| + 1) / τ.im :=
      div_le_div_of_nonneg_right huim hτ.le
    linarith
  set x : ℝ := (n : ℝ) + j / (2 * m) - u.im / τ.im
  have hquad : Real.exp (-2 * π * m * τ.im * x ^ 2) ≤
      Real.exp (-2 * π * m * τ.im * (n : ℝ) ^ 2 + C * |(n : ℝ)|) := by
    rw [Real.exp_le_exp]
    have hx_eq : x ^ 2 = (n : ℝ) ^ 2 + 2 * (n : ℝ) * (j / (2 * m) - u.im / τ.im) +
        (j / (2 * m) - u.im / τ.im) ^ 2 := by dsimp [x]; ring
    have hnc : -( |(n : ℝ)| * M) ≤ (n : ℝ) * (j / (2 * m) - u.im / τ.im) := by
      have h1 : -( |(n : ℝ) * (j / (2 * m) - u.im / τ.im)| ) ≤
          (n : ℝ) * (j / (2 * m) - u.im / τ.im) := neg_abs_le _
      rw [abs_mul] at h1
      nlinarith [abs_nonneg (n : ℝ)]
    have hsq : 0 ≤ (j / (2 * m) - u.im / τ.im) ^ 2 := sq_nonneg _
    have hpi : 0 ≤ 2 * π * m * τ.im := by positivity
    dsimp [C]; nlinarith
  have hop1 : ‖(Complex.ofRealCLM.comp Complex.imCLM : ℂ →L[ℝ] ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
      simpa [one_mul] using Complex.abs_im_le_norm w
  have hop2 : ‖((1 : ℂ →L[ℂ] ℂ).restrictScalars ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by simp
  have ht1 :
      ‖zwegersRExp j m τ n u •
          (((2 * Real.sqrt (4 * m * τ.im) / τ.im *
            Real.exp (-4 * π * m * τ.im * x ^ 2) : ℝ) : ℂ) •
            (Complex.ofRealCLM.comp Complex.imCLM))‖ ≤
        (2 * Real.sqrt (4 * m * τ.im) / τ.im) * Real.exp (-2 * π * m * τ.im * x ^ 2) := by
    rw [norm_smul, norm_smul, norm_zwegersRExp, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hle1 := mul_le_mul_of_nonneg_left hop1 (by positivity :
      0 ≤ 2 * Real.sqrt (4 * m * τ.im) / τ.im * Real.exp (-4 * π * m * τ.im * x ^ 2))
    have hexp_le :
        Real.exp (2 * π * τ.im * m * ((n : ℝ) + j / (2 * m)) ^ 2 -
            4 * π * m * ((n : ℝ) + j / (2 * m)) * u.im) *
          Real.exp (-4 * π * m * τ.im * x ^ 2) ≤ Real.exp (-2 * π * m * τ.im * x ^ 2) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hcomb : (2 * π * τ.im * m * ((n : ℝ) + j / (2 * m)) ^ 2 -
            4 * π * m * ((n : ℝ) + j / (2 * m)) * u.im) + -4 * π * m * τ.im * x ^ 2 =
          -2 * π * m * τ.im * x ^ 2 - 2 * π * m * (u.im ^ 2 / τ.im) := by
        dsimp [x]; field_simp [hτ.ne']; ring
      rw [hcomb]; linarith [show 0 ≤ 2 * π * m * (u.im ^ 2 / τ.im) by positivity]
    calc
      _ ≤ Real.exp (2 * π * τ.im * m * ((n : ℝ) + j / (2 * m)) ^ 2 -
            4 * π * m * ((n : ℝ) + j / (2 * m)) * u.im) *
          (2 * Real.sqrt (4 * m * τ.im) / τ.im * Real.exp (-4 * π * m * τ.im * x ^ 2) * 1) :=
        mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le
      _ = (2 * Real.sqrt (4 * m * τ.im) / τ.im) *
          (Real.exp (2 * π * τ.im * m * ((n : ℝ) + j / (2 * m)) ^ 2 -
              4 * π * m * ((n : ℝ) + j / (2 * m)) * u.im) *
            Real.exp (-4 * π * m * τ.im * x ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have ht2 :
      ‖zwegersRCoef j m τ n u •
          ((4 * π * I * m * ((n : ℂ) + j / (2 * m)) * zwegersRExp j m τ n u) •
            (1 : ℂ →L[ℂ] ℂ).restrictScalars ℝ)‖ ≤
        4 * π * m * (|(n : ℝ)| + |j / (2 * m)|) * Real.exp (-2 * π * m * τ.im * x ^ 2) := by
    have hprod : ‖zwegersRCoef j m τ n u‖ * ‖zwegersRExp j m τ n u‖ ≤
        Real.exp (-2 * π * m * τ.im * x ^ 2) := by
      rw [← norm_mul]
      have hrt : zwegersRCoef j m τ n u * zwegersRExp j m τ n u = zwegersRTerm j m τ u n := by
        rw [zwegersRTerm_def]; rfl
      rw [hrt, zwegersRTerm_eq_PTerm_of_large hτ hu hn_abs]
      exact norm_zwegersPTerm_le j hm hτ u n
    have hcoeff : ‖4 * π * I * (m : ℂ) * ((n : ℂ) + (j : ℂ) / (2 * m))‖ ≤
        4 * π * m * (|(n : ℝ)| + |j / (2 * m)|) := by
      rw [show (4 * π * I * (m : ℂ) * ((n : ℂ) + (j : ℂ) / (2 * m))) =
          I * ((4 * π * m : ℝ) : ℂ) * (((n : ℝ) + j / (2 * m) : ℝ) : ℂ) by push_cast; ring,
        norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ 4 * π * m), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    rw [norm_smul, norm_smul, norm_mul]
    calc
      ‖zwegersRCoef j m τ n u‖ *
          (‖4 * π * I * ↑m * (↑n + ↑j / (2 * ↑m))‖ * ‖zwegersRExp j m τ n u‖ *
            ‖(1 : ℂ →L[ℂ] ℂ).restrictScalars ℝ‖)
        ≤ ‖zwegersRCoef j m τ n u‖ *
            (4 * π * m * (|(n : ℝ)| + |j / (2 * m)|) * ‖zwegersRExp j m τ n u‖ * 1) := by
          gcongr
      _ = 4 * π * m * (|(n : ℝ)| + |j / (2 * m)|) *
          (‖zwegersRCoef j m τ n u‖ * ‖zwegersRExp j m τ n u‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
  have hsum_le : ‖zwegersRDeriv j m τ n u‖ ≤
      (2 * Real.sqrt (4 * m * τ.im) / τ.im +
        4 * π * m * (|(n : ℝ)| + |j / (2 * m)|)) * Real.exp (-2 * π * m * τ.im * x ^ 2) := by
    have htri : ‖zwegersRDeriv j m τ n u‖ ≤
        ‖zwegersRExp j m τ n u •
            (((2 * Real.sqrt (4 * m * τ.im) / τ.im *
              Real.exp (-4 * π * m * τ.im * x ^ 2) : ℝ) : ℂ) •
              (Complex.ofRealCLM.comp Complex.imCLM))‖ +
          ‖zwegersRCoef j m τ n u •
            ((4 * π * I * m * ((n : ℂ) + j / (2 * m)) * zwegersRExp j m τ n u) •
              (1 : ℂ →L[ℂ] ℂ).restrictScalars ℝ)‖ :=
      norm_add_le _ _
    have h12 : ‖zwegersRDeriv j m τ n u‖ ≤
        (2 * Real.sqrt (4 * m * τ.im) / τ.im) * Real.exp (-2 * π * m * τ.im * x ^ 2) +
          4 * π * m * (|(n : ℝ)| + |j / (2 * m)|) * Real.exp (-2 * π * m * τ.im * x ^ 2) :=
      htri.trans (add_le_add ht1 ht2)
    linarith [h12]
  have hlin : 2 * Real.sqrt (4 * m * τ.im) / τ.im +
      4 * π * m * (|(n : ℝ)| + |j / (2 * m)|) ≤ B * (|(n : ℝ)| + D) := by
    have h1 : (1 : ℝ) ≤ D := le_max_left _ _
    have h2 : |j / (2 * m)| ≤ D := le_max_right _ _
    have hn0 : 0 ≤ |(n : ℝ)| := abs_nonneg _
    have hsqrt0 : 0 ≤ 2 * Real.sqrt (4 * m * τ.im) / τ.im := by positivity
    have hpi0 : 0 ≤ 4 * π * m := by positivity
    dsimp [B]
    nlinarith
  calc
    ‖zwegersRDeriv j m τ n u‖
      ≤ (2 * Real.sqrt (4 * m * τ.im) / τ.im +
          4 * π * m * (|(n : ℝ)| + |j / (2 * m)|)) * Real.exp (-2 * π * m * τ.im * x ^ 2) :=
        hsum_le
    _ ≤ (B * (|(n : ℝ)| + D)) *
          Real.exp (-2 * π * m * τ.im * (n : ℝ) ^ 2 + C * |(n : ℝ)|) :=
        mul_le_mul hlin hquad (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- Exact Wirtinger $\bar\partial_u$ derivative of $u \mapsto R_{j,m}(\tau, u)$. -/
theorem antiPart_zwegersR (j : ℝ) {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (u₀ : ℂ) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (zwegersR j m τ) L u₀ ∧
      antiPart L = I * (Real.sqrt (4 * m / τ.im) : ℂ) *
        Real.exp (-4 * π * m * u₀.im ^ 2 / τ.im) *
        thetaPlus j m (-conj τ) (2 * conj u₀) := by
  obtain ⟨N₀, B, C, D, hB, hD, hbound⟩ := norm_zwegersRDeriv_tail_le j hm hτ u₀
  let S : Finset ℤ := Finset.Icc (-N₀ : ℤ) N₀
  let maj : ℤ → ℝ := fun n ↦
    B * ((|(n : ℝ)| + D) * Real.exp (-2 * π * m * τ.im * (n : ℝ) ^ 2 + C * |(n : ℝ)|))
  have hmaj : Summable maj := by
    simpa [maj, neg_mul] using
      (summable_exp_mul_quad_abs (by positivity : 0 < 2 * π * m * τ.im) C D hD).mul_left B
  have hderiv_maj : ∀ n : ℤ, ∀ u ∈ Metric.ball u₀ 1,
      ‖if n ∈ S then (0 : ℂ →L[ℝ] ℂ) else zwegersRDeriv j m τ n u‖ ≤ maj n := by
    intro n u hu
    by_cases hn : n ∈ S
    · simp only [hn, ↓reduceIte, norm_zero]
      exact mul_nonneg hB (mul_nonneg (by positivity) (Real.exp_pos _).le)
    · simp only [hn, ↓reduceIte]; exact hbound n hn u hu
  have htail_deriv : HasFDerivAt
      (fun u ↦ ∑' n : ℤ, if n ∈ S then 0 else zwegersRTerm j m τ u n)
      (∑' n : ℤ, if n ∈ S then (0 : ℂ →L[ℝ] ℂ) else zwegersRDeriv j m τ n u₀) u₀ := by
    refine hasFDerivAt_tsum_of_isPreconnected hmaj Metric.isOpen_ball
      (convex_ball u₀ 1).isPreconnected (fun n u _ ↦ ?_) hderiv_maj
      (Metric.mem_ball_self zero_lt_one) ?_ (Metric.mem_ball_self zero_lt_one)
    · by_cases hn : n ∈ S
      · simp only [hn, ↓reduceIte]; exact hasFDerivAt_const 0 u
      · simp only [hn, ↓reduceIte]; exact hasFDerivAt_zwegersRTerm j hm hτ n u
    · refine ((summable_zwegersRTerm j hm hτ u₀).norm.of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)).of_norm
      by_cases hn : n ∈ S <;> simp [hn]
  have hfin_deriv : HasFDerivAt
      (fun u ↦ ∑ n ∈ S, zwegersRTerm j m τ u n)
      (∑ n ∈ S, zwegersRDeriv j m τ n u₀) u₀ :=
    HasFDerivAt.fun_sum fun n _ ↦ hasFDerivAt_zwegersRTerm j hm hτ n u₀
  have hsum_R : (fun u ↦ zwegersR j m τ u) =
      fun u ↦ (∑ n ∈ S, zwegersRTerm j m τ u n) +
        ∑' n : ℤ, if n ∈ S then 0 else zwegersRTerm j m τ u n := by
    ext u
    have hs := summable_zwegersRTerm j hm hτ u
    let f1 : ℤ → ℂ := fun n ↦ if n ∈ S then zwegersRTerm j m τ u n else 0
    let f2 : ℤ → ℂ := fun n ↦ if n ∈ S then 0 else zwegersRTerm j m τ u n
    have hf1 : Summable f1 := summable_of_ne_finset_zero (s := S) fun n hn ↦ by simp [f1, hn]
    have hf2 : Summable f2 := (show f2 = fun n ↦ zwegersRTerm j m τ u n - f1 n from
      funext fun n ↦ by dsimp [f1, f2]; split_ifs <;> ring) ▸ hs.sub hf1
    have h1 : (∑' n : ℤ, f1 n) = ∑ n ∈ S, zwegersRTerm j m τ u n := by
      rw [tsum_eq_sum (s := S) fun n hn ↦ by simp [f1, hn]]
      exact Finset.sum_congr rfl fun n hn ↦ by simp [f1, hn]
    have hadd : (fun n ↦ f1 n + f2 n) = fun n ↦ zwegersRTerm j m τ u n := funext fun n ↦ by
      dsimp [f1, f2]; split_ifs <;> ring
    rw [zwegersR_def]
    nth_rw 1 [← hadd]
    rw [hf1.tsum_add hf2, h1]
  have hsD : Summable (fun n : ℤ ↦ zwegersRDeriv j m τ n u₀) := by
    let corr : ℤ → ℝ := fun n ↦ if n ∈ S then ‖zwegersRDeriv j m τ n u₀‖ else 0
    have hcorr : Summable corr := summable_of_ne_finset_zero (s := S) fun n hn ↦ by simp [corr, hn]
    refine (hmaj.add hcorr).of_norm_bounded fun n ↦ ?_
    by_cases hn : n ∈ S
    · simp only [corr, hn, ↓reduceIte]
      have : 0 ≤ maj n := mul_nonneg hB (mul_nonneg (by positivity) (Real.exp_pos _).le)
      linarith
    · simp only [corr, hn, ↓reduceIte, add_zero]
      exact hbound n hn u₀ (Metric.mem_ball_self zero_lt_one)
  have hsum_D : (∑ n ∈ S, zwegersRDeriv j m τ n u₀) +
      (∑' n : ℤ, if n ∈ S then (0 : ℂ →L[ℝ] ℂ) else zwegersRDeriv j m τ n u₀) =
      ∑' n : ℤ, zwegersRDeriv j m τ n u₀ := by
    let d1 : ℤ → (ℂ →L[ℝ] ℂ) := fun n ↦ if n ∈ S then zwegersRDeriv j m τ n u₀ else 0
    let d2 : ℤ → (ℂ →L[ℝ] ℂ) := fun n ↦ if n ∈ S then 0 else zwegersRDeriv j m τ n u₀
    have hd1 : Summable d1 := summable_of_ne_finset_zero (s := S) fun n hn ↦ by simp [d1, hn]
    have hd2 : Summable d2 := (show d2 = fun n ↦ zwegersRDeriv j m τ n u₀ - d1 n from
      funext fun n ↦ by dsimp [d1, d2]; split_ifs <;> simp) ▸ hsD.sub hd1
    have h1 : (∑' n : ℤ, d1 n) = ∑ n ∈ S, zwegersRDeriv j m τ n u₀ := by
      rw [tsum_eq_sum (s := S) fun n hn ↦ by simp [d1, hn]]
      exact Finset.sum_congr rfl fun n hn ↦ by simp [d1, hn]
    have hadd : (fun n ↦ d1 n + d2 n) = fun n ↦ zwegersRDeriv j m τ n u₀ := funext fun n ↦ by
      dsimp [d1, d2]; split_ifs <;> simp
    rw [← h1, ← hd1.tsum_add hd2, hadd]
  refine ⟨∑' n : ℤ, zwegersRDeriv j m τ n u₀, ?_, ?_⟩
  · change HasFDerivAt (fun u ↦ zwegersR j m τ u) _ u₀
    rw [hsum_R, ← hsum_D]; exact hfin_deriv.add htail_deriv
  · change antiPartCLM (∑' n : ℤ, zwegersRDeriv j m τ n u₀) = _
    rw [antiPartCLM.map_tsum hsD]
    have hterm : ∀ n : ℤ, antiPartCLM (zwegersRDeriv j m τ n u₀) =
        I * (Real.sqrt (4 * m / τ.im) : ℂ) * Real.exp (-4 * π * m * u₀.im ^ 2 / τ.im) *
          thetaPlusTerm j m (-conj τ) (2 * conj u₀) n := fun n ↦
      antiPart_zwegersRDeriv j hm hτ n u₀
    simp_rw [hterm, tsum_mul_left, thetaPlus_def]

end Papers.arxiv_2210_02280
