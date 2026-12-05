module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Aserrar, Abdellatif Chahbi,
   Elhoucien Elqorachi, "A variant of Wilson's functional equation on semigroups",
   arXiv:2210.09939 (v1), https://arxiv.org/abs/2210.09939. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_09939.AffineCarrier
public import Papers.arxiv_2210_09939.Classification
public import Papers.arxiv_2210_09939.ComplexHeisenbergCarriers

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section 4 Solution Classifications on the `(ax + b)` and `(ℂ, +)` Groups

This module formalizes Examples 4.1 and 4.2 of Aserrar, Chahbi, and Elqorachi (*A variant of
Wilson's functional equation on semigroups*, `arXiv:2210.09939v1`,
`youssef2.tex`, lines 436–497), proving continuity of the carrier
automorphisms `Papers.arxiv_2210_09939.affPosSigma` and
`Papers.arxiv_2210_09939.complexDoubleAut`, automatic nonvanishing of `g` on monoids when
`μ = 1` and `f ≠ 0`, and classifying nonzero continuous solutions `(f, g)` of
`Papers.arxiv_2210_09939.IsWilsonVariant σ 1 f g` on
`Papers.arxiv_2210_09939.affPosSubgroup` and `Multiplicative ℂ`.

## Main declarations

- **Automorphism continuity and monoid nonvanishing**:
  `Papers.arxiv_2210_09939.continuous_affPosSigma`,
  `Papers.arxiv_2210_09939.continuous_complexDoubleAut`,
  `Papers.arxiv_2210_09939.ne_zero_right_of_isWilsonVariant_monoid`,
  `Papers.arxiv_2210_09939.eq_zero_of_forall_cexp_mul_ofReal_eq_one`.
- **Example 4.1 (`affPosSubgroup`)**:
  `Papers.arxiv_2210_09939.affPos_continuous_right_of_isWilsonVariant`,
  `Papers.arxiv_2210_09939.affPos_isWilsonVariant_iff_of_continuous`.
- **Example 4.2 (`Multiplicative ℂ`)**:
  `Papers.arxiv_2210_09939.cexp_add_conj_eq_one_iff`,
  `Papers.arxiv_2210_09939.multiplicativeℂ_continuous_right_of_isWilsonVariant`,
  `Papers.arxiv_2210_09939.multiplicativeℂ_isWilsonVariant_iff_of_continuous`,
  `Papers.arxiv_2210_09939.multiplicativeℂ_isWilsonVariant_holomorphic`.

## Source correspondence

- `youssef2.tex` (`arXiv:2210.09939v1`, Section 4, lines 436–497):
  - Example 4.1 (lines 438–483): `Papers.arxiv_2210_09939.continuous_affPosSigma`,
    `Papers.arxiv_2210_09939.affPos_continuous_right_of_isWilsonVariant`,
    `Papers.arxiv_2210_09939.affPos_isWilsonVariant_iff_of_continuous`.
  - Example 4.2 (lines 484–497): `Papers.arxiv_2210_09939.continuous_complexDoubleAut`,
    `Papers.arxiv_2210_09939.cexp_add_conj_eq_one_iff`,
    `Papers.arxiv_2210_09939.multiplicativeℂ_continuous_right_of_isWilsonVariant`,
    `Papers.arxiv_2210_09939.multiplicativeℂ_isWilsonVariant_iff_of_continuous`,
    `Papers.arxiv_2210_09939.multiplicativeℂ_isWilsonVariant_holomorphic`.

## Formalization Notes

- **Example 4.2 (`youssef2.tex`, lines 487–496)**: the paper restricts continuous characters of
  `(ℂ, +)` to holomorphic exponentials `z ↦ exp (a * z)` and nonzero continuous solutions to
  `(α * exp (a * z), (exp (a * z) + exp (2 * a * z)) / 2)`, omitting the anti-holomorphic term
  `b * starRingEnd ℂ z` in the exponent (see `Papers/arxiv_2210_09939/ErrataAlgebraic.lean` for
  explicit counterexamples).
  `Papers.arxiv_2210_09939.multiplicativeℂ_isWilsonVariant_iff_of_continuous` gives the repaired
  full classification, while
  `Papers.arxiv_2210_09939.multiplicativeℂ_isWilsonVariant_holomorphic` verifies the paper's
  `b = 0` holomorphic subfamily.
-/

@[expose] public section

namespace Papers.arxiv_2210_09939

section AutomorphismAndMonoidLemmas

/-- The automorphism `Papers.arxiv_2210_09939.affPosSigma` on
`Papers.arxiv_2210_09939.affPosSubgroup` is continuous. -/
theorem continuous_affPosSigma :
    Continuous (affPosSigma : affPosSubgroup → affPosSubgroup) := by
  have hformula :
      (affPosSigma : affPosSubgroup → affPosSubgroup) = fun g : affPosSubgroup ↦
        affPosMat
          (((g : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
          (mem_affPosSubgroup_iff.mp g.2).1
          (2 * ((g : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1) := by
    funext g
    conv_lhs => rw [← affPosMat_eta g, affPosSigma_apply]
  rw [hformula]
  have hpair :
      Continuous (fun g : affPosSubgroup ↦
        ((⟨((g : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0,
            (mem_affPosSubgroup_iff.mp g.2).1⟩ : { a : ℝ // 0 < a }),
          2 * ((g : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1)) :=
    (Continuous.subtype_mk continuous_affPosEntry00 _).prodMk
      (continuous_const.mul continuous_affPosEntry01)
  exact continuous_affPosMat.comp hpair

/-- The doubling automorphism `Papers.arxiv_2210_09939.complexDoubleAut` on `Multiplicative ℂ`
is continuous. -/
theorem continuous_complexDoubleAut :
    Continuous (complexDoubleAut : Multiplicative ℂ → Multiplicative ℂ) := by
  rw [continuous_multiplicativeℂ_iff]
  have hfun : (fun z : ℂ ↦ complexDoubleAut (Multiplicative.ofAdd z)) =
      fun z : ℂ ↦ Multiplicative.ofAdd (2 * z) := funext complexDoubleAut_apply
  rw [hfun]
  exact continuous_ofAdd.comp (continuous_const.mul continuous_id)

/-- On a monoid `M` with automorphism `σ : M ≃* M` and trivial weight `μ = 1`, any solution
`(f, g)` of `Papers.arxiv_2210_09939.IsWilsonVariant σ 1 f g` with `f ≠ 0` satisfies
`g ≠ 0`. -/
theorem ne_zero_right_of_isWilsonVariant_monoid {M : Type*} [Monoid M] {σ : M ≃* M}
    {f g : M → ℂ} (hfg : IsWilsonVariant σ (1 : M →ₙ* ℂ) f g) (hf : f ≠ 0) : g ≠ 0 := by
  intro hg0
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
  have h := hfg x 1
  have hμ : (1 : M →ₙ* ℂ) 1 = 1 := rfl
  have hg1 : g 1 = 0 := congrFun hg0 1
  rw [mul_one, hμ, one_mul, σ.map_one, one_mul, hg1, mul_zero] at h
  have h2x : (2 : ℂ) * f x = 0 := by linear_combination h
  exact hx ((mul_eq_zero.mp h2x).resolve_left two_ne_zero)

/-- If `Complex.exp (c * (y : ℂ)) = 1` for all `y : ℝ`, then `c = 0` (differentiating at `0`). -/
theorem eq_zero_of_forall_cexp_mul_ofReal_eq_one {c : ℂ}
    (h : ∀ y : ℝ, Complex.exp (c * (y : ℂ)) = 1) : c = 0 := by
  have hderiv1 : HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ))) c 0 := by
    have h0 := ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul c).cexp
    simpa [mul_zero, Complex.exp_zero] using h0
  have hderiv2 : HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ))) 0 0 := by
    have heq : (fun y : ℝ ↦ Complex.exp (c * (y : ℂ))) = fun _ : ℝ ↦ (1 : ℂ) := funext h
    rw [heq]
    exact hasDerivAt_const (0 : ℝ) (1 : ℂ)
  exact hderiv1.unique hderiv2

end AutomorphismAndMonoidLemmas

section Example1AffPos

/-- On the `(ax + b)` group `Papers.arxiv_2210_09939.affPosSubgroup` with automorphism
`Papers.arxiv_2210_09939.affPosSigma` and `μ = 1`, continuity and nonvanishing of `f` imply
continuity of `g` for any solution `(f, g)` of `Papers.arxiv_2210_09939.IsWilsonVariant`. -/
theorem affPos_continuous_right_of_isWilsonVariant {f g : affPosSubgroup → ℂ}
    (hfg : IsWilsonVariant affPosSigma (1 : affPosSubgroup →ₙ* ℂ) f g)
    (hf_cont : Continuous f) (hf_ne : f ≠ 0) : Continuous g :=
  continuous_right_of_isWilsonVariant hfg hf_ne continuous_affPosSigma continuous_const hf_cont

/-- Classification of nonzero continuous solutions `(f, g)` of
`Papers.arxiv_2210_09939.IsWilsonVariant` on the `(ax + b)` group
`Papers.arxiv_2210_09939.affPosSubgroup` with non-involutive automorphism
`Papers.arxiv_2210_09939.affPosSigma` and `μ = 1`: `f` and `g` satisfy the functional equation
if and only if `f (affPosMat a ha b) = α * (a : ℂ) ^ lam` and
`g (affPosMat a ha b) = (a : ℂ) ^ lam` for some `α ≠ 0` and `lam : ℂ`. -/
theorem affPos_isWilsonVariant_iff_of_continuous {f g : affPosSubgroup → ℂ}
    (hf_cont : Continuous f) (hf_ne : f ≠ 0) :
    IsWilsonVariant affPosSigma (1 : affPosSubgroup →ₙ* ℂ) f g ↔
      ∃ α lam : ℂ, α ≠ 0 ∧
        (∀ (a : ℝ) (ha : 0 < a) (b : ℝ), f (affPosMat a ha b) = α * (a : ℂ) ^ lam) ∧
        (∀ (a : ℝ) (ha : 0 < a) (b : ℝ), g (affPosMat a ha b) = (a : ℂ) ^ lam) := by
  classical
  constructor
  · intro hfg
    have hg_ne : g ≠ 0 := ne_zero_right_of_isWilsonVariant_monoid hfg hf_ne
    have hμ : ∀ x : affPosSubgroup, (1 : affPosSubgroup →ₙ* ℂ) (x * affPosSigma x) = 1 :=
      fun _ ↦ rfl
    rcases (continuous_classification_of_isWilsonVariant hμ continuous_affPosSigma
      continuous_const hfg hf_ne hg_ne hf_cont).2 with
      ⟨χ, α, β, hχ, hχ_ne, _, hstar_ne, _, _, _, hχ_cont, _⟩ |
      ⟨χ, hχ, c, A, ρ, hχ_ne, hA, _, hA_σ, hcAρ, _, hg_eq, hf_eq, _, _, hχ_cont, _, hA_cont, _⟩
    · obtain ⟨lam, hlam⟩ := (affPos_isMultiplicative_iff_of_continuous hχ_cont hχ_ne).mp hχ
      exfalso
      apply hstar_ne
      ext x
      rw [← affPosMat_eta x, wilsonStar_apply, affPosSigma_apply]
      have hμx : (1 : affPosSubgroup →ₙ* ℂ)
          (affPosMat
            (((x : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
            (mem_affPosSubgroup_iff.mp x.2).1
            (((x : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1)) = 1 :=
        rfl
      rw [hμx, one_mul, hlam, hlam]
    · obtain ⟨lam, hlam⟩ := (affPos_isMultiplicative_iff_of_continuous hχ_cont hχ_ne).mp hχ
      have hx_not : ∀ x : affPosSubgroup, x ∉ zeroIdeal χ := by
        intro x hxI
        rw [mem_zeroIdeal_iff, ← affPosMat_eta x, hlam,
          ofReal_cpow_eq_cexp_mul_log (mem_affPosSubgroup_iff.mp x.2).1] at hxI
        exact Complex.exp_ne_zero _ hxI
      have hρ0 : ρ = 0 := by
        ext p
        exact absurd (primeLayer_subset_zeroIdeal χ p.2) (hx_not p.1)
      let A' : affPosSubgroup → ℂ := fun x ↦ A ⟨x, hx_not x⟩
      have hA'_add : IsMulAdditive A' := fun x y ↦ hA ⟨x, hx_not x⟩ ⟨y, hx_not y⟩
      have hA'_cont : Continuous A' := hA_cont.comp (Continuous.subtype_mk continuous_id _)
      obtain ⟨d, hd⟩ := (affPos_isMulAdditive_iff_of_continuous hA'_cont).mp hA'_add
      have hA2 : A' (affPosSigma (affPosMat 2 two_pos 0)) = -A' (affPosMat 2 two_pos 0) :=
        hA_σ (affPosMat 2 two_pos 0) (hx_not _) (hx_not _)
      have hsigma2 : affPosSigma (affPosMat 2 two_pos 0) = affPosMat 2 two_pos 0 := by
        rw [affPosSigma_apply, mul_zero]
      rw [hsigma2] at hA2
      have h2d : 2 * (d * (Real.log 2 : ℂ)) = 0 := by
        have hval := hd 2 two_pos 0
        dsimp only [A'] at hA2 hval
        linear_combination hA2 - 2 * hval
      have hlog2_ne : (Real.log 2 : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]
        exact (Real.log_pos one_lt_two).ne'
      have hd0 : d = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp h2d).resolve_left two_ne_zero)).resolve_right hlog2_ne
      have hA0 : A = 0 := by
        ext u
        have hval := hd
          (((u.1 : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
          (mem_affPosSubgroup_iff.mp u.1.2).1
          (((u.1 : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1)
        rw [affPosMat_eta u.1] at hval
        dsimp only [A'] at hval
        rw [hd0, zero_mul] at hval
        exact hval
      have hc0 : c ≠ 0 := by
        rcases hcAρ with hc | hA' | hρ'
        · exact hc
        · exact absurd hA0 hA'
        · exact absurd hρ0 hρ'
      refine ⟨c, lam, hc0, fun a ha b ↦ ?_, fun a ha b ↦ ?_⟩
      · have hfx := hf_eq (affPosMat a ha b)
        simp only [dite_eq_left (hx_not (affPosMat a ha b)), hA0, Pi.zero_apply, add_zero,
          hlam a ha b] at hfx
        rw [hfx, mul_comm]
      · rw [hg_eq, hlam a ha b]
  · rintro ⟨α, lam, _, hf_eq, hg_eq⟩ x y
    have hx00 : 0 < ((x : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 :=
      (mem_affPosSubgroup_iff.mp x.2).1
    have hy00 : 0 < ((y : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 :=
      (mem_affPosSubgroup_iff.mp y.2).1
    conv_lhs => rw [← affPosMat_eta x, ← affPosMat_eta y]
    conv_rhs => rw [← affPosMat_eta x, ← affPosMat_eta y]
    have hμy : (1 : affPosSubgroup →ₙ* ℂ)
        (affPosMat
          (((y : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) hy00
          (((y : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1)) = 1 :=
      rfl
    have hxy_cpow :
        ((((x : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 *
            ((y : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℝ) : ℂ) ^
          lam =
        ((((x : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℝ) : ℂ) ^
            lam *
          ((((y : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℝ) : ℂ) ^
            lam := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx00.le hy00.le lam]
    have hyx_cpow :
        ((((y : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 *
            ((x : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℝ) : ℂ) ^
          lam =
        ((((x : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℝ) : ℂ) ^
            lam *
          ((((y : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℝ) : ℂ) ^
            lam := by
      rw [mul_comm, hxy_cpow]
    rw [hμy, one_mul, affPosSigma_apply, affPosMat_mul, affPosMat_mul, hf_eq, hf_eq, hf_eq, hg_eq,
      hxy_cpow, hyx_cpow]
    ring

end Example1AffPos

section Example2ComplexAdditive

/-- An exponential character `z ↦ Complex.exp (a * z + b * starRingEnd ℂ z)` on `ℂ` is
identically `1` if and only if `a = 0` and `b = 0`. -/
theorem cexp_add_conj_eq_one_iff (a b : ℂ) :
    (∀ z : ℂ, Complex.exp (a * z + b * starRingEnd ℂ z) = 1) ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h1 : ∀ t : ℝ, Complex.exp ((a + b) * (t : ℂ)) = 1 := fun t ↦ by
      have ht := h (t : ℂ)
      rw [Complex.conj_ofReal] at ht
      simpa only [← add_mul] using ht
    have h2 : ∀ t : ℝ, Complex.exp (((a - b) * Complex.I) * (t : ℂ)) = 1 := fun t ↦ by
      have ht := h ((t : ℂ) * Complex.I)
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I] at ht
      have heq : a * ((t : ℂ) * Complex.I) + b * ((t : ℂ) * -Complex.I) =
          ((a - b) * Complex.I) * (t : ℂ) := by ring
      rwa [heq] at ht
    have hab : a + b = 0 := eq_zero_of_forall_cexp_mul_ofReal_eq_one h1
    have hsubI : (a - b) * Complex.I = 0 := eq_zero_of_forall_cexp_mul_ofReal_eq_one h2
    have hsub : a - b = 0 := (mul_eq_zero.mp hsubI).resolve_right Complex.I_ne_zero
    exact ⟨by linear_combination (hab + hsub) / 2, by linear_combination (hab - hsub) / 2⟩
  · rintro ⟨rfl, rfl⟩ z
    simp

/-- On `(ℂ, +)` (realized multiplicatively as `Multiplicative ℂ`) with doubling automorphism
`Papers.arxiv_2210_09939.complexDoubleAut` and `μ = 1`, continuity and nonvanishing of `f` imply
continuity of `g` for any solution `(f, g)` of `Papers.arxiv_2210_09939.IsWilsonVariant`. -/
theorem multiplicativeℂ_continuous_right_of_isWilsonVariant {f g : Multiplicative ℂ → ℂ}
    (hfg : IsWilsonVariant complexDoubleAut (1 : Multiplicative ℂ →ₙ* ℂ) f g)
    (hf_cont : Continuous f) (hf_ne : f ≠ 0) : Continuous g :=
  continuous_right_of_isWilsonVariant hfg hf_ne continuous_complexDoubleAut continuous_const hf_cont

/-- Repaired full classification of nonzero continuous solutions `(f, g)` of
`Papers.arxiv_2210_09939.IsWilsonVariant` on `(ℂ, +)` (via `Multiplicative ℂ`) with
`Papers.arxiv_2210_09939.complexDoubleAut` and `μ = 1`: `(f, g)` is a solution if and only if
`f (Multiplicative.ofAdd z) = α * Complex.exp (a * z + b * starRingEnd ℂ z)` and
`g (Multiplicative.ofAdd z) = (Complex.exp (a * z + b * starRingEnd ℂ z) +`
`Complex.exp (2 * (a * z + b * starRingEnd ℂ z))) / 2` for some `α ≠ 0` and `a, b : ℂ`. -/
theorem multiplicativeℂ_isWilsonVariant_iff_of_continuous {f g : Multiplicative ℂ → ℂ}
    (hf_cont : Continuous f) (hf_ne : f ≠ 0) :
    IsWilsonVariant complexDoubleAut (1 : Multiplicative ℂ →ₙ* ℂ) f g ↔
      ∃ α a b : ℂ, α ≠ 0 ∧
        (∀ z : ℂ, f (Multiplicative.ofAdd z) = α * Complex.exp (a * z + b * starRingEnd ℂ z)) ∧
        (∀ z : ℂ, g (Multiplicative.ofAdd z) =
          (Complex.exp (a * z + b * starRingEnd ℂ z) +
            Complex.exp (2 * (a * z + b * starRingEnd ℂ z))) / 2) := by
  classical
  constructor
  · intro hfg
    have hg_ne : g ≠ 0 := ne_zero_right_of_isWilsonVariant_monoid hfg hf_ne
    have hμ : ∀ x : Multiplicative ℂ, (1 : Multiplicative ℂ →ₙ* ℂ) (x * complexDoubleAut x) = 1 :=
      fun _ ↦ rfl
    rcases (continuous_classification_of_isWilsonVariant hμ continuous_complexDoubleAut
      continuous_const hfg hf_ne hg_ne hf_cont).2 with
      ⟨χ, α, β, hχ, hχ_ne, hαβ, hstar_ne, hσ2, hf_eq, hg_eq, hχ_cont, _⟩ |
      ⟨χ, hχ, c, A, ρ, hχ_ne, hA, hχ_star, hA_σ, hcAρ, _, hg_eq, hf_eq, _, _, hχ_cont, _, _, _⟩
    · obtain ⟨a, b, hab⟩ := (multiplicativeℂ_isMultiplicative_iff_of_continuous hχ_cont hχ_ne).mp hχ
      have hβ0 : β = 0 := by
        by_contra hβ
        have h4 : ∀ z : ℂ, Complex.exp ((3 * a) * z + (3 * b) * starRingEnd ℂ z) = 1 := by
          intro z
          have hσz := hσ2 hβ (Multiplicative.ofAdd z)
          rw [complexDoubleAut_apply, complexDoubleAut_apply, hab, hab] at hσz
          have harg4 : a * (2 * (2 * z)) + b * starRingEnd ℂ (2 * (2 * z)) =
              (3 * a) * z + (3 * b) * starRingEnd ℂ z + (a * z + b * starRingEnd ℂ z) := by
            rw [map_mul, map_mul, map_ofNat]
            ring
          rw [harg4, Complex.exp_add] at hσz
          have hmul : Complex.exp ((3 * a) * z + (3 * b) * starRingEnd ℂ z) *
              Complex.exp (a * z + b * starRingEnd ℂ z) =
              1 * Complex.exp (a * z + b * starRingEnd ℂ z) := by
            rw [one_mul]
            exact hσz
          exact mul_right_cancel₀ (Complex.exp_ne_zero _) hmul
        obtain ⟨ha0, hb0⟩ := (cexp_add_conj_eq_one_iff (3 * a) (3 * b)).mp h4
        have ha : a = 0 := (mul_eq_zero.mp ha0).resolve_left (by norm_num)
        have hb : b = 0 := (mul_eq_zero.mp hb0).resolve_left (by norm_num)
        apply hstar_ne
        ext x
        rw [← ofAdd_toAdd x, wilsonStar_apply, complexDoubleAut_apply]
        have hμx : (1 : Multiplicative ℂ →ₙ* ℂ)
            (Multiplicative.ofAdd (Multiplicative.toAdd x)) = 1 := rfl
        rw [hμx, one_mul, hab, hab, ha, hb]
        simp
      have hα0 : α ≠ 0 := hαβ.resolve_right (not_not.mpr hβ0)
      refine ⟨α, a, b, hα0, fun z ↦ ?_, fun z ↦ ?_⟩
      · rw [hf_eq, hβ0, zero_mul, add_zero, hab z]
      · rw [hg_eq, wilsonStar_apply, complexDoubleAut_apply]
        have hμz : (1 : Multiplicative ℂ →ₙ* ℂ) (Multiplicative.ofAdd z) = 1 := rfl
        rw [hμz, one_mul, hab z, hab (2 * z), map_mul, map_ofNat]
        have h2arg : a * (2 * z) + b * (2 * starRingEnd ℂ z) =
            2 * (a * z + b * starRingEnd ℂ z) := by ring
        rw [h2arg]
    · obtain ⟨a, b, hab⟩ := (multiplicativeℂ_isMultiplicative_iff_of_continuous hχ_cont hχ_ne).mp hχ
      have h1_all : ∀ z : ℂ, Complex.exp (a * z + b * starRingEnd ℂ z) = 1 := by
        intro z
        have hz := congrFun hχ_star (Multiplicative.ofAdd z)
        rw [wilsonStar_apply, complexDoubleAut_apply] at hz
        have hμz : (1 : Multiplicative ℂ →ₙ* ℂ) (Multiplicative.ofAdd z) = 1 := rfl
        rw [hμz, one_mul, hab (2 * z), hab z, map_mul, map_ofNat] at hz
        have harg2 : a * (2 * z) + b * (2 * starRingEnd ℂ z) =
            (a * z + b * starRingEnd ℂ z) + (a * z + b * starRingEnd ℂ z) := by ring
        rw [harg2, Complex.exp_add] at hz
        have hmul : Complex.exp (a * z + b * starRingEnd ℂ z) *
            Complex.exp (a * z + b * starRingEnd ℂ z) =
            1 * Complex.exp (a * z + b * starRingEnd ℂ z) := by
          rw [one_mul]
          exact hz
        exact mul_right_cancel₀ (Complex.exp_ne_zero _) hmul
      obtain ⟨ha0, hb0⟩ := (cexp_add_conj_eq_one_iff a b).mp h1_all
      have hχ1 : ∀ x : Multiplicative ℂ, χ x = 1 := fun x ↦ by
        rw [← ofAdd_toAdd x, hab, ha0, hb0]
        simp
      have hx_not : ∀ x : Multiplicative ℂ, x ∉ zeroIdeal χ := fun x hxI ↦ by
        rw [mem_zeroIdeal_iff, hχ1 x] at hxI
        exact one_ne_zero hxI
      have hρ0 : ρ = 0 := by
        ext p
        exact absurd (primeLayer_subset_zeroIdeal χ p.2) (hx_not p.1)
      have hA0 : A = 0 := by
        ext u
        have hdouble : complexDoubleAut u.1 = u.1 * u.1 := by
          conv_lhs => rw [← ofAdd_toAdd u.1, complexDoubleAut_apply]
          rw [two_mul, ofAdd_add, ofAdd_toAdd]
        have huu : u.1 * u.1 ∉ zeroIdeal χ := hx_not _
        have hadd := hA u u
        have hσ := hA_σ u.1 u.2 (hdouble ▸ huu)
        have hcongr : A ⟨complexDoubleAut u.1, hdouble ▸ huu⟩ = A (u * u) := by
          congr 1
          exact Subtype.ext hdouble
        rw [hcongr, hadd] at hσ
        have h3 : 3 * A u = 0 := by linear_combination hσ
        exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
      have hc0 : c ≠ 0 := by
        rcases hcAρ with hc | hA' | hρ'
        · exact hc
        · exact absurd hA0 hA'
        · exact absurd hρ0 hρ'
      refine ⟨c, 0, 0, hc0, fun z ↦ ?_, fun z ↦ ?_⟩
      · have hfz := hf_eq (Multiplicative.ofAdd z)
        simp only [dite_eq_left (hx_not _), hA0, Pi.zero_apply, add_zero,
          hχ1 (Multiplicative.ofAdd z)] at hfz
        simp [hfz]
      · simp [hg_eq, hχ1 (Multiplicative.ofAdd z)]
  · rintro ⟨α, a, b, _, hf_eq, hg_eq⟩ x y
    conv_lhs => rw [← ofAdd_toAdd x, ← ofAdd_toAdd y]
    conv_rhs => rw [← ofAdd_toAdd x, ← ofAdd_toAdd y]
    have hμy : (1 : Multiplicative ℂ →ₙ* ℂ) (Multiplicative.ofAdd (Multiplicative.toAdd y)) = 1 :=
      rfl
    rw [hμy, one_mul, complexDoubleAut_apply, ← ofAdd_add, ← ofAdd_add,
      add_comm (2 * Multiplicative.toAdd y)]
    rw [hf_eq, hf_eq, hf_eq, hg_eq]
    have h1 : a * (Multiplicative.toAdd x + Multiplicative.toAdd y) +
        b * starRingEnd ℂ (Multiplicative.toAdd x + Multiplicative.toAdd y) =
        (a * Multiplicative.toAdd x + b * starRingEnd ℂ (Multiplicative.toAdd x)) +
          (a * Multiplicative.toAdd y + b * starRingEnd ℂ (Multiplicative.toAdd y)) := by
      rw [map_add]
      ring
    have h2 : a * (Multiplicative.toAdd x + 2 * Multiplicative.toAdd y) +
        b * starRingEnd ℂ (Multiplicative.toAdd x + 2 * Multiplicative.toAdd y) =
        (a * Multiplicative.toAdd x + b * starRingEnd ℂ (Multiplicative.toAdd x)) +
          2 * (a * Multiplicative.toAdd y + b * starRingEnd ℂ (Multiplicative.toAdd y)) := by
      rw [map_add, map_mul, map_ofNat]
      ring
    have hexp1 : Complex.exp (a * (Multiplicative.toAdd x + Multiplicative.toAdd y) +
        b * starRingEnd ℂ (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
        Complex.exp (a * Multiplicative.toAdd x + b * starRingEnd ℂ (Multiplicative.toAdd x)) *
          Complex.exp
            (a * Multiplicative.toAdd y + b * starRingEnd ℂ (Multiplicative.toAdd y)) := by
      rw [h1, Complex.exp_add]
    have hexp2 : Complex.exp (a * (Multiplicative.toAdd x + 2 * Multiplicative.toAdd y) +
        b * starRingEnd ℂ (Multiplicative.toAdd x + 2 * Multiplicative.toAdd y)) =
        Complex.exp (a * Multiplicative.toAdd x + b * starRingEnd ℂ (Multiplicative.toAdd x)) *
          Complex.exp
            (2 * (a * Multiplicative.toAdd y + b * starRingEnd ℂ (Multiplicative.toAdd y))) := by
      rw [h2, Complex.exp_add]
    rw [hexp1, hexp2]
    ring

/-- The holomorphic subfamily (`b = 0`) of nonzero continuous solutions on `(ℂ, +)` (via
`Multiplicative ℂ`) with `Papers.arxiv_2210_09939.complexDoubleAut` and `μ = 1`. -/
theorem multiplicativeℂ_isWilsonVariant_holomorphic {f g : Multiplicative ℂ → ℂ} {α a : ℂ}
    (hα : α ≠ 0)
    (hf : ∀ z : ℂ, f (Multiplicative.ofAdd z) = α * Complex.exp (a * z))
    (hg : ∀ z : ℂ, g (Multiplicative.ofAdd z) =
      (Complex.exp (a * z) + Complex.exp (2 * a * z)) / 2) :
    Continuous f ∧ Continuous g ∧ f ≠ 0 ∧ g ≠ 0 ∧
      IsWilsonVariant complexDoubleAut (1 : Multiplicative ℂ →ₙ* ℂ) f g := by
  have hf_cont : Continuous f := by
    rw [continuous_multiplicativeℂ_iff]
    have hfun : (fun z : ℂ ↦ f (Multiplicative.ofAdd z)) =
        fun z : ℂ ↦ α * Complex.exp (a * z) := funext hf
    rw [hfun]
    exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul continuous_id))
  have hf_ne : f ≠ 0 := by
    intro h0
    have hz := congrFun h0 (Multiplicative.ofAdd 0)
    rw [hf 0] at hz
    simp only [mul_zero, Complex.exp_zero, mul_one, Pi.zero_apply] at hz
    exact hα hz
  have hwilson : IsWilsonVariant complexDoubleAut (1 : Multiplicative ℂ →ₙ* ℂ) f g := by
    rw [multiplicativeℂ_isWilsonVariant_iff_of_continuous hf_cont hf_ne]
    refine ⟨α, a, 0, hα, fun z ↦ ?_, fun z ↦ ?_⟩
    · simp [hf z]
    · simp only [zero_mul, add_zero, hg z]
      have h2a : 2 * (a * z) = 2 * a * z := by ring
      rw [h2a]
  exact ⟨hf_cont, multiplicativeℂ_continuous_right_of_isWilsonVariant hwilson hf_cont hf_ne,
    hf_ne, ne_zero_right_of_isWilsonVariant_monoid hwilson hf_ne, hwilson⟩

end Example2ComplexAdditive

end Papers.arxiv_2210_09939
