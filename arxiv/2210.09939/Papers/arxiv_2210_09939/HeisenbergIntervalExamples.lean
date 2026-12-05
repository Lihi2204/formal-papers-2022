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

public import Papers.arxiv_2210_09939.GroupExamples
public import Papers.arxiv_2210_09939.UnitIntervalCarrier

/-!
# Section 4 Solution Classifications on the Heisenberg Group and Open Unit Interval

This module formalizes Examples 4.3 and 4.4 of Aserrar, Chahbi, and Elqorachi (*A variant of
Wilson's functional equation on semigroups*, `arXiv:2210.09939v1`,
`youssef2.tex`, lines 499–567), proving continuity of
`Papers.arxiv_2210_09939.heisenbergSigma`, automatic nonvanishing of `g` on `((-1, 1), ·)` when
`f ≠ 0`, and classifying nonzero continuous solutions `(f, g)` of
`Papers.arxiv_2210_09939.IsWilsonVariant σ 1 f g` on
`TauCeti.upperUnitriangularGroup (Fin 3) ℝ` and `Papers.arxiv_2210_09939.unitIooSubsemigroup`.

## Main declarations

- **Example 4.3 (`H₃` Heisenberg group)**:
  `Papers.arxiv_2210_09939.continuous_heisenbergSigma`,
  `Papers.arxiv_2210_09939.heisenberg_continuous_right_of_isWilsonVariant`,
  `Papers.arxiv_2210_09939.heisenberg_isWilsonVariant_iff_of_continuous`.
- **Example 4.4 (`((-1, 1), ·)` open unit interval)**:
  `Papers.arxiv_2210_09939.unitIoo_ne_zero_right_of_isWilsonVariant`,
  `Papers.arxiv_2210_09939.unitIoo_continuous_right_of_isWilsonVariant`,
  `Papers.arxiv_2210_09939.unitIoo_branch_eq_cpow`,
  `Papers.arxiv_2210_09939.unitIoo_isWilsonVariant_iff_of_continuous`.

## Source correspondence

- `youssef2.tex` (`arXiv:2210.09939v1`, Section 4, lines 499–567):
  - Example 4.3 (lines 500–545): `Papers.arxiv_2210_09939.continuous_heisenbergSigma`,
    `Papers.arxiv_2210_09939.heisenberg_continuous_right_of_isWilsonVariant`,
    `Papers.arxiv_2210_09939.heisenberg_isWilsonVariant_iff_of_continuous`.
  - Example 4.4 (`\label{ex1}`, lines 546–567):
    `Papers.arxiv_2210_09939.unitIoo_ne_zero_right_of_isWilsonVariant`,
    `Papers.arxiv_2210_09939.unitIoo_continuous_right_of_isWilsonVariant`,
    `Papers.arxiv_2210_09939.unitIoo_branch_eq_cpow`,
    `Papers.arxiv_2210_09939.unitIoo_isWilsonVariant_iff_of_continuous`.

## Formalization Notes

- **Example 4.3 (`youssef2.tex`, line 528)**: in justifying the solution formula, the paper
  writes "`χ ∘ σ² = χ` implies that `χ = e^{ax}`" without tracing the Case (2)/Case (3) split:
  for `χ(x, y, z) = exp (a * x + b * y)`, `χ ∘ σ² = χ` forces `b = 0` and hence `χ^* = χ`, which
  eliminates `β ≠ 0` in Case (2) (since Case (2) requires `χ^* ≠ χ`) and places `b = 0` in
  Case (3) (where `A ∘ σ = -A` forces `A = 0`), merging with the `β = 0` Case (2) branch into
  the unified formula for all `a, b : ℂ` and `α ≠ 0`.
-/

@[expose] public section

namespace Papers.arxiv_2210_09939

section Example3Heisenberg

/-- The automorphism `Papers.arxiv_2210_09939.heisenbergSigma` on
`TauCeti.upperUnitriangularGroup (Fin 3) ℝ` is continuous. -/
theorem continuous_heisenbergSigma :
    Continuous (heisenbergSigma :
      TauCeti.upperUnitriangularGroup (Fin 3) ℝ → TauCeti.upperUnitriangularGroup (Fin 3) ℝ) := by
  have hformula :
      (heisenbergSigma :
        TauCeti.upperUnitriangularGroup (Fin 3) ℝ → TauCeti.upperUnitriangularGroup (Fin 3) ℝ) =
      fun g : TauCeti.upperUnitriangularGroup (Fin 3) ℝ ↦ heisenbergMat
        (((g : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 1)
        (2 * ((g : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 1 2)
        (2 * ((g : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 2) := by
    funext g
    conv_lhs => rw [← heisenbergMat_eta g, heisenbergSigma_apply]
  rw [hformula]
  have htriple :
      Continuous (fun g : TauCeti.upperUnitriangularGroup (Fin 3) ℝ ↦
        (((g : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 1,
          2 * ((g : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 1 2,
          2 * ((g : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 2)) :=
    (continuous_heisenbergEntry 0 1).prodMk
      ((continuous_const.mul (continuous_heisenbergEntry 1 2)).prodMk
        (continuous_const.mul (continuous_heisenbergEntry 0 2)))
  exact continuous_heisenbergMat.comp htriple

/-- On the real `3 × 3` Heisenberg group `TauCeti.upperUnitriangularGroup (Fin 3) ℝ` with
automorphism `Papers.arxiv_2210_09939.heisenbergSigma` and `μ = 1`, continuity and nonvanishing
of `f` imply continuity of `g` for any solution `(f, g)` of
`Papers.arxiv_2210_09939.IsWilsonVariant`. -/
theorem heisenberg_continuous_right_of_isWilsonVariant
    {f g : TauCeti.upperUnitriangularGroup (Fin 3) ℝ → ℂ}
    (hfg : IsWilsonVariant heisenbergSigma
      (1 : TauCeti.upperUnitriangularGroup (Fin 3) ℝ →ₙ* ℂ) f g)
    (hf_cont : Continuous f) (hf_ne : f ≠ 0) : Continuous g :=
  continuous_right_of_isWilsonVariant hfg hf_ne continuous_heisenbergSigma continuous_const hf_cont

private theorem heisenberg_caseThree_additive_eq_zero
    {χ : TauCeti.upperUnitriangularGroup (Fin 3) ℝ → ℂ}
    {hχ : IsMultiplicative χ} {A : nonZeroSubsemigroup χ hχ → ℂ}
    (hA : IsMulAdditive A) (hA_cont : Continuous A)
    (hx_not : ∀ u : TauCeti.upperUnitriangularGroup (Fin 3) ℝ, u ∉ zeroIdeal χ)
    (hA_σ : ∀ (u : TauCeti.upperUnitriangularGroup (Fin 3) ℝ)
      (hu : u ∉ zeroIdeal χ) (hsu : heisenbergSigma u ∉ zeroIdeal χ),
      A ⟨heisenbergSigma u, hsu⟩ = -A ⟨u, hu⟩) :
    A = 0 := by
  let A' : TauCeti.upperUnitriangularGroup (Fin 3) ℝ → ℂ := fun u ↦ A ⟨u, hx_not u⟩
  have hA'_add : IsMulAdditive A' := fun u v ↦ hA ⟨u, hx_not u⟩ ⟨v, hx_not v⟩
  have hA'_cont : Continuous A' := hA_cont.comp (Continuous.subtype_mk continuous_id _)
  obtain ⟨α₁, β₁, hαβ₁⟩ := (heisenberg_isMulAdditive_iff_of_continuous hA'_cont).mp hA'_add
  have hα₁0 : α₁ = 0 := by
    have hσ := hA_σ (heisenbergMat 1 0 0) (hx_not _) (hx_not _)
    rw [heisenbergSigma_apply] at hσ
    have h1 : A' (heisenbergMat 1 (2 * 0) (2 * 0)) = α₁ := by
      rw [hαβ₁]
      simp
    have h2 : A' (heisenbergMat 1 0 0) = α₁ := by
      rw [hαβ₁]
      simp
    dsimp only [A'] at h1 h2
    have h2α : 2 * α₁ = 0 := by linear_combination hσ - h1 - h2
    exact (mul_eq_zero.mp h2α).resolve_left two_ne_zero
  have hβ₁0 : β₁ = 0 := by
    have hσ := hA_σ (heisenbergMat 0 1 0) (hx_not _) (hx_not _)
    rw [heisenbergSigma_apply] at hσ
    have h1 : A' (heisenbergMat 0 (2 * 1) (2 * 0)) = 2 * β₁ := by
      rw [hαβ₁]
      simp
      ring
    have h2 : A' (heisenbergMat 0 1 0) = β₁ := by
      rw [hαβ₁]
      simp
    dsimp only [A'] at h1 h2
    have h3β : 3 * β₁ = 0 := by linear_combination hσ - h1 - h2
    exact (mul_eq_zero.mp h3β).resolve_left (by norm_num)
  ext u
  have hval := hαβ₁
    (((u.1 : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 1)
    (((u.1 : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 1 2)
    (((u.1 : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 2)
  rw [heisenbergMat_eta u.1] at hval
  dsimp only [A'] at hval
  rw [hα₁0, hβ₁0, zero_mul, zero_mul, add_zero] at hval
  exact hval

private theorem heisenberg_isWilsonVariant_of_formula
    {f g : TauCeti.upperUnitriangularGroup (Fin 3) ℝ → ℂ} {α a b : ℂ}
    (hf_eq : ∀ x y z : ℝ, f (heisenbergMat x y z) = α * Complex.exp (a * (x : ℂ) + b * (y : ℂ)))
    (hg_eq : ∀ x y z : ℝ, g (heisenbergMat x y z) =
      (Complex.exp (a * (x : ℂ) + b * (y : ℂ)) +
        Complex.exp (a * (x : ℂ) + 2 * b * (y : ℂ))) / 2) :
    IsWilsonVariant heisenbergSigma (1 : TauCeti.upperUnitriangularGroup (Fin 3) ℝ →ₙ* ℂ) f g := by
  intro u v
  let u₁ : ℝ :=
    ((u : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 1
  let u₂ : ℝ :=
    ((u : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 1 2
  let u₃ : ℝ :=
    ((u : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 2
  let v₁ : ℝ :=
    ((v : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 1
  let v₂ : ℝ :=
    ((v : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 1 2
  let v₃ : ℝ :=
    ((v : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 2
  have hu : u = heisenbergMat u₁ u₂ u₃ := (heisenbergMat_eta u).symm
  have hv : v = heisenbergMat v₁ v₂ v₃ := (heisenbergMat_eta v).symm
  rw [hu, hv]
  have hμv : (1 : TauCeti.upperUnitriangularGroup (Fin 3) ℝ →ₙ* ℂ)
      (heisenbergMat v₁ v₂ v₃) = 1 := rfl
  rw [hμv, one_mul, heisenbergSigma_apply, heisenbergMat_mul, heisenbergMat_mul,
    hf_eq, hf_eq, hf_eq, hg_eq]
  have h1 : a * ((u₁ + v₁ : ℝ) : ℂ) + b * ((u₂ + v₂ : ℝ) : ℂ) =
      (a * (u₁ : ℂ) + b * (u₂ : ℂ)) + (a * (v₁ : ℂ) + b * (v₂ : ℂ)) := by
    push_cast
    ring
  have h2 : a * ((v₁ + u₁ : ℝ) : ℂ) + b * ((2 * v₂ + u₂ : ℝ) : ℂ) =
      (a * (u₁ : ℂ) + b * (u₂ : ℂ)) + (a * (v₁ : ℂ) + 2 * b * (v₂ : ℂ)) := by
    push_cast
    ring
  have hexp1 : Complex.exp (a * ((u₁ + v₁ : ℝ) : ℂ) + b * ((u₂ + v₂ : ℝ) : ℂ)) =
      Complex.exp (a * (u₁ : ℂ) + b * (u₂ : ℂ)) *
        Complex.exp (a * (v₁ : ℂ) + b * (v₂ : ℂ)) := by
    rw [h1, Complex.exp_add]
  have hexp2 : Complex.exp (a * ((v₁ + u₁ : ℝ) : ℂ) + b * ((2 * v₂ + u₂ : ℝ) : ℂ)) =
      Complex.exp (a * (u₁ : ℂ) + b * (u₂ : ℂ)) *
        Complex.exp (a * (v₁ : ℂ) + 2 * b * (v₂ : ℂ)) := by
    rw [h2, Complex.exp_add]
  rw [hexp1, hexp2]
  ring

/-- Classification of nonzero continuous solutions `(f, g)` of
`Papers.arxiv_2210_09939.IsWilsonVariant` on the Heisenberg group
`TauCeti.upperUnitriangularGroup (Fin 3) ℝ` with automorphism
`Papers.arxiv_2210_09939.heisenbergSigma` and `μ = 1`: `(f, g)` is a solution if and only if
`f (heisenbergMat x y z) = α * Complex.exp (a * (x : ℂ) + b * (y : ℂ))` and
`g (heisenbergMat x y z) = (Complex.exp (a * (x : ℂ) + b * (y : ℂ)) +`
`Complex.exp (a * (x : ℂ) + 2 * b * (y : ℂ))) / 2` for some `α ≠ 0` and `a, b : ℂ`. -/
theorem heisenberg_isWilsonVariant_iff_of_continuous
    {f g : TauCeti.upperUnitriangularGroup (Fin 3) ℝ → ℂ}
    (hf_cont : Continuous f) (hf_ne : f ≠ 0) :
    IsWilsonVariant heisenbergSigma
        (1 : TauCeti.upperUnitriangularGroup (Fin 3) ℝ →ₙ* ℂ) f g ↔
      ∃ α a b : ℂ, α ≠ 0 ∧
        (∀ x y z : ℝ, f (heisenbergMat x y z) =
          α * Complex.exp (a * (x : ℂ) + b * (y : ℂ))) ∧
        (∀ x y z : ℝ, g (heisenbergMat x y z) =
          (Complex.exp (a * (x : ℂ) + b * (y : ℂ)) +
            Complex.exp (a * (x : ℂ) + 2 * b * (y : ℂ))) / 2) := by
  classical
  constructor
  · intro hfg
    have hg_ne : g ≠ 0 := ne_zero_right_of_isWilsonVariant_monoid hfg hf_ne
    have hμ : ∀ x : TauCeti.upperUnitriangularGroup (Fin 3) ℝ,
        (1 : TauCeti.upperUnitriangularGroup (Fin 3) ℝ →ₙ* ℂ) (x * heisenbergSigma x) = 1 :=
      fun _ ↦ rfl
    rcases (continuous_classification_of_isWilsonVariant hμ continuous_heisenbergSigma
      continuous_const hfg hf_ne hg_ne hf_cont).2 with
      ⟨χ, α, β, hχ, hχ_ne, hαβ, hstar_ne, hσ2, hf_eq, hg_eq, hχ_cont, _⟩ |
      ⟨χ, hχ, c, A, ρ, hχ_ne, hA, hχ_star, hA_σ, hcAρ, _, hg_eq, hf_eq, _, _, hχ_cont, _,
        hA_cont, _⟩
    · obtain ⟨a, b, hab⟩ := (heisenberg_isMultiplicative_iff_of_continuous hχ_cont hχ_ne).mp hχ
      have hβ0 : β = 0 := by
        by_contra hβ
        have h3b_all : ∀ y : ℝ, Complex.exp ((3 * b) * (y : ℂ)) = 1 := fun y ↦ by
          have hy := hσ2 hβ (heisenbergMat 0 y 0)
          rw [heisenbergSigma_apply, heisenbergSigma_apply, hab, hab] at hy
          simp only [Complex.ofReal_zero, mul_zero, zero_add] at hy
          have heq : b * ((2 * (2 * y) : ℝ) : ℂ) = (3 * b) * (y : ℂ) + b * (y : ℂ) := by
            push_cast
            ring
          rw [heq, Complex.exp_add] at hy
          have hmul : Complex.exp ((3 * b) * (y : ℂ)) * Complex.exp (b * (y : ℂ)) =
              1 * Complex.exp (b * (y : ℂ)) := by
            rw [one_mul]
            exact hy
          exact mul_right_cancel₀ (Complex.exp_ne_zero _) hmul
        have hb0 : b = 0 :=
          (mul_eq_zero.mp (eq_zero_of_forall_cexp_mul_ofReal_eq_one h3b_all)).resolve_left
            (by norm_num)
        apply hstar_ne
        ext g₀
        rw [← heisenbergMat_eta g₀, wilsonStar_apply, heisenbergSigma_apply]
        have hμ0 : (1 : TauCeti.upperUnitriangularGroup (Fin 3) ℝ →ₙ* ℂ)
            (heisenbergMat
              (((g₀ : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 1)
              (((g₀ : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 1 2)
              (((g₀ : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 2)) =
            1 := rfl
        rw [hμ0, one_mul, hab, hab, hb0]
        simp
      have hα0 : α ≠ 0 := hαβ.resolve_right (not_not.mpr hβ0)
      refine ⟨α, a, b, hα0, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
      · rw [hf_eq, hβ0, zero_mul, add_zero, hab x y z]
      · rw [hg_eq, wilsonStar_apply, heisenbergSigma_apply]
        have hμ0 : (1 : TauCeti.upperUnitriangularGroup (Fin 3) ℝ →ₙ* ℂ)
            (heisenbergMat x y z) = 1 := rfl
        rw [hμ0, one_mul, hab x y z, hab x (2 * y) (2 * z)]
        have h2y : a * (x : ℂ) + b * ((2 * y : ℝ) : ℂ) = a * (x : ℂ) + 2 * b * (y : ℂ) := by
          push_cast
          ring
        rw [h2y]
    · obtain ⟨a, b, hab⟩ := (heisenberg_isMultiplicative_iff_of_continuous hχ_cont hχ_ne).mp hχ
      have hb_all : ∀ y : ℝ, Complex.exp (b * (y : ℂ)) = 1 := fun y ↦ by
        have hy := congrFun hχ_star (heisenbergMat 0 y 0)
        rw [wilsonStar_apply, heisenbergSigma_apply] at hy
        have hμ0 : (1 : TauCeti.upperUnitriangularGroup (Fin 3) ℝ →ₙ* ℂ)
            (heisenbergMat 0 y 0) = 1 := rfl
        rw [hμ0, one_mul, hab, hab] at hy
        simp only [Complex.ofReal_zero, mul_zero, zero_add] at hy
        have heq : b * ((2 * y : ℝ) : ℂ) = b * (y : ℂ) + b * (y : ℂ) := by
          push_cast
          ring
        rw [heq, Complex.exp_add] at hy
        have hmul : Complex.exp (b * (y : ℂ)) * Complex.exp (b * (y : ℂ)) =
            1 * Complex.exp (b * (y : ℂ)) := by
          rw [one_mul]
          exact hy
        exact mul_right_cancel₀ (Complex.exp_ne_zero _) hmul
      have hb0 : b = 0 := eq_zero_of_forall_cexp_mul_ofReal_eq_one hb_all
      have hx_not : ∀ u : TauCeti.upperUnitriangularGroup (Fin 3) ℝ, u ∉ zeroIdeal χ := by
        intro u huI
        rw [mem_zeroIdeal_iff, ← heisenbergMat_eta u, hab] at huI
        exact Complex.exp_ne_zero _ huI
      have hρ0 : ρ = 0 := by
        ext p
        exact absurd (primeLayer_subset_zeroIdeal χ p.2) (hx_not p.1)
      have hA0 : A = 0 := heisenberg_caseThree_additive_eq_zero hA hA_cont hx_not hA_σ
      have hc0 : c ≠ 0 := by
        rcases hcAρ with hc | hA' | hρ'
        · exact hc
        · exact absurd hA0 hA'
        · exact absurd hρ0 hρ'
      refine ⟨c, a, 0, hc0, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
      · have hfx := hf_eq (heisenbergMat x y z)
        simp only [dite_eq_left (hx_not (heisenbergMat x y z)), hA0, Pi.zero_apply, add_zero,
          hab x y z, hb0] at hfx
        rw [hfx]
        simp [mul_comm]
      · rw [hg_eq, hab x y z, hb0]
        simp only [zero_mul, mul_zero, add_zero]
        ring
  · rintro ⟨α, a, b, _, hf_eq, hg_eq⟩
    exact heisenberg_isWilsonVariant_of_formula hf_eq hg_eq

end Example3Heisenberg

section Example4UnitIoo

/-- On `Papers.arxiv_2210_09939.unitIooSubsemigroup = ((-1, 1), ·)` with identity automorphism
and `μ = 1`, any solution `(f, g)` of `Papers.arxiv_2210_09939.IsWilsonVariant` with `f ≠ 0`
satisfies `g ≠ 0`, since every `z ∈ (-1, 1)` factors as `x * y` in `(-1, 1)`. -/
theorem unitIoo_ne_zero_right_of_isWilsonVariant {f g : unitIooSubsemigroup → ℂ}
    (hfg : IsWilsonVariant (MulEquiv.refl unitIooSubsemigroup)
      (1 : unitIooSubsemigroup →ₙ* ℂ) f g)
    (hf : f ≠ 0) : g ≠ 0 := by
  intro hg0
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hf
  have hfactor : ∃ x y : unitIooSubsemigroup, x * y = z := by
    by_cases hz_nonneg : 0 ≤ (z : ℝ)
    · have hs_nonneg : 0 ≤ √(z : ℝ) := Real.sqrt_nonneg _
      have hs_lt : √(z : ℝ) < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using z.2.2)
      let x : unitIooSubsemigroup := ⟨√(z : ℝ), by linarith, hs_lt⟩
      exact ⟨x, x, Subtype.ext (Real.mul_self_sqrt hz_nonneg)⟩
    · have hz_neg : (z : ℝ) < 0 := lt_of_not_ge hz_nonneg
      have hnz_pos : 0 < -(z : ℝ) := neg_pos.mpr hz_neg
      have hnz_lt : -(z : ℝ) < 1 := by linarith [z.2.1]
      have hs_nonneg : 0 ≤ √(-(z : ℝ)) := Real.sqrt_nonneg _
      have hs_lt : √(-(z : ℝ)) < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hnz_lt)
      let x : unitIooSubsemigroup := ⟨-√(-(z : ℝ)), by linarith, by linarith⟩
      let y : unitIooSubsemigroup := ⟨√(-(z : ℝ)), by linarith, hs_lt⟩
      refine ⟨x, y, Subtype.ext ?_⟩
      change (-√(-(z : ℝ))) * √(-(z : ℝ)) = (z : ℝ)
      have hsq : √(-(z : ℝ)) * √(-(z : ℝ)) = -(z : ℝ) := Real.mul_self_sqrt hnz_pos.le
      linarith
  obtain ⟨x, y, hxy⟩ := hfactor
  have h := hfg x y
  have hcomm : y * x = x * y := Subtype.ext (mul_comm (y : ℝ) (x : ℝ))
  have hμ : (1 : unitIooSubsemigroup →ₙ* ℂ) y = 1 := rfl
  have hgy : g y = 0 := congrFun hg0 y
  rw [MulEquiv.refl_apply, hcomm, hxy, hμ, one_mul, hgy, mul_zero] at h
  have h2z : (2 : ℂ) * f z = 0 := by linear_combination h
  exact hz ((mul_eq_zero.mp h2z).resolve_left two_ne_zero)

/-- On `Papers.arxiv_2210_09939.unitIooSubsemigroup = ((-1, 1), ·)` with identity automorphism
and `μ = 1`, continuity and nonvanishing of `f` imply continuity of `g` for any solution `(f, g)`
of `Papers.arxiv_2210_09939.IsWilsonVariant`. -/
theorem unitIoo_continuous_right_of_isWilsonVariant {f g : unitIooSubsemigroup → ℂ}
    (hfg : IsWilsonVariant (MulEquiv.refl unitIooSubsemigroup)
      (1 : unitIooSubsemigroup →ₙ* ℂ) f g)
    (hf_cont : Continuous f) (hf_ne : f ≠ 0) : Continuous g :=
  continuous_right_of_isWilsonVariant hfg hf_ne continuous_id continuous_const hf_cont

/-- For `α : ℂ` with `0 < α.re` and `x : ℝ`, the piecewise exponential-logarithm branches match
the complex power expressions `(|x| : ℂ) ^ α` and `(|x| : ℂ) ^ α * (Real.sign x : ℂ)`. -/
theorem unitIoo_branch_eq_cpow {α : ℂ} (hα : 0 < α.re) (x : ℝ) :
    (if x = 0 then (0 : ℂ) else Complex.exp (α * (Real.log |x| : ℂ))) =
      ((|x| : ℝ) : ℂ) ^ α ∧
    (if x = 0 then (0 : ℂ)
      else Complex.exp (α * (Real.log |x| : ℂ)) * (Real.sign x : ℂ)) =
      ((|x| : ℝ) : ℂ) ^ α * (Real.sign x : ℂ) := by
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hα
    exact lt_irrefl 0 hα
  by_cases hx : x = 0
  · simp [hx, Complex.zero_cpow hα_ne]
  · have hcpow : ((|x| : ℝ) : ℂ) ^ α = Complex.exp (α * (Real.log |x| : ℂ)) :=
      ofReal_cpow_eq_cexp_mul_log (abs_pos.mpr hx) α
    rw [ite_eq_right hx, ite_eq_right hx, hcpow]
    exact ⟨rfl, rfl⟩

/-- Classification of nonzero continuous solutions `(f, g)` of
`Papers.arxiv_2210_09939.IsWilsonVariant` on
`Papers.arxiv_2210_09939.unitIooSubsemigroup = ((-1, 1), ·)` with identity automorphism and
`μ = 1`: `(f, g)` is a solution if and only if `f = c * χ` and `g = χ` for some `c ≠ 0` and one of
the three continuous multiplicative branches `χ` on `(-1, 1)` (`χ = 1`, `|x| ^ α`, or
`|x| ^ α * Real.sign x` with `0 < α.re`). -/
theorem unitIoo_isWilsonVariant_iff_of_continuous {f g : unitIooSubsemigroup → ℂ}
    (hf_cont : Continuous f) (hf_ne : f ≠ 0) :
    IsWilsonVariant (MulEquiv.refl unitIooSubsemigroup) (1 : unitIooSubsemigroup →ₙ* ℂ) f g ↔
      ∃ (c : ℂ) (χ : unitIooSubsemigroup → ℂ), c ≠ 0 ∧
        ((∀ x, χ x = 1) ∨
          (∃ α : ℂ, 0 < α.re ∧ ∀ x : unitIooSubsemigroup,
            χ x = if (x : ℝ) = 0 then 0 else Complex.exp (α * (Real.log |(x : ℝ)| : ℂ))) ∨
          (∃ α : ℂ, 0 < α.re ∧ ∀ x : unitIooSubsemigroup,
            χ x = if (x : ℝ) = 0 then 0
              else Complex.exp (α * (Real.log |(x : ℝ)| : ℂ)) * (Real.sign (x : ℝ) : ℂ))) ∧
        (∀ x, f x = c * χ x) ∧ (∀ x, g x = χ x) := by
  classical
  constructor
  · intro hfg
    have hg_ne : g ≠ 0 := unitIoo_ne_zero_right_of_isWilsonVariant hfg hf_ne
    have hμ : ∀ x : unitIooSubsemigroup,
        (1 : unitIooSubsemigroup →ₙ* ℂ) (x * MulEquiv.refl unitIooSubsemigroup x) = 1 :=
      fun _ ↦ rfl
    rcases (continuous_classification_of_isWilsonVariant hμ continuous_id continuous_const
      hfg hf_ne hg_ne hf_cont).2 with
      ⟨χ, _, _, _, _, _, hstar_ne, _, _, _, _, _⟩ |
      ⟨χ, hχ, c, A, ρ, hχ_ne, _, _, hA_σ, hcAρ, hρ_σ, hg_eq, hf_eq, _, _, hχ_cont, _, _, _⟩
    · exfalso
      apply hstar_ne
      ext x
      rw [wilsonStar_apply, MulEquiv.refl_apply]
      have hμx : (1 : unitIooSubsemigroup →ₙ* ℂ) x = 1 := rfl
      rw [hμx, one_mul]
    · have hA0 : A = 0 := by
        ext u
        have hσ := hA_σ u.1 u.2 (by rw [MulEquiv.refl_apply]; exact u.2)
        simp only [MulEquiv.refl_apply] at hσ
        have h2 : 2 * A u = 0 := by linear_combination hσ
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      have hρ0 : ρ = 0 := by
        ext p
        have hσ := hρ_σ p.1 p.2 (by rw [MulEquiv.refl_apply]; exact p.2)
        have hμp : (1 : unitIooSubsemigroup →ₙ* ℂ) p.1 = 1 := rfl
        simp only [MulEquiv.refl_apply, hμp, one_mul] at hσ
        have h2 : 2 * ρ p = 0 := by linear_combination hσ
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      have hc0 : c ≠ 0 := by
        rcases hcAρ with hc | hA' | hρ'
        · exact hc
        · exact absurd hA0 hA'
        · exact absurd hρ0 hρ'
      refine ⟨c, χ, hc0, (unitIoo_isMultiplicative_iff_of_continuous hχ_cont hχ_ne).mp hχ,
        fun x ↦ ?_, fun x ↦ ?_⟩
      · have hfx := hf_eq x
        by_cases hx : x ∉ zeroIdeal χ
        · simp only [dite_eq_left hx, hA0, Pi.zero_apply, add_zero] at hfx
          rw [hfx, mul_comm]
        · have hx0 : χ x = 0 := not_not.mp hx
          rw [hfx, dite_eq_right hx]
          by_cases hp : x ∈ primeLayer χ
          · simp only [dite_eq_left hp, hρ0, Pi.zero_apply, hx0, mul_zero]
          · simp only [dite_eq_right hp, hx0, mul_zero]
      · rw [hg_eq]
  · rintro ⟨c, χ, hc0, hbranch, hf_eq, hg_eq⟩
    have hχ_eq : χ = fun x ↦ c⁻¹ * f x := funext fun x ↦ by
      rw [hf_eq x]
      field_simp [hc0]
    have hχ_cont : Continuous χ := hχ_eq ▸ continuous_const.mul hf_cont
    have hχ_ne : χ ≠ 0 := by
      intro h0
      apply hf_ne
      ext x
      simp [hf_eq x, h0]
    have hχ : IsMultiplicative χ :=
      (unitIoo_isMultiplicative_iff_of_continuous hχ_cont hχ_ne).mpr hbranch
    intro x y
    have hμy : (1 : unitIooSubsemigroup →ₙ* ℂ) y = 1 := rfl
    rw [hμy, one_mul, MulEquiv.refl_apply, hf_eq (x * y), hf_eq (y * x), hf_eq x, hg_eq y,
      hχ x y, hχ y x]
    ring

end Example4UnitIoo

end Papers.arxiv_2210_09939
