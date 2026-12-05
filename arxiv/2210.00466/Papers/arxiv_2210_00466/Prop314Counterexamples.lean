module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhao, Bo Hou, "The cohomology of
   left-symmetric conformal algebra and its applications", arXiv:2210.00466,
   https://arxiv.org/abs/2210.00466. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00466.LeftSymmCohomologyIso

/-!
# Counterexamples to Proposition 3.14 Without $K[\partial]$-Torsion-Freeness

Proposition 3.14 in Zhao and Hou (*The cohomology of left-symmetric conformal algebra and its
applications*, `arXiv:2210.00466`, `main.tex:438-447`) asserts
$H^{n-1}_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M)) \simeq H^n(A, M)$ for every left-symmetric
conformal algebra $A$ and conformal $A$-module $M$ (finitely generated over $\mathbb{C}[\partial]$).
While this holds unconditionally in all degrees $n \ge 3$ (`lieCohomologyEquivLeftSymmCohomology`)
and in degrees $n = 1, 2$ whenever $A$ is free over $K[\partial]$
(`lieCohomologyZeroEquivLeftSymmCohomologyOne`, `lieCohomologyOneEquivLeftSymmCohomologyTwo`),
both low-degree statements fail when $A$ has $K[\partial]$-torsion:

1. **Degree $n = 1$ (`not_prop314_deg1_torsion`)**: Taking
   $A = M = \mathrm{TrivialPartial}\,\mathbb{Q}$ ($\partial = 0$) with zero multiplication and zero
   module actions, $A$ is finitely generated over $\mathbb{Q}[\partial]$ and
   $\mathrm{CHom}(A, M) = A^{*c} = 0$, so $H^0_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M)) = 0$
   (`Subsingleton`), whereas $H^1(A, M) = \mathrm{Hom}_{\mathbb{Q}[\partial]}(A, M) \cong
   \mathbb{Q}$ is `Nontrivial`.
2. **Degree $n = 2$ (`not_prop314_deg2_torsion`)**: Taking
   $A = \mathrm{Deg2CounterAlg} = \mathrm{RankOneLeftSymm}\,\mathbb{Q} \times
   \mathrm{TrivialPartial}\,\mathbb{Q}$ with product
   $(p, u)_\lambda (q, v) = (\mathrm{rankOneLprod}\,\mathbb{Q}\,0\,p\,q,\;
   p(-\lambda)q(\lambda)\lambda^2)$
   and trivial module $M = \mathrm{TrivialPartial}\,\mathbb{Q}$, we prove
   $H^2(A, M) = 0$ (`Subsingleton`) while $H^1_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M))$ is
   `Nontrivial`.

## Main declarations

- `Papers.«arxiv-2210.00466».Deg2CounterAlg`
- `Papers.«arxiv-2210.00466».trivialZeroAlg`, `Papers.«arxiv-2210.00466».trivialZeroMod`,
  `Papers.«arxiv-2210.00466».deg2CounterAlg`
- `Papers.«arxiv-2210.00466».not_prop314_deg1_torsion`,
  `Papers.«arxiv-2210.00466».not_prop314_deg2_torsion`
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace Papers.arxiv_2210_00466

section LocalStructures

/-- Finite generation of `TrivialPartial ℚ` over `ℚ[X]`. -/
lemma finite_trivialPartial : Module.Finite ℚ[X] (TrivialPartial ℚ) := by
  rw [Module.finite_def]
  refine ⟨{Module.AEval.of ℚ ℚ (0 : ℚ) 1}, Submodule.eq_top_iff'.mpr fun x ↦ ?_⟩
  have hx : Polynomial.C ((Module.AEval.of ℚ ℚ (0 : ℚ)).symm x) •
      (Module.AEval.of ℚ ℚ (0 : ℚ) 1) = x := by
    rw [Polynomial.C_eq_algebraMap, IsScalarTower.algebraMap_smul, ← map_smul,
      smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
  rw [← hx]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_singleton_self _))

/-- Zero left-symmetric conformal algebra structure on any `K[X]`-module. -/
@[instance_reducible]
def trivialZeroAlg (K A : Type*) [CommRing K] [AddCommGroup A] [Module K A]
    [Module K[X] A] [IsScalarTower K K[X] A] : LeftSymmetricConformalAlgebra K A where
  lprod := 0
  lprod_partial_left _ _ := by simp
  lprod_partial_right _ _ := by simp
  lprod_assoc_symm a b c := by
    have hfl : (0 : A →ₗ[K] A →ₗ[K] PolynomialModule K A).flip c = 0 :=
      LinearMap.ext fun _ ↦ rfl
    simp [hfl, evalMapAt_zero_left]

/-- Zero conformal module structure over any left-symmetric conformal algebra. -/
@[instance_reducible]
def trivialZeroMod (K A M : Type*) [CommRing K]
    [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
    [LeftSymmetricConformalAlgebra K A]
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M] :
    LeftSymmetricConformalModule K A M where
  lsmul := 0
  rsmul := 0
  lsmul_partial_left _ _ := by simp
  lsmul_partial_right _ _ := by simp
  lsmul_assoc_symm _ _ v := by
    have hfl : (0 : A →ₗ[K] M →ₗ[K] PolynomialModule K M).flip v = 0 :=
      LinearMap.ext fun _ ↦ rfl
    simp [hfl, evalMapAt_zero_left]
  rsmul_partial_left _ _ := by simp
  rsmul_partial_right _ _ := by simp
  mixed_assoc_symm _ b _ := by
    have hfl : (0 : M →ₗ[K] A →ₗ[K] PolynomialModule K M).flip b = 0 :=
      LinearMap.ext fun _ ↦ rfl
    simp [hfl, evalMapAt_zero_left]

/-- Degree-$1$ counterexample to Proposition 3.14 when $A$ has $\mathbb{Q}[\partial]$-torsion:
for $A = M = \mathrm{TrivialPartial}\,\mathbb{Q}$ with zero product and zero actions,
$H^0_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M)) = 0$ while $H^1(A, M) \ne 0$. -/
theorem not_prop314_deg1_torsion :
    let _ : Module.Finite ℚ[X] (TrivialPartial ℚ) := finite_trivialPartial
    let _ : LeftSymmetricConformalAlgebra ℚ (TrivialPartial ℚ) :=
      trivialZeroAlg ℚ (TrivialPartial ℚ)
    let _ : LeftSymmetricConformalModule ℚ (TrivialPartial ℚ) (TrivialPartial ℚ) :=
      trivialZeroMod ℚ (TrivialPartial ℚ) (TrivialPartial ℚ)
    Subsingleton (LieConformalCohomologyZero ℚ (SubAdjacentLie (TrivialPartial ℚ))
        (ConformalLinearMap ℚ (TrivialPartial ℚ) (TrivialPartial ℚ))) ∧
      Nontrivial (LeftSymmCohomologyOne ℚ (TrivialPartial ℚ) (TrivialPartial ℚ)) ∧
      ¬ Nonempty (LieConformalCohomologyZero ℚ (SubAdjacentLie (TrivialPartial ℚ))
          (ConformalLinearMap ℚ (TrivialPartial ℚ) (TrivialPartial ℚ)) ≃ₗ[ℚ]
        LeftSymmCohomologyOne ℚ (TrivialPartial ℚ) (TrivialPartial ℚ)) := by
  let _ : Module.Finite ℚ[X] (TrivialPartial ℚ) := finite_trivialPartial
  let _ : LeftSymmetricConformalAlgebra ℚ (TrivialPartial ℚ) :=
    trivialZeroAlg ℚ (TrivialPartial ℚ)
  let _ : LeftSymmetricConformalModule ℚ (TrivialPartial ℚ) (TrivialPartial ℚ) :=
    trivialZeroMod ℚ (TrivialPartial ℚ) (TrivialPartial ℚ)
  have hsub : Subsingleton (LieConformalCohomologyZero ℚ (SubAdjacentLie (TrivialPartial ℚ))
      (ConformalLinearMap ℚ (TrivialPartial ℚ) (TrivialPartial ℚ))) := by
    have hchom : Subsingleton (ConformalLinearMap ℚ (TrivialPartial ℚ) (TrivialPartial ℚ)) :=
      conformalDual_trivialPartial_subsingleton
    have hquot : Subsingleton
        (LieConformalZeroCochain ℚ (ConformalLinearMap ℚ (TrivialPartial ℚ) (TrivialPartial ℚ))) :=
      ⟨fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦ by rw [Subsingleton.elim a b]⟩
    exact ⟨fun x y ↦ Subtype.ext (Subsingleton.elim x.1 y.1)⟩
  have hnt : Nontrivial (LeftSymmCohomologyOne ℚ (TrivialPartial ℚ) (TrivialPartial ℚ)) := by
    let η : LeftSymmCochain ℚ (TrivialPartial ℚ) (TrivialPartial ℚ) 0 :=
      (leftSymmCochainOneEquiv ℚ (TrivialPartial ℚ) (TrivialPartial ℚ)).symm LinearMap.id
    have hmem : η ∈ LeftSymmCohomologyOne ℚ (TrivialPartial ℚ) (TrivialPartial ℚ) := by
      rw [mem_leftSymmCocycle_zero_iff_isModuleOneCocycle, LinearEquiv.apply_symm_apply,
        isLeftSymmModuleOneCocycle_iff]
      intro a b
      have hl : LeftSymmetricConformalModule.lsmul (K := ℚ) (A := TrivialPartial ℚ)
          (M := TrivialPartial ℚ) = 0 := rfl
      have hr : LeftSymmetricConformalModule.rsmul (K := ℚ) (A := TrivialPartial ℚ)
          (M := TrivialPartial ℚ) = 0 := rfl
      have hp : LeftSymmetricConformalAlgebra.lprod (K := ℚ) (A := TrivialPartial ℚ) = 0 := rfl
      simp [hl, hr, hp]
    have hne : (⟨η, hmem⟩ : LeftSymmCohomologyOne ℚ (TrivialPartial ℚ) (TrivialPartial ℚ)) ≠ 0 := by
      intro h0
      have h1 : η = 0 := congrArg Subtype.val h0
      have h2 : (LinearMap.id : TrivialPartial ℚ →ₗ[ℚ[X]] TrivialPartial ℚ) = 0 := by
        have := congrArg (leftSymmCochainOneEquiv ℚ (TrivialPartial ℚ) (TrivialPartial ℚ)) h1
        simpa [η] using this
      have h3 : Module.AEval.of ℚ ℚ (0 : ℚ) 1 = 0 := by
        simpa using LinearMap.congr_fun h2 (Module.AEval.of ℚ ℚ (0 : ℚ) 1)
      exact one_ne_zero ((Module.AEval.of ℚ ℚ (0 : ℚ)).injective (h3.trans (map_zero _).symm))
    exact ⟨⟨⟨η, hmem⟩, 0, hne⟩⟩
  refine ⟨hsub, hnt, ?_⟩
  rintro ⟨e⟩
  obtain ⟨y₁, y₂, hne⟩ := hnt
  exact hne (e.symm.injective (Subsingleton.elim _ _))

end LocalStructures

section Deg2Counterexample

/-- Underlying $\mathbb{Q}[\partial]$-module
$\mathbb{Q}[\partial] \times \mathrm{TrivialPartial}\,\mathbb{Q}$
for the degree-$2$ torsion counterexample to Proposition 3.14. -/
abbrev Deg2CounterAlg := RankOneLeftSymm ℚ × TrivialPartial ℚ

/-- Finite generation of `Deg2CounterAlg` over `ℚ[X]`. -/
lemma finite_deg2CounterAlg : Module.Finite ℚ[X] Deg2CounterAlg := by
  classical
  rw [Module.finite_def]
  refine ⟨{((1 : RankOneLeftSymm ℚ), (0 : TrivialPartial ℚ)),
      ((0 : RankOneLeftSymm ℚ), Module.AEval.of ℚ ℚ (0 : ℚ) 1)},
    Submodule.eq_top_iff'.mpr fun ⟨p, u⟩ ↦ ?_⟩
  have hdecomp : p • ((1 : RankOneLeftSymm ℚ), (0 : TrivialPartial ℚ)) +
      Polynomial.C ((Module.AEval.of ℚ ℚ (0 : ℚ)).symm u) •
        ((0 : RankOneLeftSymm ℚ), Module.AEval.of ℚ ℚ (0 : ℚ) 1) = (p, u) := by
    ext
    · simp [smul_eq_mul]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add]
      rw [Polynomial.C_eq_algebraMap, IsScalarTower.algebraMap_smul, ← map_smul, smul_eq_mul,
        mul_one, LinearEquiv.apply_symm_apply]
  rw [← hdecomp]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma trivPolyEquiv_symm_single (d : ℕ) (c : ℚ) :
    (trivPolyEquiv ℚ).symm (Polynomial.monomial d c) =
      PolynomialModule.single ℚ d (Module.AEval.of ℚ ℚ (0 : ℚ) c) := by
  apply (trivPolyEquiv ℚ).injective
  rw [LinearEquiv.apply_symm_apply, trivPolyEquiv_single, LinearEquiv.symm_apply_apply]

private lemma evalOnePolyAt_trivPolyEquiv_symm {σ : Type*} (ξ₀ : MvPolynomial σ ℚ) (q : ℚ[X]) :
    evalOnePolyAt ℚ (TrivialPartial ℚ) σ (MvPolynomial.map (algebraMap ℚ ℚ[X]) ξ₀)
        ((trivPolyEquiv ℚ).symm q) =
      Polynomial.aeval ξ₀ q ⊗ₜ[ℚ] (Module.AEval.of ℚ ℚ (0 : ℚ) 1) := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_tmul]
  | monomial k c =>
    rw [trivPolyEquiv_symm_single, evalOnePolyAt_single, ← map_pow, polyEndHom_map_algebraMap,
      smul_tmul', smul_eq_mul, mul_one, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    calc (ξ₀ ^ k) ⊗ₜ[ℚ] (Module.AEval.of ℚ ℚ (0 : ℚ) c)
        = (ξ₀ ^ k) ⊗ₜ[ℚ] (c • Module.AEval.of ℚ ℚ (0 : ℚ) 1) := by
            rw [← map_smul, smul_eq_mul, mul_one]
      _ = (MvPolynomial.C c * ξ₀ ^ k) ⊗ₜ[ℚ] (Module.AEval.of ℚ ℚ (0 : ℚ) 1) := by
            rw [← smul_tmul, Algebra.smul_def, MvPolynomial.algebraMap_eq]

private lemma polyEndHom_trivialPartial_C_X {σ : Type*}
    (v : MvPolynomial σ ℚ ⊗[ℚ] TrivialPartial ℚ) :
    polyEndHom ℚ (TrivialPartial ℚ) σ (MvPolynomial.C Polynomial.X) v = 0 := by
  induction v using TensorProduct.inductionOn with
  | tmul q m => simp [polyEndHom_C_tmul, trivialPartial_X_smul]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

private lemma evalOnePolyAt_rankOneLprod_zero {σ : Type*} (ξ₀ : MvPolynomial σ ℚ)
    (p₁ p₂ : RankOneLeftSymm ℚ) :
    let ξ : MvPolynomial σ ℚ[X] := MvPolynomial.map (algebraMap ℚ ℚ[X]) ξ₀
    evalOnePolyAt ℚ (RankOneLeftSymm ℚ) σ ξ (rankOneLprod ℚ 0 p₁ p₂) =
      polyEndHom ℚ (RankOneLeftSymm ℚ) σ
        (Polynomial.aeval (-ξ) p₁ * Polynomial.aeval (MvPolynomial.C Polynomial.X + ξ) p₂ *
          (MvPolynomial.C Polynomial.X + ξ))
        (1 ⊗ₜ[ℚ] (1 : RankOneLeftSymm ℚ)) := by
  intro ξ
  have hgen : evalOnePolyAt ℚ (RankOneLeftSymm ℚ) σ ξ (rankOneGenProd ℚ 0) =
      polyEndHom ℚ (RankOneLeftSymm ℚ) σ (MvPolynomial.C Polynomial.X + ξ)
        (1 ⊗ₜ[ℚ] (1 : RankOneLeftSymm ℚ)) := by
    rw [rankOneGenProd_def]
    simp only [map_add, evalOnePolyAt_single, pow_zero, pow_one, map_one, one_apply_eq_self,
      polyEndHom_C_tmul, smul_eq_mul, mul_one, LinearMap.add_apply, Polynomial.C_0, add_zero]
  rw [rankOneLprod_apply, evalOnePolyAt_poly_smul, evalOnePolyAt_aeval_shiftMul, hgen,
    Polynomial.aeval_comp, Polynomial.aeval_neg, Polynomial.aeval_X, ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, ← map_mul, ← map_mul]

private lemma aeval_mvPolyMap_algebraMap {σ : Type*} (q₀ : MvPolynomial σ ℚ) (p : ℚ[X]) :
    Polynomial.aeval (MvPolynomial.map (algebraMap ℚ ℚ[X]) q₀) p =
      MvPolynomial.map (algebraMap ℚ ℚ[X]) (Polynomial.aeval q₀ p) := by
  induction p using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | monomial k c =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap, map_mul,
      map_pow, Polynomial.aeval_X, AlgHom.commutes]
    congr 1
    rw [IsScalarTower.algebraMap_apply ℚ ℚ[X] (MvPolynomial σ ℚ[X]),
      MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]

private lemma substPartial_map_algebraMap {σ : Type*}
    (ξ : MvPolynomial σ ℚ[X]) (q : MvPolynomial σ ℚ) :
    substPartial ℚ ξ (MvPolynomial.map (algebraMap ℚ ℚ[X]) q) =
      MvPolynomial.map (algebraMap ℚ ℚ[X]) q := by
  rw [Polynomial.algebraMap_eq]
  exact substPartial_map_C ℚ ξ q

private lemma evalMapAt_triv_of_anti {σ : Type*}
    (F : RankOneLeftSymm ℚ →ₗ[ℚ] PolynomialModule ℚ (TrivialPartial ℚ)) (f₀ : ℚ[X])
    (hF1 : F 1 = (trivPolyEquiv ℚ).symm f₀)
    (hanti : ∀ s : RankOneLeftSymm ℚ,
      F ((Polynomial.X : ℚ[X]) • s) = -((Polynomial.X : ℚ[X]) • F s))
    (ξ₁₀ ξ₂₀ : MvPolynomial σ ℚ) (p₁ p₂ : RankOneLeftSymm ℚ) :
    evalMapAt ℚ (TrivialPartial ℚ) σ (MvPolynomial.map (algebraMap ℚ ℚ[X]) ξ₁₀) F
        (evalOnePolyAt ℚ (RankOneLeftSymm ℚ) σ (MvPolynomial.map (algebraMap ℚ ℚ[X]) ξ₂₀)
          (rankOneLprod ℚ 0 p₁ p₂)) =
      (Polynomial.aeval (-ξ₂₀) p₁ * Polynomial.aeval (-ξ₁₀ + ξ₂₀) p₂ * (-ξ₁₀ + ξ₂₀) *
          Polynomial.aeval ξ₁₀ f₀) ⊗ₜ[ℚ] (Module.AEval.of ℚ ℚ (0 : ℚ) 1) := by
  let ξ₁ : MvPolynomial σ ℚ[X] := MvPolynomial.map (algebraMap ℚ ℚ[X]) ξ₁₀
  let ξ₂ : MvPolynomial σ ℚ[X] := MvPolynomial.map (algebraMap ℚ ℚ[X]) ξ₂₀
  have hsp_aeval : ∀ (a : MvPolynomial σ ℚ[X]) (p : ℚ[X]),
      substPartial ℚ (-ξ₁) (Polynomial.aeval a p) =
        Polynomial.aeval (substPartial ℚ (-ξ₁) a) p := fun a p ↦ by
    induction p using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => simp [h₁, h₂]
    | monomial _ _ => simp [Polynomial.C_eq_algebraMap]
  have hsp_ξ₂ : substPartial ℚ (-ξ₁) ξ₂ = ξ₂ := substPartial_map_algebraMap (-ξ₁) ξ₂₀
  have halg_eq : substPartial ℚ (-ξ₁)
      (Polynomial.aeval (-ξ₂) p₁ * Polynomial.aeval (MvPolynomial.C Polynomial.X + ξ₂) p₂ *
        (MvPolynomial.C Polynomial.X + ξ₂)) =
      MvPolynomial.map (algebraMap ℚ ℚ[X])
        (Polynomial.aeval (-ξ₂₀) p₁ * Polynomial.aeval (-ξ₁₀ + ξ₂₀) p₂ * (-ξ₁₀ + ξ₂₀)) := by
    simp only [map_mul, map_add, map_neg, hsp_aeval, substPartial_C_X, hsp_ξ₂]
    rw [show (-ξ₁ : MvPolynomial σ ℚ[X]) + ξ₂ = MvPolynomial.map (algebraMap ℚ ℚ[X]) (-ξ₁₀ + ξ₂₀)
        from by simp [ξ₁, ξ₂],
      show (-ξ₂ : MvPolynomial σ ℚ[X]) = MvPolynomial.map (algebraMap ℚ ℚ[X]) (-ξ₂₀)
        from by simp [ξ₂],
      aeval_mvPolyMap_algebraMap, aeval_mvPolyMap_algebraMap]
  rw [evalOnePolyAt_rankOneLprod_zero, evalMapAt_polyEndHom_of_anticonformal ℚ ξ₁ F hanti,
    evalMapAt_one_tmul, hF1, evalOnePolyAt_trivPolyEquiv_symm, halg_eq,
    polyEndHom_map_algebraMap, smul_tmul', smul_eq_mul]

private lemma evalMapAt_triv_of_conf {σ : Type*}
    (F : RankOneLeftSymm ℚ →ₗ[ℚ] PolynomialModule ℚ (TrivialPartial ℚ)) (f₀ : ℚ[X])
    (hF1 : F 1 = (trivPolyEquiv ℚ).symm f₀)
    (hconf : ∀ s : RankOneLeftSymm ℚ,
      F ((Polynomial.X : ℚ[X]) • s) = shiftMul ℚ (TrivialPartial ℚ) (F s))
    (ξ₁₀ ξ₂₀ : MvPolynomial σ ℚ) (p₁ p₂ : RankOneLeftSymm ℚ) :
    evalMapAt ℚ (TrivialPartial ℚ) σ (MvPolynomial.map (algebraMap ℚ ℚ[X]) ξ₁₀) F
        (evalOnePolyAt ℚ (RankOneLeftSymm ℚ) σ (MvPolynomial.map (algebraMap ℚ ℚ[X]) ξ₂₀)
          (rankOneLprod ℚ 0 p₁ p₂)) =
      (Polynomial.aeval (-ξ₂₀) p₁ * Polynomial.aeval (ξ₁₀ + ξ₂₀) p₂ * (ξ₁₀ + ξ₂₀) *
          Polynomial.aeval ξ₁₀ f₀) ⊗ₜ[ℚ] (Module.AEval.of ℚ ℚ (0 : ℚ) 1) := by
  let ξ₁ : MvPolynomial σ ℚ[X] := MvPolynomial.map (algebraMap ℚ ℚ[X]) ξ₁₀
  let ξ₂ : MvPolynomial σ ℚ[X] := MvPolynomial.map (algebraMap ℚ ℚ[X]) ξ₂₀
  have hsp_aeval : ∀ (a : MvPolynomial σ ℚ[X]) (p : ℚ[X]),
      substPartial ℚ (MvPolynomial.C Polynomial.X + ξ₁) (Polynomial.aeval a p) =
        Polynomial.aeval (substPartial ℚ (MvPolynomial.C Polynomial.X + ξ₁) a) p := fun a p ↦ by
    induction p using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => simp [h₁, h₂]
    | monomial _ _ => simp [Polynomial.C_eq_algebraMap]
  have hpow : ∀ (r : MvPolynomial σ ℚ[X]) (n : ℕ) (w : MvPolynomial σ ℚ ⊗[ℚ] TrivialPartial ℚ),
      polyEndHom ℚ (TrivialPartial ℚ) σ ((MvPolynomial.C Polynomial.X + r) ^ n) w =
        polyEndHom ℚ (TrivialPartial ℚ) σ (r ^ n) w := fun r n w ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp, map_add, LinearMap.add_apply,
        polyEndHom_trivialPartial_C_X, zero_add, ih, pow_succ', map_mul, mul_apply_eq_comp]
  have hker : ∀ (r : MvPolynomial σ ℚ[X]) (p : ℚ[X])
      (w : MvPolynomial σ ℚ ⊗[ℚ] TrivialPartial ℚ),
      polyEndHom ℚ (TrivialPartial ℚ) σ (Polynomial.aeval (MvPolynomial.C Polynomial.X + r) p) w =
        polyEndHom ℚ (TrivialPartial ℚ) σ (Polynomial.aeval r p) w := fun r p w ↦ by
    induction p using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | monomial k c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap, map_mul,
        AlgHom.commutes, mul_apply_eq_comp]
      congr 1
      rw [map_pow (Polynomial.aeval (MvPolynomial.C Polynomial.X + r)), Polynomial.aeval_X,
        map_pow (Polynomial.aeval r), Polynomial.aeval_X, hpow]
  have hsp_ξ₂ : substPartial ℚ (MvPolynomial.C Polynomial.X + ξ₁) ξ₂ = ξ₂ :=
    substPartial_map_algebraMap _ ξ₂₀
  have halg_eq : substPartial ℚ (MvPolynomial.C Polynomial.X + ξ₁)
      (Polynomial.aeval (-ξ₂) p₁ * Polynomial.aeval (MvPolynomial.C Polynomial.X + ξ₂) p₂ *
        (MvPolynomial.C Polynomial.X + ξ₂)) =
      Polynomial.aeval (-ξ₂) p₁ * Polynomial.aeval (MvPolynomial.C Polynomial.X + (ξ₁ + ξ₂)) p₂ *
        (MvPolynomial.C Polynomial.X + (ξ₁ + ξ₂)) := by
    simp only [map_mul, map_add, map_neg, hsp_aeval, substPartial_C_X, hsp_ξ₂, add_assoc]
  have h2 : ∀ w : MvPolynomial σ ℚ ⊗[ℚ] TrivialPartial ℚ,
      polyEndHom ℚ (TrivialPartial ℚ) σ (MvPolynomial.C Polynomial.X + (ξ₁ + ξ₂)) w =
        polyEndHom ℚ (TrivialPartial ℚ) σ (ξ₁ + ξ₂) w := fun w ↦ by
    rw [map_add, LinearMap.add_apply, polyEndHom_trivialPartial_C_X, zero_add]
  rw [evalOnePolyAt_rankOneLprod_zero, evalMapAt_polyEndHom_of_conformal ℚ ξ₁ F hconf,
    evalMapAt_one_tmul, hF1, evalOnePolyAt_trivPolyEquiv_symm, halg_eq, map_mul, map_mul,
    mul_apply_eq_comp, mul_apply_eq_comp, h2, hker (ξ₁ + ξ₂) p₂]
  have h4 : (ξ₁ + ξ₂ : MvPolynomial σ ℚ[X]) =
      MvPolynomial.map (algebraMap ℚ ℚ[X]) (ξ₁₀ + ξ₂₀) := by simp [ξ₁, ξ₂]
  have h5 : (-ξ₂ : MvPolynomial σ ℚ[X]) = MvPolynomial.map (algebraMap ℚ ℚ[X]) (-ξ₂₀) := by
    simp [ξ₂]
  rw [h4, h5, aeval_mvPolyMap_algebraMap, aeval_mvPolyMap_algebraMap, ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, ← map_mul, ← map_mul,
    ← map_mul (MvPolynomial.map (algebraMap ℚ ℚ[X])),
    ← map_mul (MvPolynomial.map (algebraMap ℚ ℚ[X])),
    polyEndHom_map_algebraMap, smul_tmul', smul_eq_mul]

private def deg2TailLprod :
    RankOneLeftSymm ℚ →ₗ[ℚ] RankOneLeftSymm ℚ →ₗ[ℚ] PolynomialModule ℚ (TrivialPartial ℚ) :=
  LinearMap.mk₂ ℚ
    (fun p q ↦ (trivPolyEquiv ℚ).symm (p.comp (-Polynomial.X) * q * Polynomial.X ^ 2))
    (fun p₁ p₂ q ↦ by simp only [Polynomial.add_comp, add_mul, map_add])
    (fun r p q ↦ by
      rw [Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp,
        ← Polynomial.smul_eq_C_mul, smul_mul_assoc, smul_mul_assoc, trivPolyEquiv_symm_smul])
    (fun p q₁ q₂ ↦ by simp only [mul_add, add_mul, map_add])
    (fun r p q ↦ by
      rw [Polynomial.smul_eq_C_mul, mul_left_comm (p.comp (-Polynomial.X)), mul_assoc,
        ← Polynomial.smul_eq_C_mul, trivPolyEquiv_symm_smul])

private lemma deg2TailLprod_apply (p q : RankOneLeftSymm ℚ) :
    deg2TailLprod p q =
      (trivPolyEquiv ℚ).symm (p.comp (-Polynomial.X) * q * Polynomial.X ^ 2) := rfl

private def deg2CounterLprod :
    Deg2CounterAlg →ₗ[ℚ] Deg2CounterAlg →ₗ[ℚ] PolynomialModule ℚ Deg2CounterAlg where
  toFun x :=
    { toFun := fun y ↦
        PolynomialModule.map ℚ
            ((LinearMap.inl ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)).restrictScalars ℚ)
            (rankOneLprod ℚ 0 x.1 y.1) +
          PolynomialModule.map ℚ
            ((LinearMap.inr ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)).restrictScalars ℚ)
            (deg2TailLprod x.1 y.1)
      map_add' := fun y₁ y₂ ↦ by simp only [Prod.fst_add, map_add]; abel
      map_smul' := fun r y ↦ by simp only [RingHom.id_apply, Prod.smul_fst, map_smul, smul_add] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, map_add]
    abel
  map_smul' r x := LinearMap.ext fun y ↦ by
    simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      Prod.smul_fst, map_smul, smul_add]

private lemma eq_of_lTensor_fst_snd {R U V : Type*} [CommSemiring R] [Algebra ℚ R]
    [AddCommGroup U] [Module ℚ U] [Module ℚ[X] U] [IsScalarTower ℚ ℚ[X] U]
    [AddCommGroup V] [Module ℚ V] [Module ℚ[X] V] [IsScalarTower ℚ ℚ[X] V]
    (v₁ v₂ : R ⊗[ℚ] (U × V))
    (hfst : LinearMap.lTensor R ((LinearMap.fst ℚ[X] U V).restrictScalars ℚ) v₁ =
      LinearMap.lTensor R ((LinearMap.fst ℚ[X] U V).restrictScalars ℚ) v₂)
    (hsnd : LinearMap.lTensor R ((LinearMap.snd ℚ[X] U V).restrictScalars ℚ) v₁ =
      LinearMap.lTensor R ((LinearMap.snd ℚ[X] U V).restrictScalars ℚ) v₂) :
    v₁ = v₂ := by
  have hp : ∀ v : R ⊗[ℚ] (U × V),
      LinearMap.lTensor R (LinearMap.inl ℚ U V)
          (LinearMap.lTensor R ((LinearMap.fst ℚ[X] U V).restrictScalars ℚ) v) +
        LinearMap.lTensor R (LinearMap.inr ℚ U V)
          (LinearMap.lTensor R ((LinearMap.snd ℚ[X] U V).restrictScalars ℚ) v) = v := fun v ↦ by
    induction v using TensorProduct.inductionOn with
    | tmul r x =>
      simp only [LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.inl_apply, LinearMap.inr_apply]
      rw [← TensorProduct.tmul_add, Prod.mk_add_mk, add_zero, zero_add]
    | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add]
      (conv_rhs => rw [← hx, ← hy])
      abel
  rw [← hp v₁, ← hp v₂, hfst, hsnd]

/-- Left-symmetric conformal algebra structure on `Deg2CounterAlg`. -/
@[instance_reducible]
def deg2CounterAlg : LeftSymmetricConformalAlgebra ℚ Deg2CounterAlg where
  lprod := deg2CounterLprod
  lprod_partial_left x y := by
    have h1 : rankOneLprod ℚ 0 ((Polynomial.X : ℚ[X]) • x.1) y.1 =
        -((Polynomial.X : ℚ[X]) • rankOneLprod ℚ 0 x.1 y.1) :=
      (rankOneLeftSymmAlg ℚ 0).lprod_partial_left x.1 y.1
    have h2 : deg2TailLprod ((Polynomial.X : ℚ[X]) • x.1) y.1 =
        -((Polynomial.X : ℚ[X]) • deg2TailLprod x.1 y.1) := by
      simp only [deg2TailLprod_apply, smul_eq_mul, Polynomial.mul_comp, Polynomial.X_comp,
        neg_mul, map_neg]
      rw [show Polynomial.X * x.1.comp (-Polynomial.X) * y.1 * Polynomial.X ^ 2 =
          Polynomial.X * (x.1.comp (-Polynomial.X) * y.1 * Polynomial.X ^ 2) by ring,
        ← smul_eq_mul, LinearEquiv.map_smul]
    simp only [deg2CounterLprod, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, h1, h2,
      map_neg, PolynomialModule.map_smul, Algebra.algebraMap_self, Polynomial.map_id, smul_add]
    abel
  lprod_partial_right x y := by
    have h1 : rankOneLprod ℚ 0 x.1 ((Polynomial.X : ℚ[X]) • y.1) =
        shiftMul ℚ (RankOneLeftSymm ℚ) (rankOneLprod ℚ 0 x.1 y.1) :=
      (rankOneLeftSymmAlg ℚ 0).lprod_partial_right x.1 y.1
    have h2 : deg2TailLprod x.1 ((Polynomial.X : ℚ[X]) • y.1) =
        shiftMul ℚ (TrivialPartial ℚ) (deg2TailLprod x.1 y.1) := by
      rw [shiftMul_trivialPartial_eq]
      simp only [deg2TailLprod_apply, smul_eq_mul]
      rw [show x.1.comp (-Polynomial.X) * (Polynomial.X * y.1) * Polynomial.X ^ 2 =
          Polynomial.X * (x.1.comp (-Polynomial.X) * y.1 * Polynomial.X ^ 2) by ring,
        ← smul_eq_mul, LinearEquiv.map_smul]
    simp only [deg2CounterLprod, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, h1, h2,
      map_add, polyMap_shiftMul]
  lprod_assoc_symm x y z := by
    let inlKX := LinearMap.inl ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)
    let inrKX := LinearMap.inr ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)
    let fstKX := LinearMap.fst ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)
    let sndKX := LinearMap.snd ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)
    let x0 : MvPolynomial (Fin 2) ℚ[X] := MvPolynomial.X 0
    let x1 : MvPolynomial (Fin 2) ℚ[X] := MvPolynomial.X 1
    let X0 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let X1 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    have hx0 : x0 = MvPolynomial.map (algebraMap ℚ ℚ[X]) X0 := by simp [x0, X0]
    have hx1 : x1 = MvPolynomial.map (algebraMap ℚ ℚ[X]) X1 := by simp [x1, X1]
    have hx01 : x0 + x1 = MvPolynomial.map (algebraMap ℚ ℚ[X]) (X0 + X1) := by
      simp [x0, x1, X0, X1]
    have hfst_inl : ∀ P, PolynomialModule.map ℚ
        ((LinearMap.fst ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)).restrictScalars ℚ)
        (PolynomialModule.map ℚ
          ((LinearMap.inl ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)).restrictScalars ℚ) P) =
        P := fun P ↦ by
      rw [← polyMod_map_comp]
      change PolynomialModule.map ℚ LinearMap.id P = P
      exact polyMod_map_id P
    have hfst_inr : ∀ P, PolynomialModule.map ℚ
        ((LinearMap.fst ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)).restrictScalars ℚ)
        (PolynomialModule.map ℚ
          ((LinearMap.inr ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)).restrictScalars ℚ) P) =
        0 := fun P ↦ by
      rw [← polyMod_map_comp]
      change PolynomialModule.map ℚ (0 : TrivialPartial ℚ →ₗ[ℚ] RankOneLeftSymm ℚ) P = 0
      exact polyMod_map_zero_lin P
    have hsnd_inl : ∀ P, PolynomialModule.map ℚ
        ((LinearMap.snd ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)).restrictScalars ℚ)
        (PolynomialModule.map ℚ
          ((LinearMap.inl ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)).restrictScalars ℚ) P) =
        0 := fun P ↦ by
      rw [← polyMod_map_comp]
      change PolynomialModule.map ℚ (0 : RankOneLeftSymm ℚ →ₗ[ℚ] TrivialPartial ℚ) P = 0
      exact polyMod_map_zero_lin P
    have hsnd_inr : ∀ P, PolynomialModule.map ℚ
        ((LinearMap.snd ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)).restrictScalars ℚ)
        (PolynomialModule.map ℚ
          ((LinearMap.inr ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)).restrictScalars ℚ) P) =
        P := fun P ↦ by
      rw [← polyMod_map_comp]
      change PolynomialModule.map ℚ LinearMap.id P = P
      exact polyMod_map_id P
    refine eq_of_lTensor_fst_snd _ _ ?_ ?_
    · have hfst : ∀ (p q : MvPolynomial (Fin 2) ℚ[X]) (u v w : Deg2CounterAlg)
          (F : Deg2CounterAlg →ₗ[ℚ] PolynomialModule ℚ Deg2CounterAlg)
          (FR : RankOneLeftSymm ℚ →ₗ[ℚ] PolynomialModule ℚ (RankOneLeftSymm ℚ)),
          (∀ t : Deg2CounterAlg,
            PolynomialModule.map ℚ (fstKX.restrictScalars ℚ) (F t) = FR t.1) →
          LinearMap.lTensor (MvPolynomial (Fin 2) ℚ) (fstKX.restrictScalars ℚ)
            (evalMapAt ℚ Deg2CounterAlg (Fin 2) p F
              (evalOnePolyAt ℚ Deg2CounterAlg (Fin 2) q (deg2CounterLprod u v))) =
          evalMapAt ℚ (RankOneLeftSymm ℚ) (Fin 2) p FR
            (evalOnePolyAt ℚ (RankOneLeftSymm ℚ) (Fin 2) q (rankOneLprod ℚ 0 u.1 v.1)) := by
        intro p q u v w F FR hF
        rw [evalMapAt_lTensor ℚ (fstKX.restrictScalars ℚ) fstKX p F FR hF]
        dsimp only [deg2CounterLprod, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [map_add, ← evalOnePolyAt_map]
        have hcomp1 : ∀ P, LinearMap.lTensor (MvPolynomial (Fin 2) ℚ) (fstKX.restrictScalars ℚ)
            (LinearMap.lTensor (MvPolynomial (Fin 2) ℚ) (inlKX.restrictScalars ℚ) P) = P := by
          intro P; induction P using TensorProduct.inductionOn with
          | tmul _ _ => simp [fstKX, inlKX]
          | add _ _ hx hy => simp only [map_add, hx, hy]
        have hcomp2 : ∀ P, LinearMap.lTensor (MvPolynomial (Fin 2) ℚ) (fstKX.restrictScalars ℚ)
            (LinearMap.lTensor (MvPolynomial (Fin 2) ℚ) (inrKX.restrictScalars ℚ) P) = 0 := by
          intro P; induction P using TensorProduct.inductionOn with
          | tmul _ _ => simp [fstKX, inrKX]
          | add _ _ hx hy => simp only [map_add, hx, hy, add_zero]
        rw [hcomp1, hcomp2, map_zero, add_zero]
      simp only [map_sub]
      rw [hfst (x0 + x1) x0 x y z (deg2CounterLprod.flip z) ((rankOneLprod ℚ 0).flip z.1)
          (fun t ↦ by
            dsimp only [deg2CounterLprod, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.flip_apply,
              fstKX]
            simp only [map_add, hfst_inl, hfst_inr, add_zero]),
        hfst x0 x1 y z x (deg2CounterLprod x) (rankOneLprod ℚ 0 x.1)
          (fun t ↦ by
            dsimp only [deg2CounterLprod, LinearMap.coe_mk, AddHom.coe_mk, fstKX]
            simp only [map_add, hfst_inl, hfst_inr, add_zero]),
        hfst (x0 + x1) x1 y x z (deg2CounterLprod.flip z) ((rankOneLprod ℚ 0).flip z.1)
          (fun t ↦ by
            dsimp only [deg2CounterLprod, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.flip_apply,
              fstKX]
            simp only [map_add, hfst_inl, hfst_inr, add_zero]),
        hfst x1 x0 x z y (deg2CounterLprod y) (rankOneLprod ℚ 0 y.1)
          (fun t ↦ by
            dsimp only [deg2CounterLprod, LinearMap.coe_mk, AddHom.coe_mk, fstKX]
            simp only [map_add, hfst_inl, hfst_inr, add_zero])]
      exact (rankOneLeftSymmAlg ℚ 0).lprod_assoc_symm x.1 y.1 z.1
    · have hsnd : ∀ (p q : MvPolynomial (Fin 2) ℚ[X]) (u v : Deg2CounterAlg)
          (F : Deg2CounterAlg →ₗ[ℚ] PolynomialModule ℚ Deg2CounterAlg)
          (FR : RankOneLeftSymm ℚ →ₗ[ℚ] PolynomialModule ℚ (TrivialPartial ℚ)),
          (∀ t : RankOneLeftSymm ℚ,
            PolynomialModule.map ℚ (sndKX.restrictScalars ℚ) (F (t, 0)) = FR t) →
          (∀ t : TrivialPartial ℚ,
            PolynomialModule.map ℚ (sndKX.restrictScalars ℚ) (F (0, t)) = 0) →
          LinearMap.lTensor (MvPolynomial (Fin 2) ℚ) (sndKX.restrictScalars ℚ)
            (evalMapAt ℚ Deg2CounterAlg (Fin 2) p F
              (evalOnePolyAt ℚ Deg2CounterAlg (Fin 2) q (deg2CounterLprod u v))) =
          evalMapAt ℚ (TrivialPartial ℚ) (Fin 2) p FR
            (evalOnePolyAt ℚ (RankOneLeftSymm ℚ) (Fin 2) q (rankOneLprod ℚ 0 u.1 v.1)) := by
        intro p q u v F FR hF1 hF2
        let F_prod : Deg2CounterAlg →ₗ[ℚ] PolynomialModule ℚ (TrivialPartial ℚ) :=
          { toFun := fun t ↦ FR t.1
            map_add' := fun a b ↦ by simp
            map_smul' := fun r a ↦ by simp }
        have hF_all : ∀ t : Deg2CounterAlg,
            PolynomialModule.map ℚ (sndKX.restrictScalars ℚ) (F t) = F_prod t := fun ⟨t₁, t₂⟩ ↦ by
          have ht : (t₁, t₂) = (t₁, 0) + (0, t₂) := by simp
          change PolynomialModule.map ℚ (sndKX.restrictScalars ℚ) (F (t₁, t₂)) = FR t₁
          conv_lhs => rw [ht, F.map_add, map_add, hF1 t₁, hF2 t₂, add_zero]
        rw [evalMapAt_lTensor ℚ (LinearMap.id : Deg2CounterAlg →ₗ[ℚ] Deg2CounterAlg) sndKX p F
          F_prod hF_all]
        dsimp only [deg2CounterLprod, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [LinearMap.lTensor_id, LinearMap.id_apply, map_add, ← evalOnePolyAt_map]
        have hcomp1 : evalMapAt ℚ (TrivialPartial ℚ) (Fin 2) p F_prod
            (LinearMap.lTensor (MvPolynomial (Fin 2) ℚ) (inlKX.restrictScalars ℚ)
              (evalOnePolyAt ℚ (RankOneLeftSymm ℚ) (Fin 2) q (rankOneLprod ℚ 0 u.1 v.1))) =
            evalMapAt ℚ (TrivialPartial ℚ) (Fin 2) p FR
              (evalOnePolyAt ℚ (RankOneLeftSymm ℚ) (Fin 2) q (rankOneLprod ℚ 0 u.1 v.1)) := by
          rw [← evalMapAt_lTensor ℚ (inlKX.restrictScalars ℚ)
            (LinearMap.id : TrivialPartial ℚ →ₗ[ℚ[X]] _)
            p FR F_prod (fun _ ↦ by simp [inlKX, F_prod, polyMod_map_id])]
          simp only [LinearMap.restrictScalars_id, LinearMap.lTensor_id, LinearMap.id_apply]
        have hcomp2 : evalMapAt ℚ (TrivialPartial ℚ) (Fin 2) p F_prod
            (LinearMap.lTensor (MvPolynomial (Fin 2) ℚ) (inrKX.restrictScalars ℚ)
              (evalOnePolyAt ℚ (TrivialPartial ℚ) (Fin 2) q (deg2TailLprod u.1 v.1))) = 0 := by
          rw [← evalMapAt_lTensor ℚ (inrKX.restrictScalars ℚ)
            (LinearMap.id : TrivialPartial ℚ →ₗ[ℚ[X]] _)
            p 0 F_prod (fun _ ↦ by simp [inrKX, F_prod])]
          simp [evalMapAt_zero_left]
        rw [hcomp1, hcomp2, add_zero]
      have hfl_anti : ∀ s : RankOneLeftSymm ℚ,
          (deg2TailLprod.flip z.1) ((Polynomial.X : ℚ[X]) • s) =
            -((Polynomial.X : ℚ[X]) • deg2TailLprod.flip z.1 s) := fun s ↦ by
        simp only [LinearMap.flip_apply, deg2TailLprod_apply, smul_eq_mul, Polynomial.mul_comp,
          Polynomial.X_comp, neg_mul, map_neg]
        rw [show Polynomial.X * s.comp (-Polynomial.X) * z.1 * Polynomial.X ^ 2 =
            Polynomial.X * (s.comp (-Polynomial.X) * z.1 * Polynomial.X ^ 2) by ring,
          ← smul_eq_mul, LinearEquiv.map_smul]
      have h_conf : ∀ (u₁ : RankOneLeftSymm ℚ) (s : RankOneLeftSymm ℚ),
          deg2TailLprod u₁ ((Polynomial.X : ℚ[X]) • s) =
            shiftMul ℚ (TrivialPartial ℚ) (deg2TailLprod u₁ s) := fun u₁ s ↦ by
        rw [shiftMul_trivialPartial_eq]
        simp only [deg2TailLprod_apply, smul_eq_mul]
        rw [show u₁.comp (-Polynomial.X) * (Polynomial.X * s) * Polynomial.X ^ 2 =
            Polynomial.X * (u₁.comp (-Polynomial.X) * s * Polynomial.X ^ 2) by ring,
          ← smul_eq_mul, LinearEquiv.map_smul]
      have hflip1 : deg2TailLprod.flip z.1 1 =
          (trivPolyEquiv ℚ).symm (z.1 * Polynomial.X ^ 2) := by
        simp [deg2TailLprod_apply]
      have hin1 : ∀ u₁ : RankOneLeftSymm ℚ, deg2TailLprod u₁ 1 =
          (trivPolyEquiv ℚ).symm (u₁.comp (-Polynomial.X) * Polynomial.X ^ 2) := fun u₁ ↦ by
        simp [deg2TailLprod_apply]
      have hzero1 : ∀ p : RankOneLeftSymm ℚ, deg2TailLprod 0 p = 0 := fun p ↦ by simp
      have hzero2 : ∀ p : RankOneLeftSymm ℚ, deg2TailLprod p 0 = 0 := fun p ↦ by simp
      simp only [map_sub]
      rw [hsnd (x0 + x1) x0 x y (deg2CounterLprod.flip z) (deg2TailLprod.flip z.1)
          (fun t ↦ by
            dsimp only [deg2CounterLprod, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.flip_apply,
              sndKX]
            simp only [map_add, hsnd_inl, hsnd_inr, zero_add])
          (fun t ↦ by
            dsimp only [deg2CounterLprod, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.flip_apply,
              sndKX]
            simp only [map_add, hsnd_inl, hsnd_inr, zero_add, hzero1]),
        hsnd x0 x1 y z (deg2CounterLprod x) (deg2TailLprod x.1)
          (fun t ↦ by
            dsimp only [deg2CounterLprod, LinearMap.coe_mk, AddHom.coe_mk, sndKX]
            simp only [map_add, hsnd_inl, hsnd_inr, zero_add])
          (fun t ↦ by
            dsimp only [deg2CounterLprod, LinearMap.coe_mk, AddHom.coe_mk, sndKX]
            simp only [map_add, hsnd_inl, hsnd_inr, zero_add, hzero2]),
        hsnd (x0 + x1) x1 y x (deg2CounterLprod.flip z) (deg2TailLprod.flip z.1)
          (fun t ↦ by
            dsimp only [deg2CounterLprod, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.flip_apply,
              sndKX]
            simp only [map_add, hsnd_inl, hsnd_inr, zero_add])
          (fun t ↦ by
            dsimp only [deg2CounterLprod, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.flip_apply,
              sndKX]
            simp only [map_add, hsnd_inl, hsnd_inr, zero_add, hzero1]),
        hsnd x1 x0 x z (deg2CounterLprod y) (deg2TailLprod y.1)
          (fun t ↦ by
            dsimp only [deg2CounterLprod, LinearMap.coe_mk, AddHom.coe_mk, sndKX]
            simp only [map_add, hsnd_inl, hsnd_inr, zero_add])
          (fun t ↦ by
            dsimp only [deg2CounterLprod, LinearMap.coe_mk, AddHom.coe_mk, sndKX]
            simp only [map_add, hsnd_inl, hsnd_inr, zero_add, hzero2]),
        hx01, hx0, hx1,
        evalMapAt_triv_of_anti (deg2TailLprod.flip z.1) (z.1 * Polynomial.X ^ 2) hflip1 hfl_anti
          (X0 + X1) X0 x.1 y.1,
        evalMapAt_triv_of_conf (deg2TailLprod x.1) (x.1.comp (-Polynomial.X) * Polynomial.X ^ 2)
          (hin1 x.1) (h_conf x.1) X0 X1 y.1 z.1,
        evalMapAt_triv_of_anti (deg2TailLprod.flip z.1) (z.1 * Polynomial.X ^ 2) hflip1 hfl_anti
          (X0 + X1) X1 y.1 x.1,
        evalMapAt_triv_of_conf (deg2TailLprod y.1) (y.1.comp (-Polynomial.X) * Polynomial.X ^ 2)
          (hin1 y.1) (h_conf y.1) X1 X0 x.1 z.1]
      rw [← sub_tmul, ← sub_tmul]
      congr 1
      have hneg0 : -(X0 + X1) + X0 = -X1 := by ring
      have hneg1 : -(X0 + X1) + X1 = -X0 := by ring
      have hcomm : X1 + X0 = X0 + X1 := add_comm X1 X0
      rw [hneg0, hneg1, hcomm]
      simp only [map_mul, map_pow, Polynomial.aeval_comp, map_neg, Polynomial.aeval_X]
      ring

end Deg2Counterexample

section CochainPhiZeroMk

private lemma chomEvalAt_neg_partialEnd_pow {K A M : Type*} [CommRing K]
    [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
    (b : A) (k : ℕ) (h : ConformalLinearMap K A M) :
    chomEvalAt K M b ((((-partialEnd K (ConformalLinearMap K A M)) ^ k) h)) =
      (Polynomial.X : K[X]) ^ k • h b := by
  induction k generalizing h with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, LinearMap.neg_apply, partialEnd_apply,
      ConformalLinearMap.neg_apply, ConformalLinearMap.partial_smul_apply, neg_neg,
      smul_smul, ← pow_succ]

private lemma evalOnePolyAt_chomEvalAt_evalPolyEnd_neg_partial {K A M : Type*} [CommRing K]
    [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
    (b : A) (P : PolynomialModule K (ConformalLinearMap K A M)) :
    evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0)
        (chomEvalAt K M b (evalPolyEnd (-partialEnd K (ConformalLinearMap K A M)) LinearMap.id P)) =
      evalMapAt K M (Fin 1) (MvPolynomial.X 0) (chomEvalAt K M b)
        (evalOnePolyAt K (ConformalLinearMap K A M) (Fin 1) (MvPolynomial.X 0) P) := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single k h =>
    have hpow : ∀ n : ℕ,
        evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0) ((Polynomial.X : K[X]) ^ n • h b) =
          polyEndHom K M (Fin 1) ((MvPolynomial.X 0) ^ n)
            (evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0) (h b)) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [pow_succ', mul_smul, evalOnePolyAt_X_smul, ihn, pow_succ', map_mul, mul_apply_eq_comp]
    rw [evalPolyEnd_single, LinearMap.id_apply, chomEvalAt_neg_partialEnd_pow, hpow,
      evalMapAt_evalOnePolyAt_single_of_anticonformal K (MvPolynomial.X 0) (MvPolynomial.X 0)
        (chomEvalAt K M b) (fun u ↦ u.partial_smul_apply b),
      substPartial_X, chomEvalAt_apply]

private lemma evalOnePolyAt_zero_eq {K N : Type*} [CommRing K] [AddCommGroup N] [Module K N]
    [Module K[X] N] [IsScalarTower K K[X] N] (Q : PolynomialModule K N) :
    evalOnePolyAt K N (Fin 1) 0 Q = (1 : MvPolynomial (Fin 1) K) ⊗ₜ[K] Q.coeff 0 := by
  induction Q using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, PolynomialModule.coeff_add, Finsupp.add_apply, tmul_add, hx, hy]
  | single k n =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [evalOnePolyAt_single, zero_pow (Nat.succ_ne_zero k'), map_zero, LinearMap.zero_apply]
      simp [PolynomialModule.coeff_single]

private lemma cochainPhi_lieCoboundaryZero_mk {K A M : Type*} [CommRing K]
    [AddCommGroup A] [Module K A] [Module K[X] A] [IsScalarTower K K[X] A]
    [LeftSymmetricConformalAlgebra K A]
    [AddCommGroup M] [Module K M] [Module K[X] M] [IsScalarTower K K[X] M]
    [LeftSymmetricConformalModule K A M] [Module.Finite K[X] A]
    (f : ConformalLinearMap K A M) :
    cochainPhi K A M 0
        (lieCoboundaryZero K (SubAdjacentLie A) (ConformalLinearMap K A M)
          (Submodule.Quotient.mk f)) =
      -leftSymmCoboundary K A M 0
        ((leftSymmCochainOneEquiv K A M).symm (ConformalLinearMap.zeroEval f)) := by
  apply LeftSymmCochain.ext
  intro v
  let a := v 0
  let b := v 1
  let g₀ := ConformalLinearMap.zeroEval f
  rw [LeftSymmCochain.neg_apply, leftSymmCoboundary_zero, LinearEquiv.apply_symm_apply,
    leftSymmCochainTwoEquiv_symm_apply, leftSymmModuleCoboundaryOne_apply, cochainPhi_apply,
    cochainPhiFun_def]
  have hsum1 : (∑ i : Fin 1, (MvPolynomial.X i : MvPolynomial (Fin 1) K[X])) = MvPolynomial.X 0 :=
    Fin.sum_univ_one _
  have hlast : v (Fin.last 1) = b := rfl
  have hv0 : (SubAdjacentLie.equiv K A).symm (v (Fin.castSucc 0)) =
      (SubAdjacentLie.equiv K A).symm a := rfl
  rw [hsum1, hlast, lieCoboundaryZero_mk, polySubst_tmul, map_one, map_one, one_apply_eq_self,
    evalMapAt_one_tmul, map_neg, map_neg, evalOnePolyAt_chomEvalAt_evalPolyEnd_neg_partial]
  have hxp_free : ∀ ξ : MvPolynomial (Fin 1) K[X],
      substPartial K ξ (MvPolynomial.X 0) = MvPolynomial.X 0 := fun ξ ↦ by simp
  have hlsmul_eq : (LieConformalModule.lsmul (K := K) (R := SubAdjacentLie A)
      (M := ConformalLinearMap K A M)) = chomSubAdjLsmul K A M := rfl
  rw [hlsmul_eq, hv0,
    chomSubAdjLsmul_eval K A M (MvPolynomial.X 0) (MvPolynomial.X 0) hxp_free hxp_free _ f b,
    sub_self, evalOnePolyAt_zero_eq, evalOnePolyAt_zero_eq, evalMapAt_one_tmul,
    evalMapAt_one_tmul]
  have h1 : (f b).coeff 0 = g₀ b := rfl
  have h2 : (f a).coeff 0 = g₀ a := rfl
  have ha_val : ((SubAdjacentLie.equiv K A).symm a).val = a := rfl
  have h3 : evalMapAt K M (Fin 1) 0 f.toLinearMap
        (evalOnePolyAt K A (Fin 1) (MvPolynomial.X 0)
          (LeftSymmetricConformalAlgebra.lprod a b)) =
      evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0)
        (PolynomialModule.map K (g₀.restrictScalars K)
          (LeftSymmetricConformalAlgebra.lprod a b)) := by
    generalize LeftSymmetricConformalAlgebra.lprod (K := K) a b = R
    induction R using PolynomialModule.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single k u =>
      have hk : evalOnePolyAt K A (Fin 1) (MvPolynomial.X 0) (PolynomialModule.single K k u) =
          ((MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ k) ⊗ₜ[K] u := by
        rw [evalOnePolyAt_single, show (MvPolynomial.X 0 : MvPolynomial (Fin 1) K[X]) ^ k =
          MvPolynomial.map (algebraMap K K[X]) ((MvPolynomial.X 0) ^ k) from by simp,
          polyEndHom_map_algebraMap, smul_tmul', smul_eq_mul, mul_one]
      have hkM : evalOnePolyAt K M (Fin 1) (MvPolynomial.X 0)
            (PolynomialModule.single K k (g₀ u)) =
          ((MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ k) ⊗ₜ[K] g₀ u := by
        rw [evalOnePolyAt_single, show (MvPolynomial.X 0 : MvPolynomial (Fin 1) K[X]) ^ k =
          MvPolynomial.map (algebraMap K K[X]) ((MvPolynomial.X 0) ^ k) from by simp,
          polyEndHom_map_algebraMap, smul_tmul', smul_eq_mul, mul_one]
      rw [hk, evalMapAt_tmul, evalOnePolyAt_zero_eq, smul_tmul', smul_eq_mul, mul_one,
        PolynomialModule.map_single, LinearMap.coe_restrictScalars, hkM]
      rfl
  rw [ha_val, h1, h2, h3, ← map_add, ← map_sub]
  rfl

end CochainPhiZeroMk

section Deg2Prop314Counterexample

private lemma evalMapAt_triv_deg2CounterLprod (p q : MvPolynomial (Fin 2) ℚ)
    (u v : Deg2CounterAlg)
    (F : Deg2CounterAlg →ₗ[ℚ] PolynomialModule ℚ (TrivialPartial ℚ))
    (hF0 : ∀ t : TrivialPartial ℚ, F (0, t) = 0) :
    let FR : RankOneLeftSymm ℚ →ₗ[ℚ] PolynomialModule ℚ (TrivialPartial ℚ) :=
      { toFun := fun s ↦ F (s, 0)
        map_add' := fun s₁ s₂ ↦ by
          rw [← F.map_add, Prod.mk_add_mk, add_zero]
        map_smul' := fun r s ↦ by
          simp only [RingHom.id_apply]
          rw [← F.map_smul, Prod.smul_mk, smul_zero] }
    evalMapAt ℚ (TrivialPartial ℚ) (Fin 2) (MvPolynomial.map (algebraMap ℚ ℚ[X]) p) F
        (evalOnePolyAt ℚ Deg2CounterAlg (Fin 2) (MvPolynomial.map (algebraMap ℚ ℚ[X]) q)
          (deg2CounterLprod u v)) =
      evalMapAt ℚ (TrivialPartial ℚ) (Fin 2) (MvPolynomial.map (algebraMap ℚ ℚ[X]) p) FR
        (evalOnePolyAt ℚ (RankOneLeftSymm ℚ) (Fin 2) (MvPolynomial.map (algebraMap ℚ ℚ[X]) q)
          (rankOneLprod ℚ 0 u.1 v.1)) := by
  intro FR
  let fstKX := LinearMap.fst ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)
  let idT : TrivialPartial ℚ →ₗ[ℚ[X]] TrivialPartial ℚ := LinearMap.id
  have hF_eq : ∀ t : Deg2CounterAlg,
      PolynomialModule.map ℚ (idT.restrictScalars ℚ) (F t) = FR (fstKX.restrictScalars ℚ t) := by
    intro ⟨t₁, t₂⟩
    rw [show (idT.restrictScalars ℚ) = LinearMap.id from rfl, polyMod_map_id]
    have ht : (t₁, t₂) = (t₁, 0) + (0, t₂) := by simp
    conv_lhs => rw [ht, F.map_add, hF0 t₂, add_zero]
    rfl
  have hlT := evalMapAt_lTensor ℚ (fstKX.restrictScalars ℚ) idT
    (MvPolynomial.map (algebraMap ℚ ℚ[X]) p) F FR hF_eq
    (evalOnePolyAt ℚ Deg2CounterAlg (Fin 2) (MvPolynomial.map (algebraMap ℚ ℚ[X]) q)
      (deg2CounterLprod u v))
  simp only [idT, LinearMap.restrictScalars_id, LinearMap.lTensor_id, LinearMap.id_apply] at hlT
  rw [hlT]
  congr 1
  dsimp only [deg2CounterLprod, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_add, map_add, evalOnePolyAt_map, evalOnePolyAt_map, ← polyMod_map_comp,
    ← polyMod_map_comp]
  have hc1 : (fstKX.restrictScalars ℚ).comp
      ((LinearMap.inl ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)).restrictScalars ℚ) =
      LinearMap.id := rfl
  have hc2 : (fstKX.restrictScalars ℚ).comp
      ((LinearMap.inr ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)).restrictScalars ℚ) = 0 := rfl
  rw [hc1, hc2, polyMod_map_id, polyMod_map_zero_lin, map_zero, add_zero]

private lemma mvPoly_coeff_aeval_sum (g : ℚ[X]) (a b : ℕ) :
    MvPolynomial.lcoeff ℚ (Finsupp.single 0 a + Finsupp.single 1 b)
        (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) g) =
      ((a + b).choose a : ℚ) * g.coeff (a + b) := by
  let X0 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ h₁ h₂ => simp only [map_add, Polynomial.coeff_add, h₁, h₂, mul_add]
  | monomial j c =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    have hpow : (X0 + X1) ^ j = ∑ i ∈ Finset.range (j + 1),
        MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 (j - i))
          (j.choose i : ℚ) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← map_natCast (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ), MvPolynomial.C_apply,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
        mul_one, one_mul, add_zero]
    rw [hpow, Finset.mul_sum, MvPolynomial.lcoeff_apply]
    simp only [MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial, zero_add,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases hj : j = a + b
    · subst hj
      have ha_mem : a ∈ Finset.range (a + b + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single a (fun i _ hia ↦ ?_) (fun h ↦ absurd ha_mem h)]
      · simp [mul_comm]
      · split_ifs with h
        · exact (hia (by simpa using Finsupp.ext_iff.mp h 0)).elim
        · rfl
    · simp only [Finsupp.single_apply, hj, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      split_ifs with h
      · have h0 : i = a := by simpa using Finsupp.ext_iff.mp h 0
        have h1 : j - i = b := by simpa using Finsupp.ext_iff.mp h 1
        omega
      · rfl

private lemma mvPoly_coeff_aeval_X0_single (g : ℚ[X]) (a b : ℕ) :
    MvPolynomial.lcoeff ℚ (Finsupp.single 0 a + Finsupp.single 1 b)
        (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) g) =
      if b = 0 then g.coeff a else 0 := by
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ h₁ h₂ =>
    simp only [map_add, Polynomial.coeff_add, h₁, h₂]
    split_ifs <;> simp
  | monomial j c =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.C_apply,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, zero_add, mul_one,
      MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases hb : b = 0
    · subst hb
      simp only [Finsupp.single_zero, add_zero, ↓reduceIte]
      by_cases hja : j = a
      · subst hja; simp
      · have hne : Finsupp.single (0 : Fin 2) j ≠ Finsupp.single 0 a := fun h ↦
          hja (by simpa using Finsupp.ext_iff.mp h 0)
        simp [hne, hja]
    · simp only [hb, ↓reduceIte]
      split_ifs with h
      · have h1 := Finsupp.ext_iff.mp h 1
        simp at h1
        exact (hb h1.symm).elim
      · rfl

private lemma mvPoly_coeff_aeval_X1_single (g : ℚ[X]) (a b : ℕ) :
    MvPolynomial.lcoeff ℚ (Finsupp.single 0 a + Finsupp.single 1 b)
        (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) g) =
      if a = 0 then g.coeff b else 0 := by
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ h₁ h₂ =>
    simp only [map_add, Polynomial.coeff_add, h₁, h₂]
    split_ifs <;> simp
  | monomial j c =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.C_apply,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, zero_add, mul_one,
      MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases ha : a = 0
    · subst ha
      simp only [Finsupp.single_zero, zero_add, ↓reduceIte]
      by_cases hjb : j = b
      · subst hjb; simp
      · have hne : Finsupp.single (1 : Fin 2) j ≠ Finsupp.single 1 b := fun h ↦
          hjb (by simpa using Finsupp.ext_iff.mp h 1)
        simp [hne, hjb]
    · simp only [ha, ↓reduceIte]
      split_ifs with h
      · have h0 := Finsupp.ext_iff.mp h 0
        simp at h0
        exact (ha h0.symm).elim
      · rfl

private lemma poly_eq_deg12_of_cocycle_rel (f : ℚ[X])
    (hrel :
      (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) *
          Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) f =
        (MvPolynomial.X 0 + MvPolynomial.X 1) *
          (Polynomial.aeval (MvPolynomial.X 0) f - Polynomial.aeval (MvPolynomial.X 1) f)) :
    f = Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 2) * Polynomial.X ^ 2 := by
  let X0 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
  have hev : ∀ (v : Fin 2 → ℚ) (p : MvPolynomial (Fin 2) ℚ) (g : ℚ[X]),
      MvPolynomial.eval v (Polynomial.aeval p g) = Polynomial.eval (MvPolynomial.eval v p) g := by
    intro v p g
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ => simp only [map_add, Polynomial.eval_add, h₁, h₂]
    | monomial k c => simp
  have hf0 : f.coeff 0 = 0 := by
    have h10 := congrArg (MvPolynomial.eval ![1, 0]) hrel
    simp only [map_mul, map_sub, map_add, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hev] at h10
    norm_num at h10
    rw [Polynomial.coeff_zero_eq_eval_zero]
    linarith
  have hf3 : ∀ n : ℕ, f.coeff (n + 3) = 0 := by
    intro n
    let α : Fin 2 →₀ ℕ := Finsupp.single 0 (n + 3) + Finsupp.single 1 1
    have hα0 : α = Finsupp.single 0 1 + (Finsupp.single 0 (n + 2) + Finsupp.single 1 1) := by
      ext i; fin_cases i <;> simp [α]; omega
    have hα1 : α = Finsupp.single 1 1 + (Finsupp.single 0 (n + 3) + Finsupp.single 1 0) := by
      ext i; fin_cases i <;> simp [α]
    have hx0m : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.monomial (Finsupp.single 0 1) 1 := by
      rw [← pow_one (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ), MvPolynomial.X_pow_eq_monomial]
    have hx1m : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.monomial (Finsupp.single 1 1) 1 := by
      rw [← pow_one (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ), MvPolynomial.X_pow_eq_monomial]
    have hmulX0 : ∀ P : MvPolynomial (Fin 2) ℚ,
        MvPolynomial.lcoeff ℚ α (X0 * P) =
          MvPolynomial.lcoeff ℚ (Finsupp.single 0 (n + 2) + Finsupp.single 1 1) P := by
      intro P
      rw [hα0, MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply]
      change (MvPolynomial.X 0 * P).coeff _ = _
      rw [hx0m, MvPolynomial.coeff_monomial_mul, one_mul]
    have hmulX1 : ∀ P : MvPolynomial (Fin 2) ℚ,
        MvPolynomial.lcoeff ℚ α (X1 * P) =
          MvPolynomial.lcoeff ℚ (Finsupp.single 0 (n + 3) + Finsupp.single 1 0) P := by
      intro P
      rw [hα1, MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply]
      change (MvPolynomial.X 1 * P).coeff _ = _
      rw [hx1m, MvPolynomial.coeff_monomial_mul, one_mul]
    have hcoeff := congrArg (MvPolynomial.lcoeff ℚ α) hrel
    change MvPolynomial.lcoeff ℚ α ((X0 - X1) * Polynomial.aeval (X0 + X1) f) =
      MvPolynomial.lcoeff ℚ α
        ((X0 + X1) * (Polynomial.aeval X0 f - Polynomial.aeval X1 f)) at hcoeff
    rw [sub_mul, add_mul, map_sub, map_add, hmulX0, hmulX1, hmulX0, hmulX1, map_sub, map_sub,
      mvPoly_coeff_aeval_sum, mvPoly_coeff_aeval_sum, mvPoly_coeff_aeval_X0_single,
      mvPoly_coeff_aeval_X1_single, mvPoly_coeff_aeval_X0_single,
      mvPoly_coeff_aeval_X1_single] at hcoeff
    have hch1 : ((n + 2) + 1).choose (n + 2) = n + 3 := by
      have hsym := Nat.choose_symm (n := n + 3) (k := 1) (by omega)
      have heq : (n + 3) - 1 = n + 2 := by omega
      rw [heq, Nat.choose_one_right] at hsym
      exact hsym
    have hch2 : ((n + 3) + 0).choose (n + 3) = 1 := by simp
    simp only [hch1, hch2, add_zero, Nat.cast_one, one_mul] at hcoeff
    have hzero_if : (if (1 : ℕ) = 0 then f.coeff (n + 2) else 0) = 0 := by simp
    have hzero_if2 : (if n + 2 = 0 then f.coeff 1 else 0) = 0 := by simp
    have hzero_if3 : (if n + 3 = 0 then f.coeff 0 else 0) = 0 := by simp
    simp only [hzero_if, hzero_if2, hzero_if3, sub_zero, zero_add, ↓reduceIte] at hcoeff
    have hmul_zero : ((n : ℚ) + 1) * f.coeff (n + 3) = 0 := by
      push_cast at hcoeff
      linarith
    exact (mul_eq_zero.mp hmul_zero).resolve_left (by positivity)
  ext k
  rcases k with _ | _ | _ | n
  · simp [hf0]
  · simp
  · simp
  · rw [hf3 n]
    simp

/-- Degree-$2$ counterexample to Proposition 3.14 when $A$ has $\mathbb{Q}[\partial]$-torsion:
for $A = \mathrm{Deg2CounterAlg}$ with trivial module $M = \mathrm{TrivialPartial}\,\mathbb{Q}$,
$H^1_{\mathrm{Lie}}(g(A), \mathrm{CHom}(A, M)) \ne 0$ while $H^2(A, M) = 0$. -/
theorem not_prop314_deg2_torsion :
    let _ : Module.Finite ℚ[X] Deg2CounterAlg := finite_deg2CounterAlg
    let _ : LeftSymmetricConformalAlgebra ℚ Deg2CounterAlg := deg2CounterAlg
    let _ : LeftSymmetricConformalModule ℚ Deg2CounterAlg (TrivialPartial ℚ) :=
      trivialZeroMod ℚ Deg2CounterAlg (TrivialPartial ℚ)
    Nontrivial (LieConformalCohomologyOne ℚ (SubAdjacentLie Deg2CounterAlg)
        (ConformalLinearMap ℚ Deg2CounterAlg (TrivialPartial ℚ))) ∧
      Subsingleton (LeftSymmCohomology ℚ Deg2CounterAlg (TrivialPartial ℚ) 0) ∧
      ¬ Nonempty (LieConformalCohomologyOne ℚ (SubAdjacentLie Deg2CounterAlg)
          (ConformalLinearMap ℚ Deg2CounterAlg (TrivialPartial ℚ)) ≃ₗ[ℚ]
        LeftSymmCohomology ℚ Deg2CounterAlg (TrivialPartial ℚ) 0) := by
  let _ : Module.Finite ℚ[X] Deg2CounterAlg := finite_deg2CounterAlg
  let _ : LeftSymmetricConformalAlgebra ℚ Deg2CounterAlg := deg2CounterAlg
  let _ : LeftSymmetricConformalModule ℚ Deg2CounterAlg (TrivialPartial ℚ) :=
    trivialZeroMod ℚ Deg2CounterAlg (TrivialPartial ℚ)
  have hsub : Subsingleton (LeftSymmCohomology ℚ Deg2CounterAlg (TrivialPartial ℚ) 0) := by
    refine ⟨fun x y ↦ ?_⟩
    rw [← sub_eq_zero]
    refine Quotient.inductionOn₂ x y fun a b ↦ ?_
    change Submodule.Quotient.mk a - Submodule.Quotient.mk b = 0
    rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    obtain ⟨η, hη⟩ := a - b
    change η ∈ LeftSymmCoboundarySubmodule ℚ Deg2CounterAlg (TrivialPartial ℚ) 0
    rw [mem_leftSymmCocycle_iff, leftSymmCoboundary_one_eq_zero_iff] at hη
    let ω : LeftSymmTwoCochain ℚ Deg2CounterAlg (TrivialPartial ℚ) :=
      leftSymmCochainTwoEquiv ℚ Deg2CounterAlg (TrivialPartial ℚ) η
    have hω_anti : ∀ a b : Deg2CounterAlg,
        ω ((Polynomial.X : ℚ[X]) • a) b = -((Polynomial.X : ℚ[X]) • ω a b) :=
      fun a b ↦ ω.map_partial_left a b
    have hω_conf : ∀ a b : Deg2CounterAlg,
        ω a ((Polynomial.X : ℚ[X]) • b) = (Polynomial.X : ℚ[X]) • ω a b := fun a b ↦ by
      rw [ω.map_partial_right, shiftMul_trivialPartial_eq]
    have hvanL : ∀ (u : TrivialPartial ℚ) (b : Deg2CounterAlg), ω (0, u) b = 0 := by
      intro u b
      have h0 : ((Polynomial.X : ℚ[X]) • ((0 : RankOneLeftSymm ℚ), u)) = 0 := by
        simp [Prod.smul_mk, trivialPartial_X_smul]
      have h1 := hω_anti (0, u) b
      rw [h0, ω.map_zero_left] at h1
      have h2 : Polynomial.X * trivPolyEquiv ℚ (ω (0, u) b) = 0 := by
        have h3 := congrArg (trivPolyEquiv ℚ) h1
        simp only [map_zero, map_neg, LinearEquiv.map_smul, smul_eq_mul, zero_eq_neg,
          mul_eq_zero] at h3
        rcases h3 with hX | hp
        · exact (Polynomial.X_ne_zero hX).elim
        · rw [hp, mul_zero]
      exact (trivPolyEquiv ℚ).injective (by simpa [Polynomial.X_ne_zero] using h2)
    have hvanR : ∀ (a : Deg2CounterAlg) (v : TrivialPartial ℚ), ω a (0, v) = 0 := by
      intro a v
      have h0 : ((Polynomial.X : ℚ[X]) • ((0 : RankOneLeftSymm ℚ), v)) = 0 := by
        simp [Prod.smul_mk, trivialPartial_X_smul]
      have h1 := hω_conf a (0, v)
      rw [h0, ω.map_zero_right] at h1
      have h2 := congrArg (trivPolyEquiv ℚ) h1
      simp only [map_zero, LinearEquiv.map_smul, smul_eq_mul, zero_eq_mul] at h2
      rcases h2 with hX | hp
      · exact (Polynomial.X_ne_zero hX).elim
      · exact (trivPolyEquiv ℚ).injective (by simpa using hp)
    let f : ℚ[X] := trivPolyEquiv ℚ (ω (1, 0) (1, 0))
    have hω_eval : ∀ (p q : RankOneLeftSymm ℚ) (u v : TrivialPartial ℚ),
        trivPolyEquiv ℚ (ω (p, u) (q, v)) = p.comp (-Polynomial.X) * q * f := by
      intro p q u v
      have hp_eq : (p, u) = (p, 0) + (0, u) := by simp
      have hq_eq : (q, v) = (q, 0) + (0, v) := by simp
      rw [hp_eq, hq_eq, ω.map_add_left, ω.map_add_right, ω.map_add_right, hvanL u, hvanR, hvanR,
        add_zero, add_zero, add_zero]
      have hleft : ∀ (r : ℚ[X]) (b : Deg2CounterAlg),
          trivPolyEquiv ℚ (ω (r, (0 : TrivialPartial ℚ)) b) =
            r.comp (-Polynomial.X) * trivPolyEquiv ℚ (ω (1, 0) b) := by
        intro r b
        induction r using Polynomial.induction_on' with
        | add r₁ r₂ h₁ h₂ =>
          have hr : (r₁ + r₂, (0 : TrivialPartial ℚ)) = (r₁, 0) + (r₂, 0) := by simp
          rw [hr, ω.map_add_left, map_add, h₁, h₂, Polynomial.add_comp, add_mul]
        | monomial k c =>
          have hpow : ∀ (j : ℕ),
              trivPolyEquiv ℚ (ω (Polynomial.X ^ j, (0 : TrivialPartial ℚ)) b) =
                (-Polynomial.X) ^ j * trivPolyEquiv ℚ (ω (1, 0) b) := fun j ↦ by
            induction j with
            | zero => simp
            | succ j ih =>
              have hX : ((Polynomial.X ^ (j + 1) : ℚ[X]), (0 : TrivialPartial ℚ)) =
                  (Polynomial.X : ℚ[X]) • ((Polynomial.X ^ j : ℚ[X]), (0 : TrivialPartial ℚ)) :=
                Prod.ext (by rw [Prod.smul_fst, smul_eq_mul, pow_succ']) (by simp)
              rw [hX, hω_anti, map_neg, LinearEquiv.map_smul, smul_eq_mul, ih, pow_succ']
              ring
          have hsc : ((Polynomial.monomial k c : ℚ[X]), (0 : TrivialPartial ℚ)) =
              c • ((Polynomial.X ^ k : ℚ[X]), (0 : TrivialPartial ℚ)) :=
            Prod.ext
              (by rw [Prod.smul_fst, Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial])
              (by simp)
          rw [hsc, ω.map_smul_left, trivPolyEquiv_smul, hpow,
            ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.X_pow_comp, Algebra.smul_def, Polynomial.algebraMap_eq]
          ring
      have hright : ∀ (r : ℚ[X]),
          trivPolyEquiv ℚ (ω (1, (0 : TrivialPartial ℚ)) (r, (0 : TrivialPartial ℚ))) = r * f := by
        intro r
        induction r using Polynomial.induction_on' with
        | add r₁ r₂ h₁ h₂ =>
          have hr : (r₁ + r₂, (0 : TrivialPartial ℚ)) = (r₁, 0) + (r₂, 0) := by simp
          rw [hr, ω.map_add_right, map_add, h₁, h₂, add_mul]
        | monomial k c =>
          have hpow : ∀ (j : ℕ),
              trivPolyEquiv ℚ (ω (1, (0 : TrivialPartial ℚ)) (Polynomial.X ^ j, 0)) =
                Polynomial.X ^ j * f := fun j ↦ by
            induction j with
            | zero => simp [f]
            | succ j ih =>
              have hX : ((Polynomial.X ^ (j + 1) : ℚ[X]), (0 : TrivialPartial ℚ)) =
                  (Polynomial.X : ℚ[X]) • ((Polynomial.X ^ j : ℚ[X]), (0 : TrivialPartial ℚ)) :=
                Prod.ext (by rw [Prod.smul_fst, smul_eq_mul, pow_succ']) (by simp)
              rw [hX, hω_conf, LinearEquiv.map_smul, smul_eq_mul, ih, pow_succ']
              ring
          have hsc : ((Polynomial.monomial k c : ℚ[X]), (0 : TrivialPartial ℚ)) =
              c • ((Polynomial.X ^ k : ℚ[X]), (0 : TrivialPartial ℚ)) :=
            Prod.ext
              (by rw [Prod.smul_fst, Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial])
              (by simp)
          rw [hsc, ω.map_smul_right, trivPolyEquiv_smul, hpow,
            ← Polynomial.C_mul_X_pow_eq_monomial, Algebra.smul_def, Polynomial.algebraMap_eq]
          ring
      rw [hleft p (q, 0), hright q]
      ring
    have hcoc111 := hη (1, 0) (1, 0) (1, 0)
    have hl0 : LeftSymmetricConformalModule.lsmul (K := ℚ) (A := Deg2CounterAlg)
        (M := TrivialPartial ℚ) = 0 := rfl
    have hr0 : LeftSymmetricConformalModule.rsmul (K := ℚ) (A := Deg2CounterAlg)
        (M := TrivialPartial ℚ) = 0 := rfl
    have hfl0 : (0 : TrivialPartial ℚ →ₗ[ℚ] Deg2CounterAlg →ₗ[ℚ]
        PolynomialModule ℚ (TrivialPartial ℚ)).flip (1, 0) = 0 := LinearMap.ext fun _ ↦ rfl
    simp only [hl0, hr0, hfl0, evalMapAt_zero_left, LinearMap.zero_apply, add_zero,
      sub_zero] at hcoc111
    let X0 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let X1 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    let x0 : MvPolynomial (Fin 2) ℚ[X] := MvPolynomial.X 0
    let x1 : MvPolynomial (Fin 2) ℚ[X] := MvPolynomial.X 1
    have hx0 : x0 = MvPolynomial.map (algebraMap ℚ ℚ[X]) X0 := by simp [x0, X0]
    have hx1 : x1 = MvPolynomial.map (algebraMap ℚ ℚ[X]) X1 := by simp [x1, X1]
    have hx01 : x0 + x1 = MvPolynomial.map (algebraMap ℚ ℚ[X]) (X0 + X1) := by
      simp [x0, x1, X0, X1]
    have hlp_eq : LeftSymmetricConformalAlgebra.lprod (K := ℚ) (A := Deg2CounterAlg) =
        deg2CounterLprod := rfl
    change evalMapAt ℚ (TrivialPartial ℚ) (Fin 2) (x0 + x1) (ω.toBilin.flip (1, 0))
          (evalOnePolyAt ℚ Deg2CounterAlg (Fin 2) x0
            (LeftSymmetricConformalAlgebra.lprod (1, 0) (1, 0))) -
        evalMapAt ℚ (TrivialPartial ℚ) (Fin 2) x0 (ω (1, 0))
          (evalOnePolyAt ℚ Deg2CounterAlg (Fin 2) x1
            (LeftSymmetricConformalAlgebra.lprod (1, 0) (1, 0))) =
      evalMapAt ℚ (TrivialPartial ℚ) (Fin 2) (x0 + x1) (ω.toBilin.flip (1, 0))
          (evalOnePolyAt ℚ Deg2CounterAlg (Fin 2) x1
            (LeftSymmetricConformalAlgebra.lprod (1, 0) (1, 0))) -
        evalMapAt ℚ (TrivialPartial ℚ) (Fin 2) x1 (ω (1, 0))
          (evalOnePolyAt ℚ Deg2CounterAlg (Fin 2) x0
            (LeftSymmetricConformalAlgebra.lprod (1, 0) (1, 0))) at hcoc111
    rw [hlp_eq, hx01, hx0, hx1] at hcoc111
    rw [evalMapAt_triv_deg2CounterLprod (X0 + X1) X0 (1, 0) (1, 0) (ω.toBilin.flip (1, 0))
        (fun t ↦ hvanL t (1, 0)),
      evalMapAt_triv_deg2CounterLprod X0 X1 (1, 0) (1, 0) (ω (1, 0)) (hvanR (1, 0)),
      evalMapAt_triv_deg2CounterLprod (X0 + X1) X1 (1, 0) (1, 0) (ω.toBilin.flip (1, 0))
        (fun t ↦ hvanL t (1, 0)),
      evalMapAt_triv_deg2CounterLprod X1 X0 (1, 0) (1, 0) (ω (1, 0)) (hvanR (1, 0))] at hcoc111
    let F₁ : RankOneLeftSymm ℚ →ₗ[ℚ] PolynomialModule ℚ (TrivialPartial ℚ) :=
      { toFun := fun s ↦ ω.toBilin.flip (1, 0) (s, 0)
        map_add' := fun s₁ s₂ ↦ by
          rw [← (ω.toBilin.flip (1, 0)).map_add, Prod.mk_add_mk, add_zero]
        map_smul' := fun r s ↦ by
          simp only [RingHom.id_apply]
          rw [← (ω.toBilin.flip (1, 0)).map_smul, Prod.smul_mk, smul_zero] }
    let F₂ : RankOneLeftSymm ℚ →ₗ[ℚ] PolynomialModule ℚ (TrivialPartial ℚ) :=
      { toFun := fun s ↦ ω (1, 0) (s, 0)
        map_add' := fun s₁ s₂ ↦ by rw [← (ω (1, 0)).map_add, Prod.mk_add_mk, add_zero]
        map_smul' := fun r s ↦ by
          simp only [RingHom.id_apply]
          rw [← (ω (1, 0)).map_smul, Prod.smul_mk, smul_zero] }
    have hF1_eq : F₁ 1 = (trivPolyEquiv ℚ).symm f := by
      simp [F₁, f]
    have hF2_eq : F₂ 1 = (trivPolyEquiv ℚ).symm f := by
      simp [F₂, f]
    have hF1_anti : ∀ s : RankOneLeftSymm ℚ,
        F₁ ((Polynomial.X : ℚ[X]) • s) = -((Polynomial.X : ℚ[X]) • F₁ s) := fun s ↦ by
      have hs : ((Polynomial.X : ℚ[X]) • s, (0 : TrivialPartial ℚ)) =
          (Polynomial.X : ℚ[X]) • (s, 0) := by simp
      change ω ((Polynomial.X : ℚ[X]) • s, 0) (1, 0) = -((Polynomial.X : ℚ[X]) • ω (s, 0) (1, 0))
      rw [hs, hω_anti]
    have hF2_conf : ∀ s : RankOneLeftSymm ℚ,
        F₂ ((Polynomial.X : ℚ[X]) • s) = shiftMul ℚ (TrivialPartial ℚ) (F₂ s) := fun s ↦ by
      have hs : ((Polynomial.X : ℚ[X]) • s, (0 : TrivialPartial ℚ)) =
          (Polynomial.X : ℚ[X]) • (s, 0) := by simp
      change ω (1, 0) ((Polynomial.X : ℚ[X]) • s, 0) =
        shiftMul ℚ (TrivialPartial ℚ) (ω (1, 0) (s, 0))
      rw [hs, ω.map_partial_right]
    change evalMapAt ℚ (TrivialPartial ℚ) (Fin 2) (MvPolynomial.map (algebraMap ℚ ℚ[X]) (X0 + X1))
          F₁ (evalOnePolyAt ℚ (RankOneLeftSymm ℚ) (Fin 2)
            (MvPolynomial.map (algebraMap ℚ ℚ[X]) X0) (rankOneLprod ℚ 0 1 1)) -
        evalMapAt ℚ (TrivialPartial ℚ) (Fin 2) (MvPolynomial.map (algebraMap ℚ ℚ[X]) X0) F₂
          (evalOnePolyAt ℚ (RankOneLeftSymm ℚ) (Fin 2)
            (MvPolynomial.map (algebraMap ℚ ℚ[X]) X1) (rankOneLprod ℚ 0 1 1)) =
      evalMapAt ℚ (TrivialPartial ℚ) (Fin 2) (MvPolynomial.map (algebraMap ℚ ℚ[X]) (X0 + X1)) F₁
          (evalOnePolyAt ℚ (RankOneLeftSymm ℚ) (Fin 2)
            (MvPolynomial.map (algebraMap ℚ ℚ[X]) X1) (rankOneLprod ℚ 0 1 1)) -
        evalMapAt ℚ (TrivialPartial ℚ) (Fin 2) (MvPolynomial.map (algebraMap ℚ ℚ[X]) X1) F₂
          (evalOnePolyAt ℚ (RankOneLeftSymm ℚ) (Fin 2)
            (MvPolynomial.map (algebraMap ℚ ℚ[X]) X0) (rankOneLprod ℚ 0 1 1)) at hcoc111
    rw [evalMapAt_triv_of_anti F₁ f hF1_eq hF1_anti (X0 + X1) X0 1 1,
      evalMapAt_triv_of_conf F₂ f hF2_eq hF2_conf X0 X1 1 1,
      evalMapAt_triv_of_anti F₁ f hF1_eq hF1_anti (X0 + X1) X1 1 1,
      evalMapAt_triv_of_conf F₂ f hF2_eq hF2_conf X1 X0 1 1] at hcoc111
    let unTriv : (MvPolynomial (Fin 2) ℚ ⊗[ℚ] TrivialPartial ℚ) →ₗ[ℚ] MvPolynomial (Fin 2) ℚ :=
      (TensorProduct.rid ℚ (MvPolynomial (Fin 2) ℚ)).toLinearMap.comp
        (LinearMap.lTensor (MvPolynomial (Fin 2) ℚ)
          (Module.AEval.of ℚ ℚ (0 : ℚ)).symm.toLinearMap)
    have hpoly := congrArg unTriv hcoc111
    simp only [unTriv, map_sub, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, TensorProduct.rid_tmul,
      one_smul, map_one, one_mul] at hpoly
    have hrel : (X0 - X1) * Polynomial.aeval (X0 + X1) f =
        (X0 + X1) * (Polynomial.aeval X0 f - Polynomial.aeval X1 f) := by
      rw [show X1 + X0 = X0 + X1 from add_comm X1 X0] at hpoly
      have h1 : -(X0 + X1) + X0 = -X1 := by ring
      have h2 : -(X0 + X1) + X1 = -X0 := by ring
      rw [h1, h2] at hpoly
      calc (X0 - X1) * Polynomial.aeval (X0 + X1) f
          = (-X1 * Polynomial.aeval (X0 + X1) f - (X0 + X1) * Polynomial.aeval X0 f) +
              (X0 * Polynomial.aeval (X0 + X1) f + (X0 + X1) * Polynomial.aeval X0 f) := by ring
        _ = (-X0 * Polynomial.aeval (X0 + X1) f - (X0 + X1) * Polynomial.aeval X1 f) +
              (X0 * Polynomial.aeval (X0 + X1) f + (X0 + X1) * Polynomial.aeval X0 f) := by
            rw [hpoly]
        _ = (X0 + X1) * (Polynomial.aeval X0 f - Polynomial.aeval X1 f) := by ring
    have hf_deg : f = Polynomial.C (f.coeff 1) * Polynomial.X +
        Polynomial.C (f.coeff 2) * Polynomial.X ^ 2 :=
      poly_eq_deg12_of_cocycle_rel f hrel
    let eTriv := Module.AEval.of ℚ ℚ (0 : ℚ)
    let g : Deg2CounterAlg →ₗ[ℚ[X]] TrivialPartial ℚ :=
      { toFun := fun x ↦ -(eTriv (f.coeff 1 * x.1.eval 0) + f.coeff 2 • x.2)
        map_add' := fun x₁ x₂ ↦ by
          simp only [Prod.fst_add, Prod.snd_add, Polynomial.eval_add, mul_add, map_add, smul_add]
          abel
        map_smul' := fun r x ↦ by
          simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            Polynomial.eval_mul]
          apply (Module.AEval.of ℚ ℚ (0 : ℚ)).symm.injective
          simp only [map_neg, map_add, LinearEquiv.map_smul, Module.AEval.of_symm_smul,
            LinearEquiv.symm_apply_apply, Polynomial.aeval_def, smul_eq_mul, eTriv]
          change -(f.coeff 1 * (r.eval 0 * x.1.eval 0) +
              f.coeff 2 * (r.eval 0 * (Module.AEval.of ℚ ℚ (0 : ℚ)).symm x.2)) =
            r.eval 0 * -(f.coeff 1 * x.1.eval 0 +
              f.coeff 2 * (Module.AEval.of ℚ ℚ (0 : ℚ)).symm x.2)
          ring }
    let η₀ : LeftSymmCochain ℚ Deg2CounterAlg (TrivialPartial ℚ) 0 :=
      (leftSymmCochainOneEquiv ℚ Deg2CounterAlg (TrivialPartial ℚ)).symm g
    rw [mem_leftSymmCoboundarySubmodule_iff]
    refine ⟨η₀, ?_⟩
    rw [leftSymmCoboundary_zero]
    simp only [η₀, LinearEquiv.apply_symm_apply]
    apply (leftSymmCochainTwoEquiv ℚ Deg2CounterAlg (TrivialPartial ℚ)).injective
    rw [LinearEquiv.apply_symm_apply]
    change leftSymmModuleCoboundaryOne g = ω
    refine LeftSymmTwoCochain.ext fun ⟨p, u⟩ ⟨q, v⟩ ↦ ?_
    apply (trivPolyEquiv ℚ).injective
    rw [hω_eval p q u v, leftSymmModuleCoboundaryOne_apply]
    simp only [hl0, hr0, LinearMap.zero_apply, zero_add, zero_sub]
    have hprod_eq : LeftSymmetricConformalAlgebra.lprod (K := ℚ) (p, u) (q, v) =
        deg2CounterLprod (p, u) (q, v) := rfl
    rw [hprod_eq, deg2CounterLprod]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, map_neg, ← polyMod_map_comp]
    let g1 : RankOneLeftSymm ℚ →ₗ[ℚ] TrivialPartial ℚ :=
      (g.restrictScalars ℚ).comp
        ((LinearMap.inl ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)).restrictScalars ℚ)
    let g2 : TrivialPartial ℚ →ₗ[ℚ] TrivialPartial ℚ :=
      (g.restrictScalars ℚ).comp
        ((LinearMap.inr ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)).restrictScalars ℚ)
    let hg1_lin : RankOneLeftSymm ℚ →ₗ[ℚ[X]] TrivialPartial ℚ :=
      g.comp (LinearMap.inl ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ))
    have hg1_eq : (hg1_lin.restrictScalars ℚ) = g1 := rfl
    have hg1_gen : PolynomialModule.map ℚ g1 (rankOneGenProd ℚ 0) =
        -(trivPolyEquiv ℚ).symm (Polynomial.C (f.coeff 1) * Polynomial.X) := by
      rw [rankOneGenProd_def, Polynomial.C_0, add_zero, map_add, PolynomialModule.map_single,
        PolynomialModule.map_single]
      have hx_g1 : g1 (Polynomial.X : ℚ[X]) = 0 := by
        simp [g1, g, eTriv]
      have h1_g1 : g1 (1 : ℚ[X]) = -eTriv (f.coeff 1) := by
        simp [g1, g, eTriv]
      rw [hx_g1, h1_g1, PolynomialModule.single_zero, zero_add]
      apply (trivPolyEquiv ℚ).injective
      rw [trivPolyEquiv_single]
      simp only [map_neg, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, eTriv]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
    have hterm1 : PolynomialModule.map ℚ g1 (rankOneLprod ℚ 0 p q) =
        -(trivPolyEquiv ℚ).symm (p.comp (-Polynomial.X) * q * (Polynomial.C (f.coeff 1) *
          Polynomial.X)) := by
      rw [rankOneLprod_apply, PolynomialModule.map_smul, Algebra.algebraMap_self,
        Polynomial.map_id, ← hg1_eq]
      have haeval_shift : ∀ (r : ℚ[X]) (P : PolynomialModule ℚ (RankOneLeftSymm ℚ)),
          PolynomialModule.map ℚ (hg1_lin.restrictScalars ℚ)
              (Polynomial.aeval (shiftMul ℚ (RankOneLeftSymm ℚ)) r P) =
            Polynomial.aeval (shiftMul ℚ (TrivialPartial ℚ)) r
              (PolynomialModule.map ℚ (hg1_lin.restrictScalars ℚ) P) := fun r P ↦ by
        induction r using Polynomial.induction_on' with
        | add r₁ r₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
        | monomial k c =>
          have hpow : ∀ (j : ℕ) (Q : PolynomialModule ℚ (RankOneLeftSymm ℚ)),
              PolynomialModule.map ℚ (hg1_lin.restrictScalars ℚ)
                  ((shiftMul ℚ (RankOneLeftSymm ℚ) ^ j) Q) =
                (shiftMul ℚ (TrivialPartial ℚ) ^ j)
                  (PolynomialModule.map ℚ (hg1_lin.restrictScalars ℚ) Q) := fun j Q ↦ by
            induction j with
            | zero => simp
            | succ j ih =>
              rw [pow_succ', mul_apply_eq_comp, polyMap_shiftMul, ih, pow_succ',
                mul_apply_eq_comp]
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap, map_mul,
            mul_apply_eq_comp, AlgHom.commutes, Module.algebraMap_end_apply, map_pow,
            Polynomial.aeval_X, map_smul, hpow, map_mul, mul_apply_eq_comp, AlgHom.commutes,
            Module.algebraMap_end_apply, map_pow, Polynomial.aeval_X]
      have haeval_triv : ∀ (r : ℚ[X]) (P : PolynomialModule ℚ (TrivialPartial ℚ)),
          Polynomial.aeval (shiftMul ℚ (TrivialPartial ℚ)) r P = r • P := fun r P ↦ by
        induction r using Polynomial.induction_on' with
        | add r₁ r₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, add_smul, h₁, h₂]
        | monomial k c =>
          have hpow : ∀ (j : ℕ) (Q : PolynomialModule ℚ (TrivialPartial ℚ)),
              (shiftMul ℚ (TrivialPartial ℚ) ^ j) Q = (Polynomial.X : ℚ[X]) ^ j • Q := fun j Q ↦ by
            induction j with
            | zero => simp
            | succ j ih =>
              rw [pow_succ', mul_apply_eq_comp, ih, shiftMul_trivialPartial_eq, ← mul_smul,
                pow_succ']
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap, map_mul,
            mul_apply_eq_comp, AlgHom.commutes, Module.algebraMap_end_apply, map_pow,
            Polynomial.aeval_X, hpow, mul_smul, IsScalarTower.algebraMap_smul]
      rw [haeval_shift, hg1_eq, hg1_gen, haeval_triv, smul_neg, smul_neg, ← mul_smul,
        ← LinearEquiv.map_smul, smul_eq_mul]
    have hterm2 : PolynomialModule.map ℚ g2 (deg2TailLprod p q) =
        -(trivPolyEquiv ℚ).symm (p.comp (-Polynomial.X) * q * (Polynomial.C (f.coeff 2) *
          Polynomial.X ^ 2)) := by
      have hg2_eq :
          g2 = (-(f.coeff 2)) • (LinearMap.id : TrivialPartial ℚ →ₗ[ℚ] TrivialPartial ℚ) :=
        LinearMap.ext fun b ↦ by simp [g2, g]
      rw [hg2_eq]
      have hmap_sc : ∀ P : PolynomialModule ℚ (TrivialPartial ℚ),
          PolynomialModule.map ℚ
              ((-(f.coeff 2)) • (LinearMap.id : TrivialPartial ℚ →ₗ[ℚ] TrivialPartial ℚ)) P =
            -(f.coeff 2 • P) := fun P ↦ by
        induction P using PolynomialModule.induction_linear with
        | zero => simp
        | add x y hx hy => rw [map_add, hx, hy, smul_add, neg_add]
        | single k m =>
          rw [PolynomialModule.map_single, LinearMap.smul_apply, LinearMap.id_apply, neg_smul]
          change PolynomialModule.lsingle ℚ k (-(f.coeff 2 • m)) =
            -(f.coeff 2 • PolynomialModule.lsingle ℚ k m)
          rw [map_neg, map_smul]
      rw [hmap_sc, deg2TailLprod_apply, ← trivPolyEquiv_symm_smul, Polynomial.smul_eq_C_mul]
      congr 2
      ring
    rw [show (g.restrictScalars ℚ).comp
          ((LinearMap.inl ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)).restrictScalars ℚ) =
          g1 from rfl,
      show (g.restrictScalars ℚ).comp
          ((LinearMap.inr ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)).restrictScalars ℚ) =
          g2 from rfl,
      hterm1, hterm2, map_neg, map_neg, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, ← neg_add, neg_neg, ← mul_add, ← hf_deg]
  have hnt : Nontrivial (LieConformalCohomologyOne ℚ (SubAdjacentLie Deg2CounterAlg)
      (ConformalLinearMap ℚ Deg2CounterAlg (TrivialPartial ℚ))) := by
    let g_ex : Deg2CounterAlg →ₗ[ℚ[X]] TrivialPartial ℚ :=
      LinearMap.snd ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)
    let ω_ex : LeftSymmTwoCochain ℚ Deg2CounterAlg (TrivialPartial ℚ) :=
      leftSymmModuleCoboundaryOne g_ex
    let η_ex : LeftSymmCochain ℚ Deg2CounterAlg (TrivialPartial ℚ) 1 :=
      (leftSymmCochainTwoEquiv ℚ Deg2CounterAlg (TrivialPartial ℚ)).symm ω_ex
    let γ_ex : LieConformalCochain ℚ (SubAdjacentLie Deg2CounterAlg)
        (ConformalLinearMap ℚ Deg2CounterAlg (TrivialPartial ℚ)) 0 :=
      (cochainPhiEquiv ℚ Deg2CounterAlg (TrivialPartial ℚ) 0).symm η_ex
    have hγ_mem : γ_ex ∈ LieConformalCocycle ℚ (SubAdjacentLie Deg2CounterAlg)
        (ConformalLinearMap ℚ Deg2CounterAlg (TrivialPartial ℚ)) 0 := by
      rw [mem_lieConformalCocycle_iff]
      apply cochainPhi_injective ℚ Deg2CounterAlg (TrivialPartial ℚ) 1
      rw [← leftSymmCoboundary_cochainPhi, cochainPhi_cochainPhiEquiv_symm, map_zero]
      have h0 : η_ex = leftSymmCoboundary ℚ Deg2CounterAlg (TrivialPartial ℚ) 0
          ((leftSymmCochainOneEquiv ℚ Deg2CounterAlg (TrivialPartial ℚ)).symm g_ex) := by
        rw [leftSymmCoboundary_zero, LinearEquiv.apply_symm_apply]
      rw [h0]
      have hcomp := congrFun (congrArg DFunLike.coe
        (leftSymmCoboundary_comp_zero (K := ℚ) (A := Deg2CounterAlg) (M := TrivialPartial ℚ)))
        ((leftSymmCochainOneEquiv ℚ Deg2CounterAlg (TrivialPartial ℚ)).symm g_ex)
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using hcomp
    let cls : LieConformalCohomologyOne ℚ (SubAdjacentLie Deg2CounterAlg)
        (ConformalLinearMap ℚ Deg2CounterAlg (TrivialPartial ℚ)) :=
      Submodule.Quotient.mk ⟨γ_ex, hγ_mem⟩
    have hne : cls ≠ 0 := by
      intro h0
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, mem_lieConformalCoboundaryOne_iff]
        at h0
      rcases h0 with ⟨q, hq⟩
      refine Quotient.inductionOn q (fun h hqh ↦ ?_) hq
      have hphi := congrArg (cochainPhi ℚ Deg2CounterAlg (TrivialPartial ℚ) 0) hqh
      change cochainPhi ℚ Deg2CounterAlg (TrivialPartial ℚ) 0
          (lieCoboundaryZero ℚ (SubAdjacentLie Deg2CounterAlg)
            (ConformalLinearMap ℚ Deg2CounterAlg (TrivialPartial ℚ))
            (Submodule.Quotient.mk h)) =
        cochainPhi ℚ Deg2CounterAlg (TrivialPartial ℚ) 0 γ_ex at hphi
      rw [cochainPhi_lieCoboundaryZero_mk, cochainPhi_cochainPhiEquiv_symm, leftSymmCoboundary_zero,
        LinearEquiv.apply_symm_apply, ← map_neg] at hphi
      have hω_eq := congrArg (leftSymmCochainTwoEquiv ℚ Deg2CounterAlg (TrivialPartial ℚ)) hphi
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hω_eq
      have heval := congrArg (fun ω : LeftSymmTwoCochain ℚ Deg2CounterAlg (TrivialPartial ℚ) ↦
        trivPolyEquiv ℚ (ω (1, 0) (1, 0))) hω_eq
      have hl0 : LeftSymmetricConformalModule.lsmul (K := ℚ) (A := Deg2CounterAlg)
          (M := TrivialPartial ℚ) = 0 := rfl
      have hr0 : LeftSymmetricConformalModule.rsmul (K := ℚ) (A := Deg2CounterAlg)
          (M := TrivialPartial ℚ) = 0 := rfl
      have hlp_eq : LeftSymmetricConformalAlgebra.lprod (K := ℚ) (1, 0) (1, 0) =
          deg2CounterLprod (1, 0) (1, 0) := rfl
      simp only [ω_ex, LeftSymmTwoCochain.neg_apply, map_neg, leftSymmModuleCoboundaryOne_apply,
        hl0, hr0, LinearMap.zero_apply, add_zero, zero_sub, neg_neg, hlp_eq] at heval
      have hzero_snd : ∀ v : TrivialPartial ℚ, ConformalLinearMap.zeroEval h (0, v) = 0 := by
        intro v
        have ht : ((Polynomial.X : ℚ[X]) • ((0 : RankOneLeftSymm ℚ), v)) = 0 := by
          simp [Prod.smul_mk, trivialPartial_X_smul]
        rw [ConformalLinearMap.zeroEval_apply,
          conformalDual_apply_eq_zero_of_torsion h Polynomial.X_ne_zero ht,
          PolynomialModule.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      have hzero_X : ConformalLinearMap.zeroEval h (Polynomial.X, 0) = 0 := by
        have hX : ((Polynomial.X : ℚ[X]), (0 : TrivialPartial ℚ)) =
            (Polynomial.X : ℚ[X]) • ((1 : RankOneLeftSymm ℚ), (0 : TrivialPartial ℚ)) :=
          Prod.ext (by rw [Prod.smul_fst, smul_eq_mul, mul_one]) (by simp)
        rw [hX, (ConformalLinearMap.zeroEval h).map_smul, trivialPartial_X_smul]
      have hrank11 : rankOneLprod ℚ 0 1 1 =
          PolynomialModule.single ℚ 0 Polynomial.X + PolynomialModule.single ℚ 1 1 := by
        rw [rankOneLprod_apply, Polynomial.one_comp, one_smul, map_one, one_apply_eq_self,
          rankOneGenProd_def, Polynomial.C_0, add_zero]
      have hlhs : trivPolyEquiv ℚ (PolynomialModule.map ℚ
            ((ConformalLinearMap.zeroEval h).restrictScalars ℚ) (deg2CounterLprod (1, 0) (1, 0))) =
          Polynomial.monomial 1
            ((Module.AEval.of ℚ ℚ (0 : ℚ)).symm (ConformalLinearMap.zeroEval h (1, 0))) := by
        simp only [deg2CounterLprod, LinearMap.coe_mk, AddHom.coe_mk, map_add, ← polyMod_map_comp]
        have hcomp2 : PolynomialModule.map ℚ
            (((ConformalLinearMap.zeroEval h).restrictScalars ℚ).comp
              ((LinearMap.inr ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)).restrictScalars ℚ))
            (deg2TailLprod 1 1) = 0 := by
          have h0 : (((ConformalLinearMap.zeroEval h).restrictScalars ℚ).comp
              ((LinearMap.inr ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)).restrictScalars ℚ)) =
              0 := LinearMap.ext fun v ↦ hzero_snd v
          rw [h0, polyMod_map_zero_lin]
        rw [hcomp2, map_zero, add_zero, hrank11, map_add, PolynomialModule.map_single,
          PolynomialModule.map_single]
        simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply,
          LinearMap.inl_apply, hzero_X, PolynomialModule.single_zero, zero_add,
          trivPolyEquiv_single]
      have hrhs : trivPolyEquiv ℚ (PolynomialModule.map ℚ (g_ex.restrictScalars ℚ)
            (deg2CounterLprod (1, 0) (1, 0))) = Polynomial.X ^ 2 := by
        simp only [deg2CounterLprod, LinearMap.coe_mk, AddHom.coe_mk, map_add, ← polyMod_map_comp]
        have hc1 : (g_ex.restrictScalars ℚ).comp
            ((LinearMap.inl ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)).restrictScalars ℚ) =
            0 := rfl
        have hc2 : (g_ex.restrictScalars ℚ).comp
            ((LinearMap.inr ℚ[X] (RankOneLeftSymm ℚ) (TrivialPartial ℚ)).restrictScalars ℚ) =
            LinearMap.id := rfl
        rw [hc1, hc2, polyMod_map_zero_lin, polyMod_map_id, map_zero, zero_add, deg2TailLprod_apply,
          Polynomial.one_comp, one_mul, one_mul, LinearEquiv.apply_symm_apply]
      rw [hlhs, hrhs] at heval
      have hcoeff2 := congrArg (fun p : ℚ[X] ↦ p.coeff 2) heval
      simp only [Polynomial.coeff_monomial, Polynomial.coeff_neg, Polynomial.coeff_X_pow]
        at hcoeff2
      norm_num at hcoeff2
    exact ⟨⟨cls, 0, hne⟩⟩
  refine ⟨hnt, hsub, ?_⟩
  rintro ⟨e⟩
  obtain ⟨x₁, x₂, hne⟩ := hnt
  exact hne (e.injective (Subsingleton.elim _ _))

end Deg2Prop314Counterexample

end Papers.arxiv_2210_00466
