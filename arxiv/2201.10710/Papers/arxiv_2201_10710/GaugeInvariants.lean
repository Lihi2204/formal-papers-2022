module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihua Wang, Gongxiang Liu, Libin Li,
   "Invariants from the Sweedler power maps on integrals", arXiv:2201.10710v1,
   https://arxiv.org/abs/2201.10710, DOI: https://doi.org/10.1016/j.jalgebra.2022.05.022.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.HopfAlgebra.GaugeEquivalence
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2201_10710.TwistedSweedlerPower

import TauCeti.Algebra.HopfAlgebra.Integral.MonoidAlgebra

/-!
# Gauge Invariants of Representation Categories from Sweedler Power Maps

This module formalizes Section 4 (lines 352–513) of Wang–Liu–Li (`arXiv:2201.10710v1`), establishing
polynomial and character invariants of `Bialgebra.FDModCat k A` from Sweedler power maps $P_n$ on
left integrals:
1. **Twisted Sweedler power and character transport**: across any $k$-linear strong monoidal
   equivalence `E : Bialgebra.FDModCat k A ≌ Bialgebra.FDModCat k A'`, $\sigma(\Lambda') = \mu
   \Lambda$, $\sigma(P'_n(\Lambda')) = \mu T P_n(\Lambda)$, and
   $\chi_{E(V)}(P'_n(\Lambda')) = \mu \chi_V(T P_n(\Lambda))$.
2. **Ordered polynomial evaluation and homogeneous gauge invariance**: `mvOrderedEval` agrees with
   `MvPolynomial.aeval` on `Subalgebra.center` and preserves vanishing of homogeneous polynomials
   (including degree-$1$ linear combinations) on Sweedler powers under gauge equivalence.
3. **Unimodular and semisimple polynomial invariants**: gauge invariance of unimodularity and
   semisimplicity, `sweedlerPowerCenter`, unimodular polynomial transport,
   `IsIdempotentLeftIntegral`, and full polynomial gauge invariance for semisimple Hopf algebras.
4. **Character-ratio and Frobenius–Schur gauge invariants**: monoidal-equivalence invariance of
   $\chi_V(P_n(\Lambda)) / \chi_W(P_m(\Lambda))$ on unimodular Hopf algebras, specialization to
   $W = \mathbb{1}$ over arbitrary fields, and a non-vacuity witness on `kleinFourDrinfeldTwist`.

## Main declarations

- `exists_twist_bialgEquiv_scalar_sweedlerPower_of_monoidalEquiv`,
  `exists_twist_bialgEquiv_scalar_sweedlerPower_of_isGaugeEquivalent`
  (in `namespace Papers.«arxiv-2201.10710»`).
- `mvOrderedEval`, `map_mvOrderedEval`, `mvOrderedEval_eq_aeval_center`,
  `mvOrderedEval_sweedlerPower_eq_zero_iff_of_isGaugeEquivalent`,
  `sum_smul_sweedlerPower_eq_zero_iff_of_isGaugeEquivalent`.
- `isUnimodular_iff_of_isGaugeEquivalent`, `isSemisimpleRing_iff_of_isGaugeEquivalent`,
  `sweedlerPowerCenter`, `IsIdempotentLeftIntegral`,
  `exists_leftIntegral_aeval_sweedlerPowerCenter_eq_zero_of_isGaugeEquivalent`,
  `aeval_sweedlerPowerCenter_eq_zero_iff_of_isGaugeEquivalent`,
  `mvOrderedEval_sweedlerPower_idempotent_eq_zero_iff_of_isGaugeEquivalent`.
- `character_sweedlerPower_div_eq_of_monoidalEquiv`,
  `character_sweedlerPower_idempotent_eq_of_monoidalEquiv`, `kleinFour_gaugeInvariants_witness`.

## Source correspondence

- `main.tex` (`arXiv:2201.10710v1`):
  - Section 4, Equations (4.1)–(4.2) (`\label{qu01}`, `\label{qqu}`, lines 355–374):
    `exists_twist_bialgEquiv_scalar_sweedlerPower_of_monoidalEquiv`,
    `exists_twist_bialgEquiv_scalar_sweedlerPower_of_isGaugeEquivalent`.
  - Section 4, Theorem 4.1 (`\label{p1}`, lines 377–392): `mvOrderedEval`, `map_mvOrderedEval`,
    `mvOrderedEval_eq_aeval_center`, `mvOrderedEval_sweedlerPower_homogeneous_of_bialgEquiv`,
    `mvOrderedEval_sweedlerPower_eq_zero_iff_of_isGaugeEquivalent`,
    `sum_smul_sweedlerPower_eq_zero_iff_of_isGaugeEquivalent`.
  - Section 4, Proposition 4.2 (`\label{p2}`, lines 423–431):
    `isUnimodular_iff_of_isGaugeEquivalent`, `sweedlerPowerCenter`,
    `exists_leftIntegral_sweedlerPower_eq_of_isGaugeEquivalent`,
    `exists_leftIntegral_aeval_sweedlerPowerCenter_eq_zero_of_isGaugeEquivalent`,
    `exists_leftIntegral_mvOrderedEval_sweedlerPower_eq_zero_of_isGaugeEquivalent`.
  - Section 4, Proposition 4.3 (`\label{r1}`, lines 435–439):
    `isSemisimpleRing_iff_of_isGaugeEquivalent`, `IsIdempotentLeftIntegral`,
    `isIdempotentLeftIntegral_iff_counit_eq_one`, `existsUnique_isIdempotentLeftIntegral`,
    `aeval_sweedlerPowerCenter_eq_zero_iff_of_isGaugeEquivalent`,
    `mvOrderedEval_sweedlerPower_idempotent_eq_zero_iff_of_isGaugeEquivalent`.
  - Section 4, Proposition 4.4 (`\label{prop112}`, lines 486–495) and line 512:
    `counit_sweedlerPower`, `character_sweedlerPower_div_tensorUnit_eq`,
    `character_sweedlerPower_div_eq_of_monoidalEquiv`,
    `character_sweedlerPower_idempotent_eq_of_monoidalEquiv`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_10710

open CategoryTheory CategoryTheory.MonoidalCategory Coalgebra HopfAlgebra
open scoped BigOperators

universe u v

/-! ### 1. Equations (4.1) and (4.2): Twisted Sweedler Power and Character Transport -/

section TwistedTransport

variable {k : Type u} {A A' : Type v} [Field k]
  [Ring A] [HopfAlgebra k A] [FiniteDimensional k A] [Ring A'] [HopfAlgebra k A']

private lemma exists_unit_scalar_sweedlerPower_of_bialgEquiv
    (J : TwistCocycle k A) (σ : A' ≃ₐc[k] TwistDeform J)
    {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) (hΛ0 : Λ ≠ 0)
    {Λ' : A'} (hΛ' : Λ' ∈ TauCeti.leftIntegral k A') (hΛ'0 : Λ' ≠ 0) :
    ∃ μ : kˣ, TwistDeform.algEquiv J (σ Λ') = (μ : k) • Λ ∧
      ∀ n : ℤ, TwistDeform.algEquiv J (σ (sweedlerPower k A' n Λ')) =
        (μ : k) • (twistT J * sweedlerPower k A n Λ) := by
  let x : A := TwistDeform.algEquiv J (σ Λ')
  have hx_mem : x ∈ TauCeti.leftIntegral k A := (TwistDeform.toHopf_mem_leftIntegral_iff
    (σ Λ')).mpr (σ.apply_mem_leftIntegral_iff.mpr hΛ')
  have hx0 : x ≠ 0 := (map_ne_zero_iff (TwistDeform.algEquiv J)
    (TwistDeform.algEquiv J).injective).mpr ((map_ne_zero_iff σ σ.injective).mpr hΛ'0)
  obtain ⟨c, hc⟩ := ((finrank_eq_one_iff_of_ne_zero' (⟨Λ, hΛ⟩ : TauCeti.leftIntegral k A)
    fun h ↦ hΛ0 (congrArg Subtype.val h)).mp (HopfAlgebra.finrank_leftIntegral k A)) ⟨x, hx_mem⟩
  have hcx : c • Λ = x := congrArg Subtype.val hc
  let μ : kˣ := Units.mk0 c fun h ↦ hx0 (by rw [← hcx, h, zero_smul])
  have hσΛ' : σ Λ' = (μ : k) • TwistDeform.ofHopf J Λ :=
    (TwistDeform.algEquiv J).injective <| by
      simp only [map_smul, TwistDeform.algEquiv_apply, TwistDeform.toHopf_ofHopf]
      exact hcx.symm
  refine ⟨μ, hcx.symm, fun n ↦ ?_⟩
  rw [map_sweedlerPower σ n Λ', hσΛ', map_smul, map_smul,
    sweedlerPower_drinfeldTwistDeform_eq_twistT_mul J hΛ n]

variable [FiniteDimensional k A']

/-- Across a $k$-linear strong monoidal equivalence `E : FDModCat k A ≌ FDModCat k A'` with nonzero
left integrals $\Lambda, \Lambda'$, there exist $J$, $\sigma \colon A' \simeq_{\mathrm{bialg}} A^J$,
and $\mu \in k^\times$ with $\sigma(\Lambda') = \mu \Lambda$,
$\sigma(P'_n(\Lambda')) = \mu T P_n(\Lambda)$, and
$\chi_{E(V)}(P'_n(\Lambda')) = \mu \chi_V(T P_n(\Lambda))$. -/
theorem exists_twist_bialgEquiv_scalar_sweedlerPower_of_monoidalEquiv
    (E : Bialgebra.FDModCat k A ≌ Bialgebra.FDModCat k A') [E.functor.Linear k]
    [E.functor.Monoidal] {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) (hΛ0 : Λ ≠ 0)
    {Λ' : A'} (hΛ' : Λ' ∈ TauCeti.leftIntegral k A') (hΛ'0 : Λ' ≠ 0) :
    ∃ (J : TwistCocycle k A) (σ : A' ≃ₐc[k] TwistDeform J) (μ : kˣ),
      TwistDeform.algEquiv J (σ Λ') = (μ : k) • Λ ∧
      (∀ n : ℤ, TwistDeform.algEquiv J (σ (sweedlerPower k A' n Λ')) =
        (μ : k) • (twistT J * sweedlerPower k A n Λ)) ∧
      (∀ (V : Bialgebra.FDModCat k A) (n : ℤ),
        Bialgebra.FDModCat.character (E.functor.obj V) (sweedlerPower k A' n Λ') =
          (μ : k) * Bialgebra.FDModCat.character V (twistT J * sweedlerPower k A n Λ)) := by
  obtain ⟨J, σ, -, hchar⟩ := exists_drinfeldTwist_bialgEquiv_comapIso_of_monoidalEquiv E
  obtain ⟨μ, hσΛ, hP⟩ := exists_unit_scalar_sweedlerPower_of_bialgEquiv J σ hΛ hΛ0 hΛ' hΛ'0
  exact ⟨J, σ, μ, hσΛ, hP, fun V n ↦ by
    rw [hchar V (sweedlerPower k A' n Λ'), hP n, Bialgebra.FDModCat.character_smul]⟩

/-- For gauge-equivalent finite-dimensional Hopf algebras $A, A'$ over $k$ and nonzero left
integrals $\Lambda, \Lambda'$, there exist $J$, $\sigma \colon A' \simeq_{\mathrm{bialg}} A^J$, and
$\mu \in k^\times$ with $\sigma(\Lambda') = \mu \Lambda$ and
$\sigma(P'_n(\Lambda')) = \mu T P_n(\Lambda)$. -/
theorem exists_twist_bialgEquiv_scalar_sweedlerPower_of_isGaugeEquivalent
    (hEq : IsGaugeEquivalent k A A') {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) (hΛ0 : Λ ≠ 0)
    {Λ' : A'} (hΛ' : Λ' ∈ TauCeti.leftIntegral k A') (hΛ'0 : Λ' ≠ 0) :
    ∃ (J : TwistCocycle k A) (σ : A' ≃ₐc[k] TwistDeform J) (μ : kˣ),
      TwistDeform.algEquiv J (σ Λ') = (μ : k) • Λ ∧
      ∀ n : ℤ, TwistDeform.algEquiv J (σ (sweedlerPower k A' n Λ')) =
        (μ : k) • (twistT J * sweedlerPower k A n Λ) := by
  obtain ⟨E, _, ⟨_⟩⟩ := isGaugeEquivalent_iff.mp hEq
  obtain ⟨J, σ, μ, hσΛ, hP, -⟩ :=
    exists_twist_bialgEquiv_scalar_sweedlerPower_of_monoidalEquiv E hΛ hΛ0 hΛ' hΛ'0
  exact ⟨J, σ, μ, hσΛ, hP⟩

end TwistedTransport

/-! ### 2. Ordered Multivariate Polynomial Evaluation and Homogeneous Gauge Invariance -/

section OrderedMvEval

private lemma list_prod_ofFn_single_pow {B : Type*} [Monoid B] :
    ∀ {s : ℕ} (x : Fin s → B) (j : Fin s),
      (List.ofFn fun i : Fin s ↦ x i ^ (Finsupp.single j 1 : Fin s →₀ ℕ) i).prod = x j
  | 0, _, j => j.elim0
  | s + 1, x, j => by
      cases j using Fin.cases with
      | zero =>
          rw [List.ofFn_succ, List.prod_cons, Finsupp.single_eq_same, pow_one]
          have htail : (List.ofFn fun i : Fin s ↦
              x i.succ ^ (Finsupp.single (0 : Fin (s + 1)) 1 : Fin (s + 1) →₀ ℕ) i.succ) =
              List.replicate s 1 := by
            rw [← List.ofFn_const]; exact congrArg List.ofFn (funext fun i ↦ by
              rw [Finsupp.single_eq_of_ne (Fin.succ_ne_zero i), pow_zero])
          rw [htail, List.prod_replicate, one_pow, mul_one]
      | succ k =>
          rw [List.ofFn_succ, List.prod_cons,
            Finsupp.single_eq_of_ne (Fin.succ_ne_zero k).symm, pow_zero, one_mul]
          have htail : (fun i : Fin s ↦
              x i.succ ^ (Finsupp.single k.succ 1 : Fin (s + 1) →₀ ℕ) i.succ) =
              fun i : Fin s ↦ x i.succ ^ (Finsupp.single k 1 : Fin s →₀ ℕ) i := by
            ext i; by_cases hik : i = k
            · subst hik; simp
            · rw [Finsupp.single_eq_of_ne hik, Finsupp.single_eq_of_ne (Fin.succ_inj.not.mpr hik)]
          rw [htail, list_prod_ofFn_single_pow (fun i ↦ x i.succ) k]

section EvalAPI

variable {R B : Type*} [CommSemiring R] [Semiring B] [Algebra R B] {s : ℕ}

/-- Ordered $R$-linear evaluation of $\psi \in R[X_1, \dots, X_s]$ in an $R$-algebra $B$, sending
`MvPolynomial.monomial d c` to $c \cdot x_1^{d_1} \cdots x_s^{d_s}$ in ascending `Fin s` order. -/
noncomputable def mvOrderedEval (x : Fin s → B) : MvPolynomial (Fin s) R →ₗ[R] B :=
  Finsupp.linearCombination R (fun d : Fin s →₀ ℕ ↦ (List.ofFn fun i : Fin s ↦ x i ^ d i).prod) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp, grind =] theorem mvOrderedEval_monomial (x : Fin s → B) (d : Fin s →₀ ℕ) (c : R) :
    mvOrderedEval x (MvPolynomial.monomial d c) =
      c • (List.ofFn fun i : Fin s ↦ x i ^ d i).prod := by
  change Finsupp.linearCombination R
    (fun d : Fin s →₀ ℕ ↦ (List.ofFn fun i : Fin s ↦ x i ^ d i).prod) (Finsupp.single d c) = _
  rw [Finsupp.linearCombination_single]
@[simp, grind =] theorem mvOrderedEval_C (x : Fin s → B) (c : R) :
    mvOrderedEval x (MvPolynomial.C c) = algebraMap R B c := by
  rw [MvPolynomial.C_apply, mvOrderedEval_monomial]
  simp [List.ofFn_const, Algebra.algebraMap_eq_smul_one]
@[simp, grind =] theorem mvOrderedEval_one (x : Fin s → B) :
    mvOrderedEval x (1 : MvPolynomial (Fin s) R) = 1 := by
  rw [← MvPolynomial.C_1, mvOrderedEval_C, map_one]
@[simp, grind =] theorem mvOrderedEval_X (x : Fin s → B) (i : Fin s) :
    mvOrderedEval x (MvPolynomial.X i : MvPolynomial (Fin s) R) = x i := by
  rw [MvPolynomial.X, mvOrderedEval_monomial, one_smul, list_prod_ofFn_single_pow]
@[simp, grind =] theorem mvOrderedEval_C_mul_X (x : Fin s → B) (c : R) (i : Fin s) :
    mvOrderedEval x (MvPolynomial.C c * MvPolynomial.X i) = c • x i := by
  rw [← MvPolynomial.smul_eq_C_mul, map_smul, mvOrderedEval_X]

/-- Evaluating $\sum_i c_i X_i$ via `mvOrderedEval` yields $\sum_i c_i \cdot x_i$. -/
theorem mvOrderedEval_linear_comb (x : Fin s → B) (c : Fin s → R) :
    mvOrderedEval x (∑ i : Fin s, MvPolynomial.C (c i) * MvPolynomial.X i) =
      ∑ i : Fin s, c i • x i := by simp

/-- Any $R$-algebra homomorphism or equivalence commutes with `mvOrderedEval`. -/
theorem map_mvOrderedEval {B' F : Type*} [Semiring B'] [Algebra R B'] [FunLike F B B']
    [AlgHomClass F R B B'] (f : F) (x : Fin s → B) (ψ : MvPolynomial (Fin s) R) :
    f (mvOrderedEval x ψ) = mvOrderedEval (fun i ↦ f (x i)) ψ := by
  let fL : B →ₗ[R] B' := { toFun := f, map_add' := map_add f, map_smul' := map_smul f }
  refine LinearMap.congr_fun (AddMonoidAlgebra.lhom_ext' (f := fL ∘ₗ mvOrderedEval x)
    (g := mvOrderedEval (fun i ↦ f (x i))) fun d ↦ LinearMap.ext fun c ↦ ?_) ψ
  change f (mvOrderedEval x (MvPolynomial.monomial d c)) =
    mvOrderedEval (fun i ↦ f (x i)) (MvPolynomial.monomial d c)
  rw [mvOrderedEval_monomial, mvOrderedEval_monomial, map_smul, map_list_prod, List.map_ofFn]
  exact congrArg (c • List.prod ·) (congrArg List.ofFn (funext fun i ↦ map_pow f (x i) (d i)))

end EvalAPI

/-- Over a commutative $R$-algebra $C$, `mvOrderedEval` agrees with `MvPolynomial.aeval`. -/
theorem mvOrderedEval_eq_aeval {R C : Type*} [CommSemiring R] [CommSemiring C] [Algebra R C]
    {s : ℕ} (z : Fin s → C) (ψ : MvPolynomial (Fin s) R) :
    mvOrderedEval z ψ = MvPolynomial.aeval z ψ := by
  change mvOrderedEval z ψ = (MvPolynomial.aeval z).toLinearMap ψ
  refine LinearMap.congr_fun (AddMonoidAlgebra.lhom_ext' fun d ↦ LinearMap.ext fun c ↦ ?_) ψ
  change mvOrderedEval z (MvPolynomial.monomial d c) =
    MvPolynomial.aeval z (MvPolynomial.monomial d c)
  rw [mvOrderedEval_monomial, MvPolynomial.aeval_monomial, Algebra.smul_def, Fin.prod_ofFn,
    Finsupp.prod_pow]

/-- When each $x_i$ lies in `Subalgebra.center R B`, `mvOrderedEval x ψ` agrees with
`MvPolynomial.aeval` evaluated inside `Subalgebra.center R B`. -/
theorem mvOrderedEval_eq_aeval_center {R B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
    {s : ℕ} {x : Fin s → B} (hx : ∀ i, x i ∈ Subalgebra.center R B) (ψ : MvPolynomial (Fin s) R) :
    mvOrderedEval x ψ =
      (MvPolynomial.aeval (fun i ↦ (⟨x i, hx i⟩ : Subalgebra.center R B)) ψ : B) := by
  let z : Fin s → Subalgebra.center R B := fun i ↦ ⟨x i, hx i⟩
  change mvOrderedEval (fun i ↦ (Subalgebra.center R B).val (z i)) ψ =
    (Subalgebra.center R B).val (MvPolynomial.aeval z ψ)
  rw [← map_mvOrderedEval (Subalgebra.center R B).val z ψ, mvOrderedEval_eq_aeval]

end OrderedMvEval

section HomogeneousInvariance

variable {k : Type u} {A A' : Type v} [Field k]
  [Ring A] [HopfAlgebra k A] [FiniteDimensional k A] [Ring A'] [HopfAlgebra k A']

private lemma daggerIter_smul (r : k) (a : A) :
    ∀ m : ℕ, daggerIter k A (r • a) m = r • daggerIter k A a m
  | 0 => rfl
  | m + 1 => by rw [daggerIter_succ, daggerIter_smul r a m, map_smul, daggerIter_succ]

private lemma daggerDescProd_smul (r : k) (a : A) :
    ∀ m : ℕ, daggerDescProd k A (r • a) m = (r ^ m) • daggerDescProd k A a m
  | 0 => by simp
  | m + 1 => by
      rw [daggerDescProd_succ, daggerIter_smul, daggerDescProd_smul r a m, smul_mul_smul_comm,
        ← pow_succ', ← daggerDescProd_succ]

/-- For $\sigma \colon A' \simeq_{\mathrm{bialg}} A^J$ with
$\sigma(P'_n(\Lambda')) = \mu T P_n(\Lambda)$ and homogeneous $\psi$ of degree $m$,
$\sigma(\psi(P'_{n_1}(\Lambda'), \dots)) = \mu^m (\psi(P_{n_1}(\Lambda), \dots) T_m \cdots T_1)$. -/
theorem mvOrderedEval_sweedlerPower_homogeneous_of_bialgEquiv
    (J : TwistCocycle k A) (σ : A' ≃ₐc[k] TwistDeform J) {μ : k}
    {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) {Λ' : A'}
    (hP : ∀ n : ℤ, TwistDeform.algEquiv J (σ (sweedlerPower k A' n Λ')) =
      μ • (twistT J * sweedlerPower k A n Λ))
    {s m : ℕ} (n : Fin s → ℤ) {ψ : MvPolynomial (Fin s) k} (hψ : ψ.IsHomogeneous m) :
    TwistDeform.algEquiv J (σ (mvOrderedEval (fun i ↦ sweedlerPower k A' (n i) Λ') ψ)) =
      (μ ^ m) • (mvOrderedEval (fun i ↦ sweedlerPower k A (n i) Λ) ψ *
        daggerDescProd k A (twistT J) m) := by
  let f : A' ≃ₐ[k] A := σ.toAlgEquiv.trans (TwistDeform.algEquiv J)
  change f (mvOrderedEval (fun i ↦ sweedlerPower k A' (n i) Λ') ψ) = _
  rw [map_mvOrderedEval f, show (fun i : Fin s ↦ f (sweedlerPower k A' (n i) Λ')) =
    fun i : Fin s ↦ (μ • twistT J) * sweedlerPower k A (n i) Λ from
      funext fun i ↦ (hP (n i)).trans (smul_mul_assoc μ (twistT J) _).symm]
  induction hψ using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => rw [map_add, hp, hq, map_add, add_mul, smul_add]
  | monomial d c hd =>
      have hdeg : ∑ i : Fin s, d i = m := by
        have hw : d.degree = m := by rwa [Finsupp.degree_eq_weight_one]
        rw [← hw, Finsupp.degree_apply]
        exact (Finset.sum_subset (Finset.subset_univ d.support)
          fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi).symm
      rw [mvOrderedEval_monomial, mvOrderedEval_monomial,
        list_prod_mul_sweedlerPower_pow hΛ n (fun i ↦ d i) (μ • twistT J), hdeg,
        daggerDescProd_smul, mul_smul_comm, smul_mul_assoc, smul_comm c (μ ^ m)]

variable [FiniteDimensional k A']

/-- Homogeneous polynomial gauge invariance on Sweedler powers: for gauge-equivalent
finite-dimensional Hopf algebras $A, A'$ over $k$ with nonzero left integrals $\Lambda, \Lambda'$
and homogeneous $\psi \in k[X_1, \dots, X_s]$ of degree $m$,
$\psi(P_{n_1}(\Lambda), \dots) = 0 \iff \psi(P'_{n_1}(\Lambda'), \dots) = 0$. -/
theorem mvOrderedEval_sweedlerPower_eq_zero_iff_of_isGaugeEquivalent
    (hEq : IsGaugeEquivalent k A A') {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) (hΛ0 : Λ ≠ 0)
    {Λ' : A'} (hΛ' : Λ' ∈ TauCeti.leftIntegral k A') (hΛ'0 : Λ' ≠ 0)
    {s m : ℕ} (n : Fin s → ℤ) {ψ : MvPolynomial (Fin s) k} (hψ : ψ.IsHomogeneous m) :
    mvOrderedEval (fun i ↦ sweedlerPower k A (n i) Λ) ψ = 0 ↔
      mvOrderedEval (fun i ↦ sweedlerPower k A' (n i) Λ') ψ = 0 := by
  obtain ⟨J, σ, μ, -, hP⟩ :=
    exists_twist_bialgEquiv_scalar_sweedlerPower_of_isGaugeEquivalent hEq hΛ hΛ0 hΛ' hΛ'0
  let f : A' ≃ₐ[k] A := σ.toAlgEquiv.trans (TwistDeform.algEquiv J)
  obtain ⟨uT, huT⟩ := isUnit_daggerDescProd (A := A) (k := k) (isUnit_twistT J) m
  rw [← map_eq_zero_iff f f.injective, show f _ = _ from
    mvOrderedEval_sweedlerPower_homogeneous_of_bialgEquiv J σ hΛ hP n hψ,
    smul_eq_zero_iff_right (pow_ne_zero m μ.ne_zero), ← huT, Units.mul_left_eq_zero]

/-- Degree-$1$ linear-combination gauge invariance: for gauge-equivalent finite-dimensional Hopf
algebras $A, A'$ over $k$ with nonzero left integrals $\Lambda, \Lambda'$,
$\sum_i c_i P_{n_i}(\Lambda) = 0 \iff \sum_i c_i P'_{n_i}(\Lambda') = 0$. -/
theorem sum_smul_sweedlerPower_eq_zero_iff_of_isGaugeEquivalent
    (hEq : IsGaugeEquivalent k A A') {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) (hΛ0 : Λ ≠ 0)
    {Λ' : A'} (hΛ' : Λ' ∈ TauCeti.leftIntegral k A') (hΛ'0 : Λ' ≠ 0)
    {s : ℕ} (c : Fin s → k) (n : Fin s → ℤ) :
    (∑ i : Fin s, c i • sweedlerPower k A (n i) Λ = 0) ↔
      (∑ i : Fin s, c i • sweedlerPower k A' (n i) Λ' = 0) := by
  have hψ : (∑ i : Fin s, MvPolynomial.C (c i) * MvPolynomial.X i).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun i _ ↦ MvPolynomial.isHomogeneous_C_mul_X _ i
  rw [← mvOrderedEval_linear_comb (fun i ↦ sweedlerPower k A (n i) Λ) c,
    ← mvOrderedEval_linear_comb (fun i ↦ sweedlerPower k A' (n i) Λ') c]
  exact mvOrderedEval_sweedlerPower_eq_zero_iff_of_isGaugeEquivalent hEq hΛ hΛ0 hΛ' hΛ'0 n hψ

end HomogeneousInvariance

/-! ### 3. Unimodular and Semisimple Polynomial Invariants (Propositions 4.2 and 4.3) -/

section UnimodularInvariants

variable {k : Type u} {A A' : Type v} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring A'] [HopfAlgebra k A'] [FiniteDimensional k A']

/-- Unimodularity is invariant under gauge equivalence of finite-dimensional Hopf algebras. -/
theorem isUnimodular_iff_of_isGaugeEquivalent (hEq : IsGaugeEquivalent k A A') :
    Bialgebra.IsUnimodular k A ↔ Bialgebra.IsUnimodular k A' := by
  obtain ⟨J, ⟨σ⟩⟩ := isGaugeEquivalent_iff_exists_drinfeldTwist_bialgEquiv.mp hEq
  exact (TwistDeform.isUnimodular_drinfeldTwistDeform_iff J).symm.trans
    (Bialgebra.isUnimodular_congr σ.symm)

/-- Semisimplicity (`IsSemisimpleRing`) is invariant under gauge equivalence of finite-dimensional
Hopf algebras. -/
theorem isSemisimpleRing_iff_of_isGaugeEquivalent (hEq : IsGaugeEquivalent k A A') :
    IsSemisimpleRing A ↔ IsSemisimpleRing A' := by
  obtain ⟨e⟩ := nonempty_algEquiv_of_isGaugeEquivalent hEq
  exact ⟨fun _ ↦ e.symm.toRingEquiv.isSemisimpleRing, fun _ ↦ e.toRingEquiv.isSemisimpleRing⟩

/-- In a finite-dimensional unimodular Hopf algebra $A$, the $n$-th Sweedler power $P_n(\Lambda)$
of a left integral $\Lambda$ bundled in `Subalgebra.center k A`. -/
noncomputable def sweedlerPowerCenter [Bialgebra.IsUnimodular k A] {Λ : A}
    (hΛ : Λ ∈ TauCeti.leftIntegral k A) (n : ℤ) : Subalgebra.center k A :=
  ⟨sweedlerPower k A n Λ, sweedlerPower_leftIntegral_mem_center hΛ n⟩
@[simp, grind =] theorem coe_sweedlerPowerCenter [Bialgebra.IsUnimodular k A] {Λ : A}
    (hΛ : Λ ∈ TauCeti.leftIntegral k A) (n : ℤ) :
    (sweedlerPowerCenter hΛ n : A) = sweedlerPower k A n Λ := rfl

private lemma aeval_sweedlerPowerCenter_eq_zero_iff [Bialgebra.IsUnimodular k A] {Λ : A}
    (hΛ : Λ ∈ TauCeti.leftIntegral k A) {s : ℕ} (n : Fin s → ℤ) (ψ : MvPolynomial (Fin s) k) :
    MvPolynomial.aeval (fun i ↦ sweedlerPowerCenter hΛ (n i)) ψ = 0 ↔
      mvOrderedEval (fun i ↦ sweedlerPower k A (n i) Λ) ψ = 0 := by
  have heq : (MvPolynomial.aeval (fun i ↦ sweedlerPowerCenter hΛ (n i)) ψ : A) =
      mvOrderedEval (fun i ↦ sweedlerPower k A (n i) Λ) ψ :=
    (mvOrderedEval_eq_aeval_center (fun i ↦ sweedlerPower_leftIntegral_mem_center hΛ (n i)) ψ).symm
  rw [← Subalgebra.coe_eq_zero, heq]

/-- Uniform left-integral transport for gauge-equivalent finite-dimensional unimodular Hopf
algebras: given nonzero $\Lambda \in \int_A^\ell$, there exist $J$, $\sigma$, and nonzero
$\Lambda' \in \int_{A'}^\ell$ with $\sigma(P'_n(\Lambda')) = P_n(\Lambda)$ ($\forall n \in
\mathbb{Z}$) and identical multivariate polynomial relations. -/
theorem exists_leftIntegral_sweedlerPower_eq_of_isGaugeEquivalent
    [Bialgebra.IsUnimodular k A] [Bialgebra.IsUnimodular k A'] (hEq : IsGaugeEquivalent k A A')
    {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) (hΛ0 : Λ ≠ 0) :
    ∃ (J : TwistCocycle k A) (σ : A' ≃ₐc[k] TwistDeform J)
      (Λ' : A') (hΛ' : Λ' ∈ TauCeti.leftIntegral k A'), Λ' ≠ 0 ∧
      (∀ n : ℤ, TwistDeform.algEquiv J (σ (sweedlerPower k A' n Λ')) =
        sweedlerPower k A n Λ) ∧
      (∀ {s : ℕ} (n : Fin s → ℤ) (ψ : MvPolynomial (Fin s) k),
        MvPolynomial.aeval (fun i ↦ sweedlerPowerCenter hΛ (n i)) ψ = 0 ↔
          MvPolynomial.aeval (fun i ↦ sweedlerPowerCenter hΛ' (n i)) ψ = 0) := by
  obtain ⟨J, ⟨σ⟩⟩ := isGaugeEquivalent_iff_exists_drinfeldTwist_bialgEquiv.mp hEq
  let Λ' : A' := σ.symm (TwistDeform.ofHopf J Λ)
  have hΛ' : Λ' ∈ TauCeti.leftIntegral k A' := σ.symm.apply_mem_leftIntegral_iff.mpr
    ((TwistDeform.ofHopf_mem_leftIntegral_iff J Λ).mpr hΛ)
  have hΛ'0 : Λ' ≠ 0 := (map_ne_zero_iff σ.symm σ.symm.injective).mpr fun h ↦
    hΛ0 (TwistDeform.ofHopf_inj.mp (h.trans (TwistDeform.ofHopf_zero J).symm))
  have hP (n : ℤ) : TwistDeform.algEquiv J (σ (sweedlerPower k A' n Λ')) =
      sweedlerPower k A n Λ := by
    rw [map_sweedlerPower σ n Λ', σ.apply_symm_apply,
      sweedlerPower_drinfeldTwistDeform_eq_of_isUnimodular J hΛ n]
  let f : A' ≃ₐ[k] A := σ.toAlgEquiv.trans (TwistDeform.algEquiv J)
  refine ⟨J, σ, Λ', hΛ', hΛ'0, hP, fun n ψ ↦ ?_⟩
  rw [aeval_sweedlerPowerCenter_eq_zero_iff, aeval_sweedlerPowerCenter_eq_zero_iff,
    ← map_eq_zero_iff f f.injective, map_mvOrderedEval f,
    show (fun i ↦ f (sweedlerPower k A' (n i) Λ')) = fun i ↦ sweedlerPower k A (n i) Λ from
      funext fun i ↦ hP (n i)]

/-- Unimodular polynomial invariance (`MvPolynomial.aeval` form) for gauge-equivalent
finite-dimensional unimodular Hopf algebras $A, A'$ and nonzero $\Lambda \in \int_A^\ell$. -/
theorem exists_leftIntegral_aeval_sweedlerPowerCenter_eq_zero_of_isGaugeEquivalent
    [Bialgebra.IsUnimodular k A] [Bialgebra.IsUnimodular k A'] (hEq : IsGaugeEquivalent k A A')
    {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) (hΛ0 : Λ ≠ 0)
    {s : ℕ} (n : Fin s → ℤ) (ψ : MvPolynomial (Fin s) k)
    (hψ : MvPolynomial.aeval (fun i ↦ sweedlerPowerCenter hΛ (n i)) ψ = 0) :
    ∃ (Λ' : A') (hΛ' : Λ' ∈ TauCeti.leftIntegral k A'),
      Λ' ≠ 0 ∧ MvPolynomial.aeval (fun i ↦ sweedlerPowerCenter hΛ' (n i)) ψ = 0 := by
  obtain ⟨_, _, Λ', hΛ', hΛ'0, -, hiff⟩ :=
    exists_leftIntegral_sweedlerPower_eq_of_isGaugeEquivalent hEq hΛ hΛ0
  exact ⟨Λ', hΛ', hΛ'0, (hiff n ψ).mp hψ⟩

/-- Unimodular polynomial invariance (`mvOrderedEval` form) for gauge-equivalent finite-dimensional
unimodular Hopf algebras $A, A'$ and nonzero $\Lambda \in \int_A^\ell$. -/
theorem exists_leftIntegral_mvOrderedEval_sweedlerPower_eq_zero_of_isGaugeEquivalent
    [Bialgebra.IsUnimodular k A] [Bialgebra.IsUnimodular k A'] (hEq : IsGaugeEquivalent k A A')
    {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) (hΛ0 : Λ ≠ 0)
    {s : ℕ} (n : Fin s → ℤ) (ψ : MvPolynomial (Fin s) k)
    (hψ : mvOrderedEval (fun i ↦ sweedlerPower k A (n i) Λ) ψ = 0) :
    ∃ Λ' ∈ TauCeti.leftIntegral k A',
      Λ' ≠ 0 ∧ mvOrderedEval (fun i ↦ sweedlerPower k A' (n i) Λ') ψ = 0 := by
  obtain ⟨Λ', hΛ', hΛ'0, hψ'⟩ :=
    exists_leftIntegral_aeval_sweedlerPowerCenter_eq_zero_of_isGaugeEquivalent hEq hΛ hΛ0 n ψ
      ((aeval_sweedlerPowerCenter_eq_zero_iff hΛ n ψ).mpr hψ)
  exact ⟨Λ', hΛ', hΛ'0, (aeval_sweedlerPowerCenter_eq_zero_iff hΛ' n ψ).mp hψ'⟩

end UnimodularInvariants

section SemisimpleInvariants

/-- Predicate asserting that $\Lambda \in A$ is a nonzero idempotent left integral of $A$. -/
def IsIdempotentLeftIntegral (k A : Type*) [Field k] [Ring A] [Bialgebra k A] (Λ : A) : Prop :=
  Λ ∈ TauCeti.leftIntegral k A ∧ Λ ≠ 0 ∧ Λ * Λ = Λ

/-- Over a field $k$, $\Lambda \in A$ is a nonzero idempotent left integral iff
$\Lambda \in \int_A^\ell$ and $\varepsilon(\Lambda) = 1$. -/
theorem isIdempotentLeftIntegral_iff_counit_eq_one {k A : Type*} [Field k] [Ring A]
    [Bialgebra k A] {Λ : A} : IsIdempotentLeftIntegral k A Λ ↔
      Λ ∈ TauCeti.leftIntegral k A ∧ Coalgebra.counit (R := k) Λ = 1 := by
  refine ⟨fun ⟨hΛ, hΛ0, hidem⟩ ↦ ⟨hΛ, ?_⟩, fun ⟨hΛ, hc⟩ ↦ ⟨hΛ, ?_, ?_⟩⟩
  · have hmul : (Coalgebra.counit (R := k) Λ - 1) • Λ = 0 := by
      rw [sub_smul, ← TauCeti.mem_leftIntegral_iff.mp hΛ Λ, hidem, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hmul).resolve_right hΛ0)
  · rintro rfl; exact zero_ne_one ((map_zero (Coalgebra.counit (R := k))).symm.trans hc)
  · rw [TauCeti.mem_leftIntegral_iff.mp hΛ Λ, hc, one_smul]

/-- Every semisimple Hopf algebra over a field $k$ admits a unique idempotent left integral. -/
theorem existsUnique_isIdempotentLeftIntegral (k A : Type*) [Field k] [Ring A] [HopfAlgebra k A]
    [IsSemisimpleRing A] : ∃! Λ : A, IsIdempotentLeftIntegral k A Λ := by
  have _ : Bialgebra.IsUnimodular k A := HopfAlgebra.isUnimodular_of_isSemisimpleRing k A
  obtain ⟨Λ, hΛ, hc⟩ :=
    (HopfAlgebra.isSemisimpleRing_iff_exists_leftIntegral_counit_eq_one k).mp ‹IsSemisimpleRing A›
  refine ⟨Λ, isIdempotentLeftIntegral_iff_counit_eq_one.mpr ⟨hΛ, hc⟩, fun Λ' hΛ' ↦ ?_⟩
  obtain ⟨hΛ'L, hc'⟩ := isIdempotentLeftIntegral_iff_counit_eq_one.mp hΛ'
  have hΛ'R : Λ' ∈ TauCeti.rightIntegral k A :=
    Bialgebra.IsUnimodular.leftIntegral_eq_rightIntegral (R := k) (B := A) ▸ hΛ'L
  calc Λ' = Coalgebra.counit (R := k) Λ • Λ' := by rw [hc, one_smul]
    _ = Λ' * Λ := (TauCeti.mem_rightIntegral_iff.mp hΛ'R Λ).symm
    _ = Coalgebra.counit (R := k) Λ' • Λ := TauCeti.mem_leftIntegral_iff.mp hΛ Λ'
    _ = Λ := by rw [hc', one_smul]

local instance instFiniteDimensionalOfIsSemisimpleHopf {k : Type u} {B : Type v} [Field k]
    [Ring B] [HopfAlgebra k B] [IsSemisimpleRing B] : FiniteDimensional k B :=
  HopfAlgebra.finiteDimensional_of_isSemisimpleRing k B
local instance instIsUnimodularOfIsSemisimpleHopf {k : Type u} {B : Type v} [Field k]
    [Ring B] [HopfAlgebra k B] [IsSemisimpleRing B] : Bialgebra.IsUnimodular k B :=
  HopfAlgebra.isUnimodular_of_isSemisimpleRing k B

section SemisimpleGaugeInvariance

variable {k : Type u} {A A' : Type v} [Field k] [Ring A] [HopfAlgebra k A] [IsSemisimpleRing A]
  [Ring A'] [HopfAlgebra k A'] [IsSemisimpleRing A']

/-- Full polynomial gauge invariance (`mvOrderedEval` form) for semisimple Hopf algebras $A, A'$
with idempotent left integrals $\Lambda, \Lambda'$. -/
theorem mvOrderedEval_sweedlerPower_idempotent_eq_zero_iff_of_isGaugeEquivalent
    (hEq : IsGaugeEquivalent k A A') {Λ : A} (hΛ : IsIdempotentLeftIntegral k A Λ)
    {Λ' : A'} (hΛ' : IsIdempotentLeftIntegral k A' Λ')
    {s : ℕ} (n : Fin s → ℤ) (ψ : MvPolynomial (Fin s) k) :
    mvOrderedEval (fun i ↦ sweedlerPower k A (n i) Λ) ψ = 0 ↔
      mvOrderedEval (fun i ↦ sweedlerPower k A' (n i) Λ') ψ = 0 := by
  obtain ⟨J, σ, μ, hσΛ, hP⟩ := exists_twist_bialgEquiv_scalar_sweedlerPower_of_isGaugeEquivalent
    hEq hΛ.1 hΛ.2.1 hΛ'.1 hΛ'.2.1
  have hμ : (μ : k) = 1 := by
    have hc := congrArg (Coalgebra.counit (R := k)) hσΛ
    rw [TwistDeform.algEquiv_apply, ← TwistDeform.counit_eq,
      CoalgHomClass.counit_comp_apply, (isIdempotentLeftIntegral_iff_counit_eq_one.mp hΛ').2,
      map_smul, (isIdempotentLeftIntegral_iff_counit_eq_one.mp hΛ).2, smul_eq_mul, mul_one] at hc
    exact hc.symm
  have hP1 (m : ℤ) : TwistDeform.algEquiv J (σ (sweedlerPower k A' m Λ')) =
      sweedlerPower k A m Λ := by
    rw [hP m, hμ, one_smul, twistT_eq_one_of_isUnimodular J, one_mul]
  let f : A' ≃ₐ[k] A := σ.toAlgEquiv.trans (TwistDeform.algEquiv J)
  rw [← map_eq_zero_iff f f.injective, map_mvOrderedEval f,
    show (fun i ↦ f (sweedlerPower k A' (n i) Λ')) = fun i ↦ sweedlerPower k A (n i) Λ from
      funext fun i ↦ hP1 (n i)]

/-- Full polynomial gauge invariance (`MvPolynomial.aeval` on `sweedlerPowerCenter`) for semisimple
Hopf algebras $A, A'$ with idempotent left integrals $\Lambda, \Lambda'$. -/
theorem aeval_sweedlerPowerCenter_eq_zero_iff_of_isGaugeEquivalent
    (hEq : IsGaugeEquivalent k A A') {Λ : A} (hΛ : IsIdempotentLeftIntegral k A Λ)
    {Λ' : A'} (hΛ' : IsIdempotentLeftIntegral k A' Λ')
    {s : ℕ} (n : Fin s → ℤ) (ψ : MvPolynomial (Fin s) k) :
    MvPolynomial.aeval (fun i ↦ sweedlerPowerCenter hΛ.1 (n i)) ψ = 0 ↔
      MvPolynomial.aeval (fun i ↦ sweedlerPowerCenter hΛ'.1 (n i)) ψ = 0 := by
  rw [aeval_sweedlerPowerCenter_eq_zero_iff, aeval_sweedlerPowerCenter_eq_zero_iff]
  exact mvOrderedEval_sweedlerPower_idempotent_eq_zero_iff_of_isGaugeEquivalent hEq hΛ hΛ' n ψ

end SemisimpleGaugeInvariance

end SemisimpleInvariants

/-! ### 4. Character-Ratio and Higher Frobenius–Schur Gauge Invariants (Proposition 4.4) -/

section CharacterInvariants

/-- Every Sweedler power map $P_n$ ($n \in \mathbb{Z}$) preserves the counit:
$\varepsilon(P_n(b)) = \varepsilon(b)$. -/
@[simp, grind =] theorem counit_sweedlerPower {R B : Type*} [CommSemiring R] [Semiring B]
    [HopfAlgebra R B] (n : ℤ) (b : B) :
    Coalgebra.counit (R := R) (sweedlerPower R B n b) = Coalgebra.counit (R := R) b := by
  classical
  have hcounit_sum (x : B) : ∑ i ∈ (ℛ R x).index, Coalgebra.counit (R := R) ((ℛ R x).left i) *
      Coalgebra.counit (R := R) ((ℛ R x).right i) = Coalgebra.counit (R := R) x := by
    simpa only [map_sum, map_smul, smul_eq_mul] using
      congrArg (Coalgebra.counit (R := R)) (Coalgebra.sum_counit_smul (ℛ R x))
  induction n using Int.induction_on generalizing b with
  | zero => simp
  | succ i ih =>
      rw [sweedlerPower_add_one_sum (i : ℤ) (ℛ R b), map_sum]
      exact (Finset.sum_congr rfl fun j _ ↦ by rw [Bialgebra.counit_mul, ih]).trans (hcounit_sum b)
  | pred i ih =>
      rw [sweedlerPower_sub_one_sum (-(i : ℤ)) (ℛ R b), map_sum]
      exact (Finset.sum_congr rfl fun j _ ↦ by
        rw [Bialgebra.counit_mul, ih, HopfAlgebra.counit_antipode]).trans (hcounit_sum b)

/-- Evaluating the character ratio against the monoidal unit $W = \mathbb{1}$ recovers
$\chi_V(P_n(\varepsilon(\Lambda)^{-1} \cdot \Lambda))$. -/
theorem character_sweedlerPower_div_tensorUnit_eq {k : Type u} {A : Type v} [Field k]
    [Ring A] [HopfAlgebra k A] (V : Bialgebra.FDModCat k A) (n m : ℤ) (Λ : A) :
    Bialgebra.FDModCat.character V (sweedlerPower k A n Λ) /
        Bialgebra.FDModCat.character (𝟙_ (Bialgebra.FDModCat k A)) (sweedlerPower k A m Λ) =
      Bialgebra.FDModCat.character V
        (sweedlerPower k A n ((Coalgebra.counit (R := k) Λ)⁻¹ • Λ)) := by
  rw [Bialgebra.FDModCat.character_tensorUnit, counit_sweedlerPower, map_smul,
    Bialgebra.FDModCat.character_smul, div_eq_inv_mul]

variable {k : Type u} {A A' : Type v} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring A'] [HopfAlgebra k A'] [FiniteDimensional k A']

/-- Character-ratio gauge invariance on finite-dimensional unimodular Hopf algebras: if
$\chi_W(P_m(\Lambda)) \neq 0$, then across any $k$-linear strong monoidal equivalence `E`,
$\chi_{E(W)}(P'_m(\Lambda')) \neq 0$ and $\chi_{E(V)}(P'_n(\Lambda')) / \chi_{E(W)}(P'_m(\Lambda'))
= \chi_V(P_n(\Lambda)) / \chi_W(P_m(\Lambda))$ for all $V$ and $n \in \mathbb{Z}$. -/
theorem character_sweedlerPower_div_eq_of_monoidalEquiv [Bialgebra.IsUnimodular k A]
    (E : Bialgebra.FDModCat k A ≌ Bialgebra.FDModCat k A') [E.functor.Linear k]
    [E.functor.Monoidal] {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) (hΛ0 : Λ ≠ 0)
    {Λ' : A'} (hΛ' : Λ' ∈ TauCeti.leftIntegral k A') (hΛ'0 : Λ' ≠ 0)
    (W : Bialgebra.FDModCat k A) (m : ℤ)
    (hW : Bialgebra.FDModCat.character W (sweedlerPower k A m Λ) ≠ 0)
    (V : Bialgebra.FDModCat k A) (n : ℤ) :
    Bialgebra.FDModCat.character (E.functor.obj W) (sweedlerPower k A' m Λ') ≠ 0 ∧
      Bialgebra.FDModCat.character (E.functor.obj V) (sweedlerPower k A' n Λ') /
          Bialgebra.FDModCat.character (E.functor.obj W) (sweedlerPower k A' m Λ') =
        Bialgebra.FDModCat.character V (sweedlerPower k A n Λ) /
          Bialgebra.FDModCat.character W (sweedlerPower k A m Λ) := by
  obtain ⟨J, -, μ, -, -, hchar⟩ :=
    exists_twist_bialgEquiv_scalar_sweedlerPower_of_monoidalEquiv E hΛ hΛ0 hΛ' hΛ'0
  have hU (U : Bialgebra.FDModCat k A) (r : ℤ) :
      Bialgebra.FDModCat.character (E.functor.obj U) (sweedlerPower k A' r Λ') =
        (μ : k) * Bialgebra.FDModCat.character U (sweedlerPower k A r Λ) := by
    rw [hchar U r, twistT_eq_one_of_isUnimodular J, one_mul]
  exact ⟨by rw [hU W m]; exact mul_ne_zero μ.ne_zero hW,
    by rw [hU V n, hU W m, mul_div_mul_left _ _ μ.ne_zero]⟩

/-- Higher Frobenius–Schur indicator gauge invariance over an arbitrary field $k$: for idempotent
left integrals $\Lambda, \Lambda'$, any $k$-linear strong monoidal equivalence `E` satisfies
$\chi_{E(V)}(P'_n(\Lambda')) = \chi_V(P_n(\Lambda))$ for all $V$ and $n \in \mathbb{Z}$. -/
theorem character_sweedlerPower_idempotent_eq_of_monoidalEquiv
    (E : Bialgebra.FDModCat k A ≌ Bialgebra.FDModCat k A') [E.functor.Linear k]
    [E.functor.Monoidal] {Λ : A} (hΛ : IsIdempotentLeftIntegral k A Λ)
    {Λ' : A'} (hΛ' : IsIdempotentLeftIntegral k A' Λ')
    (V : Bialgebra.FDModCat k A) (n : ℤ) :
    Bialgebra.FDModCat.character (E.functor.obj V) (sweedlerPower k A' n Λ') =
      Bialgebra.FDModCat.character V (sweedlerPower k A n Λ) := by
  have _ : IsSemisimpleRing A :=
    (HopfAlgebra.isSemisimpleRing_iff_exists_leftIntegral_counit_eq_one k).mpr
      ⟨Λ, isIdempotentLeftIntegral_iff_counit_eq_one.mp hΛ⟩
  have _ : Bialgebra.IsUnimodular k A := HopfAlgebra.isUnimodular_of_isSemisimpleRing k A
  have hUnitA : Bialgebra.FDModCat.character (𝟙_ (Bialgebra.FDModCat k A))
      (sweedlerPower k A 0 Λ) = 1 := by
    rw [Bialgebra.FDModCat.character_tensorUnit, counit_sweedlerPower,
      (isIdempotentLeftIntegral_iff_counit_eq_one.mp hΛ).2]
  have hUnitA' : Bialgebra.FDModCat.character
      (E.functor.obj (𝟙_ (Bialgebra.FDModCat k A))) (sweedlerPower k A' 0 Λ') = 1 := by
    rw [Bialgebra.FDModCat.character_congr_iso (Functor.Monoidal.εIso E.functor).symm,
      Bialgebra.FDModCat.character_tensorUnit, counit_sweedlerPower,
      (isIdempotentLeftIntegral_iff_counit_eq_one.mp hΛ').2]
  simpa only [hUnitA, hUnitA', div_one] using (character_sweedlerPower_div_eq_of_monoidalEquiv E
    hΛ.1 hΛ.2.1 hΛ'.1 hΛ'.2.1 (𝟙_ (Bialgebra.FDModCat k A)) 0
    (by rw [hUnitA]; exact one_ne_zero) V n).2

end CharacterInvariants

/-! ### 5. Concrete Non-Vacuity Witness on `kleinFourDrinfeldTwist` -/

section KleinFourWitness

/-- Concrete non-vacuity witness on $\mathbb{Q}[V_4]$ (`MonoidAlgebra ℚ (Multiplicative (ZMod 2 ×
ZMod 2))`) and `TwistDeform kleinFourDrinfeldTwist`, simultaneously witnessing twist
non-triviality, gauge equivalence, semisimplicity, idempotent left integrals, transport of
$P_2(\Lambda) - P_0(\Lambda) = 0$, and character invariance on the regular module. -/
theorem kleinFour_gaugeInvariants_witness :
    let V4 := Multiplicative (ZMod 2 × ZMod 2)
    let A := MonoidAlgebra ℚ V4
    let J := kleinFourDrinfeldTwist
    let A' := TwistDeform J
    let Λ : A := (4⁻¹ : ℚ) • ∑ g : V4, MonoidAlgebra.single g (1 : ℚ)
    let Λ' : A' := TwistDeform.ofHopf J Λ
    J ≠ TwistCocycle.trivial ℚ A ∧ IsGaugeEquivalent ℚ A A' ∧
      IsSemisimpleRing A ∧ IsSemisimpleRing A' ∧
      IsIdempotentLeftIntegral ℚ A Λ ∧ IsIdempotentLeftIntegral ℚ A' Λ' ∧
      sweedlerPower ℚ A' 2 Λ' - sweedlerPower ℚ A' 0 Λ' = 0 ∧
      ∃ W : Bialgebra.FDModCat ℚ A,
        Bialgebra.FDModCat.character W (sweedlerPower ℚ A 0 Λ) = 4 ∧
        ∀ (V : Bialgebra.FDModCat ℚ A) (n : ℤ),
          Bialgebra.FDModCat.character (J.fdModCatEquiv.functor.obj V)
            (sweedlerPower ℚ A' n Λ') = Bialgebra.FDModCat.character V (sweedlerPower ℚ A n Λ) := by
  let V4 := Multiplicative (ZMod 2 × ZMod 2); let A := MonoidAlgebra ℚ V4
  let J := kleinFourDrinfeldTwist; let A' := TwistDeform J
  have _ : FiniteDimensional ℚ A := Module.Finite.of_basis (MonoidAlgebra.basis V4 ℚ)
  have _ : FiniteDimensional ℚ A' := TwistDeform.finiteDimensional J
  let Λ : A := (4⁻¹ : ℚ) • ∑ g : V4, MonoidAlgebra.single g (1 : ℚ)
  let Λ' : A' := TwistDeform.ofHopf J Λ
  have hEq : IsGaugeEquivalent ℚ A A' := IsGaugeEquivalent.drinfeldTwistDeform J
  have hΛ_mem : Λ ∈ TauCeti.leftIntegral ℚ A :=
    Submodule.smul_mem _ _ (MonoidAlgebra.sum_single_one_mem_leftIntegral ℚ V4)
  have hcard : Fintype.card V4 = 4 := by rw [Fintype.card_congr Multiplicative.toAdd]; decide
  have hc_single (g : V4) : Coalgebra.counit (R := ℚ) (MonoidAlgebra.single g (1 : ℚ)) = 1 := by
    rw [MonoidAlgebra.counit_single, CommSemiring.counit_apply]
  have hcΛ : Coalgebra.counit (R := ℚ) Λ = 1 := by
    simp only [Λ, map_smul, map_sum, hc_single, Finset.sum_const, Finset.card_univ, hcard]; norm_num
  have hΛ_idem : IsIdempotentLeftIntegral ℚ A Λ :=
    isIdempotentLeftIntegral_iff_counit_eq_one.mpr ⟨hΛ_mem, hcΛ⟩
  have hΛ'_idem : IsIdempotentLeftIntegral ℚ A' Λ' := isIdempotentLeftIntegral_iff_counit_eq_one.mpr
    ⟨(TwistDeform.ofHopf_mem_leftIntegral_iff J Λ).mpr hΛ_mem,
     (TwistDeform.counit_ofHopf J Λ).trans hcΛ⟩
  have hssA : IsSemisimpleRing A :=
    (HopfAlgebra.isSemisimpleRing_iff_exists_leftIntegral_counit_eq_one ℚ).mpr ⟨Λ, hΛ_mem, hcΛ⟩
  have hP2A : sweedlerPower ℚ A 2 Λ - sweedlerPower ℚ A 0 Λ = 0 := by
    have hg2 (g : V4) : g ^ (2 : ℤ) = 1 := by
      obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
      rw [zpow_two, ← ofAdd_add, (Prod.ext (CharTwo.add_self_eq_zero a)
        (CharTwo.add_self_eq_zero b) : (a, b) + (a, b) = (0 : ZMod 2 × ZMod 2)), ofAdd_zero]
    have hstep (g : V4) : sweedlerPower ℚ A 2 (MonoidAlgebra.single g (1 : ℚ)) = 1 := by
      change sweedlerPower ℚ (MonoidAlgebra ℚ V4) 2 (MonoidAlgebra.single g (1 : ℚ)) = 1
      rw [sweedlerPower_monoidAlgebra_single, hg2 g, MonoidAlgebra.one_def]
    have hsum2 : sweedlerPower ℚ A 2 Λ = 1 := by
      simp only [Λ, map_smul, map_sum, hstep, Finset.sum_const, Finset.card_univ, hcard]
      change (4⁻¹ : ℚ) • ((4 : ℚ) • (1 : A)) = 1; rw [smul_smul]; norm_num
    rw [hsum2, sweedlerPower_zero, hcΛ, one_smul, sub_self]
  have hP2A' : sweedlerPower ℚ A' 2 Λ' - sweedlerPower ℚ A' 0 Λ' = 0 := by
    let c : Fin 2 → ℚ := ![1, -1]; let n : Fin 2 → ℤ := ![2, 0]
    have hlinA : ∑ i : Fin 2, c i • sweedlerPower ℚ A (n i) Λ = 0 := by
      simpa [Fin.sum_univ_two, c, n, sub_eq_add_neg] using hP2A
    simpa [Fin.sum_univ_two, c, n, sub_eq_add_neg] using
      (sum_smul_sweedlerPower_eq_zero_iff_of_isGaugeEquivalent hEq hΛ_idem.1 hΛ_idem.2.1
        hΛ'_idem.1 hΛ'_idem.2.1 c n).mp hlinA
  let W : Bialgebra.FDModCat ℚ A := Bialgebra.FDModCat.regular ℚ A
  have hcharW : Bialgebra.FDModCat.character W (sweedlerPower ℚ A 0 Λ) = 4 := by
    have hdimW : Module.finrank ℚ W = 4 := by
      change Module.finrank ℚ (ULift.{0} A) = 4
      rw [(ULift.moduleEquiv : ULift.{0} A ≃ₗ[ℚ] A).finrank_eq,
        Module.finrank_eq_card_basis (MonoidAlgebra.basis V4 ℚ), hcard]
    rw [sweedlerPower_zero, hcΛ, one_smul, Bialgebra.FDModCat.character_one, hdimW]; norm_num
  exact ⟨kleinFourDrinfeldTwist_ne_trivial, hEq, hssA,
    (isSemisimpleRing_iff_of_isGaugeEquivalent hEq).mp hssA, hΛ_idem, hΛ'_idem, hP2A', W, hcharW,
    fun V n ↦ character_sweedlerPower_idempotent_eq_of_monoidalEquiv J.fdModCatEquiv
      hΛ_idem hΛ'_idem V n⟩

end KleinFourWitness

end Papers.arxiv_2201_10710
