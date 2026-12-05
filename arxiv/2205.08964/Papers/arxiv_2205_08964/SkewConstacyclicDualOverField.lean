module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ying Zhao, "Skew constacyclic codes over a class of finite commutative semisimple rings",
arXiv:2205.08964 (v1, 2022), https://arxiv.org/abs/2205.08964.
Original paper copyright (c) 2022 Ying Zhao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2205_08964.SkewConstacyclicOverField

import Mathlib.Tactic.FinCases
import TauCeti.FieldTheory.Finite.Four
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Duals of Skew Constacyclic Codes over Finite Fields

Formalization of Section 2.2 (`CodeoverF.tex`, lines 135–220) of Ying Zhao's *"Skew constacyclic
codes over a class of finite commutative semisimple rings"* (`arXiv:2205.08964v1`).

## Main declarations & source correspondence

* `Papers.arxiv_2205_08964.isSkewConstacyclicCode_euclideanDual`
  (`CodeoverF.tex`, Theorem 2.10).
* `Papers.arxiv_2205_08964.dual_skewPoly_factorization`
  (`CodeoverF.tex`, Lemma 2.11).
* `Papers.arxiv_2205_08964.dual_genSkewPoly_eq`
  (`CodeoverF.tex`, Theorem 2.12).
* `Papers.arxiv_2205_08964.skewReciprocalPoly`,
  `Papers.arxiv_2205_08964.one_sub_mul_X_pow_eq_hbarStar_mul_tildeG`,
  `Papers.arxiv_2205_08964.tildeGLiteral`,
  `Papers.arxiv_2205_08964.erratum_tildeG_counterexample`,
  `Papers.arxiv_2205_08964.euclideanDual_le_iff_of_isSkewConstacyclicCode`,
  `Papers.arxiv_2205_08964.le_euclideanDual_iff_of_isSkewConstacyclicCode`
  (`CodeoverF.tex`, line 194 and Theorem 2.13).

## Formalization Notes

* `CodeoverF.tex`, Section 2.2, line 194 and Theorem 2.13 (`arXiv:2205.08964v1`) define
  `\tilde{g}(x)` with degree bound `k` instead of `n - k = \deg g`, breaking
  `1 - \lambda x^n = \hbar^*(x)\tilde{g}(x)` and `C \subset C^\perp` when `n ≠ 2k`; see
  `erratum_tildeG_counterexample` and `skewReciprocalPoly`.
-/

@[expose] public section

namespace Papers.arxiv_2205_08964

open Finset Matrix TauCeti TauCeti.OreExtension

/-! ### Dual codes, dual generator polynomials, reciprocal polynomials, and containment -/

section DualCodes

private theorem surjective_of_injective_semilin {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] (θ : F ≃+* F) (f : V →ₛₗ[θ.toRingHom] V)
    (hinj : Function.Injective f) : Function.Surjective f := by
  let k := Module.finrank F V
  let b : Module.Basis (Fin k) F V := Module.finBasis F V
  have hli : LinearIndependent F (fun i : Fin k ↦ f (b i)) := by
    rw [Fintype.linearIndependent_iff]; intro a ha i
    have ha' : f (∑ j : Fin k, θ.symm (a j) • b j) = 0 := by
      rw [map_sum]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans ha
      rw [map_smulₛₗ]; change θ (θ.symm (a j)) • f (b j) = a j • f (b j)
      rw [RingEquiv.apply_symm_apply]
    have hsum0 : (∑ j : Fin k, θ.symm (a j) • b j) = 0 := hinj (ha'.trans (map_zero f).symm)
    have hcoeff0 : θ.symm (a i) = 0 :=
      (Fintype.linearIndependent_iff.mp b.linearIndependent) _ hsum0 i
    have h := congrArg θ hcoeff0; rw [RingEquiv.apply_symm_apply, map_zero] at h; exact h
  have hspan_top : Submodule.span F (Set.range (fun i : Fin k ↦ f (b i))) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans (Fintype.card_fin k))
  let Rng : Submodule F V :=
    { carrier := Set.range f, zero_mem' := ⟨0, map_zero f⟩,
      add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add f x y⟩,
      smul_mem' := by
        rintro a _ ⟨x, rfl⟩
        refine ⟨θ.symm a • x, ?_⟩
        rw [map_smulₛₗ]; change θ (θ.symm a) • f x = a • f x; rw [RingEquiv.apply_symm_apply] }
  have hle : (⊤ : Submodule F V) ≤ Rng := by
    rw [← hspan_top, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact ⟨b i, rfl⟩
  intro y; exact hle Submodule.mem_top

/-- The Euclidean dual of a `θ`-`λ`-cyclic code over a field `F` is `θ`-`λ⁻¹`-cyclic. -/
theorem isSkewConstacyclicCode_euclideanDual {F : Type*} [Field F] {n : ℕ}
    {θ : F ≃+* F} {lam : Fˣ} {C : LinearCode F (Fin n)}
    (hC : IsSkewConstacyclicCode θ lam C) :
    IsSkewConstacyclicCode θ lam⁻¹ (Submodule.euclideanDual C) := by
  let S : C →ₛₗ[θ.toRingHom] C :=
    { toFun := fun x ↦ ⟨skewConstacyclicShift F n θ (lam : F) x.1, hC x.1 x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun a x ↦ Subtype.ext (skewConstacyclicShift_smul n θ (lam : F) a x.1) }
  have hS_surj : Function.Surjective S := surjective_of_injective_semilin θ S fun x y hxy ↦
    Subtype.ext ((skewConstacyclicShiftEquiv F n θ lam).injective (congrArg Subtype.val hxy))
  intro z hz; rw [Submodule.mem_euclideanDual] at hz ⊢; intro y hy
  obtain ⟨⟨c, hc⟩, hcy⟩ := hS_surj ⟨y, hy⟩
  have hy_eq : skewConstacyclicShift F n θ (lam : F) c = y := congrArg Subtype.val hcy
  rcases n with _ | m
  · simp [dotProduct]
  · rw [← hy_eq, dotProduct, Fin.sum_univ_succ]
    simp only [skewConstacyclicShift_apply, Fin.val_zero, ↓reduceIte, cyclicShiftPerm_symm_zero,
      RingEquiv.coe_toRingHom, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      cyclicShiftPerm_symm_succ]
    have h0 :
        ((lam : F) * θ (c (Fin.last m))) * (((lam⁻¹ : Fˣ) : F) * θ (z (Fin.last m))) =
          θ (c (Fin.last m) * z (Fin.last m)) := by
      rw [map_mul]
      calc ((lam : F) * θ (c (Fin.last m))) * (((lam⁻¹ : Fˣ) : F) * θ (z (Fin.last m)))
          = ((lam : F) * ((lam⁻¹ : Fˣ) : F)) * (θ (c (Fin.last m)) * θ (z (Fin.last m))) := by ring
        _ = θ (c (Fin.last m)) * θ (z (Fin.last m)) := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    have hrest :
        (∑ x : Fin m, θ (c x.castSucc) * θ (z x.castSucc)) =
          θ (∑ x : Fin m, c x.castSucc * z x.castSucc) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun x _ ↦ (map_mul θ _ _).symm
    rw [h0, hrest, ← map_add, add_comm]
    have hdot : (∑ x : Fin m, c x.castSucc * z x.castSucc) + c (Fin.last m) * z (Fin.last m) =
        c ⬝ᵥ z := by rw [dotProduct, Fin.sum_univ_castSucc]
    rw [hdot, hz c hc, map_zero]

private theorem ringEquivToIntAlgHom_iterate_apply {R : Type*} [Ring R] (θ : R ≃+* R)
    (k : ℕ) (x : R) :
    (ringEquivToIntAlgHom θ)^[k] x = (θ^[k]) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, ringEquivToIntAlgHom_apply]

private theorem ringEquiv_pow_apply {R : Type*} [Ring R] (θ : R ≃+* R) (k : ℕ) (x : R) :
    (θ ^ k) x = (θ^[k]) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have hmul : (θ ^ (k + 1)) x = (θ ^ k) (θ x) := by rw [pow_succ]; rfl
    rw [hmul, Function.iterate_succ_apply, ih (θ x)]

private theorem iterate_theta_add_symm {F : Type*} [Ring F] (θ : F ≃+* F) (a b : ℕ) (x : F) :
    (θ^[a + b]) ((θ.symm^[b]) x) = (θ^[a]) x := by
  rw [Function.iterate_add_apply]; congr 1
  induction b generalizing x with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, RingEquiv.apply_symm_apply]

private theorem iterate_theta_of_le {F : Type*} [Ring F] (θ : F ≃+* F) {k n : ℕ} (hk : k ≤ n)
    (x : F) : (θ^[n]) ((θ.symm^[k]) x) = (θ^[n - k]) x := by
  have hnk : n = (n - k) + k := (Nat.sub_add_cancel hk).symm
  conv_lhs => rw [hnk]
  exact iterate_theta_add_symm θ (n - k) k x

private theorem hbar_coeff_zero_ne_zero {F : Type*} [Field F] (θ : F ≃+* F) (lam : Fˣ)
    {n k : ℕ} (hn : 0 < n) {g hbar : SkewPoly F θ}
    (hghbar : (X : SkewPoly F θ) ^ n - OreExtension.C ((θ.symm^[k]) (lam : F)) = g * hbar) :
    hbar.coeff 0 ≠ 0 := by
  intro h0
  have hc0 := congrArg (fun p : SkewPoly F θ ↦ coeff p 0) hghbar
  have hmul0 : coeff (g * hbar) 0 = g.coeff 0 * hbar.coeff 0 := by
    rw [coeff_mul_zero_derivation]; simp
  rw [hmul0, h0, mul_zero, coeff_sub, X_pow_eq_monomial, coeff_monomial, coeff_C] at hc0
  simp [hn.ne'] at hc0
  exact lam.ne_zero ((θ.symm.injective.iterate k) (hc0.trans (iterate_map_zero θ.symm k).symm))

private theorem coeff_hbarStar_eq {F : Type*} [Ring F] (θ : F ≃+* F) (k : ℕ)
    (hbar : SkewPoly F θ) (r : ℕ) :
    coeff ((∑ j ∈ Finset.range (k + 1), monomial j ((θ^[j]) (hbar.coeff (k - j)))) : SkewPoly F θ)
      r = if r ≤ k then (θ^[r]) (hbar.coeff (k - r)) else 0 := by
  rw [finsetSum_coeff]
  split_ifs with hr
  · rw [Finset.sum_eq_single r
      (fun j _ hjr ↦ by rw [coeff_monomial]; split_ifs with h <;> [exact absurd h hjr; rfl])
      (fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) hmem)]; simp
  · exact Finset.sum_eq_zero fun j hj ↦ by
      rw [coeff_monomial]; have hj' := Finset.mem_range.mp hj
      split_ifs with h <;> [omega; rfl]

/-- If `g` is monic of degree `n - k` (`k ≤ n`) and `X ^ n - C (lam : F) = h * g` in `F[x; θ]`,
then `X ^ n - C ((θ.symm^[k]) (lam : F)) = g * (C (lam⁻¹ : F) * h * C ((θ.symm^[k]) (lam : F)))`.
-/
theorem dual_skewPoly_factorization {F : Type*} [Field F] (θ : F ≃+* F) (lam : Fˣ)
    {n k : ℕ} (hk : k ≤ n) {g h : SkewPoly F θ} (hg_monic : g.Monic)
    (hg_deg : g.natDegree = n - k)
    (hfac : (X : SkewPoly F θ) ^ n - OreExtension.C (lam : F) = h * g) :
    (X : SkewPoly F θ) ^ n - OreExtension.C ((θ.symm^[k]) (lam : F)) =
      g * (OreExtension.C (lam⁻¹ : F) * h * OreExtension.C ((θ.symm^[k]) (lam : F))) := by
  let gTheta : SkewPoly F θ :=
    ∑ i ∈ Finset.range (g.natDegree + 1), monomial i ((θ^[n]) (g.coeff i))
  have hXn_g : (X : SkewPoly F θ) ^ n * g = gTheta * X ^ n := by
    conv_lhs => arg 2; rw [← sum_monomial_coeff_range θ (Or.inr (le_refl g.natDegree))]
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [X_pow_eq_monomial, monomial_mul_monomial_zero, one_mul, iterate_map_one, mul_one,
      ringEquivToIntAlgHom_iterate_apply, add_comm n i]
  have hdeg_le : gTheta.natDegree ≤ n - k := by
    refine natDegree_le_iff.mpr fun m hm ↦ ?_; rw [finsetSum_coeff]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [coeff_monomial]; have hi' := Finset.mem_range.mp hi
      split_ifs with h <;> [omega; rfl]
  have hcoeff_top : coeff gTheta (n - k) = 1 := by
    rw [finsetSum_coeff, Finset.sum_eq_single (n - k)
      (fun i _ hin ↦ by rw [coeff_monomial]; split_ifs with h <;> [exact absurd h hin; rfl])
      (fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem)]
    simp only [coeff_monomial, ↓reduceIte, ← hg_deg]
    rw [← leadingCoeff_def, monic_iff.mp hg_monic]; exact iterate_map_one θ n
  have hgTheta_deg : gTheta.natDegree = n - k :=
    le_antisymm hdeg_le (le_natDegree_of_ne_zero (hcoeff_top ▸ one_ne_zero))
  have hgTheta_monic : gTheta.Monic := by rw [monic_iff, leadingCoeff_def, hgTheta_deg, hcoeff_top]
  have hprod : ((X : SkewPoly F θ) ^ n - gTheta * h) * g = gTheta * OreExtension.C (lam : F) := by
    calc ((X : SkewPoly F θ) ^ n - gTheta * h) * g = X ^ n * g - gTheta * (h * g) := by
          rw [sub_mul, mul_assoc]
      _ = gTheta * X ^ n - gTheta * (X ^ n - OreExtension.C (lam : F)) := by rw [hXn_g, ← hfac]
      _ = gTheta * OreExtension.C (lam : F) := by rw [mul_sub, sub_sub_cancel]
  set q : SkewPoly F θ := (X : SkewPoly F θ) ^ n - gTheta * h
  have hClam_ne : (OreExtension.C (lam : F) : SkewPoly F θ) ≠ 0 :=
    fun h0 ↦ lam.ne_zero (by simpa using congrArg (fun x ↦ coeff x 0) h0)
  have hq_ne : q ≠ 0 := fun hq0 ↦
    mul_ne_zero_of_injective (ringEquivToIntAlgHom θ).toRingHom.injective
      hgTheta_monic.ne_zero hClam_ne (by rw [← hprod, hq0, zero_mul])
  have hq_deg : q.natDegree = 0 := by
    have h1 := hg_monic.natDegree_mul hq_ne
    have h2 := natDegree_mul (ringEquivToIntAlgHom θ).toRingHom.injective
      hgTheta_monic.ne_zero hClam_ne
    rw [hprod, h2, natDegree_C, add_zero, hgTheta_deg, hg_deg] at h1; omega
  set c : F := (θ^[n - k]) (lam : F)
  have hq_lc : q.leadingCoeff = c := by
    have h1 := hg_monic.leadingCoeff_mul q
    have h2 := leadingCoeff_mul (ringEquivToIntAlgHom θ).toRingHom.injective
      gTheta (OreExtension.C (lam : F))
    rw [hprod, h2, monic_iff.mp hgTheta_monic, one_mul, hgTheta_deg, leadingCoeff_C] at h1
    exact h1.symm
  have hq_eq : q = OreExtension.C c := by
    rw [eq_C_coeff_zero_of_natDegree_eq_zero hq_deg, ← hq_deg, ← leadingCoeff_def, hq_lc]
  have hCg : OreExtension.C c * g = gTheta * OreExtension.C (lam : F) := by rw [← hq_eq, hprod]
  have hXnc : (X : SkewPoly F θ) ^ n - OreExtension.C c = gTheta * h := by
    rw [← hq_eq]; exact sub_sub_cancel ((X : SkewPoly F θ) ^ n) (gTheta * h)
  have hc_ne : c ≠ 0 := fun hc0 ↦
    lam.ne_zero ((θ.injective.iterate (n - k)) (hc0.trans (iterate_map_zero θ (n - k)).symm))
  set μ : F := (θ.symm^[k]) (lam : F)
  have hXn_mul_C : (X : SkewPoly F θ) ^ n * OreExtension.C μ = OreExtension.C c * X ^ n := by
    rw [X_pow_mul_C_zero]; change OreExtension.C ((θ^[n]) μ) * X ^ n = OreExtension.C c * X ^ n
    rw [iterate_theta_of_le θ hk (lam : F)]
  have hc_inv : (OreExtension.C c⁻¹ : SkewPoly F θ) * OreExtension.C c = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hc_ne, C_one]
  have hlam_inv : (OreExtension.C (lam : F) : SkewPoly F θ) * OreExtension.C (lam⁻¹ : F) = 1 := by
    rw [← C_mul]; simp
  calc (X : SkewPoly F θ) ^ n - OreExtension.C μ
      = OreExtension.C c⁻¹ * (OreExtension.C c * X ^ n) -
          (OreExtension.C c⁻¹ * OreExtension.C c) * OreExtension.C μ := by
        rw [← mul_assoc, hc_inv, one_mul, one_mul]
    _ = OreExtension.C c⁻¹ * ((X : SkewPoly F θ) ^ n - OreExtension.C c) * OreExtension.C μ := by
        rw [← hXn_mul_C]; simp only [mul_sub, sub_mul, mul_assoc]
    _ = OreExtension.C c⁻¹ * (gTheta * h) * OreExtension.C μ := by rw [hXnc]
    _ = OreExtension.C c⁻¹ *
          ((gTheta * OreExtension.C (lam : F)) * (OreExtension.C (lam⁻¹ : F) * h)) *
          OreExtension.C μ := by
        congr 2; rw [mul_assoc gTheta, ← mul_assoc (OreExtension.C (lam : F)), hlam_inv, one_mul]
    _ = OreExtension.C c⁻¹ * ((OreExtension.C c * g) * (OreExtension.C (lam⁻¹ : F) * h)) *
          OreExtension.C μ := by rw [hCg]
    _ = (OreExtension.C c⁻¹ * OreExtension.C c) *
          (g * (OreExtension.C (lam⁻¹ : F) * h * OreExtension.C μ)) := by simp only [mul_assoc]
    _ = g * (OreExtension.C (lam⁻¹ : F) * h * OreExtension.C μ) := by rw [hc_inv, one_mul]

private theorem dual_code_perp_facts {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {θ : F ≃+* F} {lam : Fˣ} {C : LinearCode F (Fin n)} (hC_top : C ≠ ⊤)
    (hC : IsSkewConstacyclicCode θ lam C) {k : ℕ}
    (hk : (genSkewPoly θ lam C).natDegree = n - k) :
    IsSkewConstacyclicCode θ lam⁻¹ (Submodule.euclideanDual C) ∧
      Submodule.euclideanDual C ≠ ⊥ ∧
      (genSkewPoly θ lam⁻¹ (Submodule.euclideanDual C)).natDegree = k := by
  have hg_pos := natDegree_genSkewPoly_pos_of_ne_top hC_top hC
  have hk_lt : k < n := by omega
  have hCPerp_skew := isSkewConstacyclicCode_euclideanDual hC
  have hCPerp_ne : Submodule.euclideanDual C ≠ ⊥ := fun hbot ↦
    hC_top (Submodule.euclideanDual_injective (by rw [hbot, Submodule.euclideanDual_top_eq_bot]))
  have hdim_sum := Submodule.finrank_add_finrank_euclideanDual C
  rw [finrank_of_isSkewConstacyclicCode hC, hk] at hdim_sum
  simp only [Fintype.card_fin] at hdim_sum
  have h1 := finrank_of_isSkewConstacyclicCode hCPerp_skew
  have h2 := natDegree_genSkewPoly_le hCPerp_skew
  refine ⟨hCPerp_skew, hCPerp_ne, by omega⟩

/-- For a proper (`C ≠ ⊤`) `θ`-`λ`-cyclic code `C` of length `n` with generator skew polynomial
`g = genSkewPoly θ lam C` of degree `n - k` and `X ^ n - C (lam : F) = h * g`, the Euclidean dual
`Submodule.euclideanDual C` has generator skew polynomial
`C ((θ^[k]) (hbar.coeff 0))⁻¹ * hbarStar`. -/
theorem dual_genSkewPoly_eq {F : Type*} [Field F] {n : ℕ} [NeZero n] {θ : F ≃+* F}
    {lam : Fˣ} {C : LinearCode F (Fin n)} (hC_top : C ≠ ⊤)
    (hC : IsSkewConstacyclicCode θ lam C) {k : ℕ}
    (hk : (genSkewPoly θ lam C).natDegree = n - k) {h : SkewPoly F θ}
    (hfac : (X : SkewPoly F θ) ^ n - OreExtension.C (lam : F) =
      h * genSkewPoly θ lam C) :
    let hbar : SkewPoly F θ :=
      OreExtension.C (lam⁻¹ : F) * h *
        OreExtension.C ((θ.symm^[k]) (lam : F))
    let hbarStar : SkewPoly F θ :=
      ∑ j ∈ Finset.range (k + 1),
        OreExtension.monomial j ((θ^[j]) (hbar.coeff (k - j)))
    genSkewPoly θ lam⁻¹ (Submodule.euclideanDual C) =
      OreExtension.C ((θ^[k]) (hbar.coeff 0))⁻¹ * hbarStar := by
  classical
  dsimp only
  set g := genSkewPoly θ lam C
  set hbar : SkewPoly F θ :=
    OreExtension.C (lam⁻¹ : F) * h * OreExtension.C ((θ.symm^[k]) (lam : F))
  set hbarStar : SkewPoly F θ :=
    ∑ j ∈ Finset.range (k + 1), monomial j ((θ^[j]) (hbar.coeff (k - j)))
  have hg_monic : g.Monic := monic_genSkewPoly θ lam C
  have hgn : g.natDegree ≤ n := natDegree_genSkewPoly_le hC
  have hg_pos : 0 < g.natDegree := natDegree_genSkewPoly_pos_of_ne_top hC_top hC
  have hk_lt : k < n := by omega
  have hghbar : (X : SkewPoly F θ) ^ n - OreExtension.C ((θ.symm^[k]) (lam : F)) = g * hbar :=
    dual_skewPoly_factorization θ lam hk_lt.le hg_monic hk hfac
  have hcoeff0_ne : hbar.coeff 0 ≠ 0 := hbar_coeff_zero_ne_zero θ lam (NeZero.pos n) hghbar
  set c₀ : F := (θ^[k]) (hbar.coeff 0)
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦
    hcoeff0_ne ((θ.injective.iterate k) (h0.trans (iterate_map_zero θ k).symm))
  have hstar_deg : hbarStar.natDegree ≤ k := natDegree_le_iff.mpr fun m hm ↦ by
    dsimp only [hbarStar]; rw [coeff_hbarStar_eq]; split_ifs with h <;> [omega; rfl]
  have hstar_top : coeff hbarStar k = c₀ := by
    dsimp only [hbarStar]; rw [coeff_hbarStar_eq]; split_ifs with h <;> [simp [c₀]; omega]
  have hstar_deg_eq : hbarStar.natDegree = k :=
    le_antisymm hstar_deg (le_natDegree_of_ne_zero (hstar_top ▸ hc₀_ne))
  have hstar_lc : hbarStar.leadingCoeff = c₀ := by rw [leadingCoeff_def, hstar_deg_eq, hstar_top]
  set gPerp : SkewPoly F θ := OreExtension.C c₀⁻¹ * hbarStar
  have hCc₀_ne : (OreExtension.C c₀⁻¹ : SkewPoly F θ) ≠ 0 :=
    fun h0 ↦ inv_ne_zero hc₀_ne (by simpa using congrArg (fun x ↦ coeff x 0) h0)
  have hstar_ne : hbarStar ≠ 0 := leadingCoeff_eq_zero.not.mp (hstar_lc ▸ hc₀_ne)
  have hgPerp_monic : gPerp.Monic := by
    rw [monic_iff, leadingCoeff_mul (ringEquivToIntAlgHom θ).toRingHom.injective, leadingCoeff_C,
      natDegree_C, Function.iterate_zero_apply, hstar_lc, inv_mul_cancel₀ hc₀_ne]
  have hgPerp_deg : gPerp.natDegree = k := by
    rw [natDegree_mul (ringEquivToIntAlgHom θ).toRingHom.injective hCc₀_ne hstar_ne, natDegree_C,
      zero_add, hstar_deg_eq]
  obtain ⟨hCPerp_skew, hCPerp_ne, hgenPerp_deg⟩ := dual_code_perp_facts hC_top hC hk
  let vStar : Fin n → F := fun j ↦ hbarStar.coeff j.1
  have hvStar_poly : (∑ j : Fin n, monomial (σ := ringEquivToIntAlgHom θ) (δ := 0) (j : ℕ)
      (vStar j)) = hbarStar :=
    sum_monomial_coeff_fin θ n (Or.inr (hstar_deg_eq ▸ hk_lt))
  have hvStar_mem : vStar ∈ Submodule.euclideanDual C := by
    have hgenMat := isGeneratorMatrix_skewGenMatrix hC
    rw [LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_eq_span_rows] at hgenMat
    rw [← hgenMat, Submodule.mem_euclideanDual_span]
    rintro _ ⟨r, rfl⟩
    have hr_lt : r.1 < k := by have hr2 := r.2; change r.1 < n - g.natDegree at hr2; omega
    let r' : Fin k := ⟨r.1, hr_lt⟩
    have hr'_eq : r'.1 = r.1 := rfl
    rw [dotProduct]
    have hsum_eq :
        (∑ j : Fin n, (skewGenMatrix n θ g).row r j * vStar j) =
          (θ^[r'.1]) (coeff (g * hbar) (k - r'.1)) := by
      have hterm : ∀ j : Fin n,
          (skewGenMatrix n θ g).row r j * vStar j =
            if j.1 ∈ Finset.Ico r'.1 (k + 1) then
              (θ^[r'.1]) (g.coeff (j.1 - r'.1) * (θ^[j.1 - r'.1]) (hbar.coeff (k - j.1)))
            else 0 := by
        intro j
        have hj_lt : j.1 < n := j.2
        have hvj : vStar j = if j.1 ≤ k then (θ^[j.1]) (hbar.coeff (k - j.1)) else 0 :=
          coeff_hbarStar_eq θ k hbar j.1
        simp only [Matrix.row_apply, skewGenMatrix_apply, hvj, Finset.mem_Ico]
        split_ifs with h1 h2 h3
        · have hj_add : r'.1 + (j.1 - r'.1) = j.1 := Nat.add_sub_cancel' h1.1
          rw [← ringEquiv_pow_apply θ r'.1, ← ringEquiv_pow_apply θ j.1]
          nth_rw 2 [← hj_add]; rw [pow_add]
          change (θ ^ r'.1) (g.coeff (j.1 - r'.1)) *
              (θ ^ r'.1) ((θ ^ (j.1 - r'.1)) (hbar.coeff (k - j.1))) = _
          rw [← map_mul (θ ^ r'.1), ringEquiv_pow_apply, ringEquiv_pow_apply]
        · omega
        · omega
        · simp
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < j.1 - r'.1)]; simp
        · simp
        · omega
        · simp
      simp_rw [hterm, ← Finset.sum_filter]
      have hbij :
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ∈ Finset.Ico r'.1 (k + 1)),
            (θ^[r'.1]) (g.coeff (j.1 - r'.1) * (θ^[j.1 - r'.1]) (hbar.coeff (k - j.1)))) =
          ∑ ab ∈ Finset.antidiagonal (k - r'.1),
            (θ^[r'.1]) (g.coeff ab.1 * (θ^[ab.1]) (hbar.coeff ab.2)) := by
        refine Finset.sum_nbij'
          (fun j ↦ (j.1 - r'.1, k - j.1))
          (fun ab ↦ if h : r'.1 + ab.1 < n then ⟨r'.1 + ab.1, h⟩ else ⟨0, NeZero.pos n⟩)
          (fun j hj ↦ by
            have hj' := (Finset.mem_filter.mp hj).2
            rw [Finset.mem_Ico] at hj'; rw [Finset.mem_antidiagonal]; omega)
          (fun ab hab ↦ by
            rw [Finset.mem_antidiagonal] at hab
            have hlt : r'.1 + ab.1 < n := by omega
            have hlt' : r'.1 + ab.1 < k + 1 := by omega
            rw [dite_eq_left_of_eq_true (eq_true hlt), Finset.mem_filter, Finset.mem_Ico]
            exact ⟨Finset.mem_univ _, Nat.le_add_right r'.1 ab.1, hlt'⟩)
          (fun j hj ↦ by
            have hj' := (Finset.mem_filter.mp hj).2
            rw [Finset.mem_Ico] at hj'
            have hlt : r'.1 + (j.1 - r'.1) < n := by omega
            rw [dite_eq_left_of_eq_true (eq_true hlt)]
            ext; exact Nat.add_sub_cancel' hj'.1)
          (fun ab hab ↦ by
            rw [Finset.mem_antidiagonal] at hab
            have hlt : r'.1 + ab.1 < n := by omega
            rw [dite_eq_left_of_eq_true (eq_true hlt)]
            ext <;> dsimp <;> omega)
          (fun _ _ ↦ rfl)
      have hsum_pow :
          (∑ ab ∈ Finset.antidiagonal (k - r'.1),
            (θ^[r'.1]) (g.coeff ab.1 * (θ^[ab.1]) (hbar.coeff ab.2))) =
          (θ ^ r'.1) (coeff (g * hbar) (k - r'.1)) := by
        rw [coeff_mul_zero_derivation, map_sum (θ ^ r'.1)]
        refine Finset.sum_congr rfl fun ab _ ↦ ?_
        rw [ringEquiv_pow_apply]; rfl
      rw [hbij, hsum_pow, ringEquiv_pow_apply]
    rw [hsum_eq, ← hghbar, coeff_sub, X_pow_eq_monomial, coeff_monomial, coeff_C]
    have hkr_pos : 0 < k - r'.1 := Nat.sub_pos_of_lt r'.2
    have hn_ne : n ≠ k - r'.1 := by omega
    simp [hkr_pos.ne', hn_ne]
  have hgPerp_mem :
      (Submodule.Quotient.mk gPerp : SkewQuot F θ n ((lam⁻¹ : Fˣ) : F)) ∈
        (Submodule.euclideanDual C).map
          (fieldSkewQuotEquiv F θ n ((lam⁻¹ : Fˣ) : F)).toLinearMap := by
    have hstar_mem :
        (Submodule.Quotient.mk hbarStar : SkewQuot F θ n ((lam⁻¹ : Fˣ) : F)) ∈
          (Submodule.euclideanDual C).map
            (fieldSkewQuotEquiv F θ n ((lam⁻¹ : Fˣ) : F)).toLinearMap := by
      rw [← hvStar_poly, ← fieldSkewQuotEquiv_apply]; exact ⟨vStar, hvStar_mem, rfl⟩
    change Submodule.Quotient.mk (OreExtension.C c₀⁻¹ * hbarStar) ∈ _
    rw [← smul_eq_C_mul, Submodule.Quotient.mk_smul]
    exact ((Submodule.euclideanDual C).map _).smul_mem c₀⁻¹ hstar_mem
  rw [genSkewPoly_of_ne_bot hCPerp_ne hCPerp_skew]
  refine ((existsUnique_monic_generator_skewPoly hCPerp_ne hCPerp_skew).unique
    (existsUnique_monic_generator_skewPoly hCPerp_ne hCPerp_skew).choose_spec.1
    ⟨hgPerp_monic, hgPerp_mem, fun f hf_ne hf_mem ↦ ?_⟩)
  have hle := (existsUnique_monic_generator_skewPoly hCPerp_ne hCPerp_skew).choose_spec.1.2.2
    f hf_ne hf_mem
  rw [← genSkewPoly_of_ne_bot hCPerp_ne hCPerp_skew, hgenPerp_deg, ← hgPerp_deg] at hle
  exact hle

/-- The skew reciprocal polynomial `∑_{u=0}^d θ^{-(d-u)}(g_{d-u}) x^u` of degree `d`. -/
noncomputable def skewReciprocalPoly {F : Type*} [Ring F] (θ : F ≃+* F) (d : ℕ)
    (g : SkewPoly F θ) : SkewPoly F θ :=
  ∑ u ∈ Finset.range (d + 1), monomial u ((θ.symm^[d - u]) (g.coeff (d - u)))

/-- Defining equation for `skewReciprocalPoly`. -/
theorem skewReciprocalPoly_def {F : Type*} [Ring F] (θ : F ≃+* F) (d : ℕ)
    (g : SkewPoly F θ) :
    skewReciprocalPoly θ d g =
      ∑ u ∈ Finset.range (d + 1), monomial u ((θ.symm^[d - u]) (g.coeff (d - u))) := rfl

/-- Coefficient evaluation of `skewReciprocalPoly`. -/
@[simp, grind =]
theorem coeff_skewReciprocalPoly {F : Type*} [Ring F] (θ : F ≃+* F) (d : ℕ)
    (g : SkewPoly F θ) (u : ℕ) :
    coeff (skewReciprocalPoly θ d g) u =
      if u ≤ d then (θ.symm^[d - u]) (g.coeff (d - u)) else 0 := by
  rw [skewReciprocalPoly_def, finsetSum_coeff]
  split_ifs with hu
  · rw [Finset.sum_eq_single u
      (fun j _ hju ↦ by rw [coeff_monomial]; split_ifs with h <;> [exact absurd h hju; rfl])
      (fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hu)) hmem)]; simp
  · exact Finset.sum_eq_zero fun j hj ↦ by
      rw [coeff_monomial]; have hj' := Finset.mem_range.mp hj
      split_ifs with h <;> [omega; rfl]

/-- Degree bound for `skewReciprocalPoly`. -/
theorem natDegree_skewReciprocalPoly_le {F : Type*} [Ring F] (θ : F ≃+* F) (d : ℕ)
    (g : SkewPoly F θ) : (skewReciprocalPoly θ d g).natDegree ≤ d := by
  refine natDegree_le_iff.mpr fun m hm ↦ ?_
  rw [coeff_skewReciprocalPoly]; split_ifs with h <;> [omega; rfl]

private theorem iterate_ringEquiv_sum {R : Type*} [Ring R] (θ : R ≃+* R) (k : ℕ)
    {ι : Type*} (s : Finset ι) (f : ι → R) :
    (θ^[k]) (∑ i ∈ s, f i) = ∑ i ∈ s, (θ^[k]) (f i) := by
  rw [← ringEquiv_pow_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ ringEquiv_pow_apply θ k (f i)

private theorem iterate_ringEquiv_mul {R : Type*} [Ring R] (θ : R ≃+* R) (k : ℕ) (a b : R) :
    (θ^[k]) (a * b) = (θ^[k]) a * (θ^[k]) b := by
  rw [← ringEquiv_pow_apply, ← ringEquiv_pow_apply, ← ringEquiv_pow_apply, map_mul]

private theorem iterate_ringEquiv_sub {R : Type*} [Ring R] (θ : R ≃+* R) (k : ℕ) (a b : R) :
    (θ^[k]) (a - b) = (θ^[k]) a - (θ^[k]) b := by
  rw [← ringEquiv_pow_apply, ← ringEquiv_pow_apply, ← ringEquiv_pow_apply, map_sub]

private theorem iterate_apply_symm_apply {R : Type*} [Ring R] (θ : R ≃+* R) (k : ℕ) (x : R) :
    (θ^[k]) ((θ.symm^[k]) x) = x := by
  have h := iterate_theta_add_symm θ 0 k x
  rwa [zero_add, Function.iterate_zero_apply] at h

private theorem iterate_symm_apply_apply {R : Type*} [Ring R] (θ : R ≃+* R) (k : ℕ) (x : R) :
    (θ.symm^[k]) ((θ^[k]) x) = x := by
  have h := iterate_theta_add_symm θ.symm 0 k x
  rwa [zero_add, Function.iterate_zero_apply] at h

/-- If `k ≤ n`, `g.natDegree ≤ n - k`, `hbar.natDegree ≤ k`, and
`X ^ n - C ((θ.symm^[k]) lam) = g * hbar`, then
`1 - C lam * X ^ n = hbarStar * skewReciprocalPoly θ (n - k) g`. -/
theorem one_sub_mul_X_pow_eq_hbarStar_mul_tildeG {F : Type*} [Field F] (θ : F ≃+* F) (lam : F)
    {n k : ℕ} (hk : k ≤ n) {g hbar : SkewPoly F θ} (hg_deg : g.natDegree ≤ n - k)
    (hhbar_deg : hbar.natDegree ≤ k)
    (hfac : (X : SkewPoly F θ) ^ n - OreExtension.C ((θ.symm^[k]) lam) = g * hbar) :
    let hbarStar : SkewPoly F θ :=
      ∑ j ∈ Finset.range (k + 1),
        OreExtension.monomial j ((θ^[j]) (hbar.coeff (k - j)))
    1 - OreExtension.C lam * (X : SkewPoly F θ) ^ n =
      hbarStar * skewReciprocalPoly θ (n - k) g := by
  dsimp only
  set hbarStar : SkewPoly F θ :=
    ∑ j ∈ Finset.range (k + 1), monomial j ((θ^[j]) (hbar.coeff (k - j)))
  ext m
  rw [coeff_mul_zero_derivation]
  have hmain_sum :
      (∑ x ∈ Finset.antidiagonal m,
        coeff hbarStar x.1 * (ringEquivToIntAlgHom θ)^[x.1]
          (coeff (skewReciprocalPoly θ (n - k) g) x.2)) =
      ∑ ru ∈ Finset.antidiagonal m,
        coeff hbarStar ru.1 * (θ^[ru.1]) (coeff (skewReciprocalPoly θ (n - k) g) ru.2) := by
    refine Finset.sum_congr rfl fun ru _ ↦ ?_
    rw [ringEquivToIntAlgHom_iterate_apply]
  rw [hmain_sum]
  by_cases hm : m ≤ n
  · set t : ℕ := n - m
    have hcoeff_t :
        (∑ ru ∈ Finset.antidiagonal m,
          coeff hbarStar ru.1 * (θ^[ru.1]) (coeff (skewReciprocalPoly θ (n - k) g) ru.2)) =
        (θ.symm^[t]) ((θ^[k]) (coeff (g * hbar) t)) := by
      rw [coeff_mul_zero_derivation, iterate_ringEquiv_sum, iterate_ringEquiv_sum]
      have hterm_lhs : ∀ ru ∈ Finset.antidiagonal m,
          coeff hbarStar ru.1 * (θ^[ru.1]) (coeff (skewReciprocalPoly θ (n - k) g) ru.2) =
            if ru.1 ≤ k ∧ ru.2 ≤ n - k then
              (θ.symm^[t]) ((θ^[k])
                (g.coeff (n - k - ru.2) * (θ^[n - k - ru.2]) (hbar.coeff (k - ru.1))))
            else 0 := by
        rintro ⟨r, u⟩ hru; rw [Finset.mem_antidiagonal] at hru
        dsimp only [hbarStar]; rw [coeff_hbarStar_eq, coeff_skewReciprocalPoly]
        split_ifs with hr hu hcond
        · set a := n - k - u; set b := k - r
          have hcomm : g.coeff a * (θ^[a]) (hbar.coeff b) =
              (θ^[a]) (hbar.coeff b * (θ.symm^[a]) (g.coeff a)) := by
            rw [iterate_ringEquiv_mul, iterate_apply_symm_apply, mul_comm]
          have hiter :
              (θ.symm^[t]) ((θ^[k]) ((θ^[a]) (hbar.coeff b * (θ.symm^[a]) (g.coeff a)))) =
                (θ^[r]) (hbar.coeff b * (θ.symm^[a]) (g.coeff a)) := by
            set z := hbar.coeff b * (θ.symm^[a]) (g.coeff a)
            rw [← Function.iterate_add_apply θ k a, show k + a = (b + a) + r by omega,
              Function.iterate_add_apply θ (b + a) r, show t = b + a by omega,
              iterate_symm_apply_apply θ (b + a)]
          rw [hcomm, hiter, iterate_ringEquiv_mul]
        · exact absurd ⟨hr, hu⟩ hcond
        · exact absurd ‹r ≤ k ∧ u ≤ n - k›.2 hu
        · rw [iterate_map_zero, mul_zero]
        · exact absurd ‹r ≤ k ∧ u ≤ n - k›.1 hr
        · rw [zero_mul]
        · exact absurd ‹r ≤ k ∧ u ≤ n - k›.1 hr
        · rw [zero_mul]
      have hterm_rhs : ∀ ab ∈ Finset.antidiagonal t,
          (θ.symm^[t]) ((θ^[k]) (coeff g ab.1 *
            (ringEquivToIntAlgHom θ)^[ab.1] (coeff hbar ab.2))) =
            if ab.1 ≤ n - k ∧ ab.2 ≤ k then
              (θ.symm^[t]) ((θ^[k]) (g.coeff ab.1 * (θ^[ab.1]) (hbar.coeff ab.2)))
            else 0 := by
        rintro ⟨a, b⟩ hab
        rw [ringEquivToIntAlgHom_iterate_apply]
        split_ifs with hcond
        · rfl
        · have hzero : coeff g a * (θ^[a]) (coeff hbar b) = 0 := by
            by_cases ha : a ≤ n - k
            · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hhbar_deg (by omega)),
                iterate_map_zero, mul_zero]
            · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg_deg (by omega)), zero_mul]
          rw [hzero, iterate_map_zero, iterate_map_zero]
      rw [Finset.sum_congr rfl hterm_lhs, Finset.sum_congr rfl hterm_rhs,
        ← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_nbij'
        (fun ru ↦ (n - k - ru.2, k - ru.1)) (fun ab ↦ (k - ab.2, n - k - ab.1))
        (fun ru hru ↦ by
          obtain ⟨hanti, _, _⟩ := Finset.mem_filter.mp hru
          rw [Finset.mem_antidiagonal] at hanti
          rw [Finset.mem_filter, Finset.mem_antidiagonal]
          exact ⟨by omega, Nat.sub_le _ _, Nat.sub_le _ _⟩)
        (fun ab hab ↦ by
          obtain ⟨hanti, _, _⟩ := Finset.mem_filter.mp hab
          rw [Finset.mem_antidiagonal] at hanti
          rw [Finset.mem_filter, Finset.mem_antidiagonal]
          exact ⟨by omega, Nat.sub_le _ _, Nat.sub_le _ _⟩)
        (fun ru hru ↦ by obtain ⟨_, _, _⟩ := Finset.mem_filter.mp hru; ext <;> dsimp <;> omega)
        (fun ab hab ↦ by obtain ⟨_, _, _⟩ := Finset.mem_filter.mp hab; ext <;> dsimp <;> omega)
        (fun _ _ ↦ rfl)
    rw [hcoeff_t, ← hfac, coeff_sub, C_mul_X_pow_eq_monomial, X_pow_eq_monomial,
      coeff_sub, coeff_monomial, coeff_monomial, ← C_one, coeff_C, coeff_C,
      iterate_ringEquiv_sub, iterate_ringEquiv_sub]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hm0 : m = 0 := by omega
      have ht0 : t = 0 := by omega
      simp [hm0, ht0, iterate_map_one, iterate_apply_symm_apply]
    · by_cases hm0 : m = 0
      · have ht : t = n := by omega
        simp [hm0, ht, hn_pos.ne', iterate_map_one, iterate_map_zero]
      · by_cases hmn : m = n
        · have ht : t = 0 := by omega
          simp [hmn, ht, hn_pos.ne', iterate_map_zero, iterate_apply_symm_apply]
        · have ht_lt : t < n := by omega
          have ht_pos : 0 < t := by omega
          simp [hm0, Ne.symm hmn, ht_lt.ne', ht_pos.ne', iterate_map_zero]
  · have hzero_lhs : coeff (1 - OreExtension.C lam * (X : SkewPoly F θ) ^ n) m = 0 := by
      rw [coeff_sub, C_mul_X_pow_eq_monomial, coeff_monomial, ← C_one, coeff_C]
      simp [show m ≠ 0 by omega, show n ≠ m by omega]
    rw [hzero_lhs]
    refine (Finset.sum_eq_zero fun ru hru ↦ ?_).symm; rw [Finset.mem_antidiagonal] at hru
    dsimp only [hbarStar]; rw [coeff_hbarStar_eq, coeff_skewReciprocalPoly]
    split_ifs with h1 h2
    · omega
    · rw [iterate_map_zero, mul_zero]
    · rw [zero_mul]
    · rw [zero_mul]

/-- The literal degree-`k` reciprocal polynomial `skewReciprocalPoly θ k g`. -/
noncomputable def tildeGLiteral {F : Type*} [Ring F] (θ : F ≃+* F) (k : ℕ)
    (g : SkewPoly F θ) : SkewPoly F θ := skewReciprocalPoly θ k g

/-- Over `F_4 = GaloisField 2 2` with `θ : x ↦ x ^ 2` and `α ^ 2 = 1 + α`, the literal degree-`k`
reciprocal polynomial `tildeGLiteral` fails both the reciprocal product identity for
`n = 3, lam = α, g = X ^ 2 + C (α ^ 2) * X + 1, k = 1` and the self-orthogonality equivalence
for `n = 3, lam = 1, g = X ^ 2 + X + 1, k = 1`. -/
theorem erratum_tildeG_counterexample :
    let F := GaloisField 2 2
    let θ : F ≃+* F := frobeniusEquiv F 2
    ∃ (α : F) (hα0 : α ≠ 0),
      let lam1 : Fˣ := Units.mk0 α hα0
      let g1 : SkewPoly F θ := X ^ 2 + OreExtension.C (α ^ 2) * X + 1
      let h1 : SkewPoly F θ := X + OreExtension.C α
      let hbar1 : SkewPoly F θ :=
        OreExtension.C (lam1⁻¹ : F) * h1 * OreExtension.C ((θ.symm^[1]) (lam1 : F))
      let hbarStar1 : SkewPoly F θ :=
        ∑ j ∈ Finset.range 2, monomial j ((θ^[j]) (hbar1.coeff (1 - j)))
      (1 - OreExtension.C (lam1 : F) * (X : SkewPoly F θ) ^ 3 ≠
        hbarStar1 * tildeGLiteral θ 1 g1) ∧
      let g2 : SkewPoly F θ := X ^ 2 + X + 1
      let C2 : LinearCode F (Fin 3) := skewCodeOfGenPoly θ 1 g2
      OreExtension.RightDvd ((X : SkewPoly F θ) ^ 3 - 1) (g2 * tildeGLiteral θ 1 g2) ∧
        (1 : Fˣ)⁻¹ = 1 ∧
        ¬ (C2 ≤ Submodule.euclideanDual C2) := by
  classical
  dsimp only
  obtain ⟨α, _, _, _, _, hα_ne0, _, _, _⟩ := gf4_primitive_data
  refine ⟨α, hα_ne0, ?_⟩
  let F := GaloisField 2 2
  let θ : F ≃+* F := frobeniusEquiv F 2
  let lam1 : Fˣ := Units.mk0 α hα_ne0
  let g1 : SkewPoly F θ := X ^ 2 + OreExtension.C (α ^ 2) * X + 1
  let h1 : SkewPoly F θ := X + OreExtension.C α
  let hbar1 : SkewPoly F θ :=
    OreExtension.C (lam1⁻¹ : F) * h1 * OreExtension.C ((θ.symm^[1]) (lam1 : F))
  let hbarStar1 : SkewPoly F θ :=
    ∑ j ∈ Finset.range 2, monomial j ((θ^[j]) (hbar1.coeff (1 - j)))
  refine ⟨?_, ?_, inv_one, ?_⟩
  · intro heq
    have hdeg_lhs : (1 - OreExtension.C (lam1 : F) * (X : SkewPoly F θ) ^ 3).natDegree = 3 := by
      refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
      · refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
        rw [C_mul_X_pow_eq_monomial]; exact natDegree_monomial_le 3 (lam1 : F)
      · rw [coeff_sub, C_mul_X_pow_eq_monomial, coeff_monomial, ← C_one, coeff_C]
        simp [lam1, hα_ne0]
    have h1_le : hbarStar1.natDegree ≤ 1 := natDegree_le_iff.mpr fun m hm ↦ by
      dsimp only [hbarStar1]; rw [coeff_hbarStar_eq]; split_ifs with h <;> [omega; rfl]
    have h2_le : (tildeGLiteral θ 1 g1).natDegree ≤ 1 := natDegree_skewReciprocalPoly_le θ 1 g1
    have hmul_le : (hbarStar1 * tildeGLiteral θ 1 g1).natDegree ≤
        hbarStar1.natDegree + (tildeGLiteral θ 1 g1).natDegree :=
      natDegree_mul_le hbarStar1 (tildeGLiteral θ 1 g1)
    have hdeg_eq := congrArg OreExtension.natDegree heq
    change (1 - OreExtension.C (lam1 : F) * (X : SkewPoly F θ) ^ 3).natDegree =
      (hbarStar1 * tildeGLiteral θ 1 g1).natDegree at hdeg_eq
    rw [hdeg_lhs] at hdeg_eq
    omega
  · have htilde2 : tildeGLiteral θ 1 ((X : SkewPoly F θ) ^ 2 + X + 1) = X - 1 := by
      have hneg1 : (-1 : F) = 1 := CharTwo.neg_eq 1
      ext m; rw [tildeGLiteral, coeff_skewReciprocalPoly]
      rcases m with _ | _ | m
      · simp [X_pow_eq_monomial, ← C_one, hneg1]
      · simp [X_pow_eq_monomial, ← C_one]
      · simp [← C_one, show ¬ (m + 2 ≤ 1) by omega]
    rw [htilde2]
    refine ⟨1, ?_⟩
    calc ((X : SkewPoly F θ) ^ 2 + X + 1) * (X - 1)
        = X ^ 2 * X - X ^ 2 + X * X - X + X - 1 := by
          simp only [add_mul, mul_sub, one_mul, mul_one]; abel
      _ = 1 * (X ^ 3 - 1) := by rw [one_mul, ← pow_succ, ← pow_two]; abel
  · intro hsub
    let g2 : SkewPoly F θ := X ^ 2 + X + 1
    have hg2_deg : g2.natDegree < 3 := by
      have hX1 : (X : SkewPoly F θ).natDegree ≤ 1 := by simp
      have h1_deg : (1 : SkewPoly F θ).natDegree ≤ 0 := by rw [← C_one]; exact (natDegree_C 1).le
      exact lt_of_le_of_lt ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le (natDegree_X_pow 2).le (le_trans hX1 (by omega)))) (le_trans h1_deg (by omega))))
        (by decide)
    let v : Fin 3 → F := fun i ↦ g2.coeff i.1
    have hv_poly : (∑ i : Fin 3,
        monomial (σ := ringEquivToIntAlgHom θ) (δ := 0) (i : ℕ) (v i)) = g2 :=
      sum_monomial_coeff_fin θ 3 (Or.inr hg2_deg)
    have hv_mem : v ∈ skewCodeOfGenPoly θ 1 g2 := by
      rw [skewCodeOfGenPoly_def, Submodule.mem_comap, Submodule.restrictScalars_mem,
        LinearEquiv.coe_toLinearMap, fieldSkewQuotEquiv_apply, hv_poly, Units.val_one]
      exact Submodule.subset_span (Set.mem_singleton _)
    have hdot := (Submodule.mem_euclideanDual.mp (hsub hv_mem)) v hv_mem
    have hv0 : v 0 = 1 := by simp [v, g2, X_pow_eq_monomial, ← C_one]
    have hv1 : v 1 = 1 := by simp [v, g2, X_pow_eq_monomial, ← C_one]
    have hv2 : v 2 = 1 := by simp [v, g2, X_pow_eq_monomial, ← C_one]
    rw [dotProduct, Fin.sum_univ_three, hv0, hv1, hv2, mul_one,
      CharTwo.add_self_eq_zero, zero_add] at hdot
    exact one_ne_zero hdot

private theorem inv_unit_eq_of_rightDvd_sub {F : Type*} [Field F] {n : ℕ}
    (θ : F ≃+* F) (lam : Fˣ) {d : SkewPoly F θ} (hd_pos : 0 < d.natDegree)
    (hd1 : OreExtension.RightDvd d ((X : SkewPoly F θ) ^ n - OreExtension.C (lam : F)))
    (hd2 : OreExtension.RightDvd d ((X : SkewPoly F θ) ^ n - OreExtension.C ((lam⁻¹ : Fˣ) : F))) :
    lam⁻¹ = lam := by
  obtain ⟨q1, hq1⟩ := hd1; obtain ⟨q2, hq2⟩ := hd2
  have hsub : OreExtension.C (((lam⁻¹ : Fˣ) : F) - (lam : F)) = (q1 - q2) * d := by
    rw [map_sub, sub_mul, ← hq1, ← hq2]; abel
  have hval : ((lam⁻¹ : Fˣ) : F) = (lam : F) := by
    by_contra hne
    have hne0 : ((lam⁻¹ : Fˣ) : F) - (lam : F) ≠ 0 := sub_ne_zero.mpr hne
    have hC_ne : (OreExtension.C (((lam⁻¹ : Fˣ) : F) - (lam : F)) : SkewPoly F θ) ≠ 0 :=
      fun h0 ↦ hne0 (by simpa using congrArg (fun x ↦ coeff x 0) h0)
    have hle := RightDvd.natDegree_le ⟨q1 - q2, hsub⟩ hC_ne
    rw [natDegree_C] at hle; omega
  exact Units.ext hval

/-- For a proper (`C ≠ ⊤`) `θ`-`λ`-cyclic code `C` of length `n` with `g = genSkewPoly θ lam C`
of degree `n - k` and `X ^ n - C (lam : F) = h * g`, we have `Submodule.euclideanDual C ≤ C` if
and only if `X ^ n - C ((θ.symm^[k]) (lam : F))` right-divides `hbarStar * hbar` and `lam⁻¹ = lam`.
-/
theorem euclideanDual_le_iff_of_isSkewConstacyclicCode {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {θ : F ≃+* F} {lam : Fˣ} {C : LinearCode F (Fin n)} (hC_top : C ≠ ⊤)
    (hC : IsSkewConstacyclicCode θ lam C) {k : ℕ}
    (hk : (genSkewPoly θ lam C).natDegree = n - k) {h : SkewPoly F θ}
    (hfac : (X : SkewPoly F θ) ^ n - OreExtension.C (lam : F) =
      h * genSkewPoly θ lam C) :
    let hbar : SkewPoly F θ :=
      OreExtension.C (lam⁻¹ : F) * h *
        OreExtension.C ((θ.symm^[k]) (lam : F))
    let hbarStar : SkewPoly F θ :=
      ∑ j ∈ Finset.range (k + 1),
        OreExtension.monomial j ((θ^[j]) (hbar.coeff (k - j)))
    Submodule.euclideanDual C ≤ C ↔
      OreExtension.RightDvd
        ((X : SkewPoly F θ) ^ n - OreExtension.C ((θ.symm^[k]) (lam : F)))
        (hbarStar * hbar) ∧ lam⁻¹ = lam := by
  classical
  dsimp only
  set g := genSkewPoly θ lam C
  set hbar : SkewPoly F θ :=
    OreExtension.C (lam⁻¹ : F) * h * OreExtension.C ((θ.symm^[k]) (lam : F))
  set hbarStar : SkewPoly F θ :=
    ∑ j ∈ Finset.range (k + 1), monomial j ((θ^[j]) (hbar.coeff (k - j)))
  have hg_monic : g.Monic := monic_genSkewPoly θ lam C
  have hg_pos : 0 < g.natDegree := natDegree_genSkewPoly_pos_of_ne_top hC_top hC
  have hk_lt : k < n := by omega
  have hghbar : (X : SkewPoly F θ) ^ n - OreExtension.C ((θ.symm^[k]) (lam : F)) = g * hbar :=
    dual_skewPoly_factorization θ lam hk_lt.le hg_monic hk hfac
  have hX_ne : (X : SkewPoly F θ) ^ n - OreExtension.C ((θ.symm^[k]) (lam : F)) ≠ 0 :=
    X_pow_sub_C_skew_ne_zero θ n ((θ.symm^[k]) (lam : F))
  have hhbar_ne : hbar ≠ 0 := fun h0 ↦ hX_ne (by rw [hghbar, h0, mul_zero])
  have hdual_gen := dual_genSkewPoly_eq hC_top hC hk hfac
  dsimp only at hdual_gen
  change genSkewPoly θ lam⁻¹ (Submodule.euclideanDual C) =
    OreExtension.C ((θ^[k]) (hbar.coeff 0))⁻¹ * hbarStar at hdual_gen
  set c₀ : F := (θ^[k]) (hbar.coeff 0)
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦
    hbar_coeff_zero_ne_zero θ lam (NeZero.pos n) hghbar
      ((θ.injective.iterate k) (h0.trans (iterate_map_zero θ k).symm))
  obtain ⟨hCPerp_skew, hCPerp_ne, _⟩ := dual_code_perp_facts hC_top hC hk
  constructor
  · intro hsub
    set gPerp := genSkewPoly θ lam⁻¹ (Submodule.euclideanDual C)
    let vPerp : Fin n → F := fun i ↦ gPerp.coeff i.1
    have hvPerp_poly :
        (∑ i : Fin n, monomial (σ := ringEquivToIntAlgHom θ) (δ := 0) (i : ℕ) (vPerp i)) = gPerp :=
      sum_monomial_coeff_fin θ n (Or.inr (natDegree_genSkewPoly_lt_of_ne_bot hCPerp_ne hCPerp_skew))
    have hvPerp_mem_perp : vPerp ∈ Submodule.euclideanDual C := by
      rw [mem_skewCode_iff_rightDvd_genSkewPoly hCPerp_skew, hvPerp_poly]; exact rightDvd_refl _
    obtain ⟨q, hq⟩ : OreExtension.RightDvd g gPerp := by
      rw [← hvPerp_poly, ← mem_skewCode_iff_rightDvd_genSkewPoly hC]; exact hsub hvPerp_mem_perp
    have hlam_eq : lam⁻¹ = lam :=
      inv_unit_eq_of_rightDvd_sub θ lam hg_pos (genSkewPoly_rightDvd hC)
        (OreExtension.RightDvd.trans ⟨q, hq⟩ (genSkewPoly_rightDvd hCPerp_skew))
    have hstar_eq : hbarStar = (OreExtension.C c₀ * q) * g := by
      calc hbarStar = ((OreExtension.C c₀ : SkewPoly F θ) * OreExtension.C c₀⁻¹) * hbarStar := by
            rw [← C_mul, mul_inv_cancel₀ hc₀_ne, C_one, one_mul]
        _ = OreExtension.C c₀ * gPerp := by rw [mul_assoc, ← hdual_gen]
        _ = (OreExtension.C c₀ * q) * g := by rw [hq, mul_assoc]
    refine ⟨⟨OreExtension.C c₀ * q, ?_⟩, hlam_eq⟩
    calc hbarStar * hbar = ((OreExtension.C c₀ * q) * g) * hbar := by rw [← hstar_eq]
      _ = (OreExtension.C c₀ * q) *
            ((X : SkewPoly F θ) ^ n - OreExtension.C ((θ.symm^[k]) (lam : F))) := by
          rw [mul_assoc, ← hghbar]
  · rintro ⟨⟨ell, hell⟩, _⟩
    have hstar_eq : hbarStar = ell * g :=
      mul_right_cancel₀ hhbar_ne (by rw [mul_assoc, ← hghbar]; exact hell)
    intro v hv
    have hv' : v ∈ Submodule.euclideanDual C := hv
    rw [mem_skewCode_iff_rightDvd_genSkewPoly hCPerp_skew] at hv'
    rw [mem_skewCode_iff_rightDvd_genSkewPoly hC]
    have hgPerp_dvd :
        OreExtension.RightDvd g (genSkewPoly θ lam⁻¹ (Submodule.euclideanDual C)) := by
      refine ⟨OreExtension.C c₀⁻¹ * ell, ?_⟩
      change genSkewPoly θ lam⁻¹ (Submodule.euclideanDual C) = _
      rw [hdual_gen, hstar_eq, mul_assoc]
    exact OreExtension.RightDvd.trans hgPerp_dvd hv'

/-- For a nontrivial (`C ≠ ⊥ ∧ C ≠ ⊤`) `θ`-`λ`-cyclic code `C` of length `n` with
`g = genSkewPoly θ lam C` of degree `n - k`, we have `C ≤ Submodule.euclideanDual C` if and only
if `X ^ n - C (lam⁻¹ : F)` right-divides `g * skewReciprocalPoly θ (n - k) g` and `lam⁻¹ = lam`.
-/
theorem le_euclideanDual_iff_of_isSkewConstacyclicCode {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {θ : F ≃+* F} {lam : Fˣ} {C : LinearCode F (Fin n)} (hC_ne : C ≠ ⊥) (hC_top : C ≠ ⊤)
    (hC : IsSkewConstacyclicCode θ lam C) {k : ℕ}
    (hk : (genSkewPoly θ lam C).natDegree = n - k) :
    let g := genSkewPoly θ lam C
    C ≤ Submodule.euclideanDual C ↔
      OreExtension.RightDvd
        ((X : SkewPoly F θ) ^ n - OreExtension.C (lam⁻¹ : F))
        (g * skewReciprocalPoly θ (n - k) g) ∧ lam⁻¹ = lam := by
  classical
  dsimp only
  set g := genSkewPoly θ lam C
  have hg_monic : g.Monic := monic_genSkewPoly θ lam C
  have hg_lt : g.natDegree < n := natDegree_genSkewPoly_lt_of_ne_bot hC_ne hC
  have hg_pos : 0 < g.natDegree := natDegree_genSkewPoly_pos_of_ne_top hC_top hC
  have hk_lt : k < n := by omega
  obtain ⟨h, hh⟩ := genSkewPoly_rightDvd hC
  have hh_ne : h ≠ 0 := fun h0 ↦ X_pow_sub_C_skew_ne_zero θ n (lam : F) (by rw [hh, h0, zero_mul])
  have hh_deg : h.natDegree = k := by
    have hmul := hg_monic.natDegree_mul hh_ne; rw [← hh, natDegree_X_pow_sub_C_skew] at hmul; omega
  set hbar : SkewPoly F θ :=
    OreExtension.C (lam⁻¹ : F) * h * OreExtension.C ((θ.symm^[k]) (lam : F))
  set hbarStar : SkewPoly F θ :=
    ∑ j ∈ Finset.range (k + 1), monomial j ((θ^[j]) (hbar.coeff (k - j)))
  have hghbar : (X : SkewPoly F θ) ^ n - OreExtension.C ((θ.symm^[k]) (lam : F)) = g * hbar :=
    dual_skewPoly_factorization θ lam hk_lt.le hg_monic hk hh
  have hClam_inv_ne : (OreExtension.C (lam⁻¹ : F) : SkewPoly F θ) ≠ 0 :=
    fun h0 ↦ inv_ne_zero lam.ne_zero (by simpa using congrArg (fun x ↦ coeff x 0) h0)
  have hCmu_ne : (OreExtension.C ((θ.symm^[k]) (lam : F)) : SkewPoly F θ) ≠ 0 :=
    fun h0 ↦ lam.ne_zero ((θ.symm.injective.iterate k)
      ((by simpa using congrArg (fun x ↦ coeff x 0) h0 : (θ.symm^[k]) (lam : F) = 0).trans
        (iterate_map_zero θ.symm k).symm))
  have hhbar_deg : hbar.natDegree ≤ k := by
    have hinj := (ringEquivToIntAlgHom θ).toRingHom.injective
    have h1_ne : OreExtension.C (lam⁻¹ : F) * h ≠ 0 :=
      mul_ne_zero_of_injective hinj hClam_inv_ne hh_ne
    rw [natDegree_mul hinj h1_ne hCmu_ne, natDegree_mul hinj hClam_inv_ne hh_ne,
      natDegree_C, natDegree_C, zero_add, add_zero, hh_deg]
  have hrecip :=
    one_sub_mul_X_pow_eq_hbarStar_mul_tildeG θ (lam : F) hk_lt.le hk.le hhbar_deg hghbar
  dsimp only at hrecip
  change 1 - OreExtension.C (lam : F) * (X : SkewPoly F θ) ^ n =
    hbarStar * skewReciprocalPoly θ (n - k) g at hrecip
  set tildeG := skewReciprocalPoly θ (n - k) g
  have hinv_mul : (lam⁻¹ : F) * (lam : F) = 1 := inv_mul_cancel₀ lam.ne_zero
  have hX_inv_fac :
      (X : SkewPoly F θ) ^ n - OreExtension.C (lam⁻¹ : F) =
        (OreExtension.C (-(lam⁻¹ : F)) * hbarStar) * tildeG := by
    have hCneg1 : (OreExtension.C (-1 : F) : SkewPoly F θ) = -1 := by rw [map_neg, C_one]
    rw [mul_assoc, ← hrecip, mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, hinv_mul,
      hCneg1, neg_mul, one_mul, sub_neg_eq_add, add_comm, map_neg, ← sub_eq_add_neg]
  have htilde_ne : tildeG ≠ 0 := fun h0 ↦
    X_pow_sub_C_skew_ne_zero θ n (lam⁻¹ : F) (by rw [hX_inv_fac, h0, mul_zero])
  have hdual_gen := dual_genSkewPoly_eq hC_top hC hk hh
  dsimp only at hdual_gen
  change genSkewPoly θ lam⁻¹ (Submodule.euclideanDual C) =
    OreExtension.C ((θ^[k]) (hbar.coeff 0))⁻¹ * hbarStar at hdual_gen
  set c₀ : F := (θ^[k]) (hbar.coeff 0)
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦
    hbar_coeff_zero_ne_zero θ lam (NeZero.pos n) hghbar
      ((θ.injective.iterate k) (h0.trans (iterate_map_zero θ k).symm))
  set u : SkewPoly F θ := OreExtension.C (-(lam⁻¹ : F) * c₀)
  have hu_inv : (OreExtension.C (-(lam⁻¹ : F) * c₀) : SkewPoly F θ) *
      OreExtension.C (-((lam : F) * c₀⁻¹)) = 1 := by
    rw [← C_mul]
    have h1 : (-(lam⁻¹ : F) * c₀) * (-((lam : F) * c₀⁻¹)) = 1 := by
      calc (-(lam⁻¹ : F) * c₀) * (-((lam : F) * c₀⁻¹))
          = ((lam⁻¹ : F) * (lam : F)) * (c₀ * c₀⁻¹) := by ring
        _ = 1 := by rw [hinv_mul, mul_inv_cancel₀ hc₀_ne, mul_one]
    rw [h1, C_one]
  have hX_inv_gPerp :
      (X : SkewPoly F θ) ^ n - OreExtension.C (lam⁻¹ : F) =
        (u * genSkewPoly θ lam⁻¹ (Submodule.euclideanDual C)) * tildeG := by
    rw [hX_inv_fac]; congr 1
    calc (OreExtension.C (-(lam⁻¹ : F)) : SkewPoly F θ) * hbarStar
        = (OreExtension.C (-(lam⁻¹ : F)) : SkewPoly F θ) *
            (((OreExtension.C c₀ : SkewPoly F θ) * OreExtension.C c₀⁻¹) * hbarStar) := by
          rw [← C_mul, mul_inv_cancel₀ hc₀_ne, C_one, one_mul]
      _ = u * genSkewPoly θ lam⁻¹ (Submodule.euclideanDual C) := by
          simp only [mul_assoc]
          rw [← mul_assoc (OreExtension.C (-(lam⁻¹ : F)) : SkewPoly F θ), ← C_mul, ← hdual_gen]
  have hdvd_iff :
      OreExtension.RightDvd ((X : SkewPoly F θ) ^ n - OreExtension.C (lam⁻¹ : F))
        (g * tildeG) ↔
      OreExtension.RightDvd (genSkewPoly θ lam⁻¹ (Submodule.euclideanDual C)) g := by
    set gPerp := genSkewPoly θ lam⁻¹ (Submodule.euclideanDual C)
    constructor
    · rintro ⟨q, hq⟩
      have hmul : g * tildeG = (q * (u * gPerp)) * tildeG := by
        rw [mul_assoc, ← hX_inv_gPerp]; exact hq
      exact ⟨q * u, by rw [mul_assoc]; exact mul_right_cancel₀ htilde_ne hmul⟩
    · rintro ⟨q, hq⟩
      refine ⟨q * OreExtension.C (-((lam : F) * c₀⁻¹)), ?_⟩
      calc g * tildeG = (q * (1 * gPerp)) * tildeG := by rw [one_mul, hq]
        _ = (q * ((u * OreExtension.C (-((lam : F) * c₀⁻¹))) * gPerp)) * tildeG := by rw [hu_inv]
        _ = q * ((u * OreExtension.C (-((lam : F) * c₀⁻¹))) * (gPerp * tildeG)) := by
          simp only [mul_assoc]
        _ = q * ((OreExtension.C (-((lam : F) * c₀⁻¹)) * u) * (gPerp * tildeG)) := by
          congr 2; rw [← C_mul, ← C_mul, mul_comm]
        _ = (q * OreExtension.C (-((lam : F) * c₀⁻¹))) * ((u * gPerp) * tildeG) := by
          simp only [mul_assoc]
        _ = (q * OreExtension.C (-((lam : F) * c₀⁻¹))) *
              ((X : SkewPoly F θ) ^ n - OreExtension.C (lam⁻¹ : F)) := by
          rw [← hX_inv_gPerp]
  rw [hdvd_iff]
  obtain ⟨hCPerp_skew, _, hgenPerp_deg⟩ := dual_code_perp_facts hC_top hC hk
  have hgPerp_pos : 0 < (genSkewPoly θ lam⁻¹ (Submodule.euclideanDual C)).natDegree := by omega
  let v : Fin n → F := fun i ↦ g.coeff i.1
  have hv_poly :
      (∑ i : Fin n, monomial (σ := ringEquivToIntAlgHom θ) (δ := 0) (i : ℕ) (v i)) = g :=
    sum_monomial_coeff_fin θ n (Or.inr hg_lt)
  have hv_mem_C : v ∈ C := by
    rw [mem_skewCode_iff_rightDvd_genSkewPoly hC, hv_poly]; exact rightDvd_refl _
  constructor
  · intro hsub
    have hv_mem_perp : v ∈ Submodule.euclideanDual C := hsub hv_mem_C
    rw [mem_skewCode_iff_rightDvd_genSkewPoly hCPerp_skew, hv_poly] at hv_mem_perp
    exact ⟨hv_mem_perp, inv_unit_eq_of_rightDvd_sub θ lam hgPerp_pos
      (OreExtension.RightDvd.trans hv_mem_perp (genSkewPoly_rightDvd hC))
      (genSkewPoly_rightDvd hCPerp_skew)⟩
  · rintro ⟨hgPerp_dvd, _⟩ w hw
    have hw' : w ∈ C := hw
    rw [mem_skewCode_iff_rightDvd_genSkewPoly hC] at hw'
    rw [mem_skewCode_iff_rightDvd_genSkewPoly hCPerp_skew]
    exact OreExtension.RightDvd.trans hgPerp_dvd hw'

end DualCodes

end Papers.arxiv_2205_08964
