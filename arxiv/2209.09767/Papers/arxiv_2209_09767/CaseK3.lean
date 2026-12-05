module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Adriaensen, Simeon Ball, "On additive
   MDS codes with linear projections", arXiv:2209.09767, https://arxiv.org/abs/2209.09767, DOI:
   https://doi.org/10.1016/j.ffa.2023.102255. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.DicksonAlgebra
public import Papers.arxiv_2209_09767.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Algebraic Core for `k = 3` Additive MDS Codes with Linear Projections

Formalizes the algebraic core of Section 5.2 of Sam Adriaensen and Simeon Ball,
*"On additive MDS codes with linear projections"* (`arXiv:2209.09767`):

1. **Symmetry, Frobenius shifting, and inversion of `HasPropM` (`LmInverse`)**:
   `HasPropM.symm`, `HasPropM.comp_qFrobPow`, `HasPropM.inv_left`, and `HasPropM.inv_right`.
2. **Equal zero-coefficient counts and existence of a zero coefficient (`LmAtLeastOneZeroCoeff`)**:
   `lmAtLeastOneZeroCoeff_sharp` and `lmAtLeastOneZeroCoeff`.
3. **All-nonzero inverse coefficients for two-term non-semilinear maps (`LmTwoNonZeroCoeff`)**:
   `lmTwoNonZeroCoeff`.
4. **Monomiality consequences for `h = 2` and `h = 3`**:
   `isMonomialEndo_of_card_ne_zero_le_one`, `hasPropM_isMonomial_of_finrank_eq_two`, and
   `hasPropM_isMonomial_of_finrank_eq_three`.

All theorems are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_09767

open scoped Polynomial Matrix

/-! ### 1. Symmetry, Frobenius Shifting, and Inversion of `HasPropM` -/

section PropMAlgebra

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- `HasPropM` is symmetric in `f` and `g`. -/
theorem HasPropM.symm {m : ℕ} {f g : E ≃ₗ[F] E} (h : HasPropM m f g) :
    HasPropM m g f := by
  rw [hasPropM_iff] at h ⊢
  obtain ⟨a, b, c, ha, hb, hc, heq⟩ := h
  refine ⟨fun j ↦ (a j)⁻¹, c, b, inv_injective.comp ha, hc, hb, fun j x ↦ ?_⟩
  rw [Units.val_inv_eq_inv_val, ← heq j x, inv_mul_cancel_left₀ (a j).ne_zero]

/-- Right-composing `f` and `g` with `q`-power Frobenius automorphisms preserves `HasPropM`. -/
theorem HasPropM.comp_qFrobPow [Finite F] [Finite E] {m : ℕ} {f g : E ≃ₗ[F] E}
    (r s : ℕ) (h : HasPropM m f g) :
    HasPropM m ((FiniteField.qFrobPowLinearEquiv F E r).trans f)
      ((FiniteField.qFrobPowLinearEquiv F E s).trans g) := by
  let _ := Fintype.ofFinite F
  rw [hasPropM_iff] at h ⊢
  obtain ⟨a, b, c, ha, hb, hc, heq⟩ := h
  set φr : E ≃ₐ[F] E := AlgEquiv.ofBijective ((FiniteField.frobeniusAlgHom F E) ^ r)
    ⟨RingHom.injective _, Finite.injective_iff_surjective.mp (RingHom.injective _)⟩
  set φs : E ≃ₐ[F] E := AlgEquiv.ofBijective ((FiniteField.frobeniusAlgHom F E) ^ s)
    ⟨RingHom.injective _, Finite.injective_iff_surjective.mp (RingHom.injective _)⟩
  have hφr_eq : ∀ x : E, FiniteField.qFrobPowLinearEquiv F E r x = φr x := fun x ↦ by
    rw [FiniteField.qFrobPowLinearEquiv_apply]
    exact (TauCeti.FiniteField.frobeniusAlgHom_pow_apply F E r x).symm
  have hφs_eq : ∀ x : E, FiniteField.qFrobPowLinearEquiv F E s x = φs x := fun x ↦ by
    rw [FiniteField.qFrobPowLinearEquiv_apply]
    exact (TauCeti.FiniteField.frobeniusAlgHom_pow_apply F E s x).symm
  have hφr_symm : ∀ x : E, (FiniteField.qFrobPowLinearEquiv F E r).symm x = φr.symm x := by
    intro x
    apply (FiniteField.qFrobPowLinearEquiv F E r).injective
    rw [LinearEquiv.apply_symm_apply, hφr_eq, AlgEquiv.apply_symm_apply]
  have hφs_symm : ∀ x : E, (FiniteField.qFrobPowLinearEquiv F E s).symm x = φs.symm x := by
    intro x
    apply (FiniteField.qFrobPowLinearEquiv F E s).injective
    rw [LinearEquiv.apply_symm_apply, hφs_eq, AlgEquiv.apply_symm_apply]
  refine ⟨a, fun j ↦ Units.map φr.symm.toMonoidHom (b j),
    fun j ↦ Units.map φs.symm.toMonoidHom (c j), ha, ?_, ?_, ?_⟩
  · intro i j hij
    apply hb
    ext
    exact φr.symm.injective (congrArg Units.val hij)
  · intro i j hij
    apply hc
    ext
    exact φs.symm.injective (congrArg Units.val hij)
  · intro j x
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, hφr_eq, hφs_eq,
      hφr_symm, hφs_symm, map_mul, AlgEquiv.apply_symm_apply]
    change (a j : E) * f (φr (φr.symm (b j : E)) * f.symm x) =
      g (φs (φs.symm (c j : E)) * g.symm x)
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    exact heq j x

/-- If `(f, g)` satisfies `HasPropM m`, then so does `(f⁻¹, f⁻¹ ∘ g)`. -/
theorem HasPropM.inv_left {m : ℕ} {f g : E ≃ₗ[F] E} (h : HasPropM m f g) :
    HasPropM m f.symm (g.trans f.symm) := by
  rw [hasPropM_iff] at h ⊢
  obtain ⟨a, b, c, ha, hb, hc, heq⟩ := h
  refine ⟨fun j ↦ (b j)⁻¹, fun j ↦ (a j)⁻¹, fun j ↦ (c j)⁻¹,
    inv_injective.comp hb, inv_injective.comp ha, inv_injective.comp hc, fun j x ↦ ?_⟩
  set y : E := g ((c j : E)⁻¹ * g.symm (f x))
  have hy := heq j y
  have hrhs : g ((c j : E) * g.symm y) = f x := by
    simp only [y, LinearEquiv.symm_apply_apply, mul_inv_cancel_left₀ (c j).ne_zero,
      LinearEquiv.apply_symm_apply]
  rw [hrhs] at hy
  have h1 : f ((b j : E) * f.symm y) = (a j : E)⁻¹ * f x := by
    rw [← hy, inv_mul_cancel_left₀ (a j).ne_zero]
  have h2 : (b j : E) * f.symm y = f.symm ((a j : E)⁻¹ * f x) := by
    rw [← h1, LinearEquiv.symm_apply_apply]
  have h3 : (b j : E)⁻¹ * f.symm ((a j : E)⁻¹ * f x) = f.symm y := by
    rw [← h2, inv_mul_cancel_left₀ (b j).ne_zero]
  simpa only [Units.val_inv_eq_inv_val, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    LinearEquiv.symm_trans_apply, y] using h3

/-- If `(f, g)` satisfies `HasPropM m`, then so does `(g⁻¹, g⁻¹ ∘ f)`. -/
theorem HasPropM.inv_right {m : ℕ} {f g : E ≃ₗ[F] E} (h : HasPropM m f g) :
    HasPropM m g.symm (f.trans g.symm) :=
  h.symm.inv_left

end PropMAlgebra

/-! ### 2. Equal Zero-Coefficient Counts and Existence of a Zero Coefficient -/

section AtLeastOneZeroCoeff

private theorem coeff_conj_smul_succ {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {m' : ℕ}
    (hh : Module.finrank F E = m' + 1) (f : E ≃ₗ[F] E) (u : E) (s : Fin m') :
    (FiniteField.qLinearizedFinEquiv F E hh).symm
        (f.toLinearMap.comp (u • f.symm.toLinearMap)) s.succ =
      ((((Matrix.of fun i j : Fin (m' + 1) ↦
            (FiniteField.qLinearizedFinEquiv F E hh).symm f.symm.toLinearMap (j - i) ^
              (Nat.card F ^ (i : ℕ)))ᵀ.submatrix Fin.succ Fin.succ) *
        Matrix.diagonal (fun r : Fin m' ↦
          (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap r.succ)).mulVec
        (fun r : Fin m' ↦ u ^ (Nat.card F ^ (r.1 + 1)) - u)) s := by
  set q := Nat.card F
  set fc := (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap
  set fbar := (FiniteField.qLinearizedFinEquiv F E hh).symm f.symm.toLinearMap
  rw [FiniteField.qLinearizedFinEquiv_symm_comp hh, FiniteField.qLinearizedFinEquiv_symm_smul hh,
    FiniteField.qLinearizedComp_apply]
  have hid : FiniteField.qLinearizedComp q fc fbar s.succ = 0 := by
    have hcomp : FiniteField.qLinearizedComp q fc fbar =
        Pi.single (0 : Fin (m' + 1)) (1 : E) := by
      rw [← FiniteField.qLinearizedFinEquiv_symm_comp hh, f.comp_symm,
        FiniteField.qLinearizedFinEquiv_symm_id hh]
      rfl
    rw [hcomp, Pi.single_eq_of_ne (Fin.succ_ne_zero s)]
  have hrewrite :
      ∑ i : Fin (m' + 1), fc i * (u • fbar) (s.succ - i) ^ (q ^ (i : ℕ)) =
        u * (∑ i : Fin (m' + 1), fc i * fbar (s.succ - i) ^ (q ^ (i : ℕ))) +
          ∑ i : Fin (m' + 1),
            (u ^ (q ^ (i : ℕ)) - u) * (fc i * fbar (s.succ - i) ^ (q ^ (i : ℕ))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    ring
  rw [hrewrite, ← FiniteField.qLinearizedComp_apply q fc fbar s.succ, hid, mul_zero, zero_add,
    Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, pow_one, sub_self, zero_mul, zero_add]
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.of_apply]
  simp only [Fin.val_succ]
  ring

private theorem vecMul_eq_zero_imp {F E : Type*} [Field F] [Fintype F]
    [Field E] {m' m : ℕ}
    (hm : Fintype.card F ^ m' ≤ m)
    {M₁ M₂ : Matrix (Fin m') (Fin m') E}
    {a b c : Fin m → Eˣ} (hc : Function.Injective c)
    (heq : ∀ j : Fin m,
      (a j : E) • M₁.mulVec (fun r : Fin m' ↦ (b j : E) ^ (Nat.card F ^ (r.1 + 1)) - (b j : E)) =
        M₂.mulVec (fun r : Fin m' ↦ (c j : E) ^ (Nat.card F ^ (r.1 + 1)) - (c j : E)))
    {u : Fin m' → E} (hu : u ᵥ* M₁ = 0) :
    u ᵥ* M₂ = 0 := by
  classical
  set q := Nat.card F
  have hq_eq : q = Fintype.card F := Nat.card_eq_fintype_card
  have hq2 : 2 ≤ q := hq_eq ▸ Fintype.one_lt_card
  set v : Fin m' → E := u ᵥ* M₂
  have hv_dot : ∀ j : Fin m,
      v ⬝ᵥ (fun r : Fin m' ↦ (c j : E) ^ (q ^ (r.1 + 1)) - (c j : E)) = 0 := fun j ↦ by
    calc
      v ⬝ᵥ (fun r : Fin m' ↦ (c j : E) ^ (q ^ (r.1 + 1)) - (c j : E))
          = u ⬝ᵥ M₂.mulVec (fun r : Fin m' ↦ (c j : E) ^ (q ^ (r.1 + 1)) - (c j : E)) :=
            (Matrix.dotProduct_mulVec u M₂ _).symm
      _ = u ⬝ᵥ ((a j : E) •
            M₁.mulVec (fun r : Fin m' ↦ (b j : E) ^ (q ^ (r.1 + 1)) - (b j : E))) := by
            rw [heq j]
      _ = (a j : E) * (u ⬝ᵥ
            M₁.mulVec (fun r : Fin m' ↦ (b j : E) ^ (q ^ (r.1 + 1)) - (b j : E))) := by
            rw [dotProduct_smul, smul_eq_mul]
      _ = (a j : E) * ((u ᵥ* M₁) ⬝ᵥ
            (fun r : Fin m' ↦ (b j : E) ^ (q ^ (r.1 + 1)) - (b j : E))) := by
            rw [Matrix.dotProduct_mulVec]
      _ = 0 := by rw [hu, zero_dotProduct, mul_zero]
  set P : E[X] :=
    ∑ r : Fin m', Polynomial.C (v r) * (Polynomial.X ^ (q ^ (r.1 + 1)) - Polynomial.X)
  have hP_eval : ∀ x : E, P.eval x = ∑ r : Fin m', v r * (x ^ (q ^ (r.1 + 1)) - x) := fun x ↦ by
    change Polynomial.evalRingHom x P = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp
  have hP_eval0 : P.eval 0 = 0 := by
    rw [hP_eval 0]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hpos : q ^ (r.1 + 1) ≠ 0 := pow_ne_zero _ (by omega)
    simp [zero_pow hpos]
  have hP_evalc : ∀ j : Fin m, P.eval (c j : E) = 0 := fun j ↦ by
    rw [hP_eval (c j : E)]
    exact hv_dot j
  have hP_deg : P.natDegree ≤ q ^ m' := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun r _ ↦ ?_⟩
    simp only [Function.comp_apply]
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_X, max_le_iff]
    constructor
    · exact Nat.pow_le_pow_right (by omega) (by omega)
    · exact Nat.one_le_pow _ _ (by omega)
  have hP_zero : P = 0 := by
    by_contra hPne
    set S : Finset E := insert 0 (Finset.univ.image fun j : Fin m ↦ (c j : E))
    have hS_sub : ∀ x ∈ S, x ∈ P.roots.toFinset := fun x hx ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hP_eval0
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx'
        exact hP_evalc j
    have hcard_le : S.card ≤ P.natDegree := by
      calc
        S.card ≤ P.roots.toFinset.card := Finset.card_le_card hS_sub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
    have h0_notMem : (0 : E) ∉ Finset.univ.image (fun j : Fin m ↦ (c j : E)) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun j ↦ (c j).ne_zero
    have hS_card : S.card = m + 1 := by
      rw [Finset.card_insert_of_notMem h0_notMem,
        Finset.card_image_of_injective _ (fun _ _ h ↦ hc (Units.ext h)), Finset.card_fin]
    rw [hq_eq] at hP_deg
    omega
  ext r
  have hcoeff : P.coeff (q ^ (r.1 + 1)) = 0 := by rw [hP_zero, Polynomial.coeff_zero]
  have hP_coeff : P.coeff (q ^ (r.1 + 1)) =
      ∑ x : Fin m', v x * ((if q ^ (r.1 + 1) = q ^ (x.1 + 1) then (1 : E) else 0) -
        if 1 = q ^ (r.1 + 1) then 1 else 0) := by
    change Polynomial.lcoeff E (q ^ (r.1 + 1)) P = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, Polynomial.coeff_X]
  rw [hP_coeff] at hcoeff
  have hq_ne1 : 1 ≠ q ^ (r.1 + 1) := by
    have : 2 ≤ q ^ (r.1 + 1) := le_trans hq2 (Nat.le_self_pow (by omega) q)
    omega
  have hsum :
      (∑ x : Fin m', v x * ((if q ^ (r.1 + 1) = q ^ (x.1 + 1) then (1 : E) else 0) -
        if 1 = q ^ (r.1 + 1) then 1 else 0)) = v r := by
    rw [Finset.sum_eq_single r]
    · simp [hq_ne1]
    · intro x _ hxr
      have hne : q ^ (r.1 + 1) ≠ q ^ (x.1 + 1) := by
        intro heq
        have hinj := Nat.pow_right_injective hq2 heq
        exact hxr (Fin.ext (by omega))
      simp [hne, hq_ne1]
    · intro hr
      exact False.elim (hr (Finset.mem_univ r))
  rw [hsum] at hcoeff
  exact hcoeff

private theorem finrank_ker_mulVecLin_diagonal {E : Type*} [Field E] [DecidableEq E]
    {m' : ℕ} (d : Fin m' → E) :
    Module.finrank E (LinearMap.ker (Matrix.mulVecLin (Matrix.diagonal d))) =
      (Finset.univ.filter fun r : Fin m' ↦ d r = 0).card := by
  let e : LinearMap.ker (Matrix.mulVecLin (Matrix.diagonal d)) ≃ₗ[E]
      ({r : Fin m' // d r = 0} → E) :=
    { toFun := fun u r ↦ u.1 r.1
      invFun := fun w ↦
        ⟨fun r ↦ if hr : d r = 0 then w ⟨r, hr⟩ else 0, by
          rw [LinearMap.mem_ker]
          ext r
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Pi.zero_apply]
          by_cases hr : d r = 0 <;> simp [hr]⟩
      left_inv := fun u ↦ by
        ext r
        have hu : ∀ i, d i * u.1 i = 0 := fun i ↦ by
          have := congrFun (LinearMap.mem_ker.mp u.2) i
          rw [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Pi.zero_apply] at this
          exact this
        by_cases hr : d r = 0
        · simp [hr]
        · simp only [hr, dite_false]
          exact ((mul_eq_zero.mp (hu r)).resolve_left hr).symm
      right_inv := fun w ↦ by
        ext r
        simp [r.2]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_subtype]

private theorem finrank_ker_mulVecLin_mul_of_det_ne_zero {E : Type*} [Field E] {m' : ℕ}
    (D M : Matrix (Fin m') (Fin m') E) (hM : M.det ≠ 0) :
    Module.finrank E (LinearMap.ker (Matrix.mulVecLin (D * M))) =
      Module.finrank E (LinearMap.ker (Matrix.mulVecLin D)) := by
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  let eM : (Fin m' → E) ≃ₗ[E] (Fin m' → E) :=
    { toFun := M.mulVec
      invFun := M⁻¹.mulVec
      left_inv := fun v ↦ by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
      map_add' := fun u v ↦ Matrix.mulVec_add M u v
      map_smul' := fun c v ↦ Matrix.mulVec_smul M c v }
  let e : LinearMap.ker (Matrix.mulVecLin (D * M)) ≃ₗ[E]
      LinearMap.ker (Matrix.mulVecLin D) :=
    { toFun := fun u ↦ ⟨eM u.1, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        have hu := LinearMap.mem_ker.mp u.2
        rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec] at hu
        exact hu⟩
      invFun := fun v ↦ ⟨eM.symm v.1, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
        change D.mulVec (eM (eM.symm v.1)) = 0
        rw [eM.apply_symm_apply]
        exact LinearMap.mem_ker.mp v.2⟩
      left_inv := fun u ↦ Subtype.ext (eM.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (eM.apply_symm_apply v.1)
      map_add' := fun u v ↦ Subtype.ext (eM.map_add u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (eM.map_smul c u.1) }
  exact e.finrank_eq

private def frobeniusShiftMatrix (E : Type*) [Ring E] (m' : ℕ) :
    Matrix (Fin m') (Fin m') E :=
  Matrix.of fun r s ↦ (if s.1 = 0 then (-1 : E) else 0) + (if s.1 = r.1 + 1 then 1 else 0)

private theorem frobeniusShiftMatrix_mulVec_apply {E : Type*} [Ring E] {m' : ℕ}
    (hm' : 0 < m') (v : Fin m' → E) (r : Fin m') :
    (frobeniusShiftMatrix E m').mulVec v r =
      -v ⟨0, hm'⟩ + if h : r.1 + 1 < m' then v ⟨r.1 + 1, h⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  simp only [frobeniusShiftMatrix, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single ⟨0, hm'⟩]
    · simp
    · intro s _ hs
      have hs0 : s.1 ≠ 0 := fun h0 ↦ hs (Fin.ext h0)
      simp [hs0]
    · intro h0
      exact False.elim (h0 (Finset.mem_univ _))
  · by_cases h : r.1 + 1 < m'
    · simp only [h, dite_true]
      rw [Finset.sum_eq_single ⟨r.1 + 1, h⟩]
      · simp
      · intro s _ hs
        have hsr : s.1 ≠ r.1 + 1 := fun h1 ↦ hs (Fin.ext h1)
        simp [hsr]
      · intro h1
        exact False.elim (h1 (Finset.mem_univ _))
    · simp only [h, dite_false]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hsr : s.1 ≠ r.1 + 1 := by omega
      simp [hsr]

private theorem det_frobeniusShiftMatrix_ne_zero {E : Type*} [Field E] {m' : ℕ} (hm' : 0 < m') :
    (frobeniusShiftMatrix E m').det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv0 : v ⟨0, hm'⟩ = 0 := by
    have hlast := congrFun hv_zero ⟨m' - 1, by omega⟩
    rw [frobeniusShiftMatrix_mulVec_apply hm' v ⟨m' - 1, by omega⟩] at hlast
    have hnot : ¬ (m' - 1 + 1 < m') := by omega
    simp only [hnot, dite_false, add_zero] at hlast
    exact neg_eq_zero.mp hlast
  apply hv_ne
  ext s
  by_cases hs : s.1 = 0
  · have : s = ⟨0, hm'⟩ := Fin.ext hs
    rw [this, hv0, Pi.zero_apply]
  · have hr := congrFun hv_zero ⟨s.1 - 1, by omega⟩
    rw [frobeniusShiftMatrix_mulVec_apply hm' v ⟨s.1 - 1, by omega⟩] at hr
    have hlt : s.1 - 1 + 1 < m' := by omega
    simp only [hlt, dite_true, hv0, neg_zero, zero_add] at hr
    have hseq : (⟨s.1 - 1 + 1, hlt⟩ : Fin m') = s := Fin.ext (by dsimp; omega)
    rw [hseq] at hr
    exact hr

private theorem frobenius_sub_eq_frobeniusShiftMatrix_mulVec {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {m' : ℕ} (hm' : 0 < m')
    (hh : Module.finrank F E = m' + 1) (x : E) :
    (fun r : Fin m' ↦ (x ^ (Nat.card F ^ (r.1 + 1)) - x) ^ Nat.card F) =
      (frobeniusShiftMatrix E m').mulVec (fun r : Fin m' ↦ x ^ (Nat.card F ^ (r.1 + 1)) - x) := by
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite E
  set q := Nat.card F
  ext r
  rw [frobeniusShiftMatrix_mulVec_apply hm']
  have hlhs : (x ^ (q ^ (r.1 + 1)) - x) ^ q = x ^ (q ^ (r.1 + 2)) - x ^ q := by
    rw [TauCeti.FiniteField.sub_pow_natCard F E, ← pow_mul, ← pow_succ]
  rw [hlhs]
  by_cases h : r.1 + 1 < m'
  · simp only [h, dite_true, Nat.zero_add, pow_one]
    ring
  · simp only [h, dite_false, add_zero]
    have hr : r.1 + 2 = m' + 1 := by omega
    have hcard : Fintype.card E = q ^ (m' + 1) := by
      rw [Module.card_eq_pow_finrank (K := F) (V := E), hh, ← Nat.card_eq_fintype_card]
    have hpow : x ^ (q ^ (r.1 + 2)) = x := by
      rw [hr, ← hcard]
      exact FiniteField.pow_card x
    rw [hpow]
    simp only [Nat.zero_add, pow_one]
    ring

private theorem natDegree_det_sub_pow_smul_le {E : Type*} [CommRing E] {m' d : ℕ}
    (A₁ A₂ : Matrix (Fin m') (Fin m') E) :
    (A₁.map (Polynomial.C : E →+* E[X]) -
      (Polynomial.X : E[X]) ^ d • A₂.map (Polynomial.C : E →+* E[X])).det.natDegree ≤ m' * d := by
  set M : Matrix (Fin m') (Fin m') E[X] :=
    A₁.map (Polynomial.C : E →+* E[X]) -
      (Polynomial.X : E[X]) ^ d • A₂.map (Polynomial.C : E →+* E[X])
  have hentry : ∀ r s : Fin m', (M r s).natDegree ≤ d := fun r s ↦ by
    simp only [M, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp only [Polynomial.natDegree_C, max_le_iff, Nat.zero_le, true_and]
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, add_zero]
    exact Polynomial.natDegree_X_pow_le d
  rw [Matrix.det_apply]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ ↦ ?_⟩
  simp only [Function.comp_apply]
  refine le_trans (Polynomial.natDegree_smul_le _ _) ?_
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  calc
    ∑ i : Fin m', (M (σ i) i).natDegree ≤ ∑ _i : Fin m', d :=
      Finset.sum_le_sum fun i _ ↦ hentry (σ i) i
    _ = m' * d := by simp

private theorem lmAtLeastOneZeroCoeff_of_coeff_zero_ne_zero {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [DecidableEq E] [Algebra F E] {m' m : ℕ} (hm' : 0 < m')
    (hh : Module.finrank F E = m' + 1)
    {f g : E ≃ₗ[F] E}
    (hf0 : (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap 0 ≠ 0)
    (hg0 : (FiniteField.qLinearizedFinEquiv F E hh).symm g.toLinearMap 0 ≠ 0)
    (hm1 : Fintype.card F ^ m' ≤ m)
    (hm2 : (m' + 1) * (Fintype.card F - 1) + 1 ≤ m)
    (hprop : HasPropM m f g) :
    (Finset.univ.filter fun i : Fin (m' + 1) ↦
        (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap i = 0).card =
      (Finset.univ.filter fun i : Fin (m' + 1) ↦
        (FiniteField.qLinearizedFinEquiv F E hh).symm g.toLinearMap i = 0).card ∧
      1 ≤ (Finset.univ.filter fun i : Fin (m' + 1) ↦
        (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap i = 0).card := by
  set q := Nat.card F
  have hq_eq : q = Fintype.card F := Nat.card_eq_fintype_card
  have hq2 : 2 ≤ q := hq_eq ▸ Fintype.one_lt_card
  set fc := (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap
  set gc := (FiniteField.qLinearizedFinEquiv F E hh).symm g.toLinearMap
  set fbar := (FiniteField.qLinearizedFinEquiv F E hh).symm f.symm.toLinearMap
  set gbar := (FiniteField.qLinearizedFinEquiv F E hh).symm g.symm.toLinearMap
  set Mhat_f : Matrix (Fin m') (Fin m') E :=
    ((Matrix.of fun i j : Fin (m' + 1) ↦ fbar (j - i) ^ (q ^ (i : ℕ)))ᵀ).submatrix
      Fin.succ Fin.succ
  set Mhat_g : Matrix (Fin m') (Fin m') E :=
    ((Matrix.of fun i j : Fin (m' + 1) ↦ gbar (j - i) ^ (q ^ (i : ℕ)))ᵀ).submatrix
      Fin.succ Fin.succ
  set D_f : Matrix (Fin m') (Fin m') E := Matrix.diagonal (fun r : Fin m' ↦ fc r.succ)
  set D_g : Matrix (Fin m') (Fin m') E := Matrix.diagonal (fun r : Fin m' ↦ gc r.succ)
  have hMf_det : Mhat_f.det ≠ 0 :=
    FiniteField.dicksonMatrix_submatrix_zero_det_ne_zero hh f hf0
  have hMg_det : Mhat_g.det ≠ 0 :=
    FiniteField.dicksonMatrix_submatrix_zero_det_ne_zero hh g hg0
  rw [hasPropM_iff] at hprop
  obtain ⟨a, b, c, ha, hb, hc, heq_fn⟩ := hprop
  set B : Fin m → Fin m' → E := fun j r ↦ (b j : E) ^ (q ^ (r.1 + 1)) - (b j : E)
  set C : Fin m → Fin m' → E := fun j r ↦ (c j : E) ^ (q ^ (r.1 + 1)) - (c j : E)
  have hmat : ∀ j : Fin m, (a j : E) • (Mhat_f * D_f).mulVec (B j) =
      (Mhat_g * D_g).mulVec (C j) := fun j ↦ by
    have hlin : (a j : E) • (f.toLinearMap.comp ((b j : E) • f.symm.toLinearMap)) =
        g.toLinearMap.comp ((c j : E) • g.symm.toLinearMap) := by
      ext x
      simpa using heq_fn j x
    ext s
    have hcs := congrFun (congrArg (FiniteField.qLinearizedFinEquiv F E hh).symm hlin) s.succ
    rw [FiniteField.qLinearizedFinEquiv_symm_smul hh, Pi.smul_apply,
      coeff_conj_smul_succ hh f (b j : E) s, coeff_conj_smul_succ hh g (c j : E) s] at hcs
    simpa only [Pi.smul_apply, smul_eq_mul] using hcs
  have hker_eq :
      LinearMap.ker (Matrix.mulVecLin (Mhat_f * D_f)ᵀ) =
        LinearMap.ker (Matrix.mulVecLin (Mhat_g * D_g)ᵀ) := by
    ext u
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
    constructor
    · exact vecMul_eq_zero_imp hm1 hc hmat
    · intro hu
      refine vecMul_eq_zero_imp hm1 (a := fun j ↦ (a j)⁻¹) (b := c) (c := b) hb ?_ hu
      intro j
      rw [Units.val_inv_eq_inv_val, ← hmat j, smul_smul, inv_mul_cancel₀ (a j).ne_zero, one_smul]
  have hcard_f :
      (Finset.univ.filter fun i : Fin (m' + 1) ↦ fc i = 0).card =
        (Finset.univ.filter fun r : Fin m' ↦ fc r.succ = 0).card := by
    refine Finset.card_bij (fun i hi ↦ i.pred (fun h0 ↦ hf0 (h0 ▸ (Finset.mem_filter.mp hi).2)))
      ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rwa [Fin.succ_pred]
    · intro i₁ h₁ i₂ h₂ heq
      have := congrArg Fin.succ heq
      rwa [Fin.succ_pred, Fin.succ_pred] at this
    · intro r hr
      refine ⟨r.succ, ?_, Fin.pred_succ r⟩
      simpa using hr
  have hcard_g :
      (Finset.univ.filter fun i : Fin (m' + 1) ↦ gc i = 0).card =
        (Finset.univ.filter fun r : Fin m' ↦ gc r.succ = 0).card := by
    refine Finset.card_bij (fun i hi ↦ i.pred (fun h0 ↦ hg0 (h0 ▸ (Finset.mem_filter.mp hi).2)))
      ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rwa [Fin.succ_pred]
    · intro i₁ h₁ i₂ h₂ heq
      have := congrArg Fin.succ heq
      rwa [Fin.succ_pred, Fin.succ_pred] at this
    · intro r hr
      refine ⟨r.succ, ?_, Fin.pred_succ r⟩
      simpa using hr
  have hcard_eq :
      (Finset.univ.filter fun i : Fin (m' + 1) ↦ fc i = 0).card =
        (Finset.univ.filter fun i : Fin (m' + 1) ↦ gc i = 0).card := by
    have hfr := congrArg (fun S : Submodule E (Fin m' → E) ↦ Module.finrank E S) hker_eq
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose,
      finrank_ker_mulVecLin_mul_of_det_ne_zero D_f Mhat_fᵀ (by rwa [Matrix.det_transpose]),
      finrank_ker_mulVecLin_diagonal] at hfr
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose,
      finrank_ker_mulVecLin_mul_of_det_ne_zero D_g Mhat_gᵀ (by rwa [Matrix.det_transpose]),
      finrank_ker_mulVecLin_diagonal] at hfr
    rw [hcard_f, hcard_g, hfr]
  refine ⟨hcard_eq, ?_⟩
  by_contra hlt
  have hcf0 : (Finset.univ.filter fun i : Fin (m' + 1) ↦ fc i = 0).card = 0 := by omega
  have hcg0 : (Finset.univ.filter fun i : Fin (m' + 1) ↦ gc i = 0).card = 0 := by omega
  have hfc_ne : ∀ r : Fin m', fc r.succ ≠ 0 := fun r hr ↦ by
    have hmem : r.succ ∈ Finset.univ.filter (fun i : Fin (m' + 1) ↦ fc i = 0) := by
      simp [hr]
    exact absurd (Finset.card_pos.mpr ⟨r.succ, hmem⟩) (by omega)
  have hgc_ne : ∀ r : Fin m', gc r.succ ≠ 0 := fun r hr ↦ by
    have hmem : r.succ ∈ Finset.univ.filter (fun i : Fin (m' + 1) ↦ gc i = 0) := by
      simp [hr]
    exact absurd (Finset.card_pos.mpr ⟨r.succ, hmem⟩) (by omega)
  have hDf_det : D_f.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hfc_ne r
  have hDg_det : D_g.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hgc_ne r
  set L : Matrix (Fin m') (Fin m') E := frobeniusShiftMatrix E m'
  have hL_det : L.det ≠ 0 := det_frobeniusShiftMatrix_ne_zero hm'
  have hMg_unit : IsUnit Mhat_g.det := isUnit_iff_ne_zero.mpr hMg_det
  have hDg_unit : IsUnit D_g.det := isUnit_iff_ne_zero.mpr hDg_det
  have hL_unit : IsUnit L.det := isUnit_iff_ne_zero.mpr hL_det
  set A₁ : Matrix (Fin m') (Fin m') E := D_g⁻¹ * Mhat_g⁻¹ * Mhat_f * D_f
  set φ : E →+* E := (FiniteField.frobeniusAlgHom F E).toRingHom
  have hφ_apply : ∀ x : E, φ x = x ^ q := fun x ↦ by
    change FiniteField.frobeniusAlgHom F E x = x ^ Nat.card F
    rw [← pow_one (FiniteField.frobeniusAlgHom F E),
      TauCeti.FiniteField.frobeniusAlgHom_pow_apply, pow_one]
  set A₂ : Matrix (Fin m') (Fin m') E := L⁻¹ * A₁.map φ * L
  have hA1_det : A₁.det ≠ 0 := by
    have hDg_inv_det : D_g⁻¹.det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det (Matrix.nonsing_inv_mul D_g hDg_unit)
      rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at this
      exact zero_ne_one this
    have hMg_inv_det : Mhat_g⁻¹.det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det (Matrix.nonsing_inv_mul Mhat_g hMg_unit)
      rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at this
      exact zero_ne_one this
    simp only [A₁, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hDg_inv_det hMg_inv_det) hMf_det) hDf_det
  have hC_eq1 : ∀ j : Fin m, C j = (a j : E) • A₁.mulVec (B j) := fun j ↦ by
    have h1 := congrArg (fun v ↦ (D_g⁻¹ * Mhat_g⁻¹).mulVec v) (hmat j)
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h1
    have hinv : D_g⁻¹ * Mhat_g⁻¹ * (Mhat_g * D_g) = 1 := by
      calc
        D_g⁻¹ * Mhat_g⁻¹ * (Mhat_g * D_g) = D_g⁻¹ * (Mhat_g⁻¹ * Mhat_g) * D_g := by
          simp only [Matrix.mul_assoc]
        _ = D_g⁻¹ * 1 * D_g := by rw [Matrix.nonsing_inv_mul Mhat_g hMg_unit]
        _ = 1 := by rw [Matrix.mul_one, Matrix.nonsing_inv_mul D_g hDg_unit]
    rw [hinv, Matrix.one_mulVec] at h1
    have hA1_assoc : D_g⁻¹ * Mhat_g⁻¹ * (Mhat_f * D_f) = A₁ := by
      simp only [A₁, Matrix.mul_assoc]
    rw [hA1_assoc] at h1
    exact h1.symm
  have hC_eq2 : ∀ j : Fin m, C j = (a j : E) ^ q • A₂.mulVec (B j) := fun j ↦ by
    have hφB : (fun r ↦ φ (B j r)) = L.mulVec (B j) := by
      ext r
      rw [hφ_apply]
      exact congrFun (frobenius_sub_eq_frobeniusShiftMatrix_mulVec hm' hh (b j : E)) r
    have hφC : (fun r ↦ φ (C j r)) = L.mulVec (C j) := by
      ext r
      rw [hφ_apply]
      exact congrFun (frobenius_sub_eq_frobeniusShiftMatrix_mulVec hm' hh (c j : E)) r
    have hLC : L.mulVec (C j) = (a j : E) ^ q • (A₁.map φ * L).mulVec (B j) := by
      ext r
      have hr := congrArg φ (congrFun (hC_eq1 j) r)
      have hmul : φ (A₁.mulVec (B j) r) = (A₁.map φ).mulVec (fun s ↦ φ (B j s)) r := by
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
      rw [Pi.smul_apply, smul_eq_mul, map_mul, hφ_apply (a j : E), hmul, hφB] at hr
      have hCr : φ (C j r) = L.mulVec (C j) r := congrFun hφC r
      rw [hCr] at hr
      rw [Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec]
      exact hr
    have h2 := congrArg L⁻¹.mulVec hLC
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hL_unit, Matrix.one_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec] at h2
    simpa only [A₂, Matrix.mul_assoc] using h2
  have hker_B : ∀ j : Fin m,
      (A₁ - ((a j : E) ^ (q - 1)) • A₂).mulVec (B j) = 0 := fun j ↦ by
    have h12 : (a j : E) • A₁.mulVec (B j) = (a j : E) ^ q • A₂.mulVec (B j) := by
      rw [← hC_eq1 j, hC_eq2 j]
    have hpow : (a j : E) ^ q = (a j : E) * (a j : E) ^ (q - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ q), pow_succ']
    rw [hpow, mul_smul] at h12
    have hcancel : A₁.mulVec (B j) = (a j : E) ^ (q - 1) • A₂.mulVec (B j) := by
      have := congrArg ((a j : E)⁻¹ • ·) h12
      simpa [smul_smul, inv_mul_cancel₀ (a j).ne_zero] using this
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero]
    exact hcancel
  set Q : E[X] :=
    (A₁.map (Polynomial.C : E →+* E[X]) -
      (Polynomial.X : E[X]) ^ (q - 1) • A₂.map (Polynomial.C : E →+* E[X])).det
  have hQ_eval : ∀ α : E, Q.eval α = (A₁ - (α ^ (q - 1)) • A₂).det := fun α ↦ by
    change Polynomial.evalRingHom α Q = _
    rw [RingHom.map_det]
    congr 1
    ext r s
    simp [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have h0 := congrArg (Polynomial.eval 0) hQ0
    rw [Polynomial.eval_zero, hQ_eval 0, zero_pow (by omega : q - 1 ≠ 0), zero_smul,
      sub_zero] at h0
    exact hA1_det h0
  have hQ_deg : Q.natDegree ≤ m' * (q - 1) := natDegree_det_sub_pow_smul_le A₁ A₂
  set J : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ (b j : E) ^ q ≠ (b j : E)
  set Jc : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ (b j : E) ^ q = (b j : E)
  have hJ_card : J.card ≤ m' * (q - 1) := by
    set S : Finset E := J.image (fun j : Fin m ↦ (a j : E))
    have hS_sub : ∀ x ∈ S, x ∈ Q.roots.toFinset := fun x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot, hQ_eval]
      have hB_ne : B j ≠ 0 := by
        intro hB0
        have h0 := congrFun hB0 ⟨0, hm'⟩
        simp only [B, Nat.zero_add, pow_one, Pi.zero_apply, sub_eq_zero] at h0
        exact (Finset.mem_filter.mp hj).2 h0
      exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨B j, hB_ne, hker_B j⟩
    have hS_card : S.card = J.card :=
      Finset.card_image_of_injective _ (fun _ _ h ↦ ha (Units.ext h))
    calc
      J.card = S.card := hS_card.symm
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card hS_sub
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ ≤ m' * (q - 1) := hQ_deg
  have hJc_card : Jc.card ≤ q - 1 := by
    set R : E[X] := Polynomial.X ^ (q - 1) - 1
    have hR_ne : R ≠ 0 := by
      intro hR0
      have h0 := congrArg (Polynomial.eval 0) hR0
      simp only [R, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one,
        Polynomial.eval_zero] at h0
      rw [zero_pow (by omega : q - 1 ≠ 0), zero_sub, neg_eq_zero] at h0
      exact one_ne_zero h0
    set T : Finset E := Jc.image (fun j : Fin m ↦ (b j : E))
    have hT_sub : ∀ x ∈ T, x ∈ R.roots.toFinset := fun x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot]
      have hbq : (b j : E) ^ q = (b j : E) := (Finset.mem_filter.mp hj).2
      have hpow : (b j : E) * (b j : E) ^ (q - 1) = (b j : E) * 1 := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q), hbq, mul_one]
      have hpow1 : (b j : E) ^ (q - 1) = 1 := mul_left_cancel₀ (b j).ne_zero hpow
      simp [R, hpow1]
    have hT_card : T.card = Jc.card :=
      Finset.card_image_of_injective _ (fun _ _ h ↦ hb (Units.ext h))
    have hR_deg : R.natDegree ≤ q - 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      simp
    calc
      Jc.card = T.card := hT_card.symm
      _ ≤ R.roots.toFinset.card := Finset.card_le_card hT_sub
      _ ≤ R.roots.card := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := Polynomial.card_roots' R
      _ ≤ q - 1 := hR_deg
  have hsum_card : J.card + Jc.card = m := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun j : Fin m ↦ (b j : E) ^ q = (b j : E))
    change Jc.card + J.card = (Finset.univ : Finset (Fin m)).card at h
    rw [Finset.card_fin] at h
    omega
  rw [← hq_eq] at hm2
  nlinarith

/-- Sharp form of Lemma `LmAtLeastOneZeroCoeff`: if `f, g : E ≃ₗ[F] E` satisfy `HasPropM m f g`
with `max (q^(h - 1)) (h * (q - 1) + 1) ≤ m`, then `f` and `g` have the same number of zero
`q`-linearized coefficients, and that count is at least `1`. -/
theorem lmAtLeastOneZeroCoeff_sharp {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [DecidableEq E] [Algebra F E] {h m : ℕ}
    (hh : Module.finrank F E = h) {f g : E ≃ₗ[F] E}
    (hm : max (Fintype.card F ^ (h - 1)) (h * (Fintype.card F - 1) + 1) ≤ m)
    (hprop : HasPropM m f g) :
    (Finset.univ.filter fun i : Fin h ↦
        (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap i = 0).card =
      (Finset.univ.filter fun i : Fin h ↦
        (FiniteField.qLinearizedFinEquiv F E hh).symm g.toLinearMap i = 0).card ∧
      1 ≤ (Finset.univ.filter fun i : Fin h ↦
        (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap i = 0).card := by
  let _ := Fintype.ofFinite E
  have hpos : 0 < h := hh ▸ Module.finrank_pos
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rcases h with _ | m'
  · exact absurd hpos (lt_irrefl 0)
  · rcases m' with _ | m''
    · exfalso
      have hm_q : Fintype.card F ≤ m := by
        have h2 := le_trans (le_max_right _ _) hm
        omega
      rw [hasPropM_iff] at hprop
      obtain ⟨a, _, _, ha, _, _, _⟩ := hprop
      have hcard_le : m ≤ Fintype.card Eˣ := by
        simpa [Fintype.card_fin] using Fintype.card_le_of_injective a ha
      have hcardE : Fintype.card E = Fintype.card F := by
        rw [Module.card_eq_pow_finrank (K := F) (V := E), hh, pow_one]
      have hcardU : Fintype.card Eˣ = Fintype.card F - 1 := by
        rw [Fintype.card_units, hcardE]
      omega
    · have hf_ne : f.toLinearMap ≠ 0 := by
        intro h0
        have := congrFun (congrArg DFunLike.coe h0) (1 : E)
        simp only [LinearEquiv.coe_coe, LinearMap.zero_apply] at this
        exact one_ne_zero (f.map_eq_zero_iff.mp this)
      have hg_ne : g.toLinearMap ≠ 0 := by
        intro h0
        have := congrFun (congrArg DFunLike.coe h0) (1 : E)
        simp only [LinearEquiv.coe_coe, LinearMap.zero_apply] at this
        exact one_ne_zero (g.map_eq_zero_iff.mp this)
      obtain ⟨r, hr⟩ := FiniteField.exists_comp_qFrobPow_coeff_zero_ne_zero hh hf_ne
      obtain ⟨s, hs⟩ := FiniteField.exists_comp_qFrobPow_coeff_zero_ne_zero hh hg_ne
      set f' := (FiniteField.qFrobPowLinearEquiv F E r).trans f
      set g' := (FiniteField.qFrobPowLinearEquiv F E s).trans g
      have hres := lmAtLeastOneZeroCoeff_of_coeff_zero_ne_zero (m' := m'' + 1)
        (Nat.succ_pos m'') hh (f := f') (g := g') hr hs
        (by simpa using le_trans (le_max_left _ _) hm)
        (le_trans (le_max_right _ _) hm)
        (hprop.comp_qFrobPow r s)
      have hf_eq :
          (Finset.univ.filter fun i : Fin (m'' + 2) ↦
            (FiniteField.qLinearizedFinEquiv F E hh).symm f'.toLinearMap i = 0).card =
          (Finset.univ.filter fun i : Fin (m'' + 2) ↦
            (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap i = 0).card :=
        FiniteField.card_filter_eq_zero_qLinearizedFinEquiv_symm_comp_qFrobPow hh f.toLinearMap r
      have hg_eq :
          (Finset.univ.filter fun i : Fin (m'' + 2) ↦
            (FiniteField.qLinearizedFinEquiv F E hh).symm g'.toLinearMap i = 0).card =
          (Finset.univ.filter fun i : Fin (m'' + 2) ↦
            (FiniteField.qLinearizedFinEquiv F E hh).symm g.toLinearMap i = 0).card :=
        FiniteField.card_filter_eq_zero_qLinearizedFinEquiv_symm_comp_qFrobPow hh g.toLinearMap s
      rw [hf_eq, hg_eq] at hres
      exact hres

/-- Literal statement of Lemma `LmAtLeastOneZeroCoeff`: if `max (q^(h - 1)) (h * q - 1) < m` and
`HasPropM m f g`, then `f` and `g` have the same number of zero `q`-linearized coefficients, and
that count is at least `1`. -/
theorem lmAtLeastOneZeroCoeff {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [DecidableEq E] [Algebra F E] {h m : ℕ}
    (hh : Module.finrank F E = h) {f g : E ≃ₗ[F] E}
    (hm : max (Fintype.card F ^ (h - 1)) (h * Fintype.card F - 1) < m)
    (hprop : HasPropM m f g) :
    (Finset.univ.filter fun i : Fin h ↦
        (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap i = 0).card =
      (Finset.univ.filter fun i : Fin h ↦
        (FiniteField.qLinearizedFinEquiv F E hh).symm g.toLinearMap i = 0).card ∧
      1 ≤ (Finset.univ.filter fun i : Fin h ↦
        (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap i = 0).card := by
  have hpos : 0 < h := hh ▸ Module.finrank_pos
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  refine lmAtLeastOneZeroCoeff_sharp hh ?_ hprop
  rw [max_le_iff]
  constructor
  · exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) hm)
  · have h2 : h * Fintype.card F - 1 < m := lt_of_le_of_lt (le_max_right _ _) hm
    have hmul : h * (Fintype.card F - 1) + 1 ≤ h * Fintype.card F := by
      have : h * (Fintype.card F - 1) + h = h * Fintype.card F := by
        rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
      omega
    have hhq : 1 ≤ h * Fintype.card F := Nat.mul_pos hpos (by omega)
    omega

end AtLeastOneZeroCoeff

/-! ### 3. All-Nonzero Inverse Coefficients for Two-Term Non-Semilinear Maps -/

section TwoNonZeroCoeff

private theorem isSubfieldSemilinear_of_comp_qFrobPow {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] (K : IntermediateField F E) (f : E →ₗ[F] E) (r : ℕ)
    (h : IsSubfieldSemilinear K (f.comp (FiniteField.qFrobPowLinearEquiv F E r).toLinearMap)) :
    IsSubfieldSemilinear K f := by
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite E
  rw [isSubfieldSemilinear_iff] at h ⊢
  obtain ⟨σ, hσ⟩ := h
  set φr : E ≃ₐ[F] E := AlgEquiv.ofBijective ((FiniteField.frobeniusAlgHom F E) ^ r)
    ⟨RingHom.injective _, Finite.injective_iff_surjective.mp (RingHom.injective _)⟩
  have hφr_mem : ∀ β ∈ K, φr.symm β ∈ K := fun β hβ ↦ by
    rw [IntermediateField.mem_iff_pow_natCard_pow_finrank] at hβ ⊢
    rw [← map_pow, hβ]
  have hφr_eq : ∀ z : E, FiniteField.qFrobPowLinearEquiv F E r z = φr z := fun z ↦ by
    rw [FiniteField.qFrobPowLinearEquiv_apply]
    exact (TauCeti.FiniteField.frobeniusAlgHom_pow_apply F E r z).symm
  refine ⟨φr.symm.trans σ, fun β hβ y ↦ ?_⟩
  have h1 := hσ (φr.symm β) (hφr_mem β hβ) (φr.symm y)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hφr_eq, map_mul,
    AlgEquiv.apply_symm_apply] at h1
  simpa only [AlgEquiv.trans_apply] using h1

private theorem coeff_symm_comp_qFrobPow {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h)
    (f : E ≃ₗ[F] E) (r : ℕ) (k : Fin h) :
    (FiniteField.qLinearizedFinEquiv F E hh).symm f.symm.toLinearMap k =
      ((FiniteField.qLinearizedFinEquiv F E hh).symm
        ((FiniteField.qFrobPowLinearEquiv F E r).trans f).symm.toLinearMap
        (k - ⟨r % h, Nat.mod_lt r (hh ▸ Module.finrank_pos)⟩)) ^ (Nat.card F ^ r) := by
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite E
  have : NeZero h := ⟨(hh ▸ Module.finrank_pos (R := F) (M := E)).ne'⟩
  set q := Nat.card F
  set r₀ : Fin h := ⟨r % h, Nat.mod_lt r (hh ▸ Module.finrank_pos)⟩
  set f' := (FiniteField.qFrobPowLinearEquiv F E r).trans f
  set c' := (FiniteField.qLinearizedFinEquiv F E hh).symm f'.symm.toLinearMap
  have hfun : (FiniteField.qLinearizedFinEquiv F E hh).symm f.symm.toLinearMap =
      fun t : Fin h ↦ (c' (t - r₀)) ^ (q ^ r) := by
    rw [(FiniteField.qLinearizedFinEquiv F E hh).symm_apply_eq]
    ext x
    rw [FiniteField.qLinearizedFinEquiv_apply, LinearEquiv.coe_coe]
    have hfx : f.symm x = (f'.symm x) ^ (q ^ r) := by
      have : FiniteField.qFrobPowLinearEquiv F E r (f'.symm x) = f.symm x := by
        simp [f']
      rw [← this, FiniteField.qFrobPowLinearEquiv_apply]
    rw [hfx]
    change (f'.symm.toLinearMap x) ^ (q ^ r) = _
    rw [← FiniteField.qLinearizedFinEquiv_symm_eval hh f'.symm.toLinearMap x]
    set φr : E →+* E := ((FiniteField.frobeniusAlgHom F E) ^ r).toRingHom
    have hφr : ∀ z : E, φr z = z ^ (q ^ r) := fun z ↦
      TauCeti.FiniteField.frobeniusAlgHom_pow_apply F E r z
    rw [← hφr, map_sum]
    have hterm : ∀ i : Fin h,
        φr (c' i * x ^ (q ^ (i : ℕ))) = (c' i) ^ (q ^ r) * x ^ (q ^ ((i + r₀ : Fin h) : ℕ)) := by
      intro i
      rw [map_mul, hφr, hφr, ← pow_mul, ← pow_add, add_comm (i : ℕ) r]
      have hcardE : Fintype.card E = q ^ h := by
        rw [Module.card_eq_pow_finrank (K := F) (V := E), hh, ← Nat.card_eq_fintype_card]
      have hmod : (r + i.1) % h = ((i + r₀ : Fin h) : ℕ) := by
        simp only [Fin.val_add, r₀, Nat.add_mod, Nat.mod_mod, add_comm]
      have hpow_mod : ∀ n : ℕ, x ^ (q ^ n) = x ^ (q ^ (n % h)) := by
        intro n
        have hdiv : n = h * (n / h) + n % h := (Nat.div_add_mod n h).symm
        conv_lhs => rw [hdiv, pow_add, pow_mul, pow_mul]
        have hrec : ∀ t : ℕ, x ^ ((q ^ h) ^ t) = x := by
          intro t
          induction t with
          | zero => simp
          | succ t ih => rw [pow_succ, pow_mul, ih, ← hcardE, FiniteField.pow_card]
        rw [hrec (n / h)]
      rw [hpow_mod (r + i.1), hmod]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    refine Fintype.sum_equiv (Equiv.addRight r₀) _ _ fun i ↦ ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rfl
  exact congrFun hfun k

private theorem det_submatrix_two_nonzero_ne_zero {E : Type*} [Field E] {m' : ℕ}
    (M : Matrix (Fin (m' + 1)) (Fin (m' + 1)) E)
    {j : Fin (m' + 1)} (hcop : Nat.Coprime j.1 (m' + 1))
    (hsupp : ∀ r c : Fin (m' + 1), M r c ≠ 0 ↔ r = c ∨ r = c + j)
    (k : Fin (m' + 1)) :
    (M.submatrix Fin.succ k.succAbove).det ≠ 0 := by
  let u : (ZMod (m' + 1))ˣ := ZMod.unitOfCoprime j.1 hcop
  let mulJZ : ZMod (m' + 1) ≃ ZMod (m' + 1) :=
    { toFun := fun x ↦ x * u.val
      invFun := fun x ↦ x * u.inv
      left_inv := fun x ↦ by dsimp only; rw [mul_assoc, u.val_inv, mul_one]
      right_inv := fun x ↦ by dsimp only; rw [mul_assoc, u.inv_val, mul_one] }
  let mulJ : Fin (m' + 1) ≃ Fin (m' + 1) := mulJZ
  have hmulJ_val : ∀ x : Fin (m' + 1), mulJ x = x * j := fun x ↦ by
    let x' : ZMod (m' + 1) := x
    let j' : ZMod (m' + 1) := j
    have hu : (u : ZMod (m' + 1)) = j' := by
      rw [ZMod.coe_unitOfCoprime]
      exact ZMod.natCast_zmod_val j'
    change x' * (u : ZMod (m' + 1)) = x' * j'
    rw [hu]
  have hmulJ_zero : mulJ 0 = 0 := by
    rw [hmulJ_val, zero_mul]
  set k' : Fin (m' + 1) := mulJ.symm k
  have hmulJ_k' : mulJ k' = k := mulJ.apply_symm_apply k
  let succEquiv : Fin m' ≃ {r : Fin (m' + 1) // r ≠ 0} :=
    { toFun := fun a ↦ ⟨a.succ, Fin.succ_ne_zero a⟩
      invFun := fun r ↦ r.1.pred r.2
      left_inv := fun a ↦ Fin.pred_succ a
      right_inv := fun r ↦ Subtype.ext (Fin.succ_pred r.1 r.2) }
  let succAboveEquiv : ∀ p : Fin (m' + 1), Fin m' ≃ {c : Fin (m' + 1) // c ≠ p} := fun p ↦
    Equiv.ofBijective (fun b ↦ ⟨p.succAbove b, Fin.succAbove_ne p b⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h), by
          rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
            Fintype.card_subtype_eq]
          omega⟩)
  let eRowSub : {r : Fin (m' + 1) // r ≠ 0} ≃ {r : Fin (m' + 1) // r ≠ 0} :=
    { toFun := fun r ↦ ⟨mulJ r.1, fun h0 ↦ r.2 (mulJ.injective (h0.trans hmulJ_zero.symm))⟩
      invFun := fun r ↦ ⟨mulJ.symm r.1, fun h0 ↦ r.2 (by
        have := congrArg mulJ h0
        rwa [mulJ.apply_symm_apply, hmulJ_zero] at this)⟩
      left_inv := fun r ↦ Subtype.ext (mulJ.symm_apply_apply r.1)
      right_inv := fun r ↦ Subtype.ext (mulJ.apply_symm_apply r.1) }
  let eColSub : {c : Fin (m' + 1) // c ≠ k'} ≃ {c : Fin (m' + 1) // c ≠ k} :=
    { toFun := fun c ↦ ⟨mulJ c.1, fun hk ↦ c.2 (mulJ.injective (hk.trans hmulJ_k'.symm))⟩
      invFun := fun c ↦ ⟨mulJ.symm c.1, fun hk' ↦ c.2 (by
        have := congrArg mulJ hk'
        rwa [mulJ.apply_symm_apply, hmulJ_k'] at this)⟩
      left_inv := fun c ↦ Subtype.ext (mulJ.symm_apply_apply c.1)
      right_inv := fun c ↦ Subtype.ext (mulJ.apply_symm_apply c.1) }
  let eRow : Equiv.Perm (Fin m') := (succEquiv.trans eRowSub).trans succEquiv.symm
  let eCol : Equiv.Perm (Fin m') :=
    ((succAboveEquiv k').trans eColSub).trans (succAboveEquiv k).symm
  set N : Matrix (Fin m') (Fin m') E := (M.submatrix Fin.succ k.succAbove).submatrix eRow eCol
  have hN_apply : ∀ a b : Fin m', N a b = M (mulJ a.succ) (mulJ (k'.succAbove b)) := by
    intro a b
    change M (Fin.succ (eRow a)) (k.succAbove (eCol b)) = _
    have hrow : Fin.succ (eRow a) = mulJ a.succ := by
      change (succEquiv (succEquiv.symm (eRowSub (succEquiv a)))).1 = mulJ a.succ
      rw [succEquiv.apply_symm_apply]
      rfl
    have hcol : k.succAbove (eCol b) = mulJ (k'.succAbove b) := by
      change (succAboveEquiv k ((succAboveEquiv k).symm (eColSub (succAboveEquiv k' b)))).1 =
        mulJ (k'.succAbove b)
      rw [(succAboveEquiv k).apply_symm_apply]
      rfl
    rw [hrow, hcol]
  have hN_supp : ∀ a b : Fin m',
      N a b ≠ 0 ↔ a.1 + 1 = (k'.succAbove b).1 ∨ a.1 = (k'.succAbove b).1 := fun a b ↦ by
    rw [hN_apply, hsupp]
    have hm'_pos : 0 < m' := Nat.lt_of_le_of_lt (Nat.zero_le a.1) a.2
    have hval1 : (1 : Fin (m' + 1)).1 = 1 := by
      change 1 % (m' + 1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    constructor
    · rintro (heq | heq)
      · left
        have h1 := mulJ.injective heq
        exact congrArg Fin.val h1
      · right
        have heq' : mulJ a.succ = mulJ (k'.succAbove b + 1) := by
          rw [heq, hmulJ_val, hmulJ_val, add_mul, one_mul]
        have h1 : a.succ = k'.succAbove b + 1 := mulJ.injective heq'
        have hv := congrArg Fin.val h1
        rw [Fin.val_succ, Fin.val_add, hval1] at hv
        by_cases htop : (k'.succAbove b).1 + 1 < m' + 1
        · rw [Nat.mod_eq_of_lt htop] at hv
          omega
        · have hmax : (k'.succAbove b).1 + 1 = m' + 1 := by omega
          rw [hmax, Nat.mod_self] at hv
          omega
    · rintro (heq | heq)
      · left
        have : a.succ = k'.succAbove b := Fin.ext heq
        rw [this]
      · right
        have h1 : a.succ = k'.succAbove b + 1 := by
          apply Fin.ext
          rw [Fin.val_succ, Fin.val_add, hval1, ← heq, Nat.mod_eq_of_lt (by omega)]
        rw [h1, hmulJ_val, hmulJ_val, add_mul, one_mul]
  have hN_det : N.det ≠ 0 := by
    intro hdet
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hlt_zero : ∀ t : ℕ, ∀ b : Fin m', b.1 < k'.1 → k'.1 - 1 - b.1 = t → v b = 0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro b hb ht
        have hrow := congrFun hv_zero b
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single b] at hrow
        · have hbb : (k'.succAbove b).1 = b.1 := by
            rw [Fin.succAbove_of_castSucc_lt k' b (show b.1 < k'.1 from hb)]; rfl
          have hdiag : N b b ≠ 0 := (hN_supp b b).mpr (Or.inr hbb.symm)
          exact (mul_eq_zero.mp hrow).resolve_left hdiag
        · intro c _ hcb
          by_cases hNc : N b c = 0
          · rw [hNc, zero_mul]
          · rcases (hN_supp b c).mp hNc with h1 | h2
            · by_cases hc : c.1 < k'.1
              · rw [Fin.succAbove_of_castSucc_lt k' c (show c.1 < k'.1 from hc)] at h1
                change b.1 + 1 = c.1 at h1
                rw [ih (k'.1 - 1 - c.1) (by omega) c hc rfl, mul_zero]
              · exfalso
                rw [Fin.succAbove_of_le_castSucc k' c (show k'.1 ≤ c.1 by omega)] at h1
                change b.1 + 1 = c.1 + 1 at h1
                omega
            · exfalso
              have hbb : (k'.succAbove b).1 = b.1 := by
                rw [Fin.succAbove_of_castSucc_lt k' b (show b.1 < k'.1 from hb)]; rfl
              exact hcb (Fin.succAbove_right_injective (Fin.ext (h2.symm.trans hbb.symm)))
        · intro hb'; exact False.elim (hb' (Finset.mem_univ b))
    have hge_zero : ∀ t : ℕ, ∀ b : Fin m', k'.1 ≤ b.1 → b.1 - k'.1 = t → v b = 0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro b hb ht
        have hrow := congrFun hv_zero b
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single b] at hrow
        · have hbb : (k'.succAbove b).1 = b.1 + 1 := by
            rw [Fin.succAbove_of_le_castSucc k' b (show k'.1 ≤ b.1 from hb)]; rfl
          have hdiag : N b b ≠ 0 := (hN_supp b b).mpr (Or.inl hbb.symm)
          exact (mul_eq_zero.mp hrow).resolve_left hdiag
        · intro c _ hcb
          by_cases hNc : N b c = 0
          · rw [hNc, zero_mul]
          · rcases (hN_supp b c).mp hNc with h1 | h2
            · exfalso
              have hbb : (k'.succAbove b).1 = b.1 + 1 := by
                rw [Fin.succAbove_of_le_castSucc k' b (show k'.1 ≤ b.1 from hb)]; rfl
              exact hcb (Fin.succAbove_right_injective (Fin.ext (h1.symm.trans hbb.symm)))
            · by_cases hc : c.1 < k'.1
              · exfalso
                rw [Fin.succAbove_of_castSucc_lt k' c (show c.1 < k'.1 from hc)] at h2
                change b.1 = c.1 at h2
                omega
              · rw [Fin.succAbove_of_le_castSucc k' c (show k'.1 ≤ c.1 by omega)] at h2
                change b.1 = c.1 + 1 at h2
                rw [ih (c.1 - k'.1) (by omega) c (by omega) rfl, mul_zero]
        · intro hb'; exact False.elim (hb' (Finset.mem_univ b))
    apply hv_ne
    ext b
    rcases lt_or_ge b.1 k'.1 with hlt | hge
    · exact hlt_zero _ b hlt rfl
    · exact hge_zero _ b hge rfl
  intro hsub_det
  apply hN_det
  have hN_eq : N = ((M.submatrix Fin.succ k.succAbove).submatrix eRow id).submatrix id eCol := by
    ext a b; rfl
  rw [hN_eq, Matrix.det_permute', Matrix.det_permute, hsub_det, mul_zero, mul_zero]

private theorem lmTwoNonZeroCoeff_of_coeff_zero_ne_zero {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [DecidableEq E] [Algebra F E] {m' : ℕ}
    (hh : Module.finrank F E = m' + 1) (f : E ≃ₗ[F] E)
    (hf0 : (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap 0 ≠ 0)
    (hcard : (Finset.univ.filter fun i : Fin (m' + 1) ↦
      (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap i ≠ 0).card = 2)
    (hnotsemi : ∀ K : IntermediateField F E, ⊥ < K → ¬ IsSubfieldSemilinear K f.toLinearMap) :
    ∀ k : Fin (m' + 1),
      (FiniteField.qLinearizedFinEquiv F E hh).symm f.symm.toLinearMap k ≠ 0 := by
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite E
  set q := Nat.card F
  set fc := (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap
  set fbar := (FiniteField.qLinearizedFinEquiv F E hh).symm f.symm.toLinearMap
  set S : Finset (Fin (m' + 1)) := Finset.univ.filter fun i : Fin (m' + 1) ↦ fc i ≠ 0
  have h0S : (0 : Fin (m' + 1)) ∈ S := by simp [S, hf0]
  obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.mp hcard
  have ⟨j, hj0, hSj⟩ : ∃ j : Fin (m' + 1), j ≠ 0 ∧ S = {0, j} := by
    rw [hS] at h0S
    rcases Finset.mem_insert.mp h0S with rfl | h0y
    · exact ⟨y, hxy.symm, hS⟩
    · rw [Finset.mem_singleton] at h0y
      subst h0y
      exact ⟨x, hxy, by rw [hS, Finset.pair_comm]⟩
  have hfc_supp : ∀ i : Fin (m' + 1), fc i ≠ 0 ↔ i = 0 ∨ i = j := fun i ↦ by
    have : i ∈ S ↔ i ∈ ({0, j} : Finset (Fin (m' + 1))) := by rw [hSj]
    simpa [S] using this
  have hcop : Nat.Coprime j.1 (m' + 1) := by
    by_contra hncop
    set d := Nat.gcd j.1 (m' + 1)
    have hd_dvd_h : d ∣ m' + 1 := Nat.gcd_dvd_right j.1 (m' + 1)
    have hd_dvd_j : d ∣ j.1 := Nat.gcd_dvd_left j.1 (m' + 1)
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right j.1 (Nat.succ_pos m')
    have hd_gt1 : 1 < d := by
      change ¬ d = 1 at hncop
      omega
    set K : IntermediateField F E := IntermediateField.frobeniusPow F E d
    have hK_rank : Module.finrank F K = d :=
      IntermediateField.finrank_frobeniusPow_of_dvd (hh ▸ hd_dvd_h)
    have hK_bot : (⊥ : IntermediateField F E) < K := by
      rw [bot_lt_iff_ne_bot]
      intro hbot
      have h1 := congrArg (fun L : IntermediateField F E ↦ Module.finrank F L) hbot
      rw [hK_rank, IntermediateField.finrank_bot] at h1
      omega
    apply hnotsemi K hK_bot
    rw [isSubfieldSemilinear_iff]
    refine ⟨AlgEquiv.refl, fun α hα x ↦ ?_⟩
    have hα_d : α ^ (q ^ d) = α := IntermediateField.mem_frobeniusPow.mp hα
    obtain ⟨t, ht⟩ := hd_dvd_j
    have hα_j : α ^ (q ^ j.1) = α := by
      rw [ht]
      clear ht
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.mul_succ, pow_add, pow_mul, ih, hα_d]
    have heval : ∀ z : E, f z = fc 0 * z + fc j * z ^ (q ^ j.1) := fun z ↦ by
      change f.toLinearMap z = _
      rw [← FiniteField.qLinearizedFinEquiv_symm_eval hh f.toLinearMap z]
      have hsum_sub :
          ∑ i : Fin (m' + 1), fc i * z ^ (q ^ (i : ℕ)) =
            ∑ i ∈ ({0, j} : Finset (Fin (m' + 1))), fc i * z ^ (q ^ (i : ℕ)) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        have hfc0 : fc i = 0 := by
          by_contra hne
          have := (hfc_supp i).mp hne
          simp [this] at hi
        rw [hfc0, zero_mul]
      rw [hsum_sub, Finset.sum_pair hj0.symm]
      simp
    simp only [LinearEquiv.coe_coe, AlgEquiv.coe_refl, id_eq, heval, mul_pow, hα_j]
    ring
  set M : Matrix (Fin (m' + 1)) (Fin (m' + 1)) E :=
    (Matrix.of fun i j : Fin (m' + 1) ↦ fc (j - i) ^ (q ^ (i : ℕ)))ᵀ
  have hM_supp : ∀ r c : Fin (m' + 1), M r c ≠ 0 ↔ r = c ∨ r = c + j := fun r c ↦ by
    dsimp only [M]
    rw [Matrix.transpose_apply, Matrix.of_apply]
    have hne_pow : fc (r - c) ^ (q ^ (c : ℕ)) ≠ 0 ↔ fc (r - c) ≠ 0 :=
      pow_ne_zero_iff (pow_ne_zero _ Nat.card_pos.ne')
    rw [hne_pow, hfc_supp (r - c), sub_eq_zero, sub_eq_iff_eq_add']
  intro k
  have hmul : M.mulVec fbar = Pi.single (0 : Fin (m' + 1)) (1 : E) := by
    simpa [M, fc, fbar, q] using FiniteField.dicksonMatrix_transpose_mulVec_symm hh f
  have hadj : M.det * fbar k = M.adjugate k 0 := by
    have h1 : (M.adjugate * M).mulVec fbar = M.adjugate.mulVec (Pi.single 0 1) := by
      rw [← Matrix.mulVec_mulVec, hmul]
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_single] at h1
    have h2 := congrFun h1 k
    simpa [Matrix.col_apply] using h2
  have hminor : M.adjugate k 0 = (-1 : E) ^ k.1 * (M.submatrix Fin.succ k.succAbove).det := by
    have hsub : (M.updateRow 0 (Pi.single k 1)).submatrix Fin.succ k.succAbove =
        M.submatrix Fin.succ k.succAbove := by
      ext a b
      simp [Fin.succ_ne_zero a]
    rw [Matrix.adjugate_apply, Matrix.det_succ_row_zero, Finset.sum_eq_single k]
    · simp [Matrix.updateRow_self, hsub]
    · intro c _ hck
      simp [Matrix.updateRow_self, Pi.single_eq_of_ne hck]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  have hsub_ne : (M.submatrix Fin.succ k.succAbove).det ≠ 0 :=
    det_submatrix_two_nonzero_ne_zero M hcop hM_supp k
  intro hfk0
  rw [hfk0, mul_zero, hminor] at hadj
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hsub_ne hadj.symm

/-- Lemma `LmTwoNonZeroCoeff`: if an `F`-linear automorphism `f : E ≃ₗ[F] E` has exactly two
nonzero `q`-linearized coefficients and is not semilinear over any proper subfield `⊥ < K`, then
every `q`-linearized coefficient of `f⁻¹` is nonzero. -/
theorem lmTwoNonZeroCoeff {F E : Type*} [Field F] [Finite F] [Field E] [Finite E]
    [DecidableEq E] [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h) (f : E ≃ₗ[F] E)
    (hcard : (Finset.univ.filter fun i : Fin h ↦
      (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap i ≠ 0).card = 2)
    (hnotsemi : ∀ K : IntermediateField F E, ⊥ < K → ¬ IsSubfieldSemilinear K f.toLinearMap) :
    ∀ k : Fin h, (FiniteField.qLinearizedFinEquiv F E hh).symm f.symm.toLinearMap k ≠ 0 := by
  have hpos : 0 < h := hh ▸ Module.finrank_pos
  rcases h with _ | m'
  · exact absurd hpos (lt_irrefl 0)
  · have hf_ne : f.toLinearMap ≠ 0 := by
      intro h0
      have := congrFun (congrArg DFunLike.coe h0) (1 : E)
      simp only [LinearEquiv.coe_coe, LinearMap.zero_apply] at this
      exact one_ne_zero (f.map_eq_zero_iff.mp this)
    obtain ⟨r, hr⟩ := FiniteField.exists_comp_qFrobPow_coeff_zero_ne_zero hh hf_ne
    set f' := (FiniteField.qFrobPowLinearEquiv F E r).trans f
    have hcard' : (Finset.univ.filter fun i : Fin (m' + 1) ↦
        (FiniteField.qLinearizedFinEquiv F E hh).symm f'.toLinearMap i ≠ 0).card = 2 := by
      have h0 := FiniteField.card_filter_eq_zero_qLinearizedFinEquiv_symm_comp_qFrobPow
        hh f.toLinearMap r
      have hsum1 : (Finset.univ.filter fun i : Fin (m' + 1) ↦
            (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap i = 0).card +
          (Finset.univ.filter fun i : Fin (m' + 1) ↦
            (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap i ≠ 0).card = m' + 1 := by
        simpa [Finset.card_fin] using Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (m' + 1))))
          (p := fun i : Fin (m' + 1) ↦
            (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap i = 0)
      have hsum2 : (Finset.univ.filter fun i : Fin (m' + 1) ↦
            (FiniteField.qLinearizedFinEquiv F E hh).symm f'.toLinearMap i = 0).card +
          (Finset.univ.filter fun i : Fin (m' + 1) ↦
            (FiniteField.qLinearizedFinEquiv F E hh).symm f'.toLinearMap i ≠ 0).card = m' + 1 := by
        simpa [Finset.card_fin] using Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (m' + 1))))
          (p := fun i : Fin (m' + 1) ↦
            (FiniteField.qLinearizedFinEquiv F E hh).symm f'.toLinearMap i = 0)
      change (Finset.univ.filter fun i : Fin (m' + 1) ↦
          (FiniteField.qLinearizedFinEquiv F E hh).symm f'.toLinearMap i = 0).card =
        (Finset.univ.filter fun i : Fin (m' + 1) ↦
          (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap i = 0).card at h0
      omega
    have hnotsemi' :
        ∀ K : IntermediateField F E, ⊥ < K → ¬ IsSubfieldSemilinear K f'.toLinearMap :=
      fun K hK hsemi ↦ hnotsemi K hK (isSubfieldSemilinear_of_comp_qFrobPow K f.toLinearMap r hsemi)
    have hall := lmTwoNonZeroCoeff_of_coeff_zero_ne_zero hh f' hr hcard' hnotsemi'
    intro k
    rw [coeff_symm_comp_qFrobPow hh f r k]
    exact pow_ne_zero _ (hall _)

end TwoNonZeroCoeff

/-! ### 4. Monomial Consequences for `h = 2` and `h = 3` -/

section MonomialConsequences

/-- If `f : E →ₗ[F] E` has at most one nonzero `q`-linearized coefficient, then `f` is a monomial
endomorphism. -/
theorem isMonomialEndo_of_card_ne_zero_le_one {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [DecidableEq E] [Algebra F E] {h : ℕ}
    (hh : Module.finrank F E = h) (f : E →ₗ[F] E)
    (hcard : (Finset.univ.filter fun i : Fin h ↦
      (FiniteField.qLinearizedFinEquiv F E hh).symm f i ≠ 0).card ≤ 1) :
    IsMonomialEndo (F := F) f := by
  rw [isMonomialEndo_iff]
  set S : Finset (Fin h) :=
    Finset.univ.filter fun i : Fin h ↦ (FiniteField.qLinearizedFinEquiv F E hh).symm f i ≠ 0
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · refine ⟨0, 0, fun x ↦ ?_⟩
    rw [zero_mul, ← FiniteField.qLinearizedFinEquiv_symm_eval hh f x]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : (FiniteField.qLinearizedFinEquiv F E hh).symm f i = 0 := by
      by_contra hne
      have hmem : i ∈ S := by simp [S, hne]
      exact absurd (Finset.card_pos.mpr ⟨i, hmem⟩) (by omega)
    rw [hi, zero_mul]
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
    refine ⟨(FiniteField.qLinearizedFinEquiv F E hh).symm f i₀, i₀.1, fun x ↦ ?_⟩
    rw [← FiniteField.qLinearizedFinEquiv_symm_eval hh f x, Finset.sum_eq_single i₀]
    · intro i _ hii₀
      have hi : (FiniteField.qLinearizedFinEquiv F E hh).symm f i = 0 := by
        by_contra hne
        have hmem : i ∈ S := by simp [S, hne]
        rw [hi₀, Finset.mem_singleton] at hmem
        exact hii₀ hmem
      rw [hi, zero_mul]
    · intro hi₀'
      exact False.elim (hi₀' (Finset.mem_univ i₀))

private theorem not_isSubfieldSemilinear_top_of_card_ne_zero_eq_two {F E : Type*}
    [Field F] [Finite F] [Field E] [Finite E] [DecidableEq E] [Algebra F E] {h : ℕ}
    (hh : Module.finrank F E = h) (f : E →ₗ[F] E)
    (hcard : (Finset.univ.filter fun i : Fin h ↦
      (FiniteField.qLinearizedFinEquiv F E hh).symm f i ≠ 0).card = 2) :
    ¬ IsSubfieldSemilinear (⊤ : IntermediateField F E) f := by
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite E
  rw [isSubfieldSemilinear_iff]
  rintro ⟨σ, hσ⟩
  obtain ⟨r, hr⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F E).2 σ
  have hfrob_pow : ∀ (n : ℕ) (x : E),
      (FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ n) x = x ^ (Fintype.card F ^ n) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ, AlgEquiv.mul_apply, ih, FiniteField.coe_frobeniusAlgEquivOfAlgebraic,
        ← pow_mul, ← pow_succ']
  have hf_eq : ∀ x : E, f x = f 1 * x ^ (Nat.card F ^ r.1) := fun x ↦ by
    have h1 := hσ x trivial 1
    rw [mul_one, ← hr, hfrob_pow r.1 x, ← Nat.card_eq_fintype_card, mul_comm] at h1
    exact h1
  set r' : Fin h := ⟨r.1, hh ▸ r.2⟩
  have hc : (FiniteField.qLinearizedFinEquiv F E hh).symm f = Pi.single r' (f 1) := by
    rw [(FiniteField.qLinearizedFinEquiv F E hh).symm_apply_eq]
    ext x
    rw [FiniteField.qLinearizedFinEquiv_apply, Finset.sum_eq_single r']
    · simp only [Pi.single_eq_same, r']
      exact hf_eq x
    · intro i _ hir'
      simp [Pi.single_eq_of_ne hir']
    · intro hr''
      exact False.elim (hr'' (Finset.mem_univ r'))
  have hle : (Finset.univ.filter fun i : Fin h ↦
      (FiniteField.qLinearizedFinEquiv F E hh).symm f i ≠ 0).card ≤ 1 := by
    rw [hc]
    have hsub : (Finset.univ.filter fun i : Fin h ↦ (Pi.single r' (f 1) : Fin h → E) i ≠ 0) ⊆
        {r'} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_singleton]
      by_contra hir'
      rw [Pi.single_eq_of_ne hir'] at hi
      exact hi rfl
    exact le_trans (Finset.card_le_card hsub) (by simp)
  omega

/-- For `h = 2` and `2 * q ≤ m`, any pair `(f, g)` satisfying `HasPropM m f g` consists of
monomial endomorphisms. -/
theorem hasPropM_isMonomial_of_finrank_eq_two {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {m : ℕ}
    (hh : Module.finrank F E = 2) (hm : 2 * Fintype.card F ≤ m)
    {f g : E ≃ₗ[F] E} (hprop : HasPropM m f g) :
    IsMonomialEndo (F := F) f.toLinearMap ∧ IsMonomialEndo (F := F) g.toLinearMap := by
  classical
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hm' : max (Fintype.card F ^ (2 - 1)) (2 * (Fintype.card F - 1) + 1) ≤ m := by
    rw [max_le_iff]
    constructor
    · simp only [Nat.reduceSub, pow_one]; omega
    · omega
  obtain ⟨heq, hge⟩ := lmAtLeastOneZeroCoeff_sharp hh hm' hprop
  have hsum_f : (Finset.univ.filter fun i : Fin 2 ↦
        (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap i = 0).card +
      (Finset.univ.filter fun i : Fin 2 ↦
        (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap i ≠ 0).card = 2 := by
    simpa [Finset.card_fin] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 2)))
      (p := fun i : Fin 2 ↦ (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap i = 0)
  have hsum_g : (Finset.univ.filter fun i : Fin 2 ↦
        (FiniteField.qLinearizedFinEquiv F E hh).symm g.toLinearMap i = 0).card +
      (Finset.univ.filter fun i : Fin 2 ↦
        (FiniteField.qLinearizedFinEquiv F E hh).symm g.toLinearMap i ≠ 0).card = 2 := by
    simpa [Finset.card_fin] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 2)))
      (p := fun i : Fin 2 ↦ (FiniteField.qLinearizedFinEquiv F E hh).symm g.toLinearMap i = 0)
  exact ⟨isMonomialEndo_of_card_ne_zero_le_one hh f.toLinearMap (by omega),
    isMonomialEndo_of_card_ne_zero_le_one hh g.toLinearMap (by omega)⟩

private theorem isMonomial_left_of_finrank_eq_three {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {m : ℕ}
    (hh : Module.finrank F E = 3) (hm : Fintype.card F ^ 2 ≤ m)
    {f g : E ≃ₗ[F] E} (hprop : HasPropM m f g) :
    IsMonomialEndo (F := F) f.toLinearMap := by
  classical
  let _ := Fintype.ofFinite E
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hm' : max (Fintype.card F ^ (3 - 1)) (3 * (Fintype.card F - 1) + 1) ≤ m := by
    rw [max_le_iff]
    constructor
    · simpa using hm
    · have hsq : 3 * (Fintype.card F - 1) + 1 ≤ Fintype.card F ^ 2 := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hq2
        rw [hk]
        have : 3 * (2 + k - 1) + 1 = 3 * k + 4 := by omega
        rw [this]
        nlinarith
      exact le_trans hsq hm
  have ⟨_, hf_ge1⟩ := lmAtLeastOneZeroCoeff_sharp hh hm' hprop
  have ⟨_, hfinv_ge1⟩ := lmAtLeastOneZeroCoeff_sharp hh hm' hprop.inv_left
  have hsum_f : (Finset.univ.filter fun i : Fin 3 ↦
        (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap i = 0).card +
      (Finset.univ.filter fun i : Fin 3 ↦
        (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap i ≠ 0).card = 3 := by
    simpa [Finset.card_fin] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 3)))
      (p := fun i : Fin 3 ↦ (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap i = 0)
  refine isMonomialEndo_of_card_ne_zero_le_one hh f.toLinearMap ?_
  by_contra hgt
  have hcard2 : (Finset.univ.filter fun i : Fin 3 ↦
      (FiniteField.qLinearizedFinEquiv F E hh).symm f.toLinearMap i ≠ 0).card = 2 := by omega
  have hnotsemi :
      ∀ K : IntermediateField F E, ⊥ < K → ¬ IsSubfieldSemilinear K f.toLinearMap := by
    intro K hK
    have hdvd : Module.finrank F K ∣ 3 := by
      have := Module.finrank_mul_finrank F K E
      rw [hh] at this
      exact ⟨Module.finrank K E, this.symm⟩
    have hgt1 : 1 < Module.finrank F K := by
      have hne : K ≠ ⊥ := ne_of_gt hK
      have hpos : 0 < Module.finrank F K := Module.finrank_pos
      have hne1 : Module.finrank F K ≠ 1 := fun h1 ↦ hne (by
        rw [IntermediateField.eq_iff_finrank_eq, IntermediateField.finrank_bot]
        exact h1)
      omega
    have hK3 : Module.finrank F K = 3 := by
      rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
      · omega
      · exact h3
    have hKtop : K = ⊤ := by
      rw [IntermediateField.eq_iff_finrank_eq,
        IntermediateField.topEquiv.toLinearEquiv.finrank_eq, hh, hK3]
    rw [hKtop]
    exact not_isSubfieldSemilinear_top_of_card_ne_zero_eq_two hh f.toLinearMap hcard2
  have hall := lmTwoNonZeroCoeff hh f hcard2 hnotsemi
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega :
    0 < (Finset.univ.filter fun i : Fin 3 ↦
      (FiniteField.qLinearizedFinEquiv F E hh).symm f.symm.toLinearMap i = 0).card)
  exact hall k (Finset.mem_filter.mp hk).2

/-- For `h = 3` and `q^2 ≤ m`, any pair `(f, g)` satisfying `HasPropM m f g` consists of
monomial endomorphisms. -/
theorem hasPropM_isMonomial_of_finrank_eq_three {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {m : ℕ}
    (hh : Module.finrank F E = 3) (hm : Fintype.card F ^ 2 ≤ m)
    {f g : E ≃ₗ[F] E} (hprop : HasPropM m f g) :
    IsMonomialEndo (F := F) f.toLinearMap ∧ IsMonomialEndo (F := F) g.toLinearMap :=
  ⟨isMonomial_left_of_finrank_eq_three hh hm hprop,
    isMonomial_left_of_finrank_eq_three hh hm hprop.symm⟩

end MonomialConsequences

end Papers.arxiv_2209_09767
