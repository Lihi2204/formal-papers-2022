module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir S. Gerdjikov, Georgi G. Grahovski,
   Alexander A. Stefanov, "Real Hamiltonian forms of affine Toda field theories: spectral
   aspects", arXiv:2205.03844 (v1), https://arxiv.org/abs/2205.03844, DOI:
   https://doi.org/10.1134/S0040577922080037. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03844.RealHamiltonianForm
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coxeter Spectral Theory of Affine Toda Lax Operators (`\label{sec:2.3}`)

This module formalizes Sections 4.1--4.2 of Gerdjikov, Grahovski, and Stefanov
(`arXiv:2205.03844v1`):

1. **Coxeter root of unity and character eigenvector**: `\label{eq:Cox0}`, `\label{eq:Cox3}`,
   `\label{eq:CoxL}`, `\label{eq:vg}`, `\label{eq:CoxtL}`, together with concrete `A₁⁽¹⁾`
   (`sl₂(ℂ)`) and `A₂⁽¹⁾` (`sl₃(ℂ)`) adjoint Coxeter witnesses.
2. **Continuous spectrum rays, sectors, and ray-real root subsets**: `spectralRayAngle`,
   `spectralHalfRay`, `spectralFullRay`, `spectralSector`, `isRayRealRoot`, `isRayRealRoot_neg`,
   and `bipartiteCoxeterPlane_rayReal_iff` (`\label{eq:l-nu}`, `\label{eq:del10}`,
   `\label{eq:del01}`).
3. **Bipartite Coxeter plane vectors, similarity transform, and dressing**:
   `exists_coxeterPlane_vector`, `bipartiteCoxeterPlane_of_cartanEigen`, `similarity_lax_eq`,
   and `dressing_differential_iff` (`\label{eq:Ltil}`, `\label{eq:LtL}`, `\label{eq:calL}`).

## Source correspondence

In `main.tex` (Sections 4.1--4.2):

* `\label{eq:Cox0}`, `\label{eq:Cox3}`, `\label{eq:CoxL}`: `coxeterPrimitiveRoot`,
  `IsCoxeterAdjointElement`, `coxeter_conj_todaLaxJ₀`, `coxeter_conj_todaCartanElement`,
  `coxeter_conj_todaLaxOperator`, `sl2_isCoxeterAdjointElement`, `sl3_isCoxeterAdjointElement`.
* `\label{eq:CoxtL}`, `\label{eq:vg}`: `coxeterCharacterVector`,
  `coxeterCharacterVector_eigenvector`, `exists_coxeterPlane_vector`,
  `exists_coxeterPlane_vector_of_character`, `bipartiteCoxeterPlane_of_cartanEigen`.
* `\label{eq:l-nu}`, `\label{eq:del10}`, `\label{eq:del01}`: `spectralRayAngle`,
  `spectralHalfRay`, `spectralFullRay`, `spectralSector`, `isRayRealRoot`, `isRayRealRoot_neg`,
  `isRayRealRoot_period_two`, `bipartiteCoxeterPlane_rayReal_iff`.
* `\label{eq:Ltil}`, `\label{eq:LtL}`, `\label{eq:calL}`: `similarity_lax_eq`,
  `hasEntryDerivAt_exp_smul`, `dressing_differential_iff`.

## Notes

* `\label{eq:l-nu}` omits `\pi` in the upper sector bound `\nu / h_g` and uses 1-based `\nu`
  in contrast to 0-based `\nu` in `\label{eq:58}` and `\label{eq:del10}`; we use 0-based rays
  `arg(λ) = π ν / h` and sectors `π ν / h ≤ arg(λ) ≤ π (ν + 1) / h` (see `Errata.lean`).
* In `\label{eq:calL}`, the transformed Lax operator `\mathcal{L}` uses the Weyl-group
  realization `\tilde{C}_g` rather than the Cartan-torus realization `C_g` (writing `C_g` without
  a tilde is a minor notation slip), and `Q_x` lies in the `1`-eigenspace of `\tilde{C}_g`
  (whereas `\omega^{-s}`-weighting as in `\label{eq:vg}` projects onto the `\omega`-eigenspace).
-/

public section

namespace Papers.arxiv_2205_03844

open Matrix BigOperators

/-! ### Primitive Coxeter Root of Unity, Half-Root, and Character Eigenvector -/

private lemma star_exp_div_nat (a : ℝ) (h : ℕ) :
    star (Complex.exp ((a : ℂ) * Complex.I / (h : ℂ))) =
      (Complex.exp ((a : ℂ) * Complex.I / (h : ℂ)))⁻¹ := by
  rw [← Complex.exp_neg, Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]; ring

/-- Primitive `h`-th root of unity `ω = exp(2πi / h)` (`\label{eq:Cox0}`, `\label{eq:Cox3}`). -/
noncomputable def coxeterPrimitiveRoot (h : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (h : ℂ))
theorem coxeterPrimitiveRoot_def (h : ℕ) :
    coxeterPrimitiveRoot h = Complex.exp (2 * Real.pi * Complex.I / (h : ℂ)) := by rfl
theorem coxeterPrimitiveRoot_pow {h : ℕ} (hh : 0 < h) : coxeterPrimitiveRoot h ^ h = 1 := by
  rw [coxeterPrimitiveRoot_def, ← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2; field_simp [Nat.cast_ne_zero.mpr hh.ne']
theorem coxeterPrimitiveRoot_ne_one {h : ℕ} (hh : 1 < h) : coxeterPrimitiveRoot h ≠ 1 := by
  rw [coxeterPrimitiveRoot_def, ne_eq, Complex.exp_eq_one_iff]; rintro ⟨n, hn⟩
  have hm := congrArg (· * (h : ℂ)) hn
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))] at hm
  have hnh : n * (h : ℤ) = 1 := Int.cast_injective (α := ℂ) (mul_right_cancel₀
    (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 : ℂ) * Real.pi * Complex.I ≠ 0)
    (by push_cast; linear_combination -hm))
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hnh with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
@[simp] theorem coxeterPrimitiveRoot_mul_inv (h : ℕ) :
    coxeterPrimitiveRoot h * (coxeterPrimitiveRoot h)⁻¹ = 1 :=
  coxeterPrimitiveRoot_def h ▸ mul_inv_cancel₀ (Complex.exp_ne_zero _)
@[simp] theorem coxeterPrimitiveRoot_inv_mul (h : ℕ) :
    (coxeterPrimitiveRoot h)⁻¹ * coxeterPrimitiveRoot h = 1 :=
  coxeterPrimitiveRoot_def h ▸ inv_mul_cancel₀ (Complex.exp_ne_zero _)

/-- Half-angle Coxeter root `ζ = exp(πi / h)` satisfying `ζ² = ω`. -/
noncomputable def coxeterHalfRoot (h : ℕ) : ℂ := Complex.exp (Real.pi * Complex.I / (h : ℂ))
theorem coxeterHalfRoot_def (h : ℕ) :
    coxeterHalfRoot h = Complex.exp (Real.pi * Complex.I / (h : ℂ)) := by rfl
@[simp] theorem coxeterHalfRoot_mul_inv (h : ℕ) : coxeterHalfRoot h * (coxeterHalfRoot h)⁻¹ = 1 :=
  coxeterHalfRoot_def h ▸ mul_inv_cancel₀ (Complex.exp_ne_zero _)
@[simp] theorem coxeterHalfRoot_inv_mul (h : ℕ) : (coxeterHalfRoot h)⁻¹ * coxeterHalfRoot h = 1 :=
  coxeterHalfRoot_def h ▸ inv_mul_cancel₀ (Complex.exp_ne_zero _)
theorem coxeterHalfRoot_sq (h : ℕ) : coxeterHalfRoot h ^ 2 = coxeterPrimitiveRoot h := by
  rw [coxeterHalfRoot_def, coxeterPrimitiveRoot_def, ← Complex.exp_nat_mul]; congr 1
  push_cast; ring
theorem star_coxeterHalfRoot (h : ℕ) : star (coxeterHalfRoot h) = (coxeterHalfRoot h)⁻¹ :=
  coxeterHalfRoot_def h ▸ star_exp_div_nat Real.pi h
private lemma star_coxeterPrimitiveRoot (h : ℕ) :
    star (coxeterPrimitiveRoot h) = (coxeterPrimitiveRoot h)⁻¹ := by
  rw [← coxeterHalfRoot_sq, star_pow, star_coxeterHalfRoot, inv_pow]
theorem coxeterHalfRoot_add_inv (h : ℕ) :
    coxeterHalfRoot h + (coxeterHalfRoot h)⁻¹ = (2 * Real.cos (Real.pi / (h : ℝ)) : ℂ) := by
  rw [coxeterHalfRoot_def, show Real.pi * Complex.I / (h : ℂ) = ((Real.pi / (h : ℝ) : ℝ) : ℂ) *
    Complex.I by push_cast; ring, ← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg,
    Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring

/-- **Weighted character projection (`\label{eq:vg}`):** `∑ ω^{-s} C^s(\vec{v}_g)`. -/
noncomputable def coxeterCharacterVector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (h : ℕ) (C : V →ₗ[ℂ] V) (vg : V) : V :=
  ∑ s ∈ Finset.range h, ((coxeterPrimitiveRoot h)⁻¹ ^ s) • ((C ^ s) vg)
theorem coxeterCharacterVector_def {V : Type*} [AddCommGroup V] [Module ℂ V]
    (h : ℕ) (C : V →ₗ[ℂ] V) (vg : V) : coxeterCharacterVector h C vg =
      ∑ s ∈ Finset.range h, ((coxeterPrimitiveRoot h)⁻¹ ^ s) • ((C ^ s) vg) := by rfl
/-- **Coxeter eigenvector theorem (`\label{eq:CoxtL}`, `\label{eq:vg}`).** -/
theorem coxeterCharacterVector_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V]
    {h : ℕ} (hh : 0 < h) {C : V →ₗ[ℂ] V} (hCh : C ^ h = LinearMap.id) (vg : V) :
    C (coxeterCharacterVector h C vg) =
      coxeterPrimitiveRoot h • coxeterCharacterVector h C vg := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  rw [coxeterCharacterVector_def, map_sum, Finset.smul_sum]; simp_rw [map_smul, smul_smul]
  simp_rw [show ∀ s, (coxeterPrimitiveRoot (m + 1))⁻¹ ^ s • C ((C ^ s) vg) = coxeterPrimitiveRoot
    (m + 1) • ((coxeterPrimitiveRoot (m + 1))⁻¹ ^ (s + 1) • ((C ^ (s + 1)) vg)) from fun s ↦ by
    rw [smul_smul, pow_succ', ← mul_assoc, coxeterPrimitiveRoot_mul_inv, one_mul, pow_succ',
      mul_apply_eq_comp], ← Finset.smul_sum]
  rw [Finset.sum_range_succ, Finset.sum_range_succ', show (coxeterPrimitiveRoot (m + 1))⁻¹ ^
    (m + 1) • ((C ^ (m + 1)) vg) = vg by
      rw [hCh, LinearMap.id_apply, inv_pow, coxeterPrimitiveRoot_pow m.succ_pos, inv_one, one_smul]]
  simp only [pow_zero, one_apply_eq_self, mul_one, smul_add, Finset.smul_sum, smul_smul, add_comm]

/-! ### Adjoint `ℤ_h` Symmetry and `sl₂`/`sl₃` Witnesses -/

/-- Invertible `C_g ∈ GL_N(ℂ)` realizing Coxeter symmetry (`\label{eq:Cox0}`, `\label{eq:Cox3}`). -/
structure IsCoxeterAdjointElement {r N : ℕ} (d : AdmissibleRootDatum r)
    (G : ExtendedChevalleyGenerators d N) (h : ℕ) (Cg : Matrix (Fin N) (Fin N) ℂ) : Prop where
  isUnit : IsUnit Cg
  conj_H : ∀ i : Fin r, Cg * G.H i * Cg⁻¹ = G.H i
  conj_E : ∀ j : Fin (r + 1), Cg * G.E j * Cg⁻¹ = coxeterPrimitiveRoot h • G.E j

section LaxSymmetry
variable {r N h : ℕ} {d : AdmissibleRootDatum r} {G : ExtendedChevalleyGenerators d N}
  {Cg : Matrix (Fin N) (Fin N) ℂ}
theorem coxeter_conj_todaLaxJ₀ (hCg : IsCoxeterAdjointElement d G h Cg) :
    Cg * todaLaxJ₀ G * Cg⁻¹ = coxeterPrimitiveRoot h • todaLaxJ₀ G := by
  rw [todaLaxJ₀_def]; simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ hCg.conj_E j
theorem coxeter_conj_todaCartanElement (hCg : IsCoxeterAdjointElement d G h Cg) (w : Fin r → ℂ) :
    Cg * todaCartanElement G w * Cg⁻¹ = todaCartanElement G w := by
  rw [todaCartanElement_def]; simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, hCg.conj_H i]
theorem coxeter_conj_todaLaxOperator (hCg : IsCoxeterAdjointElement d G h Cg) (w : Fin r → ℂ)
    (lam : ℂ) : Cg * (todaCartanElement G w - lam • todaLaxJ₀ G) * Cg⁻¹ =
      todaCartanElement G w - (coxeterPrimitiveRoot h * lam) • todaLaxJ₀ G := by
  rw [Matrix.mul_sub, Matrix.sub_mul, coxeter_conj_todaCartanElement hCg, Matrix.mul_smul,
    Matrix.smul_mul, coxeter_conj_todaLaxJ₀ hCg, smul_smul, mul_comm]
end LaxSymmetry

/-- Adjoint Coxeter matrix `C_{sl₂} = diag(1, -1)` for `A₁⁽¹⁾` (`h = 2`). -/
def sl2CoxeterElement : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
theorem sl2CoxeterElement_def : sl2CoxeterElement = !![1, 0; 0, -1] := by rfl
theorem sl2_isCoxeterAdjointElement :
    IsCoxeterAdjointElement sl2AdmissibleRootDatum sl2ChevalleyGenerators 2 sl2CoxeterElement := by
  have hsq : sl2CoxeterElement * sl2CoxeterElement = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [sl2CoxeterElement]
  refine ⟨⟨⟨sl2CoxeterElement, sl2CoxeterElement, hsq, hsq⟩, rfl⟩, fun i ↦ ?_, fun j ↦ ?_⟩
  · obtain rfl := Subsingleton.elim i 0
    rw [Matrix.inv_eq_right_inv hsq, sl2ChevalleyGenerators_H]
    ext a b; fin_cases a <;> fin_cases b <;> simp [sl2CoxeterElement]
  · rw [Matrix.inv_eq_right_inv hsq, sl2ChevalleyGenerators_E, show coxeterPrimitiveRoot 2 = -1 by
      rw [coxeterPrimitiveRoot_def]; convert Complex.exp_pi_mul_I using 2; push_cast; ring]
    fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [sl2CoxeterElement]

/-- Admissible root datum of `A₂⁽¹⁾` (`sl₃(ℂ)`). -/
noncomputable def sl3AdmissibleRootDatum : AdmissibleRootDatum 2 where
  simpleRoots k := if k = 0 then EuclideanSpace.single 0 (Real.sqrt 2)
    else EuclideanSpace.single 0 (-(1 / Real.sqrt 2)) + EuclideanSpace.single 1 (Real.sqrt (3 / 2))
  minimalRoot :=
    EuclideanSpace.single 0 (-(1 / Real.sqrt 2)) - EuclideanSpace.single 1 (Real.sqrt (3 / 2))
  marks _ := 1; marks_pos _ := zero_lt_one
  minimalRoot_eq := by
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    ext i; fin_cases i <;> simp [Fin.sum_univ_two, EuclideanSpace.single]; field_simp; linarith
private lemma sl3_inner_extRoot (j : Fin 3) (i : Fin 2) :
    inner ℝ (sl3AdmissibleRootDatum.extRoot j) (sl3AdmissibleRootDatum.simpleRoots i) =
      if j = 0 then -1 else if i = 0 then (if j = 1 then 2 else -1)
      else (if j = 1 then -1 else 2) := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h3 : Real.sqrt 3 / Real.sqrt 2 * (Real.sqrt 3 / Real.sqrt 2) = 3 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt (by norm_num)]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, mul_comm]; cases j using Fin.cases with
  | zero => rw [AdmissibleRootDatum.extRoot_zero]; fin_cases i <;>
      simp [sl3AdmissibleRootDatum, EuclideanSpace.single]; linarith
  | succ k => rw [AdmissibleRootDatum.extRoot_succ]; fin_cases k <;> fin_cases i <;>
      simp [sl3AdmissibleRootDatum, EuclideanSpace.single]; linarith

private def sl3HInt : Fin 2 → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => Matrix.of ![![1, 0, 0], ![0, -1, 0], ![0, 0, 0]]
  | 1 => Matrix.of ![![0, 0, 0], ![0, 1, 0], ![0, 0, -1]]
private def sl3EInt : Fin 3 → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => Matrix.of ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]]
  | 1 => Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]]
  | 2 => Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]]
private lemma sl3_map_comm (A B : Matrix (Fin 3) (Fin 3) ℤ) :
    adCommutator ((Int.castRingHom ℂ).mapMatrix A) ((Int.castRingHom ℂ).mapMatrix B) =
      (Int.castRingHom ℂ).mapMatrix (adCommutator A B) := by
  simp only [adCommutator_apply, map_sub, map_mul]
private lemma sl3_map_zsmul (c : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (Int.castRingHom ℂ).mapMatrix (c • M) = (c : ℂ) • (Int.castRingHom ℂ).mapMatrix M := by
  ext a b; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul, map_mul, eq_intCast]

/-- Concrete `3 × 3` Chevalley--Weyl generators for `A₂⁽¹⁾` (`sl₃(ℂ)`). -/
noncomputable def sl3ChevalleyGenerators :
    ExtendedChevalleyGenerators sl3AdmissibleRootDatum 3 where
  H i := (Int.castRingHom ℂ).mapMatrix (sl3HInt i)
  E j := (Int.castRingHom ℂ).mapMatrix (sl3EInt j)
  F j := (Int.castRingHom ℂ).mapMatrix (sl3EInt j)ᵀ
  H_linearIndependent := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    fin_cases i <;> [simpa [sl3HInt, Fin.sum_univ_two] using congrFun (congrFun hg 0) 0;
      simpa [sl3HInt, Fin.sum_univ_two] using congrFun (congrFun hg 2) 2]
  bracket_H_E i j := by
    rw [sl3_inner_extRoot, sl3_map_comm, show adCommutator (sl3HInt i) (sl3EInt j) =
      (if j = 0 then (-1 : ℤ) else if i = 0 then (if j = 1 then 2 else -1) else
        (if j = 1 then -1 else 2)) • sl3EInt j by
      rw [adCommutator_apply]; fin_cases i <;> fin_cases j <;> decide, sl3_map_zsmul]
    fin_cases i <;> fin_cases j <;> simp
  bracket_H_F i j := by
    rw [sl3_inner_extRoot, sl3_map_comm, show adCommutator (sl3HInt i) (sl3EInt j)ᵀ =
      -(if j = 0 then (-1 : ℤ) else if i = 0 then (if j = 1 then 2 else -1) else
        (if j = 1 then -1 else 2)) • (sl3EInt j)ᵀ by
      rw [adCommutator_apply]; fin_cases i <;> fin_cases j <;> decide, sl3_map_zsmul]
    fin_cases i <;> fin_cases j <;> simp
  bracket_E_F j l := by
    rw [sl3_map_comm, show adCommutator (sl3EInt j) (sl3EInt l)ᵀ = if j = l then
      Fin.cases (-(sl3HInt 0 + sl3HInt 1)) sl3HInt j else 0 by
      rw [adCommutator_apply]; fin_cases j <;> fin_cases l <;> decide]
    cases j using Fin.cases <;> cases l using Fin.cases
    · ext a b; simp [sl3AdmissibleRootDatum, Fin.sum_univ_two]
    · rename_i k; fin_cases k <;> ext a b <;> simp
    · rename_i k; fin_cases k <;> ext a b <;> simp
    · rename_i j' l'; simp only [Fin.succ_inj, Fin.cases_succ]
      fin_cases j' <;> fin_cases l' <;> ext a b <;> simp [sl3AdmissibleRootDatum]

/-- Adjoint Coxeter matrix `diag(1, ω⁻¹, ω)` for `A₂⁽¹⁾` (`h = 3`). -/
noncomputable def sl3CoxeterElement : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, (coxeterPrimitiveRoot 3)⁻¹, coxeterPrimitiveRoot 3]
theorem sl3CoxeterElement_def :
    sl3CoxeterElement = Matrix.diagonal ![1, (coxeterPrimitiveRoot 3)⁻¹, coxeterPrimitiveRoot 3] :=
  by rfl
theorem sl3_isCoxeterAdjointElement :
    IsCoxeterAdjointElement sl3AdmissibleRootDatum sl3ChevalleyGenerators 3 sl3CoxeterElement := by
  let invC := Matrix.diagonal ![1, coxeterPrimitiveRoot 3, (coxeterPrimitiveRoot 3)⁻¹]
  have hm (u v : Fin 3 → ℂ) (h : ∀ k, u k * v k = 1) : Matrix.diagonal u * Matrix.diagonal v = 1 :=
    by rw [Matrix.diagonal_mul_diagonal]; ext a b; fin_cases a <;> fin_cases b <;> simp [h]
  have h1 : sl3CoxeterElement * invC = 1 := hm _ _ fun k ↦ by fin_cases k <;> simp
  refine ⟨⟨⟨sl3CoxeterElement, invC, h1, hm _ _ fun k ↦ by fin_cases k <;> simp⟩, rfl⟩,
    fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [Matrix.inv_eq_right_inv h1, sl3CoxeterElement]; fin_cases i <;> ext a b <;>
      fin_cases a <;> fin_cases b <;> simp [invC, sl3ChevalleyGenerators, sl3HInt]
  · have hinv_sq : (coxeterPrimitiveRoot 3)⁻¹ ^ 2 = coxeterPrimitiveRoot 3 := by
      field_simp [coxeterPrimitiveRoot_def 3 ▸ Complex.exp_ne_zero _]
      exact (coxeterPrimitiveRoot_pow (by norm_num : 0 < 3)).symm
    rw [Matrix.inv_eq_right_inv h1, sl3CoxeterElement]; fin_cases j <;> ext a b <;>
      fin_cases a <;> fin_cases b <;> simp [invC, sl3ChevalleyGenerators, sl3EInt, ← sq, hinv_sq]

/-! ### Continuous Spectrum Rays `l_ν`, Sectors `Ω_ν`, and Ray-Real Root Subsets `δ_0, δ_1` -/

/-- Angle `π ν / h` of the `ν`-th continuous spectrum ray `l_ν` (`\label{eq:l-nu}`). -/
noncomputable def spectralRayAngle (h ν : ℕ) : ℝ := Real.pi * (ν : ℝ) / (h : ℝ)
theorem spectralRayAngle_def (h ν : ℕ) :
    spectralRayAngle h ν = Real.pi * (ν : ℝ) / (h : ℝ) := by rfl
/-- Half-ray `l_ν = {r exp(i π ν / h) | r ≥ 0}` in the `λ`-plane (`\label{eq:l-nu}`). -/
def spectralHalfRay (h ν : ℕ) : Set ℂ :=
  {z : ℂ | ∃ r : ℝ, 0 ≤ r ∧ z = (r : ℂ) * Complex.exp ((spectralRayAngle h ν : ℂ) * Complex.I)}
theorem spectralHalfRay_def (h ν : ℕ) : spectralHalfRay h ν = {z : ℂ |
    ∃ r : ℝ, 0 ≤ r ∧ z = (r : ℂ) * Complex.exp ((spectralRayAngle h ν : ℂ) * Complex.I)} := by rfl
/-- Full line `ℝ · exp(i π ν / h)` containing the rays `l_ν` and `l_{ν + h}`. -/
def spectralFullRay (h ν : ℕ) : Set ℂ :=
  {(r : ℂ) * Complex.exp ((spectralRayAngle h ν : ℂ) * Complex.I) | r : ℝ}
theorem spectralFullRay_def (h ν : ℕ) : spectralFullRay h ν =
    {(r : ℂ) * Complex.exp ((spectralRayAngle h ν : ℂ) * Complex.I) | r : ℝ} := by rfl
/-- Closed sector `Ω_ν` between `l_ν` and `l_{ν + 1}` (`\label{eq:l-nu}`). -/
def spectralSector (h ν : ℕ) : Set ℂ :=
  {z : ℂ | ∃ r θ : ℝ, 0 ≤ r ∧ spectralRayAngle h ν ≤ θ ∧ θ ≤ spectralRayAngle h (ν + 1) ∧
    z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)}
theorem spectralSector_def (h ν : ℕ) : spectralSector h ν = {z : ℂ | ∃ r θ : ℝ,
    0 ≤ r ∧ spectralRayAngle h ν ≤ θ ∧ θ ≤ spectralRayAngle h (ν + 1) ∧
      z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)} := by rfl

theorem spectralHalfRay_subset_spectralFullRay (h ν : ℕ) :
    spectralHalfRay h ν ⊆ spectralFullRay h ν := by
  rw [spectralHalfRay_def, spectralFullRay_def]; rintro z ⟨r, _, rfl⟩; exact ⟨r, rfl⟩
theorem spectralHalfRay_subset_spectralSector_right (h ν : ℕ) :
    spectralHalfRay h ν ⊆ spectralSector h ν := by
  rw [spectralHalfRay_def, spectralSector_def]; rintro z ⟨r, hr, rfl⟩
  refine ⟨r, spectralRayAngle h ν, hr, le_rfl, ?_, rfl⟩
  rw [spectralRayAngle_def, spectralRayAngle_def]
  by_cases hh : h = 0; · subst hh; simp
  · exact div_le_div_of_nonneg_right (by push_cast; nlinarith [Real.pi_pos]) (Nat.cast_nonneg h)
theorem spectralHalfRay_subset_spectralSector_left {h : ℕ} (hh : 0 < h) (ν : ℕ) (hν : ν < 2 * h) :
    spectralHalfRay h ν ⊆ spectralSector h ((ν + 2 * h - 1) % (2 * h)) := by
  rw [spectralHalfRay_def, spectralSector_def]; rintro z ⟨r, hr, rfl⟩
  have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  rcases Nat.eq_zero_or_pos ν with rfl | hνpos
  · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 2 * h - 1 < 2 * h)]
    refine ⟨r, 2 * Real.pi, hr, ?_, ?_, by simp [spectralRayAngle_def, Complex.exp_two_pi_mul_I]⟩
    · rw [spectralRayAngle_def, div_le_iff₀ hhpos]
      have : ((2 * h - 1 : ℕ) : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast (by omega : _ ≤ _)
      nlinarith [Real.pi_pos]
    · rw [spectralRayAngle_def, le_div_iff₀ hhpos, show 2 * h - 1 + 1 = 2 * h by omega]
      push_cast; ring_nf; rfl
  · obtain ⟨ν', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hνpos.ne'
    rw [show ν' + 1 + 2 * h - 1 = ν' + 2 * h by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    refine ⟨r, spectralRayAngle h (ν' + 1), hr, ?_, le_rfl, rfl⟩
    rw [spectralRayAngle_def, spectralRayAngle_def]
    exact div_le_div_of_nonneg_right (by push_cast; nlinarith [Real.pi_pos]) hhpos.le

/-- Ray-real root membership `α ∈ δ_ν` (`\label{eq:del10}`): `Im(exp(i π ν / h) vg(α)) = 0`. -/
def isRayRealRoot {r : ℕ} (h ν : ℕ)
    (vg : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℂ) (α : EuclideanSpace ℝ (Fin r)) : Prop :=
  (Complex.exp ((spectralRayAngle h ν : ℂ) * Complex.I) * vg α).im = 0
theorem isRayRealRoot_def {r : ℕ} (h ν : ℕ) (vg : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℂ)
    (α : EuclideanSpace ℝ (Fin r)) : isRayRealRoot h ν vg α =
      ((Complex.exp ((spectralRayAngle h ν : ℂ) * Complex.I) * vg α).im = 0) := by rfl
theorem isRayRealRoot_iff_forall_halfRay {r : ℕ} (h ν : ℕ)
    (vg : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℂ) (α : EuclideanSpace ℝ (Fin r)) :
    isRayRealRoot h ν vg α ↔ ∀ lam ∈ spectralHalfRay h ν, (lam * vg α).im = 0 := by
  rw [isRayRealRoot_def, spectralHalfRay_def]; constructor
  · rintro hreal lam ⟨s, _, rfl⟩
    rw [mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hreal]; ring
  · exact fun hall ↦ hall _ ⟨1, zero_le_one, by simp⟩
theorem isRayRealRoot_period_two {r h : ℕ} (hh : 0 < h) (ν : ℕ)
    (C : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r))
    (vg : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℂ)
    (hvg : ∀ α, vg (C α) = coxeterPrimitiveRoot h * vg α) (α : EuclideanSpace ℝ (Fin r)) :
    isRayRealRoot h (ν + 2) vg α ↔ isRayRealRoot h ν vg (C α) := by
  rw [isRayRealRoot_def, isRayRealRoot_def, hvg α, show Complex.exp ((spectralRayAngle h
      (ν + 2) : ℂ) * Complex.I) = Complex.exp ((spectralRayAngle h ν : ℂ) * Complex.I) *
      coxeterPrimitiveRoot h by
    rw [coxeterPrimitiveRoot_def, ← Complex.exp_add, spectralRayAngle_def, spectralRayAngle_def]
    congr 1; push_cast; field_simp [Nat.cast_ne_zero.mpr hh.ne'], mul_assoc]
/-- Sign symmetry of ray-real root membership: `α ∈ δ_ν` iff `-α ∈ δ_ν`. -/
theorem isRayRealRoot_neg {r : ℕ} (h ν : ℕ)
    (vg : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℂ) (α : EuclideanSpace ℝ (Fin r)) :
    isRayRealRoot h ν vg (-α) ↔ isRayRealRoot h ν vg α := by
  rw [isRayRealRoot_def, isRayRealRoot_def, map_neg, mul_neg, Complex.neg_im, neg_eq_zero]

/-! ### Complexified Operators, Pairings, and Coxeter Plane Eigenvectors -/

/-- `ℂ`-linear extension of a real operator on `EuclideanSpace ℝ (Fin r)` to `Fin r → ℂ`. -/
noncomputable def complexifyLinearMap {r : ℕ}
    (T : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)) :
    (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ) where
  toFun v i := ∑ j : Fin r, ((T (EuclideanSpace.single j 1)).ofLp i : ℂ) * v j
  map_add' _ _ := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext i; simp [Finset.mul_sum, mul_left_comm]
theorem complexifyLinearMap_apply {r : ℕ}
    (T : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)) (v : Fin r → ℂ) (i : Fin r) :
    complexifyLinearMap T v i = ∑ j, ((T (EuclideanSpace.single j 1)).ofLp i : ℂ) * v j := by rfl
theorem complexifyLinearMap_id {r : ℕ} :
    complexifyLinearMap (LinearMap.id : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] _) = LinearMap.id := by
  ext v i; simp [complexifyLinearMap_apply, EuclideanSpace.single, Pi.single_apply]
  split_ifs <;> simp
theorem complexifyLinearMap_comp {r : ℕ}
    (T₁ T₂ : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)) :
    complexifyLinearMap (T₁.comp T₂) = (complexifyLinearMap T₁).comp (complexifyLinearMap T₂) := by
  ext v i; simp only [LinearMap.comp_apply, complexifyLinearMap_apply]
  have hc : ∀ j : Fin r, (T₁ (T₂ (EuclideanSpace.single j (1 : ℝ)))).ofLp i = ∑ k,
      (T₂ (EuclideanSpace.single j 1)).ofLp k * (T₁ (EuclideanSpace.single k 1)).ofLp i := by
    intro j
    have heq : T₂ (EuclideanSpace.single j (1 : ℝ)) = ∑ k, (T₂ (EuclideanSpace.single j 1)).ofLp k •
        EuclideanSpace.single k (1 : ℝ) := by ext m; simp [EuclideanSpace.single, Pi.single_apply]
    (conv_lhs => rw [heq, map_sum]); simp [map_smul, mul_comm]
  simp_rw [hc, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
theorem complexifyLinearMap_pow {r : ℕ}
    (T : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)) (n : ℕ) :
    complexifyLinearMap (T ^ n) = (complexifyLinearMap T) ^ n := by
  induction n with | zero => exact complexifyLinearMap_id | succ _ ih =>
    rw [pow_succ, pow_succ]; exact (complexifyLinearMap_comp _ T).trans (by rw [ih]; rfl)
theorem complexifyLinearMap_star {r : ℕ}
    (T : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)) (v : Fin r → ℂ) :
    complexifyLinearMap T (star v) = star (complexifyLinearMap T v) := by
  ext i; simp [complexifyLinearMap_apply]

/-- Complexified Euclidean pairing `α ↦ ∑ c, α_c v_c` for `v : Fin r → ℂ`. -/
noncomputable def realPairing {r : ℕ} (v : Fin r → ℂ) : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℂ where
  toFun α := ∑ c : Fin r, (α.ofLp c : ℂ) * v c
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum, mul_assoc]
theorem realPairing_def {r : ℕ} (v : Fin r → ℂ) (α : EuclideanSpace ℝ (Fin r)) :
    realPairing v α = ∑ c : Fin r, (α.ofLp c : ℂ) * v c := by rfl
private lemma realPairing_neg {r : ℕ} (v : Fin r → ℂ) (α : EuclideanSpace ℝ (Fin r)) :
    realPairing (-v) α = -realPairing v α := by simp [realPairing_def, Finset.sum_neg_distrib]
private lemma realPairing_star {r : ℕ} (v : Fin r → ℂ) (α : EuclideanSpace ℝ (Fin r)) :
    realPairing (star v) α = star (realPairing v α) := by simp [realPairing_def]
theorem realPairing_complexify_orthogonal {r : ℕ}
    {T : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)}
    (hT : ∀ x y, inner ℝ (T x) (T y) = inner ℝ x y) (v : Fin r → ℂ)
    (α : EuclideanSpace ℝ (Fin r)) :
    realPairing (complexifyLinearMap T v) (T α) = realPairing v α := by
  rw [realPairing_def, realPairing_def]; simp_rw [complexifyLinearMap_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hi : ∑ i, ((T α).ofLp i : ℂ) * ((T (EuclideanSpace.single j 1)).ofLp i : ℂ) =
      (α.ofLp j : ℂ) := by
    have h := hT α (EuclideanSpace.single j 1)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.inner_single_right] at h
    exact_mod_cast (by simpa [mul_comm] using h :
      ∑ i, (T α).ofLp i * (T (EuclideanSpace.single j 1)).ofLp i = α.ofLp j)
  simp_rw [← mul_assoc, ← Finset.sum_mul, hi]

/-- **Coxeter plane eigenvector construction (`\label{eq:CoxtL}`, `\label{eq:del10}`).** -/
theorem exists_coxeterPlane_vector {r h : ℕ}
    (Sb Sw : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r))
    (hSb_inv : ∀ x, Sb (Sb x) = x) (hSw_inv : ∀ x, Sw (Sw x) = x)
    (hSb_orth : ∀ x y, inner ℝ (Sb x) (Sb y) = inner ℝ x y)
    (hSw_orth : ∀ x y, inner ℝ (Sw x) (Sw y) = inner ℝ x y)
    (w : Fin r → ℂ) (hw : complexifyLinearMap (Sw.comp Sb) w = coxeterPrimitiveRoot h • w) :
    ∃ v₀ : Fin r → ℂ, complexifyLinearMap (Sw.comp Sb) v₀ = coxeterPrimitiveRoot h • v₀ ∧
      complexifyLinearMap Sb v₀ = -star v₀ ∧
      complexifyLinearMap Sw (coxeterHalfRoot h • v₀) = -star (coxeterHalfRoot h • v₀) ∧
      (w ≠ 0 → v₀ ≠ 0) ∧ (∀ α, Sb α = -α → isRayRealRoot h 0 (realPairing v₀) α) ∧
      (∀ α, Sw α = -α → isRayRealRoot h 1 (realPairing v₀) α) ∧
      (∀ α, 1 < h → realPairing v₀ α ≠ 0 →
        ¬(isRayRealRoot h 0 (realPairing v₀) α ∧ isRayRealRoot h 1 (realPairing v₀) α)) := by
  let SbC := complexifyLinearMap Sb; let SwC := complexifyLinearMap Sw
  let CC := complexifyLinearMap (Sw.comp Sb)
  have hCC : ∀ u, CC u = SwC (SbC u) := fun u ↦ congrArg (· u) (complexifyLinearMap_comp Sw Sb)
  have hinv {T : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] _} (hT : ∀ x, T (T x) = x) u :
      complexifyLinearMap T (complexifyLinearMap T u) = u := by
    rw [← LinearMap.comp_apply, ← complexifyLinearMap_comp,
      show T.comp T = LinearMap.id from LinearMap.ext hT, complexifyLinearMap_id]; rfl
  have hCw : CC (SbC (star w)) = coxeterPrimitiveRoot h • SbC (star w) := by
    have h2 := congrArg (coxeterPrimitiveRoot h • SwC ·) (show SwC (SbC (star w)) =
      (coxeterPrimitiveRoot h)⁻¹ • star w by
      rw [← hCC, complexifyLinearMap_star, hw, star_smul, star_coxeterPrimitiveRoot])
    rw [map_smul, hinv hSw_inv, smul_smul, coxeterPrimitiveRoot_mul_inv, one_smul] at h2
    rw [hCC, hinv hSb_inv]; exact h2.symm
  let v₀ : Fin r → ℂ := if w - SbC (star w) = 0 then Complex.I • w else w - SbC (star w)
  have hCv₀ : CC v₀ = coxeterPrimitiveRoot h • v₀ := by
    dsimp only [v₀]; split_ifs <;> [rw [map_smul, hw, smul_comm]; rw [map_sub, hw, hCw, smul_sub]]
  have hSbv₀ : SbC v₀ = -star v₀ := by
    dsimp only [v₀]; split_ifs with hz
    · have hsw : SbC w = star w := by conv_lhs => rw [sub_eq_zero.mp hz]; exact hinv hSb_inv _
      rw [map_smul, hsw, star_smul, Complex.star_def, Complex.conj_I, neg_smul, neg_neg]
    · rw [map_sub, hinv hSb_inv, star_sub, ← complexifyLinearMap_star, star_star, neg_sub]
  have hSw_half : SwC (coxeterHalfRoot h • v₀) = -star (coxeterHalfRoot h • v₀) := by
    have hCSb := (hCC v₀).symm; rw [hSbv₀, map_neg, hCv₀] at hCSb
    have hSw_v₀ : SwC v₀ = -((coxeterPrimitiveRoot h)⁻¹ • star v₀) := by
      rw [← star_star (SwC v₀), ← complexifyLinearMap_star, neg_eq_iff_eq_neg.mp hCSb,
        star_neg, star_smul, star_coxeterPrimitiveRoot]
    rw [map_smul, hSw_v₀, smul_neg, smul_smul, ← coxeterHalfRoot_sq, star_smul,
      star_coxeterHalfRoot]; congr 2; field_simp [coxeterHalfRoot_def h ▸ Complex.exp_ne_zero _]
  have him : ∀ {S : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] _} {c : ℂ} {α},
      (∀ x y, inner ℝ (S x) (S y) = inner ℝ x y) →
      complexifyLinearMap S (c • v₀) = -star (c • v₀) → S α = -α →
      (c * realPairing v₀ α).im = 0 := fun {S} {c} {α} hS hSv hα ↦ by
    have hp := realPairing_complexify_orthogonal hS (c • v₀) α
    rw [hα, map_neg, hSv, realPairing_neg, realPairing_star, neg_neg, show realPairing (c • v₀) α =
      c * realPairing v₀ α by simp [realPairing_def, Finset.mul_sum, mul_left_comm]] at hp
    exact Complex.conj_eq_iff_im.mp hp
  have harg1 : (spectralRayAngle h 1 : ℂ) * Complex.I = Real.pi * Complex.I / (h : ℂ) := by
    rw [spectralRayAngle_def]; push_cast; ring
  refine ⟨v₀, hCv₀, hSbv₀, hSw_half, fun hwne ↦ ?_, fun α hα ↦ ?_, fun α hα ↦ ?_, ?_⟩
  · dsimp only [v₀]; split_ifs with hz; exacts [smul_ne_zero Complex.I_ne_zero hwne, hz]
  · rw [isRayRealRoot_def, spectralRayAngle_def]
    simpa using him (c := 1) hSb_orth (by simpa using hSbv₀) hα
  · rw [isRayRealRoot_def, harg1, ← coxeterHalfRoot_def]; exact him hSw_orth hSw_half hα
  · rintro α hh1 hnz ⟨hr0, hr1⟩
    rw [isRayRealRoot_def, spectralRayAngle_def] at hr0
    rw [isRayRealRoot_def, harg1, ← coxeterHalfRoot_def] at hr1
    have hzr : realPairing v₀ α = ((realPairing v₀ α).re : ℂ) :=
      Complex.ext rfl (by simpa using hr0)
    rw [hzr, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at hr1
    have hζim : (coxeterHalfRoot h).im = 0 :=
      (mul_eq_zero.mp hr1).resolve_right fun h0 ↦ hnz (by rw [hzr, h0, Complex.ofReal_zero])
    rw [coxeterHalfRoot_def, show Real.pi * Complex.I / (h : ℂ) = ((Real.pi / (h : ℝ) : ℝ) : ℂ) *
      Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im] at hζim
    exact (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega)))
      (div_lt_self Real.pi_pos (by exact_mod_cast hh1))).ne' hζim

theorem exists_coxeterPlane_vector_of_character {r h : ℕ} (hh : 0 < h)
    (Sb Sw : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r))
    (hSb_inv : ∀ x, Sb (Sb x) = x) (hSw_inv : ∀ x, Sw (Sw x) = x)
    (hSb_orth : ∀ x y, inner ℝ (Sb x) (Sb y) = inner ℝ x y)
    (hSw_orth : ∀ x y, inner ℝ (Sw x) (Sw y) = inner ℝ x y)
    (hCh : (Sw.comp Sb) ^ h = LinearMap.id) (u : Fin r → ℂ) :
    let w := coxeterCharacterVector h (complexifyLinearMap (Sw.comp Sb)) u
    ∃ v₀ : Fin r → ℂ, complexifyLinearMap (Sw.comp Sb) v₀ = coxeterPrimitiveRoot h • v₀ ∧
      complexifyLinearMap Sb v₀ = -star v₀ ∧ complexifyLinearMap Sw (coxeterHalfRoot h • v₀) =
        -star (coxeterHalfRoot h • v₀) ∧ (w ≠ 0 → v₀ ≠ 0) ∧
      (∀ α, Sb α = -α → isRayRealRoot h 0 (realPairing v₀) α) ∧
      (∀ α, Sw α = -α → isRayRealRoot h 1 (realPairing v₀) α) ∧
      (∀ α, 1 < h → realPairing v₀ α ≠ 0 →
        ¬(isRayRealRoot h 0 (realPairing v₀) α ∧ isRayRealRoot h 1 (realPairing v₀) α)) :=
  exists_coxeterPlane_vector Sb Sw hSb_inv hSw_inv hSb_orth hSw_orth _
    (coxeterCharacterVector_eigenvector hh
      (by rw [← complexifyLinearMap_pow, hCh, complexifyLinearMap_id]) u)

/-! ### Bipartite Cartan-Eigenvector Coxeter Plane Theorem -/

/-- Explicit bipartite Coxeter plane vector from dual weights `ω` and eigenvector `x`. -/
noncomputable def bipartiteCoxeterVector {r h : ℕ} (isWhite : Fin r → Bool)
    (ω : Fin r → EuclideanSpace ℝ (Fin r)) (x : Fin r → ℝ) : Fin r → ℂ := fun c ↦
  ∑ j : Fin r, (if isWhite j then -(coxeterHalfRoot h)⁻¹ * (x j : ℂ) else (x j : ℂ)) *
    ((ω j).ofLp c : ℂ)
theorem bipartiteCoxeterVector_def {r h : ℕ} (isWhite : Fin r → Bool)
    (ω : Fin r → EuclideanSpace ℝ (Fin r)) (x : Fin r → ℝ) (c : Fin r) :
    bipartiteCoxeterVector (h := h) isWhite ω x c = ∑ j : Fin r, (if isWhite j then
      -(coxeterHalfRoot h)⁻¹ * (x j : ℂ) else (x j : ℂ)) * ((ω j).ofLp c : ℂ) := by rfl

private noncomputable def embedReal {r : ℕ} (y : EuclideanSpace ℝ (Fin r)) : Fin r → ℂ :=
  fun c ↦ (y.ofLp c : ℂ)
private lemma realPairing_sum_smul {r : ℕ} (c : Fin r → ℂ)
    (ω : Fin r → EuclideanSpace ℝ (Fin r)) (α : EuclideanSpace ℝ (Fin r)) :
    realPairing (∑ j : Fin r, c j • embedReal (ω j)) α =
      ∑ j : Fin r, c j * (inner ℝ (ω j) α : ℂ) := by
  simp only [realPairing_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, embedReal,
    Finset.mul_sum, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    Complex.ofReal_sum, Complex.ofReal_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private noncomputable abbrev reflProd {r : ℕ} (L : List (EuclideanSpace ℝ (Fin r))) :
    EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
  L.foldr (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f) LinearMap.id
private lemma reflection_comm {r : ℕ} {α β : EuclideanSpace ℝ (Fin r)}
    (horth : inner ℝ α β = 0) (v : EuclideanSpace ℝ (Fin r)) :
    Submodule.reflection (ℝ ∙ α)ᗮ (Submodule.reflection (ℝ ∙ β)ᗮ v) =
      Submodule.reflection (ℝ ∙ β)ᗮ (Submodule.reflection (ℝ ∙ α)ᗮ v) := by
  have horth' : inner ℝ β α = 0 := by rw [real_inner_comm, horth]
  simp only [reflection_orthogonal_singleton_apply, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, horth, horth', mul_zero, sub_zero]
  abel
private lemma reflProd_inner {r : ℕ} {L : List (EuclideanSpace ℝ (Fin r))}
    (y z : EuclideanSpace ℝ (Fin r)) : inner ℝ (reflProd L y) (reflProd L z) = inner ℝ y z := by
  induction L with | nil => rfl | cons _ _ ih =>
    simp [reflProd, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.inner_map_map, ih]
private lemma reflProd_commute {r : ℕ} {L : List (EuclideanSpace ℝ (Fin r))}
    {β : EuclideanSpace ℝ (Fin r)} (h : ∀ α ∈ L, inner ℝ β α = 0)
    (v : EuclideanSpace ℝ (Fin r)) :
    reflProd L (Submodule.reflection (ℝ ∙ β)ᗮ v) =
      Submodule.reflection (ℝ ∙ β)ᗮ (reflProd L v) := by
  induction L generalizing v with | nil => rfl | cons α L ih =>
    simp only [reflProd, List.foldr_cons, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv]
    rw [ih fun γ hγ ↦ h γ (List.mem_cons_of_mem α hγ)]
    exact reflection_comm (by rw [real_inner_comm]; exact h α (.head _)) _
private lemma reflProd_inv {r : ℕ} {L : List (EuclideanSpace ℝ (Fin r))}
    (hpw : L.Pairwise fun α β ↦ inner ℝ α β = 0) (v : EuclideanSpace ℝ (Fin r)) :
    reflProd L (reflProd L v) = v := by
  induction L generalizing v with | nil => rfl | cons _ _ ih =>
    rw [List.pairwise_cons] at hpw
    simp only [reflProd, List.foldr_cons, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv]
    rw [reflProd_commute hpw.1, Submodule.reflection_involutive, ih hpw.2]
private lemma reflProd_orth_formula {r : ℕ} {L : List (EuclideanSpace ℝ (Fin r))}
    (hpw : L.Pairwise fun α β ↦ inner ℝ α β = 0) (v : EuclideanSpace ℝ (Fin r)) :
    reflProd L v = v - (L.map fun α ↦ ((2 * inner ℝ v α) / inner ℝ α α) • α).sum := by
  have horth : ∀ {α} {M : List (EuclideanSpace ℝ (Fin r))}, (∀ β ∈ M, inner ℝ α β = 0) →
      inner ℝ (M.map fun β ↦ ((2 * inner ℝ v β) / inner ℝ β β) • β).sum α = 0 := by
    intro α M h; induction M with | nil => simp | cons β M' ih =>
      simp only [List.map_cons, List.sum_cons, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      rw [show inner ℝ β α = 0 by rw [real_inner_comm]; exact h β (.head _), mul_zero, zero_add]
      exact ih fun γ hγ ↦ h γ (List.mem_cons_of_mem β hγ)
  induction L with | nil => simp [reflProd] | cons α L ih =>
    rw [List.pairwise_cons] at hpw
    simp only [reflProd, List.foldr_cons, List.map_cons, List.sum_cons, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    rw [ih hpw.2, reflection_orthogonal_singleton_apply, inner_sub_left, horth hpw.1, sub_zero]
    abel
private lemma pairwise_orth_filter {r : ℕ} (f : Fin r → EuclideanSpace ℝ (Fin r)) (p : Fin r → Bool)
    (hp : ∀ i j : Fin r, p i = true → p j = true → i ≠ j → inner ℝ (f i) (f j) = 0) :
    (((List.finRange r).filter p).map f).Pairwise (inner ℝ · · = 0) :=
  List.pairwise_map.mpr <| ((List.nodup_finRange r).filter p).imp_of_mem fun {i j} hi hj hne ↦
    hp i j (List.mem_filter.mp hi).2 (List.mem_filter.mp hj).2 hne

section DualBasis
variable {r : ℕ} (d : AdmissibleRootDatum r) (hα : ∀ j : Fin r, d.simpleRoots j ≠ 0)
  (ω : Fin r → EuclideanSpace ℝ (Fin r)) (hω : ∀ i j : Fin r, 2 * inner ℝ (ω i) (d.simpleRoots j) /
    inner ℝ (d.simpleRoots j) (d.simpleRoots j) = if i = j then 1 else 0)
include hα ω hω
private lemma dual_inner_eq (i j : Fin r) : inner ℝ (ω i) (d.simpleRoots j) =
    if i = j then inner ℝ (d.simpleRoots j) (d.simpleRoots j) / 2 else 0 := by
  have hij := hω i j; have hnz := inner_self_ne_zero (𝕜 := ℝ).mpr (hα j)
  by_cases heq : i = j <;> simp only [heq, ↓reduceIte] at hij ⊢ <;>
    [field_simp [hnz] at hij ⊢; field_simp [hnz] at hij] <;> linarith
private lemma realPairing_dual_basis (c : Fin r → ℂ) (m : Fin r) :
    realPairing (∑ j : Fin r, c j • embedReal (ω j)) (d.simpleRoots m) =
      ((inner ℝ (d.simpleRoots m) (d.simpleRoots m) / 2 : ℝ) : ℂ) * c m := by
  rw [realPairing_sum_smul, Finset.sum_eq_single m (fun _ _ h ↦ by
    simp [dual_inner_eq d hα ω hω, h]) (fun h ↦ absurd (Finset.mem_univ m) h)]
  simp [dual_inner_eq d hα ω hω, mul_comm]
private lemma realPairing_injective_of_dual {u w : Fin r → ℂ}
    (h : ∀ j : Fin r, realPairing u (d.simpleRoots j) = realPairing w (d.simpleRoots j)) :
    u = w := by
  let Φ : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
    { toFun := fun v j ↦ realPairing v (d.simpleRoots j)
      map_add' := fun _ _ ↦ by ext j; simp [realPairing_def, mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext j; simp [realPairing_def, Finset.mul_sum, mul_left_comm] }
  have hsurj : Function.Surjective Φ := fun y ↦ ⟨∑ i, (y i * ((2 / inner ℝ (d.simpleRoots i)
      (d.simpleRoots i) : ℝ) : ℂ)) • embedReal (ω i), by
    ext j; change realPairing _ _ = y j; rw [realPairing_dual_basis d hα ω hω]
    have hnz : (inner ℝ (d.simpleRoots j) (d.simpleRoots j) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inner_self_ne_zero.mpr (hα j))
    push_cast; field_simp [hnz]⟩
  exact ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj) (funext h)

private lemma bipartite_reflection_conj_star {h : ℕ} (color : Fin r → Bool)
    (hfo : ∀ i j : Fin r, color i = false → color j = false → i ≠ j →
      inner ℝ (d.simpleRoots i) (d.simpleRoots j) = 0)
    (x : Fin r → ℝ) (hx : ∀ j : Fin r, (∑ k : Fin r with color k ≠ color j,
      (-(2 * inner ℝ (d.simpleRoots k) (d.simpleRoots j)) /
        inner ℝ (d.simpleRoots j) (d.simpleRoots j)) * x k) = 2 * Real.cos (Real.pi / h) * x j)
    (sf st : ℂ) (hsf : star sf = sf)
    (hst : st + star st = -(sf * ((2 * Real.cos (Real.pi / (h : ℝ)) : ℝ) : ℂ))) :
    let S := reflProd (((List.finRange r).filter fun k ↦ !color k).map d.simpleRoots)
    let u : Fin r → ℂ := ∑ j : Fin r,
      (if color j then st * (x j : ℂ) else sf * (x j : ℂ)) • embedReal (ω j)
    complexifyLinearMap S u = -star u := by
  intro S u; let nr : Fin r → ℝ := fun m ↦ inner ℝ (d.simpleRoots m) (d.simpleRoots m)
  have hpw := pairwise_orth_filter d.simpleRoots (fun k ↦ !color k)
    fun i j hi hj hij ↦ hfo i j (by simpa using hi) (by simpa using hj) hij
  refine realPairing_injective_of_dual d hα ω hω fun j ↦ ?_
  have hp := realPairing_complexify_orthogonal (T := S) reflProd_inner u (S (d.simpleRoots j))
  rw [reflProd_inv hpw] at hp; rw [hp, realPairing_neg, realPairing_star]
  rw [show S (d.simpleRoots j) = d.simpleRoots j - ∑ k : Fin r with color k = false,
      ((2 * inner ℝ (d.simpleRoots j) (d.simpleRoots k)) / nr k) • d.simpleRoots k by
    dsimp only [S]; rw [reflProd_orth_formula hpw, List.map_map,
      ← List.sum_toFinset _ ((List.nodup_finRange r).filter _)]; congr 2; ext k; simp,
    map_sub, map_sum]
  simp_rw [map_smul, Complex.real_smul, show ∀ m, realPairing u (d.simpleRoots m) =
    ((nr m / 2 : ℝ) : ℂ) * (if color m then st * (x m : ℂ) else sf * (x m : ℂ)) from
      fun m ↦ realPairing_dual_basis d hα ω hω _ m]
  rw [Finset.sum_congr (s₁ := Finset.univ.filter fun k : Fin r ↦ color k = false) rfl
    fun k hk ↦ show ((2 * inner ℝ (d.simpleRoots j) (d.simpleRoots k) / nr k : ℝ) : ℂ) *
      (((nr k / 2 : ℝ) : ℂ) * (if color k then st * (x k : ℂ) else sf * (x k : ℂ))) =
      (inner ℝ (d.simpleRoots k) (d.simpleRoots j) : ℂ) * (sf * (x k : ℂ)) from by
    have hnz := inner_self_ne_zero (𝕜 := ℝ).mpr (hα k)
    simp only [(Finset.mem_filter.mp hk).2, Bool.false_eq_true, ↓reduceIte, ← mul_assoc,
      ← Complex.ofReal_mul]; congr 2; dsimp only [nr]; rw [real_inner_comm (d.simpleRoots j)]
    field_simp [hnz]]
  cases hj : color j
  · rw [Finset.sum_eq_single j (fun k hk hkj ↦ by simp [hfo k j (Finset.mem_filter.mp hk).2 hj hkj])
      (fun hn ↦ absurd (by simp [hj]) hn)]; simp [nr, hsf]; ring
  · have hnz : (nr j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inner_self_ne_zero.mpr (hα j))
    have hsum : ∑ k ∈ Finset.univ.filter (fun k ↦ color k = false),
        (inner ℝ (d.simpleRoots k) (d.simpleRoots j) : ℂ) * (sf * (x k : ℂ)) =
        -(sf * ((nr j : ℂ) / 2) * (((2 * Real.cos (Real.pi / h) * x j : ℝ) : ℂ))) := by
      rw [← hx j, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr (by ext k; cases color k <;> simp [hj]) fun k _ ↦ ?_
      dsimp only [nr] at hnz ⊢; push_cast; field_simp [hnz]
    rw [sub_eq_add_neg, hsum, show sf * ((nr j : ℂ) / 2) * ((2 * Real.cos (Real.pi / (h : ℝ)) *
      x j : ℝ) : ℂ) = ((nr j / 2 : ℝ) : ℂ) * -(st + star st) * (x j : ℂ) by
      rw [Complex.ofReal_mul (2 * Real.cos _), hst, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring]
    simp only [↓reduceIte, Complex.star_def, map_mul, Complex.conj_ofReal]; ring
end DualBasis

/-- **Bipartite Cartan-eigenvector Coxeter plane theorem.** -/
theorem bipartiteCoxeterPlane_of_cartanEigen {r h : ℕ}
    (d : AdmissibleRootDatum r) (isWhite : Fin r → Bool)
    (hwhite_orth : ∀ i j : Fin r, isWhite i = true → isWhite j = true → i ≠ j →
      inner ℝ (d.simpleRoots i) (d.simpleRoots j) = 0)
    (hblack_orth : ∀ i j : Fin r, isWhite i = false → isWhite j = false → i ≠ j →
      inner ℝ (d.simpleRoots i) (d.simpleRoots j) = 0)
    (hα : ∀ j : Fin r, d.simpleRoots j ≠ 0) (ω : Fin r → EuclideanSpace ℝ (Fin r))
    (hω : ∀ i j : Fin r, 2 * inner ℝ (ω i) (d.simpleRoots j) /
      inner ℝ (d.simpleRoots j) (d.simpleRoots j) = if i = j then 1 else 0)
    (x : Fin r → ℝ) (hx : ∀ j : Fin r, (∑ k : Fin r with isWhite k ≠ isWhite j, (-(2 * inner ℝ
      (d.simpleRoots k) (d.simpleRoots j)) / inner ℝ (d.simpleRoots j) (d.simpleRoots j)) * x k)
      = (2 * Real.cos (Real.pi / (h : ℝ))) * x j) :
    let v₀ := bipartiteCoxeterVector (h := h) isWhite ω x
    let Sb := (((List.finRange r).filter fun k ↦ !isWhite k).map d.simpleRoots).foldr
      (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f) LinearMap.id
    let Sw := (((List.finRange r).filter fun k ↦ isWhite k).map d.simpleRoots).foldr
      (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f) LinearMap.id
    complexifyLinearMap (Sw.comp Sb) v₀ = coxeterPrimitiveRoot h • v₀ ∧
      complexifyLinearMap Sb v₀ = -star v₀ ∧
      complexifyLinearMap Sw (coxeterHalfRoot h • v₀) = -star (coxeterHalfRoot h • v₀) ∧
      (∀ j, isWhite j = false → realPairing v₀ (d.simpleRoots j) =
        ((inner ℝ (d.simpleRoots j) (d.simpleRoots j) / 2 * x j : ℝ) : ℂ)) ∧
      (∀ k, isWhite k = true → coxeterHalfRoot h * realPairing v₀ (-d.simpleRoots k) =
        ((inner ℝ (d.simpleRoots k) (d.simpleRoots k) / 2 * x k : ℝ) : ℂ)) := by
  intro v₀ Sb Sw; let ζ : ℂ := coxeterHalfRoot h
  let c : Fin r → ℂ := fun j ↦ if isWhite j then -ζ⁻¹ * (x j : ℂ) else (x j : ℂ)
  have hv₀ : v₀ = ∑ j : Fin r, c j • embedReal (ω j) := by
    ext m; simp only [v₀, bipartiteCoxeterVector_def, c, ζ, embedReal, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
  have hSbv₀ : complexifyLinearMap Sb v₀ = -star v₀ := by
    rw [show v₀ = ∑ j, (if isWhite j then -ζ⁻¹ * (x j : ℂ) else 1 * (x j : ℂ)) •
      embedReal (ω j) by simpa [c] using hv₀]
    refine bipartite_reflection_conj_star d hα ω hω isWhite hblack_orth x hx 1 (-ζ⁻¹) (by simp)
      (by dsimp only [ζ]; rw [Complex.ofReal_mul, Complex.ofReal_ofNat, ← coxeterHalfRoot_add_inv,
        star_neg, star_inv₀, star_coxeterHalfRoot, inv_inv]; ring)
  have hSwv₀ : complexifyLinearMap Sw (ζ • v₀) = -star (ζ • v₀) := by
    rw [show ζ • v₀ = ∑ j, (if !isWhite j then ζ * (x j : ℂ) else (-1) * (x j : ℂ)) •
        embedReal (ω j) from (by
      rw [hv₀, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul]; congr 1; cases hj : isWhite j <;> simp [c, hj, ζ, ← mul_assoc]),
      show Sw = reflProd (((List.finRange r).filter fun k ↦ !(!isWhite k)).map d.simpleRoots) by
        simp [Sw, reflProd]]
    refine bipartite_reflection_conj_star d hα ω hω (fun k ↦ !isWhite k)
      (fun i j hi hj ↦ hwhite_orth i j (by simpa using hi) (by simpa using hj)) x
      (fun j ↦ by simpa [Bool.not_eq_not] using hx j) (-1) ζ (by simp)
      (by dsimp only [ζ]; rw [Complex.ofReal_mul, Complex.ofReal_ofNat, ← coxeterHalfRoot_add_inv,
        star_coxeterHalfRoot]; ring)
  have hCv₀ : complexifyLinearMap (Sw.comp Sb) v₀ = coxeterPrimitiveRoot h • v₀ := by
    have h2 := congrArg (ζ⁻¹ • ·) hSwv₀
    rw [map_smul, star_smul, star_coxeterHalfRoot, smul_smul, coxeterHalfRoot_inv_mul, one_smul,
      smul_neg, smul_smul, show ζ⁻¹ * ζ⁻¹ = (coxeterPrimitiveRoot h)⁻¹ by
        dsimp only [ζ]; rw [← mul_inv, ← sq, coxeterHalfRoot_sq]] at h2
    rw [congrArg (· v₀) (complexifyLinearMap_comp Sw Sb), LinearMap.comp_apply, hSbv₀, map_neg,
      complexifyLinearMap_star, h2, star_neg, star_smul, star_inv₀, star_coxeterPrimitiveRoot,
      inv_inv, star_star, neg_neg]
  refine ⟨hCv₀, hSbv₀, hSwv₀, fun j hj ↦ ?_, fun k hk ↦ ?_⟩
  · rw [hv₀, realPairing_dual_basis d hα ω hω]; simp [c, hj, mul_comm]
  · rw [hv₀, map_neg, realPairing_dual_basis d hα ω hω]; simp only [c, hk, ↓reduceIte]
    rw [show coxeterHalfRoot h * -(((inner ℝ (d.simpleRoots k) (d.simpleRoots k) / 2 : ℝ) : ℂ) *
      (-ζ⁻¹ * (x k : ℂ))) = (coxeterHalfRoot h * ζ⁻¹) * ((inner ℝ (d.simpleRoots k)
      (d.simpleRoots k) / 2 * x k : ℝ) : ℂ) by push_cast; ring, coxeterHalfRoot_mul_inv, one_mul]

/-- **Bipartite simple-root ray-real identification (`\label{eq:del01}`):** for `1 < h` and a
non-vanishing Cartan eigenvector `x` of `2 cos(π / h)`, the bipartite Coxeter-plane vector
`v₀ = bipartiteCoxeterVector isWhite ω x` places every black simple root on `l₀` (`δ₀`) and
every white simple root on `l₁` (`δ₁`), with no simple root vanishing or lying on both rays. -/
theorem bipartiteCoxeterPlane_rayReal_iff {r h : ℕ} (hh : 1 < h)
    (d : AdmissibleRootDatum r) (isWhite : Fin r → Bool)
    (hwhite_orth : ∀ i j : Fin r, isWhite i = true → isWhite j = true → i ≠ j →
      inner ℝ (d.simpleRoots i) (d.simpleRoots j) = 0)
    (hblack_orth : ∀ i j : Fin r, isWhite i = false → isWhite j = false → i ≠ j →
      inner ℝ (d.simpleRoots i) (d.simpleRoots j) = 0)
    (hα : ∀ j : Fin r, d.simpleRoots j ≠ 0) (ω : Fin r → EuclideanSpace ℝ (Fin r))
    (hω : ∀ i j : Fin r, 2 * inner ℝ (ω i) (d.simpleRoots j) /
      inner ℝ (d.simpleRoots j) (d.simpleRoots j) = if i = j then 1 else 0)
    (x : Fin r → ℝ) (hx : ∀ j : Fin r,
      (∑ k : Fin r with isWhite k ≠ isWhite j,
        (-(2 * inner ℝ (d.simpleRoots k) (d.simpleRoots j)) /
          inner ℝ (d.simpleRoots j) (d.simpleRoots j)) * x k) =
        (2 * Real.cos (Real.pi / (h : ℝ))) * x j)
    (hx_ne : ∀ j : Fin r, x j ≠ 0) :
    let v₀ := bipartiteCoxeterVector (h := h) isWhite ω x
    (∀ j : Fin r, isRayRealRoot h 0 (realPairing v₀) (d.simpleRoots j) ↔
      isWhite j = false) ∧
      (∀ j : Fin r, isRayRealRoot h 1 (realPairing v₀) (d.simpleRoots j) ↔
        isWhite j = true) ∧
      (∀ j : Fin r, realPairing v₀ (d.simpleRoots j) ≠ 0) := by
  intro v₀
  obtain ⟨_, _, _, hbp, hwp⟩ := bipartiteCoxeterPlane_of_cartanEigen d isWhite
    hwhite_orth hblack_orth hα ω hω x hx
  have hcoeff_ne : ∀ j : Fin r,
      inner ℝ (d.simpleRoots j) (d.simpleRoots j) / 2 * x j ≠ 0 := fun j ↦ by
    have hnorm : inner ℝ (d.simpleRoots j) (d.simpleRoots j) ≠ 0 :=
      inner_self_ne_zero.mpr (hα j)
    exact mul_ne_zero (div_ne_zero hnorm two_ne_zero) (hx_ne j)
  have hnz : ∀ j : Fin r, realPairing v₀ (d.simpleRoots j) ≠ 0 := fun j ↦ by
    cases hj : isWhite j
    · rw [hbp j hj]
      exact Complex.ofReal_ne_zero.mpr (hcoeff_ne j)
    · have hwj := hwp j hj
      rw [map_neg, mul_neg] at hwj
      intro h0
      rw [h0, mul_zero, neg_zero] at hwj
      exact Complex.ofReal_ne_zero.mpr (hcoeff_ne j) hwj.symm
  have hr0 : ∀ j, isWhite j = false → isRayRealRoot h 0 (realPairing v₀) (d.simpleRoots j) :=
    fun j hj ↦ by
      rw [isRayRealRoot_def, spectralRayAngle_def, hbp j hj, Nat.cast_zero, mul_zero, zero_div,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, Complex.ofReal_im]
  have hr1 : ∀ k, isWhite k = true → isRayRealRoot h 1 (realPairing v₀) (d.simpleRoots k) :=
    fun k hk ↦ by
      have harg : (spectralRayAngle h 1 : ℂ) * Complex.I = Real.pi * Complex.I / (h : ℂ) := by
        rw [spectralRayAngle_def]; push_cast; ring
      have hwpk := hwp k hk
      rw [map_neg] at hwpk
      rw [isRayRealRoot_def, harg, ← coxeterHalfRoot_def,
        show coxeterHalfRoot h * realPairing v₀ (d.simpleRoots k) =
          -((inner ℝ (d.simpleRoots k) (d.simpleRoots k) / 2 * x k : ℝ) : ℂ) from by
            linear_combination -hwpk,
        Complex.neg_im, Complex.ofReal_im, neg_zero]
  have hdisj : ∀ j, ¬(isRayRealRoot h 0 (realPairing v₀) (d.simpleRoots j) ∧
      isRayRealRoot h 1 (realPairing v₀) (d.simpleRoots j)) := by
    rintro j ⟨h0, h1⟩
    rw [isRayRealRoot_def, spectralRayAngle_def] at h0
    have hre : realPairing v₀ (d.simpleRoots j) =
        ((realPairing v₀ (d.simpleRoots j)).re : ℂ) :=
      Complex.ext rfl (by simpa using h0)
    have harg : (spectralRayAngle h 1 : ℂ) * Complex.I = Real.pi * Complex.I / (h : ℂ) := by
      rw [spectralRayAngle_def]; push_cast; ring
    rw [isRayRealRoot_def, harg, ← coxeterHalfRoot_def, hre, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at h1
    have hsin : (coxeterHalfRoot h).im ≠ 0 := by
      rw [coxeterHalfRoot_def, show Real.pi * Complex.I / (h : ℂ) =
        ((Real.pi / (h : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_im]
      exact (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega)))
        (div_lt_self Real.pi_pos (by exact_mod_cast hh))).ne'
    exact hnz j (by rw [hre, (mul_eq_zero.mp h1).resolve_left hsin, Complex.ofReal_zero])
  refine ⟨fun j ↦ ⟨fun h0 ↦ ?_, hr0 j⟩, fun j ↦ ⟨fun h1 ↦ ?_, hr1 j⟩, hnz⟩ <;>
    cases hj : isWhite j
  · rfl
  · exact absurd ⟨h0, hr1 j hj⟩ (hdisj j)
  · exact absurd ⟨hr0 j hj, h1⟩ (hdisj j)
  · rfl

/-! ### Similarity Transform (`\label{eq:Ltil}`, `\label{eq:LtL}`) and Dressing -/

theorem similarity_lax_eq {N : ℕ} (g₀ Qx J₀ : Matrix (Fin N) (Fin N) ℂ) (hg₀ : IsUnit g₀)
    (lam : ℂ) (χ : ℝ → Matrix (Fin N) (Fin N) ℂ) (x : ℝ) :
    (g₀⁻¹ * (Qx - lam • J₀) * g₀ = g₀⁻¹ * Qx * g₀ - lam • (g₀⁻¹ * J₀ * g₀)) ∧
      (HasEntryDerivAt (fun s ↦ g₀ * χ s) (-(Qx - lam • J₀) * (g₀ * χ x)) x ↔
        HasEntryDerivAt χ (-(g₀⁻¹ * Qx * g₀ - lam • (g₀⁻¹ * J₀ * g₀)) * χ x) x) := by
  have halg : g₀⁻¹ * (Qx - lam • J₀) * g₀ = g₀⁻¹ * Qx * g₀ - lam • (g₀⁻¹ * J₀ * g₀) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hdet := (Matrix.isUnit_iff_isUnit_det g₀).mp hg₀; refine ⟨halg, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have hm := (HasEntryDerivAt.const g₀⁻¹ x).mul h
    rw [show (fun s ↦ g₀⁻¹ * (g₀ * χ s)) = χ from by ext s i j; rw [← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul g₀ hdet, Matrix.one_mul]] at hm
    refine hm.congr_deriv ?_; rw [Matrix.zero_mul, zero_add, ← halg]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · refine ((HasEntryDerivAt.const g₀ x).mul h).congr_deriv ?_; rw [Matrix.zero_mul, zero_add,
      ← halg]; simp only [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv g₀ hdet, Matrix.one_mul]

section OpExpHelpers
open scoped Matrix.Norms.Operator
private noncomputable def opExp {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) := NormedSpace.exp M
private noncomputable def entryCLM {N : ℕ} (i j : Fin N) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private lemma opExp_entry_hasSum {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℚ)⁻¹ • M ^ n) i j) (opExp M i j) :=
  (entryCLM i j).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) M)
private lemma hasDerivAt_opExp_entry {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (x : ℝ)
    (i j : Fin N) : HasDerivAt (fun s : ℝ ↦ opExp (s • A) i j) ((opExp (x • A) * A) i j) x :=
  (entryCLM i j).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_exp_smul_const (𝕂 := ℝ) A x)
end OpExpHelpers

private lemma opExp_eq_exp {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    opExp M = NormedSpace.exp M := by
  rw [NormedSpace.exp_eq_tsum_rat]
  exact (Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ opExp_entry_hasSum M i j).tsum_eq.symm

/-- Entrywise derivative of `s ↦ NormedSpace.exp ((s : ℂ) • A)` along `ℝ`. -/
theorem hasEntryDerivAt_exp_smul {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (x : ℝ) :
    HasEntryDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A))
      (NormedSpace.exp ((x : ℂ) • A) * A) x := by
  rw [hasEntryDerivAt_iff]; intro i j
  simpa only [← opExp_eq_exp, show ∀ u : ℝ, (u : ℂ) • A = u • A from fun u ↦ by
    ext a b; simp [Complex.real_smul]] using hasDerivAt_opExp_entry A x i j

/-- **Dressing differential equivalence (`\label{eq:LtL}`, `\label{eq:calL}`):**
`ξ` solves `∂_x ξ = -Q ξ + λ [\tilde{J}, ξ]` iff `χ(s) = ξ(s) exp(s λ \tilde{J})` solves
`∂_x χ = -(Q - λ \tilde{J}) χ`. -/
theorem dressing_differential_iff {N : ℕ} (Q Jtilde : Matrix (Fin N) (Fin N) ℂ) (lam : ℂ)
    (ξ : ℝ → Matrix (Fin N) (Fin N) ℂ) (x : ℝ) :
    HasEntryDerivAt ξ (-Q * ξ x + lam • adCommutator Jtilde (ξ x)) x ↔
      HasEntryDerivAt (fun s ↦ ξ s * NormedSpace.exp ((s : ℂ) • (lam • Jtilde)))
        (-(Q - lam • Jtilde) * (ξ x * NormedSpace.exp ((x : ℂ) • (lam • Jtilde)))) x := by
  let A : Matrix (Fin N) (Fin N) ℂ := lam • Jtilde
  let E : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s ↦ NormedSpace.exp ((s : ℂ) • A)
  let Einv : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s ↦ NormedSpace.exp (-((s : ℂ) • A))
  have hEEinv : ∀ s : ℝ, E s * Einv s = 1 := fun s ↦ by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp ((s : ℂ) • A))
    dsimp only [E, Einv]; rw [Matrix.exp_neg, Matrix.mul_nonsing_inv _ hdet]
  have hEinv_deriv : HasEntryDerivAt Einv (Einv x * (-A)) x := by
    simpa [Einv, smul_neg] using hasEntryDerivAt_exp_smul (-A) x
  constructor
  · intro hξ; refine (hξ.mul (hasEntryDerivAt_exp_smul A x)).congr_deriv ?_
    rw [Matrix.add_mul, ((Commute.refl A).smul_left (x : ℂ)).exp_left.eq,
      ← Matrix.mul_assoc (ξ x) A (E x)]
    simp only [A, adCommutator_apply, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
      Matrix.mul_assoc, Matrix.neg_mul]; abel
  · intro hχ; have hm := hχ.mul hEinv_deriv
    rw [show (fun s ↦ (ξ s * E s) * Einv s) = ξ by
      ext s i j; rw [Matrix.mul_assoc, hEEinv s, Matrix.mul_one]] at hm
    refine hm.congr_deriv ?_; rw [Matrix.mul_assoc (-(Q - A)), Matrix.mul_assoc (ξ x), hEEinv x,
      Matrix.mul_one, ← Matrix.mul_assoc (ξ x * E x), Matrix.mul_assoc (ξ x), hEEinv x,
      Matrix.mul_one, Matrix.mul_neg]
    simp only [A, adCommutator_apply, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.neg_mul, smul_sub]; abel

end Papers.arxiv_2205_03844
