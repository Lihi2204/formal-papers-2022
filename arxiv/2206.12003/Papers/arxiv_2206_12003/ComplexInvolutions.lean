module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Smeenk, "Geometry of the discrete time
   Euler top and related 3-dimensional birational maps", arXiv:2206.12003 (v1),
   https://arxiv.org/abs/2206.12003. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12003.EllipticSolutions
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ComplexAddition
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex Involutions and Coplanarity of the Discrete Time Euler Top

This module formalizes the complexified intersection curve `ℭ = φ(P_{k_σ}) ⊂ ℂ^3` of the
conserved-quantity cylinders `C_1, C_2, C_3`, its doubly periodic elliptic parametrization `φ`,
the embedding of both real components `v^σ_±` into `ℭ`, the complex involutions `ι^±_{ν_i}` on
`ℭ`, the factorization of the Hirota–Kimura discrete time Euler top on `Re(ℭ)` as
`ι^+_{ν_2} ∘ ι^-_{ν_1}`, the 4-point coplanarity determinant of Jacobi elliptic functions, and
the sharp repair and counterexample for the real coplanarity quadruple.

All results are proved under standard Lean axioms.

## Main declarations

* **Fundamental parallelogram and real embedding**:
  `fundamentalDomain`, `exists_mem_fundamentalDomain_mod_periods`, `ofRealVec`,
  `ofRealVec_injective`.
* **Complex curve parametrizations and image `ℭ`**:
  `complexParamA`, `complexParamB`, double periodicity (`complexParamA_add_four_mul_K`,
  `complexParamA_add_four_mul_K'_mul_I`, `complexParamA_add_four_mul_int`, and Case (b) analogues),
  period-lattice injectivity (`complexParamA_eq_iff`, `complexParamB_eq_iff`,
  `complexParamA_injOn_fundamentalDomain`, `complexParamB_injOn_fundamentalDomain`), complexified
  cylinder equations (`complexParamA_cylinders`, `complexParamB_cylinders`), and curve images
  (`complexCurveA`, `complexCurveB`, `complexCurveA_eq_image_compl_poles`,
  `complexCurveB_eq_image_compl_poles`).
* **Real slices**:
  `complexParamA_ofReal`, `complexParamB_ofReal`, `complexParamA_realSlice_neg`,
  `complexParamB_realSlice_neg`, `ofRealVec_paramA_mem_complexCurveA`,
  `ofRealVec_paramB_mem_complexCurveB`.
* **Complex involutions `ι^±_{ν_i}` and discrete flow factorization**:
  `complexInvA`, `complexInvB`, `complexInvA_apply_param`, `complexInvB_apply_param`,
  `complexInvA_mapsTo_complexCurveA`, `complexInvB_mapsTo_complexCurveB`,
  `complexInvA_involutive`, `complexInvB_involutive`, `complexInvA_ofReal_paramA`,
  `complexInvB_ofReal_paramB`, `complexInvA_comp_apply_param`, `complexInvB_comp_apply_param`,
  `complexInvA_comp_ofReal_paramA`, `complexInvB_comp_ofReal_paramB`,
  `complexInvA_comp_eq_discreteEulerTop`, `complexInvB_comp_eq_discreteEulerTop`.
* **Four-point coplanarity and printed quadruple counterexample**:
  `det_complexParamA_four_point_eq_zero`, `det_complexParamB_four_point_eq_zero`,
  `det_paramA_four_point_coplanar_eq_zero`, `det_paramB_four_point_coplanar_eq_zero`,
  `det_printed_quadruple_paramA_eq`, `det_printed_quadruple_paramB_eq`,
  `printed_coplanarity_counterexample`.

## Source correspondence

Formalizes Section 3 (`\ref{Sec:complex}`) of `Masterarbeit.tex` (`arXiv:2206.12003v1`):
- Fundamental parallelogram `P_{k_σ}`, complex parametrization `φ` (`\ref{def:phi}`), curve `ℭ`,
  and real-slice identities (lines 588–604).
- Proposition on the involutions `ι^±_{ν_i}` (lines 626–637).
- Theorem identifying `ι^+_{ν_2} ∘ ι^-_{ν_1}` on `Re(ℭ)` with `f(·, δ)` (lines 639–655).
- Remark on the 4-point Jacobi elliptic determinant and real coplanarity (lines 682–691).

## Formalization Notes

- Section 3 (Remark, line 690 of `Masterarbeit.tex`, `arXiv:2206.12003v1`): the printed real
  quadruple `(v_+(u_0), v_-(u_0 + ν_i), v_-(ũ_0), v_+(ũ_0 + ν_i))` is not generally coplanar
  (`printed_coplanarity_counterexample`); the coplanar quadruples under the 4-point zero-sum
  condition are `(v^σ_±(u_0), v^σ_∓(-u_0 - ν_i), v^σ_±(ũ_0), v^σ_∓(-ũ_0 + ν_i))`
  (`det_paramA_four_point_coplanar_eq_zero`, `det_paramB_four_point_coplanar_eq_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_12003

open Matrix Real Complex TauCeti.Real JacobiElliptic

private lemma compMod_sq_lt_one {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) :
    √(1 - k ^ 2) ^ 2 < 1 := by
  rw [Real.sq_sqrt (by linarith)]; linarith

private lemma legendreK_comp_pos {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) :
    0 < legendreK √(1 - k ^ 2) :=
  legendreK_pos (compMod_sq_lt_one hk0 hk1)

private lemma eq_zero_of_mem_Ico_sub_four_mul {K a b : ℝ} (hK : 0 < K)
    (ha : a ∈ Set.Ico 0 (4 * K)) (hb : b ∈ Set.Ico 0 (4 * K)) {m : ℤ}
    (h : a - b = 4 * (m : ℝ) * K) : m = 0 := by
  have hm1 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith [ha.2, hb.1])
  have hm2 : -1 < m := by exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by nlinarith [ha.1, hb.2])
  omega

/-! ### Fundamental parallelogram and real-to-complex vector lifting -/

/-- Fundamental parallelogram `P_k = {u + i v : u ∈ [0, 4 K(k)), v ∈ [0, 4 K'(k))}` in `ℂ`. -/
def fundamentalDomain (k : ℝ) : Set ℂ :=
  {z | z.re ∈ Set.Ico 0 (4 * legendreK k) ∧ z.im ∈ Set.Ico 0 (4 * legendreK √(1 - k ^ 2))}

theorem fundamentalDomain_def :
    fundamentalDomain = fun k ↦
      {z | z.re ∈ Set.Ico 0 (4 * legendreK k) ∧ z.im ∈ Set.Ico 0 (4 * legendreK √(1 - k ^ 2))} :=
  by rfl

@[simp] theorem mem_fundamentalDomain_iff (k : ℝ) (z : ℂ) :
    z ∈ fundamentalDomain k ↔
      z.re ∈ Set.Ico 0 (4 * legendreK k) ∧ z.im ∈ Set.Ico 0 (4 * legendreK √(1 - k ^ 2)) :=
  Iff.rfl

/-- Every `z : ℂ` is congruent modulo `4 K ℤ + 4 i K' ℤ` to a point in `fundamentalDomain k`. -/
theorem exists_mem_fundamentalDomain_mod_periods {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (z : ℂ) :
    ∃ m n : ℤ,
      z - (4 * (m : ℂ) * (legendreK k : ℂ) +
        4 * (n : ℂ) * (legendreK √(1 - k ^ 2) : ℂ) * I) ∈ fundamentalDomain k := by
  set K := legendreK k
  set K' := legendreK √(1 - k ^ 2)
  have hK : 0 < 4 * K := by linarith [legendreK_pos hk1]
  have hK' : 0 < 4 * K' := by linarith [legendreK_comp_pos hk0 hk1]
  refine ⟨⌊z.re / (4 * K)⌋, ⌊z.im / (4 * K')⌋, ?_⟩
  rw [mem_fundamentalDomain_iff]
  have hre : (z - (4 * (⌊z.re / (4 * K)⌋ : ℂ) * (K : ℂ) +
      4 * (⌊z.im / (4 * K')⌋ : ℂ) * (K' : ℂ) * I)).re = z.re - 4 * ⌊z.re / (4 * K)⌋ * K := by
    simp [sub_re, add_re, mul_re]
  have him : (z - (4 * (⌊z.re / (4 * K)⌋ : ℂ) * (K : ℂ) +
      4 * (⌊z.im / (4 * K')⌋ : ℂ) * (K' : ℂ) * I)).im = z.im - 4 * ⌊z.im / (4 * K')⌋ * K' := by
    simp [sub_im, add_im, mul_im]
  have hm_le : (⌊z.re / (4 * K)⌋ : ℝ) * (4 * K) ≤ z.re :=
    (le_div_iff₀ hK).1 (Int.floor_le _)
  have hm_lt : z.re < ((⌊z.re / (4 * K)⌋ : ℝ) + 1) * (4 * K) :=
    (div_lt_iff₀ hK).1 (Int.lt_floor_add_one _)
  have hn_le : (⌊z.im / (4 * K')⌋ : ℝ) * (4 * K') ≤ z.im :=
    (le_div_iff₀ hK').1 (Int.floor_le _)
  have hn_lt : z.im < ((⌊z.im / (4 * K')⌋ : ℝ) + 1) * (4 * K') :=
    (div_lt_iff₀ hK').1 (Int.lt_floor_add_one _)
  rw [hre, him]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Canonical coordinatewise embedding of `ℝ^3` into `ℂ^3`. -/
def ofRealVec (x : Fin 3 → ℝ) : Fin 3 → ℂ := fun i ↦ (x i : ℂ)

theorem ofRealVec_def : ofRealVec = fun x i ↦ (x i : ℂ) := by rfl

@[simp] theorem ofRealVec_apply (x : Fin 3 → ℝ) (i : Fin 3) : ofRealVec x i = (x i : ℂ) := by rfl

/-- The coordinatewise embedding `ofRealVec : (Fin 3 → ℝ) → (Fin 3 → ℂ)` is injective. -/
theorem ofRealVec_injective : Function.Injective ofRealVec := fun _ _ h ↦
  funext fun i ↦ Complex.ofReal_injective (congrFun h i)

/-! ### Complex curve parametrizations `φ` and image `ℭ` -/

/-- Case (a) complex curve parametrization `φ(z) = (A_1 cn(z), A_2 sn(z), A_3 dn(z))`. -/
def complexParamA (A1 A2 A3 k : ℝ) (z : ℂ) : Fin 3 → ℂ :=
  ![(A1 : ℂ) * complexCn k z, (A2 : ℂ) * complexSn k z,
    (A3 : ℂ) * complexDn k z]

theorem complexParamA_def : complexParamA = fun (A1 A2 A3 k : ℝ) (z : ℂ) ↦
    ![(A1 : ℂ) * complexCn k z, (A2 : ℂ) * complexSn k z,
      (A3 : ℂ) * complexDn k z] := by rfl

theorem complexParamA_apply (A1 A2 A3 k : ℝ) (z : ℂ) : complexParamA A1 A2 A3 k z =
    ![(A1 : ℂ) * complexCn k z, (A2 : ℂ) * complexSn k z,
      (A3 : ℂ) * complexDn k z] := by rfl

@[simp] theorem complexParamA_zero (A1 A2 A3 k : ℝ) (z : ℂ) :
    complexParamA A1 A2 A3 k z 0 = (A1 : ℂ) * complexCn k z := by rfl

@[simp] theorem complexParamA_one (A1 A2 A3 k : ℝ) (z : ℂ) :
    complexParamA A1 A2 A3 k z 1 = (A2 : ℂ) * complexSn k z := by rfl

@[simp] theorem complexParamA_two (A1 A2 A3 k : ℝ) (z : ℂ) :
    complexParamA A1 A2 A3 k z 2 = (A3 : ℂ) * complexDn k z := by rfl

/-- Case (b) complex curve parametrization `φ(z) = (B_1 dn(z), B_2 sn(z), B_3 cn(z))`. -/
def complexParamB (B1 B2 B3 k : ℝ) (z : ℂ) : Fin 3 → ℂ :=
  ![(B1 : ℂ) * complexDn k z, (B2 : ℂ) * complexSn k z,
    (B3 : ℂ) * complexCn k z]

theorem complexParamB_def : complexParamB = fun (B1 B2 B3 k : ℝ) (z : ℂ) ↦
    ![(B1 : ℂ) * complexDn k z, (B2 : ℂ) * complexSn k z,
      (B3 : ℂ) * complexCn k z] := by rfl

theorem complexParamB_apply (B1 B2 B3 k : ℝ) (z : ℂ) : complexParamB B1 B2 B3 k z =
    ![(B1 : ℂ) * complexDn k z, (B2 : ℂ) * complexSn k z,
      (B3 : ℂ) * complexCn k z] := by rfl

@[simp] theorem complexParamB_zero (B1 B2 B3 k : ℝ) (z : ℂ) :
    complexParamB B1 B2 B3 k z 0 = (B1 : ℂ) * complexDn k z := by rfl

@[simp] theorem complexParamB_one (B1 B2 B3 k : ℝ) (z : ℂ) :
    complexParamB B1 B2 B3 k z 1 = (B2 : ℂ) * complexSn k z := by rfl

@[simp] theorem complexParamB_two (B1 B2 B3 k : ℝ) (z : ℂ) :
    complexParamB B1 B2 B3 k z 2 = (B3 : ℂ) * complexCn k z := by rfl

/-- Real period `4 K(k)` of `complexParamA`. -/
theorem complexParamA_add_four_mul_K {A1 A2 A3 k : ℝ} (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexParamA A1 A2 A3 k (z + 4 * (legendreK k : ℂ)) = complexParamA A1 A2 A3 k z := by
  ext i; fin_cases i <;>
    simp [complexCn_add_four_mul_K hk1, complexSn_add_four_mul_K hk1,
      complexDn_add_four_mul_K hk1]

/-- Imaginary period `4 i K'(k)` of `complexParamA`. -/
theorem complexParamA_add_four_mul_K'_mul_I {A1 A2 A3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (z : ℂ) :
    complexParamA A1 A2 A3 k (z + 4 * (legendreK √(1 - k ^ 2) : ℂ) * I) =
      complexParamA A1 A2 A3 k z := by
  ext i; fin_cases i <;>
    simp [complexCn_add_four_mul_K'_mul_I hk0 hk1,
      complexSn_add_four_mul_K'_mul_I hk0 hk1,
      complexDn_add_four_mul_K'_mul_I hk0 hk1]

/-- Full period-lattice invariance of `complexParamA` under `4 m K + 4 n i K'`. -/
theorem complexParamA_add_four_mul_int {A1 A2 A3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (z : ℂ) (m n : ℤ) :
    complexParamA A1 A2 A3 k
        (z + 4 * (m : ℂ) * (legendreK k : ℂ) +
          4 * (n : ℂ) * (legendreK √(1 - k ^ 2) : ℂ) * I) =
      complexParamA A1 A2 A3 k z := by
  have h1 := complexCn_add_four_mul_int hk0 hk1 z m n
  have h2 := complexSn_add_four_mul_int hk0 hk1 z m n
  have h3 := complexDn_add_four_mul_int hk0 hk1 z m n
  push_cast at h1 h2 h3
  ext i; fin_cases i <;> simp [h1, h2, h3]

/-- Real period `4 K(k)` of `complexParamB`. -/
theorem complexParamB_add_four_mul_K {B1 B2 B3 k : ℝ} (hk1 : k ^ 2 < 1) (z : ℂ) :
    complexParamB B1 B2 B3 k (z + 4 * (legendreK k : ℂ)) = complexParamB B1 B2 B3 k z := by
  ext i; fin_cases i <;>
    simp [complexCn_add_four_mul_K hk1, complexSn_add_four_mul_K hk1,
      complexDn_add_four_mul_K hk1]

/-- Imaginary period `4 i K'(k)` of `complexParamB`. -/
theorem complexParamB_add_four_mul_K'_mul_I {B1 B2 B3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (z : ℂ) :
    complexParamB B1 B2 B3 k (z + 4 * (legendreK √(1 - k ^ 2) : ℂ) * I) =
      complexParamB B1 B2 B3 k z := by
  ext i; fin_cases i <;>
    simp [complexCn_add_four_mul_K'_mul_I hk0 hk1,
      complexSn_add_four_mul_K'_mul_I hk0 hk1,
      complexDn_add_four_mul_K'_mul_I hk0 hk1]

/-- Full period-lattice invariance of `complexParamB` under `4 m K + 4 n i K'`. -/
theorem complexParamB_add_four_mul_int {B1 B2 B3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (z : ℂ) (m n : ℤ) :
    complexParamB B1 B2 B3 k
        (z + 4 * (m : ℂ) * (legendreK k : ℂ) +
          4 * (n : ℂ) * (legendreK √(1 - k ^ 2) : ℂ) * I) =
      complexParamB B1 B2 B3 k z := by
  have h1 := complexDn_add_four_mul_int hk0 hk1 z m n
  have h2 := complexSn_add_four_mul_int hk0 hk1 z m n
  have h3 := complexCn_add_four_mul_int hk0 hk1 z m n
  push_cast at h1 h2 h3
  ext i; fin_cases i <;> simp [h1, h2, h3]

/-- Period-lattice injectivity of `complexParamA` away from poles. -/
theorem complexParamA_eq_iff {A1 A2 A3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (hA1 : A1 ≠ 0) (hA2 : A2 ≠ 0) (hA3 : A3 ≠ 0) {z w : ℂ}
    (hz : ¬ IsComplexPole k z) (hw : ¬ IsComplexPole k w) :
    complexParamA A1 A2 A3 k z = complexParamA A1 A2 A3 k w ↔
      ∃ m n : ℤ,
        z - w = 4 * (m : ℂ) * (legendreK k : ℂ) +
          4 * (n : ℂ) * (legendreK √(1 - k ^ 2) : ℂ) * I := by
  constructor
  · intro h
    have hcn : complexCn k z = complexCn k w :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hA1) (by simpa using congrFun h 0)
    have hsn : complexSn k z = complexSn k w :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hA2) (by simpa using congrFun h 1)
    have hdn : complexDn k z = complexDn k w :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hA3) (by simpa using congrFun h 2)
    obtain ⟨m, n, hmn⟩ := (complexSn_cn_dn_eq_iff hk0 hk1 hz hw).1 ⟨hsn, hcn, hdn⟩
    push_cast at hmn
    exact ⟨m, n, hmn⟩
  · rintro ⟨m, n, hmn⟩
    rw [show z = w + 4 * (m : ℂ) * (legendreK k : ℂ) +
        4 * (n : ℂ) * (legendreK √(1 - k ^ 2) : ℂ) * I by linear_combination hmn]
    exact complexParamA_add_four_mul_int hk0 hk1 w m n

/-- Period-lattice injectivity of `complexParamB` away from poles. -/
theorem complexParamB_eq_iff {B1 B2 B3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0) (hB3 : B3 ≠ 0) {z w : ℂ}
    (hz : ¬ IsComplexPole k z) (hw : ¬ IsComplexPole k w) :
    complexParamB B1 B2 B3 k z = complexParamB B1 B2 B3 k w ↔
      ∃ m n : ℤ,
        z - w = 4 * (m : ℂ) * (legendreK k : ℂ) +
          4 * (n : ℂ) * (legendreK √(1 - k ^ 2) : ℂ) * I := by
  constructor
  · intro h
    have hdn : complexDn k z = complexDn k w :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hB1) (by simpa using congrFun h 0)
    have hsn : complexSn k z = complexSn k w :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hB2) (by simpa using congrFun h 1)
    have hcn : complexCn k z = complexCn k w :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hB3) (by simpa using congrFun h 2)
    obtain ⟨m, n, hmn⟩ := (complexSn_cn_dn_eq_iff hk0 hk1 hz hw).1 ⟨hsn, hcn, hdn⟩
    push_cast at hmn
    exact ⟨m, n, hmn⟩
  · rintro ⟨m, n, hmn⟩
    rw [show z = w + 4 * (m : ℂ) * (legendreK k : ℂ) +
        4 * (n : ℂ) * (legendreK √(1 - k ^ 2) : ℂ) * I by linear_combination hmn]
    exact complexParamB_add_four_mul_int hk0 hk1 w m n

private lemma eq_of_mem_fundamentalDomain_sub_periods {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    {z w : ℂ} (hz : z ∈ fundamentalDomain k) (hw : w ∈ fundamentalDomain k)
    (h : ∃ m n : ℤ,
      z - w = 4 * (m : ℂ) * (legendreK k : ℂ) +
        4 * (n : ℂ) * (legendreK √(1 - k ^ 2) : ℂ) * I) : z = w := by
  rcases h with ⟨m, n, hmn⟩
  have hre : z.re - w.re = 4 * (m : ℝ) * legendreK k := by
    have := congrArg Complex.re hmn
    simp [sub_re, add_re, mul_re] at this; linarith
  have him : z.im - w.im = 4 * (n : ℝ) * legendreK √(1 - k ^ 2) := by
    have := congrArg Complex.im hmn
    simp [sub_im, add_im, mul_im] at this; linarith
  have hm0 : m = 0 := eq_zero_of_mem_Ico_sub_four_mul (legendreK_pos hk1) hz.1 hw.1 hre
  have hn0 : n = 0 := eq_zero_of_mem_Ico_sub_four_mul (legendreK_comp_pos hk0 hk1) hz.2 hw.2 him
  subst hm0; subst hn0
  simp only [Int.cast_zero, mul_zero, zero_mul, add_zero] at hmn
  exact sub_eq_zero.1 hmn

/-- `complexParamA` is injective on the non-pole points of `fundamentalDomain k`. -/
theorem complexParamA_injOn_fundamentalDomain {A1 A2 A3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (hA1 : A1 ≠ 0) (hA2 : A2 ≠ 0) (hA3 : A3 ≠ 0) :
    Set.InjOn (complexParamA A1 A2 A3 k)
      {z ∈ fundamentalDomain k | ¬ IsComplexPole k z} :=
  fun _ hz _ hw h ↦
    eq_of_mem_fundamentalDomain_sub_periods hk0 hk1 hz.1 hw.1
      ((complexParamA_eq_iff hk0 hk1 hA1 hA2 hA3 hz.2 hw.2).1 h)

/-- `complexParamB` is injective on the non-pole points of `fundamentalDomain k`. -/
theorem complexParamB_injOn_fundamentalDomain {B1 B2 B3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0) (hB3 : B3 ≠ 0) :
    Set.InjOn (complexParamB B1 B2 B3 k)
      {z ∈ fundamentalDomain k | ¬ IsComplexPole k z} :=
  fun _ hz _ hw h ↦
    eq_of_mem_fundamentalDomain_sub_periods hk0 hk1 hz.1 hw.1
      ((complexParamB_eq_iff hk0 hk1 hB1 hB2 hB3 hz.2 hw.2).1 h)

/-- Complexified cylinder equations `C_1`, `C_2`, `C_3` along `complexParamA`. -/
theorem complexParamA_cylinders {δ : Fin 3 → ℝ} {F1 F2 F3 A1 A2 A3 k : ℝ}
    (hP : IsParamASq δ F1 F3 A1 A2 A3 k) (hk1 : k ^ 2 < 1) (hprod : F1 * F2 * F3 = 1)
    {z : ℂ} (hz : ¬ IsComplexPole k z) :
    let p := complexParamA A1 A2 A3 k z
    (δ 0 : ℂ) * δ 2 * p 1 ^ 2 - F1 * δ 0 * δ 1 * p 2 ^ 2 = 1 - F1 ∧
    -(F2 : ℂ) * δ 1 * δ 2 * p 0 ^ 2 + δ 0 * δ 1 * p 2 ^ 2 = 1 - F2 ∧
    (δ 1 : ℂ) * δ 2 * p 0 ^ 2 - F3 * δ 0 * δ 2 * p 1 ^ 2 = 1 - F3 := by
  rcases (isParamASq_iff _ _ _ _ _ _ _).1 hP with ⟨hA1, hA2, hA3, hksq⟩
  have hF1 : F1 ≠ 0 := fun h ↦ by simp [h] at hprod
  have hF3 : F3 ≠ 0 := fun h ↦ by simp [h] at hprod
  have hA1c : (δ 1 : ℂ) * δ 2 * (A1 : ℂ) ^ 2 = 1 - F3 := by exact_mod_cast hA1
  have hA2c : (δ 2 : ℂ) * δ 0 * (A2 : ℂ) ^ 2 = 1 - (F3 : ℂ)⁻¹ := by exact_mod_cast hA2
  have hF1A3c : (F1 : ℂ) * ((δ 0 : ℂ) * δ 1 * (A3 : ℂ) ^ 2) = F1 - 1 := by
    have h : F1 * (δ 0 * δ 1 * A3 ^ 2) = F1 - 1 := by
      rw [hA3, mul_sub, mul_one, mul_inv_cancel₀ hF1]
    exact_mod_cast h
  have hF3A2c : (F3 : ℂ) * ((δ 2 : ℂ) * δ 0 * (A2 : ℂ) ^ 2) = F3 - 1 := by
    have h : F3 * (δ 2 * δ 0 * A2 ^ 2) = F3 - 1 := by
      rw [hA2, mul_sub, mul_one, mul_inv_cancel₀ hF3]
    exact_mod_cast h
  have hkc : (1 - (F1 : ℂ)) * (k : ℂ) ^ 2 = 1 - (F3 : ℂ)⁻¹ := by exact_mod_cast hksq
  have hprodc : (F1 : ℂ) * F2 * F3 = 1 := by exact_mod_cast hprod
  have hsc := complexSn_sq_add_complexCn_sq hk1 hz
  have hds := complexDn_sq_add_sq_mul_complexSn_sq hk1 hz
  have hC1 : (δ 0 : ℂ) * δ 2 * ((A2 : ℂ) * complexSn k z) ^ 2 -
      F1 * δ 0 * δ 1 * ((A3 : ℂ) * complexDn k z) ^ 2 = 1 - F1 := by
    linear_combination complexSn k z ^ 2 * hA2c -
      (1 - (k : ℂ) ^ 2 * complexSn k z ^ 2) * hF1A3c -
      complexSn k z ^ 2 * hkc - (F1 : ℂ) * δ 0 * δ 1 * A3 ^ 2 * hds
  have hC3 : (δ 1 : ℂ) * δ 2 * ((A1 : ℂ) * complexCn k z) ^ 2 -
      F3 * δ 0 * δ 2 * ((A2 : ℂ) * complexSn k z) ^ 2 = 1 - F3 := by
    linear_combination complexCn k z ^ 2 * hA1c -
      complexSn k z ^ 2 * hF3A2c + (1 - (F3 : ℂ)) * hsc
  have hC2 : -(F2 : ℂ) * δ 1 * δ 2 * ((A1 : ℂ) * complexCn k z) ^ 2 +
      δ 0 * δ 1 * ((A3 : ℂ) * complexDn k z) ^ 2 = 1 - F2 := by
    linear_combination -(F2 : ℂ) * hC3 - F2 * F3 * hC1 +
      (1 - (δ 0 : ℂ) * δ 1 * ((A3 : ℂ) * complexDn k z) ^ 2) * hprodc
  exact ⟨hC1, hC2, hC3⟩

/-- Complexified cylinder equations `C_1`, `C_2`, `C_3` along `complexParamB`. -/
theorem complexParamB_cylinders {δ : Fin 3 → ℝ} {F1 F2 F3 B1 B2 B3 k : ℝ}
    (hP : IsParamBSq δ F1 F3 B1 B2 B3 k) (hk1 : k ^ 2 < 1) (hprod : F1 * F2 * F3 = 1)
    {z : ℂ} (hz : ¬ IsComplexPole k z) :
    let p := complexParamB B1 B2 B3 k z
    (δ 0 : ℂ) * δ 2 * p 1 ^ 2 - F1 * δ 0 * δ 1 * p 2 ^ 2 = 1 - F1 ∧
    -(F2 : ℂ) * δ 1 * δ 2 * p 0 ^ 2 + δ 0 * δ 1 * p 2 ^ 2 = 1 - F2 ∧
    (δ 1 : ℂ) * δ 2 * p 0 ^ 2 - F3 * δ 0 * δ 2 * p 1 ^ 2 = 1 - F3 := by
  rcases (isParamBSq_iff _ _ _ _ _ _ _).1 hP with ⟨hB1, hB2, hB3, hksq⟩
  have hF1 : F1 ≠ 0 := fun h ↦ by simp [h] at hprod
  have hF3 : F3 ≠ 0 := fun h ↦ by simp [h] at hprod
  have hB1c : (δ 1 : ℂ) * δ 2 * (B1 : ℂ) ^ 2 = 1 - F3 := by exact_mod_cast hB1
  have hB2c : (δ 0 : ℂ) * δ 2 * (B2 : ℂ) ^ 2 = 1 - F1 := by exact_mod_cast hB2
  have hF1B3c : (F1 : ℂ) * ((δ 0 : ℂ) * δ 1 * (B3 : ℂ) ^ 2) = F1 - 1 := by
    have h : F1 * (δ 0 * δ 1 * B3 ^ 2) = F1 - 1 := by
      rw [hB3, mul_sub, mul_one, mul_inv_cancel₀ hF1]
    exact_mod_cast h
  have hF3kc : ((F3 : ℂ) - 1) * (k : ℂ) ^ 2 = F3 * (1 - F1) := by
    have h : (F3 - 1) * k ^ 2 = F3 * (1 - F1) := by
      have h1 : F3 * ((1 - F3⁻¹) * k ^ 2) = (F3 - 1) * k ^ 2 := by
        rw [← mul_assoc, mul_sub, mul_one, mul_inv_cancel₀ hF3]
      linarith [congrArg (F3 * ·) hksq]
    exact_mod_cast h
  have hprodc : (F1 : ℂ) * F2 * F3 = 1 := by exact_mod_cast hprod
  have hsc := complexSn_sq_add_complexCn_sq hk1 hz
  have hds := complexDn_sq_add_sq_mul_complexSn_sq hk1 hz
  have hC1 : (δ 0 : ℂ) * δ 2 * ((B2 : ℂ) * complexSn k z) ^ 2 -
      F1 * δ 0 * δ 1 * ((B3 : ℂ) * complexCn k z) ^ 2 = 1 - F1 := by
    linear_combination complexSn k z ^ 2 * hB2c -
      complexCn k z ^ 2 * hF1B3c + (1 - (F1 : ℂ)) * hsc
  have hC3 : (δ 1 : ℂ) * δ 2 * ((B1 : ℂ) * complexDn k z) ^ 2 -
      F3 * δ 0 * δ 2 * ((B2 : ℂ) * complexSn k z) ^ 2 = 1 - F3 := by
    linear_combination (1 - (k : ℂ) ^ 2 * complexSn k z ^ 2) * hB1c -
      F3 * complexSn k z ^ 2 * hB2c + complexSn k z ^ 2 * hF3kc +
      (δ 1 : ℂ) * δ 2 * B1 ^ 2 * hds
  have hC2 : -(F2 : ℂ) * δ 1 * δ 2 * ((B1 : ℂ) * complexDn k z) ^ 2 +
      δ 0 * δ 1 * ((B3 : ℂ) * complexCn k z) ^ 2 = 1 - F2 := by
    linear_combination -(F2 : ℂ) * hC3 - F2 * F3 * hC1 +
      (1 - (δ 0 : ℂ) * δ 1 * ((B3 : ℂ) * complexCn k z) ^ 2) * hprodc
  exact ⟨hC1, hC2, hC3⟩

/-- Case (a) complex curve image `ℭ = φ(P_k \ poles)` in `ℂ^3`. -/
def complexCurveA (A1 A2 A3 k : ℝ) : Set (Fin 3 → ℂ) :=
  complexParamA A1 A2 A3 k '' {z ∈ fundamentalDomain k | ¬ IsComplexPole k z}

theorem complexCurveA_def : complexCurveA = fun A1 A2 A3 k ↦
    complexParamA A1 A2 A3 k '' {z ∈ fundamentalDomain k | ¬ IsComplexPole k z} := by rfl

@[simp] theorem mem_complexCurveA_iff (A1 A2 A3 k : ℝ) (p : Fin 3 → ℂ) :
    p ∈ complexCurveA A1 A2 A3 k ↔
      ∃ z ∈ fundamentalDomain k, ¬ IsComplexPole k z ∧ complexParamA A1 A2 A3 k z = p := by
  simp [complexCurveA_def, and_assoc]

/-- Case (b) complex curve image `ℭ = φ(P_k \ poles)` in `ℂ^3`. -/
def complexCurveB (B1 B2 B3 k : ℝ) : Set (Fin 3 → ℂ) :=
  complexParamB B1 B2 B3 k '' {z ∈ fundamentalDomain k | ¬ IsComplexPole k z}

theorem complexCurveB_def : complexCurveB = fun B1 B2 B3 k ↦
    complexParamB B1 B2 B3 k '' {z ∈ fundamentalDomain k | ¬ IsComplexPole k z} := by rfl

@[simp] theorem mem_complexCurveB_iff (B1 B2 B3 k : ℝ) (p : Fin 3 → ℂ) :
    p ∈ complexCurveB B1 B2 B3 k ↔
      ∃ z ∈ fundamentalDomain k, ¬ IsComplexPole k z ∧ complexParamB B1 B2 B3 k z = p := by
  simp [complexCurveB_def, and_assoc]

/-- By double periodicity, `complexCurveA` equals the full non-pole image of `complexParamA`. -/
theorem complexCurveA_eq_image_compl_poles {A1 A2 A3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) :
    complexCurveA A1 A2 A3 k =
      complexParamA A1 A2 A3 k '' {z : ℂ | ¬ IsComplexPole k z} := by
  ext p; constructor
  · rintro ⟨z, ⟨_, hnp⟩, rfl⟩; exact ⟨z, hnp, rfl⟩
  · rintro ⟨z, hnp, rfl⟩
    obtain ⟨m, n, hw⟩ := exists_mem_fundamentalDomain_mod_periods hk0 hk1 z
    set w := z - (4 * (m : ℂ) * (legendreK k : ℂ) +
      4 * (n : ℂ) * (legendreK √(1 - k ^ 2) : ℂ) * I)
    have hz_eq : z = w + 4 * (m : ℂ) * (legendreK k : ℂ) +
        4 * (n : ℂ) * (legendreK √(1 - k ^ 2) : ℂ) * I := by dsimp [w]; ring
    have hw_np : ¬ IsComplexPole k w := by
      have hp := isComplexPole_add_four_mul_int_iff hk0 hk1 w m n
      push_cast at hp
      rw [Set.mem_ofPred_eq, hz_eq, hp] at hnp
      exact hnp
    exact ⟨w, ⟨hw, hw_np⟩, by rw [hz_eq, complexParamA_add_four_mul_int hk0 hk1 w m n]⟩

/-- By double periodicity, `complexCurveB` equals the full non-pole image of `complexParamB`. -/
theorem complexCurveB_eq_image_compl_poles {B1 B2 B3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) :
    complexCurveB B1 B2 B3 k =
      complexParamB B1 B2 B3 k '' {z : ℂ | ¬ IsComplexPole k z} := by
  ext p; constructor
  · rintro ⟨z, ⟨_, hnp⟩, rfl⟩; exact ⟨z, hnp, rfl⟩
  · rintro ⟨z, hnp, rfl⟩
    obtain ⟨m, n, hw⟩ := exists_mem_fundamentalDomain_mod_periods hk0 hk1 z
    set w := z - (4 * (m : ℂ) * (legendreK k : ℂ) +
      4 * (n : ℂ) * (legendreK √(1 - k ^ 2) : ℂ) * I)
    have hz_eq : z = w + 4 * (m : ℂ) * (legendreK k : ℂ) +
        4 * (n : ℂ) * (legendreK √(1 - k ^ 2) : ℂ) * I := by dsimp [w]; ring
    have hw_np : ¬ IsComplexPole k w := by
      have hp := isComplexPole_add_four_mul_int_iff hk0 hk1 w m n
      push_cast at hp
      rw [Set.mem_ofPred_eq, hz_eq, hp] at hnp
      exact hnp
    exact ⟨w, ⟨hw, hw_np⟩, by rw [hz_eq, complexParamB_add_four_mul_int hk0 hk1 w m n]⟩

/-- Every non-pole value of `complexParamA` belongs to `complexCurveA`. -/
theorem complexParamA_mem_complexCurveA {A1 A2 A3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    {z : ℂ} (hz : ¬ IsComplexPole k z) :
    complexParamA A1 A2 A3 k z ∈ complexCurveA A1 A2 A3 k := by
  rw [complexCurveA_eq_image_compl_poles hk0 hk1]; exact ⟨z, hz, rfl⟩

/-- Every non-pole value of `complexParamB` belongs to `complexCurveB`. -/
theorem complexParamB_mem_complexCurveB {B1 B2 B3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    {z : ℂ} (hz : ¬ IsComplexPole k z) :
    complexParamB B1 B2 B3 k z ∈ complexCurveB B1 B2 B3 k := by
  rw [complexCurveB_eq_image_compl_poles hk0 hk1]; exact ⟨z, hz, rfl⟩

/-! ### Real slices of the complex curve -/

/-- On the real axis, `complexParamA` reproduces the positive real component `v^a_+`. -/
theorem complexParamA_ofReal (A1 A2 A3 k u : ℝ) :
    complexParamA A1 A2 A3 k (u : ℂ) = ofRealVec (paramA A1 A2 A3 k true u) := by
  ext i; fin_cases i <;> simp

/-- On the real axis, `complexParamB` reproduces the positive real component `v^b_+`. -/
theorem complexParamB_ofReal (B1 B2 B3 k u : ℝ) :
    complexParamB B1 B2 B3 k (u : ℂ) = ofRealVec (paramB B1 B2 B3 k true u) := by
  ext i; fin_cases i <;> simp

/-- Along the horizontal slice `Im z = 2 K'`, `complexParamA` reproduces `v^a_-(-u)`. -/
theorem complexParamA_realSlice_neg {A1 A2 A3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (u : ℝ) :
    complexParamA A1 A2 A3 k
        (2 * (legendreK √(1 - k ^ 2) : ℂ) * I - ((u : ℂ) + 2 * (legendreK k : ℂ))) =
      ofRealVec (paramA A1 A2 A3 k false (-u)) := by
  have heq : 2 * (legendreK √(1 - k ^ 2) : ℂ) * I - ((u : ℂ) + 2 * (legendreK k : ℂ)) =
      2 * I * (legendreK √(1 - k ^ 2) : ℂ) - ((u : ℂ) + 2 * (legendreK k : ℂ)) := by ring
  rw [heq]
  ext i; fin_cases i
  · simp [complexCn_two_mul_K'_mul_I_sub_add_two_mul_K hk0 hk1, TauCeti.Real.jacobiCn_neg]
  · simp [complexSn_two_mul_K'_mul_I_sub_add_two_mul_K hk0 hk1, TauCeti.Real.jacobiSn_neg]
  · simp [complexDn_two_mul_K'_mul_I_sub_add_two_mul_K hk0 hk1, TauCeti.Real.jacobiDn_neg]

/-- Along the horizontal slice `Im z = 2 K'`, `complexParamB` reproduces `v^b_-(-u)`. -/
theorem complexParamB_realSlice_neg {B1 B2 B3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (u : ℝ) :
    complexParamB B1 B2 B3 k
        (2 * (legendreK √(1 - k ^ 2) : ℂ) * I - ((u : ℂ) + 2 * (legendreK k : ℂ))) =
      ofRealVec (paramB B1 B2 B3 k false (-u)) := by
  have heq : 2 * (legendreK √(1 - k ^ 2) : ℂ) * I - ((u : ℂ) + 2 * (legendreK k : ℂ)) =
      2 * I * (legendreK √(1 - k ^ 2) : ℂ) - ((u : ℂ) + 2 * (legendreK k : ℂ)) := by ring
  rw [heq]
  ext i; fin_cases i
  · simp [complexDn_two_mul_K'_mul_I_sub_add_two_mul_K hk0 hk1, TauCeti.Real.jacobiDn_neg]
  · simp [complexSn_two_mul_K'_mul_I_sub_add_two_mul_K hk0 hk1, TauCeti.Real.jacobiSn_neg]
  · simp [complexCn_two_mul_K'_mul_I_sub_add_two_mul_K hk0 hk1, TauCeti.Real.jacobiCn_neg]

private lemma not_isComplexPole_realSlice_neg {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (u : ℝ) :
    ¬ IsComplexPole k
        (2 * (legendreK √(1 - k ^ 2) : ℂ) * I - ((u : ℂ) + 2 * (legendreK k : ℂ))) := by
  rw [show 2 * (legendreK √(1 - k ^ 2) : ℂ) * I - ((u : ℂ) + 2 * (legendreK k : ℂ)) =
      2 * I * (legendreK √(1 - k ^ 2) : ℂ) - ((u : ℂ) + 2 * (legendreK k : ℂ)) by ring,
    isComplexPole_two_mul_K'_mul_I_sub_add_two_mul_K_iff hk0 hk1]
  exact not_isComplexPole_ofReal k u

/-- Both real components of `paramA` embed into `complexCurveA`. -/
theorem ofRealVec_paramA_mem_complexCurveA {A1 A2 A3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (comp : Bool) (u : ℝ) :
    ofRealVec (paramA A1 A2 A3 k comp u) ∈ complexCurveA A1 A2 A3 k := by
  cases comp
  · rw [show ofRealVec (paramA A1 A2 A3 k false u) =
        complexParamA A1 A2 A3 k
          (2 * (legendreK √(1 - k ^ 2) : ℂ) * I - (((-u : ℝ) : ℂ) + 2 * (legendreK k : ℂ))) by
      rw [complexParamA_realSlice_neg hk0 hk1 (-u), neg_neg]]
    exact complexParamA_mem_complexCurveA hk0 hk1 (not_isComplexPole_realSlice_neg hk0 hk1 (-u))
  · rw [← complexParamA_ofReal]
    exact complexParamA_mem_complexCurveA hk0 hk1 (not_isComplexPole_ofReal k u)

/-- Both real components of `paramB` embed into `complexCurveB`. -/
theorem ofRealVec_paramB_mem_complexCurveB {B1 B2 B3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (comp : Bool) (u : ℝ) :
    ofRealVec (paramB B1 B2 B3 k comp u) ∈ complexCurveB B1 B2 B3 k := by
  cases comp
  · rw [show ofRealVec (paramB B1 B2 B3 k false u) =
        complexParamB B1 B2 B3 k
          (2 * (legendreK √(1 - k ^ 2) : ℂ) * I - (((-u : ℝ) : ℂ) + 2 * (legendreK k : ℂ))) by
      rw [complexParamB_realSlice_neg hk0 hk1 (-u), neg_neg]]
    exact complexParamB_mem_complexCurveB hk0 hk1 (not_isComplexPole_realSlice_neg hk0 hk1 (-u))
  · rw [← complexParamB_ofReal]
    exact complexParamB_mem_complexCurveB hk0 hk1 (not_isComplexPole_ofReal k u)

/-! ### Complex involutions `ι^±_{ν_i}` -/

/-- Case (a) complex involution `ι^±_{ν_i}` on `ℭ`, with `sgn = true` for `+ ν_i` and
`sgn = false` for `- ν_i`. -/
def complexInvA (A1 A2 A3 k : ℝ) (sgn : Bool) (νi : ℝ) (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  @dite _ (∃ z : ℂ, ¬ IsComplexPole k z ∧ complexParamA A1 A2 A3 k z = p)
    (Classical.propDecidable _)
    (fun h ↦
      let z := Classical.choose h
      complexParamA A1 A2 A3 k
        (2 * (legendreK √(1 - k ^ 2) : ℂ) * I - (z + 2 * (legendreK k : ℂ)) +
          if sgn then (νi : ℂ) else -(νi : ℂ)))
    (fun _ ↦ p)

theorem complexInvA_def : complexInvA = fun A1 A2 A3 k sgn νi p ↦
    @dite _ (∃ z : ℂ, ¬ IsComplexPole k z ∧ complexParamA A1 A2 A3 k z = p)
      (Classical.propDecidable _)
      (fun h ↦
        let z := Classical.choose h
        complexParamA A1 A2 A3 k
          (2 * (legendreK √(1 - k ^ 2) : ℂ) * I - (z + 2 * (legendreK k : ℂ)) +
            if sgn then (νi : ℂ) else -(νi : ℂ)))
      (fun _ ↦ p) := by rfl

/-- Case (b) complex involution `ι^±_{ν_i}` on `ℭ`, with `sgn = true` for `+ ν_i` and
`sgn = false` for `- ν_i`. -/
def complexInvB (B1 B2 B3 k : ℝ) (sgn : Bool) (νi : ℝ) (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  @dite _ (∃ z : ℂ, ¬ IsComplexPole k z ∧ complexParamB B1 B2 B3 k z = p)
    (Classical.propDecidable _)
    (fun h ↦
      let z := Classical.choose h
      complexParamB B1 B2 B3 k
        (2 * (legendreK √(1 - k ^ 2) : ℂ) * I - (z + 2 * (legendreK k : ℂ)) +
          if sgn then (νi : ℂ) else -(νi : ℂ)))
    (fun _ ↦ p)

theorem complexInvB_def : complexInvB = fun B1 B2 B3 k sgn νi p ↦
    @dite _ (∃ z : ℂ, ¬ IsComplexPole k z ∧ complexParamB B1 B2 B3 k z = p)
      (Classical.propDecidable _)
      (fun h ↦
        let z := Classical.choose h
        complexParamB B1 B2 B3 k
          (2 * (legendreK √(1 - k ^ 2) : ℂ) * I - (z + 2 * (legendreK k : ℂ)) +
            if sgn then (νi : ℂ) else -(νi : ℂ)))
      (fun _ ↦ p) := by rfl

/-- Pole characterization for the transformed argument `2 i K' - (z + 2 K) ± ν_i`. -/
theorem isComplexPole_complexInv_arg_iff {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (sgn : Bool) (νi : ℝ) (z : ℂ) :
    IsComplexPole k
        (2 * (legendreK √(1 - k ^ 2) : ℂ) * I - (z + 2 * (legendreK k : ℂ)) +
          if sgn then (νi : ℂ) else -(νi : ℂ)) ↔
      IsComplexPole k (z - if sgn then (νi : ℂ) else -(νi : ℂ)) := by
  rw [show 2 * (legendreK √(1 - k ^ 2) : ℂ) * I - (z + 2 * (legendreK k : ℂ)) +
        (if sgn then (νi : ℂ) else -(νi : ℂ)) =
      2 * I * (legendreK √(1 - k ^ 2) : ℂ) -
        ((z - if sgn then (νi : ℂ) else -(νi : ℂ)) + 2 * (legendreK k : ℂ)) by ring]
  exact isComplexPole_two_mul_K'_mul_I_sub_add_two_mul_K_iff hk0 hk1 _

/-- Well-defined evaluation of `complexInvA` at any non-pole point `φ(z)`, independent of the
chosen preimage. -/
theorem complexInvA_apply_param {A1 A2 A3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (hA1 : A1 ≠ 0) (hA2 : A2 ≠ 0) (hA3 : A3 ≠ 0) (sgn : Bool) (νi : ℝ) {z : ℂ}
    (hz : ¬ IsComplexPole k z) :
    complexInvA A1 A2 A3 k sgn νi (complexParamA A1 A2 A3 k z) =
      complexParamA A1 A2 A3 k
        (2 * (legendreK √(1 - k ^ 2) : ℂ) * I - (z + 2 * (legendreK k : ℂ)) +
          if sgn then (νi : ℂ) else -(νi : ℂ)) := by
  have hex : ∃ w : ℂ, ¬ IsComplexPole k w ∧
      complexParamA A1 A2 A3 k w = complexParamA A1 A2 A3 k z := ⟨z, hz, rfl⟩
  simp only [complexInvA_def, hex, ↓reduceDIte]
  obtain ⟨hw_np, hw_eq⟩ := Classical.choose_spec hex
  set w := Classical.choose hex
  obtain ⟨m, n, hmn⟩ := (complexParamA_eq_iff hk0 hk1 hA1 hA2 hA3 hw_np hz).1 hw_eq
  have harg : 2 * (legendreK √(1 - k ^ 2) : ℂ) * I - (w + 2 * (legendreK k : ℂ)) +
        (if sgn then (νi : ℂ) else -(νi : ℂ)) =
      (2 * (legendreK √(1 - k ^ 2) : ℂ) * I - (z + 2 * (legendreK k : ℂ)) +
        if sgn then (νi : ℂ) else -(νi : ℂ)) +
        4 * ((-m : ℤ) : ℂ) * (legendreK k : ℂ) +
        4 * ((-n : ℤ) : ℂ) * (legendreK √(1 - k ^ 2) : ℂ) * I := by
    push_cast; linear_combination -hmn
  rw [harg, complexParamA_add_four_mul_int hk0 hk1 _ (-m) (-n)]

/-- Well-defined evaluation of `complexInvB` at any non-pole point `φ(z)`, independent of the
chosen preimage. -/
theorem complexInvB_apply_param {B1 B2 B3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0) (hB3 : B3 ≠ 0) (sgn : Bool) (νi : ℝ) {z : ℂ}
    (hz : ¬ IsComplexPole k z) :
    complexInvB B1 B2 B3 k sgn νi (complexParamB B1 B2 B3 k z) =
      complexParamB B1 B2 B3 k
        (2 * (legendreK √(1 - k ^ 2) : ℂ) * I - (z + 2 * (legendreK k : ℂ)) +
          if sgn then (νi : ℂ) else -(νi : ℂ)) := by
  have hex : ∃ w : ℂ, ¬ IsComplexPole k w ∧
      complexParamB B1 B2 B3 k w = complexParamB B1 B2 B3 k z := ⟨z, hz, rfl⟩
  simp only [complexInvB_def, hex, ↓reduceDIte]
  obtain ⟨hw_np, hw_eq⟩ := Classical.choose_spec hex
  set w := Classical.choose hex
  obtain ⟨m, n, hmn⟩ := (complexParamB_eq_iff hk0 hk1 hB1 hB2 hB3 hw_np hz).1 hw_eq
  have harg : 2 * (legendreK √(1 - k ^ 2) : ℂ) * I - (w + 2 * (legendreK k : ℂ)) +
        (if sgn then (νi : ℂ) else -(νi : ℂ)) =
      (2 * (legendreK √(1 - k ^ 2) : ℂ) * I - (z + 2 * (legendreK k : ℂ)) +
        if sgn then (νi : ℂ) else -(νi : ℂ)) +
        4 * ((-m : ℤ) : ℂ) * (legendreK k : ℂ) +
        4 * ((-n : ℤ) : ℂ) * (legendreK √(1 - k ^ 2) : ℂ) * I := by
    push_cast; linear_combination -hmn
  rw [harg, complexParamB_add_four_mul_int hk0 hk1 _ (-m) (-n)]

/-- `complexInvA` maps `φ(z)` into `complexCurveA` whenever `z` and `z ∓ ν_i` are off poles. -/
theorem complexInvA_mapsTo_complexCurveA {A1 A2 A3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (hA1 : A1 ≠ 0) (hA2 : A2 ≠ 0) (hA3 : A3 ≠ 0) (sgn : Bool) (νi : ℝ) {z : ℂ}
    (hz : ¬ IsComplexPole k z)
    (hz' : ¬ IsComplexPole k (z - if sgn then (νi : ℂ) else -(νi : ℂ))) :
    complexInvA A1 A2 A3 k sgn νi (complexParamA A1 A2 A3 k z) ∈ complexCurveA A1 A2 A3 k := by
  rw [complexInvA_apply_param hk0 hk1 hA1 hA2 hA3 sgn νi hz]
  exact complexParamA_mem_complexCurveA hk0 hk1
    ((isComplexPole_complexInv_arg_iff hk0 hk1 sgn νi z).not.2 hz')

/-- `complexInvB` maps `φ(z)` into `complexCurveB` whenever `z` and `z ∓ ν_i` are off poles. -/
theorem complexInvB_mapsTo_complexCurveB {B1 B2 B3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0) (hB3 : B3 ≠ 0) (sgn : Bool) (νi : ℝ) {z : ℂ}
    (hz : ¬ IsComplexPole k z)
    (hz' : ¬ IsComplexPole k (z - if sgn then (νi : ℂ) else -(νi : ℂ))) :
    complexInvB B1 B2 B3 k sgn νi (complexParamB B1 B2 B3 k z) ∈ complexCurveB B1 B2 B3 k := by
  rw [complexInvB_apply_param hk0 hk1 hB1 hB2 hB3 sgn νi hz]
  exact complexParamB_mem_complexCurveB hk0 hk1
    ((isComplexPole_complexInv_arg_iff hk0 hk1 sgn νi z).not.2 hz')

/-- `complexInvA` is an involution at every non-pole `φ(z)` whose image stays off poles. -/
theorem complexInvA_involutive {A1 A2 A3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (hA1 : A1 ≠ 0) (hA2 : A2 ≠ 0) (hA3 : A3 ≠ 0) (sgn : Bool) (νi : ℝ) {z : ℂ}
    (hz : ¬ IsComplexPole k z)
    (hz' : ¬ IsComplexPole k (z - if sgn then (νi : ℂ) else -(νi : ℂ))) :
    complexInvA A1 A2 A3 k sgn νi
        (complexInvA A1 A2 A3 k sgn νi (complexParamA A1 A2 A3 k z)) =
      complexParamA A1 A2 A3 k z := by
  have hnp' := (isComplexPole_complexInv_arg_iff hk0 hk1 sgn νi z).not.2 hz'
  rw [complexInvA_apply_param hk0 hk1 hA1 hA2 hA3 sgn νi hz,
    complexInvA_apply_param hk0 hk1 hA1 hA2 hA3 sgn νi hnp']
  congr 1; ring

/-- `complexInvB` is an involution at every non-pole `φ(z)` whose image stays off poles. -/
theorem complexInvB_involutive {B1 B2 B3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0) (hB3 : B3 ≠ 0) (sgn : Bool) (νi : ℝ) {z : ℂ}
    (hz : ¬ IsComplexPole k z)
    (hz' : ¬ IsComplexPole k (z - if sgn then (νi : ℂ) else -(νi : ℂ))) :
    complexInvB B1 B2 B3 k sgn νi
        (complexInvB B1 B2 B3 k sgn νi (complexParamB B1 B2 B3 k z)) =
      complexParamB B1 B2 B3 k z := by
  have hnp' := (isComplexPole_complexInv_arg_iff hk0 hk1 sgn νi z).not.2 hz'
  rw [complexInvB_apply_param hk0 hk1 hB1 hB2 hB3 sgn νi hz,
    complexInvB_apply_param hk0 hk1 hB1 hB2 hB3 sgn νi hnp']
  congr 1; ring

/-- Point-level involution property of `complexInvA` for every `p ∈ ℭ` with `ι^±_{ν_i}(p) ∈ ℭ`. -/
theorem complexInvA_involutive_of_mem {A1 A2 A3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (hA1 : A1 ≠ 0) (hA2 : A2 ≠ 0) (hA3 : A3 ≠ 0) (sgn : Bool) (νi : ℝ) {p : Fin 3 → ℂ}
    (hp : p ∈ complexCurveA A1 A2 A3 k)
    (himg : complexInvA A1 A2 A3 k sgn νi p ∈ complexCurveA A1 A2 A3 k) :
    complexInvA A1 A2 A3 k sgn νi (complexInvA A1 A2 A3 k sgn νi p) = p := by
  obtain ⟨z, _, hz, rfl⟩ := (mem_complexCurveA_iff A1 A2 A3 k p).1 hp
  rw [complexInvA_apply_param hk0 hk1 hA1 hA2 hA3 sgn νi hz] at himg
  obtain ⟨w, _, hw, hweq⟩ := (mem_complexCurveA_iff A1 A2 A3 k _).1 himg
  have hnp' : ¬ IsComplexPole k
      (2 * (legendreK √(1 - k ^ 2) : ℂ) * I - (z + 2 * (legendreK k : ℂ)) +
        if sgn then (νi : ℂ) else -(νi : ℂ)) := by
    intro hpole
    set z' := 2 * (legendreK √(1 - k ^ 2) : ℂ) * I - (z + 2 * (legendreK k : ℂ)) +
      if sgn then (νi : ℂ) else -(νi : ℂ)
    have hden : complexDen k z' = 0 :=
      (isComplexPole_iff_den_eq_zero k z').1 hpole
    have hcn_z' : complexCn k z' = 0 := by
      rw [complexCn_def, hden, Complex.ofReal_zero, div_zero]
    have hsn_z' : complexSn k z' = 0 := by
      rw [complexSn_def, hden, Complex.ofReal_zero, div_zero]
    have h0 : complexCn k w = 0 := by
      have h := congrFun hweq 0
      simp only [complexParamA_zero, hcn_z', mul_zero] at h
      exact (mul_eq_zero.1 h).resolve_left (Complex.ofReal_ne_zero.2 hA1)
    have h1 : complexSn k w = 0 := by
      have h := congrFun hweq 1
      simp only [complexParamA_one, hsn_z', mul_zero] at h
      exact (mul_eq_zero.1 h).resolve_left (Complex.ofReal_ne_zero.2 hA2)
    have hsc := complexSn_sq_add_complexCn_sq hk1 hw
    rw [h0, h1] at hsc; norm_num at hsc
  exact complexInvA_involutive hk0 hk1 hA1 hA2 hA3 sgn νi hz
    ((isComplexPole_complexInv_arg_iff hk0 hk1 sgn νi z).not.1 hnp')

/-- Point-level involution property of `complexInvB` for every `p ∈ ℭ` with `ι^±_{ν_i}(p) ∈ ℭ`. -/
theorem complexInvB_involutive_of_mem {B1 B2 B3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0) (hB3 : B3 ≠ 0) (sgn : Bool) (νi : ℝ) {p : Fin 3 → ℂ}
    (hp : p ∈ complexCurveB B1 B2 B3 k)
    (himg : complexInvB B1 B2 B3 k sgn νi p ∈ complexCurveB B1 B2 B3 k) :
    complexInvB B1 B2 B3 k sgn νi (complexInvB B1 B2 B3 k sgn νi p) = p := by
  obtain ⟨z, _, hz, rfl⟩ := (mem_complexCurveB_iff B1 B2 B3 k p).1 hp
  rw [complexInvB_apply_param hk0 hk1 hB1 hB2 hB3 sgn νi hz] at himg
  obtain ⟨w, _, hw, hweq⟩ := (mem_complexCurveB_iff B1 B2 B3 k _).1 himg
  have hnp' : ¬ IsComplexPole k
      (2 * (legendreK √(1 - k ^ 2) : ℂ) * I - (z + 2 * (legendreK k : ℂ)) +
        if sgn then (νi : ℂ) else -(νi : ℂ)) := by
    intro hpole
    set z' := 2 * (legendreK √(1 - k ^ 2) : ℂ) * I - (z + 2 * (legendreK k : ℂ)) +
      if sgn then (νi : ℂ) else -(νi : ℂ)
    have hden : complexDen k z' = 0 :=
      (isComplexPole_iff_den_eq_zero k z').1 hpole
    have hsn_z' : complexSn k z' = 0 := by
      rw [complexSn_def, hden, Complex.ofReal_zero, div_zero]
    have hcn_z' : complexCn k z' = 0 := by
      rw [complexCn_def, hden, Complex.ofReal_zero, div_zero]
    have h1 : complexSn k w = 0 := by
      have h := congrFun hweq 1
      simp only [complexParamB_one, hsn_z', mul_zero] at h
      exact (mul_eq_zero.1 h).resolve_left (Complex.ofReal_ne_zero.2 hB2)
    have h2 : complexCn k w = 0 := by
      have h := congrFun hweq 2
      simp only [complexParamB_two, hcn_z', mul_zero] at h
      exact (mul_eq_zero.1 h).resolve_left (Complex.ofReal_ne_zero.2 hB3)
    have hsc := complexSn_sq_add_complexCn_sq hk1 hw
    rw [h1, h2] at hsc; norm_num at hsc
  exact complexInvB_involutive hk0 hk1 hB1 hB2 hB3 sgn νi hz
    ((isComplexPole_complexInv_arg_iff hk0 hk1 sgn νi z).not.1 hnp')

/-- Action of `complexInvA` on both real components of `paramA`: swaps components and sends
`u ↦ -u ± ν_i`, agreeing with the real ruling maps `τ_{ν_i}` when `sgn = false`. -/
theorem complexInvA_ofReal_paramA {A1 A2 A3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (hA1 : A1 ≠ 0) (hA2 : A2 ≠ 0) (hA3 : A3 ≠ 0) (sgn : Bool) (νi : ℝ)
    (comp : Bool) (u : ℝ) :
    complexInvA A1 A2 A3 k sgn νi (ofRealVec (paramA A1 A2 A3 k comp u)) =
      ofRealVec (paramA A1 A2 A3 k (!comp) (-u + if sgn then νi else -νi)) := by
  cases comp
  · rw [show ofRealVec (paramA A1 A2 A3 k false u) =
        complexParamA A1 A2 A3 k
          (2 * (legendreK √(1 - k ^ 2) : ℂ) * I - (((-u : ℝ) : ℂ) + 2 * (legendreK k : ℂ))) by
      rw [complexParamA_realSlice_neg hk0 hk1 (-u), neg_neg],
      complexInvA_apply_param hk0 hk1 hA1 hA2 hA3 sgn νi
        (not_isComplexPole_realSlice_neg hk0 hk1 (-u))]
    have harg : 2 * (legendreK √(1 - k ^ 2) : ℂ) * I -
          (2 * (legendreK √(1 - k ^ 2) : ℂ) * I - (((-u : ℝ) : ℂ) + 2 * (legendreK k : ℂ)) +
            2 * (legendreK k : ℂ)) + (if sgn then (νi : ℂ) else -(νi : ℂ)) =
        ((-u + if sgn then νi else -νi : ℝ) : ℂ) := by
      cases sgn <;> simp <;> ring
    rw [harg, complexParamA_ofReal]; rfl
  · rw [← complexParamA_ofReal,
      complexInvA_apply_param hk0 hk1 hA1 hA2 hA3 sgn νi (not_isComplexPole_ofReal k u)]
    have harg : 2 * (legendreK √(1 - k ^ 2) : ℂ) * I - ((u : ℂ) + 2 * (legendreK k : ℂ)) +
          (if sgn then (νi : ℂ) else -(νi : ℂ)) =
        2 * (legendreK √(1 - k ^ 2) : ℂ) * I -
          (((u - if sgn then νi else -νi : ℝ) : ℂ) + 2 * (legendreK k : ℂ)) := by
      cases sgn <;> simp <;> ring
    rw [harg, complexParamA_realSlice_neg hk0 hk1]
    congr 2; cases sgn <;> simp <;> ring

/-- Action of `complexInvB` on both real components of `paramB`: swaps components and sends
`u ↦ -u ± ν_i`, agreeing with the real ruling maps `τ_{ν_i}` when `sgn = false`. -/
theorem complexInvB_ofReal_paramB {B1 B2 B3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0) (hB3 : B3 ≠ 0) (sgn : Bool) (νi : ℝ)
    (comp : Bool) (u : ℝ) :
    complexInvB B1 B2 B3 k sgn νi (ofRealVec (paramB B1 B2 B3 k comp u)) =
      ofRealVec (paramB B1 B2 B3 k (!comp) (-u + if sgn then νi else -νi)) := by
  cases comp
  · rw [show ofRealVec (paramB B1 B2 B3 k false u) =
        complexParamB B1 B2 B3 k
          (2 * (legendreK √(1 - k ^ 2) : ℂ) * I - (((-u : ℝ) : ℂ) + 2 * (legendreK k : ℂ))) by
      rw [complexParamB_realSlice_neg hk0 hk1 (-u), neg_neg],
      complexInvB_apply_param hk0 hk1 hB1 hB2 hB3 sgn νi
        (not_isComplexPole_realSlice_neg hk0 hk1 (-u))]
    have harg : 2 * (legendreK √(1 - k ^ 2) : ℂ) * I -
          (2 * (legendreK √(1 - k ^ 2) : ℂ) * I - (((-u : ℝ) : ℂ) + 2 * (legendreK k : ℂ)) +
            2 * (legendreK k : ℂ)) + (if sgn then (νi : ℂ) else -(νi : ℂ)) =
        ((-u + if sgn then νi else -νi : ℝ) : ℂ) := by
      cases sgn <;> simp <;> ring
    rw [harg, complexParamB_ofReal]; rfl
  · rw [← complexParamB_ofReal,
      complexInvB_apply_param hk0 hk1 hB1 hB2 hB3 sgn νi (not_isComplexPole_ofReal k u)]
    have harg : 2 * (legendreK √(1 - k ^ 2) : ℂ) * I - ((u : ℂ) + 2 * (legendreK k : ℂ)) +
          (if sgn then (νi : ℂ) else -(νi : ℂ)) =
        2 * (legendreK √(1 - k ^ 2) : ℂ) * I -
          (((u - if sgn then νi else -νi : ℝ) : ℂ) + 2 * (legendreK k : ℂ)) := by
      cases sgn <;> simp <;> ring
    rw [harg, complexParamB_realSlice_neg hk0 hk1]
    congr 2; cases sgn <;> simp <;> ring

/-- Unconditional involution property of `complexInvA` on both real slices of `ℭ`. -/
theorem complexInvA_involutive_ofReal_paramA {A1 A2 A3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (hA1 : A1 ≠ 0) (hA2 : A2 ≠ 0) (hA3 : A3 ≠ 0) (sgn : Bool) (νi : ℝ)
    (comp : Bool) (u : ℝ) :
    complexInvA A1 A2 A3 k sgn νi
        (complexInvA A1 A2 A3 k sgn νi (ofRealVec (paramA A1 A2 A3 k comp u))) =
      ofRealVec (paramA A1 A2 A3 k comp u) := by
  rw [complexInvA_ofReal_paramA hk0 hk1 hA1 hA2 hA3 sgn νi comp u,
    complexInvA_ofReal_paramA hk0 hk1 hA1 hA2 hA3 sgn νi (!comp), Bool.not_not]
  congr 2; ring

/-- Unconditional involution property of `complexInvB` on both real slices of `ℭ`. -/
theorem complexInvB_involutive_ofReal_paramB {B1 B2 B3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0) (hB3 : B3 ≠ 0) (sgn : Bool) (νi : ℝ)
    (comp : Bool) (u : ℝ) :
    complexInvB B1 B2 B3 k sgn νi
        (complexInvB B1 B2 B3 k sgn νi (ofRealVec (paramB B1 B2 B3 k comp u))) =
      ofRealVec (paramB B1 B2 B3 k comp u) := by
  rw [complexInvB_ofReal_paramB hk0 hk1 hB1 hB2 hB3 sgn νi comp u,
    complexInvB_ofReal_paramB hk0 hk1 hB1 hB2 hB3 sgn νi (!comp), Bool.not_not]
  congr 2; ring

/-! ### Composition of complex involutions equals the discrete time Euler top on `Re(ℭ)` -/

/-- Composition `ι^+_{ν_2} ∘ ι^-_{ν_1}` acts as translation `z ↦ z + ν_1 + ν_2` along
`complexParamA`. -/
theorem complexInvA_comp_apply_param {A1 A2 A3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (hA1 : A1 ≠ 0) (hA2 : A2 ≠ 0) (hA3 : A3 ≠ 0) (ν1 ν2 : ℝ) {z : ℂ}
    (hz : ¬ IsComplexPole k z) (hz1 : ¬ IsComplexPole k (z + (ν1 : ℂ))) :
    complexInvA A1 A2 A3 k true ν2
        (complexInvA A1 A2 A3 k false ν1 (complexParamA A1 A2 A3 k z)) =
      complexParamA A1 A2 A3 k (z + ((ν1 + ν2 : ℝ) : ℂ)) := by
  have hnp1 : ¬ IsComplexPole k
      (2 * (legendreK √(1 - k ^ 2) : ℂ) * I - (z + 2 * (legendreK k : ℂ)) +
        if false then (ν1 : ℂ) else -(ν1 : ℂ)) := by
    rw [isComplexPole_complexInv_arg_iff hk0 hk1 false ν1 z]
    simpa [sub_neg_eq_add] using hz1
  rw [complexInvA_apply_param hk0 hk1 hA1 hA2 hA3 false ν1 hz,
    complexInvA_apply_param hk0 hk1 hA1 hA2 hA3 true ν2 hnp1]
  congr 1; simp; ring

/-- Composition `ι^+_{ν_2} ∘ ι^-_{ν_1}` acts as translation `z ↦ z + ν_1 + ν_2` along
`complexParamB`. -/
theorem complexInvB_comp_apply_param {B1 B2 B3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0) (hB3 : B3 ≠ 0) (ν1 ν2 : ℝ) {z : ℂ}
    (hz : ¬ IsComplexPole k z) (hz1 : ¬ IsComplexPole k (z + (ν1 : ℂ))) :
    complexInvB B1 B2 B3 k true ν2
        (complexInvB B1 B2 B3 k false ν1 (complexParamB B1 B2 B3 k z)) =
      complexParamB B1 B2 B3 k (z + ((ν1 + ν2 : ℝ) : ℂ)) := by
  have hnp1 : ¬ IsComplexPole k
      (2 * (legendreK √(1 - k ^ 2) : ℂ) * I - (z + 2 * (legendreK k : ℂ)) +
        if false then (ν1 : ℂ) else -(ν1 : ℂ)) := by
    rw [isComplexPole_complexInv_arg_iff hk0 hk1 false ν1 z]
    simpa [sub_neg_eq_add] using hz1
  rw [complexInvB_apply_param hk0 hk1 hB1 hB2 hB3 false ν1 hz,
    complexInvB_apply_param hk0 hk1 hB1 hB2 hB3 true ν2 hnp1]
  congr 1; simp; ring

/-- Case (a): `ι^+_{ν_2} ∘ ι^-_{ν_1}` coincides with `discreteEulerTop δ` on every parameterized
real point `v^a_±(u_0)` when `ν_1 + ν_2 = ν`. -/
theorem complexInvA_comp_ofReal_paramA {δ : Fin 3 → ℝ} {F1 F3 A1 A2 A3 ν1 ν2 : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F1 < F3⁻¹) (hP : IsParamASq δ F1 F3 A1 A2 A3 (modA F1 F3))
    (hsign : 0 < A1 * A2 * A3) (hν : ν1 + ν2 = ellipticStepA F1 F3)
    (comp : Bool) (u0 : ℝ) :
    complexInvA A1 A2 A3 (modA F1 F3) true ν2
        (complexInvA A1 A2 A3 (modA F1 F3) false ν1
          (ofRealVec (paramA A1 A2 A3 (modA F1 F3) comp u0))) =
      ofRealVec (discreteEulerTop δ (paramA A1 A2 A3 (modA F1 F3) comp u0)) := by
  have hk0 := modA_sq_pos hF11 hF3
  have hk1 := modA_sq_lt_one hF11 hF3 hcase
  have hne : A1 * A2 * A3 ≠ 0 := hsign.ne'
  have hA1 : A1 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have hA2 : A2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have hA3 : A3 ≠ 0 := right_ne_zero_of_mul hne
  rw [complexInvA_ofReal_paramA hk0 hk1 hA1 hA2 hA3 false ν1 comp u0,
    complexInvA_ofReal_paramA hk0 hk1 hA1 hA2 hA3 true ν2 (!comp),
    Bool.not_not, discreteEulerTop_paramA hδ hF10 hF11 hF3 hcase hP hsign comp u0]
  congr 2; simp only [↓reduceIte, Bool.false_eq_true]; linarith

/-- Case (b): `ι^+_{ν_2} ∘ ι^-_{ν_1}` coincides with `discreteEulerTop δ` on every parameterized
real point `v^b_±(u_0)` when `ν_1 + ν_2 = ν`. -/
theorem complexInvB_comp_ofReal_paramB {δ : Fin 3 → ℝ} {F1 F3 B1 B2 B3 ν1 ν2 : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F3⁻¹ < F1) (hP : IsParamBSq δ F1 F3 B1 B2 B3 (modB F1 F3))
    (hsign : 0 < B1 * B2 * B3) (hν : ν1 + ν2 = ellipticStepB F1 F3)
    (comp : Bool) (u0 : ℝ) :
    complexInvB B1 B2 B3 (modB F1 F3) true ν2
        (complexInvB B1 B2 B3 (modB F1 F3) false ν1
          (ofRealVec (paramB B1 B2 B3 (modB F1 F3) comp u0))) =
      ofRealVec (discreteEulerTop δ (paramB B1 B2 B3 (modB F1 F3) comp u0)) := by
  have hk0 := modB_sq_pos hF11 hF3
  have hk1 := modB_sq_lt_one hF11 hF3 hcase
  have hne : B1 * B2 * B3 ≠ 0 := hsign.ne'
  have hB1 : B1 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have hB2 : B2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have hB3 : B3 ≠ 0 := right_ne_zero_of_mul hne
  rw [complexInvB_ofReal_paramB hk0 hk1 hB1 hB2 hB3 false ν1 comp u0,
    complexInvB_ofReal_paramB hk0 hk1 hB1 hB2 hB3 true ν2 (!comp),
    Bool.not_not, discreteEulerTop_paramB hδ hF10 hF11 hF3 hcase hP hsign comp u0]
  congr 2; simp only [↓reduceIte, Bool.false_eq_true]; linarith

/-- Case (a): `ι^+_{ν_2} ∘ ι^-_{ν_1}` coincides with `discreteEulerTop δ` at every real point
`X ∈ C_1 ∩ C_3` when `ν_1 + ν_2 = ν`. -/
theorem complexInvA_comp_eq_discreteEulerTop {δ : Fin 3 → ℝ} {F1 F3 A1 A2 A3 ν1 ν2 : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F1 < F3⁻¹) (hP : IsParamASq δ F1 F3 A1 A2 A3 (modA F1 F3))
    (hsign : 0 < A1 * A2 * A3) (hν : ν1 + ν2 = ellipticStepA F1 F3)
    {X : Fin 3 → ℝ} (hX : X ∈ cylinder1 δ F1 ∩ cylinder3 δ F3) :
    complexInvA A1 A2 A3 (modA F1 F3) true ν2
        (complexInvA A1 A2 A3 (modA F1 F3) false ν1 (ofRealVec X)) =
      ofRealVec (discreteEulerTop δ X) := by
  obtain ⟨comp, u0, _, rfl⟩ := exists_mem_Ico_paramA_eq hF10 hF11 hF3 hcase hP hX
  exact complexInvA_comp_ofReal_paramA hδ hF10 hF11 hF3 hcase hP hsign hν comp u0

/-- Case (b): `ι^+_{ν_2} ∘ ι^-_{ν_1}` coincides with `discreteEulerTop δ` at every real point
`X ∈ C_1 ∩ C_3` when `ν_1 + ν_2 = ν`. -/
theorem complexInvB_comp_eq_discreteEulerTop {δ : Fin 3 → ℝ} {F1 F3 B1 B2 B3 ν1 ν2 : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F3⁻¹ < F1) (hP : IsParamBSq δ F1 F3 B1 B2 B3 (modB F1 F3))
    (hsign : 0 < B1 * B2 * B3) (hν : ν1 + ν2 = ellipticStepB F1 F3)
    {X : Fin 3 → ℝ} (hX : X ∈ cylinder1 δ F1 ∩ cylinder3 δ F3) :
    complexInvB B1 B2 B3 (modB F1 F3) true ν2
        (complexInvB B1 B2 B3 (modB F1 F3) false ν1 (ofRealVec X)) =
      ofRealVec (discreteEulerTop δ X) := by
  obtain ⟨comp, u0, _, rfl⟩ := exists_mem_Ico_paramB_eq hF10 hF11 hF3 hcase hP hX
  exact complexInvB_comp_ofReal_paramB hδ hF10 hF11 hF3 hcase hP hsign hν comp u0

/-! ### Four-point coplanarity determinant and printed quadruple counterexample -/

private lemma forall_fin_four {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := fun i ↦ by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Four-point affine coplanarity on `complexParamA`: if `z₁ + z₂ + z₃ + z₄ = 0` away from poles,
the 4×4 affine determinant of `φ(z₁), φ(z₂), φ(z₃), φ(z₄)` vanishes. -/
theorem det_complexParamA_four_point_eq_zero {A1 A2 A3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    {z₁ z₂ z₃ z₄ : ℂ}
    (h₁ : ¬ IsComplexPole k z₁) (h₂ : ¬ IsComplexPole k z₂)
    (h₃ : ¬ IsComplexPole k z₃) (h₄ : ¬ IsComplexPole k z₄)
    (hsum : z₁ + z₂ + z₃ + z₄ = 0) :
    let φ := complexParamA A1 A2 A3 k
    Matrix.det ![![φ z₁ 0, φ z₁ 1, φ z₁ 2, 1],
                 ![φ z₂ 0, φ z₂ 1, φ z₂ 2, 1],
                 ![φ z₃ 0, φ z₃ 1, φ z₃ 2, 1],
                 ![φ z₄ 0, φ z₄ 1, φ z₄ 2, 1]] = 0 := by
  dsimp only
  let J : Matrix (Fin 4) (Fin 4) ℂ :=
    ![![complexCn k z₁, complexSn k z₁, complexDn k z₁, 1],
      ![complexCn k z₂, complexSn k z₂, complexDn k z₂, 1],
      ![complexCn k z₃, complexSn k z₃, complexDn k z₃, 1],
      ![complexCn k z₄, complexSn k z₄, complexDn k z₄, 1]]
  let D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![(A1 : ℂ), (A2 : ℂ), (A3 : ℂ), 1]
  have hfac :
      (![![complexParamA A1 A2 A3 k z₁ 0, complexParamA A1 A2 A3 k z₁ 1,
           complexParamA A1 A2 A3 k z₁ 2, 1],
         ![complexParamA A1 A2 A3 k z₂ 0, complexParamA A1 A2 A3 k z₂ 1,
           complexParamA A1 A2 A3 k z₂ 2, 1],
         ![complexParamA A1 A2 A3 k z₃ 0, complexParamA A1 A2 A3 k z₃ 1,
           complexParamA A1 A2 A3 k z₃ 2, 1],
         ![complexParamA A1 A2 A3 k z₄ 0, complexParamA A1 A2 A3 k z₄ 1,
           complexParamA A1 A2 A3 k z₄ 2, 1]] : Matrix (Fin 4) (Fin 4) ℂ) = J * D := by
    ext i j
    rw [Matrix.mul_diagonal]
    revert i j
    refine forall_fin_four ?_ ?_ ?_ ?_ <;>
      refine forall_fin_four ?_ ?_ ?_ ?_ <;>
        simp [J, mul_comm]
  rw [hfac, Matrix.det_mul,
    det_complex_four_point_eq_zero hk0 hk1 h₁ h₂ h₃ h₄ hsum, zero_mul]

/-- Four-point affine coplanarity on `complexParamB`: if `z₁ + z₂ + z₃ + z₄ = 0` away from poles,
the 4×4 affine determinant of `φ(z₁), φ(z₂), φ(z₃), φ(z₄)` vanishes. -/
theorem det_complexParamB_four_point_eq_zero {B1 B2 B3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    {z₁ z₂ z₃ z₄ : ℂ}
    (h₁ : ¬ IsComplexPole k z₁) (h₂ : ¬ IsComplexPole k z₂)
    (h₃ : ¬ IsComplexPole k z₃) (h₄ : ¬ IsComplexPole k z₄)
    (hsum : z₁ + z₂ + z₃ + z₄ = 0) :
    let φ := complexParamB B1 B2 B3 k
    Matrix.det ![![φ z₁ 0, φ z₁ 1, φ z₁ 2, 1],
                 ![φ z₂ 0, φ z₂ 1, φ z₂ 2, 1],
                 ![φ z₃ 0, φ z₃ 1, φ z₃ 2, 1],
                 ![φ z₄ 0, φ z₄ 1, φ z₄ 2, 1]] = 0 := by
  dsimp only
  let J : Matrix (Fin 4) (Fin 4) ℂ :=
    ![![complexCn k z₁, complexSn k z₁, complexDn k z₁, 1],
      ![complexCn k z₂, complexSn k z₂, complexDn k z₂, 1],
      ![complexCn k z₃, complexSn k z₃, complexDn k z₃, 1],
      ![complexCn k z₄, complexSn k z₄, complexDn k z₄, 1]]
  let P : Matrix (Fin 4) (Fin 4) ℂ :=
    ![![0, 0, (B3 : ℂ), 0], ![0, (B2 : ℂ), 0, 0], ![(B1 : ℂ), 0, 0, 0], ![0, 0, 0, 1]]
  have hfac :
      (![![complexParamB B1 B2 B3 k z₁ 0, complexParamB B1 B2 B3 k z₁ 1,
           complexParamB B1 B2 B3 k z₁ 2, 1],
         ![complexParamB B1 B2 B3 k z₂ 0, complexParamB B1 B2 B3 k z₂ 1,
           complexParamB B1 B2 B3 k z₂ 2, 1],
         ![complexParamB B1 B2 B3 k z₃ 0, complexParamB B1 B2 B3 k z₃ 1,
           complexParamB B1 B2 B3 k z₃ 2, 1],
         ![complexParamB B1 B2 B3 k z₄ 0, complexParamB B1 B2 B3 k z₄ 1,
           complexParamB B1 B2 B3 k z₄ 2, 1]] : Matrix (Fin 4) (Fin 4) ℂ) = J * P := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    revert i j
    refine forall_fin_four ?_ ?_ ?_ ?_ <;>
      refine forall_fin_four ?_ ?_ ?_ ?_ <;>
        simp [J, P, mul_comm]
  rw [hfac, Matrix.det_mul,
    det_complex_four_point_eq_zero hk0 hk1 h₁ h₂ h₃ h₄ hsum, zero_mul]

private lemma real_four_point_det_zero_of_complex {p₁ p₂ p₃ p₄ : Fin 3 → ℝ}
    (h : Matrix.det
        ![![ofRealVec p₁ 0, ofRealVec p₁ 1, ofRealVec p₁ 2, 1],
          ![ofRealVec p₂ 0, ofRealVec p₂ 1, ofRealVec p₂ 2, 1],
          ![ofRealVec p₃ 0, ofRealVec p₃ 1, ofRealVec p₃ 2, 1],
          ![ofRealVec p₄ 0, ofRealVec p₄ 1, ofRealVec p₄ 2, 1]] = 0) :
    Matrix.det
        ![![p₁ 0, p₁ 1, p₁ 2, 1],
          ![p₂ 0, p₂ 1, p₂ 2, 1],
          ![p₃ 0, p₃ 1, p₃ 2, 1],
          ![p₄ 0, p₄ 1, p₄ 2, 1]] = 0 := by
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![p₁ 0, p₁ 1, p₁ 2, 1],
      ![p₂ 0, p₂ 1, p₂ 2, 1],
      ![p₃ 0, p₃ 1, p₃ 2, 1],
      ![p₄ 0, p₄ 1, p₄ 2, 1]]
  have hmap : Complex.ofRealHom.mapMatrix M =
      (![![ofRealVec p₁ 0, ofRealVec p₁ 1, ofRealVec p₁ 2, 1],
         ![ofRealVec p₂ 0, ofRealVec p₂ 1, ofRealVec p₂ 2, 1],
         ![ofRealVec p₃ 0, ofRealVec p₃ 1, ofRealVec p₃ 2, 1],
         ![ofRealVec p₄ 0, ofRealVec p₄ 1, ofRealVec p₄ 2, 1]] : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    revert i j
    refine forall_fin_four ?_ ?_ ?_ ?_ <;> refine forall_fin_four ?_ ?_ ?_ ?_ <;> simp [M]
  have hdet : ((M.det : ℝ) : ℂ) = 0 := by
    calc ((M.det : ℝ) : ℂ) = Complex.ofRealHom M.det := rfl
      _ = (Complex.ofRealHom.mapMatrix M).det := Complex.ofRealHom.map_det M
      _ = 0 := by rw [hmap]; exact h
  exact Complex.ofReal_eq_zero.1 hdet

private lemma realSlice_preimage_pair {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (c : Bool) (u s : ℝ) :
    let K := (legendreK k : ℂ)
    let K' := (legendreK √(1 - k ^ 2) : ℂ)
    let z₁ : ℂ := if c then (u : ℂ) else 2 * K' * I - (((-u : ℝ) : ℂ) + 2 * K)
    let z₂ : ℂ := if c then 2 * K' * I - (((u - s : ℝ) : ℂ) + 2 * K) else ((-u + s : ℝ) : ℂ)
    ¬ IsComplexPole k z₁ ∧ ¬ IsComplexPole k z₂ ∧
      z₁ + z₂ = 2 * K' * I - 2 * K + (s : ℂ) := by
  cases c
  · refine ⟨not_isComplexPole_realSlice_neg hk0 hk1 (-u),
      not_isComplexPole_ofReal k (-u + s), ?_⟩
    simp; ring
  · refine ⟨not_isComplexPole_ofReal k u,
      not_isComplexPole_realSlice_neg hk0 hk1 (u - s), ?_⟩
    simp; ring

/-- Repaired real 4-point coplanarity in Case (a): for any components `c₁, c₂ : Bool` and any
`u₀, u₀', ν_i : ℝ`, the four points `v^a_{c₁}(u₀)`, `v^a_{¬c₁}(-u₀ - ν_i)`, `v^a_{c₂}(u₀')`,
`v^a_{¬c₂}(-u₀' + ν_i)` are coplanar. -/
theorem det_paramA_four_point_coplanar_eq_zero {A1 A2 A3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (c₁ c₂ : Bool) (u₀ u₀' νi : ℝ) :
    let p₁ := paramA A1 A2 A3 k c₁ u₀
    let p₂ := paramA A1 A2 A3 k (!c₁) (-u₀ - νi)
    let p₃ := paramA A1 A2 A3 k c₂ u₀'
    let p₄ := paramA A1 A2 A3 k (!c₂) (-u₀' + νi)
    Matrix.det ![![p₁ 0, p₁ 1, p₁ 2, 1],
                 ![p₂ 0, p₂ 1, p₂ 2, 1],
                 ![p₃ 0, p₃ 1, p₃ 2, 1],
                 ![p₄ 0, p₄ 1, p₄ 2, 1]] = 0 := by
  dsimp only
  let K : ℂ := (legendreK k : ℂ)
  let K' : ℂ := (legendreK √(1 - k ^ 2) : ℂ)
  let z₁ : ℂ := if c₁ then (u₀ : ℂ) else 2 * K' * I - (((-u₀ : ℝ) : ℂ) + 2 * K)
  let z₂ : ℂ := if c₁ then 2 * K' * I - (((u₀ - (-νi) : ℝ) : ℂ) + 2 * K)
    else ((-u₀ + (-νi) : ℝ) : ℂ)
  let z₃ : ℂ := if c₂ then (u₀' : ℂ) else 2 * K' * I - (((-u₀' : ℝ) : ℂ) + 2 * K)
  let z₄₀ : ℂ := if c₂ then 2 * K' * I - (((u₀' - νi : ℝ) : ℂ) + 2 * K) else ((-u₀' + νi : ℝ) : ℂ)
  let z₄ : ℂ := z₄₀ + 4 * (1 : ℤ) * K + 4 * (-1 : ℤ) * K' * I
  obtain ⟨h₁, h₂, hsum12⟩ := realSlice_preimage_pair hk0 hk1 c₁ u₀ (-νi)
  obtain ⟨h₃, h₄₀, hsum34⟩ := realSlice_preimage_pair hk0 hk1 c₂ u₀' νi
  have h₄ : ¬ IsComplexPole k z₄ := by
    have hp := isComplexPole_add_four_mul_int_iff hk0 hk1 z₄₀ 1 (-1)
    push_cast at hp
    have hz₄ : z₄ = z₄₀ + 4 * (1 : ℂ) * (legendreK k : ℂ) +
        4 * (-1 : ℂ) * (legendreK √(1 - k ^ 2) : ℂ) * I := by
      dsimp only [z₄, K, K']; push_cast; ring
    rw [hz₄, hp]
    exact h₄₀
  have hsum : z₁ + z₂ + z₃ + z₄ = 0 := by
    have h12 : z₁ + z₂ = 2 * K' * I - 2 * K + ((-νi : ℝ) : ℂ) := hsum12
    have h34 : z₃ + z₄₀ = 2 * K' * I - 2 * K + (νi : ℂ) := hsum34
    have hneg : ((-νi : ℝ) : ℂ) + (νi : ℂ) = 0 := by push_cast; ring
    dsimp only [z₄]
    push_cast
    linear_combination h12 + h34 + hneg
  have hp₁ : complexParamA A1 A2 A3 k z₁ = ofRealVec (paramA A1 A2 A3 k c₁ u₀) := by
    cases c₁
    · simp only [z₁, Bool.false_eq_true, ↓reduceIte, K, K']
      rw [complexParamA_realSlice_neg hk0 hk1 (-u₀), neg_neg]
    · simp only [z₁, ↓reduceIte, complexParamA_ofReal]
  have hp₂ : complexParamA A1 A2 A3 k z₂ = ofRealVec (paramA A1 A2 A3 k (!c₁) (-u₀ - νi)) := by
    cases c₁
    · simp only [z₂, Bool.false_eq_true, ↓reduceIte, Bool.not_false, complexParamA_ofReal,
        show -u₀ + -νi = -u₀ - νi by ring]
    · simp only [z₂, ↓reduceIte, Bool.not_true, K, K']
      rw [complexParamA_realSlice_neg hk0 hk1 (u₀ - -νi), show -(u₀ - -νi) = -u₀ - νi by ring]
  have hp₃ : complexParamA A1 A2 A3 k z₃ = ofRealVec (paramA A1 A2 A3 k c₂ u₀') := by
    cases c₂
    · simp only [z₃, Bool.false_eq_true, ↓reduceIte, K, K']
      rw [complexParamA_realSlice_neg hk0 hk1 (-u₀'), neg_neg]
    · simp only [z₃, ↓reduceIte, complexParamA_ofReal]
  have hp₄ : complexParamA A1 A2 A3 k z₄ = ofRealVec (paramA A1 A2 A3 k (!c₂) (-u₀' + νi)) := by
    rw [show complexParamA A1 A2 A3 k z₄ = complexParamA A1 A2 A3 k z₄₀ from
      complexParamA_add_four_mul_int hk0 hk1 z₄₀ 1 (-1)]
    cases c₂
    · simp only [z₄₀, Bool.false_eq_true, ↓reduceIte, Bool.not_false, complexParamA_ofReal]
    · simp only [z₄₀, ↓reduceIte, Bool.not_true, K, K']
      rw [complexParamA_realSlice_neg hk0 hk1 (u₀' - νi), show -(u₀' - νi) = -u₀' + νi by ring]
  apply real_four_point_det_zero_of_complex
  have hc := det_complexParamA_four_point_eq_zero (A1 := A1) (A2 := A2) (A3 := A3)
    (z₁ := z₁) (z₂ := z₂) (z₃ := z₃) (z₄ := z₄) hk0 hk1 h₁ h₂ h₃ h₄ hsum
  dsimp only at hc
  rwa [hp₁, hp₂, hp₃, hp₄] at hc

/-- Repaired real 4-point coplanarity in Case (b): for any components `c₁, c₂ : Bool` and any
`u₀, u₀', ν_i : ℝ`, the four points `v^b_{c₁}(u₀)`, `v^b_{¬c₁}(-u₀ - ν_i)`, `v^b_{c₂}(u₀')`,
`v^b_{¬c₂}(-u₀' + ν_i)` are coplanar. -/
theorem det_paramB_four_point_coplanar_eq_zero {B1 B2 B3 k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (c₁ c₂ : Bool) (u₀ u₀' νi : ℝ) :
    let p₁ := paramB B1 B2 B3 k c₁ u₀
    let p₂ := paramB B1 B2 B3 k (!c₁) (-u₀ - νi)
    let p₃ := paramB B1 B2 B3 k c₂ u₀'
    let p₄ := paramB B1 B2 B3 k (!c₂) (-u₀' + νi)
    Matrix.det ![![p₁ 0, p₁ 1, p₁ 2, 1],
                 ![p₂ 0, p₂ 1, p₂ 2, 1],
                 ![p₃ 0, p₃ 1, p₃ 2, 1],
                 ![p₄ 0, p₄ 1, p₄ 2, 1]] = 0 := by
  dsimp only
  let K : ℂ := (legendreK k : ℂ)
  let K' : ℂ := (legendreK √(1 - k ^ 2) : ℂ)
  let z₁ : ℂ := if c₁ then (u₀ : ℂ) else 2 * K' * I - (((-u₀ : ℝ) : ℂ) + 2 * K)
  let z₂ : ℂ := if c₁ then 2 * K' * I - (((u₀ - (-νi) : ℝ) : ℂ) + 2 * K)
    else ((-u₀ + (-νi) : ℝ) : ℂ)
  let z₃ : ℂ := if c₂ then (u₀' : ℂ) else 2 * K' * I - (((-u₀' : ℝ) : ℂ) + 2 * K)
  let z₄₀ : ℂ := if c₂ then 2 * K' * I - (((u₀' - νi : ℝ) : ℂ) + 2 * K) else ((-u₀' + νi : ℝ) : ℂ)
  let z₄ : ℂ := z₄₀ + 4 * (1 : ℤ) * K + 4 * (-1 : ℤ) * K' * I
  obtain ⟨h₁, h₂, hsum12⟩ := realSlice_preimage_pair hk0 hk1 c₁ u₀ (-νi)
  obtain ⟨h₃, h₄₀, hsum34⟩ := realSlice_preimage_pair hk0 hk1 c₂ u₀' νi
  have h₄ : ¬ IsComplexPole k z₄ := by
    have hp := isComplexPole_add_four_mul_int_iff hk0 hk1 z₄₀ 1 (-1)
    push_cast at hp
    have hz₄ : z₄ = z₄₀ + 4 * (1 : ℂ) * (legendreK k : ℂ) +
        4 * (-1 : ℂ) * (legendreK √(1 - k ^ 2) : ℂ) * I := by
      dsimp only [z₄, K, K']; push_cast; ring
    rw [hz₄, hp]
    exact h₄₀
  have hsum : z₁ + z₂ + z₃ + z₄ = 0 := by
    have h12 : z₁ + z₂ = 2 * K' * I - 2 * K + ((-νi : ℝ) : ℂ) := hsum12
    have h34 : z₃ + z₄₀ = 2 * K' * I - 2 * K + (νi : ℂ) := hsum34
    have hneg : ((-νi : ℝ) : ℂ) + (νi : ℂ) = 0 := by push_cast; ring
    dsimp only [z₄]
    push_cast
    linear_combination h12 + h34 + hneg
  have hp₁ : complexParamB B1 B2 B3 k z₁ = ofRealVec (paramB B1 B2 B3 k c₁ u₀) := by
    cases c₁
    · simp only [z₁, Bool.false_eq_true, ↓reduceIte, K, K']
      rw [complexParamB_realSlice_neg hk0 hk1 (-u₀), neg_neg]
    · simp only [z₁, ↓reduceIte, complexParamB_ofReal]
  have hp₂ : complexParamB B1 B2 B3 k z₂ = ofRealVec (paramB B1 B2 B3 k (!c₁) (-u₀ - νi)) := by
    cases c₁
    · simp only [z₂, Bool.false_eq_true, ↓reduceIte, Bool.not_false, complexParamB_ofReal,
        show -u₀ + -νi = -u₀ - νi by ring]
    · simp only [z₂, ↓reduceIte, Bool.not_true, K, K']
      rw [complexParamB_realSlice_neg hk0 hk1 (u₀ - -νi), show -(u₀ - -νi) = -u₀ - νi by ring]
  have hp₃ : complexParamB B1 B2 B3 k z₃ = ofRealVec (paramB B1 B2 B3 k c₂ u₀') := by
    cases c₂
    · simp only [z₃, Bool.false_eq_true, ↓reduceIte, K, K']
      rw [complexParamB_realSlice_neg hk0 hk1 (-u₀'), neg_neg]
    · simp only [z₃, ↓reduceIte, complexParamB_ofReal]
  have hp₄ : complexParamB B1 B2 B3 k z₄ = ofRealVec (paramB B1 B2 B3 k (!c₂) (-u₀' + νi)) := by
    rw [show complexParamB B1 B2 B3 k z₄ = complexParamB B1 B2 B3 k z₄₀ from
      complexParamB_add_four_mul_int hk0 hk1 z₄₀ 1 (-1)]
    cases c₂
    · simp only [z₄₀, Bool.false_eq_true, ↓reduceIte, Bool.not_false, complexParamB_ofReal]
    · simp only [z₄₀, ↓reduceIte, Bool.not_true, K, K']
      rw [complexParamB_realSlice_neg hk0 hk1 (u₀' - νi), show -(u₀' - νi) = -u₀' + νi by ring]
  apply real_four_point_det_zero_of_complex
  have hc := det_complexParamB_four_point_eq_zero (B1 := B1) (B2 := B2) (B3 := B3)
    (z₁ := z₁) (z₂ := z₂) (z₃ := z₃) (z₄ := z₄) hk0 hk1 h₁ h₂ h₃ h₄ hsum
  dsimp only at hc
  rwa [hp₁, hp₂, hp₃, hp₄] at hc

private lemma jacobi_at_legendreK {k : ℝ} (hk1 : k ^ 2 < 1) :
    TauCeti.Real.jacobiSn k (legendreK k) = 1 ∧ TauCeti.Real.jacobiCn k (legendreK k) = 0 ∧
      TauCeti.Real.jacobiDn k (legendreK k) = √(1 - k ^ 2) := by
  have hsn := jacobiSn_add_quarterPeriod hk1 0
  have hcn := jacobiCn_add_quarterPeriod hk1 0
  have hdn := jacobiDn_add_quarterPeriod hk1 0
  simp only [zero_add, TauCeti.Real.jacobiCn_zero, TauCeti.Real.jacobiDn_zero,
    TauCeti.Real.jacobiSn_zero, div_one, mul_zero] at hsn hcn hdn
  exact ⟨hsn, hcn, hdn⟩

private lemma det_fin_four_of_entries (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 2 2 * M 3 1 * M 1 3 -
        M 3 3 * M 1 2 * M 2 1 + M 2 3 * M 1 2 * M 3 1 + M 3 2 * M 2 1 * M 1 3) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 2 2 * M 3 0 * M 1 3 -
        M 3 3 * M 1 2 * M 2 0 + M 2 3 * M 1 2 * M 3 0 + M 3 2 * M 2 0 * M 1 3) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 2 1 * M 3 0 * M 1 3 -
        M 3 3 * M 1 1 * M 2 0 + M 2 3 * M 1 1 * M 3 0 + M 3 1 * M 2 0 * M 1 3) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 2 1 * M 3 0 * M 1 2 -
        M 3 2 * M 1 1 * M 2 0 + M 2 2 * M 1 1 * M 3 0 + M 3 1 * M 2 0 * M 1 2) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue, Fin.succAbove_zero,
    show Fin.succ (2 : Fin 3) = 3 from rfl,
    show Fin.succAbove (1 : Fin 4) 0 = 0 from rfl,
    show Fin.succAbove (1 : Fin 4) 1 = 2 from rfl,
    show Fin.succAbove (1 : Fin 4) 2 = 3 from rfl,
    show Fin.succAbove (2 : Fin 4) 0 = 0 from rfl,
    show Fin.succAbove (2 : Fin 4) 1 = 1 from rfl,
    show Fin.succAbove (2 : Fin 4) 2 = 3 from rfl,
    show Fin.succAbove (3 : Fin 4) 0 = 0 from rfl,
    show Fin.succAbove (3 : Fin 4) 1 = 1 from rfl,
    show Fin.succAbove (3 : Fin 4) 2 = 2 from rfl,
    Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  ring

/-- Exact determinant of the paper's printed real quadruple in Case (a) at `u_0 = ũ_0 = 0`,
`ν_i = K(k)`: it equals `4 A_1 A_2 A_3`. -/
theorem det_printed_quadruple_paramA_eq {A1 A2 A3 k : ℝ} (hk1 : k ^ 2 < 1) :
    let p₁ := paramA A1 A2 A3 k true 0
    let p₂ := paramA A1 A2 A3 k false (0 + legendreK k)
    let p₃ := paramA A1 A2 A3 k false 0
    let p₄ := paramA A1 A2 A3 k true (0 + legendreK k)
    Matrix.det ![![p₁ 0, p₁ 1, p₁ 2, 1],
                 ![p₂ 0, p₂ 1, p₂ 2, 1],
                 ![p₃ 0, p₃ 1, p₃ 2, 1],
                 ![p₄ 0, p₄ 1, p₄ 2, 1]] = 4 * A1 * A2 * A3 := by
  obtain ⟨hsn, hcn, hdn⟩ := jacobi_at_legendreK hk1
  dsimp only
  simp only [paramA_zero, paramA_one, paramA_two, ↓reduceIte, Bool.false_eq_true, zero_add,
    TauCeti.Real.jacobiCn_zero, TauCeti.Real.jacobiSn_zero, TauCeti.Real.jacobiDn_zero,
    hsn, hcn, hdn, mul_one, mul_zero]
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![A1, 0, A3, 1], ![0, -A2, -A3 * √(1 - k ^ 2), 1],
      ![A1, 0, -A3, 1], ![0, A2, A3 * √(1 - k ^ 2), 1]]
  change M.det = 4 * A1 * A2 * A3
  rw [det_fin_four_of_entries]
  simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Exact determinant of the paper's printed real quadruple in Case (b) at `u_0 = ũ_0 = 0`,
`ν_i = K(k)`: it equals `-4 B_1 B_2 B_3`. -/
theorem det_printed_quadruple_paramB_eq {B1 B2 B3 k : ℝ} (hk1 : k ^ 2 < 1) :
    let p₁ := paramB B1 B2 B3 k true 0
    let p₂ := paramB B1 B2 B3 k false (0 + legendreK k)
    let p₃ := paramB B1 B2 B3 k false 0
    let p₄ := paramB B1 B2 B3 k true (0 + legendreK k)
    Matrix.det ![![p₁ 0, p₁ 1, p₁ 2, 1],
                 ![p₂ 0, p₂ 1, p₂ 2, 1],
                 ![p₃ 0, p₃ 1, p₃ 2, 1],
                 ![p₄ 0, p₄ 1, p₄ 2, 1]] = -4 * B1 * B2 * B3 := by
  obtain ⟨hsn, hcn, hdn⟩ := jacobi_at_legendreK hk1
  dsimp only
  simp only [paramB_zero, paramB_one, paramB_two, ↓reduceIte, Bool.false_eq_true, zero_add,
    TauCeti.Real.jacobiCn_zero, TauCeti.Real.jacobiSn_zero, TauCeti.Real.jacobiDn_zero,
    hsn, hcn, hdn, mul_one, mul_zero]
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![B1, 0, B3, 1], ![-B1 * √(1 - k ^ 2), -B2, 0, 1],
      ![-B1, 0, B3, 1], ![B1 * √(1 - k ^ 2), B2, 0, 1]]
  change M.det = -4 * B1 * B2 * B3
  rw [det_fin_four_of_entries]
  simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Counterexample to the printed real coplanarity quadruple in Section 3 (Remark, line 690 of
`Masterarbeit.tex`, `arXiv:2206.12003v1`): in both Case (a) and Case (b), under all standing
assumptions (`HasStandardSigns δ`, `0 < F_1 < 1 < F_3`, positive amplitudes, `ν_i ∈ (0, 2 K)`),
the 4×4 affine determinant of `(v^σ_+(u_0), v^σ_-(u_0 + ν_i), v^σ_-(ũ_0), v^σ_+(ũ_0 + ν_i))` is
nonzero, so the four points are not coplanar. -/
theorem printed_coplanarity_counterexample :
    (∃ (δ : Fin 3 → ℝ) (F1 F3 A1 A2 A3 u0 u0' νi : ℝ),
      HasStandardSigns δ ∧ 0 < F1 ∧ F1 < 1 ∧ 1 < F3 ∧ F1 < F3⁻¹ ∧
      IsParamASq δ F1 F3 A1 A2 A3 (modA F1 F3) ∧ 0 < A1 * A2 * A3 ∧
      νi ∈ Set.Ioo 0 (2 * legendreK (modA F1 F3)) ∧
      let p₁ := paramA A1 A2 A3 (modA F1 F3) true u0
      let p₂ := paramA A1 A2 A3 (modA F1 F3) false (u0 + νi)
      let p₃ := paramA A1 A2 A3 (modA F1 F3) false u0'
      let p₄ := paramA A1 A2 A3 (modA F1 F3) true (u0' + νi)
      Matrix.det ![![p₁ 0, p₁ 1, p₁ 2, 1],
                   ![p₂ 0, p₂ 1, p₂ 2, 1],
                   ![p₃ 0, p₃ 1, p₃ 2, 1],
                   ![p₄ 0, p₄ 1, p₄ 2, 1]] ≠ 0) ∧
    (∃ (δ : Fin 3 → ℝ) (F1 F3 B1 B2 B3 u0 u0' νi : ℝ),
      HasStandardSigns δ ∧ 0 < F1 ∧ F1 < 1 ∧ 1 < F3 ∧ F3⁻¹ < F1 ∧
      IsParamBSq δ F1 F3 B1 B2 B3 (modB F1 F3) ∧ 0 < B1 * B2 * B3 ∧
      νi ∈ Set.Ioo 0 (2 * legendreK (modB F1 F3)) ∧
      let p₁ := paramB B1 B2 B3 (modB F1 F3) true u0
      let p₂ := paramB B1 B2 B3 (modB F1 F3) false (u0 + νi)
      let p₃ := paramB B1 B2 B3 (modB F1 F3) false u0'
      let p₄ := paramB B1 B2 B3 (modB F1 F3) true (u0' + νi)
      Matrix.det ![![p₁ 0, p₁ 1, p₁ 2, 1],
                   ![p₂ 0, p₂ 1, p₂ 2, 1],
                   ![p₃ 0, p₃ 1, p₃ 2, 1],
                   ![p₄ 0, p₄ 1, p₄ 2, 1]] ≠ 0) := by
  let δ : Fin 3 → ℝ := ![-1, 1, -1]
  have hδ : HasStandardSigns δ := by
    rw [hasStandardSigns_iff]; simp only [δ, cons_val_zero, cons_val_one, cons_val]; norm_num
  constructor
  · have hF10 : (0 : ℝ) < 1 / 3 := by norm_num
    have hF11 : (1 / 3 : ℝ) < 1 := by norm_num
    have hF3 : (1 : ℝ) < 2 := by norm_num
    have hcase : (1 / 3 : ℝ) < (2 : ℝ)⁻¹ := by norm_num
    have hk1 := modA_sq_lt_one hF11 hF3 hcase
    have hP : IsParamASq δ (1 / 3) 2 (ampA1 δ 2) (ampA2 δ 2) (ampA3 δ (1 / 3))
        (modA (1 / 3) 2) := by
      simpa using isParamASq_of_signed_ampA hδ hF10 hF11 hF3 (s1 := 1) (s2 := 1) (s3 := 1)
        (by norm_num) (by norm_num) (by norm_num)
    have hpos : 0 < ampA1 δ 2 * ampA2 δ 2 * ampA3 δ (1 / 3) :=
      mul_pos (mul_pos (ampA1_pos hδ hF3) (ampA2_pos hδ hF3)) (ampA3_pos hδ hF10 hF11)
    have hK := legendreK_pos hk1
    refine ⟨δ, 1 / 3, 2, ampA1 δ 2, ampA2 δ 2, ampA3 δ (1 / 3), 0, 0,
      legendreK (modA (1 / 3) 2), hδ, hF10, hF11, hF3, hcase, hP, hpos,
      ⟨hK, by linarith⟩, ?_⟩
    dsimp only
    rw [det_printed_quadruple_paramA_eq (A1 := ampA1 δ 2) (A2 := ampA2 δ 2)
      (A3 := ampA3 δ (1 / 3)) hk1]
    linarith
  · have hF10 : (0 : ℝ) < 2 / 3 := by norm_num
    have hF11 : (2 / 3 : ℝ) < 1 := by norm_num
    have hF3 : (1 : ℝ) < 2 := by norm_num
    have hcase : (2 : ℝ)⁻¹ < (2 / 3 : ℝ) := by norm_num
    have hk1 := modB_sq_lt_one hF11 hF3 hcase
    have hP : IsParamBSq δ (2 / 3) 2 (ampB1 δ 2) (ampB2 δ (2 / 3)) (ampB3 δ (2 / 3))
        (modB (2 / 3) 2) := by
      simpa using isParamBSq_of_signed_ampB hδ hF10 hF11 hF3 (s1 := 1) (s2 := 1) (s3 := 1)
        (by norm_num) (by norm_num) (by norm_num)
    have hpos : 0 < ampB1 δ 2 * ampB2 δ (2 / 3) * ampB3 δ (2 / 3) :=
      mul_pos (mul_pos (ampB1_pos hδ hF3) (ampB2_pos hδ hF11)) (ampB3_pos hδ hF10 hF11)
    have hK := legendreK_pos hk1
    refine ⟨δ, 2 / 3, 2, ampB1 δ 2, ampB2 δ (2 / 3), ampB3 δ (2 / 3), 0, 0,
      legendreK (modB (2 / 3) 2), hδ, hF10, hF11, hF3, hcase, hP, hpos,
      ⟨hK, by linarith⟩, ?_⟩
    dsimp only
    rw [det_printed_quadruple_paramB_eq (B1 := ampB1 δ 2) (B2 := ampB2 δ (2 / 3))
      (B3 := ampB3 δ (2 / 3)) hk1]
    linarith

end Papers.arxiv_2206_12003
