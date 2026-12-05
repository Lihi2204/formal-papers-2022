module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mazen Bou Khuzam, "A Direct Proof of the
   2nd Atiyah-Sutcliffe Conjecture for Convex Quadrilaterals", arXiv:2202.01061v1,
   https://arxiv.org/abs/2202.01061v1. Original paper copyright (c) 2021-2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Data.Sym.Basic
public import TauCeti.LinearAlgebra.SymmetricPower.Basis

import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The Hopf Lift, Symmetric Tensor Product, and Atiyah Determinant

This module formalizes the three-dimensional Atiyah determinant construction and the three
Atiyah--Sutcliffe conjectures from Section 1 of Mazen Bou Khuzam's *"A Direct Proof of the 2nd
Atiyah-Sutcliffe Conjecture for Convex Quadrilaterals"* (`arXiv:2202.01061`):

* **Euclidean norm on $\mathbb{R} \times \mathbb{C}$ and the Hopf map**: identifying
  $\mathbb{R}^3 \cong \mathbb{R} \times \mathbb{C}$, we define the Euclidean norm
  `euclidNormR3 (a, z) = √(a ^ 2 + ‖z‖ ^ 2)`, the Hopf map
  `hopfMap (z, w) = ((‖z‖ ^ 2 - ‖w‖ ^ 2) / 2, z * star w)`, the quaternionic antipodal map
  `atiyahJ (z, w) = (-star w, star z)` satisfying `hopfMap (atiyahJ p) = -hopfMap p`, and an
  explicit right inverse `hopfLift` satisfying `hopfMap (hopfLift v) = v` and
  `‖(hopfLift v).1‖ ^ 2 + ‖(hopfLift v).2‖ ^ 2 = 2 * euclidNormR3 v`.
* **Atiyah's normalized lifts, symmetric tensor product, and Atiyah determinant**: for an
  $(m + 1)$-tuple of points $P : \mathrm{Fin}(m + 1) \to \mathbb{R} \times \mathbb{C}$, we define
  Atiyah's normalized lifts `atiyahLift P k j` of $V_{kj} = P_j - P_k$, their pure symmetric tensor
  product `atiyahColumn P k` in `Sym[ℂ]^m (Fin 2 → ℂ)` (`TauCeti`'s symmetric tensor power), the
  $(m + 1) \times (m + 1)$ coordinate matrix `atiyahMatrix P` in the canonical monomial basis
  `(Pi.basisFun ℂ (Fin 2)).symmetricPower m`, and `atiyahDet P = (atiyahMatrix P).det`.
* **Two-point base case and the Atiyah--Sutcliffe conjectures**: we prove the $n = 2$ base case
  `atiyahDet P = 2 * euclidNormR3 (P 1 - P 0)` and state Atiyah's first conjecture `(C1)` and the
  second and third Atiyah--Sutcliffe conjectures `(C2)` and `(C3)`, proving `(C3) → (C2) → (C1)`.

## Main declarations

* `Papers.arxiv_2202_01061.euclidNormR3`, `Papers.arxiv_2202_01061.toEuclid3`
* `Papers.arxiv_2202_01061.hopfMap`, `Papers.arxiv_2202_01061.atiyahJ`,
  `Papers.arxiv_2202_01061.hopfLift`, `Papers.arxiv_2202_01061.hopfMap_hopfLift`
* `Papers.arxiv_2202_01061.atiyahLift`, `Papers.arxiv_2202_01061.atiyahColumn`,
  `Papers.arxiv_2202_01061.atiyahMatrix`, `Papers.arxiv_2202_01061.atiyahDet`,
  `Papers.arxiv_2202_01061.atiyahDet_two`
* `Papers.arxiv_2202_01061.AtiyahConjecture1`,
  `Papers.arxiv_2202_01061.AtiyahSutcliffeConjecture2`,
  `Papers.arxiv_2202_01061.AtiyahSutcliffeConjecture3`,
  `Papers.arxiv_2202_01061.atiyahSutcliffeConjecture2_of_conjecture3`,
  `Papers.arxiv_2202_01061.atiyahConjecture1_of_conjecture2`

## Source correspondence

* Section 1 (`main.tex`, lines 68–84): Hopf map $h(z, w)$, Hopf
  lift $h^{-1}(V_{jk})$, Atiyah's antipodal normalization $(-\overline{w}, \overline{z})$,
  symmetric tensor product columns $C_k$, Atiyah determinant $At(P_1, \dots, P_n)$, and the
  implications $(C3) \implies (C2) \implies (C1)$. See `README.md#formalization-notes` for the
  complex-modulus convention in general three-dimensional configurations.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2202_01061

/-! ### 1. Euclidean Norm on `ℝ × ℂ` and the Hopf Map -/

/-- The Euclidean norm `√(a ^ 2 + Complex.normSq z)` on `ℝ × ℂ` corresponding to the standard
identification `ℝ³ ≅ ℝ × ℂ`. -/
noncomputable def euclidNormR3 (p : ℝ × ℂ) : ℝ :=
  Real.sqrt (p.1 ^ 2 + Complex.normSq p.2)

/-- Definitional expansion of `euclidNormR3`. -/
theorem euclidNormR3_def (p : ℝ × ℂ) :
    euclidNormR3 p = Real.sqrt (p.1 ^ 2 + Complex.normSq p.2) := rfl

/-- `euclidNormR3` is always nonnegative. -/
theorem euclidNormR3_nonneg (p : ℝ × ℂ) : 0 ≤ euclidNormR3 p :=
  Real.sqrt_nonneg _

/-- Squared Euclidean norm on `ℝ × ℂ`. -/
theorem euclidNormR3_sq (p : ℝ × ℂ) :
    euclidNormR3 p ^ 2 = p.1 ^ 2 + Complex.normSq p.2 := by
  rw [euclidNormR3_def, Real.sq_sqrt (add_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))]

/-- `euclidNormR3` vanishes if and only if the point is `(0, 0)`. -/
@[simp]
theorem euclidNormR3_eq_zero_iff (p : ℝ × ℂ) : euclidNormR3 p = 0 ↔ p = 0 := by
  rw [euclidNormR3_def, Real.sqrt_eq_zero (add_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h1 : p.1 ^ 2 = 0 := by nlinarith [Complex.normSq_nonneg p.2]
  have h2 : Complex.normSq p.2 = 0 := by nlinarith
  exact Prod.ext (sq_eq_zero_iff.mp h1) (Complex.normSq_eq_zero.mp h2)

/-- `euclidNormR3` is strictly positive for nonzero points of `ℝ × ℂ`. -/
theorem euclidNormR3_pos_of_ne_zero {p : ℝ × ℂ} (hp : p ≠ 0) : 0 < euclidNormR3 p :=
  lt_of_le_of_ne (euclidNormR3_nonneg p) (Ne.symm ((euclidNormR3_eq_zero_iff p).not.mpr hp))

/-- Embedding of `ℝ × ℂ` into `EuclideanSpace ℝ (Fin 3)` sending `(a, z)` to `(a, z.re, z.im)`. -/
noncomputable def toEuclid3 (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p.1, p.2.re, p.2.im]

/-- Definitional expansion of `toEuclid3`. -/
theorem toEuclid3_def (p : ℝ × ℂ) :
    toEuclid3 p = WithLp.toLp 2 ![p.1, p.2.re, p.2.im] := rfl

/-- `euclidNormR3 p` agrees with the canonical Euclidean norm `‖toEuclid3 p‖` in `ℝ³`. -/
theorem euclidNormR3_eq_norm_toEuclid3 (p : ℝ × ℂ) :
    euclidNormR3 p = ‖toEuclid3 p‖ := by
  rw [euclidNormR3_def, toEuclid3_def, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Complex.normSq_apply]
  ring_nf

/-- On the horizontal plane `{0} × ℂ`, `euclidNormR3 (0, z)` equals `‖z‖`. -/
@[simp]
theorem euclidNormR3_zero_prod (z : ℂ) : euclidNormR3 (0, z) = ‖z‖ := by
  rw [euclidNormR3_def, zero_pow two_ne_zero, zero_add, Complex.normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg z)]

/-- The Hopf map `h : ℂ × ℂ → ℝ × ℂ`, `h(z, w) = ((|z|² - |w|²) / 2, z * w̄)`. -/
noncomputable def hopfMap (p : ℂ × ℂ) : ℝ × ℂ :=
  ((Complex.normSq p.1 - Complex.normSq p.2) / 2, p.1 * star p.2)

/-- Definitional expansion of `hopfMap`. -/
theorem hopfMap_def (p : ℂ × ℂ) :
    hopfMap p = ((Complex.normSq p.1 - Complex.normSq p.2) / 2, p.1 * star p.2) := rfl

@[simp]
theorem hopfMap_fst (p : ℂ × ℂ) :
    (hopfMap p).1 = (Complex.normSq p.1 - Complex.normSq p.2) / 2 := rfl

@[simp]
theorem hopfMap_snd (p : ℂ × ℂ) :
    (hopfMap p).2 = p.1 * star p.2 := rfl

/-- Complex scalar homogeneity of the Hopf map: `h(c z, c w) = |c|² • h(z, w)`. -/
theorem hopfMap_smul (c : ℂ) (p : ℂ × ℂ) :
    hopfMap (c * p.1, c * p.2) = Complex.normSq c • hopfMap p := by
  ext
  · simp only [hopfMap_fst, map_mul, Prod.smul_fst, smul_eq_mul]
    ring
  · simp only [hopfMap_snd, star_mul, Prod.smul_snd, Complex.real_smul, Complex.star_def]
    rw [← Complex.mul_conj c]
    ring

/-- The Euclidean norm of `hopfMap (z, w)` in `ℝ × ℂ` equals `(|z|² + |w|²) / 2`. -/
theorem euclidNormR3_hopfMap (p : ℂ × ℂ) :
    euclidNormR3 (hopfMap p) = (Complex.normSq p.1 + Complex.normSq p.2) / 2 := by
  rw [euclidNormR3_def, hopfMap_fst, hopfMap_snd, map_mul, Complex.star_def, Complex.normSq_conj]
  have hsq :
      ((Complex.normSq p.1 - Complex.normSq p.2) / 2) ^ 2 +
        Complex.normSq p.1 * Complex.normSq p.2 =
      ((Complex.normSq p.1 + Complex.normSq p.2) / 2) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq
    (div_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (by norm_num))]

/-- Atiyah's quaternionic antipodal map `(z, w) ↦ (-w̄, z̄)` on `ℂ × ℂ`. -/
def atiyahJ (p : ℂ × ℂ) : ℂ × ℂ :=
  (-star p.2, star p.1)

/-- Definitional expansion of `atiyahJ`. -/
theorem atiyahJ_def (p : ℂ × ℂ) : atiyahJ p = (-star p.2, star p.1) := rfl

@[simp]
theorem atiyahJ_fst (p : ℂ × ℂ) : (atiyahJ p).1 = -star p.2 := rfl

@[simp]
theorem atiyahJ_snd (p : ℂ × ℂ) : (atiyahJ p).2 = star p.1 := rfl

/-- Applying `atiyahJ` twice negates the vector in `ℂ × ℂ`. -/
@[simp]
theorem atiyahJ_atiyahJ (p : ℂ × ℂ) : atiyahJ (atiyahJ p) = -p := by
  ext <;> simp

/-- `atiyahJ` reverses the image under the Hopf map: `h(-w̄, z̄) = -h(z, w)`. -/
theorem hopfMap_atiyahJ (p : ℂ × ℂ) : hopfMap (atiyahJ p) = -hopfMap p := by
  ext
  · simp only [hopfMap_fst, atiyahJ_fst, atiyahJ_snd, Complex.normSq_neg, Complex.star_def,
      Complex.normSq_conj, Prod.fst_neg]
    ring
  · simp only [hopfMap_snd, atiyahJ_fst, atiyahJ_snd, star_star, Prod.snd_neg]
    ring

/-- Explicit Hopf lift `v ↦ h⁻¹(v) ∈ ℂ × ℂ` given by `(1 / √d) (d, z̄)` where `d = a + ‖v‖` when
`d > 0`, and `(0, √(-2a))` on the negative vertical ray `z = 0, a ≤ 0`. -/
noncomputable def hopfLift (v : ℝ × ℂ) : ℂ × ℂ :=
  let r := euclidNormR3 v
  let d := v.1 + r
  if 0 < d then
    (((1 / Real.sqrt d : ℝ) : ℂ) * (d : ℂ), ((1 / Real.sqrt d : ℝ) : ℂ) * star v.2)
  else
    (0, ((Real.sqrt (-2 * v.1) : ℝ) : ℂ))

/-- Definitional expansion of `hopfLift`. -/
theorem hopfLift_def (v : ℝ × ℂ) :
    hopfLift v =
      let r := euclidNormR3 v
      let d := v.1 + r
      if 0 < d then
        (((1 / Real.sqrt d : ℝ) : ℂ) * (d : ℂ), ((1 / Real.sqrt d : ℝ) : ℂ) * star v.2)
      else
        (0, ((Real.sqrt (-2 * v.1) : ℝ) : ℂ)) := rfl

/-- On the horizontal plane `{0} × ℂ` with `z ≠ 0`, `hopfLift (0, z)` simplifies to
`((√‖z‖ : ℂ), (1 / √‖z‖ : ℝ) * star z)`. -/
theorem hopfLift_zero_prod {z : ℂ} (hz : z ≠ 0) :
    hopfLift (0, z) =
      (((Real.sqrt ‖z‖ : ℝ) : ℂ), ((1 / Real.sqrt ‖z‖ : ℝ) : ℂ) * star z) := by
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [hopfLift_def]
  dsimp only
  rw [euclidNormR3_zero_prod, zero_add]
  split_ifs
  ext
  · simp only [← Complex.ofReal_mul]
    congr 1
    rw [one_div, inv_mul_eq_div, Real.div_sqrt]
  · rfl

/-- `hopfLift` is a global right inverse to the Hopf map on all of `ℝ × ℂ`. -/
theorem hopfMap_hopfLift (v : ℝ × ℂ) : hopfMap (hopfLift v) = v := by
  rw [hopfLift_def]
  dsimp only
  set r := euclidNormR3 v
  set d := v.1 + r
  have hr_sq : r ^ 2 = v.1 ^ 2 + Complex.normSq v.2 := euclidNormR3_sq v
  split_ifs with hd
  · have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
    have hsqrt_sq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
    ext
    · simp only [hopfMap_fst, map_mul, Complex.normSq_ofReal, Complex.star_def,
        Complex.normSq_conj]
      have hsub :
          (1 / Real.sqrt d * (1 / Real.sqrt d) * (d * d) -
            1 / Real.sqrt d * (1 / Real.sqrt d) * Complex.normSq v.2) / 2 =
          (d ^ 2 - Complex.normSq v.2) / (2 * Real.sqrt d ^ 2) := by ring
      rw [hsub, hsqrt_sq]
      have hnum : d ^ 2 - Complex.normSq v.2 = 2 * v.1 * d := by
        have : d ^ 2 - Complex.normSq v.2 = (v.1 + r) ^ 2 - (r ^ 2 - v.1 ^ 2) := by
          linear_combination hr_sq
        rw [this]
        dsimp [d]
        ring
      rw [hnum]
      field_simp [hd.ne']
    · simp only [hopfMap_snd, star_mul, Complex.star_def, Complex.conj_ofReal,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      have hmul :
          ((1 / Real.sqrt d : ℝ) : ℂ) * (d : ℂ) *
            (v.2 * ((1 / Real.sqrt d : ℝ) : ℂ)) =
          (((1 / Real.sqrt d ^ 2 * d : ℝ) : ℂ)) * v.2 := by
        push_cast
        ring
      rw [hmul, hsqrt_sq, one_div_mul_cancel hd.ne', Complex.ofReal_one, one_mul]
  · push Not at hd
    have hr_nonneg : 0 ≤ r := euclidNormR3_nonneg v
    have hv1_nonpos : v.1 ≤ 0 := by linarith
    have h_abs : r = -v.1 := by
      have h1 : r ^ 2 - v.1 ^ 2 = Complex.normSq v.2 := by linarith
      have h2 : (r - v.1) * (r + v.1) = Complex.normSq v.2 := by linarith
      have h3 : r + v.1 ≤ 0 := by linarith
      have h4 : 0 ≤ r - v.1 := by linarith
      have h5 : (r - v.1) * (r + v.1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h4 h3
      have h6 : Complex.normSq v.2 = 0 := le_antisymm (h2 ▸ h5) (Complex.normSq_nonneg v.2)
      have h7 : r ^ 2 = v.1 ^ 2 := by linarith
      have h8 : r = |v.1| := by
        rw [← Real.sqrt_sq hr_nonneg, h7, Real.sqrt_sq_eq_abs]
      rw [h8, abs_of_nonpos hv1_nonpos]
    have hv2_zero : v.2 = 0 := by
      apply Complex.normSq_eq_zero.mp
      nlinarith [hr_sq, h_abs]
    ext
    · simp only [hopfMap_fst, map_zero, Complex.normSq_ofReal, zero_sub]
      rw [Real.mul_self_sqrt (by linarith)]
      ring
    · simp [hopfMap_snd, hv2_zero]

/-- Squared Hermitian norm of `hopfLift v` equals `2 * euclidNormR3 v`. -/
theorem normSq_hopfLift (v : ℝ × ℂ) :
    Complex.normSq (hopfLift v).1 + Complex.normSq (hopfLift v).2 = 2 * euclidNormR3 v := by
  have h1 := euclidNormR3_hopfMap (hopfLift v)
  rw [hopfMap_hopfLift] at h1
  linarith

/-! ### 2. Normalized Lifts, Symmetric Tensor Product, and Atiyah Determinant -/

/-- Atiyah's normalized Hopf lift of the displacement vector `V_{kj} = P j - P k`: for `k < j` it
uses `hopfLift (P j - P k)`, and for `j < k` it uses `atiyahJ (hopfLift (P k - P j))`. -/
noncomputable def atiyahLift {n : ℕ} (P : Fin n → ℝ × ℂ) (k j : Fin n) : ℂ × ℂ :=
  if k < j then hopfLift (P j - P k) else atiyahJ (hopfLift (P k - P j))

/-- Definitional expansion of `atiyahLift`. -/
theorem atiyahLift_def {n : ℕ} (P : Fin n → ℝ × ℂ) (k j : Fin n) :
    atiyahLift P k j =
      if k < j then hopfLift (P j - P k) else atiyahJ (hopfLift (P k - P j)) := rfl

/-- For `k < j`, `atiyahLift P k j` is `hopfLift (P j - P k)`. -/
@[simp]
theorem atiyahLift_of_lt {n : ℕ} (P : Fin n → ℝ × ℂ) {k j : Fin n} (hkj : k < j) :
    atiyahLift P k j = hopfLift (P j - P k) := by
  rw [atiyahLift_def]
  split_ifs
  rfl

/-- For `j < k`, `atiyahLift P k j` is `atiyahJ (hopfLift (P k - P j))`. -/
@[simp]
theorem atiyahLift_of_gt {n : ℕ} (P : Fin n → ℝ × ℂ) {k j : Fin n} (hjk : j < k) :
    atiyahLift P k j = atiyahJ (hopfLift (P k - P j)) := by
  rw [atiyahLift_def]
  split_ifs with hlt
  · exact absurd (lt_trans hjk hlt) (lt_irrefl j)
  · rfl

/-- For all `j ≠ k`, `atiyahLift P k j` lifts `P j - P k` under the Hopf map. -/
theorem hopfMap_atiyahLift {n : ℕ} (P : Fin n → ℝ × ℂ) {k j : Fin n} (hkj : k ≠ j) :
    hopfMap (atiyahLift P k j) = P j - P k := by
  rcases lt_trichotomy k j with hlt | rfl | hgt
  · rw [atiyahLift_of_lt P hlt, hopfMap_hopfLift]
  · exact absurd rfl hkj
  · rw [atiyahLift_of_gt P hgt, hopfMap_atiyahJ, hopfMap_hopfLift, neg_sub]

/-- Atiyah's antisymmetry normalization: for `k < j`,
`atiyahLift P j k = atiyahJ (atiyahLift P k j)`. -/
theorem atiyahLift_symm_of_lt {n : ℕ} (P : Fin n → ℝ × ℂ) {k j : Fin n} (hkj : k < j) :
    atiyahLift P j k = atiyahJ (atiyahLift P k j) := by
  rw [atiyahLift_of_gt P hkj, atiyahLift_of_lt P hkj]

/-- Vector representation in `Fin 2 → ℂ` of a pair `(z, w) : ℂ × ℂ`. -/
def pairToFinTwo (p : ℂ × ℂ) : Fin 2 → ℂ
  | 0 => p.1
  | 1 => p.2

@[simp]
theorem pairToFinTwo_zero (p : ℂ × ℂ) : pairToFinTwo p 0 = p.1 := rfl

@[simp]
theorem pairToFinTwo_one (p : ℂ × ℂ) : pairToFinTwo p 1 = p.2 := rfl

/-- The `k`-th column `C_k` of the Atiyah matrix as a pure symmetric tensor in
`Sym[ℂ]^m (Fin 2 → ℂ)`, taking the symmetric tensor product of `atiyahLift P k j` for all
`j ≠ k`. -/
noncomputable def atiyahColumn {m : ℕ} (P : Fin (m + 1) → ℝ × ℂ) (k : Fin (m + 1)) :
    Sym[ℂ]^m (Fin 2 → ℂ) :=
  ⨂ₛ[ℂ] i : Fin m, pairToFinTwo (atiyahLift P k (k.succAbove i))

/-- Definitional expansion of `atiyahColumn`. -/
theorem atiyahColumn_def {m : ℕ} (P : Fin (m + 1) → ℝ × ℂ) (k : Fin (m + 1)) :
    atiyahColumn P k =
      ⨂ₛ[ℂ] i : Fin m, pairToFinTwo (atiyahLift P k (k.succAbove i)) := rfl

/-- Canonical monomial basis of `Sym[ℂ]^m (Fin 2 → ℂ)` indexed by `Fin (m + 1)`, where index `r`
corresponds to `(m - r)` copies of the first coordinate and `r` copies of the second coordinate. -/
noncomputable def symFinTwoBasis (m : ℕ) : Module.Basis (Fin (m + 1)) ℂ (Sym[ℂ]^m (Fin 2 → ℂ)) :=
  ((Pi.basisFun ℂ (Fin 2)).symmetricPower m).reindex
    ((TauCeti.symFinTwoEquiv m).trans Fin.revPerm)

/-- Definitional expansion of `symFinTwoBasis`. -/
theorem symFinTwoBasis_def (m : ℕ) :
    symFinTwoBasis m =
      ((Pi.basisFun ℂ (Fin 2)).symmetricPower m).reindex
        ((TauCeti.symFinTwoEquiv m).trans Fin.revPerm) := rfl

/-- The `(m + 1) × (m + 1)` complex matrix whose `k`-th column is the coordinate vector of
`atiyahColumn P k` in `symFinTwoBasis m`. -/
noncomputable def atiyahMatrix {m : ℕ} (P : Fin (m + 1) → ℝ × ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  fun r k ↦ (symFinTwoBasis m).repr (atiyahColumn P k) r

/-- Definitional expansion of `atiyahMatrix`. -/
theorem atiyahMatrix_def {m : ℕ} (P : Fin (m + 1) → ℝ × ℂ) :
    atiyahMatrix P = fun r k ↦ (symFinTwoBasis m).repr (atiyahColumn P k) r := rfl

/-- Evaluation of `atiyahMatrix P` at row `r` and column `k`. -/
@[simp]
theorem atiyahMatrix_apply {m : ℕ} (P : Fin (m + 1) → ℝ × ℂ) (r k : Fin (m + 1)) :
    atiyahMatrix P r k = (symFinTwoBasis m).repr (atiyahColumn P k) r := rfl

/-- The Atiyah determinant `At(P₁, …, P_{m+1})` of an `(m + 1)`-point configuration in `ℝ × ℂ`. -/
noncomputable def atiyahDet {m : ℕ} (P : Fin (m + 1) → ℝ × ℂ) : ℂ :=
  (atiyahMatrix P).det

/-- Definitional expansion of `atiyahDet`. -/
theorem atiyahDet_def {m : ℕ} (P : Fin (m + 1) → ℝ × ℂ) :
    atiyahDet P = (atiyahMatrix P).det := rfl

/-! ### 3. Two-Point Base Case and the Atiyah–Sutcliffe Conjectures -/

private theorem symFinTwoEquiv_symm_one_rev_zero :
    (TauCeti.symFinTwoEquiv 1).symm (Fin.rev 0) = Sym.ofFn (fun _ : Fin 1 ↦ (0 : Fin 2)) := by
  apply Sym.coe_injective
  rw [TauCeti.coe_symFinTwoEquiv_symm_apply]
  simp [Fin.rev]

private theorem symFinTwoEquiv_symm_one_rev_one :
    (TauCeti.symFinTwoEquiv 1).symm (Fin.rev 1) = Sym.ofFn (fun _ : Fin 1 ↦ (1 : Fin 2)) := by
  apply Sym.coe_injective
  rw [TauCeti.coe_symFinTwoEquiv_symm_apply]
  simp [Fin.rev]

/-- Base case `n = 2`: for any two points `P 0, P 1 : ℝ × ℂ`, the Atiyah determinant equals
`2 * euclidNormR3 (P 1 - P 0)`. -/
theorem atiyahDet_two (P : Fin 2 → ℝ × ℂ) :
    atiyahDet P = ((2 * euclidNormR3 (P 1 - P 0) : ℝ) : ℂ) := by
  have h01 : (0 : Fin 2) < 1 := by decide
  have hcol0 : atiyahColumn P 0 = ⨂ₛ[ℂ] _ : Fin 1, pairToFinTwo (hopfLift (P 1 - P 0)) := by
    rw [atiyahColumn_def]
    congr 1
    funext i
    rw [Fin.eq_zero i, Fin.succAbove_zero, Fin.succ_zero_eq_one, atiyahLift_of_lt P h01]
  have hcol1 :
      atiyahColumn P 1 = ⨂ₛ[ℂ] _ : Fin 1, pairToFinTwo (atiyahJ (hopfLift (P 1 - P 0))) := by
    rw [atiyahColumn_def]
    congr 1
    funext i
    have h10 : (1 : Fin 2).succAbove 0 = 0 := by decide
    rw [Fin.eq_zero i, h10, atiyahLift_of_gt P h01]
  have hentry : ∀ (r : Fin 2) (v : Fin 2 → ℂ),
      (symFinTwoBasis 1).repr (⨂ₛ[ℂ] _ : Fin 1, v) r = v r := by
    let evalML (r : Fin 2) : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ (Fin 2 → ℂ)) ℂ :=
      { toFun := fun f ↦ f 0 r
        map_update_add' := fun _ i x y ↦ by rw [Fin.eq_zero i]; simp
        map_update_smul' := fun _ i c x ↦ by rw [Fin.eq_zero i]; simp }
    have heval_perm : ∀ (r : Fin 2) (e : Equiv.Perm (Fin 1)),
        (evalML r).domDomCongr e = evalML r := by
      intro r e
      have he : e = Equiv.refl _ :=
        Equiv.ext fun i ↦ (Fin.eq_zero (e i)).trans (Fin.eq_zero i).symm
      rw [he]
      ext f
      simp [MultilinearMap.domDomCongr_apply]
    have hrev : ∀ s : Fin 2,
        (TauCeti.symFinTwoEquiv 1).symm (Fin.rev s) = Sym.ofFn (fun _ : Fin 1 ↦ s) := by
      intro s
      fin_cases s
      · exact symFinTwoEquiv_symm_one_rev_zero
      · exact symFinTwoEquiv_symm_one_rev_one
    have hb_eq : ∀ s : Fin 2,
        symFinTwoBasis 1 s = ⨂ₛ[ℂ] _ : Fin 1, Pi.basisFun ℂ (Fin 2) s := by
      intro s
      rw [symFinTwoBasis_def, Module.Basis.coe_reindex, Function.comp_apply,
        Equiv.symm_trans_apply, Fin.revPerm_symm, Fin.revPerm_apply,
        Module.Basis.symmetricPower_apply, hrev s]
      exact SymmetricPower.tprodOfSym_ofFn (R := ℂ) (Pi.basisFun ℂ (Fin 2)) _
    have hlin : ∀ r : Fin 2,
        (Finsupp.lapply r : (Fin 2 →₀ ℂ) →ₗ[ℂ] ℂ).comp ((symFinTwoBasis 1).repr.toLinearMap) =
          SymmetricPower.lift (evalML r) (heval_perm r) := by
      intro r
      refine (symFinTwoBasis 1).ext fun s ↦ ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply]
      conv_rhs => rw [hb_eq s, SymmetricPower.lift_tprod]
      rw [Module.Basis.repr_self, Finsupp.single_apply]
      fin_cases r <;> fin_cases s <;> simp [evalML, Pi.basisFun_apply]
    intro r v
    have h := LinearMap.congr_fun (hlin r) (⨂ₛ[ℂ] _ : Fin 1, v)
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
      SymmetricPower.lift_tprod] at h
    exact h
  rw [atiyahDet_def, Matrix.det_fin_two]
  simp only [atiyahMatrix_apply, hcol0, hcol1, hentry]
  simp only [pairToFinTwo_zero, pairToFinTwo_one, atiyahJ_fst, atiyahJ_snd, Complex.star_def]
  have hmul :
      (hopfLift (P 1 - P 0)).1 * (starRingEnd ℂ) (hopfLift (P 1 - P 0)).1 -
        (-(starRingEnd ℂ) (hopfLift (P 1 - P 0)).2) * (hopfLift (P 1 - P 0)).2 =
      ((Complex.normSq (hopfLift (P 1 - P 0)).1 +
        Complex.normSq (hopfLift (P 1 - P 0)).2 : ℝ) : ℂ) := by
    have h1 := Complex.normSq_eq_conj_mul_self (z := (hopfLift (P 1 - P 0)).1)
    have h2 := Complex.normSq_eq_conj_mul_self (z := (hopfLift (P 1 - P 0)).2)
    push_cast
    linear_combination -h1 - h2
  rw [hmul, normSq_hopfLift]

/-- **Atiyah's First Conjecture (C1)**: for any `m + 1` distinct points in `ℝ × ℂ`, the Atiyah
determinant is nonzero. -/
def AtiyahConjecture1 (m : ℕ) : Prop :=
  ∀ P : Fin (m + 1) → ℝ × ℂ, Function.Injective P → atiyahDet P ≠ 0

/-- **Second Atiyah--Sutcliffe Conjecture (C2)**: for any `m + 1` distinct points in `ℝ × ℂ`,
`‖At(P₁, …, P_{m+1})‖ ≥ ∏_{j < k} 2 ‖P_k - P_j‖`. -/
def AtiyahSutcliffeConjecture2 (m : ℕ) : Prop :=
  ∀ P : Fin (m + 1) → ℝ × ℂ, Function.Injective P →
    ∏ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2},
      (2 * euclidNormR3 (P p.1.2 - P p.1.1)) ≤ ‖atiyahDet P‖

/-- **Third Atiyah--Sutcliffe Conjecture (C3)**: for any `m + 1` distinct points in `ℝ × ℂ` with
`m ≥ 1`, `‖At(P₁, …, P_{m+1})‖^{m - 1} ≥ ∏_{j=0}^m ‖At(P₁, …, \widehat{P_j}, …, P_{m+1})‖`. -/
def AtiyahSutcliffeConjecture3 (m : ℕ) : Prop :=
  ∀ P : Fin (m + 2) → ℝ × ℂ, Function.Injective P →
    ∏ j : Fin (m + 2), ‖atiyahDet (P ∘ j.succAbove)‖ ≤ ‖atiyahDet P‖ ^ m

/-- Combinatorial double-counting identity for unordered pairs under vertex deletion: each pair
`p : {p : Fin (m + 2) × Fin (m + 2) // p.1 < p.2}` appears in exactly `m` of the `m + 2`
deleted `(m + 1)`-point subconfigurations. -/
private theorem prod_succAbove_pairs {m : ℕ} (f : Fin (m + 2) → Fin (m + 2) → ℝ) :
    (∏ j : Fin (m + 2), ∏ q : {q : Fin (m + 1) × Fin (m + 1) // q.1 < q.2},
      f (j.succAbove q.1.1) (j.succAbove q.1.2)) =
    (∏ p : {p : Fin (m + 2) × Fin (m + 2) // p.1 < p.2}, f p.1.1 p.1.2) ^ m := by
  classical
  have h1 : ∀ j : Fin (m + 2),
      (∏ q : {q : Fin (m + 1) × Fin (m + 1) // q.1 < q.2},
        f (j.succAbove q.1.1) (j.succAbove q.1.2)) =
      ∏ p ∈ Finset.univ.filter (fun p : {p : Fin (m + 2) × Fin (m + 2) // p.1 < p.2} ↦
        p.1.1 ≠ j ∧ p.1.2 ≠ j), f p.1.1 p.1.2 := by
    intro j
    refine Finset.prod_bij (fun q _ ↦
      ⟨(j.succAbove q.1.1, j.succAbove q.1.2), Fin.succAbove_lt_succAbove_iff.mpr q.2⟩)
      ?_ ?_ ?_ ?_
    · intro q _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Fin.succAbove_ne j q.1.1, Fin.succAbove_ne j q.1.2⟩
    · intro q₁ _ q₂ _ h
      have h' := congrArg Subtype.val h
      exact Subtype.ext (Prod.ext
        (Fin.succAbove_right_injective (Prod.mk.inj h').1)
        (Fin.succAbove_right_injective (Prod.mk.inj h').2))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hp.1
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hp.2
      have hab : a < b := Fin.succAbove_lt_succAbove_iff.mp (by rw [ha, hb]; exact p.2)
      refine ⟨⟨(a, b), hab⟩, Finset.mem_univ _, ?_⟩
      exact Subtype.ext (Prod.ext ha hb)
    · intro _ _; rfl
  simp_rw [h1, Finset.prod_filter]
  rw [Finset.prod_comm, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hfilter :
      (∏ j : Fin (m + 2), if p.1.1 ≠ j ∧ p.1.2 ≠ j then f p.1.1 p.1.2 else 1) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) ↦ p.1.1 ≠ j ∧ p.1.2 ≠ j), f p.1.1 p.1.2 := by
    rw [Finset.prod_filter]
  rw [hfilter, Finset.prod_const]
  congr 1
  have hcard :
      (Finset.univ.filter (fun j : Fin (m + 2) ↦ p.1.1 ≠ j ∧ p.1.2 ≠ j)).card = m := by
    have hcomp :
        Finset.univ.filter (fun j : Fin (m + 2) ↦ p.1.1 ≠ j ∧ p.1.2 ≠ j) =
        (Finset.univ \ {p.1.1, p.1.2}) := by
      ext j
      simp [eq_comm]
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair p.2.ne]
    omega
  exact hcard

/-- For `n = 2` (`m = 1`), the second Atiyah--Sutcliffe conjecture holds unconditionally with
equality. -/
theorem atiyahSutcliffeConjecture2_one : AtiyahSutcliffeConjecture2 1 := by
  intro P _
  rw [atiyahDet_two]
  have hpair :
      (∏ p : {p : Fin 2 × Fin 2 // p.1 < p.2}, (2 * euclidNormR3 (P p.1.2 - P p.1.1))) =
      2 * euclidNormR3 (P 1 - P 0) := by
    have huniv :
        (Finset.univ : Finset {p : Fin 2 × Fin 2 // p.1 < p.2}) =
        {⟨(0, 1), by decide⟩} := by
      ext ⟨⟨a, b⟩, hab⟩
      fin_cases a <;> fin_cases b <;> simp at hab ⊢
    rw [huniv, Finset.prod_singleton]
  rw [hpair, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg two_pos.le (euclidNormR3_nonneg _))]

/-- **Implication `(C3) ⟹ (C2)`**: if `(C3)` holds at size `m + 2` (`m ≥ 1`) and `(C2)` holds at
size `m + 1`, then `(C2)` holds at size `m + 2`. -/
theorem atiyahSutcliffeConjecture2_of_conjecture3 {m : ℕ} (hm : 1 ≤ m)
    (hC2 : AtiyahSutcliffeConjecture2 m) (hC3 : AtiyahSutcliffeConjecture3 m) :
    AtiyahSutcliffeConjecture2 (m + 1) := by
  intro P hP
  have hstep1 :
      (∏ p : {p : Fin (m + 2) × Fin (m + 2) // p.1 < p.2},
        (2 * euclidNormR3 (P p.1.2 - P p.1.1))) ^ m ≤ ‖atiyahDet P‖ ^ m := by
    rw [← prod_succAbove_pairs (fun i j ↦ 2 * euclidNormR3 (P j - P i))]
    exact le_trans
      (Finset.prod_le_prod₀
        (fun j _ ↦ Finset.prod_nonneg fun _ _ ↦ mul_nonneg (by norm_num) (euclidNormR3_nonneg _))
        (fun j _ ↦ hC2 (P ∘ j.succAbove) (hP.comp Fin.succAbove_right_injective)))
      (hC3 P hP)
  exact le_of_pow_le_pow_left₀ (by omega) (norm_nonneg _) hstep1

/-- **Implication `(C2) ⟹ (C1)`**: the second Atiyah--Sutcliffe conjecture implies Atiyah's first
conjecture (nonvanishing of the Atiyah determinant for distinct points). -/
theorem atiyahConjecture1_of_conjecture2 {m : ℕ} (hC2 : AtiyahSutcliffeConjecture2 m) :
    AtiyahConjecture1 m := by
  intro P hP
  have hpos :
      0 < ∏ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2},
        (2 * euclidNormR3 (P p.1.2 - P p.1.1)) := by
    refine Finset.prod_pos fun p _ ↦ ?_
    have hne : P p.1.2 - P p.1.1 ≠ 0 := sub_ne_zero.mpr (hP.ne p.2.ne')
    exact mul_pos two_pos (euclidNormR3_pos_of_ne_zero hne)
  exact norm_pos_iff.mp (lt_of_lt_of_le hpos (hC2 P hP))

end Papers.arxiv_2202_01061
