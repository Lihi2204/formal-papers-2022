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

public import Papers.arxiv_2202_01061.AtiyahDeterminant
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Planar Standard Form of the 4-Point Atiyah Determinant

This module formalizes Section 2 and the 24-permutation angular expansion of Section 3 from Mazen
Bou Khuzam's *"A Direct Proof of the 2nd Atiyah-Sutcliffe Conjecture for Convex Quadrilaterals"*
(`arXiv:2202.01061`):

* **Planar configuration and unit directions**: given four distinct complex numbers `z : Fin 4 → ℂ`
  (corresponding to `(0, z j) : ℝ × ℂ`), we define `planarLift`, `edgeLen z j k = ‖z k - z j‖`,
  `unitDir z j k = (z k - z j) / ‖z k - z j‖`, and the scalar part `scalarPart z = ∏ j < k, r_{jk}`.
* **Symmetric tensor product coordinates for $n = 4$**: using `TauCeti`'s
  `SymmetricPower.lift` universal property, we show that the coordinates of
  `⨂ₛ[ℂ] i : Fin 3, pairToFinTwo (v i)` in `symFinTwoBasis 3` equal the four elementary symmetric
  polynomials of the three lifts in each column (Section 2, lines 233–260).
* **Standard form $At = P \cdot At_{\mathrm{ang}}$**: we define `angularMatrix z`,
  `angularDet z = (∏_{j<k} u_{jk}) * (angularMatrix z).det`, prove `atiyahDet_planar_eq_standard`
  (`atiyahDet (planarLift z) = (scalarPart z : ℂ) * angularDet z`), establish the 24-permutation
  formula (`angularDet_eq_sum_perm`) expressing `angularDet z` directly in terms of pairwise
  direction ratios `dirRatio z i j k = u_{ij} * star u_{ik}`, prove reality
  `(atiyahDet (planarLift z)).im = 0` via permutation reversal (`atiyahDet (planarLift z)` equals
  its complex conjugate), and prove invariance of `‖atiyahDet (planarLift z)‖` under `Perm (Fin 4)`
  permutations of the vertices.

## Main declarations

* `Papers.arxiv_2202_01061.planarLift`, `Papers.arxiv_2202_01061.edgeLen`,
  `Papers.arxiv_2202_01061.unitDir`, `Papers.arxiv_2202_01061.scalarPart`
* `Papers.arxiv_2202_01061.symFinTwoBasis_three_repr_tprod`
* `Papers.arxiv_2202_01061.angularMatrix`, `Papers.arxiv_2202_01061.angularDet`,
  `Papers.arxiv_2202_01061.atiyahDet_planar_eq_standard`
* `Papers.arxiv_2202_01061.dirRatio`, `Papers.arxiv_2202_01061.angularDet_eq_sum_perm`
* `Papers.arxiv_2202_01061.atiyahDet_planar_im_eq_zero`,
  `Papers.arxiv_2202_01061.norm_atiyahDet_planar_comp_perm`

## Source correspondence

* Section 2 (`main.tex`, lines 91–289): reduction of planar points
  to `{0} × ℂ`, column expansions in terms of elementary symmetric polynomials in `ū_{kj}`, and
  the standard form $At = P \cdot At_{\mathrm{ang}}$.
* Section 3 (`main.tex`, lines 368–386): 24-permutation expansion
  and reality by permutation reversal $(a, b, c, d) \leftrightarrow (d, c, b, a)$.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2202_01061

/-! ### 1. Planar Configurations, Lengths, and Unit Directions -/

/-- Embed `n` planar points `z : Fin n → ℂ` into `{0} × ℂ ⊂ ℝ × ℂ`. -/
def planarLift {n : ℕ} (z : Fin n → ℂ) : Fin n → ℝ × ℂ :=
  fun k ↦ (0, z k)

/-- Definitional expansion of `planarLift`. -/
theorem planarLift_def {n : ℕ} (z : Fin n → ℂ) : planarLift z = fun k ↦ (0, z k) := rfl

@[simp]
theorem planarLift_apply {n : ℕ} (z : Fin n → ℂ) (k : Fin n) : planarLift z k = (0, z k) := rfl

/-- Injectivity of `z` implies injectivity of `planarLift z`. -/
theorem planarLift_injective {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) :
    Function.Injective (planarLift z) := by
  intro i j h
  exact hz (Prod.ext_iff.mp h).2

/-- Euclidean distance `r_{jk} = ‖z k - z j‖` between points `z j` and `z k` in `ℂ`. -/
noncomputable def edgeLen {n : ℕ} (z : Fin n → ℂ) (j k : Fin n) : ℝ :=
  ‖z k - z j‖

/-- Definitional expansion of `edgeLen`. -/
theorem edgeLen_def {n : ℕ} (z : Fin n → ℂ) (j k : Fin n) :
    edgeLen z j k = ‖z k - z j‖ := rfl

theorem edgeLen_nonneg {n : ℕ} (z : Fin n → ℂ) (j k : Fin n) : 0 ≤ edgeLen z j k :=
  norm_nonneg _

theorem edgeLen_symm {n : ℕ} (z : Fin n → ℂ) (j k : Fin n) :
    edgeLen z j k = edgeLen z k j := by
  rw [edgeLen_def, edgeLen_def, norm_sub_rev]

theorem edgeLen_pos {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) {j k : Fin n}
    (hjk : j ≠ k) : 0 < edgeLen z j k := by
  rw [edgeLen_def, norm_pos_iff, sub_ne_zero]
  exact hz.ne hjk.symm

theorem euclidNormR3_planarLift_sub {n : ℕ} (z : Fin n → ℂ) (j k : Fin n) :
    euclidNormR3 (planarLift z k - planarLift z j) = edgeLen z j k := by
  rw [planarLift_apply, planarLift_apply]
  have hsub : ((0 : ℝ), z k) - ((0 : ℝ), z j) = ((0 : ℝ), z k - z j) := by
    ext <;> simp
  rw [hsub, euclidNormR3_zero_prod, edgeLen_def]

/-- Unit direction vector `u_{jk} = (z k - z j) / ‖z k - z j‖` in `ℂ`. -/
noncomputable def unitDir {n : ℕ} (z : Fin n → ℂ) (j k : Fin n) : ℂ :=
  (z k - z j) / ((edgeLen z j k : ℝ) : ℂ)

/-- Definitional expansion of `unitDir`. -/
theorem unitDir_def {n : ℕ} (z : Fin n → ℂ) (j k : Fin n) :
    unitDir z j k = (z k - z j) / ((edgeLen z j k : ℝ) : ℂ) := rfl

theorem unitDir_symm {n : ℕ} (z : Fin n → ℂ) (j k : Fin n) :
    unitDir z k j = -unitDir z j k := by
  rw [unitDir_def, unitDir_def, edgeLen_symm]
  ring

theorem unitDir_ne_zero {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) {j k : Fin n}
    (hjk : j ≠ k) : unitDir z j k ≠ 0 := by
  rw [unitDir_def, div_ne_zero_iff]
  refine ⟨sub_ne_zero.mpr (hz.ne hjk.symm), ?_⟩
  exact Complex.ofReal_ne_zero.mpr (edgeLen_pos hz hjk).ne'

theorem unitDir_mul_conj {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) {j k : Fin n}
    (hjk : j ≠ k) : unitDir z j k * star (unitDir z j k) = 1 := by
  have hr : edgeLen z j k ≠ 0 := (edgeLen_pos hz hjk).ne'
  rw [unitDir_def, Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_div_comm,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, ← edgeLen_def, ← Complex.ofReal_mul,
    ← sq, div_self (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hr))]

@[simp]
theorem norm_unitDir {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) {j k : Fin n}
    (hjk : j ≠ k) : ‖unitDir z j k‖ = 1 := by
  rw [unitDir_def, norm_div, Complex.norm_real, Real.norm_of_nonneg (edgeLen_nonneg z j k),
    ← edgeLen_def, div_self (edgeLen_pos hz hjk).ne']

theorem unitDir_mul_real_len {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) {j k : Fin n}
    (hjk : j ≠ k) : ((edgeLen z j k : ℝ) : ℂ) * unitDir z j k = z k - z j := by
  rw [unitDir_def, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (edgeLen_pos hz hjk).ne')]

theorem star_unitDir_mul_real_len {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) {j k : Fin n}
    (hjk : j ≠ k) : ((edgeLen z j k : ℝ) : ℂ) * star (unitDir z j k) = star (z k - z j) := by
  rw [unitDir_def, Complex.star_def, map_div₀, Complex.conj_ofReal,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (edgeLen_pos hz hjk).ne')]

/-- The scalar part `P = ∏_{j < k} r_{jk}` of a four-point planar configuration. -/
noncomputable def scalarPart (z : Fin 4 → ℂ) : ℝ :=
  edgeLen z 0 1 * edgeLen z 0 2 * edgeLen z 0 3 *
    edgeLen z 1 2 * edgeLen z 1 3 * edgeLen z 2 3

/-- Definitional expansion of `scalarPart`. -/
theorem scalarPart_def (z : Fin 4 → ℂ) :
    scalarPart z =
      edgeLen z 0 1 * edgeLen z 0 2 * edgeLen z 0 3 *
        edgeLen z 1 2 * edgeLen z 1 3 * edgeLen z 2 3 := rfl

theorem scalarPart_nonneg (z : Fin 4 → ℂ) : 0 ≤ scalarPart z := by
  rw [scalarPart_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (edgeLen_nonneg z 0 1) (edgeLen_nonneg z 0 2))
    (edgeLen_nonneg z 0 3)) (edgeLen_nonneg z 1 2))
    (edgeLen_nonneg z 1 3)) (edgeLen_nonneg z 2 3)

theorem scalarPart_pos {z : Fin 4 → ℂ} (hz : Function.Injective z) : 0 < scalarPart z := by
  rw [scalarPart_def]
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
    (edgeLen_pos hz (by decide)) (edgeLen_pos hz (by decide)))
    (edgeLen_pos hz (by decide))) (edgeLen_pos hz (by decide)))
    (edgeLen_pos hz (by decide))) (edgeLen_pos hz (by decide))

theorem prod_pairs_edgeLen (z : Fin 4 → ℂ) :
    (∏ p : {p : Fin 4 × Fin 4 // p.1 < p.2}, (2 * edgeLen z p.1.1 p.1.2)) =
      64 * scalarPart z := by
  let S : Finset {p : Fin 4 × Fin 4 // p.1 < p.2} :=
    {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
     ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩}
  have huniv : (Finset.univ : Finset {p : Fin 4 × Fin 4 // p.1 < p.2}) = S := by
    ext ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> simp at hab <;> simp [S]
  rw [huniv]
  simp only [S, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq,
    Fin.reduceEq, and_false, false_and, or_self, not_false_eq_true, Finset.prod_insert,
    Finset.prod_singleton, scalarPart_def]
  ring

/-- Planar Atiyah lift rewrite for `k < j`:
`atiyahLift (planarLift z) k j = √r_{kj} • (1, ū_{kj})`. -/
theorem atiyahLift_planar_of_lt {z : Fin 4 → ℂ} (hz : Function.Injective z) {k j : Fin 4}
    (hkj : k < j) :
    atiyahLift (planarLift z) k j =
      (((Real.sqrt (edgeLen z k j) : ℝ) : ℂ) * 1,
        ((Real.sqrt (edgeLen z k j) : ℝ) : ℂ) * star (unitDir z k j)) := by
  have hne : z j - z k ≠ 0 := sub_ne_zero.mpr (hz.ne hkj.ne')
  rw [atiyahLift_of_lt _ hkj, planarLift_apply, planarLift_apply]
  have hsub : ((0 : ℝ), z j) - ((0 : ℝ), z k) = ((0 : ℝ), z j - z k) := by
    ext <;> simp
  rw [hsub, hopfLift_zero_prod hne, ← edgeLen_def]
  ext
  · simp
  · dsimp only
    rw [← star_unitDir_mul_real_len hz hkj.ne, Complex.star_def,
      mul_comm ((Real.sqrt _ : ℝ) : ℂ)]
    have hsqrt :
        ((Real.sqrt (edgeLen z k j) : ℝ) : ℂ) =
          (((1 / Real.sqrt (edgeLen z k j) : ℝ) : ℂ) * ((edgeLen z k j : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [one_div, inv_mul_eq_div, Real.div_sqrt]
    rw [hsqrt]
    ring

/-- Planar Atiyah lift rewrite for `j < k`:
`atiyahLift (planarLift z) k j = (√r_{kj} * u_{kj}) • (1, ū_{kj})`. -/
theorem atiyahLift_planar_of_gt {z : Fin 4 → ℂ} (hz : Function.Injective z) {k j : Fin 4}
    (hjk : j < k) :
    atiyahLift (planarLift z) k j =
      (((Real.sqrt (edgeLen z k j) : ℝ) : ℂ) * unitDir z k j * 1,
        ((Real.sqrt (edgeLen z k j) : ℝ) : ℂ) * unitDir z k j * star (unitDir z k j)) := by
  have hne : z k - z j ≠ 0 := sub_ne_zero.mpr (hz.ne hjk.ne')
  rw [atiyahLift_of_gt _ hjk, planarLift_apply, planarLift_apply]
  have hsub : ((0 : ℝ), z k) - ((0 : ℝ), z j) = ((0 : ℝ), z k - z j) := by
    ext <;> simp
  rw [hsub, hopfLift_zero_prod hne, atiyahJ_def, ← edgeLen_def, edgeLen_symm z j k]
  ext
  · simp only [star_mul, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply, mul_one]
    have hzkj : (z k - z j) * -1 = ((edgeLen z k j : ℝ) : ℂ) * unitDir z k j := by
      rw [unitDir_mul_real_len hz hjk.ne']
      ring
    calc -((z k - z j) * ((1 / Real.sqrt (edgeLen z k j) : ℝ) : ℂ))
        = ((z k - z j) * -1) * ((1 / Real.sqrt (edgeLen z k j) : ℝ) : ℂ) := by ring
      _ = ((edgeLen z k j : ℝ) : ℂ) * unitDir z k j *
            ((1 / Real.sqrt (edgeLen z k j) : ℝ) : ℂ) := by rw [hzkj]
      _ = ((edgeLen z k j : ℝ) : ℂ) * ((1 / Real.sqrt (edgeLen z k j) : ℝ) : ℂ) *
            unitDir z k j := by ring
      _ = ((Real.sqrt (edgeLen z k j) : ℝ) : ℂ) * unitDir z k j := by
            rw [← Complex.ofReal_mul, one_div, ← div_eq_mul_inv, Real.div_sqrt]
  · have huc := unitDir_mul_conj hz hjk.ne'
    simp only [Complex.star_def, Complex.conj_ofReal] at huc ⊢
    rw [mul_assoc, huc, mul_one]

/-! ### 2. Symmetric Tensor Product Coordinates for `n = 4` (`m = 3`) -/

private theorem symFinTwoEquiv_symm_three_rev (r : Fin 4) :
    (TauCeti.symFinTwoEquiv 3).symm (Fin.rev r) =
      match r with
      | 0 => Sym.ofFn ![0, 0, 0]
      | 1 => Sym.ofFn ![0, 0, 1]
      | 2 => Sym.ofFn ![0, 1, 1]
      | 3 => Sym.ofFn ![1, 1, 1] := by
  fin_cases r <;> apply Sym.coe_injective <;>
    simp only [Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.rev_zero,
      Fin.reduceRev, Fin.reduceLast, TauCeti.coe_symFinTwoEquiv_symm_apply, Fin.coe_ofNat_eq_mod,
      Nat.mod_succ, Nat.reduceMod, Nat.one_mod, Nat.zero_mod, Multiset.replicate_succ,
      Multiset.replicate_zero, Multiset.cons_zero, tsub_self, tsub_zero, Nat.add_one_sub_one,
      Multiset.add_zero, Multiset.zero_add, Multiset.cons_add, Multiset.add_cons,
      Multiset.singleton_add, Sym.coe_ofFn, List.ofFn_succ, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one, List.ofFn_zero] <;>
    exact Multiset.cons_swap _ _ _

private noncomputable def coordMultilinear0 :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 ↦ (Fin 2 → ℂ)) ℂ where
  toFun v := v 0 0 * v 1 0 * v 2 0
  map_update_add' m i x y := by
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Function.update_self,
        Function.update_of_ne (by omega : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by omega : (2 : Fin 3) ≠ 0),
        Function.update_of_ne (by omega : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by omega : (2 : Fin 3) ≠ 1),
        Function.update_of_ne (by omega : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by omega : (1 : Fin 3) ≠ 2), Pi.add_apply] <;>
      ring
  map_update_smul' m i c x := by
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Function.update_self,
        Function.update_of_ne (by omega : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by omega : (2 : Fin 3) ≠ 0),
        Function.update_of_ne (by omega : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by omega : (2 : Fin 3) ≠ 1),
        Function.update_of_ne (by omega : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by omega : (1 : Fin 3) ≠ 2), Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply] <;>
      ring

private noncomputable def coordMultilinear1 :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 ↦ (Fin 2 → ℂ)) ℂ where
  toFun v := v 0 0 * v 1 0 * v 2 1 + v 0 0 * v 1 1 * v 2 0 + v 0 1 * v 1 0 * v 2 0
  map_update_add' m i x y := by
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Function.update_self,
        Function.update_of_ne (by omega : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by omega : (2 : Fin 3) ≠ 0),
        Function.update_of_ne (by omega : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by omega : (2 : Fin 3) ≠ 1),
        Function.update_of_ne (by omega : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by omega : (1 : Fin 3) ≠ 2), Pi.add_apply] <;>
      ring
  map_update_smul' m i c x := by
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Function.update_self,
        Function.update_of_ne (by omega : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by omega : (2 : Fin 3) ≠ 0),
        Function.update_of_ne (by omega : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by omega : (2 : Fin 3) ≠ 1),
        Function.update_of_ne (by omega : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by omega : (1 : Fin 3) ≠ 2), Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply] <;>
      ring

private noncomputable def coordMultilinear2 :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 ↦ (Fin 2 → ℂ)) ℂ where
  toFun v := v 0 0 * v 1 1 * v 2 1 + v 0 1 * v 1 0 * v 2 1 + v 0 1 * v 1 1 * v 2 0
  map_update_add' m i x y := by
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Function.update_self,
        Function.update_of_ne (by omega : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by omega : (2 : Fin 3) ≠ 0),
        Function.update_of_ne (by omega : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by omega : (2 : Fin 3) ≠ 1),
        Function.update_of_ne (by omega : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by omega : (1 : Fin 3) ≠ 2), Pi.add_apply] <;>
      ring
  map_update_smul' m i c x := by
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Function.update_self,
        Function.update_of_ne (by omega : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by omega : (2 : Fin 3) ≠ 0),
        Function.update_of_ne (by omega : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by omega : (2 : Fin 3) ≠ 1),
        Function.update_of_ne (by omega : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by omega : (1 : Fin 3) ≠ 2), Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply] <;>
      ring

private noncomputable def coordMultilinear3 :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin 3 ↦ (Fin 2 → ℂ)) ℂ where
  toFun v := v 0 1 * v 1 1 * v 2 1
  map_update_add' m i x y := by
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Function.update_self,
        Function.update_of_ne (by omega : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by omega : (2 : Fin 3) ≠ 0),
        Function.update_of_ne (by omega : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by omega : (2 : Fin 3) ≠ 1),
        Function.update_of_ne (by omega : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by omega : (1 : Fin 3) ≠ 2), Pi.add_apply] <;>
      ring
  map_update_smul' m i c x := by
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Function.update_self,
        Function.update_of_ne (by omega : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by omega : (2 : Fin 3) ≠ 0),
        Function.update_of_ne (by omega : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by omega : (2 : Fin 3) ≠ 1),
        Function.update_of_ne (by omega : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by omega : (1 : Fin 3) ≠ 2), Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply] <;>
      ring

private theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 :=
  match x with
  | 0 => Or.inl rfl
  | 1 => Or.inr (Or.inl rfl)
  | 2 => Or.inr (Or.inr rfl)

private theorem fin3_perm_symm2 (σ : Equiv.Perm (Fin 3)) (a b : Fin 3 → ℂ) :
    a (σ 0) * a (σ 1) * b (σ 2) + a (σ 0) * b (σ 1) * a (σ 2) + b (σ 0) * a (σ 1) * a (σ 2) =
      a 0 * a 1 * b 2 + a 0 * b 1 * a 2 + b 0 * a 1 * a 2 := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  rcases fin3_cases (σ 0) with h0 | h0 | h0 <;>
    rcases fin3_cases (σ 1) with h1 | h1 | h1 <;>
    rcases fin3_cases (σ 2) with h2 | h2 | h2 <;>
    simp_all <;> ring

private theorem coordMultilinear_perm (r : Fin 4) (e : Equiv.Perm (Fin 3)) :
    let F := match r with
      | 0 => coordMultilinear0
      | 1 => coordMultilinear1
      | 2 => coordMultilinear2
      | 3 => coordMultilinear3
    F.domDomCongr e = F := by
  fin_cases r <;> ext v <;>
    simp only [MultilinearMap.domDomCongr_apply, coordMultilinear0, coordMultilinear1,
      coordMultilinear2, coordMultilinear3]
  · simp only [MultilinearMap.coe_mk]
    have hperm : ∀ f : Fin 3 → ℂ, f (e 0) * f (e 1) * f (e 2) = f 0 * f 1 * f 2 := by
      intro f
      have := Equiv.prod_comp e f
      simpa [Fin.prod_univ_three, mul_assoc] using this
    simpa [mul_assoc] using hperm (fun i ↦ v i 0)
  · simp only [MultilinearMap.coe_mk]
    have h := fin3_perm_symm2 e (fun i ↦ v i 0) (fun i ↦ v i 1)
    ring_nf at h ⊢
    exact h
  · simp only [MultilinearMap.coe_mk]
    have h := fin3_perm_symm2 e (fun i ↦ v i 1) (fun i ↦ v i 0)
    ring_nf at h ⊢
    exact h
  · simp only [MultilinearMap.coe_mk]
    have hperm : ∀ f : Fin 3 → ℂ, f (e 0) * f (e 1) * f (e 2) = f 0 * f 1 * f 2 := by
      intro f
      have := Equiv.prod_comp e f
      simpa [Fin.prod_univ_three, mul_assoc] using this
    simpa [mul_assoc] using hperm (fun i ↦ v i 1)

/-- Elementary symmetric coordinates of any pure symmetric tensor `⨂ₛ[ℂ] i : Fin 3, v i` in
`symFinTwoBasis 3`. -/
theorem symFinTwoBasis_three_repr_tprod (v : Fin 3 → (Fin 2 → ℂ)) :
    (symFinTwoBasis 3).repr (⨂ₛ[ℂ] i : Fin 3, v i) 0 = v 0 0 * v 1 0 * v 2 0 ∧
    (symFinTwoBasis 3).repr (⨂ₛ[ℂ] i : Fin 3, v i) 1 =
      v 0 0 * v 1 0 * v 2 1 + v 0 0 * v 1 1 * v 2 0 + v 0 1 * v 1 0 * v 2 0 ∧
    (symFinTwoBasis 3).repr (⨂ₛ[ℂ] i : Fin 3, v i) 2 =
      v 0 0 * v 1 1 * v 2 1 + v 0 1 * v 1 0 * v 2 1 + v 0 1 * v 1 1 * v 2 0 ∧
    (symFinTwoBasis 3).repr (⨂ₛ[ℂ] i : Fin 3, v i) 3 = v 0 1 * v 1 1 * v 2 1 := by
  have hb_eq : ∀ s : Fin 4,
      symFinTwoBasis 3 s =
        ⨂ₛ[ℂ] i : Fin 3, Pi.basisFun ℂ (Fin 2)
          (match s with
            | 0 => ![0, 0, 0] i
            | 1 => ![0, 0, 1] i
            | 2 => ![0, 1, 1] i
            | 3 => ![1, 1, 1] i) := by
    intro s
    rw [symFinTwoBasis_def, Module.Basis.coe_reindex, Function.comp_apply,
      Equiv.symm_trans_apply, Fin.revPerm_symm, Fin.revPerm_apply,
      Module.Basis.symmetricPower_apply, symFinTwoEquiv_symm_three_rev s]
    fin_cases s <;> exact SymmetricPower.tprodOfSym_ofFn (R := ℂ) (Pi.basisFun ℂ (Fin 2)) _
  have heval : ∀ (r s : Fin 4),
      ((symFinTwoBasis 3).repr (symFinTwoBasis 3 s)) r =
        (match r with
          | 0 => coordMultilinear0
          | 1 => coordMultilinear1
          | 2 => coordMultilinear2
          | 3 => coordMultilinear3)
          (fun i ↦ Pi.basisFun ℂ (Fin 2)
            (match s with
              | 0 => ![0, 0, 0] i
              | 1 => ![0, 0, 1] i
              | 2 => ![0, 1, 1] i
              | 3 => ![1, 1, 1] i)) := by
    intro r s
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    fin_cases r <;> fin_cases s <;>
      simp [coordMultilinear0, coordMultilinear1, coordMultilinear2, coordMultilinear3,
        Pi.basisFun_apply]
  have hlin : ∀ r : Fin 4,
      (Finsupp.lapply r : (Fin 4 →₀ ℂ) →ₗ[ℂ] ℂ).comp ((symFinTwoBasis 3).repr.toLinearMap) =
        SymmetricPower.lift
          (match r with
            | 0 => coordMultilinear0
            | 1 => coordMultilinear1
            | 2 => coordMultilinear2
            | 3 => coordMultilinear3)
          (fun e ↦ coordMultilinear_perm r e) := by
    intro r
    refine (symFinTwoBasis 3).ext fun s ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply]
    conv_rhs => rw [hb_eq s, SymmetricPower.lift_tprod]
    exact heval r s
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 := LinearMap.congr_fun (hlin 0) (⨂ₛ[ℂ] i : Fin 3, v i)
    simpa [coordMultilinear0] using h0
  · have h1 := LinearMap.congr_fun (hlin 1) (⨂ₛ[ℂ] i : Fin 3, v i)
    simpa [coordMultilinear1] using h1
  · have h2 := LinearMap.congr_fun (hlin 2) (⨂ₛ[ℂ] i : Fin 3, v i)
    simpa [coordMultilinear2] using h2
  · have h3 := LinearMap.congr_fun (hlin 3) (⨂ₛ[ℂ] i : Fin 3, v i)
    simpa [coordMultilinear3] using h3

/-! ### 3. Angular Matrix, Standard Form, and 24-Permutation Formula -/

/-- The `4 × 4` normalized angular matrix appearing in Section 2 (lines 265–282): column `k` has
the elementary symmetric polynomials `(1, e₁, e₂, e₃)` of `(ū_{k, j} : j ≠ k)`. -/
noncomputable def angularMatrix (z : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun r k ↦
    let a := star (unitDir z k (k.succAbove 0))
    let b := star (unitDir z k (k.succAbove 1))
    let c := star (unitDir z k (k.succAbove 2))
    match r with
    | 0 => 1
    | 1 => a + b + c
    | 2 => a * b + a * c + b * c
    | 3 => a * b * c

/-- Definitional expansion of `angularMatrix`. -/
theorem angularMatrix_def (z : Fin 4 → ℂ) :
    angularMatrix z = fun r k ↦
      let a := star (unitDir z k (k.succAbove 0))
      let b := star (unitDir z k (k.succAbove 1))
      let c := star (unitDir z k (k.succAbove 2))
      match r with
      | 0 => 1
      | 1 => a + b + c
      | 2 => a * b + a * c + b * c
      | 3 => a * b * c := rfl

/-- The angular part `At_ang = (∏_{j<k} u_{jk}) * det(angularMatrix z)` (Section 2, line 262). -/
noncomputable def angularDet (z : Fin 4 → ℂ) : ℂ :=
  (unitDir z 0 1 * unitDir z 0 2 * unitDir z 0 3 *
    unitDir z 1 2 * unitDir z 1 3 * unitDir z 2 3) * (angularMatrix z).det

/-- Definitional expansion of `angularDet`. -/
theorem angularDet_def (z : Fin 4 → ℂ) :
    angularDet z =
      (unitDir z 0 1 * unitDir z 0 2 * unitDir z 0 3 *
        unitDir z 1 2 * unitDir z 1 3 * unitDir z 2 3) * (angularMatrix z).det := rfl

private theorem ofReal_sqrt_mul_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (_hc : 0 ≤ c) :
    ((Real.sqrt a : ℝ) : ℂ) * ((Real.sqrt b : ℝ) : ℂ) * ((Real.sqrt c : ℝ) : ℂ) =
      ((Real.sqrt (a * b * c) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Real.sqrt_mul ha, ← Real.sqrt_mul (mul_nonneg ha hb)]

private noncomputable def planarColFactor (z : Fin 4 → ℂ) : Fin 4 → ℂ
  | 0 => ((Real.sqrt (edgeLen z 0 1 * edgeLen z 0 2 * edgeLen z 0 3) : ℝ) : ℂ)
  | 1 => ((Real.sqrt (edgeLen z 1 0 * edgeLen z 1 2 * edgeLen z 1 3) : ℝ) : ℂ) * unitDir z 1 0
  | 2 => ((Real.sqrt (edgeLen z 2 0 * edgeLen z 2 1 * edgeLen z 2 3) : ℝ) : ℂ) *
      (unitDir z 2 0 * unitDir z 2 1)
  | 3 => ((Real.sqrt (edgeLen z 3 0 * edgeLen z 3 1 * edgeLen z 3 2) : ℝ) : ℂ) *
      (unitDir z 3 0 * unitDir z 3 1 * unitDir z 3 2)

private theorem atiyahMatrix_planar_col0 {z : Fin 4 → ℂ} (hz : Function.Injective z) (r : Fin 4) :
    atiyahMatrix (planarLift z) r 0 = angularMatrix z r 0 * planarColFactor z 0 := by
  rw [atiyahMatrix_apply, atiyahColumn_def, planarColFactor]
  have ⟨h0, h1, h2, h3⟩ := symFinTwoBasis_three_repr_tprod
    (fun i ↦ pairToFinTwo (atiyahLift (planarLift z) 0 ((0 : Fin 4).succAbove i)))
  have hs0 : ((0 : Fin 4).succAbove 0) = 1 := by decide
  have hs1 : ((0 : Fin 4).succAbove 1) = 2 := by decide
  have hs2 : ((0 : Fin 4).succAbove 2) = 3 := by decide
  have hL0 := atiyahLift_planar_of_lt hz (show (0 : Fin 4) < 1 by decide)
  have hL1 := atiyahLift_planar_of_lt hz (show (0 : Fin 4) < 2 by decide)
  have hL2 := atiyahLift_planar_of_lt hz (show (0 : Fin 4) < 3 by decide)
  have hsqrt := ofReal_sqrt_mul_three
    (edgeLen_nonneg z 0 1) (edgeLen_nonneg z 0 2) (edgeLen_nonneg z 0 3)
  fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [h0, hs0, hs1, hs2, hL0, hL1, hL2]
    simp only [pairToFinTwo_zero, mul_one, angularMatrix]
    simpa [hs0, hs1, hs2] using hsqrt
  · rw [h1, hs0, hs1, hs2, hL0, hL1, hL2]
    simp only [pairToFinTwo_zero, pairToFinTwo_one, mul_one, angularMatrix, hs0, hs1, hs2]
    calc _ = (((Real.sqrt (edgeLen z 0 1) : ℝ) : ℂ) * ((Real.sqrt (edgeLen z 0 2) : ℝ) : ℂ) *
            ((Real.sqrt (edgeLen z 0 3) : ℝ) : ℂ)) *
          (star (unitDir z 0 1) + star (unitDir z 0 2) + star (unitDir z 0 3)) := by ring
      _ = _ := by rw [hsqrt]; ring
  · rw [h2, hs0, hs1, hs2, hL0, hL1, hL2]
    simp only [pairToFinTwo_zero, pairToFinTwo_one, mul_one, angularMatrix, hs0, hs1, hs2]
    calc _ = (((Real.sqrt (edgeLen z 0 1) : ℝ) : ℂ) * ((Real.sqrt (edgeLen z 0 2) : ℝ) : ℂ) *
            ((Real.sqrt (edgeLen z 0 3) : ℝ) : ℂ)) *
          (star (unitDir z 0 1) * star (unitDir z 0 2) +
            star (unitDir z 0 1) * star (unitDir z 0 3) +
            star (unitDir z 0 2) * star (unitDir z 0 3)) := by ring
      _ = _ := by rw [hsqrt]; ring
  · rw [h3, hs0, hs1, hs2, hL0, hL1, hL2]
    simp only [pairToFinTwo_one, angularMatrix, hs0, hs1, hs2]
    calc _ = (((Real.sqrt (edgeLen z 0 1) : ℝ) : ℂ) * ((Real.sqrt (edgeLen z 0 2) : ℝ) : ℂ) *
            ((Real.sqrt (edgeLen z 0 3) : ℝ) : ℂ)) *
          (star (unitDir z 0 1) * star (unitDir z 0 2) * star (unitDir z 0 3)) := by ring
      _ = _ := by rw [hsqrt]; ring

private theorem atiyahMatrix_planar_col1 {z : Fin 4 → ℂ} (hz : Function.Injective z) (r : Fin 4) :
    atiyahMatrix (planarLift z) r 1 = angularMatrix z r 1 * planarColFactor z 1 := by
  rw [atiyahMatrix_apply, atiyahColumn_def, planarColFactor]
  have ⟨h0, h1, h2, h3⟩ := symFinTwoBasis_three_repr_tprod
    (fun i ↦ pairToFinTwo (atiyahLift (planarLift z) 1 ((1 : Fin 4).succAbove i)))
  have hs0 : ((1 : Fin 4).succAbove 0) = 0 := by decide
  have hs1 : ((1 : Fin 4).succAbove 1) = 2 := by decide
  have hs2 : ((1 : Fin 4).succAbove 2) = 3 := by decide
  have hL0 := atiyahLift_planar_of_gt hz (show (0 : Fin 4) < 1 by decide)
  have hL1 := atiyahLift_planar_of_lt hz (show (1 : Fin 4) < 2 by decide)
  have hL2 := atiyahLift_planar_of_lt hz (show (1 : Fin 4) < 3 by decide)
  have hsqrt := ofReal_sqrt_mul_three
    (edgeLen_nonneg z 1 0) (edgeLen_nonneg z 1 2) (edgeLen_nonneg z 1 3)
  fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [h0, hs0, hs1, hs2, hL0, hL1, hL2]
    simp only [pairToFinTwo_zero, mul_one, angularMatrix]
    calc _ = (((Real.sqrt (edgeLen z 1 0) : ℝ) : ℂ) * ((Real.sqrt (edgeLen z 1 2) : ℝ) : ℂ) *
            ((Real.sqrt (edgeLen z 1 3) : ℝ) : ℂ)) * unitDir z 1 0 := by ring
      _ = _ := by rw [hsqrt]; ring
  · rw [h1, hs0, hs1, hs2, hL0, hL1, hL2]
    simp only [pairToFinTwo_zero, pairToFinTwo_one, mul_one, angularMatrix, hs0, hs1, hs2]
    calc _ = (((Real.sqrt (edgeLen z 1 0) : ℝ) : ℂ) * ((Real.sqrt (edgeLen z 1 2) : ℝ) : ℂ) *
            ((Real.sqrt (edgeLen z 1 3) : ℝ) : ℂ)) * unitDir z 1 0 *
          (star (unitDir z 1 0) + star (unitDir z 1 2) + star (unitDir z 1 3)) := by ring
      _ = _ := by rw [hsqrt]; ring
  · rw [h2, hs0, hs1, hs2, hL0, hL1, hL2]
    simp only [pairToFinTwo_zero, pairToFinTwo_one, mul_one, angularMatrix, hs0, hs1, hs2]
    calc _ = (((Real.sqrt (edgeLen z 1 0) : ℝ) : ℂ) * ((Real.sqrt (edgeLen z 1 2) : ℝ) : ℂ) *
            ((Real.sqrt (edgeLen z 1 3) : ℝ) : ℂ)) * unitDir z 1 0 *
          (star (unitDir z 1 0) * star (unitDir z 1 2) +
            star (unitDir z 1 0) * star (unitDir z 1 3) +
            star (unitDir z 1 2) * star (unitDir z 1 3)) := by ring
      _ = _ := by rw [hsqrt]; ring
  · rw [h3, hs0, hs1, hs2, hL0, hL1, hL2]
    simp only [pairToFinTwo_one, angularMatrix, hs0, hs1, hs2]
    calc _ = (((Real.sqrt (edgeLen z 1 0) : ℝ) : ℂ) * ((Real.sqrt (edgeLen z 1 2) : ℝ) : ℂ) *
            ((Real.sqrt (edgeLen z 1 3) : ℝ) : ℂ)) * unitDir z 1 0 *
          (star (unitDir z 1 0) * star (unitDir z 1 2) * star (unitDir z 1 3)) := by ring
      _ = _ := by rw [hsqrt]; ring

private theorem atiyahMatrix_planar_col2 {z : Fin 4 → ℂ} (hz : Function.Injective z) (r : Fin 4) :
    atiyahMatrix (planarLift z) r 2 = angularMatrix z r 2 * planarColFactor z 2 := by
  rw [atiyahMatrix_apply, atiyahColumn_def, planarColFactor]
  have ⟨h0, h1, h2, h3⟩ := symFinTwoBasis_three_repr_tprod
    (fun i ↦ pairToFinTwo (atiyahLift (planarLift z) 2 ((2 : Fin 4).succAbove i)))
  have hs0 : ((2 : Fin 4).succAbove 0) = 0 := by decide
  have hs1 : ((2 : Fin 4).succAbove 1) = 1 := by decide
  have hs2 : ((2 : Fin 4).succAbove 2) = 3 := by decide
  have hL0 := atiyahLift_planar_of_gt hz (show (0 : Fin 4) < 2 by decide)
  have hL1 := atiyahLift_planar_of_gt hz (show (1 : Fin 4) < 2 by decide)
  have hL2 := atiyahLift_planar_of_lt hz (show (2 : Fin 4) < 3 by decide)
  have hsqrt := ofReal_sqrt_mul_three
    (edgeLen_nonneg z 2 0) (edgeLen_nonneg z 2 1) (edgeLen_nonneg z 2 3)
  fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [h0, hs0, hs1, hs2, hL0, hL1, hL2]
    simp only [pairToFinTwo_zero, mul_one, angularMatrix]
    calc _ = (((Real.sqrt (edgeLen z 2 0) : ℝ) : ℂ) * ((Real.sqrt (edgeLen z 2 1) : ℝ) : ℂ) *
            ((Real.sqrt (edgeLen z 2 3) : ℝ) : ℂ)) * (unitDir z 2 0 * unitDir z 2 1) := by ring
      _ = _ := by rw [hsqrt]; ring
  · rw [h1, hs0, hs1, hs2, hL0, hL1, hL2]
    simp only [pairToFinTwo_zero, pairToFinTwo_one, mul_one, angularMatrix, hs0, hs1, hs2]
    calc _ = (((Real.sqrt (edgeLen z 2 0) : ℝ) : ℂ) * ((Real.sqrt (edgeLen z 2 1) : ℝ) : ℂ) *
            ((Real.sqrt (edgeLen z 2 3) : ℝ) : ℂ)) * (unitDir z 2 0 * unitDir z 2 1) *
          (star (unitDir z 2 0) + star (unitDir z 2 1) + star (unitDir z 2 3)) := by ring
      _ = _ := by rw [hsqrt]; ring
  · rw [h2, hs0, hs1, hs2, hL0, hL1, hL2]
    simp only [pairToFinTwo_zero, pairToFinTwo_one, mul_one, angularMatrix, hs0, hs1, hs2]
    calc _ = (((Real.sqrt (edgeLen z 2 0) : ℝ) : ℂ) * ((Real.sqrt (edgeLen z 2 1) : ℝ) : ℂ) *
            ((Real.sqrt (edgeLen z 2 3) : ℝ) : ℂ)) * (unitDir z 2 0 * unitDir z 2 1) *
          (star (unitDir z 2 0) * star (unitDir z 2 1) +
            star (unitDir z 2 0) * star (unitDir z 2 3) +
            star (unitDir z 2 1) * star (unitDir z 2 3)) := by ring
      _ = _ := by rw [hsqrt]; ring
  · rw [h3, hs0, hs1, hs2, hL0, hL1, hL2]
    simp only [pairToFinTwo_one, angularMatrix, hs0, hs1, hs2]
    calc _ = (((Real.sqrt (edgeLen z 2 0) : ℝ) : ℂ) * ((Real.sqrt (edgeLen z 2 1) : ℝ) : ℂ) *
            ((Real.sqrt (edgeLen z 2 3) : ℝ) : ℂ)) * (unitDir z 2 0 * unitDir z 2 1) *
          (star (unitDir z 2 0) * star (unitDir z 2 1) * star (unitDir z 2 3)) := by ring
      _ = _ := by rw [hsqrt]; ring

private theorem atiyahMatrix_planar_col3 {z : Fin 4 → ℂ} (hz : Function.Injective z) (r : Fin 4) :
    atiyahMatrix (planarLift z) r 3 = angularMatrix z r 3 * planarColFactor z 3 := by
  rw [atiyahMatrix_apply, atiyahColumn_def, planarColFactor]
  have ⟨h0, h1, h2, h3⟩ := symFinTwoBasis_three_repr_tprod
    (fun i ↦ pairToFinTwo (atiyahLift (planarLift z) 3 ((3 : Fin 4).succAbove i)))
  have hs0 : ((3 : Fin 4).succAbove 0) = 0 := by decide
  have hs1 : ((3 : Fin 4).succAbove 1) = 1 := by decide
  have hs2 : ((3 : Fin 4).succAbove 2) = 2 := by decide
  have hL0 := atiyahLift_planar_of_gt hz (show (0 : Fin 4) < 3 by decide)
  have hL1 := atiyahLift_planar_of_gt hz (show (1 : Fin 4) < 3 by decide)
  have hL2 := atiyahLift_planar_of_gt hz (show (2 : Fin 4) < 3 by decide)
  have hsqrt := ofReal_sqrt_mul_three
    (edgeLen_nonneg z 3 0) (edgeLen_nonneg z 3 1) (edgeLen_nonneg z 3 2)
  fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [h0, hs0, hs1, hs2, hL0, hL1, hL2]
    simp only [pairToFinTwo_zero, mul_one, angularMatrix]
    calc _ = (((Real.sqrt (edgeLen z 3 0) : ℝ) : ℂ) * ((Real.sqrt (edgeLen z 3 1) : ℝ) : ℂ) *
            ((Real.sqrt (edgeLen z 3 2) : ℝ) : ℂ)) *
          (unitDir z 3 0 * unitDir z 3 1 * unitDir z 3 2) := by ring
      _ = _ := by rw [hsqrt]; ring
  · rw [h1, hs0, hs1, hs2, hL0, hL1, hL2]
    simp only [pairToFinTwo_zero, pairToFinTwo_one, mul_one, angularMatrix, hs0, hs1, hs2]
    calc _ = (((Real.sqrt (edgeLen z 3 0) : ℝ) : ℂ) * ((Real.sqrt (edgeLen z 3 1) : ℝ) : ℂ) *
            ((Real.sqrt (edgeLen z 3 2) : ℝ) : ℂ)) *
          (unitDir z 3 0 * unitDir z 3 1 * unitDir z 3 2) *
          (star (unitDir z 3 0) + star (unitDir z 3 1) + star (unitDir z 3 2)) := by ring
      _ = _ := by rw [hsqrt]; ring
  · rw [h2, hs0, hs1, hs2, hL0, hL1, hL2]
    simp only [pairToFinTwo_zero, pairToFinTwo_one, mul_one, angularMatrix, hs0, hs1, hs2]
    calc _ = (((Real.sqrt (edgeLen z 3 0) : ℝ) : ℂ) * ((Real.sqrt (edgeLen z 3 1) : ℝ) : ℂ) *
            ((Real.sqrt (edgeLen z 3 2) : ℝ) : ℂ)) *
          (unitDir z 3 0 * unitDir z 3 1 * unitDir z 3 2) *
          (star (unitDir z 3 0) * star (unitDir z 3 1) +
            star (unitDir z 3 0) * star (unitDir z 3 2) +
            star (unitDir z 3 1) * star (unitDir z 3 2)) := by ring
      _ = _ := by rw [hsqrt]; ring
  · rw [h3, hs0, hs1, hs2, hL0, hL1, hL2]
    simp only [pairToFinTwo_one, angularMatrix, hs0, hs1, hs2]
    calc _ = (((Real.sqrt (edgeLen z 3 0) : ℝ) : ℂ) * ((Real.sqrt (edgeLen z 3 1) : ℝ) : ℂ) *
            ((Real.sqrt (edgeLen z 3 2) : ℝ) : ℂ)) *
          (unitDir z 3 0 * unitDir z 3 1 * unitDir z 3 2) *
          (star (unitDir z 3 0) * star (unitDir z 3 1) * star (unitDir z 3 2)) := by ring
      _ = _ := by rw [hsqrt]; ring

/-- **Standard form of the 4-point planar Atiyah determinant** (Section 2, line 288):
`At(z₀, z₁, z₂, z₃) = P * At_ang`. -/
theorem atiyahDet_planar_eq_standard {z : Fin 4 → ℂ} (hz : Function.Injective z) :
    atiyahDet (planarLift z) = ((scalarPart z : ℝ) : ℂ) * angularDet z := by
  have hmat :
      atiyahMatrix (planarLift z) =
        angularMatrix z * Matrix.diagonal (planarColFactor z) := by
    ext r k
    rw [Matrix.mul_diagonal]
    fin_cases k
    · exact atiyahMatrix_planar_col0 hz r
    · exact atiyahMatrix_planar_col1 hz r
    · exact atiyahMatrix_planar_col2 hz r
    · exact atiyahMatrix_planar_col3 hz r
  have hcol :
      planarColFactor z 0 * planarColFactor z 1 * planarColFactor z 2 * planarColFactor z 3 =
        ((scalarPart z : ℝ) : ℂ) *
          (unitDir z 0 1 * unitDir z 0 2 * unitDir z 0 3 *
            unitDir z 1 2 * unitDir z 1 3 * unitDir z 2 3) := by
    simp only [planarColFactor]
    have h01 : edgeLen z 1 0 = edgeLen z 0 1 := edgeLen_symm _ _ _
    have h02 : edgeLen z 2 0 = edgeLen z 0 2 := edgeLen_symm _ _ _
    have h03 : edgeLen z 3 0 = edgeLen z 0 3 := edgeLen_symm _ _ _
    have h12 : edgeLen z 2 1 = edgeLen z 1 2 := edgeLen_symm _ _ _
    have h13 : edgeLen z 3 1 = edgeLen z 1 3 := edgeLen_symm _ _ _
    have h23 : edgeLen z 3 2 = edgeLen z 2 3 := edgeLen_symm _ _ _
    have hu10 : unitDir z 1 0 = -unitDir z 0 1 := unitDir_symm _ _ _
    have hu20 : unitDir z 2 0 = -unitDir z 0 2 := unitDir_symm _ _ _
    have hu21 : unitDir z 2 1 = -unitDir z 1 2 := unitDir_symm _ _ _
    have hu30 : unitDir z 3 0 = -unitDir z 0 3 := unitDir_symm _ _ _
    have hu31 : unitDir z 3 1 = -unitDir z 1 3 := unitDir_symm _ _ _
    have hu32 : unitDir z 3 2 = -unitDir z 2 3 := unitDir_symm _ _ _
    have hrad :
        ((Real.sqrt (edgeLen z 0 1 * edgeLen z 0 2 * edgeLen z 0 3) : ℝ) : ℂ) *
          ((Real.sqrt (edgeLen z 1 0 * edgeLen z 1 2 * edgeLen z 1 3) : ℝ) : ℂ) *
          ((Real.sqrt (edgeLen z 2 0 * edgeLen z 2 1 * edgeLen z 2 3) : ℝ) : ℂ) *
          ((Real.sqrt (edgeLen z 3 0 * edgeLen z 3 1 * edgeLen z 3 2) : ℝ) : ℂ) =
        ((scalarPart z : ℝ) : ℂ) := by
      rw [h01, h02, h03, h12, h13, h23, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul]
      congr 1
      have hsq :
          (edgeLen z 0 1 * edgeLen z 0 2 * edgeLen z 0 3) *
            (edgeLen z 0 1 * edgeLen z 1 2 * edgeLen z 1 3) *
            (edgeLen z 0 2 * edgeLen z 1 2 * edgeLen z 2 3) *
            (edgeLen z 0 3 * edgeLen z 1 3 * edgeLen z 2 3) =
          (scalarPart z) ^ 2 := by
        rw [scalarPart_def]
        ring
      have h01' := edgeLen_nonneg z 0 1
      have h02' := edgeLen_nonneg z 0 2
      have h03' := edgeLen_nonneg z 0 3
      have h12' := edgeLen_nonneg z 1 2
      have h13' := edgeLen_nonneg z 1 3
      have h23' := edgeLen_nonneg z 2 3
      rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg h01' h02') h03'),
        ← Real.sqrt_mul (mul_nonneg (mul_nonneg (mul_nonneg h01' h02') h03')
          (mul_nonneg (mul_nonneg h01' h12') h13')),
        ← Real.sqrt_mul (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h01' h02') h03')
          (mul_nonneg (mul_nonneg h01' h12') h13'))
          (mul_nonneg (mul_nonneg h02' h12') h23')),
        hsq, Real.sqrt_sq (scalarPart_nonneg z)]
    calc _ = (((Real.sqrt (edgeLen z 0 1 * edgeLen z 0 2 * edgeLen z 0 3) : ℝ) : ℂ) *
            ((Real.sqrt (edgeLen z 1 0 * edgeLen z 1 2 * edgeLen z 1 3) : ℝ) : ℂ) *
            ((Real.sqrt (edgeLen z 2 0 * edgeLen z 2 1 * edgeLen z 2 3) : ℝ) : ℂ) *
            ((Real.sqrt (edgeLen z 3 0 * edgeLen z 3 1 * edgeLen z 3 2) : ℝ) : ℂ)) *
          ((-1 : ℂ) ^ 6 * (unitDir z 0 1 * unitDir z 0 2 * unitDir z 0 3 *
            unitDir z 1 2 * unitDir z 1 3 * unitDir z 2 3)) := by
          rw [hu10, hu20, hu21, hu30, hu31, hu32]; ring
      _ = _ := by rw [hrad]; ring
  calc atiyahDet (planarLift z)
      = (angularMatrix z).det *
          (planarColFactor z 0 * planarColFactor z 1 *
            planarColFactor z 2 * planarColFactor z 3) := by
        rw [atiyahDet_def, hmat, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_four]
    _ = ((scalarPart z : ℝ) : ℂ) * angularDet z := by
        rw [hcol, angularDet_def]
        ring

/-! ### 4. The 24-Permutation Angular Formula, Reality, and `Perm (Fin 4)` Symmetry -/

/-- Complex unit direction ratio `u_{ij} * ū_{ik}` at vertex `i`. In `ℂ`, its argument equals
the oriented angle `∠(z_j - z_i, z_k - z_i)` (or `exp(i * angle)`). -/
noncomputable def dirRatio (z : Fin 4 → ℂ) (i j k : Fin 4) : ℂ :=
  unitDir z i j * star (unitDir z i k)

/-- Definitional expansion of `dirRatio`. -/
theorem dirRatio_def (z : Fin 4 → ℂ) (i j k : Fin 4) :
    dirRatio z i j k = unitDir z i j * star (unitDir z i k) := rfl

@[simp]
theorem dirRatio_self {z : Fin 4 → ℂ} (hz : Function.Injective z) {i j : Fin 4} (hij : i ≠ j) :
    dirRatio z i j j = 1 :=
  unitDir_mul_conj hz hij

theorem dirRatio_conj {z : Fin 4 → ℂ} (i j k : Fin 4) :
    star (dirRatio z i j k) = dirRatio z i k j := by
  rw [dirRatio_def, dirRatio_def, star_mul, star_star, mul_comm]

/-- The permutation summand `T(z, σ) = (1 + u_{b,a} ū_{b,c} + u_{b,a} ū_{b,d}) *
(1 + u_{c,a} ū_{c,d} + u_{c,b} ū_{c,d})` for `σ = (a, b, c, d)` (Section 3, line 374). -/
noncomputable def angularPermTerm (z : Fin 4 → ℂ) (σ : Equiv.Perm (Fin 4)) : ℂ :=
  let a := σ 0
  let b := σ 1
  let c := σ 2
  let d := σ 3
  (1 + dirRatio z b a c + dirRatio z b a d) * (1 + dirRatio z c a d + dirRatio z c b d)

/-- Definitional expansion of `angularPermTerm`. -/
theorem angularPermTerm_def (z : Fin 4 → ℂ) (σ : Equiv.Perm (Fin 4)) :
    angularPermTerm z σ =
      (1 + dirRatio z (σ 1) (σ 0) (σ 2) + dirRatio z (σ 1) (σ 0) (σ 3)) *
        (1 + dirRatio z (σ 2) (σ 0) (σ 3) + dirRatio z (σ 2) (σ 1) (σ 3)) := rfl

/-- Elementary symmetric entries `(e₁, e₂, e₃)` of column `k` of `angularMatrix z` expressed via
any ordering `(a, b, c)` of `{0, 1, 2, 3} \ {k}`. -/
private theorem angularMatrix_col_eq_symm (z : Fin 4 → ℂ) {k a b c : Fin 4}
    (hka : k ≠ a) (hkb : k ≠ b) (hkc : k ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    angularMatrix z 1 k =
      star (unitDir z k a) + star (unitDir z k b) + star (unitDir z k c) ∧
    angularMatrix z 2 k =
      star (unitDir z k a) * star (unitDir z k b) +
        star (unitDir z k a) * star (unitDir z k c) +
        star (unitDir z k b) * star (unitDir z k c) ∧
    angularMatrix z 3 k =
      star (unitDir z k a) * star (unitDir z k b) * star (unitDir z k c) := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp only [ne_eq, not_true_eq_false] at hka hkb hkc hab hac hbc <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    simp only [angularMatrix, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      show ((0 : Fin 4).succAbove 0) = 1 by decide,
      show ((0 : Fin 4).succAbove 1) = 2 by decide,
      show ((0 : Fin 4).succAbove 2) = 3 by decide,
      show ((1 : Fin 4).succAbove 0) = 0 by decide,
      show ((1 : Fin 4).succAbove 1) = 2 by decide,
      show ((1 : Fin 4).succAbove 2) = 3 by decide,
      show ((2 : Fin 4).succAbove 0) = 0 by decide,
      show ((2 : Fin 4).succAbove 1) = 1 by decide,
      show ((2 : Fin 4).succAbove 2) = 3 by decide,
      show ((3 : Fin 4).succAbove 0) = 0 by decide,
      show ((3 : Fin 4).succAbove 1) = 1 by decide,
      show ((3 : Fin 4).succAbove 2) = 2 by decide] <;>
    ring

/-- For every permutation `σ : Equiv.Perm (Fin 4)`, the signed determinant summand in `angularDet z`
equals `angularPermTerm z σ` (Section 3, lines 368–378). -/
theorem angularDet_perm_summand_eq {z : Fin 4 → ℂ} (hz : Function.Injective z)
    (σ : Equiv.Perm (Fin 4)) :
    (σ.sign : ℂ) *
      (unitDir z 0 1 * unitDir z 0 2 * unitDir z 0 3 *
        unitDir z 1 2 * unitDir z 1 3 * unitDir z 2 3) *
      (angularMatrix z 0 (σ 0) * angularMatrix z 1 (σ 1) *
        angularMatrix z 2 (σ 2) * angularMatrix z 3 (σ 3)) =
    angularPermTerm z σ := by
  have hprod_sign :
      (unitDir z 0 1 * unitDir z 0 2 * unitDir z 0 3 *
        unitDir z 1 2 * unitDir z 1 3 * unitDir z 2 3) =
      (σ.sign : ℂ) *
        (unitDir z (σ 0) (σ 1) * unitDir z (σ 0) (σ 2) * unitDir z (σ 0) (σ 3) *
          unitDir z (σ 1) (σ 2) * unitDir z (σ 1) (σ 3) * unitDir z (σ 2) (σ 3)) := by
    have hanti : ∀ i j : Fin 4, unitDir z i j = -unitDir z j i := fun i j ↦ unitDir_symm z j i
    have hcomp := σ.prod_Ioi_comp_eq_sign_mul_prod hanti
    have hLHS :
        ∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, unitDir z (σ i) (σ j) =
          unitDir z (σ 0) (σ 1) * unitDir z (σ 0) (σ 2) * unitDir z (σ 0) (σ 3) *
            unitDir z (σ 1) (σ 2) * unitDir z (σ 1) (σ 3) * unitDir z (σ 2) (σ 3) := by
      simp only [Fin.prod_univ_four, show Finset.Ioi (0 : Fin 4) = {1, 2, 3} by decide,
        show Finset.Ioi (1 : Fin 4) = {2, 3} by decide,
        show Finset.Ioi (2 : Fin 4) = {3} by decide,
        show Finset.Ioi (3 : Fin 4) = ∅ by decide,
        Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
        Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty, mul_one]
      ring
    have hRHS :
        ∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, unitDir z i j =
          unitDir z 0 1 * unitDir z 0 2 * unitDir z 0 3 *
            unitDir z 1 2 * unitDir z 1 3 * unitDir z 2 3 := by
      simp only [Fin.prod_univ_four, show Finset.Ioi (0 : Fin 4) = {1, 2, 3} by decide,
        show Finset.Ioi (1 : Fin 4) = {2, 3} by decide,
        show Finset.Ioi (2 : Fin 4) = {3} by decide,
        show Finset.Ioi (3 : Fin 4) = ∅ by decide,
        Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
        Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty, mul_one]
      ring
    rw [hLHS, hRHS] at hcomp
    have hsq : ((σ.sign : ℂ)) ^ 2 = 1 := by
      rcases Int.units_eq_one_or σ.sign with hs | hs <;> simp [hs]
    calc (unitDir z 0 1 * unitDir z 0 2 * unitDir z 0 3 *
            unitDir z 1 2 * unitDir z 1 3 * unitDir z 2 3)
        = (σ.sign : ℂ) ^ 2 * (unitDir z 0 1 * unitDir z 0 2 * unitDir z 0 3 *
            unitDir z 1 2 * unitDir z 1 3 * unitDir z 2 3) := by rw [hsq, one_mul]
      _ = (σ.sign : ℂ) * ((σ.sign : ℂ) * (unitDir z 0 1 * unitDir z 0 2 * unitDir z 0 3 *
            unitDir z 1 2 * unitDir z 1 3 * unitDir z 2 3)) := by ring
      _ = _ := by rw [← hcomp]
  have hsq : ((σ.sign : ℂ)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or σ.sign with hs | hs <;> simp [hs]
  have ⟨hb1, _, _⟩ := angularMatrix_col_eq_symm z
    (σ.injective.ne (by decide : (1 : Fin 4) ≠ 0))
    (σ.injective.ne (by decide : (1 : Fin 4) ≠ 2))
    (σ.injective.ne (by decide : (1 : Fin 4) ≠ 3))
    (σ.injective.ne (by decide : (0 : Fin 4) ≠ 2))
    (σ.injective.ne (by decide : (0 : Fin 4) ≠ 3))
    (σ.injective.ne (by decide : (2 : Fin 4) ≠ 3))
  have ⟨_, hc2, _⟩ := angularMatrix_col_eq_symm z
    (σ.injective.ne (by decide : (2 : Fin 4) ≠ 0))
    (σ.injective.ne (by decide : (2 : Fin 4) ≠ 1))
    (σ.injective.ne (by decide : (2 : Fin 4) ≠ 3))
    (σ.injective.ne (by decide : (0 : Fin 4) ≠ 1))
    (σ.injective.ne (by decide : (0 : Fin 4) ≠ 3))
    (σ.injective.ne (by decide : (1 : Fin 4) ≠ 3))
  have ⟨_, _, hd3⟩ := angularMatrix_col_eq_symm z
    (σ.injective.ne (by decide : (3 : Fin 4) ≠ 0))
    (σ.injective.ne (by decide : (3 : Fin 4) ≠ 1))
    (σ.injective.ne (by decide : (3 : Fin 4) ≠ 2))
    (σ.injective.ne (by decide : (0 : Fin 4) ≠ 1))
    (σ.injective.ne (by decide : (0 : Fin 4) ≠ 2))
    (σ.injective.ne (by decide : (1 : Fin 4) ≠ 2))
  have ha0 : angularMatrix z 0 (σ 0) = 1 := rfl
  have ha_bc : unitDir z (σ 0) (σ 1) * unitDir z (σ 0) (σ 2) * unitDir z (σ 0) (σ 3) *
      unitDir z (σ 1) (σ 2) * unitDir z (σ 1) (σ 3) * unitDir z (σ 2) (σ 3) *
      (1 * angularMatrix z 1 (σ 1) * angularMatrix z 2 (σ 2) * angularMatrix z 3 (σ 3)) =
      angularPermTerm z σ := by
    rw [hb1, hc2, hd3, angularPermTerm_def]
    have h01 : unitDir z (σ 0) (σ 1) = -unitDir z (σ 1) (σ 0) := unitDir_symm _ _ _
    have h02 : unitDir z (σ 0) (σ 2) = -unitDir z (σ 2) (σ 0) := unitDir_symm _ _ _
    have h03 : unitDir z (σ 0) (σ 3) = -unitDir z (σ 3) (σ 0) := unitDir_symm _ _ _
    have h12 : unitDir z (σ 1) (σ 2) = -unitDir z (σ 2) (σ 1) := unitDir_symm _ _ _
    have h13 : unitDir z (σ 1) (σ 3) = -unitDir z (σ 3) (σ 1) := unitDir_symm _ _ _
    have h23 : unitDir z (σ 2) (σ 3) = -unitDir z (σ 3) (σ 2) := unitDir_symm _ _ _
    have hc10 : unitDir z (σ 1) (σ 0) * star (unitDir z (σ 1) (σ 0)) = 1 :=
      unitDir_mul_conj hz (σ.injective.ne (by decide))
    have hc20 : unitDir z (σ 2) (σ 0) * star (unitDir z (σ 2) (σ 0)) = 1 :=
      unitDir_mul_conj hz (σ.injective.ne (by decide))
    have hc21 : unitDir z (σ 2) (σ 1) * star (unitDir z (σ 2) (σ 1)) = 1 :=
      unitDir_mul_conj hz (σ.injective.ne (by decide))
    have hc30 : unitDir z (σ 3) (σ 0) * star (unitDir z (σ 3) (σ 0)) = 1 :=
      unitDir_mul_conj hz (σ.injective.ne (by decide))
    have hc31 : unitDir z (σ 3) (σ 1) * star (unitDir z (σ 3) (σ 1)) = 1 :=
      unitDir_mul_conj hz (σ.injective.ne (by decide))
    have hc32 : unitDir z (σ 3) (σ 2) * star (unitDir z (σ 3) (σ 2)) = 1 :=
      unitDir_mul_conj hz (σ.injective.ne (by decide))
    have hstep1 :
        unitDir z (σ 1) (σ 0) *
          (star (unitDir z (σ 1) (σ 0)) + star (unitDir z (σ 1) (σ 2)) +
            star (unitDir z (σ 1) (σ 3))) =
        1 + dirRatio z (σ 1) (σ 0) (σ 2) + dirRatio z (σ 1) (σ 0) (σ 3) := by
      simp only [dirRatio_def]
      calc _ = unitDir z (σ 1) (σ 0) * star (unitDir z (σ 1) (σ 0)) +
              unitDir z (σ 1) (σ 0) * star (unitDir z (σ 1) (σ 2)) +
              unitDir z (σ 1) (σ 0) * star (unitDir z (σ 1) (σ 3)) := by ring
        _ = _ := by rw [hc10]
    have hstep2 :
        unitDir z (σ 2) (σ 0) * unitDir z (σ 2) (σ 1) *
          (star (unitDir z (σ 2) (σ 0)) * star (unitDir z (σ 2) (σ 1)) +
            star (unitDir z (σ 2) (σ 0)) * star (unitDir z (σ 2) (σ 3)) +
            star (unitDir z (σ 2) (σ 1)) * star (unitDir z (σ 2) (σ 3))) =
        1 + dirRatio z (σ 2) (σ 0) (σ 3) + dirRatio z (σ 2) (σ 1) (σ 3) := by
      simp only [dirRatio_def]
      calc _ = (unitDir z (σ 2) (σ 0) * star (unitDir z (σ 2) (σ 0))) *
              (unitDir z (σ 2) (σ 1) * star (unitDir z (σ 2) (σ 1))) +
            (unitDir z (σ 2) (σ 0) * star (unitDir z (σ 2) (σ 0))) *
              (unitDir z (σ 2) (σ 1) * star (unitDir z (σ 2) (σ 3))) +
            (unitDir z (σ 2) (σ 1) * star (unitDir z (σ 2) (σ 1))) *
              (unitDir z (σ 2) (σ 0) * star (unitDir z (σ 2) (σ 3))) := by ring
        _ = _ := by rw [hc20, hc21]; ring
    have hstep3 :
        unitDir z (σ 3) (σ 0) * unitDir z (σ 3) (σ 1) * unitDir z (σ 3) (σ 2) *
          (star (unitDir z (σ 3) (σ 0)) * star (unitDir z (σ 3) (σ 1)) *
            star (unitDir z (σ 3) (σ 2))) = 1 := by
      calc _ = (unitDir z (σ 3) (σ 0) * star (unitDir z (σ 3) (σ 0))) *
              (unitDir z (σ 3) (σ 1) * star (unitDir z (σ 3) (σ 1))) *
              (unitDir z (σ 3) (σ 2) * star (unitDir z (σ 3) (σ 2))) := by ring
        _ = 1 := by rw [hc30, hc31, hc32]; ring
    calc unitDir z (σ 0) (σ 1) * unitDir z (σ 0) (σ 2) * unitDir z (σ 0) (σ 3) *
          unitDir z (σ 1) (σ 2) * unitDir z (σ 1) (σ 3) * unitDir z (σ 2) (σ 3) *
          (1 * (star (unitDir z (σ 1) (σ 0)) + star (unitDir z (σ 1) (σ 2)) +
              star (unitDir z (σ 1) (σ 3))) *
            (star (unitDir z (σ 2) (σ 0)) * star (unitDir z (σ 2) (σ 1)) +
              star (unitDir z (σ 2) (σ 0)) * star (unitDir z (σ 2) (σ 3)) +
              star (unitDir z (σ 2) (σ 1)) * star (unitDir z (σ 2) (σ 3))) *
            (star (unitDir z (σ 3) (σ 0)) * star (unitDir z (σ 3) (σ 1)) *
              star (unitDir z (σ 3) (σ 2))))
        = (unitDir z (σ 1) (σ 0) *
            (star (unitDir z (σ 1) (σ 0)) + star (unitDir z (σ 1) (σ 2)) +
              star (unitDir z (σ 1) (σ 3)))) *
          (unitDir z (σ 2) (σ 0) * unitDir z (σ 2) (σ 1) *
            (star (unitDir z (σ 2) (σ 0)) * star (unitDir z (σ 2) (σ 1)) +
              star (unitDir z (σ 2) (σ 0)) * star (unitDir z (σ 2) (σ 3)) +
              star (unitDir z (σ 2) (σ 1)) * star (unitDir z (σ 2) (σ 3)))) *
          (unitDir z (σ 3) (σ 0) * unitDir z (σ 3) (σ 1) * unitDir z (σ 3) (σ 2) *
            (star (unitDir z (σ 3) (σ 0)) * star (unitDir z (σ 3) (σ 1)) *
              star (unitDir z (σ 3) (σ 2)))) := by
          rw [h01, h02, h03, h12, h13, h23]; ring
      _ = _ := by rw [hstep1, hstep2, hstep3, mul_one]
  rw [hprod_sign, ha0]
  calc ((σ.sign : ℂ) * ((σ.sign : ℂ) * (unitDir z (σ 0) (σ 1) * unitDir z (σ 0) (σ 2) *
          unitDir z (σ 0) (σ 3) * unitDir z (σ 1) (σ 2) * unitDir z (σ 1) (σ 3) *
          unitDir z (σ 2) (σ 3)))) *
        (1 * angularMatrix z 1 (σ 1) * angularMatrix z 2 (σ 2) * angularMatrix z 3 (σ 3))
      = ((σ.sign : ℂ)) ^ 2 *
          (unitDir z (σ 0) (σ 1) * unitDir z (σ 0) (σ 2) * unitDir z (σ 0) (σ 3) *
            unitDir z (σ 1) (σ 2) * unitDir z (σ 1) (σ 3) * unitDir z (σ 2) (σ 3) *
            (1 * angularMatrix z 1 (σ 1) * angularMatrix z 2 (σ 2) * angularMatrix z 3 (σ 3))) := by
        ring
    _ = _ := by rw [hsq, one_mul, ha_bc]

/-- **24-permutation formula for `angularDet z`** (Section 3, lines 368–378):
`At_ang = ∑ σ : Perm (Fin 4), (1 + u_{b,a} ū_{b,c} + u_{b,a} ū_{b,d}) *`
`(1 + u_{c,a} ū_{c,d} + u_{c,b} ū_{c,d})`. -/
theorem angularDet_eq_sum_perm {z : Fin 4 → ℂ} (hz : Function.Injective z) :
    angularDet z = ∑ σ : Equiv.Perm (Fin 4), angularPermTerm z σ := by
  rw [angularDet_def, Matrix.det_apply', Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin 4)))
    (fun σ ↦ angularPermTerm z σ) _ fun σ ↦ ?_).symm
  have hprod :
      (∏ i : Fin 4, angularMatrix z (σ.symm i) i) =
        angularMatrix z 0 (σ 0) * angularMatrix z 1 (σ 1) *
          angularMatrix z 2 (σ 2) * angularMatrix z 3 (σ 3) := by
    calc (∏ i : Fin 4, angularMatrix z (σ.symm i) i)
        = ∏ r : Fin 4, angularMatrix z r (σ r) :=
          Fintype.prod_equiv σ.symm (fun i ↦ angularMatrix z (σ.symm i) i)
            (fun r ↦ angularMatrix z r (σ r)) fun r ↦ by simp
      _ = _ := by rw [Fin.prod_univ_four]
  simp only [Equiv.inv_apply]
  rw [Equiv.Perm.sign_inv,
    show (∏ x, angularMatrix z (σ⁻¹ x) x) = ∏ i, angularMatrix z (σ.symm i) i from rfl, hprod]
  calc angularPermTerm z σ
      = (σ.sign : ℂ) *
          (unitDir z 0 1 * unitDir z 0 2 * unitDir z 0 3 *
            unitDir z 1 2 * unitDir z 1 3 * unitDir z 2 3) *
          (angularMatrix z 0 (σ 0) * angularMatrix z 1 (σ 1) *
            angularMatrix z 2 (σ 2) * angularMatrix z 3 (σ 3)) :=
        (angularDet_perm_summand_eq hz σ).symm
    _ = (unitDir z 0 1 * unitDir z 0 2 * unitDir z 0 3 *
          unitDir z 1 2 * unitDir z 1 3 * unitDir z 2 3) *
        ((σ.sign : ℂ) * (angularMatrix z 0 (σ 0) * angularMatrix z 1 (σ 1) *
          angularMatrix z 2 (σ 2) * angularMatrix z 3 (σ 3))) := by ring

/-- Reversing the permutation `(a, b, c, d) ↦ (d, c, b, a)` conjugates `angularPermTerm`
(Section 3, line 380). -/
theorem star_angularPermTerm (z : Fin 4 → ℂ) (σ : Equiv.Perm (Fin 4)) :
    star (angularPermTerm z σ) = angularPermTerm z (Fin.revPerm.trans σ) := by
  simp only [angularPermTerm_def, Equiv.coe_trans, Function.comp_apply, Fin.revPerm_apply,
    show Fin.rev 0 = (3 : Fin 4) by decide,
    show Fin.rev 1 = (2 : Fin 4) by decide,
    show Fin.rev 2 = (1 : Fin 4) by decide,
    show Fin.rev 3 = (0 : Fin 4) by decide]
  simp only [star_mul, star_add, star_one, dirRatio_conj]
  ring

/-- `angularDet z` is always real: `(angularDet z).im = 0`. -/
theorem angularDet_im_eq_zero {z : Fin 4 → ℂ} (hz : Function.Injective z) :
    (angularDet z).im = 0 := by
  have hconj : star (angularDet z) = angularDet z := by
    rw [angularDet_eq_sum_perm hz, star_sum]
    simp_rw [star_angularPermTerm]
    exact Fintype.sum_equiv (Equiv.mulRight Fin.revPerm) _ _ fun _ ↦ rfl
  rw [Complex.star_def, Complex.conj_eq_iff_im] at hconj
  exact hconj

/-- The 4-point planar Atiyah determinant is always real: `(atiyahDet (planarLift z)).im = 0`. -/
theorem atiyahDet_planar_im_eq_zero {z : Fin 4 → ℂ} (hz : Function.Injective z) :
    (atiyahDet (planarLift z)).im = 0 := by
  rw [atiyahDet_planar_eq_standard hz, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    angularDet_im_eq_zero hz]
  ring

/-- **Permutation symmetry of `angularDet`** (Section 2): relabelling the four planar points
by any `τ : Equiv.Perm (Fin 4)` preserves `angularDet` verbatim. -/
theorem angularDet_comp_perm {z : Fin 4 → ℂ} (hz : Function.Injective z)
    (τ : Equiv.Perm (Fin 4)) : angularDet (z ∘ τ) = angularDet z := by
  rw [angularDet_eq_sum_perm (hz.comp τ.injective), angularDet_eq_sum_perm hz]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
  simp only [angularPermTerm_def, dirRatio_def, unitDir_def, edgeLen_def, Function.comp_apply,
    Equiv.coe_mulLeft, Equiv.Perm.mul_apply]

/-- **Permutation symmetry of `scalarPart`**: relabelling by `τ` preserves `scalarPart`. -/
theorem scalarPart_comp_perm (z : Fin 4 → ℂ) (τ : Equiv.Perm (Fin 4)) :
    scalarPart (z ∘ τ) = scalarPart z := by
  have hprod :
      (∏ p : {p : Fin 4 × Fin 4 // p.1 < p.2}, (2 * edgeLen (z ∘ τ) p.1.1 p.1.2)) =
        ∏ p : {p : Fin 4 × Fin 4 // p.1 < p.2}, (2 * edgeLen z p.1.1 p.1.2) := by
    refine Fintype.prod_equiv
      ⟨fun p ↦ if h : τ p.1.1 < τ p.1.2 then ⟨(τ p.1.1, τ p.1.2), h⟩
        else ⟨(τ p.1.2, τ p.1.1), lt_of_le_of_ne (not_lt.mp h) (τ.injective.ne p.2.ne).symm⟩,
       fun q ↦ if h : τ.symm q.1.1 < τ.symm q.1.2 then ⟨(τ.symm q.1.1, τ.symm q.1.2), h⟩
        else ⟨(τ.symm q.1.2, τ.symm q.1.1),
          lt_of_le_of_ne (not_lt.mp h) (τ.symm.injective.ne q.2.ne).symm⟩,
       ?_, ?_⟩ _ _ ?_
    · intro ⟨⟨a, b⟩, hab⟩
      dsimp only
      split_ifs with h1 h2 h3
      · ext <;> simp
      · simp only [Equiv.symm_apply_apply] at h2
        exact absurd hab h2
      · simp only [Equiv.symm_apply_apply] at h3
        exact absurd h3 (lt_asymm hab)
      · ext <;> simp
    · intro ⟨⟨a, b⟩, hab⟩
      dsimp only
      split_ifs with h1 h2 h3
      · ext <;> simp
      · simp only [Equiv.apply_symm_apply] at h2
        exact absurd hab h2
      · simp only [Equiv.apply_symm_apply] at h3
        exact absurd h3 (lt_asymm hab)
      · ext <;> simp
    · intro ⟨⟨a, b⟩, hab⟩
      dsimp only [Equiv.coe_fn_mk]
      split_ifs
      · rfl
      · exact congrArg (2 * ·) (edgeLen_symm _ _ _)
  rw [prod_pairs_edgeLen, prod_pairs_edgeLen] at hprod
  linarith

/-- **Permutation symmetry of the 4-point planar Atiyah determinant**: relabelling the four
planar points by any `τ : Equiv.Perm (Fin 4)` preserves `atiyahDet (planarLift z)` verbatim. -/
theorem atiyahDet_planar_comp_perm {z : Fin 4 → ℂ} (hz : Function.Injective z)
    (τ : Equiv.Perm (Fin 4)) :
    atiyahDet (planarLift (z ∘ τ)) = atiyahDet (planarLift z) := by
  rw [atiyahDet_planar_eq_standard (hz.comp τ.injective), atiyahDet_planar_eq_standard hz,
    scalarPart_comp_perm, angularDet_comp_perm hz τ]

theorem norm_atiyahDet_planar_comp_perm {z : Fin 4 → ℂ} (hz : Function.Injective z)
    (τ : Equiv.Perm (Fin 4)) :
    ‖atiyahDet (planarLift (z ∘ τ))‖ = ‖atiyahDet (planarLift z)‖ := by
  rw [atiyahDet_planar_comp_perm hz τ]

end Papers.arxiv_2202_01061
