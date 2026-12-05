module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Boily, Dominic Rochon, "On the
   Algebraic Foundation of the Mandelbulb", arXiv:2206.06332 (v1),
   https://arxiv.org/abs/2206.06332, DOI: https://doi.org/10.1142/S0218348X23500627. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.MandelbrotSet
public import Papers.arxiv_2206_06332.Preliminaries

/-!
# The Quaternionic Mandelbrot Set and Its 3D Slices

Section 3 of Boily and Rochon, *On the Algebraic Foundation of the Mandelbulb*
(`arXiv:2206.06332v1`), formalizing the quaternionic Mandelbrot set $\mathcal{M}_{\mathbb{H}}$,
the principal 3D subspaces $\mathbb{H}(\mathbf{i}_k, \mathbf{i}_l, \mathbf{i}_m)$ and slices
$\mathcal{H}(\mathbf{i}_k, \mathbf{i}_l, \mathbf{i}_m)$, the reduction to the complex Mandelbrot
set $\mathcal{M}$ (`\label{theo:lienmandelbrot}`), the axial rotation characterization of
$\mathcal{H}(1,i,j)$, $\mathcal{H}(1,i,k)$, and $\mathcal{H}(1,j,k)$ (`\label{theo:quatslice}`),
and the closed-ball containment of the Metasphere $\mathcal{H}(i,j,k)$.

## Main declarations

* `Papers.arxiv_2206_06332.quatQuadraticMap`: the quadratic map $P_c(q) = q^2 + c$ on `ℍ`.
* `Papers.arxiv_2206_06332.quatMandelbrotSet`: $\mathcal{M}_{\mathbb{H}}$ (Definition 2).
* `Papers.arxiv_2206_06332.quatSubspace`, `Papers.arxiv_2206_06332.quatSlice`:
  principal 3D subspaces and slices (Definitions 3 and 4).
* `Papers.arxiv_2206_06332.mem_quatMandelbrotSet_iff`:
  $q \in \mathcal{M}_{\mathbb{H}} \iff q_0 + \rho i \in \mathcal{M}$
  (`\label{theo:lienmandelbrot}`).
* `Papers.arxiv_2206_06332.mem_quatSlice_one_ij_iff`,
  `Papers.arxiv_2206_06332.mem_quatSlice_one_ik_iff`,
  `Papers.arxiv_2206_06332.mem_quatSlice_one_jk_iff`,
  `Papers.arxiv_2206_06332.quatSlice_one_ij_eq_rot_mandelbrotSet`:
  rotation characterization of the three slices containing $1$ (`\label{theo:quatslice}`).
* `Papers.arxiv_2206_06332.metasphereRadius`,
  `Papers.arxiv_2206_06332.quatSlice_ijk_subset_closedBall`,
  `Papers.arxiv_2206_06332.quatSlice_ijk_subset_closedBall_two`:
  closed-ball containment and sharp radius for $\mathcal{H}(i,j,k)$.

## Source correspondence

* `Article_Final_05.tex` (`\label{sec:quaternionic}`):
  - Definition 2: `quatQuadraticMap`, `quatMandelbrotSet`.
  - Definitions 3 and 4: `quatUnitSet`, `quatSubspace`, `quatSlice`.
  - Theorem 5 (`\label{theo:lienmandelbrot}`): `mem_quatMandelbrotSet_iff`,
    `mem_quatMandelbrotSet_iff_norm_im`.
  - Theorem 6 (`\label{theo:quatslice}`): `mem_quatSlice_one_ij_iff`,
    `mem_quatSlice_one_ik_iff`, `mem_quatSlice_one_jk_iff`,
    `quatSlice_one_ij_eq_rot_mandelbrotSet`, `quatSlice_one_ik_eq_rot_mandelbrotSet`,
    `quatSlice_one_jk_eq_rot_mandelbrotSet`.
  - Theorem 7: `metasphereRadius`, `quatSlice_ijk_subset_closedBall`,
    `quatSlice_ijk_subset_closedBall_two`, `mem_quatSlice_ijk_of_norm_eq_metasphereRadius`.
-/

public section

namespace Papers.arxiv_2206_06332

open scoped Quaternion

/-! ### 1. The Quaternionic Mandelbrot Set and Principal 3D Slices -/

/-- The quaternionic quadratic polynomial map `P_c(q) = q ^ 2 + c` on `ℍ`. -/
def quatQuadraticMap (c q : ℍ) : ℍ := q ^ 2 + c

/-- Definitional formula for `quatQuadraticMap`. -/
theorem quatQuadraticMap_def (c q : ℍ) : quatQuadraticMap c q = q ^ 2 + c := by rfl

/-- The quaternionic Mandelbrot set `ℳ_ℍ`, consisting of all `c ∈ ℍ` for which the critical orbit
`{P_c^[n] 0}_{n ∈ ℕ}` is bounded in `ℍ`. -/
def quatMandelbrotSet : Set ℍ :=
  {c : ℍ | Bornology.IsBounded (Set.range fun n : ℕ ↦ (quatQuadraticMap c)^[n] 0)}

/-- Definitional formula for `quatMandelbrotSet`. -/
theorem quatMandelbrotSet_def :
    quatMandelbrotSet =
      {c : ℍ | Bornology.IsBounded (Set.range fun n : ℕ ↦ (quatQuadraticMap c)^[n] 0)} := by
  rfl

/-- Membership characterization for `quatMandelbrotSet`. -/
@[simp]
theorem mem_quatMandelbrotSet_iff_isBounded {c : ℍ} :
    c ∈ quatMandelbrotSet ↔
      Bornology.IsBounded (Set.range fun n : ℕ ↦ (quatQuadraticMap c)^[n] 0) :=
  Iff.rfl

/-- The four canonical quaternion basis units `{1, i, j, k}`. -/
def quatUnitSet : Set ℍ := {1, qI, qJ, qK}

/-- Real 3D subspace `ℍ(u₁, u₂, u₃) = span_ℝ {u₁, u₂, u₃}` spanned by three quaternion units. -/
def quatSubspace (u₁ u₂ u₃ : ℍ) : Submodule ℝ ℍ :=
  Submodule.span ℝ ({u₁, u₂, u₃} : Set ℍ)

/-- Definitional formula for `quatSubspace`. -/
theorem quatSubspace_def (u₁ u₂ u₃ : ℍ) :
    quatSubspace u₁ u₂ u₃ = Submodule.span ℝ ({u₁, u₂, u₃} : Set ℍ) := by
  rfl

/-- A linear combination `a • u₁ + b • u₂ + c • u₃` lies in `quatSubspace u₁ u₂ u₃`. -/
theorem add_smul_mem_quatSubspace (u₁ u₂ u₃ : ℍ) (a b c : ℝ) :
    a • u₁ + b • u₂ + c • u₃ ∈ quatSubspace u₁ u₂ u₃ := by
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.smul_mem _ a (Submodule.subset_span (by simp))
  · exact Submodule.smul_mem _ b (Submodule.subset_span (by simp))
  · exact Submodule.smul_mem _ c (Submodule.subset_span (by simp))

/-- Principal 3D slice `ℋ(u₁, u₂, u₃) = ℍ(u₁, u₂, u₃) ∩ ℳ_ℍ` of the quaternionic Mandelbrot set.
-/
def quatSlice (u₁ u₂ u₃ : ℍ) : Set ℍ :=
  (quatSubspace u₁ u₂ u₃ : Set ℍ) ∩ quatMandelbrotSet

/-- Definitional formula for `quatSlice`. -/
theorem quatSlice_def (u₁ u₂ u₃ : ℍ) :
    quatSlice u₁ u₂ u₃ = (quatSubspace u₁ u₂ u₃ : Set ℍ) ∩ quatMandelbrotSet := by
  rfl

@[simp]
theorem mem_quatSlice_iff {u₁ u₂ u₃ q : ℍ} :
    q ∈ quatSlice u₁ u₂ u₃ ↔ q ∈ quatSubspace u₁ u₂ u₃ ∧ q ∈ quatMandelbrotSet :=
  Iff.rfl

/-! ### 2. Reduction to the Complex Mandelbrot Set (`\label{theo:lienmandelbrot}`) -/

private noncomputable def sliceHomOfUnitPure {p : ℍ} (hp : Quaternion.IsUnitPure p) :
    ℂ →ₐ[ℝ] ℍ where
  toFun z := (z.re : ℍ) + z.im • p
  map_one' := by simp
  map_mul' z w := by
    have hp2 : p * p = -1 := by
      rw [← sq]
      exact hp.sq_eq_neg_one
    rw [add_mul, mul_add, mul_add, ← Quaternion.coe_mul, Quaternion.coe_mul_eq_smul,
      Quaternion.mul_coe_eq_smul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul,
      hp2, smul_neg, ← Quaternion.coe_one, Quaternion.smul_coe, mul_one]
    simp only [Complex.mul_re, Complex.mul_im, Quaternion.coe_sub]
    rw [add_smul]
    abel_nf
    rw [mul_comm z.im w.re]
  map_zero' := by simp
  map_add' z w := by
    simp only [Complex.add_re, Complex.add_im, Quaternion.coe_add, add_smul]
    abel
  commutes' r := by simp

private lemma norm_sliceHomOfUnitPure {p : ℍ} (hp : Quaternion.IsUnitPure p) (z : ℂ) :
    ‖sliceHomOfUnitPure hp z‖ = ‖z‖ := by
  have hp_pure : Quaternion.IsPureRootNegOne p := Quaternion.IsUnitPure.isPureRootNegOne hp
  have hsq : ‖sliceHomOfUnitPure hp z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self]
    change ((z.re : ℍ) + z.im • p).normSq = _
    rw [hp_pure.normSq_coe_add_smul, ← Complex.normSq_add_mul_I, Complex.re_add_im,
      Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (sliceHomOfUnitPure hp z), norm_nonneg z]

private lemma iterate_quatQuadraticMap_sliceHom {p : ℍ} (hp : Quaternion.IsUnitPure p)
    (c z : ℂ) (n : ℕ) :
    (quatQuadraticMap (sliceHomOfUnitPure hp c))^[n] (sliceHomOfUnitPure hp z) =
      sliceHomOfUnitPure hp ((Complex.quadraticMap c)^[n] z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [quatQuadraticMap_def, Complex.quadraticMap_def, map_add, map_pow]

/-- Characterization of `quatMandelbrotSet` via the norm of the imaginary part
(`\label{theo:lienmandelbrot}`): `q ∈ ℳ_ℍ ↔ (q.re : ℂ) + ‖q.im‖ * I ∈ ℳ`. -/
theorem mem_quatMandelbrotSet_iff_norm_im (q : ℍ) :
    q ∈ quatMandelbrotSet ↔
      (q.re : ℂ) + (‖q.im‖ : ℂ) * Complex.I ∈ Complex.mandelbrotSet := by
  let c : ℂ := (q.re : ℂ) + (‖q.im‖ : ℂ) * Complex.I
  by_cases him : q.im = 0
  · have hq : q = (q.re : ℍ) := by
      conv_lhs => rw [← Quaternion.re_add_im q]
      rw [him, add_zero]
    have hc : c = (q.re : ℂ) := by simp [c, him]
    have hp : Quaternion.IsUnitPure qI := Quaternion.isUnitPure_iff.mpr ⟨re_qI, normSq_qI⟩
    have hq_eq : q = sliceHomOfUnitPure hp c := by
      rw [hq, hc]
      simp [sliceHomOfUnitPure]
    have horb : ∀ n : ℕ,
        ‖(quatQuadraticMap q)^[n] 0‖ = ‖(Complex.quadraticMap c)^[n] 0‖ := by
      intro n
      have h := iterate_quatQuadraticMap_sliceHom hp c 0 n
      rw [map_zero, ← hq_eq] at h
      rw [h, norm_sliceHomOfUnitPure hp]
    rw [mem_quatMandelbrotSet_iff_isBounded, Complex.mem_mandelbrotSet_iff,
      Polynomial.mem_filledJuliaSet_iff, Complex.eval_quadraticPoly_eq_quadraticMap,
      Metric.isBounded_iff_subset_closedBall 0, Metric.isBounded_iff_subset_closedBall 0]
    simp only [Set.subset_def, Set.mem_range, Metric.mem_closedBall, dist_zero_right,
      forall_exists_index, forall_apply_eq_imp_iff, horb]
    rfl
  · have hnorm_ne : ‖q.im‖ ≠ 0 := norm_ne_zero_iff.mpr him
    let p : ℍ := ‖q.im‖⁻¹ • q.im
    have hp_pure : Quaternion.IsPure p := Quaternion.IsPure.smul ‖q.im‖⁻¹ (Quaternion.isPure_im q)
    have hp_unit : Quaternion.IsUnitPure p := by
      rw [Quaternion.isUnitPure_iff]
      refine ⟨hp_pure.re_eq_zero, ?_⟩
      rw [Quaternion.normSq_smul, inv_pow, Quaternion.normSq_eq_norm_mul_self, ← sq,
        inv_mul_cancel₀ (pow_ne_zero 2 hnorm_ne)]
    have hq_eq : q = sliceHomOfUnitPure hp_unit c := by
      change q = (c.re : ℍ) + c.im • p
      have hcre : c.re = q.re := by simp [c]
      have hcim : c.im = ‖q.im‖ := by simp [c]
      rw [hcre, hcim, show ‖q.im‖ • p = q.im by
        dsimp [p]; rw [smul_smul, mul_inv_cancel₀ hnorm_ne, one_smul], Quaternion.re_add_im]
    have horb : ∀ n : ℕ,
        ‖(quatQuadraticMap q)^[n] 0‖ = ‖(Complex.quadraticMap c)^[n] 0‖ := by
      intro n
      have h := iterate_quatQuadraticMap_sliceHom hp_unit c 0 n
      rw [map_zero, ← hq_eq] at h
      rw [h, norm_sliceHomOfUnitPure hp_unit]
    rw [mem_quatMandelbrotSet_iff_isBounded, Complex.mem_mandelbrotSet_iff,
      Polynomial.mem_filledJuliaSet_iff, Complex.eval_quadraticPoly_eq_quadraticMap,
      Metric.isBounded_iff_subset_closedBall 0, Metric.isBounded_iff_subset_closedBall 0]
    simp only [Set.subset_def, Set.mem_range, Metric.mem_closedBall, dist_zero_right,
      forall_exists_index, forall_apply_eq_imp_iff, horb]
    rfl

/-- Theorem 5 (`\label{theo:lienmandelbrot}`): for `q = q₀ + q₁ i + q₂ j + q₃ k` with
`ρ = √(q₁^2 + q₂^2 + q₃^2)`, we have `q ∈ ℳ_ℍ ↔ q₀ + ρ i ∈ ℳ`. -/
theorem mem_quatMandelbrotSet_iff (q : ℍ) :
    q ∈ quatMandelbrotSet ↔
      (q.re : ℂ) + (Real.sqrt (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) : ℂ) * Complex.I ∈
        Complex.mandelbrotSet := by
  have hnorm : ‖q.im‖ = Real.sqrt (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) := by
    simpa using norm_eq_sqrt_of_isPure (Quaternion.isPure_im q)
  rw [mem_quatMandelbrotSet_iff_norm_im, hnorm]

/-! ### 3. The 3D Slices `ℋ(1,i,j)`, `ℋ(1,i,k)`, `ℋ(1,j,k)` (`\label{theo:quatslice}`) -/

private lemma slice_one_imag_aux (q₀ q₁ q₂ : ℝ) {u₁ u₂ : ℍ}
    (hu₁_re : u₁.re = 0) (hu₂_re : u₂.re = 0)
    (hu₁_norm : u₁.normSq = 1) (hu₂_norm : u₂.normSq = 1)
    (h_orth : (u₁ * star u₂).re = 0) :
    let q : ℍ := (q₀ : ℍ) + q₁ • u₁ + q₂ • u₂
    q ∈ quatMandelbrotSet ↔
      (q₀ : ℂ) + (Real.sqrt (q₁ ^ 2 + q₂ ^ 2) : ℂ) * Complex.I ∈ Complex.mandelbrotSet := by
  intro q
  have hre : q.re = q₀ := by simp [q, hu₁_re, hu₂_re]
  have him : q.im = q₁ • u₁ + q₂ • u₂ := by
    ext
    · simp [q, hu₁_re, hu₂_re]
    · simp [q]
    · simp [q]
    · simp [q]
  have him_normSq : q.im.normSq = q₁ ^ 2 + q₂ ^ 2 := by
    rw [him, Quaternion.normSq_add, Quaternion.normSq_smul, Quaternion.normSq_smul, hu₁_norm,
      hu₂_norm, mul_one, mul_one]
    have hre_smul : (q₁ • u₁ * star (q₂ • u₂)).re = 0 := by
      rw [Quaternion.star_smul, smul_mul_assoc, mul_smul_comm,
        Quaternion.re_smul, Quaternion.re_smul, h_orth, smul_zero, smul_zero]
    rw [hre_smul, mul_zero, add_zero]
  have him_norm : ‖q.im‖ = Real.sqrt (q₁ ^ 2 + q₂ ^ 2) := by
    rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, him_normSq]
  rw [mem_quatMandelbrotSet_iff_norm_im, hre, him_norm]

/-- Characterization of the 3D slice `ℋ(1, i, j)`:
`q₀ + q₁ i + q₂ j ∈ ℋ(1, i, j) ↔ q₀ + √(q₁^2 + q₂^2) i ∈ ℳ`. -/
theorem mem_quatSlice_one_ij_iff (q₀ q₁ q₂ : ℝ) :
    (q₀ : ℍ) + q₁ • qI + q₂ • qJ ∈ quatSlice 1 qI qJ ↔
      (q₀ : ℂ) + (Real.sqrt (q₁ ^ 2 + q₂ ^ 2) : ℂ) * Complex.I ∈ Complex.mandelbrotSet := by
  rw [mem_quatSlice_iff, and_iff_right]
  · exact slice_one_imag_aux q₀ q₁ q₂ re_qI re_qJ normSq_qI normSq_qJ (by simp [qI_def, qJ_def])
  · have h := add_smul_mem_quatSubspace 1 qI qJ q₀ q₁ q₂
    rwa [← Quaternion.coe_one, Quaternion.smul_coe, mul_one] at h

/-- Characterization of the 3D slice `ℋ(1, i, k)`:
`q₀ + q₁ i + q₂ k ∈ ℋ(1, i, k) ↔ q₀ + √(q₁^2 + q₂^2) i ∈ ℳ`. -/
theorem mem_quatSlice_one_ik_iff (q₀ q₁ q₂ : ℝ) :
    (q₀ : ℍ) + q₁ • qI + q₂ • qK ∈ quatSlice 1 qI qK ↔
      (q₀ : ℂ) + (Real.sqrt (q₁ ^ 2 + q₂ ^ 2) : ℂ) * Complex.I ∈ Complex.mandelbrotSet := by
  rw [mem_quatSlice_iff, and_iff_right]
  · exact slice_one_imag_aux q₀ q₁ q₂ re_qI re_qK normSq_qI normSq_qK (by simp [qI_def, qK_def])
  · have h := add_smul_mem_quatSubspace 1 qI qK q₀ q₁ q₂
    rwa [← Quaternion.coe_one, Quaternion.smul_coe, mul_one] at h

/-- Characterization of the 3D slice `ℋ(1, j, k)`:
`q₀ + q₁ j + q₂ k ∈ ℋ(1, j, k) ↔ q₀ + √(q₁^2 + q₂^2) i ∈ ℳ`. -/
theorem mem_quatSlice_one_jk_iff (q₀ q₁ q₂ : ℝ) :
    (q₀ : ℍ) + q₁ • qJ + q₂ • qK ∈ quatSlice 1 qJ qK ↔
      (q₀ : ℂ) + (Real.sqrt (q₁ ^ 2 + q₂ ^ 2) : ℂ) * Complex.I ∈ Complex.mandelbrotSet := by
  rw [mem_quatSlice_iff, and_iff_right]
  · exact slice_one_imag_aux q₀ q₁ q₂ re_qJ re_qK normSq_qJ normSq_qK (by simp [qJ_def, qK_def])
  · have h := add_smul_mem_quatSubspace 1 qJ qK q₀ q₁ q₂
    rwa [← Quaternion.coe_one, Quaternion.smul_coe, mul_one] at h

private lemma mem_quatSlice_one_rot_iff {u₁ u₂ : ℍ}
    (hu₁_mem : u₁ ∈ quatSubspace 1 u₁ u₂) (hu₂_mem : u₂ ∈ quatSubspace 1 u₁ u₂)
    (h1_mem : (1 : ℍ) ∈ quatSubspace 1 u₁ u₂)
    (hu₁_re : u₁.re = 0) (hu₂_re : u₂.re = 0)
    (hu₁_norm : u₁.normSq = 1) (hu₂_norm : u₂.normSq = 1)
    (h_orth : (u₁ * star u₂).re = 0)
    (h_lin : ∀ q ∈ quatSubspace 1 u₁ u₂,
      ∃ q₀ q₁ q₂ : ℝ, q = (q₀ : ℍ) + q₁ • u₁ + q₂ • u₂)
    (q : ℍ) :
    q ∈ quatSlice 1 u₁ u₂ ↔
      ∃ z ∈ Complex.mandelbrotSet, ∃ α : ℝ,
        q = (z.re : ℍ) + (z.im * Real.cos α) • u₁ + (z.im * Real.sin α) • u₂ := by
  constructor
  · rintro ⟨hq_sub, hq_m⟩
    obtain ⟨q₀, q₁, q₂, rfl⟩ := h_lin q hq_sub
    have hcm : (q₀ : ℂ) + (Real.sqrt (q₁ ^ 2 + q₂ ^ 2) : ℂ) * Complex.I ∈
        Complex.mandelbrotSet :=
      (slice_one_imag_aux q₀ q₁ q₂ hu₁_re hu₂_re hu₁_norm hu₂_norm h_orth).mp hq_m
    refine ⟨(q₀ : ℂ) + (Real.sqrt (q₁ ^ 2 + q₂ ^ 2) : ℂ) * Complex.I, hcm,
      Real.arctan2 q₂ q₁, ?_⟩
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      mul_one, zero_add]
    rw [Real.norm_mul_cos_arctan2, Real.norm_mul_sin_arctan2]
  · rintro ⟨z, hz, α, rfl⟩
    have h1 : (z.re : ℍ) = z.re • (1 : ℍ) := by
      rw [← Quaternion.coe_one, Quaternion.smul_coe, mul_one]
    have hq_sub : (z.re : ℍ) + (z.im * Real.cos α) • u₁ + (z.im * Real.sin α) • u₂ ∈
        quatSubspace 1 u₁ u₂ := by
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · rw [h1]
        exact Submodule.smul_mem _ z.re h1_mem
      · exact Submodule.smul_mem _ _ hu₁_mem
      · exact Submodule.smul_mem _ _ hu₂_mem
    refine ⟨hq_sub, (slice_one_imag_aux z.re (z.im * Real.cos α) (z.im * Real.sin α)
      hu₁_re hu₂_re hu₁_norm hu₂_norm h_orth).mpr ?_⟩
    have hsq : (z.im * Real.cos α) ^ 2 + (z.im * Real.sin α) ^ 2 = z.im ^ 2 := by
      calc (z.im * Real.cos α) ^ 2 + (z.im * Real.sin α) ^ 2
          = z.im ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
        _ = z.im ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [hsq, Real.sqrt_sq_eq_abs]
    rcases le_total 0 z.im with him | him
    · rw [abs_of_nonneg him]
      simpa [Complex.re_add_im] using hz
    · rw [abs_of_nonpos him]
      have hconj := Complex.conj_mem_mandelbrotSet_iff.mpr hz
      have hcz : starRingEnd ℂ z = (z.re : ℂ) + ((-z.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rwa [hcz] at hconj

private lemma mem_quatSubspace_one_ij_exists (q : ℍ) (hq : q ∈ quatSubspace 1 qI qJ) :
    ∃ q₀ q₁ q₂ : ℝ, q = (q₀ : ℍ) + q₁ • qI + q₂ • qJ := by
  have hk0 : ∀ x ∈ ({1, qI, qJ} : Set ℍ), x.imK = 0 := by
    rintro x (rfl | rfl | rfl) <;> simp
  have hk : q.imK = 0 := by
    induction hq using Submodule.span_induction with
    | mem x hx => exact hk0 x hx
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul r x _ hx => simp [hx]
  refine ⟨q.re, q.imI, q.imJ, ?_⟩
  ext <;> simp [hk]

private lemma mem_quatSubspace_one_ik_exists (q : ℍ) (hq : q ∈ quatSubspace 1 qI qK) :
    ∃ q₀ q₁ q₂ : ℝ, q = (q₀ : ℍ) + q₁ • qI + q₂ • qK := by
  have hj0 : ∀ x ∈ ({1, qI, qK} : Set ℍ), x.imJ = 0 := by
    rintro x (rfl | rfl | rfl) <;> simp
  have hj : q.imJ = 0 := by
    induction hq using Submodule.span_induction with
    | mem x hx => exact hj0 x hx
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul r x _ hx => simp [hx]
  refine ⟨q.re, q.imI, q.imK, ?_⟩
  ext <;> simp [hj]

private lemma mem_quatSubspace_one_jk_exists (q : ℍ) (hq : q ∈ quatSubspace 1 qJ qK) :
    ∃ q₀ q₁ q₂ : ℝ, q = (q₀ : ℍ) + q₁ • qJ + q₂ • qK := by
  have hi0 : ∀ x ∈ ({1, qJ, qK} : Set ℍ), x.imI = 0 := by
    rintro x (rfl | rfl | rfl) <;> simp
  have hi : q.imI = 0 := by
    induction hq using Submodule.span_induction with
    | mem x hx => exact hi0 x hx
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul r x _ hx => simp [hx]
  refine ⟨q.re, q.imJ, q.imK, ?_⟩
  ext <;> simp [hi]

/-- Theorem 6 (`\label{theo:quatslice}`), slice `ℋ(1, i, j)`: `ℋ(1, i, j)` is the surface of
revolution of the classical Mandelbrot set `ℳ` around the real axis. -/
theorem quatSlice_one_ij_eq_rot_mandelbrotSet (q : ℍ) :
    q ∈ quatSlice 1 qI qJ ↔
      ∃ z ∈ Complex.mandelbrotSet, ∃ α : ℝ,
        q = (z.re : ℍ) + (z.im * Real.cos α) • qI + (z.im * Real.sin α) • qJ :=
  mem_quatSlice_one_rot_iff
    (Submodule.subset_span (by simp))
    (Submodule.subset_span (by simp))
    (Submodule.subset_span (by simp))
    re_qI re_qJ normSq_qI normSq_qJ (by simp [qI_def, qJ_def])
    mem_quatSubspace_one_ij_exists q

/-- Theorem 6 (`\label{theo:quatslice}`), slice `ℋ(1, i, k)`: `ℋ(1, i, k)` is the surface of
revolution of the classical Mandelbrot set `ℳ` around the real axis. -/
theorem quatSlice_one_ik_eq_rot_mandelbrotSet (q : ℍ) :
    q ∈ quatSlice 1 qI qK ↔
      ∃ z ∈ Complex.mandelbrotSet, ∃ α : ℝ,
        q = (z.re : ℍ) + (z.im * Real.cos α) • qI + (z.im * Real.sin α) • qK :=
  mem_quatSlice_one_rot_iff
    (Submodule.subset_span (by simp))
    (Submodule.subset_span (by simp))
    (Submodule.subset_span (by simp))
    re_qI re_qK normSq_qI normSq_qK (by simp [qI_def, qK_def])
    mem_quatSubspace_one_ik_exists q

/-- Theorem 6 (`\label{theo:quatslice}`), slice `ℋ(1, j, k)`: `ℋ(1, j, k)` is the surface of
revolution of the classical Mandelbrot set `ℳ` around the real axis. -/
theorem quatSlice_one_jk_eq_rot_mandelbrotSet (q : ℍ) :
    q ∈ quatSlice 1 qJ qK ↔
      ∃ z ∈ Complex.mandelbrotSet, ∃ α : ℝ,
        q = (z.re : ℍ) + (z.im * Real.cos α) • qJ + (z.im * Real.sin α) • qK :=
  mem_quatSlice_one_rot_iff
    (Submodule.subset_span (by simp))
    (Submodule.subset_span (by simp))
    (Submodule.subset_span (by simp))
    re_qJ re_qK normSq_qJ normSq_qK (by simp [qJ_def, qK_def])
    mem_quatSubspace_one_jk_exists q

/-! ### 4. The Metasphere `ℋ(i,j,k)` and Closed-Ball Containment -/

private lemma mem_quatSubspace_ijk_iff (q : ℍ) :
    q ∈ quatSubspace qI qJ qK ↔ Quaternion.IsPure q := by
  constructor
  · intro hq
    have h0 : ∀ x ∈ ({qI, qJ, qK} : Set ℍ), x.re = 0 := by
      rintro x (rfl | rfl | rfl) <;> simp
    rw [Quaternion.isPure_iff]
    induction hq using Submodule.span_induction with
    | mem x hx => exact h0 x hx
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul r x _ hx => simp [hx]
  · intro hq
    have hdecomp : q = q.imI • qI + q.imJ • qJ + q.imK • qK := by
      ext <;> simp [hq.re_eq_zero]
    rw [hdecomp]
    exact add_smul_mem_quatSubspace qI qJ qK q.imI q.imJ q.imK

/-- Characterization of the Metasphere `ℋ(i, j, k)`: a quaternion `q` lies in `ℋ(i, j, k)` iff
`q` is pure and `‖q‖ * I ∈ ℳ`. -/
theorem mem_quatSlice_ijk_iff (q : ℍ) :
    q ∈ quatSlice qI qJ qK ↔
      Quaternion.IsPure q ∧ (‖q‖ : ℂ) * Complex.I ∈ Complex.mandelbrotSet := by
  rw [mem_quatSlice_iff, mem_quatSubspace_ijk_iff]
  refine and_congr_right fun hq ↦ ?_
  have him : q.im = q := hq.eq_im.symm
  rw [mem_quatMandelbrotSet_iff_norm_im, hq.re_eq_zero, Complex.ofReal_zero, zero_add, him]

/-- Sharp outer radius `R = max {x ≥ 0 | x i ∈ ℳ}` of the Metasphere `ℋ(i, j, k)`. -/
noncomputable def metasphereRadius : ℝ :=
  sSup {x : ℝ | 0 ≤ x ∧ (x : ℂ) * Complex.I ∈ Complex.mandelbrotSet}

private lemma isCompact_metasphereAxisSet :
    IsCompact {x : ℝ | 0 ≤ x ∧ (x : ℂ) * Complex.I ∈ Complex.mandelbrotSet} := by
  have hclosed : IsClosed {x : ℝ | 0 ≤ x ∧ (x : ℂ) * Complex.I ∈ Complex.mandelbrotSet} :=
    IsClosed.inter isClosed_Ici
      (Complex.isClosed_mandelbrotSet.preimage (Complex.continuous_ofReal.mul continuous_const))
  have hsub : {x : ℝ | 0 ≤ x ∧ (x : ℂ) * Complex.I ∈ Complex.mandelbrotSet} ⊆ Set.Icc 0 2 := by
    intro x ⟨hx0, hxm⟩
    have hnorm := Complex.norm_le_two_of_mem_mandelbrotSet hxm
    simp only [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0, Complex.norm_I,
      mul_one] at hnorm
    exact ⟨hx0, hnorm⟩
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

private lemma metasphereAxisSet_nonempty :
    ({x : ℝ | 0 ≤ x ∧ (x : ℂ) * Complex.I ∈ Complex.mandelbrotSet}).Nonempty :=
  ⟨0, le_rfl, by simpa using Complex.zero_mem_mandelbrotSet⟩

/-- The sharp Metasphere radius `metasphereRadius` is attained in `ℳ ∩ i ℝ` and satisfies
`1 ≤ metasphereRadius ≤ 2`. -/
theorem metasphereRadius_mem_and_bounds :
    (metasphereRadius : ℂ) * Complex.I ∈ Complex.mandelbrotSet ∧
      1 ≤ metasphereRadius ∧ metasphereRadius ≤ 2 := by
  have hmem := isCompact_metasphereAxisSet.sSup_mem metasphereAxisSet_nonempty
  have hbdd : BddAbove {x : ℝ | 0 ≤ x ∧ (x : ℂ) * Complex.I ∈ Complex.mandelbrotSet} :=
    isCompact_metasphereAxisSet.bddAbove
  have h1_mem : (1 : ℝ) ∈ {x : ℝ | 0 ≤ x ∧ (x : ℂ) * Complex.I ∈ Complex.mandelbrotSet} :=
    ⟨zero_le_one, by simpa using Complex.I_mem_mandelbrotSet⟩
  have h1_le : 1 ≤ metasphereRadius := le_csSup hbdd h1_mem
  have hnorm : ‖(metasphereRadius : ℂ) * Complex.I‖ ≤ 2 :=
    Complex.norm_le_two_of_mem_mandelbrotSet hmem.2
  simp only [Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one] at hnorm
  rw [Real.norm_of_nonneg (show 0 ≤ metasphereRadius from hmem.1)] at hnorm
  exact ⟨hmem.2, h1_le, hnorm⟩

/-- Theorem 7 (`\label{sec:quaternionic}`): the 3D slice `ℋ(i, j, k)` is contained in the closed
ball `closedBall 0 metasphereRadius` of radius `metasphereRadius ∈ [1, 2]`. -/
theorem quatSlice_ijk_subset_closedBall :
    quatSlice qI qJ qK ⊆ Metric.closedBall (0 : ℍ) metasphereRadius := by
  intro q hq
  rw [mem_quatSlice_ijk_iff] at hq
  have hbdd : BddAbove {x : ℝ | 0 ≤ x ∧ (x : ℂ) * Complex.I ∈ Complex.mandelbrotSet} :=
    isCompact_metasphereAxisSet.bddAbove
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_csSup hbdd ⟨norm_nonneg q, hq.2⟩

/-- Theorem 7 (explicit radius `2` bound): the 3D slice `ℋ(i, j, k)` is contained in the closed
ball `closedBall 0 2`. -/
theorem quatSlice_ijk_subset_closedBall_two :
    quatSlice qI qJ qK ⊆ Metric.closedBall (0 : ℍ) 2 :=
  quatSlice_ijk_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall metasphereRadius_mem_and_bounds.2.2)

/-- Sharpness of `metasphereRadius`: every pure quaternion on the sphere `‖q‖ = metasphereRadius`
belongs to `ℋ(i, j, k)`. -/
theorem mem_quatSlice_ijk_of_norm_eq_metasphereRadius {q : ℍ} (hq : Quaternion.IsPure q)
    (hnorm : ‖q‖ = metasphereRadius) :
    q ∈ quatSlice qI qJ qK := by
  rw [mem_quatSlice_ijk_iff]
  exact ⟨hq, hnorm ▸ metasphereRadius_mem_and_bounds.1⟩

end Papers.arxiv_2206_06332
