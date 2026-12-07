module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Boily, Dominic Rochon, "On the
   Algebraic Foundation of the Mandelbulb", arXiv:2206.06332 (v3),
   https://arxiv.org/abs/2206.06332, DOI: https://doi.org/10.1142/S0218348X23500627. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.AxisAngle
public import PaperLib.Algebra.Quaternion.PureLie
public import PaperLib.Algebra.Quaternion.SpatialRotation
public import PaperLib.Geometry.Euclidean.AnnularSector

/-!
# Quaternions, Polar Representation, Rotations, and Spherical Coordinates

Section 1 of Boily and Rochon, *On the Algebraic Foundation of the Mandelbulb*
(`arXiv:2206.06332v3`), formalized on the canonical quaternion algebra `ℍ = Quaternion ℝ`, the
pure-quaternion submodule `LinearMap.ker (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1))`,
`Quaternion.rotateVec` / `Quaternion.axisAngleQuat`, and `Real.arctan2`.

## Main declarations

* `Papers.arxiv_2206_06332.PureQuat`: canonical pure quaternion subspace
  $\mathrm{Im}\,\mathbb{H}$.
* `Papers.arxiv_2206_06332.qI`, `qJ`, `qK`, `pureI`, `pureJ`, `pureK`: quaternion imaginary units.
* `Papers.arxiv_2206_06332.pow_polar`, `pow_of_polar`, `existsUnique_polarAngle`:
  quaternionic De Moivre formula and polar representation (`\label{theo:demoivre}`).
* `Papers.arxiv_2206_06332.conj_axisAngle_eq_rotateVec`, `conj_axisAngle_eq_rodrigues`:
  conjugation rotation theorem (`\label{theo:rotation}`).
* `Papers.arxiv_2206_06332.arctan2Nonneg`, `sphericalRho`, `sphericalTheta`, `sphericalPhi`,
  `fromSpherical`, `fromSpherical_toSpherical`, `eq_toSpherical_of_fromSpherical`:
  unique spherical coordinate system
  $(\rho, \theta, \phi) \in [0,\infty) \times [0,2\pi) \times [0,\pi]$ on pure quaternions.

## Source correspondence

* `Article_Final_05.tex` (`\label{sec:preliminaries}`):
  - Section 1.1 (`\label{theo:demoivre}`): `pow_polar`, `pow_of_polar`, `existsUnique_polarAngle`.
  - Section 1.1 (`\label{theo:rotation}`): `conj_axisAngle_eq_rotateVec`,
    `conj_axisAngle_eq_rodrigues`.
  - Section 1.2 (Spherical coordinates): `arctan2Nonneg`, `sphericalRho`, `sphericalTheta`,
    `sphericalPhi`, `fromSpherical`, `norm_fromSpherical`, `fromSpherical_toSpherical`,
    `eq_toSpherical_of_fromSpherical`.
-/

public section

namespace Papers.arxiv_2206_06332

open scoped Matrix Quaternion RealInnerProductSpace

/-! ### 1. Pure Quaternions and Basis Units -/

/-- The canonical subspace $\mathrm{Im}\,\mathbb{H}$ of pure real quaternions (`q.re = 0`), defined
as `LinearMap.ker (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1))`. -/
abbrev PureQuat : Type :=
  LinearMap.ker (QuaternionAlgebra.reₗ (-1 : ℝ) (0 : ℝ) (-1 : ℝ))

/-- The imaginary quaternion unit $i = \langle 0, 1, 0, 0 \rangle \in \mathbb{H}$. -/
def qI : ℍ := ⟨0, 1, 0, 0⟩

/-- The imaginary quaternion unit $j = \langle 0, 0, 1, 0 \rangle \in \mathbb{H}$. -/
def qJ : ℍ := ⟨0, 0, 1, 0⟩

/-- The imaginary quaternion unit $k = \langle 0, 0, 0, 1 \rangle \in \mathbb{H}$. -/
def qK : ℍ := ⟨0, 0, 0, 1⟩

/-- Definitional formula for `qI`. -/
theorem qI_def : qI = ⟨0, 1, 0, 0⟩ := by rfl
/-- Definitional formula for `qJ`. -/
theorem qJ_def : qJ = ⟨0, 0, 1, 0⟩ := by rfl
/-- Definitional formula for `qK`. -/
theorem qK_def : qK = ⟨0, 0, 0, 1⟩ := by rfl

@[simp] theorem re_qI : qI.re = 0 := by rfl
@[simp] theorem imI_qI : qI.imI = 1 := by rfl
@[simp] theorem imJ_qI : qI.imJ = 0 := by rfl
@[simp] theorem imK_qI : qI.imK = 0 := by rfl

@[simp] theorem re_qJ : qJ.re = 0 := by rfl
@[simp] theorem imI_qJ : qJ.imI = 0 := by rfl
@[simp] theorem imJ_qJ : qJ.imJ = 1 := by rfl
@[simp] theorem imK_qJ : qJ.imK = 0 := by rfl

@[simp] theorem re_qK : qK.re = 0 := by rfl
@[simp] theorem imI_qK : qK.imI = 0 := by rfl
@[simp] theorem imJ_qK : qK.imJ = 0 := by rfl
@[simp] theorem imK_qK : qK.imK = 1 := by rfl

@[simp] theorem qI_mul_qI : qI * qI = -1 := by ext <;> simp
@[simp] theorem qJ_mul_qJ : qJ * qJ = -1 := by ext <;> simp
@[simp] theorem qK_mul_qK : qK * qK = -1 := by ext <;> simp
@[simp] theorem qI_sq : qI ^ 2 = -1 := by rw [sq]; exact qI_mul_qI
@[simp] theorem qJ_sq : qJ ^ 2 = -1 := by rw [sq]; exact qJ_mul_qJ
@[simp] theorem qK_sq : qK ^ 2 = -1 := by rw [sq]; exact qK_mul_qK
@[simp] theorem qI_mul_qJ : qI * qJ = qK := by ext <;> simp
@[simp] theorem qJ_mul_qI : qJ * qI = -qK := by ext <;> simp
@[simp] theorem qJ_mul_qK : qJ * qK = qI := by ext <;> simp
@[simp] theorem qK_mul_qJ : qK * qJ = -qI := by ext <;> simp
@[simp] theorem qK_mul_qI : qK * qI = qJ := by ext <;> simp
@[simp] theorem qI_mul_qK : qI * qK = -qJ := by ext <;> simp

@[simp] theorem normSq_qI : qI.normSq = 1 := by simp [Quaternion.normSq_def']
@[simp] theorem normSq_qJ : qJ.normSq = 1 := by simp [Quaternion.normSq_def']
@[simp] theorem normSq_qK : qK.normSq = 1 := by simp [Quaternion.normSq_def']

@[simp] theorem norm_qI : ‖qI‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, normSq_qI, Real.sqrt_one]

@[simp] theorem norm_qJ : ‖qJ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, normSq_qJ, Real.sqrt_one]

@[simp] theorem norm_qK : ‖qK‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, normSq_qK, Real.sqrt_one]

/-- Every element of `PureQuat` is a pure quaternion (`Quaternion.IsPure`). -/
theorem isPure_coe (q : PureQuat) : Quaternion.IsPure (q : ℍ) := Quaternion.isPure_iff.mpr q.2

/-- Extensionality for `PureQuat` via its three imaginary coordinates. -/
@[ext]
theorem PureQuat.ext {p q : PureQuat} (hi : (p : ℍ).imI = (q : ℍ).imI)
    (hj : (p : ℍ).imJ = (q : ℍ).imJ) (hk : (p : ℍ).imK = (q : ℍ).imK) : p = q := by
  ext1
  ext
  · exact (isPure_coe p).re_eq_zero.trans (isPure_coe q).re_eq_zero.symm
  · exact hi
  · exact hj
  · exact hk

/-- Construct a pure quaternion `a i + b j + c k` in `PureQuat`. -/
def pureMk (a b c : ℝ) : PureQuat := ⟨⟨0, a, b, c⟩, by rfl⟩

/-- Definitional formula for `pureMk`. -/
theorem pureMk_def (a b c : ℝ) : pureMk a b c = ⟨⟨0, a, b, c⟩, by rfl⟩ := by rfl

@[simp] theorem coe_pureMk (a b c : ℝ) : ((pureMk a b c : PureQuat) : ℍ) = ⟨0, a, b, c⟩ := by
  rfl
theorem imI_pureMk (a b c : ℝ) : ((pureMk a b c : PureQuat) : ℍ).imI = a := by rfl
theorem imJ_pureMk (a b c : ℝ) : ((pureMk a b c : PureQuat) : ℍ).imJ = b := by rfl
theorem imK_pureMk (a b c : ℝ) : ((pureMk a b c : PureQuat) : ℍ).imK = c := by rfl

/-- The imaginary basis element $i$ as a `PureQuat`. -/
def pureI : PureQuat := pureMk 1 0 0

/-- The imaginary basis element $j$ as a `PureQuat`. -/
def pureJ : PureQuat := pureMk 0 1 0

/-- The imaginary basis element $k$ as a `PureQuat`. -/
def pureK : PureQuat := pureMk 0 0 1

@[simp] theorem coe_pureI : (pureI : ℍ) = qI := by rfl
@[simp] theorem coe_pureJ : (pureJ : ℍ) = qJ := by rfl
@[simp] theorem coe_pureK : (pureK : ℍ) = qK := by rfl

/-- Any pure quaternion equals `(q : ℍ).imI • pureI + (q : ℍ).imJ • pureJ + (q : ℍ).imK • pureK`.
-/
theorem eq_smul_pureI_add_smul_pureJ_add_smul_pureK (q : PureQuat) :
    q = (q : ℍ).imI • pureI + (q : ℍ).imJ • pureJ + (q : ℍ).imK • pureK := by
  ext <;> simp

/-- Norm of a pure quaternion equals the Euclidean norm of its three imaginary coordinates. -/
theorem norm_pureQuat_eq_sqrt (q : PureQuat) :
    ‖q‖ = Real.sqrt ((q : ℍ).imI ^ 2 + (q : ℍ).imJ ^ 2 + (q : ℍ).imK ^ 2) := by
  have hcoe : ‖q‖ = ‖(q : ℍ)‖ := rfl
  rw [hcoe, norm_eq_sqrt_real_inner, Quaternion.inner_self,
    Quaternion.IsPure.normSq_eq_imI_sq_add_imJ_sq_add_imK_sq (isPure_coe q)]

/-- Norm squared of a pure quaternion equals the sum of squares of its imaginary coordinates. -/
theorem norm_pureQuat_sq (q : PureQuat) :
    ‖q‖ ^ 2 = (q : ℍ).imI ^ 2 + (q : ℍ).imJ ^ 2 + (q : ℍ).imK ^ 2 := by
  rw [norm_pureQuat_eq_sqrt, Real.sq_sqrt (by positivity)]

/-- Any pure quaternion `q : ℍ` satisfies `‖q‖ = Real.sqrt (q.imI^2 + q.imJ^2 + q.imK^2)`. -/
theorem norm_eq_sqrt_of_isPure {q : ℍ} (hq : Quaternion.IsPure q) :
    ‖q‖ = Real.sqrt (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self,
    hq.normSq_eq_imI_sq_add_imJ_sq_add_imK_sq]

/-- For any quaternion `q : ℍ`, `‖q‖ ^ 2 = q.re ^ 2 + ‖q.im‖ ^ 2`. -/
theorem norm_sq_eq_re_sq_add_norm_im_sq (q : ℍ) :
    ‖q‖ ^ 2 = q.re ^ 2 + ‖q.im‖ ^ 2 := by
  have h1 : ‖q‖ ^ 2 = q.normSq := by rw [sq, ← Quaternion.normSq_eq_norm_mul_self]
  have h2 : ‖q.im‖ ^ 2 = q.im.normSq := by rw [sq, ← Quaternion.normSq_eq_norm_mul_self]
  rw [h1, h2, Quaternion.normSq_def',
    (Quaternion.isPure_im q).normSq_eq_imI_sq_add_imJ_sq_add_imK_sq]
  simp only [Quaternion.imI_im, Quaternion.imJ_im, Quaternion.imK_im]
  ring

/-- The imaginary part `q.im` has norm `Real.sqrt (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2)`. -/
private lemma norm_im_eq_sqrt (q : ℍ) :
    ‖q.im‖ = Real.sqrt (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) := by
  simpa using norm_eq_sqrt_of_isPure (Quaternion.isPure_im q)

/-- Every unit pure quaternion has norm `1`. -/
private lemma norm_unitPure_eq_one {p : ℍ} (hp : Quaternion.IsUnitPure p) : ‖p‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, hp.normSq_eq_one, Real.sqrt_one]

/-! ### 2. Polar Representation, De Moivre Formula, and Quaternionic Rotation -/

private lemma polar_trig_mul {p : ℍ} (hp : Quaternion.IsUnitPure p) (α β : ℝ) :
    ((Real.cos α : ℍ) + Real.sin α • p) * ((Real.cos β : ℍ) + Real.sin β • p) =
      (Real.cos (α + β) : ℍ) + Real.sin (α + β) • p := by
  have hp2 : p * p = -1 := by
    rw [← sq]
    exact hp.sq_eq_neg_one
  have h1 :
      ((Real.cos α : ℍ) + Real.sin α • p) * ((Real.cos β : ℍ) + Real.sin β • p) =
        ((Real.cos α * Real.cos β : ℝ) : ℍ) +
          ((Real.cos α * Real.sin β + Real.sin α * Real.cos β) • p) +
          (Real.sin α * Real.sin β) • (p * p) := by
    rw [add_mul, mul_add, mul_add, ← Quaternion.coe_mul, Quaternion.coe_mul_eq_smul,
      Quaternion.mul_coe_eq_smul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul]
    module
  rw [h1, hp2, smul_neg, ← Quaternion.coe_one, Quaternion.smul_coe, mul_one,
    Real.cos_add, Real.sin_add, Quaternion.coe_sub]
  abel_nf

/-- Quaternionic De Moivre formula (`\label{theo:demoivre}`): for any scalar $r \in \mathbb{R}$,
angle $\phi \in \mathbb{R}$, unit pure quaternion $\mathbf{p}$, and $n \in \mathbb{N}$,
$(r (\cos\phi + \mathbf{p}\sin\phi))^n = r^n (\cos(n\phi) + \mathbf{p}\sin(n\phi))$. -/
theorem pow_polar (r φ : ℝ) {p : ℍ} (hp : Quaternion.IsUnitPure p) (n : ℕ) :
    (r • ((Real.cos φ : ℍ) + Real.sin φ • p)) ^ n =
      r ^ n • ((Real.cos (n * φ) : ℍ) + Real.sin (n * φ) • p) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, smul_mul_smul_comm, polar_trig_mul hp]
    push_cast
    rw [add_mul, one_mul]

/-- Quaternionic De Moivre formula (`\label{theo:demoivre}`) stated directly for a quaternion $q$
written in polar form $q = \|q\| (\cos\phi + \mathbf{p}\sin\phi)$. -/
theorem pow_of_polar {q p : ℍ} {φ : ℝ} (hp : Quaternion.IsUnitPure p)
    (hq : q = ‖q‖ • ((Real.cos φ : ℍ) + Real.sin φ • p)) (n : ℕ) :
    q ^ n = ‖q‖ ^ n • ((Real.cos (n * φ) : ℍ) + Real.sin (n * φ) • p) := by
  conv_lhs => rw [hq]
  exact pow_polar ‖q‖ φ hp n

/-- Polar representation of any quaternion $q \in \mathbb{H}$ with nonzero vector part:
there exists a unique angle $\phi \in [0, \pi]$ such that
$q = \|q\| (\cos\phi + \mathbf{p}\sin\phi)$ with unit pure vector
$\mathbf{p} = \frac{q.\mathrm{im}}{\|q.\mathrm{im}\|}$. -/
theorem existsUnique_polarAngle {q : ℍ} (hq : q.im ≠ 0) :
    ∃! φ : ℝ, φ ∈ Set.Icc 0 Real.pi ∧
      q = ‖q‖ • ((Real.cos φ : ℍ) + Real.sin φ • (‖q.im‖⁻¹ • q.im)) := by
  have him_norm_pos : 0 < ‖q.im‖ := norm_pos_iff.mpr hq
  have hnorm_sq : ‖q‖ ^ 2 = q.re ^ 2 + ‖q.im‖ ^ 2 := norm_sq_eq_re_sq_add_norm_im_sq q
  have hq_pos : 0 < ‖q‖ := by nlinarith [norm_nonneg q]
  have hre_le : |q.re| ≤ ‖q‖ := by
    have hsq : q.re ^ 2 ≤ ‖q‖ ^ 2 := by linarith [sq_nonneg ‖q.im‖]
    nlinarith [sq_abs q.re, abs_nonneg q.re, norm_nonneg q]
  have hdiv_mem : q.re / ‖q‖ ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp (by rw [abs_div, abs_of_pos hq_pos]; exact (div_le_one hq_pos).mpr hre_le)
  let φ₀ : ℝ := Real.arccos (q.re / ‖q‖)
  refine ⟨φ₀, ⟨⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩, ?_⟩
  · have hcos : Real.cos φ₀ = q.re / ‖q‖ := Real.cos_arccos hdiv_mem.1 hdiv_mem.2
    have hsin : Real.sin φ₀ = ‖q.im‖ / ‖q‖ := by
      rw [Real.sin_arccos]
      have h1 : 1 - (q.re / ‖q‖) ^ 2 = (‖q.im‖ / ‖q‖) ^ 2 := by
        field_simp [hq_pos.ne']
        linarith
      rw [h1, Real.sqrt_sq (by positivity)]
    rw [hcos, hsin, smul_add, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul,
      smul_smul, smul_smul]
    have h1 : ‖q‖ * (q.re / ‖q‖) = q.re := mul_div_cancel₀ _ hq_pos.ne'
    have h2 : ‖q‖ * (‖q.im‖ / ‖q‖) * ‖q.im‖⁻¹ = 1 := by
      field_simp [hq_pos.ne', him_norm_pos.ne']
    rw [h1, h2, one_smul, Quaternion.re_add_im]
  · intro φ ⟨hφ, hrep⟩
    have hre_eq : q.re = ‖q‖ * Real.cos φ := by
      have hr := congrArg QuaternionAlgebra.re hrep
      simpa using hr
    have hcos_eq : Real.cos φ = q.re / ‖q‖ := by
      field_simp [hq_pos.ne']
      linarith
    have hacos := congrArg Real.arccos hcos_eq
    rwa [Real.arccos_cos hφ.1 hφ.2] at hacos

private lemma pureQuat_eq_ofVec (P : PureQuat) :
    (P : ℍ) = Quaternion.ofVec (Quaternion.vecPart (P : ℍ)) := by
  have h := Quaternion.mkVec_re_vecPart (P : ℍ)
  rw [(isPure_coe P).re_eq_zero] at h
  rw [Quaternion.ofVec_def]
  exact h.symm

private lemma norm_vecPart_pureQuat (u : PureQuat) :
    ‖Quaternion.vecPart (u : ℍ)‖ = ‖(u : ℍ)‖ := by
  have h := congrArg Real.sqrt (Quaternion.normSq_ofVec (Quaternion.vecPart (u : ℍ)))
  rw [← pureQuat_eq_ofVec u, Quaternion.normSq_eq_norm_mul_self, ← sq] at h
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
  exact h.symm

/-- Quaternionic conjugation rotation formula (`\label{theo:rotation}`): for pure quaternions
`P u : PureQuat` with `u ≠ 0` and angle `φ : ℝ`, setting
`q = cos φ + (sin φ / ‖u‖) • u`, the conjugate `q * P * q⁻¹` equals the pure quaternion obtained
by rotating `P` about `u` through angle `2 * φ`. -/
theorem conj_axisAngle_eq_rotateVec (P u : PureQuat) (hu : u ≠ 0) (φ : ℝ) :
    let q : ℍ := (Real.cos φ : ℍ) + (Real.sin φ / ‖(u : ℍ)‖) • (u : ℍ)
    let axis : EuclideanSpace ℝ (Fin 3) :=
      ‖Quaternion.vecPart (u : ℍ)‖⁻¹ • Quaternion.vecPart (u : ℍ)
    q * (P : ℍ) * q⁻¹ = Quaternion.ofVec (Quaternion.rotateVec (Quaternion.axisAngleQuat axis φ)
      (Quaternion.vecPart (P : ℍ))) := by
  intro q axis
  have hu_ne : (u : ℍ) ≠ 0 := Subtype.coe_ne_coe.mpr hu
  have hu_norm_ne : ‖(u : ℍ)‖ ≠ 0 := norm_ne_zero_iff.mpr hu_ne
  have haxis_norm : ‖axis‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), norm_vecPart_pureQuat u,
      inv_mul_cancel₀ hu_norm_ne]
  have haxis_vec : Real.sin φ • axis =
      (Real.sin φ / ‖(u : ℍ)‖) • Quaternion.vecPart (u : ℍ) := by
    dsimp [axis]
    rw [norm_vecPart_pureQuat u, smul_smul, div_eq_mul_inv]
  have hq_eq : q = Quaternion.axisAngleQuat axis φ := by
    rw [Quaternion.axisAngleQuat_def, haxis_vec, Quaternion.mkVec_def]
    ext <;> simp [q, (isPure_coe u).re_eq_zero, Quaternion.vecPart_def]
  have hq_inv : q⁻¹ = star q := by
    apply inv_eq_of_mul_eq_one_right
    rw [hq_eq]
    exact Quaternion.axisAngleQuat_mul_star haxis_norm φ
  conv_lhs => rw [hq_inv, hq_eq, pureQuat_eq_ofVec P]
  rw [Quaternion.ofVec_rotateVec]

/-- Explicit Rodrigues rotation expansion for `\label{theo:rotation}`: conjugating `P` by
`q = cos φ + (sin φ / ‖u‖) • u` rotates the 3D vector `Quaternion.vecPart (P : ℍ)` about the
unit axis `‖Quaternion.vecPart (u : ℍ)‖⁻¹ • Quaternion.vecPart (u : ℍ)` through angle `2 * φ`.
-/
theorem conj_axisAngle_eq_rodrigues (P u : PureQuat) (hu : u ≠ 0) (φ : ℝ) :
    let q : ℍ := (Real.cos φ : ℍ) + (Real.sin φ / ‖(u : ℍ)‖) • (u : ℍ)
    let N : EuclideanSpace ℝ (Fin 3) :=
      ‖Quaternion.vecPart (u : ℍ)‖⁻¹ • Quaternion.vecPart (u : ℍ)
    q * (P : ℍ) * q⁻¹ = Quaternion.ofVec (
      Real.cos (2 * φ) • Quaternion.vecPart (P : ℍ) +
        Real.sin (2 * φ) •
          WithLp.toLp 2 (WithLp.ofLp N ⨯₃ WithLp.ofLp (Quaternion.vecPart (P : ℍ))) +
        (1 - Real.cos (2 * φ)) • (⟪N, Quaternion.vecPart (P : ℍ)⟫ • N)) := by
  intro q N
  have hu_ne : (u : ℍ) ≠ 0 := Subtype.coe_ne_coe.mpr hu
  have hu_norm_ne : ‖(u : ℍ)‖ ≠ 0 := norm_ne_zero_iff.mpr hu_ne
  have hN_norm : ‖N‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), norm_vecPart_pureQuat u,
      inv_mul_cancel₀ hu_norm_ne]
  rw [conj_axisAngle_eq_rotateVec P u hu φ, Quaternion.rotateVec_axisAngleQuat hN_norm φ]

/-! ### 3. Spherical Coordinates on Pure Quaternions -/

/-- Four-quadrant arctangent taking values in `[0, 2π)`, obtained from `Real.arctan2` by shifting
negative angles by `2π`. Equals `0` at `(0, 0)`. -/
noncomputable def arctan2Nonneg (y x : ℝ) : ℝ :=
  if 0 ≤ Real.arctan2 y x then Real.arctan2 y x else Real.arctan2 y x + 2 * Real.pi

/-- Definitional formula for `arctan2Nonneg`. -/
theorem arctan2Nonneg_def (y x : ℝ) :
    arctan2Nonneg y x =
      if 0 ≤ Real.arctan2 y x then Real.arctan2 y x else Real.arctan2 y x + 2 * Real.pi := by
  rfl

/-- `arctan2Nonneg y x` always lies in the half-open interval `[0, 2π)`. -/
theorem arctan2Nonneg_mem_Ico (y x : ℝ) : arctan2Nonneg y x ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [arctan2Nonneg_def]
  split_ifs with h
  · exact ⟨h, (Real.arctan2_le_pi y x).trans_lt (by linarith [Real.pi_pos])⟩
  · have hlt : Real.arctan2 y x < 0 := lt_of_not_ge h
    have hgt : -Real.pi < Real.arctan2 y x := Real.neg_pi_lt_arctan2 y x
    exact ⟨by linarith [Real.pi_pos], by linarith⟩

/-- Lower bound `0 ≤ arctan2Nonneg y x`. -/
theorem arctan2Nonneg_nonneg (y x : ℝ) : 0 ≤ arctan2Nonneg y x :=
  (arctan2Nonneg_mem_Ico y x).1

/-- Strict upper bound `arctan2Nonneg y x < 2 * π`. -/
theorem arctan2Nonneg_lt_two_pi (y x : ℝ) : arctan2Nonneg y x < 2 * Real.pi :=
  (arctan2Nonneg_mem_Ico y x).2

/-- At `(0, 0)`, `arctan2Nonneg 0 0 = 0`. -/
@[simp]
theorem arctan2Nonneg_zero_zero : arctan2Nonneg 0 0 = 0 := by
  simp [arctan2Nonneg_def]

@[simp]
theorem cos_arctan2Nonneg (y x : ℝ) :
    Real.cos (arctan2Nonneg y x) = Real.cos (Real.arctan2 y x) := by
  rw [arctan2Nonneg_def]
  split_ifs
  · rfl
  · exact Real.cos_add_two_pi _

@[simp]
theorem sin_arctan2Nonneg (y x : ℝ) :
    Real.sin (arctan2Nonneg y x) = Real.sin (Real.arctan2 y x) := by
  rw [arctan2Nonneg_def]
  split_ifs
  · rfl
  · exact Real.sin_add_two_pi _

/-- Radial-cosine recovery: `√(x^2 + y^2) * cos (arctan2Nonneg y x) = x`. -/
theorem norm_mul_cos_arctan2Nonneg (y x : ℝ) :
    Real.sqrt (x ^ 2 + y ^ 2) * Real.cos (arctan2Nonneg y x) = x := by
  rw [cos_arctan2Nonneg, Real.norm_mul_cos_arctan2]

/-- Radial-sine recovery: `√(x^2 + y^2) * sin (arctan2Nonneg y x) = y`. -/
theorem norm_mul_sin_arctan2Nonneg (y x : ℝ) :
    Real.sqrt (x ^ 2 + y ^ 2) * Real.sin (arctan2Nonneg y x) = y := by
  rw [sin_arctan2Nonneg, Real.norm_mul_sin_arctan2]

/-- Polar inversion for `arctan2Nonneg` on `(0, ∞) × [0, 2π)`. -/
theorem arctan2Nonneg_mul_sin_cos {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    arctan2Nonneg (r * Real.sin θ) (r * Real.cos θ) = θ := by
  rw [arctan2Nonneg_def]
  by_cases hpi : θ ≤ Real.pi
  · have hmem : θ ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos, hθ.1], hpi⟩
    rw [Real.arctan2_mul_sin_cos hr hmem, ite_eq_left_iff.mpr fun h ↦ absurd hθ.1 h]
  · have hgt : Real.pi < θ := lt_of_not_ge hpi
    let θ' : ℝ := θ - 2 * Real.pi
    have hmem : θ' ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by dsimp [θ']; linarith, by dsimp [θ']; linarith [hθ.2]⟩
    have hsin : Real.sin θ = Real.sin θ' := (Real.sin_sub_two_pi θ).symm
    have hcos : Real.cos θ = Real.cos θ' := (Real.cos_sub_two_pi θ).symm
    rw [hsin, hcos, Real.arctan2_mul_sin_cos hr hmem]
    have hneg : ¬ 0 ≤ θ' := by dsimp [θ']; linarith [hθ.2]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg]
    dsimp [θ']
    ring

/-- Spherical radius `ρ = ‖q‖` of a pure quaternion. -/
noncomputable def sphericalRho (q : PureQuat) : ℝ := ‖(q : ℍ)‖

/-- Spherical azimuthal angle `θ ∈ [0, 2π)` of a pure quaternion (`0` on the $k$-axis). -/
noncomputable def sphericalTheta (q : PureQuat) : ℝ :=
  arctan2Nonneg (q : ℍ).imJ (q : ℍ).imI

/-- Spherical polar angle `φ ∈ [0, π]` of a pure quaternion (`0` at `q = 0` or `c k` with `c > 0`,
and `π` at `c k` with `c < 0`). -/
noncomputable def sphericalPhi (q : PureQuat) : ℝ :=
  if q = 0 then 0 else Real.arccos ((q : ℍ).imK / ‖(q : ℍ)‖)

/-- Definitional formula for `sphericalRho`. -/
theorem sphericalRho_def (q : PureQuat) : sphericalRho q = ‖(q : ℍ)‖ := by rfl
/-- Definitional formula for `sphericalTheta`. -/
theorem sphericalTheta_def (q : PureQuat) :
    sphericalTheta q = arctan2Nonneg (q : ℍ).imJ (q : ℍ).imI := by rfl
/-- Definitional formula for `sphericalPhi`. -/
theorem sphericalPhi_def (q : PureQuat) :
    sphericalPhi q = if q = 0 then 0 else Real.arccos ((q : ℍ).imK / ‖(q : ℍ)‖) := by rfl

@[simp] theorem sphericalRho_nonneg (q : PureQuat) : 0 ≤ sphericalRho q := norm_nonneg _

theorem sphericalTheta_mem_Ico (q : PureQuat) :
    sphericalTheta q ∈ Set.Ico 0 (2 * Real.pi) :=
  arctan2Nonneg_mem_Ico _ _

theorem sphericalPhi_mem_Icc (q : PureQuat) : sphericalPhi q ∈ Set.Icc 0 Real.pi := by
  rw [sphericalPhi_def]
  split_ifs
  · exact ⟨le_rfl, Real.pi_pos.le⟩
  · exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

@[simp] theorem sphericalRho_zero : sphericalRho 0 = 0 := by simp [sphericalRho_def]
@[simp] theorem sphericalTheta_zero : sphericalTheta 0 = 0 := by simp [sphericalTheta_def]
@[simp] theorem sphericalPhi_zero : sphericalPhi 0 = 0 := by simp [sphericalPhi_def]

@[simp] theorem sphericalRho_pureK : sphericalRho pureK = 1 := by
  simp [sphericalRho_def]

@[simp] theorem sphericalTheta_pureK : sphericalTheta pureK = 0 := by
  simp [sphericalTheta_def]

@[simp] theorem sphericalPhi_pureK : sphericalPhi pureK = 0 := by
  have hne : pureK ≠ 0 := by
    intro h
    have hk := congrArg (fun p : PureQuat ↦ (p : ℍ).imK) h
    simp at hk
  rw [sphericalPhi_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  simp

/-- Construct a pure quaternion from spherical coordinates `(ρ, θ, φ)`:
`ρ (i sin φ cos θ + j sin φ sin θ + k cos φ)`. -/
noncomputable def fromSpherical (ρ θ φ : ℝ) : PureQuat :=
  pureMk (ρ * Real.sin φ * Real.cos θ) (ρ * Real.sin φ * Real.sin θ) (ρ * Real.cos φ)

/-- Definitional formula for `fromSpherical`. -/
theorem fromSpherical_def (ρ θ φ : ℝ) :
    fromSpherical ρ θ φ =
      pureMk (ρ * Real.sin φ * Real.cos θ) (ρ * Real.sin φ * Real.sin θ) (ρ * Real.cos φ) := by
  rfl

@[simp] theorem imI_fromSpherical (ρ θ φ : ℝ) :
    ((fromSpherical ρ θ φ : PureQuat) : ℍ).imI = ρ * Real.sin φ * Real.cos θ := by rfl
@[simp] theorem imJ_fromSpherical (ρ θ φ : ℝ) :
    ((fromSpherical ρ θ φ : PureQuat) : ℍ).imJ = ρ * Real.sin φ * Real.sin θ := by rfl
@[simp] theorem imK_fromSpherical (ρ θ φ : ℝ) :
    ((fromSpherical ρ θ φ : PureQuat) : ℍ).imK = ρ * Real.cos φ := by rfl

@[simp] theorem fromSpherical_zero_left (θ φ : ℝ) : fromSpherical 0 θ φ = 0 := by
  ext <;> simp

/-- Norm of `fromSpherical ρ θ φ` equals `|ρ|` (and `ρ` when `0 ≤ ρ`). -/
theorem norm_fromSpherical (ρ θ φ : ℝ) : ‖(fromSpherical ρ θ φ : ℍ)‖ = |ρ| := by
  change ‖fromSpherical ρ θ φ‖ = |ρ|
  rw [norm_pureQuat_eq_sqrt, imI_fromSpherical, imJ_fromSpherical, imK_fromSpherical]
  have hsum :
      (ρ * Real.sin φ * Real.cos θ) ^ 2 + (ρ * Real.sin φ * Real.sin θ) ^ 2 +
          (ρ * Real.cos φ) ^ 2 = ρ ^ 2 := by
    calc (ρ * Real.sin φ * Real.cos θ) ^ 2 + (ρ * Real.sin φ * Real.sin θ) ^ 2 +
            (ρ * Real.cos φ) ^ 2
        = ρ ^ 2 * (Real.sin φ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
            Real.cos φ ^ 2) := by ring
      _ = ρ ^ 2 * (Real.sin φ ^ 2 * 1 + Real.cos φ ^ 2) := by rw [Real.cos_sq_add_sin_sq]
      _ = ρ ^ 2 := by rw [mul_one, Real.sin_sq_add_cos_sq, mul_one]
  rw [hsum, Real.sqrt_sq_eq_abs]

/-- Norm of `fromSpherical ρ θ φ` when `0 ≤ ρ`. -/
theorem norm_fromSpherical_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (θ φ : ℝ) :
    ‖(fromSpherical ρ θ φ : ℍ)‖ = ρ := by
  rw [norm_fromSpherical, abs_of_nonneg hρ]

/-- Any pure quaternion `q` equals `fromSpherical (sphericalRho q) (sphericalTheta q)
(sphericalPhi q)`. -/
theorem fromSpherical_toSpherical (q : PureQuat) :
    fromSpherical (sphericalRho q) (sphericalTheta q) (sphericalPhi q) = q := by
  by_cases hq : q = 0
  · subst hq
    simp
  have hρ_pos : 0 < ‖(q : ℍ)‖ := norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hq)
  set a := (q : ℍ).imI
  set b := (q : ℍ).imJ
  set c := (q : ℍ).imK
  set ρ := sphericalRho q
  have hρ_pos' : 0 < ρ := hρ_pos
  have hρ_sq : ρ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := norm_pureQuat_sq q
  have hc_le : |c| ≤ ρ := by
    have hsq : c ^ 2 ≤ ρ ^ 2 := by linarith [sq_nonneg a, sq_nonneg b]
    nlinarith [sq_abs c, abs_nonneg c, hρ_pos']
  have hdiv_mem : c / ρ ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp (by rw [abs_div, abs_of_pos hρ_pos']; exact (div_le_one hρ_pos').mpr hc_le)
  have hφ : sphericalPhi q = Real.arccos (c / ρ) := by
    rw [sphericalPhi_def, ite_eq_right_iff.mpr fun h ↦ absurd h hq]
    rfl
  have hcos : Real.cos (sphericalPhi q) = c / ρ := by
    rw [hφ]
    exact Real.cos_arccos hdiv_mem.1 hdiv_mem.2
  have hsin : Real.sin (sphericalPhi q) = Real.sqrt (a ^ 2 + b ^ 2) / ρ := by
    rw [hφ, Real.sin_arccos]
    have h1 : 1 - (c / ρ) ^ 2 = (a ^ 2 + b ^ 2) / ρ ^ 2 := by
      rw [div_pow]
      field_simp [hρ_pos'.ne']
      linarith [hρ_sq]
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hρ_pos'.le]
  ext
  · rw [imI_fromSpherical, hsin, sphericalTheta_def]
    have hmul : ρ * (Real.sqrt (a ^ 2 + b ^ 2) / ρ) * Real.cos (arctan2Nonneg b a) =
        Real.sqrt (a ^ 2 + b ^ 2) * Real.cos (arctan2Nonneg b a) := by
      rw [mul_div_cancel₀ _ hρ_pos'.ne']
    rw [hmul, norm_mul_cos_arctan2Nonneg]
  · rw [imJ_fromSpherical, hsin, sphericalTheta_def]
    have hmul : ρ * (Real.sqrt (a ^ 2 + b ^ 2) / ρ) * Real.sin (arctan2Nonneg b a) =
        Real.sqrt (a ^ 2 + b ^ 2) * Real.sin (arctan2Nonneg b a) := by
      rw [mul_div_cancel₀ _ hρ_pos'.ne']
    rw [hmul, norm_mul_sin_arctan2Nonneg]
  · rw [imK_fromSpherical, hcos]
    exact mul_div_cancel₀ c hρ_pos'.ne'

/-- Spherical coordinates of `c • pureK` for `c > 0`: `(c, 0, 0)`. -/
theorem toSpherical_smul_pureK_pos {c : ℝ} (hc : 0 < c) :
    sphericalRho (c • pureK) = c ∧ sphericalTheta (c • pureK) = 0 ∧
      sphericalPhi (c • pureK) = 0 := by
  have hne : c • pureK ≠ 0 := by
    intro h
    have hk := congrArg (fun p : PureQuat ↦ (p : ℍ).imK) h
    simp [hc.ne'] at hk
  have hnorm : ‖c • qK‖ = c := by
    rw [norm_smul, Real.norm_of_nonneg hc.le, norm_qK, mul_one]
  refine ⟨by simpa [sphericalRho_def] using hnorm, ?_, ?_⟩
  · simp [sphericalTheta_def]
  · rw [sphericalPhi_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne, SetLike.val_smul,
      Quaternion.imK_smul, coe_pureK, imK_qK, smul_eq_mul, mul_one, hnorm, div_self hc.ne',
      Real.arccos_one]

/-- Spherical coordinates of `c • pureK` for `c < 0`: `(|c|, 0, π)`. -/
theorem toSpherical_smul_pureK_neg {c : ℝ} (hc : c < 0) :
    sphericalRho (c • pureK) = |c| ∧ sphericalTheta (c • pureK) = 0 ∧
      sphericalPhi (c • pureK) = Real.pi := by
  have hne : c • pureK ≠ 0 := by
    intro h
    have hk := congrArg (fun p : PureQuat ↦ (p : ℍ).imK) h
    simp [hc.ne] at hk
  have hnorm : ‖c • qK‖ = |c| := by
    rw [norm_smul, Real.norm_eq_abs, norm_qK, mul_one]
  refine ⟨by simpa [sphericalRho_def] using hnorm, ?_, ?_⟩
  · simp [sphericalTheta_def]
  · rw [sphericalPhi_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne, SetLike.val_smul,
      Quaternion.imK_smul, coe_pureK, imK_qK, smul_eq_mul, mul_one, hnorm, abs_of_neg hc,
      div_neg_self hc.ne, Real.arccos_neg_one]

/-- Uniqueness of the spherical representation under the canonical domain constraints:
`ρ ≥ 0`, `θ ∈ [0, 2π)`, `φ ∈ [0, π]`, `(ρ = 0 → θ = 0 ∧ φ = 0)`, and `(φ = 0 ∨ φ = π → θ = 0)`.
-/
theorem eq_toSpherical_of_fromSpherical {q : PureQuat} {ρ θ φ : ℝ}
    (hρ : 0 ≤ ρ) (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) (hφ : φ ∈ Set.Icc 0 Real.pi)
    (hzero : ρ = 0 → θ = 0 ∧ φ = 0) (hpole : φ = 0 ∨ φ = Real.pi → θ = 0)
    (hq : q = fromSpherical ρ θ φ) :
    ρ = sphericalRho q ∧ θ = sphericalTheta q ∧ φ = sphericalPhi q := by
  have hρ_eq : ρ = sphericalRho q := by
    rw [hq, sphericalRho_def, norm_fromSpherical_of_nonneg hρ]
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · obtain ⟨rfl, rfl⟩ := hzero rfl
    rw [hq, fromSpherical_zero_left]
    simp
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, sphericalRho_zero] at hρ_eq
    linarith
  have hc : (q : ℍ).imK = ρ * Real.cos φ := by rw [hq, imK_fromSpherical]
  have hφ_eq : φ = sphericalPhi q := by
    rw [sphericalPhi_def, ite_eq_right_iff.mpr fun h ↦ absurd h hq_ne, hc,
      show ‖(q : ℍ)‖ = ρ from hρ_eq.symm]
    have hdiv : ρ * Real.cos φ / ρ = Real.cos φ := by field_simp [hρ_pos.ne']
    rw [hdiv, Real.arccos_cos hφ.1 hφ.2]
  have hθ_eq : θ = sphericalTheta q := by
    by_cases hsin : Real.sin φ = 0
    · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
      have hk0 : (0 : ℝ) ≤ k := by
        have : (0 : ℝ) ≤ k * Real.pi := hk.symm ▸ hφ.1
        exact nonneg_of_mul_nonneg_left this Real.pi_pos
      have hk1 : (k : ℝ) ≤ 1 := by
        have : (k : ℝ) * Real.pi ≤ 1 * Real.pi := by linarith [hk, hφ.2]
        exact le_of_mul_le_mul_right this Real.pi_pos
      have hk_int : k = 0 ∨ k = 1 := by
        have h0 : 0 ≤ k := by exact_mod_cast hk0
        have h1 : k ≤ 1 := by exact_mod_cast hk1
        omega
      have hcase : φ = 0 ∨ φ = Real.pi := by
        rcases hk_int with rfl | rfl
        · left; simpa using hk.symm
        · right; simpa using hk.symm
      have hθ0 : θ = 0 := hpole hcase
      have himI : (q : ℍ).imI = 0 := by rw [hq, imI_fromSpherical, hsin, mul_zero, zero_mul]
      have himJ : (q : ℍ).imJ = 0 := by rw [hq, imJ_fromSpherical, hsin, mul_zero, zero_mul]
      rw [hθ0, sphericalTheta_def, himI, himJ, arctan2Nonneg_zero_zero]
    · have hsin_pos : 0 < Real.sin φ :=
        lt_of_le_of_ne (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2) (Ne.symm hsin)
      have hr_pos : 0 < ρ * Real.sin φ := mul_pos hρ_pos hsin_pos
      rw [sphericalTheta_def, hq, imJ_fromSpherical, imI_fromSpherical,
        arctan2Nonneg_mul_sin_cos hr_pos hθ]
  exact ⟨hρ_eq, hθ_eq, hφ_eq⟩

end Papers.arxiv_2206_06332
