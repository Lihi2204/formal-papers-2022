module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Shanpu Shen, and Bruno Clerckx,
"Closed-Form Global Optimization of Beyond Diagonal Reconfigurable Intelligent Surfaces",
arXiv:2211.06117 (v1), https://arxiv.org/abs/2211.06117. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.TakagiFactorization.Basic
public import TauCeti.Analysis.Matrix.Cayley
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block

import PaperLib.Analysis.Matrix.TakagiFactorization.RealOrthogonal

/-!
# Beyond Diagonal RIS System Model and Scattering Matrix Constraints

This module formalizes the single-user SISO system model, block-diagonal grouping via
`Matrix.blockDiagonal`, scattering-matrix feasibility predicates (single-connected bridged to
`TauCeti.unitaryTorus`, fully-connected via `Matrix.complexSymmetricUnitarySet`, and
group-connected), and the passive reciprocal impedance-network parameterization
`impedanceScattering` / `reactanceScattering` bridged to `Matrix.cayley`, from Matteo Nerini,
Shanpu Shen, and Bruno Clerckx, *"Closed-Form Global Optimization of Beyond Diagonal Reconfigurable
Intelligent Surfaces"* (`arXiv:2211.06117v1`), Section II and Section III introduction.

## Main declarations

* `Papers.arxiv_2211_06117.sisoChannel`: effective SISO channel `hRT + hRI ⬝ᵥ (Θ *ᵥ hIT)`.
* `Papers.arxiv_2211_06117.sisoReceivedPower`: SISO received signal power
  `PT * ‖sisoChannel hRT hRI hIT Θ‖ ^ 2`.
* `Papers.arxiv_2211_06117.normalizedReceivedPower`: normalized direct-link-free received power
  `‖hRI ⬝ᵥ (Θ *ᵥ hIT)‖ ^ 2`.
* `Papers.arxiv_2211_06117.IsSingleConnectedScattering`,
  `Papers.arxiv_2211_06117.isSingleConnectedScattering_iff_exists_mem_unitaryTorus`: diagonal
  scattering matrices with unit-modulus diagonal entries and equivalence with
  `TauCeti.unitaryTorus`.
* `Papers.arxiv_2211_06117.IsFullyConnectedScattering`: abbreviation for
  `Matrix.complexSymmetricUnitarySet` (complex symmetric unitary scattering matrices).
* `Papers.arxiv_2211_06117.IsGroupConnectedScattering`: block-diagonal scattering matrices
  (`Matrix.blockDiagonal B` on `m × g`) whose blocks are complex symmetric unitary matrices.
* `Papers.arxiv_2211_06117.impedanceScattering`,
  `Papers.arxiv_2211_06117.reactanceScattering`,
  `Papers.arxiv_2211_06117.reactanceScattering_eq_neg_cayley`: passive reciprocal impedance and
  reactance network scattering transforms `(ZI + Z0 • 1)⁻¹ * (ZI - Z0 • 1)` and exact link to
  `-Matrix.cayley`.
* `Papers.arxiv_2211_06117.isFullyConnectedScattering_reactanceScattering`: any real symmetric
  reactance matrix with nonzero reference impedance yields a complex symmetric unitary scattering
  matrix.
* `Papers.arxiv_2211_06117.isGroupConnectedScattering_reactanceScattering`: any block-diagonal
  real symmetric reactance family yields a group-connected scattering matrix.

## Source correspondence

* `\label{eq:H}`: `sisoChannel`, `sisoChannel_def`.
* L201 (`(Z_I + Z_0 I)^{-1}(Z_I - Z_0 I)`): `impedanceScattering`, `impedanceScattering_def`,
  `reactanceScattering_eq_impedanceScattering`.
* `\label{eq:T(X)}`: `reactanceScattering`, `reactanceScattering_def`,
  `reactanceScattering_eq_neg_cayley`.
* `\label{eq:diag(T)}`: `IsSingleConnectedScattering`,
  `isSingleConnectedScattering_iff_exists_mem_unitaryTorus`, `reactanceScattering_diagonal`,
  `isSingleConnectedScattering_reactanceScattering`.
* `\label{eq:T fully}`: `IsFullyConnectedScattering`,
  `isFullyConnectedScattering_reactanceScattering`.
* `\label{eq:X group}`: `Matrix.blockDiagonal`, `isSymm_blockDiagonal_iff`.
* `\label{eq:T group}`: `IsGroupConnectedScattering`, `reactanceScattering_blockDiagonal`,
  `isGroupConnectedScattering_reactanceScattering`.
* `\label{eq:PR}`, `\label{eq:P-GC-c1}`, `\label{eq:P-GC-c2}`: `sisoReceivedPower`,
  `IsGroupConnectedScattering`, `IsFullyConnectedScattering`.
* `\label{eq:PR-hat}`: `normalizedReceivedPower`, `sisoReceivedPower_zero_direct`,
  `normalizedReceivedPower_inv_norm_smul`.

## Formalization notes

See `Papers/arxiv_2211_06117/Errata.lean` regarding the exact image of `reactanceScattering`
(matrices with `+1` as an eigenvalue are omitted from the Cayley image of finite real symmetric
matrices).
-/

public section

namespace Papers.arxiv_2211_06117

open Complex Matrix

/-! ### SISO Channel Model and Received Signal Power -/

section SisoChannel

variable {n : Type*} [Fintype n]

/-- Effective SISO channel response `hRT + hRI ⬝ᵥ (Θ *ᵥ hIT)` in a BD-RIS-aided link with direct
channel `hRT`, RIS-to-receiver channel `hRI`, transmitter-to-RIS channel `hIT`, and RIS scattering
matrix `Θ`. -/
def sisoChannel (hRT : ℂ) (hRI hIT : n → ℂ) (Θ : Matrix n n ℂ) : ℂ :=
  hRT + hRI ⬝ᵥ (Θ *ᵥ hIT)

theorem sisoChannel_def (hRT : ℂ) (hRI hIT : n → ℂ) (Θ : Matrix n n ℂ) :
    sisoChannel hRT hRI hIT Θ = hRT + hRI ⬝ᵥ (Θ *ᵥ hIT) := by rfl

@[simp, grind =]
theorem sisoChannel_zero_direct (hRI hIT : n → ℂ) (Θ : Matrix n n ℂ) :
    sisoChannel 0 hRI hIT Θ = hRI ⬝ᵥ (Θ *ᵥ hIT) := zero_add _

@[simp, grind =]
theorem sisoChannel_zero_scattering (hRT : ℂ) (hRI hIT : n → ℂ) :
    sisoChannel hRT hRI hIT 0 = hRT := by simp [sisoChannel]

/-- Received signal power `PT * ‖sisoChannel hRT hRI hIT Θ‖ ^ 2` for transmit power `PT` and
scattering matrix `Θ`. -/
noncomputable def sisoReceivedPower (PT : ℝ) (hRT : ℂ) (hRI hIT : n → ℂ) (Θ : Matrix n n ℂ) : ℝ :=
  PT * ‖sisoChannel hRT hRI hIT Θ‖ ^ 2

theorem sisoReceivedPower_def (PT : ℝ) (hRT : ℂ) (hRI hIT : n → ℂ) (Θ : Matrix n n ℂ) :
    sisoReceivedPower PT hRT hRI hIT Θ = PT * ‖sisoChannel hRT hRI hIT Θ‖ ^ 2 := by rfl

/-- The SISO received signal power is nonnegative whenever the transmit power `PT` is
nonnegative. -/
theorem sisoReceivedPower_nonneg {PT : ℝ} (hPT : 0 ≤ PT) (hRT : ℂ) (hRI hIT : n → ℂ)
    (Θ : Matrix n n ℂ) : 0 ≤ sisoReceivedPower PT hRT hRI hIT Θ :=
  mul_nonneg hPT (sq_nonneg _)

/-- Normalized direct-link-free received signal power `‖hRI ⬝ᵥ (Θ *ᵥ hIT)‖ ^ 2`. -/
noncomputable def normalizedReceivedPower (hRI hIT : n → ℂ) (Θ : Matrix n n ℂ) : ℝ :=
  ‖hRI ⬝ᵥ (Θ *ᵥ hIT)‖ ^ 2

theorem normalizedReceivedPower_def (hRI hIT : n → ℂ) (Θ : Matrix n n ℂ) :
    normalizedReceivedPower hRI hIT Θ = ‖hRI ⬝ᵥ (Θ *ᵥ hIT)‖ ^ 2 := by rfl

/-- The normalized received signal power is always nonnegative. -/
theorem normalizedReceivedPower_nonneg (hRI hIT : n → ℂ) (Θ : Matrix n n ℂ) :
    0 ≤ normalizedReceivedPower hRI hIT Θ := sq_nonneg _

@[simp, grind =]
theorem normalizedReceivedPower_zero_scattering (hRI hIT : n → ℂ) :
    normalizedReceivedPower hRI hIT 0 = 0 := by simp [normalizedReceivedPower]

/-- When the direct link `hRT` is zero, the SISO received signal power factors as transmit power
`PT` times `normalizedReceivedPower hRI hIT Θ`. -/
@[simp, grind =]
theorem sisoReceivedPower_zero_direct (PT : ℝ) (hRI hIT : n → ℂ) (Θ : Matrix n n ℂ) :
    sisoReceivedPower PT 0 hRI hIT Θ = PT * normalizedReceivedPower hRI hIT Θ := by
  simp [sisoReceivedPower, normalizedReceivedPower]

@[simp, grind =]
theorem normalizedReceivedPower_smul_left (c : ℂ) (hRI hIT : n → ℂ) (Θ : Matrix n n ℂ) :
    normalizedReceivedPower (c • hRI) hIT Θ = ‖c‖ ^ 2 * normalizedReceivedPower hRI hIT Θ := by
  simp [normalizedReceivedPower, smul_dotProduct, mul_pow]

@[simp, grind =]
theorem normalizedReceivedPower_smul_right (c : ℂ) (hRI hIT : n → ℂ) (Θ : Matrix n n ℂ) :
    normalizedReceivedPower hRI (c • hIT) Θ = ‖c‖ ^ 2 * normalizedReceivedPower hRI hIT Θ := by
  simp [normalizedReceivedPower, mulVec_smul, dotProduct_smul, mul_pow]

@[simp, grind =]
theorem normalizedReceivedPower_smul_scattering (c : ℂ) (hRI hIT : n → ℂ) (Θ : Matrix n n ℂ) :
    normalizedReceivedPower hRI hIT (c • Θ) = ‖c‖ ^ 2 * normalizedReceivedPower hRI hIT Θ := by
  simp [normalizedReceivedPower, smul_mulVec, dotProduct_smul, mul_pow]

/-- Scaling a complex phase factor `exp (I * φ)` on the scattering matrix leaves the normalized
received signal power invariant. -/
theorem normalizedReceivedPower_exp_I_smul (φ : ℝ) (hRI hIT : n → ℂ) (Θ : Matrix n n ℂ) :
    normalizedReceivedPower hRI hIT (Complex.exp (Complex.I * (φ : ℂ)) • Θ) =
      normalizedReceivedPower hRI hIT Θ := by
  rw [normalizedReceivedPower_smul_scattering, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
    one_pow, one_mul]

/-- Evaluating `normalizedReceivedPower` on the `L²`-normalized channel vectors
`hRI_hat = ‖hRI‖₂⁻¹ • hRI` and `hIT_hat = ‖hIT‖₂⁻¹ • hIT` divides the unnormalized reflected
power by `‖hRI‖₂ ^ 2 * ‖hIT‖₂ ^ 2`, provided both channel vectors are nonzero. -/
theorem normalizedReceivedPower_inv_norm_smul {hRI hIT : n → ℂ} (hRI₀ : hRI ≠ 0) (hIT₀ : hIT ≠ 0)
    (Θ : Matrix n n ℂ) :
    normalizedReceivedPower ((‖WithLp.toLp 2 hRI‖ : ℂ)⁻¹ • hRI)
        ((‖WithLp.toLp 2 hIT‖ : ℂ)⁻¹ • hIT) Θ =
      normalizedReceivedPower hRI hIT Θ /
        (‖WithLp.toLp 2 hRI‖ ^ 2 * ‖WithLp.toLp 2 hIT‖ ^ 2) := by
  have h1 : ‖WithLp.toLp 2 hRI‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h ↦ hRI₀ (congrArg WithLp.ofLp h)
  have h2 : ‖WithLp.toLp 2 hIT‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h ↦ hIT₀ (congrArg WithLp.ofLp h)
  have hprod : ‖WithLp.toLp 2 hRI‖ ^ 2 * ‖WithLp.toLp 2 hIT‖ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h2)
  rw [eq_div_iff hprod, normalizedReceivedPower_smul_left, normalizedReceivedPower_smul_right]
  simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow]
  field_simp [h1, h2]

/-- Without a direct link (`hRT = 0`), the SISO received power equals `PT * ‖hRI‖₂ ^ 2 * ‖hIT‖₂ ^ 2`
times the normalized received power evaluated on the `L²`-normalized channel vectors, provided
both channel vectors are nonzero. -/
theorem sisoReceivedPower_zero_eq_mul_normalizedReceivedPower (PT : ℝ) {hRI hIT : n → ℂ}
    (hRI₀ : hRI ≠ 0) (hIT₀ : hIT ≠ 0) (Θ : Matrix n n ℂ) :
    sisoReceivedPower PT 0 hRI hIT Θ =
      PT * (‖WithLp.toLp 2 hRI‖ ^ 2 * ‖WithLp.toLp 2 hIT‖ ^ 2) *
        normalizedReceivedPower ((‖WithLp.toLp 2 hRI‖ : ℂ)⁻¹ • hRI)
          ((‖WithLp.toLp 2 hIT‖ : ℂ)⁻¹ • hIT) Θ := by
  have h1 : ‖WithLp.toLp 2 hRI‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h ↦ hRI₀ (congrArg WithLp.ofLp h)
  have h2 : ‖WithLp.toLp 2 hIT‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h ↦ hIT₀ (congrArg WithLp.ofLp h)
  rw [sisoReceivedPower_zero_direct, normalizedReceivedPower_inv_norm_smul hRI₀ hIT₀]
  have hprod : ‖WithLp.toLp 2 hRI‖ ^ 2 * ‖WithLp.toLp 2 hIT‖ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h2)
  rw [mul_assoc, mul_div_cancel₀ _ hprod]

end SisoChannel

/-! ### Block-Diagonal Matrix Helpers -/

section BlockDiagonalHelpers

variable {g m R : Type*} [DecidableEq g]

/-- Quadratic form of a block-diagonal matrix `blockDiagonal B` decomposes into the sum of blockwise
quadratic forms across groups `k : g`. -/
theorem dotProduct_blockDiagonal_mulVec [Fintype g] [Fintype m] [NonUnitalNonAssocSemiring R]
    (B : g → Matrix m m R) (x y : m × g → R) :
    x ⬝ᵥ (blockDiagonal B *ᵥ y) =
      ∑ k : g, (fun i ↦ x (i, k)) ⬝ᵥ (B k *ᵥ fun i ↦ y (i, k)) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [Finset.sum_comm, Finset.sum_eq_single k₁]
  · simp
  · intro k₂ _ hk₂
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [blockDiagonal_apply_ne _ i j hk₂.symm, zero_mul]
  · intro hk₁
    exact (hk₁ (Finset.mem_univ k₁)).elim

/-- `blockDiagonal B` is symmetric if and only if every block `B k` is symmetric. -/
theorem isSymm_blockDiagonal_iff [Zero R] (B : g → Matrix m m R) :
    (blockDiagonal B).IsSymm ↔ ∀ k, (B k).IsSymm := by
  simp only [IsSymm, blockDiagonal_transpose]
  exact ⟨fun h k ↦ congr_fun (blockDiagonal_injective h) k,
    fun h ↦ congrArg blockDiagonal (funext h)⟩

/-- If every diagonal block `B k` has invertible determinant, the inverse of `blockDiagonal B`
is the block-diagonal matrix of block inverses. -/
theorem blockDiagonal_inv [Fintype g] [Fintype m] [DecidableEq m] [CommRing R]
    (B : g → Matrix m m R) (hB : ∀ k, IsUnit (B k).det) :
    (blockDiagonal B)⁻¹ = blockDiagonal (fun k ↦ (B k)⁻¹) := by
  refine inv_eq_right_inv ?_
  rw [← blockDiagonal_mul]
  have hmul : (fun k ↦ B k * (B k)⁻¹) = (1 : g → Matrix m m R) :=
    funext fun k ↦ mul_nonsing_inv (B k) (hB k)
  rw [hmul, blockDiagonal_one]

end BlockDiagonalHelpers

/-! ### BD-RIS Scattering Matrix Architectures -/

section Architectures

variable {n g m : Type*}

/-- Single-connected RIS scattering matrix constraint: `Θ` is a diagonal matrix whose diagonal
entries have unit modulus. -/
def IsSingleConnectedScattering [DecidableEq n] (Θ : Matrix n n ℂ) : Prop :=
  ∃ d : n → ℂ, Θ = diagonal d ∧ ∀ i, ‖d i‖ = 1

theorem isSingleConnectedScattering_def [DecidableEq n] (Θ : Matrix n n ℂ) :
    IsSingleConnectedScattering Θ = (∃ d : n → ℂ, Θ = diagonal d ∧ ∀ i, ‖d i‖ = 1) := by rfl

theorem isSingleConnectedScattering_iff [DecidableEq n] (Θ : Matrix n n ℂ) :
    IsSingleConnectedScattering Θ ↔ ∃ d : n → ℂ, Θ = diagonal d ∧ ∀ i, ‖d i‖ = 1 := by rfl

@[simp, grind =]
theorem isSingleConnectedScattering_diagonal_iff [DecidableEq n] (d : n → ℂ) :
    IsSingleConnectedScattering (diagonal d) ↔ ∀ i, ‖d i‖ = 1 := by
  refine ⟨fun ⟨d', hd', hnorm⟩ i ↦ ?_, fun h ↦ ⟨d, rfl, h⟩⟩
  have hdd : d i = d' i := by simpa using congr_fun (congr_fun hd' i) i
  rw [hdd]
  exact hnorm i

/-- Equivalence between `IsSingleConnectedScattering Θ` and membership in the canonical
diagonal unitary torus subgroup `TauCeti.unitaryTorus n`. -/
theorem isSingleConnectedScattering_iff_exists_mem_unitaryTorus [Fintype n] [DecidableEq n]
    (Θ : Matrix n n ℂ) :
    IsSingleConnectedScattering Θ ↔
      ∃ U ∈ TauCeti.unitaryTorus n, (U : Matrix n n ℂ) = Θ := by
  constructor
  · rintro ⟨d, rfl, hd⟩
    let z : n → Circle := fun i ↦ ⟨d i, mem_sphere_zero_iff_norm.mpr (hd i)⟩
    refine ⟨TauCeti.unitaryTorusHom n z, TauCeti.unitaryTorusHom_mem_unitaryTorus z, ?_⟩
    rw [TauCeti.coe_unitaryTorusHom]
  · rintro ⟨U, hU, rfl⟩
    obtain ⟨z, rfl⟩ := TauCeti.mem_unitaryTorus_iff_exists_unitaryTorusHom.mp hU
    rw [TauCeti.coe_unitaryTorusHom, isSingleConnectedScattering_diagonal_iff]
    intro i
    exact Circle.norm_coe (z i)

/-- Fully-connected BD-RIS scattering matrix constraint: `Θ` belongs to the canonical
complex symmetric unitary manifold `Matrix.complexSymmetricUnitarySet n` (`Θᵀ = Θ` and
`Θ ∈ unitaryGroup n ℂ`). -/
abbrev IsFullyConnectedScattering [Fintype n] [DecidableEq n] (Θ : Matrix n n ℂ) : Prop :=
  Θ ∈ Matrix.complexSymmetricUnitarySet n

theorem isFullyConnectedScattering_def [Fintype n] [DecidableEq n] (Θ : Matrix n n ℂ) :
    IsFullyConnectedScattering Θ = (Θ.IsSymm ∧ Θ ∈ unitaryGroup n ℂ) :=
  propext (Matrix.mem_complexSymmetricUnitarySet_iff_mem_unitaryGroup Θ)

theorem isFullyConnectedScattering_iff [Fintype n] [DecidableEq n] (Θ : Matrix n n ℂ) :
    IsFullyConnectedScattering Θ ↔ Θ.IsSymm ∧ Θ ∈ unitaryGroup n ℂ :=
  Matrix.mem_complexSymmetricUnitarySet_iff_mem_unitaryGroup Θ

/-- Group-connected BD-RIS scattering matrix constraint: `Θ` is block-diagonal (`blockDiagonal B`
on `m × g`, where `m` indexes intra-group ports and `g` indexes groups) with each group block
satisfying `IsFullyConnectedScattering`. -/
def IsGroupConnectedScattering [Fintype m] [DecidableEq g] [DecidableEq m]
    (Θ : Matrix (m × g) (m × g) ℂ) : Prop :=
  ∃ B : g → Matrix m m ℂ, Θ = blockDiagonal B ∧ ∀ k, IsFullyConnectedScattering (B k)

theorem isGroupConnectedScattering_def [Fintype m] [DecidableEq g] [DecidableEq m]
    (Θ : Matrix (m × g) (m × g) ℂ) :
    IsGroupConnectedScattering Θ =
      (∃ B : g → Matrix m m ℂ,
        Θ = blockDiagonal B ∧ ∀ k, IsFullyConnectedScattering (B k)) := by rfl

theorem isGroupConnectedScattering_iff [Fintype m] [DecidableEq g] [DecidableEq m]
    (Θ : Matrix (m × g) (m × g) ℂ) :
    IsGroupConnectedScattering Θ ↔
      ∃ B : g → Matrix m m ℂ,
        Θ = blockDiagonal B ∧ ∀ k, IsFullyConnectedScattering (B k) := by rfl

@[simp, grind =]
theorem isGroupConnectedScattering_blockDiagonal_iff [Fintype m] [DecidableEq g]
    [DecidableEq m] (B : g → Matrix m m ℂ) :
    IsGroupConnectedScattering (blockDiagonal B) ↔
      ∀ k, IsFullyConnectedScattering (B k) := by
  refine ⟨fun ⟨B', hB', hfc⟩ ↦ ?_, fun h ↦ ⟨B, rfl, h⟩⟩
  obtain rfl : B = B' := blockDiagonal_injective hB'
  exact hfc

private theorem star_mul_self_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    star z * z = 1 := by
  rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
    Complex.ofReal_one]

/-- Every single-connected scattering matrix is also a valid fully-connected scattering matrix. -/
theorem IsSingleConnectedScattering.isFullyConnectedScattering [Fintype n] [DecidableEq n]
    {Θ : Matrix n n ℂ} (hΘ : IsSingleConnectedScattering Θ) :
    IsFullyConnectedScattering Θ := by
  rw [isFullyConnectedScattering_iff]
  rcases hΘ with ⟨d, rfl, hd⟩
  refine ⟨isSymm_diagonal d, ?_⟩
  rw [mem_unitaryGroup_iff']
  change (diagonal d)ᴴ * diagonal d = 1
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]
  convert diagonal_one using 2
  ext i
  exact star_mul_self_eq_one_of_norm_eq_one (hd i)

/-- Every group-connected scattering matrix is also a valid fully-connected scattering matrix on
the product index type `m × g`. -/
theorem IsGroupConnectedScattering.isFullyConnectedScattering [Fintype g] [Fintype m]
    [DecidableEq g] [DecidableEq m] {Θ : Matrix (m × g) (m × g) ℂ}
    (hΘ : IsGroupConnectedScattering Θ) :
    IsFullyConnectedScattering Θ := by
  rw [isFullyConnectedScattering_iff]
  rcases hΘ with ⟨B, rfl, hB⟩
  simp only [isFullyConnectedScattering_iff] at hB
  refine ⟨(isSymm_blockDiagonal_iff B).mpr fun k ↦ (hB k).1, ?_⟩
  rw [mem_unitaryGroup_iff']
  change (blockDiagonal B)ᴴ * blockDiagonal B = 1
  rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  have hunit : (fun k ↦ (B k)ᴴ * B k) = (1 : g → Matrix m m ℂ) :=
    funext fun k ↦ mem_unitaryGroup_iff'.mp (hB k).2
  rw [hunit, blockDiagonal_one]

/-- Multiplying a single-connected scattering matrix by a global unit-modulus phase factor
`exp (I * φ)` preserves `IsSingleConnectedScattering`. -/
theorem IsSingleConnectedScattering.smul_exp_I [DecidableEq n] {Θ : Matrix n n ℂ}
    (hΘ : IsSingleConnectedScattering Θ) (φ : ℝ) :
    IsSingleConnectedScattering (Complex.exp (Complex.I * (φ : ℂ)) • Θ) := by
  rcases hΘ with ⟨d, rfl, hd⟩
  refine ⟨fun i ↦ Complex.exp (Complex.I * (φ : ℂ)) * d i, ?_, fun i ↦ ?_⟩
  · ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [diagonal_apply_ne _ h]
  · rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, hd i]

/-- Multiplying a fully-connected scattering matrix by a global unit-modulus phase factor
`exp (I * φ)` preserves `IsFullyConnectedScattering`. -/
theorem IsFullyConnectedScattering.smul_exp_I [Fintype n] [DecidableEq n] {Θ : Matrix n n ℂ}
    (hΘ : IsFullyConnectedScattering Θ) (φ : ℝ) :
    IsFullyConnectedScattering (Complex.exp (Complex.I * (φ : ℂ)) • Θ) := by
  rw [isFullyConnectedScattering_iff] at hΘ ⊢
  rcases hΘ with ⟨hsymm, hunit⟩
  refine ⟨hsymm.smul _, ?_⟩
  rw [mem_unitaryGroup_iff'] at hunit ⊢
  change (Complex.exp (Complex.I * (φ : ℂ)) • Θ)ᴴ * (Complex.exp (Complex.I * (φ : ℂ)) • Θ) = 1
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hexp : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  rw [star_mul_self_eq_one_of_norm_eq_one hexp, one_smul]
  exact hunit

/-- Multiplying a group-connected scattering matrix by a global unit-modulus phase factor
`exp (I * φ)` preserves `IsGroupConnectedScattering`. -/
theorem IsGroupConnectedScattering.smul_exp_I [Fintype m] [DecidableEq g] [DecidableEq m]
    {Θ : Matrix (m × g) (m × g) ℂ} (hΘ : IsGroupConnectedScattering Θ) (φ : ℝ) :
    IsGroupConnectedScattering (Complex.exp (Complex.I * (φ : ℂ)) • Θ) := by
  rcases hΘ with ⟨B, rfl, hB⟩
  rw [← blockDiagonal_smul]
  exact ⟨Complex.exp (Complex.I * (φ : ℂ)) • B, rfl, fun k ↦ (hB k).smul_exp_I φ⟩

/-- On a `1 × 1` index type `Unit`, a matrix is complex symmetric unitary if and only if its
single entry has unit modulus. -/
theorem isFullyConnectedScattering_unit_iff (Θ : Matrix Unit Unit ℂ) :
    IsFullyConnectedScattering Θ ↔ ‖Θ () ()‖ = 1 := by
  rw [isFullyConnectedScattering_iff]
  constructor
  · rintro ⟨_, hunit⟩
    rw [mem_unitaryGroup_iff'] at hunit
    have h11 : (Θᴴ * Θ) () () = (1 : Matrix Unit Unit ℂ) () () :=
      congr_fun (congr_fun hunit ()) ()
    change ∑ _ : Unit, star (Θ () ()) * Θ () () = 1 at h11
    rw [Fintype.univ_punit, Finset.sum_singleton] at h11
    have hnorm := congrArg norm h11
    rw [norm_mul, norm_star, norm_one] at hnorm
    nlinarith [norm_nonneg (Θ () ())]
  · intro hnorm
    refine ⟨by ext ⟨⟩ ⟨⟩; rfl, ?_⟩
    rw [mem_unitaryGroup_iff']
    ext ⟨⟩ ⟨⟩
    change ∑ _ : Unit, star (Θ () ()) * Θ () () = 1
    rw [Fintype.univ_punit, Finset.sum_singleton]
    exact star_mul_self_eq_one_of_norm_eq_one hnorm

/-- Group-connected architecture with a single group (`m × Unit`) is equivalent to the
fully-connected architecture on `m × Unit`. -/
@[simp, grind =]
theorem isGroupConnectedScattering_unit_right_iff [Fintype m] [DecidableEq m]
    (Θ : Matrix (m × Unit) (m × Unit) ℂ) :
    IsGroupConnectedScattering Θ ↔ IsFullyConnectedScattering Θ := by
  refine ⟨IsGroupConnectedScattering.isFullyConnectedScattering, fun hΘ ↦ ?_⟩
  rw [isFullyConnectedScattering_iff] at hΘ
  let B : Unit → Matrix m m ℂ := blockDiag Θ
  have hΘB : Θ = blockDiagonal B := by ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩; simp [B, blockDiag_apply]
  rw [hΘB]
  refine ⟨B, rfl, fun ⟨⟩ ↦ ?_⟩
  rw [isFullyConnectedScattering_iff]
  rcases hΘ with ⟨hsymm, hunit⟩
  refine ⟨by ext i j; simpa [B, blockDiag_apply] using congr_fun (congr_fun hsymm (i, ())) (j, ()),
    ?_⟩
  rw [mem_unitaryGroup_iff'] at hunit ⊢
  have hmul : blockDiagonal (fun k ↦ (B k)ᴴ * B k) =
      blockDiagonal (1 : Unit → Matrix m m ℂ) := by
    rw [blockDiagonal_mul, ← blockDiagonal_conjTranspose, ← hΘB, blockDiagonal_one]
    exact hunit
  exact congr_fun (blockDiagonal_injective hmul) ()

/-- Group-connected architecture with group size `1` (`Unit × g`) is equivalent to the
single-connected architecture on `Unit × g`. -/
@[simp, grind =]
theorem isGroupConnectedScattering_unit_left_iff [DecidableEq g]
    (Θ : Matrix (Unit × g) (Unit × g) ℂ) :
    IsGroupConnectedScattering Θ ↔ IsSingleConnectedScattering Θ := by
  constructor
  · rintro ⟨B, rfl, hB⟩
    refine ⟨fun p ↦ B p.2 () (), ?_,
      fun p ↦ (isFullyConnectedScattering_unit_iff (B p.2)).mp (hB p.2)⟩
    ext ⟨⟨⟩, k₁⟩ ⟨⟨⟩, k₂⟩
    by_cases h : k₁ = k₂
    · subst h; simp
    · simp [blockDiagonal_apply_ne _ _ _ h, Prod.mk.injEq, h]
  · rintro ⟨d, rfl, hd⟩
    let B : g → Matrix Unit Unit ℂ := fun k ↦ diagonal fun _ ↦ d ((), k)
    refine ⟨B, ?_, fun k ↦ ?_⟩
    · symm
      exact blockDiagonal_diagonal fun k _ ↦ d ((), k)
    · exact (isFullyConnectedScattering_unit_iff (B k)).mpr (by simpa [B] using hd ((), k))

end Architectures

/-! ### Reactance Network Parameterization -/

section ReactanceParameterization

variable {n g m : Type*}

/-- Passive multiport impedance network scattering matrix
`Θ = (ZI + Z0 • 1)⁻¹ * (ZI - Z0 • 1)` for impedance matrix `ZI : Matrix n n ℂ` and reference
impedance `Z0 : ℝ`. -/
noncomputable def impedanceScattering [Fintype n] [DecidableEq n] (Z0 : ℝ)
    (ZI : Matrix n n ℂ) : Matrix n n ℂ :=
  (ZI + (Z0 : ℂ) • 1)⁻¹ * (ZI - (Z0 : ℂ) • 1)

theorem impedanceScattering_def [Fintype n] [DecidableEq n] (Z0 : ℝ) (ZI : Matrix n n ℂ) :
    impedanceScattering Z0 ZI =
      (ZI + (Z0 : ℂ) • 1)⁻¹ * (ZI - (Z0 : ℂ) • 1) := by rfl

/-- Passive purely reactive impedance network scattering matrix
`Θ = (I • XI + Z0 • 1)⁻¹ * (I • XI - Z0 • 1)` for reactance matrix `XI : Matrix n n ℝ` and
reference impedance `Z0 : ℝ`. -/
noncomputable def reactanceScattering [Fintype n] [DecidableEq n] (Z0 : ℝ)
    (XI : Matrix n n ℝ) : Matrix n n ℂ :=
  (Complex.I • XI.map Complex.ofReal + (Z0 : ℂ) • 1)⁻¹ *
    (Complex.I • XI.map Complex.ofReal - (Z0 : ℂ) • 1)

theorem reactanceScattering_def [Fintype n] [DecidableEq n] (Z0 : ℝ) (XI : Matrix n n ℝ) :
    reactanceScattering Z0 XI =
      (Complex.I • XI.map Complex.ofReal + (Z0 : ℂ) • 1)⁻¹ *
        (Complex.I • XI.map Complex.ofReal - (Z0 : ℂ) • 1) := by rfl

/-- Purely reactive scattering matrix `reactanceScattering Z0 XI` equals `impedanceScattering`
evaluated on the purely reactive impedance matrix `I • XI`. -/
theorem reactanceScattering_eq_impedanceScattering [Fintype n] [DecidableEq n] (Z0 : ℝ)
    (XI : Matrix n n ℝ) :
    reactanceScattering Z0 XI =
      impedanceScattering Z0 (Complex.I • XI.map Complex.ofReal) := by
  rfl

private theorem map_ofReal_transpose (M : Matrix n n ℝ) :
    (Mᵀ).map Complex.ofReal = (M.map Complex.ofReal)ᵀ := by ext i j; rfl

private theorem map_ofReal_one [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofReal = (1 : Matrix n n ℂ) := by
  ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]

private theorem map_ofReal_mul [Fintype n] (A B : Matrix n n ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private theorem map_ofReal_diagonal [DecidableEq n] (d : n → ℝ) :
    (diagonal d).map Complex.ofReal = diagonal (fun i ↦ (d i : ℂ)) := by
  ext i j; by_cases h : i = j <;> simp [h]

private theorem conjTranspose_map_ofReal_of_isSymm {XI : Matrix n n ℝ} (hX : XI.IsSymm) :
    (XI.map Complex.ofReal)ᴴ = XI.map Complex.ofReal := by
  ext i j; simp [conjTranspose_apply, hX.apply i j]

private theorem mem_orthogonalGroup_mul [Fintype n] [DecidableEq n] {V : Matrix n n ℝ}
    (hV : V ∈ orthogonalGroup n ℝ) : V * Vᵀ = 1 := mem_unitaryGroup_iff.mp hV

private theorem mem_orthogonalGroup_mul' [Fintype n] [DecidableEq n] {V : Matrix n n ℝ}
    (hV : V ∈ orthogonalGroup n ℝ) : Vᵀ * V = 1 := mem_unitaryGroup_iff'.mp hV

/-- For any real symmetric reactance matrix `XI` and nonzero reference impedance `Z0 ≠ 0`, the
denominator `I • XI + Z0 • 1` has invertible determinant. -/
theorem isUnit_det_reactanceScattering_denom [Fintype n] [DecidableEq n] {Z0 : ℝ}
    (hZ0 : Z0 ≠ 0) {XI : Matrix n n ℝ} (hX : XI.IsSymm) :
    IsUnit (Complex.I • XI.map Complex.ofReal + (Z0 : ℂ) • (1 : Matrix n n ℂ)).det := by
  set Xc : Matrix n n ℂ := XI.map Complex.ofReal
  set A : Matrix n n ℂ := Complex.I • Xc + (Z0 : ℂ) • 1
  rw [isUnit_iff_ne_zero]
  intro hdet
  rcases (exists_mulVec_eq_zero_iff (M := A)).mpr hdet with ⟨v, hv_ne, hAv⟩
  have hXcH : Xcᴴ = Xc := conjTranspose_map_ofReal_of_isSymm hX
  have hquad_real : star (star v ⬝ᵥ (Xc *ᵥ v)) = star v ⬝ᵥ (Xc *ᵥ v) := by
    calc
      star (star v ⬝ᵥ (Xc *ᵥ v)) = star (Xc *ᵥ v) ⬝ᵥ v := by rw [star_dotProduct, star_star]
      _ = (star v ᵥ* Xc) ⬝ᵥ v := by rw [star_mulVec, hXcH]
      _ = star v ⬝ᵥ (Xc *ᵥ v) := (dotProduct_mulVec (star v) Xc v).symm
  have him : (star v ⬝ᵥ (Xc *ᵥ v)).im = 0 := Complex.conj_eq_iff_im.mp hquad_real
  have hdot : star v ⬝ᵥ (A *ᵥ v) =
      Complex.I * (star v ⬝ᵥ (Xc *ᵥ v)) + (Z0 : ℂ) * (star v ⬝ᵥ v) := by
    simp [A, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
  rw [hAv, dotProduct_zero] at hdot
  have hre := congrArg Complex.re hdot.symm
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    him, sub_zero, Complex.ofReal_re, Complex.ofReal_im, zero_add, Complex.zero_re] at hre
  have hvv_re : (star v ⬝ᵥ v).re = 0 := (mul_eq_zero.mp hre).resolve_left hZ0
  have hsum : ∑ i : n, Complex.normSq (v i) = 0 := by
    have h1 : (star v ⬝ᵥ v).re = ∑ i : n, Complex.normSq (v i) := by
      simp [dotProduct, Complex.normSq_apply]
    linarith
  refine hv_ne (funext fun i ↦ Complex.normSq_eq_zero.mp ?_)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Complex.normSq_nonneg (v j)).mp hsum i
    (Finset.mem_univ i)

/-- Exact Cayley identity linking `reactanceScattering Z0 XI` to the canonical Cayley transform
`Matrix.cayley` for any nonzero reference impedance `Z0 ≠ 0` and real matrix `XI`:
`reactanceScattering Z0 XI = -Matrix.cayley (((-Z0⁻¹ : ℝ) • XI).map Complex.ofReal)`. -/
theorem reactanceScattering_eq_neg_cayley [Fintype n] [DecidableEq n] {Z0 : ℝ} (hZ0 : Z0 ≠ 0)
    (XI : Matrix n n ℝ) :
    reactanceScattering Z0 XI =
      -Matrix.cayley (((-Z0⁻¹ : ℝ) • XI).map Complex.ofReal) := by
  set Xc : Matrix n n ℂ := XI.map Complex.ofReal
  set A : Matrix n n ℂ := ((-Z0⁻¹ : ℝ) • XI).map Complex.ofReal
  set M : Matrix n n ℂ := Complex.I • Xc + (Z0 : ℂ) • 1
  set N : Matrix n n ℂ := Complex.I • Xc - (Z0 : ℂ) • 1
  have hc : (Z0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ0
  have hA : A = (-(Z0 : ℂ)⁻¹) • Xc := by ext i j; simp [A, Xc]
  have hM_eq : (1 - Complex.I • A) = (Z0 : ℂ)⁻¹ • M := by
    dsimp only [M]
    rw [hA, smul_smul, mul_neg, neg_smul, sub_neg_eq_add, smul_add, smul_smul, smul_smul,
      inv_mul_cancel₀ hc, one_smul, mul_comm Complex.I, add_comm]
  have hN_eq : -(1 + Complex.I • A) = (Z0 : ℂ)⁻¹ • N := by
    dsimp only [N]
    rw [hA, smul_smul, mul_neg, neg_smul, ← sub_eq_add_neg, neg_sub, smul_sub, smul_smul,
      smul_smul, inv_mul_cancel₀ hc, one_smul, mul_comm Complex.I]
  have hinv_smul : ((Z0 : ℂ)⁻¹ • M)⁻¹ = (Z0 : ℂ) • M⁻¹ := by
    by_cases hdet : IsUnit M.det
    · refine inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
        mul_nonsing_inv M hdet]
    · have hdet_smul : ¬IsUnit ((Z0 : ℂ)⁻¹ • M).det := by
        rw [Matrix.det_smul]
        intro h
        apply hdet
        have h1 : (Z0 : ℂ)⁻¹ ^ Fintype.card n * M.det ≠ 0 := isUnit_iff_ne_zero.mp h
        exact isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp h1).2
      rw [Matrix.inv_def M, Matrix.inv_def ((Z0 : ℂ)⁻¹ • M), Ring.inverse_non_unit _ hdet,
        Ring.inverse_non_unit _ hdet_smul, zero_smul, zero_smul, smul_zero]
  rw [reactanceScattering_def, Matrix.cayley_eq_inv_mul, ← Matrix.mul_neg, hM_eq, hN_eq,
    hinv_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- For any real symmetric reactance matrix `XI` and nonzero reference impedance `Z0 ≠ 0`, the
reactance scattering matrix `reactanceScattering Z0 XI` is complex symmetric and unitary. -/
theorem isFullyConnectedScattering_reactanceScattering [Fintype n] [DecidableEq n] {Z0 : ℝ}
    (hZ0 : Z0 ≠ 0) {XI : Matrix n n ℝ} (hX : XI.IsSymm) :
    IsFullyConnectedScattering (reactanceScattering Z0 XI) := by
  rw [reactanceScattering_eq_neg_cayley hZ0]
  exact Matrix.neg_cayley_ofReal_mem_complexSymmetricUnitarySet (hX.smul _)

private theorem complex_I_mul_ofReal_add_ne_zero {Z0 : ℝ} (hZ0 : Z0 ≠ 0) (x : ℝ) :
    Complex.I * (x : ℂ) + (Z0 : ℂ) ≠ 0 :=
  fun h ↦ hZ0 (by simpa using congrArg Complex.re h)

/-- Every single-port reactance reflection coefficient `(I * x - Z0) / (I * x + Z0)` with
`Z0 ≠ 0` has unit modulus. -/
theorem norm_reactanceReflectionCoeff {Z0 : ℝ} (hZ0 : Z0 ≠ 0) (x : ℝ) :
    ‖(Complex.I * (x : ℂ) - (Z0 : ℂ)) / (Complex.I * (x : ℂ) + (Z0 : ℂ))‖ = 1 := by
  have hne : Complex.I * (x : ℂ) + (Z0 : ℂ) ≠ 0 := complex_I_mul_ofReal_add_ne_zero hZ0 x
  have hnum : Complex.I * (x : ℂ) - (Z0 : ℂ) = -star (Complex.I * (x : ℂ) + (Z0 : ℂ)) := by
    simp; ring
  rw [norm_div, hnum, norm_neg, norm_star]
  exact div_self (norm_ne_zero_iff.mpr hne)

/-- For an orthogonal matrix `V ∈ orthogonalGroup n ℝ`, the spectral reactance matrix
`V * diagonal lam * Vᵀ` transforms under `reactanceScattering` into
`V * diagonal (fun i ↦ (I * lam i - Z0) / (I * lam i + Z0)) * Vᵀ`. -/
theorem reactanceScattering_orthogonal_conj_diagonal [Fintype n] [DecidableEq n] {Z0 : ℝ}
    (hZ0 : Z0 ≠ 0) {V : Matrix n n ℝ} (hV : V ∈ orthogonalGroup n ℝ) (lam : n → ℝ) :
    reactanceScattering Z0 (V * diagonal lam * Vᵀ) =
      V.map Complex.ofReal *
        diagonal (fun i ↦
          (Complex.I * (lam i : ℂ) - (Z0 : ℂ)) / (Complex.I * (lam i : ℂ) + (Z0 : ℂ))) *
        (V.map Complex.ofReal)ᵀ := by
  set Vc : Matrix n n ℂ := V.map Complex.ofReal
  have hVc_mul : Vc * Vcᵀ = 1 := by
    rw [← map_ofReal_transpose, ← map_ofReal_mul, mem_orthogonalGroup_mul hV, map_ofReal_one]
  have hVc_mul' : Vcᵀ * Vc = 1 := by
    rw [← map_ofReal_transpose, ← map_ofReal_mul, mem_orthogonalGroup_mul' hV, map_ofReal_one]
  set dPlus : n → ℂ := fun i ↦ Complex.I * (lam i : ℂ) + (Z0 : ℂ)
  set dMinus : n → ℂ := fun i ↦ Complex.I * (lam i : ℂ) - (Z0 : ℂ)
  have hXmap : (V * diagonal lam * Vᵀ).map Complex.ofReal =
      Vc * diagonal (fun i ↦ (lam i : ℂ)) * Vcᵀ := by
    rw [map_ofReal_mul, map_ofReal_mul, map_ofReal_diagonal, map_ofReal_transpose]
  have hA_eq : Complex.I • (V * diagonal lam * Vᵀ).map Complex.ofReal + (Z0 : ℂ) • 1 =
      Vc * diagonal dPlus * Vcᵀ := by
    rw [hXmap, ← hVc_mul]
    have hdiag : Complex.I • diagonal (fun i ↦ (lam i : ℂ)) + (Z0 : ℂ) • (1 : Matrix n n ℂ) =
        diagonal dPlus := by
      ext i j; by_cases h : i = j
      · subst h; simp [dPlus]
      · simp [diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    calc
      Complex.I • (Vc * diagonal (fun i ↦ (lam i : ℂ)) * Vcᵀ) + (Z0 : ℂ) • (Vc * Vcᵀ)
        = Vc * (Complex.I • diagonal (fun i ↦ (lam i : ℂ)) + (Z0 : ℂ) • 1) * Vcᵀ := by
          simp [Matrix.mul_add, Matrix.add_mul]
      _ = Vc * diagonal dPlus * Vcᵀ := by rw [hdiag]
  have hB_eq : Complex.I • (V * diagonal lam * Vᵀ).map Complex.ofReal - (Z0 : ℂ) • 1 =
      Vc * diagonal dMinus * Vcᵀ := by
    rw [hXmap, ← hVc_mul]
    have hdiag : Complex.I • diagonal (fun i ↦ (lam i : ℂ)) - (Z0 : ℂ) • (1 : Matrix n n ℂ) =
        diagonal dMinus := by
      ext i j; by_cases h : i = j
      · subst h; simp [dMinus]
      · simp [diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    calc
      Complex.I • (Vc * diagonal (fun i ↦ (lam i : ℂ)) * Vcᵀ) - (Z0 : ℂ) • (Vc * Vcᵀ)
        = Vc * (Complex.I • diagonal (fun i ↦ (lam i : ℂ)) - (Z0 : ℂ) • 1) * Vcᵀ := by
          simp [Matrix.mul_sub, Matrix.sub_mul]
      _ = Vc * diagonal dMinus * Vcᵀ := by rw [hdiag]
  have hA_inv : (Vc * diagonal dPlus * Vcᵀ)⁻¹ = Vc * diagonal (fun i ↦ (dPlus i)⁻¹) * Vcᵀ := by
    refine inv_eq_right_inv ?_
    have hmid : (Vc * diagonal dPlus * Vcᵀ) * (Vc * diagonal (fun i ↦ (dPlus i)⁻¹) * Vcᵀ) =
        Vc * (diagonal dPlus * (Vcᵀ * Vc) * diagonal (fun i ↦ (dPlus i)⁻¹)) * Vcᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hmid, hVc_mul', Matrix.mul_one, diagonal_mul_diagonal]
    have hd : (fun i ↦ dPlus i * (dPlus i)⁻¹) = fun _ ↦ (1 : ℂ) :=
      funext fun i ↦ mul_inv_cancel₀ (complex_I_mul_ofReal_add_ne_zero hZ0 (lam i))
    rw [hd, diagonal_one, Matrix.mul_one, hVc_mul]
  rw [reactanceScattering_def, hA_eq, hB_eq, hA_inv]
  have hprod : (Vc * diagonal (fun i ↦ (dPlus i)⁻¹) * Vcᵀ) * (Vc * diagonal dMinus * Vcᵀ) =
      Vc * (diagonal (fun i ↦ (dPlus i)⁻¹) * (Vcᵀ * Vc) * diagonal dMinus) * Vcᵀ := by
    simp only [Matrix.mul_assoc]
  rw [hprod, hVc_mul', Matrix.mul_one, diagonal_mul_diagonal]
  have hdiv : (fun i ↦ (dPlus i)⁻¹ * dMinus i) = fun i ↦ dMinus i / dPlus i :=
    funext fun i ↦ inv_mul_eq_div (dPlus i) (dMinus i)
  rw [hdiv]

/-- A diagonal reactance matrix `diagonal X` transforms under `reactanceScattering` into the
diagonal reflection matrix `diagonal (fun i ↦ (I * X i - Z0) / (I * X i + Z0))`. -/
@[simp, grind =]
theorem reactanceScattering_diagonal [Fintype n] [DecidableEq n] {Z0 : ℝ} (hZ0 : Z0 ≠ 0)
    (X : n → ℝ) :
    reactanceScattering Z0 (diagonal X) =
      diagonal (fun i ↦
        (Complex.I * (X i : ℂ) - (Z0 : ℂ)) / (Complex.I * (X i : ℂ) + (Z0 : ℂ))) := by
  have h := reactanceScattering_orthogonal_conj_diagonal hZ0 (one_mem (orthogonalGroup n ℝ)) X
  simpa [map_ofReal_one] using h

/-- For any diagonal reactance vector `X : n → ℝ` and nonzero reference impedance `Z0 ≠ 0`,
`reactanceScattering Z0 (diagonal X)` satisfies `IsSingleConnectedScattering`. -/
theorem isSingleConnectedScattering_reactanceScattering [Fintype n] [DecidableEq n] {Z0 : ℝ}
    (hZ0 : Z0 ≠ 0) (X : n → ℝ) :
    IsSingleConnectedScattering (reactanceScattering Z0 (diagonal X)) := by
  rw [reactanceScattering_diagonal hZ0 X, isSingleConnectedScattering_diagonal_iff]
  exact fun i ↦ norm_reactanceReflectionCoeff hZ0 (X i)

/-- For a family of symmetric reactance blocks `X : g → Matrix m m ℝ` and `Z0 ≠ 0`,
`reactanceScattering` commutes with `blockDiagonal`. -/
@[simp, grind =]
theorem reactanceScattering_blockDiagonal [Fintype g] [DecidableEq g] [Fintype m]
    [DecidableEq m] {Z0 : ℝ} (hZ0 : Z0 ≠ 0) {X : g → Matrix m m ℝ}
    (hX : ∀ k, (X k).IsSymm) :
    reactanceScattering Z0 (blockDiagonal X) =
      blockDiagonal (fun k ↦ reactanceScattering Z0 (X k)) := by
  rw [reactanceScattering_def]
  have hmap : (blockDiagonal X).map Complex.ofReal =
      blockDiagonal (fun k ↦ (X k).map Complex.ofReal) :=
    blockDiagonal_map X Complex.ofReal Complex.ofReal_zero
  have h1 : (1 : Matrix (m × g) (m × g) ℂ) =
      blockDiagonal (1 : g → Matrix m m ℂ) := blockDiagonal_one.symm
  rw [hmap, h1, ← blockDiagonal_smul, ← blockDiagonal_smul, ← blockDiagonal_add,
    ← blockDiagonal_sub,
    blockDiagonal_inv _ (fun k ↦ by
      simpa using isUnit_det_reactanceScattering_denom hZ0 (hX k)),
    ← blockDiagonal_mul]
  rfl

/-- For a family of symmetric reactance blocks `X : g → Matrix m m ℝ` and `Z0 ≠ 0`,
`reactanceScattering Z0 (blockDiagonal X)` satisfies `IsGroupConnectedScattering`. -/
theorem isGroupConnectedScattering_reactanceScattering [Fintype g] [DecidableEq g] [Fintype m]
    [DecidableEq m] {Z0 : ℝ} (hZ0 : Z0 ≠ 0) {X : g → Matrix m m ℝ}
    (hX : ∀ k, (X k).IsSymm) :
    IsGroupConnectedScattering (reactanceScattering Z0 (blockDiagonal X)) := by
  rw [reactanceScattering_blockDiagonal hZ0 hX,
    isGroupConnectedScattering_blockDiagonal_iff]
  exact fun k ↦ isFullyConnectedScattering_reactanceScattering hZ0 (hX k)

end ReactanceParameterization

end Papers.arxiv_2211_06117
