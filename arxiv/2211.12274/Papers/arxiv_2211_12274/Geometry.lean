module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Cazeaux, Drake Clark, Rebecca Engelke,
   Philip Kim, Mitchell Luskin, "Relaxation and domain wall structure of bilayer moire systems",
   arXiv:2211.12274 (v2), https://arxiv.org/abs/2211.12274. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometry and Disregistry of Bilayer Moiré Systems (`arXiv:2211.12274v2`)

Formalization of Sections 2.1 and 2.2 of Cazeaux, Clark, Engelke, Kim, and Luskin,
"Relaxation and domain wall structure of bilayer moiré systems" (`arXiv:2211.12274v2`),
under standard Lean axioms.

## Main declarations

* `rot2D`, `rotNegHalfPi`: planar rotations $R_\phi$ and quarter-turn $J = R_{-\pi/2}$, with
  group laws, determinant, inverse, $J^2 = -I$, and commutativity.
* `latticeSubgroup`, `unitCell`, `LatticeTorus`, `latticeTorusEquivUnitTorus`: Bravais lattice
  $\mathcal{R} = A\mathbb{Z}^2$, unit cell $\Gamma = A[0,1)^2$, quotient torus
  $\mathbb{R}^2 / A\mathbb{Z}^2$, and canonical equivalence with $(\mathbb{R}/\mathbb{Z})^2$.
* `grapheneLatticeMatrix`: graphene fundamental matrix, determinant $\frac{\sqrt{3}}{2} a_0^2$,
  and invertibility for $a_0 \neq 0$.
* `disregistryLin12`, `disregistryLin21`, `disregistry12`, `disregistry21`, `moireMatrix`,
  `moireToTorus2Equiv`, `moireToTorus1Equiv`, `curl2D`, `twistedLayer1`, `twistedLayer2`,
  `IsLatticePeriodic`: bilayer disregistry maps, congruence identity, moiré matrix
  $A_{\mathcal{M}}$, torus isomorphisms and their unit-torus actions ($\pm\mathrm{id}$),
  unit-cell shift remark and boundary counterexample, twisted scalar curls $\pm 2\sin\theta$,
  and Bravais lattice periodicity.

## Source correspondence

* Section 2.1 (Eq. (1)): `grapheneLatticeMatrix`, `latticeSubgroup`, `unitCell`, `LatticeTorus`,
  `latticeTorusEquivUnitTorus`, `IsLatticePeriodic`, `twistedLayer1`, `twistedLayer2`, `rot2D`.
* Section 2.2 (Eq. (3)--(4), Remarks 2.1--2.3): `disregistryLin12`, `disregistryLin21`,
  `disregistry12`, `disregistry21`, `disregistryLin12_add_conj_disregistryLin21`, `moireMatrix`,
  `disregistryLin12_moireLattice_mem`, `moireToTorus2Equiv`, `moireToTorus1Equiv`,
  `unitTorus_moireToTorus2Equiv_apply`, `unitTorus_moireToTorus1Equiv_apply`,
  `unitTorus_moireToTorus2Equiv_ne_moireToTorus1Equiv`, `mk_disregistryLin12_add_shift_eq`,
  `disregistryLin12_add_shift_mem_unitCell`, `disregistryLin12_zero_add_shift_not_mem_unitCell`,
  `curl2D`, `curl2D_twistedDisregistry12`, `curl2D_twistedDisregistry21`.

## Formalization Notes

* In `Revision.tex` Section 2.2 Remark 2.2 (`Revision.tex:235--240`), with half-open cells
  $\Gamma_{\mathcal{M}} = A_{\mathcal{M}}[0,1)^2$ and $\Gamma_2 = A_2[0,1)^2$, the shifted map
  $\mathbf{x} \mapsto (I - A_2 A_1^{-1})\mathbf{x} + A_2(\mathbf{e}_1 + \mathbf{e}_2)$ sends
  $A_{\mathcal{M}}\mathbf{s}$ to $A_2(1 - s_1, 1 - s_2)$, so it maps the open cell
  $A_{\mathcal{M}}(0,1)^2$ into $\Gamma_2$ (`disregistryLin12_add_shift_mem_unitCell`) and agrees
  modulo $A_2\mathbb{Z}^2$ everywhere (`mk_disregistryLin12_add_shift_eq`), but on boundary points
  with $s_i = 0$ (such as $\mathbf{0} \in \Gamma_{\mathcal{M}}$) it lands in $A_2(0,1]^2 \setminus
  \Gamma_2$ (`disregistryLin12_zero_add_shift_not_mem_unitCell`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_12274

/-! ### Planar Rotations and Quarter-Turn -/

/-- Counterclockwise 2D rotation matrix $R_\phi$ by angle $\phi \in \mathbb{R}$. -/
@[expose] def rot2D (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ]

/-- Definitional unfolding of `rot2D`. -/
theorem rot2D_def (φ : ℝ) :
    rot2D φ = !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] :=
  rfl

/-- Top-left entry $(R_\phi)_{00} = \cos\phi$. -/
@[simp] theorem rot2D_apply_zero_zero (φ : ℝ) : rot2D φ 0 0 = Real.cos φ := rfl

/-- Top-right entry $(R_\phi)_{01} = -\sin\phi$. -/
@[simp] theorem rot2D_apply_zero_one (φ : ℝ) : rot2D φ 0 1 = -Real.sin φ := rfl

/-- Bottom-left entry $(R_\phi)_{10} = \sin\phi$. -/
@[simp] theorem rot2D_apply_one_zero (φ : ℝ) : rot2D φ 1 0 = Real.sin φ := rfl

/-- Bottom-right entry $(R_\phi)_{11} = \cos\phi$. -/
@[simp] theorem rot2D_apply_one_one (φ : ℝ) : rot2D φ 1 1 = Real.cos φ := rfl

/-- Quarter-turn matrix $J = R_{-\pi/2}$. -/
@[expose] def rotNegHalfPi : Matrix (Fin 2) (Fin 2) ℝ :=
  rot2D (-Real.pi / 2)

/-- Definitional unfolding of `rotNegHalfPi`. -/
theorem rotNegHalfPi_def : rotNegHalfPi = rot2D (-Real.pi / 2) := rfl

/-- Explicit matrix form of $J = R_{-\pi/2} = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. -/
theorem rotNegHalfPi_eq : rotNegHalfPi = !![0, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotNegHalfPi, neg_div]

/-- Top-left entry $J_{00} = 0$. -/
@[simp] theorem rotNegHalfPi_apply_zero_zero : rotNegHalfPi 0 0 = 0 := by
  rw [rotNegHalfPi_eq]; rfl

/-- Top-right entry $J_{01} = 1$. -/
@[simp] theorem rotNegHalfPi_apply_zero_one : rotNegHalfPi 0 1 = 1 := by
  rw [rotNegHalfPi_eq]; rfl

/-- Bottom-left entry $J_{10} = -1$. -/
@[simp] theorem rotNegHalfPi_apply_one_zero : rotNegHalfPi 1 0 = -1 := by
  rw [rotNegHalfPi_eq]; rfl

/-- Bottom-right entry $J_{11} = 0$. -/
@[simp] theorem rotNegHalfPi_apply_one_one : rotNegHalfPi 1 1 = 0 := by
  rw [rotNegHalfPi_eq]; rfl

/-- Rotation by angle $0$ is the identity matrix. -/
@[simp] theorem rot2D_zero : rot2D 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Group homomorphism law $R_{\phi + \psi} = R_\phi R_\psi$. -/
theorem rot2D_add (φ ψ : ℝ) : rot2D (φ + ψ) = rot2D φ * rot2D ψ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Determinant of a 2D rotation matrix is $1$. -/
@[simp] theorem det_rot2D (φ : ℝ) : (rot2D φ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rot2D_apply_zero_zero, rot2D_apply_one_one, rot2D_apply_zero_one,
    rot2D_apply_one_zero, neg_mul, sub_neg_eq_add]
  simp [← sq]

/-- Determinant of a 2D rotation matrix is nonzero. -/
theorem det_rot2D_ne_zero (φ : ℝ) : (rot2D φ).det ≠ 0 := by
  rw [det_rot2D]
  exact one_ne_zero

/-- Every 2D rotation matrix is a unit in $M_2(\mathbb{R})$. -/
theorem isUnit_rot2D (φ : ℝ) : IsUnit (rot2D φ) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_rot2D_ne_zero φ))

/-- Inverse of $R_\phi$ is $R_{-\phi}$. -/
@[simp] theorem inv_rot2D (φ : ℝ) : (rot2D φ)⁻¹ = rot2D (-φ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← rot2D_add, add_neg_cancel, rot2D_zero]

/-- Rotation by $-\phi$ equals the matrix inverse $R_\phi^{-1}$. -/
theorem rot2D_neg (φ : ℝ) : rot2D (-φ) = (rot2D φ)⁻¹ :=
  (inv_rot2D φ).symm

/-- Subtraction law $R_{\phi - \psi} = R_\phi R_\psi^{-1}$. -/
theorem rot2D_sub (φ ψ : ℝ) : rot2D (φ - ψ) = rot2D φ * (rot2D ψ)⁻¹ := by
  rw [sub_eq_add_neg, rot2D_add, inv_rot2D]

/-- Product identity $J^2 = -I$ for $J = R_{-\pi/2}$. -/
theorem rotNegHalfPi_mul_self : rotNegHalfPi * rotNegHalfPi = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Square identity $J^2 = -I$ for $J = R_{-\pi/2}$. -/
theorem rotNegHalfPi_sq : rotNegHalfPi ^ 2 = -1 := by
  rw [sq, rotNegHalfPi_mul_self]

/-- Every 2D rotation matrix commutes with $J = R_{-\pi/2}$. -/
theorem rot2D_mul_rotNegHalfPi (φ : ℝ) :
    rot2D φ * rotNegHalfPi = rotNegHalfPi * rot2D φ := by
  rw [rotNegHalfPi, ← rot2D_add, ← rot2D_add, add_comm]

/-- Commutativity of $R_\phi$ and $J = R_{-\pi/2}$. -/
theorem rot2D_comm_rotNegHalfPi (φ : ℝ) : Commute (rot2D φ) rotNegHalfPi :=
  rot2D_mul_rotNegHalfPi φ

/-! ### Bravais Lattices, Unit Cells, and Quotient Tori -/

/-- Bravais lattice $\mathcal{R} = A\mathbb{Z}^2$ generated by fundamental matrix $A$. -/
@[expose] def latticeSubgroup (A : Matrix (Fin 2) (Fin 2) ℝ) : AddSubgroup (Fin 2 → ℝ) :=
  AddMonoidHom.range
    { toFun := fun n : Fin 2 → ℤ ↦ A.mulVec (fun i ↦ (n i : ℝ))
      map_zero' := by
        have h0 : (fun i : Fin 2 ↦ (((0 : Fin 2 → ℤ) i : ℤ) : ℝ)) = 0 := by ext; simp
        rw [h0, Matrix.mulVec_zero]
      map_add' := fun m n ↦ by
        have h : (fun i : Fin 2 ↦ ((m + n) i : ℝ)) =
            (fun i ↦ (m i : ℝ)) + (fun i ↦ (n i : ℝ)) := by ext i; simp
        rw [h, Matrix.mulVec_add] }

/-- Membership characterization for `latticeSubgroup A`. -/
@[simp] theorem mem_latticeSubgroup (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    x ∈ latticeSubgroup A ↔ ∃ n : Fin 2 → ℤ, A.mulVec (fun i ↦ (n i : ℝ)) = x :=
  AddMonoidHom.mem_range

/-- Every integer linear combination of columns of $A$ lies in `latticeSubgroup A`. -/
theorem mulVec_intCast_mem_latticeSubgroup (A : Matrix (Fin 2) (Fin 2) ℝ) (n : Fin 2 → ℤ) :
    A.mulVec (fun i ↦ (n i : ℝ)) ∈ latticeSubgroup A :=
  (mem_latticeSubgroup A _).mpr ⟨n, rfl⟩

/-- When $\det A \neq 0$, a vector $x$ lies in `latticeSubgroup A` iff $A^{-1} x$ has integer
entries. -/
theorem mem_latticeSubgroup_iff_inv {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0)
    (x : Fin 2 → ℝ) :
    x ∈ latticeSubgroup A ↔ ∃ n : Fin 2 → ℤ, (fun i ↦ (n i : ℝ)) = A⁻¹.mulVec x := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  rw [mem_latticeSubgroup]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hu, Matrix.one_mulVec]⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hn, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec]⟩

/-- Half-open fundamental unit cell $\Gamma = A[0,1)^2$ of the Bravais lattice. -/
@[expose] def unitCell (A : Matrix (Fin 2) (Fin 2) ℝ) : Set (Fin 2 → ℝ) :=
  {x | ∃ s : Fin 2 → ℝ, (∀ i, 0 ≤ s i ∧ s i < 1) ∧ x = A.mulVec s}

/-- Definitional unfolding of `unitCell`. -/
theorem unitCell_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    unitCell A = {x | ∃ s : Fin 2 → ℝ, (∀ i, 0 ≤ s i ∧ s i < 1) ∧ x = A.mulVec s} :=
  rfl

/-- Membership characterization for `unitCell A`. -/
@[simp] theorem mem_unitCell (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    x ∈ unitCell A ↔ ∃ s : Fin 2 → ℝ, (∀ i, 0 ≤ s i ∧ s i < 1) ∧ x = A.mulVec s :=
  Iff.rfl

/-- Image of $[0,1)^2$ under $A$ lies in `unitCell A`. -/
theorem mulVec_mem_unitCell (A : Matrix (Fin 2) (Fin 2) ℝ) {s : Fin 2 → ℝ}
    (hs : ∀ i, 0 ≤ s i ∧ s i < 1) : A.mulVec s ∈ unitCell A :=
  ⟨s, hs, rfl⟩

/-- When $\det A \neq 0$, $x \in \mathrm{unitCell}\, A$ iff $A^{-1} x \in [0, 1)^2$. -/
theorem mem_unitCell_iff_inv {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) (x : Fin 2 → ℝ) :
    x ∈ unitCell A ↔ ∀ i, 0 ≤ A⁻¹.mulVec x i ∧ A⁻¹.mulVec x i < 1 := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  constructor
  · rintro ⟨s, hs, rfl⟩
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hu, Matrix.one_mulVec]
  · intro hx
    exact ⟨A⁻¹.mulVec x, hx,
      by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec]⟩

/-- Quotient torus $\mathbb{R}^2 / A\mathbb{Z}^2$ associated with fundamental matrix $A$. -/
abbrev LatticeTorus (A : Matrix (Fin 2) (Fin 2) ℝ) :=
  (Fin 2 → ℝ) ⧸ latticeSubgroup A

/-- Canonical additive equivalence $\mathbb{R}^2 / A\mathbb{Z}^2 \simeq^+ (\mathbb{R}/\mathbb{Z})^2$
for any nonsingular fundamental matrix $A$. -/
@[expose] def latticeTorusEquivUnitTorus (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0) :
    LatticeTorus A ≃+ UnitAddTorus (Fin 2) :=
  let toUnit : (Fin 2 → ℝ) →+ UnitAddTorus (Fin 2) :=
    { toFun := fun x i ↦ (A⁻¹.mulVec x i : UnitAddCircle)
      map_zero' := by ext i; simp
      map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add] }
  let toHom := QuotientAddGroup.lift (latticeSubgroup A) toUnit
    (by
      intro x hx
      rw [AddMonoidHom.mem_ker]
      obtain ⟨n, hn⟩ := (mem_latticeSubgroup_iff_inv hA x).mp hx
      ext i
      change (A⁻¹.mulVec x i : UnitAddCircle) = 0
      rw [← hn]
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n i, zsmul_one (n i)⟩)
  let coordHom : Fin 2 → UnitAddCircle →+ LatticeTorus A := fun i ↦
    QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℝ))
      { toFun := fun r ↦ QuotientAddGroup.mk (A.mulVec (Pi.single i r))
        map_zero' := by simp
        map_add' := fun r s ↦ by rw [Pi.single_add, Matrix.mulVec_add, QuotientAddGroup.mk_add] }
      (by
        refine AddSubgroup.zmultiples_le.mpr ?_
        rw [AddMonoidHom.mem_ker]
        change QuotientAddGroup.mk (A.mulVec (Pi.single i (1 : ℝ))) = 0
        rw [QuotientAddGroup.eq_zero_iff, mem_latticeSubgroup]
        refine ⟨Pi.single i 1, ?_⟩
        congr 1; ext j; by_cases hj : j = i <;> simp [hj])
  let invHom : UnitAddTorus (Fin 2) →+ LatticeTorus A :=
    { toFun := fun y ↦ ∑ i : Fin 2, coordHom i (y i)
      map_zero' := by simp
      map_add' := fun y z ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib] }
  { toFun := toHom
    invFun := invHom
    left_inv := fun q ↦ by
      induction q using QuotientAddGroup.induction_on with
      | H x =>
        change ∑ i : Fin 2, QuotientAddGroup.mk (A.mulVec (Pi.single i (A⁻¹.mulVec x i))) =
          QuotientAddGroup.mk x
        rw [← QuotientAddGroup.mk_sum, ← Matrix.mulVec_sum, Finset.univ_sum_single,
          Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA),
          Matrix.one_mulVec]
    right_inv := fun y ↦ by
      ext i
      obtain ⟨s, hs⟩ : ∃ s : Fin 2 → ℝ, ∀ j, (s j : UnitAddCircle) = y j :=
        ⟨fun j ↦ (QuotientAddGroup.mk_surjective (y j)).choose,
          fun j ↦ (QuotientAddGroup.mk_surjective (y j)).choose_spec⟩
      have hy : invHom y = QuotientAddGroup.mk (A.mulVec s) := by
        change ∑ j : Fin 2, coordHom j (y j) = QuotientAddGroup.mk (A.mulVec s)
        simp_rw [← hs]
        change ∑ j : Fin 2, QuotientAddGroup.mk (A.mulVec (Pi.single j (s j))) =
          QuotientAddGroup.mk (A.mulVec s)
        rw [← QuotientAddGroup.mk_sum, ← Matrix.mulVec_sum, Finset.univ_sum_single]
      rw [hy]
      change (A⁻¹.mulVec (A.mulVec s) i : UnitAddCircle) = y i
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA),
        Matrix.one_mulVec, hs i]
    map_add' := toHom.map_add }

/-- Action of `latticeTorusEquivUnitTorus` on a quotient coset. -/
@[simp] theorem latticeTorusEquivUnitTorus_apply_mk (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (x : Fin 2 → ℝ) (i : Fin 2) :
    latticeTorusEquivUnitTorus A hA (QuotientAddGroup.mk x) i =
      (A⁻¹.mulVec x i : UnitAddCircle) :=
  rfl

/-- Action of `(latticeTorusEquivUnitTorus A hA).symm` on coordinates in
$(\mathbb{R}/\mathbb{Z})^2$. -/
@[simp] theorem latticeTorusEquivUnitTorus_symm_apply (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A.det ≠ 0) (s : Fin 2 → ℝ) :
    (latticeTorusEquivUnitTorus A hA).symm (fun i ↦ (s i : UnitAddCircle)) =
      QuotientAddGroup.mk (A.mulVec s) := by
  change ∑ i : Fin 2, QuotientAddGroup.mk (A.mulVec (Pi.single i (s i))) =
    QuotientAddGroup.mk (A.mulVec s)
  rw [← QuotientAddGroup.mk_sum, ← Matrix.mulVec_sum, Finset.univ_sum_single]

/-! ### Graphene Fundamental Lattice Matrix -/

/-- Graphene triangular Bravais lattice fundamental matrix
$A = a_0 \begin{pmatrix} \sqrt{3}/2 & 0 \\ -1/2 & 1 \end{pmatrix}$. -/
@[expose] def grapheneLatticeMatrix (a₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  a₀ • !![Real.sqrt 3 / 2, 0; -1 / 2, 1]

/-- Definitional unfolding of `grapheneLatticeMatrix`. -/
theorem grapheneLatticeMatrix_def (a₀ : ℝ) :
    grapheneLatticeMatrix a₀ = a₀ • !![Real.sqrt 3 / 2, 0; -1 / 2, 1] :=
  rfl

/-- Top-left entry of `grapheneLatticeMatrix a₀`. -/
@[simp] theorem grapheneLatticeMatrix_apply_zero_zero (a₀ : ℝ) :
    grapheneLatticeMatrix a₀ 0 0 = a₀ * (Real.sqrt 3 / 2) := rfl

/-- Top-right entry of `grapheneLatticeMatrix a₀`. -/
@[simp] theorem grapheneLatticeMatrix_apply_zero_one (a₀ : ℝ) :
    grapheneLatticeMatrix a₀ 0 1 = 0 := by simp [grapheneLatticeMatrix]

/-- Bottom-left entry of `grapheneLatticeMatrix a₀`. -/
@[simp] theorem grapheneLatticeMatrix_apply_one_zero (a₀ : ℝ) :
    grapheneLatticeMatrix a₀ 1 0 = a₀ * (-1 / 2) := rfl

/-- Bottom-right entry of `grapheneLatticeMatrix a₀`. -/
@[simp] theorem grapheneLatticeMatrix_apply_one_one (a₀ : ℝ) :
    grapheneLatticeMatrix a₀ 1 1 = a₀ := by simp [grapheneLatticeMatrix]

/-- Determinant of `grapheneLatticeMatrix a₀` is $\frac{\sqrt{3}}{2} a_0^2$. -/
@[simp] theorem det_grapheneLatticeMatrix (a₀ : ℝ) :
    (grapheneLatticeMatrix a₀).det = Real.sqrt 3 / 2 * a₀ ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [grapheneLatticeMatrix_apply_zero_zero, grapheneLatticeMatrix_apply_zero_one,
    grapheneLatticeMatrix_apply_one_zero, grapheneLatticeMatrix_apply_one_one]
  ring

/-- `grapheneLatticeMatrix a₀` has nonzero determinant whenever $a_0 \neq 0$. -/
theorem det_grapheneLatticeMatrix_ne_zero {a₀ : ℝ} (ha : a₀ ≠ 0) :
    (grapheneLatticeMatrix a₀).det ≠ 0 := by
  rw [det_grapheneLatticeMatrix]
  positivity

/-- `grapheneLatticeMatrix a₀` is invertible whenever $a_0 \neq 0$. -/
theorem isUnit_grapheneLatticeMatrix {a₀ : ℝ} (ha : a₀ ≠ 0) :
    IsUnit (grapheneLatticeMatrix a₀) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_grapheneLatticeMatrix_ne_zero ha))

/-- Explicit inverse of `grapheneLatticeMatrix a₀` for $a_0 \neq 0$. -/
theorem inv_grapheneLatticeMatrix {a₀ : ℝ} (ha : a₀ ≠ 0) :
    (grapheneLatticeMatrix a₀)⁻¹ = a₀⁻¹ • !![2 / Real.sqrt 3, 0; 1 / Real.sqrt 3, 1] := by
  refine Matrix.inv_eq_right_inv ?_
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![Real.sqrt 3 / 2, 0; -1 / 2, 1]
  let N : Matrix (Fin 2) (Fin 2) ℝ := !![2 / Real.sqrt 3, 0; 1 / Real.sqrt 3, 1]
  change (a₀ • M) * (a₀⁻¹ • N) = 1
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha, one_smul]
  ext i j
  fin_cases i <;> fin_cases j
  · have h : (M * N) 0 0 = (Real.sqrt 3 / 2) * (2 / Real.sqrt 3) := by
      simp [M, N, Matrix.mul_apply, Fin.sum_univ_two]
    simp [h]
  · simp [M, N, Matrix.mul_apply, Fin.sum_univ_two]
  · have h : (M * N) 1 0 = (-1 / 2) * (2 / Real.sqrt 3) + 1 / Real.sqrt 3 := by
      simp [M, N, Matrix.mul_apply, Fin.sum_univ_two]
    simp [h, div_eq_mul_inv]
  · simp [M, N, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Bilayer Disregistry Maps, Moiré Lattice, and Curl -/

/-- Linear disregistry map $\mathbf{x} \mapsto (I - A_2 A_1^{-1})\mathbf{x}$ of layer 1
relative to layer 2. -/
@[expose] def disregistryLin12 (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  (1 - A₂ * A₁⁻¹).mulVecLin

/-- Evaluation of `disregistryLin12`. -/
@[simp] theorem disregistryLin12_apply (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    disregistryLin12 A₁ A₂ x = (1 - A₂ * A₁⁻¹).mulVec x := rfl

/-- Linear disregistry map $\mathbf{x} \mapsto (I - A_1 A_2^{-1})\mathbf{x}$ of layer 2
relative to layer 1. -/
@[expose] def disregistryLin21 (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  (1 - A₁ * A₂⁻¹).mulVecLin

/-- Evaluation of `disregistryLin21`. -/
@[simp] theorem disregistryLin21_apply (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    disregistryLin21 A₁ A₂ x = (1 - A₁ * A₂⁻¹).mulVec x := rfl

/-- Quotient-torus disregistry $\mathbf{b}_{1 \to 2}(\mathbf{x}) = (I - A_2 A_1^{-1})\mathbf{x}
\pmod{\Gamma_2}$. -/
@[expose] def disregistry12 (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) : (Fin 2 → ℝ) →+ LatticeTorus A₂ :=
  (QuotientAddGroup.mk' (latticeSubgroup A₂)).comp (disregistryLin12 A₁ A₂).toAddMonoidHom

/-- Evaluation of `disregistry12`. -/
@[simp] theorem disregistry12_apply (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    disregistry12 A₁ A₂ x = QuotientAddGroup.mk (disregistryLin12 A₁ A₂ x) := rfl

/-- Quotient-torus disregistry $\mathbf{b}_{2 \to 1}(\mathbf{x}) = (I - A_1 A_2^{-1})\mathbf{x}
\pmod{\Gamma_1}$. -/
@[expose] def disregistry21 (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) : (Fin 2 → ℝ) →+ LatticeTorus A₁ :=
  (QuotientAddGroup.mk' (latticeSubgroup A₁)).comp (disregistryLin21 A₁ A₂).toAddMonoidHom

/-- Evaluation of `disregistry21`. -/
@[simp] theorem disregistry21_apply (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    disregistry21 A₁ A₂ x = QuotientAddGroup.mk (disregistryLin21 A₁ A₂ x) := rfl

/-- On lattice sites $\mathbf{R}_1 \in \mathcal{R}_1$, the continuum disregistry
$\mathbf{b}_{1 \to 2}(\mathbf{R}_1)$ agrees with $\mathbf{R}_1 \pmod{\Gamma_2}$. -/
theorem disregistry12_eq_mk_of_mem_latticeSubgroup {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : A₁.det ≠ 0) {r₁ : Fin 2 → ℝ} (hr₁ : r₁ ∈ latticeSubgroup A₁) :
    disregistry12 A₁ A₂ r₁ = QuotientAddGroup.mk r₁ := by
  obtain ⟨n, rfl⟩ := (mem_latticeSubgroup A₁ r₁).mp hr₁
  rw [disregistry12_apply, disregistryLin12_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul A₁ (isUnit_iff_ne_zero.mpr h₁),
    Matrix.mul_one, QuotientAddGroup.eq, neg_sub, sub_add_cancel]
  exact mulVec_intCast_mem_latticeSubgroup A₂ n

/-- On lattice sites $\mathbf{R}_2 \in \mathcal{R}_2$, the continuum disregistry
$\mathbf{b}_{2 \to 1}(\mathbf{R}_2)$ agrees with $\mathbf{R}_2 \pmod{\Gamma_1}$. -/
theorem disregistry21_eq_mk_of_mem_latticeSubgroup {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₂ : A₂.det ≠ 0) {r₂ : Fin 2 → ℝ} (hr₂ : r₂ ∈ latticeSubgroup A₂) :
    disregistry21 A₁ A₂ r₂ = QuotientAddGroup.mk r₂ :=
  disregistry12_eq_mk_of_mem_latticeSubgroup h₂ hr₂

/-- Matrix identity $(I - A_2 A_1^{-1}) + A_2 A_1^{-1} (I - A_1 A_2^{-1}) = 0$ for invertible
layer fundamental matrices $A_1, A_2$. -/
theorem disregistryMatrix12_add_conj (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) :
    (1 - A₂ * A₁⁻¹) + A₂ * A₁⁻¹ * (1 - A₁ * A₂⁻¹) = 0 := by
  rw [mul_sub, mul_one, ← mul_assoc, mul_assoc A₂ A₁⁻¹ A₁,
    Matrix.nonsing_inv_mul A₁ (isUnit_iff_ne_zero.mpr h₁), mul_one,
    Matrix.mul_nonsing_inv A₂ (isUnit_iff_ne_zero.mpr h₂)]
  abel

/-- Interlayer disregistry congruence identity:
$(I - A_2 A_1^{-1})\mathbf{x} + A_2 A_1^{-1}(I - A_1 A_2^{-1})\mathbf{x} = \mathbf{0}$. -/
theorem disregistryLin12_add_conj_disregistryLin21 (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) (x : Fin 2 → ℝ) :
    disregistryLin12 A₁ A₂ x + (A₂ * A₁⁻¹).mulVec (disregistryLin21 A₁ A₂ x) = 0 := by
  rw [disregistryLin12_apply, disregistryLin21_apply, Matrix.mulVec_mulVec, ← Matrix.add_mulVec,
    disregistryMatrix12_add_conj A₁ A₂ h₁ h₂, Matrix.zero_mulVec]

/-- Explicit negation form $\mathbf{b}_{1\to 2}^{\mathrm{lin}}(\mathbf{x}) =
- A_2 A_1^{-1} \mathbf{b}_{2\to 1}^{\mathrm{lin}}(\mathbf{x})$. -/
theorem disregistryLin12_eq_neg_conj (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) (x : Fin 2 → ℝ) :
    disregistryLin12 A₁ A₂ x = -((A₂ * A₁⁻¹).mulVec (disregistryLin21 A₁ A₂ x)) :=
  eq_neg_of_add_eq_zero_left (disregistryLin12_add_conj_disregistryLin21 A₁ A₂ h₁ h₂ x)

/-- Conjugation by $A_2 A_1^{-1}$ maps the Bravais lattice $\mathcal{R}_1$ into $\mathcal{R}_2$. -/
theorem conj_mem_latticeSubgroup {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ} (h₁ : A₁.det ≠ 0)
    {r : Fin 2 → ℝ} (hr : r ∈ latticeSubgroup A₁) :
    (A₂ * A₁⁻¹).mulVec r ∈ latticeSubgroup A₂ := by
  obtain ⟨n, rfl⟩ := (mem_latticeSubgroup A₁ r).mp hr
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul A₁ (isUnit_iff_ne_zero.mpr h₁), Matrix.mul_one]
  exact mulVec_intCast_mem_latticeSubgroup A₂ n

/-- Congruence modulo $\mathcal{R}_2$ between $\mathbf{b}_{1 \to 2}^{\mathrm{lin}}(\mathbf{x})$
and $-A_2 A_1^{-1} (\mathbf{b}_{2 \to 1}^{\mathrm{lin}}(\mathbf{x}) + \mathbf{r}_1)$ for any
lattice shift $\mathbf{r}_1 \in \mathcal{R}_1$. -/
theorem disregistryLin12_sub_conj_mem_latticeSubgroup (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) (x : Fin 2 → ℝ) {r : Fin 2 → ℝ}
    (hr : r ∈ latticeSubgroup A₁) :
    disregistryLin12 A₁ A₂ x -
      (-((A₂ * A₁⁻¹).mulVec (disregistryLin21 A₁ A₂ x + r))) ∈ latticeSubgroup A₂ := by
  rw [sub_neg_eq_add, Matrix.mulVec_add, ← add_assoc,
    disregistryLin12_add_conj_disregistryLin21 A₁ A₂ h₁ h₂ x, zero_add]
  exact conj_mem_latticeSubgroup h₁ hr

/-- Quotient-torus congruence $\mathbf{b}_{1\to 2}(\mathbf{x}) = - A_2 A_1^{-1} \mathbf{y}
\pmod{\Gamma_2}$ for any representative $\mathbf{y}$ of $\mathbf{b}_{2\to 1}(\mathbf{x})$. -/
theorem disregistry12_eq_mk_neg_conj (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) (x : Fin 2 → ℝ) {y : Fin 2 → ℝ}
    (hy : QuotientAddGroup.mk y = disregistry21 A₁ A₂ x) :
    disregistry12 A₁ A₂ x = QuotientAddGroup.mk (-((A₂ * A₁⁻¹).mulVec y)) := by
  have hy' : y - disregistryLin21 A₁ A₂ x ∈ latticeSubgroup A₁ := by
    have hq := QuotientAddGroup.eq.mp hy.symm
    rwa [neg_add_eq_sub] at hq
  have hmem := disregistryLin12_sub_conj_mem_latticeSubgroup A₁ A₂ h₁ h₂ x hy'
  rw [add_sub_cancel, sub_neg_eq_add] at hmem
  have hneg := (latticeSubgroup A₂).neg_mem hmem
  rw [neg_add] at hneg
  exact QuotientAddGroup.eq.mpr hneg

/-- Moiré fundamental lattice matrix $A_{\mathcal{M}} = (A_1^{-1} - A_2^{-1})^{-1}$. -/
@[expose] def moireMatrix (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (A₁⁻¹ - A₂⁻¹)⁻¹

/-- Definitional unfolding of `moireMatrix`. -/
theorem moireMatrix_def (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    moireMatrix A₁ A₂ = (A₁⁻¹ - A₂⁻¹)⁻¹ :=
  rfl

/-- Determinant of `moireMatrix A₁ A₂` is nonzero when $(A_1^{-1} - A_2^{-1})$ is nonsingular. -/
theorem det_moireMatrix_ne_zero {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0) : (moireMatrix A₁ A₂).det ≠ 0 := by
  rw [moireMatrix, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact inv_ne_zero hM

/-- Fundamental product identity $(I - A_2 A_1^{-1}) A_{\mathcal{M}} = -A_2$. -/
theorem one_sub_mul_inv_mul_moireMatrix (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₂ : A₂.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0) :
    (1 - A₂ * A₁⁻¹) * moireMatrix A₁ A₂ = -A₂ := by
  have hfac : 1 - A₂ * A₁⁻¹ = -A₂ * (A₁⁻¹ - A₂⁻¹) := by
    rw [neg_mul, mul_sub, Matrix.mul_nonsing_inv A₂ (isUnit_iff_ne_zero.mpr h₂)]
    abel
  rw [moireMatrix, hfac, mul_assoc,
    Matrix.mul_nonsing_inv (A₁⁻¹ - A₂⁻¹) (isUnit_iff_ne_zero.mpr hM), mul_one]

/-- Fundamental product identity $(I - A_1 A_2^{-1}) A_{\mathcal{M}} = A_1$. -/
theorem one_sub_mul_inv_mul_moireMatrix' (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0) :
    (1 - A₁ * A₂⁻¹) * moireMatrix A₁ A₂ = A₁ := by
  have hfac : 1 - A₁ * A₂⁻¹ = A₁ * (A₁⁻¹ - A₂⁻¹) := by
    rw [mul_sub, Matrix.mul_nonsing_inv A₁ (isUnit_iff_ne_zero.mpr h₁)]
  rw [moireMatrix, hfac, mul_assoc,
    Matrix.mul_nonsing_inv (A₁⁻¹ - A₂⁻¹) (isUnit_iff_ne_zero.mpr hM), mul_one]

/-- Periodicity of $\mathbf{b}_{1 \to 2}$: `disregistryLin12 A₁ A₂` maps the moiré Bravais lattice
$\mathcal{R}_{\mathcal{M}} = A_{\mathcal{M}}\mathbb{Z}^2$ into $\mathcal{R}_2$. -/
theorem disregistryLin12_moireLattice_mem (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₂ : A₂.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0) {x : Fin 2 → ℝ}
    (hx : x ∈ latticeSubgroup (moireMatrix A₁ A₂)) :
    disregistryLin12 A₁ A₂ x ∈ latticeSubgroup A₂ := by
  obtain ⟨n, rfl⟩ := (mem_latticeSubgroup (moireMatrix A₁ A₂) x).mp hx
  rw [disregistryLin12_apply, Matrix.mulVec_mulVec, one_sub_mul_inv_mul_moireMatrix A₁ A₂ h₂ hM,
    Matrix.neg_mulVec]
  exact (latticeSubgroup A₂).neg_mem (mulVec_intCast_mem_latticeSubgroup A₂ n)

/-- Periodicity of $\mathbf{b}_{2 \to 1}$: `disregistryLin21 A₁ A₂` maps the moiré Bravais lattice
$\mathcal{R}_{\mathcal{M}} = A_{\mathcal{M}}\mathbb{Z}^2$ into $\mathcal{R}_1$. -/
theorem disregistryLin21_moireLattice_mem (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0) {x : Fin 2 → ℝ}
    (hx : x ∈ latticeSubgroup (moireMatrix A₁ A₂)) :
    disregistryLin21 A₁ A₂ x ∈ latticeSubgroup A₁ := by
  obtain ⟨n, rfl⟩ := (mem_latticeSubgroup (moireMatrix A₁ A₂) x).mp hx
  rw [disregistryLin21_apply, Matrix.mulVec_mulVec, one_sub_mul_inv_mul_moireMatrix' A₁ A₂ h₁ hM]
  exact mulVec_intCast_mem_latticeSubgroup A₁ n

/-- Periodicity of $\mathbf{b}_{1 \to 2}$ under moiré lattice translations. -/
theorem disregistry12_add_moireLattice (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₂ : A₂.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0) (x : Fin 2 → ℝ) {r : Fin 2 → ℝ}
    (hr : r ∈ latticeSubgroup (moireMatrix A₁ A₂)) :
    disregistry12 A₁ A₂ (x + r) = disregistry12 A₁ A₂ x := by
  rw [map_add, disregistry12_apply A₁ A₂ r,
    (QuotientAddGroup.eq_zero_iff _).mpr (disregistryLin12_moireLattice_mem A₁ A₂ h₂ hM hr),
    add_zero]

/-- Periodicity of $\mathbf{b}_{2 \to 1}$ under moiré lattice translations. -/
theorem disregistry21_add_moireLattice (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0) (x : Fin 2 → ℝ) {r : Fin 2 → ℝ}
    (hr : r ∈ latticeSubgroup (moireMatrix A₁ A₂)) :
    disregistry21 A₁ A₂ (x + r) = disregistry21 A₁ A₂ x := by
  rw [map_add, disregistry21_apply A₁ A₂ r,
    (QuotientAddGroup.eq_zero_iff _).mpr (disregistryLin21_moireLattice_mem A₁ A₂ h₁ hM hr),
    add_zero]

/-- Additive equivalence between quotient tori $\mathbb{R}^2 / M\mathbb{Z}^2$ and
$\mathbb{R}^2 / B\mathbb{Z}^2$ induced by mutually inverse linear maps $L, R$. -/
@[expose] def latticeTorusEquivOfMatrices (M B L R : Matrix (Fin 2) (Fin 2) ℝ)
    (hL : ∀ x ∈ latticeSubgroup M, L.mulVec x ∈ latticeSubgroup B)
    (hR : ∀ y ∈ latticeSubgroup B, R.mulVec y ∈ latticeSubgroup M)
    (hRL : R * L = 1) (hLR : L * R = 1) : LatticeTorus M ≃+ LatticeTorus B :=
  let toHom := QuotientAddGroup.lift (latticeSubgroup M)
    ((QuotientAddGroup.mk' (latticeSubgroup B)).comp L.mulVecLin.toAddMonoidHom)
    (fun _ hx ↦ (QuotientAddGroup.eq_zero_iff _).mpr (hL _ hx))
  let invHom := QuotientAddGroup.lift (latticeSubgroup B)
    ((QuotientAddGroup.mk' (latticeSubgroup M)).comp R.mulVecLin.toAddMonoidHom)
    (fun _ hy ↦ (QuotientAddGroup.eq_zero_iff _).mpr (hR _ hy))
  { toFun := toHom
    invFun := invHom
    left_inv := fun q ↦ by
      induction q using QuotientAddGroup.induction_on with
      | H x =>
        change QuotientAddGroup.mk (R.mulVec (L.mulVec x)) = QuotientAddGroup.mk x
        rw [Matrix.mulVec_mulVec, hRL, Matrix.one_mulVec]
    right_inv := fun q ↦ by
      induction q using QuotientAddGroup.induction_on with
      | H y =>
        change QuotientAddGroup.mk (L.mulVec (R.mulVec y)) = QuotientAddGroup.mk y
        rw [Matrix.mulVec_mulVec, hLR, Matrix.one_mulVec]
    map_add' := toHom.map_add }

/-- Explicit additive torus isomorphism
$\mathbf{b}_{1 \to 2} : \mathbb{R}^2 / \mathcal{R}_{\mathcal{M}} \xrightarrow{\sim}
\mathbb{R}^2 / \mathcal{R}_2$. -/
@[expose] def moireToTorus2Equiv (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₂ : A₂.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0) :
    LatticeTorus (moireMatrix A₁ A₂) ≃+ LatticeTorus A₂ :=
  latticeTorusEquivOfMatrices (moireMatrix A₁ A₂) A₂ (1 - A₂ * A₁⁻¹) (-moireMatrix A₁ A₂ * A₂⁻¹)
    (fun _ hx ↦ disregistryLin12_moireLattice_mem A₁ A₂ h₂ hM hx)
    (by
      intro y hy; obtain ⟨n, rfl⟩ := (mem_latticeSubgroup A₂ y).mp hy
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul A₂ (isUnit_iff_ne_zero.mpr h₂), Matrix.mul_one, Matrix.neg_mulVec]
      exact (latticeSubgroup (moireMatrix A₁ A₂)).neg_mem
        (mulVec_intCast_mem_latticeSubgroup (moireMatrix A₁ A₂) n))
    (by
      have hfac : 1 - A₂ * A₁⁻¹ = -A₂ * (A₁⁻¹ - A₂⁻¹) := by
        rw [neg_mul, mul_sub, Matrix.mul_nonsing_inv A₂ (isUnit_iff_ne_zero.mpr h₂)]
        abel
      rw [hfac, neg_mul (moireMatrix A₁ A₂) A₂⁻¹, neg_mul A₂ (A₁⁻¹ - A₂⁻¹), neg_mul_neg,
        mul_assoc, ← mul_assoc A₂⁻¹ A₂, Matrix.nonsing_inv_mul A₂ (isUnit_iff_ne_zero.mpr h₂),
        one_mul, moireMatrix, Matrix.nonsing_inv_mul (A₁⁻¹ - A₂⁻¹) (isUnit_iff_ne_zero.mpr hM)])
    (by
      rw [neg_mul, mul_neg, ← mul_assoc, one_sub_mul_inv_mul_moireMatrix A₁ A₂ h₂ hM,
        neg_mul, neg_neg, Matrix.mul_nonsing_inv A₂ (isUnit_iff_ne_zero.mpr h₂)])

/-- Action of `moireToTorus2Equiv` on a quotient coset. -/
@[simp] theorem moireToTorus2Equiv_apply_mk (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₂ : A₂.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0) (x : Fin 2 → ℝ) :
    moireToTorus2Equiv A₁ A₂ h₂ hM (QuotientAddGroup.mk x) = disregistry12 A₁ A₂ x :=
  rfl

/-- Explicit additive torus isomorphism
$\mathbf{b}_{2 \to 1} : \mathbb{R}^2 / \mathcal{R}_{\mathcal{M}} \xrightarrow{\sim}
\mathbb{R}^2 / \mathcal{R}_1$. -/
@[expose] def moireToTorus1Equiv (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0) :
    LatticeTorus (moireMatrix A₁ A₂) ≃+ LatticeTorus A₁ :=
  latticeTorusEquivOfMatrices (moireMatrix A₁ A₂) A₁ (1 - A₁ * A₂⁻¹) (moireMatrix A₁ A₂ * A₁⁻¹)
    (fun _ hx ↦ disregistryLin21_moireLattice_mem A₁ A₂ h₁ hM hx)
    (by
      intro y hy; obtain ⟨n, rfl⟩ := (mem_latticeSubgroup A₁ y).mp hy
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul A₁ (isUnit_iff_ne_zero.mpr h₁), Matrix.mul_one]
      exact mulVec_intCast_mem_latticeSubgroup (moireMatrix A₁ A₂) n)
    (by
      have hfac : 1 - A₁ * A₂⁻¹ = A₁ * (A₁⁻¹ - A₂⁻¹) := by
        rw [mul_sub, Matrix.mul_nonsing_inv A₁ (isUnit_iff_ne_zero.mpr h₁)]
      rw [hfac, mul_assoc, ← mul_assoc A₁⁻¹ A₁,
        Matrix.nonsing_inv_mul A₁ (isUnit_iff_ne_zero.mpr h₁), one_mul, moireMatrix,
        Matrix.nonsing_inv_mul (A₁⁻¹ - A₂⁻¹) (isUnit_iff_ne_zero.mpr hM)])
    (by
      rw [← mul_assoc, one_sub_mul_inv_mul_moireMatrix' A₁ A₂ h₁ hM,
        Matrix.mul_nonsing_inv A₁ (isUnit_iff_ne_zero.mpr h₁)])

/-- Action of `moireToTorus1Equiv` on a quotient coset. -/
@[simp] theorem moireToTorus1Equiv_apply_mk (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0) (x : Fin 2 → ℝ) :
    moireToTorus1Equiv A₁ A₂ h₁ hM (QuotientAddGroup.mk x) = disregistry21 A₁ A₂ x :=
  rfl

/-- Action of `disregistryLin12 A₁ A₂` on moiré unit-cell coordinates
$A_{\mathcal{M}}\mathbf{s}$. -/
theorem disregistryLin12_moireMulVec (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₂ : A₂.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0) (s : Fin 2 → ℝ) :
    disregistryLin12 A₁ A₂ ((moireMatrix A₁ A₂).mulVec s) = -A₂.mulVec s := by
  rw [disregistryLin12_apply, Matrix.mulVec_mulVec, one_sub_mul_inv_mul_moireMatrix A₁ A₂ h₂ hM,
    Matrix.neg_mulVec]

/-- Action of `disregistryLin21 A₁ A₂` on moiré unit-cell coordinates
$A_{\mathcal{M}}\mathbf{s}$. -/
theorem disregistryLin21_moireMulVec (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0) (s : Fin 2 → ℝ) :
    disregistryLin21 A₁ A₂ ((moireMatrix A₁ A₂).mulVec s) = A₁.mulVec s := by
  rw [disregistryLin21_apply, Matrix.mulVec_mulVec, one_sub_mul_inv_mul_moireMatrix' A₁ A₂ h₁ hM]

/-- Linear disregistry $\mathbf{x} \mapsto (I - A_2 A_1^{-1})\mathbf{x}$ maps
$\Gamma_{\mathcal{M}}$ into $-\Gamma_2$. -/
theorem disregistryLin12_mem_neg_unitCell (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₂ : A₂.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0) {x : Fin 2 → ℝ}
    (hx : x ∈ unitCell (moireMatrix A₁ A₂)) :
    -disregistryLin12 A₁ A₂ x ∈ unitCell A₂ := by
  obtain ⟨s, hs, rfl⟩ := hx
  rw [disregistryLin12_moireMulVec A₁ A₂ h₂ hM s, neg_neg]
  exact mulVec_mem_unitCell A₂ hs

/-- Linear disregistry $\mathbf{x} \mapsto (I - A_1 A_2^{-1})\mathbf{x}$ maps
$\Gamma_{\mathcal{M}}$ into $\Gamma_1$. -/
theorem disregistryLin21_mem_unitCell (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0) {x : Fin 2 → ℝ}
    (hx : x ∈ unitCell (moireMatrix A₁ A₂)) :
    disregistryLin21 A₁ A₂ x ∈ unitCell A₁ := by
  obtain ⟨s, hs, rfl⟩ := hx
  rw [disregistryLin21_moireMulVec A₁ A₂ h₁ hM s]
  exact mulVec_mem_unitCell A₁ hs

private theorem single_zero_add_single_one :
    (Pi.single 0 1 + Pi.single 1 1 : Fin 2 → ℝ) = fun _ ↦ 1 := by
  ext i; fin_cases i <;> simp

/-- Shifted linear disregistry $\mathbf{x} \mapsto (I - A_2 A_1^{-1})\mathbf{x} +
A_2(\mathbf{e}_1 + \mathbf{e}_2)$ maps the open moiré cell $A_{\mathcal{M}}(0,1)^2$ into
$\Gamma_2$. -/
theorem disregistryLin12_add_shift_mem_unitCell (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₂ : A₂.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0) {s : Fin 2 → ℝ}
    (hs : ∀ i, 0 < s i ∧ s i < 1) :
    disregistryLin12 A₁ A₂ ((moireMatrix A₁ A₂).mulVec s) +
      A₂.mulVec (Pi.single 0 1 + Pi.single 1 1) ∈ unitCell A₂ := by
  rw [disregistryLin12_moireMulVec A₁ A₂ h₂ hM s, single_zero_add_single_one,
    ← Matrix.mulVec_neg, ← Matrix.mulVec_add]
  refine ⟨(fun _ ↦ 1) - s, fun i ↦ ?_, by rw [sub_eq_neg_add]⟩
  simp only [Pi.sub_apply]
  exact ⟨by linarith [hs i], by linarith [hs i]⟩

/-- Preimage-shifted linear disregistry
$\mathbf{s} \mapsto (I - A_2 A_1^{-1})(A_{\mathcal{M}}\mathbf{s} -
A_{\mathcal{M}}(\mathbf{e}_1 + \mathbf{e}_2))$ maps $(0,1)^2$ into $\Gamma_2$. -/
theorem disregistryLin12_sub_shift_mem_unitCell (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₂ : A₂.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0) {s : Fin 2 → ℝ}
    (hs : ∀ i, 0 < s i ∧ s i < 1) :
    disregistryLin12 A₁ A₂ ((moireMatrix A₁ A₂).mulVec s -
      (moireMatrix A₁ A₂).mulVec (Pi.single 0 1 + Pi.single 1 1)) ∈ unitCell A₂ := by
  rw [map_sub, disregistryLin12_moireMulVec A₁ A₂ h₂ hM s,
    disregistryLin12_moireMulVec A₁ A₂ h₂ hM (Pi.single 0 1 + Pi.single 1 1), sub_neg_eq_add]
  have h := disregistryLin12_add_shift_mem_unitCell A₁ A₂ h₂ hM hs
  rwa [disregistryLin12_moireMulVec A₁ A₂ h₂ hM s] at h

/-- Quotient-torus identity $(I - A_2 A_1^{-1})\mathbf{x} + A_2(\mathbf{e}_1 + \mathbf{e}_2)
\equiv \mathbf{b}_{1\to 2}(\mathbf{x}) \pmod{\mathcal{R}_2}$ for all
$\mathbf{x} \in \mathbb{R}^2$. -/
theorem mk_disregistryLin12_add_shift_eq (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) :
    (QuotientAddGroup.mk (disregistryLin12 A₁ A₂ x +
      A₂.mulVec (Pi.single 0 1 + Pi.single 1 1)) : LatticeTorus A₂) =
      disregistry12 A₁ A₂ x := by
  have hmem : A₂.mulVec (Pi.single 0 1 + Pi.single 1 1) ∈ latticeSubgroup A₂ := by
    rw [single_zero_add_single_one]
    simpa using mulVec_intCast_mem_latticeSubgroup A₂ (fun _ ↦ 1)
  rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr hmem, add_zero,
    disregistry12_apply]

/-- At the origin $\mathbf{0} \in \Gamma_{\mathcal{M}} = A_{\mathcal{M}}[0,1)^2$, the shifted
linear disregistry $(I - A_2 A_1^{-1})\mathbf{0} + A_2(\mathbf{e}_1 + \mathbf{e}_2) =
A_2(1,1)^T$ does not lie in the half-open cell $\Gamma_2 = A_2[0,1)^2$. -/
theorem disregistryLin12_zero_add_shift_not_mem_unitCell (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₂ : A₂.det ≠ 0) :
    (0 : Fin 2 → ℝ) ∈ unitCell (moireMatrix A₁ A₂) ∧
      disregistryLin12 A₁ A₂ 0 + A₂.mulVec (Pi.single 0 1 + Pi.single 1 1) ∉ unitCell A₂ := by
  refine ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩, by simp⟩, fun hmem ↦ ?_⟩
  rw [map_zero, zero_add, single_zero_add_single_one, mem_unitCell_iff_inv h₂,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A₂ (isUnit_iff_ne_zero.mpr h₂),
    Matrix.one_mulVec] at hmem
  exact lt_irrefl (1 : ℝ) (hmem 0).2

/-- Conjugating `moireToTorus2Equiv` by canonical unit-torus coordinates yields negation
$\mathbf{z} \mapsto -\mathbf{z}$ on $(\mathbb{R}/\mathbb{Z})^2$. -/
theorem unitTorus_moireToTorus2Equiv_apply (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₂ : A₂.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0) (z : UnitAddTorus (Fin 2)) :
    latticeTorusEquivUnitTorus A₂ h₂
      (moireToTorus2Equiv A₁ A₂ h₂ hM
        ((latticeTorusEquivUnitTorus (moireMatrix A₁ A₂) (det_moireMatrix_ne_zero hM)).symm z)) =
      -z := by
  let s : Fin 2 → ℝ := fun i ↦ AddCircle.equivIco 1 0 (z i)
  have hz : z = fun i ↦ (s i : UnitAddCircle) := by
    ext i; exact ((AddCircle.equivIco 1 0).left_inv (z i)).symm
  rw [hz, latticeTorusEquivUnitTorus_symm_apply, moireToTorus2Equiv_apply_mk,
    disregistry12_apply, disregistryLin12_moireMulVec A₁ A₂ h₂ hM s]
  ext i
  rw [latticeTorusEquivUnitTorus_apply_mk, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul A₂ (isUnit_iff_ne_zero.mpr h₂), Matrix.one_mulVec,
    Pi.neg_apply, QuotientAddGroup.mk_neg, Pi.neg_apply]

/-- Conjugating `moireToTorus1Equiv` by canonical unit-torus coordinates yields the identity
$\mathbf{z} \mapsto \mathbf{z}$ on $(\mathbb{R}/\mathbb{Z})^2$. -/
theorem unitTorus_moireToTorus1Equiv_apply (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0) (z : UnitAddTorus (Fin 2)) :
    latticeTorusEquivUnitTorus A₁ h₁
      (moireToTorus1Equiv A₁ A₂ h₁ hM
        ((latticeTorusEquivUnitTorus (moireMatrix A₁ A₂) (det_moireMatrix_ne_zero hM)).symm z)) =
      z := by
  let s : Fin 2 → ℝ := fun i ↦ AddCircle.equivIco 1 0 (z i)
  have hz : z = fun i ↦ (s i : UnitAddCircle) := by
    ext i; exact ((AddCircle.equivIco 1 0).left_inv (z i)).symm
  rw [hz, latticeTorusEquivUnitTorus_symm_apply, moireToTorus1Equiv_apply_mk,
    disregistry21_apply, disregistryLin21_moireMulVec A₁ A₂ h₁ hM s]
  ext i
  rw [latticeTorusEquivUnitTorus_apply_mk, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul A₁ (isUnit_iff_ne_zero.mpr h₁), Matrix.one_mulVec]

/-- In canonical unit-torus coordinates, $\mathbf{b}_{1\to 2}$ (`-id`) and $\mathbf{b}_{2\to 1}$
(`+id`) are distinct additive torus automorphisms. -/
theorem unitTorus_moireToTorus2Equiv_ne_moireToTorus1Equiv (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0) :
    (latticeTorusEquivUnitTorus (moireMatrix A₁ A₂) (det_moireMatrix_ne_zero hM)).symm.trans
        ((moireToTorus2Equiv A₁ A₂ h₂ hM).trans (latticeTorusEquivUnitTorus A₂ h₂)) ≠
      (latticeTorusEquivUnitTorus (moireMatrix A₁ A₂) (det_moireMatrix_ne_zero hM)).symm.trans
        ((moireToTorus1Equiv A₁ A₂ h₁ hM).trans (latticeTorusEquivUnitTorus A₁ h₁)) := by
  intro heq
  let z₀ : UnitAddTorus (Fin 2) := fun _ ↦ ((1 / 4 : ℝ) : UnitAddCircle)
  have hval := DFunLike.congr_fun heq z₀
  simp only [AddEquiv.trans_apply, unitTorus_moireToTorus2Equiv_apply,
    unitTorus_moireToTorus1Equiv_apply] at hval
  have h0 := congr_fun hval 0
  simp only [z₀, Pi.neg_apply, ← QuotientAddGroup.mk_neg] at h0
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h0
  obtain ⟨k, hk⟩ := h0
  rw [zsmul_eq_mul, mul_one] at hk
  have hk_pos : (0 : ℤ) < k := by
    by_contra hle
    have hle' : (k : ℝ) ≤ ((0 : ℤ) : ℝ) := Int.cast_le.mpr (not_lt.mp hle)
    rw [Int.cast_zero] at hle'
    linarith
  have hk_lt : k < (1 : ℤ) := by
    by_contra hge
    have hge' : ((1 : ℤ) : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr (not_lt.mp hge)
    rw [Int.cast_one] at hge'
    linarith
  omega

/-- Scalar 2D curl $M_{10} - M_{01}$ of a $2 \times 2$ matrix $M$. -/
@[expose] def curl2D (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := M 1 0 - M 0 1

/-- Definitional unfolding of `curl2D`. -/
theorem curl2D_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    curl2D M = M 1 0 - M 0 1 :=
  rfl

/-- Twisted layer 1 fundamental matrix $A_1(\theta) = R_{-\theta/2} A$. -/
@[expose] def twistedLayer1 (A : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rot2D (-θ / 2) * A

/-- Definitional unfolding of `twistedLayer1`. -/
theorem twistedLayer1_def (A : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    twistedLayer1 A θ = rot2D (-θ / 2) * A :=
  rfl

/-- Twisted layer 2 fundamental matrix $A_2(\theta) = R_{\theta/2} A$. -/
@[expose] def twistedLayer2 (A : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rot2D (θ / 2) * A

/-- Definitional unfolding of `twistedLayer2`. -/
theorem twistedLayer2_def (A : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    twistedLayer2 A θ = rot2D (θ / 2) * A :=
  rfl

/-- Determinant of twisted layer 1 equals $\det A$. -/
theorem det_twistedLayer1 (A : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    (twistedLayer1 A θ).det = A.det := by rw [twistedLayer1, Matrix.det_mul, det_rot2D, one_mul]

/-- Determinant of twisted layer 2 equals $\det A$. -/
theorem det_twistedLayer2 (A : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    (twistedLayer2 A θ).det = A.det := by rw [twistedLayer2, Matrix.det_mul, det_rot2D, one_mul]

/-- Relative deformation matrix $A_2(\theta) A_1(\theta)^{-1} = R_\theta$ for $\det A \neq 0$. -/
theorem twistedLayer2_mul_inv_twistedLayer1 (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A.det ≠ 0) (θ : ℝ) :
    twistedLayer2 A θ * (twistedLayer1 A θ)⁻¹ = rot2D θ := by
  rw [twistedLayer2, twistedLayer1, Matrix.mul_inv_rev, inv_rot2D, neg_div, neg_neg,
    mul_assoc, ← mul_assoc A A⁻¹, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA),
    one_mul, ← rot2D_add, add_halves]

/-- Relative deformation matrix $A_1(\theta) A_2(\theta)^{-1} = R_{-\theta}$ for $\det A \neq 0$. -/
theorem twistedLayer1_mul_inv_twistedLayer2 (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A.det ≠ 0) (θ : ℝ) :
    twistedLayer1 A θ * (twistedLayer2 A θ)⁻¹ = rot2D (-θ) := by
  rw [twistedLayer1, twistedLayer2, Matrix.mul_inv_rev, inv_rot2D,
    mul_assoc, ← mul_assoc A A⁻¹, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA),
    one_mul, ← rot2D_add, ← neg_div, add_halves]

/-- Scalar curl of the twisted disregistry matrix $I - A_2(\theta) A_1(\theta)^{-1}$ equals
$-2\sin\theta$. -/
theorem curl2D_twistedDisregistry12 (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0) (θ : ℝ) :
    curl2D (1 - twistedLayer2 A θ * (twistedLayer1 A θ)⁻¹) = -2 * Real.sin θ := by
  rw [twistedLayer2_mul_inv_twistedLayer1 A hA θ, curl2D]
  simp only [Matrix.sub_apply, Matrix.one_apply, Fin.isValue, one_ne_zero, ↓reduceIte, zero_sub,
    rot2D_apply_one_zero, zero_ne_one, rot2D_apply_zero_one, neg_neg]
  ring

/-- Scalar curl of the twisted disregistry matrix $I - A_1(\theta) A_2(\theta)^{-1}$ equals
$2\sin\theta$. -/
theorem curl2D_twistedDisregistry21 (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0) (θ : ℝ) :
    curl2D (1 - twistedLayer1 A θ * (twistedLayer2 A θ)⁻¹) = 2 * Real.sin θ := by
  rw [twistedLayer1_mul_inv_twistedLayer2 A hA θ, curl2D]
  simp only [Matrix.sub_apply, Matrix.one_apply, Fin.isValue, one_ne_zero, ↓reduceIte, zero_sub,
    rot2D_apply_one_zero, Real.sin_neg, zero_ne_one, rot2D_apply_zero_one, neg_neg]
  ring

/-- For twist angle $0 < \theta < \pi$, $\mathrm{curl}\,\mathbf{b}_{1 \to 2} = -2\sin\theta < 0$. -/
theorem curl2D_twistedDisregistry12_neg (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    curl2D (1 - twistedLayer2 A θ * (twistedLayer1 A θ)⁻¹) < 0 := by
  rw [curl2D_twistedDisregistry12 A hA θ]
  linarith [Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi]

/-- For twist angle $0 < \theta < \pi$, $\mathrm{curl}\,\mathbf{b}_{2 \to 1} = 2\sin\theta > 0$. -/
theorem curl2D_twistedDisregistry21_pos (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    0 < curl2D (1 - twistedLayer1 A θ * (twistedLayer2 A θ)⁻¹) := by
  rw [curl2D_twistedDisregistry21 A hA θ]
  linarith [Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi]

/-- For twist angle $0 < \theta < \pi$, the linear disregistry maps
$\mathbf{b}_{1 \to 2}^{\mathrm{lin}}$ and $\mathbf{b}_{2 \to 1}^{\mathrm{lin}}$ are distinct. -/
theorem disregistryLin12_twisted_ne_disregistryLin21 (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A.det ≠ 0) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    disregistryLin12 (twistedLayer1 A θ) (twistedLayer2 A θ) ≠
      disregistryLin21 (twistedLayer1 A θ) (twistedLayer2 A θ) := by
  intro heq
  have hmat : 1 - twistedLayer2 A θ * (twistedLayer1 A θ)⁻¹ =
      1 - twistedLayer1 A θ * (twistedLayer2 A θ)⁻¹ := by
    ext i j
    have hv := DFunLike.congr_fun heq (Pi.single j 1)
    simpa [disregistryLin12_apply, disregistryLin21_apply, Matrix.mulVec_single,
      Matrix.col_apply] using congr_fun hv i
  have hcurl := congrArg curl2D hmat
  have hneg := curl2D_twistedDisregistry12_neg A hA hθ0 hθpi
  have hpos := curl2D_twistedDisregistry21_pos A hA hθ0 hθpi
  linarith

/-! ### Lattice Periodicity Predicate -/

/-- Periodicity of $f : \mathbb{R}^2 \to E$ with respect to the Bravais lattice $A\mathbb{Z}^2$. -/
@[expose]
def IsLatticePeriodic {E : Type*} (A : Matrix (Fin 2) (Fin 2) ℝ) (f : (Fin 2 → ℝ) → E) : Prop :=
  ∀ x : Fin 2 → ℝ, ∀ r ∈ latticeSubgroup A, f (x + r) = f x

/-- Definitional unfolding of `IsLatticePeriodic`. -/
theorem isLatticePeriodic_def {E : Type*} (A : Matrix (Fin 2) (Fin 2) ℝ)
    (f : (Fin 2 → ℝ) → E) :
    IsLatticePeriodic A f ↔ ∀ x : Fin 2 → ℝ, ∀ r ∈ latticeSubgroup A, f (x + r) = f x :=
  Iff.rfl

/-- Characterization of `IsLatticePeriodic` by lattice subgroup shifts. -/
theorem isLatticePeriodic_iff {E : Type*} (A : Matrix (Fin 2) (Fin 2) ℝ)
    (f : (Fin 2 → ℝ) → E) :
    IsLatticePeriodic A f ↔ ∀ x : Fin 2 → ℝ, ∀ r ∈ latticeSubgroup A, f (x + r) = f x :=
  Iff.rfl

/-- Integer lattice-coordinate characterization of `IsLatticePeriodic`. -/
theorem isLatticePeriodic_iff_int {E : Type*} (A : Matrix (Fin 2) (Fin 2) ℝ)
    (f : (Fin 2 → ℝ) → E) :
    IsLatticePeriodic A f ↔
      ∀ x : Fin 2 → ℝ, ∀ n : Fin 2 → ℤ, f (x + A.mulVec (fun i ↦ (n i : ℝ))) = f x := by
  constructor
  · intro h x n
    exact h x _ (mulVec_intCast_mem_latticeSubgroup A n)
  · intro h x r hr
    obtain ⟨n, rfl⟩ := (mem_latticeSubgroup A r).mp hr
    exact h x n

end Papers.arxiv_2211_12274
