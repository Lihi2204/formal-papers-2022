module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tohru Koma, "$\pi$ Flux Phase and
   Superconductivity for Lattice Fermions Coupled to Classical Gauge Fields", arXiv:2205.00835
   (v1), https://arxiv.org/abs/2205.00835. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates
public import Papers.arxiv_2205_00835.Lattice

/-!
# Fermionic Fock Space Operators, Hamiltonians, and Partition Function

This module constructs the finite-volume fermionic Fock space $\mathcal{F}(\Lambda)$, creation and
annihilation operators $a_{x,\sigma}^\dagger, a_{x,\sigma}$ satisfying the canonical
anticommutation relations, occupation number operators $n_{x,\sigma}$, Cooper-pair and Majorana-like
pair operators $\Delta_x, \Gamma_x^{(1)}, \Gamma_x^{(2)}$, the original and $\pi$-flux-shifted
Hamiltonians, and the partition function $Z_\beta^{(\Lambda)}(\tilde{A})$ from Sections 2, 3, 5,
and 6 of Tohru Koma (`arXiv:2205.00835v1`).

## Main declarations

* `Papers.arxiv_2205_00835.Mode`, `Papers.arxiv_2205_00835.FockState`,
  `Papers.arxiv_2205_00835.FockOp`: single-particle modes, Fock occupation basis states, and
  matrix operators on $\mathcal{F}(\Lambda)$.
* `Papers.arxiv_2205_00835.createOp`, `Papers.arxiv_2205_00835.annihilateOp`,
  `Papers.arxiv_2205_00835.numberOp`: fermionic creation, annihilation, and number operators
  built from `TauCeti`'s exterior creation and contraction coordinates.
* `Papers.arxiv_2205_00835.hopHamiltonian`, `Papers.arxiv_2205_00835.intHamiltonian`,
  `Papers.arxiv_2205_00835.fullHamiltonian`: original-gauge Hamiltonians
  $H_{\mathrm{hop}}^{(\Lambda)}(A)$, $H_{\mathrm{int}}^{(\Lambda)}(A)$, and $H^{(\Lambda)}(A)$.
* `Papers.arxiv_2205_00835.barHopHamiltonian`, `Papers.arxiv_2205_00835.barIntHamiltonian`,
  `Papers.arxiv_2205_00835.barFullHamiltonian`, `Papers.arxiv_2205_00835.acuteHamiltonian`:
  $\pi$-flux-shifted Hamiltonians and spin-reflection auxiliary Hamiltonian
  $\acute{H}^{(\Lambda)}(\tilde{A})$.
* `Papers.arxiv_2205_00835.cooperPairOp`, `Papers.arxiv_2205_00835.majoranaPairOp1`,
  `Papers.arxiv_2205_00835.majoranaPairOp2`, `Papers.arxiv_2205_00835.partitionFun`: pairing
  operators and strictly positive partition function $Z_\beta^{(\Lambda)}(\tilde{A})$.

## Source correspondence

* `main.tex` (`arXiv:2205.00835v1`), Section 2, Section 3,
  Section 5, and Section 6 (`Z_\beta^{(\Lambda)}`).
-/

public section

namespace Papers.arxiv_2205_00835

open scoped Matrix ComplexOrder
open Complex NormedSpace

/-! ### Fermionic Fock space and CAR operators -/

/-- Single-particle mode $(x, \sigma) \in \Lambda \times \{\uparrow, \downarrow\}$. -/
abbrev Mode (L d : ℕ) : Type := Site L d × Spin

/-- Occupation-subset basis index of the fermionic Fock space $\mathcal{F}(\Lambda)$. -/
abbrev FockState (L d : ℕ) : Type := Finset (Mode L d)

/-- Operator algebra $\mathrm{End}(\mathcal{F}(\Lambda))$ represented as matrices over Fock
occupation states. -/
abbrev FockOp (L d : ℕ) : Type := Matrix (FockState L d) (FockState L d) ℂ

section FockOperators

variable (L d : ℕ) [NeZero L]

/-- Canonical enumeration of single-particle modes used to transport `TauCeti`'s exterior-algebra
coordinates. -/
noncomputable def modeFinEquiv : Mode L d ≃ Fin (Fintype.card (Mode L d)) :=
  Fintype.equivFin (Mode L d)

/-- Basis of single-particle mode space `(Mode L d → ℂ)` indexed by `Fin (card (Mode L d))`. -/
noncomputable def modeFinBasis :
    Module.Basis (Fin (Fintype.card (Mode L d))) ℂ (Mode L d → ℂ) :=
  (Pi.basisFun ℂ (Mode L d)).reindex (modeFinEquiv L d)

@[simp]
theorem modeFinBasis_apply (m : Mode L d) :
    modeFinBasis L d (modeFinEquiv L d m) = Pi.single m 1 := by
  simp [modeFinBasis]

@[simp]
theorem modeFinBasis_coord (m : Mode L d) :
    (modeFinBasis L d).coord (modeFinEquiv L d m) = LinearMap.proj m := by
  ext f; simp [modeFinBasis]

/-- Equivalence between `FockState L d` and `Finset (Fin (card (Mode L d)))`. -/
noncomputable def fockStateFinEquiv :
    FockState L d ≃ Finset (Fin (Fintype.card (Mode L d))) :=
  Equiv.finsetCongr (modeFinEquiv L d)

/-- Algebra isomorphism from coordinate endomorphisms on `Finset (Fin N) → ℂ` to `FockOp L d`. -/
noncomputable def fockEndAlgEquiv :
    Module.End ℂ (Finset (Fin (Fintype.card (Mode L d))) → ℂ) ≃ₐ[ℂ] FockOp L d :=
  (LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ _)).trans
    (Matrix.reindexAlgEquiv ℂ ℂ (fockStateFinEquiv L d).symm)

@[simp]
theorem fockEndAlgEquiv_apply_entry
    (f : Module.End ℂ (Finset (Fin (Fintype.card (Mode L d))) → ℂ))
    (s t : FockState L d) :
    fockEndAlgEquiv L d f s t =
      f (Pi.single (fockStateFinEquiv L d t) 1) (fockStateFinEquiv L d s) := by
  simp [fockEndAlgEquiv, LinearMap.toMatrixAlgEquiv_apply]

/-- Fermion creation operator $a_{x,\sigma}^\dagger$ on $\mathcal{F}(\Lambda)$, transported from
`Module.Basis.exteriorCreation`. -/
noncomputable def createOp (x : Site L d) (σ : Spin) : FockOp L d :=
  fockEndAlgEquiv L d ((modeFinBasis L d).exteriorCreation (modeFinEquiv L d (x, σ)))

/-- Fermion annihilation operator $a_{x,\sigma}$ on $\mathcal{F}(\Lambda)$, transported from
`Module.Basis.exteriorContraction`. -/
noncomputable def annihilateOp (x : Site L d) (σ : Spin) : FockOp L d :=
  fockEndAlgEquiv L d ((modeFinBasis L d).exteriorContraction (modeFinEquiv L d (x, σ)))

theorem createOp_def (x : Site L d) (σ : Spin) :
    createOp L d x σ =
      fockEndAlgEquiv L d ((modeFinBasis L d).exteriorCreation (modeFinEquiv L d (x, σ))) := by
  rfl

theorem annihilateOp_def (x : Site L d) (σ : Spin) :
    annihilateOp L d x σ =
      fockEndAlgEquiv L d ((modeFinBasis L d).exteriorContraction (modeFinEquiv L d (x, σ))) := by
  rfl

private theorem createOp_entry_real (x : Site L d) (σ : Spin) (s t : FockState L d) :
    star (createOp L d x σ s t) = createOp L d x σ s t := by
  classical
  rw [createOp_def, fockEndAlgEquiv_apply_entry, Module.Basis.exteriorCreation_apply]
  split_ifs
  · simp only [Units.smul_def, zsmul_eq_mul, Pi.single_apply]
    split_ifs <;> simp
  · simp

private theorem annihilateOp_entry_real (x : Site L d) (σ : Spin) (s t : FockState L d) :
    star (annihilateOp L d x σ s t) = annihilateOp L d x σ s t := by
  classical
  rw [annihilateOp_def, fockEndAlgEquiv_apply_entry, Module.Basis.exteriorContraction_apply]
  split_ifs
  · simp
  · simp only [Units.smul_def, zsmul_eq_mul, Pi.single_apply]
    split_ifs <;> simp

@[simp]
theorem map_starRingEnd_createOp (x : Site L d) (σ : Spin) :
    (createOp L d x σ).map (starRingEnd ℂ) = createOp L d x σ := by
  ext s t; exact createOp_entry_real L d x σ s t

@[simp]
theorem map_starRingEnd_annihilateOp (x : Site L d) (σ : Spin) :
    (annihilateOp L d x σ).map (starRingEnd ℂ) = annihilateOp L d x σ := by
  ext s t; exact annihilateOp_entry_real L d x σ s t

theorem map_star_createOp (x : Site L d) (σ : Spin) :
    (createOp L d x σ).map star = createOp L d x σ :=
  map_starRingEnd_createOp L d x σ

theorem map_star_annihilateOp (x : Site L d) (σ : Spin) :
    (annihilateOp L d x σ).map star = annihilateOp L d x σ :=
  map_starRingEnd_annihilateOp L d x σ

/-- The Hermitian adjoint of $a_{x,\sigma}$ is $a_{x,\sigma}^\dagger$. -/
@[simp]
theorem conjTranspose_annihilateOp (x : Site L d) (σ : Spin) :
    (annihilateOp L d x σ)ᴴ = createOp L d x σ := by
  classical
  ext s t
  rw [Matrix.conjTranspose_apply, annihilateOp_entry_real, createOp_def, annihilateOp_def,
    fockEndAlgEquiv_apply_entry, fockEndAlgEquiv_apply_entry]
  set b := modeFinBasis L d
  set k := modeFinEquiv L d (x, σ)
  set S := fockStateFinEquiv L d s
  set T := fockStateFinEquiv L d t
  let φT : Finset (Fin (Fintype.card (Mode L d))) → ℂ := Pi.single T 1
  let φS : Finset (Fin (Fintype.card (Mode L d))) → ℂ := Pi.single S 1
  have h := b.sum_exteriorCreation_apply_mul k φT φS
  have hlhs : ∑ r, b.exteriorCreation k φT r * φS r = b.exteriorCreation k φT S := by
    rw [Fintype.sum_eq_single S]
    · simp [φS]
    · intro r hr; simp [φS, Pi.single_eq_of_ne hr]
  have hrhs : ∑ r, φT r * b.exteriorContraction k φS r = b.exteriorContraction k φS T := by
    rw [Fintype.sum_eq_single T]
    · simp [φT]
    · intro r hr; simp [φT, Pi.single_eq_of_ne hr]
  rw [hlhs, hrhs] at h
  exact h.symm

/-- The Hermitian adjoint of $a_{x,\sigma}^\dagger$ is $a_{x,\sigma}$. -/
@[simp]
theorem conjTranspose_createOp (x : Site L d) (σ : Spin) :
    (createOp L d x σ)ᴴ = annihilateOp L d x σ := by
  rw [← conjTranspose_annihilateOp, Matrix.conjTranspose_conjTranspose]

/-- Canonical anticommutation relation $\{a_{x,\sigma}, a_{x',\sigma'}^\dagger\} =
\delta_{x,x'}\delta_{\sigma,\sigma'}$ (`main.tex` Equation (2.2)). -/
theorem annihilateOp_mul_createOp_add_swap (x x' : Site L d) (σ σ' : Spin) :
    annihilateOp L d x σ * createOp L d x' σ' +
        createOp L d x' σ' * annihilateOp L d x σ =
      if x = x' ∧ σ = σ' then 1 else 0 := by
  rw [annihilateOp_def, createOp_def, ← map_mul, ← map_mul, ← map_add, add_comm,
    Module.Basis.exteriorCreation_mul_exteriorContraction_add_swap]
  have hinj : (modeFinEquiv L d (x', σ') = modeFinEquiv L d (x, σ)) ↔ (x = x' ∧ σ = σ') := by
    rw [(modeFinEquiv L d).apply_eq_iff_eq, Prod.mk.injEq, eq_comm, @eq_comm _ σ' σ]
  simp only [hinj]
  split_ifs
  · exact map_one _
  · exact map_zero _

theorem createOp_mul_annihilateOp_add_swap (x x' : Site L d) (σ σ' : Spin) :
    createOp L d x σ * annihilateOp L d x' σ' +
        annihilateOp L d x' σ' * createOp L d x σ =
      if x = x' ∧ σ = σ' then 1 else 0 := by
  rw [add_comm, annihilateOp_mul_createOp_add_swap]
  split_ifs <;> tauto

/-- Canonical anticommutation relation $\{a_{x,\sigma}, a_{x',\sigma'}\} = 0$
(`main.tex` Equation (2.2)). -/
theorem annihilateOp_mul_annihilateOp_add_swap (x x' : Site L d) (σ σ' : Spin) :
    annihilateOp L d x σ * annihilateOp L d x' σ' +
        annihilateOp L d x' σ' * annihilateOp L d x σ = 0 := by
  rw [annihilateOp_def, annihilateOp_def, ← map_mul, ← map_mul, ← map_add,
    Module.Basis.exteriorContraction_mul_exteriorContraction_add_swap, map_zero]

/-- Canonical anticommutation relation $\{a_{x,\sigma}^\dagger, a_{x',\sigma'}^\dagger\} = 0$. -/
theorem createOp_mul_createOp_add_swap (x x' : Site L d) (σ σ' : Spin) :
    createOp L d x σ * createOp L d x' σ' +
        createOp L d x' σ' * createOp L d x σ = 0 := by
  rw [createOp_def, createOp_def, ← map_mul, ← map_mul, ← map_add,
    Module.Basis.exteriorCreation_mul_exteriorCreation_add_swap, map_zero]

@[simp]
theorem annihilateOp_mul_self (x : Site L d) (σ : Spin) :
    annihilateOp L d x σ * annihilateOp L d x σ = 0 := by
  have h := annihilateOp_mul_annihilateOp_add_swap L d x x σ σ
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

@[simp]
theorem createOp_mul_self (x : Site L d) (σ : Spin) :
    createOp L d x σ * createOp L d x σ = 0 := by
  have h := createOp_mul_createOp_add_swap L d x x σ σ
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

theorem annihilateOp_comm_neg (x x' : Site L d) (σ σ' : Spin) :
    annihilateOp L d x σ * annihilateOp L d x' σ' =
      -(annihilateOp L d x' σ' * annihilateOp L d x σ) :=
  eq_neg_of_add_eq_zero_left (annihilateOp_mul_annihilateOp_add_swap L d x x' σ σ')

theorem createOp_comm_neg (x x' : Site L d) (σ σ' : Spin) :
    createOp L d x σ * createOp L d x' σ' =
      -(createOp L d x' σ' * createOp L d x σ) :=
  eq_neg_of_add_eq_zero_left (createOp_mul_createOp_add_swap L d x x' σ σ')

theorem annihilateOp_mul_createOp_of_ne {x x' : Site L d} {σ σ' : Spin}
    (hne : (x, σ) ≠ (x', σ')) :
    annihilateOp L d x σ * createOp L d x' σ' =
      -(createOp L d x' σ' * annihilateOp L d x σ) := by
  have h := annihilateOp_mul_createOp_add_swap L d x x' σ σ'
  have hcond : ¬ (x = x' ∧ σ = σ') := fun ⟨hx, hσ⟩ ↦ hne (Prod.ext hx hσ)
  rw [ite_eq_right hcond] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Fermion number operator $n_{x,\sigma} := a_{x,\sigma}^\dagger a_{x,\sigma}$
(`main.tex` Equation (2.3)). -/
noncomputable def numberOp (x : Site L d) (σ : Spin) : FockOp L d :=
  createOp L d x σ * annihilateOp L d x σ

theorem numberOp_def (x : Site L d) (σ : Spin) :
    numberOp L d x σ = createOp L d x σ * annihilateOp L d x σ := by rfl

/-- Explicit diagonal representation of $n_{x,\sigma}$ in the Fock occupation basis. -/
theorem numberOp_eq_diagonal (x : Site L d) (σ : Spin) :
    numberOp L d x σ =
      Matrix.diagonal (fun s : FockState L d ↦ if (x, σ) ∈ s then 1 else 0) := by
  classical
  ext s t
  rw [numberOp_def, createOp_def, annihilateOp_def, ← map_mul, fockEndAlgEquiv_apply_entry,
    Module.Basis.exteriorCreation_mul_exteriorContraction_self_apply, Matrix.diagonal_apply,
    Pi.single_apply]
  have hmem : modeFinEquiv L d (x, σ) ∈ fockStateFinEquiv L d s ↔ (x, σ) ∈ s := by
    simp [fockStateFinEquiv]
  simp only [hmem, (fockStateFinEquiv L d).apply_eq_iff_eq]
  split_ifs <;> simp_all

@[simp]
theorem conjTranspose_numberOp (x : Site L d) (σ : Spin) :
    (numberOp L d x σ)ᴴ = numberOp L d x σ := by
  rw [numberOp_def, Matrix.conjTranspose_mul, conjTranspose_annihilateOp, conjTranspose_createOp]

theorem isHermitian_numberOp (x : Site L d) (σ : Spin) :
    (numberOp L d x σ).IsHermitian :=
  conjTranspose_numberOp L d x σ

@[simp]
theorem numberOp_mul_self (x : Site L d) (σ : Spin) :
    numberOp L d x σ * numberOp L d x σ = numberOp L d x σ := by
  rw [numberOp_eq_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext s; split_ifs <;> simp

theorem commute_numberOp (x y : Site L d) (σ τ : Spin) :
    Commute (numberOp L d x σ) (numberOp L d y τ) := by
  change numberOp L d x σ * numberOp L d y τ = numberOp L d y τ * numberOp L d x σ
  rw [numberOp_eq_diagonal, numberOp_eq_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext s; exact mul_comm _ _

theorem numberOp_mul_annihilateOp_self (x : Site L d) (σ : Spin) :
    numberOp L d x σ * annihilateOp L d x σ = 0 := by
  rw [numberOp_def, Matrix.mul_assoc, annihilateOp_mul_self, Matrix.mul_zero]

theorem annihilateOp_mul_numberOp_self (x : Site L d) (σ : Spin) :
    annihilateOp L d x σ * numberOp L d x σ = annihilateOp L d x σ := by
  have h := annihilateOp_mul_createOp_add_swap L d x x σ σ
  simp only [and_self, ↓reduceIte] at h
  have h1 : annihilateOp L d x σ * createOp L d x σ =
      1 - createOp L d x σ * annihilateOp L d x σ := eq_sub_of_add_eq h
  rw [numberOp_def, ← Matrix.mul_assoc, h1, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    annihilateOp_mul_self, Matrix.mul_zero, sub_zero]

theorem commute_numberOp_annihilateOp_of_ne {x y : Site L d} {σ τ : Spin}
    (hne : (x, σ) ≠ (y, τ)) :
    Commute (numberOp L d x σ) (annihilateOp L d y τ) := by
  change numberOp L d x σ * annihilateOp L d y τ = annihilateOp L d y τ * numberOp L d x σ
  have hc : createOp L d x σ * annihilateOp L d y τ =
      -(annihilateOp L d y τ * createOp L d x σ) := by
    rw [annihilateOp_mul_createOp_of_ne L d hne.symm, neg_neg]
  rw [numberOp_def, Matrix.mul_assoc, annihilateOp_comm_neg L d x y σ τ,
    Matrix.mul_neg, ← Matrix.mul_assoc, hc, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

theorem commute_numberOp_createOp_of_ne {x y : Site L d} {σ τ : Spin}
    (hne : (x, σ) ≠ (y, τ)) :
    Commute (numberOp L d x σ) (createOp L d y τ) := by
  change numberOp L d x σ * createOp L d y τ = createOp L d y τ * numberOp L d x σ
  have h := congrArg Matrix.conjTranspose (commute_numberOp_annihilateOp_of_ne L d hne).eq
  simp only [Matrix.conjTranspose_mul, conjTranspose_annihilateOp, conjTranspose_numberOp] at h
  exact h.symm

end FockOperators

/-! ### Section 2 & Section 3 Hamiltonians -/

section Hamiltonians

/-- Hopping term on an unordered nearest-neighbor bond $\{x, y\}$ in the original gauge $A$:
$a_{x,\sigma}^\dagger e^{i A_{x,y}} a_{y,\sigma} +
a_{y,\sigma}^\dagger e^{-i A_{x,y}} a_{x,\sigma}$. -/
noncomputable def hopBondOp {L d : ℕ} [NeZero L] (A : GaugeField L d) (σ : Spin) :
    Sym2 (Site L d) → FockOp L d :=
  Sym2.lift
    ⟨fun x y ↦
        Complex.exp (I * (A x y : ℂ)) • (createOp L d x σ * annihilateOp L d y σ) +
          Complex.exp (-I * (A x y : ℂ)) • (createOp L d y σ * annihilateOp L d x σ),
      fun x y ↦ by
        dsimp only
        rw [A.map_swap x y]
        push_cast
        ring_nf
        rw [add_comm]⟩

@[simp]
theorem hopBondOp_mk {L d : ℕ} [NeZero L] (A : GaugeField L d) (σ : Spin) (x y : Site L d) :
    hopBondOp A σ s(x, y) =
      Complex.exp (I * (A x y : ℂ)) • (createOp L d x σ * annihilateOp L d y σ) +
        Complex.exp (-I * (A x y : ℂ)) • (createOp L d y σ * annihilateOp L d x σ) := by rfl

/-- Cooper-pair annihilation operator $\Delta_x := a_{x,\downarrow} a_{x,\uparrow}$ at site $x$. -/
noncomputable def cooperPairOp (L d : ℕ) [NeZero L] (x : Site L d) : FockOp L d :=
  annihilateOp L d x .down * annihilateOp L d x .up

theorem cooperPairOp_def (L d : ℕ) [NeZero L] (x : Site L d) :
    cooperPairOp L d x = annihilateOp L d x .down * annihilateOp L d x .up := by rfl

@[simp]
theorem conjTranspose_cooperPairOp (L d : ℕ) [NeZero L] (x : Site L d) :
    (cooperPairOp L d x)ᴴ = createOp L d x .up * createOp L d x .down := by
  rw [cooperPairOp_def, Matrix.conjTranspose_mul, conjTranspose_annihilateOp,
    conjTranspose_annihilateOp]

/-- BCS pairing bond operator on an unordered bond $\{x, y\}$:
$e^{2i A_{x,y}} a_{x,\uparrow}^\dagger a_{x,\downarrow}^\dagger a_{y,\downarrow} a_{y,\uparrow} +
e^{-2i A_{x,y}} a_{y,\uparrow}^\dagger a_{y,\downarrow}^\dagger a_{x,\downarrow} a_{x,\uparrow}$. -/
noncomputable def intBondOp {L d : ℕ} [NeZero L] (A : GaugeField L d) :
    Sym2 (Site L d) → FockOp L d :=
  Sym2.lift
    ⟨fun x y ↦
        Complex.exp (2 * I * (A x y : ℂ)) •
            ((cooperPairOp L d x)ᴴ * cooperPairOp L d y) +
          Complex.exp (-2 * I * (A x y : ℂ)) •
            ((cooperPairOp L d y)ᴴ * cooperPairOp L d x),
      fun x y ↦ by
        dsimp only
        rw [A.map_swap x y]
        push_cast
        ring_nf
        rw [add_comm]⟩

@[simp]
theorem intBondOp_mk {L d : ℕ} [NeZero L] (A : GaugeField L d) (x y : Site L d) :
    intBondOp A s(x, y) =
      Complex.exp (2 * I * (A x y : ℂ)) •
          ((cooperPairOp L d x)ᴴ * cooperPairOp L d y) +
        Complex.exp (-2 * I * (A x y : ℂ)) •
          ((cooperPairOp L d y)ᴴ * cooperPairOp L d x) := by rfl

variable (L d : ℕ) [NeZero L]

/-- Original-gauge hopping Hamiltonian $H_{\mathrm{hop}}^{(\Lambda)}(A)$
(`main.tex` `\label{Hhop}`). -/
noncomputable def hopHamiltonian (κ : ℝ) (A : GaugeField L d) : FockOp L d :=
  (κ : ℂ) • ∑ σ : Spin, ∑ b ∈ nearestNeighborBonds L d, hopBondOp A σ b

theorem hopHamiltonian_def (κ : ℝ) (A : GaugeField L d) :
    hopHamiltonian L d κ A =
      (κ : ℂ) • ∑ σ : Spin, ∑ b ∈ nearestNeighborBonds L d, hopBondOp A σ b := by rfl

/-- Original-gauge BCS interaction Hamiltonian $H_{\mathrm{int}}^{(\Lambda)}(A)$
(`main.tex` `\label{Hint}`). -/
noncomputable def intHamiltonian (g : ℝ) (A : GaugeField L d) : FockOp L d :=
  (-(g : ℂ)) • ∑ b ∈ nearestNeighborBonds L d, intBondOp A b

theorem intHamiltonian_def (g : ℝ) (A : GaugeField L d) :
    intHamiltonian L d g A = (-(g : ℂ)) • ∑ b ∈ nearestNeighborBonds L d, intBondOp A b := by rfl

/-- Full original-gauge Hamiltonian $H^{(\Lambda)}(A) = H_{\mathrm{hop}}^{(\Lambda)}(A) +
H_{\mathrm{int}}^{(\Lambda)}(A) + K \sum_{\wp \subset \Lambda} \cos F_\wp$
(`main.tex` Equation (2.5)). -/
noncomputable def fullHamiltonian (κ g K : ℝ) (A : GaugeField L d) : FockOp L d :=
  hopHamiltonian L d κ A + intHamiltonian L d g A +
    ((K * ∑ p : Plaquette L d, Real.cos (plaquetteFlux A p) : ℝ) : ℂ) • (1 : FockOp L d)

theorem fullHamiltonian_def (κ g K : ℝ) (A : GaugeField L d) :
    fullHamiltonian L d κ g K A =
      hopHamiltonian L d κ A + intHamiltonian L d g A +
        ((K * ∑ p : Plaquette L d, Real.cos (plaquetteFlux A p) : ℝ) : ℂ) •
          (1 : FockOp L d) := by rfl

/-- $\pi$-flux-shifted interaction Hamiltonian $\bar{H}_{\mathrm{int}}^{(\Lambda)}(\tilde{A})$
(`main.tex` `\label{tildeHint}`). -/
noncomputable def barIntHamiltonian (g : ℝ) (tildeA : GaugeField L d) : FockOp L d :=
  (g : ℂ) • ∑ b ∈ nearestNeighborBonds L d, intBondOp tildeA b

theorem barIntHamiltonian_def (g : ℝ) (tildeA : GaugeField L d) :
    barIntHamiltonian L d g tildeA =
      (g : ℂ) • ∑ b ∈ nearestNeighborBonds L d, intBondOp tildeA b := by rfl

/-- Single-spin, single-direction part of $\bar{H}_{\mathrm{hop}}^{(\Lambda)}(\tilde{A})$. -/
noncomputable def barHopSpinStep (κ : ℝ) (σ : Spin) (i : Fin d)
    (tildeA : GaugeField L d) : FockOp L d :=
  (I * (κ : ℂ)) • ∑ x : Site L d,
    ((-1 : ℂ) ^ thetaPhase L d i x) •
      (Complex.exp (I * (tildeA x (x + unitVec L d i) : ℂ)) •
          (createOp L d x σ * annihilateOp L d (x + unitVec L d i) σ) -
        Complex.exp (-I * (tildeA x (x + unitVec L d i) : ℂ)) •
          (createOp L d (x + unitVec L d i) σ * annihilateOp L d x σ))

theorem barHopSpinStep_def (κ : ℝ) (σ : Spin) (i : Fin d) (tildeA : GaugeField L d) :
    barHopSpinStep L d κ σ i tildeA =
      (I * (κ : ℂ)) • ∑ x : Site L d,
        ((-1 : ℂ) ^ thetaPhase L d i x) •
          (Complex.exp (I * (tildeA x (x + unitVec L d i) : ℂ)) •
              (createOp L d x σ * annihilateOp L d (x + unitVec L d i) σ) -
            Complex.exp (-I * (tildeA x (x + unitVec L d i) : ℂ)) •
              (createOp L d (x + unitVec L d i) σ * annihilateOp L d x σ)) := by rfl

/-- Spin-$\sigma$ part $\bar{H}_{\mathrm{hop},\sigma}^{(\Lambda)}(\tilde{A})$ of the
$\pi$-flux-shifted hopping Hamiltonian (`main.tex` line 466). -/
noncomputable def barHopSpinHamiltonian (κ : ℝ) (σ : Spin)
    (tildeA : GaugeField L d) : FockOp L d :=
  ∑ i : Fin d, barHopSpinStep L d κ σ i tildeA

theorem barHopSpinHamiltonian_def (κ : ℝ) (σ : Spin) (tildeA : GaugeField L d) :
    barHopSpinHamiltonian L d κ σ tildeA =
      ∑ i : Fin d, barHopSpinStep L d κ σ i tildeA := by rfl

/-- $\pi$-flux-shifted hopping Hamiltonian $\bar{H}_{\mathrm{hop}}^{(\Lambda)}(\tilde{A})$
(`main.tex` `\label{tildeHhop}`). -/
noncomputable def barHopHamiltonian (κ : ℝ) (tildeA : GaugeField L d) : FockOp L d :=
  ∑ σ : Spin, barHopSpinHamiltonian L d κ σ tildeA

theorem barHopHamiltonian_def (κ : ℝ) (tildeA : GaugeField L d) :
    barHopHamiltonian L d κ tildeA = ∑ σ : Spin, barHopSpinHamiltonian L d κ σ tildeA := by rfl

/-- Full $\pi$-flux-shifted Hamiltonian $\bar{H}^{(\Lambda)}(\tilde{A}) :=
\bar{H}_{\mathrm{hop}}^{(\Lambda)}(\tilde{A}) + \bar{H}_{\mathrm{int}}^{(\Lambda)}(\tilde{A}) -
K \sum_{\wp \subset \Lambda} \cos \tilde{F}_\wp$ (`main.tex` `\label{fullbarHtildeA}`). -/
noncomputable def barFullHamiltonian (κ g K : ℝ) (tildeA : GaugeField L d) : FockOp L d :=
  barHopHamiltonian L d κ tildeA + barIntHamiltonian L d g tildeA -
    ((K * ∑ p : Plaquette L d, Real.cos (plaquetteFlux tildeA p) : ℝ) : ℂ) • (1 : FockOp L d)

theorem barFullHamiltonian_def (κ g K : ℝ) (tildeA : GaugeField L d) :
    barFullHamiltonian L d κ g K tildeA =
      barHopHamiltonian L d κ tildeA + barIntHamiltonian L d g tildeA -
        ((K * ∑ p : Plaquette L d, Real.cos (plaquetteFlux tildeA p) : ℝ) : ℂ) •
          (1 : FockOp L d) := by rfl

/-- Auxiliary spin-reflection Hamiltonian $\acute{H}^{(\Lambda)}(\tilde{A}) :=
\bar{H}_{\mathrm{hop},\uparrow}^{(\Lambda)}(\tilde{A}) +
\bar{H}_{\mathrm{hop},\downarrow}^{(\Lambda)}(-\tilde{A}) + \bar{H}_{\mathrm{int}}^{(\Lambda)}(0)$
(`main.tex` `\label{Hacute}`). -/
noncomputable def acuteHamiltonian (κ g : ℝ) (tildeA : GaugeField L d) : FockOp L d :=
  barHopSpinHamiltonian L d κ .up tildeA +
    barHopSpinHamiltonian L d κ .down (-tildeA) +
    barIntHamiltonian L d g 0

theorem acuteHamiltonian_def (κ g : ℝ) (tildeA : GaugeField L d) :
    acuteHamiltonian L d κ g tildeA =
      barHopSpinHamiltonian L d κ .up tildeA +
        barHopSpinHamiltonian L d κ .down (-tildeA) +
        barIntHamiltonian L d g 0 := by rfl

@[simp]
theorem acuteHamiltonian_zero (κ g : ℝ) :
    acuteHamiltonian L d κ g 0 =
      barHopHamiltonian L d κ 0 + barIntHamiltonian L d g 0 := by
  rw [acuteHamiltonian_def, neg_zero, barHopHamiltonian_def, sum_spin]

/-- First Majorana-like on-site pair operator $\Gamma_x^{(1)} :=
a_{x,\uparrow}^\dagger a_{x,\downarrow}^\dagger + a_{x,\downarrow} a_{x,\uparrow}$
(`main.tex` `\label{Gamma}`). -/
noncomputable def majoranaPairOp1 (x : Site L d) : FockOp L d :=
  (cooperPairOp L d x)ᴴ + cooperPairOp L d x

theorem majoranaPairOp1_def (x : Site L d) :
    majoranaPairOp1 L d x = (cooperPairOp L d x)ᴴ + cooperPairOp L d x := by rfl

/-- Second Majorana-like on-site pair operator $\Gamma_x^{(2)} :=
i(a_{x,\uparrow}^\dagger a_{x,\downarrow}^\dagger - a_{x,\downarrow} a_{x,\uparrow})$
(`main.tex` `\label{Gamma}`). -/
noncomputable def majoranaPairOp2 (x : Site L d) : FockOp L d :=
  I • ((cooperPairOp L d x)ᴴ - cooperPairOp L d x)

theorem majoranaPairOp2_def (x : Site L d) :
    majoranaPairOp2 L d x = I • ((cooperPairOp L d x)ᴴ - cooperPairOp L d x) := by rfl

/-! ### Hermiticity and partition function -/

private theorem conj_exp_coeff_I_mul_real (c r : ℝ) :
    star (Complex.exp ((c : ℂ) * I * (r : ℂ))) = Complex.exp (-(c : ℂ) * I * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

theorem isHermitian_hopBondOp (A : GaugeField L d) (σ : Spin)
    (b : Sym2 (Site L d)) : (hopBondOp A σ b).IsHermitian := by
  refine Sym2.ind (fun x y ↦ ?_) b
  have h1 := conj_exp_coeff_I_mul_real 1 (A x y)
  have h2 := conj_exp_coeff_I_mul_real (-1) (A x y)
  simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul, neg_neg] at h1 h2
  simp only [Matrix.IsHermitian, hopBondOp_mk, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, conjTranspose_annihilateOp,
    conjTranspose_createOp, h1, h2]
  exact add_comm _ _

theorem isHermitian_intBondOp (A : GaugeField L d)
    (b : Sym2 (Site L d)) : (intBondOp A b).IsHermitian := by
  refine Sym2.ind (fun x y ↦ ?_) b
  have h1 := conj_exp_coeff_I_mul_real 2 (A x y)
  have h2 := conj_exp_coeff_I_mul_real (-2) (A x y)
  push_cast at h1 h2
  rw [neg_neg] at h2
  simp only [Matrix.IsHermitian, intBondOp_mk, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    h1, h2]
  exact add_comm _ _

theorem isHermitian_hopHamiltonian (κ : ℝ) (A : GaugeField L d) :
    (hopHamiltonian L d κ A).IsHermitian := by
  rw [Matrix.IsHermitian, hopHamiltonian_def, Matrix.conjTranspose_smul]
  simp only [Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦
    Finset.sum_congr rfl fun b _ ↦ isHermitian_hopBondOp L d A σ b

theorem isHermitian_intHamiltonian (g : ℝ) (A : GaugeField L d) :
    (intHamiltonian L d g A).IsHermitian := by
  rw [Matrix.IsHermitian, intHamiltonian_def, Matrix.conjTranspose_smul]
  simp only [star_neg, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_sum]
  congr 1
  exact Finset.sum_congr rfl fun b _ ↦ isHermitian_intBondOp L d A b

theorem isHermitian_barIntHamiltonian (g : ℝ) (tildeA : GaugeField L d) :
    (barIntHamiltonian L d g tildeA).IsHermitian := by
  rw [Matrix.IsHermitian, barIntHamiltonian_def, Matrix.conjTranspose_smul]
  simp only [Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_sum]
  congr 1
  exact Finset.sum_congr rfl fun b _ ↦ isHermitian_intBondOp L d tildeA b

theorem isHermitian_barHopSpinStep (κ : ℝ) (σ : Spin) (i : Fin d) (tildeA : GaugeField L d) :
    (barHopSpinStep L d κ σ i tildeA).IsHermitian := by
  rw [Matrix.IsHermitian, barHopSpinStep_def, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum]
  have hIκ : star (I * (κ : ℂ)) = -(I * (κ : ℂ)) := by
    rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have hsum :
      ∑ x : Site L d,
          (((-1 : ℂ) ^ thetaPhase L d i x) •
            (Complex.exp (I * (tildeA x (x + unitVec L d i) : ℂ)) •
                (createOp L d x σ * annihilateOp L d (x + unitVec L d i) σ) -
              Complex.exp (-I * (tildeA x (x + unitVec L d i) : ℂ)) •
                (createOp L d (x + unitVec L d i) σ * annihilateOp L d x σ)))ᴴ =
        -∑ x : Site L d,
          ((-1 : ℂ) ^ thetaPhase L d i x) •
            (Complex.exp (I * (tildeA x (x + unitVec L d i) : ℂ)) •
                (createOp L d x σ * annihilateOp L d (x + unitVec L d i) σ) -
              Complex.exp (-I * (tildeA x (x + unitVec L d i) : ℂ)) •
                (createOp L d (x + unitVec L d i) σ * annihilateOp L d x σ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hθ : star ((-1 : ℂ) ^ thetaPhase L d i x) = (-1 : ℂ) ^ thetaPhase L d i x := by
      rw [Complex.star_def, map_zpow₀]; simp
    have h1 := conj_exp_coeff_I_mul_real 1 (tildeA x (x + unitVec L d i))
    have h2 := conj_exp_coeff_I_mul_real (-1) (tildeA x (x + unitVec L d i))
    simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul, neg_neg] at h1 h2
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      conjTranspose_annihilateOp, conjTranspose_createOp, hθ, h1, h2]
    rw [← smul_neg, neg_sub]
  rw [hIκ, hsum, smul_neg, neg_smul, neg_neg]

theorem isHermitian_barHopSpinHamiltonian (κ : ℝ) (σ : Spin) (tildeA : GaugeField L d) :
    (barHopSpinHamiltonian L d κ σ tildeA).IsHermitian := by
  rw [Matrix.IsHermitian, barHopSpinHamiltonian_def, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ isHermitian_barHopSpinStep L d κ σ i tildeA

theorem isHermitian_barHopHamiltonian (κ : ℝ) (tildeA : GaugeField L d) :
    (barHopHamiltonian L d κ tildeA).IsHermitian := by
  rw [Matrix.IsHermitian, barHopHamiltonian_def, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ isHermitian_barHopSpinHamiltonian L d κ σ tildeA

theorem isHermitian_acuteHamiltonian (κ g : ℝ) (tildeA : GaugeField L d) :
    (acuteHamiltonian L d κ g tildeA).IsHermitian :=
  ((isHermitian_barHopSpinHamiltonian L d κ .up tildeA).add
    (isHermitian_barHopSpinHamiltonian L d κ .down (-tildeA))).add
    (isHermitian_barIntHamiltonian L d g 0)

theorem isHermitian_majoranaPairOp1 (x : Site L d) :
    (majoranaPairOp1 L d x).IsHermitian := by
  rw [Matrix.IsHermitian, majoranaPairOp1_def, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm]

theorem isHermitian_majoranaPairOp2 (x : Site L d) :
    (majoranaPairOp2 L d x).IsHermitian := by
  have hI : star (I : ℂ) = -I := Complex.conj_I
  rw [Matrix.IsHermitian, majoranaPairOp2_def, Matrix.conjTranspose_smul, hI,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, neg_smul, ← smul_neg, neg_sub]

end Hamiltonians

section PartitionFunction

/-- Real-valued trace $\mathrm{Re}\,\mathrm{Tr}\,\exp(-\beta H)$ of the Gibbs operator of a
Hermitian matrix $H$, whose complex cast equals $\mathrm{Tr}\,\exp(-\beta H)$. -/
noncomputable def gibbsTrace {n : Type*} [Fintype n] [DecidableEq n]
    (β : ℝ) (H : Matrix n n ℂ) : ℝ :=
  RCLike.re (NormedSpace.exp ((-β : ℝ) • H)).trace

theorem gibbsTrace_def {n : Type*} [Fintype n] [DecidableEq n] (β : ℝ) (H : Matrix n n ℂ) :
    gibbsTrace β H = RCLike.re (NormedSpace.exp ((-β : ℝ) • H)).trace := by rfl

theorem ofReal_gibbsTrace {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (β : ℝ) :
    ((gibbsTrace β H : ℝ) : ℂ) = (NormedSpace.exp ((-β : ℝ) • H)).trace := by
  have hexp : (NormedSpace.exp ((-β : ℝ) • H)).IsHermitian :=
    (hH.smul (IsSelfAdjoint.all (-β : ℝ))).exp
  exact RCLike.conj_eq_iff_re.mp (by rw [← RCLike.star_def, ← Matrix.trace_conjTranspose, hexp.eq])

theorem gibbsTrace_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (β : ℝ) :
    0 < gibbsTrace β H := by
  have hpos : (0 : ℂ) < (NormedSpace.exp ((-β : ℝ) • H)).trace :=
    (hH.smul (IsSelfAdjoint.all (-β : ℝ))).trace_exp_pos
  rw [← ofReal_gibbsTrace hH β] at hpos
  exact (Complex.lt_def.mp hpos).1

variable (L d : ℕ) [NeZero L]

/-- Fermionic partition function
$Z_\beta^{(\Lambda)}(\tilde{A}) :=
\mathrm{Tr}\,\exp\bigl[-\beta\bigl(\bar{H}_{\mathrm{hop}}^{(\Lambda)}(\tilde{A}) +
\bar{H}_{\mathrm{int}}^{(\Lambda)}(\tilde{A})\bigr)\bigr]$ (`main.tex` Section 6). -/
noncomputable def partitionFun (κ g β : ℝ) (tildeA : GaugeField L d) : ℝ :=
  gibbsTrace β (barHopHamiltonian L d κ tildeA + barIntHamiltonian L d g tildeA)

theorem partitionFun_def (κ g β : ℝ) (tildeA : GaugeField L d) :
    partitionFun L d κ g β tildeA =
      gibbsTrace β (barHopHamiltonian L d κ tildeA + barIntHamiltonian L d g tildeA) := by rfl

theorem ofReal_partitionFun (κ g β : ℝ) (tildeA : GaugeField L d) :
    ((partitionFun L d κ g β tildeA : ℝ) : ℂ) =
      (NormedSpace.exp ((-β : ℝ) •
        (barHopHamiltonian L d κ tildeA + barIntHamiltonian L d g tildeA))).trace :=
  ofReal_gibbsTrace
    ((isHermitian_barHopHamiltonian L d κ tildeA).add
      (isHermitian_barIntHamiltonian L d g tildeA)) β

theorem partitionFun_pos (κ g β : ℝ) (tildeA : GaugeField L d) :
    0 < partitionFun L d κ g β tildeA :=
  gibbsTrace_pos
    ((isHermitian_barHopHamiltonian L d κ tildeA).add
      (isHermitian_barIntHamiltonian L d g tildeA)) β

end PartitionFunction

end Papers.arxiv_2205_00835
