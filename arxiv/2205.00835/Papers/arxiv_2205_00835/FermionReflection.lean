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

public import Papers.arxiv_2205_00835.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.Sum.Order
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Fermionic Reflection Positivity and Bipartite Euler–Trotter Trace Bound

This module develops the reusable fermionic reflection-positivity and Euler–Trotter engine
underlying both spin-space reflection positivity (Section 4) and real-space reflection positivity
(Section 5) in Tohru Koma, *$\pi$ Flux Phase and Superconductivity for Lattice Fermions Coupled to
Classical Gauge Fields* (`arXiv:2205.00835v1`).

## Main declarations

* `Papers.arxiv_2205_00835.fockParityOp`, `Papers.arxiv_2205_00835.IsEvenFockOp`,
  `Papers.arxiv_2205_00835.IsOddFockOp`: fermionic number-parity operator $(-1)^N$ on
  $\mathcal{F}(\Lambda)$ and $\mathbb{Z}/2\mathbb{Z}$-graded operator parity predicates.
* `Papers.arxiv_2205_00835.modePermUnitary`, `Papers.arxiv_2205_00835.fockReflection`:
  exterior-algebra mode-permutation unitary and anti-linear Jaffe–Pedrocchi reflection
  automorphism $\vartheta$.
* `Papers.arxiv_2205_00835.InModeAlg`,
  `Papers.arxiv_2205_00835.trace_mul_fockReflection_self_nonneg`,
  `Papers.arxiv_2205_00835.norm_sum_trace_mul_fockReflection_sq_le`: mode-localized fermion
  subalgebras $\mathfrak{A}(S)$, graded commutation on disjoint mode sets, Jaffe–Pedrocchi
  reflection positivity, and the Schwarz inequality.
* `Papers.arxiv_2205_00835.tendsto_euler_trotter_pow`: matrix Euler–Trotter product formula
  $\lim_{M \to \infty} \bigl((1 + M^{-1} C) \exp(M^{-1} A) \exp(M^{-1} B)\bigr)^M = \exp(C+A+B)$.
* `Papers.arxiv_2205_00835.norm_trace_exp_sq_le_of_fermion_reflection`: master bipartite
  fermionic reflection trace inequality with even and odd boundary-crossing terms.

## Source correspondence

* `main.tex` (`arXiv:2205.00835v1`), Section 4 (Equations
  (4.1)–(4.2), (4.8)–(4.20)) and
  Section 5 (Equations (5.1)–(5.2)).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2205_00835

open scoped Matrix Kronecker
open Complex NormedSpace

/-! ### Fermionic parity grading -/

/-- Fermionic parity operator $(-1)^N$ on $\mathcal{F}(\Lambda)$, diagonal in the occupation basis
with eigenvalue $(-1)^{|s|}$. -/
noncomputable def fockParityOp (L d : ℕ) : FockOp L d :=
  Matrix.diagonal (fun s : FockState L d ↦ (-1 : ℂ) ^ s.card)
theorem fockParityOp_def (L d : ℕ) :
    fockParityOp L d = Matrix.diagonal (fun s : FockState L d ↦ (-1 : ℂ) ^ s.card) := by rfl
@[simp] theorem fockParityOp_apply (L d : ℕ) (s t : FockState L d) :
    fockParityOp L d s t = if s = t then (-1 : ℂ) ^ s.card else 0 := Matrix.diagonal_apply _ s t
private theorem neg_one_pow_mul_self (k : ℕ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num
@[simp] theorem fockParityOp_mul_self (L d : ℕ) [NeZero L] :
    fockParityOp L d * fockParityOp L d = 1 := by
  rw [fockParityOp_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext s; exact neg_one_pow_mul_self s.card
@[simp] theorem conjTranspose_fockParityOp (L d : ℕ) :
    (fockParityOp L d)ᴴ = fockParityOp L d := by
  rw [fockParityOp_def, Matrix.diagonal_conjTranspose]; congr 1; ext s; simp
@[simp] theorem map_starRingEnd_fockParityOp (L d : ℕ) :
    (fockParityOp L d).map (starRingEnd ℂ) = fockParityOp L d := by
  ext s t; rw [Matrix.map_apply, fockParityOp_apply]; split_ifs <;> simp

/-- A Fock-space operator $X$ has even fermionic parity if $(-1)^N X (-1)^N = X$. -/
def IsEvenFockOp {L d : ℕ} [NeZero L] (X : FockOp L d) : Prop :=
  fockParityOp L d * X * fockParityOp L d = X

/-- A Fock-space operator $X$ has odd fermionic parity if $(-1)^N X (-1)^N = -X$. -/
def IsOddFockOp {L d : ℕ} [NeZero L] (X : FockOp L d) : Prop :=
  fockParityOp L d * X * fockParityOp L d = -X

section ParityClosure
variable {L d : ℕ} [NeZero L]
@[simp] theorem isEvenFockOp_iff (X : FockOp L d) :
    IsEvenFockOp X ↔ fockParityOp L d * X * fockParityOp L d = X := by rfl
@[simp] theorem isOddFockOp_iff (X : FockOp L d) :
    IsOddFockOp X ↔ fockParityOp L d * X * fockParityOp L d = -X := by rfl
theorem IsEvenFockOp.commute_fockParityOp {X : FockOp L d} (hX : IsEvenFockOp X) :
    Commute (fockParityOp L d) X := by
  calc fockParityOp L d * X = fockParityOp L d * (fockParityOp L d * X * fockParityOp L d) := by
        rw [hX]
    _ = X * fockParityOp L d := by
        simp only [← Matrix.mul_assoc, fockParityOp_mul_self, Matrix.one_mul]
theorem IsEvenFockOp.of_commute_fockParityOp {X : FockOp L d}
    (hX : Commute (fockParityOp L d) X) : IsEvenFockOp X := by
  rw [isEvenFockOp_iff, hX.eq, Matrix.mul_assoc, fockParityOp_mul_self, Matrix.mul_one]
theorem IsOddFockOp.anticommute_fockParityOp {X : FockOp L d} (hX : IsOddFockOp X) :
    fockParityOp L d * X = -(X * fockParityOp L d) := by
  calc fockParityOp L d * X = -(fockParityOp L d * (fockParityOp L d * X * fockParityOp L d)) := by
        rw [hX, Matrix.mul_neg, neg_neg]
    _ = -(X * fockParityOp L d) := by
        simp only [← Matrix.mul_assoc, fockParityOp_mul_self, Matrix.one_mul]
theorem isEvenFockOp_zero : IsEvenFockOp (0 : FockOp L d) := by simp [IsEvenFockOp]
theorem isEvenFockOp_one : IsEvenFockOp (1 : FockOp L d) := by simp [IsEvenFockOp]
theorem IsEvenFockOp.add {X Y : FockOp L d} (hX : IsEvenFockOp X) (hY : IsEvenFockOp Y) :
    IsEvenFockOp (X + Y) := by rw [isEvenFockOp_iff, Matrix.mul_add, Matrix.add_mul, hX, hY]
theorem IsEvenFockOp.neg {X : FockOp L d} (hX : IsEvenFockOp X) : IsEvenFockOp (-X) := by
  rw [isEvenFockOp_iff, Matrix.mul_neg, Matrix.neg_mul, hX]
theorem IsEvenFockOp.sub {X Y : FockOp L d} (hX : IsEvenFockOp X) (hY : IsEvenFockOp Y) :
    IsEvenFockOp (X - Y) := by rw [sub_eq_add_neg]; exact hX.add hY.neg
theorem IsEvenFockOp.smul {α : Type*} [SMul α ℂ] [IsScalarTower α ℂ (FockOp L d)] (c : α)
    {X : FockOp L d} (hX : IsEvenFockOp X) : IsEvenFockOp (c • X) := by
  rw [← smul_one_smul ℂ c X, isEvenFockOp_iff, Matrix.mul_smul, Matrix.smul_mul, hX]
private theorem fockParityOp_conj_mul (X Y : FockOp L d) :
    fockParityOp L d * (X * Y) * fockParityOp L d =
      (fockParityOp L d * X * fockParityOp L d) * (fockParityOp L d * Y * fockParityOp L d) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (fockParityOp L d) (fockParityOp L d), fockParityOp_mul_self,
    Matrix.one_mul]
theorem IsEvenFockOp.mul {X Y : FockOp L d} (hX : IsEvenFockOp X) (hY : IsEvenFockOp Y) :
    IsEvenFockOp (X * Y) := by rw [isEvenFockOp_iff, fockParityOp_conj_mul, hX, hY]
theorem IsEvenFockOp.sum {ι : Type*} (s : Finset ι) (f : ι → FockOp L d)
    (hf : ∀ i ∈ s, IsEvenFockOp (f i)) : IsEvenFockOp (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isEvenFockOp_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
theorem IsEvenFockOp.pow {X : FockOp L d} (hX : IsEvenFockOp X) (k : ℕ) : IsEvenFockOp (X ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact isEvenFockOp_one | succ _ ih => rw [pow_succ]; exact ih.mul hX
theorem IsEvenFockOp.conjTranspose {X : FockOp L d} (hX : IsEvenFockOp X) : IsEvenFockOp Xᴴ := by
  simpa only [isEvenFockOp_iff, Matrix.conjTranspose_mul, conjTranspose_fockParityOp,
    Matrix.mul_assoc] using congrArg Matrix.conjTranspose hX
theorem IsEvenFockOp.exp {X : FockOp L d} (hX : IsEvenFockOp X) :
    IsEvenFockOp (NormedSpace.exp X) :=
  IsEvenFockOp.of_commute_fockParityOp hX.commute_fockParityOp.exp_right
theorem isOddFockOp_zero : IsOddFockOp (0 : FockOp L d) := by simp [IsOddFockOp]
theorem IsOddFockOp.add {X Y : FockOp L d} (hX : IsOddFockOp X) (hY : IsOddFockOp Y) :
    IsOddFockOp (X + Y) := by rw [isOddFockOp_iff, Matrix.mul_add, Matrix.add_mul, hX, hY, neg_add]
theorem IsOddFockOp.neg {X : FockOp L d} (hX : IsOddFockOp X) : IsOddFockOp (-X) := by
  rw [isOddFockOp_iff, Matrix.mul_neg, Matrix.neg_mul, hX]
theorem IsOddFockOp.sub {X Y : FockOp L d} (hX : IsOddFockOp X) (hY : IsOddFockOp Y) :
    IsOddFockOp (X - Y) := by rw [sub_eq_add_neg]; exact hX.add hY.neg
theorem IsOddFockOp.smul {α : Type*} [SMul α ℂ] [IsScalarTower α ℂ (FockOp L d)] (c : α)
    {X : FockOp L d} (hX : IsOddFockOp X) : IsOddFockOp (c • X) := by
  rw [← smul_one_smul ℂ c X, isOddFockOp_iff, Matrix.mul_smul, Matrix.smul_mul, hX, smul_neg]
theorem IsOddFockOp.sum {ι : Type*} (s : Finset ι) (f : ι → FockOp L d)
    (hf : ∀ i ∈ s, IsOddFockOp (f i)) : IsOddFockOp (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isOddFockOp_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
theorem IsOddFockOp.conjTranspose {X : FockOp L d} (hX : IsOddFockOp X) : IsOddFockOp Xᴴ := by
  simpa only [isOddFockOp_iff, Matrix.conjTranspose_mul, Matrix.conjTranspose_neg,
    conjTranspose_fockParityOp, Matrix.mul_assoc] using congrArg Matrix.conjTranspose hX
theorem IsOddFockOp.mul_odd {X Y : FockOp L d} (hX : IsOddFockOp X) (hY : IsOddFockOp Y) :
    IsEvenFockOp (X * Y) := by
  rw [isEvenFockOp_iff, fockParityOp_conj_mul, hX, hY, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
theorem IsEvenFockOp.mul_odd {X Y : FockOp L d} (hX : IsEvenFockOp X) (hY : IsOddFockOp Y) :
    IsOddFockOp (X * Y) := by rw [isOddFockOp_iff, fockParityOp_conj_mul, hX, hY, Matrix.mul_neg]
theorem IsOddFockOp.mul_even {X Y : FockOp L d} (hX : IsOddFockOp X) (hY : IsEvenFockOp Y) :
    IsOddFockOp (X * Y) := by rw [isOddFockOp_iff, fockParityOp_conj_mul, hX, hY, Matrix.neg_mul]
theorem IsOddFockOp.trace_eq_zero {X : FockOp L d} (hX : IsOddFockOp X) : X.trace = 0 := by
  have htr : (fockParityOp L d * X * fockParityOp L d).trace = X.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, fockParityOp_mul_self, Matrix.one_mul]
  rw [hX, Matrix.trace_neg] at htr
  exact (mul_eq_zero.mp (show (2 : ℂ) * X.trace = 0 by linear_combination -htr)).resolve_left
    two_ne_zero
end ParityClosure
private theorem mem_fockStateFinEquiv_iff (L d : ℕ) [NeZero L] (m : Mode L d) (s : FockState L d) :
    modeFinEquiv L d m ∈ fockStateFinEquiv L d s ↔ m ∈ s := by
  have h1 : numberOp L d m.1 m.2 s s = if m ∈ s then 1 else 0 := by
    rw [numberOp_eq_diagonal, Matrix.diagonal_apply_eq]
  have h2 : numberOp L d m.1 m.2 s s =
      if modeFinEquiv L d m ∈ fockStateFinEquiv L d s then 1 else 0 := by
    rw [numberOp_def, createOp_def, annihilateOp_def, ← map_mul, fockEndAlgEquiv_apply_entry,
      Module.Basis.exteriorCreation_mul_exteriorContraction_self_apply, Pi.single_eq_same]
  rw [h1] at h2
  by_cases hm : m ∈ s <;> by_cases hfin : modeFinEquiv L d m ∈ fockStateFinEquiv L d s <;> simp_all
private theorem card_fockStateFinEquiv (L d : ℕ) [NeZero L] (s : FockState L d) :
    (fockStateFinEquiv L d s).card = s.card := by
  rw [show fockStateFinEquiv L d s = s.map (modeFinEquiv L d).toEmbedding by
    ext k; obtain ⟨m, rfl⟩ := (modeFinEquiv L d).surjective k
    rw [mem_fockStateFinEquiv_iff, Finset.mem_map_equiv]; simp, Finset.card_map]
theorem isOddFockOp_createOp (L d : ℕ) [NeZero L] (x : Site L d) (σ : Spin) :
    IsOddFockOp (createOp L d x σ) := by
  classical
  rw [isOddFockOp_iff]; ext s t; rw [fockParityOp_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.neg_apply, createOp_def, fockEndAlgEquiv_apply_entry,
    Module.Basis.exteriorCreation_apply]
  split_ifs with hk
  · simp only [Units.smul_def, zsmul_eq_mul, Pi.single_apply]; split_ifs with heq
    · have hce := Finset.card_erase_add_one hk
      rw [heq, card_fockStateFinEquiv, card_fockStateFinEquiv] at hce
      rw [show s.card = t.card + 1 by omega, pow_succ]
      linear_combination -((TauCeti.ExteriorAlgebra.basisEraseSign
        (modeFinEquiv L d (x, σ)) (fockStateFinEquiv L d s) : ℤ) : ℂ) * neg_one_pow_mul_self t.card
    · simp
  · simp
theorem isOddFockOp_annihilateOp (L d : ℕ) [NeZero L] (x : Site L d) (σ : Spin) :
    IsOddFockOp (annihilateOp L d x σ) := by
  rw [← conjTranspose_createOp]; exact (isOddFockOp_createOp L d x σ).conjTranspose
theorem isEvenFockOp_numberOp (L d : ℕ) [NeZero L] (x : Site L d) (σ : Spin) :
    IsEvenFockOp (numberOp L d x σ) := by
  rw [numberOp_def]; exact (isOddFockOp_createOp L d x σ).mul_odd (isOddFockOp_annihilateOp L d x σ)

/-! ### Exterior-algebra basis-change unitaries and reflection automorphism -/

section ExteriorCoordUnitary
variable {I₁ I₂ I₃ M₁ M₂ M₃ : Type*}
  [LinearOrder I₁] [Fintype I₁] [LinearOrder I₂] [Fintype I₂] [LinearOrder I₃] [Fintype I₃]
  [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂] [AddCommGroup M₃] [Module ℂ M₃]
private noncomputable def extCoordLinMap (b₁ : Module.Basis I₁ ℂ M₁) (b₂ : Module.Basis I₂ ℂ M₂)
    (e : I₁ ≃ I₂) : (Finset I₁ → ℂ) →ₗ[ℂ] (Finset I₂ → ℂ) :=
  b₂.ExteriorAlgebra.equivFun.toLinearMap.comp
    ((ExteriorAlgebra.map (b₁.equiv b₂ e).toLinearMap).toLinearMap.comp
      b₁.ExteriorAlgebra.equivFun.symm.toLinearMap)
private noncomputable def extCoordMat (b₁ : Module.Basis I₁ ℂ M₁) (b₂ : Module.Basis I₂ ℂ M₂)
    (e : I₁ ≃ I₂) : Matrix (Finset I₂) (Finset I₁) ℂ :=
  LinearMap.toMatrix (Pi.basisFun ℂ _) (Pi.basisFun ℂ _) (extCoordLinMap b₁ b₂ e)
private theorem extCoordLinMap_comp (b₁ : Module.Basis I₁ ℂ M₁) (b₂ : Module.Basis I₂ ℂ M₂)
    (b₃ : Module.Basis I₃ ℂ M₃) (e₁ : I₁ ≃ I₂) (e₂ : I₂ ≃ I₃) :
    (extCoordLinMap b₂ b₃ e₂).comp (extCoordLinMap b₁ b₂ e₁) =
      extCoordLinMap b₁ b₃ (e₁.trans e₂) := by
  have heq : (b₂.equiv b₃ e₂).toLinearMap.comp (b₁.equiv b₂ e₁).toLinearMap =
      (b₁.equiv b₃ (e₁.trans e₂)).toLinearMap := by apply b₁.ext; intro i; simp
  apply LinearMap.ext; intro φ; simp only [extCoordLinMap, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, AlgHom.toLinearMap_apply]
  congr 1; rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, heq]
private theorem extCoordLinMap_refl (b₁ : Module.Basis I₁ ℂ M₁) :
    extCoordLinMap b₁ b₁ (Equiv.refl I₁) = LinearMap.id := by
  apply LinearMap.ext; intro φ; simp [extCoordLinMap]
private theorem extCoordMat_mul (b₁ : Module.Basis I₁ ℂ M₁) (b₂ : Module.Basis I₂ ℂ M₂)
    (b₃ : Module.Basis I₃ ℂ M₃) (e₁ : I₁ ≃ I₂) (e₂ : I₂ ≃ I₃) :
    extCoordMat b₂ b₃ e₂ * extCoordMat b₁ b₂ e₁ = extCoordMat b₁ b₃ (e₁.trans e₂) := by
  rw [extCoordMat, extCoordMat, ← LinearMap.toMatrix_comp, extCoordLinMap_comp, extCoordMat]
private theorem extCoordMat_refl (b₁ : Module.Basis I₁ ℂ M₁) :
    extCoordMat b₁ b₁ (Equiv.refl I₁) = 1 := by
  rw [extCoordMat, extCoordLinMap_refl, LinearMap.toMatrix_id]
omit [Fintype I₁] [Fintype I₂] in
private theorem exteriorAlgebra_map_basis_exists_sign (b₁ : Module.Basis I₁ ℂ M₁)
    (b₂ : Module.Basis I₂ ℂ M₂) (e : I₁ ≃ I₂) (S : Finset I₁) :
    ∃ u : ℤˣ, ExteriorAlgebra.map (b₁.equiv b₂ e).toLinearMap (b₁.ExteriorAlgebra S) =
      u • b₂.ExteriorAlgebra (S.map e.toEmbedding) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1, by simp [b₁.exteriorAlgebra_eq_prod_map_sort, b₂.exteriorAlgebra_eq_prod_map_sort]⟩
  | @insert i S hi ih =>
    obtain ⟨uS, huS⟩ := ih
    let s₁ := TauCeti.ExteriorAlgebra.basisEraseSign i (insert i S)
    let s₂ := TauCeti.ExteriorAlgebra.basisEraseSign (e i) (insert (e i) (S.map e.toEmbedding))
    have hmul₁ : b₁.ExteriorAlgebra (insert i S) =
        s₁ • (ExteriorAlgebra.ι ℂ (b₁ i) * b₁.ExteriorAlgebra S) := by
      have h := TauCeti.ExteriorAlgebra.ι_mul_basis b₁ i S; rw [ite_eq_right hi] at h
      change ExteriorAlgebra.ι ℂ (b₁ i) * b₁.ExteriorAlgebra S = s₁ • _ at h
      rw [h, smul_smul, Int.units_mul_self, one_smul]
    have hmul₂ : ExteriorAlgebra.ι ℂ (b₂ (e i)) * b₂.ExteriorAlgebra (S.map e.toEmbedding) =
        s₂ • b₂.ExteriorAlgebra ((insert i S).map e.toEmbedding) := by
      have h := TauCeti.ExteriorAlgebra.ι_mul_basis b₂ (e i) (S.map e.toEmbedding)
      rw [ite_eq_right (by simp [hi])] at h; rwa [Finset.map_insert]
    refine ⟨s₁ * uS * s₂, ?_⟩; rw [hmul₁, Units.smul_def, map_zsmul, map_mul,
      ExteriorAlgebra.map_apply_ι, LinearEquiv.coe_coe, Module.Basis.equiv_apply, huS,
      Units.smul_def, mul_smul_comm, hmul₂, Units.smul_def]; simp [Units.smul_def, mul_assoc]
private theorem extCoordMat_exists_sign (b₁ : Module.Basis I₁ ℂ M₁) (b₂ : Module.Basis I₂ ℂ M₂)
    (e : I₁ ≃ I₂) (S₁ : Finset I₁) :
    ∃ u : ℤˣ, ∀ S₂ : Finset I₂, extCoordMat b₁ b₂ e S₂ S₁ =
      if S₂ = S₁.map e.toEmbedding then ((u : ℤ) : ℂ) else 0 := by
  obtain ⟨u, hu⟩ := exteriorAlgebra_map_basis_exists_sign b₁ b₂ e S₁; refine ⟨u, fun S₂ ↦ ?_⟩
  have hsymm : b₁.ExteriorAlgebra.equivFun.symm (Pi.single S₁ 1) = b₁.ExteriorAlgebra S₁ :=
    b₁.ExteriorAlgebra.equivFun.injective (by simp [Module.Basis.equivFun_apply, Pi.single_apply])
  have hrepr : b₂.ExteriorAlgebra.equivFun (u • b₂.ExteriorAlgebra (S₁.map e.toEmbedding)) S₂ =
      if S₂ = S₁.map e.toEmbedding then ((u : ℤ) : ℂ) else 0 := by
    rw [Units.smul_def, map_zsmul, Pi.smul_apply, Module.Basis.equivFun_apply,
      Module.Basis.repr_self, Finsupp.single_apply, zsmul_eq_mul]
    by_cases heq : S₂ = S₁.map e.toEmbedding
    · subst heq; simp
    · simp [heq, Ne.symm heq]
  rw [extCoordMat, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
  simp only [extCoordLinMap, LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm,
    AlgHom.toLinearMap_apply, hu, hrepr]
private theorem map_starRingEnd_extCoordMat (b₁ : Module.Basis I₁ ℂ M₁)
    (b₂ : Module.Basis I₂ ℂ M₂) (e : I₁ ≃ I₂) :
    (extCoordMat b₁ b₂ e).map (starRingEnd ℂ) = extCoordMat b₁ b₂ e := by
  ext S₂ S₁; obtain ⟨u, hu⟩ := extCoordMat_exists_sign b₁ b₂ e S₁
  rw [Matrix.map_apply, hu S₂]; split_ifs <;> simp
private theorem conjTranspose_mul_extCoordMat (b₁ : Module.Basis I₁ ℂ M₁)
    (b₂ : Module.Basis I₂ ℂ M₂) (e : I₁ ≃ I₂) :
    (extCoordMat b₁ b₂ e)ᴴ * extCoordMat b₁ b₂ e = 1 := by
  ext S₁ S₁'; obtain ⟨u, hu⟩ := extCoordMat_exists_sign b₁ b₂ e S₁
  obtain ⟨u', hu'⟩ := extCoordMat_exists_sign b₁ b₂ e S₁'
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_eq_single (S₁.map e.toEmbedding)]
  · rw [Matrix.conjTranspose_apply, hu, hu', ite_eq_left rfl, star_intCast]
    by_cases h : S₁ = S₁'
    · subst h; have h1 := hu (S₁.map e.toEmbedding); have h2 := hu' (S₁.map e.toEmbedding)
      rw [ite_eq_left rfl] at h1 h2; rw [ite_eq_left rfl, ite_eq_left rfl, ← h1.symm.trans h2]
      rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
    · rw [ite_eq_right ((Finset.map_injective e.toEmbedding).ne h), mul_zero, ite_eq_right h]
  · intro S₂ hS₂; rw [Matrix.conjTranspose_apply, hu S₂, ite_eq_right hS₂, star_zero, zero_mul]
private theorem conjTranspose_extCoordMat (b₁ : Module.Basis I₁ ℂ M₁)
    (b₂ : Module.Basis I₂ ℂ M₂) (e : I₁ ≃ I₂) :
    (extCoordMat b₁ b₂ e)ᴴ = extCoordMat b₂ b₁ e.symm := by
  rw [← Matrix.one_mul (extCoordMat b₂ b₁ e.symm), ← conjTranspose_mul_extCoordMat b₁ b₂ e,
    Matrix.mul_assoc, extCoordMat_mul, Equiv.symm_trans_self, extCoordMat_refl, Matrix.mul_one]
private theorem extCoordMat_mul_conjTranspose (b₁ : Module.Basis I₁ ℂ M₁)
    (b₂ : Module.Basis I₂ ℂ M₂) (e : I₁ ≃ I₂) :
    extCoordMat b₁ b₂ e * (extCoordMat b₁ b₂ e)ᴴ = 1 := by
  rw [conjTranspose_extCoordMat, extCoordMat_mul, Equiv.symm_trans_self, extCoordMat_refl]
private theorem extCoordMat_conj_exteriorCreation (b₁ : Module.Basis I₁ ℂ M₁)
    (b₂ : Module.Basis I₂ ℂ M₂) (e : I₁ ≃ I₂) (i : I₁) :
    extCoordMat b₁ b₂ e *
        LinearMap.toMatrix (Pi.basisFun ℂ _) (Pi.basisFun ℂ _) (b₁.exteriorCreation i) *
        (extCoordMat b₁ b₂ e)ᴴ =
      LinearMap.toMatrix (Pi.basisFun ℂ _) (Pi.basisFun ℂ _) (b₂.exteriorCreation (e i)) := by
  rw [conjTranspose_extCoordMat, extCoordMat, extCoordMat, ← LinearMap.toMatrix_comp,
    ← LinearMap.toMatrix_comp]; congr 1
  have hinv : (b₁.equiv b₂ e).toLinearMap.comp (b₂.equiv b₁ e.symm).toLinearMap = LinearMap.id := by
    apply b₂.ext; intro j; simp
  apply LinearMap.ext; intro φ; obtain ⟨y, rfl⟩ := b₂.ExteriorAlgebra.equivFun.surjective φ
  have hy : ExteriorAlgebra.map (b₁.equiv b₂ e).toLinearMap
      (ExteriorAlgebra.map (b₂.equiv b₁ e.symm).toLinearMap y) = y := by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hinv, ExteriorAlgebra.map_id,
      AlgHom.id_apply]
  simp only [LinearMap.comp_apply, extCoordLinMap, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, AlgHom.toLinearMap_apply, Module.Basis.exteriorCreation_equivFun,
    map_mul, ExteriorAlgebra.map_apply_ι, Module.Basis.equiv_apply, hy]
private theorem reindexAlgEquiv_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e : m ≃ n) (M : Matrix m m ℂ) :
    (Matrix.reindexAlgEquiv ℂ ℂ e M)ᴴ = Matrix.reindexAlgEquiv ℂ ℂ e Mᴴ := by ext i j; rfl
end ExteriorCoordUnitary
section ModeReflection
variable (L d : ℕ) [NeZero L]
private noncomputable def finModePerm (π : Mode L d ≃ Mode L d) :
    Fin (Fintype.card (Mode L d)) ≃ Fin (Fintype.card (Mode L d)) :=
  (modeFinEquiv L d).symm.trans (π.trans (modeFinEquiv L d))
/-- Signed-permutation unitary on $\mathcal{F}(\Lambda)$ induced by a single-particle mode
permutation $\pi : \Lambda \times \{\uparrow, \downarrow\} \simeq
\Lambda \times \{\uparrow, \downarrow\}$ via `ExteriorAlgebra.map`. -/
noncomputable def modePermUnitary (π : Mode L d ≃ Mode L d) : FockOp L d :=
  Matrix.reindexAlgEquiv ℂ ℂ (fockStateFinEquiv L d).symm
    (extCoordMat (modeFinBasis L d) (modeFinBasis L d) (finModePerm L d π))
theorem modePermUnitary_def (π : Mode L d ≃ Mode L d) :
    modePermUnitary L d π = fockEndAlgEquiv L d
      ((modeFinBasis L d).ExteriorAlgebra.equivFun.toLinearMap.comp
        ((ExteriorAlgebra.map ((modeFinBasis L d).equiv (modeFinBasis L d)
          ((modeFinEquiv L d).symm.trans (π.trans (modeFinEquiv L d)))).toLinearMap
          ).toLinearMap.comp (modeFinBasis L d).ExteriorAlgebra.equivFun.symm.toLinearMap)) := by
  ext s t; rw [fockEndAlgEquiv_apply_entry]
  simp [modePermUnitary, Matrix.coe_reindexAlgEquiv, extCoordMat, extCoordLinMap, finModePerm]
@[simp] theorem modePermUnitary_mul_conjTranspose (π : Mode L d ≃ Mode L d) :
    modePermUnitary L d π * (modePermUnitary L d π)ᴴ = 1 := by
  rw [modePermUnitary, reindexAlgEquiv_conjTranspose, ← map_mul, extCoordMat_mul_conjTranspose,
    map_one]
@[simp] theorem conjTranspose_mul_modePermUnitary (π : Mode L d ≃ Mode L d) :
    (modePermUnitary L d π)ᴴ * modePermUnitary L d π = 1 := by
  rw [modePermUnitary, reindexAlgEquiv_conjTranspose, ← map_mul, conjTranspose_mul_extCoordMat,
    map_one]
@[simp] theorem map_starRingEnd_modePermUnitary (π : Mode L d ≃ Mode L d) :
    (modePermUnitary L d π).map (starRingEnd ℂ) = modePermUnitary L d π := by
  ext s t; simp only [modePermUnitary, Matrix.coe_reindexAlgEquiv, Matrix.map_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  exact congrFun (congrFun (map_starRingEnd_extCoordMat
    (modeFinBasis L d) (modeFinBasis L d) (finModePerm L d π)) _) _
theorem isEvenFockOp_modePermUnitary (π : Mode L d ≃ Mode L d) :
    IsEvenFockOp (modePermUnitary L d π) := by
  rw [isEvenFockOp_iff]; ext s t; rw [fockParityOp_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [modePermUnitary, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm]
  obtain ⟨u, hu⟩ := extCoordMat_exists_sign (modeFinBasis L d) (modeFinBasis L d)
    (finModePerm L d π) (fockStateFinEquiv L d t)
  rw [hu (fockStateFinEquiv L d s)]; split_ifs with heq
  · rw [show s.card = t.card by
      rw [← card_fockStateFinEquiv L d s, ← card_fockStateFinEquiv L d t, heq, Finset.card_map]]
    linear_combination ((u : ℤ) : ℂ) * neg_one_pow_mul_self t.card
  · simp
private theorem fockEndAlgEquiv_eq_reindexAlgEquiv_toMatrix
    (f : Module.End ℂ (Finset (Fin (Fintype.card (Mode L d))) → ℂ)) :
    fockEndAlgEquiv L d f = Matrix.reindexAlgEquiv ℂ ℂ (fockStateFinEquiv L d).symm
      (LinearMap.toMatrix (Pi.basisFun ℂ _) (Pi.basisFun ℂ _) f) := by
  ext s t; rw [fockEndAlgEquiv_apply_entry, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr]
theorem modePermUnitary_conj_createOp (π : Mode L d ≃ Mode L d) (x : Site L d) (σ : Spin) :
    modePermUnitary L d π * createOp L d x σ * (modePermUnitary L d π)ᴴ =
      createOp L d (π (x, σ)).1 (π (x, σ)).2 := by
  rw [createOp_def, createOp_def, fockEndAlgEquiv_eq_reindexAlgEquiv_toMatrix,
    fockEndAlgEquiv_eq_reindexAlgEquiv_toMatrix]
  have h := extCoordMat_conj_exteriorCreation (modeFinBasis L d) (modeFinBasis L d)
    (finModePerm L d π) (modeFinEquiv L d (x, σ))
  rw [show finModePerm L d π (modeFinEquiv L d (x, σ)) =
      modeFinEquiv L d ((π (x, σ)).1, (π (x, σ)).2) by simp [finModePerm]] at h
  rw [modePermUnitary, reindexAlgEquiv_conjTranspose, ← map_mul, ← map_mul, h]
theorem modePermUnitary_conj_annihilateOp (π : Mode L d ≃ Mode L d) (x : Site L d) (σ : Spin) :
    modePermUnitary L d π * annihilateOp L d x σ * (modePermUnitary L d π)ᴴ =
      annihilateOp L d (π (x, σ)).1 (π (x, σ)).2 := by
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    conjTranspose_createOp, Matrix.mul_assoc] using
    congrArg Matrix.conjTranspose (modePermUnitary_conj_createOp L d π x σ)
private theorem modePermUnitary_mul_self_of_involutive {π : Mode L d ≃ Mode L d}
    (hπ : ∀ m, π (π m) = m) : modePermUnitary L d π * modePermUnitary L d π = 1 := by
  have he : (finModePerm L d π).trans (finModePerm L d π) = Equiv.refl _ := by
    ext k; simp [finModePerm, hπ]
  rw [modePermUnitary, ← map_mul, extCoordMat_mul, he, extCoordMat_refl, map_one]

/-- Anti-linear Jaffe–Pedrocchi reflection map $\vartheta(X) := U_\pi \overline{X} U_\pi^\dagger$
on $\mathcal{F}(\Lambda)$. -/
noncomputable def fockReflection (π : Mode L d ≃ Mode L d) (X : FockOp L d) : FockOp L d :=
  modePermUnitary L d π * X.map (starRingEnd ℂ) * (modePermUnitary L d π)ᴴ
theorem fockReflection_def (π : Mode L d ≃ Mode L d) (X : FockOp L d) :
    fockReflection L d π X =
      modePermUnitary L d π * X.map (starRingEnd ℂ) * (modePermUnitary L d π)ᴴ := by rfl
@[simp] theorem fockReflection_zero (π : Mode L d ≃ Mode L d) : fockReflection L d π 0 = 0 := by
  simp [fockReflection_def]
@[simp] theorem fockReflection_one (π : Mode L d ≃ Mode L d) : fockReflection L d π 1 = 1 := by
  rw [fockReflection_def, Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _), Matrix.mul_one,
    modePermUnitary_mul_conjTranspose]
theorem fockReflection_add (π : Mode L d ≃ Mode L d) (X Y : FockOp L d) :
    fockReflection L d π (X + Y) = fockReflection L d π X + fockReflection L d π Y := by
  rw [fockReflection_def, Matrix.map_add _ (fun _ _ ↦ map_add _ _ _), Matrix.mul_add,
    Matrix.add_mul, ← fockReflection_def, ← fockReflection_def]
theorem fockReflection_neg (π : Mode L d ≃ Mode L d) (X : FockOp L d) :
    fockReflection L d π (-X) = -fockReflection L d π X := by
  rw [fockReflection_def, Matrix.map_neg _ (fun _ ↦ map_neg _ _), Matrix.mul_neg,
    Matrix.neg_mul, ← fockReflection_def]
theorem fockReflection_sub (π : Mode L d ≃ Mode L d) (X Y : FockOp L d) :
    fockReflection L d π (X - Y) = fockReflection L d π X - fockReflection L d π Y := by
  rw [sub_eq_add_neg, fockReflection_add, fockReflection_neg, sub_eq_add_neg]
theorem fockReflection_sum {ι : Type*} (π : Mode L d ≃ Mode L d) (s : Finset ι)
    (f : ι → FockOp L d) :
    fockReflection L d π (∑ i ∈ s, f i) = ∑ i ∈ s, fockReflection L d π (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, fockReflection_add, ih, Finset.sum_insert ha]
theorem fockReflection_smul (π : Mode L d ≃ Mode L d) (c : ℂ) (X : FockOp L d) :
    fockReflection L d π (c • X) = star c • fockReflection L d π X := by
  have hsmul : (c • X).map (starRingEnd ℂ) = star c • X.map (starRingEnd ℂ) := by
    ext s t; simp [Matrix.map_apply, Matrix.smul_apply]
  rw [fockReflection_def, hsmul, Matrix.mul_smul, Matrix.smul_mul, ← fockReflection_def]
theorem fockReflection_real_smul (π : Mode L d ≃ Mode L d) (r : ℝ) (X : FockOp L d) :
    fockReflection L d π (r • X) = r • fockReflection L d π X := by
  rw [← smul_one_smul ℂ r X, fockReflection_smul,
    show star (r • (1 : ℂ)) = r • (1 : ℂ) by simp [Complex.conj_ofReal], smul_one_smul]
private theorem matrix_map_starRingEnd_mul {n : Type*} [Fintype n] (X Y : Matrix n n ℂ) :
    (X * Y).map (starRingEnd ℂ) = X.map (starRingEnd ℂ) * Y.map (starRingEnd ℂ) := by
  ext s t; simp [Matrix.mul_apply]
theorem fockReflection_mul (π : Mode L d ≃ Mode L d) (X Y : FockOp L d) :
    fockReflection L d π (X * Y) = fockReflection L d π X * fockReflection L d π Y := by
  rw [fockReflection_def, matrix_map_starRingEnd_mul, fockReflection_def, fockReflection_def]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (modePermUnitary L d π)ᴴ (modePermUnitary L d π),
    conjTranspose_mul_modePermUnitary, Matrix.one_mul]
theorem fockReflection_pow (π : Mode L d ≃ Mode L d) (X : FockOp L d) (k : ℕ) :
    fockReflection L d π (X ^ k) = (fockReflection L d π X) ^ k := by
  induction k with | zero => simp | succ k ih => rw [pow_succ, fockReflection_mul, ih, pow_succ]
theorem fockReflection_conjTranspose (π : Mode L d ≃ Mode L d) (X : FockOp L d) :
    (fockReflection L d π X)ᴴ = fockReflection L d π Xᴴ := by
  have hct : (X.map (starRingEnd ℂ))ᴴ = Xᴴ.map (starRingEnd ℂ) := by ext s t; simp
  rw [fockReflection_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hct, ← Matrix.mul_assoc, ← fockReflection_def]
private theorem matrix_map_starRingEnd_pow {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) : ∀ k : ℕ, (X ^ k).map (starRingEnd ℂ) = (X.map (starRingEnd ℂ)) ^ k
  | 0 => Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)
  | k + 1 => by rw [pow_succ, pow_succ, matrix_map_starRingEnd_mul, matrix_map_starRingEnd_pow X k]
private theorem matrix_map_starRingEnd_exp {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) :
    (NormedSpace.exp X).map (starRingEnd ℂ) = NormedSpace.exp (X.map (starRingEnd ℂ)) := by
  ext i j
  have h1 := (Matrix.exp_series_hasSum_exp_apply X i j).map (starRingEnd ℂ).toAddMonoidHom
    Complex.continuous_conj
  refine h1.unique ((Matrix.exp_series_hasSum_exp_apply (X.map (starRingEnd ℂ)) i j).congr_fun
    fun k ↦ ?_)
  change (starRingEnd ℂ) ((k.factorial⁻¹ : ℚ) • (X ^ k) i j) = _
  rw [← Rat.cast_smul_eq_qsmul ℂ, smul_eq_mul, map_mul, map_ratCast,
    ← matrix_map_starRingEnd_pow, Matrix.map_apply, ← smul_eq_mul, Rat.cast_smul_eq_qsmul ℂ]
private theorem matrix_exp_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1) (X : Matrix n n ℂ) :
    U * NormedSpace.exp X * Uᴴ = NormedSpace.exp (U * X * Uᴴ) := by
  have hpow : ∀ k : ℕ, (U * X * Uᴴ) ^ k = U * X ^ k * Uᴴ := fun k ↦ by
    induction k with
    | zero => simp [hU₁]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU₂, Matrix.one_mul]
  ext i j; have h1 : HasSum (fun k : ℕ ↦ ∑ b : n, ∑ a : n, U i a *
      ((k.factorial⁻¹ : ℚ) • (X ^ k) a b) * Uᴴ b j) ((U * NormedSpace.exp X * Uᴴ) i j) := by
    simp only [Matrix.mul_apply, Finset.sum_mul]; exact hasSum_sum fun b _ ↦ hasSum_sum fun a _ ↦
      ((Matrix.exp_series_hasSum_exp_apply X a b).mul_left (U i a)).mul_right (Uᴴ b j)
  refine h1.unique ((Matrix.exp_series_hasSum_exp_apply (U * X * Uᴴ) i j).congr_fun fun k ↦ ?_)
  rw [hpow k]; simp only [← Rat.cast_smul_eq_qsmul ℂ, smul_eq_mul, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
theorem fockReflection_exp (π : Mode L d ≃ Mode L d) (X : FockOp L d) :
    fockReflection L d π (NormedSpace.exp X) = NormedSpace.exp (fockReflection L d π X) := by
  rw [fockReflection_def, fockReflection_def, matrix_map_starRingEnd_exp,
    matrix_exp_conj_unitary (modePermUnitary_mul_conjTranspose L d π)
      (conjTranspose_mul_modePermUnitary L d π)]
@[simp] theorem fockReflection_createOp (π : Mode L d ≃ Mode L d) (x : Site L d) (σ : Spin) :
    fockReflection L d π (createOp L d x σ) = createOp L d (π (x, σ)).1 (π (x, σ)).2 := by
  rw [fockReflection_def, map_starRingEnd_createOp, modePermUnitary_conj_createOp]
@[simp] theorem fockReflection_annihilateOp (π : Mode L d ≃ Mode L d) (x : Site L d) (σ : Spin) :
    fockReflection L d π (annihilateOp L d x σ) = annihilateOp L d (π (x, σ)).1 (π (x, σ)).2 := by
  rw [fockReflection_def, map_starRingEnd_annihilateOp, modePermUnitary_conj_annihilateOp]
@[simp] theorem fockReflection_numberOp (π : Mode L d ≃ Mode L d) (x : Site L d) (σ : Spin) :
    fockReflection L d π (numberOp L d x σ) = numberOp L d (π (x, σ)).1 (π (x, σ)).2 := by
  rw [numberOp_def, fockReflection_mul, fockReflection_createOp, fockReflection_annihilateOp,
    ← numberOp_def]
theorem fockReflection_involutive {π : Mode L d ≃ Mode L d} (hπ : ∀ m, π (π m) = m)
    (X : FockOp L d) : fockReflection L d π (fockReflection L d π X) = X := by
  have hU2 := modePermUnitary_mul_self_of_involutive L d hπ
  have hUh : (modePermUnitary L d π)ᴴ = modePermUnitary L d π := by
    rw [← Matrix.mul_one (modePermUnitary L d π)ᴴ, ← hU2, ← Matrix.mul_assoc,
      conjTranspose_mul_modePermUnitary, Matrix.one_mul]
  have hX : (X.map (starRingEnd ℂ)).map (starRingEnd ℂ) = X := by ext s t; simp
  rw [fockReflection_def, fockReflection_def, hUh, matrix_map_starRingEnd_mul,
    matrix_map_starRingEnd_mul, map_starRingEnd_modePermUnitary, hX]
  calc modePermUnitary L d π * (modePermUnitary L d π * X * modePermUnitary L d π) *
        modePermUnitary L d π
      = (modePermUnitary L d π * modePermUnitary L d π) * X *
          (modePermUnitary L d π * modePermUnitary L d π) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
theorem trace_fockReflection (π : Mode L d ≃ Mode L d) (X : FockOp L d) :
    (fockReflection L d π X).trace = star X.trace := by
  rw [fockReflection_def, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    conjTranspose_mul_modePermUnitary, Matrix.one_mul]; simp [Matrix.trace]
private theorem fockReflection_fockParityOp (π : Mode L d ≃ Mode L d) :
    fockReflection L d π (fockParityOp L d) = fockParityOp L d := by
  rw [fockReflection_def, map_starRingEnd_fockParityOp,
    ← (isEvenFockOp_modePermUnitary L d π).commute_fockParityOp.eq, Matrix.mul_assoc,
    modePermUnitary_mul_conjTranspose, Matrix.mul_one]
end ModeReflection
theorem IsEvenFockOp.fockReflection {L d : ℕ} [NeZero L] {X : FockOp L d}
    (hX : IsEvenFockOp X) (π : Mode L d ≃ Mode L d) :
    IsEvenFockOp (Papers.arxiv_2205_00835.fockReflection L d π X) := by
  rw [isEvenFockOp_iff, ← fockReflection_fockParityOp L d π, ← fockReflection_mul,
    ← fockReflection_mul, hX]
theorem IsOddFockOp.fockReflection {L d : ℕ} [NeZero L] {X : FockOp L d}
    (hX : IsOddFockOp X) (π : Mode L d ≃ Mode L d) :
    IsOddFockOp (Papers.arxiv_2205_00835.fockReflection L d π X) := by
  rw [isOddFockOp_iff, ← fockReflection_fockParityOp L d π, ← fockReflection_mul,
    ← fockReflection_mul, hX, fockReflection_neg]

/-! ### Mode-localized subalgebras, graded commutation, and Jaffe–Pedrocchi positivity -/

section ModeSubalgebra
private def modeGenSet (L d : ℕ) [NeZero L] (S : Set (Mode L d)) : Set (FockOp L d) :=
  { Y : FockOp L d | ∃ m ∈ S, Y = createOp L d m.1 m.2 ∨ Y = annihilateOp L d m.1 m.2 }

/-- Membership in the $\mathbb{C}$-subalgebra $\mathfrak{A}(S) \subset \mathrm{End}(\mathcal{F})$
generated by creation and annihilation operators on single-particle modes in $S$. -/
def InModeAlg (L d : ℕ) [NeZero L] (S : Set (Mode L d)) (X : FockOp L d) : Prop :=
  X ∈ Algebra.adjoin ℂ
    { Y : FockOp L d | ∃ m ∈ S, Y = createOp L d m.1 m.2 ∨ Y = annihilateOp L d m.1 m.2 }
theorem inModeAlg_def (L d : ℕ) [NeZero L] (S : Set (Mode L d)) (X : FockOp L d) :
    InModeAlg L d S X ↔ X ∈ Algebra.adjoin ℂ
      { Y : FockOp L d | ∃ m ∈ S, Y = createOp L d m.1 m.2 ∨ Y = annihilateOp L d m.1 m.2 } :=
  Iff.rfl
section ModeAlgClosure
variable {L d : ℕ} [NeZero L]
theorem inModeAlg_zero (S : Set (Mode L d)) : InModeAlg L d S 0 := Subalgebra.zero_mem _
theorem inModeAlg_one (S : Set (Mode L d)) : InModeAlg L d S 1 := Subalgebra.one_mem _
theorem inModeAlg_createOp {S : Set (Mode L d)} {x : Site L d} {σ : Spin} (hm : (x, σ) ∈ S) :
    InModeAlg L d S (createOp L d x σ) := Algebra.subset_adjoin ⟨(x, σ), hm, Or.inl rfl⟩
theorem inModeAlg_annihilateOp {S : Set (Mode L d)} {x : Site L d} {σ : Spin} (hm : (x, σ) ∈ S) :
    InModeAlg L d S (annihilateOp L d x σ) := Algebra.subset_adjoin ⟨(x, σ), hm, Or.inr rfl⟩
theorem inModeAlg_numberOp {S : Set (Mode L d)} {x : Site L d} {σ : Spin} (hm : (x, σ) ∈ S) :
    InModeAlg L d S (numberOp L d x σ) := by
  rw [numberOp_def]; exact Subalgebra.mul_mem _ (inModeAlg_createOp hm) (inModeAlg_annihilateOp hm)
theorem InModeAlg.mono {S T : Set (Mode L d)} (hST : S ⊆ T) {X : FockOp L d}
    (hX : InModeAlg L d S X) : InModeAlg L d T X :=
  Algebra.adjoin_mono (by rintro _ ⟨m, hm, hY⟩; exact ⟨m, hST hm, hY⟩) hX
theorem InModeAlg.add {S : Set (Mode L d)} {X Y : FockOp L d} (hX : InModeAlg L d S X)
    (hY : InModeAlg L d S Y) : InModeAlg L d S (X + Y) := Subalgebra.add_mem _ hX hY
theorem InModeAlg.neg {S : Set (Mode L d)} {X : FockOp L d} (hX : InModeAlg L d S X) :
    InModeAlg L d S (-X) := Subalgebra.neg_mem _ hX
theorem InModeAlg.sub {S : Set (Mode L d)} {X Y : FockOp L d} (hX : InModeAlg L d S X)
    (hY : InModeAlg L d S Y) : InModeAlg L d S (X - Y) := Subalgebra.sub_mem _ hX hY
theorem InModeAlg.smul {S : Set (Mode L d)} {α : Type*} [SMul α ℂ]
    [IsScalarTower α ℂ (FockOp L d)] (c : α) {X : FockOp L d} (hX : InModeAlg L d S X) :
    InModeAlg L d S (c • X) := by rw [← smul_one_smul ℂ c X]; exact Subalgebra.smul_mem _ hX _
theorem InModeAlg.mul {S : Set (Mode L d)} {X Y : FockOp L d} (hX : InModeAlg L d S X)
    (hY : InModeAlg L d S Y) : InModeAlg L d S (X * Y) := Subalgebra.mul_mem _ hX hY
theorem InModeAlg.sum {S : Set (Mode L d)} {ι : Type*} (s : Finset ι) (f : ι → FockOp L d)
    (hf : ∀ i ∈ s, InModeAlg L d S (f i)) : InModeAlg L d S (∑ i ∈ s, f i) :=
  Subalgebra.sum_mem _ hf
theorem InModeAlg.pow {S : Set (Mode L d)} {X : FockOp L d} (hX : InModeAlg L d S X) (k : ℕ) :
    InModeAlg L d S (X ^ k) := Subalgebra.pow_mem _ hX k
theorem InModeAlg.conjTranspose {S : Set (Mode L d)} {X : FockOp L d} (hX : InModeAlg L d S X) :
    InModeAlg L d S Xᴴ := by
  induction hX using Algebra.adjoin_induction with
  | mem Y hY =>
    rcases hY with ⟨m, hm, rfl | rfl⟩
    · rw [conjTranspose_createOp]; exact inModeAlg_annihilateOp hm
    · rw [conjTranspose_annihilateOp]; exact inModeAlg_createOp hm
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    exact (inModeAlg_one S).smul (star c)
  | add _ _ _ _ ih1 ih2 => rw [Matrix.conjTranspose_add]; exact ih1.add ih2
  | mul _ _ _ _ ih1 ih2 => rw [Matrix.conjTranspose_mul]; exact ih2.mul ih1
theorem InModeAlg.exp {S : Set (Mode L d)} {X : FockOp L d} (hX : InModeAlg L d S X) :
    InModeAlg L d S (NormedSpace.exp X) := by
  let A := (Algebra.adjoin ℂ (modeGenSet L d S)).toSubmodule
  have hsum : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • X ^ k) (NormedSpace.exp X) :=
    Pi.hasSum.mpr fun s ↦ Pi.hasSum.mpr fun t ↦ Matrix.exp_series_hasSum_exp_apply X s t
  exact A.isClosed_of_finiteDimensional.mem_of_tendsto hsum.tendsto_sum_nat
    (Filter.Eventually.of_forall fun _ ↦ InModeAlg.sum _ _ fun k _ ↦ (hX.pow k).smul _)
theorem InModeAlg.fockReflection_of_mapsTo {S T : Set (Mode L d)} {X : FockOp L d}
    (hX : InModeAlg L d S X) (π : Mode L d ≃ Mode L d) (hπ : ∀ m ∈ S, π m ∈ T) :
    InModeAlg L d T (Papers.arxiv_2205_00835.fockReflection L d π X) := by
  induction hX using Algebra.adjoin_induction with
  | mem Y hY =>
    rcases hY with ⟨m, hm, rfl | rfl⟩
    · rw [fockReflection_createOp]; exact inModeAlg_createOp (by simpa using hπ m hm)
    · rw [fockReflection_annihilateOp]; exact inModeAlg_annihilateOp (by simpa using hπ m hm)
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, fockReflection_smul, fockReflection_one]
    exact (inModeAlg_one T).smul (star c)
  | add _ _ _ _ ih1 ih2 => rw [fockReflection_add]; exact ih1.add ih2
  | mul _ _ _ _ ih1 ih2 => rw [fockReflection_mul]; exact ih1.mul ih2
theorem InModeAlg.fockReflection {S : Set (Mode L d)} {X : FockOp L d} (hX : InModeAlg L d S X)
    (π : Mode L d ≃ Mode L d) (hπ : ∀ m ∈ S, π m ∉ S) :
    InModeAlg L d Sᶜ (Papers.arxiv_2205_00835.fockReflection L d π X) :=
  hX.fockReflection_of_mapsTo π hπ

private theorem isOddFockOp_of_mem_modeGenSet {S : Set (Mode L d)} {g : FockOp L d}
    (hg : g ∈ modeGenSet L d S) : IsOddFockOp g := by
  rcases hg with ⟨m, _, rfl | rfl⟩
  · exact isOddFockOp_createOp L d m.1 m.2
  · exact isOddFockOp_annihilateOp L d m.1 m.2
private theorem anticommute_of_mem_modeGenSet {S T : Set (Mode L d)} (hST : Disjoint S T)
    {g₁ g₂ : FockOp L d} (hg₁ : g₁ ∈ modeGenSet L d S) (hg₂ : g₂ ∈ modeGenSet L d T) :
    g₁ * g₂ = -(g₂ * g₁) := by
  rcases hg₁ with ⟨⟨x, σ⟩, hm₁, rfl | rfl⟩ <;> rcases hg₂ with ⟨⟨y, τ⟩, hm₂, rfl | rfl⟩
  · exact createOp_comm_neg L d x y σ τ
  · rw [annihilateOp_mul_createOp_of_ne L d (fun h ↦ hST.le_bot ⟨h.symm ▸ hm₁, hm₂⟩), neg_neg]
  · exact annihilateOp_mul_createOp_of_ne L d (fun h ↦ hST.le_bot ⟨hm₁, h.symm ▸ hm₂⟩)
  · exact annihilateOp_comm_neg L d x y σ τ
private theorem commute_parity_mul_gen {S T : Set (Mode L d)} (hST : Disjoint S T)
    {g : FockOp L d} (hg : g ∈ modeGenSet L d S) {Y : FockOp L d} (hY : InModeAlg L d T Y) :
    Commute (fockParityOp L d * g) Y := by
  induction hY using Algebra.adjoin_induction with
  | mem g₂ hg₂ =>
    change (fockParityOp L d * g) * g₂ = g₂ * (fockParityOp L d * g)
    rw [Matrix.mul_assoc, anticommute_of_mem_modeGenSet hST hg hg₂, Matrix.mul_neg,
      ← Matrix.mul_assoc, (isOddFockOp_of_mem_modeGenSet hg₂).anticommute_fockParityOp,
      Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one]; exact (Commute.one_right _).smul_right c
  | add _ _ _ _ ih1 ih2 => exact ih1.add_right ih2
  | mul _ _ _ _ ih1 ih2 => exact ih1.mul_right ih2
theorem InModeAlg.commute_of_isEven_right {S T : Set (Mode L d)} (hST : Disjoint S T)
    {X Y : FockOp L d} (hX : InModeAlg L d S X) (hY : InModeAlg L d T Y) (hYe : IsEvenFockOp Y) :
    Commute X Y := by
  induction hX using Algebra.adjoin_induction with
  | mem g hg =>
    change g * Y = Y * g
    calc g * Y = fockParityOp L d * ((fockParityOp L d * g) * Y) := by
          simp only [← Matrix.mul_assoc, fockParityOp_mul_self, Matrix.one_mul]
      _ = fockParityOp L d * (Y * (fockParityOp L d * g)) := by
          rw [(commute_parity_mul_gen hST hg hY).eq]
      _ = Y * g := by
          rw [← Matrix.mul_assoc Y, ← hYe.commute_fockParityOp.eq]
          simp only [← Matrix.mul_assoc, fockParityOp_mul_self, Matrix.one_mul]
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one]; exact (Commute.one_left _).smul_left c
  | add _ _ _ _ ih1 ih2 => exact ih1.add_left ih2
  | mul _ _ _ _ ih1 ih2 => exact ih1.mul_left ih2
theorem InModeAlg.commute_of_isEven_left {S T : Set (Mode L d)} (hST : Disjoint S T)
    {X Y : FockOp L d} (hX : InModeAlg L d S X) (hY : InModeAlg L d T Y) (hXe : IsEvenFockOp X) :
    Commute X Y := (hY.commute_of_isEven_right hST.symm hX hXe).symm
private theorem commute_mul_parity_of_isOdd {S T : Set (Mode L d)} (hST : Disjoint S T)
    {X Y : FockOp L d} (hX : InModeAlg L d S X) (hY : InModeAlg L d T Y) (hYo : IsOddFockOp Y) :
    Commute X (Y * fockParityOp L d) := by
  induction hX using Algebra.adjoin_induction with
  | mem g hg =>
    change g * (Y * fockParityOp L d) = (Y * fockParityOp L d) * g
    have hYP : Y * fockParityOp L d = -(fockParityOp L d * Y) := by
      rw [hYo.anticommute_fockParityOp, neg_neg]
    have hgP : g * fockParityOp L d = -(fockParityOp L d * g) := by
      rw [(isOddFockOp_of_mem_modeGenSet hg).anticommute_fockParityOp, neg_neg]
    rw [hYP, Matrix.mul_neg, ← Matrix.mul_assoc, hgP, Matrix.neg_mul, neg_neg,
      (commute_parity_mul_gen hST hg hY).eq, ← Matrix.mul_assoc, ← hYP]
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one]; exact (Commute.one_left _).smul_left c
  | add _ _ _ _ ih1 ih2 => exact ih1.add_left ih2
  | mul _ _ _ _ ih1 ih2 => exact ih1.mul_left ih2
theorem InModeAlg.anticommute_of_isOdd {S T : Set (Mode L d)} (hST : Disjoint S T)
    {X Y : FockOp L d} (hX : InModeAlg L d S X) (hY : InModeAlg L d T Y)
    (hXo : IsOddFockOp X) (hYo : IsOddFockOp Y) : X * Y = -(Y * X) := by
  have heq : (X * Y) * fockParityOp L d = -(Y * X) * fockParityOp L d := by
    rw [Matrix.mul_assoc, (commute_mul_parity_of_isOdd hST hX hY hYo).eq, Matrix.mul_assoc,
      hXo.anticommute_fockParityOp, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_one (X * Y), ← fockParityOp_mul_self L d, ← Matrix.mul_assoc, heq,
    Matrix.mul_assoc, fockParityOp_mul_self, Matrix.mul_one]
end ModeAlgClosure

/-! #### Bipartite Kronecker trace factorization and Jaffe–Pedrocchi positivity -/

private def inlLexEmb (kL kR : ℕ) : Fin kL ↪ (Fin kL ⊕ₗ Fin kR) :=
  ⟨fun i ↦ toLex (Sum.inl i), fun _ _ h ↦ Sum.inl.inj (toLex.injective h)⟩
private def inrLexEmb (kL kR : ℕ) : Fin kR ↪ (Fin kL ⊕ₗ Fin kR) :=
  ⟨fun j ↦ toLex (Sum.inr j), fun _ _ h ↦ Sum.inr.inj (toLex.injective h)⟩
@[simp] private theorem inlLexEmb_apply (kL kR : ℕ) (i : Fin kL) :
    inlLexEmb kL kR i = toLex (Sum.inl i) := rfl
@[simp] private theorem inrLexEmb_apply (kL kR : ℕ) (j : Fin kR) :
    inrLexEmb kL kR j = toLex (Sum.inr j) := rfl
private def finsetSumLexEquiv (kL kR : ℕ) :
    Finset (Fin kL ⊕ₗ Fin kR) ≃ Finset (Fin kL) × Finset (Fin kR) where
  toFun U := (Finset.univ.filter (fun i ↦ toLex (Sum.inl i) ∈ U),
    Finset.univ.filter (fun j ↦ toLex (Sum.inr j) ∈ U))
  invFun p := p.1.map (inlLexEmb kL kR) ∪ p.2.map (inrLexEmb kL kR)
  left_inv U := by ext x; obtain ⟨s, rfl⟩ := toLex.surjective x; rcases s with i | j <;> simp
  right_inv p := by rcases p with ⟨sL, sR⟩; ext x <;> simp
@[simp] private theorem mem_finsetSumLexEquiv_symm_inl (kL kR : ℕ)
    (sL : Finset (Fin kL)) (sR : Finset (Fin kR)) (i : Fin kL) :
    toLex (Sum.inl i) ∈ (finsetSumLexEquiv kL kR).symm (sL, sR) ↔ i ∈ sL := by
  simp [finsetSumLexEquiv]
@[simp] private theorem mem_finsetSumLexEquiv_symm_inr (kL kR : ℕ)
    (sL : Finset (Fin kL)) (sR : Finset (Fin kR)) (j : Fin kR) :
    toLex (Sum.inr j) ∈ (finsetSumLexEquiv kL kR).symm (sL, sR) ↔ j ∈ sR := by
  simp [finsetSumLexEquiv]
private noncomputable def finParityMat (k : ℕ) : Matrix (Finset (Fin k)) (Finset (Fin k)) ℂ :=
  Matrix.diagonal (fun s : Finset (Fin k) ↦ (-1 : ℂ) ^ s.card)
private theorem finParityMat_mul_self (k : ℕ) : finParityMat k * finParityMat k = 1 := by
  rw [finParityMat, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext s; exact neg_one_pow_mul_self s.card
private theorem finParityMat_conjTranspose (k : ℕ) : (finParityMat k)ᴴ = finParityMat k := by
  rw [finParityMat, Matrix.diagonal_conjTranspose]; congr 1; ext s; simp
private theorem trace_eq_zero_of_finParityMat_odd {k : ℕ}
    {N : Matrix (Finset (Fin k)) (Finset (Fin k)) ℂ}
    (hN : finParityMat k * N * finParityMat k = -N) : N.trace = 0 := by
  have htr : (finParityMat k * N * finParityMat k).trace = N.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, finParityMat_mul_self, Matrix.one_mul]
  rw [hN, Matrix.trace_neg] at htr
  exact (mul_eq_zero.mp (show (2 : ℂ) * N.trace = 0 by linear_combination -htr)).resolve_left
    two_ne_zero
private noncomputable def finCreateMat (k : ℕ) (i : Fin k) :
    Matrix (Finset (Fin k)) (Finset (Fin k)) ℂ :=
  LinearMap.toMatrix (Pi.basisFun ℂ _) (Pi.basisFun ℂ _)
    ((Pi.basisFun ℂ (Fin k)).exteriorCreation i)
private theorem finCreateMat_odd (k : ℕ) (i : Fin k) :
    finParityMat k * finCreateMat k i * finParityMat k = -finCreateMat k i := by
  ext s t; rw [finParityMat, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply,
    finCreateMat, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    Module.Basis.exteriorCreation_apply]; split_ifs with hi
  · simp only [Units.smul_def, zsmul_eq_mul, Pi.single_apply]; split_ifs with heq
    · have hce := Finset.card_erase_add_one hi; rw [heq] at hce
      rw [show s.card = t.card + 1 by omega, pow_succ]
      linear_combination -((TauCeti.ExteriorAlgebra.basisEraseSign i s : ℤ) : ℂ) *
        neg_one_pow_mul_self t.card
    · simp
  · simp

private theorem reindex_exteriorCreation_inl (kL kR : ℕ) (i : Fin kL) :
    Matrix.reindexAlgEquiv ℂ ℂ (finsetSumLexEquiv kL kR)
      (LinearMap.toMatrix (Pi.basisFun ℂ _) (Pi.basisFun ℂ _)
        ((Pi.basisFun ℂ (Fin kL ⊕ₗ Fin kR)).exteriorCreation (toLex (Sum.inl i)))) =
      finCreateMat kL i ⊗ₖ (1 : Matrix (Finset (Fin kR)) (Finset (Fin kR)) ℂ) := by
  ext ⟨sL, sR⟩ ⟨tL, tR⟩; rw [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
    Matrix.submatrix_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    Module.Basis.exteriorCreation_apply, Matrix.kroneckerMap_apply, finCreateMat,
    LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    Module.Basis.exteriorCreation_apply, Matrix.one_apply]
  set U := (finsetSumLexEquiv kL kR).symm (sL, sR); set V := (finsetSumLexEquiv kL kR).symm (tL, tR)
  have hmem := mem_finsetSumLexEquiv_symm_inl kL kR sL sR i
  by_cases hi : i ∈ sL
  · rw [ite_eq_left (hmem.mpr hi), ite_eq_left hi]
    have hflt : (U.filter (· < toLex (Sum.inl i))).card = (sL.filter (· < i)).card := by
      rw [show U.filter (· < toLex (Sum.inl i)) = (sL.filter (· < i)).map (inlLexEmb kL kR) by
        ext z; obtain ⟨w, rfl⟩ := toLex.surjective z; rcases w with i' | j'
        · simp [U]
        · simp [not_lt_of_gt (Sum.Lex.inl_lt_inr i j')], Finset.card_map]
    have hsign : TauCeti.ExteriorAlgebra.basisEraseSign (toLex (Sum.inl i)) U =
        TauCeti.ExteriorAlgebra.basisEraseSign i sL := by
      simp [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hflt]
    have hiff : ∀ inst : DecidableEq (Fin kL ⊕ₗ Fin kR),
        @Finset.erase _ inst U (toLex (Sum.inl i)) = V ↔ sL.erase i = tL ∧ sR = tR := fun inst ↦ by
      rw [show @Finset.erase _ inst U (toLex (Sum.inl i)) =
          (finsetSumLexEquiv kL kR).symm (sL.erase i, sR) by
        ext z; rw [@Finset.mem_erase _ inst]
        obtain ⟨w, rfl⟩ := toLex.surjective z; rcases w with i' | j' <;> simp [U]]; simp [V]
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, hsign,
      Pi.single_apply, Pi.single_apply]; simp only [hiff]
    by_cases h1 : sL.erase i = tL <;> by_cases h2 : sR = tR <;> simp [h1, h2]
  · rw [ite_eq_right (mt hmem.mp hi), ite_eq_right hi, zero_mul]
private theorem reindex_exteriorCreation_inr (kL kR : ℕ) (r : Fin kR) :
    Matrix.reindexAlgEquiv ℂ ℂ (finsetSumLexEquiv kL kR)
      (LinearMap.toMatrix (Pi.basisFun ℂ _) (Pi.basisFun ℂ _)
        ((Pi.basisFun ℂ (Fin kL ⊕ₗ Fin kR)).exteriorCreation (toLex (Sum.inr r)))) =
      finParityMat kL ⊗ₖ finCreateMat kR r := by
  ext ⟨sL, sR⟩ ⟨tL, tR⟩; rw [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
    Matrix.submatrix_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    Module.Basis.exteriorCreation_apply, Matrix.kroneckerMap_apply, finParityMat,
    Matrix.diagonal_apply, finCreateMat, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr, Module.Basis.exteriorCreation_apply]
  set U := (finsetSumLexEquiv kL kR).symm (sL, sR); set V := (finsetSumLexEquiv kL kR).symm (tL, tR)
  have hmem := mem_finsetSumLexEquiv_symm_inr kL kR sL sR r
  by_cases hr : r ∈ sR
  · rw [ite_eq_left (hmem.mpr hr), ite_eq_left hr]
    have hflt : (U.filter (· < toLex (Sum.inr r))).card =
        sL.card + (sR.filter (· < r)).card := by
      have heq : U.filter (· < toLex (Sum.inr r)) =
          sL.map (inlLexEmb kL kR) ∪ (sR.filter (· < r)).map (inrLexEmb kL kR) := by
        ext z; obtain ⟨w, rfl⟩ := toLex.surjective z; rcases w with i' | j' <;> simp [U]
      have hdisj : Disjoint (sL.map (inlLexEmb kL kR))
          ((sR.filter (· < r)).map (inrLexEmb kL kR)) := by
        rw [Finset.disjoint_left]; intro z hz₁ hz₂
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hz₁; obtain ⟨_, _, hc⟩ := Finset.mem_map.mp hz₂
        exact nomatch congrArg ofLex hc
      rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    have hsign : ((TauCeti.ExteriorAlgebra.basisEraseSign (toLex (Sum.inr r)) U : ℤ) : ℂ) =
        (-1 : ℂ) ^ sL.card * ((TauCeti.ExteriorAlgebra.basisEraseSign r sR : ℤ) : ℂ) := by
      rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
        TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hflt, pow_add]
      push_cast; simp
    have hiff : ∀ inst : DecidableEq (Fin kL ⊕ₗ Fin kR),
        @Finset.erase _ inst U (toLex (Sum.inr r)) = V ↔ sL = tL ∧ sR.erase r = tR := fun inst ↦ by
      rw [show @Finset.erase _ inst U (toLex (Sum.inr r)) =
          (finsetSumLexEquiv kL kR).symm (sL, sR.erase r) by
        ext z; rw [@Finset.mem_erase _ inst]
        obtain ⟨w, rfl⟩ := toLex.surjective z; rcases w with i' | j' <;> simp [U]]; simp [V]
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, hsign,
      Pi.single_apply, Pi.single_apply]; simp only [hiff]
    by_cases h1 : sL = tL <;> by_cases h2 : sR.erase r = tR <;> simp [h1, h2]
  · rw [ite_eq_right (mt hmem.mp hr), ite_eq_right hr, mul_zero]

private theorem trace_mul_of_inModeAlg_compl {L d : ℕ} [NeZero L] {S : Set (Mode L d)}
    {A B : FockOp L d} (hA : InModeAlg L d S A) (hB : InModeAlg L d Sᶜ B) :
    (A * B).trace = (Fintype.card (FockState L d) : ℂ)⁻¹ * (A.trace * B.trace) := by
  classical
  let IL := { m : Mode L d // m ∈ S }; let IR := { m : Mode L d // m ∉ S }
  let kL := Fintype.card IL; let kR := Fintype.card IR
  let eL : IL ≃ Fin kL := Fintype.equivFin IL; let eR : IR ≃ Fin kR := Fintype.equivFin IR
  let eModes : Mode L d ≃ (Fin kL ⊕ₗ Fin kR) :=
    { toFun := fun m ↦ if hm : m ∈ S then toLex (Sum.inl (eL ⟨m, hm⟩))
        else toLex (Sum.inr (eR ⟨m, hm⟩))
      invFun := fun z ↦ match ofLex z with | Sum.inl i => (eL.symm i).1 | Sum.inr j => (eR.symm j).1
      left_inv := fun m ↦ by by_cases hm : m ∈ S <;> simp [hm]
      right_inv := fun z ↦ by
        obtain ⟨w, rfl⟩ := toLex.surjective z
        rcases w with i | j <;> simp [(eL.symm _).2, (eR.symm _).2] }
  let eFin := (modeFinEquiv L d).symm.trans eModes
  set U₀ := extCoordMat (modeFinBasis L d) (Pi.basisFun ℂ (Fin kL ⊕ₗ Fin kR)) eFin
  set W : Matrix (Finset (Fin kL) × Finset (Fin kR)) (FockState L d) ℂ :=
    Matrix.reindex (finsetSumLexEquiv kL kR) (fockStateFinEquiv L d).symm U₀
  have hWW' : W * Wᴴ = 1 := by
    dsimp only [W, U₀]; rw [Matrix.conjTranspose_reindex, Matrix.reindex_apply,
      Matrix.reindex_apply, Matrix.submatrix_mul_equiv, extCoordMat_mul_conjTranspose,
      Matrix.submatrix_one_equiv]
  have hW'W : Wᴴ * W = 1 := by
    dsimp only [W, U₀]; rw [Matrix.conjTranspose_reindex, Matrix.reindex_apply,
      Matrix.reindex_apply, Matrix.submatrix_mul_equiv, conjTranspose_mul_extCoordMat,
      Matrix.submatrix_one_equiv]
  have hW_trace : ∀ X : FockOp L d, (W * X * Wᴴ).trace = X.trace := fun X ↦ by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW'W, Matrix.one_mul]
  have hW_mul : ∀ X Y : FockOp L d, (W * X * Wᴴ) * (W * Y * Wᴴ) = W * (X * Y) * Wᴴ := fun X Y ↦ by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, hW'W, Matrix.one_mul]
  have hW_create : ∀ m : Mode L d, W * createOp L d m.1 m.2 * Wᴴ =
      Matrix.reindexAlgEquiv ℂ ℂ (finsetSumLexEquiv kL kR)
        (LinearMap.toMatrix (Pi.basisFun ℂ _) (Pi.basisFun ℂ _)
          ((Pi.basisFun ℂ (Fin kL ⊕ₗ Fin kR)).exteriorCreation (eModes m))) := fun m ↦ by
    have hc := extCoordMat_conj_exteriorCreation (modeFinBasis L d)
      (Pi.basisFun ℂ (Fin kL ⊕ₗ Fin kR)) eFin (modeFinEquiv L d m)
    rw [show eFin (modeFinEquiv L d m) = eModes m by simp [eFin]] at hc
    dsimp only [W, U₀]; rw [createOp_def, fockEndAlgEquiv_eq_reindexAlgEquiv_toMatrix,
      Matrix.conjTranspose_reindex, Matrix.coe_reindexAlgEquiv, Matrix.coe_reindexAlgEquiv,
      Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hc]; convert rfl
  have hLeft : ∃ MA : Matrix (Finset (Fin kL)) (Finset (Fin kL)) ℂ,
      W * A * Wᴴ = MA ⊗ₖ (1 : Matrix (Finset (Fin kR)) (Finset (Fin kR)) ℂ) := by
    induction hA using Algebra.adjoin_induction with
    | mem Y hY =>
      rcases hY with ⟨m, hm, hY⟩
      have hc : W * createOp L d m.1 m.2 * Wᴴ = finCreateMat kL (eL ⟨m, hm⟩) ⊗ₖ 1 := by
        rw [hW_create m, show eModes m = toLex (Sum.inl (eL ⟨m, hm⟩)) from dite_eq_left hm,
          reindex_exteriorCreation_inl]
      rcases hY with rfl | rfl
      · exact ⟨finCreateMat kL (eL ⟨m, hm⟩), hc⟩
      · exact ⟨(finCreateMat kL (eL ⟨m, hm⟩))ᴴ, by
          simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            conjTranspose_createOp, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
            Matrix.mul_assoc] using congrArg Matrix.conjTranspose hc⟩
    | algebraMap c =>
      exact ⟨c • 1, by rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hWW', Matrix.smul_kronecker, Matrix.one_kronecker_one]⟩
    | add _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨M1, h1⟩; rcases ih2 with ⟨M2, h2⟩
      exact ⟨M1 + M2, by rw [Matrix.mul_add, Matrix.add_mul, h1, h2, ← Matrix.add_kronecker]⟩
    | mul _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨M1, h1⟩; rcases ih2 with ⟨M2, h2⟩
      exact ⟨M1 * M2, by rw [← hW_mul, h1, h2, ← Matrix.mul_kronecker_mul, Matrix.mul_one]⟩
  have hRight : ∃ Ne No : Matrix (Finset (Fin kR)) (Finset (Fin kR)) ℂ,
      finParityMat kR * Ne * finParityMat kR = Ne ∧ finParityMat kR * No * finParityMat kR = -No ∧
        W * B * Wᴴ = (1 : Matrix (Finset (Fin kL)) (Finset (Fin kL)) ℂ) ⊗ₖ Ne +
          finParityMat kL ⊗ₖ No := by
    induction hB using Algebra.adjoin_induction with
    | mem Y hY =>
      rcases hY with ⟨m, hm, hY⟩; have hm' : m ∉ S := hm
      have hc : W * createOp L d m.1 m.2 * Wᴴ =
          finParityMat kL ⊗ₖ finCreateMat kR (eR ⟨m, hm'⟩) := by
        rw [hW_create m, show eModes m = toLex (Sum.inr (eR ⟨m, hm'⟩)) from dite_eq_right hm',
          reindex_exteriorCreation_inr]
      rcases hY with rfl | rfl
      · exact ⟨0, finCreateMat kR (eR ⟨m, hm'⟩), by simp, finCreateMat_odd kR _,
          by rw [hc, Matrix.kronecker_zero, zero_add]⟩
      · refine ⟨0, (finCreateMat kR (eR ⟨m, hm'⟩))ᴴ, by simp, ?_, ?_⟩
        · simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg,
            finParityMat_conjTranspose, Matrix.mul_assoc] using
            congrArg Matrix.conjTranspose (finCreateMat_odd kR (eR ⟨m, hm'⟩))
        · rw [Matrix.kronecker_zero, zero_add]
          simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            conjTranspose_createOp, Matrix.conjTranspose_kronecker, finParityMat_conjTranspose,
            Matrix.mul_assoc] using congrArg Matrix.conjTranspose hc
    | algebraMap c =>
      refine ⟨c • 1, 0, by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        finParityMat_mul_self], by simp, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hWW', Matrix.kronecker_smul, Matrix.one_kronecker_one, Matrix.kronecker_zero, add_zero]
    | add _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨Ne1, No1, he1, ho1, h1⟩; rcases ih2 with ⟨Ne2, No2, he2, ho2, h2⟩
      refine ⟨Ne1 + Ne2, No1 + No2, by rw [Matrix.mul_add, Matrix.add_mul, he1, he2],
        by rw [Matrix.mul_add, Matrix.add_mul, ho1, ho2, neg_add], ?_⟩
      rw [Matrix.mul_add, Matrix.add_mul, h1, h2, Matrix.kronecker_add, Matrix.kronecker_add]; abel
    | mul _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨Ne1, No1, he1, ho1, h1⟩; rcases ih2 with ⟨Ne2, No2, he2, ho2, h2⟩
      have hconj : ∀ X Y : Matrix (Finset (Fin kR)) (Finset (Fin kR)) ℂ,
          finParityMat kR * (X * Y) * finParityMat kR =
            (finParityMat kR * X * finParityMat kR) * (finParityMat kR * Y * finParityMat kR) :=
        fun X Y ↦ by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (finParityMat kR) (finParityMat kR), finParityMat_mul_self,
            Matrix.one_mul]
      refine ⟨Ne1 * Ne2 + No1 * No2, Ne1 * No2 + No1 * Ne2, ?_, ?_, ?_⟩
      · rw [Matrix.mul_add, Matrix.add_mul, hconj, hconj, he1, he2, ho1, ho2, Matrix.neg_mul,
          Matrix.mul_neg, neg_neg]
      · rw [Matrix.mul_add, Matrix.add_mul, hconj, hconj, he1, he2, ho1, ho2, Matrix.mul_neg,
          Matrix.neg_mul, neg_add]
      · rw [← hW_mul, h1, h2]; simp only [Matrix.mul_add, Matrix.add_mul,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, finParityMat_mul_self,
          Matrix.kronecker_add]; abel
  obtain ⟨MA, hMA⟩ := hLeft; obtain ⟨Ne, No, _, hNo_odd, hMB⟩ := hRight
  have hNo_tr : No.trace = 0 := trace_eq_zero_of_finParityMat_odd hNo_odd
  have htrA : A.trace = MA.trace * (Fintype.card (Finset (Fin kR)) : ℂ) := by
    rw [← hW_trace A, hMA, Matrix.trace_kronecker, Matrix.trace_one]
  have htrB : B.trace = (Fintype.card (Finset (Fin kL)) : ℂ) * Ne.trace := by
    rw [← hW_trace B, hMB, Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_kronecker,
      Matrix.trace_one, hNo_tr, mul_zero, add_zero]
  have htrAB : (A * B).trace = MA.trace * Ne.trace := by
    rw [← hW_trace (A * B), ← hW_mul, hMA, hMB, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_kronecker, hNo_tr, mul_zero, add_zero]
  have hcard : Fintype.card (FockState L d) =
      Fintype.card (Finset (Fin kL)) * Fintype.card (Finset (Fin kR)) := by
    rw [← Fintype.card_prod, ← Fintype.card_congr (finsetSumLexEquiv kL kR),
      Fintype.card_congr (Equiv.finsetCongr eModes)]
  have hne : (Fintype.card (FockState L d) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [htrAB, htrA, htrB, hcard, Nat.cast_mul]; field_simp
private theorem trace_mul_fockReflection_eq {L d : ℕ} [NeZero L] {S : Set (Mode L d)}
    (π : Mode L d ≃ Mode L d) (hπ : ∀ m ∈ S, π m ∉ S)
    {A B : FockOp L d} (hA : InModeAlg L d S A) (hB : InModeAlg L d S B) :
    (A * fockReflection L d π B).trace =
      (Fintype.card (FockState L d) : ℂ)⁻¹ * (A.trace * star B.trace) := by
  rw [trace_mul_of_inModeAlg_compl hA (hB.fockReflection π hπ), trace_fockReflection]
/-- Jaffe–Pedrocchi reflection positivity: for every operator $A \in \mathfrak{A}(S)$,
$\mathrm{Tr}\bigl(A\,\vartheta(A)\bigr)$ is real and non-negative. -/
theorem trace_mul_fockReflection_self_nonneg {L d : ℕ} [NeZero L] {S : Set (Mode L d)}
    (π : Mode L d ≃ Mode L d) (hπ : ∀ m ∈ S, π m ∉ S)
    {A : FockOp L d} (hA : InModeAlg L d S A) :
    0 ≤ RCLike.re (A * fockReflection L d π A).trace ∧
      RCLike.im (A * fockReflection L d π A).trace = 0 := by
  have heq : (A * fockReflection L d π A).trace =
      (((Fintype.card (FockState L d) : ℝ)⁻¹ * ‖A.trace‖ ^ 2 : ℝ) : ℂ) := by
    rw [trace_mul_fockReflection_eq π hπ hA hA, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [heq]; refine ⟨?_, RCLike.ofReal_im _⟩; change 0 ≤ ((_ : ℝ) : ℂ).re; rw [Complex.ofReal_re]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _)
/-- Vanishing of $\mathrm{Tr}\bigl(A\,\vartheta(B)\bigr)$ when either $A$ or $B$ has odd fermionic
parity. -/
theorem trace_mul_fockReflection_eq_zero_of_isOdd {L d : ℕ} [NeZero L] {S : Set (Mode L d)}
    (π : Mode L d ≃ Mode L d) (hπ : ∀ m ∈ S, π m ∉ S)
    {A B : FockOp L d} (hA : InModeAlg L d S A) (hB : InModeAlg L d S B)
    (hodd : IsOddFockOp A ∨ IsOddFockOp B) :
    (A * fockReflection L d π B).trace = 0 := by
  rw [trace_mul_fockReflection_eq π hπ hA hB]; rcases hodd with hAo | hBo
  · rw [hAo.trace_eq_zero, zero_mul, mul_zero]
  · rw [hBo.trace_eq_zero, star_zero, mul_zero, mul_zero]
/-- Reflection-positivity Schwarz inequality for finite families in $\mathfrak{A}(S)$. -/
theorem norm_sum_trace_mul_fockReflection_sq_le {L d : ℕ} [NeZero L] {S : Set (Mode L d)}
    (π : Mode L d ≃ Mode L d) (hπ : ∀ m ∈ S, π m ∉ S)
    {ι : Type*} [Fintype ι] (A B : ι → FockOp L d)
    (hA : ∀ j, InModeAlg L d S (A j)) (hB : ∀ j, InModeAlg L d S (B j)) :
    ‖∑ j : ι, (A j * fockReflection L d π (B j)).trace‖ ^ 2 ≤
      (∑ j : ι, RCLike.re (A j * fockReflection L d π (A j)).trace) *
        (∑ j : ι, RCLike.re (B j * fockReflection L d π (B j)).trace) := by
  set c : ℝ := (Fintype.card (FockState L d) : ℝ)⁻¹; have hc_nn : 0 ≤ c := by positivity
  let u : EuclideanSpace ℂ ι := WithLp.toLp 2 fun j ↦ (A j).trace
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 fun j ↦ (B j).trace
  have hsumAB : ∑ j : ι, (A j * fockReflection L d π (B j)).trace = (c : ℂ) * inner ℂ v u := by
    simp only [u, v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [trace_mul_fockReflection_eq π hπ (hA j) (hB j)]
    simp only [c, Complex.ofReal_inv, Complex.ofReal_natCast]
  have hre : ∀ X : FockOp L d, InModeAlg L d S X →
      RCLike.re (X * fockReflection L d π X).trace = c * ‖X.trace‖ ^ 2 := fun X hX ↦ by
    rw [show (X * fockReflection L d π X).trace = ((c * ‖X.trace‖ ^ 2 : ℝ) : ℂ) by
      rw [trace_mul_fockReflection_eq π hπ hX hX, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]; simp [c]]; exact Complex.ofReal_re _
  have hsumAA : ∑ j : ι, RCLike.re (A j * fockReflection L d π (A j)).trace = c * ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hre _ (hA j)
  have hsumBB : ∑ j : ι, RCLike.re (B j * fockReflection L d π (B j)).trace = c * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hre _ (hB j)
  rw [hsumAB, norm_mul, Complex.norm_of_nonneg hc_nn, mul_pow, hsumAA, hsumBB]
  have hcs : ‖inner ℂ v u‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) v u) 2,
      mul_pow ‖v‖ ‖u‖ 2]
  nlinarith [sq_nonneg c]
end ModeSubalgebra
/-! ### Matrix Euler–Trotter product formula -/
section EulerTrotter
private theorem norm_pow_sub_pow_le {𝔸 : Type*} [SeminormedRing 𝔸] (h1 : ‖(1 : 𝔸)‖ ≤ 1)
    (u v : 𝔸) {B : ℝ} (hB : 1 ≤ B) (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    ∀ m : ℕ, ‖u ^ m - v ^ m‖ ≤ (m : ℝ) * B ^ m * ‖u - v‖
  | 0 => by simp
  | m + 1 => by
    have hBm0 : 0 ≤ B ^ m := pow_nonneg (by linarith) m
    have hum : ‖u ^ m‖ ≤ B ^ m := by
      rcases eq_or_ne m 0 with rfl | hm
      · simpa using h1
      · exact (norm_pow_le' u (Nat.pos_of_ne_zero hm)).trans (pow_le_pow_left₀ (norm_nonneg u) hu m)
    have hBm_le : B ^ m ≤ B ^ (m + 1) := pow_succ B m ▸ le_mul_of_one_le_right hBm0 hB
    calc ‖u ^ (m + 1) - v ^ (m + 1)‖
        ≤ ‖u ^ m‖ * ‖u - v‖ + ‖u ^ m - v ^ m‖ * ‖v‖ := by
          rw [show u ^ (m + 1) - v ^ (m + 1) = u ^ m * (u - v) + (u ^ m - v ^ m) * v by
            simp only [pow_succ, mul_sub, sub_mul]; abel]
          exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ B ^ (m + 1) * ‖u - v‖ + ((m : ℝ) * B ^ m * ‖u - v‖) * B :=
          add_le_add (mul_le_mul_of_nonneg_right (hum.trans hBm_le) (norm_nonneg _))
            (mul_le_mul (norm_pow_sub_pow_le h1 u v hB hu hv m) hv (norm_nonneg _) (by positivity))
      _ = ((m + 1 : ℕ) : ℝ) * B ^ (m + 1) * ‖u - v‖ := by push_cast; ring
private theorem banach_euler_trotter_pow {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (h1 : ‖(1 : 𝔸)‖ ≤ 1) (C A B : 𝔸) :
    Filter.Tendsto (fun M : ℕ ↦ ((1 + ((M : ℝ)⁻¹ : ℝ) • C) *
      NormedSpace.exp (((M : ℝ)⁻¹ : ℝ) • A) * NormedSpace.exp (((M : ℝ)⁻¹ : ℝ) • B)) ^ M)
      Filter.atTop (nhds (NormedSpace.exp (C + A + B))) := by
  set f : ℝ → 𝔸 := fun t ↦ (1 + t • C) * NormedSpace.exp (t • A) * NormedSpace.exp (t • B)
  set g : ℝ → 𝔸 := fun t ↦ NormedSpace.exp (t • (C + A + B))
  have hfg0 : HasDerivAt (fun t : ℝ ↦ f t - g t) 0 0 := by
    have h1C := HasDerivAt.const_add (1 : 𝔸) (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const C)
    have hE : ∀ X : 𝔸, HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • X)) X 0 :=
      fun X ↦ by simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
    simpa [f, g, Pi.mul_def, Pi.sub_def] using ((h1C.mul (hE A)).mul (hE B)).sub (hE (C + A + B))
  have hM_diff : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) * ‖f (M : ℝ)⁻¹ - g (M : ℝ)⁻¹‖)
      Filter.atTop (nhds 0) := by
    refine ((hasDerivAt_iff_tendsto.mp hfg0).comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M _; simp [f, g, inv_inv]
  set R : ℝ := ‖C‖ + ‖A‖ + ‖B‖; have hR0 : 0 ≤ R := by positivity
  have hE_le : ∀ (t : ℝ), 0 ≤ t → ∀ X : 𝔸, ‖NormedSpace.exp (t • X)‖ ≤ Real.exp (t * ‖X‖) :=
    fun t ht X ↦ by simpa [Real.norm_of_nonneg ht, mul_comm] using TauCeti.norm_exp_smul_le h1 X t
  have hfu : ∀ M : ℕ, ‖f (M : ℝ)⁻¹‖ ≤ Real.exp ((M : ℝ)⁻¹ * R) := fun M ↦ by
    set t : ℝ := (M : ℝ)⁻¹; have ht : 0 ≤ t := inv_nonneg.mpr (Nat.cast_nonneg M)
    have hC_le : ‖(1 : 𝔸) + t • C‖ ≤ Real.exp (t * ‖C‖) := by
      calc ‖(1 : 𝔸) + t • C‖ ≤ ‖(1 : 𝔸)‖ + ‖t • C‖ := norm_add_le _ _
        _ ≤ 1 + t * ‖C‖ := by rw [norm_smul, Real.norm_of_nonneg ht]; linarith
        _ ≤ Real.exp (t * ‖C‖) := by linarith [Real.add_one_le_exp (t * ‖C‖)]
    calc ‖f t‖ ≤ (‖1 + t • C‖ * ‖NormedSpace.exp (t • A)‖) * ‖NormedSpace.exp (t • B)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (Real.exp (t * ‖C‖) * Real.exp (t * ‖A‖)) * Real.exp (t * ‖B‖) :=
          mul_le_mul (mul_le_mul hC_le (hE_le t ht A) (norm_nonneg _) (by positivity))
            (hE_le t ht B) (norm_nonneg _) (by positivity)
      _ = Real.exp (t * R) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hgu : ∀ M : ℕ, ‖g (M : ℝ)⁻¹‖ ≤ Real.exp ((M : ℝ)⁻¹ * R) := fun M ↦
    (hE_le _ (by positivity) (C + A + B)).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by linarith [norm_add_le (C + A) B, norm_add_le C A])
        (by positivity)))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_
    (by simpa using hM_diff.const_mul (Real.exp R))
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hgM : g (M : ℝ)⁻¹ ^ M = NormedSpace.exp (C + A + B) := by
    dsimp [g]; rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ hMne, one_smul]
  rw [dist_eq_norm, ← hgM]
  refine (norm_pow_sub_pow_le h1 _ _ (Real.one_le_exp (by positivity))
    (hfu M) (hgu M) M).trans_eq ?_
  rw [← Real.exp_nat_mul, mul_inv_cancel_left₀ hMne]; ring

/-- Euler–Trotter product formula for square complex matrices:
$\lim_{M \to \infty} \bigl((1 + M^{-1} C)\exp(M^{-1} A)\exp(M^{-1} B)\bigr)^M = \exp(C+A+B)$. -/
theorem tendsto_euler_trotter_pow {n : Type*} [Fintype n] [DecidableEq n]
    (C A B : Matrix n n ℂ) :
    Filter.Tendsto
      (fun M : ℕ ↦ ((1 + ((M : ℝ)⁻¹ : ℝ) • C) *
        NormedSpace.exp (((M : ℝ)⁻¹ : ℝ) • A) * NormedSpace.exp (((M : ℝ)⁻¹ : ℝ) • B)) ^ M)
      Filter.atTop (nhds (NormedSpace.exp (C + A + B))) := by
  let e : Matrix n n ℂ ≃ₐ[ℂ] ((n → ℂ) →L[ℂ] (n → ℂ)) :=
    (Matrix.toLinAlgEquiv' (R := ℂ) (n := n)).trans (Module.End.toContinuousLinearMap (n → ℂ))
  have he_cont : Continuous e.symm.toAlgHom := e.symm.toLinearMap.continuous_of_finiteDimensional
  have hrsmul : ∀ (r : ℝ) (T : (n → ℂ) →L[ℂ] (n → ℂ)), e.symm (r • T) = r • e.symm T :=
    fun r T ↦ by rw [← smul_one_smul ℂ r T, map_smul, smul_one_smul]
  have hexp : ∀ T : (n → ℂ) →L[ℂ] (n → ℂ),
      e.symm (NormedSpace.exp T) = NormedSpace.exp (e.symm T) := fun T ↦ by
    ext i j; let proj : ((n → ℂ) →L[ℂ] (n → ℂ)) →+ ℂ :=
      { toFun := fun S ↦ e.symm S i j, map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
    have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T).map proj
      ((continuous_apply j).comp ((continuous_apply i).comp he_cont))
    refine h1.unique ((Matrix.exp_series_hasSum_exp_apply (e.symm T) i j).congr_fun fun k ↦ ?_)
    change e.symm ((k.factorial⁻¹ : ℂ) • T ^ k) i j = (k.factorial⁻¹ : ℚ) • ((e.symm T) ^ k) i j
    rw [map_smul, map_pow, Matrix.smul_apply, ← Rat.cast_smul_eq_qsmul ℂ, Rat.cast_inv,
      Rat.cast_natCast]
  have hban := @banach_euler_trotter_pow ((n → ℂ) →L[ℂ] (n → ℂ)) _ _
    (NormedAlgebra.restrictScalars ℚ ℂ _) _ ContinuousLinearMap.norm_id_le (e C) (e A) (e B)
  have hlim := (he_cont.tendsto (NormedSpace.exp (e C + e A + e B))).comp hban
  change Filter.Tendsto (fun M ↦ e.symm _) Filter.atTop
    (nhds (e.symm (NormedSpace.exp (e C + e A + e B)))) at hlim
  rw [hexp, map_add, map_add, e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply] at hlim
  exact hlim.congr fun M ↦ by
    simp only [map_pow, map_mul, map_add, map_one, hrsmul, hexp, e.symm_apply_apply]
end EulerTrotter

/-! ### Master bipartite fermionic reflection trace inequality -/

section BipartiteReflection
universe u
private def StepPath (α : Type u) : ℕ → Type u | 0 => PUnit.{u + 1} | m + 1 => α × StepPath α m
private instance instUniqueStepPathZero (α : Type u) : Unique (StepPath α 0) :=
  inferInstanceAs (Unique PUnit.{u + 1})
private instance instFintypeStepPath {α : Type u} [Fintype α] : ∀ m : ℕ, Fintype (StepPath α m)
  | 0 => inferInstanceAs (Fintype PUnit.{u + 1})
  | m + 1 => @instFintypeProd α (StepPath α m) _ (instFintypeStepPath m)
private def pathProd {R : Type*} {α : Type u} [Semiring R] (f : α → R) :
    ∀ {m : ℕ}, StepPath α m → R | 0, _ => 1 | _ + 1, p => f p.1 * pathProd f p.2
private theorem sum_pow_eq_sum_pathProd {R : Type*} {α : Type u} [Semiring R] [Fintype α]
    (f : α → R) : ∀ m : ℕ, (∑ a : α, f a) ^ m = ∑ p : StepPath α m, pathProd f p
  | 0 => by simp [pathProd]
  | m + 1 => by rw [pow_succ', sum_pow_eq_sum_pathProd f m, Finset.sum_mul_sum]
                exact (Fintype.sum_prod_type fun p : α × StepPath α m ↦ f p.1 * pathProd f p.2).symm
private theorem pathProd_smul {L d : ℕ} [NeZero L] {α : Type u} (c : α → ℂ) (f : α → FockOp L d) :
    ∀ {m : ℕ} (p : StepPath α m), pathProd (fun a ↦ c a • f a) p = pathProd c p • pathProd f p
  | 0, _ => by simp [pathProd]
  | _ + 1, p => by rw [pathProd, pathProd_smul c f p.2, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
                   rfl
private theorem fockReflection_pathProd {L d : ℕ} [NeZero L] (π : Mode L d ≃ Mode L d)
    {α : Type u} (f : α → FockOp L d) : ∀ {m : ℕ} (p : StepPath α m),
      fockReflection L d π (pathProd f p) = pathProd (fun a ↦ fockReflection L d π (f a)) p
  | 0, _ => fockReflection_one L d π
  | _ + 1, p => by rw [pathProd, fockReflection_mul, fockReflection_pathProd]; rfl
private def pathCount {α : Type u} (pred : α → Bool) : ∀ {m : ℕ}, StepPath α m → ℕ
  | 0, _ => 0 | _ + 1, p => (if pred p.1 then 1 else 0) + pathCount pred p.2
private def pathPhase {α : Type u} (θ : α → ℝ) : ∀ {m : ℕ}, StepPath α m → ℝ
  | 0, _ => 0 | _ + 1, p => θ p.1 + pathPhase θ p.2
private theorem inModeAlg_pathProd {L d : ℕ} [NeZero L] {S : Set (Mode L d)} {α : Type u}
    {f : α → FockOp L d} (hf : ∀ a, InModeAlg L d S (f a)) :
    ∀ {m : ℕ} (p : StepPath α m), InModeAlg L d S (pathProd f p)
  | 0, _ => inModeAlg_one S | _ + 1, p => (hf p.1).mul (inModeAlg_pathProd hf p.2)
private theorem parity_pathProd {L d : ℕ} [NeZero L] {α : Type u} (pred : α → Bool)
    {f : α → FockOp L d} (hf : ∀ a, fockParityOp L d * f a * fockParityOp L d =
      (if pred a then (-1 : ℂ) else 1) • f a) :
    ∀ {m : ℕ} (p : StepPath α m), fockParityOp L d * pathProd f p * fockParityOp L d =
      ((-1 : ℂ) ^ pathCount pred p) • pathProd f p
  | 0, _ => by simp [pathProd, pathCount]
  | _ + 1, p => by
    rw [pathProd, fockParityOp_conj_mul, hf p.1, parity_pathProd pred hf p.2, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, pathCount, pow_add]; congr 2; cases pred p.1 <;> simp
private theorem neg_one_pow_two_mul_add_one (q : ℕ) : (-1 : ℂ) ^ (2 * q + 1) = -1 := by
  rw [pow_succ, two_mul, pow_add, neg_one_pow_mul_self, one_mul]
private theorem isEven_or_isOdd_pathProd {L d : ℕ} [NeZero L] {α : Type u} (pred : α → Bool)
    {f : α → FockOp L d} (hf : ∀ a, fockParityOp L d * f a * fockParityOp L d =
      (if pred a then (-1 : ℂ) else 1) • f a) {m : ℕ} (p : StepPath α m) :
    (Even (pathCount pred p) → IsEvenFockOp (pathProd f p)) ∧
      (¬ Even (pathCount pred p) → IsOddFockOp (pathProd f p)) := by
  have hp := parity_pathProd pred hf p; refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun hodd ↦ ?_⟩
  · rw [isEvenFockOp_iff, hp, hq, pow_add, neg_one_pow_mul_self, one_smul]
  · obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp hodd
    rw [isOddFockOp_iff, hp, hq, neg_one_pow_two_mul_add_one, neg_one_smul]
private theorem pathProd_mul_comm_sign {L d : ℕ} [NeZero L] {S : Set (Mode L d)} {α : Type u}
    (pred : α → Bool) {f₁ g₂ : α → FockOp L d} (hf₁_alg : ∀ a, InModeAlg L d S (f₁ a))
    (hf₁_par : ∀ a, fockParityOp L d * f₁ a * fockParityOp L d =
      (if pred a then (-1 : ℂ) else 1) • f₁ a) (hg₂_alg : ∀ a, InModeAlg L d Sᶜ (g₂ a))
    (hg₂_even : ∀ a, pred a = false → IsEvenFockOp (g₂ a))
    (hg₂_odd : ∀ a, pred a = true → IsOddFockOp (g₂ a)) :
    ∀ {m : ℕ} (p : StepPath α m), pathProd (fun a ↦ f₁ a * g₂ a) p =
      ((-1 : ℂ) ^ (pathCount pred p).choose 2) • (pathProd f₁ p * pathProd g₂ p)
  | 0, _ => by simp [pathProd, pathCount]
  | _ + 1, p => by
    rw [pathProd, pathProd_mul_comm_sign pred hf₁_alg hf₁_par hg₂_alg hg₂_even hg₂_odd p.2,
      Matrix.mul_smul]
    set A' := pathProd f₁ p.2; set B' := pathProd g₂ p.2
    have hA'_alg : InModeAlg L d S A' := inModeAlg_pathProd hf₁_alg p.2
    cases hpa : pred p.1
    · have hcomm := ((hg₂_alg p.1).commute_of_isEven_left disjoint_compl_right.symm hA'_alg
        (hg₂_even p.1 hpa)).eq
      rw [show pathCount pred p = pathCount pred p.2 by simp [pathCount, hpa], pathProd, pathProd]
      congr 1; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (g₂ p.1) A', hcomm, Matrix.mul_assoc]
    · have hswap : g₂ p.1 * A' = ((-1 : ℂ) ^ pathCount pred p.2) • (A' * g₂ p.1) := by
        by_cases hev : Even (pathCount pred p.2)
        · obtain ⟨q, hq⟩ := hev
          rw [((hg₂_alg p.1).commute_of_isEven_right disjoint_compl_right.symm hA'_alg
              ((isEven_or_isOdd_pathProd pred hf₁_par p.2).1 ⟨q, hq⟩)).eq,
            hq, pow_add, neg_one_pow_mul_self, one_smul]
        · obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp hev
          rw [(hg₂_alg p.1).anticommute_of_isOdd disjoint_compl_right.symm hA'_alg
              (hg₂_odd p.1 hpa) ((isEven_or_isOdd_pathProd pred hf₁_par p.2).2 hev),
            hq, neg_one_pow_two_mul_add_one, neg_one_smul]
      have hcnt : (pathCount pred p).choose 2 =
          pathCount pred p.2 + (pathCount pred p.2).choose 2 := by
        rw [show pathCount pred p = pathCount pred p.2 + 1 by simp [pathCount, hpa, add_comm],
          Nat.choose_succ_succ' _ 1, Nat.choose_one_right]
      have hmul : (f₁ p.1 * g₂ p.1) * (A' * B') =
          ((-1 : ℂ) ^ pathCount pred p.2) • ((f₁ p.1 * A') * (g₂ p.1 * B')) := by
        rw [show (f₁ p.1 * g₂ p.1) * (A' * B') = f₁ p.1 * (g₂ p.1 * A') * B' by
          simp only [Matrix.mul_assoc], hswap, Matrix.mul_smul, Matrix.smul_mul]
        simp only [Matrix.mul_assoc]
      rw [hmul, smul_smul, ← pow_add, add_comm ((pathCount pred p.2).choose 2), ← hcnt,
        pathProd, pathProd]
private theorem neg_I_pow_mul_neg_one_pow_choose_two :
    ∀ q : ℕ, (-I : ℂ) ^ (2 * q) * (-1 : ℂ) ^ (2 * q).choose 2 = 1
  | 0 => by norm_num
  | q + 1 => by
    have hch : (2 * (q + 1)).choose 2 = 4 * q + 1 + (2 * q).choose 2 := by
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, Nat.choose_succ_succ,
        Nat.choose_one_right, Nat.choose_succ_succ, Nat.choose_one_right,
        show (2 * q).choose (Nat.succ 1) = (2 * q).choose 2 from rfl]; omega
    have hpow1 : (-1 : ℂ) ^ (4 * q + 1 + (2 * q).choose 2) = -((-1 : ℂ) ^ (2 * q).choose 2) := by
      rw [pow_add, pow_succ, show 4 * q = 2 * q + 2 * q by omega, pow_add, neg_one_pow_mul_self]
      ring
    have hpowI : (-I : ℂ) ^ (2 * (q + 1)) = -((-I : ℂ) ^ (2 * q)) := by
      rw [show 2 * (q + 1) = 2 * q + 2 by omega, pow_add, show (-I : ℂ) ^ 2 = -1 by simp]; ring
    rw [hch, hpow1, hpowI, neg_mul_neg]; exact neg_I_pow_mul_neg_one_pow_choose_two q
private theorem pathProd_scalar_decomp {α : Type u} (pred : α → Bool) (mag θ : α → ℝ) :
    ∀ {m : ℕ} (p : StepPath α m), pathProd (fun a ↦ (if pred a then (-I : ℂ) else 1) *
      (mag a : ℂ) * Complex.exp (I * (θ a : ℂ))) p = (-I : ℂ) ^ pathCount pred p *
        Complex.ofReal (pathProd mag p) * Complex.exp (I * Complex.ofReal (pathPhase θ p))
  | 0, _ => by simp [pathProd, pathCount, pathPhase]
  | _ + 1, p => by
    rw [pathProd, pathProd_scalar_decomp pred mag θ p.2, pathCount, pathPhase, pathProd,
      pow_add, Complex.ofReal_mul, Complex.ofReal_add, mul_add, Complex.exp_add,
      show (if pred p.1 then (-I : ℂ) else 1) = (-I : ℂ) ^ (if pred p.1 then 1 else 0) by
        cases pred p.1 <;> simp]; ring
private theorem pathProd_mag_nonneg {α : Type u} (pred : α → Bool) (wO : ℝ)
    {nonnegMag : α → ℝ} (hnn : ∀ a, 0 ≤ nonnegMag a) {m : ℕ} (p : StepPath α m)
    (hev : Even (pathCount pred p)) :
    0 ≤ pathProd (fun a ↦ (if pred a then wO else 1) * nonnegMag a) p := by
  have h : ∀ {k : ℕ} (q : StepPath α k),
      pathProd (fun a ↦ (if pred a then wO else 1) * nonnegMag a) q =
        wO ^ pathCount pred q * pathProd nonnegMag q ∧ 0 ≤ pathProd nonnegMag q := by
    intro k; induction k with
    | zero => intro _; simp [pathProd, pathCount]
    | succ _ ih =>
      intro q; refine ⟨?_, mul_nonneg (hnn q.1) (ih q.2).2⟩
      rw [pathProd, (ih q.2).1, pathCount, pathProd, pow_add]; cases pred q.1 <;> simp <;> ring
  rw [(h p).1]; exact mul_nonneg (hev.pow_nonneg wO) (h p).2

/-- Master bipartite fermionic reflection-positivity trace inequality, handling both
non-negative-weight even crossing terms $w_E(j) e^{i\varphi_E(j)} E_j \vartheta(E_j)$ and
imaginary-prefactor odd crossing terms $-i w_O e^{i\varphi_O(r)} O_r \vartheta(O_r)$. -/
theorem norm_trace_exp_sq_le_of_fermion_reflection {L d : ℕ} [NeZero L]
    (π : Mode L d ≃ Mode L d) (hπ_inv : ∀ m, π (π m) = m)
    (S : Set (Mode L d)) (hπ_part : ∀ m, m ∈ S ↔ π m ∉ S)
    (X_L X_R : FockOp L d)
    (hXL_alg : InModeAlg L d S X_L) (hXL_even : IsEvenFockOp X_L)
    (hXR_alg : InModeAlg L d Sᶜ X_R) (hXR_even : IsEvenFockOp X_R)
    {ιE : Type*} [Fintype ιE] (wE φE : ιE → ℝ) (E : ιE → FockOp L d)
    (hwE : ∀ j, 0 ≤ wE j) (hE_alg : ∀ j, InModeAlg L d S (E j))
    (hE_even : ∀ j, IsEvenFockOp (E j))
    {ιO : Type*} [Fintype ιO] (wO : ℝ) (φO : ιO → ℝ) (O : ιO → FockOp L d)
    (hO_alg : ∀ r, InModeAlg L d S (O r)) (hO_odd : ∀ r, IsOddFockOp (O r)) :
    let C : (ιE → ℝ) → (ιO → ℝ) → FockOp L d := fun φE' φO' ↦
      (∑ j : ιE, ((wE j : ℂ) * Complex.exp (I * (φE' j : ℂ))) •
        (E j * fockReflection L d π (E j))) +
      ∑ r : ιO, ((-I * (wO : ℂ)) * Complex.exp (I * (φO' r : ℂ))) •
        (O r * fockReflection L d π (O r))
    ‖(NormedSpace.exp (X_L + X_R + C φE φO)).trace‖ ^ 2 ≤
      RCLike.re (NormedSpace.exp (X_L + fockReflection L d π X_L + C 0 0)).trace *
        RCLike.re (NormedSpace.exp (fockReflection L d π X_R + X_R + C 0 0)).trace := by
  intro C
  have hπ_S : ∀ m ∈ S, π m ∉ S := fun m hm ↦ (hπ_part m).mp hm
  have hπ_Sc : ∀ m ∈ Sᶜ, π m ∈ S := fun m hm ↦ (hπ_part (π m)).mpr (by simpa [hπ_inv] using hm)
  set Y_R : FockOp L d := fockReflection L d π X_R
  have hYR_alg : InModeAlg L d S Y_R := hXR_alg.fockReflection_of_mapsTo π hπ_Sc
  have hYR_even : IsEvenFockOp Y_R := hXR_even.fockReflection π
  have hYR_refl : fockReflection L d π Y_R = X_R := fockReflection_involutive L d hπ_inv X_R
  let StepIdx := Unit ⊕ ιE ⊕ ιO
  let isOddStep : StepIdx → Bool | Sum.inr (Sum.inr _) => true | _ => false
  let stepNonnegMag (h : ℝ) : StepIdx → ℝ
    | Sum.inl () => 1 | Sum.inr (Sum.inl j) => h * wE j | Sum.inr (Sum.inr _) => h
  let stepMag (h : ℝ) : StepIdx → ℝ := fun a ↦ (if isOddStep a then wO else 1) * stepNonnegMag h a
  let stepAngle (φE' : ιE → ℝ) (φO' : ιO → ℝ) : StepIdx → ℝ
    | Sum.inl () => 0 | Sum.inr (Sum.inl j) => φE' j | Sum.inr (Sum.inr r) => φO' r
  let stepCoeff (h : ℝ) (φE' : ιE → ℝ) (φO' : ιO → ℝ) : StepIdx → ℂ := fun a ↦
    (if isOddStep a then (-I : ℂ) else 1) * (stepMag h a : ℂ) *
      Complex.exp (I * (stepAngle φE' φO' a : ℂ))
  let stepOp (h : ℝ) (Z : FockOp L d) : StepIdx → FockOp L d
    | Sum.inl () => NormedSpace.exp (h • Z) | Sum.inr (Sum.inl j) => E j * NormedSpace.exp (h • Z)
    | Sum.inr (Sum.inr r) => O r * NormedSpace.exp (h • Z)
  let trotterStep (h : ℝ) (Z₁ Z₂ : FockOp L d) (φE' : ιE → ℝ) (φO' : ιO → ℝ) : FockOp L d :=
    (1 + h • C φE' φO') * NormedSpace.exp (h • Z₁) * NormedSpace.exp (h • fockReflection L d π Z₂)
  have hstep_alg : ∀ (h : ℝ) (Z : FockOp L d), InModeAlg L d S Z →
      ∀ a, InModeAlg L d S (stepOp h Z a) := fun h Z hZ ↦ fun
    | Sum.inl () => (hZ.smul h).exp | Sum.inr (Sum.inl j) => (hE_alg j).mul (hZ.smul h).exp
    | Sum.inr (Sum.inr r) => (hO_alg r).mul (hZ.smul h).exp
  have htrotter_trace : ∀ (M : ℕ) (Z₁ Z₂ : FockOp L d) (φE' : ιE → ℝ) (φO' : ιO → ℝ),
      InModeAlg L d S Z₁ → IsEvenFockOp Z₁ → InModeAlg L d S Z₂ → IsEvenFockOp Z₂ →
      (trotterStep (M : ℝ)⁻¹ Z₁ Z₂ φE' φO' ^ M).trace =
        ∑ p : { p : StepPath StepIdx M // Even (pathCount isOddStep p) },
          (Complex.ofReal (pathProd (stepMag (M : ℝ)⁻¹) p.1) *
            Complex.exp (I * Complex.ofReal (pathPhase (stepAngle φE' φO') p.1))) *
            (pathProd (stepOp (M : ℝ)⁻¹ Z₁) p.1 *
              fockReflection L d π (pathProd (stepOp (M : ℝ)⁻¹ Z₂) p.1)).trace := by
    intro M Z₁ Z₂ φE' φO' hZ₁_alg hZ₁_ev hZ₂_alg hZ₂_ev; set h : ℝ := (M : ℝ)⁻¹
    have hK₁_alg : InModeAlg L d S (NormedSpace.exp (h • Z₁)) := (hZ₁_alg.smul h).exp
    have hK₁_ev : IsEvenFockOp (NormedSpace.exp (h • Z₁)) := (hZ₁_ev.smul h).exp
    have hK₂_ev : IsEvenFockOp (NormedSpace.exp (h • Z₂)) := (hZ₂_ev.smul h).exp
    have hK₂_refl : fockReflection L d π (NormedSpace.exp (h • Z₂)) =
        NormedSpace.exp (h • fockReflection L d π Z₂) := by
      rw [fockReflection_exp, fockReflection_real_smul]
    have hcomm_cross : ∀ X : FockOp L d, InModeAlg L d S X →
        (X * NormedSpace.exp (h • Z₁)) * fockReflection L d π (X * NormedSpace.exp (h • Z₂)) =
          (X * fockReflection L d π X) * NormedSpace.exp (h • Z₁) *
            NormedSpace.exp (h • fockReflection L d π Z₂) := fun X hX ↦ by
      rw [fockReflection_mul, hK₂_refl]
      have hc := (hK₁_alg.commute_of_isEven_left disjoint_compl_right
        (hX.fockReflection π hπ_S) hK₁_ev).eq
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (NormedSpace.exp (h • Z₁)) (fockReflection L d π X), hc,
        Matrix.mul_assoc]
    have hstep_eq : trotterStep h Z₁ Z₂ φE' φO' =
        ∑ a : StepIdx, stepCoeff h φE' φO' a •
          (stepOp h Z₁ a * fockReflection L d π (stepOp h Z₂ a)) := by
      rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type]
      dsimp only [trotterStep, C]
      rw [smul_add, Finset.smul_sum, Finset.smul_sum, add_mul, one_mul, add_mul, add_mul,
        add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]; congr 1
      · simp [stepCoeff, isOddStep, stepMag, stepNonnegMag, stepAngle, stepOp, hK₂_refl]
      · congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hcomm_cross (E j) (hE_alg j), ← smul_one_smul ℂ h, smul_smul, Complex.real_smul,
            mul_one, Matrix.smul_mul, Matrix.smul_mul]
          congr 1; simp [stepCoeff, isOddStep, stepMag, stepNonnegMag, stepAngle, mul_assoc]
        · refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hcomm_cross (O r) (hO_alg r), ← smul_one_smul ℂ h, smul_smul, Complex.real_smul,
            mul_one, Matrix.smul_mul, Matrix.smul_mul]
          congr 1; simp [stepCoeff, isOddStep, stepMag, stepNonnegMag, stepAngle]; ring
    have hstep_par : ∀ Z, IsEvenFockOp Z → ∀ a,
        fockParityOp L d * stepOp h Z a * fockParityOp L d =
          (if isOddStep a then (-1 : ℂ) else 1) • stepOp h Z a := fun Z hZ ↦ fun
      | Sum.inl () => by simpa [stepOp, isOddStep] using (hZ.smul h).exp
      | Sum.inr (Sum.inl j) => by simpa [stepOp, isOddStep] using (hE_even j).mul (hZ.smul h).exp
      | Sum.inr (Sum.inr r) => by
          simpa [stepOp, isOddStep] using (hO_odd r).mul_even (hZ.smul h).exp
    have hg₂_alg : ∀ a, InModeAlg L d Sᶜ (fockReflection L d π (stepOp h Z₂ a)) :=
      fun a ↦ (hstep_alg h Z₂ hZ₂_alg a).fockReflection π hπ_S
    have hg₂_ev : ∀ a, isOddStep a = false →
        IsEvenFockOp (fockReflection L d π (stepOp h Z₂ a)) := fun
      | Sum.inl (), _ => hK₂_ev.fockReflection π | Sum.inr (Sum.inr _), ha => nomatch ha
      | Sum.inr (Sum.inl j), _ => ((hE_even j).mul hK₂_ev).fockReflection π
    have hg₂_odd : ∀ a, isOddStep a = true →
        IsOddFockOp (fockReflection L d π (stepOp h Z₂ a)) := fun
      | Sum.inl (), ha => nomatch ha | Sum.inr (Sum.inl _), ha => nomatch ha
      | Sum.inr (Sum.inr r), _ => ((hO_odd r).mul_even hK₂_ev).fockReflection π
    rw [hstep_eq, sum_pow_eq_sum_pathProd, Matrix.trace_sum]; classical
    let term : StepPath StepIdx M → ℂ := fun p ↦
      (pathProd (fun a ↦ stepCoeff h φE' φO' a •
        (stepOp h Z₁ a * fockReflection L d π (stepOp h Z₂ a))) p).trace
    change ∑ p : StepPath StepIdx M, term p = _
    have hterm_odd : ∀ p, ¬ Even (pathCount isOddStep p) → term p = 0 := fun p hp ↦ by
      dsimp only [term]; rw [pathProd_smul, pathProd_mul_comm_sign isOddStep
        (hstep_alg h Z₁ hZ₁_alg) (hstep_par Z₁ hZ₁_ev) hg₂_alg hg₂_ev hg₂_odd p,
        ← fockReflection_pathProd, smul_smul, Matrix.trace_smul,
        trace_mul_fockReflection_eq_zero_of_isOdd π hπ_S
          (inModeAlg_pathProd (hstep_alg h Z₁ hZ₁_alg) p)
          (inModeAlg_pathProd (hstep_alg h Z₂ hZ₂_alg) p)
          (Or.inl ((isEven_or_isOdd_pathProd isOddStep (hstep_par Z₁ hZ₁_ev) p).2 hp)), smul_zero]
    let sEv := Finset.univ.filter fun p : StepPath StepIdx M ↦ Even (pathCount isOddStep p)
    have hsum1 : ∑ p : StepPath StepIdx M, term p = ∑ p ∈ sEv, term p :=
      (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦
        hterm_odd p fun hev ↦ hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev⟩)).symm
    have hsum2 : ∑ p ∈ sEv, term p =
        ∑ p : { p : StepPath StepIdx M // Even (pathCount isOddStep p) }, term p.1 :=
      Finset.sum_bij (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun b _ ↦ ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩) (fun _ _ ↦ rfl)
    rw [hsum1, hsum2]; refine Finset.sum_congr rfl fun p _ ↦ ?_; dsimp only [term]
    rw [pathProd_smul, pathProd_mul_comm_sign isOddStep (hstep_alg h Z₁ hZ₁_alg)
      (hstep_par Z₁ hZ₁_ev) hg₂_alg hg₂_ev hg₂_odd p.1, ← fockReflection_pathProd, smul_smul,
      Matrix.trace_smul, smul_eq_mul, pathProd_scalar_decomp]
    obtain ⟨q, hq⟩ := p.2; rw [show pathCount isOddStep p.1 = 2 * q by omega]
    linear_combination Complex.ofReal (pathProd (stepMag h) p.1) *
      Complex.exp (I * Complex.ofReal (pathPhase (stepAngle φE' φO') p.1)) *
      (pathProd (stepOp h Z₁) p.1 * fockReflection L d π (pathProd (stepOp h Z₂) p.1)).trace *
      neg_I_pow_mul_neg_one_pow_choose_two q
  have hsmul_tr : ∀ (c₁ c₂ : ℂ) (P₁ P₂ : FockOp L d),
      (c₁ • P₁ * fockReflection L d π (c₂ • P₂)).trace =
        (c₁ * star c₂) * (P₁ * fockReflection L d π P₂).trace := fun c₁ c₂ P₁ P₂ ↦ by
    rw [fockReflection_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
      smul_eq_mul]
  have hM_ineq : ∀ M : ℕ, ‖(trotterStep (M : ℝ)⁻¹ X_L Y_R φE φO ^ M).trace‖ ^ 2 ≤
      RCLike.re (trotterStep (M : ℝ)⁻¹ X_L X_L 0 0 ^ M).trace *
        RCLike.re (trotterStep (M : ℝ)⁻¹ Y_R Y_R 0 0 ^ M).trace := fun M ↦ by
    set h : ℝ := (M : ℝ)⁻¹; have hh : 0 ≤ h := inv_nonneg.mpr (Nat.cast_nonneg M)
    have hnn : ∀ a : StepIdx, 0 ≤ stepNonnegMag h a := fun
      | Sum.inl () => zero_le_one | Sum.inr (Sum.inl j) => mul_nonneg hh (hwE j)
      | Sum.inr (Sum.inr _) => hh
    let EvPath := { p : StepPath StepIdx M // Even (pathCount isOddStep p) }
    have hmag_nn : ∀ p : EvPath, 0 ≤ pathProd (stepMag h) p.1 :=
      fun p ↦ pathProd_mag_nonneg isOddStep wO hnn p.1 p.2
    let rWeight : EvPath → ℝ := fun p ↦ Real.sqrt (pathProd (stepMag h) p.1)
    let phase : EvPath → ℂ :=
      fun p ↦ Complex.exp (I * Complex.ofReal (pathPhase (stepAngle φE φO) p.1))
    let Afam : EvPath → FockOp L d :=
      fun p ↦ ((rWeight p : ℂ) * phase p) • pathProd (stepOp h X_L) p.1
    let Bfam : EvPath → FockOp L d := fun p ↦ (rWeight p : ℂ) • pathProd (stepOp h Y_R) p.1
    have hAfam_alg : ∀ p : EvPath, InModeAlg L d S (Afam p) :=
      fun p ↦ (inModeAlg_pathProd (hstep_alg h X_L hXL_alg) p.1).smul _
    have hBfam_alg : ∀ p : EvPath, InModeAlg L d S (Bfam p) :=
      fun p ↦ (inModeAlg_pathProd (hstep_alg h Y_R hYR_alg) p.1).smul _
    have hphase0 : ∀ p : EvPath,
        Complex.exp (I * Complex.ofReal (pathPhase (stepAngle 0 0) p.1)) = 1 := by
      have hz : stepAngle 0 0 = fun _ ↦ 0 := by ext (⟨⟩ | _ | _) <;> rfl
      have hpz : ∀ {m : ℕ} (q : StepPath StepIdx m),
          pathPhase (fun _ : StepIdx ↦ (0 : ℝ)) q = 0 := fun {m} q ↦ by
        induction m with | zero => rfl | succ _ ih => rw [pathPhase, zero_add, ih q.2]
      intro p; rw [hz, hpz p.1]; simp
    have hphase_unit : ∀ p : EvPath, phase p * star (phase p) = 1 := fun p ↦ by
      dsimp only [phase]; rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      rw [show I * Complex.ofReal (pathPhase (stepAngle φE φO) p.1) +
          (starRingEnd ℂ) (I * Complex.ofReal (pathPhase (stepAngle φE φO) p.1)) = 0 by
        rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring, Complex.exp_zero]
    have hr_sq : ∀ p : EvPath, (rWeight p : ℂ) * star (rWeight p : ℂ) =
        Complex.ofReal (pathProd (stepMag h) p.1) := fun p ↦ by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hmag_nn p)]
    have hcross : ∑ p : EvPath, (Afam p * fockReflection L d π (Bfam p)).trace =
        (trotterStep h X_L Y_R φE φO ^ M).trace := by
      rw [htrotter_trace M X_L Y_R φE φO hXL_alg hXL_even hYR_alg hYR_even]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; dsimp only [Afam, Bfam]; rw [hsmul_tr]; congr 1
      linear_combination phase p * hr_sq p
    have hdiagA : ∑ p : EvPath, RCLike.re (Afam p * fockReflection L d π (Afam p)).trace =
        RCLike.re (trotterStep h X_L X_L 0 0 ^ M).trace := by
      rw [htrotter_trace M X_L X_L 0 0 hXL_alg hXL_even hXL_alg hXL_even, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [Afam]; rw [hsmul_tr, hphase0 p, mul_one, star_mul]; congr 2
      linear_combination (phase p * star (phase p)) * hr_sq p +
        Complex.ofReal (pathProd (stepMag h) p.1) * hphase_unit p
    have hdiagB : ∑ p : EvPath, RCLike.re (Bfam p * fockReflection L d π (Bfam p)).trace =
        RCLike.re (trotterStep h Y_R Y_R 0 0 ^ M).trace := by
      rw [htrotter_trace M Y_R Y_R 0 0 hYR_alg hYR_even hYR_alg hYR_even, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [Bfam]; rw [hsmul_tr, hphase0 p, mul_one, hr_sq p]
    rw [← hcross, ← hdiagA, ← hdiagB]
    exact norm_sum_trace_mul_fockReflection_sq_le π hπ_S Afam Bfam hAfam_alg hBfam_alg
  have hcont_tr : Continuous (fun X : FockOp L d ↦ X.trace) :=
    (Matrix.traceLinearMap (FockState L d) ℂ ℂ).continuous_of_finiteDimensional
  have htend_trotter : ∀ (Z₁ Z₂ : FockOp L d) (φE' : ιE → ℝ) (φO' : ιO → ℝ),
      Filter.Tendsto (fun M : ℕ ↦ (trotterStep (M : ℝ)⁻¹ Z₁ Z₂ φE' φO' ^ M).trace) Filter.atTop
        (nhds (NormedSpace.exp (Z₁ + fockReflection L d π Z₂ + C φE' φO')).trace) := by
    intro Z₁ Z₂ φE' φO'
    rw [← show C φE' φO' + Z₁ + fockReflection L d π Z₂ =
        Z₁ + fockReflection L d π Z₂ + C φE' φO' by abel]
    exact hcont_tr.continuousAt.tendsto.comp
      (tendsto_euler_trotter_pow (C φE' φO') Z₁ (fockReflection L d π Z₂))
  have hA0 := htend_trotter X_L X_L 0 0
  have hB0 := htend_trotter Y_R Y_R 0 0; rw [hYR_refl] at hB0
  have hLR := htend_trotter X_L Y_R φE φO; rw [hYR_refl] at hLR
  exact le_of_tendsto_of_tendsto ((hLR.norm).pow 2)
    ((RCLike.continuous_re.continuousAt.tendsto.comp hA0).mul
      (RCLike.continuous_re.continuousAt.tendsto.comp hB0))
    (Filter.Eventually.of_forall hM_ineq)
end BipartiteReflection

end Papers.arxiv_2205_00835
