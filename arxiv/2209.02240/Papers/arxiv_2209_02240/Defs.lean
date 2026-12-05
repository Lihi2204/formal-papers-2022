module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Gao, Nengkun Yu, "Sample optimal
   tomography of quantum Markov chains", arXiv:2209.02240, https://arxiv.org/abs/2209.02240,
   DOI: https://doi.org/10.1109/TIT.2025.3584694. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Papers.arxiv_2209_02240.MatrixDefs

import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing

/-!
# Core Quantum Information Carriers for `arXiv:2209.02240`

Defines the quantum channels, tripartite and multipartite Petz recovery maps, quantum Markov
chains, tensor powers, and operational protocols used throughout the formalization of Li Gao and
Nengkun Yu, *Sample optimal tomography of quantum Markov chains* (`arXiv:2209.02240`), re-exporting
the matrix functional calculus and Schatten norm primitives from
`Papers.arxiv_2209_02240.MatrixDefs`:

* `QuantumChannel`: finite-dimensional completely positive trace-preserving (CPTP) maps in
  Kraus operator-sum form, together with adjoint maps, bipartite extensions, and Stinespring
  dilations.
* Tripartite lifts (`liftAB`, `liftBC`, `liftB`), marginals (`partialTraceA`, `partialTraceC`,
  `marginalB`), the tripartite and general Petz recovery maps (`tripartitePetzMap`,
  `petzRecoveryState`, `petzRecoveryStateLeft`, `generalPetzMap`), and quantum Markov chains
  (`IsQuantumMarkovChain`, `IsMultipartiteQMC`).
* `tensorPowerState`: `n`-fold tensor power `ρ^{⊗ n}` of a quantum state, and operational
  POVM-based definitions for quantum state tomography, certification, `ℓ₂` closeness testing, and
  quantum Markov chain testing.

All definitions reuse canonical `Cslib.Quantum` and `TauCeti` carriers and are isolated under
`namespace Papers.arxiv_2209_02240`.
-/

public section

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder ENNReal Kronecker MatrixOrder

namespace Papers.arxiv_2209_02240

/-! ### Quantum channels in Kraus representation -/

section Channels

/-- A finite-dimensional quantum channel (CPTP map) `Φ : M_ι(ℂ) → M_κ(ℂ)` in Kraus
operator-sum representation `Φ(ρ) = ∑_a K_a ρ K_aᴴ` with `∑_a K_aᴴ K_a = 1`. -/
@[ext]
structure QuantumChannel (ι κ α : Type*) [Fintype ι] [Fintype κ] [Fintype α] [DecidableEq ι] where
  /-- The Kraus operators `K_a : Matrix κ ι ℂ`. -/
  kraus : α → Matrix κ ι ℂ
  /-- Trace-preservation condition `∑ a, (K a)ᴴ * K a = 1`. -/
  trace_preserving : ∑ a : α, (kraus a)ᴴ * kraus a = 1

namespace QuantumChannel

section Ops

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α] [DecidableEq ι]

/-- Apply a quantum channel `Φ(X) = ∑_a K_a X K_aᴴ`. -/
noncomputable def apply (Φ : QuantumChannel ι κ α) (X : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  ∑ a : α, Φ.kraus a * X * (Φ.kraus a)ᴴ

/-- Adjoint (Heisenberg picture) map `Φ*(Y) = ∑_a K_aᴴ Y K_a`. -/
noncomputable def adjoint (Φ : QuantumChannel ι κ α) (Y : Matrix κ κ ℂ) : Matrix ι ι ℂ :=
  ∑ a : α, (Φ.kraus a)ᴴ * Y * Φ.kraus a

/-- Operator-sum expansion of channel application. -/
theorem apply_eq_sum (Φ : QuantumChannel ι κ α) (X : Matrix ι ι ℂ) :
    Φ.apply X = ∑ a : α, Φ.kraus a * X * (Φ.kraus a)ᴴ := by
  unfold apply
  rfl

/-- Operator-sum expansion of the Heisenberg adjoint map. -/
theorem adjoint_eq_sum (Φ : QuantumChannel ι κ α) (Y : Matrix κ κ ℂ) :
    Φ.adjoint Y = ∑ a : α, (Φ.kraus a)ᴴ * Y * Φ.kraus a := by
  unfold adjoint
  rfl

/-- Channel application is subtractive. -/
theorem apply_sub (Φ : QuantumChannel ι κ α) (X Y : Matrix ι ι ℂ) :
    Φ.apply (X - Y) = Φ.apply X - Φ.apply Y := by
  simp only [apply, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

/-- The Heisenberg adjoint map commutes with conjugate transpose. -/
theorem adjoint_conjTranspose (Φ : QuantumChannel ι κ α) (Y : Matrix κ κ ℂ) :
    (Φ.adjoint Y)ᴴ = Φ.adjoint Yᴴ := by
  simp [adjoint, conjTranspose_sum, conjTranspose_mul, Matrix.mul_assoc]

/-- Channel application is additive. -/
theorem apply_add (Φ : QuantumChannel ι κ α) (X Y : Matrix ι ι ℂ) :
    Φ.apply (X + Y) = Φ.apply X + Φ.apply Y := by
  simp only [apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

/-- Channel application is `ℂ`-homogeneous. -/
theorem apply_smul (Φ : QuantumChannel ι κ α) (c : ℂ) (X : Matrix ι ι ℂ) :
    Φ.apply (c • X) = c • Φ.apply X := by
  simp only [apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- Channel application preserves trace. -/
theorem trace_apply (Φ : QuantumChannel ι κ α) (X : Matrix ι ι ℂ) :
    (Φ.apply X).trace = X.trace := by
  unfold apply
  rw [trace_sum]
  calc ∑ a : α, (Φ.kraus a * X * (Φ.kraus a)ᴴ).trace
      = ∑ a : α, ((Φ.kraus a)ᴴ * Φ.kraus a * X).trace := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [trace_mul_comm (Φ.kraus a * X) (Φ.kraus a)ᴴ, Matrix.mul_assoc]
    _ = ((∑ a : α, (Φ.kraus a)ᴴ * Φ.kraus a) * X).trace := by
        rw [← trace_sum, Finset.sum_mul]
    _ = X.trace := by rw [Φ.trace_preserving, Matrix.one_mul]

/-- Channel application preserves positive semidefiniteness. -/
theorem posSemidef_apply (Φ : QuantumChannel ι κ α) {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    (Φ.apply X).PosSemidef :=
  posSemidef_sum _ fun a _ => hX.mul_mul_conjTranspose_same (Φ.kraus a)

/-- Channel application maps density matrices to density matrices. -/
theorem isDensityMatrix_apply (Φ : QuantumChannel ι κ α) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (Φ.apply ρ) :=
  ⟨Φ.posSemidef_apply hρ.posSemidef, by rw [Φ.trace_apply, hρ.trace_eq_one]⟩

/-- The adjoint map is unital: `Φ*(1) = 1`. -/
@[simp] theorem adjoint_one (Φ : QuantumChannel ι κ α) [DecidableEq κ] :
    Φ.adjoint 1 = 1 := by
  simp only [adjoint, Matrix.mul_one, Φ.trace_preserving]

/-- The adjoint map preserves positive semidefiniteness. -/
theorem posSemidef_adjoint (Φ : QuantumChannel ι κ α) {Y : Matrix κ κ ℂ} (hY : Y.PosSemidef) :
    (Φ.adjoint Y).PosSemidef :=
  posSemidef_sum _ fun a _ => hY.conjTranspose_mul_mul_same (Φ.kraus a)

/-- The adjoint map is monotone in the Loewner order. -/
theorem adjoint_mono (Φ : QuantumChannel ι κ α) {Y Z : Matrix κ κ ℂ} (hYZ : Y ≤ Z) :
    Φ.adjoint Y ≤ Φ.adjoint Z := by
  have hsub : (Z - Y).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hYZ)
  have hpos : (Φ.adjoint (Z - Y)).PosSemidef := Φ.posSemidef_adjoint hsub
  have heq : Φ.adjoint (Z - Y) = Φ.adjoint Z - Φ.adjoint Y := by
    simp only [adjoint, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
  rw [heq] at hpos
  exact sub_nonneg.mp hpos.nonneg

/-- Hilbert–Schmidt duality between `Φ` and `Φ*`: `Tr(Φ(X) Y) = Tr(X Φ*(Y))`. -/
theorem trace_apply_mul (Φ : QuantumChannel ι κ α) (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) :
    (Φ.apply X * Y).trace = (X * Φ.adjoint Y).trace := by
  unfold apply adjoint
  rw [Finset.sum_mul, Matrix.mul_sum, trace_sum, trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_assoc (Φ.kraus a), Matrix.mul_assoc (Φ.kraus a), trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The Stinespring dilation isometry `V : Matrix (κ × α) ι ℂ` of a Kraus channel `Φ`,
defined by `V (k, a) i = Φ.kraus a k i`. -/
noncomputable def stinespring (Φ : QuantumChannel ι κ α) : Matrix (κ × α) ι ℂ :=
  Matrix.of fun ka i => Φ.kraus ka.2 ka.1 i

/-- The Stinespring matrix is an isometry: `Vᴴ * V = 1`. -/
theorem stinespring_isometry (Φ : QuantumChannel ι κ α) :
    Φ.stinespringᴴ * Φ.stinespring = 1 := by
  rw [← Φ.trace_preserving]
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, stinespring, of_apply,
    Fintype.sum_prod_type, Matrix.sum_apply]
  rw [Finset.sum_comm]

/-- Stinespring dilation recovers `Φ`: `Tr_E(V X Vᴴ) = Φ(X)`. -/
theorem partialTraceRight_stinespring (Φ : QuantumChannel ι κ α) (X : Matrix ι ι ℂ) :
    partialTraceRight (Φ.stinespring * X * Φ.stinespringᴴ) = Φ.apply X := by
  ext k k'
  simp only [partialTraceRight_apply, apply, Matrix.sum_apply, Matrix.mul_apply,
    conjTranspose_apply, stinespring, of_apply, Finset.sum_mul]

/-- Stinespring dilation recovers the adjoint: `Vᴴ (Y ⊗ 1_E) V = Φ*(Y)`. -/
theorem stinespring_adjoint [DecidableEq α] (Φ : QuantumChannel ι κ α) (Y : Matrix κ κ ℂ) :
    Φ.stinespringᴴ * (Y ⊗ₖ (1 : Matrix α α ℂ)) * Φ.stinespring = Φ.adjoint Y := by
  ext i j
  simp only [adjoint, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, stinespring,
    of_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  calc ∑ k : κ, ∑ a : α, (∑ k' : κ, ∑ a' : α,
          star (Φ.kraus a' k' i) * (Y k' k * if a' = a then 1 else 0)) * Φ.kraus a k j
      = ∑ k : κ, ∑ a : α, (∑ k' : κ, star (Φ.kraus a k' i) * Y k' k) * Φ.kraus a k j := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun k' _ => ?_
        simp [mul_ite]
    _ = ∑ a : α, ∑ k : κ, (∑ k' : κ, star (Φ.kraus a k' i) * Y k' k) * Φ.kraus a k j :=
        Finset.sum_comm

/-- Bipartite extension `Φ ⊗ id_γ` of a quantum channel `Φ : M_ι(ℂ) → M_κ(ℂ)` acting on the
first subsystem of `ι × γ`. -/
@[expose] noncomputable def tensorId (Φ : QuantumChannel ι κ α) (γ : Type*)
    [Fintype γ] [DecidableEq γ] :
    QuantumChannel (ι × γ) (κ × γ) α where
  kraus a := Φ.kraus a ⊗ₖ (1 : Matrix γ γ ℂ)
  trace_preserving := by
    have hsum : ∑ a : α, ((Φ.kraus a)ᴴ * Φ.kraus a) ⊗ₖ (1 : Matrix γ γ ℂ) =
        (∑ a : α, (Φ.kraus a)ᴴ * Φ.kraus a) ⊗ₖ (1 : Matrix γ γ ℂ) := by
      ext p q
      simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      hsum, Φ.trace_preserving, one_kronecker_one]

/-- Partial trace over the spectator system commutes with `Φ ⊗ id_γ`. -/
theorem partialTraceRight_tensorId_apply (Φ : QuantumChannel ι κ α) {γ : Type*} [Fintype γ]
    [DecidableEq γ] (X : Matrix (ι × γ) (ι × γ) ℂ) :
    partialTraceRight ((Φ.tensorId γ).apply X) = Φ.apply (partialTraceRight X) := by
  ext k k'
  simp only [partialTraceRight_apply, apply, tensorId, Matrix.sum_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_kronecker, conjTranspose_one,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hstep : ∀ c : γ, ∀ i : ι,
      ∑ c₁ : γ, (if c₁ = c then
        (∑ j : ι, ∑ c₂ : γ, if c = c₂ then Φ.kraus a k j * X (j, c₂) (i, c₁) else 0) *
          star (Φ.kraus a k' i)
      else 0) =
      (∑ j : ι, Φ.kraus a k j * X (j, c) (i, c)) * star (Φ.kraus a k' i) := by
    intro c i
    rw [Finset.sum_eq_single c]
    · simp only [ite_true]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single c]
      · simp
      · intro c₂ _ hc₂; simp [Ne.symm hc₂]
      · simp
    · intro c₁ _ hc₁; simp [hc₁]
    · simp
  calc ∑ c : γ, ∑ i : ι, ∑ c₁ : γ,
          (if c₁ = c then
            (∑ j : ι, ∑ c₂ : γ, if c = c₂ then Φ.kraus a k j * X (j, c₂) (i, c₁) else 0) *
              star (Φ.kraus a k' i)
          else 0)
      = ∑ c : γ, ∑ i : ι,
          (∑ j : ι, Φ.kraus a k j * X (j, c) (i, c)) * star (Φ.kraus a k' i) :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => hstep c i
    _ = ∑ c : γ, ∑ i : ι, ∑ j : ι,
          Φ.kraus a k j * X (j, c) (i, c) * star (Φ.kraus a k' i) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => Finset.sum_mul ..
    _ = ∑ i : ι, ∑ j : ι, ∑ c : γ,
          Φ.kraus a k j * X (j, c) (i, c) * star (Φ.kraus a k' i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : ι, (∑ j : ι, Φ.kraus a k j * ∑ c : γ, X (j, c) (i, c)) * star (Φ.kraus a k' i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]

end Ops

/-- The partial trace over the right factor `Tr_κ : M_{ι × κ}(ℂ) → M_ι(ℂ)` as a quantum channel. -/
noncomputable def partialTraceRightChannel (ι κ : Type*) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] : QuantumChannel (ι × κ) ι κ where
  kraus k := Matrix.of fun i ik => if ik = (i, k) then (1 : ℂ) else 0
  trace_preserving := by
    ext ⟨i, k⟩ ⟨i', k'⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply,
      Prod.mk.injEq]
    by_cases h : i = i' ∧ k = k'
    · rcases h with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro a _ ha; simp [Ne.symm ha]
        · simp
      · intro b _ hb
        exact Finset.sum_eq_zero fun a _ => by simp [Ne.symm hb]
      · simp
    · simp only [h, ite_false]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => ?_
      by_cases h1 : i = a ∧ k = b
      · rcases h1 with ⟨rfl, rfl⟩
        have h2 : ¬(i' = i ∧ k' = k) := fun ⟨hi, hk⟩ => h ⟨hi.symm, hk.symm⟩
        simp [h2]
      · simp [h1]

/-- Applying `partialTraceRightChannel` agrees with `Cslib.Quantum.partialTraceRight`. -/
@[simp] theorem partialTraceRightChannel_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (X : Matrix (ι × κ) (ι × κ) ℂ) :
    (partialTraceRightChannel ι κ).apply X = partialTraceRight X := by
  ext i j
  simp only [apply, partialTraceRightChannel, partialTraceRight_apply, Matrix.sum_apply,
    Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ => by simp [ha]
      · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by simp [ha]
  · simp

/-- The adjoint of `partialTraceRightChannel` is `Y ↦ Y ⊗ₖ 1`. -/
@[simp] theorem partialTraceRightChannel_adjoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (Y : Matrix ι ι ℂ) :
    (partialTraceRightChannel ι κ).adjoint Y = Y ⊗ₖ (1 : Matrix κ κ ℂ) := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  simp only [adjoint, partialTraceRightChannel, Matrix.sum_apply, Matrix.mul_apply,
    conjTranspose_apply, of_apply, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hk : k = k'
  · subst hk
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single i']
      · rw [Finset.sum_eq_single i]
        · simp
        · intro a _ ha; simp [Ne.symm ha]
        · simp
      · intro a _ ha; simp [ha.symm]
      · simp
    · intro b _ hb
      exact Finset.sum_eq_zero fun a _ => by simp [Ne.symm hb]
    · simp
  · simp only [hk, ite_false, mul_zero]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => ?_
    by_cases h1 : k' = b
    · subst h1
      have h2 : k ≠ k' := hk
      simp only [Finset.sum_mul]
      exact Finset.sum_eq_zero fun c _ => by simp [h2]
    · simp [h1]

end QuantumChannel

end Channels

/-! ### Tripartite lifts, partial traces, and the Petz recovery map -/

section Tripartite

/-- Lift an operator on `A × B` to `A × (B × C)` by tensoring with `1_C` on the right. -/
noncomputable def liftAB {A B C : Type*} [DecidableEq C] (X : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × B × C) (A × B × C) ℂ :=
  Matrix.reindex (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C) (X ⊗ₖ (1 : Matrix C C ℂ))

/-- Lift an operator on `B × C` to `A × (B × C)` by tensoring with `1_A` on the left. -/
noncomputable def liftBC {A B C : Type*} [DecidableEq A] (Y : Matrix (B × C) (B × C) ℂ) :
    Matrix (A × B × C) (A × B × C) ℂ :=
  (1 : Matrix A A ℂ) ⊗ₖ Y

/-- Lift an operator on `B` to `A × (B × C)` as `1_A ⊗ Z ⊗ 1_C`. -/
noncomputable def liftB {A B C : Type*} [DecidableEq A] [DecidableEq C] (Z : Matrix B B ℂ) :
    Matrix (A × B × C) (A × B × C) ℂ :=
  (1 : Matrix A A ℂ) ⊗ₖ (Z ⊗ₖ (1 : Matrix C C ℂ))

/-- Partial trace over `A` of a tripartite matrix on `A × (B × C)`. -/
@[expose] noncomputable def partialTraceA {A B C : Type*} [Fintype A]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix (B × C) (B × C) ℂ :=
  partialTraceLeft ρ

/-- Partial trace over `C` of a tripartite matrix on `A × (B × C)`. -/
@[expose] noncomputable def partialTraceC {A B C : Type*} [Fintype C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix (A × B) (A × B) ℂ :=
  partialTraceRight
    (Matrix.reindex (Equiv.prodAssoc A B C).symm (Equiv.prodAssoc A B C).symm ρ)

/-- The `B`-marginal of a tripartite matrix on `A × (B × C)`. -/
noncomputable def marginalB {A B C : Type*} [Fintype A] [Fintype C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix B B ℂ :=
  partialTraceRight (partialTraceA ρ)

/-- Entry formula for `liftAB`. -/
@[simp] theorem liftAB_apply {A B C : Type*} [DecidableEq C]
    (X : Matrix (A × B) (A × B) ℂ) (a a' : A) (b b' : B) (c c' : C) :
    liftAB X (a, b, c) (a', b', c') = X (a, b) (a', b') * (if c = c' then 1 else 0) := by
  simp [liftAB, kroneckerMap_apply, Matrix.one_apply]

/-- Entry formula for `liftBC`. -/
@[simp] theorem liftBC_apply {A B C : Type*} [DecidableEq A]
    (Y : Matrix (B × C) (B × C) ℂ) (a a' : A) (b b' : B) (c c' : C) :
    liftBC Y (a, b, c) (a', b', c') = (if a = a' then 1 else 0) * Y (b, c) (b', c') := by
  simp [liftBC, kroneckerMap_apply, Matrix.one_apply]

/-- Entry formula for `liftB`. -/
@[simp] theorem liftB_apply {A B C : Type*} [DecidableEq A] [DecidableEq C]
    (Z : Matrix B B ℂ) (a a' : A) (b b' : B) (c c' : C) :
    liftB Z (a, b, c) (a', b', c') =
      (if a = a' then 1 else 0) * (Z b b' * (if c = c' then 1 else 0)) := by
  simp [liftB, kroneckerMap_apply, Matrix.one_apply]

/-- `partialTraceA` equals `Cslib.Quantum.partialTraceLeft`. -/
theorem partialTraceA_eq {A B C : Type*} [Fintype A]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) :
    partialTraceA ρ = partialTraceLeft ρ := rfl

/-- Entry formula for `partialTraceA`. -/
theorem partialTraceA_apply {A B C : Type*} [Fintype A]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (bc bc' : B × C) :
    partialTraceA ρ bc bc' = ∑ a : A, ρ (a, bc) (a, bc') := by
  simp [partialTraceA, partialTraceLeft_apply]

/-- `partialTraceC` equals `partialTraceRight` composed with reindexing by `Equiv.prodAssoc`. -/
theorem partialTraceC_eq {A B C : Type*} [Fintype C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) :
    partialTraceC ρ =
      partialTraceRight
        (Matrix.reindex (Equiv.prodAssoc A B C).symm (Equiv.prodAssoc A B C).symm ρ) := rfl

/-- Entry formula for `partialTraceC`. -/
theorem partialTraceC_apply {A B C : Type*} [Fintype C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (ab ab' : A × B) :
    partialTraceC ρ ab ab' = ∑ c : C, ρ (ab.1, ab.2, c) (ab'.1, ab'.2, c) := by
  simp [partialTraceC, partialTraceRight_apply]

/-- `marginalB` equals `partialTraceRight (partialTraceA ρ)`. -/
theorem marginalB_eq {A B C : Type*} [Fintype A] [Fintype C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) :
    marginalB ρ = partialTraceRight (partialTraceA ρ) := by
  unfold marginalB
  rfl

/-- `marginalB` agrees whether tracing out `A` first or `C` first. -/
theorem marginalB_eq_partialTraceLeft_partialTraceC {A B C : Type*} [Fintype A] [Fintype C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) :
    marginalB ρ = partialTraceLeft (partialTraceC ρ) := by
  ext b b'
  simp only [marginalB, partialTraceA, partialTraceRight_apply, partialTraceLeft_apply,
    partialTraceC_apply]
  exact Finset.sum_comm

/-- `liftAB` preserves multiplication. -/
theorem liftAB_mul {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]
    (X Y : Matrix (A × B) (A × B) ℂ) :
    liftAB (C := C) (X * Y) = liftAB X * liftAB Y := by
  rw [liftAB, liftAB, liftAB]
  have hmul : (X * Y) ⊗ₖ (1 : Matrix C C ℂ) =
      (X ⊗ₖ (1 : Matrix C C ℂ)) * (Y ⊗ₖ (1 : Matrix C C ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  rw [hmul]
  simpa only [Matrix.reindex_apply] using
    (Matrix.submatrix_mul_equiv (X ⊗ₖ (1 : Matrix C C ℂ)) (Y ⊗ₖ (1 : Matrix C C ℂ))
      (Equiv.prodAssoc A B C).symm (Equiv.prodAssoc A B C).symm
      (Equiv.prodAssoc A B C).symm).symm

/-- `liftBC` preserves multiplication. -/
theorem liftBC_mul {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]
    (X Y : Matrix (B × C) (B × C) ℂ) :
    liftBC (A := A) (X * Y) = liftBC X * liftBC Y := by
  simp only [liftBC, ← mul_kronecker_mul, Matrix.mul_one]

/-- `liftB` preserves multiplication. -/
theorem liftB_mul {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq C] (X Y : Matrix B B ℂ) :
    liftB (A := A) (C := C) (X * Y) = liftB X * liftB Y := by
  simp only [liftB, ← mul_kronecker_mul, Matrix.mul_one]

/-- `liftAB` preserves conjugate transpose. -/
@[simp] theorem liftAB_conjTranspose {A B C : Type*} [DecidableEq C]
    (X : Matrix (A × B) (A × B) ℂ) : (liftAB (C := C) X)ᴴ = liftAB Xᴴ := by
  simp [liftAB, conjTranspose_kronecker, conjTranspose_one]

/-- `liftBC` preserves conjugate transpose. -/
@[simp] theorem liftBC_conjTranspose {A B C : Type*} [DecidableEq A]
    (Y : Matrix (B × C) (B × C) ℂ) : (liftBC (A := A) Y)ᴴ = liftBC Yᴴ := by
  simp [liftBC, conjTranspose_kronecker, conjTranspose_one]

/-- `liftB` preserves conjugate transpose. -/
@[simp] theorem liftB_conjTranspose {A B C : Type*} [DecidableEq A] [DecidableEq C]
    (Z : Matrix B B ℂ) : (liftB (A := A) (C := C) Z)ᴴ = liftB Zᴴ := by
  simp [liftB, conjTranspose_kronecker, conjTranspose_one]

/-- `liftAB` preserves subtraction. -/
theorem liftAB_sub {A B C : Type*} [DecidableEq C] (X Y : Matrix (A × B) (A × B) ℂ) :
    liftAB (C := C) (X - Y) = liftAB X - liftAB Y := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  by_cases hc : c = c' <;> simp [hc]

/-- `liftBC` preserves subtraction. -/
theorem liftBC_sub {A B C : Type*} [DecidableEq A] (X Y : Matrix (B × C) (B × C) ℂ) :
    liftBC (A := A) (X - Y) = liftBC X - liftBC Y := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  by_cases ha : a = a' <;> simp [ha]

/-- `liftB` preserves subtraction. -/
theorem liftB_sub {A B C : Type*} [DecidableEq A] [DecidableEq C] (X Y : Matrix B B ℂ) :
    liftB (A := A) (C := C) (X - Y) = liftB X - liftB Y := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  by_cases ha : a = a' <;> by_cases hc : c = c' <;> simp [ha, hc]

/-- `liftB Z` coincides with `liftBC (Z ⊗ₖ 1)`. -/
theorem liftB_eq_liftBC {A B C : Type*} [DecidableEq A] [DecidableEq C] (Z : Matrix B B ℂ) :
    liftB (A := A) (C := C) Z = liftBC (Z ⊗ₖ (1 : Matrix C C ℂ)) := by
  unfold liftB liftBC
  rfl

/-- `liftB Z` coincides with `liftAB (1 ⊗ₖ Z)`. -/
theorem liftB_eq_liftAB {A B C : Type*} [DecidableEq A] [DecidableEq C] (Z : Matrix B B ℂ) :
    liftB (A := A) (C := C) Z = liftAB ((1 : Matrix A A ℂ) ⊗ₖ Z) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp [kroneckerMap_apply, Matrix.one_apply]

/-- `liftB 1 = 1`. -/
@[simp] theorem liftB_one {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] :
    liftB (A := A) (B := B) (C := C) 1 = 1 := by
  simp [liftB]

/-- `partialTraceA` preserves density matrices. -/
theorem isDensityMatrix_partialTraceA {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : Matrix (A × B × C) (A × B × C) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (partialTraceA ρ) :=
  hρ.partialTraceLeft

/-- `partialTraceC` preserves density matrices. -/
theorem isDensityMatrix_partialTraceC {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : Matrix (A × B × C) (A × B × C) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (partialTraceC ρ) := by
  let e := (Equiv.prodAssoc A B C).symm
  have hre : IsDensityMatrix (Matrix.reindex e e ρ) := by
    refine ⟨hρ.posSemidef.submatrix _, ?_⟩
    have htr : (Matrix.reindex e e ρ).trace = ρ.trace := by
      simpa only [Matrix.trace, diag_apply, reindex_apply, submatrix_apply] using
        e.symm.sum_comp fun i => ρ i i
    rw [htr, hρ.trace_eq_one]
  exact hre.partialTraceRight

/-- `marginalB` preserves density matrices. -/
theorem isDensityMatrix_marginalB {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : Matrix (A × B × C) (A × B × C) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (marginalB ρ) :=
  (isDensityMatrix_partialTraceA hρ).partialTraceRight

/-- Tracing out `A` pulls out a left factor lifted from `B × C`. -/
theorem partialTraceA_liftBC_mul {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] (Y : Matrix (B × C) (B × C) ℂ)
    (M : Matrix (A × B × C) (A × B × C) ℂ) :
    partialTraceA (liftBC Y * M) = Y * partialTraceA M := by
  ext ⟨b₀, c₀⟩ ⟨b₁, c₁⟩
  simp only [partialTraceA, partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    liftBC_apply, ite_mul, one_mul, zero_mul]
  calc ∑ a : A, ∑ a₁ : A, ∑ b : B, ∑ c : C,
          (if a = a₁ then Y (b₀, c₀) (b, c) * M (a₁, b, c) (a, b₁, c₁) else 0)
      = ∑ a : A, ∑ b : B, ∑ c : C, Y (b₀, c₀) (b, c) * M (a, b, c) (a, b₁, c₁) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro a₁ _ ha₁
          exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by
            simp [Ne.symm ha₁]
        · simp
    _ = ∑ b : B, ∑ c : C, Y (b₀, c₀) (b, c) * ∑ a : A, M (a, b, c) (a, b₁, c₁) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]

/-- Tracing out `A` pulls out a right factor lifted from `B × C`. -/
theorem partialTraceA_mul_liftBC {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] (M : Matrix (A × B × C) (A × B × C) ℂ)
    (Y : Matrix (B × C) (B × C) ℂ) :
    partialTraceA (M * liftBC Y) = partialTraceA M * Y := by
  ext ⟨b₀, c₀⟩ ⟨b₁, c₁⟩
  simp only [partialTraceA, partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    liftBC_apply, ite_mul, one_mul, zero_mul]
  calc ∑ a : A, ∑ a₁ : A, ∑ b : B, ∑ c : C,
          M (a, b₀, c₀) (a₁, b, c) * (if a₁ = a then Y (b, c) (b₁, c₁) else 0)
      = ∑ a : A, ∑ b : B, ∑ c : C, M (a, b₀, c₀) (a, b, c) * Y (b, c) (b₁, c₁) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro a₁ _ ha₁
          exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by simp [ha₁]
        · simp
    _ = ∑ b : B, ∑ c : C, (∑ a : A, M (a, b₀, c₀) (a, b, c)) * Y (b, c) (b₁, c₁) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul]

/-- Tracing out `A` of `liftAB X` gives `partialTraceLeft X ⊗ₖ 1_C`. -/
theorem partialTraceA_liftAB {A B C : Type*} [Fintype A] [DecidableEq C]
    (X : Matrix (A × B) (A × B) ℂ) :
    partialTraceA (liftAB (C := C) X) = partialTraceLeft X ⊗ₖ (1 : Matrix C C ℂ) := by
  ext ⟨b, c⟩ ⟨b', c'⟩
  simp only [partialTraceA, partialTraceLeft_apply, liftAB_apply, kroneckerMap_apply,
    Matrix.one_apply, Finset.sum_mul]

/-- Tracing out `C` pulls out a left factor lifted from `A × B`. -/
theorem partialTraceC_liftAB_mul {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq C] (X : Matrix (A × B) (A × B) ℂ)
    (M : Matrix (A × B × C) (A × B × C) ℂ) :
    partialTraceC (liftAB X * M) = X * partialTraceC M := by
  unfold partialTraceC liftAB
  have hmul :
      Matrix.reindex (Equiv.prodAssoc A B C).symm (Equiv.prodAssoc A B C).symm
        (Matrix.reindex (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C)
          (X ⊗ₖ (1 : Matrix C C ℂ)) * M) =
      (X ⊗ₖ (1 : Matrix C C ℂ)) *
        Matrix.reindex (Equiv.prodAssoc A B C).symm (Equiv.prodAssoc A B C).symm M := by
    rw [Matrix.reindex_apply, ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc A B C) _,
      Matrix.reindex_apply, Matrix.submatrix_submatrix]
    simp [Matrix.reindex_apply]
  rw [hmul, partialTraceRight_kronecker_one_mul]

/-- Tracing out `C` pulls out a right factor lifted from `A × B`. -/
theorem partialTraceC_mul_liftAB {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq C] (M : Matrix (A × B × C) (A × B × C) ℂ)
    (X : Matrix (A × B) (A × B) ℂ) :
    partialTraceC (M * liftAB X) = partialTraceC M * X := by
  unfold partialTraceC liftAB
  have hmul :
      Matrix.reindex (Equiv.prodAssoc A B C).symm (Equiv.prodAssoc A B C).symm
        (M * Matrix.reindex (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C)
          (X ⊗ₖ (1 : Matrix C C ℂ))) =
      Matrix.reindex (Equiv.prodAssoc A B C).symm (Equiv.prodAssoc A B C).symm M *
        (X ⊗ₖ (1 : Matrix C C ℂ)) := by
    rw [Matrix.reindex_apply, ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc A B C) _,
      Matrix.reindex_apply, Matrix.submatrix_submatrix]
    simp [Matrix.reindex_apply]
  rw [hmul, partialTraceRight_mul_kronecker_one]

/-- Tracing out `C` of `liftBC Y` gives `1_A ⊗ₖ partialTraceRight Y`. -/
theorem partialTraceC_liftBC {A B C : Type*} [Fintype C] [DecidableEq A]
    (Y : Matrix (B × C) (B × C) ℂ) :
    partialTraceC (liftBC (A := A) Y) = (1 : Matrix A A ℂ) ⊗ₖ partialTraceRight Y := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [partialTraceC_apply, liftBC_apply, kroneckerMap_apply, Matrix.one_apply,
    partialTraceRight_apply, Finset.mul_sum]

/-- Trace pairing of `liftBC Y` with `liftAB X`: reduces to `Tr_B(Tr_C(Y) * Tr_A(X))`. -/
theorem trace_liftBC_mul_liftAB {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq C]
    (Y : Matrix (B × C) (B × C) ℂ) (X : Matrix (A × B) (A × B) ℂ) :
    (liftBC Y * liftAB X).trace = (partialTraceRight Y * partialTraceLeft X).trace := by
  rw [← trace_partialTraceLeft (liftBC Y * liftAB X)]
  change (partialTraceA (liftBC Y * liftAB X)).trace = _
  rw [partialTraceA_liftBC_mul, partialTraceA_liftAB, trace_mul_comm, trace_kronecker_one_mul,
    trace_mul_comm]

/-- The tripartite Petz recovery map `N_{B → BC}(X) = ρ_{BC}^{1/2} (ρ_B^{-1/2} X ρ_B^{-1/2} ⊗ I_C)
ρ_{BC}^{1/2}` associated to `ρ_{BC}` and `ρ_B`. -/
noncomputable def tripartitePetzMap {B C : Type*} [Fintype B] [Fintype C]
    [DecidableEq B] [DecidableEq C] (ρBC : Matrix (B × C) (B × C) ℂ) (ρB : Matrix B B ℂ)
    (X : Matrix B B ℂ) : Matrix (B × C) (B × C) ℂ :=
  CFC.sqrt ρBC * ((matrixInvSqrt ρB * X * matrixInvSqrt ρB) ⊗ₖ (1 : Matrix C C ℂ)) * CFC.sqrt ρBC

/-- The tripartite Petz recovery state
`ρ_{BC}^{1/2} ρ_B^{-1/2} (ρ_{AB} ⊗ I_C) ρ_B^{-1/2} ρ_{BC}^{1/2}`
acting on `A × (B × C)`. -/
noncomputable def petzTripartiteState {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρAB : Matrix (A × B) (A × B) ℂ) (ρBC : Matrix (B × C) (B × C) ℂ) (ρB : Matrix B B ℂ) :
    Matrix (A × B × C) (A × B × C) ℂ :=
  liftBC (CFC.sqrt ρBC) * liftB (matrixInvSqrt ρB) * liftAB ρAB *
    liftB (matrixInvSqrt ρB) * liftBC (CFC.sqrt ρBC)

/-- The factor `X = ρ_{BC}^{1/2} ρ_B^{-1/2} ρ_{AB}^{1/2}` whose Gram product `X Xᴴ` is the
tripartite Petz recovery state `petzTripartiteState ρAB ρBC ρB`. -/
noncomputable def petzTripartiteFactor {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρAB : Matrix (A × B) (A × B) ℂ) (ρBC : Matrix (B × C) (B × C) ℂ) (ρB : Matrix B B ℂ) :
    Matrix (A × B × C) (A × B × C) ℂ :=
  liftBC (CFC.sqrt ρBC) * liftB (matrixInvSqrt ρB) * liftAB (CFC.sqrt ρAB)

/-- Factorization `petzTripartiteFactor * (petzTripartiteFactor)ᴴ = petzTripartiteState`. -/
theorem petzTripartiteFactor_mul_conjTranspose {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {ρAB : Matrix (A × B) (A × B) ℂ} {ρBC : Matrix (B × C) (B × C) ℂ} {ρB : Matrix B B ℂ}
    (hAB : ρAB.PosSemidef) :
    petzTripartiteFactor ρAB ρBC ρB * (petzTripartiteFactor ρAB ρBC ρB)ᴴ =
      petzTripartiteState ρAB ρBC ρB := by
  have hABs : (CFC.sqrt ρAB)ᴴ = CFC.sqrt ρAB :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρAB)).isHermitian.eq
  have hBCs : (CFC.sqrt ρBC)ᴴ = CFC.sqrt ρBC :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρBC)).isHermitian.eq
  have hBi : (matrixInvSqrt ρB)ᴴ = matrixInvSqrt ρB := (isHermitian_matrixInvSqrt ρB).eq
  unfold petzTripartiteFactor petzTripartiteState
  simp only [conjTranspose_mul, liftAB_conjTranspose, liftB_conjTranspose, liftBC_conjTranspose,
    hABs, hBCs, hBi, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (liftAB (CFC.sqrt ρAB)) (liftAB (CFC.sqrt ρAB)),
    ← liftAB_mul, CFC.sqrt_mul_sqrt_self ρAB hAB.nonneg]

/-- The right Petz recovery state of a tripartite state `ρ` on `A × (B × C)`:
`ρ_{BC}^{1/2} ρ_B^{-1/2} (ρ_{AB} ⊗ I_C) ρ_B^{-1/2} ρ_{BC}^{1/2}`. -/
noncomputable def petzRecoveryState {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix (A × B × C) (A × B × C) ℂ :=
  petzTripartiteState (partialTraceC ρ) (partialTraceA ρ) (marginalB ρ)

/-- The symmetric left Petz recovery state of a tripartite state `ρ` on `A × (B × C)`:
`ρ_{AB}^{1/2} ρ_B^{-1/2} (I_A ⊗ ρ_{BC}) ρ_B^{-1/2} ρ_{AB}^{1/2}`. -/
@[expose] noncomputable def petzRecoveryStateLeft {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix (A × B × C) (A × B × C) ℂ :=
  liftAB (CFC.sqrt (partialTraceC ρ)) * liftB (matrixInvSqrt (marginalB ρ)) *
    liftBC (partialTraceA ρ) * liftB (matrixInvSqrt (marginalB ρ)) *
    liftAB (CFC.sqrt (partialTraceC ρ))

/-- A tripartite quantum state `ρ` on `A × (B × C)` is a **quantum Markov chain** if it is a
density matrix equal to its Petz recovery state (Equation (1) / Section 2.6 of
`arXiv:2209.02240`). -/
structure IsQuantumMarkovChain {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Prop where
  /-- `ρ` is a density matrix on `A × (B × C)`. -/
  isDensity : IsDensityMatrix ρ
  /-- `ρ` is reconstructed from its bipartite marginals via the Petz map. -/
  eq_petzRecovery : ρ = petzRecoveryState ρ

/-- General Petz recovery map `Φ̂_σ(X) = σ^{1/2} Φ*(Φ(σ)^{-1/2} X Φ(σ)^{-1/2}) σ^{1/2}`
for a quantum channel `Φ : M_ι(ℂ) → M_κ(ℂ)` and reference state `σ`. -/
noncomputable def generalPetzMap {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq ι] [DecidableEq κ] (Φ : QuantumChannel ι κ α) (σ : Matrix ι ι ℂ)
    (X : Matrix κ κ ℂ) : Matrix ι ι ℂ :=
  CFC.sqrt σ * Φ.adjoint (matrixInvSqrt (Φ.apply σ) * X * matrixInvSqrt (Φ.apply σ)) * CFC.sqrt σ

/-- Bipartite extension `(Φ̂_σ ⊗ id_γ)(Y)` of the general Petz recovery map. -/
noncomputable def generalPetzMapTensorId {ι κ α γ : Type*} [Fintype ι] [Fintype κ] [Fintype α]
    [Fintype γ] [DecidableEq ι] [DecidableEq κ] [DecidableEq γ]
    (Φ : QuantumChannel ι κ α) (σ : Matrix ι ι ℂ) (Y : Matrix (κ × γ) (κ × γ) ℂ) :
    Matrix (ι × γ) (ι × γ) ℂ :=
  (CFC.sqrt σ ⊗ₖ (1 : Matrix γ γ ℂ)) *
    (Φ.tensorId γ).adjoint
      ((matrixInvSqrt (Φ.apply σ) ⊗ₖ (1 : Matrix γ γ ℂ)) * Y *
        (matrixInvSqrt (Φ.apply σ) ⊗ₖ (1 : Matrix γ γ ℂ))) *
    (CFC.sqrt σ ⊗ₖ (1 : Matrix γ γ ℂ))

/-- Formula for `tripartitePetzMap`. -/
theorem tripartitePetzMap_eq {B C : Type*} [Fintype B] [Fintype C]
    [DecidableEq B] [DecidableEq C] (ρBC : Matrix (B × C) (B × C) ℂ) (ρB : Matrix B B ℂ)
    (X : Matrix B B ℂ) :
    tripartitePetzMap ρBC ρB X =
      CFC.sqrt ρBC * ((matrixInvSqrt ρB * X * matrixInvSqrt ρB) ⊗ₖ (1 : Matrix C C ℂ)) *
        CFC.sqrt ρBC := by
  unfold tripartitePetzMap
  rfl

/-- Formula for `petzTripartiteState`. -/
theorem petzTripartiteState_eq {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρAB : Matrix (A × B) (A × B) ℂ) (ρBC : Matrix (B × C) (B × C) ℂ) (ρB : Matrix B B ℂ) :
    petzTripartiteState ρAB ρBC ρB =
      liftBC (CFC.sqrt ρBC) * liftB (matrixInvSqrt ρB) * liftAB ρAB *
        liftB (matrixInvSqrt ρB) * liftBC (CFC.sqrt ρBC) := by
  unfold petzTripartiteState
  rfl

/-- Formula for `petzTripartiteFactor`. -/
theorem petzTripartiteFactor_eq {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρAB : Matrix (A × B) (A × B) ℂ) (ρBC : Matrix (B × C) (B × C) ℂ) (ρB : Matrix B B ℂ) :
    petzTripartiteFactor ρAB ρBC ρB =
      liftBC (CFC.sqrt ρBC) * liftB (matrixInvSqrt ρB) * liftAB (CFC.sqrt ρAB) := by
  unfold petzTripartiteFactor
  rfl

/-- Formula for `petzRecoveryState`. -/
theorem petzRecoveryState_eq {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) :
    petzRecoveryState ρ =
      petzTripartiteState (partialTraceC ρ) (partialTraceA ρ) (marginalB ρ) := by
  unfold petzRecoveryState
  rfl

/-- Formula for `petzRecoveryStateLeft`. -/
theorem petzRecoveryStateLeft_eq {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) :
    petzRecoveryStateLeft ρ =
      liftAB (CFC.sqrt (partialTraceC ρ)) * liftB (matrixInvSqrt (marginalB ρ)) *
        liftBC (partialTraceA ρ) * liftB (matrixInvSqrt (marginalB ρ)) *
        liftAB (CFC.sqrt (partialTraceC ρ)) := rfl

/-- Formula for `generalPetzMap`. -/
theorem generalPetzMap_eq {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq ι] [DecidableEq κ] (Φ : QuantumChannel ι κ α) (σ : Matrix ι ι ℂ)
    (X : Matrix κ κ ℂ) :
    generalPetzMap Φ σ X =
      CFC.sqrt σ * Φ.adjoint (matrixInvSqrt (Φ.apply σ) * X * matrixInvSqrt (Φ.apply σ)) *
        CFC.sqrt σ := by
  unfold generalPetzMap
  rfl

/-- Formula for `generalPetzMapTensorId`. -/
theorem generalPetzMapTensorId_eq {ι κ α γ : Type*} [Fintype ι] [Fintype κ] [Fintype α]
    [Fintype γ] [DecidableEq ι] [DecidableEq κ] [DecidableEq γ]
    (Φ : QuantumChannel ι κ α) (σ : Matrix ι ι ℂ) (Y : Matrix (κ × γ) (κ × γ) ℂ) :
    generalPetzMapTensorId Φ σ Y =
      (CFC.sqrt σ ⊗ₖ (1 : Matrix γ γ ℂ)) *
        (Φ.tensorId γ).adjoint
          ((matrixInvSqrt (Φ.apply σ) ⊗ₖ (1 : Matrix γ γ ℂ)) * Y *
            (matrixInvSqrt (Φ.apply σ) ⊗ₖ (1 : Matrix γ γ ℂ))) *
        (CFC.sqrt σ ⊗ₖ (1 : Matrix γ γ ℂ)) := by
  unfold generalPetzMapTensorId
  rfl

end Tripartite

/-! ### Multipartite quantum Markov chains -/

section Multipartite

/-- Type of indices on the first `k + 1` subsystems `0, …, k` of an `(m + 2)`-partite system. -/
abbrev PrefixIdx {m : ℕ} (ι : Fin (m + 2) → Type*) (k : Fin (m + 2)) : Type _ :=
  (j : Fin (k.1 + 1)) → ι ⟨j.1, Nat.lt_of_lt_of_le j.2 k.2⟩

/-- Splitting equivalence `PrefixIdx ι (k + 1) ≃ PrefixIdx ι k × ι (k + 1)`. -/
@[expose] def prefixSplitEquiv {m : ℕ} (ι : Fin (m + 2) → Type*) (k : Fin (m + 1)) :
    PrefixIdx ι k.succ ≃ PrefixIdx ι k.castSucc × ι k.succ where
  toFun f := (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩, f ⟨k.1 + 1, Nat.lt_succ_self _⟩)
  invFun p j :=
    if h : j.1 < k.1 + 1 then p.1 ⟨j.1, h⟩
    else cast (by
      have hj2 : j.1 < k.1 + 2 := by simp [Fin.val_succ]
      have hjeq : j.1 = k.1 + 1 := by omega
      congr 1
      apply Fin.ext
      simpa [Fin.val_succ] using hjeq.symm) p.2
  left_inv f := by
    funext j
    by_cases h : j.1 < k.1 + 1
    · simp [h]
    · have hj2 : j.1 < k.1 + 2 := by simp [Fin.val_succ]
      have hj : j.1 = k.1 + 1 := by omega
      simp only [h, ↓reduceDIte]
      have hjeq : j = ⟨k.1 + 1, Nat.lt_succ_self _⟩ := Fin.ext hj
      subst hjeq
      rfl
  right_inv p := by
    ext j
    · have hj : j.1 < k.1 + 1 := by simpa [Fin.val_castSucc] using j.2
      simp [hj]
    · simp

/-- Splitting equivalence for `k ≥ 1`: `PrefixIdx ι k.succ ≃ PrefixIdx ι k.pred × ι k × ι k.succ`,
grouping subsystems `0..(k-1)` as `A`, subsystem `k` as `B`, and subsystem `k+1` as `C`. -/
@[expose] def prefixTripleEquiv {m : ℕ} (ι : Fin (m + 2) → Type*) (k : Fin m) :
    PrefixIdx ι k.succ.succ ≃
      PrefixIdx ι k.castSucc.castSucc × ι k.castSucc.succ × ι k.succ.succ :=
  (prefixSplitEquiv ι k.succ).trans
    ((Equiv.prodCongr (prefixSplitEquiv ι k.castSucc) (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))

/-- Marginal of an `(m + 2)`-partite matrix on the adjacent pair `(i, i + 1)`. -/
@[expose] noncomputable def multipartitePairMarginal {m : ℕ} {ι : Fin (m + 2) → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (ρ : Matrix ((j : Fin (m + 2)) → ι j) ((j : Fin (m + 2)) → ι j) ℂ) (i : Fin (m + 1)) :
    Matrix (ι i.castSucc × ι i.succ) (ι i.castSucc × ι i.succ) ℂ :=
  Matrix.of fun p q =>
    ∑ f : (j : Fin (m + 2)) → ι j,
      if f i.castSucc = p.1 ∧ f i.succ = p.2 then
        ρ f (Function.update (Function.update f i.castSucc q.1) i.succ q.2)
      else 0

/-- Single-site marginal `ρ_i` of an `(m + 2)`-partite matrix on subsystem `i`. -/
@[expose] noncomputable def multipartiteSiteMarginal {m : ℕ} {ι : Fin (m + 2) → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (ρ : Matrix ((j : Fin (m + 2)) → ι j) ((j : Fin (m + 2)) → ι j) ℂ) (i : Fin (m + 2)) :
    Matrix (ι i) (ι i) ℂ :=
  Matrix.of fun a b =>
    ∑ f : (j : Fin (m + 2)) → ι j,
      if f i = a then ρ f (Function.update f i b) else 0

/-- Equivalence identifying `PrefixIdx ι 0` with `ι 0`. -/
@[expose] def prefixZeroEquiv {m : ℕ} (ι : Fin (m + 2) → Type*) :
    PrefixIdx ι ⟨0, Nat.zero_lt_succ _⟩ ≃ ι ⟨0, Nat.zero_lt_succ _⟩ where
  toFun f := f ⟨0, Nat.zero_lt_one⟩
  invFun x j := cast (by
    congr 1
    apply Fin.ext
    simp) x
  left_inv f := by
    funext j
    have hj : j.1 = 0 := Nat.lt_one_iff.mp j.2
    have hjeq : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext hj
    subst hjeq
    rfl
  right_inv _ := rfl

/-- Recursive Petz-chain reconstruction `N_k ∘ ⋯ ∘ N_1 (ρ_{0,1})` on the first `k + 2` subsystems
from adjacent bipartite marginals `ρPairs i` and single-site marginals `ρSites i`. -/
@[expose] noncomputable def multipartitePetzStep {m : ℕ} {ι : Fin (m + 2) → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (ρPairs : (i : Fin (m + 1)) → Matrix (ι i.castSucc × ι i.succ) (ι i.castSucc × ι i.succ) ℂ)
    (ρSites : (i : Fin (m + 2)) → Matrix (ι i) (ι i) ℂ) :
    (k : Fin (m + 1)) → Matrix (PrefixIdx ι k.succ) (PrefixIdx ι k.succ) ℂ
  | ⟨0, _⟩ =>
    let e0 : PrefixIdx ι ⟨1, by omega⟩ ≃ ι ⟨0, Nat.zero_lt_succ _⟩ × ι ⟨1, by omega⟩ :=
      (prefixSplitEquiv ι ⟨0, Nat.zero_lt_succ _⟩).trans
        (Equiv.prodCongr (prefixZeroEquiv ι) (Equiv.refl _))
    Matrix.reindex e0.symm e0.symm (ρPairs ⟨0, Nat.zero_lt_succ _⟩)
  | ⟨k + 1, hk⟩ =>
    let prev := multipartitePetzStep ρPairs ρSites ⟨k, Nat.lt_of_succ_lt hk⟩
    let kFin : Fin m := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    let prevAB :
        Matrix (PrefixIdx ι kFin.castSucc.castSucc × ι kFin.castSucc.succ)
          (PrefixIdx ι kFin.castSucc.castSucc × ι kFin.castSucc.succ) ℂ :=
      Matrix.reindex (prefixSplitEquiv ι kFin.castSucc) (prefixSplitEquiv ι kFin.castSucc) prev
    let recTriple :=
      petzTripartiteState prevAB (ρPairs kFin.succ) (ρSites kFin.castSucc.succ)
    Matrix.reindex (prefixTripleEquiv ι kFin).symm (prefixTripleEquiv ι kFin).symm recTriple

/-- Full `(m + 2)`-partite Petz reconstruction `N_{m} ∘ ⋯ ∘ N_1 (ρ_{0,1})` on
`(j : Fin (m + 2)) → ι j`. -/
@[expose] noncomputable def multipartitePetzReconstruction {m : ℕ} {ι : Fin (m + 2) → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (ρPairs : (i : Fin (m + 1)) → Matrix (ι i.castSucc × ι i.succ) (ι i.castSucc × ι i.succ) ℂ)
    (ρSites : (i : Fin (m + 2)) → Matrix (ι i) (ι i) ℂ) :
    Matrix ((j : Fin (m + 2)) → ι j) ((j : Fin (m + 2)) → ι j) ℂ :=
  let eTop : PrefixIdx ι ⟨m + 1, Nat.lt_succ_self _⟩ ≃ ((j : Fin (m + 2)) → ι j) :=
    { toFun := fun f j => f j
      invFun := fun f j => f j
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  Matrix.reindex eTop eTop (multipartitePetzStep ρPairs ρSites ⟨m, Nat.lt_succ_self _⟩)

/-- An `(m + 2)`-partite quantum state `ρ` is a **multipartite quantum Markov chain** if it is a
density matrix equal to the iterated Petz reconstruction from its adjacent bipartite marginals
(Section 4.2, Equation (3) of `arXiv:2209.02240`). -/
structure IsMultipartiteQMC {m : ℕ} {ι : Fin (m + 2) → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (ρ : Matrix ((j : Fin (m + 2)) → ι j) ((j : Fin (m + 2)) → ι j) ℂ) : Prop where
  /-- `ρ` is a density matrix on the `(m + 2)`-partite system. -/
  isDensity : IsDensityMatrix ρ
  /-- `ρ` equals its iterated Petz reconstruction from adjacent marginals. -/
  eq_petzChain :
    ρ = multipartitePetzReconstruction
      (multipartitePairMarginal ρ) (multipartiteSiteMarginal ρ)

/-- Entry formula for `multipartitePairMarginal`. -/
theorem multipartitePairMarginal_apply {m : ℕ} {ι : Fin (m + 2) → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (ρ : Matrix ((j : Fin (m + 2)) → ι j) ((j : Fin (m + 2)) → ι j) ℂ)
    (i : Fin (m + 1)) (p q : ι i.castSucc × ι i.succ) :
    multipartitePairMarginal ρ i p q =
      ∑ f : (j : Fin (m + 2)) → ι j,
        if f i.castSucc = p.1 ∧ f i.succ = p.2 then
          ρ f (Function.update (Function.update f i.castSucc q.1) i.succ q.2)
        else 0 := by
  simp only [multipartitePairMarginal, of_apply]

/-- Entry formula for `multipartiteSiteMarginal`. -/
theorem multipartiteSiteMarginal_apply {m : ℕ} {ι : Fin (m + 2) → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (ρ : Matrix ((j : Fin (m + 2)) → ι j) ((j : Fin (m + 2)) → ι j) ℂ)
    (i : Fin (m + 2)) (a b : ι i) :
    multipartiteSiteMarginal ρ i a b =
      ∑ f : (j : Fin (m + 2)) → ι j,
        if f i = a then ρ f (Function.update f i b) else 0 := by
  simp only [multipartiteSiteMarginal, of_apply]

/-- Base case (`k = 0`) of `multipartitePetzStep`. -/
theorem multipartitePetzStep_zero {m : ℕ} {ι : Fin (m + 2) → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (ρPairs : (i : Fin (m + 1)) → Matrix (ι i.castSucc × ι i.succ) (ι i.castSucc × ι i.succ) ℂ)
    (ρSites : (i : Fin (m + 2)) → Matrix (ι i) (ι i) ℂ) (hk : 0 < m + 1) :
    multipartitePetzStep ρPairs ρSites ⟨0, hk⟩ =
      let e0 : PrefixIdx ι ⟨1, by omega⟩ ≃ ι ⟨0, Nat.zero_lt_succ _⟩ × ι ⟨1, by omega⟩ :=
        (prefixSplitEquiv ι ⟨0, Nat.zero_lt_succ _⟩).trans
          (Equiv.prodCongr (prefixZeroEquiv ι) (Equiv.refl _))
      Matrix.reindex e0.symm e0.symm (ρPairs ⟨0, Nat.zero_lt_succ _⟩) := by
  rw [multipartitePetzStep]

/-- Inductive step (`k + 1`) of `multipartitePetzStep`. -/
theorem multipartitePetzStep_succ {m : ℕ} {ι : Fin (m + 2) → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (ρPairs : (i : Fin (m + 1)) → Matrix (ι i.castSucc × ι i.succ) (ι i.castSucc × ι i.succ) ℂ)
    (ρSites : (i : Fin (m + 2)) → Matrix (ι i) (ι i) ℂ)
    {k : ℕ} (hk : k + 1 < m + 1) :
    multipartitePetzStep ρPairs ρSites ⟨k + 1, hk⟩ =
      let prev := multipartitePetzStep ρPairs ρSites ⟨k, Nat.lt_of_succ_lt hk⟩
      let kFin : Fin m := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      let prevAB :
          Matrix (PrefixIdx ι kFin.castSucc.castSucc × ι kFin.castSucc.succ)
            (PrefixIdx ι kFin.castSucc.castSucc × ι kFin.castSucc.succ) ℂ :=
        Matrix.reindex (prefixSplitEquiv ι kFin.castSucc) (prefixSplitEquiv ι kFin.castSucc) prev
      let recTriple :=
        petzTripartiteState prevAB (ρPairs kFin.succ) (ρSites kFin.castSucc.succ)
      Matrix.reindex (prefixTripleEquiv ι kFin).symm (prefixTripleEquiv ι kFin).symm recTriple := by
  rw [multipartitePetzStep]

/-- Expansion of `multipartitePetzReconstruction` via the top-level reindex of
`multipartitePetzStep`. -/
theorem multipartitePetzReconstruction_eq {m : ℕ} {ι : Fin (m + 2) → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (ρPairs : (i : Fin (m + 1)) → Matrix (ι i.castSucc × ι i.succ) (ι i.castSucc × ι i.succ) ℂ)
    (ρSites : (i : Fin (m + 2)) → Matrix (ι i) (ι i) ℂ) :
    multipartitePetzReconstruction ρPairs ρSites =
      let eTop : PrefixIdx ι ⟨m + 1, Nat.lt_succ_self _⟩ ≃ ((j : Fin (m + 2)) → ι j) :=
        { toFun := fun f j => f j
          invFun := fun f j => f j
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      Matrix.reindex eTop eTop (multipartitePetzStep ρPairs ρSites ⟨m, Nat.lt_succ_self _⟩) := rfl

end Multipartite

/-! ### Tensor powers of quantum states and operational testing/tomography protocols -/

section Protocols

/-- The `n`-fold tensor power `ρ^{⊗ n}` of a matrix `ρ : Matrix ι ι ℂ`, indexed by
`Fin n → ι`. -/
noncomputable def tensorPowerState {ι : Type*} (n : ℕ) (ρ : Matrix ι ι ℂ) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun f g => ∏ k : Fin n, ρ (f k) (g k)

/-- Entry formula for `tensorPowerState`. -/
@[simp] theorem tensorPowerState_apply {ι : Type*} (n : ℕ) (ρ : Matrix ι ι ℂ)
    (f g : Fin n → ι) : tensorPowerState n ρ f g = ∏ k : Fin n, ρ (f k) (g k) := by
  unfold tensorPowerState
  rfl

/-- Tensor power respects matrix multiplication. -/
theorem tensorPowerState_mul {ι : Type*} [Fintype ι] (n : ℕ) (ρ σ : Matrix ι ι ℂ) :
    tensorPowerState n ρ * tensorPowerState n σ = tensorPowerState n (ρ * σ) := by
  ext f g
  simp only [Matrix.mul_apply, tensorPowerState_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.prod_mul_distrib]

/-- Tensor power respects conjugate transpose. -/
@[simp] theorem tensorPowerState_conjTranspose {ι : Type*} (n : ℕ) (ρ : Matrix ι ι ℂ) :
    (tensorPowerState n ρ)ᴴ = tensorPowerState n ρᴴ := by
  ext f g
  simp [conjTranspose_apply]

/-- Trace of a tensor power is the `n`-th power of the trace. -/
@[simp] theorem trace_tensorPowerState {ι : Type*} [Fintype ι] (n : ℕ) (ρ : Matrix ι ι ℂ) :
    (tensorPowerState n ρ).trace = ρ.trace ^ n := by
  simp only [Matrix.trace, diag_apply, tensorPowerState_apply]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : ι) => ρ x x), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- The `n`-fold tensor power of a positive semidefinite matrix is positive semidefinite. -/
theorem posSemidef_tensorPowerState {ι : Type*} [Finite ι] (n : ℕ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) : (tensorPowerState n ρ).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  have hfac : tensorPowerState n ρ =
      (tensorPowerState n (CFC.sqrt ρ))ᴴ * tensorPowerState n (CFC.sqrt ρ) := by
    have hH : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
    rw [tensorPowerState_conjTranspose, hH, tensorPowerState_mul,
      CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
  rw [hfac]
  exact posSemidef_conjTranspose_mul_self _

/-- The `n`-fold tensor power of a density matrix is a density matrix. -/
theorem isDensityMatrix_tensorPowerState {ι : Type*} [Fintype ι] (n : ℕ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (tensorPowerState n ρ) :=
  ⟨posSemidef_tensorPowerState n hρ.posSemidef, by
    rw [trace_tensorPowerState, hρ.trace_eq_one, one_pow]⟩

/-- The maximally mixed state `I / d` on `ι`. -/
noncomputable def maximallyMixed (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℂ :=
  ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)

/-- The maximally mixed state is a density matrix whenever `ι` is nonempty. -/
theorem isDensityMatrix_maximallyMixed (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsDensityMatrix (maximallyMixed ι) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : (maximallyMixed ι).PosSemidef := by
    have heq : maximallyMixed ι = ((Fintype.card ι : ℝ)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) := by
      ext i j
      simp [maximallyMixed, Complex.real_smul]
    rw [heq]
    exact (Matrix.PosSemidef.one (n := ι) (R := ℂ)).smul (inv_nonneg.mpr hcard.le)
  refine ⟨hpos, ?_⟩
  unfold maximallyMixed
  rw [trace_smul, trace_one, smul_eq_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- A finite-outcome quantum tomography protocol on `n` copies of a state on `ι` consists of a
POVM `M` on `Fin n → ι` together with a density-matrix estimate `estimate a` for each outcome. -/
structure TomographyProtocol (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) where
  /-- Outcome index type. -/
  Outcome : Type
  /-- Finiteness of outcomes. -/
  fintypeOutcome : Fintype Outcome
  /-- Collective measurement on `n` copies. -/
  povm : @POVM Outcome (Fin n → ι) fintypeOutcome _ _
  /-- Density-matrix estimate assigned to each outcome. -/
  estimate : Outcome → Matrix ι ι ℂ
  /-- Every output estimate is a valid density matrix. -/
  estimate_isDensity : ∀ a, IsDensityMatrix (estimate a)

/-- Probability that a tomography protocol `P` outputs an estimate satisfying predicate `Q` when
measuring `ρ^{⊗ n}`. -/
@[expose] noncomputable def TomographyProtocol.successProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ}
    (P : TomographyProtocol ι n) (ρ : Matrix ι ι ℂ) (Q : Matrix ι ι ℂ → Prop) : ℝ := by
  classical
  let _ := P.fintypeOutcome
  exact ∑ a : P.Outcome, if Q (P.estimate a) then P.povm.densityProb (tensorPowerState n ρ) a else 0

/-- A quantum state certification protocol on `n` copies is a two-outcome (`Bool`) POVM on
`Fin n → ι`, where `true` means "accept" (`ρ = σ`) and `false` means "reject" (`ρ` far from `σ`). -/
abbrev CertificationProtocol (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :=
  POVM Bool (Fin n → ι)

/-- Acceptance probability `Pr[accept | ρ^{⊗ n}]` of a certification protocol. -/
@[expose] noncomputable def acceptProb {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (M : CertificationProtocol ι n) (ρ : Matrix ι ι ℂ) : ℝ :=
  M.densityProb (tensorPowerState n ρ) true

/-- A two-state `ℓ₂` closeness tester on `n` copies of `ρ` and `n` copies of `σ` is a two-outcome
POVM on `(Fin n → ι) × (Fin n → ι)`. -/
abbrev ClosenessProtocol (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :=
  POVM Bool ((Fin n → ι) × (Fin n → ι))

/-- Acceptance probability of a two-state closeness tester on `ρ^{⊗ n} ⊗ σ^{⊗ n}`. -/
@[expose] noncomputable def closenessAcceptProb {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (M : ClosenessProtocol ι n) (ρ σ : Matrix ι ι ℂ) : ℝ :=
  M.densityProb (tensorPowerState n ρ ⊗ₖ tensorPowerState n σ) true

/-- Expansion of `TomographyProtocol.successProb` as a sum of POVM probabilities over outcomes
satisfying `Q`. -/
theorem TomographyProtocol.successProb_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (P : TomographyProtocol ι n) (ρ : Matrix ι ι ℂ) (Q : Matrix ι ι ℂ → Prop) [DecidablePred Q] :
    P.successProb ρ Q =
      let _ := P.fintypeOutcome
      ∑ a : P.Outcome,
        if Q (P.estimate a) then P.povm.densityProb (tensorPowerState n ρ) a else 0 := by
  classical
  unfold TomographyProtocol.successProb
  let _ := P.fintypeOutcome
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> rfl

/-- Characterization of `acceptProb` as the `true`-outcome POVM probability on `ρ^{⊗ n}`. -/
theorem acceptProb_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (M : CertificationProtocol ι n) (ρ : Matrix ι ι ℂ) :
    acceptProb M ρ = M.densityProb (tensorPowerState n ρ) true := rfl

/-- Characterization of `closenessAcceptProb` as the `true`-outcome POVM probability on
`ρ^{⊗ n} ⊗ σ^{⊗ n}`. -/
theorem closenessAcceptProb_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (M : ClosenessProtocol ι n) (ρ σ : Matrix ι ι ℂ) :
    closenessAcceptProb M ρ σ =
      M.densityProb (tensorPowerState n ρ ⊗ₖ tensorPowerState n σ) true := rfl

end Protocols

end Papers.arxiv_2209_02240
