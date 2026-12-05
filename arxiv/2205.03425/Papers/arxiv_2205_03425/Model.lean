module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Zhang, Giuseppe Mussardo, "Hidden
   Bethe states in a partially integrable model", arXiv:2205.03425 (v1),
   https://arxiv.org/abs/2205.03425v1, DOI: https://doi.org/10.1103/PhysRevB.106.134420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Multi-Component Partially Integrable Spin Chain: Hamiltonian and Global Symmetries

Formalization of the one-dimensional $N$-component periodic quantum spin chain of length $L$
with nearest-neighbor transposition and diagonal anisotropy interactions, together with its
Hermitian structure, global $\mathfrak{S}_N$ color-permutation symmetry, global $U(N)$/$SU(N)$
invariance at $\Delta = 0$, explicit breaking of $SU(N)$ symmetry when $\Delta \neq 0$, and
lattice translation invariance under standard Lean axioms.

## Main declarations

- **Hilbert space and computational basis**: `SpinChainSpace`, `basisKet`, `basisKet_def`,
  `basisKet_apply`, `orthonormal_basisKet`, `inner_basisKet`, `basisKet_repr`,
  `normSq_eq_sum_normSq`.
- **Local operators and Hamiltonian**: `swapOp`, `swapOp_apply`, `swapOp_basisKet`,
  `swapOp_self`, `swapOp_involutive`, `swapOp_isSymmetric`, `norm_swapOp`, `transpositionOp`,
  `transpositionOp_def`, `anisotropyOp`, `anisotropyOp_apply`, `anisotropyOp_basisKet`,
  `anisotropyOp_isSymmetric`, `anisotropyOp_idempotent`, `hamiltonian`, `hamiltonian_def`,
  `hamiltonian_apply`, `hamiltonian_isSymmetric`.
- **Global symmetries and symmetry breaking**: `colorPermOp`, `colorPermOp_basisKet`,
  `colorPermOp_mul`, `hamiltonian_comm_colorPermOp`, `unitaryTensorOp`, `unitaryTensorOp_one`,
  `unitaryTensorOp_mul`, `inner_unitaryTensorOp`, `hamiltonian_zero_conj_unitaryTensorOp`,
  `hamiltonian_zero_comm_unitaryTensorOp`, `exists_specialUnitary_not_comm_hamiltonian`,
  `translationOp`, `translationOp_basisKet`, `translationOp_pow_apply`,
  `translationOp_pow_eq_one`, `hamiltonian_comm_translationOp`.

## Source correspondence

- Source: `AFMXXZPRB2nd.tex` (`arXiv:2205.03425v1`).
- Section II (`\label{sec:hamsym}`, lines 96–122):
  - Periodic $N$-component spin-chain Hamiltonian `\eqref{eq:ham}`: `SpinChainSpace`,
    `basisKet`, `swapOp`, `transpositionOp`, `anisotropyOp`, `hamiltonian`.
  - Global $\mathfrak{S}_N$ invariance, $U(N)$/$SU(N)$ invariance at $\Delta = 0$, explicit
    breaking of $SU(N)$ symmetry by $C_{i,i+1}$ for $\Delta \neq 0$, and periodic lattice
    translation symmetry: `colorPermOp`, `hamiltonian_comm_colorPermOp`, `unitaryTensorOp`,
    `hamiltonian_zero_comm_unitaryTensorOp`, `exists_specialUnitary_not_comm_hamiltonian`,
    `translationOp`, `translationOp_pow_eq_one`, `hamiltonian_comm_translationOp`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_03425

open scoped Matrix

/-! ### 1. Hilbert space and computational basis -/

/-- The Hilbert space $(\mathbb{C}^N)^{\otimes L}$ of an $N$-component spin chain of length $L$,
modeled on the canonical `Mathlib` $\ell^2$ space `EuclideanSpace ℂ (Fin L → Fin N)`. -/
abbrev SpinChainSpace (L N : ℕ) := EuclideanSpace ℂ (Fin L → Fin N)

/-- Computational basis vector $|c\rangle$ corresponding to a spin configuration
$c : \mathrm{Fin}\, L \to \mathrm{Fin}\, N$. -/
noncomputable def basisKet {L N : ℕ} (c : Fin L → Fin N) : SpinChainSpace L N :=
  EuclideanSpace.single c 1

/-- Unfolded characterization of `basisKet` via `EuclideanSpace.single`. -/
theorem basisKet_def {L N : ℕ} (c : Fin L → Fin N) :
    basisKet c = EuclideanSpace.single c 1 := by
  rfl

@[simp]
theorem basisKet_apply {L N : ℕ} (c c' : Fin L → Fin N) :
    basisKet c c' = if c' = c then 1 else 0 := by
  simp [basisKet]

/-- The computational basis kets form an orthonormal family in `SpinChainSpace L N`. -/
theorem orthonormal_basisKet (L N : ℕ) :
    Orthonormal ℂ (basisKet (L := L) (N := N)) :=
  EuclideanSpace.orthonormal_single

@[simp]
theorem inner_basisKet_left {L N : ℕ} (c : Fin L → Fin N) (ψ : SpinChainSpace L N) :
    inner ℂ (basisKet c) ψ = ψ c := by
  simpa [basisKet] using EuclideanSpace.inner_single_left c (1 : ℂ) ψ

@[simp]
theorem inner_basisKet_right {L N : ℕ} (ψ : SpinChainSpace L N) (c : Fin L → Fin N) :
    inner ℂ ψ (basisKet c) = star (ψ c) := by
  simpa [basisKet] using EuclideanSpace.inner_single_right c (1 : ℂ) ψ

/-- Orthonormality inner-product relation $\langle c | c' \rangle = \delta_{c, c'}$. -/
theorem inner_basisKet {L N : ℕ} (c c' : Fin L → Fin N) :
    inner ℂ (basisKet c) (basisKet c') = if c = c' then (1 : ℂ) else 0 := by
  simp [eq_comm]

/-- Expansion of any state vector in the computational basis. -/
theorem basisKet_repr {L N : ℕ} (ψ : SpinChainSpace L N) :
    ψ = ∑ c : Fin L → Fin N, ψ c • basisKet c := by
  simpa [basisKet] using ((EuclideanSpace.basisFun (Fin L → Fin N) ℂ).sum_repr ψ).symm

/-- Parseval identity expressing $\|\psi\|^2$ as the sum of squared coordinate norms. -/
theorem normSq_eq_sum_normSq {L N : ℕ} (ψ : SpinChainSpace L N) :
    ‖ψ‖ ^ 2 = ∑ c : Fin L → Fin N, ‖ψ c‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq ψ

/-- Coordinate evaluation of a finite sum of spin-chain state vectors. -/
theorem spinChain_sum_apply {L N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → SpinChainSpace L N) (c : Fin L → Fin N) :
    (∑ i ∈ s, f i) c = ∑ i ∈ s, f i c :=
  map_sum (EuclideanSpace.projₗ c) f s

/-! ### 2. Local operators and Hamiltonian -/

private def permConfigEquiv {L N : ℕ} (σ : Equiv.Perm (Fin L)) :
    (Fin L → Fin N) ≃ (Fin L → Fin N) where
  toFun c := c ∘ σ
  invFun c := c ∘ σ.symm
  left_inv c := by ext i; simp
  right_inv c := by ext i; simp

private lemma comp_swap_swap {α β : Type*} [DecidableEq α] (f : α → β) (i j : α) :
    (f ∘ Equiv.swap i j) ∘ Equiv.swap i j = f := by
  ext k
  simp

/-- For $L \ge 2$, every lattice site $i \in \mathrm{Fin}\, L$ is distinct from $i + 1$. -/
theorem fin_ne_add_one_of_two_le {L : ℕ} [NeZero L] (hL : 2 ≤ L) (i : Fin L) :
    i ≠ i + 1 := by
  intro h
  have h01 : (0 : Fin L) = 1 := by
    calc (0 : Fin L) = i - i := (sub_self i).symm
      _ = (i + 1) - i := by nth_rw 1 [h]
      _ = 1 := add_sub_cancel_left i 1
  have hval : (0 : ℕ) = 1 % L := congrArg Fin.val h01
  rw [Nat.mod_eq_of_lt (by omega)] at hval
  omega

/-- Site-transposition operator $P_{i,j}$ exchanging spins at lattice sites $i$ and $j$. -/
def swapOp (L N : ℕ) (i j : Fin L) : SpinChainSpace L N →ₗ[ℂ] SpinChainSpace L N where
  toFun ψ := (WithLp.equiv 2 ((Fin L → Fin N) → ℂ)).symm
    fun c ↦ ψ (c ∘ Equiv.swap i j)
  map_add' ψ φ := by ext c; simp
  map_smul' a ψ := by ext c; simp

@[simp]
theorem swapOp_apply {L N : ℕ} (i j : Fin L) (ψ : SpinChainSpace L N)
    (c : Fin L → Fin N) :
    swapOp L N i j ψ c = ψ (c ∘ Equiv.swap i j) := by
  rfl

@[simp]
theorem swapOp_basisKet {L N : ℕ} (i j : Fin L) (c : Fin L → Fin N) :
    swapOp L N i j (basisKet c) = basisKet (c ∘ Equiv.swap i j) := by
  ext c'
  simp only [swapOp_apply, basisKet_apply]
  congr 1
  exact propext ⟨fun h ↦ by rw [← h, comp_swap_swap], fun h ↦ by rw [h, comp_swap_swap]⟩

@[simp]
theorem swapOp_self (L N : ℕ) (i : Fin L) : swapOp L N i i = 1 := by
  ext ψ c
  simp

@[simp]
theorem swapOp_swapOp (L N : ℕ) (i j : Fin L) (ψ : SpinChainSpace L N) :
    swapOp L N i j (swapOp L N i j ψ) = ψ := by
  ext c
  simp [comp_swap_swap]

/-- Each site-transposition operator `swapOp L N i j` is an involution. -/
theorem swapOp_involutive (L N : ℕ) (i j : Fin L) :
    Function.Involutive (swapOp L N i j) :=
  swapOp_swapOp L N i j

/-- Each site-transposition operator `swapOp L N i j` is symmetric (Hermitian). -/
theorem swapOp_isSymmetric (L N : ℕ) (i j : Fin L) :
    (swapOp L N i j).IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, swapOp_apply]
  refine Fintype.sum_equiv (permConfigEquiv (Equiv.swap i j)) _ _ fun c ↦ ?_
  simp [permConfigEquiv, comp_swap_swap]

/-- Site-transposition operators are norm-preserving. -/
theorem norm_swapOp {L N : ℕ} (i j : Fin L) (ψ : SpinChainSpace L N) :
    ‖swapOp L N i j ψ‖ = ‖ψ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  exact Fintype.sum_equiv (permConfigEquiv (Equiv.swap i j)) _ _ fun c ↦ rfl

/-- Nearest-neighbor periodic transposition operator $P_{i,i+1}$ on bond $(i, i+1)$. -/
def transpositionOp (L N : ℕ) [NeZero L] (i : Fin L) :
    SpinChainSpace L N →ₗ[ℂ] SpinChainSpace L N :=
  swapOp L N i (i + 1)

/-- Expressing `transpositionOp` in terms of `swapOp`. -/
theorem transpositionOp_def (L N : ℕ) [NeZero L] (i : Fin L) :
    transpositionOp L N i = swapOp L N i (i + 1) := by
  rfl

@[simp]
theorem transpositionOp_apply {L N : ℕ} [NeZero L] (i : Fin L)
    (ψ : SpinChainSpace L N) (c : Fin L → Fin N) :
    transpositionOp L N i ψ c = ψ (c ∘ Equiv.swap i (i + 1)) := by
  rfl

@[simp]
theorem transpositionOp_basisKet {L N : ℕ} [NeZero L] (i : Fin L)
    (c : Fin L → Fin N) :
    transpositionOp L N i (basisKet c) = basisKet (c ∘ Equiv.swap i (i + 1)) :=
  swapOp_basisKet i (i + 1) c

/-- Each nearest-neighbor transposition operator is symmetric. -/
theorem transpositionOp_isSymmetric (L N : ℕ) [NeZero L] (i : Fin L) :
    (transpositionOp L N i).IsSymmetric :=
  swapOp_isSymmetric L N i (i + 1)

/-- Nearest-neighbor diagonal anisotropy projector $C_{i,i+1}$ projecting onto
configurations with $c_i = c_{i+1}$. -/
def anisotropyOp (L N : ℕ) [NeZero L] (i : Fin L) :
    SpinChainSpace L N →ₗ[ℂ] SpinChainSpace L N where
  toFun ψ := (WithLp.equiv 2 ((Fin L → Fin N) → ℂ)).symm
    fun c ↦ if c i = c (i + 1) then ψ c else 0
  map_add' ψ φ := by
    ext c
    change (if c i = c (i + 1) then (ψ + φ) c else 0) =
      (if c i = c (i + 1) then ψ c else 0) + (if c i = c (i + 1) then φ c else 0)
    split_ifs <;> simp
  map_smul' a ψ := by
    ext c
    change (if c i = c (i + 1) then (a • ψ) c else 0) =
      a • (if c i = c (i + 1) then ψ c else 0)
    split_ifs <;> simp

@[simp]
theorem anisotropyOp_apply {L N : ℕ} [NeZero L] (i : Fin L)
    (ψ : SpinChainSpace L N) (c : Fin L → Fin N) :
    anisotropyOp L N i ψ c = if c i = c (i + 1) then ψ c else 0 := by
  rfl

@[simp]
theorem anisotropyOp_basisKet {L N : ℕ} [NeZero L] (i : Fin L)
    (c : Fin L → Fin N) :
    anisotropyOp L N i (basisKet c) =
      if c i = c (i + 1) then basisKet c else 0 := by
  ext c'
  rw [anisotropyOp_apply]
  by_cases hc : c' = c
  · subst hc
    split_ifs <;> simp
  · split_ifs <;> simp [basisKet_apply, hc]

/-- Each diagonal anisotropy operator `anisotropyOp L N i` is symmetric. -/
theorem anisotropyOp_isSymmetric (L N : ℕ) [NeZero L] (i : Fin L) :
    (anisotropyOp L N i).IsSymmetric := by
  intro ψ φ
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [anisotropyOp_apply, anisotropyOp_apply]
  split_ifs <;> simp

@[simp]
theorem anisotropyOp_anisotropyOp (L N : ℕ) [NeZero L] (i : Fin L)
    (ψ : SpinChainSpace L N) :
    anisotropyOp L N i (anisotropyOp L N i ψ) = anisotropyOp L N i ψ := by
  ext c
  rw [anisotropyOp_apply, anisotropyOp_apply]
  split_ifs <;> rfl

/-- Each diagonal anisotropy operator `anisotropyOp L N i` is idempotent. -/
theorem anisotropyOp_idempotent (L N : ℕ) [NeZero L] (i : Fin L) :
    anisotropyOp L N i * anisotropyOp L N i = anisotropyOp L N i := by
  ext ψ c
  simp [mul_apply_eq_comp]

/-- The periodic $N$-component spin-chain Hamiltonian
$H(\Delta) = \sum_{i=1}^L (P_{i,i+1} + 2\Delta C_{i,i+1})$. -/
def hamiltonian (L N : ℕ) [NeZero L] (Δ : ℝ) :
    SpinChainSpace L N →ₗ[ℂ] SpinChainSpace L N :=
  ∑ i : Fin L, (transpositionOp L N i + (2 * (Δ : ℂ)) • anisotropyOp L N i)

/-- Defining sum formula for `hamiltonian`. -/
theorem hamiltonian_def (L N : ℕ) [NeZero L] (Δ : ℝ) :
    hamiltonian L N Δ =
      ∑ i : Fin L, (transpositionOp L N i + (2 * (Δ : ℂ)) • anisotropyOp L N i) := by
  rfl

/-- Evaluation of `hamiltonian` on a state vector. -/
theorem hamiltonian_apply {L N : ℕ} [NeZero L] (Δ : ℝ) (ψ : SpinChainSpace L N) :
    hamiltonian L N Δ ψ =
      ∑ i : Fin L, (transpositionOp L N i ψ + (2 * (Δ : ℂ)) • anisotropyOp L N i ψ) := by
  simp [hamiltonian]

/-- The Hamiltonian `hamiltonian L N Δ` is symmetric (Hermitian) for every
$\Delta \in \mathbb{R}$. -/
theorem hamiltonian_isSymmetric (L N : ℕ) [NeZero L] (Δ : ℝ) :
    (hamiltonian L N Δ).IsSymmetric := by
  refine LinearMap.isSymmetric_sum Finset.univ fun i _ ↦ ?_
  refine (transpositionOp_isSymmetric L N i).add ?_
  have hreal : starRingEnd ℂ (2 * (Δ : ℂ)) = 2 * (Δ : ℂ) := by
    rw [map_mul, map_ofNat, Complex.conj_ofReal]
  exact LinearMap.IsSymmetric.smul hreal (anisotropyOp_isSymmetric L N i)

/-! ### 3. Global color-permutation, unitary, and translation symmetries -/

/-- Global color-permutation operator $U_\pi$ sending $|c\rangle \mapsto |\pi \circ c\rangle$
for $\pi \in \mathfrak{S}_N$. -/
def colorPermOp (L N : ℕ) (π : Equiv.Perm (Fin N)) :
    SpinChainSpace L N →ₗ[ℂ] SpinChainSpace L N where
  toFun ψ := (WithLp.equiv 2 ((Fin L → Fin N) → ℂ)).symm
    fun c ↦ ψ (π.symm ∘ c)
  map_add' ψ φ := by ext c; simp
  map_smul' a ψ := by ext c; simp

@[simp]
theorem colorPermOp_apply {L N : ℕ} (π : Equiv.Perm (Fin N))
    (ψ : SpinChainSpace L N) (c : Fin L → Fin N) :
    colorPermOp L N π ψ c = ψ (π.symm ∘ c) := by
  rfl

@[simp]
theorem colorPermOp_basisKet (L N : ℕ) (π : Equiv.Perm (Fin N))
    (c : Fin L → Fin N) :
    colorPermOp L N π (basisKet c) = basisKet (π ∘ c) := by
  ext c'
  simp only [colorPermOp_apply, basisKet_apply]
  congr 1
  exact propext ⟨fun h ↦ by rw [← h]; ext i; simp, fun h ↦ by rw [h]; ext i; simp⟩

@[simp]
theorem colorPermOp_mul (L N : ℕ) (π ρ : Equiv.Perm (Fin N)) :
    colorPermOp L N (π * ρ) = colorPermOp L N π * colorPermOp L N ρ := by
  ext ψ c
  rw [mul_apply_eq_comp, colorPermOp_apply, colorPermOp_apply, colorPermOp_apply]
  refine congrArg ψ (funext fun i ↦ ?_)
  simp [Equiv.Perm.mul_def]

/-- The Hamiltonian commutes with every global color permutation $\pi \in \mathfrak{S}_N$. -/
theorem hamiltonian_comm_colorPermOp (L N : ℕ) [NeZero L] (Δ : ℝ)
    (π : Equiv.Perm (Fin N)) :
    hamiltonian L N Δ * colorPermOp L N π = colorPermOp L N π * hamiltonian L N Δ := by
  ext ψ c
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hamiltonian_apply, hamiltonian_apply,
    spinChain_sum_apply, colorPermOp_apply, spinChain_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, colorPermOp_apply, transpositionOp_apply,
    anisotropyOp_apply]
  have hcomp : (π.symm ∘ c) ∘ Equiv.swap i (i + 1) =
      π.symm ∘ (c ∘ Equiv.swap i (i + 1)) := rfl
  rw [hcomp]
  by_cases hc : c i = c (i + 1)
  · simp [hc]
  · simp [hc]

/-- Tensor-power operator $U^{\otimes L}$ associated to an $N \times N$ complex matrix $U$. -/
def unitaryTensorOp (L N : ℕ) (U : Matrix (Fin N) (Fin N) ℂ) :
    SpinChainSpace L N →ₗ[ℂ] SpinChainSpace L N where
  toFun ψ := (WithLp.equiv 2 ((Fin L → Fin N) → ℂ)).symm
    fun c' ↦ ∑ c : Fin L → Fin N, (∏ i : Fin L, U (c' i) (c i)) * ψ c
  map_add' ψ φ := by
    ext c'
    change (∑ c : Fin L → Fin N, (∏ i : Fin L, U (c' i) (c i)) * (ψ + φ) c) =
      (∑ c : Fin L → Fin N, (∏ i : Fin L, U (c' i) (c i)) * ψ c) +
        (∑ c : Fin L → Fin N, (∏ i : Fin L, U (c' i) (c i)) * φ c)
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a ψ := by
    ext c'
    change (∑ c : Fin L → Fin N, (∏ i : Fin L, U (c' i) (c i)) * (a • ψ) c) =
      a * (∑ c : Fin L → Fin N, (∏ i : Fin L, U (c' i) (c i)) * ψ c)
    simp [Finset.mul_sum, mul_left_comm]

@[simp]
theorem unitaryTensorOp_apply {L N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (ψ : SpinChainSpace L N) (c' : Fin L → Fin N) :
    unitaryTensorOp L N U ψ c' =
      ∑ c : Fin L → Fin N, (∏ i : Fin L, U (c' i) (c i)) * ψ c := by
  rfl

@[simp]
theorem unitaryTensorOp_basisKet (L N : ℕ) (U : Matrix (Fin N) (Fin N) ℂ)
    (c : Fin L → Fin N) :
    unitaryTensorOp L N U (basisKet c) =
      ∑ c' : Fin L → Fin N, (∏ i : Fin L, U (c' i) (c i)) • basisKet c' := by
  ext c'
  simp [basisKet_apply]

@[simp]
theorem unitaryTensorOp_one (L N : ℕ) :
    unitaryTensorOp L N 1 = 1 := by
  ext ψ c'
  rw [unitaryTensorOp_apply]
  change (∑ c : Fin L → Fin N,
      (∏ i : Fin L, (1 : Matrix (Fin N) (Fin N) ℂ) (c' i) (c i)) * ψ c) = ψ c'
  rw [Finset.sum_eq_single c']
  · simp
  · intro c _ hne
    have hex : ∃ i : Fin L, c' i ≠ c i := by
      by_contra! hall
      exact hne (funext hall).symm
    obtain ⟨i₀, hi₀⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ c'))

/-- Tensor-power operators respect matrix multiplication. -/
theorem unitaryTensorOp_mul (L N : ℕ) (U V : Matrix (Fin N) (Fin N) ℂ) :
    unitaryTensorOp L N (U * V) = unitaryTensorOp L N U * unitaryTensorOp L N V := by
  ext ψ c''
  simp only [unitaryTensorOp_apply, mul_apply_eq_comp, Matrix.mul_apply]
  have hprod : ∀ c : Fin L → Fin N,
      (∏ i : Fin L, ∑ a : Fin N, U (c'' i) a * V a (c i)) =
        ∑ c' : Fin L → Fin N, ∏ i : Fin L, U (c'' i) (c' i) * V (c' i) (c i) := by
    intro c
    simpa using (Fintype.prod_sum fun i a ↦ U (c'' i) a * V a (c i))
  simp_rw [hprod, Finset.sum_mul, Finset.mul_sum, Finset.prod_mul_distrib, mul_assoc]
  exact Finset.sum_comm

/-- Each unitary tensor-power operator preserves inner products. -/
theorem inner_unitaryTensorOp (L N : ℕ) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (ψ φ : SpinChainSpace L N) :
    inner ℂ (unitaryTensorOp L N U ψ) (unitaryTensorOp L N U φ) = inner ℂ ψ φ := by
  have hstar : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [PiLp.inner_apply]
  simp_rw [unitaryTensorOp_apply, RCLike.inner_apply]
  have hexpand : ∀ c' : Fin L → Fin N,
      (∑ c₂ : Fin L → Fin N, (∏ i : Fin L, U (c' i) (c₂ i)) * φ c₂) *
        starRingEnd ℂ (∑ c₁ : Fin L → Fin N, (∏ i : Fin L, U (c' i) (c₁ i)) * ψ c₁) =
      ∑ c₁ : Fin L → Fin N, ∑ c₂ : Fin L → Fin N,
        ((∏ i : Fin L, U (c' i) (c₂ i)) * φ c₂) *
          (starRingEnd ℂ (∏ i : Fin L, U (c' i) (c₁ i)) * starRingEnd ℂ (ψ c₁)) := by
    intro c'
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
    rw [map_mul]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hswap : ∀ c₁ : Fin L → Fin N,
      (∑ c' : Fin L → Fin N, ∑ c₂ : Fin L → Fin N,
        ((∏ i : Fin L, U (c' i) (c₂ i)) * φ c₂) *
          (starRingEnd ℂ (∏ i : Fin L, U (c' i) (c₁ i)) * starRingEnd ℂ (ψ c₁))) =
      ∑ c₂ : Fin L → Fin N, ∑ c' : Fin L → Fin N,
        ((∏ i : Fin L, U (c' i) (c₂ i)) * φ c₂) *
          (starRingEnd ℂ (∏ i : Fin L, U (c' i) (c₁ i)) * starRingEnd ℂ (ψ c₁)) :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hswap]
  have hinner : ∀ c₁ c₂ : Fin L → Fin N,
      (∑ c' : Fin L → Fin N,
        ((∏ i : Fin L, U (c' i) (c₂ i)) * φ c₂) *
          (starRingEnd ℂ (∏ i : Fin L, U (c' i) (c₁ i)) * starRingEnd ℂ (ψ c₁))) =
        (if c₁ = c₂ then (1 : ℂ) else 0) * (φ c₂ * starRingEnd ℂ (ψ c₁)) := by
    intro c₁ c₂
    have h1 : ∀ c' : Fin L → Fin N,
        ((∏ i : Fin L, U (c' i) (c₂ i)) * φ c₂) *
          (starRingEnd ℂ (∏ i : Fin L, U (c' i) (c₁ i)) * starRingEnd ℂ (ψ c₁)) =
        (∏ i : Fin L, (star U) (c₁ i) (c' i) * U (c' i) (c₂ i)) *
          (φ c₂ * starRingEnd ℂ (ψ c₁)) := by
      intro c'
      have hprod1 : (∏ i : Fin L, (star U) (c₁ i) (c' i)) *
          (∏ i : Fin L, U (c' i) (c₂ i)) =
          ∏ i : Fin L, (star U) (c₁ i) (c' i) * U (c' i) (c₂ i) :=
        Finset.prod_mul_distrib.symm
      rw [← hprod1]
      simp only [map_prod, Matrix.star_apply, starRingEnd_apply]
      ring
    simp_rw [h1, ← Finset.sum_mul]
    congr 1
    have h2 : (∑ c' : Fin L → Fin N,
        ∏ i : Fin L, (star U) (c₁ i) (c' i) * U (c' i) (c₂ i)) =
        ∏ i : Fin L, ∑ a : Fin N, (star U) (c₁ i) a * U a (c₂ i) :=
      (Fintype.prod_sum fun i a ↦ (star U) (c₁ i) a * U a (c₂ i)).symm
    have h3 : (∏ i : Fin L, ∑ a : Fin N, (star U) (c₁ i) a * U a (c₂ i)) =
        ∏ i : Fin L, (star U * U) (c₁ i) (c₂ i) := rfl
    rw [h2, h3, hstar]
    by_cases hc : c₁ = c₂
    · subst hc
      simp
    · have hex : ∃ i : Fin L, c₁ i ≠ c₂ i := by
        by_contra! hall
        exact hc (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      simp only [hc, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
  simp

private lemma unitaryTensorOp_conj_swapOp (L N : ℕ) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : U * star U = 1) (i j : Fin L) :
    unitaryTensorOp L N U * swapOp L N i j * unitaryTensorOp L N (star U) =
      swapOp L N i j := by
  ext ψ c''
  simp only [mul_apply_eq_comp, unitaryTensorOp_apply, swapOp_apply]
  have hreidx : (∑ c' : Fin L → Fin N,
      (∏ k : Fin L, U (c'' k) (c' k)) *
        ∑ c : Fin L → Fin N,
          (∏ k : Fin L, (star U) ((c' ∘ Equiv.swap i j) k) (c k)) * ψ c) =
      ∑ c' : Fin L → Fin N,
        (∏ k : Fin L, U ((c'' ∘ Equiv.swap i j) k) (c' k)) *
          ∑ c : Fin L → Fin N, (∏ k : Fin L, (star U) (c' k) (c k)) * ψ c := by
    refine Fintype.sum_equiv (permConfigEquiv (Equiv.swap i j)) _ _ fun c' ↦ ?_
    have hprod1 : (∏ k : Fin L, U (c'' k) (c' k)) =
        ∏ k : Fin L,
          U ((c'' ∘ Equiv.swap i j) k) ((permConfigEquiv (Equiv.swap i j) c') k) :=
      Fintype.prod_equiv (Equiv.swap i j) _ _ fun k ↦ by simp [permConfigEquiv]
    rw [hprod1]
    rfl
  rw [hreidx]
  have hmul : (∑ c' : Fin L → Fin N,
      (∏ k : Fin L, U ((c'' ∘ Equiv.swap i j) k) (c' k)) *
        ∑ c : Fin L → Fin N, (∏ k : Fin L, (star U) (c' k) (c k)) * ψ c) =
      unitaryTensorOp L N (U * star U) ψ (c'' ∘ Equiv.swap i j) := by
    rw [unitaryTensorOp_mul, mul_apply_eq_comp, unitaryTensorOp_apply]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    rw [unitaryTensorOp_apply]
  rw [hmul, hU, unitaryTensorOp_one]
  rfl

/-- At $\Delta = 0$, the Hamiltonian is invariant under conjugation by $U^{\otimes L}$
for every $U \in U(N)$. -/
theorem hamiltonian_zero_conj_unitaryTensorOp (L N : ℕ) [NeZero L]
    (U : Matrix (Fin N) (Fin N) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    unitaryTensorOp L N U * hamiltonian L N 0 * unitaryTensorOp L N (star U) =
      hamiltonian L N 0 := by
  have hham : hamiltonian L N 0 = ∑ i : Fin L, transpositionOp L N i := by
    simp [hamiltonian]
  rw [hham, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact unitaryTensorOp_conj_swapOp L N U (Matrix.mem_unitaryGroup_iff.mp hU) i (i + 1)

/-- At $\Delta = 0$, the Hamiltonian commutes with global $U(N)$ unitary transformations
$U^{\otimes L}$ for every $U \in U(N)$. -/
theorem hamiltonian_zero_comm_unitaryTensorOp (L N : ℕ) [NeZero L]
    (U : Matrix (Fin N) (Fin N) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    hamiltonian L N 0 * unitaryTensorOp L N U =
      unitaryTensorOp L N U * hamiltonian L N 0 := by
  calc hamiltonian L N 0 * unitaryTensorOp L N U
    _ = (unitaryTensorOp L N U * hamiltonian L N 0 * unitaryTensorOp L N (star U)) *
          unitaryTensorOp L N U := by
        rw [hamiltonian_zero_conj_unitaryTensorOp L N U hU]
    _ = unitaryTensorOp L N U * hamiltonian L N 0 *
          unitaryTensorOp L N (star U * U) := by
        simp only [mul_assoc, unitaryTensorOp_mul]
    _ = unitaryTensorOp L N U * hamiltonian L N 0 := by
        rw [Matrix.mem_unitaryGroup_iff'.mp hU, unitaryTensorOp_one, mul_one]

private noncomputable def rot345Two : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (3 / 5 : ℂ) else (-4 / 5 : ℂ))
    else (if j = 0 then (4 / 5 : ℂ) else (3 / 5 : ℂ))

private lemma rot345Two_conjTranspose_mul_self :
    rot345Twoᴴ * rot345Two = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot345Two, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num

private lemma rot345Two_det : rot345Two.det = 1 := by
  rw [Matrix.det_fin_two]
  simp [rot345Two]
  norm_num

private noncomputable def rot345Matrix (m : ℕ) : Matrix (Fin (2 + m)) (Fin (2 + m)) ℂ :=
  (Matrix.fromBlocks rot345Two 0 0 (1 : Matrix (Fin m) (Fin m) ℂ)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

private lemma rot345Matrix_mem_specialUnitaryGroup (m : ℕ) :
    rot345Matrix m ∈ Matrix.specialUnitaryGroup (Fin (2 + m)) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
  refine ⟨?_, ?_⟩
  · change (rot345Matrix m)ᴴ * rot345Matrix m = 1
    simp only [rot345Matrix, Matrix.conjTranspose_submatrix]
    rw [Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm,
      Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp [rot345Two_conjTranspose_mul_self, Matrix.fromBlocks_one]
  · simp only [rot345Matrix, Matrix.det_submatrix_equiv_self finSumFinEquiv.symm]
    rw [Matrix.det_fromBlocks_zero₂₁, rot345Two_det, Matrix.det_one, mul_one]

/-- Whenever $\Delta \neq 0$, $L \ge 2$, and $N \ge 2$, the diagonal anisotropy breaks global
$SU(N)$ symmetry: there exists $U \in SU(N)$ whose tensor power $U^{\otimes L}$ does not
commute with `hamiltonian L N Δ`. -/
theorem exists_specialUnitary_not_comm_hamiltonian {L N : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hN : 2 ≤ N) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    ∃ U ∈ Matrix.specialUnitaryGroup (Fin N) ℂ,
      hamiltonian L N Δ * unitaryTensorOp L N U ≠
        unitaryTensorOp L N U * hamiltonian L N Δ := by
  obtain ⟨m, rfl⟩ : ∃ m, N = 2 + m := ⟨N - 2, by omega⟩
  refine ⟨rot345Matrix m, rot345Matrix_mem_specialUnitaryGroup m, ?_⟩
  set U := rot345Matrix m
  have hU_unit : U ∈ Matrix.unitaryGroup (Fin (2 + m)) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (rot345Matrix_mem_specialUnitaryGroup m)).1
  intro hcomm
  let u₀ : Fin (2 + m) := finSumFinEquiv (Sum.inl 0)
  let u₁ : Fin (2 + m) := finSumFinEquiv (Sum.inl 1)
  have hu01 : u₀ ≠ u₁ := fun h ↦ by
    have h' := finSumFinEquiv.injective h
    simp at h'
  have hU00 : U u₀ u₀ = (3 / 5 : ℂ) := by
    simp [U, rot345Matrix, u₀, rot345Two]
  have hU10 : U u₁ u₀ = (4 / 5 : ℂ) := by
    simp [U, rot345Matrix, u₀, u₁, rot345Two]
  let c₀ : Fin L → Fin (2 + m) := fun _ ↦ u₀
  let c₁ : Fin L → Fin (2 + m) := fun i ↦ if i = 0 then u₀ else u₁
  have hdecomp : hamiltonian L (2 + m) Δ =
      hamiltonian L (2 + m) 0 +
        (2 * (Δ : ℂ)) • ∑ i : Fin L, anisotropyOp L (2 + m) i := by
    simp [hamiltonian, Finset.smul_sum, Finset.sum_add_distrib]
  have hcomm0 := hamiltonian_zero_comm_unitaryTensorOp L (2 + m) U hU_unit
  have hcommC : ((2 * (Δ : ℂ)) • ∑ i : Fin L, anisotropyOp L (2 + m) i) *
      unitaryTensorOp L (2 + m) U =
      unitaryTensorOp L (2 + m) U *
        ((2 * (Δ : ℂ)) • ∑ i : Fin L, anisotropyOp L (2 + m) i) := by
    have h1 : (hamiltonian L (2 + m) 0 +
        (2 * (Δ : ℂ)) • ∑ i : Fin L, anisotropyOp L (2 + m) i) *
        unitaryTensorOp L (2 + m) U =
        unitaryTensorOp L (2 + m) U * (hamiltonian L (2 + m) 0 +
          (2 * (Δ : ℂ)) • ∑ i : Fin L, anisotropyOp L (2 + m) i) := by
      rwa [← hdecomp]
    rw [add_mul, mul_add, hcomm0] at h1
    exact add_left_cancel h1
  have heval := congrArg
    (fun T : SpinChainSpace L (2 + m) →ₗ[ℂ] SpinChainSpace L (2 + m) ↦
      T (basisKet c₀) c₁) hcommC
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, PiLp.smul_apply,
    smul_eq_mul] at heval
  have hUc0 : ∀ c : Fin L → Fin (2 + m),
      unitaryTensorOp L (2 + m) U (basisKet c₀) c = ∏ i : Fin L, U (c i) u₀ := by
    intro c
    rw [unitaryTensorOp_apply, Finset.sum_eq_single c₀]
    · simp [c₀]
    · intro c' _ hne; simp [basisKet_apply, hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ c₀))
  have hprod_ne : (∏ i : Fin L, U (c₁ i) u₀) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    by_cases hi : i = 0
    · simp only [c₁, hi, ↓reduceIte, hU00]; norm_num
    · simp only [c₁, hi, ↓reduceIte, hU10]; norm_num
  have hrhs : unitaryTensorOp L (2 + m) U
      ((2 * (Δ : ℂ)) • (∑ i : Fin L, anisotropyOp L (2 + m) i) (basisKet c₀)) c₁ =
      (2 * (Δ : ℂ)) * (L : ℂ) * ∏ i : Fin L, U (c₁ i) u₀ := by
    have hsumC0 : (∑ i : Fin L, anisotropyOp L (2 + m) i) (basisKet c₀) =
        (L : ℂ) • basisKet c₀ := by
      rw [LinearMap.sum_apply]
      have hall : ∀ i : Fin L, anisotropyOp L (2 + m) i (basisKet c₀) = basisKet c₀ := by
        intro i; simp [c₀]
      simp [hall, Nat.cast_smul_eq_nsmul]
    rw [hsumC0, map_smul, map_smul, PiLp.smul_apply, PiLp.smul_apply, hUc0 c₁]
    simp [smul_eq_mul, mul_assoc]
  have hlhs : (2 * (Δ : ℂ)) *
      ((∑ i : Fin L, anisotropyOp L (2 + m) i)
        (unitaryTensorOp L (2 + m) U (basisKet c₀)) c₁) =
      (2 * (Δ : ℂ)) *
        ((∑ i : Fin L, if c₁ i = c₁ (i + 1) then (1 : ℂ) else 0) *
          ∏ i : Fin L, U (c₁ i) u₀) := by
    rw [LinearMap.sum_apply, spinChain_sum_apply]
    simp_rw [anisotropyOp_apply, hUc0 c₁]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hlhs, hrhs] at heval
  have h2Δ : (2 * (Δ : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hΔ)
  have hcount_eq : (∑ i : Fin L, if c₁ i = c₁ (i + 1) then (1 : ℂ) else 0) = (L : ℂ) := by
    have hmul_eq : (∑ i : Fin L, if c₁ i = c₁ (i + 1) then (1 : ℂ) else 0) *
        ∏ i : Fin L, U (c₁ i) u₀ = (L : ℂ) * ∏ i : Fin L, U (c₁ i) u₀ := by
      apply mul_left_cancel₀ h2Δ
      linear_combination heval
    exact mul_right_cancel₀ hprod_ne hmul_eq
  have h0_ne : c₁ (0 : Fin L) ≠ c₁ ((0 : Fin L) + 1) := by
    have h01_fin : ((0 : Fin L) + 1) ≠ (0 : Fin L) := (fin_ne_add_one_of_two_le hL 0).symm
    simp only [c₁, ↓reduceIte, h01_fin]
    exact hu01
  have hre := congrArg Complex.re hcount_eq
  simp only [Complex.re_sum, Complex.natCast_re] at hre
  have hlt : (∑ i : Fin L, (if c₁ i = c₁ (i + 1) then (1 : ℂ) else 0).re) < (L : ℝ) := by
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin L)),
        (if c₁ i = c₁ (i + 1) then (1 : ℂ) else 0).re ≤ (1 : ℝ) := by
      intro i _; split_ifs <;> norm_num
    have hstr : (if c₁ (0 : Fin L) = c₁ ((0 : Fin L) + 1) then (1 : ℂ) else 0).re <
        (1 : ℝ) := by
      simp only [h0_ne, ↓reduceIte, Complex.zero_re, zero_lt_one]
    calc ∑ i : Fin L, (if c₁ i = c₁ (i + 1) then (1 : ℂ) else 0).re
      _ < ∑ _ : Fin L, (1 : ℝ) :=
        Finset.sum_lt_sum hle ⟨0, Finset.mem_univ 0, hstr⟩
      _ = (L : ℝ) := by simp
  linarith

/-- Lattice translation operator $T$ shifting configurations cyclically by one site:
$|c\rangle \mapsto |i \mapsto c_{i-1}\rangle$. -/
def translationOp (L N : ℕ) [NeZero L] :
    SpinChainSpace L N →ₗ[ℂ] SpinChainSpace L N where
  toFun ψ := (WithLp.equiv 2 ((Fin L → Fin N) → ℂ)).symm
    fun c ↦ ψ (fun i ↦ c (i + 1))
  map_add' ψ φ := by ext c; simp
  map_smul' a ψ := by ext c; simp

@[simp]
theorem translationOp_apply {L N : ℕ} [NeZero L] (ψ : SpinChainSpace L N)
    (c : Fin L → Fin N) :
    translationOp L N ψ c = ψ (fun i ↦ c (i + 1)) := by
  rfl

@[simp]
theorem translationOp_basisKet (L N : ℕ) [NeZero L] (c : Fin L → Fin N) :
    translationOp L N (basisKet c) = basisKet (fun i ↦ c (i - 1)) := by
  ext c'
  simp only [translationOp_apply, basisKet_apply]
  congr 1
  refine propext ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · have hi := congrFun h (i - 1)
    simpa [sub_add_cancel] using hi
  · have hi := congrFun h (i + 1)
    simpa [add_sub_cancel_right] using hi

/-- Coordinate evaluation of the $k$-th power of `translationOp`. -/
theorem translationOp_pow_apply {L N : ℕ} [NeZero L] (k : ℕ)
    (ψ : SpinChainSpace L N) (c : Fin L → Fin N) :
    (translationOp L N ^ k) ψ c = ψ (fun i ↦ c (i + Fin.ofNat L k)) := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, translationOp_apply, ih]
    refine congrArg ψ (funext fun i ↦ congrArg c ?_)
    simp only [Fin.ofNat_eq_cast]
    apply Fin.ext
    simp [Fin.val_add, Nat.add_assoc]

/-- Periodic boundary condition: translating by $L$ sites is the identity operator ($T^L = 1$). -/
theorem translationOp_pow_eq_one (L N : ℕ) [NeZero L] :
    translationOp L N ^ L = 1 := by
  ext ψ c
  rw [translationOp_pow_apply]
  simp [Fin.ofNat_eq_cast]

/-- The Hamiltonian commutes with the lattice translation operator $T$. -/
theorem hamiltonian_comm_translationOp (L N : ℕ) [NeZero L] (Δ : ℝ) :
    hamiltonian L N Δ * translationOp L N = translationOp L N * hamiltonian L N Δ := by
  ext ψ c
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hamiltonian_apply, hamiltonian_apply,
    spinChain_sum_apply, translationOp_apply, spinChain_sum_apply]
  refine Fintype.sum_equiv (Equiv.subRight (1 : Fin L)) _ _ fun i ↦ ?_
  change (transpositionOp L N i (translationOp L N ψ) +
      (2 * (Δ : ℂ)) • anisotropyOp L N i (translationOp L N ψ)) c =
    (translationOp L N (transpositionOp L N (i - 1) ψ +
      (2 * (Δ : ℂ)) • anisotropyOp L N (i - 1) ψ)) c
  simp only [PiLp.add_apply, PiLp.smul_apply, translationOp_apply, transpositionOp_apply,
    anisotropyOp_apply, sub_add_cancel]
  have hswap : (fun j : Fin L ↦ (c ∘ Equiv.swap i (i + 1)) (j + 1)) =
      (fun k : Fin L ↦ c (k + 1)) ∘ Equiv.swap (i - 1) i := by
    ext j
    simp only [Function.comp_apply]
    congr 1
    rcases eq_or_ne j (i - 1) with rfl | hj1
    · simp
    · rcases eq_or_ne j i with rfl | hj2
      · simp
      · have hj1' : j + 1 ≠ i := fun h ↦ hj1 (eq_sub_of_add_eq h)
        have hj2' : j + 1 ≠ i + 1 := fun h ↦ hj2 (add_right_cancel h)
        rw [Equiv.swap_apply_of_ne_of_ne hj1' hj2', Equiv.swap_apply_of_ne_of_ne hj1 hj2]
  rw [hswap]

end Papers.arxiv_2205_03425

end
