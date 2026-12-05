module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dibyendu Roy, Divij Mishra, Tomaž Prosen,
   "Spectral form factor in a minimal bosonic model of many-body quantum chaos",
   arXiv:2203.05439 (v1), https://arxiv.org/abs/2203.05439, DOI:
   https://doi.org/10.1103/PhysRevE.106.024208. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05439.FockOperators
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finsupp.Basic

/-!
# Kicked Interacting Bosonic Chain, Floquet Evolution, and Doubly Stochastic Markov Matrix

This module formalizes the periodically kicked 1D spinless bosonic chain with periodic boundary
conditions, its static diagonal Hamiltonian $\hat{H}_0$, its nearest-neighbor hopping and pairing
driving Hamiltonian $\hat{H}_1 = \hat{H}_J + \hat{H}_\Delta$, particle-number conservation iff
$\Delta = 0$, the Floquet evolution operator $\hat{U} = \hat{V}\hat{W}$, the spectral form factor
$K(t)$, and the doubly stochastic symmetric Markov transition matrix $\mathcal{M}_{\underline{n},
\underline{n}'} = |\langle \underline{n} | \hat{V} | \underline{n}' \rangle|^2$.

## Main declarations

* `periodicDist`, `longRangeInteraction`, `fockEnergy`: periodic chord distance, long-range
  pair interaction $U_{ij} = U_0 / d(i, j)^\alpha$, and Fock-state phase $\theta_{\underline{n}}$.
* `H₀Op`, `HJOp`, `HDeltaOp`, `H₁Op`: static, hopping, pairing, and full driving Hamiltonians.
* `commute_HJOp_totalNumberOp`, `commute_H₁Op_totalNumberOp_iff`: $U(1)$ particle-number
  conservation holds if and only if $\Delta = 0$ (for $L \ge 3$).
* `restrictToIndex`, `matrixExp_neg_I_unitary`, `floquetOp`, `sffRealization`, `sffRPA`:
  finite-sector Hamiltonian restrictions, unitarity of $\hat{V} = e^{-i\hat{H}_1}$ and
  $\hat{W} = e^{-i\hat{H}_0}$, Floquet propagator $\hat{U} = \hat{V}\hat{W}$, and spectral form
  factor definitions.
* `markovMatrix`, `markovMatrix_mem_doublyStochastic`, `markovMatrix_isSymm`,
  `markovMatrix_hasEigenvalue_one`, `norm_eigenvalue_le_one_of_mem_doublyStochastic`: doubly
  stochastic property, symmetry, top eigenvalue $1$, and spectral radius bound $|\lambda| \le 1$.

## Source correspondence

`ChaosJClat9.tex` (`arXiv:2203.05439v1`, lines 121–168, 183–186):
Eqs. (1)–(7), (10) (compiled lines 123–161, 185).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_05439

open Matrix
open scoped BigOperators Matrix ComplexConjugate

/-! ### Periodic lattice distance, interactions, and Hamiltonians -/

/-- Periodic boundary condition lattice distance
$d(i, j) = \min(|i - j|, |i - j + L|, |i - j - L|)$ on `Fin L`. -/
@[expose] def periodicDist (L : ℕ) (i j : Fin L) : ℕ :=
  min (Int.natAbs ((i : ℤ) - j))
    (min (Int.natAbs ((i : ℤ) - j + L)) (Int.natAbs ((i : ℤ) - j - L)))

theorem periodicDist_def (L : ℕ) (i j : Fin L) :
    periodicDist L i j = min (Int.natAbs ((i : ℤ) - j))
      (min (Int.natAbs ((i : ℤ) - j + L)) (Int.natAbs ((i : ℤ) - j - L))) := rfl

@[simp]
theorem periodicDist_self (L : ℕ) (i : Fin L) : periodicDist L i i = 0 := by
  simp [periodicDist]

theorem periodicDist_comm (L : ℕ) (i j : Fin L) : periodicDist L i j = periodicDist L j i := by
  simp only [periodicDist]
  have h1 : Int.natAbs ((i : ℤ) - j) = Int.natAbs ((j : ℤ) - i) := by
    rw [← Int.natAbs_neg]; congr 1; ring
  have h2 : Int.natAbs ((i : ℤ) - j + L) = Int.natAbs ((j : ℤ) - i - L) := by
    rw [← Int.natAbs_neg]; congr 1; ring
  have h3 : Int.natAbs ((i : ℤ) - j - L) = Int.natAbs ((j : ℤ) - i + L) := by
    rw [← Int.natAbs_neg]; congr 1; ring
  rw [h1, h2, h3, min_comm (Int.natAbs ((j : ℤ) - i - L))]

theorem periodicDist_pos {L : ℕ} {i j : Fin L} (hij : i ≠ j) : 0 < periodicDist L i j := by
  simp only [periodicDist, lt_min_iff, Int.natAbs_pos]
  have hne : (i : ℤ) ≠ (j : ℤ) := by
    intro h
    exact hij (Fin.ext (Int.ofNat.inj h))
  refine ⟨sub_ne_zero.mpr hne, ?_, ?_⟩ <;> omega

/-- Long-range pairwise interaction $U_{ij} = U_0 / d(i, j)^\alpha$ on `Fin L`. -/
@[expose] noncomputable def longRangeInteraction (U₀ α : ℝ) (L : ℕ) (i j : Fin L) : ℝ :=
  U₀ / (periodicDist L i j : ℝ) ^ α

theorem longRangeInteraction_def (U₀ α : ℝ) (L : ℕ) (i j : Fin L) :
    longRangeInteraction U₀ α L i j = U₀ / (periodicDist L i j : ℝ) ^ α := rfl

/-- Fock-state eigenvalue $\theta_{\underline{n}} = \sum_{i=1}^L \epsilon_i n_i +
\sum_{i < j} U_{ij} n_i n_j$ of the static Hamiltonian $\hat{H}_0$. -/
@[expose] noncomputable def fockEnergy {L : ℕ} (ε : Fin L → ℝ) (U₀ α : ℝ) (n : FockConfig L) : ℝ :=
  ∑ i : Fin L, ε i * (n i : ℝ) +
    ∑ i : Fin L, ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ i < j),
      longRangeInteraction U₀ α L i j * (n i : ℝ) * (n j : ℝ)

theorem fockEnergy_def {L : ℕ} (ε : Fin L → ℝ) (U₀ α : ℝ) (n : FockConfig L) :
    fockEnergy ε U₀ α n = ∑ i : Fin L, ε i * (n i : ℝ) +
      ∑ i : Fin L, ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ i < j),
        longRangeInteraction U₀ α L i j * (n i : ℝ) * (n j : ℝ) := rfl

/-- Static diagonal Hamiltonian $\hat{H}_0 = \sum_{i=1}^L \epsilon_i \hat{n}_i +
\sum_{i < j} U_{ij} \hat{n}_i \hat{n}_j$. -/
noncomputable def H₀Op {L : ℕ} (ε : Fin L → ℝ) (U₀ α : ℝ) : Module.End ℂ (FockSpace L) :=
  Finsupp.linearCombination ℂ fun n : FockConfig L ↦ ((fockEnergy ε U₀ α n : ℝ) : ℂ) • fockKet n

@[simp]
theorem H₀Op_fockKet {L : ℕ} (ε : Fin L → ℝ) (U₀ α : ℝ) (n : FockConfig L) :
    H₀Op ε U₀ α (fockKet n) = ((fockEnergy ε U₀ α n : ℝ) : ℂ) • fockKet n := by
  simp [H₀Op, fockKet_def]

/-- Nearest-neighbor hopping Hamiltonian
$\hat{H}_J = -J \sum_{i=1}^L (\hat{a}_i^\dagger \hat{a}_{i+1} + \hat{a}_{i+1}^\dagger \hat{a}_i)$
with periodic boundary conditions on `Fin L`. -/
@[expose] noncomputable def HJOp (J : ℝ) (L : ℕ) [NeZero L] : Module.End ℂ (FockSpace L) :=
  (- (J : ℂ)) • ∑ i : Fin L,
    (createOp L i * annihilOp L (i + 1) + createOp L (i + 1) * annihilOp L i)

theorem HJOp_def (J : ℝ) (L : ℕ) [NeZero L] :
    HJOp J L = (- (J : ℂ)) • ∑ i : Fin L,
      (createOp L i * annihilOp L (i + 1) + createOp L (i + 1) * annihilOp L i) := rfl

/-- Nearest-neighbor pairing Hamiltonian
$\hat{H}_\Delta = \Delta \sum_{i=1}^L (\hat{a}_i^\dagger \hat{a}_{i+1}^\dagger +
\hat{a}_{i+1} \hat{a}_i)$ with periodic boundary conditions on `Fin L`. -/
@[expose] noncomputable def HDeltaOp (Δ : ℝ) (L : ℕ) [NeZero L] : Module.End ℂ (FockSpace L) :=
  (Δ : ℂ) • ∑ i : Fin L,
    (createOp L i * createOp L (i + 1) + annihilOp L (i + 1) * annihilOp L i)

theorem HDeltaOp_def (Δ : ℝ) (L : ℕ) [NeZero L] :
    HDeltaOp Δ L = (Δ : ℂ) • ∑ i : Fin L,
      (createOp L i * createOp L (i + 1) + annihilOp L (i + 1) * annihilOp L i) := rfl

/-- Full driving Hamiltonian $\hat{H}_1 = \hat{H}_J + \hat{H}_\Delta$. -/
@[expose] noncomputable def H₁Op (J Δ : ℝ) (L : ℕ) [NeZero L] : Module.End ℂ (FockSpace L) :=
  HJOp J L + HDeltaOp Δ L

theorem H₁Op_def (J Δ : ℝ) (L : ℕ) [NeZero L] :
    H₁Op J Δ L = HJOp J L + HDeltaOp Δ L := rfl

/-! ### Particle-number conservation and symmetry breaking -/

/-- $\hat{H}_0$ commutes with the total boson number $\hat{N}$. -/
theorem commute_H₀Op_totalNumberOp {L : ℕ} (ε : Fin L → ℝ) (U₀ α : ℝ) :
    Commute (H₀Op ε U₀ α) (totalNumberOp L) := by
  rw [commute_iff_eq]
  apply fockEnd_ext
  intro n
  simp only [mul_apply_eq_comp, H₀Op_fockKet, totalNumberOp_fockKet, map_smul, smul_smul, mul_comm]

private lemma commute_createOp_mul_annihilOp_totalNumberOp {L : ℕ} (i j : Fin L) :
    Commute (createOp L i * annihilOp L j) (totalNumberOp L) := by
  rw [commute_iff_eq]
  apply fockEnd_ext
  intro n
  simp only [mul_apply_eq_comp, totalNumberOp_fockKet, map_smul, annihilOp_fockKet]
  by_cases hj : n j = 0
  · simp [hj]
  · simp only [hj, ↓reduceIte, map_smul, createOp_fockKet, totalNumberOp_fockKet,
      totalNumber_siteAdd, smul_smul]
    have hsub := totalNumber_siteSub n j (Nat.one_le_iff_ne_zero.mpr hj)
    have hcast : ((totalNumber (siteSub n j) + 1 : ℕ) : ℂ) = (totalNumber n : ℂ) := by
      exact_mod_cast hsub
    rw [hcast, mul_comm]

/-- The hopping Hamiltonian $\hat{H}_J$ conserves total boson number: $[\hat{H}_J, \hat{N}] = 0$. -/
theorem commute_HJOp_totalNumberOp (J : ℝ) (L : ℕ) [NeZero L] :
    Commute (HJOp J L) (totalNumberOp L) := by
  rw [HJOp]
  refine Commute.smul_left ?_ _
  refine Commute.sum_left Finset.univ
    (fun i : Fin L ↦ createOp L i * annihilOp L (i + 1) + createOp L (i + 1) * annihilOp L i)
    (totalNumberOp L) fun i _ ↦ ?_
  exact (commute_createOp_mul_annihilOp_totalNumberOp i (i + 1)).add_left
    (commute_createOp_mul_annihilOp_totalNumberOp (i + 1) i)

private lemma HDeltaOp_zero_fockKet {L : ℕ} [NeZero L] (hL : 3 ≤ L) (Δ : ℝ) :
    HDeltaOp Δ L (fockKet (0 : FockConfig L)) =
      (Δ : ℂ) • ∑ i : Fin L, fockKet (siteAdd (siteAdd 0 (i + 1)) i) := by
  rw [HDeltaOp]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.add_apply,
    mul_apply_eq_comp, annihilOp_fockKet, Pi.zero_apply, ↓reduceIte, map_zero, add_zero,
    createOp_fockKet, Nat.cast_zero, zero_add, Real.sqrt_one, Complex.ofReal_one, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : i ≠ i + 1 := by
    intro h
    have h10 : (1 : Fin L) = 0 := by simpa using congrArg (fun x : Fin L ↦ x - i) h
    have hv1 := congrArg Fin.val h10
    simp [Nat.mod_eq_of_lt (by omega : 1 < L)] at hv1
  simp [hne]

private lemma finset_sum_fockSpace_apply {L : ℕ} {α : Type*} (s : Finset α)
    (f : α → FockSpace L) (c : FockConfig L) :
    (∑ x ∈ s, f x) c = ∑ x ∈ s, f x c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- For $L \ge 3$, the driving Hamiltonian $\hat{H}_1 = \hat{H}_J + \hat{H}_\Delta$ conserves
total boson number if and only if $\Delta = 0$. -/
theorem commute_H₁Op_totalNumberOp_iff {L : ℕ} [NeZero L] (hL : 3 ≤ L) (J Δ : ℝ) :
    Commute (H₁Op J Δ L) (totalNumberOp L) ↔ Δ = 0 := by
  constructor
  · intro hcomm
    have hv : (H₁Op J Δ L * totalNumberOp L) (fockKet (0 : FockConfig L)) =
        (totalNumberOp L * H₁Op J Δ L) (fockKet (0 : FockConfig L)) :=
      congrFun (congrArg DFunLike.coe hcomm.eq) (fockKet 0)
    have hJ0 : (HJOp J L * totalNumberOp L) (fockKet (0 : FockConfig L)) =
        (totalNumberOp L * HJOp J L) (fockKet (0 : FockConfig L)) :=
      congrFun (congrArg DFunLike.coe (commute_HJOp_totalNumberOp J L).eq) (fockKet 0)
    simp only [H₁Op, add_mul, mul_add, LinearMap.add_apply, hJ0, add_right_inj] at hv
    simp only [mul_apply_eq_comp, totalNumberOp_fockKet, totalNumber_zero, Nat.cast_zero,
      zero_smul, map_zero, HDeltaOp_zero_fockKet hL Δ, map_smul, map_sum,
      totalNumber_siteAdd, zero_add] at hv
    have heval := congrArg (fun ψ : FockSpace L ↦ ψ (siteAdd (siteAdd 0 ((0 : Fin L) + 1)) 0)) hv
    simp only [Finsupp.zero_apply, Finsupp.smul_apply, finset_sum_fockSpace_apply,
      smul_eq_mul] at heval
    have hsum_pos : (0 : ℝ) <
        ∑ i : Fin L, (fockKet (siteAdd (siteAdd 0 (i + 1)) i)
          (siteAdd (siteAdd 0 ((0 : Fin L) + 1)) 0)).re := by
      refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨0, Finset.mem_univ 0, ?_⟩
      · simp only [fockKet_apply]; split_ifs <;> norm_num
      · simp
    have hre := congrArg Complex.re heval
    simp only [Complex.zero_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.re_sum, one_add_one_eq_two, Complex.re_ofNat,
      Complex.im_ofNat, Nat.cast_ofNat] at hre
    rw [← Finset.mul_sum] at hre
    nlinarith
  · rintro rfl
    have hD0 : HDeltaOp 0 L = 0 := by simp [HDeltaOp]
    rw [H₁Op, hD0, add_zero]
    exact commute_HJOp_totalNumberOp J L

/-! ### Finite-sector restrictions, Floquet operator, and spectral form factor -/

/-- Matrix representation of a Fock-space operator restricted to an indexed family of basis
configurations `emb : ι → FockConfig L`. -/
@[expose] noncomputable def restrictToIndex {L : ℕ} {ι : Type*} (emb : ι → FockConfig L)
    (A : Module.End ℂ (FockSpace L)) : Matrix ι ι ℂ :=
  Matrix.of fun a b ↦ fockMatrixElem A (emb a) (emb b)

theorem restrictToIndex_apply {L : ℕ} {ι : Type*} (emb : ι → FockConfig L)
    (A : Module.End ℂ (FockSpace L)) (a b : ι) :
    restrictToIndex emb A a b = fockMatrixElem A (emb a) (emb b) := rfl

/-- If $H$ is a Hermitian complex matrix ($H^\dagger = H$), then $V = \exp(-i H)$ is unitary:
$V V^\dagger = 1$ and $V^\dagger V = 1$. -/
theorem matrixExp_neg_I_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    NormedSpace.exp (-Complex.I • H) * (NormedSpace.exp (-Complex.I • H))ᴴ = 1 ∧
      (NormedSpace.exp (-Complex.I • H))ᴴ * NormedSpace.exp (-Complex.I • H) = 1 := by
  have hadj : (-Complex.I • H)ᴴ = Complex.I • H := by
    rw [Matrix.conjTranspose_smul, hH.eq, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
  have h1 := Matrix.exp_add_of_commute
    (-(Complex.I • H)) (Complex.I • H) (Commute.refl (Complex.I • H)).neg_left
  rw [neg_add_cancel, NormedSpace.exp_zero] at h1
  have h2 := Matrix.exp_add_of_commute
    (Complex.I • H) (-(Complex.I • H)) (Commute.refl (Complex.I • H)).neg_right
  rw [add_neg_cancel, NormedSpace.exp_zero] at h2
  constructor
  · rw [← Matrix.exp_conjTranspose, hadj, neg_smul]
    exact h1.symm
  · rw [← Matrix.exp_conjTranspose, hadj, neg_smul]
    exact h2.symm

/-- One-cycle Floquet time-evolution operator $\hat{U} = \hat{V}\hat{W}$. -/
def floquetOp {ι : Type*} [Fintype ι] (W V : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  V * W

/-- Spectral form factor $K(t)$ for a single disorder realization,
$|\mathrm{tr}(\hat{U}^t)|^2 - \mathcal{N}^2 \delta_{t,0}$. -/
noncomputable def sffRealization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (t : ℕ) : ℝ :=
  Complex.normSq (Matrix.trace (U ^ t)) - if t = 0 then (Fintype.card ι : ℝ) ^ 2 else 0

/-- Dihedral / random-phase-approximation spectral form factor
$K_{\mathrm{RPA}}(t) = 2 t \, \mathrm{tr}(\mathcal{M}^t)$. -/
noncomputable def sffRPA {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (t : ℕ) : ℝ :=
  2 * (t : ℝ) * Matrix.trace (M ^ t)

/-! ### Doubly stochastic Markov matrix $\mathcal{M}$ -/

/-- Markov transition matrix $\mathcal{M}_{\underline{n}, \underline{n}'} =
|\langle \underline{n} | \hat{V} | \underline{n}' \rangle|^2$ induced by a propagator `V`. -/
@[expose] noncomputable def markovMatrix {ι : Type*} (V : Matrix ι ι ℂ) : Matrix ι ι ℝ :=
  Matrix.of fun a b ↦ Complex.normSq (V a b)

@[simp]
theorem markovMatrix_apply {ι : Type*} (V : Matrix ι ι ℂ) (a b : ι) :
    markovMatrix V a b = Complex.normSq (V a b) := rfl

theorem markovMatrix_nonneg {ι : Type*} (V : Matrix ι ι ℂ) (a b : ι) :
    0 ≤ markovMatrix V a b :=
  Complex.normSq_nonneg _

/-- Whenever $\hat{V}$ is unitary ($\hat{V}\hat{V}^\dagger = \mathbf{1}$ and
$\hat{V}^\dagger \hat{V} = \mathbf{1}$), $\mathcal{M}_{\underline{n}, \underline{n}'} =
|\langle \underline{n} | \hat{V} | \underline{n}' \rangle|^2$ is doubly stochastic:
all entries are nonnegative and every row and column sums to $1$. -/
theorem markovMatrix_mem_doublyStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℂ} (hV1 : V * Vᴴ = 1) (hV2 : Vᴴ * V = 1) :
    markovMatrix V ∈ doublyStochastic ℝ ι := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun a b ↦ markovMatrix_nonneg V a b, fun a ↦ ?_, fun b ↦ ?_⟩
  · have hdiag := congrFun (congrFun hV1 a) a
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
    have hre := congrArg Complex.re hdiag
    simp only [Complex.re_sum, Complex.one_re] at hre
    refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans hre
    rw [markovMatrix_apply, ← Complex.ofReal_re (Complex.normSq (V a b)), ← Complex.mul_conj]
    rfl
  · have hdiag := congrFun (congrFun hV2 b) b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
    have hre := congrArg Complex.re hdiag
    simp only [Complex.re_sum, Complex.one_re] at hre
    refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans hre
    rw [markovMatrix_apply, ← Complex.ofReal_re (Complex.normSq (V a b)), ← Complex.mul_conj,
      mul_comm]
    rfl

/-- When $\hat{V}$ is symmetric ($\hat{V}^T = \hat{V}$, e.g. $\hat{V} = e^{-i\hat{H}_1}$ for
real symmetric $\hat{H}_1$), the Markov matrix $\mathcal{M}$ is real symmetric. -/
theorem markovMatrix_isSymm {ι : Type*} {V : Matrix ι ι ℂ} (hV : Vᵀ = V) :
    (markovMatrix V).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, markovMatrix_apply]
  have h := congrFun (congrFun hV a) b
  simp only [Matrix.transpose_apply] at h
  rw [h]

/-- The uniform all-ones vector is an eigenvector of any doubly stochastic matrix with
eigenvalue $1$. -/
theorem markovMatrix_hasEigenvalue_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι) :
    Module.End.HasEigenvalue (Matrix.mulVecLin M) (1 : ℝ) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := (1 : ι → ℝ)) ?_
  rw [Module.End.hasEigenvector_iff, Module.End.mem_genEigenspace_one, Matrix.mulVecLin_apply,
    one_smul]
  refine ⟨mulVec_one_of_mem_doublyStochastic hM, ?_⟩
  intro h0
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi := congrFun h0 i
  simp at hi

/-- Every complex eigenvalue $\mu$ of a doubly stochastic matrix satisfies $\|\mu\| \le 1$. -/
theorem norm_eigenvalue_le_one_of_mem_doublyStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.mulVecLin (M.map (algebraMap ℝ ℂ))) μ) :
    ‖μ‖ ≤ 1 := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_genEigenspace_one, Matrix.mulVecLin_apply] at hv
  rcases hv with ⟨hvec, hv0⟩
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : IsEmpty ι := Finset.univ_eq_empty_iff.mp hempty
    exact hv0 (funext fun i ↦ IsEmpty.elim this i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖v i‖) hne
  have hv_pos : 0 < ‖v i₀‖ := by
    by_contra hle
    have h0 : ∀ i, v i = 0 := fun i ↦
      norm_le_zero_iff.mp (le_trans (hi₀ i (Finset.mem_univ i)) (not_lt.mp hle))
    exact hv0 (funext h0)
  have hrow := congrFun hvec i₀
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
    smul_eq_mul] at hrow
  have hnorm : ‖μ‖ * ‖v i₀‖ ≤ 1 * ‖v i₀‖ := by
    calc ‖μ‖ * ‖v i₀‖ = ‖μ * v i₀‖ := (norm_mul _ _).symm
      _ = ‖∑ j : ι, (M i₀ j : ℂ) * v j‖ := by rw [← hrow]
      _ ≤ ∑ j : ι, ‖(M i₀ j : ℂ) * v j‖ := norm_sum_le _ _
      _ = ∑ j : ι, M i₀ j * ‖v j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic hM)]
      _ ≤ ∑ j : ι, M i₀ j * ‖v i₀‖ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j))
              (nonneg_of_mem_doublyStochastic hM)
      _ = (∑ j : ι, M i₀ j) * ‖v i₀‖ := (Finset.sum_mul _ _ _).symm
      _ = 1 * ‖v i₀‖ := by rw [sum_row_of_mem_doublyStochastic hM i₀]
  exact le_of_mul_le_mul_right hnorm hv_pos

end Papers.arxiv_2203_05439
