module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Ide, Takashi Komatsu, Norio Konno,
   Iwao Sato, "Metzler/Zeta Correspondence", arXiv:2205.00457, https://arxiv.org/abs/2205.00457,
   DOI: https://doi.org/10.1016/j.disc.2023.113418. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Discrete-Time Walk/Zeta Correspondence on the Finite Torus

Formalization of the Walk/Zeta Correspondence for $2d$-state discrete-time walks on the
$d$-dimensional finite torus $T^d_N = (\mathbb{Z}/N\mathbb{Z})^d$.

## Main declarations

- `TorusVertex`, `torusShift`, `torusShiftInv`: torus vertices and shift operators
  $\tau_j, \tau_j^{-1}$.
- `IsCorrelatedRandomWalkCoin`, `IsRandomWalkCoin`, `IsQuantumWalkCoin`: coin matrix classes for
  correlated random walks (CRW), random walks (RW), and quantum walks (QW).
- `coinProj`, `walkTransitionMatrix`, `walkEvolution`: orthogonal coin projections $P_s$, the
  $2d N^d \times 2d N^d$ transition matrix $M_A$, and the state evolution equation.
- `walkZeta`, `walkZetaInv`, `genWalkZeta`, `genWalkZetaInv`: walk-type zeta functions
  $\overline{\zeta}(A, T^d_N, u)$ and their reciprocals.
- `fourierWalkBlock`, `fourierCharMatrix`, `det_walkCharMatrix_eq_prod`: Fourier walk block
  $\widehat{M}_A(\mathbf{w})$, characteristic matrix
  $F(\mathbf{w}, u) = I_{2d} - u\widehat{M}_A(\mathbf{w})$, and discrete Fourier diagonalization.
- `erratum1_zero_det_counterexample`, `erratum1_branch_cut_counterexample`: spectral-pole domain
  witness and principal-branch monodromy counterexample for the finite-$N$ `Complex.log` formula.
- `theorem2_finite_prod`, `theorem2_finite_log_of_arg_sum`, `theorem2_finite_log_of_real_re_pos`:
  repaired finite-$N$ product and principal-logarithm formulas (the $N \to \infty$ uniform torus
  integral limit is formalized in `Papers.arxiv_2205_00457.DiscreteWalkZetaLimit`).

## Source correspondence

Formalizes Section 3 (, , and the torus walk-zeta theorem)
of Ide, Komatsu, Konno, and Sato, *Metzler/Zeta Correspondence* (`arXiv:2205.00457`).

## Formalization Notes

- **Erratum 1 (Principal-branch monodromy and spectral poles in the finite-$N$ walk-zeta
  logarithm formula)**: Expressing $\overline{\zeta}(A, T^d_N, u)^{-1}$ as
  $\exp(N^{-d} \sum_{\tilde{\mathbf{k}}} \log \det F(\tilde{\mathbf{k}}, u))$ requires restricting
  $u \in \mathbb{C}$ away from the spectral locus $\det F(\tilde{\mathbf{k}}, u) = 0$ (witnessed on
  $T^1_1$ with the unitary Hadamard coin $H$ at $u = 1$ in `erratum1_zero_det_counterexample`, where
  $\det(I_2 - M_H) = 0$ so the classical logarithm is undefined) and accounting for principal-branch
  monodromy: for $d = 1, N = 2$ with the unitary coin $A = i I_2$ and $u = 1 - i$, the mode
  determinants are $-1$ and $3 + 4i$ (both nonzero, product $-3 - 4i \neq 0$), and the
  principal-logarithm average evaluates to
  $-\overline{\zeta}(A, T^1_2, 1 - i)^{-1} \neq \overline{\zeta}(A, T^1_2, 1 - i)^{-1}$
  (`erratum1_branch_cut_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2205_00457

open scoped Matrix Kronecker

/-! ### Torus Vertices, Shifts, and Coin Matrices -/

/-- Vertex set $V(T^d_N) = (\mathbb{Z}/N\mathbb{Z})^d$ of the $d$-dimensional finite torus. -/
abbrev TorusVertex (d N : ℕ) : Type := Fin d → ZMod N

/-- The $j$-th standard basis displacement $\mathbf{e}_j \in (\mathbb{Z}/N\mathbb{Z})^d$. -/
def torusBasisVec (d N : ℕ) (j : Fin d) : TorusVertex d N :=
  Pi.single j 1

@[simp]
theorem torusBasisVec_apply_self (d N : ℕ) (j : Fin d) :
    torusBasisVec d N j j = 1 :=
  Pi.single_eq_same j 1

@[simp]
theorem torusBasisVec_apply_of_ne (d N : ℕ) {i j : Fin d} (h : i ≠ j) :
    torusBasisVec d N j i = 0 :=
  Pi.single_eq_of_ne h 1

/-- Shift operator $(\tau_j f)(\mathbf{x}) = f(\mathbf{x} - \mathbf{e}_j)$ on
$V(T^d_N) \to \mathbb{C}^{2d}$. -/
def torusShift (d N : ℕ) (j : Fin d) :
    (TorusVertex d N → Fin (2 * d) → ℂ) →ₗ[ℂ] (TorusVertex d N → Fin (2 * d) → ℂ) where
  toFun f x := f (x - torusBasisVec d N j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Inverse shift operator $(\tau_j^{-1} f)(\mathbf{x}) = f(\mathbf{x} + \mathbf{e}_j)$ on
$V(T^d_N) \to \mathbb{C}^{2d}$. -/
def torusShiftInv (d N : ℕ) (j : Fin d) :
    (TorusVertex d N → Fin (2 * d) → ℂ) →ₗ[ℂ] (TorusVertex d N → Fin (2 * d) → ℂ) where
  toFun f x := f (x + torusBasisVec d N j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem torusShift_apply (d N : ℕ) (j : Fin d)
    (f : TorusVertex d N → Fin (2 * d) → ℂ) (x : TorusVertex d N) :
    torusShift d N j f x = f (x - torusBasisVec d N j) :=
  rfl

@[simp]
theorem torusShiftInv_apply (d N : ℕ) (j : Fin d)
    (f : TorusVertex d N → Fin (2 * d) → ℂ) (x : TorusVertex d N) :
    torusShiftInv d N j f x = f (x + torusBasisVec d N j) :=
  rfl

@[simp]
theorem torusShift_torusShiftInv (d N : ℕ) (j : Fin d)
    (f : TorusVertex d N → Fin (2 * d) → ℂ) :
    torusShift d N j (torusShiftInv d N j f) = f := by
  ext x α
  simp [sub_add_cancel]

@[simp]
theorem torusShiftInv_torusShift (d N : ℕ) (j : Fin d)
    (f : TorusVertex d N → Fin (2 * d) → ℂ) :
    torusShiftInv d N j (torusShift d N j f) = f := by
  ext x α
  simp

/-- A $2d \times 2d$ complex coin matrix $A$ defines a correlated random walk (CRW) when all entries
lie in $[0, 1] \subset \mathbb{R}$ and each column sums to $1$. -/
def IsCorrelatedRandomWalkCoin (d : ℕ) (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) : Prop :=
  (∀ i j : Fin (2 * d), (A i j).im = 0 ∧ 0 ≤ (A i j).re ∧ (A i j).re ≤ 1) ∧
    (∀ j : Fin (2 * d), ∑ i : Fin (2 * d), A i j = 1)

theorem isCorrelatedRandomWalkCoin_def (d : ℕ) (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) :
    IsCorrelatedRandomWalkCoin d A ↔
      (∀ i j : Fin (2 * d), (A i j).im = 0 ∧ 0 ≤ (A i j).re ∧ (A i j).re ≤ 1) ∧
        (∀ j : Fin (2 * d), ∑ i : Fin (2 * d), A i j = 1) :=
  Iff.rfl

/-- A CRW coin matrix $A$ defines a memoryless random walk (RW) when each row is constant across
all columns. -/
def IsRandomWalkCoin (d : ℕ) (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) : Prop :=
  IsCorrelatedRandomWalkCoin d A ∧ ∀ i j₁ j₂ : Fin (2 * d), A i j₁ = A i j₂

theorem isRandomWalkCoin_def (d : ℕ) (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) :
    IsRandomWalkCoin d A ↔
      IsCorrelatedRandomWalkCoin d A ∧ ∀ i j₁ j₂ : Fin (2 * d), A i j₁ = A i j₂ :=
  Iff.rfl

theorem IsRandomWalkCoin.isCorrelatedRandomWalkCoin {d : ℕ}
    {A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ} (h : IsRandomWalkCoin d A) :
    IsCorrelatedRandomWalkCoin d A :=
  h.1

/-- A $2d \times 2d$ complex coin matrix $A$ defines a quantum walk (QW) when $A$ is unitary. -/
def IsQuantumWalkCoin (d : ℕ) (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) : Prop :=
  A ∈ Matrix.unitaryGroup (Fin (2 * d)) ℂ

theorem isQuantumWalkCoin_def (d : ℕ) (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) :
    IsQuantumWalkCoin d A ↔ A ∈ Matrix.unitaryGroup (Fin (2 * d)) ℂ :=
  Iff.rfl

/-- Zero-based index $2j$ in $\mathrm{Fin}(2d)$ corresponding to 1-based $2j'-1$ for
$j' = j + 1$. -/
def evenCoinIdx (d : ℕ) (j : Fin d) : Fin (2 * d) :=
  ⟨2 * j.1, by omega⟩

/-- Zero-based index $2j + 1$ in $\mathrm{Fin}(2d)$ corresponding to 1-based $2j'$ for
$j' = j + 1$. -/
def oddCoinIdx (d : ℕ) (j : Fin d) : Fin (2 * d) :=
  ⟨2 * j.1 + 1, by omega⟩

theorem evenCoinIdx_ne_oddCoinIdx (d : ℕ) (j₁ j₂ : Fin d) :
    evenCoinIdx d j₁ ≠ oddCoinIdx d j₂ := by
  intro h
  have hv := congrArg Fin.val h
  simp [evenCoinIdx, oddCoinIdx] at hv
  omega

theorem evenCoinIdx_injective (d : ℕ) : Function.Injective (evenCoinIdx d) := by
  intro j₁ j₂ h
  have hv := congrArg Fin.val h
  simp only [evenCoinIdx] at hv
  ext
  omega

theorem oddCoinIdx_injective (d : ℕ) : Function.Injective (oddCoinIdx d) := by
  intro j₁ j₂ h
  have hv := congrArg Fin.val h
  simp only [oddCoinIdx] at hv
  ext
  omega

/-- Orthogonal projection $P_s$ onto the $s$-th standard basis line $\mathbb{C}\eta_s$ in
$\mathbb{C}^{2d}$. -/
def coinProj (d : ℕ) (s : Fin (2 * d)) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ :=
  Matrix.single s s 1

@[simp]
theorem coinProj_apply (d : ℕ) (s a b : Fin (2 * d)) :
    coinProj d s a b = if a = s ∧ b = s then 1 else 0 := by
  simp [coinProj, Matrix.single, eq_comm]

@[simp]
theorem coinProj_mul_apply (d : ℕ) (s : Fin (2 * d))
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (a b : Fin (2 * d)) :
    (coinProj d s * A) a b = if a = s then A s b else 0 := by
  rw [Matrix.mul_apply]
  by_cases ha : a = s
  · subst ha
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hk
      simp [hk]
    · intro hs
      exact absurd (Finset.mem_univ a) hs
  · simp only [ha, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro k _
    simp [ha]

theorem sum_coinProj_eq_one (d : ℕ) :
    ∑ s : Fin (2 * d), coinProj d s = 1 := by
  ext a b
  rw [Matrix.sum_apply]
  by_cases hab : a = b
  · subst hab
    rw [Matrix.one_apply_eq, Finset.sum_eq_single a]
    · simp
    · intro s _ hs
      simp [Ne.symm hs]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  · rw [Matrix.one_apply_ne hab]
    apply Finset.sum_eq_zero
    intro s _
    simp only [coinProj_apply, ite_eq_right_iff, and_imp]
    intro has hbs
    exact absurd (has.trans hbs.symm) hab

theorem sum_coinProj_mul_eq (d : ℕ) (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) :
    ∑ s : Fin (2 * d), coinProj d s * A = A := by
  rw [← Finset.sum_mul, sum_coinProj_eq_one, one_mul]

@[simp]
theorem conjTranspose_coinProj (d : ℕ) (s : Fin (2 * d)) :
    (coinProj d s)ᴴ = coinProj d s := by
  ext a b
  simp only [Matrix.conjTranspose_apply, coinProj_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h2.2, h2.1⟩ h1
  · simp

@[simp]
theorem coinProj_mul_coinProj (d : ℕ) (s t : Fin (2 * d)) :
    coinProj d s * coinProj d t = if s = t then coinProj d s else 0 := by
  ext a b
  rw [coinProj_mul_apply]
  by_cases h1 : a = s <;> by_cases h2 : s = t <;> by_cases h3 : b = t <;>
    simp [h1, h2, h3]

/-! ### Walk Transition Matrix $M_A$, Evolution Law, and Walk-Type Zeta Function -/

/-- Matrix representation of $\tau_j$ on $V(T^d_N)$: entry $(x, y)$ is $1$ iff
$y = x - \mathbf{e}_j$. -/
def shiftMatrix (d N : ℕ) (j : Fin d) : Matrix (TorusVertex d N) (TorusVertex d N) ℂ :=
  Matrix.of fun x y => if y = x - torusBasisVec d N j then 1 else 0

/-- Matrix representation of $\tau_j^{-1}$ on $V(T^d_N)$: entry $(x, y)$ is $1$ iff
$y = x + \mathbf{e}_j$. -/
def shiftInvMatrix (d N : ℕ) (j : Fin d) : Matrix (TorusVertex d N) (TorusVertex d N) ℂ :=
  Matrix.of fun x y => if y = x + torusBasisVec d N j then 1 else 0

@[simp]
theorem shiftMatrix_apply (d N : ℕ) (j : Fin d) (x y : TorusVertex d N) :
    shiftMatrix d N j x y = if y = x - torusBasisVec d N j then 1 else 0 :=
  rfl

@[simp]
theorem shiftInvMatrix_apply (d N : ℕ) (j : Fin d) (x y : TorusVertex d N) :
    shiftInvMatrix d N j x y = if y = x + torusBasisVec d N j then 1 else 0 :=
  rfl

theorem shiftMatrix_mul_shiftInvMatrix (d N : ℕ) [NeZero N] (j : Fin d) :
    shiftMatrix d N j * shiftInvMatrix d N j = 1 := by
  ext x z
  rw [Matrix.mul_apply, Finset.sum_eq_single (x - torusBasisVec d N j)]
  · simp [Matrix.one_apply, eq_comm]
  · intro y _ hy
    simp [hy]
  · intro hx
    exact absurd (Finset.mem_univ _) hx

theorem shiftInvMatrix_mul_shiftMatrix (d N : ℕ) [NeZero N] (j : Fin d) :
    shiftInvMatrix d N j * shiftMatrix d N j = 1 := by
  ext x z
  rw [Matrix.mul_apply, Finset.sum_eq_single (x + torusBasisVec d N j)]
  · simp [Matrix.one_apply, eq_comm]
  · intro y _ hy
    simp [hy]
  · intro hx
    exact absurd (Finset.mem_univ _) hx

/-- The $2d N^d \times 2d N^d$ walk transition matrix
$M_A = \sum_{j=1}^d (P_{2j-1} A \tau_j^{-1} + P_{2j} A \tau_j)$ on $T^d_N$. -/
def walkTransitionMatrix (d N : ℕ) (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) :
    Matrix (TorusVertex d N × Fin (2 * d)) (TorusVertex d N × Fin (2 * d)) ℂ :=
  ∑ j : Fin d,
    (shiftInvMatrix d N j ⊗ₖ (coinProj d (evenCoinIdx d j) * A) +
      shiftMatrix d N j ⊗ₖ (coinProj d (oddCoinIdx d j) * A))

/-- One-step state evolution
$(M_A \Psi)(\mathbf{x}) = \sum_{j=1}^d (P_{2j-1} A \Psi(\mathbf{x} + \mathbf{e}_j)
+ P_{2j} A \Psi(\mathbf{x} - \mathbf{e}_j))$ on $T^d_N$. -/
def walkEvolution (d N : ℕ) (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ)
    (Ψ : TorusVertex d N → Fin (2 * d) → ℂ) (x : TorusVertex d N) : Fin (2 * d) → ℂ :=
  ∑ j : Fin d,
    ((coinProj d (evenCoinIdx d j) * A) *ᵥ Ψ (x + torusBasisVec d N j) +
      (coinProj d (oddCoinIdx d j) * A) *ᵥ Ψ (x - torusBasisVec d N j))

theorem walkEvolution_eq_mulVec (d N : ℕ) [NeZero N]
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ)
    (Ψ : TorusVertex d N → Fin (2 * d) → ℂ) (x : TorusVertex d N) (α : Fin (2 * d)) :
    (walkTransitionMatrix d N A *ᵥ Function.uncurry Ψ) (x, α) =
      walkEvolution d N A Ψ x α := by
  rw [walkTransitionMatrix, Matrix.sum_mulVec]
  simp only [walkEvolution, Matrix.add_mulVec, Finset.sum_apply, Pi.add_apply, Matrix.mulVec,
    dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single (x + torusBasisVec d N j)]
    · refine Finset.sum_congr rfl fun β _ => ?_
      simp [Matrix.kroneckerMap_apply]
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro β _
      simp [Matrix.kroneckerMap_apply, hy]
    · intro hx
      exact absurd (Finset.mem_univ _) hx
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single (x - torusBasisVec d N j)]
    · refine Finset.sum_congr rfl fun β _ => ?_
      simp [Matrix.kroneckerMap_apply]
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro β _
      simp [Matrix.kroneckerMap_apply, hy]
    · intro hx
      exact absurd (Finset.mem_univ _) hx

theorem walkEvolution_eq_shift (d N : ℕ) (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ)
    (Ψ : TorusVertex d N → Fin (2 * d) → ℂ) (x : TorusVertex d N) :
    walkEvolution d N A Ψ x =
      ∑ j : Fin d,
        ((coinProj d (evenCoinIdx d j) * A) *ᵥ torusShiftInv d N j Ψ x +
          (coinProj d (oddCoinIdx d j) * A) *ᵥ torusShift d N j Ψ x) :=
  rfl

/-- Characteristic matrix $I_{2d N^d} - u M_A$ of the $2d$-state walk on $T^d_N$. -/
def walkCharMatrix (d N : ℕ) (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ) :
    Matrix (TorusVertex d N × Fin (2 * d)) (TorusVertex d N × Fin (2 * d)) ℂ :=
  1 - u • walkTransitionMatrix d N A

/-- Reciprocal walk-type zeta function $\overline{\zeta}(A, T^d_N, u)^{-1} =
\det(I_{2d N^d} - u M_A)^{1/N^d}$. -/
noncomputable def walkZetaInv (d N : ℕ) [NeZero N]
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ) : ℂ :=
  (walkCharMatrix d N A u).det ^ ((1 : ℂ) / (N : ℂ) ^ d)

/-- Walk-type zeta function $\overline{\zeta}(A, T^d_N, u) =
\det(I_{2d N^d} - u M_A)^{-1/N^d}$. -/
noncomputable def walkZeta (d N : ℕ) [NeZero N]
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ) : ℂ :=
  (walkCharMatrix d N A u).det ^ (-(1 : ℂ) / (N : ℂ) ^ d)

/-- General $d_c$-state reciprocal walk-type zeta function $\det(I_{d_c N^d} - u M)^{1/N^d}$. -/
noncomputable def genWalkZetaInv (d d_c N : ℕ) [NeZero N]
    (M : Matrix (TorusVertex d N × Fin d_c) (TorusVertex d N × Fin d_c) ℂ) (u : ℂ) : ℂ :=
  (1 - u • M).det ^ ((1 : ℂ) / (N : ℂ) ^ d)

/-- General $d_c$-state walk-type zeta function $\det(I_{d_c N^d} - u M)^{-1/N^d}$. -/
noncomputable def genWalkZeta (d d_c N : ℕ) [NeZero N]
    (M : Matrix (TorusVertex d N × Fin d_c) (TorusVertex d N × Fin d_c) ℂ) (u : ℂ) : ℂ :=
  (1 - u • M).det ^ (-(1 : ℂ) / (N : ℂ) ^ d)

theorem walkZeta_eq_inv_walkZetaInv (d N : ℕ) [NeZero N]
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ) :
    walkZeta d N A u = (walkZetaInv d N A u)⁻¹ := by
  have hneg : -(1 : ℂ) / (N : ℂ) ^ d = -((1 : ℂ) / (N : ℂ) ^ d) := by ring
  rw [walkZeta, hneg, Complex.cpow_neg]
  rfl

theorem genWalkZetaInv_walkTransitionMatrix (d N : ℕ) [NeZero N]
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ) :
    genWalkZetaInv d (2 * d) N (walkTransitionMatrix d N A) u = walkZetaInv d N A u :=
  rfl

/-! ### Fourier Walk Block, Characteristic Matrix, and Unitary Block Diagonalization -/

/-- Fourier-transformed coin operator
$\widehat{M}_A(\mathbf{w}) = \sum_{j=1}^d (e^{i w_j} P_{2j-1} A + e^{-i w_j} P_{2j} A)$. -/
noncomputable def fourierWalkBlock (d : ℕ) (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ)
    (w : Fin d → ℝ) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ :=
  ∑ j : Fin d,
    (Complex.exp (Complex.I * (w j : ℂ)) • (coinProj d (evenCoinIdx d j) * A) +
      Complex.exp (-Complex.I * (w j : ℂ)) • (coinProj d (oddCoinIdx d j) * A))

/-- Fourier characteristic matrix $F(\mathbf{w}, u) = I_{2d} - u \widehat{M}_A(\mathbf{w})$. -/
noncomputable def fourierCharMatrix (d : ℕ) (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ)
    (w : Fin d → ℝ) (u : ℂ) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ :=
  1 - u • fourierWalkBlock d A w

/-- Discrete torus Fourier frequency $\tilde{\mathbf{k}} = (2\pi k_1 / N, \dots, 2\pi k_d / N)
\in \tilde{\mathbb{K}}_N^d$. -/
noncomputable def fourierFreq (d N : ℕ) (k : Fin d → Fin N) : Fin d → ℝ :=
  fun j => 2 * Real.pi * ((k j).1 : ℝ) / (N : ℝ)

private noncomputable def phaseDiag (d : ℕ) (w : Fin d → ℝ) :
    Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ :=
  ∑ j : Fin d,
    (Complex.exp (Complex.I * (w j : ℂ)) • coinProj d (evenCoinIdx d j) +
      Complex.exp (-Complex.I * (w j : ℂ)) • coinProj d (oddCoinIdx d j))

private theorem fourierWalkBlock_eq_phaseDiag_mul (d : ℕ)
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (w : Fin d → ℝ) :
    fourierWalkBlock d A w = phaseDiag d w * A := by
  simp only [fourierWalkBlock, phaseDiag, Finset.sum_mul, add_mul, smul_mul_assoc]

private theorem phaseDiag_unitary (d : ℕ) (w : Fin d → ℝ) :
    phaseDiag d w ∈ Matrix.unitaryGroup (Fin (2 * d)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : star (phaseDiag d w) =
      ∑ j : Fin d,
        (Complex.exp (-Complex.I * (w j : ℂ)) • coinProj d (evenCoinIdx d j) +
          Complex.exp (Complex.I * (w j : ℂ)) • coinProj d (oddCoinIdx d j)) := by
    ext a b
    simp only [Matrix.star_eq_conjTranspose, phaseDiag, Matrix.sum_apply, Matrix.add_apply,
      Matrix.smul_apply, conjTranspose_coinProj, star_sum, star_add, star_smul,
      RCLike.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    congr 1; ring
  rw [hstar, phaseDiag, Finset.sum_mul]
  have hterm : ∀ j : Fin d,
      (Complex.exp (Complex.I * (w j : ℂ)) • coinProj d (evenCoinIdx d j) +
        Complex.exp (-Complex.I * (w j : ℂ)) • coinProj d (oddCoinIdx d j)) *
      ∑ l : Fin d,
        (Complex.exp (-Complex.I * (w l : ℂ)) • coinProj d (evenCoinIdx d l) +
          Complex.exp (Complex.I * (w l : ℂ)) • coinProj d (oddCoinIdx d l)) =
      coinProj d (evenCoinIdx d j) + coinProj d (oddCoinIdx d j) := by
    intro j
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
        coinProj_mul_coinProj, ↓reduceIte, evenCoinIdx_ne_oddCoinIdx,
        (evenCoinIdx_ne_oddCoinIdx d j j).symm, smul_zero, add_zero, zero_add]
      have he1 :
          Complex.exp (Complex.I * (w j : ℂ)) * Complex.exp (-Complex.I * (w j : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        simp
      have he2 :
          Complex.exp (-Complex.I * (w j : ℂ)) * Complex.exp (Complex.I * (w j : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        simp
      rw [he1, he2, one_smul, one_smul]
    · intro l _ hlj
      have hev : evenCoinIdx d j ≠ evenCoinIdx d l := fun h => hlj (evenCoinIdx_injective d h).symm
      have hod : oddCoinIdx d j ≠ oddCoinIdx d l := fun h => hlj (oddCoinIdx_injective d h).symm
      simp [add_mul, mul_add, coinProj_mul_coinProj, hev, hod,
        evenCoinIdx_ne_oddCoinIdx, (evenCoinIdx_ne_oddCoinIdx d l j).symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  simp_rw [hterm]
  rw [← sum_coinProj_eq_one d]
  ext a b
  simp only [Matrix.sum_apply, Matrix.add_apply]
  have hbij : ∑ s : Fin (2 * d), coinProj d s a b =
      ∑ j : Fin d, (coinProj d (evenCoinIdx d j) a b + coinProj d (oddCoinIdx d j) a b) := by
    let e : Fin d ⊕ Fin d ≃ Fin (2 * d) :=
      { toFun := Sum.elim (evenCoinIdx d) (oddCoinIdx d)
        invFun := fun s =>
          if h : s.1 % 2 = 0 then Sum.inl ⟨s.1 / 2, by omega⟩
          else Sum.inr ⟨s.1 / 2, by omega⟩
        left_inv := fun x => by
          rcases x with j | j
          · simp [evenCoinIdx]
          · dsimp only [Sum.elim_inr, oddCoinIdx]
            split_ifs with h
            · omega
            · congr 1; ext; dsimp; omega
        right_inv := fun s => by
          by_cases h : s.1 % 2 = 0
          · simp only [h, ↓reduceDIte, Sum.elim_inl, evenCoinIdx]
            ext; dsimp; omega
          · simp only [h, ↓reduceDIte, Sum.elim_inr, oddCoinIdx]
            ext; dsimp; omega }
    rw [← Equiv.sum_comp e (fun s => coinProj d s a b), Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    rfl
  exact hbij.symm

/-- If $A$ is a unitary quantum walk coin, then $\widehat{M}_A(\mathbf{w})$ is also unitary for
every frequency vector $\mathbf{w} \in \mathbb{R}^d$. -/
theorem isQuantumWalkCoin_fourierWalkBlock {d : ℕ}
    {A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ} (hA : IsQuantumWalkCoin d A)
    (w : Fin d → ℝ) : IsQuantumWalkCoin d (fourierWalkBlock d A w) := by
  rw [isQuantumWalkCoin_def, fourierWalkBlock_eq_phaseDiag_mul]
  exact Submonoid.mul_mem _ (phaseDiag_unitary d w) hA

/-- Normalized discrete Fourier transform matrix on $T^d_N$ with entries
$U_{x, k} = N^{-d/2} \exp\!\left(2\pi i \sum_{j=1}^d \frac{k_j x_j}{N}\right)$. -/
noncomputable def dftMatrix (d N : ℕ) :
    Matrix (TorusVertex d N) (Fin d → Fin N) ℂ :=
  Matrix.of fun x k =>
    (((N : ℂ) ^ (-(d : ℂ) / 2)) *
      ∏ j : Fin d,
        Complex.exp (2 * Real.pi * Complex.I * ((k j).1 : ℂ) * ((x j).val : ℂ) / (N : ℂ)))

private noncomputable def torusChar (d N : ℕ)
    (x : TorusVertex d N) (k : Fin d → Fin N) : ℂ :=
  ∏ j : Fin d,
    Complex.exp (2 * Real.pi * Complex.I * ((k j).1 : ℂ) * ((x j).val : ℂ) / (N : ℂ))

private theorem exp_two_pi_I_mul_int (m : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ)) = 1 := by
  rw [show (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

private theorem torusChar_add_basis (d N : ℕ) [NeZero N]
    (x : TorusVertex d N) (k : Fin d → Fin N) (j : Fin d) :
    torusChar d N (x + torusBasisVec d N j) k =
      Complex.exp (Complex.I * (fourierFreq d N k j : ℂ)) * torusChar d N x k := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hprod : torusChar d N (x + torusBasisVec d N j) k =
      (Complex.exp (2 * Real.pi * Complex.I * ((k j).1 : ℂ) *
        (((x + torusBasisVec d N j) j).val : ℂ) / (N : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * ((k j).1 : ℂ) *
          ((x j).val : ℂ) / (N : ℂ)))⁻¹) *
        torusChar d N x k := by
    simp only [torusChar]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have hrest :
        ∏ i ∈ Finset.univ.erase j,
          Complex.exp (2 * Real.pi * Complex.I * ((k i).1 : ℂ) *
            (((x + torusBasisVec d N j) i).val : ℂ) / (N : ℂ)) =
        ∏ i ∈ Finset.univ.erase j,
          Complex.exp (2 * Real.pi * Complex.I * ((k i).1 : ℂ) *
            ((x i).val : ℂ) / (N : ℂ)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      simp [hij]
    rw [hrest, ← mul_assoc]
    congr 1
    exact (inv_mul_cancel_right₀ (Complex.exp_ne_zero _) _).symm
  rw [hprod]
  congr 1
  rw [← Complex.exp_neg, ← Complex.exp_add]
  have hmod : (((x + torusBasisVec d N j) j).val : ℤ) ≡ ((x j).val : ℤ) + 1 [ZMOD N] := by
    simp only [Pi.add_apply, torusBasisVec_apply_self]
    have h1 : ((x j + 1 : ZMod N).val : ℤ) = (((x j).val + (1 : ZMod N).val) % N : ℕ) := by
      rw [ZMod.val_add]
    rw [h1, Int.natCast_emod]
    have hval1 : ((1 : ZMod N).val : ℤ) ≡ 1 [ZMOD N] := by
      have h1nat : (1 : ZMod N) = ((1 : ℕ) : ZMod N) := Nat.cast_one.symm
      rw [h1nat, ZMod.val_natCast, Int.natCast_emod]
      exact Int.mod_modEq 1 N
    exact (Int.mod_modEq _ _).trans (hval1.add_left ((x j).val : ℤ))
  obtain ⟨q, hq⟩ := hmod.symm.dvd
  have hq' : (((x + torusBasisVec d N j) j).val : ℂ) - ((x j).val : ℂ) =
      1 + (N : ℂ) * (q : ℂ) := by
    have : (((x + torusBasisVec d N j) j).val : ℤ) - ((x j).val : ℤ) = 1 + (N : ℤ) * q := by
      linarith
    exact_mod_cast this
  have hexp :
      2 * Real.pi * Complex.I * ((k j).1 : ℂ) *
        (((x + torusBasisVec d N j) j).val : ℂ) / (N : ℂ) +
      -(2 * Real.pi * Complex.I * ((k j).1 : ℂ) * ((x j).val : ℂ) / (N : ℂ)) =
      Complex.I * (fourierFreq d N k j : ℂ) +
        2 * Real.pi * Complex.I * (((k j).1 : ℤ) * q : ℤ) := by
    have hsub :
        2 * Real.pi * Complex.I * ((k j).1 : ℂ) *
          (((x + torusBasisVec d N j) j).val : ℂ) / (N : ℂ) +
        -(2 * Real.pi * Complex.I * ((k j).1 : ℂ) * ((x j).val : ℂ) / (N : ℂ)) =
        2 * Real.pi * Complex.I * ((k j).1 : ℂ) *
          ((((x + torusBasisVec d N j) j).val : ℂ) - ((x j).val : ℂ)) / (N : ℂ) := by ring
    rw [hsub, hq']
    simp only [fourierFreq, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast, Int.cast_mul, Int.cast_natCast]
    field_simp [hN0]
  rw [hexp, Complex.exp_add, exp_two_pi_I_mul_int, mul_one]

private theorem torusChar_sub_basis (d N : ℕ) [NeZero N]
    (x : TorusVertex d N) (k : Fin d → Fin N) (j : Fin d) :
    torusChar d N (x - torusBasisVec d N j) k =
      Complex.exp (-Complex.I * (fourierFreq d N k j : ℂ)) * torusChar d N x k := by
  have h := torusChar_add_basis d N (x - torusBasisVec d N j) k j
  rw [sub_add_cancel] at h
  rw [h, ← mul_assoc, ← Complex.exp_add]
  have h0 : -Complex.I * (fourierFreq d N k j : ℂ) + Complex.I * (fourierFreq d N k j : ℂ) = 0 := by
    ring
  rw [h0, Complex.exp_zero, one_mul]

private theorem sum_torusChar_star_mul_torusChar (d N : ℕ) [NeZero N]
    (k₁ k₂ : Fin d → Fin N) :
    ∑ x : TorusVertex d N, star (torusChar d N x k₁) * torusChar d N x k₂ =
      if k₁ = k₂ then (N : ℂ) ^ d else 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hprod :
      ∑ x : TorusVertex d N, star (torusChar d N x k₁) * torusChar d N x k₂ =
      ∏ j : Fin d, ∑ a : ZMod N,
        star (Complex.exp (2 * Real.pi * Complex.I * ((k₁ j).1 : ℂ) * (a.val : ℂ) / (N : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * ((k₂ j).1 : ℂ) * (a.val : ℂ) / (N : ℂ)) := by
    have h1 : ∀ x : TorusVertex d N,
        star (torusChar d N x k₁) * torusChar d N x k₂ =
          ∏ j : Fin d,
            star (Complex.exp (2 * Real.pi * Complex.I * ((k₁ j).1 : ℂ) *
              ((x j).val : ℂ) / (N : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * ((k₂ j).1 : ℂ) *
              ((x j).val : ℂ) / (N : ℂ)) := by
      intro x
      simp only [torusChar, star_prod, ← Finset.prod_mul_distrib]
    simp_rw [h1]
    exact (Fintype.prod_sum fun (j : Fin d) (a : ZMod N) =>
      star (Complex.exp (2 * Real.pi * Complex.I * ((k₁ j).1 : ℂ) * (a.val : ℂ) / (N : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ((k₂ j).1 : ℂ) * (a.val : ℂ) / (N : ℂ))).symm
  rw [hprod]
  have h1d : ∀ j : Fin d,
      (∑ a : ZMod N,
        star (Complex.exp (2 * Real.pi * Complex.I * ((k₁ j).1 : ℂ) * (a.val : ℂ) / (N : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * ((k₂ j).1 : ℂ) * (a.val : ℂ) / (N : ℂ))) =
      if k₁ j = k₂ j then (N : ℂ) else 0 := by
    intro j
    rw [← Equiv.sum_comp (ZMod.finEquiv N).toEquiv]
    have hterm : ∀ m : Fin N,
        star (Complex.exp (2 * Real.pi * Complex.I * ((k₁ j).1 : ℂ) *
          (((ZMod.finEquiv N).toEquiv m).val : ℂ) / (N : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ((k₂ j).1 : ℂ) *
          (((ZMod.finEquiv N).toEquiv m).val : ℂ) / (N : ℂ)) =
        (Complex.exp (2 * Real.pi * Complex.I *
          (((k₂ j).1 : ℂ) - ((k₁ j).1 : ℂ)) / (N : ℂ))) ^ m.1 := by
      intro m
      have hval : ((ZMod.finEquiv N).toEquiv m).val = m.1 := by
        cases N with
        | zero => exact absurd rfl (NeZero.ne 0)
        | succ n => rfl
      rw [hval, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast]
      field_simp [hN0]
      ring
    simp_rw [hterm, Fin.sum_univ_eq_sum_range]
    set ζ := Complex.exp (2 * Real.pi * Complex.I * (((k₂ j).1 : ℂ) - ((k₁ j).1 : ℂ)) / (N : ℂ))
    by_cases hkj : k₁ j = k₂ j
    · simp only [hkj, ↓reduceIte]
      have hζ : ζ = 1 := by
        simp [ζ, hkj]
      simp [hζ]
    · split_ifs
      have hζN : ζ ^ N = 1 := by
        rw [← Complex.exp_nat_mul]
        have hexp : (N : ℂ) * (2 * Real.pi * Complex.I *
            (((k₂ j).1 : ℂ) - ((k₁ j).1 : ℂ)) / (N : ℂ)) =
            2 * Real.pi * Complex.I * (((k₂ j).1 : ℤ) - ((k₁ j).1 : ℤ) : ℤ) := by
          push_cast
          field_simp [hN0]
        rw [hexp]
        exact exp_two_pi_I_mul_int _
      have hζ1 : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨m, hm⟩ := h1
        have hm' : (((k₂ j).1 : ℂ) - ((k₁ j).1 : ℂ)) = (m : ℂ) * (N : ℂ) := by
          have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          calc (((k₂ j).1 : ℂ) - ((k₁ j).1 : ℂ))
              = (2 * Real.pi * Complex.I * (((k₂ j).1 : ℂ) - ((k₁ j).1 : ℂ)) / (N : ℂ)) *
                  (N : ℂ) / (2 * Real.pi * Complex.I) := by field_simp [hN0, h2pi]
            _ = ((m : ℂ) * (2 * Real.pi * Complex.I)) * (N : ℂ) / (2 * Real.pi * Complex.I) := by
                rw [hm]
            _ = (m : ℂ) * (N : ℂ) := by field_simp [h2pi]
        have hmint : ((k₂ j).1 : ℤ) - ((k₁ j).1 : ℤ) = m * (N : ℤ) := by
          exact_mod_cast hm'
        have hlt1 : ((k₁ j).1 : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr (k₁ j).2
        have hlt2 : ((k₂ j).1 : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr (k₂ j).2
        have hNpos : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr (NeZero.pos N)
        have hm0 : m = 0 := by
          have hk1_nonneg : (0 : ℤ) ≤ ((k₁ j).1 : ℤ) := Nat.cast_nonneg _
          have hk2_nonneg : (0 : ℤ) ≤ ((k₂ j).1 : ℤ) := Nat.cast_nonneg _
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : m ≤ -1 := by omega
            have : m * (N : ℤ) ≤ -(N : ℤ) := by nlinarith
            linarith
          · have : 1 ≤ m := by omega
            have : (N : ℤ) ≤ m * (N : ℤ) := by nlinarith
            linarith
        have heq : (k₁ j).1 = (k₂ j).1 := by
          have heqz : ((k₁ j).1 : ℤ) = ((k₂ j).1 : ℤ) := by
            rw [hm0, zero_mul] at hmint
            linarith
          exact Int.ofNat.inj heqz
        exact hkj (Fin.ext heq)
      have hgeom := geom_sum_mul ζ N
      rw [hζN, sub_self, mul_eq_zero] at hgeom
      exact hgeom.resolve_right (sub_ne_zero.mpr hζ1)
  simp_rw [h1d]
  by_cases hk : k₁ = k₂
  · subst hk
    simp
  · split_ifs
    have hex : ∃ j : Fin d, k₁ j ≠ k₂ j := Function.ne_iff.mp hk
    obtain ⟨j₀, hj₀⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ j₀)
    split_ifs with h1
    · exact absurd h1 hj₀
    · rfl

theorem conjTranspose_dftMatrix_mul_dftMatrix (d N : ℕ) [NeZero N] :
    (dftMatrix d N)ᴴ * dftMatrix d N = 1 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hscale :
      star ((N : ℂ) ^ (-(d : ℂ) / 2)) * ((N : ℂ) ^ (-(d : ℂ) / 2)) * (N : ℂ) ^ d = 1 := by
    have hreal : ((N : ℂ) ^ (-(d : ℂ) / 2)) = (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg N)]
      push_cast
      rfl
    rw [hreal, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.rpow_add
      (Nat.cast_pos.mpr (NeZero.pos N))]
    have hhalf : -(d : ℝ) / 2 + -(d : ℝ) / 2 = -(d : ℝ) := by ring
    rw [hhalf, Real.rpow_neg (Nat.cast_nonneg N), Real.rpow_natCast, Complex.ofReal_inv,
      Complex.ofReal_pow, Complex.ofReal_natCast, inv_mul_cancel₀ (pow_ne_zero d hN0)]
  ext k₁ k₂
  rw [Matrix.mul_apply]
  have hent : ∀ x : TorusVertex d N,
      (dftMatrix d N)ᴴ k₁ x * dftMatrix d N x k₂ =
        (star ((N : ℂ) ^ (-(d : ℂ) / 2)) * ((N : ℂ) ^ (-(d : ℂ) / 2))) *
          (star (torusChar d N x k₁) * torusChar d N x k₂) := by
    intro x
    simp only [Matrix.conjTranspose_apply, dftMatrix, Matrix.of_apply, torusChar, star_mul']
    ring
  simp_rw [hent, ← Finset.mul_sum, sum_torusChar_star_mul_torusChar]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [↓reduceIte, Matrix.one_apply_eq]
    exact hscale
  · simp [hk]

theorem dftMatrix_mul_conjTranspose_dftMatrix (d N : ℕ) [NeZero N] :
    dftMatrix d N * (dftMatrix d N)ᴴ = 1 := by
  let e : (Fin d → Fin N) ≃ TorusVertex d N :=
    Equiv.piCongrRight fun (_ : Fin d) => (ZMod.finEquiv N).toEquiv
  have hleft :
      (dftMatrix d N).submatrix id e.symm * ((dftMatrix d N).submatrix id e.symm)ᴴ = 1 := by
    have h1 :
        ((dftMatrix d N).submatrix id e.symm)ᴴ * (dftMatrix d N).submatrix id e.symm = 1 := by
      ext a b
      rw [Matrix.mul_apply]
      have h :=
        congrFun (congrFun (conjTranspose_dftMatrix_mul_dftMatrix d N) (e.symm a)) (e.symm b)
      rw [Matrix.mul_apply] at h
      simpa [Matrix.submatrix_apply, Matrix.one_apply, e.symm.injective.eq_iff] using h
    exact mul_eq_one_comm.mp h1
  ext x y
  have h := congrFun (congrFun hleft x) y
  rw [Matrix.mul_apply] at h
  rw [Matrix.mul_apply, ← Equiv.sum_comp e.symm]
  simpa [Matrix.submatrix_apply] using h

theorem conjTranspose_dftMatrix_mul_shiftInv_mul_dftMatrix (d N : ℕ) [NeZero N] (j : Fin d) :
    (dftMatrix d N)ᴴ * shiftInvMatrix d N j * dftMatrix d N =
      Matrix.diagonal (fun k => Complex.exp (Complex.I * (fourierFreq d N k j : ℂ))) := by
  ext k₁ k₂
  rw [Matrix.mul_apply]
  have hrow : ∀ x : TorusVertex d N,
      ((dftMatrix d N)ᴴ * shiftInvMatrix d N j) k₁ x =
        (dftMatrix d N)ᴴ k₁ (x - torusBasisVec d N j) := by
    intro x
    rw [Matrix.mul_apply, Finset.sum_eq_single (x - torusBasisVec d N j)]
    · simp [sub_add_cancel]
    · intro z _ hz
      have hne : x ≠ z + torusBasisVec d N j := fun h => hz (eq_sub_of_add_eq h.symm)
      simp [hne]
    · intro hx
      exact absurd (Finset.mem_univ _) hx
  simp_rw [hrow]
  rw [← Equiv.sum_comp (Equiv.addRight (torusBasisVec d N j))]
  dsimp only [Equiv.coe_addRight]
  have hshift : ∀ x : TorusVertex d N,
      (dftMatrix d N)ᴴ k₁ (x + torusBasisVec d N j - torusBasisVec d N j) *
        dftMatrix d N (x + torusBasisVec d N j) k₂ =
      Complex.exp (Complex.I * (fourierFreq d N k₂ j : ℂ)) *
        ((dftMatrix d N)ᴴ k₁ x * dftMatrix d N x k₂) := by
    intro x
    rw [add_sub_cancel_right]
    dsimp only [dftMatrix, Matrix.of_apply]
    change star (((N : ℂ) ^ (-(d : ℂ) / 2)) * torusChar d N x k₁) *
      (((N : ℂ) ^ (-(d : ℂ) / 2)) * torusChar d N (x + torusBasisVec d N j) k₂) =
      Complex.exp (Complex.I * (fourierFreq d N k₂ j : ℂ)) *
        (star (((N : ℂ) ^ (-(d : ℂ) / 2)) * torusChar d N x k₁) *
          (((N : ℂ) ^ (-(d : ℂ) / 2)) * torusChar d N x k₂))
    rw [torusChar_add_basis]
    ring
  simp_rw [hshift, ← Finset.mul_sum]
  have hunit := congrFun (congrFun (conjTranspose_dftMatrix_mul_dftMatrix d N) k₁) k₂
  rw [Matrix.mul_apply] at hunit
  rw [hunit]
  by_cases hk : k₁ = k₂
  · subst hk
    simp
  · simp [hk]

theorem conjTranspose_dftMatrix_mul_shift_mul_dftMatrix (d N : ℕ) [NeZero N] (j : Fin d) :
    (dftMatrix d N)ᴴ * shiftMatrix d N j * dftMatrix d N =
      Matrix.diagonal (fun k => Complex.exp (-Complex.I * (fourierFreq d N k j : ℂ))) := by
  ext k₁ k₂
  rw [Matrix.mul_apply]
  have hrow : ∀ x : TorusVertex d N,
      ((dftMatrix d N)ᴴ * shiftMatrix d N j) k₁ x =
        (dftMatrix d N)ᴴ k₁ (x + torusBasisVec d N j) := by
    intro x
    rw [Matrix.mul_apply, Finset.sum_eq_single (x + torusBasisVec d N j)]
    · simp
    · intro z _ hz
      have hne : x ≠ z - torusBasisVec d N j := fun h => hz (eq_add_of_sub_eq h.symm)
      simp [hne]
    · intro hx
      exact absurd (Finset.mem_univ _) hx
  simp_rw [hrow]
  rw [← Equiv.sum_comp (Equiv.subRight (torusBasisVec d N j))]
  simp only [Equiv.subRight_apply]
  have hshift : ∀ x : TorusVertex d N,
      (dftMatrix d N)ᴴ k₁ (x - torusBasisVec d N j + torusBasisVec d N j) *
        dftMatrix d N (x - torusBasisVec d N j) k₂ =
      Complex.exp (-Complex.I * (fourierFreq d N k₂ j : ℂ)) *
        ((dftMatrix d N)ᴴ k₁ x * dftMatrix d N x k₂) := by
    intro x
    rw [sub_add_cancel]
    dsimp only [dftMatrix, Matrix.of_apply]
    change star (((N : ℂ) ^ (-(d : ℂ) / 2)) * torusChar d N x k₁) *
      (((N : ℂ) ^ (-(d : ℂ) / 2)) * torusChar d N (x - torusBasisVec d N j) k₂) =
      Complex.exp (-Complex.I * (fourierFreq d N k₂ j : ℂ)) *
        (star (((N : ℂ) ^ (-(d : ℂ) / 2)) * torusChar d N x k₁) *
          (((N : ℂ) ^ (-(d : ℂ) / 2)) * torusChar d N x k₂))
    rw [torusChar_sub_basis]
    ring
  simp_rw [hshift, ← Finset.mul_sum]
  have hunit := congrFun (congrFun (conjTranspose_dftMatrix_mul_dftMatrix d N) k₁) k₂
  rw [Matrix.mul_apply] at hunit
  rw [hunit]
  by_cases hk : k₁ = k₂
  · subst hk
    simp
  · simp [hk]

/-- Full unitary Fourier transform matrix mapping `Fin (2 * d) × (Fin d → Fin N)` to
`TorusVertex d N × Fin (2 * d)` so block diagonalization aligns with `Matrix.blockDiagonal`. -/
noncomputable def walkFourierTransform (d N : ℕ) :
    Matrix (TorusVertex d N × Fin (2 * d)) (Fin (2 * d) × (Fin d → Fin N)) ℂ :=
  Matrix.of fun xa bk =>
    dftMatrix d N xa.1 bk.2 * (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) xa.2 bk.1

theorem conjTranspose_walkFourierTransform_mul (d N : ℕ) [NeZero N] :
    (walkFourierTransform d N)ᴴ * walkFourierTransform d N = 1 := by
  ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ x : TorusVertex d N,
      ∑ c : Fin (2 * d),
        (walkFourierTransform d N)ᴴ ⟨a₁, k₁⟩ ⟨x, c⟩ * walkFourierTransform d N ⟨x, c⟩ ⟨a₂, k₂⟩ =
      (dftMatrix d N)ᴴ k₁ x * dftMatrix d N x k₂ *
        (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) a₁ a₂ := by
    intro x
    rw [Finset.sum_eq_single a₁]
    · by_cases ha : a₁ = a₂
      · subst ha; simp [walkFourierTransform]
      · simp [walkFourierTransform, ha]
    · intro c _ hc
      simp [walkFourierTransform, Matrix.one_apply, hc]
    · intro ha
      exact absurd (Finset.mem_univ _) ha
  simp_rw [hinner, ← Finset.sum_mul]
  have hunit := congrFun (congrFun (conjTranspose_dftMatrix_mul_dftMatrix d N) k₁) k₂
  rw [Matrix.mul_apply] at hunit
  rw [hunit]
  by_cases hk : k₁ = k₂
  · subst hk
    by_cases ha : a₁ = a₂ <;> simp [ha, Matrix.one_apply]
  · simp [hk]

theorem walkFourierTransform_mul_conjTranspose (d N : ℕ) [NeZero N] :
    walkFourierTransform d N * (walkFourierTransform d N)ᴴ = 1 := by
  ext ⟨x₁, a₁⟩ ⟨x₂, a₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 : ∀ m n : Fin (2 * d),
      star ((1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) m n) =
        (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) n m := by
    intro m n
    by_cases hmn : m = n
    · subst hmn; simp
    · simp [hmn, Ne.symm hmn]
  have hinner : ∀ c : Fin (2 * d),
      ∑ k : Fin d → Fin N,
        walkFourierTransform d N ⟨x₁, a₁⟩ ⟨c, k⟩ * (walkFourierTransform d N)ᴴ ⟨c, k⟩ ⟨x₂, a₂⟩ =
      (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) a₁ c *
        (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) c a₂ *
        (dftMatrix d N * (dftMatrix d N)ᴴ) x₁ x₂ := by
    intro c
    rw [Matrix.mul_apply]
    simp only [walkFourierTransform, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', h1]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hinner]
  rw [Finset.sum_eq_single a₁]
  · have hunit := congrFun (congrFun (dftMatrix_mul_conjTranspose_dftMatrix d N) x₁) x₂
    rw [hunit]
    by_cases ha : a₁ = a₂
    · subst ha
      by_cases hx : x₁ = x₂ <;> simp [hx, Matrix.one_apply]
    · simp [ha]
  · intro c _ hc
    simp [Matrix.one_apply, Ne.symm hc]
  · intro ha
    exact absurd (Finset.mem_univ _) ha

private theorem conjTranspose_walkFourierTransform_mul_kronecker (d N : ℕ) [NeZero N]
    (S : Matrix (TorusVertex d N) (TorusVertex d N) ℂ)
    (B : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (c : (Fin d → Fin N) → ℂ)
    (hS : (dftMatrix d N)ᴴ * S * dftMatrix d N = Matrix.diagonal c) :
    (walkFourierTransform d N)ᴴ * (S ⊗ₖ B) * walkFourierTransform d N =
      Matrix.blockDiagonal (fun k => c k • B) := by
  ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 : ∀ y : TorusVertex d N, ∀ d' : Fin (2 * d),
      ((walkFourierTransform d N)ᴴ * (S ⊗ₖ B)) ⟨a₁, k₁⟩ ⟨y, d'⟩ =
        ((dftMatrix d N)ᴴ * S) k₁ y * B a₁ d' := by
    intro y d'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have h2 : ∀ x : TorusVertex d N,
        ∑ c' : Fin (2 * d),
          (walkFourierTransform d N)ᴴ ⟨a₁, k₁⟩ ⟨x, c'⟩ * (S ⊗ₖ B) ⟨x, c'⟩ ⟨y, d'⟩ =
        (dftMatrix d N)ᴴ k₁ x * S x y * B a₁ d' := by
      intro x
      rw [Finset.sum_eq_single a₁]
      · simp [walkFourierTransform, Matrix.kroneckerMap_apply, mul_assoc]
      · intro c' _ hc'
        simp [walkFourierTransform, Matrix.one_apply, hc']
      · intro ha
        exact absurd (Finset.mem_univ _) ha
    simp_rw [h2, ← Finset.sum_mul, Matrix.mul_apply]
  simp_rw [h1]
  have h3 : ∀ y : TorusVertex d N,
      ∑ d' : Fin (2 * d),
        ((dftMatrix d N)ᴴ * S) k₁ y * B a₁ d' * walkFourierTransform d N ⟨y, d'⟩ ⟨a₂, k₂⟩ =
      ((dftMatrix d N)ᴴ * S) k₁ y * dftMatrix d N y k₂ * B a₁ a₂ := by
    intro y
    rw [Finset.sum_eq_single a₂]
    · simp [walkFourierTransform]
      ring
    · intro d' _ hd'
      simp [walkFourierTransform, Matrix.one_apply, hd']
    · intro ha
      exact absurd (Finset.mem_univ _) ha
  simp_rw [h3, ← Finset.sum_mul]
  have hdiag := congrFun (congrFun hS k₁) k₂
  rw [Matrix.mul_apply] at hdiag
  rw [hdiag, Matrix.diagonal_apply, Matrix.blockDiagonal_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    simp
  · simp [hk]

theorem conjTranspose_mul_walkTransitionMatrix_mul (d N : ℕ) [NeZero N]
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) :
    (walkFourierTransform d N)ᴴ * walkTransitionMatrix d N A * walkFourierTransform d N =
      Matrix.blockDiagonal (fun k => fourierWalkBlock d A (fourierFreq d N k)) := by
  have hsum :
      (walkFourierTransform d N)ᴴ * walkTransitionMatrix d N A * walkFourierTransform d N =
      ∑ j : Fin d,
        (Matrix.blockDiagonal
            (fun k => Complex.exp (Complex.I * (fourierFreq d N k j : ℂ)) •
              (coinProj d (evenCoinIdx d j) * A)) +
          Matrix.blockDiagonal
            (fun k => Complex.exp (-Complex.I * (fourierFreq d N k j : ℂ)) •
              (coinProj d (oddCoinIdx d j) * A))) := by
    simp only [walkTransitionMatrix, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_add, Matrix.add_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_walkFourierTransform_mul_kronecker d N
          (shiftInvMatrix d N j) (coinProj d (evenCoinIdx d j) * A) _
          (conjTranspose_dftMatrix_mul_shiftInv_mul_dftMatrix d N j),
        conjTranspose_walkFourierTransform_mul_kronecker d N
          (shiftMatrix d N j) (coinProj d (oddCoinIdx d j) * A) _
          (conjTranspose_dftMatrix_mul_shift_mul_dftMatrix d N j)]
  rw [hsum]
  ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.blockDiagonal_apply, fourierWalkBlock]
  by_cases hk : k₁ = k₂
  · subst hk
    simp
  · simp [hk]

theorem conjTranspose_mul_walkCharMatrix_mul (d N : ℕ) [NeZero N]
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ) :
    (walkFourierTransform d N)ᴴ * walkCharMatrix d N A u * walkFourierTransform d N =
      Matrix.blockDiagonal (fun k => fourierCharMatrix d A (fourierFreq d N k) u) := by
  unfold walkCharMatrix
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, conjTranspose_walkFourierTransform_mul,
    Matrix.mul_smul, Matrix.smul_mul, conjTranspose_mul_walkTransitionMatrix_mul]
  ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.blockDiagonal_apply, fourierCharMatrix,
    Matrix.one_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    by_cases ha : a₁ = a₂ <;> simp [ha]
  · simp [hk]

/-- If $A$ is a unitary quantum walk coin, then the full walk transition matrix $M_A$ on $T^d_N$
is also unitary. -/
theorem isQuantumWalkCoin_walkTransitionMatrix (d N : ℕ) [NeZero N]
    {A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ} (hA : IsQuantumWalkCoin d A) :
    walkTransitionMatrix d N A ∈ Matrix.unitaryGroup (TorusVertex d N × Fin (2 * d)) ℂ := by
  let U := walkFourierTransform d N
  let D := Matrix.blockDiagonal (fun k => fourierWalkBlock d A (fourierFreq d N k))
  have hconj : Uᴴ * walkTransitionMatrix d N A * U = D :=
    conjTranspose_mul_walkTransitionMatrix_mul d N A
  have hM : walkTransitionMatrix d N A = U * D * Uᴴ := by
    calc walkTransitionMatrix d N A
        = (U * Uᴴ) * walkTransitionMatrix d N A * (U * Uᴴ) := by
          rw [walkFourierTransform_mul_conjTranspose, one_mul, mul_one]
      _ = U * (Uᴴ * walkTransitionMatrix d N A * U) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * D * Uᴴ := by rw [hconj]
  have hD : D * star D = 1 ∧ star D * D = 1 := by
    constructor
    · ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
      rw [Matrix.mul_apply]
      by_cases hk : k₁ = k₂
      · subst hk
        rw [Fintype.sum_prod_type]
        have hcol : ∀ c : Fin (2 * d),
            ∑ k : Fin d → Fin N, D ⟨a₁, k₁⟩ ⟨c, k⟩ * (star D) ⟨c, k⟩ ⟨a₂, k₁⟩ =
              fourierWalkBlock d A (fourierFreq d N k₁) a₁ c *
                star (fourierWalkBlock d A (fourierFreq d N k₁)) c a₂ := by
          intro c
          rw [Finset.sum_eq_single k₁]
          · simp [D, Matrix.blockDiagonal_apply]
          · intro k _ hkne
            simp [D, Matrix.blockDiagonal_apply, Ne.symm hkne]
          · intro hkmem
            exact absurd (Finset.mem_univ _) hkmem
        simp_rw [hcol]
        have hu := Matrix.mem_unitaryGroup_iff.mp
          (isQuantumWalkCoin_fourierWalkBlock hA (fourierFreq d N k₁))
        have h := congrFun (congrFun hu a₁) a₂
        rw [Matrix.mul_apply] at h
        simpa [Matrix.one_apply] using h
      · rw [Matrix.one_apply_ne (by simp [hk])]
        apply Finset.sum_eq_zero
        intro ⟨c, k⟩ _
        by_cases h1 : k₁ = k
        · subst h1
          simp [D, Matrix.star_apply, Matrix.blockDiagonal_apply, Ne.symm hk]
        · simp [D, Matrix.blockDiagonal_apply, h1]
    · ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
      rw [Matrix.mul_apply]
      by_cases hk : k₁ = k₂
      · subst hk
        rw [Fintype.sum_prod_type]
        have hcol : ∀ c : Fin (2 * d),
            ∑ k : Fin d → Fin N, (star D) ⟨a₁, k₁⟩ ⟨c, k⟩ * D ⟨c, k⟩ ⟨a₂, k₁⟩ =
              star (fourierWalkBlock d A (fourierFreq d N k₁)) a₁ c *
                fourierWalkBlock d A (fourierFreq d N k₁) c a₂ := by
          intro c
          rw [Finset.sum_eq_single k₁]
          · simp [D, Matrix.blockDiagonal_apply]
          · intro k _ hkne
            simp [D, Matrix.star_apply, Matrix.blockDiagonal_apply, hkne]
          · intro hkmem
            exact absurd (Finset.mem_univ _) hkmem
        simp_rw [hcol]
        have hu := Matrix.mem_unitaryGroup_iff'.mp
          (isQuantumWalkCoin_fourierWalkBlock hA (fourierFreq d N k₁))
        have h := congrFun (congrFun hu a₁) a₂
        rw [Matrix.mul_apply] at h
        simpa [Matrix.one_apply] using h
      · rw [Matrix.one_apply_ne (by simp [hk])]
        apply Finset.sum_eq_zero
        intro ⟨c, k⟩ _
        by_cases h1 : k = k₁
        · subst h1
          simp [D, Matrix.star_apply, Matrix.blockDiagonal_apply, hk]
        · simp [D, Matrix.star_apply, Matrix.blockDiagonal_apply, h1]
  rw [Matrix.mem_unitaryGroup_iff, hM]
  simp only [U, D, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hD1 :
      (Matrix.blockDiagonal fun k => fourierWalkBlock d A (fourierFreq d N k)) *
        (Matrix.blockDiagonal fun k => fourierWalkBlock d A (fourierFreq d N k))ᴴ = 1 :=
    hD.1
  rw [← Matrix.mul_assoc (walkFourierTransform d N)ᴴ, conjTranspose_walkFourierTransform_mul,
    Matrix.one_mul, ← Matrix.mul_assoc (Matrix.blockDiagonal _), hD1, Matrix.one_mul,
    walkFourierTransform_mul_conjTranspose]

/-- Unitary Fourier block diagonalization of the walk characteristic determinant:
$$\det(I_{2d N^d} - u M_A) = \prod_{k \in (\mathrm{Fin}\, N)^d} \det F(\tilde{k}, u).$$ -/
theorem det_walkCharMatrix_eq_prod (d N : ℕ) [NeZero N]
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ) :
    (walkCharMatrix d N A u).det =
      ∏ k : Fin d → Fin N, (fourierCharMatrix d A (fourierFreq d N k) u).det := by
  let e : Fin (2 * d) × (Fin d → Fin N) ≃ TorusVertex d N × Fin (2 * d) :=
    (Equiv.prodComm (Fin (2 * d)) (Fin d → Fin N)).trans
      ((Equiv.piCongrRight fun (_ : Fin d) => (ZMod.finEquiv N).toEquiv).prodCongr
        (Equiv.refl _))
  let U : Matrix (TorusVertex d N × Fin (2 * d)) (TorusVertex d N × Fin (2 * d)) ℂ :=
    (walkFourierTransform d N).submatrix id e.symm
  have hUU : U * Uᴴ = 1 := by
    ext x y
    have h := congrFun (congrFun (walkFourierTransform_mul_conjTranspose d N) x) y
    rw [Matrix.mul_apply] at h
    rw [Matrix.mul_apply]
    simp only [U, Matrix.submatrix_apply, Matrix.conjTranspose_apply, id_eq]
    rw [Equiv.sum_comp e.symm fun j =>
      walkFourierTransform d N x j * star (walkFourierTransform d N y j)]
    exact h
  have hconj : Uᴴ * walkCharMatrix d N A u * U =
      (Matrix.blockDiagonal (fun k => fourierCharMatrix d A (fourierFreq d N k) u)).submatrix
        e.symm e.symm := by
    ext a b
    have h := congrFun (congrFun (conjTranspose_mul_walkCharMatrix_mul d N A u) (e.symm a))
      (e.symm b)
    simpa [U, Matrix.mul_apply, Matrix.submatrix_apply] using h
  have hdet_eq : (walkCharMatrix d N A u).det =
      (Uᴴ * walkCharMatrix d N A u * U).det := by
    calc (walkCharMatrix d N A u).det
        = (walkCharMatrix d N A u * (U * Uᴴ)).det := by rw [hUU, mul_one]
      _ = (walkCharMatrix d N A u * U * Uᴴ).det := by rw [Matrix.mul_assoc]
      _ = (Uᴴ * (walkCharMatrix d N A u * U)).det := by rw [Matrix.det_mul_comm]
      _ = (Uᴴ * walkCharMatrix d N A u * U).det := by rw [Matrix.mul_assoc]
  rw [hdet_eq, hconj, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]

/-! ### Section D: Finite-$N$ Walk/Zeta Correspondence (Theorem 2) and Branch-Cut Guard -/

/-- Unguarded principal-logarithm formula
$-\frac{1}{N^d} \sum_{k \in (\mathrm{Fin}\, N)^d} \log \det F(\tilde{k}, u)$
written in the finite-$N$ logarithmic statement of the paper. -/
noncomputable def unguardedLogZetaInv (d N : ℕ)
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ) : ℂ :=
  -((1 : ℂ) / (N : ℂ) ^ d) *
    ∑ k : Fin d → Fin N, Complex.log (fourierCharMatrix d A (fourierFreq d N k) u).det

/-- The $2 \times 2$ Hadamard quantum walk coin
$H = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$. -/
noncomputable def hadamardCoin : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of ![![1, 1], ![1, -1]]

theorem hadamardCoin_isQuantumWalkCoin : IsQuantumWalkCoin 1 hadamardCoin := by
  rw [isQuantumWalkCoin_def, Matrix.mem_unitaryGroup_iff]
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow]
    congr 1
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← sq, hsq]
  have hhalf : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardCoin, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, hsq2, hhalf]

private theorem fourierCharMatrix_one_det (A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ)
    (w : Fin 1 → ℝ) (u : ℂ) :
    (fourierCharMatrix 1 A w u).det =
      (1 - u * Complex.exp (Complex.I * (w 0 : ℂ)) * A 0 0) *
          (1 - u * Complex.exp (-Complex.I * (w 0 : ℂ)) * A 1 1) -
        (u * Complex.exp (Complex.I * (w 0 : ℂ)) * A 0 1) *
          (u * Complex.exp (-Complex.I * (w 0 : ℂ)) * A 1 0) := by
  rw [Matrix.det_fin_two]
  simp only [fourierCharMatrix, fourierWalkBlock, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.add_apply, coinProj_mul_apply]
  have he0 : evenCoinIdx 1 0 = 0 := rfl
  have ho0 : oddCoinIdx 1 0 = 1 := rfl
  rw [he0, ho0]
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte, one_ne_zero]
  ring

/-- **Spectral-pole domain witness**: on $T^1_1$ ($d = 1, N = 1$) with the unitary Hadamard coin
$H$ and $u = 1$, $\det(I_2 - u M_H) = 0$ so $\overline{\zeta}(H, T^1_1, 1)^{-1} = 0$ lies on the
singular locus where $\log \det F$ is classically undefined (and totalized `Complex.log 0 = 0`
gives $\exp(0) = 1 \neq 0$). -/
theorem erratum1_zero_det_counterexample :
    IsQuantumWalkCoin 1 hadamardCoin ∧
      (walkCharMatrix 1 1 hadamardCoin 1).det = 0 ∧
      walkZetaInv 1 1 hadamardCoin 1 = 0 ∧
      Complex.exp (-unguardedLogZetaInv 1 1 hadamardCoin 1) = 1 ∧
      walkZetaInv 1 1 hadamardCoin 1 ≠
        Complex.exp (-unguardedLogZetaInv 1 1 hadamardCoin 1) := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow]
    congr 1
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hmode : ∀ k : Fin 1 → Fin 1,
      (fourierCharMatrix 1 hadamardCoin (fourierFreq 1 1 k) 1).det = 0 := by
    intro k
    have hk0 : k 0 = 0 := Subsingleton.elim _ _
    have hfreq : fourierFreq 1 1 k 0 = 0 := by
      simp [fourierFreq, hk0]
    rw [fourierCharMatrix_one_det, hfreq]
    simp only [hadamardCoin, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      Fin.isValue, one_mul, smul_eq_mul]
    calc _ = 1 - 2 * ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 := by ring
      _ = 1 - 2 * (2 : ℂ)⁻¹ := by rw [hsq]
      _ = 0 := by norm_num
  have hdet : (walkCharMatrix 1 1 hadamardCoin 1).det = 0 := by
    rw [det_walkCharMatrix_eq_prod]
    simp [hmode]
  have hzeta : walkZetaInv 1 1 hadamardCoin 1 = 0 := by
    rw [walkZetaInv, hdet]
    norm_num
  have hexp : Complex.exp (-unguardedLogZetaInv 1 1 hadamardCoin 1) = 1 := by
    simp [unguardedLogZetaInv, hmode]
  refine ⟨hadamardCoin_isQuantumWalkCoin, hdet, hzeta, hexp, ?_⟩
  rw [hzeta, hexp]
  exact zero_ne_one

/-- Diagonal unitary quantum walk coin $A = i I_2$ on $\mathbb{C}^2$. -/
def diagICoin : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![Complex.I, 0], ![0, Complex.I]]

theorem diagICoin_isQuantumWalkCoin : IsQuantumWalkCoin 1 diagICoin := by
  rw [isQuantumWalkCoin_def, Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagICoin, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

/-- **Erratum 1 counterexample (principal-branch monodromy)**: on $T^1_2$ ($d = 1, N = 2$) with
the unitary coin $A = i I_2$ and $u = 1 - i$, $\det(I_4 - u M_A) = -3 - 4i \neq 0$ and every
mode factor $\det F(\tilde{k}, u)$ is nonzero, yet the principal arguments sum to
$\pi + \arg(3 + 4i) > \pi$, so $\exp(-\mathrm{unguardedLogZetaInv}) = -\overline{\zeta}^{-1}
\neq \overline{\zeta}^{-1}$. -/
theorem erratum1_branch_cut_counterexample :
    IsQuantumWalkCoin 1 diagICoin ∧
      (walkCharMatrix 1 2 diagICoin (1 - Complex.I)).det = -3 - 4 * Complex.I ∧
      (∀ k : Fin 1 → Fin 2,
        (fourierCharMatrix 1 diagICoin (fourierFreq 1 2 k) (1 - Complex.I)).det ≠ 0) ∧
      Complex.exp (-unguardedLogZetaInv 1 2 diagICoin (1 - Complex.I)) =
        -walkZetaInv 1 2 diagICoin (1 - Complex.I) ∧
      walkZetaInv 1 2 diagICoin (1 - Complex.I) ≠
        Complex.exp (-unguardedLogZetaInv 1 2 diagICoin (1 - Complex.I)) := by
  let k₀ : Fin 1 → Fin 2 := fun _ => 0
  let k₁ : Fin 1 → Fin 2 := fun _ => 1
  have hk₀ : (fourierCharMatrix 1 diagICoin (fourierFreq 1 2 k₀) (1 - Complex.I)).det = -1 := by
    have hfreq₀ : fourierFreq 1 2 k₀ 0 = 0 := by
      simp [k₀, fourierFreq]
    rw [fourierCharMatrix_one_det, hfreq₀]
    simp only [diagICoin, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Fin.isValue, sub_zero]
    ring_nf
    norm_num
    ring
  have hk₁ :
      (fourierCharMatrix 1 diagICoin (fourierFreq 1 2 k₁) (1 - Complex.I)).det =
        3 + 4 * Complex.I := by
    have hfreq : (fourierFreq 1 2 k₁ 0 : ℂ) = Real.pi := by
      simp only [k₁, fourierFreq, Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
      push_cast
      field_simp
    have hexp1 : Complex.exp (Complex.I * (fourierFreq 1 2 k₁ 0 : ℂ)) = -1 := by
      rw [hfreq, mul_comm]
      exact Complex.exp_pi_mul_I
    have hexp2 : Complex.exp (-Complex.I * (fourierFreq 1 2 k₁ 0 : ℂ)) = -1 := by
      rw [hfreq, show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [fourierCharMatrix_one_det, hexp1, hexp2]
    simp only [diagICoin, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, mul_zero, sub_zero]
    ring_nf
    norm_num
    ring
  have hsum_fn : ∀ f : (Fin 1 → Fin 2) → ℂ, (∑ k : Fin 1 → Fin 2, f k) = f k₀ + f k₁ := by
    intro f
    rw [← Equiv.sum_comp (Equiv.piUnique fun _ : Fin 1 => Fin 2).symm, Fin.sum_univ_two]
    rfl
  have hprod_fn : ∀ f : (Fin 1 → Fin 2) → ℂ, (∏ k : Fin 1 → Fin 2, f k) = f k₀ * f k₁ := by
    intro f
    rw [← Equiv.prod_comp (Equiv.piUnique fun _ : Fin 1 => Fin 2).symm, Fin.prod_univ_two]
    rfl
  have hdet : (walkCharMatrix 1 2 diagICoin (1 - Complex.I)).det = -3 - 4 * Complex.I := by
    rw [det_walkCharMatrix_eq_prod, hprod_fn, hk₀, hk₁]
    ring
  have hne_all : ∀ k : Fin 1 → Fin 2,
      (fourierCharMatrix 1 diagICoin (fourierFreq 1 2 k) (1 - Complex.I)).det ≠ 0 := by
    intro k
    have hk_eq : k = k₀ ∨ k = k₁ := by
      have hv2 : (k 0).1 = 0 ∨ (k 0).1 = 1 := by omega
      rcases hv2 with h0 | h1
      · left; ext i; fin_cases i; exact h0
      · right; ext i; fin_cases i; exact h1
    rcases hk_eq with rfl | rfl
    · rw [hk₀]; norm_num
    · rw [hk₁]; intro h; have := congrArg Complex.re h; norm_num at this
  have hlog_neg :
      Complex.log (-3 - 4 * Complex.I) =
        Complex.log (3 + 4 * Complex.I) - Real.pi * Complex.I := by
    have hrew : (-3 - 4 * Complex.I : ℂ) = -(3 + 4 * Complex.I) := by ring
    have him : 0 < (3 + 4 * Complex.I : ℂ).im := by norm_num
    rw [hrew, Complex.log, Complex.log, norm_neg,
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]
    push_cast
    ring
  have hexp_eq :
      Complex.exp (-unguardedLogZetaInv 1 2 diagICoin (1 - Complex.I)) =
        -walkZetaInv 1 2 diagICoin (1 - Complex.I) := by
    have hdet_ne : (-3 - 4 * Complex.I : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    rw [walkZetaInv, hdet, Complex.cpow_def_of_ne_zero hdet_ne, hlog_neg]
    simp only [unguardedLogZetaInv, hsum_fn, hk₀, hk₁, Complex.log_neg_one, pow_one,
      Nat.cast_ofNat]
    have hdiff :
        -(-((1 : ℂ) / 2) * ((Real.pi : ℂ) * Complex.I + Complex.log (3 + 4 * Complex.I))) =
          (Complex.log (3 + 4 * Complex.I) - (Real.pi : ℂ) * Complex.I) * ((1 : ℂ) / 2) +
            (Real.pi : ℂ) * Complex.I := by
      ring
    rw [hdiff, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have hzeta_ne : walkZetaInv 1 2 diagICoin (1 - Complex.I) ≠ 0 := by
    have hdet_ne : (-3 - 4 * Complex.I : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    rw [walkZetaInv, hdet, Complex.cpow_def_of_ne_zero hdet_ne]
    exact Complex.exp_ne_zero _
  refine ⟨diagICoin_isQuantumWalkCoin, hdet, hne_all, hexp_eq, ?_⟩
  rw [hexp_eq]
  intro h
  have : (2 : ℂ) * walkZetaInv 1 2 diagICoin (1 - Complex.I) = 0 := by
    calc (2 : ℂ) * walkZetaInv 1 2 diagICoin (1 - Complex.I)
        = walkZetaInv 1 2 diagICoin (1 - Complex.I) -
            (-walkZetaInv 1 2 diagICoin (1 - Complex.I)) := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp this with h2 | hz
  · norm_num at h2
  · exact hzeta_ne hz

/-- **Theorem 2 (Finite-$N$ Walk/Zeta Product Formula, unconditional)**:
$$\overline{\zeta}(A, T^d_N, u)^{-1} =
\left(\prod_{k \in (\mathrm{Fin}\, N)^d} \det F(\tilde{k}, u)\right)^{1/N^d}.$$ -/
theorem theorem2_finite_prod (d N : ℕ) [NeZero N]
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ) :
    walkZetaInv d N A u =
      (∏ k : Fin d → Fin N, (fourierCharMatrix d A (fourierFreq d N k) u).det) ^
        ((1 : ℂ) / (N : ℂ) ^ d) := by
  rw [walkZetaInv, det_walkCharMatrix_eq_prod]

/-- **Theorem 2 (Repaired Finite-$N$ Logarithm Formula)**: whenever every Fourier mode factor
$\det F(\tilde{k}, u)$ is nonzero and the sum of principal arguments lies in $(-\pi, \pi]$,
$$\overline{\zeta}(A, T^d_N, u)^{-1} =
\exp\!\left(\frac{1}{N^d} \sum_{k \in (\mathrm{Fin}\, N)^d} \log \det F(\tilde{k}, u)\right).$$ -/
theorem theorem2_finite_log_of_arg_sum (d N : ℕ) [NeZero N]
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ)
    (hne : ∀ k : Fin d → Fin N, (fourierCharMatrix d A (fourierFreq d N k) u).det ≠ 0)
    (harg :
      -Real.pi <
          ∑ k : Fin d → Fin N, Complex.arg (fourierCharMatrix d A (fourierFreq d N k) u).det ∧
        ∑ k : Fin d → Fin N, Complex.arg (fourierCharMatrix d A (fourierFreq d N k) u).det ≤
          Real.pi) :
    walkZetaInv d N A u = Complex.exp (-unguardedLogZetaInv d N A u) := by
  let f : (Fin d → Fin N) → ℂ := fun k => (fourierCharMatrix d A (fourierFreq d N k) u).det
  have hprod_ne : (∏ k : Fin d → Fin N, f k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => hne k
  have hexp_eq :
      Complex.exp (∑ k : Fin d → Fin N, Complex.log (f k)) =
        Complex.exp (Complex.log (∏ k : Fin d → Fin N, f k)) := by
    rw [Complex.exp_sum, Complex.exp_log hprod_ne]
    refine Finset.prod_congr rfl fun k _ => Complex.exp_log (hne k)
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  have him :
      (∑ k : Fin d → Fin N, Complex.arg (f k)) =
        Complex.arg (∏ k : Fin d → Fin N, f k) + (m : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hm
    simpa [Complex.im_sum, Complex.log_im] using h
  have harg_prod_gt : -Real.pi < Complex.arg (∏ k : Fin d → Fin N, f k) :=
    Complex.neg_pi_lt_arg _
  have harg_prod_le : Complex.arg (∏ k : Fin d → Fin N, f k) ≤ Real.pi :=
    Complex.arg_le_pi _
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm0 : m = 0 := by
    by_contra hne_m
    rcases lt_or_gt_of_ne hne_m with hlt | hgt
    · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith
  have hlog_sum :
      (∑ k : Fin d → Fin N, Complex.log (f k)) = Complex.log (∏ k : Fin d → Fin N, f k) := by
    rw [hm, hm0]
    simp
  rw [walkZetaInv, det_walkCharMatrix_eq_prod, Complex.cpow_def_of_ne_zero hprod_ne]
  simp only [unguardedLogZetaInv, neg_mul, neg_neg]
  congr 1
  change Complex.log (∏ k : Fin d → Fin N, f k) * ((1 : ℂ) / (N : ℂ) ^ d) =
    ((1 : ℂ) / (N : ℂ) ^ d) * ∑ k : Fin d → Fin N, Complex.log (f k)
  rw [hlog_sum, mul_comm]

/-- Corollary of Theorem 2 when every Fourier mode factor $\det F(\tilde{k}, u)$ is real and
strictly positive: each principal argument vanishes, so the principal-logarithm formula holds
for every torus size $N \ge 1$. -/
theorem theorem2_finite_log_of_real_re_pos (d N : ℕ) [NeZero N]
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ)
    (hpos : ∀ k : Fin d → Fin N,
      ((fourierCharMatrix d A (fourierFreq d N k) u).det).im = 0 ∧
        0 < ((fourierCharMatrix d A (fourierFreq d N k) u).det).re) :
    walkZetaInv d N A u = Complex.exp (-unguardedLogZetaInv d N A u) := by
  have hne : ∀ k : Fin d → Fin N, (fourierCharMatrix d A (fourierFreq d N k) u).det ≠ 0 := by
    intro k h0
    have := (hpos k).2
    rw [h0] at this
    simp at this
  have harg0 : ∀ k : Fin d → Fin N,
      Complex.arg (fourierCharMatrix d A (fourierFreq d N k) u).det = 0 := by
    intro k
    exact Complex.arg_eq_zero_iff.mpr ⟨(hpos k).2.le, (hpos k).1⟩
  refine theorem2_finite_log_of_arg_sum d N A u hne ?_
  simp only [harg0, Finset.sum_const_zero]
  exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩

end Papers.arxiv_2205_00457
