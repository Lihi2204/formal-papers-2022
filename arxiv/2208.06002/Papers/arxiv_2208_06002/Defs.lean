module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Awnon Bhowmik, Emon Hossain, Mahmudul
   Hasan, "A review of cryptosystems based on multi layer chaotic mappings", arXiv:2208.06002,
   https://arxiv.org/abs/2208.06002. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.Dynamics.CatMap

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Multi-Layer Chaotic Cryptosystems (`arXiv:2208.06002`)

Core mathematical definitions and basic structural API for the formalization of
Awnon Bhowmik, Emon Hossain, and Mahmudul Hasan,
*"A review of cryptosystems based on multi layer chaotic mappings"* (`arXiv:2208.06002`).

## Main definitions

- `Papers.arxiv_2208_06002.logisticMap`: the classical logistic map `x ↦ r * x * (1 - x)`
  (Section 3, eq. `eq:logistic_map`, `main.tex:93-96`).
- `Papers.arxiv_2208_06002.generalizedLogisticMap`: the piecewise generalized logistic map
  (Section 6.1.1, `main.tex:230-232`).
- `Papers.arxiv_2208_06002.arnoldCatMatrix`, `Papers.arxiv_2208_06002.arnoldCatMatrixInv`,
  `Papers.arxiv_2208_06002.genCatMatrix`, `Papers.arxiv_2208_06002.genCatMatrixInv`,
  `Papers.arxiv_2208_06002.fibMatrix`: integer matrices for Arnold's cat map, its inverse,
  the generalized cat map, and the Fibonacci recurrence (Sections 4 and 5.2.2).
- `Papers.arxiv_2208_06002.arnoldTorusMap`, `Papers.arxiv_2208_06002.arnoldFractMap`,
  `Papers.arxiv_2208_06002.genCatMapZMod`: continuous torus, fractional-part `[0, 1)^2`, and
  discrete `(ZMod M)` cat maps (Section 4, `main.tex:104-123`).
- `Papers.arxiv_2208_06002.arnoldMinPeriod`: Definition 1 (`main.tex:126-129`), the minimal
  period `m_N = Π_A(N)` of Arnold's discrete cat map modulo `N`.
- `Papers.arxiv_2208_06002.genCatMinPeriod`: the minimal period `Γ(N)` of the generalized
  cat map modulo `N` (Section 6.2.1, `main.tex:240-251`).
- `Papers.arxiv_2208_06002.fib`: Definition 2 (`main.tex:205-208`), the Fibonacci sequence
  (directly recalling Mathlib's `Nat.fib`).
- `Papers.arxiv_2208_06002.HexSecretKey`, `Papers.arxiv_2208_06002.encryptMatrix`,
  `Papers.arxiv_2208_06002.decryptMatrix`, `Papers.arxiv_2208_06002.shannonEntropyBase`,
  `Papers.arxiv_2208_06002.shannonEntropy`: secret key space, two-layer cat-map/XOR
  encryption-decryption, and Shannon entropy (reusing `Cslib.Probability.PMF.entropy`,
  Section 7, `main.tex:256-344`).
-/

public section

namespace Papers.arxiv_2208_06002

/-! ### Logistic and Generalized Logistic Maps (Sections 3 and 6.1.1) -/

/-- The classical logistic map `x ↦ r * x * (1 - x)`
(Section 3, eq. `eq:logistic_map`, `main.tex:93-96`). -/
def logisticMap (r x : ℝ) : ℝ := r * x * (1 - x)

/-- Evaluation formula for `logisticMap`. -/
theorem logisticMap_apply (r x : ℝ) : logisticMap r x = r * x * (1 - x) := by rfl

/-- The generalized logistic map (GLM) with parameters `p ∈ (0, 1)` and `q ∈ [0, 1]`
(Section 6.1.1, `main.tex:230-232`). -/
noncomputable def generalizedLogisticMap (p q x : ℝ) : ℝ :=
  if x ≤ p then -(q / p ^ 2) * (p - x) ^ 2 + q
  else -(q / (1 - p) ^ 2) * (p - x) ^ 2 + q

/-- Left branch of `generalizedLogisticMap` for `x ≤ p`. -/
theorem generalizedLogisticMap_of_le {p q x : ℝ} (hx : x ≤ p) :
    generalizedLogisticMap p q x = -(q / p ^ 2) * (p - x) ^ 2 + q := by
  simp [generalizedLogisticMap, hx]

/-- Right branch of `generalizedLogisticMap` for `p < x`. -/
theorem generalizedLogisticMap_of_gt {p q x : ℝ} (hx : p < x) :
    generalizedLogisticMap p q x = -(q / (1 - p) ^ 2) * (p - x) ^ 2 + q := by
  simp [generalizedLogisticMap, not_le.mpr hx]

/-! ### Matrices for Arnold's Cat Map, Generalized Cat Map, and Fibonacci Sequence -/

/-- The standard Arnold's cat map matrix `A = [[1, 1], [1, 2]]` over `ℤ`
(Section 4, `main.tex:101-108`). -/
def arnoldCatMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![1, 1], ![1, 2]]

/-- The inverse Arnold's cat map matrix `A⁻¹ = [[2, -1], [-1, 1]]` over `ℤ`
(Section 4, eq. `eq:arnold_inv`, `main.tex:111-114`). -/
def arnoldCatMatrixInv : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![2, -1], ![-1, 1]]

/-- The generalized cat map matrix `G_{a,b} = [[1, a], [b, 1 + a*b]]` over `ℤ`
(Section 4, eq. `gen_cat_map`, `main.tex:118-123`). -/
def genCatMatrix (a b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![1, a], ![b, 1 + a * b]]

/-- The inverse generalized cat map matrix `G_{a,b}⁻¹ = [[1 + a*b, -a], [-b, 1]]` over `ℤ`. -/
def genCatMatrixInv (a b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![1 + a * b, -a], ![-b, 1]]

/-- The Fibonacci matrix `F = [[0, 1], [1, 1]]` over `ℤ`
(Section 5.2.2, `main.tex:212`). -/
def fibMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![0, 1], ![1, 1]]

/-- Coordinate swap matrix `[[0, 1], [1, 0]]` witnessing conjugacy between `arnoldCatMatrix` and
`TauCeti.catMap = [[2, 1], [1, 1]]`. -/
def swapMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![0, 1], ![1, 0]]

@[simp]
theorem arnoldCatMatrix_00 : arnoldCatMatrix 0 0 = 1 := by rfl

@[simp]
theorem arnoldCatMatrix_01 : arnoldCatMatrix 0 1 = 1 := by rfl

@[simp]
theorem arnoldCatMatrix_10 : arnoldCatMatrix 1 0 = 1 := by rfl

@[simp]
theorem arnoldCatMatrix_11 : arnoldCatMatrix 1 1 = 2 := by rfl

@[simp]
theorem arnoldCatMatrixInv_00 : arnoldCatMatrixInv 0 0 = 2 := by rfl

@[simp]
theorem arnoldCatMatrixInv_01 : arnoldCatMatrixInv 0 1 = -1 := by rfl

@[simp]
theorem arnoldCatMatrixInv_10 : arnoldCatMatrixInv 1 0 = -1 := by rfl

@[simp]
theorem arnoldCatMatrixInv_11 : arnoldCatMatrixInv 1 1 = 1 := by rfl

@[simp]
theorem genCatMatrix_00 (a b : ℤ) : genCatMatrix a b 0 0 = 1 := by rfl

@[simp]
theorem genCatMatrix_01 (a b : ℤ) : genCatMatrix a b 0 1 = a := by rfl

@[simp]
theorem genCatMatrix_10 (a b : ℤ) : genCatMatrix a b 1 0 = b := by rfl

@[simp]
theorem genCatMatrix_11 (a b : ℤ) : genCatMatrix a b 1 1 = 1 + a * b := by rfl

@[simp]
theorem genCatMatrixInv_00 (a b : ℤ) : genCatMatrixInv a b 0 0 = 1 + a * b := by rfl

@[simp]
theorem genCatMatrixInv_01 (a b : ℤ) : genCatMatrixInv a b 0 1 = -a := by rfl

@[simp]
theorem genCatMatrixInv_10 (a b : ℤ) : genCatMatrixInv a b 1 0 = -b := by rfl

@[simp]
theorem genCatMatrixInv_11 (a b : ℤ) : genCatMatrixInv a b 1 1 = 1 := by rfl

@[simp]
theorem fibMatrix_00 : fibMatrix 0 0 = 0 := by rfl

@[simp]
theorem fibMatrix_01 : fibMatrix 0 1 = 1 := by rfl

@[simp]
theorem fibMatrix_10 : fibMatrix 1 0 = 1 := by rfl

@[simp]
theorem fibMatrix_11 : fibMatrix 1 1 = 1 := by rfl

@[simp]
theorem swapMatrix_00 : swapMatrix 0 0 = 0 := by rfl

@[simp]
theorem swapMatrix_01 : swapMatrix 0 1 = 1 := by rfl

@[simp]
theorem swapMatrix_10 : swapMatrix 1 0 = 1 := by rfl

@[simp]
theorem swapMatrix_11 : swapMatrix 1 1 = 0 := by rfl

/-- Setting `a = 1, b = 1` in the generalized cat map recovers Arnold's cat map. -/
theorem genCatMatrix_one_one : genCatMatrix 1 1 = arnoldCatMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Setting `a = 1, b = 1` in the inverse generalized cat map recovers `arnoldCatMatrixInv`. -/
theorem genCatMatrixInv_one_one : genCatMatrixInv 1 1 = arnoldCatMatrixInv := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `genCatMatrix a b` has determinant `1` (area preservation). -/
theorem det_genCatMatrix (a b : ℤ) : (genCatMatrix a b).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [genCatMatrix_00, genCatMatrix_01, genCatMatrix_10, genCatMatrix_11]
  ring

/-- `arnoldCatMatrix` has determinant `1` (Section 4, `main.tex:99`). -/
theorem det_arnoldCatMatrix : arnoldCatMatrix.det = 1 := by
  rw [← genCatMatrix_one_one]
  exact det_genCatMatrix 1 1

/-- `genCatMatrix a b * genCatMatrixInv a b = 1`. -/
theorem genCatMatrix_mul_inv (a b : ℤ) :
    genCatMatrix a b * genCatMatrixInv a b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `genCatMatrixInv a b * genCatMatrix a b = 1`. -/
theorem genCatMatrixInv_mul (a b : ℤ) :
    genCatMatrixInv a b * genCatMatrix a b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `arnoldCatMatrix * arnoldCatMatrixInv = 1` (Section 4, eq. `eq:arnold_inv`). -/
theorem arnoldCatMatrix_mul_inv : arnoldCatMatrix * arnoldCatMatrixInv = 1 := by
  rw [← genCatMatrix_one_one, ← genCatMatrixInv_one_one]
  exact genCatMatrix_mul_inv 1 1

/-- `arnoldCatMatrixInv * arnoldCatMatrix = 1` (Section 4, eq. `eq:arnold_inv`). -/
theorem arnoldCatMatrixInv_mul : arnoldCatMatrixInv * arnoldCatMatrix = 1 := by
  rw [← genCatMatrix_one_one, ← genCatMatrixInv_one_one]
  exact genCatMatrixInv_mul 1 1

/-- `swapMatrix` is an involution. -/
theorem swapMatrix_sq : swapMatrix * swapMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `arnoldCatMatrix` is conjugate via `swapMatrix` to `TauCeti.catMap = !![2, 1; 1, 1]`. -/
theorem swapMatrix_mul_arnoldCatMatrix_mul_swapMatrix :
    swapMatrix * arnoldCatMatrix * swapMatrix = TauCeti.catMap := by
  rw [TauCeti.catMap_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Modular Matrices and Minimal Periods (Definition 1 and Section 6.2.1) -/

/-- Arnold's cat map matrix reduced modulo `N`, in `Matrix (Fin 2) (Fin 2) (ZMod N)`. -/
def arnoldCatMatrixZMod (N : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod N) :=
  (Int.castRingHom (ZMod N)).mapMatrix arnoldCatMatrix

/-- Inverse of Arnold's cat map matrix reduced modulo `N`. -/
def arnoldCatMatrixInvZMod (N : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod N) :=
  (Int.castRingHom (ZMod N)).mapMatrix arnoldCatMatrixInv

/-- Generalized cat map matrix `G_{a,b}` reduced modulo `N`. -/
def genCatMatrixZMod (a b : ℤ) (N : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod N) :=
  (Int.castRingHom (ZMod N)).mapMatrix (genCatMatrix a b)

/-- Inverse generalized cat map matrix `G_{a,b}⁻¹` reduced modulo `N`. -/
def genCatMatrixInvZMod (a b : ℤ) (N : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod N) :=
  (Int.castRingHom (ZMod N)).mapMatrix (genCatMatrixInv a b)

/-- Fibonacci matrix `F = [[0, 1], [1, 1]]` reduced modulo `N`. -/
def fibMatrixZMod (N : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod N) :=
  (Int.castRingHom (ZMod N)).mapMatrix fibMatrix

/-- Entrywise characterization of `arnoldCatMatrixZMod`. -/
@[simp]
theorem arnoldCatMatrixZMod_apply (N : ℕ) (i j : Fin 2) :
    arnoldCatMatrixZMod N i j = ((arnoldCatMatrix i j : ℤ) : ZMod N) := by rfl

/-- Entrywise characterization of `arnoldCatMatrixInvZMod`. -/
@[simp]
theorem arnoldCatMatrixInvZMod_apply (N : ℕ) (i j : Fin 2) :
    arnoldCatMatrixInvZMod N i j = ((arnoldCatMatrixInv i j : ℤ) : ZMod N) := by rfl

/-- Entrywise characterization of `genCatMatrixZMod`. -/
@[simp]
theorem genCatMatrixZMod_apply (a b : ℤ) (N : ℕ) (i j : Fin 2) :
    genCatMatrixZMod a b N i j = ((genCatMatrix a b i j : ℤ) : ZMod N) := by rfl

/-- Entrywise characterization of `genCatMatrixInvZMod`. -/
@[simp]
theorem genCatMatrixInvZMod_apply (a b : ℤ) (N : ℕ) (i j : Fin 2) :
    genCatMatrixInvZMod a b N i j = ((genCatMatrixInv a b i j : ℤ) : ZMod N) := by rfl

/-- Entrywise characterization of `fibMatrixZMod`. -/
@[simp]
theorem fibMatrixZMod_apply (N : ℕ) (i j : Fin 2) :
    fibMatrixZMod N i j = ((fibMatrix i j : ℤ) : ZMod N) := by rfl

/-- Powers of `arnoldCatMatrixZMod N` agree with reducing `arnoldCatMatrix ^ n` modulo `N`. -/
theorem arnoldCatMatrixZMod_pow (N n : ℕ) :
    arnoldCatMatrixZMod N ^ n = (Int.castRingHom (ZMod N)).mapMatrix (arnoldCatMatrix ^ n) := by
  rw [arnoldCatMatrixZMod, map_pow]

/-- Powers of `genCatMatrixZMod a b N` agree with reducing `genCatMatrix a b ^ n` modulo `N`. -/
theorem genCatMatrixZMod_pow (a b : ℤ) (N n : ℕ) :
    genCatMatrixZMod a b N ^ n = (Int.castRingHom (ZMod N)).mapMatrix (genCatMatrix a b ^ n) := by
  rw [genCatMatrixZMod, map_pow]

/-- Powers of `fibMatrixZMod N` agree with reducing `fibMatrix ^ n` modulo `N`. -/
theorem fibMatrixZMod_pow (N n : ℕ) :
    fibMatrixZMod N ^ n = (Int.castRingHom (ZMod N)).mapMatrix (fibMatrix ^ n) := by
  rw [fibMatrixZMod, map_pow]

/-- `genCatMatrixZMod 1 1 N = arnoldCatMatrixZMod N`. -/
theorem genCatMatrixZMod_one_one (N : ℕ) :
    genCatMatrixZMod 1 1 N = arnoldCatMatrixZMod N := by
  simp only [genCatMatrixZMod, arnoldCatMatrixZMod, genCatMatrix_one_one]

/-- `genCatMatrixZMod a b N` and `genCatMatrixInvZMod a b N` are mutual inverses. -/
theorem genCatMatrixZMod_mul_inv (a b : ℤ) (N : ℕ) :
    genCatMatrixZMod a b N * genCatMatrixInvZMod a b N = 1 := by
  rw [genCatMatrixZMod, genCatMatrixInvZMod, ← map_mul, genCatMatrix_mul_inv, map_one]

/-- `genCatMatrixInvZMod a b N * genCatMatrixZMod a b N = 1`. -/
theorem genCatMatrixInvZMod_mul (a b : ℤ) (N : ℕ) :
    genCatMatrixInvZMod a b N * genCatMatrixZMod a b N = 1 := by
  rw [genCatMatrixZMod, genCatMatrixInvZMod, ← map_mul, genCatMatrixInv_mul, map_one]

/-- `arnoldCatMatrixZMod N * arnoldCatMatrixInvZMod N = 1`. -/
theorem arnoldCatMatrixZMod_mul_inv (N : ℕ) :
    arnoldCatMatrixZMod N * arnoldCatMatrixInvZMod N = 1 := by
  rw [arnoldCatMatrixZMod, arnoldCatMatrixInvZMod, ← map_mul, arnoldCatMatrix_mul_inv, map_one]

/-- `arnoldCatMatrixInvZMod N * arnoldCatMatrixZMod N = 1`. -/
theorem arnoldCatMatrixInvZMod_mul (N : ℕ) :
    arnoldCatMatrixInvZMod N * arnoldCatMatrixZMod N = 1 := by
  rw [arnoldCatMatrixZMod, arnoldCatMatrixInvZMod, ← map_mul, arnoldCatMatrixInv_mul, map_one]

/-- `genCatMatrixZMod a b N` is a unit in `Matrix (Fin 2) (Fin 2) (ZMod N)`. -/
theorem isUnit_genCatMatrixZMod (a b : ℤ) (N : ℕ) :
    IsUnit (genCatMatrixZMod a b N) :=
  ⟨⟨genCatMatrixZMod a b N, genCatMatrixInvZMod a b N,
    genCatMatrixZMod_mul_inv a b N, genCatMatrixInvZMod_mul a b N⟩, rfl⟩

/-- `arnoldCatMatrixZMod N` is a unit in `Matrix (Fin 2) (Fin 2) (ZMod N)`. -/
theorem isUnit_arnoldCatMatrixZMod (N : ℕ) :
    IsUnit (arnoldCatMatrixZMod N) := by
  rw [← genCatMatrixZMod_one_one]
  exact isUnit_genCatMatrixZMod 1 1 N

/-- For every `N ≥ 1`, `genCatMatrixZMod a b N` has finite multiplicative order. -/
theorem isOfFinOrder_genCatMatrixZMod (a b : ℤ) {N : ℕ} [NeZero N] :
    IsOfFinOrder (genCatMatrixZMod a b N) := by
  obtain ⟨u, hu⟩ := isUnit_genCatMatrixZMod a b N
  rw [← hu]
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite u)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]

/-- For every `N ≥ 1`, `arnoldCatMatrixZMod N` has finite multiplicative order. -/
theorem isOfFinOrder_arnoldCatMatrixZMod {N : ℕ} [NeZero N] :
    IsOfFinOrder (arnoldCatMatrixZMod N) := by
  rw [← genCatMatrixZMod_one_one]
  exact isOfFinOrder_genCatMatrixZMod 1 1

/-- Definition 1 (`main.tex:126-129`): the minimal period `m_N = Π_A(N)` of Arnold's discrete
cat map modulo `N`, defined as the multiplicative order of `A mod N` (the smallest positive
integer `n` such that `A^n ≡ I (mod N)`). -/
noncomputable def arnoldMinPeriod (N : ℕ) : ℕ :=
  orderOf (arnoldCatMatrixZMod N)

/-- The minimal period `Γ(N)` of the generalized cat map `G_{a,b}` modulo `N`
(Section 6.2.1, `main.tex:240-251`). -/
noncomputable def genCatMinPeriod (a b : ℤ) (N : ℕ) : ℕ :=
  orderOf (genCatMatrixZMod a b N)

/-- The Pisano period `π(N)` (multiplicative order of the Fibonacci matrix `F mod N`). -/
noncomputable def pisanoPeriod (N : ℕ) : ℕ :=
  orderOf (fibMatrixZMod N)

/-- `genCatMinPeriod 1 1 N = arnoldMinPeriod N`. -/
theorem genCatMinPeriod_one_one (N : ℕ) :
    genCatMinPeriod 1 1 N = arnoldMinPeriod N := by
  simp only [genCatMinPeriod, arnoldMinPeriod, genCatMatrixZMod_one_one]

/-- `genCatMinPeriod a b N` is positive for every `N ≥ 1`. -/
theorem genCatMinPeriod_pos (a b : ℤ) {N : ℕ} [NeZero N] :
    0 < genCatMinPeriod a b N :=
  orderOf_pos_iff.mpr (isOfFinOrder_genCatMatrixZMod a b)

/-- `arnoldMinPeriod N` is positive for every `N ≥ 1`. -/
theorem arnoldMinPeriod_pos {N : ℕ} [NeZero N] :
    0 < arnoldMinPeriod N := by
  rw [← genCatMinPeriod_one_one]
  exact genCatMinPeriod_pos 1 1

/-- Raising `genCatMatrixZMod a b N` to `genCatMinPeriod a b N` yields the identity matrix. -/
theorem genCatMatrixZMod_pow_minPeriod (a b : ℤ) (N : ℕ) :
    genCatMatrixZMod a b N ^ genCatMinPeriod a b N = 1 :=
  pow_orderOf_eq_one _

/-- Raising `arnoldCatMatrixZMod N` to `arnoldMinPeriod N` yields the identity matrix. -/
theorem arnoldCatMatrixZMod_pow_minPeriod (N : ℕ) :
    arnoldCatMatrixZMod N ^ arnoldMinPeriod N = 1 :=
  pow_orderOf_eq_one _

/-- Divisibility characterization: `genCatMinPeriod a b N ∣ n ↔ G_{a,b}^n ≡ I (mod N)`. -/
theorem genCatMinPeriod_dvd_iff (a b : ℤ) (N n : ℕ) :
    genCatMinPeriod a b N ∣ n ↔ genCatMatrixZMod a b N ^ n = 1 :=
  orderOf_dvd_iff_pow_eq_one

/-- Divisibility characterization: `arnoldMinPeriod N ∣ n ↔ A^n ≡ I (mod N)`. -/
theorem arnoldMinPeriod_dvd_iff (N n : ℕ) :
    arnoldMinPeriod N ∣ n ↔ arnoldCatMatrixZMod N ^ n = 1 :=
  orderOf_dvd_iff_pow_eq_one

/-- `genCatMinPeriod a b N` is the least positive integer `n` such that `G_{a,b}^n ≡ I (mod N)`. -/
theorem genCatMinPeriod_eq_sInf (a b : ℤ) {N : ℕ} [NeZero N] :
    genCatMinPeriod a b N = sInf {n : ℕ | 0 < n ∧ genCatMatrixZMod a b N ^ n = 1} := by
  have hmem : genCatMinPeriod a b N ∈ {n : ℕ | 0 < n ∧ genCatMatrixZMod a b N ^ n = 1} :=
    ⟨genCatMinPeriod_pos a b, genCatMatrixZMod_pow_minPeriod a b N⟩
  refine le_antisymm ?_ (Nat.sInf_le hmem)
  refine le_csInf ⟨genCatMinPeriod a b N, hmem⟩ ?_
  rintro n ⟨hn, hpow⟩
  exact Nat.le_of_dvd hn ((genCatMinPeriod_dvd_iff a b N n).mpr hpow)

/-- Exact correspondence with Definition 1 (`main.tex:126-129`): `arnoldMinPeriod N` is the
smallest positive integer `n` such that `A^n ≡ I (mod N)`. -/
theorem arnoldMinPeriod_eq_sInf {N : ℕ} [NeZero N] :
    arnoldMinPeriod N = sInf {n : ℕ | 0 < n ∧ arnoldCatMatrixZMod N ^ n = 1} := by
  simpa [genCatMinPeriod_one_one, genCatMatrixZMod_one_one] using
    genCatMinPeriod_eq_sInf 1 1 (N := N)

/-! ### Continuous Torus, Fractional-Part, and Discrete Cat Maps (Section 4) -/

/-- Arnold's continuous cat map on the 2-torus `UnitAddCircle × UnitAddCircle = (ℝ/ℤ)²`
(Section 4, `main.tex:104-108`). -/
def arnoldTorusMap (p : UnitAddCircle × UnitAddCircle) : UnitAddCircle × UnitAddCircle :=
  (p.1 + p.2, p.1 + 2 • p.2)

/-- Inverse Arnold's continuous cat map on the 2-torus `(ℝ/ℤ)²`
(Section 4, eq. `eq:arnold_inv`, `main.tex:111-114`). -/
def arnoldTorusMapInv (p : UnitAddCircle × UnitAddCircle) : UnitAddCircle × UnitAddCircle :=
  (2 • p.1 - p.2, -p.1 + p.2)

/-- Evaluation formula for `arnoldTorusMap`. -/
theorem arnoldTorusMap_apply (p : UnitAddCircle × UnitAddCircle) :
    arnoldTorusMap p = (p.1 + p.2, p.1 + 2 • p.2) := by rfl

/-- Evaluation formula for `arnoldTorusMapInv`. -/
theorem arnoldTorusMapInv_apply (p : UnitAddCircle × UnitAddCircle) :
    arnoldTorusMapInv p = (2 • p.1 - p.2, -p.1 + p.2) := by rfl

/-- Arnold's cat map in explicit `[0, 1)²` coordinates via `Int.fract`
(Section 4, `main.tex:101-108`). -/
noncomputable def arnoldFractMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (Int.fract (p.1 + p.2), Int.fract (p.1 + 2 * p.2))

/-- Inverse Arnold's cat map in explicit `[0, 1)²` coordinates via `Int.fract`
(Section 4, eq. `eq:arnold_inv`, `main.tex:111-114`). -/
noncomputable def arnoldFractMapInv (p : ℝ × ℝ) : ℝ × ℝ :=
  (Int.fract (2 * p.1 - p.2), Int.fract (-p.1 + p.2))

/-- Evaluation formula for `arnoldFractMap`. -/
theorem arnoldFractMap_apply (p : ℝ × ℝ) :
    arnoldFractMap p = (Int.fract (p.1 + p.2), Int.fract (p.1 + 2 * p.2)) := by rfl

/-- Evaluation formula for `arnoldFractMapInv`. -/
theorem arnoldFractMapInv_apply (p : ℝ × ℝ) :
    arnoldFractMapInv p = (Int.fract (2 * p.1 - p.2), Int.fract (-p.1 + p.2)) := by rfl

/-- Discrete generalized cat map acting on `(Fin 2 → ZMod M)`
(Section 4, eq. `gen_cat_map`, `main.tex:118-123`). -/
def genCatMapZMod (a b : ℤ) (M : ℕ) (v : Fin 2 → ZMod M) : Fin 2 → ZMod M :=
  (genCatMatrixZMod a b M).mulVec v

/-- Inverse discrete generalized cat map acting on `(Fin 2 → ZMod M)`. -/
def genCatMapInvZMod (a b : ℤ) (M : ℕ) (v : Fin 2 → ZMod M) : Fin 2 → ZMod M :=
  (genCatMatrixInvZMod a b M).mulVec v

/-- Discrete Arnold's cat map on `(Fin 2 → ZMod M)` (special case `a = 1, b = 1`). -/
def arnoldCatMapZMod (M : ℕ) (v : Fin 2 → ZMod M) : Fin 2 → ZMod M :=
  (arnoldCatMatrixZMod M).mulVec v

/-- Inverse discrete Arnold's cat map on `(Fin 2 → ZMod M)`. -/
def arnoldCatMapInvZMod (M : ℕ) (v : Fin 2 → ZMod M) : Fin 2 → ZMod M :=
  (arnoldCatMatrixInvZMod M).mulVec v

/-- Explicit matrix-vector formula for `genCatMapZMod`. -/
theorem genCatMapZMod_eq_mulVec (a b : ℤ) (M : ℕ) (v : Fin 2 → ZMod M) :
    genCatMapZMod a b M v = (genCatMatrixZMod a b M).mulVec v := by rfl

/-- Explicit matrix-vector formula for `genCatMapInvZMod`. -/
theorem genCatMapInvZMod_eq_mulVec (a b : ℤ) (M : ℕ) (v : Fin 2 → ZMod M) :
    genCatMapInvZMod a b M v = (genCatMatrixInvZMod a b M).mulVec v := by rfl

/-- Explicit matrix-vector formula for `arnoldCatMapZMod`. -/
theorem arnoldCatMapZMod_eq_mulVec (M : ℕ) (v : Fin 2 → ZMod M) :
    arnoldCatMapZMod M v = (arnoldCatMatrixZMod M).mulVec v := by rfl

/-- Explicit matrix-vector formula for `arnoldCatMapInvZMod`. -/
theorem arnoldCatMapInvZMod_eq_mulVec (M : ℕ) (v : Fin 2 → ZMod M) :
    arnoldCatMapInvZMod M v = (arnoldCatMatrixInvZMod M).mulVec v := by rfl

/-- Explicit coordinate formula for `genCatMapZMod`. -/
theorem genCatMapZMod_apply (a b : ℤ) (M : ℕ) (v : Fin 2 → ZMod M) :
    genCatMapZMod a b M v 0 = v 0 + (a : ZMod M) * v 1 ∧
    genCatMapZMod a b M v 1 = (b : ZMod M) * v 0 + (1 + (a : ZMod M) * (b : ZMod M)) * v 1 := by
  simp [genCatMapZMod, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### Definition 2: Fibonacci Sequence (Section 5.2.2) -/

/-- Definition 2 (`main.tex:205-208`): the Fibonacci sequence `F_0 = 0`, `F_1 = 1`,
`F_n = F_{n-1} + F_{n-2}`, directly recalling Mathlib's `Nat.fib`. -/
public abbrev fib : ℕ → ℕ := Nat.fib

/-! ### Cryptosystem Primitives & Shannon Entropy (Section 7) -/

/-- The 40-character hexadecimal secret key space (Section 7.1, `main.tex:257`). -/
abbrev HexSecretKey : Type := Fin 40 → Fin 16

/-- The 30-character hexadecimal prefix driving the first three parameters
(Section 7.3, `main.tex:270-272`). -/
abbrev HexKeyPrefix30 : Type := Fin 30 → Fin 16

/-- Two-layer chaotic encryption on an `M × M` matrix of `w`-bit values: `k` iterations of
Arnold's discrete cat map followed by entrywise XOR with a noise matrix `noise`
(Section 7.5.1, `main.tex:292-300`). -/
def encryptMatrix {M w : ℕ} (noise : (Fin 2 → ZMod M) → BitVec w) (k : ℕ)
    (plain : (Fin 2 → ZMod M) → BitVec w) : (Fin 2 → ZMod M) → BitVec w :=
  fun pos ↦ plain ((arnoldCatMapZMod M)^[k] pos) ^^^ noise pos

/-- Two-layer chaotic decryption on an `M × M` matrix of `w`-bit values: entrywise XOR with
the regenerated noise matrix `noise` followed by `k` iterations of the inverse Arnold's cat map
(Section 7.5.2, `main.tex:302-311`). -/
def decryptMatrix {M w : ℕ} (noise : (Fin 2 → ZMod M) → BitVec w) (k : ℕ)
    (cipher : (Fin 2 → ZMod M) → BitVec w) : (Fin 2 → ZMod M) → BitVec w :=
  fun pos ↦ cipher ((arnoldCatMapInvZMod M)^[k] pos) ^^^
    noise ((arnoldCatMapInvZMod M)^[k] pos)

/-- Evaluation formula for `encryptMatrix`. -/
theorem encryptMatrix_apply {M w : ℕ} (noise : (Fin 2 → ZMod M) → BitVec w) (k : ℕ)
    (plain : (Fin 2 → ZMod M) → BitVec w) (pos : Fin 2 → ZMod M) :
    encryptMatrix noise k plain pos = plain ((arnoldCatMapZMod M)^[k] pos) ^^^ noise pos := by
  rfl

/-- Evaluation formula for `decryptMatrix`. -/
theorem decryptMatrix_apply {M w : ℕ} (noise : (Fin 2 → ZMod M) → BitVec w) (k : ℕ)
    (cipher : (Fin 2 → ZMod M) → BitVec w) (pos : Fin 2 → ZMod M) :
    decryptMatrix noise k cipher pos =
      cipher ((arnoldCatMapInvZMod M)^[k] pos) ^^^
        noise ((arnoldCatMapInvZMod M)^[k] pos) := by
  rfl

/-- Base-`b` Shannon entropy `H = -∑_i p_i log_b p_i` of a finite probability mass function
(Section 7.6.2, `main.tex:341-343`). -/
noncomputable def shannonEntropyBase (b : ℝ) {α : Type*} [Fintype α] (p : PMF α) : ℝ :=
  -∑ i : α, (p i).toReal * Real.logb b (p i).toReal

/-- Base-2 Shannon entropy in bits (Section 7.6.2, `main.tex:343`), directly recalling
`Cslib.Probability.PMF.entropy` from `CslibFrontier.Probability.Entropy`. -/
noncomputable abbrev shannonEntropy {α : Type*} [Finite α] (p : PMF α) : ℝ :=
  Cslib.Probability.PMF.entropy p

/-- Evaluation formula for `shannonEntropyBase`. -/
theorem shannonEntropyBase_apply (b : ℝ) {α : Type*} [Fintype α] (p : PMF α) :
    shannonEntropyBase b p = -∑ i : α, (p i).toReal * Real.logb b (p i).toReal := by rfl

end Papers.arxiv_2208_06002
