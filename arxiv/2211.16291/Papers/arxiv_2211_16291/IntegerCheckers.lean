module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolin Ren, Yang Zheng, Maryam Fazel, Na
   Li, "On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds",
   arXiv:2211.16291 (v1), https://arxiv.org/abs/2211.16291. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16291.StabilityCertificates

/-!
# Computable Integer Checkers and Lyapunov Closed-Loop Stability Certificates

This module provides computable `ℤ`-arithmetic certificate checkers (`decide`) together with lifted
`ℝ` Hurwitz-stability and closed-loop internal-stability theorems for instantiating numerical
examples and errata counterexamples from `arxiv.tex`:

1. **Computable `ℤ` checkers**: `foldSum`, `matMulZ`, `matPowZ`, `intLyapW`, `checkIntLyapCert`,
   `checkClosedLoopZ`, `sisoObsMatZ`, `sisoCtrlMatZ`, `intDet1`/`intDet2`/`intDet3`, `checkLyapEqZ`,
   `intTraceProdZ`, `intEvenReProdCoeff`, `checkEvenRePosZ`, `checkEvenReBoundZ`, `polyMulCoeffZ`,
   `checkCharmatrixQZ`, `checkPolyEqMulSubMulZ`, and `checkPolyEqMulZ`.
2. **Lifted stability theorems**: `isHurwitzStable_of_int_lyapunov` and
   `isHurwitzStable_closedLoopA_of_int_lyapunov`.
-/

@[expose] public section

open Complex Filter Matrix Metric Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### 1. Computable `ℤ` Arithmetic Checkers (Decidable by `decide`) -/

section ComputableCheckers

/-- Computable sum over `Fin n` via `Fin.foldl`. -/
def foldSum {α : Type*} [Add α] [Zero α] {n : ℕ} (f : Fin n → α) : α :=
  Fin.foldl n (fun acc i ↦ acc + f i) 0

/-- Computable integer matrix multiplication. -/
def matMulZ {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℤ) (N : Matrix (Fin b) (Fin c) ℤ) :
    Matrix (Fin a) (Fin c) ℤ :=
  Matrix.of fun i j ↦ foldSum fun k ↦ M i k * N k j

/-- Computable integer matrix power. -/
def matPowZ {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ) : ℕ → Matrix (Fin N) (Fin N) ℤ
  | 0 => 1
  | k + 1 => matMulZ (matPowZ M k) M

/-- Computable `ℤ`-scaled Lyapunov congruence matrix `Sᵀ * (-(Mᵀ P + P M)) * S` with
`P = L * diagonal d * Lᵀ`. -/
def intLyapW {N : ℕ} (M L : Matrix (Fin N) (Fin N) ℤ) (d : Fin N → ℤ)
    (S : Matrix (Fin N) (Fin N) ℤ) : Matrix (Fin N) (Fin N) ℤ :=
  let LD := Matrix.of fun i j ↦ L i j * d j
  let P := matMulZ LD Lᵀ
  let MP := matMulZ Mᵀ P
  let Q := Matrix.of fun i j ↦ -(MP i j + MP j i)
  let SQ := matMulZ Sᵀ Q
  matMulZ SQ S

/-- Computable `Bool` predicate checking lower/upper triangularity, `kL`/`kS` diagonals,
positivity of `d`, and strict diagonal dominance of `intLyapW M L d S`. -/
def checkIntLyapCert {N : ℕ} (kL kS : ℤ) (M L : Matrix (Fin N) (Fin N) ℤ) (d : Fin N → ℤ)
    (S : Matrix (Fin N) (Fin N) ℤ) : Bool :=
  let hL_tri := Fin.foldl N (fun ok i ↦ ok &&
    Fin.foldl N (fun ok2 j ↦ ok2 && (if i.1 < j.1 then L i j == 0 else true)) true) true
  let hL_diag := Fin.foldl N (fun ok i ↦ ok && (L i i == kL)) true
  let hd_pos := Fin.foldl N (fun ok i ↦ ok && decide (0 < d i)) true
  let hS_tri := Fin.foldl N (fun ok i ↦ ok &&
    Fin.foldl N (fun ok2 j ↦ ok2 && (if j.1 < i.1 then S i j == 0 else true)) true) true
  let hS_diag := Fin.foldl N (fun ok i ↦ ok && (S i i == kS)) true
  let W := intLyapW M L d S
  let hW_dom := Fin.foldl N (fun ok i ↦ ok &&
    decide (foldSum (fun j : Fin N ↦ if i == j then (0 : ℤ) else |W i j|) < W i i)) true
  decide (0 < kL) && decide (0 < kS) &&
    hL_tri && hL_diag && hd_pos && hS_tri && hS_diag && hW_dom

/-- Computable check that `M_z` equals the `kM`-scaled `closedLoopA` matrix for
`(A_z/kA, B_z/kB, C_z/kC, AK_z/kAK, BK_z/kBK, CK_z/kCK)`. -/
def checkClosedLoopZ {n q m p : ℕ} (kM kA kB kC kAK kBK kCK : ℤ)
    (A_z : Matrix (Fin n) (Fin n) ℤ) (B_z : Matrix (Fin n) (Fin m) ℤ)
    (C_z : Matrix (Fin p) (Fin n) ℤ) (AK_z : Matrix (Fin q) (Fin q) ℤ)
    (BK_z : Matrix (Fin q) (Fin p) ℤ) (CK_z : Matrix (Fin m) (Fin q) ℤ)
    (M_z : Matrix (Fin (n + q)) (Fin (n + q)) ℤ) : Bool :=
  let sA := kM / kA
  let sBC := kM / (kB * kCK)
  let sBKC := kM / (kBK * kC)
  let sAK := kM / kAK
  let hdiv := (sA * kA == kM) && (sBC * (kB * kCK) == kM) &&
    (sBKC * (kBK * kC) == kM) && (sAK * kAK == kM)
  let BC_z := matMulZ B_z CK_z
  let BKC_z := matMulZ BK_z C_z
  let hmat := Fin.foldl (n + q) (fun ok i ↦ ok &&
    Fin.foldl (n + q) (fun ok2 j ↦ ok2 &&
      let entry :=
        if hi : i.1 < n then
          if hj : j.1 < n then sA * A_z ⟨i.1, hi⟩ ⟨j.1, hj⟩
          else sBC * BC_z ⟨i.1, hi⟩
            ⟨j.1 - n, Nat.sub_lt_left_of_lt_add (not_lt.mp hj) j.2⟩
        else
          if hj : j.1 < n then
            sBKC * BKC_z ⟨i.1 - n, Nat.sub_lt_left_of_lt_add (not_lt.mp hi) i.2⟩
              ⟨j.1, hj⟩
          else
            sAK * AK_z ⟨i.1 - n, Nat.sub_lt_left_of_lt_add (not_lt.mp hi) i.2⟩
              ⟨j.1 - n, Nat.sub_lt_left_of_lt_add (not_lt.mp hj) j.2⟩
      M_z i j == entry) true) true
  hdiv && hmat

/-- Computable integer observability matrix for a `Fin N` SISO pair `(M, G)`. -/
def sisoObsMatZ {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ) (G : Matrix (Fin 1) (Fin N) ℤ) :
    Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j ↦ (matMulZ G (matPowZ M i.1)) 0 j

/-- Computable integer controllability matrix for a `Fin N` SISO pair `(A, B)`. -/
def sisoCtrlMatZ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin N) (Fin 1) ℤ) :
    Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j ↦ (matMulZ (matPowZ A j.1) B) i 0

/-- Computable `1 × 1` integer matrix determinant. -/
def intDet1 (M : Matrix (Fin 1) (Fin 1) ℤ) : ℤ := M 0 0

/-- Computable `2 × 2` integer matrix determinant. -/
def intDet2 (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ := M 0 0 * M 1 1 - M 0 1 * M 1 0

/-- Computable `3 × 3` integer matrix determinant. -/
def intDet3 (M : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  M 0 0 * M 1 1 * M 2 2 + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 -
    M 0 2 * M 1 1 * M 2 0 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2

/-- Computable integer Lyapunov equation check
`kB^2 * (M * P + P * Mᵀ) = -(kM * kP) * (B * Bᵀ)`. -/
def checkLyapEqZ {N m : ℕ} (kM kB kP : ℤ) (M : Matrix (Fin N) (Fin N) ℤ)
    (B : Matrix (Fin N) (Fin m) ℤ) (P : Matrix (Fin N) (Fin N) ℤ) : Bool :=
  let MP := matMulZ M P
  let PMt := matMulZ P Mᵀ
  let BBt := matMulZ B Bᵀ
  let sL := kB * kB
  let sR := kM * kP
  Fin.foldl N (fun ok i ↦ ok &&
    Fin.foldl N (fun ok2 j ↦ ok2 &&
      (sL * (MP i j + PMt i j) == -(sR * BBt i j))) true) true

/-- Computable integer trace `tr((Cᵀ * C) * P)`. -/
def intTraceProdZ {N p : ℕ} (C : Matrix (Fin p) (Fin N) ℤ) (P : Matrix (Fin N) (Fin N) ℤ) : ℤ :=
  let CC := matMulZ Cᵀ C
  let CCP := matMulZ CC P
  foldSum fun i ↦ CCP i i

/-- Computable `m`-th even real-part coefficient of `p(jω) * conj(q(jω))` from integer
coefficient vectors `c : Fin d₁ → ℤ` and `d : Fin d₂ → ℤ`. -/
def intEvenReProdCoeff {d₁ d₂ : ℕ} (c : Fin d₁ → ℤ) (d : Fin d₂ → ℤ) (m : ℕ) : ℤ :=
  foldSum fun i : Fin (2 * m + 1) ↦
    let sgn : ℤ := if (m + i.1) % 2 == 0 then 1 else -1
    let ci : ℤ := if hi : i.1 < d₁ then c ⟨i.1, hi⟩ else 0
    let dj : ℤ := if hj : 2 * m - i.1 < d₂ then d ⟨2 * m - i.1, hj⟩ else 0
    sgn * ci * dj

/-- Computable check that `0 < intEvenReProdCoeff c d 0` and all coefficients up to
`m ≤ (d₁ + d₂) / 2` are nonnegative. -/
def checkEvenRePosZ {d₁ d₂ : ℕ} (c : Fin d₁ → ℤ) (d : Fin d₂ → ℤ) : Bool :=
  let M := (d₁ + d₂) / 2 + 1
  decide (0 < intEvenReProdCoeff c d 0) &&
    Fin.foldl M (fun ok m ↦ ok && decide (0 ≤ intEvenReProdCoeff c d m.1)) true

/-- Computable check that `0 ≤ K_num * intEvenReProdCoeff cD cD m -
K_den * intEvenReProdCoeff cN cN m` for all `m ≤ max dD dN`. -/
def checkEvenReBoundZ {dD dN : ℕ} (K_num K_den : ℤ)
    (cD : Fin dD → ℤ) (cN : Fin dN → ℤ) : Bool :=
  let M := max dD dN + 1
  Fin.foldl M (fun ok m ↦ ok &&
    decide (0 ≤ K_num * intEvenReProdCoeff cD cD m.1 -
      K_den * intEvenReProdCoeff cN cN m.1)) true

/-- Computable `k`-th coefficient of the product of integer coefficient vectors `c, d`. -/
def polyMulCoeffZ {d₁ d₂ : ℕ} (c : Fin d₁ → ℤ) (d : Fin d₂ → ℤ) (k : ℕ) : ℤ :=
  foldSum fun i : Fin (k + 1) ↦
    let ci : ℤ := if hi : i.1 < d₁ then c ⟨i.1, hi⟩ else 0
    let dj : ℤ := if hj : k - i.1 < d₂ then d ⟨k - i.1, hj⟩ else 0
    ci * dj

/-- Computable check that `(kM * X • 1 - M_z) * Q_z = B_z * D_z` and `C_z * Q_z = N_z`. -/
def checkCharmatrixQZ {N dD dN dQ : ℕ} (kM : ℤ)
    (M : Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin N) (Fin 1) ℤ)
    (C : Matrix (Fin 1) (Fin N) ℤ) (cD : Fin dD → ℤ) (cN : Fin dN → ℤ)
    (Q : Matrix (Fin N) (Fin 1) (Fin dQ → ℤ)) : Bool :=
  let K := max (dQ + 1) dD
  let hQ := Fin.foldl N (fun ok i ↦ ok &&
    Fin.foldl K (fun ok2 k ↦ ok2 &&
      let lhs :=
        (if hk : 0 < k.1 ∧ k.1 - 1 < dQ then kM * Q i 0 ⟨k.1 - 1, hk.2⟩ else 0) -
          foldSum fun j ↦ M i j * (if hkq : k.1 < dQ then Q j 0 ⟨k.1, hkq⟩ else 0)
      let rhs := B i 0 * (if hkd : k.1 < dD then cD ⟨k.1, hkd⟩ else 0)
      lhs == rhs) true) true
  let M2 := max dN dQ
  let hN := Fin.foldl M2 (fun ok k ↦ ok &&
    let lhs := foldSum fun j ↦ C 0 j * (if hkq : k.1 < dQ then Q j 0 ⟨k.1, hkq⟩ else 0)
    let rhs := if hkn : k.1 < dN then cN ⟨k.1, hkn⟩ else 0
    lhs == rhs) true
  hQ && hN

/-- Computable check that `poly(cA) * poly(cB) - poly(cC) * poly(cD) = poly(cR)`. -/
def checkPolyEqMulSubMulZ {dA dB dC dD dR : ℕ}
    (cA : Fin dA → ℤ) (cB : Fin dB → ℤ) (cC : Fin dC → ℤ) (cD : Fin dD → ℤ)
    (cR : Fin dR → ℤ) : Bool :=
  let M := max (dA + dB) (max (dC + dD) dR) + 1
  Fin.foldl M (fun ok k ↦ ok &&
    let lhs := polyMulCoeffZ cA cB k.1 - polyMulCoeffZ cC cD k.1
    let rhs := if hk : k.1 < dR then cR ⟨k.1, hk⟩ else 0
    lhs == rhs) true

/-- Computable check that `poly(cA) * poly(cB) = poly(cR)`. -/
def checkPolyEqMulZ {dA dB dR : ℕ} (cA : Fin dA → ℤ) (cB : Fin dB → ℤ) (cR : Fin dR → ℤ) :
    Bool :=
  let M := max (dA + dB) dR + 1
  Fin.foldl M (fun ok k ↦ ok &&
    let lhs := polyMulCoeffZ cA cB k.1
    let rhs := if hk : k.1 < dR then cR ⟨k.1, hk⟩ else 0
    lhs == rhs) true

theorem sisoObsMatZ_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ) (G : Matrix (Fin 1) (Fin N) ℤ) :
    sisoObsMatZ M G = Matrix.of fun i j ↦ (matMulZ G (matPowZ M i.1)) 0 j := rfl

theorem sisoCtrlMatZ_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin N) (Fin 1) ℤ) :
    sisoCtrlMatZ A B = Matrix.of fun i j ↦ (matMulZ (matPowZ A j.1) B) i 0 := rfl

theorem checkLyapEqZ_def {N m : ℕ} (kM kB kP : ℤ) (M : Matrix (Fin N) (Fin N) ℤ)
    (B : Matrix (Fin N) (Fin m) ℤ) (P : Matrix (Fin N) (Fin N) ℤ) :
    checkLyapEqZ kM kB kP M B P =
      Fin.foldl N (fun ok i ↦ ok &&
        Fin.foldl N (fun ok2 j ↦ ok2 &&
          ((kB * kB) * (matMulZ M P i j + matMulZ P Mᵀ i j) ==
            -((kM * kP) * matMulZ B Bᵀ i j))) true) true := rfl

theorem intTraceProdZ_def {N p : ℕ} (C : Matrix (Fin p) (Fin N) ℤ) (P : Matrix (Fin N) (Fin N) ℤ) :
    intTraceProdZ C P = foldSum fun i ↦ matMulZ (matMulZ Cᵀ C) P i i := rfl

theorem checkEvenRePosZ_def {d₁ d₂ : ℕ} (c : Fin d₁ → ℤ) (d : Fin d₂ → ℤ) :
    checkEvenRePosZ c d =
      (decide (0 < intEvenReProdCoeff c d 0) &&
        Fin.foldl ((d₁ + d₂) / 2 + 1)
          (fun ok m ↦ ok && decide (0 ≤ intEvenReProdCoeff c d m.1)) true) := rfl

theorem checkEvenReBoundZ_def {dD dN : ℕ} (K_num K_den : ℤ)
    (cD : Fin dD → ℤ) (cN : Fin dN → ℤ) :
    checkEvenReBoundZ K_num K_den cD cN =
      Fin.foldl (max dD dN + 1) (fun ok m ↦ ok &&
        decide (0 ≤ K_num * intEvenReProdCoeff cD cD m.1 -
          K_den * intEvenReProdCoeff cN cN m.1)) true := rfl

theorem polyMulCoeffZ_def {d₁ d₂ : ℕ} (c : Fin d₁ → ℤ) (d : Fin d₂ → ℤ) (k : ℕ) :
    polyMulCoeffZ c d k = foldSum fun i : Fin (k + 1) ↦
      (if hi : i.1 < d₁ then c ⟨i.1, hi⟩ else 0) *
        (if hj : k - i.1 < d₂ then d ⟨k - i.1, hj⟩ else 0) := rfl

theorem checkCharmatrixQZ_def {N dD dN dQ : ℕ} (kM : ℤ)
    (M : Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin N) (Fin 1) ℤ)
    (C : Matrix (Fin 1) (Fin N) ℤ) (cD : Fin dD → ℤ) (cN : Fin dN → ℤ)
    (Q : Matrix (Fin N) (Fin 1) (Fin dQ → ℤ)) :
    checkCharmatrixQZ kM M B C cD cN Q =
      (Fin.foldl N (fun ok i ↦ ok &&
        Fin.foldl (max (dQ + 1) dD) (fun ok2 k ↦ ok2 &&
          ((if hk : 0 < k.1 ∧ k.1 - 1 < dQ then kM * Q i 0 ⟨k.1 - 1, hk.2⟩ else 0) -
            foldSum fun j ↦ M i j * (if hkq : k.1 < dQ then Q j 0 ⟨k.1, hkq⟩ else 0)) ==
            (B i 0 * (if hkd : k.1 < dD then cD ⟨k.1, hkd⟩ else 0))) true) true &&
        Fin.foldl (max dN dQ) (fun ok k ↦ ok &&
          (foldSum fun j ↦ C 0 j * (if hkq : k.1 < dQ then Q j 0 ⟨k.1, hkq⟩ else 0)) ==
            (if hkn : k.1 < dN then cN ⟨k.1, hkn⟩ else 0)) true) := rfl

theorem checkPolyEqMulSubMulZ_def {dA dB dC dD dR : ℕ}
    (cA : Fin dA → ℤ) (cB : Fin dB → ℤ) (cC : Fin dC → ℤ) (cD : Fin dD → ℤ)
    (cR : Fin dR → ℤ) :
    checkPolyEqMulSubMulZ cA cB cC cD cR =
      Fin.foldl (max (dA + dB) (max (dC + dD) dR) + 1) (fun ok k ↦ ok &&
        (polyMulCoeffZ cA cB k.1 - polyMulCoeffZ cC cD k.1 ==
          if hk : k.1 < dR then cR ⟨k.1, hk⟩ else 0)) true := rfl

theorem checkPolyEqMulZ_def {dA dB dR : ℕ} (cA : Fin dA → ℤ) (cB : Fin dB → ℤ)
    (cR : Fin dR → ℤ) :
    checkPolyEqMulZ cA cB cR =
      Fin.foldl (max (dA + dB) dR + 1) (fun ok k ↦ ok &&
        (polyMulCoeffZ cA cB k.1 == if hk : k.1 < dR then cR ⟨k.1, hk⟩ else 0)) true := rfl

end ComputableCheckers

noncomputable section

/-! ### 2. Lifting `foldSum`, Integer Lyapunov, and Closed-Loop Stability -/

section LiftedLyapunovAndClosedLoop

theorem sum_univ_eq_foldSum {α : Type*} [AddCommMonoid α] {n : ℕ} (f : Fin n → α) :
    (∑ i : Fin n, f i) = foldSum f := by
  induction n with
  | zero => simp [foldSum]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, ih, foldSum, foldSum, Fin.foldl_succ_last]

theorem foldl_and_eq_true {n : ℕ} (P : Fin n → Bool) :
    Fin.foldl n (fun ok i ↦ ok && P i) true = true ↔ ∀ i : Fin n, P i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, Bool.and_eq_true, ih, Fin.forall_fin_succ']

theorem map_matMulZ {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℤ) (N : Matrix (Fin b) (Fin c) ℤ)
    {R : Type*} [Ring R] :
    (matMulZ M N).map (algebraMap ℤ R) = M.map (algebraMap ℤ R) * N.map (algebraMap ℤ R) := by
  ext i j
  simp only [matMulZ, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply, ← sum_univ_eq_foldSum,
    map_sum, map_mul]

theorem map_matPowZ {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ) (k : ℕ) {R : Type*} [Ring R] :
    (matPowZ M k).map (algebraMap ℤ R) = (M.map (algebraMap ℤ R)) ^ k := by
  induction k with
  | zero =>
    ext i j
    by_cases hij : i = j <;> simp [matPowZ, hij]
  | succ k ih =>
    rw [matPowZ, map_matMulZ, ih, pow_succ]

/-- Scaled integer matrix `(k : ℝ)⁻¹ • M.map Int.cast`. -/
def matScaled {a b : Type*} (k : ℤ) (M : Matrix a b ℤ) : Matrix a b ℝ :=
  (k : ℝ)⁻¹ • M.map (algebraMap ℤ ℝ)

theorem matScaled_def {a b : Type*} (k : ℤ) (M : Matrix a b ℤ) :
    matScaled k M = (k : ℝ)⁻¹ • M.map (algebraMap ℤ ℝ) :=
  rfl

/-- Scaled integer matrix over `ℚ`: `(k : ℚ)⁻¹ • M.map Int.cast`. -/
def matScaledQ {a b : Type*} (k : ℤ) (M : Matrix a b ℤ) : Matrix a b ℚ :=
  (k : ℚ)⁻¹ • M.map (algebraMap ℤ ℚ)

theorem matScaled_eq_map {a b : Type*} (k : ℤ) (M : Matrix a b ℤ) :
    matScaled k M = (matScaledQ k M).map (algebraMap ℚ ℝ) := by
  ext i j
  simp [matScaled, matScaledQ, Rat.cast_inv]

/-- Integer Lyapunov certificate lifting `checkIntLyapCert kL kS M L d S = true` to
`(matScaled kM M).IsHurwitzStable` for any `0 < kM`. -/
theorem isHurwitzStable_of_int_lyapunov {N : ℕ} {kM kL kS : ℤ} (hkM : 0 < kM)
    (M L : Matrix (Fin N) (Fin N) ℤ) (d : Fin N → ℤ) (S : Matrix (Fin N) (Fin N) ℤ)
    (hcert : checkIntLyapCert kL kS M L d S = true) :
    (matScaled kM M).IsHurwitzStable := by
  rw [matScaled_eq_map]
  simp only [checkIntLyapCert, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨hkL, hkS⟩, hL_tri_b⟩, hL_diag_b⟩, hd_pos_b⟩, hS_tri_b⟩,
    hS_diag_b⟩, hW_dom_b⟩
  let M_q : Matrix (Fin N) (Fin N) ℚ := matScaledQ kM M
  let L_q : Matrix (Fin N) (Fin N) ℚ := matScaledQ kL L
  let d_q : Fin N → ℚ := fun i ↦ (d i : ℚ)
  let S_q : Matrix (Fin N) (Fin N) ℚ := matScaledQ kS S
  have hL_tri : L_q.IsLowerTriangular := fun i j hij ↦ by
    have hij_nat : i.1 < j.1 := hij
    have hi := ((foldl_and_eq_true _).mp hL_tri_b) i
    have hj := ((foldl_and_eq_true _).mp hi) j
    simp only [hij_nat, ↓reduceIte, beq_iff_eq] at hj
    simp [L_q, matScaledQ, hj]
  have hL_diag : ∀ i : Fin N, L_q i i = 1 := fun i ↦ by
    have hi := ((foldl_and_eq_true _).mp hL_diag_b) i
    rw [beq_iff_eq] at hi
    simp [L_q, matScaledQ, hi, inv_mul_cancel₀ (Int.cast_ne_zero (α := ℚ).mpr hkL.ne')]
  have hd_pos : ∀ i : Fin N, 0 < d_q i := fun i ↦ by
    have hi := ((foldl_and_eq_true _).mp hd_pos_b) i
    exact Int.cast_pos.mpr (decide_eq_true_eq.mp hi)
  have hS_tri : S_q.IsUpperTriangular := fun i j hij ↦ by
    have hij_nat : j.1 < i.1 := hij
    have hi := ((foldl_and_eq_true _).mp hS_tri_b) i
    have hj := ((foldl_and_eq_true _).mp hi) j
    simp only [hij_nat, ↓reduceIte, beq_iff_eq] at hj
    simp [S_q, matScaledQ, hj]
  have hS_diag : ∀ i : Fin N, S_q i i = 1 := fun i ↦ by
    have hi := ((foldl_and_eq_true _).mp hS_diag_b) i
    rw [beq_iff_eq] at hi
    simp [S_q, matScaledQ, hi, inv_mul_cancel₀ (Int.cast_ne_zero (α := ℚ).mpr hkS.ne')]
  have hW_eq : ratLyapunovCongruence M_q L_q d_q S_q =
      ((kM * kL ^ 2 * kS ^ 2 : ℤ) : ℚ)⁻¹ • (intLyapW M L d S).map (algebraMap ℤ ℚ) := by
    set LD_z : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun i j ↦ L i j * d j
    set P_z : Matrix (Fin N) (Fin N) ℤ := matMulZ LD_z Lᵀ
    have hP_eq : L_q * Matrix.diagonal d_q * L_qᵀ =
        ((kL ^ 2 : ℤ) : ℚ)⁻¹ • P_z.map (algebraMap ℤ ℚ) := by
      ext i j
      rw [Matrix.smul_apply]
      conv_lhs => simp only [Matrix.mul_apply]
      conv_rhs => dsimp only [P_z]; rw [map_matMulZ, Matrix.mul_apply]
      simp only [L_q, d_q, matScaledQ, LD_z, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.map_apply, Matrix.diagonal_apply, smul_eq_mul, eq_intCast, Matrix.of_apply,
        Finset.sum_mul]
      have hcomm : (∑ x : Fin N, ∑ y : Fin N,
          ((kL : ℚ)⁻¹ * (L i y : ℚ)) * (if y = x then (d y : ℚ) else 0) *
            ((kL : ℚ)⁻¹ * (L j x : ℚ))) =
          ∑ x : Fin N,
            ((kL : ℚ)⁻¹ * (L i x : ℚ) * (d x : ℚ)) * ((kL : ℚ)⁻¹ * (L j x : ℚ)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [hy])
          (fun hx ↦ absurd (Finset.mem_univ x) hx)]
        simp
      rw [hcomm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      push_cast
      ring
    set Q_z : Matrix (Fin N) (Fin N) ℤ :=
      Matrix.of fun i j ↦ -(matMulZ Mᵀ P_z i j + matMulZ Mᵀ P_z j i)
    have hQ_eq : -(M_qᵀ * (L_q * Matrix.diagonal d_q * L_qᵀ) +
        (L_q * Matrix.diagonal d_q * L_qᵀ) * M_q) =
        ((kM * kL ^ 2 : ℤ) : ℚ)⁻¹ • Q_z.map (algebraMap ℤ ℚ) := by
      rw [hP_eq]
      have hP_symm : (P_z.map (algebraMap ℤ ℚ))ᵀ = P_z.map (algebraMap ℤ ℚ) := by
        ext a b
        rw [Matrix.transpose_apply]
        dsimp only [P_z]
        rw [map_matMulZ, Matrix.mul_apply, Matrix.mul_apply]
        simp only [LD_z, Matrix.map_apply, Matrix.of_apply, Matrix.transpose_apply, eq_intCast]
        refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
      have hPM : P_z.map (algebraMap ℤ ℚ) * M.map (algebraMap ℤ ℚ) =
          (Mᵀ.map (algebraMap ℤ ℚ) * P_z.map (algebraMap ℤ ℚ))ᵀ := by
        rw [Matrix.transpose_mul, hP_symm]
        congr 1
      have hMt : (M.map (algebraMap ℤ ℚ))ᵀ = Mᵀ.map (algebraMap ℤ ℚ) := rfl
      rw [show M_q = (kM : ℚ)⁻¹ • M.map (algebraMap ℤ ℚ) from rfl, Matrix.transpose_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hMt, hPM]
      ext i j
      simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Q_z, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, ← map_matMulZ]
      simp only [eq_intCast]
      push_cast
      ring
    have hSt : (S.map (algebraMap ℤ ℚ))ᵀ = Sᵀ.map (algebraMap ℤ ℚ) := rfl
    rw [ratLyapunovCongruence_def, hQ_eq, show S_q = (kS : ℚ)⁻¹ • S.map (algebraMap ℤ ℚ) from rfl,
      Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      hSt, ← map_matMulZ, Matrix.smul_mul, ← map_matMulZ, smul_smul, smul_smul]
    change _ = ((kM * kL ^ 2 * kS ^ 2 : ℤ) : ℚ)⁻¹ •
      (matMulZ (matMulZ Sᵀ Q_z) S).map (algebraMap ℤ ℚ)
    congr 1
    push_cast
    simp only [mul_inv]
    ring
  have hscale_pos : (0 : ℚ) < ((kM * kL ^ 2 * kS ^ 2 : ℤ) : ℚ) := by positivity
  have hW_dom : ∀ i : Fin N,
      ∑ j ∈ Finset.univ.erase i, |ratLyapunovCongruence M_q L_q d_q S_q i j| <
        ratLyapunovCongruence M_q L_q d_q S_q i i := fun i ↦ by
    have hi := decide_eq_true_eq.mp (((foldl_and_eq_true _).mp hW_dom_b) i)
    have hfold : ∑ j ∈ Finset.univ.erase i, |intLyapW M L d S i j| =
        foldSum (fun j : Fin N ↦ if i == j then (0 : ℤ) else |intLyapW M L d S i j|) := by
      rw [← sum_univ_eq_foldSum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [beq_self_eq_true, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : (i == j) = false := beq_false_of_ne (Finset.mem_erase.mp hj).1.symm
      simp [hne]
    have hlt_z : ∑ j ∈ Finset.univ.erase i, |intLyapW M L d S i j| < intLyapW M L d S i i := by
      rw [hfold]; exact hi
    have hlt_q : (∑ j ∈ Finset.univ.erase i, |(intLyapW M L d S i j : ℚ)|) <
        (intLyapW M L d S i i : ℚ) := by
      simpa only [← Int.cast_abs, Int.cast_sum] using (Int.cast_lt (R := ℚ)).mpr hlt_z
    rw [hW_eq]
    simp only [Matrix.smul_apply, Matrix.map_apply, eq_intCast, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hscale_pos)]
    rw [← Finset.mul_sum]
    exact mul_lt_mul_of_pos_left hlt_q (inv_pos.mpr hscale_pos)
  exact isHurwitzStable_of_rat_lyapunov M_q L_q d_q S_q hL_tri hL_diag hd_pos hS_tri hS_diag
    hW_dom

/-- Closed-loop state matrix `closedLoopA` reindexed to `Fin (n + q)` equals `matScaled kM M_z`
whenever `checkClosedLoopZ ... M_z = true`. -/
theorem closedLoopA_reindex_eq_matScaled {n q m p : ℕ}
    {kM kA kB kC kAK kBK kCK : ℤ} (hkM : kM ≠ 0) (hkA : kA ≠ 0) (hkB : kB ≠ 0)
    (hkC : kC ≠ 0) (hkAK : kAK ≠ 0) (hkBK : kBK ≠ 0) (hkCK : kCK ≠ 0)
    (A_z : Matrix (Fin n) (Fin n) ℤ) (B_z : Matrix (Fin n) (Fin m) ℤ)
    (C_z : Matrix (Fin p) (Fin n) ℤ) (AK_z : Matrix (Fin q) (Fin q) ℤ)
    (BK_z : Matrix (Fin q) (Fin p) ℤ) (CK_z : Matrix (Fin m) (Fin q) ℤ)
    (M_z : Matrix (Fin (n + q)) (Fin (n + q)) ℤ)
    (hcl : checkClosedLoopZ kM kA kB kC kAK kBK kCK A_z B_z C_z AK_z BK_z CK_z M_z = true) :
    (closedLoopA (matScaled kA A_z) (matScaled kB B_z) (matScaled kC C_z)
        (matScaled kAK AK_z) (matScaled kBK BK_z) (matScaled kCK CK_z)).reindex
      finSumFinEquiv finSumFinEquiv = matScaled kM M_z := by
  simp only [checkClosedLoopZ, Bool.and_eq_true, beq_iff_eq] at hcl
  rcases hcl with ⟨⟨⟨⟨hsA, hsBC⟩, hsBKC⟩, hsAK⟩, hmat⟩
  ext i j
  have hij := ((foldl_and_eq_true _).mp ((foldl_and_eq_true _).mp hmat i)) j
  rw [beq_iff_eq] at hij
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  conv_rhs => rw [matScaled, Matrix.smul_apply, Matrix.map_apply, eq_intCast, smul_eq_mul, hij]
  by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
  · have hi_eq : finSumFinEquiv.symm i = Sum.inl ⟨i.1, hi⟩ :=
      finSumFinEquiv.symm_apply_eq.mpr (by ext; simp)
    have hj_eq : finSumFinEquiv.symm j = Sum.inl ⟨j.1, hj⟩ :=
      finSumFinEquiv.symm_apply_eq.mpr (by ext; simp)
    rw [hi_eq, hj_eq, closedLoopA_def, Matrix.fromBlocks_apply₁₁]
    simp only [hi, hj, ↓reduceDIte, matScaled, Matrix.smul_apply, Matrix.map_apply, eq_intCast,
      smul_eq_mul, Int.cast_mul]
    have hs : ((kM / kA : ℤ) : ℝ) * (kA : ℝ) = (kM : ℝ) := by exact_mod_cast hsA
    have hkr : (kM : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkM
    have hkar : (kA : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkA
    field_simp [hkr, hkar]
    linear_combination -(A_z ⟨i.1, hi⟩ ⟨j.1, hj⟩ : ℝ) * hs
  · have hi_eq : finSumFinEquiv.symm i = Sum.inl ⟨i.1, hi⟩ :=
      finSumFinEquiv.symm_apply_eq.mpr (by ext; simp)
    have hj_lt : j.1 - n < q := Nat.sub_lt_left_of_lt_add (not_lt.mp hj) j.2
    have hj_eq : finSumFinEquiv.symm j = Sum.inr ⟨j.1 - n, hj_lt⟩ :=
      finSumFinEquiv.symm_apply_eq.mpr (by ext; simp [Nat.add_sub_cancel' (not_lt.mp hj)])
    rw [hi_eq, hj_eq, closedLoopA_def, Matrix.fromBlocks_apply₁₂]
    simp only [hi, hj, ↓reduceDIte, matScaled, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.map_apply, eq_intCast, smul_eq_mul, Int.cast_mul]
    have hsum : (∑ x : Fin m, (kB : ℝ)⁻¹ * (B_z ⟨i.1, hi⟩ x : ℝ) *
        ((kCK : ℝ)⁻¹ * (CK_z x ⟨j.1 - n, hj_lt⟩ : ℝ))) =
        ((kB : ℝ)⁻¹ * (kCK : ℝ)⁻¹) * (matMulZ B_z CK_z ⟨i.1, hi⟩ ⟨j.1 - n, hj_lt⟩ : ℝ) := by
      simp only [matMulZ, Matrix.of_apply, ← sum_univ_eq_foldSum, Int.cast_sum, Int.cast_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum]
    have hs : ((kM / (kB * kCK) : ℤ) : ℝ) * ((kB : ℝ) * (kCK : ℝ)) = (kM : ℝ) := by
      exact_mod_cast hsBC
    have hkr : (kM : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkM
    have hkbr : (kB : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkB
    have hkckr : (kCK : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkCK
    field_simp [hkr, hkbr, hkckr]
    linear_combination -(matMulZ B_z CK_z ⟨i.1, hi⟩ ⟨j.1 - n, hj_lt⟩ : ℝ) * hs
  · have hi_lt : i.1 - n < q := Nat.sub_lt_left_of_lt_add (not_lt.mp hi) i.2
    have hi_eq : finSumFinEquiv.symm i = Sum.inr ⟨i.1 - n, hi_lt⟩ :=
      finSumFinEquiv.symm_apply_eq.mpr (by ext; simp [Nat.add_sub_cancel' (not_lt.mp hi)])
    have hj_eq : finSumFinEquiv.symm j = Sum.inl ⟨j.1, hj⟩ :=
      finSumFinEquiv.symm_apply_eq.mpr (by ext; simp)
    rw [hi_eq, hj_eq, closedLoopA_def, Matrix.fromBlocks_apply₂₁]
    simp only [hi, hj, ↓reduceDIte, matScaled, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.map_apply, eq_intCast, smul_eq_mul, Int.cast_mul]
    have hsum : (∑ x : Fin p, (kBK : ℝ)⁻¹ * (BK_z ⟨i.1 - n, hi_lt⟩ x : ℝ) *
        ((kC : ℝ)⁻¹ * (C_z x ⟨j.1, hj⟩ : ℝ))) =
        ((kBK : ℝ)⁻¹ * (kC : ℝ)⁻¹) * (matMulZ BK_z C_z ⟨i.1 - n, hi_lt⟩ ⟨j.1, hj⟩ : ℝ) := by
      simp only [matMulZ, Matrix.of_apply, ← sum_univ_eq_foldSum, Int.cast_sum, Int.cast_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum]
    have hs : ((kM / (kBK * kC) : ℤ) : ℝ) * ((kBK : ℝ) * (kC : ℝ)) = (kM : ℝ) := by
      exact_mod_cast hsBKC
    have hkr : (kM : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkM
    have hkbkr : (kBK : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkBK
    have hkcr : (kC : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkC
    field_simp [hkr, hkbkr, hkcr]
    linear_combination -(matMulZ BK_z C_z ⟨i.1 - n, hi_lt⟩ ⟨j.1, hj⟩ : ℝ) * hs
  · have hi_lt : i.1 - n < q := Nat.sub_lt_left_of_lt_add (not_lt.mp hi) i.2
    have hj_lt : j.1 - n < q := Nat.sub_lt_left_of_lt_add (not_lt.mp hj) j.2
    have hi_eq : finSumFinEquiv.symm i = Sum.inr ⟨i.1 - n, hi_lt⟩ :=
      finSumFinEquiv.symm_apply_eq.mpr (by ext; simp [Nat.add_sub_cancel' (not_lt.mp hi)])
    have hj_eq : finSumFinEquiv.symm j = Sum.inr ⟨j.1 - n, hj_lt⟩ :=
      finSumFinEquiv.symm_apply_eq.mpr (by ext; simp [Nat.add_sub_cancel' (not_lt.mp hj)])
    rw [hi_eq, hj_eq, closedLoopA_def, Matrix.fromBlocks_apply₂₂]
    simp only [hi, hj, ↓reduceDIte, matScaled, Matrix.smul_apply, Matrix.map_apply, eq_intCast,
      smul_eq_mul, Int.cast_mul]
    have hs : ((kM / kAK : ℤ) : ℝ) * (kAK : ℝ) = (kM : ℝ) := by exact_mod_cast hsAK
    have hkr : (kM : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkM
    have hkakr : (kAK : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkAK
    field_simp [hkr, hkakr]
    linear_combination -(AK_z ⟨i.1 - n, hi_lt⟩ ⟨j.1 - n, hj_lt⟩ : ℝ) * hs

/-- Closed-loop stability certificate lifting `checkClosedLoopZ` + `checkIntLyapCert` directly to
`IsInternallyStabilizing (matScaled kA A_z) ...`. -/
theorem isHurwitzStable_closedLoopA_of_int_lyapunov {n q m p : ℕ}
    {kM kA kB kC kAK kBK kCK kL kS : ℤ} (hkM : 0 < kM) (hkA : kA ≠ 0) (hkB : kB ≠ 0)
    (hkC : kC ≠ 0) (hkAK : kAK ≠ 0) (hkBK : kBK ≠ 0) (hkCK : kCK ≠ 0)
    (A_z : Matrix (Fin n) (Fin n) ℤ) (B_z : Matrix (Fin n) (Fin m) ℤ)
    (C_z : Matrix (Fin p) (Fin n) ℤ) (AK_z : Matrix (Fin q) (Fin q) ℤ)
    (BK_z : Matrix (Fin q) (Fin p) ℤ) (CK_z : Matrix (Fin m) (Fin q) ℤ)
    (M_z L_z : Matrix (Fin (n + q)) (Fin (n + q)) ℤ) (d_z : Fin (n + q) → ℤ)
    (S_z : Matrix (Fin (n + q)) (Fin (n + q)) ℤ)
    (hcl : checkClosedLoopZ kM kA kB kC kAK kBK kCK A_z B_z C_z AK_z BK_z CK_z M_z = true)
    (hcert : checkIntLyapCert kL kS M_z L_z d_z S_z = true) :
    IsInternallyStabilizing (matScaled kA A_z) (matScaled kB B_z) (matScaled kC C_z)
      (matScaled kAK AK_z) (matScaled kBK BK_z) (matScaled kCK CK_z) := by
  have hM_hurw : (matScaled kM M_z).IsHurwitzStable :=
    isHurwitzStable_of_int_lyapunov hkM M_z L_z d_z S_z hcert
  have hre := closedLoopA_reindex_eq_matScaled hkM.ne' hkA hkB hkC hkAK hkBK hkCK
    A_z B_z C_z AK_z BK_z CK_z M_z hcl
  rw [isInternallyStabilizing_def, Matrix.isHurwitzStable_iff,
    ← Matrix.charpoly_reindex finSumFinEquiv, hre]
  exact Matrix.isHurwitzStable_iff.mp hM_hurw

end LiftedLyapunovAndClosedLoop

end

end Papers.arxiv_2211_16291
