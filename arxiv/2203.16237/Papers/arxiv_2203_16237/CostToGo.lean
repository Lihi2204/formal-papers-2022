module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aren Karapetyan, Andrea Iannelli, John
   Lygeros, "On the Regret of $\mathcal{H}_{\infty}$ Control", arXiv:2203.16237,
   https://arxiv.org/abs/2203.16237. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Papers.arxiv_2203_16237.Defs
public import Papers.arxiv_2203_16237.SpectralAndLyapunov

import Mathlib.Algebra.Order.Star.Real

/-!
# Extended Quadratic Cost-to-Go (Finite Horizon)

Formalizes Lemma 2 (, `main.tex:280-312`, `main.tex:430-437`) in the finite
horizon for Aren Karapetyan, Andrea Iannelli, and John Lygeros, *On the Regret of
$\mathcal{H}_{\infty}$ Control* (`arXiv:2203.16237`).

## Source correspondence

- `main.tex:280-312`: extended quadratic
  representation of the finite-horizon cost-to-go under linear state-feedback laws.
- `main.tex:430-445`: backward Lyapunov recursion, state transition
  matrices, and finite-horizon time-varying quadratic cost-to-go.
-/

public section

namespace Papers.arxiv_2203_16237

open Filter Matrix
open scoped Topology InnerProductSpace Matrix Matrix.Norms.L2Operator

section PrivateHelpers

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Finite n] [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), vecMul_transpose]

private lemma dotProduct_mulVec_left {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_mulVec, vecMul_transpose]

private lemma isSymm_add_dotProduct_mulVec_add {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.IsSymm) (x y : n → ℝ) :
    (x + y) ⬝ᵥ (S *ᵥ (x + y)) =
      x ⬝ᵥ (S *ᵥ x) + 2 * (x ⬝ᵥ (S *ᵥ y)) + y ⬝ᵥ (S *ᵥ y) := by
  have hcomm : y ⬝ᵥ (S *ᵥ x) = x ⬝ᵥ (S *ᵥ y) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← vecMul_transpose, hS.eq]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcomm]
  ring

end PrivateHelpers

/-! ### State transition composition and finite-horizon quadratic cost-to-go -/

section StateTransitionProperties

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- At equal endpoints $t_0 = t_0$, `stateTransition F t₀ t₀ = 1`. -/
lemma stateTransition_self (F : ℕ → Matrix n n ℝ) (t₀ : ℕ) :
    stateTransition F t₀ t₀ = 1 :=
  stateTransition_of_le F le_rfl

/-- Single-step transition `stateTransition F (t + 1) t = F t`. -/
lemma stateTransition_succ_self (F : ℕ → Matrix n n ℝ) (t : ℕ) :
    stateTransition F (t + 1) t = F t := by
  rw [stateTransition_succ_of_le F le_rfl, stateTransition_self, Matrix.mul_one]

/-- Semigroup composition
`stateTransition F t₂ t₀ = stateTransition F t₂ t₁ * stateTransition F t₁ t₀`
for $t_0 \le t_1 \le t_2$. -/
theorem stateTransition_mul_stateTransition (F : ℕ → Matrix n n ℝ) {t₀ t₁ t₂ : ℕ}
    (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂) :
    stateTransition F t₂ t₀ = stateTransition F t₂ t₁ * stateTransition F t₁ t₀ := by
  induction t₂ with
  | zero =>
    have ht₀ : t₀ = 0 := Nat.eq_zero_of_le_zero (h01.trans h12)
    have ht₁ : t₁ = 0 := Nat.eq_zero_of_le_zero h12
    subst ht₀ ht₁
    simp
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · simp
    · have hk1 : t₁ ≤ k := Nat.le_of_lt_succ hlt
      have hk0 : t₀ ≤ k := h01.trans hk1
      rw [stateTransition_succ_of_le F hk0, stateTransition_succ_of_le F hk1, ih hk1,
        Matrix.mul_assoc]

/-- Right-factor extraction `stateTransition F t (i + 1) * F i = stateTransition F t i` for
$i + 1 \le t$. -/
theorem stateTransition_mul_right (F : ℕ → Matrix n n ℝ) {i t : ℕ} (hit : i + 1 ≤ t) :
    stateTransition F t (i + 1) * F i = stateTransition F t i := by
  rw [← stateTransition_succ_self F i,
    ← stateTransition_mul_stateTransition F (Nat.le_succ i) hit]

/-- For a constant matrix sequence `fun _ ↦ F`, `stateTransition (fun _ ↦ F) (i + k) i = F ^ k`. -/
@[simp]
theorem stateTransition_const (F : Matrix n n ℝ) (i k : ℕ) :
    stateTransition (fun _ ↦ F) (i + k) i = F ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, stateTransition_succ_of_le _ (Nat.le_add_right i k), ih, pow_succ']

end StateTransitionProperties

section FiniteHorizonCostToGo

variable {n m : Type*} [Fintype n] [Fintype m]

private def lyapunovBackwardAux (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (K : ℕ → Matrix m n ℝ) (T : ℕ) : ℕ → Matrix n n ℝ
  | 0 => QT
  | k + 1 =>
    let i := T - (k + 1)
    let Fi := A - B * K i
    Fiᵀ * lyapunovBackwardAux A B Q R QT K T k * Fi + Q + (K i)ᵀ * R * K i

/-- Backward Lyapunov value matrix $P_i$ along a time-varying feedback gain sequence $K_t$ on
$[0, T]$, with $P_T = Q_T$ and $P_i = F_i^\top P_{i+1} F_i + Q + K_i^\top R K_i$ for $i < T$
(`main.tex:301`, `main.tex:432`). -/
def lyapunovBackwardIter (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (K : ℕ → Matrix m n ℝ) (T i : ℕ) : Matrix n n ℝ :=
  lyapunovBackwardAux A B Q R QT K T (T - i)

/-- At $i \ge T$, `lyapunovBackwardIter` equals $Q_T$. -/
@[simp]
lemma lyapunovBackwardIter_of_le (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (K : ℕ → Matrix m n ℝ) (T : ℕ) {i : ℕ} (hi : T ≤ i) :
    lyapunovBackwardIter A B Q R QT K T i = QT := by
  simp [lyapunovBackwardIter, Nat.sub_eq_zero_of_le hi, lyapunovBackwardAux]

/-- At $i = T$, `lyapunovBackwardIter` equals $Q_T$. -/
lemma lyapunovBackwardIter_self (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (K : ℕ → Matrix m n ℝ) (T : ℕ) :
    lyapunovBackwardIter A B Q R QT K T T = QT :=
  lyapunovBackwardIter_of_le A B Q R QT K T le_rfl

/-- Backward one-step recursion for `lyapunovBackwardIter` when $i < T$. -/
theorem lyapunovBackwardIter_of_lt (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (K : ℕ → Matrix m n ℝ) (T : ℕ) {i : ℕ} (hi : i < T) :
    lyapunovBackwardIter A B Q R QT K T i =
      (A - B * K i)ᵀ * lyapunovBackwardIter A B Q R QT K T (i + 1) * (A - B * K i) +
        Q + (K i)ᵀ * R * K i := by
  have hsub : T - i = (T - (i + 1)) + 1 := by omega
  have hidx : T - ((T - (i + 1)) + 1) = i := by omega
  simp only [lyapunovBackwardIter, hsub, lyapunovBackwardAux, hidx]

/-- For a constant gain sequence `fun _ ↦ K`, `lyapunovBackwardIter` equals forward `lyapunovIter`
evaluated at remaining steps `T - i`. -/
theorem lyapunovBackwardIter_const (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (K : Matrix m n ℝ) (T i : ℕ) :
    lyapunovBackwardIter A B Q R QT (fun _ ↦ K) T i =
      lyapunovIter (A - B * K) (Q + Kᵀ * R * K) QT (T - i) := by
  obtain ⟨k, hk⟩ : ∃ k, T - i = k := ⟨T - i, rfl⟩
  induction k generalizing i with
  | zero =>
    rw [hk, lyapunovIter_zero]
    exact lyapunovBackwardIter_of_le A B Q R QT (fun _ ↦ K) T (Nat.sub_eq_zero_iff_le.mp hk)
  | succ k ih =>
    have hi : i < T := by omega
    have hk' : T - (i + 1) = k := by omega
    rw [hk, lyapunovIter_succ, lyapunovBackwardIter_of_lt A B Q R QT (fun _ ↦ K) T hi,
      ih (i := i + 1) hk', hk', add_assoc]

/-- Symmetry of `lyapunovBackwardIter` whenever $Q$, $R$, and $Q_T$ are symmetric. -/
theorem isSymm_lyapunovBackwardIter (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QT : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hQT : QT.IsSymm)
    (K : ℕ → Matrix m n ℝ) (T i : ℕ) :
    (lyapunovBackwardIter A B Q R QT K T i).IsSymm := by
  obtain ⟨k, hk⟩ : ∃ k, T - i = k := ⟨T - i, rfl⟩
  induction k generalizing i with
  | zero =>
    rw [lyapunovBackwardIter_of_le A B Q R QT K T (Nat.sub_eq_zero_iff_le.mp hk)]
    exact hQT
  | succ k ih =>
    have hi : i < T := by omega
    rw [lyapunovBackwardIter_of_lt A B Q R QT K T hi]
    exact ((isSymm_transpose_mul_mul (A - B * K i) (ih (i + 1) (by omega))).add hQ).add
      (isSymm_transpose_mul_mul (K i) hR)

/-- Positive semidefiniteness of `lyapunovBackwardIter` whenever $Q \succeq 0$, $R \succ 0$, and
$Q_T \succeq 0$. -/
theorem posSemidef_lyapunovBackwardIter (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QT : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQT : QT.PosSemidef)
    (K : ℕ → Matrix m n ℝ) (T i : ℕ) :
    (lyapunovBackwardIter A B Q R QT K T i).PosSemidef := by
  obtain ⟨k, hk⟩ : ∃ k, T - i = k := ⟨T - i, rfl⟩
  induction k generalizing i with
  | zero =>
    rw [lyapunovBackwardIter_of_le A B Q R QT K T (Nat.sub_eq_zero_iff_le.mp hk)]
    exact hQT
  | succ k ih =>
    have hi : i < T := by omega
    rw [lyapunovBackwardIter_of_lt A B Q R QT K T hi]
    exact ((posSemidef_transpose_mul_mul (A - B * K i) (ih (i + 1) (by omega))).add hQ).add
      (posSemidef_transpose_mul_mul (K i) hR.posSemidef)

/-- Finite-horizon linear cost-to-go vector
$v_i = 2 \sum_{j=0}^{T - i - 1} \Phi(i + j + 1, i)^\top P_{i + j + 1} w_{i + j}$
(`main.tex:308`, `main.tex:435`). -/
def costToGoLinearFinite [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (K : ℕ → Matrix m n ℝ) (T : ℕ) (w : ℕ → n → ℝ) (i : ℕ) : n → ℝ :=
  (2 : ℝ) • ∑ j ∈ Finset.range (T - i),
    (stateTransition (fun t ↦ A - B * K t) (i + j + 1) i)ᵀ *ᵥ
      (lyapunovBackwardIter A B Q R QT K T (i + j + 1) *ᵥ w (i + j))

/-- Definitional formula for `costToGoLinearFinite`. -/
theorem costToGoLinearFinite_def [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (K : ℕ → Matrix m n ℝ) (T : ℕ) (w : ℕ → n → ℝ) (i : ℕ) :
    costToGoLinearFinite A B Q R QT K T w i =
      (2 : ℝ) • ∑ j ∈ Finset.range (T - i),
        (stateTransition (fun t ↦ A - B * K t) (i + j + 1) i)ᵀ *ᵥ
          (lyapunovBackwardIter A B Q R QT K T (i + j + 1) *ᵥ w (i + j)) := by
  unfold costToGoLinearFinite
  rfl

/-- At $i \ge T$, `costToGoLinearFinite` vanishes. -/
@[simp]
lemma costToGoLinearFinite_of_le [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (K : ℕ → Matrix m n ℝ) (T : ℕ) (w : ℕ → n → ℝ) {i : ℕ} (hi : T ≤ i) :
    costToGoLinearFinite A B Q R QT K T w i = 0 := by
  simp [costToGoLinearFinite, Nat.sub_eq_zero_of_le hi]

/-- At $i = T$, `costToGoLinearFinite` vanishes. -/
lemma costToGoLinearFinite_self [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (K : ℕ → Matrix m n ℝ) (T : ℕ) (w : ℕ → n → ℝ) :
    costToGoLinearFinite A B Q R QT K T w T = 0 :=
  costToGoLinearFinite_of_le A B Q R QT K T w le_rfl

/-- Backward one-step recursion $v_i = F_i^\top (2 P_{i+1} w_i + v_{i+1})$ for $i < T$
(`main.tex:302`). -/
theorem costToGoLinearFinite_of_lt [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (K : ℕ → Matrix m n ℝ) (T : ℕ) (w : ℕ → n → ℝ) {i : ℕ} (hi : i < T) :
    costToGoLinearFinite A B Q R QT K T w i =
      (A - B * K i)ᵀ *ᵥ
        ((2 : ℝ) • (lyapunovBackwardIter A B Q R QT K T (i + 1) *ᵥ w i) +
          costToGoLinearFinite A B Q R QT K T w (i + 1)) := by
  let F : ℕ → Matrix n n ℝ := fun t ↦ A - B * K t
  let P : ℕ → Matrix n n ℝ := lyapunovBackwardIter A B Q R QT K T
  have hsub : T - i = (T - (i + 1)) + 1 := by omega
  change (2 : ℝ) • ∑ j ∈ Finset.range (T - i),
    (stateTransition F (i + j + 1) i)ᵀ *ᵥ (P (i + j + 1) *ᵥ w (i + j)) =
      (F i)ᵀ *ᵥ ((2 : ℝ) • (P (i + 1) *ᵥ w i) +
        (2 : ℝ) • ∑ j ∈ Finset.range (T - (i + 1)),
          (stateTransition F (i + 1 + j + 1) (i + 1))ᵀ *ᵥ (P (i + 1 + j + 1) *ᵥ w (i + 1 + j)))
  rw [hsub, Finset.sum_range_succ']
  simp only [Nat.add_zero, stateTransition_succ_self, ← smul_add, mulVec_smul, mulVec_add]
  congr 1
  rw [add_comm, add_left_cancel_iff]
  have hsum_vec : (F i)ᵀ *ᵥ ∑ j ∈ Finset.range (T - (i + 1)),
      (stateTransition F (i + 1 + j + 1) (i + 1))ᵀ *ᵥ (P (i + 1 + j + 1) *ᵥ w (i + 1 + j)) =
      ∑ j ∈ Finset.range (T - (i + 1)),
        (F i)ᵀ *ᵥ ((stateTransition F (i + 1 + j + 1) (i + 1))ᵀ *ᵥ
          (P (i + 1 + j + 1) *ᵥ w (i + 1 + j))) := by
    ext a
    simp only [mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hsum_vec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hidx : i + (j + 1) + 1 = i + 1 + j + 1 := by omega
  have hidx2 : i + (j + 1) = i + 1 + j := by omega
  rw [hidx, hidx2, ← stateTransition_mul_right F (by omega : i + 1 ≤ i + 1 + j + 1),
    transpose_mul, ← mulVec_mulVec]

private def costToGoConstAux [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (K : ℕ → Matrix m n ℝ) (T : ℕ) (w : ℕ → n → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    let i := T - (k + 1)
    costToGoConstAux A B Q R QT K T w k +
      w i ⬝ᵥ costToGoLinearFinite A B Q R QT K T w (i + 1) +
      w i ⬝ᵥ (lyapunovBackwardIter A B Q R QT K T (i + 1) *ᵥ w i)

/-- Finite-horizon scalar cost-to-go offset $q_i$ with $q_T = 0$ and
$q_i = q_{i+1} + w_i^\top v_{i+1} + w_i^\top P_{i+1} w_i$ (`main.tex:302`, `main.tex:436`). -/
def costToGoConstFinite [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (K : ℕ → Matrix m n ℝ) (T : ℕ) (w : ℕ → n → ℝ) (i : ℕ) : ℝ :=
  costToGoConstAux A B Q R QT K T w (T - i)

/-- At $i \ge T$, `costToGoConstFinite` vanishes. -/
@[simp]
lemma costToGoConstFinite_of_le [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (K : ℕ → Matrix m n ℝ) (T : ℕ) (w : ℕ → n → ℝ) {i : ℕ} (hi : T ≤ i) :
    costToGoConstFinite A B Q R QT K T w i = 0 := by
  simp [costToGoConstFinite, Nat.sub_eq_zero_of_le hi, costToGoConstAux]

/-- At $i = T$, `costToGoConstFinite` vanishes. -/
lemma costToGoConstFinite_self [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (K : ℕ → Matrix m n ℝ) (T : ℕ) (w : ℕ → n → ℝ) :
    costToGoConstFinite A B Q R QT K T w T = 0 :=
  costToGoConstFinite_of_le A B Q R QT K T w le_rfl

/-- Backward one-step recursion for `costToGoConstFinite` when $i < T$. -/
theorem costToGoConstFinite_of_lt [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (K : ℕ → Matrix m n ℝ) (T : ℕ) (w : ℕ → n → ℝ) {i : ℕ} (hi : i < T) :
    costToGoConstFinite A B Q R QT K T w i =
      costToGoConstFinite A B Q R QT K T w (i + 1) +
        w i ⬝ᵥ costToGoLinearFinite A B Q R QT K T w (i + 1) +
        w i ⬝ᵥ (lyapunovBackwardIter A B Q R QT K T (i + 1) *ᵥ w i) := by
  have hsub : T - i = (T - (i + 1)) + 1 := by omega
  have hidx : T - ((T - (i + 1)) + 1) = i := by omega
  simp only [costToGoConstFinite, hsub, costToGoConstAux, hidx]

/-- Closed-sum expansion of `costToGoConstFinite` from step $i \le T$ to $T$. -/
theorem costToGoConstFinite_eq_sum [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (K : ℕ → Matrix m n ℝ) (T : ℕ) (w : ℕ → n → ℝ) {i : ℕ} (hi : i ≤ T) :
    costToGoConstFinite A B Q R QT K T w i =
      ∑ j ∈ Finset.range (T - i),
        (w (i + j) ⬝ᵥ costToGoLinearFinite A B Q R QT K T w (i + j + 1) +
          w (i + j) ⬝ᵥ (lyapunovBackwardIter A B Q R QT K T (i + j + 1) *ᵥ w (i + j))) := by
  obtain ⟨k, hk⟩ : ∃ k, T - i = k := ⟨T - i, rfl⟩
  induction k generalizing i with
  | zero =>
    have hit : i = T := by omega
    subst hit
    simp
  | succ k ih =>
    have hilt : i < T := by omega
    have hk' : T - (i + 1) = k := by omega
    rw [costToGoConstFinite_of_lt A B Q R QT K T w hilt,
      ih (i := i + 1) (by omega) hk', hk, hk', Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have hshift : ∀ j : ℕ, i + 1 + j = i + (j + 1) := fun j ↦ by omega
    simp_rw [hshift]
    ring

private lemma costToGo_step_of_lt {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QT : Matrix n n ℝ}
    {i T : ℕ} (hi : i < T) (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) :
    costToGo Q R QT i T x u =
      x i ⬝ᵥ (Q *ᵥ x i) + u i ⬝ᵥ (R *ᵥ u i) + costToGo Q R QT (i + 1) T x u := by
  simp only [costToGo_def]
  rw [Finset.sum_eq_sum_Ico_succ_bot hi]
  ring

private lemma single_step_feedback_quadratic {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pnext : Matrix n n ℝ}
    (hPnext : Pnext.IsSymm) (K : Matrix m n ℝ) (x w vnext : n → ℝ) (qnext : ℝ) :
    x ⬝ᵥ (Q *ᵥ x) + (-(K *ᵥ x)) ⬝ᵥ (R *ᵥ (-(K *ᵥ x))) +
        ((A *ᵥ x + B *ᵥ (-(K *ᵥ x)) + w) ⬝ᵥ
            (Pnext *ᵥ (A *ᵥ x + B *ᵥ (-(K *ᵥ x)) + w)) +
          (A *ᵥ x + B *ᵥ (-(K *ᵥ x)) + w) ⬝ᵥ vnext + qnext) =
      x ⬝ᵥ (((A - B * K)ᵀ * Pnext * (A - B * K) + Q + Kᵀ * R * K) *ᵥ x) +
        x ⬝ᵥ ((A - B * K)ᵀ *ᵥ ((2 : ℝ) • (Pnext *ᵥ w) + vnext)) +
        (qnext + w ⬝ᵥ vnext + w ⬝ᵥ (Pnext *ᵥ w)) := by
  have hxnext : A *ᵥ x + B *ᵥ (-(K *ᵥ x)) + w = (A - B * K) *ᵥ x + w := by
    rw [mulVec_neg, sub_mulVec, mulVec_mulVec]
    abel
  have hPquad : (A *ᵥ x + B *ᵥ (-(K *ᵥ x)) + w) ⬝ᵥ
      (Pnext *ᵥ (A *ᵥ x + B *ᵥ (-(K *ᵥ x)) + w)) =
      x ⬝ᵥ (((A - B * K)ᵀ * Pnext * (A - B * K)) *ᵥ x) +
        (2 : ℝ) * (x ⬝ᵥ ((A - B * K)ᵀ *ᵥ (Pnext *ᵥ w))) +
        w ⬝ᵥ (Pnext *ᵥ w) := by
    rw [hxnext, isSymm_add_dotProduct_mulVec_add hPnext,
      dotProduct_transpose_mul_mul_mulVec (A - B * K) Pnext x,
      dotProduct_mulVec_left (A - B * K) x (Pnext *ᵥ w)]
  have hvlin : (A *ᵥ x + B *ᵥ (-(K *ᵥ x)) + w) ⬝ᵥ vnext =
      x ⬝ᵥ ((A - B * K)ᵀ *ᵥ vnext) + w ⬝ᵥ vnext := by
    rw [hxnext, add_dotProduct, dotProduct_mulVec_left]
  have huquad : (-(K *ᵥ x)) ⬝ᵥ (R *ᵥ (-(K *ᵥ x))) = x ⬝ᵥ ((Kᵀ * R * K) *ᵥ x) := by
    rw [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
      dotProduct_transpose_mul_mul_mulVec K R x]
  have hqtot : x ⬝ᵥ (((A - B * K)ᵀ * Pnext * (A - B * K) + Q + Kᵀ * R * K) *ᵥ x) =
      x ⬝ᵥ (((A - B * K)ᵀ * Pnext * (A - B * K)) *ᵥ x) + x ⬝ᵥ (Q *ᵥ x) +
        x ⬝ᵥ ((Kᵀ * R * K) *ᵥ x) := by
    simp only [add_mulVec, dotProduct_add]
  have hvtot : x ⬝ᵥ ((A - B * K)ᵀ *ᵥ ((2 : ℝ) • (Pnext *ᵥ w) + vnext)) =
      (2 : ℝ) * (x ⬝ᵥ ((A - B * K)ᵀ *ᵥ (Pnext *ᵥ w))) + x ⬝ᵥ ((A - B * K)ᵀ *ᵥ vnext) := by
    rw [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hPquad, hvlin, huquad, hqtot, hvtot]
  ring

/-- **Finite-horizon Lemma 2 (, `main.tex:301-304`, `main.tex:430-437`)**:
along any time-varying linear state-feedback law $\kappa_t(x) = -K_t x$, the finite-horizon
cost-to-go over $[i, T]$ is an exact extended quadratic form in $x_i$. -/
theorem costToGo_timeFeedback_eq_quadratic [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QT : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hQT : QT.IsSymm)
    (K : ℕ → Matrix m n ℝ) (T : ℕ) (w : ℕ → n → ℝ) {i : ℕ} (hi : i ≤ T) (x : n → ℝ) :
    let κ : ℕ → (n → ℝ) → (m → ℝ) := fun t y ↦ -(K t *ᵥ y)
    costToGo Q R QT i T
        (fun t ↦ feedbackTrajectoryFrom A B κ i x w (t - i))
        (feedbackControl A B κ i x w) =
      x ⬝ᵥ (lyapunovBackwardIter A B Q R QT K T i *ᵥ x) +
        x ⬝ᵥ costToGoLinearFinite A B Q R QT K T w i +
        costToGoConstFinite A B Q R QT K T w i := by
  intro κ
  obtain ⟨k, hk⟩ : ∃ k, T - i = k := ⟨T - i, rfl⟩
  induction k generalizing i x with
  | zero =>
    have hit : i = T := by omega
    subst hit
    simp [costToGo_self]
  | succ k ih =>
    have hilt : i < T := by omega
    let xseq : ℕ → n → ℝ := fun t ↦ feedbackTrajectoryFrom A B κ i x w (t - i)
    let useq : ℕ → m → ℝ := feedbackControl A B κ i x w
    have hxseq_i : xseq i = x := by simp [xseq]
    have huseq_i : useq i = -(K i *ᵥ x) := by simp [useq, feedbackControl_apply, κ]
    have hxseq_succ : xseq (i + 1) = A *ᵥ x + B *ᵥ (-(K i *ᵥ x)) + w i := by
      have hsub : i + 1 - i = 1 := by omega
      simp [xseq, hsub, κ]
    have htail : costToGo Q R QT (i + 1) T xseq useq =
        costToGo Q R QT (i + 1) T
          (fun t ↦ feedbackTrajectoryFrom A B κ (i + 1) (xseq (i + 1)) w (t - (i + 1)))
          (feedbackControl A B κ (i + 1) (xseq (i + 1)) w) := by
      have hshift : ∀ s : ℕ,
          feedbackTrajectoryFrom A B κ i x w (s + 1) =
            feedbackTrajectoryFrom A B κ (i + 1) (xseq (i + 1)) w s := by
        intro s
        induction s with
        | zero => simp [xseq]
        | succ s ihs =>
          have hidx : i + (s + 1) = i + 1 + s := by omega
          have hstep : feedbackTrajectoryFrom A B κ i x w (s + 1 + 1) =
              A *ᵥ feedbackTrajectoryFrom A B κ i x w (s + 1) +
                B *ᵥ κ (i + (s + 1)) (feedbackTrajectoryFrom A B κ i x w (s + 1)) +
                w (i + (s + 1)) := feedbackTrajectoryFrom_succ A B κ i x w (s + 1)
          rw [hstep, ihs, hidx, feedbackTrajectoryFrom_succ]
      have hxagree : ∀ t ∈ Finset.Icc (i + 1) T,
          xseq t = feedbackTrajectoryFrom A B κ (i + 1) (xseq (i + 1)) w (t - (i + 1)) := by
        intro t ht
        have hit1 : i + 1 ≤ t := (Finset.mem_Icc.mp ht).1
        have hsub : t - i = (t - (i + 1)) + 1 := by omega
        dsimp only [xseq]
        rw [hsub, hshift]
      have huagree : ∀ t ∈ Finset.Ico (i + 1) T,
          useq t = feedbackControl A B κ (i + 1) (xseq (i + 1)) w t := by
        intro t ht
        rcases Finset.mem_Ico.mp ht with ⟨hit1, htT⟩
        simp only [useq, feedbackControl_apply]
        congr 1
        exact hxagree t (Finset.mem_Icc.mpr ⟨hit1, Nat.le_of_lt htT⟩)
      simp only [costToGo_def]
      rw [hxagree T (Finset.mem_Icc.mpr ⟨hilt, le_rfl⟩)]
      congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rcases Finset.mem_Ico.mp ht with ⟨hit1, htT⟩
      rw [hxagree t (Finset.mem_Icc.mpr ⟨hit1, Nat.le_of_lt htT⟩), huagree t ht]
    rw [costToGo_step_of_lt hilt xseq useq, hxseq_i, huseq_i, htail,
      ih (i := i + 1) (by omega) (xseq (i + 1)) (by omega), hxseq_succ,
      lyapunovBackwardIter_of_lt A B Q R QT K T hilt,
      costToGoLinearFinite_of_lt A B Q R QT K T w hilt,
      costToGoConstFinite_of_lt A B Q R QT K T w hilt]
    exact single_step_feedback_quadratic
      (isSymm_lyapunovBackwardIter A B hQ hR hQT K T (i + 1)) (K i) x (w i)
      (costToGoLinearFinite A B Q R QT K T w (i + 1))
      (costToGoConstFinite A B Q R QT K T w (i + 1))

private lemma policyTrajectory_timeFeedback_eq_feedbackTrajectoryFrom
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : ℕ → Matrix m n ℝ)
    (x₀ : n → ℝ) (w : ℕ → n → ℝ) (t : ℕ) :
    policyTrajectory A B x₀ (timeFeedbackPolicy K) w t =
      feedbackTrajectoryFrom A B (fun s y ↦ -(K s *ᵥ y)) 0 x₀ w t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp [policyTrajectory_succ, timeFeedbackPolicy_apply, ih]

/-- Finite-horizon total cost specialization of `costToGo_timeFeedback_eq_quadratic` at $i = 0$. -/
theorem finiteHorizonCost_timeFeedback_eq_quadratic [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QT : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hQT : QT.IsSymm)
    (K : ℕ → Matrix m n ℝ) (T : ℕ) (x₀ : n → ℝ) (w : ℕ → n → ℝ) :
    finiteHorizonCost A B Q R QT T x₀ (policyControl A B x₀ (timeFeedbackPolicy K) w) w =
      x₀ ⬝ᵥ (lyapunovBackwardIter A B Q R QT K T 0 *ᵥ x₀) +
        x₀ ⬝ᵥ costToGoLinearFinite A B Q R QT K T w 0 +
        costToGoConstFinite A B Q R QT K T w 0 := by
  have htraj : ∀ t : ℕ,
      disturbedTrajectory A B x₀ (policyControl A B x₀ (timeFeedbackPolicy K) w) w t =
        feedbackTrajectoryFrom A B (fun s y ↦ -(K s *ᵥ y)) 0 x₀ w t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [disturbedTrajectory_succ, ih, policyControl_apply, timeFeedbackPolicy_apply,
        policyTrajectory_timeFeedback_eq_feedbackTrajectoryFrom, feedbackTrajectoryFrom_succ]
      simp
  have hctrl : ∀ t : ℕ,
      policyControl A B x₀ (timeFeedbackPolicy K) w t =
        feedbackControl A B (fun s y ↦ -(K s *ᵥ y)) 0 x₀ w t := by
    intro t
    simp [policyControl_apply, timeFeedbackPolicy_apply, feedbackControl_apply,
      policyTrajectory_timeFeedback_eq_feedbackTrajectoryFrom]
  have hcost : finiteHorizonCost A B Q R QT T x₀ (policyControl A B x₀ (timeFeedbackPolicy K) w) w =
      costToGo Q R QT 0 T
        (fun t ↦ feedbackTrajectoryFrom A B (fun s y ↦ -(K s *ᵥ y)) 0 x₀ w (t - 0))
        (feedbackControl A B (fun s y ↦ -(K s *ᵥ y)) 0 x₀ w) := by
    simp only [finiteHorizonCost_def, costToGo_def, Nat.Ico_zero_eq_range, Nat.sub_zero,
      htraj, hctrl]
  rw [hcost]
  exact costToGo_timeFeedback_eq_quadratic A B hQ hR hQT K T w (Nat.zero_le T) x₀

end FiniteHorizonCostToGo

end Papers.arxiv_2203_16237

end
