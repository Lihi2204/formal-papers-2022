module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuo Kuniba, Grégoire Misguich, Vincent
   Pasquier, "Current correlations, Drude weights and large deviations in a box-ball system",
   arXiv:2201.13126, https://arxiv.org/abs/2201.13126, DOI:
   https://doi.org/10.1088/1751-8121/ac6d8c. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import Papers.arxiv_2201_13126.PeriodicDynamics
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Transfer Matrix Calculation of Equal-Time Current Fluctuations

Formalization of the transfer matrix calculation for equal-time current fluctuations in the
periodic box-ball system (Section 2.7 `\ref{ssec:f}`, Table `\ref{tab:drude}`, and Appendix B
`\ref{sec:TM}`, `\ref{propagator}`--`\ref{eq:conjectured_f}` of `arXiv:2201.13126`):

1. Vertex transfer matrices $\mathbb{L}^b(y)$ and $\mathbb{L}^z(y)$ on `Fin (l + 1)`.
2. Exact finite-$L$ trace identities and odd-$L$ / off-half-filling reduction.
3. Markov chain invariant weights, primitivity of `transferMatrix l z y`, Perron--Frobenius
   power convergence, log-trace thermodynamic limit, and mean ball current `ballCurrentTM l z`.
4. Implicit-function $C^2$ Perron branch `(Λ(ε), v(ε))`, cumulant derivatives, and complete proof
   of conjecture (\ref{eq:conjectured_f}) for all $l \in \mathbb{N}$ ($l \ge 1$), $z > 0$,
   $z \ne 1$, with $l = 1$ reduction, $z \leftrightarrow z^{-1}$ duality, and Table 3 checks.

## Formalization Notes

None.
-/

public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2201_13126

namespace BoxBallSystem

/-! ### 1. Vertex Transfer Matrices and $\mathbb{L}^z(y)$ -/

/-- Deformed vertex transfer matrix $\mathbb{L}^b(y)$ on carrier loads `Fin (l + 1)` for
north vertical occupancy `b : Bool` and current fugacity `y : ℝ`. -/
noncomputable def vertexTransfer (l : ℕ) (b : Bool) (y : ℝ) :
    Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ :=
  Matrix.of fun i j ↦ if (carrierStep l i b).1 = j then y ^ i.val else 0

/-- Definitional equality for `BoxBallSystem.vertexTransfer`. -/
theorem vertexTransfer_def (l : ℕ) (b : Bool) (y : ℝ) :
    vertexTransfer l b y =
      Matrix.of fun i j ↦ if (carrierStep l i b).1 = j then y ^ i.val else 0 := by rfl

/-- Entry formula for `BoxBallSystem.vertexTransfer`. -/
@[simp, grind =]
theorem vertexTransfer_apply (l : ℕ) (b : Bool) (y : ℝ) (i j : Fin (l + 1)) :
    vertexTransfer l b y i j = if (carrierStep l i b).1 = j then y ^ i.val else 0 := by rfl

/-- Nonnegativity of `vertexTransfer` entries for `0 ≤ y`. -/
theorem vertexTransfer_nonneg (l : ℕ) (b : Bool) {y : ℝ} (hy : 0 ≤ y) (i j : Fin (l + 1)) :
    0 ≤ vertexTransfer l b y i j := by
  rw [vertexTransfer_apply]
  split_ifs
  · exact pow_nonneg hy _
  · exact le_rfl

/-- Factoring out `y ^ i.val` from `vertexTransfer l b y`. -/
theorem vertexTransfer_eq_pow_mul_one (l : ℕ) (b : Bool) (y : ℝ) (i j : Fin (l + 1)) :
    vertexTransfer l b y i j = y ^ i.val * vertexTransfer l b 1 i j := by
  rw [vertexTransfer_apply, vertexTransfer_apply]; split_ifs <;> simp

/-- At `y = 1`, `vertexTransfer l b 1` is a 0-1 vertex matrix. -/
theorem vertexTransfer_one_eq_zero_or_one (l : ℕ) (b : Bool) (i j : Fin (l + 1)) :
    vertexTransfer l b 1 i j = 0 ∨ vertexTransfer l b 1 i j = 1 := by
  rw [vertexTransfer_apply]; split_ifs <;> simp

/-- At `y = 1`, each row of `vertexTransfer l b 1` has a unique `1` at `(carrierStep l i b).1`. -/
theorem vertexTransfer_one_unique_row (l : ℕ) (b : Bool) (i : Fin (l + 1)) :
    ∃! j : Fin (l + 1), vertexTransfer l b 1 i j = 1 := by
  refine ⟨(carrierStep l i b).1, by simp, fun j hj ↦ ?_⟩
  dsimp only at hj; rw [vertexTransfer_apply] at hj; split_ifs at hj with h
  · exact h.symm
  · norm_num at hj

/-- At `y = 1`, every row sum of `vertexTransfer l b 1` equals `1`. -/
theorem vertexTransfer_one_rowSum (l : ℕ) (b : Bool) (i : Fin (l + 1)) :
    ∑ j : Fin (l + 1), vertexTransfer l b 1 i j = 1 := by simp [vertexTransfer_apply]

/-- Ball- and current-fugacity transfer matrix
$\mathbb{L}^z(y) = \mathbb{L}^0(y) + z \mathbb{L}^1(y)$ on carrier loads `Fin (l + 1)`. -/
noncomputable def transferMatrix (l : ℕ) (z y : ℝ) : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ :=
  vertexTransfer l false y + z • vertexTransfer l true y

/-- Definitional equality for `BoxBallSystem.transferMatrix`. -/
theorem transferMatrix_def (l : ℕ) (z y : ℝ) :
    transferMatrix l z y = vertexTransfer l false y + z • vertexTransfer l true y := by rfl

/-- Entry formula for `BoxBallSystem.transferMatrix`. -/
@[simp, grind =]
theorem transferMatrix_apply (l : ℕ) (z y : ℝ) (i j : Fin (l + 1)) :
    transferMatrix l z y i j =
      vertexTransfer l false y i j + z * vertexTransfer l true y i j := by rfl

/-- Factoring out `y ^ i.val` from row `i` of `transferMatrix l z y`. -/
theorem transferMatrix_eq_pow_mul_one (l : ℕ) (z y : ℝ) (i j : Fin (l + 1)) :
    transferMatrix l z y i j = y ^ i.val * transferMatrix l z 1 i j := by
  rw [transferMatrix_apply, vertexTransfer_eq_pow_mul_one l false,
    vertexTransfer_eq_pow_mul_one l true, transferMatrix_apply]; ring

/-- Nonnegativity of `transferMatrix l z y` entries for `0 ≤ z` and `0 ≤ y`. -/
theorem transferMatrix_nonneg (l : ℕ) {z y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y)
    (i j : Fin (l + 1)) : 0 ≤ transferMatrix l z y i j :=
  add_nonneg (vertexTransfer_nonneg l false hy i j)
    (mul_nonneg hz (vertexTransfer_nonneg l true hy i j))

/-- Row `0` of $\mathbb{L}^z(y)$ for `1 ≤ l`:
$\langle 0 | \mathbb{L}^z(y) = \langle 0 | + z \langle 1 |$. -/
theorem transferMatrix_apply_zero {l : ℕ} (hl : 1 ≤ l) (z y : ℝ) (j : Fin (l + 1)) :
    transferMatrix l z y 0 j =
      (if j = 0 then 1 else 0) + (if j = ⟨1, Nat.succ_lt_succ hl⟩ then z else 0) := by
  rw [transferMatrix_apply, vertexTransfer_apply, vertexTransfer_apply, carrierStep_false_zero,
    carrierStep_true_of_lt (c := (0 : Fin (l + 1))) (by simp; omega)]; simp [eq_comm]

/-- Interior row `n` (`0 < n < l`) of $\mathbb{L}^z(y)$:
$\langle n | \mathbb{L}^z(y) = y^n \langle n - 1 | + z y^n \langle n + 1 |$. -/
theorem transferMatrix_apply_mid {l : ℕ} {n : Fin (l + 1)} (hn0 : 0 < n.val) (hnl : n.val < l)
    (z y : ℝ) (j : Fin (l + 1)) :
    transferMatrix l z y n j =
      (if j = ⟨n.val - 1, by omega⟩ then y ^ n.val else 0) +
        (if j = ⟨n.val + 1, Nat.succ_lt_succ hnl⟩ then z * y ^ n.val else 0) := by
  rw [transferMatrix_apply, vertexTransfer_apply, vertexTransfer_apply,
    carrierStep_false_of_pos hn0, carrierStep_true_of_lt hnl]
  simp only [eq_comm, mul_ite, mul_zero]

/-- Boundary row `l` of $\mathbb{L}^z(y)$ for `1 ≤ l`:
$\langle l | \mathbb{L}^z(y) = y^l \langle l - 1 | + z y^l \langle l |$. -/
theorem transferMatrix_apply_last {l : ℕ} (hl : 1 ≤ l) (z y : ℝ) (j : Fin (l + 1)) :
    transferMatrix l z y (Fin.last l) j =
      (if j = ⟨l - 1, by omega⟩ then y ^ l else 0) +
        (if j = Fin.last l then z * y ^ l else 0) := by
  rw [transferMatrix_apply, vertexTransfer_apply, vertexTransfer_apply,
    carrierStep_false_of_pos (c := Fin.last l) (by simp; omega), carrierStep_true_last]
  simp only [Fin.val_last, eq_comm, mul_ite, mul_zero]

/-- Explicit $l = 3$ $4 \times 4$ matrix form of $\mathbb{L}^z(y)$ from Appendix B. -/
theorem transferMatrix_three_eq (z y : ℝ) :
    transferMatrix 3 z y =
      Matrix.of ![![1, z, 0, 0], ![y, 0, z * y, 0], ![0, y ^ 2, 0, z * y ^ 2],
        ![0, 0, y ^ 3, z * y ^ 3]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [transferMatrix_apply, vertexTransfer_apply, carrierStep_def]

private theorem sum_transferMatrix_one_col {l : ℕ} (hl : 1 ≤ l) (z : ℝ) (f : Fin (l + 1) → ℝ)
    (j : Fin (l + 1)) :
    ∑ i : Fin (l + 1), transferMatrix l z 1 i j * f i =
      if j.val = 0 then f 0 + f ⟨1, Nat.succ_lt_succ hl⟩
      else if hjl : j.val < l then
        f ⟨j.val + 1, Nat.succ_lt_succ hjl⟩ +
          z * f ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      else z * f ⟨l - 1, by omega⟩ + z * f (Fin.last l) := by
  have hf (i : Fin (l + 1)) : vertexTransfer l false 1 i j * f i =
      if i.val - 1 = j.val then f i else 0 := by
    rw [vertexTransfer_apply]; simp [Fin.ext_iff, carrierStep_false_fst_val]
  have ht (i : Fin (l + 1)) : z * vertexTransfer l true 1 i j * f i =
      if min l (i.val + 1) = j.val then z * f i else 0 := by
    rw [vertexTransfer_apply]; simp [Fin.ext_iff, carrierStep_true_fst_val]
  simp_rw [transferMatrix_apply, add_mul, Finset.sum_add_distrib, hf, ht]
  have hpair (a b : Fin (l + 1)) (hab : a ≠ b) (g : Fin (l + 1) → ℝ) :
      ∑ i : Fin (l + 1), (if i = a ∨ i = b then g i else 0) = g a + g b := by
    rw [← Finset.sum_filter, show Finset.univ.filter (fun i ↦ i = a ∨ i = b) = {a, b} from
      by ext i; simp, Finset.sum_pair hab]
  split_ifs with hj0 hjl
  · let u1 : Fin (l + 1) := ⟨1, Nat.succ_lt_succ hl⟩
    have h1 (i : Fin (l + 1)) : (i.val - 1 = j.val) ↔ i = 0 ∨ i = u1 := by
      simp only [Fin.ext_iff, Fin.val_zero, u1]; omega
    rw [Finset.sum_congr rfl fun i _ ↦ if_congr (h1 i) rfl rfl,
      hpair 0 u1 (by simp [Fin.ext_iff, u1]),
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega, add_zero]
  · have h1 (i : Fin (l + 1)) : (i.val - 1 = j.val) ↔ i = ⟨j.val + 1, Nat.succ_lt_succ hjl⟩ :=
      by simp only [Fin.ext_iff]; omega
    have h2 (i : Fin (l + 1)) : (min l (i.val + 1) = j.val) ↔
        i = ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ := by
      simp only [Fin.ext_iff]; have := j.isLt; omega
    rw [Finset.sum_congr rfl fun i _ ↦ if_congr (h1 i) rfl rfl,
      Finset.sum_congr rfl fun i _ ↦ if_congr (h2 i) rfl rfl]; simp
  · let l1 : Fin (l + 1) := ⟨l - 1, by omega⟩
    have h2 (i : Fin (l + 1)) : (min l (i.val + 1) = j.val) ↔ i = l1 ∨ i = Fin.last l := by
      simp only [Fin.ext_iff, Fin.val_last, l1]; have := i.isLt; have := j.isLt; omega
    rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ by have := i.isLt; omega,
      zero_add, Finset.sum_congr rfl fun i _ ↦ if_congr (h2 i) rfl rfl,
      hpair l1 (Fin.last l) (by simp [Fin.ext_iff, l1]; omega)]

/-- Combined row sum of `vertexTransfer l false 1 + vertexTransfer l true 1` equals `2`. -/
theorem vertexTransfer_one_add_rowSum (l : ℕ) (i : Fin (l + 1)) :
    ∑ j : Fin (l + 1), (vertexTransfer l false 1 i j + vertexTransfer l true 1 i j) = 2 := by
  rw [Finset.sum_add_distrib, vertexTransfer_one_rowSum, vertexTransfer_one_rowSum]; norm_num

/-- Combined column sum of `vertexTransfer l false 1 + vertexTransfer l true 1` equals `2`. -/
theorem vertexTransfer_one_add_colSum (l : ℕ) (j : Fin (l + 1)) :
    ∑ i : Fin (l + 1), (vertexTransfer l false 1 i j + vertexTransfer l true 1 i j) = 2 := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0; simp [vertexTransfer_apply, carrierStep_def]; norm_num
  · have h := sum_transferMatrix_one_col hl 1 (fun _ ↦ 1) j
    simp only [transferMatrix_apply, one_mul, mul_one] at h; rw [h]; split_ifs <;> norm_num

/-! ### 2. Exact Finite-$L$ Trace Identities -/

/-- Total carrier load encountered along a Boolean word `w`, starting from west load `c`. -/
def passLoadSum (l : ℕ) (c : Fin (l + 1)) : List Bool → ℕ
  | [] => 0
  | b :: bs => c.val + passLoadSum l (carrierStep l c b).1 bs

/-- Definitional equality for `BoxBallSystem.passLoadSum`. -/
theorem passLoadSum_def (l : ℕ) (c : Fin (l + 1)) (w : List Bool) :
    passLoadSum l c w = match w with
      | [] => 0
      | b :: bs => c.val + passLoadSum l (carrierStep l c b).1 bs := by cases w <;> rfl

@[simp, grind =]
theorem passLoadSum_nil (l : ℕ) (c : Fin (l + 1)) : passLoadSum l c [] = 0 := by rfl

@[simp, grind =]
theorem passLoadSum_cons (l : ℕ) (c : Fin (l + 1)) (b : Bool) (bs : List Bool) :
    passLoadSum l c (b :: bs) = c.val + passLoadSum l (carrierStep l c b).1 bs := by rfl

/-- Concatenation law for `BoxBallSystem.passLoadSum`. -/
theorem passLoadSum_append (l : ℕ) (c : Fin (l + 1)) (w₁ w₂ : List Bool) :
    passLoadSum l c (w₁ ++ w₂) =
      passLoadSum l c w₁ + passLoadSum l (carrierPass l c w₁).1 w₂ := by
  induction w₁ generalizing c with
  | nil => simp
  | cons b bs ih => simp only [List.cons_append, passLoadSum_cons, carrierPass_cons, ih, add_assoc]

/-- Product of vertex transfer matrices along a Boolean word `w`. -/
noncomputable def wordTransfer (l : ℕ) (y : ℝ) :
    List Bool → Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ
  | [] => 1
  | b :: bs => vertexTransfer l b y * wordTransfer l y bs

/-- Definitional equality for `BoxBallSystem.wordTransfer`. -/
theorem wordTransfer_def (l : ℕ) (y : ℝ) (w : List Bool) :
    wordTransfer l y w = match w with
      | [] => 1
      | b :: bs => vertexTransfer l b y * wordTransfer l y bs := by cases w <;> rfl

@[simp, grind =]
theorem wordTransfer_nil (l : ℕ) (y : ℝ) : wordTransfer l y [] = 1 := by rfl

@[simp, grind =]
theorem wordTransfer_cons (l : ℕ) (y : ℝ) (b : Bool) (bs : List Bool) :
    wordTransfer l y (b :: bs) = vertexTransfer l b y * wordTransfer l y bs := by rfl

/-- Matrix elements of `wordTransfer l y w` track `(carrierPass l u w).1` and `y ^ passLoadSum`. -/
theorem wordTransfer_apply (l : ℕ) (y : ℝ) (w : List Bool) (u v : Fin (l + 1)) :
    wordTransfer l y w u v =
      if (carrierPass l u w).1 = v then y ^ passLoadSum l u w else 0 := by
  induction w generalizing u with
  | nil => simp [Matrix.one_apply]
  | cons b bs ih =>
    rw [wordTransfer_cons, Matrix.mul_apply]; simp_rw [vertexTransfer_apply, ih]
    rw [Finset.sum_eq_single (carrierStep l u b).1]
    · simp only [↓reduceIte, carrierPass_cons, passLoadSum_cons, pow_add]; split_ifs <;> ring
    · intro k _ hk; simp [hk.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

private def configConsEquiv (L : ℕ) : Bool × PeriodicConfig L ≃ PeriodicConfig (L + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun s := (s 0, Fin.tail s)
  left_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)
  right_inv _ := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i

/-- Expansion of `transferMatrix l z y ^ L` as a weighted sum over `PeriodicConfig L`. -/
theorem transferMatrix_pow_eq_sum (l L : ℕ) (z y : ℝ) :
    transferMatrix l z y ^ L =
      ∑ s : PeriodicConfig L, z ^ ballCount s • wordTransfer l y (List.ofFn s) := by
  induction L with
  | zero =>
    have hu : (Finset.univ : Finset (PeriodicConfig 0)) = {![]} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact funext fun i ↦ Fin.elim0 i
    rw [hu]; simp [ballCount_def]
  | succ L ih =>
    rw [pow_succ', ih, transferMatrix_def, add_mul, smul_mul_assoc, Finset.mul_sum,
      Finset.mul_sum, Finset.smul_sum, ← (configConsEquiv L).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    conv_rhs => rw [add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun s _ ↦ ?_
    · simp [ballCount_def, Fin.sum_univ_succ, configConsEquiv, List.ofFn_succ]
    · simp [ballCount_def, Fin.sum_univ_succ, configConsEquiv, List.ofFn_succ, pow_add, smul_smul]

/-- Exact finite-$L$ trace identity (`\ref{propagator}`) for all $l, L \in \mathbb{N}$,
$z, y \in \mathbb{R}$. -/
theorem trace_transferMatrix_pow (l L : ℕ) (z y : ℝ) :
    Matrix.trace (transferMatrix l z y ^ L) =
      ∑ s : PeriodicConfig L, z ^ ballCount s *
        ∑ u : Fin (l + 1), if (carrierPass l u (List.ofFn s)).1 = u then
          y ^ passLoadSum l u (List.ofFn s) else 0 := by
  rw [transferMatrix_pow_eq_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace]
  congr 1; exact Finset.sum_congr rfl fun u _ ↦ wordTransfer_apply l y (List.ofFn s) u u

private theorem passLoadSum_periodicCarrier_take (l L : ℕ) (s : PeriodicConfig L) :
    ∀ {k : ℕ} (hk : k ≤ L),
      passLoadSum l (CrystalElem.equivFin l (periodicCarrier l s)) ((List.ofFn s).take k) =
        ∑ i : Fin k, bbsCarrierLoad l s (Fin.castLE (Nat.le_succ_of_le hk) i)
  | 0, _ => by simp
  | k + 1, hk => by
    let kf : Fin L := ⟨k, hk⟩
    have htake : (List.ofFn s).take (k + 1) = (List.ofFn s).take k ++ [s kf] := by
      simpa only [prefixWord_def, Fin.val_succ, Fin.val_castSucc] using prefixWord_succ s kf
    have hpass : (carrierPass l (CrystalElem.equivFin l (periodicCarrier l s))
        ((List.ofFn s).take k)).1 = CrystalElem.equivFin l (carrierAt l s kf.castSucc) := by
      have hcc := congr_arg Prod.fst
        (chainCarrier_chainOutput_eq_carrierPass (periodicCarrier l s) (prefixWord s kf.castSucc))
      dsimp only at hcc; rw [← carrierAt_def, prefixWord_def] at hcc; exact hcc.symm
    rw [htake, passLoadSum_append, passLoadSum_periodicCarrier_take l L s (Nat.le_of_lt hk),
      hpass]
    simp only [passLoadSum_cons, passLoadSum_nil, Nat.add_zero, CrystalElem.equivFin_apply_val,
      ← bbsCarrierLoad_def, Fin.sum_univ_castSucc]; rfl

/-- Total carrier load along the periodic evolution matches
`∑ x : Fin L, bbsCarrierLoad l s x.castSucc`. -/
theorem passLoadSum_periodicCarrier (l L : ℕ) (s : PeriodicConfig L) :
    passLoadSum l (CrystalElem.equivFin l (periodicCarrier l s)) (List.ofFn s) =
      ∑ x : Fin L, bbsCarrierLoad l s x.castSucc := by
  have h := passLoadSum_periodicCarrier_take l L s le_rfl
  rwa [List.take_of_length_le (by simp : (List.ofFn s).length ≤ L)] at h

/-- Unique-carrier simplification of the trace summand off half-filling (`2 * ballCount s ≠ L`). -/
theorem sum_wordTransfer_diag_of_two_mul_balls_ne (l : ℕ) {L : ℕ} {s : PeriodicConfig L}
    (hs : 2 * ballCount s ≠ L) (y : ℝ) :
    (∑ u : Fin (l + 1), if (carrierPass l u (List.ofFn s)).1 = u then
        y ^ passLoadSum l u (List.ofFn s) else 0) =
      y ^ (∑ x : Fin L, bbsCarrierLoad l s x.castSucc) := by
  let u₀ : Fin (l + 1) := CrystalElem.equivFin l (periodicCarrier l s)
  have hu₀ : (carrierPass l u₀ (List.ofFn s)).1 = u₀ :=
    (isPeriodicCarrier_iff_carrierPass l L s (periodicCarrier l s)).mp
      (isPeriodicCarrier_periodicCarrier l s)
  rw [Finset.sum_eq_single u₀]
  · simp only [u₀, hu₀, ↓reduceIte, passLoadSum_periodicCarrier]
  · intro u _ hne
    refine ite_eq_right_iff.mpr fun hu ↦ ?_
    have his : IsPeriodicCarrier l L s ((CrystalElem.equivFin l).symm u) := by
      rw [isPeriodicCarrier_iff_carrierPass, Equiv.apply_symm_apply]; exact hu
    exact absurd (congr_arg (CrystalElem.equivFin l)
      (periodicCarrier_eq_of_isPeriodicCarrier hs his)) hne
  · intro h; exact absurd (Finset.mem_univ u₀) h

/-- Exact finite-$L$ trace identity for odd ring length `L` (no half-filling ambiguity). -/
theorem trace_transferMatrix_pow_of_odd (l : ℕ) {L : ℕ} (hL : Odd L) (z y : ℝ) :
    Matrix.trace (transferMatrix l z y ^ L) =
      ∑ s : PeriodicConfig L,
        z ^ ballCount s * y ^ (∑ x : Fin L, bbsCarrierLoad l s x.castSucc) := by
  rw [trace_transferMatrix_pow]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [sum_wordTransfer_diag_of_two_mul_balls_ne l (by obtain ⟨m, rfl⟩ := hL; omega) y]

private theorem sum_pow_ballCount (z : ℝ) :
    ∀ L : ℕ, ∑ s : PeriodicConfig L, z ^ ballCount s = (1 + z) ^ L
  | 0 => by
    have hu : (Finset.univ : Finset (PeriodicConfig 0)) = {![]} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact funext fun i ↦ Fin.elim0 i
    rw [hu]; simp [ballCount_def]
  | L + 1 => by
    rw [← (configConsEquiv L).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    conv_lhs => rw [add_comm]
    have hf (b : Bool) : ∑ s : PeriodicConfig L, z ^ ballCount (configConsEquiv L (b, s)) =
        (if b then z else 1) * (1 + z) ^ L := by
      rw [← sum_pow_ballCount z L, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      cases b <;> simp [ballCount_def, Fin.sum_univ_succ, configConsEquiv, pow_add]
    rw [hf false, hf true]; simp [pow_succ']; ring

/-- At `y = 1` and odd `L`, `Matrix.trace (transferMatrix l z 1 ^ L) = (1 + z) ^ L`. -/
theorem trace_transferMatrix_pow_one_of_odd (l : ℕ) {L : ℕ} (hL : Odd L) (z : ℝ) :
    Matrix.trace (transferMatrix l z 1 ^ L) = (1 + z) ^ L := by
  rw [trace_transferMatrix_pow_of_odd l hL z 1]; simp [sum_pow_ballCount]

/-! ### 3. Markov Chain, Primitivity, and Perron--Frobenius Limit -/

/-- Unnormalized invariant carrier weight $\pi_k(z) = z^k$ on `Fin (l + 1)`. -/
noncomputable def piWeight (l : ℕ) (z : ℝ) (k : Fin (l + 1)) : ℝ := z ^ k.val

/-- Definitional equality for `BoxBallSystem.piWeight`. -/
theorem piWeight_def (l : ℕ) (z : ℝ) (k : Fin (l + 1)) : piWeight l z k = z ^ k.val := by rfl

@[simp, grind =]
theorem piWeight_apply (l : ℕ) (z : ℝ) (k : Fin (l + 1)) : piWeight l z k = z ^ k.val := by rfl

/-- Normalization constant $Z_0(l, z) = \sum_{k=0}^l z^k$. -/
noncomputable def partitionZ (l : ℕ) (z : ℝ) : ℝ := ∑ k : Fin (l + 1), z ^ k.val

/-- Definitional equality for `BoxBallSystem.partitionZ`. -/
theorem partitionZ_def (l : ℕ) (z : ℝ) : partitionZ l z = ∑ k : Fin (l + 1), z ^ k.val := by rfl

/-- Strict positivity of `partitionZ l z` for `0 ≤ z`. -/
theorem partitionZ_pos (l : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 < partitionZ l z :=
  partitionZ_def l z ▸ Finset.sum_pos' (fun k _ ↦ pow_nonneg hz k.val)
    ⟨0, Finset.mem_univ 0, by simp⟩

/-- Geometric sum formula for `partitionZ l z` when `z ≠ 1`. -/
theorem partitionZ_eq (l : ℕ) {z : ℝ} (hz : z ≠ 1) :
    partitionZ l z = (1 - z ^ (l + 1)) / (1 - z) := by
  rw [partitionZ_def, Fin.sum_univ_eq_sum_range (fun k ↦ z ^ k), geom_sum_eq hz]
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  field_simp; ring

/-- Right eigenvector `(fun _ ↦ 1)` of `transferMatrix l z 1` with eigenvalue `1 + z`. -/
theorem transferMatrix_mulVec_one (l : ℕ) (z : ℝ) :
    transferMatrix l z 1 *ᵥ (fun _ ↦ (1 : ℝ)) = (1 + z) • (fun _ ↦ (1 : ℝ)) := by
  ext i; simp only [mulVec, dotProduct, mul_one, transferMatrix_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, vertexTransfer_one_rowSum]

/-- Left eigenvector `piWeight l z` (`z ^ k`) of `transferMatrix l z 1` with eigenvalue `1 + z`. -/
theorem transferMatrix_transpose_mulVec_piWeight (l : ℕ) (z : ℝ) :
    (transferMatrix l z 1)ᵀ *ᵥ piWeight l z = (1 + z) • piWeight l z := by
  ext j; simp only [mulVec, dotProduct, transpose_apply, piWeight_apply, Pi.smul_apply, smul_eq_mul]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0; simp [transferMatrix_apply, vertexTransfer_apply, carrierStep_def]
  · rw [sum_transferMatrix_one_col hl z (fun k ↦ z ^ k.val) j]; split_ifs with hj0 hjl
    · simp [hj0]
    · have hj1 : (j.val - 1) + 1 = j.val := by omega
      dsimp only; rw [pow_succ', ← pow_succ' z (j.val - 1), hj1]; ring
    · have hjlast : j.val = l := by have := j.isLt; omega
      simp only [Fin.val_last, hjlast, ← pow_succ', show l - 1 + 1 = l by omega]; ring

private theorem transferMatrix_zero_zero_pos (l : ℕ) {z y : ℝ} (hz : 0 ≤ z) (hy : 0 < y) :
    0 < transferMatrix l z y 0 0 := by
  rw [transferMatrix_apply, vertexTransfer_apply, carrierStep_false_zero]
  simpa using add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg hz (vertexTransfer_nonneg l true hy.le 0 0))

private theorem transferMatrix_last_last_pos (l : ℕ) {z y : ℝ} (hz : 0 < z) (hy : 0 < y) :
    0 < transferMatrix l z y (Fin.last l) (Fin.last l) := by
  rw [transferMatrix_apply, vertexTransfer_apply l true, carrierStep_true_last]
  simp only [↓reduceIte, Fin.val_last]
  exact add_pos_of_nonneg_of_pos
    (vertexTransfer_nonneg l false hy.le _ _) (mul_pos hz (pow_pos hy l))

private theorem transferMatrix_pow_self_pos {l : ℕ} {A : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) {a : Fin (l + 1)} (ha : 0 < A a a) : ∀ m : ℕ, 0 < (A ^ m) a a
  | 0 => by simp
  | m + 1 => by simpa only [Nat.add_comm] using
      Matrix.pow_apply_add_pos_of_pos hnn (by simpa using ha) (transferMatrix_pow_self_pos hnn ha m)

private theorem transferMatrix_pow_down_pos (l : ℕ) {z y : ℝ} (hz : 0 ≤ z) (hy : 0 < y) :
    ∀ d a (ha : a + d ≤ l), 0 < (transferMatrix l z y ^ d) ⟨a + d, by omega⟩ ⟨a, by omega⟩
  | 0, a, ha => by simp
  | d + 1, a, ha => by
    have hstep : 0 < transferMatrix l z y ⟨a + (d + 1), by omega⟩ ⟨a + d, by omega⟩ := by
      rw [transferMatrix_apply, vertexTransfer_apply, ite_eq_left_iff.mpr fun h ↦
        absurd (Fin.ext (by simp [carrierStep_false_fst_val])) h]
      exact add_pos_of_pos_of_nonneg (pow_pos hy _)
        (mul_nonneg hz (vertexTransfer_nonneg l true hy.le _ _))
    simpa only [Nat.add_comm] using Matrix.pow_apply_add_pos_of_pos
      (transferMatrix_nonneg l hz hy.le) (by simpa using hstep)
      (transferMatrix_pow_down_pos l hz hy d a (by omega))

private theorem transferMatrix_pow_up_pos (l : ℕ) {z y : ℝ} (hz : 0 < z) (hy : 0 < y) :
    ∀ d a (ha : a + d ≤ l), 0 < (transferMatrix l z y ^ d) ⟨a, by omega⟩ ⟨a + d, by omega⟩
  | 0, a, ha => by simp
  | d + 1, a, ha => by
    have hstep : 0 < transferMatrix l z y ⟨a + d, by omega⟩ ⟨a + (d + 1), by omega⟩ := by
      rw [transferMatrix_apply, vertexTransfer_apply l true, ite_eq_left_iff.mpr fun h ↦
        absurd (Fin.ext (by simp [carrierStep_true_fst_val]; omega)) h]
      exact add_pos_of_nonneg_of_pos (vertexTransfer_nonneg l false hy.le _ _)
        (mul_pos hz (pow_pos hy _))
    exact Matrix.pow_apply_add_pos_of_pos (transferMatrix_nonneg l hz.le hy.le)
      (transferMatrix_pow_up_pos l hz hy d a (by omega)) (by simpa using hstep)

/-- All entries of `(transferMatrix l z y) ^ (l + 1)` are strictly positive for `0 < z`, `0 < y`. -/
theorem transferMatrix_pow_succ_pos (l : ℕ) {z y : ℝ} (hz : 0 < z) (hy : 0 < y)
    (i j : Fin (l + 1)) : 0 < (transferMatrix l z y ^ (l + 1)) i j := by
  have hnn := transferMatrix_nonneg l hz.le hy.le
  have hi_le : i.val ≤ l := Nat.le_of_lt_succ i.isLt
  have hj_le : j.val ≤ l := Nat.le_of_lt_succ j.isLt
  by_cases hsum : i.val + j.val ≤ l + 1
  · have h1 := transferMatrix_pow_down_pos l hz.le hy i.val 0 (by omega)
    have h3 := transferMatrix_pow_up_pos l hz hy j.val 0 (by omega)
    simp only [Nat.zero_add, Fin.eta] at h1 h3
    have h := Matrix.pow_apply_add_pos_of_pos hnn (Matrix.pow_apply_add_pos_of_pos hnn h1
      (transferMatrix_pow_self_pos hnn (transferMatrix_zero_zero_pos l hz.le hy)
        (l + 1 - (i.val + j.val)))) h3
    rwa [show i.val + (l + 1 - (i.val + j.val)) + j.val = l + 1 by omega] at h
  · have h1 := transferMatrix_pow_up_pos l hz hy (l - i.val) i.val (by omega)
    have h3 := transferMatrix_pow_down_pos l hz.le hy (l - j.val) j.val (by omega)
    rw [show (⟨i.val + (l - i.val), by omega⟩ : Fin (l + 1)) = Fin.last l from
        Fin.ext (by simp; omega), Fin.eta] at h1
    rw [show (⟨j.val + (l - j.val), by omega⟩ : Fin (l + 1)) = Fin.last l from
        Fin.ext (by simp; omega), Fin.eta] at h3
    have h := Matrix.pow_apply_add_pos_of_pos hnn (Matrix.pow_apply_add_pos_of_pos hnn h1
      (transferMatrix_pow_self_pos hnn (transferMatrix_last_last_pos l hz hy)
        (l + 1 - ((l - i.val) + (l - j.val))))) h3
    rwa [show (l - i.val) + (l + 1 - ((l - i.val) + (l - j.val))) + (l - j.val) = l + 1
      by omega] at h

/-- Primitivity of `transferMatrix l z y` for all `l : ℕ`, `0 < z`, `0 < y`. -/
theorem transferMatrix_isPrimitive (l : ℕ) {z y : ℝ} (hz : 0 < z) (hy : 0 < y) :
    (transferMatrix l z y).IsPrimitive :=
  ⟨transferMatrix_nonneg l hz.le hy.le, l + 1, Nat.succ_pos l, transferMatrix_pow_succ_pos l hz hy⟩

/-- Perron root of `transferMatrix l z 1` equals `1 + z` for `0 < z`. -/
theorem perronRoot_transferMatrix_one (l : ℕ) {z : ℝ} (hz : 0 < z) :
    Matrix.perronRoot (transferMatrix l z 1) = 1 + z :=
  Matrix.perronRoot_eq_of_isIrreducible_mulVec
    (transferMatrix_isPrimitive l hz one_pos).isIrreducible (by linarith)
    (fun _ ↦ one_pos) (transferMatrix_mulVec_one l z)

/-- Perron--Frobenius power convergence of rescaled powers of `transferMatrix l z y`. -/
theorem tendsto_pow_perronRoot_inv_smul_transferMatrix (l : ℕ) {z y : ℝ}
    (hz : 0 < z) (hy : 0 < y) :
    Tendsto
      (fun L : ℕ ↦ ((Matrix.perronRoot (transferMatrix l z y))⁻¹ • transferMatrix l z y) ^ L)
      atTop (𝓝 (transferMatrix_isPrimitive l hz hy).isIrreducible.perronProjection) :=
  (transferMatrix_isPrimitive l hz hy).tendsto_pow_perronRoot_inv_smul

/-- Thermodynamic log-trace limit
`(L : ℝ)⁻¹ * Real.log (trace (transferMatrix l z y ^ L)) → ...`. -/
theorem tendsto_inv_mul_log_trace_transferMatrix (l : ℕ) {z y : ℝ} (hz : 0 < z) (hy : 0 < y) :
    Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹ * Real.log (Matrix.trace (transferMatrix l z y ^ L)))
      atTop (𝓝 (Real.log (Matrix.perronRoot (transferMatrix l z y)))) := by
  set A := transferMatrix l z y
  have hprim := transferMatrix_isPrimitive l hz hy
  have hirr := hprim.isIrreducible
  set r := A.perronRoot
  have hr_pos := Matrix.perronRoot_pos_of_isIrreducible hirr
  obtain ⟨_, _, _, v, w, hv, hw, hAv, hAw, hwv⟩ := hirr.exists_normalized_perron_eigenvectors
  have hP_tr : hirr.perronProjection.trace = 1 := by
    rw [← hirr.vecMulVec_eq_perronProjection hv hw hAv hAw hwv, Matrix.trace]
    simp only [Matrix.diag, vecMulVec_apply]; rw [← hwv]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hlog : Tendsto (fun L : ℕ ↦ Real.log (((r⁻¹ • A) ^ L).trace)) atTop (𝓝 0) := by
    rw [← Real.log_one]; exact (Real.continuousAt_log one_ne_zero).tendsto.comp <| by
      rw [← hP_tr]; exact (continuous_id.matrix_trace.tendsto _).comp
        hprim.tendsto_pow_perronRoot_inv_smul
  have htr_pos (L : ℕ) : 0 < (A ^ L).trace :=
    Finset.sum_pos' (fun i _ ↦ pow_apply_nonneg (transferMatrix_nonneg l hz.le hy.le) L i i)
      ⟨0, Finset.mem_univ 0, transferMatrix_pow_self_pos (transferMatrix_nonneg l hz.le hy.le)
        (transferMatrix_zero_zero_pos l hz.le hy) L⟩
  have hmain := (tendsto_const_nhds (x := Real.log r)).add
    (by simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hlog)
  rw [add_zero] at hmain; refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [show ((r⁻¹ • A) ^ L).trace = r⁻¹ ^ L * (A ^ L).trace by rw [smul_pow, Matrix.trace_smul,
    smul_eq_mul], Real.log_mul (pow_ne_zero L (inv_ne_zero hr_pos.ne')) (htr_pos L).ne',
    Real.log_pow, Real.log_inv]; field_simp [hL_pos.ne']; ring

/-- Mean ball current
$j^{(l)}(z) = \frac{z}{1 - z} - (l + 1)\frac{z^{l+1}}{1 - z^{l+1}}$ (\ref{eq:jb}). -/
noncomputable def ballCurrentTM (l : ℕ) (z : ℝ) : ℝ :=
  z / (1 - z) - ((l : ℝ) + 1) * z ^ (l + 1) / (1 - z ^ (l + 1))

/-- Definitional equality for `BoxBallSystem.ballCurrentTM`. -/
theorem ballCurrentTM_def (l : ℕ) (z : ℝ) :
    ballCurrentTM l z = z / (1 - z) - ((l : ℝ) + 1) * z ^ (l + 1) / (1 - z ^ (l + 1)) := by rfl

private theorem sum_range_mul_pow (m : ℕ) {z : ℝ} (hz : z ≠ 1) :
    ∑ k ∈ Finset.range m, (k : ℝ) * z ^ k =
      (z - (m : ℝ) * z ^ m + ((m : ℝ) - 1) * z ^ (m + 1)) / (1 - z) ^ 2 := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; field_simp; push_cast; ring

/-- Normalized Markov chain expectation equals `ballCurrentTM l z` for `0 < z`, `z ≠ 1`. -/
theorem sum_mul_piWeight_div_partitionZ (l : ℕ) {z : ℝ} (hz : 0 < z) (hz1 : z ≠ 1) :
    (∑ k : Fin (l + 1), (k.val : ℝ) * z ^ k.val) / partitionZ l z = ballCurrentTM l z := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have h1zl : 1 - z ^ (l + 1) ≠ 0 := fun h ↦ hz1 ((pow_left_inj₀ hz.le zero_le_one
    (Nat.succ_ne_zero l)).mp (by simpa using (sub_eq_zero.mp h).symm))
  have hnum : ∑ k : Fin (l + 1), (k.val : ℝ) * z ^ k.val =
      (z - ((l : ℝ) + 1) * z ^ (l + 1) + (l : ℝ) * z ^ (l + 2)) / (1 - z) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (k : ℝ) * z ^ k), sum_range_mul_pow (l + 1) hz1]
    push_cast; ring_nf
  rw [hnum, partitionZ_eq l hz1, ballCurrentTM_def]; field_simp; ring

/-! ### 4. Perturbation Calculus and Proof of Conjecture (\ref{eq:conjectured_f}) -/

/-- Perron root of `transferMatrix l z y` as a function of `y`. -/
noncomputable def perronRootY (l : ℕ) (z y : ℝ) : ℝ := Matrix.perronRoot (transferMatrix l z y)

/-- Definitional equality for `BoxBallSystem.perronRootY`. -/
theorem perronRootY_def (l : ℕ) (z y : ℝ) :
    perronRootY l z y = Matrix.perronRoot (transferMatrix l z y) := by rfl

/-- Second cumulant $c_2^{(l)}(z)$ from (\ref{eq:c2b}). -/
noncomputable def secondCumulantTM (l : ℕ) (z : ℝ) : ℝ :=
  z / (1 - z) ^ 2 - ((l : ℝ) + 1) ^ 2 * z ^ (l + 1) / (1 - z ^ (l + 1)) ^ 2

/-- Definitional equality for `BoxBallSystem.secondCumulantTM`. -/
theorem secondCumulantTM_def (l : ℕ) (z : ℝ) :
    secondCumulantTM l z =
      z / (1 - z) ^ 2 - ((l : ℝ) + 1) ^ 2 * z ^ (l + 1) / (1 - z ^ (l + 1)) ^ 2 := by rfl

/-- Auxiliary factor $g_j(z) = 1 + z^j$ (`j : ℤ`) in (\ref{eq:conjectured_f}). -/
noncomputable def gZ (j : ℤ) (z : ℝ) : ℝ := 1 + z ^ j

/-- Definitional equality for `BoxBallSystem.gZ`. -/
theorem gZ_def (j : ℤ) (z : ℝ) : gZ j z = 1 + z ^ j := by rfl

@[simp, grind =]
theorem gZ_apply (j : ℤ) (z : ℝ) : gZ j z = 1 + z ^ j := by rfl

/-- Conjectured analytical formula (\ref{eq:conjectured_f}) for the equal-time current-current
variance $f^{(l)}(z)$, using integer powers `(l : ℤ) - 3` and `(l : ℤ) - 2`. -/
noncomputable def eqTimeCurrentVarTM (l : ℕ) (z : ℝ) : ℝ :=
  z * (1 + 6 * z + z ^ 2) * (1 - z ^ (3 * l + 3)) / ((1 - z) ^ 4 * (1 - z ^ (l + 1)) ^ 3) -
    24 * z ^ (l + 5) * (1 - z ^ ((l : ℤ) - 3)) / ((1 - z) ^ 4 * (1 - z ^ (l + 1)) ^ 3) -
    3 * z ^ (l + 2) *
        (gZ ((l : ℤ) + 2) z + 7 * z * gZ (l : ℤ) z + 8 * z ^ 2 * gZ ((l : ℤ) - 2) z) /
      ((1 - z) ^ 3 * (1 - z ^ (l + 1)) ^ 3) -
    ((l : ℝ) + 1) ^ 2 * z ^ (l + 1) *
        (gZ ((l : ℤ) + 2) z + 2 * (l : ℝ) * (1 + z) * gZ ((l : ℤ) + 1) z +
          3 * z * gZ (l : ℤ) z) /
      ((1 - z) * (1 - z ^ (l + 1)) ^ 3)

/-- Definitional equality for `BoxBallSystem.eqTimeCurrentVarTM`. -/
theorem eqTimeCurrentVarTM_def (l : ℕ) (z : ℝ) :
    eqTimeCurrentVarTM l z =
      z * (1 + 6 * z + z ^ 2) * (1 - z ^ (3 * l + 3)) / ((1 - z) ^ 4 * (1 - z ^ (l + 1)) ^ 3) -
        24 * z ^ (l + 5) * (1 - z ^ ((l : ℤ) - 3)) / ((1 - z) ^ 4 * (1 - z ^ (l + 1)) ^ 3) -
        3 * z ^ (l + 2) *
            (gZ ((l : ℤ) + 2) z + 7 * z * gZ (l : ℤ) z + 8 * z ^ 2 * gZ ((l : ℤ) - 2) z) /
          ((1 - z) ^ 3 * (1 - z ^ (l + 1)) ^ 3) -
        ((l : ℝ) + 1) ^ 2 * z ^ (l + 1) *
            (gZ ((l : ℤ) + 2) z + 2 * (l : ℝ) * (1 + z) * gZ ((l : ℤ) + 1) z +
              3 * z * gZ (l : ℤ) z) /
          ((1 - z) * (1 - z ^ (l + 1)) ^ 3) := by rfl

private theorem mulVec_eq_one_add_mul_self_imp_const (l : ℕ) {z : ℝ} (hz : z ≠ 0)
    {u : Fin (l + 1) → ℝ} (hu : transferMatrix l z 1 *ᵥ u = (1 + z) • u) :
    ∀ i : Fin (l + 1), u i = u 0 := by
  have hstep : ∀ k (hk : k ≤ l), u ⟨k, Nat.lt_succ_of_le hk⟩ = u 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; rcases k with _ | _ | k'
      · rfl
      · have hr := congrFun hu 0
        simp only [mulVec, dotProduct, transferMatrix_apply_zero hk z 1, add_mul, ite_mul,
          zero_mul, one_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, Pi.smul_apply, smul_eq_mul] at hr
        exact mul_left_cancel₀ hz (by linarith)
      · have hr := congrFun hu ⟨k' + 1, by omega⟩
        simp only [mulVec, dotProduct, transferMatrix_apply_mid (n := ⟨k' + 1, by omega⟩)
            (Nat.succ_pos k') hk z 1, one_pow, mul_one, Nat.add_sub_cancel, add_mul, ite_mul,
          zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Pi.smul_apply, smul_eq_mul] at hr
        rw [ih k' (by omega) (by omega), ih (k' + 1) (by omega) (by omega)] at hr
        exact mul_left_cancel₀ hz (by linarith)
  exact fun i ↦ hstep i.val (Nat.le_of_lt_succ i.isLt)

private theorem dotProduct_mulVec_one (l : ℕ) (z : ℝ) (v : Fin (l + 1) → ℝ) :
    piWeight l z ⬝ᵥ (transferMatrix l z 1 *ᵥ v) = (1 + z) * (piWeight l z ⬝ᵥ v) := by
  have h1 : piWeight l z ⬝ᵥ (transferMatrix l z 1 *ᵥ v) =
      ((transferMatrix l z 1)ᵀ *ᵥ piWeight l z) ⬝ᵥ v := by
    rw [dotProduct_mulVec, mulVec_transpose]
  rw [h1, transferMatrix_transpose_mulVec_piWeight l z, smul_dotProduct, smul_eq_mul]

private noncomputable def eigenPairMap (l : ℕ) (z : ℝ) :
    ℝ × (ℝ × (Fin (l + 1) → ℝ)) → ℝ × (Fin (l + 1) → ℝ) :=
  fun p ↦ (piWeight l z ⬝ᵥ p.2.2 - partitionZ l z,
    transferMatrix l z (Real.exp p.1) *ᵥ p.2.2 - p.2.1 • p.2.2)

private theorem contDiff_eigenPairMap (l : ℕ) (z : ℝ) : ContDiff ℝ 2 (eigenPairMap l z) := by
  change ContDiff ℝ 2 fun p : ℝ × (ℝ × (Fin (l + 1) → ℝ)) ↦
    (∑ k : Fin (l + 1), piWeight l z k * p.2.2 k - partitionZ l z,
      fun i : Fin (l + 1) ↦
        (∑ j : Fin (l + 1), transferMatrix l z (Real.exp p.1) i j * p.2.2 j) - p.2.1 * p.2.2 i)
  have hc (k : Fin (l + 1)) : ContDiff ℝ 2 (fun p : ℝ × (ℝ × (Fin (l + 1) → ℝ)) ↦ p.2.2 k) :=
    (contDiff_apply ℝ (fun _ ↦ ℝ) k).comp contDiff_snd.snd
  refine ContDiff.prodMk ((ContDiff.sum fun k _ ↦ contDiff_const.mul (hc k)).sub contDiff_const)
    ?_
  rw [contDiff_pi]; intro i; refine (ContDiff.sum fun j _ ↦ ?_).sub (contDiff_snd.fst.mul (hc i))
  have heq : (fun p : ℝ × (ℝ × (Fin (l + 1) → ℝ)) ↦ transferMatrix l z (Real.exp p.1) i j) =
      fun p ↦ Real.exp p.1 ^ i.val * transferMatrix l z 1 i j :=
    funext fun p ↦ transferMatrix_eq_pow_mul_one l z (Real.exp p.1) i j
  exact (heq ▸ ((Real.contDiff_exp.comp contDiff_fst).pow i.val).mul contDiff_const).mul (hc j)

private noncomputable def eigenLinearMap (l : ℕ) (z : ℝ) :
    ℝ × (Fin (l + 1) → ℝ) →ₗ[ℝ] ℝ × (Fin (l + 1) → ℝ) where
  toFun q := (piWeight l z ⬝ᵥ q.2,
    transferMatrix l z 1 *ᵥ q.2 - (1 + z) • q.2 - q.1 • (fun _ ↦ 1))
  map_add' _ _ := Prod.ext (by simp [dotProduct_add]) (funext fun _ ↦ by simp [mulVec_add]; ring)
  map_smul' _ _ := Prod.ext (by simp [dotProduct_smul])
    (funext fun _ ↦ by simp [mulVec_smul]; ring)

private theorem eigenLinearMap_injective (l : ℕ) {z : ℝ} (hz : 0 < z) :
    Function.Injective (eigenLinearMap l z) := by
  rw [injective_iff_map_eq_zero]; rintro ⟨δr, δv⟩ h
  have h1 : piWeight l z ⬝ᵥ δv = 0 := congrArg Prod.fst h
  have h2 : transferMatrix l z 1 *ᵥ δv - (1 + z) • δv - δr • (fun _ ↦ 1) = 0 := congrArg Prod.snd h
  have hdot := congrArg (piWeight l z ⬝ᵥ ·) h2
  simp only [dotProduct_sub, dotProduct_smul, dotProduct_zero, dotProduct_mulVec_one, smul_eq_mul,
    h1, mul_zero, sub_self, zero_sub, neg_eq_zero, mul_eq_zero] at hdot
  have hZ : partitionZ l z ≠ 0 := (partitionZ_pos l hz.le).ne'
  have hδr : δr = 0 := hdot.resolve_right (by simpa [partitionZ_def, dotProduct] using hZ)
  subst hδr; simp only [zero_smul, sub_zero, sub_eq_zero] at h2
  have hconst := mulVec_eq_one_add_mul_self_imp_const l hz.ne' h2
  have hsum : piWeight l z ⬝ᵥ δv = δv 0 * partitionZ l z := by
    simp only [dotProduct, partitionZ_def, piWeight_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hconst i, mul_comm]
  exact Prod.ext rfl (funext fun i ↦ (hconst i).trans
    ((mul_eq_zero.mp (h1 ▸ hsum).symm).resolve_right hZ))

private theorem hasFDerivAt_eigenPairMap_snd (l : ℕ) (z : ℝ) :
    HasFDerivAt (fun y : ℝ × (Fin (l + 1) → ℝ) ↦ eigenPairMap l z (0, y))
      ((eigenLinearMap l z).toContinuousLinearMap) (1 + z, fun _ ↦ 1) := by
  let p₀ : ℝ × (Fin (l + 1) → ℝ) := (1 + z, fun _ ↦ 1)
  let L₁ : (ℝ × (Fin (l + 1) → ℝ)) →ₗ[ℝ] ℝ :=
    { toFun q := piWeight l z ⬝ᵥ q.2
      map_add' _ _ := by simp [dotProduct_add]
      map_smul' _ _ := by simp [dotProduct_smul] }
  let L₂ : (ℝ × (Fin (l + 1) → ℝ)) →ₗ[ℝ] (Fin (l + 1) → ℝ) :=
    { toFun q := transferMatrix l z 1 *ᵥ q.2
      map_add' _ _ := by simp [mulVec_add]
      map_smul' _ _ := by simp [mulVec_smul] }
  have hd1 : HasFDerivAt (fun y : ℝ × (Fin (l + 1) → ℝ) ↦ piWeight l z ⬝ᵥ y.2 - partitionZ l z)
      (L₁.toContinuousLinearMap - 0) p₀ :=
    L₁.toContinuousLinearMap.hasFDerivAt.fun_sub
      (hasFDerivAt_const (𝕜 := ℝ) (partitionZ l z) p₀)
  have hd2 : HasFDerivAt (fun y : ℝ × (Fin (l + 1) → ℝ) ↦ transferMatrix l z 1 *ᵥ y.2 - y.1 • y.2)
      (L₂.toContinuousLinearMap - (p₀.1 • ContinuousLinearMap.snd ℝ ℝ (Fin (l + 1) → ℝ) +
        (ContinuousLinearMap.fst ℝ ℝ (Fin (l + 1) → ℝ)).smulRight p₀.2)) p₀ :=
    L₂.toContinuousLinearMap.hasFDerivAt.fun_sub
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := p₀)).smul (hasFDerivAt_snd (𝕜 := ℝ) (p := p₀)))
  have hL : (L₁.toContinuousLinearMap - 0).prod (L₂.toContinuousLinearMap -
      (p₀.1 • ContinuousLinearMap.snd ℝ ℝ (Fin (l + 1) → ℝ) +
        (ContinuousLinearMap.fst ℝ ℝ (Fin (l + 1) → ℝ)).smulRight p₀.2)) =
      (eigenLinearMap l z).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun q ↦ Prod.ext (by simp [L₁, eigenLinearMap])
      (funext fun i ↦ by simp [L₂, eigenLinearMap, p₀]; ring)
  rw [← hL]; convert hd1.prodMk hd2 using 1; funext y; simp [eigenPairMap]

/-- Existence of a $C^2$ Perron eigenvalue-eigenvector branch `(Λ(ε), v(ε))` around `ε = 0`
(`y = exp ε`). -/
theorem exists_smooth_perronBranch (l : ℕ) {z : ℝ} (hz : 0 < z) :
    ∃ (Λ : ℝ → ℝ) (v : ℝ → Fin (l + 1) → ℝ),
      ContDiffAt ℝ 2 Λ 0 ∧ ContDiffAt ℝ 2 v 0 ∧ Λ 0 = 1 + z ∧ v 0 = (fun _ ↦ 1) ∧
      ∀ᶠ ε in 𝓝 0,
        transferMatrix l z (Real.exp ε) *ᵥ v ε = Λ ε • v ε ∧
        piWeight l z ⬝ᵥ v ε = partitionZ l z ∧ Λ ε = perronRootY l z (Real.exp ε) := by
  let u₀ : ℝ × (ℝ × (Fin (l + 1) → ℝ)) := (0, (1 + z, fun _ ↦ 1))
  have hcdf : ContDiffAt ℝ 2 (eigenPairMap l z) u₀ := (contDiff_eigenPairMap l z).contDiffAt
  have hu₀ : eigenPairMap l z u₀ = (0, 0) := by
    ext i
    · simp [eigenPairMap, u₀, partitionZ_def, dotProduct]
    · simpa [eigenPairMap, u₀] using sub_eq_zero.mpr (congrFun (transferMatrix_mulVec_one l z) i)
  have hL_eq : fderiv ℝ (eigenPairMap l z) u₀ ∘L
      ContinuousLinearMap.inr ℝ ℝ (ℝ × (Fin (l + 1) → ℝ)) =
      (eigenLinearMap l z).toContinuousLinearMap :=
    ((hcdf.differentiableAt (by norm_num)).hasFDerivAt.comp _
      ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).unique
        (hasFDerivAt_eigenPairMap_snd l z)
  have hinj := eigenLinearMap_injective l hz
  have hinv : (fderiv ℝ (eigenPairMap l z) u₀ ∘L
      ContinuousLinearMap.inr ℝ ℝ (ℝ × (Fin (l + 1) → ℝ))).IsInvertible := by
    rw [hL_eq]; exact ⟨(LinearEquiv.ofBijective (eigenLinearMap l z)
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv, rfl⟩
  let ψ := hcdf.implicitFunction (by norm_num) hinv
  have hψ_cd := hcdf.contDiffAt_implicitFunction (by norm_num) hinv
  have hψ_0 : ψ 0 = (1 + z, fun _ ↦ 1) := hcdf.implicitFunction_apply_self (by norm_num) hinv
  have hψ_ev : ∀ᶠ ε in 𝓝 0, eigenPairMap l z (ε, ψ ε) = (0, 0) := by
    simpa [hu₀] using hcdf.eventually_apply_implicitFunction (by norm_num) hinv
  let Λ : ℝ → ℝ := fun ε ↦ (ψ ε).1
  let v : ℝ → Fin (l + 1) → ℝ := fun ε ↦ (ψ ε).2
  have hΛ_0 : Λ 0 = 1 + z := congrArg Prod.fst hψ_0
  have hv_0 : v 0 = fun _ ↦ 1 := congrArg Prod.snd hψ_0
  have hΛ_cd := contDiffAt_fst.comp 0 hψ_cd
  have hv_cd := contDiffAt_snd.comp 0 hψ_cd
  have hΛ_pos := hΛ_cd.continuousAt.eventually (lt_mem_nhds (show 0 < Λ 0 by linarith [hΛ_0]))
  have hv_pos : ∀ᶠ ε in 𝓝 0, ∀ i : Fin (l + 1), 0 < v ε i :=
    eventually_all.mpr fun i ↦ ((continuous_apply i).continuousAt.comp
      hv_cd.continuousAt).eventually (lt_mem_nhds (show 0 < v 0 i by simp [hv_0]))
  refine ⟨Λ, v, hΛ_cd, hv_cd, hΛ_0, hv_0, ?_⟩
  filter_upwards [hψ_ev, hΛ_pos, hv_pos] with ε hF hΛp hvp
  have heig : transferMatrix l z (Real.exp ε) *ᵥ v ε = Λ ε • v ε :=
    sub_eq_zero.mp (congrArg Prod.snd hF)
  exact ⟨heig, sub_eq_zero.mp (congrArg Prod.fst hF), (Matrix.perronRoot_eq_of_isIrreducible_mulVec
    (transferMatrix_isPrimitive l hz (Real.exp_pos ε)).isIrreducible hΛp.le hvp heig).symm⟩

private theorem exists_open_nhds_hasDerivAt_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : ContDiffAt ℝ 2 f 0) :
    ∃ U ∈ 𝓝 (0 : ℝ), IsOpen U ∧
      ∀ x ∈ U, HasDerivAt f (deriv f x) x ∧ HasDerivAt (deriv f) (deriv (deriv f) x) x := by
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 from rfl,
    contDiffAt_succ_iff_hasFDerivAt] at hf
  obtain ⟨f', ⟨u, hu, hf'⟩, hf'_cd⟩ := hf
  have hf'_diff : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ f' x :=
    (hf'_cd.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt (by simp)
  rw [Filter.eventually_iff_exists_mem] at hf'_diff
  obtain ⟨v, hv, hv_diff⟩ := hf'_diff
  refine ⟨interior (u ∩ v), interior_mem_nhds.mpr (inter_mem hu hv), isOpen_interior,
    fun x hx ↦ ?_⟩
  have h1 := (hf' x (interior_subset hx).1).hasDerivAt
  have heq : deriv f =ᶠ[𝓝 x] fun y ↦ f' y 1 := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact (hf' y (interior_subset hy).1).hasDerivAt.deriv
  exact ⟨h1.deriv.symm ▸ h1, ((hv_diff x (interior_subset hx).2).clm_apply
    (differentiableAt_const 1)).congr_of_eventuallyEq heq |>.hasDerivAt⟩

private theorem sum_range_pow_mulVec_sub (l : ℕ) (z : ℝ) (v₁ : Fin (l + 1) → ℝ) :
    ∀ k (hk : k < l),
      ∑ m : Fin (k + 1), z ^ m.val *
          ((transferMatrix l z 1 *ᵥ v₁) (Fin.castLE (by omega) m) -
            (1 + z) * v₁ (Fin.castLE (by omega) m)) =
        z ^ (k + 1) * (v₁ ⟨k + 1, Nat.succ_lt_succ hk⟩ - v₁ ⟨k, Nat.lt_succ_of_le hk.le⟩)
  | 0, hl1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.val_last, pow_zero, one_mul,
      pow_one]
    change (transferMatrix l z 1 *ᵥ v₁) 0 - (1 + z) * v₁ 0 = _
    simp only [mulVec, dotProduct, transferMatrix_apply_zero hl1 z 1, add_mul, ite_mul, zero_mul,
      one_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Fin.mk_zero]; ring
  | k + 1, hk => by
    rw [Fin.sum_univ_castSucc]
    have hsub : (∑ m : Fin (k + 1), z ^ m.castSucc.val *
        ((transferMatrix l z 1 *ᵥ v₁) (Fin.castLE (by omega) m.castSucc) -
          (1 + z) * v₁ (Fin.castLE (by omega) m.castSucc))) =
        z ^ (k + 1) * (v₁ ⟨k + 1, Nat.succ_lt_succ (by omega)⟩ - v₁ ⟨k, by omega⟩) :=
      sum_range_pow_mulVec_sub l z v₁ k (by omega)
    have hmid : (transferMatrix l z 1 *ᵥ v₁) ⟨k + 1, by omega⟩ =
        v₁ ⟨k, by omega⟩ + z * v₁ ⟨k + 1 + 1, by omega⟩ := by
      change ∑ j : Fin (l + 1), transferMatrix l z 1 ⟨k + 1, by omega⟩ j * v₁ j = _
      simp only [transferMatrix_apply_mid (n := ⟨k + 1, by omega⟩) (Nat.succ_pos k) hk z 1,
        one_pow, mul_one, Nat.add_sub_cancel, add_mul, ite_mul, zero_mul, one_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change _ + z ^ (k + 1) * ((transferMatrix l z 1 *ᵥ v₁) ⟨k + 1, by omega⟩ -
      (1 + z) * v₁ ⟨k + 1, by omega⟩) = _
    rw [hsub, hmid, pow_succ']; ring

private theorem abel_sum_fin (l : ℕ) (a : ℕ → ℝ) (b : Fin (l + 1) → ℝ) :
    ∑ i : Fin (l + 1), a i.val * b i =
      (∑ m ∈ Finset.range (l + 1), a m) * b (Fin.last l) -
        ∑ n : Fin l, (∑ m ∈ Finset.range (n.val + 1), a m) * (b n.succ - b n.castSucc) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc]; rw [ih (fun i ↦ b i.castSucc)]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Fin.succ_last, Fin.castSucc_succ,
      Finset.sum_range_succ (n := l + 1)]; ring

private theorem abel_diff_eq (l : ℕ) (z j₁ : ℝ) (v₁ : Fin (l + 1) → ℝ)
    (hrec : ∀ i : Fin (l + 1), (transferMatrix l z 1 *ᵥ v₁) i - (1 + z) * v₁ i =
      (1 + z) * (j₁ - i.val)) (n : Fin l) :
    z ^ (n.val + 1) * (v₁ n.succ - v₁ n.castSucc) =
      (1 + z) * ∑ m ∈ Finset.range (n.val + 1), z ^ m * (j₁ - m) := by
  refine (sum_range_pow_mulVec_sub l z v₁ n.val n.isLt).symm.trans ?_
  rw [← Fin.sum_univ_eq_sum_range (fun m ↦ z ^ m * (j₁ - m)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [hrec]; simp; ring

private theorem sum_sq_sub_mean (l : ℕ) (z j₁ : ℝ)
    (hj : ∑ n : Fin (l + 1), (n.val : ℝ) * z ^ n.val = j₁ * partitionZ l z) :
    ∑ n : Fin (l + 1), z ^ n.val * ((n.val : ℝ) - j₁) ^ 2 =
      (∑ n : Fin (l + 1), (n.val : ℝ) ^ 2 * z ^ n.val) - j₁ ^ 2 * partitionZ l z := by
  have ht (n : Fin (l + 1)) : z ^ n.val * ((n.val : ℝ) - j₁) ^ 2 =
      (n.val : ℝ) ^ 2 * z ^ n.val - 2 * j₁ * ((n.val : ℝ) * z ^ n.val) + j₁ ^ 2 * z ^ n.val := by
    ring
  simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← partitionZ_def, hj]; ring

private theorem branch_deriv_identities (l : ℕ) {z : ℝ} (hz : 0 < z)
    {Λ : ℝ → ℝ} {v : ℝ → Fin (l + 1) → ℝ}
    (hΛ : ContDiffAt ℝ 2 Λ 0) (hv : ContDiffAt ℝ 2 v 0)
    (hΛ0 : Λ 0 = 1 + z) (hv0 : v 0 = fun _ ↦ 1)
    (hev : ∀ᶠ ε in 𝓝 0,
      transferMatrix l z (Real.exp ε) *ᵥ v ε = Λ ε • v ε ∧ piWeight l z ⬝ᵥ v ε = partitionZ l z) :
    let j₁ := (∑ k : Fin (l + 1), (k.val : ℝ) * z ^ k.val) / partitionZ l z
    let v₁ : Fin (l + 1) → ℝ := fun i ↦ deriv (fun ε ↦ v ε i) 0
    deriv (fun ε ↦ Real.log (Λ ε)) 0 = j₁ ∧
      (∀ i : Fin (l + 1), (transferMatrix l z 1 *ᵥ v₁) i - (1 + z) * v₁ i =
        (1 + z) * (j₁ - i.val)) ∧
      deriv^[2] (fun ε ↦ Real.log (Λ ε)) 0 =
        2 / ((1 + z) * partitionZ l z) *
            ∑ n : Fin l, z ^ (n.val + 1) * (v₁ n.succ - v₁ n.castSucc) ^ 2 -
          (1 / partitionZ l z) * ∑ n : Fin (l + 1), z ^ n.val * ((n.val : ℝ) - j₁) ^ 2 := by
  intro j₁ v₁
  obtain ⟨UΛ, hUΛ, _, hUΛ_d⟩ := exists_open_nhds_hasDerivAt_two hΛ
  obtain ⟨Uv, hUv, _, hUv_d⟩ := exists_open_nhds_hasDerivAt_two hv
  have hmem := inter_mem (inter_mem hUΛ hUv) ((hΛ.continuousAt.eventually
    (lt_mem_nhds (show 0 < Λ 0 by linarith))).and hev)
  rw [mem_nhds_iff] at hmem; obtain ⟨U, hU_sub, hU_op, h0U⟩ := hmem
  have hU_nhds : U ∈ 𝓝 0 := hU_op.mem_nhds h0U
  let A₀ := transferMatrix l z 1
  let v₁' : Fin (l + 1) → ℝ := deriv v 0
  let v₂ : Fin (l + 1) → ℝ := deriv (deriv v) 0
  let Λ₁ : ℝ := deriv Λ 0
  let Λ₂ : ℝ := deriv (deriv Λ) 0
  have hv₁_eq : v₁ = v₁' := funext fun i ↦ (hasDerivAt_pi.mp (hUv_d 0 (hU_sub h0U).1.2).1 i).deriv
  have hv_d1 (i : Fin (l + 1)) {ε} (hε : ε ∈ U) : HasDerivAt (fun t ↦ v t i) (deriv v ε i) ε :=
    hasDerivAt_pi.mp (hUv_d ε (hU_sub hε).1.2).1 i
  have hu_d1 (i : Fin (l + 1)) {ε} (hε : ε ∈ U) :
      HasDerivAt (fun t ↦ (A₀ *ᵥ v t) i) ((A₀ *ᵥ deriv v ε) i) ε := by
    simpa [mulVec, dotProduct] using HasDerivAt.fun_sum fun j _ ↦ (hv_d1 j hε).const_mul (A₀ i j)
  have hv₁_dot : piWeight l z ⬝ᵥ v₁' = 0 := by
    have hd : HasDerivAt (fun ε ↦ piWeight l z ⬝ᵥ v ε) (piWeight l z ⬝ᵥ v₁') 0 := by
      simpa [dotProduct] using HasDerivAt.fun_sum fun i _ ↦ (hv_d1 i h0U).const_mul (piWeight l z i)
    have hc : (fun _ ↦ partitionZ l z) =ᶠ[𝓝 0] (fun ε ↦ piWeight l z ⬝ᵥ v ε) :=
      Filter.Eventually.mono hU_nhds fun _ hε ↦ (hU_sub hε).2.2.2.symm
    simpa [deriv_const] using (hd.congr_of_eventuallyEq hc).deriv.symm
  have hdot0 (w : Fin (l + 1) → ℝ) :
      piWeight l z ⬝ᵥ (fun i ↦ (A₀ *ᵥ w) i - (1 + z) * w i) = 0 := by
    change piWeight l z ⬝ᵥ (A₀ *ᵥ w - (1 + z) • w) = 0
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_mulVec_one, mul_comm (1 + z),
      sub_self]
  have heig_sc (i : Fin (l + 1)) {ε} (hε : ε ∈ U) :
      Real.exp ((i.val : ℝ) * ε) * (A₀ *ᵥ v ε) i = Λ ε * v ε i := by
    have he := congrFun (hU_sub hε).2.2.1 i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at he ⊢
    rw [← he, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [transferMatrix_eq_pow_mul_one, ← Real.exp_nat_mul]; ring
  have hstep1_all (i : Fin (l + 1)) {ε} (hε : ε ∈ U) :
      Real.exp ((i.val : ℝ) * ε) * ((i.val : ℝ) * (A₀ *ᵥ v ε) i + (A₀ *ᵥ deriv v ε) i) =
        deriv Λ ε * v ε i + Λ ε * deriv v ε i := by
    have hexp : HasDerivAt (fun t ↦ Real.exp ((i.val : ℝ) * t))
        (Real.exp ((i.val : ℝ) * ε) * i.val) ε :=
      (by simpa using (hasDerivAt_id ε).const_mul (i.val : ℝ) :
        HasDerivAt (fun t : ℝ ↦ (i.val : ℝ) * t) (i.val : ℝ) ε).exp
    have hc : (fun t ↦ Λ t * v t i) =ᶠ[𝓝 ε] (fun t ↦ Real.exp ((i.val : ℝ) * t) * (A₀ *ᵥ v t) i) :=
      Filter.Eventually.mono (hU_op.mem_nhds hε) fun _ ht ↦ (heig_sc i ht).symm
    linarith [((hexp.fun_mul (hu_d1 i hε)).congr_of_eventuallyEq hc).unique
      ((hUΛ_d ε (hU_sub hε).1.1).1.fun_mul (hv_d1 i hε))]
  have hu0 (i : Fin (l + 1)) : (A₀ *ᵥ v 0) i = 1 + z := by
    dsimp only [A₀]; rw [hv0]; simpa using congrFun (transferMatrix_mulVec_one l z) i
  have hstep1_0 (i : Fin (l + 1)) : (A₀ *ᵥ v₁') i - (1 + z) * v₁' i = Λ₁ - (1 + z) * i.val := by
    have h := hstep1_all i h0U
    rw [mul_zero, Real.exp_zero, one_mul, hu0 i, hΛ0, hv0] at h; dsimp only at h; linarith
  have hZ_ne : partitionZ l z ≠ 0 := (partitionZ_pos l hz.le).ne'
  have hj_eq : ∑ i : Fin (l + 1), (i.val : ℝ) * z ^ i.val = j₁ * partitionZ l z := by
    dsimp [j₁]; field_simp [hZ_ne]
  have hΛ₁_eq : Λ₁ = (1 + z) * j₁ := by
    have hsum := congrArg (piWeight l z ⬝ᵥ ·) (funext hstep1_0)
    have hrhs : piWeight l z ⬝ᵥ (fun i : Fin (l + 1) ↦ Λ₁ - (1 + z) * i.val) =
        Λ₁ * partitionZ l z - (1 + z) * (j₁ * partitionZ l z) := by
      simp only [dotProduct, piWeight_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← partitionZ_def]
      rw [← hj_eq, Finset.mul_sum, mul_comm (partitionZ l z) Λ₁]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdot0 v₁', hrhs] at hsum
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
      (Λ₁ - (1 + z) * j₁) * partitionZ l z = 0)).resolve_right hZ_ne)
  have h1z_ne : (1 + z) ≠ 0 := by linarith
  have hj₁_log : deriv (fun ε ↦ Real.log (Λ ε)) 0 = j₁ := by
    change deriv (fun y ↦ Real.log (Λ y)) 0 = _
    rw [((hUΛ_d 0 (hU_sub h0U).1.1).1.log (by linarith)).deriv, hΛ0]
    change Λ₁ / (1 + z) = j₁; rw [hΛ₁_eq]; field_simp [h1z_ne]
  have hv₁_rec (i : Fin (l + 1)) : (A₀ *ᵥ v₁') i - (1 + z) * v₁' i = (1 + z) * (j₁ - i.val) := by
    rw [hstep1_0 i, hΛ₁_eq]; ring
  have hstep2_0 (i : Fin (l + 1)) : (A₀ *ᵥ v₂) i - (1 + z) * v₂ i =
      Λ₂ + 2 * (Λ₁ - (1 + z) * i.val) * v₁' i + (i.val : ℝ) ^ 2 * (1 + z) - 2 * i.val * Λ₁ := by
    have hv_d2 : HasDerivAt (fun ε ↦ deriv v ε i) (v₂ i) 0 :=
      hasDerivAt_pi.mp (hUv_d 0 (hU_sub h0U).1.2).2 i
    have hu_d2 : HasDerivAt (fun ε ↦ (A₀ *ᵥ deriv v ε) i) ((A₀ *ᵥ v₂) i) 0 := by
      simpa [mulVec, dotProduct] using HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_pi.mp (hUv_d 0 (hU_sub h0U).1.2).2 j).const_mul (A₀ i j)
    have hexp : HasDerivAt (fun t ↦ Real.exp ((i.val : ℝ) * t))
        (Real.exp ((i.val : ℝ) * 0) * i.val) 0 :=
      (by simpa using (hasDerivAt_id 0).const_mul (i.val : ℝ) :
        HasDerivAt (fun t : ℝ ↦ (i.val : ℝ) * t) (i.val : ℝ) 0).exp
    have hlhs := hexp.fun_mul (((hu_d1 i h0U).const_mul (i.val : ℝ)).fun_add hu_d2)
    have hrhs := ((hUΛ_d 0 (hU_sub h0U).1.1).2.fun_mul (hv_d1 i h0U)).fun_add
      ((hUΛ_d 0 (hU_sub h0U).1.1).1.fun_mul hv_d2)
    have hc : (fun ε ↦ deriv Λ ε * v ε i + Λ ε * deriv v ε i) =ᶠ[𝓝 0]
        (fun ε ↦ Real.exp ((i.val : ℝ) * ε) * ((i.val : ℝ) * (A₀ *ᵥ v ε) i +
          (A₀ *ᵥ deriv v ε) i)) := Filter.Eventually.mono hU_nhds fun _ hε ↦ (hstep1_all i hε).symm
    have heq := (hlhs.congr_of_eventuallyEq hc).unique hrhs
    rw [mul_zero, Real.exp_zero, one_mul, hu0 i, hΛ0, hv0] at heq; dsimp only at heq
    change (i.val : ℝ) * ((i.val : ℝ) * (1 + z) + (A₀ *ᵥ v₁') i) +
        1 * ((i.val : ℝ) * (A₀ *ᵥ v₁') i + (A₀ *ᵥ v₂) i) =
      Λ₂ * 1 + Λ₁ * v₁' i + (Λ₁ * v₁' i + (1 + z) * v₂ i) at heq
    have hm := congr_arg (2 * (i.val : ℝ) * ·) (hstep1_0 i)
    linarith [heq, hm]
  have hΛ₂_eq : Λ₂ * partitionZ l z =
      -2 * (1 + z) * ∑ i : Fin (l + 1), z ^ i.val * (j₁ - i.val) * v₁' i -
        (1 + z) * ∑ i : Fin (l + 1), (i.val : ℝ) ^ 2 * z ^ i.val +
          2 * Λ₁ * j₁ * partitionZ l z := by
    have hsum := congrArg (piWeight l z ⬝ᵥ ·) (funext hstep2_0)
    have ht (i : Fin (l + 1)) : piWeight l z i * (Λ₂ + 2 * (Λ₁ - (1 + z) * i.val) * v₁' i +
        (i.val : ℝ) ^ 2 * (1 + z) - 2 * i.val * Λ₁) = Λ₂ * z ^ i.val +
        2 * (1 + z) * (z ^ i.val * (j₁ - i.val) * v₁' i) + (1 + z) * ((i.val : ℝ) ^ 2 * z ^ i.val) -
        2 * Λ₁ * ((i.val : ℝ) * z ^ i.val) := by simp only [piWeight_apply, hΛ₁_eq]; ring
    rw [hdot0 v₂] at hsum
    simp only [dotProduct, ht, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← partitionZ_def, hj_eq] at hsum; linarith
  have hd2_log : deriv^[2] (fun ε ↦ Real.log (Λ ε)) 0 = Λ₂ / (1 + z) - j₁ ^ 2 := by
    have hlog_ev : (deriv fun ε ↦ Real.log (Λ ε)) =ᶠ[𝓝 0] fun ε ↦ deriv Λ ε / Λ ε :=
      Filter.Eventually.mono hU_nhds fun _ hε ↦
        ((hUΛ_d _ (hU_sub hε).1.1).1.log (hU_sub hε).2.1.ne').deriv
    have hd_q := (hUΛ_d 0 (hU_sub h0U).1.1).2.div (hUΛ_d 0 (hU_sub h0U).1.1).1 (by linarith)
    change deriv (deriv fun ε ↦ Real.log (Λ ε)) 0 = _
    rw [(hd_q.congr_of_eventuallyEq hlog_ev).deriv, hΛ0]
    change (Λ₂ * (1 + z) - Λ₁ * Λ₁) / (1 + z) ^ 2 = _
    rw [hΛ₁_eq]; field_simp [h1z_ne]
  let S : ℕ → ℝ := fun n ↦ ∑ m ∈ Finset.range (n + 1), z ^ m * (j₁ - m)
  have hS_last : S l = 0 := by
    dsimp [S]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ z ^ k), ← partitionZ_def, show
      ∑ m ∈ Finset.range (l + 1), z ^ m * (m : ℝ) = j₁ * partitionZ l z by
      rw [← hj_eq, Fin.sum_univ_eq_sum_range (fun k ↦ (k : ℝ) * z ^ k)]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; ring
  have habel : - ∑ i : Fin (l + 1), z ^ i.val * (j₁ - i.val) * v₁' i =
      (1 + z)⁻¹ * ∑ n : Fin l, z ^ (n.val + 1) * (v₁' n.succ - v₁' n.castSucc) ^ 2 := by
    have hab := abel_sum_fin l (fun m ↦ z ^ m * (j₁ - m)) v₁'
    change ∑ i : Fin (l + 1), (z ^ i.val * (j₁ - i.val)) * v₁' i = _ at hab
    rw [hab, show ∑ m ∈ Finset.range (l + 1), z ^ m * (j₁ - m) = S l from rfl, hS_last,
      zero_mul, zero_sub, neg_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hdn := abel_diff_eq l z j₁ v₁' hv₁_rec n
    calc S n.val * (v₁' n.succ - v₁' n.castSucc)
        = (1 + z)⁻¹ * ((1 + z) * S n.val) * (v₁' n.succ - v₁' n.castSucc) := by field_simp [h1z_ne]
      _ = (1 + z)⁻¹ * (z ^ (n.val + 1) * (v₁' n.succ - v₁' n.castSucc) ^ 2) := by
            rw [← hdn]; ring
  rw [hv₁_eq]; refine ⟨hj₁_log, hv₁_rec, ?_⟩
  have hΛ₂_div : Λ₂ / (1 + z) - j₁ ^ 2 =
      (2 / partitionZ l z) * (- ∑ i : Fin (l + 1), z ^ i.val * (j₁ - i.val) * v₁' i) -
        ((∑ i : Fin (l + 1), (i.val : ℝ) ^ 2 * z ^ i.val) / partitionZ l z - j₁ ^ 2) := by
    have hΛ₂' : Λ₂ = (-2 * (1 + z) * ∑ i : Fin (l + 1), z ^ i.val * (j₁ - i.val) * v₁' i -
        (1 + z) * ∑ i : Fin (l + 1), (i.val : ℝ) ^ 2 * z ^ i.val +
        2 * Λ₁ * j₁ * partitionZ l z) / partitionZ l z := by rw [← hΛ₂_eq]; field_simp [hZ_ne]
    rw [hΛ₂', hΛ₁_eq]; field_simp [h1z_ne, hZ_ne]; ring
  rw [hd2_log, hΛ₂_div, habel, sum_sq_sub_mean l z j₁ hj_eq]; field_simp [h1z_ne, hZ_ne]

/-- First logarithmic derivative of the Perron eigenvalue gives the normalized carrier
expectation. -/
theorem deriv_log_perronRootY_exp_zero_eq_ratio (l : ℕ) {z : ℝ} (hz : 0 < z) :
    deriv (fun ε ↦ Real.log (perronRootY l z (Real.exp ε))) 0 =
      (∑ k : Fin (l + 1), (k.val : ℝ) * z ^ k.val) / partitionZ l z := by
  obtain ⟨Λ, v, hΛ, hv, hΛ0, hv0, hev⟩ := exists_smooth_perronBranch l hz
  have hid := branch_deriv_identities l hz hΛ hv hΛ0 hv0 (hev.mono fun _ h ↦ ⟨h.1, h.2.1⟩)
  have hcongr : (fun ε ↦ Real.log (perronRootY l z (Real.exp ε))) =ᶠ[𝓝 0] fun ε ↦ Real.log (Λ ε) :=
    hev.mono fun _ h ↦ by dsimp only; rw [← h.2.2]
  rw [hcongr.deriv.eq_of_nhds]; exact hid.1

/-- First logarithmic derivative of the Perron eigenvalue equals `ballCurrentTM l z`
(`0 < z, z ≠ 1`). -/
theorem deriv_log_perronRootY_exp_zero (l : ℕ) {z : ℝ} (hz : 0 < z) (hz1 : z ≠ 1) :
    deriv (fun ε ↦ Real.log (perronRootY l z (Real.exp ε))) 0 = ballCurrentTM l z := by
  rw [deriv_log_perronRootY_exp_zero_eq_ratio l hz, sum_mul_piWeight_div_partitionZ l hz hz1]

/-- Second cumulant identity: $z \frac{\partial}{\partial z} j^{(l)}(z) = c_2^{(l)}(z)$. -/
theorem mul_deriv_ballCurrentTM (l : ℕ) {z : ℝ} (hz : 0 < z) (hz1 : z ≠ 1) :
    z * deriv (ballCurrentTM l) z = secondCumulantTM l z := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have h1zl : 1 - z ^ (l + 1) ≠ 0 := fun h ↦ hz1 ((pow_left_inj₀ hz.le zero_le_one
    (Nat.succ_ne_zero l)).mp (by simpa using (sub_eq_zero.mp h).symm))
  have hd1 : HasDerivAt (fun x : ℝ ↦ x / (1 - x)) ((1 * (1 - z) - z * (0 - 1)) / (1 - z) ^ 2) z :=
    (hasDerivAt_id z).div ((hasDerivAt_const z 1).fun_sub (hasDerivAt_id z)) h1z
  have hpow := hasDerivAt_pow (l + 1) z
  have hd2 : HasDerivAt (fun x : ℝ ↦ ((l : ℝ) + 1) * x ^ (l + 1) / (1 - x ^ (l + 1)))
      ((((l : ℝ) + 1) * (((l + 1 : ℕ) : ℝ) * z ^ l) * (1 - z ^ (l + 1)) -
        ((l : ℝ) + 1) * z ^ (l + 1) * (0 - (((l + 1 : ℕ) : ℝ) * z ^ l))) /
        (1 - z ^ (l + 1)) ^ 2) z :=
    (hpow.const_mul ((l : ℝ) + 1)).div ((hasDerivAt_const z 1).fun_sub hpow) h1zl
  rw [show ballCurrentTM l = fun x ↦ x / (1 - x) - ((l : ℝ) + 1) * x ^ (l + 1) / (1 - x ^ (l + 1))
    from funext (ballCurrentTM_def l), (hd1.fun_sub hd2).deriv, secondCumulantTM_def]
  push_cast; field_simp [h1z, h1zl]
  rw [show z ^ (l + 1) = z ^ l * z from pow_succ z l]; ring

/-- Second cumulant identity directly on `perronRootY`. -/
theorem mul_deriv_perronRootY_exp_zero (l : ℕ) {z : ℝ} (hz : 0 < z) (hz1 : z ≠ 1) :
    z * deriv (fun z' ↦ deriv (fun ε ↦ Real.log (perronRootY l z' (Real.exp ε))) 0) z =
      secondCumulantTM l z := by
  have hcongr : (fun z' ↦ deriv (fun ε ↦ Real.log (perronRootY l z' (Real.exp ε))) 0) =ᶠ[𝓝 z]
      ballCurrentTM l :=
    Filter.Eventually.mono (inter_mem (isOpen_Ioi.mem_nhds hz)
      ((isClosed_singleton (x := (1 : ℝ))).isOpen_compl.mem_nhds hz1))
      fun _ ⟨hz', hz1'⟩ ↦ deriv_log_perronRootY_exp_zero l hz' hz1'
  rw [hcongr.deriv.eq_of_nhds, mul_deriv_ballCurrentTM l hz hz1]

private noncomputable def fRat (z w k : ℝ) : ℝ :=
  z * (1 + 6 * z + z ^ 2) * (1 - w ^ 3) / ((1 - z) ^ 4 * (1 - w) ^ 3) -
    24 * (w * z ^ 4) * (1 - w / z ^ 4) / ((1 - z) ^ 4 * (1 - w) ^ 3) -
    3 * (w * z) * ((1 + w * z) + 7 * z * (1 + w / z) + 8 * z ^ 2 * (1 + w / z ^ 3)) /
      ((1 - z) ^ 3 * (1 - w) ^ 3) -
    (k + 1) ^ 2 * w * ((1 + w * z) + 2 * k * (1 + z) * (1 + w) + 3 * z * (1 + w / z)) /
      ((1 - z) * (1 - w) ^ 3)

private theorem eqTimeCurrentVarTM_eq_fRat (l : ℕ) {z : ℝ} (hz : z ≠ 0) :
    eqTimeCurrentVarTM l z = fRat z (z ^ (l + 1)) (l : ℝ) := by
  rw [eqTimeCurrentVarTM_def]; simp only [gZ_apply, fRat]
  rw [show z ^ (3 * l + 3) = (z ^ (l + 1)) ^ 3 by rw [← pow_mul]; ring_nf,
    show z ^ (l + 5) = z ^ (l + 1) * z ^ 4 by rw [show l + 5 = (l + 1) + 4 by omega, pow_add],
    pow_succ z (l + 1),
    show z ^ ((l : ℤ) - 3) = z ^ (l + 1) / z ^ 4 by
      rw [show (l : ℤ) - 3 = ((l + 1 : ℕ) : ℤ) - (4 : ℕ) by omega, zpow_sub₀ hz,
        zpow_natCast, zpow_natCast],
    show z ^ ((l : ℤ) - 2) = z ^ (l + 1) / z ^ 3 by
      rw [show (l : ℤ) - 2 = ((l + 1 : ℕ) : ℤ) - (3 : ℕ) by omega, zpow_sub₀ hz,
        zpow_natCast, zpow_natCast],
    show z ^ (l : ℤ) = z ^ (l + 1) / z by
      rw [show (l : ℤ) = ((l + 1 : ℕ) : ℤ) - (1 : ℕ) by omega, zpow_sub₀ hz,
        zpow_natCast, zpow_natCast, pow_one],
    show z ^ ((l : ℤ) + 1) = z ^ (l + 1) by
      rw [show (l : ℤ) + 1 = ((l + 1 : ℕ) : ℤ) by omega, zpow_natCast],
    show z ^ ((l : ℤ) + 2) = z ^ (l + 1) * z by
      rw [show (l : ℤ) + 2 = ((l + 2 : ℕ) : ℤ) by omega, zpow_natCast, pow_succ]]

private theorem sum_range_sq_mul_pow (m : ℕ) {z : ℝ} (hz : z ≠ 1) :
    ∑ n ∈ Finset.range m, (n : ℝ) ^ 2 * z ^ n =
      (z * (1 + z) - z ^ m * ((m : ℝ) ^ 2 * (1 - z) ^ 2 +
        2 * (m : ℝ) * z * (1 - z) + z * (1 + z))) / (1 - z) ^ 3 := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]; field_simp [h1z]; push_cast
    rw [show z ^ (m + 1) = z ^ m * z from pow_succ z m]; ring

private theorem sum_range_inv_pow (l : ℕ) {z : ℝ} (hz : z ≠ 0) (hz1 : z ≠ 1) :
    ∑ n ∈ Finset.range l, (z ^ (n + 1))⁻¹ = (1 - z / z ^ (l + 1)) / (z - 1) := by
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  induction l with
  | zero => simp [pow_one, hz]
  | succ l ih =>
    have hzm := pow_ne_zero (l + 1) hz
    rw [Finset.sum_range_succ, ih, pow_succ z (l + 1)]; field_simp [hz, hzm, hz1']; ring

private theorem sum_range_nat :
    ∀ l : ℕ, ∑ n ∈ Finset.range l, (n : ℝ) = (l : ℝ) * ((l : ℝ) - 1) / 2
  | 0 => by simp
  | l + 1 => by rw [Finset.sum_range_succ, sum_range_nat l]; push_cast; ring

private theorem algebraic_conjectured_f_match (l : ℕ) {z : ℝ}
    (hz : 0 < z) (hz1 : z ≠ 1) (v₁ : Fin (l + 1) → ℝ)
    (hrec : ∀ i : Fin (l + 1), (transferMatrix l z 1 *ᵥ v₁) i - (1 + z) * v₁ i =
      (1 + z) * (ballCurrentTM l z - i.val)) :
    2 / ((1 + z) * partitionZ l z) *
        ∑ n : Fin l, z ^ (n.val + 1) * (v₁ n.succ - v₁ n.castSucc) ^ 2 -
      (1 / partitionZ l z) *
        ∑ n : Fin (l + 1), z ^ n.val * ((n.val : ℝ) - ballCurrentTM l z) ^ 2 =
      eqTimeCurrentVarTM l z := by
  have hz_ne := hz.ne'
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have h1zp : 1 + z ≠ 0 := by linarith
  have hw_ne := pow_ne_zero (l + 1) hz_ne
  have h1w : 1 - z ^ (l + 1) ≠ 0 := fun h ↦ hz1 ((pow_left_inj₀ hz.le zero_le_one
    (Nat.succ_ne_zero l)).mp (by simpa using (sub_eq_zero.mp h).symm))
  have hZ := partitionZ_eq l hz1
  let w := z ^ (l + 1)
  let j₁ := ballCurrentTM l z
  let S : ℕ → ℝ := fun n ↦ ∑ m ∈ Finset.range (n + 1), z ^ m * (j₁ - m)
  have hS_formula (n : ℕ) : S n =
      (((n : ℝ) + 1) * (1 - w) + ((l : ℝ) + 1) * w) * z ^ (n + 1) / ((1 - z) * (1 - w)) -
        ((l : ℝ) + 1) * w / ((1 - z) * (1 - w)) := by
    dsimp [S]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [show ∑ m ∈ Finset.range (n + 1), z ^ m = (1 - z ^ (n + 1)) / (1 - z) by
        rw [geom_sum_eq hz1]; field_simp [h1z]; ring,
      show ∑ m ∈ Finset.range (n + 1), z ^ m * (m : ℝ) =
        (z - ((n : ℝ) + 1) * z ^ (n + 1) + (n : ℝ) * z ^ (n + 2)) / (1 - z) ^ 2 by
        rw [Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, sum_range_mul_pow (n + 1) hz1]
        push_cast; ring_nf]
    dsimp [j₁, ballCurrentTM, w]; field_simp [h1z, h1w]; rw [pow_succ z (n + 1)]; ring
  have hdn_sq (n : Fin l) : z ^ (n.val + 1) * (v₁ n.succ - v₁ n.castSucc) ^ 2 =
      (1 + z) ^ 2 * ((z ^ (n.val + 1))⁻¹ * (S n.val) ^ 2) := by
    have hzn1 := pow_ne_zero (n.val + 1) hz_ne
    have hd : v₁ n.succ - v₁ n.castSucc = (1 + z) * S n.val * (z ^ (n.val + 1))⁻¹ := by
      rw [← abel_diff_eq l z j₁ v₁ hrec n]; field_simp [hzn1]
    rw [hd]; field_simp [hzn1]
  let a : ℝ := 1 - w
  let b : ℝ := 1 - w + ((l : ℝ) + 1) * w
  let c : ℝ := ((l : ℝ) + 1) * w
  let F : ℕ → ℝ := fun n ↦
    z * (a ^ 2 * ((n : ℝ) ^ 2 * z ^ n) + 2 * a * b * ((n : ℝ) * z ^ n) + b ^ 2 * z ^ n) -
      2 * c * (a * (n : ℝ) + b) + c ^ 2 * (z ^ (n + 1))⁻¹
  have hS_sq (n : ℕ) : (z ^ (n + 1))⁻¹ * (S n) ^ 2 = (1 / ((1 - z) ^ 2 * (1 - w) ^ 2)) * F n := by
    have hzn1 := pow_ne_zero (n + 1) hz_ne
    rw [hS_formula n]; dsimp [a, b, c, F]; field_simp [h1z, h1w, hzn1]; rw [pow_succ' z n]; ring
  have hsum_A : ∑ n : Fin l, z ^ (n.val + 1) * (v₁ n.succ - v₁ n.castSucc) ^ 2 =
      ((1 + z) ^ 2 / ((1 - z) ^ 2 * (1 - w) ^ 2)) *
        (z * (a ^ 2 * ((z * (1 + z) - (w / z) * ((l : ℝ) ^ 2 * (1 - z) ^ 2 +
            2 * (l : ℝ) * z * (1 - z) + z * (1 + z))) / (1 - z) ^ 3) +
          2 * a * b * ((z - (l : ℝ) * (w / z) + ((l : ℝ) - 1) * w) / (1 - z) ^ 2) +
          b ^ 2 * ((1 - (w / z)) / (1 - z))) -
        2 * c * (a * ((l : ℝ) * ((l : ℝ) - 1) / 2) + b * (l : ℝ)) +
        c ^ 2 * ((1 - z / w) / (z - 1))) := by
    have hcongr : ∑ n : Fin l, z ^ (n.val + 1) * (v₁ n.succ - v₁ n.castSucc) ^ 2 =
        ((1 + z) ^ 2 / ((1 - z) ^ 2 * (1 - w) ^ 2)) * ∑ n ∈ Finset.range l, F n := by
      simp_rw [hdn_sq, hS_sq]
      rw [Fin.sum_univ_eq_sum_range (fun n ↦ (1 + z) ^ 2 * (1 / ((1 - z) ^ 2 * (1 - w) ^ 2) *
          F n)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcongr]; congr 1
    have hzl : z ^ l = w / z := by dsimp [w]; rw [pow_succ]; field_simp [hz_ne]
    have hg0 : ∑ n ∈ Finset.range l, z ^ n = (1 - w / z) / (1 - z) := by
      rw [geom_sum_eq hz1, hzl]; field_simp [h1z]; ring
    simp only [F, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, hg0, sum_range_mul_pow l hz1,
      sum_range_sq_mul_pow l hz1, hzl, sum_range_nat l, sum_range_inv_pow l hz_ne hz1]; ring
  have hsum_B :
      (1 / partitionZ l z) * ∑ n : Fin (l + 1), z ^ n.val * ((n.val : ℝ) - j₁) ^ 2 =
        (1 - z) / (1 - w) * ((z * (1 + z) - w * (((l : ℝ) + 1) ^ 2 * (1 - z) ^ 2 +
          2 * ((l : ℝ) + 1) * z * (1 - z) + z * (1 + z))) / (1 - z) ^ 3) - j₁ ^ 2 := by
    have hj : ∑ n : Fin (l + 1), (n.val : ℝ) * z ^ n.val = j₁ * partitionZ l z := by
      dsimp [j₁]; rw [← sum_mul_piWeight_div_partitionZ l hz hz1]
      field_simp [(partitionZ_pos l hz.le).ne']
    have hsq : ∑ n : Fin (l + 1), (n.val : ℝ) ^ 2 * z ^ n.val =
        (z * (1 + z) - w * (((l : ℝ) + 1) ^ 2 * (1 - z) ^ 2 +
          2 * ((l : ℝ) + 1) * z * (1 - z) + z * (1 + z))) / (1 - z) ^ 3 := by
      rw [Fin.sum_univ_eq_sum_range (fun n ↦ (n : ℝ) ^ 2 * z ^ n),
        sum_range_sq_mul_pow (l + 1) hz1]; push_cast; rfl
    rw [sum_sq_sub_mean l z j₁ hj, hsq, hZ]; dsimp [w]; field_simp [h1z, h1w]
  rw [hsum_A, hsum_B, eqTimeCurrentVarTM_eq_fRat l hz_ne, hZ]
  dsimp [a, b, c, j₁, ballCurrentTM, w, fRat]
  have hzm1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  field_simp [hz_ne, hw_ne, h1z, hzm1, h1w, h1zp]; ring

/-- Main theorem (Appendix B, (\ref{eq:conjectured_f})): for all $l \in \mathbb{N}$ ($l \ge 1$),
$z > 0$, $z \ne 1$,
$\left.\frac{d^2}{d\varepsilon^2}\ln \Lambda(\varepsilon)\right|_{\varepsilon=0}$
equals `eqTimeCurrentVarTM l z`. -/
theorem deriv_two_log_perronRootY_exp_zero (l : ℕ) {z : ℝ} (hz : 0 < z) (hz1 : z ≠ 1) :
    deriv^[2] (fun ε ↦ Real.log (perronRootY l z (Real.exp ε))) 0 = eqTimeCurrentVarTM l z := by
  obtain ⟨Λ, v, hΛ, hv, hΛ0, hv0, hev⟩ := exists_smooth_perronBranch l hz
  have hid := branch_deriv_identities l hz hΛ hv hΛ0 hv0 (hev.mono fun _ h ↦ ⟨h.1, h.2.1⟩)
  have hcongr : (fun ε ↦ Real.log (perronRootY l z (Real.exp ε))) =ᶠ[𝓝 0] fun ε ↦ Real.log (Λ ε) :=
    hev.mono fun _ h ↦ by dsimp only; rw [← h.2.2]
  change deriv (deriv fun ε ↦ Real.log (perronRootY l z (Real.exp ε))) 0 = _
  rw [hcongr.deriv.deriv.eq_of_nhds]
  change deriv^[2] (fun ε ↦ Real.log (Λ ε)) 0 = _
  rw [hid.2.2]
  have hrec := hid.2.1
  simp_rw [sum_mul_piWeight_div_partitionZ l hz hz1] at hrec
  rw [sum_mul_piWeight_div_partitionZ l hz hz1]
  exact algebraic_conjectured_f_match l hz hz1 (fun i ↦ deriv (fun ε ↦ v ε i) 0) hrec

/-- Specialization at $l = 1$ (Table `\ref{tab:drude}`): $f^{(1)}(z) = \frac{z}{(1 + z)^2}$. -/
theorem eqTimeCurrentVarTM_one {z : ℝ} (hz : z ≠ 0) (hz1 : z ≠ 1) (hz_neg : z ≠ -1) :
    eqTimeCurrentVarTM 1 z = z / (1 + z) ^ 2 := by
  rw [eqTimeCurrentVarTM_eq_fRat 1 hz]
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have h1pz : 1 + z ≠ 0 := fun h ↦ hz_neg (by linarith)
  have h1z2 : 1 - z ^ 2 ≠ 0 := by
    rw [show (1 : ℝ) - z ^ 2 = (1 - z) * (1 + z) by ring]; exact mul_ne_zero h1z h1pz
  dsimp [fRat]; field_simp [hz, h1z, h1pz, h1z2]; ring

/-- Particle-hole duality symmetry of `eqTimeCurrentVarTM`: $f^{(l)}(z^{-1}) = f^{(l)}(z)$. -/
theorem eqTimeCurrentVarTM_inv (l : ℕ) {z : ℝ} (hz : z ≠ 0) (hz1 : z ≠ 1)
    (hzl : z ^ (l + 1) ≠ 1) :
    eqTimeCurrentVarTM l z⁻¹ = eqTimeCurrentVarTM l z := by
  rw [eqTimeCurrentVarTM_eq_fRat l (inv_ne_zero hz), eqTimeCurrentVarTM_eq_fRat l hz, inv_pow]
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have h1zi : 1 - z⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hz1).symm
  have h1w : 1 - z ^ (l + 1) ≠ 0 := sub_ne_zero.mpr hzl.symm
  have hw_ne := pow_ne_zero (l + 1) hz
  have h1wi : 1 - (z ^ (l + 1))⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hzl).symm
  set w : ℝ := z ^ (l + 1)
  change fRat z⁻¹ w⁻¹ (l : ℝ) = fRat z w (l : ℝ)
  clear_value w; dsimp [fRat]; field_simp [hz, hw_ne, h1z, h1zi, h1w, h1wi]; ring

/-- Concrete Table 3 check (`p = 0.2`, `z = 1/4`, `l = 2`):
`eqTimeCurrentVarTM 2 (1 / 4) = 692 / 1029`. -/
theorem eqTimeCurrentVarTM_two_quarter : eqTimeCurrentVarTM 2 (1 / 4 : ℝ) = 692 / 1029 := by
  rw [eqTimeCurrentVarTM_def]; simp only [gZ_apply]; norm_num

/-- Concrete Table 3 check (`p = 0.4`, `z = 2/3`, `l = 2`):
`eqTimeCurrentVarTM 2 (2 / 3) = 12282 / 6859`. -/
theorem eqTimeCurrentVarTM_two_two_thirds :
    eqTimeCurrentVarTM 2 (2 / 3 : ℝ) = 12282 / 6859 := by
  rw [eqTimeCurrentVarTM_def]; simp only [gZ_apply]; norm_num

end BoxBallSystem

end Papers.arxiv_2201_13126
