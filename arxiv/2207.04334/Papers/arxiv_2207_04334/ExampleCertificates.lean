module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Kousoulidis and Fulvio Forni,
   "Polyhedral Estimation of L_1 and L_infty Incremental Gains of Nonlinear Systems",
   arXiv:2207.04334 (v1), https://arxiv.org/abs/2207.04334v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2207_04334.GainComputationAndSynthesis

/-!
# Exact Integer-Scaled Polyhedral Certificates for Section 5

Provides decidable integer-scaled certificate verification lemmas (`isLinftyGainFeasible_of_intSym`,
`isLoneGainFeasible_of_intSym`, `zero_mem_interior_vRepSet_of_int`) together with exact Section 5
polyhedral certificates checked by kernel reduction (`decide`).
-/

public section

namespace Papers.arxiv_2207_04334

open Matrix Set
open scoped ENNReal Matrix

/-- Computable finite sum over `Fin n` in `ℤ`, compatible with kernel `decide`. -/
@[expose] def sumFinZ : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => sumFinZ n (fun i ↦ f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Computable absolute value in `ℤ`, compatible with kernel `decide`. -/
@[expose] def absZ (z : ℤ) : ℤ := if z < 0 then -z else z

/-- Computable universal quantifier over `Fin n` returning `Bool`. -/
@[expose] def allFinB : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allFinB n (fun i ↦ p i.castSucc) && p ⟨n, Nat.lt_succ_self n⟩

/-- Computable `Bool` checker for symmetric `IsLinftyGainFeasible` certificates. -/
@[expose] def checkIntSymLinftyBool {k n nw nz q : ℕ}
    (dA dB dC dH dEz dEw : ℤ)
    (dP : Fin nz → ℤ)
    (dM : Fin k → Fin q → ℤ)
    (A_z : Fin k → Matrix (Fin n) (Fin n) ℤ)
    (B_z : Matrix (Fin n) (Fin nw) ℤ)
    (C_z : Matrix (Fin nz) (Fin n) ℤ)
    (Hh_z : Matrix (Fin q) (Fin n) ℤ)
    (P_pos P_neg : Matrix (Fin nz) (Fin q) ℤ)
    (M11 M12 : Fin k → Matrix (Fin q) (Fin q) ℤ)
    (ez_z ew_z : ℤ) : Bool :=
  decide (0 < dA) && decide (0 < dB) && decide (0 < dC) && decide (0 < dH) &&
    decide (0 < dEz) && decide (0 < dEw) && decide (0 < ew_z) &&
    allFinB nz (fun r ↦ decide (0 < dP r)) &&
    allFinB k (fun i ↦ allFinB q (fun r ↦ decide (0 < dM i r))) &&
    allFinB k (fun i ↦ allFinB q (fun u ↦ allFinB q (fun j ↦
      (decide (u = j) || decide (0 ≤ M11 i u j)) && decide (0 ≤ M12 i u j)))) &&
    allFinB k (fun i ↦ allFinB q (fun r ↦ allFinB n (fun c ↦
      decide (dM i r * sumFinZ n (fun s ↦ Hh_z r s * A_z i s c) =
        dA * sumFinZ q (fun u ↦ (M11 i r u - M12 i r u) * Hh_z u c))))) &&
    allFinB k (fun i ↦ allFinB q (fun j ↦
      decide (dM i j * ew_z * sumFinZ nw (fun c ↦ absZ (sumFinZ n (fun s ↦ Hh_z j s * B_z s c))) +
        dEw * dB * dH * sumFinZ q (fun u ↦ M11 i j u + M12 i j u) = 0))) &&
    allFinB nz (fun r ↦ allFinB q (fun j ↦
      decide (0 ≤ P_pos r j) && decide (0 ≤ P_neg r j))) &&
    allFinB nz (fun r ↦ allFinB n (fun c ↦
      decide (dP r * dH * C_z r c =
        dC * sumFinZ q (fun j ↦ (P_pos r j - P_neg r j) * Hh_z j c)))) &&
    allFinB nz (fun r ↦
      decide (dEz * sumFinZ q (fun j ↦ P_pos r j + P_neg r j) = dP r * ez_z))

/-- Computable rational pair addition `(n₁, d₁) + (n₂, d₂)` over `ℤ × ℤ`. -/
@[expose] def ratZAdd (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

/-- Computable finite rational sum over `Fin n` in `ℤ × ℤ`. -/
@[expose] def sumRatZ : (n : ℕ) → (Fin n → ℤ × ℤ) → ℤ × ℤ
  | 0, _ => (0, 1)
  | n + 1, f => ratZAdd (sumRatZ n (fun i ↦ f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

/-- Computable `Bool` check for `(A *ᵥ x) + r • x + B *ᵥ u = 0` over integer-scaled vectors. -/
@[expose] def checkRatExpModeBool {n nw : ℕ} (dA dB dr dx du : ℤ)
    (A_z : Matrix (Fin n) (Fin n) ℤ) (B_z : Matrix (Fin n) (Fin nw) ℤ)
    (r_z : ℤ) (x_z : Fin n → ℤ) (u_z : Fin nw → ℤ) : Bool :=
  decide (0 < dA) && decide (0 < dB) && decide (0 < dr) && decide (0 < dx) && decide (0 < du) &&
    allFinB n (fun i ↦
      decide (dr * dB * du * sumFinZ n (fun j ↦ A_z i j * x_z j) +
        dA * dB * du * r_z * x_z i +
        dA * dr * dx * sumFinZ nw (fun j ↦ B_z i j * u_z j) = 0))

/-- Computable `Bool` check for `∑ k, (a k / da) • (v k / dv k) = target / dt`. -/
@[expose] def checkRatVecLinCombBool {M n : ℕ} (da dt : ℤ) (dv : Fin M → ℤ)
    (a : Fin M → ℤ) (v : Fin M → Fin n → ℤ) (target : Fin n → ℤ) : Bool :=
  decide (0 < da) && decide (0 < dt) && allFinB M (fun k ↦ decide (0 < dv k)) &&
    allFinB n (fun i ↦
      let s := sumRatZ M (fun k ↦ (a k * v k i, da * dv k))
      decide (s.1 * dt = target i * s.2))

noncomputable section

section IntCertHelpers

theorem allFinB_eq_true {n : ℕ} {p : Fin n → Bool} (h : allFinB n p = true) :
    ∀ i : Fin n, p i = true := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
      simp only [allFinB, Bool.and_eq_true] at h
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ih h.1 j) i
      exact h.2

theorem sumFinZ_eq_sum {n : ℕ} (f : Fin n → ℤ) :
    (sumFinZ n f : ℝ) = ∑ i : Fin n, (f i : ℝ) := by
  induction n with
  | zero => simp [sumFinZ]
  | succ n ih =>
      rw [Fin.sum_univ_castSucc, sumFinZ, Int.cast_add, ih]
      rfl

theorem absZ_cast (z : ℤ) : (absZ z : ℝ) = |(z : ℝ)| := by
  unfold absZ
  split_ifs with h
  · have h' : (z : ℝ) < 0 := Int.cast_lt_zero.mpr h
    rw [Int.cast_neg, abs_of_neg h']
  · have h' : 0 ≤ (z : ℝ) := Int.cast_nonneg (not_lt.mp h)
    rw [abs_of_nonneg h']

theorem sumRatZ_eq_sum {n : ℕ} (f : Fin n → ℤ × ℤ) (hf : ∀ i, 0 < (f i).2) :
    0 < (sumRatZ n f).2 ∧
      ((sumRatZ n f).1 : ℝ) / (sumRatZ n f).2 = ∑ i : Fin n, ((f i).1 : ℝ) / (f i).2 := by
  induction n with
  | zero => simp [sumRatZ]
  | succ n ih =>
      have hsub := ih (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc)
      have hlast : 0 < (f ⟨n, Nat.lt_succ_self n⟩).2 := hf ⟨n, Nat.lt_succ_self n⟩
      refine ⟨mul_pos hsub.1 hlast, ?_⟩
      rw [Fin.sum_univ_castSucc, sumRatZ, ratZAdd, Int.cast_add, Int.cast_mul, Int.cast_mul,
        Int.cast_mul]
      have hd1 : ((sumRatZ n (fun i ↦ f i.castSucc)).2 : ℝ) ≠ 0 :=
        (Int.cast_pos.mpr hsub.1).ne'
      have hd2 : ((f ⟨n, Nat.lt_succ_self n⟩).2 : ℝ) ≠ 0 := (Int.cast_pos.mpr hlast).ne'
      rw [← hsub.2]
      change _ = _ + ((f ⟨n, Nat.lt_succ_self n⟩).1 : ℝ) / (f ⟨n, Nat.lt_succ_self n⟩).2
      field_simp [hd1, hd2]

/-- Real matrix lifted from an integer matrix with common positive denominator `d`. -/
@[expose] def matOfInt {r c : ℕ} (d : ℤ) (M : Matrix (Fin r) (Fin c) ℤ) :
    Matrix (Fin r) (Fin c) ℝ :=
  (d : ℝ)⁻¹ • M.map Int.cast

/-- Real matrix lifted from an integer matrix with per-row denominators `d : Fin r → ℤ`. -/
@[expose] def matOfIntRows {r c : ℕ} (d : Fin r → ℤ) (M : Matrix (Fin r) (Fin c) ℤ) :
    Matrix (Fin r) (Fin c) ℝ :=
  Matrix.of fun i j ↦ (d i : ℝ)⁻¹ * (M i j : ℝ)

/-- Real matrix lifted from an integer matrix with per-column denominators `d : Fin c → ℤ`. -/
@[expose] def matOfIntCols {r c : ℕ} (d : Fin c → ℤ) (M : Matrix (Fin r) (Fin c) ℤ) :
    Matrix (Fin r) (Fin c) ℝ :=
  Matrix.of fun i j ↦ (d j : ℝ)⁻¹ * (M i j : ℝ)

@[simp]
theorem matOfInt_apply {r c : ℕ} (d : ℤ) (M : Matrix (Fin r) (Fin c) ℤ)
    (i : Fin r) (j : Fin c) :
    matOfInt d M i j = (d : ℝ)⁻¹ * (M i j : ℝ) := by
  simp [matOfInt]

@[simp]
theorem matOfIntRows_apply {r c : ℕ} (d : Fin r → ℤ) (M : Matrix (Fin r) (Fin c) ℤ)
    (i : Fin r) (j : Fin c) :
    matOfIntRows d M i j = (d i : ℝ)⁻¹ * (M i j : ℝ) := by
  simp [matOfIntRows]

@[simp]
theorem matOfIntCols_apply {r c : ℕ} (d : Fin c → ℤ) (M : Matrix (Fin r) (Fin c) ℤ)
    (i : Fin r) (j : Fin c) :
    matOfIntCols d M i j = (d j : ℝ)⁻¹ * (M i j : ℝ) := by
  simp [matOfIntCols]

private lemma matOfInt_transpose {r c : ℕ} (d : ℤ) (M : Matrix (Fin r) (Fin c) ℤ) :
    (matOfInt d M)ᵀ = matOfInt d Mᵀ := by
  ext i j; rfl

private lemma matOfIntCols_transpose {r c : ℕ} (d : Fin c → ℤ) (M : Matrix (Fin r) (Fin c) ℤ) :
    (matOfIntCols d M)ᵀ = matOfIntRows d Mᵀ := by
  ext i j; rfl

/-- Integer certificate conditions for symmetric `IsLinftyGainFeasible` certificates with per-row
denominators `dP` and `dM`. -/
def CheckIntSymLinfty {k n nw nz q : ℕ}
    (dA dB dC dH dEz dEw : ℤ)
    (dP : Fin nz → ℤ)
    (dM : Fin k → Fin q → ℤ)
    (A_z : Fin k → Matrix (Fin n) (Fin n) ℤ)
    (B_z : Matrix (Fin n) (Fin nw) ℤ)
    (C_z : Matrix (Fin nz) (Fin n) ℤ)
    (Hh_z : Matrix (Fin q) (Fin n) ℤ)
    (P_pos P_neg : Matrix (Fin nz) (Fin q) ℤ)
    (M11 M12 : Fin k → Matrix (Fin q) (Fin q) ℤ)
    (ez_z ew_z : ℤ) : Prop :=
  0 < dA ∧ 0 < dB ∧ 0 < dC ∧ 0 < dH ∧ 0 < dEz ∧ 0 < dEw ∧ 0 < ew_z ∧
    (∀ r, 0 < dP r) ∧ (∀ i r, 0 < dM i r) ∧
    (∀ i u j, (u ≠ j → 0 ≤ M11 i u j) ∧ 0 ≤ M12 i u j) ∧
    (∀ i r c, dM i r * sumFinZ n (fun s ↦ Hh_z r s * A_z i s c) =
      dA * sumFinZ q (fun u ↦ (M11 i r u - M12 i r u) * Hh_z u c)) ∧
    (∀ i j, dM i j * ew_z * sumFinZ nw (fun c ↦ absZ (sumFinZ n (fun s ↦ Hh_z j s * B_z s c))) +
      dEw * dB * dH * sumFinZ q (fun u ↦ M11 i j u + M12 i j u) = 0) ∧
    (∀ r j, 0 ≤ P_pos r j ∧ 0 ≤ P_neg r j) ∧
    (∀ r c, dP r * dH * C_z r c =
      dC * sumFinZ q (fun j ↦ (P_pos r j - P_neg r j) * Hh_z j c)) ∧
    (∀ r, dEz * sumFinZ q (fun j ↦ P_pos r j + P_neg r j) = dP r * ez_z)

/-- Soundness bridge from computable `checkIntSymLinftyBool` to `CheckIntSymLinfty`. -/
theorem checkIntSymLinfty_of_bool {k n nw nz q : ℕ}
    {dA dB dC dH dEz dEw : ℤ}
    {dP : Fin nz → ℤ}
    {dM : Fin k → Fin q → ℤ}
    {A_z : Fin k → Matrix (Fin n) (Fin n) ℤ}
    {B_z : Matrix (Fin n) (Fin nw) ℤ}
    {C_z : Matrix (Fin nz) (Fin n) ℤ}
    {Hh_z : Matrix (Fin q) (Fin n) ℤ}
    {P_pos P_neg : Matrix (Fin nz) (Fin q) ℤ}
    {M11 M12 : Fin k → Matrix (Fin q) (Fin q) ℤ}
    {ez_z ew_z : ℤ}
    (h : checkIntSymLinftyBool dA dB dC dH dEz dEw dP dM A_z B_z C_z Hh_z
      P_pos P_neg M11 M12 ez_z ew_z = true) :
    CheckIntSymLinfty dA dB dC dH dEz dEw dP dM A_z B_z C_z Hh_z
      P_pos P_neg M11 M12 ez_z ew_z := by
  unfold checkIntSymLinftyBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdA, hdB⟩, hdC⟩, hdH⟩, hdEz⟩, hdEw⟩, hew⟩, hdP⟩, hdM⟩,
    hM_nn⟩, hHA⟩, hM_row⟩, hP_nn⟩, hPH⟩, hP_row⟩
  refine ⟨hdA, hdB, hdC, hdH, hdEz, hdEw, hew, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    have hr := allFinB_eq_true hdP r
    exact of_decide_eq_true hr
  · intro i r
    exact of_decide_eq_true (allFinB_eq_true (allFinB_eq_true hdM i) r)
  · intro i u j
    have hij := allFinB_eq_true (allFinB_eq_true (allFinB_eq_true hM_nn i) u) j
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hij
    refine ⟨fun hne ↦ ?_, hij.2⟩
    rcases hij.1 with heq | hle
    · exact absurd heq hne
    · exact hle
  · intro i r c
    exact of_decide_eq_true
      (allFinB_eq_true (allFinB_eq_true (allFinB_eq_true hHA i) r) c)
  · intro i j
    exact of_decide_eq_true (allFinB_eq_true (allFinB_eq_true hM_row i) j)
  · intro r j
    have hrj := allFinB_eq_true (allFinB_eq_true hP_nn r) j
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrj
    exact hrj
  · intro r c
    exact of_decide_eq_true (allFinB_eq_true (allFinB_eq_true hPH r) c)
  · intro r
    exact of_decide_eq_true (allFinB_eq_true hP_row r)

/-- Bridge from `CheckIntSymLinfty` to `IsLinftyGainFeasible`. -/
theorem isLinftyGainFeasible_of_intSym {k n nw nz q : ℕ}
    {dA dB dC dH dEz dEw : ℤ}
    {dP : Fin nz → ℤ}
    {dM : Fin k → Fin q → ℤ}
    {A_z : Fin k → Matrix (Fin n) (Fin n) ℤ}
    {B_z : Matrix (Fin n) (Fin nw) ℤ}
    {C_z : Matrix (Fin nz) (Fin n) ℤ}
    {Hh_z : Matrix (Fin q) (Fin n) ℤ}
    {P_pos P_neg : Matrix (Fin nz) (Fin q) ℤ}
    {M11 M12 : Fin k → Matrix (Fin q) (Fin q) ℤ}
    {ez_z ew_z : ℤ}
    (hchk : CheckIntSymLinfty dA dB dC dH dEz dEw dP dM A_z B_z C_z Hh_z
      P_pos P_neg M11 M12 ez_z ew_z) :
    let Hh := matOfInt dH Hh_z
    let H : Matrix (Fin q ⊕ Fin q) (Fin n) ℝ := vStack Hh (-Hh)
    let P : Matrix (Fin nz ⊕ Fin nz) (Fin q ⊕ Fin q) ℝ :=
      vStack (hStack (matOfIntRows dP P_pos) (matOfIntRows dP P_neg))
        (hStack (matOfIntRows dP P_neg) (matOfIntRows dP P_pos))
    let M : Fin k → Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℝ := fun i ↦
      vStack (hStack (matOfIntRows (dM i) (M11 i)) (matOfIntRows (dM i) (M12 i)))
        (hStack (matOfIntRows (dM i) (M12 i)) (matOfIntRows (dM i) (M11 i)))
    IsLinftyGainFeasible (fun i ↦ matOfInt dA (A_z i)) (matOfInt dB B_z) (matOfInt dC C_z)
      H ((ez_z : ℝ) / dEz) ((ew_z : ℝ) / dEw) P M := by
  rcases hchk with ⟨hdA, hdB, hdC, hdH, hdEz, hdEw, hew, hdP, hdM,
    hM_nn, hHA, hM_row, hP_nn, hPH, hP_row⟩
  have hdA' : (0 : ℝ) < dA := Int.cast_pos.mpr hdA
  have hdB' : (0 : ℝ) < dB := Int.cast_pos.mpr hdB
  have hdC' : (0 : ℝ) < dC := Int.cast_pos.mpr hdC
  have hdH' : (0 : ℝ) < dH := Int.cast_pos.mpr hdH
  have hdP' : ∀ r, (0 : ℝ) < dP r := fun r ↦ Int.cast_pos.mpr (hdP r)
  have hdM' : ∀ i r, (0 : ℝ) < dM i r := fun i r ↦ Int.cast_pos.mpr (hdM i r)
  have hdEz' : (0 : ℝ) < dEz := Int.cast_pos.mpr hdEz
  have hdEw' : (0 : ℝ) < dEw := Int.cast_pos.mpr hdEw
  have hew' : (0 : ℝ) < ew_z := Int.cast_pos.mpr hew
  refine ⟨⟨div_pos hew' hdEw', fun i ↦ ⟨?_, ?_, ?_⟩⟩, ⟨?_, ?_, ?_⟩⟩
  · intro u v huv
    cases u with
    | inl u =>
        cases v with
        | inl v =>
            have hne : u ≠ v := fun h ↦ huv (congrArg Sum.inl h)
            exact mul_nonneg (inv_nonneg.mpr (hdM' i u).le)
              (Int.cast_nonneg ((hM_nn i u v).1 hne))
        | inr v =>
            exact mul_nonneg (inv_nonneg.mpr (hdM' i u).le) (Int.cast_nonneg (hM_nn i u v).2)
    | inr u =>
        cases v with
        | inl v =>
            exact mul_nonneg (inv_nonneg.mpr (hdM' i u).le) (Int.cast_nonneg (hM_nn i u v).2)
        | inr v =>
            have hne : u ≠ v := fun h ↦ huv (congrArg Sum.inr h)
            exact mul_nonneg (inv_nonneg.mpr (hdM' i u).le)
              (Int.cast_nonneg ((hM_nn i u v).1 hne))
  · have hsub : ∀ (r : Fin q) (c : Fin n),
        (dM i r : ℝ) * ∑ s : Fin n, (Hh_z r s : ℝ) * (A_z i s c : ℝ) =
          (dA : ℝ) * ∑ u : Fin q, ((M11 i r u : ℝ) - (M12 i r u : ℝ)) * (Hh_z u c : ℝ) := by
      intro r c
      have h := congrArg (Int.cast (R := ℝ)) (hHA i r c)
      simpa [sumFinZ_eq_sum] using h
    ext r c
    cases r with
    | inl r =>
        simp only [vStack_apply_inl, Matrix.mul_apply, Fintype.sum_sum_type, hStack_apply_inl,
          hStack_apply_inr, vStack_apply_inr, Matrix.neg_apply, matOfInt_apply, matOfIntRows_apply]
        have hl : (∑ s : Fin n, (dH : ℝ)⁻¹ * (Hh_z r s : ℝ) * ((dA : ℝ)⁻¹ * (A_z i s c : ℝ))) =
            (dH : ℝ)⁻¹ * (dA : ℝ)⁻¹ * ∑ s : Fin n, (Hh_z r s : ℝ) * (A_z i s c : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
        have hr : (∑ u : Fin q, (dM i r : ℝ)⁻¹ * (M11 i r u : ℝ) *
                ((dH : ℝ)⁻¹ * (Hh_z u c : ℝ)) +
              ∑ u : Fin q, (dM i r : ℝ)⁻¹ * (M12 i r u : ℝ) *
                -((dH : ℝ)⁻¹ * (Hh_z u c : ℝ))) =
            (dM i r : ℝ)⁻¹ * (dH : ℝ)⁻¹ *
              ∑ u : Fin q, ((M11 i r u : ℝ) - (M12 i r u : ℝ)) * (Hh_z u c : ℝ) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ by ring
        rw [hl, hr]
        have := hsub r c
        field_simp [hdA'.ne', hdH'.ne', (hdM' i r).ne']
        linarith
    | inr r =>
        simp only [vStack_apply_inr, Matrix.mul_apply, Fintype.sum_sum_type, hStack_apply_inl,
          hStack_apply_inr, vStack_apply_inl, Matrix.neg_apply, matOfInt_apply, matOfIntRows_apply]
        have hl : (∑ s : Fin n, -((dH : ℝ)⁻¹ * (Hh_z r s : ℝ)) * ((dA : ℝ)⁻¹ * (A_z i s c : ℝ))) =
            -((dH : ℝ)⁻¹ * (dA : ℝ)⁻¹ * ∑ s : Fin n, (Hh_z r s : ℝ) * (A_z i s c : ℝ)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
        have hr : (∑ u : Fin q, (dM i r : ℝ)⁻¹ * (M12 i r u : ℝ) *
                ((dH : ℝ)⁻¹ * (Hh_z u c : ℝ)) +
              ∑ u : Fin q, (dM i r : ℝ)⁻¹ * (M11 i r u : ℝ) *
                -((dH : ℝ)⁻¹ * (Hh_z u c : ℝ))) =
            -((dM i r : ℝ)⁻¹ * (dH : ℝ)⁻¹ *
              ∑ u : Fin q, ((M11 i r u : ℝ) - (M12 i r u : ℝ)) * (Hh_z u c : ℝ)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ by ring
        rw [hl, hr]
        have := hsub r c
        field_simp [hdA'.ne', hdH'.ne', (hdM' i r).ne']
        linarith
  · have hrow : ∀ j : Fin q,
        (dM i j : ℝ) * (ew_z : ℝ) * ∑ c : Fin nw, |∑ s : Fin n, (Hh_z j s : ℝ) * (B_z s c : ℝ)| +
          (dEw : ℝ) * (dB : ℝ) * (dH : ℝ) *
            ∑ u : Fin q, ((M11 i j u : ℝ) + (M12 i j u : ℝ)) = 0 := by
      intro j
      have h := congrArg (Int.cast (R := ℝ)) (hM_row i j)
      simpa [sumFinZ_eq_sum, absZ_cast] using h
    have hnorm : ∀ j : Fin q,
        vecL1Norm ((matOfInt dB B_z)ᵀ *ᵥ matOfInt dH Hh_z j) =
          (dB : ℝ)⁻¹ * (dH : ℝ)⁻¹ *
            ∑ c : Fin nw, |∑ s : Fin n, (Hh_z j s : ℝ) * (B_z s c : ℝ)| := by
      intro j
      simp only [vecL1Norm_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply, matOfInt_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hsum : (∑ x : Fin n, (dB : ℝ)⁻¹ * (B_z x c : ℝ) * ((dH : ℝ)⁻¹ * (Hh_z j x : ℝ))) =
          (dB : ℝ)⁻¹ * (dH : ℝ)⁻¹ * ∑ s : Fin n, (Hh_z j s : ℝ) * (B_z s c : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hsum, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hdB') (inv_pos.mpr hdH'))]
    ext j
    cases j with
    | inl j =>
        simp only [Pi.smul_apply, smul_eq_mul, linftyInputFacetNorms_apply]
        have hv : vStack (matOfInt dH Hh_z) (-matOfInt dH Hh_z) (Sum.inl j) =
            matOfInt dH Hh_z j := by ext c; simp
        rw [hv, hnorm j]
        simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Fintype.sum_sum_type,
          vStack_apply_inl, hStack_apply_inl, hStack_apply_inr, matOfIntRows_apply]
        have hrhs : (∑ u : Fin q, (dM i j : ℝ)⁻¹ * (M11 i j u : ℝ) +
              ∑ u : Fin q, (dM i j : ℝ)⁻¹ * (M12 i j u : ℝ)) =
            (dM i j : ℝ)⁻¹ * ∑ u : Fin q, ((M11 i j u : ℝ) + (M12 i j u : ℝ)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ by ring
        rw [hrhs]
        have h1 := hrow j
        field_simp [(hdM' i j).ne', hdEw'.ne', hdB'.ne', hdH'.ne'] at h1 ⊢
        linarith
    | inr j =>
        simp only [Pi.smul_apply, smul_eq_mul, linftyInputFacetNorms_apply]
        have hv : vStack (matOfInt dH Hh_z) (-matOfInt dH Hh_z) (Sum.inr j) =
            -matOfInt dH Hh_z j := by ext c; simp
        rw [hv, Matrix.mulVec_neg, vecL1Norm_neg, hnorm j]
        simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Fintype.sum_sum_type,
          vStack_apply_inr, hStack_apply_inl, hStack_apply_inr, matOfIntRows_apply]
        have hrhs : (∑ u : Fin q, (dM i j : ℝ)⁻¹ * (M12 i j u : ℝ) +
              ∑ u : Fin q, (dM i j : ℝ)⁻¹ * (M11 i j u : ℝ)) =
            (dM i j : ℝ)⁻¹ * ∑ u : Fin q, ((M11 i j u : ℝ) + (M12 i j u : ℝ)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ by ring
        rw [hrhs]
        have h1 := hrow j
        field_simp [(hdM' i j).ne', hdEw'.ne', hdB'.ne', hdH'.ne'] at h1 ⊢
        linarith
  · intro r j
    cases r with
    | inl r =>
        cases j with
        | inl j => exact mul_nonneg (inv_nonneg.mpr (hdP' r).le) (Int.cast_nonneg (hP_nn r j).1)
        | inr j => exact mul_nonneg (inv_nonneg.mpr (hdP' r).le) (Int.cast_nonneg (hP_nn r j).2)
    | inr r =>
        cases j with
        | inl j => exact mul_nonneg (inv_nonneg.mpr (hdP' r).le) (Int.cast_nonneg (hP_nn r j).2)
        | inr j => exact mul_nonneg (inv_nonneg.mpr (hdP' r).le) (Int.cast_nonneg (hP_nn r j).1)
  · have hph : ∀ (r : Fin nz) (c : Fin n),
        (dP r : ℝ) * (dH : ℝ) * (C_z r c : ℝ) =
          (dC : ℝ) * ∑ j : Fin q, ((P_pos r j : ℝ) - (P_neg r j : ℝ)) * (Hh_z j c : ℝ) := by
      intro r c
      have h := congrArg (Int.cast (R := ℝ)) (hPH r c)
      simpa [sumFinZ_eq_sum] using h
    ext r c
    cases r with
    | inl r =>
        simp only [vStack_apply_inl, Matrix.mul_apply, Fintype.sum_sum_type, hStack_apply_inl,
          hStack_apply_inr, vStack_apply_inr, Matrix.neg_apply, matOfInt_apply, matOfIntRows_apply]
        have hr : (∑ j : Fin q, (dP r : ℝ)⁻¹ * (P_pos r j : ℝ) *
                ((dH : ℝ)⁻¹ * (Hh_z j c : ℝ)) +
              ∑ j : Fin q, (dP r : ℝ)⁻¹ * (P_neg r j : ℝ) *
                -((dH : ℝ)⁻¹ * (Hh_z j c : ℝ))) =
            (dP r : ℝ)⁻¹ * (dH : ℝ)⁻¹ *
              ∑ j : Fin q, ((P_pos r j : ℝ) - (P_neg r j : ℝ)) * (Hh_z j c : ℝ) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hr]
        have h1 := hph r c
        field_simp [(hdP' r).ne', hdH'.ne', hdC'.ne']
        linarith
    | inr r =>
        simp only [vStack_apply_inr, Matrix.neg_apply, Matrix.mul_apply, Fintype.sum_sum_type,
          hStack_apply_inl, hStack_apply_inr, vStack_apply_inl, matOfInt_apply, matOfIntRows_apply]
        have hr : (∑ j : Fin q, (dP r : ℝ)⁻¹ * (P_neg r j : ℝ) *
                ((dH : ℝ)⁻¹ * (Hh_z j c : ℝ)) +
              ∑ j : Fin q, (dP r : ℝ)⁻¹ * (P_pos r j : ℝ) *
                -((dH : ℝ)⁻¹ * (Hh_z j c : ℝ))) =
            -((dP r : ℝ)⁻¹ * (dH : ℝ)⁻¹ *
              ∑ j : Fin q, ((P_pos r j : ℝ) - (P_neg r j : ℝ)) * (Hh_z j c : ℝ)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hr]
        have h1 := hph r c
        field_simp [(hdP' r).ne', hdH'.ne', hdC'.ne']
        linarith
  · have hprow : ∀ r : Fin nz,
        (dEz : ℝ) * ∑ j : Fin q, ((P_pos r j : ℝ) + (P_neg r j : ℝ)) =
          (dP r : ℝ) * (ez_z : ℝ) := by
      intro r
      have h := congrArg (Int.cast (R := ℝ)) (hP_row r)
      simpa [sumFinZ_eq_sum] using h
    ext r
    cases r with
    | inl r =>
        simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, vStack_apply_inl, hStack_apply_inl, hStack_apply_inr,
          matOfIntRows_apply]
        have hr : (∑ j : Fin q, (dP r : ℝ)⁻¹ * (P_pos r j : ℝ) +
              ∑ j : Fin q, (dP r : ℝ)⁻¹ * (P_neg r j : ℝ)) =
            (dP r : ℝ)⁻¹ * ∑ j : Fin q, ((P_pos r j : ℝ) + (P_neg r j : ℝ)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hr]
        have h1 := hprow r
        field_simp [hdEz'.ne', (hdP' r).ne']
        linarith
    | inr r =>
        simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, vStack_apply_inr, hStack_apply_inl, hStack_apply_inr,
          matOfIntRows_apply]
        have hr : (∑ j : Fin q, (dP r : ℝ)⁻¹ * (P_neg r j : ℝ) +
              ∑ j : Fin q, (dP r : ℝ)⁻¹ * (P_pos r j : ℝ)) =
            (dP r : ℝ)⁻¹ * ∑ j : Fin q, ((P_pos r j : ℝ) + (P_neg r j : ℝ)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hr]
        have h1 := hprow r
        field_simp [hdEz'.ne', (hdP' r).ne']
        linarith

/-- Symmetric `ℤ`-scaled bridge to `IsLoneGainFeasible` via adjoint duality with per-column
denominators `dP` and `dM`. -/
theorem isLoneGainFeasible_of_intSym {k n nw nz q : ℕ}
    {dA dB dC dV dEw dEz : ℤ}
    {dP : Fin nw → ℤ}
    {dM : Fin k → Fin q → ℤ}
    {A_z : Fin k → Matrix (Fin n) (Fin n) ℤ}
    {B_z : Matrix (Fin n) (Fin nw) ℤ}
    {C_z : Matrix (Fin nz) (Fin n) ℤ}
    {Vh_z : Matrix (Fin n) (Fin q) ℤ}
    {P_pos P_neg : Matrix (Fin q) (Fin nw) ℤ}
    {M11 M12 : Fin k → Matrix (Fin q) (Fin q) ℤ}
    {ew_z ez_z : ℤ}
    (hchk : CheckIntSymLinfty dA dC dB dV dEw dEz dP dM
      (fun i ↦ (A_z i)ᵀ) C_zᵀ B_zᵀ Vh_zᵀ P_posᵀ P_negᵀ
      (fun i ↦ (M11 i)ᵀ) (fun i ↦ (M12 i)ᵀ) ew_z ez_z) :
    let Vh := matOfInt dV Vh_z
    let V : Matrix (Fin n) (Fin q ⊕ Fin q) ℝ := hStack Vh (-Vh)
    let P : Matrix (Fin q ⊕ Fin q) (Fin nw ⊕ Fin nw) ℝ :=
      hStack (vStack (matOfIntCols dP P_pos) (matOfIntCols dP P_neg))
        (vStack (matOfIntCols dP P_neg) (matOfIntCols dP P_pos))
    let M : Fin k → Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℝ := fun i ↦
      hStack (vStack (matOfIntCols (dM i) (M11 i)) (matOfIntCols (dM i) (M12 i)))
        (vStack (matOfIntCols (dM i) (M12 i)) (matOfIntCols (dM i) (M11 i)))
    IsLoneGainFeasible (fun i ↦ matOfInt dA (A_z i)) (matOfInt dB B_z) (matOfInt dC C_z)
      V ((ew_z : ℝ) / dEw) ((ez_z : ℝ) / dEz) P M := by
  have hadj := isLinftyGainFeasible_of_intSym hchk
  rw [isLoneGainFeasible_iff_isLinftyGainFeasible_adjoint]
  simpa only [matOfInt_transpose, matOfIntCols_transpose, transpose_hStack, transpose_vStack,
    Matrix.transpose_neg] using hadj

/-- Symmetric `hStack Vh (-Vh)` contains `0` in its interior whenever `Vh` has a right inverse
`Q_z / dQ`. -/
theorem zero_mem_interior_vRepSet_of_int {n q : ℕ} [NeZero q]
    (dV dQ : ℤ) (hdV : 0 < dV) (hdQ : 0 < dQ)
    (Vh_z : Matrix (Fin n) (Fin q) ℤ) (Q_z : Matrix (Fin q) (Fin n) ℤ)
    (hVQ : ∀ r c : Fin n,
      sumFinZ q (fun j ↦ Vh_z r j * Q_z j c) = if r = c then dQ else 0) :
    let V : Matrix (Fin n) (Fin q ⊕ Fin q) ℝ :=
      hStack (matOfInt dV Vh_z) (-matOfInt dV Vh_z)
    (0 : Fin n → ℝ) ∈ interior (vRepSet V) := by
  intro V
  have hQ_cast : ∀ r c : Fin n,
      ∑ j : Fin q, (Vh_z r j : ℝ) * (Q_z j c : ℝ) = if r = c then (dQ : ℝ) else 0 := by
    intro r c
    have h := congrArg (Int.cast (R := ℝ)) (hVQ r c)
    rw [sumFinZ_eq_sum] at h
    simpa [apply_ite] using h
  have hdV' : (0 : ℝ) < dV := Int.cast_pos.mpr hdV
  have hdQ' : (0 : ℝ) < dQ := Int.cast_pos.mpr hdQ
  have hpos_q : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hV_mul_basis : ∀ c : Fin n, ∃ p : Fin q ⊕ Fin q → ℝ,
      0 ≤ p ∧ V *ᵥ p = Pi.single c 1 ∧ (1 : Fin q ⊕ Fin q → ℝ) ⬝ᵥ p =
        (dV : ℝ) / dQ * ∑ j : Fin q, |(Q_z j c : ℝ)| := by
    intro c
    let p : Fin q ⊕ Fin q → ℝ := Sum.elim
      (fun j ↦ (dV : ℝ) / dQ * max (Q_z j c : ℝ) 0)
      (fun j ↦ (dV : ℝ) / dQ * max (-(Q_z j c : ℝ)) 0)
    refine ⟨p, fun u ↦ ?_, ?_, ?_⟩
    · cases u <;> exact mul_nonneg (div_nonneg hdV'.le hdQ'.le) (le_max_right _ _)
    · ext r
      rw [show p = Sum.elim (fun j ↦ (dV : ℝ) / dQ * max (Q_z j c : ℝ) 0)
          (fun j ↦ (dV : ℝ) / dQ * max (-(Q_z j c : ℝ)) 0) from rfl,
        show V = hStack (matOfInt dV Vh_z) (-matOfInt dV Vh_z) from rfl,
        hStack_mulVec_sumElim]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.neg_apply, matOfInt_apply]
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ j : Fin q,
          (dV : ℝ)⁻¹ * (Vh_z r j : ℝ) * ((dV : ℝ) / dQ * max (Q_z j c : ℝ) 0) +
            -((dV : ℝ)⁻¹ * (Vh_z r j : ℝ)) * ((dV : ℝ) / dQ * max (-(Q_z j c : ℝ)) 0) =
          (dQ : ℝ)⁻¹ * ((Vh_z r j : ℝ) * (Q_z j c : ℝ)) := by
        intro j
        have hmax : max (Q_z j c : ℝ) 0 - max (-(Q_z j c : ℝ)) 0 = (Q_z j c : ℝ) := by
          rcases le_total (0 : ℝ) (Q_z j c : ℝ) with hj | hj
          · rw [max_eq_left hj, max_eq_right (neg_nonpos.mpr hj), sub_zero]
          · rw [max_eq_right hj, max_eq_left (neg_nonneg.mpr hj), zero_sub, neg_neg]
        calc (dV : ℝ)⁻¹ * (Vh_z r j : ℝ) * ((dV : ℝ) / dQ * max (Q_z j c : ℝ) 0) +
              -((dV : ℝ)⁻¹ * (Vh_z r j : ℝ)) * ((dV : ℝ) / dQ * max (-(Q_z j c : ℝ)) 0)
            = (dQ : ℝ)⁻¹ * ((Vh_z r j : ℝ) *
                (max (Q_z j c : ℝ) 0 - max (-(Q_z j c : ℝ)) 0)) := by
              field_simp [hdV'.ne', hdQ'.ne']; ring
          _ = (dQ : ℝ)⁻¹ * ((Vh_z r j : ℝ) * (Q_z j c : ℝ)) := by rw [hmax]
      simp_rw [hterm, ← Finset.mul_sum, hQ_cast r c]
      by_cases hrc : r = c
      · subst hrc; simp [hdQ'.ne']
      · simp [hrc]
    · simp only [dotProduct, Pi.one_apply, one_mul, Fintype.sum_sum_type, p,
        Sum.elim_inl, Sum.elim_inr]
      have hsplit : ∀ j : Fin q,
          (dV : ℝ) / dQ * max (Q_z j c : ℝ) 0 + (dV : ℝ) / dQ * max (-(Q_z j c : ℝ)) 0 =
            (dV : ℝ) / dQ * |(Q_z j c : ℝ)| := fun j ↦ by
        rcases le_total (0 : ℝ) (Q_z j c : ℝ) with hj | hj
        · rw [max_eq_left hj, max_eq_right (neg_nonpos.mpr hj), abs_of_nonneg hj, mul_zero,
            add_zero]
        · rw [max_eq_right hj, max_eq_left (neg_nonneg.mpr hj), abs_of_nonpos hj, mul_zero,
            zero_add]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hsplit j
  -- Pick uniform zero representation `(1/(2q)) • 1` plus scaled basis differences
  let S : ℝ := ∑ c : Fin n, ((dV : ℝ) / dQ * ∑ j : Fin q, |(Q_z j c : ℝ)|) + 1
  have hS_pos : 0 < S := by positivity
  have hr_pos : 0 < (1 : ℝ) / (2 * q * S) := by positivity
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ?_)
  refine ⟨(1 : ℝ) / (2 * q * S), hr_pos, fun x hx ↦ ?_⟩
  rw [mem_ball_zero_iff] at hx
  have hx_le : ∀ c : Fin n, |x c| ≤ (1 : ℝ) / (2 * q * S) := fun c ↦ by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm x c).trans hx.le
  -- Decompose `x` along positive/negative basis vectors centered at uniform midpoint
  choose pf hpf_nn hpf_mul hpf_dot using hV_mul_basis
  let posPart : Fin n → ℝ := fun c ↦ max (x c) 0
  let negPart : Fin n → ℝ := fun c ↦ max (-x c) 0
  let mid : Fin q ⊕ Fin q → ℝ := fun _ ↦ (1 : ℝ) / (2 * q)
  have hV_mid : V *ᵥ mid = 0 := by
    ext r
    simp only [V, mid, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hStack_apply_inl,
      hStack_apply_inr, Matrix.neg_apply]
    simp [add_neg_cancel]
  have h_abs_split : ∀ c : Fin n, posPart c + negPart c = |x c| ∧ posPart c - negPart c = x c := by
    intro c
    rcases le_total (0 : ℝ) (x c) with hc | hc
    · simp [posPart, negPart, max_eq_left hc, max_eq_right (neg_nonpos.mpr hc), abs_of_nonneg hc]
    · simp [posPart, negPart, max_eq_right hc, max_eq_left (neg_nonneg.mpr hc), abs_of_nonpos hc]
  let rest_mass : ℝ :=
    ∑ c : Fin n, (posPart c * ((1 : Fin q ⊕ Fin q → ℝ) ⬝ᵥ pf c) +
      negPart c * ((1 : Fin q ⊕ Fin q → ℝ) ⬝ᵥ pf c))
  have hrest_le : rest_mass ≤ 1 / (2 * q) := by
    have h1 : rest_mass = ∑ c : Fin n, |x c| * ((dV : ℝ) / dQ * ∑ j : Fin q, |(Q_z j c : ℝ)|) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hpf_dot c, ← add_mul, (h_abs_split c).1]
    rw [h1]
    have h2 : ∑ c : Fin n, |x c| * ((dV : ℝ) / dQ * ∑ j : Fin q, |(Q_z j c : ℝ)|) ≤
        (1 / (2 * q * S)) * ∑ c : Fin n, ((dV : ℝ) / dQ * ∑ j : Fin q, |(Q_z j c : ℝ)|) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right (hx_le c) (by positivity)
    refine h2.trans ?_
    have hsum_le : ∑ c : Fin n, ((dV : ℝ) / dQ * ∑ j : Fin q, |(Q_z j c : ℝ)|) ≤ S := by
      dsimp only [S]; linarith
    have : (1 / (2 * q * S)) * S = 1 / (2 * q) := by field_simp [hpos_q.ne', hS_pos.ne']
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq this
  let flip : Fin q ⊕ Fin q → Fin q ⊕ Fin q := Sum.elim Sum.inr Sum.inl
  have hV_flip : ∀ u : Fin q ⊕ Fin q → ℝ, V *ᵥ (fun j ↦ u (flip j)) = -(V *ᵥ u) := by
    intro u; ext r
    simp only [V, flip, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      hStack_apply_inl, hStack_apply_inr, Matrix.neg_apply, Pi.neg_apply, neg_mul]
    rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]
    ring
  have hdot_flip : ∀ u : Fin q ⊕ Fin q → ℝ,
      (1 : Fin q ⊕ Fin q → ℝ) ⬝ᵥ (fun j ↦ u (flip j)) = (1 : Fin q ⊕ Fin q → ℝ) ⬝ᵥ u := by
    intro u
    simp only [dotProduct, Pi.one_apply, one_mul, Fintype.sum_sum_type, flip, Sum.elim_inl,
      Sum.elim_inr]
    ring
  let pert : Fin q ⊕ Fin q → ℝ := fun j ↦
    ∑ c : Fin n, (posPart c * pf c j + negPart c * pf c (flip j))
  have hpert_nn : ∀ j, 0 ≤ pert j := fun j ↦
    Finset.sum_nonneg fun c _ ↦ add_nonneg
      (mul_nonneg (le_max_right _ _) (hpf_nn c j))
      (mul_nonneg (le_max_right _ _) (hpf_nn c (flip j)))
  have hpert_dot : (1 : Fin q ⊕ Fin q → ℝ) ⬝ᵥ pert = rest_mass := by
    simp only [pert, rest_mass, dotProduct, Pi.one_apply, one_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hf := hdot_flip (pf c)
    simp only [dotProduct, Pi.one_apply, one_mul] at hf
    rw [hf]
  have hV_pert : V *ᵥ pert = x := by
    ext r
    simp only [pert, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ c : Fin n,
        (∑ j : Fin q ⊕ Fin q, V r j * (posPart c * pf c j + negPart c * pf c (flip j))) =
          (posPart c - negPart c) * ((Pi.single c (1 : ℝ) : Fin n → ℝ) r) := fun c ↦ by
      have hsum1 : (∑ j : Fin q ⊕ Fin q, V r j * (posPart c * pf c j)) =
          posPart c * (V *ᵥ pf c) r := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hV_flip_r : (V *ᵥ fun j ↦ pf c (flip j)) r = -((V *ᵥ pf c) r) :=
        congrFun (hV_flip (pf c)) r
      have hsum2 : (∑ j : Fin q ⊕ Fin q, V r j * (negPart c * pf c (flip j))) =
          negPart c * (-((V *ᵥ pf c) r)) := by
        rw [← hV_flip_r]
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [mul_add, Finset.sum_add_distrib, hsum1, hsum2, hpf_mul c]
      ring
    simp_rw [hterm, (h_abs_split _).2]
    simp [Pi.single_apply]
  let p_final : Fin q ⊕ Fin q → ℝ := (1 - rest_mass) • mid + pert
  refine ⟨p_final, ?_, fun j ↦ ?_, ?_⟩
  · simp only [p_final, Matrix.mulVec_add, Matrix.mulVec_smul, hV_mid, smul_zero, zero_add, hV_pert]
  · simp only [p_final, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mid]
    have hr1 : 0 ≤ 1 - rest_mass := by
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos q)
      have : 1 / (2 * q : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith [hrest_le]
    exact add_nonneg (mul_nonneg hr1 (by positivity)) (hpert_nn j)
  · simp only [p_final, dotProduct_add, dotProduct_smul, smul_eq_mul, hpert_dot]
    have hdot_mid : (1 : Fin q ⊕ Fin q → ℝ) ⬝ᵥ mid = 1 := by
      simp only [dotProduct, Pi.one_apply, one_mul, mid, Finset.sum_const, Finset.card_univ,
        Fintype.card_sum, Fintype.card_fin, Nat.cast_add, nsmul_eq_mul]
      field_simp [hpos_q.ne']
      ring
    rw [hdot_mid]; ring

/-- Real vector lifted from an integer vector with positive denominator `d`. -/
def vecOfInt {n : ℕ} (d : ℤ) (v : Fin n → ℤ) : Fin n → ℝ :=
  fun i ↦ (d : ℝ)⁻¹ * (v i : ℝ)

@[simp]
theorem vecOfInt_apply {n : ℕ} (d : ℤ) (v : Fin n → ℤ) (i : Fin n) :
    vecOfInt d v i = (d : ℝ)⁻¹ * (v i : ℝ) := by
  unfold vecOfInt; rfl

/-- Soundness bridge for `checkRatExpModeBool`:
`(matOfInt dA A_z) *ᵥ (vecOfInt dx x_z) + (r_z / dr) • (vecOfInt dx x_z) +
  (matOfInt dB B_z) *ᵥ (vecOfInt du u_z) = 0`. -/
theorem checkRatExpMode_sound {n nw : ℕ} {dA dB dr dx du : ℤ}
    {A_z : Matrix (Fin n) (Fin n) ℤ} {B_z : Matrix (Fin n) (Fin nw) ℤ}
    {r_z : ℤ} {x_z : Fin n → ℤ} {u_z : Fin nw → ℤ}
    (h : checkRatExpModeBool dA dB dr dx du A_z B_z r_z x_z u_z = true) :
    matOfInt dA A_z *ᵥ vecOfInt dx x_z + ((r_z : ℝ) / dr) • vecOfInt dx x_z +
      matOfInt dB B_z *ᵥ vecOfInt du u_z = 0 := by
  unfold checkRatExpModeBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hdA, hdB⟩, hdr⟩, hdx⟩, hdu⟩, hrows⟩
  have hdA' : (0 : ℝ) < dA := Int.cast_pos.mpr hdA
  have hdB' : (0 : ℝ) < dB := Int.cast_pos.mpr hdB
  have hdr' : (0 : ℝ) < dr := Int.cast_pos.mpr hdr
  have hdx' : (0 : ℝ) < dx := Int.cast_pos.mpr hdx
  have hdu' : (0 : ℝ) < du := Int.cast_pos.mpr hdu
  ext i
  have hi := of_decide_eq_true (allFinB_eq_true hrows i)
  have hcast := congrArg (Int.cast (R := ℝ)) hi
  simp only [sumFinZ_eq_sum, Int.cast_add, Int.cast_mul, Int.cast_zero] at hcast
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    matOfInt_apply, vecOfInt_apply]
  have hs1 : (∑ j : Fin n, (dA : ℝ)⁻¹ * (A_z i j : ℝ) * ((dx : ℝ)⁻¹ * (x_z j : ℝ))) =
      (dA : ℝ)⁻¹ * (dx : ℝ)⁻¹ * ∑ j : Fin n, (A_z i j : ℝ) * (x_z j : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hs2 : (∑ j : Fin nw, (dB : ℝ)⁻¹ * (B_z i j : ℝ) * ((du : ℝ)⁻¹ * (u_z j : ℝ))) =
      (dB : ℝ)⁻¹ * (du : ℝ)⁻¹ * ∑ j : Fin nw, (B_z i j : ℝ) * (u_z j : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hs1, hs2]
  field_simp [hdA'.ne', hdB'.ne', hdr'.ne', hdx'.ne', hdu'.ne']
  linarith

/-- Soundness bridge for `checkRatVecLinCombBool`:
`∑ k, ((a k : ℝ) / da) • vecOfInt (dv k) (v k) = vecOfInt dt target`. -/
theorem checkRatVecLinComb_sound {M n : ℕ} {da dt : ℤ} {dv : Fin M → ℤ}
    {a : Fin M → ℤ} {v : Fin M → Fin n → ℤ} {target : Fin n → ℤ}
    (h : checkRatVecLinCombBool da dt dv a v target = true) :
    ∑ k : Fin M, ((a k : ℝ) / da) • vecOfInt (dv k) (v k) = vecOfInt dt target := by
  unfold checkRatVecLinCombBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hda, hdt⟩, hdv⟩, hrows⟩
  have hda' : (0 : ℝ) < da := Int.cast_pos.mpr hda
  have hdt' : (0 : ℝ) < dt := Int.cast_pos.mpr hdt
  have hdv' : ∀ k : Fin M, 0 < dv k := fun k ↦ of_decide_eq_true (allFinB_eq_true hdv k)
  ext i
  have hpos_den : ∀ k : Fin M, 0 < ((fun k ↦ (a k * v k i, da * dv k)) k).2 :=
    fun k ↦ mul_pos hda (hdv' k)
  obtain ⟨hs_pos, hs_eq⟩ := sumRatZ_eq_sum (fun k ↦ (a k * v k i, da * dv k)) hpos_den
  have hi := of_decide_eq_true (allFinB_eq_true hrows i)
  have hcast : (((sumRatZ M (fun k ↦ (a k * v k i, da * dv k))).1 : ℝ) * dt) =
      (target i : ℝ) * (sumRatZ M (fun k ↦ (a k * v k i, da * dv k))).2 := by
    exact_mod_cast hi
  have hs_ne : ((sumRatZ M (fun k ↦ (a k * v k i, da * dv k))).2 : ℝ) ≠ 0 :=
    (Int.cast_pos.mpr hs_pos).ne'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecOfInt_apply]
  have hsum : (∑ k : Fin M, (a k : ℝ) / da * ((dv k : ℝ)⁻¹ * (v k i : ℝ))) =
      ∑ k : Fin M, (((a k * v k i : ℤ) : ℝ) / ((da * dv k : ℤ) : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  rw [hsum, ← hs_eq]
  field_simp [hs_ne, hdt'.ne']
  linarith

end IntCertHelpers

end

end Papers.arxiv_2207_04334
