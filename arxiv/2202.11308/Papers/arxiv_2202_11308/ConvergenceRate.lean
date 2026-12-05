module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Guo Liu, Zibu Liu, "Convergence of
   Oja's online principal component flow", arXiv:2202.11308, https://arxiv.org/abs/2202.11308.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Papers.arxiv_2202_11308.Defs
public import Papers.arxiv_2202_11308.GlobalFlows
public import Papers.arxiv_2202_11308.MinorPerm

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2202_11308.CholeskyFormula

/-!
# Exponential Convergence Rate on the Stable Manifold

Formalization of Section 5.3 (`\eqref{eq:stablecondition}`, `\eqref{eq:rate}`, and Theorem 5.3,
, `\eqref{eq:expconv}`) of Jian-Guo Liu and Zibu Liu, *Convergence of Oja's
online principal component flow* (`arXiv:2202.11308`).

## Main declarations

- `HasLeadingPrincipalMinors`, `HasAllLeadingPrincipalMinors`,
  `minorPerm_eq_refl_iff_hasLeadingPrincipalMinors`,
  `minorPerm_eq_refl_iff_hasAllLeadingPrincipalMinors`: nonvanishing leading principal minor
  conditions `\eqref{eq:stablecondition}` and equivalence with `minorPerm Q₀ hQ₀ = Equiv.refl _`.
- `ojaExpRate`, `ojaExpRate_pos`, `ojaExpRate_last`, `ojaExpRate_antitone`, `ojaExpRate_le_sub`,
  `ojaExpRate_min_le_ojaExpRate`: spectral-gap convergence rates `\nu_k` from `\eqref{eq:rate}`.
- `exists_pos_abs_sq_sub_kroneckerDelta_le_exp_prefix`, `expConv_ojaFlowSol_prefix`: prefix
  exponential convergence rate for entries `(i, j)` with `min i j < m`.
- `exists_pos_abs_sq_sub_kroneckerDelta_le_exp`, `expConv_ojaFlowSol`,
  `expConv_ojaFlowSol_of_minorPerm_eq_refl`, `abs_sq_sub_one_eq_zero_of_fin_one`: full-matrix
  Theorem 5.3 for arbitrary forward solutions, canonical `ojaFlowSol`,
  trivial `minorPerm`, and `n = 1`.

## Source correspondence

- Equation `\eqref{eq:stablecondition}` (Section 5.3, lines 977–980):
  `HasLeadingPrincipalMinors`, `HasAllLeadingPrincipalMinors`,
  `minorPerm_eq_refl_iff_hasLeadingPrincipalMinors`.
- Equation `\eqref{eq:rate}` (Section 5.3, lines 986–991): `ojaExpRate`, `ojaExpRate_pos`,
  `ojaExpRate_last`, `ojaExpRate_antitone`, `ojaExpRate_le_sub`,
  `ojaExpRate_min_le_ojaExpRate`.
- Theorem 5.3 (, `\eqref{eq:expconv}`, Section 5.3, lines 984–1064):
  `exists_pos_abs_sq_sub_kroneckerDelta_le_exp_prefix`, `expConv_ojaFlowSol_prefix`,
  `exists_pos_abs_sq_sub_kroneckerDelta_le_exp`, `expConv_ojaFlowSol`,
  `expConv_ojaFlowSol_of_minorPerm_eq_refl`, `abs_sq_sub_one_eq_zero_of_fin_one`.

## Formalization Notes

None (the informal proof of Theorem 5.3 in Section 5.3 prints column `m` for `k` in `G(t)`,
`∑_{j=1}^k` for `∑_{j=1}^{k-1}`, `+2\nu_{k-1}t` for `-2\nu_{k-1}t`, and `i ∧ j = k + 1` for
`i ∧ j = k`, and omits the boundary case `k = n` where no rows `m > k` exist; the theorem
statement `\eqref{eq:expconv}` is exact and proved here directly).
-/

public section
noncomputable section
open Matrix
open scoped BigOperators
namespace Papers.arxiv_2202_11308

section LeadingPrincipalMinors
variable {n : ℕ}

/-- Leading principal minor condition up to order `m` (`\eqref{eq:stablecondition}`): every
`(k + 1) × (k + 1)` leading principal submatrix `Q₀[0..k; 0..k]` with `k < m` has nonzero
determinant. -/
def HasLeadingPrincipalMinors (Q₀ : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) : Prop :=
  ∀ k : Fin n, k.val < m →
    (Q₀.submatrix (Fin.castLE (Nat.succ_le_of_lt k.is_lt))
      (Fin.castLE (Nat.succ_le_of_lt k.is_lt))).det ≠ 0

theorem hasLeadingPrincipalMinors_def (Q₀ : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    HasLeadingPrincipalMinors Q₀ m =
      ∀ k : Fin n, k.val < m → (Q₀.submatrix (Fin.castLE (Nat.succ_le_of_lt k.is_lt))
        (Fin.castLE (Nat.succ_le_of_lt k.is_lt))).det ≠ 0 := by rfl
theorem hasLeadingPrincipalMinors_iff (Q₀ : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    HasLeadingPrincipalMinors Q₀ m ↔
      ∀ k : Fin n, k.val < m → (Q₀.submatrix (Fin.castLE (Nat.succ_le_of_lt k.is_lt))
        (Fin.castLE (Nat.succ_le_of_lt k.is_lt))).det ≠ 0 := by rfl
@[simp] theorem hasLeadingPrincipalMinors_zero (Q₀ : Matrix (Fin n) (Fin n) ℝ) :
    HasLeadingPrincipalMinors Q₀ 0 := fun _ hk ↦ absurd hk (Nat.not_lt_zero _)
/-- Monotonicity of `HasLeadingPrincipalMinors` in the prefix length `m`. -/
theorem hasLeadingPrincipalMinors_mono {Q₀ : Matrix (Fin n) (Fin n) ℝ} {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) (h : HasLeadingPrincipalMinors Q₀ m₂) :
    HasLeadingPrincipalMinors Q₀ m₁ := fun k hk ↦ h k (lt_of_lt_of_le hk hm)

/-- Full leading principal minor condition (`\eqref{eq:stablecondition}`): all `n` leading
principal submatrices of `Q₀` have nonzero determinant. -/
def HasAllLeadingPrincipalMinors (Q₀ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  HasLeadingPrincipalMinors Q₀ n
theorem hasAllLeadingPrincipalMinors_def (Q₀ : Matrix (Fin n) (Fin n) ℝ) :
    HasAllLeadingPrincipalMinors Q₀ = HasLeadingPrincipalMinors Q₀ n := by rfl
theorem hasAllLeadingPrincipalMinors_iff (Q₀ : Matrix (Fin n) (Fin n) ℝ) :
    HasAllLeadingPrincipalMinors Q₀ ↔ ∀ k : Fin n,
      (Q₀.submatrix (Fin.castLE (Nat.succ_le_of_lt k.is_lt))
        (Fin.castLE (Nat.succ_le_of_lt k.is_lt))).det ≠ 0 :=
  ⟨fun h k ↦ h k k.is_lt, fun h k _ ↦ h k⟩

/-- Equivalence between `minorPerm Q₀ hQ₀ = Equiv.refl (Fin n)` and
`HasLeadingPrincipalMinors Q₀ n` (`\eqref{eq:stablecondition}`). -/
theorem minorPerm_eq_refl_iff_hasLeadingPrincipalMinors
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : IsUnit Q₀.det) :
    minorPerm Q₀ hQ₀ = Equiv.refl (Fin n) ↔ HasLeadingPrincipalMinors Q₀ n :=
  (minorPerm_eq_refl_iff_leadingPrincipalMinor_det_ne_zero Q₀ hQ₀).trans
    ⟨fun h k _ ↦ h k, fun h k ↦ h k k.is_lt⟩

/-- Equivalence between `minorPerm Q₀ hQ₀ = Equiv.refl (Fin n)` and
`HasAllLeadingPrincipalMinors Q₀` (`\eqref{eq:stablecondition}`). -/
theorem minorPerm_eq_refl_iff_hasAllLeadingPrincipalMinors
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : IsUnit Q₀.det) :
    minorPerm Q₀ hQ₀ = Equiv.refl (Fin n) ↔ HasAllLeadingPrincipalMinors Q₀ :=
  minorPerm_eq_refl_iff_hasLeadingPrincipalMinors Q₀ hQ₀
end LeadingPrincipalMinors
section OjaExpRate

/-- Exponential convergence rate `\nu_k` from `\eqref{eq:rate}`:
`min {lmb i - lmb (i + 1) | i ≤ min k (n - 2)}` when `2 ≤ n`, and `0` when `n < 2`. -/
def ojaExpRate {n : ℕ} (lmb : Fin n → ℝ) (k : Fin n) : ℝ :=
  if hn : 2 ≤ n then
    Finset.inf' (Finset.univ.filter fun i : Fin (n - 1) ↦ i.val ≤ min k.val (n - 2))
      ⟨⟨0, Nat.sub_pos_of_lt hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩⟩
      (fun i ↦ lmb ⟨i.val, Nat.lt_of_lt_of_le i.is_lt (Nat.sub_le n 1)⟩ -
        lmb ⟨i.val + 1, Nat.lt_sub_iff_add_lt.mp i.is_lt⟩)
  else 0
theorem ojaExpRate_def {n : ℕ} (lmb : Fin n → ℝ) (k : Fin n) :
    ojaExpRate lmb k = if hn : 2 ≤ n then
        Finset.inf' (Finset.univ.filter fun i : Fin (n - 1) ↦ i.val ≤ min k.val (n - 2))
          ⟨⟨0, Nat.sub_pos_of_lt hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩⟩
          (fun i ↦ lmb ⟨i.val, Nat.lt_of_lt_of_le i.is_lt (Nat.sub_le n 1)⟩ -
            lmb ⟨i.val + 1, Nat.lt_sub_iff_add_lt.mp i.is_lt⟩)
      else 0 := by rfl
theorem ojaExpRate_of_le {n : ℕ} (hn : 2 ≤ n) (lmb : Fin n → ℝ) (k : Fin n) :
    ojaExpRate lmb k =
      Finset.inf' (Finset.univ.filter fun i : Fin (n - 1) ↦ i.val ≤ min k.val (n - 2))
        ⟨⟨0, Nat.sub_pos_of_lt hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩⟩
        (fun i ↦ lmb ⟨i.val, Nat.lt_of_lt_of_le i.is_lt (Nat.sub_le n 1)⟩ -
          lmb ⟨i.val + 1, Nat.lt_sub_iff_add_lt.mp i.is_lt⟩) := by
  simp only [ojaExpRate_def, hn, ↓reduceDIte]
@[simp] theorem ojaExpRate_of_lt {n : ℕ} (hn : n < 2) (lmb : Fin n → ℝ) (k : Fin n) :
    ojaExpRate lmb k = 0 := by simp only [ojaExpRate_def, not_le_of_gt hn, ↓reduceDIte]

/-- Positivity of `\nu_k` when `2 ≤ n` and `lmb` is strictly decreasing. -/
theorem ojaExpRate_pos {n : ℕ} (hn : 2 ≤ n) {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    (k : Fin n) : 0 < ojaExpRate lmb k := by
  rw [ojaExpRate_of_le hn]
  exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ sub_pos.mpr (hlmb (by simp [Fin.lt_def]))

/-- Boundary identity `\nu_{n-1} = \nu_{n-2}` in `\eqref{eq:rate}` for `2 ≤ n`. -/
theorem ojaExpRate_last {n : ℕ} (hn : 2 ≤ n) (lmb : Fin n → ℝ) :
    ojaExpRate lmb ⟨n - 1, by omega⟩ = ojaExpRate lmb ⟨n - 2, by omega⟩ := by
  rw [ojaExpRate_of_le hn, ojaExpRate_of_le hn]
  refine Finset.inf'_congr _ (by ext i; simp [Nat.min_eq_right (by omega : n - 2 ≤ n - 1)])
    (fun _ _ ↦ rfl)

/-- `ojaExpRate lmb` is antitone in `k`: earlier columns converge at least as fast as later
ones (`\nu_k ≤ \nu_j` for `j ≤ k`). -/
theorem ojaExpRate_antitone {n : ℕ} (hn : 2 ≤ n) (lmb : Fin n → ℝ) :
    Antitone (ojaExpRate lmb) := by
  intro j k hjk; rw [ojaExpRate_of_le hn, ojaExpRate_of_le hn]
  refine Finset.inf'_mono _ (fun i hi ↦ ?_) _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans (min_le_min_right _ (Fin.le_def.mp hjk))

/-- Spectral gap lower bound: for `j < k`, `\nu_j ≤ \lambda_j - \lambda_k`. -/
theorem ojaExpRate_le_sub {n : ℕ} (hn : 2 ≤ n) {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    {j k : Fin n} (hjk : j < k) : ojaExpRate lmb j ≤ lmb j - lmb k := by
  rw [ojaExpRate_of_le hn]; let i₀ : Fin (n - 1) := ⟨j.val, by omega⟩
  have hi₀ : i₀ ∈ Finset.univ.filter fun i : Fin (n - 1) ↦ i.val ≤ min j.val (n - 2) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, i₀]; exact le_min le_rfl (by omega)
  have hinf := Finset.inf'_le (fun i : Fin (n - 1) ↦
    lmb ⟨i.val, Nat.lt_of_lt_of_le i.is_lt (Nat.sub_le n 1)⟩ -
      lmb ⟨i.val + 1, Nat.lt_sub_iff_add_lt.mp i.is_lt⟩) hi₀
  have hlam : lmb k ≤ lmb ⟨i₀.val + 1, Nat.lt_sub_iff_add_lt.mp i₀.is_lt⟩ :=
    hlmb.antitone (show j.val + 1 ≤ k.val from hjk)
  have hj_eq : (⟨i₀.val, Nat.lt_of_lt_of_le i₀.is_lt (Nat.sub_le n 1)⟩ : Fin n) = j := Fin.ext rfl
  rw [hj_eq] at hinf; linarith

/-- Monotonicity with `min`: if `k ≤ min i j`, then
`ojaExpRate lmb (min i j) ≤ ojaExpRate lmb k`. -/
theorem ojaExpRate_min_le_ojaExpRate {n : ℕ} (hn : 2 ≤ n) (lmb : Fin n → ℝ)
    {k i j : Fin n} (hk : k ≤ min i j) : ojaExpRate lmb (min i j) ≤ ojaExpRate lmb k :=
  ojaExpRate_antitone hn lmb hk

/-- Dual monotonicity with `min`: if `min i j ≤ k`, then
`ojaExpRate lmb k ≤ ojaExpRate lmb (min i j)`. -/
theorem ojaExpRate_le_ojaExpRate_min {n : ℕ} (hn : 2 ≤ n) (lmb : Fin n → ℝ)
    {k i j : Fin n} (hk : min i j ≤ k) : ojaExpRate lmb k ≤ ojaExpRate lmb (min i j) :=
  ojaExpRate_antitone hn lmb hk
end OjaExpRate
section ConvergenceRateProofs
private lemma sum_sq_col_eq_one {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (j : Fin n) : ∑ i : Fin n, Q i j ^ 2 = 1 := by
  have h := congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ) j) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h; simpa [sq] using h
private lemma sum_sq_row_eq_one {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (i : Fin n) : ∑ j : Fin n, Q i j ^ 2 = 1 := by
  have h := congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ) i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h; simpa [sq] using h
private lemma entry_sq_le_one {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (i j : Fin n) : Q i j ^ 2 ≤ 1 := by
  have hle := Finset.single_le_sum (f := fun r : Fin n ↦ Q r j ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  linarith [sum_sq_col_eq_one hQ j]
private lemma entry_sq_le_one_sub_diag_col {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) {i k : Fin n} (hik : i ≠ k) :
    Q i k ^ 2 ≤ 1 - Q k k ^ 2 := by
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r : Fin n ↦ Q r k ^ 2)
    (Finset.subset_univ {i, k}) fun _ _ _ ↦ sq_nonneg _
  rw [Finset.sum_pair hik, sum_sq_col_eq_one hQ k] at hle; linarith
private lemma entry_sq_le_one_sub_diag_row {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) {k j : Fin n} (hkj : k ≠ j) :
    Q k j ^ 2 ≤ 1 - Q k k ^ 2 := by
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun c : Fin n ↦ Q k c ^ 2)
    (Finset.subset_univ {k, j}) fun _ _ _ ↦ sq_nonneg _
  rw [Finset.sum_pair hkj, sum_sq_row_eq_one hQ k] at hle; linarith
private lemma abs_sq_sub_delta_le_one_sub_diag {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) {i j k : Fin n} (hmin : min i j = k) :
    |Q i j ^ 2 - (if i = j then (1 : ℝ) else 0)| ≤ 1 - Q k k ^ 2 := by
  by_cases hij : i = j
  · subst hij; have hik : i = k := by simpa using hmin
    rw [hik]; simp only [↓reduceIte]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (entry_sq_le_one hQ k k))]
  · simp only [hij, ↓reduceIte, sub_zero, abs_of_nonneg (sq_nonneg (Q i j))]
    rcases le_total i j with hle | hle
    · exact (by simpa [min_eq_left hle] using hmin : i = k) ▸ entry_sq_le_one_sub_diag_row hQ hij
    · exact (by simpa [min_eq_right hle] using hmin : j = k) ▸ entry_sq_le_one_sub_diag_col hQ hij
private lemma exp_smul_diagonal {n : ℕ} (c : ℝ) (lmb : Fin n → ℝ) :
    NormedSpace.exp (c • Matrix.diagonal lmb) = Matrix.diagonal fun i ↦ Real.exp (c * lmb i) := by
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1; ext i; simp [Pi.coe_exp, Real.exp_eq_exp_ℝ]
private lemma sum_col_sq_split {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    ∑ r : Fin n, Q r k ^ 2 =
      (∑ j ∈ Finset.Iio k, Q j k ^ 2) + Q k k ^ 2 + ∑ r ∈ Finset.Ioi k, Q r k ^ 2 := by
  have hdisj : Disjoint (Finset.Iic k) (Finset.Ioi k) := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    not_le_of_gt (Finset.mem_Ioi.mp h₂) (Finset.mem_Iic.mp h₁)
  have hunion : Finset.Iic k ∪ Finset.Ioi k = Finset.univ := by ext x; simp [le_or_gt x k]
  have hIic : Finset.Iic k = insert k (Finset.Iio k) := by ext x; simp [le_iff_lt_or_eq, or_comm]
  rw [← hunion, Finset.sum_union hdisj, hIic, Finset.sum_insert (by simp), add_comm (Q k k ^ 2)]
private lemma exists_uniform_bound_of_forall {α : Type*} (s : Finset α) (P : α → ℝ → Prop)
    (h : ∀ a ∈ s, ∃ C > 0, P a C) (hmono : ∀ a C₁ C₂, C₁ ≤ C₂ → P a C₁ → P a C₂) :
    ∃ C > 0, ∀ a ∈ s, P a C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ ha ↦ absurd ha (Finset.notMem_empty _)⟩
  | insert a s _ ih =>
    obtain ⟨Ca, hCa, hPa⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨Cs, _, hPs⟩ := ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)
    refine ⟨max Ca Cs, lt_of_lt_of_le hCa (le_max_left _ _), fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact hmono b Ca (max Ca Cs) (le_max_left _ _) hPa
    · exact hmono b Cs (max Ca Cs) (le_max_right _ _) (hPs b hbs)
private lemma base_diag_bound {n : ℕ} (hn : 2 ≤ n) {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaFlowField (Matrix.diagonal lmb) (Q t)) t)
    (hQ00 : Q₀ ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0) :
    ∃ C > 0, ∀ t ≥ 0, 1 - Q t ⟨0, by omega⟩ ⟨0, by omega⟩ ^ 2 ≤
      C * Real.exp (-2 * ojaExpRate lmb ⟨0, by omega⟩ * t) := by
  have : NeZero n := ⟨by omega⟩; have hQ00' : Q₀ 0 0 ≠ 0 := hQ00
  let C : ℝ := 1 + ∑ r ∈ Finset.univ.erase (0 : Fin n), (Q₀ r 0 / Q₀ 0 0) ^ 2
  refine ⟨C, by positivity, fun t ht ↦ ?_⟩
  have hmem := mem_orthogonalGroup_of_hasDerivAt_ojaFlowField
    (Matrix.isSymm_diagonal lmb) (h0 ▸ hQ₀) hQ t ht
  have hcol := col_zero_eq_smul_exp_mulVec (Matrix.isSymm_diagonal lmb) hQ₀ h0 hQ ht
  let α : ℝ := 1 / Real.sqrt ((NormedSpace.exp (t • Matrix.diagonal lmb) *ᵥ Q₀.col 0) ⬝ᵥ
    (NormedSpace.exp (t • Matrix.diagonal lmb) *ᵥ Q₀.col 0))
  have hcomp (r : Fin n) : Q t r 0 = α * (Real.exp (t * lmb r) * Q₀ r 0) := by
    have hr := congr_fun hcol r
    simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul, exp_smul_diagonal,
      Matrix.mulVec_diagonal] at hr; simpa [α, exp_smul_diagonal] using hr
  have hr_sq (r : Fin n) : Q t r 0 ^ 2 =
      (Q₀ r 0 / Q₀ 0 0) ^ 2 * Real.exp (2 * (lmb r - lmb 0) * t) * Q t 0 0 ^ 2 := by
    have hr_eq : Q t r 0 = (Q₀ r 0 / Q₀ 0 0) * Real.exp ((lmb r - lmb 0) * t) * Q t 0 0 := by
      rw [hcomp r, hcomp 0, show Real.exp (t * lmb r) = Real.exp ((lmb r - lmb 0) * t) *
        Real.exp (t * lmb 0) by rw [← Real.exp_add]; congr 1; ring]; field_simp [hQ00']
    rw [hr_eq, mul_pow, mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
  have hsum_eq : 1 - Q t 0 0 ^ 2 = ∑ r ∈ Finset.univ.erase (0 : Fin n), Q t r 0 ^ 2 := by
    have h1 := sum_sq_col_eq_one hmem 0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n))] at h1; linarith
  have hsum_le : ∑ r ∈ Finset.univ.erase (0 : Fin n), Q t r 0 ^ 2 ≤
      (∑ r ∈ Finset.univ.erase (0 : Fin n), (Q₀ r 0 / Q₀ 0 0) ^ 2) *
        Real.exp (-2 * ojaExpRate lmb 0 * t) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun r hr ↦ ?_
    have hrate := ojaExpRate_le_sub hn hlmb (Fin.pos_iff_ne_zero.mpr (Finset.mem_erase.mp hr).1)
    have hexp : Real.exp (2 * (lmb r - lmb 0) * t) ≤ Real.exp (-2 * ojaExpRate lmb 0 * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hq00 : Q t 0 0 ^ 2 ≤ 1 := entry_sq_le_one hmem 0 0; rw [hr_sq r]
    calc (Q₀ r 0 / Q₀ 0 0) ^ 2 * Real.exp (2 * (lmb r - lmb 0) * t) * Q t 0 0 ^ 2
        ≤ (Q₀ r 0 / Q₀ 0 0) ^ 2 * Real.exp (-2 * ojaExpRate lmb 0 * t) * 1 := by gcongr
      _ = _ := mul_one _
  calc 1 - Q t 0 0 ^ 2 = _ := hsum_eq
    _ ≤ _ := hsum_le
    _ ≤ C * Real.exp (-2 * ojaExpRate lmb 0 * t) := by dsimp only [C]; gcongr; linarith
private lemma step_diag_bound {n : ℕ} (hn : 2 ≤ n) {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaFlowField (Matrix.diagonal lmb) (Q t)) t) (k : Fin n)
    (hdet : (Q₀.submatrix (Fin.castLE (Nat.succ_le_of_lt k.is_lt))
      (Fin.castLE (Nat.succ_le_of_lt k.is_lt))).det ≠ 0)
    (hIH : ∀ j ∈ Finset.Iio k, ∃ C > 0, ∀ t ≥ 0,
      1 - Q t j j ^ 2 ≤ C * Real.exp (-2 * ojaExpRate lmb j * t)) :
    ∃ C > 0, ∀ t ≥ 0, 1 - Q t k k ^ 2 ≤ C * Real.exp (-2 * ojaExpRate lmb k * t) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_uniform_bound_of_forall (Finset.Iio k)
    (fun j C ↦ ∀ t ≥ 0, 1 - Q t j j ^ 2 ≤ C * Real.exp (-2 * ojaExpRate lmb j * t))
    hIH (fun _ C₁ C₂ hle h t ht ↦ (h t ht).trans (by gcongr))
  let hk₁ : k.val + 1 ≤ n := Nat.succ_le_of_lt k.is_lt
  let S := Q₀.submatrix (Fin.castLE hk₁) (Fin.castLE hk₁)
  have hS : IsUnit S.det := isUnit_iff_ne_zero.mpr hdet
  let coeff (r j : Fin n) : ℝ :=
    if hj : j ≤ k then ((fun l : Fin (k.val + 1) ↦ Q₀ r (Fin.castLE hk₁ l)) ᵥ* S⁻¹)
      ⟨j.val, Nat.lt_succ_of_le hj⟩ else 0
  have hcoeff_eq (r : Fin n) :
      ∀ l ∈ Finset.Iic k, Q₀ r l = ∑ j ∈ Finset.Iic k, coeff r j * Q₀ j l := by
    intro l hl
    have hvec : (fun x : Fin (k.val + 1) ↦ Q₀ r (Fin.castLE hk₁ x)) ᵥ* S⁻¹ ᵥ* S =
        fun x : Fin (k.val + 1) ↦ Q₀ r (Fin.castLE hk₁ x) := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul S hS, Matrix.vecMul_one]
    have hcomp := congr_fun hvec ⟨l.val, Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hl))⟩
    rw [show Fin.castLE hk₁ ⟨l.val, Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hl))⟩ = l
      from Fin.ext rfl] at hcomp
    rw [← hcomp]; symm
    refine Finset.sum_bij
      (fun j hj ↦ ⟨j.val, Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hj))⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
      (fun j' _ ↦ ⟨Fin.castLE hk₁ j', Finset.mem_Iic.mpr (Nat.le_of_lt_succ j'.is_lt),
        Fin.ext rfl⟩) (fun j hj ↦ by simp only [coeff, Finset.mem_Iic.mp hj, ↓reduceDIte]; rfl)
  let A (r : Fin n) := ((k.val : ℝ) + 1) * (coeff r k ^ 2 + ∑ j ∈ Finset.Iio k, coeff r j ^ 2 * C₀)
  let C : ℝ := 1 + (Finset.Iio k).card * C₀ + ∑ r ∈ Finset.Ioi k, A r
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ r ∈ Finset.Ioi k, A r := Finset.sum_nonneg fun r _ ↦ by dsimp [A]; positivity
    dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
  have hmem := mem_orthogonalGroup_of_hasDerivAt_ojaFlowField
    (Matrix.isSymm_diagonal lmb) (h0 ▸ hQ₀) hQ t ht
  have hIio_bound :
      ∀ j ∈ Finset.Iio k, Q t j k ^ 2 ≤ C₀ * Real.exp (-2 * ojaExpRate lmb k * t) := by
    intro j hj; have hjk : j < k := Finset.mem_Iio.mp hj
    have hrate := ojaExpRate_antitone hn lmb hjk.le
    have hexp : Real.exp (-2 * ojaExpRate lmb j * t) ≤ Real.exp (-2 * ojaExpRate lmb k * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc Q t j k ^ 2 ≤ 1 - Q t j j ^ 2 := entry_sq_le_one_sub_diag_row hmem hjk.ne
      _ ≤ C₀ * Real.exp (-2 * ojaExpRate lmb j * t) := hC₀ j hj t ht
      _ ≤ C₀ * Real.exp (-2 * ojaExpRate lmb k * t) := by gcongr
  have hcol_rep :=
    col_exp_neg_smul_mul_eq_sum_ojaFactorG (Matrix.isSymm_diagonal lmb) hQ₀ h0 hQ k ht
  let g (l : Fin n) : ℝ := ojaFactorG (Matrix.diagonal lmb) Q t l k
  have hcomp_exp (m : Fin n) :
      Real.exp (-t * lmb m) * Q t m k = ∑ l ∈ Finset.Iic k, g l * Q₀ m l := by
    have hm := congr_fun hcol_rep m
    simp only [Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hm
    rw [exp_smul_diagonal, Matrix.diagonal_mul] at hm; simpa [g] using hm
  have hIoi_bound :
      ∀ r ∈ Finset.Ioi k, Q t r k ^ 2 ≤ A r * Real.exp (-2 * ojaExpRate lmb k * t) := by
    intro r hr; have hkr : k < r := Finset.mem_Ioi.mp hr
    have hrep_r : Real.exp (-t * lmb r) * Q t r k =
        ∑ j ∈ Finset.Iic k, coeff r j * (Real.exp (-t * lmb j) * Q t j k) := by
      rw [hcomp_exp r]
      calc ∑ l ∈ Finset.Iic k, g l * Q₀ r l
          = ∑ l ∈ Finset.Iic k, ∑ j ∈ Finset.Iic k, coeff r j * (g l * Q₀ j l) :=
            Finset.sum_congr rfl fun l hl ↦ by
              rw [hcoeff_eq r l hl, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, ← hcomp_exp j]
    have hQr : Q t r k =
        ∑ j ∈ Finset.Iic k, coeff r j * Real.exp ((lmb r - lmb j) * t) * Q t j k := by
      have hmul := congrArg (Real.exp (t * lmb r) * ·) hrep_r
      rw [← mul_assoc, ← Real.exp_add, show t * lmb r + -t * lmb r = 0 by ring,
        Real.exp_zero, one_mul, Finset.mul_sum] at hmul
      rw [hmul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show coeff r j * Real.exp ((lmb r - lmb j) * t) * Q t j k =
        coeff r j * (Real.exp (t * lmb r) * Real.exp (-t * lmb j)) * Q t j k by
          rw [← Real.exp_add]; congr 2; ring]; ring
    have hsq_le := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.Iic k) (fun _ ↦ (1 : ℝ))
        fun j ↦ coeff r j * Real.exp ((lmb r - lmb j) * t) * Q t j k
    have hIic : Finset.Iic k = insert k (Finset.Iio k) := by ext x; simp [le_iff_lt_or_eq, or_comm]
    rw [← hQr, hIic, Finset.sum_insert (by simp)] at hsq_le
    have hk_term : (coeff r k * Real.exp ((lmb r - lmb k) * t) * Q t k k) ^ 2 ≤
        coeff r k ^ 2 * Real.exp (-2 * ojaExpRate lmb k * t) := by
      have hrate := ojaExpRate_le_sub hn hlmb hkr
      have hexp : Real.exp (2 * (lmb r - lmb k) * t) ≤ Real.exp (-2 * ojaExpRate lmb k * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hqkk : Q t k k ^ 2 ≤ 1 := entry_sq_le_one hmem k k
      rw [mul_pow, mul_pow, sq (Real.exp _), ← Real.exp_add,
        show (lmb r - lmb k) * t + (lmb r - lmb k) * t = 2 * (lmb r - lmb k) * t by ring]
      calc coeff r k ^ 2 * Real.exp (2 * (lmb r - lmb k) * t) * Q t k k ^ 2
          ≤ coeff r k ^ 2 * Real.exp (-2 * ojaExpRate lmb k * t) * 1 := by gcongr
        _ = _ := mul_one _
    have hj_terms : ∑ j ∈ Finset.Iio k,
          (coeff r j * Real.exp ((lmb r - lmb j) * t) * Q t j k) ^ 2 ≤
        (∑ j ∈ Finset.Iio k, coeff r j ^ 2 * C₀) * Real.exp (-2 * ojaExpRate lmb k * t) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have hlmb_lt : lmb r < lmb j := hlmb (lt_trans (Finset.mem_Iio.mp hj) hkr)
      have hexp_le_one : Real.exp (2 * (lmb r - lmb j) * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hj_b := hIio_bound j hj
      rw [mul_pow, mul_pow, sq (Real.exp _), ← Real.exp_add,
        show (lmb r - lmb j) * t + (lmb r - lmb j) * t = 2 * (lmb r - lmb j) * t by ring]
      calc coeff r j ^ 2 * Real.exp (2 * (lmb r - lmb j) * t) * Q t j k ^ 2
          ≤ coeff r j ^ 2 * 1 * (C₀ * Real.exp (-2 * ojaExpRate lmb k * t)) := by gcongr
        _ = coeff r j ^ 2 * C₀ * Real.exp (-2 * ojaExpRate lmb k * t) := by ring
    refine hsq_le.trans ((mul_le_mul_of_nonneg_left (add_le_add hk_term hj_terms)
      (by positivity)).trans_eq ?_); dsimp only [A]; ring
  have hsplit := sum_col_sq_split (Q t) k; rw [sum_sq_col_eq_one hmem k] at hsplit
  have hsum_Iio : ∑ j ∈ Finset.Iio k, Q t j k ^ 2 ≤
      ((Finset.Iio k).card : ℝ) * C₀ * Real.exp (-2 * ojaExpRate lmb k * t) :=
    (Finset.sum_le_sum hIio_bound).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc])
  have hsum_Ioi : ∑ r ∈ Finset.Ioi k, Q t r k ^ 2 ≤
      (∑ r ∈ Finset.Ioi k, A r) * Real.exp (-2 * ojaExpRate lmb k * t) := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum hIoi_bound
  have hle : 1 - Q t k k ^ 2 ≤ ((Finset.Iio k).card * C₀ + ∑ r ∈ Finset.Ioi k, A r) *
      Real.exp (-2 * ojaExpRate lmb k * t) := by rw [add_mul]; linarith [hsum_Iio, hsum_Ioi]
  exact hle.trans (by dsimp only [C]; gcongr; linarith)

end ConvergenceRateProofs

section MainTheorems

/-- **Prefix exponential convergence rate** (Theorem 5.3 restricted to `min i j < m`, used for
both `p = n` and `p < n`): if `Q₀ ∈ O(n)` satisfies `HasLeadingPrincipalMinors Q₀ m` (`m ≤ n`)
and `Q` solves `\dot Q = ojaFlowField (diag lmb) (Q t)` on `[0, ∞)` with `StrictAnti lmb`, then
every entry `(i, j)` with `min i j < m` converges to `δ_{i, j}` exponentially at rate
`2 * ojaExpRate lmb (min i j)`. -/
theorem exists_pos_abs_sq_sub_kroneckerDelta_le_exp_prefix {n m : ℕ} (hn : 2 ≤ n)
    {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaFlowField (Matrix.diagonal lmb) (Q t)) t)
    (hm : m ≤ n) (hlead : HasLeadingPrincipalMinors Q₀ m) :
    ∃ C > 0, ∀ t ≥ 0, ∀ i j : Fin n, min i.val j.val < m →
      |Q t i j ^ 2 - (if i = j then (1 : ℝ) else 0)| ≤
        C * Real.exp (-2 * ojaExpRate lmb (min i j) * t) := by
  have hdiag : ∀ (k : ℕ) (hk : k < m), ∃ C > 0, ∀ t ≥ 0,
      1 - Q t ⟨k, lt_of_lt_of_le hk hm⟩ ⟨k, lt_of_lt_of_le hk hm⟩ ^ 2 ≤
        C * Real.exp (-2 * ojaExpRate lmb ⟨k, lt_of_lt_of_le hk hm⟩ * t) := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; let kf : Fin n := ⟨k, lt_of_lt_of_le hk hm⟩
      have hdet : (Q₀.submatrix (Fin.castLE (Nat.succ_le_of_lt kf.is_lt))
          (Fin.castLE (Nat.succ_le_of_lt kf.is_lt))).det ≠ 0 := hlead kf hk
      rcases eq_or_ne k 0 with rfl | _
      · have hc1 : Fintype.card (Fin (kf.val + 1)) = 1 := by simp [kf]
        rw [Matrix.det_eq_elem_of_card_eq_one hc1 0, Matrix.submatrix_apply] at hdet
        exact base_diag_bound hn hlmb hQ₀ h0 hQ hdet
      · refine step_diag_bound hn hlmb hQ₀ h0 hQ kf hdet fun j hj ↦ ?_
        have hj' : j.val < k := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
        exact ih j.val hj' (lt_trans hj' hk)
  obtain ⟨C, hC_pos, hC⟩ := exists_uniform_bound_of_forall
    (Finset.univ.filter fun k : Fin n ↦ k.val < m)
    (fun k C ↦ ∀ t ≥ 0, 1 - Q t k k ^ 2 ≤ C * Real.exp (-2 * ojaExpRate lmb k * t))
    (fun k hk ↦ by simpa using hdiag k.val (Finset.mem_filter.mp hk).2)
    (fun _ C₁ C₂ hle h t ht ↦ (h t ht).trans (by gcongr))
  refine ⟨C, hC_pos, fun t ht i j hij ↦ ?_⟩
  have hmem := mem_orthogonalGroup_of_hasDerivAt_ojaFlowField
    (Matrix.isSymm_diagonal lmb) (h0 ▸ hQ₀) hQ t ht
  have hmin_lt : (min i j).val < m := by
    rcases le_total i j with hle | hle
    · rw [min_eq_left hle]; rw [min_eq_left (Fin.le_def.mp hle)] at hij; exact hij
    · rw [min_eq_right hle]; rw [min_eq_right (Fin.le_def.mp hle)] at hij; exact hij
  exact (abs_sq_sub_delta_le_one_sub_diag hmem rfl).trans
    (hC (min i j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin_lt⟩) t ht)

/-- Prefix exponential convergence rate for the canonical global solution `ojaFlowSol`. -/
theorem expConv_ojaFlowSol_prefix {n m : ℕ} (hn : 2 ≤ n)
    {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hm : m ≤ n) (hlead : HasLeadingPrincipalMinors Q₀ m) :
    ∃ C > 0, ∀ t ≥ 0, ∀ i j : Fin n, min i.val j.val < m →
      |(ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ t) i j ^ 2 -
        (if i = j then (1 : ℝ) else 0)| ≤ C * Real.exp (-2 * ojaExpRate lmb (min i j) * t) :=
  exists_pos_abs_sq_sub_kroneckerDelta_le_exp_prefix hn hlmb hQ₀
    (ojaFlowSol_zero (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀)
    (fun t _ ↦ hasDerivAt_ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ t)
    hm hlead

/-- **Theorem 5.3 (, `\eqref{eq:expconv}`)**: for `2 ≤ n`, strictly
decreasing eigenvalues `lmb`, and any forward solution `Q` of `\dot Q = ojaFlowField (diag lmb) Q`
starting at `Q₀ ∈ O(n)` with all leading principal minors nonzero
(`HasAllLeadingPrincipalMinors Q₀`), every entry satisfies
`|q_{i,j}(t)^2 - δ_{i,j}| ≤ C * exp(-2 * \nu_{i \wedge j} * t)` for all `t ≥ 0`. -/
theorem exists_pos_abs_sq_sub_kroneckerDelta_le_exp {n : ℕ} (hn : 2 ≤ n)
    {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaFlowField (Matrix.diagonal lmb) (Q t)) t)
    (hlead : HasAllLeadingPrincipalMinors Q₀) :
    ∃ C > 0, ∀ t ≥ 0, ∀ i j : Fin n,
      |Q t i j ^ 2 - (if i = j then (1 : ℝ) else 0)| ≤
        C * Real.exp (-2 * ojaExpRate lmb (min i j) * t) := by
  obtain ⟨C, hC, h⟩ := exists_pos_abs_sq_sub_kroneckerDelta_le_exp_prefix
    hn hlmb hQ₀ h0 hQ le_rfl hlead
  exact ⟨C, hC, fun t ht i j ↦ h t ht i j (lt_of_le_of_lt (min_le_left _ _) i.is_lt)⟩

/-- **Theorem 5.3 (, `\eqref{eq:expconv}`) for `ojaFlowSol`**: canonical
global solution specialization under `HasAllLeadingPrincipalMinors Q₀`. -/
theorem expConv_ojaFlowSol {n : ℕ} (hn : 2 ≤ n)
    {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hlead : HasAllLeadingPrincipalMinors Q₀) :
    ∃ C > 0, ∀ t ≥ 0, ∀ i j : Fin n,
      |(ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ t) i j ^ 2 -
        (if i = j then (1 : ℝ) else 0)| ≤ C * Real.exp (-2 * ojaExpRate lmb (min i j) * t) :=
  exists_pos_abs_sq_sub_kroneckerDelta_le_exp hn hlmb hQ₀
    (ojaFlowSol_zero (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀)
    (fun t _ ↦ hasDerivAt_ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ t)
    hlead

/-- **Theorem 5.3 (, `\eqref{eq:expconv}`) via `minorPerm`**: when
`minorPerm Q₀ hQ₀_det = Equiv.refl (Fin n)`, the canonical solution `ojaFlowSol` converges
exponentially to diagonal signed equilibrium entries at rate `2 * ojaExpRate lmb (min i j)`. -/
theorem expConv_ojaFlowSol_of_minorPerm_eq_refl {n : ℕ} (hn : 2 ≤ n)
    {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {hQ₀_det : IsUnit Q₀.det} (hperm : minorPerm Q₀ hQ₀_det = Equiv.refl (Fin n)) :
    ∃ C > 0, ∀ t ≥ 0, ∀ i j : Fin n,
      |(ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ t) i j ^ 2 -
        (if i = j then (1 : ℝ) else 0)| ≤ C * Real.exp (-2 * ojaExpRate lmb (min i j) * t) :=
  expConv_ojaFlowSol hn hlmb hQ₀
    ((minorPerm_eq_refl_iff_hasAllLeadingPrincipalMinors Q₀ hQ₀_det).mp hperm)

/-- `n = 1` completeness for Theorem 5.3: every orthogonal solution on `O(1)` satisfies
`|Q(t)_{i,j}^2 - 1| = 0` identically for all `t ≥ 0`. -/
theorem abs_sq_sub_one_eq_zero_of_fin_one {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : A.IsSymm)
    {Q₀ : Matrix (Fin 1) (Fin 1) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin 1) ℝ)
    {Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaFlowField A (Q t)) t)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin 1) : |Q t i j ^ 2 - 1| = 0 := by
  have hmem := mem_orthogonalGroup_of_hasDerivAt_ojaFlowField hA (h0 ▸ hQ₀) hQ t ht
  obtain rfl : i = 0 := Subsingleton.elim i 0; obtain rfl : j = 0 := Subsingleton.elim j 0
  have h1 := sum_sq_col_eq_one hmem 0
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h1
  simp [h1]

end MainTheorems
end Papers.arxiv_2202_11308
end
