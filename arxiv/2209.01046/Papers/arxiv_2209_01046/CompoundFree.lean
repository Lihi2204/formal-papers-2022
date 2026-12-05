module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omri Dalin, Ron Ofir, Eyal Bar Shalom,
   Alexander Ovseevich, Francesco Bullo, Michael Margaliot, "Verifying $k$-Contraction without
   Computing $k$-Compounds", arXiv:2209.01046, https://arxiv.org/abs/2209.01046. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01046.AdditiveDuality
public import Papers.arxiv_2209_01046.CompoundMeasures
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compound-Free Sufficient Condition for $k$-Contraction and Properties of $\tau_{p,k}$

This module formalizes Section 4 of Dalin, Ofir, Bar Shalom, Ovseevich, Bullo, and Margaliot,
*Verifying $k$-Contraction without Computing $k$-Compounds* (`arXiv:2209.01046`), proved under
standard Lean axioms.

## Main results

* `shiftedLogNorm_eq_scaledLpLogNorm_trace_add`: representation
  $\tau_{p,k}(A) = \mu_{q,T}(\mathrm{tr}(A) I_n + (n - k)(-A))$ justifying the name "$k$-shifted
  log norm".
* `scaledLpLogNorm_multCompound_addCompound_eq_trace_add_conj`: scaled compound duality
  $\mu_{p,T^{(k)}}(A^{[k]}) = \mathrm{tr}(A) + \mu_{q,T^{(n-k)}}(-A^{[n-k]})$.
* `thm_k_cont_no_add`, `scaledLpLogNorm_one_addCompound_le_shifted`,
  `scaledLpLogNorm_two_addCompound_le_shifted`, `scaledLpLogNorm_top_addCompound_le_shifted`,
  `scaledLpLogNorm_le_shiftedLogNorm_one`: the compound-free upper bound
  $\mu_{p,T^{(k)}}(A^{[k]}) \le \tau_{p,k}(A)$ for $p \in \{1, 2, \infty\}$ and $k \le n$.
* `isInfinitesimalKContracting_of_shiftedLogNorm_le`,
  `isInfinitesimalKContracting_const_of_shiftedLogNorm_le`: compound-free infinitesimal
  $k$-contraction criteria for time-varying nonlinear and linear systems.
* `shiftedLogNorm_zero`, `abs_shiftedLogNorm_sub_le`, `shiftedLogNorm_add_le`,
  `shiftedLogNorm_smul_of_nonneg`, `shiftedLogNorm_add_smul_one`, `shiftedLogNorm_one_mat`,
  `shiftedLogNorm_neg_one_mat`, `shiftedLogNorm_bounds`, `shiftedLogNorm_convex_combo_le`,
  `convexOn_shiftedLogNorm`, `continuous_shiftedLogNorm`, `prop_shiftedLogNorm_properties`:
  algebraic, Lipschitz, monotonicity, continuity, and convexity properties of $\tau_{p,k}$.
* `shiftedLogNorm_convexHull_le`, `scaledLpLogNorm_addCompound_le_of_convexHull`,
  `isInfinitesimalKContracting_of_convexHull`: vertex verification on matrix polytopes.
-/

public section

namespace Papers.arxiv_2209_01046

open scoped ENNReal Matrix

/-! ### Representation and basic identities for `shiftedLogNorm` -/

/-- Name justification for the `k`-shifted logarithmic norm:
`τ_{p,k}(A) = μ_{q,T}(tr(A) • 1 + (n - k) • (-A))` for invertible `T` and `n ≠ 0`. -/
theorem shiftedLogNorm_eq_scaledLpLogNorm_trace_add {k n : ℕ} [NeZero n]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    let _ : Fact (1 ≤ conjExp p) := ⟨one_le_conjExp Fact.out⟩
    shiftedLogNorm p k T A =
      scaledLpLogNorm (conjExp p) T (A.trace • 1 + ((n - k : ℕ) : ℝ) • (-A)) := by
  intro _
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [shiftedLogNorm_def, scaledLpLogNorm_smul_one_add (conjExp p) hT,
    scaledLpLogNorm_smul_of_nonneg (conjExp p) T (Nat.cast_nonneg _)]

/-- At top order `k = n`, the `n`-shifted logarithmic norm equals the trace. -/
@[simp]
theorem shiftedLogNorm_self (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    (T A : Matrix (Fin n) (Fin n) ℝ) :
    shiftedLogNorm p n T A = A.trace := by
  have : Fact (1 ≤ conjExp p) := ⟨one_le_conjExp Fact.out⟩
  rw [shiftedLogNorm_def, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]

/-- At top order `k = n`, the scaled compound logarithmic norm equals the trace. -/
theorem scaledLpLogNorm_multCompound_addCompound_self (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) (A : Matrix (Fin n) (Fin n) ℝ) :
    scaledLpLogNorm p (multCompound n T) (addCompound n A) = A.trace := by
  have : Nonempty (Fin (n.choose n)) := ⟨⟨0, Nat.choose_pos le_rfl⟩⟩
  rw [addCompound_self, scaledLpLogNorm_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.mul_nonsing_inv _ (isUnit_multCompound n hT), lpLogNorm_smul_one]

/-- Negation invariance of the scaled `ℓ^p` induced operator norm: `‖-A‖_{p,H} = ‖A‖_{p,H}`. -/
@[simp]
theorem scaledLpOpNorm_neg {m : Type*} [Fintype m] [DecidableEq m]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (H A : Matrix m m ℝ) :
    scaledLpOpNorm p H (-A) = scaledLpOpNorm p H A := by
  rw [scaledLpOpNorm_def, scaledLpOpNorm_def, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.toLpCLM_neg, norm_neg]

/-! ### Scaled additive-compound duality and the compound-free upper bound -/

private lemma conjExp_mem_one_two_top {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2 ∨ p = ∞) :
    conjExp p = 1 ∨ conjExp p = 2 ∨ conjExp p = ∞ := by
  rcases hp with rfl | rfl | rfl
  · exact Or.inr (Or.inr conjExp_one)
  · exact Or.inr (Or.inl conjExp_two)
  · exact Or.inl conjExp_top

/-- Scaled logarithmic-norm duality for additive compounds (`k ≤ n`, `p ≥ 1`, `T` invertible):
`μ_{p, T^{(k)}}(A^{[k]}) = tr(A) + μ_{q, T^{(n - k)}}(-A^{[n - k]})` where `q = conjExp p`. -/
theorem scaledLpLogNorm_multCompound_addCompound_eq_trace_add_conj {k n : ℕ} (hk : k ≤ n)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    let _ : Fact (1 ≤ conjExp p) := ⟨one_le_conjExp Fact.out⟩
    scaledLpLogNorm p (multCompound k T) (addCompound k A) =
      A.trace +
        scaledLpLogNorm (conjExp p) (multCompound (n - k) T) (-addCompound (n - k) A) := by
  intro _
  have htr : (T * A * T⁻¹).trace = A.trace := by
    rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul T hT, Matrix.one_mul]
  rw [scaledLpLogNorm_multCompound_addCompound p k hT A,
    lpLogNorm_addCompound_eq_trace_add_conjExp hk p (T * A * T⁻¹), htr,
    addCompound_conj (n - k) hT A, scaledLpLogNorm_def, Matrix.mul_neg, Matrix.neg_mul]

/-- **Compound-free upper bound for scaled additive-compound logarithmic norms**:
for `p ∈ {1, 2, ∞}`, `k ≤ n`, and invertible `T`,
`μ_{p, T^{(k)}}(A^{[k]}) ≤ τ_{p,k}(A) = tr(A) + (n - k) μ_{q,T}(-A)`. -/
theorem thm_k_cont_no_add {k n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p = 1 ∨ p = 2 ∨ p = ∞) (hkn : k ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) (A : Matrix (Fin n) (Fin n) ℝ) :
    scaledLpLogNorm p (multCompound k T) (addCompound k A) ≤ shiftedLogNorm p k T A := by
  rcases eq_or_lt_of_le hkn with rfl | hklt
  · rw [scaledLpLogNorm_multCompound_addCompound_self p hT A, shiftedLogNorm_self]
  · have : Fact (1 ≤ conjExp p) := ⟨one_le_conjExp Fact.out⟩
    have hq : conjExp p = 1 ∨ conjExp p = 2 ∨ conjExp p = ∞ := conjExp_mem_one_two_top hp
    rw [scaledLpLogNorm_multCompound_addCompound_eq_trace_add_conj hkn p hT A,
      ← addCompound_neg (n - k) A, shiftedLogNorm_def]
    have hle := scaledLpLogNorm_addCompound_le_mul hq (by omega : 1 ≤ n - k) (Nat.sub_le n k)
      hT (-A)
    linarith

/-- Compound-free upper bound specialized to `p = 1` (`q = ∞`). -/
theorem scaledLpLogNorm_one_addCompound_le_shifted {k n : ℕ} (hkn : k ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) (A : Matrix (Fin n) (Fin n) ℝ) :
    scaledLpLogNorm 1 (multCompound k T) (addCompound k A) ≤ shiftedLogNorm 1 k T A :=
  thm_k_cont_no_add (Or.inl rfl) hkn hT A

/-- Compound-free upper bound specialized to `p = 2` (`q = 2`). -/
theorem scaledLpLogNorm_two_addCompound_le_shifted {k n : ℕ} (hkn : k ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) (A : Matrix (Fin n) (Fin n) ℝ) :
    scaledLpLogNorm 2 (multCompound k T) (addCompound k A) ≤ shiftedLogNorm 2 k T A :=
  thm_k_cont_no_add (Or.inr (Or.inl rfl)) hkn hT A

/-- Compound-free upper bound specialized to `p = ∞` (`q = 1`). -/
theorem scaledLpLogNorm_top_addCompound_le_shifted {k n : ℕ} (hkn : k ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) (A : Matrix (Fin n) (Fin n) ℝ) :
    scaledLpLogNorm ∞ (multCompound k T) (addCompound k A) ≤ shiftedLogNorm ∞ k T A :=
  thm_k_cont_no_add (Or.inr (Or.inr rfl)) hkn hT A

/-- First-order (`k = 1`) specialization giving the non-standard contraction bound
`μ_{p,T}(A) ≤ tr(A) + (n - 1) μ_{q,T}(-A)` for `p ∈ {1, 2, ∞}` and `1 ≤ n`. -/
theorem scaledLpLogNorm_le_shiftedLogNorm_one {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p = 1 ∨ p = 2 ∨ p = ∞) (hn : 1 ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) (A : Matrix (Fin n) (Fin n) ℝ) :
    scaledLpLogNorm p T A ≤ shiftedLogNorm p 1 T A := by
  rw [← scaledLpLogNorm_one_order p hT A]
  exact thm_k_cont_no_add hp hn hT A

/-- Compound-free sufficient condition for infinitesimal `k`-contraction of a time-varying
nonlinear system with Jacobian `J`: if `τ_{p,k}(J(t, x)) ≤ -η < 0` on `[0, ∞) × Ω`, then `J` is
infinitesimally `k`-contracting with rate `η` with respect to `μ_{p, T^{(k)}}`. -/
theorem isInfinitesimalKContracting_of_shiftedLogNorm_le {k n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p = 1 ∨ p = 2 ∨ p = ∞) (hkn : k ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    {J : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {Ω : Set (Fin n → ℝ)} {η : ℝ}
    (hη : 0 < η) (hτ : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω, shiftedLogNorm p k T (J t x) ≤ -η) :
    IsInfinitesimalKContracting k (scaledLpLogNorm p (multCompound k T)) J Ω η := by
  rw [isInfinitesimalKContracting_iff]
  exact ⟨hη, fun t ht x hx ↦ (thm_k_cont_no_add hp hkn hT (J t x)).trans (hτ t ht x hx)⟩

/-- Compound-free sufficient condition for infinitesimal `k`-contraction of a linear
time-invariant system `ẋ = A x`: if `τ_{p,k}(A) ≤ -η < 0`, then the constant Jacobian `A` is
infinitesimally `k`-contracting with rate `η` on all of `ℝⁿ` with respect to `μ_{p, T^{(k)}}`. -/
theorem isInfinitesimalKContracting_const_of_shiftedLogNorm_le {k n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p = 1 ∨ p = 2 ∨ p = ∞) (hkn : k ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    {A : Matrix (Fin n) (Fin n) ℝ} {η : ℝ} (hη : 0 < η) (hτ : shiftedLogNorm p k T A ≤ -η) :
    IsInfinitesimalKContracting k (scaledLpLogNorm p (multCompound k T)) (fun _ _ ↦ A) Set.univ η :=
  isInfinitesimalKContracting_of_shiftedLogNorm_le hp hkn hT hη fun _ _ _ _ ↦ hτ

/-! ### Properties of the `k`-shifted logarithmic norm `τ_{p,k}` -/

/-- The `k`-shifted logarithmic norm of the zero matrix is `0`. -/
@[simp]
theorem shiftedLogNorm_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ) :
    shiftedLogNorm p k T 0 = 0 := by
  have : Fact (1 ≤ conjExp p) := ⟨one_le_conjExp Fact.out⟩
  simp [shiftedLogNorm_def]

/-- Lipschitz-type bound for `shiftedLogNorm`:
`|τ_{p,k}(A) - τ_{p,k}(B)| ≤ |tr(A - B)| + (n - k) ‖A - B‖_{q,T}`. -/
theorem abs_shiftedLogNorm_sub_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) {n : ℕ}
    (T A B : Matrix (Fin n) (Fin n) ℝ) :
    let _ : Fact (1 ≤ conjExp p) := ⟨one_le_conjExp Fact.out⟩
    |shiftedLogNorm p k T A - shiftedLogNorm p k T B| ≤
      |(A - B).trace| + ((n - k : ℕ) : ℝ) * scaledLpOpNorm (conjExp p) T (A - B) := by
  have : Fact (1 ≤ conjExp p) := ⟨one_le_conjExp Fact.out⟩
  have hdiff : shiftedLogNorm p k T A - shiftedLogNorm p k T B =
      (A - B).trace + ((n - k : ℕ) : ℝ) *
        (scaledLpLogNorm (conjExp p) T (-A) - scaledLpLogNorm (conjExp p) T (-B)) := by
    rw [shiftedLogNorm_def, shiftedLogNorm_def, Matrix.trace_sub]
    ring
  rw [hdiff]
  have hlip : |scaledLpLogNorm (conjExp p) T (-A) - scaledLpLogNorm (conjExp p) T (-B)| ≤
      scaledLpOpNorm (conjExp p) T (A - B) := by
    have h := abs_scaledLpLogNorm_sub_le (conjExp p) T (-A) (-B)
    have hneg : -A - -B = -(A - B) := by abel
    rwa [hneg, scaledLpOpNorm_neg] at h
  calc |(A - B).trace + ((n - k : ℕ) : ℝ) *
          (scaledLpLogNorm (conjExp p) T (-A) - scaledLpLogNorm (conjExp p) T (-B))|
      ≤ |(A - B).trace| + |((n - k : ℕ) : ℝ) *
          (scaledLpLogNorm (conjExp p) T (-A) - scaledLpLogNorm (conjExp p) T (-B))| :=
        abs_add_le _ _
    _ = |(A - B).trace| + ((n - k : ℕ) : ℝ) *
          |scaledLpLogNorm (conjExp p) T (-A) - scaledLpLogNorm (conjExp p) T (-B)| := by
        rw [abs_mul, abs_of_nonneg (a := ((n - k : ℕ) : ℝ)) (Nat.cast_nonneg _)]
    _ ≤ |(A - B).trace| + ((n - k : ℕ) : ℝ) * scaledLpOpNorm (conjExp p) T (A - B) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hlip (Nat.cast_nonneg _)) _

/-- Subadditivity of `shiftedLogNorm`: `τ_{p,k}(A + B) ≤ τ_{p,k}(A) + τ_{p,k}(B)`. -/
theorem shiftedLogNorm_add_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) {n : ℕ}
    (T A B : Matrix (Fin n) (Fin n) ℝ) :
    shiftedLogNorm p k T (A + B) ≤ shiftedLogNorm p k T A + shiftedLogNorm p k T B := by
  have : Fact (1 ≤ conjExp p) := ⟨one_le_conjExp Fact.out⟩
  rw [shiftedLogNorm_def, shiftedLogNorm_def, shiftedLogNorm_def, Matrix.trace_add, neg_add]
  have hadd := scaledLpLogNorm_add_le (conjExp p) T (-A) (-B)
  have hnn : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Positive homogeneity of `shiftedLogNorm`: `τ_{p,k}(c • A) = c * τ_{p,k}(A)` for `0 ≤ c`. -/
theorem shiftedLogNorm_smul_of_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ) {c : ℝ} (hc : 0 ≤ c) (A : Matrix (Fin n) (Fin n) ℝ) :
    shiftedLogNorm p k T (c • A) = c * shiftedLogNorm p k T A := by
  have : Fact (1 ≤ conjExp p) := ⟨one_le_conjExp Fact.out⟩
  rw [shiftedLogNorm_def, shiftedLogNorm_def, Matrix.trace_smul, smul_eq_mul, ← smul_neg,
    scaledLpLogNorm_smul_of_nonneg (conjExp p) T hc (-A)]
  ring

/-- Scalar shift property of `shiftedLogNorm`:
`τ_{p,k}(A + c • 1) = τ_{p,k}(A) + k * c` for `k ≤ n` and invertible `T`. -/
theorem shiftedLogNorm_add_smul_one (p : ℝ≥0∞) [Fact (1 ≤ p)] {k n : ℕ} (hk : k ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    shiftedLogNorm p k T (A + c • 1) = shiftedLogNorm p k T A + (k : ℝ) * c := by
  have : Fact (1 ≤ conjExp p) := ⟨one_le_conjExp Fact.out⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simp
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hneg : -(A + c • (1 : Matrix (Fin n) (Fin n) ℝ)) = (-A) + (-c) • 1 := by
      rw [neg_add, neg_smul]
    have htr : (A + c • (1 : Matrix (Fin n) (Fin n) ℝ)).trace = A.trace + c * (n : ℝ) := by
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    rw [shiftedLogNorm_def, shiftedLogNorm_def, htr, hneg,
      scaledLpLogNorm_add_smul_one (conjExp p) hT (-A) (-c)]
    have hsub : ((n - k : ℕ) : ℝ) * (-c) = -(((n : ℝ) - (k : ℝ)) * c) := by
      rw [Nat.cast_sub hk]
      ring
    calc A.trace + c * (n : ℝ) + ((n - k : ℕ) : ℝ) * (scaledLpLogNorm (conjExp p) T (-A) + -c)
        = A.trace + ((n - k : ℕ) : ℝ) * scaledLpLogNorm (conjExp p) T (-A) +
            (c * (n : ℝ) + ((n - k : ℕ) : ℝ) * (-c)) := by ring
      _ = A.trace + ((n - k : ℕ) : ℝ) * scaledLpLogNorm (conjExp p) T (-A) + (k : ℝ) * c := by
          rw [hsub]
          ring

/-- The `k`-shifted logarithmic norm of the identity matrix is `k` for `k ≤ n` and invertible `T`.
-/
theorem shiftedLogNorm_one_mat (p : ℝ≥0∞) [Fact (1 ≤ p)] {k n : ℕ} (hk : k ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) :
    shiftedLogNorm p k T 1 = (k : ℝ) := by
  have h := shiftedLogNorm_add_smul_one p hk hT 0 1
  simpa using h

/-- The `k`-shifted logarithmic norm of `-1` is `-k` for `k ≤ n` and invertible `T`. -/
theorem shiftedLogNorm_neg_one_mat (p : ℝ≥0∞) [Fact (1 ≤ p)] {k n : ℕ} (hk : k ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) :
    shiftedLogNorm p k T (-1) = -(k : ℝ) := by
  have h := shiftedLogNorm_add_smul_one p hk hT 0 (-1)
  simpa using h

/-- Three-step comparison bounds for `shiftedLogNorm`:
`tr(A) - (n - k) ‖A‖_{q,T} ≤ tr(A) - (n - k) μ_{q,T}(A) ≤ τ_{p,k}(A) ≤ tr(A) + (n - k) ‖A‖_{q,T}`.
-/
theorem shiftedLogNorm_bounds (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) {n : ℕ}
    (T A : Matrix (Fin n) (Fin n) ℝ) :
    let _ : Fact (1 ≤ conjExp p) := ⟨one_le_conjExp Fact.out⟩
    A.trace - ((n - k : ℕ) : ℝ) * scaledLpOpNorm (conjExp p) T A ≤
        A.trace - ((n - k : ℕ) : ℝ) * scaledLpLogNorm (conjExp p) T A ∧
      A.trace - ((n - k : ℕ) : ℝ) * scaledLpLogNorm (conjExp p) T A ≤
        shiftedLogNorm p k T A ∧
      shiftedLogNorm p k T A ≤
        A.trace + ((n - k : ℕ) : ℝ) * scaledLpOpNorm (conjExp p) T A := by
  have : Fact (1 ≤ conjExp p) := ⟨one_le_conjExp Fact.out⟩
  have hnn : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hle_norm : scaledLpLogNorm (conjExp p) T A ≤ scaledLpOpNorm (conjExp p) T A :=
    (le_abs_self _).trans (abs_scaledLpLogNorm_le (conjExp p) T A)
  have hneg_le : -scaledLpLogNorm (conjExp p) T (-A) ≤ scaledLpLogNorm (conjExp p) T A :=
    neg_scaledLpLogNorm_neg_le (conjExp p) T A
  have hneg_norm : scaledLpLogNorm (conjExp p) T (-A) ≤ scaledLpOpNorm (conjExp p) T A := by
    have h := (le_abs_self _).trans (abs_scaledLpLogNorm_le (conjExp p) T (-A))
    rwa [scaledLpOpNorm_neg] at h
  rw [shiftedLogNorm_def]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Convexity inequality for `shiftedLogNorm` on `[0, 1]`:
`τ_{p,k}(r A + (1 - r) B) ≤ r τ_{p,k}(A) + (1 - r) τ_{p,k}(B)`. -/
theorem shiftedLogNorm_convex_combo_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    shiftedLogNorm p k T (r • A + (1 - r) • B) ≤
      r * shiftedLogNorm p k T A + (1 - r) * shiftedLogNorm p k T B := by
  calc shiftedLogNorm p k T (r • A + (1 - r) • B)
      ≤ shiftedLogNorm p k T (r • A) + shiftedLogNorm p k T ((1 - r) • B) :=
        shiftedLogNorm_add_le p k T _ _
    _ = r * shiftedLogNorm p k T A + (1 - r) * shiftedLogNorm p k T B := by
        rw [shiftedLogNorm_smul_of_nonneg p k T hr.1,
          shiftedLogNorm_smul_of_nonneg p k T (sub_nonneg.mpr hr.2)]

/-- `shiftedLogNorm p k T` is convex on the space of `n × n` real matrices. -/
theorem convexOn_shiftedLogNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ) :
    ConvexOn ℝ Set.univ (shiftedLogNorm p k T) := by
  refine ⟨convex_univ, fun A _ B _ a b ha hb _ ↦ ?_⟩
  calc shiftedLogNorm p k T (a • A + b • B)
      ≤ shiftedLogNorm p k T (a • A) + shiftedLogNorm p k T (b • B) :=
        shiftedLogNorm_add_le p k T _ _
    _ = a • shiftedLogNorm p k T A + b • shiftedLogNorm p k T B := by
        rw [shiftedLogNorm_smul_of_nonneg p k T ha, shiftedLogNorm_smul_of_nonneg p k T hb,
          smul_eq_mul, smul_eq_mul]

private lemma continuous_sum_aux {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `shiftedLogNorm p k T` is continuous on the space of `n × n` real matrices. -/
theorem continuous_shiftedLogNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (shiftedLogNorm p k T) := by
  have : Fact (1 ≤ conjExp p) := ⟨one_le_conjExp Fact.out⟩
  have hfun : shiftedLogNorm p k T =
      fun A : Matrix (Fin n) (Fin n) ℝ ↦
        A.trace + ((n - k : ℕ) : ℝ) * Matrix.lpLogNorm (conjExp p) (T * (-A) * T⁻¹) := by
    funext A
    rw [shiftedLogNorm_def, scaledLpLogNorm_def]
  rw [hfun]
  have htr : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.trace) :=
    continuous_sum_aux _ _ fun i _ ↦ (continuous_apply i).comp (continuous_apply i)
  have hconj : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ T * (-A) * T⁻¹) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.neg_apply]
    refine continuous_sum_aux _ _ fun r _ ↦ ?_
    refine Continuous.mul ?_ continuous_const
    refine continuous_sum_aux _ _ fun s _ ↦ ?_
    exact continuous_const.mul
      (continuous_neg.comp ((continuous_apply r).comp (continuous_apply s)))
  exact htr.add (continuous_const.mul ((Matrix.continuous_lpLogNorm (conjExp p)).comp hconj))

/-- Bundled statement of all seven algebraic, Lipschitz, comparison, and convexity properties of
`shiftedLogNorm`, valid for every `p ≥ 1`, `k ≤ n`, and invertible `T`. -/
theorem prop_shiftedLogNorm_properties (p : ℝ≥0∞) [Fact (1 ≤ p)] {k n : ℕ} (hk : k ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    let _ : Fact (1 ≤ conjExp p) := ⟨one_le_conjExp Fact.out⟩
    shiftedLogNorm p k T 0 = 0 ∧
      |shiftedLogNorm p k T A - shiftedLogNorm p k T B| ≤
        |(A - B).trace| + ((n - k : ℕ) : ℝ) * scaledLpOpNorm (conjExp p) T (A - B) ∧
      shiftedLogNorm p k T (A + B) ≤ shiftedLogNorm p k T A + shiftedLogNorm p k T B ∧
      (∀ c : ℝ, 0 ≤ c → shiftedLogNorm p k T (c • A) = c * shiftedLogNorm p k T A) ∧
      ((∀ c : ℝ, shiftedLogNorm p k T (A + c • 1) = shiftedLogNorm p k T A + (k : ℝ) * c) ∧
        shiftedLogNorm p k T 1 = (k : ℝ) ∧ shiftedLogNorm p k T (-1) = -(k : ℝ)) ∧
      (A.trace - ((n - k : ℕ) : ℝ) * scaledLpOpNorm (conjExp p) T A ≤
          A.trace - ((n - k : ℕ) : ℝ) * scaledLpLogNorm (conjExp p) T A ∧
        A.trace - ((n - k : ℕ) : ℝ) * scaledLpLogNorm (conjExp p) T A ≤
          shiftedLogNorm p k T A ∧
        shiftedLogNorm p k T A ≤
          A.trace + ((n - k : ℕ) : ℝ) * scaledLpOpNorm (conjExp p) T A) ∧
      (∀ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 →
        shiftedLogNorm p k T (r • A + (1 - r) • B) ≤
          r * shiftedLogNorm p k T A + (1 - r) * shiftedLogNorm p k T B) :=
  ⟨shiftedLogNorm_zero p k T,
    abs_shiftedLogNorm_sub_le p k T A B,
    shiftedLogNorm_add_le p k T A B,
    fun _ hc ↦ shiftedLogNorm_smul_of_nonneg p k T hc A,
    ⟨fun c ↦ shiftedLogNorm_add_smul_one p hk hT A c,
      shiftedLogNorm_one_mat p hk hT,
      shiftedLogNorm_neg_one_mat p hk hT⟩,
    shiftedLogNorm_bounds p k T A,
    fun _ hr ↦ shiftedLogNorm_convex_combo_le p k T hr A B⟩

/-! ### Polytope-vertex verification for `shiftedLogNorm` and `k`-contraction -/

/-- Vertex verification for `shiftedLogNorm` on a matrix polytope: if `τ_{p,k}(V i) ≤ c` holds at
every vertex `V i`, then `τ_{p,k}(A) ≤ c` holds for every matrix `A` in `convexHull ℝ (range V)`.
-/
theorem shiftedLogNorm_convexHull_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ) {ι : Type*} (V : ι → Matrix (Fin n) (Fin n) ℝ) {c : ℝ}
    (hV : ∀ i : ι, shiftedLogNorm p k T (V i) ≤ c)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ convexHull ℝ (Set.range V)) :
    shiftedLogNorm p k T A ≤ c := by
  have hconv : Convex ℝ {M : Matrix (Fin n) (Fin n) ℝ | shiftedLogNorm p k T M ≤ c} := by
    simpa using (convexOn_shiftedLogNorm p k T).convex_le c
  have hsub : Set.range V ⊆ {M : Matrix (Fin n) (Fin n) ℝ | shiftedLogNorm p k T M ≤ c} := by
    rintro _ ⟨i, rfl⟩
    exact hV i
  exact convexHull_min hsub hconv hA

/-- Compound-free polytope upper bound: if `τ_{p,k}(V i) ≤ c` at every vertex `V i` for
`p ∈ {1, 2, ∞}`, `k ≤ n`, and invertible `T`, then `μ_{p, T^{(k)}}(A^{[k]}) ≤ c` for every
`A ∈ convexHull ℝ (Set.range V)`. -/
theorem scaledLpLogNorm_addCompound_le_of_convexHull {k n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p = 1 ∨ p = 2 ∨ p = ∞) (hkn : k ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    {ι : Type*} (V : ι → Matrix (Fin n) (Fin n) ℝ) {c : ℝ}
    (hV : ∀ i : ι, shiftedLogNorm p k T (V i) ≤ c)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ convexHull ℝ (Set.range V)) :
    scaledLpLogNorm p (multCompound k T) (addCompound k A) ≤ c :=
  (thm_k_cont_no_add hp hkn hT A).trans (shiftedLogNorm_convexHull_le p k T V hV hA)

/-- Compound-free vertex criterion for infinitesimal `k`-contraction of a polytope of dynamical
systems: if `τ_{p,k}(V i) ≤ -η < 0` at every vertex `V i` and the Jacobian `J(t, x)` lies in
`convexHull ℝ (Set.range V)` for all `t ≥ 0` and `x ∈ Ω`, then `J` is infinitesimally
`k`-contracting with rate `η` with respect to `μ_{p, T^{(k)}}`. -/
theorem isInfinitesimalKContracting_of_convexHull {k n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p = 1 ∨ p = 2 ∨ p = ∞) (hkn : k ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    {ι : Type*} (V : ι → Matrix (Fin n) (Fin n) ℝ)
    {J : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {Ω : Set (Fin n → ℝ)} {η : ℝ}
    (hη : 0 < η) (hV : ∀ i : ι, shiftedLogNorm p k T (V i) ≤ -η)
    (hJ : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω, J t x ∈ convexHull ℝ (Set.range V)) :
    IsInfinitesimalKContracting k (scaledLpLogNorm p (multCompound k T)) J Ω η :=
  isInfinitesimalKContracting_of_shiftedLogNorm_le hp hkn hT hη fun t ht x hx ↦
    shiftedLogNorm_convexHull_le p k T V hV (hJ t ht x hx)

end Papers.arxiv_2209_01046
