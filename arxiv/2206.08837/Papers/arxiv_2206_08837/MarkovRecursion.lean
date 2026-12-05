module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Frank,
   "Moment Generating Stirling Numbers and Applications", arXiv:2206.08837,
   https://arxiv.org/abs/2206.08837. Original paper copyright (c) 2022 Ludwig Frank,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2206_08837.Basic
public import Papers.arxiv_2206_08837.MarkovChainPassage
public import Papers.arxiv_2206_08837.MarkovChainMoments
public import Papers.arxiv_2206_08837.MarkovRenewal

/-!
# Iterative Moment Equations and Block Commutability

Iterative moment identities (Lemma 3.4, Eqs. `\label{n3_16}`--`\label{n3_17}`) and $M$- and
$\overline{M}$-commutability for block-partitioned discrete-time Markov chains
(Ludwig Frank, *Moment Generating Stirling Numbers and Applications*, `arXiv:2206.08837`,
Section 3, lines 617--636).

## Main declarations

- `summable_recurrenceLeftProb`, `summable_passageRightProb`: summability of $m$-th moment
  series for all $k \ge 1$ and $m \ge 0$.
- `recurrenceLeftMoment_add_one`, `passageRightMoment_add_one`: Lemma 3.4a--b
  (`\label{n3_16}`--`\label{n3_17}`).
- `IsLeftCommutable`, `IsRightCommutable`, `IsLeftCommutable.commute_oneSubInv`,
  `IsRightCommutable.commute_oneSubInv`.

## Source correspondence

Source file: `main.tex`, Section 3 (lines 617--636):

- Lemma 3.4 (`\label{n3_16}`--`\label{n3_17}`, lines 619--629): `recurrenceLeftMoment_add_one`,
  `passageRightMoment_add_one`.
- $M$- and $\overline{M}$-commutability (lines 631--636): `IsLeftCommutable`,
  `IsRightCommutable`, `IsLeftCommutable.of_subsingleton`, `IsLeftCommutable.of_eq_smul_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_08837

open scoped Finset Matrix.Norms.Operator
open ProbabilityTheory Matrix

/-! ### Iterative moment identities (Lemma 3.4) -/

section IterativeMoments

variable {M M' : Type*} [Fintype M] [Fintype M'] [DecidableEq M] [DecidableEq M']

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedSpace Matrix.linftyOpIsBoundedSMul

/-- Summability of the Cauchy convolution of two nonnegative summable real sequences. -/
private lemma summable_cauchy_real {a b : ℕ → ℝ}
    (ha0 : ∀ n, 0 ≤ a n) (hb0 : ∀ n, 0 ≤ b n)
    (ha : Summable a) (hb : Summable b) :
    Summable (fun n ↦ ∑ s ∈ Finset.range (n + 1), a s * b (n - s)) := by
  refine summable_of_sum_range_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (ha0 _) (hb0 _))
    (c := (∑' n, a n) * (∑' n, b n)) fun N ↦ ?_
  calc ∑ n ∈ Finset.range N, ∑ s ∈ Finset.range (n + 1), a s * b (n - s)
      = ∑ p ∈ (Finset.range N).sigma (fun n ↦ Finset.range (n + 1)),
          a p.2 * b (p.1 - p.2) :=
        (Finset.sum_sigma (Finset.range N) (fun n ↦ Finset.range (n + 1))
          (fun p ↦ a p.2 * b (p.1 - p.2))).symm
    _ ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range N, a p.1 * b p.2 := by
        refine Finset.sum_le_sum_of_injOn (fun p : Σ _ : ℕ, ℕ ↦ (p.2, p.1 - p.2)) ?_ ?_
          (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ mul_nonneg (ha0 _) (hb0 _))
        · rintro ⟨n₁, s₁⟩ hp₁ ⟨n₂, s₂⟩ hp₂ heq
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
          obtain ⟨hs, hns⟩ := Prod.mk.inj heq
          simp only at hs hns
          have hn : n₁ = n₂ := by omega
          subst hn; subst hs; rfl
        · intro p hp
          rw [Finset.mem_image] at hp
          rcases hp with ⟨⟨n, s⟩, hm, rfl⟩
          simp only [Finset.mem_sigma, Finset.mem_range] at hm
          simp only [Finset.mem_product, Finset.mem_range]
          omega
    _ = (∑ s ∈ Finset.range N, a s) * (∑ t ∈ Finset.range N, b t) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simpa using (Finset.mul_sum (Finset.range N) (fun t ↦ b t) (a s)).symm
    _ ≤ (∑' n, a n) * (∑' n, b n) :=
        mul_le_mul (ha.sum_le_tsum _ (fun _ _ ↦ ha0 _))
          (hb.sum_le_tsum _ (fun _ _ ↦ hb0 _))
          (Finset.sum_nonneg fun _ _ ↦ hb0 _)
          (tsum_nonneg ha0)

/-- Summability of the Cauchy convolution of two norm-summable matrix series. -/
lemma summable_cauchy_matrix_mul {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {f : ℕ → Matrix α β ℝ} {g : ℕ → Matrix β γ ℝ}
    (hf : Summable (fun n ↦ ‖f n‖)) (hg : Summable (fun n ↦ ‖g n‖)) :
    Summable (fun n ↦ ‖∑ s ∈ Finset.range (n + 1), f s * g (n - s)‖) := by
  have hdom := summable_cauchy_real (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hf hg
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun s _ ↦ Matrix.linfty_opNorm_mul _ _)

/-- Entrywise Cauchy product for norm-summable matrix series. -/
private lemma tsum_cauchy_matrix_mul {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {f : ℕ → Matrix α β ℝ} {g : ℕ → Matrix β γ ℝ}
    (hf : Summable (fun n : ℕ ↦ ‖f n‖)) (hg : Summable (fun n : ℕ ↦ ‖g n‖)) :
    (∑' n : ℕ, ∑ s ∈ Finset.range (n + 1), f s * g (n - s)) =
      (∑' n : ℕ, f n) * (∑' n : ℕ, g n) := by
  have hf_entry (i : α) (r : β) : Summable (fun n : ℕ ↦ |f n i r|) :=
    hf.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ by
      have hle := Matrix.norm_apply_le_linfty_opNorm (f n) i r
      rwa [Real.norm_eq_abs] at hle
  have hg_entry (r : β) (l : γ) : Summable (fun n : ℕ ↦ |g n r l|) :=
    hg.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ by
      have hle := Matrix.norm_apply_le_linfty_opNorm (g n) r l
      rwa [Real.norm_eq_abs] at hle
  have hprod_abs (i : α) (r : β) (l : γ) :
      Summable (fun x : ℕ × ℕ ↦ |f x.1 i r * g x.2 r l|) := by
    have hmul := Summable.mul_of_nonneg (hf_entry i r) (hg_entry r l)
      (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
    simpa only [abs_mul] using hmul
  have hprod_sum (i : α) (r : β) (l : γ) :
      Summable (fun x : ℕ × ℕ ↦ f x.1 i r * g x.2 r l) :=
    (hprod_abs i r l).of_abs
  have hconv : Summable (fun n : ℕ ↦ ∑ s ∈ Finset.range (n + 1), f s * g (n - s)) :=
    (summable_cauchy_matrix_mul hf hg).of_norm
  ext i l
  rw [matrix_tsum_apply hconv i l]
  have h1 (n : ℕ) : (∑ s ∈ Finset.range (n + 1), f s * g (n - s)) i l =
      ∑ r : β, ∑ s ∈ Finset.range (n + 1), f s i r * g (n - s) r l := by
    simp only [Matrix.sum_apply, Matrix.mul_apply]
    exact Finset.sum_comm
  simp_rw [h1]
  have hterm (r : β) :
      Summable (fun n : ℕ ↦ ∑ s ∈ Finset.range (n + 1), f s i r * g (n - s) r l) := by
    have hanti_abs :
        Summable (fun n : ℕ ↦ ∑ s ∈ Finset.range (n + 1), |f s i r * g (n - s) r l|) := by
      simpa only [abs_mul] using
        summable_cauchy_real (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
          (hf_entry i r) (hg_entry r l)
    exact (hanti_abs.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun _ ↦ Finset.abs_sum_le_sum_abs _ _)).of_abs
  rw [Summable.tsum_finsetSum fun r _ ↦ hterm r]
  simp only [Matrix.mul_apply]
  simp_rw [matrix_tsum_apply hf.of_norm i, matrix_tsum_apply hg.of_norm _ l]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hanti := (Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal
    (hf_entry i r).of_abs (hg_entry r l).of_abs (hprod_sum i r l)).symm
  simpa [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using hanti

omit [DecidableEq M] in
/-- Summability of `(n : ℝ) ^ m • recurrenceLeftProb P hP k n` for all `k ≥ 1` and `m ≥ 0`. -/
theorem summable_recurrenceLeftProb (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hPM' : Summable (fun n : ℕ ↦ ‖P_M' ^ n‖)) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    Summable (fun n : ℕ ↦
      (n : ℝ) ^ m • recurrenceLeftProb (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP k n) := by
  let P := blockTransitionMatrix P_M P_MM' P_M'M P_M'
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction r generalizing m with
  | zero => exact summable_recurrenceLeftProb_one hP hPM' m
  | succ r ih =>
    have heq : (fun n : ℕ ↦ (n : ℝ) ^ m • recurrenceLeftProb P hP (r + 2) n) =
        fun n : ℕ ↦ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) •
          ∑ s ∈ Finset.range (n + 1),
            ((s : ℝ) ^ j • recurrenceLeftProb P hP (r + 1) s) *
              (((n - s : ℕ) : ℝ) ^ (m - j) • recurrenceLeftProb P hP 1 (n - s)) := by
      funext n
      rw [recurrenceLeftProb_add_one P hP (by omega : 1 ≤ r + 1) n, Finset.smul_sum]
      have hinner : ∀ s ∈ Finset.range (n + 1),
          (n : ℝ) ^ m • (recurrenceLeftProb P hP (r + 1) s * recurrenceLeftProb P hP 1 (n - s)) =
            ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) •
              (((s : ℝ) ^ j • recurrenceLeftProb P hP (r + 1) s) *
                (((n - s : ℕ) : ℝ) ^ (m - j) • recurrenceLeftProb P hP 1 (n - s))) := by
        intro s hs
        have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hpow : (n : ℝ) ^ m = ∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * (s : ℝ) ^ j * ((n - s : ℕ) : ℝ) ^ (m - j) := by
          have hns : (n : ℝ) = (s : ℝ) + ((n - s : ℕ) : ℝ) := by
            exact_mod_cast (Nat.add_sub_of_le hsn).symm
          rw [hns, add_pow]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hpow, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc (m.choose j : ℝ), mul_smul, mul_smul, smul_mul_assoc, mul_smul_comm]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.smul_sum).symm
    rw [heq]
    refine summable_sum fun j _ ↦ (summable_cauchy_matrix_mul
      ((ih j (by omega)).norm)
      ((summable_recurrenceLeftProb_one hP hPM' (m - j)).norm)).of_norm.const_smul _

omit [DecidableEq M'] in
/-- Summability of `(n : ℝ) ^ m • passageRightProb P hP k n` for all `k ≥ 1` and `m ≥ 0`. -/
theorem summable_passageRightProb (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hPM : Summable (fun n : ℕ ↦ ‖P_M ^ n‖)) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    Summable (fun n : ℕ ↦
      (n : ℝ) ^ m • passageRightProb (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP k n) := by
  let P := blockTransitionMatrix P_M P_MM' P_M'M P_M'
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases r with
  | zero => exact summable_passageRightProb_one hP hPM m
  | succ r =>
    have hswap : P.submatrix Sum.swap Sum.swap = blockTransitionMatrix P_M' P_M'M P_MM' P_M :=
      Matrix.fromBlocks_submatrix_sum_swap_sum_swap P_M P_MM' P_M'M P_M'
    have hswap_stoch : IsStochasticMatrix (P.submatrix Sum.swap Sum.swap) :=
      ⟨fun x y ↦ hP.nonneg _ _, fun x ↦ by
        simpa [Matrix.submatrix_apply, Fintype.sum_sum_type, add_comm] using
          hP.row_sum (Sum.swap x)⟩
    have hrec_right (j : ℕ) :
        Summable (fun n : ℕ ↦ (n : ℝ) ^ j • recurrenceRightProb P hP (r + 1) n) := by
      have hgen : ∀ (Q : Matrix (M' ⊕ M) (M' ⊕ M) ℝ) (hQ : IsStochasticMatrix Q),
          Q = blockTransitionMatrix P_M' P_M'M P_MM' P_M →
            Summable (fun n : ℕ ↦ (n : ℝ) ^ j • recurrenceLeftProb Q hQ (r + 1) n) := by
        rintro _ hQ rfl
        exact summable_recurrenceLeftProb P_M' P_M'M P_MM' P_M hQ hPM (by omega : 1 ≤ r + 1) j
      exact hgen (P.submatrix Sum.swap Sum.swap) hswap_stoch hswap
    have heq : (fun n : ℕ ↦ (n : ℝ) ^ m • passageRightProb P hP (r + 2) n) =
        fun n : ℕ ↦ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) •
          ∑ s ∈ Finset.range (n + 1),
            ((s : ℝ) ^ (m - j) • passageRightProb P hP 1 s) *
              (((n - s : ℕ) : ℝ) ^ j • recurrenceRightProb P hP (r + 1) (n - s)) := by
      funext n
      rw [passageRightProb_add_one P hP (by omega : 1 ≤ r + 1) n, Finset.smul_sum]
      have hinner : ∀ s ∈ Finset.range (n + 1),
          (n : ℝ) ^ m • (passageRightProb P hP 1 s * recurrenceRightProb P hP (r + 1) (n - s)) =
            ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) •
              (((s : ℝ) ^ (m - j) • passageRightProb P hP 1 s) *
                (((n - s : ℕ) : ℝ) ^ j • recurrenceRightProb P hP (r + 1) (n - s))) := by
        intro s hs
        have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hpow : (n : ℝ) ^ m = ∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ) * (s : ℝ) ^ (m - j) * ((n - s : ℕ) : ℝ) ^ j := by
          have hns : (n : ℝ) = ((n - s : ℕ) : ℝ) + (s : ℝ) := by
            exact_mod_cast (Nat.sub_add_cancel hsn).symm
          rw [hns, add_pow]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hpow, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc (m.choose j : ℝ), mul_smul, mul_smul]
        congr 1
        rw [← Matrix.mul_smul, ← Matrix.smul_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.smul_sum).symm
    rw [heq]
    refine summable_sum fun j _ ↦ (summable_cauchy_matrix_mul
      ((summable_passageRightProb_one hP hPM (m - j)).norm)
      ((hrec_right j).norm)).of_norm.const_smul _

omit [DecidableEq M] in
/-- Lemma 3.4a: for $m \ge 0$ and $k \ge 1$,
$M_m(\mathcal{R}_{k+1}) = \sum_{j=0}^{m} \binom{m}{j} M_j(\mathcal{R}_k) \cdot
M_{m-j}(\mathcal{R}_1)$. -/
theorem recurrenceLeftMoment_add_one (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hPM' : Summable (fun n : ℕ ↦ ‖P_M' ^ n‖)) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    recurrenceLeftMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP (k + 1) m =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) •
        (recurrenceLeftMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP k j *
          recurrenceLeftMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP 1 (m - j)) := by
  let P := blockTransitionMatrix P_M P_MM' P_M'M P_M'
  have heq : (fun n : ℕ ↦ (n : ℝ) ^ m • recurrenceLeftProb P hP (k + 1) n) =
      fun n : ℕ ↦ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) •
        ∑ s ∈ Finset.range (n + 1),
          ((s : ℝ) ^ j • recurrenceLeftProb P hP k s) *
            (((n - s : ℕ) : ℝ) ^ (m - j) • recurrenceLeftProb P hP 1 (n - s)) := by
    funext n
    rw [recurrenceLeftProb_add_one P hP hk n, Finset.smul_sum]
    have hinner : ∀ s ∈ Finset.range (n + 1),
        (n : ℝ) ^ m • (recurrenceLeftProb P hP k s * recurrenceLeftProb P hP 1 (n - s)) =
          ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) •
            (((s : ℝ) ^ j • recurrenceLeftProb P hP k s) *
              (((n - s : ℕ) : ℝ) ^ (m - j) • recurrenceLeftProb P hP 1 (n - s))) := by
      intro s hs
      have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hpow : (n : ℝ) ^ m = ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℝ) * (s : ℝ) ^ j * ((n - s : ℕ) : ℝ) ^ (m - j) := by
        have hns : (n : ℝ) = (s : ℝ) + ((n - s : ℕ) : ℝ) := by
          exact_mod_cast (Nat.add_sub_of_le hsn).symm
        rw [hns, add_pow]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hpow, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc (m.choose j : ℝ), mul_smul, mul_smul, smul_mul_assoc, mul_smul_comm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.smul_sum).symm
  change ∑' n : ℕ, (n : ℝ) ^ m • recurrenceLeftProb P hP (k + 1) n = _
  rw [heq, Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hf : Summable (fun n : ℕ ↦ (n : ℝ) ^ j • recurrenceLeftProb P hP k n) :=
      summable_recurrenceLeftProb P_M P_MM' P_M'M P_M' hP hPM' hk j
    have hg : Summable (fun n : ℕ ↦ (n : ℝ) ^ (m - j) • recurrenceLeftProb P hP 1 n) :=
      summable_recurrenceLeftProb_one hP hPM' (m - j)
    have hconv : Summable (fun n : ℕ ↦
        ∑ s ∈ Finset.range (n + 1),
          ((s : ℝ) ^ j • recurrenceLeftProb P hP k s) *
            (((n - s : ℕ) : ℝ) ^ (m - j) • recurrenceLeftProb P hP 1 (n - s))) :=
      (summable_cauchy_matrix_mul hf.norm hg.norm).of_norm
    rw [Summable.tsum_const_smul (m.choose j : ℝ) hconv, tsum_cauchy_matrix_mul hf.norm hg.norm]
    rfl
  · intro j _
    exact (summable_cauchy_matrix_mul
      ((summable_recurrenceLeftProb P_M P_MM' P_M'M P_M' hP hPM' hk j).norm)
      ((summable_recurrenceLeftProb_one hP hPM' (m - j)).norm)).of_norm.const_smul _

omit [DecidableEq M'] in
/-- Lemma 3.4b: for $m \ge 0$ and $k \ge 1$,
$M_m(\mathcal{N}_{k+1}) = \sum_{j=0}^{m} \binom{m}{j} M_{m-j}(\mathcal{N}_1) \cdot
M_j(\overline{\mathcal{R}}_k)$. -/
theorem passageRightMoment_add_one (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hPM : Summable (fun n : ℕ ↦ ‖P_M ^ n‖)) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    passageRightMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP (k + 1) m =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) •
        (passageRightMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP 1 (m - j) *
          recurrenceRightMoment (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP k j) := by
  let P := blockTransitionMatrix P_M P_MM' P_M'M P_M'
  have hswap : P.submatrix Sum.swap Sum.swap = blockTransitionMatrix P_M' P_M'M P_MM' P_M :=
    Matrix.fromBlocks_submatrix_sum_swap_sum_swap P_M P_MM' P_M'M P_M'
  have hswap_stoch : IsStochasticMatrix (P.submatrix Sum.swap Sum.swap) :=
    ⟨fun x y ↦ hP.nonneg _ _, fun x ↦ by
      simpa [Matrix.submatrix_apply, Fintype.sum_sum_type, add_comm] using hP.row_sum (Sum.swap x)⟩
  have hrec_right (j : ℕ) : Summable (fun n : ℕ ↦ (n : ℝ) ^ j • recurrenceRightProb P hP k n) := by
    have hgen : ∀ (Q : Matrix (M' ⊕ M) (M' ⊕ M) ℝ) (hQ : IsStochasticMatrix Q),
        Q = blockTransitionMatrix P_M' P_M'M P_MM' P_M →
          Summable (fun n : ℕ ↦ (n : ℝ) ^ j • recurrenceLeftProb Q hQ k n) := by
      rintro _ hQ rfl; exact summable_recurrenceLeftProb P_M' P_M'M P_MM' P_M hQ hPM hk j
    exact hgen (P.submatrix Sum.swap Sum.swap) hswap_stoch hswap
  have heq : (fun n : ℕ ↦ (n : ℝ) ^ m • passageRightProb P hP (k + 1) n) =
      fun n : ℕ ↦ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) •
        ∑ s ∈ Finset.range (n + 1),
          ((s : ℝ) ^ (m - j) • passageRightProb P hP 1 s) *
            (((n - s : ℕ) : ℝ) ^ j • recurrenceRightProb P hP k (n - s)) := by
    funext n
    rw [passageRightProb_add_one P hP hk n, Finset.smul_sum]
    have hinner : ∀ s ∈ Finset.range (n + 1),
        (n : ℝ) ^ m • (passageRightProb P hP 1 s * recurrenceRightProb P hP k (n - s)) =
          ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) •
            (((s : ℝ) ^ (m - j) • passageRightProb P hP 1 s) *
              (((n - s : ℕ) : ℝ) ^ j • recurrenceRightProb P hP k (n - s))) := by
      intro s hs
      have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hpow : (n : ℝ) ^ m = ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℝ) * (s : ℝ) ^ (m - j) * ((n - s : ℕ) : ℝ) ^ j := by
        have hns : (n : ℝ) = ((n - s : ℕ) : ℝ) + (s : ℝ) := by
          exact_mod_cast (Nat.sub_add_cancel hsn).symm
        rw [hns, add_pow]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hpow, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc (m.choose j : ℝ), mul_smul, mul_smul]
      congr 1
      rw [← Matrix.mul_smul, ← Matrix.smul_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.smul_sum).symm
  change ∑' n : ℕ, (n : ℝ) ^ m • passageRightProb P hP (k + 1) n = _
  rw [heq, Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hf : Summable (fun n : ℕ ↦ (n : ℝ) ^ (m - j) • passageRightProb P hP 1 n) :=
      summable_passageRightProb_one hP hPM (m - j)
    have hg : Summable (fun n : ℕ ↦ (n : ℝ) ^ j • recurrenceRightProb P hP k n) := hrec_right j
    have hconv : Summable (fun n : ℕ ↦
        ∑ s ∈ Finset.range (n + 1),
          ((s : ℝ) ^ (m - j) • passageRightProb P hP 1 s) *
            (((n - s : ℕ) : ℝ) ^ j • recurrenceRightProb P hP k (n - s))) :=
      (summable_cauchy_matrix_mul hf.norm hg.norm).of_norm
    rw [Summable.tsum_const_smul (m.choose j : ℝ) hconv, tsum_cauchy_matrix_mul hf.norm hg.norm]
    rfl
  · intro j _
    exact (summable_cauchy_matrix_mul
      ((summable_passageRightProb_one hP hPM (m - j)).norm)
      ((hrec_right j).norm)).of_norm.const_smul _

end IterativeMoments

/-! ### $M$- and $\overline{M}$-commutability (Section 3, lines 631--636) -/

section Commutability

variable {M M' : Type*} [Fintype M] [Fintype M'] [DecidableEq M] [DecidableEq M']

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedSpace Matrix.linftyOpIsBoundedSMul

/-- A block-partitioned stochastic matrix is *$M$-commutable* (`arXiv:2206.08837`, line 631) if
$\mathbf{P}_{M\overline{M}} \cdot \mathbf{P}_{\overline{M}}^s \cdot \mathbf{P}_{\overline{M}M}
\cdot \mathbf{P}_M^r = \mathbf{P}_M^r \cdot \mathbf{P}_{M\overline{M}} \cdot
\mathbf{P}_{\overline{M}}^s \cdot \mathbf{P}_{\overline{M}M}$ for all $r, s \ge 0$. -/
def IsLeftCommutable (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ) : Prop :=
  ∀ r s : ℕ, P_MM' * P_M' ^ s * P_M'M * P_M ^ r = P_M ^ r * P_MM' * P_M' ^ s * P_M'M

/-- A block-partitioned stochastic matrix is *$\overline{M}$-commutable* (`arXiv:2206.08837`,
line 633) if the swapped block matrix is $M'$-commutable, i.e.,
$\mathbf{P}_{\overline{M}M} \cdot \mathbf{P}_M^s \cdot \mathbf{P}_{M\overline{M}} \cdot
\mathbf{P}_{\overline{M}}^r = \mathbf{P}_{\overline{M}}^r \cdot \mathbf{P}_{\overline{M}M}
\cdot \mathbf{P}_M^s \cdot \mathbf{P}_{M\overline{M}}$ for all $r, s \ge 0$. -/
def IsRightCommutable (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ) : Prop :=
  IsLeftCommutable P_M' P_M'M P_MM' P_M

lemma IsLeftCommutable.of_subsingleton [Subsingleton M] (P_M : Matrix M M ℝ)
    (P_MM' : Matrix M M' ℝ) (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ) :
    IsLeftCommutable P_M P_MM' P_M'M P_M' := by
  intro r s
  by_cases hM : Nonempty M
  · obtain ⟨m₀⟩ := hM
    have h1 : P_M ^ r = (P_M ^ r) m₀ m₀ • 1 := by
      ext i j; simp [Subsingleton.elim i m₀, Subsingleton.elim j m₀]
    calc P_MM' * P_M' ^ s * P_M'M * P_M ^ r
        = P_MM' * P_M' ^ s * P_M'M * ((P_M ^ r) m₀ m₀ • (1 : Matrix M M ℝ)) := by
          conv_lhs => rw [h1]
      _ = (P_M ^ r) m₀ m₀ • (P_MM' * P_M' ^ s * P_M'M) := by
          rw [Matrix.mul_smul, Matrix.mul_one]
      _ = ((P_M ^ r) m₀ m₀ • (1 : Matrix M M ℝ)) * P_MM' * P_M' ^ s * P_M'M := by
          rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul]
      _ = P_M ^ r * P_MM' * P_M' ^ s * P_M'M := by conv_rhs => rw [h1]
  · have h0 : P_M ^ r = 0 := by ext i; exact False.elim (hM ⟨i⟩)
    simp [h0]

lemma IsLeftCommutable.of_eq_smul_one {p : ℝ} (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ) :
    IsLeftCommutable (p • (1 : Matrix M M ℝ)) P_MM' P_M'M P_M' := by
  intro r s
  simp only [smul_pow, one_pow, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_assoc]

/-- Under $M$-commutability, $\mathbf{P}_{M\overline{M}} \cdot \mathbf{P}_{\overline{M}}^s \cdot
(\mathbf{I} - \mathbf{P}_{\overline{M}})^{-a} \cdot \mathbf{P}_{\overline{M}M}$ commutes with
$\mathbf{P}_M^r$. -/
lemma IsLeftCommutable.commute_oneSubInv {P_M : Matrix M M ℝ} {P_MM' : Matrix M M' ℝ}
    {P_M'M : Matrix M' M ℝ} {P_M' : Matrix M' M' ℝ}
    (hcomm : IsLeftCommutable P_M P_MM' P_M'M P_M')
    (hPM' : Summable (fun n : ℕ ↦ ‖P_M' ^ n‖)) (r s a : ℕ) :
    P_MM' * P_M' ^ s * (oneSubInv hPM') ^ a * P_M'M * P_M ^ r =
      P_M ^ r * P_MM' * P_M' ^ s * (oneSubInv hPM') ^ a * P_M'M := by
  induction a generalizing s with
  | zero => simpa using hcomm r s
  | succ a ih =>
    have hs1 : Summable (fun n : ℕ ↦ ‖(P_MM' * P_M' ^ s) * P_M' ^ n‖) :=
      ((hPM'.mul_left ‖P_MM' * P_M' ^ s‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun _ ↦ Matrix.linfty_opNorm_mul _ _))
    have hs2 : Summable (fun n : ℕ ↦
        ‖((P_MM' * P_M' ^ s) * P_M' ^ n) * (oneSubInv hPM') ^ a‖) :=
      ((hs1.mul_right ‖(oneSubInv hPM') ^ a‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun _ ↦ Matrix.linfty_opNorm_mul _ _))
    have hs3 : Summable (fun n : ℕ ↦
        ‖(((P_MM' * P_M' ^ s) * P_M' ^ n) * (oneSubInv hPM') ^ a) * P_M'M‖) :=
      ((hs2.mul_right ‖P_M'M‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun _ ↦ Matrix.linfty_opNorm_mul _ _))
    have ht1 : Summable (fun n : ℕ ↦ ‖(P_M ^ r * P_MM' * P_M' ^ s) * P_M' ^ n‖) :=
      ((hPM'.mul_left ‖P_M ^ r * P_MM' * P_M' ^ s‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun _ ↦ Matrix.linfty_opNorm_mul _ _))
    have ht2 : Summable (fun n : ℕ ↦
        ‖((P_M ^ r * P_MM' * P_M' ^ s) * P_M' ^ n) * (oneSubInv hPM') ^ a‖) :=
      ((ht1.mul_right ‖(oneSubInv hPM') ^ a‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun _ ↦ Matrix.linfty_opNorm_mul _ _))
    have hpow_inv :
        (oneSubInv hPM') ^ (a + 1) = (∑' n : ℕ, P_M' ^ n) * (oneSubInv hPM') ^ a := by
      rw [pow_succ', oneSubInv_eq_tsum_pow hPM']; rfl
    have hstep1 :
        P_MM' * P_M' ^ s * (oneSubInv hPM') ^ (a + 1) * P_M'M * P_M ^ r =
          ∑' n : ℕ, ((P_MM' * P_M' ^ s) * P_M' ^ n) * (oneSubInv hPM') ^ a * P_M'M * P_M ^ r := by
      rw [hpow_inv,
        ← Matrix.mul_assoc (P_MM' * P_M' ^ s) (∑' n : ℕ, P_M' ^ n) ((oneSubInv hPM') ^ a),
        ← tsum_matrix_mul_left (P_MM' * P_M' ^ s) hPM',
        ← tsum_matrix_mul_right hs1 ((oneSubInv hPM') ^ a),
        ← tsum_matrix_mul_right hs2 P_M'M,
        ← tsum_matrix_mul_right hs3 (P_M ^ r)]
    have hstep2 :
        P_M ^ r * P_MM' * P_M' ^ s * (oneSubInv hPM') ^ (a + 1) * P_M'M =
          ∑' n : ℕ, ((P_M ^ r * P_MM' * P_M' ^ s) * P_M' ^ n) * (oneSubInv hPM') ^ a * P_M'M := by
      rw [hpow_inv,
        ← Matrix.mul_assoc (P_M ^ r * P_MM' * P_M' ^ s) (∑' n : ℕ, P_M' ^ n) ((oneSubInv hPM') ^ a),
        ← tsum_matrix_mul_left (P_M ^ r * P_MM' * P_M' ^ s) hPM',
        ← tsum_matrix_mul_right ht1 ((oneSubInv hPM') ^ a),
        ← tsum_matrix_mul_right ht2 P_M'M]
    rw [hstep1, hstep2]
    refine tsum_congr fun n ↦ ?_
    have hpow : P_M' ^ s * P_M' ^ n = P_M' ^ (s + n) := (pow_add P_M' s n).symm
    calc ((P_MM' * P_M' ^ s) * P_M' ^ n) * (oneSubInv hPM') ^ a * P_M'M * P_M ^ r
        = P_MM' * (P_M' ^ s * P_M' ^ n) * (oneSubInv hPM') ^ a * P_M'M * P_M ^ r := by
          simp only [Matrix.mul_assoc]
      _ = P_MM' * P_M' ^ (s + n) * (oneSubInv hPM') ^ a * P_M'M * P_M ^ r := by rw [hpow]
      _ = P_M ^ r * P_MM' * P_M' ^ (s + n) * (oneSubInv hPM') ^ a * P_M'M := ih (s + n)
      _ = ((P_M ^ r * P_MM' * P_M' ^ s) * P_M' ^ n) * (oneSubInv hPM') ^ a * P_M'M := by
          rw [← hpow]; simp only [Matrix.mul_assoc]

/-- Under $\overline{M}$-commutability, $\mathbf{P}_{\overline{M}M} \cdot \mathbf{P}_M^s \cdot
(\mathbf{I} - \mathbf{P}_M)^{-a} \cdot \mathbf{P}_{M\overline{M}}$ commutes with
$\mathbf{P}_{\overline{M}}^r$. -/
lemma IsRightCommutable.commute_oneSubInv {P_M : Matrix M M ℝ} {P_MM' : Matrix M M' ℝ}
    {P_M'M : Matrix M' M ℝ} {P_M' : Matrix M' M' ℝ}
    (hcomm : IsRightCommutable P_M P_MM' P_M'M P_M')
    (hPM : Summable (fun n : ℕ ↦ ‖P_M ^ n‖)) (r s a : ℕ) :
    P_M'M * P_M ^ s * (oneSubInv hPM) ^ a * P_MM' * P_M' ^ r =
      P_M' ^ r * P_M'M * P_M ^ s * (oneSubInv hPM) ^ a * P_MM' :=
  IsLeftCommutable.commute_oneSubInv hcomm hPM r s a

end Commutability

end Papers.arxiv_2206_08837
