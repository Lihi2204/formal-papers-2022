module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiko Kawamura, Tobey Mathis,
   "$\Delta$-revolving sequences and self-similar sets in the plane", arXiv:2208.08505,
   https://arxiv.org/abs/2208.08505. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_08505.RevolvingGroup

/-!
# Generalized, $\Delta$-Revolving, and $\Delta_0$-Revolving Sequences

This module formalizes the three classes of complex revolving sequences, the Cayley digraph walk
characterization, and the constant sequence $s_\Sigma$ from Sections 2, 3, and 4 of Kawamura and
Mathis (`arXiv:2208.08505v1`):

1. **The digit set $\Delta_\theta$ and last-nonzero index**:
   `Papers.arxiv_2208_08505.deltaThetaSet` models
   $\Delta_\theta = \{0, 1, e^{i\theta}, \dots, e^{(p-1)i\theta}\}$ via
   `Papers.arxiv_2208_08505.revolvingOrder`, and `Papers.arxiv_2208_08505.lastNonzero` computes
   $j_0(n) = \max \{j \le n : \delta_j \neq 0\}$ (totalized to `0` when no nonzero prefix entry
   exists).
2. **Generalized revolving sequences ($W_\theta$)**:
   `Papers.arxiv_2208_08505.IsGeneralizedRevolvingSeq` and
   `Papers.arxiv_2208_08505.generalizedRevolvingSeqs` formalize the past-dependent Generalized
   Revolving Condition (GRC) over $\Delta_\theta$, together with membership invariance and the
   identically zero witness.
3. **$\Delta$-revolving sequences ($W^\Delta$, $W_1^\Delta$) and Cayley walks**:
   `Papers.arxiv_2208_08505.IsDeltaRevolvingSeq`,
   `Papers.arxiv_2208_08505.deltaRevolvingSeqs`, and
   `Papers.arxiv_2208_08505.deltaRevolvingSeqsOne` formalize the current-dependent
   $\Delta$-Revolving Condition (DRC) over `Papers.arxiv_2208_08505.revolvingGroup`, left
   translation by group elements, non-vanishing, and equivalence with infinite walks
   `Papers.arxiv_2208_08505.IsCayleyWalk` in `Papers.arxiv_2208_08505.revolvingCayleyDigraph`.
4. **$\Delta_0$-revolving sequences ($W^{\Delta_0}$)**:
   `Papers.arxiv_2208_08505.deltaZeroGroup`, `Papers.arxiv_2208_08505.IsDeltaZeroRevolvingSeq`,
   and `Papers.arxiv_2208_08505.deltaZeroRevolvingSeqs` formalize the past-dependent
   $\Delta_0$-Revolving Condition (DZRC) allowing zero entries while requiring nonzero transitions
   to use nonzero generator angles (`Papers.arxiv_2208_08505.IsGeneratorSet.theta_ne_zero_iff`).
5. **Constant sequences ($s_\Sigma$)**: `Papers.arxiv_2208_08505.constSeq` extracts the
   coefficient $c_k$ attached to each step $\gamma_{n+1} = \gamma_n e^{i\theta_k}$ and establishes
   uniqueness, left-scaling invariance, and norm bounds.

## Main declarations

- `Papers.arxiv_2208_08505.deltaThetaSet`, `Papers.arxiv_2208_08505.deltaThetaSet_def`,
  `Papers.arxiv_2208_08505.mem_deltaThetaSet_iff`,
  `Papers.arxiv_2208_08505.deltaThetaSet_eq_of_abs_coprime`,
  `Papers.arxiv_2208_08505.zero_mem_deltaThetaSet`,
  `Papers.arxiv_2208_08505.one_mem_deltaThetaSet`,
  `Papers.arxiv_2208_08505.exp_mul_mem_deltaThetaSet`,
  `Papers.arxiv_2208_08505.mul_exp_mem_deltaThetaSet`,
  `Papers.arxiv_2208_08505.norm_le_one_of_mem_deltaThetaSet`
- `Papers.arxiv_2208_08505.lastNonzero`, `Papers.arxiv_2208_08505.lastNonzero_def`,
  `Papers.arxiv_2208_08505.lastNonzero_le`,
  `Papers.arxiv_2208_08505.apply_lastNonzero_ne_zero`,
  `Papers.arxiv_2208_08505.eq_zero_of_lastNonzero_lt`,
  `Papers.arxiv_2208_08505.lastNonzero_eq_self`,
  `Papers.arxiv_2208_08505.lastNonzero_succ_of_ne_zero`,
  `Papers.arxiv_2208_08505.lastNonzero_succ_of_eq_zero`,
  `Papers.arxiv_2208_08505.lastNonzero_eq_zero_of_forall_zero`
- `Papers.arxiv_2208_08505.IsGeneralizedRevolvingSeq`,
  `Papers.arxiv_2208_08505.isGeneralizedRevolvingSeq_def`,
  `Papers.arxiv_2208_08505.isGeneralizedRevolvingSeq_iff`,
  `Papers.arxiv_2208_08505.IsGeneralizedRevolvingSeq.mem_deltaThetaSet`,
  `Papers.arxiv_2208_08505.isGeneralizedRevolvingSeq_zero`,
  `Papers.arxiv_2208_08505.generalizedRevolvingSeqs`,
  `Papers.arxiv_2208_08505.generalizedRevolvingSeqs_def`,
  `Papers.arxiv_2208_08505.mem_generalizedRevolvingSeqs_iff`
- `Papers.arxiv_2208_08505.IsDeltaRevolvingSeq`,
  `Papers.arxiv_2208_08505.isDeltaRevolvingSeq_def`,
  `Papers.arxiv_2208_08505.isDeltaRevolvingSeq_iff`,
  `Papers.arxiv_2208_08505.IsDeltaRevolvingSeq.mem_revolvingGroup`,
  `Papers.arxiv_2208_08505.IsDeltaRevolvingSeq.ne_zero`,
  `Papers.arxiv_2208_08505.IsDeltaRevolvingSeq.smul_left`,
  `Papers.arxiv_2208_08505.not_isDeltaRevolvingSeq_zero`,
  `Papers.arxiv_2208_08505.deltaRevolvingSeqs`,
  `Papers.arxiv_2208_08505.deltaRevolvingSeqs_def`,
  `Papers.arxiv_2208_08505.mem_deltaRevolvingSeqs_iff`,
  `Papers.arxiv_2208_08505.deltaRevolvingSeqsOne`,
  `Papers.arxiv_2208_08505.deltaRevolvingSeqsOne_def`,
  `Papers.arxiv_2208_08505.mem_deltaRevolvingSeqsOne_iff`,
  `Papers.arxiv_2208_08505.IsCayleyWalk`,
  `Papers.arxiv_2208_08505.isCayleyWalk_def`,
  `Papers.arxiv_2208_08505.isCayleyWalk_iff`,
  `Papers.arxiv_2208_08505.isDeltaRevolvingSeq_iff_exists_cayleyWalk`
- `Papers.arxiv_2208_08505.deltaZeroGroup`, `Papers.arxiv_2208_08505.deltaZeroGroup_def`,
  `Papers.arxiv_2208_08505.mem_deltaZeroGroup_iff`,
  `Papers.arxiv_2208_08505.zero_mem_deltaZeroGroup`,
  `Papers.arxiv_2208_08505.mem_deltaZeroGroup_of_mem_revolvingGroup`,
  `Papers.arxiv_2208_08505.norm_le_one_of_mem_deltaZeroGroup`,
  `Papers.arxiv_2208_08505.IsDeltaZeroRevolvingSeq`,
  `Papers.arxiv_2208_08505.isDeltaZeroRevolvingSeq_def`,
  `Papers.arxiv_2208_08505.isDeltaZeroRevolvingSeq_iff`,
  `Papers.arxiv_2208_08505.IsDeltaZeroRevolvingSeq.mem_deltaZeroGroup`,
  `Papers.arxiv_2208_08505.isDeltaZeroRevolvingSeq_zero`,
  `Papers.arxiv_2208_08505.deltaZeroRevolvingSeqs`,
  `Papers.arxiv_2208_08505.deltaZeroRevolvingSeqs_def`,
  `Papers.arxiv_2208_08505.mem_deltaZeroRevolvingSeqs_iff`,
  `Papers.arxiv_2208_08505.IsGeneratorSet.theta_ne_zero_iff`
- `Papers.arxiv_2208_08505.constSeq`, `Papers.arxiv_2208_08505.constSeq_def`,
  `Papers.arxiv_2208_08505.constSeq_eq_of_eq`,
  `Papers.arxiv_2208_08505.constSeq_smul_left`,
  `Papers.arxiv_2208_08505.norm_constSeq_le`

## Source correspondence

- `8-16-2022-delta-revolving.tex`:
  - Section 2:
    - Generalized revolving sequences $\Delta_\theta$, $j_0(n)$, GRC, and $W_\theta$:
      `Papers.arxiv_2208_08505.deltaThetaSet`,
      `Papers.arxiv_2208_08505.deltaThetaSet_eq_of_abs_coprime`,
      `Papers.arxiv_2208_08505.lastNonzero`,
      `Papers.arxiv_2208_08505.IsGeneralizedRevolvingSeq`,
      `Papers.arxiv_2208_08505.generalizedRevolvingSeqs`.
    - $\Delta$-revolving sequences DRC, $W^\Delta$, $W_1^\Delta$, and Cayley digraph walks:
      `Papers.arxiv_2208_08505.IsDeltaRevolvingSeq`,
      `Papers.arxiv_2208_08505.deltaRevolvingSeqs`,
      `Papers.arxiv_2208_08505.deltaRevolvingSeqsOne`,
      `Papers.arxiv_2208_08505.IsCayleyWalk`,
      `Papers.arxiv_2208_08505.isDeltaRevolvingSeq_iff_exists_cayleyWalk`.
  - Section 3:
    - Constant sequence $s_\Sigma$ of $(\gamma_n)$: `Papers.arxiv_2208_08505.constSeq`,
      `Papers.arxiv_2208_08505.constSeq_eq_of_eq`,
      `Papers.arxiv_2208_08505.constSeq_smul_left`,
      `Papers.arxiv_2208_08505.norm_constSeq_le`.
  - Section 4:
    - $\Delta_0$-revolving sequences $\Delta_0$, DZRC, and $W^{\Delta_0}$:
      `Papers.arxiv_2208_08505.deltaZeroGroup`,
      `Papers.arxiv_2208_08505.IsDeltaZeroRevolvingSeq`,
      `Papers.arxiv_2208_08505.deltaZeroRevolvingSeqs`,
      `Papers.arxiv_2208_08505.IsGeneratorSet.theta_ne_zero_iff`.

## Formalization Notes

None.

- **Formalization notes**:
  - Source sequences $(\delta_n)_{n \ge 1}$ and $(\gamma_n)_{n \ge 1}$ are $1$-indexed, whereas all
    sequence formalizations here are $0$-indexed (`ℕ → ℂ`), so paper index `n + 1` corresponds to
    `n : ℕ` and `j_0(n)` checks `j ≤ n`.
  - `Papers.arxiv_2208_08505.lastNonzero δ n` returns `0` when all entries `δ j` for `j ≤ n`
    vanish, and `Papers.arxiv_2208_08505.constSeq θ c γ n` falls back to `c 0` when no `k`
    satisfies `γ (n + 1) = γ n * Complex.exp ((θ k : ℂ) * Complex.I)`; all sequence definitions
    and uniqueness lemmas guard these totalized defaults explicitly.
-/

public section

namespace Papers.arxiv_2208_08505

section DeltaThetaSet

/-- The finite digit set $\Delta_\theta = \{0, 1, e^{i\theta}, \dots, e^{(p-1)i\theta}\}$
associated with a real angle `θ` of order `p = revolvingOrder θ`. -/
noncomputable def deltaThetaSet (θ : ℝ) : Set ℂ :=
  insert 0 { z : ℂ | ∃ k : ℕ, k < revolvingOrder θ ∧ z = Complex.exp ((k : ℂ) * θ * Complex.I) }

/-- Definitional unfolding of `Papers.arxiv_2208_08505.deltaThetaSet`. -/
lemma deltaThetaSet_def (θ : ℝ) :
    deltaThetaSet θ =
      insert 0
        { z : ℂ | ∃ k : ℕ, k < revolvingOrder θ ∧ z = Complex.exp ((k : ℂ) * θ * Complex.I) } :=
  deltaThetaSet.eq_1 θ

/-- Membership characterization for `Papers.arxiv_2208_08505.deltaThetaSet`. -/
@[grind =]
theorem mem_deltaThetaSet_iff {θ : ℝ} {z : ℂ} :
    z ∈ deltaThetaSet θ ↔
      z = 0 ∨ ∃ k : ℕ, k < revolvingOrder θ ∧ z = Complex.exp ((k : ℂ) * θ * Complex.I) := by
  rw [deltaThetaSet_def]; rfl

/-- Explicit description of `deltaThetaSet θ` when `|θ| = 2π * q / p` with `0 < p` and
`Nat.Coprime q p`. -/
theorem deltaThetaSet_eq_of_abs_coprime {θ : ℝ} {q p : ℕ} (hp : 0 < p)
    (hcop : Nat.Coprime q p) (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ)) :
    deltaThetaSet θ =
      insert 0 { z : ℂ | ∃ k : ℕ, k < p ∧ z = Complex.exp ((k : ℂ) * θ * Complex.I) } := by
  rw [deltaThetaSet_def, revolvingOrder_eq_of_abs_coprime hp hcop hθ]

/-- `0` always belongs to `deltaThetaSet θ`. -/
@[simp]
theorem zero_mem_deltaThetaSet (θ : ℝ) : (0 : ℂ) ∈ deltaThetaSet θ :=
  Set.mem_insert 0 _

/-- `1` belongs to `deltaThetaSet θ` whenever `revolvingOrder θ` is positive. -/
theorem one_mem_deltaThetaSet {θ : ℝ} (hθ : 0 < revolvingOrder θ) :
    (1 : ℂ) ∈ deltaThetaSet θ :=
  mem_deltaThetaSet_iff.mpr (.inr ⟨0, hθ, by simp⟩)

/-- Every integer-multiple rotation `Complex.exp ((k : ℂ) * θ * Complex.I)` belongs to
`deltaThetaSet θ` whenever `revolvingOrder θ` is positive. -/
theorem exp_mul_mem_deltaThetaSet {θ : ℝ} (hθ : 0 < revolvingOrder θ) (k : ℕ) :
    Complex.exp ((k : ℂ) * θ * Complex.I) ∈ deltaThetaSet θ := by
  refine mem_deltaThetaSet_iff.mpr (.inr ⟨k % revolvingOrder θ, Nat.mod_lt k hθ, ?_⟩)
  have hdiv : k = k % revolvingOrder θ + revolvingOrder θ * (k / revolvingOrder θ) :=
    (Nat.mod_add_div k (revolvingOrder θ)).symm
  conv_lhs => rw [hdiv]
  push_cast
  rw [add_mul, add_mul, Complex.exp_add]
  have hpow :
      Complex.exp
          ((revolvingOrder θ : ℂ) * ((k / revolvingOrder θ : ℕ) : ℂ) * θ * Complex.I) = 1 := by
    have hmul :
        (revolvingOrder θ : ℂ) * ((k / revolvingOrder θ : ℕ) : ℂ) * θ * Complex.I =
          ((k / revolvingOrder θ : ℕ) : ℂ) * ((revolvingOrder θ : ℂ) * θ * Complex.I) := by
      ring
    rw [hmul, Complex.exp_nat_mul, exp_mul_revolvingOrder, one_pow]
  rw [hpow, mul_one]

/-- `deltaThetaSet θ` is closed under right multiplication by `Complex.exp ((θ : ℂ) * Complex.I)`.
-/
theorem mul_exp_mem_deltaThetaSet {θ : ℝ} {z : ℂ} (hz : z ∈ deltaThetaSet θ) :
    z * Complex.exp ((θ : ℂ) * Complex.I) ∈ deltaThetaSet θ := by
  rcases mem_deltaThetaSet_iff.mp hz with rfl | ⟨k, hk, rfl⟩
  · simp
  · have hθ : 0 < revolvingOrder θ := lt_of_le_of_lt (Nat.zero_le k) hk
    have hmul :
        Complex.exp ((k : ℂ) * θ * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) =
          Complex.exp (((k + 1 : ℕ) : ℂ) * θ * Complex.I) := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    rw [hmul]
    exact exp_mul_mem_deltaThetaSet hθ (k + 1)

/-- Every element of `deltaThetaSet θ` has complex norm at most `1`. -/
theorem norm_le_one_of_mem_deltaThetaSet {θ : ℝ} {z : ℂ} (hz : z ∈ deltaThetaSet θ) :
    ‖z‖ ≤ 1 := by
  rcases mem_deltaThetaSet_iff.mp hz with rfl | ⟨k, _, rfl⟩
  · simp
  · have harg : (k : ℂ) * (θ : ℂ) * Complex.I = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]

end DeltaThetaSet

section LastNonzero

/-- The largest index `j ≤ n` with `δ j ≠ 0`, defaulting to `0` when `δ j = 0` for all
`j ≤ n`. -/
noncomputable def lastNonzero (δ : ℕ → ℂ) (n : ℕ) : ℕ := by
  classical
  exact if h : (Finset.filter (fun j ↦ δ j ≠ 0) (Finset.range (n + 1))).Nonempty then
    (Finset.filter (fun j ↦ δ j ≠ 0) (Finset.range (n + 1))).max' h
  else 0

/-- Definitional unfolding of `Papers.arxiv_2208_08505.lastNonzero`. -/
lemma lastNonzero_def (δ : ℕ → ℂ) (n : ℕ) :
    lastNonzero δ n = by
      classical
      exact if h : (Finset.filter (fun j ↦ δ j ≠ 0) (Finset.range (n + 1))).Nonempty then
        (Finset.filter (fun j ↦ δ j ≠ 0) (Finset.range (n + 1))).max' h
      else 0 :=
  lastNonzero.eq_1 δ n

/-- `lastNonzero δ n` never exceeds `n`. -/
theorem lastNonzero_le (δ : ℕ → ℂ) (n : ℕ) : lastNonzero δ n ≤ n := by
  classical
  rw [lastNonzero_def]
  split_ifs with h
  · have hmem := (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
  · exact Nat.zero_le n

/-- Whenever some prefix entry `δ j` with `j ≤ n` is nonzero, `δ (lastNonzero δ n)` is nonzero. -/
theorem apply_lastNonzero_ne_zero {δ : ℕ → ℂ} {n : ℕ} (h : ∃ j ≤ n, δ j ≠ 0) :
    δ (lastNonzero δ n) ≠ 0 := by
  classical
  obtain ⟨j, hjn, hj⟩ := h
  have hne : (Finset.filter (fun i ↦ δ i ≠ 0) (Finset.range (n + 1))).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjn), hj⟩⟩
  rw [lastNonzero_def]
  split_ifs
  exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2

/-- Every entry strictly after `lastNonzero δ n` up to `n` vanishes. -/
theorem eq_zero_of_lastNonzero_lt {δ : ℕ → ℂ} {n j : ℕ} (hjn : j ≤ n)
    (hlt : lastNonzero δ n < j) : δ j = 0 := by
  classical
  by_contra hj
  have hne : (Finset.filter (fun i ↦ δ i ≠ 0) (Finset.range (n + 1))).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjn), hj⟩⟩
  have hmem : j ∈ Finset.filter (fun i ↦ δ i ≠ 0) (Finset.range (n + 1)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjn), hj⟩
  have hle : j ≤ lastNonzero δ n := by
    rw [lastNonzero_def]
    split_ifs
    exact Finset.le_max' _ j hmem
  exact absurd hlt (not_lt_of_ge hle)

/-- If `δ n ≠ 0`, then `lastNonzero δ n = n`. -/
theorem lastNonzero_eq_self {δ : ℕ → ℂ} {n : ℕ} (hn : δ n ≠ 0) : lastNonzero δ n = n := by
  classical
  have hmem : n ∈ Finset.filter (fun i ↦ δ i ≠ 0) (Finset.range (n + 1)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n), hn⟩
  have hne : (Finset.filter (fun i ↦ δ i ≠ 0) (Finset.range (n + 1))).Nonempty := ⟨n, hmem⟩
  refine le_antisymm (lastNonzero_le δ n) ?_
  rw [lastNonzero_def]
  split_ifs
  exact Finset.le_max' _ n hmem

/-- If `δ (n + 1) ≠ 0`, then `lastNonzero δ (n + 1) = n + 1`. -/
theorem lastNonzero_succ_of_ne_zero {δ : ℕ → ℂ} {n : ℕ} (hn : δ (n + 1) ≠ 0) :
    lastNonzero δ (n + 1) = n + 1 :=
  lastNonzero_eq_self hn

/-- If `δ (n + 1) = 0`, then `lastNonzero δ (n + 1) = lastNonzero δ n`. -/
theorem lastNonzero_succ_of_eq_zero {δ : ℕ → ℂ} {n : ℕ} (hn : δ (n + 1) = 0) :
    lastNonzero δ (n + 1) = lastNonzero δ n := by
  classical
  have hfilt :
      Finset.filter (fun j ↦ δ j ≠ 0) (Finset.range (n + 1 + 1)) =
        Finset.filter (fun j ↦ δ j ≠ 0) (Finset.range (n + 1)) := by
    rw [Finset.range_add_one, Finset.filter_insert]
    simp [hn]
  simp only [lastNonzero_def, hfilt]

/-- If `δ j = 0` for all `j ≤ n`, then `lastNonzero δ n = 0`. -/
theorem lastNonzero_eq_zero_of_forall_zero {δ : ℕ → ℂ} {n : ℕ} (h : ∀ j ≤ n, δ j = 0) :
    lastNonzero δ n = 0 := by
  classical
  have hempty : ¬ (Finset.filter (fun j ↦ δ j ≠ 0) (Finset.range (n + 1))).Nonempty := by
    rintro ⟨j, hj⟩
    rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hj
    exact hj.2 (h j hj.1)
  rw [lastNonzero_def]
  split_ifs
  rfl

end LastNonzero

section GeneralizedRevolvingSeq

/-- A sequence `δ : ℕ → ℂ` satisfies the Generalized Revolving Condition (GRC) with angle `θ`
when `δ 0 ∈ deltaThetaSet θ`, every entry following an all-zero prefix lies in `deltaThetaSet θ`,
and every entry following a prefix with a nonzero term is either `0` or
`δ (lastNonzero δ n) * Complex.exp ((θ : ℂ) * Complex.I)`. -/
def IsGeneralizedRevolvingSeq (θ : ℝ) (δ : ℕ → ℂ) : Prop :=
  δ 0 ∈ deltaThetaSet θ ∧
    ∀ n : ℕ,
      ((∀ j ≤ n, δ j = 0) → δ (n + 1) ∈ deltaThetaSet θ) ∧
      ((∃ j ≤ n, δ j ≠ 0) →
        δ (n + 1) = 0 ∨ δ (n + 1) = δ (lastNonzero δ n) * Complex.exp ((θ : ℂ) * Complex.I))

/-- Definitional unfolding of `Papers.arxiv_2208_08505.IsGeneralizedRevolvingSeq`. -/
lemma isGeneralizedRevolvingSeq_def (θ : ℝ) (δ : ℕ → ℂ) :
    IsGeneralizedRevolvingSeq θ δ =
      (δ 0 ∈ deltaThetaSet θ ∧
        ∀ n : ℕ,
          ((∀ j ≤ n, δ j = 0) → δ (n + 1) ∈ deltaThetaSet θ) ∧
          ((∃ j ≤ n, δ j ≠ 0) →
            δ (n + 1) = 0 ∨
              δ (n + 1) = δ (lastNonzero δ n) * Complex.exp ((θ : ℂ) * Complex.I))) :=
  IsGeneralizedRevolvingSeq.eq_1 θ δ

/-- Characterization of `Papers.arxiv_2208_08505.IsGeneralizedRevolvingSeq`. -/
@[simp, grind =]
theorem isGeneralizedRevolvingSeq_iff (θ : ℝ) (δ : ℕ → ℂ) :
    IsGeneralizedRevolvingSeq θ δ ↔
      δ 0 ∈ deltaThetaSet θ ∧
        ∀ n : ℕ,
          ((∀ j ≤ n, δ j = 0) → δ (n + 1) ∈ deltaThetaSet θ) ∧
          ((∃ j ≤ n, δ j ≠ 0) →
            δ (n + 1) = 0 ∨
              δ (n + 1) = δ (lastNonzero δ n) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  rw [isGeneralizedRevolvingSeq_def]

/-- Every term of a generalized revolving sequence belongs to `deltaThetaSet θ`. -/
theorem IsGeneralizedRevolvingSeq.mem_deltaThetaSet {θ : ℝ} {δ : ℕ → ℂ}
    (hδ : IsGeneralizedRevolvingSeq θ δ) (n : ℕ) : δ n ∈ deltaThetaSet θ := by
  have hprefix : ∀ m : ℕ, ∀ k ≤ m, δ k ∈ deltaThetaSet θ := by
    intro m
    induction m with
    | zero =>
      intro k hk
      rw [Nat.le_zero.mp hk]
      exact hδ.1
    | succ m ih =>
      intro k hk
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact ih k (Nat.lt_succ_iff.mp hlt)
      · by_cases hzero : ∀ j ≤ m, δ j = 0
        · exact (hδ.2 m).1 hzero
        · push Not at hzero
          rcases (hδ.2 m).2 hzero with heq | heq
          · rw [heq]
            exact zero_mem_deltaThetaSet θ
          · rw [heq]
            exact mul_exp_mem_deltaThetaSet (ih (lastNonzero δ m) (lastNonzero_le δ m))
  exact hprefix n n le_rfl

/-- The identically zero sequence is a generalized revolving sequence for any angle `θ`. -/
theorem isGeneralizedRevolvingSeq_zero (θ : ℝ) : IsGeneralizedRevolvingSeq θ 0 := by
  refine ⟨zero_mem_deltaThetaSet θ, fun n ↦ ⟨fun _ ↦ zero_mem_deltaThetaSet θ, ?_⟩⟩
  rintro ⟨j, _, hj⟩
  exact absurd rfl hj

/-- The set $W_\theta$ of all generalized revolving sequences with angle parameter `θ`. -/
def generalizedRevolvingSeqs (θ : ℝ) : Set (ℕ → ℂ) :=
  { δ | IsGeneralizedRevolvingSeq θ δ }

/-- Definitional unfolding of `Papers.arxiv_2208_08505.generalizedRevolvingSeqs`. -/
lemma generalizedRevolvingSeqs_def (θ : ℝ) :
    generalizedRevolvingSeqs θ = { δ | IsGeneralizedRevolvingSeq θ δ } :=
  generalizedRevolvingSeqs.eq_1 θ

/-- Membership characterization for `Papers.arxiv_2208_08505.generalizedRevolvingSeqs`. -/
@[simp, grind =]
theorem mem_generalizedRevolvingSeqs_iff {θ : ℝ} {δ : ℕ → ℂ} :
    δ ∈ generalizedRevolvingSeqs θ ↔ IsGeneralizedRevolvingSeq θ δ := by
  rw [generalizedRevolvingSeqs_def]; rfl

end GeneralizedRevolvingSeq

section DeltaRevolvingSeq

/-- A sequence `γ : ℕ → ℂ` satisfies the $\Delta$-Revolving Condition (DRC) with generator angles
`θ : Fin m → ℝ` when `γ 0 ∈ revolvingGroup θ` and each `γ (n + 1)` equals
`γ n * Complex.exp ((θ j : ℂ) * Complex.I)` for some `j : Fin m`. -/
def IsDeltaRevolvingSeq {m : ℕ} (θ : Fin m → ℝ) (γ : ℕ → ℂ) : Prop :=
  γ 0 ∈ revolvingGroup θ ∧
    ∀ n : ℕ, ∃ j : Fin m, γ (n + 1) = γ n * Complex.exp ((θ j : ℂ) * Complex.I)

/-- Definitional unfolding of `Papers.arxiv_2208_08505.IsDeltaRevolvingSeq`. -/
lemma isDeltaRevolvingSeq_def {m : ℕ} (θ : Fin m → ℝ) (γ : ℕ → ℂ) :
    IsDeltaRevolvingSeq θ γ =
      (γ 0 ∈ revolvingGroup θ ∧
        ∀ n : ℕ, ∃ j : Fin m, γ (n + 1) = γ n * Complex.exp ((θ j : ℂ) * Complex.I)) :=
  IsDeltaRevolvingSeq.eq_1 θ γ

/-- Characterization of `Papers.arxiv_2208_08505.IsDeltaRevolvingSeq`. -/
@[simp, grind =]
theorem isDeltaRevolvingSeq_iff {m : ℕ} (θ : Fin m → ℝ) (γ : ℕ → ℂ) :
    IsDeltaRevolvingSeq θ γ ↔
      γ 0 ∈ revolvingGroup θ ∧
        ∀ n : ℕ, ∃ j : Fin m, γ (n + 1) = γ n * Complex.exp ((θ j : ℂ) * Complex.I) := by
  rw [isDeltaRevolvingSeq_def]

/-- Every term of a $\Delta$-revolving sequence lies in `revolvingGroup θ`. -/
theorem IsDeltaRevolvingSeq.mem_revolvingGroup {m : ℕ} {θ : Fin m → ℝ} {γ : ℕ → ℂ}
    (hγ : IsDeltaRevolvingSeq θ γ) (n : ℕ) : γ n ∈ revolvingGroup θ := by
  induction n with
  | zero => exact hγ.1
  | succ n ih =>
    obtain ⟨j, hj⟩ := hγ.2 n
    rw [hj]
    exact mul_mem_revolvingGroup ih (exp_angle_mem_revolvingGroup θ j)

/-- Every term of a $\Delta$-revolving sequence is nonzero. -/
theorem IsDeltaRevolvingSeq.ne_zero {m : ℕ} {θ : Fin m → ℝ} {γ : ℕ → ℂ}
    (hγ : IsDeltaRevolvingSeq θ γ) (n : ℕ) : γ n ≠ 0 :=
  fun h0 ↦ zero_notMem_revolvingGroup θ (h0 ▸ hγ.mem_revolvingGroup n)

/-- Left multiplication by any element `g ∈ revolvingGroup θ` preserves $\Delta$-revolving
sequences. -/
theorem IsDeltaRevolvingSeq.smul_left {m : ℕ} {θ : Fin m → ℝ} {γ : ℕ → ℂ}
    (hγ : IsDeltaRevolvingSeq θ γ) {g : ℂ} (hg : g ∈ revolvingGroup θ) :
    IsDeltaRevolvingSeq θ (fun n ↦ g * γ n) := by
  refine ⟨mul_mem_revolvingGroup hg hγ.1, fun n ↦ ?_⟩
  obtain ⟨j, hj⟩ := hγ.2 n
  exact ⟨j, by dsimp only; rw [hj, mul_assoc]⟩

/-- The identically zero sequence is never a $\Delta$-revolving sequence. -/
theorem not_isDeltaRevolvingSeq_zero {m : ℕ} (θ : Fin m → ℝ) : ¬ IsDeltaRevolvingSeq θ 0 :=
  fun h ↦ h.ne_zero 0 rfl

/-- The set $W^\Delta$ of all $\Delta$-revolving sequences for `θ : Fin m → ℝ`. -/
def deltaRevolvingSeqs {m : ℕ} (θ : Fin m → ℝ) : Set (ℕ → ℂ) :=
  { γ | IsDeltaRevolvingSeq θ γ }

/-- Definitional unfolding of `Papers.arxiv_2208_08505.deltaRevolvingSeqs`. -/
lemma deltaRevolvingSeqs_def {m : ℕ} (θ : Fin m → ℝ) :
    deltaRevolvingSeqs θ = { γ | IsDeltaRevolvingSeq θ γ } :=
  deltaRevolvingSeqs.eq_1 θ

/-- Membership characterization for `Papers.arxiv_2208_08505.deltaRevolvingSeqs`. -/
@[simp, grind =]
theorem mem_deltaRevolvingSeqs_iff {m : ℕ} {θ : Fin m → ℝ} {γ : ℕ → ℂ} :
    γ ∈ deltaRevolvingSeqs θ ↔ IsDeltaRevolvingSeq θ γ := by
  rw [deltaRevolvingSeqs_def]; rfl

/-- The subset $W_1^\Delta \subseteq W^\Delta$ of $\Delta$-revolving sequences starting at `1`.
-/
def deltaRevolvingSeqsOne {m : ℕ} (θ : Fin m → ℝ) : Set (ℕ → ℂ) :=
  { γ | IsDeltaRevolvingSeq θ γ ∧ γ 0 = 1 }

/-- Definitional unfolding of `Papers.arxiv_2208_08505.deltaRevolvingSeqsOne`. -/
lemma deltaRevolvingSeqsOne_def {m : ℕ} (θ : Fin m → ℝ) :
    deltaRevolvingSeqsOne θ = { γ | IsDeltaRevolvingSeq θ γ ∧ γ 0 = 1 } :=
  deltaRevolvingSeqsOne.eq_1 θ

/-- Membership characterization for `Papers.arxiv_2208_08505.deltaRevolvingSeqsOne`. -/
@[simp, grind =]
theorem mem_deltaRevolvingSeqsOne_iff {m : ℕ} {θ : Fin m → ℝ} {γ : ℕ → ℂ} :
    γ ∈ deltaRevolvingSeqsOne θ ↔ IsDeltaRevolvingSeq θ γ ∧ γ 0 = 1 := by
  rw [deltaRevolvingSeqsOne_def]; rfl

/-- An infinite walk `g : ℕ → revolvingSubgroup θ` in the Cayley digraph
`revolvingCayleyDigraph θ`, having a directed arc from `g n` to `g (n + 1)` for every `n`. -/
def IsCayleyWalk {m : ℕ} (θ : Fin m → ℝ) (g : ℕ → revolvingSubgroup θ) : Prop :=
  ∀ n : ℕ, (revolvingCayleyDigraph θ).Adj (g n) (g (n + 1))

/-- Definitional unfolding of `Papers.arxiv_2208_08505.IsCayleyWalk`. -/
lemma isCayleyWalk_def {m : ℕ} (θ : Fin m → ℝ) (g : ℕ → revolvingSubgroup θ) :
    IsCayleyWalk θ g = ∀ n : ℕ, (revolvingCayleyDigraph θ).Adj (g n) (g (n + 1)) :=
  IsCayleyWalk.eq_1 θ g

/-- Characterization of `Papers.arxiv_2208_08505.IsCayleyWalk`. -/
@[simp, grind =]
theorem isCayleyWalk_iff {m : ℕ} (θ : Fin m → ℝ) (g : ℕ → revolvingSubgroup θ) :
    IsCayleyWalk θ g ↔ ∀ n : ℕ, (revolvingCayleyDigraph θ).Adj (g n) (g (n + 1)) := by
  rw [isCayleyWalk_def]

/-- A complex sequence `γ : ℕ → ℂ` is $\Delta$-revolving if and only if it is the complex-plane
projection of an infinite walk in `revolvingCayleyDigraph θ`. -/
theorem isDeltaRevolvingSeq_iff_exists_cayleyWalk {m : ℕ} (θ : Fin m → ℝ) (γ : ℕ → ℂ) :
    IsDeltaRevolvingSeq θ γ ↔
      ∃ g : ℕ → revolvingSubgroup θ, IsCayleyWalk θ g ∧ ∀ n : ℕ, ((g n : ℂˣ) : ℂ) = γ n := by
  classical
  constructor
  · intro hγ
    have hmem : ∀ n : ℕ, ∃ u ∈ revolvingSubgroup θ, (u : ℂ) = γ n :=
      fun n ↦ mem_revolvingGroup_iff.mp (hγ.mem_revolvingGroup n)
    let g : ℕ → revolvingSubgroup θ := fun n ↦ ⟨(hmem n).choose, (hmem n).choose_spec.1⟩
    have hval : ∀ n : ℕ, ((g n : ℂˣ) : ℂ) = γ n := fun n ↦ (hmem n).choose_spec.2
    refine ⟨g, fun n ↦ ?_, hval⟩
    rw [revolvingCayleyDigraph_adj, hval (n + 1), hval n]
    exact hγ.2 n
  · rintro ⟨g, hg, hval⟩
    refine ⟨mem_revolvingGroup_iff.mpr ⟨g 0, (g 0).2, hval 0⟩, fun n ↦ ?_⟩
    have hadj := (revolvingCayleyDigraph_adj θ (g n) (g (n + 1))).mp (hg n)
    simpa only [hval (n + 1), hval n] using hadj

end DeltaRevolvingSeq

section DeltaZeroRevolvingSeq

/-- The adjoined revolving set $\Delta_0 = \Delta \cup \{0\}$ obtained by inserting `0` into
`revolvingGroup θ`. -/
noncomputable def deltaZeroGroup {m : ℕ} (θ : Fin m → ℝ) : Set ℂ :=
  insert 0 (revolvingGroup θ)

/-- Definitional unfolding of `Papers.arxiv_2208_08505.deltaZeroGroup`. -/
lemma deltaZeroGroup_def {m : ℕ} (θ : Fin m → ℝ) :
    deltaZeroGroup θ = insert 0 (revolvingGroup θ) :=
  deltaZeroGroup.eq_1 θ

/-- Membership characterization for `Papers.arxiv_2208_08505.deltaZeroGroup`. -/
@[simp, grind =]
theorem mem_deltaZeroGroup_iff {m : ℕ} {θ : Fin m → ℝ} {z : ℂ} :
    z ∈ deltaZeroGroup θ ↔ z = 0 ∨ z ∈ revolvingGroup θ := by
  rw [deltaZeroGroup_def]; rfl

/-- `0` always belongs to `deltaZeroGroup θ`. -/
theorem zero_mem_deltaZeroGroup {m : ℕ} (θ : Fin m → ℝ) : (0 : ℂ) ∈ deltaZeroGroup θ :=
  mem_deltaZeroGroup_iff.mpr (.inl rfl)

/-- Every element of `revolvingGroup θ` belongs to `deltaZeroGroup θ`. -/
theorem mem_deltaZeroGroup_of_mem_revolvingGroup {m : ℕ} {θ : Fin m → ℝ} {z : ℂ}
    (hz : z ∈ revolvingGroup θ) : z ∈ deltaZeroGroup θ :=
  mem_deltaZeroGroup_iff.mpr (.inr hz)

/-- Every element of `deltaZeroGroup θ` has complex norm at most `1`. -/
theorem norm_le_one_of_mem_deltaZeroGroup {m : ℕ} {θ : Fin m → ℝ} {z : ℂ}
    (hz : z ∈ deltaZeroGroup θ) : ‖z‖ ≤ 1 := by
  rcases mem_deltaZeroGroup_iff.mp hz with rfl | hz'
  · simp
  · exact (norm_eq_one_of_mem_revolvingGroup hz').le

/-- A sequence `δ : ℕ → ℂ` satisfies the $\Delta_0$-Revolving Condition (DZRC) for generator
angles `θ : Fin m → ℝ` when `δ 0 ∈ deltaZeroGroup θ`, entries after an all-zero prefix lie in
`deltaZeroGroup θ`, and entries after a prefix with a nonzero term are either `0` or
`δ (lastNonzero δ n) * Complex.exp ((θ k : ℂ) * Complex.I)` for some `k` with `θ k ≠ 0`. -/
def IsDeltaZeroRevolvingSeq {m : ℕ} (θ : Fin m → ℝ) (δ : ℕ → ℂ) : Prop :=
  δ 0 ∈ deltaZeroGroup θ ∧
    ∀ n : ℕ,
      ((∀ j ≤ n, δ j = 0) → δ (n + 1) ∈ deltaZeroGroup θ) ∧
      ((∃ j ≤ n, δ j ≠ 0) →
        δ (n + 1) = 0 ∨
          ∃ k : Fin m, θ k ≠ 0 ∧
            δ (n + 1) = δ (lastNonzero δ n) * Complex.exp ((θ k : ℂ) * Complex.I))

/-- Definitional unfolding of `Papers.arxiv_2208_08505.IsDeltaZeroRevolvingSeq`. -/
lemma isDeltaZeroRevolvingSeq_def {m : ℕ} (θ : Fin m → ℝ) (δ : ℕ → ℂ) :
    IsDeltaZeroRevolvingSeq θ δ =
      (δ 0 ∈ deltaZeroGroup θ ∧
        ∀ n : ℕ,
          ((∀ j ≤ n, δ j = 0) → δ (n + 1) ∈ deltaZeroGroup θ) ∧
          ((∃ j ≤ n, δ j ≠ 0) →
            δ (n + 1) = 0 ∨
              ∃ k : Fin m, θ k ≠ 0 ∧
                δ (n + 1) = δ (lastNonzero δ n) * Complex.exp ((θ k : ℂ) * Complex.I))) :=
  IsDeltaZeroRevolvingSeq.eq_1 θ δ

/-- Characterization of `Papers.arxiv_2208_08505.IsDeltaZeroRevolvingSeq`. -/
@[simp, grind =]
theorem isDeltaZeroRevolvingSeq_iff {m : ℕ} (θ : Fin m → ℝ) (δ : ℕ → ℂ) :
    IsDeltaZeroRevolvingSeq θ δ ↔
      δ 0 ∈ deltaZeroGroup θ ∧
        ∀ n : ℕ,
          ((∀ j ≤ n, δ j = 0) → δ (n + 1) ∈ deltaZeroGroup θ) ∧
          ((∃ j ≤ n, δ j ≠ 0) →
            δ (n + 1) = 0 ∨
              ∃ k : Fin m, θ k ≠ 0 ∧
                δ (n + 1) = δ (lastNonzero δ n) * Complex.exp ((θ k : ℂ) * Complex.I)) := by
  rw [isDeltaZeroRevolvingSeq_def]

/-- Every term of a $\Delta_0$-revolving sequence lies in `deltaZeroGroup θ`. -/
theorem IsDeltaZeroRevolvingSeq.mem_deltaZeroGroup {m : ℕ} {θ : Fin m → ℝ} {δ : ℕ → ℂ}
    (hδ : IsDeltaZeroRevolvingSeq θ δ) (n : ℕ) : δ n ∈ deltaZeroGroup θ := by
  have hprefix : ∀ r : ℕ, ∀ j ≤ r, δ j ∈ deltaZeroGroup θ := by
    intro r
    induction r with
    | zero =>
      intro j hj
      rw [Nat.le_zero.mp hj]
      exact hδ.1
    | succ r ih =>
      intro j hj
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact ih j (Nat.lt_succ_iff.mp hlt)
      · by_cases hzero : ∀ i ≤ r, δ i = 0
        · exact (hδ.2 r).1 hzero
        · push Not at hzero
          rcases (hδ.2 r).2 hzero with heq | ⟨k, _, heq⟩
          · rw [heq]
            exact zero_mem_deltaZeroGroup θ
          · rw [heq]
            have hlast_mem := ih (lastNonzero δ r) (lastNonzero_le δ r)
            rcases mem_deltaZeroGroup_iff.mp hlast_mem with hlast0 | hlast_grp
            · rw [hlast0, zero_mul]
              exact zero_mem_deltaZeroGroup θ
            · exact mem_deltaZeroGroup_of_mem_revolvingGroup
                (mul_mem_revolvingGroup hlast_grp (exp_angle_mem_revolvingGroup θ k))
  exact hprefix n n le_rfl

/-- The identically zero sequence is a $\Delta_0$-revolving sequence for any `θ`. -/
theorem isDeltaZeroRevolvingSeq_zero {m : ℕ} (θ : Fin m → ℝ) :
    IsDeltaZeroRevolvingSeq θ 0 := by
  refine ⟨zero_mem_deltaZeroGroup θ, fun n ↦ ⟨fun _ ↦ zero_mem_deltaZeroGroup θ, ?_⟩⟩
  rintro ⟨j, _, hj⟩
  exact absurd rfl hj

/-- The set $W^{\Delta_0}$ of all $\Delta_0$-revolving sequences for `θ : Fin m → ℝ`. -/
def deltaZeroRevolvingSeqs {m : ℕ} (θ : Fin m → ℝ) : Set (ℕ → ℂ) :=
  { δ | IsDeltaZeroRevolvingSeq θ δ }

/-- Definitional unfolding of `Papers.arxiv_2208_08505.deltaZeroRevolvingSeqs`. -/
lemma deltaZeroRevolvingSeqs_def {m : ℕ} (θ : Fin m → ℝ) :
    deltaZeroRevolvingSeqs θ = { δ | IsDeltaZeroRevolvingSeq θ δ } :=
  deltaZeroRevolvingSeqs.eq_1 θ

/-- Membership characterization for `Papers.arxiv_2208_08505.deltaZeroRevolvingSeqs`. -/
@[simp, grind =]
theorem mem_deltaZeroRevolvingSeqs_iff {m : ℕ} {θ : Fin m → ℝ} {δ : ℕ → ℂ} :
    δ ∈ deltaZeroRevolvingSeqs θ ↔ IsDeltaZeroRevolvingSeq θ δ := by
  rw [deltaZeroRevolvingSeqs_def]; rfl

/-- In a generator set `θ`, an entry `θ k` is nonzero if and only if `k ≠ 0`. -/
theorem IsGeneratorSet.theta_ne_zero_iff {m : ℕ} [NeZero m] {θ : Fin m → ℝ}
    (hθ : IsGeneratorSet θ) (k : Fin m) : θ k ≠ 0 ↔ k ≠ 0 := by
  constructor
  · intro hk h0
    subst h0
    exact hk hθ.theta_zero
  · intro hk h0
    have hexp : Complex.exp ((θ k : ℂ) * Complex.I) = Complex.exp ((θ 0 : ℂ) * Complex.I) := by
      simp [h0, hθ.theta_zero]
    exact hk (hθ.injective hexp)

end DeltaZeroRevolvingSeq

section ConstantSeq

/-- The constant sequence `s_Σ` of a sequence `γ : ℕ → ℂ` relative to angles `θ : Fin m → ℝ` and
constants `c : Fin m → ℂ`, returning `c k` when `γ (n + 1) = γ n * exp (i * θ k)` and defaulting
to `c 0` if no such `k` exists. -/
noncomputable def constSeq {m : ℕ} [NeZero m] (θ : Fin m → ℝ) (c : Fin m → ℂ)
    (γ : ℕ → ℂ) (n : ℕ) : ℂ := by
  classical
  exact if h : ∃ k : Fin m, γ (n + 1) = γ n * Complex.exp ((θ k : ℂ) * Complex.I) then
    c h.choose
  else c 0

/-- Definitional unfolding of `Papers.arxiv_2208_08505.constSeq`. -/
lemma constSeq_def {m : ℕ} [NeZero m] (θ : Fin m → ℝ) (c : Fin m → ℂ)
    (γ : ℕ → ℂ) (n : ℕ) :
    constSeq θ c γ n = by
      classical
      exact if h : ∃ k : Fin m, γ (n + 1) = γ n * Complex.exp ((θ k : ℂ) * Complex.I) then
        c h.choose
      else c 0 :=
  constSeq.eq_1 θ c γ n

/-- Under `IsGeneratorSet θ` and `γ n ≠ 0`, if `γ (n + 1) = γ n * exp (i * θ k)`, then
`constSeq θ c γ n = c k`. -/
theorem constSeq_eq_of_eq {m : ℕ} [NeZero m] {θ : Fin m → ℝ} (hθ : IsGeneratorSet θ)
    (c : Fin m → ℂ) {γ : ℕ → ℂ} {n : ℕ} (hγn : γ n ≠ 0) {k : Fin m}
    (hk : γ (n + 1) = γ n * Complex.exp ((θ k : ℂ) * Complex.I)) :
    constSeq θ c γ n = c k := by
  classical
  have hex : ∃ j : Fin m, γ (n + 1) = γ n * Complex.exp ((θ j : ℂ) * Complex.I) := ⟨k, hk⟩
  rw [constSeq_def]
  split_ifs
  have hmul :
      γ n * Complex.exp ((θ hex.choose : ℂ) * Complex.I) =
        γ n * Complex.exp ((θ k : ℂ) * Complex.I) :=
    hex.choose_spec.symm.trans hk
  have hjk : hex.choose = k := hθ.injective (mul_left_cancel₀ hγn hmul)
  rw [hjk]

/-- Left scaling by a nonzero scalar `g` leaves `constSeq` invariant when `θ` is a generator set
and `γ n ≠ 0`. -/
theorem constSeq_smul_left {m : ℕ} [NeZero m] {θ : Fin m → ℝ} (hθ : IsGeneratorSet θ)
    (c : Fin m → ℂ) {g : ℂ} (hg : g ≠ 0) {γ : ℕ → ℂ} {n : ℕ} (hγn : γ n ≠ 0) :
    constSeq θ c (fun k ↦ g * γ k) n = constSeq θ c γ n := by
  classical
  by_cases hex : ∃ k : Fin m, γ (n + 1) = γ n * Complex.exp ((θ k : ℂ) * Complex.I)
  · obtain ⟨k, hk⟩ := hex
    have hmul : g * γ (n + 1) = (g * γ n) * Complex.exp ((θ k : ℂ) * Complex.I) := by
      rw [hk, mul_assoc]
    rw [constSeq_eq_of_eq hθ c (mul_ne_zero hg hγn) hmul, constSeq_eq_of_eq hθ c hγn hk]
  · have hno : ¬ ∃ k : Fin m, g * γ (n + 1) = (g * γ n) * Complex.exp ((θ k : ℂ) * Complex.I) := by
      rintro ⟨k, hk⟩
      apply hex
      refine ⟨k, mul_left_cancel₀ hg ?_⟩
      simpa [mul_assoc] using hk
    simp only [constSeq_def]
    split_ifs
    rfl

/-- Every value of `constSeq θ c γ n` is bounded in norm by `max_k ‖c k‖`. -/
theorem norm_constSeq_le {m : ℕ} [NeZero m] (θ : Fin m → ℝ) (c : Fin m → ℂ)
    (γ : ℕ → ℂ) (n : ℕ) :
    ‖constSeq θ c γ n‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin m ↦ ‖c k‖) := by
  classical
  rw [constSeq_def]
  split_ifs with h
  · exact Finset.le_sup' (fun k : Fin m ↦ ‖c k‖) (Finset.mem_univ h.choose)
  · exact Finset.le_sup' (fun k : Fin m ↦ ‖c k‖) (Finset.mem_univ (0 : Fin m))

end ConstantSeq

end Papers.arxiv_2208_08505
