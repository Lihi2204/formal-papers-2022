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

public import Papers.arxiv_2208_08505.MainTheorem

/-!
# $\Delta_0$-Revolving Power Series, IFS Attractors, and Coding Remarks

This module formalizes Section 4 of Kawamura and Mathis (`arXiv:2208.08505v1`),
connecting $\Delta_0$-revolving power series $X^*_{\alpha, S}$ to the self-similar attractor
$T^*_{\alpha, S}$ of the specialized revolving-branch IFS and formalizing the structural remarks
on general translations and coding sequences:

1. **$\Delta_0$-revolving power series ($X^*_{\alpha, S}$)**:
   `Papers.arxiv_2208_08505.deltaZeroPowerSeries` defines
   $\sum_{n = 0}^{\infty} \delta_n \alpha^{n + 1}$ (the $0$-indexed counterpart of
   $\sum_{n = 1}^{\infty} \delta_n \alpha^n$), with summability
   (`Papers.arxiv_2208_08505.summable_deltaZeroPowerSeries`), uniform norm bound
   (`Papers.arxiv_2208_08505.norm_deltaZeroPowerSeries_le`), and the set $X^*_{\alpha, S}$
   (`Papers.arxiv_2208_08505.deltaZeroPowerSeriesSet`).
2. **$\Delta_0$-revolving IFS ($T^*_{\alpha, S}$) and Corollary 4.3**:
   `Papers.arxiv_2208_08505.deltaZeroBranchConsts`, `Papers.arxiv_2208_08505.deltaZeroIFS`, and
   `Papers.arxiv_2208_08505.deltaZeroAttractor` specialize
   `Papers.arxiv_2208_08505.revolvingBranchIFS` and
   `Papers.arxiv_2208_08505.revolvingAttractor` to $c_0 = 0$ and $c_k = \alpha$ for $k \neq 0$.
   The bridge lemma `Papers.arxiv_2208_08505.deltaZeroPowerSeriesSet_eq_revolvingPowerSeriesSet`
   identifies $X^*_{\alpha, S} = X_{\alpha, S}$ for $m \ge 2$, yielding Corollary 4.3
   (`Papers.arxiv_2208_08505.deltaZeroPowerSeriesSet_eq_iUnion_attractor`), while
   `Papers.arxiv_2208_08505.not_deltaZeroPowerSeriesSet_eq_iUnion_attractor_fin_one` proves
   sharpness of $m \ge 2$.
3. **Remark 4.4 (coding map, non-parametrizability, non-uniqueness, and concrete witness)**:
   `Papers.arxiv_2208_08505.codingToDeltaZeroSeq`,
   `Papers.arxiv_2208_08505.codingToDeltaZeroSeq_mem`,
   `Papers.arxiv_2208_08505.codingToDeltaZeroSeq_recurrence`, and
   `Papers.arxiv_2208_08505.deltaZeroPowerSeries_codingToDeltaZeroSeq_eq` formalize the map from
   symbolic codings $x : \mathbb{N} \to \mathrm{Fin}\,m$ to $W^{\Delta_0}$, its piecewise
   recurrence, and the coding series identity `\eqref{eq:T_aS}`.
   `Papers.arxiv_2208_08505.exists_not_deltaZeroPowerSeriesSet_eq` exhibits a concrete IFS with
   $c_0 = 0$ whose rotated-attractor union is not equal to $X^*_{\alpha, S}$,
   `Papers.arxiv_2208_08505.exists_distinct_coding_same_codingToDeltaZeroSeq` and
   `Papers.arxiv_2208_08505.exists_distinct_series_same_codingToDeltaZeroSeq` prove non-uniqueness
   of $(x_n)$ and distinct attractor series values (`1 ≠ Complex.I`) on eventually-zero sequences
   for `Papers.arxiv_2208_08505.example27Angles`, and
   `Papers.arxiv_2208_08505.example27_deltaZero_witness` instantiates Corollary 4.3 on
   `Papers.arxiv_2208_08505.example27Angles` and $\alpha = 1 / 2$.

## Main declarations

- `Papers.arxiv_2208_08505.deltaZeroPowerSeries` (`_def`, `_apply`),
  `Papers.arxiv_2208_08505.summable_deltaZeroPowerSeries`,
  `Papers.arxiv_2208_08505.norm_deltaZeroPowerSeries_le`,
  `Papers.arxiv_2208_08505.deltaZeroPowerSeriesSet` (`_def`),
  `Papers.arxiv_2208_08505.mem_deltaZeroPowerSeriesSet_iff`
- `Papers.arxiv_2208_08505.deltaZeroBranchConsts` (`_def`, `_zero`, `_ne_zero`),
  `Papers.arxiv_2208_08505.deltaZeroIFS` (`_def`, `_apply`, `_zero`, `_ne_zero`),
  `Papers.arxiv_2208_08505.deltaZeroAttractor` (`_def`)
- `Papers.arxiv_2208_08505.deltaZeroPowerSeriesSet_eq_revolvingPowerSeriesSet`,
  `Papers.arxiv_2208_08505.deltaZeroPowerSeriesSet_eq_iUnion_attractor`,
  `Papers.arxiv_2208_08505.not_deltaZeroPowerSeriesSet_eq_iUnion_attractor_fin_one`
- `Papers.arxiv_2208_08505.codingToDeltaZeroSeq` (`_def`, `_apply`, `_recurrence`, `_mem`),
  `Papers.arxiv_2208_08505.deltaZeroPowerSeries_codingToDeltaZeroSeq_eq`
- `Papers.arxiv_2208_08505.exists_not_deltaZeroPowerSeriesSet_eq`,
  `Papers.arxiv_2208_08505.exists_distinct_coding_same_codingToDeltaZeroSeq`,
  `Papers.arxiv_2208_08505.exists_distinct_series_same_codingToDeltaZeroSeq`,
  `Papers.arxiv_2208_08505.example27_deltaZero_witness`

## Source correspondence

- `8-16-2022-delta-revolving.tex` (`arXiv:2208.08505v1`):
  - Section 1 (line 157): hypothesis $m \ge 2$ for the revolving-branch IFS.
  - Section 4 (`\label{remark}`, lines 515–516): $\Delta_0$-revolving power series set
    $X^*_{\alpha, S}$: `Papers.arxiv_2208_08505.deltaZeroPowerSeries`,
    `Papers.arxiv_2208_08505.summable_deltaZeroPowerSeries`,
    `Papers.arxiv_2208_08505.deltaZeroPowerSeriesSet`.
  - Section 4 (lines 519–531, Corollary 4.3): specialized IFS $T^*_{\alpha, S}$ and union
    identity $X^*_{\alpha, S} = \bigcup_{\gamma \in \Delta} \gamma \cdot T^*_{\alpha, S}$:
    `Papers.arxiv_2208_08505.deltaZeroBranchConsts`,
    `Papers.arxiv_2208_08505.deltaZeroIFS`, `Papers.arxiv_2208_08505.deltaZeroAttractor`,
    `Papers.arxiv_2208_08505.deltaZeroPowerSeriesSet_eq_revolvingPowerSeriesSet`,
    `Papers.arxiv_2208_08505.deltaZeroPowerSeriesSet_eq_iUnion_attractor`,
    `Papers.arxiv_2208_08505.not_deltaZeroPowerSeriesSet_eq_iUnion_attractor_fin_one`.
  - Section 4 (lines 533–562, Remark 4.4): coding map into $W^{\Delta_0}$, piecewise recurrence,
    coding series identity `\eqref{eq:T_aS}`, non-parametrizability for general $c_k$, and
    non-uniqueness on eventually-zero sequences:
    `Papers.arxiv_2208_08505.codingToDeltaZeroSeq`,
    `Papers.arxiv_2208_08505.codingToDeltaZeroSeq_recurrence`,
    `Papers.arxiv_2208_08505.codingToDeltaZeroSeq_mem`,
    `Papers.arxiv_2208_08505.deltaZeroPowerSeries_codingToDeltaZeroSeq_eq`,
    `Papers.arxiv_2208_08505.exists_not_deltaZeroPowerSeriesSet_eq`,
    `Papers.arxiv_2208_08505.exists_distinct_coding_same_codingToDeltaZeroSeq`,
    `Papers.arxiv_2208_08505.exists_distinct_series_same_codingToDeltaZeroSeq`,
    `Papers.arxiv_2208_08505.example27_deltaZero_witness`.

## Formalization notes

- Corollary 4.3 requires $m \ge 2$ (`hm : 2 ≤ m`), matching the paper's Section 1 assumption
  $m \ge 2$ and the branch list $k = 1, \dots, m - 1$ in Corollary 4.3. Theorem
  `Papers.arxiv_2208_08505.not_deltaZeroPowerSeriesSet_eq_iUnion_attractor_fin_one`
  verifies that $m \ge 2$ is sharp and fails at $m = 1$.
- Sequences are $0$-indexed (`n : ℕ`), so the source series $\sum_{n = 1}^{\infty} \delta_n
  \alpha^n$ corresponds to $\sum_{n = 0}^{\infty} \delta_n \alpha^{n + 1}$.
- `Papers.arxiv_2208_08505.deltaZeroPowerSeries_codingToDeltaZeroSeq_eq` records the series
  identity from Remark 4.4 identifying `deltaZeroPowerSeries α (codingToDeltaZeroSeq θ x)` with
  the coding series `\eqref{eq:T_aS}` for `c 0 = 0` and `c k = α` (`k ≠ 0`).
-/

public section

namespace Papers.arxiv_2208_08505

section DeltaZeroPowerSeries

/-- The $\Delta_0$-revolving power series $\sum_{n = 0}^{\infty} \delta_n \alpha^{n + 1}$
associated to a complex base `α` and a sequence `δ : ℕ → ℂ`. -/
noncomputable def deltaZeroPowerSeries (α : ℂ) (δ : ℕ → ℂ) : ℂ :=
  ∑' n : ℕ, δ n * α ^ (n + 1)

/-- Definitional unfolding of `Papers.arxiv_2208_08505.deltaZeroPowerSeries`. -/
lemma deltaZeroPowerSeries_def (α : ℂ) :
    deltaZeroPowerSeries α = fun δ ↦ ∑' n : ℕ, δ n * α ^ (n + 1) := by
  ext δ
  exact deltaZeroPowerSeries.eq_1 α δ

/-- Pointwise evaluation of `Papers.arxiv_2208_08505.deltaZeroPowerSeries`. -/
lemma deltaZeroPowerSeries_apply (α : ℂ) (δ : ℕ → ℂ) :
    deltaZeroPowerSeries α δ = ∑' n : ℕ, δ n * α ^ (n + 1) :=
  deltaZeroPowerSeries.eq_1 α δ

/-- When `‖α‖ < 1` and `δ` is a $\Delta_0$-revolving sequence, the series defining
`Papers.arxiv_2208_08505.deltaZeroPowerSeries α δ` is summable. -/
theorem summable_deltaZeroPowerSeries {m : ℕ} {α : ℂ} (hα : ‖α‖ < 1) {θ : Fin m → ℝ}
    {δ : ℕ → ℂ} (hδ : IsDeltaZeroRevolvingSeq θ δ) :
    Summable (fun n : ℕ ↦ δ n * α ^ (n + 1)) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg α) hα).mul_left ‖α‖) fun n ↦ ?_
  have hδn : ‖δ n‖ ≤ 1 := norm_le_one_of_mem_deltaZeroGroup (hδ.mem_deltaZeroGroup n)
  rw [norm_mul, norm_pow, pow_succ', ← mul_assoc]
  calc
    ‖δ n‖ * ‖α‖ * ‖α‖ ^ n ≤ 1 * ‖α‖ * ‖α‖ ^ n := by
      gcongr
    _ = ‖α‖ * ‖α‖ ^ n := by rw [one_mul]

/-- When `‖α‖ < 1` and `δ` is a $\Delta_0$-revolving sequence,
`‖deltaZeroPowerSeries α δ‖ ≤ ‖α‖ / (1 - ‖α‖)`. -/
theorem norm_deltaZeroPowerSeries_le {m : ℕ} {α : ℂ} (hα : ‖α‖ < 1) {θ : Fin m → ℝ}
    {δ : ℕ → ℂ} (hδ : IsDeltaZeroRevolvingSeq θ δ) :
    ‖deltaZeroPowerSeries α δ‖ ≤ ‖α‖ / (1 - ‖α‖) := by
  have hgeom : Summable (fun n : ℕ ↦ ‖α‖ * ‖α‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg α) hα).mul_left ‖α‖
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖δ n * α ^ (n + 1)‖) :=
    (summable_deltaZeroPowerSeries hα hδ).norm
  have hle : ∀ n : ℕ, ‖δ n * α ^ (n + 1)‖ ≤ ‖α‖ * ‖α‖ ^ n := by
    intro n
    have hδn : ‖δ n‖ ≤ 1 := norm_le_one_of_mem_deltaZeroGroup (hδ.mem_deltaZeroGroup n)
    rw [norm_mul, norm_pow, pow_succ', ← mul_assoc]
    calc
      ‖δ n‖ * ‖α‖ * ‖α‖ ^ n ≤ 1 * ‖α‖ * ‖α‖ ^ n := by gcongr
      _ = ‖α‖ * ‖α‖ ^ n := by rw [one_mul]
  calc
    ‖deltaZeroPowerSeries α δ‖ = ‖∑' n : ℕ, δ n * α ^ (n + 1)‖ := by
      rw [deltaZeroPowerSeries_apply]
    _ ≤ ∑' n : ℕ, ‖δ n * α ^ (n + 1)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ‖α‖ * ‖α‖ ^ n := hnorm_sum.tsum_le_tsum hle hgeom
    _ = ‖α‖ * ∑' n : ℕ, ‖α‖ ^ n := tsum_mul_left
    _ = ‖α‖ * (1 - ‖α‖)⁻¹ := by
      rw [tsum_geometric_of_lt_one (norm_nonneg α) hα]
    _ = ‖α‖ / (1 - ‖α‖) := by rw [div_eq_mul_inv]

/-- The $\Delta_0$-revolving power series set $X^*_{\alpha, S}$ consisting of all values
`Papers.arxiv_2208_08505.deltaZeroPowerSeries α δ` for `δ ∈ deltaZeroRevolvingSeqs θ`. -/
noncomputable def deltaZeroPowerSeriesSet {m : ℕ} (α : ℂ) (θ : Fin m → ℝ) : Set ℂ :=
  { z : ℂ | ∃ δ ∈ deltaZeroRevolvingSeqs θ, z = deltaZeroPowerSeries α δ }

/-- Definitional unfolding of `Papers.arxiv_2208_08505.deltaZeroPowerSeriesSet`. -/
lemma deltaZeroPowerSeriesSet_def {m : ℕ} (α : ℂ) (θ : Fin m → ℝ) :
    deltaZeroPowerSeriesSet α θ =
      { z : ℂ | ∃ δ ∈ deltaZeroRevolvingSeqs θ, z = deltaZeroPowerSeries α δ } :=
  deltaZeroPowerSeriesSet.eq_1 α θ

/-- Membership characterization for `Papers.arxiv_2208_08505.deltaZeroPowerSeriesSet`. -/
@[simp, grind =]
theorem mem_deltaZeroPowerSeriesSet_iff {m : ℕ} {α : ℂ} {θ : Fin m → ℝ} {z : ℂ} :
    z ∈ deltaZeroPowerSeriesSet α θ ↔
      ∃ δ ∈ deltaZeroRevolvingSeqs θ, z = deltaZeroPowerSeries α δ := by
  rw [deltaZeroPowerSeriesSet_def]
  rfl

end DeltaZeroPowerSeries

section DeltaZeroIFS

/-- The branch translation constants for the $\Delta_0$-revolving IFS: `0` on branch `0` and `α`
on every nonzero branch `k ≠ 0`. -/
def deltaZeroBranchConsts {m : ℕ} [NeZero m] (α : ℂ) : Fin m → ℂ :=
  fun k ↦ if k = 0 then 0 else α

/-- Definitional unfolding of `Papers.arxiv_2208_08505.deltaZeroBranchConsts`. -/
lemma deltaZeroBranchConsts_def {m : ℕ} [NeZero m] (α : ℂ) :
    deltaZeroBranchConsts α = fun k : Fin m ↦ if k = 0 then 0 else α := by
  ext k
  exact deltaZeroBranchConsts.eq_1 α k

/-- On branch `0`, `Papers.arxiv_2208_08505.deltaZeroBranchConsts α` evaluates to `0`. -/
@[simp, grind =]
theorem deltaZeroBranchConsts_zero {m : ℕ} [NeZero m] (α : ℂ) :
    deltaZeroBranchConsts α (0 : Fin m) = 0 := by
  simp [deltaZeroBranchConsts_def]

/-- On every nonzero branch `k ≠ 0`, `Papers.arxiv_2208_08505.deltaZeroBranchConsts α`
evaluates to `α`. -/
theorem deltaZeroBranchConsts_ne_zero {m : ℕ} [NeZero m] (α : ℂ) {k : Fin m} (hk : k ≠ 0) :
    deltaZeroBranchConsts α k = α := by
  simp [deltaZeroBranchConsts_def, hk]

/-- The $\Delta_0$-revolving iterated function system on $\mathbb{C}$ with zeroth branch
$\psi_0(z) = \alpha z$ (when $\theta_0 = 0$) and nonzero branches
$\psi_k(z) = (\alpha e^{i \theta_k}) z + \alpha$. -/
noncomputable def deltaZeroIFS {m : ℕ} [NeZero m] (α : ℂ) (θ : Fin m → ℝ) : Fin m → ℂ → ℂ :=
  revolvingBranchIFS α θ (deltaZeroBranchConsts α)

/-- Definitional unfolding of `Papers.arxiv_2208_08505.deltaZeroIFS`. -/
lemma deltaZeroIFS_def {m : ℕ} [NeZero m] (α : ℂ) (θ : Fin m → ℝ) :
    deltaZeroIFS α θ = revolvingBranchIFS α θ (deltaZeroBranchConsts α) :=
  deltaZeroIFS.eq_1 α θ

/-- Pointwise evaluation of `Papers.arxiv_2208_08505.deltaZeroIFS`. -/
@[simp, grind =]
lemma deltaZeroIFS_apply {m : ℕ} [NeZero m] (α : ℂ) (θ : Fin m → ℝ) (k : Fin m) (z : ℂ) :
    deltaZeroIFS α θ k z =
      α * Complex.exp ((θ k : ℂ) * Complex.I) * z + deltaZeroBranchConsts α k := by
  rw [deltaZeroIFS_def, revolvingBranchIFS_apply]

/-- When `θ 0 = 0`, the zeroth branch of `Papers.arxiv_2208_08505.deltaZeroIFS` is
$\psi_0(z) = \alpha z$. -/
theorem deltaZeroIFS_zero {m : ℕ} [NeZero m] (α : ℂ) {θ : Fin m → ℝ} (h0 : θ 0 = 0) (z : ℂ) :
    deltaZeroIFS α θ 0 z = α * z := by
  rw [deltaZeroIFS_def, revolvingBranchIFS_zero α h0, deltaZeroBranchConsts_zero, add_zero]

/-- On every nonzero branch `k ≠ 0`, `Papers.arxiv_2208_08505.deltaZeroIFS` is
$\psi_k(z) = (\alpha e^{i \theta_k}) z + \alpha$. -/
theorem deltaZeroIFS_ne_zero {m : ℕ} [NeZero m] (α : ℂ) (θ : Fin m → ℝ) {k : Fin m} (hk : k ≠ 0)
    (z : ℂ) :
    deltaZeroIFS α θ k z = α * Complex.exp ((θ k : ℂ) * Complex.I) * z + α := by
  rw [deltaZeroIFS_apply, deltaZeroBranchConsts_ne_zero α hk]

/-- The unique nonempty compact attractor $T^*_{\alpha, S} \subseteq \mathbb{C}$ generated by
`Papers.arxiv_2208_08505.deltaZeroIFS α θ` when $m \ge 1$ and `‖α‖ < 1`. -/
noncomputable def deltaZeroAttractor {m : ℕ} [NeZero m] {α : ℂ} (hα : ‖α‖ < 1)
    (θ : Fin m → ℝ) : TopologicalSpace.NonemptyCompacts ℂ :=
  revolvingAttractor hα θ (deltaZeroBranchConsts α)

/-- Definitional unfolding of `Papers.arxiv_2208_08505.deltaZeroAttractor`. -/
lemma deltaZeroAttractor_def {m : ℕ} [NeZero m] {α : ℂ} (hα : ‖α‖ < 1) (θ : Fin m → ℝ) :
    deltaZeroAttractor hα θ = revolvingAttractor hα θ (deltaZeroBranchConsts α) :=
  deltaZeroAttractor.eq_1 hα θ

end DeltaZeroIFS

section Corollary43

private lemma deltaRevolving_to_deltaZero {m : ℕ} [NeZero m] {θ : Fin m → ℝ}
    (hθ : IsGeneratorSet θ) (α : ℂ) {γ : ℕ → ℂ} (hγ : IsDeltaRevolvingSeq θ γ) :
    ∃ δ ∈ deltaZeroRevolvingSeqs θ,
      revolvingPowerSeries α θ (deltaZeroBranchConsts α) γ = deltaZeroPowerSeries α δ := by
  classical
  have hθ0 : θ 0 = 0 := hθ.theta_zero
  let δ : ℕ → ℂ := fun n ↦ if γ (n + 1) = γ n then 0 else γ n
  have hδ_mem : ∀ n : ℕ, δ n ∈ deltaZeroGroup θ := by
    intro n
    dsimp only [δ]
    split_ifs
    · exact zero_mem_deltaZeroGroup θ
    · exact mem_deltaZeroGroup_of_mem_revolvingGroup (hγ.mem_revolvingGroup n)
  have hδ_dzrc : IsDeltaZeroRevolvingSeq θ δ := by
    rw [isDeltaZeroRevolvingSeq_iff]
    refine ⟨hδ_mem 0, fun n ↦ ⟨fun _ ↦ hδ_mem (n + 1), fun hex ↦ ?_⟩⟩
    by_cases hstep : γ (n + 2) = γ (n + 1)
    · exact .inl (by simp [δ, hstep])
    · right
      set j₀ : ℕ := lastNonzero δ n
      have hj₀_le : j₀ ≤ n := lastNonzero_le δ n
      have hj₀_ne : δ j₀ ≠ 0 := apply_lastNonzero_ne_zero hex
      have hγj₀_ne : γ (j₀ + 1) ≠ γ j₀ := by
        intro heq
        exact hj₀_ne (by simp [δ, heq])
      have hδj₀_eq : δ j₀ = γ j₀ := by
        simp [δ, hγj₀_ne]
      have hconst : ∀ t : ℕ, j₀ + 1 ≤ t → t ≤ n + 1 → γ t = γ (j₀ + 1) := by
        intro t ht1 ht2
        induction t with
        | zero => omega
        | succ t ih =>
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ht1) with rfl | hlt
          · rfl
          · have ht_le : t ≤ n := Nat.lt_succ_iff.mp ht2
            have hδt : δ t = 0 := eq_zero_of_lastNonzero_lt ht_le hlt
            have hγt : γ (t + 1) = γ t := by
              by_contra hne
              have : δ t = γ t := by simp [δ, hne]
              exact hγ.ne_zero t (this.symm.trans hδt)
            exact hγt.trans (ih hlt (Nat.le_trans ht_le (Nat.le_succ n)))
      have hγn1 : γ (n + 1) = γ (j₀ + 1) := hconst (n + 1) (Nat.succ_le_succ hj₀_le) le_rfl
      obtain ⟨k, hk⟩ := ((isDeltaRevolvingSeq_iff θ γ).mp hγ).2 j₀
      have hθk_ne : θ k ≠ 0 := by
        intro hθk
        apply hγj₀_ne
        simpa [hθk] using hk
      refine ⟨k, hθk_ne, ?_⟩
      have hδn1 : δ (n + 1) = γ (n + 1) := by simp [δ, hstep]
      rw [hδn1, hγn1, hk, hδj₀_eq]
  refine ⟨δ, mem_deltaZeroRevolvingSeqs_iff.mpr hδ_dzrc, ?_⟩
  rw [revolvingPowerSeries_apply, deltaZeroPowerSeries_apply]
  refine tsum_congr fun n ↦ ?_
  by_cases hstep : γ (n + 1) = γ n
  · have hstep0 : γ (n + 1) = γ n * Complex.exp ((θ 0 : ℂ) * Complex.I) := by
      simp [hstep, hθ0]
    rw [constSeq_eq_of_eq hθ (deltaZeroBranchConsts α) (hγ.ne_zero n) hstep0,
      deltaZeroBranchConsts_zero]
    simp [δ, hstep]
  · obtain ⟨k, hk⟩ := ((isDeltaRevolvingSeq_iff θ γ).mp hγ).2 n
    have hk_ne : k ≠ 0 := by
      intro hk0
      subst hk0
      apply hstep
      simpa [hθ0] using hk
    rw [constSeq_eq_of_eq hθ (deltaZeroBranchConsts α) (hγ.ne_zero n) hk,
      deltaZeroBranchConsts_ne_zero α hk_ne]
    simp only [δ, hstep, ↓reduceIte, pow_succ]
    ring

private lemma deltaZero_to_deltaRevolving {m : ℕ} [NeZero m] (hm : 2 ≤ m) {θ : Fin m → ℝ}
    (hθ : IsGeneratorSet θ) (α : ℂ) {δ : ℕ → ℂ} (hδ : IsDeltaZeroRevolvingSeq θ δ) :
    ∃ γ ∈ deltaRevolvingSeqs θ,
      deltaZeroPowerSeries α δ = revolvingPowerSeries α θ (deltaZeroBranchConsts α) γ := by
  classical
  have hθ0 : θ 0 = 0 := hθ.theta_zero
  by_cases hall : ∀ n : ℕ, δ n = 0
  · let γ : ℕ → ℂ := fun _ ↦ 1
    have hγ_step : ∀ n : ℕ, γ (n + 1) = γ n * Complex.exp ((θ 0 : ℂ) * Complex.I) := by
      intro n
      simp [γ, hθ0]
    have hγ : IsDeltaRevolvingSeq θ γ := by
      rw [isDeltaRevolvingSeq_iff]
      exact ⟨one_mem_revolvingGroup θ, fun n ↦ ⟨0, hγ_step n⟩⟩
    refine ⟨γ, mem_deltaRevolvingSeqs_iff.mpr hγ, ?_⟩
    rw [deltaZeroPowerSeries_apply, revolvingPowerSeries_apply]
    refine tsum_congr fun n ↦ ?_
    rw [constSeq_eq_of_eq hθ (deltaZeroBranchConsts α) (hγ.ne_zero n) (hγ_step n),
      deltaZeroBranchConsts_zero, hall n]
    simp
  · push Not at hall
    let k₁ : Fin m := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm⟩
    have hk₁_ne : k₁ ≠ 0 := fun h0 ↦ Nat.one_ne_zero (congrArg Fin.val h0)
    let γ : ℕ → ℂ := fun n ↦
      if h : ∃ j, n ≤ j ∧ δ j ≠ 0 then
        δ (Nat.find h)
      else
        δ (lastNonzero δ n) * Complex.exp ((θ k₁ : ℂ) * Complex.I)
    have hγ0_mem : γ 0 ∈ revolvingGroup θ := by
      obtain ⟨j₀, hj₀⟩ := hall
      have h0 : ∃ j, 0 ≤ j ∧ δ j ≠ 0 := ⟨j₀, Nat.zero_le j₀, hj₀⟩
      have hval : γ 0 = δ (Nat.find h0) := by simp only [γ, h0, ↓reduceDIte]
      have hne : δ (Nat.find h0) ≠ 0 := (Nat.find_spec h0).2
      rcases mem_deltaZeroGroup_iff.mp (hδ.mem_deltaZeroGroup (Nat.find h0)) with hzero | hgrp
      · exact absurd hzero hne
      · rwa [hval]
    have hstep_and_term : ∀ n : ℕ,
        (∃ k : Fin m, γ (n + 1) = γ n * Complex.exp ((θ k : ℂ) * Complex.I) ∧
          (δ n = 0 → k = 0) ∧ (δ n ≠ 0 → k ≠ 0 ∧ γ n = δ n)) := by
      intro n
      by_cases hδn : δ n = 0
      · refine ⟨0, ?_, fun _ ↦ rfl, fun hne ↦ absurd hδn hne⟩
        have heq : γ (n + 1) = γ n := by
          have hiff : ∀ j : ℕ, (n ≤ j ∧ δ j ≠ 0) ↔ (n + 1 ≤ j ∧ δ j ≠ 0) := fun j ↦
            ⟨fun ⟨hle, hj⟩ ↦ ⟨lt_of_le_of_ne hle (fun h ↦ hj (h ▸ hδn)), hj⟩,
              fun ⟨hle, hj⟩ ↦ ⟨Nat.le_trans (Nat.le_succ n) hle, hj⟩⟩
          by_cases h : ∃ j, n ≤ j ∧ δ j ≠ 0
          · have h' : ∃ j, n + 1 ≤ j ∧ δ j ≠ 0 :=
              let ⟨j, hj⟩ := h; ⟨j, (hiff j).mp hj⟩
            have hfind : Nat.find h' = Nat.find h :=
              le_antisymm (Nat.find_min' h' ((hiff _).mp (Nat.find_spec h)))
                (Nat.find_min' h ((hiff _).mpr (Nat.find_spec h')))
            simp only [γ, h, h', ↓reduceDIte, hfind]
          · have h' : ¬ ∃ j, n + 1 ≤ j ∧ δ j ≠ 0 := fun ⟨j, hj⟩ ↦ h ⟨j, (hiff j).mpr hj⟩
            have hδn1 : δ (n + 1) = 0 := by_contra fun hne ↦ h' ⟨n + 1, le_rfl, hne⟩
            simp only [γ, h, h', ↓reduceDIte, lastNonzero_succ_of_eq_zero hδn1]
        simp [heq, hθ0]
      · have hn_ex : ∃ j, n ≤ j ∧ δ j ≠ 0 := ⟨n, le_rfl, hδn⟩
        have hγn : γ n = δ n := by
          simp only [γ, hn_ex, ↓reduceDIte,
            le_antisymm (Nat.find_min' hn_ex ⟨le_rfl, hδn⟩) (Nat.find_spec hn_ex).1]
        by_cases h' : ∃ j, n + 1 ≤ j ∧ δ j ≠ 0
        · set n' : ℕ := Nat.find h'
          have hn'_spec : n + 1 ≤ n' ∧ δ n' ≠ 0 := Nat.find_spec h'
          have hn'_pos : 0 < n' := Nat.lt_of_lt_of_le (Nat.succ_pos n) hn'_spec.1
          set r : ℕ := n' - 1
          have hr_succ : r + 1 = n' := Nat.sub_add_cancel hn'_pos
          have hn_le_r : n ≤ r := Nat.le_sub_of_add_le hn'_spec.1
          have hlast_eq : lastNonzero δ r = n := by
            refine le_antisymm ?_
              (by_contra fun hlt ↦ hδn (eq_zero_of_lastNonzero_lt hn_le_r (not_le.mp hlt)))
            by_contra hgt
            have hlt_n' : lastNonzero δ r < n' := by
              have hle_r : lastNonzero δ r ≤ r := lastNonzero_le δ r
              omega
            exact Nat.find_min h' hlt_n' ⟨not_le.mp hgt, apply_lastNonzero_ne_zero ⟨n, hn_le_r,
              hδn⟩⟩
          have hdzrc_r := (((isDeltaZeroRevolvingSeq_iff θ δ).mp hδ).2 r).2 ⟨n, hn_le_r, hδn⟩
          rcases hdzrc_r with hzero | ⟨k, hθk_ne, hk_eq⟩
          · rw [hr_succ] at hzero
            exact absurd hzero hn'_spec.2
          · rw [hr_succ, hlast_eq] at hk_eq
            have hk_ne : k ≠ 0 := (hθ.theta_ne_zero_iff k).mp hθk_ne
            have hγn1 : γ (n + 1) = δ n' := by simp only [γ, h', ↓reduceDIte, n']
            refine ⟨k, ?_, fun h0 ↦ absurd h0 hδn, fun _ ↦ ⟨hk_ne, hγn⟩⟩
            rw [hγn1, hγn, hk_eq]
        · have hδn1 : δ (n + 1) = 0 := by_contra fun hne ↦ h' ⟨n + 1, le_rfl, hne⟩
          have hγn1 : γ (n + 1) = δ n * Complex.exp ((θ k₁ : ℂ) * Complex.I) := by
            simp only [γ, h', ↓reduceDIte, lastNonzero_succ_of_eq_zero hδn1,
              lastNonzero_eq_self hδn]
          refine ⟨k₁, ?_, fun h0 ↦ absurd h0 hδn, fun _ ↦ ⟨hk₁_ne, hγn⟩⟩
          rw [hγn1, hγn]
    have hγ : IsDeltaRevolvingSeq θ γ := by
      rw [isDeltaRevolvingSeq_iff]
      exact ⟨hγ0_mem, fun n ↦ let ⟨k, hk, _⟩ := hstep_and_term n; ⟨k, hk⟩⟩
    refine ⟨γ, mem_deltaRevolvingSeqs_iff.mpr hγ, ?_⟩
    rw [deltaZeroPowerSeries_apply, revolvingPowerSeries_apply]
    refine tsum_congr fun n ↦ ?_
    obtain ⟨k, hk_step, hk0, hkne⟩ := hstep_and_term n
    rw [constSeq_eq_of_eq hθ (deltaZeroBranchConsts α) (hγ.ne_zero n) hk_step]
    by_cases hδn : δ n = 0
    · rw [hk0 hδn, deltaZeroBranchConsts_zero, hδn]
      simp
    · obtain ⟨hk_ne, hγn⟩ := hkne hδn
      rw [deltaZeroBranchConsts_ne_zero α hk_ne, hγn, pow_succ]
      ring

/-- Bridge theorem identifying the $\Delta_0$-revolving power series set $X^*_{\alpha, S}$ with
the $\Delta$-revolving power series set $X_{\alpha, S}$ for `deltaZeroBranchConsts α` whenever
$m \ge 2$ and `θ` is a generator set. -/
theorem deltaZeroPowerSeriesSet_eq_revolvingPowerSeriesSet {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {θ : Fin m → ℝ} (hθ : IsGeneratorSet θ) (α : ℂ) :
    deltaZeroPowerSeriesSet α θ = revolvingPowerSeriesSet α θ (deltaZeroBranchConsts α) := by
  ext z
  simp only [mem_deltaZeroPowerSeriesSet_iff, mem_revolvingPowerSeriesSet_iff]
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    obtain ⟨γ, hγ, heq⟩ :=
      deltaZero_to_deltaRevolving hm hθ α (mem_deltaZeroRevolvingSeqs_iff.mp hδ)
    exact ⟨γ, hγ, heq⟩
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨δ, hδ, heq⟩ :=
      deltaRevolving_to_deltaZero hθ α (mem_deltaRevolvingSeqs_iff.mp hγ)
    exact ⟨δ, hδ, heq⟩

/-- For a generator set `θ : Fin m → ℝ` with $m \ge 2$ and `‖α‖ < 1`, the $\Delta_0$-revolving
power series set $X^*_{\alpha, S}$ is the union of $|\Delta|$ rotated copies of the self-similar
attractor $T^*_{\alpha, S}$:
$X^*_{\alpha, S} = \bigcup_{\gamma \in \Delta} \gamma \cdot T^*_{\alpha, S}$. -/
theorem deltaZeroPowerSeriesSet_eq_iUnion_attractor {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {θ : Fin m → ℝ} (hθ : IsGeneratorSet θ) {α : ℂ} (hα : ‖α‖ < 1) :
    deltaZeroPowerSeriesSet α θ =
      ⋃ γ ∈ revolvingGroup θ, (fun z ↦ γ * z) '' (deltaZeroAttractor hα θ : Set ℂ) := by
  rw [deltaZeroPowerSeriesSet_eq_revolvingPowerSeriesSet hm hθ α, deltaZeroAttractor_def,
    revolvingPowerSeriesSet_eq_iUnion_revolvingAttractor hθ hα (deltaZeroBranchConsts α)]

private lemma mem_deltaZeroPowerSeriesSet_self {m : ℕ} (θ : Fin m → ℝ) (α : ℂ) :
    α ∈ deltaZeroPowerSeriesSet α θ := by
  let δ : ℕ → ℂ := fun n ↦ if n = 0 then 1 else 0
  have hδ : IsDeltaZeroRevolvingSeq θ δ := by
    rw [isDeltaZeroRevolvingSeq_iff]
    refine ⟨mem_deltaZeroGroup_of_mem_revolvingGroup (one_mem_revolvingGroup θ), fun n ↦ ?_⟩
    exact ⟨fun _ ↦ by simp [δ], fun _ ↦ .inl (by simp [δ])⟩
  refine mem_deltaZeroPowerSeriesSet_iff.mpr ⟨δ, mem_deltaZeroRevolvingSeqs_iff.mpr hδ, ?_⟩
  rw [deltaZeroPowerSeries_apply]
  have hterm : (fun n : ℕ ↦ δ n * α ^ (n + 1)) = fun n : ℕ ↦ if n = 0 then α else 0 := by
    ext n
    cases n <;> simp [δ]
  rw [hterm, tsum_ite_eq]

/-- Boundary sharpness at $m = 1$: the rotated-attractor union identity for
`deltaZeroPowerSeriesSet` fails for `m = 1`, `θ = ![0]`, and `α = 1 / 2`, because
`1 / 2 ∈ X*_{1/2, {0}}` whereas `T*_{1/2, {0}} = {0}`. -/
theorem not_deltaZeroPowerSeriesSet_eq_iUnion_attractor_fin_one :
    deltaZeroPowerSeriesSet (1 / 2 : ℂ) ![0] ≠
      ⋃ γ ∈ revolvingGroup ![0],
        (fun z ↦ γ * z) ''
          (deltaZeroAttractor (by norm_num : ‖(1 / 2 : ℂ)‖ < 1) ![0] : Set ℂ) := by
  intro heq
  have hmem : (1 / 2 : ℂ) ∈
      ⋃ γ ∈ revolvingGroup ![0],
        (fun z ↦ γ * z) ''
          (deltaZeroAttractor (by norm_num : ‖(1 / 2 : ℂ)‖ < 1) ![0] : Set ℂ) := by
    rw [← heq]
    exact mem_deltaZeroPowerSeriesSet_self ![0] (1 / 2 : ℂ)
  rcases Set.mem_iUnion₂.mp hmem with ⟨γ, _, w, hw, hγw⟩
  rw [deltaZeroAttractor_def, revolvingAttractor_eq_series_set] at hw
  obtain ⟨x, rfl⟩ := hw
  have hzero :
      (∑' n : ℕ, (1 / 2 : ℂ) ^ n * deltaZeroBranchConsts (1 / 2 : ℂ) (x n) *
        Complex.exp (∑ j ∈ Finset.range n, ((![0] (x j) : ℝ) : ℂ) * Complex.I)) = 0 := by
    have hterm :
        ∀ n : ℕ, (1 / 2 : ℂ) ^ n * deltaZeroBranchConsts (1 / 2 : ℂ) (x n) *
          Complex.exp (∑ j ∈ Finset.range n, ((![0] (x j) : ℝ) : ℂ) * Complex.I) = 0 :=
      fun n ↦ by simp [Fin.eq_zero (x n)]
    simp_rw [hterm, tsum_zero]
  dsimp only at hγw
  rw [hzero, mul_zero] at hγw
  norm_num at hγw

end Corollary43

section Remark44

/-- The coding map from symbolic sequences `x : ℕ → Fin m` to $\Delta_0$-revolving sequences
$\delta_n = \mathbf{1}_{x_n \neq 0} \exp(i \sum_{j < n} \theta_{x_j})$. -/
noncomputable def codingToDeltaZeroSeq {m : ℕ} [NeZero m] (θ : Fin m → ℝ)
    (x : ℕ → Fin m) (n : ℕ) : ℂ :=
  (if x n = 0 then (0 : ℂ) else 1) *
    Complex.exp (∑ j ∈ Finset.range n, (θ (x j) : ℂ) * Complex.I)

/-- Definitional unfolding of `Papers.arxiv_2208_08505.codingToDeltaZeroSeq`. -/
lemma codingToDeltaZeroSeq_def {m : ℕ} [NeZero m] (θ : Fin m → ℝ) (x : ℕ → Fin m) :
    codingToDeltaZeroSeq θ x = fun n ↦
      (if x n = 0 then (0 : ℂ) else 1) *
        Complex.exp (∑ j ∈ Finset.range n, (θ (x j) : ℂ) * Complex.I) := by
  ext n
  exact codingToDeltaZeroSeq.eq_1 θ x n

/-- Pointwise evaluation of `Papers.arxiv_2208_08505.codingToDeltaZeroSeq`. -/
lemma codingToDeltaZeroSeq_apply {m : ℕ} [NeZero m] (θ : Fin m → ℝ) (x : ℕ → Fin m) (n : ℕ) :
    codingToDeltaZeroSeq θ x n =
      (if x n = 0 then (0 : ℂ) else 1) *
        Complex.exp (∑ j ∈ Finset.range n, (θ (x j) : ℂ) * Complex.I) :=
  codingToDeltaZeroSeq.eq_1 θ x n

/-- Piecewise recurrence of `Papers.arxiv_2208_08505.codingToDeltaZeroSeq`: when `θ 0 = 0`,
`codingToDeltaZeroSeq θ x n` vanishes if `x n = 0`, equals `1` if `x n ≠ 0` and all earlier digits
vanish, and equals `codingToDeltaZeroSeq θ x j₀ * exp (i * θ (x j₀))` if `x n ≠ 0` and `j₀` is
the largest index strictly below `n` with `x j₀ ≠ 0`. -/
theorem codingToDeltaZeroSeq_recurrence {m : ℕ} [NeZero m] {θ : Fin m → ℝ} (h0 : θ 0 = 0)
    (x : ℕ → Fin m) (n : ℕ) :
    (x n = 0 → codingToDeltaZeroSeq θ x n = 0) ∧
    (x n ≠ 0 → (∀ j < n, x j = 0) → codingToDeltaZeroSeq θ x n = 1) ∧
    (x n ≠ 0 → ∀ j₀ < n, x j₀ ≠ 0 → (∀ j < n, x j ≠ 0 → j ≤ j₀) →
      codingToDeltaZeroSeq θ x n =
        codingToDeltaZeroSeq θ x j₀ * Complex.exp ((θ (x j₀) : ℂ) * Complex.I)) := by
  refine ⟨fun hxn ↦ ?_, fun hxn hprev ↦ ?_, fun hxn j₀ hj₀_lt hj₀_ne hj₀_max ↦ ?_⟩
  · simp [codingToDeltaZeroSeq_apply, hxn]
  · rw [codingToDeltaZeroSeq_apply]
    have hsum : (∑ j ∈ Finset.range n, (θ (x j) : ℂ) * Complex.I) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hprev j (Finset.mem_range.mp hj), h0]
      simp
    simp [hxn, hsum]
  · rw [codingToDeltaZeroSeq_apply, codingToDeltaZeroSeq_apply]
    have hsum :
        (∑ j ∈ Finset.range n, (θ (x j) : ℂ) * Complex.I) =
          (∑ j ∈ Finset.range j₀, (θ (x j) : ℂ) * Complex.I) + (θ (x j₀) : ℂ) * Complex.I := by
      rw [← Finset.sum_range_succ]
      refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hj₀_lt)) ?_).symm
      intro j hjn hj_not
      have hxj0 : x j = 0 := by
        by_contra hne
        have hle : j ≤ j₀ := hj₀_max j (Finset.mem_range.mp hjn) hne
        exact hj_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      rw [hxj0, h0]
      simp
    simp [hxn, hj₀_ne, hsum, Complex.exp_add]

/-- Every symbolic coding `x : ℕ → Fin m` maps under
`Papers.arxiv_2208_08505.codingToDeltaZeroSeq θ` into `deltaZeroRevolvingSeqs θ` when `θ` is a
generator set. -/
theorem codingToDeltaZeroSeq_mem {m : ℕ} [NeZero m] {θ : Fin m → ℝ} (hθ : IsGeneratorSet θ)
    (x : ℕ → Fin m) : codingToDeltaZeroSeq θ x ∈ deltaZeroRevolvingSeqs θ := by
  have hθ0 : θ 0 = 0 := hθ.theta_zero
  have hzero_iff : ∀ k : ℕ, codingToDeltaZeroSeq θ x k = 0 ↔ x k = 0 := by
    intro k
    rw [codingToDeltaZeroSeq_apply, mul_eq_zero]
    simp [Complex.exp_ne_zero]
  rw [mem_deltaZeroRevolvingSeqs_iff, isDeltaZeroRevolvingSeq_iff]
  refine ⟨?_, fun n ↦ ⟨fun hprev ↦ ?_, fun hex ↦ ?_⟩⟩
  · by_cases hx0 : x 0 = 0
    · rw [(codingToDeltaZeroSeq_recurrence hθ0 x 0).1 hx0]
      exact zero_mem_deltaZeroGroup θ
    · rw [(codingToDeltaZeroSeq_recurrence hθ0 x 0).2.1 hx0
        (fun j hj ↦ absurd hj (Nat.not_lt_zero j))]
      exact mem_deltaZeroGroup_of_mem_revolvingGroup (one_mem_revolvingGroup θ)
  · by_cases hxn : x (n + 1) = 0
    · rw [(codingToDeltaZeroSeq_recurrence hθ0 x (n + 1)).1 hxn]
      exact zero_mem_deltaZeroGroup θ
    · have hprev_x : ∀ j < n + 1, x j = 0 := fun j hj ↦
        (hzero_iff j).mp (hprev j (Nat.lt_succ_iff.mp hj))
      rw [(codingToDeltaZeroSeq_recurrence hθ0 x (n + 1)).2.1 hxn hprev_x]
      exact mem_deltaZeroGroup_of_mem_revolvingGroup (one_mem_revolvingGroup θ)
  · by_cases hxn : x (n + 1) = 0
    · exact .inl ((codingToDeltaZeroSeq_recurrence hθ0 x (n + 1)).1 hxn)
    · right
      set j₀ : ℕ := lastNonzero (codingToDeltaZeroSeq θ x) n
      have hj₀_lt : j₀ < n + 1 := Nat.lt_succ_of_le (lastNonzero_le _ n)
      have hj₀_ne : x j₀ ≠ 0 := by
        intro hxj0
        exact apply_lastNonzero_ne_zero hex ((hzero_iff j₀).mpr hxj0)
      have hj₀_max : ∀ j < n + 1, x j ≠ 0 → j ≤ j₀ := by
        intro j hj hxj
        by_contra hlt
        push Not at hlt
        exact hxj ((hzero_iff j).mp (eq_zero_of_lastNonzero_lt (Nat.lt_succ_iff.mp hj) hlt))
      refine ⟨x j₀, (hθ.theta_ne_zero_iff (x j₀)).mpr hj₀_ne, ?_⟩
      exact (codingToDeltaZeroSeq_recurrence hθ0 x (n + 1)).2.2 hxn j₀ hj₀_lt hj₀_ne hj₀_max

/-- Series identity from Remark 4.4: for `c 0 = 0` and `c k = α` (`k ≠ 0`), the coding series
`\eqref{eq:T_aS}` evaluates to `deltaZeroPowerSeries α (codingToDeltaZeroSeq θ x)`. -/
theorem deltaZeroPowerSeries_codingToDeltaZeroSeq_eq {m : ℕ} [NeZero m] (θ : Fin m → ℝ)
    (α : ℂ) (x : ℕ → Fin m) :
    deltaZeroPowerSeries α (codingToDeltaZeroSeq θ x) =
      ∑' n : ℕ, α ^ n * deltaZeroBranchConsts α (x n) *
        Complex.exp (∑ j ∈ Finset.range n, (θ (x j) : ℂ) * Complex.I) := by
  rw [deltaZeroPowerSeries_apply]
  refine tsum_congr fun n ↦ ?_
  rw [codingToDeltaZeroSeq_apply, deltaZeroBranchConsts_def]
  by_cases h : x n = 0
  · simp [h]
  · simp [h, pow_succ]
    ring

private lemma isGeneratorSet_zero_pi : IsGeneratorSet ![0, Real.pi] := by
  refine isGeneratorSet_of_mem_Ioc rfl ?_ ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;>
      simp_all [Real.pi_ne_zero, Real.pi_ne_zero.symm]
  · intro j
    fin_cases j <;> dsimp <;> rw [Set.mem_Ioc]
    · exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_nonneg⟩
    · exact ⟨by linarith [Real.pi_pos], le_rfl⟩
  · intro j hj
    fin_cases j <;> dsimp at hj ⊢
    · exact absurd rfl hj
    · rw [isRevolvingAngle_iff]
      refine ⟨⟨by linarith [Real.pi_pos], le_rfl⟩, Real.pi_ne_zero,
        1, 2, by decide, by decide, by decide, ?_⟩
      rw [abs_of_pos Real.pi_pos]
      push_cast
      ring

/-- Non-parametrizability counterexample: with `θ = ![0, π]`, `α = 1 / 2`, and `c = ![0, 2]` (so
`c 0 = 0`), the point `4 / 3` lies in the rotated-attractor union while every point of
`deltaZeroPowerSeriesSet α θ` has norm at most `1`, so the two sets are unequal. -/
theorem exists_not_deltaZeroPowerSeriesSet_eq :
    ∃ (θ : Fin 2 → ℝ) (α : ℂ) (hα : ‖α‖ < 1) (c : Fin 2 → ℂ),
      IsGeneratorSet θ ∧
        c 0 = 0 ∧
        (4 / 3 : ℂ) ∈
          ⋃ γ ∈ revolvingGroup θ, (fun z ↦ γ * z) '' (revolvingAttractor hα θ c : Set ℂ) ∧
        (∀ z ∈ deltaZeroPowerSeriesSet α θ, ‖z‖ ≤ 1) ∧
        (⋃ γ ∈ revolvingGroup θ, (fun z ↦ γ * z) '' (revolvingAttractor hα θ c : Set ℂ)) ≠
          deltaZeroPowerSeriesSet α θ := by
  let θ : Fin 2 → ℝ := ![0, Real.pi]
  let α : ℂ := (1 / 2 : ℂ)
  have hα : ‖α‖ < 1 := by norm_num [α]
  let c : Fin 2 → ℂ := ![0, 2]
  have hmem_attr : (4 / 3 : ℂ) ∈ (revolvingAttractor hα θ c : Set ℂ) := by
    rw [revolvingAttractor_eq_series_set]
    refine ⟨fun _ ↦ 1, ?_⟩
    have hexp_pi : Complex.exp ((θ 1 : ℂ) * Complex.I) = (-1 : ℂ) := by
      simp [θ, Complex.exp_pi_mul_I]
    have hterm : ∀ n : ℕ,
        α ^ n * c 1 * Complex.exp (∑ j ∈ Finset.range n, (θ 1 : ℂ) * Complex.I) =
          2 * (-1 / 2 : ℂ) ^ n := by
      intro n
      have hc1 : c 1 = 2 := rfl
      rw [hc1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Complex.exp_nat_mul, hexp_pi]
      dsimp [α]
      rw [mul_right_comm, ← mul_pow, mul_comm]
      norm_num
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num : ‖(-1 / 2 : ℂ)‖ < 1)]
    norm_num
  have hmem_union :
      (4 / 3 : ℂ) ∈
        ⋃ γ ∈ revolvingGroup θ, (fun z ↦ γ * z) '' (revolvingAttractor hα θ c : Set ℂ) :=
    Set.mem_iUnion₂.mpr ⟨1, one_mem_revolvingGroup θ, 4 / 3, hmem_attr, one_mul _⟩
  have hbound : ∀ z ∈ deltaZeroPowerSeriesSet α θ, ‖z‖ ≤ 1 := by
    intro z hz
    obtain ⟨δ, hδ, rfl⟩ := mem_deltaZeroPowerSeriesSet_iff.mp hz
    have hle := norm_deltaZeroPowerSeries_le hα (mem_deltaZeroRevolvingSeqs_iff.mp hδ)
    have hval : ‖α‖ / (1 - ‖α‖) = 1 := by norm_num [α]
    linarith
  have hne :
      (⋃ γ ∈ revolvingGroup θ, (fun z ↦ γ * z) '' (revolvingAttractor hα θ c : Set ℂ)) ≠
        deltaZeroPowerSeriesSet α θ := by
    intro heq
    have hle : ‖(4 / 3 : ℂ)‖ ≤ 1 := hbound (4 / 3 : ℂ) (heq ▸ hmem_union)
    norm_num at hle
  exact ⟨θ, α, hα, c, isGeneratorSet_zero_pi, rfl, hmem_union, hbound, hne⟩

/-- Non-uniqueness of symbolic codings on eventually-zero sequences: for
`Papers.arxiv_2208_08505.example27Angles`, distinct sequences `x₁, x₂ : ℕ → Fin 3` can induce
the same $\Delta_0$-revolving sequence under `Papers.arxiv_2208_08505.codingToDeltaZeroSeq`. -/
theorem exists_distinct_coding_same_codingToDeltaZeroSeq :
    ∃ x₁ x₂ : ℕ → Fin 3,
      x₁ ≠ x₂ ∧
      codingToDeltaZeroSeq example27Angles x₁ = codingToDeltaZeroSeq example27Angles x₂ := by
  let x₁ : ℕ → Fin 3 := fun n ↦ if n = 0 then 1 else 0
  let x₂ : ℕ → Fin 3 := fun n ↦ if n = 0 then 2 else 0
  refine ⟨x₁, x₂, ?_, ?_⟩
  · intro heq
    have h0 : x₁ 0 = x₂ 0 := congrFun heq 0
    simp only [x₁, x₂, ↓reduceIte] at h0
    exact absurd h0 (by decide)
  · ext n
    cases n <;> simp [codingToDeltaZeroSeq_apply, x₁, x₂]

private lemma example27_single_series (k : Fin 3) :
    (∑' n : ℕ, (1 / 2 : ℂ) ^ n * ![0, 1, Complex.I] (if n = 0 then k else 0) *
      Complex.exp (∑ j ∈ Finset.range n,
        (example27Angles (if j = 0 then k else 0) : ℂ) * Complex.I)) =
      ![0, 1, Complex.I] k := by
  have hterm :
      (fun n : ℕ ↦ (1 / 2 : ℂ) ^ n * ![0, 1, Complex.I] (if n = 0 then k else 0) *
        Complex.exp (∑ j ∈ Finset.range n,
          (example27Angles (if j = 0 then k else 0) : ℂ) * Complex.I)) =
        fun n : ℕ ↦ if n = 0 then ![0, 1, Complex.I] k else 0 := by
    ext n
    cases n <;> simp
  rw [hterm, tsum_ite_eq]

/-- Non-uniqueness of attractor series from eventually-zero $\Delta_0$-revolving sequences: for
`Papers.arxiv_2208_08505.example27Angles`, `α = (1 / 2 : ℂ)`, and `c = ![0, 1, Complex.I]`,
distinct sequences `x₁, x₂ : ℕ → Fin 3` can induce the same sequence under
`Papers.arxiv_2208_08505.codingToDeltaZeroSeq` while producing distinct series values
`1 ≠ Complex.I` in `revolvingAttractor hα example27Angles ![0, 1, Complex.I]`. -/
theorem exists_distinct_series_same_codingToDeltaZeroSeq :
    ∃ (hα : ‖(1 / 2 : ℂ)‖ < 1) (x₁ x₂ : ℕ → Fin 3),
      x₁ ≠ x₂ ∧
      codingToDeltaZeroSeq example27Angles x₁ = codingToDeltaZeroSeq example27Angles x₂ ∧
      (∑' n : ℕ, (1 / 2 : ℂ) ^ n * ![0, 1, Complex.I] (x₁ n) *
        Complex.exp (∑ j ∈ Finset.range n, (example27Angles (x₁ j) : ℂ) * Complex.I)) = 1 ∧
      (∑' n : ℕ, (1 / 2 : ℂ) ^ n * ![0, 1, Complex.I] (x₂ n) *
        Complex.exp (∑ j ∈ Finset.range n, (example27Angles (x₂ j) : ℂ) * Complex.I)) =
        Complex.I ∧
      (1 : ℂ) ≠ Complex.I ∧
      (1 : ℂ) ∈ (revolvingAttractor hα example27Angles ![0, 1, Complex.I] : Set ℂ) ∧
      Complex.I ∈ (revolvingAttractor hα example27Angles ![0, 1, Complex.I] : Set ℂ) := by
  have hα : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  let x₁ : ℕ → Fin 3 := fun n ↦ if n = 0 then 1 else 0
  let x₂ : ℕ → Fin 3 := fun n ↦ if n = 0 then 2 else 0
  have hne : x₁ ≠ x₂ := fun heq ↦
    absurd (by simpa [x₁, x₂] using congrFun heq 0) (by decide : (1 : Fin 3) ≠ 2)
  have hcode :
      codingToDeltaZeroSeq example27Angles x₁ = codingToDeltaZeroSeq example27Angles x₂ :=
    funext fun n ↦ by cases n <;> simp [codingToDeltaZeroSeq_apply, x₁, x₂]
  have hsum₁ :
      (∑' n : ℕ, (1 / 2 : ℂ) ^ n * ![0, 1, Complex.I] (x₁ n) *
        Complex.exp (∑ j ∈ Finset.range n, (example27Angles (x₁ j) : ℂ) * Complex.I)) = 1 := by
    simpa [x₁] using example27_single_series 1
  have hsum₂ :
      (∑' n : ℕ, (1 / 2 : ℂ) ^ n * ![0, 1, Complex.I] (x₂ n) *
        Complex.exp (∑ j ∈ Finset.range n, (example27Angles (x₂ j) : ℂ) * Complex.I)) =
        Complex.I := by
    simpa [x₂] using example27_single_series 2
  have hmem₁ : (1 : ℂ) ∈ (revolvingAttractor hα example27Angles ![0, 1, Complex.I] : Set ℂ) :=
    revolvingAttractor_eq_series_set hα example27Angles ![0, 1, Complex.I] ▸ ⟨x₁, hsum₁.symm⟩
  have hmem₂ :
      Complex.I ∈ (revolvingAttractor hα example27Angles ![0, 1, Complex.I] : Set ℂ) :=
    revolvingAttractor_eq_series_set hα example27Angles ![0, 1, Complex.I] ▸ ⟨x₂, hsum₂.symm⟩
  exact ⟨hα, x₁, x₂, hne, hcode, hsum₁, hsum₂, by norm_num [Complex.ext_iff], hmem₁, hmem₂⟩

/-- Concrete witness instantiating
`Papers.arxiv_2208_08505.deltaZeroPowerSeriesSet_eq_iUnion_attractor` on
`Papers.arxiv_2208_08505.example27Angles` (`m = 3`) and `α = 1 / 2`, verifying
`IsGeneratorSet example27Angles`, `|Δ| = 6`, `0 ∈ T*`, `1 / 2 ∈ X*`, and the union identity
$X^* = \bigcup_{\gamma \in \Delta} \gamma \cdot T^*$. -/
theorem example27_deltaZero_witness :
    ∃ hα : ‖(1 / 2 : ℂ)‖ < 1,
      IsGeneratorSet example27Angles ∧
        (revolvingGroup example27Angles).ncard = 6 ∧
        (0 : ℂ) ∈ (deltaZeroAttractor hα example27Angles : Set ℂ) ∧
        (1 / 2 : ℂ) ∈ deltaZeroPowerSeriesSet (1 / 2 : ℂ) example27Angles ∧
        deltaZeroPowerSeriesSet (1 / 2 : ℂ) example27Angles =
          ⋃ γ ∈ revolvingGroup example27Angles,
            (fun z ↦ γ * z) '' (deltaZeroAttractor hα example27Angles : Set ℂ) := by
  have hα : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hgen : IsGeneratorSet example27Angles := isGeneratorSet_example27Angles
  have hzero : (0 : ℂ) ∈ (deltaZeroAttractor hα example27Angles : Set ℂ) := by
    rw [deltaZeroAttractor_def, revolvingAttractor_eq_series_set]
    refine ⟨fun _ ↦ 0, ?_⟩
    simp
  have hhalf : (1 / 2 : ℂ) ∈ deltaZeroPowerSeriesSet (1 / 2 : ℂ) example27Angles :=
    mem_deltaZeroPowerSeriesSet_self example27Angles (1 / 2 : ℂ)
  have hcor :
      deltaZeroPowerSeriesSet (1 / 2 : ℂ) example27Angles =
        ⋃ γ ∈ revolvingGroup example27Angles,
          (fun z ↦ γ * z) '' (deltaZeroAttractor hα example27Angles : Set ℂ) :=
    deltaZeroPowerSeriesSet_eq_iUnion_attractor (by decide) hgen hα
  exact ⟨hα, hgen, ncard_revolvingGroup_example27Angles, hzero, hhalf, hcor⟩

end Remark44

end Papers.arxiv_2208_08505
