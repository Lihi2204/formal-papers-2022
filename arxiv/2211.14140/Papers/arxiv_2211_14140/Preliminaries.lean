module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: José Pedro Gaivão, "Hausdorff dimension of the exceptional
set of interval piecewise affine contractions", arXiv:2211.14140 (v1,
2022-11-25), https://arxiv.org/abs/2211.14140. Original paper copyright (c) 2022
the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2211_14140.PeriodicAndRot
public import Papers.arxiv_2211_14140.SymbolicAPI
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Countable

/-!
# Preliminary Dynamical, Metric, and Coding Lemmas (`arXiv:2211.14140v1`)

This module formalizes the preliminary metric, symbolic, and dynamical lemmas from Section 2 of
José Pedro Gaivão, *Hausdorff dimension of the exceptional set of interval piecewise affine
contractions* (`arXiv:2211.14140v1`), proved under standard Lean axioms strictly inside
`namespace Papers.arxiv_2211_14140`:
1. **Attracting compact interval $K_\Phi = [-2 r_\Phi, 2 r_\Phi]$**: forward invariance under
   every branch word map $\phi_\omega$, piecewise contraction $f_{\Phi, a}$, and iterate
   $f_{\Phi, a}^n$, eventual entry of every real orbit when $r_\Phi > 0$ (together with an explicit
   boundary counterexample when $r_\Phi = 0$), and unconditional containment
   $\omega(f_{\Phi, a}, x) \subseteq K_\Phi$.
2. **Singular connections**: countability of the set of translation parameters
   $\delta \in \mathbb{R}$ for which $(\Phi, a + \delta)$ admits a singular connection, via
   Banach's fixed-point theorem applied to $\delta \mapsto \phi_\omega(a_i + \delta) - a_j$.
3. **Asymptotic coding set compactness, covers, and singular preimage finiteness**: containment
   $\Omega_{\Phi, a}^\varepsilon \subseteq K_\Phi$, compactness of $\Omega_{\Phi, a}^\varepsilon$,
   covering $\Omega_{\Phi, a}^\varepsilon$ at scale $(1 + 2 r_\Phi)\lambda_\Phi^n$ by intervals
   centered at $\phi_\omega(0)$ for $\omega \in \mathcal{I}_{\Phi, a}^{(n)}(\varepsilon)$, and
   deducing finiteness of $Q_{a + \delta} = (\bigcup_{n \ge 0} Q_{a + \delta}^{(n)}) \cap K_\Phi$
   whenever $|\delta| < \varepsilon$ and $\Omega_{\Phi, a}^\varepsilon \cap S_{a + \delta} =
   \emptyset$.

## Main declarations

- `Papers.arxiv_2211_14140.wordMap_mapsTo_attractingInterval`
- `Papers.arxiv_2211_14140.piecewiseContraction_mapsTo_attractingInterval`
- `Papers.arxiv_2211_14140.iterate_piecewiseContraction_mapsTo_attractingInterval`
- `Papers.arxiv_2211_14140.exists_iterate_mem_attractingInterval`
- `Papers.arxiv_2211_14140.not_exists_iterate_mem_attractingInterval_of_ifsRadius_eq_zero`
- `Papers.arxiv_2211_14140.omegaLimitPt_subset_attractingInterval`
- `Papers.arxiv_2211_14140.countable_setOf_hasSingularConnection`
- `Papers.arxiv_2211_14140.omegaCodingSet_subset_attractingInterval`
- `Papers.arxiv_2211_14140.isCompact_omegaCodingSet`
- `Papers.arxiv_2211_14140.omegaCodingSet_subset_iUnion_Icc`
- `Papers.arxiv_2211_14140.finite_preimageInCompact_of_disjoint_omegaCodingSet`

## Source correspondence

- Section 2 (`prelim`, `lem:compact`): `wordMap_mapsTo_attractingInterval`,
  `piecewiseContraction_mapsTo_attractingInterval`,
  `iterate_piecewiseContraction_mapsTo_attractingInterval`,
  `exists_iterate_mem_attractingInterval`,
  `not_exists_iterate_mem_attractingInterval_of_ifsRadius_eq_zero`,
  `omegaLimitPt_subset_attractingInterval`
- Section 2 (`prelim`, `lem:sing`): `countable_setOf_hasSingularConnection`
- Section 2 (`prelim`, remark before `lem:Omega cover`):
  `omegaCodingSet_subset_attractingInterval`, `isCompact_omegaCodingSet`
- Section 2 (`prelim`, `lem:Omega cover`): `omegaCodingSet_subset_iUnion_Icc`
- Section 2 (`prelim`, `lem:Omega`): `finite_preimageInCompact_of_disjoint_omegaCodingSet`

## Formalization Notes

- Lemma 2.1(3) (`lem:compact`, `main2.tex:191,215`): finite-time entry into
  $K_\Phi = [-2 r_\Phi, 2 r_\Phi]$ requires $r_\Phi > 0$. When $r_\Phi = 0$ (all branches share
  the fixed point $0$), $K_\Phi = \{0\}$ and forward orbits starting outside $\{0\}$ converge to
  $0$ without necessarily entering $K_\Phi$ in finite time; see
  `README.md#formalization-notes` and
  `Papers.arxiv_2211_14140.not_exists_iterate_mem_attractingInterval_of_ifsRadius_eq_zero`.
-/

public section

namespace Papers.arxiv_2211_14140

open scoped NNReal Topology

/-! ### 1. Attracting Compact Interval Invariance and $\omega$-Limit Sets -/

private lemma branch_abs_le_mul_ifsRadius {k : ℕ} {Φ : Fin k → ℝ → ℝ}
    (hΦ : Dynamics.IsHyperbolicIFS Φ) (i : Fin k) {c x : ℝ} (hc : 1 ≤ c)
    (hx : |x| ≤ c * ifsRadius Φ) :
    |Φ i x| ≤ c * ifsRadius Φ := by
  let z := branchFixedPt (Φ i)
  have hz_fix : Φ i z = z := branchFixedPt_branch_spec hΦ i
  have hz_norm : |z| ≤ ifsMaxFixedNorm Φ := abs_branchFixedPt_le_ifsMaxFixedNorm Φ i
  have hlam_nonneg : 0 ≤ ifsLambda Φ := ifsLambda_nonneg Φ
  have hlam_lt : ifsLambda Φ < 1 := ifsLambda_lt_one hΦ
  have hr_nonneg : 0 ≤ ifsRadius Φ := ifsRadius_nonneg hΦ
  have hdist : |Φ i x - z| ≤ ifsLambda Φ * |x - z| := by
    nth_rw 1 [← hz_fix]
    rw [← Real.dist_eq, ← Real.dist_eq]
    exact dist_branch_le_ifsLambda_mul hΦ i x z
  calc |Φ i x|
      ≤ |Φ i x - z| + |z| := by simpa [sub_add_cancel] using abs_add_le (Φ i x - z) z
    _ ≤ ifsLambda Φ * |x - z| + |z| := by gcongr
    _ ≤ ifsLambda Φ * (|x| + |z|) + |z| := by gcongr; exact abs_sub x z
    _ = ifsLambda Φ * |x| + (1 + ifsLambda Φ) * |z| := by ring
    _ ≤ ifsLambda Φ * (c * ifsRadius Φ) + (1 + ifsLambda Φ) * ifsMaxFixedNorm Φ := by gcongr
    _ = c * ifsLambda Φ * ifsRadius Φ + (1 - ifsLambda Φ) * ifsRadius Φ := by
        rw [← one_sub_ifsLambda_mul_ifsRadius hΦ]; ring
    _ = (c * ifsLambda Φ + (1 - ifsLambda Φ)) * ifsRadius Φ := by ring
    _ ≤ c * ifsRadius Φ := mul_le_mul_of_nonneg_right (by nlinarith) hr_nonneg

private lemma wordMap_abs_le_ifsRadius {k n : ℕ} {Φ : Fin k → ℝ → ℝ}
    (hΦ : Dynamics.IsHyperbolicIFS Φ) (ω : Fin n → Fin k) {x : ℝ}
    (hx : |x| ≤ ifsRadius Φ) :
    |wordMap Φ ω x| ≤ ifsRadius Φ := by
  induction n with
  | zero => simpa [wordMap_zero] using hx
  | succ n ih =>
    rw [wordMap_succ_last]
    have hx1 : |wordMap Φ (ω ∘ Fin.castSucc) x| ≤ 1 * ifsRadius Φ := by
      simpa using ih (ω ∘ Fin.castSucc)
    simpa using branch_abs_le_mul_ifsRadius hΦ (ω (Fin.last n)) le_rfl hx1

/-- Every branch word map $\phi_\omega$ maps the attracting interval
$K_\Phi = [-2 r_\Phi, 2 r_\Phi]$ into itself. -/
theorem wordMap_mapsTo_attractingInterval {k n : ℕ} (_hk : 2 ≤ k) {Φ : Fin k → ℝ → ℝ}
    (hΦ : Dynamics.IsHyperbolicIFS Φ) (ω : Fin n → Fin k) :
    Set.MapsTo (wordMap Φ ω) (attractingInterval Φ) (attractingInterval Φ) := by
  intro x hx
  rw [mem_attractingInterval_iff_abs_le] at hx ⊢
  induction n with
  | zero => simpa [wordMap_zero] using hx
  | succ n ih =>
    rw [wordMap_succ_last]
    exact branch_abs_le_mul_ifsRadius hΦ (ω (Fin.last n)) (by norm_num)
      (ih (ω ∘ Fin.castSucc))

/-- The piecewise contraction $f_{\Phi, a}$ maps the attracting interval
$K_\Phi = [-2 r_\Phi, 2 r_\Phi]$ into itself. -/
theorem piecewiseContraction_mapsTo_attractingInterval {k : ℕ} (hk : 2 ≤ k) {Φ : Fin k → ℝ → ℝ}
    (hΦ : Dynamics.IsHyperbolicIFS Φ) (a : Fin (k - 1) → ℝ) :
    Set.MapsTo (piecewiseContraction Φ a) (attractingInterval Φ) (attractingInterval Φ) := by
  intro x hx
  obtain ⟨i, hi⟩ := exists_branch_eq_piecewiseContraction (by omega : 0 < k) Φ a x
  rw [hi, mem_attractingInterval_iff_abs_le]
  exact branch_abs_le_mul_ifsRadius hΦ i (by norm_num)
    (mem_attractingInterval_iff_abs_le.mp hx)

/-- Every forward iterate $f_{\Phi, a}^n$ of the piecewise contraction maps the attracting interval
$K_\Phi = [-2 r_\Phi, 2 r_\Phi]$ into itself. -/
theorem iterate_piecewiseContraction_mapsTo_attractingInterval {k : ℕ} (hk : 2 ≤ k)
    {Φ : Fin k → ℝ → ℝ} (hΦ : Dynamics.IsHyperbolicIFS Φ) (a : Fin (k - 1) → ℝ) (n : ℕ) :
    Set.MapsTo ((piecewiseContraction Φ a)^[n]) (attractingInterval Φ) (attractingInterval Φ) := by
  induction n with
  | zero => exact Set.mapsTo_id _
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    exact piecewiseContraction_mapsTo_attractingInterval hk hΦ a (ih hx)

/-- When $r_\Phi > 0$, the forward orbit of every $x \in \mathbb{R}$ under $f_{\Phi, a}$ enters
the attracting interval $K_\Phi = [-2 r_\Phi, 2 r_\Phi]$ in finitely many steps. -/
theorem exists_iterate_mem_attractingInterval {k : ℕ} (hk : 2 ≤ k) {Φ : Fin k → ℝ → ℝ}
    (hΦ : Dynamics.IsHyperbolicIFS Φ) (hr : 0 < ifsRadius Φ) (a : Fin (k - 1) → ℝ) (x : ℝ) :
    ∃ n : ℕ, (piecewiseContraction Φ a)^[n] x ∈ attractingInterval Φ := by
  have htend :
      Filter.Tendsto (fun n : ℕ ↦ ifsLambda Φ ^ n * |x|) Filter.atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (ifsLambda_nonneg Φ)
        (ifsLambda_lt_one hΦ)).mul_const |x|
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds hr))
  obtain ⟨ω, hω⟩ := exists_wordMap_eq_iterate (by omega : 0 < k) Φ a n x
  refine ⟨n, ?_⟩
  rw [mem_attractingInterval_iff_abs_le, hω]
  have h0 : |wordMap Φ ω 0| ≤ ifsRadius Φ :=
    wordMap_abs_le_ifsRadius hΦ ω (by simpa using hr.le)
  have hdist : |wordMap Φ ω x - wordMap Φ ω 0| ≤ ifsLambda Φ ^ n * |x| := by
    simpa [Real.dist_eq] using dist_wordMap_le hΦ ω x 0
  calc |wordMap Φ ω x|
      ≤ |wordMap Φ ω x - wordMap Φ ω 0| + |wordMap Φ ω 0| := by
        simpa [sub_add_cancel] using abs_add_le (wordMap Φ ω x - wordMap Φ ω 0) (wordMap Φ ω 0)
    _ ≤ ifsLambda Φ ^ n * |x| + ifsRadius Φ := by gcongr
    _ ≤ 2 * ifsRadius Φ := by linarith [hn n le_rfl]

/-- When $r_\Phi = 0$ (all branches share the fixed point $0$), $K_\Phi = \{0\}$ and points
outside $\{0\}$ can fail to enter $K_\Phi$ in finite time even for a two-branch injective IFS. -/
theorem not_exists_iterate_mem_attractingInterval_of_ifsRadius_eq_zero :
    let Φ : Fin 2 → ℝ → ℝ := ![fun x ↦ x / 2, fun x ↦ x / 3]
    let a : Fin (2 - 1) → ℝ := ![0]
    IsInjectiveIFS Φ ∧ a ∈ omegaSimplex 2 ∧ ifsRadius Φ = 0 ∧
      ∀ n : ℕ, (piecewiseContraction Φ a)^[n] 1 ∉ attractingInterval Φ := by
  intro Φ a
  have hΦ_hyp : Dynamics.IsHyperbolicIFS Φ := by
    refine isHyperbolicIFS_iff_forall_exists_contractingWith.mpr fun i ↦ ?_
    fin_cases i
    · refine ⟨(1 / 2 : ℝ≥0), by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
      simp only [Φ, Real.dist_eq]
      change |x / 2 - y / 2| ≤ ↑(1 / 2 : ℝ≥0) * |x - y|
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num; linarith
    · refine ⟨(1 / 3 : ℝ≥0), by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
      simp only [Φ, Real.dist_eq]
      change |x / 3 - y / 3| ≤ ↑(1 / 3 : ℝ≥0) * |x - y|
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      norm_num; linarith
  have hΦ : IsInjectiveIFS Φ := by
    refine isInjectiveIFS_iff.mpr ⟨hΦ_hyp, fun i x y hxy ↦ ?_⟩
    fin_cases i <;> simp [Φ] at hxy <;> linarith
  have ha : a ∈ omegaSimplex 2 := by
    rw [mem_omegaSimplex_iff]
    intro i j hij
    fin_cases i; fin_cases j
    exact absurd hij (lt_irrefl _)
  have hr : ifsRadius Φ = 0 := by
    refine (ifsRadius_eq_zero_iff hΦ_hyp).mpr fun i ↦ ?_
    symm
    refine eq_branchFixedPt_of_isFixedPt
      (isHyperbolicIFS_iff_forall_exists_contractingWith.mp hΦ_hyp i) ?_
    fin_cases i <;> simp [Φ]
  have hiter : ∀ n : ℕ, (piecewiseContraction Φ a)^[n] 1 = (1 / 3 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have hge : a ⟨0, by omega⟩ ≤ (1 / 3 : ℝ) ^ n := by
        simp only [a]
        change (0 : ℝ) ≤ (1 / 3 : ℝ) ^ n
        positivity
      rw [piecewiseContraction_of_last_le (by omega : 2 ≤ 2) Φ ha hge]
      simp only [Φ]
      change (1 / 3 : ℝ) ^ n / 3 = (1 / 3 : ℝ) ^ (n + 1)
      ring
  refine ⟨hΦ, ha, hr, fun n hmem ↦ ?_⟩
  rw [mem_attractingInterval_iff_abs_le, hr, hiter n] at hmem
  have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ n := by positivity
  linarith [abs_of_pos hpos]

/-- For every $x \in \mathbb{R}$, the $\omega$-limit set $\omega(f_{\Phi, a}, x)$ is contained in
the attracting interval $K_\Phi = [-2 r_\Phi, 2 r_\Phi]$. -/
theorem omegaLimitPt_subset_attractingInterval {k : ℕ} (hk : 2 ≤ k) {Φ : Fin k → ℝ → ℝ}
    (hΦ : Dynamics.IsHyperbolicIFS Φ) (a : Fin (k - 1) → ℝ) (x : ℝ) :
    omegaLimitPt (piecewiseContraction Φ a) x ⊆ attractingInterval Φ := by
  rcases lt_or_eq_of_le (ifsRadius_nonneg hΦ) with hr | hr0
  · obtain ⟨n₀, hn₀⟩ := exists_iterate_mem_attractingInterval hk hΦ hr a x
    refine omegaLimitPt_subset_of_isClosed_of_eventually
      (isCompact_attractingInterval Φ).isClosed ?_
    rw [Filter.eventually_atTop]
    refine ⟨n₀, fun n hn ↦ ?_⟩
    have hsplit : n = (n - n₀) + n₀ := by omega
    rw [hsplit, Function.iterate_add_apply]
    exact iterate_piecewiseContraction_mapsTo_attractingInterval hk hΦ a (n - n₀) hn₀
  · have hfix0 : ∀ i : Fin k, Φ i 0 = 0 := fun i ↦ by
      have hz := (ifsRadius_eq_zero_iff hΦ).mp hr0.symm i
      simpa [hz] using branchFixedPt_branch_spec hΦ i
    have hstep : ∀ y : ℝ, |piecewiseContraction Φ a y| ≤ ifsLambda Φ * |y| := by
      intro y
      obtain ⟨i, hi⟩ := exists_branch_eq_piecewiseContraction (by omega : 0 < k) Φ a y
      rw [hi]
      simpa [Real.dist_eq, hfix0 i] using dist_branch_le_ifsLambda_mul hΦ i y 0
    have hpow : ∀ n : ℕ, |(piecewiseContraction Φ a)^[n] x| ≤ ifsLambda Φ ^ n * |x| := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        calc |piecewiseContraction Φ a ((piecewiseContraction Φ a)^[n] x)|
            ≤ ifsLambda Φ * |(piecewiseContraction Φ a)^[n] x| := hstep _
          _ ≤ ifsLambda Φ * (ifsLambda Φ ^ n * |x|) :=
              mul_le_mul_of_nonneg_left ih (ifsLambda_nonneg Φ)
          _ = ifsLambda Φ ^ (n + 1) * |x| := by ring
    have htend_bound :
        Filter.Tendsto (fun n : ℕ ↦ ifsLambda Φ ^ n * |x|) Filter.atTop (nhds 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (ifsLambda_nonneg Φ)
          (ifsLambda_lt_one hΦ)).mul_const |x|
    have htend0 :
        Filter.Tendsto (fun n : ℕ ↦ (piecewiseContraction Φ a)^[n] x) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro r hr_pos
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend_bound.eventually (Iio_mem_nhds hr_pos))
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero]
      exact (hpow n).trans_lt (hN n hn)
    intro y hy
    have hy0 : y = 0 := by
      by_contra hne
      obtain ⟨U, V, hUo, hVo, hyU, h0V, hdisj⟩ := t2_separation hne
      have hfreq := mapClusterPt_iff_frequently.mp (mem_omegaLimitPt_iff_mapClusterPt.mp hy)
        U (hUo.mem_nhds hyU)
      have hev := htend0.eventually (hVo.mem_nhds h0V)
      obtain ⟨n, hnU, hnV⟩ := (hfreq.and_eventually hev).exists
      exact Set.disjoint_left.mp hdisj hnU hnV
    rw [hy0]
    exact zero_mem_attractingInterval hΦ

/-! ### 2. Countability of Singular-Connection Parameters -/

private lemma contractingWith_shiftEq {k n : ℕ} (hn : 1 ≤ n) {Φ : Fin k → ℝ → ℝ}
    (hΦ : Dynamics.IsHyperbolicIFS Φ) (ω : Fin n → Fin k) (c₁ c₂ : ℝ) :
    ContractingWith (Real.toNNReal (ifsLambda Φ) ^ n)
      (fun δ : ℝ ↦ wordMap Φ ω (c₁ + δ) - c₂) := by
  refine ⟨(contractingWith_wordMap hn hΦ ω).1, LipschitzWith.of_dist_le_mul fun δ₁ δ₂ ↦ ?_⟩
  simp only [Real.dist_eq, sub_sub_sub_cancel_right]
  simpa [Real.dist_eq, add_sub_add_left_eq_sub] using
    (lipschitzWith_wordMap hΦ ω).dist_le_mul (c₁ + δ₁) (c₁ + δ₂)

/-- The set of translation parameters $\delta \in \mathbb{R}$ for which $(\Phi, a + \delta)$ has
a singular connection is countable. -/
theorem countable_setOf_hasSingularConnection {k : ℕ} (_hk : 2 ≤ k) {Φ : Fin k → ℝ → ℝ}
    (hΦ : Dynamics.IsHyperbolicIFS Φ) (a : Fin (k - 1) → ℝ) :
    {δ : ℝ | HasSingularConnection Φ (shiftBreakpoints a δ)}.Countable := by
  have heq :
      {δ : ℝ | HasSingularConnection Φ (shiftBreakpoints a δ)} =
        ⋃ (n : ℕ) (_ : 1 ≤ n) (ω : Fin n → Fin k) (i : Fin (k - 1)) (j : Fin (k - 1)),
          {δ : ℝ | wordMap Φ ω (a i + δ) - a j = δ} := by
    ext δ
    simp only [Set.mem_ofPred_eq, hasSingularConnection_iff_exists_eq, shiftBreakpoints_apply,
      Set.mem_iUnion, sub_eq_iff_eq_add']
  rw [heq]
  refine Set.countable_iUnion fun n ↦ Set.countable_iUnion fun hn ↦
    Set.countable_iUnion fun ω ↦ Set.countable_iUnion fun i ↦ Set.countable_iUnion fun j ↦ ?_
  have hcont := contractingWith_shiftEq hn hΦ ω (a i) (a j)
  refine (Set.finite_singleton (hcont.fixedPoint _)).countable.mono ?_
  intro δ hδ
  exact Set.mem_singleton_iff.mpr (hcont.fixedPoint_unique hδ)

/-! ### 3. Compactness, Finite Covers of $\Omega_{\Phi, a}^\varepsilon$, and Singular Preimages -/

/-- The asymptotic coding set $\Omega_{\Phi, a}^\varepsilon$ is contained in the attracting
interval $K_\Phi = [-2 r_\Phi, 2 r_\Phi]$. -/
theorem omegaCodingSet_subset_attractingInterval {k : ℕ} (hk : 2 ≤ k) {Φ : Fin k → ℝ → ℝ}
    (hΦ : Dynamics.IsHyperbolicIFS Φ) (a : Fin (k - 1) → ℝ) (ε : ℝ) :
    omegaCodingSet Φ a ε ⊆ attractingInterval Φ := by
  intro x hx
  refine closure_minimal ?_ (isCompact_attractingInterval Φ).isClosed
    (mem_omegaCodingSet_iff.mp hx 1 le_rfl)
  intro z hz
  simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨n, _, ω, _, rfl⟩ := hz
  exact wordMap_mapsTo_attractingInterval hk hΦ ω (zero_mem_attractingInterval hΦ)

/-- The asymptotic coding set $\Omega_{\Phi, a}^\varepsilon$ is compact. -/
theorem isCompact_omegaCodingSet {k : ℕ} (hk : 2 ≤ k) {Φ : Fin k → ℝ → ℝ}
    (hΦ : Dynamics.IsHyperbolicIFS Φ) (a : Fin (k - 1) → ℝ) (ε : ℝ) :
    IsCompact (omegaCodingSet Φ a ε) :=
  (isCompact_attractingInterval Φ).of_isClosed_subset (isClosed_omegaCodingSet Φ a ε)
    (omegaCodingSet_subset_attractingInterval hk hΦ a ε)

private lemma suffix_mem_thickenedItinerarySet {k m n : ℕ} (hk : 2 ≤ k)
    {Φ : Fin k → ℝ → ℝ} (hΦ : Dynamics.IsHyperbolicIFS Φ) (a : Fin (k - 1) → ℝ) (ε : ℝ)
    (hnm : n ≤ m) {ω : Fin m → Fin k} (hω : ω ∈ thickenedItinerarySet Φ a m ε) :
    (fun j : Fin n ↦ ω ⟨(m - n) + j.1, by omega⟩) ∈ thickenedItinerarySet Φ a n ε := by
  obtain ⟨δ, hδ, hω_it⟩ := mem_thickenedItinerarySet_iff.mp hω
  obtain ⟨x, hx_reg, hx_piece⟩ := isItinerary_iff.mp (mem_itinerarySet_iff.mp hω_it)
  obtain ⟨hxK, hx_not_sing⟩ := isRegularPt_iff.mp hx_reg
  refine mem_thickenedItinerarySet_iff.mpr
    ⟨δ, hδ, mem_itinerarySet_iff.mpr (isItinerary_iff.mpr
      ⟨(piecewiseContraction Φ (shiftBreakpoints a δ))^[m - n] x,
        isRegularPt_iff.mpr ⟨?_, fun j hj ↦ ?_⟩, fun j ↦ ?_⟩)⟩
  · exact iterate_piecewiseContraction_mapsTo_attractingInterval hk hΦ (shiftBreakpoints a δ)
      (m - n) hxK
  · rw [← Function.iterate_add_apply, Nat.add_comm]
    exact hx_not_sing (m - n + j) (by omega)
  · rw [← Function.iterate_add_apply, Nat.add_comm j.1 (m - n)]
    exact hx_piece ⟨(m - n) + j.1, by omega⟩

private lemma wordMap_cast {k d₁ d₂ : ℕ} (Φ : Fin k → ℝ → ℝ) (hd : d₁ = d₂)
    (ω : Fin d₁ → Fin k) (x : ℝ) :
    wordMap Φ ω x = wordMap Φ (fun j : Fin d₂ ↦ ω ⟨j.1, by omega⟩) x := by
  subst hd; rfl

private lemma wordMap_suffix {k m n : ℕ} (Φ : Fin k → ℝ → ℝ) (hnm : n ≤ m)
    (ω : Fin m → Fin k) (x : ℝ) :
    wordMap Φ ω x =
      wordMap Φ (fun j : Fin n ↦ ω ⟨(m - n) + j.1, by omega⟩)
        (wordMap Φ (fun j : Fin (m - n) ↦ ω ⟨j.1, by omega⟩) x) := by
  rw [wordMap_append Φ (by omega : m - n ≤ m) ω x,
    wordMap_cast Φ (by omega : m - (m - n) = n)]

private lemma dist_wordMap_suffix_le {k m n : ℕ} (hk : 2 ≤ k) {Φ : Fin k → ℝ → ℝ}
    (hΦ : Dynamics.IsHyperbolicIFS Φ) (hnm : n ≤ m) (ω : Fin m → Fin k) :
    |wordMap Φ ω 0 - wordMap Φ (fun j : Fin n ↦ ω ⟨(m - n) + j.1, by omega⟩) 0| ≤
      2 * ifsRadius Φ * ifsLambda Φ ^ n := by
  let y := wordMap Φ (fun j : Fin (m - n) ↦ ω ⟨j.1, by omega⟩) 0
  let ω' : Fin n → Fin k := fun j : Fin n ↦ ω ⟨(m - n) + j.1, by omega⟩
  have hyK : y ∈ attractingInterval Φ :=
    wordMap_mapsTo_attractingInterval hk hΦ _ (zero_mem_attractingInterval hΦ)
  rw [wordMap_suffix Φ hnm ω 0, ← Real.dist_eq]
  calc dist (wordMap Φ ω' y) (wordMap Φ ω' 0)
      ≤ ifsLambda Φ ^ n * dist y 0 := dist_wordMap_le hΦ ω' y 0
    _ = ifsLambda Φ ^ n * |y| := by simp [Real.dist_eq]
    _ ≤ ifsLambda Φ ^ n * (2 * ifsRadius Φ) :=
        mul_le_mul_of_nonneg_left (mem_attractingInterval_iff_abs_le.mp hyK)
          (pow_nonneg (ifsLambda_nonneg Φ) n)
    _ = 2 * ifsRadius Φ * ifsLambda Φ ^ n := by ring

/-- For every $n \ge 1$, the asymptotic coding set $\Omega_{\Phi, a}^\varepsilon$ is covered by
closed intervals of half-width $(1 + 2 r_\Phi)\lambda_\Phi^n$ centered at $\phi_\omega(0)$ for
$\omega \in \mathcal{I}_{\Phi, a}^{(n)}(\varepsilon)$. -/
theorem omegaCodingSet_subset_iUnion_Icc {k : ℕ} (hk : 2 ≤ k) {Φ : Fin k → ℝ → ℝ}
    (hΦ : Dynamics.IsHyperbolicIFS Φ) (a : Fin (k - 1) → ℝ) (ε : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    omegaCodingSet Φ a ε ⊆
      ⋃ ω ∈ thickenedItinerarySet Φ a n ε,
        Set.Icc (wordMap Φ ω 0 - (1 + 2 * ifsRadius Φ) * ifsLambda Φ ^ n)
          (wordMap Φ ω 0 + (1 + 2 * ifsRadius Φ) * ifsLambda Φ ^ n) := by
  intro x hx
  have hx_cl := mem_omegaCodingSet_iff.mp hx n hn
  have happrox : ∀ r : ℝ, 0 < r →
      ∃ ω' ∈ thickenedItinerarySet Φ a n ε,
        |x - wordMap Φ ω' 0| ≤ r + 2 * ifsRadius Φ * ifsLambda Φ ^ n := by
    intro r hr
    obtain ⟨z, hz_mem, hz_dist⟩ := Metric.mem_closure_iff.mp hx_cl r hr
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hz_mem
    obtain ⟨m, hnm, ω, hω, rfl⟩ := hz_mem
    let ω' : Fin n → Fin k := fun j : Fin n ↦ ω ⟨(m - n) + j.1, by omega⟩
    refine ⟨ω', suffix_mem_thickenedItinerarySet hk hΦ a ε hnm hω, ?_⟩
    have hxz : |x - wordMap Φ ω 0| ≤ r := by
      rw [← Real.dist_eq]; exact hz_dist.le
    calc |x - wordMap Φ ω' 0|
        ≤ |x - wordMap Φ ω 0| + |wordMap Φ ω 0 - wordMap Φ ω' 0| := abs_sub_le _ _ _
      _ ≤ r + 2 * ifsRadius Φ * ifsLambda Φ ^ n :=
          add_le_add hxz (dist_wordMap_suffix_le hk hΦ hnm ω)
  rcases lt_or_eq_of_le (ifsLambda_nonneg Φ) with hlam_pos | hlam_zero
  · obtain ⟨ω', hω', hbound⟩ := happrox (ifsLambda Φ ^ n) (pow_pos hlam_pos n)
    refine Set.mem_iUnion₂.mpr ⟨ω', hω', Set.mem_Icc.mpr ?_⟩
    have hbound' : |x - wordMap Φ ω' 0| ≤ (1 + 2 * ifsRadius Φ) * ifsLambda Φ ^ n := by
      linarith
    rcases abs_le.mp hbound' with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · have hpow0 : ifsLambda Φ ^ n = 0 := by rw [← hlam_zero, zero_pow (by omega)]
    let F : Set ℝ := (fun ω : Fin n → Fin k ↦ wordMap Φ ω 0) '' thickenedItinerarySet Φ a n ε
    have hF_closed : IsClosed F :=
      ((finite_thickenedItinerarySet Φ a n ε).image _).isClosed
    have hxF : x ∈ F := by
      rw [← hF_closed.closure_eq, Metric.mem_closure_iff]
      intro r hr
      obtain ⟨ω', hω', hbound⟩ := happrox (r / 2) (half_pos hr)
      refine ⟨wordMap Φ ω' 0, ⟨ω', hω', rfl⟩, ?_⟩
      rw [Real.dist_eq]
      rw [hpow0, mul_zero, add_zero] at hbound
      linarith
    obtain ⟨ω', hω', rfl⟩ := hxF
    refine Set.mem_iUnion₂.mpr ⟨ω', hω', Set.mem_Icc.mpr ?_⟩
    rw [hpow0, mul_zero, sub_zero, add_zero]
    exact ⟨le_rfl, le_rfl⟩

private lemma exists_separation_of_disjoint_omegaCodingSet {k : ℕ} (hk : 2 ≤ k)
    {Φ : Fin k → ℝ → ℝ} (a : Fin (k - 1) → ℝ) {δ ε : ℝ}
    (hdisj : Disjoint (omegaCodingSet Φ a ε) (singularSet (shiftBreakpoints a δ))) :
    ∃ (m₀ : ℕ) (τ : ℝ), 1 ≤ m₀ ∧ 0 < τ ∧
      ∀ n ≥ m₀, ∀ ω ∈ thickenedItinerarySet Φ a n ε, ∀ i : Fin (k - 1),
        τ ≤ |shiftBreakpoints a δ i - wordMap Φ ω 0| := by
  let C : ℕ → Set ℝ := fun m ↦
    closure (⋃ (n : ℕ) (_ : m ≤ n) (ω ∈ thickenedItinerarySet Φ a n ε),
      ({wordMap Φ ω 0} : Set ℝ))
  have hnot_mem : ∀ i : Fin (k - 1), ∃ m : ℕ, 1 ≤ m ∧ shiftBreakpoints a δ i ∉ C m := by
    intro i
    have hi_not : shiftBreakpoints a δ i ∉ omegaCodingSet Φ a ε :=
      Set.disjoint_right.mp hdisj (mem_singularSet_iff.mpr ⟨i, rfl⟩)
    by_contra! hall
    exact hi_not (mem_omegaCodingSet_iff.mpr hall)
  choose m_i hm_i_ge hm_i_not using hnot_mem
  let m₀ : ℕ := 1 + Finset.univ.sup m_i
  have hm₀_ge : 1 ≤ m₀ := Nat.le_add_right 1 _
  have hnot_m₀ : ∀ i : Fin (k - 1), shiftBreakpoints a δ i ∉ C m₀ := by
    intro i hmem
    apply hm_i_not i
    refine closure_mono ?_ hmem
    intro z hz
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hz ⊢
    obtain ⟨n, hn, ω, hω, rfl⟩ := hz
    have hle : m_i i ≤ m₀ := (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_add_left _ 1)
    exact ⟨n, hle.trans hn, ω, hω, rfl⟩
  have hball : ∀ i : Fin (k - 1), ∃ τ : ℝ, 0 < τ ∧
      ∀ z ∈ C m₀, τ ≤ |shiftBreakpoints a δ i - z| := by
    intro i
    obtain ⟨τ, hτ_pos, hsub⟩ :=
      Metric.isOpen_iff.mp (isClosed_closure (s := _)).isOpen_compl _ (hnot_m₀ i)
    refine ⟨τ, hτ_pos, fun z hz ↦ ?_⟩
    by_contra! hlt
    exact hsub (Metric.mem_ball'.mpr (by rwa [Real.dist_eq])) hz
  choose τ_i hτ_i_pos hτ_i_bound using hball
  have hne : (Finset.univ : Finset (Fin (k - 1))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨m₀, Finset.univ.inf' hne τ_i, hm₀_ge,
    (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hτ_i_pos i, fun n hn ω hω i ↦ ?_⟩
  refine (Finset.inf'_le τ_i (Finset.mem_univ i)).trans (hτ_i_bound i (wordMap Φ ω 0) ?_)
  exact subset_closure (Set.mem_iUnion₂.mpr ⟨n, hn, Set.mem_iUnion₂.mpr ⟨ω, hω, rfl⟩⟩)

/-- If $|\delta| < \varepsilon$ and $\Omega_{\Phi, a}^\varepsilon \cap S_{a + \delta} = \emptyset$,
then the singular preimage trace
$Q_{a + \delta} = \left(\bigcup_{n \ge 0} Q_{a + \delta}^{(n)}\right) \cap K_\Phi$ is finite. -/
theorem finite_preimageInCompact_of_disjoint_omegaCodingSet {k : ℕ} (hk : 2 ≤ k)
    {Φ : Fin k → ℝ → ℝ} (hΦ : IsInjectiveIFS Φ) {a : Fin (k - 1) → ℝ}
    (ha : a ∈ omegaSimplex k) {δ ε : ℝ} (hδε : |δ| < ε)
    (hdisj : Disjoint (omegaCodingSet Φ a ε) (singularSet (shiftBreakpoints a δ))) :
    (preimageInCompact Φ (shiftBreakpoints a δ)).Finite := by
  have hΦ_hyp := hΦ.isHyperbolicIFS
  let b := shiftBreakpoints a δ
  have hb : b ∈ omegaSimplex k := shiftBreakpoints_mem_omegaSimplex_iff.mpr ha
  obtain ⟨m₀, τ, _, hτ, hsep⟩ := exists_separation_of_disjoint_omegaCodingSet hk a hdisj
  by_contra hinf
  let P : ℕ → Set ℝ := fun n ↦ preimageUnion Φ b n ∩ attractingInterval Φ
  have hP_mono : Monotone P := fun _ _ hmn ↦
    Set.inter_subset_inter_left _ (preimageUnion_mono Φ b hmn)
  have hP_step : ∀ m : ℕ, P (m + 1) = P m → P (m + 2) = P (m + 1) := by
    intro m heq
    refine Set.Subset.antisymm (fun x ⟨hxU, hxK⟩ ↦ ?_) (hP_mono (Nat.le_succ _))
    rw [preimageUnion_succ] at hxU
    rcases hxU with hxU' | hxD
    · exact ⟨hxU', hxK⟩
    · rw [preimageLevel_succ] at hxD
      have hfxU : piecewiseContraction Φ b x ∈ preimageUnion Φ b (m + 1) :=
        mem_preimageUnion_iff.mpr ⟨m, Nat.lt_succ_self m, hxD⟩
      have hfxK : piecewiseContraction Φ b x ∈ attractingInterval Φ :=
        piecewiseContraction_mapsTo_attractingInterval hk hΦ_hyp b hxK
      have hfxPm : piecewiseContraction Φ b x ∈ P m := heq ▸ ⟨hfxU, hfxK⟩
      obtain ⟨i, hi, hxi⟩ := mem_preimageUnion_iff.mp hfxPm.1
      refine ⟨mem_preimageUnion_iff.mpr ⟨i + 1, by omega, ?_⟩, hxK⟩
      rwa [preimageLevel_succ]
  have hP_strict : ∀ n : ℕ, (P (n + 1) \ P n).Nonempty := by
    intro n
    by_contra hempty
    have heq1 : P (n + 1) = P n :=
      Set.Subset.antisymm (Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hempty))
        (hP_mono (Nat.le_succ n))
    have hall_eq : ∀ r : ℕ, P (n + r) = P n := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        cases r with
        | zero => exact heq1
        | succ r =>
          have hstep := hP_step (n + r) (ih.trans (by
            have : P (n + r) = P n := by
              have hle : P n ⊆ P (n + r) := hP_mono (Nat.le_add_right n r)
              have hge : P (n + r) ⊆ P (n + (r + 1)) := hP_mono (Nat.le_succ _)
              exact Set.Subset.antisymm (hge.trans ih.subset) hle
            exact this.symm))
          simpa [Nat.add_assoc] using hstep.trans ih
    have hsub : preimageInCompact Φ b ⊆ P n := by
      rw [preimageInCompact_def, Set.iUnion_inter]
      refine Set.iUnion_subset fun m ↦ ?_
      change P m ⊆ P n
      rcases le_total m n with hmn | hnm
      · exact hP_mono hmn
      · have hsplit : m = n + (m - n) := by omega
        rw [hsplit, hall_eq (m - n)]
    exact hinf (((finite_preimageUnion hΦ b n).inter_of_left _).subset hsub)
  have htend :
      Filter.Tendsto (fun n : ℕ ↦ 2 * ifsRadius Φ * ifsLambda Φ ^ n) Filter.atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (ifsLambda_nonneg Φ)
        (ifsLambda_lt_one hΦ_hyp)).const_mul (2 * ifsRadius Φ)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds hτ))
  let n := max m₀ N
  have hlt_τ : 2 * ifsRadius Φ * ifsLambda Φ ^ n < τ := hN n (le_max_right m₀ N)
  obtain ⟨x, ⟨hxU1, hxK⟩, hx_not_Pn⟩ := hP_strict n
  have hx_not_Un : x ∉ preimageUnion Φ b n := fun h ↦ hx_not_Pn ⟨h, hxK⟩
  rw [preimageUnion_succ] at hxU1
  have hx_Dn : x ∈ preimageLevel Φ b n := hxU1.resolve_left hx_not_Un
  obtain ⟨i, hi⟩ := mem_singularSet_iff.mp (mem_preimageLevel_iff.mp hx_Dn)
  have hx_reg : IsRegularPt Φ b n x :=
    isRegularPt_iff_mem_diff_preimageUnion.mpr ⟨hxK, hx_not_Un⟩
  have hpieces :
      ∀ j : Fin n, ∃ c : Fin k, (piecewiseContraction Φ b)^[j.1] x ∈ openPiece b c := by
    intro j
    have hnot_sing := (isRegularPt_iff.mp hx_reg).2 j.1 j.2
    rw [← Set.mem_compl_iff, ← iUnion_openPiece_eq_compl_singularSet hk hb, Set.mem_iUnion]
      at hnot_sing
    exact hnot_sing
  choose ω hω using hpieces
  have hω_thick : ω ∈ thickenedItinerarySet Φ a n ε :=
    mem_thickenedItinerarySet_iff.mpr
      ⟨δ, abs_le.mp hδε.le, mem_itinerarySet_iff.mpr (isItinerary_iff.mpr ⟨x, hx_reg, hω⟩)⟩
  have hiter_eq : (piecewiseContraction Φ b)^[n] x = wordMap Φ ω x :=
    iterate_eq_wordMap_of_forall_mem_openPiece hk Φ hb hω
  have hclose : |b i - wordMap Φ ω 0| < τ := by
    calc |b i - wordMap Φ ω 0|
        = |(piecewiseContraction Φ b)^[n] x - wordMap Φ ω 0| := by rw [hi]
      _ = |wordMap Φ ω x - wordMap Φ ω 0| := by rw [hiter_eq]
      _ = dist (wordMap Φ ω x) (wordMap Φ ω 0) := (Real.dist_eq _ _).symm
      _ ≤ ifsLambda Φ ^ n * dist x 0 := dist_wordMap_le hΦ_hyp ω x 0
      _ = ifsLambda Φ ^ n * |x| := by simp [Real.dist_eq]
      _ ≤ ifsLambda Φ ^ n * (2 * ifsRadius Φ) :=
          mul_le_mul_of_nonneg_left (mem_attractingInterval_iff_abs_le.mp hxK)
            (pow_nonneg (ifsLambda_nonneg Φ) n)
      _ = 2 * ifsRadius Φ * ifsLambda Φ ^ n := by ring
      _ < τ := hlt_τ
  exact not_lt_of_ge (hsep n (le_max_left m₀ N) ω hω_thick i) hclose

end Papers.arxiv_2211_14140
