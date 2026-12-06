module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Zhang, "On fractional sums of the
   divisor functions", arXiv:2207.00923, https://arxiv.org/abs/2207.00923, DOI:
   https://doi.org/10.1142/S1793042123500665. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2207_00923/README.md.
-/

public import PaperLib.NumberTheory.ExponentialSum.Monomial.JetExponentPair
public import PaperLib.NumberTheory.ExponentialSum.Monomial.VaalerSawtooth
public import Papers.arxiv_2207_00923.HyperbolaReduction

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Section 2 Vaaler Reduction, Dyadic $k$-Tuple Decomposition, Case I, and Bilinearization

This module formalizes the dyadic exponential-sum reduction in Section 2 of Wei Zhang,
*On fractional sums of the divisor functions*, `arXiv:2207.00923v1` (lines 296--380):

1. **Vaaler sawtooth reduction**: bounding sawtooth sums weighted by $\tau_k(d)$ via
   exponential sums $S_\delta$ (`abs_sum_Ioc_divisorCount_sawtooth_le`).
2. **Dyadic $k$-tuple factorization**: partitioning the $k$-fold
   divisor sum into dyadic boxes `boxExpSum`, sorting block indices by permutation invariance, and
   establishing the scale product bounds $\prod_i D_i \asymp D$.
3. **Case I ($D_k \ge D^{2/3}$, lines 327--346)**: unconditional van der Corput $(1/2, 1/2)$ bound
   via `CircleMethod.norm_sum_Ioc_stdExp_div_linear_add_le` (`sum_caseI_boxExpSum_le`).
4. **Case II & Case III bilinearization (lines 348--380)**: grouping sorted dyadic boxes with
   $D_k < D^{2/3}$ into balanced bilinear sums (`exists_bilinear_split_of_lt_two_thirds`) and
   further decomposing them into $\le k^2$ ordered dyadic sub-boxes with $M \ge N$ and
   $D^{1/2} / 2 \le M \le 2^k D^{2/3}$ (`exists_dyadic_bilinear_decomp_of_lt_two_thirds`).

## Main declarations

- `Papers.arxiv_2207_00923.abs_sum_Ioc_divisorCount_sawtooth_le`: Vaaler reduction.
- `Papers.arxiv_2207_00923.dyadicBlock`, `Papers.arxiv_2207_00923.dyadicBlockScale`,
  `Papers.arxiv_2207_00923.boxExpSum`,
  `Papers.arxiv_2207_00923.sum_Ioc_divisorCount_stdExp_eq_sum_boxes`,
  `Papers.arxiv_2207_00923.boxExpSum_perm`,
  `Papers.arxiv_2207_00923.exists_sorted_perm_boxExpSum`,
  `Papers.arxiv_2207_00923.prod_dyadicBlockScale_bounds_of_nonempty`,
  `Papers.arxiv_2207_00923.prod_dyadicBlockScale_bounds_of_boxExpSum_ne_zero`: dyadic $k$-tuple
  box decomposition.
- `Papers.arxiv_2207_00923.sum_caseI_boxExpSum_le`: Case I bound for $D_k \ge D^{2/3}$.
- `Papers.arxiv_2207_00923.exists_bilinear_split_of_lt_two_thirds`,
  `Papers.arxiv_2207_00923.exists_dyadic_bilinear_decomp_of_lt_two_thirds`: Case II & III
  combinatorial bilinearization and dyadic sub-box refinement.

## Source correspondence

`main.tex` (`arXiv:2207.00923v1`), Section 2 (lines 296--380):
- Equation `\label{c2}` (lines 299--306): `abs_sum_Ioc_divisorCount_sawtooth_le`.
- Equations `\label{k1}`, `\label{k2}` (lines 311--324): `dyadicBlock`, `dyadicBlockScale`,
  `boxExpSum`, `sum_Ioc_divisorCount_stdExp_eq_sum_boxes`, `boxExpSum_perm`,
  `exists_sorted_perm_boxExpSum`, `prod_dyadicBlockScale_bounds_of_nonempty`,
  `prod_dyadicBlockScale_bounds_of_boxExpSum_ne_zero`.
- Case I (lines 327--346): `sum_caseI_boxExpSum_le`.
- Case II & Case III (lines 348--380): `exists_bilinear_split_of_lt_two_thirds`,
  `exists_dyadic_bilinear_decomp_of_lt_two_thirds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_00923

/-! ### 1. Vaaler Sawtooth Reduction -/

section VaalerReduction

/-- **Vaaler sawtooth reduction for $\tau_k$-weighted sums** (Section 2, lines
299--306): for any $k, \delta, D_{\mathrm{lo}}, D_{\mathrm{hi}}, H \in \mathbb{N}$ and
$x \in \mathbb{R}$,
$$\Bigl|\sum_{D_{\mathrm{lo}} < d \le D_{\mathrm{hi}}}
    \tau_k(d)\,\psi\!\left(\frac{x}{d + \delta}\right)\Bigr| \le
  \frac{1}{2(H + 1)} \sum_{D_{\mathrm{lo}} < d \le D_{\mathrm{hi}}} \tau_k(d) +
  2 \sum_{h = 1}^{H} \frac{1}{h} \Bigl\|\sum_{D_{\mathrm{lo}} < d \le D_{\mathrm{hi}}}
    \tau_k(d)\,e\!\left(\frac{h x}{d + \delta}\right)\Bigr\|.$$ -/
theorem abs_sum_Ioc_divisorCount_sawtooth_le (k : ℕ) {x : ℝ} (δ D_lo D_hi H : ℕ) :
    |∑ d ∈ Finset.Ioc D_lo D_hi,
        (divisorCount k d : ℝ) * CircleMethod.sawtooth (x / ((d + δ : ℕ) : ℝ))| ≤
      (1 / (2 * ((H : ℝ) + 1))) * ∑ d ∈ Finset.Ioc D_lo D_hi, (divisorCount k d : ℝ) +
        2 * ∑ h ∈ Finset.Icc 1 H, (1 / (h : ℝ)) *
          ‖∑ d ∈ Finset.Ioc D_lo D_hi,
            (divisorCount k d : ℂ) *
              CircleMethod.stdExp ((h : ℝ) * x / ((d + δ : ℕ) : ℝ))‖ := by
  have hv := CircleMethod.abs_sum_mul_sawtooth_le_vaaler (Finset.Ioc D_lo D_hi)
    (fun d ↦ (divisorCount k d : ℝ)) (fun d ↦ x / ((d + δ : ℕ) : ℝ))
    (fun _ _ ↦ Nat.cast_nonneg _) H
  refine hv.trans_eq ?_
  rw [one_div]; congr 2
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [one_div]; congr 2
  exact Finset.sum_congr rfl fun d _ ↦ by rw [Complex.ofReal_natCast, mul_div_assoc]

end VaalerReduction

/-! ### 2. Dyadic $k$-Tuple Box Decomposition -/

section DyadicBoxes

/-- The $r$-th dyadic block of positive integers: `{1}` for $r = 0$, and $(2^{r-1}, 2^r]$ for
$r \ge 1$. -/
def dyadicBlock (r : ℕ) : Finset ℕ :=
  if r = 0 then {1} else Finset.Ioc (2 ^ (r - 1)) (2 ^ r)

/-- Definitional unfolding of `dyadicBlock`. -/
theorem dyadicBlock_def (r : ℕ) :
    dyadicBlock r = if r = 0 then {1} else Finset.Ioc (2 ^ (r - 1)) (2 ^ r) := by rfl

/-- The zeroth dyadic block is `{1}`. -/
@[simp, grind =]
theorem dyadicBlock_zero : dyadicBlock 0 = {1} := by simp [dyadicBlock_def]

/-- For $r + 1$, the dyadic block is $(2^r, 2^{r + 1}]$. -/
@[simp, grind =]
theorem dyadicBlock_succ (r : ℕ) : dyadicBlock (r + 1) = Finset.Ioc (2 ^ r) (2 ^ (r + 1)) := by
  simp [dyadicBlock_def]

/-- Lower scale $D_r$ of the $r$-th dyadic block: $1/2$ for $r = 0$, and $2^{r-1}$ for $r \ge 1$.
Every element $d \in \mathrm{dyadicBlock}(r)$ satisfies $D_r < d \le 2 D_r$. -/
noncomputable def dyadicBlockScale (r : ℕ) : ℝ :=
  if r = 0 then 1 / 2 else (2 : ℝ) ^ (r - 1)

/-- Definitional unfolding of `dyadicBlockScale`. -/
theorem dyadicBlockScale_def (r : ℕ) :
    dyadicBlockScale r = if r = 0 then 1 / 2 else (2 : ℝ) ^ (r - 1) := by rfl

/-- Scale of the zeroth dyadic block is $1/2$. -/
@[simp, grind =]
theorem dyadicBlockScale_zero : dyadicBlockScale 0 = 1 / 2 := by simp [dyadicBlockScale_def]

/-- Scale of the $(r + 1)$-st dyadic block is $2^r$. -/
@[simp, grind =]
theorem dyadicBlockScale_succ (r : ℕ) : dyadicBlockScale (r + 1) = (2 : ℝ) ^ r := by
  simp [dyadicBlockScale_def]

/-- Strict positivity of `dyadicBlockScale`. -/
theorem dyadicBlockScale_pos (r : ℕ) : 0 < dyadicBlockScale r := by
  cases r with
  | zero => rw [dyadicBlockScale_zero]; norm_num
  | succ r => rw [dyadicBlockScale_succ]; positivity

/-- Monotonicity of `dyadicBlockScale`. -/
theorem dyadicBlockScale_mono : Monotone dyadicBlockScale := by
  intro a b hab
  cases a with
  | zero =>
    cases b with
    | zero => exact le_rfl
    | succ b =>
      rw [dyadicBlockScale_zero, dyadicBlockScale_succ]
      linarith [one_le_pow₀ (a := (2 : ℝ)) (n := b) (by norm_num)]
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      rw [dyadicBlockScale_succ, dyadicBlockScale_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Every element of `dyadicBlock r` is positive ($\ge 1$). -/
theorem mem_dyadicBlock_pos {r d : ℕ} (hd : d ∈ dyadicBlock r) : 1 ≤ d := by
  cases r with
  | zero => simp only [dyadicBlock_zero, Finset.mem_singleton] at hd; omega
  | succ r =>
    simp only [dyadicBlock_succ, Finset.mem_Ioc] at hd
    have := Nat.one_le_pow r 2 (by norm_num); omega

/-- Two-sided dyadic scale bounds $D_r < d \le 2 D_r$ for every $d \in \mathrm{dyadicBlock}(r)$. -/
theorem mem_dyadicBlock_bounds {r d : ℕ} (hd : d ∈ dyadicBlock r) :
    dyadicBlockScale r < (d : ℝ) ∧ (d : ℝ) ≤ 2 * dyadicBlockScale r := by
  cases r with
  | zero =>
    simp only [dyadicBlock_zero, Finset.mem_singleton] at hd
    subst hd; rw [dyadicBlockScale_zero]; norm_num
  | succ r =>
    simp only [dyadicBlock_succ, Finset.mem_Ioc] at hd
    rw [dyadicBlockScale_succ]
    have h2 : (d : ℝ) ≤ ((2 ^ (r + 1) : ℕ) : ℝ) := by exact_mod_cast hd.2
    push_cast at h2
    exact ⟨by exact_mod_cast hd.1, h2.trans_eq (pow_succ' (2 : ℝ) r)⟩

/-- Cardinality bound $\#\mathrm{dyadicBlock}(r) \le 2 D_r$. -/
theorem card_dyadicBlock_le (r : ℕ) : ((dyadicBlock r).card : ℝ) ≤ 2 * dyadicBlockScale r := by
  cases r with
  | zero => rw [dyadicBlock_zero, dyadicBlockScale_zero]; norm_num
  | succ r =>
    rw [dyadicBlock_succ, dyadicBlockScale_succ, Nat.card_Ioc,
      show 2 ^ (r + 1) - 2 ^ r = 2 ^ r by rw [pow_succ']; omega, Nat.cast_pow, Nat.cast_ofNat]
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ r by positivity]

/-- Pairwise disjointness of the dyadic blocks `dyadicBlock r`. -/
theorem pairwiseDisjoint_dyadicBlock : Set.PairwiseDisjoint (Set.univ : Set ℕ) dyadicBlock := by
  have hlt : ∀ {u v : ℕ}, u < v → Disjoint (dyadicBlock u) (dyadicBlock v) := by
    intro u v huv
    rw [Finset.disjoint_left]
    intro d hdu hdv
    have hle_u : d ≤ 2 ^ u := by
      cases u with
      | zero => simp only [dyadicBlock_zero, Finset.mem_singleton] at hdu; omega
      | succ u => exact (Finset.mem_Ioc.mp (by simpa [dyadicBlock_succ] using hdu)).2
    obtain ⟨v', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
    have hgt_v : 2 ^ v' < d := (Finset.mem_Ioc.mp (by simpa [dyadicBlock_succ] using hdv)).1
    have hpow : 2 ^ u ≤ 2 ^ v' := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  intro a _ b _ hab
  rcases lt_or_gt_of_ne hab with h | h
  · exact hlt h
  · exact (hlt h).symm

/-- Exact dyadic partition $\bigcup_{r = 0}^L \mathrm{dyadicBlock}(r) = [1, 2^L]$. -/
theorem biUnion_range_dyadicBlock_eq_Icc (L : ℕ) :
    (Finset.range (L + 1)).biUnion dyadicBlock = Finset.Icc 1 (2 ^ L) := by
  induction L with
  | zero => ext d; simp [dyadicBlock_zero]
  | succ L ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih, dyadicBlock_succ]
    ext d; simp only [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Icc]
    have h1 := Nat.one_le_pow L 2 (by norm_num)
    have h2 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.le_succ L)
    omega

/-- Dyadic $k$-tuple box exponential sum
$\sum_{d_i \in \mathrm{dyadicBlock}(r_i),\; D_{\mathrm{lo}} < \prod d_i \le D_{\mathrm{hi}}}
e\!\left(\frac{h x}{\prod d_i + \delta}\right)$. -/
noncomputable def boxExpSum {k : ℕ} (r : Fin k → ℕ) (D_lo D_hi : ℕ) (x : ℝ) (δ h : ℕ) : ℂ :=
  ∑ d ∈ (Fintype.piFinset fun i : Fin k ↦ dyadicBlock (r i)).filter
      (fun d ↦ D_lo < (∏ i, d i) ∧ (∏ i, d i) ≤ D_hi),
    CircleMethod.stdExp ((h : ℝ) * x / (((∏ i, d i) + δ : ℕ) : ℝ))

/-- Definitional unfolding of `boxExpSum`. -/
theorem boxExpSum_def {k : ℕ} (r : Fin k → ℕ) (D_lo D_hi : ℕ) (x : ℝ) (δ h : ℕ) :
    boxExpSum r D_lo D_hi x δ h =
      ∑ d ∈ (Fintype.piFinset fun i : Fin k ↦ dyadicBlock (r i)).filter
          (fun d ↦ D_lo < (∏ i, d i) ∧ (∏ i, d i) ≤ D_hi),
        CircleMethod.stdExp ((h : ℝ) * x / (((∏ i, d i) + δ : ℕ) : ℝ)) := by rfl

/-- **Exact dyadic $k$-tuple box decomposition** (Section 2, lines 311--324):
$$\sum_{D_{\mathrm{lo}} < d \le D_{\mathrm{hi}}} \tau_k(d)\,
  e\!\left(\frac{h x}{d + \delta}\right) =
  \sum_{r \in \{0, \dots, \lfloor \log_2 D_{\mathrm{hi}} \rfloor + 1\}^k}
    \mathrm{boxExpSum}(r, D_{\mathrm{lo}}, D_{\mathrm{hi}}, x, \delta, h).$$ -/
theorem sum_Ioc_divisorCount_stdExp_eq_sum_boxes (k D_lo D_hi : ℕ) (x : ℝ) (δ h : ℕ) :
    ∑ d ∈ Finset.Ioc D_lo D_hi,
        (divisorCount k d : ℂ) * CircleMethod.stdExp ((h : ℝ) * x / ((d + δ : ℕ) : ℝ)) =
      ∑ r ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.range (Nat.log 2 D_hi + 2)),
        boxExpSum r D_lo D_hi x δ h := by
  set L : ℕ := Nat.log 2 D_hi + 1
  set M : ℕ := 2 ^ L
  have hD_le_M : D_hi ≤ M := (Nat.lt_pow_succ_log_self one_lt_two D_hi).le
  set T : Finset (Fin k → ℕ) :=
    (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 M).filter
      (fun d ↦ D_lo < (∏ i, d i) ∧ (∏ i, d i) ≤ D_hi)
  have hLHS : ∑ d ∈ Finset.Ioc D_lo D_hi,
        (divisorCount k d : ℂ) * CircleMethod.stdExp ((h : ℝ) * x / ((d + δ : ℕ) : ℝ)) =
      ∑ d ∈ T, CircleMethod.stdExp ((h : ℝ) * x / (((∏ i, d i) + δ : ℕ) : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (fun d hd ↦ Finset.mem_Ioc.mpr (Finset.mem_filter.mp hd).2)]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Ioc] at hn
    have hfib : T.filter (fun d ↦ (∏ i, d i) = n) =
        (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter (fun d ↦ (∏ i, d i) = n) := by
      ext d; simp only [T, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨fun ⟨⟨hd, _⟩, hp⟩ ↦ ⟨fun i ↦ ⟨(hd i).1,
        Nat.le_of_dvd (by omega) (hp ▸ Finset.dvd_prod_of_mem d (Finset.mem_univ i))⟩, hp⟩,
        fun ⟨hd, hp⟩ ↦ ⟨⟨fun i ↦ ⟨(hd i).1, (hd i).2.trans (hn.2.trans hD_le_M)⟩,
          hp.symm ▸ hn⟩, hp⟩⟩
    rw [Finset.sum_congr rfl (fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]), hfib,
      Finset.sum_const, nsmul_eq_mul, divisorCount_eq_card_prod_tuples k (by omega)]
  set R : Finset (Fin k → ℕ) := Fintype.piFinset fun _ : Fin k ↦ Finset.range (L + 1)
  have hpi_eq : (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 M) =
      R.biUnion (fun r ↦ Fintype.piFinset fun i : Fin k ↦ dyadicBlock (r i)) := by
    ext d; simp only [Fintype.mem_piFinset, Finset.mem_biUnion, R, Finset.mem_range]
    refine ⟨fun hd ↦ ?_, fun ⟨r, hr, hmem⟩ i ↦
      biUnion_range_dyadicBlock_eq_Icc L ▸ Finset.mem_biUnion.mpr
        ⟨r i, Finset.mem_range.mpr (hr i), hmem i⟩⟩
    have hex : ∀ i : Fin k, ∃ r < L + 1, d i ∈ dyadicBlock r := fun i ↦ by
      have hm : d i ∈ (Finset.range (L + 1)).biUnion dyadicBlock :=
        (biUnion_range_dyadicBlock_eq_Icc L).symm ▸ hd i
      simpa [Finset.mem_biUnion, Finset.mem_range] using hm
    choose r hr hmem using hex; exact ⟨r, hr, hmem⟩
  have hT_eq : T = R.biUnion (fun r ↦ (Fintype.piFinset fun i : Fin k ↦ dyadicBlock (r i)).filter
      (fun d ↦ D_lo < (∏ i, d i) ∧ (∏ i, d i) ≤ D_hi)) := by
    ext d; simp only [T, Finset.mem_filter, Finset.mem_biUnion, hpi_eq]
    exact ⟨fun ⟨⟨r, hr, hd⟩, hc⟩ ↦ ⟨r, hr, hd, hc⟩, fun ⟨r, hr, hd, hc⟩ ↦ ⟨⟨r, hr, hd⟩, hc⟩⟩
  have hdisj : (R : Set (Fin k → ℕ)).PairwiseDisjoint
      (fun r ↦ (Fintype.piFinset fun i : Fin k ↦ dyadicBlock (r i)).filter
        (fun d ↦ D_lo < (∏ i, d i) ∧ (∏ i, d i) ≤ D_hi)) := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]; intro d hd₁ hd₂
    have hdiff : ∃ i : Fin k, r₁ i ≠ r₂ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hdiff
    exact Finset.disjoint_left.mp
      (pairwiseDisjoint_dyadicBlock (Set.mem_univ _) (Set.mem_univ _) hi)
      (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd₁).1 i)
      (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd₂).1 i)
  rw [hLHS, hT_eq, Finset.sum_biUnion hdisj]; rfl

/-- Permutation invariance of `boxExpSum`: permuting the dyadic block indices leaves the box sum
unchanged. -/
theorem boxExpSum_perm {k : ℕ} (r : Fin k → ℕ) (σ : Equiv.Perm (Fin k))
    (D_lo D_hi : ℕ) (x : ℝ) (δ h : ℕ) :
    boxExpSum (r ∘ σ) D_lo D_hi x δ h = boxExpSum r D_lo D_hi x δ h := by
  rw [boxExpSum_def, boxExpSum_def]
  refine Finset.sum_bij (fun d _ ↦ d ∘ σ.symm) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Function.comp_apply] at hd ⊢
    exact ⟨fun j ↦ by simpa using hd.1 (σ.symm j), by rw [Equiv.prod_comp σ.symm d]; exact hd.2⟩
  · intro d₁ _ d₂ _ heq; ext i; simpa [Function.comp_apply] using congrFun heq (σ i)
  · intro d hd
    refine ⟨d ∘ σ, ?_, by ext j; simp [Function.comp_apply]⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Function.comp_apply] at hd ⊢
    exact ⟨fun i ↦ hd.1 (σ i), by rw [Equiv.prod_comp σ d]; exact hd.2⟩
  · intro d _; simp only [Function.comp_apply, Equiv.prod_comp σ.symm d]

/-- Sorting reduction: for every $r : \mathrm{Fin}\,k \to \mathbb{N}$, there exists
a monotone rearrangement $r'$ with the exact same `boxExpSum` for all parameters. -/
theorem exists_sorted_perm_boxExpSum {k : ℕ} (r : Fin k → ℕ) :
    ∃ r' : Fin k → ℕ, Monotone r' ∧
      ∀ (D_lo D_hi : ℕ) (x : ℝ) (δ h : ℕ),
        boxExpSum r D_lo D_hi x δ h = boxExpSum r' D_lo D_hi x δ h :=
  ⟨r ∘ Tuple.sort r, Tuple.monotone_sort r,
    fun D_lo D_hi x δ h ↦ (boxExpSum_perm r (Tuple.sort r) D_lo D_hi x δ h).symm⟩

/-- **Scale product bounds** for any nonempty dyadic box in $(\lfloor D \rfloor_+,
D_{\mathrm{hi}}]$ with $D_{\mathrm{hi}} \le \lfloor 2 D \rfloor_+$:
$D / 2^k \le \prod_i D_i \le 2 D$. -/
theorem prod_dyadicBlockScale_bounds_of_nonempty {k : ℕ} {r : Fin k → ℕ} {D : ℝ} (hD : 0 ≤ D)
    {D_hi : ℕ} (hD_hi : D_hi ≤ ⌊2 * D⌋₊)
    (hne : ((Fintype.piFinset fun i : Fin k ↦ dyadicBlock (r i)).filter
      (fun d ↦ ⌊D⌋₊ < (∏ i, d i) ∧ (∏ i, d i) ≤ D_hi)).Nonempty) :
    D / (2 : ℝ) ^ k ≤ ∏ i : Fin k, dyadicBlockScale (r i) ∧
      ∏ i : Fin k, dyadicBlockScale (r i) ≤ 2 * D := by
  obtain ⟨d, hd⟩ := hne
  simp only [Finset.mem_filter, Fintype.mem_piFinset] at hd
  have hlo : ∏ i : Fin k, dyadicBlockScale (r i) ≤ ((∏ i : Fin k, d i : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    exact Finset.prod_le_prod₀ (fun i _ ↦ (dyadicBlockScale_pos (r i)).le)
      (fun i _ ↦ (mem_dyadicBlock_bounds (hd.1 i)).1.le)
  have hhi : ((∏ i : Fin k, d i : ℕ) : ℝ) ≤ (2 : ℝ) ^ k * ∏ i : Fin k, dyadicBlockScale (r i) := by
    rw [Nat.cast_prod]
    calc ∏ i : Fin k, (d i : ℝ)
        ≤ ∏ i : Fin k, (2 * dyadicBlockScale (r i)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
            (fun i _ ↦ (mem_dyadicBlock_bounds (hd.1 i)).2)
      _ = (2 : ℝ) ^ k * ∏ i : Fin k, dyadicBlockScale (r i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hD_lt : D < ((∏ i : Fin k, d i : ℕ) : ℝ) :=
    (Nat.lt_floor_add_one D).trans_le (by exact_mod_cast (by omega : ⌊D⌋₊ + 1 ≤ ∏ i, d i))
  have hprod_le : ((∏ i : Fin k, d i : ℕ) : ℝ) ≤ 2 * D :=
    (by exact_mod_cast hd.2.2 : ((∏ i : Fin k, d i : ℕ) : ℝ) ≤ D_hi).trans
      ((by exact_mod_cast hD_hi : (D_hi : ℝ) ≤ ⌊2 * D⌋₊).trans (Nat.floor_le (by linarith)))
  exact ⟨(div_le_iff₀ (by positivity)).mpr (by linarith), hlo.trans hprod_le⟩

/-- Scale product bounds whenever `boxExpSum r ⌊D⌋₊ D_hi x δ h ≠ 0`. -/
theorem prod_dyadicBlockScale_bounds_of_boxExpSum_ne_zero {k : ℕ} {r : Fin k → ℕ}
    {D x : ℝ} (hD : 0 ≤ D) {D_hi δ h : ℕ} (hD_hi : D_hi ≤ ⌊2 * D⌋₊)
    (hne : boxExpSum r ⌊D⌋₊ D_hi x δ h ≠ 0) :
    D / (2 : ℝ) ^ k ≤ ∏ i : Fin k, dyadicBlockScale (r i) ∧
      ∏ i : Fin k, dyadicBlockScale (r i) ≤ 2 * D :=
  prod_dyadicBlockScale_bounds_of_nonempty hD hD_hi
    (Finset.nonempty_of_sum_ne_zero (by rwa [← boxExpSum_def]))

end DyadicBoxes

/-! ### 3. Case I ($D_k \ge D^{2/3}$, lines 327--346) -/

section CaseI

private lemma sum_Icc_rpow_neg_half_le (H : ℕ) :
    ∑ h ∈ Finset.Icc 1 H, (h : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2 * (H : ℝ) ^ ((1 : ℝ) / 2) := by
  have hstep : ∀ h : ℕ, 1 ≤ h →
      (h : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2 * (Real.sqrt (h : ℝ) - Real.sqrt ((h - 1 : ℕ) : ℝ)) := by
    intro h hh
    have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr hh
    have hsq_pos : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr hh_pos
    have hle_sq := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le h 1 : ((h - 1 : ℕ) : ℝ) ≤ h)
    have hdiff : (Real.sqrt (h : ℝ) - Real.sqrt ((h - 1 : ℕ) : ℝ)) *
        (Real.sqrt (h : ℝ) + Real.sqrt ((h - 1 : ℕ) : ℝ)) = 1 := by
      have hsub1 : (h : ℝ) - ((h - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub hh, Nat.cast_one]; ring
      nlinarith [Real.mul_self_sqrt hh_pos.le,
        Real.mul_self_sqrt (Nat.cast_nonneg (h - 1) : (0 : ℝ) ≤ ((h - 1 : ℕ) : ℝ))]
    rw [show (h : ℝ) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt (h : ℝ) by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hh_pos.le,
        ← Real.sqrt_eq_rpow, one_div], div_le_iff₀ hsq_pos]
    nlinarith
  calc ∑ h ∈ Finset.Icc 1 H, (h : ℝ) ^ (-(1 : ℝ) / 2)
      ≤ ∑ h ∈ Finset.Icc 1 H, 2 * (Real.sqrt (h : ℝ) - Real.sqrt ((h - 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun h hh ↦ hstep h (Finset.mem_Icc.mp hh).1
    _ = 2 * ∑ h ∈ Finset.range H, (Real.sqrt ((h + 1 : ℕ) : ℝ) - Real.sqrt (h : ℝ)) := by
        rw [← Finset.mul_sum]; congr 1
        induction H with
        | zero => simp
        | succ H ih =>
          rw [show Finset.Icc 1 (H + 1) = insert (H + 1) (Finset.Icc 1 H) by
            ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp), Finset.sum_range_succ, ih, Nat.add_sub_cancel, add_comm]
    _ = 2 * (H : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Finset.sum_range_sub (fun n : ℕ ↦ Real.sqrt (n : ℝ)) H, Nat.cast_zero,
          Real.sqrt_zero, sub_zero, Real.sqrt_eq_rpow]

private lemma sum_Icc_inv_sq_le (H : ℕ) :
    ∑ h ∈ Finset.Icc 1 H, (1 : ℝ) / (h : ℝ) ^ 2 ≤ 2 := by
  have htele : ∀ n : ℕ, 1 ≤ n → ∑ h ∈ Finset.Icc 1 n, (1 : ℝ) / (h : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ihm =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        rw [show (1 : ℝ) / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) =
            1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) by
          push_cast; field_simp [hm_pos.ne', hm1_pos.ne']; ring]
        refine div_le_div_of_nonneg_left zero_le_one (mul_pos hm_pos hm1_pos) ?_
        have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
        nlinarith
      linarith
  cases H with
  | zero => simp
  | succ H =>
    have := htele (H + 1) (Nat.succ_pos H)
    have : (0 : ℝ) ≤ 1 / ((H + 1 : ℕ) : ℝ) := by positivity
    linarith

private lemma boxExpSum_succ_eq_double_sum {m : ℕ} (r : Fin (m + 1) → ℕ)
    (D_lo D_hi : ℕ) (x : ℝ) (δ h : ℕ) :
    boxExpSum r D_lo D_hi x δ h =
      ∑ d' ∈ Fintype.piFinset (fun i : Fin m ↦ dyadicBlock (r i.castSucc)),
        ∑ n ∈ (dyadicBlock (r (Fin.last m))).filter
            (fun n ↦ D_lo < (∏ i, d' i) * n ∧ (∏ i, d' i) * n ≤ D_hi),
          CircleMethod.stdExp ((h : ℝ) * x / (((∏ i, d' i) * n + δ : ℕ) : ℝ)) := by
  rw [boxExpSum_def, Finset.sum_filter]
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun d _ ↦ (Fin.init d, d (Fin.last m))) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Fintype.mem_piFinset, Finset.mem_product] at hd ⊢
    exact ⟨fun i ↦ hd i.castSucc, hd (Fin.last m)⟩
  · intro d₁ _ d₂ _ heq
    rw [Prod.mk.injEq] at heq
    rw [← Fin.snoc_init_self d₁, ← Fin.snoc_init_self d₂, heq.1, heq.2]
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp
    refine ⟨Fin.snoc p.1 p.2, Fintype.mem_piFinset.mpr
      (Fin.lastCases (by simpa using hp.2) (fun j ↦ by simpa using hp.1 j)), by simp⟩
  · intro d _
    simp only [Fin.init, ← Fin.prod_univ_castSucc]

/-- **Case I bound ($D_k \ge D^{2/3}$, Section 2, lines 327--346)**: when the largest dyadic block
scale satisfies $D_k \ge D^{2/3}$ ($D \ge 4$, $x \ge 1$,
$D_{\mathrm{hi}} \le \lfloor 2 D \rfloor_+$, $\delta \le 1$), van der Corput's $(1/2, 1/2)$ bound
`CircleMethod.norm_sum_Ioc_stdExp_div_linear_add_le` yields
$$\sum_{h = 1}^{H} \frac{1}{h} \bigl\|\mathrm{boxExpSum}(r, \lfloor D \rfloor_+, D_{\mathrm{hi}},
    x, \delta, h)\bigr\| \le
  40000 \cdot 2^k \bigl(H^{1/2} x^{1/2} D^{-1/6} + D^2 / x\bigr).$$ -/
theorem sum_caseI_boxExpSum_le {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    {D x : ℝ} (hD : 4 ≤ D) (hx : 1 ≤ x)
    {D_hi : ℕ} (hD_hi : D_hi ≤ ⌊2 * D⌋₊) {δ H : ℕ} (hδ : δ ≤ 1)
    (hDk : D ^ ((2 : ℝ) / 3) ≤ dyadicBlockScale (r ⟨k - 1, by omega⟩)) :
    ∑ h ∈ Finset.Icc 1 H, (1 / (h : ℝ)) * ‖boxExpSum r ⌊D⌋₊ D_hi x δ h‖ ≤
      40000 * (2 : ℝ) ^ k *
        ((H : ℝ) ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) * D ^ (-(1 : ℝ) / 6) + D ^ 2 / x) := by
  have hD_pos : 0 < D := by linarith
  have hx_pos : 0 < x := by linarith
  by_cases hne : ((Fintype.piFinset fun i : Fin k ↦ dyadicBlock (r i)).filter
      (fun d ↦ ⌊D⌋₊ < (∏ i, d i) ∧ (∏ i, d i) ≤ D_hi)).Nonempty
  swap
  · have hzero : ∀ h, boxExpSum r ⌊D⌋₊ D_hi x δ h = 0 := fun h ↦ by
      rw [boxExpSum_def, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    simp_rw [hzero, norm_zero, mul_zero, Finset.sum_const_zero]; positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [show (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m by ext; simp] at hDk
  set D_k : ℝ := dyadicBlockScale (r (Fin.last m))
  have hDk_gt_two : 2 < D_k := by
    have h4pow : (2 : ℝ) < (4 : ℝ) ^ ((2 : ℝ) / 3) := by
      have hcube : (2 : ℝ) ^ (3 : ℕ) < ((4 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((4 : ℝ) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num)]
        norm_num
      by_contra! hle
      linarith [pow_le_pow_left₀ (by positivity) hle 3]
    exact h4pow.trans_le ((Real.rpow_le_rpow (by norm_num) hD (by norm_num)).trans hDk)
  have hr_last_ge : 3 ≤ r (Fin.last m) := by
    by_contra! hlt
    interval_cases hr0 : r (Fin.last m) <;> (
      simp only [D_k, hr0, dyadicBlockScale_zero, dyadicBlockScale_succ,
        pow_zero, pow_one] at hDk_gt_two
      linarith)
  set N_k : ℕ := 2 ^ (r (Fin.last m) - 1)
  have hNk_ge : 4 ≤ N_k := by
    simpa [N_k] using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 2 ≤ r (Fin.last m) - 1)
  have hDk_eq : D_k = (N_k : ℝ) := by
    dsimp [D_k, N_k]; rw [dyadicBlockScale_def, ite_eq_right_iff.mpr (by omega), Nat.cast_pow]
    norm_num
  have hblk_last : dyadicBlock (r (Fin.last m)) = Finset.Ioc N_k (2 * N_k) := by
    rw [dyadicBlock_def, ite_eq_right_iff.mpr (by omega),
      show 2 ^ r (Fin.last m) = 2 * N_k by
        dsimp [N_k]; rw [← pow_succ', show r (Fin.last m) - 1 + 1 = r (Fin.last m) by omega]]
  have hDk_pos : 0 < D_k := by linarith
  have hprod_hi : (∏ i : Fin m, dyadicBlockScale (r i.castSucc)) * D_k ≤ 2 * D := by
    have hbd := (prod_dyadicBlockScale_bounds_of_nonempty hD_pos.le hD_hi hne).2
    rwa [Fin.prod_univ_castSucc] at hbd
  set S_init : Finset (Fin m → ℕ) := Fintype.piFinset fun i : Fin m ↦ dyadicBlock (r i.castSucc)
  have hcard_init : (S_init.card : ℝ) ≤ (2 : ℝ) ^ (m + 1) * D / D_k := by
    calc (S_init.card : ℝ)
        = ∏ i : Fin m, ((dyadicBlock (r i.castSucc)).card : ℝ) := by
          dsimp [S_init]; rw [Fintype.card_piFinset, Nat.cast_prod]
      _ ≤ ∏ i : Fin m, (2 * dyadicBlockScale (r i.castSucc)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
            (fun i _ ↦ card_dyadicBlock_le (r i.castSucc))
      _ = (2 : ℝ) ^ m * ∏ i : Fin m, dyadicBlockScale (r i.castSucc) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (2 : ℝ) ^ m * (2 * D / D_k) :=
          mul_le_mul_of_nonneg_left ((le_div_iff₀ hDk_pos).mpr hprod_hi) (by positivity)
      _ = (2 : ℝ) ^ (m + 1) * D / D_k := by rw [pow_succ]; ring
  have hinner : ∀ (h : ℕ), 1 ≤ h → ∀ d' ∈ S_init,
      ‖∑ n ∈ (dyadicBlock (r (Fin.last m))).filter
          (fun n ↦ ⌊D⌋₊ < (∏ i, d' i) * n ∧ (∏ i, d' i) * n ≤ D_hi),
        CircleMethod.stdExp ((h : ℝ) * x / (((∏ i, d' i) * n + δ : ℕ) : ℝ))‖ ≤
        5000 * (2 * (h : ℝ) ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) * D ^ (-(1 : ℝ) / 2) +
          4 * D * D_k / ((h : ℝ) * x)) := by
    intro h hh d' hd'
    set prod' : ℕ := ∏ i : Fin m, d' i
    have hprod'_pos : 1 ≤ prod' :=
      Finset.one_le_prod fun i _ ↦ mem_dyadicBlock_pos (Fintype.mem_piFinset.mp hd' i)
    set A_lo : ℕ := max N_k (⌊D⌋₊ / prod')
    set A_hi : ℕ := min (2 * N_k) (D_hi / prod')
    have hfilt_eq : (dyadicBlock (r (Fin.last m))).filter
        (fun n ↦ ⌊D⌋₊ < prod' * n ∧ prod' * n ≤ D_hi) = Finset.Ioc A_lo A_hi := by
      ext n
      simp only [hblk_last, Finset.mem_filter, Finset.mem_Ioc, A_lo, A_hi, max_lt_iff, le_min_iff]
      rw [mul_comm prod' n, Nat.div_lt_iff_lt_mul (by omega : 0 < prod'),
        Nat.le_div_iff_mul_le (by omega : 0 < prod')]
      tauto
    rw [hfilt_eq]
    rcases le_or_gt A_hi A_lo with hle | hlt
    · rw [Finset.Ioc_eq_empty (not_lt.mpr hle), Finset.sum_empty, norm_zero]; positivity
    · have hB_ge_Nk : N_k ≤ A_lo := le_max_left _ _
      have hAhi_le : A_hi ≤ 2 * N_k := min_le_left _ _
      have hB_ge1 : (1 : ℝ) ≤ (A_lo : ℝ) := by exact_mod_cast (by omega : 1 ≤ A_lo)
      have hh'_ge1 : (1 : ℝ) ≤ ((A_hi - A_lo : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ A_hi - A_lo)
      have hh'_le_B : ((A_hi - A_lo : ℕ) : ℝ) ≤ (A_lo : ℝ) := by
        exact_mod_cast (by omega : A_hi - A_lo ≤ A_lo)
      have hδ_le : (δ : ℝ) ≤ (prod' : ℝ) * (A_lo : ℝ) :=
        (by exact_mod_cast hδ : (δ : ℝ) ≤ 1).trans
          (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hprod'_pos) hB_ge1)
      have hvdc := CircleMethod.norm_sum_Ioc_stdExp_div_linear_add_le
        (c := (h : ℝ) * x) (m := (prod' : ℝ)) (δ := (δ : ℝ)) (B := (A_lo : ℝ))
        (h := ((A_hi - A_lo : ℕ) : ℝ))
        (mul_pos (Nat.cast_pos.mpr hh) hx_pos) (Nat.cast_pos.mpr hprod'_pos)
        hB_ge1 hh'_ge1 hh'_le_B (Nat.cast_nonneg δ) hδ_le
      have hfl_add : ⌊(A_lo : ℝ) + ((A_hi - A_lo : ℕ) : ℝ)⌋₊ = A_hi := by
        rw [Nat.cast_sub hlt.le, add_sub_cancel, Nat.floor_natCast]
      rw [Nat.floor_natCast, hfl_add] at hvdc
      rw [Finset.sum_congr rfl fun n _ ↦ by push_cast; rfl]
      refine hvdc.trans ?_
      have hAhi_mem : ⌊D⌋₊ < prod' * A_hi ∧ prod' * A_hi ≤ D_hi := by
        have h1 : ⌊D⌋₊ / prod' < A_hi := lt_of_le_of_lt (le_max_right _ _) hlt
        have h2 : A_hi ≤ D_hi / prod' := min_le_right _ _
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < prod')] at h1
        rw [Nat.le_div_iff_mul_le (by omega : 0 < prod')] at h2
        exact ⟨by rwa [mul_comm], by rwa [mul_comm]⟩
      have hmB_lo : D / 2 ≤ (prod' : ℝ) * (A_lo : ℝ) := by
        have hD_lt : D < (prod' : ℝ) * (A_hi : ℝ) :=
          (Nat.lt_floor_add_one D).trans_le
            (by exact_mod_cast (by omega : ⌊D⌋₊ + 1 ≤ prod' * A_hi))
        have h2B : (A_hi : ℝ) ≤ 2 * (A_lo : ℝ) := by exact_mod_cast (by omega : A_hi ≤ 2 * A_lo)
        nlinarith [show (0 : ℝ) < (prod' : ℝ) from Nat.cast_pos.mpr hprod'_pos]
      have hmB_hi : (prod' : ℝ) * (A_lo : ℝ) ≤ 2 * D := by
        have h1 : (prod' : ℝ) * (A_lo : ℝ) ≤ (prod' : ℝ) * (A_hi : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hlt.le) (Nat.cast_nonneg prod')
        have h2 : (prod' : ℝ) * (A_hi : ℝ) ≤ (D_hi : ℝ) := by exact_mod_cast hAhi_mem.2
        have h3 : (D_hi : ℝ) ≤ 2 * D :=
          (by exact_mod_cast hD_hi : (D_hi : ℝ) ≤ ⌊2 * D⌋₊).trans (Nat.floor_le (by linarith))
        linarith
      have hB_le_2Dk : (A_lo : ℝ) ≤ 2 * D_k := by
        rw [hDk_eq]; exact_mod_cast (by omega : A_lo ≤ 2 * N_k)
      have hterm1 : ((h : ℝ) * x / ((prod' : ℝ) * (A_lo : ℝ))) ^ ((1 : ℝ) / 2) ≤
          2 * (h : ℝ) ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) * D ^ (-(1 : ℝ) / 2) := by
        have hdiv : (h : ℝ) * x / ((prod' : ℝ) * (A_lo : ℝ)) ≤ 2 * (h : ℝ) * x / D :=
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hmB_lo).trans_eq (by ring)
        calc ((h : ℝ) * x / ((prod' : ℝ) * (A_lo : ℝ))) ^ ((1 : ℝ) / 2)
            ≤ (2 * (h : ℝ) * x / D) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
          _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * (h : ℝ) ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) *
                D ^ (-(1 : ℝ) / 2) := by
              rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by norm_num) (by positivity),
                Real.inv_rpow hD_pos.le, ← Real.rpow_neg hD_pos.le,
                show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring]
          _ ≤ 2 * (h : ℝ) ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) * D ^ (-(1 : ℝ) / 2) := by
              have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 :=
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq
                  (Real.rpow_one 2)
              nlinarith [show 0 ≤ (h : ℝ) ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) *
                D ^ (-(1 : ℝ) / 2) by positivity]
      have hterm2 : (prod' : ℝ) * (A_lo : ℝ) ^ 2 / ((h : ℝ) * x) ≤
          4 * D * D_k / ((h : ℝ) * x) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [show (prod' : ℝ) * (A_lo : ℝ) ^ 2 = ((prod' : ℝ) * (A_lo : ℝ)) * (A_lo : ℝ) by ring]
        nlinarith [show 0 ≤ (A_lo : ℝ) by linarith]
      linarith
  have hbox_le : ∀ h ∈ Finset.Icc 1 H,
      (1 / (h : ℝ)) * ‖boxExpSum r ⌊D⌋₊ D_hi x δ h‖ ≤
        10000 * (2 : ℝ) ^ (m + 1) * x ^ ((1 : ℝ) / 2) * D ^ (-(1 : ℝ) / 6) *
            (h : ℝ) ^ (-(1 : ℝ) / 2) +
          20000 * (2 : ℝ) ^ (m + 1) * (D ^ 2 / x) * ((1 : ℝ) / (h : ℝ) ^ 2) := by
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr hh1
    have hstep1 : ‖boxExpSum r ⌊D⌋₊ D_hi x δ h‖ ≤
        ((2 : ℝ) ^ (m + 1) * D / D_k) *
          (5000 * (2 * (h : ℝ) ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) * D ^ (-(1 : ℝ) / 2) +
            4 * D * D_k / ((h : ℝ) * x))) := by
      rw [boxExpSum_succ_eq_double_sum]
      exact ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun d' hd' ↦ hinner h hh1 d' hd').trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul]))).trans
        (mul_le_mul_of_nonneg_right hcard_init (by positivity))
    have hD_pow : D / D_k * D ^ (-(1 : ℝ) / 2) ≤ D ^ (-(1 : ℝ) / 6) := by
      have h1 : D * D ^ (-(1 : ℝ) / 2) = D ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_one_add' hD_pos.le (by norm_num)]; norm_num
      calc D / D_k * D ^ (-(1 : ℝ) / 2) = D ^ ((1 : ℝ) / 2) / D_k := by rw [div_mul_eq_mul_div, h1]
        _ ≤ D ^ ((1 : ℝ) / 2) / D ^ ((2 : ℝ) / 3) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hDk
        _ = D ^ (-(1 : ℝ) / 6) := by rw [← Real.rpow_sub hD_pos]; norm_num
    have hh_pow : (1 / (h : ℝ)) * (h : ℝ) ^ ((1 : ℝ) / 2) = (h : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [one_div, ← Real.rpow_neg_one (h : ℝ), ← Real.rpow_add hh_pos]; norm_num
    have hmul := mul_le_mul_of_nonneg_left hstep1 (by positivity : 0 ≤ 1 / (h : ℝ))
    rw [show (1 / (h : ℝ)) * (((2 : ℝ) ^ (m + 1) * D / D_k) *
        (5000 * (2 * (h : ℝ) ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) * D ^ (-(1 : ℝ) / 2) +
          4 * D * D_k / ((h : ℝ) * x)))) =
        10000 * (2 : ℝ) ^ (m + 1) * x ^ ((1 : ℝ) / 2) * (D / D_k * D ^ (-(1 : ℝ) / 2)) *
            ((1 / (h : ℝ)) * (h : ℝ) ^ ((1 : ℝ) / 2)) +
          20000 * (2 : ℝ) ^ (m + 1) * (D ^ 2 / x) * ((1 : ℝ) / (h : ℝ) ^ 2) by
      field_simp [hh_pos.ne', hx_pos.ne', hDk_pos.ne']; ring, hh_pow] at hmul
    nlinarith [show 0 ≤ 10000 * (2 : ℝ) ^ (m + 1) * x ^ ((1 : ℝ) / 2) *
      (h : ℝ) ^ (-(1 : ℝ) / 2) by positivity]
  calc ∑ h ∈ Finset.Icc 1 H, (1 / (h : ℝ)) * ‖boxExpSum r ⌊D⌋₊ D_hi x δ h‖
      ≤ 10000 * (2 : ℝ) ^ (m + 1) * x ^ ((1 : ℝ) / 2) * D ^ (-(1 : ℝ) / 6) *
            (∑ h ∈ Finset.Icc 1 H, (h : ℝ) ^ (-(1 : ℝ) / 2)) +
          20000 * (2 : ℝ) ^ (m + 1) * (D ^ 2 / x) *
            (∑ h ∈ Finset.Icc 1 H, (1 : ℝ) / (h : ℝ) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hbox_le
    _ ≤ 10000 * (2 : ℝ) ^ (m + 1) * x ^ ((1 : ℝ) / 2) * D ^ (-(1 : ℝ) / 6) *
            (2 * (H : ℝ) ^ ((1 : ℝ) / 2)) +
          20000 * (2 : ℝ) ^ (m + 1) * (D ^ 2 / x) * 2 :=
        add_le_add (mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_half_le H) (by positivity))
          (mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le H) (by positivity))
    _ ≤ 40000 * (2 : ℝ) ^ (m + 1) *
          ((H : ℝ) ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) * D ^ (-(1 : ℝ) / 6) + D ^ 2 / x) := by
        linarith [show 0 ≤ (2 : ℝ) ^ (m + 1) * (H : ℝ) ^ ((1 : ℝ) / 2) *
          x ^ ((1 : ℝ) / 2) * D ^ (-(1 : ℝ) / 6) by positivity]

end CaseI

/-! ### 4. Case II & Case III Bilinear Decomposition (lines 348--380) -/

section BilinearDecomposition

private lemma prefix_prod_split {M : Type*} [CommMonoid M] {k t : ℕ} (ht : t ≤ k) (f : Fin k → M) :
    (∏ i : Fin t, f ⟨i.1, by omega⟩) * (∏ j : Fin (k - t), f ⟨t + j.1, by omega⟩) =
      ∏ i : Fin k, f i := by
  let e : Fin t ⊕ Fin (k - t) ≃ Fin k := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ht))
  have h1 : (∏ i : Fin t, f ⟨i.1, by omega⟩) = ∏ i : Fin t, f (e (Sum.inl i)) :=
    Finset.prod_congr rfl fun i _ ↦ congrArg f (Fin.ext (by simp [e, finSumFinEquiv]))
  have h2 : (∏ j : Fin (k - t), f ⟨t + j.1, by omega⟩) =
      ∏ j : Fin (k - t), f (e (Sum.inr j)) :=
    Finset.prod_congr rfl fun j _ ↦ congrArg f (Fin.ext (by simp [e, finSumFinEquiv]))
  rw [h1, h2, ← Fintype.prod_sum_type (fun s ↦ f (e s)),
    Fintype.prod_equiv e (fun s ↦ f (e s)) f (fun _ ↦ rfl)]

private lemma exists_balanced_split_index {k : ℕ} (hk : 2 ≤ k) {r : Fin k → ℕ} (hr : Monotone r)
    {D : ℝ} (hD : (2 : ℝ) ^ (3 * k) ≤ D)
    (hprod_lo : D / (2 : ℝ) ^ k ≤ ∏ i : Fin k, dyadicBlockScale (r i))
    (hprod_hi : ∏ i : Fin k, dyadicBlockScale (r i) ≤ 2 * D)
    (hDk : dyadicBlockScale (r ⟨k - 1, by omega⟩) < D ^ ((2 : ℝ) / 3)) :
    ∃ (t : ℕ) (_ : 1 ≤ t) (htk : t < k),
      let L₁ : ℝ := ∏ i : Fin t, dyadicBlockScale (r ⟨i.1, by omega⟩)
      let L₂ : ℝ := ∏ j : Fin (k - t), dyadicBlockScale (r ⟨t + j.1, by omega⟩)
      D ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ k ≤ L₁ ∧ L₁ ≤ 2 * D ^ ((2 : ℝ) / 3) ∧
      D ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ k ≤ L₂ ∧ L₂ ≤ 2 * D ^ ((2 : ℝ) / 3) := by
  have hD_ge64 : (64 : ℝ) ≤ D := by
    have h6 : (2 : ℝ) ^ 6 ≤ (2 : ℝ) ^ (3 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [show (2 : ℝ) ^ 6 = 64 by norm_num]
  have hD_pos : 0 < D := by linarith
  have hD13_pos : 0 < D ^ ((1 : ℝ) / 3) := by positivity
  have hD23_pos : 0 < D ^ ((2 : ℝ) / 3) := by positivity
  have hpow_mul : D ^ ((1 : ℝ) / 3) * D ^ ((2 : ℝ) / 3) = D := by
    rw [← Real.rpow_add hD_pos]; norm_num
  have hpow_sq : D ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) = D ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add hD_pos]; norm_num
  have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  by_cases hcase2 : D ^ ((1 : ℝ) / 3) ≤ dyadicBlockScale (r ⟨k - 1, by omega⟩)
  · refine ⟨k - 1, by omega, by omega, ?_⟩
    dsimp only
    set L₁ : ℝ := ∏ i : Fin (k - 1), dyadicBlockScale (r ⟨i.1, by omega⟩)
    set L₂ : ℝ := ∏ j : Fin (k - (k - 1)), dyadicBlockScale (r ⟨k - 1 + j.1, by omega⟩)
    have hL₂_eq : L₂ = dyadicBlockScale (r ⟨k - 1, by omega⟩) := by
      have huniv : (Finset.univ : Finset (Fin (k - (k - 1)))) = {⟨0, by omega⟩} := by
        ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]; omega
      dsimp [L₂]; rw [huniv, Finset.prod_singleton]; congr 2
    have hprod_eq : L₁ * L₂ = ∏ i : Fin k, dyadicBlockScale (r i) :=
      prefix_prod_split (by omega) (fun i ↦ dyadicBlockScale (r i))
    have hL₁_nn : 0 ≤ L₁ := Finset.prod_nonneg fun _ _ ↦ (dyadicBlockScale_pos _).le
    have hL₁_lo : D ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ k ≤ L₁ := by
      have h1 : D / (2 : ℝ) ^ k ≤ L₁ * D ^ ((2 : ℝ) / 3) :=
        (hprod_eq ▸ hprod_lo).trans (mul_le_mul_of_nonneg_left (hL₂_eq ▸ hDk.le) hL₁_nn)
      rw [div_le_iff₀ (by positivity)]
      have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mp h1
      nlinarith
    have hL₁_hi : L₁ ≤ 2 * D ^ ((2 : ℝ) / 3) := by
      have h1 : L₁ * D ^ ((1 : ℝ) / 3) ≤ 2 * D :=
        (mul_le_mul_of_nonneg_left (hL₂_eq ▸ hcase2) hL₁_nn).trans (hprod_eq ▸ hprod_hi)
      nlinarith
    exact ⟨hL₁_lo, hL₁_hi, hL₂_eq ▸ (div_le_self hD13_pos.le h2k_ge1).trans hcase2,
      by rw [hL₂_eq]; linarith⟩
  · push Not at hcase2
    have hall_lt : ∀ i : Fin k, dyadicBlockScale (r i) < D ^ ((1 : ℝ) / 3) := fun i ↦
      (dyadicBlockScale_mono (hr (Fin.le_iff_val_le_val.mpr (show i.1 ≤ k - 1 by omega)))).trans_lt
        hcase2
    let P : ℕ → ℝ := fun s ↦ ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < s),
      dyadicBlockScale (r i)
    have hP0 : P 0 = 1 := by
      dsimp [P]; rw [Finset.filter_eq_empty_iff.mpr (fun i _ ↦ by omega), Finset.prod_empty]
    have hPk : P k = ∏ i : Fin k, dyadicBlockScale (r i) := by
      dsimp [P]; rw [Finset.filter_true_of_mem (fun i _ ↦ i.2)]
    have hP_succ : ∀ s : ℕ, (hs : s < k) → P (s + 1) = P s * dyadicBlockScale (r ⟨s, hs⟩) := by
      intro s hs; dsimp [P]
      rw [show Finset.univ.filter (fun i : Fin k ↦ i.1 < s + 1) =
          insert ⟨s, hs⟩ (Finset.univ.filter (fun i : Fin k ↦ i.1 < s)) by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega, Finset.prod_insert (by simp), mul_comm]
    have h2k_le_D13 : (2 : ℝ) ^ k ≤ D ^ ((1 : ℝ) / 3) := by
      have hpow_eq : ((2 : ℝ) ^ (3 * k)) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ k := by
        rw [← Real.rpow_natCast (2 : ℝ) (3 * k), ← Real.rpow_mul (by norm_num),
          show ((3 * k : ℕ) : ℝ) * ((1 : ℝ) / 3) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
      exact hpow_eq ▸ Real.rpow_le_rpow (by positivity) hD (by norm_num)
    have hD23_le_Pk : D ^ ((2 : ℝ) / 3) ≤ P k := by
      rw [hPk]
      refine ((le_div_iff₀ (by positivity)).mpr ?_).trans hprod_lo
      exact (mul_le_mul_of_nonneg_left h2k_le_D13 hD23_pos.le).trans_eq (by rw [mul_comm, hpow_mul])
    have hex : ∃ s : ℕ, s ≤ k ∧ D ^ ((1 : ℝ) / 3) < P s :=
      ⟨k, le_rfl,
        (Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)).trans_le hD23_le_Pk⟩
    classical
    set t : ℕ := Nat.find hex
    have ht_spec : t ≤ k ∧ D ^ ((1 : ℝ) / 3) < P t := Nat.find_spec hex
    have ht_ge1 : 1 ≤ t := by
      by_contra! ht0
      have htz : t = 0 := by omega
      have h1_lt : D ^ ((1 : ℝ) / 3) < 1 := by simpa [htz, hP0] using ht_spec.2
      linarith [Real.one_le_rpow (by linarith : (1 : ℝ) ≤ D) (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have hPt_pred_le : P (t - 1) ≤ D ^ ((1 : ℝ) / 3) := by
      by_contra! hgt; exact Nat.find_min hex (by omega : t - 1 < t) ⟨by omega, hgt⟩
    have hPt_lt_D23 : P t < D ^ ((2 : ℝ) / 3) := by
      have hts : t = (t - 1) + 1 := by omega
      have hP_pos : 0 < P (t - 1) := Finset.prod_pos fun i _ ↦ dyadicBlockScale_pos (r i)
      rw [hts, hP_succ (t - 1) (by omega)]
      calc P (t - 1) * dyadicBlockScale (r ⟨t - 1, by omega⟩)
          < P (t - 1) * D ^ ((1 : ℝ) / 3) :=
            mul_lt_mul_of_pos_left (hall_lt ⟨t - 1, by omega⟩) hP_pos
        _ ≤ D ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right hPt_pred_le hD13_pos.le
        _ = D ^ ((2 : ℝ) / 3) := hpow_sq
    have ht_lt_k : t < k := by
      by_contra! hge; have htk : t = k := by omega
      rw [htk] at hPt_lt_D23; linarith
    refine ⟨t, ht_ge1, ht_lt_k, ?_⟩
    dsimp only
    set L₁ : ℝ := ∏ i : Fin t, dyadicBlockScale (r ⟨i.1, by omega⟩)
    set L₂ : ℝ := ∏ j : Fin (k - t), dyadicBlockScale (r ⟨t + j.1, by omega⟩)
    have hL₁_eq : L₁ = P t := by
      dsimp [L₁, P]
      refine Finset.prod_bij (fun (i : Fin t) _ ↦ (⟨i.1, by omega⟩ : Fin k))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩)
        (fun _ _ ↦ rfl)
    have hprod_eq : L₁ * L₂ = ∏ i : Fin k, dyadicBlockScale (r i) :=
      prefix_prod_split ht_lt_k.le (fun i ↦ dyadicBlockScale (r i))
    have hL₂_nn : 0 ≤ L₂ := Finset.prod_nonneg fun _ _ ↦ (dyadicBlockScale_pos _).le
    have hL₂_lo : D ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ k ≤ L₂ := by
      have h1 : D / (2 : ℝ) ^ k ≤ D ^ ((2 : ℝ) / 3) * L₂ :=
        (hprod_eq ▸ hprod_lo).trans (mul_le_mul_of_nonneg_right (hL₁_eq ▸ hPt_lt_D23.le) hL₂_nn)
      rw [div_le_iff₀ (by positivity)]
      have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mp h1
      nlinarith
    have hL₂_hi : L₂ ≤ 2 * D ^ ((2 : ℝ) / 3) := by
      have h1 : D ^ ((1 : ℝ) / 3) * L₂ ≤ 2 * D :=
        (mul_le_mul_of_nonneg_right (hL₁_eq ▸ ht_spec.2.le) hL₂_nn).trans (hprod_eq ▸ hprod_hi)
      nlinarith
    exact ⟨(div_le_self hD13_pos.le h2k_ge1).trans (hL₁_eq ▸ ht_spec.2.le),
      by linarith [hL₁_eq ▸ hPt_lt_D23], hL₂_lo, hL₂_hi⟩

/-- **Case II & Case III combinatorial bilinearization** (Section 2, lines 348--380): for any
$k \ge 2$, monotone $r : \mathrm{Fin}\,k \to \mathbb{N}$, $D \ge 2^{3 k}$, and nonempty dyadic box
with $D_k < D^{2/3}$, there exist a split index $1 \le t < k$, divisor-bounded weights
$w_1 \le \tau_t$, $w_2 \le \tau_{k - t}$, and scales $L_1, L_2 \in [D^{1/3} / 2^k, 2 D^{2/3}]$
expressing `boxExpSum` as a bilinear exponential sum over
$(L_1, 2^k L_1] \times (L_2, 2^k L_2]$ with $\lfloor D \rfloor_+ < m n \le D_{\mathrm{hi}}$. -/
theorem exists_bilinear_split_of_lt_two_thirds {k : ℕ} (hk : 2 ≤ k) {r : Fin k → ℕ}
    (hr : Monotone r) {D : ℝ} (hD : (2 : ℝ) ^ (3 * k) ≤ D)
    {D_hi : ℕ} (hD_hi : D_hi ≤ ⌊2 * D⌋₊)
    (hne : ((Fintype.piFinset fun i : Fin k ↦ dyadicBlock (r i)).filter
      (fun d ↦ ⌊D⌋₊ < (∏ i, d i) ∧ (∏ i, d i) ≤ D_hi)).Nonempty)
    (hDk : dyadicBlockScale (r ⟨k - 1, by omega⟩) < D ^ ((2 : ℝ) / 3)) :
    ∃ (t : ℕ) (w₁ w₂ : ℕ → ℕ) (L₁ L₂ : ℝ),
      1 ≤ t ∧ t < k ∧
      (∀ m, w₁ m ≤ divisorCount t m) ∧
      (∀ n, w₂ n ≤ divisorCount (k - t) n) ∧
      D ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ k ≤ L₁ ∧ L₁ ≤ 2 * D ^ ((2 : ℝ) / 3) ∧
      D ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ k ≤ L₂ ∧ L₂ ≤ 2 * D ^ ((2 : ℝ) / 3) ∧
      ∀ (x : ℝ) (δ h : ℕ),
        boxExpSum r ⌊D⌋₊ D_hi x δ h =
          ∑ m ∈ Finset.Ioc ⌊L₁⌋₊ ⌊(2 : ℝ) ^ k * L₁⌋₊,
            ∑ n ∈ (Finset.Ioc ⌊L₂⌋₊ ⌊(2 : ℝ) ^ k * L₂⌋₊).filter
                (fun n ↦ ⌊D⌋₊ < m * n ∧ m * n ≤ D_hi),
              (w₁ m : ℂ) * (w₂ n : ℂ) *
                CircleMethod.stdExp ((h : ℝ) * x / ((m * n + δ : ℕ) : ℝ)) := by
  have hD_nn : 0 ≤ D := le_trans (by positivity) hD
  obtain ⟨hprod_lo, hprod_hi⟩ := prod_dyadicBlockScale_bounds_of_nonempty hD_nn hD_hi hne
  obtain ⟨t, ht1, htk, hL₁_lo, hL₁_hi, hL₂_lo, hL₂_hi⟩ :=
    exists_balanced_split_index hk hr hD hprod_lo hprod_hi hDk
  set L₁ : ℝ := ∏ i : Fin t, dyadicBlockScale (r ⟨i.1, by omega⟩)
  set L₂ : ℝ := ∏ j : Fin (k - t), dyadicBlockScale (r ⟨t + j.1, by omega⟩)
  set B₁ : Finset (Fin t → ℕ) :=
    Fintype.piFinset fun i : Fin t ↦ dyadicBlock (r ⟨i.1, by omega⟩)
  set B₂ : Finset (Fin (k - t) → ℕ) :=
    Fintype.piFinset fun j : Fin (k - t) ↦ dyadicBlock (r ⟨t + j.1, by omega⟩)
  let w₁ : ℕ → ℕ := fun m ↦ (B₁.filter (fun u ↦ (∏ i, u i) = m)).card
  let w₂ : ℕ → ℕ := fun n ↦ (B₂.filter (fun v ↦ (∏ j, v j) = n)).card
  have hw_le : ∀ {s : ℕ} (g : Fin s → ℕ) (m : ℕ),
      ((Fintype.piFinset fun i : Fin s ↦ dyadicBlock (g i)).filter
        (fun u ↦ (∏ i, u i) = m)).card ≤ divisorCount s m := by
    intro s g m
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [Finset.filter_eq_empty_iff.mpr fun u hu hp ↦ by
        have hpos : 1 ≤ ∏ i : Fin s, u i :=
          Finset.one_le_prod fun i _ ↦ mem_dyadicBlock_pos (Fintype.mem_piFinset.mp hu i)
        omega]
      simp
    · rw [divisorCount_eq_card_prod_tuples s (by omega)]
      refine Finset.card_le_card fun u hu ↦ ?_
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hu ⊢
      exact ⟨fun i ↦ ⟨mem_dyadicBlock_pos (hu.1 i),
        Nat.le_of_dvd (by omega) (hu.2 ▸ Finset.dvd_prod_of_mem u (Finset.mem_univ i))⟩, hu.2⟩
  have hmaps_blk : ∀ {s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k) (g : Fin s → ℕ)
      (u : Fin s → ℕ), u ∈ Fintype.piFinset (fun i : Fin s ↦ dyadicBlock (g i)) →
      (∏ i, u i) ∈ Finset.Ioc ⌊∏ i : Fin s, dyadicBlockScale (g i)⌋₊
        ⌊(2 : ℝ) ^ k * ∏ i : Fin s, dyadicBlockScale (g i)⌋₊ := by
    intro s hs1 hsk g u hu
    set Ls : ℝ := ∏ i : Fin s, dyadicBlockScale (g i)
    have hLs_pos : 0 < Ls := Finset.prod_pos fun _ _ ↦ dyadicBlockScale_pos _
    rw [Finset.mem_Ioc]
    have hlt : Ls < ((∏ i : Fin s, u i : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      exact Finset.prod_lt_prod_of_nonempty₀ (fun i _ ↦ dyadicBlockScale_pos (g i))
        (fun i _ ↦ (mem_dyadicBlock_bounds (Fintype.mem_piFinset.mp hu i)).1)
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hle : ((∏ i : Fin s, u i : ℕ) : ℝ) ≤ (2 : ℝ) ^ k * Ls := by
      rw [Nat.cast_prod]
      calc ∏ i : Fin s, (u i : ℝ)
          ≤ ∏ i : Fin s, (2 * dyadicBlockScale (g i)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
              (fun i _ ↦ (mem_dyadicBlock_bounds (Fintype.mem_piFinset.mp hu i)).2)
        _ = (2 : ℝ) ^ s * Ls := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ (2 : ℝ) ^ k * Ls :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hsk) hLs_pos.le
    exact ⟨(Nat.floor_lt hLs_pos.le).mpr hlt, Nat.le_floor hle⟩
  refine ⟨t, w₁, w₂, L₁, L₂, ht1, htk, fun m ↦ hw_le _ m, fun n ↦ hw_le _ n,
    hL₁_lo, hL₁_hi, hL₂_lo, hL₂_hi, ?_⟩
  intro x δ h
  let φ : ℕ → ℂ := fun p ↦ CircleMethod.stdExp ((h : ℝ) * x / ((p + δ : ℕ) : ℝ))
  have hbox_prod : boxExpSum r ⌊D⌋₊ D_hi x δ h =
      ∑ u ∈ B₁, ∑ v ∈ B₂.filter
          (fun v ↦ ⌊D⌋₊ < (∏ i, u i) * (∏ j, v j) ∧ (∏ i, u i) * (∏ j, v j) ≤ D_hi),
        φ ((∏ i, u i) * (∏ j, v j)) := by
    rw [boxExpSum_def, Finset.sum_filter]
    simp_rw [Finset.sum_filter]
    rw [← Finset.sum_product']
    refine Finset.sum_bij
      (fun d _ ↦ (fun i : Fin t ↦ d ⟨i.1, by omega⟩, fun j : Fin (k - t) ↦ d ⟨t + j.1, by omega⟩))
      ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Fintype.mem_piFinset, Finset.mem_product, B₁, B₂] at hd ⊢
      exact ⟨fun i ↦ hd ⟨i.1, by omega⟩, fun j ↦ hd ⟨t + j.1, by omega⟩⟩
    · intro d₁ _ d₂ _ heq
      rw [Prod.mk.injEq] at heq; ext i
      by_cases hi : i.1 < t
      · exact congrFun heq.1 ⟨i.1, hi⟩
      · simpa [show t + (i.1 - t) = i.1 by omega] using congrFun heq.2 ⟨i.1 - t, by omega⟩
    · intro p hp
      simp only [Finset.mem_product, B₁, B₂, Fintype.mem_piFinset] at hp
      let d : Fin k → ℕ := fun i ↦ if hi : i.1 < t then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - t, by omega⟩
      refine ⟨d, Fintype.mem_piFinset.mpr fun i ↦ ?_, Prod.ext (by ext i; simp [d, i.2])
        (by ext j; simp [d, show ¬ (t + j.1 < t) by omega])⟩
      dsimp [d]; split_ifs with hi
      · exact hp.1 ⟨i.1, hi⟩
      · have hidx : (⟨t + (i.1 - t), by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
        simpa [hidx] using hp.2 ⟨i.1 - t, by omega⟩
    · intro d _; dsimp [φ]; rw [prefix_prod_split htk.le d]
  have hB₁_maps : ∀ u ∈ B₁, (∏ i, u i) ∈ Finset.Ioc ⌊L₁⌋₊ ⌊(2 : ℝ) ^ k * L₁⌋₊ :=
    fun u hu ↦ hmaps_blk ht1 htk.le _ u hu
  have hB₂_maps : ∀ v ∈ B₂, (∏ j, v j) ∈ Finset.Ioc ⌊L₂⌋₊ ⌊(2 : ℝ) ^ k * L₂⌋₊ :=
    fun v hv ↦ hmaps_blk (by omega) (Nat.sub_le k t) _ v hv
  rw [hbox_prod, ← Finset.sum_fiberwise_of_maps_to hB₁_maps]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hinner_eq : ∀ u ∈ B₁.filter (fun u ↦ (∏ i, u i) = m),
      ∑ v ∈ B₂.filter
          (fun v ↦ ⌊D⌋₊ < (∏ i, u i) * (∏ j, v j) ∧ (∏ i, u i) * (∏ j, v j) ≤ D_hi),
        φ ((∏ i, u i) * (∏ j, v j)) =
      ∑ n ∈ (Finset.Ioc ⌊L₂⌋₊ ⌊(2 : ℝ) ^ k * L₂⌋₊).filter
          (fun n ↦ ⌊D⌋₊ < m * n ∧ m * n ≤ D_hi),
        (w₂ n : ℂ) * φ (m * n) := fun u hu ↦ by
    rw [(Finset.mem_filter.mp hu).2]
    have hmaps2 : ∀ v ∈ B₂.filter (fun v ↦ ⌊D⌋₊ < m * (∏ j, v j) ∧ m * (∏ j, v j) ≤ D_hi),
        (∏ j, v j) ∈ (Finset.Ioc ⌊L₂⌋₊ ⌊(2 : ℝ) ^ k * L₂⌋₊).filter
          (fun n ↦ ⌊D⌋₊ < m * n ∧ m * n ≤ D_hi) := fun v hv ↦
      Finset.mem_filter.mpr ⟨hB₂_maps v (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps2]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hfib2 : (B₂.filter (fun v ↦ ⌊D⌋₊ < m * (∏ j, v j) ∧ m * (∏ j, v j) ≤ D_hi)).filter
        (fun v ↦ (∏ j, v j) = n) = B₂.filter (fun v ↦ (∏ j, v j) = n) := by
      ext v; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hv, _⟩, hp⟩ ↦ ⟨hv, hp⟩,
        fun ⟨hv, hp⟩ ↦ ⟨⟨hv, hp.symm ▸ (Finset.mem_filter.mp hn).2⟩, hp⟩⟩
    rw [Finset.sum_congr rfl (fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]), hfib2,
      Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner_eq, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by dsimp [w₁, φ]; ring

private lemma biUnion_dyadic_Ioc_eq {L : ℝ} (hL : 0 ≤ L) (k : ℕ) :
    (Finset.range k).biUnion (fun a ↦ Finset.Ioc ⌊(2 : ℝ) ^ a * L⌋₊ ⌊2 * ((2 : ℝ) ^ a * L)⌋₊) =
      Finset.Ioc ⌊L⌋₊ ⌊(2 : ℝ) ^ k * L⌋₊ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih,
      show 2 * ((2 : ℝ) ^ k * L) = (2 : ℝ) ^ (k + 1) * L by rw [pow_succ']; ring]
    have h1 : ⌊L⌋₊ ≤ ⌊(2 : ℝ) ^ k * L⌋₊ :=
      Nat.floor_mono (le_mul_of_one_le_left hL (one_le_pow₀ (by norm_num)))
    have h2 : ⌊(2 : ℝ) ^ k * L⌋₊ ≤ ⌊(2 : ℝ) ^ (k + 1) * L⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
        hL)
    ext n; simp only [Finset.mem_union, Finset.mem_Ioc]; omega

private lemma pairwiseDisjoint_dyadic_Ioc {L : ℝ} (hL : 0 ≤ L) :
    (Set.univ : Set ℕ).PairwiseDisjoint
      (fun a ↦ Finset.Ioc ⌊(2 : ℝ) ^ a * L⌋₊ ⌊2 * ((2 : ℝ) ^ a * L)⌋₊) := by
  have hlt : ∀ {a b : ℕ}, a < b →
      Disjoint (Finset.Ioc ⌊(2 : ℝ) ^ a * L⌋₊ ⌊2 * ((2 : ℝ) ^ a * L)⌋₊)
        (Finset.Ioc ⌊(2 : ℝ) ^ b * L⌋₊ ⌊2 * ((2 : ℝ) ^ b * L)⌋₊) := by
    intro a b hab; rw [Finset.disjoint_left]; intro n hna hnb
    rw [Finset.mem_Ioc] at hna hnb
    have hfl : ⌊2 * ((2 : ℝ) ^ a * L)⌋₊ ≤ ⌊(2 : ℝ) ^ b * L⌋₊ := Nat.floor_mono <| by
      rw [show 2 * ((2 : ℝ) ^ a * L) = (2 : ℝ) ^ (a + 1) * L by rw [pow_succ']; ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hab) hL
    omega
  intro a _ b _ hab
  rcases lt_or_gt_of_ne hab with h | h
  · exact hlt h
  · exact (hlt h).symm

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

/-- **Dyadic sub-box bilinear refinement for Case II & Case III** (Section 2, lines 348--380):
splitting $(L_1, 2^k L_1] \times (L_2, 2^k L_2]$ into at most $k^2$ nonempty dyadic sub-boxes and
symmetrizing each sub-box via $m n = n m$ produces a finite family $S$ ($\# S \le k^2$) of dyadic
bilinear sums over $(M_p, 2 M_p] \times (N_p, 2 N_p]$ satisfying $1 \le N_p \le M_p$,
$D / 4 \le M_p N_p \le 2 D$, $D^{1/2} / 2 \le M_p \le 2^k D^{2/3}$, and
$D^{1/3} / 2^k \le N_p \le 2 D^{1/2}$, with divisor-bounded weights $W_{1, p} \le \tau_{t_{1, p}}$
and $W_{2, p} \le \tau_{t_{2, p}}$ ($t_{1, p} + t_{2, p} = k$). -/
theorem exists_dyadic_bilinear_decomp_of_lt_two_thirds {k : ℕ} (hk : 2 ≤ k) {r : Fin k → ℕ}
    (hr : Monotone r) {D : ℝ} (hD : (2 : ℝ) ^ (3 * k) ≤ D)
    {D_hi : ℕ} (hD_hi : D_hi ≤ ⌊2 * D⌋₊)
    (hne : ((Fintype.piFinset fun i : Fin k ↦ dyadicBlock (r i)).filter
      (fun d ↦ ⌊D⌋₊ < (∏ i, d i) ∧ (∏ i, d i) ≤ D_hi)).Nonempty)
    (hDk : dyadicBlockScale (r ⟨k - 1, by omega⟩) < D ^ ((2 : ℝ) / 3)) :
    ∃ (S : Finset (ℕ × ℕ)) (M N : ℕ × ℕ → ℝ) (t₁ t₂ : ℕ × ℕ → ℕ)
      (W₁ W₂ : ℕ × ℕ → ℕ → ℕ),
      S.card ≤ k ^ 2 ∧
      (∀ p ∈ S,
        1 ≤ t₁ p ∧ 1 ≤ t₂ p ∧ t₁ p + t₂ p = k ∧
        (∀ m, W₁ p m ≤ divisorCount (t₁ p) m) ∧
        (∀ n, W₂ p n ≤ divisorCount (t₂ p) n) ∧
        1 ≤ N p ∧ N p ≤ M p ∧
        D / 4 ≤ M p * N p ∧ M p * N p ≤ 2 * D ∧
        D ^ ((1 : ℝ) / 2) / 2 ≤ M p ∧ M p ≤ (2 : ℝ) ^ k * D ^ ((2 : ℝ) / 3) ∧
        D ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ k ≤ N p ∧ N p ≤ 2 * D ^ ((1 : ℝ) / 2)) ∧
      ∀ (x : ℝ) (δ h : ℕ),
        boxExpSum r ⌊D⌋₊ D_hi x δ h =
          ∑ p ∈ S,
            ∑ m ∈ Finset.Ioc ⌊M p⌋₊ ⌊2 * M p⌋₊,
              ∑ n ∈ (Finset.Ioc ⌊N p⌋₊ ⌊2 * N p⌋₊).filter
                  (fun n ↦ ⌊D⌋₊ < m * n ∧ m * n ≤ D_hi),
                (W₁ p m : ℂ) * (W₂ p n : ℂ) *
                  CircleMethod.stdExp ((h : ℝ) * x / ((m * n + δ : ℕ) : ℝ)) := by
  obtain ⟨t, w₁, w₂, L₁, L₂, ht1, htk, hw₁, hw₂, hL₁_lo, hL₁_hi, hL₂_lo, hL₂_hi, hbox⟩ :=
    exists_bilinear_split_of_lt_two_thirds hk hr hD hD_hi hne hDk
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hD_sq : (D ^ ((1 : ℝ) / 2)) ^ 2 = D := by
    rw [← Real.rpow_natCast (D ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hD_pos.le]; norm_num
  have hL_ge1 : (1 : ℝ) ≤ D ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ k :=
    (one_le_div (by positivity)).mpr <| by
      have hpow : ((2 : ℝ) ^ (3 * k)) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ k := by
        rw [← Real.rpow_natCast (2 : ℝ) (3 * k), ← Real.rpow_mul (by norm_num),
          show ((3 * k : ℕ) : ℝ) * ((1 : ℝ) / 3) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
      exact hpow ▸ Real.rpow_le_rpow (by positivity) hD (by norm_num)
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le zero_lt_one (hL_ge1.trans hL₁_lo)
  have hL₂_pos : 0 < L₂ := lt_of_lt_of_le zero_lt_one (hL_ge1.trans hL₂_lo)
  let M₀ : ℕ × ℕ → ℝ := fun p ↦ (2 : ℝ) ^ p.1 * L₁
  let N₀ : ℕ × ℕ → ℝ := fun p ↦ (2 : ℝ) ^ p.2 * L₂
  classical
  let S : Finset (ℕ × ℕ) :=
    (Finset.range k ×ˢ Finset.range k).filter fun p ↦
      ((Finset.Ioc ⌊M₀ p⌋₊ ⌊2 * M₀ p⌋₊ ×ˢ Finset.Ioc ⌊N₀ p⌋₊ ⌊2 * N₀ p⌋₊).filter
        (fun mn ↦ ⌊D⌋₊ < mn.1 * mn.2 ∧ mn.1 * mn.2 ≤ D_hi)).Nonempty
  let M : ℕ × ℕ → ℝ := fun p ↦ if N₀ p ≤ M₀ p then M₀ p else N₀ p
  let N : ℕ × ℕ → ℝ := fun p ↦ if N₀ p ≤ M₀ p then N₀ p else M₀ p
  let t₁ : ℕ × ℕ → ℕ := fun p ↦ if N₀ p ≤ M₀ p then t else k - t
  let t₂ : ℕ × ℕ → ℕ := fun p ↦ if N₀ p ≤ M₀ p then k - t else t
  let W₁ : ℕ × ℕ → ℕ → ℕ := fun p ↦ if N₀ p ≤ M₀ p then w₁ else w₂
  let W₂ : ℕ × ℕ → ℕ → ℕ := fun p ↦ if N₀ p ≤ M₀ p then w₂ else w₁
  refine ⟨S, M, N, t₁, t₂, W₁, W₂,
    (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_product, Finset.card_range, sq]),
    ?_, ?_⟩
  · intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have ha_lt : p.1 < k := Finset.mem_range.mp (Finset.mem_product.mp hp_mem.1).1
    have hb_lt : p.2 < k := Finset.mem_range.mp (Finset.mem_product.mp hp_mem.1).2
    obtain ⟨⟨m₀, n₀⟩, hmn⟩ := hp_mem.2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hmn
    have hM₀_lo : D ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ k ≤ M₀ p :=
      hL₁_lo.trans (le_mul_of_one_le_left hL₁_pos.le (one_le_pow₀ (by norm_num)))
    have hN₀_lo : D ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ k ≤ N₀ p :=
      hL₂_lo.trans (le_mul_of_one_le_left hL₂_pos.le (one_le_pow₀ (by norm_num)))
    have hscale_hi : ∀ {a : ℕ} {L : ℝ}, a < k → L ≤ 2 * D ^ ((2 : ℝ) / 3) →
        (2 : ℝ) ^ a * L ≤ (2 : ℝ) ^ k * D ^ ((2 : ℝ) / 3) := fun {a L} ha hL ↦ by
      have h2a : (2 : ℝ) ^ a * 2 ≤ (2 : ℝ) ^ k := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc (2 : ℝ) ^ a * L ≤ (2 : ℝ) ^ a * (2 * D ^ ((2 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left hL (by positivity)
        _ = ((2 : ℝ) ^ a * 2) * D ^ ((2 : ℝ) / 3) := by ring
        _ ≤ (2 : ℝ) ^ k * D ^ ((2 : ℝ) / 3) := mul_le_mul_of_nonneg_right h2a (by positivity)
    have hM₀_hi : M₀ p ≤ (2 : ℝ) ^ k * D ^ ((2 : ℝ) / 3) := hscale_hi ha_lt hL₁_hi
    have hN₀_hi : N₀ p ≤ (2 : ℝ) ^ k * D ^ ((2 : ℝ) / 3) := hscale_hi hb_lt hL₂_hi
    have hM₀_pos : 0 < M₀ p := lt_of_lt_of_le zero_lt_one (hL_ge1.trans hM₀_lo)
    have hN₀_pos : 0 < N₀ p := lt_of_lt_of_le zero_lt_one (hL_ge1.trans hN₀_lo)
    have hm₀_gt : M₀ p < (m₀ : ℝ) := (Nat.floor_lt hM₀_pos.le).mp hmn.1.1.1
    have hn₀_gt : N₀ p < (n₀ : ℝ) := (Nat.floor_lt hN₀_pos.le).mp hmn.1.2.1
    have hm₀_le : (m₀ : ℝ) ≤ 2 * M₀ p :=
      (by exact_mod_cast hmn.1.1.2 : (m₀ : ℝ) ≤ ⌊2 * M₀ p⌋₊).trans (Nat.floor_le (by positivity))
    have hn₀_le : (n₀ : ℝ) ≤ 2 * N₀ p :=
      (by exact_mod_cast hmn.1.2.2 : (n₀ : ℝ) ≤ ⌊2 * N₀ p⌋₊).trans (Nat.floor_le (by positivity))
    have hMN₀_hi : M₀ p * N₀ p ≤ 2 * D :=
      (mul_le_mul hm₀_gt.le hn₀_gt.le hN₀_pos.le (by positivity)).trans <|
        (by exact_mod_cast hmn.2.2 : (m₀ : ℝ) * (n₀ : ℝ) ≤ D_hi).trans
          ((by exact_mod_cast hD_hi : (D_hi : ℝ) ≤ ⌊2 * D⌋₊).trans (Nat.floor_le (by positivity)))
    have hMN₀_lo : D / 4 ≤ M₀ p * N₀ p := by
      have h1 : D < (m₀ : ℝ) * (n₀ : ℝ) :=
        (Nat.lt_floor_add_one D).trans_le (by exact_mod_cast (by omega : ⌊D⌋₊ + 1 ≤ m₀ * n₀))
      have h2 := mul_le_mul hm₀_le hn₀_le (Nat.cast_nonneg n₀) (by positivity)
      linarith
    have hprod_MN : M p * N p = M₀ p * N₀ p := by dsimp [M, N]; split_ifs <;> ring
    have hN_le_M : N p ≤ M p := by
      dsimp [M, N]; split_ifs with hle; exacts [hle, (not_le.mp hle).le]
    have hN_lo : D ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ k ≤ N p := by dsimp [N]; split_ifs <;> assumption
    have hM_hi : M p ≤ (2 : ℝ) ^ k * D ^ ((2 : ℝ) / 3) := by dsimp [M]; split_ifs <;> assumption
    have hN_ge1 : 1 ≤ N p := hL_ge1.trans hN_lo
    have hMN_lo : D / 4 ≤ M p * N p := hprod_MN.symm ▸ hMN₀_lo
    have hMN_hi : M p * N p ≤ 2 * D := hprod_MN.symm ▸ hMN₀_hi
    have hM_lo : D ^ ((1 : ℝ) / 2) / 2 ≤ M p := by
      refine le_of_sq_le_sq_nonneg (by linarith) ?_
      rw [div_pow, hD_sq, show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact hMN_lo.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left hN_le_M (by linarith))
    have hN_hi : N p ≤ 2 * D ^ ((1 : ℝ) / 2) := by
      refine le_of_sq_le_sq_nonneg (by positivity) ?_
      rw [mul_pow, hD_sq, show (2 : ℝ) ^ 2 = 4 by norm_num]
      have hsq : (N p) ^ 2 ≤ M p * N p := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hN_le_M (by linarith)
      linarith
    refine ⟨by dsimp [t₁]; split_ifs <;> omega, by dsimp [t₂]; split_ifs <;> omega,
      by dsimp [t₁, t₂]; split_ifs <;> omega,
      fun m ↦ by dsimp [W₁, t₁]; split_ifs; exacts [hw₁ m, hw₂ m],
      fun n ↦ by dsimp [W₂, t₂]; split_ifs; exacts [hw₂ n, hw₁ n],
      hN_ge1, hN_le_M, hMN_lo, hMN_hi, hM_lo, hM_hi, hN_lo, hN_hi⟩
  · intro x δ h
    let F : ℕ × ℕ → ℂ := fun p ↦
      ∑ m ∈ Finset.Ioc ⌊M₀ p⌋₊ ⌊2 * M₀ p⌋₊,
        ∑ n ∈ (Finset.Ioc ⌊N₀ p⌋₊ ⌊2 * N₀ p⌋₊).filter (fun n ↦ ⌊D⌋₊ < m * n ∧ m * n ≤ D_hi),
          (w₁ m : ℂ) * (w₂ n : ℂ) * CircleMethod.stdExp ((h : ℝ) * x / ((m * n + δ : ℕ) : ℝ))
    have hsplit : boxExpSum r ⌊D⌋₊ D_hi x δ h = ∑ p ∈ Finset.range k ×ˢ Finset.range k, F p := by
      rw [hbox x δ h, ← biUnion_dyadic_Ioc_eq hL₁_pos.le k,
        Finset.sum_biUnion (fun a _ b _ hab ↦
          pairwiseDisjoint_dyadic_Ioc hL₁_pos.le (Set.mem_univ a) (Set.mem_univ b) hab),
        Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hinner_split : ∀ m : ℕ,
          ∑ n ∈ (Finset.Ioc ⌊L₂⌋₊ ⌊(2 : ℝ) ^ k * L₂⌋₊).filter
              (fun n ↦ ⌊D⌋₊ < m * n ∧ m * n ≤ D_hi),
            (w₁ m : ℂ) * (w₂ n : ℂ) * CircleMethod.stdExp ((h : ℝ) * x / ((m * n + δ : ℕ) : ℝ)) =
          ∑ b ∈ Finset.range k,
            ∑ n ∈ (Finset.Ioc ⌊(2 : ℝ) ^ b * L₂⌋₊ ⌊2 * ((2 : ℝ) ^ b * L₂)⌋₊).filter
                (fun n ↦ ⌊D⌋₊ < m * n ∧ m * n ≤ D_hi),
              (w₁ m : ℂ) * (w₂ n : ℂ) *
                CircleMethod.stdExp ((h : ℝ) * x / ((m * n + δ : ℕ) : ℝ)) := fun m ↦ by
        rw [show (Finset.Ioc ⌊L₂⌋₊ ⌊(2 : ℝ) ^ k * L₂⌋₊).filter
              (fun n ↦ ⌊D⌋₊ < m * n ∧ m * n ≤ D_hi) =
            (Finset.range k).biUnion (fun b ↦
              (Finset.Ioc ⌊(2 : ℝ) ^ b * L₂⌋₊ ⌊2 * ((2 : ℝ) ^ b * L₂)⌋₊).filter
                (fun n ↦ ⌊D⌋₊ < m * n ∧ m * n ≤ D_hi)) by
          ext n; rw [← biUnion_dyadic_Ioc_eq hL₂_pos.le k]
          simp only [Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨fun ⟨⟨b, hb, hn⟩, hc⟩ ↦ ⟨b, hb, hn, hc⟩,
            fun ⟨b, hb, hn, hc⟩ ↦ ⟨⟨b, hb, hn⟩, hc⟩⟩, Finset.sum_biUnion]
        intro b₁ _ b₂ _ hne
        exact (pairwiseDisjoint_dyadic_Ioc hL₂_pos.le (Set.mem_univ b₁) (Set.mem_univ b₂) hne).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      simp_rw [hinner_split]; rw [Finset.sum_comm]
    have hfilt_sum : ∑ p ∈ Finset.range k ×ˢ Finset.range k, F p = ∑ p ∈ S, F p := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnotS ↦ ?_
      refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun n hn ↦ ?_
      rw [Finset.mem_filter] at hn
      exact False.elim (hnotS (Finset.mem_filter.mpr
        ⟨hp, ⟨(m, n), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm, hn.1⟩, hn.2⟩⟩⟩))
    rw [hsplit, hfilt_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp [F, M, N, W₁, W₂]
    split_ifs with hle
    · rfl
    · simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_comm m n]; split_ifs <;> ring

end BilinearDecomposition

end Papers.arxiv_2207_00923
