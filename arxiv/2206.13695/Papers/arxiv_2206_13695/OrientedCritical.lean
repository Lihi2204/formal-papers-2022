module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Gallo, Caio Pena, "Critical
   Parameter of the Frog Model on Homogeneous Trees with Geometric Lifetime", arXiv:2206.13695,
   https://arxiv.org/abs/2206.13695, DOI: https://doi.org/10.1007/s10955-022-03049-4. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13695.OrientedRenewal

/-!
# Critical Parameter of the Oriented Frog Model as Root of a Power Series

Formalization of Subsection 3.2 (`\subsection{Step two: $\hat p_c$ as the root of a power
series}`, ) of Sandro Gallo and Caio Pena, *Critical Parameter of the Frog
Model on Homogeneous Trees with Geometric Lifetime* (`arXiv:2206.13695`).

## Main declarations

- `Papers.arxiv_2206_13695.tendsto_mul_orientedRayProb_zero_of_graalSeries_lt_one`:
  subcritical renewal decay $d^n u_n(p, d) \to 0$ whenever $F_d(r(p, d)) < 1$ for $p \in [0, 1)$.
- `Papers.arxiv_2206_13695.exists_one_lt_mul_orientedRayProb_of_one_lt_graalSeries`:
  supercritical renewal explosion $\exists N \ge 1,\; d^N u_N(p, d) > 1$ whenever
  $F_d(r(p, d)) > 1$.
- `graalSeries_paramR_pCritOriented_eq_one`: Theorem 2 characterizing $\hat{p}_c(d)$ as the
  unique root in $(0, 1)$ of
  $\sum_{k \ge 1} d^k r(p, d)^k \prod_{i=1}^{k-1} (1 - r(p, d)^i) = 1$.

## Source correspondence

`arxiv.tex`:
- Subsection 3.2, Theorem 2:
  `Papers.arxiv_2206_13695.tendsto_mul_orientedRayProb_zero_of_graalSeries_lt_one`,
  `Papers.arxiv_2206_13695.exists_one_lt_mul_orientedRayProb_of_one_lt_graalSeries`,
  `Papers.arxiv_2206_13695.graalSeries_paramR_pCritOriented_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_13695

/-! ### Renewal dichotomy and Theorem 2 -/

section TheoremGraal

private lemma graalTerm_eq_mul_orientedRayProb_rec {d : ℕ} (hd : 2 ≤ d)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    (d : ℝ) ^ (n + 1) * orientedRayProb d p (n + 1) =
      ∑ k ∈ Finset.range (n + 1),
        graalTerm d (paramR d p) k * ((d : ℝ) ^ (n - k) * orientedRayProb d p (n - k)) := by
  rw [orientedRayProb_succ hd hp n, Finset.mul_sum]; symm
  refine Finset.sum_bij (fun (k : ℕ) (_ : k ∈ Finset.range (n + 1)) ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by simp at hj; omega), by simp at hj; omega⟩)
    (fun k hk ↦ ?_)
  have hk_lt : k < n + 1 := Finset.mem_range.mp hk; rw [graalTerm_def]
  have hpow : (d : ℝ) ^ (n + 1) = (d : ℝ) ^ (k + 1) * (d : ℝ) ^ (n - k) := by
    rw [← pow_add]; congr 1; omega
  have hsub : n + 1 - (k + 1) = n - k := by omega
  rw [hpow, hsub]; ring

private lemma mul_orientedRayProb_le_one_of_graalSeries_le_one {d : ℕ} (hd : 2 ≤ d)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hr_lt : paramR d p < 1 / (d : ℝ))
    (hle : graalSeries d (paramR d p) ≤ 1) (n : ℕ) :
    (d : ℝ) ^ n * orientedRayProb d p n ≤ 1 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hr_mem := mapsTo_paramR hd hp
  have hr_le1 : paramR d p ≤ 1 := hr_mem.2.trans (div_le_one_of_le₀ hd_gt1.le hd_pos.le)
  have hsum := summable_graalTerm hd hr_mem.1 hr_lt
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [graalTerm_eq_mul_orientedRayProb_rec hd hp m]
      calc ∑ k ∈ Finset.range (m + 1),
              graalTerm d (paramR d p) k * ((d : ℝ) ^ (m - k) * orientedRayProb d p (m - k))
          ≤ ∑ k ∈ Finset.range (m + 1), graalTerm d (paramR d p) k * 1 :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
              (ih (m - k) (by have := Finset.mem_range.mp hk; omega))
              (graalTerm_nonneg hr_mem.1 hr_le1 k)
        _ = ∑ k ∈ Finset.range (m + 1), graalTerm d (paramR d p) k := by simp
        _ ≤ graalSeries d (paramR d p) := by
            rw [graalSeries_def]
            exact hsum.sum_le_tsum _ (fun k _ ↦ graalTerm_nonneg hr_mem.1 hr_le1 k)
        _ ≤ 1 := hle

/-- **Subcritical renewal decay**: for $d \ge 2$ and $p \in [0, 1)$, if
$\mathrm{graalSeries}\,d\,(\mathrm{paramR}\,d\,p) < 1$, then
$d^n u_n(p, d) \to 0$ as $n \to \infty$. -/
theorem tendsto_mul_orientedRayProb_zero_of_graalSeries_lt_one {d : ℕ} (hd : 2 ≤ d)
    {p : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) (hlt : graalSeries d (paramR d p) < 1) :
    Tendsto (fun n : ℕ ↦ (d : ℝ) ^ n * orientedRayProb d p n) atTop (𝓝 0) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hp_icc : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.le⟩
  set r := paramR d p
  have hr_mem : r ∈ Icc (0 : ℝ) (1 / (d : ℝ)) := mapsTo_paramR hd hp_icc
  have hr_lt_1d : r < 1 / (d : ℝ) :=
    (strictMonoOn_paramR hd hp_icc ⟨zero_le_one, le_rfl⟩ hp.2).trans_eq (paramR_one hd)
  have hr_le1 : r ≤ 1 := hr_mem.2.trans (div_le_one_of_le₀ hd_gt1.le hd_pos.le)
  have hsum : Summable (graalTerm d r) := summable_graalTerm hd hr_mem.1 hr_lt_1d
  set w : ℕ → ℝ := fun n ↦ (d : ℝ) ^ n * orientedRayProb d p n
  have hw_nn (n : ℕ) : 0 ≤ w n := mul_nonneg (by positivity) (orientedRayProb_nonneg d p n)
  have hw_le1 (n : ℕ) : w n ≤ 1 :=
    mul_orientedRayProb_le_one_of_graalSeries_le_one hd hp_icc hr_lt_1d hlt.le n
  set S := graalSeries d r
  have hS_nn : 0 ≤ S := tsum_nonneg fun k ↦ graalTerm_nonneg hr_mem.1 hr_le1 k
  set ρ := (1 + S) / 2
  have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; linarith
  have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hiter : ∀ j : ℕ, ∃ M : ℕ, ∀ n ≥ M, w n ≤ ρ ^ j := by
    intro j; induction j with
    | zero => exact ⟨0, fun n _ ↦ by simpa using hw_le1 n⟩
    | succ j ih =>
      obtain ⟨M, hM⟩ := ih
      rcases eq_or_lt_of_le (pow_nonneg hρ_nn j) with hρ0 | hρ_pos
      · refine ⟨M + 1, fun n hn ↦ ?_⟩
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hzero_all : ∀ q ≥ M, w q = 0 := fun q hq ↦
          le_antisymm (by have := hM q hq; linarith) (hw_nn q)
        have hp0 : p = 0 := by
          by_contra hp_ne; have hp_pos : 0 < p := lt_of_le_of_ne hp.1 (Ne.symm hp_ne)
          have hr_pos : 0 < r := by
            rw [show r = paramR d p from rfl, ← paramR_zero d]
            exact strictMonoOn_paramR hd ⟨le_rfl, zero_le_one⟩ hp_icc hp_pos
          have ha0_pos : 0 < graalTerm d r 0 := by simp [hr_pos, hd_pos]
          have hw_pos : ∀ q : ℕ, 0 < w q := by
            intro q; induction q with
            | zero => simp [w]
            | succ q ihq =>
              rw [show w (q + 1) = (d : ℝ) ^ (q + 1) * orientedRayProb d p (q + 1) from rfl,
                graalTerm_eq_mul_orientedRayProb_rec hd hp_icc q]
              have hle_sum := Finset.single_le_sum (f := fun k ↦ graalTerm d r k * w (q - k))
                (fun k _ ↦ mul_nonneg (graalTerm_nonneg hr_mem.1 hr_le1 k) (hw_nn _))
                (Finset.mem_range.mpr (Nat.succ_pos q))
              simp only [Nat.sub_zero] at hle_sum
              have : 0 < graalTerm d r 0 * w q := mul_pos ha0_pos ihq; linarith
          linarith [hw_pos M, hzero_all M le_rfl]
        subst hp0
        rw [show w (m + 1) = (d : ℝ) ^ (m + 1) * orientedRayProb d 0 (m + 1) from rfl,
          graalTerm_eq_mul_orientedRayProb_rec hd hp_icc m,
          Finset.sum_eq_zero fun k _ ↦ by simp [graalTerm_def]]
        exact pow_nonneg hρ_nn _
      · have htail_tend : Tendsto (fun K : ℕ ↦ ∑' m : ℕ, graalTerm d r (K + m)) atTop (𝓝 0) := by
          have h := (hasSum_iff_tendsto_nat_of_nonneg
            (fun k ↦ graalTerm_nonneg hr_mem.1 hr_le1 k) (∑' k, graalTerm d r k)).mp hsum.hasSum
          have h1 := (tendsto_const_nhds (x := ∑' k, graalTerm d r k)).sub h; rw [sub_self] at h1
          refine h1.congr fun K ↦ ?_; rw [← hsum.sum_add_tsum_nat_add K, add_sub_cancel_left]
          exact tsum_congr fun m ↦ by congr 1; omega
        obtain ⟨K, hK⟩ :=
          (Metric.tendsto_atTop.mp htail_tend) (((1 - S) / 2) * ρ ^ j) (by positivity)
        have hK_bound : ∑' m : ℕ, graalTerm d r (K + m) ≤ ((1 - S) / 2) * ρ ^ j := by
          have h0 := hK K le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun m ↦
            graalTerm_nonneg hr_mem.1 hr_le1 (K + m))] at h0; exact h0.le
        refine ⟨M + K + 1, fun n hn ↦ ?_⟩
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rw [show w (m + 1) = (d : ℝ) ^ (m + 1) * orientedRayProb d p (m + 1) from rfl,
          graalTerm_eq_mul_orientedRayProb_rec hd hp_icc m,
          ← Finset.sum_range_add_sum_Ico _ (by omega : K ≤ m + 1)]
        have hhead : ∑ k ∈ Finset.range K, graalTerm d r k * w (m - k) ≤ S * ρ ^ j := by
          calc ∑ k ∈ Finset.range K, graalTerm d r k * w (m - k)
              ≤ ∑ k ∈ Finset.range K, graalTerm d r k * ρ ^ j :=
                Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
                  (hM (m - k) (by have := Finset.mem_range.mp hk; omega))
                  (graalTerm_nonneg hr_mem.1 hr_le1 k)
            _ = (∑ k ∈ Finset.range K, graalTerm d r k) * ρ ^ j := (Finset.sum_mul _ _ _).symm
            _ ≤ S * ρ ^ j := mul_le_mul_of_nonneg_right
                (hsum.sum_le_tsum _ fun k _ ↦ graalTerm_nonneg hr_mem.1 hr_le1 k)
                (pow_nonneg hρ_nn j)
        have hsum_shift : Summable fun j' : ℕ ↦ graalTerm d r (K + j') := by
          simpa [Nat.add_comm] using (summable_nat_add_iff K).mpr hsum
        have htail : ∑ k ∈ Finset.Ico K (m + 1), graalTerm d r k * w (m - k) ≤
            ((1 - S) / 2) * ρ ^ j := by
          calc ∑ k ∈ Finset.Ico K (m + 1), graalTerm d r k * w (m - k)
              ≤ ∑ k ∈ Finset.Ico K (m + 1), graalTerm d r k * 1 :=
                Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hw_le1 _)
                  (graalTerm_nonneg hr_mem.1 hr_le1 k)
            _ = ∑ j' ∈ Finset.range (m + 1 - K), graalTerm d r (K + j') := by
                simp only [mul_one]
                refine Finset.sum_bij (fun k _ ↦ k - K)
                  (fun k hk ↦ Finset.mem_range.mpr (by simp at hk; omega))
                  (fun k₁ hk₁ k₂ hk₂ h ↦ by simp at hk₁ hk₂; omega)
                  (fun j' hj' ↦ ⟨K + j', Finset.mem_Ico.mpr ⟨by omega, by simp at hj'; omega⟩,
                    by omega⟩)
                  (fun k hk ↦ by simp at hk; congr 1; omega)
            _ ≤ ∑' j' : ℕ, graalTerm d r (K + j') :=
                hsum_shift.sum_le_tsum _ fun j' _ ↦ graalTerm_nonneg hr_mem.1 hr_le1 (K + j')
            _ ≤ ((1 - S) / 2) * ρ ^ j := hK_bound
        have hstep_eq : S * ρ ^ j + ((1 - S) / 2) * ρ ^ j = ρ ^ (j + 1) := by
          rw [pow_succ']; dsimp only [ρ]; ring
        dsimp only [r] at hhead htail; linarith
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε hρ_lt1
  obtain ⟨M, hM⟩ := hiter j
  refine ⟨M, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hw_nn n)]; exact (hM n hn).trans_lt hj

/-- **Supercritical renewal explosion**: for $d \ge 2$ and $p \in [0, 1]$, if
$1 < \mathrm{graalSeries}\,d\,(\mathrm{paramR}\,d\,p)$, then there exists $N \ge 1$ such that
$1 < d^N u_N(p, d)$. -/
theorem exists_one_lt_mul_orientedRayProb_of_one_lt_graalSeries {d : ℕ} (hd : 2 ≤ d)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hgt : 1 < graalSeries d (paramR d p)) :
    ∃ N : ℕ, 1 ≤ N ∧ 1 < (d : ℝ) ^ N * orientedRayProb d p N := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  set r := paramR d p
  have hr_mem : r ∈ Icc (0 : ℝ) (1 / (d : ℝ)) := mapsTo_paramR hd hp
  have hr_le1 : r ≤ 1 := hr_mem.2.trans (div_le_one_of_le₀ hd_gt1.le hd_pos.le)
  have hsum : Summable (graalTerm d r) := by
    by_contra hnot; have h0 : graalSeries d r = 0 := tsum_eq_zero_of_not_summable hnot; linarith
  by_contra hno; push Not at hno
  set w : ℕ → ℝ := fun n ↦ (d : ℝ) ^ n * orientedRayProb d p n
  have hw_nn (n : ℕ) : 0 ≤ w n := mul_nonneg (by positivity) (orientedRayProb_nonneg d p n)
  have hw_le1 (n : ℕ) : w n ≤ 1 := by
    cases n with
    | zero => simp [w]
    | succ m => exact hno (m + 1) (Nat.succ_pos m)
  have hpart_tend : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, graalTerm d r k) atTop
      (𝓝 (graalSeries d r)) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ graalTerm_nonneg hr_mem.1 hr_le1 k)
      (graalSeries d r)).mp hsum.hasSum
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hpart_tend) ((graalSeries d r - 1) / 2)
    (by linarith)
  set K := max 1 K₀; have hK1 : 1 ≤ K := le_max_left 1 K₀
  set SK := ∑ k ∈ Finset.range K, graalTerm d r k
  have hSK_gt1 : 1 < SK := by
    have h0 := hK₀ K (le_max_right 1 K₀); rw [Real.dist_eq, abs_lt] at h0; linarith
  let W : ℕ → ℝ := fun M ↦ ∑ m ∈ Finset.range (M + 1), w m
  have hW_rec (M : ℕ) (hMK : K ≤ M) : W M ≥ SK * W (M - K) + 1 := by
    have hW_split : W M = 1 + ∑ n ∈ Finset.range M, w (n + 1) := by
      simp only [W, Finset.sum_range_succ', w, pow_zero, one_mul, orientedRayProb_zero]; ring
    have hswap : ∑ n ∈ Finset.range M, w (n + 1) =
        ∑ k ∈ Finset.range M, graalTerm d r k * W (M - 1 - k) := by
      simp_rw [show ∀ n, w (n + 1) = (d : ℝ) ^ (n + 1) * orientedRayProb d p (n + 1) from
        fun _ ↦ rfl, graalTerm_eq_mul_orientedRayProb_rec hd hp, W, Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun (ab : Σ _ : ℕ, ℕ) _ ↦ (⟨ab.2, ab.1 - ab.2⟩ : Σ _ : ℕ, ℕ))
        (fun ab hab ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range] at hab ⊢; exact ⟨by omega, by omega⟩)
        (fun ab₁ hab₁ ab₂ hab₂ h ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range] at hab₁ hab₂
          have h2 : ab₁.2 = ab₂.2 := congrArg Sigma.fst h
          have h1 : ab₁.1 - ab₁.2 = ab₂.1 - ab₂.2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
          exact Sigma.ext (by omega) (heq_of_eq h2))
        (fun q hq ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range] at hq
          refine ⟨⟨q.1 + q.2, q.1⟩, ?_, Sigma.ext (by simp) (heq_of_eq (by simp))⟩
          simp only [Finset.mem_sigma, Finset.mem_range]; exact ⟨by omega, by omega⟩)
        (fun _ _ ↦ rfl)
    have hW_mono : Monotone W := fun a b hab ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hab))
        fun _ _ _ ↦ hw_nn _
    have hsub_ge : ∑ k ∈ Finset.range K, graalTerm d r k * W (M - K) ≤
        ∑ k ∈ Finset.range M, graalTerm d r k * W (M - 1 - k) := by
      calc ∑ k ∈ Finset.range K, graalTerm d r k * W (M - K)
          ≤ ∑ k ∈ Finset.range K, graalTerm d r k * W (M - 1 - k) :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
              (hW_mono (by have := Finset.mem_range.mp hk; omega))
              (graalTerm_nonneg hr_mem.1 hr_le1 k)
        _ ≤ ∑ k ∈ Finset.range M, graalTerm d r k * W (M - 1 - k) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMK)
              fun k _ _ ↦ mul_nonneg (graalTerm_nonneg hr_mem.1 hr_le1 k)
                (Finset.sum_nonneg fun _ _ ↦ hw_nn _)
    rw [hW_split, hswap,
      show SK * W (M - K) = ∑ k ∈ Finset.range K, graalTerm d r k * W (M - K) from
        Finset.sum_mul _ _ _]; linarith
  have hqK (q : ℕ) : (q + 1) * K - K = q * K := by rw [add_mul, one_mul, Nat.add_sub_cancel]
  have hqK_le (q : ℕ) : K ≤ (q + 1) * K := Nat.le_mul_of_pos_left K (Nat.succ_pos q)
  have hW_pow : ∀ q : ℕ, SK ^ q ≤ W (q * K) := by
    intro q; induction q with
    | zero => simp [W, w]
    | succ q ih =>
      have hge := hW_rec ((q + 1) * K) (hqK_le q); rw [hqK q] at hge; rw [pow_succ']
      have hmul : SK * SK ^ q ≤ SK * W (q * K) := mul_le_mul_of_nonneg_left ih (by linarith)
      linarith
  have hW_diff (q : ℕ) : (SK - 1) * W (q * K) ≤ (K : ℝ) := by
    have hge := hW_rec ((q + 1) * K) (hqK_le q); rw [hqK q] at hge
    have hdiff_le : W ((q + 1) * K) - W (q * K) ≤ (K : ℝ) := by
      simp only [W]; have hle_succ : q * K + 1 ≤ (q + 1) * K + 1 := by
        have := hqK_le q; rw [add_mul, one_mul]; omega
      rw [← Finset.sum_range_add_sum_Ico _ hle_succ, add_sub_cancel_left]
      calc ∑ m ∈ Finset.Ico (q * K + 1) ((q + 1) * K + 1), w m
          ≤ ∑ _ ∈ Finset.Ico (q * K + 1) ((q + 1) * K + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun m _ ↦ hw_le1 m
        _ = (K : ℝ) := by
            simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_inj]
            rw [add_mul, one_mul]; omega
    linarith
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt ((K : ℝ) / (SK - 1) + 1) hSK_gt1
  have h1 := hW_diff q
  have h2 : (K : ℝ) / (SK - 1) + 1 < W (q * K) := hq.trans_le (hW_pow q)
  have h3 : (K : ℝ) + (SK - 1) < (SK - 1) * W (q * K) := by
    have := mul_lt_mul_of_pos_left h2 (sub_pos.mpr hSK_gt1)
    have hne : SK - 1 ≠ 0 := (sub_pos.mpr hSK_gt1).ne'; field_simp at this; linarith
  linarith

/-- **Theorem 2**: for every $d \ge 2$, the critical parameter
$\hat{p}_c(d)$ of the oriented frog model on $\mathbb{T}_d$ is characterized as the unique root
in $(0, 1)$ of
$$\sum_{k \ge 1} d^k r(\hat{p}_c(d), d)^k \prod_{i=1}^{k-1} (1 - r(\hat{p}_c(d), d)^i) = 1.$$ -/
theorem graalSeries_paramR_pCritOriented_eq_one {d : ℕ} (hd : 2 ≤ d) :
    graalSeries d (paramR d (pCritOriented d)) = 1 := by
  have hd1 : 1 ≤ d := by omega
  let rU := explicitRU d
  have hrU_mem : rU ∈ Ioo (0 : ℝ) (1 / (d : ℝ)) := explicitRU_mem_Ioo hd
  have hrU_icc : rU ∈ Icc (0 : ℝ) (1 / (d : ℝ)) := ⟨hrU_mem.1.le, hrU_mem.2.le⟩
  have hU_neg : polyU d rU < 0 := polyU_explicitRU_neg hd
  have hlow_gt1 : 1 < seriesLowerBound d rU := by
    by_contra hle; push Not at hle
    have := (seriesLowerBound_le_one_iff hd hrU_mem.2).mp hle; linarith
  have hgraal_rU_gt1 : 1 < graalSeries d rU :=
    hlow_gt1.trans_le (seriesLowerBound_le_graalSeries_le_seriesUpperBound hd hrU_mem).1
  let pU := paramP d rU
  have hpU_mem : pU ∈ Icc (0 : ℝ) 1 := mapsTo_paramP hd hrU_icc
  have hr_pU : paramR d pU = rU := paramR_paramP hd hrU_icc
  have hpU_lt1 : pU < 1 := by
    by_contra hge; push Not at hge; have hpU1 : pU = 1 := le_antisymm hpU_mem.2 hge
    have : rU = 1 / (d : ℝ) := by rw [← hr_pU, hpU1, paramR_one hd]
    linarith [hrU_mem.2]
  have hpU_surv : 0 < (frogMeasure d pU).real (OrientedFrogSurvives d) :=
    measureReal_orientedFrogSurvives_pos_of_exists_one_lt hd
      (exists_one_lt_mul_orientedRayProb_of_one_lt_graalSeries hd hpU_mem (by rwa [hr_pU]))
  have hpc_mem : pCritOriented d ∈ Icc (0 : ℝ) 1 := pCritOriented_mem_Icc hd1
  have hpc_le_pU : pCritOriented d ≤ pU := csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨hpU_mem, hpU_surv⟩
  let g : ℝ → ℝ := fun p ↦ graalSeries d (paramR d p)
  have hg_cont : ContinuousOn g (Icc 0 pU) := by
    refine (continuousOn_graalSeries hd hrU_mem.1.le hrU_mem.2).comp
      ((continuousOn_paramR hd).mono (Icc_subset_Icc le_rfl hpU_mem.2)) fun p hp ↦ ?_
    refine ⟨(mapsTo_paramR hd ⟨hp.1, hp.2.trans hpU_mem.2⟩).1, ?_⟩
    rw [← hr_pU]
    exact (strictMonoOn_paramR hd).monotoneOn ⟨hp.1, hp.2.trans hpU_mem.2⟩ hpU_mem hp.2
  have hg_zero : g 0 = 0 := by simp only [g, paramR_zero, graalSeries_zero]
  have hg_pU : 1 < g pU := by simpa [g, hr_pU] using hgraal_rU_gt1
  rcases lt_trichotomy (g (pCritOriented d)) 1 with hlt | heq | hgt
  · exfalso
    have hmem_ivt : (1 + g (pCritOriented d)) / 2 ∈ Icc (g (pCritOriented d)) (g pU) :=
      ⟨by linarith, by linarith⟩
    obtain ⟨p', hp'_mem, hp'_eq⟩ :=
      intermediate_value_Icc hpc_le_pU (hg_cont.mono (Icc_subset_Icc hpc_mem.1 le_rfl)) hmem_ivt
    have hp'_ne_pc : p' ≠ pCritOriented d := fun h ↦ by rw [h] at hp'_eq; linarith
    have hp'_gt_pc : pCritOriented d < p' := lt_of_le_of_ne hp'_mem.1 (Ne.symm hp'_ne_pc)
    have hp'_icc : p' ∈ Icc (0 : ℝ) 1 :=
      ⟨hpc_mem.1.trans hp'_mem.1, hp'_mem.2.trans hpU_mem.2⟩
    have hp'_ico : p' ∈ Ico (0 : ℝ) 1 := ⟨hp'_icc.1, hp'_mem.2.trans_lt hpU_lt1⟩
    have hsurv_pos :=
      measureReal_orientedFrogSurvives_pos_of_gt_pCritOriented hd1 hp'_icc hp'_gt_pc
    have hsurv_zero := measureReal_orientedFrogSurvives_eq_zero_of_tendsto_mul_orientedRayProb hd
      (tendsto_mul_orientedRayProb_zero_of_graalSeries_lt_one hd hp'_ico
        (by dsimp [g] at hp'_eq; linarith))
    linarith
  · exact heq
  · exfalso
    have hmem_ivt : (1 + g (pCritOriented d)) / 2 ∈ Icc (g 0) (g (pCritOriented d)) :=
      ⟨by linarith, by linarith⟩
    obtain ⟨p', hp'_mem, hp'_eq⟩ :=
      intermediate_value_Icc hpc_mem.1 (hg_cont.mono (Icc_subset_Icc le_rfl hpc_le_pU)) hmem_ivt
    have hp'_ne_pc : p' ≠ pCritOriented d := fun h ↦ by rw [h] at hp'_eq; linarith
    have hp'_lt_pc : p' < pCritOriented d := lt_of_le_of_ne hp'_mem.2 hp'_ne_pc
    have hp'_icc : p' ∈ Icc (0 : ℝ) 1 := ⟨hp'_mem.1, hp'_mem.2.trans hpc_mem.2⟩
    have hsurv_zero :=
      measureReal_orientedFrogSurvives_eq_zero_of_lt_pCritOriented hp'_icc hp'_lt_pc
    have hsurv_pos := measureReal_orientedFrogSurvives_pos_of_exists_one_lt hd
      (exists_one_lt_mul_orientedRayProb_of_one_lt_graalSeries hd hp'_icc
        (by dsimp [g] at hp'_eq; linarith))
    linarith

end TheoremGraal

end Papers.arxiv_2206_13695
