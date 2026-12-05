module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, Yurii
   Kolomoitsev, "Spline Representation and Redundancies of One-Dimensional ReLU Neural Network
   Models", arXiv:2207.14609, https://arxiv.org/abs/2207.14609. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14609.ShallowNetwork
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# ReLU–Spline Composition (Section 3.1, Lemma 3.1)

This module formalizes the ReLU–spline composition theory of Section 3.1 in Plonka, Riebe, and
Kolomoitsev (`arXiv:2207.14609`):

* **Lemma 3.1**: exact closed-form representation
  `relu_comp_cplSplineEval` of $\sigma \circ f$ for $f \in \Sigma_n$, proving
  $\sigma \circ f \in \Sigma_{2n+1}$ (`relu_comp_mem_cplSplineSpace`).
* **Remark (`Relu_spline.tex`, lines 432–434)**: sharp active-breakpoint upper bound
  `ncard_activeBreakpointSet_relu_comp_le` showing $\sigma \circ f$ has at most
  $n + 1 + \lfloor (n + 1) / 2 \rfloor$ active breakpoints for every $f \in \Sigma_n$.

## Source correspondence

* `Relu_spline.tex`, lines 350–434: Lemma 3.1 and Remark
  L432–434.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_14609

open FreeKnotSpline Matrix
open scoped Topology

/-! ### Lemma 3.1 and Active-Breakpoint Bound -/

/-- Asymptotic slope $\tilde{c} = -\sigma(-c)$ of $\sigma \circ f$ in Lemma 3.1. -/
noncomputable def reluCompSlope (c : ℝ) : ℝ :=
  -relu (-c)

theorem reluCompSlope_def (c : ℝ) : reluCompSlope c = -relu (-c) := by rfl

/-- Asymptotic intercept $\tilde{b} = b \chi_{(-\infty,0)}(c) + \sigma(b) \chi_{\{0\}}(c)$ of
$\sigma \circ f$ in Lemma 3.1. -/
noncomputable def reluCompIntercept (c b : ℝ) : ℝ :=
  if c < 0 then b else if c = 0 then relu b else 0

theorem reluCompIntercept_def (c b : ℝ) :
    reluCompIntercept c b = if c < 0 then b else if c = 0 then relu b else 0 := by
  rfl

/-- Old-knot weight $\tilde{\alpha}_k$ of $\sigma \circ f$ at $x_k$ in Lemma 3.1.
Here $0$-indexed `k : Fin n` corresponds to the paper's $1$-indexed $k \in \{1, \dots, n\}$, so the
paper's $\mu_k$ and $\mu_{k-1}$ are `splineSlope c α k.succ` and `splineSlope c α k.castSucc`. -/
noncomputable def reluCompOldWeight {n : ℕ} (c b : ℝ) (x α : Fin n → ℝ) (k : Fin n) : ℝ :=
  let fk := cplSplineEval c b x α (x k)
  if 0 < fk then α k
  else if fk = 0 then relu (splineSlope c α k.succ) + relu (-splineSlope c α k.castSucc)
  else 0

theorem reluCompOldWeight_def {n : ℕ} (c b : ℝ) (x α : Fin n → ℝ) (k : Fin n) :
    reluCompOldWeight c b x α k =
      let fk := cplSplineEval c b x α (x k)
      if 0 < fk then α k
      else if fk = 0 then relu (splineSlope c α k.succ) + relu (-splineSlope c α k.castSucc)
      else 0 := by
  rfl

/-- Candidate singular-zero knot $\tilde{x}_\nu = -\eta_\nu / \mu_\nu$ for $\mu_\nu \neq 0$ (and
$0$ as an unused placeholder when $\mu_\nu = 0$, where `reluCompNewWeight = 0`). -/
noncomputable def reluCompZeroKnot {n : ℕ} (c b : ℝ) (x α : Fin n → ℝ) (ν : Fin (n + 1)) : ℝ :=
  if splineSlope c α ν ≠ 0 then -splineIntercept b x α ν / splineSlope c α ν else 0

theorem reluCompZeroKnot_def {n : ℕ} (c b : ℝ) (x α : Fin n → ℝ) (ν : Fin (n + 1)) :
    reluCompZeroKnot c b x α ν =
      if splineSlope c α ν ≠ 0 then -splineIntercept b x α ν / splineSlope c α ν else 0 := by
  rfl

/-- New-knot weight $\beta_\nu = |\mu_\nu| \chi_{(x_\nu, x_{\nu+1})}(\tilde{x}_\nu)$ in Lemma
3.1, explicitly guarded by $\mu_\nu \neq 0$. -/
noncomputable def reluCompNewWeight {n : ℕ} (c b : ℝ) (x α : Fin n → ℝ) (ν : Fin (n + 1)) : ℝ :=
  if splineSlope c α ν ≠ 0 then
    (knotCell x ν).indicator (fun _ ↦ |splineSlope c α ν|) (reluCompZeroKnot c b x α ν)
  else 0

theorem reluCompNewWeight_def {n : ℕ} (c b : ℝ) (x α : Fin n → ℝ) (ν : Fin (n + 1)) :
    reluCompNewWeight c b x α ν =
      if splineSlope c α ν ≠ 0 then
        (knotCell x ν).indicator (fun _ ↦ |splineSlope c α ν|) (reluCompZeroKnot c b x α ν)
      else 0 := by
  rfl

theorem reluCompNewWeight_of_mem {n : ℕ} (c b : ℝ) (x α : Fin n → ℝ) {ν : Fin (n + 1)}
    (hμ : splineSlope c α ν ≠ 0) (hmem : reluCompZeroKnot c b x α ν ∈ knotCell x ν) :
    reluCompNewWeight c b x α ν = |splineSlope c α ν| := by
  simp [reluCompNewWeight, hμ, Set.indicator_of_mem hmem]

theorem reluCompNewWeight_eq_zero_of_notMem {n : ℕ} (c b : ℝ) (x α : Fin n → ℝ) {ν : Fin (n + 1)}
    (hnot : reluCompZeroKnot c b x α ν ∉ knotCell x ν) :
    reluCompNewWeight c b x α ν = 0 := by
  by_cases hμ : splineSlope c α ν ≠ 0 <;> simp [reluCompNewWeight, hμ, Set.indicator_of_notMem hnot]

theorem reluCompNewWeight_eq_zero_of_slope_eq_zero {n : ℕ} (c b : ℝ) (x α : Fin n → ℝ)
    {ν : Fin (n + 1)} (hμ : splineSlope c α ν = 0) :
    reluCompNewWeight c b x α ν = 0 := by
  simp [reluCompNewWeight, hμ]

private lemma exists_local_affine_cplSplineEval (q₁ q₀ : ℝ) {N : ℕ} (y w : Fin N → ℝ) (z : ℝ) :
    ∃ ε > 0,
      (∀ t ∈ Set.Icc z (z + ε),
        cplSplineEval q₁ q₀ y w t =
          cplSplineEval q₁ q₀ y w z + rightSlope (cplSplineEval q₁ q₀ y w) z * (t - z)) ∧
      (∀ t ∈ Set.Icc (z - ε) z,
        cplSplineEval q₁ q₀ y w t =
          cplSplineEval q₁ q₀ y w z + leftSlope (cplSplineEval q₁ q₀ y w) z * (t - z)) := by
  classical
  let S : Finset ℝ := (Finset.univ.filter (fun i : Fin N ↦ y i ≠ z)).image (fun i ↦ |y i - z|)
  let ε : ℝ := if hS : S.Nonempty then S.min' hS / 2 else 1
  have hε : 0 < ε := by
    by_cases hS : S.Nonempty
    · simp only [ε, hS, ↓reduceDIte]
      rcases Finset.mem_image.mp (Finset.min'_mem S hS) with ⟨i, hi, heq⟩
      have hpos : 0 < |y i - z| := abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hi).2)
      linarith
    · simp [ε, hS]
  have hsep : ∀ i : Fin N, y i ≠ z → ε < |y i - z| := by
    intro i hne
    have hmem : |y i - z| ∈ S :=
      Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
    have hS : S.Nonempty := ⟨_, hmem⟩
    simp only [ε, hS, ↓reduceDIte]
    have hle := Finset.min'_le S _ hmem
    have hpos : 0 < S.min' hS := by
      rcases Finset.mem_image.mp (Finset.min'_mem S hS) with ⟨j, hj, heq⟩
      rw [← heq]
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hj).2)
    linarith
  refine ⟨ε, hε, ?_, ?_⟩
  · intro t ht
    rw [cplSplineEval_apply, cplSplineEval_apply, rightSlope_cplSplineEval]
    have hsum : (∑ i : Fin N, w i * relu (t - y i)) - (∑ i : Fin N, w i * relu (z - y i)) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ y i ≤ z), w i) * (t - z) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : y i ≤ z
      · simp only [hi, ↓reduceIte]
        rw [relu_of_nonneg (by linarith [ht.1]), relu_of_nonneg (by linarith)]
        ring
      · simp only [hi, ↓reduceIte, zero_mul]
        push Not at hi
        have hgt := hsep i (ne_of_gt hi)
        rw [abs_of_pos (sub_pos.mpr hi)] at hgt
        rw [relu_of_nonpos (by linarith [ht.2]), relu_of_nonpos (by linarith), sub_self]
    linarith
  · intro t ht
    rw [cplSplineEval_apply, cplSplineEval_apply, leftSlope_cplSplineEval]
    have hsum : (∑ i : Fin N, w i * relu (t - y i)) - (∑ i : Fin N, w i * relu (z - y i)) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ y i < z), w i) * (t - z) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : y i < z
      · simp only [hi, ↓reduceIte]
        have hgt := hsep i (ne_of_lt hi)
        rw [abs_of_neg (sub_neg.mpr hi), neg_sub] at hgt
        rw [relu_of_nonneg (by linarith [ht.1]), relu_of_nonneg (by linarith)]
        ring
      · simp only [hi, ↓reduceIte, zero_mul]
        push Not at hi
        rw [relu_of_nonpos (by linarith [ht.2]), relu_of_nonpos (by linarith), sub_self]
    linarith

private lemma exists_local_affine_relu_comp (c b : ℝ) {n : ℕ} (x α : Fin n → ℝ) (z : ℝ) :
    let f := cplSplineEval c b x α
    let sR := if 0 < f z then rightSlope f z else if f z = 0 then relu (rightSlope f z) else 0
    let sL := if 0 < f z then leftSlope f z else if f z = 0 then -relu (-leftSlope f z) else 0
    ∃ ε > 0,
      (∀ t ∈ Set.Icc z (z + ε), relu (f t) = relu (f z) + sR * (t - z)) ∧
      (∀ t ∈ Set.Icc (z - ε) z, relu (f t) = relu (f z) + sL * (t - z)) := by
  intro f sR sL
  obtain ⟨ε₀, hε₀, hR, hL⟩ := exists_local_affine_cplSplineEval c b x α z
  rcases lt_trichotomy (f z) 0 with hneg | hzero | hpos
  · have hopen : {t : ℝ | f t < 0} ∈ 𝓝 z :=
      (isOpen_lt (continuous_cplSplineEval c b x α) continuous_const).mem_nhds hneg
    rcases Metric.mem_nhds_iff.mp hopen with ⟨δ, hδ, hball⟩
    let ε := min ε₀ (δ / 2)
    have hε : 0 < ε := lt_min hε₀ (half_pos hδ)
    have hfz1 : ¬ 0 < f z := not_lt_of_gt hneg
    have hfz2 : ¬ f z = 0 := ne_of_lt hneg
    refine ⟨ε, hε, ?_, ?_⟩
    · intro t ht
      have hft : f t ≤ 0 := le_of_lt <| hball <| Metric.mem_ball.mpr <| by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        linarith [ht.2, min_le_right ε₀ (δ / 2)]
      have hsR : sR = 0 := by simp [sR, hfz1, hfz2]
      rw [hsR, relu_of_nonpos hft, relu_of_nonpos (le_of_lt hneg)]
      ring
    · intro t ht
      have hft : f t ≤ 0 := le_of_lt <| hball <| Metric.mem_ball.mpr <| by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
        linarith [ht.1, min_le_right ε₀ (δ / 2)]
      have hsL : sL = 0 := by simp [sL, hfz1, hfz2]
      rw [hsL, relu_of_nonpos hft, relu_of_nonpos (le_of_lt hneg)]
      ring
  · refine ⟨ε₀, hε₀, ?_, ?_⟩
    · intro t ht
      have hsR : sR = relu (rightSlope f z) := by simp [sR, hzero]
      rw [hsR, hzero, relu_of_nonpos le_rfl, zero_add]
      have hft : f t = (t - z) * rightSlope f z := by
        have := hR t ht
        dsimp only [f] at this hzero ⊢
        linarith
      rw [hft, relu_mul_of_nonneg (sub_nonneg.mpr ht.1), mul_comm]
    · intro t ht
      have hsL : sL = -relu (-leftSlope f z) := by simp [sL, hzero]
      rw [hsL, hzero, relu_of_nonpos le_rfl, zero_add]
      have hft : f t = (z - t) * (-leftSlope f z) := by
        have := hL t ht
        dsimp only [f] at this hzero ⊢
        linarith
      rw [hft, relu_mul_of_nonneg (sub_nonneg.mpr ht.2)]
      ring
  · have hopen : {t : ℝ | 0 < f t} ∈ 𝓝 z :=
      (isOpen_lt continuous_const (continuous_cplSplineEval c b x α)).mem_nhds hpos
    rcases Metric.mem_nhds_iff.mp hopen with ⟨δ, hδ, hball⟩
    let ε := min ε₀ (δ / 2)
    have hε : 0 < ε := lt_min hε₀ (half_pos hδ)
    refine ⟨ε, hε, ?_, ?_⟩
    · intro t ht
      have hft : 0 ≤ f t := le_of_lt <| hball <| Metric.mem_ball.mpr <| by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        linarith [ht.2, min_le_right ε₀ (δ / 2)]
      have hsR : sR = rightSlope f z := by simp [sR, hpos]
      rw [hsR, relu_of_nonneg hft, relu_of_nonneg (le_of_lt hpos)]
      exact hR t ⟨ht.1, by linarith [ht.2, min_le_left ε₀ (δ / 2)]⟩
    · intro t ht
      have hft : 0 ≤ f t := le_of_lt <| hball <| Metric.mem_ball.mpr <| by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
        linarith [ht.1, min_le_right ε₀ (δ / 2)]
      have hsL : sL = leftSlope f z := by simp [sL, hpos]
      rw [hsL, relu_of_nonneg hft, relu_of_nonneg (le_of_lt hpos)]
      exact hL t ⟨by linarith [ht.1, min_le_left ε₀ (δ / 2)], ht.2⟩

private lemma exists_mem_knotCell_of_notMem_range {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    {z : ℝ} (hz : ∀ k : Fin n, x k ≠ z) :
    ∃ ν : Fin (n + 1), z ∈ knotCell x ν := by
  classical
  let S := Finset.univ.filter (fun k : Fin n ↦ x k < z)
  have hlt : S.card < n + 1 := Nat.lt_succ_of_le (le_trans (Finset.card_le_univ S) (by simp))
  refine ⟨⟨S.card, hlt⟩, ?_⟩
  rw [mem_knotCell_iff]
  have hdown : ∀ (i j : Fin n), i ≤ j → j ∈ S → i ∈ S := by
    intro i j hij hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_lt (hx.monotone hij) (Finset.mem_filter.mp hj).2⟩
  have hS_eq : S = Finset.univ.filter (fun k : Fin n ↦ k.val < S.card) := by
    by_contra hne
    by_cases hsub : S ⊆ Finset.univ.filter (fun k : Fin n ↦ k.val < S.card)
    · have hcard := Finset.card_lt_card (lt_of_le_of_ne hsub hne)
      have hcard_rhs : (Finset.univ.filter (fun k : Fin n ↦ k.val < S.card)).card ≤ S.card := by
        have hmap : Finset.univ.filter (fun k : Fin n ↦ k.val < S.card) =
            (Finset.range S.card).attach.map
              ⟨fun m ↦ ⟨m.1, lt_of_lt_of_le (Finset.mem_range.mp m.2) (Nat.le_of_lt_succ hlt)⟩,
               fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
          exact ⟨fun hk ↦ ⟨k.val, hk, rfl⟩, fun ⟨m, hm, hmk⟩ ↦ hmk ▸ hm⟩
        rw [hmap, Finset.card_map, Finset.card_attach, Finset.card_range]
      omega
    · obtain ⟨j, hjS, hjnot⟩ := Finset.not_subset.mp hsub
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjnot
      have hsup : Finset.univ.filter (fun k : Fin n ↦ k.val ≤ j.val) ⊆ S := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact hdown k j (Fin.mk_le_mk.mpr hk) hjS
      have hcard_le := Finset.card_le_card hsup
      have hcard_lhs : (Finset.univ.filter (fun k : Fin n ↦ k.val ≤ j.val)).card = j.val + 1 := by
        have hmap : Finset.univ.filter (fun k : Fin n ↦ k.val ≤ j.val) =
            (Finset.range (j.val + 1)).attach.map
              ⟨fun m ↦ ⟨m.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp m.2)) j.isLt⟩,
               fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range, Nat.lt_succ_iff]
          exact ⟨fun hk ↦ ⟨k.val, hk, rfl⟩, fun ⟨m, hm, hmk⟩ ↦ hmk ▸ hm⟩
        rw [hmap, Finset.card_map, Finset.card_attach, Finset.card_range]
      omega
  constructor
  · intro k hk
    have hkS : k ∈ S := by
      rw [hS_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    exact (Finset.mem_filter.mp hkS).2
  · intro k hk
    have hknot : k ∉ S := by
      rw [hS_eq]
      simp [not_lt.mpr hk]
    have hle : z ≤ x k :=
      not_lt.mp fun hltz ↦ hknot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hltz⟩)
    exact lt_of_le_of_ne hle (hz k).symm

/-- **Lemma 3.1**: Exact closed-form representation of
$(\sigma \circ f)(t)$ for any CPL spline $f(t) = c t + b + \sum_{k=1}^n \alpha_k \sigma(t - x_k)$
with $x_1 < \dots < x_n$. -/
theorem relu_comp_cplSplineEval {n : ℕ} (c b : ℝ) {x : Fin n → ℝ} (hx : StrictMono x)
    (α : Fin n → ℝ) (t : ℝ) :
    relu (cplSplineEval c b x α t) =
      reluCompSlope c * t + reluCompIntercept c b +
        (∑ k : Fin n, reluCompOldWeight c b x α k * relu (t - x k)) +
        (∑ ν : Fin (n + 1),
          reluCompNewWeight c b x α ν * relu (t - reluCompZeroKnot c b x α ν)) := by
  classical
  let f := cplSplineEval c b x α
  let y : Fin (n + (n + 1)) → ℝ :=
    Sum.elim x (reluCompZeroKnot c b x α) ∘ finSumFinEquiv.symm
  let w : Fin (n + (n + 1)) → ℝ :=
    Sum.elim (reluCompOldWeight c b x α) (reluCompNewWeight c b x α) ∘ finSumFinEquiv.symm
  let R := cplSplineEval (reluCompSlope c) (reluCompIntercept c b) y w
  have hR_eq : ∀ u : ℝ, R u =
      reluCompSlope c * u + reluCompIntercept c b +
        (∑ k : Fin n, reluCompOldWeight c b x α k * relu (u - x k)) +
        (∑ ν : Fin (n + 1),
          reluCompNewWeight c b x α ν * relu (u - reluCompZeroKnot c b x α ν)) := by
    intro u
    simp only [R, cplSplineEval_apply]
    have hsum : (∑ i : Fin (n + (n + 1)), w i * relu (u - y i)) =
        (∑ k : Fin n, reluCompOldWeight c b x α k * relu (u - x k)) +
        (∑ ν : Fin (n + 1),
          reluCompNewWeight c b x α ν * relu (u - reluCompZeroKnot c b x α ν)) := by
      rw [← Equiv.sum_comp finSumFinEquiv]
      simp [y, w, Fintype.sum_sum_type]
    rw [hsum]
    ring
  rw [← hR_eq t]
  have hjump : ∀ z : ℝ,
      (if 0 < f z then rightSlope f z else if f z = 0 then relu (rightSlope f z) else 0) -
      (if 0 < f z then leftSlope f z else if f z = 0 then -relu (-leftSlope f z) else 0) =
        slopeJump R z := by
    intro z
    have hRjump : slopeJump R z =
        (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ x k = z), reluCompOldWeight c b x α k) +
        (∑ ν ∈ Finset.univ.filter (fun ν : Fin (n + 1) ↦ reluCompZeroKnot c b x α ν = z),
          reluCompNewWeight c b x α ν) := by
      rw [slopeJump_cplSplineEval, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
        ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp [y, w]
    rw [hRjump]
    by_cases hknot : ∃ k : Fin n, x k = z
    · rcases hknot with ⟨k, rfl⟩
      have hfilt1 : Finset.univ.filter (fun j : Fin n ↦ x j = x k) = {k} := by
        ext j; simp [hx.injective.eq_iff]
      have hfilt2 : (∑ ν ∈ Finset.univ.filter
          (fun ν : Fin (n + 1) ↦ reluCompZeroKnot c b x α ν = x k),
          reluCompNewWeight c b x α ν) = 0 := by
        refine Finset.sum_eq_zero fun ν hν ↦ reluCompNewWeight_eq_zero_of_notMem c b x α ?_
        rw [(Finset.mem_filter.mp hν).2]
        exact knot_notMem_knotCell x ν k
      rw [hfilt1, Finset.sum_singleton, hfilt2, add_zero]
      have hrk := rightSlope_cplSplineEval_knot c b hx α k
      have hlk := leftSlope_cplSplineEval_knot c b hx α k
      have hjk := slopeJump_cplSplineEval_knot c b hx.injective α k
      rw [slopeJump_def] at hjk
      rcases lt_trichotomy (cplSplineEval c b x α (x k)) 0 with hneg | hzero | hpos
      · have hfz1 : ¬ 0 < cplSplineEval c b x α (x k) := not_lt_of_gt hneg
        have hfz2 : ¬ cplSplineEval c b x α (x k) = 0 := ne_of_lt hneg
        simp only [reluCompOldWeight, f, hfz1, hfz2, ↓reduceIte, sub_self]
      · simp only [reluCompOldWeight, f, hzero, lt_irrefl, ↓reduceIte, hrk, hlk, sub_neg_eq_add]
      · simp only [reluCompOldWeight, f, hpos, ↓reduceIte]
        exact hjk
    · push Not at hknot
      have hfilt1 : Finset.univ.filter (fun k : Fin n ↦ x k = z) = ∅ := by
        ext k; simp [hknot k]
      rw [hfilt1, Finset.sum_empty, zero_add]
      obtain ⟨ν, hν⟩ := exists_mem_knotCell_of_notMem_range hx hknot
      rcases mem_knotCell_iff.mp hν with ⟨hν1, hν2⟩
      have hhr : rightSlope f z = splineSlope c α ν := by
        rw [rightSlope_cplSplineEval, splineSlope_def]
        congr 1; congr 1; ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hle ↦ not_le.mp fun hge ↦ not_lt_of_ge hle (hν2 k hge),
          fun hlt ↦ le_of_lt (hν1 k hlt)⟩
      have hhl : leftSlope f z = splineSlope c α ν := by
        rw [leftSlope_cplSplineEval, splineSlope_def]
        congr 1; congr 1; ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hlt ↦ not_le.mp fun hge ↦ lt_asymm hlt (hν2 k hge), fun hlt ↦ hν1 k hlt⟩
      have hfz_eq : f z = splineSlope c α ν * z + splineIntercept b x α ν :=
        cplSplineEval_eq_affine_on_knotCell c b x α ν hν
      have hother : ∀ μ : Fin (n + 1), μ ≠ ν →
          reluCompZeroKnot c b x α μ = z → reluCompNewWeight c b x α μ = 0 := by
        intro μ hne hμz
        refine reluCompNewWeight_eq_zero_of_notMem c b x α ?_
        rw [hμz]
        exact Set.disjoint_left.mp (disjoint_knotCell x hne.symm) hν
      rw [hhr, hhl]
      by_cases hμ0 : splineSlope c α ν = 0
      · have hw0 : ∀ μ : Fin (n + 1),
            μ ∈ Finset.univ.filter (fun μ ↦ reluCompZeroKnot c b x α μ = z) →
            reluCompNewWeight c b x α μ = 0 := by
          intro μ hμ
          by_cases hμν : μ = ν
          · subst hμν; exact reluCompNewWeight_eq_zero_of_slope_eq_zero c b x α hμ0
          · exact hother μ hμν (Finset.mem_filter.mp hμ).2
        rw [Finset.sum_eq_zero hw0, hμ0]
        by_cases hfpos : 0 < f z
        · simp [hfpos]
        · by_cases hf0 : f z = 0 <;> simp [hfpos, hf0]
      · by_cases hroot : reluCompZeroKnot c b x α ν = z
        · have hsum_single : (∑ μ ∈ Finset.univ.filter (fun μ ↦ reluCompZeroKnot c b x α μ = z),
              reluCompNewWeight c b x α μ) = reluCompNewWeight c b x α ν := by
            refine Finset.sum_eq_single ν (fun μ hμ hne ↦ hother μ hne (Finset.mem_filter.mp hμ).2)
              fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot⟩))
          rw [hsum_single]
          have hfz0 : f z = 0 := by
            rw [hfz_eq, ← hroot]
            simp only [reluCompZeroKnot, ne_eq, hμ0, not_false_eq_true, ↓reduceIte]
            field_simp [hμ0]
            ring
          have hwν : reluCompNewWeight c b x α ν = |splineSlope c α ν| :=
            reluCompNewWeight_of_mem c b x α hμ0 (hroot ▸ hν)
          rw [hwν, hfz0]
          simp only [lt_irrefl, ↓reduceIte, sub_neg_eq_add]
          rcases lt_or_gt_of_ne hμ0 with hlt | hgt
          · rw [relu_of_nonpos (le_of_lt hlt), relu_of_nonneg (by linarith), abs_of_neg hlt]
            ring
          · rw [relu_of_nonneg (le_of_lt hgt), relu_of_nonpos (by linarith), abs_of_pos hgt]
            ring
        · have hw0 : ∀ μ : Fin (n + 1),
              μ ∈ Finset.univ.filter (fun μ ↦ reluCompZeroKnot c b x α μ = z) →
              reluCompNewWeight c b x α μ = 0 := by
            intro μ hμ
            have hzμ := (Finset.mem_filter.mp hμ).2
            exact hother μ (fun heq ↦ hroot (heq ▸ hzμ)) hzμ
          rw [Finset.sum_eq_zero hw0]
          have hfz_ne : f z ≠ 0 := by
            intro h0
            apply hroot
            simp only [reluCompZeroKnot, ne_eq, hμ0, not_false_eq_true, ↓reduceIte]
            rw [hfz_eq] at h0
            have h1 : splineSlope c α ν * z = -splineIntercept b x α ν := by linarith
            rw [← h1, mul_div_cancel_left₀ z hμ0]
          by_cases hfpos : 0 < f z
          · simp [hfpos]
          · simp [hfpos, hfz_ne]
  let D : ℝ → ℝ := fun u ↦ relu (f u) - R u
  let s : ℝ → ℝ := fun z ↦
    (if 0 < f z then rightSlope f z else if f z = 0 then relu (rightSlope f z) else 0) -
      rightSlope R z
  have hD_loc : ∀ z : ℝ, ∃ ε > 0, ∀ u ∈ Set.Ioo (z - ε) (z + ε), D u = D z + s z * (u - z) := by
    intro z
    obtain ⟨ε₁, hε₁, hL_R, hL_L⟩ := exists_local_affine_relu_comp c b x α z
    obtain ⟨ε₂, hε₂, hR_R, hR_L⟩ :=
      exists_local_affine_cplSplineEval (reluCompSlope c) (reluCompIntercept c b) y w z
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun u hu ↦ ?_⟩
    by_cases huz : z ≤ u
    · have h1 : relu (f u) = relu (f z) +
          (if 0 < f z then rightSlope f z else if f z = 0 then relu (rightSlope f z) else 0) *
            (u - z) := hL_R u ⟨huz, by linarith [hu.2, min_le_left ε₁ ε₂]⟩
      have h2 : R u = R z + rightSlope R z * (u - z) :=
        hR_R u ⟨huz, by linarith [hu.2, min_le_right ε₁ ε₂]⟩
      change relu (f u) - R u = (relu (f z) - R z) +
        ((if 0 < f z then rightSlope f z else if f z = 0 then relu (rightSlope f z) else 0) -
          rightSlope R z) * (u - z)
      linarith
    · push Not at huz
      have h1 : relu (f u) = relu (f z) +
          (if 0 < f z then leftSlope f z else if f z = 0 then -relu (-leftSlope f z) else 0) *
            (u - z) := hL_L u ⟨by linarith [hu.1, min_le_left ε₁ ε₂], le_of_lt huz⟩
      have h2 : R u = R z + leftSlope R z * (u - z) :=
        hR_L u ⟨by linarith [hu.1, min_le_right ε₁ ε₂], le_of_lt huz⟩
      have hj := hjump z
      rw [slopeJump_def] at hj
      change relu (f u) - R u = (relu (f z) - R z) +
        ((if 0 < f z then rightSlope f z else if f z = 0 then relu (rightSlope f z) else 0) -
          rightSlope R z) * (u - z)
      nlinarith
  have hhasDeriv_D : ∀ z : ℝ, HasDerivAt D (s z) z := by
    intro z
    obtain ⟨ε, hε, hloc⟩ := hD_loc z
    have hlo : z - ε < z := by linarith
    have hhi : z < z + ε := by linarith
    have hev : (fun u ↦ D z + s z * (u - z)) =ᶠ[𝓝 z] D := by
      filter_upwards [Ioo_mem_nhds hlo hhi] with u hu
      exact (hloc u hu).symm
    have hlin : HasDerivAt (fun u : ℝ ↦ D z + s z * (u - z)) (s z) z := by
      simpa using (((hasDerivAt_id z).sub_const z).const_mul (s z)).const_add (D z)
    exact hlin.congr_of_eventuallyEq hev.symm
  have hderiv_D_eq : deriv D = s := funext fun z ↦ (hhasDeriv_D z).deriv
  have hhasDeriv_s : ∀ z : ℝ, HasDerivAt s 0 z := by
    intro z
    obtain ⟨ε, hε, hloc⟩ := hD_loc z
    have hlo : z - ε < z := by linarith
    have hhi : z < z + ε := by linarith
    have hs_const : (fun _ : ℝ ↦ s z) =ᶠ[𝓝 z] s := by
      filter_upwards [Ioo_mem_nhds hlo hhi] with u hu
      have hev_u : (fun v ↦ D z + s z * (v - z)) =ᶠ[𝓝 u] D := by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
        exact (hloc v hv).symm
      have hd_u : HasDerivAt D (s z) u := by
        have hlin : HasDerivAt (fun v : ℝ ↦ D z + s z * (v - z)) (s z) u := by
          simpa using (((hasDerivAt_id u).sub_const z).const_mul (s z)).const_add (D z)
        exact hlin.congr_of_eventuallyEq hev_u.symm
      exact (hd_u.deriv.symm.trans (congrFun hderiv_D_eq u))
    exact (hasDerivAt_const z (s z)).congr_of_eventuallyEq hs_const.symm
  have hs_const_global : ∀ z₁ z₂ : ℝ, s z₁ = s z₂ :=
    is_const_of_deriv_eq_zero (fun z ↦ (hhasDeriv_s z).differentiableAt)
      (fun z ↦ (hhasDeriv_s z).deriv)
  let Bknots : Finset ℝ := insert 0 (Finset.univ.image y)
  let B₀ : ℝ := Bknots.min' ⟨0, Finset.mem_insert_self 0 _⟩ - 1
  let Bbound : ℝ := if c ≠ 0 then -(|b| / |c|) - 1 else 0
  let B₁ : ℝ := min B₀ Bbound
  have hD_zero_below : ∀ u : ℝ, u ≤ B₁ → D u = 0 := by
    intro u hu
    have hu_y : ∀ i : Fin (n + (n + 1)), u ≤ y i := by
      intro i
      have hmem : y i ∈ Bknots :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem y (Finset.mem_univ i))
      have hmin := Finset.min'_le Bknots _ hmem
      linarith [min_le_left B₀ Bbound]
    have hu_x : ∀ k : Fin n, u ≤ x k := by
      intro k
      have := hu_y (finSumFinEquiv (Sum.inl k))
      simpa [y] using this
    have hfu : f u = c * u + b := cplSplineEval_eq_affine_below c b x α hu_x
    have hRu : R u = reluCompSlope c * u + reluCompIntercept c b :=
      cplSplineEval_eq_affine_below (reluCompSlope c) (reluCompIntercept c b) y w hu_y
    change relu (f u) - R u = 0
    rw [hfu, hRu]
    rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
    · have hc_ne : c ≠ 0 := ne_of_lt hc_neg
      have hu_bound : u ≤ -(|b| / |c|) - 1 := by
        have := le_trans hu (min_le_right B₀ Bbound)
        simpa [Bbound, hc_ne] using this
      have hcu_pos : 0 ≤ c * u + b := by
        rw [abs_of_neg hc_neg] at hu_bound
        have h1 : |b| / (-c) + 1 ≤ -u := by linarith
        have h2 : (-c) * (|b| / (-c) + 1) ≤ (-c) * (-u) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
        have h3 : (-c) * (|b| / (-c)) = |b| := mul_div_cancel₀ |b| (by linarith)
        have hb_le : -b ≤ |b| := neg_le_abs b
        nlinarith
      simp only [reluCompSlope, reluCompIntercept, hc_neg, ↓reduceIte]
      rw [relu_of_nonneg hcu_pos, relu_of_nonneg (by linarith)]
      ring
    · simp [reluCompSlope, reluCompIntercept]
    · have hc_ne : c ≠ 0 := ne_of_gt hc_pos
      have hu_bound : u ≤ -(|b| / |c|) - 1 := by
        have := le_trans hu (min_le_right B₀ Bbound)
        simpa [Bbound, hc_ne] using this
      have hcu_neg : c * u + b ≤ 0 := by
        rw [abs_of_pos hc_pos] at hu_bound
        have h2 : c * u ≤ c * (-(|b| / c) - 1) :=
          mul_le_mul_of_nonneg_left hu_bound (le_of_lt hc_pos)
        have h3 : c * (|b| / c) = |b| := mul_div_cancel₀ |b| (ne_of_gt hc_pos)
        have hb_le : b ≤ |b| := le_abs_self b
        nlinarith
      have hc_not_lt : ¬ c < 0 := not_lt_of_gt hc_pos
      simp only [reluCompSlope, reluCompIntercept, hc_not_lt, hc_ne, ↓reduceIte]
      rw [relu_of_nonpos hcu_neg, relu_of_nonpos (by linarith)]
      ring
  have hs_B : s (B₁ - 1) = 0 := by
    have hltB : B₁ - 1 < B₁ := by linarith
    have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 (B₁ - 1)] D := by
      filter_upwards [Iio_mem_nhds hltB] with u hu
      exact (hD_zero_below u (le_of_lt hu)).symm
    have hd0 : HasDerivAt D 0 (B₁ - 1) :=
      (hasDerivAt_const (B₁ - 1) (0 : ℝ)).congr_of_eventuallyEq hev.symm
    exact (hhasDeriv_D (B₁ - 1)).unique hd0
  have hs_zero : ∀ z : ℝ, deriv D z = 0 := by
    intro z
    rw [hderiv_D_eq, hs_const_global z (B₁ - 1), hs_B]
  have hD_const : D t = D B₁ :=
    is_const_of_deriv_eq_zero (fun z ↦ (hhasDeriv_D z).differentiableAt) hs_zero t B₁
  have hDt0 : D t = 0 := hD_const.trans (hD_zero_below B₁ le_rfl)
  exact sub_eq_zero.mp hDt0

/-- **Lemma 3.1 (`\label{lemsigma}`, space inclusion)**: If $f \in \Sigma_n$, then
$\sigma \circ f \in \Sigma_{2n+1}$. -/
theorem relu_comp_mem_cplSplineSpace {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ cplSplineSpace n) :
    (fun t ↦ relu (f t)) ∈ cplSplineSpace (2 * n + 1) := by
  rcases mem_cplSplineSpace_iff.mp hf with ⟨c, b, x, α, hx, rfl⟩
  let y : Fin (n + (n + 1)) → ℝ :=
    Sum.elim x (reluCompZeroKnot c b x α) ∘ finSumFinEquiv.symm
  let w : Fin (n + (n + 1)) → ℝ :=
    Sum.elim (reluCompOldWeight c b x α) (reluCompNewWeight c b x α) ∘ finSumFinEquiv.symm
  have hfun : (fun t ↦ relu (cplSplineEval c b x α t)) =
      fun t ↦ reluCompSlope c * t + reluCompIntercept c b +
        ∑ i ∈ (Finset.univ : Finset (Fin (n + (n + 1)))), w i * relu (t - y i) := by
    ext t
    have hsum : (∑ i : Fin (n + (n + 1)), w i * relu (t - y i)) =
        (∑ k : Fin n, reluCompOldWeight c b x α k * relu (t - x k)) +
        (∑ ν : Fin (n + 1),
          reluCompNewWeight c b x α ν * relu (t - reluCompZeroKnot c b x α ν)) := by
      rw [← Equiv.sum_comp finSumFinEquiv]
      simp [y, w, Fintype.sum_sum_type]
    rw [relu_comp_cplSplineEval c b hx α t, hsum]
    ring
  rw [hfun]
  exact finset_sum_relu_mem_cplSplineSpace Finset.univ (by simp; omega) _ _ y w

/-- **Remark (`Relu_spline.tex`, lines 432–434)**: For every $f \in \Sigma_n$, the composed
function $\sigma \circ f$ possesses at most $n + 1 + \lfloor (n + 1) / 2 \rfloor$ active
breakpoints. -/
theorem ncard_activeBreakpointSet_relu_comp_le {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ cplSplineSpace n) :
    Set.ncard (activeBreakpointSet (fun t ↦ relu (f t))) ≤ n + 1 + (n + 1) / 2 := by
  classical
  rcases mem_cplSplineSpace_iff.mp hf with ⟨c, b, x, α, hx, rfl⟩
  by_cases hn0 : n = 0
  · subst hn0
    obtain ⟨_, hcard⟩ := natCard_activeBreakpointSet_le_of_mem_cplSplineSpace
      (relu_comp_mem_cplSplineSpace (mem_cplSplineSpace_iff.mpr ⟨c, b, x, α, hx, rfl⟩))
    simpa using hcard
  let y : Fin (n + (n + 1)) → ℝ :=
    Sum.elim x (reluCompZeroKnot c b x α) ∘ finSumFinEquiv.symm
  let w : Fin (n + (n + 1)) → ℝ :=
    Sum.elim (reluCompOldWeight c b x α) (reluCompNewWeight c b x α) ∘ finSumFinEquiv.symm
  have hfun : (fun t ↦ relu (cplSplineEval c b x α t)) =
      cplSplineEval (reluCompSlope c) (reluCompIntercept c b) y w := by
    ext t
    have hsum : (∑ i : Fin (n + (n + 1)), w i * relu (t - y i)) =
        (∑ k : Fin n, reluCompOldWeight c b x α k * relu (t - x k)) +
        (∑ ν : Fin (n + 1),
          reluCompNewWeight c b x α ν * relu (t - reluCompZeroKnot c b x α ν)) := by
      rw [← Equiv.sum_comp finSumFinEquiv]
      simp [y, w, Fintype.sum_sum_type]
    rw [relu_comp_cplSplineEval c b hx α t, cplSplineEval_apply, hsum]
    ring
  let Sneg : Finset (Fin n) := Finset.univ.filter (fun k ↦ cplSplineEval c b x α (x k) < 0)
  let Snonneg : Finset (Fin n) := Finset.univ.filter (fun k ↦ ¬ cplSplineEval c b x α (x k) < 0)
  let U : Finset (Fin (n + 1)) := Finset.univ.filter (fun ν ↦ reluCompNewWeight c b x α ν ≠ 0)
  have hsub : activeBreakpointSet (fun t ↦ relu (cplSplineEval c b x α t)) ⊆
      ↑(Snonneg.image x ∪ U.image (reluCompZeroKnot c b x α)) := by
    intro z hz
    rw [mem_activeBreakpointSet_iff, hfun, isActiveBreakpoint_cplSplineEval_iff_slopeJump,
      slopeJump_cplSplineEval] at hz
    have hex : ∃ i ∈ Finset.univ.filter (fun i ↦ y i = z), w i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hz (Finset.sum_eq_zero hall)
    rcases hex with ⟨i, hi, hw_ne⟩
    have hyi : y i = z := (Finset.mem_filter.mp hi).2
    obtain ⟨s_idx, rfl⟩ := finSumFinEquiv.surjective i
    cases s_idx with
    | inl k =>
      simp only [Function.comp_apply, y, w, Equiv.symm_apply_apply, Sum.elim_inl] at hyi hw_ne
      have hnotneg : ¬ cplSplineEval c b x α (x k) < 0 := by
        intro hlt
        apply hw_ne
        have h1 : ¬ 0 < cplSplineEval c b x α (x k) := not_lt_of_gt hlt
        have h2 : ¬ cplSplineEval c b x α (x k) = 0 := ne_of_lt hlt
        simp only [reluCompOldWeight, h1, h2, ↓reduceIte]
      exact Finset.mem_coe.mpr <| Finset.mem_union_left _ <|
        Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotneg⟩, hyi⟩
    | inr ν =>
      simp only [Function.comp_apply, y, w, Equiv.symm_apply_apply, Sum.elim_inr] at hyi hw_ne
      exact Finset.mem_coe.mpr <| Finset.mem_union_right _ <|
        Finset.mem_image.mpr ⟨ν, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_ne⟩, hyi⟩
  let Ucov : Finset (Fin (n + 1)) :=
    ({0, Fin.last n} : Finset (Fin (n + 1))) ∪ Sneg.image Fin.castSucc ∪ Sneg.image Fin.succ
  have hU_sub : U ⊆ Ucov := by
    intro ν hν
    have hw_ne : reluCompNewWeight c b x α ν ≠ 0 := (Finset.mem_filter.mp hν).2
    have hcond : splineSlope c α ν ≠ 0 ∧ reluCompZeroKnot c b x α ν ∈ knotCell x ν := by
      refine ⟨fun h0 ↦ hw_ne (reluCompNewWeight_eq_zero_of_slope_eq_zero c b x α h0), ?_⟩
      by_contra hnot
      exact hw_ne (reluCompNewWeight_eq_zero_of_notMem c b x α hnot)
    by_cases h0 : ν = 0
    · subst h0
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
    · by_cases hlast : ν = Fin.last n
      · subst hlast
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
      · have hpos_ν : 0 < ν.val := Nat.pos_of_ne_zero fun hv ↦ h0 (Fin.ext hv)
        have hlt_ν : ν.val < n :=
          lt_of_le_of_ne (Nat.le_of_lt_succ ν.isLt) fun hv ↦ hlast (Fin.ext hv)
        have hint := knotCell_interior hx.monotone hpos_ν hlt_ν
        have hmem_Ioo : reluCompZeroKnot c b x α ν ∈
            Set.Ioo (x ⟨ν.val - 1, by omega⟩) (x ⟨ν.val, hlt_ν⟩) := hint ▸ hcond.2
        let kL : Fin n := ⟨ν.val - 1, by omega⟩
        let kR : Fin n := ⟨ν.val, hlt_ν⟩
        have hkL_succ : kL.succ = ν := by ext; simp [kL]; omega
        have hkR_cast : kR.castSucc = ν := by ext; simp [kR]
        have hfL : cplSplineEval c b x α (x kL) =
            splineSlope c α ν * (x kL - reluCompZeroKnot c b x α ν) := by
          rw [cplSplineEval_knot_eq_succ c b hx.monotone α kL, hkL_succ]
          simp only [reluCompZeroKnot, ne_eq, hcond.1, not_false_eq_true, ↓reduceIte]
          field_simp [hcond.1]
          ring
        have hfR : cplSplineEval c b x α (x kR) =
            splineSlope c α ν * (x kR - reluCompZeroKnot c b x α ν) := by
          rw [cplSplineEval_knot_eq_castSucc c b hx.monotone α kR, hkR_cast]
          simp only [reluCompZeroKnot, ne_eq, hcond.1, not_false_eq_true, ↓reduceIte]
          field_simp [hcond.1]
          ring
        have hneg_either : cplSplineEval c b x α (x kL) < 0 ∨ cplSplineEval c b x α (x kR) < 0 := by
          rcases lt_or_gt_of_ne hcond.1 with hμ_neg | hμ_pos
          · right
            rw [hfR]
            exact mul_neg_of_neg_of_pos hμ_neg (sub_pos.mpr hmem_Ioo.2)
          · left
            rw [hfL]
            exact mul_neg_of_pos_of_neg hμ_pos (sub_neg.mpr hmem_Ioo.1)
        rcases hneg_either with hL_neg | hR_neg
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨kL, ?_, hkL_succ⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_neg⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          exact Finset.mem_image.mpr ⟨kR, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_neg⟩,
            hkR_cast⟩
  have hU_le1 : U.card ≤ n + 1 := le_trans (Finset.card_le_univ U) (by simp)
  have hU_le2 : U.card ≤ 2 + 2 * Sneg.card := by
    calc
      U.card ≤ Ucov.card := Finset.card_le_card hU_sub
      _ ≤ ({0, Fin.last n} : Finset (Fin (n + 1))).card +
            (Sneg.image Fin.castSucc).card + (Sneg.image Fin.succ).card := by
          exact le_trans (Finset.card_union_le _ _)
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ 2 + Sneg.card + Sneg.card := by
          refine Nat.add_le_add (Nat.add_le_add ?_ Finset.card_image_le) Finset.card_image_le
          exact Finset.card_insert_le _ _
      _ = 2 + 2 * Sneg.card := by omega
  have hpart_card : Sneg.card + Snonneg.card = n := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun k ↦ cplSplineEval c b x α (x k) < 0)
    simpa [Sneg, Snonneg] using this
  calc
    Set.ncard (activeBreakpointSet (fun t ↦ relu (cplSplineEval c b x α t)))
      ≤ Set.ncard (↑(Snonneg.image x ∪ U.image (reluCompZeroKnot c b x α)) : Set ℝ) :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Snonneg.image x ∪ U.image (reluCompZeroKnot c b x α)).card := Set.ncard_coe_finset _
    _ ≤ (Snonneg.image x).card + (U.image (reluCompZeroKnot c b x α)).card :=
        Finset.card_union_le _ _
    _ ≤ Snonneg.card + U.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ n + 1 + (n + 1) / 2 := by omega

end Papers.arxiv_2207_14609
