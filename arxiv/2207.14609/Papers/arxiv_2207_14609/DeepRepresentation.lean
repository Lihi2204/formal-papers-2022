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

public import Papers.arxiv_2207_14609.NetworkEquiv
public import Papers.arxiv_2207_14609.TwoLayerRepresentation

/-!
# Deep ReLU Spline Representation and Layerwise Sign Normalization

This module formalizes the general deep ($L \ge 2$, $m = L - 1 \ge 1$ hidden layers) continuous
piecewise linear (CPL) spline representation and layerwise positive-scaling reductions of Plonka,
Riebe, and Kolomoitsev (`arXiv:2207.14609`, Sections 4.1 and 4.3), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2207_14609.deepSplineStep_eq_corLL`,
  `Papers.arxiv_2207_14609.deepSplineStep_eq_sign_q1`,
  `Papers.arxiv_2207_14609.algo2LayerTransfer`,
  `Papers.arxiv_2207_14609.SourceReLUNetwork.exists_cplSplineEval_algo2`
* `Papers.arxiv_2207_14609.mem_deepSpace_exists_cplSplineEval`,
  `Papers.arxiv_2207_14609.deepSpace_subset_cplSplineSpace`,
  `Papers.arxiv_2207_14609.isPiecewiseAffineOn_and_breakpoints_of_mem_deepSpace`
* `Papers.arxiv_2207_14609.SourceReLUNetwork.IsNormalized`,
  `Papers.arxiv_2207_14609.deepSpace_eq_normalizedDeepSpace`,
  `Papers.arxiv_2207_14609.deepNormRealParamCount_add_sign_eq_raw`
* `Papers.arxiv_2207_14609.threeHiddenNormEval`,
  `Papers.arxiv_2207_14609.threeHiddenSpace_eq_signNormalizedSpace`

## Source correspondence

* `Relu_spline.tex`, lines 950–1103 (`arXiv:2207.14609`): `\label{LL}`, and `\label{algo2}`.
* `Relu_spline.tex`, lines 1332–1363 (`arXiv:2207.14609`): Section 4.3 scaling corollary,
  parameter counts, and `\label{twol3}` in `\label{theored2}`.
-/

public section

namespace Papers.arxiv_2207_14609

open FreeKnotSpline Matrix
open scoped Topology

/-! ### Recursive Spline Transfer and Multi-Output Pruning -/

/-- Recursive single-layer truncated-power expansion for an affine combination of ReLU-composed
subnetwork splines sharing strictly ordered knots $\xi_1 < \dots < \xi_N$, with all active newly
created knots lying strictly inside `knotCell ξ ν`. -/
theorem deepSplineStep_eq_corLL {m N : ℕ} (c_L b_L : ℝ) (A_L : Fin m → ℝ)
    {ξ : Fin N → ℝ} (hξ : StrictMono ξ) (q₁ q₀ : Fin m → ℝ) (α : Matrix (Fin m) (Fin N) ℝ) :
    (∀ t : ℝ,
      c_L * t + b_L + ∑ j : Fin m, A_L j * relu (cplSplineEval (q₁ j) (q₀ j) ξ (α j) t) =
        twoHiddenSplineQ1 c_L A_L q₁ * t + twoHiddenSplineQ0 b_L A_L q₁ q₀ +
          (∑ ℓ : Fin N, twoHiddenSplineAlpha1 ξ α A_L q₁ q₀ ℓ * relu (t - ξ ℓ)) +
          (∑ j : Fin m, ∑ ν : Fin (N + 1),
            twoHiddenSplineAlpha2 ξ α A_L q₁ q₀ j ν *
              relu (t - twoHiddenZeroKnot ξ α q₁ q₀ j ν))) ∧
    (∀ (j : Fin m) (ν : Fin (N + 1)),
      twoHiddenSplineAlpha2 ξ α A_L q₁ q₀ j ν ≠ 0 →
        twoHiddenZeroKnot ξ α q₁ q₀ j ν ∈ knotCell ξ ν) := by
  obtain ⟨hmo2, hcell⟩ := twoHiddenNormEval_eq_mo2 c_L b_L hξ α A_L q₁ q₀
  refine ⟨fun t ↦ ?_, hcell⟩
  have hsub : c_L * t + b_L + ∑ j : Fin m, A_L j * relu (cplSplineEval (q₁ j) (q₀ j) ξ (α j) t) =
      twoHiddenNormEval c_L b_L ξ α A_L q₁ q₀ t := by
    rw [twoHiddenNormEval_eq_sum_subSpline]
    exact congrArg (c_L * t + b_L + ·)
      (Finset.sum_congr rfl fun j _ ↦ by rw [twoHiddenSubSpline_def])
  rw [hsub, hmo2 t]

private lemma posScale_relu_sum {ι : Type*} (s : Finset ι) (a c b t : ℝ) (w g : ι → ℝ) :
    let d : ℝ := if c = 0 then 1 else |c|
    a * relu ((∑ k ∈ s, w k * g k) + c * t + b) =
      (a * d) * relu ((∑ k ∈ s, (w k / d) * g k) + Real.sign c * t + b / d) := by
  intro d
  have hd_pos : 0 < d := by by_cases h0 : c = 0 <;> simp [d, h0, abs_pos]
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hd_sign : d * Real.sign c = c := by
    by_cases h0 : c = 0
    · simp [d, h0]
    · simp only [d, h0, ↓reduceIte, abs_mul_sign_self]
  rw [mul_assoc, ← relu_mul_of_pos hd_pos]
  congr 2
  rw [mul_add, mul_add, Finset.mul_sum]
  have hsum : (∑ k ∈ s, d * (w k / d * g k)) = ∑ k ∈ s, w k * g k :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hd_ne]
  rw [hsum, ← mul_assoc, hd_sign, mul_div_cancel₀ _ hd_ne]

/-- Positive rescaling in the recursive spline decomposition replaces each subnetwork asymptotic
slope $q_1(j)$ by $\mathrm{sign}(q_1(j)) \in \{-1, 0, 1\}$ while preserving the output function. -/
theorem deepSplineStep_eq_sign_q1 {m N : ℕ} (c_L b_L : ℝ) (A_L : Fin m → ℝ)
    (ξ : Fin N → ℝ) (q₁ q₀ : Fin m → ℝ) (α : Matrix (Fin m) (Fin N) ℝ) :
    IsSignVector (fun j ↦ Real.sign (q₁ j)) ∧
    ∀ t : ℝ,
      c_L * t + b_L + ∑ j : Fin m, A_L j * relu (cplSplineEval (q₁ j) (q₀ j) ξ (α j) t) =
        c_L * t + b_L + ∑ j : Fin m,
          (A_L j * (if q₁ j = 0 then 1 else |q₁ j|)) *
            relu (cplSplineEval (Real.sign (q₁ j))
              (q₀ j / (if q₁ j = 0 then 1 else |q₁ j|)) ξ
              (fun k ↦ α j k / (if q₁ j = 0 then 1 else |q₁ j|)) t) := by
  refine ⟨isSignVector_sign q₁, fun t ↦ congrArg (c_L * t + b_L + ·) <|
    Finset.sum_congr rfl fun j _ ↦ ?_⟩
  have h1 : cplSplineEval (q₁ j) (q₀ j) ξ (α j) t =
      (∑ k : Fin N, α j k * relu (t - ξ k)) + q₁ j * t + q₀ j := by
    rw [cplSplineEval_apply]; ring
  have h2 : cplSplineEval (Real.sign (q₁ j)) (q₀ j / (if q₁ j = 0 then 1 else |q₁ j|)) ξ
      (fun k ↦ α j k / (if q₁ j = 0 then 1 else |q₁ j|)) t =
      (∑ k : Fin N, (α j k / (if q₁ j = 0 then 1 else |q₁ j|)) * relu (t - ξ k)) +
        Real.sign (q₁ j) * t + q₀ j / (if q₁ j = 0 then 1 else |q₁ j|) := by
    rw [cplSplineEval_apply]; ring
  rw [h1, h2]
  exact posScale_relu_sum Finset.univ (A_L j) (q₁ j) (q₀ j) t (fun k ↦ α j k)
    (fun k ↦ relu (t - ξ k))

private lemma exists_pruned_multi_cplSplineEval {ι : Type*} (s : Finset ι) {k : ℕ}
    (q₁ q₀ : Fin k → ℝ) (z : ι → ℝ) (w : Fin k → ι → ℝ) :
    ∃ (N' : ℕ) (_ : N' ≤ s.card) (ξ' : Fin N' → ℝ) (α' : Matrix (Fin k) (Fin N') ℝ),
      StrictMono ξ' ∧
      (∀ u : Fin N', ∃ r : Fin k, α' r u ≠ 0) ∧
      ∀ (r : Fin k) (t : ℝ),
        q₁ r * t + q₀ r + ∑ i ∈ s, w r i * relu (t - z i) =
          cplSplineEval (q₁ r) (q₀ r) ξ' (α' r) t := by
  classical
  let cand : Finset ℝ := s.image z
  let colW : Fin k → ℝ → ℝ := fun r y ↦ ∑ i ∈ s.filter (fun i ↦ z i = y), w r i
  let active : Finset ℝ := cand.filter (fun y ↦ ∃ r : Fin k, colW r y ≠ 0)
  let N' : ℕ := active.card
  let ξ' : Fin N' → ℝ := active.orderEmbOfFin rfl
  let α' : Matrix (Fin k) (Fin N') ℝ := Matrix.of fun r u ↦ colW r (ξ' u)
  refine ⟨N', le_trans (Finset.card_filter_le _ _) Finset.card_image_le, ξ', α',
    (active.orderEmbOfFin rfl).strictMono, fun u ↦ ?_, fun r t ↦ ?_⟩
  · simpa [α', active] using (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem active rfl u)).2
  · rw [cplSplineEval_apply]
    congr 1
    have hbij : (∑ u : Fin N', α' r u * relu (t - ξ' u)) =
        ∑ y ∈ active, colW r y * relu (t - y) := by
      refine Finset.sum_bij (fun (u : Fin N') _ ↦ ξ' u)
        (fun u _ ↦ Finset.orderEmbOfFin_mem active rfl u)
        (fun _ _ _ _ h ↦ (active.orderEmbOfFin rfl).injective h) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
      have hy' : y ∈ Set.range ξ' := by rw [Finset.range_orderEmbOfFin active rfl]; exact hy
      rcases hy' with ⟨u, rfl⟩
      exact ⟨u, Finset.mem_univ u, rfl⟩
    have hprune : (∑ y ∈ active, colW r y * relu (t - y)) =
        ∑ y ∈ cand, colW r y * relu (t - y) := by
      symm; dsimp only [active]
      rw [← Finset.sum_filter_add_sum_filter_not cand (fun y ↦ ∃ r' : Fin k, colW r' y ≠ 0)]
      have hzero : ∑ y ∈ cand.filter (fun y ↦ ¬ ∃ r' : Fin k, colW r' y ≠ 0),
          colW r y * relu (t - y) = 0 := by
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        have hnot := (Finset.mem_filter.mp hy).2
        push Not at hnot
        rw [hnot r, zero_mul]
      rw [hzero, add_zero]
    rw [hbij, hprune]
    calc
      (∑ i ∈ s, w r i * relu (t - z i))
        = ∑ y ∈ cand, ∑ i ∈ s.filter (fun i ↦ z i = y), w r i * relu (t - z i) := by
          rw [← Finset.sum_biUnion]
          · congr 1; ext i
            simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, cand]
            exact ⟨fun hi ↦ ⟨z i, ⟨i, hi, rfl⟩, hi, rfl⟩, fun ⟨_, _, hi, _⟩ ↦ hi⟩
          · intro y₁ _ y₂ _ hne
            change Disjoint _ _; rw [Finset.disjoint_left]
            exact fun _ h1 h2 ↦ hne ((Finset.mem_filter.mp h1).2.symm.trans
              (Finset.mem_filter.mp h2).2)
      _ = ∑ y ∈ cand, colW r y * relu (t - y) :=
          Finset.sum_congr rfl fun y _ ↦ by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]

/-- Multi-output single-layer spline transfer with zero-column pruning: transfers $m$ shared-knot
input splines in $\Sigma_N$ through a layer of width $k$ into $k$ shared-knot output splines in
$\Sigma_{N'}$ with $N' \le (N + 1)(m + 1) - 1$ and no identically zero knot columns. -/
theorem algo2LayerTransfer {k m N : ℕ} {ξ : Fin N → ℝ} (hξ : StrictMono ξ)
    (q₁ q₀ : Fin m → ℝ) (α : Matrix (Fin m) (Fin N) ℝ)
    (A : Matrix (Fin k) (Fin m) ℝ) (c b : Fin k → ℝ) :
    ∃ (N' : ℕ) (_ : N' ≤ (N + 1) * (m + 1) - 1) (ξ' : Fin N' → ℝ)
      (q₁' q₀' : Fin k → ℝ) (α' : Matrix (Fin k) (Fin N') ℝ),
      StrictMono ξ' ∧
      (∀ u : Fin N', ∃ r : Fin k, α' r u ≠ 0) ∧
      ∀ (r : Fin k) (t : ℝ),
        c r * t + b r + ∑ j : Fin m, A r j * relu (cplSplineEval (q₁ j) (q₀ j) ξ (α j) t) =
          cplSplineEval (q₁' r) (q₀' r) ξ' (α' r) t := by
  let ι := Fin N ⊕ (Fin m × Fin (N + 1))
  let q₁' : Fin k → ℝ := fun r ↦ twoHiddenSplineQ1 (c r) (A r) q₁
  let q₀' : Fin k → ℝ := fun r ↦ twoHiddenSplineQ0 (b r) (A r) q₁ q₀
  let z : ι → ℝ := Sum.elim ξ fun p ↦ twoHiddenZeroKnot ξ α q₁ q₀ p.1 p.2
  let w : Fin k → ι → ℝ := fun r ↦
    Sum.elim (twoHiddenSplineAlpha1 ξ α (A r) q₁ q₀)
      (fun p ↦ twoHiddenSplineAlpha2 ξ α (A r) q₁ q₀ p.1 p.2)
  obtain ⟨N', hN', ξ', α', hξ', hprune, heval⟩ :=
    exists_pruned_multi_cplSplineEval (Finset.univ : Finset ι) q₁' q₀' z w
  have hcard : (Finset.univ : Finset ι).card = (N + 1) * (m + 1) - 1 := by
    simp only [ι, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hmul : (N + 1) * (m + 1) = N + m * (N + 1) + 1 := by ring
    omega
  refine ⟨N', hcard ▸ hN', ξ', q₁', q₀', α', hξ', hprune, fun r t ↦ ?_⟩
  rw [(deepSplineStep_eq_corLL (c r) (b r) (A r) hξ q₁ q₀ α).1 t, ← heval r t,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [q₁', q₀', z, w, Sum.elim_inl, Sum.elim_inr, add_assoc]

/-- Full-network transfer to an active-only truncated-power CPL spline: for any depth $m + 1 \ge 2$
(`1 ≤ m`) and `net : SourceReLUNetwork n`, `net.eval` admits a representation with $N_L \le
\mathrm{maxSplineKnots}\ n$ strictly ordered knots and all nonzero weights. -/
theorem SourceReLUNetwork.exists_cplSplineEval_algo2 {m : ℕ} (hm : 1 ≤ m) {n : Fin m → ℕ}
    (net : SourceReLUNetwork n) :
    ∃ (N_L : ℕ) (_ : N_L ≤ maxSplineKnots n) (q₁ q₀ : ℝ) (ξ α : Fin N_L → ℝ),
      StrictMono ξ ∧
      (∀ k : Fin N_L, α k ≠ 0) ∧
      net.eval = cplSplineEval q₁ q₀ ξ α := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hlayer : ∀ i : Fin (d + 2),
      ∃ (N : ℕ)
        (_ : N ≤ (∏ s ∈ Finset.univ.filter (fun s : Fin (d + 1) ↦ s.val < i.val), (n s + 1)) - 1)
        (ξ : Fin N → ℝ) (q₁ q₀ : Fin (netWidth n i.succ) → ℝ)
        (α : Matrix (Fin (netWidth n i.succ)) (Fin N) ℝ),
        StrictMono ξ ∧
        (∀ u : Fin N, ∃ r : Fin (netWidth n i.succ), α r u ≠ 0) ∧
        ∀ (r : Fin (netWidth n i.succ)) (t : ℝ),
          net.preActivation t i.succ r = cplSplineEval (q₁ r) (q₀ r) ξ (fun u ↦ α r u) t := by
    intro i
    refine Fin.induction ?_ ?_ i
    · refine ⟨0, by simp, Fin.elim0,
        fun r ↦ net.weight 0 r ((0 : Fin 1).cast (netWidth_zero n).symm),
        net.bias 0, Matrix.of fun _ u ↦ Fin.elim0 u,
        fun a ↦ Fin.elim0 a, fun u ↦ Fin.elim0 u, fun r t ↦ ?_⟩
      rw [net.preActivation_first_apply, cplSplineEval_apply]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    · intro j ⟨N, hN, ξ, q₁, q₀, α, hξ, _, hprev⟩
      have hw : netWidth n j.castSucc.succ = n j := netWidth_hidden n j
      let q₁_in : Fin (n j) → ℝ := fun k ↦ q₁ (k.cast hw.symm)
      let q₀_in : Fin (n j) → ℝ := fun k ↦ q₀ (k.cast hw.symm)
      let α_in : Matrix (Fin (n j)) (Fin N) ℝ := Matrix.of fun k u ↦ α (k.cast hw.symm) u
      let A_j : Matrix (Fin (netWidth n j.succ.succ)) (Fin (n j)) ℝ :=
        Matrix.of fun r k ↦ net.weight j.succ r (k.cast hw.symm)
      obtain ⟨N', hN', ξ', q₁', q₀', α', hξ', hprune', hstep⟩ :=
        algo2LayerTransfer hξ q₁_in q₀_in α_in A_j (net.source j) (net.bias j.succ)
      have hbound : N' ≤
          (∏ s ∈ Finset.univ.filter (fun s : Fin (d + 1) ↦ s.val < j.succ.val), (n s + 1)) - 1 :=
        by
        let S₀ := Finset.univ.filter (fun s : Fin (d + 1) ↦ s.val < j.castSucc.val)
        change N ≤ (∏ s ∈ S₀, (n s + 1)) - 1 at hN
        have hpos : 1 ≤ ∏ s ∈ S₀, (n s + 1) := Finset.one_le_prod fun _ _ ↦ Nat.succ_pos _
        have hfilt : Finset.univ.filter (fun s : Fin (d + 1) ↦ s.val < j.succ.val) =
            insert j S₀ := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.val_succ, Fin.val_castSucc, Fin.ext_iff, S₀]; omega
        rw [hfilt, Finset.prod_insert (by simp [S₀]), mul_comm (n j + 1)]
        have hmul : (N + 1) * (n j + 1) ≤ (∏ s ∈ S₀, (n s + 1)) * (n j + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      refine ⟨N', hbound, ξ', q₁', q₀', α', hξ', hprune', fun r t ↦ ?_⟩
      rw [net.preActivation_succ_succ_apply t j r]
      have hsum : (∑ k : Fin (n j),
          net.weight j.succ r (k.cast hw.symm) *
            relu (net.preActivation t j.castSucc.succ (k.cast hw.symm))) =
          ∑ k : Fin (n j),
            A_j r k * relu (cplSplineEval (q₁_in k) (q₀_in k) ξ (α_in k) t) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hprev (k.cast hw.symm) t]; rfl
      have hlin : (∑ k : Fin (n j),
          A_j r k * relu (cplSplineEval (q₁_in k) (q₀_in k) ξ (α_in k) t)) +
          net.source j r * t + net.bias j.succ r =
          net.source j r * t + net.bias j.succ r +
            ∑ k : Fin (n j),
              A_j r k * relu (cplSplineEval (q₁_in k) (q₀_in k) ξ (α_in k) t) := by ring
      rw [hsum, hlin, hstep r t]
  obtain ⟨N_L, hNL, ξ, q₁_v, q₀_v, α_m, hξ, hprune, heval⟩ := hlayer (Fin.last (d + 1))
  have hfilt_all : Finset.univ.filter (fun s : Fin (d + 1) ↦ s.val < (Fin.last (d + 1)).val) =
      Finset.univ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, iff_true]
    exact s.isLt
  rw [hfilt_all] at hNL
  let z_out : Fin (netWidth n (Fin.last (d + 2))) := (0 : Fin 1).cast (netWidth_last n).symm
  have hlast_eq : (Fin.last (d + 1)).succ = Fin.last (d + 2) := Fin.succ_last (d + 1)
  let z_top : Fin (netWidth n (Fin.last (d + 1)).succ) :=
    z_out.cast (congrArg (netWidth n) hlast_eq.symm)
  refine ⟨N_L, hNL, q₁_v z_top, q₀_v z_top, ξ, fun u ↦ α_m z_top u, hξ, fun u ↦ ?_, ?_⟩
  · rcases hprune u with ⟨r, hr⟩
    have hreq : r = z_top := by
      ext
      have hr_lt : r.val < 1 := lt_of_lt_of_eq r.isLt (by rw [hlast_eq, netWidth_last])
      have hz_eq : z_top.val = 0 := by simp [z_top, z_out]
      omega
    rw [← hreq]; exact hr
  · ext t
    rw [SourceReLUNetwork.eval_def, ← heval z_top t]
    cases hlast_eq; rfl

/-! ### Deep Spline Representation and Asymptotic Limits -/

/-- Every function $f \in \mathcal{Y}_{n_1,\ldots,n_m}$ ($m \ge 1$) admits a truncated-power CPL
spline representation with at most $\mathrm{maxSplineKnots}\ n$ strictly ordered knots whose
affine coefficients satisfy $q_1 = \lim_{t \to -\infty} f'(t)$ and
$q_0 = \lim_{t \to -\infty} (f(t) - q_1 t)$. -/
theorem mem_deepSpace_exists_cplSplineEval {m : ℕ} (hm : 1 ≤ m) {n : Fin m → ℕ}
    {f : ℝ → ℝ} (hf : f ∈ deepSpace n) :
    ∃ (N_L : ℕ) (_ : N_L ≤ maxSplineKnots n) (q₁ q₀ : ℝ) (ξ α : Fin N_L → ℝ),
      StrictMono ξ ∧
      f = cplSplineEval q₁ q₀ ξ α ∧
      Filter.Tendsto (deriv f) Filter.atBot (𝓝 q₁) ∧
      Filter.Tendsto (fun t ↦ f t - q₁ * t) Filter.atBot (𝓝 q₀) := by
  rcases mem_deepSpace_iff.mp hf with ⟨net, rfl⟩
  obtain ⟨N_L, hNL, q₁, q₀, ξ, α, hξ, _, heq⟩ := net.exists_cplSplineEval_algo2 hm
  refine ⟨N_L, hNL, q₁, q₀, ξ, α, hξ, heq, ?_, ?_⟩
  · rw [heq]; exact tendsto_deriv_cplSplineEval_atBot q₁ q₀ ξ α
  · simp_rw [heq]; exact tendsto_sub_mul_cplSplineEval_atBot q₁ q₀ ξ α

/-- Inclusion $\mathcal{Y}_{n_1,\ldots,n_m} \subseteq \Sigma_{N_{L,\max}}$ of `deepSpace n` into
the CPL spline space with at most `maxSplineKnots n` breakpoints. -/
theorem deepSpace_subset_cplSplineSpace {m : ℕ} (hm : 1 ≤ m) (n : Fin m → ℕ) :
    deepSpace n ⊆ cplSplineSpace (maxSplineKnots n) := by
  intro f hf
  obtain ⟨N_L, hNL, q₁, q₀, ξ, α, hξ, rfl, _, _⟩ := mem_deepSpace_exists_cplSplineEval hm hf
  exact cplSplineSpace_mono hNL (mem_cplSplineSpace_iff.mpr ⟨q₁, q₀, ξ, α, hξ, rfl⟩)

/-- Every function in `deepSpace n` ($m \ge 1$) is globally continuous piecewise affine on
$\mathbb{R}$ (`TauCeti.IsPiecewiseAffineOn`) with at most `maxSplineKnots n` active breakpoints. -/
theorem isPiecewiseAffineOn_and_breakpoints_of_mem_deepSpace {m : ℕ} (hm : 1 ≤ m)
    {n : Fin m → ℕ} {f : ℝ → ℝ} (hf : f ∈ deepSpace n) :
    TauCeti.IsPiecewiseAffineOn f Set.univ ∧
      Set.ncard (activeBreakpointSet f) ≤ maxSplineKnots n := by
  have hmem := deepSpace_subset_cplSplineSpace hm n hf
  have hcard := (natCard_activeBreakpointSet_le_of_mem_cplSplineSpace hmem).2
  rcases mem_cplSplineSpace_iff.mp hmem with ⟨q₁, q₀, ξ, α, _, rfl⟩
  exact ⟨isPiecewiseAffineOn_cplSplineEval q₁ q₀ ξ α, hcard⟩

/-! ### Layerwise Sign-Channel Normalization and Parameter Redundancy Counts -/

/-- Normalization predicate on a `SourceReLUNetwork n` expressing that $\mathbf{A}^{(1)} =
\mathbf{1}$ and every hidden source channel $\mathbf{c}^{(\ell)}$ ($\ell = 2, \ldots, m$) is a sign
vector in $\{-1, 0, 1\}^{n_\ell}$. -/
def SourceReLUNetwork.IsNormalized {m : ℕ} {n : Fin m → ℕ} (net : SourceReLUNetwork n) : Prop :=
  (∀ r c, net.weight 0 r c = 1) ∧
    (∀ j : Fin m, j.val + 1 < m → IsSignVector (net.source j))

theorem SourceReLUNetwork.isNormalized_def {m : ℕ} {n : Fin m → ℕ} (net : SourceReLUNetwork n) :
    net.IsNormalized =
      ((∀ r c, net.weight 0 r c = 1) ∧
        (∀ j : Fin m, j.val + 1 < m → IsSignVector (net.source j))) := by rfl

@[simp]
theorem SourceReLUNetwork.isNormalized_iff {m : ℕ} {n : Fin m → ℕ} {net : SourceReLUNetwork n} :
    net.IsNormalized ↔
      (∀ r c, net.weight 0 r c = 1) ∧
        (∀ j : Fin m, j.val + 1 < m → IsSignVector (net.source j)) := by rfl

/-- First-layer pre-activation $\mathbf{F}_1(t) = t \mathbf{1} + \mathbf{b}^{(1)}$ of a normalized
source-channel ReLU network. -/
theorem SourceReLUNetwork.IsNormalized.preActivation_first_apply {m : ℕ} {n : Fin m → ℕ}
    {net : SourceReLUNetwork n} (hnorm : net.IsNormalized) (t : ℝ)
    (r : Fin (netWidth n (0 : Fin (m + 1)).succ)) :
    net.preActivation t (0 : Fin (m + 1)).succ r = t + net.bias 0 r := by
  rw [net.preActivation_first_apply, hnorm.1, one_mul]

private lemma exists_firstLayerNormalized {m : ℕ} (hm : 1 ≤ m) {n : Fin m → ℕ}
    (net : SourceReLUNetwork n) :
    ∃ net' : SourceReLUNetwork n, (∀ r c, net'.weight 0 r c = 1) ∧ net'.eval = net.eval := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  let z₀ : Fin (netWidth n (0 : Fin (d + 2)).castSucc) :=
    (0 : Fin 1).cast (netWidth_zero n).symm
  let A₁ : Fin (netWidth n (0 : Fin (d + 2)).succ) → ℝ := fun k ↦ net.weight 0 k z₀
  let b₁ : Fin (netWidth n (0 : Fin (d + 2)).succ) → ℝ := net.bias 0
  let j₀ : Fin (d + 1) := 0
  let net' : SourceReLUNetwork n :=
    { weight := Fin.cases (Matrix.of fun _ _ ↦ 1)
        (Fin.cases (Matrix.of fun r c ↦ net.weight j₀.succ r c * |A₁ c|)
          (fun k ↦ net.weight k.succ.succ))
      bias := Fin.cases (fun k ↦ if A₁ k = 0 then 0 else b₁ k / A₁ k)
        (Fin.cases (fun r ↦ shallowTransferQ0 (net.bias j₀.succ r) A₁
          (fun c ↦ net.weight j₀.succ r c) b₁) (fun k ↦ net.bias k.succ.succ))
      source := Fin.cases
        (fun r ↦ shallowTransferQ1 (net.source j₀ r) A₁ (fun c ↦ net.weight j₀.succ r c))
        (fun k ↦ net.source k.succ) }
  have hw0 : ∀ r c, net'.weight 0 r c = 1 := fun _ _ ↦ rfl
  refine ⟨net', hw0, ?_⟩
  have hlayer2 : ∀ t : ℝ, net'.preActivation t j₀.succ.succ = net.preActivation t j₀.succ.succ := by
    intro t; ext r
    rw [net'.preActivation_succ_succ, net.preActivation_succ_succ]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    have hb1 : net'.bias j₀.succ r =
        shallowTransferQ0 (net.bias j₀.succ r) A₁ (fun c ↦ net.weight j₀.succ r c) b₁ := rfl
    have hs0 : net'.source j₀ r =
        shallowTransferQ1 (net.source j₀ r) A₁ (fun c ↦ net.weight j₀.succ r c) := rfl
    have hlhs : (∑ c : Fin (netWidth n (0 : Fin (d + 2)).succ),
        (net.weight j₀.succ r c * |A₁ c|) *
          reluVec (net'.preActivation t (0 : Fin (d + 2)).succ) c) =
        ∑ c ∈ Finset.univ.filter (fun c ↦ A₁ c ≠ 0),
          (net.weight j₀.succ r c * |A₁ c|) * relu (t - (-b₁ c / A₁ c)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c ↦ A₁ c ≠ 0)]
      have hz : ∑ c ∈ Finset.univ.filter (fun c ↦ ¬ A₁ c ≠ 0),
          (net.weight j₀.succ r c * |A₁ c|) *
            reluVec (net'.preActivation t (0 : Fin (d + 2)).succ) c = 0 :=
        Finset.sum_eq_zero fun c hc ↦ by
          rw [not_not.mp (Finset.mem_filter.mp hc).2, abs_zero, mul_zero, zero_mul]
      rw [hz, add_zero]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hc_ne : A₁ c ≠ 0 := (Finset.mem_filter.mp hc).2
      rw [reluVec_apply]
      congr 2
      rw [net'.preActivation_first_apply, hw0, one_mul]
      change t + (if A₁ c = 0 then 0 else b₁ c / A₁ c) = _
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc_ne]; ring
    have hrhs : (∑ c : Fin (netWidth n (0 : Fin (d + 2)).succ),
        net.weight j₀.succ r c * reluVec (net.preActivation t (0 : Fin (d + 2)).succ) c) +
        t * net.source j₀ r + net.bias j₀.succ r =
        shallowEval (net.source j₀ r) (net.bias j₀.succ r) A₁
          (fun c : Fin (netWidth n (0 : Fin (d + 2)).succ) ↦ net.weight j₀.succ r c) b₁ t := by
      rw [shallowEval_apply]
      have hsum : (∑ c : Fin (netWidth n (0 : Fin (d + 2)).succ),
          net.weight j₀.succ r c * reluVec (net.preActivation t (0 : Fin (d + 2)).succ) c) =
          ∑ c : Fin (netWidth n (0 : Fin (d + 2)).succ),
            net.weight j₀.succ r c * relu (A₁ c * t + b₁ c) :=
        Finset.sum_congr rfl fun c _ ↦ by rw [reluVec_apply, net.preActivation_first_apply]
      rw [hsum]; ring
    have hstar := shallowEval_eq_star (net.source j₀ r) (net.bias j₀.succ r) A₁
      (fun c : Fin (netWidth n (0 : Fin (d + 2)).succ) ↦ net.weight j₀.succ r c) b₁ t
    change (∑ c : Fin (netWidth n (0 : Fin (d + 2)).succ),
        (net.weight j₀.succ r c * |A₁ c|) *
          reluVec (net'.preActivation t (0 : Fin (d + 2)).succ) c) +
        t * net'.source j₀ r + net'.bias j₀.succ r =
      (∑ c : Fin (netWidth n (0 : Fin (d + 2)).succ),
        net.weight j₀.succ r c * reluVec (net.preActivation t (0 : Fin (d + 2)).succ) c) +
        t * net.source j₀ r + net.bias j₀.succ r
    rw [hb1, hs0]
    linarith [hlhs, hrhs, hstar]
  have hge2 : ∀ (t : ℝ) (ℓ : Fin (d + 3)), 2 ≤ ℓ.val →
      net'.preActivation t ℓ = net.preActivation t ℓ := by
    intro t ℓ
    refine Fin.induction (fun h ↦ by simp at h) (fun idx ih hge ↦ ?_) ℓ
    cases idx using Fin.cases with
    | zero => simp at hge
    | succ q =>
      cases q using Fin.cases with
      | zero => exact hlayer2 t
      | succ k =>
        have hgt2 : 2 ≤ k.succ.succ.castSucc.val := by simp [Fin.val_castSucc, Fin.val_succ]
        rw [net'.preActivation_succ_succ, net.preActivation_succ_succ, ih hgt2]; rfl
  ext t
  rw [SourceReLUNetwork.eval_def, SourceReLUNetwork.eval_def,
    hge2 t (Fin.last (d + 2)) (by simp)]

private lemma scaleHiddenLayer {m : ℕ} {n : Fin m → ℕ} (net : SourceReLUNetwork n)
    (j : Fin m) (hjm : j.val + 1 < m)
    {d : Fin (netWidth n j.succ.succ) → ℝ} (hd : ∀ r, 0 < d r) :
    ∃ net' : SourceReLUNetwork n,
      net'.weight 0 = net.weight 0 ∧
      net'.source j = (fun r ↦ net.source j r / d r) ∧
      (∀ j' : Fin m, j' ≠ j → net'.source j' = net.source j') ∧
      net'.eval = net.eval := by
  classical
  let j_next : Fin m := ⟨j.val + 1, hjm⟩
  have hmid : j_next.succ.castSucc = j.succ.succ := rfl
  have hne_jj : j_next ≠ j := fun h ↦ by have := congrArg Fin.val h; simp [j_next] at this
  have hne_succ : j_next.succ ≠ j.succ := fun h ↦ hne_jj (Fin.succ_inj.mp h)
  let net' : SourceReLUNetwork n :=
    { weight := fun i ↦
        if hij : i = j.succ then Matrix.of fun r c ↦
          net.weight i r c / d (r.cast (congrArg (fun u ↦ netWidth n u.succ) hij))
        else if hin : i = j_next.succ then Matrix.of fun r c ↦
          net.weight i r c * d (c.cast (congrArg (fun u ↦ netWidth n u.castSucc) hin))
        else net.weight i
      bias := fun i ↦
        if hij : i = j.succ then fun r ↦
          net.bias i r / d (r.cast (congrArg (fun u ↦ netWidth n u.succ) hij))
        else net.bias i
      source := fun q ↦
        if hqj : q = j then fun r ↦
          net.source q r / d (r.cast (congrArg (fun u ↦ netWidth n u.succ.succ) hqj))
        else net.source q }
  have hw0 : net'.weight 0 = net.weight 0 := by
    have h0j : (0 : Fin (m + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    have h0jn : (0 : Fin (m + 1)) ≠ j_next.succ := (Fin.succ_ne_zero j_next).symm
    simp only [net', h0j, h0jn, ↓reduceDIte]
  have hs_eq : net'.source j = fun r ↦ net.source j r / d r := by ext r; simp [net']
  have hs_ne : ∀ j' : Fin m, j' ≠ j → net'.source j' = net.source j' := fun j' hj' ↦ by
    simp only [net', hj', ↓reduceDIte]
  refine ⟨net', hw0, hs_eq, hs_ne, ?_⟩
  have hinv : ∀ (t : ℝ) (ℓ : Fin (m + 2)),
      if hℓ : ℓ = j.succ.succ then
        ∀ r : Fin (netWidth n ℓ),
          net'.preActivation t ℓ r =
            net.preActivation t ℓ r / d (r.cast (congrArg (netWidth n) hℓ))
      else
        net'.preActivation t ℓ = net.preActivation t ℓ := by
    intro t ℓ
    refine Fin.induction (by simp [(Fin.succ_ne_zero _).symm]) (fun idx ih ↦ ?_) ℓ
    by_cases hi0 : idx = 0
    · subst hi0
      have h1 : (0 : Fin (m + 1)).succ ≠ j.succ.succ := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      have h0j : (0 : Fin (m + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simp only [h1, ↓reduceDIte]
      rw [net'.preActivation_first, net.preActivation_first, hw0]
      have hb0 : net'.bias 0 = net.bias 0 := by simp only [net', h0j, ↓reduceDIte]
      rw [hb0]
    · obtain ⟨q, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
      by_cases hqj : q = j
      · subst hqj
        simp only [↓reduceDIte, Fin.cast_eq_self]
        have hprev_ne : q.succ.castSucc ≠ q.succ.succ := fun h ↦ by
          have := congrArg Fin.val h; simp at this
        simp only [hprev_ne, ↓reduceDIte] at ih
        intro r
        have hd_ne : d r ≠ 0 := ne_of_gt (hd r)
        rw [net'.preActivation_succ_succ_apply, net.preActivation_succ_succ_apply,
          eq_div_iff hd_ne, add_mul, add_mul, Finset.sum_mul]
        have hb_in : net'.bias q.succ r * d r = net.bias q.succ r := by
          have hb : net'.bias q.succ r = net.bias q.succ r / d r := by dsimp only [net']; simp
          rw [hb, div_mul_cancel₀ _ hd_ne]
        have hs_in : net'.source q r * t * d r = net.source q r * t := by
          rw [hs_eq]; dsimp only; rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hd_ne]
        have hsum : (∑ k : Fin (n q),
            net'.weight q.succ r (k.cast (netWidth_hidden n q).symm) *
              relu (net'.preActivation t q.castSucc.succ (k.cast (netWidth_hidden n q).symm)) *
              d r) =
            ∑ k : Fin (n q),
              net.weight q.succ r (k.cast (netWidth_hidden n q).symm) *
                relu (net.preActivation t q.castSucc.succ (k.cast (netWidth_hidden n q).symm)) :=
          Finset.sum_congr rfl fun k _ ↦ by
            have hw_k : net'.weight q.succ r (k.cast (netWidth_hidden n q).symm) =
                net.weight q.succ r (k.cast (netWidth_hidden n q).symm) / d r := by
              dsimp only [net']; simp
            have hpre : net'.preActivation t q.castSucc.succ =
                net.preActivation t q.castSucc.succ := ih
            rw [hw_k, hpre, div_mul_eq_mul_div, div_mul_cancel₀ _ hd_ne]
        rw [hsum, hs_in, hb_in]
      · by_cases hqn : q = j_next
        · subst hqn
          have hsucc_ne : j_next.succ.succ ≠ j.succ.succ :=
            fun h ↦ hne_succ (Fin.succ_inj.mp h)
          simp only [hsucc_ne, ↓reduceDIte]
          simp only [hmid, ↓reduceDIte, Fin.cast_eq_self] at ih
          rw [net'.preActivation_succ_succ, net.preActivation_succ_succ]
          have hb_out : net'.bias j_next.succ = net.bias j_next.succ := by
            simp only [net', hne_succ, ↓reduceDIte]
          rw [hs_ne j_next hne_jj, hb_out]
          congr 2; ext r
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hw_out : net'.weight j_next.succ r c = net.weight j_next.succ r c * d c := by
            dsimp only [net']; simp [hne_succ]
          rw [hw_out, reluVec_apply, reluVec_apply, mul_assoc, ← relu_mul_of_pos (hd c)]
          congr 2
          rw [ih c, mul_div_cancel₀ _ (ne_of_gt (hd c))]
        · have hsucc_ne : q.succ.succ ≠ j.succ.succ :=
            fun h ↦ hqj (Fin.succ_inj.mp (Fin.succ_inj.mp h))
          have hprev_ne : q.succ.castSucc ≠ j.succ.succ := fun h ↦ hqn <| by
            ext; have := congrArg Fin.val h
            simp only [Fin.val_castSucc, Fin.val_succ, j_next] at this ⊢; omega
          simp only [hsucc_ne, ↓reduceDIte]
          simp only [hprev_ne, ↓reduceDIte] at ih
          rw [net'.preActivation_succ_succ, net.preActivation_succ_succ, ih]
          have hq_j : q.succ ≠ j.succ := fun h ↦ hqj (Fin.succ_inj.mp h)
          have hq_jn : q.succ ≠ j_next.succ := fun h ↦ hqn (Fin.succ_inj.mp h)
          have hw : net'.weight q.succ = net.weight q.succ := by
            simp only [net', hq_j, hq_jn, ↓reduceDIte]
          have hb : net'.bias q.succ = net.bias q.succ := by
            simp only [net', hq_j, ↓reduceDIte]
          rw [hw, hb, hs_ne q hqj]
  ext t
  have hlast := hinv t (Fin.last (m + 1))
  have hlast_ne : Fin.last (m + 1) ≠ j.succ.succ := fun h ↦ by
    have := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_succ] at this; omega
  simp only [hlast_ne, ↓reduceDIte] at hlast
  rw [SourceReLUNetwork.eval_def, SourceReLUNetwork.eval_def, hlast]

/-- Positive diagonal scaling across all hidden layers reduces `deepSpace n` ($m \ge 1$) without
loss of expressivity to normalized networks `net.IsNormalized` having $\mathbf{A}^{(1)} =
\mathbf{1}$ and sign-normalized hidden source channels $\mathbf{c}^{(\ell)} \in \{-1, 0,
1\}^{n_\ell}$ ($\ell = 2, \ldots, m$). -/
theorem deepSpace_eq_normalizedDeepSpace {m : ℕ} (hm : 1 ≤ m) (n : Fin m → ℕ) :
    deepSpace n = {f | ∃ net : SourceReLUNetwork n, net.IsNormalized ∧ net.eval = f} := by
  ext f
  simp only [mem_deepSpace_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨net₀, rfl⟩
    obtain ⟨net₁, hw0_₁, heval₁⟩ := exists_firstLayerNormalized hm net₀
    have hiter : ∀ k : ℕ, ∃ net' : SourceReLUNetwork n,
        (∀ r c, net'.weight 0 r c = 1) ∧
        (∀ j : Fin m, j.val < k → j.val + 1 < m → IsSignVector (net'.source j)) ∧
        net'.eval = net₀.eval := by
      intro k
      induction k with
      | zero => exact ⟨net₁, hw0_₁, fun _ hj _ ↦ absurd hj (Nat.not_lt_zero _), heval₁⟩
      | succ k ih =>
        obtain ⟨cur, hw0_cur, hsign_cur, heval_cur⟩ := ih
        by_cases hk : k + 1 < m
        · let j : Fin m := ⟨k, by omega⟩
          let d : Fin (netWidth n j.succ.succ) → ℝ :=
            fun r ↦ if cur.source j r = 0 then 1 else |cur.source j r|
          have hd : ∀ r, 0 < d r := fun r ↦ by
            by_cases h0 : cur.source j r = 0 <;> simp [d, h0, abs_pos]
          obtain ⟨nxt, hw0_nxt, hs_eq, hs_ne, heval_nxt⟩ := scaleHiddenLayer cur j hk hd
          refine ⟨nxt, fun r c ↦ by rw [hw0_nxt, hw0_cur], ?_, heval_nxt.trans heval_cur⟩
          intro j' hj'_lt hj'_m
          by_cases hjj : j' = j
          · subst hjj; rw [hs_eq]
            have hsign_eq : (fun r ↦ cur.source j r / d r) =
                fun r ↦ Real.sign (cur.source j r) := by
              ext r
              by_cases h0 : cur.source j r = 0
              · simp [d, h0]
              · have habs : 0 < |cur.source j r| := abs_pos.mpr h0
                have hmul := abs_mul_sign_self (cur.source j r)
                simp only [d, h0, ↓reduceIte]
                exact (div_eq_iff (ne_of_gt habs)).mpr (by linarith)
            rw [hsign_eq]; exact isSignVector_sign _
          · have hne_val : j'.val ≠ k := fun hv ↦ hjj (Fin.ext hv)
            rw [hs_ne j' hjj]
            exact hsign_cur j' (by omega) hj'_m
        · exact ⟨cur, hw0_cur, fun j' _ hj'_m ↦ hsign_cur j' (by omega) hj'_m, heval_cur⟩
    obtain ⟨net_final, hw0_f, hsign_f, heval_f⟩ := hiter m
    exact ⟨net_final, ⟨hw0_f, fun j hjm ↦ hsign_f j j.isLt hjm⟩, heval_f⟩
  · rintro ⟨net, _, rfl⟩
    exact ⟨net, rfl⟩

/-- Total number of real parameters $2 n_1 + \sum_{\ell=2}^{m+1} (n_{\ell-1} + 2) n_\ell$ in an
unnormalized $(m+1)$-layer source-channel ReLU network (`SourceReLUNetwork n`). -/
def deepRawParamCount {m : ℕ} (n : Fin m → ℕ) : ℕ :=
  2 * netWidth n (0 : Fin (m + 1)).succ +
    ∑ j : Fin m, (netWidth n j.castSucc.succ + 2) * netWidth n j.succ.succ

theorem deepRawParamCount_def {m : ℕ} (n : Fin m → ℕ) :
    deepRawParamCount n =
      2 * netWidth n (0 : Fin (m + 1)).succ +
        ∑ j : Fin m, (netWidth n j.castSucc.succ + 2) * netWidth n j.succ.succ := by rfl

/-- Number of free real parameters $n_1 + \sum_{\ell=2}^{m+1} (n_{\ell-1} + 1) n_\ell + 1$ in a
sign-normalized $(m+1)$-layer source-channel ReLU network (`SourceReLUNetwork.IsNormalized`). -/
def deepNormRealParamCount {m : ℕ} (n : Fin m → ℕ) : ℕ :=
  netWidth n (0 : Fin (m + 1)).succ +
    (∑ j : Fin m, (netWidth n j.castSucc.succ + 1) * netWidth n j.succ.succ) + 1

theorem deepNormRealParamCount_def {m : ℕ} (n : Fin m → ℕ) :
    deepNormRealParamCount n =
      netWidth n (0 : Fin (m + 1)).succ +
        (∑ j : Fin m, (netWidth n j.castSucc.succ + 1) * netWidth n j.succ.succ) + 1 := by rfl

/-- Number of discrete sign parameters $n_2 + n_3 + \dots + n_m$ in a sign-normalized
$(m+1)$-layer source-channel ReLU network. -/
def deepNormSignParamCount {m : ℕ} (n : Fin m → ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 0 < j.val), n j

theorem deepNormSignParamCount_def {m : ℕ} (n : Fin m → ℕ) :
    deepNormSignParamCount n = ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 0 < j.val), n j := by rfl

/-- Parameter-count decomposition showing that first-layer weight normalization ($\mathbf{A}^{(1)}
= \mathbf{1}$, removing $n_1$ real parameters) and hidden source-channel sign normalization
(converting $n_2 + \dots + n_m$ real source parameters into sign parameters) account for all
parameters of `SourceReLUNetwork n`. -/
theorem deepNormRealParamCount_add_sign_eq_raw {m : ℕ} (hm : 1 ≤ m) (n : Fin m → ℕ) :
    deepNormRealParamCount n + deepNormSignParamCount n + n ⟨0, hm⟩ = deepRawParamCount n := by
  classical
  rw [deepNormRealParamCount_def, deepNormSignParamCount_def, deepRawParamCount_def]
  have hw1 : netWidth n (0 : Fin (m + 1)).succ = n ⟨0, hm⟩ := netWidth_hidden n ⟨0, hm⟩
  let j_last : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hsum_width : (∑ j : Fin m, netWidth n j.succ.succ) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ 0 < k.val), n k) + 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ j.val + 1 < m)]
    have hlast_part : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.val + 1 < m),
        netWidth n j.succ.succ = 1 := by
      have hfilt : Finset.univ.filter (fun j : Fin m ↦ ¬ j.val + 1 < m) = {j_last} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, j_last]
        have := j.isLt; omega
      have htop : j_last.succ.succ = Fin.last (m + 1) := by
        ext; simp only [Fin.val_succ, Fin.val_last, j_last]; omega
      rw [hfilt, Finset.sum_singleton, htop, netWidth_last]
    have hhid_part : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val + 1 < m),
        netWidth n j.succ.succ =
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ 0 < k.val), n k := by
      refine Finset.sum_bij
        (fun (j : Fin m) hj ↦ (⟨j.val + 1, (Finset.mem_filter.mp hj).2⟩ : Fin m))
        (fun _ _ ↦ by simp) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun k hk ↦ ⟨⟨k.val - 1, by omega⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have := (Finset.mem_filter.mp hk).2; have := k.isLt; omega,
          by have := (Finset.mem_filter.mp hk).2; ext; simp; omega⟩)
        (fun j hj ↦ by
          let k : Fin m := ⟨j.val + 1, (Finset.mem_filter.mp hj).2⟩
          change netWidth n k.castSucc.succ = n k; exact netWidth_hidden n k)
    rw [hhid_part, hlast_part]
  have hexpand : (∑ j : Fin m, (netWidth n j.castSucc.succ + 2) * netWidth n j.succ.succ) =
      (∑ j : Fin m, (netWidth n j.castSucc.succ + 1) * netWidth n j.succ.succ) +
        ∑ j : Fin m, netWidth n j.succ.succ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hw1, hexpand, hsum_width]; omega

/-! ### Normalized Three-Hidden-Layer Evaluation and Space Equivalence -/

/-- Normalized three-hidden-layer ($L = 4$) ReLU network evaluation with $\mathbf{A}^{(1)} =
\mathbf{1}$:
$f_4(t) = c^{(4)} t + b^{(4)} + \mathbf{A}^{(4)} \sigma(\mathbf{A}^{(3)} \sigma(\mathbf{A}^{(2)}
\sigma(t \mathbf{1} + \mathbf{b}^{(1)}) + t \mathbf{c}^{(2)} + \mathbf{b}^{(2)}) + t
\mathbf{c}^{(3)} + \mathbf{b}^{(3)})$. -/
noncomputable def threeHiddenNormEval {n₁ n₂ n₃ : ℕ} (c₄ b₄ : ℝ) (b₁ : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (c₂ b₂ : Fin n₂ → ℝ)
    (A₃ : Matrix (Fin n₃) (Fin n₂) ℝ) (A₄ c₃ b₃ : Fin n₃ → ℝ) (t : ℝ) : ℝ :=
  threeHiddenEval c₄ b₄ (fun _ ↦ 1) b₁ A₂ c₂ b₂ A₃ A₄ c₃ b₃ t

theorem threeHiddenNormEval_def {n₁ n₂ n₃ : ℕ} (c₄ b₄ : ℝ) (b₁ : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (c₂ b₂ : Fin n₂ → ℝ)
    (A₃ : Matrix (Fin n₃) (Fin n₂) ℝ) (A₄ c₃ b₃ : Fin n₃ → ℝ) :
    threeHiddenNormEval c₄ b₄ b₁ A₂ c₂ b₂ A₃ A₄ c₃ b₃ =
      threeHiddenEval c₄ b₄ (fun _ ↦ 1) b₁ A₂ c₂ b₂ A₃ A₄ c₃ b₃ := by rfl

@[simp]
theorem threeHiddenNormEval_apply {n₁ n₂ n₃ : ℕ} (c₄ b₄ : ℝ) (b₁ : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (c₂ b₂ : Fin n₂ → ℝ)
    (A₃ : Matrix (Fin n₃) (Fin n₂) ℝ) (A₄ c₃ b₃ : Fin n₃ → ℝ) (t : ℝ) :
    threeHiddenNormEval c₄ b₄ b₁ A₂ c₂ b₂ A₃ A₄ c₃ b₃ t =
      c₄ * t + b₄ + ∑ r : Fin n₃, A₄ r * relu (
        (∑ j : Fin n₂, A₃ r j * relu ((∑ k : Fin n₁, A₂ j k * relu (t + b₁ k)) +
          c₂ j * t + b₂ j)) + c₃ r * t + b₃ r) := by
  simp [threeHiddenNormEval, threeHiddenEval_apply]

/-- The three-hidden-layer ReLU space $\mathcal{Y}_{n_1,n_2,n_3}$ coincides with the normalized
model `threeHiddenNormEval` having $\mathbf{A}^{(1)} = \mathbf{1}$ and sign vectors
$\mathbf{c}^{(2)} \in \{-1, 0, 1\}^{n_2}$ and $\mathbf{c}^{(3)} \in \{-1, 0, 1\}^{n_3}$. -/
theorem threeHiddenSpace_eq_signNormalizedSpace (n₁ n₂ n₃ : ℕ) :
    threeHiddenSpace n₁ n₂ n₃ =
      {f | ∃ (c₄ b₄ : ℝ) (b₁ : Fin n₁ → ℝ) (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ)
          (c₂ b₂ : Fin n₂ → ℝ) (A₃ : Matrix (Fin n₃) (Fin n₂) ℝ) (A₄ c₃ b₃ : Fin n₃ → ℝ),
          IsSignVector c₂ ∧ IsSignVector c₃ ∧
            f = threeHiddenNormEval c₄ b₄ b₁ A₂ c₂ b₂ A₃ A₄ c₃ b₃} := by
  classical
  ext f; constructor
  · intro hf
    rcases mem_threeHiddenSpace_iff.mp hf with ⟨c₄, b₄, A₁, b₁, A₂, c₂, b₂, A₃, A₄, c₃, b₃, rfl⟩
    let b₁' : Fin n₁ → ℝ := fun k ↦ if A₁ k = 0 then 0 else b₁ k / A₁ k
    let A₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ := Matrix.of fun j k ↦ A₂ j k * |A₁ k|
    let c₂₁ : Fin n₂ → ℝ := fun j ↦ shallowTransferQ1 (c₂ j) A₁ (fun k ↦ A₂ j k)
    let b₂₁ : Fin n₂ → ℝ := fun j ↦ shallowTransferQ0 (b₂ j) A₁ (fun k ↦ A₂ j k) b₁
    let d₂ : Fin n₂ → ℝ := fun j ↦ if c₂₁ j = 0 then 1 else |c₂₁ j|
    let A₂' : Matrix (Fin n₂) (Fin n₁) ℝ := Matrix.of fun j k ↦ A₂₁ j k / d₂ j
    let A₃₁ : Matrix (Fin n₃) (Fin n₂) ℝ := Matrix.of fun r j ↦ A₃ r j * d₂ j
    let d₃ : Fin n₃ → ℝ := fun r ↦ if c₃ r = 0 then 1 else |c₃ r|
    refine ⟨c₄, b₄, b₁', A₂', fun j ↦ Real.sign (c₂₁ j), fun j ↦ b₂₁ j / d₂ j,
      Matrix.of fun r j ↦ A₃₁ r j / d₃ r, fun r ↦ A₄ r * d₃ r,
      fun r ↦ Real.sign (c₃ r), fun r ↦ b₃ r / d₃ r,
      isSignVector_sign c₂₁, isSignVector_sign c₃, ?_⟩
    ext t
    rw [threeHiddenEval_apply, threeHiddenNormEval_apply]
    refine congrArg (c₄ * t + b₄ + ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
    have hstep1 : ∀ j : Fin n₂,
        (∑ k : Fin n₁, A₂ j k * relu (A₁ k * t + b₁ k)) + c₂ j * t + b₂ j =
          (∑ k : Fin n₁, A₂₁ j k * relu (t + b₁' k)) + c₂₁ j * t + b₂₁ j := fun j ↦ by
      have hsh : (∑ k : Fin n₁, A₂ j k * relu (A₁ k * t + b₁ k)) + c₂ j * t + b₂ j =
          shallowEval (c₂ j) (b₂ j) A₁ (fun k ↦ A₂ j k) b₁ t := by rw [shallowEval_apply]; ring
      rw [hsh, shallowEval_eq_star]
      have hsum : (∑ k : Fin n₁, A₂₁ j k * relu (t + b₁' k)) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n₁ ↦ A₁ k ≠ 0),
            (A₂ j k * |A₁ k|) * relu (t - (-b₁ k / A₁ k)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n₁ ↦ A₁ k ≠ 0)]
        have hz : ∑ k ∈ Finset.univ.filter (fun k : Fin n₁ ↦ ¬ A₁ k ≠ 0),
            A₂₁ j k * relu (t + b₁' k) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by simp [A₂₁, not_not.mp (Finset.mem_filter.mp hk).2]
        rw [hz, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_ne : A₁ k ≠ 0 := (Finset.mem_filter.mp hk).2
        simp only [A₂₁, Matrix.of_apply, b₁', ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne]
        congr 2; ring
      rw [hsum]; dsimp only [c₂₁, b₂₁]; ring
    have hstep2 : (∑ j : Fin n₂,
        A₃ r j * relu ((∑ k : Fin n₁, A₂ j k * relu (A₁ k * t + b₁ k)) + c₂ j * t + b₂ j)) =
        ∑ j : Fin n₂, A₃₁ r j * relu ((∑ k : Fin n₁, A₂' j k * relu (t + b₁' k)) +
          Real.sign (c₂₁ j) * t + b₂₁ j / d₂ j) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [hstep1 j]
        exact posScale_relu_sum Finset.univ (A₃ r j) (c₂₁ j) (b₂₁ j) t (fun k ↦ A₂₁ j k)
          (fun k ↦ relu (t + b₁' k))
    rw [hstep2]
    exact posScale_relu_sum Finset.univ (A₄ r) (c₃ r) (b₃ r) t (fun j ↦ A₃₁ r j)
      (fun j ↦ relu ((∑ k : Fin n₁, A₂' j k * relu (t + b₁' k)) +
        Real.sign (c₂₁ j) * t + b₂₁ j / d₂ j))
  · rintro ⟨c₄, b₄, b₁, A₂, c₂, b₂, A₃, A₄, c₃, b₃, _, _, rfl⟩
    rw [threeHiddenNormEval_def]
    exact mem_threeHiddenSpace_iff.mpr ⟨c₄, b₄, fun _ ↦ 1, b₁, A₂, c₂, b₂, A₃, A₄, c₃, b₃, rfl⟩

end Papers.arxiv_2207_14609
