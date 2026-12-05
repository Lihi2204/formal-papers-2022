module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Klöppelt, Julian Berberich, Frank
   Allgöwer, Matthias A. Müller, "A novel constraint tightening approach for robust data-driven
   predictive control", arXiv:2203.07055 (v1), https://arxiv.org/abs/2203.07055. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07055.StateFeedbackCandidate

/-!
# Auxiliary Bounds and Origin Deadbeat Value Bound for State-Feedback MPC

Supporting algebraic, quadratic-form, tightening-coefficient, and local deadbeat-feasibility
lemmas used in the proof of Theorem 1 (, Subsection 3.2) of Klöppelt, Berberich,
Allgöwer, and Müller (`arXiv:2203.07055v1`).

## Main declarations

- `canonicalDisturbanceBound_eq_mul_wMax`, `cAlpha_canonical_eq_mul_wMax`: linear disturbance-bound
  scaling of `d̄_k` and `c_{α,k}`.
- `quad_diff_le_of_entry_bound`, `quad_le_of_entry_bound`, `matrix_entry_bound_exists`: entrywise
  quadratic form difference and upper bounds.
- `openLoopPredictedState_norm_le`: `ℓ∞` norm bound for open-loop state rollouts.
- `tightening_block_bounds`: uniform linear `(w_max, c_{pe} w_max)` upper bounds across `n`-step
  blocks for the tightening coefficients `a_{u,k}, a_{α,k}, a_{σ,k}, a_{c,k}` and
  `b_{u,k}, b_{α,k}, b_{σ,k}, b_{c,k}`.
- `deadbeat_origin_upper_bound_sf`: local feasibility and quadratic upper bound
  `J_L^*(x_t) ≤ C_upper ‖x_t‖_∞^2` near the origin via `n`-step deadbeat steering.

## Source correspondence

Corresponds to `paper_ck.tex` (`arXiv:2203.07055v1`), Subsection 3.2,
Theorem 1.
-/

@[expose] public section

namespace Papers.arxiv_2203_07055

open Matrix
open scoped NNReal

section Theorem1Helpers

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]

lemma canonicalDisturbanceBound_eq_mul_wMax (A_K : Matrix n n ℝ) (wMax : ℝ) (k : ℕ) :
    canonicalDisturbanceBound A_K wMax k = canonicalDisturbanceBound A_K 1 k * wMax := by
  simp only [canonicalDisturbanceBound_def, mul_one, Finset.sum_mul]

lemma cAlpha_canonical_eq_mul_wMax (A_K : Matrix n n ℝ) (wMax : ℝ) (N L k : ℕ) :
    cAlpha (canonicalPowerBound A_K) (canonicalDisturbanceBound A_K wMax) N L k =
      cAlpha (canonicalPowerBound A_K) (canonicalDisturbanceBound A_K 1) N L k * wMax := by
  simp only [cAlpha_def]
  rw [canonicalDisturbanceBound_eq_mul_wMax A_K wMax,
    canonicalDisturbanceBound_eq_mul_wMax A_K wMax]
  ring

lemma quad_diff_le_of_entry_bound {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (CQ : ℝ) (hCQ : ∀ i j, |Q i j| ≤ CQ) (hCQ_nn : 0 ≤ CQ)
    (u v : ι → ℝ) :
    (u + v) ⬝ᵥ (Q *ᵥ (u + v)) - u ⬝ᵥ (Q *ᵥ u) ≤
      (Fintype.card ι : ℝ) ^ 2 * CQ * (‖v‖ ^ 2 + 2 * ‖u‖ * ‖v‖) := by
  have hdiff : (u + v) ⬝ᵥ (Q *ᵥ (u + v)) - u ⬝ᵥ (Q *ᵥ u) =
      ∑ i : ι, ∑ j : ι, Q i j * (v i * v j + u i * v j + v i * u j) := by
    simp only [dotProduct, mulVec, Pi.add_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiff]
  have hterm : ∀ i j : ι,
      Q i j * (v i * v j + u i * v j + v i * u j) ≤ CQ * (‖v‖ ^ 2 + 2 * ‖u‖ * ‖v‖) := by
    intro i j
    have hui : |u i| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u i
    have huj : |u j| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u j
    have hvi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
    have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
    have h1 : Q i j * (v i * v j + u i * v j + v i * u j) ≤
        |Q i j| * (|v i| * |v j| + |u i| * |v j| + |v i| * |u j|) := by
      calc
        Q i j * (v i * v j + u i * v j + v i * u j)
            ≤ |Q i j * (v i * v j + u i * v j + v i * u j)| := le_abs_self _
        _ = |Q i j| * |v i * v j + u i * v j + v i * u j| := abs_mul _ _
        _ ≤ |Q i j| * (|v i * v j + u i * v j| + |v i * u j|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
        _ ≤ |Q i j| * (|v i * v j| + |u i * v j| + |v i * u j|) :=
            mul_le_mul_of_nonneg_left (add_le_add (abs_add_le _ _) le_rfl) (abs_nonneg _)
        _ = |Q i j| * (|v i| * |v j| + |u i| * |v j| + |v i| * |u j|) := by
            simp only [abs_mul]
    have h2 : |v i| * |v j| + |u i| * |v j| + |v i| * |u j| ≤ ‖v‖ ^ 2 + 2 * ‖u‖ * ‖v‖ := by
      nlinarith [abs_nonneg (u i), abs_nonneg (u j), abs_nonneg (v i), abs_nonneg (v j),
        norm_nonneg u, norm_nonneg v]
    exact le_trans h1 (mul_le_mul (hCQ i j) h2 (by positivity) hCQ_nn)
  calc
    ∑ i : ι, ∑ j : ι, Q i j * (v i * v j + u i * v j + v i * u j)
        ≤ ∑ _i : ι, ∑ _j : ι, CQ * (‖v‖ ^ 2 + 2 * ‖u‖ * ‖v‖) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = (Fintype.card ι : ℝ) ^ 2 * CQ * (‖v‖ ^ 2 + 2 * ‖u‖ * ‖v‖) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring

lemma quad_le_of_entry_bound {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (CQ : ℝ) (hCQ : ∀ i j, |Q i j| ≤ CQ) (hCQ_nn : 0 ≤ CQ)
    (v : ι → ℝ) :
    v ⬝ᵥ (Q *ᵥ v) ≤ (Fintype.card ι : ℝ) ^ 2 * CQ * ‖v‖ ^ 2 := by
  have h := quad_diff_le_of_entry_bound Q CQ hCQ hCQ_nn 0 v
  simpa using h

lemma matrix_entry_bound_exists {ι : Type*} [Finite ι] (Q : Matrix ι ι ℝ) :
    ∃ CQ : ℝ, 0 ≤ CQ ∧ ∀ i j, |Q i j| ≤ CQ := by
  classical
  cases nonempty_fintype ι
  refine ⟨∑ i : ι, ∑ j : ι, |Q i j|,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun i j ↦ ?_⟩
  exact le_trans (Finset.single_le_sum (fun j' _ ↦ abs_nonneg (Q i j')) (Finset.mem_univ j))
    (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg (Q i' j'))
      (Finset.mem_univ i))

lemma openLoopPredictedState_norm_le
    (A_K : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (nu : ℕ → m → ℝ) (k : ℕ)
    (rhoMax bMax : ℝ)
    (hrho : ∀ j ≤ k, Matrix.maxRowL1Norm (A_K ^ j) ≤ rhoMax)
    (hB : Matrix.maxRowL1Norm B ≤ bMax)
    (hrho_nn : 0 ≤ rhoMax) (hb_nn : 0 ≤ bMax) :
    ‖openLoopPredictedState A_K B x₀ nu k‖ ≤
      rhoMax * ‖x₀‖ + rhoMax * bMax * (∑ i ∈ Finset.range k, ∑ r : m, |nu i r|) := by
  have hexp : ∀ t : ℕ, openLoopPredictedState A_K B x₀ nu t =
      (A_K ^ t) *ᵥ x₀ + ∑ i ∈ Finset.range t, (A_K ^ (t - 1 - i)) *ᵥ (B *ᵥ nu i) := by
    intro t
    induction t with
    | zero => simp [openLoopPredictedState_def]
    | succ t iht =>
      rw [openLoopPredictedState_succ, iht, mulVec_add, mulVec_mulVec,
        ← pow_succ', Matrix.mulVec_sum, Finset.sum_range_succ]
      have hcongr : (∑ i ∈ Finset.range t, A_K *ᵥ ((A_K ^ (t - 1 - i)) *ᵥ (B *ᵥ nu i))) =
          ∑ i ∈ Finset.range t, (A_K ^ (t + 1 - 1 - i)) *ᵥ (B *ᵥ nu i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hit : i < t := Finset.mem_range.mp hi
        have hexp1 : t + 1 - 1 - i = (t - 1 - i) + 1 := by omega
        rw [hexp1, pow_succ', mulVec_mulVec]
      have hlast : (A_K ^ (t + 1 - 1 - t)) *ᵥ (B *ᵥ nu t) = B *ᵥ nu t := by
        have : t + 1 - 1 - t = 0 := by omega
        rw [this, pow_zero, Matrix.one_mulVec]
      rw [hcongr, hlast]
      abel
  rw [hexp k]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · refine le_trans (Matrix.norm_mulVec_le_maxRowL1Norm_mul _ _) ?_
    exact mul_le_mul_of_nonneg_right (hrho k le_rfl) (norm_nonneg _)
  · calc
      ‖∑ i ∈ Finset.range k, (A_K ^ (k - 1 - i)) *ᵥ (B *ᵥ nu i)‖
          ≤ ∑ i ∈ Finset.range k, ‖(A_K ^ (k - 1 - i)) *ᵥ (B *ᵥ nu i)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range k, rhoMax * (bMax * (∑ r : m, |nu i r|)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hik : i < k := Finset.mem_range.mp hi
          refine le_trans (Matrix.norm_mulVec_le_maxRowL1Norm_mul _ _) ?_
          refine mul_le_mul (hrho (k - 1 - i) (by omega)) ?_ (norm_nonneg _) hrho_nn
          refine le_trans (Matrix.norm_mulVec_le_maxRowL1Norm_mul B (nu i)) ?_
          refine mul_le_mul hB ?_ (norm_nonneg _) hb_nn
          rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
          intro r
          simpa [Real.norm_eq_abs] using
            Finset.single_le_sum (fun r' _ ↦ abs_nonneg (nu i r')) (Finset.mem_univ r)
      _ = rhoMax * bMax * (∑ i ∈ Finset.range k, ∑ r : m, |nu i r|) := by
          simp_rw [← mul_assoc]
          rw [← Finset.mul_sum]

lemma l1_norm_le_sqrt_card_mul_l2 {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (∑ j : ι, |v j|) ≤ Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (∑ j : ι, (v j) ^ 2) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : ι ↦ (1 : ℝ)) (fun j : ι ↦ |v j|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  exact hcs

lemma tightening_block_bounds
    (dim N L : ℕ) (hdim : 0 < dim) (rhoA dUnit : ℕ → ℝ)
    (hrho_nn : ∀ k, 0 ≤ rhoA k) (hdUnit_nn : ∀ k, 0 ≤ dUnit k)
    (Gamma xMax kBar : ℝ) (hGamma_nn : 0 ≤ Gamma) (hxMax_nn : 0 ≤ xMax) (hkBar_nn : 0 ≤ kBar)
    (mStep : ℕ) :
    ∃ (AU AA AS AC BU BA BS BC : ℝ),
      0 ≤ AU ∧ 0 ≤ AA ∧ 0 ≤ AS ∧ 0 ≤ AC ∧
      0 ≤ BU ∧ 0 ≤ BA ∧ 0 ≤ BS ∧ 0 ≤ BC ∧
      ∀ (wMax cPe : ℝ), 0 ≤ wMax → wMax ≤ 1 → 0 ≤ cPe → cPe * wMax ≤ 1 →
        ∀ k < (mStep + 1) * dim,
          let dBar := fun j ↦ dUnit j * wMax
          aU dim N L hdim rhoA dBar cPe Gamma xMax k ≤ AU * (cPe * wMax) ∧
          aAlpha dim N L hdim rhoA dBar cPe Gamma xMax k ≤ AA * wMax ∧
          aSigma dim N L hdim rhoA dBar cPe Gamma xMax k ≤ AS ∧
          aC dim N L hdim rhoA dBar cPe Gamma xMax k ≤ AC * (wMax + cPe * wMax) ∧
          bU dim N L hdim rhoA dBar cPe Gamma xMax kBar k ≤ BU * (cPe * wMax) ∧
          bAlpha dim N L hdim rhoA dBar cPe Gamma xMax kBar k ≤ BA * wMax ∧
          bSigma dim N L hdim rhoA dBar cPe Gamma xMax kBar k ≤ BS ∧
          bC dim N L hdim rhoA dBar cPe Gamma xMax kBar k ≤ BC * (wMax + cPe * wMax) := by
  induction mStep with
  | zero =>
    let finSet := Finset.range dim
    let AA : ℝ := finSet.sum fun j ↦ cAlpha rhoA dUnit N L j
    let AS : ℝ := finSet.sum fun j ↦ cSigma rhoA j
    let AC : ℝ := finSet.sum fun j ↦ dUnit j
    let BA : ℝ := kBar * AA
    let BS : ℝ := kBar * AS
    let BC : ℝ := kBar * AC
    have hAA_nn : 0 ≤ AA := Finset.sum_nonneg fun j _ ↦ cAlpha_nonneg hrho_nn hdUnit_nn N L j
    have hAS_nn : 0 ≤ AS := Finset.sum_nonneg fun j _ ↦ cSigma_nonneg hrho_nn j
    have hAC_nn : 0 ≤ AC := Finset.sum_nonneg fun j _ ↦ hdUnit_nn j
    refine ⟨0, AA, AS, AC, 0, BA, BS, BC,
      le_rfl, hAA_nn, hAS_nn, hAC_nn, le_rfl,
      mul_nonneg hkBar_nn hAA_nn, mul_nonneg hkBar_nn hAS_nn, mul_nonneg hkBar_nn hAC_nn, ?_⟩
    intro wMax cPe hwMax _ hcPe _ k hk
    have hkdim : k < dim := by omega
    have hta := stateTighteningTuple_of_lt (N := N) (L := L) hdim rhoA
      (fun j ↦ dUnit j * wMax) cPe Gamma xMax hkdim
    have htb := inputTighteningTuple_of_lt (N := N) (L := L) hdim rhoA
      (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar hkdim
    have hca : cAlpha rhoA (fun j ↦ dUnit j * wMax) N L k = cAlpha rhoA dUnit N L k * wMax := by
      simp only [cAlpha_def]; ring
    have hca_le : cAlpha rhoA dUnit N L k ≤ AA :=
      Finset.single_le_sum (fun j _ ↦ cAlpha_nonneg hrho_nn hdUnit_nn N L j)
        (Finset.mem_range.mpr hkdim)
    have hcs_le : cSigma rhoA k ≤ AS :=
      Finset.single_le_sum (fun j _ ↦ cSigma_nonneg hrho_nn j)
        (Finset.mem_range.mpr hkdim)
    have hd_le : dUnit k ≤ AC :=
      Finset.single_le_sum (fun j _ ↦ hdUnit_nn j) (Finset.mem_range.mpr hkdim)
    simp only [aU_def, aAlpha_def, aSigma_def, aC_def, bU_def, bAlpha_def, bSigma_def, bC_def,
      hta, htb, hca, zero_mul]
    refine ⟨le_rfl, mul_le_mul_of_nonneg_right hca_le hwMax, hcs_le, ?_,
      le_rfl, ?_, mul_le_mul_of_nonneg_left hcs_le hkBar_nn, ?_⟩
    · have h1 : dUnit k * wMax ≤ AC * wMax := mul_le_mul_of_nonneg_right hd_le hwMax
      have h2 : 0 ≤ AC * (cPe * wMax) := mul_nonneg hAC_nn (mul_nonneg hcPe hwMax)
      linarith
    · have : kBar * (cAlpha rhoA dUnit N L k * wMax) =
          (kBar * cAlpha rhoA dUnit N L k) * wMax := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hca_le hkBar_nn) hwMax
    · have : kBar * (dUnit k * wMax) = (kBar * dUnit k) * wMax := by ring
      rw [this]
      have h1 : kBar * dUnit k * wMax ≤ BC * wMax :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le hkBar_nn) hwMax
      have h2 : 0 ≤ BC * (cPe * wMax) :=
        mul_nonneg (mul_nonneg hkBar_nn hAC_nn) (mul_nonneg hcPe hwMax)
      linarith
  | succ mStep ih =>
    obtain ⟨AU0, AA0, AS0, AC0, BU0, BA0, BS0, BC0,
      hAU0, hAA0, hAS0, hAC0, hBU0, hBA0, hBS0, hBC0, hprev⟩ := ih
    let maxIdx := (mStep + 2) * dim
    let finSet := Finset.range maxIdx
    let cAL := cAlpha rhoA dUnit N L L
    let cSL := cSigma rhoA L
    let dN := dUnit N
    let dd := dUnit dim
    let cAmax : ℝ := finSet.sum fun j ↦ cAlpha rhoA dUnit N L j
    let cSmax : ℝ := finSet.sum fun j ↦ cSigma rhoA j
    have hcAL_nn : 0 ≤ cAL := cAlpha_nonneg hrho_nn hdUnit_nn N L L
    have hcSL_nn : 0 ≤ cSL := cSigma_nonneg hrho_nn L
    have hdN_nn : 0 ≤ dN := hdUnit_nn N
    have hdd_nn : 0 ≤ dd := hdUnit_nn dim
    have hcAmax_nn : 0 ≤ cAmax := Finset.sum_nonneg fun j _ ↦ cAlpha_nonneg hrho_nn hdUnit_nn N L j
    have hcSmax_nn : 0 ≤ cSmax := Finset.sum_nonneg fun j _ ↦ cSigma_nonneg hrho_nn j
    let AU1 : ℝ := max AU0 (AU0 + AA0 + AS0 * dN)
    let AA1 : ℝ := max AA0 (AU1 * Gamma * cAL + cAmax)
    let AS1 : ℝ := max AS0 (AU1 * Gamma * cSL + cSmax)
    let dxConst : ℝ := (dim : ℝ) * xMax + (dim : ℝ) * dd
    have hdx_nn : 0 ≤ dxConst := by positivity
    let AC1 : ℝ := max AC0 (AC0 + AA0 * dxConst + AS0 * (dN * dxConst + dd) + dd)
    let BU1 : ℝ := max BU0 (BU0 + BA0 + BS0 * dN)
    let BA1 : ℝ := max BA0 (BU1 * Gamma * cAL + kBar * cAmax)
    let BS1 : ℝ := max BS0 (BU1 * Gamma * cSL + kBar * cSmax)
    let BC1 : ℝ := max BC0 (BC0 + BA0 * dxConst + BS0 * (dN * dxConst + dd) + kBar * dd)
    refine ⟨AU1, AA1, AS1, AC1, BU1, BA1, BS1, BC1,
      le_max_of_le_left hAU0, le_max_of_le_left hAA0,
      le_max_of_le_left hAS0, le_max_of_le_left hAC0,
      le_max_of_le_left hBU0, le_max_of_le_left hBA0,
      le_max_of_le_left hBS0, le_max_of_le_left hBC0, ?_⟩
    intro wMax cPe hwMax hwMax1 hcPe hcpw k hk
    have hcpw_nn : 0 ≤ cPe * wMax := mul_nonneg hcPe hwMax
    have hw_cp_nn : 0 ≤ wMax + cPe * wMax := by linarith
    by_cases hk_old : k < (mStep + 1) * dim
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hprev wMax cPe hwMax hwMax1 hcPe hcpw k hk_old
      refine ⟨le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left _ _) hcpw_nn),
        le_trans h2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hwMax),
        le_trans h3 (le_max_left _ _),
        le_trans h4 (mul_le_mul_of_nonneg_right (le_max_left _ _) hw_cp_nn),
        le_trans h5 (mul_le_mul_of_nonneg_right (le_max_left _ _) hcpw_nn),
        le_trans h6 (mul_le_mul_of_nonneg_right (le_max_left _ _) hwMax),
        le_trans h7 (le_max_left _ _),
        le_trans h8 (mul_le_mul_of_nonneg_right (le_max_left _ _) hw_cp_nn)⟩
    · have hk_max : k < maxIdx := hk
      have hmul_eq : maxIdx = (mStep + 1) * dim + dim := by dsimp [maxIdx]; ring
      have hk_split : k < (mStep + 1) * dim + dim := hmul_eq ▸ hk_max
      have hdim_le_prod : dim ≤ (mStep + 1) * dim := Nat.le_mul_of_pos_left dim (Nat.succ_pos mStep)
      have hk_ge : dim ≤ k := by omega
      let k0 := k - dim
      have hk0_lt : k0 < (mStep + 1) * dim := by omega
      have hk_eq : k0 + dim = k := Nat.sub_add_cancel hk_ge
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hprev wMax cPe hwMax hwMax1 hcPe hcpw k0 hk0_lt
      have hdx_le : (dim : ℝ) * xMax + (dim : ℝ) * (dUnit dim * wMax) ≤ dxConst := by
        dsimp [dxConst, dd]
        have : dUnit dim * wMax ≤ dUnit dim := mul_le_of_le_one_right hdd_nn hwMax1
        have : (dim : ℝ) * (dUnit dim * wMax) ≤ (dim : ℝ) * dUnit dim :=
          mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
        linarith
      have hcA_k0 : cAlpha rhoA (fun j ↦ dUnit j * wMax) N L (k0 + dim) =
          cAlpha rhoA dUnit N L (k0 + dim) * wMax := by
        simp only [cAlpha_def]; ring
      have hcAL_eq : cAlpha rhoA (fun j ↦ dUnit j * wMax) N L L = cAL * wMax := by
        simp only [cAlpha_def, cAL]; ring
      have hcA_le : cAlpha rhoA dUnit N L k ≤ cAmax :=
        Finset.single_le_sum (fun j _ ↦ cAlpha_nonneg hrho_nn hdUnit_nn N L j)
          (Finset.mem_range.mpr hk_max)
      have hcS_le : cSigma rhoA k ≤ cSmax :=
        Finset.single_le_sum (fun j _ ↦ cSigma_nonneg hrho_nn j) (Finset.mem_range.mpr hk_max)
      have haU_bound : aU dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k ≤
          AU1 * (cPe * wMax) := by
        rw [← hk_eq]
        simp only [aU_def, stateTighteningTuple_add_dim]
        have h2' : aAlpha dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k0 * cPe ≤
            AA0 * (cPe * wMax) := by
          calc
            aAlpha dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k0 * cPe
                ≤ (AA0 * wMax) * cPe := mul_le_mul_of_nonneg_right h2 hcPe
            _ = AA0 * (cPe * wMax) := by ring
        have h3' : aSigma dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k0 *
            cPe * (dUnit N * wMax) ≤ (AS0 * dN) * (cPe * wMax) := by
          calc
            aSigma dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k0 *
                cPe * (dUnit N * wMax)
                = (aSigma dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k0 * dN) *
                    (cPe * wMax) := by dsimp [dN]; ring
            _ ≤ (AS0 * dN) * (cPe * wMax) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hdN_nn) hcpw_nn
        calc
          aU dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k0 +
              aAlpha dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k0 * cPe +
              aSigma dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k0 *
                cPe * (dUnit N * wMax)
              ≤ (AU0 + AA0 + AS0 * dN) * (cPe * wMax) := by linarith only [h1, h2', h3']
          _ ≤ AU1 * (cPe * wMax) := mul_le_mul_of_nonneg_right (le_max_right _ _) hcpw_nn
      have hbU_bound : bU dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k ≤
          BU1 * (cPe * wMax) := by
        rw [← hk_eq]
        simp only [bU_def, inputTighteningTuple_add_dim]
        have h6' : bAlpha dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k0 * cPe ≤
            BA0 * (cPe * wMax) := by
          calc
            bAlpha dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k0 * cPe
                ≤ (BA0 * wMax) * cPe := mul_le_mul_of_nonneg_right h6 hcPe
            _ = BA0 * (cPe * wMax) := by ring
        have h7' : bSigma dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k0 *
            cPe * (dUnit N * wMax) ≤ (BS0 * dN) * (cPe * wMax) := by
          calc
            bSigma dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k0 *
                cPe * (dUnit N * wMax)
                = (bSigma dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k0 * dN) *
                    (cPe * wMax) := by dsimp [dN]; ring
            _ ≤ (BS0 * dN) * (cPe * wMax) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h7 hdN_nn) hcpw_nn
        calc
          bU dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k0 +
              bAlpha dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k0 * cPe +
              bSigma dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k0 *
                cPe * (dUnit N * wMax)
              ≤ (BU0 + BA0 + BS0 * dN) * (cPe * wMax) := by linarith only [h5, h6', h7']
          _ ≤ BU1 * (cPe * wMax) := mul_le_mul_of_nonneg_right (le_max_right _ _) hcpw_nn
      have hAU1_nn : 0 ≤ AU1 := le_max_of_le_left hAU0
      have hBU1_nn : 0 ≤ BU1 := le_max_of_le_left hBU0
      refine ⟨haU_bound, ?_, ?_, ?_, hbU_bound, ?_, ?_, ?_⟩
      · have hterm1 : aU dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k ≤ AU1 :=
          le_trans haU_bound (mul_le_of_le_one_right hAU1_nn hcpw)
        rw [← hk_eq] at hterm1 ⊢
        simp only [aU_def, aAlpha_def, stateTighteningTuple_add_dim, hcAL_eq, hcA_k0] at hterm1 ⊢
        have ht1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hterm1 hGamma_nn) hcAL_nn) hwMax
        have ht2 := mul_le_mul_of_nonneg_right (hk_eq ▸ hcA_le) hwMax
        calc
          ((stateTighteningTuple dim N L hdim rhoA
              (fun j ↦ dUnit j * wMax) cPe Gamma xMax k0).1 +
            (stateTighteningTuple dim N L hdim rhoA
              (fun j ↦ dUnit j * wMax) cPe Gamma xMax k0).2.1 * cPe +
            (stateTighteningTuple dim N L hdim rhoA
              (fun j ↦ dUnit j * wMax) cPe Gamma xMax k0).2.2.1 * cPe *
              (dUnit N * wMax)) * Gamma * (cAL * wMax) +
            cAlpha rhoA dUnit N L (k0 + dim) * wMax
              ≤ (AU1 * Gamma * cAL + cAmax) * wMax := by linarith only [ht1, ht2]
          _ ≤ AA1 * wMax := mul_le_mul_of_nonneg_right (le_max_right _ _) hwMax
      · have hterm1 : aU dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k ≤ AU1 :=
          le_trans haU_bound (mul_le_of_le_one_right hAU1_nn hcpw)
        rw [← hk_eq] at hterm1 ⊢
        simp only [aU_def, aSigma_def, stateTighteningTuple_add_dim] at hterm1 ⊢
        have ht1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hterm1 hGamma_nn) hcSL_nn
        have ht2 : cSigma rhoA (k0 + dim) ≤ cSmax := hk_eq ▸ hcS_le
        calc
          ((stateTighteningTuple dim N L hdim rhoA
              (fun j ↦ dUnit j * wMax) cPe Gamma xMax k0).1 +
            (stateTighteningTuple dim N L hdim rhoA
              (fun j ↦ dUnit j * wMax) cPe Gamma xMax k0).2.1 * cPe +
            (stateTighteningTuple dim N L hdim rhoA
              (fun j ↦ dUnit j * wMax) cPe Gamma xMax k0).2.2.1 * cPe *
              (dUnit N * wMax)) * Gamma * cSigma rhoA L + cSigma rhoA (k0 + dim)
              ≤ AU1 * Gamma * cSL + cSmax := by linarith only [ht1, ht2]
          _ ≤ AS1 := le_max_right _ _
      · rw [← hk_eq]
        simp only [aC_def, stateTighteningTuple_add_dim]
        have h2' : aAlpha dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k0 * cPe *
            ((dim : ℝ) * xMax + (dim : ℝ) * (dUnit dim * wMax)) ≤
            AA0 * dxConst * (wMax + cPe * wMax) := by
          have ha_cp : aAlpha dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k0 * cPe ≤
              AA0 * (cPe * wMax) := by
            calc
              aAlpha dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k0 * cPe
                  ≤ (AA0 * wMax) * cPe := mul_le_mul_of_nonneg_right h2 hcPe
              _ = AA0 * (cPe * wMax) := by ring
          calc
            aAlpha dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k0 * cPe *
                ((dim : ℝ) * xMax + (dim : ℝ) * (dUnit dim * wMax))
                ≤ (AA0 * (cPe * wMax)) * dxConst :=
                  mul_le_mul ha_cp hdx_le (by positivity) (mul_nonneg hAA0 hcpw_nn)
            _ = AA0 * dxConst * (cPe * wMax) := by ring
            _ ≤ AA0 * dxConst * (wMax + cPe * wMax) :=
                  mul_le_mul_of_nonneg_left (by linarith only [hwMax]) (mul_nonneg hAA0 hdx_nn)
        have h3' : aSigma dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k0 *
            ((dUnit N * wMax) * cPe *
              ((dim : ℝ) * xMax + (dim : ℝ) * (dUnit dim * wMax)) + (dUnit dim * wMax)) ≤
            AS0 * (dN * dxConst + dd) * (wMax + cPe * wMax) := by
          have hinner :
              (dUnit N * wMax) * cPe *
                ((dim : ℝ) * xMax + (dim : ℝ) * (dUnit dim * wMax)) +
              (dUnit dim * wMax) ≤ (dN * dxConst + dd) * (wMax + cPe * wMax) := by
            have h1' :
                (dUnit N * wMax) * cPe *
                  ((dim : ℝ) * xMax + (dim : ℝ) * (dUnit dim * wMax)) ≤
                dN * dxConst * (wMax + cPe * wMax) := by
              calc
                (dUnit N * wMax) * cPe * ((dim : ℝ) * xMax + (dim : ℝ) * (dUnit dim * wMax))
                    = dN * (cPe * wMax) * ((dim : ℝ) * xMax + (dim : ℝ) * (dUnit dim * wMax)) := by
                        dsimp [dN]; ring
                _ ≤ dN * (cPe * wMax) * dxConst :=
                      mul_le_mul_of_nonneg_left hdx_le (mul_nonneg hdN_nn hcpw_nn)
                _ = dN * dxConst * (cPe * wMax) := by ring
                _ ≤ dN * dxConst * (wMax + cPe * wMax) :=
                      mul_le_mul_of_nonneg_left
                        (by linarith only [hwMax]) (mul_nonneg hdN_nn hdx_nn)
            have h2'' : dUnit dim * wMax ≤ dd * (wMax + cPe * wMax) := by
              dsimp [dd]
              exact mul_le_mul_of_nonneg_left (by linarith only [hcpw_nn]) hdd_nn
            linarith only [h1', h2'']
          calc
            aSigma dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k0 *
                ((dUnit N * wMax) * cPe *
                  ((dim : ℝ) * xMax + (dim : ℝ) * (dUnit dim * wMax)) + (dUnit dim * wMax))
                ≤ AS0 * ((dN * dxConst + dd) * (wMax + cPe * wMax)) :=
                  mul_le_mul h3 hinner (by positivity) hAS0
            _ = AS0 * (dN * dxConst + dd) * (wMax + cPe * wMax) := by ring
        have h4' : dUnit dim * wMax ≤ dd * (wMax + cPe * wMax) := by
          dsimp [dd]
          exact mul_le_mul_of_nonneg_left (by linarith only [hcpw_nn]) hdd_nn
        calc
          aC dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k0 +
              aAlpha dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k0 * cPe *
                ((dim : ℝ) * xMax + (dim : ℝ) * (dUnit dim * wMax)) +
              aSigma dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k0 *
                ((dUnit N * wMax) * cPe * ((dim : ℝ) * xMax + (dim : ℝ) * (dUnit dim * wMax)) +
                  (dUnit dim * wMax)) +
              dUnit dim * wMax
              ≤ (AC0 + AA0 * dxConst + AS0 * (dN * dxConst + dd) + dd) * (wMax + cPe * wMax) := by
                linarith only [h4, h2', h3', h4']
          _ ≤ AC1 * (wMax + cPe * wMax) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) hw_cp_nn
      · have hterm1 : bU dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k ≤ BU1 :=
          le_trans hbU_bound (mul_le_of_le_one_right hBU1_nn hcpw)
        rw [← hk_eq] at hterm1 ⊢
        simp only [bU_def, bAlpha_def, inputTighteningTuple_add_dim, hcAL_eq, hcA_k0] at hterm1 ⊢
        have ht1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hterm1 hGamma_nn) hcAL_nn) hwMax
        have ht2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hk_eq ▸ hcA_le) hkBar_nn) hwMax
        calc
          ((inputTighteningTuple dim N L hdim rhoA
              (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k0).1 +
            (inputTighteningTuple dim N L hdim rhoA
              (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k0).2.1 * cPe +
            (inputTighteningTuple dim N L hdim rhoA
              (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k0).2.2.1 * cPe *
              (dUnit N * wMax)) * Gamma * (cAL * wMax) +
            kBar * (cAlpha rhoA dUnit N L (k0 + dim) * wMax)
              ≤ (BU1 * Gamma * cAL + kBar * cAmax) * wMax := by linarith only [ht1, ht2]
          _ ≤ BA1 * wMax := mul_le_mul_of_nonneg_right (le_max_right _ _) hwMax
      · have hterm1 : bU dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k ≤ BU1 :=
          le_trans hbU_bound (mul_le_of_le_one_right hBU1_nn hcpw)
        rw [← hk_eq] at hterm1 ⊢
        simp only [bU_def, bSigma_def, inputTighteningTuple_add_dim] at hterm1 ⊢
        have ht1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hterm1 hGamma_nn) hcSL_nn
        have ht2 := mul_le_mul_of_nonneg_left (hk_eq ▸ hcS_le) hkBar_nn
        calc
          ((inputTighteningTuple dim N L hdim rhoA
              (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k0).1 +
            (inputTighteningTuple dim N L hdim rhoA
              (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k0).2.1 * cPe +
            (inputTighteningTuple dim N L hdim rhoA
              (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k0).2.2.1 * cPe *
              (dUnit N * wMax)) * Gamma * cSigma rhoA L + kBar * cSigma rhoA (k0 + dim)
              ≤ BU1 * Gamma * cSL + kBar * cSmax := by linarith only [ht1, ht2]
          _ ≤ BS1 := le_max_right _ _
      · rw [← hk_eq]
        simp only [bC_def, inputTighteningTuple_add_dim]
        have h6' : bAlpha dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k0 * cPe *
            ((dim : ℝ) * xMax + (dim : ℝ) * (dUnit dim * wMax)) ≤
            BA0 * dxConst * (wMax + cPe * wMax) := by
          have hb_cp :
              bAlpha dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k0 * cPe ≤
              BA0 * (cPe * wMax) := by
            calc
              bAlpha dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k0 * cPe
                  ≤ (BA0 * wMax) * cPe := mul_le_mul_of_nonneg_right h6 hcPe
              _ = BA0 * (cPe * wMax) := by ring
          calc
            bAlpha dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k0 * cPe *
                ((dim : ℝ) * xMax + (dim : ℝ) * (dUnit dim * wMax))
                ≤ (BA0 * (cPe * wMax)) * dxConst :=
                  mul_le_mul hb_cp hdx_le (by positivity) (mul_nonneg hBA0 hcpw_nn)
            _ = BA0 * dxConst * (cPe * wMax) := by ring
            _ ≤ BA0 * dxConst * (wMax + cPe * wMax) :=
                  mul_le_mul_of_nonneg_left (by linarith only [hwMax]) (mul_nonneg hBA0 hdx_nn)
        have h7' : bSigma dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k0 *
            ((dUnit N * wMax) * cPe *
              ((dim : ℝ) * xMax + (dim : ℝ) * (dUnit dim * wMax)) + (dUnit dim * wMax)) ≤
            BS0 * (dN * dxConst + dd) * (wMax + cPe * wMax) := by
          have hinner :
              (dUnit N * wMax) * cPe *
                ((dim : ℝ) * xMax + (dim : ℝ) * (dUnit dim * wMax)) +
              (dUnit dim * wMax) ≤ (dN * dxConst + dd) * (wMax + cPe * wMax) := by
            have h1' :
                (dUnit N * wMax) * cPe *
                  ((dim : ℝ) * xMax + (dim : ℝ) * (dUnit dim * wMax)) ≤
                dN * dxConst * (wMax + cPe * wMax) := by
              calc
                (dUnit N * wMax) * cPe * ((dim : ℝ) * xMax + (dim : ℝ) * (dUnit dim * wMax))
                    = dN * (cPe * wMax) * ((dim : ℝ) * xMax + (dim : ℝ) * (dUnit dim * wMax)) := by
                        dsimp [dN]; ring
                _ ≤ dN * (cPe * wMax) * dxConst :=
                      mul_le_mul_of_nonneg_left hdx_le (mul_nonneg hdN_nn hcpw_nn)
                _ = dN * dxConst * (cPe * wMax) := by ring
                _ ≤ dN * dxConst * (wMax + cPe * wMax) :=
                      mul_le_mul_of_nonneg_left
                        (by linarith only [hwMax]) (mul_nonneg hdN_nn hdx_nn)
            have h2'' : dUnit dim * wMax ≤ dd * (wMax + cPe * wMax) := by
              dsimp [dd]
              exact mul_le_mul_of_nonneg_left (by linarith only [hcpw_nn]) hdd_nn
            linarith only [h1', h2'']
          calc
            bSigma dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k0 *
                ((dUnit N * wMax) * cPe *
                  ((dim : ℝ) * xMax + (dim : ℝ) * (dUnit dim * wMax)) + (dUnit dim * wMax))
                ≤ BS0 * ((dN * dxConst + dd) * (wMax + cPe * wMax)) :=
                  mul_le_mul h7 hinner (by positivity) hBS0
            _ = BS0 * (dN * dxConst + dd) * (wMax + cPe * wMax) := by ring
        have h8' : kBar * (dUnit dim * wMax) ≤ (kBar * dd) * (wMax + cPe * wMax) := by
          dsimp [dd]
          calc
            kBar * (dUnit dim * wMax) = (kBar * dUnit dim) * wMax := by ring
            _ ≤ (kBar * dUnit dim) * (wMax + cPe * wMax) :=
                  mul_le_mul_of_nonneg_left
                    (by linarith only [hcpw_nn]) (mul_nonneg hkBar_nn hdd_nn)
        calc
          bC dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k0 +
              bAlpha dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k0 * cPe *
                ((dim : ℝ) * xMax + (dim : ℝ) * (dUnit dim * wMax)) +
              bSigma dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k0 *
                ((dUnit N * wMax) * cPe * ((dim : ℝ) * xMax + (dim : ℝ) * (dUnit dim * wMax)) +
                  (dUnit dim * wMax)) +
              kBar * (dUnit dim * wMax)
              ≤ (BC0 + BA0 * dxConst + BS0 * (dN * dxConst + dd) + kBar * dd) *
                  (wMax + cPe * wMax) := by
                linarith only [h8, h6', h7', h8']
          _ ≤ BC1 * (wMax + cPe * wMax) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) hw_cp_nn

/-- Local deadbeat feasibility and quadratic value upper bound `J_L^*(x_t) ≤ C_upper ‖x_t‖_∞^2`
near the origin. -/
theorem deadbeat_origin_upper_bound_sf
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {K : Matrix m n ℝ}
    (hAB : Matrix.IsControllable A B)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    {N L : ℕ} (hdim : 0 < Fintype.card n) (hdim_lt_L : Fintype.card n < L)
    (hLN : L + Fintype.card n + 1 ≤ N)
    {nu_d : ℕ → m → ℝ} {xHat_d : ℕ → n → ℝ}
    (hxHat_d : ∀ k < N,
      xHat_d (k + 1) = preStabMatrix A B K *ᵥ xHat_d k + B *ᵥ nu_d k)
    (hPE : Matrix.IsColPersistentlyExciting nu_d (L + Fintype.card n + 1)
      (N + 1 - (L + Fintype.card n + 1)))
    {xMax uMax kBar : ℝ} (hxMax : 0 < xMax) (huMax : 0 < uMax)
    (hkBar : Matrix.maxRowL1Norm K ≤ kBar) :
    ∃ (r₀ C_upper wBar₀ cPeBar₀ : ℝ),
      0 < r₀ ∧ 0 < C_upper ∧ 0 < wBar₀ ∧ 0 < cPeBar₀ ∧
      ∀ (lamAlpha lamSigma wMax : ℝ) (w_d : ℕ → n → ℝ),
        let cPe := cPeConstant nu_d xHat_d L N
        let x_d := fun k ↦ xHat_d k + cumulatedDisturbance (preStabMatrix A B K) w_d k
        let rhoA := canonicalPowerBound (preStabMatrix A B K)
        let dBar := canonicalDisturbanceBound (preStabMatrix A B K) wMax
        let Gamma := Classical.choose (exists_hasDeadbeatGain_of_isControllable K hAB)
        1 ≤ lamAlpha → lamAlpha ≤ 2 →
        1 ≤ lamSigma → lamSigma ≤ 2 →
        0 < wMax → wMax ≤ min wBar₀ (cPeBar₀ / cPe) →
        (∀ i < N, inDisturbanceBox wMax (w_d i)) →
        ∀ x_t : n → ℝ, ‖x_t‖ ≤ r₀ →
          (feasibleSetSF nu_d x_d K N L hdim rhoA dBar cPe Gamma xMax uMax kBar x_t).Nonempty ∧
          optimalValueSF Q R lamAlpha lamSigma wMax nu_d x_d K N L hdim rhoA dBar
            cPe Gamma xMax uMax kBar x_t ≤ C_upper * ‖x_t‖ ^ 2 := by
  classical
  let dim := Fintype.card n
  let A_K := preStabMatrix A B K
  let rhoA := canonicalPowerBound A_K
  let dUnit := canonicalDisturbanceBound A_K 1
  let cPe := cPeConstant nu_d xHat_d L N
  have hL1 : 1 ≤ L := by omega
  have hPE_L : Matrix.IsColPersistentlyExciting nu_d (L + dim) (N + 1 - (L + dim)) :=
    hPE.mono_totalLength (by omega) (by omega) (by omega)
  have hcPe_pos : 0 < cPe := cPeConstant_pos_of_pe
    ((Matrix.isControllable_add_mul_iff K).mpr hAB) hdim hL1 (by omega)
    (fun k hk ↦ hxHat_d k (by omega)) hPE_L
  have hGamma_spec := Classical.choose_spec (exists_hasDeadbeatGain_of_isControllable K hAB)
  let Gamma := Classical.choose (exists_hasDeadbeatGain_of_isControllable K hAB)
  have hGamma_pos : 0 < Gamma := hGamma_spec.1
  obtain ⟨CQ, hCQ_nn, hCQ_entry⟩ := matrix_entry_bound_exists Q
  obtain ⟨CR, hCR_nn, hCR_entry⟩ := matrix_entry_bound_exists R
  have hkBar_nn : 0 ≤ kBar := le_trans (Matrix.maxRowL1Norm_nonneg K) hkBar
  have hrho_nn : ∀ k, 0 ≤ rhoA k := fun k ↦ Matrix.maxRowL1Norm_nonneg _
  have hdUnit_nn : ∀ k, 0 ≤ dUnit k :=
    (isDisturbanceBound_canonical A_K 1).nonneg zero_le_one
  obtain ⟨AU, AA, AS, AC, BU, BA, BS, BC,
    hAU, hAA, hAS, hAC, hBU, hBA, hBS, hBC, htight_bnd⟩ :=
    tightening_block_bounds dim N L hdim rhoA dUnit hrho_nn hdUnit_nn
      Gamma xMax kBar hGamma_pos.le hxMax.le hkBar_nn L
  let M_cols : ℕ := N + 1 - L
  let dN := dUnit N
  let rhoMax : ℝ := (Finset.range (L + 1)).sum rhoA
  let bMax : ℝ := Matrix.maxRowL1Norm B + 1
  have hrhoMax_nn : 0 ≤ rhoMax := Finset.sum_nonneg fun k _ ↦ hrho_nn k
  have hbMax_pos : 0 < bMax := by have := Matrix.maxRowL1Norm_nonneg B; linarith
  let C_db_x : ℝ := rhoMax * (1 + bMax * Gamma)
  have hCdbx_pos : 0 < C_db_x := by
    have : 1 ≤ rhoMax := by
      have h0 := Finset.single_le_sum (fun k _ ↦ hrho_nn k) (Finset.mem_range.mpr (Nat.succ_pos L))
      let i₀ : n := Classical.choice (Fintype.card_pos_iff.mp hdim)
      have hr0 : 1 ≤ rhoA 0 := by
        dsimp [rhoA]
        rw [canonicalPowerBound_def, pow_zero]
        refine le_trans ?_ (Matrix.rowL1Norm_le_maxRowL1Norm (1 : Matrix n n ℝ) i₀)
        rw [Matrix.rowL1Norm_def, Finset.sum_eq_single i₀]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro hi; exact absurd (Finset.mem_univ _) hi
      linarith
    nlinarith [mul_nonneg hbMax_pos.le hGamma_pos.le]
  let C_db_alpha : ℝ := cPe * (Gamma + (dim : ℝ) * C_db_x)
  let C_db_sigma : ℝ := dN * C_db_alpha
  have hCdba_nn : 0 ≤ C_db_alpha :=
    mul_nonneg hcPe_pos.le (add_nonneg hGamma_pos.le (mul_nonneg (Nat.cast_nonneg _) hCdbx_pos.le))
  have hCdbs_nn : 0 ≤ C_db_sigma := mul_nonneg (hdUnit_nn N) hCdba_nn
  let dbSlackX : ℝ := C_db_x + AU * Gamma + AA * C_db_alpha + AS * C_db_sigma
  let dbSlackU : ℝ := Gamma + BU * Gamma + BA * C_db_alpha + BS * C_db_sigma + kBar * C_db_x
  have hdbSX_pos : 0 < dbSlackX := by
    dsimp only [dbSlackX]
    linarith [hCdbx_pos, mul_nonneg hAU hGamma_pos.le,
      mul_nonneg hAA hCdba_nn, mul_nonneg hAS hCdbs_nn]
  have hdbSU_pos : 0 < dbSlackU := by
    dsimp only [dbSlackU]
    linarith [hGamma_pos, mul_nonneg hBU hGamma_pos.le, mul_nonneg hBA hCdba_nn,
      mul_nonneg hBS hCdbs_nn, mul_nonneg hkBar_nn hCdbx_pos.le]
  let r₀ : ℝ := min (xMax / (2 * dbSlackX)) (uMax / (2 * dbSlackU))
  have hr0_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  let C_stage_db : ℝ :=
    (L : ℝ) * ((Fintype.card m : ℝ) ^ 2 * CR * Gamma ^ 2 + (dim : ℝ) ^ 2 * CQ * C_db_x ^ 2)
  let C_reg_db : ℝ :=
    2 * C_db_alpha ^ 2 + 2 * ((L + 1) * dim : ℝ) * C_db_sigma ^ 2
  let C_upper : ℝ := C_stage_db + C_reg_db + 1
  have hCupper_pos : 0 < C_upper := by dsimp only [C_upper, C_stage_db, C_reg_db]; positivity
  let b3 : ℝ := xMax / (4 * (AC + 1))
  let b4 : ℝ := uMax / (4 * (BC + 1))
  let wBar₀ : ℝ := min 1 (min b3 b4)
  let cPeBar₀ : ℝ := min 1 (min b3 b4)
  have hwBar0_pos : 0 < wBar₀ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  refine ⟨r₀, C_upper, wBar₀, cPeBar₀, hr0_pos, hCupper_pos, hwBar0_pos, hwBar0_pos, ?_⟩
  intro lamAlpha lamSigma wMax w_d _ _ _ _ _ hlaMin hlaMax hlsMin hlsMax
    hwMax_pos hwMax_le hw_d x_t hxt_r0
  have hwMax_le_wBar0 : wMax ≤ wBar₀ := le_trans hwMax_le (min_le_left _ _)
  have hwMax_le_1 : wMax ≤ 1 := le_trans hwMax_le_wBar0 (min_le_left _ _)
  have hwMax_le_b3 : wMax ≤ b3 :=
    le_trans hwMax_le_wBar0 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hwMax_le_b4 : wMax ≤ b4 :=
    le_trans hwMax_le_wBar0 (le_trans (min_le_right _ _) (min_le_right _ _))
  have hcpw_le_cPeBar0 : cPe * wMax ≤ cPeBar₀ := by
    have h1 : wMax ≤ cPeBar₀ / cPe := le_trans hwMax_le (min_le_right _ _)
    have h2 := (le_div_iff₀ hcPe_pos).mp h1
    linarith [mul_comm cPe wMax]
  have hcpw_le_1 : cPe * wMax ≤ 1 := le_trans hcpw_le_cPeBar0 (min_le_left _ _)
  have hcpw_le_b3 : cPe * wMax ≤ b3 :=
    le_trans hcpw_le_cPeBar0 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hcpw_le_b4 : cPe * wMax ≤ b4 :=
    le_trans hcpw_le_cPeBar0 (le_trans (min_le_right _ _) (min_le_right _ _))
  let dBar := canonicalDisturbanceBound A_K wMax
  let x_d := fun k ↦ xHat_d k + cumulatedDisturbance A_K w_d k
  have hd_canon : IsDisturbanceBound A_K wMax dBar := isDisturbanceBound_canonical A_K wMax
  obtain ⟨nu0, hnu0_zero, hnu0_norm⟩ := hGamma_spec.2 x_t
  let nuExt0 : ℕ → m → ℝ := fun i ↦ if hi : i < dim then nu0 ⟨i, hi⟩ else 0
  let xPlan0 : Fin (L + 1) → n → ℝ := fun k ↦ openLoopPredictedState A_K B x_t nuExt0 k.1
  let nuPlan0 : Fin L → m → ℝ := fun k ↦ nuExt0 k.1
  let rhs0 : (Fin L × m) ⊕ n → ℝ := Sum.elim (fun p : Fin L × m ↦ nuPlan0 p.1 p.2) x_t
  let alpha0 : Fin M_cols → ℝ := (hankelInputUndistState nu_d xHat_d L N).pinv *ᵥ rhs0
  let sigma0 : Fin (L + 1) → n → ℝ := fun k i ↦
    (Matrix.colBlockHankel x_d (L + 1) M_cols *ᵥ alpha0) (k, i) - xPlan0 k i
  let z0 : DecisionSF n m L M_cols := (alpha0, sigma0, nuPlan0, xPlan0)
  have hnu0_l1 : (∑ k : Fin L, ∑ r : m, |nuPlan0 k r|) ≤ Gamma * ‖x_t‖ := by
    have h1 : (∑ k : Fin L, ∑ r : m, |nuPlan0 k r|) = ∑ j : Fin dim, ∑ r : m, |nu0 j r| := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin L ↦ k.1 < dim)]
      have hzero : (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ ¬ k.1 < dim),
          ∑ r : m, |nuPlan0 k r|) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun r _ ↦ ?_
        have hge := (Finset.mem_filter.mp hk).2
        simp [nuPlan0, nuExt0, hge]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun k hk ↦ (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin dim))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k₁ _ k₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin dim → ℕ) h)
      · intro j _
        refine ⟨⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩
      · intro k hk
        have hlt := (Finset.mem_filter.mp hk).2
        simp [nuPlan0, nuExt0, hlt]
    rw [h1]
    exact hnu0_norm
  have hx0_norm : ∀ k : Fin (L + 1), ‖xPlan0 k‖ ≤ C_db_x * ‖x_t‖ := by
    intro k
    have h1 := openLoopPredictedState_norm_le A_K B x_t nuExt0 k.1 rhoMax bMax
      (fun j hj ↦ Finset.single_le_sum (fun r _ ↦ hrho_nn r)
        (Finset.mem_range.mpr (by omega)))
      (by dsimp [bMax]; linarith) hrhoMax_nn hbMax_pos.le
    have hsum_le : (∑ i ∈ Finset.range k.1, ∑ r : m, |nuExt0 i r|) ≤ Gamma * ‖x_t‖ := by
      have : (∑ i ∈ Finset.range k.1, ∑ r : m, |nuExt0 i r|) ≤
          ∑ k' : Fin L, ∑ r : m, |nuPlan0 k' r| := by
        by_cases hkL : k.1 ≤ L
        · calc
            (∑ i ∈ Finset.range k.1, ∑ r : m, |nuExt0 i r|)
                ≤ ∑ i ∈ Finset.range L, ∑ r : m, |nuExt0 i r| :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkL)
                    fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
            _ = ∑ k' : Fin L, ∑ r : m, |nuPlan0 k' r| := by
                  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ ∑ r : m, |nuExt0 i r|)]
        · omega
      exact le_trans this hnu0_l1
    dsimp only [xPlan0, C_db_x]
    calc
      ‖openLoopPredictedState A_K B x_t nuExt0 k.1‖
          ≤ rhoMax * ‖x_t‖ +
              rhoMax * bMax * (∑ i ∈ Finset.range k.1, ∑ r : m, |nuExt0 i r|) := h1
      _ ≤ rhoMax * ‖x_t‖ + rhoMax * bMax * (Gamma * ‖x_t‖) :=
            add_le_add_right
              (mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hrhoMax_nn hbMax_pos.le)) _
      _ = rhoMax * (1 + bMax * Gamma) * ‖x_t‖ := by ring
  have ha0_l1 : (∑ j : Fin M_cols, |alpha0 j|) ≤ C_db_alpha * ‖x_t‖ := by
    have hcol := Matrix.sum_norm_mulVec_le_maxColL1Norm_mul
      (hankelInputUndistState nu_d xHat_d L N).pinv rhs0
    have hrhs : (∑ q : (Fin L × m) ⊕ n, |rhs0 q|) ≤ (Gamma + (dim : ℝ)) * ‖x_t‖ := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      have hx_l1 : (∑ i : n, |x_t i|) ≤ (dim : ℝ) * ‖x_t‖ := by
        have h1 : (∑ i : n, |x_t i|) ≤ ∑ _i : n, ‖x_t‖ :=
          Finset.sum_le_sum fun i _ ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm x_t i
        simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h1
      dsimp only [rhs0, Sum.elim_inl, Sum.elim_inr]
      linarith only [hx_l1, hnu0_l1]
    have hC_ge : 1 ≤ C_db_x := by
      have hrho1 : 1 ≤ rhoMax := by
        have h0 := Finset.single_le_sum (fun k _ ↦ hrho_nn k)
          (Finset.mem_range.mpr (Nat.succ_pos L))
        let i₀ : n := Classical.choice (Fintype.card_pos_iff.mp hdim)
        have hr0 : 1 ≤ rhoA 0 := by
          dsimp [rhoA]
          rw [canonicalPowerBound_def, pow_zero]
          refine le_trans ?_ (Matrix.rowL1Norm_le_maxRowL1Norm (1 : Matrix n n ℝ) i₀)
          rw [Matrix.rowL1Norm_def, Finset.sum_eq_single i₀]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro hi; exact absurd (Finset.mem_univ _) hi
        linarith only [h0, hr0]
      have hprod_nn : 0 ≤ rhoMax * (bMax * Gamma) :=
        mul_nonneg hrhoMax_nn (mul_nonneg hbMax_pos.le hGamma_pos.le)
      dsimp [C_db_x]
      linarith only [hrho1, hprod_nn]
    dsimp only [alpha0, C_db_alpha]
    calc
      (∑ j : Fin M_cols, |((hankelInputUndistState nu_d xHat_d L N).pinv *ᵥ rhs0) j|)
          ≤ cPe * (∑ q : (Fin L × m) ⊕ n, |rhs0 q|) := hcol
      _ ≤ cPe * ((Gamma + (dim : ℝ)) * ‖x_t‖) :=
          mul_le_mul_of_nonneg_left hrhs hcPe_pos.le
      _ ≤ cPe * ((Gamma + (dim : ℝ) * C_db_x) * ‖x_t‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (add_le_add_right (le_mul_of_one_le_right (Nat.cast_nonneg _) hC_ge) Gamma)
              (norm_nonneg x_t))
            hcPe_pos.le
      _ = cPe * (Gamma + (dim : ℝ) * C_db_x) * ‖x_t‖ := by ring
  have hpinv0 : hankelInputUndistState nu_d xHat_d L N *ᵥ alpha0 = rhs0 := by
    have hmul := hankelInputUndistState_mul_pinv
      ((Matrix.isControllable_add_mul_iff K).mpr hAB) hL1 (by omega)
      (fun k hk ↦ hxHat_d k (by omega)) hPE_L
    dsimp only [alpha0]
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hxHat0_hankel : ∀ k : Fin (L + 1),
      (fun i : n ↦ (Matrix.colBlockHankel xHat_d (L + 1) M_cols *ᵥ alpha0) (k, i)) = xPlan0 k := by
    intro k
    induction k using Fin.inductionOn with
    | zero =>
      ext i
      have hi := congrFun hpinv0 (Sum.inr i)
      simp only [hankelInputUndistState_def, rhs0, Sum.elim_inr, mulVec, dotProduct,
        Matrix.colBlockHankel_apply, xPlan0] at hi ⊢
      simpa using hi
    | @succ k ih =>
      ext i
      have hnu_k : ∀ r : m,
          (Matrix.colBlockHankel nu_d L M_cols *ᵥ alpha0) (k, r) = nuPlan0 k r := by
        intro r
        have hr := congrFun hpinv0 (Sum.inl (k, r))
        simpa [hankelInputUndistState_def, rhs0] using hr
      have hstep : (Matrix.colBlockHankel xHat_d (L + 1) M_cols *ᵥ alpha0) (k.succ, i) =
          ∑ j : Fin M_cols, (A_K *ᵥ xHat_d (k.1 + j.1) + B *ᵥ nu_d (k.1 + j.1)) i * alpha0 j := by
        simp only [Matrix.colBlockHankel_mulVec_apply, Fin.val_succ]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hidx : k.1 + 1 + j.1 = k.1 + j.1 + 1 := by omega
        have hj_lt : j.1 < N + 1 - L := j.2
        have hk_lt : k.1 < L := k.2
        rw [hidx, hxHat_d (k.1 + j.1) (by omega)]
      simp only [Matrix.colBlockHankel_mulVec_apply] at hstep ih ⊢
      rw [hstep]
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      have hA_term :
          (∑ x : Fin M_cols, (A_K *ᵥ xHat_d (k.1 + x.1)) i * alpha0 x) =
          (A_K *ᵥ xPlan0 k.castSucc) i := by
        simp only [mulVec, dotProduct, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
        have ih_i := congrFun ih x_1
        simp only [Fin.val_castSucc] at ih_i
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, ih_i]
      have hB_term :
          (∑ x : Fin M_cols, (B *ᵥ nu_d (k.1 + x.1)) i * alpha0 x) =
          (B *ᵥ nuPlan0 k) i := by
        simp only [mulVec, dotProduct, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
        have hnu_i := hnu_k x_1
        simp only [Matrix.colBlockHankel_mulVec_apply] at hnu_i
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, hnu_i]
      rw [hA_term, hB_term]
      dsimp only [xPlan0]
      rw [Fin.val_succ, openLoopPredictedState_succ, Pi.add_apply]
      rfl
  have hsig0_norm : ∀ k : Fin (L + 1), ‖sigma0 k‖ ≤ C_db_sigma * wMax * ‖x_t‖ := by
    intro k
    have hsplit : sigma0 k =
        fun i : n ↦
          (Matrix.colBlockHankel (cumulatedDisturbance A_K w_d) (L + 1) M_cols *ᵥ alpha0)
            (k, i) := by
      ext i
      have hx := congrFun (hxHat0_hankel k) i
      simp only [sigma0, Matrix.colBlockHankel_mulVec_apply, x_d, Pi.add_apply, add_mul,
        Finset.sum_add_distrib] at hx ⊢
      linarith only [hx]
    have hsig_nn : 0 ≤ C_db_sigma * wMax * ‖x_t‖ :=
      mul_nonneg (mul_nonneg hCdbs_nn hwMax_pos.le) (norm_nonneg x_t)
    rw [hsplit, pi_norm_le_iff_of_nonneg hsig_nn]
    intro i
    simp only [Matrix.colBlockHankel_mulVec_apply, Real.norm_eq_abs]
    calc
      |∑ j : Fin M_cols, cumulatedDisturbance A_K w_d (k.1 + j.1) i * alpha0 j|
          ≤ ∑ j : Fin M_cols, |cumulatedDisturbance A_K w_d (k.1 + j.1) i * alpha0 j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin M_cols, |cumulatedDisturbance A_K w_d (k.1 + j.1) i| * |alpha0 j| :=
            Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : Fin M_cols, dBar N * |alpha0 j| := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have hk1 : k.1 ≤ L := Nat.lt_succ_iff.mp k.2
            have hj2 : j.1 + L < N + 1 := Nat.lt_sub_iff_add_lt.mp j.2
            have hkj : k.1 + j.1 ≤ N := by omega
            have hd_le := norm_cumulatedDisturbance_le_of_le hd_canon hwMax_pos.le hkj
              fun r hr ↦ hw_d r (by omega)
            have hcoord : |cumulatedDisturbance A_K w_d (k.1 + j.1) i| ≤
                ‖cumulatedDisturbance A_K w_d (k.1 + j.1)‖ := by
              simpa [Real.norm_eq_abs] using
                norm_le_pi_norm (cumulatedDisturbance A_K w_d (k.1 + j.1)) i
            exact le_trans hcoord hd_le
      _ = dBar N * (∑ j : Fin M_cols, |alpha0 j|) := (Finset.mul_sum _ _ _).symm
      _ ≤ (dN * wMax) * (C_db_alpha * ‖x_t‖) := by
            have hdN_eq : dBar N = dN * wMax := canonicalDisturbanceBound_eq_mul_wMax A_K wMax N
            rw [hdN_eq]
            exact mul_le_mul_of_nonneg_left ha0_l1 (mul_nonneg (hdUnit_nn N) hwMax_pos.le)
      _ = C_db_sigma * wMax * ‖x_t‖ := by dsimp [C_db_sigma]; ring
  have hsig_k : ‖z0.2.1‖ ≤ C_db_sigma * ‖x_t‖ := by
    have hnn : 0 ≤ C_db_sigma * ‖x_t‖ := mul_nonneg hCdbs_nn (norm_nonneg x_t)
    rw [pi_norm_le_iff_of_nonneg hnn]
    intro r
    calc
      ‖z0.2.1 r‖ ≤ C_db_sigma * wMax * ‖x_t‖ := hsig0_norm r
      _ = (C_db_sigma * ‖x_t‖) * wMax := by ring
      _ ≤ C_db_sigma * ‖x_t‖ := mul_le_of_le_one_right hnn hwMax_le_1
  have hz0_feas :
      z0 ∈ feasibleSetSF nu_d x_d K N L hdim rhoA dBar cPe Gamma xMax uMax kBar x_t := by
    have hnu_nn : 0 ≤ ∑ j : Fin L, ∑ r : m, |z0.2.2.1 j r| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have ha_nn : 0 ≤ ∑ j : Fin M_cols, |z0.1 j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hsig_norm_nn : 0 ≤ ‖z0.2.1‖ := norm_nonneg _
    have hk_lt_prod : ∀ k : Fin L, k.1 < (L + 1) * dim := fun k ↦
      lt_of_lt_of_le (Nat.lt_succ_of_lt k.2) (Nat.le_mul_of_pos_right (L + 1) hdim)
    have hdBar_eq : dBar = fun j ↦ dUnit j * wMax :=
      funext fun j ↦ canonicalDisturbanceBound_eq_mul_wMax A_K wMax j
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k r
      have hr := congrFun hpinv0 (Sum.inl (k, r))
      simpa [z0, hankelInputUndistState_def, rhs0] using hr
    · intro k i
      dsimp [z0, sigma0]
      ring
    · simp [z0, xPlan0]
    · dsimp [z0, xPlan0]
      have hL_eq : L = dim + (L - dim) := (Nat.add_sub_of_le (by omega)).symm
      rw [hL_eq, openLoopPredictedState_eq_controlTrajectory]
      have hzero_after : ∀ s : ℕ, A_K.controlTrajectory B x_t nuExt0 (dim + s) = 0 := by
        intro s
        induction s with
        | zero =>
          simpa [openLoopPredictedState_eq_controlTrajectory] using hnu0_zero
        | succ s ihs =>
          rw [Nat.add_succ, Matrix.controlTrajectory_succ, ihs,
            show nuExt0 (dim + s) = 0 by simp [nuExt0], mulVec_zero, mulVec_zero, add_zero]
      exact hzero_after (L - dim)
    · intro k
      obtain ⟨h1, h2, h3, h4, _, _, _, _⟩ := htight_bnd wMax cPe hwMax_pos.le hwMax_le_1
        hcPe_pos.le hcpw_le_1 k.1 (hk_lt_prod k)
      rw [hdBar_eq]
      have haU_le : aU dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k.1 ≤ AU :=
        le_trans h1 (mul_le_of_le_one_right hAU hcpw_le_1)
      have haA_le : aAlpha dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k.1 ≤ AA :=
        le_trans h2 (mul_le_of_le_one_right hAA hwMax_le_1)
      have hx_k : ‖z0.2.2.2 k.castSucc‖ ≤ C_db_x * ‖x_t‖ := hx0_norm k.castSucc
      have htU : aU dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k.1 *
          (∑ j : Fin L, ∑ r : m, |z0.2.2.1 j r|) ≤ AU * (Gamma * ‖x_t‖) :=
        mul_le_mul haU_le hnu0_l1 hnu_nn hAU
      have htA : aAlpha dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k.1 *
          (∑ j : Fin M_cols, |z0.1 j|) ≤ AA * (C_db_alpha * ‖x_t‖) :=
        mul_le_mul haA_le ha0_l1 ha_nn hAA
      have htS : aSigma dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k.1 * ‖z0.2.1‖ ≤
          AS * (C_db_sigma * ‖x_t‖) :=
        mul_le_mul h3 hsig_k hsig_norm_nn hAS
      have hLHS : ‖z0.2.2.2 k.castSucc‖ +
          aU dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k.1 *
            (∑ j : Fin L, ∑ r : m, |z0.2.2.1 j r|) +
          aAlpha dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k.1 *
            (∑ j : Fin M_cols, |z0.1 j|) +
          aSigma dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k.1 * ‖z0.2.1‖ +
          aC dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax k.1 ≤
          dbSlackX * ‖x_t‖ + AC * (wMax + cPe * wMax) := by
        dsimp [dbSlackX]
        have : (C_db_x + AU * Gamma + AA * C_db_alpha + AS * C_db_sigma) * ‖x_t‖ =
            C_db_x * ‖x_t‖ + AU * (Gamma * ‖x_t‖) + AA * (C_db_alpha * ‖x_t‖) +
              AS * (C_db_sigma * ‖x_t‖) := by ring
        linarith only [hx_k, htU, htA, htS, h4, this]
      have hxt_b : dbSlackX * ‖x_t‖ ≤ xMax / 2 := by
        have h1' : ‖x_t‖ ≤ xMax / (2 * dbSlackX) := le_trans hxt_r0 (min_le_left _ _)
        have h2' := (le_div_iff₀ (by positivity)).mp h1'
        linarith only [h2']
      have hAC_b : AC * (wMax + cPe * wMax) ≤ xMax / 2 := by
        have h1' : wMax * (4 * (AC + 1)) ≤ xMax := (le_div_iff₀ (by positivity)).mp hwMax_le_b3
        have h2' : cPe * wMax * (4 * (AC + 1)) ≤ xMax :=
          (le_div_iff₀ (by positivity)).mp hcpw_le_b3
        have hcpw_nn : 0 ≤ cPe * wMax := mul_nonneg hcPe_pos.le hwMax_pos.le
        have heq : wMax * (4 * (AC + 1)) + cPe * wMax * (4 * (AC + 1)) =
            4 * (wMax + cPe * wMax) + 4 * AC * (wMax + cPe * wMax) := by ring
        linarith only [h1', h2', heq, hwMax_pos, hcpw_nn]
      linarith only [hLHS, hxt_b, hAC_b]
    · intro k
      obtain ⟨_, _, _, _, h5, h6, h7, h8⟩ := htight_bnd wMax cPe hwMax_pos.le hwMax_le_1
        hcPe_pos.le hcpw_le_1 k.1 (hk_lt_prod k)
      rw [hdBar_eq]
      have hbU_le : bU dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k.1 ≤ BU :=
        le_trans h5 (mul_le_of_le_one_right hBU hcpw_le_1)
      have hbA_le :
          bAlpha dim N L hdim rhoA (fun j ↦ dUnit j * wMax) cPe Gamma xMax kBar k.1 ≤ BA :=
        le_trans h6 (mul_le_of_le_one_right hBA hwMax_le_1)
      have hnu_k : ‖z0.2.2.1 k‖ ≤ Gamma * ‖x_t‖ := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hGamma_pos.le (norm_nonneg x_t))]
        intro r
        have h1 : |nuPlan0 k r| ≤ ∑ r' : m, |nuPlan0 k r'| :=
          Finset.single_le_sum (f := fun r' ↦ |nuPlan0 k r'|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ r)
        have h2 : (∑ r' : m, |nuPlan0 k r'|) ≤ ∑ j : Fin L, ∑ r' : m, |nuPlan0 j r'| :=
          Finset.single_le_sum (f := fun j ↦ ∑ r' : m, |nuPlan0 j r'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
        simpa [Real.norm_eq_abs, z0] using le_trans h1 (le_trans h2 hnu0_l1)
      have hKx_k : ‖K *ᵥ z0.2.2.2 k.castSucc‖ ≤ kBar * (C_db_x * ‖x_t‖) :=
        le_trans (Matrix.norm_mulVec_le_maxRowL1Norm_mul K _)
          (mul_le_mul hkBar (hx0_norm k.castSucc) (norm_nonneg _) hkBar_nn)
      rw [← hdBar_eq] at h5 h6 h7 h8 hbU_le hbA_le
      have htU : bU dim N L hdim rhoA dBar cPe Gamma xMax kBar k.1 *
          (∑ j : Fin L, ∑ r : m, |z0.2.2.1 j r|) ≤ BU * (Gamma * ‖x_t‖) :=
        mul_le_mul hbU_le hnu0_l1 hnu_nn hBU
      have htA : bAlpha dim N L hdim rhoA dBar cPe Gamma xMax kBar k.1 *
          (∑ j : Fin M_cols, |z0.1 j|) ≤ BA * (C_db_alpha * ‖x_t‖) :=
        mul_le_mul hbA_le ha0_l1 ha_nn hBA
      have htS : bSigma dim N L hdim rhoA dBar cPe Gamma xMax kBar k.1 * ‖z0.2.1‖ ≤
          BS * (C_db_sigma * ‖x_t‖) :=
        mul_le_mul h7 hsig_k hsig_norm_nn hBS
      have hLHS : ‖z0.2.2.1 k‖ +
          bU dim N L hdim rhoA dBar cPe Gamma xMax kBar k.1 *
            (∑ j : Fin L, ∑ r : m, |z0.2.2.1 j r|) +
          bAlpha dim N L hdim rhoA dBar cPe Gamma xMax kBar k.1 *
            (∑ j : Fin M_cols, |z0.1 j|) +
          bSigma dim N L hdim rhoA dBar cPe Gamma xMax kBar k.1 * ‖z0.2.1‖ +
          bC dim N L hdim rhoA dBar cPe Gamma xMax kBar k.1 +
          ‖K *ᵥ z0.2.2.2 k.castSucc‖ ≤
          dbSlackU * ‖x_t‖ + BC * (wMax + cPe * wMax) := by
        dsimp [dbSlackU]
        have : (Gamma + BU * Gamma + BA * C_db_alpha + BS * C_db_sigma + kBar * C_db_x) * ‖x_t‖ =
            Gamma * ‖x_t‖ + BU * (Gamma * ‖x_t‖) + BA * (C_db_alpha * ‖x_t‖) +
              BS * (C_db_sigma * ‖x_t‖) + kBar * (C_db_x * ‖x_t‖) := by ring
        linarith only [hnu_k, htU, htA, htS, h8, hKx_k, this]
      have hxt_b : dbSlackU * ‖x_t‖ ≤ uMax / 2 := by
        have h1' : ‖x_t‖ ≤ uMax / (2 * dbSlackU) := le_trans hxt_r0 (min_le_right _ _)
        have h2' := (le_div_iff₀ (by positivity)).mp h1'
        linarith only [h2']
      have hBC_b : BC * (wMax + cPe * wMax) ≤ uMax / 2 := by
        have h1' : wMax * (4 * (BC + 1)) ≤ uMax := (le_div_iff₀ (by positivity)).mp hwMax_le_b4
        have h2' : cPe * wMax * (4 * (BC + 1)) ≤ uMax :=
          (le_div_iff₀ (by positivity)).mp hcpw_le_b4
        have hcpw_nn : 0 ≤ cPe * wMax := mul_nonneg hcPe_pos.le hwMax_pos.le
        have heq : wMax * (4 * (BC + 1)) + cPe * wMax * (4 * (BC + 1)) =
            4 * (wMax + cPe * wMax) + 4 * BC * (wMax + cPe * wMax) := by ring
        linarith only [h1', h2', heq, hwMax_pos, hcpw_nn]
      rw [hdBar_eq] at hLHS
      linarith only [hLHS, hxt_b, hBC_b]
  refine ⟨⟨z0, hz0_feas⟩, ?_⟩
  have hJ_le : optimalValueSF Q R lamAlpha lamSigma wMax nu_d x_d K N L hdim rhoA dBar
      cPe Gamma xMax uMax kBar x_t ≤ objectiveSF Q R lamAlpha lamSigma wMax z0 := by
    have hbdd : BddBelow (objectiveSF Q R lamAlpha lamSigma wMax ''
        feasibleSetSF nu_d x_d K N L hdim rhoA dBar cPe Gamma xMax uMax kBar x_t) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨z', _, rfl⟩
      exact objectiveSF_nonneg hQ hR (by linarith) (by linarith) hwMax_pos z'
    exact csInf_le hbdd ⟨z0, hz0_feas, rfl⟩
  have hobj0 : objectiveSF Q R lamAlpha lamSigma wMax z0 ≤ C_upper * ‖x_t‖ ^ 2 := by
    simp only [objectiveSF_def, stageCostSF_def]
    have hstage0 : (∑ k : Fin L,
        (z0.2.2.1 k ⬝ᵥ (R *ᵥ z0.2.2.1 k) + z0.2.2.2 k.castSucc ⬝ᵥ (Q *ᵥ z0.2.2.2 k.castSucc))) ≤
        C_stage_db * ‖x_t‖ ^ 2 := by
      calc
        (∑ k : Fin L,
            (z0.2.2.1 k ⬝ᵥ (R *ᵥ z0.2.2.1 k) +
              z0.2.2.2 k.castSucc ⬝ᵥ (Q *ᵥ z0.2.2.2 k.castSucc)))
            ≤ ∑ _k : Fin L, ((Fintype.card m : ℝ) ^ 2 * CR * Gamma ^ 2 +
                (dim : ℝ) ^ 2 * CQ * C_db_x ^ 2) * ‖x_t‖ ^ 2 := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hnu_k : ‖z0.2.2.1 k‖ ≤ Gamma * ‖x_t‖ := by
                rw [pi_norm_le_iff_of_nonneg (mul_nonneg hGamma_pos.le (norm_nonneg x_t))]
                intro r
                have h1 : |nuPlan0 k r| ≤ ∑ r' : m, |nuPlan0 k r'| :=
                  Finset.single_le_sum (f := fun r' : m ↦ |nuPlan0 k r'|)
                    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
                have h2 : (∑ r' : m, |nuPlan0 k r'|) ≤ ∑ j : Fin L, ∑ r' : m, |nuPlan0 j r'| :=
                  Finset.single_le_sum (f := fun j : Fin L ↦ ∑ r' : m, |nuPlan0 j r'|)
                    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
                simpa [Real.norm_eq_abs, z0] using le_trans h1 (le_trans h2 hnu0_l1)
              have hR_k := quad_le_of_entry_bound R CR hCR_entry hCR_nn (z0.2.2.1 k)
              have hQ_k := quad_le_of_entry_bound Q CQ hCQ_entry hCQ_nn (z0.2.2.2 k.castSucc)
              have hR_b : ‖z0.2.2.1 k‖ ^ 2 ≤ (Gamma * ‖x_t‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hnu_k 2
              have hQ_b : ‖z0.2.2.2 k.castSucc‖ ^ 2 ≤ (C_db_x * ‖x_t‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (hx0_norm k.castSucc) 2
              have hR_term : z0.2.2.1 k ⬝ᵥ (R *ᵥ z0.2.2.1 k) ≤
                  (Fintype.card m : ℝ) ^ 2 * CR * Gamma ^ 2 * ‖x_t‖ ^ 2 := by
                calc
                  z0.2.2.1 k ⬝ᵥ (R *ᵥ z0.2.2.1 k)
                      ≤ (Fintype.card m : ℝ) ^ 2 * CR * ‖z0.2.2.1 k‖ ^ 2 := hR_k
                  _ ≤ (Fintype.card m : ℝ) ^ 2 * CR * (Gamma * ‖x_t‖) ^ 2 :=
                        mul_le_mul_of_nonneg_left hR_b (by positivity)
                  _ = (Fintype.card m : ℝ) ^ 2 * CR * Gamma ^ 2 * ‖x_t‖ ^ 2 := by ring
              have hQ_term : z0.2.2.2 k.castSucc ⬝ᵥ (Q *ᵥ z0.2.2.2 k.castSucc) ≤
                  (dim : ℝ) ^ 2 * CQ * C_db_x ^ 2 * ‖x_t‖ ^ 2 := by
                calc
                  z0.2.2.2 k.castSucc ⬝ᵥ (Q *ᵥ z0.2.2.2 k.castSucc)
                      ≤ (dim : ℝ) ^ 2 * CQ * ‖z0.2.2.2 k.castSucc‖ ^ 2 := hQ_k
                  _ ≤ (dim : ℝ) ^ 2 * CQ * (C_db_x * ‖x_t‖) ^ 2 :=
                        mul_le_mul_of_nonneg_left hQ_b (by positivity)
                  _ = (dim : ℝ) ^ 2 * CQ * C_db_x ^ 2 * ‖x_t‖ ^ 2 := by ring
              have hsum_eq :
                  ((Fintype.card m : ℝ) ^ 2 * CR * Gamma ^ 2 +
                    (dim : ℝ) ^ 2 * CQ * C_db_x ^ 2) * ‖x_t‖ ^ 2 =
                  (Fintype.card m : ℝ) ^ 2 * CR * Gamma ^ 2 * ‖x_t‖ ^ 2 +
                    (dim : ℝ) ^ 2 * CQ * C_db_x ^ 2 * ‖x_t‖ ^ 2 := by ring
              linarith only [hR_term, hQ_term, hsum_eq]
        _ = C_stage_db * ‖x_t‖ ^ 2 := by
              simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C_stage_db, mul_assoc]
    have ha_sq0 : (∑ j : Fin M_cols, (alpha0 j) ^ 2) ≤ (C_db_alpha * ‖x_t‖) ^ 2 := by
      calc
        (∑ j : Fin M_cols, (alpha0 j) ^ 2)
            ≤ (∑ j : Fin M_cols, |alpha0 j|) ^ 2 := by
              have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
                (f := fun j : Fin M_cols ↦ |alpha0 j|) (fun _ _ ↦ abs_nonneg _)
              simpa [sq_abs] using h
        _ ≤ (C_db_alpha * ‖x_t‖) ^ 2 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ha0_l1 2
    have hs_sq0 : (∑ k : Fin (L + 1), ∑ i : n, (sigma0 k i) ^ 2) ≤
        ((L + 1) * dim : ℝ) * (C_db_sigma * wMax * ‖x_t‖) ^ 2 := by
      calc
        (∑ k : Fin (L + 1), ∑ i : n, (sigma0 k i) ^ 2)
            ≤ ∑ _k : Fin (L + 1), ∑ _i : n, (C_db_sigma * wMax * ‖x_t‖) ^ 2 := by
              refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
              have hi : |sigma0 k i| ≤ C_db_sigma * wMax * ‖x_t‖ :=
                le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (sigma0 k) i)
                  (hsig0_norm k)
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hi 2
        _ = ((L + 1) * dim : ℝ) * (C_db_sigma * wMax * ‖x_t‖) ^ 2 := by
              simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, dim]
              ring
    have hreg_a : lamAlpha * wMax * (∑ j : Fin M_cols, (alpha0 j) ^ 2) ≤
        2 * C_db_alpha ^ 2 * ‖x_t‖ ^ 2 := by
      have hla_nn : 0 ≤ lamAlpha := by linarith only [hlaMin]
      calc
        lamAlpha * wMax * (∑ j : Fin M_cols, (alpha0 j) ^ 2)
            ≤ (2 * 1) * (C_db_alpha * ‖x_t‖) ^ 2 :=
              mul_le_mul (mul_le_mul hlaMax hwMax_le_1 hwMax_pos.le (by norm_num))
                ha_sq0 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)
        _ = 2 * C_db_alpha ^ 2 * ‖x_t‖ ^ 2 := by ring
    have hreg_s : (lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (sigma0 k i) ^ 2) ≤
        2 * ((L + 1) * dim : ℝ) * C_db_sigma ^ 2 * ‖x_t‖ ^ 2 := by
      have hls_nn : 0 ≤ lamSigma := by linarith only [hlsMin]
      have h1 : (lamSigma / wMax) * (((L + 1) * dim : ℝ) * (C_db_sigma * wMax * ‖x_t‖) ^ 2) =
          (lamSigma * wMax) * (((L + 1) * dim : ℝ) * C_db_sigma ^ 2 * ‖x_t‖ ^ 2) := by
        field_simp [hwMax_pos.ne']
      have h2 : (lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (sigma0 k i) ^ 2) ≤
          (lamSigma / wMax) * (((L + 1) * dim : ℝ) * (C_db_sigma * wMax * ‖x_t‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hs_sq0 (div_nonneg hls_nn hwMax_pos.le)
      have h3 : (lamSigma * wMax) * (((L + 1) * dim : ℝ) * C_db_sigma ^ 2 * ‖x_t‖ ^ 2) ≤
          (2 * 1) * (((L + 1) * dim : ℝ) * C_db_sigma ^ 2 * ‖x_t‖ ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hlsMax hwMax_le_1 hwMax_pos.le (by norm_num)) (by positivity)
      linarith only [h1, h2, h3]
    have hxt_sq_nn : 0 ≤ ‖x_t‖ ^ 2 := sq_nonneg ‖x_t‖
    dsimp [z0, C_upper, C_reg_db]
    have hsum_upper :
        (C_stage_db + (2 * C_db_alpha ^ 2 + 2 * ((L + 1) * dim : ℝ) * C_db_sigma ^ 2) + 1) *
          ‖x_t‖ ^ 2 =
        C_stage_db * ‖x_t‖ ^ 2 + 2 * C_db_alpha ^ 2 * ‖x_t‖ ^ 2 +
          2 * ((L + 1) * dim : ℝ) * C_db_sigma ^ 2 * ‖x_t‖ ^ 2 + ‖x_t‖ ^ 2 := by ring
    linarith only [hstage0, hreg_a, hreg_s, hxt_sq_nn, hsum_upper]
  exact le_trans hJ_le hobj0

end Theorem1Helpers

end Papers.arxiv_2203_07055
