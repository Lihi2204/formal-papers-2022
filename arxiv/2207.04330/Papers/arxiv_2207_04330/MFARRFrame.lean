module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelkamal Bhuyan, Sharayu Moharir, Gauri
   Joshi, "Multi-Model Federated Learning with Provable Guarantees", arXiv:2207.04330 (v6),
   https://arxiv.org/abs/2207.04330. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04330.MFARRLemmas

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# MFA-RR Frame Displacement, Drift Bound (Lemma 3), and Noise Bound (Lemma 4)

Coordinate-splitting independence over `RRFrameOutcome`, within-frame sub-round expected
displacement (`eqn48`/`eqn107`), expected client drift bound (Lemma 3, `eqn85`–`eqn111`), and
expected mini-batch stochastic noise bounds (Lemma 4, `eqn112`–`eqn117`, including the max-variance
form matching `thm2`) for Bhuyan, Moharir, and Joshi (`arXiv:2207.04330v6`, Section 4 and
Appendix A.3), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_04330.rrFrame_subround_disp_le`:
  within-frame sub-round displacement bound (`eqn48`/`eqn107`).
* `Papers.arxiv_2207_04330.lemma3_drift_bound`:
  expected client drift bound over one MFA-RR frame (`lemma3`).
* `Papers.arxiv_2207_04330.lemma4_noise_bound`,
  `Papers.arxiv_2207_04330.lemma4_noise_bound_max`:
  expected mini-batch stochastic noise bounds over one MFA-RR frame (`lemma4`).

## Source correspondence

* `samplepaper.tex` (`arXiv:2207.04330v6`), Section 4 (`thm2`) and Appendix A.3 (`lemma3`,
  `lemma4`, `eqn48`, `eqn85`–`eqn117`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2207_04330

/-! ### Frame outcome coordinate splitting and sub-round displacement -/

section Lemma3

private def castMiniBatch {calN a b : ℕ} (h : a = b) (B : MiniBatch calN a) :
    MiniBatch calN b :=
  ⟨B.1, h ▸ B.2⟩

private abbrev RRFrameRest (M K calN E : ℕ) (sFrame : Fin M → ℕ) (i : Fin M)
    (k : Fin (M * K)) (q : Fin E) : Type :=
  Equiv.Perm (Fin (M * K)) ×
    ((j : { j : Fin M // j ≠ i }) → Fin (M * K) → Fin E → MiniBatch calN (sFrame j.1)) ×
    ({ k' : Fin (M * K) // k' ≠ k } → Fin E → MiniBatch calN (sFrame i)) ×
    ({ p : Fin E // p ≠ q } → MiniBatch calN (sFrame i))

private def rrFrameSplitEquiv {M K calN E : ℕ} (sFrame : Fin M → ℕ) (i : Fin M)
    (k : Fin (M * K)) (q : Fin E) :
    RRFrameOutcome M K calN E sFrame ≃
      MiniBatch calN (sFrame i) × RRFrameRest M K calN E sFrame i k q where
  toFun f :=
    (f.batches i k q,
      (f.perm,
        (fun j ↦ f.batches j.1),
        (fun k' ↦ f.batches i k'.1),
        (fun p ↦ f.batches i k p.1)))
  invFun x :=
    ⟨x.2.1, fun j k' p ↦
      if hj : j = i then
        castMiniBatch (congrArg sFrame hj.symm)
          (if hk : k' = k then
            if hp : p = q then x.1 else x.2.2.2.2 ⟨p, hp⟩
          else x.2.2.2.1 ⟨k', hk⟩ p)
      else x.2.2.1 ⟨j, hj⟩ k' p⟩
  left_inv f := by
    refine RRFrameOutcome.ext rfl ?_
    funext j k' p
    by_cases hj : j = i
    · subst hj
      by_cases hk : k' = k
      · subst hk
        by_cases hp : p = q
        · subst hp
          simp [castMiniBatch]
        · simp [castMiniBatch, hp]
      · simp [castMiniBatch, hk]
    · simp [hj]
  right_inv x := by
    rcases x with ⟨B, σ, rJ, rK, rP⟩
    refine Prod.ext ?_ ?_
    · simp [castMiniBatch]
    · refine Prod.ext rfl ?_
      refine Prod.ext ?_ ?_
      · funext j k' p
        simp [j.2]
      · refine Prod.ext ?_ ?_
        · funext k' p
          simp [castMiniBatch, k'.2]
        · funext p
          simp [castMiniBatch, p.2]

private theorem mfaRRSubroundSeq_congr_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (αVal : ℝ) (f₁ f₂ : RRFrameOutcome M K calN E sFrame) (wInit : Fin M → H)
    (hperm : f₁.perm = f₂.perm) :
    ∀ r : ℕ, (∀ i : Fin M, i.1 < r → f₁.batches i = f₂.batches i) →
      mfaRRSubroundSeq gradSample αVal f₁ wInit r =
        mfaRRSubroundSeq gradSample αVal f₂ wInit r
  | 0, _ => by
      rw [mfaRRSubroundSeq_zero, mfaRRSubroundSeq_zero]
  | r + 1, hb => by
      have ih := mfaRRSubroundSeq_congr_lt gradSample αVal f₁ f₂ wInit hperm r
        fun i hi ↦ hb i (Nat.lt_succ_of_lt hi)
      by_cases hr : r < M
      · funext m
        rw [mfaRRSubroundSeq_succ_lt gradSample αVal f₁ wInit hr m,
          mfaRRSubroundSeq_succ_lt gradSample αVal f₂ wInit hr m]
        have hbi : f₁.batches ⟨r, hr⟩ = f₂.batches ⟨r, hr⟩ := hb ⟨r, hr⟩ (Nat.lt_succ_self r)
        simp only [ih, hperm, hbi]
      · rw [mfaRRSubroundSeq_succ_of_not_lt gradSample αVal f₁ wInit hr,
          mfaRRSubroundSeq_succ_of_not_lt gradSample αVal f₂ wInit hr, ih]

private theorem rrFrameLocalIter_split_indep {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (αVal : ℝ) (wInit : Fin M → H) (m : Fin M) (i : Fin M) (k : Fin (M * K)) (q : Fin E)
    (B₁ B₂ : MiniBatch calN (sFrame i)) (rest : RRFrameRest M K calN E sFrame i k q) :
    rrFrameLocalIter gradSample αVal
        ((rrFrameSplitEquiv sFrame i k q).symm (B₁, rest)) wInit m i k q.1 =
      rrFrameLocalIter gradSample αVal
        ((rrFrameSplitEquiv sFrame i k q).symm (B₂, rest)) wInit m i k q.1 := by
  let f₁ := (rrFrameSplitEquiv sFrame i k q).symm (B₁, rest)
  let f₂ := (rrFrameSplitEquiv sFrame i k q).symm (B₂, rest)
  have hperm : f₁.perm = f₂.perm := rfl
  have hsub : mfaRRSubroundSeq gradSample αVal f₁ wInit i.1 m =
      mfaRRSubroundSeq gradSample αVal f₂ wInit i.1 m := by
    have heq := mfaRRSubroundSeq_congr_lt gradSample αVal f₁ f₂ wInit hperm i.1 fun j hj ↦ by
      have hne : j ≠ i := Fin.ne_of_lt hj
      funext k' p
      simp [f₁, f₂, rrFrameSplitEquiv, hne]
    exact congrFun heq m
  rw [rrFrameLocalIter_apply, rrFrameLocalIter_apply, hsub]
  refine localSDGIter_congr_lt gradSample m k αVal _ _ _ q.1 fun p hp ↦ ?_
  have hpE : p < E := hp.trans q.isLt
  rw [localBatchAt_of_lt _ hpE, localBatchAt_of_lt _ hpE]
  have hpne : (⟨p, hpE⟩ : Fin E) ≠ q := Fin.ne_of_lt hp
  simp only [rrFrameSplitEquiv, Equiv.coe_fn_symm_mk]
  simp [hpne]

private theorem rrFrame_sum_norm_miniBatchGrad_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (hsN : ∀ j : Fin M, sFrame j ≤ calN)
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (αVal : ℝ) (wInit : Fin M → H) (m : Fin M) (G : Fin M → ℝ)
    (hG : ∀ (f : RRFrameOutcome M K calN E sFrame) (j : Fin M) (k : Fin (M * K)),
      k ∈ mfaRRSubset f.perm j m → ∀ q : Fin E,
        HasBoundedStochGradAt gradSample m k (sFrame j) (G m)
          (rrFrameLocalIter gradSample αVal f wInit m j k q.1))
    (j : Fin M) (q : Fin E) :
    (Fintype.card (RRFrameOutcome M K calN E sFrame) : ℝ)⁻¹ *
        ∑ f : RRFrameOutcome M K calN E sFrame,
          ∑ k ∈ mfaRRSubset f.perm j m,
            ‖miniBatchGrad gradSample m k (f.batches j k q).1
              (rrFrameLocalIter gradSample αVal f wInit m j k q.1)‖ ≤
      (K : ℝ) * G m := by
  have : Nonempty (RRFrameOutcome M K calN E sFrame) := nonempty_rrFrameOutcome hsN
  have hBne : ((Finset.univ : Finset (Fin calN)).powersetCard (sFrame j)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa [Finset.card_univ, Fintype.card_fin] using hsN j)
  obtain ⟨B₀_set, hB₀_mem⟩ := hBne
  let B₀ : MiniBatch calN (sFrame j) := ⟨B₀_set, hB₀_mem⟩
  have : Nonempty (MiniBatch calN (sFrame j)) := ⟨B₀⟩
  have hBcard : (0 : ℝ) < Fintype.card (MiniBatch calN (sFrame j)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hRRcard : (0 : ℝ) < Fintype.card (RRFrameOutcome M K calN E sFrame) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hrewrite : ∑ f : RRFrameOutcome M K calN E sFrame,
      ∑ k ∈ mfaRRSubset f.perm j m,
        ‖miniBatchGrad gradSample m k (f.batches j k q).1
          (rrFrameLocalIter gradSample αVal f wInit m j k q.1)‖ =
      ∑ k : Fin (M * K), ∑ f : RRFrameOutcome M K calN E sFrame,
        if k ∈ mfaRRSubset f.perm j m then
          ‖miniBatchGrad gradSample m k (f.batches j k q).1
            (rrFrameLocalIter gradSample αVal f wInit m j k q.1)‖
        else 0 := by
    have h1 : ∀ f : RRFrameOutcome M K calN E sFrame,
        ∑ k ∈ mfaRRSubset f.perm j m,
          ‖miniBatchGrad gradSample m k (f.batches j k q).1
            (rrFrameLocalIter gradSample αVal f wInit m j k q.1)‖ =
        ∑ k : Fin (M * K),
          if k ∈ mfaRRSubset f.perm j m then
            ‖miniBatchGrad gradSample m k (f.batches j k q).1
              (rrFrameLocalIter gradSample αVal f wInit m j k q.1)‖
          else 0 := by
      intro f
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [h1]
    exact Finset.sum_comm
  have hk_le : ∀ k : Fin (M * K),
      ∑ f : RRFrameOutcome M K calN E sFrame,
        (if k ∈ mfaRRSubset f.perm j m then
          ‖miniBatchGrad gradSample m k (f.batches j k q).1
            (rrFrameLocalIter gradSample αVal f wInit m j k q.1)‖
        else 0) ≤
      ∑ f : RRFrameOutcome M K calN E sFrame,
        (if k ∈ mfaRRSubset f.perm j m then G m else 0) := by
    intro k
    rw [← (rrFrameSplitEquiv sFrame j k q).symm.sum_comp,
      ← (rrFrameSplitEquiv sFrame j k q).symm.sum_comp]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_le_sum fun rest _ ↦ ?_
    by_cases hk : k ∈ mfaRRSubset rest.1 j m
    · have hperm : ∀ B : MiniBatch calN (sFrame j),
          ((rrFrameSplitEquiv sFrame j k q).symm (B, rest)).perm = rest.1 := fun _ ↦ rfl
      have hbat : ∀ B : MiniBatch calN (sFrame j),
          ((rrFrameSplitEquiv sFrame j k q).symm (B, rest)).batches j k q = B := by
        intro B
        simp [rrFrameSplitEquiv, castMiniBatch]
      let f₀ := (rrFrameSplitEquiv sFrame j k q).symm (B₀, rest)
      let u₀ := rrFrameLocalIter gradSample αVal f₀ wInit m j k q.1
      have hu_eq : ∀ B : MiniBatch calN (sFrame j),
          rrFrameLocalIter gradSample αVal
            ((rrFrameSplitEquiv sFrame j k q).symm (B, rest)) wInit m j k q.1 = u₀ :=
        fun B ↦ rrFrameLocalIter_split_indep gradSample αVal wInit m j k q B B₀ rest
      have hG0 : HasBoundedStochGradAt gradSample m k (sFrame j) (G m) u₀ :=
        hG f₀ j k hk q
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (MiniBatch calN (sFrame j)))
        (fun _ ↦ (1 : ℝ)) (fun B ↦ ‖miniBatchGrad gradSample m k B.1 u₀‖)
      simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one] at hcs
      have havg := avg_norm_miniBatchGrad_sq_le hG0
      have hsum_sq : ∑ B : MiniBatch calN (sFrame j), ‖miniBatchGrad gradSample m k B.1 u₀‖ ^ 2 ≤
          (Fintype.card (MiniBatch calN (sFrame j)) : ℝ) * (G m) ^ 2 := by
        rw [inv_mul_le_iff₀ hBcard] at havg
        exact havg
      have hsq_le : (∑ B : MiniBatch calN (sFrame j),
          ‖miniBatchGrad gradSample m k B.1 u₀‖) ^ 2 ≤
          ((Fintype.card (MiniBatch calN (sFrame j)) : ℝ) * G m) ^ 2 := by
        refine hcs.trans ?_
        rw [mul_pow]
        calc
          (Fintype.card (MiniBatch calN (sFrame j)) : ℝ) *
              ∑ B : MiniBatch calN (sFrame j), ‖miniBatchGrad gradSample m k B.1 u₀‖ ^ 2
            ≤ (Fintype.card (MiniBatch calN (sFrame j)) : ℝ) *
                ((Fintype.card (MiniBatch calN (sFrame j)) : ℝ) * (G m) ^ 2) :=
                mul_le_mul_of_nonneg_left hsum_sq hBcard.le
          _ = (Fintype.card (MiniBatch calN (sFrame j)) : ℝ) ^ 2 * (G m) ^ 2 := by ring
      have hG0nn : 0 ≤ G m := hG0.nonneg
      have hle := (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (mul_nonneg hBcard.le hG0nn)).1 hsq_le
      have hsum_eq : ∑ B : MiniBatch calN (sFrame j),
          (if k ∈ mfaRRSubset ((rrFrameSplitEquiv sFrame j k q).symm (B, rest)).perm j m then
            ‖miniBatchGrad gradSample m k
              (((rrFrameSplitEquiv sFrame j k q).symm (B, rest)).batches j k q).1
              (rrFrameLocalIter gradSample αVal
                ((rrFrameSplitEquiv sFrame j k q).symm (B, rest)) wInit m j k q.1)‖
          else 0) =
          ∑ B : MiniBatch calN (sFrame j), ‖miniBatchGrad gradSample m k B.1 u₀‖ := by
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        simp only [hperm, hbat, hu_eq, hk, ↓reduceIte]
      rw [hsum_eq]
      refine hle.trans_eq ?_
      simp [hperm, hk]
    · have hperm : ∀ B : MiniBatch calN (sFrame j),
          ((rrFrameSplitEquiv sFrame j k q).symm (B, rest)).perm = rest.1 := fun _ ↦ rfl
      simp [hperm, hk]
  rw [hrewrite]
  calc
    (Fintype.card (RRFrameOutcome M K calN E sFrame) : ℝ)⁻¹ *
        ∑ k : Fin (M * K), ∑ f : RRFrameOutcome M K calN E sFrame,
          (if k ∈ mfaRRSubset f.perm j m then
            ‖miniBatchGrad gradSample m k (f.batches j k q).1
              (rrFrameLocalIter gradSample αVal f wInit m j k q.1)‖
          else 0)
      ≤ (Fintype.card (RRFrameOutcome M K calN E sFrame) : ℝ)⁻¹ *
          ∑ k : Fin (M * K), ∑ f : RRFrameOutcome M K calN E sFrame,
            (if k ∈ mfaRRSubset f.perm j m then G m else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hk_le k) (by positivity)
    _ = (Fintype.card (RRFrameOutcome M K calN E sFrame) : ℝ)⁻¹ *
          ∑ f : RRFrameOutcome M K calN E sFrame,
            ∑ k : Fin (M * K), (if k ∈ mfaRRSubset f.perm j m then G m else 0) := by
          rw [Finset.sum_comm]
    _ = (Fintype.card (RRFrameOutcome M K calN E sFrame) : ℝ)⁻¹ *
          ∑ _f : RRFrameOutcome M K calN E sFrame, (K : ℝ) * G m := by
          congr 1
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, card_mfaRRSubset, nsmul_eq_mul]
    _ = (K : ℝ) * G m := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hRRcard.ne', one_mul]

/-- Within-frame sub-round expected displacement bound (`eqn48`/`eqn107`):
`E[‖\bar w_0^l - \bar w_i^l‖] ≤ αVal * i * E * G_m / M` for any `i ≤ M`. -/
theorem rrFrame_subround_disp_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (hM : 1 ≤ M) (hK : 1 ≤ K)
    (hsN : ∀ j : Fin M, sFrame j ≤ calN)
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    {αVal : ℝ} (hα : 0 ≤ αVal) (wInit : Fin M → H) (m : Fin M) (G : Fin M → ℝ)
    (hG : ∀ (f : RRFrameOutcome M K calN E sFrame) (j : Fin M) (k : Fin (M * K)),
      k ∈ mfaRRSubset f.perm j m → ∀ q : Fin E,
        HasBoundedStochGradAt gradSample m k (sFrame j) (G m)
          (rrFrameLocalIter gradSample αVal f wInit m j k q.1))
    {i : ℕ} (hi : i ≤ M) :
    ∫ f : RRFrameOutcome M K calN E sFrame,
        ‖mfaRRSubroundSeq gradSample αVal f wInit 0 m -
          mfaRRSubroundSeq gradSample αVal f wInit i m‖
        ∂rrFrameMeasure M K calN E sFrame ≤
      αVal * (i : ℝ) * E * G m / M := by
  have : Nonempty (RRFrameOutcome M K calN E sFrame) := nonempty_rrFrameOutcome hsN
  have : IsProbabilityMeasure (rrFrameMeasure M K calN E sFrame) :=
    isProbabilityMeasure_rrFrameMeasure hsN
  have hle_pt : ∀ f : RRFrameOutcome M K calN E sFrame,
      ‖mfaRRSubroundSeq gradSample αVal f wInit 0 m -
        mfaRRSubroundSeq gradSample αVal f wInit i m‖ ≤
      (M * K : ℝ)⁻¹ * αVal * ∑ j ∈ Finset.range i,
        if hj : j < M then
          ∑ q : Fin E, ∑ k ∈ mfaRRSubset f.perm ⟨j, hj⟩ m,
            ‖miniBatchGrad gradSample m k (f.batches ⟨j, hj⟩ k q).1
              (rrFrameLocalIter gradSample αVal f wInit m ⟨j, hj⟩ k q.1)‖
        else 0 := by
    intro f
    rw [mfaRRSubroundSeq_zero_sub]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : j < M
    · simp only [hj, ↓reduceDIte]
      rw [norm_smul, Real.norm_of_nonneg hα, norm_smul,
        Real.norm_of_nonneg (by positivity), ← mul_assoc, mul_comm αVal (M * K : ℝ)⁻¹]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ k ∈ mfaRRSubset f.perm ⟨j, hj⟩ m,
            ‖∑ q : Fin E, miniBatchGrad gradSample m k (f.batches ⟨j, hj⟩ k q).1
              (rrFrameLocalIter gradSample αVal f wInit m ⟨j, hj⟩ k q.1)‖
          ≤ ∑ k ∈ mfaRRSubset f.perm ⟨j, hj⟩ m,
              ∑ q : Fin E, ‖miniBatchGrad gradSample m k (f.batches ⟨j, hj⟩ k q).1
                (rrFrameLocalIter gradSample αVal f wInit m ⟨j, hj⟩ k q.1)‖ :=
              Finset.sum_le_sum fun k _ ↦ norm_sum_le _ _
        _ = ∑ q : Fin E, ∑ k ∈ mfaRRSubset f.perm ⟨j, hj⟩ m,
              ‖miniBatchGrad gradSample m k (f.batches ⟨j, hj⟩ k q).1
                (rrFrameLocalIter gradSample αVal f wInit m ⟨j, hj⟩ k q.1)‖ :=
              Finset.sum_comm
    · simp [hj]
  have hint1 : Integrable (fun f : RRFrameOutcome M K calN E sFrame ↦
      ‖mfaRRSubroundSeq gradSample αVal f wInit 0 m -
        mfaRRSubroundSeq gradSample αVal f wInit i m‖) (rrFrameMeasure M K calN E sFrame) :=
    Integrable.of_finite
  have hint2 : Integrable (fun f : RRFrameOutcome M K calN E sFrame ↦
      (M * K : ℝ)⁻¹ * αVal * ∑ j ∈ Finset.range i,
        if hj : j < M then
          ∑ q : Fin E, ∑ k ∈ mfaRRSubset f.perm ⟨j, hj⟩ m,
            ‖miniBatchGrad gradSample m k (f.batches ⟨j, hj⟩ k q).1
              (rrFrameLocalIter gradSample αVal f wInit m ⟨j, hj⟩ k q.1)‖
        else 0) (rrFrameMeasure M K calN E sFrame) :=
    Integrable.of_finite
  refine (integral_mono hint1 hint2 hle_pt).trans ?_
  rw [rrFrameMeasure_def, TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul]
  rw [← Finset.mul_sum, mul_left_comm, Finset.sum_comm, Finset.mul_sum]
  have hsum_j : ∑ j ∈ Finset.range i,
      (Fintype.card (RRFrameOutcome M K calN E sFrame) : ℝ)⁻¹ *
        ∑ f : RRFrameOutcome M K calN E sFrame,
          (if hj : j < M then
            ∑ q : Fin E, ∑ k ∈ mfaRRSubset f.perm ⟨j, hj⟩ m,
              ‖miniBatchGrad gradSample m k (f.batches ⟨j, hj⟩ k q).1
                (rrFrameLocalIter gradSample αVal f wInit m ⟨j, hj⟩ k q.1)‖
          else 0) ≤
      ∑ _j ∈ Finset.range i, (E : ℝ) * ((K : ℝ) * G m) := by
    refine Finset.sum_le_sum fun j hj_mem ↦ ?_
    have hj : j < M := (Finset.mem_range.mp hj_mem).trans_le hi
    simp only [hj, ↓reduceDIte]
    rw [Finset.sum_comm, Finset.mul_sum]
    calc
      ∑ q : Fin E, (Fintype.card (RRFrameOutcome M K calN E sFrame) : ℝ)⁻¹ *
          ∑ f : RRFrameOutcome M K calN E sFrame,
            ∑ k ∈ mfaRRSubset f.perm ⟨j, hj⟩ m,
              ‖miniBatchGrad gradSample m k (f.batches ⟨j, hj⟩ k q).1
                (rrFrameLocalIter gradSample αVal f wInit m ⟨j, hj⟩ k q.1)‖
        ≤ ∑ _q : Fin E, (K : ℝ) * G m :=
            Finset.sum_le_sum fun q _ ↦
              rrFrame_sum_norm_miniBatchGrad_le hsN gradSample αVal wInit m G hG ⟨j, hj⟩ q
      _ = (E : ℝ) * ((K : ℝ) * G m) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left hsum_j (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hMne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  have hKne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  field_simp [hMne, hKne]

private theorem sum_fin_val_real : ∀ n : ℕ,
    ∑ i : Fin n, (i.1 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2
  | 0 => by simp
  | n + 1 => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [sum_fin_val_real n]
      push_cast
      ring

private theorem sum_fin_lt_ite {E : ℕ} (q : Fin E) :
    ∑ r : Fin E, (if r.1 < q.1 then (1 : ℝ) else 0) = (q.1 : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have hbij : (Finset.univ.filter (fun r : Fin E ↦ r.1 < q.1)).card =
      (Finset.range q.1).card := by
    refine Finset.card_bij (fun (r : Fin E) _ ↦ r.1) ?_ ?_ ?_
    · intro r hr
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
    · intro r₁ _ r₂ _ h
      exact Fin.ext h
    · intro a ha
      have haq : a < q.1 := Finset.mem_range.mp ha
      refine ⟨⟨a, haq.trans q.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haq⟩, rfl⟩
  simpa using hbij

private theorem sum_range_localBatch_norm_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H) (αVal : ℝ)
    (f : RRFrameOutcome M K calN E sFrame) (wInit : Fin M → H)
    (m : Fin M) (i : Fin M) (k : Fin (M * K)) (q : Fin E) :
    ∑ r ∈ Finset.range q.1,
        ‖miniBatchGrad gradSample m k (localBatchAt (fun p ↦ (f.batches i k p).1) r)
          (localSDGIter gradSample m k αVal
            (localBatchAt (fun p ↦ (f.batches i k p).1))
            (mfaRRSubroundSeq gradSample αVal f wInit i.1 m) r)‖ =
      ∑ r : Fin E, if r.1 < q.1 then
        ‖miniBatchGrad gradSample m k (f.batches i k r).1
          (rrFrameLocalIter gradSample αVal f wInit m i k r.1)‖
      else 0 := by
  symm
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (r : Fin E) _ ↦ r.1) ?_ ?_ ?_ ?_
  · intro r hr
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
  · intro r₁ _ r₂ _ h
    exact Fin.ext h
  · intro a ha
    have haq : a < q.1 := Finset.mem_range.mp ha
    refine ⟨⟨a, haq.trans q.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haq⟩, rfl⟩
  · intro r _
    rw [localBatchAt_of_lt _ r.isLt, rrFrameLocalIter_apply]

/-- **Lemma 3 (`samplepaper.tex:862-867`, `eqn85`–`eqn111`):** expected client drift bound
over one MFA-RR frame:
`E[‖e^l‖] ≤ αVal * L * G_m * (E ^ 2 * (M - 1) / (2 * M) + E * (E - 1))`. -/
theorem lemma3_drift_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E sCent : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hE : 1 ≤ E)
    (hsCent1 : 1 ≤ sCent) (hsCentN : sCent ≤ calN)
    {sFrame : Fin M → ℕ} (hsN : ∀ j : Fin M, sFrame j ≤ calN)
    {L : ℝ} {fSample : Fin M → Fin (M * K) → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin (M * K) → Fin calN → H → H}
    (hsmooth : HasLipschitzGradClients L fSample gradSample)
    {αVal : ℝ} (hα : 0 ≤ αVal) (wInit : Fin M → H) (m : Fin M) (G : Fin M → ℝ)
    (hGlocal : ∀ (f : RRFrameOutcome M K calN E sFrame) (j : Fin M) (k : Fin (M * K)),
      k ∈ mfaRRSubset f.perm j m → ∀ q : Fin E,
        HasBoundedStochGradAt gradSample m k (sFrame j) (G m)
          (rrFrameLocalIter gradSample αVal f wInit m j k q.1))
    (hGcent : ∀ (q : Fin E) (k : Fin (M * K)),
      HasBoundedStochGradAt gradSample m k sCent (G m)
        (centralizedGDIter gradSample m αVal (wInit m) q.1)) :
    ∫ f : RRFrameOutcome M K calN E sFrame,
        ‖rrFrameDriftErr gradSample αVal f wInit m‖
        ∂rrFrameMeasure M K calN E sFrame ≤
      αVal * L * G m * ((E : ℝ) ^ 2 * ((M : ℝ) - 1) / (2 * M) + (E : ℝ) * ((E : ℝ) - 1)) := by
  have : Nonempty (RRFrameOutcome M K calN E sFrame) := nonempty_rrFrameOutcome hsN
  have : IsProbabilityMeasure (rrFrameMeasure M K calN E sFrame) :=
    isProbabilityMeasure_rrFrameMeasure hsN
  have hN1 : 1 ≤ M * K := Nat.mul_pos hM hK
  have hGnn : 0 ≤ G m := (hGcent ⟨0, hE⟩ ⟨0, hN1⟩).nonneg
  have hLnn : 0 ≤ L := hsmooth.pos.le
  have hGcent_norm : ∀ q : Fin E,
      ‖globalGrad gradSample m (centralizedGDIter gradSample m αVal (wInit m) q.1)‖ ≤ G m :=
    fun q ↦ norm_globalGrad_le_of_hasBoundedStochGradAt hN1 hsCent1 hsCentN (hGcent q)
  have hiter_sub : ∀ (f : RRFrameOutcome M K calN E sFrame) (i : Fin M) (k : Fin (M * K))
      (q : Fin E),
      ‖centralizedGDIter gradSample m αVal (wInit m) q.1 -
          rrFrameLocalIter gradSample αVal f wInit m i k q.1‖ ≤
        αVal * (q.1 : ℝ) * G m +
          ‖mfaRRSubroundSeq gradSample αVal f wInit 0 m -
            mfaRRSubroundSeq gradSample αVal f wInit i.1 m‖ +
          αVal * ∑ r : Fin E, if r.1 < q.1 then
            ‖miniBatchGrad gradSample m k (f.batches i k r).1
              (rrFrameLocalIter gradSample αVal f wInit m i k r.1)‖
          else 0 := by
    intro f i k q
    have hsplit : centralizedGDIter gradSample m αVal (wInit m) q.1 -
        rrFrameLocalIter gradSample αVal f wInit m i k q.1 =
        (centralizedGDIter gradSample m αVal (wInit m) q.1 - wInit m) +
          (mfaRRSubroundSeq gradSample αVal f wInit 0 m -
            mfaRRSubroundSeq gradSample αVal f wInit i.1 m) -
          (rrFrameLocalIter gradSample αVal f wInit m i k q.1 -
            mfaRRSubroundSeq gradSample αVal f wInit i.1 m) := by
      have h0 : mfaRRSubroundSeq gradSample αVal f wInit 0 m = wInit m :=
        congrFun (mfaRRSubroundSeq_zero gradSample αVal f wInit) m
      rw [h0]
      abel
    have hcent_bd : ‖centralizedGDIter gradSample m αVal (wInit m) q.1 - wInit m‖ ≤
        αVal * (q.1 : ℝ) * G m := by
      rw [centralizedGDIter_sub_init, norm_neg, norm_smul, Real.norm_of_nonneg hα]
      calc
        αVal * ‖∑ r ∈ Finset.range q.1,
            globalGrad gradSample m (centralizedGDIter gradSample m αVal (wInit m) r)‖
          ≤ αVal * ∑ r ∈ Finset.range q.1,
              ‖globalGrad gradSample m (centralizedGDIter gradSample m αVal (wInit m) r)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) hα
        _ ≤ αVal * ∑ _r ∈ Finset.range q.1, G m := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr ↦ ?_) hα
              have hrE : r < E := (Finset.mem_range.mp hr).trans q.isLt
              exact hGcent_norm ⟨r, hrE⟩
        _ = αVal * (q.1 : ℝ) * G m := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              ring
    have hloc_bd : ‖rrFrameLocalIter gradSample αVal f wInit m i k q.1 -
          mfaRRSubroundSeq gradSample αVal f wInit i.1 m‖ ≤
        αVal * ∑ r : Fin E, if r.1 < q.1 then
          ‖miniBatchGrad gradSample m k (f.batches i k r).1
            (rrFrameLocalIter gradSample αVal f wInit m i k r.1)‖
        else 0 := by
      rw [rrFrameLocalIter_apply, localSDGIter_sub_init, norm_neg, norm_smul,
        Real.norm_of_nonneg hα]
      refine mul_le_mul_of_nonneg_left ?_ hα
      exact (norm_sum_le _ _).trans_eq
        (sum_range_localBatch_norm_eq gradSample αVal f wInit m i k q)
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans (add_le_add hcent_bd le_rfl)) hloc_bd
  let c₁ : ℝ := αVal * ((E : ℝ) * ((E : ℝ) - 1) / 2) * G m * (M * K)
  let term₂ : RRFrameOutcome M K calN E sFrame → ℝ := fun f ↦
    ∑ i : Fin M, (K : ℝ) * E *
      ‖mfaRRSubroundSeq gradSample αVal f wInit 0 m -
        mfaRRSubroundSeq gradSample αVal f wInit i.1 m‖
  let term₃ : RRFrameOutcome M K calN E sFrame → ℝ := fun f ↦
    αVal * ∑ i : Fin M, ∑ q : Fin E, ∑ r : Fin E,
      if r.1 < q.1 then
        ∑ k ∈ mfaRRSubset f.perm i m,
          ‖miniBatchGrad gradSample m k (f.batches i k r).1
            (rrFrameLocalIter gradSample αVal f wInit m i k r.1)‖
      else 0
  have hpt : ∀ f : RRFrameOutcome M K calN E sFrame,
      ‖rrFrameDriftErr gradSample αVal f wInit m‖ ≤
        (M * K : ℝ)⁻¹ * L * (c₁ + term₂ f + term₃ f) := by
    intro f
    rw [rrFrameDriftErr_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    have htri : ‖∑ i : Fin M, ∑ k ∈ mfaRRSubset f.perm i m, ∑ q : Fin E,
          (clientGrad gradSample m k (centralizedGDIter gradSample m αVal (wInit m) q.1) -
            clientGrad gradSample m k (rrFrameLocalIter gradSample αVal f wInit m i k q.1))‖ ≤
        L * ∑ i : Fin M, ∑ k ∈ mfaRRSubset f.perm i m, ∑ q : Fin E,
          (αVal * (q.1 : ℝ) * G m +
            ‖mfaRRSubroundSeq gradSample αVal f wInit 0 m -
              mfaRRSubroundSeq gradSample αVal f wInit i.1 m‖ +
            αVal * ∑ r : Fin E, if r.1 < q.1 then
              ‖miniBatchGrad gradSample m k (f.batches i k r).1
                (rrFrameLocalIter gradSample αVal f wInit m i k r.1)‖
            else 0) := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
      have hlip := (hsmooth.hasLipschitzGrad m k).lipschitz
        (centralizedGDIter gradSample m αVal (wInit m) q.1)
        (rrFrameLocalIter gradSample αVal f wInit m i k q.1)
      exact hlip.trans (mul_le_mul_of_nonneg_left (hiter_sub f i k q) hLnn)
    have hsplit_sum : ∑ i : Fin M, ∑ k ∈ mfaRRSubset f.perm i m, ∑ q : Fin E,
          (αVal * (q.1 : ℝ) * G m +
            ‖mfaRRSubroundSeq gradSample αVal f wInit 0 m -
              mfaRRSubroundSeq gradSample αVal f wInit i.1 m‖ +
            αVal * ∑ r : Fin E, if r.1 < q.1 then
              ‖miniBatchGrad gradSample m k (f.batches i k r).1
                (rrFrameLocalIter gradSample αVal f wInit m i k r.1)‖
            else 0) = c₁ + term₂ f + term₃ f := by
      simp_rw [Finset.sum_add_distrib]
      have hs1_eq : ∑ i : Fin M, ∑ _k ∈ mfaRRSubset f.perm i m, ∑ q : Fin E,
          αVal * (q.1 : ℝ) * G m = c₁ := by
        have hq : ∑ q : Fin E, αVal * (q.1 : ℝ) * G m =
            αVal * ((E : ℝ) * ((E : ℝ) - 1) / 2) * G m := by
          have hrewrite : ∑ q : Fin E, αVal * (q.1 : ℝ) * G m =
              αVal * (∑ q : Fin E, (q.1 : ℝ)) * G m := by
            simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
          rw [hrewrite, sum_fin_val_real]
        simp_rw [hq, Finset.sum_const, card_mfaRRSubset]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp only [nsmul_eq_mul]
        dsimp only [c₁]
        ring
      have hs2_eq : ∑ i : Fin M, ∑ _k ∈ mfaRRSubset f.perm i m, ∑ _q : Fin E,
          ‖mfaRRSubroundSeq gradSample αVal f wInit 0 m -
            mfaRRSubroundSeq gradSample αVal f wInit i.1 m‖ = term₂ f := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, card_mfaRRSubset,
          nsmul_eq_mul]
        ring
      have hs3_eq : ∑ i : Fin M, ∑ k ∈ mfaRRSubset f.perm i m, ∑ q : Fin E,
          αVal * ∑ r : Fin E, (if r.1 < q.1 then
            ‖miniBatchGrad gradSample m k (f.batches i k r).1
              (rrFrameLocalIter gradSample αVal f wInit m i k r.1)‖
          else 0) = term₃ f := by
        dsimp only [term₃]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hrq : r.1 < q.1 <;> simp [hrq]
      rw [hs1_eq, hs2_eq, hs3_eq]
    rw [hsplit_sum] at htri
    calc
      (M * K : ℝ)⁻¹ * ‖∑ i : Fin M, ∑ k ∈ mfaRRSubset f.perm i m, ∑ q : Fin E,
          (clientGrad gradSample m k (centralizedGDIter gradSample m αVal (wInit m) q.1) -
            clientGrad gradSample m k (rrFrameLocalIter gradSample αVal f wInit m i k q.1))‖
        ≤ (M * K : ℝ)⁻¹ * (L * (c₁ + term₂ f + term₃ f)) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
      _ = (M * K : ℝ)⁻¹ * L * (c₁ + term₂ f + term₃ f) := by ring
  let μ := rrFrameMeasure M K calN E sFrame
  have hi_l : Integrable (fun f : RRFrameOutcome M K calN E sFrame ↦
      ‖rrFrameDriftErr gradSample αVal f wInit m‖) μ :=
    Integrable.of_finite
  have hi_2 : Integrable term₂ μ := Integrable.of_finite
  have hi_3 : Integrable term₃ μ := Integrable.of_finite
  have hi_r : Integrable (fun f : RRFrameOutcome M K calN E sFrame ↦
      (M * K : ℝ)⁻¹ * L * (c₁ + term₂ f + term₃ f)) μ :=
    (((integrable_const c₁).add hi_2).add hi_3).const_mul ((M * K : ℝ)⁻¹ * L)
  have hint_mono := integral_mono hi_l hi_r hpt
  have hrhs_eq : ∫ f : RRFrameOutcome M K calN E sFrame,
      (M * K : ℝ)⁻¹ * L * (c₁ + term₂ f + term₃ f) ∂μ =
      (M * K : ℝ)⁻¹ * L * (c₁ + (∫ f, term₂ f ∂μ) + (∫ f, term₃ f ∂μ)) := by
    have h12 : Integrable (fun f ↦ c₁ + term₂ f) μ := (integrable_const c₁).add hi_2
    rw [integral_const_mul, integral_add h12 hi_3, integral_add (integrable_const c₁) hi_2,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hint_term₂ : ∫ f : RRFrameOutcome M K calN E sFrame, term₂ f ∂μ ≤
      (K : ℝ) * (E : ℝ) ^ 2 * αVal * G m * ((M : ℝ) - 1) / 2 := by
    have hsum_int : ∫ f : RRFrameOutcome M K calN E sFrame, term₂ f ∂μ =
        ∑ i : Fin M, (K : ℝ) * E *
          ∫ f : RRFrameOutcome M K calN E sFrame,
            ‖mfaRRSubroundSeq gradSample αVal f wInit 0 m -
              mfaRRSubroundSeq gradSample αVal f wInit i.1 m‖ ∂μ := by
      dsimp only [term₂]
      rw [integral_finsetSum Finset.univ (fun i _ ↦ Integrable.of_finite)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul]
    rw [hsum_int]
    calc
      ∑ i : Fin M, (K : ℝ) * E *
          ∫ f : RRFrameOutcome M K calN E sFrame,
            ‖mfaRRSubroundSeq gradSample αVal f wInit 0 m -
              mfaRRSubroundSeq gradSample αVal f wInit i.1 m‖ ∂μ
        ≤ ∑ i : Fin M, (K : ℝ) * E * (αVal * (i.1 : ℝ) * E * G m / M) := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact rrFrame_subround_disp_le hM hK hsN gradSample hα wInit m G
              hGlocal i.isLt.le
      _ = (K : ℝ) * (E : ℝ) ^ 2 * αVal * G m / M * ∑ i : Fin M, (i.1 : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = (K : ℝ) * (E : ℝ) ^ 2 * αVal * G m * ((M : ℝ) - 1) / 2 := by
            rw [sum_fin_val_real]
            have hMne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
            field_simp [hMne]
  have hint_term₃ : ∫ f : RRFrameOutcome M K calN E sFrame, term₃ f ∂μ ≤
      αVal * ((M : ℝ) * K * G m * ((E : ℝ) * ((E : ℝ) - 1) / 2)) := by
    have hrew : ∫ f : RRFrameOutcome M K calN E sFrame, term₃ f ∂μ =
        αVal * ∑ i : Fin M, ∑ q : Fin E, ∑ r : Fin E,
          (Fintype.card (RRFrameOutcome M K calN E sFrame) : ℝ)⁻¹ *
            ∑ f : RRFrameOutcome M K calN E sFrame,
              if r.1 < q.1 then
                ∑ k ∈ mfaRRSubset f.perm i m,
                  ‖miniBatchGrad gradSample m k (f.batches i k r).1
                    (rrFrameLocalIter gradSample αVal f wInit m i k r.1)‖
              else 0 := by
      dsimp only [term₃, μ]
      rw [integral_const_mul, rrFrameMeasure_def, TauCeti.Probability.integral_uniformOn_univ,
        smul_eq_mul]
      congr 1
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ hα
    calc
      ∑ i : Fin M, ∑ q : Fin E, ∑ r : Fin E,
          (Fintype.card (RRFrameOutcome M K calN E sFrame) : ℝ)⁻¹ *
            ∑ f : RRFrameOutcome M K calN E sFrame,
              (if r.1 < q.1 then
                ∑ k ∈ mfaRRSubset f.perm i m,
                  ‖miniBatchGrad gradSample m k (f.batches i k r).1
                    (rrFrameLocalIter gradSample αVal f wInit m i k r.1)‖
              else 0)
        ≤ ∑ _i : Fin M, ∑ q : Fin E, ∑ r : Fin E,
            (if r.1 < q.1 then (K : ℝ) * G m else 0) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun q _ ↦
              Finset.sum_le_sum fun r _ ↦ ?_
            by_cases hrq : r.1 < q.1
            · simp only [hrq, ↓reduceIte]
              exact rrFrame_sum_norm_miniBatchGrad_le hsN gradSample αVal wInit m G
                hGlocal i r
            · simp [hrq]
      _ = (M : ℝ) * K * G m * ((E : ℝ) * ((E : ℝ) - 1) / 2) := by
            have hq_sum : ∀ q : Fin E,
                ∑ r : Fin E, (if r.1 < q.1 then (K : ℝ) * G m else 0) =
                  (q.1 : ℝ) * ((K : ℝ) * G m) := fun q ↦ by
              have hfun : ∀ r : Fin E, (if r.1 < q.1 then (K : ℝ) * G m else 0) =
                  (if r.1 < q.1 then (1 : ℝ) else 0) * ((K : ℝ) * G m) := fun r ↦ by
                split_ifs <;> simp
              simp_rw [hfun, ← Finset.sum_mul, sum_fin_lt_ite]
            simp_rw [hq_sum, ← Finset.sum_mul, sum_fin_val_real, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  refine hint_mono.trans (hrhs_eq ▸ ?_)
  have hMne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  have hKne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  calc
    (M * K : ℝ)⁻¹ * L * (c₁ + (∫ f, term₂ f ∂μ) + (∫ f, term₃ f ∂μ))
      ≤ (M * K : ℝ)⁻¹ * L *
          (c₁ + (K : ℝ) * (E : ℝ) ^ 2 * αVal * G m * ((M : ℝ) - 1) / 2 +
            αVal * ((M : ℝ) * K * G m * ((E : ℝ) * ((E : ℝ) - 1) / 2))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hint_term₂) hint_term₃)
            (by positivity)
    _ = αVal * L * G m * ((E : ℝ) ^ 2 * ((M : ℝ) - 1) / (2 * M) + (E : ℝ) * ((E : ℝ) - 1)) := by
          dsimp only [c₁]
          field_simp [hMne, hKne]
          ring

end Lemma3

/-! ### Lemma 4 (mini-batch noise bound) -/

section Lemma4

private theorem rrFrame_sum_norm_miniBatchGrad_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M K calN E sMin : ℕ} (hsMin : 1 ≤ sMin)
    {sFrame : Fin M → ℕ} (hs : ∀ j : Fin M, sMin ≤ sFrame j ∧ sFrame j ≤ calN)
    {β₁ β₂ : Fin M → ℝ} {G : Fin M → ℝ}
    {gradSample : Fin M → Fin (M * K) → Fin calN → H → H}
    (hbound : HasPerSampleGradBound β₁ β₂ gradSample)
    (αVal : ℝ) (wInit : Fin M → H) (m : Fin M)
    (hG : ∀ (f : RRFrameOutcome M K calN E sFrame) (j : Fin M) (k : Fin (M * K)),
      k ∈ mfaRRSubset f.perm j m → ∀ q : Fin E,
        HasBoundedStochGradAt gradSample m k (sFrame j) (G m)
          (rrFrameLocalIter gradSample αVal f wInit m j k q.1))
    (j : Fin M) (q : Fin E) :
    (Fintype.card (RRFrameOutcome M K calN E sFrame) : ℝ)⁻¹ *
        ∑ f : RRFrameOutcome M K calN E sFrame,
          ∑ k ∈ mfaRRSubset f.perm j m,
            ‖miniBatchGrad gradSample m k (f.batches j k q).1
                (rrFrameLocalIter gradSample αVal f wInit m j k q.1) -
              clientGrad gradSample m k
                (rrFrameLocalIter gradSample αVal f wInit m j k q.1)‖ ≤
      2 * (K : ℝ) * (((calN : ℝ) - sMin) / calN) *
        Real.sqrt (β₁ m + β₂ m * (G m) ^ 2) := by
  have hs1 : ∀ r : Fin M, 1 ≤ sFrame r := fun r ↦ hsMin.trans (hs r).1
  have hsN : ∀ r : Fin M, sFrame r ≤ calN := fun r ↦ (hs r).2
  have hcalN : 1 ≤ calN := (hs1 j).trans (hsN j)
  have hcalNpos : (0 : ℝ) < calN := Nat.cast_pos.mpr hcalN
  have : Nonempty (RRFrameOutcome M K calN E sFrame) := nonempty_rrFrameOutcome hsN
  have hBne : ((Finset.univ : Finset (Fin calN)).powersetCard (sFrame j)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa [Finset.card_univ, Fintype.card_fin] using hsN j)
  obtain ⟨B₀_set, hB₀_mem⟩ := hBne
  let B₀ : MiniBatch calN (sFrame j) := ⟨B₀_set, hB₀_mem⟩
  have : Nonempty (MiniBatch calN (sFrame j)) := ⟨B₀⟩
  have hBcard : (0 : ℝ) < Fintype.card (MiniBatch calN (sFrame j)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hRRcard : (0 : ℝ) < Fintype.card (RRFrameOutcome M K calN E sFrame) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hrad_nn : 0 ≤ β₁ m + β₂ m * (G m) ^ 2 := by
    have hβ₁ : 0 ≤ β₁ m := (hbound.coeff_bounds m).1
    have hβ₂ : 0 ≤ β₂ m := zero_le_one.trans (hbound.coeff_bounds m).2
    positivity
  let boundMin : ℝ := 2 * (((calN : ℝ) - sMin) / calN) * Real.sqrt (β₁ m + β₂ m * (G m) ^ 2)
  have hboundMin_nn : 0 ≤ boundMin := by
    have hle : (sMin : ℝ) ≤ calN := by exact_mod_cast (hs j).1.trans (hs j).2
    have hdiff : 0 ≤ ((calN : ℝ) - sMin) / calN := div_nonneg (sub_nonneg.mpr hle) hcalNpos.le
    dsimp only [boundMin]
    positivity
  have hrewrite : ∑ f : RRFrameOutcome M K calN E sFrame,
      ∑ k ∈ mfaRRSubset f.perm j m,
        ‖miniBatchGrad gradSample m k (f.batches j k q).1
            (rrFrameLocalIter gradSample αVal f wInit m j k q.1) -
          clientGrad gradSample m k
            (rrFrameLocalIter gradSample αVal f wInit m j k q.1)‖ =
      ∑ k : Fin (M * K), ∑ f : RRFrameOutcome M K calN E sFrame,
        if k ∈ mfaRRSubset f.perm j m then
          ‖miniBatchGrad gradSample m k (f.batches j k q).1
              (rrFrameLocalIter gradSample αVal f wInit m j k q.1) -
            clientGrad gradSample m k
              (rrFrameLocalIter gradSample αVal f wInit m j k q.1)‖
        else 0 := by
    have h1 : ∀ f : RRFrameOutcome M K calN E sFrame,
        ∑ k ∈ mfaRRSubset f.perm j m,
          ‖miniBatchGrad gradSample m k (f.batches j k q).1
              (rrFrameLocalIter gradSample αVal f wInit m j k q.1) -
            clientGrad gradSample m k
              (rrFrameLocalIter gradSample αVal f wInit m j k q.1)‖ =
        ∑ k : Fin (M * K),
          if k ∈ mfaRRSubset f.perm j m then
            ‖miniBatchGrad gradSample m k (f.batches j k q).1
                (rrFrameLocalIter gradSample αVal f wInit m j k q.1) -
              clientGrad gradSample m k
                (rrFrameLocalIter gradSample αVal f wInit m j k q.1)‖
          else 0 := by
      intro f
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [h1]
    exact Finset.sum_comm
  have hk_le : ∀ k : Fin (M * K),
      ∑ f : RRFrameOutcome M K calN E sFrame,
        (if k ∈ mfaRRSubset f.perm j m then
          ‖miniBatchGrad gradSample m k (f.batches j k q).1
              (rrFrameLocalIter gradSample αVal f wInit m j k q.1) -
            clientGrad gradSample m k
              (rrFrameLocalIter gradSample αVal f wInit m j k q.1)‖
        else 0) ≤
      ∑ f : RRFrameOutcome M K calN E sFrame,
        (if k ∈ mfaRRSubset f.perm j m then boundMin else 0) := by
    intro k
    rw [← (rrFrameSplitEquiv sFrame j k q).symm.sum_comp,
      ← (rrFrameSplitEquiv sFrame j k q).symm.sum_comp]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_le_sum fun rest _ ↦ ?_
    by_cases hk : k ∈ mfaRRSubset rest.1 j m
    · have hperm : ∀ B : MiniBatch calN (sFrame j),
          ((rrFrameSplitEquiv sFrame j k q).symm (B, rest)).perm = rest.1 := fun _ ↦ rfl
      have hbat : ∀ B : MiniBatch calN (sFrame j),
          ((rrFrameSplitEquiv sFrame j k q).symm (B, rest)).batches j k q = B := by
        intro B
        simp [rrFrameSplitEquiv, castMiniBatch]
      let f₀ := (rrFrameSplitEquiv sFrame j k q).symm (B₀, rest)
      let u₀ := rrFrameLocalIter gradSample αVal f₀ wInit m j k q.1
      have hu_eq : ∀ B : MiniBatch calN (sFrame j),
          rrFrameLocalIter gradSample αVal
            ((rrFrameSplitEquiv sFrame j k q).symm (B, rest)) wInit m j k q.1 = u₀ :=
        fun B ↦ rrFrameLocalIter_split_indep gradSample αVal wInit m j k q B B₀ rest
      have hG0 : HasBoundedStochGradAt gradSample m k (sFrame j) (G m) u₀ :=
        hG f₀ j k hk q
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (MiniBatch calN (sFrame j)))
        (fun _ ↦ (1 : ℝ)) (fun B ↦ ‖miniBatchGrad gradSample m k B.1 u₀ -
          clientGrad gradSample m k u₀‖)
      simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one] at hcs
      have havg := lemma1_avg_sq_le (hs1 j) (hsN j) hbound m k u₀ hG0
      have hsum_sq : ∑ B : MiniBatch calN (sFrame j),
          ‖miniBatchGrad gradSample m k B.1 u₀ - clientGrad gradSample m k u₀‖ ^ 2 ≤
          (Fintype.card (MiniBatch calN (sFrame j)) : ℝ) *
            (4 * (((calN : ℝ) - sFrame j) / calN) ^ 2 * (β₁ m + β₂ m * (G m) ^ 2)) := by
        rw [inv_mul_le_iff₀ hBcard] at havg
        exact havg
      let boundJ : ℝ := 2 * (((calN : ℝ) - sFrame j) / calN) *
        Real.sqrt (β₁ m + β₂ m * (G m) ^ 2)
      have hboundJ_nn : 0 ≤ boundJ := by
        have hle : (sFrame j : ℝ) ≤ calN := by exact_mod_cast hsN j
        have hdiff : 0 ≤ ((calN : ℝ) - sFrame j) / calN :=
          div_nonneg (sub_nonneg.mpr hle) hcalNpos.le
        dsimp only [boundJ]
        positivity
      have hboundJ_sq : boundJ ^ 2 =
          4 * (((calN : ℝ) - sFrame j) / calN) ^ 2 * (β₁ m + β₂ m * (G m) ^ 2) := by
        dsimp only [boundJ]
        rw [mul_pow, mul_pow, Real.sq_sqrt hrad_nn]
        ring
      have hsq_le : (∑ B : MiniBatch calN (sFrame j),
          ‖miniBatchGrad gradSample m k B.1 u₀ - clientGrad gradSample m k u₀‖) ^ 2 ≤
          ((Fintype.card (MiniBatch calN (sFrame j)) : ℝ) * boundJ) ^ 2 := by
        refine hcs.trans ?_
        rw [mul_pow, hboundJ_sq]
        calc
          (Fintype.card (MiniBatch calN (sFrame j)) : ℝ) *
              ∑ B : MiniBatch calN (sFrame j),
                ‖miniBatchGrad gradSample m k B.1 u₀ - clientGrad gradSample m k u₀‖ ^ 2
            ≤ (Fintype.card (MiniBatch calN (sFrame j)) : ℝ) *
                ((Fintype.card (MiniBatch calN (sFrame j)) : ℝ) *
                  (4 * (((calN : ℝ) - sFrame j) / calN) ^ 2 * (β₁ m + β₂ m * (G m) ^ 2))) :=
                mul_le_mul_of_nonneg_left hsum_sq hBcard.le
          _ = (Fintype.card (MiniBatch calN (sFrame j)) : ℝ) ^ 2 *
                (4 * (((calN : ℝ) - sFrame j) / calN) ^ 2 * (β₁ m + β₂ m * (G m) ^ 2)) := by
              ring
      have hleJ := (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (mul_nonneg hBcard.le hboundJ_nn)).1 hsq_le
      have hJ_le_min : boundJ ≤ boundMin := by
        dsimp only [boundJ, boundMin]
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine div_le_div_of_nonneg_right ?_ hcalNpos.le
        have hle : (sMin : ℝ) ≤ sFrame j := by exact_mod_cast (hs j).1
        linarith
      have hle := hleJ.trans (mul_le_mul_of_nonneg_left hJ_le_min hBcard.le)
      have hsum_eq : ∑ B : MiniBatch calN (sFrame j),
          (if k ∈ mfaRRSubset ((rrFrameSplitEquiv sFrame j k q).symm (B, rest)).perm j m then
            ‖miniBatchGrad gradSample m k
                (((rrFrameSplitEquiv sFrame j k q).symm (B, rest)).batches j k q).1
                (rrFrameLocalIter gradSample αVal
                  ((rrFrameSplitEquiv sFrame j k q).symm (B, rest)) wInit m j k q.1) -
              clientGrad gradSample m k
                (rrFrameLocalIter gradSample αVal
                  ((rrFrameSplitEquiv sFrame j k q).symm (B, rest)) wInit m j k q.1)‖
          else 0) =
          ∑ B : MiniBatch calN (sFrame j),
            ‖miniBatchGrad gradSample m k B.1 u₀ - clientGrad gradSample m k u₀‖ := by
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        simp only [hperm, hbat, hu_eq, hk, ↓reduceIte]
      rw [hsum_eq]
      refine hle.trans_eq ?_
      simp [hperm, hk]
    · have hperm : ∀ B : MiniBatch calN (sFrame j),
          ((rrFrameSplitEquiv sFrame j k q).symm (B, rest)).perm = rest.1 := fun _ ↦ rfl
      simp [hperm, hk]
  rw [hrewrite]
  calc
    (Fintype.card (RRFrameOutcome M K calN E sFrame) : ℝ)⁻¹ *
        ∑ k : Fin (M * K), ∑ f : RRFrameOutcome M K calN E sFrame,
          (if k ∈ mfaRRSubset f.perm j m then
            ‖miniBatchGrad gradSample m k (f.batches j k q).1
                (rrFrameLocalIter gradSample αVal f wInit m j k q.1) -
              clientGrad gradSample m k
                (rrFrameLocalIter gradSample αVal f wInit m j k q.1)‖
          else 0)
      ≤ (Fintype.card (RRFrameOutcome M K calN E sFrame) : ℝ)⁻¹ *
          ∑ k : Fin (M * K), ∑ f : RRFrameOutcome M K calN E sFrame,
            (if k ∈ mfaRRSubset f.perm j m then boundMin else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hk_le k) (by positivity)
    _ = (Fintype.card (RRFrameOutcome M K calN E sFrame) : ℝ)⁻¹ *
          ∑ f : RRFrameOutcome M K calN E sFrame,
            ∑ k : Fin (M * K), (if k ∈ mfaRRSubset f.perm j m then boundMin else 0) := by
          rw [Finset.sum_comm]
    _ = (Fintype.card (RRFrameOutcome M K calN E sFrame) : ℝ)⁻¹ *
          ∑ _f : RRFrameOutcome M K calN E sFrame, (K : ℝ) * boundMin := by
          congr 1
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, card_mfaRRSubset, nsmul_eq_mul]
    _ = (K : ℝ) * boundMin := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hRRcard.ne', one_mul]
    _ = 2 * (K : ℝ) * (((calN : ℝ) - sMin) / calN) *
          Real.sqrt (β₁ m + β₂ m * (G m) ^ 2) := by
          dsimp only [boundMin]
          ring

/-- **Lemma 4 (`samplepaper.tex:869-875`, `eqn112`–`eqn117`):** expected mini-batch noise bound
over one MFA-RR frame with batch sizes `sMin ≤ sFrame i ≤ calN` (`1 ≤ sMin`). -/
theorem lemma4_noise_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E sMin : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hE : 1 ≤ E) (hsMin : 1 ≤ sMin)
    {sFrame : Fin M → ℕ} (hs : ∀ i : Fin M, sMin ≤ sFrame i ∧ sFrame i ≤ calN)
    {β₁ β₂ : Fin M → ℝ} {G : Fin M → ℝ}
    {gradSample : Fin M → Fin (M * K) → Fin calN → H → H}
    (hbound : HasPerSampleGradBound β₁ β₂ gradSample)
    (αVal : ℝ) (wInit : Fin M → H) (m : Fin M)
    (hGlocal : ∀ (f : RRFrameOutcome M K calN E sFrame) (i : Fin M) (k : Fin (M * K)),
      k ∈ mfaRRSubset f.perm i m → ∀ q : Fin E,
        HasBoundedStochGradAt gradSample m k (sFrame i) (G m)
          (rrFrameLocalIter gradSample αVal f wInit m i k q.1)) :
    ∫ f : RRFrameOutcome M K calN E sFrame,
        ‖rrFrameNoiseErr gradSample αVal f wInit m‖
        ∂rrFrameMeasure M K calN E sFrame ≤
      2 * (E : ℝ) * (((calN : ℝ) - sMin) / calN) *
        Real.sqrt (β₁ m + β₂ m * (G m) ^ 2) := by
  have hsN : ∀ i : Fin M, sFrame i ≤ calN := fun i ↦ (hs i).2
  have : Nonempty (RRFrameOutcome M K calN E sFrame) := nonempty_rrFrameOutcome hsN
  have : IsProbabilityMeasure (rrFrameMeasure M K calN E sFrame) :=
    isProbabilityMeasure_rrFrameMeasure hsN
  have hle_pt : ∀ f : RRFrameOutcome M K calN E sFrame,
      ‖rrFrameNoiseErr gradSample αVal f wInit m‖ ≤
        (M * K : ℝ)⁻¹ * ∑ i : Fin M, ∑ q : Fin E, ∑ k ∈ mfaRRSubset f.perm i m,
          ‖miniBatchGrad gradSample m k (f.batches i k q).1
              (rrFrameLocalIter gradSample αVal f wInit m i k q.1) -
            clientGrad gradSample m k
              (rrFrameLocalIter gradSample αVal f wInit m i k q.1)‖ := by
    intro f
    rw [rrFrameNoiseErr_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    calc
      ‖∑ k ∈ mfaRRSubset f.perm i m, ∑ q : Fin E,
          (miniBatchGrad gradSample m k (f.batches i k q).1
              (rrFrameLocalIter gradSample αVal f wInit m i k q.1) -
            clientGrad gradSample m k
              (rrFrameLocalIter gradSample αVal f wInit m i k q.1))‖
        ≤ ∑ k ∈ mfaRRSubset f.perm i m, ∑ q : Fin E,
            ‖miniBatchGrad gradSample m k (f.batches i k q).1
                (rrFrameLocalIter gradSample αVal f wInit m i k q.1) -
              clientGrad gradSample m k
                (rrFrameLocalIter gradSample αVal f wInit m i k q.1)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ norm_sum_le _ _)
      _ = ∑ q : Fin E, ∑ k ∈ mfaRRSubset f.perm i m,
            ‖miniBatchGrad gradSample m k (f.batches i k q).1
                (rrFrameLocalIter gradSample αVal f wInit m i k q.1) -
              clientGrad gradSample m k
                (rrFrameLocalIter gradSample αVal f wInit m i k q.1)‖ :=
            Finset.sum_comm
  have hint1 : Integrable (fun f : RRFrameOutcome M K calN E sFrame ↦
      ‖rrFrameNoiseErr gradSample αVal f wInit m‖) (rrFrameMeasure M K calN E sFrame) :=
    Integrable.of_finite
  have hint2 : Integrable (fun f : RRFrameOutcome M K calN E sFrame ↦
      (M * K : ℝ)⁻¹ * ∑ i : Fin M, ∑ q : Fin E, ∑ k ∈ mfaRRSubset f.perm i m,
        ‖miniBatchGrad gradSample m k (f.batches i k q).1
            (rrFrameLocalIter gradSample αVal f wInit m i k q.1) -
          clientGrad gradSample m k
            (rrFrameLocalIter gradSample αVal f wInit m i k q.1)‖)
      (rrFrameMeasure M K calN E sFrame) :=
    Integrable.of_finite
  refine (integral_mono hint1 hint2 hle_pt).trans ?_
  rw [rrFrameMeasure_def, TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul,
    ← Finset.mul_sum, mul_left_comm, Finset.sum_comm, Finset.mul_sum]
  have hswap : ∑ f : RRFrameOutcome M K calN E sFrame, ∑ i : Fin M, ∑ q : Fin E,
      ∑ k ∈ mfaRRSubset f.perm i m,
        ‖miniBatchGrad gradSample m k (f.batches i k q).1
            (rrFrameLocalIter gradSample αVal f wInit m i k q.1) -
          clientGrad gradSample m k
            (rrFrameLocalIter gradSample αVal f wInit m i k q.1)‖ =
      ∑ i : Fin M, ∑ q : Fin E, ∑ f : RRFrameOutcome M K calN E sFrame,
        ∑ k ∈ mfaRRSubset f.perm i m,
          ‖miniBatchGrad gradSample m k (f.batches i k q).1
              (rrFrameLocalIter gradSample αVal f wInit m i k q.1) -
            clientGrad gradSample m k
              (rrFrameLocalIter gradSample αVal f wInit m i k q.1)‖ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  have hsum_iq : (Fintype.card (RRFrameOutcome M K calN E sFrame) : ℝ)⁻¹ *
      ∑ f : RRFrameOutcome M K calN E sFrame, ∑ i : Fin M, ∑ q : Fin E,
        ∑ k ∈ mfaRRSubset f.perm i m,
          ‖miniBatchGrad gradSample m k (f.batches i k q).1
              (rrFrameLocalIter gradSample αVal f wInit m i k q.1) -
            clientGrad gradSample m k
              (rrFrameLocalIter gradSample αVal f wInit m i k q.1)‖ ≤
      ∑ _i : Fin M, ∑ _q : Fin E, (2 * (K : ℝ) * (((calN : ℝ) - sMin) / calN) *
        Real.sqrt (β₁ m + β₂ m * (G m) ^ 2)) := by
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    exact rrFrame_sum_norm_miniBatchGrad_sub_le hsMin hs hbound αVal wInit m hGlocal i q
  have hrew : ∫ f : RRFrameOutcome M K calN E sFrame,
      (M * K : ℝ)⁻¹ * ∑ i : Fin M, ∑ q : Fin E, ∑ k ∈ mfaRRSubset f.perm i m,
        ‖miniBatchGrad gradSample m k (f.batches i k q).1
            (rrFrameLocalIter gradSample αVal f wInit m i k q.1) -
          clientGrad gradSample m k
            (rrFrameLocalIter gradSample αVal f wInit m i k q.1)‖
      ∂uniformOn (Set.univ : Set (RRFrameOutcome M K calN E sFrame)) =
      (M * K : ℝ)⁻¹ * ((Fintype.card (RRFrameOutcome M K calN E sFrame) : ℝ)⁻¹ *
        ∑ f : RRFrameOutcome M K calN E sFrame, ∑ i : Fin M, ∑ q : Fin E,
          ∑ k ∈ mfaRRSubset f.perm i m,
            ‖miniBatchGrad gradSample m k (f.batches i k q).1
                (rrFrameLocalIter gradSample αVal f wInit m i k q.1) -
              clientGrad gradSample m k
                (rrFrameLocalIter gradSample αVal f wInit m i k q.1)‖) := by
    rw [TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul, ← Finset.mul_sum,
      mul_left_comm]
  calc
    (M * K : ℝ)⁻¹ * ∑ i : Fin M, (Fintype.card (RRFrameOutcome M K calN E sFrame) : ℝ)⁻¹ *
        ∑ f : RRFrameOutcome M K calN E sFrame, ∑ q : Fin E, ∑ k ∈ mfaRRSubset f.perm i m,
          ‖miniBatchGrad gradSample m k (f.batches i k q).1
              (rrFrameLocalIter gradSample αVal f wInit m i k q.1) -
            clientGrad gradSample m k
              (rrFrameLocalIter gradSample αVal f wInit m i k q.1)‖
      = (M * K : ℝ)⁻¹ * ((Fintype.card (RRFrameOutcome M K calN E sFrame) : ℝ)⁻¹ *
          ∑ f : RRFrameOutcome M K calN E sFrame, ∑ i : Fin M, ∑ q : Fin E,
            ∑ k ∈ mfaRRSubset f.perm i m,
              ‖miniBatchGrad gradSample m k (f.batches i k q).1
                  (rrFrameLocalIter gradSample αVal f wInit m i k q.1) -
                clientGrad gradSample m k
                  (rrFrameLocalIter gradSample αVal f wInit m i k q.1)‖) := by
          rw [← Finset.mul_sum, ← Finset.sum_comm]
    _ ≤ (M * K : ℝ)⁻¹ * ∑ _i : Fin M, ∑ _q : Fin E,
          (2 * (K : ℝ) * (((calN : ℝ) - sMin) / calN) *
            Real.sqrt (β₁ m + β₂ m * (G m) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_iq (by positivity)
    _ = 2 * (E : ℝ) * (((calN : ℝ) - sMin) / calN) *
          Real.sqrt (β₁ m + β₂ m * (G m) ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hMne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
          have hKne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
          field_simp [hMne, hKne]

/-- **Lemma 4 (`samplepaper.tex:352, 872`):** uniform-across-models variant of
`lemma4_noise_bound` replacing `β₁ m` and `β₂ m` by `β₁Max = sup_m β₁ m` and
`β₂Max = sup_m β₂ m`. -/
theorem lemma4_noise_bound_max {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E sMin : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hE : 1 ≤ E) (hsMin : 1 ≤ sMin)
    {sFrame : Fin M → ℕ} (hs : ∀ i : Fin M, sMin ≤ sFrame i ∧ sFrame i ≤ calN)
    {β₁ β₂ : Fin M → ℝ} {G : Fin M → ℝ}
    {gradSample : Fin M → Fin (M * K) → Fin calN → H → H}
    (hbound : HasPerSampleGradBound β₁ β₂ gradSample)
    (αVal : ℝ) (wInit : Fin M → H) (m : Fin M)
    (hGlocal : ∀ (f : RRFrameOutcome M K calN E sFrame) (i : Fin M) (k : Fin (M * K)),
      k ∈ mfaRRSubset f.perm i m → ∀ q : Fin E,
        HasBoundedStochGradAt gradSample m k (sFrame i) (G m)
          (rrFrameLocalIter gradSample αVal f wInit m i k q.1)) :
    let hne : (Finset.univ : Finset (Fin M)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)
    let β₁Max : ℝ := Finset.univ.sup' hne β₁
    let β₂Max : ℝ := Finset.univ.sup' hne β₂
    ∫ f : RRFrameOutcome M K calN E sFrame,
        ‖rrFrameNoiseErr gradSample αVal f wInit m‖
        ∂rrFrameMeasure M K calN E sFrame ≤
      2 * (E : ℝ) * (((calN : ℝ) - sMin) / calN) *
        Real.sqrt (β₁Max + β₂Max * (G m) ^ 2) := by
  intro hne β₁Max β₂Max
  have hbase := lemma4_noise_bound hM hK hE hsMin hs hbound αVal wInit m hGlocal
  have hβ₁_le : β₁ m ≤ β₁Max := Finset.le_sup' β₁ (Finset.mem_univ m)
  have hβ₂_le : β₂ m ≤ β₂Max := Finset.le_sup' β₂ (Finset.mem_univ m)
  have hrad_le : β₁ m + β₂ m * (G m) ^ 2 ≤ β₁Max + β₂Max * (G m) ^ 2 :=
    add_le_add hβ₁_le (mul_le_mul_of_nonneg_right hβ₂_le (sq_nonneg _))
  have hcoeff_nn : 0 ≤ 2 * (E : ℝ) * (((calN : ℝ) - sMin) / calN) := by
    have hs0 := hs ⟨0, hM⟩
    have hcalN_ge : (sMin : ℝ) ≤ calN := by exact_mod_cast hs0.1.trans hs0.2
    have hcalN_pos : (0 : ℝ) < calN := by exact_mod_cast hsMin.trans (hs0.1.trans hs0.2)
    have hfrac_nn : 0 ≤ ((calN : ℝ) - sMin) / calN :=
      div_nonneg (sub_nonneg.mpr hcalN_ge) hcalN_pos.le
    positivity
  exact hbase.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad_le) hcoeff_nn)

end Lemma4

end Papers.arxiv_2207_04330
