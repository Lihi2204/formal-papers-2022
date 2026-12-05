module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, Jessica Claridge, "The
   Capacity of a Finite Field Matrix Channel", arXiv:2210.14100,
   https://arxiv.org/abs/2210.14100, DOI: https://doi.org/10.1109/tit.2025.3536077. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14100.FixedFieldDimensions
public import Papers.arxiv_2210_14100.MatrixChannel

import Papers.arxiv_2210_14100.PosteriorUniformity

/-!
# Fixed-Field Capacity of the $k$-AMMC

This module formalizes the fixed-field ($\ell \to \infty$, fixed prime power $q$) channel capacity
bounds for the rank-$k$ Additive-Multiplicative Matrix Channel ($k$-AMMC) from Simon R. Blackburn
and Jessica Claridge, *The Capacity of a Finite Field Matrix Channel* (`arXiv:2210.14100`):

- Explicit finite-$\ell$ two-sided bounds on the base-$|F|$ Shannon entropy of the uniform
  distribution on $n \times m$ rank-$k$ matrices and on the posterior conditional entropy on the
  refined three-condition generic-dimensions concentration event.
- Explicit finite-$\ell$ two-sided bounds on the base-$q$ capacity of the $k$-AMMC over
  $\mathbb{F}_q$ (and universally over any finite field $F$), together with a concrete
  intended-domain positive-capacity witness.

## Main declarations

- `Papers.arxiv_2210_14100.eqn_hx_uniform_kAmmcChannel`: finite-$q$ uniform input-entropy
  sandwich $(m - k)k + n k - \log_{|F|} 4 \le H_{|F|}(\mathbf{X}) \le
  (m - k)k + n k + \log_{|F|} 4$.
- `Papers.arxiv_2210_14100.eqn_hxy_uniform_kAmmcChannel`: refined-event posterior
  conditional-entropy sandwich under uniform rank-$k$ input.
- `Papers.arxiv_2210_14100.thm_qfixed_k_ammc_capacity_field`: universal arbitrary-finite-field
  two-sided finite-$\ell$ capacity bounds for the $k$-AMMC across all finite fields `F : Type*`.
- `Papers.arxiv_2210_14100.thm_qfixed_k_ammc_capacity`: two-sided finite-$\ell$ capacity bounds
  for the $k$-AMMC over `PrimePowField q`.
- `Papers.arxiv_2210_14100.exists_thm_qfixed_k_ammc_capacity_positive_witness`: concrete
  intended-domain positive-capacity witness for `thm_qfixed_k_ammc_capacity`.

## Source correspondence

- `main.tex`:
  - , , , and
    :
    `Papers.arxiv_2210_14100.eqn_hx_uniform_kAmmcChannel`,
    `Papers.arxiv_2210_14100.eqn_hxy_uniform_kAmmcChannel`,
    `Papers.arxiv_2210_14100.thm_qfixed_k_ammc_capacity_field`,
    `Papers.arxiv_2210_14100.thm_qfixed_k_ammc_capacity`,
    `Papers.arxiv_2210_14100.exists_thm_qfixed_k_ammc_capacity_positive_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_14100

open InformationTheory Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix

/-! ### 1. Arithmetic, Logarithmic, and Joint-Event Helpers -/

section Helpers

private lemma sub_delta_add_min_eq_min {n m k t : ℕ} (hk : k ≤ m) (ht : t ≤ n) :
    t - (k + t - m) + min k (n - (t - (k + t - m))) = min (t + k) (min m n) := by
  omega

private lemma uniformFintype_congr_fintype {α : Type*} [Nonempty α] (i₁ i₂ : Fintype α)
    (s : Set α) :
    ((@PMF.uniformFintype α i₁ _).toOuterMeasure s).toReal =
      ((@PMF.uniformFintype α i₂ _).toOuterMeasure s).toReal := by
  cases Subsingleton.elim i₁ i₂
  rfl

private lemma scaling_regime_estimates {q : ℕ} (hq2 : 2 ≤ q) {ν μ τ : ℝ}
    (hν : ν ∈ Set.Ioo 0 1) (hμ : μ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    (hτ_le : τ ≤ min ν μ) {ℓ : ℕ}
    (hℓ : 16 + Real.sqrt (1 + (⌊τ * (ℓ : ℝ)⌋₊ : ℝ) + (⌊ν * (ℓ : ℝ)⌋₊ : ℝ)) +
      (q : ℝ) ^ 9 + (14 : ℝ) ^ 2 / (ν + μ) ^ 2 ≤ (ℓ : ℝ)) :
    let n : ℕ := ⌊ν * (ℓ : ℝ)⌋₊
    let m : ℕ := ⌊μ * (ℓ : ℝ)⌋₊
    let t : ℕ := ⌊τ * (ℓ : ℝ)⌋₊
    let L : ℝ := Real.logb q ℓ
    t ≤ min n m ∧ t ≤ ℓ ∧
      16 + Real.sqrt (1 + (t : ℝ) + (n : ℝ)) + (q : ℝ) ^ 9 < (ℓ : ℝ) ∧
      97 ≤ m + n ∧
      9 < L ∧ 3 * Real.sqrt L < L ∧
      Real.logb q 2 ≤ 1 ∧ Real.logb q 4 ≤ 2 := by
  intro n m t L
  have hq2_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hq1_r : (1 : ℝ) < (q : ℝ) := by linarith
  have hνμ_pos : 0 < ν + μ := by linarith [hν.1, hμ.1]
  have hνμ_lt : ν + μ < 2 := by linarith [hν.2, hμ.2]
  have hfrac_gt : 49 < (14 : ℝ) ^ 2 / (ν + μ) ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hνμ_pos)]
    nlinarith
  have hsqrt_nn : 0 ≤ Real.sqrt (1 + (t : ℝ) + (n : ℝ)) := Real.sqrt_nonneg _
  have hq9_pos : (0 : ℝ) < (q : ℝ) ^ 9 := by positivity
  have hℓ_strict : 16 + Real.sqrt (1 + (t : ℝ) + (n : ℝ)) + (q : ℝ) ^ 9 < (ℓ : ℝ) := by linarith
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have ht_le_min : t ≤ min n m := le_min
    (Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_left _ _))
      (Nat.cast_nonneg ℓ)))
    (Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_right _ _))
      (Nat.cast_nonneg ℓ)))
  have ht_le_ℓ : t ≤ ℓ := Nat.floor_le_of_le (by nlinarith [hτ.2])
  have hνμ_ℓ_gt : 98 < (ν + μ) * (ℓ : ℝ) := by
    have h1 : (14 : ℝ) ^ 2 / (ν + μ) ^ 2 ≤ (ℓ : ℝ) := by linarith
    have h2 : (14 : ℝ) ^ 2 / (ν + μ) ≤ (ν + μ) * (ℓ : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h1 hνμ_pos.le
      calc (14 : ℝ) ^ 2 / (ν + μ)
          = (ν + μ) * ((14 : ℝ) ^ 2 / (ν + μ) ^ 2) := by field_simp
        _ ≤ (ν + μ) * (ℓ : ℝ) := hmul
    have h3 : 98 < (14 : ℝ) ^ 2 / (ν + μ) := by
      rw [lt_div_iff₀ hνμ_pos]
      linarith
    linarith
  have hn_gt : ν * (ℓ : ℝ) - 1 < (n : ℝ) := Nat.sub_one_lt_floor (ν * (ℓ : ℝ))
  have hm_gt : μ * (ℓ : ℝ) - 1 < (m : ℝ) := Nat.sub_one_lt_floor (μ * (ℓ : ℝ))
  have hmn_gt_r : (96 : ℝ) < ((m + n : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    linarith
  have hmn_ge : 97 ≤ m + n := by
    have hlt : 96 < m + n := by exact_mod_cast hmn_gt_r
    omega
  have hq9_lt : (q : ℝ) ^ 9 < (ℓ : ℝ) := by linarith
  have h9_lt : 9 < L := by
    have hlog := (Real.strictMonoOn_logb hq1_r) hq9_pos hℓ_pos hq9_lt
    rwa [Real.logb_pow, Real.logb_self_eq_one hq1_r, mul_one, Nat.cast_ofNat] at hlog
  have h3sqrt_lt : 3 * Real.sqrt L < L := by
    have hsqrt_gt : 3 < Real.sqrt L := Real.lt_sqrt_of_sq_lt (by linarith)
    calc 3 * Real.sqrt L
        < Real.sqrt L * Real.sqrt L := mul_lt_mul_of_pos_right hsqrt_gt (by linarith)
      _ = L := Real.mul_self_sqrt (by linarith)
  have hlog2 : Real.logb q 2 ≤ 1 := by
    rw [Real.logb_le_iff_le_rpow hq1_r (by norm_num), Real.rpow_one]
    exact hq2_r
  have hlog4 : Real.logb q 4 ≤ 2 := by
    rw [Real.logb_le_iff_le_rpow hq1_r (by norm_num),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith
  exact ⟨ht_le_min, ht_le_ℓ, hℓ_strict, hmn_ge, h9_lt, h3sqrt_lt, hlog2, hlog4⟩

private noncomputable def qFixedRefinedSet (q n m k t ℓ : ℕ) : Set (ℕ × ℕ) :=
  let δ : ℕ := k + t - m
  let r₀ : ℕ := min (t + k) (min n m)
  let s₀ : ℕ := min k (n - (t - δ))
  let L : ℝ := Real.logb q ℓ
  let w1 : ℝ := 3 * Real.sqrt L
  let w2 : ℝ := 12 * L + w1
  {rs | (rs.1 : ℝ) ∈ Set.Icc ((r₀ : ℝ) - w2) (r₀ : ℝ) ∧
    (rs.2 : ℝ) ∈ Set.Icc ((s₀ : ℝ) - w2) ((s₀ : ℝ) + w1) ∧
    ((rs.1 : ℝ) - (rs.2 : ℝ)) ∈ Set.Icc (((t - δ : ℕ) : ℝ) - w1) ((t - δ : ℕ) : ℝ)}

private lemma toReal_channelJoint_qFixedRefinedSet_eq (F : Type*) [Field F] [Fintype F]
    {n m k t : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m) (ℓ : ℕ) :
    let _ : Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = k} := nonempty_matrix_rank_eq hk
    let uX := PMF.uniformFintype {M : Matrix (Fin n) (Fin m) F // M.rank = k}
    let W := kAmmcChannel F n m k t ht
    let J := channelJointPMF uX W
    let Ev : Set ({M : Matrix (Fin n) (Fin m) F // M.rank = k} × Matrix (Fin n) (Fin m) F) :=
      {z | (z.2.rank, Module.finrank F ↥(rowSpace z.1.1 ⊓ rowSpace z.2)) ∈
        qFixedRefinedSet (Fintype.card F) n m k t ℓ}
    (J.toOuterMeasure Ev).toReal = probQFixedGenericRefined F n m k t hk ht ℓ := by
  intro _ uX W J Ev
  let _ : Nonempty {W : Matrix (Fin n) (Fin m) F // W.rank = t} := nonempty_matrix_rank_eq ht
  have hbridge := toReal_toOuterMeasure_channelJoint_uniform_kAmmcChannel F n m k t hk ht Ev
  dsimp only at hbridge
  rw [hbridge, probQFixedGenericRefined_def]
  dsimp only
  rw [uniformFintype_congr_fintype _ _]
  rfl

end Helpers

/-! ### 2. Input Entropy, Conditional Entropy, and Fixed-Field $k$-AMMC Capacity -/

section QFixedKAmmcCapacity

/-- Uniform rank-$k$ input entropy sandwich: for any finite field $F$ and $k \le \min\{n, m\}$,
the base-$|F|$ Shannon entropy of the uniform distribution on $n \times m$ rank-$k$ matrices lies
between $(m - k)k + n k - \log_{|F|} 4$ and $(m - k)k + n k + \log_{|F|} 4$. -/
theorem eqn_hx_uniform_kAmmcChannel (F : Type*) [Field F] [Fintype F]
    {n m k : ℕ} (hk : k ≤ min n m) :
    let _ : Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = k} := nonempty_matrix_rank_eq hk
    let uX := PMF.uniformFintype {M : Matrix (Fin n) (Fin m) F // M.rank = k}
    (((m : ℝ) - k) * k + (n : ℝ) * k - Real.logb (Fintype.card F) 4 ≤
      pmfShannonEntropyReal uX / Real.log (Fintype.card F)) ∧
    (pmfShannonEntropyReal uX / Real.log (Fintype.card F) ≤
      ((m : ℝ) - k) * k + (n : ℝ) * k + Real.logb (Fintype.card F) 4) := by
  intro _ uX
  have hent : pmfShannonEntropyReal uX / Real.log (Fintype.card F) =
      Real.logb (Fintype.card F) (rankMatrixCount F n m k : ℝ) := by
    have h1 : pmfShannonEntropyReal uX =
        Real.log (Fintype.card {M : Matrix (Fin n) (Fin m) F // M.rank = k}) :=
      (pmfShannonEntropyReal_eq_log_card_iff uX).mpr rfl
    rw [h1, card_subtype_matrix_rank_eq, Real.logb]
  have halg : ((m : ℝ) - k) * k + (n : ℝ) * k = ((n + m - k) * k : ℝ) := by ring
  rw [hent, halg]
  exact ⟨sub_logb_four_le_logb_rankMatrixCount hk, logb_rankMatrixCount_le_add_logb_four hk⟩

/-- Posterior conditional-entropy sandwich on the refined concentration event: for any finite field
$F$, $k, t \le \min\{n, m\}$, and $\ell \in \mathbb{N}$, writing
$p = \mathrm{probQFixedGenericRefined}(F, n, m, k, t, \ell)$,
$r_0 = \min\{t + k, \min\{n, m\}\}$, $s_0 = \min\{k, n - (t - (k + t - m))\}$,
$M_0 = (r_0 - s_0)s_0 + (m - k)(k - s_0) + k n$, $w_1 = 3\sqrt{\log_{|F|} \ell}$, and
$w_2 = 12 \log_{|F|} \ell + w_1$, the base-$|F|$ conditional entropy under uniform rank-$k$ input
satisfies both lower and upper bounds in terms of $p$, $M_0$, $w_1$, and $w_2$. -/
theorem eqn_hxy_uniform_kAmmcChannel (F : Type*) [Field F] [Fintype F]
    {n m k t : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m) (ℓ : ℕ) :
    let _ : Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = k} := nonempty_matrix_rank_eq hk
    let _ : MeasurableSpace {M : Matrix (Fin n) (Fin m) F // M.rank = k} := ⊤
    let _ : MeasurableSpace (Matrix (Fin n) (Fin m) F) := ⊤
    let uX := PMF.uniformFintype {M : Matrix (Fin n) (Fin m) F // M.rank = k}
    let W := kAmmcChannel F n m k t ht
    let J := channelJointPMF uX W
    let p := probQFixedGenericRefined F n m k t hk ht ℓ
    let r₀ : ℕ := min (t + k) (min n m)
    let s₀ : ℕ := min k (n - (t - (k + t - m)))
    let M₀ : ℕ := (r₀ - s₀) * s₀ + (m - k) * (k - s₀) + k * n
    let L : ℝ := Real.logb (Fintype.card F) ℓ
    let w1 : ℝ := 3 * Real.sqrt L
    let w2 : ℝ := 12 * L + w1
    p * ((M₀ : ℝ) - (((r₀ - s₀ : ℕ) : ℝ) * w2 + (m : ℝ) * w1 +
        Real.logb (Fintype.card F) 4)) ≤
      condEntropyReal J.toMeasure / Real.log (Fintype.card F) ∧
    condEntropyReal J.toMeasure / Real.log (Fintype.card F) ≤
      Real.logb (Fintype.card F) 2 +
        p * (Real.logb (Fintype.card F) (k + 1) +
          ((M₀ : ℝ) + ((r₀ - s₀ : ℕ) : ℝ) * w1 + ((m - k : ℕ) : ℝ) * w2 +
            2 * Real.logb (Fintype.card F) 4)) +
        (1 - p) * (m * n : ℝ) := by
  intro _ mX mY uX W J p r₀ s₀ M₀ L w1 w2
  let _ := mX; let _ := mY
  have hkm : k ≤ m := hk.trans (Nat.min_le_right n m)
  have htn : t ≤ n := ht.trans (Nat.min_le_left n m)
  have hsub_eq : r₀ - s₀ = t - (k + t - m) := by
    have h := sub_delta_add_min_eq_min hkm htn
    dsimp only [r₀, s₀]
    omega
  have hs₀_le_r₀ : s₀ ≤ r₀ := by
    have h := sub_delta_add_min_eq_min hkm htn
    dsimp only [r₀, s₀]
    omega
  have hs₀_le_k : s₀ ≤ k := Nat.min_le_left _ _
  have hM₀_cast : (M₀ : ℝ) =
      ((r₀ - s₀ : ℕ) : ℝ) * (s₀ : ℝ) + ((m - k : ℕ) : ℝ) * ((k : ℝ) - (s₀ : ℝ)) +
        (k : ℝ) * (n : ℝ) := by
    dsimp only [M₀]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hs₀_le_k]
  set G := qFixedRefinedSet (Fintype.card F) n m k t ℓ
  set lowVal : ℝ := (M₀ : ℝ) -
    (((r₀ - s₀ : ℕ) : ℝ) * w2 + (m : ℝ) * w1 + Real.logb (Fintype.card F) 4)
  set upVal : ℝ := (M₀ : ℝ) +
    ((r₀ - s₀ : ℕ) : ℝ) * w1 + ((m - k : ℕ) : ℝ) * w2 + 2 * Real.logb (Fintype.card F) 4
  have hlow := le_condEntropyBase_uniform_kAmmcChannel F hk ht G lowVal
  have hup := condEntropyBase_uniform_kAmmcChannel_le F hk ht G
    (Finset.range (k + 1)) Finset.nonempty_range_add_one upVal
  dsimp only at hlow hup
  rw [toReal_channelJoint_qFixedRefinedSet_eq F hk ht ℓ] at hlow hup
  rw [Finset.card_range, Nat.cast_add, Nat.cast_one] at hup
  have hpt : ∀ z ∈ J.support ∩
      {z : {M : Matrix (Fin n) (Fin m) F // M.rank = k} × Matrix (Fin n) (Fin m) F |
        (z.2.rank, Module.finrank F ↥(rowSpace z.1.1 ⊓ rowSpace z.2)) ∈ G},
      Module.finrank F ↥(rowSpace z.1.1 ⊓ rowSpace z.2) ∈ Finset.range (k + 1) ∧
      lowVal ≤ Real.logb (Fintype.card F)
        (kAmmcFiberCount F n m k z.2.rank
          (Module.finrank F ↥(rowSpace z.1.1 ⊓ rowSpace z.2)) : ℝ) ∧
      Real.logb (Fintype.card F)
        (kAmmcFiberCount F n m k z.2.rank
          (Module.finrank F ↥(rowSpace z.1.1 ⊓ rowSpace z.2)) : ℝ) ≤ upVal := by
    rintro ⟨X, Y⟩ ⟨_, hzG⟩
    set r' : ℕ := Y.rank
    set s' : ℕ := Module.finrank F ↥(rowSpace X.1 ⊓ rowSpace Y)
    have hne : Nonempty {X' : {M : Matrix (Fin n) (Fin m) F // M.rank = k} //
        Module.finrank F ↥(rowSpace X'.1 ⊓ rowSpace Y) = s'} := ⟨⟨X, rfl⟩⟩
    have hs'_le_k : s' ≤ k := by
      have h1 := Submodule.finrank_mono (inf_le_left : rowSpace X.1 ⊓ rowSpace Y ≤ rowSpace X.1)
      rwa [finrank_rowSpace, X.2] at h1
    have hs'_le_r' : s' ≤ r' := by
      dsimp only [r', s']
      rw [← finrank_rowSpace Y]
      exact Submodule.finrank_mono inf_le_right
    obtain ⟨_, hs'_icc, hrs'_icc⟩ :
        (r' : ℝ) ∈ Set.Icc ((r₀ : ℝ) - w2) (r₀ : ℝ) ∧
        (s' : ℝ) ∈ Set.Icc ((s₀ : ℝ) - w2) ((s₀ : ℝ) + w1) ∧
        ((r' : ℝ) - (s' : ℝ)) ∈ Set.Icc (((r₀ - s₀ : ℕ) : ℝ) - w1) ((r₀ - s₀ : ℕ) : ℝ) := by
      change (r' : ℝ) ∈ Set.Icc ((r₀ : ℝ) - w2) (r₀ : ℝ) ∧
        (s' : ℝ) ∈ Set.Icc ((s₀ : ℝ) - w2) ((s₀ : ℝ) + w1) ∧
        ((r' : ℝ) - (s' : ℝ)) ∈
          Set.Icc (((t - (k + t - m) : ℕ) : ℝ) - w1) ((t - (k + t - m) : ℕ) : ℝ) at hzG
      rwa [← hsub_eq] at hzG
    have hE'_cast : (((r' - s') * s' + (m - k) * (k - s') + k * n : ℕ) : ℝ) =
        ((r' : ℝ) - (s' : ℝ)) * (s' : ℝ) + ((m - k : ℕ) : ℝ) * ((k : ℝ) - (s' : ℝ)) +
          (k : ℝ) * (n : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub hs'_le_r', Nat.cast_sub hs'_le_k]
    have hfib_low := sub_logb_four_le_logb_kAmmcFiberCount F hk (Y := Y) (s' := s') hne
    have hfib_up := logb_kAmmcFiberCount_le_add_two_logb_four F hk (Y := Y) (s' := s') hne
    have hE_low : (M₀ : ℝ) - (((r₀ - s₀ : ℕ) : ℝ) * w2 + (m : ℝ) * w1) ≤
        (((r' - s') * s' + (m - k) * (k - s') + k * n : ℕ) : ℝ) := by
      rw [hE'_cast, hM₀_cast]
      have hw1_nn : 0 ≤ w1 := by dsimp only [w1]; positivity
      have h1 : (((r₀ - s₀ : ℕ) : ℝ) - w1) * (s' : ℝ) ≤
          ((r' : ℝ) - (s' : ℝ)) * (s' : ℝ) :=
        mul_le_mul_of_nonneg_right hrs'_icc.1 (Nat.cast_nonneg s')
      have h2 : ((r₀ - s₀ : ℕ) : ℝ) * ((s₀ : ℝ) - w2) ≤
          ((r₀ - s₀ : ℕ) : ℝ) * (s' : ℝ) :=
        mul_le_mul_of_nonneg_left hs'_icc.1 (Nat.cast_nonneg _)
      have h3 : w1 * (s' : ℝ) ≤ w1 * (k : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hs'_le_k) hw1_nn
      have h4 : ((m - k : ℕ) : ℝ) * ((k : ℝ) - (s₀ : ℝ) - w1) ≤
          ((m - k : ℕ) : ℝ) * ((k : ℝ) - (s' : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith [hs'_icc.2]) (Nat.cast_nonneg _)
      have hmk_eq : ((m - k : ℕ) : ℝ) + (k : ℝ) = (m : ℝ) := by
        rw [Nat.cast_sub hkm]; ring
      have hlin1 : ((r₀ - s₀ : ℕ) : ℝ) * (s₀ : ℝ) - ((r₀ - s₀ : ℕ) : ℝ) * w2 - w1 * (k : ℝ) ≤
          ((r' : ℝ) - (s' : ℝ)) * (s' : ℝ) := by
        linarith [show (((r₀ - s₀ : ℕ) : ℝ) - w1) * (s' : ℝ) =
            ((r₀ - s₀ : ℕ) : ℝ) * (s' : ℝ) - w1 * (s' : ℝ) by ring,
          show ((r₀ - s₀ : ℕ) : ℝ) * ((s₀ : ℝ) - w2) =
            ((r₀ - s₀ : ℕ) : ℝ) * (s₀ : ℝ) - ((r₀ - s₀ : ℕ) : ℝ) * w2 by ring]
      have hlin2 : ((m - k : ℕ) : ℝ) * ((k : ℝ) - (s₀ : ℝ)) - ((m - k : ℕ) : ℝ) * w1 ≤
          ((m - k : ℕ) : ℝ) * ((k : ℝ) - (s' : ℝ)) := by
        linarith [show ((m - k : ℕ) : ℝ) * ((k : ℝ) - (s₀ : ℝ) - w1) =
          ((m - k : ℕ) : ℝ) * ((k : ℝ) - (s₀ : ℝ)) - ((m - k : ℕ) : ℝ) * w1 by ring]
      have hlin3 : w1 * (k : ℝ) + ((m - k : ℕ) : ℝ) * w1 = (m : ℝ) * w1 := by
        rw [← hmk_eq]; ring
      linarith
    have hE_up : (((r' - s') * s' + (m - k) * (k - s') + k * n : ℕ) : ℝ) ≤
        (M₀ : ℝ) + ((r₀ - s₀ : ℕ) : ℝ) * w1 + ((m - k : ℕ) : ℝ) * w2 := by
      rw [hE'_cast, hM₀_cast]
      have h1 : ((r' : ℝ) - (s' : ℝ)) * (s' : ℝ) ≤
          ((r₀ - s₀ : ℕ) : ℝ) * (s' : ℝ) :=
        mul_le_mul_of_nonneg_right hrs'_icc.2 (Nat.cast_nonneg s')
      have h2 : ((r₀ - s₀ : ℕ) : ℝ) * (s' : ℝ) ≤
          ((r₀ - s₀ : ℕ) : ℝ) * ((s₀ : ℝ) + w1) :=
        mul_le_mul_of_nonneg_left hs'_icc.2 (Nat.cast_nonneg _)
      have h3 : ((m - k : ℕ) : ℝ) * ((k : ℝ) - (s' : ℝ)) ≤
          ((m - k : ℕ) : ℝ) * ((k : ℝ) - (s₀ : ℝ) + w2) :=
        mul_le_mul_of_nonneg_left (by linarith [hs'_icc.1]) (Nat.cast_nonneg _)
      linarith
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hs'_le_k), ?_, ?_⟩
    · dsimp only [lowVal]; linarith
    · dsimp only [upVal]; linarith
  exact ⟨by simpa only [p, J, uX, W] using hlow fun z hz ↦ (hpt z hz).2.1,
    by simpa only [p, J, uX, W] using hup fun z hz ↦ ⟨(hpt z hz).1, (hpt z hz).2.2⟩⟩

/-- Universal arbitrary-finite-field two-sided finite-$\ell$ capacity bounds for the $k$-AMMC:
for any finite field $F$, $\nu, \mu, \tau \in (0, 1)$ with $\tau \le \min\{\nu, \mu\}$,
positive integer $\ell$, $n = \lfloor \nu \ell \rfloor$, $m = \lfloor \mu \ell \rfloor$,
$t = \lfloor \tau \ell \rfloor$, $k \le \min\{n, m\}$, $\delta = \max\{0, k + t - m\}$,
$r = \min\{t + k, m, n\}$, $s = \min\{k, n + \delta - t\}$, and $f = 13 \log_{|F|} \ell$,
whenever $16 + \sqrt{1 + t + n} + |F|^9 + 14^2 / (\nu + \mu)^2 \le \ell$, the base-$|F|$ capacity
of the $k$-AMMC over $F$ lies between
$(m + s - k - r)s - (2(m + n)f + (m + n)^2 / \ell^3 + \log_{|F|} 4)$ and
$(m + s - k - r)s + ((m + n)f + \log_{|F|} 4 + 4(m + n)^2 / \ell^3)$. -/
theorem thm_qfixed_k_ammc_capacity_field (F : Type*) [Field F] [Fintype F]
    {ν μ τ : ℝ} (hν : ν ∈ Set.Ioo 0 1) (hμ : μ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    (hτ_le : τ ≤ min ν μ) {ℓ : ℕ} (hℓ0 : 0 < ℓ) :
    let n : ℕ := ⌊ν * (ℓ : ℝ)⌋₊
    let m : ℕ := ⌊μ * (ℓ : ℝ)⌋₊
    let t : ℕ := ⌊τ * (ℓ : ℝ)⌋₊
    ∀ {k : ℕ} (hk : k ≤ min n m),
      let δ : ℤ := max 0 ((k : ℤ) + t - m)
      let r : ℤ := min ((t : ℤ) + k) (min m n)
      let s : ℤ := min k ((n : ℤ) + δ - t)
      let f : ℝ := 13 * Real.logb (Fintype.card F) ℓ
      (16 + Real.sqrt (1 + (t : ℝ) + (n : ℝ)) + (Fintype.card F : ℝ) ^ 9 +
          (14 : ℝ) ^ 2 / (ν + μ) ^ 2 ≤ (ℓ : ℝ)) →
        let ht : t ≤ min n m := le_min
          (Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_left _ _))
            (Nat.cast_nonneg ℓ)))
          (Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_right _ _))
            (Nat.cast_nonneg ℓ)))
        let _ : Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = k} := nonempty_matrix_rank_eq hk
        ((((m : ℤ) + s - k - r) * s : ℝ) -
            (2 * ((m + n : ℕ) : ℝ) * f + ((m + n : ℕ) : ℝ) ^ 2 / (ℓ : ℝ) ^ 3 +
              Real.logb (Fintype.card F) 4) ≤
          infoCapacityBase (Fintype.card F) (kAmmcChannel F n m k t ht)) ∧
        (infoCapacityBase (Fintype.card F) (kAmmcChannel F n m k t ht) ≤
          (((m : ℤ) + s - k - r) * s : ℝ) +
            (((m + n : ℕ) : ℝ) * f + Real.logb (Fintype.card F) 4 +
              4 * ((m + n : ℕ) : ℝ) ^ 2 / (ℓ : ℝ) ^ 3)) := by
  intro n m t k hk δ r s f hℓ ht _
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Nat.succ_le_of_lt Fintype.one_lt_card
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast Fintype.one_lt_card
  obtain ⟨_, ht_le_ℓ, hℓ_strict, hmn97, h9_lt, hw1_lt, hlog2_le, hlog4_le⟩ :=
    scaling_regime_estimates hq2 hν hμ hτ hτ_le hℓ
  set L : ℝ := Real.logb q ℓ
  have hf_eq : f = 13 * L := rfl
  have hf_gt : 117 < f := by rw [hf_eq]; linarith
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ0
  have hlog4_nn : 0 ≤ Real.logb q 4 := Real.logb_nonneg hq1 (by norm_num)
  have hmn_ge_r : (97 : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast hmn97
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hk0 : k = 0 := by have := hk.trans (Nat.min_le_right n m); omega
    have ht0 : t = 0 := by have := ht.trans (Nat.min_le_right n m); omega
    have hs0 : s = 0 := by dsimp only [s, δ]; omega
    have hcard1 : Fintype.card {M : Matrix (Fin n) (Fin m) F // M.rank = k} = 1 := by
      rw [card_subtype_matrix_rank_eq, rankMatrixCount_eq, hm0, hk0]
      simp
    have hcap_le : infoCapacityBase (q : ℝ) (kAmmcChannel F n m k t ht) ≤ 0 := by
      have h1 := infoCapacityBase_le_logb_card_left hq1 (kAmmcChannel F n m k t ht)
      rwa [hcard1, Nat.cast_one, Real.logb_one] at h1
    have hcap_eq : infoCapacityBase (q : ℝ) (kAmmcChannel F n m k t ht) = 0 :=
      le_antisymm hcap_le (infoCapacityBase_nonneg hq1 _)
    have hmain0 : (((m : ℤ) + s - k - r) * s : ℝ) = 0 := by rw [hs0]; simp
    rw [hcap_eq, hmain0]
    constructor
    · have hpos : 0 ≤ 2 * ((m + n : ℕ) : ℝ) * f + ((m + n : ℕ) : ℝ) ^ 2 / (ℓ : ℝ) ^ 3 +
          Real.logb q 4 := by positivity
      linarith
    · have hpos : 0 ≤ ((m + n : ℕ) : ℝ) * f + Real.logb q 4 +
          4 * ((m + n : ℕ) : ℝ) ^ 2 / (ℓ : ℝ) ^ 3 := by positivity
      linarith
  · let _ : MeasurableSpace {M : Matrix (Fin n) (Fin m) F // M.rank = k} := ⊤
    let _ : MeasurableSpace (Matrix (Fin n) (Fin m) F) := ⊤
    have _ : MeasurableSingletonClass {M : Matrix (Fin n) (Fin m) F // M.rank = k} :=
      ⟨fun _ ↦ trivial⟩
    have _ : MeasurableSingletonClass (Matrix (Fin n) (Fin m) F) := ⟨fun _ ↦ trivial⟩
    set uX := PMF.uniformFintype {M : Matrix (Fin n) (Fin m) F // M.rank = k}
    set W := kAmmcChannel F n m k t ht
    set J := channelJointPMF uX W
    have hcap_eq : infoCapacityBase (q : ℝ) W =
        pmfShannonEntropyReal uX / Real.log (q : ℝ) -
          condEntropyReal J.toMeasure / Real.log (q : ℝ) := by
      rw [channelCapacityBase_kAmmcChannel_eq_uniform F (q : ℝ) hk ht,
        channelMutualInfoBase_eq_input_sub_condEntropyReal_div, sub_div]
    obtain ⟨hhx_low, hhx_up⟩ := eqn_hx_uniform_kAmmcChannel F hk
    obtain ⟨hhxy_low, hhxy_up⟩ := eqn_hxy_uniform_kAmmcChannel F hk ht ℓ
    set p : ℝ := probQFixedGenericRefined F n m k t hk ht ℓ
    have hp_gt : 1 - 1 / (ℓ : ℝ) ^ 3 < p :=
      one_sub_inv_pow_three_lt_probQFixedGenericRefined hk ht hℓ_strict ht_le_ℓ
    have hp_le1 : p ≤ 1 := probQFixedGenericRefined_le_one F n m k t hk ht ℓ
    have hp_nn : 0 ≤ p := by
      have h1 : (1 : ℝ) ≤ (ℓ : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hℓ0)
      have h2 : 1 / (ℓ : ℝ) ^ 3 ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
      linarith
    have h1mp_nn : 0 ≤ 1 - p := by linarith
    have h1mp_le : 1 - p ≤ 1 / (ℓ : ℝ) ^ 3 := by linarith
    set r₀ : ℕ := min (t + k) (min n m)
    set s₀ : ℕ := min k (n - (t - (k + t - m)))
    set M₀ : ℕ := (r₀ - s₀) * s₀ + (m - k) * (k - s₀) + k * n
    set w1 : ℝ := 3 * Real.sqrt L
    set w2 : ℝ := 12 * L + w1
    have hkm : k ≤ m := hk.trans (Nat.min_le_right n m)
    have hkn : k ≤ n := hk.trans (Nat.min_le_left n m)
    have htn : t ≤ n := ht.trans (Nat.min_le_left n m)
    have hr₀_eq : (r₀ : ℤ) = r := by dsimp only [r₀, r]; omega
    have hs₀_eq : (s₀ : ℤ) = s := by dsimp only [s₀, s, δ]; omega
    have hrs₀_le_n : r₀ - s₀ ≤ n := by
      have h := sub_delta_add_min_eq_min hkm htn
      dsimp only [r₀, s₀]
      omega
    have hs₀_le_r₀ : s₀ ≤ r₀ := by
      have h := sub_delta_add_min_eq_min hkm htn
      dsimp only [r₀, s₀]
      omega
    have hs₀_le_k : s₀ ≤ k := Nat.min_le_left _ _
    have hM₀_main : (((m : ℝ) - k) * k + (n : ℝ) * k) - (M₀ : ℝ) =
        (((m : ℤ) + s - k - r) * s : ℝ) := by
      have hM_int : (M₀ : ℤ) = (r - s) * s + ((m : ℤ) - k) * ((k : ℤ) - s) + (k : ℤ) * n := by
        dsimp only [M₀]
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sub hs₀_le_r₀, Nat.cast_sub hkm, Nat.cast_sub hs₀_le_k, hr₀_eq, hs₀_eq]
      have hM_r : (M₀ : ℝ) =
          (((r - s) * s + ((m : ℤ) - k) * ((k : ℤ) - s) + (k : ℤ) * n : ℤ) : ℝ) := by
        exact_mod_cast hM_int
      rw [hM_r]
      push_cast
      ring
    have hw2_lt_f : w2 < f := by dsimp only [w2, f]; linarith
    have hw1_nn : 0 ≤ w1 := by dsimp only [w1]; positivity
    have hk1_le_ℓ : k + 1 ≤ ℓ := by
      have hm_lt : m < ℓ := by
        have h1 : (m : ℝ) ≤ μ * (ℓ : ℝ) := Nat.floor_le (mul_nonneg hμ.1.le hℓ_pos.le)
        have h2 : μ * (ℓ : ℝ) < (ℓ : ℝ) := by nlinarith [hμ.2]
        exact_mod_cast h1.trans_lt h2
      omega
    have hlog_k1 : Real.logb q (k + 1 : ℝ) ≤ L := by
      have hc : (k : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast hk1_le_ℓ
      exact Real.logb_le_logb_of_le hq1 (by positivity) hc
    have hcond_up : condEntropyReal J.toMeasure / Real.log (q : ℝ) ≤
        (M₀ : ℝ) + 2 * ((m + n : ℕ) : ℝ) * f + ((m + n : ℕ) : ℝ) ^ 2 / (ℓ : ℝ) ^ 3 := by
      set B_up : ℝ := Real.logb q (k + 1 : ℝ) +
        ((M₀ : ℝ) + ((r₀ - s₀ : ℕ) : ℝ) * w1 + ((m - k : ℕ) : ℝ) * w2 + 2 * Real.logb q 4)
      have hB_nn : 0 ≤ B_up := by
        have hlk_nn : 0 ≤ Real.logb q (k + 1 : ℝ) :=
          Real.logb_nonneg hq1 (by linarith [Nat.cast_nonneg (α := ℝ) k])
        have hw2_nn : 0 ≤ w2 := by dsimp only [w2]; linarith [h9_lt, hw1_nn]
        dsimp only [B_up]
        positivity
      have hpB_le : p * B_up ≤ B_up := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hp_le1 hB_nn
      have hmn_prod : (1 - p) * (m * n : ℝ) ≤ ((m + n : ℕ) : ℝ) ^ 2 / (ℓ : ℝ) ^ 3 := by
        have hmn_sq : (m * n : ℝ) ≤ ((m + n : ℕ) : ℝ) ^ 2 := by
          have hnat : m * n ≤ (m + n) ^ 2 := by
            rw [sq]
            exact Nat.mul_le_mul (Nat.le_add_right m n) (Nat.le_add_left n m)
          exact_mod_cast hnat
        calc (1 - p) * (m * n : ℝ)
            ≤ (1 / (ℓ : ℝ) ^ 3) * ((m + n : ℕ) : ℝ) ^ 2 :=
              mul_le_mul h1mp_le hmn_sq (by positivity) (by positivity)
          _ = ((m + n : ℕ) : ℝ) ^ 2 / (ℓ : ℝ) ^ 3 := by ring
      have hrs_w1 : ((r₀ - s₀ : ℕ) : ℝ) * w1 ≤ (n : ℝ) * L :=
        mul_le_mul (by exact_mod_cast hrs₀_le_n) hw1_lt.le hw1_nn (Nat.cast_nonneg n)
      have hmk_w2 : ((m - k : ℕ) : ℝ) * w2 ≤ (m : ℝ) * f :=
        mul_le_mul (by exact_mod_cast Nat.sub_le m k) hw2_lt_f.le
          (by dsimp only [w2]; linarith [h9_lt, hw1_nn]) (Nat.cast_nonneg m)
      have hmn_add : ((m + n : ℕ) : ℝ) = (m : ℝ) + (n : ℝ) := Nat.cast_add m n
      have hstep1 : condEntropyReal J.toMeasure / Real.log (q : ℝ) ≤
          Real.logb q 2 + p * B_up + (1 - p) * (m * n : ℝ) := hhxy_up
      have hstep2 : Real.logb q 2 + p * B_up + (1 - p) * (m * n : ℝ) ≤
          Real.logb q 2 + B_up + ((m + n : ℕ) : ℝ) ^ 2 / (ℓ : ℝ) ^ 3 := by
        linarith [hpB_le, hmn_prod]
      have hstep3 : Real.logb q 2 + B_up + ((m + n : ℕ) : ℝ) ^ 2 / (ℓ : ℝ) ^ 3 ≤
          (M₀ : ℝ) + 2 * ((m + n : ℕ) : ℝ) * f + ((m + n : ℕ) : ℝ) ^ 2 / (ℓ : ℝ) ^ 3 := by
        have hmn_L_ge : 97 * L ≤ ((m + n : ℕ) : ℝ) * L :=
          mul_le_mul_of_nonneg_right hmn_ge_r (by linarith [h9_lt])
        have hm_L_nn : 0 ≤ (m : ℝ) * L :=
          mul_nonneg (Nat.cast_nonneg m) (by linarith [h9_lt])
        have hn_L_nn : 0 ≤ (n : ℝ) * L :=
          mul_nonneg (Nat.cast_nonneg n) (by linarith [h9_lt])
        have hlin_f : ((m + n : ℕ) : ℝ) * f = 13 * (((m : ℝ) * L) + ((n : ℝ) * L)) := by
          rw [hmn_add, hf_eq]; ring
        have hmn_L_eq : ((m + n : ℕ) : ℝ) * L = (m : ℝ) * L + (n : ℝ) * L := by
          rw [hmn_add]; ring
        dsimp only [B_up]
        rw [hf_eq] at hmk_w2
        linarith [hlog2_le, hlog4_le, hlog_k1, hrs_w1, hmk_w2, h9_lt, hmn_L_ge, hm_L_nn, hn_L_nn,
          hlin_f, hmn_L_eq]
      exact hstep1.trans (hstep2.trans hstep3)
    have hcond_low :
        (M₀ : ℝ) - ((m + n : ℕ) : ℝ) * f - 4 * ((m + n : ℕ) : ℝ) ^ 2 / (ℓ : ℝ) ^ 3 ≤
          condEntropyReal J.toMeasure / Real.log (q : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have hrs_w2 : ((r₀ - s₀ : ℕ) : ℝ) * w2 ≤ (n : ℝ) * f :=
        mul_le_mul (by exact_mod_cast hrs₀_le_n) hw2_lt_f.le
          (by dsimp only [w2]; linarith [h9_lt, hw1_nn]) (Nat.cast_nonneg n)
      have hm_w1 : (m : ℝ) * w1 ≤ (m : ℝ) * L :=
        mul_le_mul_of_nonneg_left hw1_lt.le (Nat.cast_nonneg m)
      have herr_le : ((r₀ - s₀ : ℕ) : ℝ) * w2 + (m : ℝ) * w1 + Real.logb q 4 ≤
          ((m + n : ℕ) : ℝ) * f := by
        have hmL_ge : L ≤ (m : ℝ) * L := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hm1 (by linarith [h9_lt])
        have hlin_f : ((m + n : ℕ) : ℝ) * f = 13 * ((m : ℝ) * L) + (n : ℝ) * f := by
          rw [Nat.cast_add, hf_eq]; ring
        linarith [hlog4_le, h9_lt, hmL_ge, hrs_w2, hm_w1, hlin_f]
      have hstep_hxy :
          p * ((M₀ : ℝ) - (((r₀ - s₀ : ℕ) : ℝ) * w2 + (m : ℝ) * w1 + Real.logb q 4)) ≤
            condEntropyReal J.toMeasure / Real.log (q : ℝ) := hhxy_low
      have hp_low2 : p * ((M₀ : ℝ) - ((m + n : ℕ) : ℝ) * f) ≤
          condEntropyReal J.toMeasure / Real.log (q : ℝ) := by
        have hmul : p * ((M₀ : ℝ) - ((m + n : ℕ) : ℝ) * f) ≤
            p * ((M₀ : ℝ) - (((r₀ - s₀ : ℕ) : ℝ) * w2 + (m : ℝ) * w1 + Real.logb q 4)) :=
          mul_le_mul_of_nonneg_left (by linarith [herr_le]) hp_nn
        exact hmul.trans hstep_hxy
      rcases le_or_gt ((M₀ : ℝ) - ((m + n : ℕ) : ℝ) * f) 0 with hL_neg | hL_pos
      · have hce_nn : 0 ≤ condEntropyReal J.toMeasure / Real.log (q : ℝ) :=
          div_nonneg (condEntropyReal_nonneg _) (Real.log_pos hq1).le
        have htail_nn : 0 ≤ 4 * ((m + n : ℕ) : ℝ) ^ 2 / (ℓ : ℝ) ^ 3 := by positivity
        linarith
      · have hM₀_le : (M₀ : ℝ) ≤ 4 * ((m + n : ℕ) : ℝ) ^ 2 := by
          have h1 : r₀ - s₀ ≤ n := hrs₀_le_n
          have h2 : s₀ ≤ m := hs₀_le_k.trans hkm
          have h3 : m - k ≤ m := Nat.sub_le m k
          have h4 : k - s₀ ≤ m := (Nat.sub_le k s₀).trans hkm
          have hnat : M₀ ≤ 4 * (m + n) ^ 2 := by
            have ha : M₀ ≤ n * m + m * m + m * n := by
              dsimp only [M₀]
              exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul h1 h2) (Nat.mul_le_mul h3 h4))
                (Nat.mul_le_mul hkm (le_refl n))
            have hb : n * m + m * m + m * n ≤ 4 * (m + n) ^ 2 := by
              rw [sq]
              calc n * m + m * m + m * n
                  ≤ (m + n) * (m + n) + (m + n) * (m + n) + (m + n) * (m + n) :=
                    Nat.add_le_add
                      (Nat.add_le_add
                        (Nat.mul_le_mul (Nat.le_add_left n m) (Nat.le_add_right m n))
                        (Nat.mul_le_mul (Nat.le_add_right m n) (Nat.le_add_right m n)))
                      (Nat.mul_le_mul (Nat.le_add_right m n) (Nat.le_add_left n m))
                _ ≤ 4 * ((m + n) * (m + n)) := by omega
            exact ha.trans hb
          exact_mod_cast hnat
        have hL_le : (M₀ : ℝ) - ((m + n : ℕ) : ℝ) * f ≤ 4 * ((m + n : ℕ) : ℝ) ^ 2 := by
          have hmnf_nn : 0 ≤ ((m + n : ℕ) : ℝ) * f :=
            mul_nonneg (Nat.cast_nonneg _) (by linarith [hf_gt])
          linarith
        have hp_mul_ge :
            (1 - 1 / (ℓ : ℝ) ^ 3) * ((M₀ : ℝ) - ((m + n : ℕ) : ℝ) * f) ≤
              p * ((M₀ : ℝ) - ((m + n : ℕ) : ℝ) * f) :=
          mul_le_mul_of_nonneg_right hp_gt.le hL_pos.le
        have hsub_ge :
            (M₀ : ℝ) - ((m + n : ℕ) : ℝ) * f - 4 * ((m + n : ℕ) : ℝ) ^ 2 / (ℓ : ℝ) ^ 3 ≤
              (1 - 1 / (ℓ : ℝ) ^ 3) * ((M₀ : ℝ) - ((m + n : ℕ) : ℝ) * f) := by
          have hdiv_le :
              (1 / (ℓ : ℝ) ^ 3) * ((M₀ : ℝ) - ((m + n : ℕ) : ℝ) * f) ≤
                4 * ((m + n : ℕ) : ℝ) ^ 2 / (ℓ : ℝ) ^ 3 := by
            calc (1 / (ℓ : ℝ) ^ 3) * ((M₀ : ℝ) - ((m + n : ℕ) : ℝ) * f)
                ≤ (1 / (ℓ : ℝ) ^ 3) * (4 * ((m + n : ℕ) : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_left hL_le (by positivity)
              _ = 4 * ((m + n : ℕ) : ℝ) ^ 2 / (ℓ : ℝ) ^ 3 := by ring
          linarith [show (1 - 1 / (ℓ : ℝ) ^ 3) * ((M₀ : ℝ) - ((m + n : ℕ) : ℝ) * f) =
            ((M₀ : ℝ) - ((m + n : ℕ) : ℝ) * f) -
              (1 / (ℓ : ℝ) ^ 3) * ((M₀ : ℝ) - ((m + n : ℕ) : ℝ) * f) by ring]
        exact hsub_ge.trans (hp_mul_ge.trans hp_low2)
    have hhx_l : ((m : ℝ) - k) * k + (n : ℝ) * k - Real.logb q 4 ≤
        pmfShannonEntropyReal uX / Real.log (q : ℝ) := hhx_low
    have hhx_u : pmfShannonEntropyReal uX / Real.log (q : ℝ) ≤
        ((m : ℝ) - k) * k + (n : ℝ) * k + Real.logb q 4 := hhx_up
    rw [hcap_eq]
    exact ⟨by linarith [hhx_l, hcond_up, hM₀_main],
      by linarith [hhx_u, hcond_low, hM₀_main]⟩

/-- Fixed-field capacity bounds for the $k$-AMMC: let $q$ be a fixed prime power,
$\nu, \mu, \tau \in (0, 1)$ with $\tau \le \min\{\nu, \mu\}$, and $\ell$ a positive integer. Set
$n = \lfloor \nu \ell \rfloor$, $m = \lfloor \mu \ell \rfloor$, and
$t = \lfloor \tau \ell \rfloor$. For $0 \le k \le \min\{n, m\}$, let
$\delta = \max\{0, k + t - m\}$, $r = \min\{t + k, m, n\}$, $s = \min\{k, n + \delta - t\}$, and
$f = 13 \log_q \ell$. Whenever $\ell \ge 16 + \sqrt{1 + t + n} + q^9 + 14^2 / (\nu + \mu)^2$, the
base-$q$ capacity of the $k$-AMMC over $\mathbb{F}_q$ lies between
$(m + s - k - r)s - (2(m + n)f + (m + n)^2 / \ell^3 + \log_q 4)$ and
$(m + s - k - r)s + ((m + n)f + \log_q 4 + 4(m + n)^2 / \ell^3)$. -/
theorem thm_qfixed_k_ammc_capacity (q : {q : ℕ // IsPrimePow q})
    {ν μ τ : ℝ} (hν : ν ∈ Set.Ioo 0 1) (hμ : μ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    (hτ_le : τ ≤ min ν μ) {ℓ : ℕ} (hℓ0 : 0 < ℓ) :
    let n : ℕ := ⌊ν * (ℓ : ℝ)⌋₊
    let m : ℕ := ⌊μ * (ℓ : ℝ)⌋₊
    let t : ℕ := ⌊τ * (ℓ : ℝ)⌋₊
    ∀ {k : ℕ} (hk : k ≤ min n m),
      let δ : ℤ := max 0 ((k : ℤ) + t - m)
      let r : ℤ := min ((t : ℤ) + k) (min m n)
      let s : ℤ := min k ((n : ℤ) + δ - t)
      let f : ℝ := 13 * Real.logb q.1 ℓ
      (16 + Real.sqrt (1 + (t : ℝ) + (n : ℝ)) + (q.1 : ℝ) ^ 9 +
          (14 : ℝ) ^ 2 / (ν + μ) ^ 2 ≤ (ℓ : ℝ)) →
        let ht : t ≤ min n m := le_min
          (Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_left _ _))
            (Nat.cast_nonneg ℓ)))
          (Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_right _ _))
            (Nat.cast_nonneg ℓ)))
        let _ : Nonempty {M : Matrix (Fin n) (Fin m) (PrimePowField q) // M.rank = k} :=
          nonempty_matrix_rank_eq hk
        ((((m : ℤ) + s - k - r) * s : ℝ) -
            (2 * ((m + n : ℕ) : ℝ) * f + ((m + n : ℕ) : ℝ) ^ 2 / (ℓ : ℝ) ^ 3 +
              Real.logb q.1 4) ≤
          infoCapacityBase (q.1 : ℝ) (kAmmcChannel (PrimePowField q) n m k t ht)) ∧
        (infoCapacityBase (q.1 : ℝ) (kAmmcChannel (PrimePowField q) n m k t ht) ≤
          (((m : ℤ) + s - k - r) * s : ℝ) +
            (((m + n : ℕ) : ℝ) * f + Real.logb q.1 4 +
              4 * ((m + n : ℕ) : ℝ) ^ 2 / (ℓ : ℝ) ^ 3)) := by
  intro n m t k hk δ r s f hℓ ht _
  have h := thm_qfixed_k_ammc_capacity_field (PrimePowField q) hν hμ hτ hτ_le hℓ0 hk
    (by rwa [card_primePowField])
  simpa only [card_primePowField] using h

/-- Intended-domain positive-capacity witness for `thm_qfixed_k_ammc_capacity`:
at $q = 2$, $\nu = 3/4$, $\mu = 4/5$, $\tau = 1/4$, $\ell = 8000$, and $k = 2200$
(giving $n = 6000$, $m = 6400$, $t = 2000$, $\delta = 0$, $r = 4200$, and $s = 2200$), all
hypotheses of `thm_qfixed_k_ammc_capacity` hold simultaneously and its lower bound certifies that
the base-$2$ capacity of the $k$-AMMC strictly exceeds $10^5$. -/
theorem exists_thm_qfixed_k_ammc_capacity_positive_witness :
    let q : {q : ℕ // IsPrimePow q} := ⟨2, Nat.prime_two.isPrimePow⟩
    let ν : ℝ := 3 / 4
    let μ : ℝ := 4 / 5
    let τ : ℝ := 1 / 4
    let ℓ : ℕ := 8000
    let n : ℕ := ⌊ν * (ℓ : ℝ)⌋₊
    let m : ℕ := ⌊μ * (ℓ : ℝ)⌋₊
    let t : ℕ := ⌊τ * (ℓ : ℝ)⌋₊
    let k : ℕ := 2200
    ν ∈ Set.Ioo 0 1 ∧ μ ∈ Set.Ioo 0 1 ∧ τ ∈ Set.Ioo 0 1 ∧ τ ≤ min ν μ ∧
      0 < ℓ ∧ k ≤ min n m ∧
      16 + Real.sqrt (1 + (t : ℝ) + (n : ℝ)) + (q.1 : ℝ) ^ 9 +
        (14 : ℝ) ^ 2 / (ν + μ) ^ 2 ≤ (ℓ : ℝ) ∧
      ∃ (hk : k ≤ min n m) (ht : t ≤ min n m),
        let _ : Nonempty {M : Matrix (Fin n) (Fin m) (PrimePowField q) // M.rank = k} :=
          nonempty_matrix_rank_eq hk
        (100000 : ℝ) <
          infoCapacityBase (q.1 : ℝ) (kAmmcChannel (PrimePowField q) n m k t ht) := by
  intro q ν μ τ ℓ n m t k
  have hν : ν ∈ Set.Ioo 0 1 := ⟨by norm_num [ν], by norm_num [ν]⟩
  have hμ : μ ∈ Set.Ioo 0 1 := ⟨by norm_num [μ], by norm_num [μ]⟩
  have hτ : τ ∈ Set.Ioo 0 1 := ⟨by norm_num [τ], by norm_num [τ]⟩
  have hτ_le : τ ≤ min ν μ := by norm_num [ν, μ, τ]
  have hℓ0 : 0 < ℓ := by decide
  have hn_eq : n = 6000 :=
    (Nat.floor_eq_iff (by norm_num [ν, ℓ])).mpr ⟨by norm_num [ν, ℓ], by norm_num [ν, ℓ]⟩
  have hm_eq : m = 6400 :=
    (Nat.floor_eq_iff (by norm_num [μ, ℓ])).mpr ⟨by norm_num [μ, ℓ], by norm_num [μ, ℓ]⟩
  have ht_eq : t = 2000 :=
    (Nat.floor_eq_iff (by norm_num [τ, ℓ])).mpr ⟨by norm_num [τ, ℓ], by norm_num [τ, ℓ]⟩
  have hk_le : k ≤ min n m := by omega
  have ht_le : t ≤ min n m := by omega
  have hℓ_cond : 16 + Real.sqrt (1 + (t : ℝ) + (n : ℝ)) + (q.1 : ℝ) ^ 9 +
      (14 : ℝ) ^ 2 / (ν + μ) ^ 2 ≤ (ℓ : ℝ) := by
    rw [hn_eq, ht_eq]
    have hsqrt : Real.sqrt (1 + ((2000 : ℕ) : ℝ) + ((6000 : ℕ) : ℝ)) < 90 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hq_val : (q.1 : ℝ) = 2 := rfl
    rw [hq_val]
    norm_num [ν, μ, ℓ] at hsqrt ⊢
    linarith
  refine ⟨hν, hμ, hτ, hτ_le, hℓ0, hk_le, hℓ_cond, hk_le, ht_le, ?_⟩
  have hthm :
      ((((m : ℤ) + min (k : ℤ) ((n : ℤ) + max 0 ((k : ℤ) + t - m) - t) - k -
            min ((t : ℤ) + k) (min m n)) *
          min (k : ℤ) ((n : ℤ) + max 0 ((k : ℤ) + t - m) - t) : ℝ) -
        (2 * ((m + n : ℕ) : ℝ) * (13 * Real.logb q.1 ℓ) + ((m + n : ℕ) : ℝ) ^ 2 / (ℓ : ℝ) ^ 3 +
          Real.logb q.1 4)) ≤
        infoCapacityBase (q.1 : ℝ) (kAmmcChannel (PrimePowField q) n m k t ht_le) :=
    (thm_qfixed_k_ammc_capacity q hν hμ hτ hτ_le hℓ0 hk_le hℓ_cond).1
  have hlog_le : Real.logb (q.1 : ℝ) (ℓ : ℝ) ≤ 13 := by
    have hq_val : (q.1 : ℝ) = 2 := rfl
    rw [hq_val, Real.logb_le_iff_le_rpow (by norm_num) (by norm_num [ℓ]),
      show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num [ℓ]
  have hlog4_eq : Real.logb (q.1 : ℝ) 4 = 2 := by
    have hq_val : (q.1 : ℝ) = 2 := rfl
    rw [hq_val, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hmain_val :
      ((((m : ℤ) + min (k : ℤ) ((n : ℤ) + max 0 ((k : ℤ) + t - m) - t) - k -
            min ((t : ℤ) + k) (min m n)) *
          min (k : ℤ) ((n : ℤ) + max 0 ((k : ℤ) + t - m) - t) : ℝ)) = 4840000 := by
    rw [hm_eq, hn_eq, ht_eq]
    norm_num [k]
  have hmn_val : ((m + n : ℕ) : ℝ) = 12400 := by
    rw [hm_eq, hn_eq]
    norm_num
  rw [hmain_val, hmn_val, hlog4_eq] at hthm
  have hℓ_val : (ℓ : ℝ) = 8000 := rfl
  rw [hℓ_val] at hthm hlog_le
  have hdiv : (12400 : ℝ) ^ 2 / (8000 : ℝ) ^ 3 < 1 := by
    rw [div_lt_one (by positivity)]
    calc (12400 : ℝ) ^ 2 = 153760000 := by norm_num
      _ < (8000 : ℝ) * (8000 : ℝ) * (8000 : ℝ) := by norm_num
      _ = (8000 : ℝ) ^ 3 := by ring
  have hmul_log : 2 * (12400 : ℝ) * (13 * Real.logb (q.1 : ℝ) 8000) ≤ 4191200 := by
    linarith [hlog_le]
  have hlow_gt : (100000 : ℝ) <
      4840000 - (2 * 12400 * (13 * Real.logb (q.1 : ℝ) 8000) + 12400 ^ 2 / 8000 ^ 3 + 2) := by
    have herr_lt : 2 * (12400 : ℝ) * (13 * Real.logb (q.1 : ℝ) 8000) +
        (12400 : ℝ) ^ 2 / (8000 : ℝ) ^ 3 + 2 < 4191203 := by
      have h1 : 2 * (12400 : ℝ) * (13 * Real.logb (q.1 : ℝ) 8000) +
          (12400 : ℝ) ^ 2 / (8000 : ℝ) ^ 3 < 4191200 + 1 := add_lt_add_of_le_of_lt hmul_log hdiv
      linarith
    linarith
  exact hlow_gt.trans_le hthm

end QFixedKAmmcCapacity

end Papers.arxiv_2210_14100

end
