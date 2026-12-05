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

public import Papers.arxiv_2210_14100.MatrixChannel

import Papers.arxiv_2210_14100.LargeFieldDimensions
import Papers.arxiv_2210_14100.PosteriorUniformity

/-!
# Large-Field Capacity of the $k$-AMMC and AMMC (`arXiv:2210.14100`)

This module formalizes the large-field ($q \to \infty$) asymptotic channel capacity theorems of
Simon R. Blackburn and Jessica Claridge, *The Capacity of a Finite Field Matrix Channel*
(`arXiv:2210.14100`). All results in this module are proved under standard Lean axioms.

For fixed matrix dimensions $n, m$ and noise rank $t \le \min\{n, m\}$:
- **$k$-AMMC asymptotic capacity**: when the input matrix $X \in M_{n \times m}(F)$ is constrained
  to have rank $k \le \min\{n, m\}$, the base-$q$ capacity of the $k$-AMMC tends as $q \to \infty$
  to $(m + s - k - r) s$, where $\delta = \max\{0, k + t - m\}$, $r = \min\{t + k, m, n\}$, and
  $s = \min\{k, n + \delta - t\}$.
- **AMMC asymptotic capacity**: maximizing over $0 \le k \le \min\{n, m\}$ via the
  rank-conditioning capacity sandwich shows that as $q \to \infty$, the base-$q$ capacity of the
  AMMC tends to $(m - n)(n - t)$ when $2n \le m + t$, and to
  $\lceil (m - t)/2 \rceil \cdot \lfloor (m - t)/2 \rfloor$ when $m + t < 2n$, strictly removing
  the Silva–Kschischang–Kötter restriction $2n \le m$.

Both results are established along the directed filter of prime powers
`q : {q : ℕ // IsPrimePow q}` on `PrimePowField q` as well as universally across all finite fields
`(F : Type*) [Field F] [Fintype F]` of sufficiently large cardinality via finite-field ring
isomorphism invariance. Concrete intended-domain benchmarks verify joint non-vacuity across all
parameter regimes, including network-coding parameters and regimes with $m < 2n \le m + t$ outside
the scope of Silva–Kschischang–Kötter.

## Main declarations

- `Papers.arxiv_2210_14100.tendsto_condEntropyBase_uniform_kAmmcChannel`: large-$q$ limit
  $(r - s)s + (m - k)(k - s) + k n$ of the base-$q$ conditional entropy
  $H_q(\mathbf{X} \mid \mathbf{Y})$ under uniform rank-$k$ input.
- `Papers.arxiv_2210_14100.thm_k_ammc_capacity`: large-$q$ asymptotic capacity
  $(m + s - k - r) s$ of the $k$-AMMC along prime powers.
- `Papers.arxiv_2210_14100.tendsto_channelCapacityBase_kAmmcChannel`: universal
  arbitrary-finite-field formulation of the large-$q$ $k$-AMMC capacity across all finite fields
  `F : Type*`.
- `Papers.arxiv_2210_14100.thm_ammc_capacity`: combined two-regime large-$q$ asymptotic capacity
  of the AMMC.
- `Papers.arxiv_2210_14100.thm_ammc_capacity_of_two_mul_le`,
  `Papers.arxiv_2210_14100.thm_ammc_capacity_of_lt_two_mul`: explicit regime-split corollaries
  for $2n \le m + t$ and $m + t < 2n$.
- `Papers.arxiv_2210_14100.tendsto_channelCapacityBase_ammcChannel`: universal
  arbitrary-finite-field formulation of the large-$q$ AMMC capacity across all finite fields
  `F : Type*`.
- `Papers.arxiv_2210_14100.tendsto_kAmmcChannel_capacity_benchmark_fig1`,
  `Papers.arxiv_2210_14100.tendsto_ammcChannel_capacity_benchmark_fig1_even`,
  `Papers.arxiv_2210_14100.tendsto_ammcChannel_capacity_benchmark_lt_odd`,
  `Papers.arxiv_2210_14100.tendsto_ammcChannel_capacity_benchmark_two_mul_le`: concrete
  intended-domain non-vacuity benchmarks across all parameter regimes.

## Source correspondence

- `main.tex`:
  - Section 5,  and
    :
    `Papers.arxiv_2210_14100.tendsto_condEntropyBase_uniform_kAmmcChannel`,
    `Papers.arxiv_2210_14100.thm_k_ammc_capacity`,
    `Papers.arxiv_2210_14100.tendsto_channelCapacityBase_kAmmcChannel`,
    `Papers.arxiv_2210_14100.tendsto_kAmmcChannel_capacity_benchmark_fig1`.
  - Section 6, :
    `Papers.arxiv_2210_14100.thm_ammc_capacity`,
    `Papers.arxiv_2210_14100.thm_ammc_capacity_of_two_mul_le`,
    `Papers.arxiv_2210_14100.thm_ammc_capacity_of_lt_two_mul`,
    `Papers.arxiv_2210_14100.tendsto_channelCapacityBase_ammcChannel`,
    `Papers.arxiv_2210_14100.tendsto_ammcChannel_capacity_benchmark_fig1_even`,
    `Papers.arxiv_2210_14100.tendsto_ammcChannel_capacity_benchmark_lt_odd`,
    `Papers.arxiv_2210_14100.tendsto_ammcChannel_capacity_benchmark_two_mul_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_14100

open InformationTheory Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix

/-! ### 1. Internal Asymptotic and Conditional-Entropy Helpers -/

section InternalHelpers

private lemma uniformFintype_congr_fintype {α : Type*} [Nonempty α] (i₁ i₂ : Fintype α)
    (s : Set α) :
    ((@PMF.uniformFintype α i₁ _).toOuterMeasure s).toReal =
      ((@PMF.uniformFintype α i₂ _).toOuterMeasure s).toReal := by
  cases Subsingleton.elim i₁ i₂
  rfl

private lemma tendsto_logb_const_primePow (c : ℝ) :
    Filter.Tendsto (fun q : {q : ℕ // IsPrimePow q} ↦ Real.logb (q.1 : ℝ) c)
      Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun q : {q : ℕ // IsPrimePow q} ↦ Real.log (q.1 : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_primePow_atTop
  have hmul : Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦ Real.log c * (Real.log (q.1 : ℝ))⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hlog).const_mul (Real.log c)
  exact hmul.congr fun q ↦ by rw [Real.logb, div_eq_mul_inv]

private lemma toReal_channelJoint_generic_eq (F : Type*) [Field F] [Fintype F]
    {n m k t : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m) :
    let _ : Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = k} := nonempty_matrix_rank_eq hk
    let uX := PMF.uniformFintype {M : Matrix (Fin n) (Fin m) F // M.rank = k}
    let W := kAmmcChannel F n m k t ht
    let J := channelJointPMF uX W
    let r₀ : ℕ := min (t + k) (min m n)
    let s₀ : ℕ := min k (n - (t - (k + t - m)))
    let Ev : Set ({M : Matrix (Fin n) (Fin m) F // M.rank = k} × Matrix (Fin n) (Fin m) F) :=
      {z | (z.2.rank, Module.finrank F ↥(rowSpace z.1.1 ⊓ rowSpace z.2)) ∈ ({(r₀, s₀)} : Set _)}
    (J.toOuterMeasure Ev).toReal = probGenericDimensions F n m k t hk ht := by
  intro _ uX W J r₀ s₀ Ev
  let _ : Nonempty {W : Matrix (Fin n) (Fin m) F // W.rank = t} := nonempty_matrix_rank_eq ht
  have hbridge := toReal_toOuterMeasure_channelJoint_uniform_kAmmcChannel F n m k t hk ht Ev
  dsimp only at hbridge
  rw [hbridge, probGenericDimensions_def]
  dsimp only
  rw [uniformFintype_congr_fintype _ _]
  refine congrArg ENNReal.toReal (congrArg _ (Set.ext fun p ↦ ?_))
  simp only [Ev, r₀, s₀, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]

private lemma condEntropyBase_kAmmc_generic_bounds (F : Type*) [Field F] [Fintype F]
    {n m k t : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m) :
    let _ : Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = k} := nonempty_matrix_rank_eq hk
    let _ : MeasurableSpace {M : Matrix (Fin n) (Fin m) F // M.rank = k} := ⊤
    let _ : MeasurableSpace (Matrix (Fin n) (Fin m) F) := ⊤
    let uX := PMF.uniformFintype {M : Matrix (Fin n) (Fin m) F // M.rank = k}
    let W := kAmmcChannel F n m k t ht
    let J := channelJointPMF uX W
    let r₀ : ℕ := min (t + k) (min m n)
    let s₀ : ℕ := min k (n - (t - (k + t - m)))
    let E₀ : ℕ := (r₀ - s₀) * s₀ + (m - k) * (k - s₀) + k * n
    let p := probGenericDimensions F n m k t hk ht
    p * ((E₀ : ℝ) - Real.logb (Fintype.card F) 4) ≤
        condEntropyReal J.toMeasure / Real.log (Fintype.card F) ∧
      condEntropyReal J.toMeasure / Real.log (Fintype.card F) ≤
        Real.logb (Fintype.card F) 2 +
          p * ((E₀ : ℝ) + 2 * Real.logb (Fintype.card F) 4) +
          (1 - p) * (m * n : ℝ) := by
  intro _ mX mY uX W J r₀ s₀ E₀ p
  let _ := mX; let _ := mY
  have hfib_both : ∀ z ∈ J.support ∩
      {z : {M : Matrix (Fin n) (Fin m) F // M.rank = k} × Matrix (Fin n) (Fin m) F |
        (z.2.rank, Module.finrank F ↥(rowSpace z.1.1 ⊓ rowSpace z.2)) ∈ ({(r₀, s₀)} : Set _)},
      Module.finrank F ↥(rowSpace z.1.1 ⊓ rowSpace z.2) = s₀ ∧
      (E₀ : ℝ) - Real.logb (Fintype.card F) 4 ≤
        Real.logb (Fintype.card F) (kAmmcFiberCount F n m k z.2.rank
          (Module.finrank F ↥(rowSpace z.1.1 ⊓ rowSpace z.2)) : ℝ) ∧
      Real.logb (Fintype.card F) (kAmmcFiberCount F n m k z.2.rank
          (Module.finrank F ↥(rowSpace z.1.1 ⊓ rowSpace z.2)) : ℝ) ≤
        (E₀ : ℝ) + 2 * Real.logb (Fintype.card F) 4 := fun ⟨X, Y⟩ hz ↦ by
    have pair_eq : Y.rank = r₀ ∧ Module.finrank F ↥(rowSpace X.1 ⊓ rowSpace Y) = s₀ := by
      simpa only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq] using hz.2
    have hne : Nonempty {X' : {M : Matrix (Fin n) (Fin m) F // M.rank = k} //
        Module.finrank F ↥(rowSpace X'.1 ⊓ rowSpace Y) = s₀} :=
      ⟨⟨X, pair_eq.2⟩⟩
    exact ⟨pair_eq.2,
      by simpa only [pair_eq.1, pair_eq.2] using
        sub_logb_four_le_logb_kAmmcFiberCount F hk (Y := Y) (s' := s₀) hne,
      by simpa only [pair_eq.1, pair_eq.2] using
        logb_kAmmcFiberCount_le_add_two_logb_four F hk (Y := Y) (s' := s₀) hne⟩
  have hlow := le_condEntropyBase_uniform_kAmmcChannel F hk ht {(r₀, s₀)}
    ((E₀ : ℝ) - Real.logb (Fintype.card F) 4)
  have hup := condEntropyBase_uniform_kAmmcChannel_le F hk ht {(r₀, s₀)}
    ({s₀} : Finset ℕ) (Finset.singleton_nonempty s₀)
    ((E₀ : ℝ) + 2 * Real.logb (Fintype.card F) 4)
  dsimp only at hlow hup
  rw [toReal_channelJoint_generic_eq F hk ht] at hlow hup
  rw [Finset.card_singleton, Nat.cast_one, Real.logb_one, zero_add] at hup
  exact ⟨hlow fun z hz ↦ (hfib_both z hz).2.1,
    hup fun z hz ↦ ⟨by simp [(hfib_both z hz).1], (hfib_both z hz).2.2⟩⟩

private lemma cast_condEntropy_limit_eq {n m k t : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m) :
    let δ : ℤ := max 0 ((k : ℤ) + t - m)
    let r : ℤ := min ((t : ℤ) + k) (min m n)
    let s : ℤ := min k ((n : ℤ) + δ - t)
    let r₀ : ℕ := min (t + k) (min m n)
    let s₀ : ℕ := min k (n - (t - (k + t - m)))
    (((r₀ - s₀) * s₀ + (m - k) * (k - s₀) + k * n : ℕ) : ℝ) =
      (((r - s) * s + ((m : ℤ) - k) * ((k : ℤ) - s) + (k : ℤ) * n : ℤ) : ℝ) := by
  intro δ r s r₀ s₀
  have hkn : k ≤ n := hk.trans (Nat.min_le_left n m)
  have hkm : k ≤ m := hk.trans (Nat.min_le_right n m)
  have htn : t ≤ n := ht.trans (Nat.min_le_left n m)
  have htm : t ≤ m := ht.trans (Nat.min_le_right n m)
  have hr_eq : (r₀ : ℤ) = r := by dsimp only [r₀, r]; omega
  have hs_eq : (s₀ : ℤ) = s := by dsimp only [s₀, s, δ]; omega
  have hsr : s₀ ≤ r₀ := by dsimp only [s₀, r₀]; omega
  have hsk : s₀ ≤ k := Nat.min_le_left _ _
  have hint : (((r₀ - s₀) * s₀ + (m - k) * (k - s₀) + k * n : ℕ) : ℤ) =
      (r - s) * s + ((m : ℤ) - k) * ((k : ℤ) - s) + (k : ℤ) * n := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hsr, Nat.cast_sub hkm, Nat.cast_sub hsk, hr_eq, hs_eq]
  exact_mod_cast hint

end InternalHelpers

/-! ### 2. Large-Field Capacity of the $k$-AMMC -/

section KAmmcCapacity

/-- **Asymptotic Posterior Conditional Entropy of the $k$-AMMC**: for fixed
$n, m, k, t \in \mathbb{N}$ with $k \le \min\{n, m\}$ and $t \le \min\{n, m\}$, under the uniform
input distribution on rank-$k$ matrices over $\mathbb{F}_q$, the base-$q$ conditional entropy
$H_q(\mathbf{X} \mid \mathbf{Y})$ tends as $q \to \infty$ to
$(r - s)s + (m - k)(k - s) + k n$, where $\delta = \max\{0, k + t - m\}$,
$r = \min\{t + k, m, n\}$, and $s = \min\{k, n + \delta - t\}$. -/
theorem tendsto_condEntropyBase_uniform_kAmmcChannel {n m k t : ℕ}
    (hk : k ≤ min n m) (ht : t ≤ min n m) :
    let δ : ℤ := max 0 ((k : ℤ) + t - m)
    let r : ℤ := min ((t : ℤ) + k) (min m n)
    let s : ℤ := min k ((n : ℤ) + δ - t)
    Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦
        let _ : Nonempty {M : Matrix (Fin n) (Fin m) (PrimePowField q) // M.rank = k} :=
          nonempty_matrix_rank_eq hk
        let _ : MeasurableSpace {M : Matrix (Fin n) (Fin m) (PrimePowField q) // M.rank = k} := ⊤
        let _ : MeasurableSpace (Matrix (Fin n) (Fin m) (PrimePowField q)) := ⊤
        let uX := PMF.uniformFintype {M : Matrix (Fin n) (Fin m) (PrimePowField q) // M.rank = k}
        let W := kAmmcChannel (PrimePowField q) n m k t ht
        condEntropyReal (channelJointPMF uX W).toMeasure / Real.log (q.1 : ℝ))
      Filter.atTop
      (nhds ((((r - s) * s + ((m : ℤ) - k) * ((k : ℤ) - s) + (k : ℤ) * n : ℤ) : ℝ))) := by
  intro δ r s
  set r₀ : ℕ := min (t + k) (min m n)
  set s₀ : ℕ := min k (n - (t - (k + t - m)))
  set E₀ : ℕ := (r₀ - s₀) * s₀ + (m - k) * (k - s₀) + k * n
  rw [← cast_condEntropy_limit_eq hk ht]
  have hp := lem_generic_dimensions hk ht
  have hlog2 := tendsto_logb_const_primePow 2
  have hlog4 := tendsto_logb_const_primePow 4
  have hlow_lim : Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦
        probGenericDimensions (PrimePowField q) n m k t hk ht *
          ((E₀ : ℝ) - Real.logb (q.1 : ℝ) 4))
      Filter.atTop (nhds (E₀ : ℝ)) := by
    have h1 := hp.mul (tendsto_const_nhds (x := (E₀ : ℝ)).sub hlog4)
    simpa using h1
  have hup_lim : Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦
        Real.logb (q.1 : ℝ) 2 +
          probGenericDimensions (PrimePowField q) n m k t hk ht *
            ((E₀ : ℝ) + 2 * Real.logb (q.1 : ℝ) 4) +
          (1 - probGenericDimensions (PrimePowField q) n m k t hk ht) * (m * n : ℝ))
      Filter.atTop (nhds (E₀ : ℝ)) := by
    have hmid := hp.mul (tendsto_const_nhds (x := (E₀ : ℝ)).add (hlog4.const_mul 2))
    have htail := (tendsto_const_nhds (x := (1 : ℝ)).sub hp).mul_const (m * n : ℝ)
    have hsum := (hlog2.add hmid).add htail
    simpa using hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · filter_upwards with q
    have h := (condEntropyBase_kAmmc_generic_bounds (PrimePowField q) hk ht).1
    rwa [card_primePowField] at h
  · filter_upwards with q
    have h := (condEntropyBase_kAmmc_generic_bounds (PrimePowField q) hk ht).2
    rwa [card_primePowField] at h

/-- **Large-Field Capacity of the $k$-AMMC**: for fixed non-negative integers $n, m, k, t$ with
$k \le \min\{n, m\}$ and $t \le \min\{n, m\}$, let $\delta = \max\{0, k + t - m\}$,
$r = \min\{t + k, m, n\}$, and $s = \min\{k, n + \delta - t\}$. As the prime power
$q \to \infty$, the base-$q$ capacity of the $k$-AMMC over $\mathbb{F}_q$ tends to
$(m + s - k - r) s$. -/
theorem thm_k_ammc_capacity {n m k t : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m) :
    let δ : ℤ := max 0 ((k : ℤ) + t - m)
    let r : ℤ := min ((t : ℤ) + k) (min m n)
    let s : ℤ := min k ((n : ℤ) + δ - t)
    Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦
        let _ : Nonempty {M : Matrix (Fin n) (Fin m) (PrimePowField q) // M.rank = k} :=
          nonempty_matrix_rank_eq hk
        infoCapacityBase (q.1 : ℝ) (kAmmcChannel (PrimePowField q) n m k t ht))
      Filter.atTop (nhds ((((m : ℤ) + s - k - r) * s : ℝ))) := by
  intro δ r s
  have hin : Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦
        Real.logb (q.1 : ℝ) (rankMatrixCount (PrimePowField q) n m k : ℝ))
      Filter.atTop (nhds (((n + m - k) * k : ℝ))) :=
    tendsto_logb_rankMatrixCount_primePow hk
  have hcond := tendsto_condEntropyBase_uniform_kAmmcChannel hk ht
  dsimp only at hcond
  have hdiff := hin.sub hcond
  have hlim_eq : (((n + m - k) * k : ℝ) -
      ((((r - s) * s + ((m : ℤ) - k) * ((k : ℤ) - s) + (k : ℤ) * n : ℤ) : ℝ))) =
      (((m : ℤ) + s - k - r) * s : ℝ) := by
    push_cast
    ring
  rw [hlim_eq] at hdiff
  refine hdiff.congr fun q ↦ ?_
  let _ : Nonempty {M : Matrix (Fin n) (Fin m) (PrimePowField q) // M.rank = k} :=
    nonempty_matrix_rank_eq hk
  let _ : MeasurableSpace {M : Matrix (Fin n) (Fin m) (PrimePowField q) // M.rank = k} := ⊤
  let _ : MeasurableSpace (Matrix (Fin n) (Fin m) (PrimePowField q)) := ⊤
  have _ : MeasurableSingletonClass
      {M : Matrix (Fin n) (Fin m) (PrimePowField q) // M.rank = k} := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (Matrix (Fin n) (Fin m) (PrimePowField q)) :=
    ⟨fun _ ↦ trivial⟩
  set uX := PMF.uniformFintype {M : Matrix (Fin n) (Fin m) (PrimePowField q) // M.rank = k}
  set W := kAmmcChannel (PrimePowField q) n m k t ht
  have hunif : pmfShannonEntropyReal uX / Real.log (q.1 : ℝ) =
      Real.logb (q.1 : ℝ) (rankMatrixCount (PrimePowField q) n m k : ℝ) := by
    have hent : pmfShannonEntropyReal uX =
        Real.log (Fintype.card {M : Matrix (Fin n) (Fin m) (PrimePowField q) // M.rank = k}) :=
      (pmfShannonEntropyReal_eq_log_card_iff uX).mpr rfl
    rw [hent, card_subtype_matrix_rank_eq, Real.logb]
  have hcap := channelCapacityBase_kAmmcChannel_eq_uniform (PrimePowField q) (q.1 : ℝ) hk ht
  dsimp only at hcap ⊢
  rw [hcap, channelMutualInfoBase_eq_input_sub_condEntropyReal_div, sub_div, hunif]

/-- Universal arbitrary-finite-field formulation of the large-field $k$-AMMC capacity theorem: for
every $\varepsilon > 0$, there exists $Q \in \mathbb{N}$ such that for every finite field $F$ (in
any universe) with $|F| \ge Q$, the base-$|F|$ capacity of the $k$-AMMC over $F$ is within
$\varepsilon$ of `kAmmcAsymptoticFormula n m k t`. -/
theorem tendsto_channelCapacityBase_kAmmcChannel {n m k t : ℕ}
    (hk : k ≤ min n m) (ht : t ≤ min n m) :
    ∀ ε > 0, ∃ Q : ℕ, ∀ (F : Type*) [Field F] [Fintype F], Q ≤ Fintype.card F →
      |infoCapacityBase (Fintype.card F) (kAmmcChannel F n m k t ht) -
        kAmmcAsymptoticFormula n m k t| < ε := by
  intro ε hε
  have hlim : Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦
        infoCapacityBase (q.1 : ℝ) (kAmmcChannel (PrimePowField q) n m k t ht))
      Filter.atTop (nhds (kAmmcAsymptoticFormula n m k t)) := by
    rw [kAmmcAsymptoticFormula_def]
    exact thm_k_ammc_capacity hk ht
  obtain ⟨q₀, hq₀⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨q₀.1, fun F _ _ hQ ↦ ?_⟩
  let qF : {q : ℕ // IsPrimePow q} := ⟨Fintype.card F, FiniteField.isPrimePow_card F⟩
  have heq_card : Fintype.card F = Fintype.card (PrimePowField qF) :=
    (card_primePowField qF).symm
  let e : F ≃+* PrimePowField qF := FiniteField.ringEquivOfCardEq heq_card
  rw [channelCapacityBase_kAmmcChannel_equiv e (Fintype.card F) n m k t ht]
  simpa only [Real.dist_eq] using hq₀ qF hQ

end KAmmcCapacity

/-! ### 3. Large-Field Capacity of the AMMC -/

section AmmcCapacity

/-- **Large-Field Capacity of the AMMC**: for fixed non-negative integers $n, m, t$ with
$t \le \min\{n, m\}$, as the prime power $q \to \infty$, the base-$q$ capacity of the AMMC over
$\mathbb{F}_q$ tends to $(m - n)(n - t)$ if $2n \le m + t$, and to
$\lceil (m - t)/2 \rceil \cdot \lfloor (m - t)/2 \rfloor$ otherwise. -/
theorem thm_ammc_capacity {n m t : ℕ} (ht : t ≤ min n m) :
    Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦
        infoCapacityBase (q.1 : ℝ) (ammcChannel (PrimePowField q) n m t ht))
      Filter.atTop
      (nhds (if 2 * n ≤ m + t then (((m : ℤ) - n) * ((n : ℤ) - t) : ℝ)
        else (⌈((m : ℝ) - t) / 2⌉ : ℝ) * (⌊((m : ℝ) - t) / 2⌋ : ℝ))) := by
  rw [← ammcAsymptoticFormula_def, ← sup_kAmmcAsymptoticFormula_eq_ammcAsymptoticFormula ht]
  set S := (Finset.range (min n m + 1)).attach
  have hS : S.Nonempty := by simp [S]
  have hsup_lim : Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦
        S.sup' hS fun ⟨k, hk⟩ ↦
          let _ : Nonempty {M : Matrix (Fin n) (Fin m) (PrimePowField q) // M.rank = k} :=
            nonempty_matrix_rank_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
          infoCapacityBase (q.1 : ℝ) (kAmmcChannel (PrimePowField q) n m k t ht))
      Filter.atTop (nhds (S.sup' hS fun ⟨k, _⟩ ↦ kAmmcAsymptoticFormula n m k t)) := by
    refine Filter.Tendsto.finset_sup'_nhds_apply hS fun ⟨k, hk⟩ _ ↦ ?_
    have hk_le : k ≤ min n m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only
    rw [kAmmcAsymptoticFormula_def]
    exact thm_k_ammc_capacity hk_le ht
  have hlog_lim := tendsto_logb_const_primePow (min n m + 1 : ℝ)
  have hup_lim : Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦
        (S.sup' hS fun ⟨k, hk⟩ ↦
          let _ : Nonempty {M : Matrix (Fin n) (Fin m) (PrimePowField q) // M.rank = k} :=
            nonempty_matrix_rank_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
          infoCapacityBase (q.1 : ℝ) (kAmmcChannel (PrimePowField q) n m k t ht)) +
          Real.logb (q.1 : ℝ) (min n m + 1))
      Filter.atTop (nhds (S.sup' hS fun ⟨k, _⟩ ↦ kAmmcAsymptoticFormula n m k t)) := by
    simpa using hsup_lim.add hlog_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsup_lim hup_lim ?_ ?_
  · filter_upwards with q
    rw [Finset.sup'_le_iff]
    intro ⟨k, hk⟩ _
    have hk_le : k ≤ min n m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hle := channelCapacityBase_kAmmcChannel_le_ammcChannel (PrimePowField q) hk_le ht
    rwa [card_primePowField] at hle
  · filter_upwards with q
    have hle := channelCapacityBase_ammcChannel_le_sup_add_logb (PrimePowField q) ht
    rwa [card_primePowField] at hle

/-- High-column-dimension regime ($2n \le m + t$) of the large-field AMMC capacity: when
$t \le \min\{n, m\}$ and $2n \le m + t$, the base-$q$ capacity of the AMMC over $\mathbb{F}_q$
tends to $(m - n)(n - t)$ as $q \to \infty$. -/
theorem thm_ammc_capacity_of_two_mul_le {n m t : ℕ} (ht : t ≤ min n m) (h2n : 2 * n ≤ m + t) :
    Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦
        infoCapacityBase (q.1 : ℝ) (ammcChannel (PrimePowField q) n m t ht))
      Filter.atTop (nhds ((((m : ℤ) - n) * ((n : ℤ) - t) : ℝ))) := by
  simpa only [h2n, ↓reduceIte] using thm_ammc_capacity ht

/-- Low-column-dimension regime ($m + t < 2n$) of the large-field AMMC capacity: when
$t \le \min\{n, m\}$ and $m + t < 2n$, the base-$q$ capacity of the AMMC over $\mathbb{F}_q$
tends to $\lceil (m - t)/2 \rceil \cdot \lfloor (m - t)/2 \rfloor$ as $q \to \infty$. -/
theorem thm_ammc_capacity_of_lt_two_mul {n m t : ℕ} (ht : t ≤ min n m) (h2n : m + t < 2 * n) :
    Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦
        infoCapacityBase (q.1 : ℝ) (ammcChannel (PrimePowField q) n m t ht))
      Filter.atTop (nhds ((⌈((m : ℝ) - t) / 2⌉ : ℝ) * (⌊((m : ℝ) - t) / 2⌋ : ℝ))) := by
  simpa only [not_le.mpr h2n, ↓reduceIte] using thm_ammc_capacity ht

/-- Universal arbitrary-finite-field formulation of the large-field AMMC capacity theorem: for
every $\varepsilon > 0$, there exists $Q \in \mathbb{N}$ such that for every finite field $F$ (in
any universe) with $|F| \ge Q$, the base-$|F|$ capacity of the AMMC over $F$ is within
$\varepsilon$ of `ammcAsymptoticFormula n m t`. -/
theorem tendsto_channelCapacityBase_ammcChannel {n m t : ℕ} (ht : t ≤ min n m) :
    ∀ ε > 0, ∃ Q : ℕ, ∀ (F : Type*) [Field F] [Fintype F], Q ≤ Fintype.card F →
      |infoCapacityBase (Fintype.card F) (ammcChannel F n m t ht) -
        ammcAsymptoticFormula n m t| < ε := by
  intro ε hε
  have hlim : Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦
        infoCapacityBase (q.1 : ℝ) (ammcChannel (PrimePowField q) n m t ht))
      Filter.atTop (nhds (ammcAsymptoticFormula n m t)) := by
    rw [ammcAsymptoticFormula_def]
    exact thm_ammc_capacity ht
  obtain ⟨q₀, hq₀⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨q₀.1, fun F _ _ hQ ↦ ?_⟩
  let qF : {q : ℕ // IsPrimePow q} := ⟨Fintype.card F, FiniteField.isPrimePow_card F⟩
  have heq_card : Fintype.card F = Fintype.card (PrimePowField qF) :=
    (card_primePowField qF).symm
  let e : F ≃+* PrimePowField qF := FiniteField.ringEquivOfCardEq heq_card
  rw [channelCapacityBase_ammcChannel_equiv e (Fintype.card F) n m t ht]
  simpa only [Real.dist_eq] using hq₀ qF hQ

end AmmcCapacity

/-! ### 4. Concrete Intended-Domain Non-Vacuity Benchmarks -/

section Benchmarks

/-- Concrete intended-domain non-vacuity benchmark for `thm_k_ammc_capacity` on the network-coding
parameters $(n, m, t) = (6, 6, 2)$, verifying simultaneously:
- at rank $k = 3$ ($\delta = 0$, $r = 5$, $s = 3$), capacity tends to $3 > 0$;
- at the capacity-maximizing rank $k = 2$ ($\delta = 0$, $r = 4$, $s = 2$), capacity tends to
  $4 > 0$;
- in the high-rank $\delta > 0$ regime $k = 5$ ($k + t = 7 > 6 = m$, $\delta = 1$), capacity
  collapses to $0$. -/
theorem tendsto_kAmmcChannel_capacity_benchmark_fig1 :
    Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦
        infoCapacityBase (q.1 : ℝ) (kAmmcChannel (PrimePowField q) 6 6 3 2 (by decide)))
      Filter.atTop (nhds 3) ∧
    Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦
        infoCapacityBase (q.1 : ℝ) (kAmmcChannel (PrimePowField q) 6 6 2 2 (by decide)))
      Filter.atTop (nhds 4) ∧
    Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦
        infoCapacityBase (q.1 : ℝ) (kAmmcChannel (PrimePowField q) 6 6 5 2 (by decide)))
      Filter.atTop (nhds 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := thm_k_ammc_capacity (n := 6) (m := 6) (k := 3) (t := 2) (by decide) (by decide)
    norm_num at h
    exact h
  · have h := thm_k_ammc_capacity (n := 6) (m := 6) (k := 2) (t := 2) (by decide) (by decide)
    norm_num at h
    exact h
  · have h := thm_k_ammc_capacity (n := 6) (m := 6) (k := 5) (t := 2) (by decide) (by decide)
    norm_num at h
    exact h

/-- Concrete intended-domain non-vacuity benchmark in the $m + t < 2n$ regime with even $m - t$
at the network-coding parameters $(n, m, t) = (6, 6, 2)$:
$2 \le \min\{6, 6\}$, $6 + 2 < 2 \cdot 6$, and the base-$q$ capacity of the AMMC tends to
$\lceil 4/2 \rceil \cdot \lfloor 4/2 \rfloor = 4 > 0$. -/
theorem tendsto_ammcChannel_capacity_benchmark_fig1_even :
    (2 ≤ min 6 6 ∧ 6 + 2 < 2 * 6) ∧
    Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦
        infoCapacityBase (q.1 : ℝ) (ammcChannel (PrimePowField q) 6 6 2 (by decide)))
      Filter.atTop (nhds 4) := by
  refine ⟨by decide, ?_⟩
  have h := thm_ammc_capacity_of_lt_two_mul (n := 6) (m := 6) (t := 2) (by decide) (by decide)
  have hval : (⌈(((6 : ℕ) : ℝ) - (2 : ℕ)) / 2⌉ : ℝ) *
      (⌊(((6 : ℕ) : ℝ) - (2 : ℕ)) / 2⌋ : ℝ) = 4 := by
    have hhalf : (((6 : ℕ) : ℝ) - (2 : ℕ)) / 2 = ((2 : ℤ) : ℝ) := by norm_num
    rw [hhalf, Int.ceil_intCast, Int.floor_intCast]
    norm_num
  rwa [hval] at h

/-- Concrete intended-domain non-vacuity benchmark in the $m + t < 2n$ regime with odd $m - t = 5$
at $(n, m, t) = (5, 6, 1)$, where ceiling and floor factors differ ($\lceil 5/2 \rceil = 3 \ne 2 =
\lfloor 5/2 \rfloor$): the base-$q$ capacity of the AMMC tends to $3 \cdot 2 = 6 > 0$. -/
theorem tendsto_ammcChannel_capacity_benchmark_lt_odd :
    (1 ≤ min 5 6 ∧ 6 + 1 < 2 * 5) ∧
    Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦
        infoCapacityBase (q.1 : ℝ) (ammcChannel (PrimePowField q) 5 6 1 (by decide)))
      Filter.atTop (nhds 6) := by
  refine ⟨by decide, ?_⟩
  have h := thm_ammc_capacity_of_lt_two_mul (n := 5) (m := 6) (t := 1) (by decide) (by decide)
  have hceil : ⌈(((6 : ℕ) : ℝ) - (1 : ℕ)) / 2⌉ = (3 : ℤ) := by
    rw [Int.ceil_eq_iff]; norm_num
  have hfloor : ⌊(((6 : ℕ) : ℝ) - (1 : ℕ)) / 2⌋ = (2 : ℤ) := by
    rw [Int.floor_eq_iff]; norm_num
  have hval : (⌈(((6 : ℕ) : ℝ) - (1 : ℕ)) / 2⌉ : ℝ) *
      (⌊(((6 : ℕ) : ℝ) - (1 : ℕ)) / 2⌋ : ℝ) = 6 := by
    rw [hceil, hfloor]; norm_num
  rwa [hval] at h

/-- Concrete intended-domain non-vacuity benchmarks in the $2n \le m + t$ regime, certifying both:
1. the classical Silva–Kschischang–Kötter regime $2n \le m$ at $(n, m, t) = (3, 6, 1)$
   ($2 \cdot 3 \le 6$, capacity limit $(6 - 3)(3 - 1) = 6 > 0$);
2. the strict generalization $m < 2n \le m + t$ beyond Silva–Kschischang–Kötter at
   $(n, m, t) = (4, 6, 2)$ ($6 < 2 \cdot 4 = 8 \le 6 + 2$, capacity limit
   $(6 - 4)(4 - 2) = 4 > 0$) and at $(n, m, t) = (5, 8, 4)$ ($8 < 2 \cdot 5 = 10 < 8 + 4$,
   capacity limit $(8 - 5)(5 - 4) = 3 > 0$, strictly distinct from
   $\lceil 4/2 \rceil \cdot \lfloor 4/2 \rfloor = 4$). -/
theorem tendsto_ammcChannel_capacity_benchmark_two_mul_le :
    (2 * 3 ≤ 6 ∧ 2 * 3 ≤ 6 + 1 ∧
      Filter.Tendsto
        (fun q : {q : ℕ // IsPrimePow q} ↦
          infoCapacityBase (q.1 : ℝ) (ammcChannel (PrimePowField q) 3 6 1 (by decide)))
        Filter.atTop (nhds 6)) ∧
    (6 < 2 * 4 ∧ 2 * 4 ≤ 6 + 2 ∧
      Filter.Tendsto
        (fun q : {q : ℕ // IsPrimePow q} ↦
          infoCapacityBase (q.1 : ℝ) (ammcChannel (PrimePowField q) 4 6 2 (by decide)))
        Filter.atTop (nhds 4)) ∧
    (8 < 2 * 5 ∧ 2 * 5 ≤ 8 + 4 ∧
      Filter.Tendsto
        (fun q : {q : ℕ // IsPrimePow q} ↦
          infoCapacityBase (q.1 : ℝ) (ammcChannel (PrimePowField q) 5 8 4 (by decide)))
        Filter.atTop (nhds 3)) := by
  refine ⟨⟨by decide, by decide, ?_⟩, ⟨by decide, by decide, ?_⟩, ⟨by decide, by decide, ?_⟩⟩
  · have h := thm_ammc_capacity_of_two_mul_le (n := 3) (m := 6) (t := 1) (by decide) (by decide)
    norm_num at h
    exact h
  · have h := thm_ammc_capacity_of_two_mul_le (n := 4) (m := 6) (t := 2) (by decide) (by decide)
    norm_num at h
    exact h
  · have h := thm_ammc_capacity_of_two_mul_le (n := 5) (m := 8) (t := 4) (by decide) (by decide)
    norm_num at h
    exact h

end Benchmarks

end Papers.arxiv_2210_14100

end
