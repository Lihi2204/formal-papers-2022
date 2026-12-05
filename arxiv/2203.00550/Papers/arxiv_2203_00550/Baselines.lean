module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Stewart Fabila-Carrasco, Chao Tan,
   Javier Escudero, "Multivariate permutation entropy, a Cartesian graph product approach",
   arXiv:2203.00550, https://arxiv.org/abs/2203.00550. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.PermutationEntropy.Basic

/-!
# Multivariate Time Series, Block Multivariate PE, and 2D Permutation Entropy

This module formalizes (under standard Lean axioms) the multivariate time-series channel model and
baseline permutation entropy metrics discussed in John Stewart Fabila-Carrasco, Chao Tan, and
Javier Escudero, *Multivariate permutation entropy, a Cartesian graph product approach*
(`arXiv:2203.00550v1`):

1. **Single-scale block multivariate permutation entropy ($\mathrm{MMPE}$)**:
   channel extraction `channelSeries`, joint empirical channel-pattern frequencies
   `channelPatternJointFreq`, marginal pooled pattern frequencies `mmpePatternFreq` (with exact
   marginal-sum and channel-average decompositions), and `multivariateBlockPermEntropy` with
   $[0, 1]$ bounds, positive affine invariance, constant-signal vanishing, and channel-permutation
   invariance.
2. **Two-dimensional delay-embedding permutation entropy ($\mathrm{PE}_{2\mathrm{D}}$)**:
   rectangular window sets `twoDimEmbeddingWindows`, linearized patch vectors
   `twoDimEmbeddingVec` via `finProdFinEquiv`, and `twoDimPermutationEntropy` with $[0, 1]$ bounds,
   positive affine invariance, and constant-signal vanishing.

## Main declarations

- `Papers.arxiv_2203_00550.channelSeries`, `Papers.arxiv_2203_00550.channelPatternJointFreq`,
  `Papers.arxiv_2203_00550.mmpePatternFreq`,
  `Papers.arxiv_2203_00550.mmpePatternFreq_eq_sum_channelPatternJointFreq`,
  `Papers.arxiv_2203_00550.mmpePatternFreq_eq_avg_channel_patternFreq`,
  `Papers.arxiv_2203_00550.multivariateBlockPermEntropy`,
  `Papers.arxiv_2203_00550.multivariateBlockPermEntropy_nonneg`,
  `Papers.arxiv_2203_00550.multivariateBlockPermEntropy_le_one`,
  `Papers.arxiv_2203_00550.multivariateBlockPermEntropy_affine_pos`,
  `Papers.arxiv_2203_00550.multivariateBlockPermEntropy_const`,
  `Papers.arxiv_2203_00550.multivariateBlockPermEntropy_perm_channels`.
- `Papers.arxiv_2203_00550.twoDimEmbeddingWindows`,
  `Papers.arxiv_2203_00550.card_twoDimEmbeddingWindows`,
  `Papers.arxiv_2203_00550.nonempty_twoDimEmbeddingWindows_iff`,
  `Papers.arxiv_2203_00550.twoDimEmbeddingVec`,
  `Papers.arxiv_2203_00550.twoDimEmbeddingVec_of_mem_windows`,
  `Papers.arxiv_2203_00550.twoDimPermutationEntropy`,
  `Papers.arxiv_2203_00550.twoDimPermutationEntropy_nonneg`,
  `Papers.arxiv_2203_00550.twoDimPermutationEntropy_le_one`,
  `Papers.arxiv_2203_00550.twoDimPermutationEntropy_affine_pos`,
  `Papers.arxiv_2203_00550.twoDimPermutationEntropy_const`.

## Source correspondence

In `Graph_product_Final.tex`:
- Section II-B (, lines 162–168) and Table I (, line 283):
  `channelSeries`, `channelPatternJointFreq`, `mmpePatternFreq`,
  `mmpePatternFreq_eq_sum_channelPatternJointFreq`,
  `mmpePatternFreq_eq_avg_channel_patternFreq`, `multivariateBlockPermEntropy`, and its
  invariance and bound properties.
- Table I (, line 279) and Section IV (, line 259):
  `twoDimEmbeddingWindows`, `twoDimEmbeddingVec`, `twoDimPermutationEntropy`, and its invariance
  and bound properties.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_00550

open PaperLib.InformationTheory Finset Function
open scoped BigOperators

/-! ### 1. Multivariate block permutation entropy (`MMPE`) -/

section MultivariateBlockPermEntropy

/-- Extract the $s$-th univariate channel $(U(t, s))_{t \in \mathrm{Fin}\,n}$ from a $p$-channel
multivariate time series $U : \mathrm{Fin}\,n \times \mathrm{Fin}\,p \to \mathbb{R}$ of length
$n$. -/
def channelSeries {n p : ℕ} (U : Fin n × Fin p → ℝ) (s : Fin p) : Fin n → ℝ :=
  fun t ↦ U (t, s)

/-- Definitional unfolding of `channelSeries`. -/
lemma channelSeries_def {n p : ℕ} (U : Fin n × Fin p → ℝ) (s : Fin p) :
    channelSeries U s = fun t ↦ U (t, s) := rfl

@[simp, grind =]
theorem channelSeries_apply {n p : ℕ} (U : Fin n × Fin p → ℝ) (s : Fin p) (t : Fin n) :
    channelSeries U s t = U (t, s) := rfl

/-- Joint empirical relative frequency $\pi_{s, \pi}$ of ordinal pattern $\pi \in \mathfrak{S}_m$
in channel $s$ of $U$, normalized by the total number $|W_{n, m, L}| \cdot p$ of channel-window
pairs across all $p$ channels (taking value $0$ when $|W_{n, m, L}| \cdot p = 0$). -/
noncomputable def channelPatternJointFreq {n p : ℕ} (U : Fin n × Fin p → ℝ) (m L : ℕ)
    (s : Fin p) (π : Equiv.Perm (Fin m)) : ℝ :=
  (#((timeEmbeddingWindows n m L).filter
    (fun t ↦ ordinalPattern (timeEmbeddingVec (channelSeries U s) m L t) = π)) : ℝ) /
    ((#(timeEmbeddingWindows n m L) * p : ℕ) : ℝ)

/-- Definitional unfolding of `channelPatternJointFreq`. -/
lemma channelPatternJointFreq_def {n p : ℕ} (U : Fin n × Fin p → ℝ) (m L : ℕ)
    (s : Fin p) (π : Equiv.Perm (Fin m)) :
    channelPatternJointFreq U m L s π =
      (#((timeEmbeddingWindows n m L).filter
        (fun t ↦ ordinalPattern (timeEmbeddingVec (channelSeries U s) m L t) = π)) : ℝ) /
        ((#(timeEmbeddingWindows n m L) * p : ℕ) : ℝ) := rfl

/-- Joint empirical channel-pattern frequencies are nonnegative. -/
theorem channelPatternJointFreq_nonneg {n p : ℕ} (U : Fin n × Fin p → ℝ) (m L : ℕ)
    (s : Fin p) (π : Equiv.Perm (Fin m)) :
    0 ≤ channelPatternJointFreq U m L s π :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Marginal pooled empirical pattern distribution $P(\pi)$ of a $p$-channel multivariate time
series $U : \mathrm{Fin}\,n \times \mathrm{Fin}\,p \to \mathbb{R}$ at embedding dimension $m$ and
delay $L$, aggregating delay-embedding ordinal patterns across all channel-window pairs
`timeEmbeddingWindows n m L ×ˢ Finset.univ`. -/
noncomputable def mmpePatternFreq {n p : ℕ} (U : Fin n × Fin p → ℝ) (m L : ℕ) :
    Equiv.Perm (Fin m) → ℝ :=
  patternFreq (timeEmbeddingWindows n m L ×ˢ (Finset.univ : Finset (Fin p)))
    (fun q ↦ ordinalPattern (timeEmbeddingVec (channelSeries U q.2) m L q.1))

/-- Definitional unfolding of `mmpePatternFreq`. -/
lemma mmpePatternFreq_def {n p : ℕ} (U : Fin n × Fin p → ℝ) (m L : ℕ) :
    mmpePatternFreq U m L =
      patternFreq (timeEmbeddingWindows n m L ×ˢ (Finset.univ : Finset (Fin p)))
        (fun q ↦ ordinalPattern (timeEmbeddingVec (channelSeries U q.2) m L q.1)) := rfl

/-- Pointwise evaluation of `mmpePatternFreq` at $\pi \in \mathfrak{S}_m$. -/
lemma mmpePatternFreq_apply {n p : ℕ} (U : Fin n × Fin p → ℝ) (m L : ℕ)
    (π : Equiv.Perm (Fin m)) :
    mmpePatternFreq U m L π =
      patternFreq (timeEmbeddingWindows n m L ×ˢ (Finset.univ : Finset (Fin p)))
        (fun q ↦ ordinalPattern (timeEmbeddingVec (channelSeries U q.2) m L q.1)) π := rfl

/-- **Marginal decomposition of pooled pattern frequencies**: for every pattern
$\pi \in \mathfrak{S}_m$, the pooled marginal pattern frequency $P(\pi)$ equals the sum of the
joint channel-pattern frequencies $\sum_{s \in \mathrm{Fin}\,p} \pi_{s, \pi}$. -/
theorem mmpePatternFreq_eq_sum_channelPatternJointFreq {n p : ℕ}
    (U : Fin n × Fin p → ℝ) (m L : ℕ) (π : Equiv.Perm (Fin m)) :
    mmpePatternFreq U m L π = ∑ s : Fin p, channelPatternJointFreq U m L s π := by
  let W : Finset (Fin n) := timeEmbeddingWindows n m L
  let P : Fin n × Fin p → Prop :=
    fun q ↦ ordinalPattern (timeEmbeddingVec (channelSeries U q.2) m L q.1) = π
  rw [mmpePatternFreq_apply, patternFreq_eq_filter_div]
  have hcard_prod : #(W ×ˢ (Finset.univ : Finset (Fin p))) = #W * p := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hcard_filt :
      #((W ×ˢ (Finset.univ : Finset (Fin p))).filter P) =
        ∑ s : Fin p, #(W.filter (fun t ↦ P (t, s))) := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.card_filter]
  change (#((W ×ˢ (Finset.univ : Finset (Fin p))).filter P) : ℝ) /
      (#(W ×ˢ (Finset.univ : Finset (Fin p))) : ℝ) =
    ∑ s : Fin p, channelPatternJointFreq U m L s π
  rw [hcard_prod, hcard_filt, Nat.cast_sum, Finset.sum_div]
  rfl

/-- **Channel-average decomposition of pooled pattern frequencies**: for $p \ge 1$, the pooled
pattern frequency `mmpePatternFreq U m L π` equals the arithmetic mean across channels of the
univariate channel pattern frequencies. -/
theorem mmpePatternFreq_eq_avg_channel_patternFreq {n p : ℕ} (hp : 1 ≤ p)
    (U : Fin n × Fin p → ℝ) (m L : ℕ) (π : Equiv.Perm (Fin m)) :
    mmpePatternFreq U m L π =
      (∑ s : Fin p, patternFreq (timeEmbeddingWindows n m L)
        (fun t ↦ ordinalPattern (timeEmbeddingVec (channelSeries U s) m L t)) π) / (p : ℝ) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mmpePatternFreq_eq_sum_channelPatternJointFreq, eq_div_iff hp_ne, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [channelPatternJointFreq_def, patternFreq_eq_filter_div, Nat.cast_mul, ← div_div,
    div_mul_cancel₀ _ hp_ne]

/-- Permuting the channels of $U$ by $\sigma \in \mathfrak{S}_p$ leaves `mmpePatternFreq`
invariant. -/
theorem mmpePatternFreq_perm_channels {n p : ℕ} (σ : Equiv.Perm (Fin p))
    (U : Fin n × Fin p → ℝ) (m L : ℕ) :
    mmpePatternFreq (fun q ↦ U (q.1, σ q.2)) m L = mmpePatternFreq U m L := by
  rw [mmpePatternFreq_def, mmpePatternFreq_def]
  let e : Fin n × Fin p ≃ Fin n × Fin p := Equiv.prodCongr (Equiv.refl (Fin n)) σ
  let S : Finset (Fin n × Fin p) := timeEmbeddingWindows n m L ×ˢ (Finset.univ : Finset (Fin p))
  have hS : S = S.map e.toEmbedding := by
    ext ⟨t, s⟩
    simp only [S, Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_map,
      Equiv.toEmbedding_apply]
    refine ⟨fun ht ↦ ⟨(t, σ.symm s), ht, by simp [e]⟩, ?_⟩
    rintro ⟨⟨t', s'⟩, ht', hts⟩
    have ht_eq : t' = t := congrArg Prod.fst hts
    exact ht_eq ▸ ht'
  symm
  exact patternFreq_equiv e S S _ _ hS fun _ _ ↦ rfl

/-- Morabito–Labate–La Foresta–Bramanti–Morabito–Palamara single-scale block multivariate
permutation entropy $\mathrm{MMPE}(U, m, L)$, defined as the normalized Shannon entropy of the
pooled marginal pattern distribution `mmpePatternFreq U m L`. -/
noncomputable def multivariateBlockPermEntropy {n p : ℕ} (U : Fin n × Fin p → ℝ) (m L : ℕ) : ℝ :=
  normalizedPermEntropy (mmpePatternFreq U m L)

/-- Definitional unfolding of `multivariateBlockPermEntropy`. -/
lemma multivariateBlockPermEntropy_def {n p : ℕ} (U : Fin n × Fin p → ℝ) (m L : ℕ) :
    multivariateBlockPermEntropy U m L = normalizedPermEntropy (mmpePatternFreq U m L) := rfl

/-- Block multivariate permutation entropy is nonnegative for all $U$, $m$, and $L$. -/
theorem multivariateBlockPermEntropy_nonneg {n p : ℕ} (U : Fin n × Fin p → ℝ) (m L : ℕ) :
    0 ≤ multivariateBlockPermEntropy U m L := by
  rw [multivariateBlockPermEntropy_def, mmpePatternFreq_def]
  exact normalizedPermEntropy_patternFreq_nonneg _ _

/-- For $m \ge 2$, $(m - 1) L < n$, and $p \ge 1$, block multivariate permutation entropy is at
most $1$. -/
theorem multivariateBlockPermEntropy_le_one {n p m L : ℕ} (U : Fin n × Fin p → ℝ)
    (hm : 2 ≤ m) (hwin : (m - 1) * L < n) (hp : 1 ≤ p) :
    multivariateBlockPermEntropy U m L ≤ 1 := by
  have hW : (timeEmbeddingWindows n m L).Nonempty :=
    (nonempty_timeEmbeddingWindows_iff (by omega)).mpr hwin
  have hP : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  rw [multivariateBlockPermEntropy_def, mmpePatternFreq_def]
  exact normalizedPermEntropy_patternFreq_le_one hm (hW.product hP) _

/-- Positive affine rescaling $u \mapsto a u + b$ ($a > 0$) leaves block multivariate permutation
entropy invariant. -/
theorem multivariateBlockPermEntropy_affine_pos {n p : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ)
    (U : Fin n × Fin p → ℝ) (m L : ℕ) :
    multivariateBlockPermEntropy (fun q ↦ a * U q + b) m L =
      multivariateBlockPermEntropy U m L := by
  rw [multivariateBlockPermEntropy_def, multivariateBlockPermEntropy_def, mmpePatternFreq_def,
    mmpePatternFreq_def]
  congr 1
  refine patternFreq_congr rfl fun q hq ↦ ?_
  have hq₁ : q.1 ∈ timeEmbeddingWindows n m L := (Finset.mem_product.mp hq).1
  have hvec :
      timeEmbeddingVec (channelSeries (fun r ↦ a * U r + b) q.2) m L q.1 =
        fun j ↦ a * timeEmbeddingVec (channelSeries U q.2) m L q.1 j + b := by
    funext j
    rw [timeEmbeddingVec_of_mem_windows _ hq₁ j, timeEmbeddingVec_of_mem_windows _ hq₁ j,
      channelSeries_apply, channelSeries_apply]
  rw [hvec, ordinalPattern_affine_pos ha b]

/-- Every constant multivariate signal has zero block multivariate permutation entropy. -/
@[simp]
theorem multivariateBlockPermEntropy_const {n p : ℕ} (c : ℝ) (m L : ℕ) :
    multivariateBlockPermEntropy (fun _ : Fin n × Fin p ↦ c) m L = 0 := by
  rw [multivariateBlockPermEntropy_def, mmpePatternFreq_def]
  refine normalizedPermEntropy_patternFreq_eq_zero_of_const _ _ 1 fun q hq ↦ ?_
  have hq₁ : q.1 ∈ timeEmbeddingWindows n m L := (Finset.mem_product.mp hq).1
  have hvec :
      timeEmbeddingVec (channelSeries (fun _ : Fin n × Fin p ↦ c) q.2) m L q.1 =
        fun _ : Fin m ↦ c := by
    funext j
    rw [timeEmbeddingVec_of_mem_windows _ hq₁ j, channelSeries_apply]
  rw [hvec, ordinalPattern_const]

/-- Permuting the channels of $U$ by any $\sigma \in \mathfrak{S}_p$ leaves
`multivariateBlockPermEntropy` invariant. -/
theorem multivariateBlockPermEntropy_perm_channels {n p : ℕ} (σ : Equiv.Perm (Fin p))
    (U : Fin n × Fin p → ℝ) (m L : ℕ) :
    multivariateBlockPermEntropy (fun q ↦ U (q.1, σ q.2)) m L =
      multivariateBlockPermEntropy U m L := by
  rw [multivariateBlockPermEntropy_def, multivariateBlockPermEntropy_def,
    mmpePatternFreq_perm_channels]

end MultivariateBlockPermEntropy

/-! ### 2. Two-dimensional permutation entropy (`PE_2D`) -/

section TwoDimPermutationEntropy

/-- Admissible two-dimensional delay-embedding starting coordinates
`timeEmbeddingWindows n m₁ L₁ ×ˢ timeEmbeddingWindows p m₂ L₂` for an $(n \times p)$ array at
embedding dimensions $(m_1, m_2)$ and delays $(L_1, L_2)$. -/
def twoDimEmbeddingWindows (n p m₁ m₂ L₁ L₂ : ℕ) : Finset (Fin n × Fin p) :=
  timeEmbeddingWindows n m₁ L₁ ×ˢ timeEmbeddingWindows p m₂ L₂

/-- Definitional unfolding of `twoDimEmbeddingWindows`. -/
lemma twoDimEmbeddingWindows_def (n p m₁ m₂ L₁ L₂ : ℕ) :
    twoDimEmbeddingWindows n p m₁ m₂ L₁ L₂ =
      timeEmbeddingWindows n m₁ L₁ ×ˢ timeEmbeddingWindows p m₂ L₂ := rfl

@[simp, grind =]
theorem mem_twoDimEmbeddingWindows_iff {n p m₁ m₂ L₁ L₂ : ℕ} {q : Fin n × Fin p} :
    q ∈ twoDimEmbeddingWindows n p m₁ m₂ L₁ L₂ ↔
      q.1.val + (m₁ - 1) * L₁ < n ∧ q.2.val + (m₂ - 1) * L₂ < p := by
  simp [twoDimEmbeddingWindows_def]

/-- For $m_1 \ge 1$ and $m_2 \ge 1$, the number of admissible two-dimensional delay-embedding
windows in an $(n \times p)$ array is $(n - (m_1 - 1) L_1)(p - (m_2 - 1) L_2)$. -/
theorem card_twoDimEmbeddingWindows {n p m₁ m₂ L₁ L₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    #(twoDimEmbeddingWindows n p m₁ m₂ L₁ L₂) =
      (n - (m₁ - 1) * L₁) * (p - (m₂ - 1) * L₂) := by
  rw [twoDimEmbeddingWindows_def, Finset.card_product, card_timeEmbeddingWindows hm₁,
    card_timeEmbeddingWindows hm₂]

/-- For $m_1 \ge 1$ and $m_2 \ge 1$, `twoDimEmbeddingWindows n p m₁ m₂ L₁ L₂` is nonempty if and
only if $(m_1 - 1) L_1 < n$ and $(m_2 - 1) L_2 < p$. -/
theorem nonempty_twoDimEmbeddingWindows_iff {n p m₁ m₂ L₁ L₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    (twoDimEmbeddingWindows n p m₁ m₂ L₁ L₂).Nonempty ↔
      (m₁ - 1) * L₁ < n ∧ (m₂ - 1) * L₂ < p := by
  constructor
  · rintro ⟨⟨t, s⟩, hts⟩
    rw [twoDimEmbeddingWindows_def, Finset.mem_product] at hts
    exact ⟨(nonempty_timeEmbeddingWindows_iff hm₁).mp ⟨t, hts.1⟩,
      (nonempty_timeEmbeddingWindows_iff hm₂).mp ⟨s, hts.2⟩⟩
  · rintro ⟨h₁, h₂⟩
    exact ((nonempty_timeEmbeddingWindows_iff hm₁).mpr h₁).product
      ((nonempty_timeEmbeddingWindows_iff hm₂).mpr h₂)

/-- Linearized two-dimensional $(m_1 \times m_2)$ delay-embedding patch vector of
$U : \mathrm{Fin}\,n \times \mathrm{Fin}\,p \to \mathbb{R}$ anchored at $q = (t, s)$ with delays
$(L_1, L_2)$, indexed via `finProdFinEquiv.symm : Fin (m₁ * m₂) → Fin m₁ × Fin m₂` and extended by
$0$ outside array bounds. -/
def twoDimEmbeddingVec {n p : ℕ} (U : Fin n × Fin p → ℝ) (m₁ m₂ L₁ L₂ : ℕ)
    (q : Fin n × Fin p) (idx : Fin (m₁ * m₂)) : ℝ :=
  if h₁ : q.1.val + (finProdFinEquiv.symm idx).1.val * L₁ < n then
    if h₂ : q.2.val + (finProdFinEquiv.symm idx).2.val * L₂ < p then
      U (⟨q.1.val + (finProdFinEquiv.symm idx).1.val * L₁, h₁⟩,
        ⟨q.2.val + (finProdFinEquiv.symm idx).2.val * L₂, h₂⟩)
    else 0
  else 0

/-- Definitional unfolding of `twoDimEmbeddingVec`. -/
lemma twoDimEmbeddingVec_def {n p : ℕ} (U : Fin n × Fin p → ℝ) (m₁ m₂ L₁ L₂ : ℕ)
    (q : Fin n × Fin p) (idx : Fin (m₁ * m₂)) :
    twoDimEmbeddingVec U m₁ m₂ L₁ L₂ q idx =
      if h₁ : q.1.val + (finProdFinEquiv.symm idx).1.val * L₁ < n then
        if h₂ : q.2.val + (finProdFinEquiv.symm idx).2.val * L₂ < p then
          U (⟨q.1.val + (finProdFinEquiv.symm idx).1.val * L₁, h₁⟩,
            ⟨q.2.val + (finProdFinEquiv.symm idx).2.val * L₂, h₂⟩)
        else 0
      else 0 := rfl

/-- Evaluation of `twoDimEmbeddingVec` whenever both shifted coordinates lie in bounds. -/
theorem twoDimEmbeddingVec_eq_of_lt {n p m₁ m₂ L₁ L₂ : ℕ} (U : Fin n × Fin p → ℝ)
    (q : Fin n × Fin p) (idx : Fin (m₁ * m₂))
    (h₁ : q.1.val + (finProdFinEquiv.symm idx).1.val * L₁ < n)
    (h₂ : q.2.val + (finProdFinEquiv.symm idx).2.val * L₂ < p) :
    twoDimEmbeddingVec U m₁ m₂ L₁ L₂ q idx =
      U (⟨q.1.val + (finProdFinEquiv.symm idx).1.val * L₁, h₁⟩,
        ⟨q.2.val + (finProdFinEquiv.symm idx).2.val * L₂, h₂⟩) := by
  rw [twoDimEmbeddingVec_def, dite_eq_left h₁, dite_eq_left h₂]

/-- For every admissible window anchor $q \in \mathrm{twoDimEmbeddingWindows}\,n\,p\,m_1\,m_2\,
L_1\,L_2$ and patch index `idx : Fin (m₁ * m₂)`, `twoDimEmbeddingVec` evaluates $U$ at the shifted
grid point $(q_1 + i_1 L_1, q_2 + i_2 L_2)$ where $(i_1, i_2) = \mathrm{finProdFinEquiv}^{-1}
(\mathrm{idx})$. -/
theorem twoDimEmbeddingVec_of_mem_windows {n p m₁ m₂ L₁ L₂ : ℕ} (U : Fin n × Fin p → ℝ)
    {q : Fin n × Fin p} (hq : q ∈ twoDimEmbeddingWindows n p m₁ m₂ L₁ L₂)
    (idx : Fin (m₁ * m₂)) :
    twoDimEmbeddingVec U m₁ m₂ L₁ L₂ q idx =
      U (⟨q.1.val + (finProdFinEquiv.symm idx).1.val * L₁,
          add_mul_lt_of_mem_timeEmbeddingWindows (Finset.mem_product.mp hq).1
            (finProdFinEquiv.symm idx).1⟩,
        ⟨q.2.val + (finProdFinEquiv.symm idx).2.val * L₂,
          add_mul_lt_of_mem_timeEmbeddingWindows (Finset.mem_product.mp hq).2
            (finProdFinEquiv.symm idx).2⟩) :=
  twoDimEmbeddingVec_eq_of_lt U q idx _ _

/-- Morel–Humeau-Heurtier two-dimensional permutation entropy
$\mathrm{PE}_{2\mathrm{D}}(U, m_1, m_2, L_1, L_2)$ of an $(n \times p)$ array
$U : \mathrm{Fin}\,n \times \mathrm{Fin}\,p \to \mathbb{R}$ at embedding dimensions $(m_1, m_2)$
and delays $(L_1, L_2)$. -/
noncomputable def twoDimPermutationEntropy {n p : ℕ} (U : Fin n × Fin p → ℝ)
    (m₁ m₂ L₁ L₂ : ℕ) : ℝ :=
  normalizedPermEntropy (patternFreq (twoDimEmbeddingWindows n p m₁ m₂ L₁ L₂)
    (fun q ↦ ordinalPattern (twoDimEmbeddingVec U m₁ m₂ L₁ L₂ q)))

/-- Definitional unfolding of `twoDimPermutationEntropy`. -/
lemma twoDimPermutationEntropy_def {n p : ℕ} (U : Fin n × Fin p → ℝ)
    (m₁ m₂ L₁ L₂ : ℕ) :
    twoDimPermutationEntropy U m₁ m₂ L₁ L₂ =
      normalizedPermEntropy (patternFreq (twoDimEmbeddingWindows n p m₁ m₂ L₁ L₂)
        (fun q ↦ ordinalPattern (twoDimEmbeddingVec U m₁ m₂ L₁ L₂ q))) := rfl

/-- Two-dimensional permutation entropy is nonnegative for all $U$, $m_1, m_2$, and $L_1, L_2$. -/
theorem twoDimPermutationEntropy_nonneg {n p : ℕ} (U : Fin n × Fin p → ℝ)
    (m₁ m₂ L₁ L₂ : ℕ) :
    0 ≤ twoDimPermutationEntropy U m₁ m₂ L₁ L₂ := by
  rw [twoDimPermutationEntropy_def]
  exact normalizedPermEntropy_patternFreq_nonneg _ _

/-- For $m_1 m_2 \ge 2$, $(m_1 - 1) L_1 < n$, and $(m_2 - 1) L_2 < p$, two-dimensional permutation
entropy is at most $1$. -/
theorem twoDimPermutationEntropy_le_one {n p m₁ m₂ L₁ L₂ : ℕ} (U : Fin n × Fin p → ℝ)
    (hm : 2 ≤ m₁ * m₂) (hwin₁ : (m₁ - 1) * L₁ < n) (hwin₂ : (m₂ - 1) * L₂ < p) :
    twoDimPermutationEntropy U m₁ m₂ L₁ L₂ ≤ 1 := by
  have hm₁ : 1 ≤ m₁ := by
    by_contra h
    have hm₁0 : m₁ = 0 := by omega
    simp [hm₁0] at hm
  have hm₂ : 1 ≤ m₂ := by
    by_contra h
    have hm₂0 : m₂ = 0 := by omega
    simp [hm₂0] at hm
  have hS : (twoDimEmbeddingWindows n p m₁ m₂ L₁ L₂).Nonempty :=
    (nonempty_twoDimEmbeddingWindows_iff hm₁ hm₂).mpr ⟨hwin₁, hwin₂⟩
  rw [twoDimPermutationEntropy_def]
  exact normalizedPermEntropy_patternFreq_le_one hm hS _

/-- Positive affine rescaling $u \mapsto a u + b$ ($a > 0$) leaves two-dimensional permutation
entropy invariant. -/
theorem twoDimPermutationEntropy_affine_pos {n p : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ)
    (U : Fin n × Fin p → ℝ) (m₁ m₂ L₁ L₂ : ℕ) :
    twoDimPermutationEntropy (fun q ↦ a * U q + b) m₁ m₂ L₁ L₂ =
      twoDimPermutationEntropy U m₁ m₂ L₁ L₂ := by
  rw [twoDimPermutationEntropy_def, twoDimPermutationEntropy_def]
  congr 1
  refine patternFreq_congr rfl fun q hq ↦ ?_
  have hvec :
      twoDimEmbeddingVec (fun r ↦ a * U r + b) m₁ m₂ L₁ L₂ q =
        fun idx ↦ a * twoDimEmbeddingVec U m₁ m₂ L₁ L₂ q idx + b := by
    funext idx
    rw [twoDimEmbeddingVec_of_mem_windows _ hq idx, twoDimEmbeddingVec_of_mem_windows _ hq idx]
  rw [hvec, ordinalPattern_affine_pos ha b]

/-- Every constant $(n \times p)$ array has zero two-dimensional permutation entropy. -/
@[simp]
theorem twoDimPermutationEntropy_const {n p : ℕ} (c : ℝ) (m₁ m₂ L₁ L₂ : ℕ) :
    twoDimPermutationEntropy (fun _ : Fin n × Fin p ↦ c) m₁ m₂ L₁ L₂ = 0 := by
  rw [twoDimPermutationEntropy_def]
  refine normalizedPermEntropy_patternFreq_eq_zero_of_const _ _ 1 fun q hq ↦ ?_
  have hvec :
      twoDimEmbeddingVec (fun _ : Fin n × Fin p ↦ c) m₁ m₂ L₁ L₂ q =
        fun _ : Fin (m₁ * m₂) ↦ c := by
    funext idx
    rw [twoDimEmbeddingVec_of_mem_windows _ hq idx]
  rw [hvec, ordinalPattern_const]

end TwoDimPermutationEntropy

end Papers.arxiv_2203_00550
