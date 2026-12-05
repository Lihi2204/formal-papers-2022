module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Østergaard, "Stabilizing Error
   Correction Codes for Controlling LTI Systems over Erasure Channels", arXiv:2201.05488 (v1),
   https://arxiv.org/abs/2201.05488. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Basic

import Mathlib.Algebra.Order.Ring.Pow

/-!
# Causal Coders, Stabilizing Codes, and Code Efficiency (`arXiv:2201.05488v1`, Sections III–IV)

Formalizes the time-varying causal encoder-decoder architecture over $k$-channel digital erasure
links, the $(k, k')$ signal-to-noise ratio ($\mathrm{SNR}$) stabilizing code predicate, and the
code efficiency $\eta$ from Jan Østergaard, *Stabilizing Error Correction Codes for Controlling
LTI Systems over Erasure Channels* (`arXiv:2201.05488v1`).

## Main declarations

- `Papers.arxiv_2201_05488.ErasurePattern`, `Papers.arxiv_2201_05488.CausalEncoder`,
  `Papers.arxiv_2201_05488.CausalDecoder`, `Papers.arxiv_2201_05488.CausalCoderSystem`,
  `Papers.arxiv_2201_05488.CausalCoderSystem.encodeSeq`,
  `Papers.arxiv_2201_05488.CausalCoderSystem.decodeSeq`: time-varying causal one-to-$k$ encoders
  $\mathcal{E}_i(y^i, s^i)$, erasure-indexed causal decoders
  $\mathcal{D}_i^{\mathcal{I}^i}(y_c^{\mathcal{I}^i}, s^{\mathcal{I}^i})$, and closed-loop
  sequence evaluation.
- `Papers.arxiv_2201_05488.CausalCoderSystem.encodeSeq_prefix_congr`,
  `Papers.arxiv_2201_05488.CausalCoderSystem.decodeSeq_prefix_congr`: exact causality theorems
  showing that time-$i$ encoder and decoder outputs depend only on plant outputs, side
  information, and erasure patterns at times $t \le i$.
- `Papers.arxiv_2201_05488.linearAveragingCoder`,
  `Papers.arxiv_2201_05488.linearAveragingCoder_encodeSeq`,
  `Papers.arxiv_2201_05488.linearAveragingCoder_decodeSeq_of_nonempty`,
  `Papers.arxiv_2201_05488.linearAveragingCoder_nontrivial`: delayless linear averaging
  causal coder witness and proof of nontriviality for $k \ge 1$.
- `Papers.arxiv_2201_05488.IsSnrStabilizingCode`,
  `Papers.arxiv_2201_05488.isSnrStabilizingCode_iff`,
  `Papers.arxiv_2201_05488.IsSnrStabilizingCode.mono_subset`,
  `Papers.arxiv_2201_05488.IsSnrStabilizingCodeWeak`,
  `Papers.arxiv_2201_05488.IsSnrStabilizingCode.toWeak`,
  `Papers.arxiv_2201_05488.example1_isSnrStabilizingCode`: strict and boundary $(k, k')$
  SNR-stabilizing code predicates, reception-threshold monotonicity, and Example 1 instantiation.
- `Papers.arxiv_2201_05488.codeEfficiency`, `Papers.arxiv_2201_05488.codeEfficiency_def`,
  `Papers.arxiv_2201_05488.codeEfficiency_nonneg`,
  `Papers.arxiv_2201_05488.codeEfficiency_le_one_of_le_pow`,
  `Papers.arxiv_2201_05488.codeEfficiency_indep_le_one`,
  `Papers.arxiv_2201_05488.codeEfficiency_repetition`,
  `Papers.arxiv_2201_05488.errata_efficiency_gt_one_of_neg_corr`: code efficiency $\eta$,
  nonnegativity, unit upper bound for independent encodings via Bernoulli's inequality, repetition
  code efficiency $1 / k$, and negatively correlated counterexample $\eta > 1$.

## Source correspondence

- Specification file: `stabilizing_codes_cdc_2021.tex`
  - Section III, Equations (9)–(10) (lines 285–300): `ErasurePattern`, `CausalEncoder`,
    `CausalDecoder`, `CausalCoderSystem`, `CausalCoderSystem.encodeSeq`,
    `CausalCoderSystem.decodeSeq`, `CausalCoderSystem.encodeSeq_prefix_congr`,
    `CausalCoderSystem.decodeSeq_prefix_congr`, `linearAveragingCoder`.
  - Section IV, Definition 2 (lines 324–327, 162, 334, 384, 525): `IsSnrStabilizingCode`,
    `isSnrStabilizingCode_iff`, `IsSnrStabilizingCode.mono_subset`, `IsSnrStabilizingCodeWeak`,
    `IsSnrStabilizingCode.toWeak`.
  - Section IV, Definition 3, Equation (11) (, lines 341–348): `codeEfficiency`,
    `codeEfficiency_def`, `codeEfficiency_nonneg`, `codeEfficiency_le_one_of_le_pow`,
    `codeEfficiency_indep_le_one`.
  - Section IV, line 356: `codeEfficiency_repetition`.
  - Section IV-A, Example 1 (lines 480–482): `example1_isSnrStabilizingCode`,
    `not_example1_isSnrStabilizingCode_one`.

## Formalization Notes

- Section IV, Definition 3, Equation (11) (`stabilizing_codes_cdc_2021.tex`, line 345): prints
  $0 \le \eta \le 1$ unconditionally. While $\eta \ge 0$ holds whenever $k \ge 1$,
  $\hat{\gamma} > 0$, and $\tilde{\gamma} \ge 0$ (`codeEfficiency_nonneg`), and $\eta \le 1$
  holds whenever $1 + \tilde{\gamma} \le (1 + \hat{\gamma})^k$ (`codeEfficiency_le_one_of_le_pow`,
  covering independent encodings where $\tilde{\gamma} = k\hat{\gamma}$ in
  `codeEfficiency_indep_le_one`), negatively correlated multiple-description codes can achieve
  $1 + \tilde{\gamma} > (1 + \hat{\gamma})^k$ and hence $\eta > 1$. In particular, for $k = 2$,
  unit variances $\sigma_v^2 = \sigma^2 = 1$, and noise correlation $\rho = -0.9 \in (-1, 0]$,
  the single-description SNR is $\hat{\gamma} = 1$ and the combined two-description SNR is
  $\tilde{\gamma} = 2 / (1 + \rho) = 20$, giving $\eta = \log_2(21) / 2 > 1$
  (`errata_efficiency_gt_one_of_neg_corr` and `errata_neg_corr_two_desc_efficiency_gt_one`).
-/

@[expose] public section

namespace Papers.arxiv_2201_05488

/-! ### Causal Encoders and Erasure-Indexed Decoders -/

/-- Index subset $\mathcal{I}(i) \subseteq \{0, \dots, k - 1\}$ of channel descriptions received
at discrete time $i$ over a $k$-channel digital erasure link. -/
abbrev ErasurePattern (k : ℕ) : Type :=
  Finset (Fin k)

/-- Time-varying causal one-to-$k$ encoder $\mathcal{E}_i(y^i, s^i)$ mapping the history of
scalar plant outputs $y^i \in \mathbb{R}^{i+1}$ and side information $s^i \in \mathcal{S}^{i+1}$
up to discrete time $i$ to $k$ channel descriptions in $\mathcal{Y}_c^k$. -/
def CausalEncoder (k : ℕ) (YC S : Type*) : Type _ :=
  ∀ i : ℕ, (Fin (i + 1) → ℝ) × (Fin (i + 1) → S) → (Fin k → YC)

/-- Time-varying causal erasure-indexed decoder
$\mathcal{D}_i^{\mathcal{I}^i}(y_c^{\mathcal{I}^i}, s^{\mathcal{I}^i})$ mapping the erasure
pattern history $\mathcal{I}^i$ and the received channel descriptions and side information up to
time $i$ to a scalar control input $u(i) \in \mathbb{R}$. -/
def CausalDecoder (k : ℕ) (YC S : Type*) : Type _ :=
  ∀ i : ℕ, (I : Fin (i + 1) → ErasurePattern k) →
    (∀ t : Fin (i + 1), I t → YC) × (∀ t : Fin (i + 1), I t → S) → ℝ

/-- Joint causal encoder-decoder pair $(\mathcal{E}, \mathcal{D})$ operating over a $k$-channel
erasure link with channel alphabet $\mathcal{Y}_c$ and side-information alphabet $\mathcal{S}$. -/
@[ext] structure CausalCoderSystem (k : ℕ) (YC S : Type*) where
  /-- Time-varying causal one-to-$k$ encoder generating $k$ channel descriptions per time step. -/
  encoder : CausalEncoder k YC S
  /-- Time-varying causal erasure-indexed decoder reconstructing the scalar control signal. -/
  decoder : CausalDecoder k YC S

/-- Closed-loop encoder output $y_c(i) = \mathcal{E}_i(y^i, s^i) \in \mathcal{Y}_c^k$ at time $i$
induced by plant output sequence $y : \mathbb{N} \to \mathbb{R}$ and side-information sequence
$s : \mathbb{N} \to \mathcal{S}$. -/
def CausalCoderSystem.encodeSeq {k : ℕ} {YC S : Type*} (sys : CausalCoderSystem k YC S)
    (y : ℕ → ℝ) (s : ℕ → S) (i : ℕ) : Fin k → YC :=
  sys.encoder i (fun t ↦ y t.1, fun t ↦ s t.1)

/-- Defining unfolding equation for `CausalCoderSystem.encodeSeq`. -/
theorem CausalCoderSystem.encodeSeq_def {k : ℕ} {YC S : Type*}
    (sys : CausalCoderSystem k YC S) (y : ℕ → ℝ) (s : ℕ → S) (i : ℕ) :
    sys.encodeSeq y s i = sys.encoder i (fun t ↦ y t.1, fun t ↦ s t.1) :=
  rfl

/-- Componentwise evaluation of `CausalCoderSystem.encodeSeq` at channel index $j$. -/
theorem CausalCoderSystem.encodeSeq_apply {k : ℕ} {YC S : Type*}
    (sys : CausalCoderSystem k YC S) (y : ℕ → ℝ) (s : ℕ → S) (i : ℕ) (j : Fin k) :
    sys.encodeSeq y s i j = sys.encoder i (fun t ↦ y t.1, fun t ↦ s t.1) j :=
  rfl

/-- Closed-loop decoder output
$u(i) = \mathcal{D}_i^{\mathcal{I}^i}(y_c^{\mathcal{I}^i}, s^{\mathcal{I}^i}) \in \mathbb{R}$ at
time $i$ under channel erasure pattern sequence $I : \mathbb{N} \to \mathrm{ErasurePattern}\,k$. -/
def CausalCoderSystem.decodeSeq {k : ℕ} {YC S : Type*} (sys : CausalCoderSystem k YC S)
    (y : ℕ → ℝ) (s : ℕ → S) (I : ℕ → ErasurePattern k) (i : ℕ) : ℝ :=
  sys.decoder i (fun t ↦ I t.1)
    (fun t d ↦ sys.encodeSeq y s t.1 d.1, fun t _d ↦ s t.1)

/-- Defining unfolding equation for `CausalCoderSystem.decodeSeq`. -/
theorem CausalCoderSystem.decodeSeq_def {k : ℕ} {YC S : Type*}
    (sys : CausalCoderSystem k YC S) (y : ℕ → ℝ) (s : ℕ → S)
    (I : ℕ → ErasurePattern k) (i : ℕ) :
    sys.decodeSeq y s I i =
      sys.decoder i (fun t ↦ I t.1)
        (fun t d ↦ sys.encodeSeq y s t.1 d.1, fun t _d ↦ s t.1) :=
  rfl

/-- Exact causality of `CausalCoderSystem.encodeSeq`: the $k$-tuple of channel descriptions
transmitted at time $i$ depends only on plant outputs $y(t)$ and side information $s(t)$ for
$t \le i$. -/
theorem CausalCoderSystem.encodeSeq_prefix_congr {k : ℕ} {YC S : Type*}
    (sys : CausalCoderSystem k YC S) {y₁ y₂ : ℕ → ℝ} {s₁ s₂ : ℕ → S} {i : ℕ}
    (hy : ∀ t ≤ i, y₁ t = y₂ t) (hs : ∀ t ≤ i, s₁ t = s₂ t) :
    sys.encodeSeq y₁ s₁ i = sys.encodeSeq y₂ s₂ i := by
  rw [encodeSeq_def, encodeSeq_def]
  congr 1
  exact Prod.ext
    (funext fun t ↦ hy t.1 (Nat.lt_succ_iff.mp t.2))
    (funext fun t ↦ hs t.1 (Nat.lt_succ_iff.mp t.2))

/-- Exact causality of `CausalCoderSystem.decodeSeq`: the scalar control signal $u(i)$ decoded
at time $i$ depends only on plant outputs $y(t)$, side information $s(t)$, and received
description index subsets $I(t)$ for $t \le i$. -/
theorem CausalCoderSystem.decodeSeq_prefix_congr {k : ℕ} {YC S : Type*}
    (sys : CausalCoderSystem k YC S) {y₁ y₂ : ℕ → ℝ} {s₁ s₂ : ℕ → S}
    {I₁ I₂ : ℕ → ErasurePattern k} {i : ℕ}
    (hy : ∀ t ≤ i, y₁ t = y₂ t) (hs : ∀ t ≤ i, s₁ t = s₂ t)
    (hI : ∀ t ≤ i, I₁ t = I₂ t) :
    sys.decodeSeq y₁ s₁ I₁ i = sys.decodeSeq y₂ s₂ I₂ i := by
  rw [decodeSeq_def, decodeSeq_def]
  let eval : (J : Fin (i + 1) → ErasurePattern k) →
      (Fin (i + 1) → Fin k → YC) → (Fin (i + 1) → S) → ℝ :=
    fun J enc side ↦ sys.decoder i J (fun t d ↦ enc t d.1, fun t _ ↦ side t)
  change eval (fun t ↦ I₁ t.1) (fun t ↦ sys.encodeSeq y₁ s₁ t.1) (fun t ↦ s₁ t.1) =
    eval (fun t ↦ I₂ t.1) (fun t ↦ sys.encodeSeq y₂ s₂ t.1) (fun t ↦ s₂ t.1)
  have hI_eq : (fun t : Fin (i + 1) ↦ I₁ t.1) = (fun t : Fin (i + 1) ↦ I₂ t.1) :=
    funext fun t ↦ hI t.1 (Nat.lt_succ_iff.mp t.2)
  have hEnc_eq :
      (fun t : Fin (i + 1) ↦ sys.encodeSeq y₁ s₁ t.1) =
        (fun t : Fin (i + 1) ↦ sys.encodeSeq y₂ s₂ t.1) :=
    funext fun t ↦ sys.encodeSeq_prefix_congr
      (fun r hr ↦ hy r (le_trans hr (Nat.lt_succ_iff.mp t.2)))
      (fun r hr ↦ hs r (le_trans hr (Nat.lt_succ_iff.mp t.2)))
  have hSide_eq : (fun t : Fin (i + 1) ↦ s₁ t.1) = (fun t : Fin (i + 1) ↦ s₂ t.1) :=
    funext fun t ↦ hs t.1 (Nat.lt_succ_iff.mp t.2)
  rw [hI_eq, hEnc_eq, hSide_eq]

/-- Delayless linear averaging causal coder: at time $i$, encodes the current scalar plant
output $y(i)$ into $k$ real descriptions and reconstructs $u(i)$ as the arithmetic average of
the received descriptions in $\mathcal{I}(i)$ (returning $0$ when $\mathcal{I}(i) = \emptyset$). -/
noncomputable def linearAveragingCoder (k : ℕ) : CausalCoderSystem k ℝ ℝ where
  encoder i hist _j := hist.1 (Fin.last i)
  decoder i I recv :=
    (∑ d ∈ (I (Fin.last i)).attach, recv.1 (Fin.last i) d) /
      ((I (Fin.last i)).card : ℝ)

/-- Defining unfolding equation for `linearAveragingCoder`. -/
theorem linearAveragingCoder_def (k : ℕ) :
    linearAveragingCoder k =
      { encoder := fun i hist _j ↦ hist.1 (Fin.last i)
        decoder := fun i I recv ↦
          (∑ d ∈ (I (Fin.last i)).attach, recv.1 (Fin.last i) d) /
            ((I (Fin.last i)).card : ℝ) } :=
  rfl

/-- Every channel description produced by `linearAveragingCoder` at time $i$ equals $y(i)$. -/
@[simp]
theorem linearAveragingCoder_encodeSeq (k : ℕ) (y : ℕ → ℝ) (s : ℕ → ℝ) (i : ℕ)
    (j : Fin k) :
    (linearAveragingCoder k).encodeSeq y s i j = y i := by
  rw [CausalCoderSystem.encodeSeq_def, linearAveragingCoder_def]
  rfl

/-- Closed-loop decoded value of `linearAveragingCoder` at time $i$. -/
theorem linearAveragingCoder_decodeSeq_eq (k : ℕ) (y : ℕ → ℝ) (s : ℕ → ℝ)
    (I : ℕ → ErasurePattern k) (i : ℕ) :
    (linearAveragingCoder k).decodeSeq y s I i =
      ((I i).card : ℝ) * y i / ((I i).card : ℝ) := by
  rw [CausalCoderSystem.decodeSeq_def]
  change (∑ d ∈ (I (Fin.last i).1).attach,
      (linearAveragingCoder k).encodeSeq y s (Fin.last i).1 d.1) /
    ((I (Fin.last i).1).card : ℝ) = _
  have hsum :
      (∑ d ∈ (I (Fin.last i).1).attach,
          (linearAveragingCoder k).encodeSeq y s (Fin.last i).1 d.1) =
        ((I i).card : ℝ) * y i := by
    have hconst :
        ∀ d ∈ (I (Fin.last i).1).attach,
          (linearAveragingCoder k).encodeSeq y s (Fin.last i).1 d.1 = y i := by
      intro d _
      exact linearAveragingCoder_encodeSeq k y s i d.1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
    rfl
  rw [hsum]
  rfl

/-- Whenever at least one description is received at time $i$, `linearAveragingCoder` recovers
the plant output $y(i)$ exactly. -/
theorem linearAveragingCoder_decodeSeq_of_nonempty (k : ℕ) (y : ℕ → ℝ) (s : ℕ → ℝ)
    (I : ℕ → ErasurePattern k) (i : ℕ) (hI : (I i).Nonempty) :
    (linearAveragingCoder k).decodeSeq y s I i = y i := by
  rw [linearAveragingCoder_decodeSeq_eq]
  have hcard : ((I i).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hI)
  exact mul_div_cancel_left₀ (y i) hcard

/-- Under full channel reception (`Finset.univ`) with $k \ge 1$, `linearAveragingCoder` recovers
$y(i)$ at every time $i$. -/
theorem linearAveragingCoder_decodeSeq_univ {k : ℕ} (hk : 1 ≤ k) (y : ℕ → ℝ) (s : ℕ → ℝ)
    (i : ℕ) :
    (linearAveragingCoder k).decodeSeq y s (fun _ ↦ Finset.univ) i = y i := by
  refine linearAveragingCoder_decodeSeq_of_nonempty k y s _ i ?_
  have : Nonempty (Fin k) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk⟩⟩
  exact Finset.univ_nonempty

/-- For $k \ge 1$, the encoder of `linearAveragingCoder` is injective in the current plant
sample $y(i)$. -/
theorem linearAveragingCoder_encodeSeq_injective_at {k : ℕ} (hk : 1 ≤ k)
    {y₁ y₂ : ℕ → ℝ} {s₁ s₂ : ℕ → ℝ} {i : ℕ}
    (h : (linearAveragingCoder k).encodeSeq y₁ s₁ i =
      (linearAveragingCoder k).encodeSeq y₂ s₂ i) :
    y₁ i = y₂ i := by
  let j : Fin k := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk⟩
  have hj := congr_fun h j
  rw [linearAveragingCoder_encodeSeq, linearAveragingCoder_encodeSeq] at hj
  exact hj

/-- Nontriviality of `linearAveragingCoder` for $k \ge 1$: both the closed-loop encoder output
and the closed-loop decoder output separate distinct plant trajectories. -/
theorem linearAveragingCoder_nontrivial {k : ℕ} (hk : 1 ≤ k) :
    ∃ (y₁ y₂ : ℕ → ℝ) (s : ℕ → ℝ) (I : ℕ → ErasurePattern k) (i : ℕ),
      (linearAveragingCoder k).encodeSeq y₁ s i ≠
        (linearAveragingCoder k).encodeSeq y₂ s i ∧
      (linearAveragingCoder k).decodeSeq y₁ s I i ≠
        (linearAveragingCoder k).decodeSeq y₂ s I i := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ Finset.univ, 0, ?_, ?_⟩
  · intro h
    have h01 := linearAveragingCoder_encodeSeq_injective_at hk h
    norm_num at h01
  · rw [linearAveragingCoder_decodeSeq_univ hk, linearAveragingCoder_decodeSeq_univ hk]
    norm_num

/-! ### $(k, k')$ Stabilizing Codes -/

/-- A $(k, k')$ SNR-stabilizing code predicate: $1 \le k' \le k$, and combining any subset
$\mathcal{I} \subseteq \{0, \dots, k - 1\}$ of at least $k'$ descriptions yields an $\mathrm{SNR}$
strictly exceeding the critical stability threshold $\mathrm{snrMin}$. -/
def IsSnrStabilizingCode (k k' : ℕ) (snrMin : ℝ)
    (snrOf : Finset (Fin k) → ℝ) : Prop :=
  1 ≤ k' ∧ k' ≤ k ∧ ∀ I : Finset (Fin k), k' ≤ I.card → snrMin < snrOf I

/-- Unfolding characterization of `IsSnrStabilizingCode`. -/
theorem isSnrStabilizingCode_iff (k k' : ℕ) (snrMin : ℝ) (snrOf : Finset (Fin k) → ℝ) :
    IsSnrStabilizingCode k k' snrMin snrOf ↔
      1 ≤ k' ∧ k' ≤ k ∧ ∀ I : Finset (Fin k), k' ≤ I.card → snrMin < snrOf I :=
  Iff.rfl

/-- Lower threshold bound $1 \le k'$ extracted from `IsSnrStabilizingCode`. -/
theorem IsSnrStabilizingCode.one_le {k k' : ℕ} {snrMin : ℝ}
    {snrOf : Finset (Fin k) → ℝ} (h : IsSnrStabilizingCode k k' snrMin snrOf) :
    1 ≤ k' :=
  h.1

/-- Upper threshold bound $k' \le k$ extracted from `IsSnrStabilizingCode`. -/
theorem IsSnrStabilizingCode.le {k k' : ℕ} {snrMin : ℝ}
    {snrOf : Finset (Fin k) → ℝ} (h : IsSnrStabilizingCode k k' snrMin snrOf) :
    k' ≤ k :=
  h.2.1

/-- Strict SNR stability guarantee for any received subset of cardinality at least $k'$. -/
theorem IsSnrStabilizingCode.lt_snrOf {k k' : ℕ} {snrMin : ℝ}
    {snrOf : Finset (Fin k) → ℝ} (h : IsSnrStabilizingCode k k' snrMin snrOf)
    {I : Finset (Fin k)} (hI : k' ≤ I.card) :
    snrMin < snrOf I :=
  h.2.2 I hI

/-- Monotonicity of $(k, k')$ stabilizing codes in the reception threshold: if $k' \le k'' \le k$,
then every $(k, k')$ stabilizing code is also $(k, k'')$ stabilizing. -/
theorem IsSnrStabilizingCode.mono_subset {k k' k'' : ℕ} {snrMin : ℝ}
    {snrOf : Finset (Fin k) → ℝ} (h : IsSnrStabilizingCode k k' snrMin snrOf)
    (hk' : k' ≤ k'') (hk'' : k'' ≤ k) :
    IsSnrStabilizingCode k k'' snrMin snrOf := by
  rcases h with ⟨h1, _, hsnr⟩
  exact ⟨le_trans h1 hk', hk'', fun I hI ↦ hsnr I (le_trans hk' hI)⟩

/-- Boundary (non-strict) $(k, k')$ SNR-stabilizing code predicate requiring
$\mathrm{snrMin} \le \mathrm{snrOf}(\mathcal{I})$ whenever $|\mathcal{I}| \ge k'$. -/
def IsSnrStabilizingCodeWeak (k k' : ℕ) (snrMin : ℝ)
    (snrOf : Finset (Fin k) → ℝ) : Prop :=
  1 ≤ k' ∧ k' ≤ k ∧ ∀ I : Finset (Fin k), k' ≤ I.card → snrMin ≤ snrOf I

/-- Unfolding characterization of `IsSnrStabilizingCodeWeak`. -/
theorem isSnrStabilizingCodeWeak_iff (k k' : ℕ) (snrMin : ℝ)
    (snrOf : Finset (Fin k) → ℝ) :
    IsSnrStabilizingCodeWeak k k' snrMin snrOf ↔
      1 ≤ k' ∧ k' ≤ k ∧ ∀ I : Finset (Fin k), k' ≤ I.card → snrMin ≤ snrOf I :=
  Iff.rfl

/-- Every strict $(k, k')$ stabilizing code satisfies the boundary weak stability predicate. -/
theorem IsSnrStabilizingCode.toWeak {k k' : ℕ} {snrMin : ℝ}
    {snrOf : Finset (Fin k) → ℝ} (h : IsSnrStabilizingCode k k' snrMin snrOf) :
    IsSnrStabilizingCodeWeak k k' snrMin snrOf := by
  rcases h with ⟨h1, hk, hsnr⟩
  exact ⟨h1, hk, fun I hI ↦ (hsnr I hI).le⟩

/-- Monotonicity of weak $(k, k')$ stabilizing codes in the reception threshold $k'$. -/
theorem IsSnrStabilizingCodeWeak.mono_subset {k k' k'' : ℕ} {snrMin : ℝ}
    {snrOf : Finset (Fin k) → ℝ} (h : IsSnrStabilizingCodeWeak k k' snrMin snrOf)
    (hk' : k' ≤ k'') (hk'' : k'' ≤ k) :
    IsSnrStabilizingCodeWeak k k'' snrMin snrOf := by
  rcases h with ⟨h1, _, hsnr⟩
  exact ⟨le_trans h1 hk', hk'', fun I hI ↦ hsnr I (le_trans hk' hI)⟩

/-- Intended-domain benchmark instantiation: with $k = 4$, critical limit $\|S - 1\|^2 = 3$, and
combined SNR $\frac{|\mathcal{I}|}{4} \cdot 7.2$, the code is $(4, 2)$ SNR-stabilizing. -/
theorem example1_isSnrStabilizingCode :
    IsSnrStabilizingCode 4 2 3 (fun I ↦ (I.card : ℝ) * (7.2 / 4)) := by
  refine ⟨by norm_num, by norm_num, fun I hI ↦ ?_⟩
  have hcard : (2 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hI
  linarith

/-- Sharpness of the reception threshold in the $k = 4$, $\gamma = 7.2$, $\|S - 1\|^2 = 3$
benchmark: receiving a single description yields $\mathrm{SNR} = 1.8 \le 3$, so the code is not
$(4, 1)$ SNR-stabilizing. -/
theorem not_example1_isSnrStabilizingCode_one :
    ¬ IsSnrStabilizingCode 4 1 3 (fun I ↦ (I.card : ℝ) * (7.2 / 4)) := by
  intro h
  have hlt := h.lt_snrOf (I := {0}) (by simp)
  simp only [Finset.card_singleton, Nat.cast_one, one_mul] at hlt
  linarith

/-! ### Code Efficiency $\eta$ -/

/-- Code efficiency $\eta = \frac{\log_2(1 + \tilde{\gamma})}{k \log_2(1 + \hat{\gamma})}$ of a
$k$-description stabilizing code with single-description SNR $\hat{\gamma}$ and $k$-description
combined SNR $\tilde{\gamma}$. -/
noncomputable def codeEfficiency (k : ℕ) (γSingle γAll : ℝ) : ℝ :=
  Real.logb 2 (1 + γAll) / ((k : ℝ) * Real.logb 2 (1 + γSingle))

/-- Defining unfolding equation for `codeEfficiency`. -/
theorem codeEfficiency_def (k : ℕ) (γSingle γAll : ℝ) :
    codeEfficiency k γSingle γAll =
      Real.logb 2 (1 + γAll) / ((k : ℝ) * Real.logb 2 (1 + γSingle)) :=
  rfl

private lemma codeEfficiency_denom_pos {k : ℕ} {γSingle : ℝ}
    (hk : 1 ≤ k) (hSingle : 0 < γSingle) :
    0 < (k : ℝ) * Real.logb 2 (1 + γSingle) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  exact mul_pos hk_pos (Real.logb_pos one_lt_two (by linarith))

/-- Nonnegativity of code efficiency $\eta \ge 0$ for $k \ge 1$, $\hat{\gamma} > 0$, and
$\tilde{\gamma} \ge 0$. -/
theorem codeEfficiency_nonneg {k : ℕ} {γSingle γAll : ℝ}
    (hk : 1 ≤ k) (hSingle : 0 < γSingle) (hAll : 0 ≤ γAll) :
    0 ≤ codeEfficiency k γSingle γAll := by
  rw [codeEfficiency_def]
  exact div_nonneg (Real.logb_nonneg one_lt_two (by linarith))
    (codeEfficiency_denom_pos hk hSingle).le

/-- Exact characterization of $\eta \le 1$ for $k \ge 1$, $\hat{\gamma} > 0$, and
$\tilde{\gamma} \ge 0$: $\eta \le 1$ holds if and only if $1 + \tilde{\gamma} \le
(1 + \hat{\gamma})^k$. -/
theorem codeEfficiency_le_one_iff {k : ℕ} {γSingle γAll : ℝ}
    (hk : 1 ≤ k) (hSingle : 0 < γSingle) (hAll : 0 ≤ γAll) :
    codeEfficiency k γSingle γAll ≤ 1 ↔ 1 + γAll ≤ (1 + γSingle) ^ k := by
  rw [codeEfficiency_def, div_le_one (codeEfficiency_denom_pos hk hSingle), ← Real.logb_pow,
    Real.logb_le_logb one_lt_two (by linarith) (pow_pos (by linarith) k)]

/-- Upper bound $\eta \le 1$ whenever $k \ge 1$, $\hat{\gamma} > 0$, $\tilde{\gamma} \ge 0$, and
$1 + \tilde{\gamma} \le (1 + \hat{\gamma})^k$. -/
theorem codeEfficiency_le_one_of_le_pow {k : ℕ} {γSingle γAll : ℝ}
    (hk : 1 ≤ k) (hSingle : 0 < γSingle) (hAll : 0 ≤ γAll)
    (hPow : 1 + γAll ≤ (1 + γSingle) ^ k) :
    codeEfficiency k γSingle γAll ≤ 1 :=
  (codeEfficiency_le_one_iff hk hSingle hAll).mpr hPow

/-- Bounds $0 \le \eta \le 1$ for independent encodings ($\tilde{\gamma} = k\hat{\gamma}$) when
$k \ge 1$ and $\hat{\gamma} > 0$, proved via Bernoulli's inequality
$1 + k\hat{\gamma} \le (1 + \hat{\gamma})^k$. -/
theorem codeEfficiency_indep_le_one {k : ℕ} {γSingle : ℝ}
    (hk : 1 ≤ k) (hSingle : 0 < γSingle) :
    0 ≤ codeEfficiency k γSingle (k * γSingle) ∧
      codeEfficiency k γSingle (k * γSingle) ≤ 1 := by
  have hAll : 0 ≤ (k : ℝ) * γSingle := mul_nonneg (Nat.cast_nonneg k) hSingle.le
  refine ⟨codeEfficiency_nonneg hk hSingle hAll, ?_⟩
  exact codeEfficiency_le_one_of_le_pow hk hSingle hAll (one_add_mul_le_pow (by linarith) k)

/-- Efficiency of a $k$-fold repetition code ($\hat{\gamma} = \tilde{\gamma} = \gamma > 0$)
equals $1 / k$. -/
theorem codeEfficiency_repetition {k : ℕ} {γ : ℝ} (hk : 1 ≤ k) (hγ : 0 < γ) :
    codeEfficiency k γ γ = 1 / (k : ℝ) := by
  rw [codeEfficiency_def]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_ne : Real.logb 2 (1 + γ) ≠ 0 :=
    (Real.logb_pos one_lt_two (by linarith)).ne'
  rw [div_eq_div_iff (mul_ne_zero hk_ne hlog_ne) hk_ne]
  ring

/-- Exact characterization of super-unitary efficiency $\eta > 1$ for $k \ge 1$, $\hat{\gamma} > 0$,
and $\tilde{\gamma} \ge 0$: $\eta > 1$ holds if and only if
$(1 + \hat{\gamma})^k < 1 + \tilde{\gamma}$. -/
theorem one_lt_codeEfficiency_iff {k : ℕ} {γSingle γAll : ℝ}
    (hk : 1 ≤ k) (hSingle : 0 < γSingle) (hAll : 0 ≤ γAll) :
    1 < codeEfficiency k γSingle γAll ↔ (1 + γSingle) ^ k < 1 + γAll := by
  rw [codeEfficiency_def, one_lt_div (codeEfficiency_denom_pos hk hSingle), ← Real.logb_pow,
    Real.logb_lt_logb_iff one_lt_two (pow_pos (by linarith) k) (by linarith)]

/-- Negatively correlated two-description counterexample to the unconditional $\eta \le 1$ bound:
for $k = 2$, unit signal and noise variances $\sigma_v^2 = \sigma^2 = 1$, and pairwise noise
correlation $\rho = -0.9 \in (-1, 0]$, the single-description SNR is $\hat{\gamma} = 1$ and the
two-description combined SNR is $\tilde{\gamma} = 2 / (1 + \rho) = 20$, giving
$\eta = \log_2(21) / 2 > 1$. -/
theorem errata_efficiency_gt_one_of_neg_corr :
    1 < codeEfficiency 2 1 20 := by
  rw [one_lt_codeEfficiency_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Parametric family of negatively correlated two-description counterexamples to $\eta \le 1$:
for $k = 2$, $\sigma_v^2 = \sigma^2 = 1$, and any pairwise noise correlation $\rho \in (-1, -1/3)$,
we have $\hat{\gamma} = 1$ and $\tilde{\gamma} = 2 / (1 + \rho) > 3$, yielding $\eta > 1$. -/
theorem errata_neg_corr_two_desc_efficiency_gt_one {ρ : ℝ}
    (hρ_gt : -1 < ρ) (hρ_lt : ρ < -1 / 3) :
    1 < codeEfficiency 2 1 (2 / (1 + ρ)) := by
  have h1ρ : 0 < 1 + ρ := by linarith
  have hγAll : 0 ≤ 2 / (1 + ρ) := div_nonneg (by norm_num) h1ρ.le
  rw [one_lt_codeEfficiency_iff (by norm_num) (by norm_num) hγAll]
  have hgt : 3 < 2 / (1 + ρ) := (lt_div_iff₀ h1ρ).mpr (by linarith)
  linarith

end Papers.arxiv_2201_05488
