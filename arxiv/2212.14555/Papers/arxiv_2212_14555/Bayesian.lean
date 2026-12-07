module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Max Sklar, "Relative Probability on Finite Outcome Spaces: A Systematic Examination of its
Axiomatization, Properties, and Applications", arXiv:2212.14555 (v3),
https://arxiv.org/abs/2212.14555. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2212_14555.Structure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Bayesian Inference, Digital Representation, and Thin Categories (`arXiv:2212.14555v3`)

Formalization of Section 8 ("Bayesian Inference on Relative Distributions", including
`\subsection{Degeneration of Mutually Possible Beliefs}`,
`\subsection{Example: A Noisy Channel}`, and `\subsection{Digital Representation}`) and
Section 10.2 (`\subsection{Relationship to Category Theory}`) of Max Sklar, *Relative Probability
on Finite Outcome Spaces: A Systematic Examination of its Axiomatization, Properties, and
Applications* (`main.tex`, `arXiv:2212.14555v3`, lines 1145–1269
and 1356–1395).

## Main declarations

- `RelProbFun.mul`, `RelProbFun.instMul`, `RelProbFun.instOne`, `RelProbFun.instCommMonoid`,
  `RelProbFun.mul_apply`: pointwise multiplication of relative probability functions as a
  commutative monoid with identity `RelProbFun.uniform Ω` (`main.tex:1175-1195`).
- `bayesPosterior_eq_zero_or_wildcard_of_zero`, `bayesPosterior_eq_wildcard_of_wildcard`,
  `mutuallyPossible_mul_iff`, `totallyMutuallyPossible_mul_iff`: degeneration and absorption of
  impossible and incomparable pairs under Bayesian updating (`main.tex:1196-1217`).
- `noisyChannelSingle`, `noisyChannelLikelihood`, `noisyChannelLikelihood_eq_zpow`,
  `noisyChannelPosterior_uniform`: noisy communication channel likelihood ratio and uniform-prior
  posterior (`main.tex:1218-1246`).
- `IsClassComparison`, `digitalToRPF`, `digitalToRPF_uniform`, `exists_digitalRepresentation`:
  logarithmic/class-comparison digital representation of arbitrary RPFs via possibility classes
  (`main.tex:1247-1269`).
- `comp_eq_mul_of_totallyMutuallyPossible`, `path_comp_eq_fin_of_totallyMutuallyPossible`,
  `triangleCategoryRPF`: strict multiplicativity and thin-category composition for totally mutually
  possible RPFs (`main.tex:1356-1395`).

## Source correspondence

- `main.tex` (`arXiv:2212.14555v3`):
  - Section 8 (`main.tex:1145–1195`): `RelProbFun.mul`, `RelProbFun.instCommMonoid`.
  - Section 8.1 (`main.tex:1196–1217`): `bayesPosterior_eq_zero_or_wildcard_of_zero`,
    `bayesPosterior_eq_wildcard_of_wildcard`.
  - Section 8.2 (`main.tex:1218–1246`): `noisyChannelSingle`, `noisyChannelLikelihood`,
    `noisyChannelLikelihood_eq_zpow`, `noisyChannelPosterior_uniform`.
  - Section 8.3 (`main.tex:1247–1269`): `IsClassComparison`, `digitalToRPF`,
    `exists_digitalRepresentation`, `digitalToRPF_uniform`.
  - Section 10.2 (`main.tex:1356–1395`): `comp_eq_mul_of_totallyMutuallyPossible`,
    `triangleCategoryRPF`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_14555

open scoped ENNReal NNReal BigOperators

/-! ### Pointwise Product and Bayesian Update (`main.tex:1175–1195`) -/

namespace RelProbFun

section PointwiseProduct

variable {Ω : Type*}

/-- Pointwise product of two relative probability functions on `Ω`, modeling Bayesian updating
$P(h_1, h_2 \mid D) = P_D(h_1, h_2) \cdot P(h_1, h_2)$. -/
noncomputable def mul (P₁ P₂ : RelProbFun Ω) : RelProbFun Ω where
  toFun h₁ h₂ := P₁ h₁ h₂ * P₂ h₁ h₂
  id_axiom h := by rw [P₁.id_axiom, P₂.id_axiom, mul_one]
  inv_axiom h₁ h₂ := by rw [P₁.inv_axiom h₁ h₂, P₂.inv_axiom h₁ h₂, WildcardMagnitude.mul_inv]
  comp_axiom h₁ h₂ h₃ := by
    have hc := WildcardMagnitude.matchedBy.mul (P₁.comp_axiom h₁ h₂ h₃) (P₂.comp_axiom h₁ h₂ h₃)
    simpa only [mul_mul_mul_comm] using hc

/-- `Mul` instance on `RelProbFun Ω` given by pointwise multiplication. -/
noncomputable instance instMul : Mul (RelProbFun Ω) := ⟨RelProbFun.mul⟩

/-- `One` instance on `RelProbFun Ω`, given by `RelProbFun.uniform Ω`. -/
noncomputable instance instOne : One (RelProbFun Ω) := ⟨RelProbFun.uniform Ω⟩

/-- Definitional unfolding of `RelProbFun.mul`. -/
theorem mul_def (P₁ P₂ : RelProbFun Ω) : P₁.mul P₂ = P₁ * P₂ := rfl

/-- Pointwise evaluation formula for multiplication of relative probability functions. -/
@[simp, grind =]
theorem mul_apply (P₁ P₂ : RelProbFun Ω) (h₁ h₂ : Ω) :
    (P₁ * P₂) h₁ h₂ = P₁ h₁ h₂ * P₂ h₁ h₂ := rfl

/-- Definitional unfolding of `1 : RelProbFun Ω`. -/
theorem one_def : (1 : RelProbFun Ω) = RelProbFun.uniform Ω := rfl

/-- Pointwise evaluation formula for `1 : RelProbFun Ω`. -/
@[simp, grind =]
theorem one_apply (h₁ h₂ : Ω) : (1 : RelProbFun Ω) h₁ h₂ = 1 := rfl

/-- `CommMonoid` structure on `RelProbFun Ω` under pointwise multiplication with identity
`RelProbFun.uniform Ω`. -/
noncomputable instance instCommMonoid : CommMonoid (RelProbFun Ω) where
  mul := (· * ·)
  mul_assoc P₁ P₂ P₃ := by ext h₁ h₂; simp [mul_assoc]
  one := 1
  one_mul P := by ext h₁ h₂; simp
  mul_one P := by ext h₁ h₂; simp
  mul_comm P₁ P₂ := by ext h₁ h₂; simp [mul_comm]

/-- Pointwise evaluation formula for natural number powers of relative probability functions. -/
@[simp, grind =]
theorem pow_apply (P : RelProbFun Ω) (n : ℕ) (h₁ h₂ : Ω) : (P ^ n) h₁ h₂ = P h₁ h₂ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_apply, ih, pow_succ]

/-- Pointwise evaluation formula for finite products of relative probability functions. -/
@[simp, grind =]
theorem finset_prod_apply {ι : Type*} (s : Finset ι) (f : ι → RelProbFun Ω) (h₁ h₂ : Ω) :
    (∏ i ∈ s, f i) h₁ h₂ = ∏ i ∈ s, f i h₁ h₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, mul_apply, ih, Finset.prod_insert ha]

end PointwiseProduct

end RelProbFun

/-! ### Degeneration of Mutually Possible Beliefs (`main.tex:1196–1217`) -/

section Degeneration

variable {Ω : Type*}

/-- If an outcome `h₁` is impossible relative to `h₂` in the prior (`prior h₁ h₂ = 0`), then in
the posterior `lik * prior` it remains impossible (`0`) or becomes incomparable (`.wildcard`). -/
theorem bayesPosterior_eq_zero_or_wildcard_of_zero {prior lik : RelProbFun Ω} {h₁ h₂ : Ω}
    (h : prior h₁ h₂ = 0) :
    (lik * prior) h₁ h₂ = 0 ∨ (lik * prior) h₁ h₂ = .wildcard := by
  rw [RelProbFun.mul_apply, h]
  cases hlik : lik h₁ h₂ with
  | wildcard => exact Or.inr rfl
  | val x =>
    rcases eq_or_ne x ⊤ with rfl | hxt
    · exact Or.inr WildcardMagnitude.top_mul_zero
    · rw [← WildcardMagnitude.val_zero,
        WildcardMagnitude.val_mul_val_of_ne_top hxt ENNReal.zero_ne_top, mul_zero,
        WildcardMagnitude.val_zero]
      exact Or.inl rfl

/-- When `prior h₁ h₂ = 0`, the posterior `(lik * prior) h₁ h₂` is `.wildcard` iff
`lik h₁ h₂ = ⊤` or `lik h₁ h₂ = .wildcard`. -/
theorem bayesPosterior_eq_wildcard_of_zero_iff {prior lik : RelProbFun Ω} {h₁ h₂ : Ω}
    (h : prior h₁ h₂ = 0) :
    (lik * prior) h₁ h₂ = .wildcard ↔ lik h₁ h₂ = ⊤ ∨ lik h₁ h₂ = .wildcard := by
  rw [RelProbFun.mul_apply, h, WildcardMagnitude.mul_eq_wildcard_iff]
  constructor
  · rintro (hl | h0 | ⟨_, ht⟩ | ⟨hl, _⟩)
    · exact Or.inr hl
    · exact absurd h0 WildcardMagnitude.zero_ne_wildcard
    · exact absurd ht WildcardMagnitude.zero_ne_top
    · exact Or.inl hl
  · rintro (hl | hl)
    · exact Or.inr (Or.inr (Or.inr ⟨hl, rfl⟩))
    · exact Or.inl hl

/-- If two outcomes are incomparable in the prior (`prior h₁ h₂ = .wildcard`), they remain
incomparable in the posterior (`(lik * prior) h₁ h₂ = .wildcard`). -/
theorem bayesPosterior_eq_wildcard_of_wildcard {prior lik : RelProbFun Ω} {h₁ h₂ : Ω}
    (h : prior h₁ h₂ = .wildcard) : (lik * prior) h₁ h₂ = .wildcard := by
  rw [RelProbFun.mul_apply, h, WildcardMagnitude.mul_wildcard]

/-- Contradictory impossibility assertions (`P₁ h₁ h₂ = 0` and `P₂ h₂ h₁ = 0`) produce
incomparability (`.wildcard`) in the product `P₂ * P₁`. -/
theorem bayesPosterior_eq_wildcard_of_zero_and_symm_zero {P₁ P₂ : RelProbFun Ω} {h₁ h₂ : Ω}
    (h1 : P₁ h₁ h₂ = 0) (h2 : P₂ h₂ h₁ = 0) : (P₂ * P₁) h₁ h₂ = .wildcard := by
  rw [RelProbFun.mul_apply, h1, (P₂.eq_top_iff_symm_eq_zero h₁ h₂).mpr h2,
    WildcardMagnitude.top_mul_zero]

/-- If `prior h₁ h₂ = ⊤`, then the posterior `(lik * prior) h₁ h₂` is `⊤` or `.wildcard`. -/
theorem bayesPosterior_eq_top_or_wildcard_of_top {prior lik : RelProbFun Ω} {h₁ h₂ : Ω}
    (h : prior h₁ h₂ = ⊤) :
    (lik * prior) h₁ h₂ = ⊤ ∨ (lik * prior) h₁ h₂ = .wildcard := by
  have hz : prior h₂ h₁ = 0 := (prior.eq_top_iff_symm_eq_zero h₁ h₂).mp h
  rcases bayesPosterior_eq_zero_or_wildcard_of_zero (lik := lik) hz with h0 | hwc
  · exact Or.inl (((lik * prior).eq_top_iff_symm_eq_zero h₁ h₂).mpr h0)
  · exact Or.inr (((lik * prior).eq_wildcard_symm_iff h₁ h₂).mpr hwc)

/-- Two outcomes are mutually possible in `P₁ * P₂` iff they are mutually possible in both `P₁`
and `P₂`. -/
theorem mutuallyPossible_mul_iff (P₁ P₂ : RelProbFun Ω) (h₁ h₂ : Ω) :
    (P₁ * P₂).MutuallyPossible h₁ h₂ ↔
      P₁.MutuallyPossible h₁ h₂ ∧ P₂.MutuallyPossible h₁ h₂ := by
  simp only [RelProbFun.mutuallyPossible_iff, RelProbFun.mul_apply, WildcardMagnitude.mul_pos_iff,
    WildcardMagnitude.mul_lt_top_iff]
  tauto

/-- A product `P₁ * P₂` is totally mutually possible iff both `P₁` and `P₂` are totally mutually
possible. -/
theorem totallyMutuallyPossible_mul_iff (P₁ P₂ : RelProbFun Ω) :
    (P₁ * P₂).TotallyMutuallyPossible ↔
      P₁.TotallyMutuallyPossible ∧ P₂.TotallyMutuallyPossible := by
  simp only [RelProbFun.totallyMutuallyPossible_def, mutuallyPossible_mul_iff, forall_and]

end Degeneration

/-! ### Example: A Noisy Channel (`main.tex:1218–1246`) -/

section NoisyChannel

private theorem noisyChannelTerm_pos {K : ℕ} {p : ℝ≥0∞} (hp : p < 1) (k h : Fin K) :
    0 < p * (K : ℝ≥0∞) * (if h = k then 1 else 0) + (1 - p) :=
  lt_of_lt_of_le (tsub_pos_of_lt hp) le_add_self

private theorem noisyChannelTerm_lt_top {K : ℕ} {p : ℝ≥0∞} (hp : p < 1) (k h : Fin K) :
    p * (K : ℝ≥0∞) * (if h = k then 1 else 0) + (1 - p) < ⊤ := by
  have hpt : p < ⊤ := lt_trans hp ENNReal.one_lt_top
  have hKt : (K : ℝ≥0∞) < ⊤ := ENNReal.natCast_lt_top K
  have h1p : (1 - p : ℝ≥0∞) < ⊤ := lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top hpt hKt) ?_, h1p⟩
  split_ifs <;> simp

/-- Single-observation likelihood RPF on `Fin K` when receiving message `k` over a noisy channel
with fidelity `p < 1` (`main.tex:1229`). -/
noncomputable def noisyChannelSingle (K : ℕ) (p : ℝ≥0∞) (hp : p < 1) (k : Fin K) :
    RelProbFun (Fin K) where
  toFun h₁ h₂ :=
    WildcardMagnitude.val (p * (K : ℝ≥0∞) * (if h₁ = k then 1 else 0) + (1 - p)) /
      WildcardMagnitude.val (p * (K : ℝ≥0∞) * (if h₂ = k then 1 else 0) + (1 - p))
  id_axiom h := by
    rw [WildcardMagnitude.div_eq_mul_inv]
    exact WildcardMagnitude.mul_inv_cancel_of_pos_of_lt_top
      (WildcardMagnitude.zero_lt_val.mpr (noisyChannelTerm_pos hp k h))
      (WildcardMagnitude.val_lt_top.mpr (noisyChannelTerm_lt_top hp k h))
  inv_axiom h₁ h₂ := (inv_div _ _).symm
  comp_axiom h₁ h₂ h₃ := by
    rw [WildcardMagnitude.div_mul_div_of_pos_of_lt_top _ _
      (WildcardMagnitude.zero_lt_val.mpr (noisyChannelTerm_pos hp k h₂))
      (WildcardMagnitude.val_lt_top.mpr (noisyChannelTerm_lt_top hp k h₂))]

/-- Evaluation formula for `noisyChannelSingle`. -/
@[simp]
theorem noisyChannelSingle_apply (K : ℕ) (p : ℝ≥0∞) (hp : p < 1) (k h₁ h₂ : Fin K) :
    noisyChannelSingle K p hp k h₁ h₂ =
      WildcardMagnitude.val (p * (K : ℝ≥0∞) * (if h₁ = k then 1 else 0) + (1 - p)) /
        WildcardMagnitude.val (p * (K : ℝ≥0∞) * (if h₂ = k then 1 else 0) + (1 - p)) := rfl

/-- For `K > 0`, `noisyChannelSingle` agrees with the ratio of unscaled conditional probabilities
$p[h_i = k] + (1 - p) / K$ (`main.tex:1226-1229`). -/
theorem noisyChannelSingle_eq_condProb_ratio {K : ℕ} (hK : 0 < K) (p : ℝ≥0∞) (hp : p < 1)
    (k h₁ h₂ : Fin K) :
    noisyChannelSingle K p hp k h₁ h₂ =
      WildcardMagnitude.val (p * (if h₁ = k then 1 else 0) + (1 - p) / (K : ℝ≥0∞)) /
        WildcardMagnitude.val (p * (if h₂ = k then 1 else 0) + (1 - p) / (K : ℝ≥0∞)) := by
  have hK0 : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hKt : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  have hK_pos : (0 : WildcardMagnitude) < WildcardMagnitude.val (K : ℝ≥0∞) :=
    WildcardMagnitude.zero_lt_val.mpr hK0.bot_lt
  have hK_lt : WildcardMagnitude.val (K : ℝ≥0∞) < ⊤ :=
    WildcardMagnitude.val_lt_top.mpr hKt.lt_top
  have hscale : ∀ h : Fin K,
      WildcardMagnitude.val (p * (if h = k then 1 else 0) + (1 - p) / (K : ℝ≥0∞)) *
          WildcardMagnitude.val (K : ℝ≥0∞) =
        WildcardMagnitude.val (p * (K : ℝ≥0∞) * (if h = k then 1 else 0) + (1 - p)) := by
    intro h
    have hfin : p * (if h = k then 1 else 0) + (1 - p) / (K : ℝ≥0∞) ≠ ⊤ := by
      have hpt : p ≠ ⊤ := (lt_trans hp ENNReal.one_lt_top).ne
      have h1p : (1 - p : ℝ≥0∞) ≠ ⊤ := (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne
      refine ENNReal.add_ne_top.mpr ⟨?_, ENNReal.div_ne_top h1p hK0⟩
      split_ifs <;> simp [hpt]
    rw [WildcardMagnitude.val_mul_val_of_ne_top hfin hKt, add_mul,
      ENNReal.div_mul_cancel hK0 hKt]
    congr 1
    split_ifs <;> simp [mul_comm]
  rw [← WildcardMagnitude.mul_div_mul_cancel_of_pos_of_lt_top _ _ hK_pos hK_lt,
    hscale h₁, hscale h₂, noisyChannelSingle_apply]

/-- Every single-message noisy channel likelihood is totally mutually possible. -/
theorem totallyMutuallyPossible_noisyChannelSingle (K : ℕ) (p : ℝ≥0∞) (hp : p < 1) (k : Fin K) :
    (noisyChannelSingle K p hp k).TotallyMutuallyPossible := by
  intro h₁ h₂
  rw [RelProbFun.mutuallyPossible_iff, noisyChannelSingle_apply]
  exact ⟨WildcardMagnitude.div_pos_of_pos_of_lt_top
      (WildcardMagnitude.zero_lt_val.mpr (noisyChannelTerm_pos hp k h₁))
      (WildcardMagnitude.val_lt_top.mpr (noisyChannelTerm_lt_top hp k h₂)),
    WildcardMagnitude.div_lt_top_of_lt_top_of_pos
      (WildcardMagnitude.val_lt_top.mpr (noisyChannelTerm_lt_top hp k h₁))
      (WildcardMagnitude.zero_lt_val.mpr (noisyChannelTerm_pos hp k h₂))⟩

/-- Multi-observation noisy channel likelihood RPF on `Fin K` for count vector `c : Fin K → ℕ`,
defined as the pointwise product $\prod_{k \in \mathrm{Fin}\,K} P_k^{c_k}$ (`main.tex:1232`). -/
noncomputable def noisyChannelLikelihood (K : ℕ) (p : ℝ≥0∞) (hp : p < 1) (c : Fin K → ℕ) :
    RelProbFun (Fin K) :=
  ∏ k : Fin K, noisyChannelSingle K p hp k ^ c k

/-- Unfolding formula for `noisyChannelLikelihood`. -/
theorem noisyChannelLikelihood_def (K : ℕ) (p : ℝ≥0∞) (hp : p < 1) (c : Fin K → ℕ) :
    noisyChannelLikelihood K p hp c = ∏ k : Fin K, noisyChannelSingle K p hp k ^ c k := rfl

/-- Pointwise evaluation formula for `noisyChannelLikelihood`. -/
@[simp]
theorem noisyChannelLikelihood_apply (K : ℕ) (p : ℝ≥0∞) (hp : p < 1) (c : Fin K → ℕ)
    (h₁ h₂ : Fin K) :
    noisyChannelLikelihood K p hp c h₁ h₂ =
      ∏ k : Fin K, (noisyChannelSingle K p hp k h₁ h₂) ^ c k := by
  rw [noisyChannelLikelihood_def, RelProbFun.finset_prod_apply]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [RelProbFun.pow_apply]

/-- The multi-observation noisy channel likelihood is totally mutually possible. -/
theorem totallyMutuallyPossible_noisyChannelLikelihood (K : ℕ) (p : ℝ≥0∞) (hp : p < 1)
    (c : Fin K → ℕ) : (noisyChannelLikelihood K p hp c).TotallyMutuallyPossible := by
  classical
  have hprod : ∀ s : Finset (Fin K),
      (∏ k ∈ s, noisyChannelSingle K p hp k ^ c k).TotallyMutuallyPossible := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, RelProbFun.one_def]
      exact RelProbFun.totallyMutuallyPossible_uniform (Fin K)
    | @insert k s hks ih =>
      rw [Finset.prod_insert hks, totallyMutuallyPossible_mul_iff]
      refine ⟨?_, ih⟩
      induction c k with
      | zero =>
        rw [pow_zero, RelProbFun.one_def]
        exact RelProbFun.totallyMutuallyPossible_uniform (Fin K)
      | succ n ihn =>
        rw [pow_succ, totallyMutuallyPossible_mul_iff]
        exact ⟨ihn, totallyMutuallyPossible_noisyChannelSingle K p hp k⟩
  exact hprod Finset.univ

private theorem noisyChannelSingle_ratio_self_ne {K : ℕ} (p : ℝ≥0∞) (hp : p < 1)
    {h₁ h₂ : Fin K} (hne : h₁ ≠ h₂) :
    noisyChannelSingle K p hp h₁ h₁ h₂ =
      WildcardMagnitude.val (1 + p * (K : ℝ≥0∞) / (1 - p)) := by
  have h1p0 : (1 - p : ℝ≥0∞) ≠ 0 := (tsub_pos_of_lt hp).ne'
  have h1pt : (1 - p : ℝ≥0∞) ≠ ⊤ := (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne
  have hnum_t : p * (K : ℝ≥0∞) + (1 - p) ≠ ⊤ := by
    simpa using (noisyChannelTerm_lt_top hp h₁ h₁).ne
  rw [noisyChannelSingle_apply]
  simp only [↓reduceIte, mul_one, hne.symm, mul_zero, zero_add]
  rw [WildcardMagnitude.div_val, ite_eq_right_iff.mpr (fun hc ↦ absurd hc (by
      rintro (⟨_, h0⟩ | ⟨ht, _⟩)
      · exact h1p0 h0
      · exact hnum_t ht)),
    ENNReal.add_div, ENNReal.div_self h1p0 h1pt, add_comm]

/-- Reduction of `noisyChannelLikelihood` to the two factors at `h₁` and `h₂` when `h₁ ≠ h₂`
(`main.tex:1237`). -/
theorem noisyChannelLikelihood_eq_two_factors (K : ℕ) (p : ℝ≥0∞) (hp : p < 1) (c : Fin K → ℕ)
    {h₁ h₂ : Fin K} (hne : h₁ ≠ h₂) :
    noisyChannelLikelihood K p hp c h₁ h₂ =
      (noisyChannelSingle K p hp h₁ h₁ h₂) ^ c h₁ *
        (noisyChannelSingle K p hp h₂ h₁ h₂) ^ c h₂ := by
  rw [noisyChannelLikelihood_apply]
  have hother : ∀ k ∈ (Finset.univ : Finset (Fin K)), k ∉ ({h₁, h₂} : Finset (Fin K)) →
      (noisyChannelSingle K p hp k h₁ h₂) ^ c k = 1 := by
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hk1 : h₁ ≠ k := Ne.symm hk.1
    have hk2 : h₂ ≠ k := Ne.symm hk.2
    have hone : noisyChannelSingle K p hp k h₁ h₂ = 1 := by
      rw [noisyChannelSingle_apply]
      simp only [hk1, hk2, ↓reduceIte, mul_zero, zero_add, WildcardMagnitude.div_eq_mul_inv]
      exact WildcardMagnitude.mul_inv_cancel_of_pos_of_lt_top
        (WildcardMagnitude.zero_lt_val.mpr (tsub_pos_of_lt hp))
        (WildcardMagnitude.val_lt_top.mpr (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top))
    rw [hone, one_pow]
  rw [← Finset.prod_subset (Finset.subset_univ ({h₁, h₂} : Finset (Fin K))) hother,
    Finset.prod_pair hne]

/-- Closed-form exponential-difference formula for the noisy channel likelihood (`main.tex:1238`):
$P_c(h_1, h_2) = (1 + p K / (1 - p))^{c_{h_1} - c_{h_2}}$. -/
theorem noisyChannelLikelihood_eq_zpow (K : ℕ) (p : ℝ≥0∞) (hp : p < 1) (c : Fin K → ℕ)
    (h₁ h₂ : Fin K) :
    noisyChannelLikelihood K p hp c h₁ h₂ =
      WildcardMagnitude.val (1 + p * (K : ℝ≥0∞) / (1 - p)) ^ ((c h₁ : ℤ) - (c h₂ : ℤ)) := by
  rcases eq_or_ne h₁ h₂ with rfl | hne
  · rw [(noisyChannelLikelihood K p hp c).id_axiom h₁, sub_self, WildcardMagnitude.zpow_zero]
  · set r : ℝ≥0∞ := 1 + p * (K : ℝ≥0∞) / (1 - p)
    have hpt : p ≠ ⊤ := (lt_trans hp ENNReal.one_lt_top).ne
    have hKt : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
    have h1p0 : (1 - p : ℝ≥0∞) ≠ 0 := (tsub_pos_of_lt hp).ne'
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one le_self_add
    have hrt : r < ⊤ := ENNReal.add_lt_top.mpr
      ⟨ENNReal.one_lt_top, ENNReal.div_lt_top (ENNReal.mul_ne_top hpt hKt) h1p0⟩
    have hf1 : noisyChannelSingle K p hp h₁ h₁ h₂ = WildcardMagnitude.val r :=
      noisyChannelSingle_ratio_self_ne p hp hne
    have hf2 : noisyChannelSingle K p hp h₂ h₁ h₂ = (WildcardMagnitude.val r)⁻¹ := by
      rw [(noisyChannelSingle K p hp h₂).inv_axiom h₁ h₂,
        noisyChannelSingle_ratio_self_ne p hp hne.symm]
    rw [noisyChannelLikelihood_eq_two_factors K p hp c hne, hf1, hf2, inv_pow,
      ← WildcardMagnitude.zpow_natCast, ← WildcardMagnitude.zpow_natCast,
      ← WildcardMagnitude.zpow_neg, WildcardMagnitude.zpow_val hr0 hrt,
      WildcardMagnitude.zpow_val hr0 hrt, WildcardMagnitude.zpow_val hr0 hrt,
      WildcardMagnitude.val_mul_val_of_pos_of_ne_top
        (ENNReal.zpow_pos hr0.ne' hrt.ne _) (ENNReal.zpow_ne_top hr0.ne' hrt.ne _),
      ← ENNReal.zpow_add hr0.ne' hrt.ne, sub_eq_add_neg]

/-- With a uniform prior, the noisy channel posterior equals the closed-form exponential likelihood
ratio (`main.tex:1243`). -/
theorem noisyChannelPosterior_uniform (K : ℕ) (p : ℝ≥0∞) (hp : p < 1) (c : Fin K → ℕ)
    (h₁ h₂ : Fin K) :
    (noisyChannelLikelihood K p hp c * RelProbFun.uniform (Fin K)) h₁ h₂ =
      WildcardMagnitude.val (1 + p * (K : ℝ≥0∞) / (1 - p)) ^ ((c h₁ : ℤ) - (c h₂ : ℤ)) := by
  rw [← RelProbFun.one_def, mul_one, noisyChannelLikelihood_eq_zpow]

end NoisyChannel

/-! ### Digital Representation (`main.tex:1247–1269`) -/

section DigitalRepresentation

/-- A class comparison RPF `Q` on `C` takes values solely in $\{0, 1, \top, \ast\}$. -/
def IsClassComparison {C : Type*} (Q : RelProbFun C) : Prop :=
  ∀ c₁ c₂ : C, Q c₁ c₂ ∈ ({0, 1, ⊤, .wildcard} : Set WildcardMagnitude)

/-- Unfolding formula for `IsClassComparison`. -/
theorem isClassComparison_def {C : Type*} (Q : RelProbFun C) :
    IsClassComparison Q =
      (∀ c₁ c₂ : C, Q c₁ c₂ ∈ ({0, 1, ⊤, .wildcard} : Set WildcardMagnitude)) := rfl

/-- Characterization of `IsClassComparison`. -/
@[simp, grind =]
theorem isClassComparison_iff {C : Type*} (Q : RelProbFun C) :
    IsClassComparison Q ↔
      ∀ c₁ c₂ : C, Q c₁ c₂ ∈ ({0, 1, ⊤, .wildcard} : Set WildcardMagnitude) := Iff.rfl

/-- `RelProbFun.uniform C` is a class comparison RPF. -/
theorem isClassComparison_uniform (C : Type*) :
    IsClassComparison (RelProbFun.uniform C) := by
  intro c₁ c₂
  simp

/-- `RelProbFun.indeterminate C` is a class comparison RPF taking `1` solely on the diagonal. -/
theorem isClassComparison_indeterminate (C : Type*) :
    IsClassComparison (RelProbFun.indeterminate C) := by
  intro c₁ c₂
  by_cases h : c₁ = c₂ <;> simp [h]

private theorem exp_sub_pos (x y : ℝ) : 0 < ENNReal.ofReal (Real.exp (x - y)) :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

private theorem exp_sub_lt_top (x y : ℝ) : ENNReal.ofReal (Real.exp (x - y)) < ⊤ :=
  ENNReal.ofReal_lt_top

private theorem val_exp_sub_inv (x y : ℝ) :
    (WildcardMagnitude.val (ENNReal.ofReal (Real.exp (y - x))))⁻¹ =
      WildcardMagnitude.val (ENNReal.ofReal (Real.exp (x - y))) := by
  rw [WildcardMagnitude.inv_val, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
    ← Real.exp_neg, neg_sub]

private theorem val_exp_sub_mul (x y z : ℝ) :
    WildcardMagnitude.val (ENNReal.ofReal (Real.exp (x - y))) *
        WildcardMagnitude.val (ENNReal.ofReal (Real.exp (y - z))) =
      WildcardMagnitude.val (ENNReal.ofReal (Real.exp (x - z))) := by
  rw [WildcardMagnitude.val_mul_val_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sub_add_sub_cancel]

/-- Reconstructs a relative probability function on `Ω` from a class assignment `α : Ω → C`,
within-class log-potentials `ℓ : Ω → ℝ`, and class comparison `Q : RelProbFun C`, via
$P(h_1, h_2) = Q(\alpha(h_1), \alpha(h_2)) \cdot e^{\ell(h_1) - \ell(h_2)}$ (`main.tex:1266`). -/
noncomputable def digitalToRPF {Ω C : Type*} (α : Ω → C) (ℓ : Ω → ℝ) (Q : RelProbFun C) :
    RelProbFun Ω where
  toFun h₁ h₂ := Q (α h₁) (α h₂) * WildcardMagnitude.val (ENNReal.ofReal (Real.exp (ℓ h₁ - ℓ h₂)))
  id_axiom h := by simp
  inv_axiom h₁ h₂ := by
    rw [WildcardMagnitude.mul_inv, Q.inv_axiom (α h₁) (α h₂), val_exp_sub_inv]
  comp_axiom h₁ h₂ h₃ := by
    have hq := Q.comp_axiom (α h₁) (α h₂) (α h₃)
    have he := WildcardMagnitude.matchedBy_refl
      (WildcardMagnitude.val (ENNReal.ofReal (Real.exp (ℓ h₁ - ℓ h₃))))
    have hm := WildcardMagnitude.matchedBy.mul hq he
    conv_rhs at hm => rw [← val_exp_sub_mul (ℓ h₁) (ℓ h₂) (ℓ h₃)]
    simpa only [mul_mul_mul_comm] using hm

/-- Pointwise evaluation formula for `digitalToRPF`. -/
@[simp]
theorem digitalToRPF_apply {Ω C : Type*} (α : Ω → C) (ℓ : Ω → ℝ) (Q : RelProbFun C)
    (h₁ h₂ : Ω) :
    digitalToRPF α ℓ Q h₁ h₂ =
      Q (α h₁) (α h₂) *
        WildcardMagnitude.val (ENNReal.ofReal (Real.exp (ℓ h₁ - ℓ h₂))) := rfl

/-- The uniform RPF is represented digitally by a single class `Unit`, zero log-potential, and
`RelProbFun.uniform Unit` (`main.tex:1268`). -/
theorem digitalToRPF_uniform (Ω : Type*) :
    digitalToRPF (fun _ : Ω ↦ ()) (fun _ : Ω ↦ (0 : ℝ)) (RelProbFun.uniform Unit) =
      RelProbFun.uniform Ω := by
  ext h₁ h₂
  rw [digitalToRPF_apply, RelProbFun.uniform_apply, RelProbFun.uniform_apply, sub_self,
    Real.exp_zero, ENNReal.ofReal_one, WildcardMagnitude.val_one, one_mul]

/-- If `Q` is a class comparison RPF taking `1` solely on the diagonal, then outcomes in
`digitalToRPF α ℓ Q` are mutually possible iff they map to the same class under `α`. -/
theorem mutuallyPossible_digitalToRPF_iff {Ω C : Type*} (α : Ω → C) (ℓ : Ω → ℝ)
    (Q : RelProbFun C) (hQ : IsClassComparison Q) (hdiag : ∀ c₁ c₂ : C, Q c₁ c₂ = 1 ↔ c₁ = c₂)
    (h₁ h₂ : Ω) :
    (digitalToRPF α ℓ Q).MutuallyPossible h₁ h₂ ↔ α h₁ = α h₂ := by
  rw [RelProbFun.mutuallyPossible_iff, digitalToRPF_apply, WildcardMagnitude.mul_pos_iff,
    WildcardMagnitude.mul_lt_top_iff]
  have he0 : (0 : WildcardMagnitude) <
      WildcardMagnitude.val (ENNReal.ofReal (Real.exp (ℓ h₁ - ℓ h₂))) :=
    WildcardMagnitude.zero_lt_val.mpr (exp_sub_pos (ℓ h₁) (ℓ h₂))
  have het : WildcardMagnitude.val (ENNReal.ofReal (Real.exp (ℓ h₁ - ℓ h₂))) < ⊤ :=
    WildcardMagnitude.val_lt_top.mpr (exp_sub_lt_top (ℓ h₁) (ℓ h₂))
  constructor
  · rintro ⟨⟨hq0, _⟩, ⟨hqt, _⟩⟩
    rw [← hdiag]
    rcases hQ (α h₁) (α h₂) with hz | h1 | ht | hwc
    · exact absurd hz hq0.ne'
    · exact h1
    · exact absurd ht hqt.ne
    · rw [hwc] at hq0
      exact absurd hq0 (WildcardMagnitude.not_lt_wildcard _)
  · intro heq
    rw [(hdiag _ _).mpr heq]
    exact ⟨⟨WildcardMagnitude.val_one ▸ WildcardMagnitude.zero_lt_val.mpr zero_lt_one, he0⟩,
      ⟨WildcardMagnitude.val_one ▸ WildcardMagnitude.val_lt_val.mpr ENNReal.one_lt_top, het⟩⟩

private theorem mul_val_of_pos_of_lt_top_of_mem {m : WildcardMagnitude} {x : ℝ≥0∞}
    (hm : m = 0 ∨ m = ⊤ ∨ m = .wildcard) (hx0 : 0 < x) (hxt : x < ⊤) :
    m * WildcardMagnitude.val x = m := by
  rcases hm with rfl | rfl | rfl
  · rw [← WildcardMagnitude.val_zero,
      WildcardMagnitude.val_mul_val_of_ne_top ENNReal.zero_ne_top hxt.ne, zero_mul]
  · rw [← WildcardMagnitude.val_top,
      WildcardMagnitude.val_mul_val_of_ne_zero ENNReal.top_ne_zero hx0.ne',
      ENNReal.top_mul hx0.ne']
  · exact WildcardMagnitude.wildcard_mul _

/-- Every RPF `P` admits a digital representation `(C, α, ℓ, Q)` using its possibility classes
`C = P.PossibilityClass` and quotient map `α = PossibilityClass.mk P`, with `Q` a class-comparison
RPF satisfying `Q c₁ c₂ = 1 ↔ c₁ = c₂` (`main.tex:1257-1267`). -/
theorem exists_digitalRepresentation.{u} {Ω : Type u} (P : RelProbFun Ω) :
    ∃ (C : Type u) (α : Ω → C) (ℓ : Ω → ℝ) (Q : RelProbFun C),
      IsClassComparison Q ∧ (∀ c₁ c₂, Q c₁ c₂ = 1 ↔ c₁ = c₂) ∧ P = digitalToRPF α ℓ Q := by
  let α : Ω → P.PossibilityClass := RelProbFun.PossibilityClass.mk P
  let rep : P.PossibilityClass → Ω := Quotient.out
  have hrep : ∀ h : Ω, P.MutuallyPossible h (rep (α h)) := fun h ↦ by
    rw [← RelProbFun.PossibilityClass.mk_eq_mk_iff]
    exact (Quotient.out_eq (α h)).symm
  have hrep_pos : ∀ h : Ω,
      0 < (P h (rep (α h))).toENNReal ∧ (P h (rep (α h))).toENNReal < ⊤ := fun h ↦ by
    obtain ⟨hx0, hxt⟩ := (RelProbFun.mutuallyPossible_iff P h (rep (α h))).mp (hrep h)
    obtain ⟨x, hx, hx0', hxt'⟩ := (WildcardMagnitude.pos_and_lt_top_iff _).mp ⟨hx0, hxt⟩
    rw [hx, WildcardMagnitude.toENNReal_val]
    exact ⟨hx0', hxt'⟩
  have hrep_val : ∀ h : Ω,
      WildcardMagnitude.val (P h (rep (α h))).toENNReal = P h (rep (α h)) := fun h ↦
    WildcardMagnitude.val_toENNReal_of_ne_wildcard
      (WildcardMagnitude.ne_wildcard_of_pos (hrep h).1)
  let ℓ : Ω → ℝ := fun h ↦ Real.log (P h (rep (α h))).toENNReal.toReal
  let Q : RelProbFun P.PossibilityClass :=
    { toFun := fun c₁ c₂ ↦ P (rep c₁) (rep c₂)
      id_axiom := fun c ↦ P.id_axiom (rep c)
      inv_axiom := fun c₁ c₂ ↦ P.inv_axiom (rep c₁) (rep c₂)
      comp_axiom := fun c₁ c₂ c₃ ↦ P.comp_axiom (rep c₁) (rep c₂) (rep c₃) }
  have hQ_off : ∀ {c₁ c₂ : P.PossibilityClass}, c₁ ≠ c₂ →
      Q c₁ c₂ = 0 ∨ Q c₁ c₂ = ⊤ ∨ Q c₁ c₂ = .wildcard := fun {c₁ c₂} hne ↦ by
    have hnot : ¬ P.MutuallyPossible (rep c₁) (rep c₂) := fun hmp ↦ by
      apply hne
      calc c₁ = RelProbFun.PossibilityClass.mk P (rep c₁) := (Quotient.out_eq c₁).symm
        _ = RelProbFun.PossibilityClass.mk P (rep c₂) :=
          RelProbFun.PossibilityClass.sound hmp
        _ = c₂ := Quotient.out_eq c₂
    exact (P.eq_on_possibilityClass hnot (P.mutuallyPossible_self _)
      (P.mutuallyPossible_self _)).2
  have hQ_class : IsClassComparison Q := by
    intro c₁ c₂
    rcases eq_or_ne c₁ c₂ with rfl | hne
    · simp
    · rcases hQ_off hne with hz | ht | hwc
      · simp [hz]
      · simp [ht]
      · simp [hwc]
  have hQ_diag : ∀ c₁ c₂ : P.PossibilityClass, Q c₁ c₂ = 1 ↔ c₁ = c₂ := by
    intro c₁ c₂
    refine ⟨fun h1 ↦ ?_, fun heq ↦ heq ▸ Q.id_axiom c₁⟩
    by_contra hne
    rcases hQ_off hne with hz | ht | hwc
    · exact WildcardMagnitude.zero_ne_one (hz.symm.trans h1)
    · exact WildcardMagnitude.top_ne_one (ht.symm.trans h1)
    · exact WildcardMagnitude.wildcard_ne_one (hwc.symm.trans h1)
  refine ⟨P.PossibilityClass, α, ℓ, Q, hQ_class, hQ_diag, ?_⟩
  ext h₁ h₂
  rw [digitalToRPF_apply]
  rcases eq_or_ne (α h₁) (α h₂) with heq | hne
  · have hq1 : Q (α h₁) (α h₂) = 1 := (hQ_diag _ _).mpr heq
    rw [hq1, one_mul]
    set h₀ : Ω := rep (α h₁)
    have h0_eq : rep (α h₂) = h₀ := congrArg rep heq.symm
    have hr1 : 0 < (P h₁ h₀).toENNReal.toReal :=
      ENNReal.toReal_pos (hrep_pos h₁).1.ne' (hrep_pos h₁).2.ne
    have hr2 : 0 < (P h₂ h₀).toENNReal.toReal :=
      ENNReal.toReal_pos (h0_eq ▸ (hrep_pos h₂).1).ne' (h0_eq ▸ (hrep_pos h₂).2).ne
    have hexp : ENNReal.ofReal (Real.exp (ℓ h₁ - ℓ h₂)) =
        (P h₁ h₀).toENNReal / (P h₂ h₀).toENNReal := by
      rw [Real.exp_sub]
      change ENNReal.ofReal (Real.exp (Real.log (P h₁ h₀).toENNReal.toReal) /
          Real.exp (Real.log (P h₂ (rep (α h₂))).toENNReal.toReal)) = _
      rw [h0_eq, Real.exp_log hr1, Real.exp_log hr2, ENNReal.ofReal_div_of_pos hr2,
        ENNReal.ofReal_toReal (hrep_pos h₁).2.ne,
        ENNReal.ofReal_toReal (h0_eq ▸ (hrep_pos h₂).2).ne]
    have hdiv : WildcardMagnitude.val (P h₁ h₀).toENNReal /
          WildcardMagnitude.val (P h₂ h₀).toENNReal =
        WildcardMagnitude.val ((P h₁ h₀).toENNReal / (P h₂ h₀).toENNReal) := by
      rw [WildcardMagnitude.div_val, ite_eq_right_iff.mpr (fun hc ↦ absurd hc (by
        rintro (⟨_, h20⟩ | ⟨h1t, _⟩)
        · exact (h0_eq ▸ (hrep_pos h₂).1).ne' h20
        · exact (hrep_pos h₁).2.ne h1t))]
    have hv2 : WildcardMagnitude.val (P h₂ h₀).toENNReal = P h₂ h₀ := h0_eq ▸ hrep_val h₂
    rw [hexp, ← hdiv, hrep_val h₁, hv2, WildcardMagnitude.div_eq_mul_inv, ← P.inv_axiom h₀ h₂]
    have hmul_ne : P h₁ h₀ * P h₀ h₂ ≠ .wildcard :=
      WildcardMagnitude.ne_wildcard_of_pos
        (WildcardMagnitude.mul_pos_of_pos (hrep h₁).1 (h0_eq ▸ P.mutuallyPossible_symm (hrep h₂)).1)
    exact P.eq_mul_of_ne_wildcard hmul_ne
  · have hnot : ¬ P.MutuallyPossible h₁ h₂ := fun hmp ↦
      hne (RelProbFun.PossibilityClass.sound hmp)
    have hconst := P.eq_on_possibilityClass hnot (hrep h₁) (hrep h₂)
    have hq_eq : Q (α h₁) (α h₂) = P h₁ h₂ := hconst.1
    rw [hq_eq, mul_val_of_pos_of_lt_top_of_mem hconst.2
      (exp_sub_pos (ℓ h₁) (ℓ h₂)) (exp_sub_lt_top (ℓ h₁) (ℓ h₂))]

end DigitalRepresentation

/-! ### Thin Category and Strict Multiplicativity (`main.tex:1356–1395`) -/

section ThinCategory

variable {Ω : Type*}

/-- Composition holds with strict equality whenever both consecutive ratios are positive
(`P.Possible h₁ h₂` and `P.Possible h₂ h₃`). -/
theorem comp_eq_mul_of_possible {P : RelProbFun Ω} {h₁ h₂ h₃ : Ω}
    (h12 : P.Possible h₁ h₂) (h23 : P.Possible h₂ h₃) : P h₁ h₃ = P h₁ h₂ * P h₂ h₃ :=
  P.eq_mul_of_ne_wildcard
    (WildcardMagnitude.ne_wildcard_of_pos (WildcardMagnitude.mul_pos_of_pos h12 h23))

/-- Composition holds with strict equality whenever both consecutive ratios are strictly less than
`⊤`. -/
theorem comp_eq_mul_of_lt_top {P : RelProbFun Ω} {h₁ h₂ h₃ : Ω}
    (h12 : P h₁ h₂ < ⊤) (h23 : P h₂ h₃ < ⊤) : P h₁ h₃ = P h₁ h₂ * P h₂ h₃ :=
  P.eq_mul_of_ne_wildcard
    (WildcardMagnitude.ne_wildcard_of_lt_top (WildcardMagnitude.mul_lt_top_of_lt_top h12 h23))

/-- In a totally mutually possible RPF, composition holds with strict equality on every triple
(`main.tex:1356–1395`): $P(h_1, h_3) = P(h_1, h_2) \cdot P(h_2, h_3)$. -/
theorem comp_eq_mul_of_totallyMutuallyPossible {P : RelProbFun Ω}
    (hP : P.TotallyMutuallyPossible) (h₁ h₂ h₃ : Ω) : P h₁ h₃ = P h₁ h₂ * P h₂ h₃ :=
  comp_eq_mul_of_possible (hP h₁ h₂).1 (hP h₂ h₃).1

/-- Opposing ratios of mutually possible outcomes multiply to `1`. -/
theorem mul_symm_eq_one_of_mutuallyPossible {P : RelProbFun Ω} {h₁ h₂ : Ω}
    (h : P.MutuallyPossible h₁ h₂) : P h₁ h₂ * P h₂ h₁ = 1 := by
  rw [← comp_eq_mul_of_possible h.1 (P.mutuallyPossible_symm h).1, P.id_axiom]

/-- In a totally mutually possible RPF, opposing ratios multiply to `1` for every pair. -/
theorem mul_symm_eq_one_of_totallyMutuallyPossible {P : RelProbFun Ω}
    (hP : P.TotallyMutuallyPossible) (h₁ h₂ : Ω) : P h₁ h₂ * P h₂ h₁ = 1 :=
  mul_symm_eq_one_of_mutuallyPossible (hP h₁ h₂)

/-- In a totally mutually possible RPF, path composition holds with strict equality for every
finite chain of outcomes. -/
theorem path_comp_eq_fin_of_totallyMutuallyPossible {P : RelProbFun Ω}
    (hP : P.TotallyMutuallyPossible) :
    ∀ {n : ℕ} (f : Fin (n + 1) → Ω),
      P (f 0) (f ⟨n, Nat.lt_succ_self n⟩) = ∏ k : Fin n, P (f k.castSucc) (f k.succ)
  | 0, f => by simp
  | n + 1, f => by
    have ih := path_comp_eq_fin_of_totallyMutuallyPossible hP (fun k : Fin (n + 1) ↦ f k.castSucc)
    have hcomp := comp_eq_mul_of_totallyMutuallyPossible hP (f 0) (f (Fin.last n).castSucc)
      (f ⟨n + 1, Nat.lt_succ_self _⟩)
    have hlast : f ((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).castSucc) =
        f (Fin.last n).castSucc := rfl
    have h0 : f (0 : Fin (n + 1)).castSucc = f 0 := rfl
    have hid : (Fin.last n).succ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by ext; rfl
    have hprod_eq :
        (∏ k : Fin n, P (f k.castSucc.castSucc) (f k.succ.castSucc)) =
          ∏ k : Fin n, P (f k.castSucc.castSucc) (f k.castSucc.succ) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hsucc : k.succ.castSucc = k.castSucc.succ := by ext; rfl
      rw [hsucc]
    rw [h0, hlast, hprod_eq] at ih
    rw [Fin.prod_univ_castSucc, ← ih, ← hid]
    exact hcomp

/-- Probability weight vector on `Fin 3` (`0 ↦ A`, `1 ↦ B`, `2 ↦ C`) with entries
`(1/9, 2/9, 6/9)` realizing the thin-category diagram (`main.tex:1360–1392`). -/
noncomputable def triangleWeights : Fin 3 → ℝ := ![1 / 9, 2 / 9, 6 / 9]

/-- `triangleWeights` defines a finite probability distribution on `Fin 3`. -/
theorem isProbDist_triangleWeights :
    ProbabilityTheory.IsProbDist triangleWeights := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_three, triangleWeights]; norm_num⟩
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => norm_num [triangleWeights]

/-- Categorical distribution on `Fin 3` (`0 ↦ A`, `1 ↦ B`, `2 ↦ C`) with masses `(1/9, 2/9, 6/9)`
realizing the thin-category diagram of `main.tex:1360–1392`. -/
noncomputable def triangleCategoryPMF : PMF (Fin 3) :=
  isProbDist_triangleWeights.toPMF

/-- Mass of `triangleCategoryPMF` at `0`. -/
@[simp]
theorem triangleCategoryPMF_zero : triangleCategoryPMF 0 = ENNReal.ofReal (1 / 9 : ℝ) := rfl

/-- Mass of `triangleCategoryPMF` at `1`. -/
@[simp]
theorem triangleCategoryPMF_one : triangleCategoryPMF 1 = ENNReal.ofReal (2 / 9 : ℝ) := rfl

/-- Mass of `triangleCategoryPMF` at `2`. -/
@[simp]
theorem triangleCategoryPMF_two : triangleCategoryPMF 2 = ENNReal.ofReal (6 / 9 : ℝ) := rfl

/-- Relative probability function on `Fin 3` (`0 ↦ A`, `1 ↦ B`, `2 ↦ C`) realizing the
commutative triangle diagram of `main.tex:1360–1392` with $P(C, A) = 6$, $P(C, B) = 3$, and
$P(B, A) = 2$. -/
noncomputable def triangleCategoryRPF : RelProbFun (Fin 3) :=
  RelProbFun.ofPMF triangleCategoryPMF

private theorem triangleCategoryRPF_val_ratio {i j : Fin 3} {qi qj r : ℝ≥0∞}
    (hi : triangleCategoryPMF i = qi) (hj : triangleCategoryPMF j = qj)
    (hqj0 : qj ≠ 0) (hr : qi / qj = r) :
    triangleCategoryRPF i j = WildcardMagnitude.val r := by
  rw [triangleCategoryRPF, RelProbFun.ofPMF_apply_eq_val_div _ (Or.inr (hj ▸ hqj0)),
    hi, hj, hr]

/-- Verification of the morphisms and strict triangle composition $3 \cdot 2 = 6$ in the
thin-category diagram (`main.tex:1360–1392`). -/
theorem triangleCategoryRPF_diagram :
    triangleCategoryRPF 2 0 = WildcardMagnitude.val 6 ∧
      triangleCategoryRPF 2 1 = WildcardMagnitude.val 3 ∧
      triangleCategoryRPF 1 0 = WildcardMagnitude.val 2 ∧
      triangleCategoryRPF 0 2 = (WildcardMagnitude.val 6)⁻¹ ∧
      triangleCategoryRPF 1 2 = (WildcardMagnitude.val 3)⁻¹ ∧
      triangleCategoryRPF 0 1 = (WildcardMagnitude.val 2)⁻¹ ∧
      triangleCategoryRPF 2 0 = triangleCategoryRPF 2 1 * triangleCategoryRPF 1 0 := by
  have h0_pos : (0 : ℝ) < 1 / 9 := by norm_num
  have h1_pos : (0 : ℝ) < 2 / 9 := by norm_num
  have h0_ne0 : ENNReal.ofReal (1 / 9 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr h0_pos).ne'
  have h1_ne0 : ENNReal.ofReal (2 / 9 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr h1_pos).ne'
  have h20 : triangleCategoryRPF 2 0 = WildcardMagnitude.val 6 := by
    refine triangleCategoryRPF_val_ratio triangleCategoryPMF_two triangleCategoryPMF_zero h0_ne0 ?_
    rw [← ENNReal.ofReal_div_of_pos h0_pos]
    norm_num
  have h21 : triangleCategoryRPF 2 1 = WildcardMagnitude.val 3 := by
    refine triangleCategoryRPF_val_ratio triangleCategoryPMF_two triangleCategoryPMF_one h1_ne0 ?_
    rw [← ENNReal.ofReal_div_of_pos h1_pos]
    norm_num
  have h10 : triangleCategoryRPF 1 0 = WildcardMagnitude.val 2 := by
    refine triangleCategoryRPF_val_ratio triangleCategoryPMF_one triangleCategoryPMF_zero h0_ne0 ?_
    rw [← ENNReal.ofReal_div_of_pos h0_pos]
    norm_num
  have h02 : triangleCategoryRPF 0 2 = (WildcardMagnitude.val 6)⁻¹ := by
    rw [triangleCategoryRPF.inv_axiom 0 2, h20]
  have h12 : triangleCategoryRPF 1 2 = (WildcardMagnitude.val 3)⁻¹ := by
    rw [triangleCategoryRPF.inv_axiom 1 2, h21]
  have h01 : triangleCategoryRPF 0 1 = (WildcardMagnitude.val 2)⁻¹ := by
    rw [triangleCategoryRPF.inv_axiom 0 1, h10]
  refine ⟨h20, h21, h10, h02, h12, h01, ?_⟩
  rw [h20, h21, h10, WildcardMagnitude.val_mul_val_of_ne_top ENNReal.ofNat_ne_top
    ENNReal.ofNat_ne_top]
  norm_num

end ThinCategory

end Papers.arxiv_2212_14555
