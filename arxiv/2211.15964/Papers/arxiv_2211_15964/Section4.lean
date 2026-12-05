module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
B. L. S. Prakasa Rao, "Remarks on some conditional generalized Borel-Cantelli lemmas",
arXiv:2211.15964 (2022-11-29), https://arxiv.org/abs/2211.15964.
Original paper copyright (c) 2022 B. L. S. Prakasa Rao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Probability.BorelCantelli.Subsigma
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Quantitative Conditional Erdős–Rényi Theorem (Section 4)

Formalization of Section 4 of B. L. S. Prakasa Rao,
*Remarks on some conditional generalized Borel-Cantelli lemmas* (`arXiv:2211.15964`, 2022-11-29):

- Conditional Cauchy–Schwarz inequality on `Finset.Icc 1 n` in product and ratio forms
  (`lemma_4_1_prod`, `lemma_4_1`).
- Recursive Erdős–Rényi subsequence index `erdosRenyiIndex` (`_zero`, `_one`, `_add_two`, `_succ`,
  `measurable_erdosRenyiIndex`).
- Quantitative conditional Erdős–Rényi theorem (`theorem_4_2`) via the $\mathcal{F}$-measurable
  conditional essential infimum `MeasureTheory.condEssInf` and variance-control bound
  `ProbabilityTheory.condSetProb_compl_biUnion_le_div_ae`.
- Non-trivial intended-domain witness `witness_theorem_4_2` on `Bool × (ℕ → Bool)` with strict
  sub-$\sigma$-algebra `MeasurableSpace.comap Prod.fst inferInstance` and
  non-$\mathcal{F}$-measurable rate witnesses `ψ` and `φ`.

## Main declarations

- `Papers.arxiv_2211_15964.lemma_4_1_prod`
- `Papers.arxiv_2211_15964.lemma_4_1`
- `Papers.arxiv_2211_15964.erdosRenyiIndex`
- `Papers.arxiv_2211_15964.erdosRenyiIndex_zero`
- `Papers.arxiv_2211_15964.erdosRenyiIndex_one`
- `Papers.arxiv_2211_15964.erdosRenyiIndex_add_two`
- `Papers.arxiv_2211_15964.erdosRenyiIndex_succ`
- `Papers.arxiv_2211_15964.measurable_erdosRenyiIndex`
- `Papers.arxiv_2211_15964.theorem_4_2`
- `Papers.arxiv_2211_15964.witness_theorem_4_2`

## Source correspondence

- `main.tex`, Section 4 (lines 445–478):
  - Lemma 4.1 (lines 449–453): `lemma_4_1_prod`, `lemma_4_1`.
  - Theorem 4.2 (lines 469–477): `erdosRenyiIndex`, `theorem_4_2`, `witness_theorem_4_2`.

## Formalization Notes

None for the formalizable statements of Section 4; routine formalization hypotheses (positive
denominator guard in `lemma_4_1` and measurability of `ψ` and `φ` in `theorem_4_2`) are made
explicit. `lemma_4_1_prod` and `lemma_4_1` omit unnecessary `ℱ ≤ mΩ` and `1 ≤ n` assumptions, and
`theorem_4_2` holds for all `ℓ : ℕ` (including `ℓ = 0`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2211_15964

section Lemma41

/-- Conditional Cauchy–Schwarz inequality in product form on `Finset.Icc 1 n` for any finite
measure space and sequence of measurable events. -/
lemma lemma_4_1_prod {Ω : Type*} {ℱ : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n))
    (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, condSetProb ℱ P (A k)) ^ 2 ≤ᵐ[P]
      ∑ i ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, condSetProb ℱ P (A i ∩ A k) :=
  sq_sum_condSetProb_le_sum_inter_ae (Finset.Icc 1 n) fun k _ ↦ hA k

/-- Conditional Cauchy–Schwarz inequality in ratio form on `Finset.Icc 1 n` under an
almost-everywhere positivity guard on the conditional-probability sum. -/
lemma lemma_4_1 {Ω : Type*} {ℱ : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n))
    (n : ℕ) (hpos : ∀ᵐ ω ∂P, 0 < ∑ k ∈ Finset.Icc 1 n, condSetProb ℱ P (A k) ω) :
    ∀ᵐ ω ∂P,
      1 ≤ (∑ i ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, condSetProb ℱ P (A i ∩ A k) ω) /
        (∑ k ∈ Finset.Icc 1 n, condSetProb ℱ P (A k) ω) ^ 2 := by
  filter_upwards [lemma_4_1_prod hA n, hpos] with ω hle hωpos
  simp only [Pi.pow_apply, Finset.sum_apply] at hle
  exact (le_div_iff₀ (sq_pos_of_pos hωpos)).mpr (by simpa only [one_mul] using hle)

end Lemma41

section ErdosRenyiIndex

/-- Recursive Erdős–Rényi subsequence index `n_k` defined from `φ : ℕ → ℕ → Ω → ℕ`, with
`n_0 = 0`, `n_1 = φ 1 1`, and `n_{k+1} = φ (k + 1) (max n_k (k + 1))` for `k ≥ 1`. -/
@[expose] def erdosRenyiIndex {Ω : Type*} (φ : ℕ → ℕ → Ω → ℕ) : ℕ → Ω → ℕ
  | 0, _ => 0
  | 1, ω => φ 1 1 ω
  | k + 2, ω => φ (k + 2) (max (erdosRenyiIndex φ (k + 1) ω) (k + 2)) ω

@[simp, grind =]
lemma erdosRenyiIndex_zero {Ω : Type*} (φ : ℕ → ℕ → Ω → ℕ) (ω : Ω) :
    erdosRenyiIndex φ 0 ω = 0 := rfl

@[simp, grind =]
lemma erdosRenyiIndex_one {Ω : Type*} (φ : ℕ → ℕ → Ω → ℕ) (ω : Ω) :
    erdosRenyiIndex φ 1 ω = φ 1 1 ω := rfl

@[simp, grind =]
lemma erdosRenyiIndex_add_two {Ω : Type*} (φ : ℕ → ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    erdosRenyiIndex φ (k + 2) ω = φ (k + 2) (max (erdosRenyiIndex φ (k + 1) ω) (k + 2)) ω := rfl

/-- Step recurrence `erdosRenyiIndex φ (k + 1) ω = φ (k + 1) (max (erdosRenyiIndex φ k ω) (k + 1))`
for `1 ≤ k`. -/
lemma erdosRenyiIndex_succ {Ω : Type*} (φ : ℕ → ℕ → Ω → ℕ) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    erdosRenyiIndex φ (k + 1) ω = φ (k + 1) (max (erdosRenyiIndex φ k ω) (k + 1)) ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

private lemma measurable_eval_nat_indexed {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {f : ℕ → Ω → α} (hf : ∀ n, Measurable (f n)) {g : Ω → ℕ} (hg : Measurable g) :
    Measurable (fun ω ↦ f (g ω) ω) := by
  intro s hs
  rw [show (fun ω ↦ f (g ω) ω) ⁻¹' s = ⋃ n : ℕ, (g ⁻¹' {n}) ∩ (f n ⁻¹' s) by
    ext ω; simp]
  exact MeasurableSet.iUnion fun n ↦ (hg (measurableSet_singleton n)).inter (hf n hs)

/-- Measurability of `erdosRenyiIndex φ k` whenever every `φ ℓ n` is measurable. -/
lemma measurable_erdosRenyiIndex {Ω : Type*} [MeasurableSpace Ω] {φ : ℕ → ℕ → Ω → ℕ}
    (hφ : ∀ ℓ n, Measurable (φ ℓ n)) : ∀ k, Measurable (erdosRenyiIndex φ k)
  | 0 => measurable_const
  | 1 => hφ 1 1
  | k + 2 => by
      have ih := measurable_erdosRenyiIndex hφ (k + 1)
      have heq : erdosRenyiIndex φ (k + 2) =
          fun ω ↦ φ (k + 2) (max (erdosRenyiIndex φ (k + 1) ω) (k + 2)) ω := rfl
      rw [heq]
      exact measurable_eval_nat_indexed (hφ (k + 2)) (ih.max measurable_const)

end ErdosRenyiIndex

section Theorem42

private lemma condSetProb_eq_on_measurableSet {Ω : Type*} {ℱ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (hℱ : ℱ ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    {B E₁ E₂ : Set Ω} (hB : MeasurableSet[ℱ] B) (hE₁ : MeasurableSet E₁)
    (hE₂ : MeasurableSet E₂) (hagree : B ∩ E₁ = B ∩ E₂) :
    ∀ᵐ ω ∂P, ω ∈ B → condSetProb ℱ P E₁ ω = condSetProb ℱ P E₂ ω := by
  let g : Ω → ℝ := B.indicator (1 : Ω → ℝ)
  have hg_sm : StronglyMeasurable[ℱ] g := stronglyMeasurable_const.indicator hB
  have hBΩ : MeasurableSet B := hℱ B hB
  have h1_int : Integrable (E₁.indicator (1 : Ω → ℝ)) P := (integrable_const (1 : ℝ)).indicator hE₁
  have h2_int : Integrable (E₂.indicator (1 : Ω → ℝ)) P := (integrable_const (1 : ℝ)).indicator hE₂
  have hg1_eq : g * E₁.indicator (1 : Ω → ℝ) = (B ∩ E₁).indicator (1 : Ω → ℝ) := by
    ext ω; by_cases h1 : ω ∈ B <;> by_cases h2 : ω ∈ E₁ <;> simp [g, h1, h2]
  have hg2_eq : g * E₂.indicator (1 : Ω → ℝ) = (B ∩ E₂).indicator (1 : Ω → ℝ) := by
    ext ω; by_cases h1 : ω ∈ B <;> by_cases h2 : ω ∈ E₂ <;> simp [g, h1, h2]
  have hB1_int : Integrable (g * E₁.indicator (1 : Ω → ℝ)) P :=
    hg1_eq ▸ (integrable_const (1 : ℝ)).indicator (hBΩ.inter hE₁)
  have hB2_int : Integrable (g * E₂.indicator (1 : Ω → ℝ)) P :=
    hg2_eq ▸ (integrable_const (1 : ℝ)).indicator (hBΩ.inter hE₂)
  have hce1 := condExp_mul_of_stronglyMeasurable_left (m := ℱ) hg_sm hB1_int h1_int
  have hce2 := condExp_mul_of_stronglyMeasurable_left (m := ℱ) hg_sm hB2_int h2_int
  have hfun_eq : g * E₁.indicator (1 : Ω → ℝ) = g * E₂.indicator (1 : Ω → ℝ) := by
    rw [hg1_eq, hg2_eq, hagree]
  rw [hfun_eq] at hce1
  filter_upwards [hce1, hce2] with ω hω1 hω2 hωB
  have heq : g ω * P[E₁.indicator (1 : Ω → ℝ) | ℱ] ω =
      g ω * P[E₂.indicator (1 : Ω → ℝ) | ℱ] ω := by
    simpa only [Pi.mul_apply] using hω1.symm.trans hω2
  have hg1 : g ω = 1 := Set.indicator_of_mem hωB (1 : Ω → ℝ)
  rw [hg1, one_mul, one_mul] at heq
  simpa only [condSetProb_apply] using heq

private lemma erdosRenyiIndex_props_ae {Ω : Type*} {ℱ : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} {A : ℕ → Set Ω} {φ : ℕ → ℕ → Ω → ℕ}
    (hφ : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, n ≤ φ ℓ n ω ∧
      (∑ i ∈ Finset.Icc 1 (φ ℓ n ω), ∑ k ∈ Finset.Icc 1 (φ ℓ n ω),
        condSetProb ℱ P (A i ∩ A k) ω) /
        (∑ k ∈ Finset.Icc 1 (φ ℓ n ω), condSetProb ℱ P (A k) ω) ^ 2 ≤ 1 + (2 : ℝ)⁻¹ ^ ℓ) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, 1 ≤ k → k ≤ erdosRenyiIndex φ k ω ∧
      erdosRenyiIndex φ k ω ≤ erdosRenyiIndex φ (k + 1) ω ∧
      (∑ i ∈ Finset.Icc 1 (erdosRenyiIndex φ k ω),
        ∑ j ∈ Finset.Icc 1 (erdosRenyiIndex φ k ω), condSetProb ℱ P (A i ∩ A j) ω) /
        (∑ j ∈ Finset.Icc 1 (erdosRenyiIndex φ k ω), condSetProb ℱ P (A j) ω) ^ 2 ≤
          1 + (2 : ℝ)⁻¹ ^ k := by
  have hall : ∀ᵐ ω ∂P, ∀ ℓ n : ℕ, 1 ≤ ℓ → 1 ≤ n → n ≤ φ ℓ n ω ∧
      (∑ i ∈ Finset.Icc 1 (φ ℓ n ω), ∑ k ∈ Finset.Icc 1 (φ ℓ n ω),
        condSetProb ℱ P (A i ∩ A k) ω) /
        (∑ k ∈ Finset.Icc 1 (φ ℓ n ω), condSetProb ℱ P (A k) ω) ^ 2 ≤ 1 + (2 : ℝ)⁻¹ ^ ℓ :=
    ae_all_iff.mpr fun ℓ ↦ ae_all_iff.mpr fun n ↦ by
      by_cases hℓ : 1 ≤ ℓ
      · by_cases hn : 1 ≤ n
        · filter_upwards [hφ ℓ hℓ n hn] with ω hω _ _ using hω
        · exact Eventually.of_forall fun _ _ h ↦ (hn h).elim
      · exact Eventually.of_forall fun _ h ↦ (hℓ h).elim
  filter_upwards [hall] with ω hω
  have hmain : ∀ k : ℕ, 1 ≤ k → k ≤ erdosRenyiIndex φ k ω ∧
      (∑ i ∈ Finset.Icc 1 (erdosRenyiIndex φ k ω),
        ∑ j ∈ Finset.Icc 1 (erdosRenyiIndex φ k ω), condSetProb ℱ P (A i ∩ A j) ω) /
        (∑ j ∈ Finset.Icc 1 (erdosRenyiIndex φ k ω), condSetProb ℱ P (A j) ω) ^ 2 ≤
          1 + (2 : ℝ)⁻¹ ^ k := by
    intro k hk
    cases k with
    | zero => exact (Nat.not_succ_le_zero 0 hk).elim
    | succ m =>
      cases m with
      | zero => simpa only [Nat.zero_add, erdosRenyiIndex_one] using hω 1 1 le_rfl le_rfl
      | succ r =>
        have hr1 : 1 ≤ r + 1 := Nat.le_add_left 1 r
        have hmax : 1 ≤ max (erdosRenyiIndex φ (r + 1) ω) (r + 2) :=
          le_max_of_le_right (Nat.le_add_left 1 (r + 1))
        have hstep := hω (r + 2) (max (erdosRenyiIndex φ (r + 1) ω) (r + 2))
          (Nat.le_add_left 1 (r + 1)) hmax
        rw [← erdosRenyiIndex_succ φ hr1 ω] at hstep
        exact ⟨le_trans (le_max_right _ _) hstep.1, hstep.2⟩
  intro k hk
  have h1 := hmain k hk
  have hr : 1 ≤ max (erdosRenyiIndex φ k ω) (k + 1) := le_max_of_le_right (Nat.le_add_left 1 k)
  have hstep := hω (k + 1) (max (erdosRenyiIndex φ k ω) (k + 1)) (Nat.le_add_left 1 k) hr
  rw [← erdosRenyiIndex_succ φ hk ω] at hstep
  exact ⟨h1.1, le_trans (le_max_left _ _) hstep.1, h1.2⟩

/-- Quantitative conditional Erdős–Rényi theorem on any finite measure space with `ℱ ≤ mΩ`.
Given a measurable divergence rate `ψ` and a measurable correlation-ratio convergence rate `φ`
along `Finset.Icc 1`, the conditional probability of hitting `A i` for some `i` between `n` and
the random Erdős–Rényi index `erdosRenyiIndex φ (max (ψ (2 * n) ω') (ℓ + 3)) ω'` is almost
surely at least `1 - 2⁻¹ ^ ℓ`. -/
theorem theorem_4_2 {Ω : Type*} {ℱ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hℱ : ℱ ≤ mΩ)
    {P : Measure Ω} [IsFiniteMeasure P] {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n))
    {ψ : ℕ → Ω → ℕ} (hψ_meas : ∀ N, Measurable (ψ N))
    (hψ : ∀ N : ℕ, 1 ≤ N → ∀ᵐ ω ∂P,
      (N : ℝ) ≤ ∑ i ∈ Finset.Icc 1 (ψ N ω), condSetProb ℱ P (A i) ω)
    {φ : ℕ → ℕ → Ω → ℕ} (hφ_meas : ∀ ℓ n, Measurable (φ ℓ n))
    (hφ : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, n ≤ φ ℓ n ω ∧
      (∑ i ∈ Finset.Icc 1 (φ ℓ n ω), ∑ k ∈ Finset.Icc 1 (φ ℓ n ω),
        condSetProb ℱ P (A i ∩ A k) ω) /
        (∑ k ∈ Finset.Icc 1 (φ ℓ n ω), condSetProb ℱ P (A k) ω) ^ 2 ≤ 1 + (2 : ℝ)⁻¹ ^ ℓ)
    (n : ℕ) (hn : 1 ≤ n) (ℓ : ℕ) :
    ∀ᵐ ω ∂P, 1 - (2 : ℝ)⁻¹ ^ ℓ ≤
      condSetProb ℱ P
        {ω' | ∃ i ∈ Finset.Icc n (erdosRenyiIndex φ (max (ψ (2 * n) ω') (ℓ + 3)) ω'),
          ω' ∈ A i} ω := by
  let m : Ω → ℕ := fun ω ↦ max (ψ (2 * n) ω) (ℓ + 3)
  let X : Ω → ℕ := fun ω ↦ erdosRenyiIndex φ (m ω) ω
  let R : Ω → ℕ := condEssInf ℱ P X
  have hm_meas : Measurable m := (hψ_meas (2 * n)).max measurable_const
  have hX_meas : Measurable X :=
    measurable_eval_nat_indexed (measurable_erdosRenyiIndex hφ_meas) hm_meas
  have hR_meas : Measurable[ℱ] R := measurable_condEssInf ℱ P X
  have hR_Ω : Measurable R := hR_meas.mono hℱ le_rfl
  let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.Icc 1 k, condSetProb ℱ P (A i) ω
  let V : ℕ → Ω → ℝ := fun k ω ↦
    ∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k, condSetProb ℱ P (A i ∩ A j) ω
  let Q : ℕ → Ω → Prop := fun k ω ↦
    n ≤ k ∧ (2 * n : ℝ) ≤ S k ω ∧ V k ω ≤ (1 + (2 : ℝ)⁻¹ ^ (ℓ + 3)) * S k ω ^ 2
  have hS_meas : ∀ k, Measurable[ℱ] (S k) := fun k ↦
    Finset.measurable_sum _ fun i _ ↦ (stronglyMeasurable_condSetProb ℱ P (A i)).measurable
  have hV_meas : ∀ k, Measurable[ℱ] (V k) := fun k ↦
    Finset.measurable_sum _ fun i _ ↦
      Finset.measurable_sum _ fun j _ ↦
        (stronglyMeasurable_condSetProb ℱ P (A i ∩ A j)).measurable
  have hQ_meas : ∀ k, MeasurableSet[ℱ] {ω | Q k ω} := fun k ↦
    (MeasurableSet.const (n ≤ k)).inter
      ((measurableSet_le measurable_const (hS_meas k)).inter
        (measurableSet_le (hV_meas k) (measurable_const.mul ((hS_meas k).pow_const 2))))
  have h_all_nn : ∀ᵐ ω ∂P, ∀ i, 0 ≤ condSetProb ℱ P (A i) ω :=
    ae_all_iff.mpr fun i ↦ condSetProb_nonneg_ae ℱ P (A i)
  have h_all_le1 : ∀ᵐ ω ∂P, ∀ i, condSetProb ℱ P (A i) ω ≤ 1 :=
    ae_all_iff.mpr fun i ↦ condSetProb_le_one_ae ℱ P (A i)
  have hidx := erdosRenyiIndex_props_ae hφ
  have hψ2n := hψ (2 * n) (by omega)
  have hQX : ∀ᵐ ω ∂P, Q (X ω) ω := by
    filter_upwards [hidx, hψ2n, h_all_nn, h_all_le1] with ω hωidx hψω hnn hle1
    have hm1 : 1 ≤ m ω := le_max_of_le_right (by omega)
    have hm_le_X : m ω ≤ X ω := (hωidx (m ω) hm1).1
    have hψ_le_X : ψ (2 * n) ω ≤ X ω := (le_max_left _ _).trans hm_le_X
    have hS_ge : (2 * n : ℝ) ≤ S (X ω) ω := by
      dsimp only [S]
      have hψω' : (2 * n : ℝ) ≤ ∑ i ∈ Finset.Icc 1 (ψ (2 * n) ω), condSetProb ℱ P (A i) ω := by
        simpa [Nat.cast_mul, Nat.cast_ofNat] using hψω
      refine hψω'.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ ↦ hnn i)
      exact fun i hi ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
        (Finset.mem_Icc.mp hi).2.trans hψ_le_X⟩
    have hS_pos : 0 < S (X ω) ω := lt_of_lt_of_le (by positivity) hS_ge
    have hratio : V (X ω) ω / S (X ω) ω ^ 2 ≤ 1 + (2 : ℝ)⁻¹ ^ (ℓ + 3) := by
      refine (hωidx (m ω) hm1).2.2.trans ?_
      have hpow : (2 : ℝ)⁻¹ ^ m ω ≤ (2 : ℝ)⁻¹ ^ (ℓ + 3) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
      linarith
    have hV_le : V (X ω) ω ≤ (1 + (2 : ℝ)⁻¹ ^ (ℓ + 3)) * S (X ω) ω ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hS_pos)).mp hratio
    have hS_le_X : S (X ω) ω ≤ (X ω : ℝ) := by
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ hle1 i).trans ?_
      simp [Nat.card_Icc]
    have hn_le_X : n ≤ X ω := by
      have hn_real : (n : ℝ) ≤ (X ω : ℝ) := by
        have h2n : (n : ℝ) ≤ 2 * (n : ℝ) := by linarith
        exact h2n.trans (hS_ge.trans hS_le_X)
      exact_mod_cast hn_real
    exact ⟨hn_le_X, hS_ge, hV_le⟩
  have hQR : ∀ᵐ ω ∂P, Q (R ω) ω := ae_forall_condEssInf_of_ae hℱ hX_meas hQ_meas hQX
  let ER : Set Ω := {ω' | ∃ i ∈ Finset.Icc n (R ω'), ω' ∈ A i}
  let EX : Set Ω := {ω' | ∃ i ∈ Finset.Icc n (X ω'), ω' ∈ A i}
  let U : ℕ → Set Ω := fun r ↦ ⋃ i ∈ Finset.Icc n r, A i
  have hER_eq : ER = ⋃ r : ℕ, {ω' | R ω' = r} ∩ U r := by
    ext ω; simp [ER, U]
  have hEX_eq : EX = ⋃ r : ℕ, {ω' | X ω' = r} ∩ U r := by
    ext ω; simp [EX, U]
  have hU_meas : ∀ r, MeasurableSet (U r) := fun r ↦
    Finset.measurableSet_biUnion _ fun i _ ↦ hA i
  have hER_meas : MeasurableSet ER := by
    rw [hER_eq]
    exact MeasurableSet.iUnion fun r ↦ (hR_Ω (measurableSet_singleton r)).inter (hU_meas r)
  have hEX_meas : MeasurableSet EX := by
    rw [hEX_eq]
    exact MeasurableSet.iUnion fun r ↦ (hX_meas (measurableSet_singleton r)).inter (hU_meas r)
  have hER_sub_EX : condSetProb ℱ P ER ≤ᵐ[P] condSetProb ℱ P EX := by
    refine condSetProb_mono_of_ae_subset ℱ P hER_meas hEX_meas ?_
    filter_upwards [condEssInf_le_ae hℱ hX_meas] with ω hRX ⟨i, hi, hAi⟩
    have hi' : i ∈ Finset.Icc n (X ω) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans hRX⟩
    exact ⟨i, hi', hAi⟩
  have hER_agree : ∀ r : ℕ,
      ∀ᵐ ω ∂P, R ω = r → condSetProb ℱ P ER ω = condSetProb ℱ P (U r) ω := fun r ↦
    condSetProb_eq_on_measurableSet hℱ (hR_meas (measurableSet_singleton r)) hER_meas (hU_meas r)
      (by ext ω; constructor <;> rintro ⟨hR, hmem⟩ <;> simp_all [ER, U])
  have h_fixed_r : ∀ r : ℕ, ∀ᵐ ω ∂P,
      Q r ω → 1 - (2 : ℝ)⁻¹ ^ ℓ ≤ condSetProb ℱ P (U r) ω := fun r ↦ by
    by_cases hnr : n ≤ r
    · let s₁ : Finset ℕ := Finset.Ico 1 n
      let s₂ : Finset ℕ := Finset.Icc n r
      have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
        have := (Finset.mem_Ico.mp hi1).2
        have := (Finset.mem_Icc.mp hi2).1
        omega
      have hunion : s₁ ∪ s₂ = Finset.Icc 1 r := by
        ext i; simp only [s₁, s₂, Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]; omega
      let K : Ω → ℝ := fun _ ↦ ((n - 1 : ℕ) : ℝ)
      have hK_bd : ∀ ω, ∑ i ∈ s₁, (A i).indicator (1 : Ω → ℝ) ω ≤ K ω := fun ω ↦ by
        refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦
          Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω).trans ?_
        simp [K, s₁]
      have hdiv := condSetProb_compl_biUnion_le_div_ae (μ := P) (K := K) hℱ hdisj
        (fun i _ ↦ hA i) measurable_const hK_bd ((2 : ℝ)⁻¹ ^ (ℓ + 3))
      have hcompl := condSetProb_compl_ae (μ := P) hℱ (hU_meas r)
      filter_upwards [hdiv, hcompl] with ω hω_div hω_c ⟨_, hS2n, hVle⟩
      rw [hunion] at hω_div
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hK_val : K ω = (n : ℝ) - 1 := by
        simp only [K]; rw [Nat.cast_sub hn, Nat.cast_one]
      have hKS_lt : K ω < S r ω := by linarith
      have h_bd := hω_div hKS_lt (by dsimp only [S, V] at hVle; exact hVle)
      have hS_nn : 0 ≤ S r ω := le_trans (by positivity) hS2n
      have hSK_ge : S r ω / 2 ≤ S r ω - K ω := by linarith
      have hSK_pos : 0 < S r ω - K ω := sub_pos.mpr hKS_lt
      have hratio_le : S r ω ^ 2 / (S r ω - K ω) ^ 2 ≤ 4 := by
        rw [div_le_iff₀ (sq_pos_of_pos hSK_pos)]
        have hsq : (S r ω / 2) ^ 2 ≤ (S r ω - K ω) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hSK_ge 2
        linarith
      have h_eps_le : (2 : ℝ)⁻¹ ^ (ℓ + 3) * S r ω ^ 2 / (S r ω - K ω) ^ 2 ≤ (2 : ℝ)⁻¹ ^ ℓ := by
        have h1 : (2 : ℝ)⁻¹ ^ (ℓ + 3) * (S r ω ^ 2 / (S r ω - K ω) ^ 2) ≤
            (2 : ℝ)⁻¹ ^ (ℓ + 3) * 4 :=
          mul_le_mul_of_nonneg_left hratio_le (by positivity)
        have h2 : (2 : ℝ)⁻¹ ^ (ℓ + 3) * 4 = (2 : ℝ)⁻¹ ^ (ℓ + 1) := by
          rw [pow_add, pow_add]; norm_num; ring
        have h3 : (2 : ℝ)⁻¹ ^ (ℓ + 1) ≤ (2 : ℝ)⁻¹ ^ ℓ :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ ℓ)
        rw [mul_div_assoc]
        exact h1.trans (h2 ▸ h3)
      have h_bd' : condSetProb ℱ P (U r)ᶜ ω ≤
          (2 : ℝ)⁻¹ ^ (ℓ + 3) * S r ω ^ 2 / (S r ω - K ω) ^ 2 := by
        simpa only [U, s₂, S] using h_bd
      have hUc_le : condSetProb ℱ P (U r) ω ≥ 1 - (2 : ℝ)⁻¹ ^ ℓ := by
        simp only [Pi.sub_apply, Pi.one_apply] at hω_c
        linarith
      exact hUc_le
    · exact Eventually.of_forall fun ω hQ ↦ (hnr hQ.1).elim
  filter_upwards [hQR, ae_all_iff.mpr hER_agree, ae_all_iff.mpr h_fixed_r, hER_sub_EX]
    with ω hωQ hωEq hωBd hωSub
  have h1 := hωBd (R ω) hωQ
  rw [← hωEq (R ω) rfl] at h1
  exact h1.trans hωSub

end Theorem42

section Witness42

private lemma bernoulli_bool_real (r : unitInterval) (b : Bool) :
    (bernoulliMeasure true false r).real {b} = if b then (r : ℝ) else 1 - (r : ℝ) := by
  cases b
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem r (measurableSet_singleton false)
      (by decide : true ∉ ({false} : Set Bool)) (Set.mem_singleton false)]
    simp
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem r (measurableSet_singleton true)
      (Set.mem_singleton true) (by decide : false ∉ ({true} : Set Bool))]
    simp

private lemma infinitePi_bernoulli_eval_real (q : unitInterval) (n : ℕ) (b : Bool) :
    (Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false q)).real
      {x : ℕ → Bool | x n = b} = if b then (q : ℝ) else 1 - (q : ℝ) := by
  rw [show {x : ℕ → Bool | x n = b} = (fun x : ℕ → Bool ↦ x n) ⁻¹' {b} from rfl,
    measureReal_def, ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton b),
    Measure.infinitePi_map_eval, ← measureReal_def, bernoulli_bool_real]

private lemma condSetProb_comap_fst_prod_singleton {β : Type*} [MeasurableSpace β]
    (μ₁ : Measure Bool) [IsFiniteMeasure μ₁] (μ₂ : Measure β) [IsProbabilityMeasure μ₂]
    (b : Bool) {T : Set β} (hT : MeasurableSet T) :
    condSetProb (MeasurableSpace.comap Prod.fst inferInstance) (μ₁.prod μ₂)
      (({b} : Set Bool) ×ˢ T) =ᵐ[μ₁.prod μ₂] fun ω ↦ if ω.1 = b then μ₂.real T else 0 := by
  let instProd : MeasurableSpace (Bool × β) := Prod.instMeasurableSpace
  let m : MeasurableSpace (Bool × β) := MeasurableSpace.comap Prod.fst inferInstance
  let E : Set (Bool × β) := ({b} : Set Bool) ×ˢ T
  let g : Bool × β → ℝ := fun ω ↦ if ω.1 = b then μ₂.real T else 0
  have hE : @MeasurableSet (Bool × β) instProd E := (measurableSet_singleton b).prod hT
  have hm : m ≤ instProd := measurable_fst.comap_le
  have hg_sm : StronglyMeasurable[m] g := (Measurable.comp (f := Prod.fst)
    (g := fun x : Bool ↦ if x = b then μ₂.real T else 0) measurable_from_top
    (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hg_int : Integrable g (μ₁.prod μ₂) := Integrable.of_mem_Icc (min 0 (μ₂.real T))
    (max 0 (μ₂.real T)) (hg_sm.mono hm).aestronglyMeasurable.aemeasurable
    (ae_of_all _ fun ω ↦ by by_cases h : ω.1 = b <;> simp [g, h])
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm ((integrable_const (1 : ℝ)).indicator hE)
    (fun _ _ _ ↦ hg_int.integrableOn) (fun S hS _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
  rcases hS with ⟨B, hB, rfl⟩
  have hg_ind : Set.indicator (B ×ˢ Set.univ) g =
      Set.indicator ((B ∩ {b}) ×ˢ Set.univ) (fun _ ↦ μ₂.real T) := by
    ext ω; dsimp only [Set.indicator, g]; split_ifs <;> simp_all
  have hlhs : ∫ ω in B ×ˢ Set.univ, g ω ∂μ₁.prod μ₂ = μ₁.real (B ∩ {b}) * μ₂.real T := by
    rw [← integral_indicator (hB.prod MeasurableSet.univ), hg_ind,
      integral_indicator ((hB.inter (measurableSet_singleton b)).prod MeasurableSet.univ),
      setIntegral_const, smul_eq_mul, measureReal_def, Measure.prod_prod, measure_univ, mul_one,
      ← measureReal_def]
  have hrhs : ∫ ω in B ×ˢ Set.univ, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ₁.prod μ₂ =
      μ₁.real (B ∩ {b}) * μ₂.real T := by
    rw [setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one,
      show (B ×ˢ Set.univ) ∩ E = (B ∩ {b}) ×ˢ T by ext ω; simp [E, and_assoc, and_left_comm],
      measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  change ∫ ω in Prod.fst ⁻¹' B, g ω ∂μ₁.prod μ₂ =
    ∫ ω in Prod.fst ⁻¹' B, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ₁.prod μ₂
  rw [show (Prod.fst : Bool × β → Bool) ⁻¹' B = B ×ˢ Set.univ by ext ω; simp, hlhs, hrhs]

private lemma condSetProb_comap_fst_prod_branch {β : Type*} [MeasurableSpace β]
    (μ₁ : Measure Bool) [IsFiniteMeasure μ₁] (μ₂ : Measure β) [IsProbabilityMeasure μ₂]
    {T₁ T₂ : Set β} (hT₁ : MeasurableSet T₁) (hT₂ : MeasurableSet T₂) :
    condSetProb (MeasurableSpace.comap Prod.fst inferInstance) (μ₁.prod μ₂)
      ((({true} : Set Bool) ×ˢ T₁) ∪ (({false} : Set Bool) ×ˢ T₂)) =ᵐ[μ₁.prod μ₂]
      fun ω ↦ if ω.1 then μ₂.real T₁ else μ₂.real T₂ := by
  have h1 : MeasurableSet (({true} : Set Bool) ×ˢ T₁) := (measurableSet_singleton true).prod hT₁
  have h2 : MeasurableSet (({false} : Set Bool) ×ˢ T₂) := (measurableSet_singleton false).prod hT₂
  have hdisj : Disjoint (({true} : Set Bool) ×ˢ T₁) (({false} : Set Bool) ×ˢ T₂) := by
    rw [Set.disjoint_left]; intro ω hω1 hω2
    simp only [Set.mem_prod, Set.mem_singleton_iff] at hω1 hω2
    have htf : true = false := hω1.1.symm.trans hω2.1
    cases htf
  filter_upwards [condSetProb_add_ae _ (μ₁.prod μ₂) h1 h2 hdisj,
    condSetProb_comap_fst_prod_singleton μ₁ μ₂ true hT₁,
    condSetProb_comap_fst_prod_singleton μ₁ μ₂ false hT₂] with ω hadd ht hf
  simp only [Pi.add_apply] at hadd
  rw [hadd, ht, hf]
  cases ω.1 <;> simp

/-- Non-trivial intended-domain witness for `theorem_4_2` on `Bool × (ℕ → Bool)` with strict
sub-$\sigma$-algebra `MeasurableSpace.comap Prod.fst inferInstance`, product Bernoulli measure with
parameters `1/2` and `1/3`, unconditionally dependent events `A n` whose conditional probability is
non-constant (`1/3` vs `2/3`), and non-$\mathcal{F}$-measurable rate witnesses `ψ` and `φ`. -/
theorem witness_theorem_4_2 :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let q : unitInterval := ⟨1 / 3, by norm_num⟩
    let μ_fst : Measure Bool := bernoulliMeasure true false p
    let μ_snd : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false q)
    let P : Measure (Bool × (ℕ → Bool)) := μ_fst.prod μ_snd
    let A : ℕ → Set (Bool × (ℕ → Bool)) :=
      fun n ↦ {ω | (ω.1 = true ∧ ω.2 n = true) ∨ (ω.1 = false ∧ ω.2 n = false)}
    let ψ : ℕ → Bool × (ℕ → Bool) → ℕ :=
      fun N ω ↦ if ω.1 then (if ω.2 0 then 3 * N else 3 * N + 1) else 2 * N
    let φ : ℕ → ℕ → Bool × (ℕ → Bool) → ℕ :=
      fun ℓ n ω ↦ max n ((if ω.2 0 then 2 else 3) * 2 ^ ℓ)
    IsProbabilityMeasure P ∧
      MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance <
        Prod.instMeasurableSpace ∧
      (∀ n, MeasurableSet (A n)) ∧
      ¬ IndepSet (A 0) (A 1) P ∧
      (∀ n, condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
        P (A n) =ᵐ[P] fun ω ↦ if ω.1 then (1 / 3 : ℝ) else 2 / 3) ∧
      (∀ N, Measurable (ψ N)) ∧
      (¬ Measurable[MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance]
        (ψ 1)) ∧
      (∀ ℓ n, Measurable (φ ℓ n)) ∧
      (¬ Measurable[MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance]
        (φ 1 1)) ∧
      (∀ N : ℕ, 1 ≤ N → ∀ᵐ ω ∂P, (N : ℝ) ≤ ∑ i ∈ Finset.Icc 1 (ψ N ω),
        condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
          P (A i) ω) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, n ≤ φ ℓ n ω ∧
        (∑ i ∈ Finset.Icc 1 (φ ℓ n ω), ∑ k ∈ Finset.Icc 1 (φ ℓ n ω),
          condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
            P (A i ∩ A k) ω) /
          (∑ k ∈ Finset.Icc 1 (φ ℓ n ω),
            condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
              P (A k) ω) ^ 2 ≤ 1 + (2 : ℝ)⁻¹ ^ ℓ) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ ℓ : ℕ, ∀ᵐ ω ∂P, 1 - (2 : ℝ)⁻¹ ^ ℓ ≤
        condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance) P
          {ω' | ∃ i ∈ Finset.Icc n (erdosRenyiIndex φ (max (ψ (2 * n) ω') (ℓ + 3)) ω'),
            ω' ∈ A i} ω) := by
  intro p q μ_fst μ_snd P A ψ φ
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have h_em : ∀ n (b : Bool), MeasurableSet ({x : ℕ → Bool | x n = b}) := fun n b ↦
    (measurableSet_singleton b).preimage (measurable_pi_apply n)
  have hA_eq : ∀ n, A n =
      (({true} : Set Bool) ×ˢ {x : ℕ → Bool | x n = true}) ∪
        (({false} : Set Bool) ×ˢ {x : ℕ → Bool | x n = false}) := fun n ↦ by
    ext ω; cases ω.1 <;> simp [A]
  have hA_m : ∀ n, MeasurableSet (A n) := fun n ↦ by
    rw [hA_eq n]
    exact ((measurableSet_singleton true).prod (h_em n true)).union
      ((measurableSet_singleton false).prod (h_em n false))
  have hℱ_le : MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance ≤
      Prod.instMeasurableSpace := measurable_fst.comap_le
  have hℱ_lt : MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance <
      Prod.instMeasurableSpace := by
    refine lt_of_le_of_ne hℱ_le fun heq ↦ ?_
    have h0 : MeasurableSet[MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool)
        inferInstance] (A 0) := heq.symm ▸ hA_m 0
    rcases h0 with ⟨B, _, hB⟩
    have ht1 : (true, fun _ : ℕ ↦ true) ∈ Prod.fst ⁻¹' B := by rw [hB]; simp [A]
    have ht2 : (true, fun _ : ℕ ↦ false) ∈ Prod.fst ⁻¹' B := ht1
    rw [hB] at ht2; simp [A] at ht2
  have h_snd_pair : ∀ i k (b : Bool), i ≠ k →
      μ_snd.real {x : ℕ → Bool | x i = b ∧ x k = b} =
        (if b then (1 / 3 : ℝ) else 2 / 3) ^ 2 := fun i k b hik ↦ by
    have hset : {x : ℕ → Bool | x i = b ∧ x k = b} =
        Set.pi (({i, k} : Finset ℕ) : Set ℕ) fun _ ↦ {b} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    rw [hset, measureReal_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton b,
      ENNReal.toReal_prod, Finset.prod_pair hik, ← measureReal_def, bernoulli_bool_real]
    cases b <;> norm_num [q]
  have h_ce_An : ∀ n,
      condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
        P (A n) =ᵐ[P] fun ω ↦ if ω.1 then (1 / 3 : ℝ) else 2 / 3 := fun n ↦ by
    rw [hA_eq n]
    filter_upwards [condSetProb_comap_fst_prod_branch μ_fst μ_snd (h_em n true) (h_em n false)]
      with ω hω
    rw [hω, infinitePi_bernoulli_eval_real q n true, infinitePi_bernoulli_eval_real q n false]
    norm_num [q]
  have h_ce_inter : ∀ i k, i ≠ k →
      condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
        P (A i ∩ A k) =ᵐ[P]
        fun ω ↦ (if ω.1 then (1 / 3 : ℝ) else 2 / 3) ^ 2 := fun i k hik ↦ by
    have hinter_eq : A i ∩ A k =
        (({true} : Set Bool) ×ˢ {x : ℕ → Bool | x i = true ∧ x k = true}) ∪
          (({false} : Set Bool) ×ˢ {x : ℕ → Bool | x i = false ∧ x k = false}) := by
      ext ω
      cases h1 : ω.1 <;> cases h2 : ω.2 i <;> cases h3 : ω.2 k <;> simp [A, h1, h2, h3]
    rw [hinter_eq]
    have hm1 : MeasurableSet ({x : ℕ → Bool | x i = true ∧ x k = true}) :=
      (h_em i true).inter (h_em k true)
    have hm2 : MeasurableSet ({x : ℕ → Bool | x i = false ∧ x k = false}) :=
      (h_em i false).inter (h_em k false)
    filter_upwards [condSetProb_comap_fst_prod_branch μ_fst μ_snd hm1 hm2] with ω hω
    rw [hω, h_snd_pair i k true hik, h_snd_pair i k false hik]
    cases ω.1 <;> simp
  have h_branch_meas : ∀ (T₁ T₂ : Set (ℕ → Bool)), MeasurableSet T₁ → MeasurableSet T₂ →
      P.real ((({true} : Set Bool) ×ˢ T₁) ∪ (({false} : Set Bool) ×ˢ T₂)) =
        (1 / 2 : ℝ) * μ_snd.real T₁ + (1 / 2 : ℝ) * μ_snd.real T₂ := fun T₁ T₂ hT₁ hT₂ ↦ by
    have hdisj : Disjoint (({true} : Set Bool) ×ˢ T₁) (({false} : Set Bool) ×ˢ T₂) := by
      rw [Set.disjoint_left]; intro ω h1 h2
      simp only [Set.mem_prod, Set.mem_singleton_iff] at h1 h2
      have htf : true = false := h1.1.symm.trans h2.1
      cases htf
    dsimp only [P]
    rw [measureReal_union hdisj ((measurableSet_singleton false).prod hT₂)
        (measure_ne_top (μ_fst.prod μ_snd) _) (measure_ne_top (μ_fst.prod μ_snd) _)]
    simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    rw [← measureReal_def, ← measureReal_def, ← measureReal_def, ← measureReal_def,
      bernoulli_bool_real p true, bernoulli_bool_real p false]
    norm_num [p]
  have h_not_ind : ¬ IndepSet (A 0) (A 1) P := fun hind ↦ by
    have hre := congrArg ENNReal.toReal ((IndepSet_iff _ _ P).mp hind (A 0) (A 1)
      (MeasurableSpace.measurableSet_generateFrom rfl)
      (MeasurableSpace.measurableSet_generateFrom rfl))
    have hP0 : P.real (A 0) = 1 / 2 := by
      rw [hA_eq 0, h_branch_meas _ _ (h_em 0 true) (h_em 0 false),
        infinitePi_bernoulli_eval_real q 0 true, infinitePi_bernoulli_eval_real q 0 false]
      norm_num [q]
    have hP1 : P.real (A 1) = 1 / 2 := by
      rw [hA_eq 1, h_branch_meas _ _ (h_em 1 true) (h_em 1 false),
        infinitePi_bernoulli_eval_real q 1 true, infinitePi_bernoulli_eval_real q 1 false]
      norm_num [q]
    have hP01 : P.real (A 0 ∩ A 1) = 5 / 18 := by
      have hinter : A 0 ∩ A 1 =
          (({true} : Set Bool) ×ˢ {x : ℕ → Bool | x 0 = true ∧ x 1 = true}) ∪
            (({false} : Set Bool) ×ˢ {x : ℕ → Bool | x 0 = false ∧ x 1 = false}) := by
        ext ω
        cases h1 : ω.1 <;> cases h2 : ω.2 0 <;> cases h3 : ω.2 1 <;> simp [A, h1, h2, h3]
      have hm1 : MeasurableSet {x : ℕ → Bool | x 0 = true ∧ x 1 = true} :=
        (h_em 0 true).inter (h_em 1 true)
      have hm2 : MeasurableSet {x : ℕ → Bool | x 0 = false ∧ x 1 = false} :=
        (h_em 0 false).inter (h_em 1 false)
      rw [hinter, h_branch_meas _ _ hm1 hm2,
        h_snd_pair 0 1 true (by decide), h_snd_pair 0 1 false (by decide)]
      norm_num
    rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def,
      hP01, hP0, hP1] at hre
    norm_num at hre
  have hψ_meas : ∀ N, Measurable (ψ N) := fun N ↦
    Measurable.ite (measurable_fst (measurableSet_singleton true))
      (Measurable.ite (measurable_snd (h_em 0 true)) measurable_const measurable_const)
      measurable_const
  have hφ_meas : ∀ ℓ n, Measurable (φ ℓ n) := fun ℓ n ↦
    measurable_const.max
      ((Measurable.ite (measurable_snd (h_em 0 true)) measurable_const measurable_const).mul
        measurable_const)
  have hψ_not_ℱ :
      ¬ Measurable[MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance]
        (ψ 1) := fun hm ↦ by
    rcases hm (measurableSet_singleton 3) with ⟨B, _, hB⟩
    have h1 : (true, fun _ : ℕ ↦ true) ∈ Prod.fst ⁻¹' B := by rw [hB]; simp [ψ]
    have h2 : (true, fun _ : ℕ ↦ false) ∈ Prod.fst ⁻¹' B := h1
    rw [hB] at h2; simp [ψ] at h2
  have hφ_not_ℱ :
      ¬ Measurable[MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance]
        (φ 1 1) := fun hm ↦ by
    rcases hm (measurableSet_singleton 4) with ⟨B, _, hB⟩
    have h1 : (true, fun _ : ℕ ↦ true) ∈ Prod.fst ⁻¹' B := by rw [hB]; simp [φ]
    have h2 : (true, fun _ : ℕ ↦ false) ∈ Prod.fst ⁻¹' B := h1
    rw [hB] at h2; simp [φ] at h2
  have h_all_An : ∀ᵐ ω ∂P, ∀ i,
      condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
        P (A i) ω = if ω.1 then (1 / 3 : ℝ) else 2 / 3 :=
    ae_all_iff.mpr h_ce_An
  have h_all_inter : ∀ᵐ ω ∂P, ∀ i k, i ≠ k →
      condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
        P (A i ∩ A k) ω = (if ω.1 then (1 / 3 : ℝ) else 2 / 3) ^ 2 :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ by
      by_cases hik : i ≠ k
      · filter_upwards [h_ce_inter i k hik] with ω hω _ using hω
      · exact Eventually.of_forall fun _ h ↦ (hik h).elim
  have hψ_hyp : ∀ N : ℕ, 1 ≤ N → ∀ᵐ ω ∂P, (N : ℝ) ≤ ∑ i ∈ Finset.Icc 1 (ψ N ω),
      condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
        P (A i) ω := fun N _ ↦ by
    filter_upwards [h_all_An] with ω hAn
    rw [Finset.sum_congr rfl fun i _ ↦ hAn i, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul]
    cases h1 : ω.1 <;> cases h2 : ω.2 0 <;> simp only [ψ, h1, h2, ↓reduceIte,
      Bool.false_eq_true] <;> push_cast <;> linarith
  have hφ_hyp : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, n ≤ φ ℓ n ω ∧
      (∑ i ∈ Finset.Icc 1 (φ ℓ n ω), ∑ k ∈ Finset.Icc 1 (φ ℓ n ω),
        condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
          P (A i ∩ A k) ω) /
        (∑ k ∈ Finset.Icc 1 (φ ℓ n ω),
          condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
            P (A k) ω) ^ 2 ≤ 1 + (2 : ℝ)⁻¹ ^ ℓ :=
    fun ℓ _ n _ ↦ by
      filter_upwards [h_all_An, h_all_inter] with ω hAn hAik
      refine ⟨le_max_left _ _, ?_⟩
      let M : ℕ := φ ℓ n ω
      let c : ℝ := if ω.1 then 1 / 3 else 2 / 3
      have hc_pos : 0 < c := by dsimp [c]; split_ifs <;> norm_num
      have hM_ge : 2 * 2 ^ ℓ ≤ M := by
        refine le_trans ?_ (le_max_right n _)
        by_cases h2 : ω.2 0 = true
        · simp [h2]
        · simp only [h2]; gcongr; norm_num
      have hM_pos : (0 : ℝ) < M := by
        have h1 : 1 ≤ M := le_trans (by have : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow; omega) hM_ge
        exact_mod_cast h1
      have hS_eq : ∑ k ∈ Finset.Icc 1 M,
          condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
            P (A k) ω = (M : ℝ) * c := by
        rw [Finset.sum_congr rfl fun k _ ↦ hAn k, Finset.sum_const, Nat.card_Icc,
          Nat.add_sub_cancel, nsmul_eq_mul]
      have hV_eq : ∑ i ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M,
          condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
            P (A i ∩ A k) ω = (M : ℝ) ^ 2 * c ^ 2 + (M : ℝ) * (c - c ^ 2) := by
        have hterm : ∀ i ∈ Finset.Icc 1 M, ∀ k ∈ Finset.Icc 1 M,
            condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
              P (A i ∩ A k) ω = c ^ 2 + if i = k then c - c ^ 2 else 0 := by
          intro i _ k _
          by_cases hik : i = k
          · subst hik; rw [Set.inter_self, hAn i]; simp [c]
          · rw [hAik i k hik]; simp [hik, c]
        rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun k hk ↦ hterm i hi k hk]
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_eq_mul]
        have hdiag : ∑ i ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M,
            (if i = k then c - c ^ 2 else 0) = (M : ℝ) * (c - c ^ 2) := by
          have h1 : ∀ i ∈ Finset.Icc 1 M,
              ∑ k ∈ Finset.Icc 1 M, (if i = k then c - c ^ 2 else 0) = c - c ^ 2 :=
            fun i hi ↦ by simp [hi]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul]
        rw [hdiag]
        ring
      rw [hS_eq, hV_eq]
      have h_id : ((M : ℝ) ^ 2 * c ^ 2 + (M : ℝ) * (c - c ^ 2)) / ((M : ℝ) * c) ^ 2 =
          1 + (1 - c) / ((M : ℝ) * c) := by
        field_simp [hM_pos.ne', hc_pos.ne']
      rw [h_id]
      have h_rem_le : (1 - c) / ((M : ℝ) * c) ≤ (2 : ℝ)⁻¹ ^ ℓ := by
        have hc_ratio : 1 - c ≤ 2 * c := by
          dsimp [c]; split_ifs <;> norm_num
        have hM_real : (2 : ℝ) * (2 : ℝ) ^ ℓ ≤ (M : ℝ) := by exact_mod_cast hM_ge
        calc (1 - c) / ((M : ℝ) * c)
            ≤ (2 * c) / ((M : ℝ) * c) := div_le_div_of_nonneg_right hc_ratio (by positivity)
          _ = 2 / (M : ℝ) := by field_simp [hc_pos.ne', hM_pos.ne']
          _ ≤ 2 / ((2 : ℝ) * (2 : ℝ) ^ ℓ) := div_le_div_of_nonneg_left (by positivity)
              (by positivity) hM_real
          _ = (2 : ℝ)⁻¹ ^ ℓ := by
              rw [inv_pow]; field_simp
      linarith
  have h_concl : ∀ n ≥ 1, ∀ ℓ : ℕ, ∀ᵐ ω ∂P, 1 - (2 : ℝ)⁻¹ ^ ℓ ≤
      condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance) P
        {ω' | ∃ i ∈ Finset.Icc n (erdosRenyiIndex φ (max (ψ (2 * n) ω') (ℓ + 3)) ω'),
          ω' ∈ A i} ω :=
    fun n hn ℓ ↦ theorem_4_2 hℱ_le hA_m hψ_meas hψ_hyp hφ_meas hφ_hyp n hn ℓ
  exact ⟨hP_prob, hℱ_lt, hA_m, h_not_ind, h_ce_An, hψ_meas, hψ_not_ℱ, hφ_meas, hφ_not_ℱ,
    hψ_hyp, hφ_hyp, h_concl⟩

end Witness42

end Papers.arxiv_2211_15964

end
