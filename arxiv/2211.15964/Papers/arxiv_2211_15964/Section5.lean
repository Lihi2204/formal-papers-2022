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
# Quantitative Conditional Kochen–Stone Theorem (Section 5)

Formalization of Section 5 of B. L. S. Prakasa Rao,
*Remarks on some conditional generalized Borel-Cantelli lemmas* (arXiv:2211.15964),
with the repaired conditional quantifier order placing `∃ n > m` inside the almost-sure event
`∀ᵐ ω ∂P`:

- Conditional limsup characterization in `EReal` and bounded/cobounded `ℝ` forms
  (`lemma_5_1_repaired_ereal`, `lemma_5_1_repaired_real`).
- Repaired conditional Kochen–Stone tail bound (`lemma_5_2_repaired`), restoring `| ℱ` on the
  left-hand conditional union probability and moving `∃ n > m` inside `∀ᵐ ω ∂P`.
- Conditional Chung–Erdős inequality (`lemma_5_3_prod`, `lemma_5_3_repaired`), aligning the
  correlation-ratio horizon index with the union horizon `n` and adding a positive-denominator
  guard in ratio form.
- Quantitative conditional Kochen–Stone theorem (`theorem_5_4_repaired_tail`,
  `theorem_5_4_repaired`) deduced from
  `ProbabilityTheory.ae_exists_condSetProb_biUnion_add_ge_ratio` for arbitrary divergence
  witnesses `φ : ℕ → Ω → ℕ`, thresholds `m ℓ : ℕ`, and `g : ℕ → ℕ`.
- Non-trivial intended-domain witness `witness_theorem_5_4_repaired` on `Bool × (ℕ → Bool)` with
  strict sub-$\sigma$-algebra `MeasurableSpace.comap Prod.fst inferInstance`.

## Main declarations

- `Papers.arxiv_2211_15964.lemma_5_1_repaired_ereal`
- `Papers.arxiv_2211_15964.lemma_5_1_repaired_real`
- `Papers.arxiv_2211_15964.lemma_5_2_repaired`
- `Papers.arxiv_2211_15964.lemma_5_3_prod`
- `Papers.arxiv_2211_15964.lemma_5_3_repaired`
- `Papers.arxiv_2211_15964.theorem_5_4_repaired_tail`
- `Papers.arxiv_2211_15964.theorem_5_4_repaired`
- `Papers.arxiv_2211_15964.witness_theorem_5_4_repaired`

## Source correspondence

- `main.tex`, Section 5 (lines 479–518):
  - Lemma 5.1 (lines 483–491): `lemma_5_1_repaired_ereal`, `lemma_5_1_repaired_real`.
  - Lemma 5.2 (lines 495–499): `lemma_5_2_repaired`.
  - Lemma 5.3 (lines 501–505): `lemma_5_3_prod`, `lemma_5_3_repaired`.
  - Theorem 5.4 (lines 511–517): `theorem_5_4_repaired_tail`, `theorem_5_4_repaired`,
    `witness_theorem_5_4_repaired`.

## Formalization Notes

In `main.tex` (arXiv:2211.15964):
1. Lemma 5.1, Lemma 5.2, and Theorem 5.4 place `∃ n > m` outside the almost-sure quantifier;
   the repaired statements here place `∃ n > m` inside `∀ᵐ ω ∂P`.
2. Lemma 5.2 omits `| \mathcal{F}` on `P(\cup_{i=m+1}^n A_i)`; `lemma_5_2_repaired` restores
   `condSetProb ℱ P`.
3. Lemma 5.3 writes index `j` on the right-hand ratio while the left-hand union has horizon `n`;
   `lemma_5_3_prod` and `lemma_5_3_repaired` align both sides to `n`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace Papers.arxiv_2211_15964

section IndexShiftHelpers

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), Finset.sum_range_succ, ih]

private lemma biUnion_Icc_succ_eq_biUnion_Ico {Ω : Type*} (A : ℕ → Set Ω) (m n : ℕ) :
    (⋃ i ∈ Finset.Icc (m + 1) n, A i) = ⋃ k ∈ Finset.Ico m n, A (k + 1) := by
  ext ω
  simp only [Set.mem_iUnion, Finset.mem_Icc, Finset.mem_Ico]
  refine ⟨fun ⟨i, hi, hAi⟩ ↦ ⟨i - 1, by omega, ?_⟩, fun ⟨k, hk, hAk⟩ ↦ ⟨k + 1, by omega, hAk⟩⟩
  rwa [Nat.sub_add_cancel (by omega)]

end IndexShiftHelpers

section Lemma51

private lemma limsup_coe_ereal_le_coe_iff {a : ℕ → ℝ}
    (hbdd : IsBoundedUnder (· ≤ ·) atTop a) (hcobdd : IsCoboundedUnder (· ≤ ·) atTop a)
    (L : ℝ) :
    limsup (fun n ↦ (a (n + 1) : EReal)) atTop ≤ (L : EReal) ↔
      limsup (fun n ↦ a (n + 1)) atTop ≤ L := by
  have hbdd' : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ a (n + 1)) := by
    rcases hbdd with ⟨B, hB⟩
    refine ⟨B, eventually_map.mpr ?_⟩
    rw [eventually_map, eventually_atTop] at hB
    rw [eventually_atTop]
    rcases hB with ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ hN (n + 1) (by omega)⟩
  have hcobdd' : IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ a (n + 1)) := by
    rcases hcobdd with ⟨b, hb⟩
    refine ⟨b, fun x hx ↦ hb x ?_⟩
    rw [eventually_map, eventually_atTop] at hx
    rcases hx with ⟨N, hN⟩
    rw [eventually_map, eventually_atTop]
    refine ⟨N + 1, fun m hm ↦ ?_⟩
    have hm' : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
    simpa only [hm'] using hN (m - 1) (by omega)
  constructor
  · intro hle
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt : limsup (fun n ↦ (a (n + 1) : EReal)) atTop < ((L + ε : ℝ) : EReal) :=
      hle.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    have hev : ∀ᶠ n in atTop, a (n + 1) ≤ L + ε := by
      filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
      exact (EReal.coe_lt_coe_iff.mp hn).le
    exact Filter.limsup_le_of_le hcobdd' hev
  · intro hle
    have h_eps : ∀ ε : ℝ, 0 < ε →
        limsup (fun n ↦ (a (n + 1) : EReal)) atTop ≤ ((L + ε : ℝ) : EReal) := by
      intro ε hε
      have hev : ∀ᶠ n in atTop, (a (n + 1) : EReal) ≤ ((L + ε : ℝ) : EReal) := by
        filter_upwards [eventually_lt_of_limsup_lt (hle.trans_lt (by linarith : L < L + ε)) hbdd']
          with n hn
        exact EReal.coe_le_coe_iff.mpr hn.le
      exact Filter.limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun _ ↦ bot_le) hev
    cases hx : limsup (fun n ↦ (a (n + 1) : EReal)) atTop using EReal.rec with
    | bot => simp
    | top =>
      have hbad := h_eps 1 zero_lt_one
      rw [hx] at hbad
      exact (not_le_of_gt (EReal.coe_lt_top (L + 1)) hbad).elim
    | coe r =>
      exact EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦ by
        have h1 := h_eps ε hε
        rw [hx] at h1
        exact EReal.coe_le_coe_iff.mp h1)

/-- Conditional limsup characterization in `EReal` on any finite measure space with `ℱ ≤ mΩ`,
with the existential horizon index `n > m` placed inside the almost-sure quantifier `∀ᵐ ω ∂P`. -/
theorem lemma_5_1_repaired_ereal {Ω : Type*} {ℱ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hℱ : ℱ ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P] (a : ℕ → ℝ)
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) :
    (∀ᵐ ω ∂P, limsup (fun n ↦ (a (n + 1) : EReal)) atTop ≤
      (condSetProb ℱ P (limsup A atTop) ω : EReal)) ↔
    ∀ m ≥ 1, ∀ ℓ ≥ 1, ∀ᵐ ω ∂P, ∃ n > m, ∀ j > n,
      a j ≤ condSetProb ℱ P (⋃ i ∈ Finset.Icc (m + 1) n, A i) ω + (2 : ℝ)⁻¹ ^ ℓ := by
  let T : ℕ → Set Ω := fun m ↦ ⋃ k ≥ m + 1, A k
  let U : ℕ → ℕ → Set Ω := fun m n ↦ ⋃ i ∈ Finset.Icc (m + 1) n, A i
  have hT_meas : ∀ m, MeasurableSet (T m) := fun m ↦
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun (_ : k ≥ m + 1) ↦ hA k
  have hU_meas : ∀ m n, MeasurableSet (U m n) := fun m n ↦
    Finset.measurableSet_biUnion _ fun i _ ↦ hA i
  have hT_inter : (⋂ m : ℕ, T m) = limsup A atTop := by
    ext ω
    simp only [T, Set.mem_iInter, Set.mem_iUnion, mem_limsup_iff_frequently_mem,
      Filter.frequently_atTop]
    exact ⟨fun h N ↦ let ⟨k, hk, hAk⟩ := h N; ⟨k, by omega, hAk⟩,
      fun h m ↦ let ⟨k, hk, hAk⟩ := h (m + 1); ⟨k, hk, hAk⟩⟩
  have hU_union : ∀ m : ℕ, (⋃ n : ℕ, U m n) = T m := fun m ↦ by
    ext ω
    simp only [U, T, Set.mem_iUnion, Finset.mem_Icc]
    exact ⟨fun ⟨_, i, ⟨hmi, _⟩, hAi⟩ ↦ ⟨i, hmi, hAi⟩,
      fun ⟨k, hmk, hAk⟩ ↦ ⟨k, k, ⟨hmk, le_rfl⟩, hAk⟩⟩
  have hT_lim := ae_tendsto_condSetProb_iInter_of_antitone P hℱ hT_meas
    fun _ _ hmn ↦ Set.iUnion₂_mono' fun k hk ↦ ⟨k, by omega, Subset.rfl⟩
  rw [hT_inter] at hT_lim
  have hU_lim : ∀ᵐ ω ∂P, ∀ m : ℕ,
      Tendsto (fun n ↦ condSetProb ℱ P (U m n) ω) atTop (𝓝 (condSetProb ℱ P (T m) ω)) :=
    ae_all_iff.mpr fun m ↦ by
      have h := ae_tendsto_condSetProb_iUnion_of_monotone P hℱ (hU_meas m)
        fun _ _ hnn ↦ Set.biUnion_subset_biUnion_left (Finset.Icc_subset_Icc_right hnn)
      rwa [hU_union m] at h
  have hL_le_T : ∀ᵐ ω ∂P, ∀ m : ℕ,
      condSetProb ℱ P (limsup A atTop) ω ≤ condSetProb ℱ P (T m) ω :=
    ae_all_iff.mpr fun m ↦ condSetProb_mono_ae ℱ P
      (hT_inter ▸ MeasurableSet.iInter hT_meas) (hT_meas m)
      (hT_inter ▸ Set.iInter_subset T m)
  have hU_le_T : ∀ᵐ ω ∂P, ∀ m n : ℕ,
      condSetProb ℱ P (U m n) ω ≤ condSetProb ℱ P (T m) ω :=
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦
      condSetProb_mono_ae ℱ P (hU_meas m n) (hT_meas m)
        (hU_union m ▸ Set.subset_iUnion (U m) n)
  constructor
  · intro h_lhs m hm ℓ hℓ
    filter_upwards [h_lhs, hL_le_T, hU_lim] with ω hω_lim hω_le hω_Ulim
    let ε : ℝ := (2 : ℝ)⁻¹ ^ ℓ
    have hε_pos : 0 < ε := by positivity
    let L : ℝ := condSetProb ℱ P (limsup A atTop) ω
    have hlt : limsup (fun n ↦ (a (n + 1) : EReal)) atTop < ((L + ε / 2 : ℝ) : EReal) :=
      hω_lim.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    have hev_a : ∀ᶠ k in atTop, (a (k + 1) : EReal) < ((L + ε / 2 : ℝ) : EReal) :=
      eventually_lt_of_limsup_lt hlt
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_a
    have hev_U : ∀ᶠ n in atTop,
        condSetProb ℱ P (T m) ω - ε / 2 < condSetProb ℱ P (U m n) ω :=
      (hω_Ulim m).eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hev_U
    let n : ℕ := max (m + 1) (max N₁ N₂)
    refine ⟨n, by omega, fun j hj ↦ ?_⟩
    have hjN₁ : N₁ ≤ j - 1 := by omega
    have ha_lt : a j < L + ε / 2 := by
      have h1 := EReal.coe_lt_coe_iff.mp (hN₁ (j - 1) hjN₁)
      rwa [Nat.sub_add_cancel (by omega)] at h1
    have hU_gt : condSetProb ℱ P (T m) ω - ε / 2 < condSetProb ℱ P (U m n) ω :=
      hN₂ n ((le_max_right _ _).trans (le_max_right _ _))
    have hLT := hω_le m
    dsimp only [L, ε] at ha_lt
    dsimp only [U, ε] at hU_gt
    linarith
  · intro h_rhs
    have hall : ∀ᵐ ω ∂P, ∀ m ℓ : ℕ, 1 ≤ m → 1 ≤ ℓ → ∃ n > m, ∀ j > n,
        a j ≤ condSetProb ℱ P (U m n) ω + (2 : ℝ)⁻¹ ^ ℓ :=
      ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun ℓ ↦ by
        by_cases hm : 1 ≤ m
        · by_cases hℓ : 1 ≤ ℓ
          · filter_upwards [h_rhs m hm ℓ hℓ] with ω hω _ _ using hω
          · exact Eventually.of_forall fun _ _ h ↦ (hℓ h).elim
        · exact Eventually.of_forall fun _ h ↦ (hm h).elim
    filter_upwards [hall, hT_lim, hU_le_T] with ω hω hT_ω hU_ω
    let L : ℝ := condSetProb ℱ P (limsup A atTop) ω
    have h_eps : ∀ δ : ℝ, 0 < δ →
        limsup (fun n ↦ (a (n + 1) : EReal)) atTop ≤ ((L + δ : ℝ) : EReal) := by
      intro δ hδ
      obtain ⟨ℓ₀, hℓ₀⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < δ / 2)
        (by norm_num : (2 : ℝ)⁻¹ < 1)
      let ℓ : ℕ := max 1 ℓ₀
      have hℓ_ge : 1 ≤ ℓ := le_max_left 1 ℓ₀
      have hpow_le : (2 : ℝ)⁻¹ ^ ℓ < δ / 2 :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right 1 ℓ₀)).trans_lt hℓ₀
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        (hT_ω.eventually (Iio_mem_nhds (by linarith : L < L + δ / 2)))
      let m : ℕ := max 1 M
      have hm_ge : 1 ≤ m := le_max_left 1 M
      have hTm_lt : condSetProb ℱ P (T m) ω < L + δ / 2 := hM m (le_max_right 1 M)
      obtain ⟨n, _, hn⟩ := hω m ℓ hm_ge hℓ_ge
      have hev : ∀ᶠ k in atTop, (a (k + 1) : EReal) ≤ ((L + δ : ℝ) : EReal) := by
        refine eventually_atTop.mpr ⟨n, fun k hk ↦ EReal.coe_le_coe_iff.mpr ?_⟩
        have h1 := hn (k + 1) (by omega)
        have h2 := hU_ω m n
        linarith
      exact Filter.limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun _ ↦ bot_le) hev
    cases hx : limsup (fun n ↦ (a (n + 1) : EReal)) atTop using EReal.rec with
    | bot => simp
    | top =>
      have hbad := h_eps 1 zero_lt_one
      rw [hx] at hbad
      exact (not_le_of_gt (EReal.coe_lt_top (L + 1)) hbad).elim
    | coe r =>
      exact EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun δ hδ ↦ by
        have h1 := h_eps δ hδ
        rw [hx] at h1
        exact EReal.coe_le_coe_iff.mp h1)

/-- Conditional limsup characterization in `ℝ` under boundedness above and coboundedness of `a`
along `atTop`, on any finite measure space with `ℱ ≤ mΩ`. -/
theorem lemma_5_1_repaired_real {Ω : Type*} {ℱ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hℱ : ℱ ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P] {a : ℕ → ℝ}
    (hbdd : IsBoundedUnder (· ≤ ·) atTop a) (hcobdd : IsCoboundedUnder (· ≤ ·) atTop a)
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) :
    (∀ᵐ ω ∂P, limsup (fun n ↦ a (n + 1)) atTop ≤ condSetProb ℱ P (limsup A atTop) ω) ↔
    ∀ m ≥ 1, ∀ ℓ ≥ 1, ∀ᵐ ω ∂P, ∃ n > m, ∀ j > n,
      a j ≤ condSetProb ℱ P (⋃ i ∈ Finset.Icc (m + 1) n, A i) ω + (2 : ℝ)⁻¹ ^ ℓ := by
  have hcongr : (∀ᵐ ω ∂P, limsup (fun n ↦ a (n + 1)) atTop ≤
        condSetProb ℱ P (limsup A atTop) ω) ↔
      (∀ᵐ ω ∂P, limsup (fun n ↦ (a (n + 1) : EReal)) atTop ≤
        (condSetProb ℱ P (limsup A atTop) ω : EReal)) := by
    simp_rw [limsup_coe_ereal_le_coe_iff hbdd hcobdd]
  exact hcongr.trans (lemma_5_1_repaired_ereal hℱ a hA)

end Lemma51

section Lemma52And53

/-- Repaired conditional Kochen–Stone tail inequality on any finite measure space with `ℱ ≤ mΩ`:
restores the conditioning `| ℱ` on the finite union and places `∃ n > m` inside `∀ᵐ ω ∂P`,
holding for all `m ℓ : ℕ`. -/
theorem lemma_5_2_repaired {Ω : Type*} {ℱ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hℱ : ℱ ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P] {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet (A n))
    (hdiv : ∀ᵐ ω ∂P,
      Tendsto (fun N ↦ ∑ i ∈ Finset.Icc 1 N, condSetProb ℱ P (A i) ω) atTop atTop)
    (m ℓ : ℕ) :
    ∀ᵐ ω ∂P, ∃ n > m, ∀ j > n,
      (∑ k ∈ Finset.Icc 1 j, condSetProb ℱ P (A k) ω) ^ 2 /
        (∑ i ∈ Finset.Icc 1 j, ∑ k ∈ Finset.Icc 1 j, condSetProb ℱ P (A i ∩ A k) ω) ≤
      condSetProb ℱ P (⋃ i ∈ Finset.Icc (m + 1) n, A i) ω + (2 : ℝ)⁻¹ ^ ℓ := by
  let S : ℕ → Ω → ℝ := fun N ω ↦ ∑ k ∈ Finset.Icc 1 N, condSetProb ℱ P (A k) ω
  let V : ℕ → Ω → ℝ := fun N ω ↦
    ∑ i ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, condSetProb ℱ P (A i ∩ A k) ω
  let U : ℕ → Set Ω := fun n ↦ ⋃ i ∈ Finset.Icc (m + 1) n, A i
  let Uinf : Set Ω := ⋃ i ≥ m + 1, A i
  have hU_m : ∀ n, MeasurableSet (U n) := fun n ↦ Finset.measurableSet_biUnion _ fun i _ ↦ hA i
  have hUinf_m : MeasurableSet Uinf :=
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun (_ : k ≥ m + 1) ↦ hA k
  have h_Ulim := ae_tendsto_condSetProb_iUnion_of_monotone P hℱ hU_m
    fun _ _ hab ↦ Set.biUnion_subset_biUnion_left (Finset.Icc_subset_Icc_right hab)
  rw [show (⋃ n, U n) = Uinf by
    ext ω; simp only [U, Uinf, Set.mem_iUnion, Finset.mem_Icc]
    exact ⟨fun ⟨_, i, ⟨hmi, _⟩, hi⟩ ↦ ⟨i, hmi, hi⟩,
      fun ⟨i, hmi, hi⟩ ↦ ⟨i, i, ⟨hmi, le_rfl⟩, hi⟩⟩] at h_Ulim
  have h_ce_tail : ∀ᵐ ω ∂P, ∀ j : ℕ,
      (∑ k ∈ Finset.Icc (m + 1) j, condSetProb ℱ P (A k) ω) ^ 2 ≤
        condSetProb ℱ P (U j) ω *
          ∑ i ∈ Finset.Icc (m + 1) j, ∑ k ∈ Finset.Icc (m + 1) j,
            condSetProb ℱ P (A i ∩ A k) ω :=
    ae_all_iff.mpr fun j ↦ (sq_sum_condSetProb_le_condSetProb_biUnion_mul_ae (m := ℱ) (μ := P)
      (Finset.Icc (m + 1) j) fun k _ ↦ hA k).mono fun ω hω ↦ by
        simp only [Pi.pow_apply, Pi.mul_apply, Finset.sum_apply] at hω; exact hω
  have h_cs_pref : ∀ᵐ ω ∂P, ∀ j : ℕ, S j ω ^ 2 ≤ V j ω :=
    ae_all_iff.mpr fun j ↦ (sq_sum_condSetProb_le_sum_inter_ae (m := ℱ) (μ := P)
      (Finset.Icc 1 j) fun k _ ↦ hA k).mono fun ω hω ↦ by
        simp only [Pi.pow_apply, Finset.sum_apply] at hω; exact hω
  filter_upwards [hdiv, h_Ulim,
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ condSetProb_nonneg_ae ℱ P (A i ∩ A k),
    ae_all_iff.mpr fun k ↦ condSetProb_nonneg_ae ℱ P (A k),
    ae_all_iff.mpr fun j ↦ condSetProb_mono_ae ℱ P (hU_m j) hUinf_m (Set.iUnion₂_subset fun k hk ↦
      Set.subset_iUnion₂ (s := fun n (_ : m + 1 ≤ n) ↦ A n) k (Finset.mem_Icc.mp hk).1),
    h_ce_tail, h_cs_pref, condSetProb_nonneg_ae ℱ P Uinf]
    with ω hω_div hω_Ulim hω_nn hω_Snn hω_mono hω_tail hω_cs hω_Unn
  let ε : ℝ := (2 : ℝ)⁻¹ ^ (ℓ + 1)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hω_Ulim ε hε_pos
  have h_err_lim : Tendsto (fun j ↦ 1 - (1 - S m ω / S j ω) ^ 2) atTop (𝓝 0) := by
    dsimp only [S]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := ∑ k ∈ Finset.Icc 1 m, condSetProb ℱ P (A k) ω)).div_atTop
        hω_div))).pow 2)
  obtain ⟨N₀, hN₀⟩ := (hω_div.eventually_gt_atTop (max 0 (S m ω))).exists_forall_of_atTop
  obtain ⟨N₁, hN₁⟩ := (h_err_lim.eventually_le_const hε_pos).exists_forall_of_atTop
  let n : ℕ := max (m + 1) (max N₀ (max N₁ N₂))
  refine ⟨n, lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _), fun j hj ↦ ?_⟩
  have hnj : n ≤ j := hj.le
  have hmj : m ≤ j := (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) ((le_max_left _ _).trans hnj)).le
  have hSj_gt := hN₀ j (((le_max_left _ _).trans (le_max_right _ _)).trans hnj)
  have hSj_pos : 0 < S j ω := (le_max_left 0 _).trans_lt hSj_gt
  have hVj_pos : 0 < V j ω := (sq_pos_of_pos hSj_pos).trans_le (hω_cs j)
  have h_split : S j ω - S m ω = ∑ k ∈ Finset.Icc (m + 1) j, condSetProb ℱ P (A k) ω := by
    dsimp only [S]
    rw [sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range,
      ← Finset.sum_range_add_sum_Ico (fun k ↦ condSetProb ℱ P (A (k + 1)) ω) hmj,
      add_sub_cancel_left]
    have hIco : ∑ k ∈ Finset.Ico m j, condSetProb ℱ P (A (k + 1)) ω =
        ∑ k ∈ Finset.Icc (m + 1) j, condSetProb ℱ P (A k) ω := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - 1, ?_, by rw [Finset.mem_Icc] at hk; omega⟩) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_Ico]; omega
    exact hIco
  have h_sub : Finset.Icc (m + 1) j ⊆ Finset.Icc 1 j := fun k hk ↦ by
    simp only [Finset.mem_Icc] at hk ⊢; omega
  have hV_tail_le : (∑ i ∈ Finset.Icc (m + 1) j, ∑ k ∈ Finset.Icc (m + 1) j,
      condSetProb ℱ P (A i ∩ A k) ω) ≤ V j ω :=
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg h_sub
      fun k _ _ ↦ hω_nn i k).trans (Finset.sum_le_sum_of_subset_of_nonneg h_sub
        fun i _ _ ↦ Finset.sum_nonneg fun k _ ↦ hω_nn i k)
  have h_fac_le : (1 - S m ω / S j ω) ^ 2 * (S j ω ^ 2 / V j ω) ≤ condSetProb ℱ P Uinf ω := by
    rw [show (1 - S m ω / S j ω) ^ 2 * (S j ω ^ 2 / V j ω) = (S j ω - S m ω) ^ 2 / V j ω by
      field_simp [hSj_pos.ne', hVj_pos.ne'], div_le_iff₀ hVj_pos]
    calc (S j ω - S m ω) ^ 2
        = (∑ k ∈ Finset.Icc (m + 1) j, condSetProb ℱ P (A k) ω) ^ 2 := by rw [h_split]
      _ ≤ condSetProb ℱ P (U j) ω * ∑ i ∈ Finset.Icc (m + 1) j,
            ∑ k ∈ Finset.Icc (m + 1) j, condSetProb ℱ P (A i ∩ A k) ω := hω_tail j
      _ ≤ condSetProb ℱ P Uinf ω * V j ω := mul_le_mul (hω_mono j) hV_tail_le
            (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hω_nn i k) hω_Unn
  have h_Uinf_le : condSetProb ℱ P Uinf ω ≤ condSetProb ℱ P (U n) ω + ε := by
    have hd := hN₂ n (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    rw [Real.dist_eq] at hd
    linarith [abs_sub_le_iff.mp hd.le]
  have h_err :=
    hN₁ j ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hnj)
  have h_err_nn : 0 ≤ 1 - (1 - S m ω / S j ω) ^ 2 := by
    have h0 : 0 ≤ S m ω / S j ω := div_nonneg (Finset.sum_nonneg fun k _ ↦ hω_Snn k) hSj_pos.le
    have hlt1 : S m ω / S j ω ≤ 1 := (div_le_one hSj_pos).mpr ((le_max_right 0 _).trans hSj_gt.le)
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left ((div_le_one hVj_pos).mpr (hω_cs j)) h_err_nn
  have hε_add : ε + ε = (2 : ℝ)⁻¹ ^ ℓ := by dsimp only [ε]; rw [pow_succ']; ring
  change S j ω ^ 2 / V j ω ≤ condSetProb ℱ P (U n) ω + (2 : ℝ)⁻¹ ^ ℓ
  linarith

/-- Conditional finite Chung–Erdős inequality in product form on `Finset.Icc 1 n` for any finite
measure space. -/
theorem lemma_5_3_prod {Ω : Type*} {ℱ : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (n : ℕ) {A : ℕ → Set Ω}
    (hA : ∀ k ∈ Finset.Icc 1 n, MeasurableSet (A k)) :
    (∑ k ∈ Finset.Icc 1 n, condSetProb ℱ P (A k)) ^ 2 ≤ᵐ[P]
      condSetProb ℱ P (⋃ k ∈ Finset.Icc 1 n, A k) *
        ∑ i ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, condSetProb ℱ P (A i ∩ A k) :=
  sq_sum_condSetProb_le_condSetProb_biUnion_mul_ae (Finset.Icc 1 n) hA

/-- Repaired conditional finite Chung–Erdős inequality in ratio form on `Finset.Icc 1 n`, aligning
both sides to horizon `n` under an almost-everywhere positivity guard on the conditional-probability
sum. -/
theorem lemma_5_3_repaired {Ω : Type*} {ℱ : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (n : ℕ) {A : ℕ → Set Ω}
    (hA : ∀ k ∈ Finset.Icc 1 n, MeasurableSet (A k))
    (hpos : ∀ᵐ ω ∂P, 0 < ∑ k ∈ Finset.Icc 1 n, condSetProb ℱ P (A k) ω) :
    ∀ᵐ ω ∂P,
      (∑ k ∈ Finset.Icc 1 n, condSetProb ℱ P (A k) ω) ^ 2 /
        (∑ i ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, condSetProb ℱ P (A i ∩ A k) ω) ≤
      condSetProb ℱ P (⋃ k ∈ Finset.Icc 1 n, A k) ω := by
  have hcs := sq_sum_condSetProb_le_sum_inter_ae (m := ℱ) (μ := P) (Finset.Icc 1 n) hA
  filter_upwards [lemma_5_3_prod n hA, hcs, hpos] with ω hprod hsum hωpos
  simp only [Pi.pow_apply, Pi.mul_apply, Finset.sum_apply] at hprod hsum
  have hV_pos : 0 < ∑ i ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, condSetProb ℱ P (A i ∩ A k) ω :=
    (sq_pos_of_pos hωpos).trans_le hsum
  exact (div_le_iff₀ hV_pos).mpr (by simpa only [mul_comm] using hprod)

end Lemma52And53

section Theorem54

private lemma ae_tendsto_sum_Icc_of_forall_ge {Ω : Type*} {ℱ : MeasurableSpace Ω}
    [MeasurableSpace Ω] {P : Measure Ω} {A : ℕ → Set Ω} (φ : ℕ → Ω → ℕ)
    (hφ : ∀ N : ℕ, 1 ≤ N → ∀ᵐ ω ∂P,
      (N : ℝ) ≤ ∑ i ∈ Finset.Icc 1 (φ N ω), condSetProb ℱ P (A i) ω) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ ∑ i ∈ Finset.Icc 1 N, condSetProb ℱ P (A i) ω) atTop atTop := by
  have hφ_all : ∀ᵐ ω ∂P, ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) ≤ ∑ i ∈ Finset.Icc 1 (φ N ω), condSetProb ℱ P (A i) ω :=
    ae_all_iff.mpr fun N ↦ by
      by_cases hN : 1 ≤ N
      · filter_upwards [hφ N hN] with ω hω _ using hω
      · exact Eventually.of_forall fun _ h ↦ (hN h).elim
  have h_nn : ∀ᵐ ω ∂P, ∀ i, 0 ≤ condSetProb ℱ P (A i) ω :=
    ae_all_iff.mpr fun i ↦ condSetProb_nonneg_ae ℱ P (A i)
  filter_upwards [hφ_all, h_nn] with ω hω_φ hω_nn
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hNb⟩ := exists_nat_ge b
  let N' : ℕ := max 1 N
  refine ⟨φ N' ω, fun M hM ↦ ?_⟩
  have hsub : Finset.Icc 1 (φ N' ω) ⊆ Finset.Icc 1 M :=
    Finset.Icc_subset_Icc_right hM
  have hbN' : b ≤ (N' : ℝ) := hNb.trans (by exact_mod_cast le_max_right 1 N)
  exact hbN'.trans ((hω_φ N' (le_max_left 1 N)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hω_nn i))

/-- Quantitative conditional Kochen–Stone theorem (tail-union `Finset.Icc (m + 1) n` form) on any
finite measure space with `ℱ ≤ mΩ`, holding for arbitrary divergence witness `φ : ℕ → Ω → ℕ`,
`m ℓ : ℕ`, and `g : ℕ → ℕ`. -/
theorem theorem_5_4_repaired_tail {Ω : Type*} {ℱ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hℱ : ℱ ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P] {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet (A n)) (φ : ℕ → Ω → ℕ)
    (hφ : ∀ N : ℕ, 1 ≤ N → ∀ᵐ ω ∂P,
      (N : ℝ) ≤ ∑ i ∈ Finset.Icc 1 (φ N ω), condSetProb ℱ P (A i) ω)
    (m ℓ : ℕ) (g : ℕ → ℕ) :
    ∀ᵐ ω ∂P, ∃ n > m, ∀ j ∈ Finset.Icc n (g n),
      (∑ k ∈ Finset.Icc 1 j, condSetProb ℱ P (A k) ω) ^ 2 /
        (∑ i ∈ Finset.Icc 1 j, ∑ k ∈ Finset.Icc 1 j, condSetProb ℱ P (A i ∩ A k) ω) ≤
      condSetProb ℱ P (⋃ k ∈ Finset.Icc (m + 1) n, A k) ω + (2 : ℝ)⁻¹ ^ ℓ := by
  have hdiv := ae_tendsto_sum_Icc_of_forall_ge φ hφ
  have hdiv' : ∀ᵐ ω ∂P,
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, condSetProb ℱ P (A (k + 1)) ω) atTop atTop := by
    filter_upwards [hdiv] with ω hω
    simpa only [sum_Icc_one_eq_sum_range] using hω
  have hres := ae_exists_condSetProb_biUnion_add_ge_ratio hℱ (A := fun k ↦ A (k + 1))
    (fun k ↦ hA (k + 1)) m ℓ g hdiv'
  filter_upwards [hres] with ω ⟨n, hnm, hn⟩
  refine ⟨n, hnm, fun j hj ↦ ?_⟩
  have h1 := hn j hj
  have hV_eq : ∑ i ∈ Finset.range j, ∑ k ∈ Finset.range j,
      condSetProb ℱ P (A (i + 1) ∩ A (k + 1)) ω =
      ∑ i ∈ Finset.Icc 1 j, ∑ k ∈ Finset.Icc 1 j, condSetProb ℱ P (A i ∩ A k) ω :=
    (Finset.sum_congr rfl fun i _ ↦
      (sum_Icc_one_eq_sum_range (fun k ↦ condSetProb ℱ P (A (i + 1) ∩ A k) ω) j).symm).trans
      (sum_Icc_one_eq_sum_range (fun i ↦ ∑ k ∈ Finset.Icc 1 j, condSetProb ℱ P (A i ∩ A k) ω)
        j).symm
  rw [← biUnion_Icc_succ_eq_biUnion_Ico A m n,
    ← sum_Icc_one_eq_sum_range (fun k ↦ condSetProb ℱ P (A k) ω) j, hV_eq] at h1
  exact h1

/-- Quantitative conditional Kochen–Stone theorem (`Finset.Icc 1 n` union form) on any finite
measure space with `ℱ ≤ mΩ`, holding for arbitrary `φ : ℕ → Ω → ℕ`, `m ℓ : ℕ`, and `g : ℕ → ℕ`. -/
theorem theorem_5_4_repaired {Ω : Type*} {ℱ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hℱ : ℱ ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P] {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet (A n)) (φ : ℕ → Ω → ℕ)
    (hφ : ∀ N : ℕ, 1 ≤ N → ∀ᵐ ω ∂P,
      (N : ℝ) ≤ ∑ i ∈ Finset.Icc 1 (φ N ω), condSetProb ℱ P (A i) ω)
    (m ℓ : ℕ) (g : ℕ → ℕ) :
    ∀ᵐ ω ∂P, ∃ n > m, ∀ j ∈ Finset.Icc n (g n),
      (∑ k ∈ Finset.Icc 1 j, condSetProb ℱ P (A k) ω) ^ 2 /
        (∑ i ∈ Finset.Icc 1 j, ∑ k ∈ Finset.Icc 1 j, condSetProb ℱ P (A i ∩ A k) ω) ≤
      condSetProb ℱ P (⋃ k ∈ Finset.Icc 1 n, A k) ω + (2 : ℝ)⁻¹ ^ ℓ := by
  have hmono : ∀ᵐ ω ∂P, ∀ n : ℕ,
      condSetProb ℱ P (⋃ k ∈ Finset.Icc (m + 1) n, A k) ω ≤
        condSetProb ℱ P (⋃ k ∈ Finset.Icc 1 n, A k) ω :=
    ae_all_iff.mpr fun n ↦ condSetProb_mono_ae ℱ P
      (Finset.measurableSet_biUnion _ fun k _ ↦ hA k)
      (Finset.measurableSet_biUnion _ fun k _ ↦ hA k)
      (Set.biUnion_subset_biUnion_left
        (Finset.coe_subset.mpr (Finset.Icc_subset_Icc_left (Nat.le_add_left 1 m))))
  filter_upwards [theorem_5_4_repaired_tail hℱ hA φ hφ m ℓ g, hmono] with ω ⟨n, hnm, hn⟩ hmn
  exact ⟨n, hnm, fun j hj ↦ (hn j hj).trans (add_le_add (hmn n) le_rfl)⟩

end Theorem54

section Witness54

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

/-- Non-trivial intended-domain witness for `theorem_5_4_repaired_tail` and `theorem_5_4_repaired`
on `Bool × (ℕ → Bool)` with strict sub-$\sigma$-algebra
`MeasurableSpace.comap Prod.fst inferInstance`, product Bernoulli measure with parameters `1/2`
and `1/3`, unconditionally dependent events `A n` whose conditional probability is non-constant
(`1/3` vs `2/3`), and non-$\mathcal{F}$-measurable divergence witness `φ`. -/
theorem witness_theorem_5_4_repaired :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let q : unitInterval := ⟨1 / 3, by norm_num⟩
    let μ_fst : Measure Bool := bernoulliMeasure true false p
    let μ_snd : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false q)
    let P : Measure (Bool × (ℕ → Bool)) := μ_fst.prod μ_snd
    let A : ℕ → Set (Bool × (ℕ → Bool)) :=
      fun n ↦ {ω | (ω.1 = true ∧ ω.2 n = true) ∨ (ω.1 = false ∧ ω.2 n = false)}
    let φ : ℕ → Bool × (ℕ → Bool) → ℕ :=
      fun N ω ↦ if ω.1 then (if ω.2 0 then 3 * N else 3 * N + 1) else 2 * N
    IsProbabilityMeasure P ∧
      MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance <
        Prod.instMeasurableSpace ∧
      (∀ n, MeasurableSet (A n)) ∧
      ¬ IndepSet (A 0) (A 1) P ∧
      (∀ n, condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
        P (A n) =ᵐ[P] fun ω ↦ if ω.1 then (1 / 3 : ℝ) else 2 / 3) ∧
      (∀ N, Measurable (φ N)) ∧
      (¬ Measurable[MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance]
        (φ 1)) ∧
      (∀ N : ℕ, 1 ≤ N → ∀ᵐ ω ∂P, (N : ℝ) ≤ ∑ i ∈ Finset.Icc 1 (φ N ω),
        condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
          P (A i) ω) ∧
      (∀ m ℓ : ℕ, ∀ g : ℕ → ℕ, ∀ᵐ ω ∂P, ∃ n > m, ∀ j ∈ Finset.Icc n (g n),
        (∑ k ∈ Finset.Icc 1 j,
          condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
            P (A k) ω) ^ 2 /
          (∑ i ∈ Finset.Icc 1 j, ∑ k ∈ Finset.Icc 1 j,
            condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
              P (A i ∩ A k) ω) ≤
        condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
          P (⋃ k ∈ Finset.Icc (m + 1) n, A k) ω + (2 : ℝ)⁻¹ ^ ℓ) ∧
      (∀ m ℓ : ℕ, ∀ g : ℕ → ℕ, ∀ᵐ ω ∂P, ∃ n > m, ∀ j ∈ Finset.Icc n (g n),
        (∑ k ∈ Finset.Icc 1 j,
          condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
            P (A k) ω) ^ 2 /
          (∑ i ∈ Finset.Icc 1 j, ∑ k ∈ Finset.Icc 1 j,
            condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
              P (A i ∩ A k) ω) ≤
        condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
          P (⋃ k ∈ Finset.Icc 1 n, A k) ω + (2 : ℝ)⁻¹ ^ ℓ) := by
  intro p q μ_fst μ_snd P A φ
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
  have hφ_meas : ∀ N, Measurable (φ N) := fun N ↦
    Measurable.ite (measurable_fst (measurableSet_singleton true))
      (Measurable.ite (measurable_snd (h_em 0 true)) measurable_const measurable_const)
      measurable_const
  have hφ_not_ℱ :
      ¬ Measurable[MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance]
        (φ 1) := fun hm ↦ by
    rcases hm (measurableSet_singleton 3) with ⟨B, _, hB⟩
    have h1 : (true, fun _ : ℕ ↦ true) ∈ Prod.fst ⁻¹' B := by rw [hB]; simp [φ]
    have h2 : (true, fun _ : ℕ ↦ false) ∈ Prod.fst ⁻¹' B := h1
    rw [hB] at h2; simp [φ] at h2
  have h_all_An : ∀ᵐ ω ∂P, ∀ i,
      condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
        P (A i) ω = if ω.1 then (1 / 3 : ℝ) else 2 / 3 :=
    ae_all_iff.mpr h_ce_An
  have hφ_hyp : ∀ N : ℕ, 1 ≤ N → ∀ᵐ ω ∂P, (N : ℝ) ≤ ∑ i ∈ Finset.Icc 1 (φ N ω),
      condSetProb (MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance)
        P (A i) ω := fun N _ ↦ by
    filter_upwards [h_all_An] with ω hAn
    rw [Finset.sum_congr rfl fun i _ ↦ hAn i, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul]
    cases h1 : ω.1 <;> cases h2 : ω.2 0 <;> simp only [φ, h1, h2, ↓reduceIte,
      Bool.false_eq_true] <;> push_cast <;> linarith
  exact ⟨hP_prob, hℱ_lt, hA_m, h_not_ind, h_ce_An, hφ_meas, hφ_not_ℱ, hφ_hyp,
    fun m ℓ g ↦ theorem_5_4_repaired_tail hℱ_le hA_m φ hφ_hyp m ℓ g,
    fun m ℓ g ↦ theorem_5_4_repaired hℱ_le hA_m φ hφ_hyp m ℓ g⟩

end Witness54

end Papers.arxiv_2211_15964

end
