module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Bradley, "On some possible
   combinations of mixing rates for strictly stationary, reversible Markov chains",
   arXiv:2210.00355, https://arxiv.org/abs/2210.00355. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00355.MainTheorem.ProductSpace

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Binary-Expansion Assembly of the Countable-State Reversible Markov Chain (Step Q)

This module formalizes Section 3 Step Q of Richard C. Bradley's paper
*On some possible combinations of mixing rates for strictly stationary, reversible Markov chains*
(`arXiv:2210.00355`), proved under standard Lean axioms.

Starting from the independent finitely-supported coordinate chains `coordChain j` on
`ProductOmega`, we form the binary-expansion process
`assembledChain k x = ∑' j : ℕ, 2 ^ j * coordChain j k x` taking values in `ℕ ⊆ ℝ`, prove the
exact $\sigma$-algebra identity `rvSigma (assembledChain k) = ⨆ j, rvSigma (coordChain j k)`,
establish strict positivity of every state probability `P(X_k = m) > 0`, and prove strict
stationarity, the Markov property, and reversibility of `assembledChain`.

## Main declarations

- `bitReal`, `measurable_bitReal`, `coordChain_eq_bitReal`: binary digit extraction and roundtrip.
- `assembledChain`, `assembledChain_mem_nat`, `isCountableState_assembledChain`,
  `rvSigma_assembledChain_eq_iSup`, `pastSigma_assembledChain_eq_iSup`,
  `futureSigma_assembledChain_eq_iSup`: Step Q assembled process and $\sigma$-algebra identities.
- `assembledChain_prob_pos`, `isStrictlyStationary_assembledChain`,
  `isMarkovChain_assembledChain`, `isReversible_assembledChain`: positive point masses, strict
  stationarity, Markov property, and reversibility.

## Source correspondence

Corresponds to `main.tex` (Section 3 Step Q, lines 1418–1453,
–).

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory ENNReal Function Topology

namespace Papers.arxiv_2210_00355

/-! ### 1. Binary Assembly and $\sigma$-Algebra Identity (Step Q) -/

section BinaryAssembly

private lemma div_two_pow_succ (m j : ℕ) : m / 2 ^ (j + 1) = (m / 2) / 2 ^ j := by
  rw [pow_succ', Nat.div_div_eq_div_mul]

private lemma sum_two_pow_mul_div_mod (N : ℕ) :
    ∀ m : ℕ, m < 2 ^ N → ∑ j ∈ Finset.range N, 2 ^ j * ((m / 2 ^ j) % 2) = m := by
  induction N with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by simpa using hm
    subst hm0; simp
  | succ N ih =>
    intro m hm
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, one_mul]
    have hdiv : m / 2 < 2 ^ N := by
      have hpow : 2 ^ (N + 1) = 2 ^ N * 2 := pow_succ 2 N
      omega
    have ih_m := ih (m / 2) hdiv
    have hcomm : ∑ x ∈ Finset.range N, 2 ^ (x + 1) * ((m / 2 ^ (x + 1)) % 2) =
        2 * ∑ x ∈ Finset.range N, 2 ^ x * (((m / 2) / 2 ^ x) % 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← div_two_pow_succ, pow_succ]
      ring
    rw [hcomm, ih_m]
    omega

private lemma div_two_pow_mod_two_sum_bits :
    ∀ (N : ℕ) (b : ℕ → ℕ), (∀ j, b j < 2) → (∀ j, N ≤ j → b j = 0) →
      ∀ i : ℕ, ((∑ j ∈ Finset.range N, 2 ^ j * b j) / 2 ^ i) % 2 = b i
  | 0, b, _, hb0, i => by
    simp [hb0 i (Nat.zero_le i)]
  | N + 1, b, hb2, hb0, i => by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul]
    let Q : ℕ := ∑ j ∈ Finset.range N, 2 ^ j * b (j + 1)
    have hsum : ∑ j ∈ Finset.range N, 2 ^ (j + 1) * b (j + 1) = 2 * Q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hsum]
    have hb02 : b 0 < 2 := hb2 0
    cases i with
    | zero =>
      simp only [pow_zero, Nat.div_one]
      omega
    | succ i' =>
      rw [div_two_pow_succ, show (2 * Q + b 0) / 2 = Q by omega]
      exact div_two_pow_mod_two_sum_bits N (fun j ↦ b (j + 1)) (fun j ↦ hb2 (j + 1))
        (fun j hj ↦ hb0 (j + 1) (Nat.succ_le_succ hj)) i'

/-- Recover the `j`-th binary digit (`0` or `1`, cast to `ℝ`) from `Nat.floor y`. -/
noncomputable def bitReal (j : ℕ) (y : ℝ) : ℝ :=
  (((Nat.floor y / 2 ^ j) % 2 : ℕ) : ℝ)

/-- Definitional unfolding of `bitReal`. -/
lemma bitReal_def (j : ℕ) (y : ℝ) :
    bitReal j y = (((Nat.floor y / 2 ^ j) % 2 : ℕ) : ℝ) := by
  rfl

/-- `bitReal j` is Borel measurable on `ℝ`. -/
lemma measurable_bitReal (j : ℕ) : Measurable (bitReal j) :=
  (measurable_of_countable fun m : ℕ ↦ (((m / 2 ^ j) % 2 : ℕ) : ℝ)).comp Nat.measurable_floor

/-- Assembled binary-expansion process $X_k(x) = \sum_{j=0}^\infty 2^j W^{(j)}_k(x)$
taking values in $\mathbb{N} \subseteq \mathbb{R}$ (equation `(3Q1)`). -/
noncomputable def assembledChain (k : ℤ) (x : ProductOmega) : ℝ :=
  ∑' j : ℕ, (2 : ℝ) ^ j * coordChain j k x

/-- Definitional unfolding of `assembledChain`. -/
lemma assembledChain_def (k : ℤ) (x : ProductOmega) :
    assembledChain k x = ∑' j : ℕ, (2 : ℝ) ^ j * coordChain j k x := by
  rfl

/-- At every sample point `x` and time `k`, `assembledChain k x` reduces to a finite prefix sum
of `2 ^ j * coordChain j k x`. -/
theorem exists_cutoff_assembledChain_eq_sum (k : ℤ) (x : ProductOmega) :
    ∃ N : ℕ, (∀ j, N ≤ j → coordChain j k x = 0) ∧
      assembledChain k x = ∑ j ∈ Finset.range N, (2 : ℝ) ^ j * coordChain j k x := by
  have hfin := finite_support_coordChain k x
  let N : ℕ := hfin.toFinset.sup id + 1
  have hzero : ∀ j, N ≤ j → coordChain j k x = 0 := fun j hj ↦ by
    by_contra hnz
    have hmem : j ∈ hfin.toFinset := hfin.mem_toFinset.mpr hnz
    have hle : j ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
    omega
  refine ⟨N, hzero, ?_⟩
  rw [assembledChain_def]
  exact tsum_eq_sum fun j hj ↦ by
    have hjN : N ≤ j := by
      by_contra hlt
      exact hj (Finset.mem_range.mpr (not_le.mp hlt))
    rw [hzero j hjN, mul_zero]

/-- At every sample point `x` and time `k`, `assembledChain k x` is a nonnegative integer
cast to `ℝ`. -/
theorem assembledChain_mem_nat (k : ℤ) (x : ProductOmega) :
    ∃ m : ℕ, assembledChain k x = (m : ℝ) := by
  classical
  obtain ⟨N, _, hsum⟩ := exists_cutoff_assembledChain_eq_sum k x
  let b : ℕ → ℕ := fun j ↦ if coordChain j k x = 1 then 1 else 0
  have hb : ∀ j, ((b j : ℕ) : ℝ) = coordChain j k x := fun j ↦ by
    rcases coordChain_eq_zero_or_one j k x with h | h <;> simp [b, h]
  refine ⟨∑ j ∈ Finset.range N, 2 ^ j * b j, ?_⟩
  rw [hsum]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hb j]

/-- `assembledChain k` is Borel measurable on `ProductOmega`. -/
lemma measurable_assembledChain (k : ℤ) : Measurable (assembledChain k) := by
  let S : ℕ → ProductOmega → ℝ := fun N x ↦ ∑ j ∈ Finset.range N, (2 : ℝ) ^ j * coordChain j k x
  have hSm : ∀ N, Measurable (S N) := fun N ↦
    Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_coordChain j k)
  refine measurable_of_tendsto_metrizable hSm (tendsto_pi_nhds.mpr fun x ↦ ?_)
  obtain ⟨N₀, hzero, _⟩ := exists_cutoff_assembledChain_eq_sum k x
  refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
  dsimp [S]
  rw [assembledChain_def, tsum_eq_sum (s := Finset.range N)]
  intro j hj
  have hjN₀ : N₀ ≤ j := hN.trans (not_lt.mp fun hlt ↦ hj (Finset.mem_range.mpr hlt))
  rw [hzero j hjN₀, mul_zero]

/-- Each binary digit `coordChain j k x` is recovered deterministically from `assembledChain k x`
via `bitReal j`. -/
theorem coordChain_eq_bitReal (j : ℕ) (k : ℤ) (x : ProductOmega) :
    coordChain j k x = bitReal j (assembledChain k x) := by
  classical
  obtain ⟨N, hzero, hsum⟩ := exists_cutoff_assembledChain_eq_sum k x
  let b : ℕ → ℕ := fun i ↦ if coordChain i k x = 1 then 1 else 0
  have hb_real : ∀ i, ((b i : ℕ) : ℝ) = coordChain i k x := fun i ↦ by
    rcases coordChain_eq_zero_or_one i k x with h | h <;> simp [b, h]
  have hb_lt : ∀ i, b i < 2 := fun i ↦ by dsimp [b]; split_ifs <;> omega
  have hb_zero : ∀ i, N ≤ i → b i = 0 := fun i hi ↦ by
    have h0 := hzero i hi
    simp [b, h0]
  have hX_nat : assembledChain k x = ((∑ i ∈ Finset.range N, 2 ^ i * b i : ℕ) : ℝ) := by
    rw [hsum]
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hb_real i]
  rw [bitReal, hX_nat, Nat.floor_natCast, div_two_pow_mod_two_sum_bits N b hb_lt hb_zero j,
    hb_real j]

/-- Exact $\sigma$-algebra identity $\sigma(X_k) = \bigvee_{j \in \mathbb{N}} \sigma(W^{(j)}_k)$
(equation `(3Q2)`). -/
theorem rvSigma_assembledChain_eq_iSup (k : ℤ) :
    rvSigma (assembledChain k) = ⨆ j : ℕ, rvSigma (coordChain j k) := by
  refine le_antisymm ?_ (iSup_le fun j ↦ ?_)
  · let mSup : MeasurableSpace ProductOmega := ⨆ j : ℕ, rvSigma (coordChain j k)
    let S : ℕ → ProductOmega → ℝ := fun N x ↦
      ∑ j ∈ Finset.range N, (2 : ℝ) ^ j * coordChain j k x
    have hSm : ∀ N, Measurable[mSup] (S N) := fun N ↦
      Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul ((measurable_rvSigma (coordChain j k)).mono
          (le_iSup (fun i ↦ rvSigma (coordChain i k)) j) le_rfl)
    have htend : Tendsto S atTop (𝓝 (assembledChain k)) := tendsto_pi_nhds.mpr fun x ↦ by
      obtain ⟨N₀, hzero, _⟩ := exists_cutoff_assembledChain_eq_sum k x
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
      dsimp [S]
      rw [assembledChain_def, tsum_eq_sum (s := Finset.range N)]
      intro j hj
      have hjN₀ : N₀ ≤ j := hN.trans (not_lt.mp fun hlt ↦ hj (Finset.mem_range.mpr hlt))
      rw [hzero j hjN₀, mul_zero]
    have hmeas : Measurable[mSup] (assembledChain k) :=
      @measurable_of_tendsto_metrizable ProductOmega ℝ mSup _ _ _ _ S (assembledChain k) hSm htend
    exact hmeas.comap_le
  · have hcomp : coordChain j k = bitReal j ∘ assembledChain k :=
      funext fun x ↦ coordChain_eq_bitReal j k x
    rw [rvSigma_def, hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_bitReal j).comap_le

/-- Past $\sigma$-algebra decomposition
`pastSigma assembledChain t = ⨆ j, pastSigma (coordChain j) t`. -/
theorem pastSigma_assembledChain_eq_iSup (t : ℤ) :
    pastSigma assembledChain t = ⨆ j : ℕ, pastSigma (coordChain j) t := by
  simp_rw [pastSigma_eq_iSup, rvSigma_assembledChain_eq_iSup]
  exact le_antisymm
    (iSup₂_le fun k hk ↦ iSup_le fun j ↦
      le_iSup_of_le j (le_iSup₂ (f := fun m (_ : m ≤ t) ↦ rvSigma (coordChain j m)) k hk))
    (iSup_le fun j ↦ iSup₂_le fun k hk ↦
      le_iSup_of_le k (le_iSup_of_le hk (le_iSup (fun i ↦ rvSigma (coordChain i k)) j)))

/-- Future $\sigma$-algebra decomposition
`futureSigma assembledChain t = ⨆ j, futureSigma (coordChain j) t`. -/
theorem futureSigma_assembledChain_eq_iSup (t : ℤ) :
    futureSigma assembledChain t = ⨆ j : ℕ, futureSigma (coordChain j) t := by
  simp_rw [futureSigma_eq_iSup, rvSigma_assembledChain_eq_iSup]
  exact le_antisymm
    (iSup₂_le fun k hk ↦ iSup_le fun j ↦
      le_iSup_of_le j (le_iSup₂ (f := fun m (_ : t ≤ m) ↦ rvSigma (coordChain j m)) k hk))
    (iSup_le fun j ↦ iSup₂_le fun k hk ↦
      le_iSup_of_le k (le_iSup_of_le hk (le_iSup (fun i ↦ rvSigma (coordChain i k)) j)))

/-- Countable-state witness for `assembledChain`: every value lies in `ℕ ⊆ ℝ`. -/
theorem isCountableState_assembledChain : IsCountableState assembledChain :=
  ⟨Set.range ((↑) : ℕ → ℝ), Set.countable_range _, fun k x ↦ by
    obtain ⟨m, hm⟩ := assembledChain_mem_nat k x
    exact ⟨m, hm.symm⟩⟩

end BinaryAssembly

/-! ### 2. Positive Point Masses, Stationarity, Markov Property, and Reversibility -/

section ProcessProperties

private lemma exp_neg_two_mul_le_one_sub {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    Real.exp (-2 * ε) ≤ 1 - ε := by
  have h1ε : 0 < 1 - ε := by linarith [hε.2]
  have hinv_le : (1 - ε)⁻¹ ≤ Real.exp (2 * ε) := by
    have hfrac : ε / (1 - ε) ≤ 2 * ε := by
      have hhalf : (1 / 2 : ℝ) ≤ 1 - ε := by linarith [hε.2]
      rw [div_le_iff₀ h1ε]
      nlinarith [hε.1]
    have hsplit : (1 - ε)⁻¹ = 1 + ε / (1 - ε) := by
      field_simp [h1ε.ne']
      ring
    rw [hsplit]
    exact (add_le_add_right hfrac 1).trans (by simpa [add_comm] using Real.add_one_le_exp (2 * ε))
  have hexp_eq : Real.exp (-2 * ε) = (Real.exp (2 * ε))⁻¹ := by
    rw [show (-2 * ε : ℝ) = -(2 * ε) by ring, Real.exp_neg]
  rw [hexp_eq]
  exact (inv_le_comm₀ (Real.exp_pos (2 * ε)) h1ε).mpr hinv_le

/-- Every nonnegative integer state `m : ℕ` has strictly positive probability under
`productProb hr0 hr1 hf` at every integer time `k` (Step Q). -/
theorem assembledChain_prob_pos {r : ℝ} {f : ℝ → ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) (k : ℤ) (m : ℕ) :
    0 < (productProb hr0 hr1 hf).real {x | assembledChain k x = (m : ℝ)} := by
  refine ENNReal.toReal_pos ?_ (measure_ne_top (productProb hr0 hr1 hf) _)
  let N : ℕ := m + 1
  have hm_lt : m < 2 ^ N := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
  let z : ℕ → Bool := fun j ↦ decide ((m / 2 ^ j) % 2 = 1)
  have hz_false : ∀ j, N ≤ j → z j = false := fun j hj ↦ by
    have hm_pow : m < 2 ^ j := hm_lt.trans_le (Nat.pow_le_pow_right (by norm_num) hj)
    simp [z, Nat.div_eq_of_lt hm_pow]
  let t : ℕ → Set (ℤ → Bool) := fun j ↦ {w : ℤ → Bool | w k = z j}
  let E : Set ProductOmega := Set.univ.pi t
  have hE_sub : E ∩ goodEvent ⊆ {x : ProductOmega | assembledChain k x = (m : ℝ)} := by
    rintro x ⟨hxE, hxg⟩
    change assembledChain k x = (m : ℝ)
    have hx_bit : ∀ j, coordChain j k x = boolToReal (z j) := fun j ↦ by
      have hxj := hxE j (Set.mem_univ j)
      simp only [t, Set.mem_ofPred_eq] at hxj
      rw [coordChain_of_mem hxg, hxj]
    rw [assembledChain_def, tsum_eq_sum (s := Finset.range N)]
    · have hsum_z : ∑ j ∈ Finset.range N, (2 : ℝ) ^ j * boolToReal (z j) =
          ((∑ j ∈ Finset.range N, 2 ^ j * ((m / 2 ^ j) % 2) : ℕ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmod : (m / 2 ^ j) % 2 = 0 ∨ (m / 2 ^ j) % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · simp [z, h0]
        · simp [z, h1]
      have hcon : ∑ j ∈ Finset.range N, (2 : ℝ) ^ j * coordChain j k x =
          ∑ j ∈ Finset.range N, (2 : ℝ) ^ j * boolToReal (z j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hx_bit j]
      rw [hcon, hsum_z, sum_two_pow_mul_div_mod N m hm_lt]
    · intro j hj
      have hjN : N ≤ j := not_lt.mp fun hlt ↦ hj (Finset.mem_range.mpr hlt)
      rw [hx_bit j, hz_false j hjN, boolToReal_false, mul_zero]
  have hE_eq : productProb hr0 hr1 hf (E ∩ goodEvent) = productProb hr0 hr1 hf E := by
    have hdiff : productProb hr0 hr1 hf (E \ goodEvent) = 0 :=
      measure_mono_null (fun _ h ↦ h.2) (productProb_goodEvent_compl hr0 hr1 hf)
    have hadd := measure_inter_add_sdiff E measurableSet_goodEvent (μ := productProb hr0 hr1 hf)
    rw [hdiff, add_zero] at hadd
    exact hadd
  have h_prod_eval : productProb hr0 hr1 hf E =
      ∏' j : ℕ, twoSidedCondSLaw (two_rpow_scaffA_mem_Ioc hr0 hr1 hf j)
        (two_rpow_scaffS_mem_Ioo hr0 hr1 hf j) (t j) := by
    rw [productProb_def, Measure.infinitePi_pi_univ]
    intro j
    exact (measurableSet_singleton (z j)).preimage (measurable_pi_apply k)
  let p : ℕ → ℝ≥0∞ := fun j ↦
    twoSidedCondSLaw (two_rpow_scaffA_mem_Ioc hr0 hr1 hf j)
      (two_rpow_scaffS_mem_Ioo hr0 hr1 hf j) (t j)
  let c₁ : ℝ := ∏ j ∈ Finset.range N, (2 : ℝ) ^ (scaffA hr0 hr1 hf j)
  let c₂ : ℝ := Real.exp (-2 * ∑' j : ℕ, (2 : ℝ) ^ (scaffA hr0 hr1 hf j))
  have hc₁_pos : 0 < c₁ := Finset.prod_pos fun j _ ↦ two_rpow_scaffA_pos hr0 hr1 hf j
  have hc₂_pos : 0 < c₂ := Real.exp_pos _
  have hc_pos : 0 < ENNReal.ofReal (c₁ * c₂) := ENNReal.ofReal_pos.mpr (mul_pos hc₁_pos hc₂_pos)
  have hfin_prod_le : ∀ s : Finset ℕ, ENNReal.ofReal (c₁ * c₂) ≤ ∏ j ∈ s, p j := by
    intro s
    let s₁ : Finset ℕ := s ∩ Finset.range N
    let s₂ : Finset ℕ := s \ Finset.range N
    have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun j hj1 hj2 ↦
      (Finset.mem_sdiff.mp hj2).2 (Finset.mem_inter.mp hj1).2
    have hunion : s₁ ∪ s₂ = s := by
      ext j
      simp only [s₁, s₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hsplit : ∏ j ∈ s, p j = (∏ j ∈ s₁, p j) * (∏ j ∈ s₂, p j) := by
      rw [← hunion, Finset.prod_union hdisj]
    have hp₁ : ENNReal.ofReal c₁ ≤ ∏ j ∈ s₁, p j := by
      have hterm : ∀ j ∈ s₁, ENNReal.ofReal ((2 : ℝ) ^ (scaffA hr0 hr1 hf j)) ≤ p j :=
        fun j _ ↦ by
          dsimp [p, t]
          cases hz : z j
          · rw [twoSidedCondSLaw_coord_false]
            exact ENNReal.ofReal_le_ofReal (by linarith [two_rpow_scaffA_le_half hr0 hr1 hf j])
          · rw [twoSidedCondSLaw_coord_true]
      have hreal : c₁ ≤ ∏ j ∈ s₁, (2 : ℝ) ^ (scaffA hr0 hr1 hf j) := by
        have hsub : s₁ ⊆ Finset.range N := Finset.inter_subset_right
        have hdecomp := Finset.prod_sdiff hsub (f := fun j ↦ (2 : ℝ) ^ (scaffA hr0 hr1 hf j))
        have hrest_le : ∏ j ∈ Finset.range N \ s₁, (2 : ℝ) ^ (scaffA hr0 hr1 hf j) ≤ 1 :=
          Finset.prod_le_one₀ (fun j _ ↦ (two_rpow_scaffA_pos hr0 hr1 hf j).le)
            fun j _ ↦ (two_rpow_scaffA_le_half hr0 hr1 hf j).trans (by norm_num)
        have hprod_nn : 0 ≤ ∏ j ∈ s₁, (2 : ℝ) ^ (scaffA hr0 hr1 hf j) :=
          Finset.prod_nonneg fun j _ ↦ (two_rpow_scaffA_pos hr0 hr1 hf j).le
        dsimp [c₁]
        rw [← hdecomp]
        exact (mul_le_mul_of_nonneg_right hrest_le hprod_nn).trans_eq (one_mul _)
      have hof : ENNReal.ofReal c₁ ≤
          ∏ j ∈ s₁, ENNReal.ofReal ((2 : ℝ) ^ (scaffA hr0 hr1 hf j)) := by
        rw [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (two_rpow_scaffA_pos hr0 hr1 hf j).le]
        exact ENNReal.ofReal_le_ofReal hreal
      exact hof.trans (Finset.prod_le_prod fun j hj ↦ hterm j hj)
    have hp₂ : ENNReal.ofReal c₂ ≤ ∏ j ∈ s₂, p j := by
      have hterm : ∀ j ∈ s₂,
          ENNReal.ofReal (Real.exp (-2 * (2 : ℝ) ^ (scaffA hr0 hr1 hf j))) ≤ p j := by
        intro j hj
        have hjN : N ≤ j := by
          have hnot : j ∉ Finset.range N := (Finset.mem_sdiff.mp hj).2
          exact not_lt.mp fun hlt ↦ hnot (Finset.mem_range.mpr hlt)
        dsimp [p, t]
        rw [hz_false j hjN, twoSidedCondSLaw_coord_false]
        exact ENNReal.ofReal_le_ofReal
          (exp_neg_two_mul_le_one_sub (two_rpow_scaffA_mem_Ioc hr0 hr1 hf j))
      have hsum_le : ∑ j ∈ s₂, (2 : ℝ) ^ (scaffA hr0 hr1 hf j) ≤
          ∑' j : ℕ, (2 : ℝ) ^ (scaffA hr0 hr1 hf j) :=
        (summable_two_rpow_scaffA hr0 hr1 hf).sum_le_tsum s₂
          fun j _ ↦ (two_rpow_scaffA_pos hr0 hr1 hf j).le
      have hexp_le : c₂ ≤ ∏ j ∈ s₂, Real.exp (-2 * (2 : ℝ) ^ (scaffA hr0 hr1 hf j)) := by
        dsimp [c₂]
        rw [← Real.exp_sum]
        refine Real.exp_le_exp.mpr ?_
        rw [← Finset.mul_sum]
        linarith
      have hof : ENNReal.ofReal c₂ ≤
          ∏ j ∈ s₂, ENNReal.ofReal (Real.exp (-2 * (2 : ℝ) ^ (scaffA hr0 hr1 hf j))) := by
        rw [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (Real.exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal hexp_le
      exact hof.trans (Finset.prod_le_prod fun j hj ↦ hterm j hj)
    rw [hsplit, ENNReal.ofReal_mul hc₁_pos.le]
    exact mul_le_mul' hp₁ hp₂
  have htprod_pos : 0 < ∏' j : ℕ, p j := by
    rw [ENNReal.tprod_eq_iInf_prod (fun _ ↦ prob_le_one)]
    exact hc_pos.trans_le (le_iInf hfin_prod_le)
  have hE_pos : 0 < productProb hr0 hr1 hf (E ∩ goodEvent) := by
    rw [hE_eq, h_prod_eval]
    exact htprod_pos
  exact (hE_pos.trans_le (measure_mono hE_sub)).ne'

private lemma twoSidedCondSLaw_map_shift {ε θ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (s : ℤ) :
    (twoSidedCondSLaw hε hθ).map (fun (w : ℤ → Bool) (k : ℤ) ↦ w (k + s)) =
      twoSidedCondSLaw hε hθ := by
  classical
  have hS := satisfiesCondS_twoSidedCondSLaw hε hθ
  let unBool : ℝ → Bool := fun y ↦ if y = 1 then true else false
  have hunBool_m : Measurable unBool :=
    Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const
  have hunBool_id : ∀ b : Bool, unBool (boolToReal b) = b := fun b ↦ by
    cases b <;> simp [unBool]
  let φ : (ℤ → ℝ) → (ℤ → Bool) := fun y k ↦ unBool (y k)
  have hφ : Measurable φ := Measurable.of_eval fun k ↦ hunBool_m.comp (measurable_pi_apply k)
  have hstat := (isStrictlyStationary_iff_map_shift.mp hS.isStrictlyStationary).2 s
  have h1 := congrArg (Measure.map φ) hstat
  have hm_s : Measurable (fun (w : ℤ → Bool) (k : ℤ) ↦ boolToReal (w (k + s))) :=
    Measurable.of_eval fun k ↦ measurable_boolToReal.comp (measurable_pi_apply (k + s))
  have hm_0 : Measurable (fun (w : ℤ → Bool) (k : ℤ) ↦ boolToReal (w k)) :=
    Measurable.of_eval fun k ↦ measurable_boolToReal.comp (measurable_pi_apply k)
  rw [Measure.map_map hφ hm_s, Measure.map_map hφ hm_0] at h1
  have hc1 : φ ∘ (fun (w : ℤ → Bool) (k : ℤ) ↦ boolToReal (w (k + s))) =
      fun w k ↦ w (k + s) := by
    ext w k; exact hunBool_id (w (k + s))
  have hc2 : φ ∘ (fun (w : ℤ → Bool) (k : ℤ) ↦ boolToReal (w k)) = id := by
    ext w k; exact hunBool_id (w k)
  rwa [hc1, hc2, Measure.map_id] at h1

private lemma twoSidedCondSLaw_map_neg {ε θ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    (twoSidedCondSLaw hε hθ).map (fun (w : ℤ → Bool) (k : ℤ) ↦ w (-k)) =
      twoSidedCondSLaw hε hθ := by
  classical
  have hS := satisfiesCondS_twoSidedCondSLaw hε hθ
  let unBool : ℝ → Bool := fun y ↦ if y = 1 then true else false
  have hunBool_m : Measurable unBool :=
    Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const
  have hunBool_id : ∀ b : Bool, unBool (boolToReal b) = b := fun b ↦ by
    cases b <;> simp [unBool]
  let φ : (ℤ → ℝ) → (ℤ → Bool) := fun y k ↦ unBool (y k)
  have hφ : Measurable φ := Measurable.of_eval fun k ↦ hunBool_m.comp (measurable_pi_apply k)
  have hrev := hS.isReversible.2
  have h1 := congrArg (Measure.map φ) hrev
  have hm_neg : Measurable (fun (w : ℤ → Bool) (k : ℤ) ↦ boolToReal (w (-k))) :=
    Measurable.of_eval fun k ↦ measurable_boolToReal.comp (measurable_pi_apply (-k))
  have hm_0 : Measurable (fun (w : ℤ → Bool) (k : ℤ) ↦ boolToReal (w k)) :=
    Measurable.of_eval fun k ↦ measurable_boolToReal.comp (measurable_pi_apply k)
  rw [Measure.map_map hφ hm_neg, Measure.map_map hφ hm_0] at h1
  have hc1 : φ ∘ (fun (w : ℤ → Bool) (k : ℤ) ↦ boolToReal (w (-k))) =
      fun w k ↦ w (-k) := by
    ext w k; exact hunBool_id (w (-k))
  have hc2 : φ ∘ (fun (w : ℤ → Bool) (k : ℤ) ↦ boolToReal (w k)) = id := by
    ext w k; exact hunBool_id (w k)
  rwa [hc1, hc2, Measure.map_id] at h1

private lemma mem_goodEvent_shift {s : ℤ} {x : ProductOmega} :
    (fun (j : ℕ) (k : ℤ) ↦ x j (k + s)) ∈ goodEvent ↔ x ∈ goodEvent := by
  simp only [mem_goodEvent_iff]
  refine ⟨fun h k ↦ ?_, fun h k ↦ h (k + s)⟩
  simpa using h (k - s)

private lemma mem_goodEvent_neg {x : ProductOmega} :
    (fun (j : ℕ) (k : ℤ) ↦ x j (-k)) ∈ goodEvent ↔ x ∈ goodEvent := by
  simp only [mem_goodEvent_iff]
  refine ⟨fun h k ↦ ?_, fun h k ↦ h (-k)⟩
  simpa using h (-k)

/-- The assembled process `assembledChain` is strictly stationary under `productProb hr0 hr1 hf`
(Step Q). -/
theorem isStrictlyStationary_assembledChain {r : ℝ} {f : ℝ → ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) :
    IsStrictlyStationary assembledChain (productProb hr0 hr1 hf) := by
  rw [isStrictlyStationary_iff_map_shift]
  refine ⟨measurable_assembledChain, fun s ↦ ?_⟩
  let sh : (ℤ → Bool) → (ℤ → Bool) := fun w k ↦ w (k + s)
  have hsh : Measurable sh := Measurable.of_eval fun k ↦ measurable_pi_apply (k + s)
  let τ : ProductOmega → ProductOmega := fun x j ↦ sh (x j)
  have hτ : Measurable τ := Measurable.of_eval fun j ↦ hsh.comp (measurable_pi_apply j)
  have hτ_map : (productProb hr0 hr1 hf).map τ = productProb hr0 hr1 hf := by
    rw [productProb_def, Measure.infinitePi_map_pi _ (fun _ ↦ hsh)]
    exact congrArg Measure.infinitePi (funext fun j ↦ twoSidedCondSLaw_map_shift
      (two_rpow_scaffA_mem_Ioc hr0 hr1 hf j) (two_rpow_scaffS_mem_Ioo hr0 hr1 hf j) s)
  have hcoord_shift : ∀ (j : ℕ) (k : ℤ) (x : ProductOmega),
      coordChain j (k + s) x = coordChain j k (τ x) := fun j k x ↦ by
    by_cases hx : x ∈ goodEvent
    · have hτx : τ x ∈ goodEvent := mem_goodEvent_shift.mpr hx
      simp [coordChain_of_mem hx, coordChain_of_mem hτx, τ, sh]
    · have hτx : τ x ∉ goodEvent := fun h ↦ hx (mem_goodEvent_shift.mp h)
      simp [coordChain_of_notMem hx, coordChain_of_notMem hτx]
  have hcomp : (fun x k ↦ assembledChain (k + s) x) =
      (fun x k ↦ assembledChain k x) ∘ τ := by
    ext x k
    simp only [Function.comp_apply, assembledChain_def, hcoord_shift]
  have htraj : Measurable (fun x k ↦ assembledChain k x) :=
    Measurable.of_eval measurable_assembledChain
  rw [hcomp, ← Measure.map_map htraj hτ, hτ_map]

/-- The assembled process `assembledChain` is a Markov chain under `productProb hr0 hr1 hf`
(Step Q). -/
theorem isMarkovChain_assembledChain {r : ℝ} {f : ℝ → ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) :
    IsMarkovChain assembledChain (productProb hr0 hr1 hf) :=
  isMarkovChain_of_iIndep_rvSigma_eq_iSup (iIndepFun_coordChain hr0 hr1 hf)
    (fun j ↦ (satisfiesCondS_coordChain hr0 hr1 hf j).isMarkovChain)
    measurable_assembledChain rvSigma_assembledChain_eq_iSup

/-- The assembled process `assembledChain` is reversible under `productProb hr0 hr1 hf`
(Step Q). -/
theorem isReversible_assembledChain {r : ℝ} {f : ℝ → ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) :
    IsReversible assembledChain (productProb hr0 hr1 hf) := by
  refine ⟨measurable_assembledChain, ?_⟩
  let rev : (ℤ → Bool) → (ℤ → Bool) := fun w k ↦ w (-k)
  have hrev : Measurable rev := Measurable.of_eval fun k ↦ measurable_pi_apply (-k)
  let ρ : ProductOmega → ProductOmega := fun x j ↦ rev (x j)
  have hρ : Measurable ρ := Measurable.of_eval fun j ↦ hrev.comp (measurable_pi_apply j)
  have hρ_map : (productProb hr0 hr1 hf).map ρ = productProb hr0 hr1 hf := by
    rw [productProb_def, Measure.infinitePi_map_pi _ (fun _ ↦ hrev)]
    exact congrArg Measure.infinitePi (funext fun j ↦ twoSidedCondSLaw_map_neg
      (two_rpow_scaffA_mem_Ioc hr0 hr1 hf j) (two_rpow_scaffS_mem_Ioo hr0 hr1 hf j))
  have hcoord_rev : ∀ (j : ℕ) (k : ℤ) (x : ProductOmega),
      coordChain j (-k) x = coordChain j k (ρ x) := fun j k x ↦ by
    by_cases hx : x ∈ goodEvent
    · have hρx : ρ x ∈ goodEvent := mem_goodEvent_neg.mpr hx
      simp [coordChain_of_mem hx, coordChain_of_mem hρx, ρ, rev]
    · have hρx : ρ x ∉ goodEvent := fun h ↦ hx (mem_goodEvent_neg.mp h)
      simp [coordChain_of_notMem hx, coordChain_of_notMem hρx]
  have hcomp : (fun x k ↦ assembledChain (-k) x) =
      (fun x k ↦ assembledChain k x) ∘ ρ := by
    ext x k
    simp only [Function.comp_apply, assembledChain_def, hcoord_rev]
  have htraj : Measurable (fun x k ↦ assembledChain k x) :=
    Measurable.of_eval measurable_assembledChain
  rw [hcomp, ← Measure.map_map htraj hρ, hρ_map]

end ProcessProperties

end Papers.arxiv_2210_00355
