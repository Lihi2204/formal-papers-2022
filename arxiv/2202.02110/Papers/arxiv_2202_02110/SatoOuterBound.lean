module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Mross, Pin-Hsun Lin, Eduard A.
   Jorswieck, "New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
   Blocklength Constraints", arXiv:2202.02110 (v1), https://arxiv.org/abs/2202.02110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02110.SatoCooperative

import Mathlib.MeasureTheory.Function.Floor

/-!
# Sato-Type Finite-Blocklength Outer Bounds (Theorem 1 and Corollary 1)

This module proves the heterogeneous-blocklength Sato-type finite-blocklength outer bound
(**Theorem 1**, , `\eqref{eq:m1_ub}` and
`\eqref{eq:sum_rate_ub}`) and its homogeneous-blocklength specialization (**Corollary 1**,
, `\eqref{eq:sum_rate_ub_hom}`) from Section 3.2 and
Appendix B of Marcel Mross, Pin-Hsun Lin, and Eduard A. Jorswieck, *New Inner and Outer Bounds for
Gaussian Broadcast Channels with Heterogeneous Blocklength Constraints* (`arXiv:2202.02110v1`).

## Main declarations

- **Blocklength relaxation**: `achievableMessageSizes_mono_n₂`.
- **Single-user projection bounds**: `hb_user1_rate_converse`, `prefixSpcSet`,
  `spcSet_subset_prefixSpcSet_div`, `hb_user2_rate_converse`,
  `exists_spcSet_exceeding_m2_singleUser_bound`.
- **Main outer bounds**: `homogeneous_sato_outer_bound` (**Corollary 1**,
  `\eqref{eq:sum_rate_ub_hom}`), `cooperative_sato_sum_rate_bound` (`\eqref{eq:sum_rate_ub}`),
  `heterogeneous_sato_outer_bound` (**Theorem 1**, `\eqref{eq:m1_ub}` and
  `\eqref{eq:sum_rate_ub}`), `heterogeneous_sato_nonvacuity_witness`.

## Source correspondence

`main.tex` (`arXiv:2202.02110v1`):
- Section 3.2 (, `\eqref{eq:m1_ub}`,
  `\eqref{eq:sum_rate_ub}`, lines 180–196): `heterogeneous_sato_outer_bound`.
- Section 3.2 (, `\eqref{eq:sum_rate_ub_hom}`,
  lines 200–207): `achievableMessageSizes_mono_n₂`, `homogeneous_sato_outer_bound`.
- Appendix B (, `\eqref{eq:id_het_bl}`–`\eqref{eq:ub_with_rho}`,
  lines 388–486): `hb_user1_rate_converse`, `hb_user2_rate_converse`,
  `exists_spcSet_exceeding_m2_singleUser_bound`, `cooperative_sato_sum_rate_bound`.

## Formalization Notes

1. Under the full-block sum power constraint $\mathcal{F}_{\mathrm{max}}^{n_1}(\mathsf{P}) =
   \{x^{n_1} : \|x^{n_1}\|^2 \le n_1 \mathsf{P}\}$ (`\eqref{eq:max_power_constraint}`) with strict
   blocklength heterogeneity $n_2 < n_1$ ($p = n_2 / n_1 < 1$), a codeword can concentrate all
   energy $n_1 \mathsf{P}$ into the first $n_2$ coordinates, achieving effective user-2 per-symbol
   power $\mathsf{P} / p > \mathsf{P}$ (`exists_spcSet_exceeding_m2_singleUser_bound`).
   Unconditionally on `spcSet n₁ P`, user 2's rate satisfies `\eqref{eq:m1_ub}` at effective power
   `P / p`, and satisfies `\eqref{eq:m1_ub}` at power `P` whenever every codeword's `n₂`-prefix
   satisfies `∑ j : Fin n₂, x (Fin.castLE hn j) ^ 2 ≤ n₂ * P` (`prefixSpcSet n₁ n₂ hn P P`).
2. In `\eqref{eq:r_ub}` (`main.tex:430–433`), when $h_1 < h_2$ and $\mathsf{P}^2 < 1 / (h_1 h_2)$
   (so $\mathsf{V}_{\rho_1, 2} < 0$), full-block `spcSet n₁ P` allows suffix energy up to
   $n_1 \mathsf{P}$ rather than $(1 - p) n_1 \mathsf{P}$, whereas the linear mean drop
   $\mathsf{C}_{\rho_1, 2} S_2$ (`cRho2 < 0`) dominates the $\sqrt{n_1}$ dispersion change via
   difference of squares, establishing `\eqref{eq:sum_rate_ub}` unconditionally on `spcSet n₁ P`
   for all $\varepsilon \in (0, 1/4)$. In addition, `main.tex:441–442` writes $Q^{-1}(\epsilon)$
   after `main.tex:436` derived $2\epsilon \ge Q(\cdot) - \bar{\mathsf{B}}/\sqrt{n_1}$, whereas
   Theorem 1 `\eqref{eq:sum_rate_ub}` (`main.tex:184`) states the intended $Q^{-1}(2\epsilon)$.
   See `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2202_02110

/-! ### Blocklength monotonicity and single-user projection converses -/

/-- Increasing user 2's blocklength from `n₂` to `n₂'` (`n₂ ≤ n₂' ≤ n₁`) enlarges the set of
achievable message-size pairs (`main.tex:200–201`), since receiver 2 can discard the additional
`n₂' - n₂` received symbols. -/
theorem achievableMessageSizes_mono_n₂ (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W]
    {n₁ n₂ n₂' : ℕ} (h2 : n₂ ≤ n₂') (h2' : n₂' ≤ n₁)
    (F : Set (EuclideanSpace ℝ (Fin n₁))) (ε : ℝ) :
    AchievableMessageSizes W n₁ n₂ (h2.trans h2') F ε ⊆
      AchievableMessageSizes W n₁ n₂' h2' F ε := by
  rintro ⟨M₁, M₂⟩ ⟨code, hcode⟩
  let trunc : EuclideanSpace ℝ (Fin n₂') → EuclideanSpace ℝ (Fin n₂) :=
    fun y₂ ↦ WithLp.toLp 2 (fun j : Fin n₂ ↦ y₂ (Fin.castLE h2 j))
  have htrunc_meas : Measurable trunc :=
    (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun j ↦
        (measurable_pi_apply (Fin.castLE h2 j)).comp (WithLp.measurable_ofLp 2 _))
  let code' : HBCode n₁ n₂' M₁ M₂ F :=
    { enc := code.enc
      enc_mem := code.enc_mem
      dec₁ := code.dec₁
      dec₁_measurable := code.dec₁_measurable
      dec₂ := code.dec₂ ∘ trunc
      dec₂_measurable := code.dec₂_measurable.comp htrunc_meas }
  refine ⟨code', ?_⟩
  have heq : sysErrProb W h2' code' = sysErrProb W (h2.trans h2') code := by
    rw [sysErrProb_def, sysErrProb_def]
    congr 1
    refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
    let S : Set (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) :=
      {y | code.dec₁ y.1 ≠ m₁ ∨ code.dec₂ y.2 ≠ m₂}
    have hS : MeasurableSet S :=
      ((MeasurableSet.singleton m₁).compl.preimage (code.dec₁_measurable.comp measurable_fst)).union
        ((MeasurableSet.singleton m₂).compl.preimage (code.dec₂_measurable.comp measurable_snd))
    let Φ : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂') →
        EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) :=
      fun y ↦ (y.1, trunc y.2)
    have hΦ : Measurable Φ := measurable_fst.prodMk (htrunc_meas.comp measurable_snd)
    have hmap_eq : (hbChannelKernel W n₁ n₂' h2' (code.enc m₁ m₂)).map Φ =
        hbChannelKernel W n₁ n₂ (h2.trans h2') (code.enc m₁ m₂) := by
      rw [hbChannelKernel_def, hbChannelKernel_def,
        Kernel.map_apply _ (by fun_prop), Kernel.map_apply _ (by fun_prop),
        Measure.map_map hΦ (by fun_prop)]
      rfl
    change (hbChannelKernel W n₁ n₂' h2' (code.enc m₁ m₂)).real (Φ ⁻¹' S) =
      (hbChannelKernel W n₁ n₂ (h2.trans h2') (code.enc m₁ m₂)).real S
    rw [measureReal_def, measureReal_def, ← Measure.map_apply hΦ hS, hmap_eq]
  rw [heq]
  exact hcode

private lemma exists_min_index {M : ℕ} (hM : 0 < M) (f : Fin M → ℝ) :
    ∃ m₀ : Fin M, ∀ m : Fin M, f m₀ ≤ f m := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  rcases Finset.exists_min_image Finset.univ f hne with ⟨m₀, _, hm₀⟩
  exact ⟨m₀, fun m ↦ hm₀ m (Finset.mem_univ m)⟩

/-- Single-user converse applied to user 1 of the HB-GBC (`\eqref{eq:m1_ub}` for `k = 1`). -/
theorem hb_user1_rate_converse {h₁ h₂ P ε : ℝ} (hh₁ : 0 < h₁) (hP : 0 < P)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ∃ (C₁ : ℝ) (N₁ : ℕ), 0 ≤ C₁ ∧ 1 ≤ N₁ ∧
      ∀ {n₁ n₂ M₁ M₂ : ℕ} (hn : n₂ ≤ n₁), N₁ ≤ n₁ →
        (M₁, M₂) ∈ AchievableMessageSizes (hbgbcSingleKernel h₁ h₂) n₁ n₂ hn (spcSet n₁ P) ε →
          Real.logb 2 M₁ ≤ (n₁ : ℝ) * gaussianCap (h₁ * P) -
            Real.sqrt ((n₁ : ℝ) * shellDisp (h₁ * P)) * gaussianQInv ε +
            (1 / 2) * Real.logb 2 n₁ + C₁ := by
  rcases singleUser_awgn_converse hh₁ hP hε₀ hε₁ with ⟨C₁, N₁, hC₁, hN₁, hconv⟩
  refine ⟨C₁, N₁, hC₁, hN₁, ?_⟩
  intro n₁ n₂ M₁ M₂ hn hn₁ ⟨code, hcode⟩
  rcases code.messageSizes_pos with ⟨hM₁_pos, hM₂_pos⟩
  have herr₁ : errProb₁ (hbgbcSingleKernel h₁ h₂) hn code ≤ ε :=
    (errProb₁_le_sysErrProb _ hn code).trans hcode
  let g₂ : Fin M₂ → ℝ := fun m₂ ↦
    (∑ m₁ : Fin M₁,
      (hbChannelKernel (hbgbcSingleKernel h₁ h₂) n₁ n₂ hn (code.enc m₁ m₂)).real
        {y | code.dec₁ y.1 ≠ m₁}) / (M₁ : ℝ)
  rcases exists_min_index hM₂_pos g₂ with ⟨m₂₀, hm₂₀⟩
  have hg₂_le : g₂ m₂₀ ≤ ε := by
    have hM₂_r : (0 : ℝ) < M₂ := Nat.cast_pos.mpr hM₂_pos
    have hsum_ge : (M₂ : ℝ) * g₂ m₂₀ ≤ ∑ m₂ : Fin M₂, g₂ m₂ := by
      calc (M₂ : ℝ) * g₂ m₂₀ = ∑ _m₂ : Fin M₂, g₂ m₂₀ := by simp
        _ ≤ ∑ m₂ : Fin M₂, g₂ m₂ := Finset.sum_le_sum fun m₂ _ ↦ hm₂₀ m₂
    have hsum_eq : (∑ m₂ : Fin M₂, g₂ m₂) / (M₂ : ℝ) =
        errProb₁ (hbgbcSingleKernel h₁ h₂) hn code := by
      rw [errProb₁_def, Finset.sum_comm]
      dsimp only [g₂]
      rw [← Finset.sum_div, div_div]
    have := (le_div_iff₀' hM₂_r).mpr hsum_ge
    linarith
  let pcode : P2PCode n₁ M₁ (spcSet n₁ P) :=
    { enc := fun m₁ ↦ code.enc m₁ m₂₀
      enc_mem := fun m₁ ↦ code.enc_mem m₁ m₂₀
      dec := code.dec₁
      dec_measurable := code.dec₁_measurable }
  have hp2p_eq : p2pErrProb (p2pChannelKernel (awgnSingleKernel h₁) id) pcode = g₂ m₂₀ := by
    rw [p2pErrProb_def]
    dsimp only [g₂, pcode]
    congr 1
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    have hfst : Kernel.fst (hbgbcSingleKernel h₁ h₂) = awgnSingleKernel h₁ := by
      rw [Kernel.fst_eq, hbgbcSingleKernel_map_fst]
    have hmap_fst : (hbChannelKernel (hbgbcSingleKernel h₁ h₂) n₁ n₂ hn).map Prod.fst =
        p2pChannelKernel (awgnSingleKernel h₁) id := by
      rw [hbChannelKernel_map_fst, p2pChannelKernel_def]
      congr 1
      refine kernelPi_congr fun i ↦ ?_
      ext x s hs
      rw [Kernel.comap_apply', Kernel.comap_apply', hfst]
      rfl
    have hS : MeasurableSet {y₁ : EuclideanSpace ℝ (Fin n₁) | code.dec₁ y₁ ≠ m₁} :=
      (MeasurableSet.singleton m₁).compl.preimage code.dec₁_measurable
    rw [← hmap_fst, Kernel.map_apply _ measurable_fst, measureReal_def, measureReal_def,
      Measure.map_apply measurable_fst hS]
    rfl
  exact hconv hn₁ pcode (hp2p_eq.trans_le hg₂_le)

/-- Prefix power constraint set: codewords in `spcSet n₁ P` whose first `n₂` coordinates also
satisfy `‖prefixVec hn x‖ ^ 2 ≤ n₂ * P₂_eff`. -/
@[expose] def prefixSpcSet (n₁ n₂ : ℕ) (hn : n₂ ≤ n₁) (P P₂_eff : ℝ) :
    Set (EuclideanSpace ℝ (Fin n₁)) :=
  {x ∈ spcSet n₁ P | ‖prefixVec hn x‖ ^ 2 ≤ (n₂ : ℝ) * P₂_eff}

/-- Unconditional inclusion `spcSet n₁ P ⊆ prefixSpcSet n₁ n₂ hn P (P / p)` whenever
`(n₂ : ℝ) = p * (n₁ : ℝ)` and `0 < p`, since
`‖prefixVec hn x‖ ^ 2 ≤ ‖x‖ ^ 2 ≤ n₁ * P = n₂ * (P / p)`. -/
theorem spcSet_subset_prefixSpcSet_div {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) {p P : ℝ}
    (hp₀ : 0 < p) (hnp : (n₂ : ℝ) = p * (n₁ : ℝ)) :
    spcSet n₁ P ⊆ prefixSpcSet n₁ n₂ hn P (P / p) := by
  intro x hx
  refine ⟨hx, ?_⟩
  have h1 : ‖prefixVec hn x‖ ^ 2 ≤ (n₁ : ℝ) * P :=
    (norm_sq_prefixVec_le hn x).trans (mem_spcSet_iff.mp hx)
  have h2 : (n₂ : ℝ) * (P / p) = (n₁ : ℝ) * P := by
    rw [hnp]; field_simp [hp₀.ne']
  linarith

/-- Single-user converse applied to user 2 of the HB-GBC (`\eqref{eq:m1_ub}` for `k = 2`) under
prefix per-symbol power budget `P₂_eff > 0` (`P₂_eff = P` under prefix power `n₂ * P`, and
`P₂_eff = P / p` unconditionally on `spcSet n₁ P`). -/
theorem hb_user2_rate_converse {h₁ h₂ P P₂_eff ε : ℝ} (hh₂ : 0 < h₂) (hP₂ : 0 < P₂_eff)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ∃ (C₂ : ℝ) (N₂ : ℕ), 0 ≤ C₂ ∧ 1 ≤ N₂ ∧
      ∀ {n₁ n₂ M₁ M₂ : ℕ} (hn : n₂ ≤ n₁), N₂ ≤ n₂ →
        (M₁, M₂) ∈ AchievableMessageSizes (hbgbcSingleKernel h₁ h₂) n₁ n₂ hn
          (prefixSpcSet n₁ n₂ hn P P₂_eff) ε →
          Real.logb 2 M₂ ≤ (n₂ : ℝ) * gaussianCap (h₂ * P₂_eff) -
            Real.sqrt ((n₂ : ℝ) * shellDisp (h₂ * P₂_eff)) * gaussianQInv ε +
            (1 / 2) * Real.logb 2 n₂ + C₂ := by
  rcases singleUser_awgn_converse hh₂ hP₂ hε₀ hε₁ with ⟨C₂, N₂, hC₂, hN₂, hconv⟩
  refine ⟨C₂, N₂, hC₂, hN₂, ?_⟩
  intro n₁ n₂ M₁ M₂ hn hn₂ ⟨code, hcode⟩
  rcases code.messageSizes_pos with ⟨hM₁_pos, hM₂_pos⟩
  have herr₂ : errProb₂ (hbgbcSingleKernel h₁ h₂) hn code ≤ ε :=
    (errProb₂_le_sysErrProb _ hn code).trans hcode
  let g₁ : Fin M₁ → ℝ := fun m₁ ↦
    (∑ m₂ : Fin M₂,
      (hbChannelKernel (hbgbcSingleKernel h₁ h₂) n₁ n₂ hn (code.enc m₁ m₂)).real
        {y | code.dec₂ y.2 ≠ m₂}) / (M₂ : ℝ)
  rcases exists_min_index hM₁_pos g₁ with ⟨m₁₀, hm₁₀⟩
  have hg₁_le : g₁ m₁₀ ≤ ε := by
    have hM₁_r : (0 : ℝ) < M₁ := Nat.cast_pos.mpr hM₁_pos
    have hsum_ge : (M₁ : ℝ) * g₁ m₁₀ ≤ ∑ m₁ : Fin M₁, g₁ m₁ := by
      calc (M₁ : ℝ) * g₁ m₁₀ = ∑ _m₁ : Fin M₁, g₁ m₁₀ := by simp
        _ ≤ ∑ m₁ : Fin M₁, g₁ m₁ := Finset.sum_le_sum fun m₁ _ ↦ hm₁₀ m₁
    have hsum_eq : (∑ m₁ : Fin M₁, g₁ m₁) / (M₁ : ℝ) =
        errProb₂ (hbgbcSingleKernel h₁ h₂) hn code := by
      rw [errProb₂_def]
      dsimp only [g₁]
      rw [← Finset.sum_div, div_div, mul_comm (M₂ : ℝ) (M₁ : ℝ)]
    have := (le_div_iff₀' hM₁_r).mpr hsum_ge
    linarith
  let pcode : P2PCode n₂ M₂ (spcSet n₂ P₂_eff) :=
    { enc := fun m₂ ↦ prefixVec hn (code.enc m₁₀ m₂)
      enc_mem := fun m₂ ↦ (code.enc_mem m₁₀ m₂).2
      dec := code.dec₂
      dec_measurable := code.dec₂_measurable }
  have hp2p_eq : p2pErrProb (p2pChannelKernel (awgnSingleKernel h₂) id) pcode = g₁ m₁₀ := by
    rw [p2pErrProb_def]
    dsimp only [g₁, pcode]
    congr 1
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    have hsnd : Kernel.snd (hbgbcSingleKernel h₁ h₂) = awgnSingleKernel h₂ := by
      rw [Kernel.snd_eq, hbgbcSingleKernel_map_snd]
    have hmap_snd : ∀ x : EuclideanSpace ℝ (Fin n₁),
        (hbChannelKernel (hbgbcSingleKernel h₁ h₂) n₁ n₂ hn x).map Prod.snd =
          p2pChannelKernel (awgnSingleKernel h₂) id (prefixVec hn x) := fun x ↦ by
      rw [← Kernel.map_apply _ measurable_snd, hbChannelKernel_map_snd, p2pChannelKernel_def,
        Kernel.map_apply _ (WithLp.measurable_toLp 2 _),
        Kernel.map_apply _ (WithLp.measurable_toLp 2 _)]
      congr 1
      rw [kernelPi_apply, kernelPi_apply]
      congr 1
      ext j s hs
      rw [Kernel.comap_apply', Kernel.comap_apply', hsnd]
      rfl
    have hS : MeasurableSet {y₂ : EuclideanSpace ℝ (Fin n₂) | code.dec₂ y₂ ≠ m₂} :=
      (MeasurableSet.singleton m₂).compl.preimage code.dec₂_measurable
    change (p2pChannelKernel (awgnSingleKernel h₂) id (prefixVec hn (code.enc m₁₀ m₂))).real
        {y₂ | code.dec₂ y₂ ≠ m₂} =
      (hbChannelKernel (hbgbcSingleKernel h₁ h₂) n₁ n₂ hn (code.enc m₁₀ m₂)).real
        (Prod.snd ⁻¹' {y₂ | code.dec₂ y₂ ≠ m₂})
    rw [measureReal_def, measureReal_def, ← Measure.map_apply measurable_snd hS, hmap_snd]
  exact hconv hn₂ pcode (hp2p_eq.trans_le hg₁_le)

/-- **Counterexample to un-prefixed `\eqref{eq:m1_ub}` (`k = 2`) under full-block `spcSet n₁ P`
when `p < 1`**: for any $0 < h_2$, $0 < \mathsf{P}$, $\varepsilon \in (0, 1/2)$, and constant
$C_0$, there exists an achievable `(n₁, 1)` code in `spcSet n₁ P` (concentrating energy in
coordinate `0` and placing zero energy in coordinates `1 .. n₁ - 1`) whose user-2 message size
$M_2$ strictly violates
$n_2 \mathsf{C}(h_2 \mathsf{P}) - \sqrt{n_2 \mathsf{V}(h_2 \mathsf{P})} Q^{-1}(\varepsilon) +
\frac{1}{2}\log_2 n_2 + C_0$ at $n_2 = 1$. -/
theorem exists_spcSet_exceeding_m2_singleUser_bound {h₁ h₂ P ε C₀ : ℝ}
    (hh₂ : 0 < h₂) (hP : 0 < P) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ∃ (n₁ M₂ : ℕ) (hn : 1 ≤ n₁),
      (1, M₂) ∈ AchievableMessageSizes (hbgbcSingleKernel h₁ h₂) n₁ 1 hn (spcSet n₁ P) ε ∧
      (1 : ℝ) * gaussianCap (h₂ * P) -
        Real.sqrt ((1 : ℝ) * shellDisp (h₂ * P)) * gaussianQInv ε +
        (1 / 2) * Real.logb 2 (1 : ℕ) + C₀ < Real.logb 2 M₂ := by
  let rhs : ℝ := (1 : ℝ) * gaussianCap (h₂ * P) -
    Real.sqrt ((1 : ℝ) * shellDisp (h₂ * P)) * gaussianQInv ε +
    (1 / 2) * Real.logb 2 (1 : ℕ) + C₀
  let k : ℕ := Nat.ceil (max 0 rhs) + 1
  let M₂ : ℕ := 2 ^ k
  have hM₂_pos : 0 < M₂ := pow_pos (by decide) k
  have hlog_M₂ : rhs < Real.logb 2 M₂ := by
    have hcast : (M₂ : ℝ) = (2 : ℝ) ^ k := by simp [M₂]
    rw [hcast, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    have hceil : max 0 rhs ≤ Nat.ceil (max 0 rhs) := Nat.le_ceil _
    have hk_r : (k : ℝ) = (Nat.ceil (max 0 rhs) : ℝ) + 1 := by simp [k]
    linarith [le_max_right 0 rhs]
  let d : ℝ := Real.sqrt (max 1 (2 * Real.log (1 / ε))) + 1
  have hd_pos : 0 < d := by positivity
  have hQd_le : 2 * gaussianQ d ≤ ε := by
    have hd_sq : 2 * Real.log (1 / ε) < d ^ 2 := by
      have h1 : Real.sqrt (max 1 (2 * Real.log (1 / ε))) < d := by dsimp only [d]; linarith
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (max 1 (2 * Real.log (1 / ε)))]) h1
      rw [Real.sq_sqrt (by positivity)] at hsq
      exact (le_max_right 1 _).trans_lt hsq
    have hexp_lt : Real.exp (-d ^ 2 / 2) < ε := by
      have hneg : -d ^ 2 / 2 < -Real.log (1 / ε) := by linarith
      have h1 : Real.exp (-d ^ 2 / 2) < Real.exp (-Real.log (1 / ε)) :=
        Real.exp_lt_exp.mpr hneg
      rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_one hε₀), one_div, inv_inv] at h1
      exact h1
    linarith [gaussianQ_le_half_mul_exp_neg_sq_div_two hd_pos.le]
  let A_max : ℝ := 2 * (M₂ : ℝ) * d / Real.sqrt h₂
  let n₁ : ℕ := max 2 (Nat.ceil (A_max ^ 2 / P) + 1)
  have hn : 1 ≤ n₁ := by omega
  let a : Fin M₂ → ℝ := fun m ↦ (2 * (m.1 : ℝ) * d) / Real.sqrt h₂
  let enc : Fin 1 → Fin M₂ → EuclideanSpace ℝ (Fin n₁) :=
    fun _ m ↦ zeroPadRight hn (WithLp.toLp 2 fun _ : Fin 1 ↦ a m)
  have henc_mem : ∀ m₁ m₂, enc m₁ m₂ ∈ spcSet n₁ P := fun _ m ↦ by
    rw [mem_spcSet_iff]
    dsimp only [enc]
    rw [norm_sq_zeroPadRight, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    change a m ^ 2 ≤ (n₁ : ℝ) * P
    have ham_le : |a m| ≤ A_max := by
      have hm_le : (m.1 : ℝ) ≤ M₂ := Nat.cast_le.mpr m.isLt.le
      rw [abs_of_nonneg (by dsimp only [a]; positivity)]
      dsimp only [a, A_max]
      gcongr
    have hsq_le : a m ^ 2 ≤ A_max ^ 2 := by
      rw [← sq_abs (a m), ← sq_abs A_max]
      exact pow_le_pow_left₀ (abs_nonneg _) (ham_le.trans (le_abs_self _)) 2
    have hn₁_ge : A_max ^ 2 / P ≤ n₁ := by
      have hceil : A_max ^ 2 / P ≤ Nat.ceil (A_max ^ 2 / P) := Nat.le_ceil _
      have hnat : Nat.ceil (A_max ^ 2 / P) + 1 ≤ n₁ := le_max_right _ _
      have hnat_r : (Nat.ceil (A_max ^ 2 / P) : ℝ) + 1 ≤ n₁ := by exact_mod_cast hnat
      linarith
    have := (div_le_iff₀ hP).mp hn₁_ge
    linarith
  let dec₂_idx : ℝ → ℕ := fun u ↦ min (M₂ - 1) (Nat.floor ((u + d) / (2 * d)))
  have hcoord0_meas : Measurable (fun y₂ : EuclideanSpace ℝ (Fin 1) ↦ y₂ 0) :=
    (measurable_pi_apply (0 : Fin 1)).comp (WithLp.measurable_ofLp 2 _)
  have hdec₂_meas : Measurable (fun y₂ : EuclideanSpace ℝ (Fin 1) ↦
      (⟨dec₂_idx (y₂ 0), Nat.lt_of_le_of_lt (Nat.min_le_left _ _)
        (Nat.sub_lt hM₂_pos zero_lt_one)⟩ : Fin M₂)) := by
    have hcoord : Measurable (fun y₂ : EuclideanSpace ℝ (Fin 1) ↦ (y₂ 0 + d) / (2 * d)) :=
      (hcoord0_meas.add_const d).div_const (2 * d)
    have hfl : Measurable (fun y₂ : EuclideanSpace ℝ (Fin 1) ↦
        ⌊(y₂ 0 + d) / (2 * d)⌋₊) := hcoord.nat_floor
    let toFin : ℕ → Fin M₂ := fun n ↦
      ⟨min (M₂ - 1) n, Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hM₂_pos zero_lt_one)⟩
    exact (Measurable.of_discrete (f := toFin)).comp hfl
  let code : HBCode n₁ 1 1 M₂ (spcSet n₁ P) :=
    { enc := enc
      enc_mem := henc_mem
      dec₁ := fun _ ↦ 0
      dec₁_measurable := measurable_const
      dec₂ := fun y₂ ↦ ⟨dec₂_idx (y₂ 0),
        Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hM₂_pos zero_lt_one)⟩
      dec₂_measurable := hdec₂_meas }
  refine ⟨n₁, M₂, hn, ⟨code, ?_⟩, hlog_M₂⟩
  have hsys_eq : sysErrProb (hbgbcSingleKernel h₁ h₂) hn code =
      errProb₂ (hbgbcSingleKernel h₁ h₂) hn code := by
    rw [sysErrProb_def, errProb₂_def]
    congr 1
    refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
    have hm₁ : m₁ = 0 := Subsingleton.elim m₁ 0
    subst hm₁
    congr 1
    ext y
    simp [code]
  rw [hsys_eq, errProb₂_def, Fin.sum_univ_one, Nat.cast_one, one_mul]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg M₂) hε₀.le ?_
  have hterm_le : ∀ m : Fin M₂,
      (hbChannelKernel (hbgbcSingleKernel h₁ h₂) n₁ 1 hn (code.enc 0 m)).real
        {y | code.dec₂ y.2 ≠ m} ≤ ε := by
    intro m
    have hmap_snd : (hbChannelKernel (hbgbcSingleKernel h₁ h₂) n₁ 1 hn (code.enc 0 m)).map
        (fun y ↦ y.2 0) = gaussianReal (2 * (m.1 : ℝ) * d) 1 := by
      have hm1 := hbChannelKernel_map_snd (hbgbcSingleKernel h₁ h₂) n₁ 1 hn
      have eval_eq : (hbChannelKernel (hbgbcSingleKernel h₁ h₂) n₁ 1 hn (code.enc 0 m)).map
          (fun y ↦ y.2 0) =
          (((hbChannelKernel (hbgbcSingleKernel h₁ h₂) n₁ 1 hn).map Prod.snd) (code.enc 0 m)).map
            (fun y₂ : EuclideanSpace ℝ (Fin 1) ↦ y₂ 0) := by
        rw [Kernel.map_apply _ measurable_snd, Measure.map_map hcoord0_meas measurable_snd]
        rfl
      rw [eval_eq, hm1, Kernel.map_apply _ (WithLp.measurable_toLp 2 _),
        Measure.map_map hcoord0_meas (WithLp.measurable_toLp 2 _)]
      have hcomp0 : ((fun y₂ : EuclideanSpace ℝ (Fin 1) ↦ y₂ 0) ∘ WithLp.toLp 2) =
          Function.eval (0 : Fin 1) := rfl
      rw [hcomp0, ← Kernel.map_apply _ (measurable_pi_apply (0 : Fin 1)),
        kernelPi_map_eval, Kernel.snd_eq, hbgbcSingleKernel_map_snd, Kernel.comap_apply,
        awgnSingleKernel_apply]
      have hcoord0 : code.enc 0 m (Fin.castLE hn 0) = a m := by
        dsimp only [code, enc]
        rw [zeroPadRight_castLE]
      rw [hcoord0]
      congr 1
      dsimp only [a]
      field_simp [(Real.sqrt_pos.mpr hh₂).ne']
    have hsub : {y : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin 1) | code.dec₂ y.2 ≠ m} ⊆
        (fun y ↦ y.2 0) ⁻¹' {u : ℝ | |u - 2 * (m.1 : ℝ) * d| ≥ d} := by
      intro y hy
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hy ⊢
      by_contra hlt
      push Not at hlt
      have habs := abs_lt.mp hlt
      have hlow : (m.1 : ℝ) ≤ (y.2 0 + d) / (2 * d) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hhigh : (y.2 0 + d) / (2 * d) < (m.1 : ℝ) + 1 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      have hnn : 0 ≤ (y.2 0 + d) / (2 * d) :=
        (Nat.cast_nonneg m.1).trans hlow
      have hfl_ge : m.1 ≤ Nat.floor ((y.2 0 + d) / (2 * d)) :=
        (Nat.le_floor_iff hnn).mpr hlow
      have hfl_lt : Nat.floor ((y.2 0 + d) / (2 * d)) < m.1 + 1 :=
        (Nat.floor_lt hnn).mpr (by exact_mod_cast hhigh)
      have hfl_eq : Nat.floor ((y.2 0 + d) / (2 * d)) = m.1 := by omega
      have hm_le : m.1 ≤ M₂ - 1 := Nat.le_sub_one_of_lt m.isLt
      have hidx : dec₂_idx (y.2 0) = m.1 := by
        simp [dec₂_idx, hfl_eq, Nat.min_eq_right hm_le]
      apply hy
      ext
      exact hidx
    have hmeas_proj : Measurable
        (fun y : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin 1) ↦ y.2 0) :=
      hcoord0_meas.comp measurable_snd
    have hmeas_tail : MeasurableSet {u : ℝ | |u - 2 * (m.1 : ℝ) * d| ≥ d} :=
      measurableSet_le measurable_const ((measurable_id.sub_const _).norm)
    calc (hbChannelKernel (hbgbcSingleKernel h₁ h₂) n₁ 1 hn (code.enc 0 m)).real
          {y | code.dec₂ y.2 ≠ m}
        ≤ (hbChannelKernel (hbgbcSingleKernel h₁ h₂) n₁ 1 hn (code.enc 0 m)).real
            ((fun y ↦ y.2 0) ⁻¹' {u : ℝ | |u - 2 * (m.1 : ℝ) * d| ≥ d}) :=
          measureReal_mono hsub
      _ = (gaussianReal (2 * (m.1 : ℝ) * d) 1).real {u : ℝ | |u - 2 * (m.1 : ℝ) * d| ≥ d} := by
          rw [measureReal_def, measureReal_def, ← Measure.map_apply hmeas_proj hmeas_tail,
            hmap_snd]
      _ = (gaussianReal 0 1).real {z : ℝ | |z| ≥ d} := by
          have hshift : gaussianReal (2 * (m.1 : ℝ) * d) 1 =
              (gaussianReal 0 1).map (fun z : ℝ ↦ 2 * (m.1 : ℝ) * d + z) := by
            rw [gaussianReal_map_const_add, zero_add]
          rw [hshift, measureReal_def, Measure.map_apply (measurable_const_add _) hmeas_tail,
            measureReal_def]
          congr 2
          ext z; simp
      _ ≤ 2 * gaussianQ d := by
          have hcov : {z : ℝ | |z| ≥ d} ⊆ Set.Iic (-d) ∪ (Neg.neg ⁻¹' Set.Iic (-d)) := by
            intro z hz
            simp only [Set.mem_ofPred_eq, ge_iff_le] at hz
            rcases le_abs.mp hz with h1 | h2
            · exact Or.inr (by simp; linarith)
            · exact Or.inl (by simp; linarith)
          have h1 : (gaussianReal 0 1).real (Set.Iic (-d)) = gaussianQ d := by
            rw [gaussianQ_eq_cdf_neg, cdf_eq_real]
          have h2 : (gaussianReal 0 1).real (Neg.neg ⁻¹' Set.Iic (-d)) = gaussianQ d := by
            have hneg_law : (gaussianReal 0 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
              simpa using gaussianReal_map_neg (μ := 0) (v := 1)
            rw [measureReal_def, ← Measure.map_apply measurable_neg measurableSet_Iic,
              hneg_law, ← measureReal_def, h1]
          calc (gaussianReal 0 1).real {z : ℝ | |z| ≥ d}
              ≤ (gaussianReal 0 1).real (Set.Iic (-d) ∪ (Neg.neg ⁻¹' Set.Iic (-d))) :=
                measureReal_mono hcov
            _ ≤ (gaussianReal 0 1).real (Set.Iic (-d)) +
                  (gaussianReal 0 1).real (Neg.neg ⁻¹' Set.Iic (-d)) := measureReal_union_le _ _
            _ = 2 * gaussianQ d := by rw [h1, h2]; ring
      _ ≤ ε := hQd_le
  calc ∑ m₂ : Fin M₂,
        (hbChannelKernel (hbgbcSingleKernel h₁ h₂) n₁ 1 hn (code.enc 0 m₂)).real
          {y | code.dec₂ y.2 ≠ m₂}
      ≤ ∑ _m₂ : Fin M₂, ε := Finset.sum_le_sum fun m _ ↦ hterm_le m
    _ = ε * (M₂ : ℝ) := by simp [mul_comm]

/-! ### Homogeneous and Heterogeneous Sato Outer Bounds (Corollary 1 and Theorem 1) -/

private lemma integrable_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    simp_rw [Finset.sum_insert ‹_›]
    exact (hf a).add ih

private lemma integrable_fintype_sum {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i : ι, f i ω) μ := by
  classical
  exact integrable_finset_sum_aux Finset.univ hf

private lemma integral_fintype_sum {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    (∫ ω, ∑ i : ι, f i ω ∂μ) = ∑ i : ι, ∫ ω, f i ω ∂μ := by
  classical
  have aux : ∀ s : Finset ι, (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a) (integrable_finset_sum_aux s hf), ih]
  exact aux Finset.univ

/-- **Corollary 1 (, `\eqref{eq:sum_rate_ub_hom}`,
`main.tex:202–207`)**: homogeneous-blocklength Sato-type sum-rate outer bound valid for all
`n₂ ≤ n₁`, `0 < h₁ ≤ h₂`, `0 < P`, and `0 < ε < 1 / 4`. -/
theorem homogeneous_sato_outer_bound {h₁ h₂ P ε : ℝ}
    (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂) (hP : 0 < P)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4) :
    ∃ (C_hom : ℝ) (N_hom : ℕ), 0 ≤ C_hom ∧ 1 ≤ N_hom ∧
      ∀ {n₁ n₂ M₁ M₂ : ℕ} (hn : n₂ ≤ n₁), N_hom ≤ n₁ →
        (M₁, M₂) ∈ AchievableMessageSizes (hbgbcSingleKernel h₁ h₂) n₁ n₂ hn (spcSet n₁ P) ε →
          Real.logb 2 M₁ + Real.logb 2 M₂ ≤
            (n₁ : ℝ) * gaussianCap (h₂ * P) -
              Real.sqrt ((n₁ : ℝ) * shellDisp (h₂ * P)) * gaussianQInv (2 * ε) +
              (1 / 2) * Real.logb 2 n₁ + C_hom := by
  have hh₂ : 0 < h₂ := hh₁.trans_le h12
  rcases singleUser_awgn_converse hh₂ hP (by linarith : 0 < 2 * ε) (by linarith : 2 * ε < 1 / 2)
    with ⟨C_hom, N_hom, hC_nn, hN_ge, hconv⟩
  refine ⟨C_hom, N_hom, hC_nn, hN_ge, ?_⟩
  intro n₁ n₂ M₁ M₂ hn hn₁ hach
  let a : ℝ := Real.sqrt (h₁ / h₂)
  let σ : ℝ := Real.sqrt (1 - h₁ / h₂)
  have hdiv0 : 0 ≤ h₁ / h₂ := div_nonneg hh₁.le hh₂.le
  have hdiv1 : h₁ / h₂ ≤ 1 := div_le_one_of_le₀ h12 hh₂.le
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a ≤ 1 := by
    dsimp only [a]; nlinarith [Real.sq_sqrt hdiv0, Real.sqrt_nonneg (h₁ / h₂)]
  have hSM : SameMarginals (correlatedHbgbcKernel h₁ h₂ a) (hbgbcSingleKernel h₁ h₂) :=
    sameMarginals_correlatedHbgbcKernel (abs_le.mpr ⟨by linarith, ha1⟩)
  have hach_n₁ : (M₁, M₂) ∈ AchievableMessageSizes (hbgbcSingleKernel h₁ h₂)
      n₁ n₁ le_rfl (spcSet n₁ P) ε :=
    achievableMessageSizes_mono_n₂ _ hn le_rfl _ _ hach
  have hach_V : (M₁, M₂) ∈ AchievableMessageSizes (correlatedHbgbcKernel h₁ h₂ a)
      n₁ n₁ le_rfl (spcSet n₁ P) (2 * ε) :=
    outer_bound_lemma hSM n₁ n₁ le_rfl (spcSet n₁ P) ε hach_n₁
  rcases hach_V with ⟨code, hcode⟩
  rcases code.messageSizes_pos with ⟨hM₁_pos, hM₂_pos⟩
  let μ_aux : Measure (Fin n₁ → ℝ) := Measure.pi fun _ : Fin n₁ ↦ gaussianReal 0 1
  let Ψ : EuclideanSpace ℝ (Fin n₁) × (Fin n₁ → ℝ) →
      EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₁) :=
    fun q ↦ (WithLp.toLp 2 (fun i : Fin n₁ ↦ a * q.1 i + σ * q.2 i), q.1)
  have hΨ_meas : Measurable Ψ := by
    refine Measurable.prodMk
      ((WithLp.measurable_toLp 2 (Fin n₁ → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_))
      measurable_fst
    have hq1 : Measurable (fun q : EuclideanSpace ℝ (Fin n₁) × (Fin n₁ → ℝ) ↦ q.1 i) :=
      (measurable_pi_apply i).comp
        ((WithLp.measurable_ofLp 2 (Fin n₁ → ℝ)).comp measurable_fst)
    have hq2 : Measurable (fun q : EuclideanSpace ℝ (Fin n₁) × (Fin n₁ → ℝ) ↦ q.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact (measurable_const.mul hq1).add (measurable_const.mul hq2)
  have hV_single : ∀ u : ℝ, correlatedHbgbcKernel h₁ h₂ a u =
      ((awgnSingleKernel h₂ u).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ (a * p.1 + σ * p.2, p.1)) := by
    intro u
    rcases lt_or_eq_of_le h12 with hlt | rfl
    · exact correlatedHbgbcKernel_rhoOpt_eq_comp hh₁.le hh₂ hlt u
    · have ha_one : a = 1 := by dsimp only [a]; rw [div_self hh₁.ne', Real.sqrt_one]
      have hσ_zero : σ = 0 := by dsimp only [σ]; rw [div_self hh₁.ne', sub_self, Real.sqrt_zero]
      rw [correlatedHbgbcKernel_apply]
      change (((gaussianReal 0 1).prod (gaussianReal 0 1)).map _) = _
      rw [ha_one, hσ_zero]
      have h1 : ((awgnSingleKernel h₁ u).prod (gaussianReal 0 1)).map
          (fun p : ℝ × ℝ ↦ (1 * p.1 + 0 * p.2, p.1)) =
          (awgnSingleKernel h₁ u).map (fun y ↦ (y, y)) := by
        have hcomp : (fun p : ℝ × ℝ ↦ (1 * p.1 + 0 * p.2, p.1)) =
            (fun y : ℝ ↦ (y, y)) ∘ Prod.fst := by ext p <;> simp
        rw [hcomp, ← Measure.map_map (by fun_prop) measurable_fst,
          show ((awgnSingleKernel h₁ u).prod (gaussianReal 0 1)).map Prod.fst =
            ((awgnSingleKernel h₁ u).prod (gaussianReal 0 1)).fst from rfl,
          Measure.fst_prod]
      have h2 : (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
          (fun z : ℝ × ℝ ↦ (Real.sqrt h₁ * u + z.1,
            Real.sqrt h₁ * u + 1 * z.1 + Real.sqrt (1 - 1 ^ 2) * z.2))) =
          (awgnSingleKernel h₁ u).map (fun y ↦ (y, y)) := by
        have hcomp : (fun z : ℝ × ℝ ↦ (Real.sqrt h₁ * u + z.1,
            Real.sqrt h₁ * u + 1 * z.1 + Real.sqrt (1 - 1 ^ 2) * z.2)) =
            (fun y : ℝ ↦ (y, y)) ∘ (fun z₁ : ℝ ↦ Real.sqrt h₁ * u + z₁) ∘ Prod.fst := by
          ext z <;> simp
        rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
          ← Measure.map_map (measurable_const_add _) measurable_fst,
          show ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Prod.fst =
            ((gaussianReal 0 1).prod (gaussianReal 0 1)).fst from rfl,
          Measure.fst_prod, gaussianReal_map_const_add, zero_add, awgnSingleKernel_apply]
      rw [h1, h2]
  have hfactor : ∀ x : EuclideanSpace ℝ (Fin n₁),
      hbChannelKernel (correlatedHbgbcKernel h₁ h₂ a) n₁ n₁ le_rfl x =
        ((p2pChannelKernel (awgnSingleKernel h₂) id x).prod μ_aux).map Ψ := fun x ↦ by
    let μ₁ : Fin n₁ → Measure ℝ := fun i ↦ awgnSingleKernel h₂ (x i)
    have hpi_zip : Measure.pi (fun i : Fin n₁ ↦ (μ₁ i).prod (gaussianReal 0 1)) =
        ((Measure.pi μ₁).prod μ_aux).map
          (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n₁)).symm :=
      (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n₁) μ₁ _).symm.map_eq.symm
    have hp2p_law : (p2pChannelKernel (awgnSingleKernel h₂) id x).prod μ_aux =
        ((Measure.pi μ₁).prod μ_aux).map (Prod.map (WithLp.toLp 2) id) := by
      rw [p2pChannelKernel_def, Kernel.map_apply _ (WithLp.measurable_toLp 2 _), kernelPi_apply,
        ← Measure.map_prod_map _ _ (WithLp.measurable_toLp 2 _) measurable_id, Measure.map_id]
      rfl
    have hpi_V : (Measure.pi fun i : Fin n₁ ↦ correlatedHbgbcKernel h₁ h₂ a (x i)) =
        (Measure.pi fun i : Fin n₁ ↦ (μ₁ i).prod (gaussianReal 0 1)).map
          (fun ω : Fin n₁ → ℝ × ℝ ↦ fun i : Fin n₁ ↦ (a * (ω i).1 + σ * (ω i).2, (ω i).1)) := by
      have hm : Measurable (fun p : ℝ × ℝ ↦ (a * p.1 + σ * p.2, p.1)) := by fun_prop
      simp_rw [hV_single]
      exact (Measure.pi_map_pi (fun _ ↦ hm.aemeasurable)).symm
    rw [hbChannelKernel_def, Kernel.map_apply _ (by fun_prop), kernelPi_apply]
    change (Measure.pi fun i : Fin n₁ ↦ correlatedHbgbcKernel h₁ h₂ a (x i)).map _ = _
    rw [hpi_V, hpi_zip,
      Measure.map_map (by fun_prop)
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n₁)).symm.measurable,
      Measure.map_map (by fun_prop) (by fun_prop),
      hp2p_law, Measure.map_map hΨ_meas (by fun_prop)]
    congr 1
  let finProdEquiv : Fin M₁ × Fin M₂ ≃ Fin (M₁ * M₂) := finProdFinEquiv
  let g_err : (Fin n₁ → ℝ) → ℝ := fun w ↦
    (∑ m : Fin (M₁ * M₂),
      (p2pChannelKernel (awgnSingleKernel h₂) id
        (code.enc (finProdEquiv.symm m).1 (finProdEquiv.symm m).2)).real
        {y₂ |
          let y := Ψ (y₂, w)
          code.dec₁ y.1 ≠ (finProdEquiv.symm m).1 ∨
            code.dec₂ y.2 ≠ (finProdEquiv.symm m).2}) / ((M₁ * M₂ : ℕ) : ℝ)
  have hg_int_le : ∃ w₀ : Fin n₁ → ℝ, g_err w₀ ≤ 2 * ε := by
    have hterm_meas : ∀ m : Fin (M₁ * M₂),
        MeasurableSet {q : EuclideanSpace ℝ (Fin n₁) × (Fin n₁ → ℝ) |
          code.dec₁ (Ψ q).1 ≠ (finProdEquiv.symm m).1 ∨
            code.dec₂ (Ψ q).2 ≠ (finProdEquiv.symm m).2} := fun m ↦
      ((MeasurableSet.singleton _).compl.preimage
        (code.dec₁_measurable.comp (measurable_fst.comp hΨ_meas))).union
        ((MeasurableSet.singleton _).compl.preimage
          (code.dec₂_measurable.comp (measurable_snd.comp hΨ_meas)))
    have hterm_eq : ∀ m : Fin (M₁ * M₂),
        Integrable (fun w : Fin n₁ → ℝ ↦
          (p2pChannelKernel (awgnSingleKernel h₂) id
            (code.enc (finProdEquiv.symm m).1 (finProdEquiv.symm m).2)).real
            {y₂ | code.dec₁ (Ψ (y₂, w)).1 ≠ (finProdEquiv.symm m).1 ∨
              code.dec₂ (Ψ (y₂, w)).2 ≠ (finProdEquiv.symm m).2}) μ_aux ∧
        (∫ w, (p2pChannelKernel (awgnSingleKernel h₂) id
            (code.enc (finProdEquiv.symm m).1 (finProdEquiv.symm m).2)).real
            {y₂ | code.dec₁ (Ψ (y₂, w)).1 ≠ (finProdEquiv.symm m).1 ∨
              code.dec₂ (Ψ (y₂, w)).2 ≠ (finProdEquiv.symm m).2} ∂μ_aux) =
          (hbChannelKernel (correlatedHbgbcKernel h₁ h₂ a) n₁ n₁ le_rfl
            (code.enc (finProdEquiv.symm m).1 (finProdEquiv.symm m).2)).real
            {y | code.dec₁ y.1 ≠ (finProdEquiv.symm m).1 ∨
              code.dec₂ y.2 ≠ (finProdEquiv.symm m).2} := by
      intro m
      let μY := p2pChannelKernel (awgnSingleKernel h₂) id
        (code.enc (finProdEquiv.symm m).1 (finProdEquiv.symm m).2)
      let E : Set (EuclideanSpace ℝ (Fin n₁) × (Fin n₁ → ℝ)) :=
        {q | code.dec₁ (Ψ q).1 ≠ (finProdEquiv.symm m).1 ∨
          code.dec₂ (Ψ q).2 ≠ (finProdEquiv.symm m).2}
      have hE : MeasurableSet E := hterm_meas m
      have hfn_meas : Measurable (fun w : Fin n₁ → ℝ ↦ μY.real ((fun y₂ ↦ (y₂, w)) ⁻¹' E)) := by
        have hlint := Measurable.lintegral_prod_left' (μ := μY)
          (measurable_const.indicator hE : Measurable (E.indicator (fun _ ↦ (1 : ℝ≥0∞))))
        have heq : (fun w : Fin n₁ → ℝ ↦ μY.real ((fun y₂ ↦ (y₂, w)) ⁻¹' E)) =
            fun w ↦ (∫⁻ y₂, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y₂, w) ∂μY).toReal := by
          ext w
          rw [measureReal_def]
          congr 1
          exact (lintegral_indicator_one
            (hE.preimage (measurable_id.prodMk measurable_const))).symm
        rw [heq]
        exact ENNReal.measurable_toReal.comp hlint
      have hint_w :
          Integrable (fun w : Fin n₁ → ℝ ↦ μY.real ((fun y₂ ↦ (y₂, w)) ⁻¹' E)) μ_aux :=
        Integrable.of_bound hfn_meas.aestronglyMeasurable 1
          (Eventually.of_forall fun _ ↦ by
            rw [Real.norm_of_nonneg measureReal_nonneg]
            exact measureReal_le_one)
      refine ⟨hint_w, ?_⟩
      have hprod_eval :
          (μY.prod μ_aux).real E = ∫ w, μY.real ((fun y₂ ↦ (y₂, w)) ⁻¹' E) ∂μ_aux := by
        rw [measureReal_def, Measure.prod_apply_symm hE,
          integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
            hfn_meas.aestronglyMeasurable]
        congr 1
        refine lintegral_congr fun w ↦ ?_
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μY _)]
      have hS_out : MeasurableSet
          {y : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₁) |
            code.dec₁ y.1 ≠ (finProdEquiv.symm m).1 ∨
              code.dec₂ y.2 ≠ (finProdEquiv.symm m).2} :=
        ((MeasurableSet.singleton _).compl.preimage
          (code.dec₁_measurable.comp measurable_fst)).union
          ((MeasurableSet.singleton _).compl.preimage (code.dec₂_measurable.comp measurable_snd))
      change ∫ w, μY.real ((fun y₂ ↦ (y₂, w)) ⁻¹' E) ∂μ_aux = _
      rw [← hprod_eval, hfactor, measureReal_def, measureReal_def, Measure.map_apply hΨ_meas hS_out]
      rfl
    have hg_int : Integrable g_err μ_aux :=
      (integrable_fintype_sum fun m ↦ (hterm_eq m).1).div_const _
    have hg_mean : ∫ w, g_err w ∂μ_aux =
        sysErrProb (correlatedHbgbcKernel h₁ h₂ a) le_rfl code := by
      dsimp only [g_err]
      rw [integral_div, integral_fintype_sum fun m ↦ (hterm_eq m).1]
      simp_rw [(hterm_eq _).2]
      rw [sysErrProb_def, Nat.cast_mul]
      congr 1
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv finProdEquiv.symm _ _ fun _ ↦ rfl
    by_contra hnot
    push Not at hnot
    have hpos_int : 0 < ∫ w, (g_err w - 2 * ε) ∂μ_aux := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun w ↦ sub_nonneg.mpr (hnot w).le)
        (hg_int.sub (integrable_const _))]
      have hsupp : Function.support (fun w ↦ g_err w - 2 * ε) = Set.univ := by
        ext w; simp [sub_ne_zero.mpr (hnot w).ne']
      rw [hsupp, measure_univ]; exact zero_lt_one
    rw [integral_sub hg_int (integrable_const _), integral_const, hg_mean] at hpos_int
    have huniv : μ_aux.real univ = 1 := by simp [measureReal_def]
    rw [huniv, one_smul] at hpos_int
    linarith
  rcases hg_int_le with ⟨w₀, hw₀⟩
  let dec_p2p : EuclideanSpace ℝ (Fin n₁) → Fin (M₁ * M₂) :=
    fun y₂ ↦ finProdEquiv (code.dec₁ (Ψ (y₂, w₀)).1, code.dec₂ (Ψ (y₂, w₀)).2)
  have hdec_meas : Measurable dec_p2p := by
    have hpair : Measurable (fun y₂ : EuclideanSpace ℝ (Fin n₁) ↦
        (code.dec₁ (Ψ (y₂, w₀)).1, code.dec₂ (Ψ (y₂, w₀)).2)) :=
      (code.dec₁_measurable.comp (measurable_fst.comp
        (hΨ_meas.comp (measurable_id.prodMk measurable_const)))).prodMk
        (code.dec₂_measurable.comp (measurable_snd.comp
          (hΨ_meas.comp (measurable_id.prodMk measurable_const))))
    exact (Measurable.of_discrete (f := finProdEquiv)).comp hpair
  let pcode : P2PCode n₁ (M₁ * M₂) (spcSet n₁ P) :=
    { enc := fun m ↦ code.enc (finProdEquiv.symm m).1 (finProdEquiv.symm m).2
      enc_mem := fun m ↦ code.enc_mem _ _
      dec := dec_p2p
      dec_measurable := hdec_meas }
  have hp2p_err : p2pErrProb (p2pChannelKernel (awgnSingleKernel h₂) id) pcode = g_err w₀ := by
    rw [p2pErrProb_def]
    dsimp only [g_err, pcode, dec_p2p]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1; ext y₂
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hne
      by_contra hboth
      push Not at hboth
      apply hne
      rw [hboth.1, hboth.2, Prod.mk.eta, finProdEquiv.apply_symm_apply]
    · intro hor h_eq
      have h_pair := congrArg finProdEquiv.symm h_eq
      rw [finProdEquiv.symm_apply_apply] at h_pair
      rcases hor with h1 | h2
      · exact h1 (congrArg Prod.fst h_pair)
      · exact h2 (congrArg Prod.snd h_pair)
  have hbound := hconv hn₁ pcode (hp2p_err.trans_le hw₀)
  have hlog_mul : Real.logb 2 ((M₁ * M₂ : ℕ) : ℝ) = Real.logb 2 M₁ + Real.logb 2 M₂ := by
    rw [Nat.cast_mul, Real.logb_mul (Nat.cast_pos.mpr hM₁_pos).ne' (Nat.cast_pos.mpr hM₂_pos).ne']
  linarith

/-- Per-codeword contrapositive for the heterogeneous cooperative Sato channel (`0 < h₁ < h₂`,
`0 < p < 1`, `0 < ε' < 1 / 2`): when `n₁` exceeds the explicit difference-of-squares threshold,
any codeword `x ∈ spcSet n₁ P` for which `log₂ γ` exceeds
`n₁ * satoCOpt h₁ h₂ p P - √(n₁ * satoVOpt h₁ h₂ p P) * Q⁻¹(ε')` suffers outage probability
strictly larger than `ε' - coopSatoOutageConst h₁ h₂ p P / √n₁`. -/
private lemma coop_codeword_outage_gt_of_rate_exceeded {n₁ n₂ : ℕ}
    (hn₁_pos_nat : 0 < n₁) (hn : n₂ ≤ n₁)
    {h₁ h₂ p P ε' γ : ℝ} (hh₁ : 0 < h₁) (h12 : h₁ < h₂)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hP : 0 < P)
    (hnp : (n₂ : ℝ) = p * (n₁ : ℝ))
    {x : EuclideanSpace ℝ (Fin n₁)} (hx : x ∈ spcSet n₁ P)
    (hε'₀ : 0 < ε') (hε'₁ : ε' < 1 / 2)
    (hR : max (|vRho2 h₁ h₂ P (rhoOpt h₁ h₂)| / (-cRho2 h₁ h₂ P (rhoOpt h₁ h₂)))
        ((((Real.logb 2 (Real.exp 1)) ^ 2 / (4 * (1 + h₂ * P) ^ 2)) * (4 * h₂)) /
          ((Real.logb 2 (Real.exp 1) / (2 * (1 + h₂ * P))) * h₂)) *
        gaussianQInv ε' ≤ Real.sqrt n₁ * Real.sqrt (satoVOpt h₁ h₂ p P))
    (hγ_gt : (n₁ : ℝ) * satoCOpt h₁ h₂ p P -
        Real.sqrt ((n₁ : ℝ) * satoVOpt h₁ h₂ p P) * gaussianQInv ε' < Real.logb 2 γ) :
    ε' - coopSatoOutageConst h₁ h₂ p P / Real.sqrt n₁ <
      (coopEffectiveKernel h₁ h₂ n₁ n₂ x).real
        {y | infoDensityBase2 (coopEffectiveDensity h₁ h₂ n₁ n₂)
          (coopEffectiveRefDensity h₁ h₂ n₁ n₂ P) x y ≤ Real.logb 2 γ} := by
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁_pos_nat
  have hh₂ : 0 < h₂ := hh₁.trans h12
  have hlog : 0 < Real.logb 2 (Real.exp 1) :=
    Real.logb_pos one_lt_two (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hQ_pos : 0 < gaussianQInv ε' := gaussianQInv_pos hε'₀ hε'₁
  have hVs_pos : 0 < satoVOpt h₁ h₂ p P := satoVOpt_pos hh₁ h12.le hp₀.le hp₁.le hP
  have hopt_h := (hRho_rhoOpt hh₁.le hh₂ h12).2.2
  have hc2_neg : cRho2 h₁ h₂ P (rhoOpt h₁ h₂) < 0 := by
    rw [cRho2_def, hopt_h]
    refine mul_neg_of_pos_of_neg (by positivity) ?_
    rw [sub_neg, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  let A_S : ℝ := -cRho2 h₁ h₂ P (rhoOpt h₁ h₂)
  have hAS_pos : 0 < A_S := neg_pos.mpr hc2_neg
  let A_Δ : ℝ := (Real.logb 2 (Real.exp 1) / (2 * (1 + h₂ * P))) * h₂
  have hAΔ_pos : 0 < A_Δ := by dsimp only [A_Δ]; positivity
  let B_S : ℝ := |vRho2 h₁ h₂ P (rhoOpt h₁ h₂)|
  let B_Δ : ℝ := ((Real.logb 2 (Real.exp 1)) ^ 2 / (4 * (1 + h₂ * P) ^ 2)) * (4 * h₂)
  have hBS_nn : 0 ≤ B_S := abs_nonneg _
  have hBΔ_pos : 0 < B_Δ := by dsimp only [B_Δ]; positivity
  let S₂ : ℝ := ‖suffixVec hn x‖ ^ 2
  let Δ_tot : ℝ := (n₁ : ℝ) * P - ‖x‖ ^ 2
  have hS₂_nn : 0 ≤ S₂ := sq_nonneg _
  have hΔ_nn : 0 ≤ Δ_tot := sub_nonneg.mpr (mem_spcSet_iff.mp hx)
  rcases coop_spc_outage_lower_bound hn₁_pos_nat hn hh₁ h12 hp₀ hp₁ hP hnp hx γ with
    ⟨hVx_pos, hbe_prob⟩
  let V_s : ℝ := (n₁ : ℝ) * satoVOpt h₁ h₂ p P
  have hVs_tot_pos : 0 < V_s := mul_pos hn₁_pos hVs_pos
  let V_x : ℝ := (n₁ : ℝ) * vRho1 h₁ h₂ p P (rhoOpt h₁ h₂) +
    vRho2 h₁ h₂ P (rhoOpt h₁ h₂) * S₂ - B_Δ * Δ_tot
  let μ_x : ℝ := (n₁ : ℝ) * satoCOpt h₁ h₂ p P + cRho2 h₁ h₂ P (rhoOpt h₁ h₂) * S₂ -
    A_Δ * Δ_tot
  -- Show `(√V_s - √V_x) * Q⁻¹(ε') ≤ A_S * S₂ + A_Δ * Δ_tot`!
  have hsqrt_diff : (Real.sqrt V_s - Real.sqrt V_x) * gaussianQInv ε' ≤
      A_S * S₂ + A_Δ * Δ_tot := by
    by_cases hle : V_s ≤ V_x
    · have hsub_np : Real.sqrt V_s - Real.sqrt V_x ≤ 0 :=
        sub_nonpos.mpr (Real.sqrt_le_sqrt hle)
      have h1 : (Real.sqrt V_s - Real.sqrt V_x) * gaussianQInv ε' ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hsub_np hQ_pos.le
      have h2 : 0 ≤ A_S * S₂ + A_Δ * Δ_tot := by positivity
      linarith
    · push Not at hle
      have hv1_ge : V_s ≤ (n₁ : ℝ) * vRho1 h₁ h₂ p P (rhoOpt h₁ h₂) :=
        mul_le_mul_of_nonneg_left (satoVOpt_le_vRho1_rhoOpt hh₁.le hh₂ h12 hp₁.le hP.le)
          hn₁_pos.le
      have hVs_sub_Vx : V_s - V_x ≤ B_S * S₂ + B_Δ * Δ_tot := by
        have hv2_ge : -B_S * S₂ ≤ vRho2 h₁ h₂ P (rhoOpt h₁ h₂) * S₂ := by
          have := neg_abs_le (vRho2 h₁ h₂ P (rhoOpt h₁ h₂))
          exact mul_le_mul_of_nonneg_right (by dsimp only [B_S]; linarith) hS₂_nn
        dsimp only [V_x]
        linarith
      have hden_pos : 0 < Real.sqrt V_s := Real.sqrt_pos.mpr hVs_tot_pos
      have hdiff_le : Real.sqrt V_s - Real.sqrt V_x ≤
          (B_S * S₂ + B_Δ * Δ_tot) / Real.sqrt V_s := by
        rw [le_div_iff₀ hden_pos]
        have hsq_id : (Real.sqrt V_s - Real.sqrt V_x) * (Real.sqrt V_s + Real.sqrt V_x) =
            V_s - V_x := by
          nlinarith [Real.sq_sqrt hVs_tot_pos.le, Real.sq_sqrt hVx_pos.le]
        calc (Real.sqrt V_s - Real.sqrt V_x) * Real.sqrt V_s
            ≤ (Real.sqrt V_s - Real.sqrt V_x) * (Real.sqrt V_s + Real.sqrt V_x) :=
              mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg V_x])
                (sub_nonneg.mpr (Real.sqrt_le_sqrt hle.le))
          _ = V_s - V_x := hsq_id
          _ ≤ B_S * S₂ + B_Δ * Δ_tot := hVs_sub_Vx
      have hRS : (B_S / A_S) * gaussianQInv ε' ≤ Real.sqrt V_s := by
        rw [Real.sqrt_mul hn₁_pos.le]
        exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hQ_pos.le).trans hR
      have hRΔ : (B_Δ / A_Δ) * gaussianQInv ε' ≤ Real.sqrt V_s := by
        rw [Real.sqrt_mul hn₁_pos.le]
        exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ_pos.le).trans hR
      have hBS_mul : B_S * S₂ * gaussianQInv ε' ≤ A_S * S₂ * Real.sqrt V_s := by
        have h1 := (div_le_iff₀' hAS_pos).mp
          ((mul_div_right_comm B_S (gaussianQInv ε') A_S).trans_le hRS)
        calc B_S * S₂ * gaussianQInv ε'
            = (B_S * gaussianQInv ε') * S₂ := by ring
          _ ≤ (A_S * Real.sqrt V_s) * S₂ := mul_le_mul_of_nonneg_right h1 hS₂_nn
          _ = A_S * S₂ * Real.sqrt V_s := by ring
      have hBΔ_mul : B_Δ * Δ_tot * gaussianQInv ε' ≤ A_Δ * Δ_tot * Real.sqrt V_s := by
        have h1 := (div_le_iff₀' hAΔ_pos).mp
          ((mul_div_right_comm B_Δ (gaussianQInv ε') A_Δ).trans_le hRΔ)
        calc B_Δ * Δ_tot * gaussianQInv ε'
            = (B_Δ * gaussianQInv ε') * Δ_tot := by ring
          _ ≤ (A_Δ * Real.sqrt V_s) * Δ_tot := mul_le_mul_of_nonneg_right h1 hΔ_nn
          _ = A_Δ * Δ_tot * Real.sqrt V_s := by ring
      calc (Real.sqrt V_s - Real.sqrt V_x) * gaussianQInv ε'
          ≤ ((B_S * S₂ + B_Δ * Δ_tot) / Real.sqrt V_s) * gaussianQInv ε' :=
            mul_le_mul_of_nonneg_right hdiff_le hQ_pos.le
        _ ≤ A_S * S₂ + A_Δ * Δ_tot := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
            calc (B_S * S₂ + B_Δ * Δ_tot) * gaussianQInv ε'
                = B_S * S₂ * gaussianQInv ε' + B_Δ * Δ_tot * gaussianQInv ε' := by ring
              _ ≤ A_S * S₂ * Real.sqrt V_s + A_Δ * Δ_tot * Real.sqrt V_s :=
                  add_le_add hBS_mul hBΔ_mul
              _ = (A_S * S₂ + A_Δ * Δ_tot) * Real.sqrt V_s := by ring
  have harg_lt : (μ_x - Real.logb 2 γ) / Real.sqrt V_x < gaussianQInv ε' := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hVx_pos)]
    dsimp only [μ_x, A_S, V_s] at hsqrt_diff hγ_gt ⊢
    linarith
  have hq_gt : ε' < gaussianQ ((μ_x - Real.logb 2 γ) / Real.sqrt V_x) := by
    rw [← gaussianQ_gaussianQInv hε'₀ (by linarith)]
    exact strictAnti_gaussianQ harg_lt
  change ε' - coopSatoOutageConst h₁ h₂ p P / Real.sqrt n₁ < _
  linarith

/-- **Cooperative Sato Sum-Rate Outer Bound (`\eqref{eq:sum_rate_ub}`, `main.tex:184, 391–485`)**:
for any $0 < h_1 \le h_2$, $p \in (0, 1]$, $0 < \mathsf{P}$, and $\varepsilon \in (0, 1/4)$, there
exist constants $C_{\mathrm{sum}} \ge 0$ and $N_{\mathrm{sum}} \ge 1$ depending only on
$(h_1, h_2, p, \mathsf{P}, \varepsilon)$ such that every achievable message-size pair $(M_1, M_2)$
at blocklengths $(n_1, n_2)$ with $n_2 = p n_1$ and $n_1 \ge N_{\mathrm{sum}}$ under the full-block
sum power constraint `spcSet n₁ P` satisfies
$$\log_2 M_1 + \log_2 M_2 \le n_1 \mathsf{C}_{\mathrm{s}}^*(h_1, h_2, p, \mathsf{P}) -
\sqrt{n_1 \mathsf{V}_{\mathrm{s}}^*(h_1, h_2, p, \mathsf{P})}\, Q^{-1}(2\varepsilon) +
\frac{1}{2}\log_2 n_1 + C_{\mathrm{sum}}.$$ -/
theorem cooperative_sato_sum_rate_bound {h₁ h₂ p P ε : ℝ}
    (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂) (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hP : 0 < P)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4) :
    ∃ (C_sum : ℝ) (N_sum : ℕ), 0 ≤ C_sum ∧ 1 ≤ N_sum ∧
      ∀ {n₁ n₂ M₁ M₂ : ℕ} (hn : n₂ ≤ n₁),
        (n₂ : ℝ) = p * (n₁ : ℝ) → N_sum ≤ n₁ →
        (M₁, M₂) ∈ AchievableMessageSizes (hbgbcSingleKernel h₁ h₂) n₁ n₂ hn (spcSet n₁ P) ε →
          Real.logb 2 M₁ + Real.logb 2 M₂ ≤
            (n₁ : ℝ) * satoCOpt h₁ h₂ p P -
              Real.sqrt ((n₁ : ℝ) * satoVOpt h₁ h₂ p P) * gaussianQInv (2 * ε) +
              (1 / 2) * Real.logb 2 n₁ + C_sum := by
  -- Handle `h₁ = h₂` or `p = 1` directly via `homogeneous_sato_outer_bound`!
  rcases eq_or_lt_of_le h12 with rfl | h12_lt
  · rcases homogeneous_sato_outer_bound hh₁ le_rfl hP hε₀ hε₁ with
      ⟨C_hom, N_hom, hC_nn, hN_ge, hhom⟩
    refine ⟨C_hom, N_hom, hC_nn, hN_ge, ?_⟩
    intro n₁ n₂ M₁ M₂ hn _ hn₁ hach
    have hC_eq : satoCOpt h₁ h₁ p P = gaussianCap (h₁ * P) := by
      rw [satoCOpt_def]; ring
    have hV_eq : satoVOpt h₁ h₁ p P = shellDisp (h₁ * P) := by
      rw [satoVOpt_def, satoVAddOpt_def, shellDisp_def]
      have hd : (1 + h₁ * P) ^ 2 ≠ 0 := by positivity
      split_ifs <;> (field_simp [hd]; ring)
    rw [hC_eq, hV_eq]
    exact hhom hn hn₁ hach
  rcases eq_or_lt_of_le hp₁ with rfl | hp₁_lt
  · rcases homogeneous_sato_outer_bound hh₁ h12 hP hε₀ hε₁ with
      ⟨C_hom, N_hom, hC_nn, hN_ge, hhom⟩
    refine ⟨C_hom, N_hom, hC_nn, hN_ge, ?_⟩
    intro n₁ n₂ M₁ M₂ hn _ hn₁ hach
    rcases sato_homogeneous_eq h₁ h₂ P with ⟨hC_eq, hV_eq⟩
    rw [hC_eq, hV_eq]
    exact hhom hn hn₁ hach
  -- Strictly heterogeneous case: `0 < h₁ < h₂` and `0 < p < 1`!
  have hh₂ : 0 < h₂ := hh₁.trans h12_lt
  let ε₂ : ℝ := 2 * ε
  have hε₂₀ : 0 < ε₂ := by dsimp only [ε₂]; linarith
  have hε₂₁ : ε₂ < 1 / 2 := by dsimp only [ε₂]; linarith
  let B_bar : ℝ := coopSatoOutageConst h₁ h₂ p P + 1
  have hB_pos : 0 < B_bar := by
    have := coopSatoOutageConst_nonneg hh₁.le hh₂.le hp₀ hp₁_lt hP.le
    dsimp only [B_bar]; linarith
  let a_ivl : ℝ := ε₂ / 2
  let b_ivl : ℝ := (ε₂ + 1 / 2) / 2
  have ha : 0 < a_ivl := by dsimp only [a_ivl]; linarith
  have hab : a_ivl ≤ b_ivl := by dsimp only [a_ivl, b_ivl]; linarith
  have hb : b_ivl < 1 := by dsimp only [b_ivl]; linarith
  rcases exists_lipschitz_gaussianQInv ha hab hb with ⟨L, hL_pos, hLip⟩
  let δ_margin : ℝ := min (ε₂ / 2) ((1 / 2 - ε₂) / 2)
  have hδ_pos : 0 < δ_margin := lt_min (by linarith) (by linarith)
  have hopt_h := (hRho_rhoOpt hh₁.le hh₂ h12_lt).2.2
  have hc2_neg : cRho2 h₁ h₂ P (rhoOpt h₁ h₂) < 0 := by
    rw [cRho2_def, hopt_h]
    refine mul_neg_of_pos_of_neg (by
      have := Real.logb_pos one_lt_two (Real.one_lt_exp_iff.mpr zero_lt_one); positivity) ?_
    rw [sub_neg, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hVs_pos : 0 < satoVOpt h₁ h₂ p P := satoVOpt_pos hh₁ h12_lt.le hp₀.le hp₁_lt.le hP
  have hQa_pos : 0 < gaussianQInv a_ivl :=
    gaussianQInv_pos ha (by dsimp only [a_ivl]; linarith)
  let R_coeff : ℝ := max (|vRho2 h₁ h₂ P (rhoOpt h₁ h₂)| / (-cRho2 h₁ h₂ P (rhoOpt h₁ h₂)))
    ((((Real.logb 2 (Real.exp 1)) ^ 2 / (4 * (1 + h₂ * P) ^ 2)) * (4 * h₂)) /
      ((Real.logb 2 (Real.exp 1) / (2 * (1 + h₂ * P))) * h₂))
  have hR_coeff_nn : 0 ≤ R_coeff :=
    le_max_of_le_left (div_nonneg (abs_nonneg _) (neg_pos.mpr hc2_neg).le)
  let R_pow : ℝ := (R_coeff * gaussianQInv a_ivl) / Real.sqrt (satoVOpt h₁ h₂ p P)
  have hR_nn : 0 ≤ R_pow := div_nonneg (mul_nonneg hR_coeff_nn hQa_pos.le) (Real.sqrt_nonneg _)
  let N_sum : ℕ := max 1 (max (Nat.ceil ((B_bar / δ_margin) ^ 2) + 1) (Nat.ceil (R_pow ^ 2) + 1))
  refine ⟨L * B_bar * Real.sqrt (satoVOpt h₁ h₂ p P), N_sum, by positivity, le_max_left _ _, ?_⟩
  intro n₁ n₂ M₁ M₂ hn hnp hn₁ hach
  have hn₁_pos_nat : 0 < n₁ := (Nat.zero_lt_one).trans_le ((le_max_left 1 _).trans hn₁)
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁_pos_nat
  -- Step 1: Same-Marginals Lemma (`outer_bound_lemma`) at `ρ₁ = rhoOpt h₁ h₂`!
  have hSM : SameMarginals (correlatedHbgbcKernel h₁ h₂ (rhoOpt h₁ h₂))
      (hbgbcSingleKernel h₁ h₂) := by
    rcases hRho_rhoOpt hh₁.le hh₂ h12_lt with ⟨h0, h1, _⟩
    exact sameMarginals_correlatedHbgbcKernel (abs_le.mpr ⟨by linarith, h1.le⟩)
  have hach_V : (M₁, M₂) ∈ AchievableMessageSizes
      (correlatedHbgbcKernel h₁ h₂ (rhoOpt h₁ h₂)) n₁ n₂ hn (spcSet n₁ P) ε₂ :=
    outer_bound_lemma hSM n₁ n₂ hn (spcSet n₁ P) ε hach
  rcases hach_V with ⟨code, hcode⟩
  rcases code.messageSizes_pos with ⟨hM₁_pos, hM₂_pos⟩
  have hM_pos : 0 < M₁ * M₂ := mul_pos hM₁_pos hM₂_pos
  have hM_r_pos : (0 : ℝ) < (M₁ * M₂ : ℕ) := Nat.cast_pos.mpr hM_pos
  -- Step 2: Derandomize auxiliary noise via `hbChannelKernel_rhoOpt_eq_map_coopEffectiveKernel`
  rcases hbChannelKernel_rhoOpt_eq_map_coopEffectiveKernel hh₁.le hh₂ h12_lt hn with
    ⟨Φ, hΦ_meas, hfactor⟩
  let μ_aux : Measure (Fin n₁ → ℝ) := Measure.pi fun _ : Fin n₁ ↦ gaussianReal 0 1
  let finProdEquiv : Fin M₁ × Fin M₂ ≃ Fin (M₁ * M₂) := finProdFinEquiv
  let g_err : (Fin n₁ → ℝ) → ℝ := fun w ↦
    (∑ m : Fin (M₁ * M₂),
      (coopEffectiveKernel h₁ h₂ n₁ n₂
        (code.enc (finProdEquiv.symm m).1 (finProdEquiv.symm m).2)).real
        {y_eff |
          let y := Φ (y_eff, w)
          code.dec₁ y.1 ≠ (finProdEquiv.symm m).1 ∨
            code.dec₂ y.2 ≠ (finProdEquiv.symm m).2}) / ((M₁ * M₂ : ℕ) : ℝ)
  have hg_int_le : ∃ w₀ : Fin n₁ → ℝ, g_err w₀ ≤ ε₂ := by
    have hterm_meas : ∀ m : Fin (M₁ * M₂),
        MeasurableSet {q : EuclideanSpace ℝ (Fin n₁) × (Fin n₁ → ℝ) |
          code.dec₁ (Φ q).1 ≠ (finProdEquiv.symm m).1 ∨
            code.dec₂ (Φ q).2 ≠ (finProdEquiv.symm m).2} := fun m ↦
      ((MeasurableSet.singleton _).compl.preimage
        (code.dec₁_measurable.comp (measurable_fst.comp hΦ_meas))).union
        ((MeasurableSet.singleton _).compl.preimage
          (code.dec₂_measurable.comp (measurable_snd.comp hΦ_meas)))
    have hterm_eq : ∀ m : Fin (M₁ * M₂),
        Integrable (fun w : Fin n₁ → ℝ ↦
          (coopEffectiveKernel h₁ h₂ n₁ n₂
            (code.enc (finProdEquiv.symm m).1 (finProdEquiv.symm m).2)).real
            {y_eff | code.dec₁ (Φ (y_eff, w)).1 ≠ (finProdEquiv.symm m).1 ∨
              code.dec₂ (Φ (y_eff, w)).2 ≠ (finProdEquiv.symm m).2}) μ_aux ∧
        (∫ w, (coopEffectiveKernel h₁ h₂ n₁ n₂
            (code.enc (finProdEquiv.symm m).1 (finProdEquiv.symm m).2)).real
            {y_eff | code.dec₁ (Φ (y_eff, w)).1 ≠ (finProdEquiv.symm m).1 ∨
              code.dec₂ (Φ (y_eff, w)).2 ≠ (finProdEquiv.symm m).2} ∂μ_aux) =
          (hbChannelKernel (correlatedHbgbcKernel h₁ h₂ (rhoOpt h₁ h₂)) n₁ n₂ hn
            (code.enc (finProdEquiv.symm m).1 (finProdEquiv.symm m).2)).real
            {y | code.dec₁ y.1 ≠ (finProdEquiv.symm m).1 ∨
              code.dec₂ y.2 ≠ (finProdEquiv.symm m).2} := by
      intro m
      let μY := coopEffectiveKernel h₁ h₂ n₁ n₂
        (code.enc (finProdEquiv.symm m).1 (finProdEquiv.symm m).2)
      let E : Set (EuclideanSpace ℝ (Fin n₁) × (Fin n₁ → ℝ)) :=
        {q | code.dec₁ (Φ q).1 ≠ (finProdEquiv.symm m).1 ∨
          code.dec₂ (Φ q).2 ≠ (finProdEquiv.symm m).2}
      have hE : MeasurableSet E := hterm_meas m
      have hfn_meas :
          Measurable (fun w : Fin n₁ → ℝ ↦ μY.real ((fun y_eff ↦ (y_eff, w)) ⁻¹' E)) := by
        have hlint := Measurable.lintegral_prod_left' (μ := μY)
          (measurable_const.indicator hE : Measurable (E.indicator (fun _ ↦ (1 : ℝ≥0∞))))
        have heq : (fun w : Fin n₁ → ℝ ↦ μY.real ((fun y_eff ↦ (y_eff, w)) ⁻¹' E)) =
            fun w ↦ (∫⁻ y_eff, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y_eff, w) ∂μY).toReal := by
          ext w
          rw [measureReal_def]
          congr 1
          exact (lintegral_indicator_one
            (hE.preimage (measurable_id.prodMk measurable_const))).symm
        rw [heq]
        exact ENNReal.measurable_toReal.comp hlint
      have hint_w :
          Integrable (fun w : Fin n₁ → ℝ ↦ μY.real ((fun y_eff ↦ (y_eff, w)) ⁻¹' E)) μ_aux :=
        Integrable.of_bound hfn_meas.aestronglyMeasurable 1
          (Eventually.of_forall fun _ ↦ by
            rw [Real.norm_of_nonneg measureReal_nonneg]
            exact measureReal_le_one)
      refine ⟨hint_w, ?_⟩
      have hprod_eval :
          (μY.prod μ_aux).real E = ∫ w, μY.real ((fun y_eff ↦ (y_eff, w)) ⁻¹' E) ∂μ_aux := by
        rw [measureReal_def, Measure.prod_apply_symm hE,
          integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
            hfn_meas.aestronglyMeasurable]
        congr 1
        refine lintegral_congr fun w ↦ ?_
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μY _)]
      have hS_out : MeasurableSet
          {y : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) |
            code.dec₁ y.1 ≠ (finProdEquiv.symm m).1 ∨
              code.dec₂ y.2 ≠ (finProdEquiv.symm m).2} :=
        ((MeasurableSet.singleton _).compl.preimage
          (code.dec₁_measurable.comp measurable_fst)).union
          ((MeasurableSet.singleton _).compl.preimage (code.dec₂_measurable.comp measurable_snd))
      change ∫ w, μY.real ((fun y_eff ↦ (y_eff, w)) ⁻¹' E) ∂μ_aux = _
      rw [← hprod_eval, hfactor, measureReal_def, measureReal_def, Measure.map_apply hΦ_meas hS_out]
      rfl
    have hg_int : Integrable g_err μ_aux :=
      (integrable_fintype_sum fun m ↦ (hterm_eq m).1).div_const _
    have hg_mean : ∫ w, g_err w ∂μ_aux =
        sysErrProb (correlatedHbgbcKernel h₁ h₂ (rhoOpt h₁ h₂)) hn code := by
      dsimp only [g_err]
      rw [integral_div, integral_fintype_sum fun m ↦ (hterm_eq m).1]
      simp_rw [(hterm_eq _).2]
      rw [sysErrProb_def, Nat.cast_mul]
      congr 1
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv finProdEquiv.symm _ _ fun _ ↦ rfl
    by_contra hnot
    push Not at hnot
    have hpos_int : 0 < ∫ w, (g_err w - ε₂) ∂μ_aux := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun w ↦ sub_nonneg.mpr (hnot w).le)
        (hg_int.sub (integrable_const _))]
      have hsupp : Function.support (fun w ↦ g_err w - ε₂) = Set.univ := by
        ext w; simp [sub_ne_zero.mpr (hnot w).ne']
      rw [hsupp, measure_univ]; exact zero_lt_one
    rw [integral_sub hg_int (integrable_const _), integral_const, hg_mean] at hpos_int
    have huniv : μ_aux.real univ = 1 := by simp [measureReal_def]
    rw [huniv, one_smul] at hpos_int
    linarith
  rcases hg_int_le with ⟨w₀, hw₀⟩
  let enc_coop : Fin (M₁ * M₂) → EuclideanSpace ℝ (Fin n₁) :=
    fun m ↦ code.enc (finProdEquiv.symm m).1 (finProdEquiv.symm m).2
  let dec_coop : EuclideanSpace ℝ (Fin n₁) → Fin (M₁ * M₂) :=
    fun y_eff ↦ finProdEquiv (code.dec₁ (Φ (y_eff, w₀)).1, code.dec₂ (Φ (y_eff, w₀)).2)
  have hdec_meas : Measurable dec_coop := by
    have hpair : Measurable (fun y_eff : EuclideanSpace ℝ (Fin n₁) ↦
        (code.dec₁ (Φ (y_eff, w₀)).1, code.dec₂ (Φ (y_eff, w₀)).2)) :=
      (code.dec₁_measurable.comp (measurable_fst.comp
        (hΦ_meas.comp (measurable_id.prodMk measurable_const)))).prodMk
        (code.dec₂_measurable.comp (measurable_snd.comp
          (hΦ_meas.comp (measurable_id.prodMk measurable_const))))
    exact (Measurable.of_discrete (f := finProdEquiv)).comp hpair
  have hcoop_err : (∑ m : Fin (M₁ * M₂),
      (coopEffectiveKernel h₁ h₂ n₁ n₂ (enc_coop m)).real {y_eff | dec_coop y_eff ≠ m}) /
        ((M₁ * M₂ : ℕ) : ℝ) = g_err w₀ := by
    dsimp only [g_err, enc_coop, dec_coop]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1; ext y_eff
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hne
      by_contra hboth
      push Not at hboth
      apply hne
      rw [hboth.1, hboth.2, Prod.mk.eta, finProdEquiv.apply_symm_apply]
    · intro hor h_eq
      have h_pair := congrArg finProdEquiv.symm h_eq
      rw [finProdEquiv.symm_apply_apply] at h_pair
      rcases hor with h1 | h2
      · exact h1 (congrArg Prod.fst h_pair)
      · exact h2 (congrArg Prod.snd h_pair)
  -- Step 3: Apply Hayashi's information-spectrum converse on `coopEffectiveKernel`!
  let γ : ℝ := ((M₁ * M₂ : ℕ) : ℝ) / Real.sqrt n₁
  have hγ_pos : 0 < γ := div_pos hM_r_pos (Real.sqrt_pos.mpr hn₁_pos)
  have hv_ne : ∀ i : Fin n₁,
      Real.toNNReal (1 + coopGainProfile h₁ h₂ n₂ i * P) ≠ 0 := fun i ↦ by
    have hg_nn : 0 ≤ coopGainProfile h₁ h₂ n₂ i := by
      rw [coopGainProfile_def]; split_ifs <;> [exact hh₂.le; exact hh₁.le]
    have : 0 < 1 + coopGainProfile h₁ h₂ n₂ i * P := by
      have := mul_nonneg hg_nn hP.le; linarith
    exact (Real.toNNReal_pos.mpr this).ne'
  have hHayashi := hayashi_info_spectrum_converse
    (μ := blockVolume n₁)
    (p := coopEffectiveDensity h₁ h₂ n₁ n₂)
    (q := coopEffectiveRefDensity h₁ h₂ n₁ n₂ P)
    (fun x ↦ Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_gaussianPDFReal _ _).comp
        ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)))
    (Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_gaussianPDFReal _ _).comp
        ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)))
    (fun x y ↦ Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ _ _)
    (fun y ↦ Finset.prod_pos fun i _ ↦ gaussianPDFReal_pos _ _ _ (hv_ne i))
    (coopEffectiveKernel_eq_withDensity h₁ h₂ n₁ n₂)
    (coopEffectiveRefMeasure_eq_withDensity hh₁.le hh₂.le hP.le n₁ n₂)
    hM_pos enc_coop hdec_meas hγ_pos
  have hγ_div : γ / ((M₁ * M₂ : ℕ) : ℝ) = 1 / Real.sqrt n₁ := by
    dsimp only [γ]; field_simp [hM_r_pos.ne']
  have hOut_avg : ((∑ m : Fin (M₁ * M₂),
      (coopEffectiveKernel h₁ h₂ n₁ n₂ (enc_coop m)).real
        {y | infoDensityBase2 (coopEffectiveDensity h₁ h₂ n₁ n₂)
          (coopEffectiveRefDensity h₁ h₂ n₁ n₂ P) (enc_coop m) y ≤ Real.logb 2 γ}) /
        ((M₁ * M₂ : ℕ) : ℝ)) ≤ ε₂ + 1 / Real.sqrt n₁ := by
    linarith [hHayashi, hcoop_err, hw₀, hγ_div]
  -- Step 4: Contrapositive rate bound + Lipschitz Taylor step on `gaussianQInv`!
  have hB_sqrt_le : B_bar / Real.sqrt n₁ ≤ δ_margin := by
    have hn_ge : (B_bar / δ_margin) ^ 2 < n₁ := by
      have hceil : (B_bar / δ_margin) ^ 2 ≤ Nat.ceil ((B_bar / δ_margin) ^ 2) := Nat.le_ceil _
      have hnat : Nat.ceil ((B_bar / δ_margin) ^ 2) + 1 ≤ n₁ :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hn₁)
      have hnat_r : (Nat.ceil ((B_bar / δ_margin) ^ 2) : ℝ) + 1 ≤ n₁ := by exact_mod_cast hnat
      linarith
    have hsqrt_gt : B_bar / δ_margin < Real.sqrt n₁ := by
      rw [← Real.sqrt_sq (div_nonneg hB_pos.le hδ_pos.le)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hn_ge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hn₁_pos)]
    rw [div_lt_iff₀ hδ_pos] at hsqrt_gt
    linarith
  have hR_sqrt_le : R_pow ≤ Real.sqrt n₁ := by
    have hn_ge : R_pow ^ 2 < n₁ := by
      have hceil : R_pow ^ 2 ≤ Nat.ceil (R_pow ^ 2) := Nat.le_ceil _
      have hnat : Nat.ceil (R_pow ^ 2) + 1 ≤ n₁ :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hn₁)
      have hnat_r : (Nat.ceil (R_pow ^ 2) : ℝ) + 1 ≤ n₁ := by exact_mod_cast hnat
      linarith
    rw [← Real.sqrt_sq hR_nn]
    exact (Real.sqrt_lt_sqrt (sq_nonneg _) hn_ge).le
  let ε' : ℝ := ε₂ + B_bar / Real.sqrt n₁
  have hε'_mem : ε' ∈ Set.Icc a_ivl b_ivl := by
    refine ⟨?_, ?_⟩
    · have : 0 ≤ B_bar / Real.sqrt n₁ := by positivity
      dsimp only [ε', a_ivl]; linarith
    · have : B_bar / Real.sqrt n₁ ≤ (1 / 2 - ε₂) / 2 := hB_sqrt_le.trans (min_le_right _ _)
      dsimp only [ε', b_ivl]; linarith
  have hε₂_mem : ε₂ ∈ Set.Icc a_ivl b_ivl :=
    ⟨by dsimp only [a_ivl]; linarith, by dsimp only [b_ivl]; linarith⟩
  have hε'_pos : 0 < ε' := ha.trans_le hε'_mem.1
  have hε'_lt_half : ε' < 1 / 2 := hε'_mem.2.trans_lt (by dsimp only [b_ivl]; linarith)
  have hQε'_le_Qa : gaussianQInv ε' ≤ gaussianQInv a_ivl :=
    antitoneOn_gaussianQInv ⟨ha, by dsimp only [a_ivl]; linarith⟩
      ⟨hε'_pos, by linarith⟩ hε'_mem.1
  have hR_cond : R_coeff * gaussianQInv ε' ≤
      Real.sqrt n₁ * Real.sqrt (satoVOpt h₁ h₂ p P) := by
    have hR_mul : R_coeff * gaussianQInv a_ivl ≤
        Real.sqrt n₁ * Real.sqrt (satoVOpt h₁ h₂ p P) := by
      have := (div_le_iff₀ (Real.sqrt_pos.mpr hVs_pos)).mp hR_sqrt_le
      linarith
    exact (mul_le_mul_of_nonneg_left hQε'_le_Qa hR_coeff_nn).trans hR_mul
  have hγ_bound : Real.logb 2 γ ≤
      (n₁ : ℝ) * satoCOpt h₁ h₂ p P -
        Real.sqrt ((n₁ : ℝ) * satoVOpt h₁ h₂ p P) * gaussianQInv ε' := by
    by_contra hgt
    push Not at hgt
    have hsum_gt : ((M₁ * M₂ : ℕ) : ℝ) *
        (ε' - coopSatoOutageConst h₁ h₂ p P / Real.sqrt n₁) <
        ∑ m : Fin (M₁ * M₂), (coopEffectiveKernel h₁ h₂ n₁ n₂ (enc_coop m)).real
          {y | infoDensityBase2 (coopEffectiveDensity h₁ h₂ n₁ n₂)
            (coopEffectiveRefDensity h₁ h₂ n₁ n₂ P) (enc_coop m) y ≤ Real.logb 2 γ} := by
      have hnonempty : (Finset.univ : Finset (Fin (M₁ * M₂))).Nonempty :=
        ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩
      calc ((M₁ * M₂ : ℕ) : ℝ) * (ε' - coopSatoOutageConst h₁ h₂ p P / Real.sqrt n₁)
          = ∑ _m : Fin (M₁ * M₂), (ε' - coopSatoOutageConst h₁ h₂ p P / Real.sqrt n₁) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ < _ := Finset.sum_lt_sum_of_nonempty hnonempty fun m _ ↦
              coop_codeword_outage_gt_of_rate_exceeded hn₁_pos_nat hn hh₁ h12_lt hp₀ hp₁_lt hP
                hnp (code.enc_mem _ _) hε'_pos hε'_lt_half hR_cond hgt
    have havg_gt := (lt_div_iff₀' hM_r_pos).mpr hsum_gt
    dsimp only [ε', B_bar] at havg_gt
    linarith [add_div (coopSatoOutageConst h₁ h₂ p P) 1 (Real.sqrt n₁)]
  have hlip_bound := hLip ε' hε'_mem ε₂ hε₂_mem
  have habs_ε : |ε' - ε₂| = B_bar / Real.sqrt n₁ := by
    have : ε' - ε₂ = B_bar / Real.sqrt n₁ := by dsimp only [ε']; ring
    rw [this, abs_of_nonneg (by positivity)]
  have hqinv_sub : gaussianQInv ε₂ - L * (B_bar / Real.sqrt n₁) ≤ gaussianQInv ε' := by
    have := (abs_sub_le_iff.mp hlip_bound).2
    rw [habs_ε] at this
    linarith
  have hden_pos : 0 < Real.sqrt ((n₁ : ℝ) * satoVOpt h₁ h₂ p P) :=
    Real.sqrt_pos.mpr (mul_pos hn₁_pos hVs_pos)
  have hmul : (gaussianQInv ε₂ - L * (B_bar / Real.sqrt n₁)) *
      Real.sqrt ((n₁ : ℝ) * satoVOpt h₁ h₂ p P) ≤
      gaussianQInv ε' * Real.sqrt ((n₁ : ℝ) * satoVOpt h₁ h₂ p P) :=
    mul_le_mul_of_nonneg_right hqinv_sub hden_pos.le
  have hsqrt_cancel : (L * (B_bar / Real.sqrt n₁)) *
      Real.sqrt ((n₁ : ℝ) * satoVOpt h₁ h₂ p P) =
      L * B_bar * Real.sqrt (satoVOpt h₁ h₂ p P) := by
    rw [Real.sqrt_mul hn₁_pos.le]
    field_simp [(Real.sqrt_pos.mpr hn₁_pos).ne']
  have hlog_γ : Real.logb 2 γ =
      Real.logb 2 M₁ + Real.logb 2 M₂ - (1 / 2) * Real.logb 2 n₁ := by
    dsimp only [γ]
    rw [Real.logb_div hM_r_pos.ne' (Real.sqrt_pos.mpr hn₁_pos).ne',
      Nat.cast_mul, Real.logb_mul (Nat.cast_pos.mpr hM₁_pos).ne' (Nat.cast_pos.mpr hM₂_pos).ne',
      Real.sqrt_eq_rpow]
    simp only [Real.logb, Real.log_rpow hn₁_pos]
    ring
  dsimp only [ε₂] at hmul
  linarith

/-- **Theorem 1 (, `\eqref{eq:m1_ub}` and
`\eqref{eq:sum_rate_ub}`, `main.tex:180–196`)**: Sato-type finite-blocklength outer bound for the
two-user HB-GBC with $0 < h_1 \le h_2$, $p \in (0, 1]$, $0 < \mathsf{P}$, and
$\varepsilon \in (0, 1/4)$.

On the full-block sum power constraint `spcSet n₁ P`, every achievable message-size pair
`(M₁, M₂)` at `(n₁, n₂)` with `n₂ = p n₁` and `n₂ ≥ N₀` simultaneously satisfies:
1. User-1 single-user bound `\eqref{eq:m1_ub}` (`k = 1`) at power `P`;
2. Unconditional user-2 single-user bound at effective prefix power `P / p` (matching `P` when
   `p = 1`), and user-2 bound `\eqref{eq:m1_ub}` (`k = 2`) at power `P` whenever codewords also
   satisfy the `n₂`-prefix power bound `prefixSpcSet n₁ n₂ hn P P`;
3. Cooperative Sato sum-rate bound `\eqref{eq:sum_rate_ub}` unconditionally on `spcSet n₁ P`. -/
theorem heterogeneous_sato_outer_bound {h₁ h₂ p P ε : ℝ}
    (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂) (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hP : 0 < P)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4) :
    ∃ (C₀ : ℝ) (N₀ : ℕ), 0 ≤ C₀ ∧ 1 ≤ N₀ ∧
      ∀ {n₁ n₂ M₁ M₂ : ℕ} (hn : n₂ ≤ n₁),
        (n₂ : ℝ) = p * (n₁ : ℝ) → N₀ ≤ n₂ →
        ((M₁, M₂) ∈ AchievableMessageSizes (hbgbcSingleKernel h₁ h₂) n₁ n₂ hn (spcSet n₁ P) ε →
          Real.logb 2 M₁ ≤ (n₁ : ℝ) * gaussianCap (h₁ * P) -
            Real.sqrt ((n₁ : ℝ) * shellDisp (h₁ * P)) * gaussianQInv ε +
            (1 / 2) * Real.logb 2 n₁ + C₀ ∧
          Real.logb 2 M₂ ≤ (n₂ : ℝ) * gaussianCap (h₂ * (P / p)) -
            Real.sqrt ((n₂ : ℝ) * shellDisp (h₂ * (P / p))) * gaussianQInv ε +
            (1 / 2) * Real.logb 2 n₂ + C₀ ∧
          Real.logb 2 M₁ + Real.logb 2 M₂ ≤
            (n₁ : ℝ) * satoCOpt h₁ h₂ p P -
              Real.sqrt ((n₁ : ℝ) * satoVOpt h₁ h₂ p P) * gaussianQInv (2 * ε) +
              (1 / 2) * Real.logb 2 n₁ + C₀) ∧
        ((M₁, M₂) ∈ AchievableMessageSizes (hbgbcSingleKernel h₁ h₂) n₁ n₂ hn
            (prefixSpcSet n₁ n₂ hn P P) ε →
          Real.logb 2 M₂ ≤ (n₂ : ℝ) * gaussianCap (h₂ * P) -
            Real.sqrt ((n₂ : ℝ) * shellDisp (h₂ * P)) * gaussianQInv ε +
            (1 / 2) * Real.logb 2 n₂ + C₀) := by
  have hh₂ : 0 < h₂ := hh₁.trans_le h12
  have hε_half : ε < 1 / 2 := by linarith
  rcases hb_user1_rate_converse (h₂ := h₂) hh₁ hP hε₀ hε_half with ⟨C₁, N₁, hC₁, hN₁, h1⟩
  rcases hb_user2_rate_converse (h₁ := h₁) (P := P) hh₂ (div_pos hP hp₀) hε₀ hε_half with
    ⟨C₂_div, N₂_div, hC₂_div, hN₂_div, h2_div⟩
  rcases hb_user2_rate_converse (h₁ := h₁) (P := P) hh₂ hP hε₀ hε_half with
    ⟨C₂_pref, N₂_pref, hC₂_pref, hN₂_pref, h2_pref⟩
  rcases cooperative_sato_sum_rate_bound hh₁ h12 hp₀ hp₁ hP hε₀ hε₁ with
    ⟨C_sum, N_sum, hC_sum, hN_sum, hsum⟩
  let C₀ : ℝ := max (max C₁ C₂_div) (max C₂_pref C_sum)
  let N₀ : ℕ := max (max N₁ N₂_div) (max N₂_pref N_sum)
  have hC₀_nn : 0 ≤ C₀ := le_max_of_le_left (le_max_of_le_left hC₁)
  have hN₀_ge : 1 ≤ N₀ := le_trans hN₁ (le_max_of_le_left (le_max_left _ _))
  refine ⟨C₀, N₀, hC₀_nn, hN₀_ge, ?_⟩
  intro n₁ n₂ M₁ M₂ hn hnp hn₂_ge
  have hn₁_ge : N₀ ≤ n₁ := hn₂_ge.trans hn
  have hC₁_le : C₁ ≤ C₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hC₂d_le : C₂_div ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hC₂p_le : C₂_pref ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hCs_le : C_sum ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hN₁_le : N₁ ≤ n₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans hn₁_ge
  have hN₂d_le : N₂_div ≤ n₂ := ((le_max_right _ _).trans (le_max_left _ _)).trans hn₂_ge
  have hN₂p_le : N₂_pref ≤ n₂ := ((le_max_left _ _).trans (le_max_right _ _)).trans hn₂_ge
  have hNs_le : N_sum ≤ n₁ := ((le_max_right _ _).trans (le_max_right _ _)).trans hn₁_ge
  refine ⟨fun hach ↦ ⟨?_, ?_, ?_⟩, fun hach_pref ↦ ?_⟩
  · linarith [h1 hn hN₁_le hach]
  · have hach_div : (M₁, M₂) ∈ AchievableMessageSizes (hbgbcSingleKernel h₁ h₂) n₁ n₂ hn
        (prefixSpcSet n₁ n₂ hn P (P / p)) ε := by
      rcases hach with ⟨code, hcode⟩
      exact ⟨{ enc := code.enc
               enc_mem := fun m₁ m₂ ↦ spcSet_subset_prefixSpcSet_div hn hp₀ hnp (code.enc_mem m₁ m₂)
               dec₁ := code.dec₁
               dec₁_measurable := code.dec₁_measurable
               dec₂ := code.dec₂
               dec₂_measurable := code.dec₂_measurable }, hcode⟩
    linarith [h2_div hn hN₂d_le hach_div]
  · linarith [hsum hn hnp hNs_le hach]
  · linarith [h2_pref hn hN₂p_le hach_pref]

/-- Joint non-vacuity witness for **Theorem 1** (`heterogeneous_sato_outer_bound`):
on the strictly heterogeneous HB-GBC `(h₁, h₂) = (4, 8)`, `p = 1 / 2`, `P = 1`, `ε = 1 / 8`,
for `n₂ = N₀` and `n₁ = 2 * N₀`, a nontrivial antipodal code of size `(2, 1)` belongs to both
`prefixSpcSet n₁ n₂ hn 1 1` and `spcSet n₁ 1` achievable sets and satisfies all outer-bound
inequalities of Theorem 1 simultaneously. -/
theorem heterogeneous_sato_nonvacuity_witness :
    ∃ (C₀ : ℝ) (N₀ : ℕ), 0 ≤ C₀ ∧ 1 ≤ N₀ ∧
      ∃ (n₁ n₂ : ℕ) (hn : n₂ ≤ n₁),
        (n₂ : ℝ) = (1 / 2 : ℝ) * (n₁ : ℝ) ∧ N₀ ≤ n₂ ∧
        (2, 1) ∈ AchievableMessageSizes (hbgbcSingleKernel 4 8) n₁ n₂ hn (spcSet n₁ 1) (1 / 8) ∧
        (2, 1) ∈ AchievableMessageSizes (hbgbcSingleKernel 4 8) n₁ n₂ hn
          (prefixSpcSet n₁ n₂ hn 1 1) (1 / 8) ∧
        Real.logb 2 (2 : ℕ) ≤ (n₁ : ℝ) * gaussianCap (4 * 1) -
          Real.sqrt ((n₁ : ℝ) * shellDisp (4 * 1)) * gaussianQInv (1 / 8) +
          (1 / 2) * Real.logb 2 n₁ + C₀ ∧
        Real.logb 2 (1 : ℕ) ≤ (n₂ : ℝ) * gaussianCap (8 * (1 / (1 / 2 : ℝ))) -
          Real.sqrt ((n₂ : ℝ) * shellDisp (8 * (1 / (1 / 2 : ℝ)))) * gaussianQInv (1 / 8) +
          (1 / 2) * Real.logb 2 n₂ + C₀ ∧
        Real.logb 2 (2 : ℕ) + Real.logb 2 (1 : ℕ) ≤
          (n₁ : ℝ) * satoCOpt 4 8 (1 / 2) 1 -
            Real.sqrt ((n₁ : ℝ) * satoVOpt 4 8 (1 / 2) 1) * gaussianQInv (2 * (1 / 8)) +
            (1 / 2) * Real.logb 2 n₁ + C₀ ∧
        Real.logb 2 (1 : ℕ) ≤ (n₂ : ℝ) * gaussianCap (8 * 1) -
          Real.sqrt ((n₂ : ℝ) * shellDisp (8 * 1)) * gaussianQInv (1 / 8) +
          (1 / 2) * Real.logb 2 n₂ + C₀ := by
  rcases heterogeneous_sato_outer_bound (h₁ := 4) (h₂ := 8) (p := 1 / 2) (P := 1) (ε := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) with
    ⟨C₀, N₀, hC₀_nn, hN₀_ge, hmain⟩
  let n₂ : ℕ := N₀
  let n₁ : ℕ := 2 * N₀
  have hn : n₂ ≤ n₁ := by omega
  have hnp : (n₂ : ℝ) = (1 / 2 : ℝ) * (n₁ : ℝ) := by push_cast [n₁, n₂]; ring
  have hn₂_pos : 0 < n₂ := hN₀_ge
  have hn₁_pos : 0 < n₁ := by omega
  have : NeZero n₁ := ⟨hn₁_pos.ne'⟩
  let e₀ : EuclideanSpace ℝ (Fin n₁) :=
    WithLp.toLp 2 fun i : Fin n₁ ↦ if i.1 = 0 then (1 : ℝ) else 0
  have he₀_norm : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single ⟨0, hn₁_pos⟩
      (fun i _ hi ↦ by simp [e₀, show i.1 ≠ 0 from fun h ↦ hi (Fin.ext h)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [e₀]
  have he₀_pref : ‖prefixVec hn e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single ⟨0, hn₂_pos⟩
      (fun j _ hj ↦ by
        have hne : Fin.castLE hn j ≠ 0 :=
          fun h ↦ hj (Fin.ext (by simpa using congrArg Fin.val h))
        simp [prefixVec_apply, e₀, hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [prefixVec_apply, e₀]
  let enc : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin n₁) :=
    fun m₁ _ ↦ if m₁ = 0 then -e₀ else e₀
  have henc_pref : ∀ m₁ m₂, enc m₁ m₂ ∈ prefixSpcSet n₁ n₂ hn 1 1 := fun m₁ m₂ ↦ by
    refine ⟨?_, ?_⟩
    · rw [mem_spcSet_iff]
      have hsq : ‖enc m₁ m₂‖ ^ 2 = 1 := by
        by_cases h : m₁ = 0 <;> simp [enc, h, norm_neg, he₀_norm]
      rw [hsq, mul_one]; exact_mod_cast hn₁_pos
    · have hsq : ‖prefixVec hn (enc m₁ m₂)‖ ^ 2 = 1 := by
        by_cases h : m₁ = 0
        · have hp : prefixVec hn (enc m₁ m₂) = -prefixVec hn e₀ := by
            ext j; simp [enc, h, prefixVec_apply]
          rw [hp, norm_neg, he₀_pref]
        · simp [enc, h, he₀_pref]
      rw [hsq, mul_one]; exact_mod_cast hn₂_pos
  let dec₁ : EuclideanSpace ℝ (Fin n₁) → Fin 2 := fun y₁ ↦ if 0 ≤ y₁ 0 then 1 else 0
  have hcoord0_meas : Measurable (fun y₁ : EuclideanSpace ℝ (Fin n₁) ↦ y₁ 0) :=
    (measurable_pi_apply (0 : Fin n₁)).comp (WithLp.measurable_ofLp 2 _)
  have hdec₁_meas : Measurable dec₁ :=
    Measurable.ite (measurableSet_le measurable_const hcoord0_meas)
      measurable_const measurable_const
  let codePref : HBCode n₁ n₂ 2 1 (prefixSpcSet n₁ n₂ hn 1 1) :=
    { enc := enc, enc_mem := henc_pref, dec₁ := dec₁, dec₁_measurable := hdec₁_meas,
      dec₂ := fun _ ↦ 0, dec₂_measurable := measurable_const }
  let codeSpc : HBCode n₁ n₂ 2 1 (spcSet n₁ 1) :=
    { enc := enc, enc_mem := fun m₁ m₂ ↦ (henc_pref m₁ m₂).1, dec₁ := dec₁,
      dec₁_measurable := hdec₁_meas, dec₂ := fun _ ↦ 0, dec₂_measurable := measurable_const }
  have hQ2_le : gaussianQ 2 ≤ 1 / 8 := by
    have h1 := gaussianQ_le_half_mul_exp_neg_sq_div_two (by norm_num : (0 : ℝ) ≤ 2)
    have hexp2 : Real.exp 2 > 5 := by
      have h3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at h3
      linarith
    have hinv : Real.exp (-(2 : ℝ) ^ 2 / 2) < 1 / 5 := by
      rw [show -(2 : ℝ) ^ 2 / 2 = -2 by norm_num, Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) hexp2
    linarith
  have hQ_two_real : (gaussianReal (2 : ℝ) 1).real (Set.Iic (0 : ℝ)) = gaussianQ 2 := by
    have hshift : gaussianReal (2 : ℝ) 1 = (gaussianReal 0 1).map (fun z : ℝ ↦ 2 + z) := by
      rw [gaussianReal_map_const_add, zero_add]
    rw [hshift, measureReal_def, Measure.map_apply (measurable_const_add 2) measurableSet_Iic,
      ← measureReal_def]
    have hpre : ((fun z : ℝ ↦ 2 + z) ⁻¹' Set.Iic (0 : ℝ)) = Set.Iic (-2 : ℝ) := by
      ext z; simp only [Set.mem_preimage, Set.mem_Iic]; constructor <;> intro h <;> linarith
    rw [hpre, ← cdf_eq_real, ← gaussianQ_eq_cdf_neg]
  have herr_le : ∀ m₁ : Fin 2,
      (hbChannelKernel (hbgbcSingleKernel 4 8) n₁ n₂ hn (enc m₁ 0)).real
        {y | dec₁ y.1 ≠ m₁ ∨ (0 : Fin 1) ≠ 0} ≤ 1 / 8 := fun m₁ ↦ by
    have hmap_fst : (hbChannelKernel (hbgbcSingleKernel 4 8) n₁ n₂ hn (enc m₁ 0)).map
        (fun y ↦ y.1 0) = gaussianReal (if m₁ = 0 then -2 else 2) 1 := by
      have hm1 := hbChannelKernel_map_fst (hbgbcSingleKernel 4 8) n₁ n₂ hn
      have eval_eq : (hbChannelKernel (hbgbcSingleKernel 4 8) n₁ n₂ hn (enc m₁ 0)).map
          (fun y ↦ y.1 0) =
          (((hbChannelKernel (hbgbcSingleKernel 4 8) n₁ n₂ hn).map Prod.fst) (enc m₁ 0)).map
            (fun y₁ : EuclideanSpace ℝ (Fin n₁) ↦ y₁ 0) := by
        rw [Kernel.map_apply _ measurable_fst, Measure.map_map hcoord0_meas measurable_fst]; rfl
      rw [eval_eq, hm1, Kernel.map_apply _ (WithLp.measurable_toLp 2 _),
        Measure.map_map hcoord0_meas (WithLp.measurable_toLp 2 _)]
      have hcomp0 : ((fun y₁ : EuclideanSpace ℝ (Fin n₁) ↦ y₁ 0) ∘ WithLp.toLp 2) =
          Function.eval (0 : Fin n₁) := rfl
      rw [hcomp0, ← Kernel.map_apply _ (measurable_pi_apply (0 : Fin n₁)),
        kernelPi_map_eval, Kernel.fst_eq, hbgbcSingleKernel_map_fst, Kernel.comap_apply,
        awgnSingleKernel_apply]
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hcoord0 : enc m₁ 0 (0 : Fin n₁) = if m₁ = 0 then -1 else 1 := by
        by_cases h : m₁ = 0 <;> simp [enc, e₀, h]
      rw [hsqrt4, hcoord0]; by_cases h : m₁ = 0 <;> simp [h]
    have hmeas_proj : Measurable
        (fun y : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦ y.1 0) :=
      hcoord0_meas.comp measurable_fst
    by_cases hm₁ : m₁ = 0
    · subst hm₁
      have heq_set : {y : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) |
          dec₁ y.1 ≠ (0 : Fin 2) ∨ (0 : Fin 1) ≠ 0} = (fun y ↦ y.1 0) ⁻¹' Set.Ici (0 : ℝ) := by
        ext y; simp [dec₁]
      rw [heq_set, measureReal_def, ← Measure.map_apply hmeas_proj measurableSet_Ici,
        hmap_fst, ← measureReal_def]
      simp only [↓reduceIte]
      have hneg_law : (gaussianReal (-2 : ℝ) 1).map Neg.neg = gaussianReal 2 1 := by
        simpa using gaussianReal_map_neg (μ := (-2 : ℝ)) (v := 1)
      have hpre : (gaussianReal (-2 : ℝ) 1).real (Set.Ici (0 : ℝ)) =
          (gaussianReal (2 : ℝ) 1).real (Set.Iic (0 : ℝ)) := by
        rw [← hneg_law, measureReal_def, measureReal_def,
          Measure.map_apply measurable_neg measurableSet_Iic]
        congr 2; ext z; simp
      linarith [hpre, hQ_two_real, hQ2_le]
    · have hm₁_one : m₁ = 1 := by fin_cases m₁ <;> [exact absurd rfl hm₁; rfl]
      subst hm₁_one
      have heq_set : {y : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) |
          dec₁ y.1 ≠ (1 : Fin 2) ∨ (0 : Fin 1) ≠ 0} = (fun y ↦ y.1 0) ⁻¹' Set.Iio (0 : ℝ) := by
        ext y; simp [dec₁]
      rw [heq_set, measureReal_def, ← Measure.map_apply hmeas_proj measurableSet_Iio,
        hmap_fst, ← measureReal_def]
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
      have hmono : (gaussianReal (2 : ℝ) 1).real (Set.Iio (0 : ℝ)) ≤
          (gaussianReal (2 : ℝ) 1).real (Set.Iic (0 : ℝ)) :=
        measureReal_mono Set.Iio_subset_Iic_self
      linarith [hmono, hQ_two_real, hQ2_le]
  have hsysPref : sysErrProb (hbgbcSingleKernel 4 8) hn codePref ≤ 1 / 8 := by
    rw [sysErrProb_def]
    simp only [Fin.sum_univ_one, Nat.cast_ofNat, Nat.cast_one, mul_one]
    have h0 := herr_le 0
    have h1 := herr_le 1
    rw [Fin.sum_univ_two]
    linarith
  have hachSpc : (2, 1) ∈ AchievableMessageSizes (hbgbcSingleKernel 4 8) n₁ n₂ hn
      (spcSet n₁ 1) (1 / 8) := ⟨codeSpc, hsysPref⟩
  have hachPref : (2, 1) ∈ AchievableMessageSizes (hbgbcSingleKernel 4 8) n₁ n₂ hn
      (prefixSpcSet n₁ n₂ hn 1 1) (1 / 8) := ⟨codePref, hsysPref⟩
  rcases hmain hn hnp le_rfl with ⟨h_spc, h_pref⟩
  rcases h_spc hachSpc with ⟨hb1, hb2, hbsum⟩
  exact ⟨C₀, N₀, hC₀_nn, hN₀_ge, n₁, n₂, hn, hnp, le_rfl, hachSpc, hachPref,
    hb1, hb2, hbsum, h_pref hachPref⟩

end Papers.arxiv_2202_02110
