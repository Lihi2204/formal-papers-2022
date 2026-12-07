module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Mross, Pin-Hsun Lin, Eduard A.
   Jorswieck, "New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
   Blocklength Constraints", arXiv:2202.02110 (v2), https://arxiv.org/abs/2202.02110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02110.Defs

/-!
# Same-Marginal Outer Bound Lemma, Degradedness, and Finite-Blocklength SMP Failure

This module formalizes the inclusion-exclusion decomposition of the system error probability,
the Same-Marginal Property (SMP) outer bound relaxation (Lemma 1), physical and stochastical
degradedness of the two-user AWGN broadcast channel, and a concrete finite-blocklength
counterexample showing that the strict SMP fails at finite blocklengths, following Sections 3.1,
3.2, 5.1, and Appendix A of Marcel Mross, Pin-Hsun Lin, and Eduard A. Jorswieck, *New Inner and
Outer Bounds for Gaussian Broadcast Channels with Heterogeneous Blocklength Constraints*
(`arXiv:2202.02110v2`).

## Main declarations

- **Error probability bounds & inclusion-exclusion**: `errProb₁_nonneg`, `errProb₁_le_one`,
  `errProb₂_nonneg`, `errProb₂_le_one`, `jointErrProb_nonneg`, `jointErrProb_le_one`,
  `sysErrProb_nonneg`, `sysErrProb_le_one`, `jointErrProb_le_errProb₁`,
  `jointErrProb_le_errProb₂`, `errProb₁_le_sysErrProb`, `errProb₂_le_sysErrProb`,
  `sysErrProb_eq_add_sub_jointErrProb`.
- **Same Marginal Property & outer bound relaxation (Lemma 1)**: `SameMarginals`,
  `sameMarginals_def`, `sameMarginals_refl`, `sameMarginals_symm`, `sameMarginals_trans`,
  `sameMarginals_iff_fst_snd`, `errProb₁_eq_of_sameMarginals`,
  `errProb₂_eq_of_sameMarginals`, `sysErrProb_le_two_mul_of_sameMarginals`,
  `outer_bound_lemma`, `secondOrderAchievableRates_subset_of_sameMarginals`.
- **Degradedness & finite-blocklength SMP failure**: `IsPhysicallyDegraded`,
  `IsStochasticallyDegraded`, `isStochasticallyDegraded_hbgbcSingleKernel`,
  `exists_sameMarginals_achievableMessageSizes_ne`.

## Source correspondence

`main.tex` (`arXiv:2202.02110v2`):
- Section 3.1 (, `\eqref{eq:smp_error_prob_exact}`):
  `sysErrProb_eq_add_sub_jointErrProb`, `SameMarginals`, `errProb₁_eq_of_sameMarginals`,
  `errProb₂_eq_of_sameMarginals`.
- Section 3.2 & Appendix A (, `\eqref{eq:outer_bound_lemma}`):
  `sysErrProb_le_two_mul_of_sameMarginals`, `outer_bound_lemma`,
  `secondOrderAchievableRates_subset_of_sameMarginals`.
- Section 5.1 (, lines 163–168 & 280–282): `IsPhysicallyDegraded`,
  `IsStochasticallyDegraded`, `isStochasticallyDegraded_hbgbcSingleKernel`,
  `exists_sameMarginals_achievableMessageSizes_ne`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2202_02110

/-! ### Error probability inequalities and inclusion-exclusion -/

private lemma avg_measureReal_le_one {α : Type*} [MeasurableSpace α]
    {M₁ M₂ : ℕ} (μ : Fin M₁ → Fin M₂ → Measure α) [∀ m₁ m₂, IsProbabilityMeasure (μ m₁ m₂)]
    (E : Fin M₁ → Fin M₂ → Set α) :
    (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, (μ m₁ m₂).real (E m₁ m₂)) / ((M₁ : ℝ) * (M₂ : ℝ)) ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (by positivity)
  calc ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, (μ m₁ m₂).real (E m₁ m₂)
      ≤ ∑ _m₁ : Fin M₁, ∑ _m₂ : Fin M₂, (1 : ℝ) :=
        Finset.sum_le_sum fun m₁ _ ↦ Finset.sum_le_sum fun m₂ _ ↦ measureReal_le_one
    _ = (M₁ : ℝ) * (M₂ : ℝ) := by simp

private lemma avg_measureReal_mono {α : Type*} [MeasurableSpace α]
    {M₁ M₂ : ℕ} (μ : Fin M₁ → Fin M₂ → Measure α) [∀ m₁ m₂, IsFiniteMeasure (μ m₁ m₂)]
    {E G : Fin M₁ → Fin M₂ → Set α} (hEG : ∀ m₁ m₂, E m₁ m₂ ⊆ G m₁ m₂) :
    (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, (μ m₁ m₂).real (E m₁ m₂)) / ((M₁ : ℝ) * (M₂ : ℝ)) ≤
      (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, (μ m₁ m₂).real (G m₁ m₂)) / ((M₁ : ℝ) * (M₂ : ℝ)) :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun m₁ _ ↦ Finset.sum_le_sum fun m₂ _ ↦ measureReal_mono (hEG m₁ m₂))
    (by positivity)

/-- Nonnegativity of `errProb₁`. -/
theorem errProb₁_nonneg (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W] {n₁ n₂ M₁ M₂ : ℕ}
    (hn : n₂ ≤ n₁) {F : Set (EuclideanSpace ℝ (Fin n₁))} (code : HBCode n₁ n₂ M₁ M₂ F) :
    0 ≤ errProb₁ W hn code := by rw [errProb₁_def]; positivity

/-- Upper bound `errProb₁ W hn code ≤ 1`. -/
theorem errProb₁_le_one (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W] {n₁ n₂ M₁ M₂ : ℕ}
    (hn : n₂ ≤ n₁) {F : Set (EuclideanSpace ℝ (Fin n₁))} (code : HBCode n₁ n₂ M₁ M₂ F) :
    errProb₁ W hn code ≤ 1 :=
  avg_measureReal_le_one (fun m₁ m₂ ↦ hbChannelKernel W n₁ n₂ hn (code.enc m₁ m₂)) _

/-- Nonnegativity of `errProb₂`. -/
theorem errProb₂_nonneg (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W] {n₁ n₂ M₁ M₂ : ℕ}
    (hn : n₂ ≤ n₁) {F : Set (EuclideanSpace ℝ (Fin n₁))} (code : HBCode n₁ n₂ M₁ M₂ F) :
    0 ≤ errProb₂ W hn code := by rw [errProb₂_def]; positivity

/-- Upper bound `errProb₂ W hn code ≤ 1`. -/
theorem errProb₂_le_one (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W] {n₁ n₂ M₁ M₂ : ℕ}
    (hn : n₂ ≤ n₁) {F : Set (EuclideanSpace ℝ (Fin n₁))} (code : HBCode n₁ n₂ M₁ M₂ F) :
    errProb₂ W hn code ≤ 1 :=
  avg_measureReal_le_one (fun m₁ m₂ ↦ hbChannelKernel W n₁ n₂ hn (code.enc m₁ m₂)) _

/-- Nonnegativity of `jointErrProb`. -/
theorem jointErrProb_nonneg (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W] {n₁ n₂ M₁ M₂ : ℕ}
    (hn : n₂ ≤ n₁) {F : Set (EuclideanSpace ℝ (Fin n₁))} (code : HBCode n₁ n₂ M₁ M₂ F) :
    0 ≤ jointErrProb W hn code := by rw [jointErrProb_def]; positivity

/-- Upper bound `jointErrProb W hn code ≤ 1`. -/
theorem jointErrProb_le_one (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W] {n₁ n₂ M₁ M₂ : ℕ}
    (hn : n₂ ≤ n₁) {F : Set (EuclideanSpace ℝ (Fin n₁))} (code : HBCode n₁ n₂ M₁ M₂ F) :
    jointErrProb W hn code ≤ 1 :=
  avg_measureReal_le_one (fun m₁ m₂ ↦ hbChannelKernel W n₁ n₂ hn (code.enc m₁ m₂)) _

/-- Nonnegativity of `sysErrProb`. -/
theorem sysErrProb_nonneg (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W] {n₁ n₂ M₁ M₂ : ℕ}
    (hn : n₂ ≤ n₁) {F : Set (EuclideanSpace ℝ (Fin n₁))} (code : HBCode n₁ n₂ M₁ M₂ F) :
    0 ≤ sysErrProb W hn code := by rw [sysErrProb_def]; positivity

/-- Upper bound `sysErrProb W hn code ≤ 1`. -/
theorem sysErrProb_le_one (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W] {n₁ n₂ M₁ M₂ : ℕ}
    (hn : n₂ ≤ n₁) {F : Set (EuclideanSpace ℝ (Fin n₁))} (code : HBCode n₁ n₂ M₁ M₂ F) :
    sysErrProb W hn code ≤ 1 :=
  avg_measureReal_le_one (fun m₁ m₂ ↦ hbChannelKernel W n₁ n₂ hn (code.enc m₁ m₂)) _

/-- Simultaneous error probability is bounded above by user 1's individual error probability. -/
theorem jointErrProb_le_errProb₁ (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W] {n₁ n₂ M₁ M₂ : ℕ}
    (hn : n₂ ≤ n₁) {F : Set (EuclideanSpace ℝ (Fin n₁))} (code : HBCode n₁ n₂ M₁ M₂ F) :
    jointErrProb W hn code ≤ errProb₁ W hn code :=
  avg_measureReal_mono (fun m₁ m₂ ↦ hbChannelKernel W n₁ n₂ hn (code.enc m₁ m₂)) fun _ _ _ h ↦ h.1

/-- Simultaneous error probability is bounded above by user 2's individual error probability. -/
theorem jointErrProb_le_errProb₂ (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W] {n₁ n₂ M₁ M₂ : ℕ}
    (hn : n₂ ≤ n₁) {F : Set (EuclideanSpace ℝ (Fin n₁))} (code : HBCode n₁ n₂ M₁ M₂ F) :
    jointErrProb W hn code ≤ errProb₂ W hn code :=
  avg_measureReal_mono (fun m₁ m₂ ↦ hbChannelKernel W n₁ n₂ hn (code.enc m₁ m₂)) fun _ _ _ h ↦ h.2

/-- User 1's individual error probability is bounded above by the average system error
probability. -/
theorem errProb₁_le_sysErrProb (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W] {n₁ n₂ M₁ M₂ : ℕ}
    (hn : n₂ ≤ n₁) {F : Set (EuclideanSpace ℝ (Fin n₁))} (code : HBCode n₁ n₂ M₁ M₂ F) :
    errProb₁ W hn code ≤ sysErrProb W hn code :=
  avg_measureReal_mono (fun m₁ m₂ ↦ hbChannelKernel W n₁ n₂ hn (code.enc m₁ m₂))
    fun _ _ _ h ↦ Or.inl h

/-- User 2's individual error probability is bounded above by the average system error
probability. -/
theorem errProb₂_le_sysErrProb (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W] {n₁ n₂ M₁ M₂ : ℕ}
    (hn : n₂ ≤ n₁) {F : Set (EuclideanSpace ℝ (Fin n₁))} (code : HBCode n₁ n₂ M₁ M₂ F) :
    errProb₂ W hn code ≤ sysErrProb W hn code :=
  avg_measureReal_mono (fun m₁ m₂ ↦ hbChannelKernel W n₁ n₂ hn (code.enc m₁ m₂))
    fun _ _ _ h ↦ Or.inr h

/-- Exact inclusion-exclusion decomposition of the average system error probability
(`\eqref{eq:smp_error_prob_exact}`):
$\epsilon^{(n_1, n_2)} =
\epsilon_1^{(n_1)} + \epsilon_2^{(n_2)} - \epsilon_{1 \land 2}^{(n_1, n_2)}$. -/
theorem sysErrProb_eq_add_sub_jointErrProb
    (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W] {n₁ n₂ M₁ M₂ : ℕ} (hn : n₂ ≤ n₁)
    {F : Set (EuclideanSpace ℝ (Fin n₁))} (code : HBCode n₁ n₂ M₁ M₂ F) :
    sysErrProb W hn code =
      errProb₁ W hn code + errProb₂ W hn code - jointErrProb W hn code := by
  rw [sysErrProb_def, errProb₁_def, errProb₂_def, jointErrProb_def, ← add_div, ← sub_div]
  congr 1
  have hpoint : ∀ (m₁ : Fin M₁) (m₂ : Fin M₂),
      (hbChannelKernel W n₁ n₂ hn (code.enc m₁ m₂)).real
          {y | code.dec₁ y.1 ≠ m₁ ∨ code.dec₂ y.2 ≠ m₂} =
        (hbChannelKernel W n₁ n₂ hn (code.enc m₁ m₂)).real {y | code.dec₁ y.1 ≠ m₁} +
          (hbChannelKernel W n₁ n₂ hn (code.enc m₁ m₂)).real {y | code.dec₂ y.2 ≠ m₂} -
          (hbChannelKernel W n₁ n₂ hn (code.enc m₁ m₂)).real
            {y | code.dec₁ y.1 ≠ m₁ ∧ code.dec₂ y.2 ≠ m₂} := by
    intro m₁ m₂
    have hE₂ : MeasurableSet
        {y : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) | code.dec₂ y.2 ≠ m₂} :=
      (MeasurableSet.singleton m₂).compl.preimage (code.dec₂_measurable.comp measurable_snd)
    have hinc := measureReal_union_add_inter
      (μ := hbChannelKernel W n₁ n₂ hn (code.enc m₁ m₂))
      (s := {y | code.dec₁ y.1 ≠ m₁}) hE₂ (measure_ne_top _ _) (measure_ne_top _ _)
    simp only [Set.union_def, Set.inter_def, Set.mem_ofPred_eq] at hinc
    linarith
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Monotonicity of `AchievableMessageSizes` with respect to the error threshold `ε`. -/
theorem achievableMessageSizes_mono_err (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W]
    (n₁ n₂ : ℕ) (hn : n₂ ≤ n₁) (F : Set (EuclideanSpace ℝ (Fin n₁))) {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) :
    AchievableMessageSizes W n₁ n₂ hn F ε₁ ⊆ AchievableMessageSizes W n₁ n₂ hn F ε₂ := by
  rintro ⟨M₁, M₂⟩ ⟨code, hcode⟩; exact ⟨code, hcode.trans hε⟩

/-- Monotonicity of `AchievableMessageSizes` with respect to the feasible codeword set `F`. -/
theorem achievableMessageSizes_mono_feasible (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W]
    (n₁ n₂ : ℕ) (hn : n₂ ≤ n₁) {F₁ F₂ : Set (EuclideanSpace ℝ (Fin n₁))} (hF : F₁ ⊆ F₂)
    (ε : ℝ) :
    AchievableMessageSizes W n₁ n₂ hn F₁ ε ⊆ AchievableMessageSizes W n₁ n₂ hn F₂ ε := by
  rintro ⟨M₁, M₂⟩ ⟨code, hcode⟩
  exact ⟨⟨code.enc, fun m₁ m₂ ↦ hF (code.enc_mem m₁ m₂),
    code.dec₁, code.dec₁_measurable, code.dec₂, code.dec₂_measurable⟩, hcode⟩

/-! ### Same-Marginal Property and Outer Bound Lemma (Lemma 1) -/

/-- Two-user single-letter broadcast channels `V, W : Kernel ℝ (ℝ × ℝ)` have the same conditional
marginal distributions ($V \in \mathcal{W}_{\mathrm{SM}}(W)$) if their first and second
coordinate pushforward kernels coincide. -/
@[expose] def SameMarginals (V W : Kernel ℝ (ℝ × ℝ)) : Prop :=
  V.map Prod.fst = W.map Prod.fst ∧ V.map Prod.snd = W.map Prod.snd

/-- Defining conjunction for `SameMarginals`. -/
theorem sameMarginals_def (V W : Kernel ℝ (ℝ × ℝ)) :
    SameMarginals V W ↔ V.map Prod.fst = W.map Prod.fst ∧ V.map Prod.snd = W.map Prod.snd :=
  Iff.rfl

/-- Reflexivity of `SameMarginals`. -/
theorem sameMarginals_refl (W : Kernel ℝ (ℝ × ℝ)) : SameMarginals W W := ⟨rfl, rfl⟩

/-- Symmetry of `SameMarginals`. -/
theorem sameMarginals_symm {V W : Kernel ℝ (ℝ × ℝ)} (h : SameMarginals V W) :
    SameMarginals W V := ⟨h.1.symm, h.2.symm⟩

/-- Transitivity of `SameMarginals`. -/
theorem sameMarginals_trans {U V W : Kernel ℝ (ℝ × ℝ)}
    (hUV : SameMarginals U V) (hVW : SameMarginals V W) :
    SameMarginals U W := ⟨hUV.1.trans hVW.1, hUV.2.trans hVW.2⟩

/-- Characterization of `SameMarginals` in terms of `Kernel.fst` and `Kernel.snd`. -/
theorem sameMarginals_iff_fst_snd (V W : Kernel ℝ (ℝ × ℝ)) :
    SameMarginals V W ↔ Kernel.fst V = Kernel.fst W ∧ Kernel.snd V = Kernel.snd W := by
  rw [sameMarginals_def, Kernel.fst_eq, Kernel.fst_eq, Kernel.snd_eq, Kernel.snd_eq]

/-- Channels with the same conditional marginals induce identical user-1 output marginals on
`hbChannelKernel`. -/
theorem hbChannelKernel_map_fst_of_sameMarginals
    {V W : Kernel ℝ (ℝ × ℝ)} [IsMarkovKernel V] [IsMarkovKernel W]
    (hSM : SameMarginals V W) (n₁ n₂ : ℕ) (hn : n₂ ≤ n₁) :
    (hbChannelKernel V n₁ n₂ hn).map Prod.fst =
      (hbChannelKernel W n₁ n₂ hn).map Prod.fst := by
  rw [hbChannelKernel_map_fst, hbChannelKernel_map_fst]
  have hfst : Kernel.fst V = Kernel.fst W := by
    rw [Kernel.fst_eq, Kernel.fst_eq, (sameMarginals_def V W).mp hSM |>.1]
  congr 1; refine kernelPi_congr fun i ↦ ?_
  ext x s hs; rw [Kernel.comap_apply', Kernel.comap_apply', hfst]

/-- Channels with the same conditional marginals induce identical user-2 output marginals on
`hbChannelKernel`. -/
theorem hbChannelKernel_map_snd_of_sameMarginals
    {V W : Kernel ℝ (ℝ × ℝ)} [IsMarkovKernel V] [IsMarkovKernel W]
    (hSM : SameMarginals V W) (n₁ n₂ : ℕ) (hn : n₂ ≤ n₁) :
    (hbChannelKernel V n₁ n₂ hn).map Prod.snd =
      (hbChannelKernel W n₁ n₂ hn).map Prod.snd := by
  rw [hbChannelKernel_map_snd, hbChannelKernel_map_snd]
  have hsnd : Kernel.snd V = Kernel.snd W := by
    rw [Kernel.snd_eq, Kernel.snd_eq, (sameMarginals_def V W).mp hSM |>.2]
  congr 1; refine kernelPi_congr fun j ↦ ?_
  ext x s hs; rw [Kernel.comap_apply', Kernel.comap_apply', hsnd]

private lemma measureReal_preimage_eq_of_kernel_map_eq {γ α β : Type*}
    [MeasurableSpace γ] [MeasurableSpace α] [MeasurableSpace β]
    {κ₁ κ₂ : Kernel γ α} (x : γ) {f : α → β} (hf : Measurable f)
    (hmap : κ₁.map f = κ₂.map f) {S : Set β} (hS : MeasurableSet S) :
    (κ₁ x).real (f ⁻¹' S) = (κ₂ x).real (f ⁻¹' S) := by
  rw [measureReal_def, measureReal_def, ← Measure.map_apply hf hS,
    ← Kernel.map_apply _ hf, hmap, Kernel.map_apply _ hf, Measure.map_apply hf hS]

/-- User 1's individual average error probability depends only on the first conditional marginal. -/
theorem errProb₁_eq_of_sameMarginals
    {V W : Kernel ℝ (ℝ × ℝ)} [IsMarkovKernel V] [IsMarkovKernel W]
    (hSM : SameMarginals V W) {n₁ n₂ M₁ M₂ : ℕ} (hn : n₂ ≤ n₁)
    {F : Set (EuclideanSpace ℝ (Fin n₁))} (code : HBCode n₁ n₂ M₁ M₂ F) :
    errProb₁ V hn code = errProb₁ W hn code := by
  rw [errProb₁_def, errProb₁_def]; congr 1
  refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
  exact measureReal_preimage_eq_of_kernel_map_eq (code.enc m₁ m₂) measurable_fst
    (hbChannelKernel_map_fst_of_sameMarginals hSM n₁ n₂ hn)
    ((MeasurableSet.singleton m₁).compl.preimage code.dec₁_measurable)

/-- User 2's individual average error probability depends only on the second conditional marginal.
-/
theorem errProb₂_eq_of_sameMarginals
    {V W : Kernel ℝ (ℝ × ℝ)} [IsMarkovKernel V] [IsMarkovKernel W]
    (hSM : SameMarginals V W) {n₁ n₂ M₁ M₂ : ℕ} (hn : n₂ ≤ n₁)
    {F : Set (EuclideanSpace ℝ (Fin n₁))} (code : HBCode n₁ n₂ M₁ M₂ F) :
    errProb₂ V hn code = errProb₂ W hn code := by
  rw [errProb₂_def, errProb₂_def]; congr 1
  refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
  exact measureReal_preimage_eq_of_kernel_map_eq (code.enc m₁ m₂) measurable_snd
    (hbChannelKernel_map_snd_of_sameMarginals hSM n₁ n₂ hn)
    ((MeasurableSet.singleton m₂).compl.preimage code.dec₂_measurable)

/-- For any two channels `V` and `W` with the same conditional marginals and any code `code`, the
average system error probability under `V` is at most twice that under `W`. -/
theorem sysErrProb_le_two_mul_of_sameMarginals
    {V W : Kernel ℝ (ℝ × ℝ)} [IsMarkovKernel V] [IsMarkovKernel W]
    (hSM : SameMarginals V W) {n₁ n₂ M₁ M₂ : ℕ} (hn : n₂ ≤ n₁)
    {F : Set (EuclideanSpace ℝ (Fin n₁))} (code : HBCode n₁ n₂ M₁ M₂ F) :
    sysErrProb V hn code ≤ 2 * sysErrProb W hn code := by
  have hV := sysErrProb_eq_add_sub_jointErrProb V hn code
  have hW := sysErrProb_eq_add_sub_jointErrProb W hn code
  have hjV := jointErrProb_nonneg V hn code
  have hjW1 := jointErrProb_le_errProb₁ W hn code
  have hjW2 := jointErrProb_le_errProb₂ W hn code
  have h1 := errProb₁_eq_of_sameMarginals hSM hn code
  have h2 := errProb₂_eq_of_sameMarginals hSM hn code
  linarith

/-- **Outer Bound Lemma (`lemma:outer_bound_lemma`, `\eqref{eq:outer_bound_lemma}`)**:
for any channel `V` having the same conditional marginals as `W` and error threshold `ε`,
every message-size pair achievable over `W` at error `ε` is achievable over `V` at relaxed
error `2 * ε`. -/
theorem outer_bound_lemma
    {V W : Kernel ℝ (ℝ × ℝ)} [IsMarkovKernel V] [IsMarkovKernel W]
    (hSM : SameMarginals V W) (n₁ n₂ : ℕ) (hn : n₂ ≤ n₁)
    (F : Set (EuclideanSpace ℝ (Fin n₁))) (ε : ℝ) :
    AchievableMessageSizes W n₁ n₂ hn F ε ⊆ AchievableMessageSizes V n₁ n₂ hn F (2 * ε) := by
  rintro ⟨M₁, M₂⟩ ⟨code, hcode⟩
  rw [mem_achievableMessageSizes_iff]
  exact ⟨code, (sysErrProb_le_two_mul_of_sameMarginals hSM hn code).trans
    (mul_le_mul_of_nonneg_left hcode zero_le_two)⟩

/-- Second-order counterpart of the outer bound lemma: for any channel `V` having the same
conditional marginals as `W` and error threshold `ε`, the second-order achievable
rate-dispersion region of `W` at error `ε` is contained in that of `V` at error `2 * ε`. -/
theorem secondOrderAchievableRates_subset_of_sameMarginals
    {V W : Kernel ℝ (ℝ × ℝ)} [IsMarkovKernel V] [IsMarkovKernel W]
    (hSM : SameMarginals V W)
    (F : ∀ n₁ : ℕ, Set (EuclideanSpace ℝ (Fin n₁))) (ε : ℝ) :
    SecondOrderAchievableRates W F ε ⊆ SecondOrderAchievableRates V F (2 * ε) := by
  rintro ⟨⟨C₁, V₁⟩, ⟨C₂, V₂⟩⟩ hr
  rw [mem_secondOrderAchievableRates_iff] at hr ⊢
  rcases hr with ⟨hC₁, hV₁, hC₂, hV₂, n₁, n₂, M₁, M₂, hn, ht₁, ht₂, ho₁, ho₂, hach⟩
  exact ⟨hC₁, hV₁, hC₂, hV₂, n₁, n₂, M₁, M₂, hn, ht₁, ht₂, ho₁, ho₂,
    fun k ↦ outer_bound_lemma hSM (n₁ k) (n₂ k) (hn k) (F (n₁ k)) ε (hach k)⟩

/-! ### Physical & stochastical degradedness and failure of SMP at finite blocklength -/

/-- A two-user broadcast channel `W : Kernel ℝ (ℝ × ℝ)` is physically degraded ($X \to Y_2 \to Y_1$)
if there exists a Markov kernel `Q : Kernel ℝ ℝ` from $Y_2$ to $Y_1$ such that
`W = ((Kernel.snd W) ⊗ₖ Q.prodMkLeft ℝ).map Prod.swap`. -/
@[expose] def IsPhysicallyDegraded (W : Kernel ℝ (ℝ × ℝ)) : Prop :=
  ∃ Q : Kernel ℝ ℝ, IsMarkovKernel Q ∧
    W = ((Kernel.snd W) ⊗ₖ Q.prodMkLeft ℝ).map Prod.swap

/-- Defining predicate for `IsPhysicallyDegraded`. -/
theorem isPhysicallyDegraded_def (W : Kernel ℝ (ℝ × ℝ)) :
    IsPhysicallyDegraded W ↔
      ∃ Q : Kernel ℝ ℝ, IsMarkovKernel Q ∧
        W = ((Kernel.snd W) ⊗ₖ Q.prodMkLeft ℝ).map Prod.swap := Iff.rfl

/-- A two-user broadcast channel `W : Kernel ℝ (ℝ × ℝ)` is stochastically degraded if there exists
a physically degraded Markov channel `V` having the same conditional marginals as `W`. -/
@[expose] def IsStochasticallyDegraded (W : Kernel ℝ (ℝ × ℝ)) : Prop :=
  ∃ V : Kernel ℝ (ℝ × ℝ), IsMarkovKernel V ∧ IsPhysicallyDegraded V ∧ SameMarginals V W

/-- Defining predicate for `IsStochasticallyDegraded`. -/
theorem isStochasticallyDegraded_def (W : Kernel ℝ (ℝ × ℝ)) :
    IsStochasticallyDegraded W ↔
      ∃ V : Kernel ℝ (ℝ × ℝ), IsMarkovKernel V ∧ IsPhysicallyDegraded V ∧ SameMarginals V W :=
  Iff.rfl

/-- Every physically degraded Markov channel is stochastically degraded. -/
theorem IsPhysicallyDegraded.isStochasticallyDegraded {W : Kernel ℝ (ℝ × ℝ)} [IsMarkovKernel W]
    (hW : IsPhysicallyDegraded W) : IsStochasticallyDegraded W :=
  ⟨W, inferInstance, hW, sameMarginals_refl W⟩

private lemma compProd_swap_map_fst (κ Q : Kernel ℝ ℝ) [IsMarkovKernel κ] [IsMarkovKernel Q] :
    (((κ ⊗ₖ Q.prodMkLeft ℝ).map Prod.swap)).map Prod.fst = Q ∘ₖ κ := by
  ext x s hs
  rw [Kernel.map_apply' _ measurable_fst _ hs,
    Kernel.map_apply' _ measurable_swap _ (measurable_fst hs), Kernel.comp_apply' _ _ _ hs,
    show (Prod.swap : ℝ × ℝ → ℝ × ℝ) ⁻¹' (Prod.fst ⁻¹' s) = Set.univ ×ˢ s by ext p; simp,
    Kernel.compProd_apply (MeasurableSet.univ.prod hs) κ (Q.prodMkLeft ℝ) x]
  refine lintegral_congr fun b ↦ ?_
  rw [show Prod.mk b ⁻¹' (Set.univ ×ˢ s) = s by ext c; simp, Kernel.prodMkLeft_apply]

private lemma compProd_swap_map_snd (κ Q : Kernel ℝ ℝ) [IsMarkovKernel κ] [IsMarkovKernel Q] :
    (((κ ⊗ₖ Q.prodMkLeft ℝ).map Prod.swap)).map Prod.snd = κ := by
  ext x s hs
  rw [Kernel.map_apply' _ measurable_snd _ hs,
    Kernel.map_apply' _ measurable_swap _ (measurable_snd hs),
    show (Prod.swap : ℝ × ℝ → ℝ × ℝ) ⁻¹' (Prod.snd ⁻¹' s) = s ×ˢ Set.univ by ext p; simp,
    Kernel.compProd_apply (hs.prod MeasurableSet.univ) κ (Q.prodMkLeft ℝ) x]
  have hind : (fun b : ℝ ↦
      (Q.prodMkLeft ℝ) (x, b) (Prod.mk b ⁻¹' (s ×ˢ (Set.univ : Set ℝ)))) = s.indicator 1 := by
    ext b; by_cases hb : b ∈ s <;> simp [hb]
  rw [hind, lintegral_indicator_one hs]

/-- Characterization of stochastical degradedness via Markov kernel composition:
`IsStochasticallyDegraded W` iff `W.map Prod.fst = Q ∘ₖ (W.map Prod.snd)` for some Markov kernel
`Q : Kernel ℝ ℝ`. -/
theorem isStochasticallyDegraded_iff_exists_comp (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W] :
    IsStochasticallyDegraded W ↔
      ∃ Q : Kernel ℝ ℝ, IsMarkovKernel Q ∧ W.map Prod.fst = Q ∘ₖ (W.map Prod.snd) := by
  rw [isStochasticallyDegraded_def]
  constructor
  · rintro ⟨V, _, hphys, hSM⟩
    rw [isPhysicallyDegraded_def] at hphys
    rcases hphys with ⟨Q, hQm, hVeq⟩
    refine ⟨Q, hQm, ?_⟩
    rw [← (sameMarginals_def V W).mp hSM |>.1, ← (sameMarginals_def V W).mp hSM |>.2,
      ← Kernel.snd_eq V]
    conv_lhs => rw [hVeq]
    exact compProd_swap_map_fst (Kernel.snd V) Q
  · rintro ⟨Q, hQm, hcomp⟩
    let V : Kernel ℝ (ℝ × ℝ) := ((Kernel.snd W) ⊗ₖ Q.prodMkLeft ℝ).map Prod.swap
    have hVm : IsMarkovKernel V := Kernel.IsMarkovKernel.map _ measurable_swap
    have hVsnd : V.map Prod.snd = W.map Prod.snd := by
      rw [← Kernel.snd_eq W]; exact compProd_swap_map_snd (Kernel.snd W) Q
    have hVfst : V.map Prod.fst = W.map Prod.fst := by
      rw [hcomp, ← Kernel.snd_eq W]; exact compProd_swap_map_fst (Kernel.snd W) Q
    refine ⟨V, hVm, ?_, (sameMarginals_def V W).mpr ⟨hVfst, hVsnd⟩⟩
    exact (isPhysicallyDegraded_def V).mpr
      ⟨Q, hQm, by rw [Kernel.snd_eq V, hVsnd, ← Kernel.snd_eq W]⟩

private lemma gaussianReal_bind_gaussianReal (m₁ : ℝ) (v₁ : ℝ≥0) (a : ℝ) (v₂ : ℝ≥0) :
    (gaussianReal m₁ v₁).bind (fun y ↦ gaussianReal (a * y) v₂) =
      gaussianReal (a * m₁) (.mk (a ^ 2) (sq_nonneg a) * v₁ + v₂) := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hmeas : Measurable (fun y ↦ gaussianReal (a * y) v₂) :=
    measurable_gaussianReal.comp ((measurable_const.mul measurable_id).prodMk measurable_const)
  rw [Measure.lintegral_bind hmeas.aemeasurable hf.aemeasurable]
  have hshift : ∀ y : ℝ, ∫⁻ z, f z ∂gaussianReal (a * y) v₂ =
      ∫⁻ z, f (a * y + z) ∂gaussianReal 0 v₂ := fun y ↦ by
    rw [show a * y = 0 + a * y by ring, ← gaussianReal_map_const_add,
      lintegral_map hf (measurable_const_add _)]
    simp_rw [zero_add]
  simp_rw [hshift]
  rw [← lintegral_map (f := fun x ↦ ∫⁻ z, f (x + z) ∂gaussianReal 0 v₂)
    (by fun_prop) (measurable_const_mul a),
    ← Measure.lintegral_conv hf, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal,
    add_zero]

/-- Whenever `0 ≤ h₁`, `0 < h₂`, and `h₁ ≤ h₂`, the single-letter HB-GBC `hbgbcSingleKernel h₁ h₂`
is stochastically degraded (`sec:properties`, `main.tex:280–282`). -/
theorem isStochasticallyDegraded_hbgbcSingleKernel {h₁ h₂ : ℝ}
    (hh₁ : 0 ≤ h₁) (hh₂ : 0 < h₂) (h12 : h₁ ≤ h₂) :
    IsStochasticallyDegraded (hbgbcSingleKernel h₁ h₂) := by
  rw [isStochasticallyDegraded_iff_exists_comp]
  let a : ℝ := Real.sqrt (h₁ / h₂)
  let v : ℝ≥0 := ⟨1 - h₁ / h₂, sub_nonneg.mpr (div_le_one_of_le₀ h12 hh₂.le)⟩
  let Q : Kernel ℝ ℝ :=
    { toFun := fun y ↦ gaussianReal (a * y) v
      measurable' := measurable_gaussianReal.comp
        ((measurable_const.mul measurable_id).prodMk measurable_const) }
  refine ⟨Q, ⟨fun y ↦ by change IsProbabilityMeasure (gaussianReal (a * y) v); infer_instance⟩, ?_⟩
  ext x s hs
  rw [hbgbcSingleKernel_map_fst, Kernel.comp_apply, hbgbcSingleKernel_map_snd,
    awgnSingleKernel_apply, awgnSingleKernel_apply]
  change gaussianReal (Real.sqrt h₁ * x) 1 s =
    ((gaussianReal (Real.sqrt h₂ * x) 1).bind (fun y ↦ gaussianReal (a * y) v)) s
  rw [gaussianReal_bind_gaussianReal]
  have hmean : a * (Real.sqrt h₂ * x) = Real.sqrt h₁ * x := by
    rw [← mul_assoc, ← Real.sqrt_mul (div_nonneg hh₁ hh₂.le), div_mul_cancel₀ _ hh₂.ne']
  have hvar : NNReal.mk (a ^ 2) (sq_nonneg a) * 1 + v = 1 := by
    apply NNReal.eq; simp only [NNReal.coe_add, NNReal.coe_one, mul_one]
    change a ^ 2 + (1 - h₁ / h₂) = 1; rw [Real.sq_sqrt (div_nonneg hh₁ hh₂.le)]; ring
  rw [hmean, hvar]

private def smpPairEq : Measure (ℝ × ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (0, 0) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1, 1)

private def smpPairNe : Measure (ℝ × ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (0, 1) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1, 0)

private lemma isProbabilityMeasure_smpPairEq : IsProbabilityMeasure smpPairEq :=
  ⟨by simp [smpPairEq, ENNReal.inv_two_add_inv_two]⟩

private lemma isProbabilityMeasure_smpPairNe : IsProbabilityMeasure smpPairNe :=
  ⟨by simp [smpPairNe, ENNReal.inv_two_add_inv_two]⟩

private def smpSingleToPair (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  (WithLp.toLp 2 fun _ : Fin 1 ↦ p.1, WithLp.toLp 2 fun _ : Fin 1 ↦ p.2)

private lemma measurable_smpSingleToPair : Measurable smpSingleToPair :=
  ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦ measurable_fst)).prodMk
    ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦ measurable_snd))

private lemma measurable_hbChannelProj_one :
    Measurable (fun ω : Fin 1 → ℝ × ℝ ↦
      (WithLp.toLp 2 fun i : Fin 1 ↦ (ω i).1,
       WithLp.toLp 2 fun j : Fin 1 ↦ (ω (Fin.castLE le_rfl j)).2)) :=
  ((WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))).prodMk
    ((WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun j ↦
        measurable_snd.comp (measurable_pi_apply (Fin.castLE le_rfl j))))

private lemma hbChannelKernel_one_apply (K : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel K]
    (x : EuclideanSpace ℝ (Fin 1)) :
    hbChannelKernel K 1 1 le_rfl x = (K (x 0)).map smpSingleToPair := by
  let e : (ℝ × ℝ) ≃ᵐ (Fin 1 → ℝ × ℝ) := (MeasurableEquiv.funUnique (Fin 1) (ℝ × ℝ)).symm
  have hpi : (Measure.pi fun i : Fin 1 ↦ K (x i)) = (K (x 0)).map e := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs),
      show e ⁻¹' Set.pi Set.univ s = s 0 by ext p; simp [e, Fin.forall_fin_one],
      Fin.prod_univ_one]
  rw [hbChannelKernel_def, Kernel.map_apply _ measurable_hbChannelProj_one, kernelPi_apply]
  change (Measure.pi fun i : Fin 1 ↦ K (x i)).map _ = _
  rw [hpi, Measure.map_map measurable_hbChannelProj_one e.measurable]; rfl

private lemma measureReal_half_dirac_add_iff (a b : ℝ × ℝ) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) {p q : Prop} [Decidable p] [Decidable q]
    (ha : a ∈ S ↔ p) (hb : b ∈ S ↔ q) :
    ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b).real S =
      (1 / 2 : ℝ) * (if p then 1 else 0) + (1 / 2 : ℝ) * (if q then 1 else 0) := by
  rw [measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' a hS, Measure.dirac_apply' b hS]
  by_cases hp : p <;> by_cases hq : q <;>
    simp [Set.indicator, ha, hb, hp, hq, ENNReal.toReal_add]

/-- **Failure of the Strict Same-Marginal Property at Finite Blocklength** (`main.tex:163–168`):
there exist explicit Markov kernels `W, V : Kernel ℝ (ℝ × ℝ)` with `SameMarginals W V` whose
achievable message-size sets at `n₁ = n₂ = 1`, `F = spcSet 1 1`, and `ε = 1 / 2` differ. -/
theorem exists_sameMarginals_achievableMessageSizes_ne :
    ∃ (W V : Kernel ℝ (ℝ × ℝ)) (hW : IsMarkovKernel W) (hV : IsMarkovKernel V),
      SameMarginals W V ∧
      @AchievableMessageSizes W hW 1 1 le_rfl (spcSet 1 1) (1 / 2) ≠
        @AchievableMessageSizes V hV 1 1 le_rfl (spcSet 1 1) (1 / 2) := by
  have hpEq := isProbabilityMeasure_smpPairEq
  have hpNe := isProbabilityMeasure_smpPairNe
  let W : Kernel ℝ (ℝ × ℝ) := Kernel.const ℝ smpPairEq
  let V : Kernel ℝ (ℝ × ℝ) :=
    Kernel.piecewise (measurableSet_Iio (a := (0 : ℝ)))
      (Kernel.const ℝ smpPairEq) (Kernel.const ℝ smpPairNe)
  refine ⟨W, V, inferInstance, Kernel.IsMarkovKernel.piecewise, ?_, ?_⟩
  · rw [sameMarginals_def]
    constructor
    · ext x s hs
      rw [Kernel.map_apply' _ measurable_fst _ hs, Kernel.map_apply' _ measurable_fst _ hs]
      by_cases hx : x < 0
      · simp [W, V, Kernel.piecewise_apply, hx]
      · simp only [W, V, Kernel.const_apply, Kernel.piecewise_apply, Set.mem_Iio, hx, ↓reduceIte,
          smpPairEq, smpPairNe, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (measurable_fst hs)]
        by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ∈ s <;> simp [Set.indicator, h0, h1]
    · ext x s hs
      rw [Kernel.map_apply' _ measurable_snd _ hs, Kernel.map_apply' _ measurable_snd _ hs]
      by_cases hx : x < 0
      · simp [W, V, Kernel.piecewise_apply, hx]
      · simp only [W, V, Kernel.const_apply, Kernel.piecewise_apply, Set.mem_Iio, hx, ↓reduceIte,
          smpPairEq, smpPairNe, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (measurable_snd hs)]
        by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ∈ s <;>
          simp [Set.indicator, h0, h1, add_comm]
  · intro heq
    have hVmem : (2, 2) ∈ AchievableMessageSizes V 1 1 le_rfl (spcSet 1 1) (1 / 2) := by
      let enc : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
        fun m₁ m₂ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ if m₁ = m₂ then -1 else 1
      have henc : ∀ m₁ m₂, enc m₁ m₂ ∈ spcSet 1 1 := fun m₁ m₂ ↦ by
        rw [mem_spcSet_iff, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
        by_cases h : m₁ = m₂ <;> simp [enc, h]
      let dec : EuclideanSpace ℝ (Fin 1) → Fin 2 := fun y ↦ if y 0 = 1 then 1 else 0
      have hdec : Measurable dec :=
        Measurable.ite ((MeasurableSet.singleton (1 : ℝ)).preimage
          ((measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 _)))
          measurable_const measurable_const
      refine ⟨⟨enc, henc, dec, hdec, dec, hdec⟩, ?_⟩
      rw [sysErrProb_def]
      have hterm : ∀ (m₁ m₂ : Fin 2),
          (hbChannelKernel V 1 1 le_rfl (enc m₁ m₂)).real
            {y | dec y.1 ≠ m₁ ∨ dec y.2 ≠ m₂} = 1 / 2 := by
        intro m₁ m₂
        let E : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
          {y | dec y.1 ≠ m₁ ∨ dec y.2 ≠ m₂}
        have hE : MeasurableSet E :=
          ((MeasurableSet.singleton m₁).compl.preimage (hdec.comp measurable_fst)).union
            ((MeasurableSet.singleton m₂).compl.preimage (hdec.comp measurable_snd))
        rw [hbChannelKernel_one_apply, measureReal_def,
          Measure.map_apply measurable_smpSingleToPair hE, ← measureReal_def]
        have hpreE := hE.preimage measurable_smpSingleToPair
        by_cases hm : m₁ = m₂
        · subst hm
          have hVx : V (enc m₁ m₁ 0) = smpPairEq := by simp [V, Kernel.piecewise_apply, enc]
          change (V (enc m₁ m₁ 0)).real (smpSingleToPair ⁻¹' E) = 1 / 2
          rw [hVx, smpPairEq,
            measureReal_half_dirac_add_iff _ _ hpreE
              (p := (0 : Fin 2) ≠ m₁) (q := (1 : Fin 2) ≠ m₁)
              (by simp [E, smpSingleToPair, dec]) (by simp [E, smpSingleToPair, dec])]
          fin_cases m₁ <;> norm_num
        · have hVx : V (enc m₁ m₂ 0) = smpPairNe := by simp [V, Kernel.piecewise_apply, enc, hm]
          change (V (enc m₁ m₂ 0)).real (smpSingleToPair ⁻¹' E) = 1 / 2
          rw [hVx, smpPairNe,
            measureReal_half_dirac_add_iff _ _ hpreE
              (p := (0 : Fin 2) ≠ m₁ ∨ (1 : Fin 2) ≠ m₂)
              (q := (1 : Fin 2) ≠ m₁ ∨ (0 : Fin 2) ≠ m₂)
              (by simp [E, smpSingleToPair, dec]) (by simp [E, smpSingleToPair, dec])]
          fin_cases m₁ <;> fin_cases m₂ <;> simp_all
      simp_rw [hterm]; norm_num
    rcases (heq ▸ hVmem) with ⟨code, hcode⟩
    rw [sysErrProb_def] at hcode
    let d₁ : ℝ → Fin 2 := fun u ↦ code.dec₁ (WithLp.toLp 2 fun _ : Fin 1 ↦ u)
    let d₂ : ℝ → Fin 2 := fun v ↦ code.dec₂ (WithLp.toLp 2 fun _ : Fin 1 ↦ v)
    have hWterm : ∀ (m₁ m₂ : Fin 2),
        (hbChannelKernel W 1 1 le_rfl (code.enc m₁ m₂)).real
          {y | code.dec₁ y.1 ≠ m₁ ∨ code.dec₂ y.2 ≠ m₂} =
          (1 / 2 : ℝ) * (if d₁ 0 ≠ m₁ ∨ d₂ 0 ≠ m₂ then 1 else 0) +
            (1 / 2 : ℝ) * (if d₁ 1 ≠ m₁ ∨ d₂ 1 ≠ m₂ then 1 else 0) := by
      intro m₁ m₂
      let E : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
        {y | code.dec₁ y.1 ≠ m₁ ∨ code.dec₂ y.2 ≠ m₂}
      have hE : MeasurableSet E :=
        ((MeasurableSet.singleton m₁).compl.preimage
          (code.dec₁_measurable.comp measurable_fst)).union
          ((MeasurableSet.singleton m₂).compl.preimage
            (code.dec₂_measurable.comp measurable_snd))
      rw [hbChannelKernel_one_apply, measureReal_def,
        Measure.map_apply measurable_smpSingleToPair hE, ← measureReal_def]
      change (W (code.enc m₁ m₂ 0)).real (smpSingleToPair ⁻¹' E) = _
      rw [show W (code.enc m₁ m₂ 0) = smpPairEq from rfl, smpPairEq]
      exact measureReal_half_dirac_add_iff _ _ (hE.preimage measurable_smpSingleToPair)
        (by simp [E, smpSingleToPair, d₁, d₂]) (by simp [E, smpSingleToPair, d₁, d₂])
    have hcount : ∀ (a b : Fin 2),
        (∑ m₁ : Fin 2, ∑ m₂ : Fin 2, (if a ≠ m₁ ∨ b ≠ m₂ then (1 : ℝ) else 0)) = 3 := fun a b ↦
      by exact_mod_cast (by fin_cases a <;> fin_cases b <;> decide :
        (∑ m₁ : Fin 2, ∑ m₂ : Fin 2, (if a ≠ m₁ ∨ b ≠ m₂ then (1 : ℕ) else 0)) = 3)
    simp_rw [hWterm, Finset.sum_add_distrib, ← Finset.mul_sum] at hcode
    rw [hcount (d₁ 0) (d₂ 0), hcount (d₁ 1) (d₂ 1)] at hcode
    norm_num at hcode

end Papers.arxiv_2202_02110
