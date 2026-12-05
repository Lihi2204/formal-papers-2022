module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ennaji, Quentin Mérigot, Luca Nenna,
   Brendan Pass, "Robust risk management via multi-marginal optimal transport",
   arXiv:2211.07694 (v1), https://arxiv.org/abs/2211.07694. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07694.CompactDuality
public import Papers.arxiv_2211_07694.MultidimEquiv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Existence

/-!
# Multidimensional Measures of Risk: Diffuse Reference Measure and Invertible Output

This module formalizes Proposition 34 of Section 7 (`\label{section:multidim}`) of
Ennaji–Mérigot–Nenna–Pass (`arXiv:2211.07694v1`) under standard Lean axioms, establishing
existence, uniqueness, and Borel-measurable Monge graph concentration over $y$ for eq. (19) when
$\nu$ is absolutely continuous with respect to $n$-dimensional Lebesgue measure and $b$ is
continuous and injective on compact support, together with an explicit 2D intended-domain witness.
The equivalence with eq. (19) and Proposition 33 on smooth monotone curves are proved in
`Papers.«arxiv-2211.07694».MultidimEquiv`.

## Main declarations

* `Papers.«arxiv-2211.07694».existsUnique_isOptimalMultiPlan_multidimSurplus`: Proposition 34
  (existence, uniqueness, and Monge graph concentration over $y$ via Kantorovich $s$-conjugate
  potentials and Rademacher's theorem).
* `Papers.«arxiv-2211.07694».exists_multidimSurplus_monge_witness_dim2`: explicit 2D
  intended-domain witness satisfying all hypotheses of Proposition 34 jointly.

## Source correspondence

* Section 7, Proposition 34 (`main.tex` L913–928):
  `existsUnique_isOptimalMultiPlan_multidimSurplus`,
  `exists_multidimSurplus_monge_witness_dim2`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2211_07694

open scoped FinCases

/-! ### 3. Diffuse reference measure & invertible output: Monge uniqueness (Proposition 34) -/

private lemma exists_isOptimalMultiPlan_of_isCompact {m : ℕ} [NeZero m] {Y : Fin m → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, PolishSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {K : ∀ i, Set (Y i)} (hK : ∀ i, IsCompact (K i))
    (μ : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (μ i)] (hμK : ∀ i, μ i (K i) = 1)
    {s : (∀ i, Y i) → ℝ} (hs : Continuous s) :
    ∃ π : Measure (∀ i, Y i), IsOptimalMultiPlan μ s π := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_univ_pi hK).exists_bound_of_continuousOn hs.continuousOn
  let M : ℝ := max M₀ 0
  let g : (∀ i, Y i) → ℝ := fun z ↦ M - s z
  let c : (∀ i, Y i) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (g z)
  have hc_lsc : LowerSemicontinuous c :=
    (ENNReal.continuous_ofReal.comp (continuous_const.sub hs)).lowerSemicontinuous
  obtain ⟨π, hπ_coup, hπ_min⟩ := TauCeti.exists_isMultiCoupling_isMinOn_lintegral (μ := μ)
    (fun _ ↦ isTightMeasureSet_singleton) hc_lsc
  have hae_K : ∀ {σ : Measure (∀ i, Y i)}, TauCeti.Measure.IsMultiCoupling σ μ →
      ∀ᵐ z ∂σ, z ∈ Set.univ.pi K := fun {σ} hσ ↦ by
    rw [ae_iff]
    have hsub : (Set.univ.pi K)ᶜ ⊆ ⋃ i : Fin m, Function.eval i ⁻¹' (K i)ᶜ := fun x hx ↦ by
      rw [Set.mem_compl_iff, Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx; exact Set.mem_iUnion.mpr ⟨i, hi⟩
    refine measure_mono_null hsub ((measure_iUnion_null_iff).mpr fun i ↦ ?_)
    rw [← Measure.map_apply (measurable_pi_apply i) (hK i).isClosed.measurableSet.compl,
      hσ.marginal_eq i, prob_compl_eq_zero_iff (hK i).isClosed.measurableSet]
    exact hμK i
  have hs_int : ∀ {σ : Measure (∀ i, Y i)}, TauCeti.Measure.IsMultiCoupling σ μ →
      Integrable s σ := fun {σ} hσ ↦ by
    have _ : IsProbabilityMeasure σ := hσ.isProbabilityMeasure 0
    have hon : IntegrableOn s (Set.univ.pi K) σ :=
      hs.continuousOn.integrableOn_compact (isCompact_univ_pi hK)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (hae_K hσ)] at hon
  have hg_eval : ∀ {σ : Measure (∀ i, Y i)}, TauCeti.Measure.IsMultiCoupling σ μ →
      0 ≤ ∫ z, g z ∂σ ∧ ∫ z, g z ∂σ = M - ∫ z, s z ∂σ ∧
      ∫⁻ z, c z ∂σ = ENNReal.ofReal (∫ z, g z ∂σ) := fun {σ} hσ ↦ by
    have _ : IsProbabilityMeasure σ := hσ.isProbabilityMeasure 0
    have hint_s := hs_int hσ
    have hint_g : Integrable g σ := (integrable_const M).sub hint_s
    have hae_nn : 0 ≤ᵐ[σ] g := (hae_K hσ).mono fun z hz ↦ by
      dsimp [g, M]
      have h1 : |s z| ≤ M₀ := by simpa using hM₀ z hz
      linarith [le_abs_self (s z), le_max_left M₀ 0]
    refine ⟨integral_nonneg_of_ae hae_nn, ?_,
      (ofReal_integral_eq_lintegral_ofReal hint_g hae_nn).symm⟩
    dsimp [g]
    rw [integral_sub (integrable_const M) hint_s, integral_const, probReal_univ, one_smul]
  refine ⟨π, isOptimalMultiPlan_iff.mpr ⟨hπ_coup, hs_int hπ_coup, fun σ hσ _ ↦ ?_⟩⟩
  obtain ⟨_, hπ_eq, hπ_lint⟩ := hg_eval hπ_coup
  obtain ⟨hσ_nn, hσ_eq, hσ_lint⟩ := hg_eval hσ
  have hle_ofReal : ENNReal.ofReal (∫ z, g z ∂π) ≤ ENNReal.ofReal (∫ z, g z ∂σ) := by
    rw [← hπ_lint, ← hσ_lint]
    exact isMinOn_iff.mp hπ_min σ hσ
  have hle_real := (ENNReal.ofReal_le_ofReal_iff hσ_nn).mp hle_ofReal
  linarith [hπ_eq, hσ_eq]

private lemma measurable_rieszGrad {n : ℕ} (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u₀ y)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let coordMap : E → Fin n → ℝ := fun y r ↦ fderiv ℝ u₀ y (EuclideanSpace.single r 1)
  have hcoord_meas : Measurable coordMap :=
    Measurable.of_eval fun r ↦ measurable_fderiv_apply_const ℝ u₀ (EuclideanSpace.single r 1)
  have heq : (fun y : E ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u₀ y)) =
      (WithLp.toLp 2) ∘ coordMap := by
    ext y r
    have hin : inner ℝ ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u₀ y))
        (EuclideanSpace.single r (1 : ℝ)) = fderiv ℝ u₀ y (EuclideanSpace.single r (1 : ℝ)) :=
      InnerProductSpace.toDual_symm_apply
    dsimp [coordMap]
    rw [← hin, EuclideanSpace.inner_single_right]
    simp
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp hcoord_meas

private lemma exists_measurable_leftInv_on_compact {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [T2Space β] [MeasurableSpace β] [BorelSpace β]
    {S : Set α} (hS : IsCompact S) (hne : S.Nonempty) {b : α → β}
    (hb_cont : Continuous b) (hb_inj : Set.InjOn b S) :
    ∃ b_inv : β → α, Measurable b_inv ∧ (∀ w, b_inv w ∈ S) ∧ ∀ x ∈ S, b_inv (b x) = x := by
  classical
  have _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let Im : Set β := b '' S
  have hIm_comp : IsCompact Im := hS.image hb_cont
  have hIm_meas : MeasurableSet Im := hIm_comp.isClosed.measurableSet
  let e_bij : S ≃ Im := hb_inj.bijOn_image.equiv
  have he_cont : Continuous e_bij :=
    (hb_cont.comp continuous_subtype_val).subtype_mk fun p ↦ ⟨p.1, p.2, rfl⟩
  let h_homeo : S ≃ₜ Im := he_cont.homeoOfEquivCompactToT2
  obtain ⟨x₀, hx₀⟩ := hne
  let b_inv : β → α := fun w ↦ if hw : w ∈ Im then (h_homeo.symm ⟨w, hw⟩).1 else x₀
  have hval_S : Measurable (fun q : Im ↦ (h_homeo.symm q).1) :=
    continuous_subtype_val.comp h_homeo.symm.continuous |>.measurable
  have hemb : MeasurableEmbedding (Subtype.val : Im → β) :=
    MeasurableEmbedding.subtype_coe hIm_meas
  have hb_inv_meas : Measurable b_inv := by
    intro A hA
    have hpre : b_inv ⁻¹' A =
        Subtype.val '' ((fun q : Im ↦ (h_homeo.symm q).1) ⁻¹' A) ∪
          (if x₀ ∈ A then Imᶜ else ∅) := by
      ext w; dsimp [b_inv]
      change (if hw' : w ∈ Im then (h_homeo.symm ⟨w, hw'⟩).1 else x₀) ∈ A ↔
        w ∈ Subtype.val '' ((fun q : Im ↦ (h_homeo.symm q).1) ⁻¹' A) ∪
          (if x₀ ∈ A then Imᶜ else ∅)
      by_cases hw : w ∈ Im
      · have hL : (if hw' : w ∈ Im then (h_homeo.symm ⟨w, hw'⟩).1 else x₀) =
            (h_homeo.symm ⟨w, hw⟩).1 := by simp [hw]
        rw [hL, Set.mem_union]
        constructor
        · intro hAw; exact Or.inl ⟨⟨w, hw⟩, hAw, rfl⟩
        · rintro (⟨q, hAq, hq⟩ | h2)
          · have hqw : q = ⟨w, hw⟩ := Subtype.ext hq
            rwa [hqw] at hAq
          · split_ifs at h2 with hxA
            · exact (h2 hw).elim
            · exact h2.elim
      · have hL : (if hw' : w ∈ Im then (h_homeo.symm ⟨w, hw'⟩).1 else x₀) = x₀ := by simp [hw]
        rw [hL, Set.mem_union]
        constructor
        · intro hxA; right; simp [hxA, hw]
        · rintro (⟨q, _, hq⟩ | h2)
          · exact (hw (hq ▸ q.2)).elim
          · split_ifs at h2 with hxA
            · exact hxA
            · exact h2.elim
    rw [hpre]
    refine (hemb.measurableSet_image.mpr (hval_S hA)).union ?_
    split_ifs <;> [exact hIm_meas.compl; exact MeasurableSet.empty]
  refine ⟨b_inv, hb_inv_meas, fun w ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp [b_inv]; split_ifs with hw
    · exact (h_homeo.symm ⟨w, hw⟩).2
    · exact hx₀
  · have hbx : b x ∈ Im := ⟨x, hx, rfl⟩
    dsimp [b_inv]
    simp only [hbx, ↓reduceDIte]
    have happ : (⟨b x, hbx⟩ : Im) = h_homeo ⟨x, hx⟩ := rfl
    rw [happ, h_homeo.symm_apply_apply]

/-- **Proposition 34**: on Polish Borel spaces `X j` with probability marginals `μ j` supported on
compact sets `K j`, reference probability measure `ν` on `EuclideanSpace ℝ (Fin n)` supported on a
compact set `K₀` and absolutely continuous with respect to Lebesgue measure `volume`, and a
continuous output `b : (∀ j, X j) → EuclideanSpace ℝ (Fin n)` that is injective on `∏ j, K j`,
there exists a unique optimal `(d + 1)`-marginal plan `π` for `augMultidimMarginals ν μ` and
`multidimSurplus b`, and it concentrates on the graph of a Borel-measurable map
`T : EuclideanSpace ℝ (Fin n) → ∀ j, X j` over `y = z 0`. -/
theorem existsUnique_isOptimalMultiPlan_multidimSurplus {d n : ℕ}
    {X : Fin d → Type} [∀ j, TopologicalSpace (X j)] [∀ j, PolishSpace (X j)]
    [∀ j, MeasurableSpace (X j)] [∀ j, BorelSpace (X j)]
    {K₀ : Set (EuclideanSpace ℝ (Fin n))} (hK₀ : IsCompact K₀)
    {K : ∀ j, Set (X j)} (hK : ∀ j, IsCompact (K j))
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν]
    (hνK₀ : ν K₀ = 1) (hν_ac : ν ≪ (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {μ : ∀ j, Measure (X j)} [∀ j, IsProbabilityMeasure (μ j)]
    (hμK : ∀ j, μ j (K j) = 1)
    {b : (∀ j, X j) → EuclideanSpace ℝ (Fin n)} (hb_cont : Continuous b)
    (hb_inj : Set.InjOn b (Set.univ.pi K)) :
    (∃! π, IsOptimalMultiPlan (augMultidimMarginals ν μ) (multidimSurplus b) π) ∧
    ∃ T : EuclideanSpace ℝ (Fin n) → ∀ j, X j,
      Measurable T ∧ (∀ y, T y ∈ Set.univ.pi K) ∧
      ∀ π, IsOptimalMultiPlan (augMultidimMarginals ν μ) (multidimSurplus b) π →
        π = ν.map (fun y ↦ Fin.cases
          (motive := fun i ↦
            Fin.cases (motive := fun _ ↦ Type) (EuclideanSpace ℝ (Fin n)) X i)
          y (T y)) ∧
        ∀ᵐ z ∂π, (fun j ↦ z j.succ) = T (z 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Y : Fin (d + 1) → Type := Fin.cases (motive := fun _ ↦ Type) E X
  let K_aug : ∀ i : Fin (d + 1), Set (Y i) := Fin.cases (motive := fun i ↦ Set (Y i)) K₀ K
  have hK_aug : ∀ i : Fin (d + 1), IsCompact (K_aug i) :=
    Fin.cases (motive := fun i ↦ IsCompact (K_aug i)) hK₀ hK
  let μ_aug : ∀ i : Fin (d + 1), Measure (Y i) := augMultidimMarginals ν μ
  have hprob_aug : ∀ i : Fin (d + 1), IsProbabilityMeasure (μ_aug i) :=
    Fin.cases (motive := fun i ↦ IsProbabilityMeasure (μ_aug i))
      ((augMultidimMarginals_zero ν μ).symm.ndrec (motive := fun m ↦ IsProbabilityMeasure m)
        ‹IsProbabilityMeasure ν›)
      (fun j ↦ (augMultidimMarginals_succ ν μ j).symm.ndrec
        (motive := fun m ↦ IsProbabilityMeasure m) (inferInstance : IsProbabilityMeasure (μ j)))
  have hμK_aug : ∀ i : Fin (d + 1), μ_aug i (K_aug i) = 1 :=
    Fin.cases (motive := fun i ↦ μ_aug i (K_aug i) = 1)
      ((augMultidimMarginals_zero ν μ).symm.ndrec (motive := fun m ↦ m (K_aug 0) = 1) hνK₀)
      (fun j ↦ (augMultidimMarginals_succ ν μ j).symm.ndrec
        (motive := fun m ↦ m (K_aug j.succ) = 1) (hμK j))
  let headFn : (∀ i : Fin (d + 1), Y i) → E := fun z ↦ z 0
  let tailFn : (∀ i : Fin (d + 1), Y i) → ∀ j : Fin d, X j := fun z j ↦ z j.succ
  have hhead_cont : Continuous headFn := continuous_apply (0 : Fin (d + 1))
  have htail_cont : Continuous tailFn := continuous_pi fun j ↦ continuous_apply j.succ
  let s : (∀ i, Y i) → ℝ := multidimSurplus b
  have hs_cont : Continuous s := by
    have hs_eq : s = fun z ↦ inner ℝ (b (tailFn z)) (headFn z) :=
      funext fun z ↦ multidimSurplus_apply b z
    rw [hs_eq]
    exact (hb_cont.comp htail_cont).inner hhead_cont
  obtain ⟨π_ex, hπ_ex⟩ :=
    @exists_isOptimalMultiPlan_of_isCompact (d + 1) _ Y _ _ _ _ K_aug hK_aug μ_aug hprob_aug
      hμK_aug s hs_cont
  obtain ⟨u, hu_cont, -, -, -, hu_supp, hu_conj⟩ :=
    @exists_sConjugate_multiPotentials_of_isCompact (d + 1) _ Y _ _ _ _ K_aug hK_aug μ_aug
      hprob_aug hμK_aug s hs_cont
  have hne_Kaug : ∀ i, (K_aug i).Nonempty := fun i ↦ by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact zero_ne_one ((h ▸ hμK_aug i).symm.trans measure_empty).symm
  have hne_piK : (Set.univ.pi K).Nonempty := by
    choose x hx using fun j : Fin d ↦ hne_Kaug j.succ
    exact ⟨x, fun j _ ↦ hx j⟩
  have hne_piKaug : Nonempty (Set.univ.pi K_aug) := by
    choose z hz using hne_Kaug
    exact ⟨⟨z, fun i _ ↦ hz i⟩⟩
  have _ : CompactSpace (Set.univ.pi K_aug) :=
    isCompact_iff_compactSpace.mp (isCompact_univ_pi hK_aug)
  let u₀ : E → ℝ := u (0 : Fin (d + 1))
  have hs_upd0 : ∀ (z : ∀ i, Y i) (y : E),
      s (Function.update z 0 (y : Y 0)) = inner ℝ (b (tailFn z)) y := by
    intro z y
    dsimp [s]; rw [multidimSurplus_apply]
    have h0 : (Function.update z 0 (y : Y 0) 0 : E) = y :=
      @Function.update_self (Fin (d + 1)) Y _ 0 (y : Y 0) z
    have hsucc : (fun j : Fin d ↦ (Function.update z 0 (y : Y 0) j.succ : X j)) =
        tailFn z := by
      ext j
      exact @Function.update_of_ne (Fin (d + 1)) Y _ j.succ 0 (Fin.succ_ne_zero j) (y : Y 0) z
    change inner ℝ (b (fun j ↦ (Function.update z 0 (y : Y 0) j.succ : X j)))
      (Function.update z 0 (y : Y 0) 0 : E) = _
    rw [h0, hsucc]
  have hbdd_u₀ : ∀ y : E, BddAbove (Set.range fun z : Set.univ.pi K_aug ↦
      s (Function.update z.1 0 (y : Y 0)) - ∑ r ∈ Finset.univ.erase 0, u r (z.1 r)) := fun y ↦ by
    have hc : Continuous (fun z : Set.univ.pi K_aug ↦
        inner ℝ (b (tailFn z.1)) y - ∑ r ∈ Finset.univ.erase 0, u r (z.1 r)) := by
      refine ((hb_cont.comp (htail_cont.comp continuous_subtype_val)).inner continuous_const).sub ?_
      exact continuous_finsetSum _ fun r _ ↦
        (hu_cont r).comp ((continuous_apply r).comp continuous_subtype_val)
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨B, ?_⟩
    rintro _ ⟨z, rfl⟩
    change s (Function.update z.1 0 (y : Y 0)) - ∑ r ∈ Finset.univ.erase 0, u r (z.1 r) ≤ B
    rw [hs_upd0 z.1 y]
    exact (le_abs_self _).trans (by simpa using hB z (Set.mem_univ z))
  obtain ⟨B₀, hB₀⟩ := (isCompact_univ_pi hK).exists_bound_of_continuousOn hb_cont.continuousOn
  let C_lip : ℝ≥0 := ⟨max B₀ 0, le_max_right B₀ 0⟩
  have hu₀_lip : LipschitzWith C_lip u₀ := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    have hbound : ∀ p q : E, u₀ p - u₀ q ≤ (C_lip : ℝ) * dist p q := fun p q ↦ by
      rw [sub_le_iff_le_add]
      dsimp [u₀]
      rw [hu_conj 0 p]
      refine ciSup_le fun z ↦ ?_
      have hzq : s (Function.update z.1 0 (q : Y 0)) -
          ∑ r ∈ Finset.univ.erase 0, u r (z.1 r) ≤ u 0 q := by
        rw [hu_conj 0 q]
        exact le_ciSup (hbdd_u₀ q) z
      have htail_K : tailFn z.1 ∈ Set.univ.pi K :=
        fun j _ ↦ z.2 j.succ (Set.mem_univ j.succ)
      have hb_norm : ‖b (tailFn z.1)‖ ≤ (C_lip : ℝ) :=
        (hB₀ _ htail_K).trans (le_max_left B₀ 0)
      have hdiff : s (Function.update z.1 0 (p : Y 0)) - s (Function.update z.1 0 (q : Y 0)) ≤
          (C_lip : ℝ) * dist p q := by
        rw [hs_upd0, hs_upd0, ← inner_sub_right]
        exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
          (by rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_right hb_norm dist_nonneg))
      linarith
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨hbound y₁ y₂, dist_comm y₂ y₁ ▸ hbound y₂ y₁⟩
  have hdiff_vol : ∀ᵐ y ∂(volume : Measure E), DifferentiableAt ℝ u₀ y := by
    filter_upwards [LocallyLipschitzOn.ae_differentiableAt_of_mem
      (hu₀_lip.locallyLipschitz.locallyLipschitzOn (s := Set.univ)) isOpen_univ] with y hy
    exact hy (Set.mem_univ y)
  have hdiff_ν : ∀ᵐ y ∂ν, DifferentiableAt ℝ u₀ y := hν_ac hdiff_vol
  have henvelope : ∀ {π : Measure (∀ i, Y i)}, IsOptimalMultiPlan μ_aug s π →
      ∀ z ∈ π.support, DifferentiableAt ℝ u₀ (headFn z) →
      tailFn z ∈ Set.univ.pi K ∧
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u₀ (headFn z)) = b (tailFn z) := by
    intro π hopt z hz hd
    obtain ⟨hzK, hz_eq⟩ := hu_supp π hopt z hz
    have htail_K : tailFn z ∈ Set.univ.pi K := fun j _ ↦ hzK j.succ (Set.mem_univ _)
    have hsum_split : ∑ i, u i (z i) =
        u₀ (headFn z) + ∑ r ∈ Finset.univ.erase 0, u r (z r) :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ u i (z i)) (Finset.mem_univ 0)).symm
    have hs_z : s z = inner ℝ (b (tailFn z)) (headFn z) := multidimSurplus_apply b z
    have hu₀_z0 : u₀ (headFn z) = inner ℝ (b (tailFn z)) (headFn z) -
        ∑ r ∈ Finset.univ.erase 0, u r (z r) := by
      linarith [hz_eq, hsum_split, hs_z]
    have hmin : IsLocalMin (fun y' : E ↦ u₀ y' - inner ℝ (b (tailFn z)) y') (headFn z) := by
      refine Eventually.of_forall fun y' ↦ ?_
      have hge : inner ℝ (b (tailFn z)) y' -
          ∑ r ∈ Finset.univ.erase 0, u r (z r) ≤ u₀ y' := by
        dsimp [u₀]; rw [hu_conj 0 y', ← hs_upd0 z y']
        exact le_ciSup (hbdd_u₀ y') ⟨z, hzK⟩
      dsimp only
      linarith [hu₀_z0, hge]
    let L_b : E →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E (b (tailFn z))
    have hLb_fd : HasFDerivAt (fun y' : E ↦ inner ℝ (b (tailFn z)) y') L_b (headFn z) := by
      have heq : (fun y' : E ↦ inner ℝ (b (tailFn z)) y') = L_b := by
        ext y'; simp [L_b]
      rw [heq]
      exact L_b.hasFDerivAt
    have hzero := hmin.hasFDerivAt_eq_zero (hd.hasFDerivAt.sub hLb_fd)
    have hfd_eq : fderiv ℝ u₀ (headFn z) = L_b := sub_eq_zero.mp hzero
    refine ⟨htail_K, ?_⟩
    rw [hfd_eq]
    exact (InnerProductSpace.toDual ℝ E).symm_apply_apply (b (tailFn z))
  obtain ⟨b_inv, hb_inv_meas, hb_inv_mem, hb_inv_left⟩ :=
    exists_measurable_leftInv_on_compact (isCompact_univ_pi hK) hne_piK hb_cont hb_inj
  let T : E → ∀ j, X j :=
    fun y ↦ b_inv ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u₀ y))
  have hT_meas : Measurable T := hb_inv_meas.comp (measurable_rieszGrad u₀)
  have hT_mem : ∀ y, T y ∈ Set.univ.pi K := fun y ↦ hb_inv_mem _
  let G_T : E → ∀ i, Y i := fun y ↦ Fin.cases (motive := fun i ↦ Y i) y (T y)
  have hGT_meas : Measurable G_T := by
    refine Measurable.of_eval fun i ↦ Fin.cases measurable_id (fun j ↦ ?_) i
    exact (measurable_pi_apply j).comp hT_meas
  have hchar : ∀ π, IsOptimalMultiPlan μ_aug s π →
      π = ν.map G_T ∧ ∀ᵐ z ∂π, (fun j ↦ z j.succ) = T (z 0) := by
    intro π hopt
    obtain ⟨hπ, _, _⟩ := isOptimalMultiPlan_iff.mp hopt
    have h0_eq : π.map headFn = ν :=
      (hπ.marginal_eq 0).trans (augMultidimMarginals_zero ν μ)
    have hm0 : MeasurePreserving headFn π ν :=
      ⟨hhead_cont.measurable, h0_eq⟩
    have hae_supp : ∀ᵐ z ∂π, z ∈ π.support := ae_iff.mpr π.measure_compl_support
    have hae_diff : ∀ᵐ z ∂π, DifferentiableAt ℝ u₀ (headFn z) :=
      hm0.quasiMeasurePreserving.ae hdiff_ν
    have hae_tail : ∀ᵐ z ∂π, (fun j ↦ z j.succ) = T (z 0) := by
      filter_upwards [hae_supp, hae_diff] with z hz hd
      obtain ⟨htail_K, hgrad⟩ := henvelope hopt z hz hd
      dsimp [T]
      change tailFn z = b_inv ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u₀ (headFn z)))
      rw [hgrad, hb_inv_left _ htail_K]
    have hae_id : (id : (∀ i, Y i) → ∀ i, Y i) =ᵐ[π] (G_T ∘ headFn) := by
      filter_upwards [hae_tail] with z hzt
      ext i; refine Fin.cases rfl (fun j ↦ ?_) i
      exact congr_fun hzt j
    have hπ_eq : π = ν.map G_T := by
      calc π = π.map id := Measure.map_id.symm
        _ = π.map (G_T ∘ headFn) := Measure.map_congr hae_id
        _ = (π.map headFn).map G_T :=
            (Measure.map_map hGT_meas hhead_cont.measurable).symm
        _ = ν.map G_T := by rw [h0_eq]
    exact ⟨hπ_eq, hae_tail⟩
  have hGT_opt : IsOptimalMultiPlan μ_aug s (ν.map G_T) := (hchar π_ex hπ_ex).1 ▸ hπ_ex
  exact ⟨⟨ν.map G_T, hGT_opt, fun π hopt ↦ (hchar π hopt).1⟩, T, hT_meas, hT_mem, hchar⟩

/-- **Explicit 2D intended-domain non-vacuity witness for Proposition 34**: for `n = 2` and `d = 2`
with Lebesgue marginals `μ_1, μ_2` on `[0, 1]`, Lebesgue reference measure `ν` on `[0, 1]^2` in
`EuclideanSpace ℝ (Fin 2)`, and `b = WithLp.toLp 2`, all hypotheses of
`existsUnique_isOptimalMultiPlan_multidimSurplus` hold jointly and yield a unique optimal
3-marginal plan concentrated on a measurable Monge graph over `y`. -/
theorem exists_multidimSurplus_monge_witness_dim2 :
    let K : Fin 2 → Set ℝ := fun _ ↦ Set.Icc (0 : ℝ) 1
    let K₀ : Set (EuclideanSpace ℝ (Fin 2)) := (WithLp.toLp 2) '' Set.univ.pi K
    let μ : Fin 2 → Measure ℝ := fun _ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)
    let ν : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict K₀
    let b : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
    IsCompact K₀ ∧ (∀ j, IsCompact (K j)) ∧
      IsProbabilityMeasure ν ∧ ν K₀ = 1 ∧
      (ν ≪ (volume : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ j, IsProbabilityMeasure (μ j)) ∧ (∀ j, μ j (K j) = 1) ∧
      Continuous b ∧ Set.InjOn b (Set.univ.pi K) ∧
      (∃! π, IsOptimalMultiPlan (augMultidimMarginals ν μ) (multidimSurplus b) π) ∧
      ∃ T : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ),
        Measurable T ∧ (∀ y, T y ∈ Set.univ.pi K) ∧
        ∀ π, IsOptimalMultiPlan (augMultidimMarginals ν μ) (multidimSurplus b) π →
          π = ν.map (fun y ↦ Fin.cases
            (motive := fun i ↦
              Fin.cases (motive := fun _ ↦ Type) (EuclideanSpace ℝ (Fin 2)) (fun _ ↦ ℝ) i)
            y (T y)) ∧
          ∀ᵐ z ∂π, (fun j ↦ z j.succ) = T (z 0) := by
  intro K K₀ μ ν b
  have hK : ∀ j : Fin 2, IsCompact (K j) := fun _ ↦ isCompact_Icc
  have hb_cont : Continuous b := PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)
  have hb_inj : Set.InjOn b (Set.univ.pi K) :=
    (WithLp.toLp_injective 2).injOn
  have hK₀ : IsCompact K₀ := (isCompact_univ_pi hK).image hb_cont
  have hvol_Icc : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Icc]; norm_num
  have hprob_μ : ∀ j : Fin 2, IsProbabilityMeasure (μ j) := fun _ ↦
    ⟨by dsimp [μ]; rw [Measure.restrict_apply_univ, hvol_Icc]⟩
  have hμK : ∀ j : Fin 2, μ j (K j) = 1 := fun _ ↦ by
    dsimp [μ, K]; rw [Measure.restrict_apply_self, hvol_Icc]
  have hvol_K₀ : (volume : Measure (EuclideanSpace ℝ (Fin 2))) K₀ = 1 := by
    have hmp := PiLp.volume_preserving_toLp (ι := Fin 2)
    rw [← hmp.map_eq, Measure.map_apply hb_cont.measurable hK₀.isClosed.measurableSet,
      Set.preimage_image_eq _ (WithLp.toLp_injective 2), volume_pi_pi]
    simp [K, hvol_Icc]
  have hprob_ν : IsProbabilityMeasure ν :=
    ⟨by dsimp [ν]; rw [Measure.restrict_apply_univ, hvol_K₀]⟩
  have hνK₀ : ν K₀ = 1 := by dsimp [ν]; rw [Measure.restrict_apply_self, hvol_K₀]
  have hν_ac : ν ≪ (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    Measure.restrict_le_self.absolutelyContinuous
  obtain ⟨huniq, hgraph⟩ :=
    @existsUnique_isOptimalMultiPlan_multidimSurplus 2 2 (fun _ ↦ ℝ) _ _ _ _ K₀ hK₀ K hK
      ν hprob_ν hνK₀ hν_ac μ hprob_μ hμK b hb_cont hb_inj
  exact ⟨hK₀, hK, hprob_ν, hνK₀, hν_ac, hprob_μ, hμK, hb_cont, hb_inj, huniq, hgraph⟩

end Papers.arxiv_2211_07694
