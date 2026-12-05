module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Gitton, "Outer approximations of
   classical multi-network correlations", arXiv:2202.04103 (v1),
   https://arxiv.org/abs/2202.04103. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2202_04103.NetworkDefs
public import Papers.arxiv_2202_04103.PostselectedInflationDefs

/-!
# Certification and Monotonicity of Postselected Inflation

Formalizes the certification theorem ($\mathcal{L}((\mathcal{N}_c)) \subseteq
\mathcal{I}((\mathcal{N}_c), n, m)$) and the hierarchy monotonicity theorem in both $n$ and $m$
for postselected inflation under standard Lean axioms, together with the reusable coordinate
embedding measure-preservation and permutation pushforward lemmas.

## Main declarations

- `Papers.arxiv_2202_04103.measurePreserving_sourceSpace_embedding`: restricting
  `sourceMeasure n` along an embedding `e : κ ↪ Fin n` preserves product Lebesgue measure.
- `Papers.arxiv_2202_04103.uniformFintype_perm_map_embedding`: pushing forward the uniform
  distribution on `Equiv.Perm (Fin n)` via precomposition with `e₀ : κ ↪ Fin n` yields the
  uniform distribution on `κ ↪ Fin n`.
- `Papers.arxiv_2202_04103.causalCompatibleSet_subset_postselectedInflationSet`: certification
  $\mathcal{L}((\mathcal{N}_c)) \subseteq \mathcal{I}((\mathcal{N}_c), n, m)$.
- `Papers.arxiv_2202_04103.postselectedInflationSet_mono_m`: monotonicity in $m$ at fixed $n$.
- `Papers.arxiv_2202_04103.postselectedInflationSet_mono_n`: monotonicity in $n$ at fixed $m$.
- `Papers.arxiv_2202_04103.postselectedInflationSet_mono`: joint monotonicity in $(n, m)$.

## Source correspondence

In `general_convex_out_approx.tex` (`arXiv:2202.04103v1`):
- Section 6.3 and Appendix B.2:
  `causalCompatibleSet_subset_postselectedInflationSet`.
- Section 6.3 and Appendix B.3:
  `postselectedInflationSet_mono_m`, `postselectedInflationSet_mono_n`,
  `postselectedInflationSet_mono`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04103

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

universe u

section EmbeddingHelpers

/-- Projecting the continuous source space `SourceSpace n` onto the image of an embedding
`e : κ ↪ Fin n` preserves product Lebesgue measure. -/
theorem measurePreserving_sourceSpace_embedding {κ : Type*} [Fintype κ] {n : ℕ}
    (e : κ ↪ Fin n) :
    MeasurePreserving (fun (ω : SourceSpace n) (j : κ) ↦ ω (e j)) (sourceMeasure n)
      (Measure.pi (fun _ : κ ↦ (volume : Measure unitInterval))) := by
  classical
  have hf : Measurable (fun (ω : SourceSpace n) (j : κ) ↦ ω (e j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e j)
  refine ⟨hf, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs)]
  let t : Fin n → Set unitInterval := fun i ↦
    if hi : i ∈ Set.range e then s (Classical.choose hi) else Set.univ
  have ht_apply : ∀ j : κ, t (e j) = s j := fun j ↦ by
    have hj : e j ∈ Set.range e := ⟨j, rfl⟩
    dsimp only [t]
    split_ifs
    exact congrArg s (e.injective (Classical.choose_spec hj))
  have ht_notin : ∀ i : Fin n, i ∉ Set.range e → t i = Set.univ := fun i hi ↦ by
    dsimp only [t]
    split_ifs
    rfl
  have hpre : (fun (ω : SourceSpace n) (j : κ) ↦ ω (e j)) ⁻¹' Set.univ.pi s =
      Set.univ.pi t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h i
      by_cases hi : i ∈ Set.range e
      · rcases hi with ⟨j, rfl⟩
        rw [ht_apply j]
        exact h j
      · rw [ht_notin i hi]
        trivial
    · intro h j
      rw [← ht_apply j]
      exact h (e j)
  rw [hpre, sourceMeasure_def, Measure.pi_pi]
  have hpart :
      (∏ r : {i : Fin n // i ∈ Set.range e} ⊕ {i : Fin n // i ∉ Set.range e},
        match r with
        | Sum.inl i => (volume : Measure unitInterval) (t i.1)
        | Sum.inr i => (volume : Measure unitInterval) (t i.1)) =
      ∏ i : Fin n, (volume : Measure unitInterval) (t i) := by
    refine Fintype.prod_equiv (Equiv.Set.sumCompl (Set.range e)) _ _ fun r ↦ ?_
    cases r <;> rfl
  rw [← hpart, Fintype.prod_sum_type]
  have hcompl :
      (∏ i : {i : Fin n // i ∉ Set.range e}, (volume : Measure unitInterval) (t i.1)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [ht_notin i.1 i.2, measure_univ]
  rw [hcompl, mul_one]
  refine (Fintype.prod_equiv (Equiv.ofInjective e e.injective)
    (fun j : κ ↦ (volume : Measure unitInterval) (s j))
    (fun r : Set.range e ↦ (volume : Measure unitInterval) (t r.1)) fun j ↦ ?_).symm
  change (volume : Measure unitInterval) (s j) = (volume : Measure unitInterval) (t (e j))
  rw [ht_apply j]

private noncomputable def permFiberEquiv {κ : Type*} {n : ℕ} (e₀ e : κ ↪ Fin n) :
    {π : Equiv.Perm (Fin n) // e₀.trans π.toEmbedding = e} ≃
      ({y : Fin n // y ∉ Set.range e₀} ≃ {z : Fin n // z ∉ Set.range e}) :=
  { toFun := fun π ↦
      { toFun := fun y ↦
          ⟨π.1 y.1, fun ⟨k, hk⟩ ↦
            y.2 ⟨k, π.1.injective ((DFunLike.congr_fun π.2 k).trans hk)⟩⟩
        invFun := fun z ↦
          ⟨π.1.symm z.1, fun ⟨k, hk⟩ ↦ z.2 ⟨k, by
            have h1 : π.1 (e₀ k) = e k := DFunLike.congr_fun π.2 k
            have h2 : e₀ k = π.1.symm z.1 := hk
            rw [h2, π.1.apply_symm_apply] at h1
            exact h1.symm⟩⟩
        left_inv := fun y ↦ Subtype.ext (π.1.symm_apply_apply y.1)
        right_inv := fun z ↦ Subtype.ext (π.1.apply_symm_apply z.1) }
    invFun := fun σ ↦
      let _ := Classical.propDecidable
      let toF : Fin n → Fin n := fun y ↦
        if hy : y ∈ Set.range e₀ then e (Classical.choose hy) else (σ ⟨y, hy⟩).1
      let invF : Fin n → Fin n := fun z ↦
        if hz : z ∈ Set.range e then e₀ (Classical.choose hz) else (σ.symm ⟨z, hz⟩).1
      have hleft : ∀ y : Fin n, invF (toF y) = y := fun y ↦ by
        dsimp only [toF, invF]
        split_ifs with hy hz hz
        · have hch : Classical.choose hz = Classical.choose hy :=
            e.injective (Classical.choose_spec hz)
          rw [hch]
          exact Classical.choose_spec hy
        · exact False.elim (hz ⟨Classical.choose hy, rfl⟩)
        · exact False.elim ((σ ⟨y, hy⟩).2 hz)
        · exact congrArg Subtype.val (σ.symm_apply_apply ⟨y, hy⟩)
      have hright : ∀ z : Fin n, toF (invF z) = z := fun z ↦ by
        dsimp only [toF, invF]
        split_ifs with hz hy hy
        · have hch : Classical.choose hy = Classical.choose hz :=
            e₀.injective (Classical.choose_spec hy)
          rw [hch]
          exact Classical.choose_spec hz
        · exact False.elim (hy ⟨Classical.choose hz, rfl⟩)
        · exact False.elim ((σ.symm ⟨z, hz⟩).2 hy)
        · exact congrArg Subtype.val (σ.apply_symm_apply ⟨z, hz⟩)
      let π : Equiv.Perm (Fin n) := ⟨toF, invF, hleft, hright⟩
      have hπ : e₀.trans π.toEmbedding = e := Function.Embedding.ext fun k ↦ by
        change toF (e₀ k) = e k
        dsimp only [toF]
        split_ifs with hk
        · exact congrArg e (e₀.injective (Classical.choose_spec hk))
        · exact (hk ⟨k, rfl⟩).elim
      ⟨π, hπ⟩
    left_inv := fun π ↦ by
      classical
      refine Subtype.ext (Equiv.ext fun y ↦ ?_)
      change (if hy : y ∈ Set.range e₀ then e (Classical.choose hy) else π.1 y) = π.1 y
      split_ifs with hy
      · have h1 : π.1 (e₀ (Classical.choose hy)) = e (Classical.choose hy) :=
          DFunLike.congr_fun π.2 (Classical.choose hy)
        rw [Classical.choose_spec hy] at h1
        exact h1.symm
      · rfl
    right_inv := fun σ ↦ by
      classical
      refine Equiv.ext fun ⟨y, hy⟩ ↦ Subtype.ext ?_
      change (if h : y ∈ Set.range e₀ then e (Classical.choose h) else (σ ⟨y, h⟩).1) =
        (σ ⟨y, hy⟩).1
      split_ifs
      rfl }

/-- Pushing forward `PMF.uniformFintype (Equiv.Perm (Fin n))` along precomposition with a fixed
embedding `e₀ : κ ↪ Fin n` yields `PMF.uniformFintype (κ ↪ Fin n)`. -/
theorem uniformFintype_perm_map_embedding {κ : Type*} [Fintype κ] {n : ℕ}
    (e₀ : κ ↪ Fin n) :
    have : Nonempty (κ ↪ Fin n) := ⟨e₀⟩
    (PMF.uniformFintype (Equiv.Perm (Fin n))).map (fun π ↦ e₀.trans π.toEmbedding) =
      PMF.uniformFintype (κ ↪ Fin n) := by
  classical
  dsimp only
  have : Nonempty (κ ↪ Fin n) := ⟨e₀⟩
  have hfiber_card : ∀ e : κ ↪ Fin n,
      Finset.card (Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦
        e₀.trans π.toEmbedding = e)) = Nat.factorial (n - Fintype.card κ) := by
    intro e
    have h1 :
        Finset.card (Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦
          e₀.trans π.toEmbedding = e)) =
          Fintype.card ({y : Fin n // y ∉ Set.range e₀} ≃ {z : Fin n // z ∉ Set.range e}) := by
      calc
        Finset.card (Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦
            e₀.trans π.toEmbedding = e))
            = Fintype.card {π : Equiv.Perm (Fin n) // e₀.trans π.toEmbedding = e} :=
          (Fintype.card_subtype _).symm
        _ = Fintype.card ({y : Fin n // y ∉ Set.range e₀} ≃ {z : Fin n // z ∉ Set.range e}) :=
          Fintype.card_congr (permFiberEquiv e₀ e)
    have hc0 : Fintype.card {y : Fin n // y ∉ Set.range e₀} = n - Fintype.card κ := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_range e₀]
    have hce : Fintype.card {z : Fin n // z ∉ Set.range e} = n - Fintype.card κ := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_range e]
    let σ₀ : {y : Fin n // y ∉ Set.range e₀} ≃ {z : Fin n // z ∉ Set.range e} :=
      Fintype.equivOfCardEq (hc0.trans hce.symm)
    rw [h1, Fintype.card_equiv σ₀, hc0]
  let K : ℝ≥0∞ :=
    (Nat.factorial (n - Fintype.card κ) : ℝ≥0∞) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹
  have hconst : ∀ e : κ ↪ Fin n,
      ((PMF.uniformFintype (Equiv.Perm (Fin n))).map
        (fun π ↦ e₀.trans π.toEmbedding)) e = K := by
    intro e
    rw [PMF.map_apply, tsum_fintype]
    trans ∑ π : Equiv.Perm (Fin n),
        (if e₀.trans π.toEmbedding = e then
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ else 0)
    · refine Finset.sum_congr rfl fun π _ ↦ ?_
      rw [PMF.uniformFintype_apply]
      by_cases h : e = e₀.trans π.toEmbedding
      · have h' : e₀.trans π.toEmbedding = e := h.symm
        split_ifs; simp_all
      · have h' : e₀.trans π.toEmbedding ≠ e := fun hc ↦ h hc.symm
        split_ifs; simp_all
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        hfiber_card e]
  have hsum1 : ∑ e : κ ↪ Fin n,
      ((PMF.uniformFintype (Equiv.Perm (Fin n))).map
        (fun π ↦ e₀.trans π.toEmbedding)) e = 1 := by
    let μ := (PMF.uniformFintype (Equiv.Perm (Fin n))).map (fun π ↦ e₀.trans π.toEmbedding)
    exact (tsum_fintype μ).symm.trans μ.tsum_coe
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum1
  have hc_ne : (Fintype.card (κ ↪ Fin n) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hc_top : (Fintype.card (κ ↪ Fin n) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hK : K = (Fintype.card (κ ↪ Fin n) : ℝ≥0∞)⁻¹ := by
    calc
      K = (Fintype.card (κ ↪ Fin n) : ℝ≥0∞)⁻¹ *
            ((Fintype.card (κ ↪ Fin n) : ℝ≥0∞) * K) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne hc_top, one_mul]
      _ = (Fintype.card (κ ↪ Fin n) : ℝ≥0∞)⁻¹ * 1 := by rw [hsum1]
      _ = (Fintype.card (κ ↪ Fin n) : ℝ≥0∞)⁻¹ := mul_one _
  ext e
  rw [hconst e, hK, PMF.uniformFintype_apply]

end EmbeddingHelpers

section Certification

private lemma lintegral_finset_sum_fin {Ω ι : Type*} [MeasurableSpace Ω] (Λ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ ω, ∑ i ∈ s, f i ω ∂Λ = ∑ i ∈ s, ∫⁻ ω, f i ω ∂Λ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hf_a : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, Measurable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert has]
    rw [lintegral_add_left hf_a, ih hf_s]

private lemma measurePreserving_curry_sourceSpace (m S : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin m) (Fin S) unitInterval)
      (Measure.pi (fun _ : Fin m × Fin S ↦ (volume : Measure unitInterval)))
      (Measure.pi (fun _ : Fin m ↦ sourceMeasure S)) := by
  let e := (MeasurableEquiv.curry (Fin m) (Fin S) unitInterval).symm
  refine MeasurePreserving.symm e ?_
  refine ⟨e.measurable, (Measure.pi_eq fun t ht ↦ ?_).symm⟩
  rw [e.map_apply]
  have hpre : e ⁻¹' Set.univ.pi t =
      Set.univ.pi (fun g : Fin m ↦ Set.univ.pi (fun i : Fin S ↦ t (g, i))) := by
    ext y
    simp only [e, MeasurableEquiv.coe_curry_symm, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, Function.uncurry_apply_pair, Prod.forall]
  rw [hpre, Measure.pi_pi]
  simp_rw [sourceMeasure_def, Measure.pi_pi]
  exact (Fintype.prod_prod_type
    (fun gp : Fin m × Fin S ↦ (volume : Measure unitInterval) (t gp))).symm

/-- **Certification theorem**: any causally compatible tuple of
distributions `p ∈ causalCompatibleSet M Out` belongs to `postselectedInflationSet M Out n m`
whenever `0 < n` and `∀ c, M.numSources c * m ≤ n`. -/
theorem causalCompatibleSet_subset_postselectedInflationSet
    (M : MultiNetworkScenario) (Out : Fin M.numStrategies → Type u)
    [∀ k, Fintype (Out k)] {n m : ℕ} (hn : 0 < n)
    (hnm : ∀ c, M.numSources c * m ≤ n) :
    causalCompatibleSet M Out ⊆ postselectedInflationSet M Out n m := by
  classical
  intro p hp
  rw [mem_causalCompatibleSet_iff] at hp
  rcases hp with ⟨f₀, hf₀, hp_eq⟩
  let Ω : Type u := ULift.{u} (SourceSpace n)
  let hΩ : MeasurableSpace Ω := MeasurableSpace.comap ULift.down inferInstance
  have hdown : Measurable (ULift.down : Ω → SourceSpace n) := fun _ hs ↦ ⟨_, hs, rfl⟩
  have hup : Measurable (ULift.up : SourceSpace n → Ω) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ht
  let Λ : Measure Ω := Measure.map ULift.up (sourceMeasure n)
  have hΛ : IsProbabilityMeasure Λ :=
    ⟨by rw [Measure.map_apply hup MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let A : ∀ k, (Fin (M.inputArity k) → Fin n) → Ω → Out k :=
    fun k v ω ↦ f₀ k (fun i ↦ ω.down (v i))
  have hA : ∀ k u a, MeasurableSet {ω : Ω | A k u ω = a} := fun k u a ↦ by
    have hproj : Measurable (fun (ω : Ω) i ↦ ω.down (u i)) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (u i)).comp hdown
    exact hproj ((isMeasurableFiber_iff (f₀ k)).mp (hf₀ k) a)
  rw [postselectedInflationSet_def]
  refine ⟨hn, hnm, Ω, hΩ, Λ, hΛ, A, hA, fun c a ↦ ?_⟩
  have hmeas_det :
      Measurable (fun ω : Ω ↦
        detPostselectedPMF M n m hn c (hnm c) (fun k v ↦ A k v ω) a) :=
    measurable_detPostselectedPMF hn c (hnm c) A hA a
  have hpull :
      (∫⁻ ω, detPostselectedPMF M n m hn c (hnm c) (fun k v ↦ A k v ω) a ∂Λ) =
        ∫⁻ x : SourceSpace n,
          detPostselectedPMF M n m hn c (hnm c)
            (fun k v ↦ f₀ k (fun i ↦ x (v i))) a ∂(sourceMeasure n) := by
    change (∫⁻ ω, detPostselectedPMF M n m hn c (hnm c) (fun k v ↦ A k v ω) a
        ∂(Measure.map ULift.up (sourceMeasure n))) = _
    rw [lintegral_map hmeas_det hup]
  rw [hpull]
  let κ := Fin m × Fin (M.numSources c)
  have hcard : Fintype.card κ ≤ n := by
    simpa [κ, Fintype.card_prod, Nat.mul_comm] using hnm c
  have hne : Nonempty (κ ↪ Fin n) :=
    Fintype.card_pos_iff.mp (by
      rw [Fintype.card_embedding_eq, Fintype.card_fin]
      exact Nat.descFactorial_pos.mpr hcard)
  let S : (κ ↪ Fin n) → Set (SourceSpace n) := fun e ↦
    {x : SourceSpace n | (fun g ↦ multiNetworkEval M c f₀ (fun s ↦ x (e (g, s)))) = a}
  have hmeas_S : ∀ e : κ ↪ Fin n, MeasurableSet (S e) := fun e ↦ by
    have heq : S e = ⋂ g : Fin m,
        (fun (x : SourceSpace n) s ↦ x (e (g, s))) ⁻¹'
          {y : SourceSpace (M.numSources c) | multiNetworkEval M c f₀ y = a g} := by
      ext x
      simp [S, funext_iff]
    rw [heq]
    refine MeasurableSet.iInter fun g ↦ ?_
    have hproj : Measurable (fun (x : SourceSpace n) s ↦ x (e (g, s))) :=
      measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (e (g, s))
    exact hproj (measurableSet_multiNetworkEval_eq M c f₀ hf₀ (a g))
  have hexpand : ∀ x : SourceSpace n,
      detPostselectedPMF M n m hn c (hnm c) (fun k v ↦ f₀ k (fun i ↦ x (v i))) a =
        ∑ e : κ ↪ Fin n,
          (S e).indicator (fun _ ↦ (Fintype.card (κ ↪ Fin n) : ℝ≥0∞)⁻¹) x := by
    intro x
    rw [detPostselectedPMF_def, uniformDistinctPMF_eq_map_embedding κ n hcard hn, PMF.map_comp,
      PMF.map_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [PMF.uniformFintype_apply]
    have heval :
        postselectedEval M n m c (fun k v ↦ f₀ k (fun i ↦ x (v i))) e =
          fun g ↦ multiNetworkEval M c f₀ (fun s ↦ x (e (g, s))) := by
      funext g p
      rw [postselectedEval_apply, multiNetworkEval_apply]
    dsimp only [Function.comp_apply]
    by_cases hx : x ∈ S e
    · have hax : a = postselectedEval M n m c (fun k v ↦ f₀ k (fun i ↦ x (v i))) e := by
        simpa [S, heval] using hx.symm
      rw [Set.indicator_of_mem hx]
      simp [hax]
    · have hax : a ≠ postselectedEval M n m c (fun k v ↦ f₀ k (fun i ↦ x (v i))) e := by
        intro h
        apply hx
        simpa [S, heval] using h.symm
      rw [Set.indicator_of_notMem hx]
      simp [hax]
  simp_rw [hexpand]
  rw [lintegral_finset_sum_fin (sourceMeasure n) Finset.univ
    (fun e _ ↦ Measurable.indicator measurable_const (hmeas_S e))]
  have hterm : ∀ e : κ ↪ Fin n,
      (∫⁻ x, (S e).indicator (fun _ ↦ (Fintype.card (κ ↪ Fin n) : ℝ≥0∞)⁻¹) x
          ∂(sourceMeasure n)) =
        (Fintype.card (κ ↪ Fin n) : ℝ≥0∞)⁻¹ * powPMF m (p c) a := by
    intro e
    rw [lintegral_indicator (hmeas_S e), lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    congr 1
    let ψ : SourceSpace n → (κ → unitInterval) := fun x gp ↦ x (e gp)
    let C := MeasurableEquiv.curry (Fin m) (Fin (M.numSources c)) unitInterval
    have hmp : MeasurePreserving (C ∘ ψ) (sourceMeasure n)
        (Measure.pi (fun _ : Fin m ↦ sourceMeasure (M.numSources c))) :=
      (measurePreserving_curry_sourceSpace m (M.numSources c)).comp
        (measurePreserving_sourceSpace_embedding e)
    let B : Fin m → Set (SourceSpace (M.numSources c)) := fun g ↦
      {y : SourceSpace (M.numSources c) | multiNetworkEval M c f₀ y = a g}
    have hB : MeasurableSet (Set.univ.pi B) :=
      MeasurableSet.univ_pi fun g ↦ measurableSet_multiNetworkEval_eq M c f₀ hf₀ (a g)
    have hS_pre : S e = (C ∘ ψ) ⁻¹' Set.univ.pi B := by
      ext x
      simp [S, B, C, ψ, MeasurableEquiv.coe_curry, Function.curry_apply, funext_iff]
    rw [hS_pre, hmp.measure_preimage hB.nullMeasurableSet, Measure.pi_pi, powPMF_apply]
    refine Finset.prod_congr rfl fun g _ ↦ ?_
    rw [← multiNetworkPMF_apply M c f₀ hf₀ (a g), hp_eq c]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  have hc_ne : (Fintype.card (κ ↪ Fin n) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hc_top : (Fintype.card (κ ↪ Fin n) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.mul_inv_cancel hc_ne hc_top, one_mul]

end Certification

section Hierarchy

/-- **Hierarchy monotonicity in `m`**: at fixed `n`,
`postselectedInflationSet M Out n m ⊆ postselectedInflationSet M Out n m'` whenever `m' ≤ m`. -/
theorem postselectedInflationSet_mono_m
    (M : MultiNetworkScenario) (Out : Fin M.numStrategies → Type u)
    [∀ k, Finite (Out k)] {n m m' : ℕ} (hm : m' ≤ m) :
    postselectedInflationSet M Out n m ⊆ postselectedInflationSet M Out n m' := by
  intro p hp
  rw [mem_postselectedInflationSet_iff_LP] at hp ⊢
  rcases hp with ⟨hn, hnm, Λ, heq⟩
  have hnm' : ∀ c, M.numSources c * m' ≤ n :=
    fun c ↦ (Nat.mul_le_mul_left (M.numSources c) hm).trans (hnm c)
  refine ⟨hn, hnm', Λ, fun c ↦ ?_⟩
  let proj : (Fin m → ConfigOutcome M Out c) → (Fin m' → ConfigOutcome M Out c) :=
    fun a g ↦ a (Fin.castLE hm g)
  have hmap := congrArg (fun μ ↦ μ.map proj) (heq c)
  rw [PMF.map_bind, powPMF_map_castLE hm (p c)] at hmap
  rw [← hmap]
  refine congrArg (Λ.bind ·) (funext fun f ↦ ?_)
  let e' : Fin m' × Fin (M.numSources c) ↪ Fin m × Fin (M.numSources c) :=
    ⟨fun gp ↦ (Fin.castLE hm gp.1, gp.2), fun gp₁ gp₂ h ↦ by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (Fin.castLE_injective hm h1) h2⟩
  have hcomp : proj ∘ postselectedEval M n m c f =
      postselectedEval M n m' c f ∘ (fun u gp ↦ u (e' gp)) := by
    funext u g p
    simp only [Function.comp_apply, proj, postselectedEval_apply]
    rfl
  symm
  rw [detPostselectedPMF_def, PMF.map_comp, hcomp, ← PMF.map_comp,
    uniformDistinctPMF_map_embedding _ hn e', ← detPostselectedPMF_def]

/-- **Hierarchy monotonicity in `n`**: at fixed `m`,
`postselectedInflationSet M Out n m ⊆ postselectedInflationSet M Out n' m` whenever `0 < n'`,
`∀ c, M.numSources c * m ≤ n'`, and `n' ≤ n`. -/
theorem postselectedInflationSet_mono_n
    (M : MultiNetworkScenario) (Out : Fin M.numStrategies → Type u)
    [∀ k, Finite (Out k)] {n n' m : ℕ} (hn' : 0 < n')
    (hnm' : ∀ c, M.numSources c * m ≤ n') (hn : n' ≤ n) :
    postselectedInflationSet M Out n m ⊆ postselectedInflationSet M Out n' m := by
  classical
  intro p hp
  rw [mem_postselectedInflationSet_iff_LP] at hp ⊢
  rcases hp with ⟨hn0, hnm, Λ, heq⟩
  let restrictStrat :
      DetInflationStrategy M Out n → Equiv.Perm (Fin n) → DetInflationStrategy M Out n' :=
    fun f π k v ↦ f k (fun i ↦ π (Fin.castLE hn (v i)))
  let Λ' : PMF (DetInflationStrategy M Out n') :=
    Λ.bind fun f ↦ (PMF.uniformFintype (Equiv.Perm (Fin n))).map (restrictStrat f)
  refine ⟨hn', hnm', Λ', fun c ↦ ?_⟩
  rw [← heq c]
  dsimp only [Λ']
  rw [PMF.bind_bind]
  refine congrArg (Λ.bind ·) (funext fun f ↦ ?_)
  rw [PMF.bind_map]
  change (PMF.uniformFintype (Equiv.Perm (Fin n))).bind
      (fun π ↦ detPostselectedPMF M n' m hn' c (hnm' c) (restrictStrat f π)) =
    detPostselectedPMF M n m hn0 c (hnm c) f
  let κ := Fin m × Fin (M.numSources c)
  have hcard : Fintype.card κ ≤ n := by
    simpa [κ, Fintype.card_prod, Nat.mul_comm] using hnm c
  have hcard' : Fintype.card κ ≤ n' := by
    simpa [κ, Fintype.card_prod, Nat.mul_comm] using hnm' c
  have hne' : Nonempty (κ ↪ Fin n') :=
    Fintype.card_pos_iff.mp (by
      rw [Fintype.card_embedding_eq, Fintype.card_fin]
      exact Nat.descFactorial_pos.mpr hcard')
  have hne : Nonempty (κ ↪ Fin n) :=
    Fintype.card_pos_iff.mp (by
      rw [Fintype.card_embedding_eq, Fintype.card_fin]
      exact Nat.descFactorial_pos.mpr hcard)
  have hstep : (fun π : Equiv.Perm (Fin n) ↦
      detPostselectedPMF M n' m hn' c (hnm' c) (restrictStrat f π)) =
      fun π ↦ (PMF.uniformFintype (κ ↪ Fin n')).bind (fun e' ↦
        PMF.pure (postselectedEval M n m c f
          ((e'.trans (Fin.castLEEmb hn)).trans π.toEmbedding))) := by
    funext π
    rw [detPostselectedPMF_def, uniformDistinctPMF_eq_map_embedding κ n' hcard' hn', PMF.map_comp,
      ← PMF.bind_pure_comp]
    congr 1
    funext e'
    simp only [Function.comp_apply]
    congr 1
    funext g p
    simp only [postselectedEval_apply, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Fin.castLEEmb_apply, restrictStrat]
  rw [hstep, PMF.bind_comm]
  have hinner : ∀ e' : κ ↪ Fin n',
      ((PMF.uniformFintype (Equiv.Perm (Fin n))).bind fun π ↦
        PMF.pure (postselectedEval M n m c f
          ((e'.trans (Fin.castLEEmb hn)).trans π.toEmbedding))) =
        detPostselectedPMF M n m hn0 c (hnm c) f := by
    intro e'
    let e₀ : κ ↪ Fin n := e'.trans (Fin.castLEEmb hn)
    have hbind :
        ((PMF.uniformFintype (Equiv.Perm (Fin n))).bind fun π ↦
          PMF.pure (postselectedEval M n m c f (e₀.trans π.toEmbedding))) =
          ((PMF.uniformFintype (Equiv.Perm (Fin n))).map
            (fun π ↦ e₀.trans π.toEmbedding)).map
              (fun e : κ ↪ Fin n ↦ postselectedEval M n m c f e) := by
      rw [PMF.map_comp, ← PMF.bind_pure_comp]
      rfl
    change ((PMF.uniformFintype (Equiv.Perm (Fin n))).bind fun π ↦
        PMF.pure (postselectedEval M n m c f (e₀.trans π.toEmbedding))) =
      detPostselectedPMF M n m hn0 c (hnm c) f
    rw [hbind, uniformFintype_perm_map_embedding e₀, detPostselectedPMF_def,
      uniformDistinctPMF_eq_map_embedding κ n hcard hn0, PMF.map_comp]
    rfl
  simp_rw [hinner, PMF.bind_const]

/-- **Hierarchy theorem**: `postselectedInflationSet` is
monotone decreasing in both parameters `n` and `m`: if `0 < n'`,
`∀ c, M.numSources c * m' ≤ n'`, `n' ≤ n`, and `m' ≤ m`, then
`postselectedInflationSet M Out n m ⊆ postselectedInflationSet M Out n' m'`. -/
theorem postselectedInflationSet_mono
    (M : MultiNetworkScenario) (Out : Fin M.numStrategies → Type u)
    [∀ k, Finite (Out k)] {n m n' m' : ℕ} (hn' : 0 < n')
    (hnm' : ∀ c, M.numSources c * m' ≤ n') (hn : n' ≤ n) (hm : m' ≤ m) :
    postselectedInflationSet M Out n m ⊆ postselectedInflationSet M Out n' m' :=
  Set.Subset.trans
    (postselectedInflationSet_mono_m M Out hm)
    (postselectedInflationSet_mono_n M Out hn' hnm' hn)

end Hierarchy

end Papers.arxiv_2202_04103
