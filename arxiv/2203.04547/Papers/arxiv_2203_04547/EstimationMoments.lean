module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiamin Li, Qijun Pan, Zhenggang Wu,
   Pengcheng Zhu, Dongming Wang, Xiaohu You, "Spectral Efficiency of Unicast and Multigroup
   Multicast Transmission in Cell-free Distributed Massive MIMO Systems", arXiv:2203.04547 (v1),
   https://arxiv.org/abs/2203.04547. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04547.ChannelEstimation
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Block Factorization and Proper Complex Gaussian Tools

Block factorization of the canonical uplink probability space across orthogonal pilot blocks
together with general proper complex Gaussian independence, block-concatenation, and second-moment
lemmas used to analyze LMMSE channel estimators (`JUAM.tex` Eqs. (4)--(6)).

## Main declarations

* `Papers.arxiv_2203_04547.BlockType`, `Papers.arxiv_2203_04547.blockMeasure`,
  `Papers.arxiv_2203_04547.blockProjection`, `Papers.arxiv_2203_04547.hasLaw_blockProjection`,
  `Papers.arxiv_2203_04547.iIndepFun_blockProjection`: block factorization across `Fin U ⊕ Fin M`.
* `Papers.arxiv_2203_04547.indepFun_pi_coord_of_indepFun_prod`: lifting single-block
  independence to independence from the remaining product coordinates.
* `Papers.arxiv_2203_04547.indepFun_mulVec_of_hasLaw_properComplexGaussianMeasure`: independence
  of arbitrary complex linear images `A *ᵥ Z` and `B *ᵥ Z` with `A * C * Bᴴ = 0` for any PSD `C`.
* `Papers.arxiv_2203_04547.hasLaw_sumElim_properComplexGaussianMeasure`,
  `Papers.arxiv_2203_04547.hasLaw_uncurry_pi_properComplexGaussianMeasure`: concatenation of
  independent proper complex Gaussian blocks into a single Gaussian vector.
* `Papers.arxiv_2203_04547.integral_sqNorm₂_of_hasLaw_antennaCov`: exact expected squared
  Euclidean norm for block-diagonal covariances `antennaCov N L d`.

## Source correspondence

* `JUAM.tex` Section II.C (Eqs. (4)--(6)), Section III.A (Eq. (10)), and Appendix A.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2203_04547

/-! ### 1. Block Factorization Across the `U + M` Orthogonal Pilot Blocks -/

/-- Per-block random variables associated with each pilot index `Fin U ⊕ Fin M`:
unicast blocks carry `(h_u, n_u)`, and multicast group blocks carry `((h_{m,k})_k, n_m)`. -/
abbrev BlockType (N L U M : ℕ) (K : Fin M → ℕ) : (Fin U ⊕ Fin M) → Type
  | Sum.inl _ => (Fin (N * L) → ℂ) × (Fin (N * L) → ℂ)
  | Sum.inr m => (Fin (K m) → Fin (N * L) → ℂ) × (Fin (N * L) → ℂ)

lemma blockType_inl_eq (N L U M : ℕ) (K : Fin M → ℕ) (u : Fin U) :
    BlockType N L U M K (Sum.inl u) = ((Fin (N * L) → ℂ) × (Fin (N * L) → ℂ)) := rfl

lemma blockType_inr_eq (N L U M : ℕ) (K : Fin M → ℕ) (m : Fin M) :
    BlockType N L U M K (Sum.inr m) = ((Fin (K m) → Fin (N * L) → ℂ) × (Fin (N * L) → ℂ)) := rfl

@[reducible] noncomputable instance measurableSpace_blockType (N L U M : ℕ) (K : Fin M → ℕ)
    (x : Fin U ⊕ Fin M) : MeasurableSpace (BlockType N L U M K x) :=
  match x with
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

/-- Canonical per-block product probability measure on `BlockType N L U M K x`. -/
@[expose] noncomputable def blockMeasure (N L U M : ℕ) (K : Fin M → ℕ) (sigmaUlSq : ℝ) :
    (x : Fin U ⊕ Fin M) → Measure (BlockType N L U M K x)
  | Sum.inl _ =>
      (properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1).prod
        (properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) ((sigmaUlSq : ℂ) • 1))
  | Sum.inr m =>
      (Measure.pi fun _ : Fin (K m) ↦
          properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1).prod
        (properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) ((sigmaUlSq : ℂ) • 1))

instance isProbabilityMeasure_blockMeasure (N L U M : ℕ) (K : Fin M → ℕ) (sigmaUlSq : ℝ)
    (x : Fin U ⊕ Fin M) : IsProbabilityMeasure (blockMeasure N L U M K sigmaUlSq x) := by
  cases x <;> dsimp [blockMeasure, measurableSpace_blockType] <;> infer_instance

/-- Projection of `UplinkSampleSpace` onto the `U + M` independent pilot blocks. -/
@[expose] def blockProjection {N L U M tau : ℕ} {K : Fin M → ℕ}
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (ω : UplinkSampleSpace N L U M K tau) :
    (x : Fin U ⊕ Fin M) → BlockType N L U M K x
  | Sum.inl u => (fastFadingUnicast u ω, projectedNoiseUnicast Phi u ω)
  | Sum.inr m => (fun k ↦ fastFadingMulticast m k ω, projectedNoiseMulticast Phi m ω)

@[simp]
lemma blockProjection_inl {N L U M tau : ℕ} {K : Fin M → ℕ}
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (ω : UplinkSampleSpace N L U M K tau)
    (u : Fin U) :
    blockProjection Phi ω (Sum.inl u) =
      (fastFadingUnicast u ω, projectedNoiseUnicast Phi u ω) := rfl

@[simp]
lemma blockProjection_inr {N L U M tau : ℕ} {K : Fin M → ℕ}
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (ω : UplinkSampleSpace N L U M K tau)
    (m : Fin M) :
    blockProjection Phi ω (Sum.inr m) =
      (fun k ↦ fastFadingMulticast m k ω, projectedNoiseMulticast Phi m ω) := rfl

@[fun_prop]
theorem measurable_blockProjection {N L U M tau : ℕ} {K : Fin M → ℕ}
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) :
    Measurable (blockProjection (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
      Phi) := by
  refine Measurable.of_eval fun x ↦ ?_
  cases x with
  | inl u =>
    exact (measurable_fastFadingUnicast u).prodMk (measurable_projectedNoiseUnicast Phi u)
  | inr m =>
    exact (Measurable.of_eval fun k ↦ measurable_fastFadingMulticast m k).prodMk
      (measurable_projectedNoiseMulticast Phi m)

private lemma projectedNoiseUnicast_eq_col {N L U M tau : ℕ} {K : Fin M → ℕ}
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) :
    projectedNoiseUnicast Phi u ω = fun i ↦ (uplinkNoiseMatrix ω * Phi) i (Fin.castAdd M u) := by
  ext i
  have hpi : ∀ t, pilotUnicast Phi u t = Phi t (Fin.castAdd M u) := fun _ ↦ rfl
  simp only [projectedNoiseUnicast_def, Matrix.mulVec, Matrix.mul_apply, dotProduct, hpi]

private lemma projectedNoiseMulticast_eq_col {N L U M tau : ℕ} {K : Fin M → ℕ}
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M)
    (ω : UplinkSampleSpace N L U M K tau) :
    projectedNoiseMulticast Phi m ω = fun i ↦ (uplinkNoiseMatrix ω * Phi) i (Fin.natAdd U m) := by
  ext i
  have hpi : ∀ t, pilotMulticast Phi m t = Phi t (Fin.natAdd U m) := fun _ ↦ rfl
  simp only [projectedNoiseMulticast_def, Matrix.mulVec, Matrix.mul_apply, dotProduct, hpi]

private lemma eq_of_isProbabilityMeasure_subsingleton {α : Type*} [MeasurableSpace α]
    [Subsingleton α] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ = ν := by
  ext s _
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
  · simp
  · have hsu : s = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim y x ▸ hx
    rw [hsu, measure_univ, measure_univ]

private lemma map_curry_sigma_pi {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (M : ℕ) (K : Fin M → ℕ) :
    (Measure.pi fun _ : (m : Fin M) × Fin (K m) ↦ ν).map
        (fun (f : ((m : Fin M) × Fin (K m)) → α) (m : Fin M) (k : Fin (K m)) ↦ f ⟨m, k⟩) =
      Measure.pi fun m : Fin M ↦ Measure.pi fun _ : Fin (K m) ↦ ν := by
  induction M with
  | zero =>
    exact eq_of_isProbabilityMeasure_subsingleton _ _
  | succ q ih =>
    let e : ((m : Fin q) × Fin (K m.castSucc)) ⊕ Fin (K (Fin.last q)) ≃
        (m : Fin (q + 1)) × Fin (K m) :=
      { toFun := Sum.elim (fun p ↦ ⟨p.1.castSucc, p.2⟩) (fun k ↦ ⟨Fin.last q, k⟩)
        invFun := fun p ↦ Fin.lastCases (motive := fun m ↦ Fin (K m) →
            ((m' : Fin q) × Fin (K m'.castSucc)) ⊕ Fin (K (Fin.last q)))
          (fun k ↦ Sum.inr k) (fun j k ↦ Sum.inl ⟨j, k⟩) p.1 p.2
        left_inv := by
          rintro (⟨j, k⟩ | k)
          · simp
          · simp
        right_inv := by
          rintro ⟨m, k⟩
          rcases Fin.eq_castSucc_or_eq_last m with ⟨j, rfl⟩ | rfl
          · simp
          · simp }
    let eMeas : MeasurableEquiv
        (((m : Fin (q + 1)) × Fin (K m)) → α)
        ((((m : Fin q) × Fin (K m.castSucc)) → α) × (Fin (K (Fin.last q)) → α)) :=
      (MeasurableEquiv.piCongrLeft (fun _ ↦ α) e).symm.trans
        (MeasurableEquiv.sumPiEquivProdPi fun _ ↦ α)
    have hmp : MeasurePreserving eMeas
        (Measure.pi fun _ : (m : Fin (q + 1)) × Fin (K m) ↦ ν)
        ((Measure.pi fun _ : (m : Fin q) × Fin (K m.castSucc) ↦ ν).prod
          (Measure.pi fun _ : Fin (K (Fin.last q)) ↦ ν)) := by
      have h1 := (measurePreserving_piCongrLeft (fun _ : (m : Fin (q + 1)) × Fin (K m) ↦ ν)
        e).symm
      have h2 := measurePreserving_sumPiEquivProdPi
        (fun _ : ((m : Fin q) × Fin (K m.castSucc)) ⊕ Fin (K (Fin.last q)) ↦ ν)
      exact h2.comp h1
    let curryQ : (((m : Fin q) × Fin (K m.castSucc)) → α) →
        (m : Fin q) → Fin (K m.castSucc) → α :=
      fun f m k ↦ f ⟨m, k⟩
    have hcurryQ_meas : Measurable curryQ :=
      Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply _
    let toPi : ((m : Fin q) → Fin (K m.castSucc) → α) × (Fin (K (Fin.last q)) → α) →
        (m : Fin (q + 1)) → Fin (K m) → α :=
      fun p m ↦ Fin.lastCases (motive := fun i ↦ Fin (K i) → α) p.2 p.1 m
    have htoPi_meas : Measurable toPi := by
      refine Measurable.of_eval fun m ↦ ?_
      rcases Fin.eq_castSucc_or_eq_last m with ⟨j, rfl⟩ | rfl
      · simpa [toPi, Function.comp_def] using (measurable_pi_apply j).comp measurable_fst
      · simpa [toPi] using measurable_snd
    have hcomp :
        (fun (f : ((m : Fin (q + 1)) × Fin (K m)) → α) (m : Fin (q + 1)) (k : Fin (K m)) ↦
            f ⟨m, k⟩) =
          toPi ∘ Prod.map curryQ id ∘ eMeas := by
      funext f m k
      rcases Fin.eq_castSucc_or_eq_last m with ⟨j, rfl⟩ | rfl <;>
        simp [toPi, curryQ, eMeas, MeasurableEquiv.sumPiEquivProdPi,
          MeasurableEquiv.piCongrLeft, e]
    rw [hcomp]
    change Measure.map ((toPi ∘ Prod.map curryQ id) ∘ eMeas) _ = _
    rw [← Measure.map_map (htoPi_meas.comp (hcurryQ_meas.prodMap measurable_id)) eMeas.measurable,
      hmp.map_eq, ← Measure.map_map htoPi_meas (hcurryQ_meas.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hcurryQ_meas measurable_id, Measure.map_id,
      ih (fun m ↦ K m.castSucc)]
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hpre : toPi ⁻¹' Set.univ.pi s =
        (Set.univ.pi fun j : Fin q ↦ s j.castSucc) ×ˢ s (Fin.last q) := by
      ext ⟨f, z⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
        toPi]
      constructor
      · intro h
        exact ⟨fun j ↦ by simpa using h j.castSucc, by simpa using h (Fin.last q)⟩
      · intro ⟨hf, hz⟩ m
        rcases Fin.eq_castSucc_or_eq_last m with ⟨j, rfl⟩ | rfl
        · simpa using hf j
        · simpa using hz
    rw [Measure.map_apply htoPi_meas (.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi,
      Fin.prod_univ_castSucc, mul_comm]

private lemma map_prod_pi_pair_eq_pi_prod {γ : Type*} [Fintype γ]
    {X Y : γ → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (X i)) (ν : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map
        (fun p : ((i : γ) → X i) × ((i : γ) → Y i) ↦ fun i : γ ↦ (p.1 i, p.2 i)) =
      Measure.pi fun i : γ ↦ (μ i).prod (ν i) := by
  have hmeas : Measurable
      (fun p : ((i : γ) → X i) × ((i : γ) → Y i) ↦ fun i : γ ↦ (p.1 i, p.2 i)) :=
    Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  let e : (∀ i, X i × Y i) ≃ᵐ ((i : γ) → X i) × ((i : γ) → Y i) :=
    { toFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
      invFun := fun p i ↦ (p.1 i, p.2 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun :=
        (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
          (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))
      measurable_invFun := hmeas }
  have he : MeasurePreserving e (Measure.pi fun i ↦ (μ i).prod (ν i))
      ((Measure.pi μ).prod (Measure.pi ν)) := by
    refine ⟨e.measurable, ?_⟩
    refine (Measure.FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi)
      ((Measure.FiniteSpanningSetsIn.pi fun i ↦ (μ i).toFiniteSpanningSetsIn).prod
        (Measure.FiniteSpanningSetsIn.pi fun i ↦ (ν i).toFiniteSpanningSetsIn)) ?_).symm
    · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
      · exact (Measure.FiniteSpanningSetsIn.pi fun i ↦
          (μ i).toFiniteSpanningSetsIn).isCountablySpanning
      · exact (Measure.FiniteSpanningSetsIn.pi fun i ↦
          (ν i).toFiniteSpanningSetsIn).isCountablySpanning
    · rintro _ ⟨s₁, ⟨s₁, _, rfl⟩, ⟨_, ⟨s₂, _, rfl⟩, rfl⟩⟩
      rw [e.map_apply]
      have hpre : e ⁻¹' (Set.univ.pi s₁ ×ˢ Set.univ.pi s₂) =
          Set.univ.pi fun i ↦ s₁ i ×ˢ s₂ i := by
        ext f; simp [e, Set.mem_pi, forall_and]
      rw [hpre, Measure.pi_pi, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
        ← Finset.prod_mul_distrib]
      congr 1; funext i
      exact (Measure.prod_prod _ _).symm
  have hs_m : MeasurableSet (Set.univ.pi s) := .univ_pi hs
  rw [Measure.map_apply hmeas hs_m, ← he.map_eq, MeasurableEquiv.map_apply]
  rw [show e ⁻¹' ((fun p i ↦ (p.1 i, p.2 i)) ⁻¹' Set.univ.pi s) = Set.univ.pi s from rfl,
    Measure.pi_pi]

theorem hasLaw_blockProjection {N L U M tau : ℕ} {K : Fin M → ℕ}
    {sigmaUlSq : ℝ} (hσ : 0 ≤ sigmaUlSq)
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1) :
    HasLaw (blockProjection (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau) Phi)
      (Measure.pi (blockMeasure N L U M K sigmaUlSq))
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
  refine ⟨(measurable_blockProjection Phi).aemeasurable, ?_⟩
  let μ₁ : Measure (Fin U → Fin (N * L) → ℂ) :=
    Measure.pi fun _ : Fin U ↦ properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1
  let μ₂ : Measure (((m : Fin M) × Fin (K m)) → Fin (N * L) → ℂ) :=
    Measure.pi fun _ : (m : Fin M) × Fin (K m) ↦
      properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1
  let μ₃ : Measure (Matrix (Fin (N * L)) (Fin tau) ℂ) :=
    complexGaussianMatrix (N * L) tau 0 ((sigmaUlSq : ℂ) • 1)
  let νN : Measure (Fin (N * L) → ℂ) :=
    properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) ((sigmaUlSq : ℂ) • 1)
  let colsPhi : Matrix (Fin (N * L)) (Fin tau) ℂ → Fin (U + M) → Fin (N * L) → ℂ :=
    fun X j i ↦ (X * Phi) i j
  have hcolsPhi_meas : Measurable colsPhi := by
    refine Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ ?_
    simp only [colsPhi, Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun t _ ↦ Matrix.measurable_apply.mul_const _
  have hcols_law : μ₃.map colsPhi = Measure.pi fun _ : Fin (U + M) ↦ νN := by
    have hlaw := (hasLaw_projectedNoise_cols (N := N) (L := L) (U := U) (M := M) (tau := tau)
      (K := K) hσ hPhi).map_eq
    have hsnd : (uplinkMeasure N L U M tau K sigmaUlSq).map
        (Prod.snd ∘ Prod.snd : UplinkSampleSpace N L U M K tau →
          Matrix (Fin (N * L)) (Fin tau) ℂ) = μ₃ :=
      (hasLaw_uplinkNoiseMatrix (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        sigmaUlSq).map_eq
    rw [← hsnd, Measure.map_map hcolsPhi_meas (measurable_snd.comp measurable_snd)]
    exact hlaw
  let splitNoise : (Fin (U + M) → Fin (N * L) → ℂ) →
      (Fin U → Fin (N * L) → ℂ) × (Fin M → Fin (N * L) → ℂ) :=
    fun f ↦ (fun u ↦ f (Fin.castAdd M u), fun m ↦ f (Fin.natAdd U m))
  have hsplitNoise_law : (Measure.pi fun _ : Fin (U + M) ↦ νN).map splitNoise =
      (Measure.pi fun _ : Fin U ↦ νN).prod (Measure.pi fun _ : Fin M ↦ νN) := by
    let eLeft := (MeasurableEquiv.piCongrLeft (fun _ : Fin (U + M) ↦ Fin (N * L) → ℂ)
      (finSumFinEquiv : Fin U ⊕ Fin M ≃ Fin (U + M))).symm
    let eSum := MeasurableEquiv.sumPiEquivProdPi
      (fun _ : Fin U ⊕ Fin M ↦ Fin (N * L) → ℂ)
    have h1 := (measurePreserving_piCongrLeft
      (fun _ : Fin (U + M) ↦ νN)
      (finSumFinEquiv : Fin U ⊕ Fin M ≃ Fin (U + M))).symm
    have h2 := measurePreserving_sumPiEquivProdPi (fun _ : Fin U ⊕ Fin M ↦ νN)
    have hcomp : splitNoise = eSum ∘ eLeft := by
      funext f
      ext u i <;> rfl
    rw [hcomp]
    change Measure.map (eSum ∘ eLeft) _ = _
    rw [← Measure.map_map eSum.measurable eLeft.measurable, h1.map_eq]
    exact h2.map_eq
  let curryM : (((m : Fin M) × Fin (K m)) → Fin (N * L) → ℂ) →
      (m : Fin M) → Fin (K m) → Fin (N * L) → ℂ :=
    fun f m k ↦ f ⟨m, k⟩
  have hcurryM_meas : Measurable curryM :=
    Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hcurryM_law : μ₂.map curryM =
      Measure.pi fun m : Fin M ↦ Measure.pi fun _ : Fin (K m) ↦
        properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1 :=
    map_curry_sigma_pi (properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1) M K
  let stage1 : UplinkSampleSpace N L U M K tau →
      ((Fin U → Fin (N * L) → ℂ) × (Fin U → Fin (N * L) → ℂ)) ×
        (((m : Fin M) → Fin (K m) → Fin (N * L) → ℂ) × (Fin M → Fin (N * L) → ℂ)) :=
    fun ω ↦
      let nm := splitNoise (colsPhi ω.2.2)
      ((ω.1, nm.1), (curryM ω.2.1, nm.2))
  have hsn : Measurable splitNoise :=
    (Measurable.of_eval fun u ↦ measurable_pi_apply (Fin.castAdd M u)).prodMk
      (Measurable.of_eval fun m ↦ measurable_pi_apply (Fin.natAdd U m))
  have hstage1_meas : Measurable stage1 :=
    (measurable_fst.prodMk
      (measurable_fst.comp (hsn.comp (hcolsPhi_meas.comp
        (measurable_snd.comp measurable_snd))))).prodMk
      ((hcurryM_meas.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp (hsn.comp (hcolsPhi_meas.comp
          (measurable_snd.comp measurable_snd)))))
  have hstage1_law : (uplinkMeasure N L U M tau K sigmaUlSq).map stage1 =
      (μ₁.prod (Measure.pi fun _ : Fin U ↦ νN)).prod
        ((Measure.pi fun m : Fin M ↦ Measure.pi fun _ : Fin (K m) ↦
            properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1).prod
          (Measure.pi fun _ : Fin M ↦ νN)) := by
    let g1 : ((Fin U → Fin (N * L) → ℂ) ×
          (((m : Fin M) × Fin (K m)) → Fin (N * L) → ℂ) ×
          Matrix (Fin (N * L)) (Fin tau) ℂ) →
        (Fin U → Fin (N * L) → ℂ) ×
          (((m : Fin M) → Fin (K m) → Fin (N * L) → ℂ) ×
            ((Fin U → Fin (N * L) → ℂ) × (Fin M → Fin (N * L) → ℂ))) :=
      Prod.map id (Prod.map curryM (splitNoise ∘ colsPhi))
    let swapMid : (Fin U → Fin (N * L) → ℂ) ×
          (((m : Fin M) → Fin (K m) → Fin (N * L) → ℂ) ×
            ((Fin U → Fin (N * L) → ℂ) × (Fin M → Fin (N * L) → ℂ))) →
        ((Fin U → Fin (N * L) → ℂ) × (Fin U → Fin (N * L) → ℂ)) ×
          (((m : Fin M) → Fin (K m) → Fin (N * L) → ℂ) × (Fin M → Fin (N * L) → ℂ)) :=
      fun x ↦ ((x.1, x.2.2.1), (x.2.1, x.2.2.2))
    have hg1_meas : Measurable g1 :=
      measurable_id.prodMap (hcurryM_meas.prodMap (hsn.comp hcolsPhi_meas))
    have hswap_meas : Measurable swapMid :=
      (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have hst : stage1 = swapMid ∘ g1 := rfl
    rw [hst]
    change Measure.map (swapMid ∘ g1) (μ₁.prod (μ₂.prod μ₃)) = _
    rw [← Measure.map_map hswap_meas hg1_meas]
    have hg1_map : (μ₁.prod (μ₂.prod μ₃)).map g1 =
        μ₁.prod ((Measure.pi fun m : Fin M ↦ Measure.pi fun _ : Fin (K m) ↦
            properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1).prod
          ((Measure.pi fun _ : Fin U ↦ νN).prod (Measure.pi fun _ : Fin M ↦ νN))) := by
      rw [← Measure.map_prod_map _ _ measurable_id (hcurryM_meas.prodMap (hsn.comp hcolsPhi_meas)),
        Measure.map_id, ← Measure.map_prod_map _ _ hcurryM_meas (hsn.comp hcolsPhi_meas),
        hcurryM_law, ← Measure.map_map hsn hcolsPhi_meas, hcols_law, hsplitNoise_law]
    rw [hg1_map]
    let μA := μ₁
    let μB := Measure.pi fun m : Fin M ↦ Measure.pi fun _ : Fin (K m) ↦
      properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1
    let μC := Measure.pi fun _ : Fin U ↦ νN
    let μD := Measure.pi fun _ : Fin M ↦ νN
    have mp_bcd : MeasurePreserving Prod.swap
        (μB.prod (μC.prod μD)) ((μC.prod μD).prod μB) :=
      Measure.measurePreserving_swap
    have mp_assoc1 : MeasurePreserving MeasurableEquiv.prodAssoc
        ((μC.prod μD).prod μB) (μC.prod (μD.prod μB)) :=
      measurePreserving_prodAssoc μC μD μB
    have mp1 := (MeasurePreserving.id μA).prod (mp_assoc1.comp mp_bcd)
    have mp2 := (measurePreserving_prodAssoc μA μC (μD.prod μB)).symm
    have mp3 := (MeasurePreserving.id (μA.prod μC)).prod
      (Measure.measurePreserving_swap (μ := μD) (ν := μB))
    have mp_all := (mp3.comp mp2).comp mp1
    have hfn : swapMid =
        (Prod.map id Prod.swap ∘ (MeasurableEquiv.prodAssoc).symm ∘
          Prod.map id (MeasurableEquiv.prodAssoc ∘ Prod.swap)) := by
      ext ⟨a, ⟨b, ⟨c, d⟩⟩⟩ <;> rfl
    rw [hfn]
    exact mp_all.map_eq
  let pairU : (Fin U → Fin (N * L) → ℂ) × (Fin U → Fin (N * L) → ℂ) →
      (u : Fin U) → BlockType N L U M K (Sum.inl u) :=
    fun p u ↦ (p.1 u, p.2 u)
  let pairM : ((m : Fin M) → Fin (K m) → Fin (N * L) → ℂ) × (Fin M → Fin (N * L) → ℂ) →
      (m : Fin M) → BlockType N L U M K (Sum.inr m) :=
    fun p m ↦ (p.1 m, p.2 m)
  have hpairU_meas : Measurable pairU :=
    Measurable.of_eval fun u ↦
      ((measurable_pi_apply u).comp measurable_fst).prodMk
        ((measurable_pi_apply u).comp measurable_snd)
  have hpairM_meas : Measurable pairM :=
    Measurable.of_eval fun m ↦
      ((measurable_pi_apply m).comp measurable_fst).prodMk
        ((measurable_pi_apply m).comp measurable_snd)
  have hpairU_law :
      ((Measure.pi fun _ : Fin U ↦ properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1).prod
          (Measure.pi fun _ : Fin U ↦ νN)).map pairU =
        Measure.pi fun u : Fin U ↦ blockMeasure N L U M K sigmaUlSq (Sum.inl u) :=
    map_prod_pi_pair_eq_pi_prod
      (fun _ : Fin U ↦ properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1)
      (fun _ : Fin U ↦ νN)
  have hpairM_law :
      ((Measure.pi fun m : Fin M ↦ Measure.pi fun _ : Fin (K m) ↦
            properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1).prod
          (Measure.pi fun _ : Fin M ↦ νN)).map pairM =
        Measure.pi fun m : Fin M ↦ blockMeasure N L U M K sigmaUlSq (Sum.inr m) :=
    map_prod_pi_pair_eq_pi_prod
      (fun m : Fin M ↦ Measure.pi fun _ : Fin (K m) ↦
        properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1)
      (fun _ : Fin M ↦ νN)
  let eSumInv := (MeasurableEquiv.sumPiEquivProdPi (BlockType N L U M K)).symm
  have heSumInv := (measurePreserving_sumPiEquivProdPi
    (blockMeasure N L U M K sigmaUlSq)).symm
  have hcomp_all :
      blockProjection (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau) Phi =
        eSumInv ∘ Prod.map pairU pairM ∘ stage1 := by
    funext ω x
    cases x with
    | inl u =>
      simp [eSumInv, MeasurableEquiv.sumPiEquivProdPi, pairU, stage1, splitNoise, colsPhi,
        projectedNoiseUnicast_eq_col, blockProjection]
    | inr m =>
      simp [eSumInv, MeasurableEquiv.sumPiEquivProdPi, pairM, stage1, splitNoise, colsPhi,
        curryM, projectedNoiseMulticast_eq_col, blockProjection]
  rw [hcomp_all]
  change Measure.map (eSumInv ∘ (Prod.map pairU pairM ∘ stage1))
    (uplinkMeasure N L U M tau K sigmaUlSq) = _
  rw [← Measure.map_map heSumInv.measurable ((hpairU_meas.prodMap hpairM_meas).comp hstage1_meas),
    ← Measure.map_map (hpairU_meas.prodMap hpairM_meas) hstage1_meas, hstage1_law,
    ← Measure.map_prod_map _ _ hpairU_meas hpairM_meas, hpairU_law, hpairM_law]
  exact heSumInv.map_eq

theorem iIndepFun_blockProjection {N L U M tau : ℕ} {K : Fin M → ℕ}
    {sigmaUlSq : ℝ} (hσ : 0 ≤ sigmaUlSq)
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1) :
    iIndepFun (fun (x : Fin U ⊕ Fin M) (ω : UplinkSampleSpace N L U M K tau) ↦
        blockProjection Phi ω x)
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
  have hlaw := hasLaw_blockProjection (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
    hσ hPhi
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun x ↦
    ((measurable_pi_apply x).comp (measurable_blockProjection Phi)).aemeasurable)).mpr ?_
  change Measure.map (blockProjection Phi) (uplinkMeasure N L U M tau K sigmaUlSq) = _
  rw [hlaw.map_eq]
  congr 1; funext x
  have hev : HasLaw (Function.eval x : ((y : Fin U ⊕ Fin M) → BlockType N L U M K y) →
        BlockType N L U M K x)
      (blockMeasure N L U M K sigmaUlSq x)
      (Measure.pi (blockMeasure N L U M K sigmaUlSq)) :=
    ⟨(measurable_pi_apply x).aemeasurable,
      (measurePreserving_eval (blockMeasure N L U M K sigmaUlSq) x).map_eq⟩
  exact (hev.comp hlaw).map_eq.symm

/-- Lifting within-block independence (`IndepFun e obs₁ (μ i₀)`) on a single coordinate `i₀` of
a finite product measure `Measure.pi μ` to independence of `e (X i₀)` from both `obs₁ (X i₀)` and
all remaining coordinates `j ≠ i₀`. -/
theorem indepFun_pi_coord_of_indepFun_prod {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ∀ i, α i}
    (hX : HasLaw X (Measure.pi μ) P) (i₀ : ι)
    {E O : Type*} [MeasurableSpace E] [MeasurableSpace O]
    {e : α i₀ → E} {obs : α i₀ → O}
    (he : Measurable e) (hobs : Measurable obs)
    (hind : IndepFun e obs (μ i₀)) :
    IndepFun (fun ω ↦ e (X ω i₀))
      (fun ω ↦ (obs (X ω i₀), fun j : {j : ι // j ≠ i₀} ↦ X ω j.1)) P := by
  classical
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let splitFn : (∀ i, α i) → α i₀ × (∀ j : {j : ι // j ≠ i₀}, α j.1) :=
    fun f ↦ (f i₀, fun j ↦ f j.1)
  have hmeas_split : Measurable splitFn :=
    (measurable_pi_apply i₀).prodMk (Measurable.of_eval fun j ↦ measurable_pi_apply j.1)
  let P_prod := (μ i₀).prod (Measure.pi fun j : {j : ι // j ≠ i₀} ↦ μ j.1)
  have hmp_all : MeasurePreserving splitFn (Measure.pi μ) P_prod := by
    have hmp_split := measurePreserving_piEquivPiSubtypeProd μ (fun i ↦ i = i₀)
    have hpick0 := @measurePreserving_eval {i : ι // i = i₀} (fun i ↦ α i.1)
      (Subtype.fintype fun i ↦ i = i₀) _ (fun i ↦ μ i.1) _ ⟨i₀, rfl⟩
    have hmp0 := (hpick0.prod (MeasurePreserving.id _)).comp hmp_split
    have hfn : splitFn =
        (Prod.map (Function.eval (⟨i₀, rfl⟩ : {i : ι // i = i₀})) id) ∘
          (MeasurableEquiv.piEquivPiSubtypeProd α (fun i ↦ i = i₀)) := rfl
    refine ⟨hmeas_split, ?_⟩
    have heq := hmp0.map_eq
    rw [← hfn] at heq
    convert heq
  have hprod_ind : IndepFun (fun p : α i₀ × (∀ j : {j : ι // j ≠ i₀}, α j.1) ↦ e p.1)
      (fun p ↦ (obs p.1, p.2)) P_prod := by
    refine (indepFun_iff_map_prod_eq_prod_map_map
      (he.comp measurable_fst).aemeasurable
      ((hobs.comp measurable_fst).prodMk measurable_snd).aemeasurable).mpr ?_
    let μ_rest := Measure.pi fun j : {j : ι // j ≠ i₀} ↦ μ j.1
    have h1 : P_prod.map (fun p : α i₀ × _ ↦ (e p.1, (obs p.1, p.2))) =
        ((μ i₀).map (fun x ↦ (e x, obs x)) |>.prod μ_rest).map
          (fun q : (E × O) × (∀ j : {j : ι // j ≠ i₀}, α j.1) ↦ (q.1.1, (q.1.2, q.2))) := by
      have hm1 : Measurable (fun q : (E × O) × (∀ j : {j : ι // j ≠ i₀}, α j.1) ↦
          (q.1.1, (q.1.2, q.2))) :=
        (measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      have hm2 : Measurable (Prod.map (fun x ↦ (e x, obs x))
          (id : (∀ j : {j : ι // j ≠ i₀}, α j.1) → _)) :=
        (he.prodMk hobs).prodMap measurable_id
      calc P_prod.map (fun p : α i₀ × _ ↦ (e p.1, (obs p.1, p.2)))
          = P_prod.map ((fun q : (E × O) × (∀ j : {j : ι // j ≠ i₀}, α j.1) ↦
              (q.1.1, (q.1.2, q.2))) ∘ Prod.map (fun x ↦ (e x, obs x)) id) := rfl
        _ = (P_prod.map (Prod.map (fun x ↦ (e x, obs x)) id)).map _ := by
              rw [← Measure.map_map hm1 hm2]
        _ = (((μ i₀).map (fun x ↦ (e x, obs x))).prod μ_rest).map _ := by
              rw [← Measure.map_prod_map _ _ (he.prodMk hobs) measurable_id, Measure.map_id]
    have hind_map : (μ i₀).map (fun x ↦ (e x, obs x)) = ((μ i₀).map e).prod ((μ i₀).map obs) :=
      (indepFun_iff_map_prod_eq_prod_map_map he.aemeasurable hobs.aemeasurable).mp hind
    have hassoc : (((μ i₀).map e).prod ((μ i₀).map obs) |>.prod μ_rest).map
          (fun q : (E × O) × (∀ j : {j : ι // j ≠ i₀}, α j.1) ↦ (q.1.1, (q.1.2, q.2))) =
        ((μ i₀).map e).prod (((μ i₀).map obs).prod μ_rest) :=
      (measurePreserving_prodAssoc ((μ i₀).map e) ((μ i₀).map obs) μ_rest).map_eq
    have h2 : P_prod.map (fun p : α i₀ × _ ↦ e p.1) = (μ i₀).map e := by
      rw [show (fun p : α i₀ × (∀ j : {j : ι // j ≠ i₀}, α j.1) ↦ e p.1) = e ∘ Prod.fst from rfl,
        ← Measure.map_map he measurable_fst, Measure.map_fst_prod]
      simp
    have h3 : P_prod.map (fun p : α i₀ × _ ↦ (obs p.1, p.2)) = ((μ i₀).map obs).prod μ_rest := by
      rw [show (fun p : α i₀ × (∀ j : {j : ι // j ≠ i₀}, α j.1) ↦ (obs p.1, p.2)) =
          Prod.map obs id from rfl, ← Measure.map_prod_map _ _ hobs measurable_id, Measure.map_id]
    change Measure.map (fun p : α i₀ × _ ↦ (e p.1, (obs p.1, p.2))) P_prod =
      (Measure.map (fun p : α i₀ × _ ↦ e p.1) P_prod).prod
        (Measure.map (fun p : α i₀ × _ ↦ (obs p.1, p.2)) P_prod)
    rw [h1, hind_map, hassoc, h2, h3]
  have hmk := hX.aemeasurable.ae_eq_mk
  let Xm := hX.aemeasurable.mk X
  have hXm_meas : Measurable Xm := hX.aemeasurable.measurable_mk
  have hmap_split : P.map (splitFn ∘ Xm) = P_prod := by
    rw [← Measure.map_map hmeas_split hXm_meas, ← Measure.map_congr hmk, hX.map_eq, hmp_all.map_eq]
  have hleft_ae : AEMeasurable (fun ω ↦ e (X ω i₀)) P :=
    (he.comp measurable_fst).aemeasurable.comp_aemeasurable
      (hmeas_split.aemeasurable.comp_aemeasurable hX.aemeasurable)
  have hright_ae : AEMeasurable
      (fun ω ↦ (obs (X ω i₀), fun j : {j : ι // j ≠ i₀} ↦ X ω j.1)) P :=
    ((hobs.comp measurable_fst).prodMk measurable_snd).aemeasurable.comp_aemeasurable
      (hmeas_split.aemeasurable.comp_aemeasurable hX.aemeasurable)
  refine (indepFun_iff_map_prod_eq_prod_map_map hleft_ae hright_ae).mpr ?_
  let fPair : α i₀ × (∀ j : {j : ι // j ≠ i₀}, α j.1) →
      E × (O × (∀ j : {j : ι // j ≠ i₀}, α j.1)) :=
    fun p ↦ (e p.1, (obs p.1, p.2))
  let fL : α i₀ × (∀ j : {j : ι // j ≠ i₀}, α j.1) → E := fun p ↦ e p.1
  let fR : α i₀ × (∀ j : {j : ι // j ≠ i₀}, α j.1) →
      O × (∀ j : {j : ι // j ≠ i₀}, α j.1) :=
    fun p ↦ (obs p.1, p.2)
  have hfPair : Measurable fPair :=
    (he.comp measurable_fst).prodMk ((hobs.comp measurable_fst).prodMk measurable_snd)
  have hfL : Measurable fL := he.comp measurable_fst
  have hfR : Measurable fR := (hobs.comp measurable_fst).prodMk measurable_snd
  have h1 : P.map (fun ω ↦ (e (X ω i₀), (obs (X ω i₀), fun j : {j : ι // j ≠ i₀} ↦ X ω j.1))) =
      P_prod.map fPair := by
    change Measure.map ((fPair ∘ splitFn) ∘ X) P = P_prod.map fPair
    rw [Measure.map_congr (hmk.fun_comp (fPair ∘ splitFn))]
    change Measure.map (fPair ∘ (splitFn ∘ Xm)) P = P_prod.map fPair
    rw [← Measure.map_map hfPair (hmeas_split.comp hXm_meas)]
    change Measure.map fPair (P.map (splitFn ∘ Xm)) = P_prod.map fPair
    rw [hmap_split]
  have h2 : P.map (fun ω ↦ e (X ω i₀)) = P_prod.map fL := by
    change Measure.map ((fL ∘ splitFn) ∘ X) P = P_prod.map fL
    rw [Measure.map_congr (hmk.fun_comp (fL ∘ splitFn))]
    change Measure.map (fL ∘ (splitFn ∘ Xm)) P = P_prod.map fL
    rw [← Measure.map_map hfL (hmeas_split.comp hXm_meas)]
    change Measure.map fL (P.map (splitFn ∘ Xm)) = P_prod.map fL
    rw [hmap_split]
  have h3 : P.map (fun ω ↦ (obs (X ω i₀), fun j : {j : ι // j ≠ i₀} ↦ X ω j.1)) =
      P_prod.map fR := by
    change Measure.map ((fR ∘ splitFn) ∘ X) P = P_prod.map fR
    rw [Measure.map_congr (hmk.fun_comp (fR ∘ splitFn))]
    change Measure.map (fR ∘ (splitFn ∘ Xm)) P = P_prod.map fR
    rw [← Measure.map_map hfR (hmeas_split.comp hXm_meas)]
    change Measure.map fR (P.map (splitFn ∘ Xm)) = P_prod.map fR
    rw [hmap_split]
  rw [h1, h2, h3]
  exact (indepFun_iff_map_prod_eq_prod_map_map hfL.aemeasurable hfR.aemeasurable).mp hprod_ind

/-! ### 2. Proper Complex Gaussian Concatenation, Independence, and Second Moments -/

/-- Block-diagonal concatenation of two Hermitian positive semidefinite complex matrices is
positive semidefinite. -/
theorem posSemidef_fromBlocks_zero {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {C₁ : Matrix ι₁ ι₁ ℂ} {C₂ : Matrix ι₂ ι₂ ℂ}
    (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef) :
    (Matrix.fromBlocks C₁ 0 0 C₂).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι₁
  let _ := Fintype.ofFinite ι₂
  have hH : (Matrix.fromBlocks C₁ 0 0 C₂).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      hC₁.isHermitian.eq, hC₂.isHermitian.eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun z ↦ ?_
  have hdot : star z ⬝ᵥ (Matrix.fromBlocks C₁ 0 0 C₂) *ᵥ z =
      (star (z ∘ Sum.inl) ⬝ᵥ C₁ *ᵥ (z ∘ Sum.inl)) +
        (star (z ∘ Sum.inr) ⬝ᵥ C₂ *ᵥ (z ∘ Sum.inr)) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply,
      Function.comp_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, mul_add,
      Finset.sum_add_distrib]
  rw [hdot]
  exact add_nonneg (hC₁.dotProduct_mulVec_nonneg _) (hC₂.dotProduct_mulVec_nonneg _)

/-- Two complex linear images `A *ᵥ Z` and `B *ᵥ Z` of a proper complex Gaussian random vector `Z`
with covariance `C.PosSemidef` are independent whenever `A * C * Bᴴ = 0` (including singular `C`).
-/
theorem indepFun_mulVec_of_hasLaw_properComplexGaussianMeasure
    {ι κ τ Ω : Type*} [Fintype ι] [Finite κ] [Finite τ] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ι → ℂ} {m : ι → ℂ} {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) (hZ : HasLaw Z (properComplexGaussianMeasure m C) P)
    {A : Matrix κ ι ℂ} {B : Matrix τ ι ℂ} (hACB : A * C * Bᴴ = 0) :
    IndepFun (fun ω ↦ A *ᵥ Z ω) (fun ω ↦ B *ᵥ Z ω) P := by
  classical
  let _ := Fintype.ofFinite κ
  let _ := Fintype.ofFinite τ
  let _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := complexGaussianRealCovariance C
  have hS : S.PosSemidef := (posSemidef_complexGaussianRealCovariance_iff C).2 hC
  have hcross : A.realify * S * B.realify.transpose = 0 := by
    rw [show S = (2⁻¹ : ℝ) • C.realify from complexGaussianRealCovariance_def C,
      Matrix.mul_smul, Matrix.smul_mul, ← Matrix.realify_conjTranspose, ← Matrix.realify_mul,
      ← Matrix.realify_mul, hACB, Matrix.realify_zero, smul_zero]
  have hZ_real : HasLaw (fun ω ↦ complexToRealEuclidean ι (Z ω))
      (multivariateGaussian (complexToRealEuclidean ι m) S) P :=
    hZ.complexToRealEuclidean_properComplexGaussianMeasure
  have hind_real :
      IndepFun (fun ω ↦ A.realify.toEuclideanLin (complexToRealEuclidean ι (Z ω)))
        (fun ω ↦ B.realify.toEuclideanLin (complexToRealEuclidean ι (Z ω))) P :=
    (indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS hZ_real A.realify B.realify).2 hcross
  have hind_comp := hind_real.comp
    (complexToRealEuclidean κ).symm.continuous.measurable
    (complexToRealEuclidean τ).symm.continuous.measurable
  have hL : ((complexToRealEuclidean κ).symm ∘
        fun ω ↦ A.realify.toEuclideanLin (complexToRealEuclidean ι (Z ω))) =
      fun ω ↦ A *ᵥ Z ω := by
    funext ω
    simp only [Function.comp_apply, ← complexToRealEuclidean_mulVec,
      ContinuousLinearEquiv.symm_apply_apply]
  have hR : ((complexToRealEuclidean τ).symm ∘
        fun ω ↦ B.realify.toEuclideanLin (complexToRealEuclidean ι (Z ω))) =
      fun ω ↦ B *ᵥ Z ω := by
    funext ω
    simp only [Function.comp_apply, ← complexToRealEuclidean_mulVec,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [hL, hR] at hind_comp
  exact hind_comp

/-- Concatenation of two independent centered proper complex Gaussian vectors `X` and `Y` via
`Sum.elim` has centered proper complex Gaussian law with block-diagonal covariance
`Matrix.fromBlocks C₁ 0 0 C₂`. -/
theorem hasLaw_sumElim_properComplexGaussianMeasure
    {ι₁ ι₂ Ω : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ι₁ → ℂ} {Y : Ω → ι₂ → ℂ}
    {C₁ : Matrix ι₁ ι₁ ℂ} {C₂ : Matrix ι₂ ι₂ ℂ}
    (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef)
    (hX : HasLaw X (properComplexGaussianMeasure 0 C₁) P)
    (hY : HasLaw Y (properComplexGaussianMeasure 0 C₂) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ Sum.elim (X ω) (Y ω))
      (properComplexGaussianMeasure (0 : ι₁ ⊕ ι₂ → ℂ) (Matrix.fromBlocks C₁ 0 0 C₂)) P := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let μ₁ := properComplexGaussianMeasure (0 : ι₁ → ℂ) C₁
  let μ₂ := properComplexGaussianMeasure (0 : ι₂ → ℂ) C₂
  let C : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ := Matrix.fromBlocks C₁ 0 0 C₂
  let ν := properComplexGaussianMeasure (0 : ι₁ ⊕ ι₂ → ℂ) C
  have hC : C.PosSemidef := posSemidef_fromBlocks_zero hC₁ hC₂
  let L₁ : Matrix ι₁ (ι₁ ⊕ ι₂) ℂ :=
    Matrix.of fun i j ↦ match j with | Sum.inl j' => if i = j' then 1 else 0 | Sum.inr _ => 0
  let L₂ : Matrix ι₂ (ι₁ ⊕ ι₂) ℂ :=
    Matrix.of fun i j ↦ match j with | Sum.inl _ => 0 | Sum.inr j' => if i = j' then 1 else 0
  have hL₁_mulVec : ∀ z : ι₁ ⊕ ι₂ → ℂ, L₁ *ᵥ z = z ∘ Sum.inl := by
    intro z; ext i
    simp [L₁, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hL₂_mulVec : ∀ z : ι₁ ⊕ ι₂ → ℂ, L₂ *ᵥ z = z ∘ Sum.inr := by
    intro z; ext j
    simp [L₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hC₁_eq : L₁ * C * L₁ᴴ = C₁ := by
    ext i j
    simp [L₁, C, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type]
  have hC₂_eq : L₂ * C * L₂ᴴ = C₂ := by
    ext i j
    simp [L₂, C, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type]
  have hcross : L₁ * C * L₂ᴴ = 0 := by
    ext i j
    simp [L₁, L₂, C, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type]
  have hν_id : HasLaw (id : (ι₁ ⊕ ι₂ → ℂ) → ι₁ ⊕ ι₂ → ℂ) ν ν :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hν_inl : HasLaw (fun z : ι₁ ⊕ ι₂ → ℂ ↦ L₁ *ᵥ z) μ₁ ν := by
    simpa only [id_eq, Matrix.mulVec_zero, add_zero, hC₁_eq] using
      hν_id.affine_properComplexGaussianMeasure hC L₁ 0
  have hν_inr : HasLaw (fun z : ι₁ ⊕ ι₂ → ℂ ↦ L₂ *ᵥ z) μ₂ ν := by
    simpa only [id_eq, Matrix.mulVec_zero, add_zero, hC₂_eq] using
      hν_id.affine_properComplexGaussianMeasure hC L₂ 0
  have hν_ind : IndepFun (fun z : ι₁ ⊕ ι₂ → ℂ ↦ L₁ *ᵥ z) (fun z ↦ L₂ *ᵥ z) ν :=
    indepFun_mulVec_of_hasLaw_properComplexGaussianMeasure hC hν_id hcross
  have hν_prod : ν.map (fun z : ι₁ ⊕ ι₂ → ℂ ↦ (L₁ *ᵥ z, L₂ *ᵥ z)) = μ₁.prod μ₂ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hν_inl.aemeasurable hν_inr.aemeasurable).mp hν_ind,
      hν_inl.map_eq, hν_inr.map_eq]
  have hP_prod : P.map (fun ω ↦ (X ω, Y ω)) = μ₁.prod μ₂ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hXY,
      hX.map_eq, hY.map_eq]
  let elimFn : (ι₁ → ℂ) × (ι₂ → ℂ) → ι₁ ⊕ ι₂ → ℂ := fun p ↦ Sum.elim p.1 p.2
  have helim_meas : Measurable elimFn := by
    refine Measurable.of_eval fun x ↦ ?_
    cases x with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr j => exact (measurable_pi_apply j).comp measurable_snd
  have hP_ae : AEMeasurable (fun ω ↦ Sum.elim (X ω) (Y ω)) P :=
    helim_meas.comp_aemeasurable (hX.aemeasurable.prodMk hY.aemeasurable)
  refine ⟨hP_ae, ?_⟩
  have hP_eq : P.map (fun ω ↦ Sum.elim (X ω) (Y ω)) = (P.map (fun ω ↦ (X ω, Y ω))).map elimFn := by
    let XY : Ω → (ι₁ → ℂ) × (ι₂ → ℂ) := fun ω ↦ (X ω, Y ω)
    have hXY_ae : AEMeasurable XY P := hX.aemeasurable.prodMk hY.aemeasurable
    let XYm := hXY_ae.mk XY
    have hXYm_meas : Measurable XYm := hXY_ae.measurable_mk
    have hmk : XY =ᵐ[P] XYm := hXY_ae.ae_eq_mk
    change Measure.map (elimFn ∘ XY) P = _
    rw [Measure.map_congr (hmk.fun_comp elimFn), ← Measure.map_map helim_meas hXYm_meas,
      ← Measure.map_congr hmk]
  have hν_eq : (ν.map (fun z : ι₁ ⊕ ι₂ → ℂ ↦ (L₁ *ᵥ z, L₂ *ᵥ z))).map elimFn = ν := by
    have hproj_meas : Measurable (fun z : ι₁ ⊕ ι₂ → ℂ ↦ (L₁ *ᵥ z, L₂ *ᵥ z)) := by
      refine Measurable.prodMk ?_ ?_ <;> refine Measurable.of_eval fun _ ↦ ?_
      · simp only [hL₁_mulVec, Function.comp_apply]
        exact measurable_pi_apply _
      · simp only [hL₂_mulVec, Function.comp_apply]
        exact measurable_pi_apply _
    rw [Measure.map_map helim_meas hproj_meas]
    have hid : (elimFn ∘ fun z : ι₁ ⊕ ι₂ → ℂ ↦ (L₁ *ᵥ z, L₂ *ᵥ z)) = id := by
      funext z x
      cases x with
      | inl i => simp [elimFn, hL₁_mulVec]
      | inr j => simp [elimFn, hL₂_mulVec]
    change Measure.map (elimFn ∘ fun z : ι₁ ⊕ ι₂ → ℂ ↦ (L₁ *ᵥ z, L₂ *ᵥ z)) ν = ν
    rw [hid, Measure.map_id]
  rw [hP_eq, hP_prod, ← hν_prod, hν_eq]

private lemma map_uncurry_pi_properComplexGaussianMeasure (n : ℕ) (d : Type*)
    [Fintype d] [DecidableEq d] :
    (Measure.pi fun _ : Fin n ↦ properComplexGaussianMeasure (0 : d → ℂ) 1).map
        (fun (f : Fin n → d → ℂ) (p : Fin n × d) ↦ f p.1 p.2) =
      properComplexGaussianMeasure (0 : (Fin n × d) → ℂ) 1 := by
  induction n with
  | zero =>
    let _ : Subsingleton ((Fin 0 × d) → ℂ) :=
      ⟨fun f g ↦ funext fun ⟨i, _⟩ ↦ Fin.elim0 i⟩
    exact eq_of_isProbabilityMeasure_subsingleton _ _
  | succ q ih =>
    let νd : Measure (d → ℂ) := properComplexGaussianMeasure (0 : d → ℂ) 1
    let μq : Measure (Fin q → d → ℂ) := Measure.pi fun _ : Fin q ↦ νd
    let eFin := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) ↦ d → ℂ) (Fin.last q)
    have hmp : MeasurePreserving eFin (Measure.pi fun _ : Fin (q + 1) ↦ νd) (νd.prod μq) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (q + 1) ↦ νd) (Fin.last q)
    let cur : (Fin q → d → ℂ) → (Fin q × d → ℂ) := fun f p ↦ f p.1 p.2
    have hcur_meas : Measurable cur :=
      Measurable.of_eval fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
    let elimMap : (d → ℂ) × (Fin q × d → ℂ) → ((Fin q × d) ⊕ d → ℂ) :=
      fun p ↦ Sum.elim p.2 p.1
    have hprod_law : HasLaw elimMap
        (properComplexGaussianMeasure (0 : (Fin q × d) ⊕ d → ℂ)
          (Matrix.fromBlocks (1 : Matrix (Fin q × d) (Fin q × d) ℂ) 0 0 1))
        (νd.prod (properComplexGaussianMeasure (0 : (Fin q × d) → ℂ) 1)) := by
      refine hasLaw_sumElim_properComplexGaussianMeasure Matrix.PosDef.one.posSemidef
        Matrix.PosDef.one.posSemidef
        ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
        ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
        (indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable
          measurable_fst.aemeasurable |>.mpr ?_)
      have hsw := (Measure.measurePreserving_swap (μ := νd)
        (ν := properComplexGaussianMeasure (0 : (Fin q × d) → ℂ) 1)).map_eq
      rw [Measure.map_snd_prod, Measure.map_fst_prod, measure_univ, measure_univ,
        one_smul, one_smul]
      exact hsw
    have hfb : Matrix.fromBlocks (1 : Matrix (Fin q × d) (Fin q × d) ℂ) 0 0 (1 : Matrix d d ℂ) =
        1 := Matrix.fromBlocks_one
    rw [hfb] at hprod_law
    let eIdx : (Fin (q + 1) × d) ≃ ((Fin q × d) ⊕ d) :=
      { toFun := fun p ↦ Fin.lastCases (Sum.inr p.2) (fun j ↦ Sum.inl (j, p.2)) p.1
        invFun := Sum.elim (fun p ↦ (p.1.castSucc, p.2)) (fun x ↦ (Fin.last q, x))
        left_inv := fun ⟨i, x⟩ ↦ by
          rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;> simp
        right_inv := by
          rintro (⟨j, x⟩ | x) <;> simp }
    have hcomp_law := hprod_law.comp_properComplexGaussianMeasure
      (Matrix.PosDef.one (n := (Fin q × d) ⊕ d) (R := ℂ)).posSemidef eIdx
    have hsub1 : (1 : Matrix ((Fin q × d) ⊕ d) ((Fin q × d) ⊕ d) ℂ).submatrix eIdx eIdx = 1 := by
      ext p₁ p₂
      by_cases h : p₁ = p₂ <;>
        simp [Matrix.submatrix, Matrix.one_apply, h, eIdx.injective.eq_iff]
    rw [hsub1] at hcomp_law
    have hreidx :
        (fun (f : Fin (q + 1) → d → ℂ) (p : Fin (q + 1) × d) ↦ f p.1 p.2) =
          (fun g : (Fin q × d) ⊕ d → ℂ ↦ g ∘ eIdx) ∘ elimMap ∘ Prod.map id cur ∘ eFin := by
      funext f ⟨i, x⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simp [elimMap, cur, eIdx, eFin, Fin.init]
      · simp [elimMap, cur, eIdx, eFin]
    have hcomp_meas : Measurable (fun g : (Fin q × d) ⊕ d → ℂ ↦ g ∘ eIdx) :=
      Measurable.of_eval fun p ↦ measurable_pi_apply (eIdx p)
    have helim_meas : Measurable elimMap := by
      refine Measurable.of_eval fun x ↦ ?_
      cases x with
      | inl p => exact (measurable_pi_apply p).comp measurable_snd
      | inr x => exact (measurable_pi_apply x).comp measurable_fst
    rw [hreidx]
    change Measure.map (((fun g ↦ g ∘ eIdx) ∘ elimMap) ∘ (Prod.map id cur ∘ eFin)) _ = _
    rw [← Measure.map_map (hcomp_meas.comp helim_meas)
        ((measurable_id.prodMap hcur_meas).comp eFin.measurable),
      ← Measure.map_map (measurable_id.prodMap hcur_meas) eFin.measurable,
      hmp.map_eq, ← Measure.map_prod_map _ _ measurable_id hcur_meas, Measure.map_id, ih]
    convert hcomp_law.map_eq <;> rfl

/-- Flattening a product of `n` independent standard `d`-dimensional proper complex Gaussian
vectors produces a standard `(Fin n × d)`-dimensional proper complex Gaussian vector. -/
theorem hasLaw_uncurry_pi_properComplexGaussianMeasure
    {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {P : Measure Ω} (n : ℕ) {Z : Ω → Fin n → d → ℂ}
    (hZ : HasLaw Z (Measure.pi fun _ : Fin n ↦ properComplexGaussianMeasure (0 : d → ℂ) 1) P) :
    HasLaw (fun ω (p : Fin n × d) ↦ Z ω p.1 p.2)
      (properComplexGaussianMeasure (0 : (Fin n × d) → ℂ) 1) P := by
  let cur : (Fin n → d → ℂ) → (Fin n × d → ℂ) := fun f p ↦ f p.1 p.2
  have hcur_meas : Measurable cur :=
    Measurable.of_eval fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  exact ⟨hcur_meas.comp_aemeasurable hZ.aemeasurable, by
    let Zm := hZ.aemeasurable.mk Z
    have hmk : Z =ᵐ[P] Zm := hZ.aemeasurable.ae_eq_mk
    change Measure.map (cur ∘ Z) P = _
    rw [Measure.map_congr (hmk.fun_comp cur),
      ← Measure.map_map hcur_meas hZ.aemeasurable.measurable_mk,
      ← Measure.map_congr hmk, hZ.map_eq, map_uncurry_pi_properComplexGaussianMeasure n d]⟩

/-- Any centered proper complex Gaussian random vector has integrable squared Euclidean norm
`sqNorm₂`. -/
theorem integrable_sqNorm₂_of_hasLaw_properComplexGaussianMeasure
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ι → ℂ} {C : Matrix ι ι ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) :
    Integrable (fun ω ↦ sqNorm₂ (Z ω)) P := by
  have hint : Integrable (fun z ↦ sqNorm₂ z) (properComplexGaussianMeasure (0 : ι → ℂ) C) := by
    simp_rw [sqNorm₂_def]
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    simpa only [Pi.zero_apply, sub_zero] using
      integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : ι → ℂ) C i
  rw [← hZ.map_eq] at hint
  exact (integrable_map_measure measurable_sqNorm₂.aestronglyMeasurable hZ.aemeasurable).mp hint

/-- Expected squared Euclidean norm `𝔼[sqNorm₂ Z]` for any centered proper complex Gaussian vector
with PSD covariance `C`. -/
theorem integral_sqNorm₂_of_hasLaw_properComplexGaussianMeasure
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ι → ℂ} {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) :
    ∫ ω, sqNorm₂ (Z ω) ∂P = ∑ i : ι, (C i i).re := by
  rw [← integral_map hZ.aemeasurable measurable_sqNorm₂.aestronglyMeasurable, hZ.map_eq]
  simp_rw [sqNorm₂_def]
  rw [integral_finsetSum Finset.univ fun i _ ↦ by
    simpa only [Pi.zero_apply, sub_zero] using
      integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : ι → ℂ) C i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [Pi.zero_apply, sub_zero] using
    integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : ι → ℂ) hC i

/-- Expected squared Euclidean norm `𝔼[sqNorm₂ Z] = L ∑_{n=1}^N d_n` for a centered proper
complex Gaussian vector with block-diagonal covariance `antennaCov N L d`. -/
theorem integral_sqNorm₂_of_hasLaw_antennaCov {N L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → Fin (N * L) → ℂ} {d : Fin N → ℝ} (hd : ∀ n, 0 ≤ d n)
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (antennaCov N L d)) P) :
    ∫ ω, sqNorm₂ (Z ω) ∂P = (L : ℝ) * ∑ n : Fin N, d n := by
  rw [integral_sqNorm₂_of_hasLaw_properComplexGaussianMeasure (posSemidef_antennaCov N L hd) hZ]
  simp only [antennaCov_apply_same, Complex.ofReal_re]
  have hsum :
      (∑ i : Fin (N * L), d (rauOf N L i)) = ∑ p : Fin N × Fin L, d p.1 :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl
  rw [hsum, Fintype.sum_prod_type]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
    mul_comm]

end Papers.arxiv_2203_04547
