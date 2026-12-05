module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohammadali Mohammadi, Hien Quoc Ngo, and
Michail Matthaiou, "When Cell-Free Massive MIMO Meets OTFS Modulation: The Downlink Case",
arXiv:2203.07588 (v1), https://arxiv.org/abs/2203.07588. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07588.GaussianMoments

/-!
# Downlink Transmit Power, Coherent Signal Gain, and Beamforming Uncertainty Moments

This module establishes the probabilistic Bochner-integral proofs for Lemma 4 (downlink transmit
power and per-symbol average power constraint) and the desired-signal and precoding-uncertainty
moments of Theorem 1 (eqs. (27)–(32)) in Section III of arXiv:2203.07588v1, built on
`Papers.arxiv_2203_07588.GaussianMoments` under standard Lean axioms.

## Main declarations

* `apDownlinkNormalizedPower`, `apDownlinkPower`, `SatisfiesApPowerConstraint`,
  `satisfiesApPowerConstraint_iff`, `apDownlinkNormalizedPower_le_one`,
  `satisfiesApPowerConstraint_iff_apDownlinkPower_le`: AP downlink power quantities and normalized
  power constraint from Lemma 4.
* `integral_sum_norm_sq_downlinkTransmitVec`: exact Bochner-integral transmit power identity
  $\mathbb{E}[\|\mathbf{x}_{d,p}\|^2] = (NM)\rho_d \sum_{q,i} \eta_{pq}\gamma_{pq,i}$.
* `perSymbolApPowerConstraint_iff_satisfiesApPowerConstraint`: sharp per-symbol average power
  constraint equivalence $\frac{1}{NM}\mathbb{E}[\|\mathbf{x}_{d,p}\|^2] \le \rho_d \iff
  \sum_{q,i} \eta_{pq}\gamma_{pq,i} \le 1$.
* `desiredSignalGain`, `desiredSignalGain_nonneg`,
  `integral_effectiveBeamformingGain_eq_desiredSignalGain`: exact Bochner-integral computation of
  the coherent desired-signal gain $\mathbb{DS}_q = \sum_{p,i} \eta_{pq}^{1/2}\gamma_{pq,i}$.
* `precodingMomentV1Raw`, `precodingMomentV1`, `precodingMomentV1Raw_eq_precodingMomentV1`,
  `precodingMomentV1_sub_sq_sum`, `beamformingUncertaintyVar`,
  `sum_precodingMomentV1_sub_sq_eq_beamformingUncertaintyVar`,
  `beamformingUncertaintyVar_eq_sum_otfsChi`: fourth-order precoding moment $\mathbb{V}_1$ and
  beamforming uncertainty variance $\mathbb{E}[|\mathbb{BU}_q|^2]$.
* `integral_norm_sq_buGain_eq_beamformingUncertaintyVar`: exact Bochner-integral computation of
  $\mathbb{E}[|\mathbb{BU}_q|^2]$ via mutual AP independence, variance decomposition, circular
  symmetry $\mathbb{E}[\hat{h}_{pq,i}^2] = 0$, and fourth moments $\mathbb{E}[|\hat{h}_{pq,i}|^4]
  = 2\gamma_{pq,i}^2$.

## Source correspondence

* `ICC-2022_CameraReady.tex` (arXiv:2203.07588v1):
  - , eqs. (20)–(21): `apDownlinkNormalizedPower`, `apDownlinkPower`,
    `SatisfiesApPowerConstraint`, `integral_sum_norm_sq_downlinkTransmitVec`,
    `perSymbolApPowerConstraint_iff_satisfiesApPowerConstraint`.
  - Eq. (27): `desiredSignalGain`,
    `integral_effectiveBeamformingGain_eq_desiredSignalGain`.
  - Eqs. (28)–(32): `precodingMomentV1Raw`, `precodingMomentV1`,
    `precodingMomentV1Raw_eq_precodingMomentV1`, `precodingMomentV1_sub_sq_sum`,
    `beamformingUncertaintyVar`, `sum_precodingMomentV1_sub_sq_eq_beamformingUncertaintyVar`,
    `beamformingUncertaintyVar_eq_sum_otfsChi`,
    `integral_norm_sq_buGain_eq_beamformingUncertaintyVar`.

## Formalization notes

In Lemma 4 (, eqs. (20)–(21)), the exact expected squared norm of the
$NM$-dimensional transmit vector $\mathbf{x}_{d,p}$ carries a factor $NM$ from
$\mathrm{tr}(\mathbf{I}_{NM}) = NM$ (`integral_sum_norm_sq_downlinkTransmitVec`), so the normalized
constraint $\sum_{q,i}\eta_{pq}\gamma_{pq,i} \le 1$ is equivalent to the per-symbol average power
constraint $\frac{1}{NM}\mathbb{E}[\|\mathbf{x}_{d,p}\|^2] \le \rho_d$
(`perSymbolApPowerConstraint_iff_satisfiesApPowerConstraint`).
See `Papers/arxiv_2203_07588/README.md` (`## Formalization Notes`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2203_07588

/-! ### Private Independence, $L^p$, and Expectation Helpers -/

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := by
  constructor
  rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private lemma memLp_star {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}
    {f : Ω → ℂ} (hf : MemLp f p P) : MemLp (fun ω ↦ star (f ω)) p P :=
  Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf

private lemma memLp_mul_two_of_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℂ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    MemLp (fun ω ↦ f ω * g ω) 2 P := by
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  exact hf.fun_mul (r := 2) hg

private lemma integrable_mul_conj_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℂ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ f ω * star (g ω)) P :=
  hf.integrable_mul (memLp_star hg)

private lemma integrable_norm_sq_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (hf : MemLp f 2 P) : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
  hf.integrable_norm_pow (by norm_num)

private lemma memLp_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : Finset ι) (f : ι → Ω → ℂ) (hmem : ∀ i ∈ S, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ S, f i ω) 2 P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hmem a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hmem i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_aux {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] (S : Finset ι) (f : ι → Ω → E)
    (hint : ∀ i ∈ S, Integrable (f i) P) : Integrable (fun ω ↦ ∑ i ∈ S, f i ω) P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hint a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hint i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Finset ι) (f : ι → Ω → E)
    (hint : ∀ i ∈ S, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ S, f i ω) ∂P = ∑ i ∈ S, ∫ ω, f i ω ∂P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hint a (Finset.mem_insert_self a s)
    have hfs := integrable_finset_sum_aux s f fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [heq, integral_add hfa hfs, ih fun i hi ↦ hint i (Finset.mem_insert_of_mem hi),
      Finset.sum_insert ha]

private lemma integral_mul_conj_finset_sum_eq_zero {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (S₁ : Finset ι₁) (S₂ : Finset ι₂) (f : ι₁ → Ω → ℂ) (g : ι₂ → Ω → ℂ)
    (hf : ∀ i ∈ S₁, MemLp (f i) 2 P) (hg : ∀ j ∈ S₂, MemLp (g j) 2 P)
    (horth : ∀ i ∈ S₁, ∀ j ∈ S₂, ∫ ω, f i ω * star (g j ω) ∂P = 0) :
    ∫ ω, (∑ i ∈ S₁, f i ω) * star (∑ j ∈ S₂, g j ω) ∂P = 0 := by
  have hpt : ∀ ω, (∑ i ∈ S₁, f i ω) * star (∑ j ∈ S₂, g j ω) =
      ∑ i ∈ S₁, ∑ j ∈ S₂, f i ω * star (g j ω) := fun ω ↦ by
    rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hpt]
  rw [integral_finset_sum_aux S₁ _ fun i hi ↦
    integrable_finset_sum_aux S₂ _ fun j hj ↦ integrable_mul_conj_of_memLp_two (hf i hi) (hg j hj)]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [integral_finset_sum_aux S₂ _ fun j hj ↦ integrable_mul_conj_of_memLp_two (hf i hi) (hg j hj)]
  exact Finset.sum_eq_zero fun j hj ↦ horth i hi j hj

private lemma sum_offDiag_eq_sum_filter {α β : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid β] (f : α → α → β) :
    (∑ i : α, ∑ j ∈ Finset.univ.erase i, f i j) =
      ∑ ij ∈ (Finset.univ.filter fun p : α × α ↦ p.1 ≠ p.2), f ij.1 ij.2 := by
  have hset : (Finset.univ.filter fun p : α × α ↦ p.1 ≠ p.2) =
      Finset.univ.biUnion fun i : α ↦ (Finset.univ.erase i).image fun j ↦ (i, j) := by
    ext ⟨i, j⟩; simp [eq_comm]
  rw [hset, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_image]
    intro a _ b _ hab; exact congrArg Prod.snd hab
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, hab⟩
    exact hij (congrArg Prod.fst hab).symm

private lemma indepFun_finset_of_aemeasurable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ι → Ω → ℂ} (hf : iIndepFun f P) (S T : Finset ι) (hST : Disjoint S T)
    (hS : ∀ i ∈ S, AEMeasurable (f i) P) (hT : ∀ i ∈ T, AEMeasurable (f i) P) :
    IndepFun (fun ω (i : S) ↦ f i.1 ω) (fun ω (j : T) ↦ f j.1 ω) P := by
  classical
  let U : Finset ι := S ∪ T
  have hfU : iIndepFun (fun u : U ↦ f u.1) P := hf.precomp Subtype.val_injective
  have hU_meas : ∀ u : U, AEMeasurable (f u.1) P := fun u ↦ by
    rcases Finset.mem_union.mp u.2 with hu | hu
    · exact hS u.1 hu
    · exact hT u.1 hu
  let inclS : S ↪ U :=
    ⟨fun i ↦ ⟨i.1, Finset.mem_union_left T i.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : U → ι) h)⟩
  let inclT : T ↪ U :=
    ⟨fun j ↦ ⟨j.1, Finset.mem_union_right S j.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : U → ι) h)⟩
  let S' : Finset U := S.attach.map inclS
  let T' : Finset U := T.attach.map inclT
  have hdisj' : Disjoint S' T' := by
    rw [Finset.disjoint_left]
    intro u huS huT
    rcases Finset.mem_map.mp huS with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp huT with ⟨j, _, hj⟩
    have hij : j.1 = i.1 := congrArg (Subtype.val : U → ι) hj
    exact Finset.disjoint_left.mp hST i.2 (hij ▸ j.2)
  have hind := hfU.indepFun_finset₀ S' T' hdisj' hU_meas
  let projS : (S' → ℂ) → (S → ℂ) := fun v i ↦
    v ⟨inclS i, Finset.mem_map.mpr ⟨i, Finset.mem_attach _ _, rfl⟩⟩
  let projT : (T' → ℂ) → (T → ℂ) := fun v j ↦
    v ⟨inclT j, Finset.mem_map.mpr ⟨j, Finset.mem_attach _ _, rfl⟩⟩
  have hprojS : Measurable projS := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hprojT : Measurable projT := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  exact hind.comp hprojS hprojT

private lemma integral_mul_prod3_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ι → Ω → ℂ} (hf : iIndepFun f P)
    {a b₁ b₂ b₃ : ι} (h1 : a ≠ b₁) (h2 : a ≠ b₂) (h3 : a ≠ b₃)
    (ha : AEMeasurable (f a) P) (hb₁ : AEMeasurable (f b₁) P)
    (hb₂ : AEMeasurable (f b₂) P) (hb₃ : AEMeasurable (f b₃) P)
    {h g₁ g₂ g₃ : ℂ → ℂ} (hh : Measurable h) (hg₁ : Measurable g₁)
    (hg₂ : Measurable g₂) (hg₃ : Measurable g₃)
    (hmean : ∫ ω, h (f a ω) ∂P = 0) :
    ∫ ω, h (f a ω) * (g₁ (f b₁ ω) * g₂ (f b₂ ω) * g₃ (f b₃ ω)) ∂P = 0 := by
  classical
  let T : Finset ι := {b₁, b₂, b₃}
  have hnotMem : a ∉ T := by simp [T, h1, h2, h3]
  have hS_meas : ∀ i ∈ ({a} : Finset ι), AEMeasurable (f i) P := by
    intro i hi; rw [Finset.mem_singleton.mp hi]; exact ha
  have hT_meas : ∀ i ∈ T, AEMeasurable (f i) P := by
    intro i hi; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  have hind_fin := indepFun_finset_of_aemeasurable hf {a} T
    (Finset.disjoint_singleton_left.mpr hnotMem) hS_meas hT_meas
  let u₁ : T := ⟨b₁, by simp [T]⟩
  let u₂ : T := ⟨b₂, by simp [T]⟩
  let u₃ : T := ⟨b₃, by simp [T]⟩
  let g : (T → ℂ) → ℂ := fun v ↦ g₁ (v u₁) * g₂ (v u₂) * g₃ (v u₃)
  have hg : Measurable g :=
    ((hg₁.comp (measurable_pi_apply u₁)).mul (hg₂.comp (measurable_pi_apply u₂))).mul
      (hg₃.comp (measurable_pi_apply u₃))
  have hind : (fun ω ↦ h (f a ω)) ⟂ᵢ[P] (fun ω ↦ g₁ (f b₁ ω) * g₂ (f b₂ ω) * g₃ (f b₃ ω)) :=
    hind_fin.comp
      (hh.comp (measurable_pi_apply (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset ι)))) hg
  rw [hind.integral_fun_mul_eq_mul_integral
      (hh.comp_aemeasurable ha).aestronglyMeasurable
      (hg.comp_aemeasurable (AEMeasurable.of_eval fun j ↦ hT_meas j.1 j.2)).aestronglyMeasurable,
    hmean, zero_mul]

private lemma integral_norm_sq_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℂ} (hXY : X ⟂ᵢ[P] Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    ∫ ω, ‖X ω * Y ω‖ ^ 2 ∂P = (∫ ω, ‖X ω‖ ^ 2 ∂P) * (∫ ω, ‖Y ω‖ ^ 2 ∂P) := by
  have hpt : ∀ ω, ‖X ω * Y ω‖ ^ 2 = ‖X ω‖ ^ 2 * ‖Y ω‖ ^ 2 := fun ω ↦ by rw [norm_mul, mul_pow]
  simp_rw [hpt]
  have hcont : Continuous (fun z : ℂ ↦ ‖z‖ ^ 2) := continuous_norm.pow 2
  exact (hXY.comp hcont.measurable hcont.measurable).integral_fun_mul_eq_mul_integral
    (hcont.measurable.comp_aemeasurable hX).aestronglyMeasurable
    (hcont.measurable.comp_aemeasurable hY).aestronglyMeasurable

private lemma integral_star_eq_zero_of_hasLaw_complexNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℂ} {v : ℝ} (hX : HasLaw X (complexNormalMeasure v) P) :
    ∫ ω, star (X ω) ∂P = 0 := by
  have hconj : ∫ ω, star (X ω) ∂P = star (∫ ω, X ω ∂P) := integral_conj
  rw [hconj, integral_eq_zero_of_hasLaw_complexNormal hX, star_zero]

private lemma sum_norm_sq_conjTranspose_otfsPathMatrix_row (N M : ℕ) [NeZero N] (ℓ : ℕ) (ν : ℝ)
    (r : Fin (N * M)) :
    ∑ r' : Fin (N * M), ‖(otfsPathMatrix N M ℓ ν)ᴴ r r'‖ ^ 2 = 1 := by
  let T := otfsPathMatrix N M ℓ ν
  have hrr : Complex.re ((Tᴴ * T) r r) = 1 := by
    rw [conjTranspose_mul_otfsPathMatrix, Matrix.one_apply_eq, Complex.one_re]
  rw [Matrix.mul_apply, Complex.re_sum] at hrr
  have hterm : ∀ r' : Fin (N * M), Complex.re (Tᴴ r r' * T r' r) = ‖Tᴴ r r'‖ ^ 2 := fun r' ↦ by
    have hstar : T r' r = star (Tᴴ r r') := by rw [Matrix.conjTranspose_apply, star_star]
    rw [hstar, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hterm] at hrr
  exact hrr

private lemma norm_sq_sqrt_mul {a : ℝ} (ha : 0 ≤ a) (z : ℂ) :
    ‖(Real.sqrt a : ℂ) * z‖ ^ 2 = a * ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg a),
    Real.sq_sqrt ha]

private lemma aemeasurable_ofReal_of_hasLaw_stdGaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : Ω → ℝ} (hs : HasLaw s (gaussianReal 0 1) P) :
    AEMeasurable (fun ω ↦ (s ω : ℂ)) P :=
  Complex.continuous_ofReal.measurable.comp_aemeasurable hs.aemeasurable

private lemma iIndepFun_apPair {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ} {s_real : Fin K_u → Fin (N * M) → Ω → ℝ}
    {w : Fin (N * M) → Ω → ℂ} (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P)
    (p : Fin M_a) (q : Fin K_u) :
    iIndepFun (Sum.elim (h_hat p q) (ε p q)) P := by
  let emb : Fin (L p q) ⊕ Fin (L p q) → DlRvIndex N M M_a K_u L
    | Sum.inl i => Sum.inl (Sum.inl ⟨p, q, i⟩)
    | Sum.inr i => Sum.inl (Sum.inr ⟨p, q, i⟩)
  have hinj : Function.Injective emb := by
    rintro (i | i) (j | j) h <;> dsimp only [emb] at h <;> cases h <;> rfl
  have hcomp : (fun x ↦ dlRvFamily h_hat ε s_real w (emb x)) = Sum.elim (h_hat p q) (ε p q) := by
    funext x; rcases x with i | i <;> simp [emb]
  rw [← hcomp]
  exact hindep.precomp hinj

private lemma iIndepFun_apTransmit {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ} {s_real : Fin K_u → Fin (N * M) → Ω → ℝ}
    {w : Fin (N * M) → Ω → ℂ} (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P)
    (p : Fin M_a) :
    iIndepFun
      (Sum.elim (fun qi : (Σ q : Fin K_u, Fin (L p q)) ↦ h_hat p qi.1 qi.2)
        (fun qr : Fin K_u × Fin (N * M) ↦ fun ω ↦ (s_real qr.1 qr.2 ω : ℂ))) P := by
  let emb : (Σ q : Fin K_u, Fin (L p q)) ⊕ (Fin K_u × Fin (N * M)) → DlRvIndex N M M_a K_u L
    | Sum.inl ⟨q, i⟩ => Sum.inl (Sum.inl ⟨p, q, i⟩)
    | Sum.inr qr => Sum.inr (Sum.inl qr)
  have hinj : Function.Injective emb := by
    rintro (⟨q₁, i₁⟩ | ⟨q₁, r₁⟩) (⟨q₂, i₂⟩ | ⟨q₂, r₂⟩) h <;>
      dsimp only [emb] at h <;> cases h <;> rfl
  have hcomp : (fun x ↦ dlRvFamily h_hat ε s_real w (emb x)) =
      Sum.elim (fun qi : (Σ q : Fin K_u, Fin (L p q)) ↦ h_hat p qi.1 qi.2)
        (fun qr : Fin K_u × Fin (N * M) ↦ fun ω ↦ (s_real qr.1 qr.2 ω : ℂ)) := by
    funext x; rcases x with ⟨q, i⟩ | ⟨q, r⟩ <;> simp [emb]
  rw [← hcomp]
  exact hindep.precomp hinj

/-! ### 1. Lemma 4: Downlink Transmit Power and Per-Symbol Average Power Constraint -/

/-- Normalized per-symbol average downlink transmit power
$\sum_{q=1}^{K_u} \sum_{i=1}^{L_{pq}} \eta_{pq} \gamma_{pq,i}$ at AP $p$. -/
noncomputable def apDownlinkNormalizedPower {K_u : ℕ} (L_p : Fin K_u → ℕ) (η_p : Fin K_u → ℝ)
    (γ_p : ∀ q : Fin K_u, Fin (L_p q) → ℝ) : ℝ :=
  ∑ q : Fin K_u, ∑ i : Fin (L_p q), η_p q * γ_p q i

/-- Definitional formula for `apDownlinkNormalizedPower`. -/
theorem apDownlinkNormalizedPower_def {K_u : ℕ} (L_p : Fin K_u → ℕ) (η_p : Fin K_u → ℝ)
    (γ_p : ∀ q : Fin K_u, Fin (L_p q) → ℝ) :
    apDownlinkNormalizedPower L_p η_p γ_p =
      ∑ q : Fin K_u, ∑ i : Fin (L_p q), η_p q * γ_p q i := by rfl

/-- Per-symbol average downlink transmit power
$\rho_d \sum_{q=1}^{K_u} \sum_{i=1}^{L_{pq}} \eta_{pq} \gamma_{pq,i}$ at AP $p$. -/
noncomputable def apDownlinkPower {K_u : ℕ} (ρ_d : ℝ) (L_p : Fin K_u → ℕ) (η_p : Fin K_u → ℝ)
    (γ_p : ∀ q : Fin K_u, Fin (L_p q) → ℝ) : ℝ :=
  ρ_d * apDownlinkNormalizedPower L_p η_p γ_p

/-- Definitional formula for `apDownlinkPower`. -/
theorem apDownlinkPower_def {K_u : ℕ} (ρ_d : ℝ) (L_p : Fin K_u → ℕ) (η_p : Fin K_u → ℝ)
    (γ_p : ∀ q : Fin K_u, Fin (L_p q) → ℝ) :
    apDownlinkPower ρ_d L_p η_p γ_p = ρ_d * apDownlinkNormalizedPower L_p η_p γ_p := by rfl

/-- Double-sum expansion of `apDownlinkPower`. -/
theorem apDownlinkPower_eq {K_u : ℕ} (ρ_d : ℝ) (L_p : Fin K_u → ℕ) (η_p : Fin K_u → ℝ)
    (γ_p : ∀ q : Fin K_u, Fin (L_p q) → ℝ) :
    apDownlinkPower ρ_d L_p η_p γ_p =
      ρ_d * ∑ q : Fin K_u, ∑ i : Fin (L_p q), η_p q * γ_p q i := by rfl

/-- Access point $p$'s normalized downlink power constraint
$\sum_{q=1}^{K_u} \sum_{i=1}^{L_{pq}} \eta_{pq} \gamma_{pq,i} \le 1$. -/
def SatisfiesApPowerConstraint {K_u : ℕ} (L_p : Fin K_u → ℕ) (η_p : Fin K_u → ℝ)
    (γ_p : ∀ q : Fin K_u, Fin (L_p q) → ℝ) : Prop :=
  apDownlinkNormalizedPower L_p η_p γ_p ≤ 1

/-- Explicit double-sum characterization of `SatisfiesApPowerConstraint`. -/
@[simp, grind =]
theorem satisfiesApPowerConstraint_iff {K_u : ℕ} (L_p : Fin K_u → ℕ) (η_p : Fin K_u → ℝ)
    (γ_p : ∀ q : Fin K_u, Fin (L_p q) → ℝ) :
    SatisfiesApPowerConstraint L_p η_p γ_p ↔
      (∑ q : Fin K_u, ∑ i : Fin (L_p q), η_p q * γ_p q i) ≤ 1 := by rfl

/-- Projection of `SatisfiesApPowerConstraint` to `apDownlinkNormalizedPower L_p η_p γ_p ≤ 1`. -/
theorem apDownlinkNormalizedPower_le_one {K_u : ℕ} {L_p : Fin K_u → ℕ} {η_p : Fin K_u → ℝ}
    {γ_p : ∀ q : Fin K_u, Fin (L_p q) → ℝ} (h : SatisfiesApPowerConstraint L_p η_p γ_p) :
    apDownlinkNormalizedPower L_p η_p γ_p ≤ 1 := h

/-- For $\rho_d > 0$, the normalized power constraint is equivalent to
`apDownlinkPower ρ_d L_p η_p γ_p ≤ ρ_d`. -/
theorem satisfiesApPowerConstraint_iff_apDownlinkPower_le {K_u : ℕ} {ρ_d : ℝ} (hρ : 0 < ρ_d)
    (L_p : Fin K_u → ℕ) (η_p : Fin K_u → ℝ) (γ_p : ∀ q : Fin K_u, Fin (L_p q) → ℝ) :
    SatisfiesApPowerConstraint L_p η_p γ_p ↔ apDownlinkPower ρ_d L_p η_p γ_p ≤ ρ_d := by
  rw [SatisfiesApPowerConstraint, apDownlinkPower_def]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ le_of_mul_le_mul_left (by linarith) hρ⟩

private lemma downlinkTransmitVec_apply_expand {N M K_u : ℕ} (ρ_d : ℝ)
    (L_p : Fin K_u → ℕ) (η_p : Fin K_u → ℝ)
    (h_hat_p : ∀ q, Fin (L_p q) → ℂ) (ℓ_p : ∀ q, Fin (L_p q) → ℕ) (ν_p : ∀ q, Fin (L_p q) → ℝ)
    (s : Fin K_u → Fin (N * M) → ℂ) (r : Fin (N * M)) :
    downlinkTransmitVec ρ_d η_p
        (fun q ↦ otfsChannelMatrix N M (L_p q) (h_hat_p q) (ℓ_p q) (ν_p q)) s r =
      (Real.sqrt ρ_d : ℂ) *
        ∑ u : (Σ q : Fin K_u, Fin (L_p q) × Fin (N * M)),
          (Real.sqrt (η_p u.1) : ℂ) *
            (otfsPathMatrix N M (ℓ_p u.1 u.2.1) (ν_p u.1 u.2.1))ᴴ r u.2.2 *
            (star (h_hat_p u.1 u.2.1) * s u.1 u.2.2) := by
  rw [downlinkTransmitVec_def]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Fintype.sum_sigma, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [otfsChannelMatrix_def, Matrix.conjTranspose_sum, Matrix.sum_mulVec, Finset.sum_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r' _ ↦ by ring

private lemma memLp_downlinkTransmitVec_entry {N M M_a K_u : ℕ}
    {L : Fin M_a → Fin K_u → ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ρ_d : ℝ) (η : Fin M_a → Fin K_u → ℝ) (p : Fin M_a)
    (γ : ∀ p' q, Fin (L p' q) → ℝ) (ℓ : ∀ p' q, Fin (L p' q) → ℕ)
    (ν : ∀ p' q, Fin (L p' q) → ℝ) (h_hat : ∀ p' q, Fin (L p' q) → Ω → ℂ)
    (s_real : Fin K_u → Fin (N * M) → Ω → ℝ)
    (hh_hat : ∀ q i, HasLaw (h_hat p q i) (complexNormalMeasure (γ p q i)) P)
    (hs : ∀ q r, HasLaw (s_real q r) (gaussianReal 0 1) P) (r : Fin (N * M)) :
    MemLp (fun ω ↦ downlinkTransmitVec ρ_d (η p)
      (fun q ↦ otfsChannelMatrix N M (L p q) (fun i ↦ h_hat p q i ω) (ℓ p q) (ν p q))
      (fun q r' ↦ (s_real q r' ω : ℂ)) r) 2 P := by
  have hpt : (fun ω ↦ downlinkTransmitVec ρ_d (η p)
        (fun q ↦ otfsChannelMatrix N M (L p q) (fun i ↦ h_hat p q i ω) (ℓ p q) (ν p q))
        (fun q r' ↦ (s_real q r' ω : ℂ)) r) =
      fun ω ↦ (Real.sqrt ρ_d : ℂ) *
        ∑ u : (Σ q : Fin K_u, Fin (L p q) × Fin (N * M)),
          ((Real.sqrt (η p u.1) : ℂ) *
            (otfsPathMatrix N M (ℓ p u.1 u.2.1) (ν p u.1 u.2.1))ᴴ r u.2.2) *
            (star (h_hat p u.1 u.2.1 ω) * (s_real u.1 u.2.2 ω : ℂ)) := by
    funext ω; rw [downlinkTransmitVec_apply_expand]
  rw [hpt]
  refine MemLp.const_mul (memLp_finset_sum_aux Finset.univ _ fun u _ ↦ ?_) _
  exact MemLp.const_mul (memLp_mul_two_of_four
    (memLp_star (memLp_of_hasLaw_complexNormal (hh_hat u.1 u.2.1) 4 (by norm_num)))
    (memLp_ofReal_of_hasLaw_stdGaussianReal (hs u.1 u.2.2) 4 (by norm_num))) _

private lemma integral_norm_sq_downlinkTransmitVec_entry {N M M_a K_u : ℕ} [NeZero N]
    {L : Fin M_a → Fin K_u → ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ρ_d : ℝ) (hρ : 0 ≤ ρ_d) (η : Fin M_a → Fin K_u → ℝ) (p : Fin M_a)
    (hη : ∀ q, 0 ≤ η p q) (γ : ∀ p' q, Fin (L p' q) → ℝ) (hγ : ∀ q i, 0 ≤ γ p q i)
    (ℓ : ∀ p' q, Fin (L p' q) → ℕ) (ν : ∀ p' q, Fin (L p' q) → ℝ)
    (h_hat ε : ∀ p' q, Fin (L p' q) → Ω → ℂ)
    (s_real : Fin K_u → Fin (N * M) → Ω → ℝ) (w : Fin (N * M) → Ω → ℂ)
    (hh_hat : ∀ q i, HasLaw (h_hat p q i) (complexNormalMeasure (γ p q i)) P)
    (hs : ∀ q r, HasLaw (s_real q r) (gaussianReal 0 1) P)
    (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P) (r : Fin (N * M)) :
    ∫ ω, ‖downlinkTransmitVec ρ_d (η p)
        (fun q ↦ otfsChannelMatrix N M (L p q) (fun i ↦ h_hat p q i ω) (ℓ p q) (ν p q))
        (fun q r' ↦ (s_real q r' ω : ℂ)) r‖ ^ 2 ∂P =
      ρ_d * ∑ q : Fin K_u, ∑ i : Fin (L p q), η p q * γ p q i := by
  classical
  let U := Σ q : Fin K_u, Fin (L p q) × Fin (N * M)
  let c : U → ℂ := fun u ↦
    (Real.sqrt (η p u.1) : ℂ) * (otfsPathMatrix N M (ℓ p u.1 u.2.1) (ν p u.1 u.2.1))ᴴ r u.2.2
  let term : U → Ω → ℂ := fun u ω ↦ c u * (star (h_hat p u.1 u.2.1 ω) * (s_real u.1 u.2.2 ω : ℂ))
  have hexp : ∀ ω, ‖downlinkTransmitVec ρ_d (η p)
        (fun q ↦ otfsChannelMatrix N M (L p q) (fun i ↦ h_hat p q i ω) (ℓ p q) (ν p q))
        (fun q r' ↦ (s_real q r' ω : ℂ)) r‖ ^ 2 =
      ρ_d * ‖∑ u : U, term u ω‖ ^ 2 := fun ω ↦ by
    rw [downlinkTransmitVec_apply_expand, norm_sq_sqrt_mul hρ]
  simp_rw [hexp, integral_const_mul]
  congr 1
  have hsub := iIndepFun_apTransmit hindep p
  have hmem : ∀ u ∈ (Finset.univ : Finset U), MemLp (term u) 2 P := fun u _ ↦
    MemLp.const_mul (memLp_mul_two_of_four
      (memLp_star (memLp_of_hasLaw_complexNormal (hh_hat u.1 u.2.1) 4 (by norm_num)))
      (memLp_ofReal_of_hasLaw_stdGaussianReal (hs u.1 u.2.2) 4 (by norm_num))) (c u)
  have horth : ∀ u₁ ∈ (Finset.univ : Finset U), ∀ u₂ ∈ (Finset.univ : Finset U), u₁ ≠ u₂ →
      ∫ ω, term u₁ ω * star (term u₂ ω) ∂P = 0 := by
    rintro ⟨q₁, i₁, r₁⟩ _ ⟨q₂, i₂, r₂⟩ _ hne
    have hfactor : ∀ ω, term ⟨q₁, i₁, r₁⟩ ω * star (term ⟨q₂, i₂, r₂⟩ ω) =
        (c ⟨q₁, i₁, r₁⟩ * star (c ⟨q₂, i₂, r₂⟩)) *
          ((s_real q₁ r₁ ω : ℂ) *
            (star (h_hat p q₁ i₁ ω) * h_hat p q₂ i₂ ω * star (s_real q₂ r₂ ω : ℂ))) := fun ω ↦ by
      dsimp only [term]; rw [star_mul, star_mul, star_star]; ring
    simp_rw [hfactor, integral_const_mul]
    suffices hzero : ∫ ω, (s_real q₁ r₁ ω : ℂ) *
        (star (h_hat p q₁ i₁ ω) * h_hat p q₂ i₂ ω * star (s_real q₂ r₂ ω : ℂ)) ∂P = 0 by
      rw [hzero, mul_zero]
    by_cases hqr : (q₁, r₁) = (q₂, r₂)
    · rcases Prod.mk.inj hqr with ⟨rfl, rfl⟩
      have hi : i₁ ≠ i₂ := fun hi_eq ↦ hne (by subst hi_eq; rfl)
      have hrew : ∀ ω, (s_real q₁ r₁ ω : ℂ) *
            (star (h_hat p q₁ i₁ ω) * h_hat p q₁ i₂ ω * star (s_real q₁ r₁ ω : ℂ)) =
          star (h_hat p q₁ i₁ ω) *
            (h_hat p q₁ i₂ ω * (s_real q₁ r₁ ω : ℂ) * star (s_real q₁ r₁ ω : ℂ)) :=
        fun ω ↦ by ring
      simp_rw [hrew]
      exact integral_mul_prod3_eq_zero hsub
        (a := Sum.inl ⟨q₁, i₁⟩) (b₁ := Sum.inl ⟨q₁, i₂⟩)
        (b₂ := Sum.inr (q₁, r₁)) (b₃ := Sum.inr (q₁, r₁))
        (by simp [hi]) (by simp) (by simp)
        (hh_hat q₁ i₁).aemeasurable (hh_hat q₁ i₂).aemeasurable
        (aemeasurable_ofReal_of_hasLaw_stdGaussianReal (hs q₁ r₁))
        (aemeasurable_ofReal_of_hasLaw_stdGaussianReal (hs q₁ r₁))
        continuous_star.measurable measurable_id measurable_id continuous_star.measurable
        (integral_star_eq_zero_of_hasLaw_complexNormal (hh_hat q₁ i₁))
    · exact integral_mul_prod3_eq_zero hsub
        (a := Sum.inr (q₁, r₁)) (b₁ := Sum.inl ⟨q₁, i₁⟩)
        (b₂ := Sum.inl ⟨q₂, i₂⟩) (b₃ := Sum.inr (q₂, r₂))
        (by simp) (by simp) (by simp [hqr])
        (aemeasurable_ofReal_of_hasLaw_stdGaussianReal (hs q₁ r₁))
        (hh_hat q₁ i₁).aemeasurable (hh_hat q₂ i₂).aemeasurable
        (aemeasurable_ofReal_of_hasLaw_stdGaussianReal (hs q₂ r₂))
        measurable_id continuous_star.measurable measurable_id continuous_star.measurable
        (integral_ofReal_eq_zero_of_hasLaw_stdGaussianReal (hs q₁ r₁))
  rw [integral_norm_sq_sum_eq_sum_norm_sq_of_orthog Finset.univ term hmem horth]
  have hdiag : ∀ u : U, ∫ ω, ‖term u ω‖ ^ 2 ∂P =
      η p u.1 * ‖(otfsPathMatrix N M (ℓ p u.1 u.2.1) (ν p u.1 u.2.1))ᴴ r u.2.2‖ ^ 2 *
        γ p u.1 u.2.1 := by
    rintro ⟨q, i, r'⟩
    have hpt : ∀ ω, ‖term ⟨q, i, r'⟩ ω‖ ^ 2 =
        (η p q * ‖(otfsPathMatrix N M (ℓ p q i) (ν p q i))ᴴ r r'‖ ^ 2) *
          ‖h_hat p q i ω * (s_real q r' ω : ℂ)‖ ^ 2 := fun ω ↦ by
      dsimp only [term, c]
      rw [mul_assoc, norm_sq_sqrt_mul (hη q), norm_mul, mul_pow, norm_mul, mul_pow,
        norm_mul, mul_pow, norm_star]; ring
    simp_rw [hpt, integral_const_mul]
    have hind : (h_hat p q i) ⟂ᵢ[P] (fun ω ↦ (s_real q r' ω : ℂ)) :=
      hsub.indepFun (i := Sum.inl ⟨q, i⟩) (j := Sum.inr (q, r')) (by simp)
    rw [integral_norm_sq_mul_of_indepFun hind (hh_hat q i).aemeasurable
        (aemeasurable_ofReal_of_hasLaw_stdGaussianReal (hs q r')),
      integral_norm_sq_of_hasLaw_complexNormal (hh_hat q i) (hγ q i),
      integral_norm_sq_ofReal_of_hasLaw_stdGaussianReal (hs q r'), mul_one]
  rw [Finset.sum_congr rfl fun u _ ↦ hdiag u, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpull : (∑ r' : Fin (N * M),
        η p q * ‖(otfsPathMatrix N M (ℓ p q i) (ν p q i))ᴴ r r'‖ ^ 2 * γ p q i) =
      (η p q * γ p q i) *
        ∑ r' : Fin (N * M), ‖(otfsPathMatrix N M (ℓ p q i) (ν p q i))ᴴ r r'‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ ↦ by ring
  rw [hpull, sum_norm_sq_conjTranspose_otfsPathMatrix_row, mul_one]

/-- Exact probabilistic downlink transmit power of access point $p$ (Lemma 4):
$\mathbb{E}\bigl[\|\mathbf{x}_{d,p}\|^2\bigr] = (NM)\rho_d \sum_{q=1}^{K_u}\sum_{i=1}^{L_{pq}}
\eta_{pq}\gamma_{pq,i}$. -/
theorem integral_sum_norm_sq_downlinkTransmitVec {N M M_a K_u : ℕ} [NeZero N]
    {L : Fin M_a → Fin K_u → ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ρ_d : ℝ) (hρ : 0 ≤ ρ_d) (η : Fin M_a → Fin K_u → ℝ) (p : Fin M_a)
    (hη : ∀ q, 0 ≤ η p q) (γ : ∀ p' q, Fin (L p' q) → ℝ) (hγ : ∀ q i, 0 ≤ γ p q i)
    (ℓ : ∀ p' q, Fin (L p' q) → ℕ) (ν : ∀ p' q, Fin (L p' q) → ℝ)
    (h_hat ε : ∀ p' q, Fin (L p' q) → Ω → ℂ)
    (s_real : Fin K_u → Fin (N * M) → Ω → ℝ) (w : Fin (N * M) → Ω → ℂ)
    (hh_hat : ∀ q i, HasLaw (h_hat p q i) (complexNormalMeasure (γ p q i)) P)
    (hs : ∀ q r, HasLaw (s_real q r) (gaussianReal 0 1) P)
    (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P) :
    ∫ ω, (∑ r : Fin (N * M),
        ‖downlinkTransmitVec ρ_d (η p)
          (fun q ↦ otfsChannelMatrix N M (L p q) (fun i ↦ h_hat p q i ω) (ℓ p q) (ν p q))
          (fun q r ↦ (s_real q r ω : ℂ)) r‖ ^ 2) ∂P =
      ((N * M : ℕ) : ℝ) * ρ_d * ∑ q : Fin K_u, ∑ i : Fin (L p q), η p q * γ p q i := by
  rw [integral_finset_sum_aux Finset.univ _ fun r _ ↦
    integrable_norm_sq_of_memLp_two
      (memLp_downlinkTransmitVec_entry ρ_d η p γ ℓ ν h_hat s_real hh_hat hs r)]
  simp_rw [integral_norm_sq_downlinkTransmitVec_entry ρ_d hρ η p hη γ hγ ℓ ν h_hat ε s_real w
    hh_hat hs hindep]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Sharp per-symbol average downlink power constraint equivalence (repaired Lemma 4): for
$\rho_d > 0$ and $N, M > 0$,
$\frac{1}{NM}\mathbb{E}\bigl[\|\mathbf{x}_{d,p}\|^2\bigr] \le \rho_d \iff
\sum_{q=1}^{K_u}\sum_{i=1}^{L_{pq}} \eta_{pq}\gamma_{pq,i} \le 1$. -/
theorem perSymbolApPowerConstraint_iff_satisfiesApPowerConstraint {N M M_a K_u : ℕ}
    [NeZero N] [NeZero M] {L : Fin M_a → Fin K_u → ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    (ρ_d : ℝ) (hρ : 0 < ρ_d) (η : Fin M_a → Fin K_u → ℝ) (p : Fin M_a)
    (hη : ∀ q, 0 ≤ η p q) (γ : ∀ p' q, Fin (L p' q) → ℝ) (hγ : ∀ q i, 0 ≤ γ p q i)
    (ℓ : ∀ p' q, Fin (L p' q) → ℕ) (ν : ∀ p' q, Fin (L p' q) → ℝ)
    (h_hat ε : ∀ p' q, Fin (L p' q) → Ω → ℂ)
    (s_real : Fin K_u → Fin (N * M) → Ω → ℝ) (w : Fin (N * M) → Ω → ℂ)
    (hh_hat : ∀ q i, HasLaw (h_hat p q i) (complexNormalMeasure (γ p q i)) P)
    (hs : ∀ q r, HasLaw (s_real q r) (gaussianReal 0 1) P)
    (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P) :
    (1 / ((N * M : ℕ) : ℝ)) *
        (∫ ω, (∑ r : Fin (N * M),
          ‖downlinkTransmitVec ρ_d (η p)
            (fun q ↦ otfsChannelMatrix N M (L p q) (fun i ↦ h_hat p q i ω) (ℓ p q) (ν p q))
            (fun q r ↦ (s_real q r ω : ℂ)) r‖ ^ 2) ∂P) ≤ ρ_d ↔
      SatisfiesApPowerConstraint (L p) (η p) (γ p) := by
  have : NeZero (N * M) := NeZero.mul
  have hNM : ((N * M : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N * M))
  rw [integral_sum_norm_sq_downlinkTransmitVec ρ_d hρ.le η p hη γ hγ ℓ ν h_hat ε s_real w
    hh_hat hs hindep]
  have hsimp : (1 / ((N * M : ℕ) : ℝ)) *
        (((N * M : ℕ) : ℝ) * ρ_d * ∑ q : Fin K_u, ∑ i : Fin (L p q), η p q * γ p q i) =
      apDownlinkPower ρ_d (L p) (η p) (γ p) := by
    rw [apDownlinkPower_eq, ← mul_assoc, ← mul_assoc, one_div_mul_cancel hNM, one_mul]
  rw [hsimp]
  exact (satisfiesApPowerConstraint_iff_apDownlinkPower_le hρ (L p) (η p) (γ p)).symm

/-! ### 2. Theorem 1, Eq. (27): Coherent Desired Signal Gain $\mathbb{DS}_q$ -/

/-- Desired signal coherent beamforming gain
$\mathbb{DS}_q = \sum_{p=1}^{M_a} \sum_{i=1}^{L_{pq}} \eta_{pq}^{1/2} \gamma_{pq,i}$. -/
noncomputable def desiredSignalGain {M_a K_u : ℕ} (L : Fin M_a → Fin K_u → ℕ)
    (η : Fin M_a → Fin K_u → ℝ) (γ : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) : ℝ :=
  ∑ p : Fin M_a, ∑ i : Fin (L p q), Real.sqrt (η p q) * γ p q i

/-- Definitional formula for `desiredSignalGain`. -/
theorem desiredSignalGain_def {M_a K_u : ℕ} (L : Fin M_a → Fin K_u → ℕ)
    (η : Fin M_a → Fin K_u → ℝ) (γ : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) :
    desiredSignalGain L η γ q =
      ∑ p : Fin M_a, ∑ i : Fin (L p q), Real.sqrt (η p q) * γ p q i := by rfl

/-- Nonnegativity of `desiredSignalGain` when $\gamma_{pq,i} \ge 0$. -/
theorem desiredSignalGain_nonneg {M_a K_u : ℕ} (L : Fin M_a → Fin K_u → ℕ)
    (η : Fin M_a → Fin K_u → ℝ) (γ : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u)
    (hγ : ∀ p i, 0 ≤ γ p q i) :
    0 ≤ desiredSignalGain L η γ q :=
  Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (Real.sqrt_nonneg _) (hγ p i)

private lemma memLp_apDiagEntry {N M L_pq : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (β_pq γ_pq : Fin L_pq → ℝ) (ℓ_pq : Fin L_pq → ℕ) (ν_pq : Fin L_pq → ℝ)
    (h_pq ε_pq : Fin L_pq → Ω → ℂ) (r : Fin (N * M))
    (hh : ∀ i, HasLaw (h_pq i) (complexNormalMeasure (γ_pq i)) P)
    (hε : ∀ i, HasLaw (ε_pq i) (complexNormalMeasure (β_pq i - γ_pq i)) P) :
    MemLp (fun ω ↦
      (otfsChannelMatrix N M L_pq (fun i ↦ h_pq i ω + ε_pq i ω) ℓ_pq ν_pq *
        (otfsChannelMatrix N M L_pq (fun i ↦ h_pq i ω) ℓ_pq ν_pq)ᴴ) r r) 2 P := by
  have hpt : (fun ω ↦
        (otfsChannelMatrix N M L_pq (fun i ↦ h_pq i ω + ε_pq i ω) ℓ_pq ν_pq *
          (otfsChannelMatrix N M L_pq (fun i ↦ h_pq i ω) ℓ_pq ν_pq)ᴴ) r r) =
      fun ω ↦ ∑ i : Fin L_pq, ∑ j : Fin L_pq,
        ((otfsPathMatrix N M (ℓ_pq i) (ν_pq i) * (otfsPathMatrix N M (ℓ_pq j) (ν_pq j))ᴴ) r r) *
          ((h_pq i ω + ε_pq i ω) * star (h_pq j ω)) := by
    funext ω; rw [otfsChannelMatrix_mul_conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt]
  refine memLp_finset_sum_aux Finset.univ _ fun i _ ↦
    memLp_finset_sum_aux Finset.univ _ fun j _ ↦ ?_
  exact MemLp.const_mul (memLp_mul_two_of_four
    ((memLp_of_hasLaw_complexNormal (hh i) 4 (by norm_num)).add
      (memLp_of_hasLaw_complexNormal (hε i) 4 (by norm_num)))
    (memLp_star (memLp_of_hasLaw_complexNormal (hh j) 4 (by norm_num)))) _

private lemma integral_apDiagEntry {N M L_pq : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (β_pq γ_pq : Fin L_pq → ℝ) (ℓ_pq : Fin L_pq → ℕ) (ν_pq : Fin L_pq → ℝ)
    (h_pq ε_pq : Fin L_pq → Ω → ℂ) (r : Fin (N * M)) (hγ : ∀ i, 0 ≤ γ_pq i)
    (hh : ∀ i, HasLaw (h_pq i) (complexNormalMeasure (γ_pq i)) P)
    (hε : ∀ i, HasLaw (ε_pq i) (complexNormalMeasure (β_pq i - γ_pq i)) P)
    (hindep : iIndepFun (Sum.elim h_pq ε_pq) P) :
    ∫ ω, (otfsChannelMatrix N M L_pq (fun i ↦ h_pq i ω + ε_pq i ω) ℓ_pq ν_pq *
        (otfsChannelMatrix N M L_pq (fun i ↦ h_pq i ω) ℓ_pq ν_pq)ᴴ) r r ∂P =
      ∑ i : Fin L_pq, (γ_pq i : ℂ) := by
  simp_rw [otfsChannelMatrix_mul_conjTranspose_apply]
  have hint_ij : ∀ i j : Fin L_pq,
      Integrable (fun ω ↦ (h_pq i ω + ε_pq i ω) * star (h_pq j ω) *
        (otfsPathMatrix N M (ℓ_pq i) (ν_pq i) * (otfsPathMatrix N M (ℓ_pq j) (ν_pq j))ᴴ) r r) P :=
    fun i j ↦ (integrable_mul_conj_of_memLp_two
      ((memLp_of_hasLaw_complexNormal (hh i) 2 (by norm_num)).add
        (memLp_of_hasLaw_complexNormal (hε i) 2 (by norm_num)))
      (memLp_of_hasLaw_complexNormal (hh j) 2 (by norm_num))).mul_const _
  rw [integral_finset_sum_aux Finset.univ _ fun i _ ↦
    integrable_finset_sum_aux Finset.univ _ fun j _ ↦ hint_ij i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finset_sum_aux Finset.univ _ fun j _ ↦ hint_ij i j]
  have hterm : ∀ j : Fin L_pq,
      (∫ ω, (h_pq i ω + ε_pq i ω) * star (h_pq j ω) *
        (otfsPathMatrix N M (ℓ_pq i) (ν_pq i) * (otfsPathMatrix N M (ℓ_pq j) (ν_pq j))ᴴ) r r ∂P) =
        if j = i then (γ_pq i : ℂ) else 0 := by
    intro j
    rw [integral_mul_const]
    have hsplit : ∀ ω, (h_pq i ω + ε_pq i ω) * star (h_pq j ω) =
        h_pq i ω * star (h_pq j ω) + ε_pq i ω * star (h_pq j ω) := fun ω ↦ by ring
    simp_rw [hsplit]
    rw [integral_add
      (integrable_mul_conj_of_memLp_two (memLp_of_hasLaw_complexNormal (hh i) 2 (by norm_num))
        (memLp_of_hasLaw_complexNormal (hh j) 2 (by norm_num)))
      (integrable_mul_conj_of_memLp_two (memLp_of_hasLaw_complexNormal (hε i) 2 (by norm_num))
        (memLp_of_hasLaw_complexNormal (hh j) 2 (by norm_num)))]
    have hε_zero : ∫ ω, ε_pq i ω * star (h_pq j ω) ∂P = 0 :=
      integral_mul_conj_eq_zero_of_indepFun
        (hindep.indepFun (i := Sum.inr i) (j := Sum.inl j) (by simp))
        (hε i).aemeasurable.aestronglyMeasurable (hh j).aemeasurable.aestronglyMeasurable
        (Or.inl (integral_eq_zero_of_hasLaw_complexNormal (hε i)))
    rw [hε_zero, add_zero]
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        integral_mul_conj_of_hasLaw_complexNormal (hh j) (hγ j),
        otfsPathMatrix_mul_conjTranspose, Matrix.one_apply_eq, mul_one]
    · have hh_zero : ∫ ω, h_pq i ω * star (h_pq j ω) ∂P = 0 :=
        integral_mul_conj_eq_zero_of_indepFun
          (hindep.indepFun (i := Sum.inl i) (j := Sum.inl j) (by simp [Ne.symm hji]))
          (hh i).aemeasurable.aestronglyMeasurable (hh j).aemeasurable.aestronglyMeasurable
          (Or.inl (integral_eq_zero_of_hasLaw_complexNormal (hh i)))
      rw [ite_eq_right_iff.mpr (fun h ↦ (hji h).elim), hh_zero, zero_mul]
  simp_rw [hterm]; simp

/-- Exact Bochner-integral computation of the coherent desired-signal beamforming gain:
$\mathbb{E}\bigl[\sum_{p=1}^{M_a} \eta_{pq}^{1/2}
[\mathbf{H}_{pq}\hat{\mathbf{H}}_{pq}^\dagger]_{(r,r)}\bigr] = \mathbb{DS}_q$. -/
theorem integral_effectiveBeamformingGain_eq_desiredSignalGain {N M M_a K_u : ℕ} [NeZero N]
    {L : Fin M_a → Fin K_u → ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (η : Fin M_a → Fin K_u → ℝ) (β γ : ∀ p q, Fin (L p q) → ℝ)
    (ℓ : ∀ p q, Fin (L p q) → ℕ) (ν : ∀ p q, Fin (L p q) → ℝ)
    (h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ)
    (s_real : Fin K_u → Fin (N * M) → Ω → ℝ) (w : Fin (N * M) → Ω → ℂ)
    (q : Fin K_u) (r : Fin (N * M))
    (hγ_nonneg : ∀ p i, 0 ≤ γ p q i)
    (hh_hat : ∀ p i, HasLaw (h_hat p q i) (complexNormalMeasure (γ p q i)) P)
    (hε : ∀ p i, HasLaw (ε p q i) (complexNormalMeasure (β p q i - γ p q i)) P)
    (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P) :
    ∫ ω, effectiveBeamformingGain η
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q')) q r ∂P =
      (desiredSignalGain L η γ q : ℂ) := by
  simp_rw [effectiveBeamformingGain_def]
  rw [integral_finset_sum_aux Finset.univ _ fun p _ ↦
    (memLp_one_iff_integrable.mp
      ((memLp_apDiagEntry (β p q) (γ p q) (ℓ p q) (ν p q) (h_hat p q) (ε p q) r
        (hh_hat p) (hε p)).mono_exponent one_le_two)).const_mul _]
  rw [desiredSignalGain_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_const_mul,
    integral_apDiagEntry (β p q) (γ p q) (ℓ p q) (ν p q) (h_hat p q) (ε p q) r
      (hγ_nonneg p) (hh_hat p) (hε p) (iIndepFun_apPair hindep p q),
    Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl

/-! ### 3. Theorem 1, Eqs. (28)–(32): Fourth-Order Moment $\mathbb{V}_1$ and
$\mathbb{E}[|\mathbb{BU}_q|^2]$ -/

/-- Unreduced expansion of the fourth-order precoding moment $\mathbb{V}_1$. -/
noncomputable def precodingMomentV1Raw {N M L_pq : ℕ} (β_pq γ_pq : Fin L_pq → ℝ)
    (ℓ_pq : Fin L_pq → ℕ) (ν_pq : Fin L_pq → ℝ) (r : Fin (N * M)) : ℝ :=
  (∑ i : Fin L_pq, ((β_pq i - γ_pq i) * γ_pq i + 2 * γ_pq i ^ 2)) +
    (∑ i : Fin L_pq, ∑ j ∈ Finset.univ.erase i, γ_pq i * γ_pq j) +
    (∑ i : Fin L_pq, ∑ j ∈ Finset.univ.erase i,
      otfsChi N M (ℓ_pq i) (ℓ_pq j) (ν_pq i) (ν_pq j) r *
        ((β_pq i - γ_pq i) + γ_pq i) * γ_pq j)

/-- Definitional formula for `precodingMomentV1Raw`. -/
theorem precodingMomentV1Raw_def {N M L_pq : ℕ} (β_pq γ_pq : Fin L_pq → ℝ)
    (ℓ_pq : Fin L_pq → ℕ) (ν_pq : Fin L_pq → ℝ) (r : Fin (N * M)) :
    precodingMomentV1Raw β_pq γ_pq ℓ_pq ν_pq r =
      (∑ i : Fin L_pq, ((β_pq i - γ_pq i) * γ_pq i + 2 * γ_pq i ^ 2)) +
        (∑ i : Fin L_pq, ∑ j ∈ Finset.univ.erase i, γ_pq i * γ_pq j) +
        (∑ i : Fin L_pq, ∑ j ∈ Finset.univ.erase i,
          otfsChi N M (ℓ_pq i) (ℓ_pq j) (ν_pq i) (ν_pq j) r *
            ((β_pq i - γ_pq i) + γ_pq i) * γ_pq j) := by rfl

/-- Reduced fourth-order precoding moment $\mathbb{V}_1$. -/
noncomputable def precodingMomentV1 {N M L_pq : ℕ} (β_pq γ_pq : Fin L_pq → ℝ)
    (ℓ_pq : Fin L_pq → ℕ) (ν_pq : Fin L_pq → ℝ) (r : Fin (N * M)) : ℝ :=
  (∑ i : Fin L_pq, (γ_pq i * (β_pq i - γ_pq i) + 2 * γ_pq i ^ 2)) +
    ∑ i : Fin L_pq, ∑ j ∈ Finset.univ.erase i,
      (γ_pq i * γ_pq j + otfsChi N M (ℓ_pq i) (ℓ_pq j) (ν_pq i) (ν_pq j) r * β_pq i * γ_pq j)

/-- Definitional formula for `precodingMomentV1`. -/
theorem precodingMomentV1_def {N M L_pq : ℕ} (β_pq γ_pq : Fin L_pq → ℝ)
    (ℓ_pq : Fin L_pq → ℕ) (ν_pq : Fin L_pq → ℝ) (r : Fin (N * M)) :
    precodingMomentV1 β_pq γ_pq ℓ_pq ν_pq r =
      (∑ i : Fin L_pq, (γ_pq i * (β_pq i - γ_pq i) + 2 * γ_pq i ^ 2)) +
        ∑ i : Fin L_pq, ∑ j ∈ Finset.univ.erase i,
          (γ_pq i * γ_pq j +
            otfsChi N M (ℓ_pq i) (ℓ_pq j) (ν_pq i) (ν_pq j) r * β_pq i * γ_pq j) := by rfl

/-- Algebraic reduction from `precodingMomentV1Raw` to `precodingMomentV1`. -/
theorem precodingMomentV1Raw_eq_precodingMomentV1 {N M L_pq : ℕ} (β_pq γ_pq : Fin L_pq → ℝ)
    (ℓ_pq : Fin L_pq → ℕ) (ν_pq : Fin L_pq → ℝ) (r : Fin (N * M)) :
    precodingMomentV1Raw β_pq γ_pq ℓ_pq ν_pq r = precodingMomentV1 β_pq γ_pq ℓ_pq ν_pq r := by
  rw [precodingMomentV1Raw_def, precodingMomentV1_def, add_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Key variance identity:
$\mathbb{V}_1 - \bigl(\sum_{i=1}^{L_{pq}} \gamma_{pq,i}\bigr)^2 =
\sum_{i=1}^{L_{pq}} \beta_{pq,i} \bigl(\gamma_{pq,i} +
\sum_{j \neq i} \chi_{pq,ij}(r) \gamma_{pq,j}\bigr)$. -/
theorem precodingMomentV1_sub_sq_sum {N M L_pq : ℕ} (β_pq γ_pq : Fin L_pq → ℝ)
    (ℓ_pq : Fin L_pq → ℕ) (ν_pq : Fin L_pq → ℝ) (r : Fin (N * M)) :
    precodingMomentV1 β_pq γ_pq ℓ_pq ν_pq r - (∑ i : Fin L_pq, γ_pq i) ^ 2 =
      ∑ i : Fin L_pq, β_pq i *
        (γ_pq i + ∑ j ∈ Finset.univ.erase i,
          otfsChi N M (ℓ_pq i) (ℓ_pq j) (ν_pq i) (ν_pq j) r * γ_pq j) := by
  have hsq : (∑ i : Fin L_pq, γ_pq i) ^ 2 =
      (∑ i : Fin L_pq, γ_pq i ^ 2) +
        ∑ i : Fin L_pq, ∑ j ∈ Finset.univ.erase i, γ_pq i * γ_pq j := by
    rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ γ_pq i * γ_pq j) (Finset.mem_univ i), sq]
  have h1 : (∑ i : Fin L_pq, (γ_pq i * (β_pq i - γ_pq i) + 2 * γ_pq i ^ 2)) -
        (∑ i : Fin L_pq, γ_pq i ^ 2) =
      ∑ i : Fin L_pq, β_pq i * γ_pq i := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (∑ i : Fin L_pq, ∑ j ∈ Finset.univ.erase i,
          (γ_pq i * γ_pq j +
            otfsChi N M (ℓ_pq i) (ℓ_pq j) (ν_pq i) (ν_pq j) r * β_pq i * γ_pq j)) -
        (∑ i : Fin L_pq, ∑ j ∈ Finset.univ.erase i, γ_pq i * γ_pq j) =
      ∑ i : Fin L_pq, β_pq i * ∑ j ∈ Finset.univ.erase i,
        otfsChi N M (ℓ_pq i) (ℓ_pq j) (ν_pq i) (ν_pq j) r * γ_pq j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h3 : (∑ i : Fin L_pq, β_pq i * γ_pq i) +
        (∑ i : Fin L_pq, β_pq i * ∑ j ∈ Finset.univ.erase i,
          otfsChi N M (ℓ_pq i) (ℓ_pq j) (ν_pq i) (ν_pq j) r * γ_pq j) =
      ∑ i : Fin L_pq, β_pq i * (γ_pq i + ∑ j ∈ Finset.univ.erase i,
        otfsChi N M (ℓ_pq i) (ℓ_pq j) (ν_pq i) (ν_pq j) r * γ_pq j) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [precodingMomentV1_def, hsq, ← h3, ← h1, ← h2]
  ring

/-- Beamforming gain uncertainty variance $\mathbb{E}[|\mathbb{BU}_q|^2]$. -/
noncomputable def beamformingUncertaintyVar (N M : ℕ) {M_a K_u : ℕ}
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ) (ν : ∀ p q, Fin (L p q) → ℝ)
    (q : Fin K_u) (r : Fin (N * M)) : ℝ :=
  ∑ p : Fin M_a, η p q * ∑ i : Fin (L p q), β p q i *
    (γ p q i + ∑ j ∈ Finset.univ.erase i,
      otfsChi N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r * γ p q j)

/-- Definitional formula for `beamformingUncertaintyVar`. -/
theorem beamformingUncertaintyVar_def (N M : ℕ) {M_a K_u : ℕ}
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ) (ν : ∀ p q, Fin (L p q) → ℝ)
    (q : Fin K_u) (r : Fin (N * M)) :
    beamformingUncertaintyVar N M L η β γ ℓ ν q r =
      ∑ p : Fin M_a, η p q * ∑ i : Fin (L p q), β p q i *
        (γ p q i + ∑ j ∈ Finset.univ.erase i,
          otfsChi N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r * γ p q j) := by rfl

/-- Summing $\eta_{pq}(\mathbb{V}_1 - (\sum_i \gamma_{pq,i})^2)$ across access points yields
`beamformingUncertaintyVar`. -/
theorem sum_precodingMomentV1_sub_sq_eq_beamformingUncertaintyVar (N M : ℕ) {M_a K_u : ℕ}
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ) (ν : ∀ p q, Fin (L p q) → ℝ)
    (q : Fin K_u) (r : Fin (N * M)) :
    (∑ p : Fin M_a, η p q *
        (precodingMomentV1 (β p q) (γ p q) (ℓ p q) (ν p q) r - (∑ i : Fin (L p q), γ p q i) ^ 2)) =
      beamformingUncertaintyVar N M L η β γ ℓ ν q r := by
  rw [beamformingUncertaintyVar_def]
  refine Finset.sum_congr rfl fun p _ ↦ by rw [precodingMomentV1_sub_sq_sum]

/-- Since $\chi_{pq,ii}(r) = 1$, the inner sum in `beamformingUncertaintyVar` equals the full sum
$\sum_{j=1}^{L_{pq}} \chi_{pq,ij}(r)\gamma_{pq,j}$. -/
theorem beamformingUncertaintyVar_eq_sum_otfsChi (N M : ℕ) [NeZero N] {M_a K_u : ℕ}
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ) (ν : ∀ p q, Fin (L p q) → ℝ)
    (q : Fin K_u) (r : Fin (N * M)) :
    beamformingUncertaintyVar N M L η β γ ℓ ν q r =
      ∑ p : Fin M_a, η p q * ∑ i : Fin (L p q), β p q i *
        ∑ j : Fin (L p q), otfsChi N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r * γ p q j := by
  rw [beamformingUncertaintyVar_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [← Finset.add_sum_erase Finset.univ
    (fun j ↦ otfsChi N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r * γ p q j)
    (Finset.mem_univ i), otfsChi_self_eq_one, one_mul]

private lemma integral_norm_sq_selfHatSum {L_pq : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (γ_pq : Fin L_pq → ℝ) (h_pq ε_pq : Fin L_pq → Ω → ℂ) (hγ : ∀ i, 0 ≤ γ_pq i)
    (hh : ∀ i, HasLaw (h_pq i) (complexNormalMeasure (γ_pq i)) P)
    (hindep : iIndepFun (Sum.elim h_pq ε_pq) P) :
    ∫ ω, ‖∑ i : Fin L_pq, h_pq i ω * star (h_pq i ω)‖ ^ 2 ∂P =
      (∑ i : Fin L_pq, 2 * γ_pq i ^ 2) +
        ∑ i : Fin L_pq, ∑ j ∈ Finset.univ.erase i, γ_pq i * γ_pq j := by
  have hsq : ∀ ω, ‖∑ i : Fin L_pq, h_pq i ω * star (h_pq i ω)‖ ^ 2 =
      ∑ i : Fin L_pq, ∑ j : Fin L_pq, ‖h_pq i ω‖ ^ 2 * ‖h_pq j ω‖ ^ 2 := fun ω ↦ by
    have hinner : (∑ i : Fin L_pq, h_pq i ω * star (h_pq i ω)) =
        ((∑ i : Fin L_pq, ‖h_pq i ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hinner, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hsq]
  have hmem : ∀ k : Fin L_pq, MemLp (fun ω ↦ ‖h_pq k ω‖ ^ 2) 2 P := fun k ↦ by
    have h4 := memLp_of_hasLaw_complexNormal (hh k) 4 (by norm_num)
    have heq : (fun ω ↦ ‖h_pq k ω‖ ^ 2) = fun ω ↦ Complex.re (h_pq k ω * star (h_pq k ω)) := by
      funext ω
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [heq]; exact Complex.reCLM.comp_memLp' (memLp_mul_two_of_four h4 (memLp_star h4))
  have hint : ∀ i j : Fin L_pq, Integrable (fun ω ↦ ‖h_pq i ω‖ ^ 2 * ‖h_pq j ω‖ ^ 2) P :=
    fun i j ↦ (hmem i).integrable_mul (hmem j)
  rw [integral_finset_sum_aux Finset.univ _ fun i _ ↦
    integrable_finset_sum_aux Finset.univ _ fun j _ ↦ hint i j, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finset_sum_aux Finset.univ _ fun j _ ↦ hint i j,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ ∫ ω, ‖h_pq i ω‖ ^ 2 * ‖h_pq j ω‖ ^ 2 ∂P)
      (Finset.mem_univ i)]
  congr 1
  · have h4 : ∀ ω, ‖h_pq i ω‖ ^ 2 * ‖h_pq i ω‖ ^ 2 = ‖h_pq i ω‖ ^ 4 := fun ω ↦ by ring
    simp_rw [h4]; exact integral_norm_pow_four_of_hasLaw_complexNormal (hh i) (hγ i)
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hind : h_pq i ⟂ᵢ[P] h_pq j :=
      hindep.indepFun (i := Sum.inl i) (j := Sum.inl j) (by simp [hij])
    have hmul := integral_norm_sq_mul_of_indepFun hind (hh i).aemeasurable (hh j).aemeasurable
    simp_rw [norm_mul, mul_pow] at hmul
    rw [hmul, integral_norm_sq_of_hasLaw_complexNormal (hh i) (hγ i),
      integral_norm_sq_of_hasLaw_complexNormal (hh j) (hγ j)]

private lemma integral_norm_sq_selfErrSum {L_pq : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (β_pq γ_pq : Fin L_pq → ℝ) (h_pq ε_pq : Fin L_pq → Ω → ℂ)
    (hγ : ∀ i, 0 ≤ γ_pq i) (hγ_le : ∀ i, γ_pq i ≤ β_pq i)
    (hh : ∀ i, HasLaw (h_pq i) (complexNormalMeasure (γ_pq i)) P)
    (hε : ∀ i, HasLaw (ε_pq i) (complexNormalMeasure (β_pq i - γ_pq i)) P)
    (hindep : iIndepFun (Sum.elim h_pq ε_pq) P) :
    ∫ ω, ‖∑ i : Fin L_pq, ε_pq i ω * star (h_pq i ω)‖ ^ 2 ∂P =
      ∑ i : Fin L_pq, (β_pq i - γ_pq i) * γ_pq i := by
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin L_pq)),
      MemLp (fun ω ↦ ε_pq i ω * star (h_pq i ω)) 2 P := fun i _ ↦
    memLp_mul_two_of_four (memLp_of_hasLaw_complexNormal (hε i) 4 (by norm_num))
      (memLp_star (memLp_of_hasLaw_complexNormal (hh i) 4 (by norm_num)))
  have horth : ∀ i ∈ (Finset.univ : Finset (Fin L_pq)), ∀ j ∈ (Finset.univ : Finset (Fin L_pq)),
      i ≠ j → ∫ ω, (ε_pq i ω * star (h_pq i ω)) * star (ε_pq j ω * star (h_pq j ω)) ∂P = 0 := by
    intro i _ j _ hij
    have hrew : ∀ ω, (ε_pq i ω * star (h_pq i ω)) * star (ε_pq j ω * star (h_pq j ω)) =
        id (ε_pq i ω) * (star (h_pq i ω) * star (ε_pq j ω) * h_pq j ω) := fun ω ↦ by
      rw [star_mul, star_star, id_eq]; ring
    simp_rw [hrew]
    exact integral_mul_prod3_eq_zero hindep (a := Sum.inr i) (b₁ := Sum.inl i) (b₂ := Sum.inr j)
      (b₃ := Sum.inl j) (by simp) (by simp [hij]) (by simp) (hε i).aemeasurable (hh i).aemeasurable
      (hε j).aemeasurable (hh j).aemeasurable measurable_id continuous_star.measurable
      continuous_star.measurable measurable_id (integral_eq_zero_of_hasLaw_complexNormal (hε i))
  rw [integral_norm_sq_sum_eq_sum_norm_sq_of_orthog Finset.univ _ hmem horth]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hind : ε_pq i ⟂ᵢ[P] (fun ω ↦ star (h_pq i ω)) :=
    (hindep.indepFun (i := Sum.inr i) (j := Sum.inl i) (by simp)).comp
      measurable_id continuous_star.measurable
  rw [integral_norm_sq_mul_of_indepFun hind (hε i).aemeasurable
      (continuous_star.measurable.comp_aemeasurable (hh i).aemeasurable)]
  simp_rw [norm_star]
  rw [integral_norm_sq_of_hasLaw_complexNormal (hε i) (sub_nonneg.mpr (hγ_le i)),
    integral_norm_sq_of_hasLaw_complexNormal (hh i) (hγ i)]

private lemma integral_norm_sq_offDiagHatSum {N M L_pq : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (γ_pq : Fin L_pq → ℝ) (ℓ_pq : Fin L_pq → ℕ)
    (ν_pq : Fin L_pq → ℝ) (h_pq ε_pq : Fin L_pq → Ω → ℂ) (r : Fin (N * M)) (hγ : ∀ i, 0 ≤ γ_pq i)
    (hh : ∀ i, HasLaw (h_pq i) (complexNormalMeasure (γ_pq i)) P)
    (hindep : iIndepFun (Sum.elim h_pq ε_pq) P) :
    ∫ ω, ‖∑ ij ∈ (Finset.univ.filter fun p : Fin L_pq × Fin L_pq ↦ p.1 ≠ p.2),
        (otfsPathMatrix N M (ℓ_pq ij.1) (ν_pq ij.1) *
          (otfsPathMatrix N M (ℓ_pq ij.2) (ν_pq ij.2))ᴴ) r r *
          (h_pq ij.1 ω * star (h_pq ij.2 ω))‖ ^ 2 ∂P =
      ∑ i : Fin L_pq, ∑ j ∈ Finset.univ.erase i,
        otfsChi N M (ℓ_pq i) (ℓ_pq j) (ν_pq i) (ν_pq j) r * γ_pq i * γ_pq j := by
  classical
  let S : Finset (Fin L_pq × Fin L_pq) := Finset.univ.filter fun ij ↦ ij.1 ≠ ij.2
  let c : Fin L_pq × Fin L_pq → ℂ := fun ij ↦
    (otfsPathMatrix N M (ℓ_pq ij.1) (ν_pq ij.1) *
      (otfsPathMatrix N M (ℓ_pq ij.2) (ν_pq ij.2))ᴴ) r r
  let term : Fin L_pq × Fin L_pq → Ω → ℂ := fun ij ω ↦ c ij * (h_pq ij.1 ω * star (h_pq ij.2 ω))
  have hmem : ∀ ij ∈ S, MemLp (term ij) 2 P := fun ij _ ↦
    MemLp.const_mul (memLp_mul_two_of_four (memLp_of_hasLaw_complexNormal (hh ij.1) 4 (by norm_num))
      (memLp_star (memLp_of_hasLaw_complexNormal (hh ij.2) 4 (by norm_num)))) (c ij)
  have horth : ∀ ij₁ ∈ S, ∀ ij₂ ∈ S, ij₁ ≠ ij₂ →
      ∫ ω, term ij₁ ω * star (term ij₂ ω) ∂P = 0 := by
    rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ _ hne
    have h1' : i₁ ≠ j₁ := (Finset.mem_filter.mp h1).2
    have hfac : ∀ ω, term (i₁, j₁) ω * star (term (i₂, j₂) ω) =
        (c (i₁, j₁) * star (c (i₂, j₂))) *
          (h_pq i₁ ω * star (h_pq j₁ ω) * star (h_pq i₂ ω) * h_pq j₂ ω) := fun ω ↦ by
      dsimp only [term]; rw [star_mul, star_mul, star_star]; ring
    simp_rw [hfac, integral_const_mul]
    suffices hzero : ∫ ω, h_pq i₁ ω * star (h_pq j₁ ω) * star (h_pq i₂ ω) * h_pq j₂ ω ∂P = 0 by
      rw [hzero, mul_zero]
    by_cases hi1 : i₁ ≠ i₂ ∧ i₁ ≠ j₂
    · have hrew : ∀ ω, h_pq i₁ ω * star (h_pq j₁ ω) * star (h_pq i₂ ω) * h_pq j₂ ω =
          id (h_pq i₁ ω) * (star (h_pq j₁ ω) * star (h_pq i₂ ω) * h_pq j₂ ω) := fun ω ↦ by
        rw [id_eq]; ring
      simp_rw [hrew]
      exact integral_mul_prod3_eq_zero hindep (a := Sum.inl i₁) (b₁ := Sum.inl j₁)
        (b₂ := Sum.inl i₂) (b₃ := Sum.inl j₂) (by simp [h1']) (by simp [hi1.1]) (by simp [hi1.2])
        (hh i₁).aemeasurable (hh j₁).aemeasurable (hh i₂).aemeasurable (hh j₂).aemeasurable
        measurable_id continuous_star.measurable continuous_star.measurable measurable_id
        (integral_eq_zero_of_hasLaw_complexNormal (hh i₁))
    · by_cases hj1 : j₁ ≠ i₂ ∧ j₁ ≠ j₂
      · have hrew : ∀ ω, h_pq i₁ ω * star (h_pq j₁ ω) * star (h_pq i₂ ω) * h_pq j₂ ω =
            star (h_pq j₁ ω) * (h_pq i₁ ω * star (h_pq i₂ ω) * h_pq j₂ ω) := fun ω ↦ by ring
        simp_rw [hrew]
        exact integral_mul_prod3_eq_zero hindep (a := Sum.inl j₁) (b₁ := Sum.inl i₁)
          (b₂ := Sum.inl i₂) (b₃ := Sum.inl j₂) (by simp [h1'.symm]) (by simp [hj1.1])
          (by simp [hj1.2]) (hh j₁).aemeasurable (hh i₁).aemeasurable (hh i₂).aemeasurable
          (hh j₂).aemeasurable continuous_star.measurable measurable_id continuous_star.measurable
          measurable_id (integral_star_eq_zero_of_hasLaw_complexNormal (hh j₁))
      · have hswap : i₁ = j₂ ∧ j₁ = i₂ := by
          rcases not_and_or.mp hi1 with h1a | h1b <;> rcases not_and_or.mp hj1 with h2a | h2b
          · rw [not_ne_iff] at h1a h2a; exact (h1' (h1a.trans h2a.symm)).elim
          · rw [not_ne_iff] at h1a h2b; exact (hne (Prod.ext h1a h2b)).elim
          · rw [not_ne_iff] at h1b h2a; exact ⟨h1b, h2a⟩
          · rw [not_ne_iff] at h1b h2b; exact (h1' (h1b.trans h2b.symm)).elim
        rcases hswap with ⟨rfl, rfl⟩
        have hrew : ∀ ω, h_pq i₁ ω * star (h_pq j₁ ω) * star (h_pq j₁ ω) * h_pq i₁ ω =
            (h_pq i₁ ω * h_pq i₁ ω) * (star (h_pq j₁ ω) * star (h_pq j₁ ω)) := fun ω ↦ by ring
        simp_rw [hrew]
        have hf1 : Measurable (fun z : ℂ ↦ z * z) := (continuous_id.mul continuous_id).measurable
        have hf2 : Measurable (fun z : ℂ ↦ star z * star z) :=
          (continuous_star.mul continuous_star).measurable
        have hind : (fun ω ↦ h_pq i₁ ω * h_pq i₁ ω) ⟂ᵢ[P]
            (fun ω ↦ star (h_pq j₁ ω) * star (h_pq j₁ ω)) :=
          (hindep.indepFun (i := Sum.inl i₁) (j := Sum.inl j₁) (by simp [h1'])).comp hf1 hf2
        rw [hind.integral_fun_mul_eq_mul_integral
            (hf1.comp_aemeasurable (hh i₁).aemeasurable).aestronglyMeasurable
            (hf2.comp_aemeasurable (hh j₁).aemeasurable).aestronglyMeasurable,
          integral_sq_eq_zero_of_hasLaw_complexNormal (hh i₁) (hγ i₁), zero_mul]
  rw [integral_norm_sq_sum_eq_sum_norm_sq_of_orthog S term hmem horth, sum_offDiag_eq_sum_filter]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rcases ij with ⟨i, j⟩
  have hne_ij : i ≠ j := (Finset.mem_filter.mp hij).2
  have hpt : ∀ ω, ‖term (i, j) ω‖ ^ 2 =
      otfsChi N M (ℓ_pq i) (ℓ_pq j) (ν_pq i) (ν_pq j) r * ‖h_pq i ω * star (h_pq j ω)‖ ^ 2 :=
    fun ω ↦ by dsimp only [term, c]; rw [norm_mul, mul_pow, otfsChi_def]
  simp_rw [hpt, integral_const_mul]
  have hind : h_pq i ⟂ᵢ[P] (fun ω ↦ star (h_pq j ω)) :=
    (hindep.indepFun (i := Sum.inl i) (j := Sum.inl j) (by simp [hne_ij])).comp
      measurable_id continuous_star.measurable
  rw [integral_norm_sq_mul_of_indepFun hind (hh i).aemeasurable
      (continuous_star.measurable.comp_aemeasurable (hh j).aemeasurable)]
  simp_rw [norm_star]
  rw [integral_norm_sq_of_hasLaw_complexNormal (hh i) (hγ i),
    integral_norm_sq_of_hasLaw_complexNormal (hh j) (hγ j), mul_assoc]

private lemma integral_norm_sq_offDiagErrSum {N M L_pq : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (β_pq γ_pq : Fin L_pq → ℝ) (ℓ_pq : Fin L_pq → ℕ)
    (ν_pq : Fin L_pq → ℝ) (h_pq ε_pq : Fin L_pq → Ω → ℂ) (r : Fin (N * M))
    (hγ : ∀ i, 0 ≤ γ_pq i) (hγ_le : ∀ i, γ_pq i ≤ β_pq i)
    (hh : ∀ i, HasLaw (h_pq i) (complexNormalMeasure (γ_pq i)) P)
    (hε : ∀ i, HasLaw (ε_pq i) (complexNormalMeasure (β_pq i - γ_pq i)) P)
    (hindep : iIndepFun (Sum.elim h_pq ε_pq) P) :
    ∫ ω, ‖∑ ij ∈ (Finset.univ.filter fun p : Fin L_pq × Fin L_pq ↦ p.1 ≠ p.2),
        (otfsPathMatrix N M (ℓ_pq ij.1) (ν_pq ij.1) *
          (otfsPathMatrix N M (ℓ_pq ij.2) (ν_pq ij.2))ᴴ) r r *
          (ε_pq ij.1 ω * star (h_pq ij.2 ω))‖ ^ 2 ∂P =
      ∑ i : Fin L_pq, ∑ j ∈ Finset.univ.erase i,
        otfsChi N M (ℓ_pq i) (ℓ_pq j) (ν_pq i) (ν_pq j) r * (β_pq i - γ_pq i) * γ_pq j := by
  classical
  let S : Finset (Fin L_pq × Fin L_pq) := Finset.univ.filter fun ij ↦ ij.1 ≠ ij.2
  let c : Fin L_pq × Fin L_pq → ℂ := fun ij ↦
    (otfsPathMatrix N M (ℓ_pq ij.1) (ν_pq ij.1) *
      (otfsPathMatrix N M (ℓ_pq ij.2) (ν_pq ij.2))ᴴ) r r
  let term : Fin L_pq × Fin L_pq → Ω → ℂ := fun ij ω ↦ c ij * (ε_pq ij.1 ω * star (h_pq ij.2 ω))
  have hmem : ∀ ij ∈ S, MemLp (term ij) 2 P := fun ij _ ↦
    MemLp.const_mul (memLp_mul_two_of_four (memLp_of_hasLaw_complexNormal (hε ij.1) 4 (by norm_num))
      (memLp_star (memLp_of_hasLaw_complexNormal (hh ij.2) 4 (by norm_num)))) (c ij)
  have horth : ∀ ij₁ ∈ S, ∀ ij₂ ∈ S, ij₁ ≠ ij₂ →
      ∫ ω, term ij₁ ω * star (term ij₂ ω) ∂P = 0 := by
    rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hne
    have hfac : ∀ ω, term (i₁, j₁) ω * star (term (i₂, j₂) ω) =
        (c (i₁, j₁) * star (c (i₂, j₂))) *
          (ε_pq i₁ ω * star (h_pq j₁ ω) * star (ε_pq i₂ ω) * h_pq j₂ ω) := fun ω ↦ by
      dsimp only [term]; rw [star_mul, star_mul, star_star]; ring
    simp_rw [hfac, integral_const_mul]
    suffices hzero : ∫ ω, ε_pq i₁ ω * star (h_pq j₁ ω) * star (ε_pq i₂ ω) * h_pq j₂ ω ∂P = 0 by
      rw [hzero, mul_zero]
    by_cases hi : i₁ ≠ i₂
    · have hrew : ∀ ω, ε_pq i₁ ω * star (h_pq j₁ ω) * star (ε_pq i₂ ω) * h_pq j₂ ω =
          id (ε_pq i₁ ω) * (star (h_pq j₁ ω) * star (ε_pq i₂ ω) * h_pq j₂ ω) := fun ω ↦ by
        rw [id_eq]; ring
      simp_rw [hrew]
      exact integral_mul_prod3_eq_zero hindep (a := Sum.inr i₁) (b₁ := Sum.inl j₁)
        (b₂ := Sum.inr i₂) (b₃ := Sum.inl j₂) (by simp) (by simp [hi]) (by simp)
        (hε i₁).aemeasurable (hh j₁).aemeasurable (hε i₂).aemeasurable (hh j₂).aemeasurable
        measurable_id continuous_star.measurable continuous_star.measurable measurable_id
        (integral_eq_zero_of_hasLaw_complexNormal (hε i₁))
    · rw [not_ne_iff] at hi; subst hi
      have hj : j₁ ≠ j₂ := fun hj_eq ↦ hne (Prod.ext rfl hj_eq)
      have hrew : ∀ ω, ε_pq i₁ ω * star (h_pq j₁ ω) * star (ε_pq i₁ ω) * h_pq j₂ ω =
          star (h_pq j₁ ω) * (ε_pq i₁ ω * star (ε_pq i₁ ω) * h_pq j₂ ω) := fun ω ↦ by ring
      simp_rw [hrew]
      exact integral_mul_prod3_eq_zero hindep (a := Sum.inl j₁) (b₁ := Sum.inr i₁)
        (b₂ := Sum.inr i₁) (b₃ := Sum.inl j₂) (by simp) (by simp) (by simp [hj])
        (hh j₁).aemeasurable (hε i₁).aemeasurable (hε i₁).aemeasurable (hh j₂).aemeasurable
        continuous_star.measurable measurable_id continuous_star.measurable measurable_id
        (integral_star_eq_zero_of_hasLaw_complexNormal (hh j₁))
  rw [integral_norm_sq_sum_eq_sum_norm_sq_of_orthog S term hmem horth, sum_offDiag_eq_sum_filter]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rcases ij with ⟨i, j⟩
  have hpt : ∀ ω, ‖term (i, j) ω‖ ^ 2 =
      otfsChi N M (ℓ_pq i) (ℓ_pq j) (ν_pq i) (ν_pq j) r * ‖ε_pq i ω * star (h_pq j ω)‖ ^ 2 :=
    fun ω ↦ by dsimp only [term, c]; rw [norm_mul, mul_pow, otfsChi_def]
  simp_rw [hpt, integral_const_mul]
  have hind : ε_pq i ⟂ᵢ[P] (fun ω ↦ star (h_pq j ω)) :=
    (hindep.indepFun (i := Sum.inr i) (j := Sum.inl j) (by simp)).comp
      measurable_id continuous_star.measurable
  rw [integral_norm_sq_mul_of_indepFun hind (hε i).aemeasurable
      (continuous_star.measurable.comp_aemeasurable (hh j).aemeasurable)]
  simp_rw [norm_star]
  rw [integral_norm_sq_of_hasLaw_complexNormal (hε i) (sub_nonneg.mpr (hγ_le i)),
    integral_norm_sq_of_hasLaw_complexNormal (hh j) (hγ j), mul_assoc]

private lemma integral_norm_sq_apDiagEntry {N M L_pq : ℕ} [NeZero N] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    (β_pq γ_pq : Fin L_pq → ℝ) (ℓ_pq : Fin L_pq → ℕ) (ν_pq : Fin L_pq → ℝ)
    (h_pq ε_pq : Fin L_pq → Ω → ℂ) (r : Fin (N * M))
    (hγ : ∀ i, 0 ≤ γ_pq i) (hγ_le : ∀ i, γ_pq i ≤ β_pq i)
    (hh : ∀ i, HasLaw (h_pq i) (complexNormalMeasure (γ_pq i)) P)
    (hε : ∀ i, HasLaw (ε_pq i) (complexNormalMeasure (β_pq i - γ_pq i)) P)
    (hindep : iIndepFun (Sum.elim h_pq ε_pq) P) :
    ∫ ω, ‖(otfsChannelMatrix N M L_pq (fun i ↦ h_pq i ω + ε_pq i ω) ℓ_pq ν_pq *
        (otfsChannelMatrix N M L_pq (fun i ↦ h_pq i ω) ℓ_pq ν_pq)ᴴ) r r‖ ^ 2 ∂P =
      precodingMomentV1 β_pq γ_pq ℓ_pq ν_pq r := by
  classical
  let S : Finset (Fin L_pq × Fin L_pq) := Finset.univ.filter fun ij ↦ ij.1 ≠ ij.2
  let c : Fin L_pq → Fin L_pq → ℂ := fun i j ↦
    (otfsPathMatrix N M (ℓ_pq i) (ν_pq i) * (otfsPathMatrix N M (ℓ_pq j) (ν_pq j))ᴴ) r r
  let f₁ : Fin L_pq → Ω → ℂ := fun i ω ↦ h_pq i ω * star (h_pq i ω)
  let f₂ : Fin L_pq → Ω → ℂ := fun i ω ↦ ε_pq i ω * star (h_pq i ω)
  let f₃ : Fin L_pq × Fin L_pq → Ω → ℂ :=
    fun ij ω ↦ c ij.1 ij.2 * (h_pq ij.1 ω * star (h_pq ij.2 ω))
  let f₄ : Fin L_pq × Fin L_pq → Ω → ℂ :=
    fun ij ω ↦ c ij.1 ij.2 * (ε_pq ij.1 ω * star (h_pq ij.2 ω))
  let U₁ : Ω → ℂ := fun ω ↦ ∑ i : Fin L_pq, f₁ i ω
  let U₂ : Ω → ℂ := fun ω ↦ ∑ i : Fin L_pq, f₂ i ω
  let U₃ : Ω → ℂ := fun ω ↦ ∑ ij ∈ S, f₃ ij ω
  let U₄ : Ω → ℂ := fun ω ↦ ∑ ij ∈ S, f₄ ij ω
  have hdecomp : ∀ ω,
      (otfsChannelMatrix N M L_pq (fun i ↦ h_pq i ω + ε_pq i ω) ℓ_pq ν_pq *
        (otfsChannelMatrix N M L_pq (fun i ↦ h_pq i ω) ℓ_pq ν_pq)ᴴ) r r =
      ((U₁ ω + U₂ ω) + U₃ ω) + U₄ ω := fun ω ↦ by
    rw [otfsChannelMatrix_mul_conjTranspose_diag_eq_self_add_offDiag]
    have hself : (∑ i : Fin L_pq, (h_pq i ω + ε_pq i ω) * star (h_pq i ω)) = U₁ ω + U₂ ω := by
      dsimp only [U₁, U₂, f₁, f₂]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hoff : (∑ i : Fin L_pq, ∑ j ∈ Finset.univ.erase i,
          c i j * ((h_pq i ω + ε_pq i ω) * star (h_pq j ω))) = U₃ ω + U₄ ω := by
      dsimp only [U₃, U₄]
      rw [← sum_offDiag_eq_sum_filter (fun i j ↦ f₃ (i, j) ω),
        ← sum_offDiag_eq_sum_filter (fun i j ↦ f₄ (i, j) ω), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [f₃, f₄]; ring
    dsimp only [c] at hoff; rw [hself, hoff]; ring
  simp_rw [hdecomp]
  have hf₁ : ∀ i ∈ (Finset.univ : Finset (Fin L_pq)), MemLp (f₁ i) 2 P := fun i _ ↦
    memLp_mul_two_of_four (memLp_of_hasLaw_complexNormal (hh i) 4 (by norm_num))
      (memLp_star (memLp_of_hasLaw_complexNormal (hh i) 4 (by norm_num)))
  have hf₂ : ∀ i ∈ (Finset.univ : Finset (Fin L_pq)), MemLp (f₂ i) 2 P := fun i _ ↦
    memLp_mul_two_of_four (memLp_of_hasLaw_complexNormal (hε i) 4 (by norm_num))
      (memLp_star (memLp_of_hasLaw_complexNormal (hh i) 4 (by norm_num)))
  have hf₃ : ∀ ij ∈ S, MemLp (f₃ ij) 2 P := fun ij _ ↦
    MemLp.const_mul (memLp_mul_two_of_four (memLp_of_hasLaw_complexNormal (hh ij.1) 4 (by norm_num))
      (memLp_star (memLp_of_hasLaw_complexNormal (hh ij.2) 4 (by norm_num)))) _
  have hf₄ : ∀ ij ∈ S, MemLp (f₄ ij) 2 P := fun ij _ ↦
    MemLp.const_mul (memLp_mul_two_of_four (memLp_of_hasLaw_complexNormal (hε ij.1) 4 (by norm_num))
      (memLp_star (memLp_of_hasLaw_complexNormal (hh ij.2) 4 (by norm_num)))) _
  have hmemU₁ : MemLp U₁ 2 P := memLp_finset_sum_aux Finset.univ f₁ hf₁
  have hmemU₂ : MemLp U₂ 2 P := memLp_finset_sum_aux Finset.univ f₂ hf₂
  have hmemU₃ : MemLp U₃ 2 P := memLp_finset_sum_aux S f₃ hf₃
  have hmemU₄ : MemLp U₄ 2 P := memLp_finset_sum_aux S f₄ hf₄
  have hzero_hat_err : ∀ (a b k l : Fin L_pq),
      ∫ ω, (h_pq a ω * star (h_pq b ω)) * star (ε_pq k ω * star (h_pq l ω)) ∂P = 0 := by
    intro a b k l
    have hrew : ∀ ω, (h_pq a ω * star (h_pq b ω)) * star (ε_pq k ω * star (h_pq l ω)) =
        star (ε_pq k ω) * (h_pq a ω * star (h_pq b ω) * h_pq l ω) := fun ω ↦ by
      rw [star_mul, star_star]; ring
    simp_rw [hrew]
    exact integral_mul_prod3_eq_zero hindep (a := Sum.inr k) (b₁ := Sum.inl a) (b₂ := Sum.inl b)
      (b₃ := Sum.inl l) (by simp) (by simp) (by simp) (hε k).aemeasurable (hh a).aemeasurable
      (hh b).aemeasurable (hh l).aemeasurable continuous_star.measurable measurable_id
      continuous_star.measurable measurable_id
      (integral_star_eq_zero_of_hasLaw_complexNormal (hε k))
  have horth12 : ∫ ω, U₁ ω * star (U₂ ω) ∂P = 0 :=
    integral_mul_conj_finset_sum_eq_zero Finset.univ Finset.univ f₁ f₂ hf₁ hf₂ fun i _ k _ ↦
      hzero_hat_err i i k k
  have horth14 : ∫ ω, U₁ ω * star (U₄ ω) ∂P = 0 :=
    integral_mul_conj_finset_sum_eq_zero Finset.univ S f₁ f₄ hf₁ hf₄ fun i _ kl _ ↦ by
      have hfac : ∀ ω, f₁ i ω * star (f₄ kl ω) = star (c kl.1 kl.2) *
          ((h_pq i ω * star (h_pq i ω)) * star (ε_pq kl.1 ω * star (h_pq kl.2 ω))) :=
        fun ω ↦ by dsimp only [f₁, f₄]; rw [star_mul]; ring
      simp_rw [hfac, integral_const_mul, hzero_hat_err i i kl.1 kl.2, mul_zero]
  have horth34 : ∫ ω, U₃ ω * star (U₄ ω) ∂P = 0 :=
    integral_mul_conj_finset_sum_eq_zero S S f₃ f₄ hf₃ hf₄ fun ij _ kl _ ↦ by
      have hfac : ∀ ω, f₃ ij ω * star (f₄ kl ω) = (c ij.1 ij.2 * star (c kl.1 kl.2)) *
          ((h_pq ij.1 ω * star (h_pq ij.2 ω)) * star (ε_pq kl.1 ω * star (h_pq kl.2 ω))) :=
        fun ω ↦ by dsimp only [f₃, f₄]; rw [star_mul]; ring
      simp_rw [hfac, integral_const_mul, hzero_hat_err ij.1 ij.2 kl.1 kl.2, mul_zero]
  have horth23 : ∫ ω, U₂ ω * star (U₃ ω) ∂P = 0 :=
    integral_mul_conj_finset_sum_eq_zero Finset.univ S f₂ f₃ hf₂ hf₃ fun i _ kl _ ↦ by
      have hfac : ∀ ω, f₂ i ω * star (f₃ kl ω) = star (c kl.1 kl.2) *
          star ((h_pq kl.1 ω * star (h_pq kl.2 ω)) * star (ε_pq i ω * star (h_pq i ω))) :=
        fun ω ↦ by
          dsimp only [f₂, f₃]
          simp only [star_mul, star_star]; ring
      simp_rw [hfac, integral_const_mul]
      have hconj : ∫ ω, star ((h_pq kl.1 ω * star (h_pq kl.2 ω)) *
          star (ε_pq i ω * star (h_pq i ω))) ∂P =
          star (∫ ω, (h_pq kl.1 ω * star (h_pq kl.2 ω)) *
            star (ε_pq i ω * star (h_pq i ω)) ∂P) := integral_conj
      rw [hconj, hzero_hat_err kl.1 kl.2 i i, star_zero, mul_zero]
  have horth13 : ∫ ω, U₁ ω * star (U₃ ω) ∂P = 0 :=
    integral_mul_conj_finset_sum_eq_zero Finset.univ S f₁ f₃ hf₁ hf₃ fun i _ kl hkl ↦ by
      rcases kl with ⟨k, l⟩
      have hkl' : k ≠ l := (Finset.mem_filter.mp hkl).2
      have hfac : ∀ ω, f₁ i ω * star (f₃ (k, l) ω) = star (c k l) *
          ((h_pq i ω * star (h_pq i ω)) * star (h_pq k ω * star (h_pq l ω))) :=
        fun ω ↦ by dsimp only [f₁, f₃]; rw [star_mul]; ring
      simp_rw [hfac, integral_const_mul]
      suffices hzero : ∫ ω, (h_pq i ω * star (h_pq i ω)) *
          star (h_pq k ω * star (h_pq l ω)) ∂P = 0 by rw [hzero, mul_zero]
      by_cases hik : k ≠ i
      · have hrew : ∀ ω, (h_pq i ω * star (h_pq i ω)) * star (h_pq k ω * star (h_pq l ω)) =
            star (h_pq k ω) * (h_pq i ω * star (h_pq i ω) * h_pq l ω) := fun ω ↦ by
          rw [star_mul, star_star]; ring
        simp_rw [hrew]
        exact integral_mul_prod3_eq_zero hindep (a := Sum.inl k) (b₁ := Sum.inl i) (b₂ := Sum.inl i)
          (b₃ := Sum.inl l) (by simp [hik]) (by simp [hik]) (by simp [hkl']) (hh k).aemeasurable
          (hh i).aemeasurable (hh i).aemeasurable (hh l).aemeasurable continuous_star.measurable
          measurable_id continuous_star.measurable measurable_id
          (integral_star_eq_zero_of_hasLaw_complexNormal (hh k))
      · rw [not_ne_iff] at hik; subst hik
        have hrew : ∀ ω, (h_pq k ω * star (h_pq k ω)) * star (h_pq k ω * star (h_pq l ω)) =
            id (h_pq l ω) * (h_pq k ω * star (h_pq k ω) * star (h_pq k ω)) := fun ω ↦ by
          rw [star_mul, star_star, id_eq]; ring
        simp_rw [hrew]
        exact integral_mul_prod3_eq_zero hindep (a := Sum.inl l) (b₁ := Sum.inl k) (b₂ := Sum.inl k)
          (b₃ := Sum.inl k) (by simp [hkl'.symm]) (by simp [hkl'.symm]) (by simp [hkl'.symm])
          (hh l).aemeasurable (hh k).aemeasurable (hh k).aemeasurable (hh k).aemeasurable
          measurable_id measurable_id continuous_star.measurable continuous_star.measurable
          (integral_eq_zero_of_hasLaw_complexNormal (hh l))
  have horth24 : ∫ ω, U₂ ω * star (U₄ ω) ∂P = 0 :=
    integral_mul_conj_finset_sum_eq_zero Finset.univ S f₂ f₄ hf₂ hf₄ fun i _ kl hkl ↦ by
      rcases kl with ⟨k, l⟩
      have hkl' : k ≠ l := (Finset.mem_filter.mp hkl).2
      have hfac : ∀ ω, f₂ i ω * star (f₄ (k, l) ω) = star (c k l) *
          ((ε_pq i ω * star (h_pq i ω)) * star (ε_pq k ω * star (h_pq l ω))) :=
        fun ω ↦ by dsimp only [f₂, f₄]; rw [star_mul]; ring
      simp_rw [hfac, integral_const_mul]
      suffices hzero : ∫ ω, (ε_pq i ω * star (h_pq i ω)) *
          star (ε_pq k ω * star (h_pq l ω)) ∂P = 0 by rw [hzero, mul_zero]
      by_cases hik : i ≠ k
      · have hrew : ∀ ω, (ε_pq i ω * star (h_pq i ω)) * star (ε_pq k ω * star (h_pq l ω)) =
            id (ε_pq i ω) * (star (h_pq i ω) * star (ε_pq k ω) * h_pq l ω) := fun ω ↦ by
          rw [star_mul, star_star, id_eq]; ring
        simp_rw [hrew]
        exact integral_mul_prod3_eq_zero hindep (a := Sum.inr i) (b₁ := Sum.inl i) (b₂ := Sum.inr k)
          (b₃ := Sum.inl l) (by simp) (by simp [hik]) (by simp) (hε i).aemeasurable
          (hh i).aemeasurable (hε k).aemeasurable (hh l).aemeasurable measurable_id
          continuous_star.measurable continuous_star.measurable measurable_id
          (integral_eq_zero_of_hasLaw_complexNormal (hε i))
      · rw [not_ne_iff] at hik; subst hik
        have hrew : ∀ ω, (ε_pq i ω * star (h_pq i ω)) * star (ε_pq i ω * star (h_pq l ω)) =
            id (h_pq l ω) * (ε_pq i ω * star (ε_pq i ω) * star (h_pq i ω)) := fun ω ↦ by
          rw [star_mul, star_star, id_eq]; ring
        simp_rw [hrew]
        exact integral_mul_prod3_eq_zero hindep (a := Sum.inl l) (b₁ := Sum.inr i) (b₂ := Sum.inr i)
          (b₃ := Sum.inl i) (by simp) (by simp) (by simp [hkl'.symm]) (hh l).aemeasurable
          (hε i).aemeasurable (hε i).aemeasurable (hh i).aemeasurable measurable_id measurable_id
          continuous_star.measurable continuous_star.measurable
          (integral_eq_zero_of_hasLaw_complexNormal (hh l))
  have horth12_3 : ∫ ω, (U₁ ω + U₂ ω) * star (U₃ ω) ∂P = 0 := by
    have hpt : ∀ ω, (U₁ ω + U₂ ω) * star (U₃ ω) = U₁ ω * star (U₃ ω) + U₂ ω * star (U₃ ω) :=
      fun ω ↦ add_mul _ _ _
    simp_rw [hpt]
    rw [integral_add (integrable_mul_conj_of_memLp_two hmemU₁ hmemU₃)
      (integrable_mul_conj_of_memLp_two hmemU₂ hmemU₃), horth13, horth23, add_zero]
  have horth123_4 : ∫ ω, ((U₁ ω + U₂ ω) + U₃ ω) * star (U₄ ω) ∂P = 0 := by
    have hpt : ∀ ω, ((U₁ ω + U₂ ω) + U₃ ω) * star (U₄ ω) =
        (U₁ ω * star (U₄ ω) + U₂ ω * star (U₄ ω)) + U₃ ω * star (U₄ ω) := fun ω ↦ by ring
    simp_rw [hpt]
    have h12 : Integrable (fun ω ↦ U₁ ω * star (U₄ ω) + U₂ ω * star (U₄ ω)) P :=
      (integrable_mul_conj_of_memLp_two hmemU₁ hmemU₄).add
        (integrable_mul_conj_of_memLp_two hmemU₂ hmemU₄)
    rw [integral_add h12 (integrable_mul_conj_of_memLp_two hmemU₃ hmemU₄),
      integral_add (integrable_mul_conj_of_memLp_two hmemU₁ hmemU₄)
        (integrable_mul_conj_of_memLp_two hmemU₂ hmemU₄),
      horth14, horth24, horth34, add_zero, add_zero]
  have hmemU12 : MemLp (fun ω ↦ U₁ ω + U₂ ω) 2 P := hmemU₁.add hmemU₂
  have hmemU123 : MemLp (fun ω ↦ (U₁ ω + U₂ ω) + U₃ ω) 2 P := hmemU12.add hmemU₃
  rw [integral_norm_sq_add_of_orthog hmemU123 hmemU₄ horth123_4,
    integral_norm_sq_add_of_orthog hmemU12 hmemU₃ horth12_3,
    integral_norm_sq_add_of_orthog hmemU₁ hmemU₂ horth12]
  rw [integral_norm_sq_selfHatSum γ_pq h_pq ε_pq hγ hh hindep,
    integral_norm_sq_selfErrSum β_pq γ_pq h_pq ε_pq hγ hγ_le hh hε hindep,
    integral_norm_sq_offDiagHatSum γ_pq ℓ_pq ν_pq h_pq ε_pq r hγ hh hindep,
    integral_norm_sq_offDiagErrSum β_pq γ_pq ℓ_pq ν_pq h_pq ε_pq r hγ hγ_le hh hε hindep,
    ← precodingMomentV1Raw_eq_precodingMomentV1, precodingMomentV1Raw_def]
  have h1 : (∑ i : Fin L_pq, 2 * γ_pq i ^ 2) + (∑ i : Fin L_pq, (β_pq i - γ_pq i) * γ_pq i) =
      ∑ i : Fin L_pq, ((β_pq i - γ_pq i) * γ_pq i + 2 * γ_pq i ^ 2) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (∑ i : Fin L_pq, ∑ j ∈ Finset.univ.erase i,
          otfsChi N M (ℓ_pq i) (ℓ_pq j) (ν_pq i) (ν_pq j) r * γ_pq i * γ_pq j) +
        (∑ i : Fin L_pq, ∑ j ∈ Finset.univ.erase i,
          otfsChi N M (ℓ_pq i) (ℓ_pq j) (ν_pq i) (ν_pq j) r * (β_pq i - γ_pq i) * γ_pq j) =
      ∑ i : Fin L_pq, ∑ j ∈ Finset.univ.erase i,
        otfsChi N M (ℓ_pq i) (ℓ_pq j) (ν_pq i) (ν_pq j) r * ((β_pq i - γ_pq i) + γ_pq i) *
          γ_pq j := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

private lemma indepFun_apBuTerms {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (η : Fin M_a → Fin K_u → ℝ) (β γ : ∀ p q, Fin (L p q) → ℝ)
    (ℓ : ∀ p q, Fin (L p q) → ℕ) (ν : ∀ p q, Fin (L p q) → ℝ)
    (h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ)
    (s_real : Fin K_u → Fin (N * M) → Ω → ℝ) (w : Fin (N * M) → Ω → ℂ)
    (q : Fin K_u) (r : Fin (N * M))
    (hh_hat : ∀ p i, HasLaw (h_hat p q i) (complexNormalMeasure (γ p q i)) P)
    (hε : ∀ p i, HasLaw (ε p q i) (complexNormalMeasure (β p q i - γ p q i)) P)
    (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P)
    {p₁ p₂ : Fin M_a} (hp : p₁ ≠ p₂) :
    IndepFun
      (fun ω ↦ (Real.sqrt (η p₁ q) : ℂ) *
        ((otfsChannelMatrix N M (L p₁ q) (fun i ↦ h_hat p₁ q i ω + ε p₁ q i ω)
            (ℓ p₁ q) (ν p₁ q) *
          (otfsChannelMatrix N M (L p₁ q) (fun i ↦ h_hat p₁ q i ω)
            (ℓ p₁ q) (ν p₁ q))ᴴ) r r - ∑ i : Fin (L p₁ q), (γ p₁ q i : ℂ)))
      (fun ω ↦ (Real.sqrt (η p₂ q) : ℂ) *
        ((otfsChannelMatrix N M (L p₂ q) (fun i ↦ h_hat p₂ q i ω + ε p₂ q i ω)
            (ℓ p₂ q) (ν p₂ q) *
          (otfsChannelMatrix N M (L p₂ q) (fun i ↦ h_hat p₂ q i ω)
            (ℓ p₂ q) (ν p₂ q))ᴴ) r r - ∑ i : Fin (L p₂ q), (γ p₂ q i : ℂ))) P := by
  classical
  let idxH : ∀ p, Fin (L p q) → DlRvIndex N M M_a K_u L :=
    fun p i ↦ Sum.inl (Sum.inl ⟨p, q, i⟩)
  let idxE : ∀ p, Fin (L p q) → DlRvIndex N M M_a K_u L :=
    fun p i ↦ Sum.inl (Sum.inr ⟨p, q, i⟩)
  let S : Fin M_a → Finset (DlRvIndex N M M_a K_u L) := fun p ↦
    Finset.univ.image (idxH p) ∪ Finset.univ.image (idxE p)
  have hdisj : Disjoint (S p₁) (S p₂) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [S, idxH, idxE, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      at hx₁ hx₂
    rcases hx₁ with ⟨i₁, rfl⟩ | ⟨i₁, rfl⟩ <;> rcases hx₂ with ⟨i₂, h⟩ | ⟨i₂, h⟩ <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.injEq, reduceCtorEq] at h
    · exact hp h.1.symm
    · exact hp h.1.symm
  have hS_meas : ∀ p, ∀ u ∈ S p, AEMeasurable (dlRvFamily h_hat ε s_real w u) P := by
    intro p u hu
    simp only [S, idxH, idxE, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [dlRvFamily_hHat]; exact (hh_hat p i).aemeasurable
    · rw [dlRvFamily_err]; exact (hε p i).aemeasurable
  have hind_fin := indepFun_finset_of_aemeasurable hindep (S p₁) (S p₂) hdisj
    (hS_meas p₁) (hS_meas p₂)
  let uH : ∀ p, Fin (L p q) → S p := fun p i ↦
    ⟨idxH p i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  let uE : ∀ p, Fin (L p q) → S p := fun p i ↦
    ⟨idxE p i, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  let phi : ∀ p, (S p → ℂ) → ℂ := fun p v ↦
    (Real.sqrt (η p q) : ℂ) *
      ((∑ i : Fin (L p q), ∑ j : Fin (L p q),
        (v (uH p i) + v (uE p i)) * star (v (uH p j)) *
        (otfsPathMatrix N M (ℓ p q i) (ν p q i) *
          (otfsPathMatrix N M (ℓ p q j) (ν p q j))ᴴ) r r) -
        ∑ i : Fin (L p q), (γ p q i : ℂ))
  have hphi_meas : ∀ p, Measurable (phi p) := fun p ↦ by
    refine measurable_const.mul (Measurable.sub ?_ measurable_const)
    refine Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact (((measurable_pi_apply (uH p i)).add (measurable_pi_apply (uE p i))).mul
      (continuous_star.measurable.comp (measurable_pi_apply (uH p j)))).mul measurable_const
  have hphi_eq : ∀ p ω, phi p (fun u : S p ↦ dlRvFamily h_hat ε s_real w u.1 ω) =
      (Real.sqrt (η p q) : ℂ) *
        ((otfsChannelMatrix N M (L p q) (fun i ↦ h_hat p q i ω + ε p q i ω) (ℓ p q) (ν p q) *
          (otfsChannelMatrix N M (L p q) (fun i ↦ h_hat p q i ω) (ℓ p q) (ν p q))ᴴ) r r -
          ∑ i : Fin (L p q), (γ p q i : ℂ)) := fun p ω ↦ by
    simp only [phi, uH, uE, idxH, idxE, dlRvFamily_hHat, dlRvFamily_err,
      otfsChannelMatrix_mul_conjTranspose_apply]
  have hcomp := hind_fin.comp (hphi_meas p₁) (hphi_meas p₂)
  have hL : (phi p₁ ∘ fun ω (u : S p₁) ↦ dlRvFamily h_hat ε s_real w u.1 ω) = _ :=
    funext (hphi_eq p₁)
  have hR : (phi p₂ ∘ fun ω (u : S p₂) ↦ dlRvFamily h_hat ε s_real w u.1 ω) = _ :=
    funext (hphi_eq p₂)
  rw [hL, hR] at hcomp
  exact hcomp

/-- Exact Bochner-integral computation of the precoding (beamforming) gain uncertainty variance:
$\mathbb{E}[|\mathbb{BU}_q|^2] = \sum_{p=1}^{M_a} \eta_{pq} \sum_{i=1}^{L_{pq}} \beta_{pq,i}
\bigl(\gamma_{pq,i} + \sum_{j \neq i} \chi_{pq,ij}(r)\gamma_{pq,j}\bigr)$. -/
theorem integral_norm_sq_buGain_eq_beamformingUncertaintyVar {N M M_a K_u : ℕ} [NeZero N]
    {L : Fin M_a → Fin K_u → ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (η : Fin M_a → Fin K_u → ℝ) (β γ : ∀ p q, Fin (L p q) → ℝ)
    (ℓ : ∀ p q, Fin (L p q) → ℕ) (ν : ∀ p q, Fin (L p q) → ℝ)
    (h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ)
    (s_real : Fin K_u → Fin (N * M) → Ω → ℝ) (w : Fin (N * M) → Ω → ℂ)
    (q : Fin K_u) (r : Fin (N * M))
    (hη : ∀ p, 0 ≤ η p q)
    (hγ_nonneg : ∀ p i, 0 ≤ γ p q i)
    (hγ_le_β : ∀ p i, γ p q i ≤ β p q i)
    (hh_hat : ∀ p i, HasLaw (h_hat p q i) (complexNormalMeasure (γ p q i)) P)
    (hε : ∀ p i, HasLaw (ε p q i) (complexNormalMeasure (β p q i - γ p q i)) P)
    (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P) :
    ∫ ω, ‖buGain η
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q'))
        (desiredSignalGain L η γ q : ℂ) q r‖ ^ 2 ∂P =
      beamformingUncertaintyVar N M L η β γ ℓ ν q r := by
  let D : Fin M_a → Ω → ℂ := fun p ω ↦
    (otfsChannelMatrix N M (L p q) (fun i ↦ h_hat p q i ω + ε p q i ω) (ℓ p q) (ν p q) *
      (otfsChannelMatrix N M (L p q) (fun i ↦ h_hat p q i ω) (ℓ p q) (ν p q))ᴴ) r r
  let B : Fin M_a → Ω → ℂ := fun p ω ↦
    (Real.sqrt (η p q) : ℂ) * (D p ω - ∑ i : Fin (L p q), (γ p q i : ℂ))
  have hbu : ∀ ω, buGain η
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q'))
        (desiredSignalGain L η γ q : ℂ) q r =
      ∑ p : Fin M_a, B p ω := fun ω ↦ by
    rw [buGain_def, effectiveBeamformingGain_def, desiredSignalGain_def, Complex.ofReal_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [B, D]
    rw [mul_sub, Complex.ofReal_sum, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl
  simp_rw [hbu]
  have hmemD : ∀ p : Fin M_a, MemLp (D p) 2 P := fun p ↦
    memLp_apDiagEntry (β p q) (γ p q) (ℓ p q) (ν p q) (h_hat p q) (ε p q) r (hh_hat p) (hε p)
  have hmemB : ∀ p ∈ (Finset.univ : Finset (Fin M_a)), MemLp (B p) 2 P := fun p _ ↦
    MemLp.const_mul ((hmemD p).sub (memLp_const _)) _
  have hmeanD : ∀ p : Fin M_a, ∫ ω, D p ω ∂P = ∑ i : Fin (L p q), (γ p q i : ℂ) := fun p ↦
    integral_apDiagEntry (β p q) (γ p q) (ℓ p q) (ν p q) (h_hat p q) (ε p q) r
      (hγ_nonneg p) (hh_hat p) (hε p) (iIndepFun_apPair hindep p q)
  have hmeanB : ∀ p : Fin M_a, ∫ ω, B p ω ∂P = 0 := fun p ↦ by
    dsimp only [B]
    rw [integral_const_mul,
      integral_sub (memLp_one_iff_integrable.mp ((hmemD p).mono_exponent one_le_two))
        (integrable_const _),
      hmeanD p, integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  have horth : ∀ p₁ ∈ (Finset.univ : Finset (Fin M_a)),
      ∀ p₂ ∈ (Finset.univ : Finset (Fin M_a)), p₁ ≠ p₂ →
      ∫ ω, B p₁ ω * star (B p₂ ω) ∂P = 0 := fun p₁ _ p₂ _ hp ↦
    integral_mul_conj_eq_zero_of_indepFun
      (indepFun_apBuTerms η β γ ℓ ν h_hat ε s_real w q r hh_hat hε hindep hp)
      (hmemB p₁ (Finset.mem_univ p₁)).aestronglyMeasurable
      (hmemB p₂ (Finset.mem_univ p₂)).aestronglyMeasurable (Or.inl (hmeanB p₁))
  rw [integral_norm_sq_sum_eq_sum_norm_sq_of_orthog Finset.univ B hmemB horth,
    ← sum_precodingMomentV1_sub_sq_eq_beamformingUncertaintyVar]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hnormB : ∀ ω, ‖B p ω‖ ^ 2 = η p q * ‖D p ω - ∑ i : Fin (L p q), (γ p q i : ℂ)‖ ^ 2 :=
    fun ω ↦ norm_sq_sqrt_mul (hη p) _
  simp_rw [hnormB, integral_const_mul]
  congr 1
  rw [integral_norm_sq_sub_const_eq (hmemD p) (hmeanD p),
    integral_norm_sq_apDiagEntry (β p q) (γ p q) (ℓ p q) (ν p q) (h_hat p q) (ε p q) r
      (hγ_nonneg p) (hγ_le_β p) (hh_hat p) (hε p) (iIndepFun_apPair hindep p q),
    ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end Papers.arxiv_2203_07588
