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
# Inter-Symbol Interference and Inter-User Interference Moments

This module establishes the exact second-order inter-symbol interference (ISI) and inter-user
interference (IUI) variance formulas for the downlink cell-free massive MIMO OTFS spectral
efficiency analysis in Section III (Performance Analysis) of arXiv:2203.07588v1, proved genuinely
via Bochner integrals on a probability space under standard Lean axioms.

## Main declarations

* `interSymbolInterferenceVarRowL2`, `interSymbolInterferenceVarRowL2_def`,
  `interSymbolInterferenceVarRowL2_eq_sum_otfsKappaRowL2`: exact inter-symbol interference (ISI)
  variance using the unitary off-diagonal row-$\ell^2$ energy $\tilde{\kappa}_{pq,ij}(r) =
  \sum_{r' \neq r} |[\mathbf{T}_{pq}^{(i)} (\mathbf{T}_{pq}^{(j)})^\dagger]_{(r,r')}|^2$.
* `interSymbolInterferenceVarLiteral`, `interSymbolInterferenceVarLiteral_def`,
  `interSymbolInterferenceVarLiteral_eq_sum_otfsKappa`: literal eq. (33) ISI variance formula
  using $\kappa_{pq,ij}(r)$ for Corollary 1 and comparison with the exact variance.
* `integral_norm_sq_isiNormalized_eq_rowL2`: exact Bochner-integral derivation of the ISI second
  moment $\mathbb{E}[|\mathbb{I}_{q,1}/\sqrt{\rho_d}|^2] = \mathrm{Var}_{\mathrm{ISI}}^{\ell^2}$.
* `interUserInterferenceVar`, `interUserInterferenceVar_def`,
  `integral_norm_sq_iuiNormalized_eq_interUserInterferenceVar`: exact Bochner-integral derivation
  of eq. (34) for the inter-user interference (IUI) variance
  $\mathbb{E}[|\mathbb{I}_{q,2}/\sqrt{\rho_d}|^2]$.

## Source correspondence

* `ICC-2022_CameraReady.tex` (arXiv:2203.07588v1):
  - Section III (Performance Analysis), proof of Theorem 1, eq. (33):
    `interSymbolInterferenceVarRowL2`, `interSymbolInterferenceVarLiteral`,
    `integral_norm_sq_isiNormalized_eq_rowL2`.
  - Section III (Performance Analysis), proof of Theorem 1, eq. (34):
    `interUserInterferenceVar`, `integral_norm_sq_iuiNormalized_eq_interUserInterferenceVar`.

## Formalization notes

* In eq. (33), dropping the independent symbols $s_{qr'}$ before taking
  the squared modulus yields `otfsKappa` instead of the exact off-diagonal row-$\ell^2$ energy
  `otfsKappaRowL2`. See `Papers/arxiv_2203_07588/README.md` (`## Formalization Notes`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2203_07588

/-! ### 1. Private Independence, $L^p$, and Moment Helpers -/

private abbrev PathIdx {M_a K_u : ℕ} (L : Fin M_a → Fin K_u → ℕ) :=
  Σ p : Fin M_a, Σ q : Fin K_u, Fin (L p q)

private lemma dlRvFamily_hHat_path {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ} {Ω : Type*}
    (h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ) (s_real : Fin K_u → Fin (N * M) → Ω → ℝ)
    (w : Fin (N * M) → Ω → ℂ) (a : PathIdx L) :
    dlRvFamily h_hat ε s_real w (Sum.inl (Sum.inl a)) = h_hat a.1 a.2.1 a.2.2 := by
  rcases a with ⟨p, q, i⟩; exact dlRvFamily_hHat h_hat ε s_real w p q i

private lemma dlRvFamily_err_path {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ} {Ω : Type*}
    (h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ) (s_real : Fin K_u → Fin (N * M) → Ω → ℝ)
    (w : Fin (N * M) → Ω → ℂ) (a : PathIdx L) :
    dlRvFamily h_hat ε s_real w (Sum.inl (Sum.inr a)) = ε a.1 a.2.1 a.2.2 := by
  rcases a with ⟨p, q, i⟩; exact dlRvFamily_err h_hat ε s_real w p q i

private lemma dlRvFamily_symbol_prod {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ} {Ω : Type*}
    (h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ) (s_real : Fin K_u → Fin (N * M) → Ω → ℝ)
    (w : Fin (N * M) → Ω → ℂ) (qr : Fin K_u × Fin (N * M)) :
    dlRvFamily h_hat ε s_real w (Sum.inr (Sum.inl qr)) = fun ω ↦ (s_real qr.1 qr.2 ω : ℂ) := by
  rcases qr with ⟨q, r⟩; exact dlRvFamily_symbol h_hat ε s_real w q r

private lemma indepFun_finset_of_aemeasurable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ι → Ω → ℂ} (hf : iIndepFun f P) {S T : Finset ι} (hST : Disjoint S T)
    (hS : ∀ i ∈ S, AEMeasurable (f i) P) (hT : ∀ i ∈ T, AEMeasurable (f i) P) :
    IndepFun (fun ω (i : S) ↦ f i.1 ω) (fun ω (i : T) ↦ f i.1 ω) P := by
  classical
  let U : Finset ι := S ∪ T
  have hfU : iIndepFun (fun x : U ↦ f x.1) P := hf.precomp Subtype.val_injective
  have hU_meas : ∀ x : U, AEMeasurable (f x.1) P := fun ⟨i, hi⟩ ↦
    (Finset.mem_union.mp hi).elim (hS i) (hT i)
  let S' : Finset U := Finset.univ.filter fun x : U ↦ x.1 ∈ S
  let T' : Finset U := Finset.univ.filter fun x : U ↦ x.1 ∈ T
  have hdisj' : Disjoint S' T' := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    simp only [S', T', Finset.mem_filter, Finset.mem_univ, true_and] at hxS hxT
    exact Finset.disjoint_left.mp hST hxS hxT
  let projS : (↥S' → ℂ) → (↥S → ℂ) := fun g x ↦
    g ⟨⟨x.1, Finset.mem_union_left T x.2⟩, by simp [S', x.2]⟩
  let projT : (↥T' → ℂ) → (↥T → ℂ) := fun g x ↦
    g ⟨⟨x.1, Finset.mem_union_right S x.2⟩, by simp [T', x.2]⟩
  have hprojS : Measurable projS := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hprojT : Measurable projT := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  exact (hfU.indepFun_finset₀ S' T' hdisj' hU_meas).comp hprojS hprojT

private lemma indepFun_comp_finset {Ω ι α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {f : ι → Ω → ℂ} (hf : iIndepFun f P)
    {S T : Finset ι} (hST : Disjoint S T)
    (hS : ∀ i ∈ S, AEMeasurable (f i) P) (hT : ∀ i ∈ T, AEMeasurable (f i) P)
    {g₁ : (↥S → ℂ) → α} {g₂ : (↥T → ℂ) → β} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    IndepFun (fun ω ↦ g₁ (fun i : ↥S ↦ f i.1 ω)) (fun ω ↦ g₂ (fun i : ↥T ↦ f i.1 ω)) P :=
  (indepFun_finset_of_aemeasurable hf hST hS hT).comp hg₁ hg₂

/-- A measurable function of a finite subfamily indexed by `S` is independent of `f t` whenever
`t ∉ S` and `f` is mutually independent. -/
theorem indepFun_comp_finset_singleton {Ω ι α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {f : ι → Ω → ℂ} (hf : iIndepFun f P)
    {S : Finset ι} {t : ι} (ht : t ∉ S)
    (hS : ∀ i ∈ S, AEMeasurable (f i) P) (ht_meas : AEMeasurable (f t) P)
    {g₁ : (↥S → ℂ) → α} (hg₁ : Measurable g₁) :
    IndepFun (fun ω ↦ g₁ (fun i : ↥S ↦ f i.1 ω)) (f t) P := by
  classical
  exact indepFun_comp_finset hf (Finset.disjoint_singleton_right.mpr ht) hS
    (fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; exact ht_meas) hg₁
    (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ↥({t} : Finset ι)))

/-- Restricting a tuple indexed by a finset `T` to a subset `S ⊆ T` is measurable. -/
theorem measurable_restrict_finset {ι : Type*} {S T : Finset ι} (hST : S ⊆ T) :
    Measurable (fun (f : ↥T → ℂ) (x : ↥S) ↦ f ⟨x.1, hST x.2⟩) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

/-- Finite sums of `L^p` complex-valued random variables lie in `L^p`. -/
theorem memLp_finset_sum_p {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} (S : Finset ι) (f : ι → Ω → ℂ) (hmem : ∀ i ∈ S, MemLp (f i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ S, f i ω) p P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hmem a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hmem i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_complex {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : Finset ι) (f : ι → Ω → ℂ) (hf : ∀ i ∈ S, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ S, f i ω) P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Linearity of the complex Bochner integral over finite sums. -/
theorem integral_finset_sum_complex {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : Finset ι) (f : ι → Ω → ℂ) (hf : ∀ i ∈ S, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ S, f i ω) ∂P = ∑ i ∈ S, ∫ ω, f i ω ∂P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    have hs : ∀ i ∈ s, Integrable (f i) P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_complex s f hs), ih hs, Finset.sum_insert ha]

private lemma memLp_conj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}
    {f : Ω → ℂ} (hf : MemLp f p P) : MemLp (fun ω ↦ star (f ω)) p P :=
  Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := by
  refine ⟨?_⟩
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h4, h2, ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Hölder exponent triple `(8, 8, 4)` in `ℝ≥0∞`, used for `L^4` bounds on products of `L^8`
channel random variables. -/
theorem holderTriple_eight_eight_four : ENNReal.HolderTriple 8 8 4 := by
  refine ⟨?_⟩
  have h8 : (8 : ℝ≥0∞) = ENNReal.ofReal 8 := by norm_num
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  rw [h8, h4, ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Pointwise product of two `L^4` complex random variables lies in `L^2`. -/
theorem memLp_mul_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℂ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) : MemLp (fun ω ↦ f ω * g ω) 2 P :=
  have := holderTriple_four_four_two; hf.fun_mul hg

/-- Product `f * star g` of two `L^2` complex random variables is integrable. -/
theorem integrable_mul_conj_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℂ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ f ω * star (g ω)) P := hf.integrable_mul (memLp_conj hg)

private lemma memLp_h_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h_hat_i ε_i : Ω → ℂ} {v₁ v₂ : ℝ} (p : ℝ≥0∞) (hp : p ≠ ∞)
    (hh : HasLaw h_hat_i (complexNormalMeasure v₁) P)
    (hε : HasLaw ε_i (complexNormalMeasure v₂) P) :
    MemLp (fun ω ↦ h_hat_i ω + ε_i ω) p P :=
  (memLp_of_hasLaw_complexNormal hh p hp).add (memLp_of_hasLaw_complexNormal hε p hp)

private lemma integral_h_sum_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h_hat_i ε_i : Ω → ℂ} {v₁ v₂ : ℝ}
    (hh : HasLaw h_hat_i (complexNormalMeasure v₁) P)
    (hε : HasLaw ε_i (complexNormalMeasure v₂) P) :
    ∫ ω, (h_hat_i ω + ε_i ω) ∂P = 0 := by
  rw [integral_add (integrable_of_hasLaw_complexNormal hh) (integrable_of_hasLaw_complexNormal hε),
    integral_eq_zero_of_hasLaw_complexNormal hh, integral_eq_zero_of_hasLaw_complexNormal hε,
    add_zero]

private lemma integral_norm_sq_h_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h_hat_i ε_i : Ω → ℂ} {β_i γ_i : ℝ} (hγ : 0 ≤ γ_i) (hγβ : γ_i ≤ β_i)
    (hh : HasLaw h_hat_i (complexNormalMeasure γ_i) P)
    (hε : HasLaw ε_i (complexNormalMeasure (β_i - γ_i)) P)
    (hind : h_hat_i ⟂ᵢ[P] ε_i) :
    ∫ ω, ‖h_hat_i ω + ε_i ω‖ ^ 2 ∂P = β_i := by
  have horth : ∫ ω, h_hat_i ω * star (ε_i ω) ∂P = 0 :=
    integral_mul_conj_eq_zero_of_indepFun hind hh.aemeasurable.aestronglyMeasurable
      hε.aemeasurable.aestronglyMeasurable (Or.inl (integral_eq_zero_of_hasLaw_complexNormal hh))
  rw [integral_norm_sq_add_of_orthog
    (memLp_of_hasLaw_complexNormal hh 2 ENNReal.ofNat_ne_top)
    (memLp_of_hasLaw_complexNormal hε 2 ENNReal.ofNat_ne_top) horth,
    integral_norm_sq_of_hasLaw_complexNormal hh hγ,
    integral_norm_sq_of_hasLaw_complexNormal hε (sub_nonneg.mpr hγβ), add_sub_cancel]

private lemma integral_h_sum_mul_hHat_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h_hat_i ε_i : Ω → ℂ} {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁)
    (hh : HasLaw h_hat_i (complexNormalMeasure v₁) P)
    (hε : HasLaw ε_i (complexNormalMeasure v₂) P)
    (hind : ε_i ⟂ᵢ[P] h_hat_i) :
    ∫ ω, (h_hat_i ω + ε_i ω) * h_hat_i ω ∂P = 0 := by
  have hpt : ∀ ω, (h_hat_i ω + ε_i ω) * h_hat_i ω =
      h_hat_i ω * h_hat_i ω + ε_i ω * h_hat_i ω := fun ω ↦ by ring
  simp_rw [hpt]
  have h1 : Integrable (fun ω ↦ h_hat_i ω * h_hat_i ω) P :=
    (memLp_of_hasLaw_complexNormal hh 2 ENNReal.ofNat_ne_top).integrable_mul
      (memLp_of_hasLaw_complexNormal hh 2 ENNReal.ofNat_ne_top)
  have h2 : Integrable (fun ω ↦ ε_i ω * h_hat_i ω) P :=
    (memLp_of_hasLaw_complexNormal hε 2 ENNReal.ofNat_ne_top).integrable_mul
      (memLp_of_hasLaw_complexNormal hh 2 ENNReal.ofNat_ne_top)
  rw [integral_add h1 h2, integral_sq_eq_zero_of_hasLaw_complexNormal hh hv₁,
    hind.integral_fun_mul_eq_mul_integral hε.aemeasurable.aestronglyMeasurable
      hh.aemeasurable.aestronglyMeasurable,
    integral_eq_zero_of_hasLaw_complexNormal hε, zero_mul, add_zero]

/-- Pulls a deterministic complex scalar out of the second-moment integral `∫ ‖c * f ω‖^2`. -/
theorem integral_norm_sq_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : ℂ) (f : Ω → ℂ) : ∫ ω, ‖c * f ω‖ ^ 2 ∂P = ‖c‖ ^ 2 * ∫ ω, ‖f ω‖ ^ 2 ∂P := by
  have hpt : ∀ ω, ‖c * f ω‖ ^ 2 = ‖c‖ ^ 2 * ‖f ω‖ ^ 2 := fun ω ↦ by rw [norm_mul, mul_pow]
  simp_rw [hpt, integral_const_mul]

private lemma norm_sq_ofReal_sqrt {x : ℝ} (hx : 0 ≤ x) : ‖(Real.sqrt x : ℂ)‖ ^ 2 = x := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg x), Real.sq_sqrt hx]

private lemma aemeasurable_ofReal_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Ω → ℝ} (hs : HasLaw s (gaussianReal 0 1) P) :
    AEMeasurable (fun ω ↦ (s ω : ℂ)) P :=
  Complex.continuous_ofReal.measurable.comp_aemeasurable hs.aemeasurable

/-- Expectation of `f * s_{q,r}` vanishes when `f` is a measurable function of indices excluding
the standard real Gaussian data symbol `(q, r)`. -/
theorem integral_mul_indep_symbol_eq_zero {N M M_a K_u : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : Fin M_a → Fin K_u → ℕ}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ} {s_real : Fin K_u → Fin (N * M) → Ω → ℝ}
    {w : Fin (N * M) → Ω → ℂ} {S : Finset (DlRvIndex N M M_a K_u L)}
    {qr : Fin K_u × Fin (N * M)} {f : Ω → ℂ} {g : (↥S → ℂ) → ℂ}
    (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P)
    (hnot : (Sum.inr (Sum.inl qr) : DlRvIndex N M M_a K_u L) ∉ S)
    (hS : ∀ x ∈ S, AEMeasurable (dlRvFamily h_hat ε s_real w x) P)
    (hs : HasLaw (s_real qr.1 qr.2) (gaussianReal 0 1) P)
    (hg : Measurable g) (hf_meas : AEStronglyMeasurable f P)
    (hfg : ∀ ω, f ω = g (fun idx : ↥S ↦ dlRvFamily h_hat ε s_real w idx.1 ω)) :
    ∫ ω, f ω * (s_real qr.1 qr.2 ω : ℂ) ∂P = 0 := by
  have hs_meas : AEMeasurable (dlRvFamily h_hat ε s_real w (Sum.inr (Sum.inl qr))) P := by
    rw [dlRvFamily_symbol_prod]; exact aemeasurable_ofReal_of_hasLaw hs
  have hbase := indepFun_comp_finset_singleton hindep hnot hS hs_meas hg
  have hind : f ⟂ᵢ[P] (fun ω ↦ (s_real qr.1 qr.2 ω : ℂ)) := by
    have heq : (fun ω ↦ g (fun idx : ↥S ↦ dlRvFamily h_hat ε s_real w idx.1 ω)) = f :=
      funext fun ω ↦ (hfg ω).symm
    simpa only [heq, dlRvFamily_symbol_prod] using hbase
  rw [hind.integral_fun_mul_eq_mul_integral hf_meas
    (aemeasurable_ofReal_of_hasLaw hs).aestronglyMeasurable,
    integral_ofReal_eq_zero_of_hasLaw_stdGaussianReal hs, mul_zero]

/-! ### 2. Index Sets and Unified Channel-Product Moment Engine -/

/-- Finset of channel estimate and estimation-error indices in `DlRvIndex` for link `(p, q)`. -/
noncomputable def chanIdxAP {N M M_a K_u : ℕ} (L : Fin M_a → Fin K_u → ℕ)
    (p : Fin M_a) (q : Fin K_u) : Finset (DlRvIndex N M M_a K_u L) :=
  (Finset.univ.image fun i : Fin (L p q) ↦
      (Sum.inl (Sum.inl ⟨p, q, i⟩) : DlRvIndex N M M_a K_u L)) ∪
  (Finset.univ.image fun i : Fin (L p q) ↦
      (Sum.inl (Sum.inr ⟨p, q, i⟩) : DlRvIndex N M M_a K_u L))

private noncomputable def chanIdxUser {N M M_a K_u : ℕ} (L : Fin M_a → Fin K_u → ℕ)
    (q : Fin K_u) : Finset (DlRvIndex N M M_a K_u L) :=
  Finset.univ.biUnion fun p : Fin M_a ↦ chanIdxAP L p q

/-- Finset of all channel estimate and estimation-error indices in `DlRvIndex` across all AP-user
links. -/
noncomputable def chanIdxAll {N M M_a K_u : ℕ} (L : Fin M_a → Fin K_u → ℕ) :
    Finset (DlRvIndex N M M_a K_u L) :=
  Finset.univ.biUnion fun q : Fin K_u ↦ chanIdxUser L q

private lemma mem_chanIdxAP_hHat {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (p : Fin M_a) (q : Fin K_u) (i : Fin (L p q)) :
    (Sum.inl (Sum.inl ⟨p, q, i⟩) : DlRvIndex N M M_a K_u L) ∈ chanIdxAP L p q :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

private lemma mem_chanIdxAP_err {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (p : Fin M_a) (q : Fin K_u) (i : Fin (L p q)) :
    (Sum.inl (Sum.inr ⟨p, q, i⟩) : DlRvIndex N M M_a K_u L) ∈ chanIdxAP L p q :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

private lemma chanIdxAP_subset_chanIdxUser {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (p : Fin M_a) (q : Fin K_u) :
    (chanIdxAP L p q : Finset (DlRvIndex N M M_a K_u L)) ⊆ chanIdxUser L q :=
  Finset.subset_biUnion_of_mem (fun p' ↦ chanIdxAP L p' q) (Finset.mem_univ p)

private lemma chanIdxUser_subset_chanIdxAll {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (q : Fin K_u) :
    (chanIdxUser L q : Finset (DlRvIndex N M M_a K_u L)) ⊆ chanIdxAll L :=
  Finset.subset_biUnion_of_mem (fun q' ↦ chanIdxUser L q') (Finset.mem_univ q)

/-- The channel indices for link `(p, q)` form a subset of `chanIdxAll L`. -/
theorem chanIdxAP_subset_chanIdxAll {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (p : Fin M_a) (q : Fin K_u) :
    (chanIdxAP L p q : Finset (DlRvIndex N M M_a K_u L)) ⊆ chanIdxAll L :=
  (chanIdxAP_subset_chanIdxUser p q).trans (chanIdxUser_subset_chanIdxAll q)

/-- No data-symbol or receiver-noise index (`Sum.inr x`) belongs to `chanIdxAll L`. -/
theorem notMem_chanIdxAll_inr {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (x : (Fin K_u × Fin (N * M)) ⊕ Fin (N * M)) :
    (Sum.inr x : DlRvIndex N M M_a K_u L) ∉ chanIdxAll L := by
  simp [chanIdxAll, chanIdxUser, chanIdxAP]

private lemma notMem_chanIdxUser_inr {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    (q : Fin K_u) (x : (Fin K_u × Fin (N * M)) ⊕ Fin (N * M)) :
    (Sum.inr x : DlRvIndex N M M_a K_u L) ∉ chanIdxUser L q :=
  fun h ↦ notMem_chanIdxAll_inr x (chanIdxUser_subset_chanIdxAll q h)

private lemma disjoint_chanIdxAP_of_ne_ap {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ}
    {p₁ p₂ : Fin M_a} (hp : p₁ ≠ p₂) (q₁ q₂ : Fin K_u) :
    Disjoint (chanIdxAP L p₁ q₁ : Finset (DlRvIndex N M M_a K_u L)) (chanIdxAP L p₂ q₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [chanIdxAP, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx₁ hx₂
  rcases hx₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hx₂ with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h <;>
    exact hp rfl

private lemma aemeasurable_on_chanIdxUser {N M M_a K_u : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : Fin M_a → Fin K_u → ℕ} {β γ : ∀ p q, Fin (L p q) → ℝ}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ} {s_real : Fin K_u → Fin (N * M) → Ω → ℝ}
    {w : Fin (N * M) → Ω → ℂ} {q : Fin K_u}
    (hh_hat : ∀ p i, HasLaw (h_hat p q i) (complexNormalMeasure (γ p q i)) P)
    (hε : ∀ p i, HasLaw (ε p q i) (complexNormalMeasure (β p q i - γ p q i)) P) :
    ∀ idx ∈ (chanIdxUser L q : Finset (DlRvIndex N M M_a K_u L)),
      AEMeasurable (dlRvFamily h_hat ε s_real w idx) P := by
  intro idx hidx
  simp only [chanIdxUser, chanIdxAP, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_image] at hidx
  rcases hidx with ⟨p, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩
  · rw [dlRvFamily_hHat]; exact (hh_hat p i).aemeasurable
  · rw [dlRvFamily_err]; exact (hε p i).aemeasurable

/-- Every channel estimate or error entry in `dlRvFamily` indexed by `chanIdxAll L` is
a.e.-measurable. -/
theorem aemeasurable_on_chanIdxAll {N M M_a K_u : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : Fin M_a → Fin K_u → ℕ} {β γ : ∀ p q, Fin (L p q) → ℝ}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ} {s_real : Fin K_u → Fin (N * M) → Ω → ℝ}
    {w : Fin (N * M) → Ω → ℂ}
    (hh_hat : ∀ p q' i, HasLaw (h_hat p q' i) (complexNormalMeasure (γ p q' i)) P)
    (hε : ∀ p q' i, HasLaw (ε p q' i) (complexNormalMeasure (β p q' i - γ p q' i)) P) :
    ∀ idx ∈ (chanIdxAll L : Finset (DlRvIndex N M M_a K_u L)),
      AEMeasurable (dlRvFamily h_hat ε s_real w idx) P := by
  intro idx hidx
  simp only [chanIdxAll, Finset.mem_biUnion, Finset.mem_univ, true_and] at hidx
  rcases hidx with ⟨q', hq'⟩
  exact aemeasurable_on_chanIdxUser (fun p i ↦ hh_hat p q' i) (fun p i ↦ hε p q' i) idx hq'

/-- Deterministic measurable function evaluating the `(r, r')` entry of
`H_{pq} H_hat_{pq'}ᴴ` from a tuple of channel variables indexed by `S`. -/
noncomputable def chanProdEntryFn {N M M_a K_u : ℕ} (L : Fin M_a → Fin K_u → ℕ)
    (ℓ : ∀ p q, Fin (L p q) → ℕ) (ν : ∀ p q, Fin (L p q) → ℝ)
    (p : Fin M_a) (q q' : Fin K_u) (r r' : Fin (N * M))
    (S : Finset (DlRvIndex N M M_a K_u L))
    (hS₁ : chanIdxAP L p q ⊆ S) (hS₂ : chanIdxAP L p q' ⊆ S) : (↥S → ℂ) → ℂ :=
  fun g ↦
    ∑ i : Fin (L p q), ∑ j : Fin (L p q'),
      (g ⟨Sum.inl (Sum.inl ⟨p, q, i⟩), hS₁ (mem_chanIdxAP_hHat p q i)⟩ +
        g ⟨Sum.inl (Sum.inr ⟨p, q, i⟩), hS₁ (mem_chanIdxAP_err p q i)⟩) *
      star (g ⟨Sum.inl (Sum.inl ⟨p, q', j⟩), hS₂ (mem_chanIdxAP_hHat p q' j)⟩) *
      (otfsPathMatrix N M (ℓ p q i) (ν p q i) *
        (otfsPathMatrix N M (ℓ p q' j) (ν p q' j))ᴴ) r r'

/-- `chanProdEntryFn` is measurable on the finite product space `↥S → ℂ`. -/
theorem measurable_chanProdEntryFn {N M M_a K_u : ℕ} (L : Fin M_a → Fin K_u → ℕ)
    (ℓ : ∀ p q, Fin (L p q) → ℕ) (ν : ∀ p q, Fin (L p q) → ℝ)
    (p : Fin M_a) (q q' : Fin K_u) (r r' : Fin (N * M))
    (S : Finset (DlRvIndex N M M_a K_u L))
    (hS₁ : chanIdxAP L p q ⊆ S) (hS₂ : chanIdxAP L p q' ⊆ S) :
    Measurable (chanProdEntryFn L ℓ ν p q q' r r' S hS₁ hS₂) := by
  unfold chanProdEntryFn
  refine Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦ by fun_prop

/-- Evaluating `chanProdEntryFn` on `dlRvFamily` reproduces the `(r, r')` entry of
`H_{pq} H_hat_{pq'}ᴴ`. -/
theorem chanProdEntryFn_eval {N M M_a K_u : ℕ} {Ω : Type*}
    {L : Fin M_a → Fin K_u → ℕ} (ℓ : ∀ p q, Fin (L p q) → ℕ) (ν : ∀ p q, Fin (L p q) → ℝ)
    (h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ) (s_real : Fin K_u → Fin (N * M) → Ω → ℝ)
    (w : Fin (N * M) → Ω → ℂ) (p : Fin M_a) (q q' : Fin K_u) (r r' : Fin (N * M))
    (S : Finset (DlRvIndex N M M_a K_u L))
    (hS₁ : chanIdxAP L p q ⊆ S) (hS₂ : chanIdxAP L p q' ⊆ S) (ω : Ω) :
    chanProdEntryFn L ℓ ν p q q' r r' S hS₁ hS₂
        (fun idx : ↥S ↦ dlRvFamily h_hat ε s_real w idx.1 ω) =
      (otfsChannelMatrix N M (L p q) (fun i ↦ h_hat p q i ω + ε p q i ω) (ℓ p q) (ν p q) *
        (otfsChannelMatrix N M (L p q') (fun j ↦ h_hat p q' j ω) (ℓ p q') (ν p q'))ᴴ) r r' := by
  rw [otfsChannelMatrix_mul_conjTranspose_apply, chanProdEntryFn]
  simp only [dlRvFamily_hHat, dlRvFamily_err]

/-- Each `(r, r')` entry of `H_{pq} H_hat_{pq'}ᴴ` lies in `L^{r_p}` whenever `r_q < ∞` and
`(r_q, r_q, r_p)` is a Hölder triple. -/
theorem memLp_chanProdEntry {N M M_a K_u : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : Fin M_a → Fin K_u → ℕ} {β γ : ∀ p q, Fin (L p q) → ℝ}
    {ℓ : ∀ p q, Fin (L p q) → ℕ} {ν : ∀ p q, Fin (L p q) → ℝ}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ} {p : Fin M_a} {q q' : Fin K_u}
    (r_p r_q : ℝ≥0∞) (hr_q : r_q ≠ ∞) [ENNReal.HolderTriple r_q r_q r_p]
    (hh_q : ∀ i, HasLaw (h_hat p q i) (complexNormalMeasure (γ p q i)) P)
    (hε_q : ∀ i, HasLaw (ε p q i) (complexNormalMeasure (β p q i - γ p q i)) P)
    (hh_q' : ∀ j, HasLaw (h_hat p q' j) (complexNormalMeasure (γ p q' j)) P)
    (r r' : Fin (N * M)) :
    MemLp (fun ω ↦
      (otfsChannelMatrix N M (L p q) (fun i ↦ h_hat p q i ω + ε p q i ω) (ℓ p q) (ν p q) *
        (otfsChannelMatrix N M (L p q') (fun j ↦ h_hat p q' j ω) (ℓ p q') (ν p q'))ᴴ) r r')
      r_p P := by
  simp_rw [otfsChannelMatrix_mul_conjTranspose_apply]
  refine memLp_finset_sum_p _ _ fun i _ ↦ memLp_finset_sum_p _ _ fun j _ ↦ ?_
  exact ((memLp_h_sum r_q hr_q (hh_q i) (hε_q i)).fun_mul
    (memLp_conj (memLp_of_hasLaw_complexNormal (hh_q' j) r_q hr_q))).mul_const _

/-- Unified reduction of `𝔼[‖∑ qr ∈ I, C qr * s_{qr}‖^2]` to `∑ qr ∈ I, 𝔼[‖C qr‖^2]`. -/
private lemma integral_norm_sq_sum_chan_mul_symbols {N M M_a K_u : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {L : Fin M_a → Fin K_u → ℕ}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ} {s_real : Fin K_u → Fin (N * M) → Ω → ℝ}
    {w : Fin (N * M) → Ω → ℂ} {S_chan : Finset (DlRvIndex N M M_a K_u L)}
    (hS_meas : ∀ idx ∈ S_chan, AEMeasurable (dlRvFamily h_hat ε s_real w idx) P)
    (hS_disj : ∀ qr : Fin K_u × Fin (N * M),
      (Sum.inr (Sum.inl qr) : DlRvIndex N M M_a K_u L) ∉ S_chan)
    (I : Finset (Fin K_u × Fin (N * M))) (C : Fin K_u × Fin (N * M) → Ω → ℂ)
    (hC_mem : ∀ qr ∈ I, MemLp (C qr) 4 P)
    (hC_fn : ∀ qr ∈ I, ∃ g : (↥S_chan → ℂ) → ℂ,
      Measurable g ∧ ∀ ω, C qr ω = g (fun idx : ↥S_chan ↦ dlRvFamily h_hat ε s_real w idx.1 ω))
    (hs : ∀ qr ∈ I, HasLaw (s_real qr.1 qr.2) (gaussianReal 0 1) P)
    (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P) :
    ∫ ω, ‖∑ qr ∈ I, C qr ω * (s_real qr.1 qr.2 ω : ℂ)‖ ^ 2 ∂P =
      ∑ qr ∈ I, ∫ ω, ‖C qr ω‖ ^ 2 ∂P := by
  have horth : ∀ qr₁ ∈ I, ∀ qr₂ ∈ I, qr₁ ≠ qr₂ →
      ∫ ω, (C qr₁ ω * (s_real qr₁.1 qr₁.2 ω : ℂ)) *
        star (C qr₂ ω * (s_real qr₂.1 qr₂.2 ω : ℂ)) ∂P = 0 := by
    intro qr₁ h₁ qr₂ h₂ hne
    obtain ⟨g₁, hg₁, hC₁⟩ := hC_fn qr₁ h₁
    obtain ⟨g₂, hg₂, hC₂⟩ := hC_fn qr₂ h₂
    let idx₂ : DlRvIndex N M M_a K_u L := Sum.inr (Sum.inl qr₂)
    let S : Finset (DlRvIndex N M M_a K_u L) := insert idx₂ S_chan
    have hnot : (Sum.inr (Sum.inl qr₁) : DlRvIndex N M M_a K_u L) ∉ S := by
      simp only [S, Finset.mem_insert, idx₂, not_or]
      exact ⟨fun h ↦ hne (by cases h; rfl), hS_disj qr₁⟩
    have hS' : ∀ x ∈ S, AEMeasurable (dlRvFamily h_hat ε s_real w x) P := fun x hx ↦
      (Finset.mem_insert.mp hx).elim
        (fun h ↦ by rw [h, dlRvFamily_symbol_prod]; exact aemeasurable_ofReal_of_hasLaw (hs qr₂ h₂))
        (hS_meas x)
    let G : (↥S → ℂ) → ℂ := fun f ↦
      g₁ (fun idx : ↥S_chan ↦ f ⟨idx.1, Finset.mem_insert_of_mem idx.2⟩) *
        star (g₂ (fun idx : ↥S_chan ↦ f ⟨idx.1, Finset.mem_insert_of_mem idx.2⟩)) *
        star (f ⟨idx₂, Finset.mem_insert_self _ _⟩)
    have hproj := measurable_restrict_finset (Finset.subset_insert idx₂ S_chan)
    have hG : Measurable G :=
      ((hg₁.comp hproj).mul (continuous_star.measurable.comp (hg₂.comp hproj))).mul
        (continuous_star.measurable.comp (measurable_pi_apply _))
    have hpt : ∀ ω, (C qr₁ ω * (s_real qr₁.1 qr₁.2 ω : ℂ)) *
          star (C qr₂ ω * (s_real qr₂.1 qr₂.2 ω : ℂ)) =
        (C qr₁ ω * star (C qr₂ ω) * star (s_real qr₂.1 qr₂.2 ω : ℂ)) *
          (s_real qr₁.1 qr₁.2 ω : ℂ) := fun _ ↦ by rw [star_mul']; ring
    simp_rw [hpt]
    exact integral_mul_indep_symbol_eq_zero hindep hnot hS' (hs qr₁ h₁) hG
      (((hC_mem qr₁ h₁).aestronglyMeasurable.mul
        (continuous_star.comp_aestronglyMeasurable (hC_mem qr₂ h₂).aestronglyMeasurable)).mul
        (continuous_star.comp_aestronglyMeasurable
          (aemeasurable_ofReal_of_hasLaw (hs qr₂ h₂)).aestronglyMeasurable))
      (fun ω ↦ by simp only [G, idx₂, dlRvFamily_symbol_prod, ← hC₁, ← hC₂])
  rw [integral_norm_sq_sum_eq_sum_norm_sq_of_orthog I
    (fun qr ω ↦ C qr ω * (s_real qr.1 qr.2 ω : ℂ))
    (fun qr hqr ↦ memLp_mul_four (hC_mem qr hqr)
      (memLp_ofReal_of_hasLaw_stdGaussianReal (hs qr hqr) 4 ENNReal.ofNat_ne_top))
    horth]
  refine Finset.sum_congr rfl fun qr hqr ↦ ?_
  obtain ⟨g, hg, hC⟩ := hC_fn qr hqr
  have h1 : IndepFun (C qr) (fun ω ↦ (s_real qr.1 qr.2 ω : ℂ)) P := by
    simpa only [← hC, dlRvFamily_symbol_prod] using
      indepFun_comp_finset_singleton hindep (hS_disj qr) hS_meas
        (by rw [dlRvFamily_symbol_prod]; exact aemeasurable_ofReal_of_hasLaw (hs qr hqr)) hg
  have hind_s : (fun ω ↦ ‖C qr ω‖ ^ 2) ⟂ᵢ[P] (fun ω ↦ ‖(s_real qr.1 qr.2 ω : ℂ)‖ ^ 2) :=
    h1.comp (continuous_norm.pow 2).measurable (continuous_norm.pow 2).measurable
  have hpt : ∀ ω, ‖C qr ω * (s_real qr.1 qr.2 ω : ℂ)‖ ^ 2 =
      ‖C qr ω‖ ^ 2 * ‖(s_real qr.1 qr.2 ω : ℂ)‖ ^ 2 := fun _ ↦ by rw [norm_mul, mul_pow]
  simp_rw [hpt]
  rw [hind_s.integral_fun_mul_eq_mul_integral
    ((continuous_norm.pow 2).comp_aestronglyMeasurable (hC_mem qr hqr).aestronglyMeasurable)
    ((continuous_norm.pow 2).comp_aestronglyMeasurable
      (aemeasurable_ofReal_of_hasLaw (hs qr hqr)).aestronglyMeasurable),
    integral_norm_sq_ofReal_of_hasLaw_stdGaussianReal (hs qr hqr), mul_one]

private lemma indepFun_hSum_hHat {N M M_a K_u : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Fin M_a → Fin K_u → ℕ} {β γ : ∀ p q, Fin (L p q) → ℝ}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ} {s_real : Fin K_u → Fin (N * M) → Ω → ℝ}
    {w : Fin (N * M) → Ω → ℂ} {a b : PathIdx L} (hne : a ≠ b)
    (hh_a : HasLaw (h_hat a.1 a.2.1 a.2.2) (complexNormalMeasure (γ a.1 a.2.1 a.2.2)) P)
    (hε_a : HasLaw (ε a.1 a.2.1 a.2.2)
      (complexNormalMeasure (β a.1 a.2.1 a.2.2 - γ a.1 a.2.1 a.2.2)) P)
    (hh_b : HasLaw (h_hat b.1 b.2.1 b.2.2) (complexNormalMeasure (γ b.1 b.2.1 b.2.2)) P)
    (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P) :
    (fun ω ↦ h_hat a.1 a.2.1 a.2.2 ω + ε a.1 a.2.1 a.2.2 ω) ⟂ᵢ[P] h_hat b.1 b.2.1 b.2.2 := by
  let idx₁ : DlRvIndex N M M_a K_u L := Sum.inl (Sum.inl a)
  let idx₂ : DlRvIndex N M M_a K_u L := Sum.inl (Sum.inr a)
  let idx₃ : DlRvIndex N M M_a K_u L := Sum.inl (Sum.inl b)
  have hnot : idx₃ ∉ ({idx₁, idx₂} : Finset (DlRvIndex N M M_a K_u L)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, idx₁, idx₂, idx₃, not_or]
    exact ⟨fun h ↦ hne (by cases h; rfl), (fun h ↦ by cases h)⟩
  have hS : ∀ x ∈ ({idx₁, idx₂} : Finset (DlRvIndex N M M_a K_u L)),
      AEMeasurable (dlRvFamily h_hat ε s_real w x) P := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [dlRvFamily_hHat_path]; exact hh_a.aemeasurable
    · rw [dlRvFamily_err_path]; exact hε_a.aemeasurable
  let g₁ : (↥({idx₁, idx₂} : Finset (DlRvIndex N M M_a K_u L)) → ℂ) → ℂ := fun f ↦
    f ⟨idx₁, Finset.mem_insert_self _ _⟩ +
      f ⟨idx₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hg₁ : Measurable g₁ := by unfold g₁; fun_prop
  simpa only [g₁, idx₁, idx₂, idx₃, dlRvFamily_hHat_path, dlRvFamily_err_path] using
    indepFun_comp_finset_singleton hindep hnot hS
      (by rw [dlRvFamily_hHat_path]; exact hh_b.aemeasurable) hg₁

private lemma integral_norm_sq_hSum_mul_conj_hHat {N M M_a K_u : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {L : Fin M_a → Fin K_u → ℕ}
    {β γ : ∀ p q, Fin (L p q) → ℝ} {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ}
    {s_real : Fin K_u → Fin (N * M) → Ω → ℝ} {w : Fin (N * M) → Ω → ℂ}
    {a b : PathIdx L} (hne : a ≠ b)
    (hγ_a : 0 ≤ γ a.1 a.2.1 a.2.2) (hγβ_a : γ a.1 a.2.1 a.2.2 ≤ β a.1 a.2.1 a.2.2)
    (hγ_b : 0 ≤ γ b.1 b.2.1 b.2.2)
    (hh_a : HasLaw (h_hat a.1 a.2.1 a.2.2) (complexNormalMeasure (γ a.1 a.2.1 a.2.2)) P)
    (hε_a : HasLaw (ε a.1 a.2.1 a.2.2)
      (complexNormalMeasure (β a.1 a.2.1 a.2.2 - γ a.1 a.2.1 a.2.2)) P)
    (hh_b : HasLaw (h_hat b.1 b.2.1 b.2.2) (complexNormalMeasure (γ b.1 b.2.1 b.2.2)) P)
    (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P) :
    ∫ ω, ‖(h_hat a.1 a.2.1 a.2.2 ω + ε a.1 a.2.1 a.2.2 ω) *
        star (h_hat b.1 b.2.1 b.2.2 ω)‖ ^ 2 ∂P =
      β a.1 a.2.1 a.2.2 * γ b.1 b.2.1 b.2.2 := by
  have hind_pair : (fun ω ↦ ‖h_hat a.1 a.2.1 a.2.2 ω + ε a.1 a.2.1 a.2.2 ω‖ ^ 2) ⟂ᵢ[P]
      (fun ω ↦ ‖h_hat b.1 b.2.1 b.2.2 ω‖ ^ 2) :=
    (indepFun_hSum_hHat hne hh_a hε_a hh_b hindep).comp
      (continuous_norm.pow 2).measurable (continuous_norm.pow 2).measurable
  have hpt : ∀ ω, ‖(h_hat a.1 a.2.1 a.2.2 ω + ε a.1 a.2.1 a.2.2 ω) *
        star (h_hat b.1 b.2.1 b.2.2 ω)‖ ^ 2 =
      ‖h_hat a.1 a.2.1 a.2.2 ω + ε a.1 a.2.1 a.2.2 ω‖ ^ 2 * ‖h_hat b.1 b.2.1 b.2.2 ω‖ ^ 2 :=
    fun _ ↦ by rw [norm_mul, norm_star, mul_pow]
  simp_rw [hpt]
  rw [hind_pair.integral_fun_mul_eq_mul_integral
    ((continuous_norm.pow 2).comp_aestronglyMeasurable
      (hh_a.aemeasurable.aestronglyMeasurable.add hε_a.aemeasurable.aestronglyMeasurable))
    ((continuous_norm.pow 2).comp_aestronglyMeasurable hh_b.aemeasurable.aestronglyMeasurable)]
  have hind_hε : h_hat a.1 a.2.1 a.2.2 ⟂ᵢ[P] ε a.1 a.2.1 a.2.2 := by
    simpa only [dlRvFamily_hHat_path, dlRvFamily_err_path] using
      hindep.indepFun (i := Sum.inl (Sum.inl a)) (j := Sum.inl (Sum.inr a)) (by simp)
  rw [integral_norm_sq_h_sum hγ_a hγβ_a hh_a hε_a hind_hε,
    integral_norm_sq_of_hasLaw_complexNormal hh_b hγ_b]

private lemma integral_hSum_mul_conj_hHat_eq_zero {N M M_a K_u : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {L : Fin M_a → Fin K_u → ℕ}
    {β γ : ∀ p q, Fin (L p q) → ℝ} {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ}
    {s_real : Fin K_u → Fin (N * M) → Ω → ℝ} {w : Fin (N * M) → Ω → ℂ}
    {a b : PathIdx L} (hne : a ≠ b)
    (hh_a : HasLaw (h_hat a.1 a.2.1 a.2.2) (complexNormalMeasure (γ a.1 a.2.1 a.2.2)) P)
    (hε_a : HasLaw (ε a.1 a.2.1 a.2.2)
      (complexNormalMeasure (β a.1 a.2.1 a.2.2 - γ a.1 a.2.1 a.2.2)) P)
    (hh_b : HasLaw (h_hat b.1 b.2.1 b.2.2) (complexNormalMeasure (γ b.1 b.2.1 b.2.2)) P)
    (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P) :
    ∫ ω, (h_hat a.1 a.2.1 a.2.2 ω + ε a.1 a.2.1 a.2.2 ω) *
        star (h_hat b.1 b.2.1 b.2.2 ω) ∂P = 0 :=
  integral_mul_conj_eq_zero_of_indepFun (indepFun_hSum_hHat hne hh_a hε_a hh_b hindep)
    (hh_a.aemeasurable.aestronglyMeasurable.add hε_a.aemeasurable.aestronglyMeasurable)
    hh_b.aemeasurable.aestronglyMeasurable (Or.inr (integral_eq_zero_of_hasLaw_complexNormal hh_b))

/-- Unified pairwise $L^2$-orthogonality of path cross-products
`(h_hat a₁ + ε a₁) * star (h_hat b₁)` and `(h_hat a₂ + ε a₂) * star (h_hat b₂)` for
`a₁ ≠ b₁`, `a₂ ≠ b₂`, `(a₁, b₁) ≠ (a₂, b₂)`. -/
private lemma integral_orthog_pathProd {N M M_a K_u : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : Fin M_a → Fin K_u → ℕ} {β γ : ∀ p q, Fin (L p q) → ℝ}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ} {s_real : Fin K_u → Fin (N * M) → Ω → ℝ}
    {w : Fin (N * M) → Ω → ℂ} {a₁ b₁ a₂ b₂ : PathIdx L}
    (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) (hne : (a₁, b₁) ≠ (a₂, b₂))
    (hγ_a₁ : 0 ≤ γ a₁.1 a₁.2.1 a₁.2.2)
    (hh_a₁ : HasLaw (h_hat a₁.1 a₁.2.1 a₁.2.2) (complexNormalMeasure (γ a₁.1 a₁.2.1 a₁.2.2)) P)
    (hε_a₁ : HasLaw (ε a₁.1 a₁.2.1 a₁.2.2)
      (complexNormalMeasure (β a₁.1 a₁.2.1 a₁.2.2 - γ a₁.1 a₁.2.1 a₁.2.2)) P)
    (hh_b₁ : HasLaw (h_hat b₁.1 b₁.2.1 b₁.2.2) (complexNormalMeasure (γ b₁.1 b₁.2.1 b₁.2.2)) P)
    (hh_a₂ : HasLaw (h_hat a₂.1 a₂.2.1 a₂.2.2) (complexNormalMeasure (γ a₂.1 a₂.2.1 a₂.2.2)) P)
    (hε_a₂ : HasLaw (ε a₂.1 a₂.2.1 a₂.2.2)
      (complexNormalMeasure (β a₂.1 a₂.2.1 a₂.2.2 - γ a₂.1 a₂.2.1 a₂.2.2)) P)
    (hh_b₂ : HasLaw (h_hat b₂.1 b₂.2.1 b₂.2.2) (complexNormalMeasure (γ b₂.1 b₂.2.1 b₂.2.2)) P)
    (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P) :
    ∫ ω, ((h_hat a₁.1 a₁.2.1 a₁.2.2 ω + ε a₁.1 a₁.2.1 a₁.2.2 ω) *
          star (h_hat b₁.1 b₁.2.1 b₁.2.2 ω)) *
        star ((h_hat a₂.1 a₂.2.1 a₂.2.2 ω + ε a₂.1 a₂.2.1 a₂.2.2 ω) *
          star (h_hat b₂.1 b₂.2.1 b₂.2.2 ω)) ∂P = 0 := by
  let idxH (a : PathIdx L) : DlRvIndex N M M_a K_u L := Sum.inl (Sum.inl a)
  let idxE (a : PathIdx L) : DlRvIndex N M M_a K_u L := Sum.inl (Sum.inr a)
  by_cases hc1 : a₁ ≠ a₂ ∧ a₁ ≠ b₂
  · let S : Finset (DlRvIndex N M M_a K_u L) := {idxH a₁, idxE a₁}
    let T : Finset (DlRvIndex N M M_a K_u L) := {idxH b₁, idxH a₂, idxE a₂, idxH b₂}
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]; intro x hxS hxT
      simp only [S, T, Finset.mem_insert, Finset.mem_singleton, idxH, idxE] at hxS hxT
      rcases hxS with rfl | rfl <;> rcases hxT with h | h | h | h <;> cases h
      · exact h₁ rfl
      · exact hc1.1 rfl
      · exact hc1.2 rfl
      · exact hc1.1 rfl
    have hS : ∀ x ∈ S, AEMeasurable (dlRvFamily h_hat ε s_real w x) P := by
      intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [dlRvFamily_hHat_path]; exact hh_a₁.aemeasurable
      · rw [dlRvFamily_err_path]; exact hε_a₁.aemeasurable
    have hT : ∀ x ∈ T, AEMeasurable (dlRvFamily h_hat ε s_real w x) P := by
      intro x hx; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [dlRvFamily_hHat_path]; exact hh_b₁.aemeasurable
      · rw [dlRvFamily_hHat_path]; exact hh_a₂.aemeasurable
      · rw [dlRvFamily_err_path]; exact hε_a₂.aemeasurable
      · rw [dlRvFamily_hHat_path]; exact hh_b₂.aemeasurable
    let g₁ : (↥S → ℂ) → ℂ := fun f ↦ f ⟨idxH a₁, by simp [S]⟩ + f ⟨idxE a₁, by simp [S]⟩
    let g₂ : (↥T → ℂ) → ℂ := fun f ↦ star (f ⟨idxH b₁, by simp [T]⟩) *
      star ((f ⟨idxH a₂, by simp [T]⟩ + f ⟨idxE a₂, by simp [T]⟩) *
        star (f ⟨idxH b₂, by simp [T]⟩))
    have hg₁ : Measurable g₁ := by unfold g₁; fun_prop
    have hg₂ : Measurable g₂ := by unfold g₂; fun_prop
    have hpt : ∀ ω, ((h_hat a₁.1 a₁.2.1 a₁.2.2 ω + ε a₁.1 a₁.2.1 a₁.2.2 ω) *
          star (h_hat b₁.1 b₁.2.1 b₁.2.2 ω)) *
        star ((h_hat a₂.1 a₂.2.1 a₂.2.2 ω + ε a₂.1 a₂.2.1 a₂.2.2 ω) *
          star (h_hat b₂.1 b₂.2.1 b₂.2.2 ω)) =
        g₁ (fun x : ↥S ↦ dlRvFamily h_hat ε s_real w x.1 ω) *
          g₂ (fun x : ↥T ↦ dlRvFamily h_hat ε s_real w x.1 ω) := fun ω ↦ by
      simp only [g₁, g₂, idxH, idxE, dlRvFamily_hHat_path, dlRvFamily_err_path]; ring
    simp_rw [hpt]
    have hg₁_eq : (fun ω ↦ g₁ (fun x : ↥S ↦ dlRvFamily h_hat ε s_real w x.1 ω)) =
        fun ω ↦ h_hat a₁.1 a₁.2.1 a₁.2.2 ω + ε a₁.1 a₁.2.1 a₁.2.2 ω :=
      funext fun ω ↦ by simp only [g₁, idxH, idxE, dlRvFamily_hHat_path, dlRvFamily_err_path]
    rw [(indepFun_comp_finset hindep hdisj hS hT hg₁ hg₂).integral_fun_mul_eq_mul_integral
      (hg₁.comp_aemeasurable (aemeasurable_pi_iff.mpr fun x ↦ hS x.1 x.2)).aestronglyMeasurable
      (hg₂.comp_aemeasurable (aemeasurable_pi_iff.mpr fun x ↦ hT x.1 x.2)).aestronglyMeasurable,
      hg₁_eq, integral_h_sum_eq_zero hh_a₁ hε_a₁, zero_mul]
  · by_cases hc2 : b₁ ≠ a₂ ∧ b₁ ≠ b₂
    · let S : Finset (DlRvIndex N M M_a K_u L) := {idxH a₁, idxE a₁, idxH a₂, idxE a₂, idxH b₂}
      have hnot : idxH b₁ ∉ S := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton, idxH, idxE, not_or]
        exact ⟨fun h ↦ h₁ (by cases h; rfl), (fun h ↦ by cases h),
          fun h ↦ hc2.1 (by cases h; rfl), (fun h ↦ by cases h),
          fun h ↦ hc2.2 (by cases h; rfl)⟩
      have hS : ∀ x ∈ S, AEMeasurable (dlRvFamily h_hat ε s_real w x) P := by
        intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · rw [dlRvFamily_hHat_path]; exact hh_a₁.aemeasurable
        · rw [dlRvFamily_err_path]; exact hε_a₁.aemeasurable
        · rw [dlRvFamily_hHat_path]; exact hh_a₂.aemeasurable
        · rw [dlRvFamily_err_path]; exact hε_a₂.aemeasurable
        · rw [dlRvFamily_hHat_path]; exact hh_b₂.aemeasurable
      let g₁ : (↥S → ℂ) → ℂ := fun f ↦
        (f ⟨idxH a₁, by simp [S]⟩ + f ⟨idxE a₁, by simp [S]⟩) *
          star ((f ⟨idxH a₂, by simp [S]⟩ + f ⟨idxE a₂, by simp [S]⟩) *
            star (f ⟨idxH b₂, by simp [S]⟩))
      have hg₁ : Measurable g₁ := by unfold g₁; fun_prop
      have hpt : ∀ ω, ((h_hat a₁.1 a₁.2.1 a₁.2.2 ω + ε a₁.1 a₁.2.1 a₁.2.2 ω) *
            star (h_hat b₁.1 b₁.2.1 b₁.2.2 ω)) *
          star ((h_hat a₂.1 a₂.2.1 a₂.2.2 ω + ε a₂.1 a₂.2.1 a₂.2.2 ω) *
            star (h_hat b₂.1 b₂.2.1 b₂.2.2 ω)) =
          g₁ (fun x : ↥S ↦ dlRvFamily h_hat ε s_real w x.1 ω) *
            star (dlRvFamily h_hat ε s_real w (idxH b₁) ω) := fun ω ↦ by
        simp only [g₁, idxH, idxE, dlRvFamily_hHat_path, dlRvFamily_err_path]; ring
      simp_rw [hpt]
      exact integral_mul_conj_eq_zero_of_indepFun
        (indepFun_comp_finset_singleton hindep hnot hS
          (by rw [dlRvFamily_hHat_path]; exact hh_b₁.aemeasurable) hg₁)
        (hg₁.comp_aemeasurable (aemeasurable_pi_iff.mpr fun x ↦ hS x.1 x.2)).aestronglyMeasurable
        (by rw [dlRvFamily_hHat_path]; exact hh_b₁.aemeasurable.aestronglyMeasurable)
        (Or.inr (by
          rw [dlRvFamily_hHat_path]; exact integral_eq_zero_of_hasLaw_complexNormal hh_b₁))
    · obtain ⟨rfl, rfl⟩ : b₁ = a₂ ∧ a₁ = b₂ := by
        push Not at hc1 hc2
        by_cases h11 : a₁ = a₂
        · exact (hne (Prod.ext h11 (by
            by_cases hji : b₁ = a₂
            · exact (h₁ (h11.trans hji.symm)).elim
            · exact hc2 hji))).elim
        · have ha₁b₂ : a₁ = b₂ := hc1 h11
          exact ⟨by by_contra hji; exact h₁ (ha₁b₂.trans (hc2 hji).symm), ha₁b₂⟩
      let S : Finset (DlRvIndex N M M_a K_u L) := {idxH a₁, idxE a₁}
      let T : Finset (DlRvIndex N M M_a K_u L) := {idxH b₁, idxE b₁}
      have hdisj : Disjoint S T := by
        rw [Finset.disjoint_left]; intro x hxS hxT
        simp only [S, T, Finset.mem_insert, Finset.mem_singleton, idxH, idxE] at hxS hxT
        rcases hxS with rfl | rfl <;> rcases hxT with h | h <;> cases h <;> exact h₁ rfl
      have hS : ∀ x ∈ S, AEMeasurable (dlRvFamily h_hat ε s_real w x) P := by
        intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [dlRvFamily_hHat_path]; exact hh_a₁.aemeasurable
        · rw [dlRvFamily_err_path]; exact hε_a₁.aemeasurable
      have hT : ∀ x ∈ T, AEMeasurable (dlRvFamily h_hat ε s_real w x) P := by
        intro x hx; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [dlRvFamily_hHat_path]; exact hh_b₁.aemeasurable
        · rw [dlRvFamily_err_path]; exact hε_a₂.aemeasurable
      let g₁ : (↥S → ℂ) → ℂ := fun f ↦
        (f ⟨idxH a₁, by simp [S]⟩ + f ⟨idxE a₁, by simp [S]⟩) * f ⟨idxH a₁, by simp [S]⟩
      let g₂ : (↥T → ℂ) → ℂ := fun f ↦
        star (f ⟨idxH b₁, by simp [T]⟩ + f ⟨idxE b₁, by simp [T]⟩) *
          star (f ⟨idxH b₁, by simp [T]⟩)
      have hg₁ : Measurable g₁ := by unfold g₁; fun_prop
      have hg₂ : Measurable g₂ := by unfold g₂; fun_prop
      have hpt : ∀ ω, ((h_hat a₁.1 a₁.2.1 a₁.2.2 ω + ε a₁.1 a₁.2.1 a₁.2.2 ω) *
            star (h_hat b₁.1 b₁.2.1 b₁.2.2 ω)) *
          star ((h_hat b₁.1 b₁.2.1 b₁.2.2 ω + ε b₁.1 b₁.2.1 b₁.2.2 ω) *
            star (h_hat a₁.1 a₁.2.1 a₁.2.2 ω)) =
          g₁ (fun x : ↥S ↦ dlRvFamily h_hat ε s_real w x.1 ω) *
            g₂ (fun x : ↥T ↦ dlRvFamily h_hat ε s_real w x.1 ω) := fun ω ↦ by
        simp only [g₁, g₂, idxH, idxE, dlRvFamily_hHat_path, dlRvFamily_err_path, star_mul',
          star_star]; ring
      simp_rw [hpt]
      have hg₁_eq : (fun ω ↦ g₁ (fun x : ↥S ↦ dlRvFamily h_hat ε s_real w x.1 ω)) =
          fun ω ↦ (h_hat a₁.1 a₁.2.1 a₁.2.2 ω + ε a₁.1 a₁.2.1 a₁.2.2 ω) *
            h_hat a₁.1 a₁.2.1 a₁.2.2 ω :=
        funext fun ω ↦ by simp only [g₁, idxH, idxE, dlRvFamily_hHat_path, dlRvFamily_err_path]
      have hind_εh : ε a₁.1 a₁.2.1 a₁.2.2 ⟂ᵢ[P] h_hat a₁.1 a₁.2.1 a₁.2.2 := by
        simpa only [idxE, idxH, dlRvFamily_hHat_path, dlRvFamily_err_path] using
          hindep.indepFun (i := idxE a₁) (j := idxH a₁) (by simp [idxE, idxH])
      rw [(indepFun_comp_finset hindep hdisj hS hT hg₁ hg₂).integral_fun_mul_eq_mul_integral
        (hg₁.comp_aemeasurable (aemeasurable_pi_iff.mpr fun x ↦ hS x.1 x.2)).aestronglyMeasurable
        (hg₂.comp_aemeasurable (aemeasurable_pi_iff.mpr fun x ↦ hT x.1 x.2)).aestronglyMeasurable,
        hg₁_eq, integral_h_sum_mul_hHat_eq_zero hγ_a₁ hh_a₁ hε_a₁ hind_εh, zero_mul]

/-- Unified second moment of the AP-aggregated channel cross-product
`∑ p, √(η_{pq'}) [H_{pq} H_hat_{pq'}ᴴ]_{(r,r')}` whenever `q ≠ q' ∨ r' ≠ r`. -/
private lemma integral_norm_sq_apSum_chanProd {N M M_a K_u : ℕ} [NeZero N] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {L : Fin M_a → Fin K_u → ℕ} {η : Fin M_a → Fin K_u → ℝ}
    {β γ : ∀ p q, Fin (L p q) → ℝ} {ℓ : ∀ p q, Fin (L p q) → ℕ} {ν : ∀ p q, Fin (L p q) → ℝ}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ} {s_real : Fin K_u → Fin (N * M) → Ω → ℝ}
    {w : Fin (N * M) → Ω → ℂ} {q q' : Fin K_u} {r r' : Fin (N * M)}
    (hqr : q ≠ q' ∨ r' ≠ r)
    (hη : ∀ p, 0 ≤ η p q')
    (hγ_q : ∀ p i, 0 ≤ γ p q i) (hγβ_q : ∀ p i, γ p q i ≤ β p q i)
    (hγ_q' : ∀ p j, 0 ≤ γ p q' j)
    (hh_q : ∀ p i, HasLaw (h_hat p q i) (complexNormalMeasure (γ p q i)) P)
    (hε_q : ∀ p i, HasLaw (ε p q i) (complexNormalMeasure (β p q i - γ p q i)) P)
    (hh_q' : ∀ p j, HasLaw (h_hat p q' j) (complexNormalMeasure (γ p q' j)) P)
    (hε_q' : ∀ p j, HasLaw (ε p q' j) (complexNormalMeasure (β p q' j - γ p q' j)) P)
    (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P) :
    ∫ ω, ‖∑ p : Fin M_a, (Real.sqrt (η p q') : ℂ) *
        (otfsChannelMatrix N M (L p q) (fun i ↦ h_hat p q i ω + ε p q i ω) (ℓ p q) (ν p q) *
          (otfsChannelMatrix N M (L p q') (fun j ↦ h_hat p q' j ω) (ℓ p q') (ν p q'))ᴴ)
          r r'‖ ^ 2 ∂P =
      ∑ p : Fin M_a, ∑ i : Fin (L p q), ∑ j : Fin (L p q'),
        if (⟨p, q, i⟩ : PathIdx L) = ⟨p, q', j⟩ then 0 else
          η p q' * ‖(otfsPathMatrix N M (ℓ p q i) (ν p q i) *
            (otfsPathMatrix N M (ℓ p q' j) (ν p q' j))ᴴ) r r'‖ ^ 2 *
            β p q i * γ p q' j := by
  have := holderTriple_four_four_two
  let apTerm : Fin M_a → Ω → ℂ := fun p ω ↦ (Real.sqrt (η p q') : ℂ) *
    (otfsChannelMatrix N M (L p q) (fun i ↦ h_hat p q i ω + ε p q i ω) (ℓ p q) (ν p q) *
      (otfsChannelMatrix N M (L p q') (fun j ↦ h_hat p q' j ω) (ℓ p q') (ν p q'))ᴴ) r r'
  have hdiag_zero : ∀ (p : Fin M_a) (i : Fin (L p q)) (j : Fin (L p q')),
      (⟨p, q, i⟩ : PathIdx L) = ⟨p, q', j⟩ →
      (otfsPathMatrix N M (ℓ p q i) (ν p q i) *
        (otfsPathMatrix N M (ℓ p q' j) (ν p q' j))ᴴ) r r' = 0 := by
    intro p i j heq; cases heq
    rcases hqr with hne | hne
    · exact (hne rfl).elim
    · rw [otfsPathMatrix_mul_conjTranspose, Matrix.one_apply_ne hne.symm]
  have hap_expand : ∀ p ω,
      (otfsChannelMatrix N M (L p q) (fun i ↦ h_hat p q i ω + ε p q i ω) (ℓ p q) (ν p q) *
        (otfsChannelMatrix N M (L p q') (fun j ↦ h_hat p q' j ω) (ℓ p q') (ν p q'))ᴴ) r r' =
      ∑ ij ∈ Finset.univ.filter (fun ij : Fin (L p q) × Fin (L p q') ↦
          (⟨p, q, ij.1⟩ : PathIdx L) ≠ ⟨p, q', ij.2⟩),
        (otfsPathMatrix N M (ℓ p q ij.1) (ν p q ij.1) *
          (otfsPathMatrix N M (ℓ p q' ij.2) (ν p q' ij.2))ᴴ) r r' *
          ((h_hat p q ij.1 ω + ε p q ij.1 ω) * star (h_hat p q' ij.2 ω)) := by
    intro p ω
    rw [otfsChannelMatrix_mul_conjTranspose_apply, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hne
    · ring
    · push Not at hne; rw [hdiag_zero p i j hne, mul_zero]
  have hap_mean : ∀ p, ∫ ω, apTerm p ω ∂P = 0 := by
    intro p
    simp only [apTerm, integral_const_mul, hap_expand]
    rw [integral_finset_sum_complex _ _ fun ij _ ↦
      ((memLp_h_sum 2 ENNReal.ofNat_ne_top (hh_q p ij.1) (hε_q p ij.1)).integrable_mul
        (memLp_conj (memLp_of_hasLaw_complexNormal (hh_q' p ij.2) 2
          ENNReal.ofNat_ne_top))).const_mul _,
      Finset.sum_eq_zero fun ij hij ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
        rw [integral_const_mul,
          integral_hSum_mul_conj_hHat_eq_zero hij (hh_q p ij.1) (hε_q p ij.1) (hh_q' p ij.2) hindep,
          mul_zero],
      mul_zero]
  have horth_p : ∀ p₁ ∈ (Finset.univ : Finset (Fin M_a)),
      ∀ p₂ ∈ (Finset.univ : Finset (Fin M_a)), p₁ ≠ p₂ →
      ∫ ω, apTerm p₁ ω * star (apTerm p₂ ω) ∂P = 0 := by
    intro p₁ _ p₂ _ hp
    let S₁ : Finset (DlRvIndex N M M_a K_u L) := chanIdxAP L p₁ q ∪ chanIdxAP L p₁ q'
    let S₂ : Finset (DlRvIndex N M M_a K_u L) := chanIdxAP L p₂ q ∪ chanIdxAP L p₂ q'
    have hdisj : Disjoint S₁ S₂ :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr
            ⟨disjoint_chanIdxAP_of_ne_ap hp q q, disjoint_chanIdxAP_of_ne_ap hp q q'⟩,
          Finset.disjoint_union_right.mpr
            ⟨disjoint_chanIdxAP_of_ne_ap hp q' q, disjoint_chanIdxAP_of_ne_ap hp q' q'⟩⟩
    have hS : ∀ p, ∀ x ∈ (chanIdxAP L p q ∪ chanIdxAP L p q' : Finset (DlRvIndex N M M_a K_u L)),
        AEMeasurable (dlRvFamily h_hat ε s_real w x) P := fun p x hx ↦
      (Finset.mem_union.mp hx).elim
        (fun hx' ↦ aemeasurable_on_chanIdxUser hh_q hε_q x (chanIdxAP_subset_chanIdxUser p q hx'))
        (fun hx' ↦ aemeasurable_on_chanIdxUser hh_q' hε_q' x
          (chanIdxAP_subset_chanIdxUser p q' hx'))
    let g₁ : (↥S₁ → ℂ) → ℂ := fun f ↦ (Real.sqrt (η p₁ q') : ℂ) *
      chanProdEntryFn L ℓ ν p₁ q q' r r' S₁ Finset.subset_union_left Finset.subset_union_right f
    let g₂ : (↥S₂ → ℂ) → ℂ := fun f ↦ (Real.sqrt (η p₂ q') : ℂ) *
      chanProdEntryFn L ℓ ν p₂ q q' r r' S₂ Finset.subset_union_left Finset.subset_union_right f
    have hg₁ : Measurable g₁ :=
      measurable_const.mul (measurable_chanProdEntryFn L ℓ ν p₁ q q' r r' S₁
        Finset.subset_union_left Finset.subset_union_right)
    have hg₂ : Measurable g₂ :=
      measurable_const.mul (measurable_chanProdEntryFn L ℓ ν p₂ q q' r r' S₂
        Finset.subset_union_left Finset.subset_union_right)
    have hind_ap : apTerm p₁ ⟂ᵢ[P] apTerm p₂ := by
      simpa only [apTerm, g₁, g₂, chanProdEntryFn_eval] using
        indepFun_comp_finset hindep hdisj (hS p₁) (hS p₂) hg₁ hg₂
    exact integral_mul_conj_eq_zero_of_indepFun hind_ap
      ((memLp_chanProdEntry 2 4 ENNReal.ofNat_ne_top
        (hh_q p₁) (hε_q p₁) (hh_q' p₁) r r').const_mul _).aestronglyMeasurable
      ((memLp_chanProdEntry 2 4 ENNReal.ofNat_ne_top
        (hh_q p₂) (hε_q p₂) (hh_q' p₂) r r').const_mul _).aestronglyMeasurable
      (Or.inl (hap_mean p₁))
  change ∫ ω, ‖∑ p : Fin M_a, apTerm p ω‖ ^ 2 ∂P = _
  rw [integral_norm_sq_sum_eq_sum_norm_sq_of_orthog Finset.univ apTerm
    (fun p _ ↦ (memLp_chanProdEntry 2 4 ENNReal.ofNat_ne_top
      (hh_q p) (hε_q p) (hh_q' p) r r').const_mul _)
    horth_p]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [apTerm]
  rw [integral_norm_sq_const_mul, norm_sq_ofReal_sqrt (hη p)]
  let S_ne : Finset (Fin (L p q) × Fin (L p q')) :=
    Finset.univ.filter fun ij ↦ (⟨p, q, ij.1⟩ : PathIdx L) ≠ ⟨p, q', ij.2⟩
  let pathTerm : Fin (L p q) × Fin (L p q') → Ω → ℂ := fun ij ω ↦
    (otfsPathMatrix N M (ℓ p q ij.1) (ν p q ij.1) *
      (otfsPathMatrix N M (ℓ p q' ij.2) (ν p q' ij.2))ᴴ) r r' *
      ((h_hat p q ij.1 ω + ε p q ij.1 ω) * star (h_hat p q' ij.2 ω))
  simp_rw [hap_expand p]
  have horth_ij : ∀ ij₁ ∈ S_ne, ∀ ij₂ ∈ S_ne, ij₁ ≠ ij₂ →
      ∫ ω, pathTerm ij₁ ω * star (pathTerm ij₂ ω) ∂P = 0 := by
    intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ hne
    simp only [S_ne, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    have hpt : ∀ ω, pathTerm (i₁, j₁) ω * star (pathTerm (i₂, j₂) ω) =
        ((otfsPathMatrix N M (ℓ p q i₁) (ν p q i₁) *
          (otfsPathMatrix N M (ℓ p q' j₁) (ν p q' j₁))ᴴ) r r' *
          star ((otfsPathMatrix N M (ℓ p q i₂) (ν p q i₂) *
            (otfsPathMatrix N M (ℓ p q' j₂) (ν p q' j₂))ᴴ) r r')) *
        (((h_hat p q i₁ ω + ε p q i₁ ω) * star (h_hat p q' j₁ ω)) *
          star ((h_hat p q i₂ ω + ε p q i₂ ω) * star (h_hat p q' j₂ ω))) := fun _ ↦ by
      simp only [pathTerm, star_mul']; ring
    simp_rw [hpt]
    have hpne : ((⟨p, q, i₁⟩ : PathIdx L), (⟨p, q', j₁⟩ : PathIdx L)) ≠
        (⟨p, q, i₂⟩, ⟨p, q', j₂⟩) := fun h ↦ by
      have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
      cases h1; cases h2; exact hne rfl
    rw [integral_const_mul,
      integral_orthog_pathProd h₁ h₂ hpne (hγ_q p i₁) (hh_q p i₁) (hε_q p i₁)
        (hh_q' p j₁) (hh_q p i₂) (hε_q p i₂) (hh_q' p j₂) hindep, mul_zero]
  rw [integral_norm_sq_sum_eq_sum_norm_sq_of_orthog S_ne pathTerm
    (fun ij _ ↦ (memLp_mul_four
      (memLp_h_sum 4 ENNReal.ofNat_ne_top (hh_q p ij.1) (hε_q p ij.1))
      (memLp_conj (memLp_of_hasLaw_complexNormal (hh_q' p ij.2) 4
        ENNReal.ofNat_ne_top))).const_mul _)
    horth_ij,
    Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases heq : (⟨p, q, i⟩ : PathIdx L) = ⟨p, q', j⟩
  · simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero]
  · simp only [heq, ne_eq, not_false_eq_true, ↓reduceIte, pathTerm]
    rw [integral_norm_sq_const_mul,
      integral_norm_sq_hSum_mul_conj_hHat heq (hγ_q p i) (hγβ_q p i) (hγ_q' p j)
        (hh_q p i) (hε_q p i) (hh_q' p j) hindep]
    ring

/-! ### 3. Exact Eq. (33) — Inter-Symbol Interference (ISI) Variance -/

/-- Exact inter-symbol interference (ISI) variance using the unitary off-diagonal row-$\ell^2$
energy $\tilde{\kappa}_{pq,ij}(r) = \sum_{r' \neq r} |[\mathbf{T}_{pq}^{(i)}
(\mathbf{T}_{pq}^{(j)})^\dagger]_{(r,r')}|^2$:
$\sum_{p=1}^{M_a} \sum_{i=1}^{L_{pq}} \sum_{j \neq i} \eta_{pq} \tilde{\kappa}_{pq,ij}(r)
\beta_{pq,i} \gamma_{pq,j}$. -/
noncomputable def interSymbolInterferenceVarRowL2 (N M : ℕ) {M_a K_u : ℕ}
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (r : Fin (N * M)) : ℝ :=
  ∑ p : Fin M_a, ∑ i : Fin (L p q), ∑ j ∈ Finset.univ.erase i,
    η p q * otfsKappaRowL2 N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r *
      β p q i * γ p q j

/-- Definitional formula for `interSymbolInterferenceVarRowL2`. -/
theorem interSymbolInterferenceVarRowL2_def (N M : ℕ) {M_a K_u : ℕ}
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (r : Fin (N * M)) :
    interSymbolInterferenceVarRowL2 N M L η β γ ℓ ν q r =
      ∑ p : Fin M_a, ∑ i : Fin (L p q), ∑ j ∈ Finset.univ.erase i,
        η p q * otfsKappaRowL2 N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r *
          β p q i * γ p q j := by rfl

/-- Since $\tilde{\kappa}_{pq,ii}(r) = 0$, the off-diagonal sum over $j \neq i$ in
`interSymbolInterferenceVarRowL2` equals the full sum over all $j \in \{1, \ldots, L_{pq}\}$. -/
theorem interSymbolInterferenceVarRowL2_eq_sum_otfsKappaRowL2 (N M : ℕ) [NeZero N] {M_a K_u : ℕ}
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (r : Fin (N * M)) :
    interSymbolInterferenceVarRowL2 N M L η β γ ℓ ν q r =
      ∑ p : Fin M_a, η p q * ∑ i : Fin (L p q), β p q i *
        ∑ j : Fin (L p q),
          otfsKappaRowL2 N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r * γ p q j := by
  rw [interSymbolInterferenceVarRowL2_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ
    (fun j ↦ otfsKappaRowL2 N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r * γ p q j)
    (Finset.mem_univ i),
    otfsKappaRowL2_self_eq_zero, zero_mul, zero_add, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Paper's literal inter-symbol interference variance formula from eq. (33),
using the squared row-sum coefficient $\kappa_{pq,ij}(r)$ rather than $\tilde{\kappa}_{pq,ij}(r)$,
retained for Corollary 1 and comparison with the exact variance. -/
noncomputable def interSymbolInterferenceVarLiteral (N M : ℕ) {M_a K_u : ℕ}
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (r : Fin (N * M)) : ℝ :=
  ∑ p : Fin M_a, ∑ i : Fin (L p q), ∑ j ∈ Finset.univ.erase i,
    η p q * otfsKappa N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r *
      β p q i * γ p q j

/-- Definitional formula for `interSymbolInterferenceVarLiteral`. -/
theorem interSymbolInterferenceVarLiteral_def (N M : ℕ) {M_a K_u : ℕ}
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (r : Fin (N * M)) :
    interSymbolInterferenceVarLiteral N M L η β γ ℓ ν q r =
      ∑ p : Fin M_a, ∑ i : Fin (L p q), ∑ j ∈ Finset.univ.erase i,
        η p q * otfsKappa N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r *
          β p q i * γ p q j := by rfl

/-- Since $\kappa_{pq,ii}(r) = 0$, the off-diagonal sum over $j \neq i$ in
`interSymbolInterferenceVarLiteral` equals the full sum over all $j \in \{1, \ldots, L_{pq}\}$. -/
theorem interSymbolInterferenceVarLiteral_eq_sum_otfsKappa (N M : ℕ) [NeZero N] {M_a K_u : ℕ}
    (L : Fin M_a → Fin K_u → ℕ) (η : Fin M_a → Fin K_u → ℝ)
    (β γ : ∀ p q, Fin (L p q) → ℝ) (ℓ : ∀ p q, Fin (L p q) → ℕ)
    (ν : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) (r : Fin (N * M)) :
    interSymbolInterferenceVarLiteral N M L η β γ ℓ ν q r =
      ∑ p : Fin M_a, η p q * ∑ i : Fin (L p q), β p q i *
        ∑ j : Fin (L p q),
          otfsKappa N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r * γ p q j := by
  rw [interSymbolInterferenceVarLiteral_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ
    (fun j ↦ otfsKappa N M (ℓ p q i) (ℓ p q j) (ν p q i) (ν p q j) r * γ p q j)
    (Finset.mem_univ i),
    otfsKappa_self_eq_zero, zero_mul, zero_add, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact Bochner-integral derivation of the normalized inter-symbol interference (ISI) variance
(repaired eq. (33)):
$\mathbb{E}\bigl[\|\mathbb{I}_{q,1}/\sqrt{\rho_d}\|^2\bigr] =
\sum_{p=1}^{M_a} \sum_{i=1}^{L_{pq}} \sum_{j \neq i} \eta_{pq} \tilde{\kappa}_{pq,ij}(r)
\beta_{pq,i} \gamma_{pq,j}$. -/
theorem integral_norm_sq_isiNormalized_eq_rowL2 {N M M_a K_u : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Fin M_a → Fin K_u → ℕ} {η : Fin M_a → Fin K_u → ℝ}
    {β γ : ∀ p q, Fin (L p q) → ℝ} {ℓ : ∀ p q, Fin (L p q) → ℕ}
    {ν : ∀ p q, Fin (L p q) → ℝ}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ}
    {s_real : Fin K_u → Fin (N * M) → Ω → ℝ} {w : Fin (N * M) → Ω → ℂ}
    {q : Fin K_u} {r : Fin (N * M)}
    (hη : ∀ p, 0 ≤ η p q)
    (hγ_nonneg : ∀ p i, 0 ≤ γ p q i)
    (hγ_le_β : ∀ p i, γ p q i ≤ β p q i)
    (hh_hat : ∀ p i, HasLaw (h_hat p q i) (complexNormalMeasure (γ p q i)) P)
    (hε : ∀ p i, HasLaw (ε p q i) (complexNormalMeasure (β p q i - γ p q i)) P)
    (hs : ∀ r', HasLaw (s_real q r') (gaussianReal 0 1) P)
    (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P) :
    ∫ ω, ‖isiNormalized η
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q'))
        (fun q' r' ↦ (s_real q' r' ω : ℂ)) q r‖ ^ 2 ∂P =
      interSymbolInterferenceVarRowL2 N M L η β γ ℓ ν q r := by
  let I : Finset (Fin K_u × Fin (N * M)) := (Finset.univ.erase r).image (fun r' ↦ (q, r'))
  let C : Fin K_u × Fin (N * M) → Ω → ℂ := fun qr ω ↦
    ∑ p : Fin M_a, (Real.sqrt (η p q) : ℂ) *
      (otfsChannelMatrix N M (L p q) (fun i ↦ h_hat p q i ω + ε p q i ω) (ℓ p q) (ν p q) *
        (otfsChannelMatrix N M (L p q) (fun i ↦ h_hat p q i ω) (ℓ p q) (ν p q))ᴴ) r qr.2
  have hisi_rw : ∀ ω, isiNormalized η
      (fun p q' ↦ otfsChannelMatrix N M (L p q')
        (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
      (fun p q' ↦ otfsChannelMatrix N M (L p q')
        (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q'))
      (fun q' r' ↦ (s_real q' r' ω : ℂ)) q r =
      ∑ qr ∈ I, C qr ω * (s_real qr.1 qr.2 ω : ℂ) := by
    intro ω
    rw [isiNormalized_def, Finset.sum_comm, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [C]; rw [Finset.sum_mul]
  simp_rw [hisi_rw]
  have := holderTriple_eight_eight_four
  have hS_meas := aemeasurable_on_chanIdxUser (s_real := s_real) (w := w) hh_hat hε
  rw [integral_norm_sq_sum_chan_mul_symbols hS_meas (fun qr ↦ notMem_chanIdxUser_inr q _) I C
    (fun qr _ ↦ memLp_finset_sum_p _ _ fun p _ ↦
      (memLp_chanProdEntry 4 8 ENNReal.ofNat_ne_top (hh_hat p) (hε p) (hh_hat p) r qr.2).const_mul
        _)
    (fun qr _ ↦ ⟨fun f ↦ ∑ p : Fin M_a, (Real.sqrt (η p q) : ℂ) *
      chanProdEntryFn L ℓ ν p q q r qr.2 (chanIdxUser L q)
        (chanIdxAP_subset_chanIdxUser p q) (chanIdxAP_subset_chanIdxUser p q) f,
      Finset.measurable_sum _ fun p _ ↦
        measurable_const.mul (measurable_chanProdEntryFn L ℓ ν p q q r qr.2 _ _ _),
      fun ω ↦ Finset.sum_congr rfl fun p _ ↦ by rw [chanProdEntryFn_eval]⟩)
    (fun qr hqr ↦ by rcases Finset.mem_image.mp hqr with ⟨r', _, rfl⟩; exact hs r')
    hindep,
    Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
  have hper_r : ∀ r' ∈ Finset.univ.erase r,
      ∫ ω, ‖C (q, r') ω‖ ^ 2 ∂P =
        ∑ p : Fin M_a, ∑ i : Fin (L p q), ∑ j ∈ Finset.univ.erase i,
          η p q * ‖(otfsPathMatrix N M (ℓ p q i) (ν p q i) *
            (otfsPathMatrix N M (ℓ p q j) (ν p q j))ᴴ) r r'‖ ^ 2 *
            β p q i * γ p q j := by
    intro r' hr'
    rw [integral_norm_sq_apSum_chanProd (Or.inr (Finset.ne_of_mem_erase hr')) hη hγ_nonneg
      hγ_le_β hγ_nonneg hh_hat hε hh_hat hε hindep]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ ((Finset.ne_of_mem_erase hj).symm (by cases h; rfl)).elim
  rw [Finset.sum_congr rfl hper_r, interSymbolInterferenceVarRowL2_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [otfsKappaRowL2_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]

/-! ### 4. Exact Eq. (34) — Inter-User Interference (IUI) Variance -/

/-- Inter-user interference (IUI) variance $\mathbb{E}[|\mathbb{I}_{q,2}/\sqrt{\rho_d}|^2]$ from
eq. (34):
$\sum_{p=1}^{M_a} \sum_{q' \neq q} \sum_{i=1}^{L_{pq}} \sum_{j=1}^{L_{pq'}} \eta_{pq'}
\beta_{pq,i} \gamma_{pq',j}$. -/
noncomputable def interUserInterferenceVar {M_a K_u : ℕ} (L : Fin M_a → Fin K_u → ℕ)
    (η : Fin M_a → Fin K_u → ℝ) (β γ : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) : ℝ :=
  ∑ p : Fin M_a, ∑ q' ∈ Finset.univ.erase q, ∑ i : Fin (L p q), ∑ j : Fin (L p q'),
    η p q' * β p q i * γ p q' j

/-- Definitional formula for `interUserInterferenceVar`. -/
theorem interUserInterferenceVar_def {M_a K_u : ℕ} (L : Fin M_a → Fin K_u → ℕ)
    (η : Fin M_a → Fin K_u → ℝ) (β γ : ∀ p q, Fin (L p q) → ℝ) (q : Fin K_u) :
    interUserInterferenceVar L η β γ q =
      ∑ p : Fin M_a, ∑ q' ∈ Finset.univ.erase q, ∑ i : Fin (L p q), ∑ j : Fin (L p q'),
        η p q' * β p q i * γ p q' j := by rfl

/-- Exact Bochner-integral derivation of eq. (34) for the normalized inter-user
interference (IUI) variance:
$\mathbb{E}\bigl[\|\mathbb{I}_{q,2}/\sqrt{\rho_d}\|^2\bigr] =
\sum_{p=1}^{M_a} \sum_{q' \neq q} \sum_{i=1}^{L_{pq}} \sum_{j=1}^{L_{pq'}}
\eta_{pq'} \beta_{pq,i} \gamma_{pq',j}$. -/
theorem integral_norm_sq_iuiNormalized_eq_interUserInterferenceVar {N M M_a K_u : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Fin M_a → Fin K_u → ℕ} {η : Fin M_a → Fin K_u → ℝ}
    {β γ : ∀ p q, Fin (L p q) → ℝ} {ℓ : ∀ p q, Fin (L p q) → ℕ}
    {ν : ∀ p q, Fin (L p q) → ℝ}
    {h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ}
    {s_real : Fin K_u → Fin (N * M) → Ω → ℝ} {w : Fin (N * M) → Ω → ℂ}
    {q : Fin K_u} {r : Fin (N * M)}
    (hη : ∀ p q', 0 ≤ η p q')
    (hγ_nonneg : ∀ p q' i, 0 ≤ γ p q' i)
    (hγ_le_β : ∀ p q' i, γ p q' i ≤ β p q' i)
    (hh_hat : ∀ p q' i, HasLaw (h_hat p q' i) (complexNormalMeasure (γ p q' i)) P)
    (hε : ∀ p q' i, HasLaw (ε p q' i) (complexNormalMeasure (β p q' i - γ p q' i)) P)
    (hs : ∀ q' r', HasLaw (s_real q' r') (gaussianReal 0 1) P)
    (hindep : iIndepFun (dlRvFamily h_hat ε s_real w) P) :
    ∫ ω, ‖iuiNormalized η
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
        (fun p q' ↦ otfsChannelMatrix N M (L p q')
          (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q'))
        (fun q' r' ↦ (s_real q' r' ω : ℂ)) q r‖ ^ 2 ∂P =
      interUserInterferenceVar L η β γ q := by
  let S_qr : Finset (Fin K_u × Fin (N * M)) := (Finset.univ.erase q) ×ˢ Finset.univ
  let C : Fin K_u × Fin (N * M) → Ω → ℂ := fun qr ω ↦
    ∑ p : Fin M_a, (Real.sqrt (η p qr.1) : ℂ) *
      (otfsChannelMatrix N M (L p q) (fun i ↦ h_hat p q i ω + ε p q i ω) (ℓ p q) (ν p q) *
        (otfsChannelMatrix N M (L p qr.1) (fun j ↦ h_hat p qr.1 j ω) (ℓ p qr.1) (ν p qr.1))ᴴ)
        r qr.2
  have hiui_rw : ∀ ω, iuiNormalized η
      (fun p q' ↦ otfsChannelMatrix N M (L p q')
        (fun i ↦ h_hat p q' i ω + ε p q' i ω) (ℓ p q') (ν p q'))
      (fun p q' ↦ otfsChannelMatrix N M (L p q')
        (fun i ↦ h_hat p q' i ω) (ℓ p q') (ν p q'))
      (fun q' r' ↦ (s_real q' r' ω : ℂ)) q r =
      ∑ qr ∈ S_qr, C qr ω * (s_real qr.1 qr.2 ω : ℂ) := by
    intro ω
    rw [iuiNormalized_def, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [C]; rw [Finset.sum_mul]
  simp_rw [hiui_rw]
  have := holderTriple_eight_eight_four
  have hAll_meas := aemeasurable_on_chanIdxAll (s_real := s_real) (w := w) hh_hat hε
  rw [integral_norm_sq_sum_chan_mul_symbols hAll_meas (fun qr ↦ notMem_chanIdxAll_inr _) S_qr C
    (fun qr _ ↦ memLp_finset_sum_p _ _ fun p _ ↦
      (memLp_chanProdEntry 4 8 ENNReal.ofNat_ne_top (hh_hat p q) (hε p q) (hh_hat p qr.1) r
        qr.2).const_mul _)
    (fun qr _ ↦ ⟨fun f ↦ ∑ p : Fin M_a, (Real.sqrt (η p qr.1) : ℂ) *
      chanProdEntryFn L ℓ ν p q qr.1 r qr.2 (chanIdxAll L)
        (chanIdxAP_subset_chanIdxAll p q) (chanIdxAP_subset_chanIdxAll p qr.1) f,
      Finset.measurable_sum _ fun p _ ↦
        measurable_const.mul (measurable_chanProdEntryFn L ℓ ν p q qr.1 r qr.2 _ _ _),
      fun ω ↦ Finset.sum_congr rfl fun p _ ↦ by rw [chanProdEntryFn_eval]⟩)
    (fun qr _ ↦ hs qr.1 qr.2) hindep]
  have hper_qr : ∀ qr ∈ S_qr,
      ∫ ω, ‖C qr ω‖ ^ 2 ∂P =
        ∑ p : Fin M_a, ∑ i : Fin (L p q), ∑ j : Fin (L p qr.1),
          η p qr.1 * ‖(otfsPathMatrix N M (ℓ p q i) (ν p q i) *
            (otfsPathMatrix N M (ℓ p qr.1 j) (ν p qr.1 j))ᴴ) r qr.2‖ ^ 2 *
            β p q i * γ p qr.1 j := by
    intro ⟨q', r'⟩ hqr
    have hqq' : q ≠ q' := (Finset.ne_of_mem_erase (Finset.mem_product.mp hqr).1).symm
    rw [integral_norm_sq_apSum_chanProd (Or.inl hqq') (fun p ↦ hη p q') (hγ_nonneg · q)
      (hγ_le_β · q) (hγ_nonneg · q') (hh_hat · q) (hε · q) (hh_hat · q') (hε · q') hindep]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦
        ite_eq_right_iff.mpr fun h ↦ (hqq' (by cases h; rfl)).elim
  rw [Finset.sum_congr rfl hper_qr, Finset.sum_product, interUserInterferenceVar_def]
  have hswap :
      (∑ q' ∈ Finset.univ.erase q, ∑ r' : Fin (N * M), ∑ p : Fin M_a, ∑ i : Fin (L p q),
          ∑ j : Fin (L p q'),
            η p q' * ‖(otfsPathMatrix N M (ℓ p q i) (ν p q i) *
              (otfsPathMatrix N M (ℓ p q' j) (ν p q' j))ᴴ) r r'‖ ^ 2 *
              β p q i * γ p q' j) =
      ∑ q' ∈ Finset.univ.erase q, ∑ p : Fin M_a, ∑ i : Fin (L p q), ∑ j : Fin (L p q'),
        η p q' * β p q i * γ p q' j := by
    refine Finset.sum_congr rfl fun q' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfac :
        (∑ r' : Fin (N * M),
            η p q' * ‖(otfsPathMatrix N M (ℓ p q i) (ν p q i) *
              (otfsPathMatrix N M (ℓ p q' j) (ν p q' j))ᴴ) r r'‖ ^ 2 *
              β p q i * γ p q' j) =
          (η p q' * β p q i * γ p q' j) *
            ∑ r' : Fin (N * M),
              ‖(otfsPathMatrix N M (ℓ p q i) (ν p q i) *
                (otfsPathMatrix N M (ℓ p q' j) (ν p q' j))ᴴ) r r'‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r' _ ↦ by ring
    rw [hfac, sum_norm_sq_otfsPathMatrix_mul_conjTranspose_eq_one, mul_one]
  rw [hswap, Finset.sum_comm]

end Papers.arxiv_2203_07588
