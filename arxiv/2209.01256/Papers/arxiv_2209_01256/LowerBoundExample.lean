module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ibrahim Ekren, Xin Zhang,
   "A PDE approach for regret bounds under partial monitoring", arXiv:2209.01256,
   https://arxiv.org/abs/2209.01256. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01256.GaussianHeatExtrema
public import Papers.arxiv_2209_01256.LowerBound

/-!
# Uniform Adversary and Orabona–Pál Lower Bound (Example 5.1)

Formalization of Example 5.1 of Bayraktar, Ekren, and Zhang, *A PDE approach for regret bounds
under partial monitoring* (`arXiv:2209.01256v1`, `arXiv:2209.01256`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2209_01256.uniformAdv`, `Papers.arxiv_2209_01256.uniformAdv_apply`,
  `Papers.arxiv_2209_01256.hatAdv_uniformAdv_true`,
  `Papers.arxiv_2209_01256.uniformAdv_isBalanced`: uniform adversary distribution over
  $\{0, 1\}^K$ and verification that it is balanced.
- `Papers.arxiv_2209_01256.stepSecondMoment_uniformAdv`,
  `Papers.arxiv_2209_01256.trace_mul_stepSecondMoment_uniformAdv`: exact second-moment matrix
  $\frac{1}{4} e_{\{i\}^c} e_{\{i\}^c}^\top + \frac{1}{4}(I_K - e_i e_i^\top)$ and trace identity
  $\mathrm{Tr}(H M(i, a^{\mathrm{unif}})) = \frac{1}{4}\mathrm{Tr}(H)$.
- `Papers.arxiv_2209_01256.heatMaxPotential_quarter_isSimplePDESubsolution`,
  `Papers.arxiv_2209_01256.example_lowerBound_orabona_pal`: backward heat potential $\phi_{1/4}$
  subsolution verification and Orabona–Pál lower bound
  $\liminf_{T \to \infty} T^{-1/2} v_T(\delta_0) \ge 0.065\sqrt{\log K} - 0.35$ (Example 5.1).

## Source correspondence

- `BEZ_verification_sep1.tex` (`arXiv:2209.01256v1`):
  Sec. 5, Example 5.1 (L813–830).

## Formalization notes

See `Papers/arxiv_2209_01256/README.md` (`## Formalization Notes`, item 4) and `Errata.lean` for
the exact uniform second-moment matrix
$\frac{1}{4} e_{\{i\}^c} e_{\{i\}^c}^\top + \frac{1}{4}(I_K - e_i e_i^\top)$ corrected from
L816 of `BEZ_verification_sep1.tex`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology NNReal ENNReal InnerProductSpace BigOperators

namespace Papers.arxiv_2209_01256

private abbrev E (K : ℕ) : Type := EuclideanSpace ℝ (Fin K)
private abbrev Prob (K : ℕ) : Type := ProbabilityMeasure (EuclideanSpace ℝ (Fin K))
private abbrev Meas (K : ℕ) : Type := Measure (EuclideanSpace ℝ (Fin K))

private lemma integral_finsetSum_eq_lbEx {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Uniform Adversary and Orabona–Pál Lower Bound (Example 5.1) -/

section HeatExampleLowerBound

/-- Uniform adversary distribution over $2^{[K]}$, assigning probability $2^{-K}$ to every subset
$j \subseteq [K]$. -/
@[expose] def uniformAdv (K : ℕ) : AdvDist K :=
  ⟨fun _ ↦ ((2 : ℝ) ^ K)⁻¹, ⟨fun _ ↦ by positivity, by
    simp [Fintype.card_finset, Fintype.card_fin]⟩⟩

/-- Pointwise mass formula for `uniformAdv K`. -/
@[simp, grind =]
lemma uniformAdv_apply (K : ℕ) (j : Finset (Fin K)) :
    (uniformAdv K).1 j = ((2 : ℝ) ^ K)⁻¹ := rfl

private lemma two_mul_card_filter_mem {K : ℕ} (S : Finset (Finset (Fin K))) (k : Fin K)
    (hS : ∀ j, j ∈ S ↔ symmDiff j {k} ∈ S) :
    2 * (S.filter (fun j ↦ k ∈ j)).card = S.card ∧
    2 * (S.filter (fun j ↦ k ∉ j)).card = S.card := by
  have heq : (S.filter (fun j ↦ k ∈ j)).card = (S.filter (fun j ↦ k ∉ j)).card :=
    Finset.card_bij (fun j _ ↦ symmDiff j {k})
      (fun j hj ↦ by
        simp only [Finset.mem_filter] at hj ⊢
        exact ⟨(hS j).mp hj.1, by simp [Finset.mem_symmDiff, hj.2]⟩)
      (fun _ _ _ _ h ↦ by
        simpa [symmDiff_symmDiff_cancel_right] using congrArg (fun s ↦ symmDiff s {k}) h)
      (fun j hj ↦ by
        simp only [Finset.mem_filter] at hj
        exact ⟨symmDiff j {k}, Finset.mem_filter.mpr
          ⟨(hS _).mpr (by simpa [symmDiff_symmDiff_cancel_right] using hj.1),
            by simp [Finset.mem_symmDiff, hj.2]⟩, by simp [symmDiff_symmDiff_cancel_right]⟩)
  have htot := Finset.card_filter_add_card_filter_not (s := S) (p := fun j ↦ k ∈ j)
  omega

/-- Under `uniformAdv K`, the positive-signal marginal probability satisfies
$\hat{a}^{\mathrm{unif}}(i) = 1/2$ for every $i \in [K]$. -/
lemma hatAdv_uniformAdv_true {K : ℕ} (i : Fin K) :
    hatAdv (uniformAdv K) (i, true) = 1 / 2 := by
  rw [hatAdv_true]; simp only [uniformAdv_apply, Finset.sum_const, nsmul_eq_mul]
  have hcard := (two_mul_card_filter_mem (Finset.univ : Finset (Finset (Fin K))) i
    (fun _ ↦ by simp)).1
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hcard
  have hcast : (2 : ℝ) * ((Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j)).card : ℝ) =
      (2 : ℝ) ^ K := by exact_mod_cast hcard
  field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ K).ne']; linarith

/-- The uniform adversary distribution `uniformAdv K` is balanced. -/
theorem uniformAdv_isBalanced (K : ℕ) : IsBalancedAdv (uniformAdv K) :=
  ⟨1 / 2, fun i ↦ hatAdv_uniformAdv_true i⟩

/-- Exact second-moment matrix of `uniformAdv K` at action `i`:
$M(i, a^{\mathrm{unif}}) = \frac{1}{4} e_{\{i\}^c} e_{\{i\}^c}^\top +
\frac{1}{4}(I_K - e_i e_i^\top)$. -/
theorem stepSecondMoment_uniformAdv {K : ℕ} (i : Fin K) :
    stepSecondMoment i (uniformAdv K) =
      (1 / 4 : ℝ) • Matrix.vecMulVec (subsetVec K ({i}ᶜ)).ofLp (subsetVec K ({i}ᶜ)).ofLp +
      (1 / 4 : ℝ) • ((1 : Matrix (Fin K) (Fin K) ℝ) -
        Matrix.vecMulVec (basisVec K i).ofLp (basisVec K i).ofLp) := by
  ext p q
  rw [stepSecondMoment_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Finset (Fin K) ↦ i ∈ j)]
  have hpos_2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  let S₀ : Finset (Finset (Fin K)) := Finset.univ.filter (fun j ↦ i ∉ j)
  let g : Finset (Fin K) → ℝ := fun j ↦
    ((2 : ℝ) ^ K)⁻¹ * ((if p ∈ j then (1 : ℝ) else 0) * (if q ∈ j then 1 else 0))
  have hcompl_eq : (∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j),
      (uniformAdv K).1 j * (if i ∈ j then
        (if p ∈ Finset.univ \ j then (1 : ℝ) else 0) * (if q ∈ Finset.univ \ j then 1 else 0)
      else (if p ∈ j then (1 : ℝ) else 0) * (if q ∈ j then 1 else 0))) = ∑ j ∈ S₀, g j :=
    Finset.sum_bij (fun j _ ↦ jᶜ)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [Finset.mem_compl] using (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ compl_injective h)
      (fun j hj ↦ ⟨jᶜ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [Finset.mem_compl] using (Finset.mem_filter.mp hj).2⟩, compl_compl j⟩)
      (fun j hj ↦ by
        rw [uniformAdv_apply,
          ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_filter.mp hj).2).elim]; rfl)
  have hnot_eq : (∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j),
      (uniformAdv K).1 j * (if i ∈ j then
        (if p ∈ Finset.univ \ j then (1 : ℝ) else 0) * (if q ∈ Finset.univ \ j then 1 else 0)
      else (if p ∈ j then (1 : ℝ) else 0) * (if q ∈ j then 1 else 0))) = ∑ j ∈ S₀, g j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [uniformAdv_apply, ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_filter.mp hj).2 h).elim]
  rw [hcompl_eq, hnot_eq, ← two_mul]
  have hcard_S₀ : 2 * S₀.card = 2 ^ K := by
    have h := (two_mul_card_filter_mem
      (Finset.univ : Finset (Finset (Fin K))) i (fun _ ↦ by simp)).2
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h; exact h
  simp only [g, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
    Matrix.one_apply, smul_eq_mul, subsetVec_apply, Finset.mem_compl, Finset.mem_singleton,
    basisVec_apply]
  by_cases hpi : p = i
  · subst hpi; rw [Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]]
    by_cases hpq : p = q <;> simp [hpq, ne_comm]
  · by_cases hqi : q = i
    · subst hqi
      rw [Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]]; simp [hpi]
    · let S₁ : Finset (Finset (Fin K)) := S₀.filter (fun j ↦ p ∈ j)
      have hcard_S₁ : 2 * S₁.card = S₀.card :=
        (two_mul_card_filter_mem S₀ p fun j ↦ by
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff,
            Finset.mem_singleton, Ne.symm hpi]; tauto).1
      by_cases hpq : p = q
      · subst hpq
        rw [Finset.sum_congr rfl fun j _ ↦ show _ = if p ∈ j then ((2 : ℝ) ^ K)⁻¹ else 0 by
              by_cases hp : p ∈ j <;> simp [hp],
          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have h4 : (4 : ℝ) * (S₁.card : ℝ) = (2 : ℝ) ^ K := by
          exact_mod_cast (by omega : 4 * S₁.card = 2 ^ K)
        simp only [hpi, not_false_eq_true, ↓reduceIte, mul_one, mul_zero, sub_zero]
        field_simp [hpos_2K.ne']; linarith
      · let S₂ : Finset (Finset (Fin K)) := S₁.filter (fun j ↦ q ∈ j)
        have hcard_S₂ : 2 * S₂.card = S₁.card :=
          (two_mul_card_filter_mem S₁ q fun j ↦ by
            simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff,
              Finset.mem_singleton, Ne.symm hqi, hpq]; tauto).1
        rw [Finset.sum_congr rfl fun j _ ↦
              show _ = if p ∈ j then (if q ∈ j then ((2 : ℝ) ^ K)⁻¹ else 0) else 0 by
              by_cases hp : p ∈ j <;> by_cases hq : q ∈ j <;> simp [hp, hq],
          ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have h8 : (8 : ℝ) * (S₂.card : ℝ) = (2 : ℝ) ^ K := by
          exact_mod_cast (by omega : 8 * S₂.card = 2 ^ K)
        simp only [hpi, hqi, hpq, not_false_eq_true, ↓reduceIte, mul_one, mul_zero, sub_zero,
          add_zero]; field_simp [hpos_2K.ne']; linarith

/-- For any symmetric matrix $H$ annihilating $\mathbf{1}$, the uniform-adversary diffusion
trace satisfies $\mathrm{Tr}(H M(i, a^{\mathrm{unif}})) = \frac{1}{4}\mathrm{Tr}(H)$. -/
theorem trace_mul_stepSecondMoment_uniformAdv {K : ℕ} {H : Matrix (Fin K) (Fin K) ℝ}
    (hH_symm : H.IsSymm) (hH_ones : Matrix.toEuclideanLin H (onesVec K) = 0) (i : Fin K) :
    Matrix.trace (H * stepSecondMoment i (uniformAdv K)) = (1 / 4 : ℝ) * Matrix.trace H := by
  have htr_vec : ∀ v : E K, Matrix.trace (H * Matrix.vecMulVec v.ofLp v.ofLp) =
      dotProduct v.ofLp (H.mulVec v.ofLp) := fun v ↦ by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
      Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [stepSecondMoment_uniformAdv, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_sub, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_sub, smul_eq_mul, smul_eq_mul, htr_vec, htr_vec]
  have hcompl_vec : (subsetVec K ({i}ᶜ)).ofLp = (onesVec K).ofLp - (basisVec K i).ofLp := by
    ext k; simp only [Pi.sub_apply, subsetVec_apply, Finset.mem_compl, Finset.mem_singleton,
      onesVec_apply, basisVec_apply]; by_cases hk : k = i <;> simp [hk]
  have hH1 : H.mulVec (onesVec K).ofLp = 0 := by
    ext k; simpa [Matrix.toLpLin_apply] using congrFun (congrArg WithLp.ofLp hH_ones) k
  have hdot1 : dotProduct (onesVec K).ofLp (H.mulVec (basisVec K i).ofLp) = 0 := by
    rw [show dotProduct (onesVec K).ofLp (H.mulVec (basisVec K i).ofLp) =
        dotProduct (basisVec K i).ofLp (H.mulVec (onesVec K).ofLp) by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        rw [hH_symm.apply p q]; ring, hH1, dotProduct_zero]
  rw [hcompl_vec, Matrix.mulVec_sub, hH1, zero_sub, sub_dotProduct, dotProduct_neg,
    dotProduct_neg, hdot1, neg_zero, zero_sub, neg_neg]; ring

/-- The backward heat potential $\phi_{1/4}$ paired with the constant uniform adversary strategy
`uniformAdv K` satisfies `IsSimplePDESubsolution`. -/
theorem heatMaxPotential_quarter_isSimplePDESubsolution {K : ℕ} (hK : 0 < K) :
    IsSimplePDESubsolution (heatMaxPotential (K := K) (1 / 4)) (fun _ ↦ uniformAdv K) := by
  have hq : (0 : ℝ) < 1 / 4 := by norm_num
  refine ⟨fun _ _ ↦ uniformAdv_isBalanced K,
    fun t ht ↦ (contDiff_heatMaxPotential hK hq ht.2).of_le (by norm_num),
    fun t ht x ↦ (hasDerivAt_heatMaxPotential hK hq ht.2 x).differentiableAt, ?_,
    fun x ↦ by rw [heatMaxPotential_one hK (1 / 4) x, maxCoord_def]; split_ifs; exact le_rfl,
    fun t _ x c ↦ by simpa [onesVec_def] using heatMaxPotential_add_smul_ones hK hq t c x⟩
  intro t ht x i
  have hcd2 : ContDiff ℝ 2 (heatMaxPotential (K := K) (1 / 4) t) :=
    (contDiff_heatMaxPotential hK hq ht.2).of_le (by norm_num)
  have hones := hessianMatrix_mulVec_onesVec_eq_zero hcd2
    (fun y c ↦ by simpa [onesVec_def] using heatMaxPotential_add_smul_ones hK hq t c y) x
  rw [(hasDerivAt_heatMaxPotential hK hq ht.2 x).deriv, ← trace_hessianMatrix_eq_laplacian,
    trace_mul_stepSecondMoment_uniformAdv (isSymm_hessianMatrix hcd2.contDiffAt) hones i]
  linarith

private lemma heatMaxPotential_quarter_hasDerivativeGrowth {K : ℕ} (hK : 0 < K) :
    ∃ C > 0, HasDerivativeGrowth (heatMaxPotential (K := K) (1 / 4)) C := by
  have hq : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨C, hC0, hbounds⟩ := exists_heatMaxPotential_deriv_bounds (K := K) hK hq
  refine ⟨C, hC0, hC0,
    (continuousOn_heatMaxPotential hK hq).mono (Set.prod_mono Set.Icc_subset_Iic_self Subset.rfl),
    ⟨1, one_pos, ((contDiffOn_heatMaxPotential hK hq).mono
      (Set.prod_mono Set.Ioo_subset_Iio_self Subset.rfl)).of_le (by norm_num)⟩, hbounds⟩

private lemma exp_step_weighted_le {K : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (w : Fin K → ℝ) (hW : 0 < ∑ i : Fin K, w i) (j : Finset (Fin K)) :
    ∑ i : Fin K, (w i / ∑ r, w r) * ∑ r : Fin K, w r * Real.exp (η * stepVec i j r) ≤
      Real.exp (η ^ 2) * ∑ r : Fin K, w r := by
  set W : ℝ := ∑ r : Fin K, w r; set P : ℝ := ∑ r ∈ j, w r
  have hfj : Finset.univ.filter (fun r : Fin K ↦ r ∈ j) = j := by ext r; simp
  have hnot : ∑ r ∈ Finset.univ.filter (fun r : Fin K ↦ r ∉ j), w r = W - P := by
    rw [show Finset.univ.filter (fun r : Fin K ↦ r ∉ j) = Finset.univ \ j by ext r; simp]
    linarith [Finset.sum_sdiff (Finset.subset_univ j) (f := w)]
  have hmem_in : ∀ i ∈ j, ∑ r : Fin K, w r * Real.exp (η * stepVec i j r) =
      P + Real.exp (-η) * (W - P) := fun i hi ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin K ↦ r ∈ j), hfj]
    congr 1
    · exact Finset.sum_congr rfl fun r hr ↦ by
        rw [stepVec_of_mem hi, PiLp.neg_apply, subsetVec_apply]; simp [hr]
    · rw [← hnot, Finset.mul_sum]; exact Finset.sum_congr rfl fun r hr ↦ by
        rw [stepVec_of_mem hi, PiLp.neg_apply, subsetVec_apply]
        simp [(Finset.mem_filter.mp hr).2, mul_comm]
  have hnot_in : ∀ i ∉ j, ∑ r : Fin K, w r * Real.exp (η * stepVec i j r) =
      Real.exp η * P + (W - P) := fun i hi ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin K ↦ r ∈ j), hfj]
    congr 1
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r hr ↦ by
        rw [stepVec_of_not_mem hi, subsetVec_apply]; simp [hr, mul_comm]
    · rw [← hnot]; exact Finset.sum_congr rfl fun r hr ↦ by
        rw [stepVec_of_not_mem hi, subsetVec_apply]; simp [(Finset.mem_filter.mp hr).2]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin K ↦ i ∈ j), hfj,
    show ∑ i ∈ j, (w i / W) * ∑ r : Fin K, w r * Real.exp (η * stepVec i j r) =
      (P / W) * (P + Real.exp (-η) * (W - P)) by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [hmem_in i hi], ← Finset.sum_mul, ← Finset.sum_div],
    show ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ i ∉ j),
      (w i / W) * ∑ r : Fin K, w r * Real.exp (η * stepVec i j r) =
      ((W - P) / W) * (Real.exp η * P + (W - P)) by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [hnot_in i (Finset.mem_filter.mp hi).2],
        ← Finset.sum_mul, ← Finset.sum_div, hnot],
    show (P / W) * (P + Real.exp (-η) * (W - P)) +
      ((W - P) / W) * (Real.exp η * P + (W - P)) =
      W + (P * (W - P) / W) * (Real.exp η + Real.exp (-η) - 2) by field_simp [hW.ne']; ring]
  have hexp_pos : Real.exp η ≤ 1 + η + 2 * η ^ 2 :=
    (by rw [← inv_inv (Real.exp η), ← Real.exp_neg]
        exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (-η)]) :
      Real.exp η ≤ (1 - η)⁻¹).trans
      ((inv_le_iff_one_le_mul₀' (by linarith)).mpr (by nlinarith [sq_nonneg η]))
  have hexp_neg : Real.exp (-η) ≤ 1 - η + η ^ 2 :=
    (by rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp η]) :
      Real.exp (-η) ≤ (1 + η)⁻¹).trans
      ((inv_le_iff_one_le_mul₀' (by linarith)).mpr (by nlinarith [sq_nonneg η]))
  have hexp_ge2 : 0 ≤ Real.exp η + Real.exp (-η) - 2 := by
    have h1 : Real.exp (η / 2) ^ 2 = Real.exp η := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : Real.exp (-(η / 2)) ^ 2 = Real.exp (-η) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h3 : Real.exp (η / 2) * Real.exp (-(η / 2)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [sq_nonneg (Real.exp (η / 2) - Real.exp (-(η / 2)))]
  have hterm : (P * (W - P) / W) * (Real.exp η + Real.exp (-η) - 2) ≤ η ^ 2 * W :=
    (mul_le_mul ((div_le_iff₀ hW).mpr (by nlinarith [sq_nonneg (W - 2 * P)]) :
        P * (W - P) / W ≤ W / 4)
      (by nlinarith [sq_nonneg η] : Real.exp η + Real.exp (-η) - 2 ≤ 4 * η ^ 2)
      hexp_ge2 (by positivity)).trans_eq (by ring)
  nlinarith [Real.add_one_le_exp (η ^ 2)]

private lemma expWeights_valueFun_le {K : ℕ} (hK : 0 < K) {η C₀ : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hC₀ : 0 < C₀) :
    ∀ (k : ℕ) (m : Prob K),
      Integrable (maxCoord (K := K)) (m : Meas K) →
      (∀ r : Fin K, Integrable (fun x : E K ↦ Real.exp (η * x r)) (m : Meas K)) →
      η * valueFun k m + 1 - Real.log C₀ ≤
        (Real.exp ((k : ℝ) * η ^ 2) / C₀) * ∑ r : Fin K, ∫ x, Real.exp (η * x r) ∂(m : Meas K)
  | 0, m, hm_max, hm_exp => by
      have : IsProbabilityMeasure (m : Meas K) := m.prop
      have hv0 : valueFun 0 m = ∫ x, maxCoord x ∂(m : Meas K) :=
        sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using abs_valueFun_sub_le hK 0 m hm_max))
      rw [hv0, Nat.cast_zero, zero_mul, Real.exp_zero,
        show η * (∫ x, maxCoord x ∂(m : Meas K)) + 1 - Real.log C₀ =
          ∫ x, (η * maxCoord x + (1 - Real.log C₀)) ∂(m : Meas K) by
            rw [integral_add (hm_max.const_mul η) (integrable_const _),
              MeasureTheory.integral_const_mul, MeasureTheory.integral_const, probReal_univ,
              smul_eq_mul, one_mul]; ring,
        show 1 / C₀ * ∑ r : Fin K, ∫ x, Real.exp (η * x r) ∂(m : Meas K) =
          ∫ x, (1 / C₀) * ∑ r : Fin K, Real.exp (η * x r) ∂(m : Meas K) by
            rw [MeasureTheory.integral_const_mul,
              integral_finsetSum_eq_lbEx Finset.univ _ fun r _ ↦ hm_exp r]]
      refine integral_mono ((hm_max.const_mul η).add (integrable_const _))
        ((integrable_finsetSum Finset.univ fun r _ ↦ hm_exp r).const_mul (1 / C₀)) fun x ↦ ?_
      obtain ⟨i, hi⟩ := exists_eq_maxCoord hK x
      have h1 : η * maxCoord x + (1 - Real.log C₀) ≤ (1 / C₀) * Real.exp (η * x i) := by
        have := Real.add_one_le_exp (η * maxCoord x - Real.log C₀)
        rw [hi, Real.exp_sub, Real.exp_log hC₀] at this; rw [hi, one_div_mul_eq_div]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (f := fun r : Fin K ↦ Real.exp (η * x r)) (fun _ _ ↦ (Real.exp_pos _).le)
        (Finset.mem_univ i)) (by positivity))
  | k + 1, m, hm_max, hm_exp => by
      have : IsProbabilityMeasure (m : Meas K) := m.prop
      let w : Fin K → ℝ := fun r ↦ ∫ x, Real.exp (η * x r) ∂(m : Meas K)
      have hw_pos : ∀ r : Fin K, 0 < w r := fun r ↦
        (MeasureTheory.integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
          (hm_exp r)).mpr (by rw [show Function.support (fun x : E K ↦ Real.exp (η * x r)) =
            Set.univ from Set.eq_univ_of_forall fun _ ↦ (Real.exp_pos _).ne']; simp)
      have hW_pos : 0 < ∑ r : Fin K, w r :=
        Finset.sum_pos (fun r _ ↦ hw_pos r) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      let b₀ : ForecasterDist K := ⟨fun i ↦ w i / ∑ r, w r,
        ⟨fun i ↦ div_nonneg (hw_pos i).le hW_pos.le,
          by rw [← Finset.sum_div]; exact div_self hW_pos.ne'⟩⟩
      have hexp_sh : ∀ (v : E K) (r : Fin K),
          Integrable (fun x : E K ↦ Real.exp (η * x r)) (shiftMeasure m v : Meas K) ∧
          (∫ x, Real.exp (η * x r) ∂(shiftMeasure m v : Meas K)) = w r * Real.exp (η * v r) :=
        fun v r ↦ by
          have hcont : Continuous (fun x : E K ↦ Real.exp (η * x r)) := by fun_prop
          have heq : (fun x : E K ↦ Real.exp (η * (x + v) r)) =
              fun x ↦ Real.exp (η * x r) * Real.exp (η * v r) := funext fun x ↦ by
            simp [PiLp.add_apply, mul_add, Real.exp_add]
          exact ⟨by
              rw [toMeasure_shiftMeasure, integrable_map_measure hcont.aestronglyMeasurable
                (continuous_add_const v).measurable.aemeasurable]
              change Integrable (fun x : E K ↦ Real.exp (η * (x + v) r)) (m : Meas K)
              rw [heq]; exact (hm_exp r).mul_const _,
            by rw [integral_shiftMeasure m v hcont.aestronglyMeasurable, heq,
                MeasureTheory.integral_mul_const]⟩
      have hexp_up : ∀ (a : AdvDist K) (y : Signal K) (r : Fin K),
          Integrable (fun x : E K ↦ Real.exp (η * x r)) (updateBelief m a y : Meas K) :=
        fun a y r ↦ by
          by_cases hy0 : hatAdv a y = 0
          · rw [toMeasure_updateBelief_eq_zero m hy0]; exact integrable_dirac (by simp)
          · rw [toMeasure_updateBelief_of_ne_zero m hy0]
            exact integrable_finsetSum_measure.mpr fun j _ ↦
              (hexp_sh (stepVec y.1 j) r).1.smul_measure ENNReal.ofReal_ne_top
      have hsum_ba : ∀ (b : ForecasterDist K) (a : AdvDist K),
          ∑ y : Signal K, b.1 y.1 * hatAdv a y = 1 := fun b a ↦ by
        rw [sum_signal]; simp_rw [← mul_add, hatAdv_true, hatAdv_false,
          Finset.sum_filter_add_sum_filter_not, a.2.2, mul_one, b.2.2]
      set B : ℝ := (∫ x, |maxCoord x| ∂(m : Meas K)) + Real.sqrt K + (k : ℝ) * Real.sqrt K
      have hval_abs : ∀ (a : AdvDist K) (y : Signal K), |valueFun k (updateBelief m a y)| ≤ B :=
        fun a y ↦ by
          have hv := abs_valueFun_sub_le hK k (updateBelief m a y)
            (integrable_maxCoord_updateBelief hm_max a y)
          have hi : |∫ x, maxCoord x ∂(updateBelief m a y : Meas K)| ≤
              (∫ x, |maxCoord x| ∂(m : Meas K)) + Real.sqrt K := by
            by_cases hy0 : hatAdv a y = 0
            · rw [toMeasure_updateBelief_eq_zero m hy0, integral_dirac, maxCoord_zero, abs_zero]
              linarith [integral_nonneg (μ := (m : Meas K)) fun x ↦ abs_nonneg (maxCoord x),
                Real.sqrt_nonneg K]
            · have hy_pos := lt_of_le_of_ne (hatAdv_nonneg a y) (Ne.symm hy0)
              rw [integral_updateBelief_of_pos m hy_pos fun j _ ↦
                (integrable_maxCoord_shiftMeasure_iff m (stepVec y.1 j)).mpr hm_max]
              refine (Finset.abs_sum_le_sum_abs _ _).trans
                ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (by
                  rw [← Finset.sum_mul, ← Finset.sum_div, ← hatAdv_def, div_self hy0, one_mul]))
              rw [abs_mul, abs_of_nonneg (div_nonneg (a.2.nonneg j) hy_pos.le)]
              refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (a.2.nonneg j) hy_pos.le)
              rw [integral_shiftMeasure m _ (continuous_maxCoord K).aestronglyMeasurable]
              refine MeasureTheory.abs_integral_le_integral_abs.trans ((integral_mono
                ((integrable_maxCoord_add_iff m (stepVec y.1 j)).mpr hm_max).abs
                (hm_max.abs.add (integrable_const (Real.sqrt K))) fun x ↦ by
                  dsimp only [Pi.add_apply]
                  have h1 := abs_maxCoord_sub_le (x + stepVec y.1 j) x
                  rw [add_sub_cancel_left] at h1
                  linarith [abs_sub_abs_le_abs_sub (maxCoord (x + stepVec y.1 j)) (maxCoord x),
                    norm_stepVec_le y.1 j]).trans_eq (by
                  dsimp only [Pi.add_apply]; rw [integral_add hm_max.abs (integrable_const _),
                    MeasureTheory.integral_const, probReal_univ, smul_eq_mul, one_mul]))
          linarith [abs_sub_abs_le_abs_sub (valueFun k (updateBelief m a y))
            (∫ x, maxCoord x ∂(updateBelief m a y : Meas K))]
      have hbdd_below : BddBelow (Set.range fun b : ForecasterDist K ↦
          sSup (Set.range fun a : AdvDist K ↦
            ∑ y : Signal K, b.1 y.1 * hatAdv a y * valueFun k (updateBelief m a y))) :=
        ⟨-B, fun _ ⟨b, hb⟩ ↦ hb ▸ ((Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
          (abs_le.mp (hval_abs (diracAdv ∅) y)).1
          (mul_nonneg (b.2.nonneg y.1) (hatAdv_nonneg (diracAdv ∅) y))).trans_eq'
          (by rw [← Finset.sum_mul, hsum_ba b (diracAdv ∅), one_mul])).trans
          (le_csSup ⟨B, fun _ ⟨a, ha⟩ ↦ ha ▸ (Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (abs_le.mp (hval_abs a y)).2
              (mul_nonneg (b.2.nonneg y.1) (hatAdv_nonneg a y))).trans_eq
            (by rw [← Finset.sum_mul, hsum_ba b a, one_mul])⟩ ⟨diracAdv ∅, rfl⟩)⟩
      have hstep_a : ∀ a : AdvDist K,
          η * (∑ y : Signal K, b₀.1 y.1 * hatAdv a y * valueFun k (updateBelief m a y)) +
            1 - Real.log C₀ ≤
          (Real.exp (((k + 1 : ℕ) : ℝ) * η ^ 2) / C₀) * ∑ r : Fin K, w r := fun a ↦ by
        let E_exp : Signal K → ℝ := fun y ↦
          ∑ r : Fin K, ∫ x, Real.exp (η * x r) ∂(updateBelief m a y : Meas K)
        have hbr : ∀ (i : Fin K) (b : Bool), hatAdv a (i, b) * E_exp (i, b) =
            ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, b)),
              a.1 j * ∑ r : Fin K, w r * Real.exp (η * stepVec i j r) := fun i b ↦ by
          dsimp only [E_exp]; by_cases hy0 : hatAdv a (i, b) = 0
          · rw [hy0, zero_mul]; refine (Finset.sum_eq_zero fun j hj ↦ ?_).symm
            rw [hatAdv_def] at hy0
            simp [le_antisymm ((Finset.single_le_sum (fun j' _ ↦ a.2.1 j') hj).trans_eq hy0)
              (a.2.1 j)]
          · have hy_pos := lt_of_le_of_ne (hatAdv_nonneg a (i, b)) (Ne.symm hy0)
            rw [Finset.mul_sum, Finset.sum_congr rfl fun r _ ↦ show
              hatAdv a (i, b) * (∫ x, Real.exp (η * x r) ∂(updateBelief m a (i, b) : Meas K)) =
              ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, b)),
                a.1 j * (w r * Real.exp (η * stepVec i j r)) by
              rw [integral_updateBelief_of_pos m hy_pos fun j _ ↦ (hexp_sh (stepVec i j) r).1,
                Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
                rw [← mul_assoc, mul_div_cancel₀ _ hy0, (hexp_sh (stepVec i j) r).2],
              Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
        have hpot_eq : (∑ y : Signal K, b₀.1 y.1 * hatAdv a y * E_exp y) =
            ∑ j : Finset (Fin K), a.1 j *
              ∑ i : Fin K, b₀.1 i * ∑ r : Fin K, w r * Real.exp (η * stepVec i j r) := by
          rw [sum_signal, Finset.sum_congr rfl fun i _ ↦ show
            b₀.1 i * hatAdv a (i, true) * E_exp (i, true) +
              b₀.1 i * hatAdv a (i, false) * E_exp (i, false) =
            b₀.1 i * ∑ j : Finset (Fin K), a.1 j *
              ∑ r : Fin K, w r * Real.exp (η * stepVec i j r) by
            rw [mul_assoc, mul_assoc, ← mul_add, hbr i true, hbr i false,
              show Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, false)) =
                Finset.univ.filter (fun j : Finset (Fin K) ↦ ¬signalOf i j = (i, true)) by
                ext j; simp [signalOf_def],
              Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ signalOf i j = (i, true))]]
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring
        calc η * (∑ y : Signal K, b₀.1 y.1 * hatAdv a y * valueFun k (updateBelief m a y)) +
              1 - Real.log C₀
            = ∑ y : Signal K, b₀.1 y.1 * hatAdv a y *
                (η * valueFun k (updateBelief m a y) + 1 - Real.log C₀) := by
              rw [add_sub_assoc, show (1 : ℝ) - Real.log C₀ =
                ∑ y : Signal K, b₀.1 y.1 * hatAdv a y * (1 - Real.log C₀) by
                  rw [← Finset.sum_mul, hsum_ba b₀ a, one_mul],
                Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ (Real.exp ((k : ℝ) * η ^ 2) / C₀) *
                ∑ y : Signal K, b₀.1 y.1 * hatAdv a y * E_exp y := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum fun y _ ↦ by
                linarith [mul_le_mul_of_nonneg_left
                  (expWeights_valueFun_le hK hη0 hη1 hC₀ k (updateBelief m a y)
                    (integrable_maxCoord_updateBelief hm_max a y) (hexp_up a y))
                  (mul_nonneg (b₀.2.nonneg y.1) (hatAdv_nonneg a y))]
          _ ≤ (Real.exp ((k : ℝ) * η ^ 2) / C₀) * (Real.exp (η ^ 2) * ∑ r : Fin K, w r) := by
              rw [hpot_eq]
              exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left (exp_step_weighted_le hη0.le hη1 w hW_pos j)
                  (a.2.nonneg j)).trans_eq (by rw [← Finset.sum_mul, a.2.2, one_mul]))
                (by positivity)
          _ = (Real.exp (((k + 1 : ℕ) : ℝ) * η ^ 2) / C₀) * ∑ r : Fin K, w r := by
              rw [show Real.exp (((k + 1 : ℕ) : ℝ) * η ^ 2) =
                Real.exp ((k : ℝ) * η ^ 2) * Real.exp (η ^ 2) by
                rw [← Real.exp_add]; congr 1; push_cast; ring]; ring
      have hsup_le : sSup (Set.range fun a : AdvDist K ↦
          ∑ y : Signal K, b₀.1 y.1 * hatAdv a y * valueFun k (updateBelief m a y)) ≤
          η⁻¹ * ((Real.exp (((k + 1 : ℕ) : ℝ) * η ^ 2) / C₀) * (∑ r : Fin K, w r) +
            Real.log C₀ - 1) :=
        csSup_le ⟨_, ⟨diracAdv ∅, rfl⟩⟩ fun _ ⟨a, ha⟩ ↦ by
          rw [← ha]; exact (le_inv_mul_iff₀ hη0).mpr (by linarith [hstep_a a])
      linarith [(le_inv_mul_iff₀ hη0).mp
        ((valueFun_succ hK k hm_max).le.trans ((csInf_le hbdd_below ⟨b₀, rfl⟩).trans hsup_le))]

private lemma valueFun_dirac_zero_le_two_log_add_half {K T : ℕ} (hK : 0 < K) (hT : 0 < T) :
    (Real.sqrt T)⁻¹ * valueFun T (diracProba (0 : E K)) ≤ 2 * Real.log K + 1 / 2 := by
  let η : ℝ := (2 * Real.sqrt T)⁻¹; let C₀ : ℝ := (K : ℝ) * Real.exp (1 / 4)
  have hsqT : 0 < Real.sqrt T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hη1 : η ≤ 1 / 2 := by
    dsimp only [η]; rw [one_div]; exact inv_anti₀ two_pos
      (by linarith [Real.one_le_sqrt.mpr (by exact_mod_cast hT : (1 : ℝ) ≤ T)])
  have hTη : (T : ℝ) * η ^ 2 = 1 / 4 := by
    dsimp only [η]; rw [inv_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]
    field_simp [(Nat.cast_pos.mpr hT).ne']; ring
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  have hbd := expWeights_valueFun_le hK hη0 hη1 hC₀ T
    (diracProba (0 : E K)) (integrable_dirac (by simp)) (fun _ ↦ integrable_dirac (by simp))
  have hint0 : ∀ r : Fin K, ∫ x, Real.exp (η * x r) ∂(diracProba (0 : E K) : Meas K) = 1 :=
    fun r ↦ by simp [diracProba]
  simp_rw [hint0, hTη, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hbd
  rw [show Real.exp (1 / 4) / C₀ * (K : ℝ) = 1 by
      dsimp only [C₀]; field_simp [(Nat.cast_pos.mpr hK).ne', (Real.exp_pos _).ne'],
    show Real.log C₀ = Real.log K + 1 / 4 by
      dsimp only [C₀]; rw [Real.log_mul (Nat.cast_pos.mpr hK).ne' (Real.exp_pos _).ne',
        Real.log_exp]] at hbd
  rw [show (Real.sqrt T)⁻¹ * valueFun T (diracProba (0 : E K)) =
    2 * (η * valueFun T (diracProba (0 : E K))) by dsimp only [η]; ring]; linarith

/-- When the initial belief is $m_0 = \delta_0$, the uniform adversary strategy combined with the
backward heat potential $\phi_{1/4}$ yields the Orabona–Pál asymptotic regret lower bound
$\liminf_{T \to \infty} T^{-1/2} v_T(\delta_0) \ge 0.065\sqrt{\log K} - 0.35$. -/
theorem example_lowerBound_orabona_pal {K : ℕ} (hK : 0 < K) :
    (∀ ε > 0, ∀ᶠ T : ℕ in atTop,
      (65 / 1000 : ℝ) * Real.sqrt (Real.log K) - 35 / 100 - ε ≤
        (Real.sqrt T)⁻¹ * valueFun T (diracProba (0 : EuclideanSpace ℝ (Fin K)))) ∧
    (65 / 1000 : ℝ) * Real.sqrt (Real.log K) - 35 / 100 ≤
      Filter.liminf (fun T : ℕ ↦
        (Real.sqrt T)⁻¹ * valueFun T (diracProba (0 : EuclideanSpace ℝ (Fin K)))) atTop := by
  have hsub := heatMaxPotential_quarter_isSimplePDESubsolution hK
  obtain ⟨C, _, hgrowth⟩ := heatMaxPotential_quarter_hasDerivativeGrowth hK
  have hscale_dirac : ∀ T : ℕ, (∫ x, heatMaxPotential (1 / 4) 0 x
        ∂(scaleMeasure (diracProba (0 : E K)) ((Real.sqrt T)⁻¹) : Meas K)) =
      heatMaxPotential (1 / 4) 0 (0 : E K) := fun T ↦ by
    have hcont : Continuous (heatMaxPotential (K := K) (1 / 4) 0) :=
      (continuousOn_heatMaxPotential hK (by norm_num)).comp_continuous
        (continuous_const.prodMk continuous_id) fun x ↦ ⟨by norm_num, mem_univ x⟩
    rw [integral_scaleMeasure _ _ hcont.aestronglyMeasurable]; simp [diracProba]
  have hcube0 : Integrable (fun x : E K ↦ ‖x‖ ^ 3) (diracProba (0 : E K) : Meas K) :=
    integrable_dirac (by simp)
  have hev : ∀ ε > 0, ∀ᶠ T : ℕ in atTop,
      (65 / 1000 : ℝ) * Real.sqrt (Real.log K) - 35 / 100 - ε ≤
        (Real.sqrt T)⁻¹ * valueFun T (diracProba (0 : E K)) := fun ε hε ↦ by
    filter_upwards [tendsto_lowerBound_of_simpleSubsolution hK hsub hgrowth hcube0 ε hε] with T hT
    rw [hscale_dirac] at hT; have hop := le_heatMaxPotential_quarter_zero_zero hK
    norm_num at hop; linarith
  refine ⟨hev, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop
      (fun T : ℕ ↦ (Real.sqrt T)⁻¹ * valueFun T (diracProba (0 : E K))) :=
    ⟨2 * Real.log K + 1 / 2, fun a ha ↦ by
      rw [Filter.eventually_map] at ha
      obtain ⟨T, hTa, hT0⟩ := (ha.and (eventually_gt_atTop 0)).exists
      exact hTa.trans (valueFun_dirac_zero_le_two_log_add_half hK hT0)⟩
  linarith [le_liminf_of_le hcobdd (hev ε hε)]

end HeatExampleLowerBound

end Papers.arxiv_2209_01256
