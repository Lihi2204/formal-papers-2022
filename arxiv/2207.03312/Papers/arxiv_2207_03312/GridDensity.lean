module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Backhoff-Veraguas, Clara Unterberger,
   "On the specific relative entropy between martingale diffusions on the line",
   arXiv:2207.03312v2, https://arxiv.org/abs/2207.03312, DOI: https://doi.org/10.1214/23-ecp548.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03312.TransitionDensity

/-!
# Dropped-Initial Joint Grid Lebesgue Densities and Trimmed Log-Likelihood Ratios

This module constructs the dropped-initial-marginal finite-dimensional Lebesgue density on
$\mathbb{R}^k$ for canonical martingale diffusions $dM_t = \sigma(M_t)\,\mathrm{d}B_t$ started at
$x \in \mathbb{R}$, proves that the pushforward law of `(X_{1/k}, …, X_{k/k})` under
`canonicalDiffLaw σ x` has this exact Lebesgue density, and identifies the Radon–Nikodym
derivative and log-likelihood ratio on the uniform grid sub-σ-algebra `gridSigmaAlg k`:

1. **Dropped-initial joint grid Lebesgue density (`jointGridDensity`)**:
   - `Papers.«arxiv-2207.03312».droppedPrev` and `Papers.«arxiv-2207.03312».jointGridDensity`:
     Markov transition product $\prod_{i=0}^{k-1} p(1/k, v_{i-1}, v_i)$ with $v_{-1} = x$, strict
     positivity, continuity, Borel measurability, and `log_jointGridDensity_eq_sum`.
2. **Exact Lebesgue `withDensity` law for dropped-initial grid evaluations**:
   - `Papers.«arxiv-2207.03312».canonicalDiffLaw_map_droppedPrefixEval_eq_withDensity` and
     `Papers.«arxiv-2207.03312».canonicalDiffLaw_map_droppedGridEval_eq_withDensity`: recursive
     Markov `compProd` induction identifying `(canonicalDiffLaw σ x).map (droppedGridEval k)` with
     `volume.withDensity (ENNReal.ofReal ∘ jointGridDensity σ x k)` for `1 ≤ k`, together with
     Lebesgue integrability and unit-mass normalization.
3. **Radon–Nikodym derivative and `llr` on `gridSigmaAlg k`**:
   - `Papers.«arxiv-2207.03312».canonicalDiffLaw_trim_gridSigmaAlg_eq_withDensity`,
     `Papers.«arxiv-2207.03312».canonicalDiffLaw_trim_gridSigmaAlg_ac`,
     `Papers.«arxiv-2207.03312».rnDeriv_trim_gridSigmaAlg_ae_eq`, and
     `Papers.«arxiv-2207.03312».llr_trim_gridSigmaAlg_ae_eq`: exact sub-σ-algebra `withDensity`
     representation, absolute continuity, and almost-everywhere identification of `llr` on
     `gridSigmaAlg k` with `log (jointGridDensity σ / jointGridDensity η)` on `droppedGridEval k`.

## Main declarations

* `Papers.«arxiv-2207.03312».droppedPrev`, `Papers.«arxiv-2207.03312».jointGridDensity`,
  `Papers.«arxiv-2207.03312».jointGridDensity_pos`,
  `Papers.«arxiv-2207.03312».measurable_jointGridDensity`,
  `Papers.«arxiv-2207.03312».log_jointGridDensity_eq_sum`,
  `Papers.«arxiv-2207.03312».log_jointGridDensity_droppedGridEval_of_eval_zero`.
* `Papers.«arxiv-2207.03312».canonicalDiffLaw_map_droppedPrefixEval_eq_withDensity`,
  `Papers.«arxiv-2207.03312».canonicalDiffLaw_map_droppedGridEval_eq_withDensity`,
  `Papers.«arxiv-2207.03312».integrable_jointGridDensity`,
  `Papers.«arxiv-2207.03312».integral_jointGridDensity`.
* `Papers.«arxiv-2207.03312».canonicalDiffLaw_trim_gridSigmaAlg_eq_withDensity`,
  `Papers.«arxiv-2207.03312».canonicalDiffLaw_trim_gridSigmaAlg_ac`,
  `Papers.«arxiv-2207.03312».rnDeriv_trim_gridSigmaAlg_ae_eq`,
  `Papers.«arxiv-2207.03312».llr_trim_gridSigmaAlg_ae_eq_trim`,
  `Papers.«arxiv-2207.03312».llr_trim_gridSigmaAlg_ae_eq`,
  `Papers.«arxiv-2207.03312».integral_llr_trim_gridSigmaAlg_eq_log_jointGridDensity`.

## Source correspondence

* `arXiv:2207.03312v2` (`Preprint.tex`):
  * Section 1 & Section 3 grid Radon–Nikodym ratio vs. dropped-initial Lebesgue density
    (`q_k`, `p_k`, Footnote 1, ll. 145–150 & ll. 414–418):
    `jointGridDensity`, `canonicalDiffLaw_map_droppedGridEval_eq_withDensity`,
    `canonicalDiffLaw_trim_gridSigmaAlg_ac`, `rnDeriv_trim_gridSigmaAlg_ae_eq`,
    `llr_trim_gridSigmaAlg_ae_eq`.
  * Section 3 Markov product factorization of the joint grid density (l. 434):
    `jointGridDensity`, `log_jointGridDensity_eq_sum`,
    `log_jointGridDensity_droppedGridEval_of_eval_zero`.
-/

public section

namespace Papers.arxiv_2207_03312

open InformationTheory ProbabilityTheory Filter MeasureTheory Set Real
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### 1. Dropped-initial joint grid Lebesgue density and Markov logarithm sum -/

section JointGridDensity

/-- Previous-coordinate selector for a dropped-initial grid vector `v : Fin k → ℝ` anchored at
initial state `x : ℝ`: returns `x` at `i = 0` and `v (i - 1)` for `i ≥ 1`. -/
def droppedPrev (x : ℝ) {k : ℕ} (v : Fin k → ℝ) (i : Fin k) : ℝ :=
  if (i : ℕ) = 0 then x else v ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

/-- Definitional expansion of `droppedPrev`. -/
theorem droppedPrev_def (x : ℝ) {k : ℕ} (v : Fin k → ℝ) :
    droppedPrev x v = fun i : Fin k ↦
      if (i : ℕ) = 0 then x
      else v ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by rfl

/-- Pointwise evaluation of `droppedPrev`. -/
@[simp, grind =]
theorem droppedPrev_apply (x : ℝ) {k : ℕ} (v : Fin k → ℝ) (i : Fin k) :
    droppedPrev x v i =
      if (i : ℕ) = 0 then x
      else v ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by rfl

/-- At index `0 : Fin (m + 1)`, `droppedPrev x v 0 = x`. -/
theorem droppedPrev_zero (x : ℝ) {m : ℕ} (v : Fin (m + 1) → ℝ) :
    droppedPrev x v 0 = x := by simp [droppedPrev_apply]

/-- At successor index `j.succ : Fin (m + 1)`, `droppedPrev x v j.succ = v j.castSucc`. -/
theorem droppedPrev_succ (x : ℝ) {m : ℕ} (v : Fin (m + 1) → ℝ) (j : Fin m) :
    droppedPrev x v j.succ = v j.castSucc := by
  have hne : ((j.succ : Fin (m + 1)) : ℕ) ≠ 0 := Nat.succ_ne_zero j.1
  rw [droppedPrev_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]; congr 1

/-- Prefix restriction compatibility of `droppedPrev` along `Fin.castSucc`. -/
theorem droppedPrev_castSucc (x : ℝ) {m : ℕ} (v : Fin (m + 1) → ℝ) (j : Fin m) :
    droppedPrev x v j.castSucc = droppedPrev x (fun r : Fin m ↦ v r.castSucc) j := by
  by_cases hj : (j : ℕ) = 0
  · simp [droppedPrev_apply, hj]
  · simp only [droppedPrev_apply, Fin.val_castSucc, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    rfl

/-- Continuity of `v ↦ droppedPrev x v i` on `Fin k → ℝ`. -/
@[fun_prop]
theorem continuous_droppedPrev (x : ℝ) {k : ℕ} (i : Fin k) :
    Continuous (fun v : Fin k → ℝ ↦ droppedPrev x v i) := by
  by_cases hi : (i : ℕ) = 0
  · simp only [droppedPrev_apply, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    exact continuous_const
  · simp only [droppedPrev_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    exact continuous_apply _

/-- Borel measurability of `v ↦ droppedPrev x v i` on `Fin k → ℝ`. -/
@[fun_prop]
theorem measurable_droppedPrev (x : ℝ) {k : ℕ} (i : Fin k) :
    Measurable (fun v : Fin k → ℝ ↦ droppedPrev x v i) :=
  (continuous_droppedPrev x i).measurable

/-- For any path `γ : C(unitInterval, ℝ)` starting at `γ 0 = x`, `droppedPrev` applied to
`droppedGridEval k γ` at index `i : Fin k` equals `γ (gridTime k i.castSucc)`. -/
theorem droppedPrev_droppedGridEval_of_eval_zero {x : ℝ} {k : ℕ} {γ : C(unitInterval, ℝ)}
    (hγ0 : γ 0 = x) (i : Fin k) :
    droppedPrev x (droppedGridEval k γ) i = γ (gridTime k i.castSucc) := by
  by_cases hi : (i : ℕ) = 0
  · have hi0 : i.castSucc = 0 := Fin.ext hi
    rw [droppedPrev_apply, ite_eq_left_iff.mpr fun h ↦ absurd hi h, hi0, gridTime_apply_zero, hγ0]
  · rw [droppedPrev_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hi, droppedGridEval_apply]
    have hidx : (⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin k).succ =
        i.castSucc := by ext; simp; omega
    rw [hidx]

/-- Joint Lebesgue density on $\mathbb{R}^k$ of the dropped-initial uniform grid evaluation
$(X_{1/k}, \dots, X_{k/k})$ for the martingale diffusion with volatility `σ` started at `x`:
$\prod_{i=0}^{k-1} p(1/k, v_{i-1}, v_i)$ with $v_{-1} = x$. -/
noncomputable def jointGridDensity (σ : ℝ → ℝ) (x : ℝ) (k : ℕ) (v : Fin k → ℝ) : ℝ :=
  ∏ i : Fin k, martingaleTransitionDensity σ (k : ℝ)⁻¹ (droppedPrev x v i) (v i)

/-- Definitional expansion of `jointGridDensity`. -/
theorem jointGridDensity_def (σ : ℝ → ℝ) (x : ℝ) (k : ℕ) :
    jointGridDensity σ x k = fun v : Fin k → ℝ ↦
      ∏ i : Fin k, martingaleTransitionDensity σ (k : ℝ)⁻¹ (droppedPrev x v i) (v i) := by rfl

/-- Pointwise evaluation of `jointGridDensity`. -/
@[simp, grind =]
theorem jointGridDensity_apply (σ : ℝ → ℝ) (x : ℝ) (k : ℕ) (v : Fin k → ℝ) :
    jointGridDensity σ x k v =
      ∏ i : Fin k, martingaleTransitionDensity σ (k : ℝ)⁻¹ (droppedPrev x v i) (v i) := by rfl

/-- Nonnegativity of `jointGridDensity` for all `(σ, x, k, v)`. -/
theorem jointGridDensity_nonneg (σ : ℝ → ℝ) (x : ℝ) (k : ℕ) (v : Fin k → ℝ) :
    0 ≤ jointGridDensity σ x k v :=
  Finset.prod_nonneg fun i _ ↦
    martingaleTransitionDensity_nonneg σ (k : ℝ)⁻¹ (droppedPrev x v i) (v i)

private lemma inv_natCast_mem_Ioc {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ)⁻¹ ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨inv_pos.mpr (Nat.cast_pos.mpr hk), inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hk)⟩

/-- Strict positivity of `jointGridDensity σ x k v` for `1 ≤ k` under `IsBoundedC2Coeff`. -/
theorem jointGridDensity_pos {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ)
    {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℝ) :
    0 < jointGridDensity σ x k v :=
  Finset.prod_pos fun i _ ↦
    martingaleTransitionDensity_pos hσ (inv_natCast_mem_Ioc hk) (droppedPrev x v i) (v i)

private lemma continuous_finset_prod_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y : X ↦ ∏ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `v ↦ jointGridDensity σ x k v` on `Fin k → ℝ`. -/
@[fun_prop]
theorem continuous_jointGridDensity (σ : ℝ → ℝ) (x : ℝ) (k : ℕ) :
    Continuous (jointGridDensity σ x k) := by
  rw [jointGridDensity_def]
  exact continuous_finset_prod_real Finset.univ fun i _ ↦
    (continuous_martingaleTransitionDensity_prod σ (k : ℝ)⁻¹).comp
      ((continuous_droppedPrev x i).prodMk (continuous_apply i))

/-- Borel measurability of `v ↦ jointGridDensity σ x k v` on `Fin k → ℝ`. -/
@[fun_prop]
theorem measurable_jointGridDensity (σ : ℝ → ℝ) (x : ℝ) (k : ℕ) :
    Measurable (jointGridDensity σ x k) :=
  (continuous_jointGridDensity σ x k).measurable

/-- Markov logarithm sum identity for `jointGridDensity` when `1 ≤ k` and `IsBoundedC2Coeff`. -/
theorem log_jointGridDensity_eq_sum {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (x : ℝ) {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℝ) :
    Real.log (jointGridDensity σ x k v) =
      ∑ i : Fin k, Real.log (martingaleTransitionDensity σ (k : ℝ)⁻¹ (droppedPrev x v i) (v i)) :=
  Real.log_prod fun i _ ↦
    (martingaleTransitionDensity_pos hσ (inv_natCast_mem_Ioc hk) (droppedPrev x v i) (v i)).ne'

/-- Pathwise evaluation of `jointGridDensity` on `droppedGridEval k γ` when `γ 0 = x`. -/
theorem jointGridDensity_droppedGridEval_of_eval_zero (σ : ℝ → ℝ) {x : ℝ} {k : ℕ}
    {γ : C(unitInterval, ℝ)} (hγ0 : γ 0 = x) :
    jointGridDensity σ x k (droppedGridEval k γ) =
      ∏ i : Fin k, martingaleTransitionDensity σ (k : ℝ)⁻¹ (γ (gridTime k i.castSucc))
        (γ (gridTime k i.succ)) := by
  rw [jointGridDensity_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [droppedPrev_droppedGridEval_of_eval_zero hγ0 i, droppedGridEval_apply]

/-- Pathwise Markov logarithm sum identity on `droppedGridEval k γ` when `γ 0 = x` and `1 ≤ k`. -/
theorem log_jointGridDensity_droppedGridEval_of_eval_zero {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) {x : ℝ} {k : ℕ} (hk : 1 ≤ k) {γ : C(unitInterval, ℝ)}
    (hγ0 : γ 0 = x) :
    Real.log (jointGridDensity σ x k (droppedGridEval k γ)) =
      ∑ i : Fin k, Real.log (martingaleTransitionDensity σ (k : ℝ)⁻¹ (γ (gridTime k i.castSucc))
        (γ (gridTime k i.succ))) := by
  rw [log_jointGridDensity_eq_sum hσ x hk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [droppedPrev_droppedGridEval_of_eval_zero hγ0 i, droppedGridEval_apply]

end JointGridDensity

/-! ### 2. Exact Lebesgue `withDensity` identification for `droppedGridEval` -/

section DroppedGridWithDensity

private lemma gridTime_one_coe {k : ℕ} (hk : 1 ≤ k) :
    ((gridTime k 1 : unitInterval) : ℝ) = (k : ℝ)⁻¹ := by
  have hk0 : k ≠ 0 := by omega
  have h1 : ((1 : Fin (k + 1)) : ℕ) = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ hk)
  rw [gridTime_coe_of_ne_zero hk0, h1, Nat.cast_one, one_div]

private lemma gridTime_one_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < ((gridTime k 1 : unitInterval) : ℝ) := by
  rw [gridTime_one_coe hk]; exact (inv_natCast_mem_Ioc hk).1

private lemma map_withDensity_measurableEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β)
    (he : MeasurePreserving e μ ν) {f : α → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = ν.withDensity (f ∘ e.symm) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← he.map_eq,
    setLIntegral_map hs (hf.comp e.symm.measurable) e.measurable]
  refine setLIntegral_congr_fun (e.measurable hs) fun a _ ↦ ?_
  simp only [Function.comp_apply, e.symm_apply_apply]

private lemma compProd_withDensity_eq_prod_withDensity {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [SigmaFinite μ] (ν : Measure β) [SigmaFinite ν]
    {f : α → ℝ≥0∞} (hf : Measurable f) {g : α → β → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) {κ : Kernel α β} [IsSFiniteKernel κ]
    (hκ : ∀ a : α, κ a = ν.withDensity (g a)) :
    (μ.withDensity f) ⊗ₘ κ = (μ.prod ν).withDensity (fun p : α × β ↦ f p.1 * g p.1 p.2) := by
  have hfg : Measurable (fun p : α × β ↦ f p.1 * g p.1 p.2) := (hf.comp measurable_fst).mul hg
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.compProd_apply hs,
    lintegral_withDensity_eq_lintegral_mul₀ hf.aemeasurable
      (Kernel.measurable_kernel_prodMk_left hs).aemeasurable,
    withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ (hfg.indicator hs).aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  have hsa : MeasurableSet (Prod.mk a ⁻¹' s) := measurable_prodMk_left hs
  have hga : Measurable (g a) := hg.comp (measurable_const.prodMk measurable_id)
  rw [Pi.mul_apply, hκ a, withDensity_apply _ hsa, ← lintegral_indicator hsa,
    ← lintegral_const_mul _ (hga.indicator hsa)]
  refine lintegral_congr fun b ↦ ?_
  by_cases hab : (a, b) ∈ s <;> simp [hab, show (b ∈ Prod.mk a ⁻¹' s) ↔ (a, b) ∈ s from Iff.rfl]

private def droppedPrefixDensity (σ : ℝ → ℝ) (x : ℝ) (k m : ℕ) (v : Fin m → ℝ) : ℝ :=
  ∏ i : Fin m, martingaleTransitionDensity σ (k : ℝ)⁻¹ (droppedPrev x v i) (v i)

private lemma droppedPrefixDensity_nonneg (σ : ℝ → ℝ) (x : ℝ) (k m : ℕ) (v : Fin m → ℝ) :
    0 ≤ droppedPrefixDensity σ x k m v :=
  Finset.prod_nonneg fun i _ ↦
    martingaleTransitionDensity_nonneg σ (k : ℝ)⁻¹ (droppedPrev x v i) (v i)

private lemma measurable_droppedPrefixDensity (σ : ℝ → ℝ) (x : ℝ) (k m : ℕ) :
    Measurable (droppedPrefixDensity σ x k m) :=
  (continuous_finset_prod_real Finset.univ fun i _ ↦
    (continuous_martingaleTransitionDensity_prod σ (k : ℝ)⁻¹).comp
      ((continuous_droppedPrev x i).prodMk (continuous_apply i))).measurable

/-- For `1 ≤ m ≤ k` and `IsBoundedC2Coeff δ L σ`, the pushforward of `canonicalDiffLaw σ x`
along `droppedPrefixEval k m hm` has Lebesgue density
`v ↦ ∏ i : Fin m, martingaleTransitionDensity σ (k : ℝ)⁻¹ (droppedPrev x v i) (v i)` on
`Fin m → ℝ`. -/
theorem canonicalDiffLaw_map_droppedPrefixEval_eq_withDensity {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) {k m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ k) :
    (canonicalDiffLaw σ x).map (droppedPrefixEval k m hm) =
      (volume : Measure (Fin m → ℝ)).withDensity
        (fun v ↦ ENNReal.ofReal
          (∏ i : Fin m, martingaleTransitionDensity σ (k : ℝ)⁻¹ (droppedPrev x v i) (v i))) := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn
      rw [canonicalDiffLaw_map_droppedPrefix_one hσ x hm,
        diffKernel_eq_withDensity hσ (gridTime_one_pos hm) x, gridTime_one_coe hm]
      have hsymm : (fun r (_ : Fin 1) ↦ r) = (MeasurableEquiv.funUnique (Fin 1) ℝ).symm := rfl
      rw [hsymm, map_withDensity_measurableEquiv (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
        (volume_preserving_funUnique (Fin 1) ℝ).symm
        (measurable_martingaleTransitionDensity σ (k : ℝ)⁻¹ x).ennreal_ofReal]
      refine withDensity_congr_ae (.of_forall fun v ↦ ?_)
      simp only [Function.comp_apply, MeasurableEquiv.symm_symm,
        MeasurableEquiv.funUnique_apply, Fin.default_eq_zero]
      rw [Fin.prod_univ_one, droppedPrev_zero]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hk1 : 1 ≤ k := by omega
      let hm₀ : n ≤ k := Nat.le_of_succ_le hm
      have hprev' : (canonicalDiffLaw σ x).map (droppedPrefixEval k n hm₀) =
          (volume : Measure (Fin n → ℝ)).withDensity
            (fun u ↦ ENNReal.ofReal (droppedPrefixDensity σ x k n u)) := ih hn1 hm₀
      let idx : Fin n := ⟨n - 1, Nat.sub_lt hn1 zero_lt_one⟩
      let κ : Kernel (Fin n → ℝ) ℝ :=
        (diffKernel σ (gridTime k 1)).comap (fun u : Fin n → ℝ ↦ u idx) (measurable_pi_apply idx)
      have hκ : ∀ u : Fin n → ℝ, κ u = (volume : Measure ℝ).withDensity
          (fun y ↦ ENNReal.ofReal (martingaleTransitionDensity σ (k : ℝ)⁻¹ (u idx) y)) := fun u ↦
        by rw [Kernel.comap_apply, diffKernel_eq_withDensity hσ (gridTime_one_pos hk1) (u idx),
             gridTime_one_coe hk1]
      have hg_meas : Measurable (Function.uncurry fun (u : Fin n → ℝ) (y : ℝ) ↦
          ENNReal.ofReal (martingaleTransitionDensity σ (k : ℝ)⁻¹ (u idx) y)) := by
        change Measurable
          ((fun p : ℝ × ℝ ↦ ENNReal.ofReal (martingaleTransitionDensity σ (k : ℝ)⁻¹ p.1 p.2)) ∘
            fun p : (Fin n → ℝ) × ℝ ↦ (p.1 idx, p.2))
        exact (measurable_martingaleTransitionDensity_prod σ (k : ℝ)⁻¹).ennreal_ofReal.comp
          (((measurable_pi_apply idx).comp measurable_fst).prodMk measurable_snd)
      have hsnoc := canonicalDiffLaw_map_droppedPrefix_snoc hσ x hn1 hm
      rw [hprev', compProd_withDensity_eq_prod_withDensity
          (volume : Measure (Fin n → ℝ)) (volume : Measure ℝ)
          (measurable_droppedPrefixDensity σ x k n).ennreal_ofReal hg_meas hκ] at hsnoc
      have hback := congrArg (Measure.map (finSnocMeasEquiv n).symm) hsnoc
      have hprod_vol : (volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ) =
          (volume : Measure ((Fin n → ℝ) × ℝ)) := rfl
      rw [MeasurableEquiv.map_symm_map, hprod_vol,
        map_withDensity_measurableEquiv (finSnocMeasEquiv n).symm
          (measurePreserving_finSnocMeasEquiv n).symm
          (f := fun p : (Fin n → ℝ) × ℝ ↦
            ENNReal.ofReal (droppedPrefixDensity σ x k n p.1) *
              ENNReal.ofReal (martingaleTransitionDensity σ (k : ℝ)⁻¹ (p.1 idx) p.2))
          (((measurable_droppedPrefixDensity σ x k n).ennreal_ofReal.comp measurable_fst).mul
            hg_meas)] at hback
      rw [hback]
      refine withDensity_congr_ae (.of_forall fun v ↦ ?_)
      simp only [Function.comp_apply, MeasurableEquiv.symm_symm, finSnocMeasEquiv_apply]
      rw [← ENNReal.ofReal_mul (droppedPrefixDensity_nonneg σ x k n (fun j ↦ v j.castSucc))]
      dsimp only [droppedPrefixDensity]
      congr 1
      rw [Fin.prod_univ_castSucc]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ ↦ by rw [droppedPrev_castSucc]) ?_
      have hlast_ne : ((Fin.last n : Fin (n + 1)) : ℕ) ≠ 0 := by rw [Fin.val_last]; exact hn
      rw [droppedPrev_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hlast_ne]
      have hidx : idx.castSucc =
          ⟨(Fin.last n : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Fin.last n).isLt⟩ := by
        ext; simp [idx]
      rw [hidx]

/-- Exact Lebesgue density representation for `droppedGridEval k`: when `1 ≤ k` and
`IsBoundedC2Coeff δ L σ`, the pushforward `(canonicalDiffLaw σ x).map (droppedGridEval k)`
equals `(volume : Measure (Fin k → ℝ)).withDensity (ENNReal.ofReal ∘ jointGridDensity σ x k)`. -/
theorem canonicalDiffLaw_map_droppedGridEval_eq_withDensity {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (canonicalDiffLaw σ x).map (droppedGridEval k) =
      (volume : Measure (Fin k → ℝ)).withDensity
        (fun v ↦ ENNReal.ofReal (jointGridDensity σ x k v)) := by
  simpa only [droppedPrefixEval_self, jointGridDensity_apply] using
    canonicalDiffLaw_map_droppedPrefixEval_eq_withDensity hσ x hk le_rfl

/-- Integrability of `jointGridDensity σ x k` on `Fin k → ℝ` for `1 ≤ k` under
`IsBoundedC2Coeff`. -/
theorem integrable_jointGridDensity {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (jointGridDensity σ x k) (volume : Measure (Fin k → ℝ)) := by
  have huniv : ((canonicalDiffLaw σ x).map (droppedGridEval k)) univ = 1 :=
    Measure.map_apply (measurable_droppedGridEval k) .univ ▸ measure_univ
  rw [canonicalDiffLaw_map_droppedGridEval_eq_withDensity hσ x hk,
    withDensity_apply _ .univ, Measure.restrict_univ] at huniv
  refine ⟨(measurable_jointGridDensity σ x k).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (jointGridDensity_nonneg σ x k)), huniv]
  exact ENNReal.one_lt_top

/-- Normalization `∫ v, jointGridDensity σ x k v = 1` on `Fin k → ℝ` for `1 ≤ k` under
`IsBoundedC2Coeff`. -/
theorem integral_jointGridDensity {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ v, jointGridDensity σ x k v = 1 := by
  have huniv : ((canonicalDiffLaw σ x).map (droppedGridEval k)) univ = 1 :=
    Measure.map_apply (measurable_droppedGridEval k) .univ ▸ measure_univ
  rw [canonicalDiffLaw_map_droppedGridEval_eq_withDensity hσ x hk, withDensity_apply _ .univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_jointGridDensity hσ x hk) (.of_forall (jointGridDensity_nonneg σ x k))] at huniv
  have hreal := congrArg ENNReal.toReal huniv
  rwa [ENNReal.toReal_ofReal (integral_nonneg (jointGridDensity_nonneg σ x k)),
    ENNReal.toReal_one] at hreal

end DroppedGridWithDensity

/-! ### 3. Trimmed `withDensity`, absolute continuity, `rnDeriv`, and `llr` on `gridSigmaAlg` -/

section GridLogLikelihoodRatio

/-- Decomposition of the full uniform grid evaluation `gridEval k γ` into `γ 0` and
`droppedGridEval k γ` via `Fin.cons`. -/
theorem gridEval_eq_finCons_droppedGridEval (k : ℕ) (γ : C(unitInterval, ℝ)) :
    gridEval k γ = Fin.cons (γ 0) (droppedGridEval k γ) := by
  ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [gridEval_apply, droppedGridEval_apply]

private lemma measurable_finCons (x : ℝ) (k : ℕ) :
    Measurable (fun v : Fin k → ℝ ↦ (Fin.cons x v : Fin (k + 1) → ℝ)) := by
  refine (continuous_pi fun j ↦ ?_).measurable
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simpa only [Fin.cons_zero] using (continuous_const : Continuous fun _ : Fin k → ℝ ↦ x)
  · simpa only [Fin.cons_succ] using (continuous_apply i : Continuous fun v : Fin k → ℝ ↦ v i)

/-- `droppedGridEval k` is measurable with respect to `gridSigmaAlg k`. -/
theorem measurable_droppedGridEval_gridSigmaAlg (k : ℕ) :
    @Measurable C(unitInterval, ℝ) (Fin k → ℝ) (gridSigmaAlg k) _ (droppedGridEval k) := by
  have heq : droppedGridEval k = Fin.tail ∘ gridEval k := by ext γ i; rfl
  have htail : Measurable (Fin.tail : (Fin (k + 1) → ℝ) → (Fin k → ℝ)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ
  rw [heq]; exact htail.comp (measurable_gridEval_gridSigmaAlg k)

/-- `γ ↦ jointGridDensity σ x k (droppedGridEval k γ)` is measurable with respect to
`gridSigmaAlg k`. -/
theorem measurable_jointGridDensity_droppedGridEval_gridSigmaAlg (σ : ℝ → ℝ) (x : ℝ) (k : ℕ) :
    @Measurable C(unitInterval, ℝ) ℝ (gridSigmaAlg k) _
      (fun γ ↦ jointGridDensity σ x k (droppedGridEval k γ)) :=
  (measurable_jointGridDensity σ x k).comp (measurable_droppedGridEval_gridSigmaAlg k)

/-- Under `IsBoundedC2Coeff δ L σ`, the full `gridEval k` pushforward of `canonicalDiffLaw σ x`
factors through `droppedGridEval k` followed by `Fin.cons x`. -/
theorem canonicalDiffLaw_map_gridEval_eq_map_finCons {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) (k : ℕ) :
    (canonicalDiffLaw σ x).map (gridEval k) =
      ((canonicalDiffLaw σ x).map (droppedGridEval k)).map
        (fun v : Fin k → ℝ ↦ (Fin.cons x v : Fin (k + 1) → ℝ)) := by
  rw [Measure.map_map (measurable_finCons x k) (measurable_droppedGridEval k)]
  refine Measure.map_congr ?_
  filter_upwards [ae_coordProc_zero_canonicalDiffLaw hσ x] with γ hγ0
  rw [Function.comp_apply, gridEval_eq_finCons_droppedGridEval, hγ0]

/-- Exact `withDensity` representation of `(canonicalDiffLaw σ x).trim (gridSigmaAlg_le k)`
with respect to `(canonicalDiffLaw η x).trim (gridSigmaAlg_le k)` for `1 ≤ k` under
`IsRegDiffCoeffPair δ L σ η`. -/
theorem canonicalDiffLaw_trim_gridSigmaAlg_eq_withDensity {δ L : ℝ} {σ η : ℝ → ℝ}
    (hpair : IsRegDiffCoeffPair δ L σ η) (x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (canonicalDiffLaw σ x).trim (gridSigmaAlg_le k) =
      ((canonicalDiffLaw η x).trim (gridSigmaAlg_le k)).withDensity
        (fun γ ↦ ENNReal.ofReal
          (jointGridDensity σ x k (droppedGridEval k γ) /
            jointGridDensity η x k (droppedGridEval k γ))) := by
  obtain ⟨hσ, hη⟩ := isRegDiffCoeffPair_iff.mp hpair
  let r : C(unitInterval, ℝ) → ℝ := fun γ ↦
    jointGridDensity σ x k (droppedGridEval k γ) / jointGridDensity η x k (droppedGridEval k γ)
  have hr_meas : @Measurable C(unitInterval, ℝ) ℝ≥0∞ (gridSigmaAlg k) _
      (fun γ ↦ ENNReal.ofReal (r γ)) :=
    ((measurable_jointGridDensity_droppedGridEval_gridSigmaAlg σ x k).div
      (measurable_jointGridDensity_droppedGridEval_gridSigmaAlg η x k)).ennreal_ofReal
  refine @Measure.ext _ (gridSigmaAlg k) _ _ fun s hs ↦ ?_
  have hs' : @MeasurableSet C(unitInterval, ℝ)
      ((inferInstance : MeasurableSpace (Fin (k + 1) → ℝ)).comap (gridEval k)) s := by
    rwa [← gridSigmaAlg_eq_comap_gridEval k]
  obtain ⟨B, hB, hs_eq⟩ := hs'
  let A : Set (Fin k → ℝ) := (fun v : Fin k → ℝ ↦ (Fin.cons x v : Fin (k + 1) → ℝ)) ⁻¹' B
  have hA : MeasurableSet A := (measurable_finCons x k) hB
  have hLHS : ((canonicalDiffLaw σ x).trim (gridSigmaAlg_le k)) s =
      ∫⁻ v in A, ENNReal.ofReal (jointGridDensity σ x k v) ∂volume := by
    rw [trim_measurableSet_eq (gridSigmaAlg_le k) hs, ← hs_eq,
      ← Measure.map_apply (measurable_gridEval k) hB,
      canonicalDiffLaw_map_gridEval_eq_map_finCons hσ x k,
      Measure.map_apply (measurable_finCons x k) hB,
      canonicalDiffLaw_map_droppedGridEval_eq_withDensity hσ x hk, withDensity_apply _ hA]
  let fA : (Fin k → ℝ) → ℝ≥0∞ :=
    A.indicator fun v ↦ ENNReal.ofReal (jointGridDensity σ x k v / jointGridDensity η x k v)
  have hfA_meas : Measurable fA :=
    (((measurable_jointGridDensity σ x k).div
      (measurable_jointGridDensity η x k)).ennreal_ofReal).indicator hA
  have hind_ae : s.indicator (fun γ ↦ ENNReal.ofReal (r γ)) =ᵐ[canonicalDiffLaw η x]
      fun γ ↦ fA (droppedGridEval k γ) := by
    filter_upwards [ae_coordProc_zero_canonicalDiffLaw hη x] with γ hγ0
    have hmem : γ ∈ s ↔ droppedGridEval k γ ∈ A := by
      rw [← hs_eq, mem_preimage, gridEval_eq_finCons_droppedGridEval, hγ0]; rfl
    by_cases hγs : γ ∈ s
    · simp [fA, r, hγs, hmem.mp hγs]
    · simp [fA, r, hγs, mt hmem.mpr hγs]
  have hRHS : (((canonicalDiffLaw η x).trim (gridSigmaAlg_le k)).withDensity
      (fun γ ↦ ENNReal.ofReal (r γ))) s =
      ∫⁻ v in A, ENNReal.ofReal (jointGridDensity σ x k v) ∂volume := by
    rw [@withDensity_apply _ (gridSigmaAlg k) _ _ _ hs,
      setLIntegral_trim (gridSigmaAlg_le k) hr_meas hs,
      ← lintegral_indicator (gridSigmaAlg_le k s hs), lintegral_congr_ae hind_ae,
      ← lintegral_map hfA_meas (measurable_droppedGridEval k), lintegral_indicator hA,
      canonicalDiffLaw_map_droppedGridEval_eq_withDensity hη x hk,
      setLIntegral_withDensity_eq_setLIntegral_mul volume
        (f := fun v ↦ ENNReal.ofReal (jointGridDensity η x k v))
        (g := fun v ↦ ENNReal.ofReal (jointGridDensity σ x k v / jointGridDensity η x k v))
        (measurable_jointGridDensity η x k).ennreal_ofReal
        ((measurable_jointGridDensity σ x k).div
          (measurable_jointGridDensity η x k)).ennreal_ofReal hA]
    refine setLIntegral_congr_fun hA fun v _ ↦ ?_
    have hη_pos : 0 < jointGridDensity η x k v := jointGridDensity_pos hη x hk v
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul hη_pos.le, mul_div_cancel₀ _ hη_pos.ne']
  exact hLHS.trans hRHS.symm

/-- Absolute continuity `(canonicalDiffLaw σ x).trim (gridSigmaAlg_le k) ≪
(canonicalDiffLaw η x).trim (gridSigmaAlg_le k)` for `1 ≤ k` under
`IsRegDiffCoeffPair δ L σ η`. -/
theorem canonicalDiffLaw_trim_gridSigmaAlg_ac {δ L : ℝ} {σ η : ℝ → ℝ}
    (hpair : IsRegDiffCoeffPair δ L σ η) (x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (canonicalDiffLaw σ x).trim (gridSigmaAlg_le k) ≪
      (canonicalDiffLaw η x).trim (gridSigmaAlg_le k) := by
  rw [canonicalDiffLaw_trim_gridSigmaAlg_eq_withDensity hpair x hk]
  exact withDensity_absolutelyContinuous _ _

/-- Almost-everywhere identification of the Radon–Nikodym derivative on `gridSigmaAlg k` with
the ratio of `jointGridDensity` evaluated on `droppedGridEval k` (`1 ≤ k`). -/
theorem rnDeriv_trim_gridSigmaAlg_ae_eq {δ L : ℝ} {σ η : ℝ → ℝ}
    (hpair : IsRegDiffCoeffPair δ L σ η) (x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((canonicalDiffLaw σ x).trim (gridSigmaAlg_le k)).rnDeriv
        ((canonicalDiffLaw η x).trim (gridSigmaAlg_le k)) =ᵐ[
          (canonicalDiffLaw η x).trim (gridSigmaAlg_le k)]
      fun γ ↦ ENNReal.ofReal
        (jointGridDensity σ x k (droppedGridEval k γ) /
          jointGridDensity η x k (droppedGridEval k γ)) := by
  have hr_meas : @Measurable C(unitInterval, ℝ) ℝ≥0∞ (gridSigmaAlg k) _
      (fun γ ↦ ENNReal.ofReal
        (jointGridDensity σ x k (droppedGridEval k γ) /
          jointGridDensity η x k (droppedGridEval k γ))) :=
    ((measurable_jointGridDensity_droppedGridEval_gridSigmaAlg σ x k).div
      (measurable_jointGridDensity_droppedGridEval_gridSigmaAlg η x k)).ennreal_ofReal
  have : @SigmaFinite C(unitInterval, ℝ) (gridSigmaAlg k)
      ((canonicalDiffLaw η x).trim (gridSigmaAlg_le k)) := inferInstance
  rw [canonicalDiffLaw_trim_gridSigmaAlg_eq_withDensity hpair x hk]
  exact @Measure.rnDeriv_withDensity _ (gridSigmaAlg k)
    ((canonicalDiffLaw η x).trim (gridSigmaAlg_le k)) _ _ hr_meas

/-- Trimmed-measure almost-everywhere identification of `llr` on `gridSigmaAlg k` with
`Real.log (jointGridDensity σ x k (droppedGridEval k γ) / jointGridDensity η x k
(droppedGridEval k γ))` for `1 ≤ k` under `IsRegDiffCoeffPair δ L σ η`. -/
theorem llr_trim_gridSigmaAlg_ae_eq_trim {δ L : ℝ} {σ η : ℝ → ℝ}
    (hpair : IsRegDiffCoeffPair δ L σ η) (x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ γ ∂((canonicalDiffLaw σ x).trim (gridSigmaAlg_le k)),
      llr ((canonicalDiffLaw σ x).trim (gridSigmaAlg_le k))
          ((canonicalDiffLaw η x).trim (gridSigmaAlg_le k)) γ =
        Real.log (jointGridDensity σ x k (droppedGridEval k γ) /
          jointGridDensity η x k (droppedGridEval k γ)) := by
  have hac := canonicalDiffLaw_trim_gridSigmaAlg_ac hpair x hk
  filter_upwards [hac.ae_le (rnDeriv_trim_gridSigmaAlg_ae_eq hpair x hk)] with γ hγ
  rw [llr_def]; dsimp only
  rw [hγ, ENNReal.toReal_ofReal
    (div_nonneg (jointGridDensity_nonneg σ x k _) (jointGridDensity_nonneg η x k _))]

/-- Path-space almost-everywhere identification of `llr` on `gridSigmaAlg k` with
`Real.log (jointGridDensity σ x k (droppedGridEval k γ) / jointGridDensity η x k
(droppedGridEval k γ))` under `canonicalDiffLaw σ x` for `1 ≤ k` and
`IsRegDiffCoeffPair δ L σ η`. -/
theorem llr_trim_gridSigmaAlg_ae_eq {δ L : ℝ} {σ η : ℝ → ℝ}
    (hpair : IsRegDiffCoeffPair δ L σ η) (x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ γ ∂(canonicalDiffLaw σ x),
      llr ((canonicalDiffLaw σ x).trim (gridSigmaAlg_le k))
          ((canonicalDiffLaw η x).trim (gridSigmaAlg_le k)) γ =
        Real.log (jointGridDensity σ x k (droppedGridEval k γ) /
          jointGridDensity η x k (droppedGridEval k γ)) :=
  ae_of_ae_trim (gridSigmaAlg_le k) (llr_trim_gridSigmaAlg_ae_eq_trim hpair x hk)

/-- Expectation identity equating the trimmed `llr` integral on `gridSigmaAlg k` with the
path-space integral of `log (jointGridDensity σ / jointGridDensity η)` for `1 ≤ k` under
`IsRegDiffCoeffPair δ L σ η`. -/
theorem integral_llr_trim_gridSigmaAlg_eq_log_jointGridDensity {δ L : ℝ} {σ η : ℝ → ℝ}
    (hpair : IsRegDiffCoeffPair δ L σ η) (x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (∫ γ, llr ((canonicalDiffLaw σ x).trim (gridSigmaAlg_le k))
        ((canonicalDiffLaw η x).trim (gridSigmaAlg_le k)) γ
        ∂((canonicalDiffLaw σ x).trim (gridSigmaAlg_le k))) =
      ∫ γ, Real.log (jointGridDensity σ x k (droppedGridEval k γ) /
          jointGridDensity η x k (droppedGridEval k γ)) ∂(canonicalDiffLaw σ x) := by
  have hlog_sm : @StronglyMeasurable C(unitInterval, ℝ) ℝ _ (gridSigmaAlg k)
      (fun γ ↦ Real.log (jointGridDensity σ x k (droppedGridEval k γ) /
        jointGridDensity η x k (droppedGridEval k γ))) :=
    (Real.measurable_log.comp
      ((measurable_jointGridDensity_droppedGridEval_gridSigmaAlg σ x k).div
        (measurable_jointGridDensity_droppedGridEval_gridSigmaAlg η x k))).stronglyMeasurable
  rw [integral_congr_ae (llr_trim_gridSigmaAlg_ae_eq_trim hpair x hk),
    integral_trim (gridSigmaAlg_le k) hlog_sm]

end GridLogLikelihoodRatio

end

end Papers.arxiv_2207_03312

end
