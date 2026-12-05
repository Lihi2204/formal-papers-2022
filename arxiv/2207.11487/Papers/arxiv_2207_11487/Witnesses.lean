module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dat Thai Van, "A note on convergence in
   mean for $d$-dimensional arrays of random vectors in Hilbert spaces under the Ces\`{a}ro
   uniform integrability", arXiv:2207.11487 (v1), https://arxiv.org/abs/2207.11487. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.Bases
public import Papers.arxiv_2207_11487.CesaroCriteria
public import Papers.arxiv_2207_11487.MeanConvergence

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Non-Degenerate Intended-Domain Witnesses for Mean Convergence and Cesàro Criteria

This module constructs two concrete, non-degenerate probability-space witnesses demonstrating that
the hypotheses of the main results in `arXiv:2207.11487` are jointly consistent and inhabited on
intended infinite-product and non-uniformly-integrable domains:

1. **Infinite-product Rademacher array in a non-scalar real separable Hilbert space**:
   On $\Omega = (\mathbb{Z}^d_+ \to \mathrm{Bool})$ equipped with the infinite product of fair
   coin-flip measures $\mu = \bigotimes_{\mathbf{n} \in \mathbb{Z}^d_+} (\tfrac{1}{2}\delta_{\top}
   + \tfrac{1}{2}\delta_{\bot})$ and target Hilbert space $\mathcal{H} = \mathbb{R}^2$
   (`EuclideanSpace ℝ (Fin 2)`), the array
   $X_{\mathbf{n}}(\omega) = (\pm 1, \mp 1)$ is measurable, non-constant, pairwise independent,
   centered ($\mathbb{E} X_{\mathbf{n}} = 0$), square-integrable, and satisfies Cesàro uniform
   integrability of $\{\|X_{\mathbf{n}}\|^p\}$ for every $p > 0$ (as well as
   $\{\|X_{\mathbf{n}}\|\}$),
   thereby jointly witnessing `theorem21`, `lemma24`, `theorem22`, `theorem31`, and `theorem32_ii`.
2. **Unbounded (non-uniformly-integrable) Cesàro uniformly integrable array**:
   On $([0, 1], \mathrm{Lebesgue})$, the $1$-dimensional array
   $Y_n(\omega) = m^5 \mathbf{1}_{(-\infty, m^{-4})}(\omega)$ when $n_1 = m^4$ ($m \ge 1$) and $0$
   otherwise is measurable and Cesàro uniformly integrable (so `theorem31`, `theorem31_real`, and
   `theorem32_ii` apply), while $\mathbb{E}|Y_{(m^4)}| = m \to \infty$ as $m \to \infty$,
   witnessing that Cesàro uniform integrability strictly extends ordinary uniform integrability.

## Main declarations

* `Papers.arxiv_2207_11487.rademacherBoolMeasure`,
  `Papers.arxiv_2207_11487.rademacherProductMeasure`,
  `Papers.arxiv_2207_11487.rademacherArray`,
  `Papers.arxiv_2207_11487.exists_hilbert_rademacher_array_witness`:
  infinite-product Rademacher witness in `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2207_11487.unboundedCuiMeasure`,
  `Papers.arxiv_2207_11487.unboundedCuiArray`,
  `Papers.arxiv_2207_11487.exists_unbounded_cesaroUniformIntegrable_witness`:
  unbounded $L^1$-norm Cesàro uniformly integrable witness on `[0, 1]`.

## Source correspondence

Cites `Dat.tex` (`arXiv:2207.11487`, Sections 1–3):
* Section 2, Theorems  and , Lemma , and
  Section 3, Theorems  and :
  `exists_hilbert_rademacher_array_witness`.
* Section 1 (Cesàro uniform integrability) and Section 3, Theorems  and
  : `exists_unbounded_cesaroUniformIntegrable_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_11487

open Filter Finset MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal Topology

/-! ### Helper for constant arrays -/

private theorem cesaroUniformIntegrable_const {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (c : ℝ) :
    CesaroUniformIntegrable (fun (_ : Lattice d) (_ : Ω) ↦ c) μ := by
  rw [cesaroUniformIntegrable_iff_forall_lt]
  intro ε hε
  refine ⟨|c| + 1, fun n ↦ ?_⟩
  have hset : ({_ω : Ω | |c| + 1 < |c|} : Set Ω) = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    linarith
  have hzero : cesaroTailAvg (fun (_ : Lattice d) (_ : Ω) ↦ c) μ (|c| + 1) n = 0 := by
    rw [cesaroTailAvg_def]
    simp_rw [hset]
    simp
  rw [hzero]
  exact hε

/-! ### Witness 1: Infinite-product Rademacher array in a 2D real Hilbert space -/

/-- Fair Bernoulli probability measure $\frac{1}{2}\delta_{\top} + \frac{1}{2}\delta_{\bot}$
on `Bool`. -/
noncomputable def rademacherBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `rademacherBoolMeasure`. -/
theorem rademacherBoolMeasure_def :
    rademacherBoolMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false :=
  rfl

/-- `rademacherBoolMeasure` is a probability measure on `Bool`. -/
instance isProbabilityMeasure_rademacherBoolMeasure :
    IsProbabilityMeasure rademacherBoolMeasure :=
  ⟨by simp [rademacherBoolMeasure_def, ENNReal.inv_two_add_inv_two]⟩

/-- Infinite product probability measure on `Lattice d → Bool` with fair Bernoulli marginals. -/
noncomputable def rademacherProductMeasure (d : ℕ) : Measure (Lattice d → Bool) :=
  Measure.infinitePi fun _ : Lattice d ↦ rademacherBoolMeasure

/-- Definitional unfolding of `rademacherProductMeasure`. -/
theorem rademacherProductMeasure_def (d : ℕ) :
    rademacherProductMeasure d = Measure.infinitePi fun _ : Lattice d ↦ rademacherBoolMeasure :=
  rfl

/-- `rademacherProductMeasure d` is a probability measure on `Lattice d → Bool`. -/
instance isProbabilityMeasure_rademacherProductMeasure (d : ℕ) :
    IsProbabilityMeasure (rademacherProductMeasure d) := by
  rw [rademacherProductMeasure_def]
  infer_instance

private noncomputable def rademacherDir (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun j ↦
    if j = 0 then (if b then 1 else -1) else (if b then -1 else 1)

private lemma rademacherDir_false : rademacherDir false = -rademacherDir true := by
  ext j
  fin_cases j <;> simp [rademacherDir]

private lemma measurable_rademacherDir : Measurable rademacherDir :=
  fun _ _ ↦ trivial

/-- $d$-dimensional Rademacher array taking values $(\pm 1, \mp 1)$ in `EuclideanSpace ℝ (Fin 2)`
on the infinite product space `Lattice d → Bool`. -/
noncomputable def rademacherArray (d : ℕ) (n : Lattice d) (ω : Lattice d → Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  (if ω n then (1 : ℝ) else -1) • EuclideanSpace.single (0 : Fin 2) 1 +
    (if ω n then (-1 : ℝ) else 1) • EuclideanSpace.single (1 : Fin 2) 1

/-- Definitional unfolding of `rademacherArray`. -/
theorem rademacherArray_def (d : ℕ) (n : Lattice d) (ω : Lattice d → Bool) :
    rademacherArray d n ω =
      (if ω n then (1 : ℝ) else -1) • EuclideanSpace.single (0 : Fin 2) 1 +
        (if ω n then (-1 : ℝ) else 1) • EuclideanSpace.single (1 : Fin 2) 1 :=
  rfl

private lemma rademacherArray_eq_dir (d : ℕ) (n : Lattice d) (ω : Lattice d → Bool) :
    rademacherArray d n ω = rademacherDir (ω n) := by
  ext j
  fin_cases j <;> cases h : ω n <;> simp [rademacherArray_def, rademacherDir, h]

/-- Each entry of `rademacherArray d` is non-constant, taking distinct values on the all-`true`
and all-`false` configurations. -/
theorem rademacherArray_apply_true_ne_false (d : ℕ) (n : Lattice d) :
    rademacherArray d n (fun _ ↦ true) ≠ rademacherArray d n (fun _ ↦ false) := by
  intro h
  have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  simp [rademacherArray_eq_dir, rademacherDir] at h0
  norm_num at h0

/-- Each entry of `rademacherArray d` is measurable. -/
theorem measurable_rademacherArray (d : ℕ) : ∀ n, Measurable (rademacherArray d n) := by
  intro n
  have heq : rademacherArray d n = rademacherDir ∘ fun ω : Lattice d → Bool ↦ ω n :=
    funext (rademacherArray_eq_dir d n)
  rw [heq]
  exact measurable_rademacherDir.comp (measurable_pi_apply n)

/-- The entries of `rademacherArray d` are pairwise independent under
`rademacherProductMeasure d`. -/
theorem pairwise_indepFun_rademacherArray (d : ℕ) :
    Pairwise fun i j ↦ rademacherArray d i ⟂ᵢ[rademacherProductMeasure d] rademacherArray d j := by
  have hind :
      iIndepFun (fun (i : Lattice d) (ω : Lattice d → Bool) ↦ ω i)
        (rademacherProductMeasure d) := by
    rw [rademacherProductMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ : Lattice d ↦ (id : Bool → Bool)) fun _ ↦ measurable_id
  intro i j hij
  have heqi : rademacherArray d i = fun ω ↦ rademacherDir (ω i) :=
    funext (rademacherArray_eq_dir d i)
  have heqj : rademacherArray d j = fun ω ↦ rademacherDir (ω j) :=
    funext (rademacherArray_eq_dir d j)
  rw [heqi, heqj]
  exact (hind.indepFun hij).comp measurable_rademacherDir measurable_rademacherDir

/-- Every entry of `rademacherArray d` has mean zero under `rademacherProductMeasure d`. -/
theorem integral_rademacherArray (d : ℕ) :
    ∀ n, ∫ ω, rademacherArray d n ω ∂(rademacherProductMeasure d) = 0 := by
  intro n
  have heq : rademacherArray d n = fun ω ↦ rademacherDir (ω n) :=
    funext (rademacherArray_eq_dir d n)
  rw [heq, ← integral_map (measurable_pi_apply n).aemeasurable
    measurable_rademacherDir.aestronglyMeasurable,
    rademacherProductMeasure_def, Measure.infinitePi_map_eval]
  have hint_dirac : ∀ b : Bool, Integrable rademacherDir (Measure.dirac b) := fun b ↦
    Integrable.of_bound measurable_rademacherDir.aestronglyMeasurable
      (max ‖rademacherDir true‖ ‖rademacherDir false‖)
      (ae_of_all _ fun x ↦ by cases x <;> simp)
  have hint_t : Integrable rademacherDir ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (hint_dirac true).smul_measure (by norm_num)
  have hint_f : Integrable rademacherDir ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (hint_dirac false).smul_measure (by norm_num)
  rw [rademacherBoolMeasure_def, integral_add_measure hint_t hint_f,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    rademacherDir_false, smul_neg, add_neg_cancel]

private lemma norm_rademacherArray_eq (d : ℕ) (n : Lattice d) (ω : Lattice d → Bool) :
    ‖rademacherArray d n ω‖ = ‖rademacherDir true‖ := by
  rw [rademacherArray_eq_dir]
  cases h : ω n
  · rw [rademacherDir_false, norm_neg]
  · rfl

/-- For every $p > 0$, $\{\|X_{\mathbf{n}}\|^p\}$ is Cesàro uniformly integrable for
`rademacherArray d`. -/
theorem cesaroUniformIntegrable_rademacherArray_norm_rpow (d : ℕ) (p : ℝ) :
    CesaroUniformIntegrable (fun n ω ↦ ‖rademacherArray d n ω‖ ^ p)
      (rademacherProductMeasure d) := by
  have heq : (fun n ω ↦ ‖rademacherArray d n ω‖ ^ p) =
      fun (_ : Lattice d) (_ : Lattice d → Bool) ↦ ‖rademacherDir true‖ ^ p := by
    ext n ω
    rw [norm_rademacherArray_eq]
  rw [heq]
  exact cesaroUniformIntegrable_const (rademacherProductMeasure d) (‖rademacherDir true‖ ^ p)

/-- $\{\|X_{\mathbf{n}}\|\}$ is Cesàro uniformly integrable for `rademacherArray d`. -/
theorem cesaroUniformIntegrable_rademacherArray_norm (d : ℕ) :
    CesaroUniformIntegrable (fun n ω ↦ ‖rademacherArray d n ω‖)
      (rademacherProductMeasure d) := by
  have heq : (fun n ω ↦ ‖rademacherArray d n ω‖) =
      fun (_ : Lattice d) (_ : Lattice d → Bool) ↦ ‖rademacherDir true‖ := by
    ext n ω
    rw [norm_rademacherArray_eq]
  rw [heq]
  exact cesaroUniformIntegrable_const (rademacherProductMeasure d) ‖rademacherDir true‖

/-- Joint non-degenerate intended-domain witness in the 2-dimensional real separable Hilbert space
`EuclideanSpace ℝ (Fin 2)` over the infinite-product Rademacher space `Lattice d → Bool`,
simultaneously satisfying `theorem21`, `lemma24`, `theorem22`, `theorem31`, and `theorem32_ii`. -/
theorem exists_hilbert_rademacher_array_witness {d : ℕ} (hd : 0 < d) :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : SeparableSpace H) (_ : MeasurableSpace H) (_ : BorelSpace H)
      (X : Lattice d → Ω → H),
      (∃ e₀ e₁ : H, ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ inner ℝ e₀ e₁ = 0) ∧
      (∀ n, Measurable (X n)) ∧
      (∃ ω₁ ω₂ : Ω, ∀ n : Lattice d, X n ω₁ ≠ X n ω₂) ∧
      (Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) ∧
      (∀ n, ∫ ω, X n ω ∂μ = 0) ∧
      (∀ n, MemLp (X n) 2 μ) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : Lattice d,
        Integrable (fun ω ↦ maxPartialNorm X n ω ^ 2) μ ∧
        ∫ ω, maxPartialNorm X n ω ^ 2 ∂μ ≤
          C * (∏ r : Fin d, Real.log (2 * ((n r : ℕ) : ℝ)) ^ 2) *
            ∑ i ∈ latticeIic n, ∫ ω, ‖X i ω‖ ^ 2 ∂μ) ∧
      (∀ p : ℝ, 0 < p → p < 1 →
        CesaroUniformIntegrable (fun n ω ↦ ‖X n ω‖ ^ p) μ ∧
        (∀ n : Lattice d,
          Integrable (fun ω ↦ (maxPartialNorm X n ω / ((latticeNorm n : ℕ) : ℝ) ^ (1 / p)) ^ p) μ) ∧
        Tendsto
          (fun n : Lattice d ↦
            ∫ ω, (maxPartialNorm X n ω / ((latticeNorm n : ℕ) : ℝ) ^ (1 / p)) ^ p ∂μ)
          (latticeAtTop d) (𝓝 0)) ∧
      CesaroUniformIntegrable (fun n ω ↦ ‖X n ω‖) μ ∧
      ((∀ n : Lattice d,
          Integrable (fun ω ↦ maxPartialNorm (fun i ω' ↦ X i ω' - ∫ z, X i z ∂μ) n ω /
            (latticeNorm n : ℝ)) μ) ∧
        Tendsto
          (fun n : Lattice d ↦
            ∫ ω, maxPartialNorm (fun i ω' ↦ X i ω' - ∫ z, X i z ∂μ) n ω /
              (latticeNorm n : ℝ) ∂μ)
          (latticeAtTop d) (𝓝 0)) ∧
      ((⨆ n : Lattice d,
          (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, ∫⁻ ω, ‖‖X i ω‖‖ₑ ∂μ) < ⊤ ∧
        ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
          ∀ A : Lattice d → Set Ω, (∀ n, MeasurableSet (A n)) →
            (⨆ n : Lattice d, (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, μ (A i)) < δ →
            (⨆ n : Lattice d,
              (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, ∫⁻ ω in A i, ‖‖X i ω‖‖ₑ ∂μ) < ε) ∧
      (∃ φ : ℝ → ℝ,
        Measurable φ ∧
        φ 0 = 0 ∧
        (∀ t ≥ 0, 0 ≤ φ t) ∧
        MonotoneOn (fun t ↦ φ t / t) (Set.Ioi 0) ∧
        Tendsto (fun t ↦ φ t / t) atTop atTop ∧
        (∀ n, Integrable (fun ω ↦ φ |‖X n ω‖|) μ) ∧
        BddAbove (Set.range fun n : Lattice d ↦
          (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, φ |‖X i ω‖| ∂μ) ∧
        (∀ n : Lattice d,
          (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, φ |‖X i ω‖| ∂μ ≤ 1)) := by
  refine ⟨Lattice d → Bool, inferInstance, rademacherProductMeasure d, inferInstance,
    EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, rademacherArray d, ?_⟩
  have hmeas := measurable_rademacherArray d
  have hindep := pairwise_indepFun_rademacherArray d
  have hmean := integral_rademacherArray d
  have hmem2 : ∀ n, MemLp (rademacherArray d n) 2 (rademacherProductMeasure d) := fun n ↦
    MemLp.of_bound (hmeas n).aestronglyMeasurable ‖rademacherDir true‖
      (ae_of_all _ fun ω ↦ (norm_rademacherArray_eq d n ω).le)
  have hCUI_norm := cesaroUniformIntegrable_rademacherArray_norm d
  have hmeas_norm : ∀ n, Measurable fun ω ↦ ‖rademacherArray d n ω‖ :=
    fun n ↦ (hmeas n).norm
  have hortho : ∃ e₀ e₁ : EuclideanSpace ℝ (Fin 2),
      ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ inner ℝ e₀ e₁ = 0 := by
    refine ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp [EuclideanSpace.inner_single_left]
  refine ⟨hortho, hmeas,
    ⟨fun _ ↦ true, fun _ ↦ false, rademacherArray_apply_true_ne_false d⟩,
    hindep, hmean, hmem2, lemma24 hindep hmem2 hmean, ?_, hCUI_norm,
    theorem22 hd hmeas hindep hCUI_norm, (theorem31 hmeas_norm).mp hCUI_norm,
    theorem32_ii hmeas_norm hCUI_norm⟩
  intro p hp0 hp1
  have hCUI_p := cesaroUniformIntegrable_rademacherArray_norm_rpow d p
  exact ⟨hCUI_p, theorem21 hd hp0 hp1 hmeas hCUI_p⟩

/-! ### Witness 2: Unbounded Cesàro uniformly integrable array on `[0, 1]` -/

/-- Lebesgue measure restricted to `[0, 1]`, serving as the underlying probability measure for the
unbounded Cesàro uniformly integrable witness. -/
noncomputable def unboundedCuiMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `unboundedCuiMeasure`. -/
theorem unboundedCuiMeasure_def :
    unboundedCuiMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) :=
  rfl

/-- `unboundedCuiMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_unboundedCuiMeasure :
    IsProbabilityMeasure unboundedCuiMeasure :=
  ⟨by simp [unboundedCuiMeasure_def]⟩

/-- The $1$-dimensional array $Y_n(\omega) = m^5 \mathbf{1}_{(-\infty, m^{-4})}(\omega)$ when
$n_1 = m^4$ for a positive integer $m = \lfloor\sqrt{\lfloor\sqrt{n_1}\rfloor}\rfloor$, and $0$
otherwise. -/
noncomputable def unboundedCuiArray (n : Lattice 1) (ω : ℝ) : ℝ :=
  let m : ℕ := Nat.sqrt (Nat.sqrt (n 0 : ℕ))
  if m ^ 4 = (n 0 : ℕ) then (if ω < 1 / (m : ℝ) ^ 4 then (m : ℝ) ^ 5 else 0) else 0

/-- Definitional unfolding of `unboundedCuiArray`. -/
theorem unboundedCuiArray_def (n : Lattice 1) (ω : ℝ) :
    unboundedCuiArray n ω =
      let m : ℕ := Nat.sqrt (Nat.sqrt (n 0 : ℕ))
      if m ^ 4 = (n 0 : ℕ) then (if ω < 1 / (m : ℝ) ^ 4 then (m : ℝ) ^ 5 else 0) else 0 :=
  rfl

/-- `unboundedCuiArray` takes nonnegative values everywhere. -/
theorem unboundedCuiArray_nonneg (n : Lattice 1) (ω : ℝ) : 0 ≤ unboundedCuiArray n ω := by
  rw [unboundedCuiArray_def]
  dsimp only
  split_ifs <;> positivity

/-- Every entry of `unboundedCuiArray` is measurable. -/
theorem measurable_unboundedCuiArray : ∀ n, Measurable (unboundedCuiArray n) := by
  intro n
  rw [funext (unboundedCuiArray_def n)]
  dsimp only
  split_ifs
  · exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  · exact measurable_const

private lemma unboundedCui_Ico_union_Icc (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Set.Ico 0 c ∪ Set.Icc c 1 = Set.Icc 0 1 := by
  ext ω
  simp only [Set.mem_union, Set.mem_Ico, Set.mem_Icc]
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact ⟨h0, h1.le.trans hc1⟩
    · exact ⟨hc0.trans h0, h1⟩
  · rintro ⟨h0, h1⟩
    rcases lt_or_ge ω c with hlt | hge
    · exact Or.inl ⟨h0, hlt⟩
    · exact Or.inr ⟨hge, h1⟩

private lemma unboundedCui_eqOn_Ico (n : Lattice 1)
    (hm : (Nat.sqrt (Nat.sqrt (n 0 : ℕ))) ^ 4 = (n 0 : ℕ)) :
    Set.EqOn (fun ω ↦ |unboundedCuiArray n ω|)
      (fun _ ↦ ((Nat.sqrt (Nat.sqrt (n 0 : ℕ)) : ℝ) ^ 5))
      (Set.Ico 0 (1 / ((Nat.sqrt (Nat.sqrt (n 0 : ℕ)) : ℝ) ^ 4))) := by
  intro ω hω
  dsimp only
  have hlt : ω < 1 / ((Nat.sqrt (Nat.sqrt (n 0 : ℕ)) : ℝ) ^ 4) := hω.2
  rw [abs_of_nonneg (unboundedCuiArray_nonneg n ω), unboundedCuiArray_def]
  dsimp only
  split_ifs
  rfl

private lemma unboundedCui_eqOn_Icc (n : Lattice 1)
    (hm : (Nat.sqrt (Nat.sqrt (n 0 : ℕ))) ^ 4 = (n 0 : ℕ)) :
    Set.EqOn (fun ω ↦ |unboundedCuiArray n ω|) (fun _ ↦ (0 : ℝ))
      (Set.Icc (1 / ((Nat.sqrt (Nat.sqrt (n 0 : ℕ)) : ℝ) ^ 4)) 1) := by
  intro ω hω
  dsimp only
  have hnlt : ¬ (ω < 1 / ((Nat.sqrt (Nat.sqrt (n 0 : ℕ)) : ℝ) ^ 4)) := not_lt.mpr hω.1
  rw [abs_of_nonneg (unboundedCuiArray_nonneg n ω), unboundedCuiArray_def]
  dsimp only
  split_ifs
  rfl

private lemma one_le_sqrt_sqrt_of_fourthPower (n : Lattice 1)
    (hm : (Nat.sqrt (Nat.sqrt (n 0 : ℕ))) ^ 4 = (n 0 : ℕ)) :
    1 ≤ Nat.sqrt (Nat.sqrt (n 0 : ℕ)) := by
  by_contra h0
  have hm0 : Nat.sqrt (Nat.sqrt (n 0 : ℕ)) = 0 := by omega
  have hn0 : (n 0 : ℕ) = 0 := by
    rw [← hm, hm0]
    norm_num
  exact (n 0).ne_zero hn0

private lemma integrable_unboundedCuiArray (n : Lattice 1) :
    Integrable (unboundedCuiArray n) unboundedCuiMeasure := by
  by_cases hm : (Nat.sqrt (Nat.sqrt (n 0 : ℕ))) ^ 4 = (n 0 : ℕ)
  · let m : ℕ := Nat.sqrt (Nat.sqrt (n 0 : ℕ))
    let c : ℝ := 1 / (m : ℝ) ^ 4
    have hm_real : (1 : ℝ) ≤ (m : ℝ) :=
      Nat.one_le_cast.mpr (one_le_sqrt_sqrt_of_fourthPower n hm)
    have hpow_ge : (1 : ℝ) ≤ (m : ℝ) ^ 4 := one_le_pow₀ hm_real
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ 4 := zero_lt_one.trans_le hpow_ge
    have hc0 : 0 ≤ c := div_nonneg zero_le_one hpow_pos.le
    have hc1 : c ≤ 1 := div_le_one_of_le₀ hpow_ge hpow_pos.le
    have hL : IntegrableOn (unboundedCuiArray n) (Set.Ico 0 c) volume := by
      refine (integrableOn_const (C := (m : ℝ) ^ 5) measure_Ico_lt_top.ne).congr_fun
        (fun ω hω ↦ ?_) measurableSet_Ico
      have h := (unboundedCui_eqOn_Ico n hm hω).symm
      dsimp only at h
      rwa [abs_of_nonneg (unboundedCuiArray_nonneg n ω)] at h
    have hR : IntegrableOn (unboundedCuiArray n) (Set.Icc c 1) volume := by
      refine (integrableOn_const (C := (0 : ℝ)) measure_Icc_lt_top.ne).congr_fun
        (fun ω hω ↦ ?_) measurableSet_Icc
      have h := (unboundedCui_eqOn_Icc n hm hω).symm
      dsimp only at h
      rwa [abs_of_nonneg (unboundedCuiArray_nonneg n ω)] at h
    rw [unboundedCuiMeasure_def]
    change IntegrableOn (unboundedCuiArray n) (Set.Icc 0 1) volume
    rw [← unboundedCui_Ico_union_Icc c hc0 hc1]
    exact integrableOn_union.mpr ⟨hL, hR⟩
  · have hzero : unboundedCuiArray n = 0 := by
      ext ω
      simp [unboundedCuiArray_def, hm]
    rw [hzero]
    exact integrable_zero _ _ _

private lemma integral_abs_unboundedCuiArray_of_fourthPower (n : Lattice 1)
    (hm : (Nat.sqrt (Nat.sqrt (n 0 : ℕ))) ^ 4 = (n 0 : ℕ)) :
    ∫ ω, |unboundedCuiArray n ω| ∂unboundedCuiMeasure =
      (Nat.sqrt (Nat.sqrt (n 0 : ℕ)) : ℝ) := by
  let m : ℕ := Nat.sqrt (Nat.sqrt (n 0 : ℕ))
  let c : ℝ := 1 / (m : ℝ) ^ 4
  have hm_real : (1 : ℝ) ≤ (m : ℝ) :=
    Nat.one_le_cast.mpr (one_le_sqrt_sqrt_of_fourthPower n hm)
  have hpow_ge : (1 : ℝ) ≤ (m : ℝ) ^ 4 := one_le_pow₀ hm_real
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ 4 := zero_lt_one.trans_le hpow_ge
  have hc0 : 0 ≤ c := div_nonneg zero_le_one hpow_pos.le
  have hc1 : c ≤ 1 := div_le_one_of_le₀ hpow_ge hpow_pos.le
  have hdisj : Disjoint (Set.Ico 0 c) (Set.Icc c 1) :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  have hL_int : IntegrableOn (fun ω ↦ |unboundedCuiArray n ω|) (Set.Ico 0 c) volume :=
    (integrableOn_const (C := (m : ℝ) ^ 5) measure_Ico_lt_top.ne).congr_fun
      (fun ω hω ↦ (unboundedCui_eqOn_Ico n hm hω).symm) measurableSet_Ico
  have hR_int : IntegrableOn (fun ω ↦ |unboundedCuiArray n ω|) (Set.Icc c 1) volume :=
    (integrableOn_const (C := (0 : ℝ)) measure_Icc_lt_top.ne).congr_fun
      (fun ω hω ↦ (unboundedCui_eqOn_Icc n hm hω).symm) measurableSet_Icc
  rw [unboundedCuiMeasure_def, ← unboundedCui_Ico_union_Icc c hc0 hc1,
    setIntegral_union hdisj measurableSet_Icc hL_int hR_int]
  have hL : ∫ ω in Set.Ico 0 c, |unboundedCuiArray n ω| = c * (m : ℝ) ^ 5 := by
    rw [setIntegral_congr_fun measurableSet_Ico (unboundedCui_eqOn_Ico n hm), setIntegral_const,
      smul_eq_mul, Real.volume_real_Ico, sub_zero, max_eq_left hc0]
  have hR : ∫ ω in Set.Icc c 1, |unboundedCuiArray n ω| = 0 := by
    rw [setIntegral_congr_fun measurableSet_Icc (unboundedCui_eqOn_Icc n hm), setIntegral_const,
      smul_zero]
  rw [hL, hR, add_zero]
  dsimp [c]
  field_simp [hm_real]
  ring

private lemma lintegral_enorm_unboundedCuiArray_of_fourthPower (n : Lattice 1)
    (hm : (Nat.sqrt (Nat.sqrt (n 0 : ℕ))) ^ 4 = (n 0 : ℕ)) :
    ∫⁻ ω, ‖unboundedCuiArray n ω‖ₑ ∂unboundedCuiMeasure =
      (Nat.sqrt (Nat.sqrt (n 0 : ℕ)) : ℝ≥0∞) := by
  have hfun : (fun ω ↦ ‖unboundedCuiArray n ω‖ₑ) =
      fun ω ↦ ENNReal.ofReal |unboundedCuiArray n ω| := by
    ext ω
    exact Real.eNorm_eq_ofReal_abs _
  rw [hfun, ← ofReal_integral_eq_lintegral_ofReal (integrable_unboundedCuiArray n).abs
    (ae_of_all _ fun ω ↦ abs_nonneg _),
    integral_abs_unboundedCuiArray_of_fourthPower n hm, ENNReal.ofReal_natCast]

private lemma lintegral_enorm_unboundedCuiArray_of_not_fourthPower (n : Lattice 1)
    (hm : (Nat.sqrt (Nat.sqrt (n 0 : ℕ))) ^ 4 ≠ (n 0 : ℕ)) :
    ∫⁻ ω, ‖unboundedCuiArray n ω‖ₑ ∂unboundedCuiMeasure = 0 := by
  have hzero : (fun ω ↦ ‖unboundedCuiArray n ω‖ₑ) = fun _ ↦ 0 := by
    ext ω
    simp [unboundedCuiArray_def, hm]
  rw [hzero, lintegral_zero]

private lemma fourthPower_sqrt_sqrt (m : ℕ) : Nat.sqrt (Nat.sqrt (m ^ 4)) = m := by
  have h4 : m ^ 4 = (m ^ 2) * (m ^ 2) := by ring
  have h2 : m ^ 2 = m * m := by ring
  rw [h4, Nat.sqrt_eq, h2, Nat.sqrt_eq]

private lemma sqrt_sqrt_fourthPower_le (N : ℕ) : (Nat.sqrt (Nat.sqrt N)) ^ 4 ≤ N := by
  let s : ℕ := Nat.sqrt N
  let m : ℕ := Nat.sqrt s
  have hm2 : m ^ 2 ≤ s := by
    rw [sq]
    exact Nat.sqrt_le s
  have hs2 : s ^ 2 ≤ N := by
    rw [sq]
    exact Nat.sqrt_le N
  have hm4 : m ^ 4 ≤ s ^ 2 := by
    calc
      m ^ 4 = (m ^ 2) ^ 2 := by ring
      _ ≤ s ^ 2 := Nat.pow_le_pow_left hm2 2
  exact hm4.trans hs2

/-- `unboundedCuiArray` is Cesàro uniformly integrable with respect to `unboundedCuiMeasure`. -/
theorem cesaroUniformIntegrable_unboundedCuiArray :
    CesaroUniformIntegrable unboundedCuiArray unboundedCuiMeasure := by
  rw [cesaroUniformIntegrable_iff_forall_lt]
  intro ε hε
  obtain ⟨K, hK1, hKε⟩ : ∃ K : ℕ, 1 ≤ K ∧ ((K ^ 2 : ℕ) : ℝ≥0∞)⁻¹ < ε := by
    by_cases htop : ε = ⊤
    · subst htop
      exact ⟨1, le_rfl, by simp⟩
    · obtain ⟨K₀, hK₀⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr hε.ne')
      let K : ℕ := max K₀ 1
      have hK1 : 1 ≤ K := le_max_right K₀ 1
      have hεK : ε⁻¹ < (K : ℝ≥0∞) :=
        hK₀.trans_le (Nat.cast_le.mpr (le_max_left K₀ 1))
      have hKK2 : (K : ℝ≥0∞) ≤ ((K ^ 2 : ℕ) : ℝ≥0∞) :=
        Nat.cast_le.mpr (Nat.le_self_pow (by norm_num) K)
      have hlt : ((K ^ 2 : ℕ) : ℝ≥0∞)⁻¹ < ε := by
        calc
          ((K ^ 2 : ℕ) : ℝ≥0∞)⁻¹ ≤ (K : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv' hKK2
          _ < (ε⁻¹)⁻¹ := ENNReal.inv_lt_inv.mpr hεK
          _ = ε := inv_inv ε
      exact ⟨K, hK1, hlt⟩
  refine ⟨(K : ℝ) ^ 5, fun n ↦ ?_⟩
  let N : ℕ := (n 0 : ℕ)
  let M : ℕ := Nat.sqrt (Nat.sqrt N)
  rcases le_or_gt M K with hMK | hKM
  · have htail_zero : ∀ i ∈ latticeIic n,
        ∫⁻ ω in {ω | (K : ℝ) ^ 5 < |unboundedCuiArray i ω|},
          ‖unboundedCuiArray i ω‖ₑ ∂unboundedCuiMeasure = 0 := by
      intro i hi
      have hiN : (i 0 : ℕ) ≤ N := (mem_latticeIic.mp hi) 0
      have him : Nat.sqrt (Nat.sqrt (i 0 : ℕ)) ≤ K :=
        (Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt hiN)).trans hMK
      have hempty : {ω : ℝ | (K : ℝ) ^ 5 < |unboundedCuiArray i ω|} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        rw [abs_of_nonneg (unboundedCuiArray_nonneg i ω), unboundedCuiArray_def]
        dsimp only
        split_ifs
        · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr him) 5
        · positivity
        · positivity
      rw [hempty, setLIntegral_empty]
    have hzero : cesaroTailAvg unboundedCuiArray unboundedCuiMeasure ((K : ℝ) ^ 5) n = 0 := by
      rw [cesaroTailAvg_def]
      simp [Finset.sum_eq_zero htail_zero]
    rw [hzero]
    exact hε
  · have hM1 : 1 ≤ M := (lt_of_le_of_lt hK1 hKM).le
    let f : Lattice 1 → ℕ := fun i ↦ Nat.sqrt (Nat.sqrt (i 0 : ℕ))
    let S : Finset (Lattice 1) := (latticeIic n).filter fun i ↦ (f i) ^ 4 = (i 0 : ℕ)
    have hsum_le :
        ∑ i ∈ latticeIic n,
          ∫⁻ ω in {ω | (K : ℝ) ^ 5 < |unboundedCuiArray i ω|},
            ‖unboundedCuiArray i ω‖ₑ ∂unboundedCuiMeasure ≤
          ((M ^ 2 : ℕ) : ℝ≥0∞) := by
      calc
        ∑ i ∈ latticeIic n,
            ∫⁻ ω in {ω | (K : ℝ) ^ 5 < |unboundedCuiArray i ω|},
              ‖unboundedCuiArray i ω‖ₑ ∂unboundedCuiMeasure
            ≤ ∑ i ∈ latticeIic n, ∫⁻ ω, ‖unboundedCuiArray i ω‖ₑ ∂unboundedCuiMeasure :=
          Finset.sum_le_sum fun i _ ↦ setLIntegral_le_lintegral _ _
        _ = ∑ i ∈ S, ∫⁻ ω, ‖unboundedCuiArray i ω‖ₑ ∂unboundedCuiMeasure := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hiS ↦ ?_
          have hne : (f i) ^ 4 ≠ (i 0 : ℕ) := by
            intro heq
            exact hiS (Finset.mem_filter.mpr ⟨hi, heq⟩)
          exact lintegral_enorm_unboundedCuiArray_of_not_fourthPower i hne
        _ = ∑ i ∈ S, (f i : ℝ≥0∞) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          exact lintegral_enorm_unboundedCuiArray_of_fourthPower i (Finset.mem_filter.mp hi).2
        _ = ∑ m ∈ S.image f, (m : ℝ≥0∞) := by
          symm
          refine Finset.sum_image fun i₁ hi₁ i₂ hi₂ heq ↦ ?_
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          refine lattice_ext fun r ↦ ?_
          have hr0 : r = 0 := Subsingleton.elim r 0
          subst hr0
          exact PNat.coe_injective (by rw [← h1, ← h2, heq])
        _ ≤ ∑ m ∈ Finset.Icc 1 M, (m : ℝ≥0∞) := by
          refine Finset.sum_le_sum_of_subset fun m hm ↦ ?_
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
          have hi_mem := (Finset.mem_filter.mp hi).1
          have hi_eq := (Finset.mem_filter.mp hi).2
          have hiN : (i 0 : ℕ) ≤ N := (mem_latticeIic.mp hi_mem) 0
          exact Finset.mem_Icc.mpr ⟨one_le_sqrt_sqrt_of_fourthPower i hi_eq,
            Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt hiN)⟩
        _ ≤ ∑ _m ∈ Finset.Icc 1 M, (M : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          exact Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2
        _ = ((M ^ 2 : ℕ) : ℝ≥0∞) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
            ← Nat.cast_mul, sq]
    have hnorm_n : latticeNorm n = N := by
      rw [latticeNorm_def, Fin.prod_univ_one]
    have hM4_le : ((M ^ 4 : ℕ) : ℝ≥0∞) ≤ (latticeNorm n : ℝ≥0∞) := by
      rw [hnorm_n]
      exact Nat.cast_le.mpr (sqrt_sqrt_fourthPower_le N)
    let x : ℝ≥0∞ := ((M ^ 2 : ℕ) : ℝ≥0∞)
    have hx0 : x ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero 2 (by omega))
    have hxt : x ≠ ⊤ := ENNReal.natCast_ne_top (M ^ 2)
    have hM4_eq : ((M ^ 4 : ℕ) : ℝ≥0∞) = x * x := by
      have hnat : M ^ 4 = M ^ 2 * M ^ 2 := by ring
      rw [hnat, Nat.cast_mul]
    have hratio_eq : ((M ^ 4 : ℕ) : ℝ≥0∞)⁻¹ * x = x⁻¹ := by
      rw [hM4_eq, ENNReal.mul_inv (Or.inl hx0) (Or.inl hxt), mul_assoc,
        ENNReal.inv_mul_cancel hx0 hxt, mul_one]
    have hMK_inv : x⁻¹ ≤ ((K ^ 2 : ℕ) : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_le_inv' (Nat.cast_le.mpr (Nat.pow_le_pow_left hKM.le 2))
    calc
      cesaroTailAvg unboundedCuiArray unboundedCuiMeasure ((K : ℝ) ^ 5) n
          = (latticeNorm n : ℝ≥0∞)⁻¹ *
              ∑ i ∈ latticeIic n,
                ∫⁻ ω in {ω | (K : ℝ) ^ 5 < |unboundedCuiArray i ω|},
                  ‖unboundedCuiArray i ω‖ₑ ∂unboundedCuiMeasure :=
        cesaroTailAvg_def _ _ _ _
      _ ≤ ((M ^ 4 : ℕ) : ℝ≥0∞)⁻¹ * x :=
        mul_le_mul' (ENNReal.inv_le_inv' hM4_le) hsum_le
      _ = x⁻¹ := hratio_eq
      _ ≤ ((K ^ 2 : ℕ) : ℝ≥0∞)⁻¹ := hMK_inv
      _ < ε := hKε

/-- The individual $L^1$ norms $\mathbb{E}|Y_n|$ of `unboundedCuiArray` are unbounded above. -/
theorem unbounded_integral_abs_unboundedCuiArray :
    ∀ B : ℝ, ∃ n : Lattice 1, B < ∫ ω, |unboundedCuiArray n ω| ∂unboundedCuiMeasure := by
  intro B
  obtain ⟨K, hK⟩ := exists_nat_gt B
  let m : ℕ := max K 1
  have hm1 : 1 ≤ m := le_max_right K 1
  let n : Lattice 1 := fun _ ↦ ⟨m ^ 4, pow_pos hm1 4⟩
  have hm_eq : (Nat.sqrt (Nat.sqrt (n 0 : ℕ))) ^ 4 = (n 0 : ℕ) := by
    change (Nat.sqrt (Nat.sqrt (m ^ 4))) ^ 4 = m ^ 4
    rw [fourthPower_sqrt_sqrt m]
  refine ⟨n, ?_⟩
  rw [integral_abs_unboundedCuiArray_of_fourthPower n hm_eq]
  have hsqrt_m : Nat.sqrt (Nat.sqrt (n 0 : ℕ)) = m := by
    change Nat.sqrt (Nat.sqrt (m ^ 4)) = m
    exact fourthPower_sqrt_sqrt m
  rw [hsqrt_m]
  exact lt_of_lt_of_le hK (Nat.cast_le.mpr (le_max_left K 1))

/-- Non-degenerate witness of an array that is Cesàro uniformly integrable on `([0, 1], volume)`
(so `theorem31`, `theorem31_real`, and `theorem32_ii` apply) while having unbounded individual
$L^1$ norms $\mathbb{E}|Y_n|$, separating Cesàro uniform integrability from uniform
integrability. -/
theorem exists_unbounded_cesaroUniformIntegrable_witness :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Y : Lattice 1 → Ω → ℝ),
      (∀ n, Measurable (Y n)) ∧
      CesaroUniformIntegrable Y μ ∧
      (∀ B : ℝ, ∃ n : Lattice 1, B < ∫ ω, |Y n ω| ∂μ) ∧
      (((∀ n, Integrable (Y n) μ) ∧
          BddAbove (Set.range fun n : Lattice 1 ↦
            (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, |Y i ω| ∂μ)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ A : Lattice 1 → Set Ω, (∀ n, MeasurableSet (A n)) →
            (∃ M < δ, ∀ n,
              (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, μ.real (A i) ≤ M) →
            (∃ L < ε, ∀ n,
              (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω in A i, |Y i ω| ∂μ ≤ L)) ∧
      (∃ φ : ℝ → ℝ,
        Measurable φ ∧
        φ 0 = 0 ∧
        (∀ t ≥ 0, 0 ≤ φ t) ∧
        MonotoneOn (fun t ↦ φ t / t) (Set.Ioi 0) ∧
        Tendsto (fun t ↦ φ t / t) atTop atTop ∧
        (∀ n, Integrable (fun ω ↦ φ |Y n ω|) μ) ∧
        BddAbove (Set.range fun n : Lattice 1 ↦
          (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, φ |Y i ω| ∂μ) ∧
        (∀ n : Lattice 1,
          (latticeNorm n : ℝ)⁻¹ * ∑ i ∈ latticeIic n, ∫ ω, φ |Y i ω| ∂μ ≤ 1)) := by
  have hmeas := measurable_unboundedCuiArray
  have hCUI := cesaroUniformIntegrable_unboundedCuiArray
  have : IsProbabilityMeasure unboundedCuiMeasure := isProbabilityMeasure_unboundedCuiMeasure
  refine ⟨ℝ, inferInstance, unboundedCuiMeasure, this,
    unboundedCuiArray, hmeas, hCUI, unbounded_integral_abs_unboundedCuiArray,
    (theorem31_real hmeas).mp hCUI, theorem32_ii hmeas hCUI⟩

end Papers.arxiv_2207_11487
