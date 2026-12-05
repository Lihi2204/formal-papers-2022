module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Othmane El Moize, Zouhaïr Mouayn, Khalid
   Ahbli, "$q$-deformed coherent states associated with the sequence $x_n^{q,\alpha }=(1+\alpha
   q^{n-1})[n]_q$", arXiv:2212.13601 (v1), https://arxiv.org/abs/2212.13601. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13601.OrthogonalBasis
public import TauCeti.Analysis.InnerProductSpace.WeightedOrthogonalBasis

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Completeness of the Al--Salam--Chihara Polynomial Basis in $L^2(\mathcal{I}_q, \omega_{q,\alpha})$

Establishes the Hilbert basis property of the normalized Al--Salam--Chihara polynomials
$\{\varphi_n^{(q)}\}_{n \ge 0}$ in the weighted Hilbert space
$L^2(\mathcal{I}_q, \omega_{q,\alpha}(x)\,dx)$ (`orthogMeasure q α`) used in Section 3 and
Theorem 1 (Eq. (366)) of El Moize, Mouayn, and Ahbli (`arXiv:2212.13601v1`):

* Every monomial $x^n$ is a finite $\mathbb{R}$-linear combination of
  $\varphi_0^{(q)}(x), \dots, \varphi_n^{(q)}(x)$ via the three-term recurrence
  (`polyBasis_three_term_recurrence`).
* By the Stone--Weierstrass theorem on the compact closure
  $\overline{\mathcal{I}_q} = [-2/\sqrt{1-q}, 2/\sqrt{1-q}]$
  (`continuousMap_mem_polynomialFunctions_closure`) and density of bounded continuous functions in
  $L^2$ of a finite Borel measure (`BoundedContinuousFunction.toLp_denseRange`), the orthogonal
  complement of $\mathrm{span}_{\mathbb{C}}\{\varphi_n^{(q)} : n \in \mathbb{N}\}$ is
  trivial (`⊥`).
* `TauCeti.hilbertBasisOfWeightedMeasure` constructs the resulting orthonormal Hilbert basis
  `polyOrthogBasis : HilbertBasis ℕ ℂ (Lp ℂ 2 (orthogMeasure q α))`.

## Main declarations

* `Papers.arxiv_2212_13601.polyOrthogBasis`: the Hilbert basis of
  $L^2(\mathcal{I}_q, \omega_{q,\alpha}(x)\,dx)$ formed by $\{\varphi_n^{(q)}\}_{n \ge 0}$.
* `Papers.arxiv_2212_13601.coeFn_polyOrthogBasis`: almost-everywhere identification
  `(polyOrthogBasis h n : ℝ → ℂ) x = (polyBasis q α n x : ℂ)`.
-/

public section

namespace Papers.arxiv_2212_13601

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped BigOperators ENNReal InnerProductSpace

section Completeness

private lemma orthogMeasure_ae_mem_Ioo (q α : ℝ) :
    ∀ᵐ x ∂(orthogMeasure q α), x ∈ orthogInterval q := by
  have hcompl : {a : ℝ | a ∉ orthogInterval q} = (orthogInterval q)ᶜ := rfl
  rw [ae_iff, hcompl, orthogMeasure_def, orthogInterval_def,
    withDensity_apply _ measurableSet_Ioo.compl]
  refine setLIntegral_measure_zero _ _ ?_
  rw [Measure.restrict_apply measurableSet_Ioo.compl]
  simp

private lemma memLp_polyBasis_orthogMeasure {q α : ℝ} (h : IsValidParam q α) (n : ℕ) :
    MemLp (fun x ↦ (algebraMap ℝ ℂ) (polyBasis q α n x / Real.sqrt 1)) 2
      (orthogMeasure q α) := by
  have : IsFiniteMeasure (orthogMeasure q α) := isFiniteMeasure_orthogMeasure h
  set a : ℝ := -2 / Real.sqrt (1 - q)
  set b : ℝ := 2 / Real.sqrt (1 - q)
  have hcont : Continuous fun x : ℝ ↦
      (algebraMap ℝ ℂ) (polyBasis q α n x / Real.sqrt 1) := by
    have hp := continuous_polyBasis (q := q) (α := α) n
    fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn (s := Set.Icc a b)
  refine MemLp.of_bound hcont.aestronglyMeasurable M ?_
  filter_upwards [orthogMeasure_ae_mem_Ioo q α] with x hx
  rw [orthogInterval_def] at hx
  exact hM x (Set.Ioo_subset_Icc_self hx)

private lemma pow_mem_span_polyBasis {q α : ℝ} (h : IsValidParam q α) (n : ℕ) :
    ∃ c : Fin (n + 1) → ℝ, ∀ x : ℝ,
      x ^ n = ∑ k : Fin (n + 1), c k * polyBasis q α k x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · refine ⟨fun _ ↦ 1, fun x ↦ ?_⟩
      simp [polyBasis_def, monicPolyRealization_zero, qAlphaFactorial_zero]
    · refine ⟨![0, Real.sqrt (qAlphaSeq q α 1)], fun x ↦ ?_⟩
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, pow_one,
        Fin.val_one]
      rw [polyBasis_def, monicPolyRealization_one, qAlphaFactorial_succ, qAlphaFactorial_zero,
        one_mul]
      have hpos : 0 < Real.sqrt (qAlphaSeq q α 1) :=
        Real.sqrt_pos.mpr (qAlphaSeq_pos h 1)
      rw [mul_inv_cancel_left₀ hpos.ne']
    · obtain ⟨c1, hc1⟩ := ih (n + 1) (by omega)
      have hrec_expand : ∀ k : Fin (n + 2), ∃ d : Fin (n + 3) → ℝ, ∀ x : ℝ,
          x * polyBasis q α k x = ∑ j : Fin (n + 3), d j * polyBasis q α j x := by
        intro k
        rcases k with ⟨k, hk⟩
        cases k with
        | zero =>
          refine ⟨fun j ↦ if j.1 = 1 then Real.sqrt (qAlphaSeq q α 1) else 0, fun x ↦ ?_⟩
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, zero_ne_one, ↓reduceIte, zero_mul, zero_add]
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_succ, Fin.val_zero, ↓reduceIte, Nat.add_eq_right,
            Nat.succ_ne_zero, zero_mul, Finset.sum_const_zero, add_zero]
          rw [polyBasis_def, monicPolyRealization_zero, qAlphaFactorial_zero,
            polyBasis_def, monicPolyRealization_one, qAlphaFactorial_succ, qAlphaFactorial_zero,
            one_mul]
          have hpos : 0 < Real.sqrt (qAlphaSeq q α 1) := Real.sqrt_pos.mpr (qAlphaSeq_pos h 1)
          simp only [Real.sqrt_one, inv_one, mul_one]
          rw [mul_inv_cancel_left₀ hpos.ne']
        | succ m =>
          refine ⟨fun j ↦
            if j.1 = m then Real.sqrt (qAlphaSeq q α (m + 1))
            else if j.1 = m + 2 then Real.sqrt (qAlphaSeq q α (m + 2))
            else 0, fun x ↦ ?_⟩
          rw [polyBasis_three_term_recurrence h m x]
          have hsum_single : ∀ (idx : ℕ) (hidx : idx < n + 3) (v : ℝ),
              (∑ j : Fin (n + 3), (if j.1 = idx then v else 0) * polyBasis q α j x) =
                v * polyBasis q α idx x := by
            intro idx hidx v
            simp_rw [ite_mul, zero_mul]
            rw [← Finset.sum_filter]
            have hfilt : (Finset.univ.filter fun j : Fin (n + 3) ↦ j.1 = idx) =
                {⟨idx, hidx⟩} := by
              ext j
              simp [Fin.ext_iff]
            rw [hfilt, Finset.sum_singleton]
          have hsplit_if :
              (∑ j : Fin (n + 3),
                (if j.1 = m then Real.sqrt (qAlphaSeq q α (m + 1))
                 else if j.1 = m + 2 then Real.sqrt (qAlphaSeq q α (m + 2))
                 else 0) * polyBasis q α j x) =
              (∑ j : Fin (n + 3),
                (if j.1 = m then Real.sqrt (qAlphaSeq q α (m + 1)) else 0) *
                  polyBasis q α j x) +
              (∑ j : Fin (n + 3),
                (if j.1 = m + 2 then Real.sqrt (qAlphaSeq q α (m + 2)) else 0) *
                  polyBasis q α j x) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hjm : j.1 = m
            · simp [hjm]
            · simp [hjm]
          rw [hsplit_if, hsum_single m (by omega), hsum_single (m + 2) (by omega)]
      choose d hd using hrec_expand
      refine ⟨fun j ↦ ∑ k : Fin (n + 2), c1 k * d k j, fun x ↦ ?_⟩
      calc x ^ (n + 2) = x * x ^ (n + 1) := by ring
        _ = x * ∑ k : Fin (n + 2), c1 k * polyBasis q α k x := by rw [hc1 x]
        _ = ∑ k : Fin (n + 2), c1 k * (x * polyBasis q α k x) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k : Fin (n + 2), c1 k * ∑ j : Fin (n + 3), d k j * polyBasis q α j x := by
              refine Finset.sum_congr rfl fun k _ ↦ by rw [hd k x]
        _ = ∑ j : Fin (n + 3), (∑ k : Fin (n + 2), c1 k * d k j) * polyBasis q α j x := by
              simp_rw [Finset.mul_sum, ← mul_assoc]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul]

private lemma integral_finset_sum_complex {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Type*} (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have hboth : ∀ (t : Finset ι), (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun x ↦ ∑ i ∈ t, f i x) μ ∧
        (∫ x, ∑ i ∈ t, f i x ∂μ) = ∑ i ∈ t, ∫ x, f i x ∂μ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert a t ha ih =>
      intro ht
      have ha_int := ht a (Finset.mem_insert_self a t)
      obtain ⟨ht_int, ht_eq⟩ := ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
      refine ⟨?_, ?_⟩
      · simp_rw [Finset.sum_insert ha]
        exact ha_int.add ht_int
      · simp only [Finset.sum_insert ha]
        rw [integral_add ha_int ht_int, ht_eq]
  exact (hboth s hf).2

private lemma polyBasis_complete_aux {q α : ℝ} (h : IsValidParam q α)
    (g : Lp ℂ 2 (orthogMeasure q α))
    (hg : ∀ n : ℕ, inner ℂ (orthogMeasure_def q α ▸
      TauCeti.bareNormalizedLp (𝕜 := ℂ) (polyBasis q α) (orthogWeight q α)
        (fun _ ↦ (1 : ℝ)) (orthogMeasure_def q α ▸ memLp_polyBasis_orthogMeasure h) n) g = 0) :
    g = 0 := by
  have : IsFiniteMeasure (orthogMeasure q α) := isFiniteMeasure_orthogMeasure h
  have hmem_basis : ∀ n : ℕ, MemLp (fun x : ℝ ↦ (polyBasis q α n x : ℂ)) 2 (orthogMeasure q α) := by
    intro n
    simpa [Real.sqrt_one] using memLp_polyBasis_orthogMeasure h n
  have horth_n : ∀ n : ℕ, ∫ x : ℝ, (polyBasis q α n x : ℂ) * g x ∂(orthogMeasure q α) = 0 := by
    intro n
    have h0 := hg n
    have hcoe := TauCeti.coeFn_bareNormalizedLp (𝕜 := ℂ) (polyBasis q α) (orthogWeight q α)
      (fun _ ↦ (1 : ℝ)) (orthogMeasure_def q α ▸ memLp_polyBasis_orthogMeasure h) n
    have h0' : ⟪(hmem_basis n).toLp (fun x : ℝ ↦ (polyBasis q α n x : ℂ)), g⟫_ℂ = 0 := by
      have heq_lp : (orthogMeasure_def q α ▸
          TauCeti.bareNormalizedLp (𝕜 := ℂ) (polyBasis q α) (orthogWeight q α)
            (fun _ ↦ (1 : ℝ)) (orthogMeasure_def q α ▸ memLp_polyBasis_orthogMeasure h) n :
            Lp ℂ 2 (orthogMeasure q α)) =
          (hmem_basis n).toLp (fun x : ℝ ↦ (polyBasis q α n x : ℂ)) := by
        ext1
        have hcoe1 : ((orthogMeasure_def q α ▸
            TauCeti.bareNormalizedLp (𝕜 := ℂ) (polyBasis q α) (orthogWeight q α)
              (fun _ ↦ (1 : ℝ)) (orthogMeasure_def q α ▸ memLp_polyBasis_orthogMeasure h) n :
              Lp ℂ 2 (orthogMeasure q α)) : ℝ → ℂ) =ᵐ[orthogMeasure q α]
            fun x ↦ (algebraMap ℝ ℂ) (polyBasis q α n x / Real.sqrt 1) := by
          have htr : ∀ (μ₁ μ₂ : Measure ℝ) (hμ : μ₁ = μ₂) (u : Lp ℂ 2 μ₁) (f : ℝ → ℂ),
              ((u : ℝ → ℂ) =ᵐ[μ₁] f) → ((hμ ▸ u : Lp ℂ 2 μ₂) : ℝ → ℂ) =ᵐ[μ₂] f := by
            intro μ₁ μ₂ hμ; subst hμ; intro u f hu; exact hu
          exact htr _ _ (orthogMeasure_def q α) _ _ hcoe
        filter_upwards [hcoe1, (hmem_basis n).coeFn_toLp] with x hx1 hx2
        simpa [Real.sqrt_one, hx2] using hx1
      rwa [heq_lp] at h0
    rw [L2.inner_def] at h0'
    have hcongr : (∫ x : ℝ,
        inner ℂ (((hmem_basis n).toLp (fun y ↦ (polyBasis q α n y : ℂ))) x) (g x)
        ∂(orthogMeasure q α)) =
        ∫ x : ℝ, (polyBasis q α n x : ℂ) * g x ∂(orthogMeasure q α) := by
      refine integral_congr_ae ?_
      filter_upwards [(hmem_basis n).coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply', Complex.conj_ofReal]
    rwa [hcongr] at h0'
  have hint_g : Integrable (fun x : ℝ ↦ g x) (orthogMeasure q α) :=
    (Lp.memLp g).integrable one_le_two
  have horth_pow : ∀ n : ℕ, ∫ x : ℝ, ((x ^ n : ℝ) : ℂ) * g x ∂(orthogMeasure q α) = 0 := by
    intro n
    obtain ⟨c, hc⟩ := pow_mem_span_polyBasis h n
    have hcongr : (fun x : ℝ ↦ ((x ^ n : ℝ) : ℂ) * g x) =
        fun x : ℝ ↦ ∑ k : Fin (n + 1), (c k : ℂ) * ((polyBasis q α k x : ℂ) * g x) := by
      ext x
      rw [hc x, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast; ring
    rw [hcongr, integral_finset_sum_complex]
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [integral_const_mul, horth_n k, mul_zero]
    · intro k _
      have hb_int : Integrable (fun x : ℝ ↦ (polyBasis q α k x : ℂ) * g x) (orthogMeasure q α) :=
        (hmem_basis k).integrable_mul (Lp.memLp g)
      exact hb_int.const_mul _
  set a : ℝ := -2 / Real.sqrt (1 - q)
  set b : ℝ := 2 / Real.sqrt (1 - q)
  have hmem_poly : ∀ p : Polynomial ℝ,
      MemLp (fun x : ℝ ↦ ((Polynomial.eval x p : ℝ) : ℂ)) 2 (orthogMeasure q α) := by
    intro p
    have hcont : Continuous fun x : ℝ ↦ ((Polynomial.eval x p : ℝ) : ℂ) := by
      have hp : Continuous fun x : ℝ ↦ Polynomial.eval x p := p.continuous
      fun_prop
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
      (s := Set.Icc a b)
    refine MemLp.of_bound hcont.aestronglyMeasurable M ?_
    filter_upwards [orthogMeasure_ae_mem_Ioo q α] with x hx
    rw [orthogInterval_def] at hx
    exact hM x (Set.Ioo_subset_Icc_self hx)
  have horth_poly : ∀ p : Polynomial ℝ,
      ∫ x : ℝ, ((Polynomial.eval x p : ℝ) : ℂ) * g x ∂(orthogMeasure q α) = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      have h1 : Integrable (fun x : ℝ ↦ ((Polynomial.eval x p₁ : ℝ) : ℂ) * g x)
          (orthogMeasure q α) :=
        (hmem_poly p₁).integrable_mul (Lp.memLp g)
      have h2 : Integrable (fun x : ℝ ↦ ((Polynomial.eval x p₂ : ℝ) : ℂ) * g x)
          (orthogMeasure q α) :=
        (hmem_poly p₂).integrable_mul (Lp.memLp g)
      have hsum : (fun x : ℝ ↦ ((Polynomial.eval x (p₁ + p₂) : ℝ) : ℂ) * g x) =
          fun x : ℝ ↦ ((Polynomial.eval x p₁ : ℝ) : ℂ) * g x +
            ((Polynomial.eval x p₂ : ℝ) : ℂ) * g x := by
        ext x; simp [Polynomial.eval_add, add_mul]
      rw [hsum, integral_add h1 h2, ih₁, ih₂, add_zero]
    | monomial n r =>
      have hm : (fun x : ℝ ↦ ((Polynomial.eval x (Polynomial.monomial n r) : ℝ) : ℂ) * g x) =
          fun x : ℝ ↦ (r : ℂ) * (((x ^ n : ℝ) : ℂ) * g x) := by
        ext x
        simp only [Polynomial.eval_monomial, Complex.ofReal_mul]
        ring
      rw [hm, integral_const_mul, horth_pow n, mul_zero]
  have hmem_bcf_real : ∀ f : ℝ →ᵇ ℝ,
      MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 (orthogMeasure q α) := by
    intro f
    have hcont : Continuous fun x : ℝ ↦ (f x : ℂ) := Complex.continuous_ofReal.comp f.continuous
    refine MemLp.of_bound hcont.aestronglyMeasurable ‖f‖ (Filter.Eventually.of_forall fun x ↦ ?_)
    simpa [Complex.norm_real] using f.norm_coe_le_norm x
  have horth_bcf_real : ∀ f : ℝ →ᵇ ℝ,
      ∫ x : ℝ, (f x : ℂ) * g x ∂(orthogMeasure q α) = 0 := by
    intro f
    let fIcc : C(Set.Icc a b, ℝ) :=
      ⟨fun x ↦ f x.1, f.continuous.comp continuous_subtype_val⟩
    have hmem_clos := continuousMap_mem_polynomialFunctions_closure a b fIcc
    change fIcc ∈ closure (polynomialFunctions (Set.Icc a b) : Set C(Set.Icc a b, ℝ)) at hmem_clos
    rw [Metric.mem_closure_iff] at hmem_clos
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    have hg_norm_pos : 0 < ∫ x : ℝ, ‖g x‖ ∂(orthogMeasure q α) + 1 :=
      add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) zero_lt_one
    obtain ⟨qMap, hqMap_mem, hdist⟩ := hmem_clos
      (ε / (∫ x : ℝ, ‖g x‖ ∂(orthogMeasure q α) + 1)) (div_pos hε hg_norm_pos)
    rw [polynomialFunctions_coe] at hqMap_mem
    obtain ⟨p, hp⟩ := hqMap_mem
    have hp_val : ∀ x ∈ Set.Icc a b, |f x - Polynomial.eval x p| ≤
        ε / (∫ x : ℝ, ‖g x‖ ∂(orthogMeasure q α) + 1) := by
      intro x hx
      have h1 := ContinuousMap.norm_coe_le_norm (fIcc - qMap) ⟨x, hx⟩
      have hq_eval : qMap ⟨x, hx⟩ = Polynomial.eval x p := by
        rw [← hp]
        simp [Polynomial.toContinuousMapOnAlgHom]
      rw [ContinuousMap.sub_apply, hq_eval, Real.norm_eq_abs] at h1
      have h2 : ‖fIcc - qMap‖ < ε / (∫ x : ℝ, ‖g x‖ ∂(orthogMeasure q α) + 1) := by
        rwa [dist_eq_norm] at hdist
      exact h1.trans h2.le
    have hdiff_eq : (∫ x : ℝ, (f x : ℂ) * g x ∂(orthogMeasure q α)) =
        ∫ x : ℝ, ((f x - Polynomial.eval x p : ℝ) : ℂ) * g x ∂(orthogMeasure q α) := by
      have hf_int : Integrable (fun x : ℝ ↦ (f x : ℂ) * g x) (orthogMeasure q α) :=
        (hmem_bcf_real f).integrable_mul (Lp.memLp g)
      have hp_int : Integrable (fun x : ℝ ↦ ((Polynomial.eval x p : ℝ) : ℂ) * g x)
          (orthogMeasure q α) :=
        (hmem_poly p).integrable_mul (Lp.memLp g)
      calc (∫ x : ℝ, (f x : ℂ) * g x ∂(orthogMeasure q α))
          = (∫ x : ℝ, (f x : ℂ) * g x ∂(orthogMeasure q α)) -
              ∫ x : ℝ, ((Polynomial.eval x p : ℝ) : ℂ) * g x ∂(orthogMeasure q α) := by
            rw [horth_poly p, sub_zero]
        _ = ∫ x : ℝ, ((f x : ℂ) * g x - ((Polynomial.eval x p : ℝ) : ℂ) * g x)
              ∂(orthogMeasure q α) :=
            (integral_sub hf_int hp_int).symm
        _ = _ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
            push_cast; ring
    rw [hdiff_eq, zero_add]
    calc ‖∫ x : ℝ, ((f x - Polynomial.eval x p : ℝ) : ℂ) * g x ∂(orthogMeasure q α)‖
        ≤ ∫ x : ℝ, ‖((f x - Polynomial.eval x p : ℝ) : ℂ) * g x‖ ∂(orthogMeasure q α) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, (ε / (∫ y : ℝ, ‖g y‖ ∂(orthogMeasure q α) + 1)) * ‖g x‖
            ∂(orthogMeasure q α) := by
          refine integral_mono_ae ?_ (hint_g.norm.const_mul _) ?_
          · have hsub_int : Integrable (fun x : ℝ ↦ ((f x - Polynomial.eval x p : ℝ) : ℂ) * g x)
                (orthogMeasure q α) := by
              have hcongr : (fun x : ℝ ↦ ((f x - Polynomial.eval x p : ℝ) : ℂ) * g x) =
                  fun x : ℝ ↦ (f x : ℂ) * g x - ((Polynomial.eval x p : ℝ) : ℂ) * g x := by
                ext x; push_cast; ring
              rw [hcongr]
              exact ((hmem_bcf_real f).integrable_mul (Lp.memLp g)).sub
                ((hmem_poly p).integrable_mul (Lp.memLp g))
            exact hsub_int.norm
          · filter_upwards [orthogMeasure_ae_mem_Ioo q α] with x hx
            rw [orthogInterval_def] at hx
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hp_val x (Set.Ioo_subset_Icc_self hx)) (norm_nonneg _)
      _ = (ε / (∫ y : ℝ, ‖g y‖ ∂(orthogMeasure q α) + 1)) *
            ∫ x : ℝ, ‖g x‖ ∂(orthogMeasure q α) := integral_const_mul _ _
      _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hg_norm_pos]
          have hnn : 0 ≤ ∫ x : ℝ, ‖g x‖ ∂(orthogMeasure q α) :=
            integral_nonneg fun x ↦ norm_nonneg (g x)
          nlinarith
  have horth_bcf : ∀ F : ℝ →ᵇ ℂ,
      ⟪BoundedContinuousFunction.toLp 2 (orthogMeasure q α) ℂ F, g⟫_ℂ = 0 := by
    intro F
    let Fre : ℝ →ᵇ ℝ := ⟨⟨fun x ↦ (F x).re, Complex.continuous_re.comp F.continuous⟩,
      ⟨‖F‖ + ‖F‖, fun x y ↦ by
        rw [Real.dist_eq, ← Complex.sub_re]
        calc |(F x - F y).re| ≤ ‖F x - F y‖ := Complex.abs_re_le_norm _
          _ ≤ ‖F x‖ + ‖F y‖ := norm_sub_le _ _
          _ ≤ ‖F‖ + ‖F‖ := add_le_add (F.norm_coe_le_norm x) (F.norm_coe_le_norm y)⟩⟩
    let Fim : ℝ →ᵇ ℝ := ⟨⟨fun x ↦ (F x).im, Complex.continuous_im.comp F.continuous⟩,
      ⟨‖F‖ + ‖F‖, fun x y ↦ by
        rw [Real.dist_eq, ← Complex.sub_im]
        calc |(F x - F y).im| ≤ ‖F x - F y‖ := Complex.abs_im_le_norm _
          _ ≤ ‖F x‖ + ‖F y‖ := norm_sub_le _ _
          _ ≤ ‖F‖ + ‖F‖ := add_le_add (F.norm_coe_le_norm x) (F.norm_coe_le_norm y)⟩⟩
    rw [L2.inner_def]
    have hcongr : (fun x : ℝ ↦
        inner ℂ ((BoundedContinuousFunction.toLp 2 (orthogMeasure q α) ℂ F) x) (g x)) =ᵐ[
          orthogMeasure q α]
        fun x : ℝ ↦ (Fre x : ℂ) * g x - Complex.I * ((Fim x : ℂ) * g x) := by
      filter_upwards [BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := orthogMeasure q α)
        (𝕜 := ℂ) F] with x hx
      rw [hx, RCLike.inner_apply']
      have hF : (starRingEnd ℂ) (F x) = (Fre x : ℂ) - Complex.I * (Fim x : ℂ) := by
        apply Complex.ext
        · simp [Fre]
        · simp [Fim]
      rw [hF]
      ring
    have hint1 : Integrable (fun x : ℝ ↦ (Fre x : ℂ) * g x) (orthogMeasure q α) :=
      (hmem_bcf_real Fre).integrable_mul (Lp.memLp g)
    have hint2 : Integrable (fun x : ℝ ↦ Complex.I * ((Fim x : ℂ) * g x)) (orthogMeasure q α) :=
      ((hmem_bcf_real Fim).integrable_mul (Lp.memLp g)).const_mul Complex.I
    rw [integral_congr_ae hcongr, integral_sub hint1 hint2, integral_const_mul,
      horth_bcf_real Fre, horth_bcf_real Fim, mul_zero, sub_zero]
  have hdense : DenseRange
      (BoundedContinuousFunction.toLp 2 (orthogMeasure q α) ℂ :
        (ℝ →ᵇ ℂ) →L[ℂ] Lp ℂ 2 (orthogMeasure q α)) :=
    BoundedContinuousFunction.toLp_denseRange (E := ℂ) (μ := orthogMeasure q α) (p := 2) ℂ
      (by norm_num)
  have hall_zero : ∀ u : Lp ℂ 2 (orthogMeasure q α), ⟪u, g⟫_ℂ = 0 := by
    have heq : (fun u : Lp ℂ 2 (orthogMeasure q α) ↦ ⟪u, g⟫_ℂ) = fun _ ↦ (0 : ℂ) :=
      hdense.equalizer (continuous_id.inner continuous_const) continuous_const
        (funext fun F ↦ horth_bcf F)
    intro u
    exact congrFun heq u
  have hinner_self := hall_zero g
  rwa [inner_self_eq_zero] at hinner_self

private lemma transport_complete {μ₁ μ₂ : Measure ℝ} (hμ : μ₁ = μ₂)
    (f : ℕ → Lp ℂ 2 μ₁)
    (hf : ∀ g : Lp ℂ 2 μ₂, (∀ n, inner ℂ (hμ ▸ f n) g = 0) → g = 0) :
    (Submodule.span ℂ (Set.range f))ᗮ = ⊥ := by
  subst hμ
  rw [Submodule.eq_bot_iff]
  intro g hg
  rw [Submodule.mem_orthogonal] at hg
  exact hf g fun n ↦ hg _ (Submodule.subset_span ⟨n, rfl⟩)

private lemma polyBasis_complete {q α : ℝ} (h : IsValidParam q α) :
    (Submodule.span ℂ
      (Set.range (TauCeti.bareNormalizedLp (𝕜 := ℂ) (polyBasis q α) (orthogWeight q α)
        (fun _ ↦ (1 : ℝ)) (orthogMeasure_def q α ▸ memLp_polyBasis_orthogMeasure h))))ᗮ = ⊥ :=
  transport_complete (orthogMeasure_def q α).symm _ (polyBasis_complete_aux h)

private noncomputable def polyOrthogBasisWeighted {q α : ℝ} (h : IsValidParam q α) :
    HilbertBasis ℕ ℂ
      (Lp ℂ 2 ((volume.restrict (orthogInterval q)).withDensity
        fun x ↦ ENNReal.ofReal (orthogWeight q α x))) :=
  TauCeti.hilbertBasisOfWeightedMeasure (𝕜 := ℂ) (polyBasis q α) (orthogWeight q α)
    (fun _ ↦ (1 : ℝ))
    (by
      rw [orthogInterval_def, ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall fun x hx ↦ (orthogWeight_pos h hx).le)
    (integrableOn_orthogWeight h).aemeasurable
    (fun _ ↦ zero_lt_one)
    (integral_polyBasis_mul_orthogWeight h)
    (orthogMeasure_def q α ▸ memLp_polyBasis_orthogMeasure h)
    (polyBasis_complete h)

private lemma coeFn_polyOrthogBasisWeighted {q α : ℝ} (h : IsValidParam q α) (n : ℕ) :
    ∀ᵐ x ∂((volume.restrict (orthogInterval q)).withDensity
      fun y ↦ ENNReal.ofReal (orthogWeight q α y)),
      (polyOrthogBasisWeighted h n : ℝ → ℂ) x = (polyBasis q α n x : ℂ) := by
  have hcoe := TauCeti.coe_hilbertBasisOfWeightedMeasure (𝕜 := ℂ) (polyBasis q α)
    (orthogWeight q α) (fun _ ↦ (1 : ℝ))
    (by
      rw [orthogInterval_def, ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall fun x hx ↦ (orthogWeight_pos h hx).le)
    (integrableOn_orthogWeight h).aemeasurable
    (fun _ ↦ zero_lt_one)
    (integral_polyBasis_mul_orthogWeight h)
    (orthogMeasure_def q α ▸ memLp_polyBasis_orthogMeasure h)
    (polyBasis_complete h)
  have hfn := TauCeti.coeFn_bareNormalizedLp (𝕜 := ℂ) (polyBasis q α) (orthogWeight q α)
    (fun _ ↦ (1 : ℝ)) (orthogMeasure_def q α ▸ memLp_polyBasis_orthogMeasure h) n
  have hcoe_n := congrFun hcoe n
  change ∀ᵐ x ∂_,
    ((TauCeti.hilbertBasisOfWeightedMeasure (𝕜 := ℂ) (polyBasis q α) (orthogWeight q α)
      (fun _ ↦ (1 : ℝ)) _ _ _ _ _ _) n : ℝ → ℂ) x = _
  rw [hcoe_n]
  filter_upwards [hfn] with x hx
  simpa [Real.sqrt_one] using hx

private lemma transport_coeFn {μ₁ μ₂ : Measure ℝ} (hμ : μ₁ = μ₂)
    (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ₁)) (n : ℕ) (f : ℝ → ℂ)
    (hb : ∀ᵐ x ∂μ₁, (b n : ℝ → ℂ) x = f x) :
    ∀ᵐ x ∂μ₂, ((hμ ▸ b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ₂)) n : ℝ → ℂ) x = f x := by
  subst hμ; exact hb

/-- **Hilbert basis of $L^2(\mathcal{I}_q, \omega_{q,\alpha}(x)\,dx)$**: the normalized
Al--Salam--Chihara polynomials $\{\varphi_n^{(q)}\}_{n \ge 0}$ form an orthonormal Hilbert basis
of $L^2(\mathcal{I}_q, \omega_{q,\alpha}(x)\,dx)$. -/
noncomputable def polyOrthogBasis {q α : ℝ} (h : IsValidParam q α) :
    HilbertBasis ℕ ℂ (Lp ℂ 2 (orthogMeasure q α)) :=
  (orthogMeasure_def q α).symm ▸ polyOrthogBasisWeighted h

/-- Almost-everywhere evaluation of the `n`-th polynomial Hilbert basis element in
$L^2(\mathcal{I}_q, \omega_{q,\alpha}(x)\,dx)$. -/
theorem coeFn_polyOrthogBasis {q α : ℝ} (h : IsValidParam q α) (n : ℕ) :
    ∀ᵐ x ∂(orthogMeasure q α), (polyOrthogBasis h n : ℝ → ℂ) x = (polyBasis q α n x : ℂ) :=
  transport_coeFn (orthogMeasure_def q α).symm (polyOrthogBasisWeighted h) n _
    (coeFn_polyOrthogBasisWeighted h n)

end Completeness

end Papers.arxiv_2212_13601
