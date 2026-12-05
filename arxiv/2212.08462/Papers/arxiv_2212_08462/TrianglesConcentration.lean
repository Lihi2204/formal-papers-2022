module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Diego Garlaschelli, Rajat
   Subhra Hazra, Margherita Lalli, "Inhomogeneous random graphs with infinite-mean fitness
   variables", arXiv:2212.08462 (v3), https://arxiv.org/abs/2212.08462, DOI:
   https://doi.org/10.1017/jpr.2025.10037. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08462.TrianglesAsymptotics

import PaperLib.Analysis.Asymptotics.KaramataAbelian
import PaperLib.Probability.Distributions.ParetoProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance

/-!
# Total Triangles Concentration (Theorem 2(iv) Part 1)

This module formalizes Theorem 2(iv) Part 1 of Avena, Garlaschelli, Hazra, and Lalli
(`arXiv:2212.08462` v3) for $\mathbf{G}_n(\alpha, \varepsilon)$ (`0 < α < 1`):

- **`theorem2_iv_totalTriangles_div_expect`**: convergence in probability
  $\Delta_n / \mathbf{E}[\Delta_n] \to^{\mathbb{P}} 1$ at $\varepsilon_n = n^{-1 / \alpha}$ via
  Chebyshev's inequality and a disjoint / 1-overlap / $\ge 2$-overlap pair decomposition of
  ordered vertex triples (literal `v3` statement).
- **`theorem2_iv_totalTriangles`**: convergence in probability
  $12 \Delta_n / (\alpha^3 n^{3/2}) \to^{\mathbb{P}} -\Gamma(-\alpha / 2)^3$ at
  $\varepsilon_n = n^{-1 / \alpha}$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Theorem 2(iii) and Remark 3 are formalized in
`Papers.arxiv_2212_08462.TrianglesAsymptotics`, and the Case-2 disproof for single-vertex
triangles $\Delta_n(i)$ (Theorem 2(iv) Part 2) is formalized in
`Papers.arxiv_2212_08462.VertexTrianglesDisproof`.

## Source correspondence

- `RevisedversionOct2024.tex`: Theorem 2(iv) Part 1 (L391–393,
  L1099–1161).

## Formalization notes

None in Theorem 2(iv) Part 1 (total triangles concentration). For the Case-2 disproof of the
single-vertex claim $\Delta_n(i) / \mathbf{E}[\Delta_n(i)] \to^{\mathbb{P}} 1$, see
`Papers.arxiv_2212_08462.VertexTrianglesDisproof`.
-/

public section

namespace Papers.arxiv_2212_08462

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph Asymptotics Set
open scoped Topology Finset ENNReal NNReal Asymptotics

/-! ### 1. Expected Degree at Critical Scaling and Ordered Triple Decomposition -/

private lemma tendsto_vertexDegree_div_log {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ if hn : 0 < n then
        (∫ G, (vertexDegree G ⟨0, hn⟩ : ℝ)
          ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))) / Real.log n else 0)
      atTop (𝓝 (Real.Gamma (1 - α))) := by
  let μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  let ν : Measure (ℝ × ℝ) := μ.prod μ
  let X : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2
  have hX_meas : Measurable X := measurable_fst.mul measurable_snd
  have hX_nn : ∀ᵐ p ∂ν, 0 ≤ X p := by
    have h1 := TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α
    exact ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae h1 |>.and
      ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae h1)).mono fun _ ⟨hp1, hp2⟩ ↦
      mul_nonneg (zero_le_one.trans hp1) (zero_le_one.trans hp2)
  have hkar := Asymptotics.tendsto_one_sub_laplace_of_rpow_mul_log hX_meas hX_nn hα0 hα1 hα0
    (ProbabilityTheory.pareto_mul_tail_isEquivalent hα0)
  have heq_int : ∀ ε : ℝ, 0 ≤ ε →
      1 - ∫ p : ℝ × ℝ, Real.exp (-(ε * X p)) ∂ν =
        ∫ p : ℝ × ℝ, edgeConnProb ε p.1 p.2 ∂ν := fun ε hε ↦ by
    have hint : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-(ε * X p))) ν :=
      (integrable_const (1 : ℝ)).mono'
        ((Real.measurable_exp.comp (measurable_const.mul hX_meas).neg).aestronglyMeasurable)
        (hX_nn.mono fun p hp ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; nlinarith)
    have h1 : ∫ _p : ℝ × ℝ, (1 : ℝ) ∂ν = 1 := by simp
    rw [← h1, ← integral_sub (integrable_const (1 : ℝ)) hint]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by simp only [edgeConnProb_apply, X]; ring_nf)
  have hkar' : (fun ε : ℝ ↦ ∫ p : ℝ × ℝ, edgeConnProb ε p.1 p.2 ∂ν) ~[𝓝[>] 0]
      (fun ε : ℝ ↦ Real.Gamma (1 - α) * α * ε ^ α * Real.log ε⁻¹) :=
    hkar.congr_left (by filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
                        exact heq_int ε hε.le)
  have hG_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hrhs_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Real.Gamma (1 - α) * α * ε ^ α * Real.log ε⁻¹ ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hG_pos.ne' hα0.ne')
      (Real.rpow_pos_of_pos hε0 α).ne') (Real.log_pos ((one_lt_inv₀ hε0).mpr hε1)).ne'
  have hdiv_lim : Tendsto (fun ε : ℝ ↦ (∫ p : ℝ × ℝ, edgeConnProb ε p.1 p.2 ∂ν) /
      (α * ε ^ α * Real.log ε⁻¹)) (𝓝[>] 0) (𝓝 (Real.Gamma (1 - α))) := by
    have h1 := ((isEquivalent_iff_tendsto_one hrhs_ne).mp hkar').const_mul (Real.Gamma (1 - α))
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
    dsimp only [Pi.div_apply]
    field_simp [hG_pos.ne', hα0.ne', (Real.rpow_pos_of_pos hε0 α).ne',
      (Real.log_pos ((one_lt_inv₀ hε0).mpr hε1)).ne']
  have hcrit : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 / α)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (one_div_pos.mpr hα0)).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ by simp [neg_div]
  have hcomp := hdiv_lim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    (s := Ioi (0 : ℝ)) _ hcrit (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _))
  have hn1_lim : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hn, Nat.cast_one]; dsimp only [Function.comp_apply]; field_simp [hn0]
  have hcomb := hn1_lim.mul hcomp; rw [one_mul] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : 0 < n := by omega
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hlog_n : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  have hlog_inv : Real.log (((n : ℝ) ^ (-1 / α))⁻¹) = (1 / α) * Real.log n := by
    rw [Real.log_inv, Real.log_rpow hnr]; ring
  have hrpow_eq : ((n : ℝ) ^ (-1 / α)) ^ α = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_mul hnr.le, show (-1 / α) * α = -1 by field_simp [hα0.ne'],
      Real.rpow_neg_one]
  dsimp only [Function.comp_apply]
  rw [dite_eq_left hn_pos, integral_inhomogeneousGraphMeasure_vertexDegree hα0
      (Real.rpow_nonneg hnr.le _) ⟨0, hn_pos⟩, hrpow_eq, hlog_inv]
  change ((n - 1 : ℕ) : ℝ) / (n : ℝ) *
      ((∫ p : ℝ × ℝ, edgeConnProb ((n : ℝ) ^ (-1 / α)) p.1 p.2 ∂ν) /
        (α * (n : ℝ)⁻¹ * ((1 / α) * Real.log (n : ℝ)))) =
    ((n - 1 : ℕ) : ℝ) * (∫ p : ℝ × ℝ, edgeConnProb ((n : ℝ) ^ (-1 / α)) p.1 p.2 ∂ν) /
      Real.log (n : ℝ)
  field_simp [hnr.ne', hα0.ne', hlog_n]

private noncomputable def orderedTriples (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t : Fin n × Fin n × Fin n ↦
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

private noncomputable def triInd {n : ℕ} (G : SimpleGraph (Fin n))
    (t : Fin n × Fin n × Fin n) : ℝ :=
  edgeInd G t.1 t.2.1 * edgeInd G t.1 t.2.2 * edgeInd G t.2.1 t.2.2

private def triVerts {n : ℕ} (t : Fin n × Fin n × Fin n) : Finset (Fin n) := {t.1, t.2.1, t.2.2}

private noncomputable def triEdges {n : ℕ} (t : Fin n × Fin n × Fin n)
    (ht : t ∈ orderedTriples n) : Finset (NonDiagPair n) :=
  let h := (Finset.mem_filter.mp ht).2
  { ⟨s(t.1, t.2.1), Sym2.mk_isDiag_iff.not.mpr h.1⟩,
    ⟨s(t.1, t.2.2), Sym2.mk_isDiag_iff.not.mpr h.2.1⟩,
    ⟨s(t.2.1, t.2.2), Sym2.mk_isDiag_iff.not.mpr h.2.2⟩ }

private lemma triInd_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (t : Fin n × Fin n × Fin n) :
    0 ≤ triInd G t := by
  have hed : ∀ u v : Fin n, 0 ≤ edgeInd G u v := fun u v ↦ by
    classical rw [edgeInd_apply]; split_ifs <;> norm_num
  exact mul_nonneg (mul_nonneg (hed _ _) (hed _ _)) (hed _ _)

private lemma triInd_le_one {n : ℕ} (G : SimpleGraph (Fin n)) (t : Fin n × Fin n × Fin n) :
    triInd G t ≤ 1 := by
  have hed : ∀ u v : Fin n, 0 ≤ edgeInd G u v ∧ edgeInd G u v ≤ 1 := fun u v ↦ by
    classical rw [edgeInd_apply]; split_ifs <;> norm_num
  exact (mul_le_of_le_one_left (hed _ _).1
    ((mul_le_of_le_one_left (hed _ _).1 (hed _ _).2).trans (hed _ _).2)).trans (hed _ _).2

private lemma mem_triEdges_iff {n : ℕ} {t : Fin n × Fin n × Fin n} (ht : t ∈ orderedTriples n)
    {e : NonDiagPair n} :
    e ∈ triEdges t ht ↔ e.1 = s(t.1, t.2.1) ∨ e.1 = s(t.1, t.2.2) ∨ e.1 = s(t.2.1, t.2.2) := by
  dsimp only [triEdges]; simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]

private lemma mem_triVerts_of_mem_triEdges {n : ℕ} {t : Fin n × Fin n × Fin n}
    (ht : t ∈ orderedTriples n) {e : NonDiagPair n} (he : e ∈ triEdges t ht) {v : Fin n}
    (hv : v ∈ e.1) : v ∈ triVerts t := by
  rw [mem_triEdges_iff] at he; dsimp only [triVerts]
  rcases he with heq | heq | heq <;> rw [heq, Sym2.mem_iff] at hv <;> rcases hv with rfl | rfl <;>
    simp

private lemma triInd_eq_prod_triEdges {n : ℕ} (G : SimpleGraph (Fin n))
    {t : Fin n × Fin n × Fin n} (ht : t ∈ orderedTriples n) :
    triInd G t = ∏ e ∈ triEdges t ht, (if edgeSetBool G e then (1 : ℝ) else 0) := by
  have h := (Finset.mem_filter.mp ht).2
  let e₁ : NonDiagPair n := ⟨s(t.1, t.2.1), Sym2.mk_isDiag_iff.not.mpr h.1⟩
  let e₂ : NonDiagPair n := ⟨s(t.1, t.2.2), Sym2.mk_isDiag_iff.not.mpr h.2.1⟩
  let e₃ : NonDiagPair n := ⟨s(t.2.1, t.2.2), Sym2.mk_isDiag_iff.not.mpr h.2.2⟩
  have he12 : e₁ ≠ e₂ := fun h' ↦ by
    have := congrArg Subtype.val h'; rw [Sym2.eq_iff] at this; simp_all [e₁, e₂, h.2.1, h.2.2]
  have he13 : e₁ ≠ e₃ := fun h' ↦ by
    have := congrArg Subtype.val h'; rw [Sym2.eq_iff] at this; simp_all [e₁, e₃, h.1, h.2.1]
  have he23 : e₂ ≠ e₃ := fun h' ↦ by
    have := congrArg Subtype.val h'; rw [Sym2.eq_iff] at this
    simp_all [e₂, e₃, h.1, h.2.2, Ne.symm]
  dsimp only [triEdges, triInd]
  rw [Finset.prod_insert (by simp [e₁, e₂, e₃, he12, he13]), Finset.prod_pair he23,
    edgeInd_eq_of_ne G h.1, edgeInd_eq_of_ne G h.2.1, edgeInd_eq_of_ne G h.2.2, mul_assoc]

private lemma sum_orderedTriples {n : ℕ} (f : Fin n × Fin n × Fin n → ℝ) :
    ∑ t ∈ orderedTriples n, f t =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        ∑ k ∈ (Finset.univ.erase i).erase j, f (i, j, k) := by
  rw [orderedTriples, Finset.sum_filter]; simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ∀ j : Fin n,
      (∑ k : Fin n, if i ≠ j ∧ i ≠ k ∧ j ≠ k then f (i, j, k) else 0) =
      if j ≠ i then ∑ k ∈ (Finset.univ.erase i).erase j, f (i, j, k) else 0 := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp
    · rw [ite_eq_left hji,
        show (Finset.univ.erase i).erase j =
          Finset.univ.filter (fun k : Fin n ↦ i ≠ k ∧ j ≠ k) by ext k; simp [ne_comm, and_comm],
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ by
        by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hji, Ne.symm hji]
  simp_rw [h1, ← Finset.sum_filter]
  rw [show Finset.univ.filter (fun j : Fin n ↦ j ≠ i) = Finset.univ.erase i by ext j; simp]

private lemma totalTriangles_eq_sum_orderedTriples {n : ℕ} (G : SimpleGraph (Fin n)) :
    totalTriangles G = (1 / 6 : ℝ) * ∑ t ∈ orderedTriples n, triInd G t := by
  rw [totalTriangles_apply]; simp_rw [vertexTriangles_apply, ← Finset.mul_sum]
  rw [sum_orderedTriples (triInd G)]; rfl

private lemma orderedTriples_card {n : ℕ} :
    (orderedTriples n).card = n * (n - 1) * (n - 2) := by
  have h1 : ((orderedTriples n).card : ℝ) = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
    have hsum := sum_orderedTriples (n := n) (fun _ ↦ (1 : ℝ))
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum; rw [hsum]
    have hinner : ∀ i : Fin n,
        (∑ j ∈ Finset.univ.erase i, ∑ _k ∈ (Finset.univ.erase i).erase j, (1 : ℝ)) =
          (((n - 1) * (n - 2) : ℕ) : ℝ) := fun i ↦ by
      have hk : ∀ j ∈ Finset.univ.erase i,
          (∑ _k ∈ (Finset.univ.erase i).erase j, (1 : ℝ)) = ((n - 2 : ℕ) : ℝ) := fun j hj ↦ by
        rw [Finset.sum_const, Finset.card_erase_of_mem hj,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.sub_sub,
          nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl hk, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, nsmul_eq_mul, Nat.cast_mul]
    simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul]; ring
  exact_mod_cast h1

/-! ### 2. Disjoint / Overlap Moment Bounds and Chebyshev Concentration -/

private lemma integral_paretoWeightMeasure_mul_of_disjoint_support {n : ℕ} {α : ℝ}
    (hα : 0 < α) (p : Fin n → Prop) {f g : (Fin n → ℝ) → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bound : ∃ C : ℝ, ∀ w : Fin n → ℝ, ‖f w‖ ≤ C)
    (hg_bound : ∃ C : ℝ, ∀ w : Fin n → ℝ, ‖g w‖ ≤ C)
    (hf_dep : ∀ w₁ w₂ : Fin n → ℝ, (∀ i, p i → w₁ i = w₂ i) → f w₁ = f w₂)
    (hg_dep : ∀ w₁ w₂ : Fin n → ℝ, (∀ i, ¬p i → w₁ i = w₂ i) → g w₁ = g w₂) :
    ∫ w, f w * g w ∂(paretoWeightMeasure n α) =
      (∫ w, f w ∂(paretoWeightMeasure n α)) * (∫ w, g w ∂(paretoWeightMeasure n α)) := by
  classical
  let μ₀ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_paretoMeasure zero_lt_one hα
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) p
  have hmp : MeasurePreserving e (paretoWeightMeasure n α)
      ((Measure.pi fun _ : {i // p i} ↦ μ₀).prod (Measure.pi fun _ : {i // ¬p i} ↦ μ₀)) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ μ₀) p
  let ext₁ : ({i // p i} → ℝ) → (Fin n → ℝ) := fun u i ↦ if hi : p i then u ⟨i, hi⟩ else 0
  let ext₂ : ({i // ¬p i} → ℝ) → (Fin n → ℝ) := fun v i ↦ if hi : p i then 0 else v ⟨i, hi⟩
  have hext₁ : Measurable ext₁ := by
    rw [measurable_pi_iff]; intro i; by_cases hi : p i
    · simpa only [ext₁, hi, ↓reduceDIte] using measurable_pi_apply (⟨i, hi⟩ : {i // p i})
    · simpa only [ext₁, hi, ↓reduceDIte] using measurable_const
  have hext₂ : Measurable ext₂ := by
    rw [measurable_pi_iff]; intro i; by_cases hi : p i
    · simpa only [ext₂, hi, ↓reduceDIte] using measurable_const
    · simpa only [ext₂, hi, ↓reduceDIte] using measurable_pi_apply (⟨i, hi⟩ : {i // ¬p i})
  let f₁ : ({i // p i} → ℝ) → ℝ := f ∘ ext₁
  let g₂ : ({i // ¬p i} → ℝ) → ℝ := g ∘ ext₂
  have hf₁_eq : ∀ w : Fin n → ℝ, f₁ (e w).1 = f w := fun w ↦
    hf_dep (ext₁ (e w).1) w fun i hi ↦ by simp [ext₁, e, hi]
  have hg₂_eq : ∀ w : Fin n → ℝ, g₂ (e w).2 = g w := fun w ↦
    hg_dep (ext₂ (e w).2) w fun i hi ↦ by simp [ext₂, e, hi]
  rcases hf_bound with ⟨Cf, hCf⟩; rcases hg_bound with ⟨Cg, hCg⟩
  have hf₁_int : Integrable f₁ (Measure.pi fun _ : {i // p i} ↦ μ₀) :=
    Integrable.of_bound (hf_meas.comp hext₁).aestronglyMeasurable Cf (ae_of_all _ fun _ ↦ hCf _)
  have hg₂_int : Integrable g₂ (Measure.pi fun _ : {i // ¬p i} ↦ μ₀) :=
    Integrable.of_bound (hg_meas.comp hext₂).aestronglyMeasurable Cg (ae_of_all _ fun _ ↦ hCg _)
  have hprod_eval : ∀ f' : ({i // p i} → ℝ) → ℝ, ∀ g' : ({i // ¬p i} → ℝ) → ℝ,
      Integrable f' (Measure.pi fun _ : {i // p i} ↦ μ₀) →
      Integrable g' (Measure.pi fun _ : {i // ¬p i} ↦ μ₀) →
      ∫ w, f' (e w).1 * g' (e w).2 ∂(paretoWeightMeasure n α) =
        (∫ u, f' u ∂(Measure.pi fun _ : {i // p i} ↦ μ₀)) *
          (∫ v, g' v ∂(Measure.pi fun _ : {i // ¬p i} ↦ μ₀)) := fun f' g' hf' hg' ↦ by
    have hm : (fun w ↦ f' (e w).1 * g' (e w).2) =
        fun w ↦ (fun q : _ × _ ↦ f' q.1 * g' q.2) (e w) := rfl
    rw [hm, hmp.integral_comp' (g := fun q : _ × _ ↦ f' q.1 * g' q.2), integral_prod_mul f' g']
  have h1 := hprod_eval f₁ g₂ hf₁_int hg₂_int
  have h2 := hprod_eval f₁ (fun _ ↦ (1 : ℝ)) hf₁_int (integrable_const 1)
  have h3 := hprod_eval (fun _ ↦ (1 : ℝ)) g₂ (integrable_const 1) hg₂_int
  simp only [integral_const, probReal_univ, one_smul, mul_one, one_mul] at h2 h3
  rw [show (fun w ↦ f₁ (e w).1 * g₂ (e w).2) = fun w ↦ f w * g w from
    funext fun w ↦ by rw [hf₁_eq, hg₂_eq]] at h1
  rw [show (fun w ↦ f₁ (e w).1) = f from funext hf₁_eq] at h2
  rw [show (fun w ↦ g₂ (e w).2) = g from funext hg₂_eq] at h3
  rw [h1, h2, h3]

private lemma edgeSym2Prob_congr {n : ℕ} (ε : ℝ) {w₁ w₂ : Fin n → ℝ}
    {S : Finset (Fin n)} (hw : ∀ i ∈ S, w₁ i = w₂ i)
    {e : NonDiagPair n} (he : ∀ v ∈ e.1, v ∈ S) :
    (edgeSym2Prob ε w₁ e : ℝ) = (edgeSym2Prob ε w₂ e : ℝ) := by
  rcases e with ⟨e, he_diag⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp he_diag
    have ha := hw a (he a (Sym2.mem_mk_left a b))
    have hb := hw b (he b (Sym2.mem_mk_right a b))
    change (edgeSym2Prob ε w₁ ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩ : ℝ) =
      (edgeSym2Prob ε w₂ ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩ : ℝ)
    rw [edgeSym2Prob_mk ε w₁ hab, edgeSym2Prob_mk ε w₂ hab, ha, hb]

private lemma unit_prod_norm_le_one {n : ℕ} (ε : ℝ) (E : Finset (NonDiagPair n))
    (w : Fin n → ℝ) : ‖∏ e ∈ E, (edgeSym2Prob ε w e : ℝ)‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun e _ ↦ (edgeSym2Prob ε w e).2.1)]
  exact Finset.prod_le_one₀ (fun e _ ↦ (edgeSym2Prob ε w e).2.1)
    fun e _ ↦ (edgeSym2Prob ε w e).2.2

private lemma integral_inhomogeneousGraphMeasure_triInd {n : ℕ} {α : ℝ} (hα : 0 < α)
    {ε : ℝ} (hε : 0 ≤ ε) {t : Fin n × Fin n × Fin n} (ht : t ∈ orderedTriples n) :
    ∫ G, triInd G t ∂(inhomogeneousGraphMeasure n α ε) = triangleTripleIntegral α ε := by
  have h := (Finset.mem_filter.mp ht).2
  rw [integral_inhomogeneousGraphMeasure_eq hα ε (fun G ↦ triInd G t)]
  have hae : ∀ᵐ w ∂(paretoWeightMeasure n α),
      (∫ G, triInd G t ∂(condGraphMeasure n ε w)) =
        edgeConnProb ε (w t.1) (w t.2.1) * edgeConnProb ε (w t.1) (w t.2.2) *
          edgeConnProb ε (w t.2.1) (w t.2.2) :=
    (ae_paretoWeightMeasure_nonneg n hα).mono fun w hw ↦
      integral_condGraphMeasure_triangle_prod hε hw h.1 h.2.1 h.2.2
  rw [integral_congr_ae hae, triangleTripleIntegral_def]
  refine integral_paretoWeightMeasure_triple hα h.1 h.2.1 h.2.2
    (g := fun x y z ↦ edgeConnProb ε x y * edgeConnProb ε x z * edgeConnProb ε y z) ?_
  exact (by simp only [edgeConnProb_apply]; fun_prop :
    Measurable (fun p : ℝ × ℝ × ℝ ↦
      edgeConnProb ε p.1 p.2.1 * edgeConnProb ε p.1 p.2.2 *
        edgeConnProb ε p.2.1 p.2.2)).aestronglyMeasurable

private lemma integral_prod_triEdges_eq {n : ℕ} {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 ≤ ε)
    {t : Fin n × Fin n × Fin n} (ht : t ∈ orderedTriples n) :
    (∫ w, (∏ e ∈ triEdges t ht, (edgeSym2Prob ε w e : ℝ)) ∂(paretoWeightMeasure n α)) =
      triangleTripleIntegral α ε := by
  have heq : ∫ w, (∏ e ∈ triEdges t ht, (edgeSym2Prob ε w e : ℝ)) ∂(paretoWeightMeasure n α) =
      ∫ G, triInd G t ∂(inhomogeneousGraphMeasure n α ε) := by
    rw [integral_inhomogeneousGraphMeasure_eq hα ε (fun G ↦ triInd G t)]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    simp_rw [triInd_eq_prod_triEdges _ ht]; rw [integral_condGraphMeasure_prod_edgeSetBool]
  rw [heq, integral_inhomogeneousGraphMeasure_triInd hα hε ht]

private lemma integral_triInd_pair_disjoint {n : ℕ} {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 ≤ ε)
    {t₁ t₂ : Fin n × Fin n × Fin n} (ht₁ : t₁ ∈ orderedTriples n) (ht₂ : t₂ ∈ orderedTriples n)
    (hdisj : Disjoint (triVerts t₁) (triVerts t₂)) :
    ∫ G, triInd G t₁ * triInd G t₂ ∂(inhomogeneousGraphMeasure n α ε) =
      (triangleTripleIntegral α ε) ^ 2 := by
  have hedisj : Disjoint (triEdges t₁ ht₁) (triEdges t₂ ht₂) := by
    rw [Finset.disjoint_left]; intro e he₁ he₂; rcases e with ⟨e, _⟩
    induction e using Sym2.ind with
    | _ a _ =>
      exact Finset.disjoint_left.mp hdisj
        (mem_triVerts_of_mem_triEdges ht₁ he₁ (Sym2.mem_mk_left _ _))
        (mem_triVerts_of_mem_triEdges ht₂ he₂ (Sym2.mem_mk_left _ _))
  have hae : ∀ᵐ w ∂(paretoWeightMeasure n α),
      (∫ G, triInd G t₁ * triInd G t₂ ∂(condGraphMeasure n ε w)) =
        (∏ e ∈ triEdges t₁ ht₁, (edgeSym2Prob ε w e : ℝ)) *
          (∏ e ∈ triEdges t₂ ht₂, (edgeSym2Prob ε w e : ℝ)) := by
    filter_upwards with w
    have hprod : ∀ G : SimpleGraph (Fin n),
        triInd G t₁ * triInd G t₂ =
          ∏ e ∈ triEdges t₁ ht₁ ∪ triEdges t₂ ht₂,
            (if edgeSetBool G e then (1 : ℝ) else 0) := fun G ↦ by
      rw [triInd_eq_prod_triEdges G ht₁, triInd_eq_prod_triEdges G ht₂, Finset.prod_union hedisj]
    simp_rw [hprod]; rw [integral_condGraphMeasure_prod_edgeSetBool, Finset.prod_union hedisj]
  rw [integral_inhomogeneousGraphMeasure_eq hα ε (fun G ↦ triInd G t₁ * triInd G t₂),
    integral_congr_ae hae]
  have hf_meas : Measurable (fun w : Fin n → ℝ ↦ ∏ e ∈ triEdges t₁ ht₁, (edgeSym2Prob ε w e : ℝ)) :=
    Finset.measurable_prod _ fun e _ ↦ measurable_edgeSym2Prob_coe ε e
  have hg_meas : Measurable (fun w : Fin n → ℝ ↦ ∏ e ∈ triEdges t₂ ht₂, (edgeSym2Prob ε w e : ℝ)) :=
    Finset.measurable_prod _ fun e _ ↦ measurable_edgeSym2Prob_coe ε e
  have hf_dep : ∀ w₁ w₂ : Fin n → ℝ, (∀ i, i ∈ triVerts t₁ → w₁ i = w₂ i) →
      (∏ e ∈ triEdges t₁ ht₁, (edgeSym2Prob ε w₁ e : ℝ)) =
        ∏ e ∈ triEdges t₁ ht₁, (edgeSym2Prob ε w₂ e : ℝ) := fun w₁ w₂ hw ↦
    Finset.prod_congr rfl fun e he ↦
      edgeSym2Prob_congr ε hw fun v hv ↦ mem_triVerts_of_mem_triEdges ht₁ he hv
  have hg_dep : ∀ w₁ w₂ : Fin n → ℝ, (∀ i, i ∉ triVerts t₁ → w₁ i = w₂ i) →
      (∏ e ∈ triEdges t₂ ht₂, (edgeSym2Prob ε w₁ e : ℝ)) =
        ∏ e ∈ triEdges t₂ ht₂, (edgeSym2Prob ε w₂ e : ℝ) := fun w₁ w₂ hw ↦
    Finset.prod_congr rfl fun e he ↦
      edgeSym2Prob_congr ε (S := triVerts t₂)
        (fun i hi ↦ hw i (Finset.disjoint_right.mp hdisj hi))
        fun v hv ↦ mem_triVerts_of_mem_triEdges ht₂ he hv
  rw [integral_paretoWeightMeasure_mul_of_disjoint_support hα (fun i ↦ i ∈ triVerts t₁) hf_meas
      hg_meas ⟨1, unit_prod_norm_le_one ε _⟩ ⟨1, unit_prod_norm_le_one ε _⟩ hf_dep hg_dep,
    integral_prod_triEdges_eq hα hε ht₁, integral_prod_triEdges_eq hα hε ht₂, ← sq]

private lemma integral_triInd_pair_one_overlap {n : ℕ} {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 ≤ ε)
    {t₁ t₂ : Fin n × Fin n × Fin n} (ht₁ : t₁ ∈ orderedTriples n) (ht₂ : t₂ ∈ orderedTriples n)
    (hover : (triVerts t₁ ∩ triVerts t₂).card = 1) :
    ∫ G, triInd G t₁ * triInd G t₂ ∂(inhomogeneousGraphMeasure n α ε) ≤
      triangleTripleIntegral α ε *
        ∫ p : ℝ × ℝ, edgeConnProb ε p.1 p.2 ∂((paretoMeasure 1 α).prod (paretoMeasure 1 α)) := by
  have h2 := (Finset.mem_filter.mp ht₂).2
  have hcard2 : (triVerts t₂).card = 3 := by
    dsimp only [triVerts]
    rw [Finset.card_insert_of_notMem (by simp [h2.1, h2.2.1]), Finset.card_pair h2.2.2]
  have hsdiff : 1 < (triVerts t₂ \ triVerts t₁).card := by
    have h := Finset.card_sdiff_add_card_inter (triVerts t₂) (triVerts t₁)
    rw [Finset.inter_comm, hover, hcard2] at h; omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hsdiff
  rw [Finset.mem_sdiff] at hu hv
  let e₀ : NonDiagPair n := ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩
  have he₀_mem : e₀ ∈ triEdges t₂ ht₂ := by
    rw [mem_triEdges_iff]
    have hu1 := hu.1; have hv1 := hv.1; dsimp only [triVerts] at hu1 hv1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hv1
    dsimp only [e₀]
    rcases hu1 with rfl | rfl | rfl <;> rcases hv1 with h' | h' | h'
    · exact absurd h'.symm huv
    · rw [h']; exact Or.inl rfl
    · rw [h']; exact Or.inr (Or.inl rfl)
    · rw [h']; exact Or.inl Sym2.eq_swap
    · exact absurd h'.symm huv
    · rw [h']; exact Or.inr (Or.inr rfl)
    · rw [h']; exact Or.inr (Or.inl Sym2.eq_swap)
    · rw [h']; exact Or.inr (Or.inr Sym2.eq_swap)
    · exact absurd h'.symm huv
  have he₀_not : e₀ ∉ triEdges t₁ ht₁ := fun hmem ↦
    hu.2 (mem_triVerts_of_mem_triEdges ht₁ hmem (Sym2.mem_mk_left u v))
  have hle_pt : ∀ G : SimpleGraph (Fin n),
      triInd G t₁ * triInd G t₂ ≤ triInd G t₁ * edgeInd G u v := fun G ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (triInd_nonneg G t₁)
    rw [triInd_eq_prod_triEdges G ht₂, edgeInd_eq_of_ne G huv]
    have h1 : ∀ e : NonDiagPair n, 0 ≤ (if edgeSetBool G e then (1 : ℝ) else 0) ∧
        (if edgeSetBool G e then (1 : ℝ) else 0) ≤ 1 := fun e ↦ by split_ifs <;> norm_num
    calc ∏ e ∈ triEdges t₂ ht₂, (if edgeSetBool G e then (1 : ℝ) else 0)
        = (if edgeSetBool G e₀ then (1 : ℝ) else 0) *
            ∏ e ∈ (triEdges t₂ ht₂).erase e₀, (if edgeSetBool G e then (1 : ℝ) else 0) :=
          (Finset.mul_prod_erase _ _ he₀_mem).symm
      _ ≤ (if edgeSetBool G e₀ then (1 : ℝ) else 0) * 1 :=
          mul_le_mul_of_nonneg_left
            (Finset.prod_le_one₀ (fun e _ ↦ (h1 e).1) (fun e _ ↦ (h1 e).2)) (h1 e₀).1
      _ = if edgeSetBool G e₀ then (1 : ℝ) else 0 := mul_one _
  have hmono : ∫ G, triInd G t₁ * triInd G t₂ ∂(inhomogeneousGraphMeasure n α ε) ≤
      ∫ G, triInd G t₁ * edgeInd G u v ∂(inhomogeneousGraphMeasure n α ε) :=
    integral_mono (integrable_inhomogeneousGraphMeasure hα ε _)
      (integrable_inhomogeneousGraphMeasure hα ε _) hle_pt
  have hae : ∀ᵐ w ∂(paretoWeightMeasure n α),
      (∫ G, triInd G t₁ * edgeInd G u v ∂(condGraphMeasure n ε w)) =
        (∏ e ∈ triEdges t₁ ht₁, (edgeSym2Prob ε w e : ℝ)) * (edgeSym2Prob ε w e₀ : ℝ) := by
    filter_upwards with w
    have hprod : ∀ G : SimpleGraph (Fin n),
        triInd G t₁ * edgeInd G u v =
          ∏ e ∈ insert e₀ (triEdges t₁ ht₁), (if edgeSetBool G e then (1 : ℝ) else 0) := fun G ↦ by
      rw [Finset.prod_insert he₀_not, triInd_eq_prod_triEdges G ht₁,
        edgeInd_eq_of_ne G huv, mul_comm]
    simp_rw [hprod]
    rw [integral_condGraphMeasure_prod_edgeSetBool, Finset.prod_insert he₀_not, mul_comm]
  rw [integral_inhomogeneousGraphMeasure_eq hα ε (fun G ↦ triInd G t₁ * edgeInd G u v),
    integral_congr_ae hae] at hmono
  have hf_meas : Measurable (fun w : Fin n → ℝ ↦ ∏ e ∈ triEdges t₁ ht₁, (edgeSym2Prob ε w e : ℝ)) :=
    Finset.measurable_prod _ fun e _ ↦ measurable_edgeSym2Prob_coe ε e
  have hf_dep : ∀ w₁ w₂ : Fin n → ℝ, (∀ i, i ∈ triVerts t₁ → w₁ i = w₂ i) →
      (∏ e ∈ triEdges t₁ ht₁, (edgeSym2Prob ε w₁ e : ℝ)) =
        ∏ e ∈ triEdges t₁ ht₁, (edgeSym2Prob ε w₂ e : ℝ) := fun w₁ w₂ hw ↦
    Finset.prod_congr rfl fun e he ↦
      edgeSym2Prob_congr ε hw fun v hv ↦ mem_triVerts_of_mem_triEdges ht₁ he hv
  have hg_dep : ∀ w₁ w₂ : Fin n → ℝ, (∀ i, i ∉ triVerts t₁ → w₁ i = w₂ i) →
      (edgeSym2Prob ε w₁ e₀ : ℝ) = (edgeSym2Prob ε w₂ e₀ : ℝ) := fun w₁ w₂ hw ↦ by
    have he₀_sub : ∀ x ∈ e₀.1, x ∈ ({u, v} : Finset (Fin n)) := fun x hx ↦ by
      rw [Sym2.mem_iff] at hx; simp [hx]
    exact edgeSym2Prob_congr ε (S := {u, v}) (fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with hiu | hi'
      · rw [hiu]; exact hw u hu.2
      · rw [Finset.mem_singleton.mp hi']; exact hw v hv.2) he₀_sub
  have hg_b : ∃ C : ℝ, ∀ w, ‖(edgeSym2Prob ε w e₀ : ℝ)‖ ≤ C := ⟨1, fun w ↦ by
    rw [Real.norm_of_nonneg (edgeSym2Prob ε w e₀).2.1]; exact (edgeSym2Prob ε w e₀).2.2⟩
  have hfac := integral_paretoWeightMeasure_mul_of_disjoint_support hα (fun i ↦ i ∈ triVerts t₁)
    hf_meas (measurable_edgeSym2Prob_coe ε e₀) ⟨1, unit_prod_norm_le_one ε _⟩ hg_b hf_dep hg_dep
  have heval_g : (∫ w, (edgeSym2Prob ε w e₀ : ℝ) ∂(paretoWeightMeasure n α)) =
      ∫ p : ℝ × ℝ, edgeConnProb ε p.1 p.2 ∂((paretoMeasure 1 α).prod (paretoMeasure 1 α)) := by
    have heq : ∫ w, (edgeSym2Prob ε w e₀ : ℝ) ∂(paretoWeightMeasure n α) =
        ∫ G, edgeInd G u v ∂(inhomogeneousGraphMeasure n α ε) := by
      rw [integral_inhomogeneousGraphMeasure_eq hα ε (fun G ↦ edgeInd G u v)]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      have hprod : ∀ G : SimpleGraph (Fin n), edgeInd G u v =
          ∏ e ∈ ({e₀} : Finset (NonDiagPair n)),
            if edgeSetBool G e then (1 : ℝ) else 0 := fun G ↦ by
        rw [Finset.prod_singleton, edgeInd_eq_of_ne G huv]
      simp_rw [hprod]; rw [integral_condGraphMeasure_prod_edgeSetBool, Finset.prod_singleton]
    rw [heq, integral_inhomogeneousGraphMeasure_edgeInd hα hε huv]
  rw [hfac, integral_prod_triEdges_eq hα hε ht₁, heval_g] at hmono; exact hmono

private lemma card_filter_one_overlap_le {n : ℕ} (t₁ : Fin n × Fin n × Fin n) :
    ((orderedTriples n).filter (fun t₂ ↦ (triVerts t₁ ∩ triVerts t₂).card = 1)).card ≤
      9 * n ^ 2 := by
  let A : Finset (Fin n) := triVerts t₁
  have hA_le : A.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
  let U : Finset (Fin n) := Finset.univ
  have hsub : (orderedTriples n).filter (fun t₂ ↦ (triVerts t₁ ∩ triVerts t₂).card = 1) ⊆
      (A ×ˢ (U ×ˢ U)) ∪ ((U ×ˢ (A ×ˢ U)) ∪ (U ×ˢ (U ×ˢ A))) := by
    intro t₂ ht₂; rw [Finset.mem_filter] at ht₂
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [ht₂.2]; exact zero_lt_one)
    rw [Finset.mem_inter] at hx
    have hx2 := hx.2; dsimp only [triVerts] at hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
    simp only [A, U, Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true, true_and]
    rcases hx2 with rfl | rfl | rfl
    · exact Or.inl hx.1
    · exact Or.inr (Or.inl hx.1)
    · exact Or.inr (Or.inr hx.1)
  refine (Finset.card_le_card hsub).trans ?_
  have hc1 : (A ×ˢ (U ×ˢ U)).card ≤ 3 * (n * n) := by
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]; gcongr
  have hc2 : (U ×ˢ (A ×ˢ U)).card ≤ n * (3 * n) := by
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]; gcongr
  have hc3 : (U ×ˢ (U ×ˢ A)).card ≤ n * (n * 3) := by
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]; gcongr
  exact ((Finset.card_union_le _ _).trans (add_le_add hc1
    ((Finset.card_union_le _ _).trans (add_le_add hc2 hc3)))).trans (by nlinarith)

private lemma card_filter_two_overlap_le {n : ℕ} (t₁ : Fin n × Fin n × Fin n) :
    ((orderedTriples n).filter (fun t₂ ↦ 2 ≤ (triVerts t₁ ∩ triVerts t₂).card)).card ≤
      27 * n := by
  let A : Finset (Fin n) := triVerts t₁
  have hA_le : A.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
  let U : Finset (Fin n) := Finset.univ
  have hsub : (orderedTriples n).filter (fun t₂ ↦ 2 ≤ (triVerts t₁ ∩ triVerts t₂).card) ⊆
      (A ×ˢ (A ×ˢ U)) ∪ ((A ×ˢ (U ×ˢ A)) ∪ (U ×ˢ (A ×ˢ A))) := by
    intro t₂ ht₂; rw [Finset.mem_filter] at ht₂
    have htwo : (t₂.1 ∈ A ∧ t₂.2.1 ∈ A) ∨ (t₂.1 ∈ A ∧ t₂.2.2 ∈ A) ∨
        (t₂.2.1 ∈ A ∧ t₂.2.2 ∈ A) := by
      by_contra hnot; push Not at hnot
      have hcard_le : (triVerts t₁ ∩ triVerts t₂).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
        rw [Finset.mem_inter] at hx hy
        have hx2 := hx.2; have hy2 := hy.2; dsimp only [triVerts] at hx2 hy2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 hy2
        rcases hx2 with rfl | rfl | rfl <;> rcases hy2 with rfl | rfl | rfl <;>
          first | rfl | exact absurd hy.1 (hnot.1 hx.1) | exact absurd hy.1 (hnot.2.1 hx.1) |
            exact absurd hx.1 (hnot.1 hy.1) | exact absurd hy.1 (hnot.2.2 hx.1) |
            exact absurd hx.1 (hnot.2.1 hy.1) | exact absurd hx.1 (hnot.2.2 hy.1)
      omega
    simp only [A, U, Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true, true_and]
    exact htwo
  refine (Finset.card_le_card hsub).trans ?_
  have hc1 : (A ×ˢ (A ×ˢ U)).card ≤ 3 * (3 * n) := by
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]; gcongr
  have hc2 : (A ×ˢ (U ×ˢ A)).card ≤ 3 * (n * 3) := by
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]; gcongr
  have hc3 : (U ×ˢ (A ×ˢ A)).card ≤ n * (3 * 3) := by
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]; gcongr
  exact ((Finset.card_union_le _ _).trans (add_le_add hc1
    ((Finset.card_union_le _ _).trans (add_le_add hc2 hc3)))).trans (by omega)

private lemma variance_totalTriangles_le {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let μ := inhomogeneousGraphMeasure n α ε
    variance (fun G : SimpleGraph (Fin n) ↦ totalTriangles G) μ ≤
      ((3 / 2 : ℝ) * n ^ 2 / (n - 1 : ℝ) *
          (∫ G, (vertexDegree G ⟨0, by omega⟩ : ℝ) ∂μ) + (9 / 2 : ℝ) * n) *
        (∫ G, totalTriangles G ∂μ) := by
  intro μ
  have hn0 : 0 < n := by omega
  have : IsProbabilityMeasure μ := isProbabilityMeasure_inhomogeneousGraphMeasure n hα ε
  have hmem : MemLp (fun G : SimpleGraph (Fin n) ↦ totalTriangles G) 2 μ :=
    MemLp.of_bound (measurable_simpleGraph_fun _).aestronglyMeasurable
      (∑ G : SimpleGraph (Fin n), ‖totalTriangles G‖)
      (ae_of_all _ fun G ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ G))
  change variance (fun G : SimpleGraph (Fin n) ↦ totalTriangles G) μ ≤ _
  rw [variance_eq_sub hmem]; simp only [Pi.pow_apply]
  have htri_nn : ∀ {m : ℕ} (G : SimpleGraph (Fin m)), 0 ≤ totalTriangles G := fun G ↦ by
    rw [totalTriangles_eq_sum_orderedTriples]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ triInd_nonneg G t)
  have hm_eq : (∫ G, totalTriangles G ∂μ) =
      ((orderedTriples n).card : ℝ) / 6 * triangleTripleIntegral α ε := by
    rw [integral_inhomogeneousGraphMeasure_totalTriangles hα hε, ← triangleTripleIntegral_def,
      orderedTriples_card]
    push_cast; ring
  let I₁ := ∫ p : ℝ × ℝ, edgeConnProb ε p.1 p.2 ∂((paretoMeasure 1 α).prod (paretoMeasure 1 α))
  let I₃ := triangleTripleIntegral α ε
  have hI₃_nn : 0 ≤ I₃ := by
    have hm := integral_inhomogeneousGraphMeasure_totalTriangles hα hε (n := 3)
    rw [← triangleTripleIntegral_def] at hm
    have hnn : 0 ≤ ∫ G, totalTriangles G ∂(inhomogeneousGraphMeasure 3 α ε) :=
      integral_nonneg fun G ↦ htri_nn G
    rw [hm] at hnn
    have hc : ((3 : ℕ) : ℝ) * (((3 - 1 : ℕ) : ℝ) * ((3 - 2 : ℕ) : ℝ)) / 6 = 1 := by norm_num
    rw [hc, one_mul] at hnn; exact hnn
  have hsq_bound : ∫ G, totalTriangles G ^ 2 ∂μ ≤
      (∫ G, totalTriangles G ∂μ) ^ 2 +
        ((3 / 2 : ℝ) * n ^ 2 / (n - 1 : ℝ) *
            (∫ G, (vertexDegree G ⟨0, hn0⟩ : ℝ) ∂μ) + (9 / 2 : ℝ) * n) *
          (∫ G, totalTriangles G ∂μ) := by
    have hrew : ∀ G : SimpleGraph (Fin n),
        totalTriangles G ^ 2 = (1 / 36 : ℝ) * ∑ t₁ ∈ orderedTriples n,
          ∑ t₂ ∈ orderedTriples n, triInd G t₁ * triInd G t₂ := fun G ↦ by
      rw [totalTriangles_eq_sum_orderedTriples, mul_pow,
        sq (∑ t ∈ orderedTriples n, triInd G t), Finset.sum_mul,
        show (1 / 6 : ℝ) ^ 2 = 1 / 36 by norm_num]
      congr 1
      exact Finset.sum_congr rfl fun t₁ _ ↦ Finset.mul_sum _ _ _
    simp_rw [hrew, integral_const_mul]
    rw [integral_finsetSum _ fun t₁ _ ↦ integrable_inhomogeneousGraphMeasure hα ε _]
    have hterm : ∀ t₁ ∈ orderedTriples n,
        (∫ G, (∑ t₂ ∈ orderedTriples n, triInd G t₁ * triInd G t₂) ∂μ) ≤
          ((orderedTriples n).card : ℝ) * I₃ ^ 2 +
            (9 * (n : ℝ) ^ 2) * (I₃ * I₁) + (27 * (n : ℝ)) * I₃ := by
      intro t₁ ht₁
      rw [integral_finsetSum _ fun t₂ _ ↦ integrable_inhomogeneousGraphMeasure hα ε _]
      let S₀ := (orderedTriples n).filter (fun t₂ ↦ Disjoint (triVerts t₁) (triVerts t₂))
      let S₁ := (orderedTriples n).filter (fun t₂ ↦ (triVerts t₁ ∩ triVerts t₂).card = 1)
      let S₂ := (orderedTriples n).filter (fun t₂ ↦ 2 ≤ (triVerts t₁ ∩ triVerts t₂).card)
      have hdisj01 : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr fun t₂ _ h0 h1 ↦ by
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero] at h0; omega
      have hdisj02 : Disjoint S₀ S₂ := Finset.disjoint_filter.mpr fun t₂ _ h0 h2 ↦ by
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero] at h0; omega
      have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun t₂ _ h1 h2 ↦ by omega
      have hunion : orderedTriples n = S₀ ∪ (S₁ ∪ S₂) := by
        ext t₂; simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun ht₂ ↦ ?_, fun h ↦ by rcases h with h | h | h <;> exact h.1⟩
        have hcard : (triVerts t₁ ∩ triVerts t₂).card = 0 ∨
            (triVerts t₁ ∩ triVerts t₂).card = 1 ∨
            2 ≤ (triVerts t₁ ∩ triVerts t₂).card := by omega
        rcases hcard with h0 | h1 | h2
        · exact Or.inl ⟨ht₂, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)⟩
        · exact Or.inr (Or.inl ⟨ht₂, h1⟩)
        · exact Or.inr (Or.inr ⟨ht₂, h2⟩)
      have hsum0 : (∑ t₂ ∈ S₀, ∫ G, triInd G t₁ * triInd G t₂ ∂μ) ≤
          ((orderedTriples n).card : ℝ) * I₃ ^ 2 := by
        have hle : ∑ t₂ ∈ S₀, ∫ G, triInd G t₁ * triInd G t₂ ∂μ = ∑ _t₂ ∈ S₀, I₃ ^ 2 :=
          Finset.sum_congr rfl fun t₂ ht₂ ↦ integral_triInd_pair_disjoint hα hε ht₁
            (Finset.mem_filter.mp ht₂).1 (Finset.mem_filter.mp ht₂).2
        rw [hle, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (sq_nonneg I₃)
      have hsum1 : (∑ t₂ ∈ S₁, ∫ G, triInd G t₁ * triInd G t₂ ∂μ) ≤
          (9 * (n : ℝ) ^ 2) * (I₃ * I₁) := by
        have hI₁_nn : 0 ≤ I₁ := by
          have hd := integral_inhomogeneousGraphMeasure_vertexDegree hα hε (⟨0, hn0⟩ : Fin n)
          have hnn : 0 ≤ ∫ G, (vertexDegree G ⟨0, hn0⟩ : ℝ) ∂μ :=
            integral_nonneg fun _ ↦ Nat.cast_nonneg _
          rw [hd] at hnn
          exact nonneg_of_mul_nonneg_right hnn (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn))
        calc ∑ t₂ ∈ S₁, ∫ G, triInd G t₁ * triInd G t₂ ∂μ
            ≤ ∑ _t₂ ∈ S₁, I₃ * I₁ := Finset.sum_le_sum fun t₂ ht₂ ↦
              integral_triInd_pair_one_overlap hα hε ht₁ (Finset.mem_filter.mp ht₂).1
                (Finset.mem_filter.mp ht₂).2
          _ = (S₁.card : ℝ) * (I₃ * I₁) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (9 * (n : ℝ) ^ 2) * (I₃ * I₁) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_one_overlap_le t₁)
                (mul_nonneg hI₃_nn hI₁_nn)
      have hsum2 : (∑ t₂ ∈ S₂, ∫ G, triInd G t₁ * triInd G t₂ ∂μ) ≤
          (27 * (n : ℝ)) * I₃ := by
        calc ∑ t₂ ∈ S₂, ∫ G, triInd G t₁ * triInd G t₂ ∂μ
            ≤ ∑ _t₂ ∈ S₂, I₃ := Finset.sum_le_sum fun t₂ _ ↦ by
              dsimp only [I₃]; rw [← integral_inhomogeneousGraphMeasure_triInd hα hε ht₁]
              exact integral_mono (integrable_inhomogeneousGraphMeasure hα ε _)
                (integrable_inhomogeneousGraphMeasure hα ε _) fun G ↦
                mul_le_of_le_one_right (triInd_nonneg G t₁) (triInd_le_one G t₂)
          _ = (S₂.card : ℝ) * I₃ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (27 * (n : ℝ)) * I₃ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_two_overlap_le t₁) hI₃_nn
      nth_rw 1 [hunion]
      rw [Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj01, hdisj02⟩),
        Finset.sum_union hdisj12]
      linarith
    have hsum_all := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_all
    have hdeg_rel : I₁ = (∫ G, (vertexDegree G ⟨0, hn0⟩ : ℝ) ∂μ) / ((n - 1 : ℕ) : ℝ) := by
      dsimp only [I₁]
      rw [integral_inhomogeneousGraphMeasure_vertexDegree hα hε (⟨0, hn0⟩ : Fin n)]
      have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn1_ne]
    have hcast_n1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    calc (1 / 36 : ℝ) * ∑ t₁ ∈ orderedTriples n,
          ∫ G, (∑ t₂ ∈ orderedTriples n, triInd G t₁ * triInd G t₂) ∂μ
        ≤ (1 / 36 : ℝ) * (((orderedTriples n).card : ℝ) *
            (((orderedTriples n).card : ℝ) * I₃ ^ 2 +
              (9 * (n : ℝ) ^ 2) * (I₃ * I₁) + (27 * (n : ℝ)) * I₃)) :=
          mul_le_mul_of_nonneg_left hsum_all (by positivity)
      _ = (((orderedTriples n).card : ℝ) / 6 * I₃) ^ 2 +
            ((3 / 2 : ℝ) * n ^ 2 * I₁ + (9 / 2 : ℝ) * n) *
              (((orderedTriples n).card : ℝ) / 6 * I₃) := by ring
      _ = (∫ G, totalTriangles G ∂μ) ^ 2 +
            ((3 / 2 : ℝ) * n ^ 2 / (n - 1 : ℝ) *
                (∫ G, (vertexDegree G ⟨0, hn0⟩ : ℝ) ∂μ) + (9 / 2 : ℝ) * n) *
              (∫ G, totalTriangles G ∂μ) := by rw [← hm_eq, hdeg_rel, hcast_n1]; ring
  linarith

private lemma tendsto_mean_totalTriangles_critical {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦
        12 * (∫ G, totalTriangles G ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))) /
          (α ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ)))
      atTop (𝓝 (-Real.Gamma (-α / 2) ^ 3)) := by
  let L : ℝ := -Real.Gamma (-α / 2) ^ 3
  have hL_pos : 0 < L := by
    have h3 : 0 < (-Real.Gamma (-α / 2)) ^ 3 := pow_pos (neg_gamma_neg_half_pos hα0 hα1) 3
    rwa [show (-Real.Gamma (-α / 2)) ^ 3 = L by dsimp only [L]; ring] at h3
  have hG3_ne : Real.Gamma (-α / 2) ^ 3 ≠ 0 := fun h ↦ by
    dsimp only [L] at hL_pos; rw [h, neg_zero] at hL_pos; exact lt_irrefl 0 hL_pos
  have heq := (isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 3 hα0.ne')
      (by norm_num))) hG3_ne) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne')).mp
    (theorem2_iii_totalTriangles_critical hα0 hα1)
  have h1 := heq.const_mul L; rw [mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpow_ne : (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'
  have heq_den : -(α ^ 3 / 12) * Real.Gamma (-α / 2) ^ 3 = (α ^ 3 / 12) * L := by
    dsimp only [L]; ring
  dsimp only [Pi.div_apply]
  rw [heq_den]; field_simp [hα0.ne', hL_pos.ne', hpow_ne]

private lemma eventually_pos_mean_totalTriangles_critical {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    ∀ᶠ n in atTop,
      0 < ∫ G, totalTriangles G ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))) := by
  let L : ℝ := -Real.Gamma (-α / 2) ^ 3
  have hL_pos : 0 < L := by
    have h3 : 0 < (-Real.Gamma (-α / 2)) ^ 3 := pow_pos (neg_gamma_neg_half_pos hα0 hα1) 3
    rwa [show (-Real.Gamma (-α / 2)) ^ 3 = L by dsimp only [L]; ring] at h3
  have hm_lim := tendsto_mean_totalTriangles_critical hα0 hα1
  filter_upwards [eventually_ge_atTop 1, hm_lim.eventually (lt_mem_nhds (half_lt_self hL_pos))]
    with n hn hlt
  have hdiv_pos : 0 < α ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ) / 12 := div_pos
    (mul_pos (pow_pos hα0 3) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)) (by norm_num)
  have h1 : 0 < (∫ G, totalTriangles G ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))) /
      (α ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ) / 12) := by
    rw [show (∫ G, totalTriangles G ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))) /
        (α ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ) / 12) =
      12 * (∫ G, totalTriangles G ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))) /
        (α ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ)) by ring]
    linarith
  exact pos_of_mul_pos_left h1 (inv_nonneg.mpr hdiv_pos.le)

private lemma tendsto_variance_div_mean_sq_totalTriangles_critical {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦
        variance (fun G : SimpleGraph (Fin n) ↦ totalTriangles G)
          (inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))) /
          (∫ G, totalTriangles G ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))) ^ 2)
      atTop (𝓝 0) := by
  let L : ℝ := -Real.Gamma (-α / 2) ^ 3
  have hL_pos : 0 < L := by
    have h3 : 0 < (-Real.Gamma (-α / 2)) ^ 3 := pow_pos (neg_gamma_neg_half_pos hα0 hα1) 3
    rwa [show (-Real.Gamma (-α / 2)) ^ 3 = L by dsimp only [L]; ring] at h3
  let μn : ∀ n : ℕ, Measure (SimpleGraph (Fin n)) :=
    fun n ↦ inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))
  let m : ℕ → ℝ := fun n ↦ ∫ G, totalTriangles G ∂(μn n)
  have hm_lim := tendsto_mean_totalTriangles_critical hα0 hα1
  have hm_pos := eventually_pos_mean_totalTriangles_critical hα0 hα1
  have hlog_div_sqrt : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  have hn_ratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div
      (tendsto_const_nhds (x := (1 : ℝ)).sub h0) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [sub_zero, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    dsimp only [Pi.div_apply]; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
  have hinv_log : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hbound_lim := (((((hn_ratio.const_mul (3 / 2 : ℝ)).mul
      (tendsto_vertexDegree_div_log hα0 hα1)).add (hinv_log.const_mul (9 / 2 : ℝ))).mul
      hlog_div_sqrt).div hm_lim hL_pos.ne').mul_const (12 / α ^ 3)
  rw [mul_zero, zero_div, zero_mul] at hbound_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
    (Eventually.of_forall fun n ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop 2, hm_pos] with n hn hmn
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hv := variance_totalTriangles_le hn hα0 (ε := (n : ℝ) ^ (-1 / α))
    (Real.rpow_nonneg hnr.le _)
  have hdv : variance (fun G : SimpleGraph (Fin n) ↦ totalTriangles G) (μn n) / (m n) ^ 2 ≤
      ((3 / 2 : ℝ) * n ^ 2 / (n - 1 : ℝ) *
        (∫ G, (vertexDegree G ⟨0, by omega⟩ : ℝ) ∂(μn n)) + (9 / 2 : ℝ) * n) / m n :=
    (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans_eq (by
      change _ * m n / m n ^ 2 = _
      rw [sq (m n), mul_div_mul_right _ _ hmn.ne'])
  refine hdv.trans_eq ?_
  dsimp only [Pi.div_apply, m, μn]
  rw [dite_eq_left (by omega : 0 < n)]
  have hpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
    nth_rw 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hnr]; congr 1; norm_num
  have hpow12 : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hnr _).ne'
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  rw [hpow]; field_simp [hα0.ne', hmn.ne', hnr.ne', hlog_pos.ne', hpow12, hn1_ne]

/-- Concentration in probability of total triangles around their expectation at
`ε_n = n ^ (-1 / α)`: `totalTriangles G / E[totalTriangles] →^P 1`. -/
theorem theorem2_iv_totalTriangles_div_expect {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))).real
      {G | δ ≤ |totalTriangles G /
        (∫ H, totalTriangles H ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))) - 1|})
      atTop (𝓝 0) := by
  let μn : ∀ n : ℕ, Measure (SimpleGraph (Fin n)) :=
    fun n ↦ inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))
  let m : ℕ → ℝ := fun n ↦ ∫ G, totalTriangles G ∂(μn n)
  have hm_pos : ∀ᶠ n in atTop, 0 < m n :=
    eventually_pos_mean_totalTriangles_critical hα0 hα1
  have hvar_ratio := tendsto_variance_div_mean_sq_totalTriangles_critical hα0 hα1
  have hcheb : Tendsto (fun n : ℕ ↦
      variance (fun G : SimpleGraph (Fin n) ↦ totalTriangles G) (μn n) / (δ * m n) ^ 2)
      atTop (𝓝 0) := by
    have h0 := hvar_ratio.div_const (δ ^ 2)
    rw [zero_div] at h0
    refine h0.congr fun n ↦ ?_
    rw [div_div, mul_comm (m n ^ 2), ← mul_pow]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcheb
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hm_pos] with n hmn
  have hsub_set : {G : SimpleGraph (Fin n) | δ ≤ |totalTriangles G / m n - 1|} ⊆
      {G : SimpleGraph (Fin n) | δ * m n ≤ |totalTriangles G - m n|} := by
    intro G hG; simp only [mem_ofPred_eq] at hG ⊢
    have hfactor : |totalTriangles G / m n - 1| = |totalTriangles G - m n| / m n := by
      rw [show totalTriangles G / m n - 1 = (totalTriangles G - m n) / m n by field_simp [hmn.ne'],
        abs_div, abs_of_pos hmn]
    rw [hfactor] at hG
    exact (le_div_iff₀ hmn).mp hG
  have : IsProbabilityMeasure (μn n) := isProbabilityMeasure_inhomogeneousGraphMeasure n hα0 _
  have hmem : MemLp (fun G : SimpleGraph (Fin n) ↦ totalTriangles G) 2 (μn n) :=
    MemLp.of_bound (measurable_simpleGraph_fun _).aestronglyMeasurable
      (∑ G : SimpleGraph (Fin n), ‖totalTriangles G‖)
      (ae_of_all _ fun G ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ G))
  have hcheb_le := ProbabilityTheory.meas_ge_le_variance_div_sq hmem (mul_pos hδ hmn)
  exact (measureReal_mono hsub_set).trans (by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hcheb_le)

/-- Convergence in probability of normalized total triangles at `ε_n = n ^ (-1 / α)`:
`12 * totalTriangles G / (α ^ 3 * n ^ (3 / 2)) →^P -Real.Gamma (-α / 2) ^ 3`. -/
theorem theorem2_iv_totalTriangles {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))).real
      {G | δ ≤ |12 * totalTriangles G / (α ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ)) -
        (-Real.Gamma (-α / 2) ^ 3)|}) atTop (𝓝 0) := by
  let L : ℝ := -Real.Gamma (-α / 2) ^ 3
  let μn : ∀ n : ℕ, Measure (SimpleGraph (Fin n)) :=
    fun n ↦ inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))
  let m : ℕ → ℝ := fun n ↦ ∫ G, totalTriangles G ∂(μn n)
  have hm_lim : Tendsto (fun n : ℕ ↦ 12 * m n / (α ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ)))
      atTop (𝓝 L) := tendsto_mean_totalTriangles_critical hα0 hα1
  have hm_pos : ∀ᶠ n in atTop, 0 < m n :=
    eventually_pos_mean_totalTriangles_critical hα0 hα1
  have hvar_ratio : Tendsto (fun n : ℕ ↦
      variance (fun G : SimpleGraph (Fin n) ↦ totalTriangles G) (μn n) / (m n) ^ 2)
      atTop (𝓝 0) := tendsto_variance_div_mean_sq_totalTriangles_critical hα0 hα1
  have hcheb : Tendsto (fun n : ℕ ↦
      variance (fun G : SimpleGraph (Fin n) ↦ totalTriangles G) (μn n) /
        (δ / 2 * (α ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ) / 12)) ^ 2) atTop (𝓝 0) := by
    have h_rel := (hvar_ratio.mul (hm_lim.pow 2)).div_const ((δ / 2) ^ 2)
    rw [zero_mul, zero_div] at h_rel
    refine h_rel.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hm_pos] with n hn hmn
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    field_simp [hα0.ne', hδ.ne', hmn.ne', (Real.rpow_pos_of_pos hnr (3 / 2 : ℝ)).ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcheb
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1,
    hm_lim.eventually (Metric.ball_mem_nhds L (half_pos hδ))] with n hn hball
  have hden_pos : 0 < α ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ) / 12 := div_pos
    (mul_pos (pow_pos hα0 3) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)) (by norm_num)
  have hmean_err : |12 * m n / (α ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ)) - L| < δ / 2 := by
    simpa [Real.dist_eq] using hball
  have hsub_set : {G : SimpleGraph (Fin n) |
      δ ≤ |12 * totalTriangles G / (α ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ)) - L|} ⊆
      {G : SimpleGraph (Fin n) |
        δ / 2 * (α ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ) / 12) ≤ |totalTriangles G - m n|} := by
    intro G hG; simp only [mem_ofPred_eq] at hG ⊢
    have htri : δ / 2 ≤ |12 * totalTriangles G / (α ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ)) -
        12 * m n / (α ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ))| := by
      have h1 := abs_sub_le (12 * totalTriangles G / (α ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ)))
        (12 * m n / (α ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ))) L
      linarith
    have hfactor : |12 * totalTriangles G / (α ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ)) -
        12 * m n / (α ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ))| =
        |totalTriangles G - m n| / (α ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ) / 12) := by
      rw [← abs_of_pos hden_pos, ← abs_div]; congr 1; ring
    rw [hfactor] at htri; exact (le_div_iff₀ hden_pos).mp htri
  have : IsProbabilityMeasure (μn n) := isProbabilityMeasure_inhomogeneousGraphMeasure n hα0 _
  have hmem : MemLp (fun G : SimpleGraph (Fin n) ↦ totalTriangles G) 2 (μn n) :=
    MemLp.of_bound (measurable_simpleGraph_fun _).aestronglyMeasurable
      (∑ G : SimpleGraph (Fin n), ‖totalTriangles G‖)
      (ae_of_all _ fun G ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ G))
  have hcheb_le := ProbabilityTheory.meas_ge_le_variance_div_sq
    hmem (mul_pos (half_pos hδ) hden_pos)
  exact (measureReal_mono hsub_set).trans (by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hcheb_le)

end Papers.arxiv_2212_08462
