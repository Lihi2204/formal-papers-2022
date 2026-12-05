module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Duttweiler, Sally W. Thurston, Anthony
   Almudevar, "Spectral Bayesian Network Theory", arXiv:2210.07962 (v1),
   https://arxiv.org/abs/2210.07962. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.IncidenceWeightedHypergraph.Laplacian
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2210_07962.MoralGraph
public import Papers.arxiv_2210_07962.SpectralSymmetry

import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Probabilistic Genericity of Structural Assumptions (`arXiv:2210.07962v1`)

This module formalizes the parametric structural hypergraph and probabilistic faithfulness
results for Lemma 1 and Theorem 3 of *Spectral Bayesian Network Theory* (`arXiv:2210.07962v1`) in
`namespace Papers.arxiv_2210_07962` under standard Lean axioms:

1. **Parametric structural hypergraph (`arcWeightHypergraph`)**:
   incidence-weighted hypergraph realization of a directed acyclic graph `D` with arc weights `b`
   and noise standard deviations `σ`, together with its unfolding API (`arcWeightHypergraph_def`,
   `arcWeightHypergraph_weight_self`, `arcWeightHypergraph_weight_of_ne_of_adj`,
   `arcWeightHypergraph_weight_of_ne_of_not_adj`), vertex magnitude positivity
   (`arcWeightHypergraph_mag_pos`), and moral-graph support containment
   (`arcWeightHypergraph_normAdjMatrix_support`).
2. **Almost-sure genericity of Assumptions 1 and 2**:
   multivariate polynomial zero-locus proofs that under independent atomless arc weights `β` and
   independent strictly positive noise standard deviations `σ` (both random and deterministic),
   every arc weight is almost surely nonzero (`ae_forall_arcWeight_ne_zero`), Assumption 1 holds
   almost surely (`ae_assumption_one_arcWeightHypergraph`,
   `ae_assumption_one_arcWeightHypergraph_const`), odd normalized-adjacency traces are almost
   surely nonzero for all `s ≥ 3` whenever `¬ D.moralGraph.IsAcyclic`
   (`ae_trace_normAdjMatrix_pow_ne_zero_of_not_moralGraph_isAcyclic`,
   `ae_trace_normAdjMatrix_pow_ne_zero_of_not_moralGraph_isAcyclic_const`), and Assumption 2 holds
   almost surely (`ae_assumption_two_arcWeightHypergraph`,
   `ae_assumption_two_arcWeightHypergraph_const`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2210_07962`:

- `arcWeightHypergraph`, `arcWeightHypergraph_def`, `arcWeightHypergraph_weight_self`,
  `arcWeightHypergraph_weight_of_ne_of_adj`, `arcWeightHypergraph_weight_of_ne_of_not_adj`,
  `arcWeightHypergraph_mag_pos`, `arcWeightHypergraph_normAdjMatrix_support`
- `ae_forall_arcWeight_ne_zero`, `ae_assumption_one_arcWeightHypergraph`,
  `ae_assumption_one_arcWeightHypergraph_const`,
  `ae_trace_normAdjMatrix_pow_ne_zero_of_not_moralGraph_isAcyclic`,
  `ae_trace_normAdjMatrix_pow_ne_zero_of_not_moralGraph_isAcyclic_const`,
  `ae_assumption_two_arcWeightHypergraph`, `ae_assumption_two_arcWeightHypergraph_const`

## Source correspondence

`main.tex`:
- Section 4.2, Lemma 1 (, lines 456–463) and Appendix B.1
  (lines 669–695): `arcWeightHypergraph`, `ae_forall_arcWeight_ne_zero`,
  `ae_assumption_one_arcWeightHypergraph`, `ae_assumption_two_arcWeightHypergraph`.
- Section 4.2, Theorem 3(b) (, lines 471 and 805–826):
  `ae_trace_normAdjMatrix_pow_ne_zero_of_not_moralGraph_isAcyclic`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_07962

open MeasureTheory ProbabilityTheory Matrix SimpleGraph
open scoped Finset

/-! ### 1. Parametric Structural Hypergraph -/

section ArcWeightHypergraphBasic

/-- Parametric structural hypergraph of a digraph `D` on vertex set `V` with arc weights
`b : {uv : V × V // D.Adj uv.1 uv.2} → ℝ` and vertex noise standard deviations `σ : V → ℝ`:
incidence weight `(i, k)` equals `1 / σ k` if `i = k`, `-b (i, k) / σ k` if `i ≠ k` and
`D.Adj i k`, and `0` otherwise. -/
@[expose]
def arcWeightHypergraph {V : Type*} (D : Digraph V)
    (b : {uv : V × V // D.Adj uv.1 uv.2} → ℝ) (σ : V → ℝ) :
    IncidenceWeightedHypergraph V V :=
  IncidenceWeightedHypergraph.ofWeight fun i k ↦
    @ite ℝ (i = k) (Classical.propDecidable _) (1 / σ k)
      (@dite ℝ (D.Adj i k) (Classical.propDecidable _)
        (fun h ↦ -b ⟨(i, k), h⟩ / σ k) (fun _ ↦ 0))

/-- Definitional unfolding of `arcWeightHypergraph`. -/
lemma arcWeightHypergraph_def {V : Type*} (D : Digraph V)
    (b : {uv : V × V // D.Adj uv.1 uv.2} → ℝ) (σ : V → ℝ) :
    arcWeightHypergraph D b σ =
      IncidenceWeightedHypergraph.ofWeight fun i k ↦
        @ite ℝ (i = k) (Classical.propDecidable _) (1 / σ k)
          (@dite ℝ (D.Adj i k) (Classical.propDecidable _)
            (fun h ↦ -b ⟨(i, k), h⟩ / σ k) (fun _ ↦ 0)) := rfl

/-- Diagonal incidence weight `(arcWeightHypergraph D b σ).weight k k` equals `1 / σ k`. -/
theorem arcWeightHypergraph_weight_self {V : Type*} (D : Digraph V)
    (b : {uv : V × V // D.Adj uv.1 uv.2} → ℝ) (σ : V → ℝ) (k : V) :
    (arcWeightHypergraph D b σ).weight k k = 1 / σ k := by simp [arcWeightHypergraph_def]

/-- Off-diagonal weight of `arcWeightHypergraph D b σ` along an arc `h : D.Adj i k`. -/
theorem arcWeightHypergraph_weight_of_ne_of_adj {V : Type*} {D : Digraph V}
    (b : {uv : V × V // D.Adj uv.1 uv.2} → ℝ) (σ : V → ℝ) {i k : V}
    (hne : i ≠ k) (h : D.Adj i k) :
    (arcWeightHypergraph D b σ).weight i k = -b ⟨(i, k), h⟩ / σ k := by
  rw [arcWeightHypergraph_def, IncidenceWeightedHypergraph.ofWeight_weight]; simp [hne, h]

/-- Off-diagonal weight of `arcWeightHypergraph D b σ` vanishes when `¬ D.Adj i k`. -/
theorem arcWeightHypergraph_weight_of_ne_of_not_adj {V : Type*} {D : Digraph V}
    (b : {uv : V × V // D.Adj uv.1 uv.2} → ℝ) (σ : V → ℝ) {i k : V}
    (hne : i ≠ k) (h : ¬ D.Adj i k) :
    (arcWeightHypergraph D b σ).weight i k = 0 := by
  rw [arcWeightHypergraph_def, IncidenceWeightedHypergraph.ofWeight_weight]; simp [hne, h]

private lemma mem_insert_inNeighborSet_of_weight_ne_zero {V : Type*} {D : Digraph V}
    {b : {uv : V × V // D.Adj uv.1 uv.2} → ℝ} {σ : V → ℝ} {w k : V}
    (hw : (arcWeightHypergraph D b σ).weight w k ≠ 0) :
    w ∈ Set.insert k (D.inNeighborSet k) := by
  by_cases hwk : w = k
  · exact Or.inl hwk
  · refine Or.inr ?_; by_contra hnot
    exact hw (arcWeightHypergraph_weight_of_ne_of_not_adj b σ hwk hnot)

/-- Whenever every standard deviation `σ v` is strictly positive, every vertex has strictly
positive magnitude in `arcWeightHypergraph D b σ`. -/
theorem arcWeightHypergraph_mag_pos {V : Type*} [Fintype V] (D : Digraph V)
    (b : {uv : V × V // D.Adj uv.1 uv.2} → ℝ) {σ : V → ℝ} (hσ : ∀ v, 0 < σ v) (v : V) :
    0 < (arcWeightHypergraph D b σ).mag v := by
  rw [IncidenceWeightedHypergraph.mag_def]
  have hv_pos : 0 < (arcWeightHypergraph D b σ).weight v v ^ 2 := by
    rw [arcWeightHypergraph_weight_self]; exact sq_pos_of_pos (one_div_pos.mpr (hσ v))
  exact hv_pos.trans_le (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ v))

/-- Every nonzero entry of `(arcWeightHypergraph D b σ).normAdjMatrix` lies on an edge of the
moral graph `D.moralGraph`. -/
theorem arcWeightHypergraph_normAdjMatrix_support {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (b : {uv : V × V // D.Adj uv.1 uv.2} → ℝ) (σ : V → ℝ) {u v : V}
    (h : (arcWeightHypergraph D b σ).normAdjMatrix u v ≠ 0) :
    D.moralGraph.Adj u v := by
  have huv : u ≠ v := fun heq ↦ h (heq ▸ (arcWeightHypergraph D b σ).normAdjMatrix_diag u)
  have hsum : ∑ k : V, (arcWeightHypergraph D b σ).weight u k *
      (arcWeightHypergraph D b σ).weight v k ≠ 0 := fun h0 ↦
    h (((arcWeightHypergraph D b σ).normAdjMatrix_eq_zero_iff_of_ne huv).mpr h0)
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  exact moralGraph_adj_iff_exists_mem_insert_inNeighborSet.mpr
    ⟨huv, k, mem_insert_inNeighborSet_of_weight_ne_zero (left_ne_zero_of_mul hk),
      mem_insert_inNeighborSet_of_weight_ne_zero (right_ne_zero_of_mul hk)⟩

end ArcWeightHypergraphBasic

/-! ### 2. Almost-Sure Genericity of Assumptions 1 and 2 -/

section ProbabilisticGenericity

private lemma pow_diag_eq_zero_of_odd_of_isBipartite_support {V : Type*} [Fintype V]
    [DecidableEq V] {C : Matrix V V ℝ} {G : SimpleGraph V} (hbip : G.IsBipartite)
    (hsupp : ∀ u v, C u v ≠ 0 → G.Adj u v) {s : ℕ} (hs : Odd s) (v : V) :
    (C ^ s) v v = 0 := by
  have hdiag : ∀ w, C w w = 0 := fun w ↦
    Classical.not_not.mp fun hc ↦ G.loopless.irrefl w (hsupp w w hc)
  obtain ⟨d, hd, hsim⟩ :=
    exists_sign_diagonal_similarity_of_isBipartite_support hbip hdiag fun u w _ ↦ hsupp u w
  let D_mat : Matrix V V ℝ := Matrix.diagonal d
  have hDD : D_mat * D_mat = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext w; rcases hd w with hw | hw <;> simp [hw]
  have hinv : D_mat⁻¹ = D_mat := Matrix.inv_eq_right_inv hDD
  have hconj : D_mat * C * D_mat = -C := by simpa only [D_mat, hinv] using hsim.symm
  have hpow : ∀ n : ℕ, D_mat * C ^ n * D_mat = (-C) ^ n := fun n ↦ by
    induction n with
    | zero => simp [hDD]
    | succ n ih =>
      calc D_mat * C ^ (n + 1) * D_mat
          = (D_mat * C ^ n * D_mat) * (D_mat * C * D_mat) := by
            rw [pow_succ]; simp only [Matrix.mul_assoc]; congr 2
            rw [← Matrix.mul_assoc D_mat D_mat, hDD, Matrix.one_mul]
        _ = (-C) ^ (n + 1) := by rw [ih, hconj, ← pow_succ]
  have h_entry := congrFun (congrFun (hpow s) v) v
  rw [hs.neg_pow, Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at h_entry
  have hdv_sq : d v * d v = 1 := by rcases hd v with hv | hv <;> simp [hv]
  have h_lhs : d v * (C ^ s) v v * d v = (C ^ s) v v := by
    calc d v * (C ^ s) v v * d v = (d v * d v) * (C ^ s) v v := by ring
      _ = (C ^ s) v v := by rw [hdv_sq, one_mul]
  linarith

private lemma ae_of_indepFun_pi_null {V : Type*} [Finite V] {D : Digraph V}
    {Ω_param : Type*} [MeasurableSpace Ω_param] (ℙ_param : Measure Ω_param)
    [IsProbabilityMeasure ℙ_param]
    {β : {uv : V × V // D.Adj uv.1 uv.2} → Ω_param → ℝ}
    (hβ_indep : iIndepFun β ℙ_param) (hβ_meas : ∀ e, AEMeasurable (β e) ℙ_param)
    {σ : Ω_param → V → ℝ} (hσ_meas : AEMeasurable σ ℙ_param)
    (hindep : IndepFun (fun ω e ↦ β e ω) σ ℙ_param)
    (hσ_pos : ∀ᵐ ω ∂ℙ_param, ∀ v, 0 < σ ω v)
    {Good : ({uv : V × V // D.Adj uv.1 uv.2} → ℝ) → (V → ℝ) → Prop}
    (hGood_meas : MeasurableSet
      {p : ({uv : V × V // D.Adj uv.1 uv.2} → ℝ) × (V → ℝ) | Good p.1 p.2})
    (hGood_pi : ∀ [Fintype {uv : V × V // D.Adj uv.1 uv.2}] (s : V → ℝ),
      (∀ v, 0 < s v) → Measure.pi (fun e ↦ ℙ_param.map (β e)) {b | ¬ Good b s} = 0) :
    ∀ᵐ ω ∂ℙ_param, Good (fun e ↦ β e ω) (σ ω) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let B : Ω_param → {uv : V × V // D.Adj uv.1 uv.2} → ℝ := fun ω e ↦ β e ω
  have hB_meas : AEMeasurable B ℙ_param := aemeasurable_pi_iff.mpr hβ_meas
  have hmap_B : ℙ_param.map B = Measure.pi (fun e ↦ ℙ_param.map (β e)) :=
    hβ_indep.map_fun_eq_pi_map hβ_meas
  have hmap_prod : ℙ_param.map (fun ω ↦ (B ω, σ ω)) = (ℙ_param.map B).prod (ℙ_param.map σ) :=
    hindep.map_prod_eq_prod_map_map hB_meas hσ_meas
  let PosSet : Set (V → ℝ) := ⋂ v : V, {s : V → ℝ | 0 < s v}
  have hPos_meas : MeasurableSet PosSet :=
    MeasurableSet.iInter fun v ↦ measurableSet_lt measurable_const (measurable_pi_apply v)
  let Bad : Set (({uv : V × V // D.Adj uv.1 uv.2} → ℝ) × (V → ℝ)) :=
    (Prod.snd ⁻¹' PosSet) ∩ {p | Good p.1 p.2}ᶜ
  have hBad_meas : MeasurableSet Bad := (hPos_meas.preimage measurable_snd).inter hGood_meas.compl
  have hBad_zero : ℙ_param ((fun ω ↦ (B ω, σ ω)) ⁻¹' Bad) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable (hB_meas.prodMk hσ_meas) hBad_meas, hmap_prod,
      Measure.prod_apply_symm hBad_meas]
    have hslice : ∀ s : V → ℝ, (ℙ_param.map B) ((fun b ↦ (b, s)) ⁻¹' Bad) = 0 := fun s ↦ by
      by_cases hs : ∀ v, 0 < s v
      · have hs_mem : s ∈ PosSet := Set.mem_iInter.mpr hs
        have hpre : (fun b ↦ (b, s)) ⁻¹' Bad = {b | ¬ Good b s} := by ext b; simp [Bad, hs_mem]
        rw [hpre, hmap_B]; exact hGood_pi s hs
      · have hs_nmem : s ∉ PosSet := fun hm ↦ hs (Set.mem_iInter.mp hm)
        have hpre : (fun b ↦ (b, s)) ⁻¹' Bad = ∅ := by ext b; simp [Bad, hs_nmem]
        rw [hpre, measure_empty]
    simp [hslice]
  have hae_not_bad : ∀ᵐ ω ∂ℙ_param, (B ω, σ ω) ∉ Bad := by
    rw [ae_iff]; convert hBad_zero using 2; ext ω; simp
  filter_upwards [hσ_pos, hae_not_bad] with ω hpos hnb
  by_contra hng; exact hnb ⟨Set.mem_iInter.mpr hpos, hng⟩

private lemma measurable_arcWeightHypergraph_weight {V : Type*} (D : Digraph V) (i k : V) :
    Measurable fun p : ({uv : V × V // D.Adj uv.1 uv.2} → ℝ) × (V → ℝ) ↦
      (arcWeightHypergraph D p.1 p.2).weight i k := by
  by_cases hik : i = k
  · subst hik; simp only [arcWeightHypergraph_weight_self]
    exact measurable_const.div ((measurable_pi_apply i).comp measurable_snd)
  · by_cases hadj : D.Adj i k
    · simp only [arcWeightHypergraph_weight_of_ne_of_adj _ _ hik hadj]
      exact (((measurable_pi_apply
        (⟨(i, k), hadj⟩ : {uv : V × V // D.Adj uv.1 uv.2})).comp measurable_fst).neg).div
        ((measurable_pi_apply k).comp measurable_snd)
    · simp only [arcWeightHypergraph_weight_of_ne_of_not_adj _ _ hik hadj]
      exact measurable_const

private lemma measurable_arcWeightHypergraph_normAdjMatrix_pow {V : Type*} [Fintype V]
    [DecidableEq V] (D : Digraph V) (n : ℕ) (i j : V) :
    Measurable fun p : ({uv : V × V // D.Adj uv.1 uv.2} → ℝ) × (V → ℝ) ↦
      ((arcWeightHypergraph D p.1 p.2).normAdjMatrix ^ n) i j := by
  have hmag : ∀ v : V, Measurable fun p : ({uv : V × V // D.Adj uv.1 uv.2} → ℝ) × (V → ℝ) ↦
      (arcWeightHypergraph D p.1 p.2).mag v := fun v ↦ by
    simp only [IncidenceWeightedHypergraph.mag_def]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_arcWeightHypergraph_weight D v k).pow_const 2
  have hinv : ∀ v : V, Measurable fun p : ({uv : V × V // D.Adj uv.1 uv.2} → ℝ) × (V → ℝ) ↦
      (arcWeightHypergraph D p.1 p.2).invSqrtMag v := fun v ↦ by
    simp only [IncidenceWeightedHypergraph.invSqrtMag_def]
    exact Measurable.ite (measurableSet_eq_fun (hmag v) measurable_const) measurable_const
      ((Real.continuous_sqrt.measurable.comp (hmag v)).inv)
  have hadj : ∀ u w : V, Measurable fun p : ({uv : V × V // D.Adj uv.1 uv.2} → ℝ) × (V → ℝ) ↦
      (arcWeightHypergraph D p.1 p.2).adjMatrix u w := fun u w ↦ by
    by_cases huw : u = w
    · subst huw; simp only [IncidenceWeightedHypergraph.adjMatrix_diag]; exact measurable_const
    · simp only [IncidenceWeightedHypergraph.adjMatrix_apply_of_ne _ huw]
      exact (Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_arcWeightHypergraph_weight D u k).mul
          (measurable_arcWeightHypergraph_weight D w k)).neg
  have hnorm : ∀ u w : V, Measurable fun p : ({uv : V × V // D.Adj uv.1 uv.2} → ℝ) × (V → ℝ) ↦
      (arcWeightHypergraph D p.1 p.2).normAdjMatrix u w := fun u w ↦ by
    simp only [IncidenceWeightedHypergraph.normAdjMatrix_apply]
    exact ((hinv u).mul (hadj u w)).mul (hinv w)
  induction n generalizing i j with
  | zero => simp only [pow_zero]; exact measurable_const
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦ (ih i k).mul (hnorm k j)

private def arcWeightPoly {V : Type*} (D : Digraph V) (s : V → ℝ) (u k : V) :
    MvPolynomial {uv : V × V // D.Adj uv.1 uv.2} ℝ :=
  @ite _ (u = k) (Classical.propDecidable _) (MvPolynomial.C (1 / s k))
    (@dite _ (D.Adj u k) (Classical.propDecidable _)
      (fun h ↦ MvPolynomial.C (-1 / s k) * MvPolynomial.X ⟨(u, k), h⟩) (fun _ ↦ 0))

private lemma eval_arcWeightPoly {V : Type*} (D : Digraph V) (s : V → ℝ)
    (b : {uv : V × V // D.Adj uv.1 uv.2} → ℝ) (u k : V) :
    MvPolynomial.eval b (arcWeightPoly D s u k) = (arcWeightHypergraph D b s).weight u k := by
  by_cases huk : u = k
  · subst huk; simp [arcWeightPoly, arcWeightHypergraph_weight_self]
  · by_cases hadj : D.Adj u k
    · simp [arcWeightPoly, huk, hadj, arcWeightHypergraph_weight_of_ne_of_adj,
        div_eq_mul_inv, mul_comm]
    · simp [arcWeightPoly, huk, hadj, arcWeightHypergraph_weight_of_ne_of_not_adj]

private lemma sum_weight_mul_ne_zero_of_adj {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsAcyclic) {s : V → ℝ} (hs : ∀ v, 0 < s v) {u v : V} (hadj : D.Adj u v) :
    ∃ b0 : {uv : V × V // D.Adj uv.1 uv.2} → ℝ,
      ∑ k : V, (arcWeightHypergraph D b0 s).weight u k *
        (arcWeightHypergraph D b0 s).weight v k ≠ 0 := by
  classical
  have huv : u ≠ v := hD.isLoopless.ne_of_adj hadj
  have hnot_vu : ¬ D.Adj v u := hD.isOriented hadj
  let b0 : {uv : V × V // D.Adj uv.1 uv.2} → ℝ := fun e ↦ if e = ⟨(u, v), hadj⟩ then 1 else 0
  refine ⟨b0, ?_⟩
  have hsum : ∑ k : V, (arcWeightHypergraph D b0 s).weight u k *
      (arcWeightHypergraph D b0 s).weight v k = -1 / (s v) ^ 2 := by
    rw [Finset.sum_eq_single v]
    · rw [arcWeightHypergraph_weight_self, arcWeightHypergraph_weight_of_ne_of_adj b0 s huv hadj]
      simp [b0, sq]; ring
    · intro k _ hkv
      by_cases hku : k = u
      · subst hku
        rw [arcWeightHypergraph_weight_of_ne_of_not_adj b0 s (Ne.symm huv) hnot_vu, mul_zero]
      · by_cases hadj_uk : D.Adj u k
        · have hne_arc : (⟨(u, k), hadj_uk⟩ : {uv : V × V // D.Adj uv.1 uv.2}) ≠ ⟨(u, v), hadj⟩ :=
            fun he ↦ hkv (congrArg (fun x ↦ x.1.2) he)
          rw [arcWeightHypergraph_weight_of_ne_of_adj b0 s (Ne.symm hku) hadj_uk]
          simp [b0, hne_arc]
        · rw [arcWeightHypergraph_weight_of_ne_of_not_adj b0 s (Ne.symm hku) hadj_uk, zero_mul]
    · intro hv_u; exact absurd (Finset.mem_univ v) hv_u
  rw [hsum]; exact div_ne_zero (by norm_num) (sq_pos_of_pos (hs v)).ne'

/-- **Nonzero arc weights almost surely**: if each arc weight `β e` has an atomless law
(`NullSingletonClass (ℙ_param.map (β e))`), then almost surely every arc weight is nonzero. -/
theorem ae_forall_arcWeight_ne_zero {V : Type*} [Finite V] {D : Digraph V}
    {Ω_param : Type*} [MeasurableSpace Ω_param] (ℙ_param : Measure Ω_param)
    {β : {uv : V × V // D.Adj uv.1 uv.2} → Ω_param → ℝ}
    (hβ_meas : ∀ e, AEMeasurable (β e) ℙ_param)
    [∀ e, NullSingletonClass (ℙ_param.map (β e))] :
    ∀ᵐ ω ∂ℙ_param, ∀ e, β e ω ≠ 0 := by
  classical
  rw [ae_all_iff]; intro e; rw [ae_iff]
  have hpre : {ω : Ω_param | ¬ β e ω ≠ 0} = β e ⁻¹' {(0 : ℝ)} := by ext ω; simp
  rw [hpre, ← Measure.map_apply_of_aemeasurable (hβ_meas e) (measurableSet_singleton 0),
    measure_singleton]

/-- **Assumption 1 almost surely (`Appendix B.1`, )**: for an acyclic
digraph `D` with mutually independent atomless arc weights `β` and independent strictly positive
error standard deviations `σ`, Assumption 1 holds almost surely on
`arcWeightHypergraph D (β · ω) (σ ω)`. -/
theorem ae_assumption_one_arcWeightHypergraph {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsAcyclic) {Ω_param : Type*} [MeasurableSpace Ω_param] (ℙ_param : Measure Ω_param)
    [IsProbabilityMeasure ℙ_param]
    {β : {uv : V × V // D.Adj uv.1 uv.2} → Ω_param → ℝ}
    (hβ_indep : iIndepFun β ℙ_param) (hβ_meas : ∀ e, AEMeasurable (β e) ℙ_param)
    [∀ e, NullSingletonClass (ℙ_param.map (β e))]
    {σ : Ω_param → V → ℝ} (hσ_meas : AEMeasurable σ ℙ_param)
    (hindep : IndepFun (fun ω e ↦ β e ω) σ ℙ_param)
    (hσ_pos : ∀ᵐ ω ∂ℙ_param, ∀ v, 0 < σ ω v) :
    ∀ᵐ ω ∂ℙ_param, ∀ i j : V, i ≠ j →
      (∑ k : V, (arcWeightHypergraph D (β · ω) (σ ω)).weight i k *
        (arcWeightHypergraph D (β · ω) (σ ω)).weight j k = 0) →
      ∀ k : V, (arcWeightHypergraph D (β · ω) (σ ω)).weight i k *
        (arcWeightHypergraph D (β · ω) (σ ω)).weight j k = 0 := by
  classical
  let Good : ({uv : V × V // D.Adj uv.1 uv.2} → ℝ) → (V → ℝ) → Prop := fun b s ↦
    ∀ i j : V, i ≠ j →
      (∑ k : V, (arcWeightHypergraph D b s).weight i k *
        (arcWeightHypergraph D b s).weight j k = 0) →
      ∀ k : V, (arcWeightHypergraph D b s).weight i k *
        (arcWeightHypergraph D b s).weight j k = 0
  have hGood_meas :
      MeasurableSet {p : ({uv : V × V // D.Adj uv.1 uv.2} → ℝ) × (V → ℝ) | Good p.1 p.2} := by
    have heq_set : {p : ({uv : V × V // D.Adj uv.1 uv.2} → ℝ) × (V → ℝ) | Good p.1 p.2} =
        ⋂ i : V, ⋂ j : V,
          {p | ¬ i ≠ j} ∪
          {p | ∑ k : V, (arcWeightHypergraph D p.1 p.2).weight i k *
            (arcWeightHypergraph D p.1 p.2).weight j k = 0}ᶜ ∪
          ⋂ k : V, {p | (arcWeightHypergraph D p.1 p.2).weight i k *
            (arcWeightHypergraph D p.1 p.2).weight j k = 0} := by
      ext p; simp [Good, imp_iff_not_or, or_assoc]
    rw [heq_set]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    refine ((MeasurableSet.const _).union ?_).union (MeasurableSet.iInter fun k ↦ ?_)
    · exact (measurableSet_eq_fun (Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_arcWeightHypergraph_weight D i k).mul
          (measurable_arcWeightHypergraph_weight D j k)) measurable_const).compl
    · exact measurableSet_eq_fun
        ((measurable_arcWeightHypergraph_weight D i k).mul
          (measurable_arcWeightHypergraph_weight D j k)) measurable_const
  refine ae_of_indepFun_pi_null ℙ_param hβ_indep hβ_meas hσ_meas hindep hσ_pos hGood_meas ?_
  intro _ s hs
  let Ppoly : V → V → MvPolynomial {uv : V × V // D.Adj uv.1 uv.2} ℝ := fun i j ↦
    ∑ k : V, arcWeightPoly D s i k * arcWeightPoly D s j k
  have heval_P : ∀ (b : {uv : V × V // D.Adj uv.1 uv.2} → ℝ) (i j : V),
      MvPolynomial.eval b (Ppoly i j) =
        ∑ k : V, (arcWeightHypergraph D b s).weight i k *
          (arcWeightHypergraph D b s).weight j k := fun b i j ↦ by
    dsimp only [Ppoly]; rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_mul, eval_arcWeightPoly, eval_arcWeightPoly]
  have hpair_null : ∀ i j : V,
      Measure.pi (fun e ↦ ℙ_param.map (β e))
        {b | i ≠ j ∧
          (∑ k : V, (arcWeightHypergraph D b s).weight i k *
            (arcWeightHypergraph D b s).weight j k = 0) ∧
          ¬ ∀ k : V, (arcWeightHypergraph D b s).weight i k *
            (arcWeightHypergraph D b s).weight j k = 0} = 0 := by
    intro i j
    by_cases hij : i = j
    · have hempty : {b : {uv : V × V // D.Adj uv.1 uv.2} → ℝ | i ≠ j ∧
          (∑ k : V, (arcWeightHypergraph D b s).weight i k *
            (arcWeightHypergraph D b s).weight j k = 0) ∧
          ¬ ∀ k : V, (arcWeightHypergraph D b s).weight i k *
            (arcWeightHypergraph D b s).weight j k = 0} = ∅ := by ext b; simp [hij]
      rw [hempty, measure_empty]
    by_cases hmoral : D.moralGraph.Adj i j
    · have hex_b0 : ∃ b0, MvPolynomial.eval b0 (Ppoly i j) ≠ 0 := by
        simp_rw [heval_P]
        by_cases hadj_ij : D.Adj i j
        · exact sum_weight_mul_ne_zero_of_adj hD hs hadj_ij
        by_cases hadj_ji : D.Adj j i
        · obtain ⟨b0, hb0⟩ := sum_weight_mul_ne_zero_of_adj hD hs hadj_ji
          exact ⟨b0, by simpa only [mul_comm] using hb0⟩
        rcases (D.moralGraph_adj i j).mp hmoral with ⟨_, h1 | h2 | ⟨c, hic, hjc⟩⟩
        · exact absurd h1 hadj_ij
        · exact absurd h2 hadj_ji
        · let b0 : {uv : V × V // D.Adj uv.1 uv.2} → ℝ :=
            fun e ↦ if e = ⟨(i, c), hic⟩ ∨ e = ⟨(j, c), hjc⟩ then 1 else 0
          refine ⟨b0, ?_⟩
          have hic_ne : i ≠ c := hD.isLoopless.ne_of_adj hic
          have hjc_ne : j ≠ c := hD.isLoopless.ne_of_adj hjc
          have hsum_eq : ∑ k : V, (arcWeightHypergraph D b0 s).weight i k *
              (arcWeightHypergraph D b0 s).weight j k = 1 / (s c) ^ 2 := by
            rw [Finset.sum_eq_single c]
            · rw [arcWeightHypergraph_weight_of_ne_of_adj b0 s hic_ne hic,
                arcWeightHypergraph_weight_of_ne_of_adj b0 s hjc_ne hjc]
              simp [b0, sq]; ring
            · intro k _ hkc
              by_cases hki : k = i
              · subst hki
                rw [arcWeightHypergraph_weight_of_ne_of_not_adj b0 s (Ne.symm hij) hadj_ji,
                  mul_zero]
              · by_cases hadj_ik : D.Adj i k
                · have hne1 : (⟨(i, k), hadj_ik⟩ : {uv : V × V // D.Adj uv.1 uv.2}) ≠
                      ⟨(i, c), hic⟩ := fun he ↦ hkc (congrArg (fun x ↦ x.1.2) he)
                  have hne2 : (⟨(i, k), hadj_ik⟩ : {uv : V × V // D.Adj uv.1 uv.2}) ≠
                      ⟨(j, c), hjc⟩ := fun he ↦ hkc (congrArg (fun x ↦ x.1.2) he)
                  rw [arcWeightHypergraph_weight_of_ne_of_adj b0 s (Ne.symm hki) hadj_ik]
                  simp [b0, hne1, hne2]
                · rw [arcWeightHypergraph_weight_of_ne_of_not_adj b0 s (Ne.symm hki) hadj_ik,
                    zero_mul]
            · intro hc_u; exact absurd (Finset.mem_univ c) hc_u
          rw [hsum_eq]; exact div_ne_zero (by norm_num) (sq_pos_of_pos (hs c)).ne'
      have hP_ne : Ppoly i j ≠ 0 := by
        obtain ⟨b0, hb0⟩ := hex_b0; exact fun hP0 ↦ hb0 (by rw [hP0, map_zero])
      refine measure_mono_null (fun b hb ↦ ?_)
        (MvPolynomial.measure_pi_setOfPred_eval_eq_zero _ _ hP_ne)
      change MvPolynomial.eval b (Ppoly i j) = 0
      rw [heval_P]; exact hb.2.1
    · have hempty : {b : {uv : V × V // D.Adj uv.1 uv.2} → ℝ | i ≠ j ∧
          (∑ k : V, (arcWeightHypergraph D b s).weight i k *
            (arcWeightHypergraph D b s).weight j k = 0) ∧
          ¬ ∀ k : V, (arcWeightHypergraph D b s).weight i k *
            (arcWeightHypergraph D b s).weight j k = 0} = ∅ := by
        ext b; simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, _, hnot_all⟩; apply hnot_all; intro k; by_contra hmul_ne
        exact hmoral (moralGraph_adj_iff_exists_mem_insert_inNeighborSet.mpr
          ⟨hij, k, mem_insert_inNeighborSet_of_weight_ne_zero (left_ne_zero_of_mul hmul_ne),
            mem_insert_inNeighborSet_of_weight_ne_zero (right_ne_zero_of_mul hmul_ne)⟩)
      rw [hempty, measure_empty]
  have hsub : {b | ¬ Good b s} ⊆
      ⋃ i : V, ⋃ j : V, {b | i ≠ j ∧
        (∑ k : V, (arcWeightHypergraph D b s).weight i k *
          (arcWeightHypergraph D b s).weight j k = 0) ∧
        ¬ ∀ k : V, (arcWeightHypergraph D b s).weight i k *
          (arcWeightHypergraph D b s).weight j k = 0} := by
    intro b hb; have hb' : ¬ Good b s := hb
    simp only [Good, not_forall] at hb'; obtain ⟨i, j, hij, hsum, hk⟩ := hb'
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hij, hsum, not_forall.mpr hk⟩⟩
  exact measure_mono_null hsub
    (measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ hpair_null i j)

/-- Deterministic-`σ` specialization of `ae_assumption_one_arcWeightHypergraph`. -/
theorem ae_assumption_one_arcWeightHypergraph_const {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsAcyclic) {Ω_param : Type*} [MeasurableSpace Ω_param]
    (ℙ_param : Measure Ω_param) [IsProbabilityMeasure ℙ_param]
    {β : {uv : V × V // D.Adj uv.1 uv.2} → Ω_param → ℝ}
    (hβ_indep : iIndepFun β ℙ_param) (hβ_meas : ∀ e, AEMeasurable (β e) ℙ_param)
    [∀ e, NullSingletonClass (ℙ_param.map (β e))]
    {σ : V → ℝ} (hσ : ∀ v, 0 < σ v) :
    ∀ᵐ ω ∂ℙ_param, ∀ i j : V, i ≠ j →
      (∑ k : V, (arcWeightHypergraph D (β · ω) σ).weight i k *
        (arcWeightHypergraph D (β · ω) σ).weight j k = 0) →
      ∀ k : V, (arcWeightHypergraph D (β · ω) σ).weight i k *
        (arcWeightHypergraph D (β · ω) σ).weight j k = 0 :=
  ae_assumption_one_arcWeightHypergraph hD ℙ_param hβ_indep hβ_meas aemeasurable_const
    (indepFun_const_right _ σ) (Filter.Eventually.of_forall fun _ ↦ hσ)

private lemma normAdjMatrix_pow_trace_eq_inv_mag_mul_adj_pow_trace {V E : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] {G : IncidenceWeightedHypergraph V E}
    (hpos : ∀ v, 0 < G.mag v) {s : ℕ} (hs1 : 1 ≤ s) :
    (G.normAdjMatrix ^ s).trace =
      ((Matrix.diagonal (fun v ↦ (G.mag v)⁻¹) * G.adjMatrix) ^ s).trace := by
  let D_sq := G.invSqrtMagMatrix
  let M_inv : Matrix V V ℝ := Matrix.diagonal fun v ↦ (G.mag v)⁻¹
  have hD_sq : D_sq * D_sq = M_inv := by
    dsimp only [D_sq, M_inv]
    rw [IncidenceWeightedHypergraph.invSqrtMagMatrix_def, Matrix.diagonal_mul_diagonal]
    congr 1; ext v
    rw [G.invSqrtMag_of_pos (hpos v), ← mul_inv, ← sq, Real.sq_sqrt (hpos v).le]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs1
  have hpow1 : ∀ n : ℕ, G.normAdjMatrix ^ (n + 1) =
      D_sq * (G.adjMatrix * M_inv) ^ n * G.adjMatrix * D_sq := fun n ↦ by
    induction n with
    | zero => simp [D_sq, IncidenceWeightedHypergraph.normAdjMatrix_def]
    | succ n ih =>
      calc G.normAdjMatrix ^ (n + 2)
          = (D_sq * (G.adjMatrix * M_inv) ^ n * G.adjMatrix * D_sq) *
              (D_sq * G.adjMatrix * D_sq) := by
            rw [pow_succ, ih, ← IncidenceWeightedHypergraph.normAdjMatrix_def]
        _ = D_sq * ((G.adjMatrix * M_inv) ^ n * (G.adjMatrix * (D_sq * D_sq))) *
              G.adjMatrix * D_sq := by simp only [Matrix.mul_assoc]
        _ = D_sq * (G.adjMatrix * M_inv) ^ (n + 1) * G.adjMatrix * D_sq := by
            rw [hD_sq, ← pow_succ]
  have hpow2 : ∀ n : ℕ, M_inv * (G.adjMatrix * M_inv) ^ n * G.adjMatrix =
      (M_inv * G.adjMatrix) ^ (n + 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      calc M_inv * (G.adjMatrix * M_inv) ^ (n + 1) * G.adjMatrix
          = (M_inv * (G.adjMatrix * M_inv) ^ n * G.adjMatrix) * (M_inv * G.adjMatrix) := by
            rw [pow_succ]; simp only [Matrix.mul_assoc]
        _ = (M_inv * G.adjMatrix) ^ (n + 2) := by rw [ih, ← pow_succ]
  have hmul : D_sq * (D_sq * (G.adjMatrix * M_inv) ^ m * G.adjMatrix) =
      M_inv * (G.adjMatrix * M_inv) ^ m * G.adjMatrix := by
    simp only [← Matrix.mul_assoc, hD_sq]
  rw [hpow1 m, Matrix.trace_mul_comm, hmul, hpow2 m]

private lemma prod_mag_pow_mul_normAdjMatrix_pow_trace {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] {G : IncidenceWeightedHypergraph V E} (hpos : ∀ v, 0 < G.mag v)
    {s : ℕ} (hs1 : 1 ≤ s) :
    (∏ w : V, G.mag w) ^ s * (G.normAdjMatrix ^ s).trace =
      ((Matrix.diagonal (fun u ↦ ∏ w ∈ Finset.univ.erase u, G.mag w) * G.adjMatrix) ^ s).trace := by
  rw [normAdjMatrix_pow_trace_eq_inv_mag_mul_adj_pow_trace hpos hs1]
  have hdiag_smul : (∏ w : V, G.mag w) • Matrix.diagonal (fun v ↦ (G.mag v)⁻¹) =
      Matrix.diagonal fun u ↦ ∏ w ∈ Finset.univ.erase u, G.mag w := by
    ext u v; by_cases huv : u = v
    · subst huv; simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      rw [← Finset.mul_prod_erase Finset.univ G.mag (Finset.mem_univ u),
        mul_comm (G.mag u), mul_assoc, mul_inv_cancel₀ (hpos u).ne', mul_one]
    · simp [huv]
  rw [← hdiag_smul, Matrix.smul_mul, smul_pow, Matrix.trace_smul, smul_eq_mul]

private def vStructMatR : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -1 / 10, 3 / 10], ![-1 / 10, 0, 3 / 10], ![1 / 3, 1 / 3, 0]]

private lemma conj_pow_trace_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A P Pinv : Matrix n n ℝ} (hinv : Pinv * P = 1) {s : ℕ} (hs1 : 1 ≤ s) :
    ((P * A * Pinv) ^ s).trace = (A ^ s).trace := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs1
  have hpow : ∀ k : ℕ, (P * A * Pinv) ^ (k + 1) = P * A ^ (k + 1) * Pinv := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc (P * A * Pinv) ^ (k + 2)
          = (P * A ^ (k + 1) * Pinv) * (P * A * Pinv) := by rw [pow_succ, ih]
        _ = P * (A ^ (k + 1) * ((Pinv * P) * A)) * Pinv := by simp only [Matrix.mul_assoc]
        _ = P * A ^ (k + 2) * Pinv := by rw [hinv, Matrix.one_mul, ← pow_succ, Matrix.mul_assoc]
  rw [hpow m, Matrix.trace_mul_comm, ← Matrix.mul_assoc Pinv P, hinv, Matrix.one_mul]

private lemma vStructMatR_pow_trace_neg_of_odd {s : ℕ} (hs_odd : Odd s) (hs3 : 3 ≤ s) :
    (vStructMatR ^ s).trace < 0 := by
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 3, 3], ![-1, 3, 3], ![0, 5, -4]]
  let Pinv : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1 / 2, -1 / 2, 0], ![2 / 27, 2 / 27, 1 / 9], ![5 / 54, 5 / 54, -1 / 9]]
  let d : Fin 3 → ℝ := ![1 / 10, 2 / 5, -1 / 2]
  have hPinvP : Pinv * P = 1 := by
    ext a b; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;> norm_num [P, Pinv]
  have hconj : vStructMatR = P * Matrix.diagonal d * Pinv := by
    ext a b; rw [Matrix.mul_apply, Fin.sum_univ_three]; simp only [Matrix.mul_diagonal]
    fin_cases a <;> fin_cases b <;> norm_num [vStructMatR, P, Pinv, d]
  have hs1 : 1 ≤ s := by omega
  have htr : (vStructMatR ^ s).trace =
      (1 / 10 : ℝ) ^ s + (2 / 5 : ℝ) ^ s + (-1 / 2 : ℝ) ^ s := by
    rw [hconj, conj_pow_trace_eq hPinvP hs1, Matrix.diagonal_pow, Matrix.trace_diagonal,
      Fin.sum_univ_three]
    simp [d]
  rw [htr]
  have hneg_half : (-1 / 2 : ℝ) ^ s = -(1 / 2 : ℝ) ^ s := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, hs_odd.neg_pow]
  have h10 : (1 / 10 : ℝ) ^ s ≤ (1 / 125 : ℝ) * (1 / 2 : ℝ) ^ s := by
    calc (1 / 10 : ℝ) ^ s
        = (1 / 5 : ℝ) ^ s * (1 / 2 : ℝ) ^ s := by rw [← mul_pow]; norm_num
      _ ≤ (1 / 5 : ℝ) ^ 3 * (1 / 2 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hs3)
            (pow_nonneg (by norm_num) _)
      _ = (1 / 125 : ℝ) * (1 / 2 : ℝ) ^ s := by norm_num
  have h25 : (2 / 5 : ℝ) ^ s ≤ (64 / 125 : ℝ) * (1 / 2 : ℝ) ^ s := by
    calc (2 / 5 : ℝ) ^ s
        = (4 / 5 : ℝ) ^ s * (1 / 2 : ℝ) ^ s := by rw [← mul_pow]; norm_num
      _ ≤ (4 / 5 : ℝ) ^ 3 * (1 / 2 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hs3)
            (pow_nonneg (by norm_num) _)
      _ = (64 / 125 : ℝ) * (1 / 2 : ℝ) ^ s := by norm_num
  have hpos_half : 0 < (1 / 2 : ℝ) ^ s := pow_pos (by norm_num) _
  linarith

private lemma block_support_pow_trace {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix V V ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ} (f : Fin 3 ↪ V)
    (hsub : ∀ a b : Fin 3, Q (f a) (f b) = N a b)
    (hout : ∀ x y : V, (x ∉ Set.range f ∨ y ∉ Set.range f) → Q x y = 0)
    {s : ℕ} (hs1 : 1 ≤ s) :
    (Q ^ s).trace = (N ^ s).trace := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs1
  have hind : ∀ n : ℕ,
      (∀ a b : Fin 3, (Q ^ (n + 1)) (f a) (f b) = (N ^ (n + 1)) a b) ∧
      (∀ x y : V, x ∉ Set.range f → (Q ^ (n + 1)) x y = 0) := fun n ↦ by
    induction n with
    | zero => simp only [zero_add, pow_one]; exact ⟨hsub, fun x y hx ↦ hout x y (Or.inl hx)⟩
    | succ n ih =>
      refine ⟨fun a b ↦ ?_, fun x y hx ↦ ?_⟩
      · rw [pow_succ Q (n + 1), pow_succ N (n + 1), Matrix.mul_apply, Matrix.mul_apply]
        have hsum_range : ∑ z : V, (Q ^ (n + 1)) (f a) z * Q z (f b) =
            ∑ z ∈ Finset.univ.map f, (Q ^ (n + 1)) (f a) z * Q z (f b) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
          have hz_not : z ∉ Set.range f := fun ⟨c, hc⟩ ↦
            hz (Finset.mem_map.mpr ⟨c, Finset.mem_univ c, hc⟩)
          rw [hout z (f b) (Or.inl hz_not), mul_zero]
        rw [hsum_range, Finset.sum_map]
        exact Finset.sum_congr rfl fun c _ ↦ by rw [ih.1 a c, hsub c b]
      · rw [pow_succ Q (n + 1), Matrix.mul_apply]
        exact Finset.sum_eq_zero fun z _ ↦ by rw [ih.2 x z hx, zero_mul]
  rw [Matrix.trace, Matrix.trace]; simp only [Matrix.diag_apply]
  have htr_range : ∑ x : V, (Q ^ (m + 1)) x x =
      ∑ x ∈ Finset.univ.map f, (Q ^ (m + 1)) x x := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦
      (hind m).2 x x fun ⟨c, hc⟩ ↦ hx (Finset.mem_map.mpr ⟨c, Finset.mem_univ c, hc⟩)
  rw [htr_range, Finset.sum_map]
  exact Finset.sum_congr rfl fun c _ ↦ (hind m).1 c c

private lemma exists_vStruct_normAdjMatrix_pow_trace_neg {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) (hnot_acyc : ¬ D.moralGraph.IsAcyclic)
    {s_vec : V → ℝ} (hs_pos : ∀ v, 0 < s_vec v) :
    ∃ b_star : {uv : V × V // D.Adj uv.1 uv.2} → ℝ, ∀ s : ℕ, Odd s → 3 ≤ s →
      ((arcWeightHypergraph D b_star s_vec).normAdjMatrix ^ s).trace < 0 := by
  classical
  have hnot_sub : ¬ ∀ v : V, (D.inNeighborSet v).Subsingleton := fun hsub ↦
    hnot_acyc ((moralGraph_isAcyclic_iff_inNeighborSet_subsingleton hD).mpr hsub)
  push Not at hnot_sub
  obtain ⟨v₀, u₁, h₁, u₂, h₂, hu₁₂⟩ := hnot_sub
  have hu₁v : u₁ ≠ v₀ := hD.isLoopless.ne_of_adj h₁
  have hu₂v : u₂ ≠ v₀ := hD.isLoopless.ne_of_adj h₂
  let b_star : {uv : V × V // D.Adj uv.1 uv.2} → ℝ := fun e ↦
    if e = ⟨(u₁, v₀), h₁⟩ then (1 / 3 : ℝ) * (s_vec v₀ / s_vec u₁)
    else if e = ⟨(u₂, v₀), h₂⟩ then (1 / 3 : ℝ) * (s_vec v₀ / s_vec u₂) else 0
  refine ⟨b_star, fun s hs_odd hs3 ↦ ?_⟩
  let G_star := arcWeightHypergraph D b_star s_vec
  have hsu1 : s_vec u₁ ≠ 0 := (hs_pos u₁).ne'
  have hsu2 : s_vec u₂ ≠ 0 := (hs_pos u₂).ne'
  have hsv0 : s_vec v₀ ≠ 0 := (hs_pos v₀).ne'
  have hcancel_v0 : ∀ x : ℝ, -((1 / 3 : ℝ) * (s_vec v₀ * x⁻¹)) * (s_vec v₀)⁻¹ =
      -(1 / 3 : ℝ) * x⁻¹ := fun x ↦ by
    calc -((1 / 3 : ℝ) * (s_vec v₀ * x⁻¹)) * (s_vec v₀)⁻¹
        = -(1 / 3 : ℝ) * x⁻¹ * (s_vec v₀ * (s_vec v₀)⁻¹) := by ring
      _ = -(1 / 3 : ℝ) * x⁻¹ := by rw [mul_inv_cancel₀ hsv0, mul_one]
  have hw_u1_v0 : G_star.weight u₁ v₀ = -(1 / 3 : ℝ) * (s_vec u₁)⁻¹ := by
    rw [arcWeightHypergraph_weight_of_ne_of_adj b_star s_vec hu₁v h₁]
    simp only [b_star, ↓reduceIte, div_eq_mul_inv]; exact hcancel_v0 (s_vec u₁)
  have hw_u2_v0 : G_star.weight u₂ v₀ = -(1 / 3 : ℝ) * (s_vec u₂)⁻¹ := by
    have hne_arc : (⟨(u₂, v₀), h₂⟩ : {uv : V × V // D.Adj uv.1 uv.2}) ≠ ⟨(u₁, v₀), h₁⟩ :=
      fun he ↦ hu₁₂.symm (congrArg (fun x ↦ x.1.1) he)
    rw [arcWeightHypergraph_weight_of_ne_of_adj b_star s_vec hu₂v h₂]
    simp only [b_star, hne_arc, ↓reduceIte, div_eq_mul_inv]; exact hcancel_v0 (s_vec u₂)
  have hw_other : ∀ (w k : V), w ≠ k → ¬ (w = u₁ ∧ k = v₀) → ¬ (w = u₂ ∧ k = v₀) →
      G_star.weight w k = 0 := fun w k hwk hn1 hn2 ↦ by
    by_cases hadj : D.Adj w k
    · have he1 : (⟨(w, k), hadj⟩ : {uv : V × V // D.Adj uv.1 uv.2}) ≠ ⟨(u₁, v₀), h₁⟩ := fun he ↦
        hn1 ⟨congrArg (fun x ↦ x.1.1) he, congrArg (fun x ↦ x.1.2) he⟩
      have he2 : (⟨(w, k), hadj⟩ : {uv : V × V // D.Adj uv.1 uv.2}) ≠ ⟨(u₂, v₀), h₂⟩ := fun he ↦
        hn2 ⟨congrArg (fun x ↦ x.1.1) he, congrArg (fun x ↦ x.1.2) he⟩
      rw [arcWeightHypergraph_weight_of_ne_of_adj b_star s_vec hwk hadj]; simp [b_star, he1, he2]
    · exact arcWeightHypergraph_weight_of_ne_of_not_adj b_star s_vec hwk hadj
  have hmag_parent : ∀ u : V, u ≠ v₀ → G_star.weight u v₀ = -(1 / 3 : ℝ) * (s_vec u)⁻¹ →
      (∀ k : V, k ≠ u → k ≠ v₀ → G_star.weight u k = 0) →
      (G_star.mag u)⁻¹ = (9 / 10 : ℝ) * (s_vec u) ^ 2 := fun u huv hw_uv hw_z ↦ by
    have hmag : G_star.mag u = (10 / 9 : ℝ) * ((s_vec u)⁻¹) ^ 2 := by
      rw [IncidenceWeightedHypergraph.mag_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v₀⟩)]
      have h0 : ∑ k ∈ (Finset.univ.erase u).erase v₀, G_star.weight u k ^ 2 = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [hw_z k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            (Finset.mem_erase.mp hk).1, sq, mul_zero]
      rw [h0, add_zero, arcWeightHypergraph_weight_self, hw_uv, one_div]; ring
    rw [hmag, mul_inv, inv_pow, inv_inv]; norm_num
  have hmag_u1_inv : (G_star.mag u₁)⁻¹ = (9 / 10 : ℝ) * (s_vec u₁) ^ 2 :=
    hmag_parent u₁ hu₁v hw_u1_v0 fun k hku hkv ↦
      hw_other u₁ k hku.symm (fun h ↦ hkv h.2) (fun h ↦ hu₁₂ h.1)
  have hmag_u2_inv : (G_star.mag u₂)⁻¹ = (9 / 10 : ℝ) * (s_vec u₂) ^ 2 :=
    hmag_parent u₂ hu₂v hw_u2_v0 fun k hku hkv ↦
      hw_other u₂ k hku.symm (fun h ↦ hu₁₂.symm h.1) (fun h ↦ hkv h.2)
  have hmag_v0_inv : (G_star.mag v₀)⁻¹ = (s_vec v₀) ^ 2 := by
    have hmag : G_star.mag v₀ = ((s_vec v₀)⁻¹) ^ 2 := by
      rw [IncidenceWeightedHypergraph.mag_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
      have h0 : ∑ k ∈ Finset.univ.erase v₀, G_star.weight v₀ k ^ 2 = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [hw_other v₀ k (Finset.mem_erase.mp hk).1.symm
            (fun h ↦ hu₁v h.1.symm) (fun h ↦ hu₂v h.1.symm), sq, mul_zero]
      rw [h0, add_zero, arcWeightHypergraph_weight_self, one_div]
    rw [hmag, inv_pow, inv_inv]
  have hadj_sum_v0 : ∀ x y : V, x ≠ y →
      G_star.adjMatrix x y = -(G_star.weight x v₀ * G_star.weight y v₀) := fun x y hxy ↦ by
    rw [G_star.adjMatrix_apply_of_ne hxy]; congr 1; rw [Finset.sum_eq_single v₀]
    · intro k _ hkv; by_cases hxk : x = k
      · subst hxk; rw [hw_other y x hxy.symm (fun h ↦ hkv h.2) (fun h ↦ hkv h.2), mul_zero]
      · rw [hw_other x k hxk (fun h ↦ hkv h.2) (fun h ↦ hkv h.2), zero_mul]
    · intro hv_u; exact absurd (Finset.mem_univ v₀) hv_u
  let emb : Fin 3 ↪ V := ⟨![u₁, u₂, v₀], fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd hab hu₁₂ | exact absurd hab hu₁v | exact absurd hab hu₂v |
        exact absurd hab.symm hu₁₂ | exact absurd hab.symm hu₁v | exact absurd hab.symm hu₂v⟩
  let Q_star : Matrix V V ℝ := Matrix.diagonal (fun v ↦ (G_star.mag v)⁻¹) * G_star.adjMatrix
  let sv : Fin 3 → ℝ := ![s_vec u₁, s_vec u₂, s_vec v₀]
  let S_mat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal sv
  let S_inv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun a ↦ (sv a)⁻¹
  have hS_invS : S_inv * S_mat = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext a; fin_cases a <;> simp [sv, hsu1, hsu2, hsv0]
  have hQ_out : ∀ x y : V, (x ∉ Set.range emb ∨ y ∉ Set.range emb) → Q_star x y = 0 := by
    intro x y hxy; dsimp [Q_star]; rw [Matrix.diagonal_mul]
    by_cases heq : x = y
    · subst heq; simp
    · rw [hadj_sum_v0 x y heq]
      have hw_z : ∀ z : V, z ∉ Set.range emb → G_star.weight z v₀ = 0 := fun z hz ↦
        hw_other z v₀ (fun h ↦ hz ⟨2, h.symm⟩) (fun h ↦ hz ⟨0, h.1.symm⟩)
          (fun h ↦ hz ⟨1, h.1.symm⟩)
      rcases hxy with hx | hy <;> simp [hw_z _ ‹_›]
  have hQ_sub : ∀ a b : Fin 3, Q_star (emb a) (emb b) = (S_mat * vStructMatR * S_inv) a b := by
    intro a b; dsimp [Q_star, S_mat, S_inv]
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hsq : ∀ {x : ℝ}, x ≠ 0 → x ^ 2 * x⁻¹ = x := fun hx ↦ by
      rw [sq, mul_assoc, mul_inv_cancel₀ hx, mul_one]
    fin_cases a <;> fin_cases b
    · simp [vStructMatR]
    · change (G_star.mag u₁)⁻¹ * G_star.adjMatrix u₁ u₂ = s_vec u₁ * (-1 / 10) * (s_vec u₂)⁻¹
      rw [hadj_sum_v0 u₁ u₂ hu₁₂, hmag_u1_inv, hw_u1_v0, hw_u2_v0]
      (conv_rhs => rw [← hsq hsu1]); ring
    · change (G_star.mag u₁)⁻¹ * G_star.adjMatrix u₁ v₀ = s_vec u₁ * (3 / 10) * (s_vec v₀)⁻¹
      rw [hadj_sum_v0 u₁ v₀ hu₁v, hmag_u1_inv, hw_u1_v0, arcWeightHypergraph_weight_self,
        one_div (s_vec v₀)]
      (conv_rhs => rw [← hsq hsu1]); ring
    · change (G_star.mag u₂)⁻¹ * G_star.adjMatrix u₂ u₁ = s_vec u₂ * (-1 / 10) * (s_vec u₁)⁻¹
      rw [hadj_sum_v0 u₂ u₁ hu₁₂.symm, hmag_u2_inv, hw_u1_v0, hw_u2_v0]
      (conv_rhs => rw [← hsq hsu2]); ring
    · simp [vStructMatR]
    · change (G_star.mag u₂)⁻¹ * G_star.adjMatrix u₂ v₀ = s_vec u₂ * (3 / 10) * (s_vec v₀)⁻¹
      rw [hadj_sum_v0 u₂ v₀ hu₂v, hmag_u2_inv, hw_u2_v0, arcWeightHypergraph_weight_self,
        one_div (s_vec v₀)]
      (conv_rhs => rw [← hsq hsu2]); ring
    · change (G_star.mag v₀)⁻¹ * G_star.adjMatrix v₀ u₁ = s_vec v₀ * (1 / 3) * (s_vec u₁)⁻¹
      rw [hadj_sum_v0 v₀ u₁ hu₁v.symm, hmag_v0_inv, hw_u1_v0, arcWeightHypergraph_weight_self,
        one_div (s_vec v₀)]
      (conv_rhs => rw [← hsq hsv0]); ring
    · change (G_star.mag v₀)⁻¹ * G_star.adjMatrix v₀ u₂ = s_vec v₀ * (1 / 3) * (s_vec u₂)⁻¹
      rw [hadj_sum_v0 v₀ u₂ hu₂v.symm, hmag_v0_inv, hw_u2_v0, arcWeightHypergraph_weight_self,
        one_div (s_vec v₀)]
      (conv_rhs => rw [← hsq hsv0]); ring
    · simp [vStructMatR]
  have hs1 : 1 ≤ s := by omega
  rw [normAdjMatrix_pow_trace_eq_inv_mag_mul_adj_pow_trace
    (arcWeightHypergraph_mag_pos D b_star hs_pos) hs1,
    block_support_pow_trace emb hQ_sub hQ_out hs1, conj_pow_trace_eq hS_invS hs1]
  exact vStructMatR_pow_trace_neg_of_odd hs_odd hs3

/-- **Non-forest odd-trace nonvanishing almost surely**: if `¬ D.moralGraph.IsAcyclic` for an
acyclic digraph `D`, then under mutually independent atomless arc weights `β` and independent
strictly positive error standard deviations `σ`, almost surely
`((arcWeightHypergraph D (β · ω) (σ ω)).normAdjMatrix ^ s).trace ≠ 0` for every odd `s ≥ 3`. -/
theorem ae_trace_normAdjMatrix_pow_ne_zero_of_not_moralGraph_isAcyclic
    {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V} (hD : D.IsAcyclic)
    (hnot_acyc : ¬ D.moralGraph.IsAcyclic) {Ω_param : Type*} [MeasurableSpace Ω_param]
    (ℙ_param : Measure Ω_param) [IsProbabilityMeasure ℙ_param]
    {β : {uv : V × V // D.Adj uv.1 uv.2} → Ω_param → ℝ}
    (hβ_indep : iIndepFun β ℙ_param) (hβ_meas : ∀ e, AEMeasurable (β e) ℙ_param)
    [∀ e, NullSingletonClass (ℙ_param.map (β e))] {σ : Ω_param → V → ℝ}
    (hσ_meas : AEMeasurable σ ℙ_param) (hindep : IndepFun (fun ω e ↦ β e ω) σ ℙ_param)
    (hσ_pos : ∀ᵐ ω ∂ℙ_param, ∀ v, 0 < σ ω v) :
    ∀ᵐ ω ∂ℙ_param, ∀ s : ℕ, Odd s → 3 ≤ s →
      ((arcWeightHypergraph D (β · ω) (σ ω)).normAdjMatrix ^ s).trace ≠ 0 := by
  classical
  let Good : ({uv : V × V // D.Adj uv.1 uv.2} → ℝ) → (V → ℝ) → Prop := fun b s_vec ↦
    ∀ s : ℕ, Odd s → 3 ≤ s → ((arcWeightHypergraph D b s_vec).normAdjMatrix ^ s).trace ≠ 0
  have hGood_meas :
      MeasurableSet {p : ({uv : V × V // D.Adj uv.1 uv.2} → ℝ) × (V → ℝ) | Good p.1 p.2} := by
    have heq_set : {p : ({uv : V × V // D.Adj uv.1 uv.2} → ℝ) × (V → ℝ) | Good p.1 p.2} =
        ⋂ s : ℕ, {p | ¬ (Odd s ∧ 3 ≤ s)} ∪
          {p | ((arcWeightHypergraph D p.1 p.2).normAdjMatrix ^ s).trace = 0}ᶜ := by
      ext p; simp [Good, imp_iff_not_or, or_assoc]
    rw [heq_set]
    refine MeasurableSet.iInter fun s ↦ (MeasurableSet.const _).union ?_
    exact (measurableSet_eq_fun (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_arcWeightHypergraph_normAdjMatrix_pow D s i i) measurable_const).compl
  refine ae_of_indepFun_pi_null ℙ_param hβ_indep hβ_meas hσ_meas hindep hσ_pos hGood_meas ?_
  intro _ s_vec hs_pos
  obtain ⟨b_star, hb_star⟩ := exists_vStruct_normAdjMatrix_pow_trace_neg hD hnot_acyc hs_pos
  let MagPoly : V → MvPolynomial {uv : V × V // D.Adj uv.1 uv.2} ℝ :=
    fun w ↦ ∑ k : V, arcWeightPoly D s_vec w k ^ 2
  let AdjPoly : Matrix V V (MvPolynomial {uv : V × V // D.Adj uv.1 uv.2} ℝ) := Matrix.of fun u v ↦
    if u = v then 0 else -∑ k : V, arcWeightPoly D s_vec u k * arcWeightPoly D s_vec v k
  let ScaledPoly : Matrix V V (MvPolynomial {uv : V × V // D.Adj uv.1 uv.2} ℝ) :=
    Matrix.diagonal (fun u ↦ ∏ w ∈ Finset.univ.erase u, MagPoly w) * AdjPoly
  have heval_Scaled : ∀ b : {uv : V × V // D.Adj uv.1 uv.2} → ℝ,
      ScaledPoly.map (MvPolynomial.eval b) =
        Matrix.diagonal (fun u ↦ ∏ w ∈ Finset.univ.erase u,
          (arcWeightHypergraph D b s_vec).mag w) * (arcWeightHypergraph D b s_vec).adjMatrix := by
    intro b
    have hD_map : (Matrix.diagonal fun u ↦ ∏ w ∈ Finset.univ.erase u, MagPoly w).map
        (MvPolynomial.eval b) = Matrix.diagonal fun u ↦ ∏ w ∈ Finset.univ.erase u,
          (arcWeightHypergraph D b s_vec).mag w := by
      ext u v; by_cases huv : u = v
      · subst huv; dsimp only [MagPoly]; simp only [Matrix.map_apply, Matrix.diagonal_apply_eq,
          map_prod, map_sum, map_pow, eval_arcWeightPoly, IncidenceWeightedHypergraph.mag_def]
      · simp [huv]
    have hA_map : AdjPoly.map (MvPolynomial.eval b) =
        (arcWeightHypergraph D b s_vec).adjMatrix := by
      ext u v; by_cases huv : u = v
      · subst huv; simp [AdjPoly]
      · dsimp only [AdjPoly]
        simp [huv, eval_arcWeightPoly, (arcWeightHypergraph D b s_vec).adjMatrix_apply_of_ne huv]
    simpa only [RingHom.mapMatrix_apply, hD_map, hA_map] using
      ((MvPolynomial.eval b).mapMatrix).map_mul
        (Matrix.diagonal fun u ↦ ∏ w ∈ Finset.univ.erase u, MagPoly w) AdjPoly
  have hs_null : ∀ s : ℕ, Measure.pi (fun e ↦ ℙ_param.map (β e))
      {b | Odd s ∧ 3 ≤ s ∧ ((arcWeightHypergraph D b s_vec).normAdjMatrix ^ s).trace = 0} = 0 := by
    intro s; by_cases hs_cond : Odd s ∧ 3 ≤ s
    · obtain ⟨hs_odd, hs3⟩ := hs_cond
      have hs1 : 1 ≤ s := by omega
      let Ps := (ScaledPoly ^ s).trace
      have heval_Ps : ∀ b, MvPolynomial.eval b Ps =
          (∏ w : V, (arcWeightHypergraph D b s_vec).mag w) ^ s *
            ((arcWeightHypergraph D b s_vec).normAdjMatrix ^ s).trace := fun b ↦ by
        rw [prod_mag_pow_mul_normAdjMatrix_pow_trace
          (arcWeightHypergraph_mag_pos D b hs_pos) hs1, ← heval_Scaled b]
        have hpow_map := ((MvPolynomial.eval b).mapMatrix).map_pow ScaledPoly s
        simp only [RingHom.mapMatrix_apply] at hpow_map; rw [← hpow_map]; simp [Ps, Matrix.trace]
      have hPs_ne : Ps ≠ 0 := fun hPs0 ↦ by
        have hev : MvPolynomial.eval b_star Ps = 0 := by rw [hPs0, map_zero]
        rw [heval_Ps b_star] at hev
        have hprod_pos : 0 < (∏ w : V, (arcWeightHypergraph D b_star s_vec).mag w) ^ s :=
          pow_pos (Finset.prod_pos fun w _ ↦ arcWeightHypergraph_mag_pos D b_star hs_pos w) s
        exact mul_ne_zero hprod_pos.ne' (hb_star s hs_odd hs3).ne hev
      refine measure_mono_null (fun b hb ↦ ?_)
        (MvPolynomial.measure_pi_setOfPred_eval_eq_zero _ _ hPs_ne)
      change MvPolynomial.eval b Ps = 0; rw [heval_Ps b, hb.2.2, mul_zero]
    · have hempty : {b : {uv : V × V // D.Adj uv.1 uv.2} → ℝ | Odd s ∧ 3 ≤ s ∧
          ((arcWeightHypergraph D b s_vec).normAdjMatrix ^ s).trace = 0} = ∅ := by
        ext b; simp only [Set.mem_empty_iff_false, iff_false]
        exact fun ⟨ho, h3, _⟩ ↦ hs_cond ⟨ho, h3⟩
      rw [hempty, measure_empty]
  have hsub : {b | ¬ Good b s_vec} ⊆ ⋃ s : ℕ, {b | Odd s ∧ 3 ≤ s ∧
      ((arcWeightHypergraph D b s_vec).normAdjMatrix ^ s).trace = 0} := by
    intro b hb; have hb' : ¬ Good b s_vec := hb
    simp only [Good, not_forall, Classical.not_not] at hb'; obtain ⟨s, hs_odd, hs3, htr0⟩ := hb'
    exact Set.mem_iUnion.mpr ⟨s, hs_odd, hs3, htr0⟩
  exact measure_mono_null hsub (measure_iUnion_null hs_null)

/-- Deterministic-`σ` specialization of
`ae_trace_normAdjMatrix_pow_ne_zero_of_not_moralGraph_isAcyclic`. -/
theorem ae_trace_normAdjMatrix_pow_ne_zero_of_not_moralGraph_isAcyclic_const
    {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V} (hD : D.IsAcyclic)
    (hnot_acyc : ¬ D.moralGraph.IsAcyclic) {Ω_param : Type*} [MeasurableSpace Ω_param]
    (ℙ_param : Measure Ω_param) [IsProbabilityMeasure ℙ_param]
    {β : {uv : V × V // D.Adj uv.1 uv.2} → Ω_param → ℝ}
    (hβ_indep : iIndepFun β ℙ_param) (hβ_meas : ∀ e, AEMeasurable (β e) ℙ_param)
    [∀ e, NullSingletonClass (ℙ_param.map (β e))] {σ : V → ℝ} (hσ : ∀ v, 0 < σ v) :
    ∀ᵐ ω ∂ℙ_param, ∀ s : ℕ, Odd s → 3 ≤ s →
      ((arcWeightHypergraph D (β · ω) σ).normAdjMatrix ^ s).trace ≠ 0 :=
  ae_trace_normAdjMatrix_pow_ne_zero_of_not_moralGraph_isAcyclic hD hnot_acyc ℙ_param hβ_indep
    hβ_meas aemeasurable_const (indepFun_const_right _ σ) (Filter.Eventually.of_forall fun _ ↦ hσ)

/-- **Assumption 2 almost surely (`Appendix B.1`, )**: for an acyclic
digraph `D` with mutually independent atomless arc weights `β` and independent strictly positive
error standard deviations `σ`, Assumption 2 holds almost surely: for every odd `s : ℕ`, if
`((arcWeightHypergraph D (β · ω) (σ ω)).normAdjMatrix ^ s).trace = 0`, then every diagonal entry of
`(arcWeightHypergraph D (β · ω) (σ ω)).normAdjMatrix ^ s` vanishes. -/
theorem ae_assumption_two_arcWeightHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {Ω_param : Type*} [MeasurableSpace Ω_param]
    (ℙ_param : Measure Ω_param) [IsProbabilityMeasure ℙ_param]
    {β : {uv : V × V // D.Adj uv.1 uv.2} → Ω_param → ℝ}
    (hβ_indep : iIndepFun β ℙ_param) (hβ_meas : ∀ e, AEMeasurable (β e) ℙ_param)
    [∀ e, NullSingletonClass (ℙ_param.map (β e))] {σ : Ω_param → V → ℝ}
    (hσ_meas : AEMeasurable σ ℙ_param) (hindep : IndepFun (fun ω e ↦ β e ω) σ ℙ_param)
    (hσ_pos : ∀ᵐ ω ∂ℙ_param, ∀ v, 0 < σ ω v) :
    ∀ᵐ ω ∂ℙ_param, ∀ s : ℕ, Odd s →
      ((arcWeightHypergraph D (β · ω) (σ ω)).normAdjMatrix ^ s).trace = 0 →
      ∀ i : V, ((arcWeightHypergraph D (β · ω) (σ ω)).normAdjMatrix ^ s) i i = 0 := by
  by_cases hacyc : D.moralGraph.IsAcyclic
  · filter_upwards [ae_assumption_one_arcWeightHypergraph hD ℙ_param hβ_indep hβ_meas hσ_meas
      hindep hσ_pos] with ω _ s hs _ i
    exact pow_diag_eq_zero_of_odd_of_isBipartite_support
      ((moralGraph_isAcyclic_iff_isBipartite hD).mp hacyc)
      (fun u v ↦ arcWeightHypergraph_normAdjMatrix_support D (β · ω) (σ ω)) hs i
  · filter_upwards [ae_trace_normAdjMatrix_pow_ne_zero_of_not_moralGraph_isAcyclic hD hacyc
      ℙ_param hβ_indep hβ_meas hσ_meas hindep hσ_pos] with ω htr_ne s hs htr0 i
    rcases eq_or_ne s 1 with rfl | hs_ne
    · simp
    · have hs3 : 3 ≤ s := by obtain ⟨k, rfl⟩ := hs; omega
      exact absurd htr0 (htr_ne s hs hs3)

/-- Deterministic-`σ` specialization of `ae_assumption_two_arcWeightHypergraph`. -/
theorem ae_assumption_two_arcWeightHypergraph_const {V : Type*} [Fintype V]
    [DecidableEq V] {D : Digraph V} (hD : D.IsAcyclic) {Ω_param : Type*}
    [MeasurableSpace Ω_param] (ℙ_param : Measure Ω_param) [IsProbabilityMeasure ℙ_param]
    {β : {uv : V × V // D.Adj uv.1 uv.2} → Ω_param → ℝ}
    (hβ_indep : iIndepFun β ℙ_param) (hβ_meas : ∀ e, AEMeasurable (β e) ℙ_param)
    [∀ e, NullSingletonClass (ℙ_param.map (β e))] {σ : V → ℝ} (hσ : ∀ v, 0 < σ v) :
    ∀ᵐ ω ∂ℙ_param, ∀ s : ℕ, Odd s →
      ((arcWeightHypergraph D (β · ω) σ).normAdjMatrix ^ s).trace = 0 →
      ∀ i : V, ((arcWeightHypergraph D (β · ω) σ).normAdjMatrix ^ s) i i = 0 :=
  ae_assumption_two_arcWeightHypergraph hD ℙ_param hβ_indep hβ_meas aemeasurable_const
    (indepFun_const_right _ σ) (Filter.Eventually.of_forall fun _ ↦ hσ)

end ProbabilisticGenericity

end Papers.arxiv_2210_07962

end

end
