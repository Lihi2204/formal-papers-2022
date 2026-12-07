module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Gong, Desmond J. Higham, Konstantinos
   Zygalakis, "Generative Hypergraph Models and Spectral Embedding", arXiv:2207.13895 (v2),
   https://arxiv.org/abs/2207.13895. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2207_13895.Defs

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Generative Hypergraph Models and Likelihood Equivalence

Section 5 (, , Remark 5.1) and line 784 of Gong, Higham, and
Zygalakis (`arXiv:2207.13895v2`) on `Hypergraph V`: `edgeProb`, `hypergraphLikelihood`,
`nullLogLikelihood`, `hypergraphLogLikelihood`, Theorem 5.1 and Remark 5.1,
`randomHyperedgeMeasure`, `prob_mem_randomHyperedgeMeasure`, `iIndepFun_mem_randomHyperedgeMeasure`,
`expectedHyperedgeCount`, Bernoulli edge-indicator `ProbabilityTheory.variance`, and
`card_candidateEdges_eq_sum_choose` / `card_candidateEdges_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_13895

open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-! ### 1. Range-Dependent Generative Hypergraph Edge Probability -/

section EdgeProb
variable {V α : Type*}

/-- Range-dependent hyperedge probability `f_R(x, R) = (1 + exp(γ c_{|R|} I(x, R)))⁻¹`. -/
noncomputable def edgeProb (γ : ℝ) (c : ℕ → ℝ) (I : (V → α) → Finset V → ℝ)
    (x : V → α) (R : Finset V) : ℝ :=
  (1 + Real.exp (γ * c R.card * I x R))⁻¹
/-- Unfolding lemma for `edgeProb`. -/
lemma edgeProb_def (γ : ℝ) (c : ℕ → ℝ) (I : (V → α) → Finset V → ℝ) (x : V → α) (R : Finset V) :
    edgeProb γ c I x R = (1 + Real.exp (γ * c R.card * I x R))⁻¹ := by unfold edgeProb; rfl
/-- Every hyperedge probability `edgeProb γ c I x R` is strictly positive. -/
theorem zero_lt_edgeProb (γ : ℝ) (c : ℕ → ℝ) (I : (V → α) → Finset V → ℝ)
    (x : V → α) (R : Finset V) : 0 < edgeProb γ c I x R := by
  rw [edgeProb_def]; exact inv_pos.mpr (by linarith [Real.exp_pos (γ * c R.card * I x R)])
/-- Every hyperedge probability `edgeProb γ c I x R` is non-negative. -/
lemma edgeProb_nonneg (γ : ℝ) (c : ℕ → ℝ) (I : (V → α) → Finset V → ℝ)
    (x : V → α) (R : Finset V) : 0 ≤ edgeProb γ c I x R := (zero_lt_edgeProb γ c I x R).le
/-- Every hyperedge probability `edgeProb γ c I x R` is strictly less than `1`. -/
theorem edgeProb_lt_one (γ : ℝ) (c : ℕ → ℝ) (I : (V → α) → Finset V → ℝ)
    (x : V → α) (R : Finset V) : edgeProb γ c I x R < 1 := by
  rw [edgeProb_def]; exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (γ * c R.card * I x R)])
/-- Edge probability `edgeProb γ c I x R` packaged as an element of `unitInterval`. -/
noncomputable def edgeProbUnit (γ : ℝ) (c : ℕ → ℝ) (I : (V → α) → Finset V → ℝ)
    (x : V → α) (R : Finset V) : unitInterval :=
  ⟨edgeProb γ c I x R, (zero_lt_edgeProb γ c I x R).le, (edgeProb_lt_one γ c I x R).le⟩
/-- Unfolding lemma for `edgeProbUnit`. -/
lemma edgeProbUnit_def (γ : ℝ) (c : ℕ → ℝ) (I : (V → α) → Finset V → ℝ) (x : V → α)
    (R : Finset V) : edgeProbUnit γ c I x R = ⟨edgeProb γ c I x R,
      (zero_lt_edgeProb γ c I x R).le, (edgeProb_lt_one γ c I x R).le⟩ := by
  unfold edgeProbUnit; rfl
/-- Real coercion of `edgeProbUnit γ c I x R`. -/
@[simp]
lemma coe_edgeProbUnit (γ : ℝ) (c : ℕ → ℝ) (I : (V → α) → Finset V → ℝ) (x : V → α)
    (R : Finset V) : (edgeProbUnit γ c I x R : ℝ) = edgeProb γ c I x R := by rw [edgeProbUnit_def]
/-- Complement probability `1 - f_R(x, R) = exp(z) / (1 + exp(z))`. -/
lemma one_sub_edgeProb (γ : ℝ) (c : ℕ → ℝ) (I : (V → α) → Finset V → ℝ)
    (x : V → α) (R : Finset V) : 1 - edgeProb γ c I x R =
      Real.exp (γ * c R.card * I x R) / (1 + Real.exp (γ * c R.card * I x R)) := by
  rw [edgeProb_def]
  have : 1 + Real.exp (γ * c R.card * I x R) ≠ 0 := by
    linarith [Real.exp_pos (γ * c R.card * I x R)]
  field_simp; ring
/-- When `γ ≥ 0`, `c_{|R|} ≥ 0`, and `I(x, R) ≥ 0`, the edge probability is at most `1 / 2`. -/
theorem edgeProb_le_half {γ : ℝ} {c : ℕ → ℝ} {I : (V → α) → Finset V → ℝ}
    {x : V → α} {R : Finset V} (hγ : 0 ≤ γ) (hc : 0 ≤ c R.card) (hI : 0 ≤ I x R) :
    edgeProb γ c I x R ≤ 1 / 2 := by
  rw [edgeProb_def]; have := Real.one_le_exp (mul_nonneg (mul_nonneg hγ hc) hI)
  exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith)).trans_eq (by norm_num)
/-- When nodes overlap (`I(x, R) = 0`), the hyperedge probability equals `1 / 2`. -/
theorem edgeProb_eq_half_of_incoherence_eq_zero (γ : ℝ) (c : ℕ → ℝ)
    {I : (V → α) → Finset V → ℝ} {x : V → α} {R : Finset V} (hI : I x R = 0) :
    edgeProb γ c I x R = 1 / 2 := by rw [edgeProb_def, hI, mul_zero, Real.exp_zero]; norm_num
/-- Log-odds identity `\ln(f_R(x, R) / (1 - f_R(x, R))) = -γ * c_{|R|} * I(x, R)`. -/
theorem logOdds_edgeProb (γ : ℝ) (c : ℕ → ℝ) (I : (V → α) → Finset V → ℝ)
    (x : V → α) (R : Finset V) :
    Real.log (edgeProb γ c I x R / (1 - edgeProb γ c I x R)) = -γ * c R.card * I x R := by
  rw [one_sub_edgeProb, edgeProb_def]
  have hden : 1 + Real.exp (γ * c R.card * I x R) ≠ 0 := by
    linarith [Real.exp_pos (γ * c R.card * I x R)]
  rw [show (1 + Real.exp (γ * c R.card * I x R))⁻¹ / (Real.exp (γ * c R.card * I x R) /
      (1 + Real.exp (γ * c R.card * I x R))) = Real.exp (-γ * c R.card * I x R) by
    rw [show -γ * c R.card * I x R = -(γ * c R.card * I x R) by ring, Real.exp_neg]
    field_simp [hden, Real.exp_ne_zero _], Real.log_exp]
/-- When `0 < γ`, `0 < c R.card`, and `0 ≤ I x R`, `edgeProb γ c I x R = 1 / 2` iff
`I x R = 0` (line 478). -/
theorem edgeProb_eq_half_iff {γ : ℝ} {c : ℕ → ℝ} {I : (V → α) → Finset V → ℝ}
    {x : V → α} {R : Finset V} (hγ : 0 < γ) (hc : 0 < c R.card) (hI : 0 ≤ I x R) :
    edgeProb γ c I x R = 1 / 2 ↔ I x R = 0 := by
  refine ⟨fun h ↦ ?_, edgeProb_eq_half_of_incoherence_eq_zero γ c⟩
  have hlog := logOdds_edgeProb γ c I x R
  rw [h, show ((1 / 2 : ℝ) / (1 - 1 / 2)) = 1 by norm_num, Real.log_one] at hlog
  exact le_antisymm (le_of_eq ((mul_eq_zero.mp (by linarith)).resolve_left
    (mul_pos hγ hc).ne')) hI
/-- When `c_{|R|} = 0` (such as `c_3 = 0` on triplets, line 784), `edgeProb` equals `1 / 2`. -/
theorem edgeProb_eq_half_of_weight_eq_zero (γ : ℝ) {c : ℕ → ℝ}
    (I : (V → α) → Finset V → ℝ) (x : V → α) {R : Finset V} (hc : c R.card = 0) :
    edgeProb γ c I x R = 1 / 2 := by
  rw [edgeProb_def, hc, mul_zero, zero_mul, Real.exp_zero]; norm_num
/-- Bernoulli trial variance `f_R(x, R) * (1 - f_R(x, R))` in exponential form. -/
theorem bernoulliVariance_edgeProb (γ : ℝ) (c : ℕ → ℝ) (I : (V → α) → Finset V → ℝ)
    (x : V → α) (R : Finset V) :
    edgeProb γ c I x R * (1 - edgeProb γ c I x R) =
      Real.exp (γ * c R.card * I x R) / (1 + Real.exp (γ * c R.card * I x R)) ^ 2 := by
  rw [one_sub_edgeProb, edgeProb_def]; field_simp
/-- The Bernoulli trial variance `f_R(x, R) * (1 - f_R(x, R))` never exceeds `1 / 4`. -/
theorem bernoulliVariance_edgeProb_le_quarter (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) (R : Finset V) :
    edgeProb γ c I x R * (1 - edgeProb γ c I x R) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (edgeProb γ c I x R - 1 / 2)]
/-- The maximum Bernoulli trial variance `1 / 4` is achieved when `I(x, R) = 0`. -/
theorem bernoulliVariance_edgeProb_eq_quarter (γ : ℝ) (c : ℕ → ℝ)
    {I : (V → α) → Finset V → ℝ} {x : V → α} {R : Finset V} (hI : I x R = 0) :
    edgeProb γ c I x R * (1 - edgeProb γ c I x R) = 1 / 4 := by
  rw [edgeProb_eq_half_of_incoherence_eq_zero γ c hI]; norm_num
/-- Permutation equivariance of `edgeProb` when `I` is equivariant under vertex permutations. -/
lemma edgeProb_comp_perm (γ : ℝ) (c : ℕ → ℝ) {I : (V → α) → Finset V → ℝ} {ν : V → α}
    (hI : ∀ (σ : Equiv.Perm V) (R : Finset V), I (ν ∘ σ) R = I ν (R.map σ.toEmbedding))
    (σ : Equiv.Perm V) (R : Finset V) :
    edgeProb γ c I (ν ∘ σ) R = edgeProb γ c I ν (R.map σ.toEmbedding) := by
  rw [edgeProb_def, edgeProb_def, Finset.card_map, hI σ R]

end EdgeProb

/-! ### 2. Hypergraph Likelihood, Log-Likelihood, and Null-Hypergraph Invariance -/

section Likelihood
variable {V α : Type*} [Fintype V]

/-- Null-hypergraph log-likelihood `\sum_{R \in \mathcal{R}} \ln(1 - f_R(x, R))`. -/
noncomputable def nullLogLikelihood (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) : ℝ :=
  ∑ R ∈ candidateEdges V T, Real.log (1 - edgeProb γ c I x R)
/-- Unfolding lemma for `nullLogLikelihood`. -/
lemma nullLogLikelihood_def (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    nullLogLikelihood T γ c I x =
      ∑ R ∈ candidateEdges V T, Real.log (1 - edgeProb γ c I x R) := by
  unfold nullLogLikelihood; rfl
/-- Permutation invariance of `nullLogLikelihood` under `x = ν ∘ σ` for any `σ : Equiv.Perm V`. -/
theorem nullLogLikelihood_perm_invariant (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    {I : (V → α) → Finset V → ℝ} {ν : V → α}
    (hI : ∀ (σ : Equiv.Perm V) (R : Finset V), I (ν ∘ σ) R = I ν (R.map σ.toEmbedding))
    (σ : Equiv.Perm V) : nullLogLikelihood T γ c I (ν ∘ σ) = nullLogLikelihood T γ c I ν := by
  rw [nullLogLikelihood_def, nullLogLikelihood_def]
  exact Finset.sum_bij (fun R _ ↦ R.map σ.toEmbedding)
    (fun R hR ↦ by rw [mem_candidateEdges, Finset.card_map]; exact mem_candidateEdges.mp hR)
    (fun _ _ _ _ hmap ↦ Finset.map_injective σ.toEmbedding hmap)
    (fun S hS ↦ ⟨S.map σ.symm.toEmbedding,
      by rw [mem_candidateEdges, Finset.card_map]; exact mem_candidateEdges.mp hS,
      by ext v; simp⟩) (fun R _ ↦ by rw [edgeProb_comp_perm γ c hI σ R])

section WithDecidableEq
variable [DecidableEq V]

/-- Hypergraph likelihood `L(G)` under the independent Bernoulli generative model. -/
noncomputable def hypergraphLikelihood (G : Hypergraph V) (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) : ℝ :=
  (∏ R ∈ candidateEdges V T with R ∈ G.edgeFinset, edgeProb γ c I x R) *
    (∏ R ∈ candidateEdges V T with R ∉ G.edgeFinset, (1 - edgeProb γ c I x R))
/-- Unfolding lemma for `hypergraphLikelihood`. -/
lemma hypergraphLikelihood_def (G : Hypergraph V) (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    hypergraphLikelihood G T γ c I x =
      (∏ R ∈ candidateEdges V T with R ∈ G.edgeFinset, edgeProb γ c I x R) *
        (∏ R ∈ candidateEdges V T with R ∉ G.edgeFinset, (1 - edgeProb γ c I x R)) := by
  unfold hypergraphLikelihood; rfl
/-- Under `HasEdgeCardRange G T`, `hypergraphLikelihood` factors over `G.edgeFinset` and
`candidateEdges V T \ G.edgeFinset`. -/
theorem hypergraphLikelihood_eq_prod_edges_mul_sdiff {G : Hypergraph V} {T : ℕ}
    (hT : HasEdgeCardRange G T) (γ : ℝ) (c : ℕ → ℝ) (I : (V → α) → Finset V → ℝ)
    (x : V → α) :
    hypergraphLikelihood G T γ c I x =
      (∏ R ∈ G.edgeFinset, edgeProb γ c I x R) *
        (∏ R ∈ candidateEdges V T \ G.edgeFinset, (1 - edgeProb γ c I x R)) := by
  rw [hypergraphLikelihood_def, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr fun R hR ↦ mem_candidateEdges_of_mem_edgeFinset hT hR,
    Finset.sdiff_eq_filter]
/-- `hypergraphLikelihood` is strictly positive. -/
theorem hypergraphLikelihood_pos (G : Hypergraph V) (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) : 0 < hypergraphLikelihood G T γ c I x := by
  rw [hypergraphLikelihood_def]
  exact mul_pos (Finset.prod_pos fun R _ ↦ zero_lt_edgeProb γ c I x R)
    (Finset.prod_pos fun R _ ↦ sub_pos.mpr (edgeProb_lt_one γ c I x R))
private lemma prod_le_one_of_unit {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    nlinarith
/-- `hypergraphLikelihood` is at most `1`. -/
theorem hypergraphLikelihood_le_one (G : Hypergraph V) (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) : hypergraphLikelihood G T γ c I x ≤ 1 := by
  rw [hypergraphLikelihood_def]
  have h10 : 0 ≤ ∏ R ∈ candidateEdges V T with R ∈ G.edgeFinset, edgeProb γ c I x R :=
    Finset.prod_nonneg fun R _ ↦ edgeProb_nonneg γ c I x R
  have h11 : ∏ R ∈ candidateEdges V T with R ∈ G.edgeFinset, edgeProb γ c I x R ≤ 1 :=
    prod_le_one_of_unit _ _ (fun R _ ↦ edgeProb_nonneg γ c I x R)
      (fun R _ ↦ (edgeProb_lt_one γ c I x R).le)
  have h20 : 0 ≤ ∏ R ∈ candidateEdges V T with R ∉ G.edgeFinset, (1 - edgeProb γ c I x R) :=
    Finset.prod_nonneg fun R _ ↦ sub_nonneg.mpr (edgeProb_lt_one γ c I x R).le
  have h21 : ∏ R ∈ candidateEdges V T with R ∉ G.edgeFinset, (1 - edgeProb γ c I x R) ≤ 1 :=
    prod_le_one_of_unit _ _ (fun R _ ↦ sub_nonneg.mpr (edgeProb_lt_one γ c I x R).le)
      (fun R _ ↦ by linarith [edgeProb_nonneg γ c I x R])
  nlinarith
/-- Hypergraph log-likelihood `\ln L(G)`. -/
noncomputable def hypergraphLogLikelihood (G : Hypergraph V) (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) : ℝ :=
  (∑ R ∈ candidateEdges V T with R ∈ G.edgeFinset,
    Real.log (edgeProb γ c I x R / (1 - edgeProb γ c I x R))) +
  nullLogLikelihood T γ c I x
/-- Unfolding lemma for `hypergraphLogLikelihood`. -/
lemma hypergraphLogLikelihood_def (G : Hypergraph V) (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    hypergraphLogLikelihood G T γ c I x =
      (∑ R ∈ candidateEdges V T with R ∈ G.edgeFinset,
        Real.log (edgeProb γ c I x R / (1 - edgeProb γ c I x R))) +
      nullLogLikelihood T γ c I x := by
  unfold hypergraphLogLikelihood; rfl
/-- Logarithm identity `Real.log (hypergraphLikelihood G T γ c I x) = hypergraphLogLikelihood
...`. -/
theorem real_log_hypergraphLikelihood (G : Hypergraph V) (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    Real.log (hypergraphLikelihood G T γ c I x) = hypergraphLogLikelihood G T γ c I x := by
  rw [hypergraphLikelihood_def, hypergraphLogLikelihood_def, nullLogLikelihood_def,
    Real.log_mul (Finset.prod_pos fun R _ ↦ zero_lt_edgeProb γ c I x R).ne'
      (Finset.prod_pos fun R _ ↦ sub_pos.mpr (edgeProb_lt_one γ c I x R)).ne',
    Real.log_prod (fun R _ ↦ (zero_lt_edgeProb γ c I x R).ne'),
    Real.log_prod (fun R _ ↦ (sub_pos.mpr (edgeProb_lt_one γ c I x R)).ne'),
    ← Finset.sum_filter_add_sum_filter_not (candidateEdges V T) (· ∈ G.edgeFinset)
      (fun R ↦ Real.log (1 - edgeProb γ c I x R)), ← add_assoc, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun R _ ↦ by
    rw [Real.log_div (zero_lt_edgeProb γ c I x R).ne'
      (sub_pos.mpr (edgeProb_lt_one γ c I x R)).ne', sub_add_cancel]
/-- `hypergraphLogLikelihood` is non-positive. -/
theorem hypergraphLogLikelihood_nonpos (G : Hypergraph V) (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) : hypergraphLogLikelihood G T γ c I x ≤ 0 := by
  rw [← real_log_hypergraphLikelihood]
  exact Real.log_nonpos (hypergraphLikelihood_pos G T γ c I x).le
    (hypergraphLikelihood_le_one G T γ c I x)
/-- Exact decomposition `\ln L(G) = -γ * η(G) + nullLogLikelihood` when
`HasEdgeCardRange G T`. -/
theorem hypergraphLogLikelihood_eq_neg_gamma_mul_incoherence_add_null
    {G : Hypergraph V} {T : ℕ} (hT : HasEdgeCardRange G T) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    hypergraphLogLikelihood G T γ c I x =
      -γ * totalIncoherence G T c I x + nullLogLikelihood T γ c I x := by
  rw [hypergraphLogLikelihood_def, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr fun R hR ↦ mem_candidateEdges_of_mem_edgeFinset hT hR,
    totalIncoherence_eq_sum_edges hT]
  congr 1; simp_rw [logOdds_edgeProb, show ∀ R, -γ * c R.card * I x R = -γ * (c R.card * I x R) by
    intro R; ring, ← Finset.mul_sum]

end WithDecidableEq
end Likelihood

/-! ### 3. Theorem 5.1 and Remark 5.1 -/

section Theorem5_1
variable {V α : Type*} [Fintype V] [DecidableEq V]

/-- Pointwise equivalence between smaller total incoherence and larger log-likelihood on
`permConstraintSet ν` for `0 < γ`. -/
theorem totalIncoherence_le_iff_logLikelihood_ge
    {G : Hypergraph V} {T : ℕ} (hT : HasEdgeCardRange G T) {γ : ℝ} (hγ : 0 < γ)
    (c : ℕ → ℝ) {I : (V → α) → Finset V → ℝ} {ν x₁ x₂ : V → α}
    (hI : ∀ (σ : Equiv.Perm V) (R : Finset V), I (ν ∘ σ) R = I ν (R.map σ.toEmbedding))
    (hx₁ : x₁ ∈ permConstraintSet ν) (hx₂ : x₂ ∈ permConstraintSet ν) :
    totalIncoherence G T c I x₁ ≤ totalIncoherence G T c I x₂ ↔
      hypergraphLogLikelihood G T γ c I x₂ ≤ hypergraphLogLikelihood G T γ c I x₁ := by
  rcases mem_permConstraintSet.mp hx₁ with ⟨σ₁, rfl⟩
  rcases mem_permConstraintSet.mp hx₂ with ⟨σ₂, rfl⟩
  rw [hypergraphLogLikelihood_eq_neg_gamma_mul_incoherence_add_null hT,
    hypergraphLogLikelihood_eq_neg_gamma_mul_incoherence_add_null hT,
    nullLogLikelihood_perm_invariant T γ c hI σ₁,
    nullLogLikelihood_perm_invariant T γ c hI σ₂]
  exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
/-- Pointwise equivalence between smaller total incoherence and larger likelihood on
`permConstraintSet ν` for `0 < γ`. -/
theorem totalIncoherence_le_iff_likelihood_ge
    {G : Hypergraph V} {T : ℕ} (hT : HasEdgeCardRange G T) {γ : ℝ} (hγ : 0 < γ)
    (c : ℕ → ℝ) {I : (V → α) → Finset V → ℝ} {ν x₁ x₂ : V → α}
    (hI : ∀ (σ : Equiv.Perm V) (R : Finset V), I (ν ∘ σ) R = I ν (R.map σ.toEmbedding))
    (hx₁ : x₁ ∈ permConstraintSet ν) (hx₂ : x₂ ∈ permConstraintSet ν) :
    totalIncoherence G T c I x₁ ≤ totalIncoherence G T c I x₂ ↔
      hypergraphLikelihood G T γ c I x₂ ≤ hypergraphLikelihood G T γ c I x₁ := by
  rw [totalIncoherence_le_iff_logLikelihood_ge hT hγ c hI hx₁ hx₂,
    ← real_log_hypergraphLikelihood, ← real_log_hypergraphLikelihood,
    Real.log_le_log_iff (hypergraphLikelihood_pos G T γ c I x₂)
      (hypergraphLikelihood_pos G T γ c I x₁)]
/-- Theorem 5.1: minimizing total incoherence over `permConstraintSet ν`
is equivalent to maximizing hypergraph log-likelihood for any `0 < γ`. -/
theorem isMinOn_totalIncoherence_iff_isMaxOn_logLikelihood {G : Hypergraph V} {T : ℕ}
    (hT : HasEdgeCardRange G T) {γ : ℝ} (hγ : 0 < γ) (c : ℕ → ℝ)
    {I : (V → α) → Finset V → ℝ} {ν x : V → α}
    (hI : ∀ (σ : Equiv.Perm V) (R : Finset V), I (ν ∘ σ) R = I ν (R.map σ.toEmbedding))
    (hx : x ∈ permConstraintSet ν) : IsMinOn (totalIncoherence G T c I) (permConstraintSet ν) x ↔
      IsMaxOn (hypergraphLogLikelihood G T γ c I) (permConstraintSet ν) x :=
  ⟨fun hmin _ hy ↦ (totalIncoherence_le_iff_logLikelihood_ge hT hγ c hI hx hy).mp (hmin hy),
   fun hmax _ hy ↦ (totalIncoherence_le_iff_logLikelihood_ge hT hγ c hI hx hy).mpr (hmax hy)⟩
/-- Theorem 5.1: minimizing total incoherence over `permConstraintSet ν`
is equivalent to maximizing hypergraph likelihood for any `0 < γ`. -/
theorem isMinOn_totalIncoherence_iff_isMaxOn_likelihood {G : Hypergraph V} {T : ℕ}
    (hT : HasEdgeCardRange G T) {γ : ℝ} (hγ : 0 < γ) (c : ℕ → ℝ)
    {I : (V → α) → Finset V → ℝ} {ν x : V → α}
    (hI : ∀ (σ : Equiv.Perm V) (R : Finset V), I (ν ∘ σ) R = I ν (R.map σ.toEmbedding))
    (hx : x ∈ permConstraintSet ν) : IsMinOn (totalIncoherence G T c I) (permConstraintSet ν) x ↔
      IsMaxOn (hypergraphLikelihood G T γ c I) (permConstraintSet ν) x :=
  ⟨fun hmin _ hy ↦ (totalIncoherence_le_iff_likelihood_ge hT hγ c hI hx hy).mp (hmin hy),
   fun hmax _ hy ↦ (totalIncoherence_le_iff_likelihood_ge hT hγ c hI hx hy).mpr (hmax hy)⟩
/-- Specialization of Theorem 5.1 to 1D linear incoherence `totalLinearIncoherence`. -/
theorem isMinOn_totalLinearIncoherence_iff_isMaxOn_logLikelihood {G : Hypergraph V} {T : ℕ}
    (hT : HasEdgeCardRange G T) {γ : ℝ} (hγ : 0 < γ) (c : ℕ → ℝ) {ν x : V → ℝ}
    (hx : x ∈ permConstraintSet ν) : IsMinOn (totalLinearIncoherence G T c)
      (permConstraintSet ν) x ↔
      IsMaxOn (hypergraphLogLikelihood G T γ c linearIncoherence) (permConstraintSet ν) x := by
  rw [funext (totalLinearIncoherence_def G T c)]
  exact isMinOn_totalIncoherence_iff_isMaxOn_logLikelihood hT hγ c
    (linearIncoherence_comp_perm ν) hx
/-- Likelihood version of Theorem 5.1 for 1D linear incoherence `totalLinearIncoherence`. -/
theorem isMinOn_totalLinearIncoherence_iff_isMaxOn_likelihood {G : Hypergraph V} {T : ℕ}
    (hT : HasEdgeCardRange G T) {γ : ℝ} (hγ : 0 < γ) (c : ℕ → ℝ) {ν x : V → ℝ}
    (hx : x ∈ permConstraintSet ν) : IsMinOn (totalLinearIncoherence G T c)
      (permConstraintSet ν) x ↔
      IsMaxOn (hypergraphLikelihood G T γ c linearIncoherence) (permConstraintSet ν) x := by
  rw [funext (totalLinearIncoherence_def G T c)]
  exact isMinOn_totalIncoherence_iff_isMaxOn_likelihood hT hγ c (linearIncoherence_comp_perm ν) hx
/-- Specialization of Theorem 5.1 to 1D periodic incoherence `totalPeriodicIncoherence`. -/
theorem isMinOn_totalPeriodicIncoherence_iff_isMaxOn_logLikelihood {G : Hypergraph V} {T : ℕ}
    (hT : HasEdgeCardRange G T) {γ : ℝ} (hγ : 0 < γ) (c : ℕ → ℝ) {ν θ : V → ℝ}
    (hθ : θ ∈ permConstraintSet ν) :
    IsMinOn (totalPeriodicIncoherence G T c) (permConstraintSet ν) θ ↔
      IsMaxOn (hypergraphLogLikelihood G T γ c periodicIncoherence) (permConstraintSet ν) θ := by
  rw [funext (totalPeriodicIncoherence_def G T c)]
  exact isMinOn_totalIncoherence_iff_isMaxOn_logLikelihood hT hγ c
    (periodicIncoherence_comp_perm ν) hθ
/-- Likelihood version of Theorem 5.1 for 1D periodic incoherence `totalPeriodicIncoherence`. -/
theorem isMinOn_totalPeriodicIncoherence_iff_isMaxOn_likelihood {G : Hypergraph V} {T : ℕ}
    (hT : HasEdgeCardRange G T) {γ : ℝ} (hγ : 0 < γ) (c : ℕ → ℝ) {ν θ : V → ℝ}
    (hθ : θ ∈ permConstraintSet ν) :
    IsMinOn (totalPeriodicIncoherence G T c) (permConstraintSet ν) θ ↔
      IsMaxOn (hypergraphLikelihood G T γ c periodicIncoherence) (permConstraintSet ν) θ := by
  rw [funext (totalPeriodicIncoherence_def G T c)]
  exact isMinOn_totalIncoherence_iff_isMaxOn_likelihood hT hγ c
    (periodicIncoherence_comp_perm ν) hθ
/-- Remark 5.1: `d`-dimensional extension of Theorem 5.1 for `totalHigherDimLinearIncoherence`. -/
theorem isMinOn_totalHigherDimLinearIncoherence_iff_isMaxOn_logLikelihood {d : ℕ}
    {G : Hypergraph V} {T : ℕ} (hT : HasEdgeCardRange G T) {γ : ℝ} (hγ : 0 < γ) (c : ℕ → ℝ)
    {ν X : V → EuclideanSpace ℝ (Fin d)} (hX : X ∈ permConstraintSet ν) :
    IsMinOn (totalHigherDimLinearIncoherence G T c) (permConstraintSet ν) X ↔
      IsMaxOn (hypergraphLogLikelihood G T γ c higherDimLinearIncoherence)
        (permConstraintSet ν) X := by
  rw [funext (totalHigherDimLinearIncoherence_def G T c)]
  exact isMinOn_totalIncoherence_iff_isMaxOn_logLikelihood hT hγ c
    (higherDimLinearIncoherence_comp_perm ν) hX
/-- Likelihood version of Remark 5.1 for `totalHigherDimLinearIncoherence`. -/
theorem isMinOn_totalHigherDimLinearIncoherence_iff_isMaxOn_likelihood {d : ℕ}
    {G : Hypergraph V} {T : ℕ} (hT : HasEdgeCardRange G T) {γ : ℝ} (hγ : 0 < γ) (c : ℕ → ℝ)
    {ν X : V → EuclideanSpace ℝ (Fin d)} (hX : X ∈ permConstraintSet ν) :
    IsMinOn (totalHigherDimLinearIncoherence G T c) (permConstraintSet ν) X ↔
      IsMaxOn (hypergraphLikelihood G T γ c higherDimLinearIncoherence)
        (permConstraintSet ν) X := by
  rw [funext (totalHigherDimLinearIncoherence_def G T c)]
  exact isMinOn_totalIncoherence_iff_isMaxOn_likelihood hT hγ c
    (higherDimLinearIncoherence_comp_perm ν) hX

end Theorem5_1

/-! ### 4. Product Bernoulli Hyperedge Measure, Moments, and Candidate Edge Cardinality -/

section MomentsAndCardinality
variable {V α : Type*} [Fintype V]

/-- Expected total number of hyperedges `\sum_{R \in \mathcal{R}} f_R(x, R)` (lines 480–482). -/
noncomputable def expectedHyperedgeCount (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) : ℝ :=
  ∑ R ∈ candidateEdges V T, edgeProb γ c I x R
/-- Unfolding lemma for `expectedHyperedgeCount`. -/
lemma expectedHyperedgeCount_def (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    expectedHyperedgeCount T γ c I x = ∑ R ∈ candidateEdges V T, edgeProb γ c I x R := by
  unfold expectedHyperedgeCount; rfl
/-- Product Bernoulli measure on `{R ∈ candidateEdges V T} → Bool`. -/
noncomputable def candidateBernoulliProductMeasure (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    Measure ({ R : Finset V // R ∈ candidateEdges V T } → Bool) :=
  Measure.pi fun R ↦ ProbabilityTheory.bernoulliMeasure true false (edgeProbUnit γ c I x R.1)
/-- Unfolding lemma for `candidateBernoulliProductMeasure`. -/
lemma candidateBernoulliProductMeasure_def (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    candidateBernoulliProductMeasure T γ c I x = Measure.pi fun R ↦
      ProbabilityTheory.bernoulliMeasure true false (edgeProbUnit γ c I x R.1) := by
  unfold candidateBernoulliProductMeasure; rfl
instance instIsProbabilityMeasureCandidateBernoulliProductMeasure
    (T : ℕ) (γ : ℝ) (c : ℕ → ℝ) (I : (V → α) → Finset V → ℝ) (x : V → α) :
    IsProbabilityMeasure (candidateBernoulliProductMeasure T γ c I x) := by
  rw [candidateBernoulliProductMeasure_def]; infer_instance
/-- Convert a Boolean indicator configuration on `candidateEdges V T` into its hyperedge set. -/
def configToEdges (T : ℕ) (ω : { R : Finset V // R ∈ candidateEdges V T } → Bool) :
    Finset (Finset V) :=
  ((candidateEdges V T).attach.filter fun R ↦ ω R).map ⟨Subtype.val, Subtype.val_injective⟩
/-- Unfolding lemma for `configToEdges`. -/
lemma configToEdges_def (T : ℕ) (ω : { R : Finset V // R ∈ candidateEdges V T } → Bool) :
    configToEdges T ω = ((candidateEdges V T).attach.filter fun R ↦ ω R).map
      ⟨Subtype.val, Subtype.val_injective⟩ := by unfold configToEdges; rfl
/-- Membership characterization for `configToEdges`. -/
@[simp]
lemma mem_configToEdges {T : ℕ}
    {ω : { R : Finset V // R ∈ candidateEdges V T } → Bool} {S : Finset V} :
    S ∈ configToEdges T ω ↔ ∃ hS : S ∈ candidateEdges V T, ω ⟨S, hS⟩ = true := by
  simp only [configToEdges_def, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
/-- Law on `Finset (Finset V)` induced by pushing `candidateBernoulliProductMeasure` forward
along `configToEdges T`. -/
noncomputable def randomHyperedgeMeasure (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) : Measure (Finset (Finset V)) :=
  (candidateBernoulliProductMeasure T γ c I x).map (configToEdges T)
/-- Unfolding lemma for `randomHyperedgeMeasure`. -/
lemma randomHyperedgeMeasure_def (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    randomHyperedgeMeasure T γ c I x =
      (candidateBernoulliProductMeasure T γ c I x).map (configToEdges T) := by
  unfold randomHyperedgeMeasure; rfl

private lemma bernoulli_real_singleton (p : unitInterval) (b : Bool) :
    (ProbabilityTheory.bernoulliMeasure true false p).real {b} =
      if b then (p : ℝ) else 1 - (p : ℝ) := by
  cases b <;> simp [bernoulliMeasure_real_apply_of_notMem_of_mem,
    bernoulliMeasure_real_apply_of_mem_of_notMem]
private lemma candidateBernoulliProduct_real_singleton (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α)
    (ω : { R : Finset V // R ∈ candidateEdges V T } → Bool) :
    (candidateBernoulliProductMeasure T γ c I x).real {ω} =
      ∏ R : { R : Finset V // R ∈ candidateEdges V T },
        if ω R then edgeProb γ c I x R.1 else 1 - edgeProb γ c I x R.1 := by
  rw [candidateBernoulliProductMeasure_def, measureReal_def, Measure.pi_singleton,
    ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun R _ ↦ by
    rw [← measureReal_def, bernoulli_real_singleton, coe_edgeProbUnit]

/-- Under `randomHyperedgeMeasure`, the singleton mass of `G.edgeFinset` (when
`HasEdgeCardRange G T`) equals `hypergraphLikelihood G T γ c I x`. -/
theorem randomHyperedgeMeasure_real_singleton_eq_likelihood [DecidableEq V]
    {G : Hypergraph V} {T : ℕ} (hT : HasEdgeCardRange G T) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    (randomHyperedgeMeasure T γ c I x).real {G.edgeFinset} =
      hypergraphLikelihood G T γ c I x := by
  let ω₀ : { R : Finset V // R ∈ candidateEdges V T } → Bool :=
    fun R ↦ decide (R.1 ∈ G.edgeFinset)
  have hpre : configToEdges T ⁻¹' {G.edgeFinset} = {ω₀} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, ω₀]
    refine ⟨fun hω ↦ funext fun R ↦ ?_, fun h ↦ by
      rw [h]; ext S; rw [mem_configToEdges]
      exact ⟨fun ⟨_, hS⟩ ↦ decide_eq_true_eq.mp hS,
        fun hS ↦ ⟨mem_candidateEdges_of_mem_edgeFinset hT hS, decide_eq_true hS⟩⟩⟩
    have hmem : R.1 ∈ configToEdges T ω ↔ R.1 ∈ G.edgeFinset := by rw [hω]
    rw [mem_configToEdges] at hmem
    by_cases hRG : R.1 ∈ G.edgeFinset
    · simp [(hmem.mpr hRG).choose_spec, hRG]
    · simp [Bool.eq_false_iff.mpr fun hne ↦ hRG (hmem.mp ⟨R.2, hne⟩), hRG]
  rw [randomHyperedgeMeasure_def, measureReal_def,
    Measure.map_apply (measurable_of_finite _) (MeasurableSet.singleton G.edgeFinset), hpre,
    ← measureReal_def, candidateBernoulliProduct_real_singleton,
    hypergraphLikelihood_eq_prod_edges_mul_sdiff hT, Finset.prod_ite]
  congr 1
  · exact Finset.prod_bij (fun R _ ↦ R.1)
      (fun R hR ↦ by simpa [ω₀] using (Finset.mem_filter.mp hR).2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun S hS ↦ ⟨⟨S, mem_candidateEdges_of_mem_edgeFinset hT hS⟩, by simp [ω₀, hS], rfl⟩)
      (fun _ _ ↦ rfl)
  · exact Finset.prod_bij (fun R _ ↦ R.1)
      (fun R hR ↦ Finset.mem_sdiff.mpr ⟨R.2, by simpa [ω₀] using (Finset.mem_filter.mp hR).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun S hS ↦ ⟨⟨S, (Finset.mem_sdiff.mp hS).1⟩,
        by simp [ω₀, (Finset.mem_sdiff.mp hS).2], rfl⟩)
      (fun _ _ ↦ rfl)

private lemma measurePreserving_eval_candidateBernoulli (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) (R : { R : Finset V // R ∈ candidateEdges V T }) :
    MeasurePreserving (Function.eval R) (candidateBernoulliProductMeasure T γ c I x)
      (ProbabilityTheory.bernoulliMeasure true false (edgeProbUnit γ c I x R.1)) := by
  rw [candidateBernoulliProductMeasure_def]; exact MeasureTheory.measurePreserving_eval _ R

/-- The expectation of total hyperedge cardinality `H ↦ (H.card : ℝ)` under the product
Bernoulli hyperedge measure equals `expectedHyperedgeCount T γ c I x` (lines 480–482). -/
theorem integral_card_randomHyperedgeMeasure (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    ∫ H : Finset (Finset V), (H.card : ℝ) ∂(randomHyperedgeMeasure T γ c I x) =
      expectedHyperedgeCount T γ c I x := by
  classical
  rw [randomHyperedgeMeasure_def, integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable, expectedHyperedgeCount_def]
  have hcard : ∀ ω : { R : Finset V // R ∈ candidateEdges V T } → Bool,
      ((configToEdges T ω).card : ℝ) =
        ∑ R : { R : Finset V // R ∈ candidateEdges V T }, if ω R then (1 : ℝ) else 0 := fun ω ↦ by
    simp [configToEdges_def, Finset.univ_eq_attach]
  have hint : ∀ s : Finset { R : Finset V // R ∈ candidateEdges V T },
      (∫ ω, (∑ R ∈ s, if ω R then (1 : ℝ) else 0)
        ∂(candidateBernoulliProductMeasure T γ c I x)) =
        ∑ R ∈ s, edgeProb γ c I x R.1 := fun s ↦
    s.induction_on (by simp) fun a s ha ih ↦ by
      simp_rw [Finset.sum_insert ha]
      rw [integral_add Integrable.of_finite Integrable.of_finite, ih,
        ← integral_map (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)
          (measurable_of_finite _).aemeasurable (measurable_of_finite _).aestronglyMeasurable,
        (measurePreserving_eval_candidateBernoulli T γ c I x a).map_eq]
      simp [ProbabilityTheory.integral_bernoulliMeasure]
  simp_rw [hcard]; rw [hint]; exact Finset.sum_coe_sort (candidateEdges V T) (edgeProb γ c I x)

/-- Measure-theoretic Bernoulli edge-indicator variance under `candidateBernoulliProductMeasure`:
`Var[ω ↦ 1_{ω R = true}] = f_R(x, R) * (1 - f_R(x, R))` (line 479). -/
theorem variance_edgeIndicator_eq_bernoulliVariance (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) (R : { R : Finset V // R ∈ candidateEdges V T }) :
    ProbabilityTheory.variance (fun ω ↦ if ω R then (1 : ℝ) else 0)
      (candidateBernoulliProductMeasure T γ c I x) =
      edgeProb γ c I x R.1 * (1 - edgeProb γ c I x R.1) := by
  rw [(measurePreserving_eval_candidateBernoulli T γ c I x R).variance_fun_comp
      (f := fun b : Bool ↦ if b then (1 : ℝ) else 0) (measurable_of_finite _).aemeasurable,
    ProbabilityTheory.variance_eq_sub MemLp.of_discrete]
  simp [ProbabilityTheory.integral_bernoulliMeasure]; ring
/-- Exponential form of the Bernoulli edge-indicator variance (line 479). -/
theorem variance_edgeIndicator_eq_exp_div (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) (R : { R : Finset V // R ∈ candidateEdges V T }) :
    ProbabilityTheory.variance (fun ω ↦ if ω R then (1 : ℝ) else 0)
      (candidateBernoulliProductMeasure T γ c I x) =
      Real.exp (γ * c R.1.card * I x R.1) / (1 + Real.exp (γ * c R.1.card * I x R.1)) ^ 2 := by
  rw [variance_edgeIndicator_eq_bernoulliVariance, bernoulliVariance_edgeProb]
/-- The Bernoulli edge-indicator variance never exceeds `1 / 4` (line 479). -/
theorem variance_edgeIndicator_le_quarter (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) (R : { R : Finset V // R ∈ candidateEdges V T }) :
    ProbabilityTheory.variance (fun ω ↦ if ω R then (1 : ℝ) else 0)
      (candidateBernoulliProductMeasure T γ c I x) ≤ 1 / 4 :=
  (variance_edgeIndicator_eq_bernoulliVariance T γ c I x R).le.trans
    (bernoulliVariance_edgeProb_le_quarter γ c I x R.1)
/-- The Bernoulli edge-indicator variance achieves `1 / 4` when `I(x, R) = 0` (line 479). -/
theorem variance_edgeIndicator_eq_quarter (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    {I : (V → α) → Finset V → ℝ} {x : V → α}
    (R : { R : Finset V // R ∈ candidateEdges V T }) (hI : I x R.1 = 0) :
    ProbabilityTheory.variance (fun ω ↦ if ω R then (1 : ℝ) else 0)
      (candidateBernoulliProductMeasure T γ c I x) = 1 / 4 :=
  (variance_edgeIndicator_eq_bernoulliVariance T γ c I x R).trans
    (bernoulliVariance_edgeProb_eq_quarter γ c hI)

instance instIsProbabilityMeasureRandomHyperedgeMeasure
    (T : ℕ) (γ : ℝ) (c : ℕ → ℝ) (I : (V → α) → Finset V → ℝ) (x : V → α) :
    IsProbabilityMeasure (randomHyperedgeMeasure T γ c I x) := by
  rw [randomHyperedgeMeasure_def]
  infer_instance

/-- Under `randomHyperedgeMeasure T γ c I x`, the edge-membership indicator
`H ↦ decide (R ∈ H)` for any candidate tuple `R ∈ candidateEdges V T` has law
`bernoulliMeasure true false (edgeProbUnit γ c I x R)` (,
`main.tex:432`). -/
theorem measurePreserving_mem_randomHyperedgeMeasure (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) {R : Finset V} (hR : R ∈ candidateEdges V T) :
    MeasurePreserving (fun H : Finset (Finset V) ↦ by classical exact decide (R ∈ H))
      (randomHyperedgeMeasure T γ c I x)
      (ProbabilityTheory.bernoulliMeasure true false (edgeProbUnit γ c I x R)) := by
  classical
  rw [randomHyperedgeMeasure_def]
  refine MeasurePreserving.mk (measurable_of_finite _) ?_
  rw [Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  have hcomp :
      ((fun H : Finset (Finset V) ↦ decide (R ∈ H)) ∘ configToEdges T) =
        Function.eval ⟨R, hR⟩ := by
    ext ω
    simp [hR]
  rw [hcomp]
  exact (measurePreserving_eval_candidateBernoulli T γ c I x ⟨R, hR⟩).map_eq

/-- Under `randomHyperedgeMeasure T γ c I x`, the probability that a candidate tuple
`R ∈ candidateEdges V T` appears as a hyperedge equals `edgeProb γ c I x R`
(, , `main.tex:432`). -/
theorem prob_mem_randomHyperedgeMeasure (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) {R : Finset V} (hR : R ∈ candidateEdges V T) :
    (randomHyperedgeMeasure T γ c I x).real {H : Finset (Finset V) | R ∈ H} =
      edgeProb γ c I x R := by
  classical
  have hpre :
      {H : Finset (Finset V) | R ∈ H} =
        (fun H : Finset (Finset V) ↦ decide (R ∈ H)) ⁻¹' {true} := by
    ext H
    simp
  rw [hpre, (measurePreserving_mem_randomHyperedgeMeasure T γ c I x hR).measureReal_preimage
      (MeasurableSet.singleton true).nullMeasurableSet,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (MeasurableSet.singleton true) rfl (by simp),
    coe_edgeProbUnit]

/-- Under `candidateBernoulliProductMeasure T γ c I x`, the coordinate edge indicators
`ω ↦ ω R` are mutually independent across candidate tuples `R ∈ candidateEdges V T`
(, `main.tex:430`). -/
theorem iIndepFun_candidateBernoulliProductMeasure (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    ProbabilityTheory.iIndepFun
      (fun (R : { R : Finset V // R ∈ candidateEdges V T })
        (ω : { R : Finset V // R ∈ candidateEdges V T } → Bool) ↦ ω R)
      (candidateBernoulliProductMeasure T γ c I x) := by
  rw [candidateBernoulliProductMeasure_def]
  exact ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ (id : Bool → Bool))
    (fun _ ↦ aemeasurable_id)

/-- Under `randomHyperedgeMeasure T γ c I x`, the edge-membership indicators
`H ↦ decide (R.1 ∈ H)` are mutually independent across all candidate tuples
`R ∈ candidateEdges V T` (, `main.tex:430`). -/
theorem iIndepFun_mem_randomHyperedgeMeasure (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    ProbabilityTheory.iIndepFun
      (fun (R : { R : Finset V // R ∈ candidateEdges V T }) (H : Finset (Finset V)) ↦
        (by classical exact decide (R.1 ∈ H) : Bool))
      (randomHyperedgeMeasure T γ c I x) := by
  classical
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hpre : ∀ R : { R : Finset V // R ∈ candidateEdges V T },
      configToEdges T ⁻¹' ((fun H : Finset (Finset V) ↦ decide (R.1 ∈ H)) ⁻¹' sets R) =
        (fun ω ↦ ω R) ⁻¹' sets R := fun R ↦ by
    ext ω
    simp [R.2]
  have hm : MeasurableSet
      (⋂ R ∈ S, (fun H : Finset (Finset V) ↦ decide (R.1 ∈ H)) ⁻¹' sets R) :=
    MeasurableSet.biInter S.countable_toSet fun R hR ↦
      (hsets R hR).preimage (measurable_of_finite _)
  rw [randomHyperedgeMeasure_def, Measure.map_apply (measurable_of_finite _) hm,
    Set.preimage_iInter₂]
  simp_rw [hpre]
  rw [(iIndepFun_candidateBernoulliProductMeasure T γ c I x).measure_inter_preimage_eq_mul
    S hsets]
  exact Finset.prod_congr rfl fun R hR ↦ by
    rw [Measure.map_apply (measurable_of_finite _)
      ((hsets R hR).preimage (measurable_of_finite _)), hpre]

/-- Variance of the edge-membership indicator `H ↦ if R ∈ H then (1 : ℝ) else 0` under
`randomHyperedgeMeasure T γ c I x` equals `edgeProb γ c I x R * (1 - edgeProb γ c I x R)`
(`main.tex:479`). -/
theorem variance_mem_randomHyperedgeMeasure (T : ℕ) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) {R : Finset V} (hR : R ∈ candidateEdges V T) :
    ProbabilityTheory.variance
        (fun H : Finset (Finset V) ↦ by classical exact if R ∈ H then (1 : ℝ) else 0)
        (randomHyperedgeMeasure T γ c I x) =
      edgeProb γ c I x R * (1 - edgeProb γ c I x R) := by
  classical
  have hfn :
      (fun H : Finset (Finset V) ↦ if R ∈ H then (1 : ℝ) else 0) =
        fun H : Finset (Finset V) ↦ if decide (R ∈ H) then (1 : ℝ) else 0 := by
    ext H
    simp
  rw [hfn, (measurePreserving_mem_randomHyperedgeMeasure T γ c I x hR).variance_fun_comp
      (f := fun b : Bool ↦ if b then (1 : ℝ) else 0) (measurable_of_finite _).aemeasurable,
    ProbabilityTheory.variance_eq_sub MemLp.of_discrete]
  simp [ProbabilityTheory.integral_bernoulliMeasure]
  ring

end MomentsAndCardinality

section CandidateCardinality

/-- Exact binomial-sum formula `|\mathcal{R}| = ∑_{t=2}^T \binom{|V|}{t}` (line 489). -/
theorem card_candidateEdges_eq_sum_choose (V : Type*) [Fintype V] (T : ℕ) :
    (candidateEdges V T).card = ∑ t ∈ Finset.Icc 2 T, (Fintype.card V).choose t := by
  classical
  rw [show candidateEdges V T = (Finset.Icc 2 T).biUnion
      (fun t ↦ (Finset.univ : Finset V).powersetCard t) by
    ext R; simp only [mem_candidateEdges, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun ⟨h2, hT⟩ ↦ ⟨R.card, ⟨h2, hT⟩, rfl⟩,
      fun ⟨t, ⟨h2, hT⟩, hc⟩ ↦ ⟨hc ▸ h2, hc ▸ hT⟩⟩,
    Finset.card_biUnion fun t₁ _ t₂ _ hne ↦ Finset.disjoint_left.mpr fun R h1 h2 ↦
      hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [Finset.card_powersetCard, Finset.card_univ]
/-- Polynomial upper bound `|\mathcal{R}| ≤ (T - 1) * |V|^T` (`\mathcal{O}(n^T)`, line 489). -/
theorem card_candidateEdges_le (V : Type*) [Fintype V] (T : ℕ) :
    (candidateEdges V T).card ≤ (T - 1) * (Fintype.card V) ^ T := by
  rw [card_candidateEdges_eq_sum_choose]
  refine (Finset.sum_le_sum fun t ht ↦ ?_).trans_eq
    ((Finset.sum_const (Fintype.card V ^ T)).trans ?_)
  · rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
    · rw [h0, Nat.choose_eq_zero_of_lt (by have := (Finset.mem_Icc.mp ht).1; omega)]; simp
    · exact (Nat.choose_le_pow (Fintype.card V) t).trans
        (Nat.pow_le_pow_right hn (Finset.mem_Icc.mp ht).2)
  · rw [Nat.card_Icc, smul_eq_mul, show T + 1 - 2 = T - 1 by omega]

end CandidateCardinality

end Papers.arxiv_2207_13895
