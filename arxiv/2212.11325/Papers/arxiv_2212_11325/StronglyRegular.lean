module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentino Smaldore, "Bent functions and
   strongly regular graphs", arXiv:2212.11325 (v1), https://arxiv.org/abs/2212.11325v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DivisibleDesignGraph.HoffmanCoclique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2212_11325.Defs

/-!
# Strongly Regular Graphs and Spectral-Autocorrelation Characterization of Bent Functions

Formalizes strongly regular graph parameter/spectral identities and the Cayley-graph
characterization of bent Boolean functions from Section 4 (`main.tex` lines 105–151) of Valentino
Smaldore, *Bent functions and strongly regular graphs* (`arXiv:2212.11325v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2212_11325.srg_fundamental_eq`,
  `Papers.arxiv_2212_11325.srg_spectrum_summary`,
  `Papers.arxiv_2212_11325.srg_params_from_spectrum`,
  `Papers.arxiv_2212_11325.srgEigPos_eq_neg_srgEigNeg_iff`,
  `Papers.arxiv_2212_11325.srg_eq_params_iff_neg_eigenvalues`,
  `Papers.arxiv_2212_11325.srg_lambda_mu_from_srgEig`,
  `Papers.arxiv_2212_11325.srg_lambda_mu_from_hasThreeEigenvalues`: SRG parameter identity,
  spectrum, multiplicities, $\lambda = \mu \iff \theta_1 = -\theta_2$, and parameter recovery.
* `Papers.arxiv_2212_11325.isRegularOfDegree_boolCayleyGraph`,
  `Papers.arxiv_2212_11325.card_commonNeighbors_boolCayleyGraph_eq_autoCorr`,
  `Papers.arxiv_2212_11325.isSRGWith_boolCayleyGraph_of_isBent_of_one_le`,
  `Papers.arxiv_2212_11325.isSRG_boolCayleyGraph_of_isBent`:
  autocorrelation formula and forward SRG construction for bent functions ($f(0) = 0$).
* `Papers.arxiv_2212_11325.srg_eq_boolCayleyGraph_classification`,
  `Papers.arxiv_2212_11325.isBent_of_nontrivial_srg_boolCayleyGraph`,
  `Papers.arxiv_2212_11325.bent_two_mul_card_boolSupport_eq`,
  `Papers.arxiv_2212_11325.isBent_iff_nontrivial_srg_boolCayleyGraph`,
  `Papers.arxiv_2212_11325.isBent_iff_isPrimitiveSRG_boolCayleyGraph`: converse
  $\mathrm{srg}(2^n, k, c, c)$ classification.
* `Papers.arxiv_2212_11325.cycleGraph_five_multiplicity_minus_sign_counterexample`,
  `Papers.arxiv_2212_11325.cycleGraph_five_vertex_trace_formula_counterexample`,
  `Papers.arxiv_2212_11325.disconnected_srg_fin2_multiplicity_counterexample`,
  `Papers.arxiv_2212_11325.bent_loop_counterexample_fin4`,
  `Papers.arxiv_2212_11325.imprimitive_matching_counterexample_fin4`: genuine-carrier
  counterexamples for source statement discrepancies.

## Source correspondence

* `main.tex` lines 108–150 (`\label{fundamentalsrg}`, `\cite[Lemma 12]{srg1}`, `\cite[Theorem
  3]{srg2}`): `srg_fundamental_eq`
  through `isBent_iff_isPrimitiveSRG_boolCayleyGraph`.

## Formalization Notes

* In `main.tex` lines 115–122, three distinct eigenvalues with principal multiplicity $1$ require
  connected non-complete SRGs ($0 < \mu$ and $k + 1 < v$; see
  `disconnected_srg_fin2_multiplicity_counterexample`), the multiplicity numerators have $+$
  rather than $-$ (`cycleGraph_five_multiplicity_minus_sign_counterexample`), and
  $v = 1 + m_1 \theta_1 + m_2 \theta_2$ conflates $v = 1 + m_1 + m_2$ with
  $k + m_1 \theta_1 + m_2 \theta_2 = 0$ (`cycleGraph_five_vertex_trace_formula_counterexample`).
* In `main.tex` lines 144–150, loopless simple-graph strong regularity with $\lambda = \mu$
  requires $f(0) = 0$ (`bent_loop_counterexample_fin4`), and the converse requires excluding the
  trivial imprimitive valencies $k \in \{0, 1, 2^n - 1\}$ for $n \ge 3$
  (`imprimitive_matching_counterexample_fin4`).
-/
public section
namespace Papers.arxiv_2212_11325
section GeneralSRG

/-- Fundamental parameter identity $k(k - \ell - 1) = \mu(v - k - 1)$ over $\mathbb{Z}$ for any
nonempty strongly regular graph with parameters $(v, k, \ell, \mu)$. -/
theorem srg_fundamental_eq {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v k ℓ μ : ℕ} (hG : G.IsSRGWith v k ℓ μ) :
    (k : ℤ) * ((k : ℤ) - (ℓ : ℤ) - 1) = (μ : ℤ) * ((v : ℤ) - (k : ℤ) - 1) := by
  classical
  have hv_pos : 0 < v := hG.card ▸ Fintype.card_pos
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hk_lt : k < v := hG.regular u₀ ▸ hG.card ▸ G.degree_lt_card_verts u₀
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Nat.cast_zero, zero_mul, sub_zero]
    rcases (by omega : v = 1 ∨ 2 ≤ v) with rfl | hv2
    · norm_num
    · have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by have := hG.card; omega)
      obtain ⟨x, y, hxy⟩ := exists_pair_ne V
      have hnadj : ¬ G.Adj x y := fun hadj ↦ by
        have hpos := Finset.card_pos.mpr ⟨y, (G.mem_neighborFinset x y).mpr hadj⟩
        rw [G.card_neighborFinset_eq_degree, hG.regular x] at hpos; omega
      simp [Nat.eq_zero_of_le_zero (hG.of_not_adj hxy hnadj ▸ hG.regular x ▸
        G.card_commonNeighbors_le_degree_left x y)]
  · obtain ⟨w, hw⟩ := Finset.card_pos.mp
      (by rwa [G.card_neighborFinset_eq_degree, hG.regular u₀] : 0 < (G.neighborFinset u₀).card)
    have hcard := Finset.card_le_card (show Set.toFinset (G.commonNeighbors u₀ w) ⊆
        (G.neighborFinset u₀).erase w from fun z hz ↦ by
      rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors] at hz
      exact Finset.mem_erase.mpr ⟨hz.2.ne', (G.mem_neighborFinset u₀ z).mpr hz.1⟩)
    rw [Set.toFinset_card, hG.of_adj u₀ w ((G.mem_neighborFinset u₀ w).mp hw),
      Finset.card_erase_of_mem hw, G.card_neighborFinset_eq_degree, hG.regular u₀] at hcard
    have hnat : ((k * (k - ℓ - 1) : ℕ) : ℤ) = (((v - k - 1) * μ : ℕ) : ℤ) := by
      exact_mod_cast SimpleGraph.IsSRGWith.param_eq G hG hv_pos
    push_cast at hnat
    rw [show ((k - ℓ - 1 : ℕ) : ℤ) = (k : ℤ) - (ℓ : ℤ) - 1 by omega,
      show ((v - k - 1 : ℕ) : ℤ) = (v : ℤ) - (k : ℤ) - 1 by omega] at hnat; linarith

/-- Exact adjacency spectrum and eigenvalue multiplicities of a connected non-complete strongly
regular graph ($0 < \mu$ and $k + 1 < v$), with the repaired $+$-sign in the multiplicity
numerators $2k + (v - 1)(\ell - \mu)$. -/
theorem srg_spectrum_summary {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v k ℓ μ : ℕ} (hG : G.IsSRGWith v k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < v) :
    G.HasThreeEigenvalues (k : ℝ) (SimpleGraph.srgEigPos k ℓ μ) (SimpleGraph.srgEigNeg k ℓ μ) ∧
      G.eigenvalueMultiplicity (k : ℝ) = 1 ∧
      (G.eigenvalueMultiplicity (SimpleGraph.srgEigPos k ℓ μ) : ℝ) =
        1 / 2 * (((v : ℝ) - 1) - (2 * (k : ℝ) + ((v : ℝ) - 1) * ((ℓ : ℝ) - (μ : ℝ))) /
          Real.sqrt (SimpleGraph.srgDiscriminant k ℓ μ)) ∧
      (G.eigenvalueMultiplicity (SimpleGraph.srgEigNeg k ℓ μ) : ℝ) =
        1 / 2 * (((v : ℝ) - 1) + (2 * (k : ℝ) + ((v : ℝ) - 1) * ((ℓ : ℝ) - (μ : ℝ))) /
          Real.sqrt (SimpleGraph.srgDiscriminant k ℓ μ)) :=
  ⟨hG.hasThreeEigenvalues hμ hkn, hG.eigenvalueMultiplicity_k hμ hkn,
    hG.eigenvalueMultiplicity_srgEigPos_eq hμ hkn, hG.eigenvalueMultiplicity_srgEigNeg_eq hμ hkn⟩

/-- Recovery of the vertex count $v$, zero-trace relation, and common-neighbor parameters
$(\ell, \mu)$ from the spectrum of a connected non-complete strongly regular graph. -/
theorem srg_params_from_spectrum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v k ℓ μ : ℕ} (hG : G.IsSRGWith v k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < v) :
    v = 1 + G.eigenvalueMultiplicity (SimpleGraph.srgEigPos k ℓ μ) +
        G.eigenvalueMultiplicity (SimpleGraph.srgEigNeg k ℓ μ) ∧
      (k : ℝ) + (G.eigenvalueMultiplicity (SimpleGraph.srgEigPos k ℓ μ) : ℝ) *
          SimpleGraph.srgEigPos k ℓ μ +
        (G.eigenvalueMultiplicity (SimpleGraph.srgEigNeg k ℓ μ) : ℝ) *
          SimpleGraph.srgEigNeg k ℓ μ = 0 ∧
      (ℓ : ℝ) = (k : ℝ) + SimpleGraph.srgEigPos k ℓ μ * SimpleGraph.srgEigNeg k ℓ μ +
          SimpleGraph.srgEigPos k ℓ μ + SimpleGraph.srgEigNeg k ℓ μ ∧
      ((μ : ℝ) = (k : ℝ) + SimpleGraph.srgEigPos k ℓ μ * SimpleGraph.srgEigNeg k ℓ μ ∧
        (μ : ℝ) = (ℓ : ℝ) - SimpleGraph.srgEigPos k ℓ μ - SimpleGraph.srgEigNeg k ℓ μ) := by
  have hsum := SimpleGraph.srgEigPos_add_srgEigNeg k ℓ μ
  have hmul := SimpleGraph.srgEigPos_mul_srgEigNeg (hG.srgDiscriminant_pos hμ hkn).le
  refine ⟨(hG.sum_eigenvalueMultiplicity hμ hkn).symm, hG.trace_eigenvalueMultiplicity_eq hμ hkn,
    ?_, ?_, ?_⟩ <;> linarith

/-- The $5$-cycle $\mathrm{srg}(5, 2, 0, 1)$ refutes the minus-sign formula
$\frac{1}{2}\bigl((v - 1) - \frac{2k - (v - 1)(\ell - \mu)}{\sqrt{\Delta}}\bigr)$ for $m_1$. -/
theorem cycleGraph_five_multiplicity_minus_sign_counterexample :
    (SimpleGraph.cycleGraph 5).IsSRGWith 5 2 0 1 ∧ 0 < 1 ∧ 2 + 1 < 5 ∧
      ((SimpleGraph.cycleGraph 5).eigenvalueMultiplicity (SimpleGraph.srgEigPos 2 0 1) : ℝ) ≠
        1 / 2 * (((5 : ℝ) - 1) - (2 * (2 : ℝ) - ((5 : ℝ) - 1) * ((0 : ℝ) - (1 : ℝ))) /
          Real.sqrt (SimpleGraph.srgDiscriminant 2 0 1)) := by
  refine ⟨SimpleGraph.isSRGWith_cycleGraph_five, by decide, by decide, ?_⟩
  have heig : SimpleGraph.srgEigPos 2 0 1 = (Real.sqrt 5 - 1) / 2 := by
    rw [SimpleGraph.srgEigPos_def, SimpleGraph.srgDiscriminant_def]; norm_num; ring
  rw [heig, SimpleGraph.eigenvalueMultiplicity_cycleGraph_five_pos,
    show SimpleGraph.srgDiscriminant 2 0 1 = 5 by rw [SimpleGraph.srgDiscriminant_def]; norm_num]
  have hdiv_pos : (0 : ℝ) < 8 / Real.sqrt 5 :=
    div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  intro heq; linarith

/-- The $5$-cycle $\mathrm{srg}(5, 2, 0, 1)$ refutes the conflated identity
$v = 1 + m_1 \theta_1 + m_2 \theta_2$. -/
theorem cycleGraph_five_vertex_trace_formula_counterexample :
    (SimpleGraph.cycleGraph 5).IsSRGWith 5 2 0 1 ∧ 0 < 1 ∧ 2 + 1 < 5 ∧
      (5 : ℝ) ≠ 1 + ((SimpleGraph.cycleGraph 5).eigenvalueMultiplicity
          (SimpleGraph.srgEigPos 2 0 1) : ℝ) * SimpleGraph.srgEigPos 2 0 1 +
        ((SimpleGraph.cycleGraph 5).eigenvalueMultiplicity
          (SimpleGraph.srgEigNeg 2 0 1) : ℝ) * SimpleGraph.srgEigNeg 2 0 1 := by
  refine ⟨SimpleGraph.isSRGWith_cycleGraph_five, by decide, by decide, ?_⟩
  have htr := SimpleGraph.isSRGWith_cycleGraph_five.trace_eigenvalueMultiplicity_eq
    (by decide) (by decide)
  intro heq; linarith

private lemma eq_srgEig_of_hasThreeEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ} {θ₁ θ₂ : ℝ}
    (hG : G.IsSRGWith v k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < v)
    (hspec : G.HasThreeEigenvalues (k : ℝ) θ₁ θ₂) :
    θ₁ = SimpleGraph.srgEigPos k ℓ μ ∧ θ₂ = SimpleGraph.srgEigNeg k ℓ μ := by
  have hcanon := hG.hasThreeEigenvalues hμ hkn
  rcases hcanon.mem_spectrum_imp θ₁ hspec.mem_θ₁ with hk1 | hr1 | hs1 <;>
    rcases hcanon.mem_spectrum_imp θ₂ hspec.mem_θ₂ with hk2 | hr2 | hs2 <;>
    first | exact ⟨hr1, hs2⟩ | linarith [hspec.lt_left, hspec.lt_right, hcanon.lt_left]

/-- Direct algebraic characterization: $\theta_1 = -\theta_2$ for `SimpleGraph.srgEigPos` and
`SimpleGraph.srgEigNeg` holds if and only if $\ell = \mu$. -/
theorem srgEigPos_eq_neg_srgEigNeg_iff (k ℓ μ : ℕ) :
    SimpleGraph.srgEigPos k ℓ μ = -SimpleGraph.srgEigNeg k ℓ μ ↔ ℓ = μ := by
  have hsum := SimpleGraph.srgEigPos_add_srgEigNeg k ℓ μ
  refine ⟨fun hneg ↦ by exact_mod_cast (by linarith : (ℓ : ℝ) = (μ : ℝ)), fun hℓμ ↦ ?_⟩
  subst hℓμ; linarith

/-- For a connected non-complete strongly regular graph with three distinct eigenvalues
$k > \theta_1 > \theta_2$, $\ell = \mu$ holds if and only if $\theta_1 = -\theta_2$. -/
theorem srg_eq_params_iff_neg_eigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v k ℓ μ : ℕ} {θ₁ θ₂ : ℝ}
    (hG : G.IsSRGWith v k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < v)
    (hspec : G.HasThreeEigenvalues (k : ℝ) θ₁ θ₂) : ℓ = μ ↔ θ₁ = -θ₂ := by
  obtain ⟨rfl, rfl⟩ := eq_srgEig_of_hasThreeEigenvalues hG hμ hkn hspec
  exact (srgEigPos_eq_neg_srgEigNeg_iff k ℓ μ).symm

/-- Expressions for $\ell$ and $\mu$ in terms of $k$ and the non-principal SRG eigenvalues whenever
`SimpleGraph.srgDiscriminant k ℓ μ` is nonnegative. -/
theorem srg_lambda_mu_from_srgEig {k ℓ μ : ℕ} (hΔ : 0 ≤ SimpleGraph.srgDiscriminant k ℓ μ) :
    (ℓ : ℝ) = (k : ℝ) + SimpleGraph.srgEigPos k ℓ μ + SimpleGraph.srgEigNeg k ℓ μ +
        SimpleGraph.srgEigPos k ℓ μ * SimpleGraph.srgEigNeg k ℓ μ ∧
      (μ : ℝ) = (k : ℝ) + SimpleGraph.srgEigPos k ℓ μ * SimpleGraph.srgEigNeg k ℓ μ := by
  have hsum := SimpleGraph.srgEigPos_add_srgEigNeg k ℓ μ
  have hmul := SimpleGraph.srgEigPos_mul_srgEigNeg hΔ; constructor <;> linarith

/-- Recovery of $\ell$ and $\mu$ from $(k, \theta_1, \theta_2)$ for any connected non-complete
strongly regular graph with three distinct eigenvalues $k > \theta_1 > \theta_2$. -/
theorem srg_lambda_mu_from_hasThreeEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v k ℓ μ : ℕ} {θ₁ θ₂ : ℝ}
    (hG : G.IsSRGWith v k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < v)
    (hspec : G.HasThreeEigenvalues (k : ℝ) θ₁ θ₂) :
    (ℓ : ℝ) = (k : ℝ) + θ₁ + θ₂ + θ₁ * θ₂ ∧ (μ : ℝ) = (k : ℝ) + θ₁ * θ₂ := by
  obtain ⟨rfl, rfl⟩ := eq_srgEig_of_hasThreeEigenvalues hG hμ hkn hspec
  exact srg_lambda_mu_from_srgEig (hG.srgDiscriminant_pos hμ hkn).le

end GeneralSRG

section BooleanCayleySRG

private lemma zmod2_eq_zero_or_one_sr (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma add_self_zmod2_vec_sr {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 :=
  funext fun i ↦ CharTwo.add_self_eq_zero (x i)
private lemma add_cancel_left_zmod2_vec {n : ℕ} (u z : Fin n → ZMod 2) : u + (u + z) = z := by
  rw [← add_assoc, add_self_zmod2_vec_sr, zero_add]

/-- When $f(0) = 0$, the Boolean Cayley graph `boolCayleyGraph f` is regular of degree
`|(boolSupport f)|`. -/
theorem isRegularOfDegree_boolCayleyGraph {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf0 : f 0 = 0) : (boolCayleyGraph f).IsRegularOfDegree (boolSupport f).card := fun u ↦ by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun v _ ↦ u + v) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ add_left_cancel h) ?_
  · rw [SimpleGraph.mem_neighborFinset, boolCayleyGraph_adj_of_map_zero hf0] at hv
    exact mem_boolSupport_iff.mpr hv
  · intro z hz; refine ⟨u + z, ?_, add_cancel_left_zmod2_vec u z⟩
    rw [SimpleGraph.mem_neighborFinset, boolCayleyGraph_adj_of_map_zero hf0,
      add_cancel_left_zmod2_vec]; exact mem_boolSupport_iff.mp hz

private lemma card_commonNeighbors_eq_card_filter {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf0 : f 0 = 0) (u v : Fin n → ZMod 2) :
    Fintype.card ((boolCayleyGraph f).commonNeighbors u v) =
      (Finset.univ.filter fun z : Fin n → ZMod 2 ↦ f z = 1 ∧ f (z + (u + v)) = 1).card := by
  rw [← Set.toFinset_card]
  refine Finset.card_bij (fun w _ ↦ u + w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ add_left_cancel h) ?_
  · rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, boolCayleyGraph_adj_of_map_zero hf0,
      boolCayleyGraph_adj_of_map_zero hf0] at hw
    have hvw : v + w = (u + w) + (u + v) := by
      rw [← zero_add (v + w), ← add_self_zmod2_vec_sr u]; abel
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.1, hvw ▸ hw.2⟩
  · intro z hz; obtain ⟨_, hz1, hzd⟩ := Finset.mem_filter.mp hz
    refine ⟨u + z, ?_, add_cancel_left_zmod2_vec u z⟩
    rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, boolCayleyGraph_adj_of_map_zero hf0,
      boolCayleyGraph_adj_of_map_zero hf0, add_cancel_left_zmod2_vec,
      show v + (u + z) = z + (u + v) by abel]; exact ⟨hz1, hzd⟩

private lemma two_pow_mul_zmodAutoCorr {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (d : Fin n → ZMod 2) : (2 : ℝ) ^ n * BooleanFunction.zmodAutoCorr f d =
      (2 : ℝ) ^ n - 2 * ((Finset.univ.filter fun z ↦ f z ≠ f (z + d)).card : ℝ) := by
  have hinst : BooleanFunction.instFintypeZModCube (κ := Fin n) = Pi.instFintype :=
    Subsingleton.elim _ _
  rw [BooleanFunction.zmodAutoCorr_apply, @BooleanFunction.autoCorrG_eq_one_sub_two_mul_prob
    (Fin n → ZMod 2) _ BooleanFunction.instFintypeZModCube f d]
  have hcard : (@Fintype.card (Fin n → ZMod 2) BooleanFunction.instFintypeZModCube : ℝ) =
      (2 : ℝ) ^ n := by rw [hinst]; simp [Fintype.card_fin]
  have hfilt : (@Finset.univ (Fin n → ZMod 2) BooleanFunction.instFintypeZModCube).filter
      (fun z ↦ f z ≠ f (z + d)) = Finset.univ.filter (fun z ↦ f z ≠ f (z + d)) := by rw [hinst]
  rw [hcard, hfilt]; have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hpow]

/-- Common-neighbor count of any two vertices $u, v \in \mathbb{Z}_2^n$ in `boolCayleyGraph f`
($f(0) = 0$) in terms of the normalized autocorrelation $C_f(u + v)$:
$4\,|\mathrm{CN}(u, v)| = 4\,|\Omega_f| - 2^n + 2^n C_f(u + v)$. -/
theorem card_commonNeighbors_boolCayleyGraph_eq_autoCorr {n : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} (hf0 : f 0 = 0) (u v : Fin n → ZMod 2) :
    4 * (Fintype.card ((boolCayleyGraph f).commonNeighbors u v) : ℝ) =
      4 * ((boolSupport f).card : ℝ) - (2 : ℝ) ^ n +
        (2 : ℝ) ^ n * BooleanFunction.zmodAutoCorr f (u + v) := by
  let d : Fin n → ZMod 2 := u + v
  let a : (Fin n → ZMod 2) → ℝ := fun z ↦ if f z = 1 then 1 else 0
  have hsum_a : ∑ z, a z = ((boolSupport f).card : ℝ) := by
    simp only [a, Finset.sum_boole]; congr 2; ext z; simp [mem_boolSupport_iff]
  have hsum_shift : ∑ z, a (z + d) = ((boolSupport f).card : ℝ) :=
    hsum_a ▸ Finset.sum_bij (fun z _ ↦ z + d) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ add_right_cancel h)
      (fun y _ ↦ ⟨y + d, Finset.mem_univ _, by rw [add_assoc, add_self_zmod2_vec_sr, add_zero]⟩)
      (fun _ _ ↦ rfl)
  have hsum_both : ((Finset.univ.filter fun z ↦ f z = 1 ∧ f (z + d) = 1).card : ℝ) =
      ∑ z, a z * a (z + d) := by
    rw [← Finset.sum_boole]; refine Finset.sum_congr rfl fun z _ ↦ ?_; simp only [a]
    rcases zmod2_eq_zero_or_one_sr (f z) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one_sr (f (z + d)) with h2 | h2 <;> simp [h1, h2]
  have hsum_diff : ((Finset.univ.filter fun z ↦ f z ≠ f (z + d)).card : ℝ) =
      ∑ z, (a z + a (z + d) - 2 * (a z * a (z + d))) := by
    rw [← Finset.sum_boole]; refine Finset.sum_congr rfl fun z _ ↦ ?_; simp only [a]
    rcases zmod2_eq_zero_or_one_sr (f z) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one_sr (f (z + d)) with h2 | h2 <;> simp [h1, h2]; norm_num
  have hlin_sum : ∑ z, (a z + a (z + d) - 2 * (a z * a (z + d))) =
      2 * ((boolSupport f).card : ℝ) - 2 * ∑ z, a z * a (z + d) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_a, hsum_shift]; ring
  change 4 * (Fintype.card ((boolCayleyGraph f).commonNeighbors u v) : ℝ) =
    4 * ((boolSupport f).card : ℝ) - (2 : ℝ) ^ n + (2 : ℝ) ^ n * BooleanFunction.zmodAutoCorr f d
  rw [card_commonNeighbors_eq_card_filter hf0 u v, two_pow_mul_zmodAutoCorr f d, hsum_both,
    hsum_diff, hlin_sum]; ring

/-- For $n \ge 1$, every bent Boolean function $f : \mathbb{Z}_2^n \to \mathbb{Z}_2$ with $f(0) = 0$
satisfies $2^{n-2} \le |\Omega_f|$ and defines a strongly regular Cayley graph with parameters
$(2^n, |\Omega_f|, |\Omega_f| - 2^{n-2}, |\Omega_f| - 2^{n-2})$. -/
theorem isSRGWith_boolCayleyGraph_of_isBent_of_one_le {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsBent f) (hf0 : f 0 = 0) :
    2 ^ (n - 2) ≤ (boolSupport f).card ∧
      (boolCayleyGraph f).IsSRGWith (2 ^ n) (boolSupport f).card
        ((boolSupport f).card - 2 ^ (n - 2)) ((boolSupport f).card - 2 ^ (n - 2)) := by
  have hn2 : 2 ≤ n := by obtain ⟨m, rfl⟩ := hf.even; omega
  have hac := (BooleanFunction.isZModBent_iff_forall_ne_zero_zmodAutoCorr_eq_zero f).mp
    ((isBent_iff_isZModBent f).mp hf)
  have hpow_split : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ (n - 2) := by
    conv_lhs => rw [show n = 2 + (n - 2) by omega, pow_add]; norm_num
  have hcn_eq : ∀ {u v : Fin n → ZMod 2}, u ≠ v →
      (Fintype.card ((boolCayleyGraph f).commonNeighbors u v) : ℝ) =
        ((boolSupport f).card : ℝ) - (2 : ℝ) ^ (n - 2) := fun {u v} huv ↦ by
    have hd_ne : u + v ≠ 0 := fun h0 ↦ huv (by
      have h := congrArg (· + v) h0; simpa [add_assoc, add_self_zmod2_vec_sr] using h)
    have h4 := card_commonNeighbors_boolCayleyGraph_eq_autoCorr hf0 u v
    rw [hac (u + v) hd_ne, mul_zero, add_zero, hpow_split] at h4; linarith
  have he₀ : (0 : Fin n → ZMod 2) ≠ Pi.single ⟨0, hn⟩ 1 := fun h0 ↦ by
    simpa using congrFun h0 ⟨0, hn⟩
  have hle : 2 ^ (n - 2) ≤ (boolSupport f).card := by
    have h0 := hcn_eq he₀
    have hnn := Nat.cast_nonneg' (α := ℝ)
      (Fintype.card ((boolCayleyGraph f).commonNeighbors 0 (Pi.single ⟨0, hn⟩ 1)))
    exact_mod_cast (by linarith : (2 : ℝ) ^ (n - 2) ≤ ((boolSupport f).card : ℝ))
  have hcast : (((boolSupport f).card - 2 ^ (n - 2) : ℕ) : ℝ) =
      ((boolSupport f).card : ℝ) - (2 : ℝ) ^ (n - 2) := by
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]
  exact ⟨hle, { card := by simp [Fintype.card_fin]
                regular := isRegularOfDegree_boolCayleyGraph hf0
                of_adj := fun u v hadj ↦ by exact_mod_cast (hcn_eq hadj.ne).trans hcast.symm
                of_not_adj := fun u v hne _ ↦ by exact_mod_cast (hcn_eq hne).trans hcast.symm }⟩

/-- Every bent Boolean function $f : \mathbb{Z}_2^n \to \mathbb{Z}_2$ with $f(0) = 0$ defines a
strongly regular Cayley graph `boolCayleyGraph f` with $\lambda = \mu$. -/
theorem isSRG_boolCayleyGraph_of_isBent {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsBent f) (hf0 : f 0 = 0) :
    ∃ k c : ℕ, (boolCayleyGraph f).IsSRGWith (2 ^ n) k c c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, 0, { card := by simp
                    regular := fun u ↦ ?_
                    of_adj := fun u v hadj ↦ absurd (Subsingleton.elim u v) hadj.ne
                    of_not_adj := fun u v hne _ ↦ absurd (Subsingleton.elim u v) hne }⟩
    have hempty : (boolCayleyGraph f).neighborFinset u = ∅ := by ext v; simp [Subsingleton.elim u v]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hempty, Finset.card_empty]
  · exact ⟨(boolSupport f).card, (boolSupport f).card - 2 ^ (n - 2),
      (isSRGWith_boolCayleyGraph_of_isBent_of_one_le hn hf hf0).2⟩

private def cayleyEigenvalueInt {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (w : Fin n → ZMod 2) : ℤ :=
  ∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct w x).val * (f x).val
private lemma cast_cayleyEigenvalueInt_real {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (w : Fin n → ZMod 2) : (cayleyEigenvalueInt f w : ℝ) = ((cayleyEigenvalue f w : ℚ) : ℝ) := by
  rw [cayleyEigenvalue_def]
  simp only [cayleyEigenvalueInt, groupChar_def, Int.cast_sum, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
private lemma cayleyEigenvalueInt_zero {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    cayleyEigenvalueInt f 0 = ((boolSupport f).card : ℤ) := by
  simp only [cayleyEigenvalueInt, zero_dotProduct, ZMod.val_zero, pow_zero, one_mul]
  have hval : ∀ x, ((f x).val : ℤ) = if x ∈ boolSupport f then 1 else 0 := fun x ↦ by
    rcases zmod2_eq_zero_or_one_sr (f x) with hfx | hfx <;>
      simp [mem_boolSupport_iff, hfx, ZMod.val_one]
  simp_rw [hval, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
private lemma neg_one_pow_val_add (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by
  rcases zmod2_eq_zero_or_one_sr a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one_sr b with rfl | rfl <;> decide
private lemma sum_char_int_eq_zero_of_ne {n : ℕ} {z : Fin n → ZMod 2} (hz : z ≠ 0) :
    ∑ w : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct w z).val = 0 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, z i ≠ 0 := by
    by_contra hall; push Not at hall; exact hz (funext hall)
  have hzi : z i = 1 := (zmod2_eq_zero_or_one_sr (z i)).resolve_left hi
  let e : Fin n → ZMod 2 := Pi.single i 1
  have hshift : ∑ w, (-1 : ℤ) ^ (dotProduct (w + e) z).val = ∑ w, (-1 : ℤ) ^ (dotProduct w z).val :=
    Finset.sum_bij (fun w _ ↦ w + e) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ add_right_cancel h)
      (fun y _ ↦ ⟨y + e, Finset.mem_univ _, by rw [add_assoc, add_self_zmod2_vec_sr, add_zero]⟩)
      (fun _ _ ↦ rfl)
  have hneg : ∀ w, (-1 : ℤ) ^ (dotProduct (w + e) z).val = -((-1 : ℤ) ^ (dotProduct w z).val) :=
    fun w ↦ by
      rw [add_dotProduct, neg_one_pow_val_add, show dotProduct e z = 1 by simp [e, hzi],
        ZMod.val_one]; ring
  simp_rw [hneg, Finset.sum_neg_distrib] at hshift; omega
private lemma sum_cayleyEigenvalueInt_mul_char {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (y : Fin n → ZMod 2) :
    ∑ w, (-1 : ℤ) ^ (dotProduct w y).val * cayleyEigenvalueInt f w = (2 : ℤ) ^ n * (f y).val := by
  simp only [cayleyEigenvalueInt, Finset.mul_sum]; rw [Finset.sum_comm]
  have hpair : ∀ w x, (-1 : ℤ) ^ (dotProduct w y).val *
      ((-1 : ℤ) ^ (dotProduct w x).val * (f x).val) =
      (f x).val * (-1 : ℤ) ^ (dotProduct w (x + y)).val := fun w x ↦ by
    rw [dotProduct_add, neg_one_pow_val_add]; ring
  simp_rw [hpair, ← Finset.mul_sum]
  have hinner : ∀ x, (f x).val * (∑ w, (-1 : ℤ) ^ (dotProduct w (x + y)).val) =
      if x = y then (2 : ℤ) ^ n * (f y).val else 0 := fun x ↦ by
    by_cases hxy : x = y
    · subst hxy; simp [add_self_zmod2_vec_sr, Fintype.card_fin, mul_comm]
    · have hne : x + y ≠ 0 := fun h0 ↦ hxy (by
        have h := congrArg (· + y) h0; simpa [add_assoc, add_self_zmod2_vec_sr] using h)
      rw [sum_char_int_eq_zero_of_ne hne, mul_zero]; simp [hxy]
  simp_rw [hinner]; simp
private lemma cayleyEigenvalueInt_sq_of_srg {n k c : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf0 : f 0 = 0) (hG : (boolCayleyGraph f).IsSRGWith (2 ^ n) k c c)
    {w : Fin n → ZMod 2} (hw : w ≠ 0) : cayleyEigenvalueInt f w ^ 2 = (k : ℤ) - (c : ℤ) := by
  have hk := (hG.regular 0).symm.trans (isRegularOfDegree_boolCayleyGraph hf0 0)
  rw [sq, cayleyEigenvalueInt, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hshift : ∀ x, (∑ y, ((-1 : ℤ) ^ (dotProduct w x).val * (f x).val) *
      ((-1 : ℤ) ^ (dotProduct w y).val * (f y).val)) =
      ∑ d, (-1 : ℤ) ^ (dotProduct w d).val * (((f x).val : ℤ) * (f (x + d)).val) := fun x ↦ by
    refine Finset.sum_bij (fun y _ ↦ x + y) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ add_left_cancel h)
      (fun d _ ↦ ⟨x + d, Finset.mem_univ _, add_cancel_left_zmod2_vec x d⟩) fun y _ ↦ ?_
    rw [dotProduct_add, neg_one_pow_val_add, add_cancel_left_zmod2_vec]; ring
  simp_rw [hshift]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  have hcount : ∀ d, (∑ x, ((f x).val : ℤ) * (f (x + d)).val) =
      if d = 0 then (k : ℤ) else (c : ℤ) := fun d ↦ by
    have hboole : (∑ x, ((f x).val : ℤ) * (f (x + d)).val) =
        ((Finset.univ.filter fun x ↦ f x = 1 ∧ f (x + d) = 1).card : ℤ) := by
      rw [← Finset.sum_boole]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rcases zmod2_eq_zero_or_one_sr (f x) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one_sr (f (x + d)) with h2 | h2 <;> simp [h1, h2, ZMod.val_one]
    rw [hboole]; by_cases hd : d = 0
    · subst hd; simp only [add_zero, and_self, ↓reduceIte, hk, boolSupport_def]
      congr 2; ext x; rcases zmod2_eq_zero_or_one_sr (f x) with hx | hx <;> simp [hx]
    · simp only [hd, ↓reduceIte]
      have hcn := card_commonNeighbors_eq_card_filter hf0 0 d; rw [zero_add] at hcn; rw [← hcn]
      by_cases hadj : (boolCayleyGraph f).Adj 0 d
      · exact_mod_cast hG.of_adj 0 d hadj
      · exact_mod_cast hG.of_not_adj (Ne.symm hd) hadj
  have hterm : ∀ d, (-1 : ℤ) ^ (dotProduct w d).val * (∑ x, ((f x).val : ℤ) * (f (x + d)).val) =
      (-1 : ℤ) ^ (dotProduct d w).val * (c : ℤ) + if d = 0 then (k : ℤ) - (c : ℤ) else 0 := by
    intro d; rw [hcount d, dotProduct_comm]; by_cases hd : d = 0 <;> simp [hd]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_char_int_eq_zero_of_ne hw]; simp

private lemma srg_power_two_diophantine {n r m : ℕ} (hr : 1 ≤ r) (hrn : 2 * r < n)
    (heq : (m : ℤ) ^ 2 - (2 : ℤ) ^ (n - r) * (m : ℤ) + (2 : ℤ) ^ n - 1 = 0) :
    n = 2 * r + 2 ∧ ((m : ℤ) - (2 : ℤ) ^ (r + 1)) ^ 2 = 1 := by
  let a : ℕ := n - r - 1
  have h2nr : (2 : ℤ) ^ (n - r) = 2 * (2 : ℤ) ^ a := by
    rw [show n - r = 1 + a by omega, pow_add, pow_one]
  have hsq : ((m : ℤ) - (2 : ℤ) ^ a) ^ 2 = (2 : ℤ) ^ (2 * a) - (2 : ℤ) ^ n + 1 := by
    have h2a : ((2 : ℤ) ^ a) ^ 2 = (2 : ℤ) ^ (2 * a) := by rw [← pow_mul, mul_comm]
    linarith [show ((m : ℤ) - (2 : ℤ) ^ a) ^ 2 =
      (m : ℤ) ^ 2 - (2 * (2 : ℤ) ^ a) * (m : ℤ) + ((2 : ℤ) ^ a) ^ 2 by ring,
      show (2 * (2 : ℤ) ^ a) * (m : ℤ) = (2 : ℤ) ^ (n - r) * (m : ℤ) by rw [h2nr]]
  rcases lt_trichotomy (2 * a) n with hlt | heq_an | hgt
  · exfalso
    have hle1 : (2 : ℤ) ^ (2 * a) ≤ (2 : ℤ) ^ (n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2n : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
      conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
    linarith [sq_nonneg ((m : ℤ) - (2 : ℤ) ^ a),
      le_trans (by norm_num : (4 : ℤ) ≤ (2 : ℤ) ^ 2) (pow_le_pow_right₀ (by norm_num) (by omega) :
        (2 : ℤ) ^ 2 ≤ (2 : ℤ) ^ (n - 1))]
  · refine ⟨by omega, ?_⟩; rw [show r + 1 = a by omega, hsq, heq_an]; ring
  · exfalso; have hn5 : 5 ≤ n := by omega
    let u : ℕ := ((m : ℤ) - (2 : ℤ) ^ a).natAbs
    have hu_nat : u ^ 2 + 2 ^ n = 2 ^ (2 * a) + 1 := by
      exact_mod_cast (by linarith [Int.natAbs_sq ((m : ℤ) - (2 : ℤ) ^ a)] :
        (u : ℤ) ^ 2 + (2 : ℤ) ^ n = (2 : ℤ) ^ (2 * a) + 1)
    have h2n_ge := le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) hn5)
    have h2n_lt := Nat.pow_lt_pow_right (by decide : 1 < 2) hgt
    have hu_lt_a := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      (show u ^ 2 < (2 ^ a) ^ 2 by rw [← pow_mul, mul_comm]; omega)
    have ha_le : 2 ^ a ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hu_gt1 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega : 1 ^ 2 < u ^ 2)
    let q : ℕ := u / 2
    have hu_odd : u = 2 * q + 1 := by
      rcases (by omega : u % 2 = 0 ∨ u % 2 = 1) with hev | hodd
      · exfalso
        have hd1 : 2 ^ n = 2 * 2 ^ (n - 1) := by
          conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
        have hd2 : 2 ^ (2 * a) = 2 * 2 ^ (2 * a - 1) := by
          conv_lhs => rw [show 2 * a = 1 + (2 * a - 1) by omega, pow_add, pow_one]
        have hsq_even : u ^ 2 = 4 * q ^ 2 := by rw [show u = 2 * q by omega]; ring
        omega
      · omega
    have hsq_u : u ^ 2 = 4 * (q * (q + 1)) + 1 := by rw [hu_odd]; ring
    have hpow_n : 2 ^ n = 4 * 2 ^ (n - 2) := by
      (conv_lhs => rw [show n = 2 + (n - 2) by omega, pow_add]); ring
    have hpow_2a : 2 ^ (2 * a) = 4 * (2 ^ (n - 2) * 2 ^ (2 * a - n)) := by
      (conv_lhs => rw [show 2 * a = n + (2 * a - n) by omega, pow_add, hpow_n]); ring
    have hdvd_prod : 2 ^ (n - 2) ∣ q * (q + 1) :=
      ⟨2 ^ (2 * a - n) - 1, by rw [Nat.mul_sub_one]; omega⟩
    have hq_ge : 2 ^ (n - 2) ≤ q + 1 := by
      rcases (by omega : ¬ 2 ∣ q ∨ ¬ 2 ∣ (q + 1)) with hnq | hnq1
      · exact Nat.le_of_dvd (by omega) (((Nat.prime_two.coprime_iff_not_dvd.mpr hnq).pow_left
          (n - 2)).dvd_of_dvd_mul_left hdvd_prod)
      · exact le_trans (Nat.le_of_dvd (by omega) (((Nat.prime_two.coprime_iff_not_dvd.mpr
          hnq1).pow_left (n - 2)).dvd_of_dvd_mul_right hdvd_prod)) (by omega)
    omega

/-- Complete classification of loopless Boolean Cayley graphs ($f(0) = 0$) satisfying
$\mathrm{srg}(2^n, k, c, c)$: either $f$ is bent, or $k$ is one of the trivial imprimitive
valencies $0$, $1$, or $2^n - 1$. -/
theorem srg_eq_boolCayleyGraph_classification {n k c : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf0 : f 0 = 0) (hG : (boolCayleyGraph f).IsSRGWith (2 ^ n) k c c) :
    IsBent f ∨ k = 0 ∨ k = 1 ∨ k = 2 ^ n - 1 := by
  have hk_card := (hG.regular 0).symm.trans (isRegularOfDegree_boolCayleyGraph hf0 0)
  have hk_lt : k < 2 ^ n := hG.regular 0 ▸ hG.card ▸ (boolCayleyGraph f).degree_lt_card_verts 0
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact Or.inr (Or.inl rfl)
  have hn1 : 1 ≤ n := by rcases n with _ | n <;> simp_all
  let t : ℕ := (cayleyEigenvalueInt f (Pi.single ⟨0, hn1⟩ 1)).natAbs
  have hw₀ : (Pi.single ⟨0, hn1⟩ 1 : Fin n → ZMod 2) ≠ 0 :=
    fun h ↦ zero_ne_one (congrFun h ⟨0, hn1⟩).symm
  have ht_sq_int : (t : ℤ) ^ 2 = (k : ℤ) - (c : ℤ) :=
    (Int.natAbs_sq _).trans (cayleyEigenvalueInt_sq_of_srg hf0 hG hw₀)
  have hc_le_k : c ≤ k := by have := sq_nonneg (t : ℤ); omega
  have ht_sq_nat : t ^ 2 = k - c := by exact_mod_cast ht_sq_int.trans (Int.ofNat_sub hc_le_k).symm
  have hdvd_eig : ∀ w : Fin n → ZMod 2, w ≠ 0 → (t : ℤ) ∣ cayleyEigenvalueInt f w := fun w hw ↦ by
    have hsq_nat : (cayleyEigenvalueInt f w).natAbs ^ 2 = t ^ 2 := by
      exact_mod_cast (Int.natAbs_sq _).trans
        ((cayleyEigenvalueInt_sq_of_srg hf0 hG hw).trans ht_sq_int.symm)
    exact Int.natAbs_dvd_natAbs.mp ((Nat.pow_left_injective (by decide : 2 ≠ 0) hsq_nat) ▸ dvd_rfl)
  have ht_dvd_k : t ∣ k := by
    have hsum0 := sum_cayleyEigenvalueInt_mul_char f 0
    simp only [dotProduct_zero, ZMod.val_zero, pow_zero, one_mul, hf0, Nat.cast_zero,
      mul_zero] at hsum0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), cayleyEigenvalueInt_zero, ← hk_card]
      at hsum0
    exact Int.ofNat_dvd.mp ((show (k : ℤ) = -∑ w ∈ Finset.univ.erase 0, cayleyEigenvalueInt f w by
      linarith) ▸ dvd_neg.mpr (Finset.dvd_sum fun w hw ↦ hdvd_eig w (Finset.ne_of_mem_erase hw)))
  obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (hk_card ▸ hk_pos)
  have ht_dvd_2n : t ∣ 2 ^ n := by
    have hsum1 := sum_cayleyEigenvalueInt_mul_char f y₁
    rw [mem_boolSupport_iff.mp hy₁, ZMod.val_one, Nat.cast_one, mul_one] at hsum1
    have hdvd_all : (t : ℤ) ∣ ∑ w, (-1 : ℤ) ^ (dotProduct w y₁).val * cayleyEigenvalueInt f w :=
      Finset.dvd_sum fun w _ ↦ dvd_mul_of_dvd_right (by
        by_cases hw : w = 0
        · subst hw; rw [cayleyEigenvalueInt_zero, ← hk_card]; exact Int.ofNat_dvd.mpr ht_dvd_k
        · exact hdvd_eig w hw) _
    rw [hsum1] at hdvd_all; exact_mod_cast hdvd_all
  obtain ⟨r, _, hr_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ht_dvd_2n
  have h2r_lt : 2 * r < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by
    rw [mul_comm, pow_mul, ← hr_eq, ht_sq_nat]; omega)
  have hfund := srg_fundamental_eq (boolCayleyGraph f) hG; push_cast at hfund
  have htr : (t : ℤ) = (2 : ℤ) ^ r := by exact_mod_cast hr_eq
  have hc_sub : (c : ℤ) = (k : ℤ) - ((2 : ℤ) ^ r) ^ 2 := by
    linarith [ht_sq_int, show (t : ℤ) ^ 2 = ((2 : ℤ) ^ r) ^ 2 by rw [htr]]
  have hquad_k : (k : ℤ) ^ 2 - (2 : ℤ) ^ n * (k : ℤ) +
      ((2 : ℤ) ^ n - 1) * ((2 : ℤ) ^ r) ^ 2 = 0 := by rw [hc_sub] at hfund; linarith
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp only [pow_zero, one_pow, mul_one] at hquad_k
    rcases mul_eq_zero.mp (by linarith : ((k : ℤ) - 1) * ((k : ℤ) - ((2 : ℤ) ^ n - 1)) = 0)
      with hk1 | hkn
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · have hsub := Int.ofNat_sub (Nat.one_le_pow n 2 (by decide))
      exact Or.inr (Or.inr (Or.inr (by exact_mod_cast (by push_cast at hsub; linarith :
        (k : ℤ) = ((2 ^ n - 1 : ℕ) : ℤ)))))
  · obtain ⟨m, hm_eq⟩ := hr_eq ▸ ht_dvd_k
    have hk_int : (k : ℤ) = (m : ℤ) * (2 : ℤ) ^ r := by rw [hm_eq]; push_cast; ring
    have h2n_split : (2 : ℤ) ^ n = (2 : ℤ) ^ (n - r) * (2 : ℤ) ^ r := by
      rw [← pow_add, show n - r + r = n by omega]
    have hquad_m : (m : ℤ) ^ 2 - (2 : ℤ) ^ (n - r) * (m : ℤ) + (2 : ℤ) ^ n - 1 = 0 := by
      refine (mul_eq_zero.mp (?_ : _ * ((2 : ℤ) ^ r) ^ 2 = 0)).resolve_right (by positivity)
      calc ((m : ℤ) ^ 2 - (2 : ℤ) ^ (n - r) * (m : ℤ) + (2 : ℤ) ^ n - 1) * ((2 : ℤ) ^ r) ^ 2
          = ((m : ℤ) * (2 : ℤ) ^ r) ^ 2 -
              ((2 : ℤ) ^ (n - r) * (2 : ℤ) ^ r) * ((m : ℤ) * (2 : ℤ) ^ r) +
              ((2 : ℤ) ^ n - 1) * ((2 : ℤ) ^ r) ^ 2 := by ring
        _ = 0 := by rw [← hk_int, ← h2n_split]; exact hquad_k
    obtain ⟨hn_eq, hm_sq⟩ := srg_power_two_diophantine hr_pos h2r_lt hquad_m
    left; rw [isBent_iff_isZModBent, BooleanFunction.isZModBent_iff, Fintype.card_fin]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hrpow : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) / 2) = (2 : ℝ) ^ (r + 1) := by
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hn_eq,
        show ((2 * r + 2 : ℕ) : ℝ) + -((2 * r + 2 : ℕ) : ℝ) / 2 = ((r + 1 : ℕ) : ℝ) by
          push_cast; ring, Real.rpow_natCast]
    obtain ⟨hw0_eq, hwnz_eq⟩ := cayleyEigenvalue_eq_walsh f; intro w
    suffices hmul_eq : |(2 : ℝ) ^ n * BooleanFunction.zmodWalshTransform f w| = (2 : ℝ) ^ (r + 1) by
      rw [abs_mul, abs_of_pos hpow_pos, ← hrpow] at hmul_eq
      exact mul_left_cancel₀ hpow_pos.ne' hmul_eq
    by_cases hw : w = 0
    · subst hw
      rw [← cast_cayleyEigenvalueInt_real, cayleyEigenvalueInt_zero, ← hk_card, Int.cast_natCast]
        at hw0_eq
      have hlin : (2 : ℝ) ^ n * BooleanFunction.zmodWalshTransform f 0 =
          ((2 : ℝ) ^ (r + 1) - (m : ℝ)) * (2 : ℝ) ^ (r + 1) := by
        have hk_real : (k : ℝ) = (m : ℝ) * (2 : ℝ) ^ r := by exact_mod_cast hk_int
        have hn_real : (2 : ℝ) ^ n = (2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (r + 1) := by
          rw [hn_eq, ← pow_add, show (r + 1) + (r + 1) = 2 * r + 2 by omega]
        rw [show (2 : ℝ) ^ n * BooleanFunction.zmodWalshTransform f 0 = (2 : ℝ) ^ n - 2 * (k : ℝ)
          by linarith, hn_real, hk_real,
          show (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r by rw [pow_succ']]; ring
      have h1 : ((m : ℝ) - (2 : ℝ) ^ (r + 1)) ^ 2 = 1 := by exact_mod_cast hm_sq
      have habs_one : |(2 : ℝ) ^ (r + 1) - (m : ℝ)| = 1 := by
        simpa using abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp
          (by linarith [show ((2 : ℝ) ^ (r + 1) - (m : ℝ)) ^ 2 = ((m : ℝ) - (2 : ℝ) ^ (r + 1)) ^ 2
            by ring] : ((2 : ℝ) ^ (r + 1) - (m : ℝ)) ^ 2 = 1 ^ 2))
      rw [hlin, abs_mul, habs_one, one_mul, abs_of_pos (by positivity)]
    · have hw_eq := hwnz_eq w hw; rw [← cast_cayleyEigenvalueInt_real] at hw_eq
      have hint : cayleyEigenvalueInt f w ^ 2 = ((2 : ℤ) ^ r) ^ 2 :=
        (cayleyEigenvalueInt_sq_of_srg hf0 hG hw).trans (ht_sq_int.symm.trans (by rw [htr]))
      have heig_sq : (cayleyEigenvalueInt f w : ℝ) ^ 2 = ((2 : ℝ) ^ r) ^ 2 := by exact_mod_cast hint
      have heig_abs : |(cayleyEigenvalueInt f w : ℝ)| = (2 : ℝ) ^ r := by
        simpa [abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)] using
          abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp heig_sq)
      rw [show (2 : ℝ) ^ n * BooleanFunction.zmodWalshTransform f w =
        -2 * (cayleyEigenvalueInt f w : ℝ) by linarith,
        abs_mul, show |(-2 : ℝ)| = 2 by norm_num, heig_abs, ← pow_succ']

/-- Any nontrivial loopless Boolean Cayley graph ($f(0) = 0$ and $1 < k < 2^n - 1$) satisfying
$\mathrm{srg}(2^n, k, c, c)$ arises from a bent Boolean function. -/
theorem isBent_of_nontrivial_srg_boolCayleyGraph {n k c : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf0 : f 0 = 0) (hk1 : 1 < k) (hk2 : k < 2 ^ n - 1)
    (hG : (boolCayleyGraph f).IsSRGWith (2 ^ n) k c c) : IsBent f := by
  rcases srg_eq_boolCayleyGraph_classification hf0 hG with hf | rfl | rfl | rfl <;>
    first | exact hf | omega

/-- For any bent Boolean function $f : \mathbb{Z}_2^n \to \mathbb{Z}_2$, twice the support size
satisfies $2 |\Omega_f| = 2^n + 2^{n/2}$ or $2 |\Omega_f| = 2^n - 2^{n/2}$. -/
theorem bent_two_mul_card_boolSupport_eq {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsBent f) :
    2 * (boolSupport f).card = 2 ^ n + 2 ^ (n / 2) ∨
      2 * (boolSupport f).card = 2 ^ n - 2 ^ (n / 2) := by
  obtain ⟨m, rfl⟩ := hf.even; rw [show (m + m) / 2 = m by omega]
  have hle : 2 ^ m ≤ 2 ^ (m + m) := Nat.pow_le_pow_right (by decide) (by omega)
  have hw0 := (cayleyEigenvalue_eq_walsh f).1
  rw [← cast_cayleyEigenvalueInt_real, cayleyEigenvalueInt_zero, Int.cast_natCast] at hw0
  have hbent0 := (BooleanFunction.isZModBent_iff.mp ((isBent_iff_isZModBent f).mp hf)) 0
  rw [Fintype.card_fin] at hbent0
  have hrpow : (2 : ℝ) ^ (m + m) * (2 : ℝ) ^ (-((m + m : ℕ) : ℝ) / 2) = (2 : ℝ) ^ m := by
    rw [← Real.rpow_natCast (2 : ℝ) (m + m), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show ((m + m : ℕ) : ℝ) + -((m + m : ℕ) : ℝ) / 2 = (m : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have habs : |(2 : ℝ) ^ (m + m) - 2 * ((boolSupport f).card : ℝ)| = (2 : ℝ) ^ m := by
    rw [show (2 : ℝ) ^ (m + m) - 2 * ((boolSupport f).card : ℝ) =
      (2 : ℝ) ^ (m + m) * BooleanFunction.zmodWalshTransform f 0 by linarith,
      abs_mul, abs_of_pos (by positivity), hbent0, hrpow]
  rcases abs_eq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m) |>.mp habs with hpos | hneg
  · right
    have hcast : (((2 ^ (m + m) - 2 ^ m : ℕ)) : ℝ) = (2 : ℝ) ^ (m + m) - (2 : ℝ) ^ m := by
      rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact_mod_cast (by linarith : 2 * ((boolSupport f).card : ℝ) =
      (2 : ℝ) ^ (m + m) - (2 : ℝ) ^ m).trans hcast.symm
  · exact Or.inl (by exact_mod_cast (by linarith :
      2 * ((boolSupport f).card : ℝ) = (2 : ℝ) ^ (m + m) + (2 : ℝ) ^ m))

private lemma bent_card_bounds_of_three_le {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsBent f) (hn : 3 ≤ n) :
    2 ^ (n - 2) < (boolSupport f).card ∧ 0 < 2 ^ (n - 2) ∧ (boolSupport f).card + 1 < 2 ^ n := by
  obtain ⟨m, rfl⟩ := hf.even
  have h1 : 2 ^ (m + m) = 4 * 2 ^ (m + m - 2) := by
    (conv_lhs => rw [show m + m = 2 + (m + m - 2) by omega, pow_add]); ring
  have h2 : 2 ^ m < 2 * 2 ^ (m + m - 2) := by
    rw [show 2 * 2 ^ (m + m - 2) = 2 ^ (m + m - 1) by
      rw [← pow_succ', show m + m - 2 + 1 = m + m - 1 by omega]]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have h3 : 4 ≤ 2 ^ (m + m - 2) :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  have h4 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hd := bent_two_mul_card_boolSupport_eq hf; rw [show (m + m) / 2 = m by omega] at hd
  rcases hd with hplus | hminus <;> exact ⟨by omega, by omega, by omega⟩

/-- Exact equivalence between bentness in dimension $n \ge 3$ and nontrivial strongly regular
Boolean Cayley graphs ($1 < k < 2^n - 1$ and $\lambda = \mu = c$) for loopless $f(0) = 0$. -/
theorem isBent_iff_nontrivial_srg_boolCayleyGraph {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf0 : f 0 = 0) : (IsBent f ∧ 3 ≤ n) ↔
      ∃ k c : ℕ, 1 < k ∧ k < 2 ^ n - 1 ∧ (boolCayleyGraph f).IsSRGWith (2 ^ n) k c c := by
  refine ⟨fun ⟨hf, hn⟩ ↦ ?_, fun ⟨k, c, hk1, hk2, hG⟩ ↦ ?_⟩
  · obtain ⟨hc1, hc2, hc3⟩ := bent_card_bounds_of_three_le hf hn
    exact ⟨(boolSupport f).card, (boolSupport f).card - 2 ^ (n - 2), by omega, by omega,
      (isSRGWith_boolCayleyGraph_of_isBent_of_one_le (by omega) hf hf0).2⟩
  · have hf := isBent_of_nontrivial_srg_boolCayleyGraph hf0 hk1 hk2 hG
    refine ⟨hf, ?_⟩; by_contra hn_lt
    have hk_card := (hG.regular 0).symm.trans (isRegularOfDegree_boolCayleyGraph hf0 0)
    obtain ⟨m, rfl⟩ := hf.even
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · omega
    · rcases bent_two_mul_card_boolSupport_eq hf with hplus | hminus <;> omega

/-- For $n \ge 3$ and $f(0) = 0$, $f$ is bent if and only if `boolCayleyGraph f` is a primitive
strongly regular graph with $\lambda = \mu$. -/
theorem isBent_iff_isPrimitiveSRG_boolCayleyGraph {n : ℕ} (hn : 3 ≤ n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hf0 : f 0 = 0) :
    IsBent f ↔
      ∃ k c : ℕ, PaperLib.SimpleGraph.IsPrimitiveSRG (boolCayleyGraph f) (2 ^ n) k c c := by
  refine ⟨fun hf ↦ ?_, fun ⟨k, c, hprim⟩ ↦ ?_⟩
  · obtain ⟨hc1, hc2, hc3⟩ := bent_card_bounds_of_three_le hf hn
    exact ⟨(boolSupport f).card, (boolSupport f).card - 2 ^ (n - 2),
      (PaperLib.SimpleGraph.isPrimitiveSRG_iff_param _ _ _ _ _).mpr
        ⟨(isSRGWith_boolCayleyGraph_of_isBent_of_one_le (by omega) hf hf0).2,
          by omega, by omega, hc3⟩⟩
  · obtain ⟨hG, _, _, _⟩ := (PaperLib.SimpleGraph.isPrimitiveSRG_iff_param _ _ _ _ _).mp hprim
    exact isBent_of_nontrivial_srg_boolCayleyGraph hf0 (by omega) (by omega) hG

private lemma card_cn_boolCayleyGraph_filter {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (u v : Fin n → ZMod 2) : Fintype.card ((boolCayleyGraph f).commonNeighbors u v) =
      (Finset.univ.filter fun w ↦ (u ≠ w ∧ f (u + w) = 1) ∧ (v ≠ w ∧ f (v + w) = 1)).card := by
  rw [← Set.toFinset_card]; congr 1; ext w
  simp [SimpleGraph.mem_commonNeighbors, boolCayleyGraph_adj]

/-- The disconnected Boolean Cayley graph on $\mathbb{Z}_2^2$ of $f(x) = x_0 x_1$ satisfies
$\mathrm{srg}(4, 1, 0, 0)$ while its principal eigenvalue $k = 1$ has multiplicity $\neq 1$,
confirming the connectedness guard $0 < \mu$ in `srg_spectrum_summary`. -/
theorem disconnected_srg_fin2_multiplicity_counterexample :
    (boolCayleyGraph (fun x : Fin 2 → ZMod 2 ↦ x 0 * x 1)).IsSRGWith 4 1 0 0 ∧
      (boolCayleyGraph (fun x : Fin 2 → ZMod 2 ↦ x 0 * x 1)).eigenvalueMultiplicity 1 ≠ 1 := by
  let f : (Fin 2 → ZMod 2) → ZMod 2 := fun x ↦ x 0 * x 1
  have hcard : (boolSupport f).card = 1 := by rw [boolSupport_def]; decide
  have hcn : ∀ u v : Fin 2 → ZMod 2, u ≠ v →
      (Finset.univ.filter fun w ↦ (u ≠ w ∧ f (u + w) = 1) ∧ (v ≠ w ∧ f (v + w) = 1)).card = 0 :=
    by decide
  refine ⟨{ card := by decide
            regular := fun u ↦ (isRegularOfDegree_boolCayleyGraph (by decide) u).trans hcard
            of_adj := fun u v hadj ↦
              (card_cn_boolCayleyGraph_filter f u v).trans (hcn u v hadj.ne)
            of_not_adj := fun u v hne _ ↦
              (card_cn_boolCayleyGraph_filter f u v).trans (hcn u v hne) }, ?_⟩
  rw [← SimpleGraph.finrank_adjEuclideanEigenspace_eq_eigenvalueMultiplicity]
  let ones : Fin 2 → ZMod 2 := fun _ ↦ 1
  have hadj_eq : ∀ u w : Fin 2 → ZMod 2, (u ≠ w ∧ f (u + w) = 1) ↔ w = u + ones := by decide
  have hnbhd : ∀ u, (boolCayleyGraph f).neighborFinset u = {u + ones} := fun u ↦ by
    ext w; simp [boolCayleyGraph_adj, hadj_eq]
  let v₁ : EuclideanSpace ℝ (Fin 2 → ZMod 2) := WithLp.toLp 2 fun u ↦ if u 0 = u 1 then 1 else 0
  let v₂ : EuclideanSpace ℝ (Fin 2 → ZMod 2) := WithLp.toLp 2 fun u ↦ if u 0 = u 1 then 0 else 1
  have hv₁ : v₁ ∈ (boolCayleyGraph f).adjEuclideanEigenspace 1 := by
    rw [SimpleGraph.mem_adjEuclideanEigenspace_iff, one_smul]
    ext u; rw [SimpleGraph.adjMatrix_mulVec_apply, hnbhd u, Finset.sum_singleton]; simp [v₁, ones]
  have hv₂ : v₂ ∈ (boolCayleyGraph f).adjEuclideanEigenspace 1 := by
    rw [SimpleGraph.mem_adjEuclideanEigenspace_iff, one_smul]
    ext u; rw [SimpleGraph.adjMatrix_mulVec_apply, hnbhd u, Finset.sum_singleton]; simp [v₂, ones]
  have hli : LinearIndependent ℝ (![⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩] :
      Fin 2 → (boolCayleyGraph f).adjEuclideanEigenspace 1) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hval := congrArg (WithLp.ofLp ∘ Subtype.val) hc
    simp only [Function.comp_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      at hval
    have hc0 : c 0 = 0 := by simpa [v₁, v₂] using congrFun hval 0
    have hc1 : c 1 = 0 := by
      simpa [v₁, v₂, (by decide : (1 : ZMod 2) ≠ 0)] using congrFun hval (Pi.single 0 1)
    fin_cases i <;> assumption
  have hle : 2 ≤ Module.finrank ℝ ((boolCayleyGraph f).adjEuclideanEigenspace 1) := by
    simpa using hli.fintype_card_le_finrank
  dsimp only [f] at hle; omega

/-- The bent Boolean function $f(x) = x_0 x_1 + x_2 x_3 + 1$ on $\mathbb{Z}_2^4$ satisfies
$f(0) = 1$, and its loopless Cayley graph is $\mathrm{srg}(16, 9, 4, 6)$, which is not of the form
$\mathrm{srg}(16, k, c, c)$ ($\lambda \neq \mu$). -/
theorem bent_loop_counterexample_fin4 :
    let f : (Fin 4 → ZMod 2) → ZMod 2 := fun x ↦ x 0 * x 1 + x 2 * x 3 + 1
    IsBent f ∧ f 0 = 1 ∧ (boolCayleyGraph f).IsSRGWith 16 9 4 6 ∧
      ¬ ∃ k c : ℕ, (boolCayleyGraph f).IsSRGWith 16 k c c := by
  intro f
  have h8 : ∀ u : Fin 4 → ZMod 2, u ≠ 0 →
      (Finset.univ.filter fun x ↦ f x ≠ f (x + u)).card = 8 := by decide
  have hf : IsBent f := by
    rw [isBent_iff_isZModBent, BooleanFunction.isZModBent_iff_forall_ne_zero_zmodAutoCorr_eq_zero]
    intro u hu; have hac := two_pow_mul_zmodAutoCorr f u; rw [h8 u hu] at hac; norm_num at hac
    linarith
  have hreg_eq : ∀ u, (Finset.univ.filter fun v ↦ u ≠ v ∧ f (u + v) = 1).card = 9 := by decide
  have hcn_eq : ∀ u v : Fin 4 → ZMod 2, u ≠ v →
      (Finset.univ.filter fun w ↦ (u ≠ w ∧ f (u + w) = 1) ∧ (v ≠ w ∧ f (v + w) = 1)).card =
        if f (u + v) = 1 then 4 else 6 := by decide
  have hG : (boolCayleyGraph f).IsSRGWith 16 9 4 6 :=
    { card := by decide
      regular := fun u ↦ by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hreg_eq u]; congr 1
        ext v; simp [boolCayleyGraph_adj]
      of_adj := fun u v hadj ↦ by
        obtain ⟨hne, hf1⟩ := (boolCayleyGraph_adj f u v).mp hadj
        rw [card_cn_boolCayleyGraph_filter, hcn_eq u v hne, hf1]; rfl
      of_not_adj := fun u v hne hnadj ↦ by
        have hf0' : f (u + v) ≠ 1 := fun hf1 ↦ hnadj ((boolCayleyGraph_adj f u v).mpr ⟨hne, hf1⟩)
        rw [card_cn_boolCayleyGraph_filter, hcn_eq u v hne]; simp [hf0'] }
  refine ⟨hf, by decide, hG, fun ⟨k, c, hc⟩ ↦ ?_⟩
  let u₂ : Fin 4 → ZMod 2 := fun i ↦ if i = 0 ∨ i = 1 then 1 else 0
  have hadj : (boolCayleyGraph f).Adj 0 (Pi.single 0 1) :=
    (boolCayleyGraph_adj f 0 _).mpr (by decide)
  have hnadj : ¬ (boolCayleyGraph f).Adj 0 u₂ := mt (boolCayleyGraph_adj f 0 u₂).mp (by decide)
  have h4 := (hG.of_adj 0 (Pi.single 0 1) hadj).symm.trans (hc.of_adj 0 (Pi.single 0 1) hadj)
  have h6 := (hG.of_not_adj (by decide : (0 : Fin 4 → ZMod 2) ≠ u₂) hnadj).symm.trans
    (hc.of_not_adj (by decide) hnadj)
  omega

/-- The indicator $f = \mathbf{1}_{\{e_0\}}$ on $\mathbb{Z}_2^4$ satisfies $f(0) = 0$ and defines
the imprimitive matching Cayley graph $\mathrm{srg}(16, 1, 0, 0)$ ($\lambda = \mu = 0$), while $f$
is not bent. -/
theorem imprimitive_matching_counterexample_fin4 :
    let f : (Fin 4 → ZMod 2) → ZMod 2 := fun x ↦ if x = Pi.single 0 1 then 1 else 0
    f 0 = 0 ∧ (boolCayleyGraph f).IsSRGWith 16 1 0 0 ∧ ¬ IsBent f := by
  intro f
  have hf0 : f 0 = 0 := by decide
  have hcard : (boolSupport f).card = 1 := by rw [boolSupport_def]; decide
  have hcn : ∀ u v : Fin 4 → ZMod 2, u ≠ v →
      (Finset.univ.filter fun w ↦ (u ≠ w ∧ f (u + w) = 1) ∧ (v ≠ w ∧ f (v + w) = 1)).card = 0 :=
    by decide
  refine ⟨hf0,
    { card := by decide
      regular := fun u ↦ (isRegularOfDegree_boolCayleyGraph hf0 u).trans hcard
      of_adj := fun u v hadj ↦ (card_cn_boolCayleyGraph_filter f u v).trans (hcn u v hadj.ne)
      of_not_adj := fun u v hne _ ↦ (card_cn_boolCayleyGraph_filter f u v).trans (hcn u v hne) },
    fun hbent ↦ ?_⟩
  have hgt := (bent_card_bounds_of_three_le hbent (by decide)).1; omega

end BooleanCayleySRG
end Papers.arxiv_2212_11325
