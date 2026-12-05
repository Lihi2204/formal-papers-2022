module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huangjun Zhu, Yunting Li, Tianyi Chen,
   "Efficient Verification of Ground States of Frustration-Free Hamiltonians", arXiv:2206.15292
   (v1), https://arxiv.org/abs/2206.15292, DOI: https://doi.org/10.22331/q-2024-01-10-1221.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_15292.VerificationGap

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Edge-Coloring Verification Protocols (Theorem 2 and Two-Local Corollaries)

This module formalizes Section 4.4 of Zhu, Li, and Chen
(`arXiv:2206.15292v1`) under standard Lean axioms: edge-coloring probability weights
`p_l = |M_l| / |E|`, Theorem 2 giving the spectral gap lower bound
`ν_E γ / |E| ≤ ν(Ω(M, p))`, exact saturation on singleton colorings with homogeneous bond
protocols, and 2-local simple-graph corollaries via the handshaking lemma.

## Main declarations

- `edgeColoringWeights`, `edgeColoringWeights_nonneg`, `sum_edgeColoringWeights_eq_one`:
  edge-coloring probability weights `p_l = |M_l| / |E|`.
- `coloringVerificationOp_loewnerLE`, `coloringVerificationOp_spectralGap_ge`: main Loewner
  inequality and spectral gap lower bound of Theorem 2.
- `coloringVerificationOp_spectralGap_eq_trivial`: exact saturation on singleton colorings with
  uniform homogeneous bond operators.
- `coloringVerificationOp_spectralGap_twoLocal_ge`: 2-local simple-graph bounds
  `2 ν_E γ / (n Δ) ≥ 2 ν_E γ / (n(n - 1))`.

## Source correspondence

- `\label{thm:SpectralGap2}`,
  `\label{sec:thm:SpectralGap2Proof}` (`EVGS.tex`):
  `edgeColoringWeights`, `coloringVerificationOp_loewnerLE`,
  `coloringVerificationOp_spectralGap_ge`, `coloringVerificationOp_spectralGap_eq_trivial`,
  `coloringVerificationOp_spectralGap_twoLocal_ge`.

## Formalization Notes

None.
-/

public section

open scoped Finset Hypergraph

namespace Papers.arxiv_2206_15292

section Theorem2ColoringProtocol

variable {V : Type*}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Edge-coloring probability weights `p_l = |M_l| / |E|`. -/
noncomputable def edgeColoringWeights (G : Hypergraph V) [Fintype E(G)]
    {m : ℕ} (M : Fin m → Set (Set V)) : Fin m → ℝ :=
  fun l ↦ ((edgeFinsetOfSet G (M l)).card : ℝ) / (Fintype.card E(G) : ℝ)

/-- Definitional unfolding of `edgeColoringWeights`. -/
lemma edgeColoringWeights_def (G : Hypergraph V) [Fintype E(G)]
    {m : ℕ} (M : Fin m → Set (Set V)) :
    edgeColoringWeights G M =
      fun l ↦ ((edgeFinsetOfSet G (M l)).card : ℝ) / (Fintype.card E(G) : ℝ) := by
  rfl

/-- Evaluation of `edgeColoringWeights`. -/
@[simp]
theorem edgeColoringWeights_apply (G : Hypergraph V) [Fintype E(G)]
    {m : ℕ} (M : Fin m → Set (Set V)) (l : Fin m) :
    edgeColoringWeights G M l =
      ((edgeFinsetOfSet G (M l)).card : ℝ) / (Fintype.card E(G) : ℝ) := by
  rfl

/-- Each edge-coloring weight is nonnegative. -/
theorem edgeColoringWeights_nonneg (G : Hypergraph V) [Fintype E(G)]
    {m : ℕ} (M : Fin m → Set (Set V)) (l : Fin m) :
    0 ≤ edgeColoringWeights G M l := by
  rw [edgeColoringWeights_apply]; positivity

/-- For any pairwise-disjoint matching cover of a nonempty hypergraph, the edge-coloring weights
sum to `1`. -/
theorem sum_edgeColoringWeights_eq_one (G : Hypergraph V) [Fintype E(G)] [Nonempty E(G)]
    {m : ℕ} {M : Fin m → Set (Set V)} (hM : IsHypergraphMatchingCover G m M)
    (hdisj : Pairwise fun l₁ l₂ ↦ Disjoint (M l₁) (M l₂)) :
    ∑ l : Fin m, edgeColoringWeights G M l = 1 := by
  let S : Fin m → Finset E(G) := fun l ↦ edgeFinsetOfSet G (M l)
  have hS_disj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint S := by
    intro l₁ _ l₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    exact Set.disjoint_left.mp (hdisj hne)
      ((mem_edgeFinsetOfSet G (M l₁) e).mp he₁) ((mem_edgeFinsetOfSet G (M l₂) e).mp he₂)
  have hbi : (Finset.univ : Finset (Fin m)).biUnion S = Finset.univ := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_edgeFinsetOfSet,
      iff_true, S]
    exact Set.mem_iUnion.mp (by rw [hM.2]; exact e.2)
  have hcard : ∑ l : Fin m, #(S l) = Fintype.card E(G) := by
    rw [← Finset.card_biUnion hS_disj, hbi, Finset.card_univ]
  have hE_pos : (0 : ℝ) < (Fintype.card E(G) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [edgeColoringWeights_apply, ← Finset.sum_div]
  have hsum_cast : (∑ l : Fin m, (#(S l) : ℝ)) = (Fintype.card E(G) : ℝ) := by exact_mod_cast hcard
  rw [hsum_cast, div_self hE_pos.ne']

section CompleteColoring

variable [CompleteSpace H]

private lemma re_inner_sub_proj_eq {Q Ω : H →L[ℂ] H} (hQ : IsOrthProj Q)
    (hΩ : IsSubspaceTest Q Ω) (x : H) :
    inner ℂ x ((Ω - Q) x) = inner ℂ ((1 - Q) x) (Ω ((1 - Q) x)) := by
  calc
    inner ℂ x ((Ω - Q) x) = inner ℂ x (((1 - Q) * Ω * (1 - Q)) x) := by
      rw [sub_proj_eq_comp_one_sub hQ hΩ]
    _ = inner ℂ x ((1 - Q).adjoint (Ω ((1 - Q) x))) := by rw [hQ.one_sub.1.adjoint_eq]; rfl
    _ = inner ℂ ((1 - Q) x) (Ω ((1 - Q) x)) := ContinuousLinearMap.adjoint_inner_right _ _ _

omit [CompleteSpace H] in
private lemma loewnerLE_sum_le_sum {ι : Type*} [Fintype ι] (f g : ι → (H →L[ℂ] H))
    (hfg : ∀ i : ι, loewnerLE (f i) (g i)) :
    loewnerLE (∑ i : ι, f i) (∑ i : ι, g i) := by
  intro x
  rw [← Finset.sum_sub_distrib]
  simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ hfg i x

variable [FiniteDimensional ℂ H]

/-- Main operator inequality for Theorem 2: `Ω(M, p) ≤ 1 - (ν_E / |E|) H` in the Loewner order. -/
theorem coloringVerificationOp_loewnerLE (G : Hypergraph V) [Fintype E(G)] [Nonempty E(G)]
    {ham : FrustrationFreeHam E(G) H} {Ω_bond : E(G) → (H →L[ℂ] H)}
    (hprot : IsLocalBondProtocol G ham Ω_bond) {m : ℕ} {M : Fin m → Set (Set V)}
    (hM : IsHypergraphMatchingCover G m M)
    (hdisj : Pairwise fun l₁ l₂ ↦ Disjoint (M l₁) (M l₂)) :
    loewnerLE (matchingVerificationOp G Ω_bond M (edgeColoringWeights G M))
      (1 - ((minBondSpectralGap G ham Ω_bond / (Fintype.card E(G) : ℝ)) : ℂ) • ham.op) := by
  let S : Fin m → Finset E(G) := fun l ↦ edgeFinsetOfSet G (M l)
  have hE_pos : (0 : ℝ) < (Fintype.card E(G) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ l : Fin m,
      loewnerLE ((edgeColoringWeights G M l : ℂ) • matchingTestOp G Ω_bond (M l))
        (((1 / (Fintype.card E(G) : ℝ) : ℝ) : ℂ) • ∑ e ∈ S l, Ω_bond e) := by
    intro l
    by_cases hne_l : (S l).Nonempty
    · have hc : ∀ e₁ ∈ (S l).toList, ∀ e₂ ∈ (S l).toList, e₁ ≠ e₂ →
          Commute (Ω_bond e₁) (Ω_bond e₂) := fun e₁ he₁ e₂ he₂ hne_e ↦
        hprot.commute_bond ((hM.1 l).2
          ((mem_edgeFinsetOfSet G (M l) e₁).mp (Finset.mem_toList.mp he₁))
          ((mem_edgeFinsetOfSet G (M l) e₂).mp (Finset.mem_toList.mp he₂))
          (Subtype.coe_ne_coe.mpr hne_e))
      have hamgm := (loewnerLE_prod_le_avg_of_commute Ω_bond (Finset.nodup_toList _)
        (by rw [Finset.length_toList]; exact Finset.card_pos.mpr hne_l)
        (fun e _ ↦ (hprot.isSubspaceTest_bond e).1)
        (fun e _ ↦ (hprot.isSubspaceTest_bond e).2.1)
        (fun e _ ↦ (hprot.isSubspaceTest_bond e).2.2.1) hc).1
      rw [Finset.length_toList, ← matchingTestOp_def, Finset.sum_map_toList] at hamgm
      have hsmul :=
        loewnerLE_smul_of_nonneg (c := 1 / (Fintype.card E(G) : ℝ)) (by positivity) hamgm
      have hleft :
          ((1 / (Fintype.card E(G) : ℝ) : ℝ) : ℂ) •
            (((#(S l) : ℕ) : ℂ) • matchingTestOp G Ω_bond (M l)) =
          (edgeColoringWeights G M l : ℂ) • matchingTestOp G Ω_bond (M l) := by
        rw [smul_smul, edgeColoringWeights_apply]; congr 1; push_cast; ring
      rwa [hleft] at hsmul
    · rw [Finset.not_nonempty_iff_eq_empty] at hne_l
      have h0 : edgeColoringWeights G M l = 0 := by
        rw [edgeColoringWeights_apply]; change ((#(S l) : ℝ) / (Fintype.card E(G) : ℝ)) = 0
        rw [hne_l]; simp
      rw [h0, Complex.ofReal_zero, zero_smul, hne_l, Finset.sum_empty, smul_zero]
      exact loewnerLE_refl 0
  have hS_disj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint S := by
    intro l₁ _ l₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    exact Set.disjoint_left.mp (hdisj hne)
      ((mem_edgeFinsetOfSet G (M l₁) e).mp he₁) ((mem_edgeFinsetOfSet G (M l₂) e).mp he₂)
  have hbi : (Finset.univ : Finset (Fin m)).biUnion S = Finset.univ := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_edgeFinsetOfSet,
      iff_true, S]
    exact Set.mem_iUnion.mp (by rw [hM.2]; exact e.2)
  have hstep1 :
      loewnerLE (matchingVerificationOp G Ω_bond M (edgeColoringWeights G M))
        (((1 / (Fintype.card E(G) : ℝ) : ℝ) : ℂ) • ∑ e : E(G), Ω_bond e) := by
    have h1 := loewnerLE_sum_le_sum _ _ hterm
    rw [← Finset.smul_sum, ← Finset.sum_biUnion hS_disj, hbi] at h1
    simpa [matchingVerificationOp_def, verificationOp_def] using h1
  have hbond : ∀ e : E(G),
      loewnerLE (Ω_bond e) (1 - (minBondSpectralGap G ham Ω_bond : ℂ) • ham.proj e) :=
    fun e ↦ by
      rw [show (1 : H →L[ℂ] H) - (minBondSpectralGap G ham Ω_bond : ℂ) • ham.proj e =
          (1 - ham.proj e) + (maxBondBeta G ham Ω_bond : ℂ) • ham.proj e by
        rw [minBondSpectralGap_def]; push_cast; rw [sub_smul, one_smul]; abel]
      exact bond_loewnerLE_proj_add_beta G hprot e
  have hstep2 :
      loewnerLE (((1 / (Fintype.card E(G) : ℝ) : ℝ) : ℂ) • ∑ e : E(G), Ω_bond e)
        (1 - ((minBondSpectralGap G ham Ω_bond / (Fintype.card E(G) : ℝ)) : ℂ) • ham.op) := by
    have hsm := loewnerLE_smul_of_nonneg (c := 1 / (Fintype.card E(G) : ℝ)) (by positivity)
      (loewnerLE_sum_le_sum _ _ hbond)
    have hrhs :
        ((1 / (Fintype.card E(G) : ℝ) : ℝ) : ℂ) •
            ∑ e : E(G), (1 - (minBondSpectralGap G ham Ω_bond : ℂ) • ham.proj e) =
          1 - ((minBondSpectralGap G ham Ω_bond / (Fintype.card E(G) : ℝ)) : ℂ) • ham.op := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Finset.smul_sum,
        ← FrustrationFreeHam.op_def, ← Nat.cast_smul_eq_nsmul ℂ, smul_sub, smul_smul, smul_smul,
        show ((1 / (Fintype.card E(G) : ℝ) : ℝ) : ℂ) * (Fintype.card E(G) : ℂ) = 1 by
          exact_mod_cast one_div_mul_cancel hE_pos.ne', one_smul,
        show ((1 / (Fintype.card E(G) : ℝ) : ℝ) : ℂ) * (minBondSpectralGap G ham Ω_bond : ℂ) =
          ((minBondSpectralGap G ham Ω_bond / (Fintype.card E(G) : ℝ)) : ℂ) by push_cast; ring]
    rwa [hrhs] at hsm
  exact loewnerLE_trans hstep1 hstep2

/-- Theorem 2 (`\label{thm:SpectralGap2}`, Eq. `\label{eq:SpectralGapColor}`): spectral gap lower
bound for edge-coloring verification protocols with edge-count weights `p_l = |M_l| / |E|`. -/
theorem coloringVerificationOp_spectralGap_ge (G : Hypergraph V) [Fintype E(G)] [Nonempty E(G)]
    {ham : FrustrationFreeHam E(G) H} {Ω_bond : E(G) → (H →L[ℂ] H)}
    (hprot : IsLocalBondProtocol G ham Ω_bond) {m : ℕ} {M : Fin m → Set (Set V)}
    (hM : IsHypergraphMatchingCover G m M)
    (hdisj : Pairwise fun l₁ l₂ ↦ Disjoint (M l₁) (M l₂)) :
    minBondSpectralGap G ham Ω_bond * ham.spectralGap / (Fintype.card E(G) : ℝ) ≤
      subspaceSpectralGap ham.groundProjector
        (matchingVerificationOp G Ω_bond M (edgeColoringWeights G M)) := by
  let Q₀ := ham.groundProjector
  let Ω := matchingVerificationOp G Ω_bond M (edgeColoringWeights G M)
  let νE := minBondSpectralGap G ham Ω_bond
  let E_card : ℝ := (Fintype.card E(G) : ℝ)
  have hQ₀ : IsOrthProj Q₀ := isOrthProj_starProjection ham.groundSpace
  have hΩ : IsSubspaceTest Q₀ Ω := isSubspaceTest_matchingVerificationOp G hprot hM.1
    (edgeColoringWeights_nonneg G M) (sum_edgeColoringWeights_eq_one G hM hdisj)
  have hE_pos : 0 < E_card := Nat.cast_pos.mpr Fintype.card_pos
  have hν_nn : 0 ≤ νE := (maxBondBeta_le_one G hprot).2
  have hν_le1 : νE ≤ 1 := by
    dsimp [νE]; rw [minBondSpectralGap_def]; linarith [maxBondBeta_nonneg G ham Ω_bond]
  have hγ_nn : 0 ≤ ham.spectralGap := Real.sInf_nonneg fun _ h ↦ h.1.le
  have hC_nn : 0 ≤ 1 - νE * ham.spectralGap / E_card := by
    by_cases hne : ham.groundProjector = 1
    · have h0 : ham.spectralGap = 0 := le_antisymm
        (not_lt.mp ((spectralGap_pos_iff_groundProjector_ne_one ham).not.mpr (not_not.mpr hne)))
        hγ_nn
      rw [h0]; norm_num
    · have hle : νE * ham.spectralGap ≤ 1 * E_card :=
        mul_le_mul hν_le1 (spectralGap_le_card ham hne) hγ_nn zero_le_one
      have hdiv : νE * ham.spectralGap / E_card ≤ 1 := (div_le_one hE_pos).mpr (by linarith)
      linarith
  have hle_op := coloringVerificationOp_loewnerLE G hprot hM hdisj
  have hbound : ∀ x : H,
      Complex.re (inner ℂ x ((Ω - Q₀) x)) ≤ (1 - νE * ham.spectralGap / E_card) * ‖x‖ ^ 2 := by
    intro x
    let y := (1 - Q₀) x
    have hy_orth : y ∈ ham.groundSpaceᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      change inner ℂ u ((1 - ham.groundSpace.starProjection) x) = 0
      rw [sub_apply, one_apply_eq_self]
      exact Submodule.inner_right_of_mem_orthogonal hu
        (ham.groundSpace.sub_starProjection_mem_orthogonal x)
    have hle_y := hle_op y
    simp only [sub_apply, one_apply_eq_self, smul_apply, inner_sub_right, inner_smul_right,
      Complex.sub_re] at hle_y
    rw [← Complex.ofReal_div, Complex.re_ofReal_mul] at hle_y
    have hyy : Complex.re (inner ℂ y y) = ‖y‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hgap_y : (νE / E_card) * (ham.spectralGap * ‖y‖ ^ 2) ≤
        (νE / E_card) * Complex.re (inner ℂ y (ham.op y)) :=
      mul_le_mul_of_nonneg_left (ham.spectralGap_mul_norm_sq_le hy_orth)
        (div_nonneg hν_nn hE_pos.le)
    have hy_le_x : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hQ₀.one_sub.norm_apply_le x) 2
    rw [re_inner_sub_proj_eq hQ₀ hΩ x]
    dsimp only [Ω, νE, E_card] at hgap_y ⊢
    rw [hyy] at hle_y
    have h1 : Complex.re (inner ℂ y
        (matchingVerificationOp G Ω_bond M (edgeColoringWeights G M) y)) ≤
        (1 - νE * ham.spectralGap / E_card) * ‖y‖ ^ 2 := by
      dsimp only [νE, E_card]
      nlinarith [show (minBondSpectralGap G ham Ω_bond / (Fintype.card E(G) : ℝ)) *
          (ham.spectralGap * ‖y‖ ^ 2) =
        (minBondSpectralGap G ham Ω_bond * ham.spectralGap / (Fintype.card E(G) : ℝ)) * ‖y‖ ^ 2
        by ring]
    exact h1.trans (mul_le_mul_of_nonneg_left hy_le_x hC_nn)
  linarith [(subspaceBeta_le_of_re_inner_le hQ₀ hΩ hC_nn hbound).2]

/-- Saturation of Theorem 2: when `M` is a singleton edge coloring and all bond verification
operators are homogeneous with parameter `β ∈ [0, 1)`, equality holds in
`coloringVerificationOp_spectralGap_ge`. -/
theorem coloringVerificationOp_spectralGap_eq_trivial (G : Hypergraph V) [Fintype E(G)]
    [Nonempty E(G)] {ham : FrustrationFreeHam E(G) H}
    {Ω_bond : E(G) → (H →L[ℂ] H)} {m : ℕ} {M : Fin m → Set (Set V)}
    (hM : IsHypergraphMatchingCover G m M)
    (hdisj : Pairwise fun l₁ l₂ ↦ Disjoint (M l₁) (M l₂))
    (hsing : ∀ l : Fin m, ∃ e : E(G), M l = {e.1})
    (hne : ham.groundProjector ≠ 1)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hΩ_bond : ∀ e : E(G), Ω_bond e = (1 - ham.proj e) + (β : ℂ) • ham.proj e) :
    matchingVerificationOp G Ω_bond M (edgeColoringWeights G M) =
        1 - ((minBondSpectralGap G ham Ω_bond / (Fintype.card E(G) : ℝ)) : ℂ) • ham.op ∧
      subspaceSpectralGap ham.groundProjector
        (matchingVerificationOp G Ω_bond M (edgeColoringWeights G M)) =
        minBondSpectralGap G ham Ω_bond * ham.spectralGap / (Fintype.card E(G) : ℝ) := by
  have hex_e0 : ∃ e₀ : E(G), ham.proj e₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne; ext x
    have hx : x ∈ ham.groundSpace := (Submodule.mem_iInf _).mpr fun e ↦ by
      change ham.proj e x = 0; rw [hall e, zero_apply]
    exact ham.groundSpace.starProjection_eq_self_iff.mpr hx
  obtain ⟨e₀, he₀⟩ := hex_e0
  have hnorm_e₀ : ‖ham.proj e₀‖ = 1 := by
    apply le_antisymm (ham.isOrthProj_proj e₀).norm_le_one
    obtain ⟨w, hw⟩ : ∃ w : H, ham.proj e₀ w ≠ 0 := by
      by_contra hall; push Not at hall; exact he₀ (ContinuousLinearMap.ext hall)
    have hle := (ham.proj e₀).le_opNorm (ham.proj e₀ w)
    rw [← mul_apply_eq_comp, DFunLike.congr_fun (ham.isOrthProj_proj e₀).2 w] at hle
    exact le_of_mul_le_mul_right (by simpa using hle) (norm_pos_iff.mpr hw)
  have hbeta_e : ∀ e : E(G), subspaceBeta (1 - ham.proj e) (Ω_bond e) = β * ‖ham.proj e‖ := by
    intro e; rw [subspaceBeta_def, hΩ_bond e, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hβ0]
  have hmaxβ : maxBondBeta G ham Ω_bond = β := by
    rw [maxBondBeta_def]
    simp only [Finset.univ_nonempty, ↓reduceDIte]
    apply le_antisymm
    · refine (Finset.sup'_le_iff _ _).mpr fun e _ ↦ ?_
      rw [hbeta_e e]; exact mul_le_of_le_one_right hβ0 (ham.isOrthProj_proj e).norm_le_one
    · have hle := Finset.le_sup' (fun e : E(G) ↦ subspaceBeta (1 - ham.proj e) (Ω_bond e))
        (Finset.mem_univ e₀)
      rwa [hbeta_e e₀, hnorm_e₀, mul_one] at hle
  have hν_eq : minBondSpectralGap G ham Ω_bond = 1 - β := by rw [minBondSpectralGap_def, hmaxβ]
  let eOf : Fin m → E(G) := fun l ↦ Classical.choose (hsing l)
  have hM_eq : ∀ l : Fin m, M l = {(eOf l).1} := fun l ↦ Classical.choose_spec (hsing l)
  have heOf_bij : Function.Bijective eOf := by
    refine ⟨fun l₁ l₂ h ↦ by_contra fun hne_l ↦ ?_, fun e ↦ ?_⟩
    · exact Set.disjoint_left.mp (hdisj hne_l)
        (by rw [hM_eq l₁]; exact Set.mem_singleton _)
        (by rw [hM_eq l₂, h]; exact Set.mem_singleton _)
    · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (by rw [hM.2]; exact e.2)
      rw [hM_eq l, Set.mem_singleton_iff] at hl
      exact ⟨l, Subtype.ext hl.symm⟩
  have hfs_eq : ∀ l : Fin m, edgeFinsetOfSet G (M l) = {eOf l} := fun l ↦ by
    ext e; simp [mem_edgeFinsetOfSet, hM_eq l, Subtype.ext_iff]
  have hE_pos : (0 : ℝ) < (Fintype.card E(G) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hΩ_eq : matchingVerificationOp G Ω_bond M (edgeColoringWeights G M) =
      1 - ((minBondSpectralGap G ham Ω_bond / (Fintype.card E(G) : ℝ)) : ℂ) • ham.op := by
    rw [matchingVerificationOp_def, verificationOp_def]
    have hterm_eq : ∀ l : Fin m,
        (edgeColoringWeights G M l : ℂ) • matchingTestOp G Ω_bond (M l) =
          ((1 / (Fintype.card E(G) : ℝ) : ℝ) : ℂ) • Ω_bond (eOf l) := fun l ↦ by
      rw [edgeColoringWeights_apply, hfs_eq l, Finset.card_singleton, Nat.cast_one, one_div,
        hM_eq l, matchingTestOp_singleton G]
    rw [Finset.sum_congr rfl fun l _ ↦ hterm_eq l, ← Finset.smul_sum,
      Fintype.sum_bijective eOf heOf_bij _ _ fun _ ↦ rfl]
    have hbond_sum : ∑ e : E(G), Ω_bond e =
        (Fintype.card E(G) : ℂ) • (1 : H →L[ℂ] H) -
          (minBondSpectralGap G ham Ω_bond : ℂ) • ham.op := by
      have heach : ∀ e : E(G), Ω_bond e =
          1 - (minBondSpectralGap G ham Ω_bond : ℂ) • ham.proj e := fun e ↦ by
        rw [hΩ_bond e, hν_eq]; push_cast; rw [sub_smul, one_smul]; abel
      rw [Finset.sum_congr rfl fun e _ ↦ heach e, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, ← Finset.smul_sum,
        ← FrustrationFreeHam.op_def]
    rw [hbond_sum, smul_sub, smul_smul, smul_smul,
      show ((1 / (Fintype.card E(G) : ℝ) : ℝ) : ℂ) * (Fintype.card E(G) : ℂ) = 1 by
        exact_mod_cast one_div_mul_cancel hE_pos.ne', one_smul,
      show ((1 / (Fintype.card E(G) : ℝ) : ℝ) : ℂ) * (minBondSpectralGap G ham Ω_bond : ℂ) =
        ((minBondSpectralGap G ham Ω_bond / (Fintype.card E(G) : ℝ)) : ℂ) by push_cast; ring]
  refine ⟨hΩ_eq, ?_⟩
  set Q₀ := ham.groundProjector
  set Ω := matchingVerificationOp G Ω_bond M (edgeColoringWeights G M)
  set νE := minBondSpectralGap G ham Ω_bond
  set E_card : ℝ := (Fintype.card E(G) : ℝ)
  have hΩ_eq' : Ω = 1 - ((νE / E_card : ℝ) : ℂ) • ham.op := by
    rw [hΩ_eq]; dsimp only [Ω, νE, E_card]; push_cast; rfl
  have hQ₀ : IsOrthProj Q₀ := isOrthProj_starProjection ham.groundSpace
  have hν_pos : 0 < νE := by dsimp [νE]; linarith
  have hν_le1 : νE ≤ 1 := by dsimp [νE]; linarith
  have hγ_pos : 0 < ham.spectralGap := (spectralGap_pos_iff_groundProjector_ne_one ham).mpr hne
  have hΩ_sa : IsSelfAdjoint Ω := by
    rw [hΩ_eq']
    refine (IsSelfAdjoint.one _).sub ?_
    change star (((νE / E_card : ℝ) : ℂ) • ham.op) = (((νE / E_card : ℝ) : ℂ) • ham.op)
    rw [star_smul, Complex.star_def, Complex.conj_ofReal]
    congr 1
    rw [FrustrationFreeHam.op_def, star_sum]
    exact Finset.sum_congr rfl fun e _ ↦ (ham.isOrthProj_proj e).1.star_eq
  have hop_Q₀ : ham.op * Q₀ = 0 := by
    rw [FrustrationFreeHam.op_def, Finset.sum_mul]
    exact Finset.sum_eq_zero fun e _ ↦ ham.proj_mul_groundProjector e
  have hΩ_sub_test : IsSubspaceTest Q₀ Ω := by
    refine ⟨hΩ_sa, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
    · rw [sub_zero, hΩ_eq', sub_apply, one_apply_eq_self, smul_apply, inner_sub_right,
        inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul]
      have hxx : Complex.re (inner ℂ x x) = ‖x‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have hhi : Complex.re (inner ℂ x (ham.op x)) ≤ E_card * ‖x‖ ^ 2 := by
        rw [FrustrationFreeHam.op_def]
        simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
        calc ∑ e : E(G), Complex.re (inner ℂ x (ham.proj e x)) =
              ∑ e : E(G), ‖ham.proj e x‖ ^ 2 :=
            Finset.sum_congr rfl fun e _ ↦ ((ham.isOrthProj_proj e).norm_sq_eq_re_inner x).symm
          _ ≤ ∑ _e : E(G), ‖x‖ ^ 2 := Finset.sum_le_sum fun e _ ↦
            pow_le_pow_left₀ (norm_nonneg _) ((ham.isOrthProj_proj e).norm_apply_le x) 2
          _ = E_card * ‖x‖ ^ 2 := by simp [E_card]
      have hscaled : (νE / E_card) * Complex.re (inner ℂ x (ham.op x)) ≤ ‖x‖ ^ 2 :=
        calc (νE / E_card) * Complex.re (inner ℂ x (ham.op x)) ≤
              (νE / E_card) * (E_card * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hhi (by positivity)
          _ = νE * ‖x‖ ^ 2 := by field_simp [hE_pos.ne']
          _ ≤ 1 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hν_le1 (sq_nonneg _)
          _ = ‖x‖ ^ 2 := one_mul _
      linarith
    · rw [sub_apply, one_apply_eq_self, hΩ_eq', sub_apply, one_apply_eq_self, smul_apply,
        sub_sub_cancel, inner_smul_right, Complex.re_ofReal_mul]
      have hnn : 0 ≤ Complex.re (inner ℂ x (ham.op x)) := by
        rw [FrustrationFreeHam.op_def]
        simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
        exact Finset.sum_nonneg fun e _ ↦ by
          rw [← (ham.isOrthProj_proj e).norm_sq_eq_re_inner]; exact sq_nonneg _
      exact mul_nonneg (div_nonneg hν_pos.le hE_pos.le) hnn
    · rw [hΩ_eq', sub_mul, one_mul, smul_mul_assoc, hop_Q₀, smul_zero, sub_zero]
  have hC_nn : 0 ≤ 1 - νE * ham.spectralGap / E_card := by
    have hle : νE * ham.spectralGap ≤ 1 * E_card :=
      mul_le_mul hν_le1 (spectralGap_le_card ham hne) hγ_pos.le zero_le_one
    have hdiv : νE * ham.spectralGap / E_card ≤ 1 := (div_le_one hE_pos).mpr (by linarith)
    linarith
  have hge : νE * ham.spectralGap / E_card ≤ subspaceSpectralGap Q₀ Ω := by
    have hb := (subspaceBeta_le_of_re_inner_le hQ₀ hΩ_sub_test hC_nn fun x ↦ ?_).2
    · linarith
    · let y := (1 - Q₀) x
      have hy_orth : y ∈ ham.groundSpaceᗮ := by
        rw [Submodule.mem_orthogonal]; intro u hu
        change inner ℂ u ((1 - ham.groundSpace.starProjection) x) = 0
        rw [sub_apply, one_apply_eq_self]
        exact Submodule.inner_right_of_mem_orthogonal hu
          (ham.groundSpace.sub_starProjection_mem_orthogonal x)
      rw [re_inner_sub_proj_eq hQ₀ hΩ_sub_test x, hΩ_eq']
      change Complex.re (inner ℂ y ((1 - ((νE / E_card : ℝ) : ℂ) • ham.op) y)) ≤ _
      rw [sub_apply, one_apply_eq_self, smul_apply, inner_sub_right, inner_smul_right,
        Complex.sub_re, Complex.re_ofReal_mul]
      have hyy : Complex.re (inner ℂ y y) = ‖y‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have hgap_y := mul_le_mul_of_nonneg_left (ham.spectralGap_mul_norm_sq_le hy_orth)
        (div_nonneg hν_pos.le hE_pos.le)
      have hy_le_x : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hQ₀.one_sub.norm_apply_le x) 2
      rw [hyy]
      have h1 : ‖y‖ ^ 2 - (νE / E_card) * Complex.re (inner ℂ y (ham.op y)) ≤
          (1 - νE * ham.spectralGap / E_card) * ‖y‖ ^ 2 := by
        nlinarith [show (νE / E_card) * (ham.spectralGap * ‖y‖ ^ 2) =
          (νE * ham.spectralGap / E_card) * ‖y‖ ^ 2 by ring]
      exact h1.trans (mul_le_mul_of_nonneg_left hy_le_x hC_nn)
  have hle : subspaceSpectralGap Q₀ Ω ≤ νE * ham.spectralGap / E_card := by
    obtain ⟨v, hv_norm, _, hv_Q₀, hv_eig⟩ := exists_unit_eigenvector_spectralGap ham hne
    have hΩv : (Ω - Q₀) v = ((1 - νE * ham.spectralGap / E_card : ℝ) : ℂ) • v := by
      rw [sub_apply, hΩ_eq, sub_apply, one_apply_eq_self, smul_apply, hv_eig, hv_Q₀, sub_zero,
        smul_smul]
      push_cast; rw [sub_smul, one_smul]; congr 1; ring
    have hle_beta : 1 - νE * ham.spectralGap / E_card ≤ subspaceBeta Q₀ Ω := by
      calc 1 - νE * ham.spectralGap / E_card = ‖(Ω - Q₀) v‖ := by
            rw [hΩv, norm_smul, Complex.norm_real, Real.norm_of_nonneg hC_nn, hv_norm, mul_one]
        _ ≤ ‖Ω - Q₀‖ * ‖v‖ := (Ω - Q₀).le_opNorm v
        _ = subspaceBeta Q₀ Ω := by rw [hv_norm, mul_one, subspaceBeta_def]
    rw [subspaceSpectralGap_def]; linarith
  exact le_antisymm hle hge

/-- Theorem 2 corollary for 2-local Hamiltonians on simple graphs
(Eq. `\label{eq:SpectralGapColor2}`): by the handshaking lemma,
`ν(Ω(M, p)) ≥ 2 ν_E γ / (n Δ) ≥ 2 ν_E γ / (n(n-1))`. -/
theorem coloringVerificationOp_spectralGap_twoLocal_ge [Fintype V]
    (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')] [Nonempty E(hypergraphOfSimpleGraph G')]
    {ham : FrustrationFreeHam E(hypergraphOfSimpleGraph G') H}
    {Ω_bond : E(hypergraphOfSimpleGraph G') → (H →L[ℂ] H)}
    (hprot : IsLocalBondProtocol (hypergraphOfSimpleGraph G') ham Ω_bond)
    {m : ℕ} {M : Fin m → Set (Set V)}
    (hM : IsHypergraphMatchingCover (hypergraphOfSimpleGraph G') m M)
    (hdisj : Pairwise fun l₁ l₂ ↦ Disjoint (M l₁) (M l₂)) :
    2 * minBondSpectralGap (hypergraphOfSimpleGraph G') ham Ω_bond * ham.spectralGap /
          ((Fintype.card V : ℝ) * (G'.maxDegree : ℝ)) ≤
        subspaceSpectralGap ham.groundProjector
          (matchingVerificationOp (hypergraphOfSimpleGraph G') Ω_bond M
            (edgeColoringWeights (hypergraphOfSimpleGraph G') M)) ∧
      2 * minBondSpectralGap (hypergraphOfSimpleGraph G') ham Ω_bond * ham.spectralGap /
          ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) ≤
        2 * minBondSpectralGap (hypergraphOfSimpleGraph G') ham Ω_bond * ham.spectralGap /
          ((Fintype.card V : ℝ) * (G'.maxDegree : ℝ)) := by
  classical
  obtain ⟨e⟩ := ‹Nonempty E(hypergraphOfSimpleGraph G')›
  obtain ⟨u, v, huv, _⟩ := e.2
  have hV2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, G'.ne_of_adj huv⟩
  have hΔ_pos_nat : 1 ≤ G'.maxDegree := by
    have hdu : 0 < G'.degree u := by
      rw [← G'.card_neighborFinset_eq_degree u, Finset.card_pos]
      exact ⟨v, (G'.mem_neighborFinset u v).mpr huv⟩
    exact hdu.trans_le (G'.degree_le_maxDegree u)
  have hΔ_lt : G'.maxDegree ≤ Fintype.card V - 1 :=
    Nat.le_pred_of_lt (@SimpleGraph.maxDegree_lt_card_verts V G' _ _ ⟨u⟩)
  let edgeFn : G'.edgeFinset → E(hypergraphOfSimpleGraph G') := fun s ↦
    ⟨Sym2.lift ⟨fun a b ↦ ({a, b} : Set V), fun a b ↦ Set.pair_comm a b⟩ s.1, by
      rcases s with ⟨e', he'⟩; induction e' using Sym2.ind with
      | _ a b => exact ⟨a, b, G'.mem_edgeFinset.mp he', rfl⟩⟩
  have hcard_eq : Fintype.card E(hypergraphOfSimpleGraph G') = #G'.edgeFinset := by
    rw [← Fintype.card_coe G'.edgeFinset]
    refine (Fintype.card_of_bijective (f := edgeFn) ⟨fun s₁ s₂ h ↦ ?_, fun e' ↦ ?_⟩).symm
    · rcases s₁ with ⟨e₁, h₁⟩; rcases s₂ with ⟨e₂, h₂⟩
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      apply Subtype.ext
      have hpair : ({a₁, b₁} : Set V) = {a₂, b₂} := congrArg Subtype.val h
      rcases Set.pair_eq_pair_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    · obtain ⟨a, b, hab, he'⟩ := e'.2
      exact ⟨⟨s(a, b), G'.mem_edgeFinset.mpr hab⟩, Subtype.ext he'.symm⟩
  have hhandshake : 2 * Fintype.card E(hypergraphOfSimpleGraph G') ≤
      Fintype.card V * G'.maxDegree := by
    rw [hcard_eq, ← G'.sum_degrees_eq_twice_card_edges]
    calc ∑ w : V, G'.degree w ≤ ∑ _w : V, G'.maxDegree :=
          Finset.sum_le_sum fun w _ ↦ G'.degree_le_maxDegree w
      _ = Fintype.card V * G'.maxDegree := by simp
  have hVΔ_le : Fintype.card V * G'.maxDegree ≤ Fintype.card V * (Fintype.card V - 1) :=
    Nat.mul_le_mul_left _ hΔ_lt
  have hE_pos : (0 : ℝ) < (Fintype.card E(hypergraphOfSimpleGraph G') : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hΔ_pos : (0 : ℝ) < (G'.maxDegree : ℝ) := by exact_mod_cast hΔ_pos_nat
  have h2E_le : 2 * (Fintype.card E(hypergraphOfSimpleGraph G') : ℝ) ≤
      (Fintype.card V : ℝ) * (G'.maxDegree : ℝ) := by exact_mod_cast hhandshake
  have hVΔ_le_real : (Fintype.card V : ℝ) * (G'.maxDegree : ℝ) ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have hcast : ((Fintype.card V * G'.maxDegree : ℕ) : ℝ) ≤
        ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by exact_mod_cast hVΔ_le
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
      at hcast
  have hν_nn : 0 ≤ minBondSpectralGap (hypergraphOfSimpleGraph G') ham Ω_bond :=
    (maxBondBeta_le_one (hypergraphOfSimpleGraph G') hprot).2
  have hγ_nn : 0 ≤ ham.spectralGap := Real.sInf_nonneg fun _ h ↦ h.1.le
  have hnum_nn : 0 ≤
      2 * minBondSpectralGap (hypergraphOfSimpleGraph G') ham Ω_bond * ham.spectralGap := by
    positivity
  have h1 : 2 * minBondSpectralGap (hypergraphOfSimpleGraph G') ham Ω_bond * ham.spectralGap /
        ((Fintype.card V : ℝ) * (G'.maxDegree : ℝ)) ≤
      minBondSpectralGap (hypergraphOfSimpleGraph G') ham Ω_bond * ham.spectralGap /
        (Fintype.card E(hypergraphOfSimpleGraph G') : ℝ) := by
    rw [show minBondSpectralGap (hypergraphOfSimpleGraph G') ham Ω_bond * ham.spectralGap /
          (Fintype.card E(hypergraphOfSimpleGraph G') : ℝ) =
        2 * minBondSpectralGap (hypergraphOfSimpleGraph G') ham Ω_bond * ham.spectralGap /
          (2 * (Fintype.card E(hypergraphOfSimpleGraph G') : ℝ)) by field_simp [hE_pos.ne']]
    exact div_le_div_of_nonneg_left hnum_nn (by positivity) h2E_le
  have h2 : 2 * minBondSpectralGap (hypergraphOfSimpleGraph G') ham Ω_bond * ham.spectralGap /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) ≤
      2 * minBondSpectralGap (hypergraphOfSimpleGraph G') ham Ω_bond * ham.spectralGap /
        ((Fintype.card V : ℝ) * (G'.maxDegree : ℝ)) :=
    div_le_div_of_nonneg_left hnum_nn (mul_pos hV_pos hΔ_pos) hVΔ_le_real
  exact ⟨h1.trans
    (coloringVerificationOp_spectralGap_ge (hypergraphOfSimpleGraph G') hprot hM hdisj), h2⟩

end CompleteColoring

end Theorem2ColoringProtocol

end Papers.arxiv_2206_15292
