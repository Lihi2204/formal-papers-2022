module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gulgowski, Piotr Kasprzak, Piotr
   Maćkowiak, "Compactness in Lipschitz spaces and around", arXiv:2205.04543,
   https://arxiv.org/abs/2205.04543, DOI: https://doi.org/10.4064/sm221020-16-3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2205_04543.BoundedAndContinuous

import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Infinite-Dimensional and Non-Compact Sharpness Examples for Compactness Criteria

This module formalizes the sharpness results and counterexamples accompanying the precompactness
criteria in $B(X, E)$, $C(X, E)$, and Lipschitz spaces on metric domains, proved in Lean with
standard axioms:

1. Riesz unit sequences with pairwise separation at least $1/2$ in infinite-dimensional normed
   spaces over $\mathbb{R}$ or $\mathbb{C}$, non-precompactness of the unit sphere and closed unit
   ball, and infinite-dimensionality of $\ell^\infty(\mathbb{N}, \mathbb{K})$.
2. On the space of finitely supported $\{0, 1\}$-sequences and any infinite-dimensional normed
   space $E$, existence of a nonempty subset $A \subseteq B(X, E)$ satisfying Condition (B) with
   compact pointwise evaluation sections $A(x)$, whose algebraic difference $A - A$ fails Condition
   (B) and for which neither $A(X)$ nor $A$ is precompact.
3. On the unit sphere $X$ of any infinite-dimensional normed space $E$, the compact two-element set
   $A = \{x \mapsto x,\, x \mapsto 2x\}$ in $C(X, E)$ and $B(X, E)$, which satisfies Condition (B)
   on both $A$ and $A - A$ with compact pointwise sections while failing Condition (DS) on both $A$
   and $A - A$ and having non-precompact total evaluation range $A(X)$.
4. On the weak$^\ast$-compact unit ball $X = \overline{B}_{E^\ast}(0, 1)$ of the dual of any
   infinite-dimensional normed space $E$, the bounded family of constant mappings
   $A = \{x \mapsto y \mid y \in X\} \subseteq C(X, E^\ast)$, which satisfies Condition (DS) with
   open sets while every evaluation section $A(x) = \overline{B}_{E^\ast}(0, 1)$ fails to be
   precompact in the dual norm.
5. A bounded non-compact metric on $\mathbb{Z} \setminus \{0\}$ whose diagonal in $X \times X$ is
   covered by $(B_X(1, 1/2) \times B_X(1, 1/2)) \cup (B_X(-1, 1/2) \times B_X(-1, 1/2))$ yet admits
   no uniform positive tube radius $\delta > 0$ around the diagonal inside that cover.

## Main declarations

* `Papers.arxiv_2205_04543.exists_unit_seq_half_separated`,
  `Papers.arxiv_2205_04543.not_totallyBounded_range_of_half_separated`,
  `Papers.arxiv_2205_04543.not_totallyBounded_sphere_of_not_finiteDimensional`,
  `Papers.arxiv_2205_04543.not_totallyBounded_closedBall_of_not_finiteDimensional`,
  `Papers.arxiv_2205_04543.not_finiteDimensional_lp_infty`: Riesz unit sequences and
  infinite-dimensional sphere/ball non-precompactness.
* `Papers.arxiv_2205_04543.FinitelySupportedZeroOneSeq`,
  `Papers.arxiv_2205_04543.exists_bxe_conditionB_not_sub_conditionB`,
  `Papers.arxiv_2205_04543.exists_bxe_conditionB_not_sub_conditionB_lp_infty`: Condition (B) on
  $A$ does not imply Condition (B) on $A - A$ or precompactness of $A$ in infinite dimensions.
* `Papers.arxiv_2205_04543.unitSphereId`, `Papers.arxiv_2205_04543.unitSphereTwoSMul`,
  `Papers.arxiv_2205_04543.unitSpherePair`, `Papers.arxiv_2205_04543.unitSpherePairLp`,
  `Papers.arxiv_2205_04543.unitSpherePair_properties`,
  `Papers.arxiv_2205_04543.unitSpherePairLp_properties`: compact two-element family on the unit
  sphere failing Condition (DS).
* `Papers.arxiv_2205_04543.not_finiteDimensional_strongDual`,
  `Papers.arxiv_2205_04543.WeakDualUnitBall`,
  `Papers.arxiv_2205_04543.instCompactSpaceWeakDualUnitBall`,
  `Papers.arxiv_2205_04543.t2Space_weakDualUnitBall`,
  `Papers.arxiv_2205_04543.weakDualConstFamily`,
  `Papers.arxiv_2205_04543.weakDualConstFamily_properties`: bounded weak$^\ast$-unit-ball family
  satisfying Condition (DS) with open sets but having non-precompact sections.
* `Papers.arxiv_2205_04543.SignedTubeExample`, `Papers.arxiv_2205_04543.posOne`,
  `Papers.arxiv_2205_04543.negOne`, `Papers.arxiv_2205_04543.instMetricSpaceSignedTubeExample`,
  `Papers.arxiv_2205_04543.isBounded_univ_signedTubeExample`,
  `Papers.arxiv_2205_04543.not_compactSpace_signedTubeExample`,
  `Papers.arxiv_2205_04543.signedTubeExample_diagonal_covered`,
  `Papers.arxiv_2205_04543.signedTubeExample_no_uniform_tube`: bounded non-compact counterexample
  to the uniform diagonal tube lemma on $\mathbb{Z} \setminus \{0\}$.

## Source correspondence

* §3.2, proof of Proposition 9 (Riesz unit sequence): `exists_unit_seq_half_separated`,
  `not_totallyBounded_range_of_half_separated`,
  `not_totallyBounded_sphere_of_not_finiteDimensional`,
  `not_totallyBounded_closedBall_of_not_finiteDimensional`.
* §3.2, Proposition 9: `FinitelySupportedZeroOneSeq`,
  `exists_bxe_conditionB_not_sub_conditionB`, `not_finiteDimensional_lp_infty`,
  `not_finiteDimensional_lp_infty_real`, `exists_bxe_conditionB_not_sub_conditionB_lp_infty`.
* §3.2, Example 10: `unitSphereId`, `unitSphereTwoSMul`, `unitSpherePair`,
  `unitSpherePairLp`, `unitSpherePair_properties`, `unitSpherePairLp_properties`.
* §4, Remark 18: `not_finiteDimensional_strongDual`, `WeakDualUnitBall`,
  `instCompactSpaceWeakDualUnitBall`, `compactSpace_weakDualUnitBall`, `t2Space_weakDualUnitBall`,
  `metrizableSpace_weakDualUnitBall`, `weakDualConstFamily`, `evalSection_weakDualConstFamily`,
  `weakDualConstFamily_properties`.
* §5.6, Example 32 (after Lemma 31, `main.tex` lines 606–619): `SignedTubeExample`, `posOne`,
  `negOne`, `signedTubeDist`, `instMetricSpaceSignedTubeExample`,
  `isBounded_univ_signedTubeExample`, `not_compactSpace_signedTubeExample`,
  `signedTubeExample_diagonal_covered`, `signedTubeExample_no_uniform_tube`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise

namespace Papers.arxiv_2205_04543

/-! ### Riesz unit sequences and infinite-dimensional sphere/ball non-precompactness -/

section RieszUnitSequence

private theorem exists_unit_half_separated_of_finset
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : ¬ FiniteDimensional 𝕜 E) (s : Finset E) :
    ∃ x : E, ‖x‖ = 1 ∧ ∀ y ∈ s, (1 / 2 : ℝ) ≤ ‖y - x‖ := by
  let F : Submodule 𝕜 E := Submodule.span 𝕜 (s : Set E)
  have hF_fg : F.FG := ⟨s, rfl⟩
  have _ : FiniteDimensional 𝕜 F := .of_fg hF_fg
  have hF_closed : IsClosed (F : Set E) := F.isClosed_of_finiteDimensional
  have hF_proper : ∃ x : E, x ∉ F := by
    by_contra! hall
    have htop : (⊤ : Submodule 𝕜 E) = F :=
      Submodule.ext fun x ↦ ⟨fun _ ↦ hall x, fun _ ↦ trivial⟩
    exact hE (.of_fg_top (htop ▸ hF_fg))
  obtain ⟨x, _, hx_norm, hx_sep⟩ :=
    riesz_lemma_of_lt_one hF_closed hF_proper (r := 1 / 2) (by norm_num)
  refine ⟨x, hx_norm, fun y hy ↦ ?_⟩
  rw [norm_sub_rev]
  exact hx_sep y (Submodule.subset_span hy)

/-- In any infinite-dimensional normed space over `ℝ` or `ℂ`, there exists a sequence of unit
vectors whose pairwise distances are all at least `1 / 2`. -/
theorem exists_unit_seq_half_separated
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : ¬ FiniteDimensional 𝕜 E) :
    ∃ e : ℕ → E, (∀ n, ‖e n‖ = 1) ∧ ∀ i j, i ≠ j → (1 / 2 : ℝ) ≤ ‖e i - e j‖ := by
  have _ : Std.Symm (fun x y : E ↦ (1 / 2 : ℝ) ≤ ‖x - y‖) :=
    ⟨fun x y hxy ↦ by rwa [norm_sub_rev]⟩
  obtain ⟨e, he_norm, he_sep⟩ :=
    exists_seq_of_forall_finset_exists' (fun x : E ↦ ‖x‖ = 1)
      (fun x y : E ↦ (1 / 2 : ℝ) ≤ ‖x - y‖) fun s _ ↦
        exists_unit_half_separated_of_finset hE s
  exact ⟨e, he_norm, fun i j hij ↦ he_sep hij⟩

/-- Any sequence in a seminormed group whose distinct terms are separated by at least `1 / 2` in
norm has a non-precompact range. -/
theorem not_totallyBounded_range_of_half_separated
    {E : Type*} [SeminormedAddCommGroup E] {e : ℕ → E}
    (hsep : ∀ i j, i ≠ j → (1 / 2 : ℝ) ≤ ‖e i - e j‖) :
    ¬ TotallyBounded (Set.range e) := by
  intro htb
  obtain ⟨t, htf, hcov⟩ := Metric.totallyBounded_iff.mp htb (1 / 4) (by norm_num)
  have hmem : ∀ n : ℕ, ∃ c : htf.toFinset, dist (e n) c.1 < 1 / 4 := fun n ↦ by
    obtain ⟨c, hct, hnc⟩ := Set.mem_iUnion₂.mp (hcov ⟨n, rfl⟩)
    exact ⟨⟨c, htf.mem_toFinset.mpr hct⟩, hnc⟩
  choose ctr hctr using hmem
  obtain ⟨i, j, hij, hcij⟩ := Finite.exists_ne_map_eq_of_infinite ctr
  have hdist : dist (e i) (e j) < 1 / 2 := calc
    dist (e i) (e j) ≤ dist (e i) (ctr i).1 + dist (ctr i).1 (e j) := dist_triangle _ _ _
    _ = dist (e i) (ctr i).1 + dist (e j) (ctr j).1 := by rw [hcij, dist_comm ((ctr j).1)]
    _ < 1 / 4 + 1 / 4 := add_lt_add (hctr i) (hctr j)
    _ = 1 / 2 := by norm_num
  rw [dist_eq_norm] at hdist
  linarith [hsep i j hij]

/-- The unit sphere of an infinite-dimensional normed space over `ℝ` or `ℂ` is not precompact. -/
theorem not_totallyBounded_sphere_of_not_finiteDimensional
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : ¬ FiniteDimensional 𝕜 E) :
    ¬ TotallyBounded (Metric.sphere (0 : E) 1) := by
  obtain ⟨e, he_norm, he_sep⟩ := exists_unit_seq_half_separated hE
  intro htb
  refine not_totallyBounded_range_of_half_separated he_sep (htb.subset ?_)
  rintro _ ⟨n, rfl⟩
  simp [he_norm n]

/-- The closed unit ball of an infinite-dimensional normed space over `ℝ` or `ℂ` is not
precompact. -/
theorem not_totallyBounded_closedBall_of_not_finiteDimensional
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : ¬ FiniteDimensional 𝕜 E) :
    ¬ TotallyBounded (Metric.closedBall (0 : E) 1) := fun htb ↦
  not_totallyBounded_sphere_of_not_finiteDimensional hE (htb.subset Metric.sphere_subset_closedBall)

/-- The sequence space `ℓ^∞(ℕ, 𝕜)` is infinite-dimensional over `𝕜` (`ℝ` or `ℂ`). -/
theorem not_finiteDimensional_lp_infty (𝕜 : Type*) [RCLike 𝕜] :
    ¬ FiniteDimensional 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) := by
  intro hfd
  have _ : ProperSpace (lp (fun _ : ℕ ↦ 𝕜) ∞) := FiniteDimensional.proper_rclike 𝕜 _
  let u : ℕ → lp (fun _ : ℕ ↦ 𝕜) ∞ := fun n ↦ lp.single ∞ n (1 : 𝕜)
  have hsep : ∀ i j, i ≠ j → (1 / 2 : ℝ) ≤ ‖u i - u j‖ := by
    intro i j hij
    have hval : ‖(u i - u j) i‖ = 1 := by
      change ‖u i i - u j i‖ = 1
      simp [u, hij]
    have hle : ‖(u i - u j) i‖ ≤ ‖u i - u j‖ :=
      lp.norm_apply_le_norm ENNReal.top_ne_zero (u i - u j) i
    linarith
  have hsub : Set.range u ⊆ Metric.closedBall (0 : lp (fun _ : ℕ ↦ 𝕜) ∞) 1 := by
    rintro _ ⟨n, rfl⟩
    simp [u, lp.norm_single ENNReal.zero_lt_top]
  exact not_totallyBounded_range_of_half_separated hsep
    ((isCompact_closedBall (0 : lp (fun _ : ℕ ↦ 𝕜) ∞) 1).totallyBounded.subset hsub)

/-- Concrete specialization confirming `ℓ^∞(ℕ, ℝ)` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lp_infty_real :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) :=
  not_finiteDimensional_lp_infty ℝ

end RieszUnitSequence

/-! ### Finitely supported zero-one sequences and failure of Condition (B) on $A - A$ -/

section ZeroOneSequences

/-- The type of all zero-one sequences `ℕ → ℕ` having only finitely many non-zero terms. -/
def FinitelySupportedZeroOneSeq : Type :=
  {x : ℕ → ℕ // (∀ n, x n = 0 ∨ x n = 1) ∧ Set.Finite {n | x n ≠ 0}}

/-- Extensionality for `FinitelySupportedZeroOneSeq`. -/
@[ext]
theorem FinitelySupportedZeroOneSeq.ext {x y : FinitelySupportedZeroOneSeq}
    (h : ∀ n : ℕ, x.1 n = y.1 n) : x = y :=
  Subtype.ext (funext h)

/-- The identically zero sequence in `FinitelySupportedZeroOneSeq`. -/
def FinitelySupportedZeroOneSeq.zero : FinitelySupportedZeroOneSeq :=
  ⟨fun _ ↦ 0, fun _ ↦ Or.inl rfl, by simp⟩

instance instInhabitedFinitelySupportedZeroOneSeq : Inhabited FinitelySupportedZeroOneSeq :=
  ⟨FinitelySupportedZeroOneSeq.zero⟩

private def zeroOneSingle (n : ℕ) : FinitelySupportedZeroOneSeq :=
  ⟨fun k ↦ if k = n then 1 else 0,
    fun k ↦ by
      dsimp only
      split_ifs <;> simp,
    (Set.finite_singleton n).subset fun k hk ↦ by
      by_contra hne
      exact hk (ite_eq_right hne)⟩

private def zeroOnePrefix {k : ℕ} (σ : Fin k → Bool) : FinitelySupportedZeroOneSeq :=
  ⟨fun n ↦ if h : n < k then (if σ ⟨n, h⟩ then 1 else 0) else 0,
    fun n ↦ by
      by_cases h : n < k
      · simp only [h, dite_true]
        cases σ ⟨n, h⟩ <;> simp
      · simp [h],
    (Finset.range k).finite_toSet.subset fun n hn ↦ by
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      exact hn (by simp [hge])⟩

private theorem zeroOnePrefix_apply_lt {k : ℕ} (σ : Fin k → Bool) (j : Fin k) :
    (zeroOnePrefix σ).1 j.1 = if σ j then 1 else 0 := by
  simp [zeroOnePrefix, j.2]

private theorem zeroOnePrefix_apply_ge {k : ℕ} (σ : Fin k → Bool) {n : ℕ} (hn : k ≤ n) :
    (zeroOnePrefix σ).1 n = 0 := by
  have hnot : ¬ n < k := not_lt.mpr hn
  simp [zeroOnePrefix, hnot]

private noncomputable def rieszIndicatorLp {E : Type*} [NormedAddCommGroup E]
    (e : ℕ → E) (he_norm : ∀ n, ‖e n‖ = 1) (n : ℕ) :
    lp (fun _ : FinitelySupportedZeroOneSeq ↦ E) ∞ :=
  ⟨fun x ↦ if x.1 n = 0 then e 0 else e (n + 1), by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    split_ifs <;> simp [he_norm]⟩

private theorem rieszIndicatorLp_apply {E : Type*} [NormedAddCommGroup E]
    (e : ℕ → E) (he_norm : ∀ n, ‖e n‖ = 1) (n : ℕ) (x : FinitelySupportedZeroOneSeq) :
    rieszIndicatorLp e he_norm n x = if x.1 n = 0 then e 0 else e (n + 1) :=
  rfl

private theorem norm_rieszIndicatorLp_apply {E : Type*} [NormedAddCommGroup E]
    (e : ℕ → E) (he_norm : ∀ n, ‖e n‖ = 1) (n : ℕ) (x : FinitelySupportedZeroOneSeq) :
    ‖rieszIndicatorLp e he_norm n x‖ = 1 := by
  rw [rieszIndicatorLp_apply]
  split_ifs <;> simp [he_norm]

/-- On `FinitelySupportedZeroOneSeq` and any infinite-dimensional normed space `E` over `ℝ` or `ℂ`,
there exists a nonempty subset `A` of `B(X, E)` that satisfies Condition (B) and has compact
pointwise evaluation sections `A(x)`, whereas `A - A` fails Condition (B), `A(X)` is not
precompact, and `A` is not precompact. -/
theorem exists_bxe_conditionB_not_sub_conditionB
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : ¬ FiniteDimensional 𝕜 E) :
    ∃ A : Set (lp (fun _ : FinitelySupportedZeroOneSeq ↦ E) ∞),
      A.Nonempty ∧
      SatisfiesConditionB A ∧
      ¬ SatisfiesConditionB (A - A) ∧
      (∀ x : FinitelySupportedZeroOneSeq, IsCompact (evalSection A x)) ∧
      ¬ TotallyBounded (totalSection A) ∧
      ¬ TotallyBounded A := by
  obtain ⟨e, he_norm, he_sep⟩ := exists_unit_seq_half_separated hE
  let f : ℕ → lp (fun _ : FinitelySupportedZeroOneSeq ↦ E) ∞ := rieszIndicatorLp e he_norm
  let A : Set (lp (fun _ : FinitelySupportedZeroOneSeq ↦ E) ∞) := Set.range f
  have hAne : A.Nonempty := Set.range_nonempty f
  have hB : SatisfiesConditionB A := by
    rw [satisfiesConditionB_def]
    intro ε hε
    refine ⟨1, fun _ ↦ Set.univ, Set.iUnion_const _, fun _ x _ y _ g hg ↦ ?_⟩
    obtain ⟨n, rfl⟩ := hg
    change |‖rieszIndicatorLp e he_norm n x‖ - ‖rieszIndicatorLp e he_norm n y‖| ≤ ε
    rw [norm_rieszIndicatorLp_apply, norm_rieszIndicatorLp_apply, sub_self, abs_zero]
    exact hε.le
  have hnotB_sub : ¬ SatisfiesConditionB (A - A) := by
    rw [satisfiesConditionB_def]
    intro hsub
    obtain ⟨N, U, hUcov, hUosc⟩ := hsub (1 / 4) (by norm_num)
    let k : ℕ := N
    have hk_card : Fintype.card (Fin N) < Fintype.card (Fin k → Bool) := by
      simpa [k] using Nat.lt_two_pow_self
    have hcov_pref : ∀ σ : Fin k → Bool, ∃ i : Fin N, zeroOnePrefix σ ∈ U i := fun σ ↦
      Set.mem_iUnion.mp (hUcov.symm ▸ Set.mem_univ (zeroOnePrefix σ))
    choose idx hidx using hcov_pref
    obtain ⟨σ₁, σ₂, hne_σ, hidx_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt idx hk_card
    have hex_diff : ∃ l : Fin k, σ₁ l ≠ σ₂ l := by
      by_contra! hall
      exact hne_σ (funext hall)
    obtain ⟨l, hl_ne⟩ := hex_diff
    have hpair : ∃ x y : FinitelySupportedZeroOneSeq,
        x ∈ U (idx σ₁) ∧ y ∈ U (idx σ₁) ∧
          x.1 l.1 = 1 ∧ y.1 l.1 = 0 ∧ x.1 k = 0 ∧ y.1 k = 0 := by
      cases h₁ : σ₁ l <;> cases h₂ : σ₂ l
      · exact absurd (h₁.trans h₂.symm) hl_ne
      · refine ⟨zeroOnePrefix σ₂, zeroOnePrefix σ₁, hidx_eq ▸ hidx σ₂, hidx σ₁, ?_, ?_, ?_, ?_⟩
        · simp [zeroOnePrefix_apply_lt, h₂]
        · simp [zeroOnePrefix_apply_lt, h₁]
        · exact zeroOnePrefix_apply_ge σ₂ le_rfl
        · exact zeroOnePrefix_apply_ge σ₁ le_rfl
      · refine ⟨zeroOnePrefix σ₁, zeroOnePrefix σ₂, hidx σ₁, hidx_eq ▸ hidx σ₂, ?_, ?_, ?_, ?_⟩
        · simp [zeroOnePrefix_apply_lt, h₁]
        · simp [zeroOnePrefix_apply_lt, h₂]
        · exact zeroOnePrefix_apply_ge σ₁ le_rfl
        · exact zeroOnePrefix_apply_ge σ₂ le_rfl
      · exact absurd (h₁.trans h₂.symm) hl_ne
    obtain ⟨x, y, hxU, hyU, hxl, hyl, hxk, hyk⟩ := hpair
    have hfk_sub_fl : f k - f l.1 ∈ A - A := Set.sub_mem_sub ⟨k, rfl⟩ ⟨l.1, rfl⟩
    have hosc : |‖(f k - f l.1) x‖ - ‖(f k - f l.1) y‖| ≤ 1 / 4 :=
      hUosc (idx σ₁) x hxU y hyU (f k - f l.1) hfk_sub_fl
    have hval_x : (f k - f l.1) x = e 0 - e (l.1 + 1) := by
      change f k x - f l.1 x = _
      simp [f, rieszIndicatorLp_apply, hxk, hxl]
    have hval_y : (f k - f l.1) y = 0 := by
      change f k y - f l.1 y = 0
      simp [f, rieszIndicatorLp_apply, hyk, hyl]
    rw [hval_x, hval_y, norm_zero, sub_zero, abs_norm] at hosc
    have hge : (1 / 2 : ℝ) ≤ ‖e 0 - e (l.1 + 1)‖ := he_sep 0 (l.1 + 1) (Nat.zero_ne_add_one l.1)
    linarith
  have hsec_compact : ∀ x : FinitelySupportedZeroOneSeq, IsCompact (evalSection A x) := by
    intro x
    refine ((x.2.2.image (fun n ↦ e (n + 1))).insert (e 0)).subset ?_ |>.isCompact
    intro v hv
    obtain ⟨g, ⟨n, rfl⟩, rfl⟩ := mem_evalSection.mp hv
    change rieszIndicatorLp e he_norm n x ∈ _
    rw [rieszIndicatorLp_apply]
    by_cases hxn : x.1 n = 0
    · simp [hxn]
    · exact Set.mem_insert_of_mem _ ⟨n, hxn, (ite_eq_right hxn).symm⟩
  have htot_not_tb : ¬ TotallyBounded (totalSection A) := by
    intro htot
    refine not_totallyBounded_range_of_half_separated he_sep (htot.subset ?_)
    rintro _ ⟨m, rfl⟩
    rw [mem_totalSection]
    rcases m with _ | n
    · refine ⟨FinitelySupportedZeroOneSeq.zero, f 0, ⟨0, rfl⟩, ?_⟩
      change rieszIndicatorLp e he_norm 0 FinitelySupportedZeroOneSeq.zero = e 0
      rw [rieszIndicatorLp_apply]
      simp [FinitelySupportedZeroOneSeq.zero]
    · refine ⟨zeroOneSingle n, f n, ⟨n, rfl⟩, ?_⟩
      change rieszIndicatorLp e he_norm n (zeroOneSingle n) = e (n + 1)
      rw [rieszIndicatorLp_apply]
      simp [zeroOneSingle]
  have hA_not_tb : ¬ TotallyBounded A := fun hAtb ↦
    hnotB_sub ((totallyBounded_bxe_iff hAne).mp hAtb).1
  exact ⟨A, hAne, hB, hnotB_sub, hsec_compact, htot_not_tb, hA_not_tb⟩

/-- Concrete instantiation of `exists_bxe_conditionB_not_sub_conditionB` on the Banach space
`ℓ^∞(ℕ, ℝ)`. -/
theorem exists_bxe_conditionB_not_sub_conditionB_lp_infty :
    ∃ A : Set (lp (fun _ : FinitelySupportedZeroOneSeq ↦ lp (fun _ : ℕ ↦ ℝ) ∞) ∞),
      A.Nonempty ∧
      SatisfiesConditionB A ∧
      ¬ SatisfiesConditionB (A - A) ∧
      (∀ x : FinitelySupportedZeroOneSeq, IsCompact (evalSection A x)) ∧
      ¬ TotallyBounded (totalSection A) ∧
      ¬ TotallyBounded A :=
  exists_bxe_conditionB_not_sub_conditionB not_finiteDimensional_lp_infty_real

end ZeroOneSequences

/-! ### Unit-sphere pair separating Condition (B) from Condition (DS) -/

section UnitSpherePair

/-- The bounded continuous inclusion `x ↦ (x : E)` of the unit sphere of `E` into `E`. -/
noncomputable def unitSphereId (E : Type*) [NormedAddCommGroup E] :
    Metric.sphere (0 : E) 1 →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Metric.sphere (0 : E) 1 ↦ (x : E)) continuous_subtype_val 1
    (fun x ↦ (mem_sphere_zero_iff_norm.mp x.2).le)

/-- Unfolding characterization of `unitSphereId` on elements of the unit sphere. -/
@[simp, grind =]
theorem unitSphereId_apply {E : Type*} [NormedAddCommGroup E] (x : Metric.sphere (0 : E) 1) :
    unitSphereId E x = (x : E) :=
  rfl

/-- The bounded continuous map `x ↦ (2 : 𝕜) • (x : E)` on the unit sphere of `E`. -/
noncomputable def unitSphereTwoSMul (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] : Metric.sphere (0 : E) 1 →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Metric.sphere (0 : E) 1 ↦ (2 : 𝕜) • (x : E))
    (continuous_const.smul continuous_subtype_val) 2 fun x ↦ by
      have h2 : ‖(2 : 𝕜)‖ ≤ 2 := by
        rw [← one_add_one_eq_two]
        exact (norm_add_le (1 : 𝕜) 1).trans (by norm_num)
      rw [norm_smul, mem_sphere_zero_iff_norm.mp x.2, mul_one]
      exact h2

/-- Unfolding characterization of `unitSphereTwoSMul` on elements of the unit sphere. -/
@[simp, grind =]
theorem unitSphereTwoSMul_apply {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (x : Metric.sphere (0 : E) 1) :
    unitSphereTwoSMul 𝕜 E x = (2 : 𝕜) • (x : E) :=
  rfl

/-- The two-element subset `{x ↦ x, x ↦ 2 • x}` of `C(S_E, E)` on the unit sphere `S_E` of `E`. -/
noncomputable def unitSpherePair (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] : Set (Metric.sphere (0 : E) 1 →ᵇ E) :=
  {unitSphereId E, unitSphereTwoSMul 𝕜 E}

/-- Unfolding equation for `unitSpherePair`. -/
theorem unitSpherePair_def (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    unitSpherePair 𝕜 E = {unitSphereId E, unitSphereTwoSMul 𝕜 E} :=
  rfl

/-- The two-element subset `{x ↦ x, x ↦ 2 • x}` of `B(S_E, E)` on the unit sphere `S_E` of `E`. -/
noncomputable def unitSpherePairLp (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] : Set (lp (fun _ : Metric.sphere (0 : E) 1 ↦ E) ∞) :=
  {bcfToLp (unitSphereId E), bcfToLp (unitSphereTwoSMul 𝕜 E)}

/-- Unfolding equation for `unitSpherePairLp`. -/
theorem unitSpherePairLp_def (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    unitSpherePairLp 𝕜 E = {bcfToLp (unitSphereId E), bcfToLp (unitSphereTwoSMul 𝕜 E)} :=
  rfl

/-- Image of `unitSpherePair 𝕜 E` under `bcfToLp` equals `unitSpherePairLp 𝕜 E`. -/
@[simp]
theorem image_bcfToLp_unitSpherePair (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] :
    bcfToLp '' unitSpherePair 𝕜 E = unitSpherePairLp 𝕜 E :=
  Set.image_pair _ _ _

private theorem not_satisfiesConditionDS_of_mem_id
    {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CoeFun F (fun _ ↦ Metric.sphere (0 : E) 1 → E)]
    (hE : ¬ FiniteDimensional 𝕜 E) {B : Set F} {h : F} (hhB : h ∈ B)
    (hh : ∀ x : Metric.sphere (0 : E) 1, h x = (x : E)) :
    ¬ SatisfiesConditionDS B := by
  rw [satisfiesConditionDS_def]
  intro hDS
  obtain ⟨e, he_norm, he_sep⟩ := exists_unit_seq_half_separated hE
  obtain ⟨N, U, _, hUcov, hUosc⟩ := hDS (1 / 4) (by norm_num)
  let s : ℕ → Metric.sphere (0 : E) 1 := fun n ↦ ⟨e n, by simp [he_norm n]⟩
  have hs_cov : ∀ n : ℕ, ∃ i : Fin N, s n ∈ U i :=
    fun n ↦ Set.mem_iUnion.mp (hUcov.symm ▸ Set.mem_univ (s n))
  choose idx hidx using hs_cov
  obtain ⟨i, j, hij, hcij⟩ := Finite.exists_ne_map_eq_of_infinite idx
  have hosc := hUosc (idx i) (s i) (hidx i) (s j) (hcij ▸ hidx j) h hhB
  rw [hh (s i), hh (s j)] at hosc
  linarith [he_sep i j hij]

/-- In `C(S_E, E)` for an infinite-dimensional normed space `E`, the two-element set
`unitSpherePair 𝕜 E` is nonempty, compact, and precompact, satisfies Condition (B) on both `A` and
`A - A`, and has compact pointwise sections `A(x)`, yet fails Condition (DS) on both `A` and
`A - A` and has non-precompact total evaluation range `A(X)`. -/
theorem unitSpherePair_properties
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : ¬ FiniteDimensional 𝕜 E) :
    (unitSpherePair 𝕜 E).Nonempty ∧
    IsCompact (unitSpherePair 𝕜 E) ∧
    TotallyBounded (unitSpherePair 𝕜 E) ∧
    SatisfiesConditionB (unitSpherePair 𝕜 E) ∧
    SatisfiesConditionB (unitSpherePair 𝕜 E - unitSpherePair 𝕜 E) ∧
    (∀ x : Metric.sphere (0 : E) 1, IsCompact (evalSection (unitSpherePair 𝕜 E) x)) ∧
    ¬ SatisfiesConditionDS (unitSpherePair 𝕜 E) ∧
    ¬ SatisfiesConditionDS (unitSpherePair 𝕜 E - unitSpherePair 𝕜 E) ∧
    ¬ TotallyBounded (totalSection (unitSpherePair 𝕜 E)) := by
  let A := unitSpherePair 𝕜 E
  have hfin : A.Finite := (Set.finite_singleton _).insert _
  have hAne : A.Nonempty := Set.insert_nonempty _ _
  have hAcomp : IsCompact A := hfin.isCompact
  have hAtb : TotallyBounded A := hAcomp.totallyBounded
  have hBA : SatisfiesConditionB A := by
    rw [satisfiesConditionB_def]
    intro ε hε
    refine ⟨1, fun _ ↦ Set.univ, Set.iUnion_const _, fun _ x _ y _ f hf ↦ ?_⟩
    change |‖f x‖ - ‖f y‖| ≤ ε
    rcases hf with rfl | rfl
    · rw [unitSphereId_apply, unitSphereId_apply,
        mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp y.2, sub_self, abs_zero]
      exact hε.le
    · rw [unitSphereTwoSMul_apply, unitSphereTwoSMul_apply, norm_smul, norm_smul,
        mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp y.2, sub_self, abs_zero]
      exact hε.le
  have hBsub : SatisfiesConditionB (A - A) := ((totallyBounded_cxe_iff hAne).mp hAtb).1
  have hsec : ∀ x : Metric.sphere (0 : E) 1, IsCompact (evalSection A x) := fun x ↦ by
    rw [evalSection_def]
    exact (hfin.image _).isCompact
  have hnotDS_A : ¬ SatisfiesConditionDS A :=
    not_satisfiesConditionDS_of_mem_id hE (Set.mem_insert _ _) fun _ ↦ rfl
  have hdiff_mem : unitSphereTwoSMul 𝕜 E - unitSphereId E ∈ A - A :=
    Set.sub_mem_sub (Set.mem_insert_of_mem _ rfl) (Set.mem_insert _ _)
  have hnotDS_sub : ¬ SatisfiesConditionDS (A - A) :=
    not_satisfiesConditionDS_of_mem_id hE hdiff_mem fun x ↦ by
      change unitSphereTwoSMul 𝕜 E x - unitSphereId E x = (x : E)
      rw [unitSphereTwoSMul_apply, unitSphereId_apply, two_smul, add_sub_cancel_right]
  have hnot_tot : ¬ TotallyBounded (totalSection A) := by
    intro htot
    refine not_totallyBounded_sphere_of_not_finiteDimensional hE (htot.subset ?_)
    intro v hv
    exact mem_totalSection.mpr ⟨⟨v, hv⟩, unitSphereId E, Set.mem_insert _ _, rfl⟩
  exact ⟨hAne, hAcomp, hAtb, hBA, hBsub, hsec, hnotDS_A, hnotDS_sub, hnot_tot⟩

/-- Counterpart of `unitSpherePair_properties` in `B(S_E, E)` (`lp (fun _ : S_E ↦ E) ∞`). -/
theorem unitSpherePairLp_properties
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : ¬ FiniteDimensional 𝕜 E) :
    (unitSpherePairLp 𝕜 E).Nonempty ∧
    IsCompact (unitSpherePairLp 𝕜 E) ∧
    TotallyBounded (unitSpherePairLp 𝕜 E) ∧
    SatisfiesConditionB (unitSpherePairLp 𝕜 E) ∧
    SatisfiesConditionB (unitSpherePairLp 𝕜 E - unitSpherePairLp 𝕜 E) ∧
    (∀ x : Metric.sphere (0 : E) 1, IsCompact (evalSection (unitSpherePairLp 𝕜 E) x)) ∧
    ¬ SatisfiesConditionDS (unitSpherePairLp 𝕜 E) ∧
    ¬ SatisfiesConditionDS (unitSpherePairLp 𝕜 E - unitSpherePairLp 𝕜 E) ∧
    ¬ TotallyBounded (totalSection (unitSpherePairLp 𝕜 E)) := by
  let A := unitSpherePairLp 𝕜 E
  have hfin : A.Finite := (Set.finite_singleton _).insert _
  have hAne : A.Nonempty := Set.insert_nonempty _ _
  have hAcomp : IsCompact A := hfin.isCompact
  have hAtb : TotallyBounded A := hAcomp.totallyBounded
  have hBA : SatisfiesConditionB A := by
    rw [satisfiesConditionB_def]
    intro ε hε
    refine ⟨1, fun _ ↦ Set.univ, Set.iUnion_const _, fun _ x _ y _ f hf ↦ ?_⟩
    change |‖f x‖ - ‖f y‖| ≤ ε
    rcases hf with rfl | rfl
    · rw [bcfToLp_apply, bcfToLp_apply, unitSphereId_apply, unitSphereId_apply,
        mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp y.2, sub_self, abs_zero]
      exact hε.le
    · rw [bcfToLp_apply, bcfToLp_apply, unitSphereTwoSMul_apply, unitSphereTwoSMul_apply,
        norm_smul, norm_smul, mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp y.2,
        sub_self, abs_zero]
      exact hε.le
  have hBsub : SatisfiesConditionB (A - A) := ((totallyBounded_bxe_iff hAne).mp hAtb).1
  have hsec : ∀ x : Metric.sphere (0 : E) 1, IsCompact (evalSection A x) := fun x ↦ by
    rw [evalSection_def]
    exact (hfin.image _).isCompact
  have hnotDS_A : ¬ SatisfiesConditionDS A :=
    not_satisfiesConditionDS_of_mem_id hE (Set.mem_insert _ _) fun _ ↦ rfl
  have hdiff_mem :
      bcfToLp (unitSphereTwoSMul 𝕜 E) - bcfToLp (unitSphereId E) ∈ A - A :=
    Set.sub_mem_sub (Set.mem_insert_of_mem _ rfl) (Set.mem_insert _ _)
  have hnotDS_sub : ¬ SatisfiesConditionDS (A - A) :=
    not_satisfiesConditionDS_of_mem_id hE hdiff_mem fun x ↦ by
      change bcfToLp (unitSphereTwoSMul 𝕜 E) x - bcfToLp (unitSphereId E) x = (x : E)
      rw [bcfToLp_apply, bcfToLp_apply, unitSphereTwoSMul_apply, unitSphereId_apply,
        two_smul, add_sub_cancel_right]
  have hnot_tot : ¬ TotallyBounded (totalSection A) := by
    intro htot
    refine not_totallyBounded_sphere_of_not_finiteDimensional hE (htot.subset ?_)
    intro v hv
    exact mem_totalSection.mpr ⟨⟨v, hv⟩, bcfToLp (unitSphereId E), Set.mem_insert _ _, rfl⟩
  exact ⟨hAne, hAcomp, hAtb, hBA, hBsub, hsec, hnotDS_A, hnotDS_sub, hnot_tot⟩

end UnitSpherePair

/-! ### Weak* unit ball family with bounded non-precompact sections -/

section WeakDualCounterexample

/-- If `E` is an infinite-dimensional normed space over `ℝ` or `ℂ`, then its strong topological dual
`StrongDual 𝕜 E` is also infinite-dimensional. -/
theorem not_finiteDimensional_strongDual
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : ¬ FiniteDimensional 𝕜 E) :
    ¬ FiniteDimensional 𝕜 (StrongDual 𝕜 E) := by
  intro hfd
  let d : ℕ := Module.finrank 𝕜 (StrongDual 𝕜 E)
  let e₁ : StrongDual 𝕜 E ≃L[𝕜] Fin d → 𝕜 :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun 𝕜).symm
  let e₂ : StrongDual 𝕜 (StrongDual 𝕜 E) ≃L[𝕜] Fin d → 𝕜 :=
    (e₁.arrowCongr (1 : 𝕜 ≃L[𝕜] 𝕜)).trans (ContinuousLinearEquiv.piRing (Fin d))
  have _ : FiniteDimensional 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
    Module.Finite.equiv e₂.symm.toLinearEquiv
  exact hE (FiniteDimensional.of_injective
    (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := E)).toLinearMap
    (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := E)).injective)

/-- The closed unit ball `{y : WeakDual 𝕜 E // ‖WeakDual.toStrongDual y‖ ≤ 1}` in the dual of `E`
equipped with the weak* topology. -/
abbrev WeakDualUnitBall (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : Type _ :=
  {y : WeakDual 𝕜 E // ‖WeakDual.toStrongDual y‖ ≤ 1}

/-- The zero functional as an element of `WeakDualUnitBall 𝕜 E`. -/
noncomputable def WeakDualUnitBall.zero (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : WeakDualUnitBall 𝕜 E :=
  ⟨0, by simp⟩

noncomputable instance instInhabitedWeakDualUnitBall (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : Inhabited (WeakDualUnitBall 𝕜 E) :=
  ⟨WeakDualUnitBall.zero 𝕜 E⟩

/-- By the Banach–Alaoglu theorem, `WeakDualUnitBall 𝕜 E` is compact in the weak* topology. -/
instance instCompactSpaceWeakDualUnitBall (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] : CompactSpace (WeakDualUnitBall 𝕜 E) := by
  have _ : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hcomp : IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1) :=
    WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 E) 1
  have heq : {y : WeakDual 𝕜 E | ‖WeakDual.toStrongDual y‖ ≤ 1} =
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1 := by
    ext y
    simp [Metric.mem_closedBall, dist_zero_right]
  exact isCompact_iff_compactSpace.mp (heq ▸ hcomp)

/-- Explicit theorem witness that `WeakDualUnitBall 𝕜 E` is compact. -/
theorem compactSpace_weakDualUnitBall (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] : CompactSpace (WeakDualUnitBall 𝕜 E) :=
  inferInstance

/-- `WeakDualUnitBall 𝕜 E` is a Hausdorff topological space. -/
theorem t2Space_weakDualUnitBall (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : T2Space (WeakDualUnitBall 𝕜 E) := by
  have _ : T2Space (WeakDual 𝕜 E) := DFunLike.coe_injective.isEmbedding_induced.t2Space
  infer_instance

/-- When `E` is separable, `WeakDualUnitBall 𝕜 E` is also metrizable. -/
theorem metrizableSpace_weakDualUnitBall (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace.SeparableSpace E] :
    TopologicalSpace.MetrizableSpace (WeakDualUnitBall 𝕜 E) := by
  have hcomp : IsCompact {y : WeakDual 𝕜 E | ‖WeakDual.toStrongDual y‖ ≤ 1} :=
    isCompact_iff_compactSpace.mpr (instCompactSpaceWeakDualUnitBall 𝕜 E)
  exact WeakDual.metrizable_of_isCompact 𝕜 E _ hcomp

/-- The bounded family of constant maps `x ↦ WeakDual.toStrongDual y` in
`C(WeakDualUnitBall 𝕜 E, StrongDual 𝕜 E)` indexed by `y : WeakDualUnitBall 𝕜 E`. -/
noncomputable def weakDualConstFamily (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    Set (WeakDualUnitBall 𝕜 E →ᵇ StrongDual 𝕜 E) :=
  Set.range fun y : WeakDualUnitBall 𝕜 E ↦
    BoundedContinuousFunction.const (WeakDualUnitBall 𝕜 E) (WeakDual.toStrongDual y.1)

/-- Unfolding equation for `weakDualConstFamily`. -/
theorem weakDualConstFamily_def (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    weakDualConstFamily 𝕜 E =
      Set.range fun y : WeakDualUnitBall 𝕜 E ↦
        BoundedContinuousFunction.const (WeakDualUnitBall 𝕜 E) (WeakDual.toStrongDual y.1) :=
  rfl

/-- Every evaluation section of `weakDualConstFamily 𝕜 E` equals the closed unit ball of
`StrongDual 𝕜 E`. -/
theorem evalSection_weakDualConstFamily {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (x : WeakDualUnitBall 𝕜 E) :
    evalSection (weakDualConstFamily 𝕜 E) x = Metric.closedBall (0 : StrongDual 𝕜 E) 1 := by
  ext φ
  rw [mem_evalSection, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    change ‖WeakDual.toStrongDual y.1‖ ≤ 1
    exact y.2
  · intro hφ
    refine ⟨BoundedContinuousFunction.const _ φ,
      ⟨⟨StrongDual.toWeakDual φ, by simpa using hφ⟩, by simp⟩, rfl⟩

/-- When `E` is infinite-dimensional, `weakDualConstFamily 𝕜 E` is a nonempty, norm-bounded subset
of `C(WeakDualUnitBall 𝕜 E, StrongDual 𝕜 E)` on a compact Hausdorff domain that satisfies Condition
(DS) with open sets (and hence Condition (DS)), yet none of its evaluation sections `A(x)` is
precompact in `StrongDual 𝕜 E` and `A` itself is not precompact. -/
theorem weakDualConstFamily_properties
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : ¬ FiniteDimensional 𝕜 E) :
    (weakDualConstFamily 𝕜 E).Nonempty ∧
    SatisfiesConditionDSOpen (weakDualConstFamily 𝕜 E) ∧
    SatisfiesConditionDS (weakDualConstFamily 𝕜 E) ∧
    Bornology.IsBounded (weakDualConstFamily 𝕜 E) ∧
    (∀ x : WeakDualUnitBall 𝕜 E, ¬ TotallyBounded (evalSection (weakDualConstFamily 𝕜 E) x)) ∧
    ¬ TotallyBounded (weakDualConstFamily 𝕜 E) := by
  let A := weakDualConstFamily 𝕜 E
  have hAne : A.Nonempty := Set.range_nonempty _
  have hDS_open : SatisfiesConditionDSOpen A := by
    rw [satisfiesConditionDSOpen_def]
    intro ε hε
    refine ⟨1, fun _ ↦ Set.univ, fun _ ↦ isOpen_univ,
      fun _ ↦ ⟨WeakDualUnitBall.zero 𝕜 E, Set.mem_univ _⟩, Set.iUnion_const _,
      fun _ x _ y _ f hf ↦ ?_⟩
    obtain ⟨z, rfl⟩ := hf
    change ‖WeakDual.toStrongDual z.1 - WeakDual.toStrongDual z.1‖ ≤ ε
    rw [sub_self, norm_zero]
    exact hε.le
  have hDS : SatisfiesConditionDS A := (satisfiesConditionDS_cxe_iff_open A).mpr hDS_open
  have hbdd : Bornology.IsBounded A := by
    refine (Metric.isBounded_iff_subset_closedBall
      (0 : WeakDualUnitBall 𝕜 E →ᵇ StrongDual 𝕜 E)).mpr ⟨1, ?_⟩
    rintro _ ⟨y, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (BoundedContinuousFunction.norm_le zero_le_one).mpr fun _ ↦ y.2
  have hsec_not_tb : ∀ x : WeakDualUnitBall 𝕜 E, ¬ TotallyBounded (evalSection A x) := by
    intro x
    rw [evalSection_weakDualConstFamily]
    exact not_totallyBounded_closedBall_of_not_finiteDimensional
      (not_finiteDimensional_strongDual hE)
  have hA_not_tb : ¬ TotallyBounded A := fun hAtb ↦
    hsec_not_tb (WeakDualUnitBall.zero 𝕜 E)
      (((totallyBounded_cxe_iff hAne).mp hAtb).2 (WeakDualUnitBall.zero 𝕜 E))
  exact ⟨hAne, hDS_open, hDS, hbdd, hsec_not_tb, hA_not_tb⟩

end WeakDualCounterexample

/-! ### Bounded non-compact tube counterexample on $\mathbb{Z} \setminus \{0\}$ -/

section SignedTubeCounterexample

/-- Wrapper type around the nonzero integers `ℤ \ {0}`, equipped with a bounded non-compact metric
for which a two-ball cover of the diagonal admits no uniform positive tube around the diagonal. -/
@[ext]
structure SignedTubeExample where
  /-- Underlying nonzero integer coordinate. -/
  val : ℤ
  /-- Proof that the integer coordinate is nonzero. -/
  ne_zero : val ≠ 0
  deriving DecidableEq

/-- The distinguished positive unit `+1` in `SignedTubeExample`. -/
def posOne : SignedTubeExample :=
  ⟨1, one_ne_zero⟩

/-- The distinguished negative unit `-1` in `SignedTubeExample`. -/
def negOne : SignedTubeExample :=
  ⟨-1, neg_ne_zero.mpr one_ne_zero⟩

instance instInhabitedSignedTubeExample : Inhabited SignedTubeExample :=
  ⟨posOne⟩

/-- Underlying integer coordinate of `posOne`. -/
@[simp, grind =]
theorem posOne_val : posOne.val = 1 :=
  rfl

/-- Underlying integer coordinate of `negOne`. -/
@[simp, grind =]
theorem negOne_val : negOne.val = -1 :=
  rfl

/-- Explicit distance function on `SignedTubeExample` (`ℤ \ {0}`). -/
noncomputable def signedTubeDist (x y : SignedTubeExample) : ℝ :=
  if x = y then 0
  else if |x.1| = 1 ∧ |y.1| = 1 then 1 / 2
  else if |x.1| = 1 ∧ 2 ≤ |y.1| then
    if 0 < x.1 * y.1 then 1 / 2 - 1 / (2 * |(y.1 : ℝ)|) else 1 / 2
  else if 2 ≤ |x.1| ∧ |y.1| = 1 then
    if 0 < x.1 * y.1 then 1 / 2 - 1 / (2 * |(x.1 : ℝ)|) else 1 / 2
  else
    1 / (2 * |(x.1 : ℝ)|) + 1 / (2 * |(y.1 : ℝ)|)

private theorem abs_eq_one_or_two_le (x : SignedTubeExample) :
    |x.1| = 1 ∨ 2 ≤ |x.1| := by
  have h1 : 1 ≤ |x.1| := Int.one_le_abs x.ne_zero
  omega

private theorem int_abs_eq_one {z : ℤ} (h : |z| = 1) : z = 1 ∨ z = -1 :=
  (abs_eq (by norm_num)).mp h

private theorem two_le_cast_abs {z : ℤ} (hz : 2 ≤ |z|) : (2 : ℝ) ≤ |(z : ℝ)| := by
  exact_mod_cast hz

private theorem inv_two_abs_pos (x : SignedTubeExample) :
    0 < 1 / (2 * |(x.1 : ℝ)|) := by
  have hpos : (0 : ℝ) < |(x.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr x.ne_zero)
  positivity

private theorem inv_two_abs_le_quarter {x : SignedTubeExample} (hx : 2 ≤ |x.1|) :
    1 / (2 * |(x.1 : ℝ)|) ≤ 1 / 4 := by
  have h2 : (2 : ℝ) ≤ |(x.1 : ℝ)| := two_le_cast_abs hx
  have hpos : (0 : ℝ) < 2 * |(x.1 : ℝ)| := by linarith
  rw [div_le_div_iff₀ hpos (by norm_num)]
  linarith

private theorem signedTubeDist_self (x : SignedTubeExample) : signedTubeDist x x = 0 := by
  simp [signedTubeDist]

private theorem signedTubeDist_comm (x y : SignedTubeExample) :
    signedTubeDist x y = signedTubeDist y x := by
  by_cases hxy : x = y
  · rw [hxy]
  · have hyx : y ≠ x := Ne.symm hxy
    rcases abs_eq_one_or_two_le x with hx1 | hx2 <;>
      rcases abs_eq_one_or_two_le y with hy1 | hy2
    · simp [signedTubeDist, hxy, hyx, hx1, hy1]
    · have hnot : ¬ (|y.1| = 1) := by omega
      simp [signedTubeDist, hxy, hyx, hx1, hy2, hnot, mul_comm x.1 y.1]
    · have hnot : ¬ (|x.1| = 1) := by omega
      simp [signedTubeDist, hxy, hyx, hx2, hy1, hnot, mul_comm x.1 y.1]
    · have hnx : ¬ (|x.1| = 1) := by omega
      have hny : ¬ (|y.1| = 1) := by omega
      simp [signedTubeDist, hxy, hyx, hnx, hny, add_comm]

private theorem signedTubeDist_le_half (x y : SignedTubeExample) :
    signedTubeDist x y ≤ 1 / 2 := by
  by_cases hxy : x = y
  · simp [signedTubeDist, hxy]
  · rcases abs_eq_one_or_two_le x with hx1 | hx2 <;>
      rcases abs_eq_one_or_two_le y with hy1 | hy2
    · simp [signedTubeDist, hxy, hx1, hy1]
    · simp only [signedTubeDist, hxy, hx1, hy2, and_self, ite_false,
        show ¬ (|y.1| = 1) by omega, and_false]
      split_ifs <;> linarith [inv_two_abs_pos y]
    · simp only [signedTubeDist, hxy, hx2, hy1, and_self, ite_false,
        show ¬ (|x.1| = 1) by omega, false_and]
      split_ifs <;> linarith [inv_two_abs_pos x]
    · simp only [signedTubeDist, hxy, show ¬ (|x.1| = 1) by omega,
        show ¬ (|y.1| = 1) by omega, false_and, and_false, ite_false]
      linarith [inv_two_abs_le_quarter hx2, inv_two_abs_le_quarter hy2]

private theorem quarter_le_signedTubeDist_of_abs_one_left {x y : SignedTubeExample}
    (hxy : x ≠ y) (hx1 : |x.1| = 1) :
    1 / 4 ≤ signedTubeDist x y := by
  rcases abs_eq_one_or_two_le y with hy1 | hy2
  · simp [signedTubeDist, hxy, hx1, hy1]
    norm_num
  · simp only [signedTubeDist, hxy, hx1, hy2, and_self, ite_false,
      show ¬ (|y.1| = 1) by omega, and_false]
    split_ifs <;> linarith [inv_two_abs_le_quarter hy2]

private theorem signedTubeDist_pos_of_ne {x y : SignedTubeExample} (hxy : x ≠ y) :
    0 < signedTubeDist x y := by
  rcases abs_eq_one_or_two_le x with hx1 | hx2
  · linarith [quarter_le_signedTubeDist_of_abs_one_left hxy hx1]
  · rcases abs_eq_one_or_two_le y with hy1 | hy2
    · rw [signedTubeDist_comm]
      linarith [quarter_le_signedTubeDist_of_abs_one_left (Ne.symm hxy) hy1]
    · simp only [signedTubeDist, hxy, show ¬ (|x.1| = 1) by omega,
        show ¬ (|y.1| = 1) by omega, false_and, and_false, ite_false]
      linarith [inv_two_abs_pos x, inv_two_abs_pos y]

private theorem half_sub_inv_le_signedTubeDist_of_abs_one {x y : SignedTubeExample}
    (hx1 : |x.1| = 1) (hy2 : 2 ≤ |y.1|) :
    1 / 2 - 1 / (2 * |(y.1 : ℝ)|) ≤ signedTubeDist x y := by
  have hxy : x ≠ y := fun h ↦ by subst h; omega
  simp only [signedTubeDist, hxy, hx1, hy2, and_self, ite_false,
    show ¬ (|y.1| = 1) by omega, and_false]
  split_ifs <;> linarith [inv_two_abs_pos y]

private theorem signedTubeDist_two_le_two_le {x y : SignedTubeExample}
    (hxy : x ≠ y) (hx2 : 2 ≤ |x.1|) (hy2 : 2 ≤ |y.1|) :
    signedTubeDist x y = 1 / (2 * |(x.1 : ℝ)|) + 1 / (2 * |(y.1 : ℝ)|) := by
  simp [signedTubeDist, hxy, show ¬ (|x.1| = 1) by omega, show ¬ (|y.1| = 1) by omega]

private theorem signedTubeDist_triangle (x y z : SignedTubeExample) :
    signedTubeDist x z ≤ signedTubeDist x y + signedTubeDist y z := by
  by_cases hxz : x = z
  · subst hxz
    rw [signedTubeDist_self]
    have h1 : 0 ≤ signedTubeDist x y :=
      if h : x = y then by simp [signedTubeDist, h] else (signedTubeDist_pos_of_ne h).le
    have h2 : 0 ≤ signedTubeDist y x := by rwa [signedTubeDist_comm]
    linarith
  by_cases hxy : x = y
  · subst hxy
    simp [signedTubeDist_self]
  by_cases hyz : y = z
  · subst hyz
    simp [signedTubeDist_self]
  rcases abs_eq_one_or_two_le y with hy1 | hy2
  · have h1 : 1 / 4 ≤ signedTubeDist x y := by
      rw [signedTubeDist_comm]
      exact quarter_le_signedTubeDist_of_abs_one_left (Ne.symm hxy) hy1
    have h2 : 1 / 4 ≤ signedTubeDist y z :=
      quarter_le_signedTubeDist_of_abs_one_left hyz hy1
    linarith [signedTubeDist_le_half x z]
  · rcases abs_eq_one_or_two_le x with hx1 | hx2 <;>
      rcases abs_eq_one_or_two_le z with hz1 | hz2
    · have hne_val : x.1 ≠ z.1 := fun h ↦ hxz (SignedTubeExample.ext h)
      have hneg : z.1 = -x.1 := by
        have hx_pm : x.1 = 1 ∨ x.1 = -1 := int_abs_eq_one hx1
        have hz_pm : z.1 = 1 ∨ z.1 = -1 := int_abs_eq_one hz1
        omega
      have hprod_ne : x.1 * y.1 ≠ 0 := mul_ne_zero x.ne_zero y.ne_zero
      by_cases hpos : 0 < x.1 * y.1
      · have hzy_neg : ¬ (0 < z.1 * y.1) := by
          rw [hneg, neg_mul]
          omega
        have hd_yz : signedTubeDist y z = 1 / 2 := by
          rw [signedTubeDist_comm]
          simp [signedTubeDist, Ne.symm hyz, hz1, hy2, show ¬ (|y.1| = 1) by omega, hzy_neg]
        linarith [signedTubeDist_le_half x z, signedTubeDist_pos_of_ne hxy]
      · have hxy_eq : signedTubeDist x y = 1 / 2 := by
          simp [signedTubeDist, hxy, hx1, hy2, show ¬ (|y.1| = 1) by omega, hpos]
        linarith [signedTubeDist_le_half x z, signedTubeDist_pos_of_ne hyz]
    · have h1 := half_sub_inv_le_signedTubeDist_of_abs_one hx1 hy2
      have h2 := signedTubeDist_two_le_two_le hyz hy2 hz2
      linarith [signedTubeDist_le_half x z, inv_two_abs_pos z]
    · have h1 := signedTubeDist_two_le_two_le hxy hx2 hy2
      have h2 : 1 / 2 - 1 / (2 * |(y.1 : ℝ)|) ≤ signedTubeDist y z := by
        rw [signedTubeDist_comm]
        exact half_sub_inv_le_signedTubeDist_of_abs_one hz1 hy2
      linarith [signedTubeDist_le_half x z, inv_two_abs_pos x]
    · rw [signedTubeDist_two_le_two_le hxz hx2 hz2,
        signedTubeDist_two_le_two_le hxy hx2 hy2,
        signedTubeDist_two_le_two_le hyz hy2 hz2]
      linarith [inv_two_abs_pos y]

/-- `SignedTubeExample` (`ℤ \ {0}`) equipped with `signedTubeDist` is a metric space. -/
noncomputable instance instMetricSpaceSignedTubeExample : MetricSpace SignedTubeExample where
  dist := signedTubeDist
  dist_self := by exact signedTubeDist_self
  dist_comm := by exact signedTubeDist_comm
  dist_triangle := by exact signedTubeDist_triangle
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    linarith [signedTubeDist_pos_of_ne hne]

/-- Unfolding equation identifying `dist` on `SignedTubeExample` with `signedTubeDist`. -/
theorem dist_signedTubeExample_def (x y : SignedTubeExample) :
    dist x y = signedTubeDist x y :=
  rfl

/-- Exact open-ball characterization of `B_X(1, 1/2)` in `SignedTubeExample`: it consists precisely
of the positive integers. -/
@[grind =]
theorem mem_ball_posOne_half (x : SignedTubeExample) :
    x ∈ Metric.ball posOne (1 / 2) ↔ 0 < x.1 := by
  rw [Metric.mem_ball, dist_signedTubeExample_def]
  rcases abs_eq_one_or_two_le x with hx1 | hx2
  · rcases int_abs_eq_one hx1 with hx_pos | hx_neg
    · have hx_eq : x = posOne := SignedTubeExample.ext hx_pos
      subst hx_eq
      simp [signedTubeDist_self]
    · have hx_ne : x ≠ posOne := fun h ↦ by
        subst h
        norm_num at hx_neg
      simp [signedTubeDist, hx_ne, hx_neg]
  · have hx_ne : x ≠ posOne := fun h ↦ by
      subst h
      norm_num at hx2
    simp only [signedTubeDist, hx_ne, show ¬ (|x.1| = 1) by omega, posOne_val, abs_one,
      hx2, and_self, false_and, ite_false, ite_true, mul_one]
    split_ifs with hpos
    · exact ⟨fun _ ↦ hpos, fun _ ↦ by linarith [inv_two_abs_pos x]⟩
    · exact ⟨fun hlt ↦ absurd hlt (lt_irrefl _), fun h ↦ absurd h hpos⟩

/-- Exact open-ball characterization of `B_X(-1, 1/2)` in `SignedTubeExample`: it consists
precisely of the negative integers. -/
@[grind =]
theorem mem_ball_negOne_half (x : SignedTubeExample) :
    x ∈ Metric.ball negOne (1 / 2) ↔ x.1 < 0 := by
  rw [Metric.mem_ball, dist_signedTubeExample_def]
  rcases abs_eq_one_or_two_le x with hx1 | hx2
  · rcases int_abs_eq_one hx1 with hx_pos | hx_neg
    · have hx_ne : x ≠ negOne := fun h ↦ by
        subst h
        norm_num at hx_pos
      simp [signedTubeDist, hx_ne, hx_pos]
    · have hx_eq : x = negOne := SignedTubeExample.ext hx_neg
      subst hx_eq
      simp [signedTubeDist_self]
  · have hx_ne : x ≠ negOne := fun h ↦ by
      subst h
      norm_num at hx2
    have hmul : 0 < x.1 * (-1) ↔ x.1 < 0 := by omega
    simp only [signedTubeDist, hx_ne, show ¬ (|x.1| = 1) by omega, negOne_val, abs_neg,
      abs_one, hx2, and_self, false_and, ite_false, ite_true, hmul]
    split_ifs with hneg
    · exact ⟨fun _ ↦ hneg, fun _ ↦ by linarith [inv_two_abs_pos x]⟩
    · exact ⟨fun hlt ↦ absurd hlt (lt_irrefl _), fun h ↦ absurd h hneg⟩

/-- The metric space `SignedTubeExample` has bounded diameter (`Set.univ` is bounded). -/
theorem isBounded_univ_signedTubeExample :
    Bornology.IsBounded (Set.univ : Set SignedTubeExample) := by
  refine Metric.isBounded_closedBall (x := posOne) (r := 1 / 2) |>.subset fun x _ ↦ ?_
  rw [Metric.mem_closedBall, dist_signedTubeExample_def]
  exact signedTubeDist_le_half x posOne

/-- The bounded metric space `SignedTubeExample` is not compact. -/
theorem not_compactSpace_signedTubeExample : ¬ CompactSpace SignedTubeExample := by
  intro hcomp
  let rad : SignedTubeExample → ℝ := fun z ↦ min (1 / 4) (1 / (2 * |(z.1 : ℝ)|))
  have hrad_pos : ∀ z : SignedTubeExample, 0 < rad z :=
    fun z ↦ lt_min (by norm_num) (inv_two_abs_pos z)
  have hball_eq : ∀ z : SignedTubeExample, Metric.ball z (rad z) = {z} := by
    intro z
    ext w
    rw [Set.mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, fun h ↦ by subst h; exact Metric.mem_ball_self (hrad_pos w)⟩
    rw [Metric.mem_ball] at hw
    by_contra hne
    rw [dist_signedTubeExample_def] at hw
    rcases abs_eq_one_or_two_le z with hz1 | hz2
    · have hge : 1 / 4 ≤ signedTubeDist w z := by
        rw [signedTubeDist_comm]
        exact quarter_le_signedTubeDist_of_abs_one_left (Ne.symm hne) hz1
      have hle : rad z ≤ 1 / 4 := min_le_left _ _
      linarith
    · rcases abs_eq_one_or_two_le w with hw1 | hw2
      · have hge : 1 / 4 ≤ signedTubeDist w z :=
          quarter_le_signedTubeDist_of_abs_one_left hne hw1
        have hle : rad z ≤ 1 / 4 := min_le_left _ _
        linarith
      · rw [signedTubeDist_two_le_two_le hne hw2 hz2] at hw
        have hle : rad z ≤ 1 / (2 * |(z.1 : ℝ)|) := min_le_right _ _
        linarith [inv_two_abs_pos w]
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun z : SignedTubeExample ↦ Metric.ball z (rad z))
    (fun _ ↦ Metric.isOpen_ball)
    (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (hrad_pos z)⟩)
  let M : ℕ := s.sup (fun z ↦ z.1.natAbs) + 1
  let w : SignedTubeExample := ⟨(M : ℤ), by omega⟩
  obtain ⟨z, hzs, hwz⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ w))
  rw [hball_eq z, Set.mem_singleton_iff] at hwz
  subst hwz
  have hle : w.1.natAbs ≤ s.sup (fun z ↦ z.1.natAbs) :=
    Finset.le_sup (f := fun z : SignedTubeExample ↦ z.1.natAbs) hzs
  have hM : w.1.natAbs = M := by simp [w]
  omega

/-- The diagonal of `SignedTubeExample × SignedTubeExample` is covered by the union of the two open
ball squares `B_X(1, 1/2) × B_X(1, 1/2)` and `B_X(-1, 1/2) × B_X(-1, 1/2)`. -/
theorem signedTubeExample_diagonal_covered :
    {p : SignedTubeExample × SignedTubeExample | p.1 = p.2} ⊆
      (Metric.ball posOne (1 / 2) ×ˢ Metric.ball posOne (1 / 2)) ∪
        (Metric.ball negOne (1 / 2) ×ˢ Metric.ball negOne (1 / 2)) := by
  rintro ⟨x, y⟩ (rfl : x = y)
  rcases lt_trichotomy 0 x.1 with hpos | hzero | hneg
  · exact Or.inl ⟨mem_ball_posOne_half x |>.mpr hpos, mem_ball_posOne_half x |>.mpr hpos⟩
  · exact absurd hzero.symm x.ne_zero
  · exact Or.inr ⟨mem_ball_negOne_half x |>.mpr hneg, mem_ball_negOne_half x |>.mpr hneg⟩

/-- No positive uniform tube `⋃ k, B_X(k, δ) × B_X(k, δ)` (`δ > 0`) around the diagonal of
`SignedTubeExample` fits inside
`(B_X(1, 1/2) × B_X(1, 1/2)) ∪ (B_X(-1, 1/2) × B_X(-1, 1/2))`. -/
theorem signedTubeExample_no_uniform_tube (δ : ℝ) (hδ : 0 < δ) :
    ¬ ((⋃ k : SignedTubeExample, Metric.ball k δ ×ˢ Metric.ball k δ) ⊆
        (Metric.ball posOne (1 / 2) ×ˢ Metric.ball posOne (1 / 2)) ∪
          (Metric.ball negOne (1 / 2) ×ˢ Metric.ball negOne (1 / 2))) := by
  intro hsub
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  let n : ℕ := m + 2
  have hn_lt : 1 / (n : ℝ) < δ := by
    refine lt_of_le_of_lt ?_ hm
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.le_succ (m + 1)
    exact one_div_le_one_div_of_le hpos hle
  let x : SignedTubeExample := ⟨(n : ℤ), by omega⟩
  let y : SignedTubeExample := ⟨-(n : ℤ), by omega⟩
  have hxy_ne : y ≠ x := fun h ↦ by
    have hval : -(n : ℤ) = (n : ℤ) := congrArg SignedTubeExample.val h
    omega
  have hx2 : 2 ≤ |x.1| := by
    change 2 ≤ |(n : ℤ)|
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.le_add_left 2 m
  have hy2 : 2 ≤ |y.1| := by
    change 2 ≤ |-(n : ℤ)|
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.le_add_left 2 m
  have hdist_yx : dist y x < δ := by
    rw [dist_signedTubeExample_def, signedTubeDist_two_le_two_le hxy_ne hy2 hx2]
    have hx_abs : |(x.1 : ℝ)| = (n : ℝ) := by
      simp [x]
    have hy_abs : |(y.1 : ℝ)| = (n : ℝ) := by
      simp [y]
    rw [hx_abs, hy_abs]
    have hsum : 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) = 1 / (n : ℝ) := by ring
    linarith
  have hmem_tube : (x, y) ∈ ⋃ k : SignedTubeExample, Metric.ball k δ ×ˢ Metric.ball k δ :=
    Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ, Metric.mem_ball.mpr hdist_yx⟩
  rcases hsub hmem_tube with ⟨_, hy_pos⟩ | ⟨hx_neg, _⟩
  · have hy_gt : 0 < y.1 := (mem_ball_posOne_half y).mp hy_pos
    change 0 < -(n : ℤ) at hy_gt
    omega
  · have hx_lt : x.1 < 0 := (mem_ball_negOne_half x).mp hx_neg
    change (n : ℤ) < 0 at hx_lt
    omega

end SignedTubeCounterexample

end Papers.arxiv_2205_04543
