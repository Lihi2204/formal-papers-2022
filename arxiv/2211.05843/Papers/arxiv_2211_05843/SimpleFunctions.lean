module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Bartl and Miklós Pintér,
   "The κ-core and the κ-balancedness of TU games", arXiv:2211.05843 (v1),
   https://arxiv.org/abs/2211.05843. Original paper copyright (c) 2022 David Bartl and
   Miklós Pintér, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Papers.arxiv_2211_05843.KappaAdditive

/-!
# Simple Functions $\Lambda(\mathcal{A})$, Dunford–Schwartz Duality, and Separating Dual Pairs

This module formalizes the normed space $\Lambda(\mathcal{A}) \subseteq \ell^\infty(N, \mathbb{R})$
of simple $\mathcal{A}$-measurable functions, the total variation norm on
$\mathrm{ba}(\mathcal{A})$, the Dunford–Schwartz isometric linear isomorphism
$\mathrm{ba}(\mathcal{A}) \simeq_{\mathbb{R}} (\Lambda(\mathcal{A}))^\star$, and the dual-pair
separation lemma proving that $(\Lambda(\mathcal{A}), \mathrm{ba}^\kappa(\mathcal{A}))$ is a
separating dual pair of vector spaces for every cardinal $\kappa$, from Section 3 of David Bartl
and Miklós Pintér, *"The $\kappa$-core and the $\kappa$-balancedness of TU games"*
(`arXiv:2211.05843v1`).

## Main declarations

- `Papers.arxiv_2211_05843.indicatorLp`, `Papers.arxiv_2211_05843.finsuppToLp`,
  `Papers.arxiv_2211_05843.SimpleSetFun`,
  `Papers.arxiv_2211_05843.SimpleSetFun.ofFinsupp`,
  `Papers.arxiv_2211_05843.SimpleSetFun.indicator`,
  `Papers.arxiv_2211_05843.SimpleSetFun.norm_eq_iSup`:
  the normed linear space $\Lambda(\mathcal{A}) \subseteq \ell^\infty(N, \mathbb{R})$ of simple
  set functions and coalition characteristic functions $\chi_S$.
- `Papers.arxiv_2211_05843.BoundedCharge.variationNorm`,
  `Papers.arxiv_2211_05843.BoundedCharge.abs_finsupp_sum_le_variationNorm_mul_norm`,
  `Papers.arxiv_2211_05843.BoundedCharge.toStrongDual`,
  `Papers.arxiv_2211_05843.BoundedCharge.norm_toStrongDual_eq_variationNorm`:
  total variation norm on $\mathrm{ba}(\mathcal{A})$ and the Dunford–Schwartz isometric linear
  isomorphism $\mathrm{ba}(\mathcal{A}) \simeq_{\mathbb{R}} (\Lambda(\mathcal{A}))^\star$.
- `Papers.arxiv_2211_05843.kappaDualSubmodule`,
  `Papers.arxiv_2211_05843.exists_mem_kappaAdditiveSubmodule_toStrongDual_ne_zero`,
  `Papers.arxiv_2211_05843.separatingLeft_kappaDualSubmodule`:
  the algebraic-dual subspace induced by $\mathrm{ba}^\kappa(\mathcal{A})$ and separation showing
  that $(\Lambda(\mathcal{A}), \mathrm{ba}^\kappa(\mathcal{A}))$ is a separating dual pair.

## Source correspondence

- `main.tex` (`arXiv:2211.05843v1`, ):
  - Lines 298–340: $\mathbb{R}^{(\mathcal{A})}$, $\Lambda(\mathcal{A})$,
    supremum norm, and the Dunford–Schwartz isometric linear isomorphism
    $(\Lambda(\mathcal{A}))^\star \cong \mathrm{ba}(\mathcal{A})$.
  - Lines 348–354 (Lemma 8, ): `kappaDualSubmodule`,
    `exists_mem_kappaAdditiveSubmodule_toStrongDual_ne_zero`, and
    `separatingLeft_kappaDualSubmodule`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_05843

open Filter Function MeasureTheory Set
open scoped Cardinal ENNReal NNReal Topology

universe u v

variable {N : Type u}

/-! ### Simple functions $\Lambda(\mathcal{A})$ -/

/-- Characteristic function $\chi_S \in \ell^\infty(N, \mathbb{R})$ of a subset `S : Set N`. -/
noncomputable def indicatorLp (S : Set N) : lp (fun _ : N ↦ ℝ) ∞ :=
  ⟨S.indicator (fun _ ↦ (1 : ℝ)), memℓp_infty ⟨1, by
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ S <;> simp [hx]⟩⟩

/-- Pointwise evaluation of `indicatorLp`. -/
@[simp, grind =]
theorem indicatorLp_apply (S : Set N) (x : N) :
    indicatorLp S x = S.indicator (fun _ ↦ (1 : ℝ)) x :=
  rfl

/-- Characteristic function of the empty set in `ℓ^∞(N, ℝ)` is `0`. -/
@[simp]
theorem indicatorLp_empty : indicatorLp (∅ : Set N) = 0 := by
  ext x; simp

/-- Disjoint union additivity of `indicatorLp`. -/
theorem indicatorLp_union_disjoint {S T : Set N} (hdisj : Disjoint S T) :
    indicatorLp (S ∪ T) = indicatorLp S + indicatorLp T := by
  ext x; simp [Set.indicator_union_of_disjoint hdisj]

/-- Linear map $\mathbb{R}^{(\mathcal{A})} \to \ell^\infty(N, \mathbb{R})$ sending a finitely
supported weight vector `w : 𝒜 →₀ ℝ` to $\sum_{S \in \mathcal{A}} w_S \chi_S$. -/
noncomputable def finsuppToLp (𝒜 : Set (Set N)) : (𝒜 →₀ ℝ) →ₗ[ℝ] lp (fun _ : N ↦ ℝ) ∞ :=
  Finsupp.linearCombination ℝ (fun S : 𝒜 ↦ indicatorLp S.1)

/-- Definitional unfolding of `finsuppToLp`. -/
theorem finsuppToLp_def (𝒜 : Set (Set N)) (w : 𝒜 →₀ ℝ) :
    finsuppToLp 𝒜 w = w.sum (fun S r ↦ r • indicatorLp S.1) :=
  Finsupp.linearCombination_apply _ w

/-- Action of `finsuppToLp` on a single basis element `Finsupp.single S r`. -/
@[simp, grind =]
theorem finsuppToLp_single (𝒜 : Set (Set N)) (S : 𝒜) (r : ℝ) :
    finsuppToLp 𝒜 (Finsupp.single S r) = r • indicatorLp S.1 := by
  simp [finsuppToLp]

/-- Pointwise evaluation of `finsuppToLp 𝒜 w` at `x : N`. -/
@[simp, grind =]
theorem finsuppToLp_apply (𝒜 : Set (Set N)) (w : 𝒜 →₀ ℝ) (x : N) :
    finsuppToLp 𝒜 w x = w.sum (fun S r ↦ r * S.1.indicator (fun _ ↦ (1 : ℝ)) x) := by
  rw [finsuppToLp_def, Finsupp.sum, Finsupp.sum, lp.coeFn_sum]
  simp [Finset.sum_apply]

/-- The normed linear space $\Lambda(\mathcal{A}) \subseteq \ell^\infty(N, \mathbb{R})$ of
`𝒜`-measurable simple functions, defined as the range of `finsuppToLp 𝒜`. -/
noncomputable def SimpleSetFun (𝒜 : Set (Set N)) : Submodule ℝ (lp (fun _ : N ↦ ℝ) ∞) :=
  LinearMap.range (finsuppToLp 𝒜)

namespace SimpleSetFun

/-- Canonical surjective linear map $\mathbb{R}^{(\mathcal{A})} \to \Lambda(\mathcal{A})$. -/
noncomputable def ofFinsupp (𝒜 : Set (Set N)) : (𝒜 →₀ ℝ) →ₗ[ℝ] SimpleSetFun 𝒜 :=
  (finsuppToLp 𝒜).rangeRestrict

/-- Coercion of `SimpleSetFun.ofFinsupp 𝒜 w` to `lp (fun _ : N ↦ ℝ) ∞`. -/
@[simp, grind =]
theorem coe_ofFinsupp (𝒜 : Set (Set N)) (w : 𝒜 →₀ ℝ) :
    (ofFinsupp 𝒜 w : lp (fun _ : N ↦ ℝ) ∞) = finsuppToLp 𝒜 w :=
  rfl

/-- `SimpleSetFun.ofFinsupp 𝒜` is surjective onto `SimpleSetFun 𝒜`. -/
theorem surjective_ofFinsupp (𝒜 : Set (Set N)) :
    Surjective (ofFinsupp 𝒜) :=
  LinearMap.surjective_rangeRestrict (finsuppToLp 𝒜)

/-- Characteristic function $\chi_S \in \Lambda(\mathcal{A})$ of a coalition `S : 𝒜`. -/
noncomputable def indicator (𝒜 : Set (Set N)) (S : 𝒜) : SimpleSetFun 𝒜 :=
  ofFinsupp 𝒜 (Finsupp.single S 1)

/-- Definitional unfolding of `SimpleSetFun.indicator`. -/
theorem indicator_def (𝒜 : Set (Set N)) (S : 𝒜) :
    indicator 𝒜 S = ofFinsupp 𝒜 (Finsupp.single S 1) :=
  rfl

/-- Coercion of `SimpleSetFun.indicator 𝒜 S` to `lp (fun _ : N ↦ ℝ) ∞`. -/
@[simp, grind =]
theorem coe_indicator (𝒜 : Set (Set N)) (S : 𝒜) :
    (indicator 𝒜 S : lp (fun _ : N ↦ ℝ) ∞) = indicatorLp S.1 := by
  simp [indicator_def]

/-- Pointwise evaluation of `SimpleSetFun.indicator 𝒜 S`. -/
@[grind =]
theorem indicator_apply (𝒜 : Set (Set N)) (S : 𝒜) (x : N) :
    (indicator 𝒜 S).1 x = S.1.indicator (fun _ ↦ (1 : ℝ)) x := by
  rw [coe_indicator, indicatorLp_apply]

/-- Characteristic function of `∅` in `SimpleSetFun 𝒜` is `0`. -/
@[simp]
theorem indicator_empty {𝒜 : Set (Set N)} (h0 : ∅ ∈ 𝒜) :
    indicator 𝒜 ⟨∅, h0⟩ = 0 := by
  apply Subtype.ext; ext x; simp

/-- Disjoint union additivity of `SimpleSetFun.indicator`. -/
theorem indicator_union_disjoint {𝒜 : Set (Set N)} {S T : Set N}
    (hS : S ∈ 𝒜) (hT : T ∈ 𝒜) (hST : S ∪ T ∈ 𝒜) (hdisj : Disjoint S T) :
    indicator 𝒜 ⟨S ∪ T, hST⟩ = indicator 𝒜 ⟨S, hS⟩ + indicator 𝒜 ⟨T, hT⟩ := by
  apply Subtype.ext
  rw [Submodule.coe_add, coe_indicator, coe_indicator, coe_indicator]
  exact indicatorLp_union_disjoint hdisj

/-- Decomposition of `SimpleSetFun.ofFinsupp 𝒜 w` into a `Finsupp.sum` of indicators. -/
theorem ofFinsupp_eq_sum_indicator (𝒜 : Set (Set N)) (w : 𝒜 →₀ ℝ) :
    ofFinsupp 𝒜 w = w.sum (fun S r ↦ r • indicator 𝒜 S) := by
  apply Subtype.ext
  have hcoe : ((w.sum (fun S r ↦ r • indicator 𝒜 S) : SimpleSetFun 𝒜) :
      lp (fun _ : N ↦ ℝ) ∞) =
      w.sum (fun S r ↦ r • (indicator 𝒜 S : lp (fun _ : N ↦ ℝ) ∞)) := by
    rw [Finsupp.sum, Finsupp.sum]; simp
  rw [coe_ofFinsupp, finsuppToLp_def, hcoe]
  refine Finsupp.sum_congr fun S _ ↦ ?_
  rw [coe_indicator]

/-- Supremum-norm formula $\|f\| = \sup_{x \in N} |f(x)|$ on `SimpleSetFun 𝒜`. -/
theorem norm_eq_iSup (𝒜 : Set (Set N)) (f : SimpleSetFun 𝒜) :
    ‖f‖ = ⨆ x : N, |f.1 x| := by
  change ‖f.1‖ = ⨆ x : N, |f.1 x|
  rw [lp.norm_eq_ciSup]
  simp_rw [Real.norm_eq_abs]

/-- Pointwise bound `|f(x)| ≤ ‖f‖` for `f : SimpleSetFun 𝒜`. -/
theorem abs_apply_le_norm {𝒜 : Set (Set N)} (f : SimpleSetFun 𝒜) (x : N) :
    |f.1 x| ≤ ‖f‖ := by
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by simp) f.1 x

end SimpleSetFun

/-! ### Variation norm and Dunford–Schwartz duality -/

namespace BoundedCharge

/-- Total variation norm of a bounded charge `μ ∈ ba(𝒜)` over pairwise disjoint finite subfamilies
of `𝒜`. -/
noncomputable def variationNorm {𝒜 : Set (Set N)} (μ : BoundedCharge 𝒜) : ℝ :=
  sSup {r : ℝ | ∃ F : Finset 𝒜, (F : Set 𝒜).Pairwise (Disjoint on Subtype.val) ∧
    r = ∑ S ∈ F, |μ S|}

/-- Definitional unfolding of `BoundedCharge.variationNorm`. -/
theorem variationNorm_def {𝒜 : Set (Set N)} (μ : BoundedCharge 𝒜) :
    μ.variationNorm =
      sSup {r : ℝ | ∃ F : Finset 𝒜, (F : Set 𝒜).Pairwise (Disjoint on Subtype.val) ∧
        r = ∑ S ∈ F, |μ S|} :=
  rfl

private lemma variationSet_bddAbove {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : BoundedCharge 𝒜) :
    BddAbove {r : ℝ | ∃ F : Finset 𝒜, (F : Set 𝒜).Pairwise (Disjoint on Subtype.val) ∧
      r = ∑ S ∈ F, |μ S|} := by
  classical
  obtain ⟨M, hM⟩ := μ.bdd'
  refine ⟨2 * max M 0, ?_⟩
  rintro r ⟨F, hdisj, rfl⟩
  let Fpos := F.filter (fun S ↦ 0 ≤ μ S)
  let Fneg := F.filter (fun S ↦ μ S < 0)
  have hsplit : ∑ S ∈ F, |μ S| = ∑ S ∈ Fpos, μ S - ∑ S ∈ Fneg, μ S := by
    have hunion : F = Fpos ∪ Fneg := by
      ext S
      simp only [Fpos, Fneg, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hS ↦ (le_or_gt 0 (μ S)).elim (fun h ↦ Or.inl ⟨hS, h⟩) (fun h ↦ Or.inr ⟨hS, h⟩),
        by rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS⟩
    have hdisj_pn : Disjoint Fpos Fneg := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; linarith
    conv_lhs => rw [hunion, Finset.sum_union hdisj_pn]
    have hp : ∑ S ∈ Fpos, |μ S| = ∑ S ∈ Fpos, μ S :=
      Finset.sum_congr rfl fun S hS ↦ abs_of_nonneg (Finset.mem_filter.mp hS).2
    have hn : ∑ S ∈ Fneg, |μ S| = -∑ S ∈ Fneg, μ S := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun S hS ↦ abs_of_neg (Finset.mem_filter.mp hS).2
    rw [hp, hn, sub_eq_add_neg]
  have hadd := μ.isAdditiveSetFun h𝒜
  have hdisj_pos : (Fpos : Set 𝒜).PairwiseDisjoint Subtype.val :=
    hdisj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ F))
  have hdisj_neg : (Fneg : Set 𝒜).PairwiseDisjoint Subtype.val :=
    hdisj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ F))
  have hpos_le : ∑ S ∈ Fpos, μ S ≤ max M 0 := by
    rw [← hadd.apply_biUnion_finset_coe Fpos (fun S ↦ S) hdisj_pos]
    exact (le_abs_self _).trans ((hM _).trans (le_max_left _ _))
  have hneg_le : -∑ S ∈ Fneg, μ S ≤ max M 0 := by
    rw [← hadd.apply_biUnion_finset_coe Fneg (fun S ↦ S) hdisj_neg]
    exact (neg_le_abs _).trans ((hM _).trans (le_max_left _ _))
  linarith

private lemma variationSet_nonempty {𝒜 : Set (Set N)} (μ : BoundedCharge 𝒜) :
    {r : ℝ | ∃ F : Finset 𝒜, (F : Set 𝒜).Pairwise (Disjoint on Subtype.val) ∧
      r = ∑ S ∈ F, |μ S|}.Nonempty :=
  ⟨0, ∅, by simp, by simp⟩

/-- Nonnegativity of `BoundedCharge.variationNorm` on an algebra of sets. -/
theorem variationNorm_nonneg {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜) (μ : BoundedCharge 𝒜) :
    0 ≤ μ.variationNorm :=
  le_csSup (variationSet_bddAbove h𝒜 μ) ⟨∅, by simp, by simp⟩

/-- Any pairwise disjoint finite sum `∑ S ∈ F, |μ S|` is bounded by `μ.variationNorm`. -/
theorem sum_abs_le_variationNorm {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜) (μ : BoundedCharge 𝒜)
    (F : Finset 𝒜) (hdisj : (F : Set 𝒜).Pairwise (Disjoint on Subtype.val)) :
    ∑ S ∈ F, |μ S| ≤ μ.variationNorm :=
  le_csSup (variationSet_bddAbove h𝒜 μ) ⟨F, hdisj, rfl⟩

private def mintermSet {𝒜 : Set (Set N)} [DecidableEq 𝒜] (F : Finset 𝒜) (σ : Finset 𝒜) : Set N :=
  ⋂ S ∈ F, if S ∈ σ then S.1 else S.1ᶜ

private lemma mem_mintermSet_iff {𝒜 : Set (Set N)} [DecidableEq 𝒜] (F σ : Finset 𝒜) (x : N) :
    x ∈ mintermSet F σ ↔ ∀ S ∈ F, x ∈ (if S ∈ σ then S.1 else S.1ᶜ) := by
  simp [mintermSet]

private lemma mintermSet_mem {𝒜 : Set (Set N)} [DecidableEq 𝒜] (h𝒜 : IsSetAlgebra 𝒜)
    (F σ : Finset 𝒜) : mintermSet F σ ∈ 𝒜 := by
  refine h𝒜.biInter_mem F fun S _ ↦ ?_
  by_cases h : S ∈ σ
  · simp [h, S.2]
  · simp [h, h𝒜.compl_mem S.2]

private lemma pairwiseDisjoint_mintermSet {𝒜 : Set (Set N)} [DecidableEq 𝒜] (F : Finset 𝒜) :
    (F.powerset : Set (Finset 𝒜)).PairwiseDisjoint (mintermSet F) := by
  intro σ₁ h₁ σ₂ h₂ hne
  rw [Finset.mem_coe, Finset.mem_powerset] at h₁ h₂
  have hex : ∃ S ∈ F, (S ∈ σ₁) ≠ (S ∈ σ₂) := by
    by_contra hall; push Not at hall; apply hne; ext S
    by_cases hSF : S ∈ F
    · exact (hall S hSF).to_iff
    · exact ⟨fun h ↦ (hSF (h₁ h)).elim, fun h ↦ (hSF (h₂ h)).elim⟩
  obtain ⟨S, hSF, hS⟩ := hex
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have p1 := (mem_mintermSet_iff F σ₁ x).mp hx₁ S hSF
  have p2 := (mem_mintermSet_iff F σ₂ x).mp hx₂ S hSF
  by_cases hm₁ : S ∈ σ₁ <;> by_cases hm₂ : S ∈ σ₂
  · exact hS (by simp [hm₁, hm₂])
  · simp only [hm₁, ↓reduceIte] at p1; simp only [hm₂, ↓reduceIte] at p2; exact p2 p1
  · simp only [hm₁, ↓reduceIte] at p1; simp only [hm₂, ↓reduceIte] at p2; exact p1 p2
  · exact hS (by simp [hm₁, hm₂])

private lemma set_eq_biUnion_mintermSet {𝒜 : Set (Set N)} [DecidableEq 𝒜] (F : Finset 𝒜) {S : 𝒜}
    (hSF : S ∈ F) :
    S.1 = ⋃ σ ∈ F.powerset.filter (fun σ ↦ S ∈ σ), mintermSet F σ := by
  classical
  ext x
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · intro hxS
    let σx := F.filter (fun T ↦ x ∈ T.1)
    refine ⟨σx, ⟨Finset.filter_subset _ F, Finset.mem_filter.mpr ⟨hSF, hxS⟩⟩, ?_⟩
    rw [mem_mintermSet_iff]
    intro T hTF
    by_cases hxT : x ∈ T.1
    · have hmem : T ∈ σx := Finset.mem_filter.mpr ⟨hTF, hxT⟩
      simp [hmem, hxT]
    · have hnot : T ∉ σx := fun h ↦ hxT (Finset.mem_filter.mp h).2
      simp [hnot, hxT]
  · rintro ⟨σ, ⟨_, hSσ⟩, hx⟩
    simpa [hSσ] using (mem_mintermSet_iff F σ x).mp hx S hSF

/-- Minterm bound: for any `w : 𝒜 →₀ ℝ` and `μ : BoundedCharge 𝒜` on an algebra of sets `𝒜`,
`|∑ S, w_S μ(S)| ≤ μ.variationNorm * ‖finsuppToLp 𝒜 w‖`. -/
theorem abs_finsupp_sum_le_variationNorm_mul_norm {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : BoundedCharge 𝒜) (w : 𝒜 →₀ ℝ) :
    |w.sum (fun S r ↦ r * μ S)| ≤ μ.variationNorm * ‖finsuppToLp 𝒜 w‖ := by
  classical
  let F : Finset 𝒜 := w.support
  let P : Finset (Finset 𝒜) := F.powerset
  let A : Finset 𝒜 → 𝒜 := fun σ ↦ ⟨mintermSet F σ, mintermSet_mem h𝒜 F σ⟩
  have hadd := μ.isAdditiveSetFun h𝒜
  have hμ_expand : ∀ S ∈ F,
      μ S = ∑ σ ∈ P.filter (fun σ ↦ S ∈ σ), μ (A σ) := by
    intro S hSF
    have hdisj : ((P.filter (fun σ ↦ S ∈ σ) : Set (Finset 𝒜))).PairwiseDisjoint
        (fun σ ↦ (A σ : Set N)) :=
      (pairwiseDisjoint_mintermSet F).subset
        (Finset.coe_subset.mpr (Finset.filter_subset _ P))
    have hu := hadd.apply_biUnion_finset_coe (P.filter (fun σ ↦ S ∈ σ)) A hdisj
    have heq : (⟨⋃ σ ∈ P.filter (fun σ ↦ S ∈ σ), (A σ : Set N),
        h𝒜.biUnion_mem _ (fun σ _ ↦ (A σ).2)⟩ : 𝒜) = S :=
      Subtype.ext (set_eq_biUnion_mintermSet F hSF).symm
    rwa [heq] at hu
  have hsum_eq : w.sum (fun S r ↦ r * μ S) =
      ∑ σ ∈ P, (∑ S ∈ F, if S ∈ σ then w S else 0) * μ (A σ) := by
    rw [Finsupp.sum]
    have step1 : ∑ S ∈ F, w S * μ S =
        ∑ S ∈ F, ∑ σ ∈ P, (if S ∈ σ then w S else 0) * μ (A σ) := by
      refine Finset.sum_congr rfl fun S hSF ↦ ?_
      rw [hμ_expand S hSF, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      split_ifs <;> ring
    rw [step1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ ↦ (Finset.sum_mul _ _ _).symm
  have hterm_le : ∀ σ ∈ P,
      |(∑ S ∈ F, if S ∈ σ then w S else 0) * μ (A σ)| ≤
        ‖finsuppToLp 𝒜 w‖ * |μ (A σ)| := by
    intro σ _; rw [abs_mul]
    by_cases hne : (A σ : Set N).Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hval_x : finsuppToLp 𝒜 w x = ∑ S ∈ F, if S ∈ σ then w S else 0 := by
        rw [finsuppToLp_apply, Finsupp.sum]
        refine Finset.sum_congr rfl fun S hSF ↦ ?_
        have hxS := (mem_mintermSet_iff F σ x).mp hx S hSF
        by_cases hσ : S ∈ σ
        · simp only [hσ, ↓reduceIte] at hxS ⊢; simp [hxS]
        · simp only [hσ, ↓reduceIte] at hxS ⊢; have hnot : x ∉ S.1 := hxS; simp [hnot]
      have hbound_x : |finsuppToLp 𝒜 w x| ≤ ‖finsuppToLp 𝒜 w‖ := by
        simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by simp) (finsuppToLp 𝒜 w) x
      rw [← hval_x]
      exact mul_le_mul_of_nonneg_right hbound_x (abs_nonneg _)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have heq0 : A σ = ⟨∅, h𝒜.empty_mem⟩ := Subtype.ext hne
      rw [heq0, μ.apply_empty h𝒜.empty_mem, abs_zero, mul_zero, mul_zero]
  have hsum_atoms_le : ∑ σ ∈ P, |μ (A σ)| ≤ μ.variationNorm := by
    let Upos := P.filter (fun σ ↦ (A σ : Set N).Nonempty)
    have hvanish : ∑ σ ∈ P, |μ (A σ)| = ∑ σ ∈ Upos, |μ (A σ)| := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ P) fun σ hσP hnot ↦ ?_
      rw [Finset.mem_filter] at hnot
      have hemp : ¬ (A σ : Set N).Nonempty := fun h ↦ hnot ⟨hσP, h⟩
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have heq0 : A σ = ⟨∅, h𝒜.empty_mem⟩ := Subtype.ext hemp
      simp [heq0]
    have hinj : Set.InjOn A Upos := by
      intro σ₁ h₁ σ₂ h₂ hEq
      rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      by_contra hne
      obtain ⟨x, hx⟩ := h₁.2
      have hx₂ : x ∈ (A σ₂ : Set N) := congrArg Subtype.val hEq ▸ hx
      exact Set.disjoint_left.mp (pairwiseDisjoint_mintermSet F h₁.1 h₂.1 hne) hx hx₂
    let G : Finset 𝒜 := Upos.image A
    have hG_disj : (G : Set 𝒜).Pairwise (Disjoint on Subtype.val) := by
      intro x hx y hy hne
      rw [Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨σ₁, h₁, rfl⟩ := hx; obtain ⟨σ₂, h₂, rfl⟩ := hy
      rw [Finset.mem_filter] at h₁ h₂
      exact pairwiseDisjoint_mintermSet F h₁.1 h₂.1 (fun h ↦ hne (congrArg A h))
    have himg : ∑ x ∈ G, |μ x| = ∑ σ ∈ Upos, |μ (A σ)| :=
      Finset.sum_image (f := fun x : 𝒜 ↦ |μ x|) hinj
    rw [hvanish, ← himg]
    exact sum_abs_le_variationNorm h𝒜 μ G hG_disj
  calc |w.sum (fun S r ↦ r * μ S)|
    _ = |∑ σ ∈ P, (∑ S ∈ F, if S ∈ σ then w S else 0) * μ (A σ)| := by rw [hsum_eq]
    _ ≤ ∑ σ ∈ P, |(∑ S ∈ F, if S ∈ σ then w S else 0) * μ (A σ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ ∈ P, ‖finsuppToLp 𝒜 w‖ * |μ (A σ)| := Finset.sum_le_sum hterm_le
    _ = ‖finsuppToLp 𝒜 w‖ * ∑ σ ∈ P, |μ (A σ)| := (Finset.mul_sum _ _ _).symm
    _ ≤ ‖finsuppToLp 𝒜 w‖ * μ.variationNorm :=
      mul_le_mul_of_nonneg_left hsum_atoms_le (norm_nonneg _)
    _ = μ.variationNorm * ‖finsuppToLp 𝒜 w‖ := mul_comm _ _

private lemma finsupp_sum_eq_of_ofFinsupp_eq {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : BoundedCharge 𝒜) {w₁ w₂ : 𝒜 →₀ ℝ}
    (hw : SimpleSetFun.ofFinsupp 𝒜 w₁ = SimpleSetFun.ofFinsupp 𝒜 w₂) :
    w₁.sum (fun S r ↦ r * μ S) = w₂.sum (fun S r ↦ r * μ S) := by
  have hker : finsuppToLp 𝒜 (w₁ - w₂) = 0 := by
    rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hw
  have hle := abs_finsupp_sum_le_variationNorm_mul_norm h𝒜 μ (w₁ - w₂)
  rw [hker, norm_zero, mul_zero, abs_nonpos_iff] at hle
  have hlin : (w₁ - w₂).sum (fun S r ↦ r * μ S) =
      w₁.sum (fun S r ↦ r * μ S) - w₂.sum (fun S r ↦ r * μ S) :=
    map_sub (Finsupp.linearCombination ℝ ⇑μ) w₁ w₂
  linarith

/-- Linear functional on `SimpleSetFun 𝒜` induced by `μ : BoundedCharge 𝒜` on an algebra of sets. -/
noncomputable def toLinearFunctional {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : BoundedCharge 𝒜) : SimpleSetFun 𝒜 →ₗ[ℝ] ℝ where
  toFun f := (SimpleSetFun.surjective_ofFinsupp 𝒜 f).choose.sum (fun S r ↦ r * μ S)
  map_add' f g := by
    let wf := (SimpleSetFun.surjective_ofFinsupp 𝒜 f).choose
    let wg := (SimpleSetFun.surjective_ofFinsupp 𝒜 g).choose
    have hwf := (SimpleSetFun.surjective_ofFinsupp 𝒜 f).choose_spec
    have hwg := (SimpleSetFun.surjective_ofFinsupp 𝒜 g).choose_spec
    have hwfg : SimpleSetFun.ofFinsupp 𝒜 (SimpleSetFun.surjective_ofFinsupp 𝒜 (f + g)).choose =
        SimpleSetFun.ofFinsupp 𝒜 (wf + wg) := by
      rw [(SimpleSetFun.surjective_ofFinsupp 𝒜 (f + g)).choose_spec, map_add, hwf, hwg]
    rw [finsupp_sum_eq_of_ofFinsupp_eq h𝒜 μ hwfg]
    exact map_add (Finsupp.linearCombination ℝ ⇑μ) wf wg
  map_smul' c f := by
    let wf := (SimpleSetFun.surjective_ofFinsupp 𝒜 f).choose
    have hwf := (SimpleSetFun.surjective_ofFinsupp 𝒜 f).choose_spec
    have hwcf : SimpleSetFun.ofFinsupp 𝒜 (SimpleSetFun.surjective_ofFinsupp 𝒜 (c • f)).choose =
        SimpleSetFun.ofFinsupp 𝒜 (c • wf) := by
      rw [(SimpleSetFun.surjective_ofFinsupp 𝒜 (c • f)).choose_spec, map_smul, hwf]
    rw [finsupp_sum_eq_of_ofFinsupp_eq h𝒜 μ hwcf]
    exact map_smul (Finsupp.linearCombination ℝ ⇑μ) c wf

/-- Evaluation of `BoundedCharge.toLinearFunctional` on `SimpleSetFun.ofFinsupp 𝒜 w`. -/
@[simp, grind =]
theorem toLinearFunctional_ofFinsupp {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : BoundedCharge 𝒜) (w : 𝒜 →₀ ℝ) :
    toLinearFunctional h𝒜 μ (SimpleSetFun.ofFinsupp 𝒜 w) = w.sum (fun S r ↦ r * μ S) :=
  finsupp_sum_eq_of_ofFinsupp_eq h𝒜 μ
    (SimpleSetFun.surjective_ofFinsupp 𝒜 (SimpleSetFun.ofFinsupp 𝒜 w)).choose_spec

/-- Continuous linear functional $\mu' \in (\Lambda(\mathcal{A}))^\star$ induced by a bounded
charge `μ ∈ ba(𝒜)`. -/
noncomputable def toStrongDualFun {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜) (μ : BoundedCharge 𝒜) :
    StrongDual ℝ (SimpleSetFun 𝒜) :=
  LinearMap.mkContinuous
    (toLinearFunctional h𝒜 μ)
    μ.variationNorm
    (fun f ↦ by
      obtain ⟨w, rfl⟩ := SimpleSetFun.surjective_ofFinsupp 𝒜 f
      rw [toLinearFunctional_ofFinsupp, Real.norm_eq_abs]
      exact abs_finsupp_sum_le_variationNorm_mul_norm h𝒜 μ w)

/-- Isometric linear isomorphism
$\mathrm{ba}(\mathcal{A}) \simeq_{\mathbb{R}} (\Lambda(\mathcal{A}))^\star$ between bounded additive
charges on an algebra of sets `𝒜` and the continuous dual of `SimpleSetFun 𝒜`
(Dunford–Schwartz, Theorem IV.5.1). -/
noncomputable def toStrongDual {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜) :
    BoundedCharge 𝒜 ≃ₗ[ℝ] StrongDual ℝ (SimpleSetFun 𝒜) where
  toFun := toStrongDualFun h𝒜
  map_add' μ ν := by
    ext f
    obtain ⟨w, rfl⟩ := SimpleSetFun.surjective_ofFinsupp 𝒜 f
    simp only [toStrongDualFun, LinearMap.mkContinuous_apply, _root_.add_apply,
      toLinearFunctional_ofFinsupp, add_apply]
    simp [Finsupp.sum, mul_add, Finset.sum_add_distrib]
  map_smul' c μ := by
    ext f
    obtain ⟨w, rfl⟩ := SimpleSetFun.surjective_ofFinsupp 𝒜 f
    simp only [toStrongDualFun, LinearMap.mkContinuous_apply, RingHom.id_apply,
      _root_.smul_apply, smul_eq_mul, toLinearFunctional_ofFinsupp, smul_apply]
    simp [Finsupp.sum, Finset.mul_sum, mul_left_comm]
  invFun φ :=
    { toFun := fun S ↦ φ (SimpleSetFun.indicator 𝒜 S)
      map_empty' := fun h0 ↦ by simp [SimpleSetFun.indicator_empty h0]
      map_union_disjoint' := fun S T hS hT hST hd ↦ by
        rw [SimpleSetFun.indicator_union_disjoint hS hT hST hd, map_add]
      bdd' := ⟨‖φ‖, fun S ↦ by
        have hnorm_le : ‖SimpleSetFun.indicator 𝒜 S‖ ≤ 1 := by
          change ‖(SimpleSetFun.indicator 𝒜 S : lp (fun _ : N ↦ ℝ) ∞)‖ ≤ 1
          rw [SimpleSetFun.coe_indicator]
          refine lp.norm_le_of_forall_le zero_le_one fun x ↦ ?_
          by_cases hx : x ∈ S.1 <;> simp [hx]
        calc |φ (SimpleSetFun.indicator 𝒜 S)|
          _ = ‖φ (SimpleSetFun.indicator 𝒜 S)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖φ‖ * ‖SimpleSetFun.indicator 𝒜 S‖ := φ.le_opNorm _
          _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg φ)
          _ = ‖φ‖ := mul_one _⟩ }
  left_inv μ := by ext S; simp [toStrongDualFun, SimpleSetFun.indicator_def]
  right_inv φ := by
    ext f
    obtain ⟨w, rfl⟩ := SimpleSetFun.surjective_ofFinsupp 𝒜 f
    change toLinearFunctional h𝒜 _ (SimpleSetFun.ofFinsupp 𝒜 w) = φ (SimpleSetFun.ofFinsupp 𝒜 w)
    rw [toLinearFunctional_ofFinsupp, SimpleSetFun.ofFinsupp_eq_sum_indicator,
      Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    rfl

/-- Evaluation of `BoundedCharge.toStrongDual h𝒜 μ` on `SimpleSetFun.ofFinsupp 𝒜 w` equals
$\sum_{S \in \mathcal{A}} w_S \mu(S)$. -/
@[simp, grind =]
theorem toStrongDual_ofFinsupp {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : BoundedCharge 𝒜) (w : 𝒜 →₀ ℝ) :
    toStrongDual h𝒜 μ (SimpleSetFun.ofFinsupp 𝒜 w) = w.sum (fun S r ↦ r * μ S) :=
  toLinearFunctional_ofFinsupp h𝒜 μ w

/-- Evaluation of `BoundedCharge.toStrongDual h𝒜 μ` on `SimpleSetFun.indicator 𝒜 S` recovers
`μ S`. -/
@[simp, grind =]
theorem toStrongDual_indicator {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : BoundedCharge 𝒜) (S : 𝒜) :
    toStrongDual h𝒜 μ (SimpleSetFun.indicator 𝒜 S) = μ S := by
  simp [SimpleSetFun.indicator_def]

/-- Evaluation of `(BoundedCharge.toStrongDual h𝒜).symm φ` at `S : 𝒜`. -/
@[simp, grind =]
theorem toStrongDual_symm_apply {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜)
    (φ : StrongDual ℝ (SimpleSetFun 𝒜)) (S : 𝒜) :
    (toStrongDual h𝒜).symm φ S = φ (SimpleSetFun.indicator 𝒜 S) :=
  rfl

/-- The continuous linear functional induced by `BoundedCharge.dirac 𝒜 x` evaluates every simple
function `f : SimpleSetFun 𝒜` at `x`. -/
@[simp, grind =]
theorem toStrongDual_dirac {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜) (x : N)
    (f : SimpleSetFun 𝒜) :
    toStrongDual h𝒜 (dirac 𝒜 x) f = f.1 x := by
  obtain ⟨w, rfl⟩ := SimpleSetFun.surjective_ofFinsupp 𝒜 f
  rw [toStrongDual_ofFinsupp, SimpleSetFun.coe_ofFinsupp, finsuppToLp_apply]
  refine Finsupp.sum_congr fun S _ ↦ ?_
  by_cases hx : x ∈ S.1 <;> simp [hx]

/-- Isometric property of `BoundedCharge.toStrongDual`: the operator norm on
`StrongDual ℝ (SimpleSetFun 𝒜)` coincides with `BoundedCharge.variationNorm`. -/
theorem norm_toStrongDual_eq_variationNorm {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : BoundedCharge 𝒜) :
    ‖toStrongDual h𝒜 μ‖ = μ.variationNorm := by
  apply le_antisymm
  · refine (toStrongDual h𝒜 μ).opNorm_le_bound (variationNorm_nonneg h𝒜 μ) fun f ↦ ?_
    obtain ⟨w, rfl⟩ := SimpleSetFun.surjective_ofFinsupp 𝒜 f
    rw [toStrongDual_ofFinsupp, Real.norm_eq_abs]
    exact abs_finsupp_sum_le_variationNorm_mul_norm h𝒜 μ w
  · rw [variationNorm_def]
    refine csSup_le (variationSet_nonempty μ) ?_
    rintro _ ⟨F, hdisj, rfl⟩
    classical
    let sgn : 𝒜 → ℝ := fun S ↦ if 0 ≤ μ S then 1 else -1
    let g : SimpleSetFun 𝒜 := ∑ S ∈ F, sgn S • SimpleSetFun.indicator 𝒜 S
    have hg_norm : ‖g‖ ≤ 1 := by
      change ‖(g : lp (fun _ : N ↦ ℝ) ∞)‖ ≤ 1
      refine lp.norm_le_of_forall_le zero_le_one fun x ↦ ?_
      have hcoe : (g : lp (fun _ : N ↦ ℝ) ∞) x =
          ∑ S ∈ F, sgn S * S.1.indicator (fun _ ↦ (1 : ℝ)) x := by
        have hm : (g : lp (fun _ : N ↦ ℝ) ∞) =
            ∑ S ∈ F, sgn S • (SimpleSetFun.indicator 𝒜 S : lp (fun _ : N ↦ ℝ) ∞) :=
          map_sum (SimpleSetFun 𝒜).subtype _ _
        rw [hm, lp.coeFn_sum]
        simp [Finset.sum_apply, SimpleSetFun.coe_indicator]
      rw [hcoe, Real.norm_eq_abs]
      by_cases hex : ∃ S ∈ F, x ∈ S.1
      · obtain ⟨S₀, hS₀F, hxS₀⟩ := hex
        have heq_single : ∑ S ∈ F, sgn S * S.1.indicator (fun _ ↦ (1 : ℝ)) x = sgn S₀ := by
          rw [Finset.sum_eq_single S₀]
          · simp [hxS₀]
          · intro S hSF hne
            have hxnot : x ∉ S.1 := fun hxS ↦
              Set.disjoint_left.mp (hdisj hS₀F hSF hne.symm) hxS₀ hxS
            simp [hxnot]
          · intro hnot; exact (hnot hS₀F).elim
        rw [heq_single]; dsimp [sgn]; split_ifs <;> norm_num
      · push Not at hex
        have hzero : ∑ S ∈ F, sgn S * S.1.indicator (fun _ ↦ (1 : ℝ)) x = 0 :=
          Finset.sum_eq_zero fun S hSF ↦ by simp [hex S hSF]
        simp [hzero]
    have heval : toStrongDual h𝒜 μ g = ∑ S ∈ F, |μ S| := by
      dsimp only [g]; rw [map_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [map_smul, toStrongDual_indicator, smul_eq_mul]; dsimp [sgn]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    calc ∑ S ∈ F, |μ S|
      _ ≤ |toStrongDual h𝒜 μ g| := by rw [heval]; exact le_abs_self _
      _ = ‖toStrongDual h𝒜 μ g‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖toStrongDual h𝒜 μ‖ * ‖g‖ := (toStrongDual h𝒜 μ).le_opNorm g
      _ ≤ ‖toStrongDual h𝒜 μ‖ * 1 :=
        mul_le_mul_of_nonneg_left hg_norm (norm_nonneg (toStrongDual h𝒜 μ))
      _ = ‖toStrongDual h𝒜 μ‖ := mul_one _

end BoundedCharge

/-! ### Separating dual pair $(\Lambda(\mathcal{A}), \mathrm{ba}^\kappa(\mathcal{A}))$ -/

/-- The algebraic-dual subspace $Y^* \subseteq (\Lambda(\mathcal{A}))'$ induced by
$\mathrm{ba}^\kappa(\mathcal{A})$ via `BoundedCharge.toStrongDual`. -/
noncomputable def kappaDualSubmodule (κ : Cardinal.{v}) {𝒜 : Set (Set N)}
    (h𝒜 : IsSetAlgebra 𝒜) : Submodule ℝ (Module.Dual ℝ (SimpleSetFun 𝒜)) :=
  (kappaAdditiveSubmodule κ h𝒜).map
    (ContinuousLinearMap.coeLM ℝ ∘ₗ (BoundedCharge.toStrongDual h𝒜).toLinearMap)

/-- Membership in `kappaDualSubmodule κ h𝒜`. -/
@[simp, grind =]
theorem mem_kappaDualSubmodule_iff (κ : Cardinal.{v}) {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜)
    (y : Module.Dual ℝ (SimpleSetFun 𝒜)) :
    y ∈ kappaDualSubmodule κ h𝒜 ↔
      ∃ μ ∈ kappaAdditiveSubmodule κ h𝒜, (BoundedCharge.toStrongDual h𝒜 μ :
        Module.Dual ℝ (SimpleSetFun 𝒜)) = y :=
  Submodule.mem_map

/-- For every nonzero simple function `f ∈ Λ(𝒜)` and every cardinal `κ`, there exists a bounded
`κ`-additive charge `μ ∈ ba^κ(𝒜)` (specifically a Dirac charge) separating `f` from `0`. -/
theorem exists_mem_kappaAdditiveSubmodule_toStrongDual_ne_zero (κ : Cardinal.{v})
    {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜) {f : SimpleSetFun 𝒜} (hf : f ≠ 0) :
    ∃ μ ∈ kappaAdditiveSubmodule κ h𝒜, BoundedCharge.toStrongDual h𝒜 μ f ≠ 0 := by
  have hfnz : f.1 ≠ 0 := Subtype.coe_ne_coe.mpr hf
  have hex : ∃ x : N, f.1 x ≠ 0 := by
    by_contra hall; push Not at hall; exact hfnz (lp.ext (funext hall))
  obtain ⟨x, hx⟩ := hex
  refine ⟨BoundedCharge.dirac 𝒜 x, BoundedCharge.dirac_mem_kappaAdditiveSubmodule κ h𝒜 x, ?_⟩
  rwa [BoundedCharge.toStrongDual_dirac]

/-- $(\Lambda(\mathcal{A}), \mathrm{ba}^\kappa(\mathcal{A}))$ is a separating dual pair of real
vector spaces: the evaluation pairing `(kappaDualSubmodule κ h𝒜).subtype.flip` is left-separating
on `SimpleSetFun 𝒜`. -/
theorem separatingLeft_kappaDualSubmodule (κ : Cardinal.{v}) {𝒜 : Set (Set N)}
    (h𝒜 : IsSetAlgebra 𝒜) :
    (kappaDualSubmodule κ h𝒜).subtype.flip.SeparatingLeft := by
  intro f hf
  by_contra hne
  obtain ⟨μ, hμ, hμf⟩ := exists_mem_kappaAdditiveSubmodule_toStrongDual_ne_zero κ h𝒜 hne
  let y : kappaDualSubmodule κ h𝒜 :=
    ⟨(BoundedCharge.toStrongDual h𝒜 μ : Module.Dual ℝ (SimpleSetFun 𝒜)),
      (mem_kappaDualSubmodule_iff κ h𝒜 _).mpr ⟨μ, hμ, rfl⟩⟩
  exact hμf (hf y)

end Papers.arxiv_2211_05843
