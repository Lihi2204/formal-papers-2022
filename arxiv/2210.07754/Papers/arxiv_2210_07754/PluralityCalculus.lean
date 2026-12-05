module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Zero-Rate Thresholds and New Capacity Bounds for List-Decoding and List-Recovery",
   arXiv:2210.07754, https://arxiv.org/abs/2210.07754, DOI:
   https://doi.org/10.1109/tit.2024.3430842. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2210_07754.TypesAndEntropy

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Plurality, Average Radii, and Profiles $f_{q,L,\ell}$ and $g_{q,L,\ell}$

Formalizes plurality, $\ell$-plurality, average radii, centroid relaxations, the multinomial
expectations $f_{q,L,\ell}$, two-block distributions $P_{q,\ell,w}$, univariate profiles
$g_{q,L,\ell}$, threshold functions $p_*(q,\ell,L,w)$, and Lipschitz constants
$\mathrm{lip}(g_{q,L,\ell})$ (under standard Lean axioms) for `arXiv:2210.07754`.

## Main declarations

* **Plurality and $\ell$-plurality**: `symbolCount`, `plur`, `argPlur`, `topSum`, `ellPlur`,
  `argEllPlur`, `ellPlur_one_eq_plur`, `ellPlur_eq_L_of_le`.
* **Average radii and centroid relaxations**: `avgListDecRad`, `avgListRecRad`,
  `avgListDecRad_eq_avg_hammingDist_argPlur`, `avgListDecRad_le_avg_hammingDist`,
  `avgListDecRad_le_subsetListDecRadius`, `avgListRecRad_eq_avg_listRecDist_argEllPlur`,
  `avgListRecRad_le_avg_listRecDist`, `avgListRecRad_le_subsetListRecRadius`.
* **Multinomial polynomials and thresholds**: `countTupleSet`, `multinomCoeff`,
  `card_fiber_eq_multinomCoeff`, `fPoly`, `fQL`, `fPoly_eq_multinomial`, `twoBlockDist`,
  `listDecDist`, `gPoly`, `gQL`, `thresholdFun`, `thresholdVal`, `thresholdVal_eq_multinomial`.
* **Lipschitz constant and un-absoluted counterexamples**: `lipConstG`, `lipConstG_nonneg`,
  `abs_deriv_gPoly_le_lipConstG`, `abs_gPoly_sub_le_lipConstG`, `lipConstG_pos`,
  `gPoly_3_3_2_eq`, `lipConstG_bin2_counterexample`, `lipConstG_ternary_counterexample`.

## Source correspondence

* `list-dec-qary-and-list-rec.tex`:
  * `\label{def:plur}`, `\label{eqn:relax-ld}`:
    `symbolCount`, `plur`, `argPlur`, `avgListDecRad`,
    `avgListDecRad_eq_avg_hammingDist_argPlur`, `avgListDecRad_le_avg_hammingDist`.
  * `\label{def:l-plur}`, `\label{eqn:def-avg-rad-lr}`:
    `topSum`, `ellPlur`, `argEllPlur`, `avgListRecRad`,
    `avgListRecRad_eq_avg_listRecDist_argEllPlur`, `avgListRecRad_le_avg_listRecDist`.
  * `\label{eqn:def-fql}`, `\label{eqn:def-p-star-q-ell-l-w}`:
    `fPoly`, `fQL`, `twoBlockDist`, `listDecDist`, `gPoly`, `gQL`, `thresholdFun`,
    `thresholdVal`.
  * `\label{eq:fqL-exp}`, `\label{cor:plotkin-pt-listrec}`:
    `countTupleSet`, `multinomCoeff`, `card_fiber_eq_multinomCoeff`, `fPoly_eq_multinomial`,
    `thresholdVal_eq_multinomial`.
* `sec-list-dec-qary-ub.tex` and
  `sec-list-rec-ub.tex`:
  `lipConstG`, `lipConstG_pos`, `lipConstG_bin2_counterexample`,
  `lipConstG_ternary_counterexample`.

## Formalization Notes

* In `\label{eqn:def-lip-gql}` (`sec-list-dec-qary-ub.tex:262`) and `\label{eqn:lip-gqll}`
  (`sec-list-rec-ub.tex:12`), $\mathrm{lip}(g)$ is written without absolute values around
  $g'(w)$; `lipConstG` uses $|g'(w)|$ and `lipConstG_bin2_counterexample` /
  `lipConstG_ternary_counterexample` witness that the un-absoluted suprema fail the Lipschitz
  inequality.
-/

public section

namespace Papers.arxiv_2210_07754

open Finset Function Real Set
open scoped ContDiff

/-! ### 1. Plurality and $\ell$-Plurality -/

section Plurality

/-- Symbol multiplicity $\sum_{i=1}^L \mathbf{1}[x_i = a]$ for `x : Fin L → Fin q`. -/
def symbolCount {L q : ℕ} (x : Fin L → Fin q) (a : Fin q) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = a).card

/-- Definitional expansion of `symbolCount`. -/
theorem symbolCount_def {L q : ℕ} (x : Fin L → Fin q) :
    symbolCount x = fun a ↦ (Finset.univ.filter fun i ↦ x i = a).card := by rfl

@[simp, grind =]
theorem symbolCount_apply {L q : ℕ} (x : Fin L → Fin q) (a : Fin q) :
    symbolCount x a = (Finset.univ.filter fun i ↦ x i = a).card := by rfl

/-- Total sum of symbol multiplicities equals `L`. -/
theorem sum_symbolCount {L q : ℕ} (x : Fin L → Fin q) : ∑ a : Fin q, symbolCount x a = L := by
  simp_rw [symbolCount_apply]
  have hf := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin L))) (t := (Finset.univ : Finset (Fin q)))
    (f := x) (fun _ _ ↦ Finset.mem_univ _)
  simpa [Fintype.card_fin] using hf.symm

/-- Every symbol multiplicity is at most `L`. -/
theorem symbolCount_le {L q : ℕ} (x : Fin L → Fin q) (a : Fin q) : symbolCount x a ≤ L := by
  simpa [symbolCount_apply] using
    Finset.card_filter_le (Finset.univ : Finset (Fin L)) (fun i ↦ x i = a)

/-- Reindexing coordinates by `σ : Equiv.Perm (Fin L)` preserves `symbolCount`. -/
theorem symbolCount_comp_perm_left {L q : ℕ} (x : Fin L → Fin q) (σ : Equiv.Perm (Fin L))
    (a : Fin q) : symbolCount (x ∘ σ) a = symbolCount x a := by
  simp only [symbolCount_apply, comp_apply]
  refine Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    (fun j hj ↦ ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩)
  · simpa using hi
  · simpa using hj

/-- Applying an alphabet permutation `τ : Equiv.Perm (Fin q)` permutes `symbolCount`. -/
theorem symbolCount_comp_perm_right {L q : ℕ} (x : Fin L → Fin q) (τ : Equiv.Perm (Fin q))
    (a : Fin q) : symbolCount (τ ∘ x) a = symbolCount x (τ.symm a) := by
  simp only [symbolCount_apply, comp_apply]
  congr 1; ext i; simp [τ.eq_symm_apply]

/-- Plurality $\mathrm{plur}(x_1, \dots, x_L) = \max_{a \in [q]} \sum_{i=1}^L \mathbf{1}[x_i = a]$
(`0` when `q = 0`). -/
def plur {L q : ℕ} (x : Fin L → Fin q) : ℕ :=
  Finset.univ.sup (symbolCount x)

/-- Definitional expansion of `plur`. -/
theorem plur_def {L q : ℕ} (x : Fin L → Fin q) :
    plur x = Finset.univ.sup (symbolCount x) := by rfl

/-- Plurality never exceeds `L`. -/
theorem plur_le {L q : ℕ} (x : Fin L → Fin q) : plur x ≤ L :=
  Finset.sup_le fun a _ ↦ symbolCount_le x a

/-- Every symbol multiplicity is at most `plur x`. -/
theorem symbolCount_le_plur {L q : ℕ} (x : Fin L → Fin q) (a : Fin q) :
    symbolCount x a ≤ plur x :=
  Finset.le_sup (f := symbolCount x) (Finset.mem_univ a)

/-- Characterization of `plur x` as `Finset.univ.sup (symbolCount x)` (`0` if `q = 0`). -/
theorem plur_eq_max_symbolCount {L q : ℕ} (x : Fin L → Fin q) :
    plur x = if hq : 0 < q then Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hq⟩⟩) (symbolCount x) else 0 := by
  split_ifs with hq
  · rw [plur_def, Finset.sup'_eq_sup]
  · have hq0 : q = 0 := by omega
    subst hq0; simp [plur_def]

/-- Invariance of `plur` under tuple index permutations `σ : Equiv.Perm (Fin L)`. -/
@[simp]
theorem plur_comp_perm_left {L q : ℕ} (x : Fin L → Fin q) (σ : Equiv.Perm (Fin L)) :
    plur (x ∘ σ) = plur x := by
  rw [plur_def, plur_def]
  exact Finset.sup_congr rfl fun a _ ↦ symbolCount_comp_perm_left x σ a

/-- Invariance of `plur` under alphabet permutations `τ : Equiv.Perm (Fin q)`. -/
@[simp]
theorem plur_comp_perm_right {L q : ℕ} (x : Fin L → Fin q) (τ : Equiv.Perm (Fin q)) :
    plur (τ ∘ x) = plur x := by
  rw [plur_def, plur_def]
  apply le_antisymm
  · exact Finset.sup_le fun a _ ↦ (symbolCount_comp_perm_right x τ a).le.trans
      (Finset.le_sup (f := symbolCount x) (Finset.mem_univ (τ.symm a)))
  · exact Finset.sup_le fun a _ ↦ by
      simpa using (Finset.le_sup (f := symbolCount (τ ∘ x)) (Finset.mem_univ (τ a)))

/-- A maximizing symbol $\arg\mathrm{plur}(x_1, \dots, x_L) \in [q]$ (`0 < q`). -/
noncomputable def argPlur {L q : ℕ} (hq : 0 < q) (x : Fin L → Fin q) : Fin q :=
  (Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hq⟩⟩) (symbolCount x)).choose

/-- `argPlur hq x` attains `plur x`. -/
theorem symbolCount_argPlur {L q : ℕ} (hq : 0 < q) (x : Fin L → Fin q) :
    symbolCount x (argPlur hq x) = plur x := by
  have hspec := (Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hq⟩⟩)
    (symbolCount x)).choose_spec.2
  rw [plur_eq_max_symbolCount]; simp only [hq, ↓reduceDIte]; exact hspec.symm

/-- Largest partial sum $\max_\ell\{v\} = \max_{S \in \binom{[q]}{\ell}} \sum_{a \in S} v_a$ of
`ℓ` coordinates of `v : Fin q → ℕ`. -/
def topSum {q : ℕ} (ℓ : ℕ) (v : Fin q → ℕ) : ℕ :=
  (Finset.univ.powersetCard ℓ).sup fun S ↦ ∑ a ∈ S, v a

/-- Definitional expansion of `topSum`. -/
theorem topSum_def {q : ℕ} (ℓ : ℕ) (v : Fin q → ℕ) :
    topSum ℓ v = (Finset.univ.powersetCard ℓ).sup fun S ↦ ∑ a ∈ S, v a := by rfl

@[simp]
theorem topSum_zero {q : ℕ} (v : Fin q → ℕ) : topSum 0 v = 0 := by
  simp [topSum_def, Finset.powersetCard_zero]

@[simp]
theorem topSum_one_eq_sup {q : ℕ} (v : Fin q → ℕ) : topSum 1 v = Finset.univ.sup v := by
  rw [topSum_def, Finset.powersetCard_one, Finset.sup_map]
  simp [Function.comp_def]

/-- Every `ℓ`-subset sum is bounded above by `topSum ℓ v`. -/
theorem sum_le_topSum {q ℓ : ℕ} {S : Finset (Fin q)} (hS : S.card = ℓ) (v : Fin q → ℕ) :
    ∑ a ∈ S, v a ≤ topSum ℓ v :=
  Finset.le_sup (f := fun T ↦ ∑ a ∈ T, v a)
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩)

/-- `topSum ℓ v` never exceeds the total sum `∑ a, v a`. -/
theorem topSum_le_sum {q : ℕ} (ℓ : ℕ) (v : Fin q → ℕ) : topSum ℓ v ≤ ∑ a : Fin q, v a :=
  Finset.sup_le fun _S _ ↦ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- Permutation invariance of `topSum`. -/
@[simp]
theorem topSum_comp_perm {q : ℕ} (ℓ : ℕ) (v : Fin q → ℕ) (τ : Equiv.Perm (Fin q)) :
    topSum ℓ (v ∘ τ) = topSum ℓ v := by
  rw [topSum_def, topSum_def]
  apply le_antisymm
  · refine Finset.sup_le fun S hS ↦ ?_
    rw [Finset.mem_powersetCard] at hS
    have hcard : (S.image τ).card = ℓ :=
      (Finset.card_image_of_injective S τ.injective).trans hS.2
    refine (Finset.le_sup (f := fun T ↦ ∑ a ∈ T, v a)
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩)).trans_eq' ?_
    rw [Finset.sum_image (fun x _ y _ h ↦ τ.injective h)]
    simp [comp_apply]
  · refine Finset.sup_le fun S hS ↦ ?_
    rw [Finset.mem_powersetCard] at hS
    have hcard : (S.image τ.symm).card = ℓ :=
      (Finset.card_image_of_injective S τ.symm.injective).trans hS.2
    refine (Finset.le_sup (f := fun T ↦ ∑ a ∈ T, (v ∘ τ) a)
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩)).trans_eq' ?_
    rw [Finset.sum_image (fun x _ y _ h ↦ τ.symm.injective h)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [comp_apply]

/-- When `ℓ ≤ q` and the nonzero support of `v` has cardinality at most `ℓ`, `topSum ℓ v` equals
the full sum `∑ a, v a`. -/
theorem topSum_eq_sum_of_card_le {q ℓ : ℕ} (hℓ : ℓ ≤ q) (v : Fin q → ℕ)
    (hsupp : (Finset.univ.filter fun a : Fin q ↦ v a ≠ 0).card ≤ ℓ) :
    topSum ℓ v = ∑ a : Fin q, v a := by
  apply le_antisymm (topSum_le_sum ℓ v)
  obtain ⟨S, hsub, hScard⟩ := Finset.exists_superset_card_eq hsupp (by simpa using hℓ)
  calc ∑ a : Fin q, v a = ∑ a ∈ S, v a := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        intro a _ haS
        by_contra hne
        exact haS (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩))
    _ ≤ topSum ℓ v := sum_le_topSum hScard v

/-- For `ℓ ≤ q`, there exists an `ℓ`-subset `S` attaining `topSum ℓ v`. -/
theorem exists_card_eq_sum_eq_topSum {q ℓ : ℕ} (hℓ : ℓ ≤ q) (v : Fin q → ℕ) :
    ∃ S : Finset (Fin q), S.card = ℓ ∧ ∑ a ∈ S, v a = topSum ℓ v := by
  have hne : (Finset.univ.powersetCard ℓ : Finset (Finset (Fin q))).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hℓ)
  obtain ⟨S, hSmem, hSeq⟩ := Finset.exists_mem_eq_sup' hne (fun T ↦ ∑ a ∈ T, v a)
  rw [Finset.mem_powersetCard] at hSmem
  refine ⟨S, hSmem.2, ?_⟩
  rw [topSum_def, ← Finset.sup'_eq_sup hne]
  exact hSeq.symm

/-- Real cast of `topSum ℓ v`. -/
theorem topSum_cast_real {q : ℕ} (ℓ : ℕ) (v : Fin q → ℕ) :
    ((topSum ℓ v : ℕ) : ℝ) =
      if hℓ : ℓ ≤ q then
        ((Finset.univ.powersetCard ℓ).sup'
          (Finset.powersetCard_nonempty.mpr (by simpa using hℓ))
          fun S ↦ ∑ a ∈ S, v a : ℕ)
      else 0 := by
  split_ifs with hℓ
  · rw [topSum_def, Finset.sup'_eq_sup]
  · have hqℓ : q < ℓ := by omega
    have hemp : (Finset.univ : Finset (Fin q)).powersetCard ℓ = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa using hqℓ)
    simp [topSum_def, hemp]

/-- $\ell$-plurality $\mathrm{plur}_\ell(x_1, \dots, x_L) = \max_{\Sigma \in \binom{[q]}{\ell}}
\sum_{i=1}^L \mathbf{1}[x_i \in \Sigma]$ for `x : Fin L → Fin q`. -/
def ellPlur {L q : ℕ} (ℓ : ℕ) (x : Fin L → Fin q) : ℕ :=
  topSum ℓ (symbolCount x)

/-- Definitional expansion of `ellPlur`. -/
theorem ellPlur_def {L q : ℕ} (ℓ : ℕ) (x : Fin L → Fin q) :
    ellPlur ℓ x = topSum ℓ (symbolCount x) := by rfl

/-- Fiber sum identity: `∑ a ∈ S, symbolCount x a = #{i | x i ∈ S}`. -/
private lemma sum_symbolCount_eq_card_filter {L q : ℕ} (x : Fin L → Fin q) (S : Finset (Fin q)) :
    ∑ a ∈ S, symbolCount x a = (Finset.univ.filter fun i : Fin L ↦ x i ∈ S).card := by
  symm
  simp_rw [symbolCount_apply]
  rw [Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun i : Fin L ↦ x i ∈ S) (t := S) (f := x)
    (fun i hi ↦ (Finset.mem_filter.mp hi).2)]
  refine Finset.sum_congr rfl fun a ha ↦ congrArg Finset.card ?_
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ ha, h⟩⟩

/-- Equivalent indicator formulation of `ellPlur`. -/
theorem ellPlur_eq_max {L q : ℕ} (ℓ : ℕ) (x : Fin L → Fin q) :
    ellPlur ℓ x =
      (Finset.univ.powersetCard ℓ).sup fun S ↦
        (Finset.univ.filter fun i : Fin L ↦ x i ∈ S).card := by
  rw [ellPlur_def, topSum_def]
  exact Finset.sup_congr rfl fun S _ ↦ sum_symbolCount_eq_card_filter x S

@[simp]
theorem ellPlur_one_eq_plur {L q : ℕ} (x : Fin L → Fin q) : ellPlur 1 x = plur x := by
  rw [ellPlur_def, topSum_one_eq_sup, plur_def]

/-- `ellPlur ℓ x` is at most `L`. -/
theorem ellPlur_le {L q : ℕ} (ℓ : ℕ) (x : Fin L → Fin q) : ellPlur ℓ x ≤ L := by
  rw [ellPlur_def]
  exact (topSum_le_sum ℓ (symbolCount x)).trans_eq (sum_symbolCount x)

/-- Tuple-index permutation invariance of `ellPlur`. -/
@[simp]
theorem ellPlur_comp_perm_left {L q : ℕ} (ℓ : ℕ) (x : Fin L → Fin q) (σ : Equiv.Perm (Fin L)) :
    ellPlur ℓ (x ∘ σ) = ellPlur ℓ x := by
  rw [ellPlur_def, ellPlur_def, topSum_def, topSum_def]
  exact Finset.sup_congr rfl fun S _ ↦
    Finset.sum_congr rfl fun a _ ↦ symbolCount_comp_perm_left x σ a

/-- Alphabet permutation invariance of `ellPlur`. -/
@[simp]
theorem ellPlur_comp_perm_right {L q : ℕ} (ℓ : ℕ) (x : Fin L → Fin q) (τ : Equiv.Perm (Fin q)) :
    ellPlur ℓ (τ ∘ x) = ellPlur ℓ x := by
  rw [ellPlur_def, ellPlur_def]
  have hfn : symbolCount (τ ∘ x) = symbolCount x ∘ τ.symm :=
    funext (symbolCount_comp_perm_right x τ)
  rw [hfn, topSum_comp_perm]

/-- A maximizing $\ell$-subset $\arg\mathrm{plur}_\ell(x_1, \dots, x_L) \in \binom{[q]}{\ell}$
for `ℓ ≤ q`. -/
noncomputable def argEllPlur {L q : ℕ} {ℓ : ℕ} (hℓ : ℓ ≤ q) (x : Fin L → Fin q) :
    {S : Finset (Fin q) // S.card = ℓ} :=
  ⟨(exists_card_eq_sum_eq_topSum hℓ (symbolCount x)).choose,
    (exists_card_eq_sum_eq_topSum hℓ (symbolCount x)).choose_spec.1⟩

/-- `argEllPlur hℓ x` attains `ellPlur ℓ x`. -/
theorem card_filter_argEllPlur {L q ℓ : ℕ} (hℓ : ℓ ≤ q) (x : Fin L → Fin q) :
    (Finset.univ.filter fun i : Fin L ↦ x i ∈ (argEllPlur hℓ x).1).card = ellPlur ℓ x := by
  rw [← sum_symbolCount_eq_card_filter, ellPlur_def]
  exact (exists_card_eq_sum_eq_topSum hℓ (symbolCount x)).choose_spec.2

/-- Definitional expansion of `argEllPlur`. -/
theorem argEllPlur_def {L q ℓ : ℕ} (hℓ : ℓ ≤ q) (x : Fin L → Fin q) :
    argEllPlur hℓ x =
      ⟨(exists_card_eq_sum_eq_topSum hℓ (symbolCount x)).choose,
        (exists_card_eq_sum_eq_topSum hℓ (symbolCount x)).choose_spec.1⟩ := by rfl

/-- `argEllPlur` is invariant under coordinate permutations of the tuple `x`. -/
@[simp]
theorem argEllPlur_comp_perm {L q ℓ : ℕ} (hℓ : ℓ ≤ q) (x : Fin L → Fin q)
    (σ : Equiv.Perm (Fin L)) : argEllPlur hℓ (x ∘ σ) = argEllPlur hℓ x := by
  have hsc : symbolCount (x ∘ σ) = symbolCount x := funext (symbolCount_comp_perm_left x σ)
  rw [argEllPlur_def, argEllPlur_def, hsc]

/-- When `L ≤ ℓ ≤ q`, all `L` symbols fit inside an `ℓ`-subset, so `ellPlur ℓ x = L`. -/
theorem ellPlur_eq_L_of_le {L q ℓ : ℕ} (hL : L ≤ ℓ) (hℓ : ℓ ≤ q) (x : Fin L → Fin q) :
    ellPlur ℓ x = L := by
  have hsub : (Finset.univ.filter fun a : Fin q ↦ symbolCount x a ≠ 0) ⊆ Finset.univ.image x := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, symbolCount_apply,
      Finset.card_ne_zero] at ha
    obtain ⟨i, hi⟩ := ha
    rw [Finset.mem_filter] at hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.2⟩
  have hcard : (Finset.univ.filter fun a : Fin q ↦ symbolCount x a ≠ 0).card ≤ ℓ :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simpa using hL))
  rw [ellPlur_def, topSum_eq_sum_of_card_le hℓ (symbolCount x) hcard, sum_symbolCount]

end Plurality

/-! ### 2. Average Radius, $\ell$-Average Radius, and Centroid Relaxations -/

section AverageRadius

/-- Average radius $\overline{\mathrm{rad}}(\mathbf{x}_1, \dots, \mathbf{x}_L) =
\sum_{j=1}^n (1 - \frac{1}{L}\mathrm{plur}(x_{1,j}, \dots, x_{L,j}))$. -/
noncomputable def avgListDecRad {L n q : ℕ} (xs : Fin L → Fin n → Fin q) : ℝ :=
  ∑ j : Fin n, (1 - (plur (fun i ↦ xs i j) : ℝ) / L)

/-- Definitional expansion of `avgListDecRad`. -/
theorem avgListDecRad_def {L n q : ℕ} (xs : Fin L → Fin n → Fin q) :
    avgListDecRad xs = ∑ j : Fin n, (1 - (plur (fun i ↦ xs i j) : ℝ) / L) := by rfl

/-- $\ell$-average radius $\overline{\mathrm{rad}}_\ell(\mathbf{x}_1, \dots, \mathbf{x}_L) =
\sum_{j=1}^n (1 - \frac{1}{L}\mathrm{plur}_\ell(x_{1,j}, \dots, x_{L,j}))$. -/
noncomputable def avgListRecRad {L n q : ℕ} (ℓ : ℕ) (xs : Fin L → Fin n → Fin q) : ℝ :=
  ∑ j : Fin n, (1 - (ellPlur ℓ (fun i ↦ xs i j) : ℝ) / L)

/-- Definitional expansion of `avgListRecRad`. -/
theorem avgListRecRad_def {L n q : ℕ} (ℓ : ℕ) (xs : Fin L → Fin n → Fin q) :
    avgListRecRad ℓ xs = ∑ j : Fin n, (1 - (ellPlur ℓ (fun i ↦ xs i j) : ℝ) / L) := by rfl

@[simp]
theorem avgListRecRad_one_eq_avgListDecRad {L n q : ℕ} (xs : Fin L → Fin n → Fin q) :
    avgListRecRad 1 xs = avgListDecRad xs := by
  simp [avgListRecRad_def, avgListDecRad_def]

/-- Nonnegativity of `avgListDecRad`. -/
theorem avgListDecRad_nonneg {L n q : ℕ} (xs : Fin L → Fin n → Fin q) :
    0 ≤ avgListDecRad xs := by
  rw [avgListDecRad_def]
  refine Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr ?_
  rcases eq_zero_or_pos L with rfl | hL
  · simp
  · exact (div_le_one (by exact_mod_cast hL)).mpr (by exact_mod_cast plur_le (fun i ↦ xs i j))

/-- Nonnegativity of `avgListRecRad`. -/
theorem avgListRecRad_nonneg {L n q : ℕ} (ℓ : ℕ) (xs : Fin L → Fin n → Fin q) :
    0 ≤ avgListRecRad ℓ xs := by
  rw [avgListRecRad_def]
  refine Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr ?_
  rcases eq_zero_or_pos L with rfl | hL
  · simp
  · exact (div_le_one (by exact_mod_cast hL)).mpr
      (by exact_mod_cast ellPlur_le ℓ (fun i ↦ xs i j))

/-- Permutation invariance of `avgListDecRad` under tuple and coordinatewise alphabet
permutations. -/
@[simp]
theorem avgListDecRad_comp_perm {L n q : ℕ} (xs : Fin L → Fin n → Fin q)
    (σ : Equiv.Perm (Fin L)) (ρ : Fin n → Equiv.Perm (Fin q)) :
    avgListDecRad (fun i j ↦ ρ j (xs (σ i) j)) = avgListDecRad xs := by
  rw [avgListDecRad_def, avgListDecRad_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (fun i ↦ ρ j (xs (σ i) j)) = ρ j ∘ ((fun i ↦ xs i j) ∘ σ) := rfl
  rw [h1, plur_comp_perm_right, plur_comp_perm_left]

/-- Permutation invariance of `avgListRecRad` under tuple and coordinatewise alphabet
permutations. -/
@[simp]
theorem avgListRecRad_comp_perm {L n q : ℕ} (ℓ : ℕ) (xs : Fin L → Fin n → Fin q)
    (σ : Equiv.Perm (Fin L)) (ρ : Fin n → Equiv.Perm (Fin q)) :
    avgListRecRad ℓ (fun i j ↦ ρ j (xs (σ i) j)) = avgListRecRad ℓ xs := by
  rw [avgListRecRad_def, avgListRecRad_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (fun i ↦ ρ j (xs (σ i) j)) = ρ j ∘ ((fun i ↦ xs i j) ∘ σ) := rfl
  rw [h1, ellPlur_comp_perm_right, ellPlur_comp_perm_left]

/-- Double-counting identity for average Hamming distance to an arbitrary center `y`. -/
private lemma sum_hammingDist_eq_sum_sub_symbolCount {L n q : ℕ} (xs : Fin L → Fin n → Fin q)
    (y : Fin n → Fin q) :
    ∑ i : Fin L, hammingDist (xs i) y =
      ∑ j : Fin n, (L - symbolCount (fun r ↦ xs r j) (y j)) := by
  simp_rw [hammingDist, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L)))
    (p := fun i ↦ xs i j = y j)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have hsum : (∑ i : Fin L, if xs i j ≠ y j then 1 else 0) =
      (Finset.univ.filter fun i : Fin L ↦ ¬ xs i j = y j).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum, symbolCount_apply]
  omega

/-- **Centroid equality for average radius**: the average Hamming
distance to the columnwise plurality vector equals `avgListDecRad xs` (`0 < q`, `0 < L`). -/
theorem avgListDecRad_eq_avg_hammingDist_argPlur {L n q : ℕ} (hq : 0 < q) (hL : 0 < L)
    (xs : Fin L → Fin n → Fin q) :
    (∑ i : Fin L, (hammingDist (xs i) (fun j ↦ argPlur hq (fun r ↦ xs r j)) : ℝ)) / L =
      avgListDecRad xs := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [← Nat.cast_sum, sum_hammingDist_eq_sum_sub_symbolCount, Nat.cast_sum, Finset.sum_div,
    avgListDecRad_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [symbolCount_argPlur hq (fun r ↦ xs r j),
    Nat.cast_sub (plur_le (fun r ↦ xs r j)), sub_div, div_self hL0]

/-- **Centroid relaxation for average radius**: for any center
`y : Fin n → Fin q` (`0 < L`), `avgListDecRad xs` is at most the average Hamming distance to `y`.
-/
theorem avgListDecRad_le_avg_hammingDist {L n q : ℕ} (hL : 0 < L) (xs : Fin L → Fin n → Fin q)
    (y : Fin n → Fin q) :
    avgListDecRad xs ≤ (∑ i : Fin L, (hammingDist (xs i) y : ℝ)) / L := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [← Nat.cast_sum, sum_hammingDist_eq_sum_sub_symbolCount, Nat.cast_sum, Finset.sum_div,
    avgListDecRad_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Nat.cast_sub (symbolCount_le _ _), sub_div, div_self hL_pos.ne']
  gcongr
  exact_mod_cast symbolCount_le_plur (fun r ↦ xs r j) (y j)

/-- Average radius lower-bounds the Chebyshev radius (`subsetListDecRadius`) of the image set
(`0 < q`, `0 < L`). -/
theorem avgListDecRad_le_subsetListDecRadius {L n q : ℕ} (hq : 0 < q) (hL : 0 < L)
    (xs : Fin L → Fin n → Fin q) :
    avgListDecRad xs ≤ (subsetListDecRadius (Finset.univ.image xs) : ℝ) := by
  have hne : (Finset.univ : Finset (Fin n → Fin q)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hq⟩, Finset.mem_univ _⟩
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_inf' hne
    (fun y ↦ (Finset.univ.image xs).sup fun x ↦ hammingDist x y)
  have hrad : subsetListDecRadius (Finset.univ.image xs) =
      (Finset.univ.image xs).sup fun x ↦ hammingDist x y := by
    rw [subsetListDecRadius_def]; simp only [hq, ↓reduceDIte]; rw [← hy]
  rw [hrad]
  refine (avgListDecRad_le_avg_hammingDist hL xs y).trans ?_
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [div_le_iff₀ hL_pos]
  have hsum : ∑ i : Fin L, (hammingDist (xs i) y : ℝ) ≤
      ∑ _i : Fin L, (((Finset.univ.image xs).sup fun x ↦ hammingDist x y : ℕ) : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ Nat.cast_le.mpr
      (Finset.le_sup (f := fun x ↦ hammingDist x y)
        (Finset.mem_image_of_mem xs (Finset.mem_univ i)))
  simpa [mul_comm] using hsum

/-- Double-counting identity for average list-recovery distance to an arbitrary center `Y`. -/
private lemma sum_listRecDist_eq_sum_sub_card {L n q ℓ : ℕ} (xs : Fin L → Fin n → Fin q)
    (Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}) :
    ∑ i : Fin L, listRecDist (xs i) Y =
      ∑ j : Fin n, (L - (Finset.univ.filter fun r : Fin L ↦ xs r j ∈ (Y j).1).card) := by
  have h1 : ∀ i : Fin L, listRecDist (xs i) Y = ∑ j : Fin n, if xs i j ∉ (Y j).1 then 1 else 0 :=
    fun i ↦ by rw [listRecDist_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L)))
    (p := fun r ↦ xs r j ∈ (Y j).1)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have hsum : (∑ i : Fin L, if xs i j ∉ (Y j).1 then 1 else 0) =
      (Finset.univ.filter fun r : Fin L ↦ xs r j ∉ (Y j).1).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum]
  omega

/-- **Centroid equality for $\ell$-average radius**: the average
list-recovery distance to the columnwise `argEllPlur` equals `avgListRecRad ℓ xs`
(`ℓ ≤ q`, `0 < L`). -/
theorem avgListRecRad_eq_avg_listRecDist_argEllPlur {L n q ℓ : ℕ} (hℓ : ℓ ≤ q) (hL : 0 < L)
    (xs : Fin L → Fin n → Fin q) :
    (∑ i : Fin L, (listRecDist (xs i) (fun j ↦ argEllPlur hℓ (fun r ↦ xs r j)) : ℝ)) / L =
      avgListRecRad ℓ xs := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [← Nat.cast_sum, sum_listRecDist_eq_sum_sub_card, Nat.cast_sum, Finset.sum_div,
    avgListRecRad_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [card_filter_argEllPlur hℓ (fun r ↦ xs r j),
    Nat.cast_sub (ellPlur_le ℓ (fun r ↦ xs r j)), sub_div, div_self hL0]

/-- **Centroid relaxation for $\ell$-average radius**: for any
`Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}` (`0 < L`), `avgListRecRad ℓ xs` is at most the
average list-recovery distance to `Y`. -/
theorem avgListRecRad_le_avg_listRecDist {L n q ℓ : ℕ} (hL : 0 < L) (xs : Fin L → Fin n → Fin q)
    (Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}) :
    avgListRecRad ℓ xs ≤ (∑ i : Fin L, (listRecDist (xs i) Y : ℝ)) / L := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [← Nat.cast_sum, sum_listRecDist_eq_sum_sub_card, Nat.cast_sum, Finset.sum_div,
    avgListRecRad_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcard_le : (Finset.univ.filter fun r : Fin L ↦ xs r j ∈ (Y j).1).card ≤ L := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin L)) (fun r ↦ xs r j ∈ (Y j).1)
  rw [Nat.cast_sub hcard_le, sub_div, div_self hL_pos.ne']
  gcongr
  have hle : (Finset.univ.filter fun r : Fin L ↦ xs r j ∈ (Y j).1).card ≤
      ellPlur ℓ (fun r ↦ xs r j) := by
    rw [ellPlur_eq_max]
    exact Finset.le_sup (f := fun S ↦ (Finset.univ.filter fun r : Fin L ↦ xs r j ∈ S).card)
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Y j).2⟩)
  exact_mod_cast hle

/-- $\ell$-average radius lower-bounds the Chebyshev $\ell$-radius (`subsetListRecRadius`) of the
image set (`ℓ ≤ q`, `0 < L`). -/
theorem avgListRecRad_le_subsetListRecRadius {L n q ℓ : ℕ} (hℓ : ℓ ≤ q) (hL : 0 < L)
    (xs : Fin L → Fin n → Fin q) :
    avgListRecRad ℓ xs ≤ (subsetListRecRadius ℓ (Finset.univ.image xs) : ℝ) := by
  have hne : (Finset.univ : Finset (Fin n → {S : Finset (Fin q) // S.card = ℓ})).Nonempty :=
    ⟨stdListRecTuple n q ℓ hℓ, Finset.mem_univ _⟩
  obtain ⟨Y, _, hY⟩ := Finset.exists_mem_eq_inf' hne
    (fun Y ↦ (Finset.univ.image xs).sup fun x ↦ listRecDist x Y)
  have hrad : subsetListRecRadius ℓ (Finset.univ.image xs) =
      (Finset.univ.image xs).sup fun x ↦ listRecDist x Y := by
    rw [subsetListRecRadius_def]; simp only [hℓ, ↓reduceDIte]; rw [← hY]
  rw [hrad]
  refine (avgListRecRad_le_avg_listRecDist hL xs Y).trans ?_
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [div_le_iff₀ hL_pos]
  have hsum : ∑ i : Fin L, (listRecDist (xs i) Y : ℝ) ≤
      ∑ _i : Fin L, (((Finset.univ.image xs).sup fun x ↦ listRecDist x Y : ℕ) : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ Nat.cast_le.mpr
      (Finset.le_sup (f := fun x ↦ listRecDist x Y)
        (Finset.mem_image_of_mem xs (Finset.mem_univ i)))
  simpa [mul_comm] using hsum

end AverageRadius

/-! ### 3. Multinomial Expansions, $f_{q,L,\ell}$, $g_{q,L,\ell}$, $p_*$, and $\mathrm{lip}(g)$ -/

section PolynomialsAndThresholds

/-- Index set $\mathcal{A}_{q, m} = \{\mathbf{a} \in \mathbb{Z}_{\ge 0}^q : \sum_i a_i = m\}$
as a computable `Finset (Fin q → ℕ)`. -/
def countTupleSet (q m : ℕ) : Finset (Fin q → ℕ) :=
  Finset.finAntidiagonal q m

/-- Definitional expansion of `countTupleSet`. -/
theorem countTupleSet_def (q m : ℕ) :
    countTupleSet q m = Finset.finAntidiagonal q m := by rfl

@[simp, grind =]
theorem mem_countTupleSet {q m : ℕ} {a : Fin q → ℕ} :
    a ∈ countTupleSet q m ↔ ∑ i : Fin q, a i = m :=
  Finset.mem_finAntidiagonal

/-- `countTupleSet q m` agrees with Mathlib's `Finset.piAntidiag Finset.univ m`. -/
theorem countTupleSet_eq_piAntidiag (q m : ℕ) :
    countTupleSet q m = Finset.piAntidiag Finset.univ m := by
  ext a; simp [mem_countTupleSet]

/-- Multinomial coefficient $\binom{m}{\mathbf{a}} = m! / \prod_{i=1}^q a_i!$. -/
def multinomCoeff {q : ℕ} (m : ℕ) (a : Fin q → ℕ) : ℕ :=
  m.factorial / ∏ i : Fin q, (a i).factorial

/-- Definitional expansion of `multinomCoeff`. -/
theorem multinomCoeff_def {q : ℕ} (m : ℕ) (a : Fin q → ℕ) :
    multinomCoeff m a = m.factorial / ∏ i : Fin q, (a i).factorial := by rfl

/-- On `countTupleSet q m`, `multinomCoeff m a` coincides with `Nat.multinomial Finset.univ a`. -/
theorem multinomCoeff_eq_natMultinomial {q m : ℕ} {a : Fin q → ℕ} (ha : a ∈ countTupleSet q m) :
    multinomCoeff m a = Nat.multinomial Finset.univ a := by
  rw [multinomCoeff_def, Nat.multinomial, mem_countTupleSet.mp ha]

/-- Factorial identity `(∏ i, (a i)!) * multinomCoeff m a = m!` for `a ∈ countTupleSet q m`. -/
theorem multinomCoeff_mul_prod_factorial {q m : ℕ} {a : Fin q → ℕ} (ha : a ∈ countTupleSet q m) :
    (∏ i : Fin q, (a i).factorial) * multinomCoeff m a = m.factorial := by
  rw [multinomCoeff_eq_natMultinomial ha]
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin q)) a
  rwa [mem_countTupleSet.mp ha] at hspec

private lemma symbolCount_cons {m q : ℕ} (c : Fin q) (y : Fin m → Fin q) (d : Fin q) :
    symbolCount (Fin.cons c y) d = (if c = d then 1 else 0) + symbolCount y d := by
  rw [symbolCount_apply, Fin.univ_succ, Finset.filter_cons]
  simp only [Fin.cons_zero]
  split_ifs with hcd
  · rw [Finset.card_cons, Finset.filter_map, Finset.card_map, add_comm, symbolCount_apply]; rfl
  · rw [zero_add, Finset.filter_map, Finset.card_map, symbolCount_apply]; rfl

private lemma symbolCount_cons_eq_iff {m q : ℕ} {a : Fin q → ℕ} {c : Fin q} (hc : 1 ≤ a c)
    (y : Fin m → Fin q) :
    symbolCount (Fin.cons c y) = a ↔ symbolCount y = Function.update a c (a c - 1) := by
  simp only [funext_iff, symbolCount_cons, Function.update_apply]
  constructor
  · intro h d
    have hd := h d
    by_cases hdc : d = c
    · subst hdc; simp only [↓reduceIte] at hd ⊢; omega
    · have hcd : c ≠ d := Ne.symm hdc
      simp only [hcd, hdc, ↓reduceIte, zero_add] at hd ⊢; exact hd
  · intro h d
    have hd := h d
    by_cases hdc : d = c
    · subst hdc; simp only [↓reduceIte] at hd ⊢; omega
    · have hcd : c ≠ d := Ne.symm hdc
      simp only [hcd, hdc, ↓reduceIte, zero_add] at hd ⊢; exact hd

/-- **Multinomial fiber count**: the number of tuples `x : Fin m → Fin q` with symbol count
vector `a ∈ countTupleSet q m` equals `multinomCoeff m a`. -/
theorem card_fiber_eq_multinomCoeff {q m : ℕ} {a : Fin q → ℕ} (ha : a ∈ countTupleSet q m) :
    (Finset.univ.filter fun x : Fin m → Fin q ↦ symbolCount x = a).card = multinomCoeff m a := by
  induction m generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      ext c
      have hsum := mem_countTupleSet.mp ha
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ c)).trans_eq hsum)
    subst ha0
    have huniv : (Finset.univ.filter fun x : Fin 0 → Fin q ↦ symbolCount x = 0) = Finset.univ := by
      ext x; simp [funext_iff]
    rw [huniv, Finset.card_univ, Fintype.card_unique, multinomCoeff_def]
    simp
  | succ m ih =>
    have hsum_a : ∑ c : Fin q, a c = m + 1 := mem_countTupleSet.mp ha
    let t : Finset (Fin q) := Finset.univ.filter fun c : Fin q ↦ 1 ≤ a c
    let S : Finset (Fin (m + 1) → Fin q) :=
      Finset.univ.filter fun x : Fin (m + 1) → Fin q ↦ symbolCount x = a
    have hmaps : ∀ x ∈ S, x 0 ∈ t := fun x hx ↦ by
      simp only [S, t, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← hx, symbolCount_apply]
      exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl⟩⟩
    have hcard_S : S.card = ∑ c ∈ t, (S.filter fun x ↦ x 0 = c).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have hfiber : ∀ c ∈ t, (S.filter fun x ↦ x 0 = c).card =
        multinomCoeff m (Function.update a c (a c - 1)) := fun c hc ↦ by
      have hc1 : 1 ≤ a c := (Finset.mem_filter.mp hc).2
      have ha_upd : Function.update a c (a c - 1) ∈ countTupleSet q m := by
        rw [mem_countTupleSet]
        have hsu := Finset.add_sum_erase (Finset.univ : Finset (Fin q))
          (Function.update a c (a c - 1)) (Finset.mem_univ c)
        have hsu2 := Finset.add_sum_erase (Finset.univ : Finset (Fin q)) a (Finset.mem_univ c)
        have hcong : ∑ i ∈ Finset.univ.erase c, Function.update a c (a c - 1) i =
            ∑ i ∈ Finset.univ.erase c, a i :=
          Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
        rw [Function.update_self, hcong] at hsu
        omega
      rw [← ih ha_upd]
      refine Finset.card_bij (fun x _ ↦ Fin.tail x) (fun x hx ↦ ?_)
        (fun x₁ hx₁ x₂ hx₂ htail ↦ ?_) (fun y hy ↦ ⟨Fin.cons c y, ?_, by simp⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hx ⊢
        have hxcons : symbolCount (Fin.cons c (Fin.tail x)) = a := by
          rw [← hx.2, Fin.cons_self_tail x, hx.1]
        exact (symbolCount_cons_eq_iff hc1 (Fin.tail x)).mp hxcons
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hx₁ hx₂
        rw [← Fin.cons_self_tail x₁, ← Fin.cons_self_tail x₂, hx₁.2, hx₂.2, htail]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hy ⊢
        exact ⟨(symbolCount_cons_eq_iff hc1 y).mpr hy, rfl⟩
    have hprod_pos : 0 < ∏ d : Fin q, (a d).factorial :=
      Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
    have hmul_sum : S.card * ∏ d : Fin q, (a d).factorial = (m + 1).factorial := by
      rw [hcard_S, Finset.sum_mul]
      have hterm : ∀ c ∈ t,
          (S.filter fun x ↦ x 0 = c).card * ∏ d : Fin q, (a d).factorial =
            a c * m.factorial := fun c hc ↦ by
        have hc1 : 1 ≤ a c := (Finset.mem_filter.mp hc).2
        have ha_upd : Function.update a c (a c - 1) ∈ countTupleSet q m := by
          rw [mem_countTupleSet]
          have hsu := Finset.add_sum_erase (Finset.univ : Finset (Fin q))
            (Function.update a c (a c - 1)) (Finset.mem_univ c)
          have hsu2 := Finset.add_sum_erase (Finset.univ : Finset (Fin q)) a (Finset.mem_univ c)
          have hcong : ∑ i ∈ Finset.univ.erase c, Function.update a c (a c - 1) i =
              ∑ i ∈ Finset.univ.erase c, a i :=
            Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
          rw [Function.update_self, hcong] at hsu
          omega
        have hprod_eq : ∏ d : Fin q, (a d).factorial =
            a c * ∏ d : Fin q, (Function.update a c (a c - 1) d).factorial := by
          rw [← Finset.mul_prod_erase Finset.univ (fun d ↦ (a d).factorial) (Finset.mem_univ c),
            ← Finset.mul_prod_erase Finset.univ
              (fun d ↦ (Function.update a c (a c - 1) d).factorial) (Finset.mem_univ c),
            Function.update_self]
          have hfac : (a c).factorial = a c * (a c - 1).factorial :=
            (Nat.mul_factorial_pred (by omega : a c ≠ 0)).symm
          have hpe : ∏ d ∈ Finset.univ.erase c, (Function.update a c (a c - 1) d).factorial =
              ∏ d ∈ Finset.univ.erase c, (a d).factorial :=
            Finset.prod_congr rfl fun d hd ↦ by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hd)]
          rw [hfac, hpe]; ring
        rw [hfiber c hc, hprod_eq]
        calc multinomCoeff m (Function.update a c (a c - 1)) *
              (a c * ∏ d : Fin q, (Function.update a c (a c - 1) d).factorial)
            = a c * ((∏ d : Fin q, (Function.update a c (a c - 1) d).factorial) *
                multinomCoeff m (Function.update a c (a c - 1))) := by ring
          _ = a c * m.factorial := by rw [multinomCoeff_mul_prod_factorial ha_upd]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hsum_t : ∑ c ∈ t, a c = ∑ c : Fin q, a c := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin q)) (fun c ↦ 1 ≤ a c)]
        have hzero : ∑ c ∈ Finset.univ.filter (fun c : Fin q ↦ ¬ 1 ≤ a c), a c = 0 :=
          Finset.sum_eq_zero fun c hc ↦ by
            have := (Finset.mem_filter.mp hc).2; omega
        rw [hzero, add_zero]
      rw [hsum_t, hsum_a, Nat.factorial_succ]
    rw [multinomCoeff_def, ← hmul_sum, Nat.mul_div_cancel _ hprod_pos]

/-- Helper: $\prod_{i=1}^L P(x_i) = \prod_{c=1}^q P(c)^{\mathrm{symbolCount}(x, c)}$. -/
private lemma prod_comp_eq_prod_pow {L q : ℕ} (x : Fin L → Fin q) (P : Fin q → ℝ) :
    ∏ i : Fin L, P (x i) = ∏ c : Fin q, P c ^ symbolCount x c := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := x) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [symbolCount_apply, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]

/-- Multinomial expectation $f_{q, L, \ell}(P) = \mathbb{E}_{(X_1, \dots, X_L) \sim P^{\otimes L}}
[\mathrm{plur}_\ell(X_1, \dots, X_L)]$, defined as a polynomial on all `P : Fin q → ℝ`. -/
noncomputable def fPoly (q L ℓ : ℕ) (P : Fin q → ℝ) : ℝ :=
  ∑ x : Fin L → Fin q, (ellPlur ℓ x : ℝ) * ∏ i : Fin L, P (x i)

/-- Definitional expansion of `fPoly`. -/
theorem fPoly_def (q L ℓ : ℕ) (P : Fin q → ℝ) :
    fPoly q L ℓ P = ∑ x : Fin L → Fin q, (ellPlur ℓ x : ℝ) * ∏ i : Fin L, P (x i) := by rfl

/-- List-decoding specialization $f_{q, L}(P) = f_{q, L, 1}(P)$. -/
noncomputable def fQL (q L : ℕ) (P : Fin q → ℝ) : ℝ :=
  fPoly q L 1 P

/-- Definitional expansion of `fQL`. -/
theorem fQL_def (q L : ℕ) (P : Fin q → ℝ) : fQL q L P = fPoly q L 1 P := by rfl

@[simp]
theorem fQL_eq_fPoly (q L : ℕ) (P : Fin q → ℝ) : fQL q L P = fPoly q L 1 P := by rw [fQL_def]

/-- Nonnegativity of `fPoly` on nonnegative vectors `P`. -/
theorem fPoly_nonneg {q L ℓ : ℕ} {P : Fin q → ℝ} (hP : ∀ i, 0 ≤ P i) : 0 ≤ fPoly q L ℓ P :=
  Finset.sum_nonneg fun x _ ↦
    mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ ↦ hP (x i))

/-- Symmetry of `fPoly` under coordinate permutations `τ : Equiv.Perm (Fin q)`. -/
@[simp]
theorem fPoly_comp_perm (q L ℓ : ℕ) (P : Fin q → ℝ) (τ : Equiv.Perm (Fin q)) :
    fPoly q L ℓ (P ∘ τ) = fPoly q L ℓ P := by
  rw [fPoly_def, fPoly_def]
  let e : (Fin L → Fin q) ≃ (Fin L → Fin q) := Equiv.piCongrRight fun _ ↦ τ
  refine Fintype.sum_equiv e _ _ fun x ↦ ?_
  have he : e x = τ ∘ x := rfl
  rw [he, ellPlur_comp_perm_right]
  rfl

/-- **Multinomial expansion of $f_{q, L, \ell}$**:
$f_{q, L, \ell}(P) = \sum_{\mathbf{a} \in \mathcal{A}_{q, L}} \binom{L}{\mathbf{a}}
\max_\ell\{\mathbf{a}\} \prod_{i=1}^q P_i^{a_i}$. -/
theorem fPoly_eq_multinomial (q L ℓ : ℕ) (P : Fin q → ℝ) :
    fPoly q L ℓ P =
      ∑ a ∈ countTupleSet q L,
        (multinomCoeff L a : ℝ) * (topSum ℓ a : ℝ) * ∏ i : Fin q, P i ^ a i := by
  rw [fPoly_def]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := countTupleSet q L)
    (g := symbolCount) (fun x _ ↦ mem_countTupleSet.mpr (sum_symbolCount x))]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hterm : ∀ x ∈ Finset.univ.filter (fun x : Fin L → Fin q ↦ symbolCount x = a),
      (ellPlur ℓ x : ℝ) * ∏ i : Fin L, P (x i) =
        (topSum ℓ a : ℝ) * ∏ i : Fin q, P i ^ a i := fun x hx ↦ by
    have hxa : symbolCount x = a := (Finset.mem_filter.mp hx).2
    rw [ellPlur_def, hxa, prod_comp_eq_prod_pow, hxa]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_fiber_eq_multinomCoeff ha, nsmul_eq_mul]
  ring

/-- Helper: multinomial sum of `multinomCoeff L a * ∏ i, P i ^ a i` equals `(∑ i, P i) ^ L`. -/
private lemma sum_multinomCoeff_mul_prod_pow (q L : ℕ) (P : Fin q → ℝ) :
    ∑ a ∈ countTupleSet q L, (multinomCoeff L a : ℝ) * ∏ i : Fin q, P i ^ a i =
      (∑ i : Fin q, P i) ^ L := by
  rw [countTupleSet_eq_piAntidiag, Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha' : a ∈ countTupleSet q L := by rwa [countTupleSet_eq_piAntidiag]
  rw [multinomCoeff_eq_natMultinomial ha']

/-- On the standard simplex, `fPoly q L ℓ P ≤ L`. -/
theorem fPoly_le {q L ℓ : ℕ} {P : Fin q → ℝ} (hP : P ∈ stdSimplexSet (Fin q)) :
    fPoly q L ℓ P ≤ L := by
  obtain ⟨hP0, hP1⟩ := mem_stdSimplexSet_iff.mp hP
  rw [fPoly_def]
  calc ∑ x : Fin L → Fin q, (ellPlur ℓ x : ℝ) * ∏ i : Fin L, P (x i)
      ≤ ∑ x : Fin L → Fin q, (L : ℝ) * ∏ i : Fin L, P (x i) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ellPlur_le ℓ x))
          (Finset.prod_nonneg fun i _ ↦ hP0 (x i))
    _ = (L : ℝ) * ∑ x : Fin L → Fin q, ∏ i : Fin L, P (x i) := by rw [← Finset.mul_sum]
    _ = (L : ℝ) * (∑ a : Fin q, P a) ^ L := by rw [← Fintype.sum_pow]
    _ = L := by rw [hP1, one_pow, mul_one]

/-- Two-block distribution $P_{q, \ell, w}$: puts $w / (q - \ell)$ on
the first $q - \ell$ coordinates (`(i : ℕ) < q - ℓ`) and $(1 - w) / \ell$ on the remaining $\ell$
coordinates. -/
noncomputable def twoBlockDist (q ℓ : ℕ) (w : ℝ) : Fin q → ℝ :=
  fun i ↦ if (i : ℕ) < q - ℓ then w / ((q - ℓ : ℕ) : ℝ) else (1 - w) / (ℓ : ℝ)

/-- Definitional expansion of `twoBlockDist`. -/
theorem twoBlockDist_def (q ℓ : ℕ) (w : ℝ) :
    twoBlockDist q ℓ w =
      fun i : Fin q ↦ if (i : ℕ) < q - ℓ then w / ((q - ℓ : ℕ) : ℝ) else (1 - w) / (ℓ : ℝ) := by
  rfl

@[simp, grind =]
theorem twoBlockDist_apply (q ℓ : ℕ) (w : ℝ) (i : Fin q) :
    twoBlockDist q ℓ w i =
      if (i : ℕ) < q - ℓ then w / ((q - ℓ : ℕ) : ℝ) else (1 - w) / (ℓ : ℝ) := by rfl

/-- List-decoding specialization $P_{q, w} = P_{q, 1, w}$. -/
noncomputable def listDecDist (q : ℕ) (w : ℝ) : Fin q → ℝ :=
  twoBlockDist q 1 w

/-- Definitional expansion of `listDecDist`. -/
theorem listDecDist_def (q : ℕ) (w : ℝ) :
    listDecDist q w = twoBlockDist q 1 w := by rfl

@[simp, grind =]
theorem listDecDist_apply (q : ℕ) (w : ℝ) (i : Fin q) :
    listDecDist q w i = twoBlockDist q 1 w i := by rfl

/-- Sum of `twoBlockDist q ℓ w` over the lower block `{i : Fin q | (i : ℕ) < q - ℓ}` equals `w`
when `ℓ < q`. -/
theorem sum_lt_twoBlockDist {q ℓ : ℕ} (hℓ : ℓ < q) (w : ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ (i : ℕ) < q - ℓ), twoBlockDist q ℓ w i = w := by
  have hne : ((q - ℓ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : q - ℓ ≠ 0)
  have hcon : ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ (i : ℕ) < q - ℓ),
      twoBlockDist q ℓ w i =
      ∑ _i ∈ Finset.univ.filter (fun i : Fin q ↦ (i : ℕ) < q - ℓ),
        (w / ((q - ℓ : ℕ) : ℝ)) :=
    Finset.sum_congr rfl fun i hi ↦ by
      simp [(Finset.mem_filter.mp hi).2]
  rw [hcon, Finset.sum_const, card_filter_lt_sub q ℓ, nsmul_eq_mul, mul_div_cancel₀ _ hne]

/-- Sum of `twoBlockDist q ℓ w` over the upper block `{i : Fin q | q - ℓ ≤ (i : ℕ)}` equals
`1 - w` when `1 ≤ ℓ ≤ q`. -/
theorem sum_ge_twoBlockDist {q ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ ≤ q) (w : ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ q - ℓ ≤ (i : ℕ)), twoBlockDist q ℓ w i = 1 - w := by
  have hne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  have hcon : ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ q - ℓ ≤ (i : ℕ)),
      twoBlockDist q ℓ w i =
      ∑ _i ∈ Finset.univ.filter (fun i : Fin q ↦ q - ℓ ≤ (i : ℕ)),
        ((1 - w) / (ℓ : ℝ)) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hge := (Finset.mem_filter.mp hi).2
      simp [not_lt.mpr hge]
  rw [hcon, Finset.sum_const, card_filter_ge_sub q ℓ hℓq, nsmul_eq_mul, mul_div_cancel₀ _ hne]

/-- Total sum of `twoBlockDist q ℓ w` equals `1` for `1 ≤ ℓ < q`. -/
theorem sum_twoBlockDist {q ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) (w : ℝ) :
    ∑ i : Fin q, twoBlockDist q ℓ w i = 1 := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin q))
    (fun i : Fin q ↦ (i : ℕ) < q - ℓ)]
  have hnot : (Finset.univ.filter fun i : Fin q ↦ ¬ (i : ℕ) < q - ℓ) =
      Finset.univ.filter fun i : Fin q ↦ q - ℓ ≤ (i : ℕ) := by
    ext i; simp [not_lt]
  rw [hnot, sum_lt_twoBlockDist hℓq w, sum_ge_twoBlockDist hℓ1 hℓq.le w]
  ring

/-- For `1 ≤ ℓ < q` and `w ∈ [0, 1]`, `twoBlockDist q ℓ w` lies in `stdSimplexSet (Fin q)`. -/
theorem twoBlockDist_mem_stdSimplexSet {q ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) {w : ℝ}
    (hw : w ∈ Set.Icc 0 1) : twoBlockDist q ℓ w ∈ stdSimplexSet (Fin q) := by
  refine mem_stdSimplexSet_iff.mpr ⟨fun i ↦ ?_, sum_twoBlockDist hℓ1 hℓq w⟩
  rw [twoBlockDist_apply]
  split_ifs
  · exact div_nonneg hw.1 (Nat.cast_nonneg _)
  · exact div_nonneg (sub_nonneg.mpr hw.2) (Nat.cast_nonneg _)

/-- At the critical threshold `w = (q - ℓ) / q`, `twoBlockDist q ℓ w` equals the uniform
distribution `fun _ ↦ 1 / q` (`1 ≤ ℓ ≤ q`). -/
theorem twoBlockDist_threshold {q ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ ≤ q) :
    twoBlockDist q ℓ (((q - ℓ : ℕ) : ℝ) / q) = fun _ ↦ (1 : ℝ) / q := by
  ext i
  rw [twoBlockDist_apply]
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hℓ0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  split_ifs with hi
  · have hqℓ : ((q - ℓ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : q - ℓ ≠ 0)
    field_simp [hq0, hqℓ]
  · have hsub : ((q - ℓ : ℕ) : ℝ) = (q : ℝ) - (ℓ : ℝ) := Nat.cast_sub hℓq
    rw [hsub]; field_simp [hq0, hℓ0]; ring

/-- Univariate profile $g_{q, L, \ell}(w) = f_{q, L, \ell}(P_{q, \ell, w})$. -/
noncomputable def gPoly (q L ℓ : ℕ) (w : ℝ) : ℝ :=
  fPoly q L ℓ (twoBlockDist q ℓ w)

/-- Definitional expansion of `gPoly`. -/
theorem gPoly_def (q L ℓ : ℕ) (w : ℝ) :
    gPoly q L ℓ w = fPoly q L ℓ (twoBlockDist q ℓ w) := by rfl

/-- List-decoding specialization $g_{q, L}(w) = g_{q, L, 1}(w)$. -/
noncomputable def gQL (q L : ℕ) (w : ℝ) : ℝ :=
  gPoly q L 1 w

/-- Definitional expansion of `gQL`. -/
theorem gQL_def (q L : ℕ) (w : ℝ) : gQL q L w = gPoly q L 1 w := by rfl

@[simp]
theorem gQL_eq_gPoly (q L : ℕ) (w : ℝ) : gQL q L w = gPoly q L 1 w := by rw [gQL_def]

/-- At `w = 0` (`1 ≤ ℓ ≤ q`), `gPoly q L ℓ 0 = L`. -/
theorem gPoly_zero {q L ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ ≤ q) : gPoly q L ℓ 0 = L := by
  rw [gPoly_def, fPoly_def]
  have hterm : ∀ x : Fin L → Fin q,
      (ellPlur ℓ x : ℝ) * ∏ i : Fin L, twoBlockDist q ℓ 0 (x i) =
        (L : ℝ) * ∏ i : Fin L, twoBlockDist q ℓ 0 (x i) := fun x ↦ by
    by_cases hall : ∀ i : Fin L, q - ℓ ≤ (x i : ℕ)
    · have hsub : (Finset.univ.filter fun a : Fin q ↦ symbolCount x a ≠ 0) ⊆
          Finset.univ.filter fun a : Fin q ↦ q - ℓ ≤ (a : ℕ) := fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, symbolCount_apply,
          Finset.card_ne_zero] at ha ⊢
        obtain ⟨i, hi⟩ := ha
        rw [Finset.mem_filter] at hi
        exact hi.2 ▸ hall i
      have hcard : (Finset.univ.filter fun a : Fin q ↦ symbolCount x a ≠ 0).card ≤ ℓ :=
        (Finset.card_le_card hsub).trans (card_filter_ge_sub q ℓ hℓq).le
      rw [ellPlur_def, topSum_eq_sum_of_card_le hℓq (symbolCount x) hcard, sum_symbolCount]
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hpi : twoBlockDist q ℓ 0 (x i) = 0 := by simp [hi]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hpi, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← Finset.mul_sum, ← Fintype.sum_pow]
  have hsum : ∑ a : Fin q, twoBlockDist q ℓ 0 a = 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin q))
      (fun a : Fin q ↦ (a : ℕ) < q - ℓ)]
    have hlt : ∑ a ∈ Finset.univ.filter (fun a : Fin q ↦ (a : ℕ) < q - ℓ),
        twoBlockDist q ℓ 0 a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by simp [(Finset.mem_filter.mp ha).2]
    have hge : (Finset.univ.filter fun a : Fin q ↦ ¬ (a : ℕ) < q - ℓ) =
        Finset.univ.filter fun a : Fin q ↦ q - ℓ ≤ (a : ℕ) := by ext a; simp [not_lt]
    rw [hlt, zero_add, hge, sum_ge_twoBlockDist hℓ1 hℓq 0, sub_zero]
  rw [hsum, one_pow, mul_one]

/-- At the critical threshold `w = (q - ℓ) / q` (`1 ≤ ℓ < q`, `ℓ + 1 ≤ L`),
`gPoly q L ℓ ((q - ℓ) / q) < L`. -/
theorem gPoly_threshold_lt_L {q L ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) (hL : ℓ + 1 ≤ L) :
    gPoly q L ℓ (((q - ℓ : ℕ) : ℝ) / q) < L := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [gPoly_def, twoBlockDist_threshold hℓ1 hℓq.le, fPoly_def]
  let x₀ : Fin L → Fin q := fun i ↦ ⟨min i.1 ℓ, by omega⟩
  have hx₀ : ellPlur ℓ x₀ < L := by
    rw [ellPlur_eq_max]
    have hne : (Finset.univ.powersetCard ℓ : Finset (Finset (Fin q))).Nonempty :=
      Finset.powersetCard_nonempty.mpr (by simpa using hℓq.le)
    rw [← Finset.sup'_eq_sup hne, Finset.sup'_lt_iff]
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    let T : Finset (Fin q) := Finset.univ.filter fun a : Fin q ↦ (a : ℕ) ≤ ℓ
    have hTcard : T.card = ℓ + 1 := by
      have hcompl : T = Finset.univ.filter fun a : Fin q ↦ (a : ℕ) < q - (q - (ℓ + 1)) := by
        ext a; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hcompl, card_filter_lt_sub]; omega
    have hnot : ∃ a ∈ T, a ∉ S := by
      by_contra! hsub
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨a, haT, haS⟩ := hnot
    have ha_le : (a : ℕ) ≤ ℓ := (Finset.mem_filter.mp haT).2
    let i₀ : Fin L := ⟨(a : ℕ), by omega⟩
    have hxi₀ : x₀ i₀ = a := by ext; simp [x₀, i₀, Nat.min_eq_left ha_le]
    have hssub : (Finset.univ.filter fun i : Fin L ↦ x₀ i ∈ S) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq ↦ haS ?_⟩
      have hi₀ : i₀ ∈ Finset.univ.filter fun i : Fin L ↦ x₀ i ∈ S := by
        rw [heq]; exact Finset.mem_univ i₀
      rw [← hxi₀]; exact (Finset.mem_filter.mp hi₀).2
    simpa [Fintype.card_fin] using Finset.card_lt_card hssub
  have hterm_le : ∀ x : Fin L → Fin q,
      (ellPlur ℓ x : ℝ) * ∏ _i : Fin L, ((1 : ℝ) / q) ≤
        (L : ℝ) * ∏ _i : Fin L, ((1 : ℝ) / q) := fun x ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ellPlur_le ℓ x))
      (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hterm_lt : (ellPlur ℓ x₀ : ℝ) * ∏ _i : Fin L, ((1 : ℝ) / q) <
      (L : ℝ) * ∏ _i : Fin L, ((1 : ℝ) / q) := by
    refine mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hx₀) ?_
    exact Finset.prod_pos fun _ _ ↦ by positivity
  have hsum_lt : ∑ x : Fin L → Fin q, (ellPlur ℓ x : ℝ) * ∏ _i : Fin L, ((1 : ℝ) / q) <
      ∑ _x : Fin L → Fin q, (L : ℝ) * ∏ _i : Fin L, ((1 : ℝ) / q) :=
    Finset.sum_lt_sum (fun x _ ↦ hterm_le x) ⟨x₀, Finset.mem_univ x₀, hterm_lt⟩
  have hrhs : ∑ _x : Fin L → Fin q, (L : ℝ) * ∏ _i : Fin L, ((1 : ℝ) / q) = L := by
    have hq0 : (q : ℝ) ≠ 0 := hq_pos.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Finset.prod_const, nsmul_eq_mul, Nat.cast_pow, one_div, inv_pow]
    calc (q : ℝ) ^ L * ((L : ℝ) * ((q : ℝ) ^ L)⁻¹)
        = (L : ℝ) * ((q : ℝ) ^ L * ((q : ℝ) ^ L)⁻¹) := by ring
      _ = L := by rw [mul_inv_cancel₀ (pow_ne_zero L hq0), mul_one]
  linarith

/-- Threshold profile $p_*(q, \ell, L, w) = 1 - \frac{1}{L} g_{q, L, \ell}(w)$. -/
noncomputable def thresholdFun (q ℓ L : ℕ) (w : ℝ) : ℝ :=
  1 - gPoly q L ℓ w / L

/-- Definitional expansion of `thresholdFun`. -/
theorem thresholdFun_def (q ℓ L : ℕ) (w : ℝ) :
    thresholdFun q ℓ L w = 1 - gPoly q L ℓ w / L := by rfl

/-- Zero-rate threshold value $p_*(q, \ell, L) = p_*(q, \ell, L, \frac{q - \ell}{q})$. -/
noncomputable def thresholdVal (q ℓ L : ℕ) : ℝ :=
  thresholdFun q ℓ L (((q - ℓ : ℕ) : ℝ) / q)

/-- Definitional expansion of `thresholdVal`. -/
theorem thresholdVal_def (q ℓ L : ℕ) :
    thresholdVal q ℓ L = thresholdFun q ℓ L (((q - ℓ : ℕ) : ℝ) / q) := by rfl

/-- Multinomial threshold formula: for `1 ≤ ℓ ≤ q` and `1 ≤ L`,
$p_*(q, \ell, L) = q^{-L} \sum_{\mathbf{a} \in \mathcal{A}_{q, L}} \binom{L}{\mathbf{a}}
(1 - \frac{1}{L} \max_\ell\{\mathbf{a}\})$. -/
theorem thresholdVal_eq_multinomial {q ℓ L : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ ≤ q) (hL : 1 ≤ L) :
    thresholdVal q ℓ L =
      (q : ℝ) ^ (-(L : ℤ)) *
        ∑ a ∈ countTupleSet q L,
          (multinomCoeff L a : ℝ) * (1 - (topSum ℓ a : ℝ) / L) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  rw [thresholdVal_def, thresholdFun_def, gPoly_def, twoBlockDist_threshold hℓ1 hℓq,
    fPoly_eq_multinomial]
  have hprod : ∀ a ∈ countTupleSet q L,
      ∏ _i : Fin q, ((1 : ℝ) / q) ^ a _i = (q : ℝ) ^ (-(L : ℤ)) := fun a ha ↦ by
    rw [Finset.prod_pow_eq_pow_sum, mem_countTupleSet.mp ha, one_div, inv_pow, zpow_neg,
      zpow_natCast]
  have hsum1 : ∑ a ∈ countTupleSet q L, (multinomCoeff L a : ℝ) * (q : ℝ) ^ (-(L : ℤ)) = 1 := by
    rw [← Finset.sum_mul]
    have hsm := sum_multinomCoeff_mul_prod_pow q L (fun _ ↦ (1 : ℝ))
    simp only [one_pow, Finset.prod_const_one, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsm
    rw [hsm, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero L hq0)]
  calc 1 - (∑ a ∈ countTupleSet q L, (multinomCoeff L a : ℝ) * (topSum ℓ a : ℝ) *
        ∏ i : Fin q, ((1 : ℝ) / q) ^ a i) / L
      = (∑ a ∈ countTupleSet q L, (multinomCoeff L a : ℝ) * (q : ℝ) ^ (-(L : ℤ))) -
          (∑ a ∈ countTupleSet q L,
            (multinomCoeff L a : ℝ) * (topSum ℓ a : ℝ) * (q : ℝ) ^ (-(L : ℤ))) / L := by
        rw [hsum1]; congr 2; exact Finset.sum_congr rfl fun a ha ↦ by rw [hprod a ha]
    _ = (q : ℝ) ^ (-(L : ℤ)) *
          ∑ a ∈ countTupleSet q L, (multinomCoeff L a : ℝ) * (1 - (topSum ℓ a : ℝ) / L) := by
        rw [Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_; ring

/-- Lipschitz constant $\mathrm{lip}(g_{q, L, \ell}) = \sup_{w \in [0, 1]} |g_{q, L, \ell}'(w)|$. -/
noncomputable def lipConstG (q L ℓ : ℕ) : ℝ :=
  sSup ((fun w ↦ |deriv (gPoly q L ℓ) w|) '' Set.Icc 0 1)

/-- Definitional expansion of `lipConstG`. -/
theorem lipConstG_def (q L ℓ : ℕ) :
    lipConstG q L ℓ = sSup ((fun w ↦ |deriv (gPoly q L ℓ) w|) '' Set.Icc 0 1) := by rfl

/-- Smoothness (`ContDiff ℝ ∞`) of `fPoly q L ℓ` on `Fin q → ℝ`. -/
theorem contDiff_fPoly (q L ℓ : ℕ) : ContDiff ℝ ∞ (fPoly q L ℓ) := by
  rw [funext (fPoly_def q L ℓ)]
  refine ContDiff.sum fun x _ ↦ ContDiff.mul contDiff_const ?_
  exact contDiff_prod fun i _ ↦ contDiff_apply ℝ (fun _ : Fin q ↦ ℝ) (x i)

/-- Global Fréchet differentiability of `fPoly q L ℓ` on `Fin q → ℝ`. -/
theorem differentiable_fPoly (q L ℓ : ℕ) : Differentiable ℝ (fPoly q L ℓ) :=
  (contDiff_fPoly q L ℓ).differentiable (by simp)

/-- Smoothness (`ContDiff ℝ ∞`) of `twoBlockDist q ℓ` on `ℝ`. -/
private lemma contDiff_twoBlockDist (q ℓ : ℕ) : ContDiff ℝ ∞ (twoBlockDist q ℓ) := by
  rw [contDiff_pi]
  intro i
  rw [funext fun w ↦ twoBlockDist_apply q ℓ w i]
  split_ifs
  · exact contDiff_id.div_const _
  · exact (contDiff_const.sub contDiff_id).div_const _

/-- Smoothness (`ContDiff ℝ ∞`) of `gPoly q L ℓ` on `ℝ`. -/
theorem contDiff_gPoly (q L ℓ : ℕ) : ContDiff ℝ ∞ (gPoly q L ℓ) := by
  rw [funext (gPoly_def q L ℓ)]
  exact (contDiff_fPoly q L ℓ).comp (contDiff_twoBlockDist q ℓ)

/-- Global differentiability of `gPoly q L ℓ` on `ℝ`. -/
theorem differentiable_gPoly (q L ℓ : ℕ) : Differentiable ℝ (gPoly q L ℓ) :=
  (contDiff_gPoly q L ℓ).differentiable (by simp)

/-- Continuity of `deriv (gPoly q L ℓ)` on `ℝ`. -/
theorem continuous_deriv_gPoly (q L ℓ : ℕ) : Continuous (deriv (gPoly q L ℓ)) := by
  have h1 : ContDiff ℝ 1 (gPoly q L ℓ) :=
    (contDiff_gPoly q L ℓ).of_le (by exact_mod_cast le_top)
  exact h1.continuous_deriv le_rfl

/-- Nonnegativity of `lipConstG q L ℓ`. -/
theorem lipConstG_nonneg (q L ℓ : ℕ) : 0 ≤ lipConstG q L ℓ := by
  have hbdd : BddAbove ((fun w ↦ |deriv (gPoly q L ℓ) w|) '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image ((continuous_deriv_gPoly q L ℓ).abs)).bddAbove
  exact (abs_nonneg _).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)

/-- Pointwise derivative bound `|deriv (gPoly q L ℓ) w| ≤ lipConstG q L ℓ` for `w ∈ [0, 1]`. -/
theorem abs_deriv_gPoly_le_lipConstG (q L ℓ : ℕ) {w : ℝ} (hw : w ∈ Set.Icc 0 1) :
    |deriv (gPoly q L ℓ) w| ≤ lipConstG q L ℓ := by
  have hbdd : BddAbove ((fun w ↦ |deriv (gPoly q L ℓ) w|) '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image ((continuous_deriv_gPoly q L ℓ).abs)).bddAbove
  exact le_csSup hbdd ⟨w, hw, rfl⟩

/-- Mean-value Lipschitz bound `|gPoly q L ℓ u - gPoly q L ℓ v| ≤ lipConstG q L ℓ * |u - v|` for
`u, v ∈ [0, 1]`. -/
theorem abs_gPoly_sub_le_lipConstG (q L ℓ : ℕ) {u v : ℝ}
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    |gPoly q L ℓ u - gPoly q L ℓ v| ≤ lipConstG q L ℓ * |u - v| := by
  have hbound : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖deriv (gPoly q L ℓ) x‖ ≤ lipConstG q L ℓ :=
    fun x hx ↦ by simpa [Real.norm_eq_abs] using abs_deriv_gPoly_le_lipConstG q L ℓ hx
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ differentiable_gPoly q L ℓ x) hbound (convex_Icc (0 : ℝ) 1) hu hv
  simpa [Real.norm_eq_abs, norm_sub_rev] using hmv

/-- Strict positivity `0 < lipConstG q L ℓ` for `1 ≤ ℓ < q` and `ℓ + 1 ≤ L`. -/
theorem lipConstG_pos {q L ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) (hL : ℓ + 1 ≤ L) :
    0 < lipConstG q L ℓ := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  let w₀ : ℝ := ((q - ℓ : ℕ) : ℝ) / q
  have hw₀_pos : 0 < w₀ := div_pos (by exact_mod_cast (by omega : 0 < q - ℓ)) hq_pos
  have hw₀_le : w₀ ≤ 1 := (div_le_one hq_pos).mpr (by exact_mod_cast Nat.sub_le q ℓ)
  have hlt : gPoly q L ℓ w₀ < gPoly q L ℓ 0 := by
    rw [gPoly_zero hℓ1 hℓq.le]
    exact gPoly_threshold_lt_L hℓ1 hℓq hL
  have hmv := abs_gPoly_sub_le_lipConstG q L ℓ ⟨le_rfl, zero_le_one⟩ ⟨hw₀_pos.le, hw₀_le⟩
  have hdiff_pos : 0 < |gPoly q L ℓ 0 - gPoly q L ℓ w₀| := abs_pos.mpr (sub_ne_zero.mpr hlt.ne')
  have hdist_pos : 0 < |0 - w₀| := abs_pos.mpr (sub_ne_zero.mpr hw₀_pos.ne)
  nlinarith [hmv, hdiff_pos, hdist_pos, lipConstG_nonneg q L ℓ]

/-- Explicit closed form of `gPoly 2 2 1`. -/
private lemma gPoly_bin2_2_eq (w : ℝ) : gPoly 2 2 1 w = 2 - 2 * w * (1 - w) := by
  rw [gPoly_def, fPoly_eq_multinomial]
  have hset : countTupleSet 2 2 = {![2, 0], ![1, 1], ![0, 2]} := by
    ext a; rw [mem_countTupleSet, Fin.sum_univ_two]
    simp only [Finset.mem_insert, Finset.mem_singleton, funext_iff, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  rw [hset]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hc20 : multinomCoeff 2 (![2, 0] : Fin 2 → ℕ) = 1 := by decide
  have hc11 : multinomCoeff 2 (![1, 1] : Fin 2 → ℕ) = 2 := by decide
  have hc02 : multinomCoeff 2 (![0, 2] : Fin 2 → ℕ) = 1 := by decide
  have ht20 : topSum 1 (![2, 0] : Fin 2 → ℕ) = 2 := by decide
  have ht11 : topSum 1 (![1, 1] : Fin 2 → ℕ) = 1 := by decide
  have ht02 : topSum 1 (![0, 2] : Fin 2 → ℕ) = 2 := by decide
  simp only [hc20, hc11, hc02, ht20, ht11, ht02, Nat.cast_one, Nat.cast_ofNat]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, twoBlockDist_apply]
  norm_num; ring

/-- **Counterexample to the un-absoluted `max_{w ∈ [0, (q-1)/q]} g'(w)` formula in
`\label{eqn:def-lip-gql}`** (`sec-list-dec-qary-ub.tex:262`): at `q = 2, L = 2`, the un-absoluted
supremum over `[0, 1/2]` equals `0`, strictly smaller than `lipConstG 2 2 1 = 2` and failing the
Lipschitz bound on `[0, 1/2]`. -/
theorem lipConstG_bin2_counterexample :
    sSup ((fun w ↦ deriv (gPoly 2 2 1) w) '' Set.Icc 0 (((2 - 1 : ℕ) : ℝ) / 2)) = 0 ∧
      lipConstG 2 2 1 = 2 ∧
      ∃ u ∈ Set.Icc (0 : ℝ) (((2 - 1 : ℕ) : ℝ) / 2),
        ∃ v ∈ Set.Icc (0 : ℝ) (((2 - 1 : ℕ) : ℝ) / 2),
          sSup ((fun w ↦ deriv (gPoly 2 2 1) w) '' Set.Icc 0 (((2 - 1 : ℕ) : ℝ) / 2)) * |u - v| <
            |gPoly 2 2 1 u - gPoly 2 2 1 v| := by
  have hderiv : ∀ w : ℝ, deriv (gPoly 2 2 1) w = 4 * w - 2 := fun w ↦ by
    have hfun : gPoly 2 2 1 = fun t ↦ 2 - 2 * t * (1 - t) := funext gPoly_bin2_2_eq
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ ↦ 2 - 2 * t * (1 - t)) (4 * w - 2) w := by
      have h1 := (((hasDerivAt_const w (2 : ℝ)).fun_mul (hasDerivAt_id' w)).fun_mul
        ((hasDerivAt_const w (1 : ℝ)).fun_sub (hasDerivAt_id' w)))
      exact ((hasDerivAt_const w (2 : ℝ)).fun_sub h1).congr_deriv (by ring)
    exact hd.deriv
  have hhalf : (((2 - 1 : ℕ) : ℝ) / 2) = 1 / 2 := by norm_num
  have hsup0 : sSup ((fun w ↦ deriv (gPoly 2 2 1) w) '' Set.Icc 0 (1 / 2)) = 0 := by
    apply le_antisymm
    · refine csSup_le ⟨0, ⟨1 / 2, ⟨by norm_num, le_rfl⟩,
        by dsimp only; rw [hderiv]; norm_num⟩⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      dsimp only; rw [hderiv]; linarith [hw.1, hw.2]
    · have hbdd : BddAbove ((fun w ↦ deriv (gPoly 2 2 1) w) '' Set.Icc 0 (1 / 2)) :=
        ⟨0, by rintro _ ⟨w, hw, rfl⟩; dsimp only; rw [hderiv]; linarith [hw.1, hw.2]⟩
      refine le_csSup hbdd ⟨1 / 2, ⟨by norm_num, le_rfl⟩, ?_⟩
      dsimp only; rw [hderiv]; norm_num
  have hlip2 : lipConstG 2 2 1 = 2 := by
    rw [lipConstG_def]
    apply le_antisymm
    · refine csSup_le ⟨|deriv (gPoly 2 2 1) 0|, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      dsimp only; rw [hderiv, abs_le]; constructor <;> linarith [hw.1, hw.2]
    · have hbdd : BddAbove ((fun w ↦ |deriv (gPoly 2 2 1) w|) '' Set.Icc (0 : ℝ) 1) :=
        ⟨2, by
          rintro _ ⟨w, hw, rfl⟩
          dsimp only; rw [hderiv, abs_le]
          constructor <;> linarith [hw.1, hw.2]⟩
      refine le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      dsimp only; rw [hderiv]; norm_num
  refine ⟨hhalf ▸ hsup0, hlip2, 0, ⟨le_rfl, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [hhalf, hsup0, zero_mul, gPoly_bin2_2_eq, gPoly_bin2_2_eq]
  norm_num

/-- Explicit closed form of `gPoly 3 3 2`. -/
theorem gPoly_3_3_2_eq (w : ℝ) : gPoly 3 3 2 w = 3 - (3 / 2 : ℝ) * w * (1 - w) ^ 2 := by
  have hsum : ∑ x : Fin 3 → Fin 3, (3 : ℝ) * ∏ i : Fin 3, twoBlockDist 3 2 w (x i) = 3 := by
    rw [← Finset.mul_sum, ← Fintype.sum_pow]
    have h1 : ∑ a : Fin 3, twoBlockDist 3 2 w a = 1 := sum_twoBlockDist (by omega) (by omega) w
    rw [h1, one_pow, mul_one]
  have hdiff : gPoly 3 3 2 w - 3 =
      ∑ x : Fin 3 → Fin 3, ((ellPlur 2 x : ℝ) - 3) * ∏ i : Fin 3, twoBlockDist 3 2 w (x i) := by
    rw [gPoly_def, fPoly_def]
    conv_lhs => rhs; rw [← hsum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hfilter : ∑ x : Fin 3 → Fin 3,
      ((ellPlur 2 x : ℝ) - 3) * ∏ i : Fin 3, twoBlockDist 3 2 w (x i) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Fin 3 ↦ Function.Bijective x),
        (-1 : ℝ) * ∏ i : Fin 3, twoBlockDist 3 2 w (x i) := by
    have hother : ∀ x : Fin 3 → Fin 3, ¬ Function.Bijective x →
        ((ellPlur 2 x : ℝ) - 3) * ∏ i : Fin 3, twoBlockDist 3 2 w (x i) = 0 := fun x hnb ↦ by
      have hlt : (Finset.univ.image x).card < 3 := by
        by_contra! hge
        have huniv : Finset.univ.image x = Finset.univ :=
          Finset.eq_univ_of_card _
            (le_antisymm (Finset.card_image_le.trans (by simp)) (by simpa using hge))
        have hsurj : Function.Surjective x := fun a ↦ by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (huniv ▸ Finset.mem_univ a)
          exact ⟨i, hi⟩
        exact hnb ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, rfl⟩)
      have hcard_supp : (Finset.univ.filter fun a : Fin 3 ↦ symbolCount x a ≠ 0).card ≤ 2 := by
        refine (Finset.card_le_card fun a ha ↦ ?_).trans (Nat.lt_succ_iff.mp hlt)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, symbolCount_apply,
          Finset.card_ne_zero] at ha
        obtain ⟨i, hi⟩ := ha
        rw [Finset.mem_filter] at hi
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.2⟩
      have hep : ellPlur 2 x = 3 := by
        rw [ellPlur_def, topSum_eq_sum_of_card_le (by omega) (symbolCount x) hcard_supp,
          sum_symbolCount]
      simp [hep]
    have hbij_val : ∀ x : Fin 3 → Fin 3, Function.Bijective x →
        ((ellPlur 2 x : ℝ) - 3) * ∏ i : Fin 3, twoBlockDist 3 2 w (x i) =
          (-1 : ℝ) * ∏ i : Fin 3, twoBlockDist 3 2 w (x i) := fun x hb ↦ by
      have hsc : ∀ a : Fin 3, symbolCount x a = 1 := fun a ↦ by
        obtain ⟨i, rfl⟩ := hb.2 a
        rw [symbolCount_apply, Finset.card_eq_one]
        exact ⟨i, by ext j; simp [hb.1.eq_iff]⟩
      have hep : ellPlur 2 x = 2 := by
        rw [ellPlur_def, topSum_def]
        have hcon : (Finset.univ.powersetCard 2).sup (fun S ↦ ∑ a ∈ S, symbolCount x a) =
            (Finset.univ.powersetCard 2).sup (fun S ↦ S.card) :=
          Finset.sup_congr rfl fun S _ ↦ by simp_rw [hsc]; simp
        rw [hcon]
        apply le_antisymm
        · exact Finset.sup_le fun S hS ↦ (Finset.mem_powersetCard.mp hS).2.le
        · obtain ⟨S, hS⟩ := Finset.powersetCard_nonempty.mpr
            (by simp : 2 ≤ (Finset.univ : Finset (Fin 3)).card)
          calc (2 : ℕ) = S.card := (Finset.mem_powersetCard.mp hS).2.symm
            _ ≤ (Finset.univ.powersetCard 2).sup Finset.card :=
              Finset.le_sup (f := Finset.card) hS
      rw [hep]; norm_num
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 3 → Fin 3))
      Function.Bijective]
    have hzero : ∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Fin 3 ↦ ¬ Function.Bijective x),
        ((ellPlur 2 x : ℝ) - 3) * ∏ i : Fin 3, twoBlockDist 3 2 w (x i) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ hother x (Finset.mem_filter.mp hx).2
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl fun x hx ↦ hbij_val x (Finset.mem_filter.mp hx).2
  have hprod_bij : ∀ x : Fin 3 → Fin 3, Function.Bijective x →
      ∏ i : Fin 3, twoBlockDist 3 2 w (x i) = w * ((1 - w) / 2) ^ 2 := fun x hb ↦ by
    have he := Fintype.prod_bijective x hb _ (twoBlockDist 3 2 w) (fun _ ↦ rfl)
    rw [he, Fin.prod_univ_three]
    simp only [twoBlockDist_apply]; norm_num; ring
  have hcard_bij : (Finset.univ.filter fun x : Fin 3 → Fin 3 ↦ Function.Bijective x).card = 6 := by
    have heq : (Finset.univ.filter fun x : Fin 3 → Fin 3 ↦ Function.Bijective x) =
        Finset.univ.image (fun σ : Equiv.Perm (Fin 3) ↦ (σ : Fin 3 → Fin 3)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hb ↦ ⟨Equiv.ofBijective x hb, rfl⟩, fun ⟨σ, hσ⟩ ↦ hσ ▸ σ.bijective⟩
    rw [heq, Finset.card_image_of_injective _ DFunLike.coe_injective, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
    decide
  have hsum_bij : ∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Fin 3 ↦ Function.Bijective x),
      (-1 : ℝ) * ∏ i : Fin 3, twoBlockDist 3 2 w (x i) =
      -(3 / 2 : ℝ) * w * (1 - w) ^ 2 := by
    have hc : ∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Fin 3 ↦ Function.Bijective x),
        (-1 : ℝ) * ∏ i : Fin 3, twoBlockDist 3 2 w (x i) =
        ∑ _x ∈ Finset.univ.filter (fun x : Fin 3 → Fin 3 ↦ Function.Bijective x),
          ((-1 : ℝ) * (w * ((1 - w) / 2) ^ 2)) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [hprod_bij x (Finset.mem_filter.mp hx).2]
    rw [hc, Finset.sum_const, hcard_bij, nsmul_eq_mul]; ring
  have hdiff3 : gPoly 3 3 2 w - 3 = -(3 / 2 : ℝ) * w * (1 - w) ^ 2 := by
    rw [hdiff, hfilter, hsum_bij]
  linarith

/-- **Counterexample to the un-absoluted `max_{w ∈ [0, 1]} g'(w)` formula in
`\label{eqn:lip-gqll}`** (`sec-list-rec-ub.tex:12`): at `q = 3, L = 3, ℓ = 2`, the un-absoluted
supremum over `[0, 1]` equals `1/2`, strictly smaller than `lipConstG 3 3 2 = 3/2` (attained at
`w = 0`) and failing the Lipschitz bound on `[0, 1]`. -/
theorem lipConstG_ternary_counterexample :
    sSup ((fun w ↦ deriv (gPoly 3 3 2) w) '' Set.Icc 0 1) = 1 / 2 ∧
      lipConstG 3 3 2 = 3 / 2 ∧
      ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
        sSup ((fun w ↦ deriv (gPoly 3 3 2) w) '' Set.Icc 0 1) * |u - v| <
          |gPoly 3 3 2 u - gPoly 3 3 2 v| := by
  have hderiv : ∀ w : ℝ, deriv (gPoly 3 3 2) w = (3 / 2 : ℝ) * (1 - w) * (3 * w - 1) := fun w ↦ by
    have hfun : gPoly 3 3 2 = fun t ↦ 3 - (3 / 2 : ℝ) * t * (1 - t) ^ 2 := funext gPoly_3_3_2_eq
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ ↦ 3 - (3 / 2 : ℝ) * t * (1 - t) ^ 2)
        ((3 / 2 : ℝ) * (1 - w) * (3 * w - 1)) w := by
      have hsq := ((hasDerivAt_const w (1 : ℝ)).fun_sub (hasDerivAt_id' w)).fun_pow 2
      have hmul := ((hasDerivAt_const w (3 / 2 : ℝ)).fun_mul (hasDerivAt_id' w)).fun_mul hsq
      exact ((hasDerivAt_const w (3 : ℝ)).fun_sub hmul).congr_deriv (by norm_num; ring)
    exact hd.deriv
  have hsup : sSup ((fun w ↦ deriv (gPoly 3 3 2) w) '' Set.Icc 0 1) = 1 / 2 := by
    apply le_antisymm
    · refine csSup_le
        ⟨1 / 2, ⟨2 / 3, ⟨by norm_num, by norm_num⟩, by dsimp only; rw [hderiv]; norm_num⟩⟩ ?_
      rintro _ ⟨w, _, rfl⟩
      dsimp only; rw [hderiv]
      nlinarith [sq_nonneg (3 * w - 2)]
    · have hbdd : BddAbove ((fun w ↦ deriv (gPoly 3 3 2) w) '' Set.Icc (0 : ℝ) 1) :=
        ⟨1 / 2, by
          rintro _ ⟨w, _, rfl⟩
          dsimp only; rw [hderiv]; nlinarith [sq_nonneg (3 * w - 2)]⟩
      refine le_csSup hbdd ⟨2 / 3, ⟨by norm_num, by norm_num⟩, ?_⟩
      dsimp only; rw [hderiv]; norm_num
  have hlip : lipConstG 3 3 2 = 3 / 2 := by
    rw [lipConstG_def]
    apply le_antisymm
    · refine csSup_le ⟨|deriv (gPoly 3 3 2) 0|, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      dsimp only; rw [hderiv, abs_le]
      constructor
      · have h1 : 0 ≤ (1 - w) * w := mul_nonneg (sub_nonneg.mpr hw.2) hw.1
        have h2 : w ≤ 1 := hw.2
        nlinarith [sq_nonneg w]
      · nlinarith [sq_nonneg (3 * w - 2)]
    · have hbdd : BddAbove ((fun w ↦ |deriv (gPoly 3 3 2) w|) '' Set.Icc (0 : ℝ) 1) :=
        (isCompact_Icc.image ((continuous_deriv_gPoly 3 3 2).abs)).bddAbove
      refine le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      dsimp only; rw [hderiv]; norm_num
  refine ⟨hsup, hlip, 0, ⟨le_rfl, zero_le_one⟩, 1 / 3, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [hsup, gPoly_3_3_2_eq, gPoly_3_3_2_eq]
  norm_num

end PolynomialsAndThresholds

end Papers.arxiv_2210_07754
