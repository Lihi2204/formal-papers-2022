module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Łazęcka, Bartosz Kołodziejek,
   Jan Mielniczuk, "Analysis of Conditional Randomisation and Permutation schemes with
   application to conditional independence testing", arXiv:2210.01516 (v2),
   https://arxiv.org/abs/2210.01516. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2210_01516.CovarianceOrdering
public import Papers.arxiv_2210_01516.EmpiricalSample
public import Papers.arxiv_2210_01516.ExchangeableRank
public import Papers.arxiv_2210_01516.Preliminaries
public import Papers.arxiv_2210_01516.TableHypergeometricCLT
public import Papers.arxiv_2210_01516.TableHypergeometricMeasure
public import TauCeti.MeasureTheory.Function.TendstoInDistribution

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Conditional Permutation Exact Law and Asymptotic Normality (Theorem 2)

This module develops, under standard Lean axioms, the exact finite-sample and asymptotic
distribution theory for the Conditional Permutation (CP) resampling scheme
(`\label{theorem_permutation}`, `\eqref{perm_i}`–`\eqref{perm_ii}`) in `arXiv:2210.01516v2`.

## Main declarations

* `Papers.arxiv_2210_01516.permTable`, `Papers.arxiv_2210_01516.map_permTable_uniformOn`:
  single-stratum permutation counting lemma identifying the pushforward of the uniform law on
  `Equiv.Perm I` with `tableHypergeomMeasure`.
* `Papers.arxiv_2210_01516.map_stratumCounts_cpResampleMeasure`,
  `Papers.arxiv_2210_01516.cpResampleMeasure_sampleCountXYZ_eq`,
  `Papers.arxiv_2210_01516.cpResampleMeasure_sampleCountXYZ_eq_ite`: Theorem 2(i) establishing
  stratum-wise independence of cell-count tables under `cpResampleMeasure` and the exact
  product hypergeometric PMF `\eqref{perm_i}`.
* `Papers.arxiv_2210_01516.tendstoInDistribution_cpResample_of_isGoodSamplePath`,
  `Papers.arxiv_2210_01516.ae_tendstoInDistribution_cpResample_of_iid`: Theorem 2(ii) proving
  conditional weak convergence of $\sqrt{n}(\hat p^* - \hat p_{ci})$ to
  $\mathcal{N}(0, \Sigma)$ (`cpCovMatrix p`) via Lévy continuity and `charFun_pi`.

## Source correspondence

In `Resampling_CMI_revised.tex` (`arXiv:2210.01516v2`):
* Section 3.1.2, Theorem 2 (`\label{theorem_permutation}`, lines 233–260):
  `map_permTable_uniformOn`, `map_stratumCounts_cpResampleMeasure`,
  `cpResampleMeasure_sampleCountXYZ_eq`, `cpResampleMeasure_sampleCountXYZ_eq_ite`,
  `tendstoInDistribution_cpResample_of_isGoodSamplePath`,
  `ae_tendstoInDistribution_cpResample_of_iid`.
-/

public section

noncomputable section

open Complex Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2210_01516
open scoped Papers.arxiv_2210_01516

/-! ### 1. Single-Stratum Permutation Counting and Theorem 2(i) -/

section Theorem2PartI

/-- Contingency table `permTable x y σ` counting pairs `(x (σ i), y i)` for a permutation
`σ : Equiv.Perm I`. -/
def permTable {I 𝒳 𝒴 : Type*} [Fintype I] [DecidableEq 𝒳] [DecidableEq 𝒴]
    (x : I → 𝒳) (y : I → 𝒴) (σ : Equiv.Perm I) : 𝒳 × 𝒴 → ℕ :=
  fun p ↦ (Finset.univ.filter fun i : I ↦ x (σ i) = p.1 ∧ y i = p.2).card

/-- Definitional unfolding of `permTable`. -/
theorem permTable_def {I 𝒳 𝒴 : Type*} [Fintype I] [DecidableEq 𝒳] [DecidableEq 𝒴]
    (x : I → 𝒳) (y : I → 𝒴) (σ : Equiv.Perm I) :
    permTable x y σ = fun p ↦ (Finset.univ.filter fun i : I ↦ x (σ i) = p.1 ∧ y i = p.2).card :=
  by rfl

/-- Coordinate evaluation of `permTable`. -/
@[simp, grind =]
theorem permTable_apply {I 𝒳 𝒴 : Type*} [Fintype I] [DecidableEq 𝒳] [DecidableEq 𝒴]
    (x : I → 𝒳) (y : I → 𝒴) (σ : Equiv.Perm I) (p : 𝒳 × 𝒴) :
    permTable x y σ p = (Finset.univ.filter fun i : I ↦ x (σ i) = p.1 ∧ y i = p.2).card :=
  by rfl

private lemma sum_permTable_right {I 𝒳 𝒴 : Type*} [Fintype I] [Fintype 𝒴]
    [DecidableEq 𝒳] [DecidableEq 𝒴] (x : I → 𝒳) (y : I → 𝒴) (σ : Equiv.Perm I) (u : 𝒳) :
    ∑ v : 𝒴, permTable x y σ (u, v) = (Finset.univ.filter fun i : I ↦ x i = u).card := by
  classical
  simp_rw [permTable_apply]
  have hfib : (Finset.univ.filter fun i : I ↦ x (σ i) = u).card =
      ∑ v : 𝒴, (Finset.univ.filter fun i : I ↦ x (σ i) = u ∧ y i = v).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun i : I ↦ x (σ i) = u) (t := Finset.univ)
      (f := y) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ ↦ congrArg Finset.card ?_
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hfib]
  exact Finset.card_bij (fun i _ ↦ σ i)
    (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun j hj ↦ ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩)

private lemma sum_permTable_left {I 𝒳 𝒴 : Type*} [Fintype I] [Fintype 𝒳]
    [DecidableEq 𝒳] [DecidableEq 𝒴] (x : I → 𝒳) (y : I → 𝒴) (σ : Equiv.Perm I) (v : 𝒴) :
    ∑ u : 𝒳, permTable x y σ (u, v) = (Finset.univ.filter fun i : I ↦ y i = v).card := by
  classical
  simp_rw [permTable_apply]
  have hfib : (Finset.univ.filter fun i : I ↦ y i = v).card =
      ∑ u : 𝒳, (Finset.univ.filter fun i : I ↦ x (σ i) = u ∧ y i = v).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun i : I ↦ y i = v) (t := Finset.univ)
      (f := fun i ↦ x (σ i)) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ congrArg Finset.card ?_
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  exact hfib.symm

private lemma validTable_permTable {I 𝒳 𝒴 : Type*} [Fintype I] [Fintype 𝒳] [Fintype 𝒴]
    [DecidableEq 𝒳] [DecidableEq 𝒴] (x : I → 𝒳) (y : I → 𝒴) (σ : Equiv.Perm I) :
    validTable (fun u ↦ (Finset.univ.filter fun i : I ↦ x i = u).card)
      (fun v ↦ (Finset.univ.filter fun i : I ↦ y i = v).card) (permTable x y σ) :=
  (validTable_iff _ _ _).mpr
    ⟨fun u ↦ sum_permTable_right x y σ u, fun v ↦ sum_permTable_left x y σ v⟩

private def fiberPermSubgroup {I α : Type*} (f : I → α) : Subgroup (Equiv.Perm I) where
  carrier := {g : Equiv.Perm I | ∀ i : I, f (g i) = f i}
  mul_mem' {g₁ g₂} h₁ h₂ i := by simpa [Equiv.Perm.mul_apply, h₂ i] using h₁ (g₂ i)
  one_mem' _ := rfl
  inv_mem' {g} h i := by
    have h0 := congrArg f (g.apply_symm_apply i)
    exact (h (g.symm i)).symm.trans h0

private lemma fiberPerm_fwd_val {I α : Type*} {f : I → α}
    (φ : ∀ u : α, Equiv.Perm {i : I // f i = u}) {u : α} (i : I) (hi : f i = u) :
    (φ (f i) ⟨i, rfl⟩).1 = (φ u ⟨i, hi⟩).1 := by
  subst hi; rfl

private lemma fiberPerm_inv_val {I α : Type*} {f : I → α}
    (φ : ∀ u : α, Equiv.Perm {i : I // f i = u}) {u : α} (i : I) (hi : f i = u) :
    ((φ (f i))⁻¹ ⟨i, rfl⟩).1 = ((φ u)⁻¹ ⟨i, hi⟩).1 := by
  subst hi; rfl

private def fiberPermSubgroupMulEquiv {I α : Type*} (f : I → α) :
    fiberPermSubgroup f ≃* ∀ u : α, Equiv.Perm {i : I // f i = u} where
  toFun g u :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨g.1 i, (g.2 i).trans hi⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨g.1⁻¹ i, ((g⁻¹).2 i).trans hi⟩
      left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (g.1.symm_apply_apply i)
      right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (g.1.apply_symm_apply i) }
  invFun φ :=
    ⟨{ toFun := fun i ↦ (φ (f i) ⟨i, rfl⟩).1
       invFun := fun i ↦ ((φ (f i))⁻¹ ⟨i, rfl⟩).1
       left_inv := fun i ↦ by
         dsimp only
         rw [fiberPerm_inv_val φ (φ (f i) ⟨i, rfl⟩).1 (φ (f i) ⟨i, rfl⟩).2]
         exact congrArg Subtype.val ((φ (f i)).symm_apply_apply ⟨i, rfl⟩)
       right_inv := fun i ↦ by
         dsimp only
         rw [fiberPerm_fwd_val φ ((φ (f i))⁻¹ ⟨i, rfl⟩).1 ((φ (f i))⁻¹ ⟨i, rfl⟩).2]
         exact congrArg Subtype.val ((φ (f i)).apply_symm_apply ⟨i, rfl⟩) },
     fun i ↦ (φ (f i) ⟨i, rfl⟩).2⟩
  left_inv _ := by ext; rfl
  right_inv φ := by
    funext u
    refine Equiv.Perm.ext fun ⟨i, hi⟩ ↦ Subtype.ext ?_
    exact fiberPerm_fwd_val φ i hi
  map_mul' _ _ := by ext; rfl

private lemma natCard_fiberPermSubgroup {I α : Type*} [Fintype I]
    [Fintype α] [DecidableEq α] (f : I → α) :
    Nat.card (fiberPermSubgroup f) =
      ∏ u : α, (Finset.univ.filter fun i : I ↦ f i = u).card.factorial := by
  classical
  let _ : Fintype (fiberPermSubgroup f) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (fiberPermSubgroupMulEquiv f).toEquiv,
    Fintype.card_pi]
  exact Finset.prod_congr rfl fun u _ ↦ by rw [Fintype.card_perm, Fintype.card_subtype]

private lemma card_fiber_of_sigma_equiv {I α : Type*} [Fintype I] [DecidableEq α]
    {c : α → ℕ} (e : I ≃ Σ u : α, Fin (c u)) (u : α) :
    (Finset.univ.filter fun i : I ↦ (e i).1 = u).card = c u := by
  rw [← Fintype.card_subtype]
  refine (Fintype.card_congr ?_).trans (Fintype.card_fin (c u))
  exact
    { toFun := fun ⟨i, hi⟩ ↦ Fin.cast (congrArg c hi) (e i).2
      invFun := fun m ↦ ⟨e.symm ⟨u, m⟩, congrArg Sigma.fst (e.apply_symm_apply ⟨u, m⟩)⟩
      left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext <| by
        change e.symm ⟨u, Fin.cast (congrArg c hi) (e i).2⟩ = i
        apply e.injective
        rw [e.apply_symm_apply]
        have hcast : ∀ (q : Σ u', Fin (c u')) (hq : q.1 = u),
            (⟨u, Fin.cast (congrArg c hq) q.2⟩ : Σ u', Fin (c u')) = q := by
          rintro ⟨_, _⟩ rfl; rfl
        exact hcast (e i) hi
      right_inv := fun m ↦ Fin.ext <| by
        have hp : e (e.symm ⟨u, m⟩) = ⟨u, m⟩ := e.apply_symm_apply ⟨u, m⟩
        simpa using congrArg (fun q : Σ u', Fin (c u') ↦ (q.2 : ℕ)) hp }

private lemma subtype_val_equiv_congr {I α : Type*} {f g : I → α}
    (e : ∀ a, {i : I // f i = a} ≃ {j : I // g j = a})
    {a b : α} (hab : a = b) (i : I) (hfa : f i = a) (hfb : f i = b) :
    (e a ⟨i, hfa⟩).1 = (e b ⟨i, hfb⟩).1 := by
  subst hab; rfl

private lemma subtype_val_equiv_symm_congr {I α : Type*} {f g : I → α}
    (e : ∀ a, {i : I // f i = a} ≃ {j : I // g j = a})
    {a b : α} (hab : a = b) (j : I) (hga : g j = a) (hgb : g j = b) :
    ((e a).symm ⟨j, hga⟩).1 = ((e b).symm ⟨j, hgb⟩).1 := by
  subst hab; rfl

private lemma exists_perm_of_validTable {I 𝒳 𝒴 : Type*} [Fintype I]
    [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    (x : I → 𝒳) (y : I → 𝒴) {k : 𝒳 × 𝒴 → ℕ}
    (hk : validTable (fun u ↦ (Finset.univ.filter fun i : I ↦ x i = u).card)
      (fun v ↦ (Finset.univ.filter fun i : I ↦ y i = v).card) k) :
    ∃ σ : Equiv.Perm I, permTable x y σ = k := by
  classical
  have hk' := (validTable_iff _ _ _).mp hk
  let C := Σ (u : 𝒳) (v : 𝒴), Fin (k (u, v))
  have heX_u (u : 𝒳) : {i : I // x i = u} ≃ Σ v : 𝒴, Fin (k (u, v)) := by
    refine Fintype.equivOfCardEq ?_
    rw [Fintype.card_subtype, Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    exact (hk'.1 u).symm
  have heY_v (v : 𝒴) : {i : I // y i = v} ≃ Σ u : 𝒳, Fin (k (u, v)) := by
    refine Fintype.equivOfCardEq ?_
    rw [Fintype.card_subtype, Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    exact (hk'.2 v).symm
  let eSwap : (Σ v : 𝒴, Σ u : 𝒳, Fin (k (u, v))) ≃ C :=
    { toFun := fun ⟨v, u, m⟩ ↦ ⟨u, v, m⟩
      invFun := fun ⟨u, v, m⟩ ↦ ⟨v, u, m⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  let eX : I ≃ C := (Equiv.sigmaFiberEquiv x).symm.trans (Equiv.sigmaCongrRight heX_u)
  let eY : I ≃ C :=
    ((Equiv.sigmaFiberEquiv y).symm.trans (Equiv.sigmaCongrRight heY_v)).trans eSwap
  have heX_fst (i : I) : (eX i).1 = x i := rfl
  have heY_snd (i : I) : (eY i).2.1 = y i := rfl
  let σ₀ : Equiv.Perm I := eY.trans eX.symm
  have hxσ (i : I) : x (σ₀ i) = (eY i).1 :=
    (heX_fst (σ₀ i)).symm.trans (congrArg Sigma.fst (eX.apply_symm_apply (eY i)))
  let eC : C ≃ Σ p : 𝒳 × 𝒴, Fin (k p) :=
    { toFun := fun q ↦ ⟨(q.1, q.2.1), q.2.2⟩
      invFun := fun q ↦ ⟨q.1.1, q.1.2, q.2⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  refine ⟨σ₀, funext fun p ↦ ?_⟩
  rw [permTable_apply]
  have hcard := card_fiber_of_sigma_equiv (eY.trans eC) p
  rw [← hcard]
  congr 1; ext i
  simp [eC, hxσ i, heY_snd i, Prod.ext_iff]

private lemma perm_factor_of_permTable_eq {I 𝒳 𝒴 : Type*} [Fintype I]
    [DecidableEq 𝒳] [DecidableEq 𝒴] (x : I → 𝒳) (y : I → 𝒴)
    {σ σ₀ : Equiv.Perm I} (h : permTable x y σ = permTable x y σ₀) :
    ∃ (τ : fiberPermSubgroup x) (ρ : fiberPermSubgroup y), τ.1 * σ₀ * ρ.1⁻¹ = σ := by
  classical
  have hcard (p : 𝒳 × 𝒴) :
      Fintype.card {i : I // x (σ i) = p.1 ∧ y i = p.2} =
        Fintype.card {i : I // x (σ₀ i) = p.1 ∧ y i = p.2} := by
    simp only [Fintype.card_subtype]
    exact congrFun h p
  let e (p : 𝒳 × 𝒴) :
      {i : I // (x (σ i), y i) = p} ≃ {j : I // (x (σ₀ j), y j) = p} :=
    (Equiv.subtypeEquivRight fun _ ↦ Prod.ext_iff).trans
      ((Fintype.equivOfCardEq (hcard p)).trans
        (Equiv.subtypeEquivRight fun j ↦
          (Prod.ext_iff (x := (x (σ₀ j), y j)) (y := p)).symm))
  let ρ₀ : Equiv.Perm I :=
    { toFun := fun j ↦ ((e (x (σ₀ j), y j)).symm ⟨j, rfl⟩).1
      invFun := fun i ↦ (e (x (σ i), y i) ⟨i, rfl⟩).1
      left_inv := fun j ↦ by
        dsimp only
        set k := ((e (x (σ₀ j), y j)).symm ⟨j, rfl⟩).1
        have hp : (x (σ k), y k) = (x (σ₀ j), y j) :=
          ((e (x (σ₀ j), y j)).symm ⟨j, rfl⟩).2
        rw [subtype_val_equiv_congr e hp k rfl hp]
        exact congrArg Subtype.val ((e (x (σ₀ j), y j)).apply_symm_apply ⟨j, rfl⟩)
      right_inv := fun i ↦ by
        dsimp only
        set k := (e (x (σ i), y i) ⟨i, rfl⟩).1
        have hp : (x (σ₀ k), y k) = (x (σ i), y i) := (e (x (σ i), y i) ⟨i, rfl⟩).2
        rw [subtype_val_equiv_symm_congr e hp k rfl hp]
        exact congrArg Subtype.val ((e (x (σ i), y i)).symm_apply_apply ⟨i, rfl⟩) }
  have hρ₀_prop (j : I) : (x (σ (ρ₀ j)), y (ρ₀ j)) = (x (σ₀ j), y j) :=
    ((e (x (σ₀ j), y j)).symm ⟨j, rfl⟩).2
  have hρ₀_y : ρ₀ ∈ fiberPermSubgroup y := fun j ↦ congrArg Prod.snd (hρ₀_prop j)
  let τ₀ : Equiv.Perm I := σ * ρ₀ * σ₀⁻¹
  have hτ₀_x : τ₀ ∈ fiberPermSubgroup x := fun i ↦ by
    change x (σ (ρ₀ (σ₀⁻¹ i))) = x i
    have h1 : x (σ (ρ₀ (σ₀⁻¹ i))) = x (σ₀ (σ₀⁻¹ i)) :=
      congrArg Prod.fst (hρ₀_prop (σ₀⁻¹ i))
    rw [h1]
    simp
  refine ⟨⟨τ₀, hτ₀_x⟩, ⟨ρ₀, hρ₀_y⟩, ?_⟩
  ext i
  simp [τ₀]

private lemma card_filter_permTable_eq_of_valid {I 𝒳 𝒴 : Type*} [Fintype I] [DecidableEq I]
    [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    (x : I → 𝒳) (y : I → 𝒴) {k : 𝒳 × 𝒴 → ℕ}
    (hk : validTable (fun u ↦ (Finset.univ.filter fun i : I ↦ x i = u).card)
      (fun v ↦ (Finset.univ.filter fun i : I ↦ y i = v).card) k) :
    (Finset.univ.filter fun σ : Equiv.Perm I ↦ permTable x y σ = k).card *
        ∏ p : 𝒳 × 𝒴, (k p).factorial =
      (∏ u : 𝒳, (Finset.univ.filter fun i : I ↦ x i = u).card.factorial) *
        (∏ v : 𝒴, (Finset.univ.filter fun i : I ↦ y i = v).card.factorial) := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := exists_perm_of_validTable x y hk
  let GX := fiberPermSubgroup x
  let GY := fiberPermSubgroup y
  let _ : Fintype GX := Fintype.ofFinite _
  let _ : Fintype GY := Fintype.ofFinite _
  let Sk : Finset (Equiv.Perm I) :=
    Finset.univ.filter fun σ : Equiv.Perm I ↦ permTable x y σ = k
  let Φ : GX × GY → Equiv.Perm I := fun q ↦ q.1.1 * σ₀ * q.2.1⁻¹
  have hΦ_mem : ∀ q ∈ (Finset.univ : Finset (GX × GY)), Φ q ∈ Sk := fun q _ ↦ by
    simp only [Sk, Finset.mem_filter, Finset.mem_univ, true_and, ← hσ₀]
    ext ⟨u, v⟩
    simp only [permTable_apply]
    refine Finset.card_bij (fun i _ ↦ q.2.1⁻¹ i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ q.2.1⁻¹.injective h) (fun j hj ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨(q.1.2 (σ₀ (q.2.1⁻¹ i))).symm.trans hi.1, (q.2⁻¹.2 i).trans hi.2⟩
    · refine ⟨q.2.1 j, ?_, q.2.1.symm_apply_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hq1 : x (Φ q (q.2.1 j)) = x (σ₀ j) := by
        simpa [Φ, Equiv.Perm.mul_apply] using q.1.2 (σ₀ j)
      exact ⟨hq1.trans hj.1, (q.2.2 j).trans hj.2⟩
  have hfib_sum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (GX × GY)))
    (t := Sk) (f := Φ) hΦ_mem
  have hcard_base : (Finset.univ.filter fun q : GX × GY ↦ Φ q = σ₀).card =
      ∏ p : 𝒳 × 𝒴, (k p).factorial := by
    let H := fiberPermSubgroup (fun i : I ↦ (x (σ₀ i), y i))
    let _ : Fintype H := Fintype.ofFinite _
    have hcardH : Fintype.card H = ∏ p : 𝒳 × 𝒴, (k p).factorial := by
      rw [← Nat.card_eq_fintype_card, natCard_fiberPermSubgroup]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [← hσ₀, permTable_apply]
      exact congrArg (Nat.factorial ∘ Finset.card) (Finset.filter_congr fun _ _ ↦ Prod.ext_iff)
    rw [← hcardH, ← Finset.card_univ]
    refine Finset.card_bij (fun q _ ↦ ⟨q.2.1, fun i ↦ ?_⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
      (fun ρ _ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Φ] at ‹q ∈ _›
      have hτ : q.1.1 = σ₀ * q.2.1 * σ₀⁻¹ := by
        have := congrArg (· * q.2.1) ‹q.1.1 * σ₀ * q.2.1⁻¹ = σ₀›
        simpa [mul_assoc] using congrArg (· * σ₀⁻¹) this
      exact Prod.ext (by simpa [hτ, Equiv.Perm.mul_apply] using q.1.2 (σ₀ i)) (q.2.2 i)
    · have h2 : q₁.2 = q₂.2 := Subtype.ext (congrArg (fun r : H ↦ r.1) heq)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Φ] at hq₁ hq₂
      have h1 : q₁.1 = q₂.1 := Subtype.ext (mul_right_cancel (mul_right_cancel
        (by rw [← h2] at hq₂; exact hq₁.trans hq₂.symm)))
      exact Prod.ext h1 h2
    · let τ₀ : Equiv.Perm I := σ₀ * ρ.1 * σ₀⁻¹
      have hτ₀ : τ₀ ∈ fiberPermSubgroup x := fun j ↦ by
        simpa [τ₀, Equiv.Perm.mul_apply] using congrArg Prod.fst (ρ.2 (σ₀⁻¹ j))
      have hρy : ρ.1 ∈ fiberPermSubgroup y := fun i ↦ congrArg Prod.snd (ρ.2 i)
      refine ⟨(⟨τ₀, hτ₀⟩, ⟨ρ.1, hρy⟩), ?_, Subtype.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Φ]
      ext i; simp [τ₀]
  have hcard_fib : ∀ σ ∈ Sk,
      (Finset.univ.filter fun q : GX × GY ↦ Φ q = σ).card = ∏ p : 𝒳 × 𝒴, (k p).factorial := by
    intro σ hσ
    simp only [Sk, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    obtain ⟨τ₀, ρ₀, hσ_eq⟩ := perm_factor_of_permTable_eq x y (hσ.trans hσ₀.symm)
    rw [← hcard_base]
    refine Finset.card_bij (fun q _ ↦ (τ₀⁻¹ * q.1, ρ₀⁻¹ * q.2))
      (fun q hq ↦ ?_) (fun _ _ _ _ heq ↦ ?_) (fun q hq ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Φ] at hq ⊢
      rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul, Subgroup.coe_inv,
        _root_.mul_inv_rev, inv_inv]
      calc
        (τ₀.1⁻¹ * q.1.1) * σ₀ * (q.2.1⁻¹ * ρ₀.1)
            = τ₀.1⁻¹ * (q.1.1 * σ₀ * q.2.1⁻¹) * ρ₀.1 := by group
        _ = τ₀.1⁻¹ * (τ₀.1 * σ₀ * ρ₀.1⁻¹) * ρ₀.1 := by rw [hq, ← hσ_eq]
        _ = σ₀ := by group
    · rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Prod.ext (mul_left_cancel h1) (mul_left_cancel h2)
    · refine ⟨(τ₀ * q.1, ρ₀ * q.2), ?_, by ext <;> simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Φ] at hq ⊢
      rw [Subgroup.coe_mul, Subgroup.coe_mul, _root_.mul_inv_rev]
      calc
        (τ₀.1 * q.1.1) * σ₀ * (q.2.1⁻¹ * ρ₀.1⁻¹)
            = τ₀.1 * (q.1.1 * σ₀ * q.2.1⁻¹) * ρ₀.1⁻¹ := by group
        _ = τ₀.1 * σ₀ * ρ₀.1⁻¹ := by rw [hq]
        _ = σ := hσ_eq
  have hcard_prod : (Finset.univ : Finset (GX × GY)).card =
      (∏ u : 𝒳, (Finset.univ.filter fun i : I ↦ x i = u).card.factorial) *
        (∏ v : 𝒴, (Finset.univ.filter fun i : I ↦ y i = v).card.factorial) := by
    rw [Finset.card_univ, Fintype.card_prod, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, natCard_fiberPermSubgroup, natCard_fiberPermSubgroup]
  rw [hcard_prod] at hfib_sum
  rw [Finset.sum_congr rfl hcard_fib, Finset.sum_const, smul_eq_mul] at hfib_sum
  exact hfib_sum.symm

/-- Single-stratum permutation counting lemma: the pushforward of `uniformOn Set.univ` on
`Equiv.Perm I` under `permTable x y` equals `tableHypergeomMeasure` with row marginals given by
the `x`-counts and column marginals given by the `y`-counts. -/
theorem map_permTable_uniformOn
    {I 𝒳 𝒴 : Type*} [Fintype I] [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    [MeasurableSpace (Equiv.Perm I)] [DiscreteMeasurableSpace (Equiv.Perm I)]
    (x : I → 𝒳) (y : I → 𝒴) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (Equiv.Perm I))).map (permTable x y) =
      tableHypergeomMeasure
        (fun u ↦ (Finset.univ.filter fun i : I ↦ x i = u).card)
        (fun v ↦ (Finset.univ.filter fun i : I ↦ y i = v).card) := by
  classical
  let a : 𝒳 → ℕ := fun u ↦ (Finset.univ.filter fun i : I ↦ x i = u).card
  let b : 𝒴 → ℕ := fun v ↦ (Finset.univ.filter fun i : I ↦ y i = v).card
  apply Measure.ext_of_singleton; intro k
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
    tableHypergeomMeasure_singleton]
  let Sk : Finset (Equiv.Perm I) :=
    Finset.univ.filter fun σ : Equiv.Perm I ↦ permTable x y σ = k
  have hpre : permTable x y ⁻¹' {k} = (Sk : Set (Equiv.Perm I)) := by
    ext σ; simp [Sk]
  rw [hpre, ← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Measure.uniformOfFinset_apply, Finset.card_univ, Fintype.card_perm]
  have hfilt (d : DecidablePred (· ∈ (Sk : Set (Equiv.Perm I)))) :
      (@Finset.filter _ (· ∈ (Sk : Set (Equiv.Perm I))) d Finset.univ).card = Sk.card := by
    congr 1; ext σ; simp
  have hsum_a : ∑ u : 𝒳, a u = Fintype.card I := by
    simpa [a] using (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset I))
      (t := Finset.univ) (f := x) (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [hfilt _, ← hsum_a]
  change _ = tableHypergeomWeight a b k
  rw [tableHypergeomWeight_def]
  by_cases hk : validTable a b k
  · have hcnt := card_filter_permTable_eq_of_valid x y hk
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ((validTable_iff a b k).mp hk) h]
    rw [ENNReal.div_eq_div_iff
      (mul_ne_zero (by exact_mod_cast (Nat.factorial_pos _).ne') <|
        Finset.prod_ne_zero_iff.mpr fun u _ ↦
          Finset.prod_ne_zero_iff.mpr fun v _ ↦ by exact_mod_cast (Nat.factorial_pos _).ne')
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.prod_ne_top fun _ _ ↦ ENNReal.natCast_ne_top _))
      (by exact_mod_cast (Nat.factorial_pos _).ne')
      (ENNReal.natCast_ne_top _)]
    have hprod_k : ∏ u : 𝒳, ∏ v : 𝒴, ((k (u, v)).factorial : ℝ≥0∞) =
        ((∏ p : 𝒳 × 𝒴, (k p).factorial : ℕ) : ℝ≥0∞) := by
      push_cast; exact (Fintype.prod_prod_type fun p : 𝒳 × 𝒴 ↦ ((k p).factorial : ℝ≥0∞)).symm
    rw [hprod_k]
    norm_cast
    calc
      ((∑ x, a x).factorial * ∏ p : 𝒳 × 𝒴, (k p).factorial) * Sk.card
          = (∑ x, a x).factorial * (Sk.card * ∏ p : 𝒳 × 𝒴, (k p).factorial) := by ring
      _ = (∑ x, a x).factorial * ((∏ x, (a x).factorial) * ∏ y, (b y).factorial) := by
          rw [hcnt]
  · have hemp : Sk = ∅ := Finset.filter_eq_empty_iff.mpr fun σ _ hσ ↦
      hk (hσ ▸ validTable_permTable x y σ)
    rw [hemp, ite_eq_right_iff.mpr fun h ↦ absurd ((validTable_iff a b k).mpr h) hk]
    simp

/-- **Theorem 2(i) (`\label{theorem_permutation}`, stratum-wise independence)**: under
`cpResampleMeasure sample`, the per-stratum cell-count tables
`z ↦ (xy ↦ sampleCountXYZ s xy.1 xy.2 z)` follow the product of contingency-table hypergeometric
measures across `z : 𝒵`. -/
theorem map_stratumCounts_cpResampleMeasure
    {n : ℕ} {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    [DecidableEq 𝒳] [DecidableEq 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) :
    (cpResampleMeasure sample).map
        (fun s (z : 𝒵) (xy : 𝒳 × 𝒴) ↦ sampleCountXYZ s xy.1 xy.2 z) =
      Measure.pi fun z : 𝒵 ↦
        tableHypergeomMeasure (fun x ↦ sampleCountXZ sample x z)
          (fun y ↦ sampleCountYZ sample y z) := by
  classical
  let zFun : Fin n → 𝒵 := fun i ↦ (sample i).2.2
  let H := stratumPerms zFun
  let I_z (z : 𝒵) := {i : Fin n // zFun i = z}
  let _ : ∀ z : 𝒵, IsProbabilityMeasure (tableHypergeomMeasure
      (fun x ↦ sampleCountXZ sample x z) (fun y ↦ sampleCountYZ sample y z)) :=
    fun z ↦ isProbabilityMeasure_tableHypergeomMeasure _ _
      (by rw [sum_sampleCountXZ, sum_sampleCountYZ])
  let F : (Fin n → 𝒳 × 𝒴 × 𝒵) → 𝒵 → 𝒳 × 𝒴 → ℕ :=
    fun s z xy ↦ sampleCountXYZ s xy.1 xy.2 z
  apply Measure.ext_of_singleton; intro K
  have hpre : F ⁻¹' {K} = {s : Fin n → 𝒳 × 𝒴 × 𝒵 | F s = K} := rfl
  rw [Measure.map_apply (measurable_of_countable F) (measurableSet_singleton K), hpre]
  conv_rhs => rw [← Set.univ_pi_singleton, Measure.pi_pi]
  rw [cpResampleMeasure_eq_sum_dirac, _root_.smul_apply, ← Measure.sum_fintype,
    Measure.sum_apply _ MeasurableSet.of_discrete, tsum_fintype]
  simp only [Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, smul_eq_mul, Finset.sum_boole]
  have hcard_H : Fintype.card H = ∏ z : 𝒵, Fintype.card (Equiv.Perm (I_z z)) := by
    rw [Fintype.card_congr (stratumPermsMulEquiv zFun).toEquiv, Fintype.card_pi]
  have hperm_eq (g : H) : F (applyStratumPerm sample g.1) = K ↔
      ∀ z : 𝒵, permTable (fun i : I_z z ↦ (sample i.1).1) (fun i : I_z z ↦ (sample i.1).2.1)
        (stratumPermsMulEquiv zFun g z) = K z := by
    have hcell (z : 𝒵) (x : 𝒳) (y : 𝒴) :
        F (applyStratumPerm sample g.1) z (x, y) =
          permTable (fun i : I_z z ↦ (sample i.1).1) (fun i : I_z z ↦ (sample i.1).2.1)
            (stratumPermsMulEquiv zFun g z) (x, y) := by
      have hcoe (k : I_z z) :
          ((stratumPermsMulEquiv zFun g z k : I_z z) : Fin n) = g.1 k.1 :=
        stratumPermsMulEquiv_apply_coe zFun g z k
      simp only [F, permTable_apply, sampleCountXYZ_eq_card_filter]
      refine Finset.card_bij (fun i hi ↦ ⟨i, ?_⟩)
        (fun i hi ↦ ?_) (fun _ _ _ _ heq ↦ congrArg Subtype.val heq) (fun j hj ↦ ?_)
      · have hi' := congrArg (fun w : 𝒳 × 𝒴 × 𝒵 ↦ w.2.2) (Finset.mem_filter.mp hi).2
        rwa [applyStratumPerm_apply] at hi'
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, applyStratumPerm_apply,
          Prod.mk.injEq] at hi ⊢
        rw [hcoe]
        exact ⟨hi.1, hi.2.1⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [hcoe] at hj
        refine ⟨j.1, ?_, Subtype.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, applyStratumPerm_apply,
          Prod.mk.injEq]
        exact ⟨hj.1, hj.2, j.2⟩
    refine ⟨fun h z ↦ funext fun ⟨x, y⟩ ↦ ?_, fun h ↦ funext fun z ↦ funext fun ⟨x, y⟩ ↦ ?_⟩
    · exact (hcell z x y).symm.trans (congrFun (congrFun h z) (x, y))
    · exact (hcell z x y).trans (congrFun (h z) (x, y))
  have hfilter_card :
      (Finset.univ.filter fun g : H ↦ F (applyStratumPerm sample g.1) = K).card =
        ∏ z : 𝒵, (Finset.univ.filter fun σ : Equiv.Perm (I_z z) ↦
          permTable (fun i : I_z z ↦ (sample i.1).1) (fun i : I_z z ↦ (sample i.1).2.1) σ =
            K z).card := by
    simp_rw [← Fintype.card_subtype]
    have heq_sub : {g : H // F (applyStratumPerm sample g.1) = K} ≃
        ∀ z : 𝒵, {σ : Equiv.Perm (I_z z) //
          permTable (fun i : I_z z ↦ (sample i.1).1) (fun i : I_z z ↦ (sample i.1).2.1) σ =
            K z} :=
      { toFun := fun ⟨g, hg⟩ z ↦ ⟨stratumPermsMulEquiv zFun g z, (hperm_eq g).mp hg z⟩
        invFun := fun φ ↦
          ⟨(stratumPermsMulEquiv zFun).symm (fun z ↦ (φ z).1),
            (hperm_eq _).mpr fun z ↦ by simpa using (φ z).2⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp)
        right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext (by simp) }
    rw [Fintype.card_congr heq_sub, Fintype.card_pi]
  rw [hcard_H, hfilter_card]
  push_cast
  rw [ENNReal.prod_inv_distrib
      (fun _ _ _ _ _ ↦ Or.inl (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun z _ ↦ ?_
  let _ : MeasurableSpace (Equiv.Perm (I_z z)) := ⊤
  have hsing := congrArg (fun μ : Measure (𝒳 × 𝒴 → ℕ) ↦ μ {K z})
    (map_permTable_uniformOn (fun i : I_z z ↦ (sample i.1).1)
      (fun i : I_z z ↦ (sample i.1).2.1))
  have ha_eq : (fun u : 𝒳 ↦ (Finset.univ.filter fun i : I_z z ↦ (sample i.1).1 = u).card) =
      fun x ↦ sampleCountXZ sample x z := funext fun x ↦ by
    rw [sampleCountXZ_eq_card_filter]
    refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hi, i.2⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j, hj.2⟩, by simpa using hj.1, rfl⟩
  have hb_eq : (fun v : 𝒴 ↦ (Finset.univ.filter fun i : I_z z ↦ (sample i.1).2.1 = v).card) =
      fun y ↦ sampleCountYZ sample y z := funext fun y ↦ by
    rw [sampleCountYZ_eq_card_filter]
    refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hi, i.2⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j, hj.2⟩, by simpa using hj.1, rfl⟩
  rw [ha_eq, hb_eq, Measure.map_apply Measurable.of_discrete (measurableSet_singleton (K z))]
    at hsing
  let S_z : Finset (Equiv.Perm (I_z z)) :=
    Finset.univ.filter fun σ : Equiv.Perm (I_z z) ↦
      permTable (fun i : I_z z ↦ (sample i.1).1) (fun i : I_z z ↦ (sample i.1).2.1) σ = K z
  have hpre_z : permTable (fun i : I_z z ↦ (sample i.1).1)
      (fun i : I_z z ↦ (sample i.1).2.1) ⁻¹' {K z} = (S_z : Set (Equiv.Perm (I_z z))) := by
    ext σ; simp [S_z]
  rw [hpre_z, ← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Measure.uniformOfFinset_apply, Finset.card_univ] at hsing
  have hfilt_z (d : DecidablePred (· ∈ (S_z : Set (Equiv.Perm (I_z z))))) :
      (@Finset.filter _ (· ∈ (S_z : Set (Equiv.Perm (I_z z)))) d Finset.univ).card =
        S_z.card := by
    congr 1; ext σ; simp
  rw [hfilt_z _] at hsing
  simpa [S_z, div_eq_mul_inv, mul_comm] using hsing

/-- **Theorem 2(i) (`\label{theorem_permutation}`, `\eqref{perm_i}`)**: exact conditional joint
PMF of the resampled count vector `(n \hat p^*(x, y, z))` under `cpResampleMeasure sample`. -/
theorem cpResampleMeasure_sampleCountXYZ_eq
    {n : ℕ} {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (k : 𝒳 × 𝒴 × 𝒵 → ℕ) :
    cpResampleMeasure sample {s | (fun w ↦ sampleCountXYZ s w.1 w.2.1 w.2.2) = k} =
      ∏ z : 𝒵, tableHypergeomWeight (fun x ↦ sampleCountXZ sample x z)
        (fun y ↦ sampleCountYZ sample y z) (fun xy ↦ k (xy.1, xy.2, z)) := by
  classical
  let F : (Fin n → 𝒳 × 𝒴 × 𝒵) → 𝒵 → 𝒳 × 𝒴 → ℕ :=
    fun s z xy ↦ sampleCountXYZ s xy.1 xy.2 z
  let K : 𝒵 → 𝒳 × 𝒴 → ℕ := fun z xy ↦ k (xy.1, xy.2, z)
  have hpre : {s : Fin n → 𝒳 × 𝒴 × 𝒵 | (fun w ↦ sampleCountXYZ s w.1 w.2.1 w.2.2) = k} =
      F ⁻¹' {K} := by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, F, K]
    refine ⟨fun h ↦ funext fun z ↦ funext fun ⟨x, y⟩ ↦ congrFun h (x, y, z),
      fun h ↦ funext fun ⟨x, y, z⟩ ↦ congrFun (congrFun h z) (x, y)⟩
  let _ : ∀ z : 𝒵, IsProbabilityMeasure (tableHypergeomMeasure
      (fun x ↦ sampleCountXZ sample x z) (fun y ↦ sampleCountYZ sample y z)) :=
    fun z ↦ isProbabilityMeasure_tableHypergeomMeasure _ _
      (by rw [sum_sampleCountXZ, sum_sampleCountYZ])
  rw [hpre, ← Measure.map_apply (measurable_of_countable F) (measurableSet_singleton K),
    map_stratumCounts_cpResampleMeasure, ← Set.univ_pi_singleton, Measure.pi_pi]
  refine Finset.prod_congr rfl fun z _ ↦ tableHypergeomMeasure_singleton _ _ _

/-- Verbatim factorial-ratio form of `\eqref{perm_i}` matching `Resampling_CMI_revised.tex:239`. -/
theorem cpResampleMeasure_sampleCountXYZ_eq_ite
    {n : ℕ} {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (k : 𝒳 × 𝒴 × 𝒵 → ℕ) :
    cpResampleMeasure sample {s | (fun w ↦ sampleCountXYZ s w.1 w.2.1 w.2.2) = k} =
      if (∀ x z, ∑ y, k (x, y, z) = sampleCountXZ sample x z) ∧
          (∀ y z, ∑ x, k (x, y, z) = sampleCountYZ sample y z) then
        ∏ z : 𝒵,
          ((∏ x : 𝒳, ((sampleCountXZ sample x z).factorial : ℝ≥0∞)) *
              (∏ y : 𝒴, ((sampleCountYZ sample y z).factorial : ℝ≥0∞))) /
            (((sampleCountZ sample z).factorial : ℝ≥0∞) *
              ∏ x : 𝒳, ∏ y : 𝒴, ((k (x, y, z)).factorial : ℝ≥0∞))
      else 0 := by
  rw [cpResampleMeasure_sampleCountXYZ_eq]
  split_ifs with hvalid
  · refine Finset.prod_congr rfl fun z _ ↦ ?_
    rw [tableHypergeomWeight_def,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨fun x ↦ hvalid.1 x z, fun y ↦ hvalid.2 y z⟩ h,
      sum_sampleCountXZ]
  · have hnot : ∃ z : 𝒵, ¬ ((∀ x, ∑ y, k (x, y, z) = sampleCountXZ sample x z) ∧
        (∀ y, ∑ x, k (x, y, z) = sampleCountYZ sample y z)) := by
      by_contra hall
      push Not at hall
      exact hvalid ⟨fun x z ↦ (hall z).1 x, fun y z ↦ (hall z).2 y⟩
    obtain ⟨z₀, hz₀⟩ := hnot
    refine Finset.prod_eq_zero (Finset.mem_univ z₀) ?_
    rw [tableHypergeomWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hz₀]

end Theorem2PartI

/-! ### 2. Theorem 2(ii): Conditional Weak Limit for Conditional Permutation -/

section Theorem2PartII

private lemma cpResample_residual_eq_sqrt_mul {n : ℕ} {𝒳 𝒴 𝒵 : Type*}
    [Fintype 𝒳] (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (hn : 0 < n)
    (hz : ∀ z : 𝒵, 0 < sampleCountZ sample z)
    (s : Fin n → 𝒳 × 𝒴 × 𝒵) (x : 𝒳) (y : 𝒴) (z : 𝒵) :
    (Real.sqrt (n : ℝ) • (empiricalProb s - empiricalCIProb sample)) (x, y, z) =
      Real.sqrt ((sampleCountZ sample z : ℝ) / (n : ℝ)) *
        tableHypergeomResidual (fun x' ↦ sampleCountXZ sample x' z)
          (fun y' ↦ sampleCountYZ sample y' z) (fun xy ↦ sampleCountXYZ s xy.1 xy.2 z)
          (x, y) := by
  rw [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, empiricalProb_apply, empiricalCIProb_eq_div,
    tableHypergeomResidual_apply, sum_sampleCountXZ]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnz_pos : (0 : ℝ) < (sampleCountZ sample z : ℝ) := Nat.cast_pos.mpr (hz z)
  have hsq_n : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsq_nz : Real.sqrt (sampleCountZ sample z : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnz_pos).ne'
  rw [Real.sqrt_div hnz_pos.le]
  push_cast
  field_simp [hn_pos.ne', hnz_pos.ne', hsq_n, hsq_nz]
  rw [Real.sq_sqrt hn_pos.le]

/-- **Theorem 2(ii) (`\label{theorem_permutation}`, `\eqref{perm_ii}`, deterministic
good-sample-path version)**: along any `IsGoodSamplePath p seq` under full support
`∀ w, 0 < p w`, the centered and $\sqrt{n}$-scaled Conditional Permutation empirical proportions
converge in distribution under `cpResampleMeasure` to $\mathcal{N}(0, \Sigma)$
(`cpCovMatrix p`). -/
theorem tendstoInDistribution_cpResample_of_isGoodSamplePath
    {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w)
    {seq : ℕ → 𝒳 × 𝒴 × 𝒵} (hgood : IsGoodSamplePath p seq) :
    TendstoInDistribution
      (fun (n : ℕ) s ↦ Real.sqrt (n : ℝ) •
        (empiricalProb s - empiricalCIProb (fun i : Fin n ↦ seq i)))
      atTop
      (fun x : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) ↦ x)
      (fun n ↦ cpResampleMeasure (fun i : Fin n ↦ seq i))
      (multivariateGaussian 0 (cpCovMatrix p)) := by
  let X_seq : (n : ℕ) → (Fin n → 𝒳 × 𝒴 × 𝒵) → EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) :=
    fun n s ↦ Real.sqrt (n : ℝ) • (empiricalProb s - empiricalCIProb (fun i : Fin n ↦ seq i))
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ (measurable_of_countable (X_seq n)).aemeasurable) aemeasurable_id fun t ↦ ?_
  rw [Measure.map_id']
  let a_n (n : ℕ) (z : 𝒵) (x : 𝒳) : ℕ := sampleCountXZ (fun i : Fin n ↦ seq i) x z
  let b_n (n : ℕ) (z : 𝒵) (y : 𝒴) : ℕ := sampleCountYZ (fun i : Fin n ↦ seq i) y z
  let n_z (n : ℕ) (z : 𝒵) : ℕ := sampleCountZ (fun i : Fin n ↦ seq i) z
  let c_n (n : ℕ) (z : 𝒵) : ℝ := Real.sqrt ((n_z n z : ℝ) / (n : ℝ))
  let t_z (z : 𝒵) : EuclideanSpace ℝ (𝒳 × 𝒴) := WithLp.toLp 2 fun xy ↦ t (xy.1, xy.2, z)
  let W_n (n : ℕ) (z : 𝒵) (k : 𝒳 × 𝒴 → ℕ) : EuclideanSpace ℝ (𝒳 × 𝒴) :=
    c_n n z • tableHypergeomResidual (a_n n z) (b_n n z) k
  have hneZ : Nonempty 𝒵 :=
    let ⟨w, _⟩ := p.support_nonempty; ⟨w.2.2⟩
  have hfactor_lim (z : 𝒵) :
      Tendsto
        (fun n ↦ charFun ((tableHypergeomMeasure (a_n n z) (b_n n z)).map (W_n n z)) (t_z z))
        atTop
        (𝓝 (charFun (multivariateGaussian 0
          (tableHypergeomCov (condProbXGivenZ p · z) (condProbYGivenZ p · z)))
          (Real.sqrt (marginalZ p z) • t_z z))) := by
    let _ : ∀ n, IsProbabilityMeasure (tableHypergeomMeasure (a_n n z) (b_n n z)) :=
      fun n ↦ isProbabilityMeasure_tableHypergeomMeasure (a_n n z) (b_n n z)
        (by simp [a_n, b_n, sum_sampleCountXZ, sum_sampleCountYZ])
    have hab (n : ℕ) : ∑ x, a_n n z x = ∑ y, b_n n z y := by
      simp [a_n, b_n, sum_sampleCountXZ, sum_sampleCountYZ]
    have hm_top : Tendsto (fun n ↦ ((∑ x, a_n n z x : ℕ) : ℝ)) atTop atTop := by
      simp_rw [a_n, sum_sampleCountXZ]
      exact tendsto_natCast_atTop_atTop.comp (hgood.tendsto_sampleCountZ_atTop hp z)
    have hα_mem : (condProbXGivenZ p · z) ∈ posSimplex 𝒳 :=
      mem_posSimplex_iff.mpr ⟨fun x ↦ condProbXGivenZ_pos hp x z, sum_condProbXGivenZ hp z⟩
    have hβ_mem : (condProbYGivenZ p · z) ∈ posSimplex 𝒴 :=
      mem_posSimplex_iff.mpr ⟨fun y ↦ condProbYGivenZ_pos hp y z, sum_condProbYGivenZ hp z⟩
    have hα (x : 𝒳) : Tendsto (fun n ↦ (a_n n z x : ℝ) / ((∑ x', a_n n z x' : ℕ) : ℝ))
        atTop (𝓝 (condProbXGivenZ p x z)) := by
      simpa only [a_n, sum_sampleCountXZ, empiricalCondXGivenZ_def] using
        hgood.tendsto_empiricalCondXGivenZ hp x z
    have hβ (y : 𝒴) : Tendsto (fun n ↦ (b_n n z y : ℝ) / ((∑ x', a_n n z x' : ℕ) : ℝ))
        atTop (𝓝 (condProbYGivenZ p y z)) := by
      simpa only [a_n, b_n, sum_sampleCountXZ, empiricalCondYGivenZ_def] using
        hgood.tendsto_empiricalCondYGivenZ hp y z
    have hclt := tendstoInDistribution_tableHypergeom_of_mem_posSimplex_uncond
      hab hm_top hα_mem hβ_mem hα hβ
    have hc_lim : Tendsto (fun n ↦ c_n n z) atTop (𝓝 (Real.sqrt (marginalZ p z))) := by
      simpa only [c_n, n_z, empiricalMarginalZ_def, Function.comp_def] using
        (Real.continuous_sqrt.tendsto _).comp (hgood.tendsto_empiricalMarginalZ z)
    have hslutsky :=
      (hclt.continuous_comp_prodMk_of_tendsto_measure_dist_ge
        (g := fun q : EuclideanSpace ℝ (𝒳 × 𝒴) × ℝ ↦ q.2 • q.1) (by fun_prop)
        (fun _ ↦ aemeasurable_const)
        fun ε hε ↦ by
          have hev : ∀ᶠ n in atTop, dist (c_n n z) (Real.sqrt (marginalZ p z)) < ε :=
            (Metric.tendsto_nhds.mp hc_lim) ε hε
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with n hn
          have hemp : {k : 𝒳 × 𝒴 → ℕ |
              ε ≤ dist (c_n n z) (Real.sqrt (marginalZ p z))} = ∅ := by
            ext _; simp [not_le.mpr hn]
          rw [hemp, measureReal_empty])
    have hcf := hslutsky.tendsto_charFun (t_z z)
    have hmap_lim :
        (multivariateGaussian 0
            (tableHypergeomCov (condProbXGivenZ p · z) (condProbYGivenZ p · z))).map
          (fun v : EuclideanSpace ℝ (𝒳 × 𝒴) ↦ Real.sqrt (marginalZ p z) • v) =
        ((multivariateGaussian 0
            (tableHypergeomCov (condProbXGivenZ p · z) (condProbYGivenZ p · z))).map id).map
          (fun v ↦ Real.sqrt (marginalZ p z) • v) := by
      rw [Measure.map_id]
    rw [hmap_lim, charFun_map_smul] at hcf
    simpa [W_n] using hcf
  have hprod_lim :
      Tendsto (fun n ↦ ∏ z : 𝒵,
          charFun ((tableHypergeomMeasure (a_n n z) (b_n n z)).map (W_n n z)) (t_z z))
        atTop
        (𝓝 (∏ z : 𝒵, charFun (multivariateGaussian 0
          (tableHypergeomCov (condProbXGivenZ p · z) (condProbYGivenZ p · z)))
          (Real.sqrt (marginalZ p z) • t_z z))) :=
    tendsto_finsetProd Finset.univ fun z _ ↦ hfactor_lim z
  have hlim_eq :
      ∏ z : 𝒵, charFun (multivariateGaussian 0
          (tableHypergeomCov (condProbXGivenZ p · z) (condProbYGivenZ p · z)))
          (Real.sqrt (marginalZ p z) • t_z z) =
        charFun (multivariateGaussian 0 (cpCovMatrix p)) t := by
    have hcf_z (z : 𝒵) :
        charFun (multivariateGaussian 0
            (tableHypergeomCov (condProbXGivenZ p · z) (condProbYGivenZ p · z)))
            (Real.sqrt (marginalZ p z) • t_z z) =
          Complex.exp (-(↑(marginalZ p z *
            ((t_z z).ofLp ⬝ᵥ
              (tableHypergeomCov (condProbXGivenZ p · z) (condProbYGivenZ p · z) *ᵥ
                (t_z z).ofLp))) / 2)) := by
      have hpsd := posSemidef_tableHypergeomCov
        (mem_posSimplex_iff.mpr ⟨fun x ↦ condProbXGivenZ_pos hp x z, sum_condProbXGivenZ hp z⟩)
        (mem_posSimplex_iff.mpr ⟨fun y ↦ condProbYGivenZ_pos hp y z, sum_condProbYGivenZ hp z⟩)
      rw [charFun_multivariateGaussian hpsd]
      simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
      congr 1
      have hquad :
          ((Real.sqrt (marginalZ p z) • t_z z).ofLp) ⬝ᵥ
            (tableHypergeomCov (condProbXGivenZ p · z) (condProbYGivenZ p · z) *ᵥ
              ((Real.sqrt (marginalZ p z) • t_z z).ofLp)) =
          marginalZ p z * ((t_z z).ofLp ⬝ᵥ
            (tableHypergeomCov (condProbXGivenZ p · z) (condProbYGivenZ p · z) *ᵥ
              (t_z z).ofLp)) := by
        simp only [WithLp.ofLp_smul, smul_dotProduct, dotProduct_smul, Matrix.mulVec_smul,
          smul_eq_mul]
        rw [← mul_assoc, Real.mul_self_sqrt (marginalZ_nonneg p z)]
      rw [hquad]
    simp_rw [hcf_z, ← Complex.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div,
      ← Complex.ofReal_sum]
    rw [charFun_multivariateGaussian (posSemidef_cpCovMatrix p)]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    congr 1
    have hdot := dotProduct_mulVec_cpCovMatrix p t.ofLp
    change t.ofLp ⬝ᵥ (cpCovMatrix p *ᵥ t.ofLp) =
      ∑ z : 𝒵, marginalZ p z * ((t_z z).ofLp ⬝ᵥ
        (tableHypergeomCov (condProbXGivenZ p · z) (condProbYGivenZ p · z) *ᵥ (t_z z).ofLp))
      at hdot
    rw [hdot]
  rw [hlim_eq] at hprod_lim
  have hev_nz : ∀ᶠ n in atTop, ∀ z : 𝒵, 0 < n_z n z :=
    Filter.eventually_all.mpr fun z ↦
      (hgood.tendsto_sampleCountZ_atTop hp z).eventually (Filter.eventually_gt_atTop 0)
  refine hprod_lim.congr' ?_
  filter_upwards [hev_nz] with n hnz
  obtain ⟨z₀⟩ := hneZ
  have hn_pos : 0 < n := by
    have hsum : ∑ z : 𝒵, n_z n z = n := sum_sampleCountZ (fun i : Fin n ↦ seq i)
    have hle : n_z n z₀ ≤ ∑ z : 𝒵, n_z n z :=
      Finset.single_le_sum (fun z _ ↦ Nat.zero_le _) (Finset.mem_univ z₀)
    exact (hnz z₀).trans_le (hle.trans_eq hsum)
  let _ : ∀ z : 𝒵, IsProbabilityMeasure (tableHypergeomMeasure (a_n n z) (b_n n z)) :=
    fun z ↦ isProbabilityMeasure_tableHypergeomMeasure (a_n n z) (b_n n z)
      (by simp [a_n, b_n, sum_sampleCountXZ, sum_sampleCountYZ])
  have hinner (s : Fin n → 𝒳 × 𝒴 × 𝒵) :
      ⟪X_seq n s, t⟫ =
        ∑ z : 𝒵, ⟪W_n n z (fun xy ↦ sampleCountXYZ s xy.1 xy.2 z), t_z z⟫ := by
    simp only [PiLp.inner_apply, Fintype.sum_prod_type]
    conv_lhs => enter [2, x]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [RCLike.inner_apply, RCLike.conj_to_real]
    have hcoord := cpResample_residual_eq_sqrt_mul (fun i : Fin n ↦ seq i) hn_pos hnz s x y z
    change t (x, y, z) * (X_seq n s) (x, y, z) =
      t_z z (x, y) * (W_n n z fun xy ↦ sampleCountXYZ s xy.1 xy.2 z) (x, y)
    rw [hcoord]
    simp [W_n, c_n, a_n, b_n, n_z, t_z]
  let F : (Fin n → 𝒳 × 𝒴 × 𝒵) → 𝒵 → 𝒳 × 𝒴 → ℕ :=
    fun s z xy ↦ sampleCountXYZ s xy.1 xy.2 z
  calc
    ∏ z : 𝒵, charFun ((tableHypergeomMeasure (a_n n z) (b_n n z)).map (W_n n z)) (t_z z)
        = ∏ z : 𝒵, ∫ k, Complex.exp (⟪W_n n z k, t_z z⟫ * Complex.I)
            ∂tableHypergeomMeasure (a_n n z) (b_n n z) := by
          refine Finset.prod_congr rfl fun z _ ↦ ?_
          rw [charFun_apply, integral_map (measurable_of_countable (W_n n z)).aemeasurable
            (by fun_prop)]
      _ = ∫ K : 𝒵 → 𝒳 × 𝒴 → ℕ, ∏ z : 𝒵, Complex.exp (⟪W_n n z (K z), t_z z⟫ * Complex.I)
            ∂(Measure.pi fun z : 𝒵 ↦ tableHypergeomMeasure (a_n n z) (b_n n z)) := by
          exact (integral_fintype_prod_eq_prod
            (fun z k ↦ Complex.exp (⟪W_n n z k, t_z z⟫ * Complex.I))).symm
      _ = ∫ K : 𝒵 → 𝒳 × 𝒴 → ℕ, ∏ z : 𝒵, Complex.exp (⟪W_n n z (K z), t_z z⟫ * Complex.I)
            ∂((cpResampleMeasure (fun i : Fin n ↦ seq i)).map F) := by
          rw [map_stratumCounts_cpResampleMeasure]
      _ = ∫ s, ∏ z : 𝒵, Complex.exp (⟪W_n n z (F s z), t_z z⟫ * Complex.I)
            ∂cpResampleMeasure (fun i : Fin n ↦ seq i) := by
          exact integral_map (measurable_of_countable F).aemeasurable
            (measurable_of_countable _).aestronglyMeasurable
      _ = ∫ s, Complex.exp (⟪X_seq n s, t⟫ * Complex.I)
            ∂cpResampleMeasure (fun i : Fin n ↦ seq i) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
          dsimp only
          rw [hinner s, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      _ = charFun ((cpResampleMeasure (fun i : Fin n ↦ seq i)).map (X_seq n)) t := by
          rw [charFun_apply, integral_map (measurable_of_countable (X_seq n)).aemeasurable
            (by fun_prop)]

/-- **Theorem 2(ii) (`\label{theorem_permutation}`, `\eqref{perm_ii}`, almost-sure conditional
i.i.d. version)**: if `(seq n)_{n ∈ ℕ}` are i.i.d. with full-support joint distribution
`p.toMeasure` on `(Ω, P)`, then for `P`-almost every `ω`, conditionally on `(seq i ω)_{i ∈ ℕ}`,
the resampled empirical proportions $\sqrt{n}(\hat p^* - \hat p_{ci})$ under `cpResampleMeasure`
converge in distribution to $\mathcal{N}(0, \Sigma)$ (`cpCovMatrix p`). -/
theorem ae_tendstoInDistribution_cpResample_of_iid
    {Ω 𝒳 𝒴 𝒵 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w)
    {seq : ℕ → Ω → 𝒳 × 𝒴 × 𝒵}
    (hmeas : ∀ n, Measurable (seq n)) (hindep : iIndepFun seq P)
    (hlaw : ∀ n, P.map (seq n) = p.toMeasure) :
    ∀ᵐ ω ∂P,
      TendstoInDistribution
        (fun (n : ℕ) s ↦ Real.sqrt (n : ℝ) •
          (empiricalProb s - empiricalCIProb (fun i : Fin n ↦ seq i ω)))
        atTop
        (fun x : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) ↦ x)
        (fun n ↦ cpResampleMeasure (fun i : Fin n ↦ seq i ω))
        (multivariateGaussian 0 (cpCovMatrix p)) := by
  filter_upwards [ae_isGoodSamplePath_of_iid hmeas hindep hlaw] with ω hω
  exact tendstoInDistribution_cpResample_of_isGoodSamplePath hp hω

end Theorem2PartII

end Papers.arxiv_2210_01516

end
