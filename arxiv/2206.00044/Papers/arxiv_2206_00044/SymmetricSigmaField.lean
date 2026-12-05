module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nickos Papadatos, "Order statistics from
   exchangeable random variables are always sufficient", arXiv:2206.00044 (v1),
   https://arxiv.org/abs/2206.00044. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Convex.SchurConcave
public import PaperLib.Statistics.Dependence.OrderStatistics
public import PaperLib.Statistics.Estimation.Isotonic.MonotoneCone
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import PaperLib.Statistics.Resampling.AsymptoticRankTest

/-!
# Order Statistics, Symmetric Orbits, and the Symmetric $\sigma$-Field

This module develops the geometric and measure-theoretic preliminaries on $\mathbb{R}^n$ for
order statistics of random vectors: the monotone cone $\Gamma_0$, permutation-orbit closures
$B^+$, symmetric Borel sets, continuity and measurability of the order-statistic map
$\mathbf{f} : \mathbb{R}^n \to \mathbb{R}^n$, the preimage identity
$\mathbf{f}^{-1}(B) = (B \cap \Gamma_0)^+$, and the symmetric $\sigma$-field
$\mathcal{B}^+ = \{(B \cap \Gamma_0)^+ : B \in \mathcal{B}(\mathbb{R}^n)\}$ together with
$\sigma(\mathbf{Y}) = \mathbf{X}^{-1}(\mathcal{B}^+)$.

## Main declarations

Reuses the canonical order-statistic vector `ProbabilityTheory.orderStatVec` from
`PaperLib.Statistics.Dependence.OrderStatistics`, coordinate continuity
`ProbabilityTheory.continuous_orderStatistic` from
`PaperLib.Statistics.Resampling.AsymptoticRankTest`, the monotone cone
`ProbabilityTheory.monotoneCone` ($\Gamma_0$) from
`PaperLib.Statistics.Isotonic.MonotoneCone`, and the symmetric-set predicate
`TauCeti.IsSymmetricSet` from `PaperLib.Analysis.Convex.SchurConcave`.

- `Papers.arxiv_2206_00044.symmOrbit`, `Papers.arxiv_2206_00044.isSymmetricSet_symmOrbit`,
  `Papers.arxiv_2206_00044.measurableSet_symmOrbit`: permutation orbit $B^+$ and symmetry of
  orbits in $\mathbb{R}^n$.
- `Papers.arxiv_2206_00044.orderStatVec`,
  `Papers.arxiv_2206_00044.orderStatVec_comp_eq_paperLib`,
  `Papers.arxiv_2206_00044.orderStatVec_eq_comp_perm_of_monotone`,
  `Papers.arxiv_2206_00044.continuous_orderStatVec`,
  `Papers.arxiv_2206_00044.measurable_orderStatVec`,
  `Papers.arxiv_2206_00044.preimage_orderStatVec_eq_symmOrbit_inter`: the continuous
  order-statistic map $\mathbf{f}$, its bridge to `ProbabilityTheory.orderStatVec`, sorting
  uniqueness, and its preimage identity.
- `Papers.arxiv_2206_00044.symmetricSigmaField`,
  `Papers.arxiv_2206_00044.measurableSet_symmetricSigmaField_iff`,
  `Papers.arxiv_2206_00044.symmetricSigmaField_eq_generateFrom_symmetricBorel`,
  `Papers.arxiv_2206_00044.comap_orderStatVec_comp_eq`,
  `Papers.arxiv_2206_00044.comap_paperLib_orderStatVec_eq`,
  `Papers.arxiv_2206_00044.exists_isSymmetricSet_and_not_isSymmetricSet`,
  `Papers.arxiv_2206_00044.symmetricSigmaField_lt_borel`,
  `Papers.arxiv_2206_00044.symmetricSigmaField_lt_borel_two`: the symmetric $\sigma$-field
  $\mathcal{B}^+$, $\sigma(\mathbf{Y}) = \mathbf{X}^{-1}(\mathcal{B}^+)$, and strict coarseness
  for all $n \ge 2$ (including $n = 2$).

## Source correspondence

- `main.tex` (lines 125–143, 157–178).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_00044

open MeasureTheory Set

section SymmetricOrbits

/-- The permutation orbit $B^+ := \bigcup_{\boldsymbol{\pi}} \{(x_{\pi(1)}, \ldots, x_{\pi(n)})
: \mathbf{x} \in B\}$ of a subset $B \subseteq \mathbb{R}^n$. -/
@[expose]
def symmOrbit {n : ℕ} (B : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  ⋃ σ : Equiv.Perm (Fin n), (fun x : Fin n → ℝ ↦ fun i ↦ x (σ i)) '' B

/-- Definitional expansion of `symmOrbit`. -/
lemma symmOrbit_def {n : ℕ} (B : Set (Fin n → ℝ)) :
    symmOrbit B = ⋃ σ : Equiv.Perm (Fin n), (fun x : Fin n → ℝ ↦ fun i ↦ x (σ i)) '' B :=
  rfl

/-- A point lies in $B^+$ if and only if some coordinate permutation sends it into $B$. -/
@[simp, grind =]
lemma mem_symmOrbit_iff {n : ℕ} {B : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ symmOrbit B ↔ ∃ σ : Equiv.Perm (Fin n), (fun i ↦ x (σ i)) ∈ B := by
  simp only [symmOrbit_def, mem_iUnion, mem_image]
  constructor
  · rintro ⟨σ, y, hy, rfl⟩
    refine ⟨σ⁻¹, ?_⟩
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using hy
  · rintro ⟨σ, hx⟩
    refine ⟨σ⁻¹, (fun i ↦ x (σ i)), hx, ?_⟩
    ext i
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- Every subset $B \subseteq \mathbb{R}^n$ is contained in its permutation orbit $B^+$. -/
lemma subset_symmOrbit {n : ℕ} (B : Set (Fin n → ℝ)) : B ⊆ symmOrbit B :=
  fun _ hx ↦ mem_symmOrbit_iff.mpr ⟨Equiv.refl _, hx⟩

/-- Every permutation orbit $B^+$ is a symmetric set. -/
lemma isSymmetricSet_symmOrbit {n : ℕ} (B : Set (Fin n → ℝ)) :
    TauCeti.IsSymmetricSet (symmOrbit B) := by
  rw [TauCeti.isSymmetricSet_iff]
  intro x hx σ
  rw [mem_symmOrbit_iff] at hx ⊢
  rcases hx with ⟨τ, hτ⟩
  refine ⟨σ⁻¹ * τ, ?_⟩
  simpa only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
    Equiv.apply_symm_apply] using hτ

/-- A symmetric set equals its own permutation orbit. -/
lemma symmOrbit_eq_self_of_isSymmetricSet {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : TauCeti.IsSymmetricSet S) : symmOrbit S = S := by
  rw [TauCeti.isSymmetricSet_iff] at hS
  ext x
  rw [mem_symmOrbit_iff]
  refine ⟨?_, fun hx ↦ ⟨Equiv.refl _, hx⟩⟩
  rintro ⟨σ, hx⟩
  have h := hS hx σ⁻¹
  have heq : (fun i ↦ x (σ i)) ∘ ⇑σ⁻¹ = x := by
    ext i
    simp
  rwa [heq] at h

/-- Permuting coordinates leaves the indicator function of a symmetric set unchanged. -/
lemma indicator_comp_perm_of_isSymmetricSet {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : TauCeti.IsSymmetricSet S) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    S.indicator (fun _ ↦ (1 : ℝ)) (fun i ↦ x (σ i)) = S.indicator (fun _ ↦ (1 : ℝ)) x := by
  rw [TauCeti.isSymmetricSet_iff] at hS
  by_cases hx : x ∈ S
  · have hxσ : (fun i ↦ x (σ i)) ∈ S := hS hx σ
    simp only [indicator_of_mem hx, indicator_of_mem hxσ]
  · have hxσ : (fun i ↦ x (σ i)) ∉ S := fun h ↦ hx <| by
      have h' := hS h σ⁻¹
      have heq : (fun i ↦ x (σ i)) ∘ ⇑σ⁻¹ = x := by
        ext i
        simp
      rwa [heq] at h'
    simp only [indicator_of_notMem hx, indicator_of_notMem hxσ]

/-- The permutation orbit $B^+$ of a Borel set $B \subseteq \mathbb{R}^n$ is Borel measurable. -/
lemma measurableSet_symmOrbit {n : ℕ} {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) :
    MeasurableSet (symmOrbit B) := by
  have h_eq : symmOrbit B =
      ⋃ σ : Equiv.Perm (Fin n), (fun x : Fin n → ℝ ↦ fun i ↦ x (σ i)) ⁻¹' B := by
    ext x
    simp only [mem_symmOrbit_iff, mem_iUnion, Set.mem_preimage]
  rw [h_eq]
  refine MeasurableSet.iUnion fun σ ↦ hB.preimage ?_
  exact Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)

end SymmetricOrbits

section OrderStatisticMap

/-- The order-statistic vector $\mathbf{f}(\mathbf{x}) = (Y_1, \ldots, Y_n)$ of
$\mathbf{x} \in \mathbb{R}^n$, sorting the coordinates of $\mathbf{x}$ in nondecreasing order. -/
@[expose]
noncomputable def orderStatVec (n : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  ProbabilityTheory.orderStatVec (fun i (y : Fin n → ℝ) ↦ y i) x

/-- Definitional expansion of `orderStatVec`. -/
lemma orderStatVec_def (n : ℕ) (x : Fin n → ℝ) :
    orderStatVec n x = fun k : Fin n ↦ TauCeti.orderStatistic k x :=
  rfl

/-- Evaluation of `orderStatVec` at coordinate `k`. -/
@[simp]
lemma orderStatVec_apply (n : ℕ) (x : Fin n → ℝ) (k : Fin n) :
    orderStatVec n x k = TauCeti.orderStatistic k x :=
  rfl

/-- Applying `orderStatVec n` to a tuple of real random variables coincides definitionally with
the canonical `PaperLib` order-statistic vector `ProbabilityTheory.orderStatVec`. -/
lemma orderStatVec_comp_eq_paperLib {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) :
    (fun ω ↦ orderStatVec n (fun i ↦ X i ω)) = ProbabilityTheory.orderStatVec X :=
  rfl

/-- Each coordinate of `orderStatVec n x` comes from applying the sorting permutation
`Tuple.sort x` to `x`. -/
lemma orderStatVec_eq_comp_sort (n : ℕ) (x : Fin n → ℝ) :
    orderStatVec n x = x ∘ Tuple.sort x := by
  ext k
  exact TauCeti.orderStatistic_def k x

/-- The order-statistic vector $\mathbf{f}(\mathbf{x})$ is nondecreasing in its coordinate
index. -/
lemma monotone_orderStatVec {n : ℕ} (x : Fin n → ℝ) : Monotone (orderStatVec n x) := by
  rw [orderStatVec_eq_comp_sort]
  exact Tuple.monotone_sort x

/-- Every order-statistic vector $\mathbf{f}(\mathbf{x})$ belongs to $\Gamma_0$. -/
lemma orderStatVec_mem_monotoneCone {n : ℕ} (x : Fin n → ℝ) :
    orderStatVec n x ∈ PaperLib.ProbabilityTheory.monotoneCone n :=
  monotone_orderStatVec x

/-- Permuting the coordinates of $\mathbf{x}$ leaves $\mathbf{f}(\mathbf{x})$ invariant. -/
@[simp]
lemma orderStatVec_comp_perm (n : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    orderStatVec n (fun i ↦ x (σ i)) = orderStatVec n x := by
  ext k
  exact TauCeti.orderStatistic_comp_perm k x σ

/-- The map $\mathbf{f}$ fixes every point in the monotone cone $\Gamma_0$. -/
lemma orderStatVec_eq_self_of_mem_monotoneCone {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ PaperLib.ProbabilityTheory.monotoneCone n) : orderStatVec n x = x := by
  rw [orderStatVec_eq_comp_sort, Tuple.sort_eq_refl_iff_monotone.mpr hx]
  rfl

/-- A tuple $\mathbf{x} \in \mathbb{R}^n$ is fixed by $\mathbf{f}$ if and only if
$\mathbf{x} \in \Gamma_0$. -/
@[simp]
lemma orderStatVec_eq_self_iff {n : ℕ} {x : Fin n → ℝ} :
    orderStatVec n x = x ↔ x ∈ PaperLib.ProbabilityTheory.monotoneCone n :=
  ⟨fun h ↦ h ▸ orderStatVec_mem_monotoneCone x, orderStatVec_eq_self_of_mem_monotoneCone⟩

/-- If a permutation $\sigma$ sorts $\mathbf{x}$ into nondecreasing order, then
$\mathbf{f}(\mathbf{x}) = \mathbf{x} \circ \sigma$. -/
lemma orderStatVec_eq_comp_perm_of_monotone {n : ℕ} {x : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (hmono : Monotone (x ∘ σ)) : orderStatVec n x = x ∘ σ :=
  (orderStatVec_comp_perm n x σ).symm.trans (orderStatVec_eq_self_of_mem_monotoneCone hmono)

/-- The order-statistic mapping $\mathbf{f} : \mathbb{R}^n \to \mathbb{R}^n$ is continuous. -/
lemma continuous_orderStatVec (n : ℕ) : Continuous (orderStatVec n) :=
  continuous_pi fun k ↦ ProbabilityTheory.continuous_orderStatistic k

/-- The order-statistic mapping $\mathbf{f} : \mathbb{R}^n \to \mathbb{R}^n$ is Borel
measurable. -/
@[fun_prop]
lemma measurable_orderStatVec (n : ℕ) : Measurable (orderStatVec n) :=
  (continuous_orderStatVec n).measurable

end OrderStatisticMap

section SymmetricSigmaField

/-- For any set $B \subseteq \mathbb{R}^n$, $\mathbf{f}(\mathbf{x}) \in B$ if and only if
$\mathbf{f}(\mathbf{x}) \in B \cap \Gamma_0$. -/
theorem orderStatVec_mem_iff_mem_inter_monotoneCone {n : ℕ} (B : Set (Fin n → ℝ))
    (x : Fin n → ℝ) :
    orderStatVec n x ∈ B ↔
      orderStatVec n x ∈ B ∩ PaperLib.ProbabilityTheory.monotoneCone n :=
  ⟨fun hx ↦ ⟨hx, orderStatVec_mem_monotoneCone x⟩, fun hx ↦ hx.1⟩

/-- For any set $B \subseteq \mathbb{R}^n$, $\mathbf{f}(\mathbf{x}) \in B \cap \Gamma_0$ if and
only if $\mathbf{x} \in (B \cap \Gamma_0)^+$. -/
theorem orderStatVec_mem_inter_iff_mem_symmOrbit {n : ℕ} (B : Set (Fin n → ℝ))
    (x : Fin n → ℝ) :
    orderStatVec n x ∈ B ∩ PaperLib.ProbabilityTheory.monotoneCone n ↔
      x ∈ symmOrbit (B ∩ PaperLib.ProbabilityTheory.monotoneCone n) := by
  rw [mem_symmOrbit_iff]
  constructor
  · intro hx
    refine ⟨Tuple.sort x, ?_⟩
    rw [orderStatVec_eq_comp_sort] at hx
    exact hx
  · rintro ⟨σ, hmem, hmono⟩
    have hperm : orderStatVec n (fun i ↦ x (σ i)) = orderStatVec n x :=
      orderStatVec_comp_perm n x σ
    rw [← hperm, orderStatVec_eq_self_of_mem_monotoneCone hmono]
    exact ⟨hmem, hmono⟩

/-- Equivalence $\mathbf{f}(\mathbf{x}) \in B \iff \mathbf{f}(\mathbf{x}) \in B \cap \Gamma_0
\iff \mathbf{x} \in (B \cap \Gamma_0)^+$. -/
theorem orderStatVec_mem_iff_mem_symmOrbit_inter {n : ℕ} (B : Set (Fin n → ℝ))
    (x : Fin n → ℝ) :
    orderStatVec n x ∈ B ↔ x ∈ symmOrbit (B ∩ PaperLib.ProbabilityTheory.monotoneCone n) :=
  (orderStatVec_mem_iff_mem_inter_monotoneCone B x).trans
    (orderStatVec_mem_inter_iff_mem_symmOrbit B x)

/-- Set-preimage identity $\mathbf{f}^{-1}(B) = (B \cap \Gamma_0)^+$ for every subset
$B \subseteq \mathbb{R}^n$. -/
theorem preimage_orderStatVec_eq_symmOrbit_inter {n : ℕ} (B : Set (Fin n → ℝ)) :
    orderStatVec n ⁻¹' B = symmOrbit (B ∩ PaperLib.ProbabilityTheory.monotoneCone n) :=
  Set.ext fun x ↦ orderStatVec_mem_iff_mem_symmOrbit_inter B x

/-- The symmetric $\sigma$-field $\mathcal{B}^+ := \mathbf{f}^{-1}(\mathcal{B}(\mathbb{R}^n))
= \{(B \cap \Gamma_0)^+ : B \in \mathcal{B}(\mathbb{R}^n)\}$ on $\mathbb{R}^n$. -/
@[expose, instance_reducible]
noncomputable def symmetricSigmaField (n : ℕ) : MeasurableSpace (Fin n → ℝ) :=
  MeasurableSpace.comap (orderStatVec n) inferInstance

/-- Definitional expansion of `symmetricSigmaField`. -/
lemma symmetricSigmaField_def (n : ℕ) :
    symmetricSigmaField n = MeasurableSpace.comap (orderStatVec n) inferInstance :=
  rfl

/-- The symmetric $\sigma$-field $\mathcal{B}^+$ is a sub-$\sigma$-field of the Borel
$\sigma$-field $\mathcal{B}(\mathbb{R}^n)$. -/
lemma symmetricSigmaField_le (n : ℕ) :
    symmetricSigmaField n ≤ (inferInstance : MeasurableSpace (Fin n → ℝ)) :=
  (measurable_orderStatVec n).comap_le

/-- A subset $S \subseteq \mathbb{R}^n$ belongs to $\mathcal{B}^+$ if and only if
$S = (B \cap \Gamma_0)^+$ for some Borel set $B \in \mathcal{B}(\mathbb{R}^n)$. -/
theorem measurableSet_symmetricSigmaField_iff_exists_symmOrbit {n : ℕ} {S : Set (Fin n → ℝ)} :
    MeasurableSet[symmetricSigmaField n] S ↔
      ∃ B : Set (Fin n → ℝ), MeasurableSet B ∧
        S = symmOrbit (B ∩ PaperLib.ProbabilityTheory.monotoneCone n) := by
  rw [symmetricSigmaField_def, MeasurableSpace.measurableSet_comap]
  refine exists_congr fun B ↦ and_congr_right fun _ ↦ ?_
  rw [preimage_orderStatVec_eq_symmOrbit_inter, eq_comm]

/-- For every symmetric set $S \subseteq \mathbb{R}^n$, $(S \cap \Gamma_0)^+ = S$. -/
theorem symmOrbit_inter_monotoneCone_eq_self {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : TauCeti.IsSymmetricSet S) :
    symmOrbit (S ∩ PaperLib.ProbabilityTheory.monotoneCone n) = S := by
  rw [TauCeti.isSymmetricSet_iff] at hS
  ext x
  rw [← orderStatVec_mem_iff_mem_symmOrbit_inter, orderStatVec_eq_comp_sort]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hS hx (Tuple.sort x)⟩
  have hback := hS hx (Tuple.sort x)⁻¹
  have heq : (x ∘ ⇑(Tuple.sort x)) ∘ ⇑(Tuple.sort x)⁻¹ = x := by
    ext i
    simp
  rwa [heq] at hback

/-- A subset $S \subseteq \mathbb{R}^n$ belongs to $\mathcal{B}^+$ if and only if $S$ is a
symmetric Borel subset of $\mathbb{R}^n$. -/
theorem measurableSet_symmetricSigmaField_iff {n : ℕ} {S : Set (Fin n → ℝ)} :
    MeasurableSet[symmetricSigmaField n] S ↔ MeasurableSet S ∧ TauCeti.IsSymmetricSet S := by
  rw [measurableSet_symmetricSigmaField_iff_exists_symmOrbit]
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact ⟨measurableSet_symmOrbit
        (hB.inter (PaperLib.ProbabilityTheory.isClosed_monotoneCone n).measurableSet),
      isSymmetricSet_symmOrbit _⟩
  · rintro ⟨hS_meas, hS_symm⟩
    exact ⟨S, hS_meas, (symmOrbit_inter_monotoneCone_eq_self hS_symm).symm⟩

/-- $\mathcal{B}^+$ is the smallest $\sigma$-field containing all symmetric Borel subsets of
$\mathbb{R}^n$. -/
theorem symmetricSigmaField_eq_generateFrom_symmetricBorel (n : ℕ) :
    symmetricSigmaField n =
      MeasurableSpace.generateFrom
        {S : Set (Fin n → ℝ) | MeasurableSet S ∧ TauCeti.IsSymmetricSet S} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun S hS ↦
    measurableSet_symmetricSigmaField_iff.mpr hS)
  intro S hS
  exact MeasurableSpace.measurableSet_generateFrom (measurableSet_symmetricSigmaField_iff.mp hS)

/-- For any map $\mathbf{X} : \Omega \to \mathbb{R}^n$, the $\sigma$-field $\sigma(\mathbf{Y})$
generated by its order statistics $\mathbf{Y} = \mathbf{f} \circ \mathbf{X}$ equals
$\mathbf{X}^{-1}(\mathcal{B}^+)$. -/
theorem comap_orderStatVec_comp_eq {Ω : Type*} (n : ℕ) (X : Ω → Fin n → ℝ) :
    MeasurableSpace.comap (fun ω ↦ orderStatVec n (X ω)) inferInstance =
      MeasurableSpace.comap X (symmetricSigmaField n) := by
  rw [symmetricSigmaField_def, MeasurableSpace.comap_comp]
  rfl

/-- For any tuple of maps $X_1, \ldots, X_n : \Omega \to \mathbb{R}$, the $\sigma$-field
$\sigma(\mathbf{Y})$ generated by `ProbabilityTheory.orderStatVec X` equals
$(X_1, \ldots, X_n)^{-1}(\mathcal{B}^+)$. -/
theorem comap_paperLib_orderStatVec_eq {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) :
    MeasurableSpace.comap (ProbabilityTheory.orderStatVec X) inferInstance =
      MeasurableSpace.comap (fun ω i ↦ X i ω) (symmetricSigmaField n) := by
  rw [← orderStatVec_comp_eq_paperLib X]
  exact comap_orderStatVec_comp_eq n (fun ω i ↦ X i ω)

/-- An event $A \subseteq \Omega$ is $\sigma(\mathbf{Y})$-measurable if and only if
$A = \mathbf{X}^{-1}((B \cap \Gamma_0)^+)$ for some Borel set $B \in \mathcal{B}(\mathbb{R}^n)$. -/
theorem measurableSet_comap_orderStatVec_iff {Ω : Type*} {n : ℕ} (X : Ω → Fin n → ℝ)
    {A : Set Ω} :
    MeasurableSet[MeasurableSpace.comap (fun ω ↦ orderStatVec n (X ω)) inferInstance] A ↔
      ∃ B : Set (Fin n → ℝ), MeasurableSet B ∧
        A = X ⁻¹' symmOrbit (B ∩ PaperLib.ProbabilityTheory.monotoneCone n) := by
  rw [comap_orderStatVec_comp_eq, MeasurableSpace.measurableSet_comap]
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨B, hB, rfl⟩ := measurableSet_symmetricSigmaField_iff_exists_symmOrbit.mp hS
    exact ⟨B, hB, rfl⟩
  · rintro ⟨B, hB, rfl⟩
    exact ⟨symmOrbit (B ∩ PaperLib.ProbabilityTheory.monotoneCone n),
      measurableSet_symmetricSigmaField_iff_exists_symmOrbit.mpr ⟨B, hB, rfl⟩, rfl⟩

end SymmetricSigmaField

section SharpnessAndWitnesses

/-- Concrete $n = 2$ non-vacuity and sharpness witness: there exist both a nonempty proper
symmetric Borel subset $S_1 = \{\mathbf{x} \in \mathbb{R}^2 : x_0 + x_1 \le 0\}$ and a nonempty
proper non-symmetric Borel subset $S_2 = \{\mathbf{x} \in \mathbb{R}^2 : x_0 \le 0\}$. -/
theorem exists_isSymmetricSet_and_not_isSymmetricSet :
    ∃ S₁ S₂ : Set (Fin 2 → ℝ),
      S₁.Nonempty ∧ S₁ ≠ Set.univ ∧ MeasurableSet S₁ ∧ TauCeti.IsSymmetricSet S₁ ∧
      S₂.Nonempty ∧ S₂ ≠ Set.univ ∧ MeasurableSet S₂ ∧ ¬ TauCeti.IsSymmetricSet S₂ := by
  let S₁ : Set (Fin 2 → ℝ) := {x | x 0 + x 1 ≤ 0}
  let S₂ : Set (Fin 2 → ℝ) := {x | x 0 ≤ 0}
  refine ⟨S₁, S₂, ⟨0, by simp [S₁]⟩, ?_, ?_, ?_, ⟨0, by simp [S₂]⟩, ?_, ?_, ?_⟩
  · intro h
    have hmem : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ S₁ := by rw [h]; exact Set.mem_univ _
    simp only [S₁, Set.mem_ofPred_eq] at hmem
    norm_num at hmem
  · exact (isClosed_le ((continuous_apply 0).add (continuous_apply 1))
      continuous_const).measurableSet
  · rw [TauCeti.isSymmetricSet_iff]
    intro x hx σ
    have hsum : x (σ 0) + x (σ 1) = x 0 + x 1 := by
      have hne : (σ 0).val ≠ (σ 1).val := Fin.val_ne_of_ne (σ.injective.ne (by decide))
      rcases (by omega : (σ 0).val = 0 ∨ (σ 0).val = 1) with h0 | h0 <;>
        rcases (by omega : (σ 1).val = 0 ∨ (σ 1).val = 1) with h1 | h1
      · exact absurd (h0.trans h1.symm) hne
      · have h0' : σ 0 = 0 := Fin.ext h0
        have h1' : σ 1 = 1 := Fin.ext h1
        rw [h0', h1']
      · have h0' : σ 0 = 1 := Fin.ext h0
        have h1' : σ 1 = 0 := Fin.ext h1
        rw [h0', h1', add_comm]
      · exact absurd (h0.trans h1.symm) hne
    change x (σ 0) + x (σ 1) ≤ 0
    rw [hsum]
    exact hx
  · intro h
    have hmem : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ S₂ := by rw [h]; exact Set.mem_univ _
    simp only [S₂, Set.mem_ofPred_eq] at hmem
    norm_num at hmem
  · exact (isClosed_le (continuous_apply 0) continuous_const).measurableSet
  · rw [TauCeti.isSymmetricSet_iff]
    intro hsymm
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then (0 : ℝ) else 1
    have hx : x ∈ S₂ := by simp [S₂, x]
    have hswap := hsymm hx (Equiv.swap (0 : Fin 2) 1)
    simp only [S₂, Function.comp_apply, Set.mem_ofPred_eq, Equiv.swap_apply_left] at hswap
    have hx1 : x 1 = 1 := by simp [x]
    linarith

/-- For $n = 2$, the symmetric $\sigma$-field $\mathcal{B}^+$ is strictly coarser than the Borel
$\sigma$-field $\mathcal{B}(\mathbb{R}^2)$. -/
theorem symmetricSigmaField_lt_borel_two :
    symmetricSigmaField 2 < (inferInstance : MeasurableSpace (Fin 2 → ℝ)) := by
  refine lt_iff_le_not_ge.mpr ⟨symmetricSigmaField_le 2, fun hge ↦ ?_⟩
  obtain ⟨_, S₂, -, -, -, -, -, -, hS₂_meas, hS₂_not_symm⟩ :=
    exists_isSymmetricSet_and_not_isSymmetricSet
  exact hS₂_not_symm (measurableSet_symmetricSigmaField_iff.mp (hge S₂ hS₂_meas)).2

/-- For every $n \ge 2$, the symmetric $\sigma$-field $\mathcal{B}^+$ is strictly coarser than the
Borel $\sigma$-field $\mathcal{B}(\mathbb{R}^n)$. -/
theorem symmetricSigmaField_lt_borel {n : ℕ} (hn : 2 ≤ n) :
    symmetricSigmaField n < (inferInstance : MeasurableSpace (Fin n → ℝ)) := by
  refine lt_iff_le_not_ge.mpr ⟨symmetricSigmaField_le n, fun hge ↦ ?_⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let S : Set (Fin n → ℝ) := {x : Fin n → ℝ | x i₀ ≤ 0}
  have hS_meas : MeasurableSet S :=
    (isClosed_le (continuous_apply i₀) continuous_const).measurableSet
  have hS_symm : TauCeti.IsSymmetricSet S :=
    (measurableSet_symmetricSigmaField_iff.mp (hge S hS_meas)).2
  rw [TauCeti.isSymmetricSet_iff] at hS_symm
  let x : Fin n → ℝ := fun i ↦ if i = i₀ then (0 : ℝ) else 1
  have hx : x ∈ S := by simp [S, x]
  have hswap := hS_symm hx (Equiv.swap i₀ i₁)
  simp only [S, Function.comp_apply, Set.mem_ofPred_eq, Equiv.swap_apply_left] at hswap
  have hne : i₁ ≠ i₀ := by
    intro h
    have hval : (1 : ℕ) = 0 := congrArg Fin.val h
    exact absurd hval (by decide)
  have hxi₁ : x i₁ = 1 := by
    change (if i₁ = i₀ then (0 : ℝ) else 1) = 1
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  linarith

end SharpnessAndWitnesses

end Papers.arxiv_2206_00044
