module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Kassel, Thierry Lévy, "On the mean
   projection theorem for determinantal point processes", arXiv:2203.04628,
   https://arxiv.org/abs/2203.04628, DOI: https://doi.org/10.30757/ALEA.v20-17. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2203_04628.SlaterWedge

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Determinantal Configuration Measure, Vanishing Submodules, and Oblique Projections

Formalization of the determinantal point process probability measure $\mu$ on the configuration
space $\mathsf{Conf}_n(S)$, the almost-sure direct-sum decomposition
$\mathcal{C}(S) = H \oplus \mathcal{C}(S; X)$ (Lemma 2.1), the associated oblique projection
$\mathsf{P}_X$, and its specialization to Lagrange polynomial interpolation on $\mathbb{R}$.

## Main declarations
* Configuration space $\mathsf{Conf}_n(S)$ and tuple-to-configuration map:
  `ConfigSpace`, `tupleToFinset`, `tupleToConfig`, `tupleToConfigOr`,
  `tupleToConfigOr_of_injective`, `tupleToConfigOr_of_not_injective`, `measurable_tupleToConfigOr`.
* Determinantal density and probability measure (`\eqref{eq:densitydpp}`):
  `dppDensity`, `dppDensity_def`, `dppDensity_nonneg`, `dppDensity_eq_zero_of_not_injective`,
  `dppDensity_comp_perm`, `dppDensity_of_unitary`, `dppDensity_indep_orthonormalBasis`,
  `integrable_dppDensity`, `integral_dppDensity_eq_one`, `tupleDppMeasure`, `tupleDppMeasure_def`,
  `configDppMeasure`, `configDppMeasure_of_nonempty`, `configDppMeasure_of_isEmpty`,
  `isProbabilityMeasure_tupleDppMeasure`, `isProbabilityMeasure_configDppMeasure`,
  `tupleDppMeasure_integral_eq`, `configDppMeasure_integral_eq`.
* Vanishing submodule $\mathcal{C}(S; X)$, uniqueness sets, Lemma 2.1, and oblique projection
  $\mathsf{P}_X$:
  `vanishingSubmodule`, `isCompl_vanishingSubmodule_iff`, `ae_isCompl_vanishingSubmodule`,
  `obliqueProjCont`, `obliqueProjCont_eq_zero_of_not_isCompl`, `obliqueProjCont_mem_H`,
  `obliqueProjCont_apply_of_mem_H`, `obliqueProjCont_apply_of_mem_set`,
  `obliqueProjCont_eq_of_isCompl`, `obliqueProjCont_eq_of_span_eq`, `polySubmodule`,
  `isCompl_polySubmodule_vanishingSubmodule`, `obliqueProjCont_polySubmodule_eq_lagrange`.

## Source correspondence
Corresponds to `mean-projection-fevrier-2023.tex`
(`arXiv:2203.04628`), Section 2, equations `\eqref{eq:densitydpp}` (lines 130–138, 165)
and Lemma 2.1 (, lines 139–155).

## Formalization Notes
None.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix Polynomial

namespace Papers.arxiv_2203_04628

/-! ### Section 1: Configuration Space $\mathsf{Conf}_n(S)$ & Tuple-to-Configuration Map -/

/-- The configuration space $\mathsf{Conf}_n(S)$ of $n$-element subsets of $S$
(paper Section 2, line 132). -/
@[expose] def ConfigSpace (n : ℕ) (S : Type*) :=
  {X : Finset S // X.card = n}

/-- Extensionality for configurations in `ConfigSpace n S`. -/
@[ext]
theorem ConfigSpace.ext {n : ℕ} {S : Type*} {X Y : ConfigSpace n S}
    (h : X.1 = Y.1) : X = Y :=
  Subtype.ext h

instance instSubsingletonConfigSpaceZero {S : Type*} : Subsingleton (ConfigSpace 0 S) where
  allEq X Y := ConfigSpace.ext (by
    rw [Finset.card_eq_zero.mp X.2, Finset.card_eq_zero.mp Y.2])

noncomputable instance instDecidableEqConfigSpace {n : ℕ} {S : Type*} :
    DecidableEq (ConfigSpace n S) :=
  fun X Y ↦ Classical.propDecidable (X = Y)

/-- The finite subset `{x 0, ..., x (n - 1)} ⊆ S` associated with an `n`-tuple `x : Fin n → S`. -/
@[expose] noncomputable def tupleToFinset {n : ℕ} {S : Type*} (x : Fin n → S) : Finset S :=
  @Finset.image _ _ (Classical.decEq S) x Finset.univ

/-- Membership in `tupleToFinset x`. -/
@[simp]
theorem mem_tupleToFinset {n : ℕ} {S : Type*} (x : Fin n → S) (s : S) :
    s ∈ tupleToFinset x ↔ ∃ i : Fin n, x i = s := by
  simp [tupleToFinset]

/-- Permuting coordinates of `x` leaves `tupleToFinset x` unchanged. -/
theorem tupleToFinset_comp_perm {n : ℕ} {S : Type*} (x : Fin n → S) (σ : Equiv.Perm (Fin n)) :
    tupleToFinset (x ∘ σ) = tupleToFinset x := by
  ext s
  simp only [mem_tupleToFinset, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simp [hi]⟩⟩

/-- The image of an injective `n`-tuple `x : Fin n → S` has cardinality `n`. -/
theorem card_tupleToFinset_of_injective {n : ℕ} {S : Type*} {x : Fin n → S}
    (hx : Function.Injective x) : (tupleToFinset x).card = n := by
  classical
  have heq : tupleToFinset x = Finset.univ.image x := by
    ext s
    simp
  rw [heq, Finset.card_image_of_injective _ hx, Finset.card_fin]

/-- An `n`-tuple whose image has cardinality `n` is injective. -/
theorem injective_of_card_tupleToFinset_eq {n : ℕ} {S : Type*} {x : Fin n → S}
    (hcard : (tupleToFinset x).card = n) : Function.Injective x := by
  classical
  have heq : tupleToFinset x = Finset.univ.image x := by
    ext s
    simp
  rw [heq] at hcard
  have hinjOn := Finset.card_image_iff.mp (hcard.trans (Finset.card_fin n).symm)
  intro i j hij
  exact hinjOn (Finset.mem_univ i) (Finset.mem_univ j) hij

/-- The unordered configuration in `ConfigSpace n S` associated with an injective `n`-tuple
`x : Fin n → S`. -/
@[expose] noncomputable def tupleToConfig {n : ℕ} {S : Type*} (x : Fin n → S)
    (hx : Function.Injective x) : ConfigSpace n S :=
  ⟨tupleToFinset x, card_tupleToFinset_of_injective hx⟩

/-- Permuting coordinates of an injective tuple preserves its `ConfigSpace n S` image. -/
theorem tupleToConfig_comp_perm {n : ℕ} {S : Type*} (x : Fin n → S)
    (hx : Function.Injective x) (σ : Equiv.Perm (Fin n)) :
    tupleToConfig (x ∘ σ) (hx.comp σ.injective) = tupleToConfig x hx :=
  ConfigSpace.ext (tupleToFinset_comp_perm x σ)

/-- Two injective `n`-tuples with the same underlying `Finset S` differ by a permutation of
`Fin n`. -/
theorem exists_perm_eq_of_tupleToFinset_eq {n : ℕ} {S : Type*} {x y : Fin n → S}
    (hy : Function.Injective y) (hxy : tupleToFinset x = tupleToFinset y) :
    ∃ σ : Equiv.Perm (Fin n), x ∘ σ = y := by
  have hex : ∀ i : Fin n, ∃ j : Fin n, x j = y i := by
    intro i
    have hmem : y i ∈ tupleToFinset x := hxy ▸ (mem_tupleToFinset y (y i)).mpr ⟨i, rfl⟩
    exact (mem_tupleToFinset x (y i)).mp hmem
  let f : Fin n → Fin n := fun i ↦ Classical.choose (hex i)
  have hf : ∀ i : Fin n, x (f i) = y i := fun i ↦ Classical.choose_spec (hex i)
  have hfinj : Function.Injective f := by
    intro i₁ i₂ h
    apply hy
    rw [← hf i₁, ← hf i₂, h]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), ?_⟩
  ext i
  exact hf i

/-- Every configuration `X : ConfigSpace n S` is represented by some injective tuple
`x : Fin n → S`. -/
theorem exists_tupleToConfig_eq {n : ℕ} {S : Type*} (X : ConfigSpace n S) :
    ∃ (x : Fin n → S) (hx : Function.Injective x), tupleToConfig x hx = X := by
  let e : Fin n ≃ X.1 := (X.1.equivFin.trans (finCongr X.2)).symm
  let x : Fin n → S := fun i ↦ (e i).1
  have hx : Function.Injective x := fun i j hij ↦ e.injective (Subtype.ext hij)
  refine ⟨x, hx, ConfigSpace.ext ?_⟩
  ext s
  simp only [tupleToConfig, mem_tupleToFinset]
  constructor
  · rintro ⟨i, rfl⟩
    exact (e i).2
  · intro hs
    exact ⟨e.symm ⟨s, hs⟩, by simp [x]⟩

/-- Pushforward measurable space structure on `ConfigSpace n S` from injective `n`-tuples
`{x : Fin n → S // Function.Injective x}`. -/
noncomputable instance instMeasurableSpaceConfigSpace {n : ℕ} {S : Type*} [MeasurableSpace S] :
    MeasurableSpace (ConfigSpace n S) :=
  MeasurableSpace.map
    (fun x : {x : Fin n → S // Function.Injective x} ↦ tupleToConfig x.1 x.2)
    inferInstance

/-- Measurability characterization for maps out of `ConfigSpace n S`. -/
theorem measurable_configSpace_iff {n : ℕ} {S α : Type*} [MeasurableSpace S]
    [MeasurableSpace α] (F : ConfigSpace n S → α) :
    Measurable F ↔
      Measurable (fun x : {x : Fin n → S // Function.Injective x} ↦ F (tupleToConfig x.1 x.2)) :=
  Iff.rfl

/-- Extension of `tupleToConfig` to all of `Fin n → S` using a fallback configuration `X₀` on
non-injective tuples. -/
@[expose] noncomputable def tupleToConfigOr {n : ℕ} {S : Type*} (X₀ : ConfigSpace n S)
    (x : Fin n → S) : ConfigSpace n S := by
  classical
  exact if hx : Function.Injective x then tupleToConfig x hx else X₀

@[simp]
theorem tupleToConfigOr_of_injective {n : ℕ} {S : Type*} (X₀ : ConfigSpace n S)
    {x : Fin n → S} (hx : Function.Injective x) :
    tupleToConfigOr X₀ x = tupleToConfig x hx := by
  classical
  simp [tupleToConfigOr, hx]

@[simp]
theorem tupleToConfigOr_of_not_injective {n : ℕ} {S : Type*} (X₀ : ConfigSpace n S)
    {x : Fin n → S} (hx : ¬ Function.Injective x) :
    tupleToConfigOr X₀ x = X₀ := by
  classical
  simp [tupleToConfigOr, hx]

private lemma measurableSet_injective_tuple {n : ℕ} {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] [T2Space S] :
    MeasurableSet {x : Fin n → S | Function.Injective x} := by
  have heq : {x : Fin n → S | Function.Injective x} =
      ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j), {x : Fin n → S | x i ≠ x j} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, ne_eq]
    exact ⟨fun hx i j hij h ↦ hij (hx h), fun h i j hij ↦ Classical.byContradiction fun hne ↦
      h i j hne hij⟩
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
  have hdiag : MeasurableSet (Set.diagonal S) := isClosed_diagonal.measurableSet
  have hpair : Measurable (fun x : Fin n → S ↦ (x i, x j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hpre : (fun x : Fin n → S ↦ (x i, x j)) ⁻¹' Set.diagonal S =
      {x : Fin n → S | x i = x j} := rfl
  have hcompl : ({x : Fin n → S | x i = x j})ᶜ = {x : Fin n → S | x i ≠ x j} := rfl
  rw [← hcompl, ← hpre]
  exact (hpair hdiag).compl

/-- `tupleToConfigOr X₀` is measurable when `S` is a second-countable Hausdorff Borel space. -/
theorem measurable_tupleToConfigOr {n : ℕ} {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] [T2Space S]
    (X₀ : ConfigSpace n S) :
    Measurable (tupleToConfigOr X₀) := by
  classical
  intro A hA
  have hsub : MeasurableSet {y : {x : Fin n → S // Function.Injective x} |
      tupleToConfig y.1 y.2 ∈ A} := hA
  have hemb : MeasurableEmbedding (Subtype.val :
      {x : Fin n → S // Function.Injective x} → Fin n → S) :=
    MeasurableEmbedding.subtype_coe measurableSet_injective_tuple
  have himg : MeasurableSet (Subtype.val ''
      {y : {x : Fin n → S // Function.Injective x} | tupleToConfig y.1 y.2 ∈ A}) :=
    hemb.measurableSet_image.mpr hsub
  by_cases hX₀ : X₀ ∈ A
  · have hpre : tupleToConfigOr X₀ ⁻¹' A =
        {x : Fin n → S | Function.Injective x}ᶜ ∪
          Subtype.val '' {y : {x : Fin n → S // Function.Injective x} |
            tupleToConfig y.1 y.2 ∈ A} := by
      ext x
      simp only [Set.mem_preimage, tupleToConfigOr, Set.mem_union, Set.mem_compl_iff,
        Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
      by_cases hx : Function.Injective x
      · simp [hx]
      · simp [hx, hX₀]
    rw [hpre]
    exact measurableSet_injective_tuple.compl.union himg
  · have hpre : tupleToConfigOr X₀ ⁻¹' A =
        Subtype.val '' {y : {x : Fin n → S // Function.Injective x} |
          tupleToConfig y.1 y.2 ∈ A} := by
      ext x
      simp only [Set.mem_preimage, tupleToConfigOr, Set.mem_image, Set.mem_ofPred_eq,
        Subtype.exists, exists_and_right, exists_eq_right]
      by_cases hx : Function.Injective x
      · simp [hx]
      · simp [hx, hX₀]
    rw [hpre]
    exact himg

/-! ### Section 2: Determinantal Density & Probability Measure (`\eqref{eq:densitydpp}`) -/

/-- The determinantal density `(n!)⁻¹ |det(φ_j(x_i))_{i,j}|²` on `Fin n → S` associated with
`φ : Fin n → C(S, ℂ)` (paper `\eqref{eq:densitydpp}`, line 134). -/
@[expose] noncomputable def dppDensity {S : Type*} [TopologicalSpace S] (n : ℕ)
    (φ : Fin n → C(S, ℂ)) (x : Fin n → S) : ℝ :=
  ((n.factorial : ℝ))⁻¹ * Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x)

/-- Unfolding of `dppDensity`. -/
theorem dppDensity_def {S : Type*} [TopologicalSpace S] (n : ℕ)
    (φ : Fin n → C(S, ℂ)) (x : Fin n → S) :
    dppDensity n φ x =
      ((n.factorial : ℝ))⁻¹ * Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x) :=
  rfl

/-- Non-negativity of `dppDensity`. -/
theorem dppDensity_nonneg {S : Type*} [TopologicalSpace S] (n : ℕ)
    (φ : Fin n → C(S, ℂ)) (x : Fin n → S) :
    0 ≤ dppDensity n φ x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Complex.normSq_nonneg _)

/-- `dppDensity` vanishes on non-injective tuples (Pauli exclusion). -/
theorem dppDensity_eq_zero_of_not_injective {S : Type*} [TopologicalSpace S] (n : ℕ)
    (φ : Fin n → C(S, ℂ)) {x : Fin n → S} (hx : ¬ Function.Injective x) :
    dppDensity n φ x = 0 := by
  rw [Function.Injective] at hx
  push Not at hx
  obtain ⟨i, j, hy, hij⟩ := hx
  simp [dppDensity, slaterWedge_eq_zero_of_eq (fun k ↦ (φ k : S → ℂ)) x hij hy]

/-- Permutation symmetry of `dppDensity`. -/
theorem dppDensity_comp_perm {S : Type*} [TopologicalSpace S] (n : ℕ)
    (φ : Fin n → C(S, ℂ)) (x : Fin n → S) (σ : Equiv.Perm (Fin n)) :
    dppDensity n φ (x ∘ σ) = dppDensity n φ x := by
  simp only [dppDensity, slaterWedge_comp_perm, map_mul]
  have hsign : Complex.normSq (Equiv.Perm.sign σ : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, one_mul]

/-- Invariance of `dppDensity` under unitary transformations `Uᴴ * U = 1` of the basis `φ`. -/
theorem dppDensity_of_unitary {S : Type*} [TopologicalSpace S] {n : ℕ}
    (φ ψ : Fin n → C(S, ℂ)) (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1)
    (hψ : ∀ j : Fin n, ψ j = ∑ k : Fin n, U k j • φ k) (x : Fin n → S) :
    dppDensity n ψ x = dppDensity n φ x := by
  have hmat : (Matrix.of fun i j : Fin n ↦ ψ j (x i)) =
      (Matrix.of fun i k : Fin n ↦ φ k (x i)) * U := by
    ext i j
    simp only [hψ j, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hwedge : slaterWedge (fun j ↦ (ψ j : S → ℂ)) x =
      slaterWedge (fun k ↦ (φ k : S → ℂ)) x * U.det := by
    rw [slaterWedge_apply, slaterWedge_apply, hmat, Matrix.det_mul]
  have hdetU : Complex.normSq U.det = 1 := by
    have h1 := congrArg Matrix.det hU
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h1
    have hcm : starRingEnd ℂ U.det * U.det = (Complex.normSq U.det : ℂ) := by
      rw [Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have h2 : (Complex.normSq U.det : ℂ) = 1 := by
      rw [← hcm]
      exact h1
    exact Complex.ofReal_injective h2
  simp only [dppDensity, hwedge, map_mul, hdetU, mul_one]

/-- Independence of `dppDensity` from the choice of `L²(S, lam)`-orthonormal basis of the same
span `H` (paper line 136). -/
theorem dppDensity_indep_orthonormalBasis {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {lam : Measure S} {n : ℕ} (φ ψ : Fin n → C(S, ℂ))
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (hφ_orth : ∀ a b : Fin n,
      ∫ s : S, starRingEnd ℂ (φ a s) * φ b s ∂lam = if a = b then 1 else 0)
    (hψ_orth : ∀ a b : Fin n,
      ∫ s : S, starRingEnd ℂ (ψ a s) * ψ b s ∂lam = if a = b then 1 else 0)
    (hspan : Submodule.span ℂ (Set.range φ) = Submodule.span ℂ (Set.range ψ))
    (x : Fin n → S) :
    dppDensity n ψ x = dppDensity n φ x := by
  have hex : ∀ j : Fin n, ∃ c : Fin n → ℂ, ψ j = ∑ k : Fin n, c k • φ k := by
    intro j
    have hmem : ψ j ∈ Submodule.span ℂ (Set.range φ) :=
      hspan ▸ Submodule.subset_span ⟨j, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, hc.symm⟩
  let U : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k j ↦ Classical.choose (hex j) k
  have hψ : ∀ j : Fin n, ψ j = ∑ k : Fin n, U k j • φ k :=
    fun j ↦ Classical.choose_spec (hex j)
  have hU : Uᴴ * U = 1 := by
    ext a b
    have hint_φ (k l : Fin n) :
        Integrable (fun s : S ↦ starRingEnd ℂ (φ k s) * φ l s) lam := by
      have hconj : MemLp (fun s : S ↦ starRingEnd ℂ (φ k s)) 2 lam := by
        rw [memLp_two_iff_integrable_sq_norm
          (Complex.continuous_conj.comp_aestronglyMeasurable
            (hφ_mem k).aestronglyMeasurable)]
        simpa using (memLp_two_iff_integrable_sq_norm
          (hφ_mem k).aestronglyMeasurable).mp (hφ_mem k)
      exact hconj.integrable_mul (hφ_mem l)
    have h_expand (s : S) :
        starRingEnd ℂ (ψ a s) * ψ b s =
          ∑ k : Fin n, ∑ l : Fin n,
            (starRingEnd ℂ (U k a) * U l b) * (starRingEnd ℂ (φ k s) * φ l s) := by
      simp only [hψ a, hψ b, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hint_eq : ∫ s : S, starRingEnd ℂ (ψ a s) * ψ b s ∂lam =
        ∑ k : Fin n, starRingEnd ℂ (U k a) * U k b := by
      simp_rw [h_expand]
      rw [integral_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ (hint_φ k l).const_mul _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun l _ ↦ (hint_φ k l).const_mul _]
      simp [integral_const_mul, hφ_orth]
    have hentry : (Uᴴ * U) a b = ∑ k : Fin n, starRingEnd ℂ (U k a) * U k b := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hentry, ← hint_eq, hψ_orth a b, Matrix.one_apply]
  exact dppDensity_of_unitary φ ψ U hU hψ x

/-- Integrability of `dppDensity n φ` under `lam^{⊗ n}` when each `φ j ∈ L²(S, lam)`. -/
theorem integrable_dppDensity {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {lam : Measure S} [SigmaFinite lam] {n : ℕ} {φ : Fin n → C(S, ℂ)}
    (hφ : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam) :
    Integrable (dppDensity n φ) (piMeas n lam) := by
  have hsl : MemLp (slaterWedge (fun j ↦ (φ j : S → ℂ))) 2 (piMeas n lam) :=
    slaterWedge_memLp hφ
  have hsq : Integrable (fun x : Fin n → S ↦
      ‖slaterWedge (fun j ↦ (φ j : S → ℂ)) x‖ ^ 2) (piMeas n lam) :=
    (memLp_two_iff_integrable_sq_norm hsl.aestronglyMeasurable).mp hsl
  have heq : dppDensity n φ = fun x : Fin n → S ↦
      ((n.factorial : ℝ))⁻¹ * ‖slaterWedge (fun j ↦ (φ j : S → ℂ)) x‖ ^ 2 := by
    ext x
    simp [dppDensity, Complex.normSq_eq_norm_sq]
  rw [heq]
  exact hsq.const_mul _

/-- Total mass of `dppDensity n φ` under `lam^{⊗ n}` equals `1` for an `L²(S, lam)`-orthonormal
family `φ` (paper line 165). -/
theorem integral_dppDensity_eq_one {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {lam : Measure S} [SigmaFinite lam] {n : ℕ} {φ : Fin n → C(S, ℂ)}
    (hφ : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (horth : ∀ a b : Fin n,
      ∫ s : S, starRingEnd ℂ (φ a s) * φ b s ∂lam = if a = b then 1 else 0) :
    ∫ x : Fin n → S, dppDensity n φ x ∂(piMeas n lam) = 1 := by
  let g : Fin n → S → ℂ := fun j s ↦ φ j s
  have hsl : MemLp (slaterWedge g) 2 (piMeas n lam) := slaterWedge_memLp hφ
  have hconj_mem : MemLp (fun x : Fin n → S ↦ starRingEnd ℂ (slaterWedge g x)) 2
      (piMeas n lam) := by
    rw [memLp_two_iff_integrable_sq_norm
      (Complex.continuous_conj.comp_aestronglyMeasurable hsl.aestronglyMeasurable)]
    simpa using (memLp_two_iff_integrable_sq_norm hsl.aestronglyMeasurable).mp hsl
  have hint_cx : Integrable (fun x : Fin n → S ↦
      ((n.factorial : ℂ))⁻¹ * (starRingEnd ℂ (slaterWedge g x) * slaterWedge g x))
      (piMeas n lam) :=
    (hconj_mem.integrable_mul hsl).const_mul _
  have hre : dppDensity n φ = fun x : Fin n → S ↦
      (((n.factorial : ℂ))⁻¹ * (starRingEnd ℂ (slaterWedge g x) * slaterWedge g x)).re := by
    ext x
    have hcm : starRingEnd ℂ (slaterWedge g x) * slaterWedge g x =
        (Complex.normSq (slaterWedge g x) : ℂ) := by
      rw [Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp [dppDensity, g, hcm]
  rw [hre]
  refine (integral_re hint_cx).trans ?_
  rw [integral_const_mul, andreief_heine_integral hφ hφ]
  have hone : (Matrix.of fun i j : Fin n ↦ ∫ s : S, starRingEnd ℂ (g i s) * g j s ∂lam) = 1 := by
    ext i j
    simp [g, horth, Matrix.one_apply]
  rw [hone, Matrix.det_one]
  exact Complex.one_re

/-- The determinantal probability measure on ordered `n`-tuples `Fin n → S` with density
`dppDensity n φ` with respect to `lam^{⊗ n}` (paper `\eqref{eq:densitydpp}`, line 134). -/
@[expose] noncomputable def tupleDppMeasure {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {n : ℕ} (lam : Measure S) (φ : Fin n → C(S, ℂ)) : Measure (Fin n → S) :=
  (piMeas n lam).withDensity (fun x ↦ ENNReal.ofReal (dppDensity n φ x))

/-- Unfolding of `tupleDppMeasure`. -/
theorem tupleDppMeasure_def {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {n : ℕ} (lam : Measure S) (φ : Fin n → C(S, ℂ)) :
    tupleDppMeasure lam φ =
      (piMeas n lam).withDensity (fun x ↦ ENNReal.ofReal (dppDensity n φ x)) :=
  rfl

/-- The determinantal probability measure $\mu$ on $\mathsf{Conf}_n(S)$ induced by pushforward of
`tupleDppMeasure lam φ` (paper `\eqref{eq:densitydpp}`, line 134). -/
@[expose] noncomputable def configDppMeasure {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {n : ℕ} (lam : Measure S) (φ : Fin n → C(S, ℂ)) : Measure (ConfigSpace n S) := by
  classical
  exact if hne : Nonempty (ConfigSpace n S) then
    Measure.map (tupleToConfigOr hne.some) (tupleDppMeasure lam φ)
  else
    0

/-- Characterization of `configDppMeasure` when `ConfigSpace n S` is nonempty. -/
theorem configDppMeasure_of_nonempty {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {n : ℕ} (lam : Measure S) (φ : Fin n → C(S, ℂ)) (hne : Nonempty (ConfigSpace n S)) :
    configDppMeasure lam φ = Measure.map (tupleToConfigOr hne.some) (tupleDppMeasure lam φ) := by
  classical
  simp only [configDppMeasure, hne, ↓reduceDIte]

/-- Vanishing of `configDppMeasure` when `ConfigSpace n S` is empty. -/
theorem configDppMeasure_of_isEmpty {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {n : ℕ} (lam : Measure S) (φ : Fin n → C(S, ℂ)) (hne : ¬ Nonempty (ConfigSpace n S)) :
    configDppMeasure lam φ = 0 := by
  classical
  simp only [configDppMeasure, hne, ↓reduceDIte]

/-- `tupleDppMeasure lam φ` is a probability measure whenever `φ` is `L²(S, lam)`-orthonormal. -/
theorem isProbabilityMeasure_tupleDppMeasure {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {lam : Measure S} [SigmaFinite lam] {n : ℕ} {φ : Fin n → C(S, ℂ)}
    (hφ : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (horth : ∀ a b : Fin n,
      ∫ s : S, starRingEnd ℂ (φ a s) * φ b s ∂lam = if a = b then 1 else 0) :
    IsProbabilityMeasure (tupleDppMeasure lam φ) := by
  rw [isProbabilityMeasure_iff, tupleDppMeasure, withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_dppDensity hφ)
    (Filter.Eventually.of_forall (dppDensity_nonneg n φ)),
    integral_dppDensity_eq_one hφ horth, ENNReal.ofReal_one]

/-- `configDppMeasure lam φ` is a probability measure whenever `φ` is `L²(S, lam)`-orthonormal. -/
theorem isProbabilityMeasure_configDppMeasure {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] [T2Space S]
    {lam : Measure S} [SigmaFinite lam] {n : ℕ} {φ : Fin n → C(S, ℂ)}
    (hφ : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (horth : ∀ a b : Fin n,
      ∫ s : S, starRingEnd ℂ (φ a s) * φ b s ∂lam = if a = b then 1 else 0) :
    IsProbabilityMeasure (configDppMeasure lam φ) := by
  have hprob : IsProbabilityMeasure (tupleDppMeasure lam φ) :=
    isProbabilityMeasure_tupleDppMeasure hφ horth
  have hne : Nonempty (ConfigSpace n S) := by
    by_contra hnot
    have hzero : tupleDppMeasure lam φ = 0 := by
      rw [tupleDppMeasure, withDensity_eq_zero_iff]
      · refine Filter.Eventually.of_forall fun x ↦ ?_
        have hx : ¬ Function.Injective x := fun hinj ↦ hnot ⟨tupleToConfig x hinj⟩
        simp [dppDensity_eq_zero_of_not_injective n φ hx]
      · exact (Continuous.measurable (by
          refine ENNReal.continuous_ofReal.comp (continuous_const.mul ?_)
          exact Complex.continuous_normSq.comp (slaterWedgeCont φ).continuous)).aemeasurable
    have huniv := hprob.measure_univ
    rw [hzero] at huniv
    simp at huniv
  have hcfg : configDppMeasure lam φ =
      Measure.map (tupleToConfigOr hne.some) (tupleDppMeasure lam φ) := by
    classical
    simp only [configDppMeasure, hne, ↓reduceDIte]
  rw [hcfg]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_tupleToConfigOr hne.some).aemeasurable).mpr hprob

private lemma measurable_dppDensity {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] (n : ℕ) (φ : Fin n → C(S, ℂ)) :
    Measurable (dppDensity n φ) := by
  refine Continuous.measurable (continuous_const.mul ?_)
  exact Complex.continuous_normSq.comp (slaterWedgeCont φ).continuous

/-- Expectation formula on ordered `n`-tuples with respect to `tupleDppMeasure lam φ`
(paper `\eqref{eq:densitydpp}`, line 134). -/
theorem tupleDppMeasure_integral_eq {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S]
    (lam : Measure S) {n : ℕ} (φ : Fin n → C(S, ℂ)) (f : (Fin n → S) → ℂ) :
    ∫ x : Fin n → S, f x ∂(tupleDppMeasure lam φ) =
      ((n.factorial : ℂ))⁻¹ *
        ∫ x : Fin n → S,
          f x * (Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x) : ℂ) ∂(piMeas n lam) := by
  rw [tupleDppMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_dppDensity n φ).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (dppDensity_nonneg n φ x), dppDensity, Complex.real_smul]
  push_cast
  ring

/-- Expectation formula on configurations $\mathsf{Conf}_n(S)$ with respect to
`configDppMeasure lam φ` (paper `\eqref{eq:densitydpp}`, line 134). -/
theorem configDppMeasure_integral_eq {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] [T2Space S]
    (lam : Measure S) {n : ℕ} (φ : Fin n → C(S, ℂ)) {T : ConfigSpace n S → ℂ}
    (hT : AEStronglyMeasurable T (configDppMeasure lam φ)) :
    ∫ X : ConfigSpace n S, T X ∂(configDppMeasure lam φ) =
      ((n.factorial : ℂ))⁻¹ *
        ∫ x : Fin n → S,
          (by classical exact if hx : Function.Injective x then T (tupleToConfig x hx) else 0) *
            (Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x) : ℂ) ∂(piMeas n lam) := by
  classical
  by_cases hne : Nonempty (ConfigSpace n S)
  · have hcfg : configDppMeasure lam φ =
        Measure.map (tupleToConfigOr hne.some) (tupleDppMeasure lam φ) := by
      simp only [configDppMeasure, hne, ↓reduceDIte]
    rw [hcfg, integral_map (measurable_tupleToConfigOr hne.some).aemeasurable (hcfg ▸ hT),
      tupleDppMeasure_integral_eq]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : Function.Injective x
    · simp [tupleToConfigOr, hx]
    · have hsw : slaterWedge (fun j ↦ (φ j : S → ℂ)) x = 0 := by
        rw [Function.Injective] at hx
        push Not at hx
        obtain ⟨i, j, hy, hij⟩ := hx
        exact slaterWedge_eq_zero_of_eq _ x hij hy
      simp [tupleToConfigOr, hx, hsw]
  · have hcfg : configDppMeasure lam φ = 0 := by
      simp only [configDppMeasure, hne, ↓reduceDIte]
    rw [hcfg, integral_zero_measure]
    have hzero_fn : (fun x : Fin n → S ↦
        (if hx : Function.Injective x then T (tupleToConfig x hx) else 0) *
          (Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x) : ℂ)) = fun _ ↦ 0 := by
      ext x
      have hx : ¬ Function.Injective x := fun hinj ↦ hne ⟨tupleToConfig x hinj⟩
      simp [hx]
    rw [hzero_fn, integral_zero, mul_zero]

/-! ### Section 3: Vanishing Submodule $\mathcal{C}(S; X)$, Lemma 2.1, & Oblique Projection -/

/-- The submodule $\mathcal{C}(S; X) = \{f \in \mathcal{C}(S) : f|_X = 0\}$ of continuous
complex-valued functions on $S$ vanishing on $X \subseteq S$ (paper line 140). -/
@[expose] def vanishingSubmodule (S : Type*) [TopologicalSpace S] (X : Finset S) :
    Submodule ℂ C(S, ℂ) where
  carrier := {f : C(S, ℂ) | ∀ x ∈ X, f x = 0}
  add_mem' hf hg x hx := by simp [hf x hx, hg x hx]
  zero_mem' _ _ := rfl
  smul_mem' c {f} hf x hx := by simp [hf x hx]

/-- Membership characterization for `vanishingSubmodule S X`. -/
@[simp]
theorem mem_vanishingSubmodule {S : Type*} [TopologicalSpace S] (X : Finset S) (f : C(S, ℂ)) :
    f ∈ vanishingSubmodule S X ↔ ∀ x ∈ X, f x = 0 :=
  Iff.rfl

/-- Algebraic uniqueness-set equivalence: for an `n`-dimensional subspace `H ⊆ C(S, ℂ)` spanned by
`φ : Fin n → C(S, ℂ)` and an `n`-element set `X : Finset S`, `C(S, ℂ) = H ⊕ C(S; X)` holds
if and only if `slaterWedge φ x ≠ 0` for every enumeration `x` of `X` (paper Lemma 2.1,
lines 142–150). -/
theorem isCompl_vanishingSubmodule_iff {S : Type*} [TopologicalSpace S]
    (H : Submodule ℂ C(S, ℂ)) [FiniteDimensional ℂ H] {n : ℕ}
    (hdim : Module.finrank ℂ H = n) (φ : Fin n → C(S, ℂ))
    (hspan : Submodule.span ℂ (Set.range φ) = H)
    (X : Finset S) (hX : X.card = n) :
    IsCompl H (vanishingSubmodule S X) ↔
      ∀ x : Fin n → S, tupleToFinset x = X →
        slaterWedge (fun j ↦ (φ j : S → ℂ)) x ≠ 0 := by
  let e : Fin n ≃ X := (X.equivFin.trans (finCongr hX)).symm
  let x₀ : Fin n → S := fun i ↦ (e i).1
  have hx₀_set : tupleToFinset x₀ = X := by
    ext s
    simp only [mem_tupleToFinset]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hs ↦ ⟨e.symm ⟨s, hs⟩, by simp [x₀]⟩⟩
  let v : Fin n → H := fun j ↦ ⟨φ j, hspan ▸ Submodule.subset_span ⟨j, rfl⟩⟩
  have hv_span : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rintro ⟨f, hf⟩ _
    have hf' : f ∈ Submodule.span ℂ (Set.range φ) := hspan.symm ▸ hf
    rw [Submodule.mem_span_range_iff_exists_fun] at hf'
    obtain ⟨c, rfl⟩ := hf'
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨c, Subtype.ext (by simp [v])⟩
  let b : Module.Basis (Fin n) ℂ H :=
    basisOfTopLeSpanOfCardEqFinrank v hv_span (by simp [hdim])
  let ev : H →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun f i ↦ (f : C(S, ℂ)) (x₀ i)
      map_add' := fun f g ↦ by ext i; simp
      map_smul' := fun c f ↦ by ext i; simp }
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j : Fin n ↦ φ j (x₀ i)
  have hev_basis (j : Fin n) : ev (b j) = fun i : Fin n ↦ M i j := by
    ext i
    simp [ev, M, b, v, coe_basisOfTopLeSpanOfCardEqFinrank]
  have hbij_iff_det : Function.Bijective ev ↔
      slaterWedge (fun j ↦ (φ j : S → ℂ)) x₀ ≠ 0 := by
    rw [slaterWedge_apply]
    change Function.Bijective ev ↔ M.det ≠ 0
    constructor
    · intro hbij
      let e_lin := LinearEquiv.ofBijective ev hbij
      let e_k (k : Fin n) : Fin n → ℂ := Pi.single k 1
      let N : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j k : Fin n ↦
        b.repr (e_lin.symm (e_k k)) j
      have hMN : M * N = 1 := by
        ext i k
        have h1 : ev (e_lin.symm (e_k k)) i = e_k k i :=
          congrFun (e_lin.apply_symm_apply (e_k k)) i
        have hsum : e_lin.symm (e_k k) =
            ∑ j : Fin n, b.repr (e_lin.symm (e_k k)) j • b j :=
          (b.sum_repr _).symm
        rw [hsum, map_sum] at h1
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hev_basis, smul_eq_mul] at h1
        simpa [Matrix.mul_apply, N, Matrix.one_apply, e_k, Pi.single_apply, eq_comm,
          mul_comm] using h1
      intro hdet0
      have h1 := congrArg Matrix.det hMN
      rw [Matrix.det_mul, hdet0, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1
    · intro hdet
      have hdet_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
      constructor
      · intro f₁ f₂ hfeq
        have hc : M *ᵥ (⇑(b.repr f₁) - ⇑(b.repr f₂)) = 0 := by
          ext i
          have h1 : ev f₁ i = ev f₂ i := congrFun hfeq i
          have hrepr (f : H) : ev f i = ∑ j : Fin n, M i j * b.repr f j := by
            conv_lhs => rw [← b.sum_repr f]
            rw [map_sum]
            simp [Finset.sum_apply, map_smul, Pi.smul_apply, hev_basis, mul_comm]
          rw [hrepr f₁, hrepr f₂] at h1
          simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, sub_eq_zero.mpr h1]
        have hdiff0 : (⇑(b.repr f₁) - ⇑(b.repr f₂) : Fin n → ℂ) = 0 := by
          calc
            (⇑(b.repr f₁) - ⇑(b.repr f₂) : Fin n → ℂ)
                = (M⁻¹ * M) *ᵥ (⇑(b.repr f₁) - ⇑(b.repr f₂)) := by
                  rw [Matrix.nonsing_inv_mul _ hdet_unit, Matrix.one_mulVec]
            _ = M⁻¹ *ᵥ (M *ᵥ (⇑(b.repr f₁) - ⇑(b.repr f₂))) := by
                  rw [← Matrix.mulVec_mulVec]
            _ = 0 := by rw [hc, Matrix.mulVec_zero]
        exact b.repr.injective (DFunLike.ext' (sub_eq_zero.mp hdiff0))
      · intro w
        refine ⟨∑ j : Fin n, (M⁻¹ *ᵥ w) j • b j, ?_⟩
        ext i
        rw [map_sum]
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hev_basis, smul_eq_mul]
        calc
          ∑ x : Fin n, (M⁻¹ *ᵥ w) x * M i x = (M *ᵥ (M⁻¹ *ᵥ w)) i := by
            simp [Matrix.mulVec, dotProduct, mul_comm]
          _ = ((M * M⁻¹) *ᵥ w) i := by
            rw [Matrix.mulVec_mulVec]
          _ = w i := by
            rw [Matrix.mul_nonsing_inv _ hdet_unit, Matrix.one_mulVec]
  have hcompl_iff_bij : IsCompl H (vanishingSubmodule S X) ↔ Function.Bijective ev := by
    constructor
    · intro hcompl
      have hinj : Function.Injective ev := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro f hf
        rw [LinearMap.mem_ker] at hf
        have hfV : (f : C(S, ℂ)) ∈ vanishingSubmodule S X := by
          intro s hs
          obtain ⟨i, rfl⟩ := (mem_tupleToFinset x₀ s).mp (hx₀_set ▸ hs)
          exact congrFun hf i
        have hmem : (f : C(S, ℂ)) ∈ H ⊓ vanishingSubmodule S X := ⟨f.2, hfV⟩
        rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
        exact Subtype.ext hmem
      have hsurj : Function.Surjective ev :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by simp [hdim])).mp hinj
      exact ⟨hinj, hsurj⟩
    · intro hbij
      rw [isCompl_iff, disjoint_iff, Submodule.eq_bot_iff, codisjoint_iff,
        eq_top_iff]
      refine ⟨?_, ?_⟩
      · intro g hg
        obtain ⟨hgH, hgV⟩ := hg
        have hker : (⟨g, hgH⟩ : H) ∈ LinearMap.ker ev := by
          rw [LinearMap.mem_ker]
          ext i
          exact hgV (x₀ i) (hx₀_set ▸ (mem_tupleToFinset x₀ (x₀ i)).mpr ⟨i, rfl⟩)
        rw [LinearMap.ker_eq_bot.mpr hbij.1, Submodule.mem_bot] at hker
        exact congrArg Subtype.val hker
      · intro g _
        obtain ⟨h, hh⟩ := hbij.2 (fun i ↦ g (x₀ i))
        have hgV : g - (h : C(S, ℂ)) ∈ vanishingSubmodule S X := by
          intro s hs
          obtain ⟨i, rfl⟩ := (mem_tupleToFinset x₀ s).mp (hx₀_set ▸ hs)
          simp [← congrFun hh i, ev]
        rw [← add_sub_cancel (h : C(S, ℂ)) g]
        exact Submodule.add_mem_sup h.2 hgV
  rw [hcompl_iff_bij, hbij_iff_det]
  refine ⟨fun h0 x hx ↦ ?_, fun hall ↦ hall x₀ hx₀_set⟩
  have hcardx : (tupleToFinset x).card = n := by rw [hx, hX]
  obtain ⟨σ, hσ⟩ := exists_perm_eq_of_tupleToFinset_eq
    (injective_of_card_tupleToFinset_eq hcardx) (hx₀_set.trans hx.symm)
  rw [← hσ, slaterWedge_comp_perm]
  have hsign : (Equiv.Perm.sign σ : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  exact mul_ne_zero hsign h0

/-- **Lemma 2.1**: for the determinantal probability measure $\mu$
associated with an $n$-dimensional subspace $H \subseteq \mathcal{C}(S)$, the direct-sum
decomposition $\mathcal{C}(S) = H \oplus \mathcal{C}(S; X)$ holds for $\mu$-almost every
$X \in \mathsf{Conf}_n(S)$ (paper lines 142–150). -/
theorem ae_isCompl_vanishingSubmodule {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] [T2Space S]
    (lam : Measure S) (H : Submodule ℂ C(S, ℂ)) [FiniteDimensional ℂ H] {n : ℕ}
    (hdim : Module.finrank ℂ H = n) (φ : Fin n → C(S, ℂ))
    (hspan : Submodule.span ℂ (Set.range φ) = H) :
    ∀ᵐ X ∂(configDppMeasure lam φ), IsCompl H (vanishingSubmodule S X.1) := by
  classical
  rw [ae_iff]
  have h_inj_imp : ∀ (x : Fin n → S) (hx : Function.Injective x),
      ¬ IsCompl H (vanishingSubmodule S (tupleToConfig x hx).1) →
        dppDensity n φ x = 0 := by
    intro x hx hnot_compl
    have hiff := isCompl_vanishingSubmodule_iff H hdim φ hspan
      (tupleToConfig x hx).1 (tupleToConfig x hx).2
    have hnot : ¬ ∀ y : Fin n → S, tupleToFinset y = (tupleToConfig x hx).1 →
        slaterWedge (fun j ↦ (φ j : S → ℂ)) y ≠ 0 := fun hall ↦ hnot_compl (hiff.mpr hall)
    push Not at hnot
    obtain ⟨y, hy_set, hy_zero⟩ := hnot
    obtain ⟨σ, hσ⟩ := exists_perm_eq_of_tupleToFinset_eq hx hy_set
    have hx_zero : slaterWedge (fun j ↦ (φ j : S → ℂ)) x = 0 := by
      have h1 := slaterWedge_comp_perm (fun j ↦ (φ j : S → ℂ)) y σ
      rw [hσ, hy_zero, mul_zero] at h1
      exact h1
    simp [dppDensity, hx_zero]
  by_cases hne : Nonempty (ConfigSpace n S)
  · have hcfg : configDppMeasure lam φ =
        Measure.map (tupleToConfigOr hne.some) (tupleDppMeasure lam φ) := by
      simp only [configDppMeasure, hne, ↓reduceDIte]
    have hBad_meas : MeasurableSet
        {X : ConfigSpace n S | ¬ IsCompl H (vanishingSubmodule S X.1)} := by
      change MeasurableSet
        {y : {x : Fin n → S // Function.Injective x} |
          ¬ IsCompl H (vanishingSubmodule S (tupleToConfig y.1 y.2).1)}
      have hset_eq :
          {y : {x : Fin n → S // Function.Injective x} |
            ¬ IsCompl H (vanishingSubmodule S (tupleToConfig y.1 y.2).1)} =
          Subtype.val ⁻¹' {x : Fin n → S | dppDensity n φ x = 0} := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_preimage]
        refine ⟨h_inj_imp y.1 y.2, fun hd0 hcompl ↦ ?_⟩
        have hiff := (isCompl_vanishingSubmodule_iff H hdim φ hspan
          (tupleToConfig y.1 y.2).1 (tupleToConfig y.1 y.2).2).mp hcompl y.1 rfl
        have hfac : ((n.factorial : ℝ))⁻¹ ≠ 0 :=
          inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
        have hnsq : Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) y.1) = 0 :=
          (mul_eq_zero.mp hd0).resolve_left hfac
        exact hiff (Complex.normSq_eq_zero.mp hnsq)
      rw [hset_eq]
      exact measurable_subtype_coe ((measurable_dppDensity n φ) (measurableSet_singleton 0))
    rw [hcfg, Measure.map_apply (measurable_tupleToConfigOr hne.some) hBad_meas]
    have hsub : tupleToConfigOr hne.some ⁻¹'
        {X : ConfigSpace n S | ¬ IsCompl H (vanishingSubmodule S X.1)} ⊆
        {x : Fin n → S | dppDensity n φ x = 0} := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, tupleToConfigOr] at hx ⊢
      by_cases hinj : Function.Injective x
      · simp only [hinj, ↓reduceDIte] at hx
        exact h_inj_imp x hinj hx
      · exact dppDensity_eq_zero_of_not_injective n φ hinj
    refine measure_mono_null hsub ?_
    have hmeas_zero : MeasurableSet {x : Fin n → S | dppDensity n φ x = 0} :=
      (measurable_dppDensity n φ) (measurableSet_singleton 0)
    rw [tupleDppMeasure, withDensity_apply _ hmeas_zero,
      setLIntegral_eq_zero_iff' hmeas_zero
        (measurable_dppDensity n φ).ennreal_ofReal.aemeasurable]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx
    simp [hx]
  · simp [configDppMeasure, hne]

/-- The oblique projection $\mathsf{P}_X$ onto $H$ parallel to $\mathcal{C}(S; X)$ when
$\mathcal{C}(S) = H \oplus \mathcal{C}(S; X)$, and `0` otherwise (paper Lemma 2.1, line 148). -/
@[expose] noncomputable def obliqueProjCont {S : Type*} [TopologicalSpace S]
    (H : Submodule ℂ C(S, ℂ)) (X : Finset S) : C(S, ℂ) →ₗ[ℂ] C(S, ℂ) := by
  classical
  exact if hX : IsCompl H (vanishingSubmodule S X) then
    H.subtype.comp (Submodule.projectionOnto H (vanishingSubmodule S X) hX)
  else
    0

/-- `obliqueProjCont H X` vanishes when `H` and `vanishingSubmodule S X` are not complementary. -/
@[simp]
theorem obliqueProjCont_eq_zero_of_not_isCompl {S : Type*} [TopologicalSpace S]
    {H : Submodule ℂ C(S, ℂ)} {X : Finset S}
    (hX : ¬ IsCompl H (vanishingSubmodule S X)) :
    obliqueProjCont H X = 0 := by
  classical
  simp only [obliqueProjCont, hX, ↓reduceDIte]

/-- The range of `obliqueProjCont H X` is contained in `H`. -/
theorem obliqueProjCont_mem_H {S : Type*} [TopologicalSpace S]
    (H : Submodule ℂ C(S, ℂ)) (X : Finset S) (f : C(S, ℂ)) :
    obliqueProjCont H X f ∈ H := by
  classical
  rw [obliqueProjCont]
  split_ifs with hX
  · exact (Submodule.projectionOnto H (vanishingSubmodule S X) hX f).2
  · exact H.zero_mem

/-- `obliqueProjCont H X` acts as the identity on `H` whenever
`IsCompl H (vanishingSubmodule S X)`. -/
theorem obliqueProjCont_apply_of_mem_H {S : Type*} [TopologicalSpace S]
    {H : Submodule ℂ C(S, ℂ)} {X : Finset S}
    (hX : IsCompl H (vanishingSubmodule S X)) {f : C(S, ℂ)} (hf : f ∈ H) :
    obliqueProjCont H X f = f := by
  classical
  simp only [obliqueProjCont, hX, ↓reduceDIte, LinearMap.comp_apply, Submodule.subtype_apply]
  exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hX ⟨f, hf⟩)

/-- `obliqueProjCont H X` vanishes on `vanishingSubmodule S X` whenever
`IsCompl H (vanishingSubmodule S X)`. -/
theorem obliqueProjCont_apply_of_mem_vanishing {S : Type*} [TopologicalSpace S]
    {H : Submodule ℂ C(S, ℂ)} {X : Finset S}
    (hX : IsCompl H (vanishingSubmodule S X)) {f : C(S, ℂ)}
    (hf : f ∈ vanishingSubmodule S X) :
    obliqueProjCont H X f = 0 := by
  classical
  simp only [obliqueProjCont, hX, ↓reduceDIte, LinearMap.comp_apply, Submodule.subtype_apply]
  exact congrArg Subtype.val (Submodule.projectionOnto_apply_right hX ⟨f, hf⟩)

/-- `obliqueProjCont H X f` agrees with `f` at every point `s ∈ X` whenever
`IsCompl H (vanishingSubmodule S X)` (paper Lemma 2.1, line 149). -/
theorem obliqueProjCont_apply_of_mem_set {S : Type*} [TopologicalSpace S]
    {H : Submodule ℂ C(S, ℂ)} {X : Finset S}
    (hX : IsCompl H (vanishingSubmodule S X)) (f : C(S, ℂ)) {s : S} (hs : s ∈ X) :
    obliqueProjCont H X f s = f s := by
  have hsub : f - obliqueProjCont H X f ∈ vanishingSubmodule S X := by
    rw [← Submodule.projectionOnto_apply_eq_zero_iff (p := H) hX, map_sub]
    have hproj : Submodule.projectionOnto H (vanishingSubmodule S X) hX
        (obliqueProjCont H X f) =
        Submodule.projectionOnto H (vanishingSubmodule S X) hX f := by
      classical
      simp only [obliqueProjCont, hX, ↓reduceDIte, LinearMap.comp_apply, Submodule.subtype_apply]
      exact Submodule.projectionOnto_apply_left hX _
    rw [hproj, sub_self]
  have h0 : (f - obliqueProjCont H X f) s = 0 := hsub s hs
  exact (sub_eq_zero.mp h0).symm

/-- Uniqueness characterization of `obliqueProjCont H X f`: it is the unique element of `H`
agreeing with `f` on `X` (paper line 149). -/
theorem eq_obliqueProjCont_apply_of_mem_H_of_eq_on {S : Type*} [TopologicalSpace S]
    {H : Submodule ℂ C(S, ℂ)} {X : Finset S}
    (hX : IsCompl H (vanishingSubmodule S X)) {f g : C(S, ℂ)}
    (hgH : g ∈ H) (hgX : ∀ s ∈ X, g s = f s) :
    g = obliqueProjCont H X f := by
  have hdiff_H : g - obliqueProjCont H X f ∈ H :=
    H.sub_mem hgH (obliqueProjCont_mem_H H X f)
  have hdiff_V : g - obliqueProjCont H X f ∈ vanishingSubmodule S X := by
    intro s hs
    simp [hgX s hs, obliqueProjCont_apply_of_mem_set hX f hs]
  have hmem : g - obliqueProjCont H X f ∈ H ⊓ vanishingSubmodule S X := ⟨hdiff_H, hdiff_V⟩
  rw [hX.inf_eq_bot, Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-- Explicit linear-system formula for `obliqueProjCont H X f` in terms of any spanning family
`φ : Fin n → C(S, ℂ)` of `H` and enumeration `x : Fin n → S` of `X` (paper Lemma 2.1,
lines 147–149). -/
theorem obliqueProjCont_eq_of_isCompl {S : Type*} [TopologicalSpace S]
    {H : Submodule ℂ C(S, ℂ)} {X : Finset S}
    (hX : IsCompl H (vanishingSubmodule S X)) {n : ℕ}
    {φ : Fin n → C(S, ℂ)} (hφ : ∀ j : Fin n, φ j ∈ H)
    {x : Fin n → S} (hx : tupleToFinset x = X)
    (f : C(S, ℂ)) {α : Fin n → ℂ}
    (hα : (Matrix.of fun i j : Fin n ↦ φ j (x i)) *ᵥ α = fun i : Fin n ↦ f (x i)) :
    obliqueProjCont H X f = ∑ j : Fin n, α j • φ j := by
  symm
  refine eq_obliqueProjCont_apply_of_mem_H_of_eq_on hX
    (Submodule.sum_mem H fun j _ ↦ H.smul_mem (α j) (hφ j)) ?_
  intro s hs
  obtain ⟨i, rfl⟩ := (mem_tupleToFinset x s).mp (hx ▸ hs)
  have hi := congrFun hα i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hi
  simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  calc
    ∑ j : Fin n, α j * φ j (x i) = ∑ j : Fin n, φ j (x i) * α j := by
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    _ = f (x i) := hi

/-- Independence of the oblique projection $\mathsf{P}_X$ from the choice of spanning family or
ambient inner-product structure: two spanning families `φ₁, φ₂` of the same subspace `H` induce
the exact same operator `obliqueProjCont H X` (paper Section 2, line 152). -/
theorem obliqueProjCont_eq_of_span_eq {S : Type*} [TopologicalSpace S] {n : ℕ}
    (φ₁ φ₂ : Fin n → C(S, ℂ))
    (hspan : Submodule.span ℂ (Set.range φ₁) = Submodule.span ℂ (Set.range φ₂))
    (X : Finset S) :
    obliqueProjCont (Submodule.span ℂ (Set.range φ₁)) X =
      obliqueProjCont (Submodule.span ℂ (Set.range φ₂)) X := by
  rw [hspan]

/-! ### Section 4: Polynomial Subspace on $\mathbb{R}$ & Lagrange Interpolation -/

/-- Continuous monomial function `t ↦ (t : ℂ) ^ k` in `C(ℝ, ℂ)`. -/
@[expose] noncomputable def realMonomialCont (k : ℕ) : C(ℝ, ℂ) where
  toFun t := (t : ℂ) ^ k
  continuous_toFun := Complex.continuous_ofReal.pow k

/-- Evaluation of `realMonomialCont k`. -/
@[simp]
theorem realMonomialCont_apply (k : ℕ) (t : ℝ) :
    realMonomialCont k t = (t : ℂ) ^ k :=
  rfl

/-- The `n`-dimensional subspace of `C(ℝ, ℂ)` consisting of polynomial functions of degree
strictly less than `n` (paper Section 2, line 154). -/
@[expose] noncomputable def polySubmodule (n : ℕ) : Submodule ℂ C(ℝ, ℂ) :=
  Submodule.span ℂ (Set.range (fun k : Fin n ↦ realMonomialCont k.1))

/-- Characterization of `polySubmodule n` as continuous functions induced by polynomials in
`Polynomial.degreeLT ℂ n`. -/
theorem mem_polySubmodule_iff (n : ℕ) (f : C(ℝ, ℂ)) :
    f ∈ polySubmodule n ↔ ∃ p ∈ Polynomial.degreeLT ℂ n, ∀ t : ℝ, f t = p.eval (t : ℂ) := by
  rw [polySubmodule, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ k.1, ?_, ?_⟩
    · rw [Polynomial.mem_degreeLT]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k _ ↦ ?_
      calc
        (Polynomial.C (c k) * Polynomial.X ^ k.1).degree
            ≤ (Polynomial.C (c k)).degree + (Polynomial.X ^ k.1 : ℂ[X]).degree :=
              Polynomial.degree_mul_le _ _
        _ ≤ 0 + (k.1 : WithBot ℕ) := by
              gcongr
              · exact Polynomial.degree_C_le
              · exact Polynomial.degree_X_pow_le k.1
        _ = (k.1 : WithBot ℕ) := zero_add _
        _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr k.2
    · intro t
      change (∑ k : Fin n, c k • realMonomialCont k.1) t =
        Polynomial.evalRingHom (t : ℂ) (∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ k.1)
      rw [map_sum]
      simp
  · rintro ⟨p, hp, hpt⟩
    rcases eq_or_ne p 0 with rfl | hp0
    · refine ⟨0, ?_⟩
      ext t
      simp [hpt t]
    · refine ⟨fun k : Fin n ↦ p.coeff k.1, ?_⟩
      ext t
      rw [hpt t, Polynomial.eval_eq_sum_range'
        ((Polynomial.natDegree_lt_iff_degree_lt hp0).mpr (Polynomial.mem_degreeLT.mp hp))]
      simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
        Pi.smul_apply, realMonomialCont_apply, smul_eq_mul]
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [Finset.mem_range.mp hi, mul_comm]

/-- Linear independence of the first `n` continuous monomials on `ℝ`. -/
theorem linearIndependent_realMonomialCont (n : ℕ) :
    LinearIndependent ℂ (fun k : Fin n ↦ realMonomialCont k.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let v : Fin n → ℂ := fun i ↦ (i.1 : ℂ)
  have hv_inj : Function.Injective v := fun i j hij ↦ Fin.ext (Nat.cast_injective hij)
  have hmul : Matrix.vandermonde v *ᵥ c = 0 := by
    ext i
    have hi := congrFun (congrArg DFunLike.coe hc) (i.1 : ℝ)
    simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, v, mul_comm] using hi
  have hdet : (Matrix.vandermonde v).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
  have hdet_unit : IsUnit (Matrix.vandermonde v).det := isUnit_iff_ne_zero.mpr hdet
  have hc0 : c = 0 := by
    calc
      c = ((Matrix.vandermonde v)⁻¹ * Matrix.vandermonde v) *ᵥ c := by
        rw [Matrix.nonsing_inv_mul _ hdet_unit, Matrix.one_mulVec]
      _ = (Matrix.vandermonde v)⁻¹ *ᵥ (Matrix.vandermonde v *ᵥ c) := by
        rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  intro i
  exact congrFun hc0 i

/-- The polynomial subspace `polySubmodule n` has complex dimension `n`. -/
theorem finrank_polySubmodule (n : ℕ) :
    Module.finrank ℂ (polySubmodule n) = n := by
  rw [polySubmodule, finrank_span_eq_card (linearIndependent_realMonomialCont n),
    Fintype.card_fin]

/-- For every injective node tuple `x : Fin n ↪ ℝ`, `polySubmodule n` and
`vanishingSubmodule ℝ (tupleToFinset x)` are complementary in `C(ℝ, ℂ)` (paper line 154). -/
theorem isCompl_polySubmodule_vanishingSubmodule (n : ℕ) (x : Fin n ↪ ℝ) :
    IsCompl (polySubmodule n) (vanishingSubmodule ℝ (tupleToFinset x)) := by
  have hfin : FiniteDimensional ℂ (polySubmodule n) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  rw [isCompl_vanishingSubmodule_iff (polySubmodule n) (finrank_polySubmodule n)
    (fun k : Fin n ↦ realMonomialCont k.1) rfl
    (tupleToFinset x) (card_tupleToFinset_of_injective x.injective)]
  intro y hy
  have hy_inj : Function.Injective y :=
    injective_of_card_tupleToFinset_eq
      ((congrArg Finset.card hy).trans (card_tupleToFinset_of_injective x.injective))
  obtain ⟨σ, hσ⟩ := exists_perm_eq_of_tupleToFinset_eq hy_inj hy.symm
  rw [← hσ, slaterWedge_comp_perm]
  have hsign : (Equiv.Perm.sign σ : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  refine mul_ne_zero hsign ?_
  have hmat : (Matrix.of fun i j : Fin n ↦ (realMonomialCont j.1 : ℝ → ℂ) (x i)) =
      Matrix.vandermonde (fun i : Fin n ↦ (x i : ℂ)) := by
    ext i j
    simp [Matrix.vandermonde_apply]
  rw [slaterWedge_apply, hmat]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (Complex.ofReal_injective.comp x.injective)

/-- Specialization to Lagrange interpolation: for `H = polySubmodule n` on `ℝ` and any injective
node tuple `x : Fin n ↪ ℝ`, the oblique projection `obliqueProjCont H X f` is the Lagrange
interpolating polynomial of `f` at the nodes `x 0, ..., x (n - 1)` (paper Section 2, line 154). -/
theorem obliqueProjCont_polySubmodule_eq_lagrange (n : ℕ) (x : Fin n ↪ ℝ)
    (f : C(ℝ, ℂ)) (t : ℝ) :
    obliqueProjCont (polySubmodule n) (tupleToFinset x) f t =
      (Lagrange.interpolate Finset.univ
        (fun i : Fin n ↦ (x i : ℂ)) (fun i : Fin n ↦ f (x i))).eval (t : ℂ) := by
  let v : Fin n → ℂ := fun i ↦ (x i : ℂ)
  have hv_inj : Set.InjOn v (Finset.univ : Finset (Fin n)) :=
    fun i _ j _ h ↦ x.injective (Complex.ofReal_injective h)
  let P : ℂ[X] := Lagrange.interpolate Finset.univ v (fun i : Fin n ↦ f (x i))
  have hcont : Continuous (fun s : ℝ ↦ P.eval (s : ℂ)) := by
    have heq : (fun s : ℝ ↦ P.eval (s : ℂ)) =
        fun s : ℝ ↦ ∑ i ∈ P.support, P.coeff i * (s : ℂ) ^ i := by
      ext s
      rw [Polynomial.eval_eq_sum]
      rfl
    rw [heq]
    induction P.support using Finset.induction_on with
    | empty =>
      simpa using continuous_const
    | @insert a s ha ih =>
      have hadd : (fun r : ℝ ↦ ∑ i ∈ insert a s, P.coeff i * (r : ℂ) ^ i) =
          fun r : ℝ ↦ P.coeff a * (r : ℂ) ^ a + ∑ i ∈ s, P.coeff i * (r : ℂ) ^ i := by
        ext r
        exact Finset.sum_insert ha
      rw [hadd]
      exact (continuous_const.mul (Complex.continuous_ofReal.pow a)).add ih
  let g : C(ℝ, ℂ) :=
    { toFun := fun s ↦ P.eval (s : ℂ)
      continuous_toFun := hcont }
  have hgH : g ∈ polySubmodule n := by
    rw [mem_polySubmodule_iff]
    refine ⟨P, Polynomial.mem_degreeLT.mpr ?_, fun _ ↦ rfl⟩
    have hdeg := Lagrange.degree_interpolate_lt (fun i : Fin n ↦ f (x i)) hv_inj
    simpa [P, Fintype.card_fin] using hdeg
  have hgX : ∀ s ∈ tupleToFinset x, g s = f s := by
    intro s hs
    obtain ⟨i, rfl⟩ := (mem_tupleToFinset x s).mp hs
    exact Lagrange.eval_interpolate_at_node (fun j : Fin n ↦ f (x j)) hv_inj (Finset.mem_univ i)
  have heq : g = obliqueProjCont (polySubmodule n) (tupleToFinset x) f :=
    eq_obliqueProjCont_apply_of_mem_H_of_eq_on
      (isCompl_polySubmodule_vanishingSubmodule n x) hgH hgX
  exact congrFun (congrArg DFunLike.coe heq.symm) t

end Papers.arxiv_2203_04628
