module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriaan de Clercq, "The Daniell Integral:
   Integration without measure", arXiv:2211.14964v1, https://arxiv.org/abs/2211.14964. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2211_14964.Appendix
public import Papers.arxiv_2211_14964.Convergence

import PaperLib.Data.EReal.ENNReal
import PaperLib.MeasureTheory.MeasurableSpace.SuperlevelMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Daniell Measurability, Induced Measure, and the Daniell–Stone Theorem

This module formalizes Section 4 (lines 1577–2044) and the completeness lemma of Section 4.1
(lines 2364–2375) of Adriaan de Clercq, *The Daniell Integral: Integration without measure*
(`arXiv:2211.14964v1`), under standard Lean axioms:

* Extended-real characteristic functions `erealIndicator` (`χ_A : X → EReal`) and Daniell
  measurability of functions and sets (`IsDaniellMeasurableFn`, `IsDaniellMeasurableSet`,
  `daniellMeasurableSets`).
* Lattice and pointwise-limit closure of Daniell measurable functions (`IsDaniellMeasurableFn.sup`,
  `IsDaniellMeasurableFn.inf`, `isDaniellMeasurableFn_of_tendsto`) and the `T₀`-reduction criterion
  (`isDaniellMeasurableFn_iff_forall_mem`).
* The `σ`-ring and `σ`-algebra structure of `daniellMeasurableSets` (`inf_erealIndicator_sdiff`,
  `isSigmaRing_daniellMeasurableSets`, `isSigmaAlgebra_daniellMeasurableSets`,
  `daniellMeasurableSpace`).
* Construction and completeness of the induced Daniell measure (`daniellMeasureVal`,
  `isPreMeasure_daniellMeasureVal`, `daniellMeasure`, `isComplete_daniellMeasure`).
* Dyadic step approximations (`dyadicLevelSet`, `dyadicApprox`, `dyadicApprox_mono`,
  `tendstoInc_dyadicApprox`) and the Daniell–Stone Theorem (`IsDaniellMuIntegrable`,
  `mem_integrableClass_iff_lintegral_lt_top`, `mem_integrableClass_iff_isDaniellMuIntegrable`,
  `daniellIntegral_eq_integral`, `realToERealFn_mem_integrableClass_iff_integrable`,
  `daniellIntegral_realToERealFn_eq_integral`, `daniell_stone`, `daniell_stone_real`).

## Main declarations

* `Papers.«arxiv-2211.14964».erealIndicator`, `Papers.«arxiv-2211.14964».IsDaniellMeasurableFn`,
  `Papers.«arxiv-2211.14964».IsDaniellMeasurableSet`,
  `Papers.«arxiv-2211.14964».daniellMeasurableSets`
* `Papers.«arxiv-2211.14964».isDaniellMeasurableFn_of_tendsto`,
  `Papers.«arxiv-2211.14964».isDaniellMeasurableFn_iff_forall_mem`
* `Papers.«arxiv-2211.14964».isSigmaRing_daniellMeasurableSets`,
  `Papers.«arxiv-2211.14964».daniellMeasurableSpace`,
  `Papers.«arxiv-2211.14964».daniellMeasure`,
  `Papers.«arxiv-2211.14964».isComplete_daniellMeasure`
* `Papers.«arxiv-2211.14964».dyadicLevelSet`, `Papers.«arxiv-2211.14964».dyadicApprox`,
  `Papers.«arxiv-2211.14964».IsDaniellMuIntegrable`,
  `Papers.«arxiv-2211.14964».daniell_stone`, `Papers.«arxiv-2211.14964».daniell_stone_real`

## Source correspondence

* `Amalgamation.tex` (`arXiv:2211.14964v1`, lines 1577–2044,
  2364–2375): `\label{section:measure}`, `\label{lemma:cap_lemma}`,
  `\label{lemma:measurable_lemma}`, `\label{thm:algebra}`, `\label{eqn:and}`,
  `\label{thm:measure}`, `\label{thm:DS}`, `\label{eqn:phi_incr_claim}`, `\label{eqn:ekn}`,
  `\label{eqn:phin}`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_14964

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

/-! ### Characteristic functions in `X → EReal` -/

section Indicator

variable {X : Type*}

/-- Characteristic function `χ_A : X → EReal` taking value `1` on `A` and `0` outside `A`. -/
def erealIndicator (A : Set X) : X → EReal :=
  realToERealFn (A.indicator 1)

theorem erealIndicator_def (A : Set X) :
    erealIndicator A = realToERealFn (A.indicator 1) := by rfl

theorem erealIndicator_apply (A : Set X) (t : X) :
    erealIndicator A t = ((A.indicator (1 : X → ℝ) t : ℝ) : EReal) := by
  rw [erealIndicator_def, realToERealFn_apply]

@[simp] theorem erealIndicator_of_mem {A : Set X} {t : X} (ht : t ∈ A) :
    erealIndicator A t = 1 := by
  simp [erealIndicator_apply, ht]

@[simp] theorem erealIndicator_of_notMem {A : Set X} {t : X} (ht : t ∉ A) :
    erealIndicator A t = 0 := by
  simp [erealIndicator_apply, ht]

@[simp] theorem erealIndicator_empty : erealIndicator (∅ : Set X) = 0 := by
  ext t; simp

@[simp] theorem erealIndicator_univ : erealIndicator (univ : Set X) = 1 := by
  ext t; simp

theorem erealIndicator_nonneg (A : Set X) : 0 ≤ erealIndicator A := fun t ↦ by
  by_cases ht : t ∈ A <;> simp [ht]

theorem erealIndicator_le_one (A : Set X) : erealIndicator A ≤ 1 := fun t ↦ by
  by_cases ht : t ∈ A <;> simp [ht]

theorem erealIndicator_mono {A B : Set X} (hAB : A ⊆ B) :
    erealIndicator A ≤ erealIndicator B := fun t ↦ by
  by_cases ht : t ∈ A
  · simp [ht, hAB ht]
  · rw [erealIndicator_of_notMem ht]
    exact erealIndicator_nonneg B t

theorem erealIndicator_union_eq_sup (A B : Set X) :
    erealIndicator (A ∪ B) = erealIndicator A ⊔ erealIndicator B := by
  ext t
  by_cases hA : t ∈ A <;> by_cases hB : t ∈ B <;> simp [hA, hB]

theorem erealIndicator_inter_eq_inf (A B : Set X) :
    erealIndicator (A ∩ B) = erealIndicator A ⊓ erealIndicator B := by
  ext t
  by_cases hA : t ∈ A <;> by_cases hB : t ∈ B <;> simp [hA, hB]

theorem erealIndicator_union_of_disjoint {A B : Set X} (hd : Disjoint A B) :
    erealIndicator (A ∪ B) = fnAdd (erealIndicator A) (erealIndicator B) := by
  rw [erealIndicator_def, erealIndicator_def, erealIndicator_def, realToERealFn_add]
  exact congrArg realToERealFn (Set.indicator_union_of_disjoint hd (1 : X → ℝ))

theorem erealIndicator_ne_top (A : Set X) (t : X) : erealIndicator A t ≠ ⊤ := by
  rw [erealIndicator_apply]; exact EReal.coe_ne_top _

theorem erealIndicator_ne_bot (A : Set X) (t : X) : erealIndicator A t ≠ ⊥ := by
  rw [erealIndicator_apply]; exact EReal.coe_ne_bot _

end Indicator

/-! ### Daniell measurable functions and sets -/

/-- A nonnegative extended-real function `x : X → EReal` is *Daniell measurable* with respect to
`I` if `φ ⊓ x ∈ integrableClass I` for every `φ ∈ integrableClass I`. -/
def IsDaniellMeasurableFn {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ)
    (x : X → EReal) : Prop :=
  0 ≤ x ∧ ∀ φ ∈ integrableClass I, φ ⊓ x ∈ integrableClass I

theorem isDaniellMeasurableFn_def {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ)
    (x : X → EReal) :
    IsDaniellMeasurableFn I x =
      (0 ≤ x ∧ ∀ φ ∈ integrableClass I, φ ⊓ x ∈ integrableClass I) := by rfl

@[simp, grind =] theorem isDaniellMeasurableFn_iff {X : Type*} {T₀ : Set (X → EReal)}
    {I : T₀ → ℝ} {x : X → EReal} :
    IsDaniellMeasurableFn I x ↔
      0 ≤ x ∧ ∀ φ ∈ integrableClass I, φ ⊓ x ∈ integrableClass I := by rfl

/-- A subset `A ⊆ X` is *Daniell measurable* with respect to `I` if its characteristic function
`erealIndicator A` is Daniell measurable. -/
def IsDaniellMeasurableSet {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ)
    (A : Set X) : Prop :=
  IsDaniellMeasurableFn I (erealIndicator A)

theorem isDaniellMeasurableSet_def {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ)
    (A : Set X) :
    IsDaniellMeasurableSet I A = IsDaniellMeasurableFn I (erealIndicator A) := by rfl

@[simp, grind =] theorem isDaniellMeasurableSet_iff {X : Type*} {T₀ : Set (X → EReal)}
    {I : T₀ → ℝ} {A : Set X} :
    IsDaniellMeasurableSet I A ↔ IsDaniellMeasurableFn I (erealIndicator A) := by rfl

/-- The class `𝒜` of all Daniell measurable subsets of `X`. -/
def daniellMeasurableSets {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ) : Set (Set X) :=
  {A | IsDaniellMeasurableSet I A}

theorem daniellMeasurableSets_def {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ) :
    daniellMeasurableSets I = {A | IsDaniellMeasurableSet I A} := by rfl

@[simp, grind =] theorem mem_daniellMeasurableSets_iff {X : Type*} {T₀ : Set (X → EReal)}
    {I : T₀ → ℝ} {A : Set X} :
    A ∈ daniellMeasurableSets I ↔ IsDaniellMeasurableSet I A := by rfl

section MeasurabilityProperties

variable {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}

/-- Every nonnegative Daniell-integrable function is Daniell measurable. -/
theorem isDaniellMeasurableFn_of_mem_integrableClass (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) {x : X → EReal} (hx0 : 0 ≤ x) (hx : x ∈ integrableClass I) :
    IsDaniellMeasurableFn I x :=
  ⟨hx0, fun _ hφ ↦ (isExtendedVectorLattice_integrableClass hT₀ hI).inf_mem hφ hx⟩

/-- Every set whose characteristic function is Daniell-integrable belongs to
`daniellMeasurableSets I`. -/
theorem mem_daniellMeasurableSets_of_integrable (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) {E : Set X} (hE : erealIndicator E ∈ integrableClass I) :
    E ∈ daniellMeasurableSets I :=
  isDaniellMeasurableFn_of_mem_integrableClass hT₀ hI (erealIndicator_nonneg E) hE

/-- Closure of Daniell measurable functions under pointwise join `⊔`. -/
theorem IsDaniellMeasurableFn.sup (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    {x y : X → EReal} (hx : IsDaniellMeasurableFn I x) (hy : IsDaniellMeasurableFn I y) :
    IsDaniellMeasurableFn I (x ⊔ y) := by
  have hℒ := isExtendedVectorLattice_integrableClass hT₀ hI
  refine ⟨hx.1.trans le_sup_left, fun φ hφ ↦ ?_⟩
  rw [inf_sup_left]
  exact hℒ.sup_mem (hx.2 φ hφ) (hy.2 φ hφ)

/-- Closure of Daniell measurable functions under pointwise meet `⊓`. -/
theorem IsDaniellMeasurableFn.inf (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    {x y : X → EReal} (hx : IsDaniellMeasurableFn I x) (hy : IsDaniellMeasurableFn I y) :
    IsDaniellMeasurableFn I (x ⊓ y) := by
  have hℒ := isExtendedVectorLattice_integrableClass hT₀ hI
  refine ⟨le_inf hx.1 hy.1, fun φ hφ ↦ ?_⟩
  have heq : φ ⊓ (x ⊓ y) = (φ ⊓ x) ⊓ (φ ⊓ y) := by
    ext t; simp [inf_left_comm, inf_assoc]
  rw [heq]
  exact hℒ.inf_mem (hx.2 φ hφ) (hy.2 φ hφ)

private theorem fnAbs_inf_le_of_nonneg {φ u : X → EReal} (hu : 0 ≤ u) :
    fnAbs (φ ⊓ u) ≤ fnAbs φ := fun t ↦ by
  rcases le_total (φ t) (u t) with h | h
  · simp [fnAbs_apply, inf_eq_left.mpr h]
  · have hu0 : 0 ≤ u t := hu t
    have hneg : -(u t) ≤ u t :=
      (by simpa using EReal.neg_le_neg_iff.mpr hu0 : -(u t) ≤ 0).trans hu0
    calc fnAbs (φ ⊓ u) t = u t := by
          simp [fnAbs_apply, inf_eq_right.mpr h, sup_eq_left.mpr hneg]
      _ ≤ φ t := h
      _ ≤ fnAbs φ t := le_fnAbs_self φ t

/-- Pointwise limits of sequences of Daniell measurable functions are Daniell measurable. -/
theorem isDaniellMeasurableFn_of_tendsto (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) {u : ℕ → X → EReal} {x : X → EReal}
    (hu : ∀ n, IsDaniellMeasurableFn I (u n))
    (hlim : ∀ t, Tendsto (fun n ↦ u n t) atTop (𝓝 (x t))) :
    IsDaniellMeasurableFn I x := by
  refine ⟨fun t ↦ ge_of_tendsto (hlim t) (Eventually.of_forall fun n ↦ (hu n).1 t),
    fun φ hφ ↦ ?_⟩
  let v : ℕ → integrableClass I := fun n ↦ ⟨φ ⊓ u n, (hu n).2 φ hφ⟩
  let z : integrableClass I := ⟨fnAbs φ, integrableClass_abs_mem hT₀ hI hφ⟩
  exact (daniellIntegral_tendsto_of_dominated hT₀ hI v z
    (fun n ↦ fnAbs_inf_le_of_nonneg (hu n).1)
    (fun t ↦ tendsto_const_nhds.min (hlim t))).1

private theorem fnAbs_le_sup_of_Icc {a b c : X → EReal} (hab : a ≤ b) (hbc : b ≤ c) :
    fnAbs b ≤ fnAbs a ⊔ fnAbs c := fun t ↦ by
  simp only [fnAbs_apply, Pi.sup_apply]
  refine sup_le ?_ ?_
  · exact (hbc t).trans (le_sup_left.trans le_sup_right)
  · exact (EReal.neg_le_neg_iff.mpr (hab t)).trans (le_sup_right.trans le_sup_left)

private theorem coe_toReal_of_fnAbs_ne_top {w : X → EReal} {t : X} (h : fnAbs w t ≠ ⊤) :
    ((w t).toReal : EReal) = w t :=
  EReal.coe_toReal (fun ht ↦ h (by simp [ht])) (fun hb ↦ h (by simp [hb]))

/-- Criterion reducing Daniell measurability of a nonnegative function `x` to testing meets against
elements of the initial lattice `T₀`. -/
theorem isDaniellMeasurableFn_iff_forall_mem (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) {x : X → EReal} (hx0 : 0 ≤ x) :
    IsDaniellMeasurableFn I x ↔ ∀ φ ∈ T₀, φ ⊓ x ∈ integrableClass I := by
  refine ⟨fun hx φ hφ ↦ hx.2 φ (subset_integrableClass hT₀ hI hφ), fun h ↦ ⟨hx0, ?_⟩⟩
  have hℒ := isExtendedVectorLattice_integrableClass hT₀ hI
  have hT1 : ∀ φ : seqIncClass T₀, seqIntegral I φ ≠ ⊤ → φ.1 ⊓ x ∈ integrableClass I := by
    intro φ hφ_top
    obtain ⟨hφ_int, _⟩ := mem_integrableClass_of_mem_seqIncClass_of_ne_top hT₀ hI φ hφ_top
    let u₀ := (mem_seqIncClass_iff.mp φ.2).choose
    have hu₀ : TendstoInc (fun n ↦ (u₀ n).1) φ.1 := (mem_seqIncClass_iff.mp φ.2).choose_spec
    let v : ℕ → integrableClass I := fun n ↦ ⟨(u₀ n).1 ⊓ x, h (u₀ n).1 (u₀ n).2⟩
    have hv_inc : TendstoInc (fun n ↦ (v n).1) (φ.1 ⊓ x) := hu₀.inf (tendstoInc_const x)
    have hbdd : BddAbove (range fun n ↦ daniellIntegral I (v n)) := by
      refine ⟨daniellIntegral I ⟨φ.1, hφ_int⟩, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact daniellIntegral_mono (inf_le_left.trans (hu₀.le_limit n))
    exact (daniellIntegral_tendsto_of_inc hT₀ hI v hv_inc hbdd).1
  have hT2 : ∀ φ ∈ seqDecClass I, φ ⊓ x ∈ integrableClass I := by
    intro φ hφ_T2
    have hφ_int := seqDecClass_subset_integrableClass I hφ_T2
    obtain ⟨ψ, hψ_top, hψ_dec⟩ := exists_seqIncClass_ne_top_dec_of_mem_seqDecClass hT₀ hI hφ_T2
    let v : ℕ → integrableClass I := fun n ↦ ⟨(ψ n).1 ⊓ x, hT1 (ψ n) (hψ_top n)⟩
    have hv_dec : TendstoDec (fun n ↦ (v n).1) (φ ⊓ x) := hψ_dec.inf (tendstoDec_const x)
    have hφ0_int : φ ⊓ 0 ∈ integrableClass I := hℒ.inf_mem hφ_int hℒ.zero_mem
    let zf : X → EReal := fnAbs (φ ⊓ 0) ⊔ fnAbs (v 0).1
    have hz_int : zf ∈ integrableClass I :=
      hℒ.sup_mem (hℒ.abs_mem hφ0_int) (hℒ.abs_mem (v 0).2)
    refine (daniellIntegral_tendsto_of_dominated hT₀ hI v ⟨zf, hz_int⟩
      (fun n ↦ fnAbs_le_sup_of_Icc ?_ (hv_dec.1 (Nat.zero_le n))) hv_dec.2).1
    exact (inf_le_inf_left φ hx0).trans (inf_le_inf_right x (hψ_dec.limit_le n))
  intro φ hφ_int
  obtain ⟨ψ, hψ_T2, z, hz0, hzn, _, heq, _⟩ := exists_seqDecClass_sub_null_of_mem hT₀ hI hφ_int
  have hψ_int := seqDecClass_subset_integrableClass I hψ_T2
  have hz_int := (isNullFn_iff.mp hzn).1
  have hψx_int : ψ ⊓ x ∈ integrableClass I := hT2 ψ hψ_T2
  have hfin_eq : ∀ {t : X}, fnAbs ψ t ≠ ⊤ → fnAbs z t ≠ ⊤ →
      ((ψ t).toReal : EReal) = ψ t ∧ ((z t).toReal : EReal) = z t ∧ 0 ≤ (z t).toReal ∧
        φ t = ((((ψ t).toReal - (z t).toReal : ℝ)) : EReal) := fun {t} hψt hzt ↦ by
    set r₁ := (ψ t).toReal; set rz := (z t).toReal
    have hψ_c : (r₁ : EReal) = ψ t := coe_toReal_of_fnAbs_ne_top hψt
    have hz_c : (rz : EReal) = z t := coe_toReal_of_fnAbs_ne_top hzt
    refine ⟨hψ_c, hz_c, EReal.coe_nonneg.mp (hz_c ▸ hz0 t), ?_⟩
    rw [heq t (fun htop ↦ hψt (by simp [htop])), fnSub_apply, ← hψ_c, ← hz_c, erealSub_coe_coe]
  let d₀ : X → EReal := fun t ↦
    by classical exact if fnAbs ψ t = ⊤ ∨ fnAbs z t = ⊤ then 0 else fnSub (ψ ⊓ x) (φ ⊓ x) t
  have hd₀_bounds : 0 ≤ d₀ ∧ d₀ ≤ z := by
    have hpt : ∀ t, 0 ≤ d₀ t ∧ d₀ t ≤ z t := fun t ↦ by
      dsimp only [d₀]
      split_ifs with ht
      · exact ⟨le_rfl, hz0 t⟩
      · push Not at ht
        obtain ⟨hψ_c, hz_c, hz_nn, hφ_eq⟩ := hfin_eq ht.1 ht.2
        set r₁ := (ψ t).toReal; set rz := (z t).toReal
        have hxt0 : 0 ≤ x t := hx0 t
        have hle_φψ : φ t ≤ ψ t := by rw [hφ_eq, ← hψ_c, EReal.coe_le_coe_iff]; linarith
        refine ⟨by rw [fnSub_apply]; exact erealSub_nonneg_of_le (inf_le_inf_right (x t) hle_φψ),
          ?_⟩
        rw [fnSub_apply, Pi.inf_apply, Pi.inf_apply, ← hψ_c, hφ_eq, ← hz_c]
        induction hxt : x t with
        | bot => exact absurd (hxt ▸ hxt0) (by decide)
        | top => simp only [inf_top_eq, erealSub_coe_coe, EReal.coe_le_coe_iff]; linarith
        | coe rx =>
          rw [← ereal_coe_min, ← ereal_coe_min, erealSub_coe_coe, EReal.coe_le_coe_iff]
          rcases le_total r₁ rx with h1 | h1 <;> rcases le_total (r₁ - rz) rx with h2 | h2 <;>
            simp only [min_eq_left, min_eq_right, *] <;> linarith
    exact ⟨fun t ↦ (hpt t).1, fun t ↦ (hpt t).2⟩
  have hd₀_null : IsNullFn I d₀ := hzn.mono hT₀ hI <| by
    rw [fnAbs_of_nonneg hd₀_bounds.1, fnAbs_of_nonneg hz0]; exact hd₀_bounds.2
  let w : X → EReal := fnSub (ψ ⊓ x) d₀
  have hw_int : w ∈ integrableClass I :=
    integrableClass_sub_mem hT₀ hI hψx_int (isNullFn_iff.mp hd₀_null).1
  obtain ⟨hfp, _⟩ := daniellIntegral_finPart hT₀ hI ⟨w, hw_int⟩
  let f : X → ℝ := fun t ↦ (w t).toReal
  have hf_eq : realToERealFn f = finPart w := by ext t; simp [f]
  refine (mem_integrableClass_of_eq_off_inf hT₀ hI (z := φ ⊓ x) hψ_int hz_int (hf_eq ▸ hfp)
    fun t hψt hzt ↦ ?_).1
  set r₁ := (ψ t).toReal; set rz := (z t).toReal
  obtain ⟨hψ_c, _, _, hφ_eq⟩ : (r₁ : EReal) = ψ t ∧ (rz : EReal) = z t ∧ 0 ≤ rz ∧
      φ t = ((r₁ - rz : ℝ) : EReal) := hfin_eq hψt hzt
  have hxt0 : 0 ≤ x t := hx0 t
  have hd₀_eq : d₀ t = fnSub (ψ ⊓ x) (φ ⊓ x) t := by
    dsimp only [d₀]
    exact ite_eq_right_iff.mpr fun hc ↦ hc.elim (fun h ↦ absurd h hψt) (fun h ↦ absurd h hzt)
  dsimp only [f, w]
  rw [fnSub_apply, hd₀_eq, fnSub_apply, Pi.inf_apply, Pi.inf_apply, ← hψ_c, hφ_eq]
  induction hxt : x t with
  | bot => exact absurd (hxt ▸ hxt0) (by decide)
  | top => simp only [inf_top_eq, erealSub_coe_coe, EReal.toReal_coe]; congr 1; ring
  | coe rx =>
    rw [← ereal_coe_min, ← ereal_coe_min, erealSub_coe_coe, erealSub_coe_coe, EReal.toReal_coe]
    congr 1; ring

end MeasurabilityProperties

/-! ### `σ`-ring and `σ`-algebra of Daniell measurable sets -/

/-- Pointwise identity `φ ⊓ χ_{A \ B} = φ ⊓ χ_A - φ ⊓ (χ_A ⊓ χ_B) + φ ⊓ 0` valid for every
extended-real function `φ : X → EReal` and subsets `A, B ⊆ X`. -/
theorem inf_erealIndicator_sdiff {X : Type*} (φ : X → EReal) (A B : Set X) :
    φ ⊓ erealIndicator (A \ B) =
      fnAdd (fnSub (φ ⊓ erealIndicator A) (φ ⊓ (erealIndicator A ⊓ erealIndicator B))) (φ ⊓ 0) := by
  ext t
  simp only [Pi.inf_apply, fnAdd_apply, fnSub_apply, Pi.zero_apply]
  induction hφt : φ t with
  | bot => simp
  | top =>
    by_cases hA : t ∈ A <;> by_cases hB : t ∈ B <;> simp [hA, hB]
  | coe r =>
    have h0 : ((0 : ℝ) : EReal) = 0 := EReal.coe_zero
    have h1 : ((1 : ℝ) : EReal) = 1 := EReal.coe_one
    by_cases hA : t ∈ A
    · by_cases hB : t ∈ B
      · have hAB : t ∉ A \ B := by simp [hB]
        rw [erealIndicator_of_notMem hAB, erealIndicator_of_mem hA, erealIndicator_of_mem hB,
          min_self, erealSub_self, zero_erealAdd]
      · have hAB : t ∈ A \ B := ⟨hA, hB⟩
        rw [erealIndicator_of_mem hAB, erealIndicator_of_mem hA, erealIndicator_of_notMem hB,
          ← h0, ← h1, ← ereal_coe_min, ← ereal_coe_min, ← ereal_coe_min, ← ereal_coe_min,
          min_eq_right zero_le_one, erealSub_coe_coe, erealAdd_coe_coe]
        congr 1; ring
    · have hAB : t ∉ A \ B := fun h ↦ hA h.1
      rw [erealIndicator_of_notMem hAB, erealIndicator_of_notMem hA,
        min_eq_left (show (0 : EReal) ≤ erealIndicator B t from erealIndicator_nonneg B t),
        erealSub_self, zero_erealAdd]

/-- The class `daniellMeasurableSets I` of Daniell measurable sets is a `σ`-ring. -/
theorem isSigmaRing_daniellMeasurableSets {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) :
    MeasureTheory.IsSigmaRing (daniellMeasurableSets I) := by
  rw [isSigmaRing_iff_isSetRing_and_iUnion, isSetRing_iff_empty_union_sdiff]
  refine ⟨⟨?_, fun A hA B hB ↦ ?_, fun A hA B hB ↦ ?_⟩, fun A hA ↦ ?_⟩
  · rw [mem_daniellMeasurableSets_iff, isDaniellMeasurableSet_iff, erealIndicator_empty]
    exact isDaniellMeasurableFn_of_mem_integrableClass hT₀ hI le_rfl
      (subset_integrableClass hT₀ hI hT₀.zero_mem)
  · rw [mem_daniellMeasurableSets_iff, isDaniellMeasurableSet_iff, erealIndicator_union_eq_sup]
    exact hA.sup hT₀ hI hB
  · have hℒ := isExtendedVectorLattice_integrableClass hT₀ hI
    rw [mem_daniellMeasurableSets_iff, isDaniellMeasurableSet_iff] at hA hB ⊢
    have hAB := hA.inf hT₀ hI hB
    refine ⟨erealIndicator_nonneg (A \ B), fun φ hφ ↦ ?_⟩
    rw [inf_erealIndicator_sdiff φ A B]
    exact hℒ.add_mem (hℒ.sub_mem (hA.2 φ hφ) (hAB.2 φ hφ)) (hℒ.inf_mem hφ hℒ.zero_mem)
  · let B : ℕ → Set X := fun n ↦ ⋃ i ∈ Finset.Iic n, A i
    have hB_meas : ∀ n, IsDaniellMeasurableFn I (erealIndicator (B n)) := by
      intro n
      induction n with
      | zero =>
        have hB0 : B 0 = A 0 := by ext t; simp [B]
        simpa [hB0] using hA 0
      | succ n ih =>
        have hBs : B (n + 1) = B n ∪ A (n + 1) := by
          ext t; simp only [B, mem_iUnion, Finset.mem_Iic, mem_union]
          exact ⟨fun ⟨i, hi, hti⟩ ↦ (hi.lt_or_eq).elim
              (fun h ↦ .inl ⟨i, Nat.lt_succ_iff.mp h, hti⟩) (fun h ↦ .inr (h ▸ hti)),
            fun h ↦ h.elim (fun ⟨i, hi, hti⟩ ↦ ⟨i, hi.trans (Nat.le_succ n), hti⟩)
              (fun htn ↦ ⟨n + 1, le_rfl, htn⟩)⟩
        rw [hBs, erealIndicator_union_eq_sup]
        exact ih.sup hT₀ hI (hA (n + 1))
    refine isDaniellMeasurableFn_of_tendsto hT₀ hI hB_meas fun t ↦ ?_
    by_cases ht : t ∈ ⋃ n, A n
    · obtain ⟨k, htk⟩ := mem_iUnion.mp ht
      rw [erealIndicator_of_mem ht]
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k, fun n hkn ↦ ?_⟩)
      have htBn : t ∈ B n := mem_iUnion₂.mpr ⟨k, Finset.mem_Iic.mpr hkn, htk⟩
      exact (erealIndicator_of_mem htBn).symm
    · rw [erealIndicator_of_notMem ht]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      have htBn : t ∉ B n := fun h ↦
        let ⟨k, _, htk⟩ := mem_iUnion₂.mp h
        ht (mem_iUnion.mpr ⟨k, htk⟩)
      exact (erealIndicator_of_notMem htBn).symm

/-- Stone's condition `∀ φ ∈ T₀, χ_X ⊓ φ ∈ T₀` implies that `χ_X` is Daniell measurable. -/
theorem isDaniellMeasurableFn_univ_of_forall_mem {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (hStone : ∀ φ ∈ T₀, erealIndicator univ ⊓ φ ∈ T₀) :
    IsDaniellMeasurableFn I (erealIndicator univ) := by
  rw [isDaniellMeasurableFn_iff_forall_mem hT₀ hI (erealIndicator_nonneg univ)]
  intro φ hφ
  rw [inf_comm]
  exact subset_integrableClass hT₀ hI (hStone φ hφ)

/-- When `χ_X` is Daniell measurable, `daniellMeasurableSets I` is a `σ`-algebra on `X`. -/
theorem isSigmaAlgebra_daniellMeasurableSets {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (hX : IsDaniellMeasurableFn I (erealIndicator univ)) :
    IsSigmaAlgebra (daniellMeasurableSets I) := by
  have hR := isSigmaRing_daniellMeasurableSets hT₀ hI
  rw [isSigmaAlgebra_iff]
  exact ⟨hX, fun _ hE ↦ hR.isSetRing.sdiff_mem hX hE,
    fun _ hf ↦ IsSigmaRing.iUnion_mem hR hf⟩

/-- The `MeasurableSpace X` induced by the Daniell `σ`-algebra `daniellMeasurableSets I` when `χ_X`
is Daniell measurable. -/
@[instance_reducible] def daniellMeasurableSpace {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (hX : IsDaniellMeasurableFn I (erealIndicator univ)) : MeasurableSpace X :=
  let hA := isSigmaAlgebra_daniellMeasurableSets hT₀ hI hX
  ⟨(· ∈ daniellMeasurableSets I), hA.empty_mem, fun _ hE ↦ hA.compl_mem hE,
    fun _ hf ↦ (isSigmaAlgebra_iff.mp hA).2.2 _ hf⟩

theorem daniellMeasurableSpace_eq_toMeasurableSpace {X : Type*} {T₀ : Set (X → EReal)}
    {I : T₀ → ℝ} (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (hX : IsDaniellMeasurableFn I (erealIndicator univ)) :
    daniellMeasurableSpace hT₀ hI hX =
      (isSigmaAlgebra_daniellMeasurableSets hT₀ hI hX).toMeasurableSpace := by
  ext A; change A ∈ daniellMeasurableSets I ↔ _; simp

@[simp] theorem measurableSet_daniellMeasurableSpace_iff {X : Type*} {T₀ : Set (X → EReal)}
    {I : T₀ → ℝ} (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (hX : IsDaniellMeasurableFn I (erealIndicator univ)) {A : Set X} :
    @MeasurableSet X (daniellMeasurableSpace hT₀ hI hX) A ↔ A ∈ daniellMeasurableSets I := by rfl

/-! ### Construction and completeness of the induced Daniell measure -/

/-- Set function assigning `ENNReal.ofReal (∫ χ_E)` to sets with `χ_E ∈ ℒ` and `⊤` otherwise. -/
def daniellMeasureVal {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ) (E : Set X) : ℝ≥0∞ :=
  by classical exact
    if h : erealIndicator E ∈ integrableClass I then
      ENNReal.ofReal (daniellIntegral I ⟨erealIndicator E, h⟩)
    else ⊤

theorem daniellMeasureVal_def {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ) (E : Set X) :
    daniellMeasureVal I E =
      by classical exact
        if h : erealIndicator E ∈ integrableClass I then
          ENNReal.ofReal (daniellIntegral I ⟨erealIndicator E, h⟩)
        else ⊤ := by rfl

section DaniellMeasure
variable {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}

theorem daniellMeasureVal_of_integrable {E : Set X} (h : erealIndicator E ∈ integrableClass I) :
    daniellMeasureVal I E = ENNReal.ofReal (daniellIntegral I ⟨erealIndicator E, h⟩) := by
  rw [daniellMeasureVal_def]; exact dite_eq_left_of_eq_true (eq_true h)

theorem daniellMeasureVal_of_not_integrable {E : Set X}
    (h : erealIndicator E ∉ integrableClass I) :
    daniellMeasureVal I E = ⊤ := by
  rw [daniellMeasureVal_def]; exact dite_eq_right_of_eq_false (eq_false h)

@[simp] theorem daniellMeasureVal_empty (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) :
    daniellMeasureVal I (∅ : Set X) = 0 := by
  have h0 : erealIndicator (∅ : Set X) ∈ integrableClass I := by
    rw [erealIndicator_empty]; exact subset_integrableClass hT₀ hI hT₀.zero_mem
  rw [daniellMeasureVal_of_integrable h0,
    show (⟨erealIndicator (∅ : Set X), h0⟩ : integrableClass I) =
      ⟨0, subset_integrableClass hT₀ hI hT₀.zero_mem⟩ from Subtype.ext erealIndicator_empty,
    daniellIntegral_zero hT₀ hI, ENNReal.ofReal_zero]

/-- Countable additivity of `daniellMeasureVal` on `daniellMeasurableSets I` (`IsPreMeasure`). -/
theorem isPreMeasure_daniellMeasureVal (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) :
    IsPreMeasure (daniellMeasurableSets I) (daniellMeasureVal I) := by
  rw [isPreMeasure_iff]
  refine ⟨daniellMeasureVal_empty hT₀ hI, fun E hE hd _ ↦ ?_⟩
  by_cases hall : ∀ n, erealIndicator (E n) ∈ integrableClass I
  · let a : ℕ → ℝ := fun n ↦ daniellIntegral I ⟨erealIndicator (E n), hall n⟩
    have ha0 : ∀ n, 0 ≤ a n := fun n ↦
      daniellIntegral_nonneg hT₀ hI _ (erealIndicator_nonneg (E n))
    let S : ℕ → Set X := fun N ↦ ⋃ k ∈ Finset.range N, E k
    have hS_succ : ∀ N, S (N + 1) = S N ∪ E N := fun N ↦ by
      ext t; simp only [S, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, mem_union]
      exact ⟨fun ⟨k, hk, htk⟩ ↦ (hk.lt_or_eq).elim
          (fun h ↦ .inl ⟨k, h, htk⟩) (fun h ↦ .inr (h ▸ htk)),
        fun h ↦ h.elim (fun ⟨k, hk, htk⟩ ↦ ⟨k, hk.le, htk⟩) (fun htN ↦ ⟨N, le_rfl, htN⟩)⟩
    have hS_disj : ∀ N, Disjoint (S N) (E N) := fun N ↦ Set.disjoint_left.mpr fun t htS htN ↦
      let ⟨k, hk, htk⟩ := mem_iUnion₂.mp htS
      Set.disjoint_left.mp (hd (Finset.mem_range.mp hk).ne) htk htN
    have hS_int : ∀ N, ∃ hm : erealIndicator (S N) ∈ integrableClass I,
        daniellIntegral I ⟨erealIndicator (S N), hm⟩ = ∑ k ∈ Finset.range N, a k := by
      intro N
      induction N with
      | zero =>
        have hS0 : S 0 = ∅ := by ext t; simp [S]
        have hm0 : erealIndicator (S 0) ∈ integrableClass I := by
          rw [hS0, erealIndicator_empty]; exact subset_integrableClass hT₀ hI hT₀.zero_mem
        refine ⟨hm0, ?_⟩
        rw [show (⟨erealIndicator (S 0), hm0⟩ : integrableClass I) =
            ⟨0, subset_integrableClass hT₀ hI hT₀.zero_mem⟩ from Subtype.ext (by simp [hS0]),
          daniellIntegral_zero hT₀ hI, Finset.sum_range_zero]
      | succ N ih =>
        obtain ⟨hmN, hIN⟩ := ih
        have hadd_eq : erealIndicator (S (N + 1)) =
            fnAdd (erealIndicator (S N)) (erealIndicator (E N)) := by
          rw [hS_succ N, erealIndicator_union_of_disjoint (hS_disj N)]
        refine ⟨hadd_eq ▸ integrableClass_add_mem hT₀ hI hmN (hall N), ?_⟩
        rw [show (⟨erealIndicator (S (N + 1)), _⟩ : integrableClass I) =
            ⟨fnAdd _ _, integrableClass_add_mem hT₀ hI hmN (hall N)⟩ from Subtype.ext hadd_eq,
          daniellIntegral_add hT₀ hI ⟨_, hmN⟩ ⟨_, hall N⟩, hIN, Finset.sum_range_succ]
    let u : ℕ → integrableClass I := fun N ↦ ⟨erealIndicator (S N), (hS_int N).1⟩
    have hu_inc : TendstoInc (fun N ↦ (u N).1) (erealIndicator (⋃ n, E n)) := by
      refine ⟨fun M N hMN ↦ erealIndicator_mono fun t ht ↦ ?_, fun t ↦ ?_⟩
      · obtain ⟨k, hk, htk⟩ := mem_iUnion₂.mp ht
        exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hMN), htk⟩
      · by_cases ht : t ∈ ⋃ n, E n
        · obtain ⟨k, htk⟩ := mem_iUnion.mp ht
          rw [erealIndicator_of_mem ht]
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k + 1, fun N hN ↦ ?_⟩)
          exact (erealIndicator_of_mem (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hN, htk⟩)).symm
        · rw [erealIndicator_of_notMem ht]
          refine tendsto_const_nhds.congr fun N ↦ (erealIndicator_of_notMem fun h ↦
            let ⟨k, _, htk⟩ := mem_iUnion₂.mp h; ht (mem_iUnion.mpr ⟨k, htk⟩)).symm
    simp_rw [fun n ↦ daniellMeasureVal_of_integrable (hall n)]
    by_cases hsum : Summable a
    · have hlim : Tendsto (fun N ↦ daniellIntegral I (u N)) atTop (𝓝 (∑' n, a n)) := by
        rw [show (fun N ↦ daniellIntegral I (u N)) = fun N ↦ ∑ k ∈ Finset.range N, a k from
          funext fun N ↦ (hS_int N).2]
        exact hsum.hasSum.tendsto_sum_nat
      obtain ⟨hU_int, hIU⟩ := daniellIntegral_tendsto_of_inc_of_tendsto hT₀ hI u hu_inc hlim
      rw [daniellMeasureVal_of_integrable hU_int, hIU, ENNReal.ofReal_tsum_of_nonneg ha0 hsum]
    · have hU_not : erealIndicator (⋃ n, E n) ∉ integrableClass I := fun hU_int ↦
        hsum (summable_of_sum_range_le (c := daniellIntegral I ⟨_, hU_int⟩) ha0 fun N ↦ by
          rw [← (hS_int N).2]; exact daniellIntegral_mono (x := u N) (hu_inc.le_limit N))
      have htsum_top : (∑' n, ENNReal.ofReal (a n)) = ⊤ := by
        by_contra hne
        refine hsum (summable_of_sum_range_le
          (c := (∑' n, ENNReal.ofReal (a n)).toReal) ha0 fun N ↦ ?_)
        refine (ENNReal.ofReal_le_iff_le_toReal hne).mp ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ ha0 k]
        exact sum_le_tsum (Finset.range N)
      rw [daniellMeasureVal_of_not_integrable hU_not, htsum_top]
  · push Not at hall
    obtain ⟨n₀, hn₀⟩ := hall
    have hU_not : erealIndicator (⋃ n, E n) ∉ integrableClass I := fun hU_int ↦
      hn₀ ((inf_eq_right.mpr (erealIndicator_mono (subset_iUnion E n₀))) ▸ (hE n₀).2 _ hU_int)
    rw [daniellMeasureVal_of_not_integrable hU_not]
    exact (tsum_eq_top_of_eq_top ⟨n₀, daniellMeasureVal_of_not_integrable hn₀⟩).symm

/-- The genuine `Measure X` induced by the Daniell integral on `daniellMeasurableSpace`. -/
def daniellMeasure (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (hX : IsDaniellMeasurableFn I (erealIndicator univ)) :
    @Measure X (daniellMeasurableSpace hT₀ hI hX) :=
  @Measure.ofMeasurable X (daniellMeasurableSpace hT₀ hI hX)
    (fun E _ ↦ daniellMeasureVal I E)
    (daniellMeasureVal_empty hT₀ hI)
    (fun _ hf hd ↦
      let hf' := fun n ↦ (measurableSet_daniellMeasurableSpace_iff hT₀ hI hX).mp (hf n)
      (isPreMeasure_daniellMeasureVal hT₀ hI).iUnion hf' hd
        (IsSigmaRing.iUnion_mem (isSigmaRing_daniellMeasurableSets hT₀ hI) hf'))

theorem daniellMeasure_def (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (hX : IsDaniellMeasurableFn I (erealIndicator univ)) :
    daniellMeasure hT₀ hI hX =
      @Measure.ofMeasurable X (daniellMeasurableSpace hT₀ hI hX)
        (fun E _ ↦ daniellMeasureVal I E)
        (daniellMeasureVal_empty hT₀ hI)
        (fun _ hf hd ↦
          let hf' := fun n ↦ (measurableSet_daniellMeasurableSpace_iff hT₀ hI hX).mp (hf n)
          (isPreMeasure_daniellMeasureVal hT₀ hI).iUnion hf' hd
            (IsSigmaRing.iUnion_mem (isSigmaRing_daniellMeasurableSets hT₀ hI) hf')) := by rfl

/-- On Daniell measurable sets, `daniellMeasure` evaluates to `daniellMeasureVal`. -/
theorem daniellMeasure_apply_of_measurableSet (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (hX : IsDaniellMeasurableFn I (erealIndicator univ))
    {E : Set X} (hE : E ∈ daniellMeasurableSets I) :
    daniellMeasure hT₀ hI hX E = daniellMeasureVal I E :=
  @Measure.ofMeasurable_apply X (daniellMeasurableSpace hT₀ hI hX)
    (fun s _ ↦ daniellMeasureVal I s) _ _ E
    ((measurableSet_daniellMeasurableSpace_iff hT₀ hI hX).mpr hE)

/-- When `χ_E ∈ integrableClass I`, `daniellMeasure` evaluates to `ENNReal.ofReal (∫ χ_E)`. -/
theorem daniellMeasure_apply_of_integrable (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (hX : IsDaniellMeasurableFn I (erealIndicator univ))
    {E : Set X} (hE : erealIndicator E ∈ integrableClass I) :
    daniellMeasure hT₀ hI hX E =
      ENNReal.ofReal (daniellIntegral I ⟨erealIndicator E, hE⟩) := by
  rw [daniellMeasure_apply_of_measurableSet hT₀ hI hX
    (mem_daniellMeasurableSets_of_integrable hT₀ hI hE),
    daniellMeasureVal_of_integrable hE]

/-- On Daniell measurable sets with `χ_E ∉ integrableClass I`, `daniellMeasure` equals `⊤`. -/
theorem daniellMeasure_apply_eq_top_of_not_integrable (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (hX : IsDaniellMeasurableFn I (erealIndicator univ))
    {E : Set X} (hE : E ∈ daniellMeasurableSets I)
    (hnot : erealIndicator E ∉ integrableClass I) :
    daniellMeasure hT₀ hI hX E = ⊤ := by
  rw [daniellMeasure_apply_of_measurableSet hT₀ hI hX hE, daniellMeasureVal_of_not_integrable hnot]

/-- A Daniell measurable set `E` has `χ_E ∈ integrableClass I` if and only if its Daniell measure
is finite (`< ⊤`). -/
theorem erealIndicator_mem_integrableClass_iff_measure_lt_top (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (hX : IsDaniellMeasurableFn I (erealIndicator univ))
    {E : Set X} (hE : E ∈ daniellMeasurableSets I) :
    erealIndicator E ∈ integrableClass I ↔ daniellMeasure hT₀ hI hX E < ⊤ := by
  refine ⟨fun hint ↦ ?_, fun hlt ↦ ?_⟩
  · rw [daniellMeasure_apply_of_integrable hT₀ hI hX hint]
    exact ENNReal.ofReal_lt_top
  · by_contra hnot
    rw [daniellMeasure_apply_eq_top_of_not_integrable hT₀ hI hX hE hnot] at hlt
    exact lt_irrefl _ hlt

/-- For `χ_E ∈ integrableClass I`, the Daniell integral `∫ χ_E` equals `(μ E).toReal`. -/
theorem daniellIntegral_erealIndicator_eq_toReal (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (hX : IsDaniellMeasurableFn I (erealIndicator univ))
    {E : Set X} (hE : erealIndicator E ∈ integrableClass I) :
    daniellIntegral I ⟨erealIndicator E, hE⟩ = (daniellMeasure hT₀ hI hX E).toReal := by
  rw [daniellMeasure_apply_of_integrable hT₀ hI hX hE,
    ENNReal.toReal_ofReal (daniellIntegral_nonneg hT₀ hI _ (erealIndicator_nonneg E))]

/-- Subsets of Daniell-measurable null sets are Daniell measurable, integrable, and of measure
zero. -/
theorem subset_daniellMeasurableSets_of_measure_zero (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (hX : IsDaniellMeasurableFn I (erealIndicator univ))
    {A B : Set X} (hA : A ∈ daniellMeasurableSets I)
    (hA0 : daniellMeasure hT₀ hI hX A = 0) (hBA : B ⊆ A) :
    B ∈ daniellMeasurableSets I ∧ erealIndicator B ∈ integrableClass I ∧
      daniellMeasure hT₀ hI hX B = 0 := by
  have hA_int : erealIndicator A ∈ integrableClass I :=
    (erealIndicator_mem_integrableClass_iff_measure_lt_top hT₀ hI hX hA).mpr
      (hA0 ▸ ENNReal.zero_lt_top)
  have hIA0 : daniellIntegral I ⟨erealIndicator A, hA_int⟩ = 0 := by
    rw [daniellIntegral_erealIndicator_eq_toReal hT₀ hI hX hA_int, hA0, ENNReal.toReal_zero]
  have hUA0 : upperIntegral I (erealIndicator A) = 0 := by
    rw [← coe_daniellIntegral_eq_upperIntegral I ⟨erealIndicator A, hA_int⟩, hIA0, EReal.coe_zero]
  have hUB0 : upperIntegral I (fnAbs (erealIndicator B)) = 0 := by
    rw [fnAbs_of_nonneg (erealIndicator_nonneg B)]
    refine le_antisymm ((upperIntegral_mono I (erealIndicator_mono hBA)).trans_eq hUA0) ?_
    rw [show (0 : EReal) = upperIntegral I 0 by
      rw [upperIntegral_of_mem hT₀ hI ⟨0, hT₀.zero_mem⟩, hI.map_zero hT₀, EReal.coe_zero]]
    exact upperIntegral_mono I (erealIndicator_nonneg B)
  obtain ⟨hB_int, hIB0⟩ := mem_integrableClass_of_upperIntegral_fnAbs_eq_zero hT₀ hI hUB0
  refine ⟨mem_daniellMeasurableSets_of_integrable hT₀ hI hB_int, hB_int, ?_⟩
  rw [daniellMeasure_apply_of_integrable hT₀ hI hX hB_int, hIB0, ENNReal.ofReal_zero]

/-- Completeness of the Daniell measure `daniellMeasure` on `daniellMeasurableSpace`. -/
theorem isComplete_daniellMeasure (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (hX : IsDaniellMeasurableFn I (erealIndicator univ)) :
    @Measure.IsComplete X (daniellMeasurableSpace hT₀ hI hX) (daniellMeasure hT₀ hI hX) := by
  rw [@measure_isComplete_iff_subset_null X (daniellMeasurableSpace hT₀ hI hX)
    (daniellMeasure hT₀ hI hX)]
  intro A hA hA0 B hBA
  rw [measurableSet_daniellMeasurableSpace_iff hT₀ hI hX] at hA ⊢
  exact (subset_daniellMeasurableSets_of_measure_zero hT₀ hI hX hA hA0 hBA).1

end DaniellMeasure

/-! ### Dyadic approximations and the Daniell–Stone Theorem -/

section DyadicApproximation
variable {X : Type*}

private theorem eq_fnSub_posPart_negPart (x : X → EReal) :
    x = fnSub (x ⊔ 0) ((-x) ⊔ 0) := by
  ext t; simp only [fnSub_apply, Pi.sup_apply, Pi.zero_apply, Pi.neg_apply]
  induction x t with
  | bot | top => simp
  | coe r =>
    rw [← EReal.coe_zero, ← EReal.coe_neg, ← ereal_coe_max, ← ereal_coe_max, erealSub_coe_coe]
    congr 1; rcases le_total 0 r with hr | hr
    · rw [max_eq_left hr, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hr, max_eq_left (by linarith)]; ring

private theorem toReal_eq_posPart_sub_negPart (x : X → EReal) (t : X) :
    (x t).toReal = ((x ⊔ 0) t).toReal - (((-x) ⊔ 0) t).toReal := by
  simp only [Pi.sup_apply, Pi.zero_apply, Pi.neg_apply]
  induction x t with
  | bot | top => simp
  | coe r =>
    rw [← EReal.coe_zero, ← EReal.coe_neg, ← ereal_coe_max, ← ereal_coe_max,
      EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe]
    rcases le_total 0 r with hr | hr
    · rw [max_eq_left hr, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hr, max_eq_left (by linarith)]; ring

private theorem toENNReal_fnAbs_eq_add (x : X → EReal) (t : X) :
    (fnAbs x t).toENNReal = ((x ⊔ 0) t).toENNReal + (((-x) ⊔ 0) t).toENNReal := by
  simp only [fnAbs_apply, Pi.sup_apply, Pi.zero_apply, Pi.neg_apply]
  rcases le_total 0 (x t) with hx | hx
  · have hnx : -(x t) ≤ 0 := by simpa using EReal.neg_le_neg_iff.mpr hx
    rw [sup_eq_left.mpr (hnx.trans hx), sup_eq_left.mpr hx, sup_eq_right.mpr hnx,
      EReal.toENNReal_zero, add_zero]
  · have hnx : 0 ≤ -(x t) := by simpa using EReal.neg_le_neg_iff.mpr hx
    rw [sup_eq_right.mpr (hx.trans hnx), sup_eq_right.mpr hx, sup_eq_left.mpr hnx,
      EReal.toENNReal_zero, zero_add]

private theorem measurable_ereal_toReal : Measurable EReal.toReal :=
  EReal.measurable_of_measurable_real measurable_id

private theorem measurable_erealAdd : Measurable (fun p : EReal × EReal ↦ erealAdd p.1 p.2) := by
  refine EReal.measurable_of_real_real ?_ ?_ ?_ ?_ ?_
  · simpa [erealAdd_coe_coe] using (measurable_fst.add measurable_snd).coe_real_ereal
  all_goals simp

private theorem measurable_erealSub : Measurable (fun p : EReal × EReal ↦ erealSub p.1 p.2) := by
  rw [show (fun p : EReal × EReal ↦ erealSub p.1 p.2) = fun p ↦ erealAdd p.1 (-p.2) from
    funext fun _ ↦ erealSub_def _ _]
  exact measurable_erealAdd.comp (measurable_fst.prodMk
    (continuous_neg.measurable.comp measurable_snd))

/-- Dyadic superlevel set `E_{k,n} = {t ∈ X | k 2^{-n} < x t}` of an extended-real function `x`. -/
def dyadicLevelSet (x : X → EReal) (k n : ℕ) : Set X :=
  {t | (((k : ℝ) / (2 : ℝ) ^ n : ℝ) : EReal) < x t}
theorem dyadicLevelSet_def (x : X → EReal) (k n : ℕ) :
    dyadicLevelSet x k n = {t | (((k : ℝ) / (2 : ℝ) ^ n : ℝ) : EReal) < x t} := by rfl
@[simp, grind =] theorem mem_dyadicLevelSet_iff {x : X → EReal} {k n : ℕ} {t : X} :
    t ∈ dyadicLevelSet x k n ↔ (((k : ℝ) / (2 : ℝ) ^ n : ℝ) : EReal) < x t := by rfl
theorem dyadicLevelSet_eq_zpow (x : X → EReal) (k n : ℕ) :
    dyadicLevelSet x k n = {t | (((k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) : ℝ) : EReal) < x t} := by
  ext t; simp [dyadicLevelSet_def, zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- Dyadic step approximation `φ_n = 2^{-n} ∑_{k=1}^{2^{2n}} χ_{E_{k,n}}` in `X → EReal`. -/
def dyadicApprox (x : X → EReal) (n : ℕ) : X → EReal :=
  fnSMul (((2 : ℝ) ^ n)⁻¹)
    (∑ k ∈ Finset.Icc 1 (2 ^ (2 * n)), erealIndicator (dyadicLevelSet x k n))
theorem dyadicApprox_def (x : X → EReal) (n : ℕ) :
    dyadicApprox x n = fnSMul (((2 : ℝ) ^ n)⁻¹)
      (∑ k ∈ Finset.Icc 1 (2 ^ (2 * n)), erealIndicator (dyadicLevelSet x k n)) := by rfl
theorem dyadicApprox_apply (x : X → EReal) (n : ℕ) (t : X) :
    dyadicApprox x n t = ((((2 : ℝ) ^ n)⁻¹ : ℝ) : EReal) *
      ∑ k ∈ Finset.Icc 1 (2 ^ (2 * n)), erealIndicator (dyadicLevelSet x k n) t := by
  rw [dyadicApprox_def, fnSMul_apply, Finset.sum_apply]

private def dyadicApproxReal (x : X → EReal) (n : ℕ) : X → ℝ :=
  ((2 : ℝ) ^ n)⁻¹ • ∑ k ∈ Finset.Icc 1 (2 ^ (2 * n)),
    (dyadicLevelSet x k n).indicator (1 : X → ℝ)

private theorem ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, (g i : EReal)) = ((∑ i ∈ s, g i : ℝ) : EReal) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih => rw [Finset.sum_cons, Finset.sum_cons, ih, EReal.coe_add]

private theorem dyadicApprox_eq_realToERealFn (x : X → EReal) (n : ℕ) :
    dyadicApprox x n = realToERealFn (dyadicApproxReal x n) := by
  ext t; rw [dyadicApprox_apply, realToERealFn_apply]; dsimp only [dyadicApproxReal]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, erealIndicator_apply]
  rw [ereal_coe_finset_sum, ← EReal.coe_mul]

private theorem sum_Icc_two_mul {M : ℕ} (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 (2 * M), g k = ∑ j ∈ Finset.Icc 1 M, (g (2 * j - 1) + g (2 * j)) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega),
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 2 by omega]
    ring

/-- The dyadic step approximations `dyadicApprox x` form a pointwise increasing sequence. -/
theorem dyadicApprox_mono (x : X → EReal) : Monotone (dyadicApprox x) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [dyadicApprox_eq_realToERealFn, dyadicApprox_eq_realToERealFn, realToERealFn_le_iff]
  intro t; dsimp only [dyadicApproxReal]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  let g : ℕ → ℝ := fun k ↦ (dyadicLevelSet x k (n + 1)).indicator (1 : X → ℝ) t
  have hg_nn : ∀ k, 0 ≤ g k := fun k ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
  have hpow : 2 ^ (2 * (n + 1)) = 2 * 2 ^ (2 * n + 1) := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ, mul_comm]
  change ((2 : ℝ) ^ n)⁻¹ * ∑ j ∈ Finset.Icc 1 (2 ^ (2 * n)),
      (dyadicLevelSet x j n).indicator (1 : X → ℝ) t ≤
    ((2 : ℝ) ^ (n + 1))⁻¹ * ∑ k ∈ Finset.Icc 1 (2 ^ (2 * (n + 1))), g k
  rw [hpow, sum_Icc_two_mul g]
  have hsub : Finset.Icc 1 (2 ^ (2 * n)) ⊆ Finset.Icc 1 (2 ^ (2 * n + 1)) :=
    Finset.Icc_subset_Icc_right (Nat.pow_le_pow_right (by omega) (by omega))
  have hpair_le : ∀ j ∈ Finset.Icc 1 (2 ^ (2 * n)),
      2 * (dyadicLevelSet x j n).indicator (1 : X → ℝ) t ≤ g (2 * j - 1) + g (2 * j) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    by_cases hjt : t ∈ dyadicLevelSet x j n
    · have hlt := mem_dyadicLevelSet_iff.mp hjt
      have h2j : t ∈ dyadicLevelSet x (2 * j) (n + 1) := by
        rw [mem_dyadicLevelSet_iff, show ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) =
          (j : ℝ) / (2 : ℝ) ^ n by push_cast; rw [pow_succ]; ring]
        exact hlt
      have h2jm1 : t ∈ dyadicLevelSet x (2 * j - 1) (n + 1) := by
        rw [mem_dyadicLevelSet_iff]
        have hle : (((2 * j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ n := by
          rw [Nat.cast_sub (by omega)]; push_cast; rw [pow_succ]
          have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          rw [div_le_div_iff₀ (by positivity) hpos]; linarith
        exact (EReal.coe_le_coe_iff.mpr hle).trans_lt hlt
      dsimp only [g]; rw [indicator_of_mem hjt, indicator_of_mem h2jm1, indicator_of_mem h2j]
      norm_num
    · rw [indicator_of_notMem hjt, mul_zero]; linarith [hg_nn (2 * j - 1), hg_nn (2 * j)]
  have hsum_le : 2 * ∑ j ∈ Finset.Icc 1 (2 ^ (2 * n)),
        (dyadicLevelSet x j n).indicator (1 : X → ℝ) t ≤
      ∑ j ∈ Finset.Icc 1 (2 ^ (2 * n + 1)), (g (2 * j - 1) + g (2 * j)) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hpair_le).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ add_nonneg (hg_nn _) (hg_nn _))
  rw [show ((2 : ℝ) ^ (n + 1))⁻¹ = ((2 : ℝ) ^ n)⁻¹ * 2⁻¹ by rw [pow_succ]; ring]
  have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by positivity
  nlinarith

/-- For any nonnegative function `x : X → EReal`, the dyadic step approximations `dyadicApprox x`
increase pointwise to `x`. -/
theorem tendstoInc_dyadicApprox {x : X → EReal} (hx : 0 ≤ x) :
    TendstoInc (dyadicApprox x) x := by
  refine ⟨dyadicApprox_mono x, fun t ↦ ?_⟩
  have hxt0 : 0 ≤ x t := hx t
  induction hxt : x t with
  | bot => exact absurd (hxt ▸ hxt0) (by decide)
  | top =>
    have heval : ∀ n, dyadicApprox x n t = (((2 : ℝ) ^ n : ℝ) : EReal) := fun n ↦ by
      rw [dyadicApprox_eq_realToERealFn, realToERealFn_apply]; congr 1
      dsimp only [dyadicApproxReal]; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      have hmem : ∀ k ∈ Finset.Icc 1 (2 ^ (2 * n)), t ∈ dyadicLevelSet x k n := fun k _ ↦ by
        rw [mem_dyadicLevelSet_iff, hxt]; exact EReal.coe_lt_top _
      rw [Finset.sum_congr rfl fun k hk ↦ indicator_of_mem (hmem k hk) (1 : X → ℝ),
        Pi.one_apply, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
        Nat.cast_pow, Nat.cast_ofNat, two_mul, pow_add, inv_mul_cancel_left₀ (by positivity)]
    simp_rw [heval]
    exact EReal.tendsto_coe_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  | coe r =>
    rcases (EReal.coe_nonneg.mp (hxt ▸ hxt0)).eq_or_lt with rfl | hr_pos
    · have heval0 : ∀ n, dyadicApprox x n t = 0 := fun n ↦ by
        rw [dyadicApprox_eq_realToERealFn, realToERealFn_apply, ← EReal.coe_zero]; congr 1
        dsimp only [dyadicApproxReal]; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        rw [Finset.sum_eq_zero fun k _ ↦ ?_, mul_zero]
        have hnot : t ∉ dyadicLevelSet x k n := by
          rw [mem_dyadicLevelSet_iff, hxt, EReal.coe_lt_coe_iff, not_lt]
          have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; positivity
        simp [hnot]
      simp_rw [heval0]; simp
    · suffices Tendsto (fun n ↦ dyadicApproxReal x n t) atTop (𝓝 r) by
        refine (EReal.tendsto_coe.mpr this).congr fun n ↦ ?_
        rw [← realToERealFn_apply, ← dyadicApprox_eq_realToERealFn]
      have hpow_atTop : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt one_lt_two
      obtain ⟨N, hN⟩ := (tendsto_atTop.mp hpow_atTop r).exists_forall_of_atTop
      have hclose : ∀ n ≥ N, |r - dyadicApproxReal x n t| ≤ ((2 : ℝ) ^ n)⁻¹ := by
        intro n hn
        have hr_le : r ≤ (2 : ℝ) ^ n := hN n hn
        have hpos_2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        set C : ℕ := ⌈r * (2 : ℝ) ^ n⌉₊
        set K : ℕ := C - 1
        have hCK : K + 1 = C := Nat.sub_add_cancel (Nat.ceil_pos.mpr (mul_pos hr_pos hpos_2n))
        have hK_le : K ≤ 2 ^ (2 * n) := (Nat.sub_le C 1).trans (Nat.ceil_le.mpr (by
          rw [Nat.cast_pow, Nat.cast_ofNat, two_mul, pow_add]
          exact mul_le_mul_of_nonneg_right hr_le hpos_2n.le))
        have hmem_iff : ∀ k : ℕ, t ∈ dyadicLevelSet x k n ↔ k ≤ K := fun k ↦ by
          rw [mem_dyadicLevelSet_iff, hxt, EReal.coe_lt_coe_iff, div_lt_iff₀ hpos_2n,
            show ((k : ℝ) < r * (2 : ℝ) ^ n ↔ k < C) by rw [← not_le, ← not_le, Nat.ceil_le],
            ← hCK, Nat.lt_succ_iff]
        have hsum_eq : (∑ k ∈ Finset.Icc 1 (2 ^ (2 * n)),
            (dyadicLevelSet x k n).indicator (1 : X → ℝ) t) = (K : ℝ) := by
          rw [show ∑ k ∈ Finset.Icc 1 (2 ^ (2 * n)),
                (dyadicLevelSet x k n).indicator (1 : X → ℝ) t =
              ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) by
            rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hK_le)]
            · exact Finset.sum_congr rfl fun k hk ↦ by
                rw [indicator_of_mem ((hmem_iff k).mpr (Finset.mem_Icc.mp hk).2), Pi.one_apply]
            · intro k hk hnotIcc
              exact indicator_of_notMem (mt (hmem_iff k).mp fun hle ↦
                hnotIcc (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hle⟩)) _,
            Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
        have happrox_val : dyadicApproxReal x n t = (K : ℝ) / (2 : ℝ) ^ n := by
          dsimp only [dyadicApproxReal]; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
          rw [hsum_eq, div_eq_inv_mul]
        have hlo : (K : ℝ) / (2 : ℝ) ^ n < r :=
          (div_lt_iff₀ hpos_2n).mpr (lt_of_not_ge (mt Nat.ceil_le.mpr (by omega)))
        have hCK_cast : (C : ℝ) = (K : ℝ) + 1 := by exact_mod_cast hCK.symm
        have hhi : r ≤ ((K : ℝ) + 1) / (2 : ℝ) ^ n :=
          (le_div_iff₀ hpos_2n).mpr ((Nat.le_ceil (r * (2 : ℝ) ^ n)).trans_eq hCK_cast)
        rw [happrox_val, abs_of_nonneg (by linarith)]
        have hdiff : ((K : ℝ) + 1) / (2 : ℝ) ^ n - (K : ℝ) / (2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
          rw [inv_eq_one_div]; ring
        linarith
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendsto_inv_atTop_zero.comp hpow_atTop) ε hε
      refine ⟨max N M, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      have h1 := hclose n ((le_max_left N M).trans hn)
      have h2 : dist (((2 : ℝ) ^ n)⁻¹) 0 < ε := hM n ((le_max_right N M).trans hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
      exact h1.trans_lt h2

end DyadicApproximation

section DaniellStone
variable {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}

/-- Superlevel sets `{t | α < x t}` of nonnegative functions `x ∈ integrableClass I` belong to
`daniellMeasurableSets I` whenever `χ_X` is Daniell measurable. -/
theorem superlevel_mem_daniellMeasurableSets_of_nonneg (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (hX : IsDaniellMeasurableFn I (erealIndicator univ))
    {x : X → EReal} (hx0 : 0 ≤ x) (hx : x ∈ integrableClass I) (α : ℝ) :
    {t | (α : EReal) < x t} ∈ daniellMeasurableSets I := by
  have hpos_case : ∀ β : ℝ, 0 < β → {t | (β : EReal) < x t} ∈ daniellMeasurableSets I := by
    intro β hβ
    have hℒ := isExtendedVectorLattice_integrableClass hT₀ hI
    have hβ_inv : 0 < β⁻¹ := inv_pos.mpr hβ
    let ax : X → EReal := fnSMul β⁻¹ x
    have hax_int : ax ∈ integrableClass I := hℒ.smul_mem β⁻¹ hx
    let y : X → EReal := fnSub ax (ax ⊓ erealIndicator univ)
    have hy_int : y ∈ integrableClass I := hℒ.sub_mem hax_int (hX.2 ax hax_int)
    have hy0 : 0 ≤ y := fnSub_nonneg_of_le inf_le_left
    let φ : ℕ → X → EReal := fun n ↦ erealIndicator univ ⊓ fnSMul (n + 1 : ℝ) y
    have hφ_meas : ∀ n, IsDaniellMeasurableFn I (φ n) := fun n ↦
      isDaniellMeasurableFn_of_mem_integrableClass hT₀ hI
        (le_inf (erealIndicator_nonneg univ) (fnSMul_nonneg_of_nonneg (by positivity) hy0))
        (by dsimp only [φ]; rw [inf_comm]; exact hX.2 _ (hℒ.smul_mem (n + 1 : ℝ) hy_int))
    refine isDaniellMeasurableFn_of_tendsto hT₀ hI hφ_meas fun t ↦ ?_
    set Eβ : Set X := {s | (β : EReal) < x s}
    by_cases ht : t ∈ Eβ
    · rw [erealIndicator_of_mem ht]
      have hlt : (β : EReal) < x t := ht
      induction hxt : x t with
      | bot => rw [hxt] at hlt; exact absurd hlt (not_lt_of_gt (EReal.bot_lt_coe β))
      | top =>
        refine tendsto_const_nhds.congr fun n ↦ ?_
        have haxt : ax t = ⊤ := by
          dsimp only [ax]; rw [fnSMul_apply, hxt, EReal.coe_mul_top_of_pos hβ_inv]
        have hyt : y t = ⊤ := by
          dsimp only [y]
          rw [fnSub_apply, Pi.inf_apply, haxt, erealIndicator_univ, Pi.one_apply, min_top_left,
            erealSub_def, ← EReal.coe_one, ← EReal.coe_neg, erealAdd_coe_right]
          exact EReal.top_add_of_ne_bot (EReal.coe_ne_bot (-1))
        dsimp only [φ]
        rw [Pi.inf_apply, erealIndicator_univ, Pi.one_apply, fnSMul_apply, hyt,
          EReal.coe_mul_top_of_pos (by positivity), min_top_right]
      | coe r =>
        rw [hxt, EReal.coe_lt_coe_iff] at hlt
        have hd_pos : 0 < β⁻¹ * r - 1 := by
          have : 1 < β⁻¹ * r := (lt_inv_mul_iff₀ hβ).mpr (by linarith)
          linarith
        have hyt : y t = ((β⁻¹ * r - 1 : ℝ) : EReal) := by
          have haxt : ax t = ((β⁻¹ * r : ℝ) : EReal) := by
            dsimp only [ax]; rw [fnSMul_apply, hxt, ← EReal.coe_mul]
          dsimp only [y]
          rw [fnSub_apply, Pi.inf_apply, haxt, erealIndicator_univ, Pi.one_apply,
            ← EReal.coe_one, ← ereal_coe_min, min_eq_right (by linarith), erealSub_coe_coe]
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨⌈(β⁻¹ * r - 1)⁻¹⌉₊, fun n hn ↦ ?_⟩)
        have hge1 : 1 ≤ (n + 1 : ℝ) * (β⁻¹ * r - 1) := by
          have h1 : (β⁻¹ * r - 1)⁻¹ ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
          exact (inv_le_iff_one_le_mul₀ hd_pos).mp (by linarith)
        dsimp only [φ]
        rw [Pi.inf_apply, erealIndicator_univ, Pi.one_apply, fnSMul_apply, hyt,
          ← EReal.coe_mul, ← EReal.coe_one, ← ereal_coe_min, min_eq_left hge1]
    · rw [erealIndicator_of_notMem ht]
      have hle : x t ≤ (β : EReal) := not_lt.mp ht
      have hxt0 : 0 ≤ x t := hx0 t
      have hyt0 : y t = 0 := by
        induction hxt : x t with
        | bot => exact absurd (hxt ▸ hxt0) (by decide)
        | top => rw [hxt] at hle; exact absurd hle (not_le_of_gt (EReal.coe_lt_top β))
        | coe r =>
          rw [hxt, EReal.coe_le_coe_iff] at hle
          have haxt : ax t = ((β⁻¹ * r : ℝ) : EReal) := by
            dsimp only [ax]; rw [fnSMul_apply, hxt, ← EReal.coe_mul]
          dsimp only [y]
          rw [fnSub_apply, Pi.inf_apply, haxt, erealIndicator_univ, Pi.one_apply, ← EReal.coe_one,
            ← ereal_coe_min, min_eq_left ((inv_mul_le_iff₀ hβ).mpr (by linarith)), erealSub_self]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      dsimp only [φ]
      rw [Pi.inf_apply, fnSMul_apply, hyt0, mul_zero, erealIndicator_univ, Pi.one_apply,
        min_eq_right zero_le_one]
  rcases lt_trichotomy α 0 with hα | rfl | hα
  · rw [show {t | (α : EReal) < x t} = univ by
      ext t; simp [(EReal.coe_lt_coe_iff.mpr hα).trans_le (hx0 t)]]
    exact hX
  · have h0_eq : {t | (0 : EReal) < x t} =
        ⋃ m : ℕ, {t | ((((m + 1 : ℝ)⁻¹ : ℝ)) : EReal) < x t} := by
      ext t; simp only [mem_ofPred_eq, mem_iUnion]
      refine ⟨fun hlt ↦ ?_, fun ⟨m, hm⟩ ↦ (EReal.coe_pos.mpr (by positivity)).trans hm⟩
      induction hxt : x t with
      | bot => rw [hxt] at hlt; exact absurd hlt (by decide)
      | top => exact ⟨0, EReal.coe_lt_top _⟩
      | coe r =>
        rw [hxt, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt
        obtain ⟨m, hm⟩ := exists_nat_gt r⁻¹
        exact ⟨m, EReal.coe_lt_coe_iff.mpr
          ((inv_lt_comm₀ hlt (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mp (by linarith))⟩
    rw [EReal.coe_zero, h0_eq]
    exact IsSigmaRing.iUnion_mem (isSigmaRing_daniellMeasurableSets hT₀ hI)
      fun m ↦ hpos_case _ (by positivity)
  · exact hpos_case α hα

/-- Every function `x ∈ integrableClass I` is measurable with respect to
`daniellMeasurableSpace`. -/
theorem measurable_of_mem_integrableClass (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (hX : IsDaniellMeasurableFn I (erealIndicator univ))
    {x : X → EReal} (hx : x ∈ integrableClass I) :
    @Measurable X EReal (daniellMeasurableSpace hT₀ hI hX) _ x := by
  have hℒ := isExtendedVectorLattice_integrableClass hT₀ hI
  have hnn : ∀ w : X → EReal, 0 ≤ w → w ∈ integrableClass I →
      @Measurable X EReal (daniellMeasurableSpace hT₀ hI hX) _ w := fun w hw0 hw ↦ by
    rw [@EReal.measurable_iff_measurableSet_gt X (daniellMeasurableSpace hT₀ hI hX) w]
    intro α; rw [measurableSet_daniellMeasurableSpace_iff hT₀ hI hX]
    exact superlevel_mem_daniellMeasurableSets_of_nonneg hT₀ hI hX hw0 hw α
  rw [eq_fnSub_posPart_negPart x, fnSub_def]
  exact measurable_erealSub.comp
    ((hnn (x ⊔ 0) (fun _ ↦ le_sup_right) (hℒ.sup_mem hx hℒ.zero_mem)).prodMk
      (hnn ((-x) ⊔ 0) (fun _ ↦ le_sup_right) (hℒ.sup_mem (hℒ.neg_mem hx) hℒ.zero_mem)))

private theorem lintegral_finset_sum_ennreal {ms : MeasurableSpace X} (μ : @Measure X ms)
    {ι : Type*} (s : Finset ι) (f : ι → X → ℝ≥0∞)
    (hf : ∀ i ∈ s, @Measurable X ℝ≥0∞ ms _ (f i)) :
    (∫⁻ t, ∑ i ∈ s, f i t ∂μ) = ∑ i ∈ s, ∫⁻ t, f i t ∂μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    simp_rw [Finset.sum_cons]
    rw [lintegral_add_left (hf a (Finset.mem_cons_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private theorem dyadicApprox_integrable_and_lintegral (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (hX : IsDaniellMeasurableFn I (erealIndicator univ))
    (x : X → EReal) (n : ℕ)
    (hk_int : ∀ k ∈ Finset.Icc 1 (2 ^ (2 * n)),
      erealIndicator (dyadicLevelSet x k n) ∈ integrableClass I) :
    ∃ hφn : dyadicApprox x n ∈ integrableClass I,
      (∫⁻ t, (dyadicApprox x n t).toENNReal ∂(daniellMeasure hT₀ hI hX)) =
        ENNReal.ofReal (daniellIntegral I ⟨dyadicApprox x n, hφn⟩) := by
  let ms := daniellMeasurableSpace hT₀ hI hX
  let μ := daniellMeasure hT₀ hI hX
  have hℒ := isExtendedVectorLattice_integrableClass hT₀ hI
  have hsum_int : ∀ s : Finset ℕ,
      (∀ k ∈ s, erealIndicator (dyadicLevelSet x k n) ∈ integrableClass I) →
      ∃ hm : realToERealFn (∑ k ∈ s, (dyadicLevelSet x k n).indicator (1 : X → ℝ)) ∈
          integrableClass I,
        daniellIntegral I ⟨_, hm⟩ = ∑ k ∈ s, (μ (dyadicLevelSet x k n)).toReal := by
    intro s hs; classical
    induction s using Finset.cons_induction with
    | empty =>
      refine ⟨by simp [hℒ.zero_mem], ?_⟩
      rw [show (⟨realToERealFn (∑ k ∈ (∅ : Finset ℕ),
            (dyadicLevelSet x k n).indicator (1 : X → ℝ)), _⟩ : integrableClass I) =
          ⟨0, hℒ.zero_mem⟩ from Subtype.ext (by simp),
        daniellIntegral_zero hT₀ hI, Finset.sum_empty]
    | cons a s has ih =>
      have ha_int := hs a (Finset.mem_cons_self a s)
      obtain ⟨hms, hIs⟩ := ih fun k hk ↦ hs k (Finset.mem_cons_of_mem hk)
      have hadd_eq : realToERealFn (∑ k ∈ Finset.cons a s has,
          (dyadicLevelSet x k n).indicator (1 : X → ℝ)) =
          fnAdd (erealIndicator (dyadicLevelSet x a n))
            (realToERealFn (∑ k ∈ s, (dyadicLevelSet x k n).indicator (1 : X → ℝ))) := by
        rw [Finset.sum_cons, ← realToERealFn_add, erealIndicator_def]
      refine ⟨hadd_eq ▸ hℒ.add_mem ha_int hms, ?_⟩
      rw [show (⟨_, hadd_eq ▸ hℒ.add_mem ha_int hms⟩ : integrableClass I) =
          ⟨fnAdd _ _, hℒ.add_mem ha_int hms⟩ from Subtype.ext hadd_eq,
        daniellIntegral_add hT₀ hI ⟨_, ha_int⟩ ⟨_, hms⟩,
        daniellIntegral_erealIndicator_eq_toReal hT₀ hI hX ha_int, hIs, Finset.sum_cons]
  obtain ⟨hms, hIs⟩ := hsum_int (Finset.Icc 1 (2 ^ (2 * n))) hk_int
  have hφ_eq : dyadicApprox x n = fnSMul (((2 : ℝ) ^ n)⁻¹)
      (realToERealFn (∑ k ∈ Finset.Icc 1 (2 ^ (2 * n)),
        (dyadicLevelSet x k n).indicator (1 : X → ℝ))) := by
    rw [dyadicApprox_eq_realToERealFn]; dsimp only [dyadicApproxReal]; rw [← realToERealFn_smul]
  have hφn : dyadicApprox x n ∈ integrableClass I := hφ_eq ▸ hℒ.smul_mem _ hms
  refine ⟨hφn, ?_⟩
  have hIφ : daniellIntegral I ⟨dyadicApprox x n, hφn⟩ =
      ((2 : ℝ) ^ n)⁻¹ * ∑ k ∈ Finset.Icc 1 (2 ^ (2 * n)), (μ (dyadicLevelSet x k n)).toReal := by
    rw [show (⟨dyadicApprox x n, hφn⟩ : integrableClass I) =
        ⟨fnSMul (((2 : ℝ) ^ n)⁻¹) _, hℒ.smul_mem _ hms⟩ from Subtype.ext hφ_eq,
      daniellIntegral_smul hT₀ hI _ ⟨_, hms⟩, hIs]
  have htoENN : ∀ t, (dyadicApprox x n t).toENNReal =
      ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) * ∑ k ∈ Finset.Icc 1 (2 ^ (2 * n)),
        (dyadicLevelSet x k n).indicator (1 : X → ℝ≥0∞) t := fun t ↦ by
    rw [dyadicApprox_eq_realToERealFn, realToERealFn_apply,
      EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    dsimp only [dyadicApproxReal]; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have hnn_ind : ∀ k ∈ Finset.Icc 1 (2 ^ (2 * n)),
        0 ≤ (dyadicLevelSet x k n).indicator (1 : X → ℝ) t :=
      fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg hnn_ind]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkt : t ∈ dyadicLevelSet x k n <;> simp [hkt]
  simp_rw [htoENN]
  have hk_meas : ∀ k ∈ Finset.Icc 1 (2 ^ (2 * n)),
      @Measurable X ℝ≥0∞ ms _ ((dyadicLevelSet x k n).indicator 1) := fun k hk ↦
    (@measurable_const ℝ≥0∞ X _ ms 1).indicator
      ((measurableSet_daniellMeasurableSpace_iff hT₀ hI hX).mpr
        (mem_daniellMeasurableSets_of_integrable hT₀ hI (hk_int k hk)))
  have hsum_meas : @Measurable X ℝ≥0∞ ms _ (fun t ↦ ∑ k ∈ Finset.Icc 1 (2 ^ (2 * n)),
      (dyadicLevelSet x k n).indicator (1 : X → ℝ≥0∞) t) := by
    classical exact Finset.measurable_sum (Finset.Icc 1 (2 ^ (2 * n))) fun k hk ↦ hk_meas k hk
  rw [lintegral_const_mul (ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹)) hsum_meas,
    lintegral_finset_sum_ennreal μ (Finset.Icc 1 (2 ^ (2 * n))) _ hk_meas, hIφ,
    ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun k _ ↦ ENNReal.toReal_nonneg]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_A := mem_daniellMeasurableSets_of_integrable hT₀ hI (hk_int k hk)
  have hk_fin : μ (dyadicLevelSet x k n) < ⊤ :=
    (erealIndicator_mem_integrableClass_iff_measure_lt_top hT₀ hI hX hk_A).mp (hk_int k hk)
  rw [lintegral_indicator_one ((measurableSet_daniellMeasurableSpace_iff hT₀ hI hX).mpr hk_A),
    ENNReal.ofReal_toReal hk_fin.ne]

private theorem dyadicLevelSet_integrable_of_nonneg_mem (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (hX : IsDaniellMeasurableFn I (erealIndicator univ))
    {x : X → EReal} (hx0 : 0 ≤ x) (hx : x ∈ integrableClass I) {k n : ℕ} (hk1 : 1 ≤ k) :
    erealIndicator (dyadicLevelSet x k n) ∈ integrableClass I := by
  have hℒ := isExtendedVectorLattice_integrableClass hT₀ hI
  have hE_meas : dyadicLevelSet x k n ∈ daniellMeasurableSets I :=
    superlevel_mem_daniellMeasurableSets_of_nonneg hT₀ hI hX hx0 hx ((k : ℝ) / (2 : ℝ) ^ n)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hc_pos : (0 : ℝ) < (2 : ℝ) ^ n / k := by positivity
  have heq : fnSMul ((2 : ℝ) ^ n / k) x ⊓ erealIndicator (dyadicLevelSet x k n) =
      erealIndicator (dyadicLevelSet x k n) := by
    ext t; rw [Pi.inf_apply, fnSMul_apply]
    by_cases ht : t ∈ dyadicLevelSet x k n
    · rw [erealIndicator_of_mem ht]
      have hmul := mul_le_mul_of_nonneg_left (mem_dyadicLevelSet_iff.mp ht).le
        (EReal.coe_nonneg.mpr hc_pos.le)
      have hcalc : ((2 : ℝ) ^ n / k) * ((k : ℝ) / (2 : ℝ) ^ n) = 1 := by field_simp
      rw [← EReal.coe_mul, hcalc, EReal.coe_one] at hmul
      exact min_eq_right hmul
    · rw [erealIndicator_of_notMem ht]
      exact min_eq_right (mul_nonneg (EReal.coe_nonneg.mpr hc_pos.le) (hx0 t))
  exact heq ▸ hE_meas.2 _ (hℒ.smul_mem ((2 : ℝ) ^ n / k) hx)

private theorem dyadicLevelSet_integrable_of_lintegral_lt_top (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (hX : IsDaniellMeasurableFn I (erealIndicator univ))
    {x : X → EReal}
    (hx_meas : @Measurable X EReal (daniellMeasurableSpace hT₀ hI hX) _ x)
    (hfin : (∫⁻ t, (x t).toENNReal ∂(daniellMeasure hT₀ hI hX)) < ⊤)
    {k n : ℕ} (hk1 : 1 ≤ k) :
    erealIndicator (dyadicLevelSet x k n) ∈ integrableClass I := by
  let μ := daniellMeasure hT₀ hI hX
  have hE_A : dyadicLevelSet x k n ∈ daniellMeasurableSets I :=
    (measurableSet_daniellMeasurableSpace_iff hT₀ hI hX).mp (hx_meas measurableSet_Ioi)
  rw [erealIndicator_mem_integrableClass_iff_measure_lt_top hT₀ hI hX hE_A]
  set c : ℝ := (k : ℝ) / (2 : ℝ) ^ n
  have hc_pos : 0 < c := by
    dsimp [c]; have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega); positivity
  have hof_pos : 0 < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc_pos
  have hsub : dyadicLevelSet x k n ⊆ {t | ENNReal.ofReal c ≤ (x t).toENNReal} := fun t ht ↦ by
    have hle := EReal.toENNReal_le_toENNReal (mem_dyadicLevelSet_iff.mp ht).le
    rwa [EReal.toENNReal_of_ne_top (EReal.coe_ne_top c), EReal.toReal_coe] at hle
  have hmarkov : ENNReal.ofReal c * μ (dyadicLevelSet x k n) ≤ ∫⁻ t, (x t).toENNReal ∂μ :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
      (mul_meas_ge_le_lintegral₀ hx_meas.ereal_toENNReal.aemeasurable (ENNReal.ofReal c))
  by_contra hntop
  rw [eq_top_iff.mpr (not_lt.mp hntop), ENNReal.mul_top hof_pos.ne'] at hmarkov
  exact hfin.not_ge hmarkov

private theorem nonneg_daniell_stone_core (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (hX : IsDaniellMeasurableFn I (erealIndicator univ))
    {x : X → EReal} (hx0 : 0 ≤ x) :
    (x ∈ integrableClass I ↔
      @Measurable X EReal (daniellMeasurableSpace hT₀ hI hX) _ x ∧
        (∫⁻ t, (x t).toENNReal ∂(daniellMeasure hT₀ hI hX)) < ⊤) ∧
    (∀ hx : x ∈ integrableClass I,
      (∫⁻ t, (x t).toENNReal ∂(daniellMeasure hT₀ hI hX)) =
        ENNReal.ofReal (daniellIntegral I ⟨x, hx⟩) ∧
      Integrable (fun t ↦ (x t).toReal) (daniellMeasure hT₀ hI hX) ∧
      daniellIntegral I ⟨x, hx⟩ = ∫ t, (x t).toReal ∂(daniellMeasure hT₀ hI hX)) := by
  let μ := daniellMeasure hT₀ hI hX
  have hinc := tendstoInc_dyadicApprox hx0
  obtain ⟨hmono, hsup_eq⟩ := tendstoInc_iff_iSup_eq.mp hinc
  have hsup_lintegral : ∀ (hk : ∀ n, ∀ k ∈ Finset.Icc 1 (2 ^ (2 * n)),
        erealIndicator (dyadicLevelSet x k n) ∈ integrableClass I),
      ∃ u : ℕ → integrableClass I,
        (∀ n, (u n).1 = dyadicApprox x n) ∧
        (∫⁻ t, (x t).toENNReal ∂μ) = ⨆ n, ENNReal.ofReal (daniellIntegral I (u n)) := by
    intro hk
    choose hφn hlint using fun n ↦ dyadicApprox_integrable_and_lintegral hT₀ hI hX x n (hk n)
    refine ⟨fun n ↦ ⟨dyadicApprox x n, hφn n⟩, fun _ ↦ rfl, ?_⟩
    have hpt : ∀ t, (x t).toENNReal = ⨆ n, (dyadicApprox x n t).toENNReal := fun t ↦ by
      conv_lhs => rw [← hsup_eq, iSup_apply]
      exact EReal.toENNReal_iSup (fun n ↦ dyadicApprox x n t)
    simp_rw [hpt]
    rw [lintegral_iSup
      (fun n ↦ (measurable_of_mem_integrableClass hT₀ hI hX (hφn n)).ereal_toENNReal)
      (fun m n hmn t ↦ EReal.toENNReal_le_toENNReal (hmono hmn t))]
    exact iSup_congr hlint
  have hfwd : ∀ hx : x ∈ integrableClass I,
      @Measurable X EReal (daniellMeasurableSpace hT₀ hI hX) _ x ∧
      (∫⁻ t, (x t).toENNReal ∂μ) = ENNReal.ofReal (daniellIntegral I ⟨x, hx⟩) ∧
      Integrable (fun t ↦ (x t).toReal) μ ∧
      daniellIntegral I ⟨x, hx⟩ = ∫ t, (x t).toReal ∂μ := by
    intro hx
    have hx_meas := measurable_of_mem_integrableClass hT₀ hI hX hx
    obtain ⟨u, hu_eq, hlint_eq⟩ := hsup_lintegral fun n k hk ↦
      dyadicLevelSet_integrable_of_nonneg_mem hT₀ hI hX hx0 hx (Finset.mem_Icc.mp hk).1
    have hu_inc : TendstoInc (fun n ↦ (u n).1) x := by simpa [hu_eq] using hinc
    have hbdd : BddAbove (range fun n ↦ daniellIntegral I (u n)) :=
      ⟨daniellIntegral I ⟨x, hx⟩,
        by rintro _ ⟨n, rfl⟩; exact daniellIntegral_mono (hu_inc.le_limit n)⟩
    obtain ⟨_, hItend⟩ := daniellIntegral_tendsto_of_inc hT₀ hI u hu_inc hbdd
    have hsup_val : (⨆ n, ENNReal.ofReal (daniellIntegral I (u n))) =
        ENNReal.ofReal (daniellIntegral I ⟨x, hx⟩) :=
      tendsto_nhds_unique (tendsto_atTop_iSup
        fun m n hmn ↦ ENNReal.ofReal_le_ofReal (daniellIntegral_mono (hu_inc.1 hmn)))
        ((ENNReal.continuous_ofReal.tendsto _).comp hItend)
    have hlint_x : (∫⁻ t, (x t).toENNReal ∂μ) = ENNReal.ofReal (daniellIntegral I ⟨x, hx⟩) :=
      hlint_eq.trans hsup_val
    have hae_ofReal : (fun t ↦ ENNReal.ofReal ((x t).toReal)) =ᵐ[μ] fun t ↦ (x t).toENNReal := by
      filter_upwards [ae_lt_top hx_meas.ereal_toENNReal
        (hlint_x.trans_lt ENNReal.ofReal_lt_top).ne] with t ht
      exact (EReal.toENNReal_of_ne_top (EReal.toENNReal_ne_top_iff.mp ht.ne)).symm
    have hlint_ofReal : (∫⁻ t, ENNReal.ofReal ((x t).toReal) ∂μ) =
        ENNReal.ofReal (daniellIntegral I ⟨x, hx⟩) :=
      (lintegral_congr_ae hae_ofReal).trans hlint_x
    have htoR_meas := measurable_ereal_toReal.comp hx_meas
    have htoR_nn : ∀ t, 0 ≤ (x t).toReal := fun t ↦ EReal.toReal_nonneg (hx0 t)
    refine ⟨hx_meas, hlint_x, ⟨htoR_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall htoR_nn)).mpr
        (hlint_ofReal.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall htoR_nn)
        htoR_meas.aestronglyMeasurable,
      hlint_ofReal, ENNReal.toReal_ofReal (daniellIntegral_nonneg hT₀ hI ⟨x, hx⟩ hx0)]
  refine ⟨⟨fun hx ↦ ⟨(hfwd hx).1, (hfwd hx).2.1.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩,
    fun hx ↦ (hfwd hx).2⟩
  rintro ⟨hx_meas, hfin⟩
  obtain ⟨u, hu_eq, hlint_eq⟩ := hsup_lintegral fun n k hk ↦
    dyadicLevelSet_integrable_of_lintegral_lt_top hT₀ hI hX hx_meas hfin (Finset.mem_Icc.mp hk).1
  have hu_inc : TendstoInc (fun n ↦ (u n).1) x := by simpa [hu_eq] using hinc
  have hbdd : BddAbove (range fun n ↦ daniellIntegral I (u n)) := by
    refine ⟨(∫⁻ t, (x t).toENNReal ∂μ).toReal, ?_⟩
    rintro _ ⟨n, rfl⟩
    refine (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp ?_
    rw [hlint_eq]; exact le_iSup (fun k ↦ ENNReal.ofReal (daniellIntegral I (u k))) n
  exact (daniellIntegral_tendsto_of_inc hT₀ hI u hu_inc hbdd).1

/-- Measure-theoretic integrability of an extended-real function `x : X → EReal` with respect to
`daniellMeasure`: `x` is measurable, almost everywhere finite, and `t ↦ (x t).toReal` is Bochner
integrable. -/
def IsDaniellMuIntegrable (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (hX : IsDaniellMeasurableFn I (erealIndicator univ)) (x : X → EReal) : Prop :=
  @Measurable X EReal (daniellMeasurableSpace hT₀ hI hX) _ x ∧
    (∀ᵐ t ∂(daniellMeasure hT₀ hI hX), fnAbs x t ≠ ⊤) ∧
    Integrable (fun t ↦ (x t).toReal) (daniellMeasure hT₀ hI hX)

theorem isDaniellMuIntegrable_def (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (hX : IsDaniellMeasurableFn I (erealIndicator univ)) (x : X → EReal) :
    IsDaniellMuIntegrable hT₀ hI hX x =
      (@Measurable X EReal (daniellMeasurableSpace hT₀ hI hX) _ x ∧
        (∀ᵐ t ∂(daniellMeasure hT₀ hI hX), fnAbs x t ≠ ⊤) ∧
        Integrable (fun t ↦ (x t).toReal) (daniellMeasure hT₀ hI hX)) := by rfl

@[simp, grind =] theorem isDaniellMuIntegrable_iff (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (hX : IsDaniellMeasurableFn I (erealIndicator univ))
    {x : X → EReal} :
    IsDaniellMuIntegrable hT₀ hI hX x ↔
      @Measurable X EReal (daniellMeasurableSpace hT₀ hI hX) _ x ∧
        (∀ᵐ t ∂(daniellMeasure hT₀ hI hX), fnAbs x t ≠ ⊤) ∧
        Integrable (fun t ↦ (x t).toReal) (daniellMeasure hT₀ hI hX) := by rfl

/-- Equivalence between `IsDaniellMuIntegrable` and measurability with finite Lebesgue integral
`∫⁻ t, (|x| t).toENNReal ∂μ < ⊤`. -/
theorem isDaniellMuIntegrable_iff_lintegral_lt_top (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (hX : IsDaniellMeasurableFn I (erealIndicator univ))
    {x : X → EReal} :
    IsDaniellMuIntegrable hT₀ hI hX x ↔
      @Measurable X EReal (daniellMeasurableSpace hT₀ hI hX) _ x ∧
        (∫⁻ t, (fnAbs x t).toENNReal ∂(daniellMeasure hT₀ hI hX)) < ⊤ := by
  let μ := daniellMeasure hT₀ hI hX
  rw [isDaniellMuIntegrable_iff]
  have henorm_eq : ∀ {t : X}, fnAbs x t ≠ ⊤ → (fnAbs x t).toENNReal = ‖(x t).toReal‖ₑ := by
    intro t ht
    set rx := (x t).toReal
    have hxc : (rx : EReal) = x t := coe_toReal_of_fnAbs_ne_top ht
    have habs : fnAbs x t = ((|rx| : ℝ) : EReal) := by
      rw [fnAbs_apply, ← hxc, ← EReal.coe_neg, ← ereal_coe_max, abs_eq_max_neg]
    rw [habs, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
      Real.eNorm_eq_ofReal_abs]
  refine ⟨fun ⟨hx_meas, hae_ntop, hint⟩ ↦ ⟨hx_meas, ?_⟩, fun ⟨hx_meas, hfin⟩ ↦ ⟨hx_meas, ?_, ?_⟩⟩
  · rw [lintegral_congr_ae (by filter_upwards [hae_ntop] with t ht using henorm_eq ht)]
    exact hasFiniteIntegral_iff_eNorm.mp hint.hasFiniteIntegral
  · have habs_meas : @Measurable X EReal (daniellMeasurableSpace hT₀ hI hX) _ (fnAbs x) := by
      rw [fnAbs_eq_sup_neg]; exact hx_meas.sup (continuous_neg.measurable.comp hx_meas)
    filter_upwards [ae_lt_top habs_meas.ereal_toENNReal hfin.ne] with t ht
    exact EReal.toENNReal_ne_top_iff.mp ht.ne
  · refine ⟨(measurable_ereal_toReal.comp hx_meas).aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.mpr ((lintegral_mono fun t ↦ ?_).trans_lt hfin)⟩
    by_cases ht : fnAbs x t = ⊤
    · rw [ht, EReal.toENNReal_top]; exact le_top
    · exact (henorm_eq ht).symm.le

/-- Daniell–Stone integrability characterization (`lintegral` form) for arbitrary extended-real
functions `x : X → EReal`. -/
theorem mem_integrableClass_iff_lintegral_lt_top (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (hX : IsDaniellMeasurableFn I (erealIndicator univ))
    {x : X → EReal} :
    x ∈ integrableClass I ↔
      @Measurable X EReal (daniellMeasurableSpace hT₀ hI hX) _ x ∧
        (∫⁻ t, (fnAbs x t).toENNReal ∂(daniellMeasure hT₀ hI hX)) < ⊤ := by
  let ms := daniellMeasurableSpace hT₀ hI hX
  let μ := daniellMeasure hT₀ hI hX
  have hℒ := isExtendedVectorLattice_integrableClass hT₀ hI
  have hcore_pos := (nonneg_daniell_stone_core hT₀ hI hX (x := x ⊔ 0) (fun _ ↦ le_sup_right)).1
  have hcore_neg := (nonneg_daniell_stone_core hT₀ hI hX (x := (-x) ⊔ 0) (fun _ ↦ le_sup_right)).1
  refine ⟨fun hx ↦ ?_, fun ⟨hx_meas, hfin⟩ ↦ ?_⟩
  · obtain ⟨hpos_m, hpos_fin⟩ := hcore_pos.mp (hℒ.sup_mem hx hℒ.zero_mem)
    obtain ⟨_, hneg_fin⟩ := hcore_neg.mp (hℒ.sup_mem (hℒ.neg_mem hx) hℒ.zero_mem)
    refine ⟨measurable_of_mem_integrableClass hT₀ hI hX hx, ?_⟩
    simp_rw [toENNReal_fnAbs_eq_add x]
    rw [lintegral_add_left hpos_m.ereal_toENNReal]
    exact ENNReal.add_lt_top.mpr ⟨hpos_fin, hneg_fin⟩
  · have hpos_m : @Measurable X EReal ms _ (x ⊔ 0) := hx_meas.sup (@measurable_const EReal X _ ms 0)
    have hneg_m : @Measurable X EReal ms _ ((-x) ⊔ 0) :=
      (continuous_neg.measurable.comp hx_meas).sup (@measurable_const EReal X _ ms 0)
    have hpos_fin : (∫⁻ t, ((x ⊔ 0) t).toENNReal ∂μ) < ⊤ :=
      (lintegral_mono fun t ↦ by rw [toENNReal_fnAbs_eq_add]; exact le_self_add).trans_lt hfin
    have hneg_fin : (∫⁻ t, (((-x) ⊔ 0) t).toENNReal ∂μ) < ⊤ :=
      (lintegral_mono fun t ↦ by rw [toENNReal_fnAbs_eq_add]; exact le_add_self).trans_lt hfin
    rw [eq_fnSub_posPart_negPart x]
    exact hℒ.sub_mem (hcore_pos.mpr ⟨hpos_m, hpos_fin⟩) (hcore_neg.mpr ⟨hneg_m, hneg_fin⟩)

/-- Daniell–Stone integrability characterization (`IsDaniellMuIntegrable` form) for arbitrary
extended-real functions `x : X → EReal`. -/
theorem mem_integrableClass_iff_isDaniellMuIntegrable (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (hX : IsDaniellMeasurableFn I (erealIndicator univ))
    {x : X → EReal} :
    x ∈ integrableClass I ↔ IsDaniellMuIntegrable hT₀ hI hX x :=
  (mem_integrableClass_iff_lintegral_lt_top hT₀ hI hX).trans
    (isDaniellMuIntegrable_iff_lintegral_lt_top hT₀ hI hX).symm

/-- Equality of the Daniell integral and the measure-theoretic Bochner integral for every
`x : integrableClass I`. -/
theorem daniellIntegral_eq_integral (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (hX : IsDaniellMeasurableFn I (erealIndicator univ))
    (x : integrableClass I) :
    daniellIntegral I x = ∫ t, (x.1 t).toReal ∂(daniellMeasure hT₀ hI hX) := by
  have hℒ := isExtendedVectorLattice_integrableClass hT₀ hI
  have hx_pos : x.1 ⊔ 0 ∈ integrableClass I := hℒ.sup_mem x.2 hℒ.zero_mem
  have hx_neg : (-x.1) ⊔ 0 ∈ integrableClass I := hℒ.sup_mem (hℒ.neg_mem x.2) hℒ.zero_mem
  obtain ⟨_, hint_pos, hI_pos⟩ :=
    (nonneg_daniell_stone_core hT₀ hI hX (x := x.1 ⊔ 0) (fun _ ↦ le_sup_right)).2 hx_pos
  obtain ⟨_, hint_neg, hI_neg⟩ :=
    (nonneg_daniell_stone_core hT₀ hI hX (x := (-x.1) ⊔ 0) (fun _ ↦ le_sup_right)).2 hx_neg
  have hI_sub : daniellIntegral I x =
      daniellIntegral I ⟨x.1 ⊔ 0, hx_pos⟩ - daniellIntegral I ⟨(-x.1) ⊔ 0, hx_neg⟩ := by
    conv_lhs => rw [show x = ⟨fnSub (x.1 ⊔ 0) ((-x.1) ⊔ 0), hℒ.sub_mem hx_pos hx_neg⟩ from
      Subtype.ext (eq_fnSub_posPart_negPart x.1)]
    exact daniellIntegral_sub hT₀ hI ⟨_, hx_pos⟩ ⟨_, hx_neg⟩
  simp_rw [toReal_eq_posPart_sub_negPart x.1]
  rw [hI_sub, hI_pos, hI_neg, integral_sub hint_pos hint_neg]

/-- Unconditional Daniell–Stone equivalence for real-valued functions `f : X → ℝ`: by completeness
of `daniellMeasure`, Bochner integrability `Integrable f μ` coincides with
`realToERealFn f ∈ integrableClass I` with no extra measurability assumption on `f`. -/
theorem realToERealFn_mem_integrableClass_iff_integrable (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (hX : IsDaniellMeasurableFn I (erealIndicator univ))
    {f : X → ℝ} :
    realToERealFn f ∈ integrableClass I ↔ Integrable f (daniellMeasure hT₀ hI hX) := by
  let ms := daniellMeasurableSpace hT₀ hI hX
  let μ := daniellMeasure hT₀ hI hX
  rw [mem_integrableClass_iff_isDaniellMuIntegrable hT₀ hI hX, isDaniellMuIntegrable_iff,
    show (fun t ↦ (realToERealFn f t).toReal) = f by ext t; simp]
  refine ⟨fun h ↦ h.2.2, fun hf ↦ ⟨?_, ?_, hf⟩⟩
  · have hf_meas : @Measurable X ℝ ms _ f :=
      @NullMeasurable.measurable_of_complete X ℝ ms μ (isComplete_daniellMeasure hT₀ hI hX) _ f
        hf.aemeasurable.nullMeasurable
    rw [realToERealFn_def]; exact hf_meas.coe_real_ereal
  · refine Eventually.of_forall fun t ↦ ?_
    rw [realToERealFn_abs, realToERealFn_apply]; exact EReal.coe_ne_top _

/-- For any real-valued function `f : X → ℝ` with `hf : realToERealFn f ∈ integrableClass I`, its
Daniell integral coincides with its Bochner integral against `daniellMeasure`. -/
theorem daniellIntegral_realToERealFn_eq_integral (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (hX : IsDaniellMeasurableFn I (erealIndicator univ))
    {f : X → ℝ} (hf : realToERealFn f ∈ integrableClass I) :
    daniellIntegral I ⟨realToERealFn f, hf⟩ = ∫ t, f t ∂(daniellMeasure hT₀ hI hX) := by
  simpa using daniellIntegral_eq_integral hT₀ hI hX ⟨realToERealFn f, hf⟩

/-- The Daniell–Stone Theorem (extended-real form): if `T₀` is an extended vector lattice on `X`
satisfying Stone's condition `∀ φ ∈ T₀, χ_X ⊓ φ ∈ T₀` and `I : T₀ → ℝ` is an `I`-integral, then
there exist a `σ`-algebra `ms` and a complete measure `μ` on `X` such that `x ∈ integrableClass I`
if and only if `x` is `ms`-measurable with `∫⁻ t, (|x| t).toENNReal ∂μ < ⊤` (equivalently `x` is
a.e. finite and `(x ·).toReal` is `μ`-integrable), and `∫ x = ∫ t, (x t).toReal ∂μ`. -/
theorem daniell_stone (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (hStone : ∀ φ ∈ T₀, erealIndicator univ ⊓ φ ∈ T₀) :
    let hX := isDaniellMeasurableFn_univ_of_forall_mem hT₀ hI hStone
    let ms := daniellMeasurableSpace hT₀ hI hX
    let μ := daniellMeasure hT₀ hI hX
    @Measure.IsComplete X ms μ ∧
      (∀ x : X → EReal,
        (x ∈ integrableClass I ↔ @Measurable X EReal ms _ x ∧
          (∫⁻ t, (fnAbs x t).toENNReal ∂μ) < ⊤) ∧
        (x ∈ integrableClass I ↔ IsDaniellMuIntegrable hT₀ hI hX x)) ∧
      ∀ x : integrableClass I, daniellIntegral I x = ∫ t, (x.1 t).toReal ∂μ := by
  let hX := isDaniellMeasurableFn_univ_of_forall_mem hT₀ hI hStone
  exact ⟨isComplete_daniellMeasure hT₀ hI hX,
    fun _ ↦ ⟨mem_integrableClass_iff_lintegral_lt_top hT₀ hI hX,
      mem_integrableClass_iff_isDaniellMuIntegrable hT₀ hI hX⟩,
    daniellIntegral_eq_integral hT₀ hI hX⟩

/-- The Daniell–Stone Theorem (real-valued form): under Stone's condition
`∀ φ ∈ T₀, χ_X ⊓ φ ∈ T₀`, a function `f : X → ℝ` is Daniell-integrable if and only if it is
Bochner-integrable with respect to `daniellMeasure`, with equal integrals. -/
theorem daniell_stone_real (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (hStone : ∀ φ ∈ T₀, erealIndicator univ ⊓ φ ∈ T₀) :
    let hX := isDaniellMeasurableFn_univ_of_forall_mem hT₀ hI hStone
    let μ := daniellMeasure hT₀ hI hX
    (∀ f : X → ℝ, realToERealFn f ∈ integrableClass I ↔ Integrable f μ) ∧
      ∀ (f : X → ℝ) (hf : realToERealFn f ∈ integrableClass I),
        daniellIntegral I ⟨realToERealFn f, hf⟩ = ∫ t, f t ∂μ := by
  let hX := isDaniellMeasurableFn_univ_of_forall_mem hT₀ hI hStone
  exact ⟨fun _ ↦ realToERealFn_mem_integrableClass_iff_integrable hT₀ hI hX,
    fun _ hf ↦ daniellIntegral_realToERealFn_eq_integral hT₀ hI hX hf⟩

end DaniellStone

end Papers.arxiv_2211_14964

