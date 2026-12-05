module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei A. Belyaev, Andrei A. Shkalikov,
   "Multipliers in the scale of periodic Bessel potential spaces with smoothness indices of
   different signs", arXiv:2212.05681, https://arxiv.org/abs/2212.05681. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.PeriodicBesselKernel
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Papers.arxiv_2212_05681.PeriodicBesselOp

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Periodic Bessel Potential Spaces `H^s_p(𝕋ⁿ)`, Lifting, Duality, and Embeddings

Formalizes Section 5 of `arXiv:2212.05681v1` (Alexei A. Belyaev and Andrei A. Shkalikov):
- Definitions `H^0_p_def`, `H^s_p_def`, normed Banach spaces `PeriodicBesselSpace n s p`
  (`H^s_p(𝕋ⁿ)`), and canonical isometry `gammaEquiv` (`Γ_p : L^p(𝕋ⁿ) ≃ₗᵢ[ℂ] H^0_p(𝕋ⁿ)`).
- Remark `toric_H_s_2_coefficients`: Fourier characterization of `H^s_2(𝕋ⁿ)` and its norm.
- Lemma `J_s_pi_isometry` (`periodicJIsometry`), completeness
  (`instCompleteSpacePeriodicBesselSpace`), and density of smooth regular distributions `𝐃(𝕋ⁿ)`
  (`denseRange_ofSmooth`).
- Duality pairing `dualPairing` (`⟨· ; ·⟩_{s,π}`), Remark `dual_scalar_product_estimate`,
  Lemma `zero_dual_scalar_product_representation`, Corollary
  `D'_convergence_implies_DSP_conbvergence`, Proposition `dual_scalar_product_representation`
  (with the conjugation on the second equality matching the paper's proof), Remark
  `dual_DSP_estimate`, Proposition `dual_inverse_estimate`, and Theorem `duality_theorem`
  (`dualityEquiv`).
- Theorem `periodic_embedding_theorem` (`periodic_embedding_mem`, `periodicEmbeddingCLM`).

## Source correspondence

* `arXiv:2212.05681v1`, Section 5:
  * Definition `H^0_p_def`: `MemH0p`, `memH0p_iff_exists_fun`.
  * Definition `H^s_p_def`: `MemHsp`, `PeriodicBesselSpace`, `gammaEquiv`.
  * Remark `toric_H_s_2_coefficients`: `memHsp_two_iff_summable`, `norm_hsp_two_eq_sqrt_tsum`.
  * Lemma `J_s_pi_isometry`: `periodicJIsometry`, `instCompleteSpacePeriodicBesselSpace`,
    `denseRange_ofSmooth`.
  * Remark `dual_scalar_product_estimate`: `dualPairing`, `norm_dualPairing_le`.
  * Lemma `zero_dual_scalar_product_representation`: `dualPairing_zero_right_ofSmooth`,
    `dualPairing_zero_left_ofSmooth`, `dualPairing_zero_conj_symm`.
  * Corollary `D'_convergence_implies_DSP_conbvergence`:
    `tendsto_dualPairing_zero_right_of_tendsto_toDist`,
    `tendsto_dualPairing_zero_left_of_tendsto_toDist`.
  * Proposition `dual_scalar_product_representation`: `dualPairing_right_ofSmooth`,
    `dualPairing_right_neg_ofSmooth`, `dualPairing_left_ofSmooth`.
  * Remark `dual_DSP_estimate`: `norm_apply_le_norm_hsp`, `tendsto_toDist_of_tendsto_hsp`.
  * Proposition `dual_inverse_estimate`: `exists_memHsp_norm_le_of_forall_norm_le`.
  * Theorem `duality_theorem`: `dualityEquiv`.
  * Theorem `periodic_embedding_theorem`: `periodic_embedding_mem`, `periodicEmbeddingCLM`.

## Formalization Notes

* In `arXiv:2212.05681v1`, the displayed statement of Proposition
  `dual_scalar_product_representation` omits a complex conjugate on the second equality, writing
  `⟨f ; u⟩_{s,π} = u(conj f)`, whereas its proof establishes the true identity
  `⟨f ; u⟩_{s,π} = conj (u(conj f))`. Here `dualPairing_left_ofSmooth` formalizes the proved
  identity.
-/

public section
noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped Real ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2212_05681

variable {n : ℕ}

/-! ### Section 1: Membership predicates `H^0_p(𝕋ⁿ)` and `H^s_p(𝕋ⁿ)` -/

/-- Membership in `H^0_p(𝕋ⁿ)` (`p ∈ [1, ∞)`): a periodic distribution `u ∈ 𝓓'(𝕋ⁿ)` represented by
an `L^p(𝕋ⁿ)` function. -/
def MemH0p (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : PeriodicDist n) : Prop :=
  ∃ f : Lp ℂ p (torusMeasure n), regularDistOfLp f = u

/-- Definitional characterization of `MemH0p`. -/
theorem memH0p_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : PeriodicDist n) :
    MemH0p p u = ∃ f : Lp ℂ p (torusMeasure n), regularDistOfLp f = u := (rfl)

/-- Equivalence form of the definition of `MemH0p`. -/
theorem memH0p_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : PeriodicDist n} :
    MemH0p p u ↔ ∃ f : Lp ℂ p (torusMeasure n), regularDistOfLp f = u := Iff.rfl

/-- Literal function-level characterization of Definition `H^0_p_def`: `u ∈ H^0_p(𝕋ⁿ)` iff there
exists `f ∈ L^p(𝕋ⁿ)` such that `u(φ) = ∫_{[-π,π]ⁿ} f_π(x) φ_π(x) dx` for all `φ ∈ 𝓓(𝕋ⁿ)`. -/
theorem memH0p_iff_exists_fun {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : PeriodicDist n} :
    MemH0p p u ↔ ∃ f : Torus n → ℂ, MemLp f p (torusMeasure n) ∧
      ∀ φ : SmoothTorus n, u φ = ∫ x in piCube n, liftToRn f x * liftToRn φ x := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f, Lp.memLp f, fun φ ↦ ?_⟩, fun ⟨f, hf, hu⟩ ↦ ?_⟩
  · rw [← hf, regularDistOfLp_apply, integral_torusMeasure_eq_setIntegral_piCube]
    refine setIntegral_congr_fun (measurableSet_piCube n) fun x _ ↦ ?_
    simp only [liftToRn_apply]
  · refine ⟨hf.toLp f, ?_⟩
    ext φ
    rw [regularDistOfLp_apply, hu φ,
      show (fun x ↦ liftToRn f x * liftToRn φ x) = liftToRn (fun z ↦ f z * φ z) from
        funext fun _ ↦ by simp only [liftToRn_apply],
      ← integral_torusMeasure_eq_setIntegral_piCube]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun z hz ↦ congrArg (· * φ z) hz)

/-- Every `L^p(𝕋ⁿ)` regular distribution belongs to `H^0_p(𝕋ⁿ)`. -/
@[simp] theorem memH0p_regularDistOfLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (torusMeasure n)) : MemH0p p (regularDistOfLp f) := ⟨f, rfl⟩

/-- Every smooth regular distribution belongs to `H^0_p(𝕋ⁿ)`. -/
@[simp] theorem memH0p_regularDistOfSmooth {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : SmoothTorus n) :
    MemH0p p (regularDistOfSmooth f) :=
  ⟨f.toLp p, (regularDistOfSmooth_eq_regularDistOfLp f).symm⟩

/-- Zero belongs to `H^0_p(𝕋ⁿ)`. -/
@[simp] theorem memH0p_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] : MemH0p p (0 : PeriodicDist n) :=
  ⟨0, regularDistOfLp_zero⟩

/-- `H^0_p(𝕋ⁿ)` is closed under addition. -/
theorem memH0p_add {p : ℝ≥0∞} [Fact (1 ≤ p)] {u v : PeriodicDist n}
    (hu : MemH0p p u) (hv : MemH0p p v) : MemH0p p (u + v) := by
  obtain ⟨f, rfl⟩ := hu; obtain ⟨g, rfl⟩ := hv
  exact ⟨f + g, regularDistOfLp_add f g⟩

/-- `H^0_p(𝕋ⁿ)` is closed under complex scalar multiplication. -/
theorem memH0p_smul {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℂ) {u : PeriodicDist n}
    (hu : MemH0p p u) : MemH0p p (c • u) := by
  obtain ⟨f, rfl⟩ := hu
  exact ⟨c • f, regularDistOfLp_smul c f⟩

/-- `H^0_p(𝕋ⁿ)` is closed under negation. -/
theorem memH0p_neg {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : PeriodicDist n}
    (hu : MemH0p p u) : MemH0p p (-u) := by
  rw [← neg_one_smul ℂ u]; exact memH0p_smul (-1) hu

/-- `H^0_p(𝕋ⁿ)` is closed under subtraction. -/
theorem memH0p_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] {u v : PeriodicDist n}
    (hu : MemH0p p u) (hv : MemH0p p v) : MemH0p p (u - v) := by
  rw [sub_eq_add_neg]; exact memH0p_add hu (memH0p_neg hv)

/-- Membership in the periodic Bessel potential space `H^s_p(𝕋ⁿ)` (Definition `H^s_p_def`):
`u ∈ H^s_p(𝕋ⁿ)` iff `J_{s,π}(u) ∈ H^0_p(𝕋ⁿ)`. -/
def MemHsp (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : PeriodicDist n) : Prop :=
  MemH0p p (periodicJ s u)

/-- Definitional characterization of `MemHsp`. -/
theorem memHsp_def (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : PeriodicDist n) :
    MemHsp s p u = MemH0p p (periodicJ s u) := (rfl)

/-- Equivalence form of the definition of `MemHsp`. -/
theorem memHsp_iff {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : PeriodicDist n} :
    MemHsp s p u ↔ MemH0p p (periodicJ s u) := Iff.rfl

/-- At smoothness order `s = 0`, `MemHsp 0 p` coincides with `MemH0p p`. -/
@[simp] theorem memHsp_zero_order {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : PeriodicDist n} :
    MemHsp 0 p u ↔ MemH0p p u := by
  rw [memHsp_iff, periodicJ_zero_apply]

/-- Every smooth regular distribution belongs to `H^s_p(𝕋ⁿ)` for every `s ∈ ℝ` and `p ≥ 1`. -/
@[simp] theorem memHsp_regularDistOfSmooth (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : SmoothTorus n) : MemHsp s p (regularDistOfSmooth f) := by
  rw [memHsp_iff, ← regularDistOfSmooth_smoothPeriodicJ]
  exact memH0p_regularDistOfSmooth (smoothPeriodicJ s f)

/-- Lifting invariance of membership: `J_{α,π}(u) ∈ H^{s - α}_p(𝕋ⁿ) ↔ u ∈ H^s_p(𝕋ⁿ)`. -/
@[simp] theorem memHsp_periodicJ_iff (s α : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : PeriodicDist n} :
    MemHsp (s - α) p (periodicJ α u) ↔ MemHsp s p u := by
  rw [memHsp_iff, memHsp_iff, periodicJ_periodicJ_apply, sub_add_cancel]

/-- Zero belongs to `H^s_p(𝕋ⁿ)`. -/
@[simp] theorem memHsp_zero (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MemHsp s p (0 : PeriodicDist n) := by
  rw [memHsp_iff, map_zero]; exact memH0p_zero p

/-- `H^s_p(𝕋ⁿ)` is closed under addition. -/
theorem memHsp_add {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u v : PeriodicDist n}
    (hu : MemHsp s p u) (hv : MemHsp s p v) : MemHsp s p (u + v) := by
  rw [memHsp_iff, map_add]; exact memH0p_add hu hv

/-- `H^s_p(𝕋ⁿ)` is closed under scalar multiplication. -/
theorem memHsp_smul {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℂ) {u : PeriodicDist n}
    (hu : MemHsp s p u) : MemHsp s p (c • u) := by
  rw [memHsp_iff, map_smul]; exact memH0p_smul c hu

/-- `H^s_p(𝕋ⁿ)` as a complex linear submodule of `PeriodicDist n`. -/
def memHspSubmodule (n : ℕ) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℂ (PeriodicDist n) where
  carrier := {u | MemHsp s p u}
  zero_mem' := memHsp_zero s p
  add_mem' := memHsp_add
  smul_mem' c _ hu := memHsp_smul c hu

@[simp] theorem mem_memHspSubmodule {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : PeriodicDist n} :
    u ∈ memHspSubmodule n s p ↔ MemHsp s p u := Iff.rfl

/-! ### Section 2: Normed Banach space `PeriodicBesselSpace n s p` (`H^s_p(𝕋ⁿ)`) -/

/-- The periodic Bessel potential space `H^s_p(𝕋ⁿ)` (`s ∈ ℝ`, `1 ≤ p`), consisting of periodic
distributions `u ∈ 𝓓'(𝕋ⁿ)` with `J_{s,π}(u) ∈ H^0_p(𝕋ⁿ)`. -/
@[ext]
structure PeriodicBesselSpace (n : ℕ) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  /-- The underlying periodic distribution in `𝓓'(𝕋ⁿ)`. -/
  toDist : PeriodicDist n
  /-- Proof that `toDist` belongs to `H^s_p(𝕋ⁿ)`. -/
  mem_hsp : MemHsp s p toDist

/-- Construct an element of `PeriodicBesselSpace n s p` from `u : PeriodicDist n` and
`hu : MemHsp s p u`. -/
def PeriodicBesselSpace.ofMem {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : PeriodicDist n}
    (hu : MemHsp s p u) : PeriodicBesselSpace n s p := ⟨u, hu⟩

@[simp] theorem PeriodicBesselSpace.toDist_ofMem {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : PeriodicDist n} (hu : MemHsp s p u) : (ofMem hu).toDist = u := (rfl)

/-- The canonical `L^p(𝕋ⁿ)` representative of `J_{s,π}(u)` for `u : PeriodicBesselSpace n s p`. -/
def PeriodicBesselSpace.toLp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : PeriodicBesselSpace n s p) : Lp ℂ p (torusMeasure n) :=
  (memH0p_iff.1 (memHsp_iff.1 u.mem_hsp)).choose

/-- Specification of `PeriodicBesselSpace.toLp`: `regularDistOfLp u.toLp = J_{s,π}(u.toDist)`. -/
@[simp] theorem PeriodicBesselSpace.regularDistOfLp_toLp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : PeriodicBesselSpace n s p) : regularDistOfLp u.toLp = periodicJ s u.toDist :=
  (memH0p_iff.1 (memHsp_iff.1 u.mem_hsp)).choose_spec

/-- Uniqueness characterization of `PeriodicBesselSpace.toLp`. -/
theorem PeriodicBesselSpace.toLp_eq_iff {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : PeriodicBesselSpace n s p) (f : Lp ℂ p (torusMeasure n)) :
    u.toLp = f ↔ regularDistOfLp f = periodicJ s u.toDist := by
  refine ⟨fun h ↦ h ▸ u.regularDistOfLp_toLp, fun h ↦ regularDistOfLp_injective ?_⟩
  rw [u.regularDistOfLp_toLp, h]

/-- `PeriodicBesselSpace.toLp` is injective. -/
theorem PeriodicBesselSpace.toLp_injective (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (PeriodicBesselSpace.toLp (n := n) (s := s) (p := p)) := by
  intro u v huv
  ext1
  have hJ : periodicJ s u.toDist = periodicJ s v.toDist := by
    rw [← u.regularDistOfLp_toLp, ← v.regularDistOfLp_toLp, huv]
  simpa using congrArg (periodicJ (-s)) hJ

/-- Construct an element of `PeriodicBesselSpace n s p` from an `L^p(𝕋ⁿ)` function via
`J_{-s,π}(𝐟)`. -/
def PeriodicBesselSpace.ofLp (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (torusMeasure n)) : PeriodicBesselSpace n s p :=
  ⟨periodicJ (-s) (regularDistOfLp f), by
    rw [memHsp_iff, periodicJ_periodicJ_apply, add_neg_cancel, periodicJ_zero_apply]
    exact memH0p_regularDistOfLp f⟩

@[simp] theorem PeriodicBesselSpace.toDist_ofLp (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (torusMeasure n)) :
    (ofLp s f).toDist = periodicJ (-s) (regularDistOfLp f) := (rfl)

@[simp] theorem PeriodicBesselSpace.toLp_ofLp (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (torusMeasure n)) : (ofLp s f).toLp = f := by
  rw [toLp_eq_iff, toDist_ofLp, periodicJ_periodicJ_apply, add_neg_cancel, periodicJ_zero_apply]

@[simp] theorem PeriodicBesselSpace.ofLp_toLp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : PeriodicBesselSpace n s p) : ofLp s u.toLp = u := by
  ext1; rw [toDist_ofLp, u.regularDistOfLp_toLp, periodicJ_periodicJ_apply, neg_add_cancel,
    periodicJ_zero_apply]

/-- Zero element of `PeriodicBesselSpace n s p`. -/
instance instZeroPeriodicBesselSpace (n : ℕ) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Zero (PeriodicBesselSpace n s p) := ⟨⟨0, memHsp_zero s p⟩⟩

/-- Pointwise addition on `PeriodicBesselSpace n s p`. -/
instance instAddPeriodicBesselSpace (n : ℕ) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Add (PeriodicBesselSpace n s p) := ⟨fun u v ↦ ⟨u.toDist + v.toDist, memHsp_add u.2 v.2⟩⟩

/-- Pointwise negation on `PeriodicBesselSpace n s p`. -/
instance instNegPeriodicBesselSpace (n : ℕ) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Neg (PeriodicBesselSpace n s p) :=
  ⟨fun u ↦ ⟨-u.toDist, by rw [← neg_one_smul ℂ u.toDist]; exact memHsp_smul (-1) u.2⟩⟩

/-- Pointwise subtraction on `PeriodicBesselSpace n s p`. -/
instance instSubPeriodicBesselSpace (n : ℕ) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Sub (PeriodicBesselSpace n s p) :=
  ⟨fun u v ↦ ⟨u.toDist - v.toDist, by
    rw [sub_eq_add_neg]; exact memHsp_add u.2 ((-v).2)⟩⟩

/-- Complex scalar multiplication on `PeriodicBesselSpace n s p`. -/
instance instSMulComplexPeriodicBesselSpace (n : ℕ) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SMul ℂ (PeriodicBesselSpace n s p) :=
  ⟨fun c u ↦ ⟨c • u.toDist, memHsp_smul c u.2⟩⟩

@[simp] theorem PeriodicBesselSpace.toDist_zero {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    (0 : PeriodicBesselSpace n s p).toDist = 0 := (rfl)

@[simp] theorem PeriodicBesselSpace.toDist_add {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : PeriodicBesselSpace n s p) : (u + v).toDist = u.toDist + v.toDist := (rfl)

@[simp] theorem PeriodicBesselSpace.toDist_neg {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : PeriodicBesselSpace n s p) : (-u).toDist = -u.toDist := (rfl)

@[simp] theorem PeriodicBesselSpace.toDist_sub {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : PeriodicBesselSpace n s p) : (u - v).toDist = u.toDist - v.toDist := (rfl)

@[simp] theorem PeriodicBesselSpace.toDist_smul {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (c : ℂ) (u : PeriodicBesselSpace n s p) : (c • u).toDist = c • u.toDist := (rfl)

/-- Additive commutative group structure on `PeriodicBesselSpace n s p`. -/
instance instAddCommGroupPeriodicBesselSpace (n : ℕ) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    AddCommGroup (PeriodicBesselSpace n s p) where
  add_assoc _ _ _ := PeriodicBesselSpace.ext (add_assoc _ _ _)
  zero_add _ := PeriodicBesselSpace.ext (zero_add _)
  add_zero _ := PeriodicBesselSpace.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := PeriodicBesselSpace.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := PeriodicBesselSpace.ext (sub_eq_add_neg _ _)
  add_comm _ _ := PeriodicBesselSpace.ext (add_comm _ _)

@[simp] theorem PeriodicBesselSpace.toLp_zero {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    (0 : PeriodicBesselSpace n s p).toLp = 0 := by
  rw [toLp_eq_iff, toDist_zero, map_zero, regularDistOfLp_zero]

@[simp] theorem PeriodicBesselSpace.toLp_add {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : PeriodicBesselSpace n s p) : (u + v).toLp = u.toLp + v.toLp := by
  rw [toLp_eq_iff, toDist_add, map_add, regularDistOfLp_add, regularDistOfLp_toLp,
    regularDistOfLp_toLp]

@[simp] theorem PeriodicBesselSpace.toLp_neg {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : PeriodicBesselSpace n s p) : (-u).toLp = -u.toLp := by
  rw [eq_neg_iff_add_eq_zero, ← toLp_add, neg_add_cancel, toLp_zero]

@[simp] theorem PeriodicBesselSpace.toLp_sub {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : PeriodicBesselSpace n s p) : (u - v).toLp = u.toLp - v.toLp := by
  rw [sub_eq_add_neg, sub_eq_add_neg, toLp_add, toLp_neg]

@[simp] theorem PeriodicBesselSpace.toLp_smul {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (c : ℂ) (u : PeriodicBesselSpace n s p) : (c • u).toLp = c • u.toLp := by
  rw [toLp_eq_iff, toDist_smul, map_smul, regularDistOfLp_smul, regularDistOfLp_toLp]

/-- The additive homomorphism `PeriodicBesselSpace n s p →+ Lp ℂ p (torusMeasure n)` induced by
`J_{s,π}`. -/
def PeriodicBesselSpace.toLpAddMonoidHom (n : ℕ) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    PeriodicBesselSpace n s p →+ Lp ℂ p (torusMeasure n) where
  toFun := PeriodicBesselSpace.toLp
  map_zero' := PeriodicBesselSpace.toLp_zero
  map_add' := PeriodicBesselSpace.toLp_add

@[simp] theorem PeriodicBesselSpace.toLpAddMonoidHom_apply {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : PeriodicBesselSpace n s p) : toLpAddMonoidHom n s p u = u.toLp := (rfl)

/-- Normed additive group structure on `PeriodicBesselSpace n s p`, induced by the `L^p(𝕋ⁿ)` norm
of `J_{s,π}(u)`: `‖u‖_{H^s_p(𝕋ⁿ)} = ‖J_{s,π}(u)‖_{L^p(𝕋ⁿ)}`. -/
instance instNormedAddCommGroupPeriodicBesselSpace (n : ℕ) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    NormedAddCommGroup (PeriodicBesselSpace n s p) :=
  NormedAddCommGroup.induced (PeriodicBesselSpace n s p) (Lp ℂ p (torusMeasure n))
    (PeriodicBesselSpace.toLpAddMonoidHom n s p)
    (fun u v h ↦ PeriodicBesselSpace.toLp_injective s p <| by
      simpa only [PeriodicBesselSpace.toLpAddMonoidHom_apply] using h)

/-- Norm characterization: `‖u‖ = ‖u.toLp‖` for every `u : PeriodicBesselSpace n s p`. -/
@[simp] theorem PeriodicBesselSpace.norm_eq_norm_toLp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : PeriodicBesselSpace n s p) : ‖u‖ = ‖u.toLp‖ := (rfl)

/-- Normed complex vector space structure on `PeriodicBesselSpace n s p`. -/
instance instNormedSpaceComplexPeriodicBesselSpace (n : ℕ) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    NormedSpace ℂ (PeriodicBesselSpace n s p) where
  one_smul _ := PeriodicBesselSpace.ext (one_smul ℂ _)
  mul_smul _ _ _ := PeriodicBesselSpace.ext (mul_smul _ _ _)
  smul_zero _ := PeriodicBesselSpace.ext (smul_zero _)
  smul_add _ _ _ := PeriodicBesselSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := PeriodicBesselSpace.ext (add_smul _ _ _)
  zero_smul _ := PeriodicBesselSpace.ext (zero_smul ℂ _)
  norm_smul_le c u := by
    rw [PeriodicBesselSpace.norm_eq_norm_toLp, PeriodicBesselSpace.toLp_smul, norm_smul,
      PeriodicBesselSpace.norm_eq_norm_toLp]

/-- The canonical isometric linear equivalence `PeriodicBesselSpace n s p ≃ₗᵢ[ℂ] Lp ℂ p (𝕋ⁿ)`
sending `u` to the `L^p(𝕋ⁿ)` representative of `J_{s,π}(u)`. -/
def PeriodicBesselSpace.toLpEquiv (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    PeriodicBesselSpace n s p ≃ₗᵢ[ℂ] Lp ℂ p (torusMeasure n) where
  toFun := PeriodicBesselSpace.toLp
  invFun := PeriodicBesselSpace.ofLp s
  left_inv := PeriodicBesselSpace.ofLp_toLp
  right_inv := PeriodicBesselSpace.toLp_ofLp s
  map_add' := PeriodicBesselSpace.toLp_add
  map_smul' := PeriodicBesselSpace.toLp_smul
  norm_map' _ := (rfl)

@[simp] theorem PeriodicBesselSpace.toLpEquiv_apply {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : PeriodicBesselSpace n s p) : toLpEquiv s p u = u.toLp := (rfl)

@[simp] theorem PeriodicBesselSpace.toLpEquiv_symm_apply {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (torusMeasure n)) : (toLpEquiv (n := n) s p).symm f = ofLp s f := (rfl)

/-- Completeness of `PeriodicBesselSpace n s p` (`H^s_p(𝕋ⁿ)` is a Banach space for every `s ∈ ℝ`
and `1 ≤ p`). -/
instance instCompleteSpacePeriodicBesselSpace (n : ℕ) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (PeriodicBesselSpace n s p) :=
  ((PeriodicBesselSpace.toLpEquiv (n := n) s p).isometry.isUniformInducing.completeSpace_congr
    (PeriodicBesselSpace.toLpEquiv s p).surjective).2 inferInstance

/-- The canonical isometric linear isomorphism `Γ_p : L^p(𝕋ⁿ) ≃ₗᵢ[ℂ] H^0_p(𝕋ⁿ)` mapping
`[f] ↦ 𝐟`. -/
def gammaEquiv (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (torusMeasure n) ≃ₗᵢ[ℂ] PeriodicBesselSpace n 0 p :=
  (PeriodicBesselSpace.toLpEquiv (n := n) 0 p).symm

@[simp] theorem toDist_gammaEquiv {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp ℂ p (torusMeasure n)) :
    (gammaEquiv n p f).toDist = regularDistOfLp f := by
  change (PeriodicBesselSpace.ofLp 0 f).toDist = regularDistOfLp f
  rw [PeriodicBesselSpace.toDist_ofLp, neg_zero, periodicJ_zero_apply]

@[simp] theorem toLp_gammaEquiv {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp ℂ p (torusMeasure n)) :
    (gammaEquiv n p f).toLp = f := PeriodicBesselSpace.toLp_ofLp 0 f

/-- Order-casting linear isometry equivalence for equal smoothness indices `s₁ = s₂`. -/
def PeriodicBesselSpace.castOrder {s₁ s₂ : ℝ} (h : s₁ = s₂) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    PeriodicBesselSpace n s₁ p ≃ₗᵢ[ℂ] PeriodicBesselSpace n s₂ p where
  toFun u := ⟨u.toDist, h ▸ u.mem_hsp⟩
  invFun u := ⟨u.toDist, h.symm ▸ u.mem_hsp⟩
  left_inv _ := PeriodicBesselSpace.ext rfl
  right_inv _ := PeriodicBesselSpace.ext rfl
  map_add' _ _ := PeriodicBesselSpace.ext rfl
  map_smul' _ _ := PeriodicBesselSpace.ext rfl
  norm_map' u := by subst h; rfl

@[simp] theorem PeriodicBesselSpace.toDist_castOrder {s₁ s₂ : ℝ} (h : s₁ = s₂)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : PeriodicBesselSpace n s₁ p) :
    (castOrder h p u).toDist = u.toDist := (rfl)

@[simp] theorem PeriodicBesselSpace.toLp_castOrder {s₁ s₂ : ℝ} (h : s₁ = s₂)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : PeriodicBesselSpace n s₁ p) :
    (castOrder h p u).toLp = u.toLp := by subst h; rfl

/-- Embed a smooth function `f ∈ 𝓓(𝕋ⁿ)` as a regular distribution in `H^s_p(𝕋ⁿ)`. -/
def ofSmooth (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SmoothTorus n →ₗ[ℂ] PeriodicBesselSpace n s p where
  toFun f := ⟨regularDistOfSmooth f, memHsp_regularDistOfSmooth s f⟩
  map_add' f g := PeriodicBesselSpace.ext (regularDistOfSmooth_add f g)
  map_smul' c f := PeriodicBesselSpace.ext (regularDistOfSmooth_smul c f)

@[simp] theorem toDist_ofSmooth (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : SmoothTorus n) :
    (ofSmooth s p f).toDist = regularDistOfSmooth f := (rfl)

@[simp] theorem toLp_ofSmooth (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : SmoothTorus n) :
    (ofSmooth s p f).toLp = (smoothPeriodicJ s f).toLp p := by
  rw [PeriodicBesselSpace.toLp_eq_iff, toDist_ofSmooth,
    ← regularDistOfSmooth_eq_regularDistOfLp, regularDistOfSmooth_smoothPeriodicJ]

/-- The `H^s_p` norm of a smooth function `f ∈ 𝓓(𝕋ⁿ)` equals `(eLpNorm (J_{s,π} f) p μ).toReal`. -/
theorem norm_ofSmooth_eq (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : SmoothTorus n) :
    ‖ofSmooth s p f‖ = (eLpNorm (smoothPeriodicJ s f) p (torusMeasure n)).toReal := by
  rw [PeriodicBesselSpace.norm_eq_norm_toLp, toLp_ofSmooth, Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae ((smoothPeriodicJ s f).coeFn_toLp p))

/-- Complex conjugation preserves the `H^s_p` norm of smooth functions: `‖conj f‖ = ‖f‖`. -/
theorem norm_ofSmooth_star (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : SmoothTorus n) :
    ‖ofSmooth s p (star f)‖ = ‖ofSmooth s p f‖ := by
  rw [norm_ofSmooth_eq, norm_ofSmooth_eq, smoothPeriodicJ_star]
  congr 1
  exact eLpNorm_congr_eNorm_ae ((star (smoothPeriodicJ s f)).continuous.aestronglyMeasurable)
    ((smoothPeriodicJ s f).continuous.aestronglyMeasurable)
    (ae_of_all _ fun z ↦ by
      rw [SmoothTorus.coe_star, ← ofReal_norm, ← ofReal_norm, Complex.norm_conj])

/-- Exact `H^s_p` norm of the constant function `1`: `‖1‖_{H^s_p(𝕋ⁿ)} = (2π)^{n / p}`. -/
theorem norm_ofSmooth_one (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ‖ofSmooth (n := n) s p 1‖ = (2 * Real.pi) ^ ((n : ℝ) / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hμ0 : torusMeasure n ≠ 0 := fun h ↦ by
    have h1 := congrArg (· Set.univ) h
    rw [torusMeasure_univ, FunLike.coe_zero, Pi.zero_apply] at h1
    exact (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < (2 * Real.pi) ^ n)).ne' h1
  rw [norm_ofSmooth_eq, smoothPeriodicJ_one,
    show ((1 : SmoothTorus n) : Torus n → ℂ) = fun _ ↦ (1 : ℂ) from funext SmoothTorus.coe_one,
    eLpNorm_const (1 : ℂ) hp0 hμ0, eNorm_one, one_mul, torusMeasure_univ,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ n),
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    one_div, div_eq_mul_inv]

/-- `ofSmooth s p` is injective. -/
theorem ofSmooth_injective (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (ofSmooth (n := n) s p) := fun _ _ h ↦
  regularDistOfSmooth_injective (congrArg PeriodicBesselSpace.toDist h)

/-! ### Section 3: Fourier characterization of `H^s_2(𝕋ⁿ)` (Remark `toric_H_s_2_coefficients`) -/

/-- **Remark `toric_H_s_2_coefficients` (membership)**: `u ∈ H^s_2(𝕋ⁿ)` iff
`∑_{k ∈ ℤⁿ} |c_k(u)|² (1 + |k|²)^s` converges. -/
theorem memHsp_two_iff_summable (s : ℝ) (u : PeriodicDist n) :
    MemHsp s 2 u ↔
      Summable (fun k : Fin n → ℤ ↦ ‖distFourierCoeff u k‖ ^ 2 * (1 + freqNormSq k) ^ s) := by
  have hterm (k : Fin n → ℤ) :
      ‖distFourierCoeff (periodicJ s u) k‖ ^ 2 =
        ‖distFourierCoeff u k‖ ^ 2 * (1 + freqNormSq k) ^ s := by
    have h1 : 0 < 1 + freqNormSq k := by linarith [freqNormSq_nonneg k]
    rw [distFourierCoeff_periodicJ, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg h1.le _), ← Real.rpow_mul_natCast h1.le,
      show s / 2 * (2 : ℕ) = s by push_cast; ring, mul_comm]
  refine ⟨fun hu ↦ ?_, fun hsum ↦ ?_⟩
  · obtain ⟨f, hf⟩ := memH0p_iff.1 (memHsp_iff.1 hu)
    have hcoeff (k : Fin n → ℤ) : fourierCoeff f k = distFourierCoeff (periodicJ s u) k := by
      rw [← distFourierCoeff_regularDistOfLp, hf]
    simpa only [hcoeff, hterm] using (hasSum_norm_sq_fourierCoeff_eq_integral (Lp.memLp f)).summable
  · have hsumJ : Summable (fun k : Fin n → ℤ ↦ ‖distFourierCoeff (periodicJ s u) k‖ ^ 2) := by
      simpa only [hterm] using hsum
    obtain ⟨g, _, hg⟩ := exists_memLp_two_of_summable_norm_sq hsumJ
    refine memHsp_iff.2 (memH0p_iff.2 ⟨g, periodicDist_ext_of_distFourierCoeff_eq fun k ↦ ?_⟩)
    rw [distFourierCoeff_regularDistOfLp, hg k]

/-- **Remark `toric_H_s_2_coefficients` (norm formula)**: for every `u ∈ H^s_2(𝕋ⁿ)`,
`‖u‖_{H^s_2(𝕋ⁿ)} = √(∑_{k ∈ ℤⁿ} |c_k(u)|² (1 + |k|²)^s)`. -/
theorem norm_hsp_two_eq_sqrt_tsum (s : ℝ) (u : PeriodicBesselSpace n s 2) :
    ‖u‖ = Real.sqrt (∑' k : Fin n → ℤ,
      ‖distFourierCoeff u.toDist k‖ ^ 2 * (1 + freqNormSq k) ^ s) := by
  have hterm (k : Fin n → ℤ) :
      ‖fourierCoeff u.toLp k‖ ^ 2 =
        ‖distFourierCoeff u.toDist k‖ ^ 2 * (1 + freqNormSq k) ^ s := by
    have h1 : 0 < 1 + freqNormSq k := by linarith [freqNormSq_nonneg k]
    rw [← distFourierCoeff_regularDistOfLp, u.regularDistOfLp_toLp, distFourierCoeff_periodicJ,
      norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h1.le _),
      ← Real.rpow_mul_natCast h1.le, show s / 2 * (2 : ℕ) = s by push_cast; ring, mul_comm]
  have hparseval := hasSum_norm_sq_fourierCoeff_eq_integral (Lp.memLp u.toLp)
  have hnorm_sq : ‖u‖ ^ 2 = ∫ z, ‖(u.toLp : Torus n → ℂ) z‖ ^ 2 ∂(torusMeasure n) := by
    rw [PeriodicBesselSpace.norm_eq_norm_toLp, ← Complex.ofReal_inj,
      show ((‖u.toLp‖ ^ 2 : ℝ) : ℂ) = inner ℂ u.toLp u.toLp from by
        rw [inner_self_eq_norm_sq_to_K]; simp,
      L2.inner_def,
      show ((∫ z, ‖(u.toLp : Torus n → ℂ) z‖ ^ 2 ∂(torusMeasure n) : ℝ) : ℂ) =
        ∫ z, ((‖(u.toLp : Torus n → ℂ) z‖ ^ 2 : ℝ) : ℂ) ∂(torusMeasure n) from
          (integral_ofReal).symm]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, Complex.mul_conj', Complex.ofReal_pow]
  rw [← Real.sqrt_sq (norm_nonneg u), hnorm_sq, ← hparseval.tsum_eq]
  congr 1; exact tsum_congr hterm

/-! ### Section 4: Lifting isometry `J_{α,π}` and density of `𝐃(𝕋ⁿ)` -/

/-- **Lemma `J_s_pi_isometry`**: for any `s, α ∈ ℝ` and `p ≥ 1`, the restriction of `J_{α,π}`
to `H^s_p(𝕋ⁿ)` is a `ℂ`-linear isometric isomorphism `H^s_p(𝕋ⁿ) ≃ₗᵢ[ℂ] H^{s - α}_p(𝕋ⁿ)`. -/
def periodicJIsometry (s α : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    PeriodicBesselSpace n s p ≃ₗᵢ[ℂ] PeriodicBesselSpace n (s - α) p where
  toFun u := ⟨periodicJ α u.toDist, (memHsp_periodicJ_iff s α).2 u.mem_hsp⟩
  invFun v := ⟨periodicJ (-α) v.toDist, by
    have hv := v.mem_hsp
    rw [← memHsp_periodicJ_iff (s - α) (-α)] at hv
    rwa [sub_neg_eq_add, sub_add_cancel] at hv⟩
  left_inv u := PeriodicBesselSpace.ext <| by
    change periodicJ (-α) (periodicJ α u.toDist) = u.toDist
    rw [periodicJ_periodicJ_apply, neg_add_cancel, periodicJ_zero_apply]
  right_inv v := PeriodicBesselSpace.ext <| by
    change periodicJ α (periodicJ (-α) v.toDist) = v.toDist
    rw [periodicJ_periodicJ_apply, add_neg_cancel, periodicJ_zero_apply]
  map_add' _ _ := PeriodicBesselSpace.ext (map_add (periodicJ α) _ _)
  map_smul' _ _ := PeriodicBesselSpace.ext (map_smul (periodicJ α) _ _)
  norm_map' u := by
    have htoLp :
        (⟨periodicJ α u.toDist, (memHsp_periodicJ_iff s α).2 u.mem_hsp⟩ :
          PeriodicBesselSpace n (s - α) p).toLp = u.toLp := by
      rw [PeriodicBesselSpace.toLp_eq_iff, u.regularDistOfLp_toLp, periodicJ_periodicJ_apply,
        sub_add_cancel]
    change ‖(⟨periodicJ α u.toDist, (memHsp_periodicJ_iff s α).2 u.mem_hsp⟩ :
      PeriodicBesselSpace n (s - α) p).toLp‖ = ‖u.toLp‖
    rw [htoLp]

@[simp] theorem toDist_periodicJIsometry (s α : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : PeriodicBesselSpace n s p) :
    (periodicJIsometry s α p u).toDist = periodicJ α u.toDist := (rfl)

@[simp] theorem toLp_periodicJIsometry (s α : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : PeriodicBesselSpace n s p) :
    (periodicJIsometry s α p u).toLp = u.toLp := by
  rw [PeriodicBesselSpace.toLp_eq_iff, toDist_periodicJIsometry, u.regularDistOfLp_toLp,
    periodicJ_periodicJ_apply, sub_add_cancel]

@[simp] theorem toDist_periodicJIsometry_symm (s α : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : PeriodicBesselSpace n (s - α) p) :
    ((periodicJIsometry s α p).symm v).toDist = periodicJ (-α) v.toDist := (rfl)

@[simp] theorem periodicJIsometry_ofSmooth (s α : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : SmoothTorus n) :
    periodicJIsometry s α p (ofSmooth s p f) = ofSmooth (s - α) p (smoothPeriodicJ α f) := by
  ext1; rw [toDist_periodicJIsometry, toDist_ofSmooth, toDist_ofSmooth,
    regularDistOfSmooth_smoothPeriodicJ]

private theorem denseRange_smoothTorus_toLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    DenseRange (fun f : SmoothTorus n ↦ f.toLp p) := by
  let e := torusEquivUnitAddTorus n
  let eC : C(Torus n, UnitAddTorus (Fin n)) := ⟨e, e.continuous⟩
  let eSymmC : C(UnitAddTorus (Fin n), Torus n) := ⟨e.symm, e.symm.continuous⟩
  have hdense_C : DenseRange (ContinuousMap.toLp (E := ℂ) p (torusMeasure n) ℂ) :=
    ContinuousMap.toLp_denseRange ℂ (torusMeasure n) ℂ hp_top
  have htrig_C : DenseRange (fun f : SmoothTorus n ↦ f.toContinuousMap) := by
    intro F
    let G : C(UnitAddTorus (Fin n), ℂ) := F.comp eSymmC
    have hG : G ∈ (Submodule.span ℂ
        (Set.range (UnitAddTorus.mFourier (d := Fin n)))).topologicalClosure := by
      rw [UnitAddTorus.span_mFourier_closure_eq_top]; exact Submodule.mem_top
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨H, hH_mem, hH_dist⟩ := Metric.mem_closure_iff.1 hG ε hε
    have hsmooth : ∀ H ∈ Submodule.span ℂ
        (Set.range (UnitAddTorus.mFourier (d := Fin n))),
        ∃ f : SmoothTorus n, f.toContinuousMap = H.comp eC := by
      intro H hH_mem
      induction hH_mem using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        refine ⟨(((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) • fourierBasisFn k, ?_⟩
        ext z
        simp only [SmoothTorus.toContinuousMap_apply, SmoothTorus.coe_smul,
          ContinuousMap.comp_apply, eC, ContinuousMap.coe_mk]
        have hbr := fourierBasisFn_bridge k (e z)
        rw [Homeomorph.symm_apply_apply] at hbr
        rw [hbr, ← mul_assoc, ← Complex.ofReal_mul,
          ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi),
          show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]
      | zero => exact ⟨0, by ext z; simp⟩
      | add x y _ _ ihx ihy =>
        obtain ⟨fx, hfx⟩ := ihx; obtain ⟨fy, hfy⟩ := ihy
        refine ⟨fx + fy, ?_⟩
        ext z
        have hx' := congrArg (fun g : C(Torus n, ℂ) ↦ g z) hfx
        have hy' := congrArg (fun g : C(Torus n, ℂ) ↦ g z) hfy
        simpa [SmoothTorus.toContinuousMap_apply] using congrArg₂ (· + ·) hx' hy'
      | smul a x _ ihx =>
        obtain ⟨fx, hfx⟩ := ihx
        refine ⟨a • fx, ?_⟩
        ext z
        have hx' := congrArg (fun g : C(Torus n, ℂ) ↦ g z) hfx
        simpa [SmoothTorus.toContinuousMap_apply] using congrArg (a * ·) hx'
    obtain ⟨f, hf⟩ := hsmooth H hH_mem
    refine ⟨f.toContinuousMap, ⟨f, rfl⟩, ?_⟩
    rw [hf, dist_eq_norm]
    have hnorm : ‖F - H.comp eC‖ = ‖G - H‖ := by
      refine le_antisymm ?_ ?_
      · rw [ContinuousMap.norm_le _ (norm_nonneg _)]; intro z
        simpa [G, eC, eSymmC, ContinuousMap.sub_apply] using
          ContinuousMap.norm_coe_le_norm (G - H) (e z)
      · rw [ContinuousMap.norm_le _ (norm_nonneg _)]; intro t
        simpa [G, eC, eSymmC, ContinuousMap.sub_apply] using
          ContinuousMap.norm_coe_le_norm (F - H.comp eC) (e.symm t)
    rwa [hnorm, ← dist_eq_norm]
  have hcomp : (fun f : SmoothTorus n ↦ f.toLp p) =
      ContinuousMap.toLp (E := ℂ) p (torusMeasure n) ℂ ∘
        (fun f : SmoothTorus n ↦ f.toContinuousMap) :=
    funext fun f ↦ by
      apply Lp.ext
      have h1 : (f.toLp p : Torus n → ℂ) =ᵐ[torusMeasure n] f := f.coeFn_toLp p
      have h2 : (f : Torus n → ℂ) =ᵐ[torusMeasure n] (f.toContinuousMap : Torus n → ℂ) :=
        Filter.Eventually.of_forall fun z ↦ (f.toContinuousMap_apply z).symm
      have h3 : ((ContinuousMap.toLp (E := ℂ) p (torusMeasure n) ℂ f.toContinuousMap :
          Lp ℂ p (torusMeasure n)) : Torus n → ℂ) =ᵐ[torusMeasure n]
          (f.toContinuousMap : Torus n → ℂ) :=
        ContinuousMap.coeFn_toLp (torusMeasure n) f.toContinuousMap
      exact (h1.trans h2).trans h3.symm
  rw [hcomp]
  exact hdense_C.comp htrig_C (ContinuousMap.toLp (E := ℂ) p (torusMeasure n) ℂ).continuous

/-- Density of smooth regular distributions `𝐃(𝕋ⁿ)` in `H^s_p(𝕋ⁿ)` for every `s ∈ ℝ` and
`p ∈ [1, ∞)`. -/
theorem denseRange_ofSmooth (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    DenseRange (ofSmooth (n := n) s p) := by
  have h0 : DenseRange (ofSmooth (n := n) 0 p) := by
    have hcomp : (ofSmooth (n := n) 0 p : SmoothTorus n → PeriodicBesselSpace n 0 p) =
        (PeriodicBesselSpace.toLpEquiv 0 p).symm ∘ (fun f : SmoothTorus n ↦ f.toLp p) := by
      funext f; ext1
      rw [Function.comp_apply, PeriodicBesselSpace.toLpEquiv_symm_apply,
        PeriodicBesselSpace.toDist_ofLp, neg_zero, periodicJ_zero_apply,
        ← regularDistOfSmooth_eq_regularDistOfLp, toDist_ofSmooth]
    rw [hcomp]
    exact (PeriodicBesselSpace.toLpEquiv 0 p).symm.surjective.denseRange.comp
      (denseRange_smoothTorus_toLp hp_top) (PeriodicBesselSpace.toLpEquiv 0 p).symm.continuous
  have hmap : DenseRange (fun f : SmoothTorus n ↦
      periodicJIsometry 0 (-s) p (ofSmooth 0 p f)) :=
    (periodicJIsometry 0 (-s) p).surjective.denseRange.comp h0
      (periodicJIsometry 0 (-s) p).continuous
  have hcast : DenseRange (fun f : SmoothTorus n ↦
      PeriodicBesselSpace.castOrder (show (0 : ℝ) - (-s) = s by ring) p
        (periodicJIsometry 0 (-s) p (ofSmooth 0 p f))) :=
    (PeriodicBesselSpace.castOrder (show (0 : ℝ) - (-s) = s by ring) p).surjective.denseRange.comp
      hmap (PeriodicBesselSpace.castOrder (show (0 : ℝ) - (-s) = s by ring) p).continuous
  have heq : (fun f : SmoothTorus n ↦
      PeriodicBesselSpace.castOrder (show (0 : ℝ) - (-s) = s by ring) p
        (periodicJIsometry 0 (-s) p (ofSmooth 0 p f))) =
      (ofSmooth s p) ∘ (smoothPeriodicJ (-s)) := by
    funext f; ext1
    rw [Function.comp_apply, PeriodicBesselSpace.toDist_castOrder, toDist_periodicJIsometry,
      toDist_ofSmooth, toDist_ofSmooth, regularDistOfSmooth_smoothPeriodicJ]
  rw [heq] at hcast
  intro u
  exact closure_mono (Set.range_comp_subset_range (smoothPeriodicJ (-s)) (ofSmooth s p)) (hcast u)

/-! ### Section 5: Duality pairing `⟨· ; ·⟩_{s,π}` and technical duality results -/

/-- The sesquilinear duality pairing `⟨u ; v⟩_{s,π} = ∫_{𝕋ⁿ} (J_{-s,π} u) · conj (J_{s,π} v)`
between `H^{-s}_{p'}(𝕋ⁿ)` and `H^s_p(𝕋ⁿ)`. -/
def dualPairing (s : ℝ) {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    (u : PeriodicBesselSpace n (-s) p') (v : PeriodicBesselSpace n s p) : ℂ :=
  ∫ z, (u.toLp : Torus n → ℂ) z * conj ((v.toLp : Torus n → ℂ) z) ∂(torusMeasure n)

/-- Definitional formula for `dualPairing`. -/
theorem dualPairing_def (s : ℝ) {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    (u : PeriodicBesselSpace n (-s) p') (v : PeriodicBesselSpace n s p) :
    dualPairing s u v =
      ∫ z, (u.toLp : Torus n → ℂ) z * conj ((v.toLp : Torus n → ℂ) z) ∂(torusMeasure n) := (rfl)

private theorem integrable_mul_conj_toLp {s : ℝ} {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [hp : p.HolderConjugate p'] (u : PeriodicBesselSpace n (-s) p')
    (v : PeriodicBesselSpace n s p) :
    Integrable (fun z ↦ (u.toLp : Torus n → ℂ) z * conj ((v.toLp : Torus n → ℂ) z))
      (torusMeasure n) := by
  have hv_conj : MemLp (fun z ↦ conj ((v.toLp : Torus n → ℂ) z)) p (torusMeasure n) :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' (Lp.memLp v.toLp)
  have : p'.HolderConjugate p := hp.symm
  exact (Lp.memLp u.toLp).integrable_mul hv_conj

/-- Additivity of `dualPairing` in the first argument. -/
@[simp] theorem dualPairing_add_left (s : ℝ) {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [p.HolderConjugate p'] (u₁ u₂ : PeriodicBesselSpace n (-s) p')
    (v : PeriodicBesselSpace n s p) :
    dualPairing s (u₁ + u₂) v = dualPairing s u₁ v + dualPairing s u₂ v := by
  simp only [dualPairing_def]
  rw [integral_congr_ae (by
      filter_upwards [PeriodicBesselSpace.toLp_add u₁ u₂ ▸ Lp.coeFn_add u₁.toLp u₂.toLp] with z hz
      rw [hz, Pi.add_apply, add_mul]),
    integral_add (integrable_mul_conj_toLp u₁ v) (integrable_mul_conj_toLp u₂ v)]

/-- Additivity of `dualPairing` in the second argument. -/
@[simp] theorem dualPairing_add_right (s : ℝ) {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [p.HolderConjugate p'] (u : PeriodicBesselSpace n (-s) p')
    (v₁ v₂ : PeriodicBesselSpace n s p) :
    dualPairing s u (v₁ + v₂) = dualPairing s u v₁ + dualPairing s u v₂ := by
  simp only [dualPairing_def]
  rw [integral_congr_ae (by
      filter_upwards [PeriodicBesselSpace.toLp_add v₁ v₂ ▸ Lp.coeFn_add v₁.toLp v₂.toLp] with z hz
      rw [hz, Pi.add_apply, map_add, mul_add]),
    integral_add (integrable_mul_conj_toLp u v₁) (integrable_mul_conj_toLp u v₂)]

/-- Complex linearity of `dualPairing` in the first argument. -/
@[simp] theorem dualPairing_smul_left (s : ℝ) {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    (c : ℂ) (u : PeriodicBesselSpace n (-s) p')
    (v : PeriodicBesselSpace n s p) :
    dualPairing s (c • u) v = c * dualPairing s u v := by
  simp only [dualPairing_def]
  rw [integral_congr_ae (by
      filter_upwards [PeriodicBesselSpace.toLp_smul c u ▸ Lp.coeFn_smul c u.toLp] with z hz
      rw [hz, Pi.smul_apply, smul_eq_mul, mul_assoc]),
    integral_const_mul]

/-- Complex antilinearity of `dualPairing` in the second argument. -/
@[simp] theorem dualPairing_smul_right (s : ℝ) {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    (c : ℂ) (u : PeriodicBesselSpace n (-s) p')
    (v : PeriodicBesselSpace n s p) :
    dualPairing s u (c • v) = conj c * dualPairing s u v := by
  simp only [dualPairing_def]
  rw [integral_congr_ae (by
      filter_upwards [PeriodicBesselSpace.toLp_smul c v ▸ Lp.coeFn_smul c v.toLp] with z hz
      rw [hz, Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm]),
    integral_const_mul]

/-- Conjugate symmetry of `dualPairing` when swapping orders and exponents. -/
theorem dualPairing_conj_symm (s : ℝ) {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    (u : PeriodicBesselSpace n (-s) p') (v : PeriodicBesselSpace n s p) :
    dualPairing (-s) (PeriodicBesselSpace.castOrder (neg_neg s).symm p v) u =
      conj (dualPairing s u v) := by
  rw [dualPairing_def, dualPairing_def, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [PeriodicBesselSpace.toLp_castOrder, map_mul, starRingEnd_self_apply, mul_comm]

/-- **Remark `dual_scalar_product_estimate`**: Hölder bound
`‖⟨u ; v⟩_{s,π}‖ ≤ ‖u‖_{H^{-s}_{p'}(𝕋ⁿ)} · ‖v‖_{H^s_p(𝕋ⁿ)}`. -/
theorem norm_dualPairing_le (s : ℝ) {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [hp : p.HolderConjugate p'] (u : PeriodicBesselSpace n (-s) p')
    (v : PeriodicBesselSpace n s p) :
    ‖dualPairing s u v‖ ≤ ‖u‖ * ‖v‖ := by
  have : p'.HolderConjugate p := hp.symm
  have h1 : ‖dualPairing s u v‖ₑ ≤
      eLpNorm (u.toLp : Torus n → ℂ) p' (torusMeasure n) *
        eLpNorm (fun z ↦ conj ((v.toLp : Torus n → ℂ) z)) p (torusMeasure n) :=
    TauCeti.enorm_integral_mul_le
  have hconj : eLpNorm (fun z ↦ conj ((v.toLp : Torus n → ℂ) z)) p (torusMeasure n) =
      eLpNorm (v.toLp : Torus n → ℂ) p (torusMeasure n) :=
    eLpNorm_congr_eNorm_ae
      (Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v.toLp))
      (Lp.aestronglyMeasurable v.toLp)
      (ae_of_all _ fun z ↦ by rw [← ofReal_norm, ← ofReal_norm, Complex.norm_conj])
  rw [hconj] at h1
  have hfin : eLpNorm (u.toLp : Torus n → ℂ) p' (torusMeasure n) *
      eLpNorm (v.toLp : Torus n → ℂ) p (torusMeasure n) ≠ ⊤ :=
    ENNReal.mul_ne_top (Lp.memLp u.toLp).eLpNorm_lt_top.ne (Lp.memLp v.toLp).eLpNorm_lt_top.ne
  have h2 := ENNReal.toReal_mono hfin h1
  rw [ENNReal.toReal_mul, toReal_eNorm, ← Lp.norm_def, ← Lp.norm_def] at h2
  rw [PeriodicBesselSpace.norm_eq_norm_toLp, PeriodicBesselSpace.norm_eq_norm_toLp]
  exact h2

/-- **Lemma `zero_dual_scalar_product_representation` (part 1a)**: for `u ∈ H^0_p(𝕋ⁿ)` and
`f ∈ 𝓓(𝕋ⁿ)`, `⟨u ; 𝐟⟩_{0,π} = u(conj f)`. -/
theorem dualPairing_zero_right_ofSmooth {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    (u : PeriodicBesselSpace n 0 p) (f : SmoothTorus n) :
    dualPairing 0 (PeriodicBesselSpace.castOrder neg_zero.symm p u) (ofSmooth 0 p' f) =
      u.toDist (star f) := by
  rw [dualPairing_def, PeriodicBesselSpace.toLp_castOrder, toLp_ofSmooth]
  have h0 : smoothPeriodicJ 0 f = f := regularDistOfSmooth_injective <| by
    rw [regularDistOfSmooth_smoothPeriodicJ, periodicJ_zero_apply]
  rw [h0]
  have hu : u.toDist = regularDistOfLp u.toLp := by
    rw [u.regularDistOfLp_toLp, periodicJ_zero_apply]
  rw [hu, regularDistOfLp_apply]
  refine integral_congr_ae ((f.coeFn_toLp p').mono fun z hz ↦ ?_)
  dsimp only; rw [hz, SmoothTorus.coe_star]

/-- **Lemma `zero_dual_scalar_product_representation` (part 1b)**: for `u ∈ H^0_p(𝕋ⁿ)` and
`f ∈ 𝓓(𝕋ⁿ)`, `⟨𝐟 ; u⟩_{0,π} = conj (u(conj f))`. -/
theorem dualPairing_zero_left_ofSmooth {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    (u : PeriodicBesselSpace n 0 p) (f : SmoothTorus n) :
    dualPairing 0 (ofSmooth (-0) p' f) u = conj (u.toDist (star f)) := by
  have h := dualPairing_conj_symm 0 (ofSmooth (-0) p' f) u
  have hsym := dualPairing_zero_right_ofSmooth (p' := p') u f
  have hval : dualPairing 0 (PeriodicBesselSpace.castOrder neg_zero.symm p u) (ofSmooth 0 p' f) =
      conj (dualPairing 0 (ofSmooth (-0) p' f) u) := by
    rw [← h, dualPairing_def, dualPairing_def]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [PeriodicBesselSpace.toLp_castOrder, PeriodicBesselSpace.toLp_castOrder,
      toLp_ofSmooth, toLp_ofSmooth, neg_zero]
  rw [← hsym, hval, starRingEnd_self_apply]

/-- **Lemma `zero_dual_scalar_product_representation` (part 2)**: conjugate symmetry
`⟨𝐟 ; u⟩_{0,π} = conj ⟨u ; 𝐟⟩_{0,π}`. -/
theorem dualPairing_zero_conj_symm {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    (u : PeriodicBesselSpace n 0 p) (f : SmoothTorus n) :
    dualPairing 0 (ofSmooth (-0) p' f) u =
      conj (dualPairing 0 (PeriodicBesselSpace.castOrder neg_zero.symm p u) (ofSmooth 0 p' f)) := by
  rw [dualPairing_zero_left_ofSmooth, dualPairing_zero_right_ofSmooth]

/-- **Corollary `D'_convergence_implies_DSP_conbvergence` (part 1)**: weak-* convergence in
`𝓓'(𝕋ⁿ)` implies convergence of `⟨u_k ; 𝐟⟩_{0,π}` for every `f ∈ 𝓓(𝕋ⁿ)`. -/
theorem tendsto_dualPairing_zero_right_of_tendsto_toDist {p p' : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ p')] {u : ℕ → PeriodicBesselSpace n 0 p}
    {u₀ : PeriodicBesselSpace n 0 p}
    (h : Tendsto (fun k ↦ (u k).toDist) atTop (𝓝 u₀.toDist)) (f : SmoothTorus n) :
    Tendsto (fun k ↦ dualPairing 0 (PeriodicBesselSpace.castOrder neg_zero.symm p (u k))
      (ofSmooth 0 p' f)) atTop
      (𝓝 (dualPairing 0 (PeriodicBesselSpace.castOrder neg_zero.symm p u₀) (ofSmooth 0 p' f))) := by
  simp_rw [dualPairing_zero_right_ofSmooth]
  exact tendsto_periodicDist_iff.1 h (star f)

/-- **Corollary `D'_convergence_implies_DSP_conbvergence` (part 2)**: weak-* convergence in
`𝓓'(𝕋ⁿ)` implies convergence of `⟨𝐟 ; u_k⟩_{0,π}` for every `f ∈ 𝓓(𝕋ⁿ)`. -/
theorem tendsto_dualPairing_zero_left_of_tendsto_toDist {p p' : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ p')] {u : ℕ → PeriodicBesselSpace n 0 p}
    {u₀ : PeriodicBesselSpace n 0 p}
    (h : Tendsto (fun k ↦ (u k).toDist) atTop (𝓝 u₀.toDist)) (f : SmoothTorus n) :
    Tendsto (fun k ↦ dualPairing 0 (ofSmooth (-0) p' f) (u k)) atTop
      (𝓝 (dualPairing 0 (ofSmooth (-0) p' f) u₀)) := by
  simp_rw [dualPairing_zero_left_ofSmooth]
  exact Complex.continuous_conj.continuousAt.tendsto.comp (tendsto_periodicDist_iff.1 h (star f))

/-- Symmetry of the periodic Bessel operator `J_{s,π}` with respect to the distributional pairing:
`(J_{s,π} u)(f) = u(J_{s,π} f)` for all `u ∈ 𝓓'(𝕋ⁿ)` and `f ∈ 𝓓(𝕋ⁿ)`. -/
theorem periodicJ_apply_eq_apply_smoothPeriodicJ (s : ℝ) (u : PeriodicDist n) (f : SmoothTorus n) :
    periodicJ s u f = u (smoothPeriodicJ s f) := by
  rw [action_of_distribution_on_function_tsum, action_of_distribution_on_function_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [distFourierCoeff_periodicJ, fourierCoeff_smoothPeriodicJ, freqNormSq_neg]
  ring

/-- **Proposition `dual_scalar_product_representation` (right smooth argument)**: for
`u ∈ H^{-s}_{p'}(𝕋ⁿ)` and `f ∈ 𝓓(𝕋ⁿ)`, `⟨u ; 𝐟⟩_{s,π} = u(conj f)`. -/
theorem dualPairing_right_ofSmooth (s : ℝ) {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    (u : PeriodicBesselSpace n (-s) p') (f : SmoothTorus n) :
    dualPairing s u (ofSmooth s p f) = u.toDist (star f) := by
  rw [dualPairing_def, toLp_ofSmooth]
  calc ∫ z, (u.toLp : Torus n → ℂ) z * conj (((smoothPeriodicJ s f).toLp p : Torus n → ℂ) z)
        ∂(torusMeasure n)
      = ∫ z, (u.toLp : Torus n → ℂ) z * (star (smoothPeriodicJ s f) : SmoothTorus n) z
        ∂(torusMeasure n) := integral_congr_ae (((smoothPeriodicJ s f).coeFn_toLp p).mono
          fun z hz ↦ by dsimp only; rw [hz, SmoothTorus.coe_star])
    _ = regularDistOfLp u.toLp (star (smoothPeriodicJ s f)) := (regularDistOfLp_apply _ _).symm
    _ = periodicJ (-s) u.toDist (smoothPeriodicJ s (star f)) := by
        rw [u.regularDistOfLp_toLp, smoothPeriodicJ_star]
    _ = u.toDist (star f) := by
        rw [← periodicJ_apply_eq_apply_smoothPeriodicJ, periodicJ_periodicJ_apply,
          add_neg_cancel, periodicJ_zero_apply]

/-- **Proposition `dual_scalar_product_representation` (`-s` form, part 1)**: for `u ∈ H^s_p(𝕋ⁿ)`
and `f ∈ 𝓓(𝕋ⁿ)`, `⟨u ; 𝐟⟩_{-s,π} = u(conj f)`. -/
theorem dualPairing_right_neg_ofSmooth (s : ℝ) {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    (u : PeriodicBesselSpace n s p) (f : SmoothTorus n) :
    dualPairing (-s) (PeriodicBesselSpace.castOrder (neg_neg s).symm p u) (ofSmooth (-s) p' f) =
      u.toDist (star f) := by
  rw [dualPairing_right_ofSmooth (-s), PeriodicBesselSpace.toDist_castOrder]

/-- **Proposition `dual_scalar_product_representation` (left smooth argument, proved identity)**:
for `u ∈ H^s_p(𝕋ⁿ)` and `f ∈ 𝓓(𝕋ⁿ)`, `⟨𝐟 ; u⟩_{s,π} = conj (u(conj f))`. -/
theorem dualPairing_left_ofSmooth (s : ℝ) {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    (u : PeriodicBesselSpace n s p) (f : SmoothTorus n) :
    dualPairing s (ofSmooth (-s) p' f) u = conj (u.toDist (star f)) := by
  have h := dualPairing_conj_symm s (ofSmooth (-s) p' f) u
  rw [dualPairing_right_neg_ofSmooth s u f] at h
  have h' := congrArg conj h
  simpa using h'.symm

/-- **Remark `dual_DSP_estimate` (inequality `eq_DSP_estimate`)**: for `u ∈ H^{-s}_{p'}(𝕋ⁿ)` and
`f ∈ 𝓓(𝕋ⁿ)`, `‖u(f)‖ ≤ ‖u‖_{H^{-s}_{p'}(𝕋ⁿ)} · ‖𝐟‖_{H^s_p(𝕋ⁿ)}`. -/
theorem norm_apply_le_norm_hsp (s : ℝ) {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [p.HolderConjugate p'] (u : PeriodicBesselSpace n (-s) p') (f : SmoothTorus n) :
    ‖u.toDist f‖ ≤ ‖u‖ * ‖ofSmooth s p f‖ := by
  have hpair : u.toDist f = dualPairing s u (ofSmooth s p (star f)) := by
    rw [dualPairing_right_ofSmooth, star_star]
  rw [hpair, ← norm_ofSmooth_star s p f]
  exact norm_dualPairing_le s u (ofSmooth s p (star f))

/-- **Remark `dual_DSP_estimate` (weak-* continuity)**: norm convergence in `H^s_p(𝕋ⁿ)` implies
weak-* convergence in `𝓓'(𝕋ⁿ)`. -/
theorem tendsto_toDist_of_tendsto_hsp {ι : Type*} {l : Filter ι} (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : ι → PeriodicBesselSpace n s p} {u₀ : PeriodicBesselSpace n s p}
    (h : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun i ↦ (u i).toDist) l (𝓝 u₀.toDist) := by
  set p' : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  have : p.HolderConjugate p' := ENNReal.HolderConjugate.inv_one_sub_inv' Fact.out
  have : p'.HolderConjugate p := inferInstance
  have : Fact (1 ≤ p') := ⟨ENNReal.HolderConjugate.one_le p' p⟩
  rw [tendsto_periodicDist_iff]; intro f
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun i ↦ ‖u i - u₀‖ * ‖ofSmooth (-s) p' f‖)
    (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) ?_
  · have hsub : (u i).toDist f - u₀.toDist f =
        (PeriodicBesselSpace.castOrder (neg_neg s).symm p (u i - u₀)).toDist f := rfl
    rw [hsub]
    calc ‖(PeriodicBesselSpace.castOrder (neg_neg s).symm p (u i - u₀)).toDist f‖
        ≤ ‖PeriodicBesselSpace.castOrder (neg_neg s).symm p (u i - u₀)‖ *
            ‖ofSmooth (-s) p' f‖ := norm_apply_le_norm_hsp (-s) _ f
      _ = ‖u i - u₀‖ * ‖ofSmooth (-s) p' f‖ := by
          rw [LinearIsometryEquiv.norm_map]
  · simpa using (tendsto_iff_norm_sub_tendsto_zero.1 h).mul_const ‖ofSmooth (-s) p' f‖

/-- **Proposition `dual_inverse_estimate`**: for `1 < p < ∞`, conjugate exponent `p'`, `C ≥ 0`,
and `u ∈ 𝓓'(𝕋ⁿ)`, if `‖u(f)‖ ≤ C · ‖𝐟‖_{H^s_p(𝕋ⁿ)}` for all `f ∈ 𝓓(𝕋ⁿ)`, then
`u ∈ H^{-s}_{p'}(𝕋ⁿ)` with `‖u‖_{H^{-s}_{p'}(𝕋ⁿ)} ≤ C`. -/
theorem exists_memHsp_norm_le_of_forall_norm_le (s : ℝ) {p p' : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ p')] [hp_conj : p.HolderConjugate p'] (hp : 1 < p) (hp_top : p ≠ ∞)
    (u : PeriodicDist n) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ f : SmoothTorus n, ‖u f‖ ≤ C * ‖ofSmooth s p f‖) :
    ∃ hu : MemHsp (-s) p' u, ‖PeriodicBesselSpace.ofMem hu‖ ≤ C := by
  have : p'.HolderConjugate p := hp_conj.symm
  have hdense := denseRange_ofSmooth (n := n) s hp_top
  let Λ : StrongDual ℂ (PeriodicBesselSpace n s p) :=
    u.toLinearMap.extendOfNorm (ofSmooth s p)
  have hΛ_eq (f : SmoothTorus n) : Λ (ofSmooth s p f) = u f :=
    u.toLinearMap.extendOfNorm_eq hdense ⟨C, hbound⟩ f
  have hΛ_norm : ‖Λ‖ ≤ C := u.toLinearMap.opNorm_extendOfNorm_le hdense hC hbound
  let eLp := PeriodicBesselSpace.toLpEquiv (n := n) s p
  let Λ₀ : StrongDual ℂ (Lp ℂ p (torusMeasure n)) :=
    Λ.comp eLp.symm.toLinearIsometry.toContinuousLinearMap
  have hΛ₀_norm : ‖Λ₀‖ ≤ C := by
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦ ?_
    calc ‖Λ₀ f‖ = ‖Λ (eLp.symm f)‖ := rfl
      _ ≤ ‖Λ‖ * ‖eLp.symm f‖ := Λ.le_opNorm _
      _ = ‖Λ‖ * ‖f‖ := by rw [eLp.symm.norm_map]
      _ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_right hΛ_norm (norm_nonneg f)
  let g : Lp ℂ p' (torusMeasure n) :=
    (Lp.dualEquiv ℂ (torusMeasure n) p' p hp hp_top).symm Λ₀
  have hg_norm : ‖g‖ ≤ C := by
    simpa only [g, LinearIsometryEquiv.norm_map] using hΛ₀_norm
  have hg_eq : periodicJ (-s) u = regularDistOfLp g := by
    have hpre : u = periodicJ s (regularDistOfLp g) := by
      ext f
      rw [periodicJ_apply_eq_apply_smoothPeriodicJ, regularDistOfLp_apply]
      have h1 : ∫ z, (g : Torus n → ℂ) z * (smoothPeriodicJ s f) z ∂(torusMeasure n) =
          ∫ z, (g : Torus n → ℂ) z * ((smoothPeriodicJ s f).toLp p : Torus n → ℂ) z
            ∂(torusMeasure n) :=
        integral_congr_ae (((smoothPeriodicJ s f).coeFn_toLp p).mono fun z hz ↦
          congrArg ((g : Torus n → ℂ) z * ·) hz.symm)
      rw [h1, Lp.integral_dualEquiv_symm_mul hp hp_top Λ₀ ((smoothPeriodicJ s f).toLp p)]
      change u f = Λ (eLp.symm ((smoothPeriodicJ s f).toLp p))
      rw [← toLp_ofSmooth s p f, ← PeriodicBesselSpace.toLpEquiv_apply (ofSmooth s p f),
        eLp.symm_apply_apply, hΛ_eq f]
    rw [hpre, periodicJ_periodicJ_apply, neg_add_cancel, periodicJ_zero_apply]
  have hu : MemHsp (-s) p' u := memHsp_iff.2 (memH0p_iff.2 ⟨g, hg_eq.symm⟩)
  refine ⟨hu, ?_⟩
  rw [PeriodicBesselSpace.norm_eq_norm_toLp]
  have htoLp : (PeriodicBesselSpace.ofMem hu).toLp = g := by
    rw [PeriodicBesselSpace.toLp_eq_iff, PeriodicBesselSpace.toDist_ofMem, hg_eq]
  rw [htoLp]; exact hg_norm

/-! ### Section 6: Theorem `duality_theorem` -/

private def conjDualFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Λ : E →L[ℂ] ℂ) : E →SL[starRingEnd ℂ] ℂ where
  toFun x := conj (Λ x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' c x := by rw [map_smul, smul_eq_mul, map_mul, smul_eq_mul]
  cont := Complex.continuous_conj.comp Λ.continuous

private def conjDualInvFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w : E →SL[starRingEnd ℂ] ℂ) : E →L[ℂ] ℂ where
  toFun x := conj (w x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' c x := by
    rw [map_smulₛₗ, smul_eq_mul, map_mul, starRingEnd_self_apply, RingHom.id_apply, smul_eq_mul]
  cont := Complex.continuous_conj.comp w.continuous

private def conjDualEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    (E →L[ℂ] ℂ) ≃ₗᵢ⋆[ℂ] (E →SL[starRingEnd ℂ] ℂ) where
  toFun := conjDualFun
  invFun := conjDualInvFun
  left_inv Λ := by ext x; change conj (conj (Λ x)) = Λ x; exact starRingEnd_self_apply _
  right_inv w := by ext x; change conj (conj (w x)) = w x; exact starRingEnd_self_apply _
  map_add' Λ₁ Λ₂ := by
    ext x; change conj (Λ₁ x + Λ₂ x) = conj (Λ₁ x) + conj (Λ₂ x); exact map_add _ _ _
  map_smul' c Λ := by
    ext x; change conj (c * Λ x) = conj c * conj (Λ x); exact map_mul _ _ _
  norm_map' Λ := by
    change ‖conjDualFun Λ‖ = ‖Λ‖
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Λ) fun x ↦ ?_
      change ‖conj (Λ x)‖ ≤ ‖Λ‖ * ‖x‖
      rw [Complex.norm_conj]; exact Λ.le_opNorm x
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (conjDualFun Λ)) fun x ↦ ?_
      have h : ‖conjDualFun Λ x‖ ≤ ‖conjDualFun Λ‖ * ‖x‖ := (conjDualFun Λ).le_opNorm x
      simpa only [conjDualFun, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        Complex.norm_conj] using h

private def lpConjEquiv (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (torusMeasure n) ≃ₗᵢ⋆[ℂ] Lp ℂ p (torusMeasure n) where
  toFun g := Complex.conjCLE.toContinuousLinearMap.compLp g
  invFun g := Complex.conjCLE.toContinuousLinearMap.compLp g
  left_inv g := Lp.ext <| by
    filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp
        (Complex.conjCLE.toContinuousLinearMap.compLp g),
      Complex.conjCLE.toContinuousLinearMap.coeFn_compLp g] with z h1 h2
    rw [h1, h2]
    change conj (conj ((g : Torus n → ℂ) z)) = (g : Torus n → ℂ) z
    exact starRingEnd_self_apply _
  right_inv g := Lp.ext <| by
    filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp
        (Complex.conjCLE.toContinuousLinearMap.compLp g),
      Complex.conjCLE.toContinuousLinearMap.coeFn_compLp g] with z h1 h2
    rw [h1, h2]
    change conj (conj ((g : Torus n → ℂ) z)) = (g : Torus n → ℂ) z
    exact starRingEnd_self_apply _
  map_add' g₁ g₂ := Lp.ext <| by
    filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (g₁ + g₂),
      Lp.coeFn_add g₁ g₂, Lp.coeFn_add (Complex.conjCLE.toContinuousLinearMap.compLp g₁)
        (Complex.conjCLE.toContinuousLinearMap.compLp g₂),
      Complex.conjCLE.toContinuousLinearMap.coeFn_compLp g₁,
      Complex.conjCLE.toContinuousLinearMap.coeFn_compLp g₂] with z h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, Pi.add_apply, h4, h5]
    exact map_add (starRingEnd ℂ) _ _
  map_smul' c g := Lp.ext <| by
    filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (c • g),
      Lp.coeFn_smul c g, Lp.coeFn_smul (conj c) (Complex.conjCLE.toContinuousLinearMap.compLp g),
      Complex.conjCLE.toContinuousLinearMap.coeFn_compLp g] with z h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4]
    exact map_mul (starRingEnd ℂ) _ _
  norm_map' g := by
    change ‖Complex.conjCLE.toContinuousLinearMap.compLp g‖ = ‖g‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_eNorm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable g) ?_
    filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp g] with z hz
    rw [hz, ← ofReal_norm, ← ofReal_norm]
    exact congrArg ENNReal.ofReal (Complex.norm_conj _)

private def pullDualEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) :
    StrongDual ℂ F ≃ₗᵢ[ℂ] StrongDual ℂ E where
  toFun Λ := Λ.comp e.toLinearIsometry.toContinuousLinearMap
  invFun Λ := Λ.comp e.symm.toLinearIsometry.toContinuousLinearMap
  left_inv Λ := by ext x; simp
  right_inv Λ := by ext x; simp
  map_add' Λ₁ Λ₂ := by ext x; simp
  map_smul' c Λ := by ext x; simp
  norm_map' Λ := by
    change ‖Λ.comp e.toLinearIsometry.toContinuousLinearMap‖ = ‖Λ‖
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Λ) fun x ↦ ?_
      calc ‖Λ (e x)‖ ≤ ‖Λ‖ * ‖e x‖ := Λ.le_opNorm _
        _ = ‖Λ‖ * ‖x‖ := by rw [e.norm_map]
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
      have h := (Λ.comp e.toLinearIsometry.toContinuousLinearMap).le_opNorm (e.symm y)
      simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, e.apply_symm_apply, e.symm.norm_map] using h

/-- **Theorem `duality_theorem`**: for `s ∈ ℝ` and Hölder conjugate exponents `1 < p, p' < ∞`,
the duality pairing `v ↦ ⟨v ; ·⟩_{s,π}` defines a `ℂ`-linear isometric isomorphism from
`H^{-s}_{p'}(𝕋ⁿ)` onto the continuous antilinear dual `(H^s_p(𝕋ⁿ))^{\overline{*}}`.
Its inverse `dualityEquiv.symm` is the isomorphism `F : (H^s_p(𝕋ⁿ))^{\overline{*}} ≃ₗᵢ[ℂ]
H^{-s}_{p'}(𝕋ⁿ)` satisfying `w(u) = ⟨F(w) ; u⟩_{s,π}` for all `u ∈ H^s_p(𝕋ⁿ)`. -/
def dualityEquiv (s : ℝ) {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [hp_conj : p.HolderConjugate p'] (hp : 1 < p) (hp_top : p ≠ ∞) :
    PeriodicBesselSpace n (-s) p' ≃ₗᵢ[ℂ] (PeriodicBesselSpace n s p →SL[starRingEnd ℂ] ℂ) :=
  have : p'.HolderConjugate p := hp_conj.symm
  let e1 : PeriodicBesselSpace n (-s) p' ≃ₗᵢ⋆[ℂ] Lp ℂ p' (torusMeasure n) :=
    (PeriodicBesselSpace.toLpEquiv (-s) p').trans (lpConjEquiv n p')
  let e2 : Lp ℂ p' (torusMeasure n) ≃ₗᵢ[ℂ] StrongDual ℂ (Lp ℂ p (torusMeasure n)) :=
    Lp.dualEquiv ℂ (torusMeasure n) p' p hp hp_top
  let e3 : StrongDual ℂ (Lp ℂ p (torusMeasure n)) ≃ₗᵢ[ℂ]
      StrongDual ℂ (PeriodicBesselSpace n s p) :=
    pullDualEquiv (PeriodicBesselSpace.toLpEquiv s p)
  let e4 : StrongDual ℂ (PeriodicBesselSpace n s p) ≃ₗᵢ⋆[ℂ]
      (PeriodicBesselSpace n s p →SL[starRingEnd ℂ] ℂ) :=
    conjDualEquiv (PeriodicBesselSpace n s p)
  ((e1.trans e2).trans e3).trans e4

/-- Evaluation formula for `dualityEquiv`: `dualityEquiv s hp hp_top v u = ⟨v ; u⟩_{s,π}`. -/
@[simp] theorem dualityEquiv_apply (s : ℝ) {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [hp_conj : p.HolderConjugate p'] (hp : 1 < p) (hp_top : p ≠ ∞)
    (v : PeriodicBesselSpace n (-s) p') (u : PeriodicBesselSpace n s p) :
    dualityEquiv s hp hp_top v u = dualPairing s v u := by
  have : p'.HolderConjugate p := hp_conj.symm
  change conj ((Lp.dualEquiv ℂ (torusMeasure n) p' p hp hp_top
    (Complex.conjCLE.toContinuousLinearMap.compLp v.toLp)) u.toLp) = dualPairing s v u
  rw [Lp.dualEquiv_apply, ← integral_conj, dualPairing_def]
  refine integral_congr_ae ?_
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp v.toLp] with z hz
  rw [hz]
  change conj (conj ((v.toLp : Torus n → ℂ) z) * (u.toLp : Torus n → ℂ) z) =
    (v.toLp : Torus n → ℂ) z * conj ((u.toLp : Torus n → ℂ) z)
  rw [map_mul, starRingEnd_self_apply]

/-- Inverse representation formula of Theorem `duality_theorem`:
`w u = ⟨(dualityEquiv s hp hp_top).symm w ; u⟩_{s,π}` for every `w ∈ (H^s_p(𝕋ⁿ))^{\overline{*}}`
and `u ∈ H^s_p(𝕋ⁿ)`. -/
@[simp] theorem dualityEquiv_symm_repr (s : ℝ) {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [p.HolderConjugate p'] (hp : 1 < p) (hp_top : p ≠ ∞)
    (w : PeriodicBesselSpace n s p →SL[starRingEnd ℂ] ℂ) (u : PeriodicBesselSpace n s p) :
    dualPairing s ((dualityEquiv s (p' := p') hp hp_top).symm w) u = w u := by
  rw [← dualityEquiv_apply s hp hp_top, LinearIsometryEquiv.apply_symm_apply]

/-! ### Section 7: Theorem `periodic_embedding_theorem` -/

private theorem equivUnitAddTorusSmooth_coe (f : SmoothTorus n) :
    (equivUnitAddTorusSmooth n f : UnitAddTorus (Fin n) → ℂ) =
      f ∘ (torusEquivUnitAddTorus n).symm :=
  funext (equivUnitAddTorusSmooth_apply f)

private theorem equivUnitAddTorusSmooth_smoothPeriodicJ (s : ℝ) (f : SmoothTorus n) :
    equivUnitAddTorusSmooth n (smoothPeriodicJ s f) =
      UnitAddTorus.besselPotentialSmooth n s (equivUnitAddTorusSmooth n f) := by
  apply Subtype.ext
  refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
    (equivUnitAddTorusSmooth n (smoothPeriodicJ s f)).2
    (UnitAddTorus.besselPotentialSmooth n s (equivUnitAddTorusSmooth n f)).2 fun k ↦ ?_
  have hpi : (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (by positivity) _).ne'
  apply mul_left_cancel₀ hpi
  have h1 : (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
      UnitAddTorus.mFourierCoeff
        (equivUnitAddTorusSmooth n (smoothPeriodicJ s f) : UnitAddTorus (Fin n) → ℂ) k =
      fourierCoeff (smoothPeriodicJ s f) k := by
    rw [equivUnitAddTorusSmooth_coe]
    exact (fourierCoeff_eq_unitAddTorus (smoothPeriodicJ s f) k).symm
  have h2 : (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
      UnitAddTorus.mFourierCoeff
        (equivUnitAddTorusSmooth n f : UnitAddTorus (Fin n) → ℂ) k =
      fourierCoeff f k := by
    rw [equivUnitAddTorusSmooth_coe]
    exact (fourierCoeff_eq_unitAddTorus f k).symm
  rw [h1, UnitAddTorus.mFourierCoeff_besselPotentialSmooth, ← mul_assoc,
    mul_comm (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ), mul_assoc, h2,
    fourierCoeff_smoothPeriodicJ, UnitAddTorus.besselFreqSq_def, freqNormSq_def]

private theorem eLpNorm_smoothPeriodicJ_eq_unitAddTorus (s : ℝ) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (f : SmoothTorus n) :
    eLpNorm (smoothPeriodicJ s f) p (torusMeasure n) =
      ENNReal.ofReal ((2 * Real.pi) ^ ((n : ℝ) / p.toReal)) *
        eLpNorm (UnitAddTorus.besselPotentialSmooth n s (equivUnitAddTorusSmooth n f) :
          UnitAddTorus (Fin n) → ℂ) p volume := by
  have hbridge : (UnitAddTorus.besselPotentialSmooth n s (equivUnitAddTorusSmooth n f) :
      UnitAddTorus (Fin n) → ℂ) = smoothPeriodicJ s f ∘ (torusEquivUnitAddTorus n).symm := by
    rw [← equivUnitAddTorusSmooth_smoothPeriodicJ s f, equivUnitAddTorusSmooth_coe]
  rw [hbridge, torusMeasure_def,
    (torusEquivUnitAddTorus n).symm.measurableEmbedding.eLpNorm_map_measure,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top hp0 hp_top, smul_eq_mul]
  congr 1
  rw [ENNReal.ofReal_rpow_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi) ^ n)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    one_div, ENNReal.toReal_inv, div_eq_mul_inv]

/-- Smooth-function a priori estimate underlying Theorem `periodic_embedding_theorem`. -/
private theorem exists_norm_ofSmooth_le_of_embedding {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞) {s t : ℝ}
    (h : (p ≤ q ∧ t - (n : ℝ) / q.toReal ≤ s - (n : ℝ) / p.toReal) ∨ (q ≤ p ∧ t ≤ s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SmoothTorus n, ‖ofSmooth t q f‖ ≤ C * ‖ofSmooth s p f‖ := by
  obtain ⟨C₀, hC₀⟩ := UnitAddTorus.exists_eLpNorm_besselPotentialSmooth_le_of_embedding n
    hp hp_top hq hq_top h
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  let α : ℝ := (2 * Real.pi) ^ ((n : ℝ) / q.toReal)
  let β : ℝ := (2 * Real.pi) ^ ((n : ℝ) / p.toReal)
  have hα : 0 < α := Real.rpow_pos_of_pos (by positivity) _
  have hβ : 0 < β := Real.rpow_pos_of_pos (by positivity) _
  let C : ℝ := α * (C₀ : ℝ) * β⁻¹ + 1
  refine ⟨C, by positivity, fun f ↦ ?_⟩
  rw [norm_ofSmooth_eq, norm_ofSmooth_eq,
    eLpNorm_smoothPeriodicJ_eq_unitAddTorus t hq0 hq_top f,
    eLpNorm_smoothPeriodicJ_eq_unitAddTorus s hp0 hp_top f,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hα.le, ENNReal.toReal_ofReal hβ.le]
  have hfin_s : eLpNorm (UnitAddTorus.besselPotentialSmooth n s (equivUnitAddTorusSmooth n f) :
      UnitAddTorus (Fin n) → ℂ) p volume < ⊤ :=
    ((TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
      (UnitAddTorus.besselPotentialSmooth n s (equivUnitAddTorusSmooth n f)).2
      ).memLp_of_hasCompactSupport (.of_compactSpace _)).eLpNorm_lt_top
  have hC₀_real : (eLpNorm (UnitAddTorus.besselPotentialSmooth n t (equivUnitAddTorusSmooth n f) :
        UnitAddTorus (Fin n) → ℂ) q volume).toReal ≤
      (C₀ : ℝ) * (eLpNorm (UnitAddTorus.besselPotentialSmooth n s (equivUnitAddTorusSmooth n f) :
        UnitAddTorus (Fin n) → ℂ) p volume).toReal := by
    simpa [ENNReal.toReal_mul] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin_s.ne)
        (hC₀ (equivUnitAddTorusSmooth n f))
  set A := (eLpNorm (UnitAddTorus.besselPotentialSmooth n s (equivUnitAddTorusSmooth n f) :
      UnitAddTorus (Fin n) → ℂ) p volume).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  calc α * (eLpNorm (UnitAddTorus.besselPotentialSmooth n t (equivUnitAddTorusSmooth n f) :
        UnitAddTorus (Fin n) → ℂ) q volume).toReal
      ≤ α * ((C₀ : ℝ) * A) := mul_le_mul_of_nonneg_left hC₀_real hα.le
    _ = (α * (C₀ : ℝ) * β⁻¹) * (β * A) := by field_simp [hβ.ne']
    _ ≤ C * (β * A) := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (by positivity)

/-- **Theorem `periodic_embedding_theorem` (continuous embedding operator)**: for `1 < p, q < ∞`
and `s, t ∈ ℝ` satisfying either `p ≤ q` with `t - n / q ≤ s - n / p`, or `q ≤ p` with `t ≤ s`,
there is a continuous `ℂ`-linear embedding `H^s_p(𝕋ⁿ) →L[ℂ] H^t_q(𝕋ⁿ)` preserving the underlying
periodic distribution. -/
def periodicEmbeddingCLM {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞) {s t : ℝ}
    (h : (p ≤ q ∧ t - (n : ℝ) / q.toReal ≤ s - (n : ℝ) / p.toReal) ∨ (q ≤ p ∧ t ≤ s)) :
    PeriodicBesselSpace n s p →L[ℂ] PeriodicBesselSpace n t q :=
  let hbdd : ∃ C : ℝ, ∀ f : SmoothTorus n, ‖ofSmooth t q f‖ ≤ C * ‖ofSmooth s p f‖ :=
    let ⟨C, _, hC⟩ := exists_norm_ofSmooth_le_of_embedding (n := n) hp hp_top hq hq_top h
    ⟨C, hC⟩
  let g0 : LinearMap.range (ofSmooth (n := n) s p) →L[ℂ] PeriodicBesselSpace n t q :=
    (((LinearMap.ker (ofSmooth (n := n) s p)).liftQ (ofSmooth t q) (by
      obtain ⟨C, hC⟩ := hbdd
      intro f hf
      have hf' := hC f
      rw [hf, norm_zero, mul_zero] at hf'
      exact norm_le_zero_iff.1 hf')).comp
      (ofSmooth (n := n) s p).quotKerEquivRange.symm.toLinearMap).mkContinuousOfExistsBound <| by
        obtain ⟨C, hC⟩ := hbdd
        refine ⟨C, fun ⟨x, f, hf⟩ ↦ ?_⟩
        simpa [← hf] using hC f
  g0.extend (LinearMap.range (ofSmooth (n := n) s p)).subtypeL

/-- On smooth functions `f ∈ 𝓓(𝕋ⁿ)`, `periodicEmbeddingCLM` maps `ofSmooth s p f` to
`ofSmooth t q f`. -/
@[simp] theorem periodicEmbeddingCLM_ofSmooth {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞) {s t : ℝ}
    (h : (p ≤ q ∧ t - (n : ℝ) / q.toReal ≤ s - (n : ℝ) / p.toReal) ∨ (q ≤ p ∧ t ≤ s))
    (f : SmoothTorus n) :
    periodicEmbeddingCLM hp hp_top hq hq_top h (ofSmooth s p f) = ofSmooth t q f := by
  have hdense : DenseRange (LinearMap.range (ofSmooth (n := n) s p)).subtypeL := by
    have h := denseRange_ofSmooth (n := n) s hp_top
    rw [DenseRange] at h ⊢
    convert h using 1
    ext x
    simp [Set.mem_range]
  have hsub : ofSmooth s p f = (LinearMap.range (ofSmooth (n := n) s p)).subtypeL
      ⟨ofSmooth s p f, LinearMap.mem_range_self _ f⟩ := rfl
  rw [hsub, periodicEmbeddingCLM,
    ContinuousLinearMap.extend_eq _ hdense isUniformEmbedding_subtype_val.isUniformInducing]
  simp

/-- `periodicEmbeddingCLM` preserves the underlying periodic distribution in `𝓓'(𝕋ⁿ)`. -/
@[simp] theorem toDist_periodicEmbeddingCLM {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞) {s t : ℝ}
    (h : (p ≤ q ∧ t - (n : ℝ) / q.toReal ≤ s - (n : ℝ) / p.toReal) ∨ (q ≤ p ∧ t ≤ s))
    (u : PeriodicBesselSpace n s p) :
    (periodicEmbeddingCLM hp hp_top hq hq_top h u).toDist = u.toDist := by
  have hcont_left : Continuous (fun v : PeriodicBesselSpace n s p ↦
      (periodicEmbeddingCLM hp hp_top hq hq_top h v).toDist) := by
    rw [continuous_iff_continuousAt]; intro v
    exact tendsto_toDist_of_tendsto_hsp t
      ((periodicEmbeddingCLM hp hp_top hq hq_top h).continuous.tendsto v)
  have hcont_right : Continuous (fun v : PeriodicBesselSpace n s p ↦ v.toDist) := by
    rw [continuous_iff_continuousAt]; intro v
    exact tendsto_toDist_of_tendsto_hsp s tendsto_id
  have heq : (fun v : PeriodicBesselSpace n s p ↦
        (periodicEmbeddingCLM hp hp_top hq hq_top h v).toDist) =
      fun v ↦ v.toDist :=
    (denseRange_ofSmooth (n := n) s hp_top).equalizer hcont_left hcont_right <| funext fun f ↦ by
      simp [periodicEmbeddingCLM_ofSmooth]
  exact congrFun heq u

/-- **Theorem `periodic_embedding_theorem` (membership and norm bound form)**: under
`1 < p, q < ∞` and either `p ≤ q, t - n / q ≤ s - n / p` or `q ≤ p, t ≤ s`, there exists `C > 0`
such that every `u ∈ H^s_p(𝕋ⁿ)` belongs to `H^t_q(𝕋ⁿ)` with `‖u‖_{H^t_q} ≤ C · ‖u‖_{H^s_p}`. -/
theorem periodic_embedding_mem {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞) {s t : ℝ}
    (h : (p ≤ q ∧ t - (n : ℝ) / q.toReal ≤ s - (n : ℝ) / p.toReal) ∨ (q ≤ p ∧ t ≤ s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : PeriodicBesselSpace n s p,
      ∃ hu : MemHsp t q u.toDist, ‖PeriodicBesselSpace.ofMem hu‖ ≤ C * ‖u‖ := by
  let T := periodicEmbeddingCLM (n := n) hp hp_top hq hq_top h
  refine ⟨‖T‖ + 1, add_pos_of_nonneg_of_pos (norm_nonneg T) one_pos, fun u ↦ ?_⟩
  have hu : MemHsp t q u.toDist := by
    rw [← toDist_periodicEmbeddingCLM hp hp_top hq hq_top h u]; exact (T u).mem_hsp
  refine ⟨hu, ?_⟩
  have heq : PeriodicBesselSpace.ofMem hu = T u :=
    PeriodicBesselSpace.ext (toDist_periodicEmbeddingCLM hp hp_top hq hq_top h u).symm
  rw [heq]
  calc ‖T u‖ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
    _ ≤ (‖T‖ + 1) * ‖u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u)

end Papers.arxiv_2212_05681
