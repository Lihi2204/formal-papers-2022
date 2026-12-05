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

public import Papers.arxiv_2212_05681.BesselSpaces

import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Periodic Multiplier Spaces, Duality Symmetry, and Source Discrepancy Witnesses

Formalizes the foundational multiplier-space theory of Section 6 of `arXiv:2212.05681v1`
(Alexei A. Belyaev and Andrei A. Shkalikov), the reverse embedding
`M_π[H^s_p(𝕋ⁿ) → H^t_q(𝕋ⁿ)] ↪ H^t_q(𝕋ⁿ)` via the constant function `1`, and compiling
counterexamples for three compiled-source discrepancies in `arXiv:2212.05681v1`:

- Definition `localized_space_def`: localized spaces `MemHspLoc` (`H^s_{p,loc}(𝕋ⁿ)`).
- Definition `multipliers_def`, multiplier norm `multiplierNorm`, normed space
  `MultiplierSpace n s t p q` (`M_π[H^s_p(𝕋ⁿ) → H^t_q(𝕋ⁿ)]`), and the generalized multiplication
  operator `mulOpCLM` (`M_u : H^s_p(𝕋ⁿ) →L[ℂ] H^t_q(𝕋ⁿ)`) with `‖M_u‖ = ‖u‖`.
- Theorem `multipliers_indices_symmetry`: isometric identification
  `M_π[H^s_p(𝕋ⁿ) → H^t_q(𝕋ⁿ)] ≃ₗᵢ[ℂ] M_π[H^{-t}_{q'}(𝕋ⁿ) → H^{-s}_{p'}(𝕋ⁿ)]`
  (`isMultiplier_dual_iff`, `multiplierSymmetryEquiv`).
- Reverse embedding `M_π[H^s_p(𝕋ⁿ) → H^t_q(𝕋ⁿ)] ↪ H^t_q(𝕋ⁿ)` (`norm_hsp_le_of_isMultiplier`,
  `norm_hsp_le_two_pi_rpow_of_isMultiplier`, `toPeriodicBesselSpaceCLM`).
- Compiled-source discrepancy counterexamples on genuine carriers for Proposition
  `periodic_distribution_Fourier_coefficients`, Proposition `dual_scalar_product_representation`,
  Lemma `action_of_distribution_on_function`, and Remark
  `Fourier_coefficients_inverse_fast_convergence`.
-/

public section
noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped Real ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2212_05681

variable {n : ℕ}

/-! ### Section 1: Localized periodic Bessel potential spaces `H^s_{p,loc}(𝕋ⁿ)` -/

/-- **Definition `localized_space_def`**: a periodic distribution `u ∈ 𝓓'(𝕋ⁿ)` belongs to
`H^s_{p,loc}(𝕋ⁿ)` if `f · u ∈ H^s_p(𝕋ⁿ)` for every smooth function `f ∈ 𝓓(𝕋ⁿ)`. -/
def MemHspLoc (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : PeriodicDist n) : Prop :=
  ∀ f : SmoothTorus n, MemHsp s p (smulSmooth f u)

/-- Definitional characterization of `MemHspLoc`. -/
theorem memHspLoc_def (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : PeriodicDist n) :
    MemHspLoc s p u = ∀ f : SmoothTorus n, MemHsp s p (smulSmooth f u) := (rfl)

/-- Equivalence form of the definition of `MemHspLoc`. -/
theorem memHspLoc_iff {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : PeriodicDist n} :
    MemHspLoc s p u ↔ ∀ f : SmoothTorus n, MemHsp s p (smulSmooth f u) := Iff.rfl

/-- Applying a `MemHspLoc` witness to a smooth test function `f ∈ 𝓓(𝕋ⁿ)`. -/
theorem MemHspLoc.apply {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : PeriodicDist n}
    (hu : MemHspLoc s p u) (f : SmoothTorus n) : MemHsp s p (smulSmooth f u) := hu f

/-- Every distribution in `H^s_{p,loc}(𝕋ⁿ)` belongs to `H^s_p(𝕋ⁿ)` (taking `f = 1`). -/
theorem memHsp_of_memHspLoc {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : PeriodicDist n}
    (hu : MemHspLoc s p u) : MemHsp s p u := by
  simpa only [smulSmooth_one] using hu.apply 1

/-- Zero belongs to `H^s_{p,loc}(𝕋ⁿ)`. -/
@[simp] theorem memHspLoc_zero (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MemHspLoc s p (0 : PeriodicDist n) := fun f ↦ by
  rw [smulSmooth_zero_right]; exact memHsp_zero s p

/-- `H^s_{p,loc}(𝕋ⁿ)` is closed under addition. -/
theorem memHspLoc_add {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u v : PeriodicDist n}
    (hu : MemHspLoc s p u) (hv : MemHspLoc s p v) : MemHspLoc s p (u + v) := fun f ↦ by
  rw [smulSmooth_add_right]; exact memHsp_add (hu.apply f) (hv.apply f)

/-- `H^s_{p,loc}(𝕋ⁿ)` is closed under complex scalar multiplication. -/
theorem memHspLoc_smul {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℂ) {u : PeriodicDist n}
    (hu : MemHspLoc s p u) : MemHspLoc s p (c • u) := fun f ↦ by
  rw [smulSmooth_smul_right]; exact memHsp_smul c (hu.apply f)

/-- `H^s_{p,loc}(𝕋ⁿ)` is closed under negation. -/
theorem memHspLoc_neg {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : PeriodicDist n}
    (hu : MemHspLoc s p u) : MemHspLoc s p (-u) := by
  rw [← neg_one_smul ℂ u]; exact memHspLoc_smul (-1) hu

/-- `H^s_{p,loc}(𝕋ⁿ)` is closed under subtraction. -/
theorem memHspLoc_sub {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u v : PeriodicDist n}
    (hu : MemHspLoc s p u) (hv : MemHspLoc s p v) : MemHspLoc s p (u - v) := by
  rw [sub_eq_add_neg]; exact memHspLoc_add hu (memHspLoc_neg hv)

/-! ### Section 2: Multiplier spaces `M_π[H^s_p(𝕋ⁿ) → H^t_q(𝕋ⁿ)]` and their norm -/

/-- **Definition `multipliers_def`**: a periodic distribution `u ∈ 𝓓'(𝕋ⁿ)` is a multiplier from
`H^s_p(𝕋ⁿ)` to `H^t_q(𝕋ⁿ)` if `u ∈ H^t_{q,loc}(𝕋ⁿ)` and there exists `C ≥ 0` such that
`‖f · u‖_{H^t_q(𝕋ⁿ)} ≤ C · ‖𝐟‖_{H^s_p(𝕋ⁿ)}` for all `f ∈ 𝓓(𝕋ⁿ)`. -/
def IsMultiplier (s t : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : PeriodicDist n) : Prop :=
  ∃ hloc : MemHspLoc t q u, ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : SmoothTorus n, ‖PeriodicBesselSpace.ofMem (hloc.apply f)‖ ≤ C * ‖ofSmooth s p f‖

/-- Definitional characterization of `IsMultiplier`. -/
theorem isMultiplier_def (s t : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : PeriodicDist n) :
    IsMultiplier s t p q u =
      (∃ hloc : MemHspLoc t q u, ∃ C : ℝ, 0 ≤ C ∧
        ∀ f : SmoothTorus n, ‖PeriodicBesselSpace.ofMem (hloc.apply f)‖ ≤ C * ‖ofSmooth s p f‖) :=
  (rfl)

/-- Equivalence form of the definition of `IsMultiplier`. -/
theorem isMultiplier_iff {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {u : PeriodicDist n} :
    IsMultiplier s t p q u ↔
      ∃ hloc : MemHspLoc t q u, ∃ C : ℝ, 0 ≤ C ∧
        ∀ f : SmoothTorus n, ‖PeriodicBesselSpace.ofMem (hloc.apply f)‖ ≤ C * ‖ofSmooth s p f‖ :=
  Iff.rfl

/-- Every multiplier in `M_π[H^s_p(𝕋ⁿ) → H^t_q(𝕋ⁿ)]` belongs to `H^t_{q,loc}(𝕋ⁿ)`. -/
theorem IsMultiplier.memHspLoc {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {u : PeriodicDist n} (hu : IsMultiplier s t p q u) : MemHspLoc t q u := hu.1

/-- Every multiplier in `M_π[H^s_p(𝕋ⁿ) → H^t_q(𝕋ⁿ)]` belongs to `H^t_q(𝕋ⁿ)`. -/
theorem IsMultiplier.memHsp {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {u : PeriodicDist n} (hu : IsMultiplier s t p q u) : MemHsp t q u :=
  memHsp_of_memHspLoc hu.memHspLoc

/-- Zero is a multiplier from `H^s_p(𝕋ⁿ)` to `H^t_q(𝕋ⁿ)`. -/
@[simp] theorem isMultiplier_zero (s t : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    IsMultiplier s t p q (0 : PeriodicDist n) := by
  refine ⟨memHspLoc_zero t q, 0, le_rfl, fun f ↦ ?_⟩
  have h0 : PeriodicBesselSpace.ofMem ((memHspLoc_zero t q).apply f) =
      (0 : PeriodicBesselSpace n t q) := PeriodicBesselSpace.ext (by simp [smulSmooth_zero_right])
  rw [h0, norm_zero, zero_mul]

/-- The set of multipliers `M_π[H^s_p(𝕋ⁿ) → H^t_q(𝕋ⁿ)]` is closed under addition. -/
theorem isMultiplier_add {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {u v : PeriodicDist n} (hu : IsMultiplier s t p q u) (hv : IsMultiplier s t p q v) :
    IsMultiplier s t p q (u + v) := by
  obtain ⟨hu_loc, C₁, hC₁, hbd₁⟩ := hu
  obtain ⟨hv_loc, C₂, hC₂, hbd₂⟩ := hv
  refine ⟨memHspLoc_add hu_loc hv_loc, C₁ + C₂, add_nonneg hC₁ hC₂, fun f ↦ ?_⟩
  have heq : PeriodicBesselSpace.ofMem ((memHspLoc_add hu_loc hv_loc).apply f) =
      PeriodicBesselSpace.ofMem (hu_loc.apply f) + PeriodicBesselSpace.ofMem (hv_loc.apply f) :=
    PeriodicBesselSpace.ext (by simp [smulSmooth_add_right])
  rw [heq]
  calc ‖PeriodicBesselSpace.ofMem (hu_loc.apply f) + PeriodicBesselSpace.ofMem (hv_loc.apply f)‖
      ≤ ‖PeriodicBesselSpace.ofMem (hu_loc.apply f)‖ +
          ‖PeriodicBesselSpace.ofMem (hv_loc.apply f)‖ := norm_add_le _ _
    _ ≤ C₁ * ‖ofSmooth s p f‖ + C₂ * ‖ofSmooth s p f‖ := add_le_add (hbd₁ f) (hbd₂ f)
    _ = (C₁ + C₂) * ‖ofSmooth s p f‖ := (add_mul C₁ C₂ _).symm

/-- The set of multipliers `M_π[H^s_p(𝕋ⁿ) → H^t_q(𝕋ⁿ)]` is closed under scalar multiplication. -/
theorem isMultiplier_smul {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (c : ℂ)
    {u : PeriodicDist n} (hu : IsMultiplier s t p q u) : IsMultiplier s t p q (c • u) := by
  obtain ⟨hu_loc, C, hC, hbd⟩ := hu
  refine ⟨memHspLoc_smul c hu_loc, ‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun f ↦ ?_⟩
  have heq : PeriodicBesselSpace.ofMem ((memHspLoc_smul c hu_loc).apply f) =
      c • PeriodicBesselSpace.ofMem (hu_loc.apply f) :=
    PeriodicBesselSpace.ext (by simp [smulSmooth_smul_right])
  rw [heq, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbd f) (norm_nonneg c)

/-- The set of multipliers `M_π[H^s_p(𝕋ⁿ) → H^t_q(𝕋ⁿ)]` is closed under negation. -/
theorem isMultiplier_neg {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {u : PeriodicDist n} (hu : IsMultiplier s t p q u) : IsMultiplier s t p q (-u) := by
  rw [← neg_one_smul ℂ u]; exact isMultiplier_smul (-1) hu

/-- The set of multipliers `M_π[H^s_p(𝕋ⁿ) → H^t_q(𝕋ⁿ)]` is closed under subtraction. -/
theorem isMultiplier_sub {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {u v : PeriodicDist n} (hu : IsMultiplier s t p q u) (hv : IsMultiplier s t p q v) :
    IsMultiplier s t p q (u - v) := by
  rw [sub_eq_add_neg]; exact isMultiplier_add hu (isMultiplier_neg hv)

/-- The normed linear space `M_π[H^s_p(𝕋ⁿ) → H^t_q(𝕋ⁿ)]` of multipliers between periodic Bessel
potential spaces. -/
@[ext]
structure MultiplierSpace (n : ℕ) (s t : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] where
  /-- The underlying periodic distribution in `𝓓'(𝕋ⁿ)`. -/
  toDist : PeriodicDist n
  /-- Proof that `toDist` belongs to `M_π[H^s_p(𝕋ⁿ) → H^t_q(𝕋ⁿ)]`. -/
  mem_multiplier : IsMultiplier s t p q toDist

/-- Construct an element of `MultiplierSpace n s t p q` from `u : PeriodicDist n` and
`hu : IsMultiplier s t p q u`. -/
def MultiplierSpace.ofMem {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {u : PeriodicDist n} (hu : IsMultiplier s t p q u) : MultiplierSpace n s t p q := ⟨u, hu⟩

@[simp] theorem MultiplierSpace.toDist_ofMem {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {u : PeriodicDist n} (hu : IsMultiplier s t p q u) : (ofMem hu).toDist = u := (rfl)

/-- Every multiplier belongs to `H^t_{q,loc}(𝕋ⁿ)`. -/
theorem MultiplierSpace.memHspLoc {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : MultiplierSpace n s t p q) : MemHspLoc t q u.toDist := u.mem_multiplier.memHspLoc

/-- Every multiplier belongs to `H^t_q(𝕋ⁿ)`. -/
theorem MultiplierSpace.memHsp {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : MultiplierSpace n s t p q) : MemHsp t q u.toDist := u.mem_multiplier.memHsp

/-- The product `f · u` viewed as an element of `H^t_q(𝕋ⁿ)` for `u ∈ M_π[H^s_p → H^t_q]` and
`f ∈ 𝓓(𝕋ⁿ)`. -/
def MultiplierSpace.smulBessel {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : MultiplierSpace n s t p q) (f : SmoothTorus n) : PeriodicBesselSpace n t q :=
  PeriodicBesselSpace.ofMem (u.memHspLoc.apply f)

@[simp] theorem MultiplierSpace.toDist_smulBessel {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (u : MultiplierSpace n s t p q) (f : SmoothTorus n) :
    (u.smulBessel f).toDist = smulSmooth f u.toDist := PeriodicBesselSpace.toDist_ofMem _

instance instZeroMultiplierSpace (n : ℕ) (s t : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    Zero (MultiplierSpace n s t p q) := ⟨⟨0, isMultiplier_zero s t p q⟩⟩
instance instAddMultiplierSpace (n : ℕ) (s t : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    Add (MultiplierSpace n s t p q) :=
  ⟨fun u v ↦ ⟨u.toDist + v.toDist, isMultiplier_add u.mem_multiplier v.mem_multiplier⟩⟩
instance instNegMultiplierSpace (n : ℕ) (s t : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    Neg (MultiplierSpace n s t p q) :=
  ⟨fun u ↦ ⟨-u.toDist, isMultiplier_neg u.mem_multiplier⟩⟩
instance instSubMultiplierSpace (n : ℕ) (s t : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    Sub (MultiplierSpace n s t p q) :=
  ⟨fun u v ↦ ⟨u.toDist - v.toDist, isMultiplier_sub u.mem_multiplier v.mem_multiplier⟩⟩
instance instSMulComplexMultiplierSpace (n : ℕ) (s t : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] : SMul ℂ (MultiplierSpace n s t p q) :=
  ⟨fun c u ↦ ⟨c • u.toDist, isMultiplier_smul c u.mem_multiplier⟩⟩

@[simp] theorem MultiplierSpace.toDist_zero {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    (0 : MultiplierSpace n s t p q).toDist = 0 := (rfl)
@[simp] theorem MultiplierSpace.toDist_add {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u v : MultiplierSpace n s t p q) : (u + v).toDist = u.toDist + v.toDist := (rfl)
@[simp] theorem MultiplierSpace.toDist_neg {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : MultiplierSpace n s t p q) : (-u).toDist = -u.toDist := (rfl)
@[simp] theorem MultiplierSpace.toDist_sub {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u v : MultiplierSpace n s t p q) : (u - v).toDist = u.toDist - v.toDist := (rfl)
@[simp] theorem MultiplierSpace.toDist_smul {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (c : ℂ) (u : MultiplierSpace n s t p q) : (c • u).toDist = c • u.toDist := (rfl)

/-- Additive commutative group structure on `MultiplierSpace n s t p q`. -/
instance instAddCommGroupMultiplierSpace (n : ℕ) (s t : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] : AddCommGroup (MultiplierSpace n s t p q) where
  add_assoc _ _ _ := MultiplierSpace.ext (add_assoc _ _ _)
  zero_add _ := MultiplierSpace.ext (zero_add _)
  add_zero _ := MultiplierSpace.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := MultiplierSpace.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := MultiplierSpace.ext (sub_eq_add_neg _ _)
  add_comm _ _ := MultiplierSpace.ext (add_comm _ _)

/-- Complex vector space structure on `MultiplierSpace n s t p q`. -/
instance instModuleComplexMultiplierSpace (n : ℕ) (s t : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] : Module ℂ (MultiplierSpace n s t p q) where
  one_smul _ := MultiplierSpace.ext (one_smul ℂ _)
  mul_smul _ _ _ := MultiplierSpace.ext (mul_smul _ _ _)
  smul_zero _ := MultiplierSpace.ext (smul_zero _)
  smul_add _ _ _ := MultiplierSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := MultiplierSpace.ext (add_smul _ _ _)
  zero_smul _ := MultiplierSpace.ext (zero_smul ℂ _)

@[simp] theorem MultiplierSpace.smulBessel_zero_left {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (f : SmoothTorus n) :
    (0 : MultiplierSpace n s t p q).smulBessel f = 0 :=
  PeriodicBesselSpace.ext (by simp [smulSmooth_zero_right])

@[simp] theorem MultiplierSpace.smulBessel_add_left {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (u v : MultiplierSpace n s t p q) (f : SmoothTorus n) :
    (u + v).smulBessel f = u.smulBessel f + v.smulBessel f :=
  PeriodicBesselSpace.ext (by simp [smulSmooth_add_right])

@[simp] theorem MultiplierSpace.smulBessel_neg_left {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (u : MultiplierSpace n s t p q) (f : SmoothTorus n) :
    (-u).smulBessel f = -(u.smulBessel f) := by
  apply PeriodicBesselSpace.ext
  rw [toDist_smulBessel, PeriodicBesselSpace.toDist_neg, toDist_smulBessel, toDist_neg,
    ← neg_one_smul ℂ u.toDist, smulSmooth_smul_right, neg_one_smul]

@[simp] theorem MultiplierSpace.smulBessel_sub_left {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (u v : MultiplierSpace n s t p q) (f : SmoothTorus n) :
    (u - v).smulBessel f = u.smulBessel f - v.smulBessel f := by
  rw [sub_eq_add_neg, sub_eq_add_neg, smulBessel_add_left, smulBessel_neg_left]

@[simp] theorem MultiplierSpace.smulBessel_smul_left {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (c : ℂ) (u : MultiplierSpace n s t p q) (f : SmoothTorus n) :
    (c • u).smulBessel f = c • u.smulBessel f :=
  PeriodicBesselSpace.ext (by simp [smulSmooth_smul_right])

@[simp] theorem MultiplierSpace.smulBessel_zero_right {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (u : MultiplierSpace n s t p q) : u.smulBessel 0 = 0 :=
  PeriodicBesselSpace.ext (by simp [smulSmooth_zero_left])

@[simp] theorem MultiplierSpace.smulBessel_add_right {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (u : MultiplierSpace n s t p q) (f g : SmoothTorus n) :
    u.smulBessel (f + g) = u.smulBessel f + u.smulBessel g :=
  PeriodicBesselSpace.ext (by simp [smulSmooth_add_left])

@[simp] theorem MultiplierSpace.smulBessel_smul_right {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (u : MultiplierSpace n s t p q) (c : ℂ) (f : SmoothTorus n) :
    u.smulBessel (c • f) = c • u.smulBessel f :=
  PeriodicBesselSpace.ext (by simp [smulSmooth_smul_left])

/-- For a fixed multiplier `u`, the `ℂ`-linear map `f ↦ f · u` from `𝓓(𝕋ⁿ)` into `H^t_q(𝕋ⁿ)`. -/
def MultiplierSpace.smulBesselLM {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : MultiplierSpace n s t p q) : SmoothTorus n →ₗ[ℂ] PeriodicBesselSpace n t q where
  toFun := u.smulBessel
  map_add' := u.smulBessel_add_right
  map_smul' := u.smulBessel_smul_right

@[simp] theorem MultiplierSpace.smulBesselLM_apply {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (u : MultiplierSpace n s t p q) (f : SmoothTorus n) :
    u.smulBesselLM f = u.smulBessel f := (rfl)

/-- The canonical norm on `M_π[H^s_p(𝕋ⁿ) → H^t_q(𝕋ⁿ)]`: the smallest constant `C ≥ 0` such that
`‖f · u‖_{H^t_q(𝕋ⁿ)} ≤ C · ‖𝐟‖_{H^s_p(𝕋ⁿ)}` for all `f ∈ 𝓓(𝕋ⁿ)`. -/
def multiplierNorm {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : MultiplierSpace n s t p q) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ f : SmoothTorus n, ‖u.smulBessel f‖ ≤ C * ‖ofSmooth s p f‖}

/-- Definitional formula for `multiplierNorm`. -/
theorem multiplierNorm_def {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : MultiplierSpace n s t p q) :
    multiplierNorm u =
      sInf {C : ℝ | 0 ≤ C ∧ ∀ f : SmoothTorus n, ‖u.smulBessel f‖ ≤ C * ‖ofSmooth s p f‖} := (rfl)

private theorem multiplierNorm_set_nonempty {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : MultiplierSpace n s t p q) :
    {C : ℝ | 0 ≤ C ∧ ∀ f : SmoothTorus n, ‖u.smulBessel f‖ ≤ C * ‖ofSmooth s p f‖}.Nonempty := by
  obtain ⟨_, C, hC, hbd⟩ := u.mem_multiplier
  exact ⟨C, hC, hbd⟩

private theorem multiplierNorm_set_bddBelow {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : MultiplierSpace n s t p q) :
    BddBelow {C : ℝ | 0 ≤ C ∧ ∀ f : SmoothTorus n, ‖u.smulBessel f‖ ≤ C * ‖ofSmooth s p f‖} :=
  ⟨0, fun _ hC ↦ hC.1⟩

/-- The multiplier norm is nonnegative. -/
theorem multiplierNorm_nonneg {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : MultiplierSpace n s t p q) : 0 ≤ multiplierNorm u :=
  le_csInf (multiplierNorm_set_nonempty u) fun _ hC ↦ hC.1

/-- The infimum defining `multiplierNorm u` is attained: for every `f ∈ 𝓓(𝕋ⁿ)`,
`‖f · u‖_{H^t_q(𝕋ⁿ)} ≤ multiplierNorm u · ‖𝐟‖_{H^s_p(𝕋ⁿ)}`. -/
theorem norm_smulBessel_le_multiplierNorm {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : MultiplierSpace n s t p q) (f : SmoothTorus n) :
    ‖u.smulBessel f‖ ≤ multiplierNorm u * ‖ofSmooth s p f‖ := by
  rcases eq_or_lt_of_le (norm_nonneg (ofSmooth (n := n) s p f)) with h0 | hpos
  · obtain ⟨C, _, hbd⟩ := multiplierNorm_set_nonempty u
    have huf := hbd f
    rw [← h0, mul_zero] at huf ⊢; exact huf
  · rw [← div_le_iff₀ hpos]
    exact le_csInf (multiplierNorm_set_nonempty u) fun _ hC ↦ (div_le_iff₀ hpos).2 (hC.2 f)

/-- Universal upper-bound characterization of `multiplierNorm`. -/
theorem multiplierNorm_le_iff {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : MultiplierSpace n s t p q) {C : ℝ} (hC : 0 ≤ C) :
    multiplierNorm u ≤ C ↔ ∀ f : SmoothTorus n, ‖u.smulBessel f‖ ≤ C * ‖ofSmooth s p f‖ :=
  ⟨fun h f ↦ (norm_smulBessel_le_multiplierNorm u f).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)),
   fun h ↦ csInf_le (multiplierNorm_set_bddBelow u) ⟨hC, h⟩⟩

/-- The zero multiplier has multiplier norm `0`. -/
@[simp] theorem multiplierNorm_zero {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    multiplierNorm (0 : MultiplierSpace n s t p q) = 0 :=
  le_antisymm ((multiplierNorm_le_iff 0 le_rfl).2 fun _ ↦ by simp) (multiplierNorm_nonneg 0)

/-- A multiplier has multiplier norm `0` if and only if it is `0`. -/
@[simp] theorem multiplierNorm_eq_zero_iff {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : MultiplierSpace n s t p q) : multiplierNorm u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ h0 ▸ multiplierNorm_zero⟩
  have h1 := norm_smulBessel_le_multiplierNorm u 1
  rw [h0, zero_mul] at h1
  apply MultiplierSpace.ext
  have hdist := congrArg PeriodicBesselSpace.toDist (norm_le_zero_iff.1 h1)
  simpa only [MultiplierSpace.toDist_smulBessel, smulSmooth_one, PeriodicBesselSpace.toDist_zero,
    MultiplierSpace.toDist_zero] using hdist

/-- Triangle inequality for `multiplierNorm`. -/
theorem multiplierNorm_add_le {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u v : MultiplierSpace n s t p q) :
    multiplierNorm (u + v) ≤ multiplierNorm u + multiplierNorm v := by
  rw [multiplierNorm_le_iff _ (add_nonneg (multiplierNorm_nonneg u) (multiplierNorm_nonneg v))]
  intro f; rw [MultiplierSpace.smulBessel_add_left]
  calc ‖u.smulBessel f + v.smulBessel f‖
      ≤ ‖u.smulBessel f‖ + ‖v.smulBessel f‖ := norm_add_le _ _
    _ ≤ multiplierNorm u * ‖ofSmooth s p f‖ + multiplierNorm v * ‖ofSmooth s p f‖ :=
        add_le_add (norm_smulBessel_le_multiplierNorm u f) (norm_smulBessel_le_multiplierNorm v f)
    _ = (multiplierNorm u + multiplierNorm v) * ‖ofSmooth s p f‖ := (add_mul _ _ _).symm

/-- Negation invariance of `multiplierNorm`. -/
@[simp] theorem multiplierNorm_neg {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : MultiplierSpace n s t p q) : multiplierNorm (-u) = multiplierNorm u := by
  simp only [multiplierNorm_def, MultiplierSpace.smulBessel_neg_left, norm_neg]

/-- Positive homogeneity of `multiplierNorm` under complex scalar multiplication. -/
theorem multiplierNorm_smul {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (c : ℂ)
    (u : MultiplierSpace n s t p q) : multiplierNorm (c • u) = ‖c‖ * multiplierNorm u := by
  have hle (a : ℂ) (w : MultiplierSpace n s t p q) :
      multiplierNorm (a • w) ≤ ‖a‖ * multiplierNorm w := by
    rw [multiplierNorm_le_iff _ (mul_nonneg (norm_nonneg a) (multiplierNorm_nonneg w))]
    intro f; rw [MultiplierSpace.smulBessel_smul_left, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_smulBessel_le_multiplierNorm w f) (norm_nonneg a)
  refine le_antisymm (hle c u) ?_
  by_cases hc : c = 0
  · subst hc; simp
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc
    have hinv := hle c⁻¹ (c • u)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    calc ‖c‖ * multiplierNorm u
        ≤ ‖c‖ * (‖c‖⁻¹ * multiplierNorm (c • u)) := mul_le_mul_of_nonneg_left hinv hc_pos.le
      _ = multiplierNorm (c • u) := by rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]

/-- Normed additive commutative group structure on `MultiplierSpace n s t p q` with norm
`multiplierNorm`. -/
instance instNormedAddCommGroupMultiplierSpace (n : ℕ) (s t : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] : NormedAddCommGroup (MultiplierSpace n s t p q) where
  norm := multiplierNorm
  dist u v := multiplierNorm (u - v)
  dist_self u := by simp
  dist_comm u v := by rw [← neg_sub, multiplierNorm_neg]
  dist_triangle u v w := by
    calc multiplierNorm (u - w) = multiplierNorm ((u - v) + (v - w)) := by rw [sub_add_sub_cancel]
      _ ≤ multiplierNorm (u - v) + multiplierNorm (v - w) := multiplierNorm_add_le _ _
  dist_eq x y := by
    rw [show (-x + y : MultiplierSpace n s t p q) = -(x - y) by abel, multiplierNorm_neg]
  edist_dist u v := (ENNReal.ofReal_eq_coe_nnreal (multiplierNorm_nonneg _)).symm
  eq_of_dist_eq_zero {u v} h := sub_eq_zero.1 ((multiplierNorm_eq_zero_iff (u - v)).1 h)

/-- Norm characterization: `‖u‖ = multiplierNorm u` for every `u : MultiplierSpace n s t p q`. -/
@[simp] theorem MultiplierSpace.norm_eq_multiplierNorm {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (u : MultiplierSpace n s t p q) : ‖u‖ = multiplierNorm u := (rfl)

/-- Normed complex vector space structure on `MultiplierSpace n s t p q`. -/
instance instNormedSpaceComplexMultiplierSpace (n : ℕ) (s t : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] : NormedSpace ℂ (MultiplierSpace n s t p q) where
  norm_smul_le c u := (multiplierNorm_smul c u).le

/-! ### Section 3: Generalized multiplication operator `M_u : H^s_p(𝕋ⁿ) →L[ℂ] H^t_q(𝕋ⁿ)` -/

private theorem denseRange_subtype_ofSmooth (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    DenseRange (LinearMap.range (ofSmooth (n := n) s p)).subtypeL := by
  have h := denseRange_ofSmooth (n := n) s hp_top
  rw [DenseRange] at h ⊢; convert h using 1; ext x; simp [Set.mem_range]

/-- The generalized multiplication operator `M_u : H^s_p(𝕋ⁿ) →L[ℂ] H^t_q(𝕋ⁿ)` induced by a
multiplier `u ∈ M_π[H^s_p(𝕋ⁿ) → H^t_q(𝕋ⁿ)]` (`p ≠ ∞`), obtained by continuous extension from the
dense subspace `𝐃(𝕋ⁿ)` of smooth regular distributions. -/
def mulOpCLM {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp_top : p ≠ ∞)
    (u : MultiplierSpace n s t p q) : PeriodicBesselSpace n s p →L[ℂ] PeriodicBesselSpace n t q :=
  let g0 : LinearMap.range (ofSmooth (n := n) s p) →L[ℂ] PeriodicBesselSpace n t q :=
    u.smulBesselLM.compLeftInverse (ofSmooth s p)
  let hdense : DenseRange (LinearMap.range (ofSmooth (n := n) s p)).subtypeL :=
    denseRange_subtype_ofSmooth s hp_top
  let hind : IsUniformInducing (LinearMap.range (ofSmooth (n := n) s p)).subtypeL :=
    isUniformEmbedding_subtype_val.isUniformInducing
  have hcont : Continuous ((hind.isDenseInducing hdense).extend g0) :=
    (uniformContinuous_uniformly_extend hind hdense g0.uniformContinuous).continuous
  have heq : ∀ x : LinearMap.range (ofSmooth (n := n) s p),
      (hind.isDenseInducing hdense).extend g0
        ((LinearMap.range (ofSmooth (n := n) s p)).subtypeL x) = g0 x :=
    uniformly_extend_of_ind hind hdense g0.uniformContinuous
  { toFun := (hind.isDenseInducing hdense).extend g0
    map_add' := hdense.induction_on₂
      (isClosed_eq (hcont.comp continuous_add)
        ((hcont.comp continuous_fst).add (hcont.comp continuous_snd)))
      fun x y ↦ by simp only [heq, ← map_add]
    map_smul' := fun c x ↦ hdense.induction_on x
      (isClosed_eq (hcont.comp (continuous_const_smul c)) ((continuous_const_smul c).comp hcont))
      fun y ↦ by simp only [heq, RingHom.id_apply, ← map_smul]
    cont := hcont }

/-- On smooth regular distributions `𝐟` (`f ∈ 𝓓(𝕋ⁿ)`), `mulOpCLM hp_top u (ofSmooth s p f)` equals
`f · u` in `H^t_q(𝕋ⁿ)`. -/
@[simp] theorem mulOpCLM_ofSmooth {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp_top : p ≠ ∞) (u : MultiplierSpace n s t p q) (f : SmoothTorus n) :
    mulOpCLM hp_top u (ofSmooth s p f) = u.smulBessel f := by
  let g0 := u.smulBesselLM.compLeftInverse (ofSmooth s p)
  have hdense := denseRange_subtype_ofSmooth (n := n) s hp_top
  have hind : IsUniformInducing (LinearMap.range (ofSmooth (n := n) s p)).subtypeL :=
    isUniformEmbedding_subtype_val.isUniformInducing
  have hsub : ofSmooth s p f = (LinearMap.range (ofSmooth (n := n) s p)).subtypeL
      ⟨ofSmooth s p f, LinearMap.mem_range_self _ f⟩ := rfl
  change (hind.isDenseInducing hdense).extend g0 (ofSmooth s p f) = u.smulBessel f
  rw [hsub, uniformly_extend_of_ind hind hdense g0.uniformContinuous]
  exact LinearMap.compLeftInverse_apply_of_bdd u.smulBesselLM (ofSmooth s p)
    ⟨multiplierNorm u, norm_smulBessel_le_multiplierNorm u⟩ f (ofSmooth s p f) rfl

/-- Uniqueness of the generalized multiplication operator `M_u`: any continuous linear map
`T : H^s_p(𝕋ⁿ) →L[ℂ] H^t_q(𝕋ⁿ)` satisfying `T (ofSmooth s p f) = f · u` for all `f ∈ 𝓓(𝕋ⁿ)`
equals `mulOpCLM hp_top u`. -/
theorem mulOpCLM_unique {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp_top : p ≠ ∞)
    (u : MultiplierSpace n s t p q) (T : PeriodicBesselSpace n s p →L[ℂ] PeriodicBesselSpace n t q)
    (hT : ∀ f : SmoothTorus n, T (ofSmooth s p f) = u.smulBessel f) : T = mulOpCLM hp_top u :=
  DFunLike.coe_injective <|
    (denseRange_ofSmooth (n := n) s hp_top).equalizer T.continuous
      (mulOpCLM hp_top u).continuous (funext fun f ↦ by simp [hT f])

/-- The operator norm of `M_u` equals the multiplier norm of `u`:
`‖M_u‖_{𝓑(H^s_p, H^t_q)} = ‖u‖_{M_π[H^s_p → H^t_q]}`. -/
@[simp] theorem norm_mulOpCLM_eq {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp_top : p ≠ ∞) (u : MultiplierSpace n s t p q) : ‖mulOpCLM hp_top u‖ = ‖u‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun x ↦ ?_
    refine (denseRange_ofSmooth (n := n) s hp_top).induction_on x
      (isClosed_le (mulOpCLM hp_top u).continuous.norm
        (continuous_const.mul continuous_norm)) fun f ↦ ?_
    rw [mulOpCLM_ofSmooth]; exact norm_smulBessel_le_multiplierNorm u f
  · rw [MultiplierSpace.norm_eq_multiplierNorm, multiplierNorm_le_iff u (norm_nonneg _)]
    intro f; rw [← mulOpCLM_ofSmooth hp_top u f]
    exact (mulOpCLM hp_top u).le_opNorm (ofSmooth s p f)

@[simp] theorem mulOpCLM_zero {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp_top : p ≠ ∞) : mulOpCLM (n := n) (s := s) (t := t) (p := p) (q := q) hp_top 0 = 0 :=
  (mulOpCLM_unique hp_top 0 0 fun f ↦ by simp).symm

@[simp] theorem mulOpCLM_add {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp_top : p ≠ ∞) (u v : MultiplierSpace n s t p q) :
    mulOpCLM hp_top (u + v) = mulOpCLM hp_top u + mulOpCLM hp_top v :=
  (mulOpCLM_unique hp_top (u + v) (mulOpCLM hp_top u + mulOpCLM hp_top v) fun f ↦ by simp).symm

@[simp] theorem mulOpCLM_smul {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp_top : p ≠ ∞) (c : ℂ) (u : MultiplierSpace n s t p q) :
    mulOpCLM hp_top (c • u) = c • mulOpCLM hp_top u :=
  (mulOpCLM_unique hp_top (c • u) (c • mulOpCLM hp_top u) fun f ↦ by simp).symm

/-- The isometric linear embedding `u ↦ M_u` from `M_π[H^s_p(𝕋ⁿ) → H^t_q(𝕋ⁿ)]` into
`𝓑(H^s_p(𝕋ⁿ), H^t_q(𝕋ⁿ))`. -/
def mulOpLinearIsometry {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp_top : p ≠ ∞) :
    MultiplierSpace n s t p q →ₗᵢ[ℂ] (PeriodicBesselSpace n s p →L[ℂ] PeriodicBesselSpace n t q)
    where
  toFun := mulOpCLM hp_top
  map_add' := mulOpCLM_add hp_top
  map_smul' := mulOpCLM_smul hp_top
  norm_map' := norm_mulOpCLM_eq hp_top

@[simp] theorem mulOpLinearIsometry_apply {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp_top : p ≠ ∞) (u : MultiplierSpace n s t p q) :
    mulOpLinearIsometry hp_top u = mulOpCLM hp_top u := (rfl)

/-! ### Section 4: Theorem `multipliers_indices_symmetry` -/

private theorem holderConjugate_one_lt_of_ne_top {r r' : ℝ≥0∞} [hr : r.HolderConjugate r']
    (hr_top : r ≠ ∞) : 1 < r' :=
  hr.lt_top_iff_one_lt.1 (lt_top_iff_ne_top.2 hr_top)

private theorem holderConjugate_ne_top_of_one_lt {r r' : ℝ≥0∞} [hr : r.HolderConjugate r']
    (hr_gt : 1 < r) : r' ≠ ∞ :=
  (hr.symm.lt_top_iff_one_lt.2 hr_gt).ne

private theorem isMultiplier_dual_le {s t : ℝ} {p p' q q' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [Fact (1 ≤ q)] [Fact (1 ≤ q')] [hp_conj : p.HolderConjugate p'] [hq_conj : q.HolderConjugate q']
    (hp : 1 < p) (hp_top : p ≠ ∞) (u : MultiplierSpace n s t p q) :
    ∃ hu' : IsMultiplier (-t) (-s) q' p' u.toDist, ‖MultiplierSpace.ofMem hu'‖ ≤ ‖u‖ := by
  have hstep (g : SmoothTorus n) :
      ∃ hg : MemHsp (-s) p' (smulSmooth g u.toDist),
        ‖PeriodicBesselSpace.ofMem hg‖ ≤ ‖u‖ * ‖ofSmooth (-t) q' g‖ := by
    refine exists_memHsp_norm_le_of_forall_norm_le s hp hp_top (smulSmooth g u.toDist)
      (mul_nonneg (norm_nonneg u) (norm_nonneg _)) fun f ↦ ?_
    have : q'.HolderConjugate q := hq_conj.symm
    have hcomm : smulSmooth g u.toDist f =
        (PeriodicBesselSpace.castOrder (neg_neg t).symm q (u.smulBessel f)).toDist g := by
      rw [PeriodicBesselSpace.toDist_castOrder, MultiplierSpace.toDist_smulBessel]
      exact smulSmooth_comm_apply g f u.toDist
    rw [hcomm]
    calc ‖(PeriodicBesselSpace.castOrder (neg_neg t).symm q (u.smulBessel f)).toDist g‖
        ≤ ‖PeriodicBesselSpace.castOrder (neg_neg t).symm q (u.smulBessel f)‖ *
            ‖ofSmooth (-t) q' g‖ := norm_apply_le_norm_hsp (-t) _ g
      _ = ‖u.smulBessel f‖ * ‖ofSmooth (-t) q' g‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ (‖u‖ * ‖ofSmooth s p f‖) * ‖ofSmooth (-t) q' g‖ :=
          mul_le_mul_of_nonneg_right (norm_smulBessel_le_multiplierNorm u f) (norm_nonneg _)
      _ = ‖u‖ * ‖ofSmooth (-t) q' g‖ * ‖ofSmooth s p f‖ := by ring
  have hloc : MemHspLoc (-s) p' u.toDist := fun g ↦ (hstep g).choose
  have hbd (g : SmoothTorus n) :
      ‖PeriodicBesselSpace.ofMem (hloc.apply g)‖ ≤ ‖u‖ * ‖ofSmooth (-t) q' g‖ :=
    (hstep g).choose_spec
  have hu' : IsMultiplier (-t) (-s) q' p' u.toDist := ⟨hloc, ‖u‖, norm_nonneg u, hbd⟩
  refine ⟨hu', ?_⟩
  rw [MultiplierSpace.norm_eq_multiplierNorm, multiplierNorm_le_iff _ (norm_nonneg u)]
  exact hbd

private theorem isMultiplier_congr {s₁ s₂ t₁ t₂ : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s₁ = s₂) (ht : t₁ = t₂) {u : PeriodicDist n} (hu : IsMultiplier s₁ t₁ p q u) :
    ∃ hu' : IsMultiplier s₂ t₂ p q u,
      ‖MultiplierSpace.ofMem hu'‖ = ‖MultiplierSpace.ofMem hu‖ := by
  subst hs; subst ht; exact ⟨hu, rfl⟩

/-- **Theorem `multipliers_indices_symmetry` (membership form)**: for `s, t ∈ ℝ` and
`1 < p, q < ∞` with Hölder conjugates `p', q'`, a periodic distribution belongs to
`M_π[H^s_p(𝕋ⁿ) → H^t_q(𝕋ⁿ)]` if and only if it belongs to `M_π[H^{-t}_{q'}(𝕋ⁿ) → H^{-s}_{p'}(𝕋ⁿ)]`.
-/
theorem isMultiplier_dual_iff {s t : ℝ} {p p' q q' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [Fact (1 ≤ q)] [Fact (1 ≤ q')] [hp_conj : p.HolderConjugate p'] [hq_conj : q.HolderConjugate q']
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞) (u : PeriodicDist n) :
    IsMultiplier s t p q u ↔ IsMultiplier (-t) (-s) q' p' u := by
  refine ⟨fun hu ↦ (isMultiplier_dual_le (p' := p') (q' := q') hp hp_top
    (MultiplierSpace.ofMem hu)).1, fun hv ↦ ?_⟩
  have : q'.HolderConjugate q := hq_conj.symm
  have : p'.HolderConjugate p := hp_conj.symm
  have hq' : 1 < q' := holderConjugate_one_lt_of_ne_top (r := q) hq_top
  have hq'_top : q' ≠ ∞ := holderConjugate_ne_top_of_one_lt (r := q) hq
  obtain ⟨hv', _⟩ := isMultiplier_dual_le (p' := q) (q' := p) hq' hq'_top (MultiplierSpace.ofMem hv)
  exact (isMultiplier_congr (neg_neg s) (neg_neg t) hv').1

/-- **Theorem `multipliers_indices_symmetry` (isometric isomorphism)**: for `s, t ∈ ℝ` and
`1 < p, q < ∞` with Hölder conjugates `p', q'`, the multiplier spaces
`M_π[H^s_p(𝕋ⁿ) → H^t_q(𝕋ⁿ)]` and `M_π[H^{-t}_{q'}(𝕋ⁿ) → H^{-s}_{p'}(𝕋ⁿ)]` coincide with equal
norms. -/
def multiplierSymmetryEquiv (s t : ℝ) {p p' q q' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [Fact (1 ≤ q)] [Fact (1 ≤ q')] [hp_conj : p.HolderConjugate p'] [hq_conj : q.HolderConjugate q']
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞) :
    MultiplierSpace n s t p q ≃ₗᵢ[ℂ] MultiplierSpace n (-t) (-s) q' p' where
  toFun u := ⟨u.toDist,
    (isMultiplier_dual_iff (p' := p') (q' := q') hp hp_top hq hq_top u.toDist).1 u.mem_multiplier⟩
  invFun v := ⟨v.toDist,
    (isMultiplier_dual_iff (p' := p') (q' := q') hp hp_top hq hq_top v.toDist).2 v.mem_multiplier⟩
  left_inv _ := MultiplierSpace.ext rfl
  right_inv _ := MultiplierSpace.ext rfl
  map_add' _ _ := MultiplierSpace.ext rfl
  map_smul' _ _ := MultiplierSpace.ext rfl
  norm_map' u := by
    obtain ⟨hu', hle₁⟩ := isMultiplier_dual_le (p' := p') (q' := q') hp hp_top u
    have : q'.HolderConjugate q := hq_conj.symm
    have : p'.HolderConjugate p := hp_conj.symm
    have hq' : 1 < q' := holderConjugate_one_lt_of_ne_top (r := q) hq_top
    have hq'_top : q' ≠ ∞ := holderConjugate_ne_top_of_one_lt (r := q) hq
    let v : MultiplierSpace n (-t) (-s) q' p' := MultiplierSpace.ofMem hu'
    obtain ⟨hv', hle₂⟩ := isMultiplier_dual_le (p' := q) (q' := p) hq' hq'_top v
    obtain ⟨hu'', heq⟩ := isMultiplier_congr (neg_neg s) (neg_neg t) hv'
    have hu_eq : MultiplierSpace.ofMem hu'' = u := MultiplierSpace.ext rfl
    change ‖v‖ = ‖u‖
    refine le_antisymm hle₁ ?_
    calc ‖u‖ = ‖MultiplierSpace.ofMem hu''‖ := congrArg norm hu_eq.symm
      _ = ‖MultiplierSpace.ofMem hv'‖ := heq
      _ ≤ ‖v‖ := hle₂

@[simp] theorem toDist_multiplierSymmetryEquiv (s t : ℝ) {p p' q q' : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ p')] [Fact (1 ≤ q)] [Fact (1 ≤ q')] [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    (u : MultiplierSpace n s t p q) :
    (multiplierSymmetryEquiv s t (p' := p') (q' := q') hp hp_top hq hq_top u).toDist = u.toDist :=
  (rfl)

@[simp] theorem toDist_multiplierSymmetryEquiv_symm (s t : ℝ) {p p' q q' : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ p')] [Fact (1 ≤ q)] [Fact (1 ≤ q')] [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    (v : MultiplierSpace n (-t) (-s) q' p') :
    ((multiplierSymmetryEquiv s t (p' := p') (q' := q') hp hp_top hq hq_top).symm v).toDist =
      v.toDist := (rfl)

/-! ### Section 5: Reverse embedding `M_π[H^s_p(𝕋ⁿ) → H^t_q(𝕋ⁿ)] ↪ H^t_q(𝕋ⁿ)` -/

/-- The `H^s_p(𝕋ⁿ)` norm of the constant function `1` is strictly positive for all `s ∈ ℝ` and
`1 ≤ p ≤ ∞`. -/
theorem norm_ofSmooth_one_pos (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    0 < ‖ofSmooth (n := n) s p 1‖ := by
  rw [norm_ofSmooth_one]; exact Real.rpow_pos_of_pos (by positivity) _

/-- Reverse embedding estimate via the constant function `E ≡ 1`: for any `s, t ∈ ℝ`, `1 ≤ p, q`,
and `u ∈ M_π[H^s_p(𝕋ⁿ) → H^t_q(𝕋ⁿ)]`, `‖u‖_{H^t_q(𝕋ⁿ)} ≤ ‖1‖_{H^s_p(𝕋ⁿ)} · ‖u‖_{M_π}`. -/
theorem norm_hsp_le_of_isMultiplier {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : MultiplierSpace n s t p q) :
    ‖PeriodicBesselSpace.ofMem u.memHsp‖ ≤ ‖ofSmooth (n := n) s p 1‖ * ‖u‖ := by
  have heq : PeriodicBesselSpace.ofMem u.memHsp = u.smulBessel 1 :=
    PeriodicBesselSpace.ext (by simp [smulSmooth_one])
  rw [heq, mul_comm]
  exact norm_smulBessel_le_multiplierNorm u 1

/-- Explicit reverse embedding bound substituting `‖1‖_{H^s_p(𝕋ⁿ)} = (2π)^{n / p}`:
`‖u‖_{H^t_q(𝕋ⁿ)} ≤ (2π)^{n / p.toReal} · ‖u‖_{M_π[H^s_p → H^t_q]}`. -/
theorem norm_hsp_le_two_pi_rpow_of_isMultiplier {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : MultiplierSpace n s t p q) :
    ‖PeriodicBesselSpace.ofMem u.memHsp‖ ≤ (2 * Real.pi) ^ ((n : ℝ) / p.toReal) * ‖u‖ := by
  rw [← norm_ofSmooth_one (n := n) s (p := p)]
  exact norm_hsp_le_of_isMultiplier u

/-- The continuous linear embedding `M_π[H^s_p(𝕋ⁿ) → H^t_q(𝕋ⁿ)] →L[ℂ] H^t_q(𝕋ⁿ)` preserving the
underlying periodic distribution. -/
def toPeriodicBesselSpaceCLM (s t : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    MultiplierSpace n s t p q →L[ℂ] PeriodicBesselSpace n t q :=
  let L : MultiplierSpace n s t p q →ₗ[ℂ] PeriodicBesselSpace n t q :=
    { toFun := fun u ↦ PeriodicBesselSpace.ofMem u.memHsp
      map_add' := fun _ _ ↦ PeriodicBesselSpace.ext (by simp)
      map_smul' := fun _ _ ↦ PeriodicBesselSpace.ext (by simp) }
  L.mkContinuous ‖ofSmooth (n := n) s p 1‖ norm_hsp_le_of_isMultiplier

@[simp] theorem toDist_toPeriodicBesselSpaceCLM (s t : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : MultiplierSpace n s t p q) :
    (toPeriodicBesselSpaceCLM s t p q u).toDist = u.toDist := PeriodicBesselSpace.toDist_ofMem _

/-- Operator norm bound for the reverse embedding: `‖toPeriodicBesselSpaceCLM‖ ≤ ‖1‖_{H^s_p}`. -/
theorem norm_toPeriodicBesselSpaceCLM_le (s t : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ‖toPeriodicBesselSpaceCLM (n := n) s t p q‖ ≤ ‖ofSmooth (n := n) s p 1‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) norm_hsp_le_of_isMultiplier

/-- The reverse embedding `M_π[H^s_p(𝕋ⁿ) → H^t_q(𝕋ⁿ)] →L[ℂ] H^t_q(𝕋ⁿ)` is injective. -/
theorem toPeriodicBesselSpaceCLM_injective (s t : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    Function.Injective (toPeriodicBesselSpaceCLM (n := n) s t p q) := fun _ _ h ↦
  MultiplierSpace.ext (by
    simpa only [toDist_toPeriodicBesselSpaceCLM] using congrArg PeriodicBesselSpace.toDist h)

/-- Evaluation characterization of the reverse embedding via the generalized multiplication
operator at the constant function `1`: `toPeriodicBesselSpaceCLM u = M_u(1)`. -/
theorem toPeriodicBesselSpaceCLM_eq_mulOpCLM_one {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hp_top : p ≠ ∞) (u : MultiplierSpace n s t p q) :
    toPeriodicBesselSpaceCLM s t p q u = mulOpCLM hp_top u (ofSmooth s p 1) := by
  rw [mulOpCLM_ofSmooth]
  exact PeriodicBesselSpace.ext (by simp [smulSmooth_one])

/-! ### Section 6: Counterexamples for compiled-source discrepancies in `arXiv:2212.05681v1` -/

/-- Counterexample to the literal `|k|^m` polynomial-growth formula in Proposition
`periodic_distribution_Fourier_coefficients` (`arXiv:2212.05681v1`, Section 3): for every `n ≥ 1`,
there exists a periodic distribution `u ∈ 𝓓'(𝕋ⁿ)` (with Fourier coefficients `c_k(u) = 1 + k₀`)
violating `∃ m K, 0 < K ∧ ∀ k, ‖c_k(u)‖ ≤ K * |k|^m`. -/
theorem errata_prop_periodic_distribution_poly_growth_counterexample (hn : 1 ≤ n) :
    ∃ u : PeriodicDist n,
      ¬ ∃ (m : ℕ) (K : ℝ), 0 < K ∧ ∀ k : Fin n → ℤ, ‖distFourierCoeff u k‖ ≤ K * freqNorm k ^ m :=
  by
  let i₀ : Fin n := ⟨0, hn⟩
  let d : (Fin n → ℤ) → ℂ := fun k ↦ 1 + (k i₀ : ℂ)
  have hd : HasPolyGrowth d := by
    refine hasPolyGrowth_iff.2 ⟨1, 1, one_pos, fun k ↦ ?_⟩
    rw [one_mul, pow_one]
    calc ‖(1 : ℂ) + (k i₀ : ℂ)‖
        ≤ ‖(1 : ℂ)‖ + ‖(k i₀ : ℂ)‖ := norm_add_le _ _
      _ = 1 + |(k i₀ : ℝ)| := by rw [norm_one, Complex.norm_intCast]
      _ ≤ 1 + freqNorm k := by
          gcongr; rw [← Int.norm_eq_abs]
          exact (norm_le_pi_norm k i₀).trans (norm_le_freqNorm k)
  obtain ⟨u, ⟨_, hu_coeff⟩, _⟩ := exists_periodicDist_of_hasPolyGrowth hd
  refine ⟨u, ?_⟩
  rintro ⟨m, K, _, hbd⟩
  cases m with
  | zero =>
    let N : ℕ := ⌈K⌉₊
    have hk := hbd (Pi.single i₀ (N : ℤ))
    rw [hu_coeff, pow_zero, mul_one] at hk
    have hdk : d (Pi.single i₀ (N : ℤ)) = ((1 + (N : ℝ) : ℝ) : ℂ) := by
      simp only [d, Pi.single_eq_same, Int.cast_natCast, Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_natCast]
    rw [hdk, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hk
    linarith [Nat.le_ceil K]
  | succ m' =>
    have h0 := hbd 0
    rw [hu_coeff 0, freqNorm_zero, zero_pow (Nat.succ_ne_zero m'), mul_zero] at h0
    have hd0 : d 0 = 1 := by simp [d]
    rw [hd0, norm_one] at h0
    linarith

/-- Counterexample to the unconjugated middle equality `⟨𝐟 ; u⟩_{s,π} = u(conj f)` in the
displayed statement of Proposition `dual_scalar_product_representation` (`arXiv:2212.05681v1`,
Section 5): for `u = I • 𝐟₀ ∈ H^s_p(𝕋ⁿ)` and `f = f₀ ∈ 𝓓(𝕋ⁿ)`, `⟨u ; 𝐟⟩_{-s,π} = u(conj f) = I`
while `⟨𝐟 ; u⟩_{s,π} = conj (u(conj f)) = -I ≠ u(conj f)`. -/
theorem errata_prop_dual_scalar_product_representation_counterexample (n : ℕ) (s : ℝ)
    {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] :
    let u : PeriodicBesselSpace n s p := ofSmooth s p (Complex.I • fourierBasisFn 0)
    let f : SmoothTorus n := fourierBasisFn 0
    dualPairing (-s) (PeriodicBesselSpace.castOrder (neg_neg s).symm p u) (ofSmooth (-s) p' f) =
        Complex.I ∧
      dualPairing s (ofSmooth (-s) p' f) u = -Complex.I ∧
      u.toDist (star f) = Complex.I ∧
      dualPairing s (ofSmooth (-s) p' f) u ≠ u.toDist (star f) := by
  intro u f
  have hu_eval : u.toDist (star f) = Complex.I := by
    simp only [u, f, toDist_ofSmooth, star_fourierBasisFn, neg_zero, regularDistOfSmooth_smul,
      smul_apply, smul_eq_mul, regularDistOfSmooth_fourierBasisFn, ite_true, mul_one]
  have hright : dualPairing (-s) (PeriodicBesselSpace.castOrder (neg_neg s).symm p u)
      (ofSmooth (-s) p' f) = Complex.I := by
    rw [dualPairing_right_neg_ofSmooth s u f, hu_eval]
  have hleft : dualPairing s (ofSmooth (-s) p' f) u = -Complex.I := by
    rw [dualPairing_left_ofSmooth s u f, hu_eval, Complex.conj_I]
  refine ⟨hright, hleft, hu_eval, ?_⟩
  rw [hleft, hu_eval]
  intro h
  have him := congrArg Complex.im h
  simp at him; linarith

/-- The unconjugated Fourier integral `∫_{[-π,π]ⁿ} f_π(x) g_k(x) dx` printed in the reminder
formula of Lemma `action_of_distribution_on_function` (`arXiv:2212.05681v1`, Section 4). -/
def unconjCoeff (f : SmoothTorus n) (k : Fin n → ℤ) : ℂ :=
  ∫ x in piCube n, liftToRn f x * fourierBasisLift k x

/-- Definitional formula for `unconjCoeff`. -/
theorem unconjCoeff_def (f : SmoothTorus n) (k : Fin n → ℤ) :
    unconjCoeff f k = ∫ x in piCube n, liftToRn f x * fourierBasisLift k x := (rfl)

/-- The unconjugated integral `unconjCoeff f k` equals `fourierCoeff f (-k)`. -/
theorem unconjCoeff_eq_fourierCoeff_neg (f : SmoothTorus n) (k : Fin n → ℤ) :
    unconjCoeff f k = fourierCoeff f (-k) := by
  rw [unconjCoeff_def, fourierCoeff_def]
  congr 1; funext x; rw [conj_fourierBasisLift, neg_neg]

/-- Counterexample showing that substituting the unconjugated reminder formula for `C_k(f)` from
Lemma `action_of_distribution_on_function` (`arXiv:2212.05681v1`, Section 4) into
`∑_k c_k(u) · C_{-k}(f)` fails for `n ≥ 1`: with `e₁ = Pi.single 0 1`, `u = 𝐟_{e₁}`, and
`f = f_{-e₁}`, one has `u(f) = 1` whereas `∑' k, c_k(u) * unconjCoeff f (-k) = 0 ≠ u(f)`. -/
theorem errata_lemma_action_unconjugated_coeff_counterexample (hn : 1 ≤ n) :
    let i₀ : Fin n := ⟨0, hn⟩
    let e₁ : Fin n → ℤ := Pi.single i₀ 1
    let u : PeriodicDist n := regularDistOfSmooth (fourierBasisFn e₁)
    let f : SmoothTorus n := fourierBasisFn (-e₁)
    u f = 1 ∧
      (∑' k : Fin n → ℤ, distFourierCoeff u k * unconjCoeff f (-k)) = 0 ∧
      (∑' k : Fin n → ℤ, distFourierCoeff u k * unconjCoeff f (-k)) ≠ u f := by
  intro i₀ e₁ u f
  have hne : -e₁ ≠ e₁ := fun h ↦ by have h0 := congrFun h i₀; simp [e₁] at h0
  have huf : u f = 1 := by
    rw [show u f = regularDistOfSmooth (fourierBasisFn e₁) (fourierBasisFn (-e₁)) from rfl,
      regularDistOfSmooth_fourierBasisFn, neg_neg]
    simp
  have hsum : (∑' k : Fin n → ℤ, distFourierCoeff u k * unconjCoeff f (-k)) = 0 := by
    rw [tsum_eq_single e₁]
    · rw [unconjCoeff_eq_fourierCoeff_neg, neg_neg]; simp [u, f, hne]
    · intro k hk; simp [u, Ne.symm hk]
  exact ⟨huf, hsum, by rw [huf, hsum]; exact zero_ne_one⟩

/-- Counterexample to the restated formula `C_k = (2π)^{-n/2} ∫_{[-π,π]ⁿ} f_π(x) g_k(x) dx` in
Remark `Fourier_coefficients_inverse_fast_convergence` (`arXiv:2212.05681v1`, Section 3): for
`n ≥ 1`, both the extra factor `(2π)^{-n/2}` (at `f = f₀, k = 0`) and the missing conjugation
(at `f = f_{e₁}, k = e₁`) conflict with the primary Fourier coefficient `C_k(f)`. -/
theorem errata_remark_fourier_coeff_inverse_counterexample (hn : 1 ≤ n) :
    let i₀ : Fin n := ⟨0, hn⟩
    let e₁ : Fin n → ℤ := Pi.single i₀ 1
    (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * unconjCoeff (fourierBasisFn (n := n) 0) 0 ≠
        fourierCoeff (fourierBasisFn (n := n) 0) 0 ∧
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * unconjCoeff (fourierBasisFn e₁) e₁ ≠
        fourierCoeff (fourierBasisFn e₁) e₁ := by
  intro i₀ e₁
  have hne : e₁ ≠ -e₁ := fun h ↦ by have h0 := congrFun h i₀; simp [e₁] at h0
  constructor
  · rw [unconjCoeff_eq_fourierCoeff_neg, neg_zero, fourierCoeff_fourierBasisFn]
    simp only [↓reduceIte, mul_one]
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.one_re] at hre
    have h2pi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hexp : -(n : ℝ) / 2 < 0 := by
      have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
      linarith
    exact (Real.rpow_lt_one_of_one_lt_of_neg h2pi hexp).ne hre
  · rw [unconjCoeff_eq_fourierCoeff_neg, fourierCoeff_fourierBasisFn, fourierCoeff_fourierBasisFn]
    simp [hne]

end Papers.arxiv_2212_05681
