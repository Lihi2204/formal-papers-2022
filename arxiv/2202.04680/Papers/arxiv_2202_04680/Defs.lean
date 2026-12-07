module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Gruber, Johannes Schwab, Sebastien
   Court, Elke Gizewski, Markus Haltmeier, "Lifting-based variational multiclass segmentation
   algorithm: design, convergence analysis, and implementation with applications in medical
   imaging", arXiv:2202.04680 (v3), https://arxiv.org/abs/2202.04680. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.BoundedVariation.Lattice
public import TauCeti.Analysis.BoundedVariation.Perimeter
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Variational Multiclass Segmentation Functional and Lifting Framework

This module formalizes the continuous variational multiclass segmentation model of
Gruber, Schwab, Court, Gizewski, and Haltmeier (`arXiv:2202.04680v3`), under standard Lean
axioms.

Given an open bounded domain `Ω` in a finite-dimensional real inner product space `E` (including
bounded Lipschitz domains in `ℝ²`) and `K` lifted feature channels `φ ∈ L^∞(Ω)^K`, the
segmentation model seeks `u ∈ BV(Ω)^K` in the admissible set
`𝔸 = {u ∈ BV(Ω)^K | u ≥ 0 ∧ ∑ k, u_k ≤ 1}` together with intensity prototypes
`(a, b) ∈ ℝ^K × ℝ^K` minimizing
`ℰ_{φ; λ}(u, a, b) = i_𝔸(u) + λ ∑ k, |u_k|_{TV} + 𝒟_φ(u, a, b)`.

## Main declarations

* `Papers.arxiv_2202_04680.liftFeatures`: feature-lifting step `(N1)` mapping an input image
  through `K` channel transforms into `L^∞(Ω)^K`.
* `Papers.arxiv_2202_04680.constBV`: constant functions in `BV(Ω)` on a bounded domain `Ω`.
* `Papers.arxiv_2202_04680.admissibleSet`: admissible tuple set `𝔸 ⊆ BV(Ω)^K`.
* `Papers.arxiv_2202_04680.admissibleIndicator`: `[0, ∞]`-valued indicator `i_𝔸`.
* `Papers.arxiv_2202_04680.tvRegularizer`: multichannel total variation `𝒬(u) = ∑ k, |u_k|_{TV}`.
* `Papers.arxiv_2202_04680.dataFidelity`: regional fitting term `𝒟_φ(u, a, b)`.
* `Papers.arxiv_2202_04680.segmentationEnergy`: full energy functional `ℰ_{φ; λ}(u, a, b)`.
* `Papers.arxiv_2202_04680.reducedEnergy`: reduced energy functional `ℛ_{φ, λ}(u)`.
* `Papers.arxiv_2202_04680.argmaxRegion`: assignment step `(N3)` partitioning `Ω` into `K + 1`
  class regions via `u_0 = 1 - ∑ k, u_k` and pointwise maximization.

## Source correspondence

* `main.tex`, Problem `\label{pr:segment}` and steps `\label{M1}`, `\label{M3}` (lines 189–213).
* `main.tex`, Section `\label{sec:problem}`, equations
  `\label{eq:func2}` and `\label{eq:func3}` (lines 270–301, 340–350).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04680

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

/-! ### Generic `argmin` sets on `ℝ` and `ℝ≥0∞` -/

/-- Set of global minimizers of a real-valued functional `f : α → ℝ`. -/
def argminReal {α : Type*} (f : α → ℝ) : Set α :=
  {x | ∀ y, f x ≤ f y}

theorem argminReal_def {α : Type*} (f : α → ℝ) :
    argminReal f = {x | ∀ y, f x ≤ f y} := by rfl

@[simp]
theorem mem_argminReal_iff {α : Type*} {f : α → ℝ} {x : α} :
    x ∈ argminReal f ↔ ∀ y, f x ≤ f y := by rfl

/-- Set of proper global minimizers of an extended-nonnegative functional `F : α → ℝ≥0∞`,
requiring `F x ≠ ∞` so infeasible points are excluded even if `F` were identically `∞`. -/
def argminENNReal {α : Type*} (F : α → ℝ≥0∞) : Set α :=
  {x | F x ≠ ∞ ∧ ∀ y, F x ≤ F y}

theorem argminENNReal_def {α : Type*} (F : α → ℝ≥0∞) :
    argminENNReal F = {x | F x ≠ ∞ ∧ ∀ y, F x ≤ F y} := by rfl

@[simp]
theorem mem_argminENNReal_iff {α : Type*} {F : α → ℝ≥0∞} {x : α} :
    x ∈ argminENNReal F ↔ F x ≠ ∞ ∧ ∀ y, F x ≤ F y := by rfl

theorem mem_argminENNReal_iff_forall_le {α : Type*} {F : α → ℝ≥0∞} {x x₀ : α}
    (hx₀ : F x₀ ≠ ∞) :
    x ∈ argminENNReal F ↔ ∀ y, F x ≤ F y := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  exact ((h x₀).trans_lt hx₀.lt_top).ne

theorem apply_eq_iInf_of_mem_argminENNReal {α : Type*} {F : α → ℝ≥0∞} {x : α}
    (hx : x ∈ argminENNReal F) :
    F x = ⨅ y, F y :=
  le_antisymm (le_iInf hx.2) (iInf_le F x)

/-! ### Planar Lipschitz domains, feature lifting `(N1)`, and single-channel fitting -/

/-- A Lipschitz domain `S` in `ℝ²` viewed as an open set `Opens (EuclideanSpace ℝ (Fin 2))`. -/
def planarLipschitzOpens (S : Set (EuclideanSpace ℝ (Fin 2)))
    (hLip : S.IsLipschitzDomain ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨S, hLip.isOpen⟩

@[simp]
theorem coe_planarLipschitzOpens (S : Set (EuclideanSpace ℝ (Fin 2)))
    (hLip : S.IsLipschitzDomain ℝ) :
    ((planarLipschitzOpens S hLip : Opens (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) = S := by rfl

section WeakMeasure

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {μ : Measure E} {Ω : Opens E}

/-- Evaluates `K` feature-enhancing transforms `Φ_k : F → L^∞(Ω)` on an input element `f : F`. -/
def liftFeatures {F : Type*} (μ : Measure E) (Ω : Opens E) {K : ℕ}
    (Φ : Fin K → F → Lp ℝ ∞ (μ.restrict Ω)) (f : F) :
    Fin K → Lp ℝ ∞ (μ.restrict Ω) :=
  fun k ↦ Φ k f

theorem liftFeatures_def {F : Type*} (μ : Measure E) (Ω : Opens E) {K : ℕ}
    (Φ : Fin K → F → Lp ℝ ∞ (μ.restrict Ω)) (f : F) :
    liftFeatures μ Ω Φ f = fun k ↦ Φ k f := by rfl

@[simp]
theorem liftFeatures_apply {F : Type*} (μ : Measure E) (Ω : Opens E) {K : ℕ}
    (Φ : Fin K → F → Lp ℝ ∞ (μ.restrict Ω)) (f : F) (k : Fin K) :
    liftFeatures μ Ω Φ f k = Φ k f := by rfl

/-- Single-channel regional fitting integral
`∫_{x ∈ Ω} ((a - φ(x))² u(x) + (b - φ(x))² (1 - u(x))) dμ(x)`. -/
def channelFidelity (μ : Measure E) (Ω : Opens E) (φ : E → ℝ) (u : E → ℝ) (a b : ℝ) : ℝ :=
  ∫ x in Ω, ((a - φ x) ^ 2 * u x + (b - φ x) ^ 2 * (1 - u x)) ∂μ

theorem channelFidelity_def (μ : Measure E) (Ω : Opens E) (φ : E → ℝ) (u : E → ℝ) (a b : ℝ) :
    channelFidelity μ Ω φ u a b =
      ∫ x in Ω, ((a - φ x) ^ 2 * u x + (b - φ x) ^ 2 * (1 - u x)) ∂μ := by rfl

theorem channelFidelity_nonneg_of_ae {φ u : E → ℝ} (a b : ℝ)
    (hu : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ u x ∧ u x ≤ 1) :
    0 ≤ channelFidelity μ Ω φ u a b := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hu] with x ⟨h0, h1⟩
  have h1' : 0 ≤ 1 - u x := sub_nonneg.mpr h1
  positivity

/-- An element `φ ∈ L^∞(Ω)` is bounded a.e. on `Ω` by `‖φ‖`. -/
theorem ae_abs_le_norm_lp_top (φ : Lp ℝ ∞ (μ.restrict Ω)) :
    ∀ᵐ x ∂μ.restrict Ω, |φ x| ≤ ‖φ‖ := by
  have htop : eLpNorm (φ : E → ℝ) ∞ (μ.restrict Ω) ≠ ∞ := Lp.eLpNorm_ne_top φ
  have hmeas : AEStronglyMeasurable (φ : E → ℝ) (μ.restrict Ω) := Lp.aestronglyMeasurable φ
  filter_upwards [ae_le_eLpNormEssSup (f := (φ : E → ℝ)) (μ := μ.restrict Ω)] with x hx
  rw [Lp.norm_def, eLpNorm_exponent_top hmeas]
  have hfin : eLpNormEssSup (φ : E → ℝ) (μ.restrict Ω) ≠ ∞ := by
    rwa [eLpNorm_exponent_top hmeas] at htop
  have hle := (ENNReal.toReal_le_toReal (eNorm_ne_top (x := (φ : E → ℝ) x)) hfin).mpr hx
  simpa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using hle

theorem integrableOn_sq_sub_mul_of_integrableOn (φ : Lp ℝ ∞ (μ.restrict Ω))
    {w : E → ℝ} (hw : IntegrableOn w Ω μ) (c : ℝ) :
    IntegrableOn (fun x ↦ (c - φ x) ^ 2 * w x) Ω μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ (c - φ x) ^ 2) (μ.restrict Ω) :=
    ((aestronglyMeasurable_const.sub (Lp.aestronglyMeasurable φ)).pow 2)
  have hbdd : ∀ᵐ x ∂μ.restrict Ω, ‖(c - φ x) ^ 2‖ ≤ (|c| + ‖φ‖) ^ 2 := by
    filter_upwards [ae_abs_le_norm_lp_top φ] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle : |c - φ x| ≤ |c| + ‖φ‖ := by
      have h1 := abs_sub c (φ x)
      linarith
    nlinarith [abs_nonneg (c - φ x), sq_abs (c - φ x)]
  exact Integrable.bdd_mul hw hmeas hbdd

end WeakMeasure

section GeneralMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E}

/-- Componentwise `L¹(Ω)` norm `∑ k, ‖u_k‖_{L¹(Ω)}` on `BV(Ω)^K`. -/
def bvTupleL1Norm {K : ℕ} (u : Fin K → BV μ Ω) : ℝ :=
  ∑ k, ‖(u k).toL1‖

theorem bvTupleL1Norm_def {K : ℕ} (u : Fin K → BV μ Ω) :
    bvTupleL1Norm u = ∑ k, ‖(u k).toL1‖ := by rfl

@[simp]
theorem bvTupleL1Norm_zero {K : ℕ} :
    bvTupleL1Norm (0 : Fin K → BV μ Ω) = 0 := by
  simp [bvTupleL1Norm, BV.toL1_zero]

theorem bvTupleL1Norm_nonneg {K : ℕ} (u : Fin K → BV μ Ω) :
    0 ≤ bvTupleL1Norm u :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

theorem tendsto_bvTupleL1Norm_sub_zero_iff {ι : Type*} {l : Filter ι} {K : ℕ}
    {u : ι → Fin K → BV μ Ω} {v : Fin K → BV μ Ω} :
    Tendsto (fun i ↦ bvTupleL1Norm (u i - v)) l (𝓝 0) ↔
      ∀ k, Tendsto (fun i ↦ (u i k).toL1) l (𝓝 (v k).toL1) := by
  constructor
  · intro h k
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) h
    have hsub : (u i k).toL1 - (v k).toL1 = (u i k - v k).toL1 := (BV.toL1_sub _ _).symm
    rw [hsub]
    exact Finset.single_le_sum (fun j _ ↦ norm_nonneg ((u i j - v j).toL1)) (Finset.mem_univ k)
  · intro h
    have hsum : ∀ s : Finset (Fin K),
        Tendsto (fun i ↦ ∑ k ∈ s, ‖(u i k).toL1 - (v k).toL1‖) l (𝓝 0) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using tendsto_const_nhds
      | @insert a s ha ih =>
        have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp (h a)).add ih
        simpa [Finset.sum_insert ha] using h1
    simpa [bvTupleL1Norm, ← BV.toL1_sub] using hsum Finset.univ

/-! ### Admissible set `𝔸`, indicator `i_𝔸`, regularizer `𝒬`, and data fidelity `𝒟_φ` -/

/-- Admissible segmentation set
`𝔸 = {u ∈ BV(Ω)^K | (∀ k, 0 ≤ u_k) ∧ ∑ k, u_k ≤ 1}` (a.e. on `Ω`). -/
def admissibleSet (μ : Measure E) (Ω : Opens E) (K : ℕ) : Set (Fin K → BV μ Ω) :=
  {u | (∀ k, 0 ≤ u k) ∧ ∀ᵐ x ∂μ.restrict Ω, ∑ k, (u k : E → ℝ) x ≤ 1}

theorem admissibleSet_def (μ : Measure E) (Ω : Opens E) (K : ℕ) :
    admissibleSet μ Ω K =
      {u | (∀ k, 0 ≤ u k) ∧ ∀ᵐ x ∂μ.restrict Ω, ∑ k, (u k : E → ℝ) x ≤ 1} := by rfl

theorem mem_admissibleSet_iff {K : ℕ} {u : Fin K → BV μ Ω} :
    u ∈ admissibleSet μ Ω K ↔
      (∀ k, 0 ≤ u k) ∧ ∀ᵐ x ∂μ.restrict Ω, ∑ k, (u k : E → ℝ) x ≤ 1 := by rfl

private theorem bv_smul_nonneg {c : ℝ} (hc : 0 ≤ c) {w : BV μ Ω} (hw : 0 ≤ w) :
    0 ≤ c • w := by
  rw [← BV.coeFn_le]
  have hw' := (BV.coeFn_le (u := 0) (v := w)).mpr hw
  filter_upwards [BV.coeFn_zero, BV.coeFn_smul c w, hw'] with x hx0 hxs hxw
  rw [hx0] at hxw ⊢
  rw [hxs]
  exact mul_nonneg hc hxw

private theorem bv_add_nonneg {w₁ w₂ : BV μ Ω} (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) :
    0 ≤ w₁ + w₂ := by
  rw [← BV.coeFn_le]
  have h₁' := (BV.coeFn_le (u := 0) (v := w₁)).mpr h₁
  have h₂' := (BV.coeFn_le (u := 0) (v := w₂)).mpr h₂
  filter_upwards [BV.coeFn_zero, BV.coeFn_add w₁ w₂, h₁', h₂'] with x hx0 hadd hx₁ hx₂
  rw [hx0] at hx₁ hx₂ ⊢
  rw [hadd, Pi.add_apply]
  exact add_nonneg hx₁ hx₂

private theorem ae_bv_linear_comb (a b : ℝ) (u v : BV μ Ω) :
    ∀ᵐ x ∂μ.restrict Ω,
      ((a • u + b • v : BV μ Ω) : E → ℝ) x = a * (u : E → ℝ) x + b * (v : E → ℝ) x := by
  filter_upwards [BV.coeFn_add (a • u) (b • v), BV.coeFn_smul a u, BV.coeFn_smul b v] with
    x hadd ha hb
  rw [hadd, Pi.add_apply, ha, hb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

private theorem ae_finset_sum_coeFn {K : ℕ} (s : Finset (Fin K)) (u : Fin K → BV μ Ω) :
    ∀ᵐ x ∂μ.restrict Ω,
      ((∑ k ∈ s, u k : BV μ Ω) : E → ℝ) x = ∑ k ∈ s, (u k : E → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [BV.coeFn_zero (μ := μ) (Ω := Ω)] with x hx
    simpa using hx
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [BV.coeFn_add (u a) (∑ k ∈ s, u k), ih] with x hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

@[simp]
theorem zero_mem_admissibleSet (K : ℕ) :
    (0 : Fin K → BV μ Ω) ∈ admissibleSet μ Ω K := by
  refine ⟨fun _ ↦ BV.toL1_le_toL1.mp le_rfl, ?_⟩
  filter_upwards [BV.coeFn_zero (μ := μ) (Ω := Ω)] with x hx
  have hval : ((0 : BV μ Ω) : E → ℝ) x = 0 := hx
  change ∑ k : Fin K, (((0 : Fin K → BV μ Ω) k : BV μ Ω) : E → ℝ) x ≤ 1
  simp_rw [Pi.zero_apply, hval]
  simp

theorem admissibleSet_nonempty (K : ℕ) :
    (admissibleSet μ Ω K).Nonempty :=
  ⟨0, zero_mem_admissibleSet K⟩

theorem ae_nonneg_and_le_one_of_mem_admissibleSet {K : ℕ} {u : Fin K → BV μ Ω}
    (hu : u ∈ admissibleSet μ Ω K) (k : Fin K) :
    ∀ᵐ x ∂μ.restrict Ω, 0 ≤ (u k : E → ℝ) x ∧ (u k : E → ℝ) x ≤ 1 := by
  have h0 : ∀ j : Fin K, ∀ᵐ x ∂μ.restrict Ω, 0 ≤ (u j : E → ℝ) x := by
    intro j
    have hj := (BV.coeFn_le (u := 0) (v := u j)).mpr (hu.1 j)
    filter_upwards [BV.coeFn_zero, hj] with x hx0 hxj
    rw [hx0] at hxj
    exact hxj
  rw [← eventually_all] at h0
  filter_upwards [h0, hu.2] with x hx0 hsum
  refine ⟨hx0 k, ?_⟩
  exact (Finset.single_le_sum (fun j _ ↦ hx0 j) (Finset.mem_univ k)).trans hsum

theorem convex_admissibleSet (K : ℕ) :
    Convex ℝ (admissibleSet μ Ω K) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun k ↦ bv_add_nonneg (bv_smul_nonneg ha (hu.1 k)) (bv_smul_nonneg hb (hv.1 k)), ?_⟩
  have hadd : ∀ k : Fin K, ∀ᵐ x ∂μ.restrict Ω,
      (((a • u + b • v) k : BV μ Ω) : E → ℝ) x = a * (u k : E → ℝ) x + b * (v k : E → ℝ) x :=
    fun k ↦ ae_bv_linear_comb a b (u k) (v k)
  rw [← eventually_all] at hadd
  filter_upwards [hadd, hu.2, hv.2] with x hx hux hvx
  have hsum : ∑ k, (((a • u + b • v) k : BV μ Ω) : E → ℝ) x =
      a * (∑ k, (u k : E → ℝ) x) + b * (∑ k, (v k : E → ℝ) x) := by
    simp_rw [hx, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left hux ha, mul_le_mul_of_nonneg_left hvx hb]

/-- Extended-nonnegative indicator `i_𝔸 : BV(Ω)^K → [0, ∞]`, equal to `0` on `𝔸` and `∞`
outside `𝔸`. -/
def admissibleIndicator {K : ℕ} (u : Fin K → BV μ Ω) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (u ∈ admissibleSet μ Ω K) (Classical.propDecidable _) 0 ∞

theorem admissibleIndicator_def {K : ℕ} (u : Fin K → BV μ Ω) :
    admissibleIndicator u =
      @ite ℝ≥0∞ (u ∈ admissibleSet μ Ω K) (Classical.propDecidable _) 0 ∞ := by rfl

@[simp]
theorem admissibleIndicator_of_mem {K : ℕ} {u : Fin K → BV μ Ω}
    (hu : u ∈ admissibleSet μ Ω K) :
    admissibleIndicator u = 0 := by
  classical
  simp [admissibleIndicator, hu]

@[simp]
theorem admissibleIndicator_of_notMem {K : ℕ} {u : Fin K → BV μ Ω}
    (hu : u ∉ admissibleSet μ Ω K) :
    admissibleIndicator u = ∞ := by
  classical
  simp [admissibleIndicator, hu]

@[simp]
theorem admissibleIndicator_eq_top_iff {K : ℕ} {u : Fin K → BV μ Ω} :
    admissibleIndicator u = ∞ ↔ u ∉ admissibleSet μ Ω K := by
  classical
  by_cases hu : u ∈ admissibleSet μ Ω K <;> simp [admissibleIndicator, hu]

@[simp]
theorem admissibleIndicator_lt_top_iff {K : ℕ} {u : Fin K → BV μ Ω} :
    admissibleIndicator u < ∞ ↔ u ∈ admissibleSet μ Ω K := by
  classical
  by_cases hu : u ∈ admissibleSet μ Ω K <;> simp [admissibleIndicator, hu]

/-- Multichannel total variation regularizer `𝒬(u) = ∑ k, |u_k|_{TV}`. -/
def tvRegularizer {K : ℕ} (u : Fin K → BV μ Ω) : ℝ :=
  ∑ k, (totalVariationOn μ Ω (u k)).toReal

theorem tvRegularizer_def {K : ℕ} (u : Fin K → BV μ Ω) :
    tvRegularizer u = ∑ k, (totalVariationOn μ Ω (u k)).toReal := by rfl

@[simp]
theorem tvRegularizer_zero {K : ℕ} :
    tvRegularizer (0 : Fin K → BV μ Ω) = 0 := by
  rw [tvRegularizer]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hz : totalVariationOn μ Ω (((0 : Fin K → BV μ Ω) k : BV μ Ω) : E → ℝ) = 0 :=
    (totalVariationOn_congr_ae BV.coeFn_zero).trans totalVariationOn_zero
  rw [hz, ENNReal.toReal_zero]

theorem tvRegularizer_nonneg {K : ℕ} (u : Fin K → BV μ Ω) :
    0 ≤ tvRegularizer u :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

theorem ofReal_tvRegularizer {K : ℕ} (u : Fin K → BV μ Ω) :
    ENNReal.ofReal (tvRegularizer u) = ∑ k, totalVariationOn μ Ω (u k) := by
  rw [tvRegularizer, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact ENNReal.ofReal_toReal (u k).totalVariationOn_lt_top.ne

theorem convexOn_tvRegularizer (K : ℕ) :
    ConvexOn ℝ Set.univ (tvRegularizer (μ := μ) (Ω := Ω) (K := K)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  simp only [tvRegularizer, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcongr : (((a • u + b • v) k : BV μ Ω) : E → ℝ) =ᵐ[μ.restrict Ω]
      a • (u k : E → ℝ) + b • (v k : E → ℝ) :=
    ae_bv_linear_comb a b (u k) (v k)
  have htv : totalVariationOn μ Ω ((a • u + b • v) k) ≤
      ENNReal.ofReal a * totalVariationOn μ Ω (u k) +
        ENNReal.ofReal b * totalVariationOn μ Ω (v k) := by
    rw [totalVariationOn_congr_ae hcongr]
    have hloc : LocallyIntegrableOn (a • (u k : E → ℝ)) Ω μ :=
      IntegrableOn.locallyIntegrableOn ((u k).integrableOn.smul a)
    calc
      totalVariationOn μ Ω (a • (u k : E → ℝ) + b • (v k : E → ℝ))
          ≤ totalVariationOn μ Ω (a • (u k : E → ℝ)) +
              totalVariationOn μ Ω (b • (v k : E → ℝ)) :=
            totalVariationOn_add_le hloc
      _ = ENNReal.ofReal a * totalVariationOn μ Ω (u k) +
            ENNReal.ofReal b * totalVariationOn μ Ω (v k) := by
          rw [totalVariationOn_smul_of_nonneg ha, totalVariationOn_smul_of_nonneg hb]
  have hfin₁ : ENNReal.ofReal a * totalVariationOn μ Ω (u k) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (u k).totalVariationOn_lt_top.ne
  have hfin₂ : ENNReal.ofReal b * totalVariationOn μ Ω (v k) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (v k).totalVariationOn_lt_top.ne
  have hfin_lhs : totalVariationOn μ Ω ((a • u + b • v) k) ≠ ∞ :=
    ((a • u + b • v) k).totalVariationOn_lt_top.ne
  have hle := (ENNReal.toReal_le_toReal hfin_lhs (ENNReal.add_ne_top.mpr ⟨hfin₁, hfin₂⟩)).mpr htv
  simpa [ENNReal.toReal_add hfin₁ hfin₂, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb] using hle

/-- Multichannel regional data fidelity `𝒟_φ(u, a, b) = ∑ k, channelFidelity μ Ω (φ k) (u k)
(a k) (b k)` for `K` feature channels `φ ∈ L^∞(Ω)^K`. -/
def dataFidelity {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (u : Fin K → BV μ Ω)
    (a b : Fin K → ℝ) : ℝ :=
  ∑ k, channelFidelity μ Ω (φ k) (u k) (a k) (b k)

theorem dataFidelity_def {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (u : Fin K → BV μ Ω)
    (a b : Fin K → ℝ) :
    dataFidelity φ u a b = ∑ k, channelFidelity μ Ω (φ k) (u k) (a k) (b k) := by rfl

theorem dataFidelity_nonneg_of_mem_admissibleSet {K : ℕ}
    (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) {u : Fin K → BV μ Ω}
    (hu : u ∈ admissibleSet μ Ω K) (a b : Fin K → ℝ) :
    0 ≤ dataFidelity φ u a b :=
  Finset.sum_nonneg fun k _ ↦
    channelFidelity_nonneg_of_ae (a k) (b k) (ae_nonneg_and_le_one_of_mem_admissibleSet hu k)

/-! ### Full energy `ℰ_{φ; λ}` and reduced energy `ℛ_{φ, λ}` -/

/-- Full segmentation energy functional `ℰ_{φ; λ}(u, a, b) : BV(Ω)^K × ℝ^{2K} → [0, ∞]`,
given by `i_𝔸(u) + λ 𝒬(u) + 𝒟_φ(u, a, b)` (stored in `[0, ∞]` via `ENNReal.ofReal`). -/
def segmentationEnergy {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (lam : ℝ)
    (u : Fin K → BV μ Ω) (a b : Fin K → ℝ) : ℝ≥0∞ :=
  admissibleIndicator u + ENNReal.ofReal (lam * tvRegularizer u) +
    ENNReal.ofReal (dataFidelity φ u a b)

theorem segmentationEnergy_def {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (lam : ℝ)
    (u : Fin K → BV μ Ω) (a b : Fin K → ℝ) :
    segmentationEnergy φ lam u a b =
      admissibleIndicator u + ENNReal.ofReal (lam * tvRegularizer u) +
        ENNReal.ofReal (dataFidelity φ u a b) := by rfl

theorem segmentationEnergy_of_mem {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) {lam : ℝ}
    (hlam : 0 ≤ lam) {u : Fin K → BV μ Ω} (hu : u ∈ admissibleSet μ Ω K) (a b : Fin K → ℝ) :
    segmentationEnergy φ lam u a b =
      ENNReal.ofReal (lam * tvRegularizer u + dataFidelity φ u a b) := by
  rw [segmentationEnergy, admissibleIndicator_of_mem hu, zero_add,
    ENNReal.ofReal_add (mul_nonneg hlam (tvRegularizer_nonneg u))
      (dataFidelity_nonneg_of_mem_admissibleSet φ hu a b)]

@[simp]
theorem segmentationEnergy_of_notMem {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (lam : ℝ)
    {u : Fin K → BV μ Ω} (hu : u ∉ admissibleSet μ Ω K) (a b : Fin K → ℝ) :
    segmentationEnergy φ lam u a b = ∞ := by
  simp [segmentationEnergy, admissibleIndicator_of_notMem hu]

@[simp]
theorem segmentationEnergy_lt_top_iff {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (lam : ℝ)
    {u : Fin K → BV μ Ω} {a b : Fin K → ℝ} :
    segmentationEnergy φ lam u a b < ∞ ↔ u ∈ admissibleSet μ Ω K := by
  by_cases hu : u ∈ admissibleSet μ Ω K
  · refine ⟨fun _ ↦ hu, fun _ ↦ ?_⟩
    rw [segmentationEnergy, admissibleIndicator_of_mem hu, zero_add]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  · refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim (hu h)⟩
    rw [segmentationEnergy_of_notMem φ lam hu] at h
    exact lt_irrefl _ h

/-- Effective domain `{p | ℰ_{φ; λ}(p) < ∞} = 𝔸 × ℝ^K × ℝ^K`. -/
theorem dom_segmentationEnergy_eq {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (lam : ℝ) :
    {p : (Fin K → BV μ Ω) × (Fin K → ℝ) × (Fin K → ℝ) |
      segmentationEnergy φ lam p.1 p.2.1 p.2.2 < ∞} =
      admissibleSet μ Ω K ×ˢ Set.univ := by
  ext ⟨u, a, b⟩
  simp

/-- Reduced segmentation energy functional `ℛ_{φ, λ} : BV(Ω)^K → [0, ∞]`, equal to
`λ 𝒬(u) + inf_{(a, b)} 𝒟_φ(u, a, b)` for `u ∈ 𝔸` and `∞` outside `𝔸`. -/
def reducedEnergy {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (lam : ℝ)
    (u : Fin K → BV μ Ω) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (u ∈ admissibleSet μ Ω K) (Classical.propDecidable _)
    (ENNReal.ofReal (lam * tvRegularizer u) +
      ⨅ p : (Fin K → ℝ) × (Fin K → ℝ), ENNReal.ofReal (dataFidelity φ u p.1 p.2))
    ∞

theorem reducedEnergy_def {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (lam : ℝ)
    (u : Fin K → BV μ Ω) :
    reducedEnergy φ lam u =
      @ite ℝ≥0∞ (u ∈ admissibleSet μ Ω K) (Classical.propDecidable _)
        (ENNReal.ofReal (lam * tvRegularizer u) +
          ⨅ p : (Fin K → ℝ) × (Fin K → ℝ), ENNReal.ofReal (dataFidelity φ u p.1 p.2))
        ∞ := by rfl

theorem reducedEnergy_of_mem {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (lam : ℝ)
    {u : Fin K → BV μ Ω} (hu : u ∈ admissibleSet μ Ω K) :
    reducedEnergy φ lam u =
      ENNReal.ofReal (lam * tvRegularizer u) +
        ⨅ p : (Fin K → ℝ) × (Fin K → ℝ), ENNReal.ofReal (dataFidelity φ u p.1 p.2) := by
  classical
  simp [reducedEnergy, hu]

@[simp]
theorem reducedEnergy_of_notMem {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (lam : ℝ)
    {u : Fin K → BV μ Ω} (hu : u ∉ admissibleSet μ Ω K) :
    reducedEnergy φ lam u = ∞ := by
  classical
  simp [reducedEnergy, hu]

@[simp]
theorem reducedEnergy_lt_top_iff {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (lam : ℝ)
    {u : Fin K → BV μ Ω} :
    reducedEnergy φ lam u < ∞ ↔ u ∈ admissibleSet μ Ω K := by
  by_cases hu : u ∈ admissibleSet μ Ω K
  · refine ⟨fun _ ↦ hu, fun _ ↦ ?_⟩
    rw [reducedEnergy_of_mem φ lam hu]
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ?_⟩
    exact (iInf_le _ ((0, 0) : (Fin K → ℝ) × (Fin K → ℝ))).trans_lt ENNReal.ofReal_lt_top
  · refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim (hu h)⟩
    rw [reducedEnergy_of_notMem φ lam hu] at h
    exact lt_irrefl _ h

theorem reducedEnergy_eq_iInf_segmentationEnergy {K : ℕ}
    (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (lam : ℝ) (u : Fin K → BV μ Ω) :
    reducedEnergy φ lam u =
      ⨅ p : (Fin K → ℝ) × (Fin K → ℝ), segmentationEnergy φ lam u p.1 p.2 := by
  by_cases hu : u ∈ admissibleSet μ Ω K
  · rw [reducedEnergy_of_mem φ lam hu]
    have hconst : ∀ p : (Fin K → ℝ) × (Fin K → ℝ),
        segmentationEnergy φ lam u p.1 p.2 =
          ENNReal.ofReal (lam * tvRegularizer u) + ENNReal.ofReal (dataFidelity φ u p.1 p.2) := by
      intro p
      simp [segmentationEnergy, admissibleIndicator_of_mem hu]
    simp_rw [hconst]
    exact ENNReal.add_iInf (a := ENNReal.ofReal (lam * tvRegularizer u))
      (f := fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ ENNReal.ofReal (dataFidelity φ u p.1 p.2))
  · simp [reducedEnergy_of_notMem φ lam hu, segmentationEnergy_of_notMem φ lam hu]

theorem reducedEnergy_le_segmentationEnergy {K : ℕ}
    (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (lam : ℝ)
    (u : Fin K → BV μ Ω) (a b : Fin K → ℝ) :
    reducedEnergy φ lam u ≤ segmentationEnergy φ lam u a b := by
  rw [reducedEnergy_eq_iInf_segmentationEnergy]
  exact iInf_le _ (a, b)

theorem argmin_reducedEnergy_subset_admissibleSet {K : ℕ}
    (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (lam : ℝ) :
    argminENNReal (reducedEnergy φ lam) ⊆ admissibleSet μ Ω K := by
  intro u hu
  exact (reducedEnergy_lt_top_iff φ lam).mp hu.1.lt_top

/-! ### Assignment step `(N3)`: background channel `u_0` and pointwise maximization -/

/-- Extended `(K + 1)`-channel profile `u_0, u_1, ..., u_K` on `Ω`, where index `0` is the
background channel `u_0(x) = 1 - ∑_{k = 1}^K u_k(x)` and `Fin.succ k` is `u_k(x)`. -/
def extendedChannel {K : ℕ} (u : Fin K → BV μ Ω) : Fin (K + 1) → E → ℝ :=
  Fin.cases (fun x ↦ 1 - ∑ k, (u k : E → ℝ) x) (fun k x ↦ (u k : E → ℝ) x)

theorem extendedChannel_def {K : ℕ} (u : Fin K → BV μ Ω) :
    extendedChannel u =
      Fin.cases (fun x ↦ 1 - ∑ k, (u k : E → ℝ) x) (fun k x ↦ (u k : E → ℝ) x) := by rfl

@[simp]
theorem extendedChannel_zero {K : ℕ} (u : Fin K → BV μ Ω) (x : E) :
    extendedChannel u 0 x = 1 - ∑ k, (u k : E → ℝ) x := by rfl

@[simp]
theorem extendedChannel_succ {K : ℕ} (u : Fin K → BV μ Ω) (k : Fin K) (x : E) :
    extendedChannel u k.succ x = (u k : E → ℝ) x := by rfl

@[simp]
theorem sum_extendedChannel {K : ℕ} (u : Fin K → BV μ Ω) (x : E) :
    ∑ j : Fin (K + 1), extendedChannel u j x = 1 := by
  rw [Fin.sum_univ_succ]
  simp

/-- Class assignment region `Σ_j` consisting of all `x ∈ Ω` at which channel `j` attains the
maximum among `u_0(x), ..., u_K(x)`. -/
def argmaxRegion {K : ℕ} (u : Fin K → BV μ Ω) (j : Fin (K + 1)) : Set E :=
  {x ∈ (Ω : Set E) | ∀ l : Fin (K + 1), extendedChannel u l x ≤ extendedChannel u j x}

theorem argmaxRegion_def {K : ℕ} (u : Fin K → BV μ Ω) (j : Fin (K + 1)) :
    argmaxRegion u j =
      {x ∈ (Ω : Set E) | ∀ l : Fin (K + 1), extendedChannel u l x ≤ extendedChannel u j x} := by
  rfl

@[simp]
theorem iUnion_argmaxRegion {K : ℕ} (u : Fin K → BV μ Ω) :
    ⋃ j : Fin (K + 1), argmaxRegion u j = (Ω : Set E) := by
  ext x
  simp only [mem_iUnion, argmaxRegion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hx, _⟩
    exact hx
  · intro hx
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun l ↦ extendedChannel u l x)
      Finset.univ_nonempty
    exact ⟨j, hx, fun l ↦ hj l (Finset.mem_univ l)⟩

end GeneralMeasure

/-! ### Bounded-domain `BV(Ω)` constants and bi-convexity -/

section BoundedDomain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} [BorelSpace E]

/-- A constant function `x ↦ c` belongs to `BV(Ω)` on any bounded open set `Ω`. -/
theorem memBV_const (hΩ : Bornology.IsBounded (Ω : Set E)) (c : ℝ) :
    MemBV μ Ω (fun _ ↦ c) := by
  rw [memBV_iff]
  refine ⟨integrableOn_const (hs := hΩ.measure_lt_top.ne), ?_⟩
  rw [totalVariationOn_const]
  exact ENNReal.zero_lt_top

/-- Constant function `c` viewed as an element of `BV(Ω)` on a bounded open set `Ω`. -/
def constBV (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)
    (hΩ : Bornology.IsBounded (Ω : Set E)) (c : ℝ) : BV μ Ω :=
  BV.ofFunction (fun _ ↦ c) (memBV_const hΩ c)

theorem constBV_def (hΩ : Bornology.IsBounded (Ω : Set E)) (c : ℝ) :
    constBV μ Ω hΩ c = BV.ofFunction (fun _ ↦ c) (memBV_const hΩ c) := by rfl

theorem coeFn_constBV (hΩ : Bornology.IsBounded (Ω : Set E)) (c : ℝ) :
    (constBV μ Ω hΩ c : E → ℝ) =ᵐ[μ.restrict Ω] fun _ ↦ c :=
  BV.coeFn_ofFunction (fun _ ↦ c) (memBV_const hΩ c)

@[simp]
theorem totalVariationOn_constBV (hΩ : Bornology.IsBounded (Ω : Set E)) (c : ℝ) :
    totalVariationOn μ Ω (constBV μ Ω hΩ c) = 0 := by
  rw [constBV, BV.totalVariationOn_ofFunction, totalVariationOn_const]

@[simp]
theorem constBV_zero (hΩ : Bornology.IsBounded (Ω : Set E)) :
    constBV μ Ω hΩ 0 = 0 := by
  apply BV.ext
  exact (coeFn_constBV hΩ 0).trans BV.coeFn_zero.symm

theorem constBV_nonneg {c : ℝ} (hΩ : Bornology.IsBounded (Ω : Set E)) (hc : 0 ≤ c) :
    0 ≤ constBV μ Ω hΩ c := by
  rw [← BV.coeFn_le]
  filter_upwards [BV.coeFn_zero, coeFn_constBV hΩ c] with x hx0 hxc
  rw [hx0, hxc]
  exact hc

theorem mem_admissibleSet_iff_le_constBV (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    {u : Fin K → BV μ Ω} :
    u ∈ admissibleSet μ Ω K ↔
      (∀ k, 0 ≤ u k) ∧ ∑ k, u k ≤ constBV μ Ω hΩ 1 := by
  rw [mem_admissibleSet_iff, ← BV.coeFn_le]
  refine and_congr_right' ?_
  constructor
  · intro h
    filter_upwards [ae_finset_sum_coeFn Finset.univ u, coeFn_constBV hΩ 1, h] with x hs h1 hx
    rw [hs, h1]
    exact hx
  · intro h
    filter_upwards [ae_finset_sum_coeFn Finset.univ u, coeFn_constBV hΩ 1, h] with x hs h1 hx
    rw [hs, h1] at hx
    exact hx

/-- The constant segmentation tuple `u_k = 1 / K` belongs to `𝔸` on any bounded open set `Ω`. -/
theorem uniform_mem_admissibleSet (hΩ : Bornology.IsBounded (Ω : Set E)) (K : ℕ) :
    (fun _ : Fin K ↦ constBV μ Ω hΩ (1 / (K : ℝ))) ∈ admissibleSet μ Ω K := by
  refine ⟨fun _ ↦ constBV_nonneg hΩ (by positivity), ?_⟩
  filter_upwards [coeFn_constBV hΩ (1 / (K : ℝ))] with x hx
  simp only [hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hK : K = 0
  · simp [hK]
  · have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
    rw [mul_one_div_cancel hK']

theorem integrableOn_channelFidelity_integrand (hΩ : Bornology.IsBounded (Ω : Set E))
    (φ : Lp ℝ ∞ (μ.restrict Ω)) (u : BV μ Ω) (a b : ℝ) :
    IntegrableOn (fun x ↦ (a - φ x) ^ 2 * (u : E → ℝ) x + (b - φ x) ^ 2 * (1 - (u : E → ℝ) x))
      Ω μ := by
  have hu : IntegrableOn (u : E → ℝ) Ω μ := u.integrableOn
  have h1u : IntegrableOn (fun x ↦ 1 - (u : E → ℝ) x) Ω μ :=
    (integrableOn_const (hs := hΩ.measure_lt_top.ne)).sub hu
  exact (integrableOn_sq_sub_mul_of_integrableOn φ hu a).add
    (integrableOn_sq_sub_mul_of_integrableOn φ h1u b)

/-- Bi-convexity part 1: for fixed `(a, b) ∈ ℝ^K × ℝ^K`, `u ↦ 𝒟_φ(u, a, b)` is affine (hence
convex) on `BV(Ω)^K`. -/
theorem convexOn_dataFidelity_fst (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (a b : Fin K → ℝ) :
    ConvexOn ℝ Set.univ (fun u ↦ dataFidelity φ u a b) := by
  refine ⟨convex_univ, fun u _ v _ s t _ _ hst ↦ ?_⟩
  simp only [dataFidelity, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let fu : E → ℝ := fun x ↦
    (a k - φ k x) ^ 2 * (u k : E → ℝ) x + (b k - φ k x) ^ 2 * (1 - (u k : E → ℝ) x)
  let fv : E → ℝ := fun x ↦
    (a k - φ k x) ^ 2 * (v k : E → ℝ) x + (b k - φ k x) ^ 2 * (1 - (v k : E → ℝ) x)
  have hcongr : ∀ᵐ x ∂μ.restrict Ω,
      (a k - φ k x) ^ 2 * (((s • u + t • v) k : BV μ Ω) : E → ℝ) x +
          (b k - φ k x) ^ 2 * (1 - (((s • u + t • v) k : BV μ Ω) : E → ℝ) x) =
        s * fu x + t * fv x := by
    filter_upwards [ae_bv_linear_comb s t (u k) (v k)] with x hx
    dsimp only [fu, fv]
    have hval : (((s • u + t • v) k : BV μ Ω) : E → ℝ) x =
        s * (u k : E → ℝ) x + t * (v k : E → ℝ) x := hx
    rw [hval]
    have h1 : (1 : ℝ) = s + t := hst.symm
    calc
      (a k - φ k x) ^ 2 * (s * (u k : E → ℝ) x + t * (v k : E → ℝ) x) +
          (b k - φ k x) ^ 2 * (1 - (s * (u k : E → ℝ) x + t * (v k : E → ℝ) x))
          = (a k - φ k x) ^ 2 * (s * (u k : E → ℝ) x + t * (v k : E → ℝ) x) +
              (b k - φ k x) ^ 2 * ((s + t) - (s * (u k : E → ℝ) x + t * (v k : E → ℝ) x)) := by
            rw [← h1]
      _ = s * ((a k - φ k x) ^ 2 * (u k : E → ℝ) x + (b k - φ k x) ^ 2 * (1 - (u k : E → ℝ) x)) +
            t * ((a k - φ k x) ^ 2 * (v k : E → ℝ) x +
              (b k - φ k x) ^ 2 * (1 - (v k : E → ℝ) x)) := by
            ring
  have hint_u : IntegrableOn (fun x ↦ s * fu x) Ω μ :=
    (integrableOn_channelFidelity_integrand hΩ (φ k) (u k) (a k) (b k)).const_mul s
  have hint_v : IntegrableOn (fun x ↦ t * fv x) Ω μ :=
    (integrableOn_channelFidelity_integrand hΩ (φ k) (v k) (a k) (b k)).const_mul t
  rw [channelFidelity, integral_congr_ae hcongr, integral_add hint_u hint_v,
    integral_const_mul, integral_const_mul]
  rfl

/-- Bi-convexity part 2: for fixed `u ∈ 𝔸`, `(a, b) ↦ 𝒟_φ(u, a, b)` is convex on `ℝ^K × ℝ^K`. -/
theorem convexOn_dataFidelity_snd (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) {u : Fin K → BV μ Ω}
    (hu : u ∈ admissibleSet μ Ω K) :
    ConvexOn ℝ Set.univ (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ dataFidelity φ u p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ s t hs ht hst ↦ ?_⟩
  simp only [dataFidelity, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let gp : E → ℝ := fun x ↦
    (p.1 k - φ k x) ^ 2 * (u k : E → ℝ) x + (p.2 k - φ k x) ^ 2 * (1 - (u k : E → ℝ) x)
  let gq : E → ℝ := fun x ↦
    (q.1 k - φ k x) ^ 2 * (u k : E → ℝ) x + (q.2 k - φ k x) ^ 2 * (1 - (u k : E → ℝ) x)
  have hint_lhs : IntegrableOn
      (fun x ↦ ((s • p + t • q).1 k - φ k x) ^ 2 * (u k : E → ℝ) x +
        ((s • p + t • q).2 k - φ k x) ^ 2 * (1 - (u k : E → ℝ) x)) Ω μ :=
    integrableOn_channelFidelity_integrand hΩ (φ k) (u k)
      ((s • p + t • q).1 k) ((s • p + t • q).2 k)
  have hint_p : IntegrableOn (fun x ↦ s * gp x) Ω μ :=
    (integrableOn_channelFidelity_integrand hΩ (φ k) (u k) (p.1 k) (p.2 k)).const_mul s
  have hint_q : IntegrableOn (fun x ↦ t * gq x) Ω μ :=
    (integrableOn_channelFidelity_integrand hΩ (φ k) (u k) (q.1 k) (q.2 k)).const_mul t
  change channelFidelity μ Ω (φ k) (u k) ((s • p + t • q).1 k) ((s • p + t • q).2 k) ≤
    s * ∫ x in Ω, gp x ∂μ + t * ∫ x in Ω, gq x ∂μ
  rw [channelFidelity, ← integral_const_mul, ← integral_const_mul, ← integral_add hint_p hint_q]
  refine integral_mono_ae hint_lhs (hint_p.add hint_q) ?_
  filter_upwards [ae_nonneg_and_le_one_of_mem_admissibleSet hu k] with x ⟨hx0, hx1⟩
  dsimp only [gp, gq]
  change (s * p.1 k + t * q.1 k - φ k x) ^ 2 * (u k : E → ℝ) x +
      (s * p.2 k + t * q.2 k - φ k x) ^ 2 * (1 - (u k : E → ℝ) x) ≤
    s * ((p.1 k - φ k x) ^ 2 * (u k : E → ℝ) x + (p.2 k - φ k x) ^ 2 * (1 - (u k : E → ℝ) x)) +
      t * ((q.1 k - φ k x) ^ 2 * (u k : E → ℝ) x + (q.2 k - φ k x) ^ 2 * (1 - (u k : E → ℝ) x))
  have ht_eq : t = 1 - s := by linarith
  have hsq1 : (s * p.1 k + t * q.1 k - φ k x) ^ 2 ≤
      s * (p.1 k - φ k x) ^ 2 + t * (q.1 k - φ k x) ^ 2 := by
    have hdiff : s * (p.1 k - φ k x) ^ 2 + (1 - s) * (q.1 k - φ k x) ^ 2 -
        (s * p.1 k + (1 - s) * q.1 k - φ k x) ^ 2 =
        s * (1 - s) * (p.1 k - q.1 k) ^ 2 := by ring
    rw [ht_eq]
    linarith [hdiff, mul_nonneg (mul_nonneg hs (by linarith : 0 ≤ 1 - s))
      (sq_nonneg (p.1 k - q.1 k))]
  have hsq2 : (s * p.2 k + t * q.2 k - φ k x) ^ 2 ≤
      s * (p.2 k - φ k x) ^ 2 + t * (q.2 k - φ k x) ^ 2 := by
    have hdiff : s * (p.2 k - φ k x) ^ 2 + (1 - s) * (q.2 k - φ k x) ^ 2 -
        (s * p.2 k + (1 - s) * q.2 k - φ k x) ^ 2 =
        s * (1 - s) * (p.2 k - q.2 k) ^ 2 := by ring
    rw [ht_eq]
    linarith [hdiff, mul_nonneg (mul_nonneg hs (by linarith : 0 ≤ 1 - s))
      (sq_nonneg (p.2 k - q.2 k))]
  have hx1' : 0 ≤ 1 - (u k : E → ℝ) x := sub_nonneg.mpr hx1
  nlinarith [mul_le_mul_of_nonneg_right hsq1 hx0, mul_le_mul_of_nonneg_right hsq2 hx1']

end BoundedDomain

end Papers.arxiv_2202_04680
