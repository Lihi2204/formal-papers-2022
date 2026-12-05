module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Mathiaud, Luc Mieussens, Marcel
   Pfeiffer, "An ES-BGK model for diatomic gases with correct relaxation rates for internal
   energies", arXiv:2202.10906 (v1), https://arxiv.org/abs/2202.10906, DOI:
   https://doi.org/10.1016/j.euromechflu.2022.07.003. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2202_10906.Distributions
public import Papers.arxiv_2202_10906.EulerAsymptotics
public import Papers.arxiv_2202_10906.MacroConservation
public import Papers.arxiv_2202_10906.NavierStokes
public import Papers.arxiv_2202_10906.Thermodynamics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Papers.arxiv_2202_10906.GaussianLinearization
import Papers.arxiv_2202_10906.MaxwellianTransport

/-!
# Chapman–Enskog First-Order Distribution and Solvability Orthogonality

Formalizes the first-order Chapman–Enskog expansion distribution `f_{CE}^{(1)}`, derives
Proposition 5.3 (`chapmanEnskog_firstOrder_expansion`) directly from the non-dimensional ES-BGK
kinetic equation (`nonDimEsbgkEquation`), and proves full phase-space `kineticIntegral` solvability
orthogonality of the thermal and viscous polynomials `A` and `B` against all five collision
invariants (Section 5, `ms.tex:1388-1408`) of Mathiaud, Mieussens, and Pfeiffer
(`arXiv:2202.10906v1`) under standard Lean axioms.

## Main declarations

- Dimensionless variables and Sonine/viscous polynomials: `ceVel`, `ceRot`, `ceVib`,
  `ceHeatPolyATr`, `ceHeatPolyARot`, `ceHeatPolyAVib`, `ceHeatPolyA`, `ceStressPolyBTr`,
  `ceStressPolyBRot`, `ceStressPolyBVib`, `ceStressPolyB`.
- First-order Chapman–Enskog distribution and symmetries: `chapmanEnskogFirstOrderDist`,
  `ceHeatPolyA_neg_vel`, `ceStressPolyB_neg_vel`, `trace_ceStressPolyBTr`.
- Proposition 5.3 and kinetic solvability orthogonality: `chapmanEnskog_firstOrder_expansion`,
  `chapmanEnskog_solvability_orthogonality`, `chapmanEnskog_solvability_orthogonality_witness`.

## Source correspondence

- `ms.tex` (`arXiv:2202.10906v1`):
  Section 5 (lines 1388–1409).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter Topology Matrix
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

namespace Papers.arxiv_2202_10906

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)
private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
private abbrev l0 : Filter ℝ := 𝓝[≠] (0 : ℝ)
private abbrev oneFn : ℝ → ℝ := fun _ ↦ 1
private abbrev sqFn : ℝ → ℝ := fun Kn ↦ Kn ^ 2
private abbrev isoG (ρ R Teq : ℝ) (u : Vec3) : Vec3 → ℝ :=
  esbgkGaussianTr ρ u ((R * Teq) • (1 : Mat3))

/-! ### 1. Chapman–Enskog First-Order Distribution (`ms.tex:1388-1408`) -/

/-- Dimensionless peculiar velocity `V = (v - u) / √(R T_{eq})` (line 1396). -/
def ceVel (R Teq : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / Real.sqrt (R * Teq)) • (v - u)

@[simp, grind =] theorem ceVel_apply (R Teq : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    ceVel R Teq u v a = (1 / Real.sqrt (R * Teq)) * (v a - u a) := by rfl

/-- Dimensionless rotational energy `J = ε / (R T_{eq})` (line 1396). -/
def ceRot (R Teq ε : ℝ) : ℝ := ε / (R * Teq)

@[simp, grind =] theorem ceRot_apply (R Teq ε : ℝ) : ceRot R Teq ε = ε / (R * Teq) := by rfl

/-- Dimensionless vibrational energy `K = i T₀ / T_{eq}` (line 1397). -/
def ceVib (T₀ Teq : ℝ) (i : ℕ) : ℝ := (i : ℝ) * T₀ / Teq

@[simp, grind =] theorem ceVib_apply (T₀ Teq : ℝ) (i : ℕ) :
    ceVib T₀ Teq i = (i : ℝ) * T₀ / Teq := by rfl

/-- Translational Sonine vector `A_{tr}(V) = ((1/2)|V|^2 - 5/2) V` (line 1398). -/
def ceHeatPolyATr (V : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ((1 / 2) * ‖V‖ ^ 2 - 5 / 2) • V

@[simp, grind =] theorem ceHeatPolyATr_apply (V : EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    ceHeatPolyATr V a = ((1 / 2) * ‖V‖ ^ 2 - 5 / 2) * V a := by rfl

/-- Rotational thermal polynomial vector `A_{rot}(V, J) = (J - δ/2) V` (line 1398). -/
def ceHeatPolyARot (δ : ℝ) (V : EuclideanSpace ℝ (Fin 3)) (J : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (J - δ / 2) • V

@[simp, grind =] theorem ceHeatPolyARot_apply (δ : ℝ) (V : EuclideanSpace ℝ (Fin 3))
    (J : ℝ) (a : Fin 3) : ceHeatPolyARot δ V J a = (J - δ / 2) * V a := by rfl

/-- Vibrational thermal polynomial vector `A_{vib}(V, K) = (K - δ_v(T_{eq})/2) V` (line 1398). -/
def ceHeatPolyAVib (T₀ Teq : ℝ) (V : EuclideanSpace ℝ (Fin 3)) (K : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (K - vibDof T₀ Teq / 2) • V

@[simp, grind =] theorem ceHeatPolyAVib_apply (T₀ Teq : ℝ) (V : EuclideanSpace ℝ (Fin 3))
    (K : ℝ) (a : Fin 3) : ceHeatPolyAVib T₀ Teq V K a = (K - vibDof T₀ Teq / 2) * V a := by rfl

/-- Total Chapman–Enskog thermal vector `A(V, J, K) = A_{tr} + A_{rot} + A_{vib}` (line 1398). -/
def ceHeatPolyA (δ T₀ Teq : ℝ) (V : EuclideanSpace ℝ (Fin 3)) (J K : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  ceHeatPolyATr V + ceHeatPolyARot δ V J + ceHeatPolyAVib T₀ Teq V K

@[simp, grind =] theorem ceHeatPolyA_apply (δ T₀ Teq : ℝ) (V : EuclideanSpace ℝ (Fin 3))
    (J K : ℝ) (a : Fin 3) :
    ceHeatPolyA δ T₀ Teq V J K a =
      ceHeatPolyATr V a + ceHeatPolyARot δ V J a + ceHeatPolyAVib T₀ Teq V K a := by rfl

/-- Translational viscous tensor
`B_{tr}(V) = Pr (V ⊗ V - (((1/2)|V|^2 - 3/2)(2/3 - ζ/μ) + 1) I)` (line 1400). -/
def ceStressPolyBTr (Pr μ ζ : ℝ) (V : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Pr • (outerProduct V V -
    (((1 / 2) * ‖V‖ ^ 2 - 3 / 2) * (2 / 3 - ζ / μ) + 1) • (1 : Matrix (Fin 3) (Fin 3) ℝ))

@[simp, grind =] theorem ceStressPolyBTr_apply (Pr μ ζ : ℝ) (V : EuclideanSpace ℝ (Fin 3))
    (a b : Fin 3) :
    ceStressPolyBTr Pr μ ζ V a b =
      Pr * (V a * V b - (((1 / 2) * ‖V‖ ^ 2 - 3 / 2) * (2 / 3 - ζ / μ) + 1) *
        (1 : Matrix (Fin 3) (Fin 3) ℝ) a b) := by
  simp [ceStressPolyBTr, Matrix.smul_apply, Matrix.sub_apply, outerProduct_apply]

/-- Rotational viscous tensor
`B_{rot}(V, J) = -((τ_C/τ) Z_{rot} (γ - 1) - (ζ/μ) Pr)(J - δ/2) I` (line 1401). -/
def ceStressPolyBRot (δ Pr τ τc Zrot γ μ ζ J : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (-((τc / τ) * Zrot * (γ - 1) - (ζ / μ) * Pr) * (J - δ / 2)) •
    (1 : Matrix (Fin 3) (Fin 3) ℝ)

@[simp, grind =] theorem ceStressPolyBRot_apply (δ Pr τ τc Zrot γ μ ζ J : ℝ) (a b : Fin 3) :
    ceStressPolyBRot δ Pr τ τc Zrot γ μ ζ J a b =
      (-((τc / τ) * Zrot * (γ - 1) - (ζ / μ) * Pr) * (J - δ / 2)) *
        (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by
  simp [ceStressPolyBRot, Matrix.smul_apply]

/-- Vibrational viscous tensor
`B_{vib}(V, K) = -((τ_C/τ) Z_{vib} (γ - 1) - (ζ/μ) Pr)(K - δ_v(T_{eq})/2) I` (line 1403). -/
def ceStressPolyBVib (T₀ Teq Pr τ τc Zvib γ μ ζ K : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (-((τc / τ) * Zvib * (γ - 1) - (ζ / μ) * Pr) * (K - vibDof T₀ Teq / 2)) •
    (1 : Matrix (Fin 3) (Fin 3) ℝ)

@[simp, grind =] theorem ceStressPolyBVib_apply (T₀ Teq Pr τ τc Zvib γ μ ζ K : ℝ) (a b : Fin 3) :
    ceStressPolyBVib T₀ Teq Pr τ τc Zvib γ μ ζ K a b =
      (-((τc / τ) * Zvib * (γ - 1) - (ζ / μ) * Pr) * (K - vibDof T₀ Teq / 2)) *
        (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by
  simp [ceStressPolyBVib, Matrix.smul_apply]

/-- Total Chapman–Enskog viscous tensor `B(V, J, K) = B_{tr} + B_{rot} + B_{vib}` (line 1399). -/
def ceStressPolyB (δ T₀ Teq Pr τ τc Zrot Zvib γ μ ζ : ℝ)
    (V : EuclideanSpace ℝ (Fin 3)) (J K : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ceStressPolyBTr Pr μ ζ V + ceStressPolyBRot δ Pr τ τc Zrot γ μ ζ J +
    ceStressPolyBVib T₀ Teq Pr τ τc Zvib γ μ ζ K

@[simp, grind =] theorem ceStressPolyB_apply (δ T₀ Teq Pr τ τc Zrot Zvib γ μ ζ : ℝ)
    (V : EuclideanSpace ℝ (Fin 3)) (J K : ℝ) (a b : Fin 3) :
    ceStressPolyB δ T₀ Teq Pr τ τc Zrot Zvib γ μ ζ V J K a b =
      ceStressPolyBTr Pr μ ζ V a b + ceStressPolyBRot δ Pr τ τc Zrot γ μ ζ J a b +
        ceStressPolyBVib T₀ Teq Pr τ τc Zvib γ μ ζ K a b := by rfl

/-- First-order Chapman–Enskog distribution
`f_{CE}^{(1)} = ℳ[f] - τ Kn ℳ[f] (A(V, J, K) · ∇(R T_{eq}) / √(R T_{eq}) + B(V, J, K) : ∇u)`
(Section 5, line 1392). -/
def chapmanEnskogFirstOrderDist (δ R T₀ Pr τ τc Zrot Zvib ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (Teq : ℝ)
    (gradTeq : EuclideanSpace ℝ (Fin 3)) (gradU : Matrix (Fin 3) (Fin 3) ℝ) (Kn : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) : ℝ :=
  localMaxwellianParam δ R T₀ ρ u Teq v ε i -
    τ * Kn * localMaxwellianParam δ R T₀ ρ u Teq v ε i *
      (⟪ceHeatPolyA δ T₀ Teq (ceVel R Teq u v) (ceRot R Teq ε) (ceVib T₀ Teq i),
          ((R / Real.sqrt (R * Teq)) • gradTeq)⟫ +
        matrixDoubleDot
          (ceStressPolyB δ T₀ Teq Pr τ τc Zrot Zvib (adiabaticIndex δ R T₀ Teq)
            (shearViscosity τ (equilibriumPressure R ρ Teq) Pr)
            (volumeViscosity δ R T₀ (equilibriumPressure R ρ Teq) (Zrot * τc) (Zvib * τc) Teq)
            (ceVel R Teq u v) (ceRot R Teq ε) (ceVib T₀ Teq i)) gradU)

@[simp, grind =] theorem chapmanEnskogFirstOrderDist_apply (δ R T₀ Pr τ τc Zrot Zvib ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (Teq : ℝ)
    (gradTeq : EuclideanSpace ℝ (Fin 3)) (gradU : Matrix (Fin 3) (Fin 3) ℝ) (Kn : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) :
    chapmanEnskogFirstOrderDist δ R T₀ Pr τ τc Zrot Zvib ρ u Teq gradTeq gradU Kn v ε i =
      localMaxwellianParam δ R T₀ ρ u Teq v ε i -
        τ * Kn * localMaxwellianParam δ R T₀ ρ u Teq v ε i *
          (⟪ceHeatPolyA δ T₀ Teq (ceVel R Teq u v) (ceRot R Teq ε) (ceVib T₀ Teq i),
              ((R / Real.sqrt (R * Teq)) • gradTeq)⟫ +
            matrixDoubleDot
              (ceStressPolyB δ T₀ Teq Pr τ τc Zrot Zvib (adiabaticIndex δ R T₀ Teq)
                (shearViscosity τ (equilibriumPressure R ρ Teq) Pr)
                (volumeViscosity δ R T₀ (equilibriumPressure R ρ Teq)
                  (Zrot * τc) (Zvib * τc) Teq)
                (ceVel R Teq u v) (ceRot R Teq ε) (ceVib T₀ Teq i)) gradU) := by rfl

/-- Oddness of `A(V, J, K)` under `V ↦ -V`. -/
theorem ceHeatPolyA_neg_vel (δ T₀ Teq : ℝ) (V : EuclideanSpace ℝ (Fin 3)) (J K : ℝ) :
    ceHeatPolyA δ T₀ Teq (-V) J K = -ceHeatPolyA δ T₀ Teq V J K := by
  ext a; simp only [ceHeatPolyA_apply, ceHeatPolyATr_apply, ceHeatPolyARot_apply,
    ceHeatPolyAVib_apply, PiLp.neg_apply, norm_neg]; ring

/-- Evenness of `B(V, J, K)` under `V ↦ -V`. -/
theorem ceStressPolyB_neg_vel (δ T₀ Teq Pr τ τc Zrot Zvib γ μ ζ : ℝ)
    (V : EuclideanSpace ℝ (Fin 3)) (J K : ℝ) :
    ceStressPolyB δ T₀ Teq Pr τ τc Zrot Zvib γ μ ζ (-V) J K =
      ceStressPolyB δ T₀ Teq Pr τ τc Zrot Zvib γ μ ζ V J K := by
  ext a b; simp only [ceStressPolyB_apply, ceStressPolyBTr_apply, ceStressPolyBRot_apply,
    ceStressPolyBVib_apply, PiLp.neg_apply, norm_neg]; ring

/-- Trace identity for the translational viscous tensor `B_{tr}(V)`. -/
theorem trace_ceStressPolyBTr {Pr μ ζ : ℝ} (hμ : μ ≠ 0) (V : EuclideanSpace ℝ (Fin 3)) :
    (ceStressPolyBTr Pr μ ζ V).trace =
      3 * Pr * (ζ / μ) * ((1 / 2) * ‖V‖ ^ 2 - 3 / 2) := by
  rw [Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, ceStressPolyBTr_apply, Matrix.one_apply_eq]
  have hnorm : V 0 * V 0 + V 1 * V 1 + V 2 * V 2 = ‖V‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; ring
  calc Pr * (V 0 * V 0 - (((1 / 2) * ‖V‖ ^ 2 - 3 / 2) * (2 / 3 - ζ / μ) + 1) * 1) +
        Pr * (V 1 * V 1 - (((1 / 2) * ‖V‖ ^ 2 - 3 / 2) * (2 / 3 - ζ / μ) + 1) * 1) +
        Pr * (V 2 * V 2 - (((1 / 2) * ‖V‖ ^ 2 - 3 / 2) * (2 / 3 - ζ / μ) + 1) * 1)
      = Pr * ((V 0 * V 0 + V 1 * V 1 + V 2 * V 2) -
          3 * (((1 / 2) * ‖V‖ ^ 2 - 3 / 2) * (2 / 3 - ζ / μ) + 1)) := by ring
    _ = Pr * (‖V‖ ^ 2 - 3 * (((1 / 2) * ‖V‖ ^ 2 - 3 / 2) * (2 / 3 - ζ / μ) + 1)) := by rw [hnorm]
    _ = 3 * Pr * (ζ / μ) * ((1 / 2) * ‖V‖ ^ 2 - 3 / 2) := by field_simp [hμ]; ring

/-! ### 2. Proposition 5.3: First-Order Chapman–Enskog Expansion -/

private lemma isBigO_mul_one {u v g : ℝ → ℝ} (hu : u =O[l0] oneFn) (hv : v =O[l0] g) :
    (fun Kn ↦ u Kn * v Kn) =O[l0] g := by simpa using hu.mul hv
private lemma isBigO_kn_mul_id {u : ℝ → ℝ} (hu : u =O[l0] id) :
    (fun Kn ↦ Kn * u Kn) =O[l0] sqFn :=
  ((Asymptotics.isBigO_refl id l0).mul hu).congr' EventuallyEq.rfl
    (Eventually.of_forall fun _ ↦ by simp [sqFn, sq])
private lemma isBigO_sq_to_id : sqFn =O[l0] id := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [nhdsWithin_le_nhds
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with Kn hKn
  simp only [sqFn, id, Real.norm_eq_abs, sq, abs_mul, one_mul]
  exact mul_le_of_le_one_left (abs_nonneg Kn) (abs_le.mpr ⟨hKn.1.le, hKn.2.le⟩)
private lemma isBigO_of_continuousOn_Icc {φ : ℝ → ℝ} {T : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn φ (Icc a b)) (hmem : ∀ᶠ Kn in l0, T Kn ∈ Icc a b) :
    (fun Kn ↦ φ (T Kn)) =O[l0] oneFn := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine Asymptotics.IsBigO.of_bound (max M 0) (hmem.mono fun Kn hK ↦ ?_)
  rw [norm_one, mul_one]; exact le_trans (hM _ hK) (le_max_left _ _)
private lemma isBigO_inv_of_ge {d : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hge : ∀ᶠ Kn in l0, c ≤ d Kn) : (fun Kn ↦ (d Kn)⁻¹) =O[l0] oneFn :=
  Asymptotics.IsBigO.of_bound c⁻¹ <| hge.mono fun _ hk ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hc hk)), norm_one, mul_one]
    exact inv_anti₀ hc hk
private lemma isBigO_mat3_of_entry {M : ℝ → Mat3} {g : ℝ → ℝ}
    (h : ∀ a b : Fin 3, (fun Kn ↦ M Kn a b) =O[l0] g) : M =O[l0] g := by
  choose C hC using fun a b ↦ (h a b).bound
  let Cmax : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, |C a b|
  have hCmax : 0 ≤ Cmax := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine Asymptotics.IsBigO.of_bound Cmax ?_
  filter_upwards [Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦ hC a b] with
    Kn hk
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hCmax (norm_nonneg _))).mpr fun a ↦
    (pi_norm_le_iff_of_nonneg (mul_nonneg hCmax (norm_nonneg _))).mpr fun b ↦
      le_trans (hk a b) (mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) (le_trans
        (Finset.single_le_sum (f := fun b' ↦ |C a b'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b))
        (Finset.single_le_sum (f := fun a' ↦ ∑ b' : Fin 3, |C a' b'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a))))
        (norm_nonneg _))
private lemma isBigO_entry_of_mat3 {M : ℝ → Mat3} {g : ℝ → ℝ} (h : M =O[l0] g) (a b : Fin 3) :
    (fun Kn ↦ M Kn a b) =O[l0] g := by
  obtain ⟨C, hC⟩ := h.bound
  exact Asymptotics.IsBigO.of_bound C (hC.mono fun Kn hK ↦
    le_trans (norm_le_pi_norm (M Kn a) b) (le_trans (norm_le_pi_norm (M Kn) a) hK))
private lemma isoMatrix_quad_eq {c : ℝ} (hc : c ≠ 0) (w : Vec3) :
    ⟪w, (c • (1 : Mat3))⁻¹.toEuclideanLin w⟫ = c⁻¹ * ‖w‖ ^ 2 := by
  have hinv : (c • (1 : Mat3))⁻¹ = c⁻¹ • (1 : Mat3) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, mul_inv_cancel₀ hc, one_smul])
  rw [hinv, map_smul, LinearMap.smul_apply, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_one, LinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq]

private lemma localMaxwellianParam_isBigO_one {δ R T₀ ρMin ρMax TMin TMax : ℝ} {ρ Teq : ℝ → ℝ}
    {u : ℝ → Vec3} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hρMin : 0 < ρMin) (hTMin : 0 < TMin)
    (hρ : ∀ᶠ Kn in l0, ρ Kn ∈ Icc ρMin ρMax) (hTeq : ∀ᶠ Kn in l0, Teq Kn ∈ Icc TMin TMax)
    (v : Vec3) {ε : ℝ} (hε : 0 < ε) (i : ℕ) :
    (fun Kn ↦ localMaxwellianParam δ R T₀ (ρ Kn) (u Kn) (Teq Kn) v ε i) =O[l0] oneFn := by
  have hρ_pos : 0 < ρMax := lt_of_lt_of_le hρMin (by
    obtain ⟨_, hK⟩ := (hρ.and hTeq).exists; exact le_trans hK.1.1 hK.1.2)
  have hRTmin : 0 < 2 * Real.pi * (R * TMin) := by positivity
  have hG : 0 < Real.Gamma (δ / 2) := Real.Gamma_pos_of_pos (half_pos hδ)
  let B : ℝ := (ρMax / Real.sqrt ((2 * Real.pi * (R * TMin)) ^ 3)) *
    ((1 / Real.Gamma (δ / 2)) / (R * TMin) ^ (δ / 2) * ε ^ ((δ - 2) / 2))
  refine Asymptotics.IsBigO.of_bound B ?_
  filter_upwards [hρ, hTeq] with Kn hρK hTK
  have hTpos : 0 < Teq Kn := lt_of_lt_of_le hTMin hTK.1
  have hRT : 0 < R * Teq Kn := mul_pos hR hTpos
  have hPi : ((R * Teq Kn) • (1 : Mat3)).PosDef := Matrix.PosDef.one.smul hRT
  have htr_le : 0 ≤ isoG (ρ Kn) R (Teq Kn) (u Kn) v ∧
      isoG (ρ Kn) R (Teq Kn) (u Kn) v ≤ ρMax / Real.sqrt ((2 * Real.pi * (R * TMin)) ^ 3) := by
    rw [isoG, esbgkGaussianTr_eq_formula _ _ hPi v, isoMatrix_quad_eq hRT.ne',
      show ((2 * Real.pi) • ((R * Teq Kn) • (1 : Mat3))).det =
        (2 * Real.pi * (R * Teq Kn)) ^ 3 by
          rw [smul_smul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]]
    have hexp : Real.exp (-(1 / 2) * ((R * Teq Kn)⁻¹ * ‖v - u Kn‖ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have hnn : 0 ≤ (R * Teq Kn)⁻¹ * ‖v - u Kn‖ ^ 2 := by positivity
        linarith)
    have hsqrt_le : Real.sqrt ((2 * Real.pi * (R * TMin)) ^ 3) ≤
        Real.sqrt ((2 * Real.pi * (R * Teq Kn)) ^ 3) :=
      Real.sqrt_le_sqrt (pow_le_pow_left₀ hRTmin.le (by nlinarith [hTK.1, Real.pi_pos]) 3)
    have hρp : 0 < ρ Kn := lt_of_lt_of_le hρMin hρK.1
    refine ⟨by positivity, le_trans (mul_le_of_le_one_right (by positivity) hexp)
      (div_le_div₀ hρ_pos.le hρK.2 (Real.sqrt_pos.mpr (pow_pos hRTmin 3)) hsqrt_le)⟩
  have hrot_le : 0 ≤ esbgkGaussianRot δ R (Teq Kn) ε ∧ esbgkGaussianRot δ R (Teq Kn) ε ≤
      (1 / Real.Gamma (δ / 2)) / (R * TMin) ^ (δ / 2) * ε ^ ((δ - 2) / 2) := by
    rw [esbgkGaussianRot_of_pos hε]
    have hexp : Real.exp (-ε / (R * Teq Kn)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hRT.le)
    have hpow : (R * TMin) ^ (δ / 2) ≤ (R * Teq Kn) ^ (δ / 2) :=
      Real.rpow_le_rpow (mul_pos hR hTMin).le (by nlinarith [hTK.1]) (half_pos hδ).le
    refine ⟨by positivity, le_trans (mul_le_of_le_one_right (by positivity) hexp)
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
        (Real.rpow_pos_of_pos (mul_pos hR hTMin) _) hpow) (by positivity))⟩
  have hvib_le : 0 ≤ esbgkGaussianVib T₀ (Teq Kn) i ∧ esbgkGaussianVib T₀ (Teq Kn) i ≤ 1 := by
    rw [esbgkGaussianVib_apply]
    have h1 : Real.exp (-T₀ / Teq Kn) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hTpos.le)
    have h2 : Real.exp (-(i : ℝ) * (T₀ / Teq Kn)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Nat.cast_nonneg i)) (div_pos hT₀ hTpos).le)
    exact ⟨mul_nonneg (by linarith) (Real.exp_nonneg _),
      le_trans (mul_le_of_le_one_right (by linarith) h2)
        (by linarith [Real.exp_pos (-T₀ / Teq Kn)])⟩
  rw [localMaxwellianParam_apply, esbgkGaussianParam_apply, Real.norm_eq_abs, norm_one, mul_one,
    abs_of_nonneg (mul_nonneg (mul_nonneg htr_le.1 hrot_le.1) hvib_le.1)]
  exact le_trans (mul_le_of_le_one_right (mul_nonneg htr_le.1 hrot_le.1) hvib_le.2)
    (mul_le_mul htr_le.2 hrot_le.2 hrot_le.1 (by positivity))

private lemma zeta_div_mu_mul_Pr {δ R T₀ Pr τ τc Zrot Zvib ρ Teq : ℝ}
    (hR : R ≠ 0) (hρ : ρ ≠ 0) (hTeq : Teq ≠ 0) (hτ : τ ≠ 0) (hPr : Pr ≠ 0)
    (hcv : cvTot δ R T₀ Teq ≠ 0) :
    let p := equilibriumPressure R ρ Teq
    let μ := shearViscosity τ p Pr
    let ζ := volumeViscosity δ R T₀ p (Zrot * τc) (Zvib * τc) Teq
    let γ := adiabaticIndex δ R T₀ Teq
    (ζ / μ) * Pr = (τc / τ) * (γ - 1) *
      (Zrot * (cvRot δ R / cvTot δ R T₀ Teq) + Zvib * (cvVib R T₀ Teq / cvTot δ R T₀ Teq)) := by
  dsimp only
  rw [equilibriumPressure_apply, shearViscosity_apply, volumeViscosity_apply,
    adiabaticIndex_apply, cpTot_apply]
  have hp : ρ * R * Teq ≠ 0 := mul_ne_zero (mul_ne_zero hρ hR) hTeq
  field_simp [hp, hτ, hPr, hcv]; ring

private lemma ce_relaxation_expansions {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : ℝ → ℝ → Vec3 → Vec3 → ℝ → ℕ → ℝ} {t : ℝ} {x : Vec3}
    (h : IsNavierStokesEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x) :
    let ρ : ℝ → ℝ := fun Kn ↦ massDensity (f Kn t x)
    let Teq : ℝ → ℝ := fun Kn ↦ eqTemp δ R T₀ (f Kn t x)
    let gradU : ℝ → Mat3 := fun Kn ↦ velGrad (fun y ↦ bulkVelocity (f Kn t y)) x
    let divU : ℝ → ℝ := fun Kn ↦ spatialDiv (fun y ↦ bulkVelocity (f Kn t y)) x
    let p : ℝ → ℝ := fun Kn ↦ equilibriumPressure R (ρ Kn) (Teq Kn)
    let μ : ℝ → ℝ := fun Kn ↦ shearViscosity τ (p Kn) Pr
    let ζ : ℝ → ℝ := fun Kn ↦ volumeViscosity δ R T₀ (p Kn) (Zrot * τc) (Zvib * τc) (Teq Kn)
    let γ : ℝ → ℝ := fun Kn ↦ adiabaticIndex δ R T₀ (Teq Kn)
    let TrotRel : ℝ → ℝ := fun Kn ↦
      relaxationTempRot δ R τ Zrot τc (trTemp R (f Kn t x)) (rotTemp δ R (f Kn t x))
    let TvibRel : ℝ → ℝ := fun Kn ↦
      relaxationTempVib R T₀ τ Zvib τc (trTemp R (f Kn t x)) (vibTemp R T₀ (f Kn t x))
    let Pi : ℝ → Mat3 := fun Kn ↦ relaxationTensorPi R Pr (trTemp R (f Kn t x))
      (relaxationTempTr δ R T₀ τ Zrot Zvib τc (trTemp R (f Kn t x)) (rotTemp δ R (f Kn t x))
        (vibTemp R T₀ (f Kn t x))) (tempTensor (f Kn t x))
    ((fun Kn ↦ TrotRel Kn - Teq Kn) =O[l0] id) ∧
    ((fun Kn ↦ TvibRel Kn - Teq Kn) =O[l0] id) ∧
    ((fun Kn ↦ Pi Kn - (R * Teq Kn) • (1 : Mat3)) =O[l0] id) ∧
    ((fun Kn ↦ (TrotRel Kn - Teq Kn) / Teq Kn -
      (τ * Kn * ((τc / τ) * Zrot * (γ Kn - 1) - (ζ Kn / μ Kn) * Pr) -
        τ * Kn * (γ Kn - 1)) * divU Kn) =O[l0] sqFn) ∧
    ((fun Kn ↦ (TvibRel Kn - Teq Kn) / Teq Kn -
      (τ * Kn * ((τc / τ) * Zvib * (γ Kn - 1) - (ζ Kn / μ Kn) * Pr) -
        τ * Kn * (γ Kn - 1)) * divU Kn) =O[l0] sqFn) ∧
    (∀ a b : Fin 3, (fun Kn ↦ ((R * Teq Kn)⁻¹ • (Pi Kn - (R * Teq Kn) • (1 : Mat3))) a b -
      ((-Kn * τ * (Pr - 1)) * (gradU Kn a b + gradU Kn b a) +
        (Kn * τ * (Pr * (2 / 3 - ζ Kn / μ Kn) - (γ Kn - 1)) * divU Kn) * (1 : Mat3) a b))
      =O[l0] sqFn) := by
  intro ρ Teq gradU divU p μ ζ γ TrotRel TvibRel Pi
  rcases h.hhydro.hpos_params with ⟨hδ, hR, hT₀, hPr, hτ, _, _, _⟩
  obtain ⟨ρMin, _, TMin, TMax, _, hρMin, _, hTMin, _, _, hbd⟩ := h.hhydro.hbounds
  have hO_invT : (fun Kn ↦ (Teq Kn)⁻¹) =O[l0] oneFn :=
    isBigO_inv_of_ge hTMin (hbd.mono fun _ k ↦ k.2.2.2.2.1.1)
  have hO_invρ : (fun Kn ↦ (ρ Kn)⁻¹) =O[l0] oneFn :=
    isBigO_inv_of_ge hρMin (hbd.mono fun _ k ↦ k.1.1)
  have hO_T : Teq =O[l0] oneFn :=
    isBigO_of_continuousOn_Icc continuousOn_id (hbd.mono fun _ k ↦ k.2.2.2.2.1)
  have hO_divU : divU =O[l0] oneFn :=
    (((h.hhydro.hO_grad_macro.2.1 0 0).add (h.hhydro.hO_grad_macro.2.1 1 1)).add
      (h.hhydro.hO_grad_macro.2.1 2 2)).congr' (Eventually.of_forall fun _ ↦ by
        simp [divU, spatialDiv_apply, Fin.sum_univ_three]) EventuallyEq.rfl
  have hO_cvVib : (fun Kn ↦ cvVib R T₀ (Teq Kn)) =O[l0] oneFn :=
    isBigO_of_continuousOn_Icc (fun _ hT ↦
      (hasDerivAt_cvVib hT₀ (lt_of_lt_of_le hTMin hT.1)).continuousAt.continuousWithinAt)
      (hbd.mono fun _ k ↦ k.2.2.2.2.1)
  have hO_invCv : (fun Kn ↦ (cvTot δ R T₀ (Teq Kn))⁻¹) =O[l0] oneFn :=
    isBigO_inv_of_ge (by positivity : (0 : ℝ) < (3 / 2) * R) (hbd.mono fun _ k ↦ by
      rw [cvTot_apply, cvTr_apply, cvRot_apply]
      have := cvVib_pos hR hT₀ (lt_of_lt_of_le hTMin k.2.2.2.2.1.1); nlinarith)
  have hO_γ1 : (fun Kn ↦ γ Kn - 1) =O[l0] oneFn :=
    (hO_invCv.const_mul_left R).congr' (hbd.mono fun _ k ↦ by
      have hcv := (cvTot_pos hδ hR hT₀ (lt_of_lt_of_le hTMin k.2.2.2.2.1.1)).ne'
      dsimp only [γ, Teq]; rw [adiabaticIndex_apply, cpTot_apply]; field_simp [hcv]; ring)
      EventuallyEq.rfl
  have hO_ζμ : (fun Kn ↦ ζ Kn / μ Kn) =O[l0] oneFn := by
    have hbase := isBigO_mul_one (hO_γ1.const_mul_left ((τc / τ) / Pr))
      ((hO_invCv.const_mul_left (Zrot * cvRot δ R)).add
        (isBigO_mul_one (hO_cvVib.const_mul_left Zvib) hO_invCv))
    refine hbase.congr' (hbd.mono fun Kn k ↦ ?_) EventuallyEq.rfl
    have hρp := (lt_of_lt_of_le hρMin k.1.1).ne'
    have hTp := (lt_of_lt_of_le hTMin k.2.2.2.2.1.1).ne'
    have hcv := (cvTot_pos hδ hR hT₀ (lt_of_lt_of_le hTMin k.2.2.2.2.1.1)).ne'
    have hz := zeta_div_mu_mul_Pr (δ := δ) (R := R) (T₀ := T₀) (Pr := Pr) (τ := τ) (τc := τc)
      (Zrot := Zrot) (Zvib := Zvib) (ρ := ρ Kn) (Teq := Teq Kn) hR.ne' hρp hTp hτ.ne' hPr.ne' hcv
    dsimp only [p, μ, ζ, γ] at hz ⊢; field_simp [hPr.ne'] at hz ⊢; linarith
  have hrot_fo : (fun Kn ↦ (TrotRel Kn - Teq Kn) / Teq Kn -
      (τ * Kn * ((τc / τ) * Zrot * (γ Kn - 1) - (ζ Kn / μ Kn) * Pr) -
        τ * Kn * (γ Kn - 1)) * divU Kn) =O[l0] sqFn := by
    refine (isBigO_mul_one hO_invT (firstOrderTempRotRel_expansion h)).congr' ?_ EventuallyEq.rfl
    filter_upwards [hbd] with Kn k
    have hρp := (lt_of_lt_of_le hρMin k.1.1).ne'
    have hTp := (lt_of_lt_of_le hTMin k.2.2.2.2.1.1).ne'
    have hcv := (cvTot_pos hδ hR hT₀ (lt_of_lt_of_le hTMin k.2.2.2.2.1.1)).ne'
    have hz := zeta_div_mu_mul_Pr (δ := δ) (R := R) (T₀ := T₀) (Pr := Pr) (τ := τ) (τc := τc)
      (Zrot := Zrot) (Zvib := Zvib) (ρ := ρ Kn) (Teq := Teq Kn) hR.ne' hρp hTp hτ.ne' hPr.ne' hcv
    dsimp only [TrotRel, Teq, p, μ, ζ, γ, divU] at hz ⊢
    rw [firstOrderTempRotRel_apply, hz]; field_simp [hTp, hτ.ne', hcv]; ring
  have hvib_fo : (fun Kn ↦ (TvibRel Kn - Teq Kn) / Teq Kn -
      (τ * Kn * ((τc / τ) * Zvib * (γ Kn - 1) - (ζ Kn / μ Kn) * Pr) -
        τ * Kn * (γ Kn - 1)) * divU Kn) =O[l0] sqFn := by
    refine (isBigO_mul_one hO_invT (firstOrderTempVibRel_expansion h)).congr' ?_ EventuallyEq.rfl
    filter_upwards [hbd] with Kn k
    have hρp := (lt_of_lt_of_le hρMin k.1.1).ne'
    have hTp := (lt_of_lt_of_le hTMin k.2.2.2.2.1.1).ne'
    have hcv := (cvTot_pos hδ hR hT₀ (lt_of_lt_of_le hTMin k.2.2.2.2.1.1)).ne'
    have hz := zeta_div_mu_mul_Pr (δ := δ) (R := R) (T₀ := T₀) (Pr := Pr) (τ := τ) (τc := τc)
      (Zrot := Zrot) (Zvib := Zvib) (ρ := ρ Kn) (Teq := Teq Kn) hR.ne' hρp hTp hτ.ne' hPr.ne' hcv
    dsimp only [TvibRel, Teq, p, μ, ζ, γ, divU] at hz ⊢
    rw [firstOrderTempVibRel_apply, hz]; field_simp [hTp, hτ.ne', hcv]; ring
  have hPi_fo : ∀ a b : Fin 3, (fun Kn ↦ ((R * Teq Kn)⁻¹ • (Pi Kn - (R * Teq Kn) • (1 : Mat3)))
      a b - ((-Kn * τ * (Pr - 1)) * (gradU Kn a b + gradU Kn b a) +
        (Kn * τ * (Pr * (2 / 3 - ζ Kn / μ Kn) - (γ Kn - 1)) * divU Kn) * (1 : Mat3) a b))
      =O[l0] sqFn := fun a b ↦ by
    have h1 := isBigO_entry_of_mat3 (firstOrderTensorPi_expansion h) a b
    have h2 := isBigO_entry_of_mat3 (navierStokes_stress_closure h) a b
    refine (isBigO_mul_one (hO_invT.const_mul_left R⁻¹)
      (h1.add ((isBigO_mul_one hO_invρ h2).const_mul_left ((Pr - 1) / Pr)))).congr'
      ?_ EventuallyEq.rfl
    filter_upwards [hbd] with Kn k
    have hρp := (lt_of_lt_of_le hρMin k.1.1).ne'
    have hTp := (lt_of_lt_of_le hTMin k.2.2.2.2.1.1).ne'
    have hcv := (cvTot_pos hδ hR hT₀ (lt_of_lt_of_le hTMin k.2.2.2.2.1.1)).ne'
    dsimp only [Pi, Teq, ρ, p, μ, ζ, γ, gradU, divU]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      firstOrderTensorPi_apply, tempTensor_apply, navierStokesViscousStress_apply,
      equilibriumPressure_apply, shearViscosity_apply, volumeViscosity_apply,
      adiabaticIndex_apply, cpTot_apply, cvTr_apply]
    field_simp [hR.ne', hρp, hTp, hτ.ne', hPr.ne', hcv]; ring
  have hO_rot_O1 : (fun Kn ↦ TrotRel Kn - Teq Kn) =O[l0] id := by
    have hc := ((((hO_γ1.const_mul_left ((τc / τ) * Zrot)).sub (hO_ζμ.const_mul_left Pr)).sub
      hO_γ1).const_mul_left τ)
    have hmain : (fun Kn ↦ Teq Kn * ((τ * Kn * ((τc / τ) * Zrot * (γ Kn - 1) -
        (ζ Kn / μ Kn) * Pr) - τ * Kn * (γ Kn - 1)) * divU Kn)) =O[l0] id :=
      ((Asymptotics.isBigO_refl id l0).mul (isBigO_mul_one hO_T
        (isBigO_mul_one hc hO_divU))).congr' (Eventually.of_forall fun _ ↦ by
          dsimp only [id]; ring) (Eventually.of_forall fun _ ↦ by simp [oneFn])
    exact ((isBigO_mul_one hO_T (hrot_fo.trans isBigO_sq_to_id)).add hmain).congr'
      (hbd.mono fun Kn k ↦ by
        have hTp := (lt_of_lt_of_le hTMin k.2.2.2.2.1.1).ne'
        dsimp only [Teq]; field_simp [hTp]; ring) EventuallyEq.rfl
  have hO_vib_O1 : (fun Kn ↦ TvibRel Kn - Teq Kn) =O[l0] id := by
    have hc := ((((hO_γ1.const_mul_left ((τc / τ) * Zvib)).sub (hO_ζμ.const_mul_left Pr)).sub
      hO_γ1).const_mul_left τ)
    have hmain : (fun Kn ↦ Teq Kn * ((τ * Kn * ((τc / τ) * Zvib * (γ Kn - 1) -
        (ζ Kn / μ Kn) * Pr) - τ * Kn * (γ Kn - 1)) * divU Kn)) =O[l0] id :=
      ((Asymptotics.isBigO_refl id l0).mul (isBigO_mul_one hO_T
        (isBigO_mul_one hc hO_divU))).congr' (Eventually.of_forall fun _ ↦ by
          dsimp only [id]; ring) (Eventually.of_forall fun _ ↦ by simp [oneFn])
    exact ((isBigO_mul_one hO_T (hvib_fo.trans isBigO_sq_to_id)).add hmain).congr'
      (hbd.mono fun Kn k ↦ by
        have hTp := (lt_of_lt_of_le hTMin k.2.2.2.2.1.1).ne'
        dsimp only [Teq]; field_simp [hTp]; ring) EventuallyEq.rfl
  have hO_Pi_O1 : (fun Kn ↦ Pi Kn - (R * Teq Kn) • (1 : Mat3)) =O[l0] id := by
    refine isBigO_mat3_of_entry fun a b ↦ ?_
    have hO_g : (fun Kn ↦ gradU Kn a b + gradU Kn b a) =O[l0] oneFn :=
      ((h.hhydro.hO_grad_macro.2.1 a b).add (h.hhydro.hO_grad_macro.2.1 b a)).congr'
        (Eventually.of_forall fun _ ↦ by simp only [gradU, velGrad_apply]) EventuallyEq.rfl
    have hO_1 : (fun Kn ↦ (Pr * (2 / 3 - ζ Kn / μ Kn) - (γ Kn - 1)) * divU Kn) =O[l0] oneFn :=
      isBigO_mul_one ((((Asymptotics.isBigO_const_one ℝ (2 / 3) l0).sub hO_ζμ).const_mul_left
        Pr).sub hO_γ1) hO_divU
    have hmain : (fun Kn ↦ (R * Teq Kn) * ((-Kn * τ * (Pr - 1)) * (gradU Kn a b + gradU Kn b a) +
        (Kn * τ * (Pr * (2 / 3 - ζ Kn / μ Kn) - (γ Kn - 1)) * divU Kn) * (1 : Mat3) a b))
        =O[l0] id :=
      ((Asymptotics.isBigO_refl id l0).mul (isBigO_mul_one (hO_T.const_mul_left R)
        ((hO_g.const_mul_left (-(τ * (Pr - 1)))).add
          (hO_1.const_mul_left (τ * (1 : Mat3) a b))))).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only [id]; ring)
        (Eventually.of_forall fun _ ↦ by simp [oneFn])
    exact ((isBigO_mul_one (hO_T.const_mul_left R) ((hPi_fo a b).trans isBigO_sq_to_id)).add
      hmain).congr' (hbd.mono fun Kn k ↦ by
        have hTp := (lt_of_lt_of_le hTMin k.2.2.2.2.1.1).ne'
        dsimp only [Teq]
        simp only [Matrix.smul_apply, smul_eq_mul]; field_simp [hR.ne', hTp]; ring) EventuallyEq.rfl
  exact ⟨hO_rot_O1, hO_vib_O1, hO_Pi_O1, hrot_fo, hvib_fo, hPi_fo⟩

private lemma ce_linearization_plus_transport_eq (δ R T₀ Pr τ τc Zrot Zvib ρ Teq Kn : ℝ)
    (u gradTeq : Vec3) (gradU : Mat3) (v : Vec3) (ε : ℝ) (i : ℕ) :
    let p := equilibriumPressure R ρ Teq
    let μ := shearViscosity τ p Pr
    let ζ := volumeViscosity δ R T₀ p (Zrot * τc) (Zvib * τc) Teq
    let γ := adiabaticIndex δ R T₀ Teq
    let divU := gradU.trace
    let V := ceVel R Teq u v
    let J := ceRot R Teq ε
    let K := ceVib T₀ Teq i
    let Ψ := ((1 / 2) * ‖V‖ ^ 2 - 3 / 2) + (J - δ / 2) + (K - vibDof T₀ Teq / 2)
    (1 / 2) * matrixDoubleDot (outerProduct V V - 1)
        ((-Kn * τ * (Pr - 1)) • (gradU + gradUᵀ) +
          (Kn * τ * (Pr * (2 / 3 - ζ / μ) - (γ - 1)) * divU) • (1 : Mat3)) +
      (J - δ / 2) * ((τ * Kn * ((τc / τ) * Zrot * (γ - 1) - (ζ / μ) * Pr) -
        τ * Kn * (γ - 1)) * divU) +
      (K - vibDof T₀ Teq / 2) * ((τ * Kn * ((τc / τ) * Zvib * (γ - 1) - (ζ / μ) * Pr) -
        τ * Kn * (γ - 1)) * divU) -
      Kn * τ * (((1 / 2) * ‖V‖ ^ 2 - 5 / 2 + (J - δ / 2) + (K - vibDof T₀ Teq / 2)) *
          ⟪V, (R / Real.sqrt (R * Teq)) • gradTeq⟫ +
        (matrixDoubleDot (outerProduct V V - 1) gradU - (γ - 1) * Ψ * divU)) =
      -(τ * Kn * (⟪ceHeatPolyA δ T₀ Teq V J K, (R / Real.sqrt (R * Teq)) • gradTeq⟫ +
        matrixDoubleDot (ceStressPolyB δ T₀ Teq Pr τ τc Zrot Zvib γ μ ζ V J K) gradU)) := by
  intro p μ ζ γ divU V J K Ψ
  have hheat : ⟪ceHeatPolyA δ T₀ Teq V J K, (R / Real.sqrt (R * Teq)) • gradTeq⟫ =
      ((1 / 2) * ‖V‖ ^ 2 - 5 / 2 + (J - δ / 2) + (K - vibDof T₀ Teq / 2)) *
        ⟪V, (R / Real.sqrt (R * Teq)) • gradTeq⟫ := by
    rw [show ceHeatPolyA δ T₀ Teq V J K =
        ((1 / 2) * ‖V‖ ^ 2 - 5 / 2 + (J - δ / 2) + (K - vibDof T₀ Teq / 2)) • V by
      ext a; simp only [ceHeatPolyA_apply, ceHeatPolyATr_apply, ceHeatPolyARot_apply,
        ceHeatPolyAVib_apply, PiLp.smul_apply, smul_eq_mul]; ring, inner_smul_left]
    simp
  have hnorm : V 0 * V 0 + V 1 * V 1 + V 2 * V 2 = ‖V‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; ring
  rw [hheat]
  simp only [matrixDoubleDot_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.transpose_apply, Matrix.one_apply, outerProduct_apply, ceStressPolyB_apply,
    ceStressPolyBTr_apply, ceStressPolyBRot_apply, ceStressPolyBVib_apply, divU, Matrix.trace,
    Matrix.diag, smul_eq_mul, Fin.sum_univ_three, ↓reduceIte, Fin.isValue, Fin.reduceEq, Ψ]
  linear_combination
    (1 / 2) * Kn * τ * (Pr * (2 / 3 - ζ / μ) - (γ - 1)) *
      (gradU 0 0 + gradU 1 1 + gradU 2 2) * hnorm

/-- Proposition 5.3: First-order Chapman–Enskog expansion
`f_{Kn} = f_{CE}^{(1)}[ρ, u, T_{eq}, ∇T_{eq}, ∇u] + O(Kn^2)` as `Kn → 0` (`Kn ≠ 0`) derived
directly from the non-dimensional ES-BGK kinetic equation (`nonDimEsbgkEquation`), the local
Maxwellian transport formula (`transport_localMaxwellian_eq`), the ES-BGK target Gaussian
linearization (`esbgkGaussianParam_linearization`), the Appendix C relaxation expansions, and the
Navier–Stokes viscous stress closure (Section 5, `ms.tex:1388-1408`). -/
theorem chapmanEnskog_firstOrder_expansion {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : IsNavierStokesEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x)
    (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ)
    (hrem_pt : (fun Kn ↦ kineticTransportOp (f Kn) t x v ε i -
      kineticTransportOp (localMaxwellianField δ R T₀ (f Kn)) t x v ε i) =O[𝓝[≠] (0 : ℝ)] id) :
    (fun Kn ↦ f Kn t x v ε i -
      chapmanEnskogFirstOrderDist δ R T₀ Pr τ τc Zrot Zvib
        (massDensity (f Kn t x)) (bulkVelocity (f Kn t x)) (eqTemp δ R T₀ (f Kn t x))
        (spatialGrad (fun y ↦ eqTemp δ R T₀ (f Kn t y)) x)
        (velGrad (fun y ↦ bulkVelocity (f Kn t y)) x) Kn v ε i)
      =O[𝓝[≠] (0 : ℝ)] (fun Kn ↦ Kn ^ 2) := by
  rcases h.hhydro.hpos_params with ⟨hδ, hR, hT₀, hPr, hτ, _, _, _⟩
  obtain ⟨ρMin, ρMax, TMin, TMax, UMax, hρMin, _, hTMin, _, hUMax, hbd⟩ := h.hhydro.hbounds
  have hKn_ne : ∀ᶠ Kn in l0, Kn ≠ 0 := self_mem_nhdsWithin
  by_cases hε : 0 < ε
  · let ρ : ℝ → ℝ := fun Kn ↦ massDensity (f Kn t x)
    let u : ℝ → Vec3 := fun Kn ↦ bulkVelocity (f Kn t x)
    let Teq : ℝ → ℝ := fun Kn ↦ eqTemp δ R T₀ (f Kn t x)
    let gradTeq : ℝ → Vec3 := fun Kn ↦ spatialGrad (fun y ↦ eqTemp δ R T₀ (f Kn t y)) x
    let gradU : ℝ → Mat3 := fun Kn ↦ velGrad (fun y ↦ bulkVelocity (f Kn t y)) x
    let divU : ℝ → ℝ := fun Kn ↦ spatialDiv (fun y ↦ bulkVelocity (f Kn t y)) x
    let p : ℝ → ℝ := fun Kn ↦ equilibriumPressure R (ρ Kn) (Teq Kn)
    let μ : ℝ → ℝ := fun Kn ↦ shearViscosity τ (p Kn) Pr
    let ζ : ℝ → ℝ := fun Kn ↦ volumeViscosity δ R T₀ (p Kn) (Zrot * τc) (Zvib * τc) (Teq Kn)
    let γ : ℝ → ℝ := fun Kn ↦ adiabaticIndex δ R T₀ (Teq Kn)
    let TrotRel : ℝ → ℝ := fun Kn ↦
      relaxationTempRot δ R τ Zrot τc (trTemp R (f Kn t x)) (rotTemp δ R (f Kn t x))
    let TvibRel : ℝ → ℝ := fun Kn ↦
      relaxationTempVib R T₀ τ Zvib τc (trTemp R (f Kn t x)) (vibTemp R T₀ (f Kn t x))
    let Pi : ℝ → Mat3 := fun Kn ↦ relaxationTensorPi R Pr (trTemp R (f Kn t x))
      (relaxationTempTr δ R T₀ τ Zrot Zvib τc (trTemp R (f Kn t x)) (rotTemp δ R (f Kn t x))
        (vibTemp R T₀ (f Kn t x))) (tempTensor (f Kn t x))
    let M : ℝ → ℝ := fun Kn ↦ localMaxwellianParam δ R T₀ (ρ Kn) (u Kn) (Teq Kn) v ε i
    let V : ℝ → Vec3 := fun Kn ↦ ceVel R (Teq Kn) (u Kn) v
    let J : ℝ → ℝ := fun Kn ↦ ceRot R (Teq Kn) ε; let K : ℝ → ℝ := fun Kn ↦ ceVib T₀ (Teq Kn) i
    obtain ⟨hO_rot1, hO_vib1, hO_Pi1, hO_rot2, hO_vib2, hO_Pi2⟩ := ce_relaxation_expansions h
    have hG_lin := esbgkGaussianParam_linearization (δ := δ) (R := R) (T₀ := T₀)
      (ρ := ρ) (Teq := Teq) (TrotRel := TrotRel) (TvibRel := TvibRel) (u := u) (Pi := Pi)
      hδ hR hT₀ hρMin hTMin hUMax (hbd.mono fun _ k ↦ k.1) (hbd.mono fun _ k ↦ k.2.2.2.2.1)
      (hbd.mono fun _ k ↦ k.2.2.2.2.2)
      (h.hhydro.hpos_nhds.mono fun _ hy ↦ hy.self_of_nhds.2.2.2.2.2.2)
      hO_Pi1 hO_rot1 hO_vib1 v hε i
    have hO_M : M =O[l0] oneFn := localMaxwellianParam_isBigO_one hδ hR hT₀ hρMin hTMin
      (hbd.mono fun _ k ↦ k.1) (hbd.mono fun _ k ↦ k.2.2.2.2.1) v hε i
    have hO_invT : (fun Kn ↦ (Teq Kn)⁻¹) =O[l0] oneFn :=
      isBigO_inv_of_ge hTMin (hbd.mono fun _ k ↦ k.2.2.2.2.1.1)
    have hO_invSqrt : (fun Kn ↦ (Real.sqrt (R * Teq Kn))⁻¹) =O[l0] oneFn :=
      isBigO_inv_of_ge (Real.sqrt_pos.mpr (mul_pos hR hTMin))
        (hbd.mono fun _ k ↦ Real.sqrt_le_sqrt (by nlinarith [k.2.2.2.2.1.1]))
    have hO_V : ∀ a : Fin 3, (fun Kn ↦ V Kn a) =O[l0] oneFn := fun a ↦ by
      refine Asymptotics.IsBigO.of_bound ((‖v‖ + UMax) / Real.sqrt (R * TMin)) ?_
      filter_upwards [hbd] with Kn k
      have hRT := mul_pos hR (lt_of_lt_of_le hTMin k.2.2.2.2.1.1)
      rw [Real.norm_eq_abs, norm_one, mul_one, ceVel_apply, abs_mul,
        abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hRT))]
      have hsub : |v a - u Kn a| ≤ ‖v‖ + UMax := le_trans
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - u Kn) a)
        (le_trans (norm_sub_le v (u Kn)) (by linarith [k.2.2.2.2.2]))
      calc (1 / Real.sqrt (R * Teq Kn)) * |v a - u Kn a|
          ≤ (1 / Real.sqrt (R * TMin)) * (‖v‖ + UMax) :=
            mul_le_mul (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos hR hTMin))
              (Real.sqrt_le_sqrt (by nlinarith [k.2.2.2.2.1.1]))) hsub (abs_nonneg _)
              (by positivity)
        _ = (‖v‖ + UMax) / Real.sqrt (R * TMin) := by ring
    have hO_Vsq : (fun Kn ↦ ‖V Kn‖ ^ 2) =O[l0] oneFn :=
      (((isBigO_mul_one (hO_V 0) (hO_V 0)).add (isBigO_mul_one (hO_V 1) (hO_V 1))).add
        (isBigO_mul_one (hO_V 2) (hO_V 2))).congr' (Eventually.of_forall fun Kn ↦ by
          dsimp only; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; ring)
        EventuallyEq.rfl
    have hO_J : (fun Kn ↦ J Kn - δ / 2) =O[l0] oneFn :=
      ((hO_invT.const_mul_left (ε / R)).sub (Asymptotics.isBigO_const_one ℝ (δ / 2) l0)).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only [J]; rw [ceRot_apply]; ring) EventuallyEq.rfl
    have hO_vibDof : (fun Kn ↦ vibDof T₀ (Teq Kn)) =O[l0] oneFn :=
      isBigO_of_continuousOn_Icc (ContinuousOn.congr
        (f := fun T : ℝ ↦ 2 * T₀ / T / (Real.exp (T₀ / T) - 1))
        (fun T hT ↦ by
          have hTp := lt_of_lt_of_le hTMin hT.1
          have hne : Real.exp (T₀ / T) - 1 ≠ 0 :=
            (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hT₀ hTp))).ne'
          exact (by fun_prop (disch := positivity) :
            ContinuousAt (fun T ↦ 2 * T₀ / T / (Real.exp (T₀ / T) - 1)) T).continuousWithinAt)
        (fun T _ ↦ vibDof_apply T₀ T)) (hbd.mono fun _ k ↦ k.2.2.2.2.1)
    have hO_K : (fun Kn ↦ K Kn - vibDof T₀ (Teq Kn) / 2) =O[l0] oneFn :=
      ((hO_invT.const_mul_left ((i : ℝ) * T₀)).sub (hO_vibDof.const_mul_left (1 / 2))).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only [K]; rw [ceVib_apply]; ring) EventuallyEq.rfl
    have hO_Ψ : (fun Kn ↦ ((1 / 2) * ‖V Kn‖ ^ 2 - 3 / 2) + (J Kn - δ / 2) +
        (K Kn - vibDof T₀ (Teq Kn) / 2)) =O[l0] oneFn :=
      (((hO_Vsq.const_mul_left (1 / 2)).sub
        (Asymptotics.isBigO_const_one ℝ (3 / 2) l0)).add hO_J).add hO_K
    obtain ⟨hrm0, hO_ru, hO_rT⟩ := euler_nonconservative_asymptotics_of_esbgk h.hhydro
      (h.hdiff_t_nhds.mono fun _ hy ↦ hy.self_of_nhds.1)
      (h.hdiff_t_nhds.mono fun _ hy ↦ hy.self_of_nhds.2.1)
      (h.hdiff_t_nhds.mono fun _ hy ↦ hy.self_of_nhds.2.2) h.ht_int
    have hO_ru_c (a : Fin 3) : (fun Kn ↦ eulerResMom δ R T₀ (f Kn) t x a) =O[l0] id := by
      obtain ⟨C, hC⟩ := hO_ru.bound
      exact Asymptotics.IsBigO.of_bound C (hC.mono fun Kn hK ↦ by
        rw [eulerResMom_apply]; exact le_trans (PiLp.norm_apply_le _ a) hK)
    have hO_rT' : (fun Kn ↦ eulerResTemp δ R T₀ (f Kn) t x) =O[l0] id :=
      hO_rT.congr' (Eventually.of_forall fun _ ↦ (eulerResTemp_apply ..).symm) EventuallyEq.rfl
    have hO_res : (fun Kn ↦
        ⟪V Kn, eulerResMom δ R T₀ (f Kn) t x⟫ / Real.sqrt (R * Teq Kn) +
          (((1 / 2) * ‖V Kn‖ ^ 2 - 3 / 2) + (J Kn - δ / 2) + (K Kn - vibDof T₀ (Teq Kn) / 2)) *
            (eulerResTemp δ R T₀ (f Kn) t x / Teq Kn)) =O[l0] id := by
      have hinner : (fun Kn ↦ ⟪V Kn, eulerResMom δ R T₀ (f Kn) t x⟫) =O[l0] id :=
        (((isBigO_mul_one (hO_V 0) (hO_ru_c 0)).add (isBigO_mul_one (hO_V 1) (hO_ru_c 1))).add
          (isBigO_mul_one (hO_V 2) (hO_ru_c 2))).congr' (Eventually.of_forall fun Kn ↦ by
            dsimp only
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
            simp only [star_trivial]; ring) EventuallyEq.rfl
      exact ((isBigO_mul_one hO_invSqrt hinner).congr'
        (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl).add
        ((isBigO_mul_one (isBigO_mul_one hO_Ψ hO_invT) hO_rT').congr'
          (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl)
    have hO_T1 : (fun Kn ↦ (1 / 2) * matrixDoubleDot (outerProduct (V Kn) (V Kn) - 1)
        ((R * Teq Kn)⁻¹ • (Pi Kn - (R * Teq Kn) • (1 : Mat3))) -
        (1 / 2) * matrixDoubleDot (outerProduct (V Kn) (V Kn) - 1)
          ((-Kn * τ * (Pr - 1)) • (gradU Kn + (gradU Kn)ᵀ) +
            (Kn * τ * (Pr * (2 / 3 - ζ Kn / μ Kn) - (γ Kn - 1)) * divU Kn) • (1 : Mat3)))
        =O[l0] sqFn := by
      have hent (a b : Fin 3) : (fun Kn ↦ (V Kn a * V Kn b - (1 : Mat3) a b) *
          (((R * Teq Kn)⁻¹ • (Pi Kn - (R * Teq Kn) • (1 : Mat3))) a b -
            ((-Kn * τ * (Pr - 1)) * (gradU Kn a b + gradU Kn b a) +
              (Kn * τ * (Pr * (2 / 3 - ζ Kn / μ Kn) - (γ Kn - 1)) * divU Kn) * (1 : Mat3) a b)))
          =O[l0] sqFn :=
        isBigO_mul_one ((isBigO_mul_one (hO_V a) (hO_V b)).sub
          (Asymptotics.isBigO_const_one ℝ ((1 : Mat3) a b) l0)) (hO_Pi2 a b)
      have hsum : (fun Kn ↦ ∑ a : Fin 3, ∑ b : Fin 3, (V Kn a * V Kn b - (1 : Mat3) a b) *
          (((R * Teq Kn)⁻¹ • (Pi Kn - (R * Teq Kn) • (1 : Mat3))) a b -
            ((-Kn * τ * (Pr - 1)) * (gradU Kn a b + gradU Kn b a) +
              (Kn * τ * (Pr * (2 / 3 - ζ Kn / μ Kn) - (γ Kn - 1)) * divU Kn) * (1 : Mat3) a b)))
          =O[l0] sqFn := by
        simp only [Fin.sum_univ_three]
        exact ((((hent 0 0).add (hent 0 1)).add (hent 0 2)).add
          (((hent 1 0).add (hent 1 1)).add (hent 1 2))).add
          (((hent 2 0).add (hent 2 1)).add (hent 2 2))
      refine (hsum.const_mul_left (1 / 2)).congr'
        (Eventually.of_forall fun Kn ↦ ?_) EventuallyEq.rfl
      simp only [matrixDoubleDot_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.transpose_apply, outerProduct_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    have hO_T2 : (fun Kn ↦ (J Kn - δ / 2) * ((TrotRel Kn - Teq Kn) / Teq Kn) -
        (J Kn - δ / 2) * ((τ * Kn * ((τc / τ) * Zrot * (γ Kn - 1) - (ζ Kn / μ Kn) * Pr) -
          τ * Kn * (γ Kn - 1)) * divU Kn)) =O[l0] sqFn :=
      (isBigO_mul_one hO_J hO_rot2).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
    have hO_T3 : (fun Kn ↦ (K Kn - vibDof T₀ (Teq Kn) / 2) * ((TvibRel Kn - Teq Kn) / Teq Kn) -
        (K Kn - vibDof T₀ (Teq Kn) / 2) * ((τ * Kn * ((τc / τ) * Zvib * (γ Kn - 1) -
          (ζ Kn / μ Kn) * Pr) - τ * Kn * (γ Kn - 1)) * divU Kn)) =O[l0] sqFn :=
      (isBigO_mul_one hO_K hO_vib2).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
    have hO_comb := ((hG_lin.add (isBigO_mul_one hO_M ((hO_T1.add hO_T2).add hO_T3))).sub
      ((isBigO_kn_mul_id (isBigO_mul_one hO_M hO_res)).const_mul_left τ)).sub
      ((isBigO_kn_mul_id hrem_pt).const_mul_left τ)
    refine hO_comb.congr' ?_ EventuallyEq.rfl
    filter_upwards [hKn_ne, hbd, h.hhydro.hkin_nhds, h.hdiff_t_nhds, h.hdiff_x_nhds, hrm0] with
      Kn hKn hKb hkin hdt hdx hr0
    have hρp := lt_of_lt_of_le hρMin hKb.1.1
    have hTp := lt_of_lt_of_le hTMin hKb.2.2.2.2.1.1
    have hkin_pt := (nonDimEsbgkEquation_iff ..).mp (hkin.self_of_nhds v ε i)
    have hf_eq : f Kn t x v ε i = esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f Kn t x) v ε i -
        Kn * τ * kineticTransportOp (f Kn) t x v ε i := by
      rw [← kineticTransportOp_apply] at hkin_pt; field_simp [hKn, hτ.ne'] at hkin_pt; linarith
    have htr_M := transport_localMaxwellian_eq (δ := δ) (ρ := fun s z ↦ massDensity (f Kn s z))
      (Teq := fun s z ↦ eqTemp δ R T₀ (f Kn s z)) (u := fun s z ↦ bulkVelocity (f Kn s z))
      (v := v) (i := i) hR hT₀ hρp hTp hε hdt.self_of_nhds.1 hdt.self_of_nhds.2.1
      hdt.self_of_nhds.2.2 hdx.self_of_nhds.1 hdx.self_of_nhds.2.1 hdx.self_of_nhds.2.2
    have hkin_M : kineticTransportOp (localMaxwellianField δ R T₀ (f Kn)) t x v ε i =
        M Kn * maxwellianTransportFactor δ R T₀ (ρ Kn) (u Kn) (Teq Kn) (gradTeq Kn) (gradU Kn)
          0 (eulerResMom δ R T₀ (f Kn) t x) (eulerResTemp δ R T₀ (f Kn) t x) v ε i := by
      rw [kineticTransportOp_apply]; dsimp only [M, ρ, u, Teq, gradTeq, gradU]
      simp only [localMaxwellianField_apply, eulerResMom_apply, equilibriumPressure_apply,
        eulerResTemp_apply]
      rw [← hr0]; exact htr_M
    have htr_div : (gradU Kn).trace = divU Kn := by
      simp only [Matrix.trace, Matrix.diag, gradU, velGrad_apply, divU, spatialDiv_apply]
    have halg := ce_linearization_plus_transport_eq δ R T₀ Pr τ τc Zrot Zvib (ρ Kn) (Teq Kn) Kn
      (u Kn) (gradTeq Kn) (gradU Kn) v ε i
    dsimp only at halg
    rw [htr_div] at halg
    have hT_eq : esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f Kn t x) v ε i =
        esbgkGaussianParam δ R T₀ (ρ Kn) (u Kn) (Pi Kn) (TrotRel Kn) (TvibRel Kn) v ε i :=
      esbgkTarget_apply ..
    rw [hf_eq, hT_eq, chapmanEnskogFirstOrderDist_apply, hkin_M, maxwellianTransportFactor_apply]
    dsimp only [M, ρ, u, Teq, gradTeq, gradU, divU, p, μ, ζ, γ, TrotRel, TvibRel, Pi,
      V, J, K] at halg ⊢
    rw [zero_div, zero_add, htr_div]
    have hV_eq : ceVel R (eqTemp δ R T₀ (f Kn t x)) (bulkVelocity (f Kn t x)) v =
        (1 / Real.sqrt (R * eqTemp δ R T₀ (f Kn t x))) • (v - bulkVelocity (f Kn t x)) := rfl
    have hJ_eq : ceRot R (eqTemp δ R T₀ (f Kn t x)) ε =
        ε / (R * eqTemp δ R T₀ (f Kn t x)) := rfl
    have hK_eq : ceVib T₀ (eqTemp δ R T₀ (f Kn t x)) i =
        (i : ℝ) * T₀ / eqTemp δ R T₀ (f Kn t x) := rfl
    rw [← hV_eq, ← hJ_eq, ← hK_eq]
    linear_combination -localMaxwellianParam δ R T₀ (massDensity (f Kn t x))
      (bulkVelocity (f Kn t x)) (eqTemp δ R T₀ (f Kn t x)) v ε i * halg
  · have hrot0 : ∀ T : ℝ, esbgkGaussianRot δ R T ε = 0 := fun T ↦ by
      rw [esbgkGaussianRot_def, ite_eq_right_iff]; exact fun hlt ↦ (hε hlt).elim
    have hM0 : ∀ ρ₀ u₀ T₀', localMaxwellianParam δ R T₀ ρ₀ u₀ T₀' v ε i = 0 := fun ρ₀ u₀ T₀' ↦ by
      rw [localMaxwellianParam_apply, esbgkGaussianParam_apply, hrot0, mul_zero, zero_mul]
    have hkin_M0 : ∀ Kn : ℝ,
        kineticTransportOp (localMaxwellianField δ R T₀ (f Kn)) t x v ε i = 0 := fun Kn ↦ by
      rw [kineticTransportOp_apply]
      have hz1 : (fun s : ℝ ↦ localMaxwellianField δ R T₀ (f Kn) s x v ε i) = fun _ ↦ 0 := by
        ext s; rw [localMaxwellianField_apply, hM0]
      have hz2 : (fun y : Vec3 ↦ localMaxwellianField δ R T₀ (f Kn) t y v ε i) = fun _ ↦ 0 := by
        ext y; rw [localMaxwellianField_apply, hM0]
      rw [hz1, hz2, deriv_const, fderiv_const_apply]; simp
    refine ((isBigO_kn_mul_id hrem_pt).const_mul_left (-τ)).congr' ?_ EventuallyEq.rfl
    filter_upwards [hKn_ne, h.hhydro.hkin_nhds] with Kn hKn hkin
    have hkin_pt := (nonDimEsbgkEquation_iff ..).mp (hkin.self_of_nhds v ε i)
    have hG0 : esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f Kn t x) v ε i = 0 := by
      rw [esbgkTarget_apply, esbgkGaussianParam_apply, hrot0, mul_zero, zero_mul]
    rw [← kineticTransportOp_apply, hG0, zero_sub] at hkin_pt
    rw [hkin_M0 Kn, sub_zero, chapmanEnskogFirstOrderDist_apply, hM0]
    field_simp [hKn, hτ.ne'] at hkin_pt ⊢; linarith

/-! ### 3. Kinetic Solvability Orthogonality (`ms.tex:1392-1405`) -/

private lemma continuous_ceVel (R Teq : ℝ) (u : Vec3) : Continuous (ceVel R Teq u) := by
  have heq : ceVel R Teq u = fun v : Vec3 ↦ (1 / Real.sqrt (R * Teq)) • (v - u) := by
    ext v a; simp only [ceVel_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  rw [heq]; fun_prop
private lemma continuous_isoG {ρ R Teq : ℝ} (hR : 0 < R) (hTeq : 0 < Teq) (u : Vec3) :
    Continuous (isoG ρ R Teq u) := by
  have hRT : 0 < R * Teq := mul_pos hR hTeq
  have hPi : ((R * Teq) • (1 : Mat3)).PosDef := Matrix.PosDef.one.smul hRT
  rw [show isoG ρ R Teq u = fun v ↦
      (ρ / Real.sqrt (((2 * Real.pi) • ((R * Teq) • (1 : Mat3))).det)) *
        Real.exp (-(1 / 2) * ((R * Teq)⁻¹ * ‖v - u‖ ^ 2)) by
    ext v; rw [isoG, esbgkGaussianTr_eq_formula _ _ hPi v, isoMatrix_quad_eq hRT.ne']]
  fun_prop
private lemma integrable_sum_fin3 {g : Fin 3 → Vec3 → ℝ} (hg : ∀ a, Integrable (g a)) :
    Integrable (fun v ↦ ∑ a : Fin 3, g a v) := by
  simp_rw [Fin.sum_univ_three]; exact ((hg 0).fun_add (hg 1)).fun_add (hg 2)
private lemma integral_sum_fin3 {g : Fin 3 → Vec3 → ℝ} (hg : ∀ a, Integrable (g a)) :
    ∫ v, ∑ a : Fin 3, g a v = ∑ a : Fin 3, ∫ v, g a v := by
  simp_rw [Fin.sum_univ_three]
  rw [integral_add ((hg 0).fun_add (hg 1)) (hg 2), integral_add (hg 0) (hg 1)]
private lemma integrable_norm_ceVel_even_mul_isoG {ρ R Teq : ℝ} (hR : 0 < R) (hTeq : 0 < Teq)
    (u : Vec3) (m : ℕ) :
    Integrable (fun v : Vec3 ↦ ‖ceVel R Teq u v‖ ^ (2 * m) * isoG ρ R Teq u v) := by
  have hRT : 0 < R * Teq := mul_pos hR hTeq
  have hPi1 : ((R * Teq) • (1 : Mat3)).PosDef := Matrix.PosDef.one.smul hRT
  have hPi2 : ((2 * (R * Teq)) • (1 : Mat3)).PosDef := Matrix.PosDef.one.smul (by linarith)
  have hVsq : ∀ v : Vec3, ‖ceVel R Teq u v‖ ^ 2 = (R * Teq)⁻¹ * ‖v - u‖ ^ 2 := fun v ↦ by
    rw [ceVel, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
      Real.sq_sqrt hRT.le]
  let d1 : ℝ := Real.sqrt (((2 * Real.pi) • ((R * Teq) • (1 : Mat3))).det)
  let d2 : ℝ := Real.sqrt (((2 * Real.pi) • ((2 * (R * Teq)) • (1 : Mat3))).det)
  have hd1 : 0 < d1 := Real.sqrt_pos.mpr (by
    rw [smul_smul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]; positivity)
  have hd2 : 0 < d2 := Real.sqrt_pos.mpr (by
    rw [smul_smul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]; positivity)
  let C : ℝ := |ρ| * (d2 / d1) * (4 ^ m * (Nat.factorial m : ℝ))
  refine ((integrable_esbgkGaussianTr 1 u hPi2).const_mul C).mono'
    ((((continuous_ceVel R Teq u).norm.pow (2 * m)).mul
      (continuous_isoG hR hTeq u)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
    isoG, esbgkGaussianTr_eq_formula _ _ hPi1 v, esbgkGaussianTr_eq_formula _ _ hPi2 v,
    isoMatrix_quad_eq hRT.ne', isoMatrix_quad_eq (by positivity : 2 * (R * Teq) ≠ 0),
    abs_mul, abs_div, abs_of_pos hd1, abs_of_pos (Real.exp_pos _), pow_mul, hVsq]
  set s : ℝ := (R * Teq)⁻¹ * ‖v - u‖ ^ 2
  have hs : 0 ≤ s := by positivity
  have hfact : (s / 4) ^ m * Real.exp (-(s / 4)) ≤ (Nat.factorial m : ℝ) := by
    have hle := Real.pow_div_factorial_le_exp (s / 4) (by positivity) m
    have hpos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have h1 : (s / 4) ^ m ≤ Real.exp (s / 4) * (Nat.factorial m : ℝ) := (div_le_iff₀ hpos).mp hle
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-(s / 4)))
    rwa [mul_comm (Real.exp (s / 4)), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      mul_one] at h2
  have hexp_split : Real.exp (-(1 / 2) * s) = Real.exp (-(s / 4)) * Real.exp (-(s / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-(1 / 2) * ((2 * (R * Teq))⁻¹ * ‖v - u‖ ^ 2)) = Real.exp (-(s / 4)) := by
    congr 1; dsimp only [s]; field_simp [hRT.ne']; ring
  rw [hexp_split, hexp2, show s ^ m = 4 ^ m * (s / 4) ^ m by
    rw [div_pow, mul_div_cancel₀ _ (by positivity : (4 : ℝ) ^ m ≠ 0)]]
  dsimp only [C]
  have h3 := mul_le_mul_of_nonneg_right hfact (Real.exp_nonneg (-(s / 4)))
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3
    (by positivity : 0 ≤ (4 : ℝ) ^ m)) (by positivity : 0 ≤ |ρ| / d1)
  calc 4 ^ m * (s / 4) ^ m * (|ρ| / d1 * (Real.exp (-(s / 4)) * Real.exp (-(s / 4))))
      = |ρ| / d1 * (4 ^ m * ((s / 4) ^ m * Real.exp (-(s / 4)) * Real.exp (-(s / 4)))) := by ring
    _ ≤ |ρ| / d1 * (4 ^ m * ((Nat.factorial m : ℝ) * Real.exp (-(s / 4)))) := h4
    _ = |ρ| * (d2 / d1) * (4 ^ m * (Nat.factorial m : ℝ)) * (1 / d2 * Real.exp (-(s / 4))) := by
        field_simp [hd1.ne', hd2.ne']

private lemma integrable_of_le_V_pow {ρ R Teq : ℝ} (hR : 0 < R) (hTeq : 0 < Teq) (u : Vec3)
    {φ : Vec3 → ℝ} (hc : Continuous φ) (k : ℕ)
    (hbd : ∀ v : Vec3, |φ v| ≤ ‖ceVel R Teq u v‖ ^ k) :
    Integrable (fun v : Vec3 ↦ φ v * isoG ρ R Teq u v) := by
  have hPi : ((R * Teq) • (1 : Mat3)).PosDef := Matrix.PosDef.one.smul (mul_pos hR hTeq)
  have hdom : Integrable (fun v ↦ isoG |ρ| R Teq u v +
      ‖ceVel R Teq u v‖ ^ (2 * k) * isoG |ρ| R Teq u v) :=
    (integrable_esbgkGaussianTr |ρ| u hPi).add
      (integrable_norm_ceVel_even_mul_isoG (ρ := |ρ|) hR hTeq u k)
  refine hdom.mono' ((hc.mul (continuous_isoG hR hTeq u)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  have hG_abs : |isoG ρ R Teq u v| = isoG |ρ| R Teq u v := by
    rw [isoG, isoG, esbgkGaussianTr_apply, esbgkGaussianTr_apply, abs_mul,
      abs_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
  have hG_nn : 0 ≤ isoG |ρ| R Teq u v := by
    rw [isoG, esbgkGaussianTr_apply]
    exact mul_nonneg (abs_nonneg _) (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
  have hk_le : ‖ceVel R Teq u v‖ ^ k ≤ 1 + ‖ceVel R Teq u v‖ ^ (2 * k) := by
    by_cases h1 : ‖ceVel R Teq u v‖ ≤ 1
    · linarith [pow_le_one₀ (norm_nonneg _) h1 (n := k),
        pow_nonneg (norm_nonneg (ceVel R Teq u v)) (2 * k)]
    · push Not at h1; linarith [pow_le_pow_right₀ h1.le (by omega : k ≤ 2 * k)]
  rw [Real.norm_eq_abs, abs_mul, hG_abs]
  calc |φ v| * isoG |ρ| R Teq u v
      ≤ ‖ceVel R Teq u v‖ ^ k * isoG |ρ| R Teq u v := mul_le_mul_of_nonneg_right (hbd v) hG_nn
    _ ≤ (1 + ‖ceVel R Teq u v‖ ^ (2 * k)) * isoG |ρ| R Teq u v :=
        mul_le_mul_of_nonneg_right hk_le hG_nn
    _ = isoG |ρ| R Teq u v + ‖ceVel R Teq u v‖ ^ (2 * k) * isoG |ρ| R Teq u v := by ring

private lemma integrable_V_coord_norm {ρ R Teq : ℝ} (hR : 0 < R) (hTeq : 0 < Teq) (u : Vec3) :
    (∀ (m : ℕ), Integrable (fun v ↦ ‖ceVel R Teq u v‖ ^ m * isoG ρ R Teq u v)) ∧
    (∀ (a : Fin 3) (m : ℕ), Integrable (fun v ↦ ceVel R Teq u v a * ‖ceVel R Teq u v‖ ^ m *
      isoG ρ R Teq u v)) ∧
    (∀ (a b : Fin 3) (m : ℕ), Integrable (fun v ↦ ceVel R Teq u v a * ceVel R Teq u v b *
      ‖ceVel R Teq u v‖ ^ m * isoG ρ R Teq u v)) ∧
    (∀ (a b c : Fin 3) (m : ℕ), Integrable (fun v ↦ ceVel R Teq u v a * ceVel R Teq u v b *
      ceVel R Teq u v c * ‖ceVel R Teq u v‖ ^ m * isoG ρ R Teq u v)) := by
  have hV := continuous_ceVel R Teq u
  have hc (a : Fin 3) : Continuous (fun v : Vec3 ↦ ceVel R Teq u v a) :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp hV
  have hle (a : Fin 3) (v : Vec3) : |ceVel R Teq u v a| ≤ ‖ceVel R Teq u v‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ceVel R Teq u v) a
  refine ⟨fun m ↦ integrable_of_le_V_pow hR hTeq u (hV.norm.pow m) m fun v ↦ by
      rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) _)],
    fun a m ↦ integrable_of_le_V_pow hR hTeq u ((hc a).mul (hV.norm.pow m)) (m + 1) fun v ↦ by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) _), pow_succ']
      exact mul_le_mul_of_nonneg_right (hle a v) (pow_nonneg (norm_nonneg _) _),
    fun a b m ↦ integrable_of_le_V_pow hR hTeq u (((hc a).mul (hc b)).mul (hV.norm.pow m)) (m + 2)
      fun v ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
          show ‖ceVel R Teq u v‖ ^ (m + 2) = ‖ceVel R Teq u v‖ * ‖ceVel R Teq u v‖ *
            ‖ceVel R Teq u v‖ ^ m by rw [pow_add, sq]; ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hle a v) (hle b v) (abs_nonneg _)
          (norm_nonneg _)) (pow_nonneg (norm_nonneg _) _),
    fun a b c m ↦ integrable_of_le_V_pow hR hTeq u
      ((((hc a).mul (hc b)).mul (hc c)).mul (hV.norm.pow m)) (m + 3) fun v ↦ by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
          show ‖ceVel R Teq u v‖ ^ (m + 3) = ‖ceVel R Teq u v‖ * ‖ceVel R Teq u v‖ *
            ‖ceVel R Teq u v‖ * ‖ceVel R Teq u v‖ ^ m by rw [pow_add]; ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (hle a v) (hle b v) (abs_nonneg _)
          (norm_nonneg _)) (hle c v) (abs_nonneg _) (by positivity))
          (pow_nonneg (norm_nonneg _) _)⟩

private lemma integrable_rot_pow {δ R Teq : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hTeq : 0 < Teq)
    (k : ℕ) : IntegrableOn (fun ε : ℝ ↦ ε ^ k * esbgkGaussianRot δ R Teq ε) (Ioi 0) := by
  have hs : (-1 : ℝ) < (δ - 2) / 2 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  refine ((integrableOn_rpow_mul_exp_neg_mul_rpow hs zero_lt_one
    (inv_pos.mpr (mul_pos hR hTeq))).const_mul
    ((1 / Real.Gamma (δ / 2)) / (R * Teq) ^ (δ / 2))).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun ε hε ↦ ?_)
  have hεp : 0 < ε := hε
  dsimp only; rw [esbgkGaussianRot_of_pos hεp, Real.rpow_one, Real.rpow_add hεp,
    Real.rpow_natCast, show -(R * Teq)⁻¹ * ε = -ε / (R * Teq) by ring]; ring

private lemma summable_vib_pow {T₀ Teq : ℝ} (hT₀ : 0 < T₀) (hTeq : 0 < Teq) (k : ℕ) :
    Summable (fun i : ℕ ↦ (i : ℝ) ^ k * esbgkGaussianVib T₀ Teq i) := by
  have hnorm : ‖Real.exp (-T₀ / Teq)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT₀) hTeq)
  refine ((summable_pow_mul_geometric_of_norm_lt_one k hnorm).mul_left
    (1 - Real.exp (-T₀ / Teq))).congr fun i ↦ ?_
  rw [esbgkGaussianVib_apply, ← Real.exp_nat_mul,
    show -(i : ℝ) * (T₀ / Teq) = (i : ℝ) * (-T₀ / Teq) by ring]; ring

private lemma kineticIntegral_factor_mul3 (fv : Vec3 → ℝ) (fε : ℝ → ℝ) (fi : ℕ → ℝ) :
    kineticIntegral (fun v ε i ↦ fv v * fε ε * fi i) =
      (∫ v, fv v) * (∫ ε in Ioi (0 : ℝ), fε ε) * (∑' i, fi i) := by
  rw [kineticIntegral_apply]
  have h1 : ∀ i v, ∫ ε in Ioi (0 : ℝ), fv v * fε ε * fi i =
      (fi i * ∫ ε in Ioi (0 : ℝ), fε ε) * fv v := fun i v ↦ by
    rw [show (fun ε ↦ fv v * fε ε * fi i) = fun ε ↦ (fv v * fi i) * fε ε by ext ε; ring,
      integral_const_mul]; ring
  simp_rw [h1, integral_const_mul, show ∀ i, (fi i * ∫ ε in Ioi (0 : ℝ), fε ε) * ∫ v, fv v =
    ((∫ v, fv v) * ∫ ε in Ioi (0 : ℝ), fε ε) * fi i from fun _ ↦ by ring, tsum_mul_left]

private lemma hasKineticIntegrals_factor_mul3 {fv : Vec3 → ℝ} {fε : ℝ → ℝ} {fi : ℕ → ℝ}
    (hv : Integrable fv) (hε : IntegrableOn fε (Ioi 0)) (hi : Summable fi) :
    HasKineticIntegrals (fun v ε i ↦ fv v * fε ε * fi i) where
  rot_integrable i v :=
    (hε.const_mul (fv v * fi i)).congr (Filter.Eventually.of_forall fun _ ↦ by ring)
  vel_integrable i := (hv.const_mul (fi i * ∫ ε in Ioi (0 : ℝ), fε ε)).congr
    (Filter.Eventually.of_forall fun v ↦ by
      dsimp only; rw [show (fun ε ↦ fv v * fε ε * fi i) = fun ε ↦ (fv v * fi i) * fε ε by
        ext ε; ring, integral_const_mul]; ring)
  vib_summable := (hi.mul_left ((∫ v, fv v) * ∫ ε in Ioi (0 : ℝ), fε ε)).congr fun i ↦ by
    simp_rw [show ∀ v, ∫ ε in Ioi (0 : ℝ), fv v * fε ε * fi i =
        (fi i * ∫ ε in Ioi (0 : ℝ), fε ε) * fv v from fun v ↦ by
      rw [show (fun ε ↦ fv v * fε ε * fi i) = fun ε ↦ (fv v * fi i) * fε ε by ext ε; ring,
        integral_const_mul]; ring, integral_const_mul]; ring

private lemma ce_rot_vib_centered_moments {δ R T₀ Teq : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hT₀ : 0 < T₀) (hTeq : 0 < Teq) :
    let B : ℝ → ℝ := fun ε ↦ ceRot R Teq ε - δ / 2
    let C : ℕ → ℝ := fun i ↦ ceVib T₀ Teq i - vibDof T₀ Teq / 2
    let Gr := esbgkGaussianRot δ R Teq
    let Gv := esbgkGaussianVib T₀ Teq
    (IntegrableOn Gr (Ioi 0) ∧ IntegrableOn (fun ε ↦ ε * Gr ε) (Ioi 0) ∧
      IntegrableOn (fun ε ↦ B ε * Gr ε) (Ioi 0) ∧ IntegrableOn (fun ε ↦ ε * (B ε * Gr ε)) (Ioi 0) ∧
      ∫ ε in Ioi (0 : ℝ), B ε * Gr ε = 0 ∧
      ∫ ε in Ioi (0 : ℝ), ε * (B ε * Gr ε) = (δ / 2) * R * Teq) ∧
    (Summable Gv ∧ Summable (fun i : ℕ ↦ (i : ℝ) * R * T₀ * Gv i) ∧
      Summable (fun i : ℕ ↦ C i * Gv i) ∧ Summable (fun i : ℕ ↦ (i : ℝ) * R * T₀ * (C i * Gv i)) ∧
      ∑' i : ℕ, C i * Gv i = 0 ∧
      ∑' i : ℕ, (i : ℝ) * R * T₀ * (C i * Gv i) = Teq * cvVib R T₀ Teq) := by
  intro B C Gr Gv
  have hr0 : IntegrableOn Gr (Ioi 0) := by
    simpa only [pow_zero, one_mul] using integrable_rot_pow hδ hR hTeq 0
  have hr1 : IntegrableOn (fun ε ↦ ε * Gr ε) (Ioi 0) := by
    simpa only [pow_one] using integrable_rot_pow hδ hR hTeq 1
  have hr2 := integrable_rot_pow hδ hR hTeq 2
  have hv0 : Summable Gv := by
    simpa only [pow_zero, one_mul] using summable_vib_pow hT₀ hTeq 0
  have hv1 : Summable (fun i : ℕ ↦ (i : ℝ) * R * T₀ * Gv i) :=
    ((summable_vib_pow hT₀ hTeq 1).mul_left (R * T₀)).congr fun _ ↦ by
      simp only [pow_one, Gv]; ring
  have hvC : Summable (fun i : ℕ ↦ C i * Gv i) :=
    ((hv1.mul_left (R * Teq)⁻¹).sub (hv0.mul_left (vibDof T₀ Teq / 2))).congr fun _ ↦ by
      dsimp only [C, Gv]; rw [ceVib_apply]; field_simp [hR.ne', hTeq.ne']
  have hviC : Summable (fun i : ℕ ↦ (i : ℝ) * R * T₀ * (C i * Gv i)) :=
    (((summable_vib_pow hT₀ hTeq 2).mul_left (R * T₀ ^ 2 / Teq)).sub
      (hv1.mul_left (vibDof T₀ Teq / 2))).congr fun _ ↦ by
        dsimp only [C, Gv]; rw [ceVib_apply]; ring
  have hev := eVib_eq_vibDof (R := R) (T₀ := T₀) hTeq.ne'
  have hrB : IntegrableOn (fun ε ↦ B ε * Gr ε) (Ioi 0) :=
    ((hr1.const_mul (R * Teq)⁻¹).sub (hr0.const_mul (δ / 2))).congr
      (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only [Pi.sub_apply, B, Gr]; rw [ceRot_apply]; ring)
  have hrεB : IntegrableOn (fun ε ↦ ε * (B ε * Gr ε)) (Ioi 0) :=
    ((hr2.const_mul (R * Teq)⁻¹).sub (hr1.const_mul (δ / 2))).congr
      (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only [Pi.sub_apply, B, Gr]; rw [ceRot_apply]; ring)
  have hIC : ∑' i : ℕ, C i * Gv i = 0 := by
    rw [show (fun i : ℕ ↦ C i * Gv i) =
        fun i : ℕ ↦ (R * Teq)⁻¹ * ((i : ℝ) * R * T₀ * Gv i) - (vibDof T₀ Teq / 2) * Gv i by
        ext i; dsimp only [C]; rw [ceVib_apply]; field_simp [hR.ne', hTeq.ne'],
      (hv1.mul_left _).tsum_sub (hv0.mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_energy_esbgkGaussianVib hT₀ hTeq, tsum_esbgkGaussianVib hT₀ hTeq, hev]
    field_simp [hR.ne', hTeq.ne']; ring
  refine ⟨⟨hr0, hr1, hrB, hrεB, ?_, ?_⟩, ⟨hv0, hv1, hvC, hviC, hIC, ?_⟩⟩
  · rw [show (fun ε ↦ B ε * Gr ε) = fun ε ↦ (R * Teq)⁻¹ * (ε * Gr ε) - (δ / 2) * Gr ε by
        ext ε; dsimp only [B]; rw [ceRot_apply]; ring,
      integral_sub (hr1.const_mul _) (hr0.const_mul _), integral_const_mul, integral_const_mul,
      integral_energy_esbgkGaussianRot hδ hR hTeq, integral_esbgkGaussianRot hδ hR hTeq,
      eRot_apply]; field_simp [hR.ne', hTeq.ne']; ring
  · rw [show (fun ε ↦ ε * (B ε * Gr ε)) = fun ε ↦
        (R * Teq)⁻¹ * (ε ^ 2 * Gr ε) - (δ / 2) * (ε * Gr ε) by
        ext ε; dsimp only [B]; rw [ceRot_apply]; ring,
      integral_sub (hr2.const_mul _) (hr1.const_mul _), integral_const_mul, integral_const_mul,
      integral_sq_esbgkGaussianRot hδ hR hTeq, integral_energy_esbgkGaussianRot hδ hR hTeq,
      eRot_apply]; field_simp [hR.ne', hTeq.ne']; ring
  · have hvar := vib_energy_variance hR hT₀ hTeq
    rw [show (fun i : ℕ ↦ ((i : ℝ) * R * T₀ - eVib R T₀ Teq) ^ 2 * Gv i) = fun i : ℕ ↦
          (R * Teq) * ((i : ℝ) * R * T₀ * (C i * Gv i)) -
            (eVib R T₀ Teq * R * Teq) * (C i * Gv i) by
        ext i; dsimp only [C]; rw [ceVib_apply, hev]; field_simp [hR.ne', hTeq.ne'],
      (hviC.mul_left _).tsum_sub (hvC.mul_left _), tsum_mul_left, tsum_mul_left, hIC, mul_zero,
      sub_zero] at hvar
    exact mul_left_cancel₀ (mul_pos hR hTeq).ne' (by linarith)

private lemma ce_velocity_integrable_and_moments {R ρ Teq Pr μ ζ : ℝ} (hR : 0 < R) (hTeq : 0 < Teq)
    (u gradTeq : Vec3) (gradU : Mat3) :
    let G := isoG ρ R Teq u
    let V := ceVel R Teq u
    let W := (R / Real.sqrt (R * Teq)) • gradTeq
    let Φv : Vec3 → ℝ := fun v ↦
      ((1 / 2) * ‖V v‖ ^ 2 - 5 / 2) * ⟪V v, W⟫ +
        matrixDoubleDot (ceStressPolyBTr Pr μ ζ (V v)) gradU
    (Integrable (fun v ↦ Φv v * G v) ∧
      (∀ a : Fin 3, Integrable (fun v ↦ V v a * (Φv v * G v))) ∧
      Integrable (fun v ↦ (1 / 2) * ‖V v‖ ^ 2 * (Φv v * G v))) ∧
    (∫ v, Φv v * G v = 0) ∧
    (∀ a : Fin 3, ∫ v, V v a * (Φv v * G v) = 0) ∧
    (∫ v, (1 / 2) * ‖V v‖ ^ 2 * (Φv v * G v) = (3 / 2) * Pr * (ζ / μ) * ρ * gradU.trace) := by
  intro G V W Φv
  have hRT : 0 < R * Teq := mul_pos hR hTeq
  have hσ_ne : Real.sqrt (R * Teq) ≠ 0 := (Real.sqrt_pos.mpr hRT).ne'
  have hσ2 : Real.sqrt (R * Teq) ^ 2 = R * Teq := Real.sq_sqrt hRT.le
  have hPi : ((R * Teq) • (1 : Mat3)).PosDef := Matrix.PosDef.one.smul hRT
  obtain ⟨hI0, hI1, hI2, hI3⟩ := integrable_V_coord_norm (ρ := ρ) hR hTeq u
  have hVneg : ∀ v, V ((2 : ℝ) • u - v) = -V v := fun v ↦ by
    ext j; simp only [V, ceVel_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul]; ring
  have hG0 : ∫ v, G v = ρ := integral_esbgkGaussianTr ρ u hPi
  have hnorm2 : ∫ v, ‖V v‖ ^ 2 * G v = 3 * ρ := by
    have hke := integral_kineticEnergy_esbgkGaussianTr ρ u hPi
    rw [show ((R * Teq) • (1 : Mat3)).trace = 3 * (R * Teq) by simp [Matrix.trace]] at hke
    rw [show (fun v ↦ ‖V v‖ ^ 2 * G v) = fun v ↦ (2 / (R * Teq)) * ((1 / 2) * ‖v - u‖ ^ 2 * G v) by
      ext v; dsimp only [V, ceVel]
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div, inv_pow, hσ2]
      field_simp [hRT.ne'], integral_const_mul, hke]; field_simp [hRT.ne']
  have hVab : ∀ c d : Fin 3, ∫ v, V v c * V v d * G v = ρ * (1 : Mat3) c d := fun c d ↦ by
    rw [show (fun v ↦ V v c * V v d * G v) = fun v ↦ (R * Teq)⁻¹ * ((v c - u c) * (v d - u d) * G v)
      by ext v; dsimp only [V]; rw [ceVel_apply, ceVel_apply]; field_simp [hσ_ne,
        hRT.ne']; rw [hσ2],
      integral_const_mul, integral_outer_esbgkGaussianTr ρ u hPi c d, Matrix.smul_apply,
      smul_eq_mul]; field_simp [hRT.ne']
  have hVab_n2 : ∀ c d : Fin 3, ∫ v, V v c * V v d * ‖V v‖ ^ 2 * G v =
      if c = d then 5 * ρ else 0 := fun c d ↦ by
    rw [show (fun v ↦ V v c * V v d * ‖V v‖ ^ 2 * G v) = fun v ↦
        ((1 / Real.sqrt (R * Teq)) * (v c - u c)) * ((1 / Real.sqrt (R * Teq)) * (v d - u d)) *
          ‖(1 / Real.sqrt (R * Teq)) • (v - u)‖ ^ 2 *
          esbgkGaussianTr ρ u ((R * Teq) • (1 : Mat3)) v by
      ext v; dsimp only [V, G, isoG]; rw [ceVel_apply, ceVel_apply]; rfl]
    exact integral_isoGaussian_V_outer_norm_sq hR hTeq u c d
  have hnorm4 : ∫ v, ‖V v‖ ^ 4 * G v = 15 * ρ := by
    rw [show (fun v ↦ ‖V v‖ ^ 4 * G v) = fun v ↦ ∑ c : Fin 3, V v c * V v c * ‖V v‖ ^ 2 * G v by
        ext v; have hn : ‖V v‖ ^ 2 = ∑ c : Fin 3, V v c * V v c := by
          rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ sq _
        rw [show ‖V v‖ ^ 4 = ‖V v‖ ^ 2 * ‖V v‖ ^ 2 by ring, hn, Finset.sum_mul, Finset.sum_mul],
      integral_sum_fin3 fun c ↦ hI2 c c 2]
    rw [Fin.sum_univ_three, hVab_n2 0 0, hVab_n2 1 1, hVab_n2 2 2]; simp; ring
  have hIA : ∀ m : ℕ, Integrable (fun v ↦ ‖V v‖ ^ m * (((1 / 2) * ‖V v‖ ^ 2 - 5 / 2) * ⟪V v, W⟫) *
      G v) := fun m ↦ (integrable_sum_fin3 fun b ↦
    (((hI1 b (m + 2)).const_mul ((1 / 2) * W b)).sub
      ((hI1 b m).const_mul ((5 / 2) * W b)))).congr (Filter.Eventually.of_forall fun v ↦ by
        dsimp only [V, G, Pi.sub_apply]
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp only [Fin.sum_univ_three, star_trivial, pow_add]; ring)
  have hIB : ∀ m : ℕ, Integrable (fun v ↦ ‖V v‖ ^ m *
      matrixDoubleDot (ceStressPolyBTr Pr μ ζ (V v)) gradU * G v) := fun m ↦
    ((integrable_sum_fin3 fun c ↦ integrable_sum_fin3 fun d ↦
        (hI2 c d m).const_mul (Pr * gradU c d)).fun_add
      (((((hI0 (m + 2)).const_mul (1 / 2)).sub ((hI0 m).const_mul (3 / 2))).const_mul
        (-(Pr * (2 / 3 - ζ / μ) * gradU.trace))).sub
        ((hI0 m).const_mul (Pr * gradU.trace)))).congr (Filter.Eventually.of_forall fun v ↦ by
      dsimp only [V, G, Pi.sub_apply]
      simp only [matrixDoubleDot_apply, ceStressPolyBTr_apply, Matrix.trace, Matrix.diag,
        Matrix.one_apply, Fin.sum_univ_three, ↓reduceIte, Fin.isValue, Fin.reduceEq, pow_add]
      ring)
  have hIaA (a : Fin 3) : Integrable (fun v ↦ V v a * (((1 / 2) * ‖V v‖ ^ 2 - 5 / 2) * ⟪V v, W⟫) *
      G v) := (integrable_sum_fin3 fun b ↦
    (((hI2 a b 2).const_mul ((1 / 2) * W b)).sub
      ((hI2 a b 0).const_mul ((5 / 2) * W b)))).congr (Filter.Eventually.of_forall fun v ↦ by
        dsimp only [V, G, Pi.sub_apply]
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp only [Fin.sum_univ_three, star_trivial, pow_zero, mul_one]; ring)
  have hIaB (a : Fin 3) : Integrable (fun v ↦ V v a *
      matrixDoubleDot (ceStressPolyBTr Pr μ ζ (V v)) gradU * G v) :=
    ((integrable_sum_fin3 fun c ↦ integrable_sum_fin3 fun d ↦
        (hI3 a c d 0).const_mul (Pr * gradU c d)).fun_add
      (((((hI1 a 2).const_mul (1 / 2)).sub ((hI1 a 0).const_mul (3 / 2))).const_mul
        (-(Pr * (2 / 3 - ζ / μ) * gradU.trace))).sub
        ((hI1 a 0).const_mul (Pr * gradU.trace)))).congr (Filter.Eventually.of_forall fun v ↦ by
      dsimp only [V, G, Pi.sub_apply]
      simp only [matrixDoubleDot_apply, ceStressPolyBTr_apply, Matrix.trace, Matrix.diag,
        Matrix.one_apply, Fin.sum_univ_three, ↓reduceIte, Fin.isValue, Fin.reduceEq, pow_zero,
        mul_one]
      ring)
  have hIΦ0 : Integrable (fun v ↦ Φv v * G v) :=
    ((hIA 0).fun_add (hIB 0)).congr (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only [Φv]; simp only [pow_zero, one_mul]; ring)
  have hIΦa (a : Fin 3) : Integrable (fun v ↦ V v a * (Φv v * G v)) :=
    ((hIaA a).fun_add (hIaB a)).congr (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Φv]; ring)
  have hIΦn2 : Integrable (fun v ↦ (1 / 2) * ‖V v‖ ^ 2 * (Φv v * G v)) :=
    (((hIA 2).fun_add (hIB 2)).const_mul (1 / 2)).congr (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only [Φv]; ring)
  refine ⟨⟨hIΦ0, hIΦa, hIΦn2⟩, ?_, fun a ↦ ?_, ?_⟩
  · have hA0 : Integrable (fun v ↦ ((1 / 2) * ‖V v‖ ^ 2 - 5 / 2) * ⟪V v, W⟫ * G v) := by
      simpa only [pow_zero, one_mul] using hIA 0
    have hB0 : Integrable (fun v ↦ matrixDoubleDot (ceStressPolyBTr Pr μ ζ (V v)) gradU * G v) := by
      simpa only [pow_zero, one_mul] using hIB 0
    rw [show (fun v ↦ Φv v * G v) = fun v ↦
        ((1 / 2) * ‖V v‖ ^ 2 - 5 / 2) * ⟪V v, W⟫ * G v +
          matrixDoubleDot (ceStressPolyBTr Pr μ ζ (V v)) gradU * G v by ext v; dsimp [Φv]; ring,
      integral_add hA0 hB0,
      integral_isoGaussian_odd_zero ρ u _ (fun v ↦ ((1 / 2) * ‖V v‖ ^ 2 - 5 / 2) * ⟪V v, W⟫)
        (fun v ↦ by rw [hVneg v, norm_neg, inner_neg_left]; ring), zero_add]
    have hI00 : Integrable G := by simpa only [pow_zero, one_mul] using hI0 0
    have hI20 (c d : Fin 3) : Integrable (fun v ↦ V v c * V v d * G v) := by
      simpa only [pow_zero, mul_one] using hI2 c d 0
    have hrest1 : Integrable (fun v ↦ (1 / 2) * (‖V v‖ ^ 2 * G v) - (3 / 2) * G v) :=
      ((hI0 2).const_mul (1 / 2)).sub (hI00.const_mul (3 / 2))
    have hrest : Integrable (fun v ↦ -(Pr * (2 / 3 - ζ / μ) * gradU.trace) *
        ((1 / 2) * (‖V v‖ ^ 2 * G v) - (3 / 2) * G v) - (Pr * gradU.trace) * G v) :=
      (hrest1.const_mul _).sub (hI00.const_mul _)
    rw [show (fun v ↦ matrixDoubleDot (ceStressPolyBTr Pr μ ζ (V v)) gradU * G v) =
        fun v ↦ (∑ c : Fin 3, ∑ d : Fin 3, (Pr * gradU c d) * (V v c * V v d * G v)) +
          (-(Pr * (2 / 3 - ζ / μ) * gradU.trace) * ((1 / 2) * (‖V v‖ ^ 2 * G v) - (3 / 2) * G v) -
            (Pr * gradU.trace) * G v) by
        ext v; simp only [matrixDoubleDot_apply, ceStressPolyBTr_apply, Matrix.trace, Matrix.diag,
          Matrix.one_apply, Fin.sum_univ_three, ↓reduceIte, Fin.isValue, Fin.reduceEq]; ring,
      integral_add (integrable_sum_fin3 fun c ↦ integrable_sum_fin3 fun d ↦ (hI20 c d).const_mul _)
        hrest,
      integral_sum_fin3 fun c ↦ integrable_sum_fin3 fun d ↦ (hI20 c d).const_mul _,
      integral_sub (hrest1.const_mul _) (hI00.const_mul _),
      integral_const_mul, integral_sub ((hI0 2).const_mul _) (hI00.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hnorm2, hG0]
    have hsd (c : Fin 3) : ∫ v, ∑ d : Fin 3, (Pr * gradU c d) * (V v c * V v d * G v) =
        ∑ d : Fin 3, (Pr * gradU c d) * (ρ * (1 : Mat3) c d) := by
      rw [integral_sum_fin3 fun d ↦ (hI20 c d).const_mul _]
      refine Finset.sum_congr rfl fun d _ ↦ by rw [integral_const_mul, hVab c d]
    rw [Fin.sum_univ_three, hsd 0, hsd 1, hsd 2]
    simp only [Matrix.trace, Matrix.diag, Matrix.one_apply, Fin.sum_univ_three, ↓reduceIte,
      Fin.isValue, Fin.reduceEq]; ring
  · rw [show (fun v ↦ V v a * (Φv v * G v)) = fun v ↦
        V v a * (((1 / 2) * ‖V v‖ ^ 2 - 5 / 2) * ⟪V v, W⟫) * G v +
          V v a * matrixDoubleDot (ceStressPolyBTr Pr μ ζ (V v)) gradU * G v by
        ext v; dsimp [Φv]; ring,
      integral_add (hIaA a) (hIaB a),
      integral_isoGaussian_odd_zero ρ u _
        (fun v ↦ V v a * matrixDoubleDot (ceStressPolyBTr Pr μ ζ (V v)) gradU) (fun v ↦ by
          rw [hVneg v, PiLp.neg_apply, show ceStressPolyBTr Pr μ ζ (-V v) =
            ceStressPolyBTr Pr μ ζ (V v) by ext p q; simp [ceStressPolyBTr_apply]]; ring),
      add_zero]
    have hI20 (b : Fin 3) : Integrable (fun v ↦ V v a * V v b * G v) := by
      simpa only [pow_zero, mul_one] using hI2 a b 0
    rw [show (fun v ↦ V v a * (((1 / 2) * ‖V v‖ ^ 2 - 5 / 2) * ⟪V v, W⟫) * G v) =
        fun v ↦ (∑ b : Fin 3, (W b * (1 / 2)) * (V v a * V v b * ‖V v‖ ^ 2 * G v)) -
          ∑ b : Fin 3, (W b * (5 / 2)) * (V v a * V v b * G v) by
        ext v; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          Fin.sum_univ_three, Fin.sum_univ_three]; simp only [star_trivial]; ring,
      integral_sub (integrable_sum_fin3 fun b ↦ (hI2 a b 2).const_mul _)
        (integrable_sum_fin3 fun b ↦ (hI20 b).const_mul _),
      integral_sum_fin3 fun b ↦ (hI2 a b 2).const_mul _,
      integral_sum_fin3 fun b ↦ (hI20 b).const_mul _]
    have hs1 (b : Fin 3) : ∫ v, (W b * (1 / 2)) * (V v a * V v b * ‖V v‖ ^ 2 * G v) =
        (W b * (1 / 2)) * (if a = b then 5 * ρ else 0) := by
      rw [integral_const_mul, hVab_n2 a b]
    have hs2 (b : Fin 3) : ∫ v, (W b * (5 / 2)) * (V v a * V v b * G v) =
        (W b * (5 / 2)) * (ρ * (1 : Mat3) a b) := by
      rw [integral_const_mul, hVab a b]
    rw [Fin.sum_univ_three, Fin.sum_univ_three, hs1 0, hs1 1, hs1 2, hs2 0, hs2 1, hs2 2]
    fin_cases a <;> simp [Matrix.one_apply] <;> ring
  · rw [show (fun v ↦ (1 / 2) * ‖V v‖ ^ 2 * (Φv v * G v)) = fun v ↦
        (1 / 2) * (‖V v‖ ^ 2 * (((1 / 2) * ‖V v‖ ^ 2 - 5 / 2) * ⟪V v, W⟫) * G v) +
          (1 / 2) * (‖V v‖ ^ 2 * matrixDoubleDot (ceStressPolyBTr Pr μ ζ (V v)) gradU * G v) by
        ext v; dsimp [Φv]; ring,
      integral_add ((hIA 2).const_mul (1 / 2)) ((hIB 2).const_mul (1 / 2)), integral_const_mul,
      integral_isoGaussian_odd_zero ρ u _
        (fun v ↦ ‖V v‖ ^ 2 * (((1 / 2) * ‖V v‖ ^ 2 - 5 / 2) * ⟪V v, W⟫))
        (fun v ↦ by rw [hVneg v, norm_neg, inner_neg_left]; ring), mul_zero, zero_add,
      integral_const_mul]
    have hrest1 : Integrable (fun v ↦ (1 / 2) * (‖V v‖ ^ 4 * G v) - (3 / 2) * (‖V v‖ ^ 2 * G v)) :=
      ((hI0 4).const_mul (1 / 2)).sub ((hI0 2).const_mul (3 / 2))
    have hrest : Integrable (fun v ↦ -(Pr * (2 / 3 - ζ / μ) * gradU.trace) *
        ((1 / 2) * (‖V v‖ ^ 4 * G v) - (3 / 2) * (‖V v‖ ^ 2 * G v)) -
        (Pr * gradU.trace) * (‖V v‖ ^ 2 * G v)) :=
      (hrest1.const_mul _).sub ((hI0 2).const_mul _)
    rw [show (fun v ↦ ‖V v‖ ^ 2 * matrixDoubleDot (ceStressPolyBTr Pr μ ζ (V v)) gradU * G v) =
        fun v ↦ (∑ c : Fin 3, ∑ d : Fin 3, (Pr * gradU c d) * (V v c * V v d * ‖V v‖ ^ 2 * G v)) +
          (-(Pr * (2 / 3 - ζ / μ) * gradU.trace) *
              ((1 / 2) * (‖V v‖ ^ 4 * G v) - (3 / 2) * (‖V v‖ ^ 2 * G v)) -
            (Pr * gradU.trace) * (‖V v‖ ^ 2 * G v)) by
        ext v; simp only [matrixDoubleDot_apply, ceStressPolyBTr_apply, Matrix.trace, Matrix.diag,
          Matrix.one_apply, Fin.sum_univ_three, ↓reduceIte, Fin.isValue, Fin.reduceEq]; ring,
      integral_add (integrable_sum_fin3 fun c ↦ integrable_sum_fin3 fun d ↦
          (hI2 c d 2).const_mul _) hrest,
      integral_sum_fin3 fun c ↦ integrable_sum_fin3 fun d ↦ (hI2 c d 2).const_mul _,
      integral_sub (hrest1.const_mul _) ((hI0 2).const_mul _),
      integral_const_mul, integral_sub ((hI0 4).const_mul _) ((hI0 2).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hnorm4, hnorm2]
    have hsd (c : Fin 3) : ∫ v, ∑ d : Fin 3, (Pr * gradU c d) * (V v c * V v d * ‖V v‖ ^ 2 * G v) =
        ∑ d : Fin 3, (Pr * gradU c d) * (if c = d then 5 * ρ else 0) := by
      rw [integral_sum_fin3 fun d ↦ (hI2 c d 2).const_mul _]
      refine Finset.sum_congr rfl fun d _ ↦ by rw [integral_const_mul, hVab_n2 c d]
    rw [Fin.sum_univ_three, hsd 0, hsd 1, hsd 2]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, ↓reduceIte, Fin.isValue,
      Fin.reduceEq]; ring

/-- Full phase-space `kineticIntegral` solvability orthogonality of the Chapman–Enskog
first-order perturbation `ℳ Φ` against all five collision invariants
`(1, v_a - u_a, (1/2)|v - u|^2 + ε + i R T₀)` (Section 5, `ms.tex:1392-1405`). -/
theorem chapmanEnskog_solvability_orthogonality {δ R T₀ Pr τ τc Zrot Zvib ρ Teq : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : 0 < ρ) (hTeq : 0 < Teq)
    (hτ : τ ≠ 0) (hPr : Pr ≠ 0)
    (u gradTeq : EuclideanSpace ℝ (Fin 3)) (gradU : Matrix (Fin 3) (Fin 3) ℝ) :
    let p := equilibriumPressure R ρ Teq
    let μ := shearViscosity τ p Pr
    let ζ := volumeViscosity δ R T₀ p (Zrot * τc) (Zvib * τc) Teq
    let γ := adiabaticIndex δ R T₀ Teq
    let Φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ := fun v ε i ↦
      ⟪ceHeatPolyA δ T₀ Teq (ceVel R Teq u v) (ceRot R Teq ε) (ceVib T₀ Teq i),
          (R / Real.sqrt (R * Teq)) • gradTeq⟫ +
        matrixDoubleDot (ceStressPolyB δ T₀ Teq Pr τ τc Zrot Zvib γ μ ζ
          (ceVel R Teq u v) (ceRot R Teq ε) (ceVib T₀ Teq i)) gradU
    kineticIntegral (fun v ε i ↦ localMaxwellianParam δ R T₀ ρ u Teq v ε i * Φ v ε i) = 0 ∧
    (∀ a : Fin 3, kineticIntegral (fun v ε i ↦ (v a - u a) *
      (localMaxwellianParam δ R T₀ ρ u Teq v ε i * Φ v ε i)) = 0) ∧
    kineticIntegral (fun v ε i ↦ ((1 / 2) * ‖v - u‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
      (localMaxwellianParam δ R T₀ ρ u Teq v ε i * Φ v ε i)) = 0 := by
  intro p μ ζ γ Φ
  let G := isoG ρ R Teq u; let Gr := esbgkGaussianRot δ R Teq; let Gv := esbgkGaussianVib T₀ Teq
  let V := ceVel R Teq u; let W := (R / Real.sqrt (R * Teq)) • gradTeq
  let B : ℝ → ℝ := fun ε ↦ ceRot R Teq ε - δ / 2
  let C : ℕ → ℝ := fun i ↦ ceVib T₀ Teq i - vibDof T₀ Teq / 2
  let cRot : ℝ := -((τc / τ) * Zrot * (γ - 1) - (ζ / μ) * Pr) * gradU.trace
  let cVib : ℝ := -((τc / τ) * Zvib * (γ - 1) - (ζ / μ) * Pr) * gradU.trace
  let Φv : Vec3 → ℝ := fun v ↦
    ((1 / 2) * ‖V v‖ ^ 2 - 5 / 2) * ⟪V v, W⟫ + matrixDoubleDot (ceStressPolyBTr Pr μ ζ (V v)) gradU
  let Lrot : Vec3 → ℝ := fun v ↦ ⟪V v, W⟫ + cRot
  let Lvib : Vec3 → ℝ := fun v ↦ ⟪V v, W⟫ + cVib
  have hΦ_split : ∀ v ε i, localMaxwellianParam δ R T₀ ρ u Teq v ε i * Φ v ε i =
      (Φv v * G v) * Gr ε * Gv i + (Lrot v * G v) * (B ε * Gr ε) * Gv i +
        (Lvib v * G v) * Gr ε * (C i * Gv i) := fun v ε i ↦ by
    have hheat : ⟪ceHeatPolyA δ T₀ Teq (V v) (ceRot R Teq ε) (ceVib T₀ Teq i), W⟫ =
        ((1 / 2) * ‖V v‖ ^ 2 - 5 / 2) * ⟪V v, W⟫ + B ε * ⟪V v, W⟫ + C i * ⟪V v, W⟫ := by
      rw [show ceHeatPolyA δ T₀ Teq (V v) (ceRot R Teq ε) (ceVib T₀ Teq i) =
          (((1 / 2) * ‖V v‖ ^ 2 - 5 / 2) + B ε + C i) • V v by
        ext a; simp only [ceHeatPolyA_apply, ceHeatPolyATr_apply, ceHeatPolyARot_apply,
          ceHeatPolyAVib_apply, PiLp.smul_apply, smul_eq_mul, B, C]; ring, inner_smul_left]
      simp; ring
    have hstress : matrixDoubleDot (ceStressPolyB δ T₀ Teq Pr τ τc Zrot Zvib γ μ ζ (V v)
        (ceRot R Teq ε) (ceVib T₀ Teq i)) gradU =
        matrixDoubleDot (ceStressPolyBTr Pr μ ζ (V v)) gradU + cRot * B ε + cVib * C i := by
      simp only [matrixDoubleDot_apply, ceStressPolyB_apply, ceStressPolyBRot_apply,
        ceStressPolyBVib_apply, cRot, cVib, B, C, Matrix.trace, Matrix.diag, Matrix.one_apply,
        Fin.sum_univ_three, ↓reduceIte, Fin.isValue, Fin.reduceEq]; ring
    dsimp only [Φ, Φv, Lrot, Lvib, G, isoG, Gr, Gv, V, W]
    rw [localMaxwellianParam_apply, esbgkGaussianParam_apply, hheat, hstress]; ring
  obtain ⟨⟨hr0, hr1, hrB, hrεB, hIB, hIεB⟩, ⟨hv0, hv1, hvC, hviC, hIC, hIiC⟩⟩ :=
    ce_rot_vib_centered_moments hδ hR hT₀ hTeq
  have htriple : ∀ (wv : Vec3 → ℝ),
      Integrable (fun v ↦ wv v * (Φv v * G v)) →
      Integrable (fun v ↦ wv v * (Lrot v * G v)) →
      Integrable (fun v ↦ wv v * (Lvib v * G v)) →
      (HasKineticIntegrals (fun v ε i ↦ wv v * (localMaxwellianParam δ R T₀ ρ u Teq v ε i *
          Φ v ε i)) ∧
        kineticIntegral (fun v ε i ↦ wv v * (localMaxwellianParam δ R T₀ ρ u Teq v ε i *
          Φ v ε i)) = ∫ v, wv v * (Φv v * G v)) ∧
      (HasKineticIntegrals (fun v ε i ↦ wv v * ε * (localMaxwellianParam δ R T₀ ρ u Teq v ε i *
          Φ v ε i)) ∧
        kineticIntegral (fun v ε i ↦ wv v * ε * (localMaxwellianParam δ R T₀ ρ u Teq v ε i *
          Φ v ε i)) = (∫ v, wv v * (Φv v * G v)) * eRot δ R Teq +
            (∫ v, wv v * (Lrot v * G v)) * ((δ / 2) * R * Teq)) ∧
      (HasKineticIntegrals (fun v ε i ↦ wv v * ((i : ℝ) * R * T₀) *
          (localMaxwellianParam δ R T₀ ρ u Teq v ε i * Φ v ε i)) ∧
        kineticIntegral (fun v ε i ↦ wv v * ((i : ℝ) * R * T₀) *
          (localMaxwellianParam δ R T₀ ρ u Teq v ε i * Φ v ε i)) =
          (∫ v, wv v * (Φv v * G v)) * eVib R T₀ Teq +
            (∫ v, wv v * (Lvib v * G v)) * (Teq * cvVib R T₀ Teq)) := by
    intro wv hIΦ hILr hILv
    have hgen : ∀ (wε : ℝ → ℝ) (wi : ℕ → ℝ),
        IntegrableOn (fun ε ↦ wε ε * Gr ε) (Ioi 0) →
        IntegrableOn (fun ε ↦ wε ε * (B ε * Gr ε)) (Ioi 0) →
        Summable (fun i ↦ wi i * Gv i) → Summable (fun i ↦ wi i * (C i * Gv i)) →
        HasKineticIntegrals (fun v ε i ↦ wv v * wε ε * wi i *
          (localMaxwellianParam δ R T₀ ρ u Teq v ε i * Φ v ε i)) ∧
        kineticIntegral (fun v ε i ↦ wv v * wε ε * wi i *
          (localMaxwellianParam δ R T₀ ρ u Teq v ε i * Φ v ε i)) =
          (∫ v, wv v * (Φv v * G v)) * (∫ ε in Ioi (0 : ℝ), wε ε * Gr ε) * (∑' i, wi i * Gv i) +
          (∫ v, wv v * (Lrot v * G v)) * (∫ ε in Ioi (0 : ℝ), wε ε * (B ε * Gr ε)) *
            (∑' i, wi i * Gv i) +
          (∫ v, wv v * (Lvib v * G v)) * (∫ ε in Ioi (0 : ℝ), wε ε * Gr ε) *
            (∑' i, wi i * (C i * Gv i)) := fun wε wi hε0 hεB hi0 hiC ↦ by
      have hk1 := hasKineticIntegrals_factor_mul3 hIΦ hε0 hi0
      have hk2 := hasKineticIntegrals_factor_mul3 hILr hεB hi0
      have hk3 := hasKineticIntegrals_factor_mul3 hILv hε0 hiC
      rw [show (fun v ε i ↦ wv v * wε ε * wi i *
          (localMaxwellianParam δ R T₀ ρ u Teq v ε i * Φ v ε i)) = fun v ε i ↦
          ((wv v * (Φv v * G v)) * (wε ε * Gr ε) * (wi i * Gv i) +
            (wv v * (Lrot v * G v)) * (wε ε * (B ε * Gr ε)) * (wi i * Gv i)) +
            (wv v * (Lvib v * G v)) * (wε ε * Gr ε) * (wi i * (C i * Gv i)) by
          ext v ε i; rw [hΦ_split v ε i]; ring]
      exact ⟨(hk1.add hk2).add hk3, by
        rw [kineticIntegral_add (hk1.add hk2) hk3, kineticIntegral_add hk1 hk2,
          kineticIntegral_factor_mul3, kineticIntegral_factor_mul3, kineticIntegral_factor_mul3]⟩
    have h1 := hgen 1 1 (by simpa only [Pi.one_apply, one_mul] using hr0)
      (by simpa only [Pi.one_apply, one_mul] using hrB)
      (by simpa only [Pi.one_apply, one_mul] using hv0)
      (by simpa only [Pi.one_apply, one_mul] using hvC)
    have h2 := hgen id 1 hr1 hrεB (by simpa only [Pi.one_apply, one_mul] using hv0)
      (by simpa only [Pi.one_apply, one_mul] using hvC)
    have h3 := hgen 1 (fun i : ℕ ↦ (i : ℝ) * R * T₀)
      (by simpa only [Pi.one_apply, one_mul] using hr0)
      (by simpa only [Pi.one_apply, one_mul] using hrB) hv1 hviC
    simp only [Pi.one_apply, one_mul, mul_one, id_eq] at h1 h2 h3
    exact ⟨⟨h1.1, by rw [h1.2, integral_esbgkGaussianRot hδ hR hTeq, hIB,
        tsum_esbgkGaussianVib hT₀ hTeq, hIC]; ring⟩,
      ⟨h2.1, by rw [h2.2, integral_energy_esbgkGaussianRot hδ hR hTeq, hIεB,
        tsum_esbgkGaussianVib hT₀ hTeq, hIC]; ring⟩,
      ⟨h3.1, by rw [h3.2, integral_esbgkGaussianRot hδ hR hTeq, hIB,
        tsum_energy_esbgkGaussianVib hT₀ hTeq, hIiC]; ring⟩⟩
  obtain ⟨⟨hIΦ0, hIΦa, hIΦn2⟩, hm0, hma, hmn2⟩ :=
    ce_velocity_integrable_and_moments (R := R) (ρ := ρ) (Teq := Teq) (Pr := Pr) (μ := μ) (ζ := ζ)
      hR hTeq u gradTeq gradU
  obtain ⟨hI0, hI1, hI2, _⟩ := integrable_V_coord_norm (ρ := ρ) hR hTeq u
  have hIL_norm (c : ℝ) (m : ℕ) : Integrable (fun v ↦ ‖V v‖ ^ m * ((⟪V v, W⟫ + c) * G v)) :=
    ((integrable_sum_fin3 fun b ↦ (hI1 b m).const_mul (W b)).fun_add
      ((hI0 m).const_mul c)).congr (Filter.Eventually.of_forall fun v ↦ by
        dsimp only; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          Fin.sum_univ_three]; simp only [star_trivial]; ring)
  have hIL_a (a : Fin 3) (c : ℝ) : Integrable (fun v ↦ V v a * ((⟪V v, W⟫ + c) * G v)) :=
    ((integrable_sum_fin3 fun b ↦ (hI2 a b 0).const_mul (W b)).fun_add
      ((hI1 a 0).const_mul c)).congr (Filter.Eventually.of_forall fun v ↦ by
        dsimp only; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          Fin.sum_univ_three]; simp only [star_trivial, pow_zero, mul_one]; ring)
  have hIL_int (c : ℝ) : ∫ v, (1 : ℝ) * ((⟪V v, W⟫ + c) * G v) = c * ρ := by
    have hIin : Integrable (fun v ↦ ⟪V v, W⟫ * G v) :=
      (integrable_sum_fin3 fun b ↦ (hI1 b 0).const_mul (W b)).congr
        (Filter.Eventually.of_forall fun v ↦ by
          dsimp only; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
            Fin.sum_univ_three]; simp only [star_trivial, pow_zero, mul_one]; ring)
    have hPi : ((R * Teq) • (1 : Mat3)).PosDef := Matrix.PosDef.one.smul (mul_pos hR hTeq)
    rw [show (fun v ↦ (1 : ℝ) * ((⟪V v, W⟫ + c) * G v)) = fun v ↦ ⟪V v, W⟫ * G v + c * G v by
        ext v; ring,
      integral_add hIin ((integrable_esbgkGaussianTr ρ u hPi).const_mul c),
      integral_isoGaussian_odd_zero ρ u _ (fun v ↦ ⟪V v, W⟫) (fun v ↦ by
        have hneg : V ((2 : ℝ) • u - v) = -V v := by
          ext j; simp only [V, ceVel_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
            smul_eq_mul]; ring
        rw [hneg, inner_neg_left]),
      zero_add, integral_const_mul, integral_esbgkGaussianTr ρ u hPi]
  have ht1 := htriple (fun _ ↦ 1) (by simpa only [one_mul] using hIΦ0)
    (by simpa only [pow_zero] using hIL_norm cRot 0)
    (by simpa only [pow_zero] using hIL_norm cVib 0)
  have hRT : 0 < R * Teq := mul_pos hR hTeq
  have hσ := Real.sqrt_pos.mpr hRT
  refine ⟨?_, fun a ↦ ?_, ?_⟩
  · simpa only [one_mul] using ht1.1.2.trans (by simpa only [one_mul] using hm0)
  · have hv_eq (v : Vec3) : v a - u a = Real.sqrt (R * Teq) * V v a := by
      dsimp only [V]; rw [ceVel_apply]; field_simp [hσ.ne']
    have hta := (htriple (fun v ↦ v a - u a)
      (((hIΦa a).const_mul (Real.sqrt (R * Teq))).congr
        (Filter.Eventually.of_forall fun v ↦ by dsimp only; rw [hv_eq v]; ring))
      (((hIL_a a cRot).const_mul (Real.sqrt (R * Teq))).congr
        (Filter.Eventually.of_forall fun v ↦ by dsimp only [Lrot]; rw [hv_eq v]; ring))
      (((hIL_a a cVib).const_mul (Real.sqrt (R * Teq))).congr
        (Filter.Eventually.of_forall fun v ↦ by dsimp only [Lvib]; rw [hv_eq v]; ring))).1.2
    rw [hta, show (fun v ↦ (v a - u a) * (Φv v * G v)) =
        fun v ↦ Real.sqrt (R * Teq) * (V v a * (Φv v * G v)) by ext v; rw [hv_eq v]; ring,
      integral_const_mul, hma a, mul_zero]
  · have hke_eq (v : Vec3) : (1 / 2) * ‖v - u‖ ^ 2 = (R * Teq) * ((1 / 2) * ‖V v‖ ^ 2) := by
      dsimp only [V, ceVel]
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div (Real.sqrt _), inv_pow,
        Real.sq_sqrt hRT.le]; field_simp [hRT.ne']
    have ht_ke := (htriple (fun v ↦ (1 / 2) * ‖v - u‖ ^ 2)
      ((hIΦn2.const_mul (R * Teq)).congr
        (Filter.Eventually.of_forall fun v ↦ by dsimp only; rw [hke_eq v]; ring))
      (((hIL_norm cRot 2).const_mul ((1 / 2) * (R * Teq))).congr
        (Filter.Eventually.of_forall fun v ↦ by dsimp only [Lrot]; rw [hke_eq v]; ring))
      (((hIL_norm cVib 2).const_mul ((1 / 2) * (R * Teq))).congr
        (Filter.Eventually.of_forall fun v ↦ by dsimp only [Lvib]; rw [hke_eq v]; ring))).1
    have hrot_int : HasKineticIntegrals (fun v ε i ↦
        ε * (localMaxwellianParam δ R T₀ ρ u Teq v ε i * Φ v ε i)) := by
      simpa only [one_mul] using ht1.2.1.1
    have hvib_int : HasKineticIntegrals (fun v ε i ↦
        ((i : ℝ) * R * T₀) * (localMaxwellianParam δ R T₀ ρ u Teq v ε i * Φ v ε i)) := by
      simpa only [one_mul] using ht1.2.2.1
    have hrot_val : kineticIntegral (fun v ε i ↦
        ε * (localMaxwellianParam δ R T₀ ρ u Teq v ε i * Φ v ε i)) =
        cRot * ρ * ((δ / 2) * R * Teq) := by
      have h := ht1.2.1.2; simp only [one_mul] at h
      rw [h, hm0, zero_mul, zero_add, show ∫ v, Lrot v * G v = cRot * ρ by
        simpa only [one_mul] using hIL_int cRot]
    have hvib_val : kineticIntegral (fun v ε i ↦
        ((i : ℝ) * R * T₀) * (localMaxwellianParam δ R T₀ ρ u Teq v ε i * Φ v ε i)) =
        cVib * ρ * (Teq * cvVib R T₀ Teq) := by
      have h := ht1.2.2.2; simp only [one_mul] at h
      rw [h, hm0, zero_mul, zero_add, show ∫ v, Lvib v * G v = cVib * ρ by
        simpa only [one_mul] using hIL_int cVib]
    have hke_val : ∫ v, (1 / 2) * ‖v - u‖ ^ 2 * (Φv v * G v) =
        (R * Teq) * ((3 / 2) * Pr * (ζ / μ) * ρ * gradU.trace) := by
      rw [show (fun v ↦ (1 / 2) * ‖v - u‖ ^ 2 * (Φv v * G v)) =
          fun v ↦ (R * Teq) * ((1 / 2) * ‖V v‖ ^ 2 * (Φv v * G v)) by ext v; rw [hke_eq v]; ring,
        integral_const_mul, hmn2]
    rw [show (fun (v : Vec3) (ε : ℝ) (i : ℕ) ↦ ((1 / 2) * ‖v - u‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
          (localMaxwellianParam δ R T₀ ρ u Teq v ε i * Φ v ε i)) = fun v ε i ↦
          ((1 / 2) * ‖v - u‖ ^ 2 * (localMaxwellianParam δ R T₀ ρ u Teq v ε i * Φ v ε i) +
            ε * (localMaxwellianParam δ R T₀ ρ u Teq v ε i * Φ v ε i)) +
            ((i : ℝ) * R * T₀) * (localMaxwellianParam δ R T₀ ρ u Teq v ε i * Φ v ε i) by
          ext v ε i; ring,
      kineticIntegral_add (ht_ke.1.add hrot_int) hvib_int,
      kineticIntegral_add ht_ke.1 hrot_int, ht_ke.2, hke_val, hrot_val, hvib_val]
    have hcv := (cvTot_pos hδ hR hT₀ hTeq).ne'
    have hz := zeta_div_mu_mul_Pr (δ := δ) (R := R) (T₀ := T₀) (Pr := Pr) (τ := τ) (τc := τc)
      (Zrot := Zrot) (Zvib := Zvib) (ρ := ρ) (Teq := Teq) hR.ne' hρ.ne' hTeq.ne' hτ hPr hcv
    have hmul : (ζ / μ) * Pr * ((3 / 2) * R + (δ / 2) * R + cvVib R T₀ Teq) =
        (τc / τ) * (γ - 1) * (Zrot * ((δ / 2) * R) + Zvib * cvVib R T₀ Teq) := by
      have hcv_eq : (3 / 2) * R + (δ / 2) * R + cvVib R T₀ Teq = cvTot δ R T₀ Teq := by
        rw [cvTot_apply, cvTr_apply, cvRot_apply]
      rw [hcv_eq]; dsimp only [p, μ, ζ, γ] at hz ⊢; rw [hz, cvRot_apply]; field_simp [hcv]
    dsimp only [cRot, cVib, p, μ, ζ, γ] at hmul ⊢
    linear_combination ρ * Teq * gradU.trace * hmul

/-- Non-degenerate witness instantiating `chapmanEnskog_solvability_orthogonality` on diatomic
nitrogen parameters (`δ = 2`, `Pr = 3/4`, `Z_{rot} = 5`, `Z_{vib} = 10`, `T₀ = 1000`, `T_{eq} = 1`)
with nonzero temperature gradient `∇T_{eq} ≠ 0` and nonzero velocity gradient `∇u ≠ 0`. -/
theorem chapmanEnskog_solvability_orthogonality_witness :
    ∃ (δ R T₀ Pr τ τc Zrot Zvib ρ Teq : ℝ)
      (u gradTeq : EuclideanSpace ℝ (Fin 3)) (gradU : Matrix (Fin 3) (Fin 3) ℝ),
      0 < δ ∧ 0 < R ∧ 0 < T₀ ∧ 0 < ρ ∧ 0 < Teq ∧ τ ≠ 0 ∧ Pr ≠ 0 ∧
      gradTeq ≠ 0 ∧ gradU ≠ 0 ∧
      let p := equilibriumPressure R ρ Teq
      let μ := shearViscosity τ p Pr
      let ζ := volumeViscosity δ R T₀ p (Zrot * τc) (Zvib * τc) Teq
      let γ := adiabaticIndex δ R T₀ Teq
      let Φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ := fun v ε i ↦
        ⟪ceHeatPolyA δ T₀ Teq (ceVel R Teq u v) (ceRot R Teq ε) (ceVib T₀ Teq i),
            (R / Real.sqrt (R * Teq)) • gradTeq⟫ +
          matrixDoubleDot (ceStressPolyB δ T₀ Teq Pr τ τc Zrot Zvib γ μ ζ
            (ceVel R Teq u v) (ceRot R Teq ε) (ceVib T₀ Teq i)) gradU
      kineticIntegral (fun v ε i ↦ localMaxwellianParam δ R T₀ ρ u Teq v ε i * Φ v ε i) = 0 ∧
      (∀ a : Fin 3, kineticIntegral (fun v ε i ↦ (v a - u a) *
        (localMaxwellianParam δ R T₀ ρ u Teq v ε i * Φ v ε i)) = 0) ∧
      kineticIntegral (fun v ε i ↦ ((1 / 2) * ‖v - u‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
        (localMaxwellianParam δ R T₀ ρ u Teq v ε i * Φ v ε i)) = 0 := by
  let u : Vec3 := WithLp.toLp 2 ![1, 0, 0]
  let gradTeq : Vec3 := WithLp.toLp 2 ![1, 2, 0]
  let gradU : Mat3 := Matrix.diagonal ![1, 2, -1]
  have hgT : gradTeq ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun w : Vec3 ↦ w 0) h; simp [gradTeq] at h0
  have hgU : gradU ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun M : Mat3 ↦ M 0 0) h; simp [gradU] at h0
  obtain ⟨h1, h2, h3⟩ := chapmanEnskog_solvability_orthogonality (δ := 2) (R := 1) (T₀ := 1000)
    (Pr := 3 / 4) (τ := 1) (τc := 1) (Zrot := 5) (Zvib := 10) (ρ := 1) (Teq := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) u gradTeq gradU
  exact ⟨2, 1, 1000, 3 / 4, 1, 1, 5, 10, 1, 1, u, gradTeq, gradU,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hgT, hgU, h1, h2, h3⟩

end Papers.arxiv_2202_10906
