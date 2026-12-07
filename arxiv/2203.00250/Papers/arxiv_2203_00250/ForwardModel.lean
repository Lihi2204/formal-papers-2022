module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhuang Song, Yanying Wang, Dong Liu, "A
   nonlinear weighted anisotropic total variation regularization for electrical impedance
   tomography", arXiv:2203.00250 (v1), https://arxiv.org/abs/2203.00250. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.CompleteElectrode.Sensitivity
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2203_00250.ElectrodeIndexing
public import Papers.arxiv_2203_00250.ThoraxPhantom

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Neighboring-Protocol Complete Electrode Forward Model, Reciprocity, and Linearized Sensitivity

Formalizes the complex admittivity distribution, the `E`-electrode neighboring current protocol,
the Complete Electrode Model (CEM) forward problem, adjacent boundary voltages, exact reciprocity
and power decomposition, the Calderón–Geselowitz perturbation identity and quadratic linearization
remainder, and the 16-electrode 2D thorax disk instantiation from Section II and Sections V-A–V-B
of Yizhuang Song, Yanying Wang, and Dong Liu, *"A nonlinear weighted anisotropic total variation
regularization for electrical impedance tomography"*, `arXiv:2203.00250v1`, under standard Lean
axioms.

## Main declarations

- `admittivity`, `neighboringCurrent`, `neighboringCurrent_mem_meanZeroSubmodule`,
  `sum_neighboringCurrent_eq_zero`, `neighboringCemSolution`, `neighboringPotential`,
  `neighboringElectrodePotential`, `isWeakCemSolution_neighboring_of_normalFlux`,
  `existsUnique_neighboring_cemSolution`, `adjacentVoltage`, `adjacentVoltage_symm`,
  `adjacentVoltage_eq_interior_add_boundary`, `adjacentVoltage_eq_interior_of_traceGap_zero`,
  `adjacentVoltage_sub_interior_eq_shunt`, `adjacentVoltage_sub_interior_eq_contactFlux`,
  `voltagePerturbation`, `mul_voltagePerturbation_eq_neg_integral`,
  `mul_voltagePerturbation_add_integral_eq_remainder`,
  `abs_mul_voltagePerturbation_add_integral_le`,
  `abs_voltagePerturbation_add_inv_mul_integral_le`, `hasDerivAt_mul_voltagePerturbation`.
- `thoraxElectrodeCenter`, `thoraxElectrodeCap`, `pairwise_disjoint_closure_thoraxElectrodeCap`,
  `existsUnique_thoraxDisk_unit_cemSolution`, `existsUnique_thoraxDisk_lungPhantom_cemSolution`,
  `thoraxDisk_unit_adjacentVoltage_symm`, `thoraxDisk_lungPhantom_adjacentVoltage_symm`,
  `gradient_thoraxDisk_unit_neighboringPotential_ne_zero`,
  `gradient_thoraxDisk_lungPhantom_neighboringPotential_ne_zero`,
  `exists_thoraxDisk_reci_diff_sign_counterexample`.

## Source correspondence

Section II (`tbme_weighted_anisotropicTV_20220301.tex`, lines 175–207) and Sections V-A–V-B
(lines 334, 361–363) of `arXiv:2203.00250v1`: `\gamma = \sigma + i \omega \epsilon` (line 177),
Eq. (1) (lines 180–192), `V_i^j[\sigma]` and Eq. (2) (lines 193–197),
Eq. (3) (lines 202–207), and the 16-electrode 2D thorax setup (lines 334, 361–363).

## Formalization notes

In Section II (`tbme_weighted_anisotropicTV_20220301.tex`, line 204), Eq. (3) omits
the minus sign in `I(V_i^j[\sigma] - V_i^j[\sigma_0]) = -\int_\Omega \delta\sigma \, \nabla
u_\sigma^i \cdot \nabla u_0^j` (`mul_voltagePerturbation_eq_neg_integral`,
`hasDerivAt_mul_voltagePerturbation`); `exists_thoraxDisk_reci_diff_sign_counterexample` gives a
compactly supported `0 \le \delta\sigma \le 1` on `thoraxDiskOpens` where the two sides have
strictly opposite signs.
-/

public section

open Bornology CompleteElectrode Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2203_00250

/-! ### 1. Complex Admittivity and Neighboring Current Protocol -/

/-- Complex admittivity `σ(r) + i ω ε(r)` from conductivity `σ`, permittivity `ε`, and `ω`. -/
noncomputable def admittivity {X : Type*} (σ ε : X → ℝ) (ω : ℝ) (r : X) : ℂ :=
  (σ r : ℂ) + Complex.I * (ω : ℂ) * (ε r : ℂ)
/-- Unapplied definitional formula for `admittivity`. -/
theorem admittivity_def {X : Type*} (σ ε : X → ℝ) (ω : ℝ) :
    admittivity σ ε ω = fun r ↦ (σ r : ℂ) + Complex.I * (ω : ℂ) * (ε r : ℂ) := by rfl
/-- Pointwise evaluation formula for `admittivity`. -/
theorem admittivity_apply {X : Type*} (σ ε : X → ℝ) (ω : ℝ) (r : X) :
    admittivity σ ε ω r = (σ r : ℂ) + Complex.I * (ω : ℂ) * (ε r : ℂ) := by rfl
/-- Real part of `admittivity` recovers the electrical conductivity `σ`. -/
@[simp, grind =] theorem admittivity_re {X : Type*} (σ ε : X → ℝ) (ω : ℝ) (r : X) :
    (admittivity σ ε ω r).re = σ r := by simp [admittivity_apply]
/-- Imaginary part of `admittivity` equals `ω * ε r`. -/
@[simp, grind =] theorem admittivity_im {X : Type*} (σ ε : X → ℝ) (ω : ℝ) (r : X) :
    (admittivity σ ε ω r).im = ω * ε r := by simp [admittivity_apply]
/-- At zero angular frequency `ω = 0`, `admittivity` reduces to `(σ r : ℂ)`. -/
@[simp, grind =] theorem admittivity_zero_freq {X : Type*} (σ ε : X → ℝ) (r : X) :
    admittivity σ ε 0 r = (σ r : ℂ) := by simp [admittivity_apply]

/-- Neighboring current pattern of amplitude `I` on `(j, nextElectrode j)`. -/
noncomputable def neighboringCurrent {E : ℕ} [NeZero E] (I : ℝ) (j : Fin E) :
    EuclideanSpace ℝ (Fin E) :=
  WithLp.toLp 2 fun k : Fin E ↦ (if k = j then I else 0) - (if k = nextElectrode j then I else 0)
/-- Unapplied definitional formula for `neighboringCurrent`. -/
theorem neighboringCurrent_def {E : ℕ} [NeZero E] : neighboringCurrent (E := E) = fun I j ↦
    WithLp.toLp 2 fun k ↦ (if k = j then I else 0) - (if k = nextElectrode j then I else 0) := by
  rfl
/-- Coordinate evaluation of `neighboringCurrent`. -/
@[simp, grind =] theorem neighboringCurrent_apply {E : ℕ} [NeZero E] (I : ℝ) (j k : Fin E) :
    neighboringCurrent I j k =
      (if k = j then I else 0) - (if k = nextElectrode j then I else 0) := by rfl
/-- Zero current amplitude yields the zero current pattern. -/
@[simp, grind =] theorem neighboringCurrent_zero {E : ℕ} [NeZero E] (j : Fin E) :
    neighboringCurrent 0 j = 0 := by ext k; simp
/-- At electrode `j`, `neighboringCurrent I j` injects `+I` when `2 ≤ E`. -/
theorem neighboringCurrent_self {E : ℕ} [NeZero E] (hE : 2 ≤ E) (I : ℝ) (j : Fin E) :
    neighboringCurrent I j j = I := by simp [(nextElectrode_ne_self hE j).symm]
/-- At `nextElectrode j`, `neighboringCurrent I j` extracts `-I` when `2 ≤ E`. -/
theorem neighboringCurrent_next {E : ℕ} [NeZero E] (hE : 2 ≤ E) (I : ℝ) (j : Fin E) :
    neighboringCurrent I j (nextElectrode j) = -I := by simp [nextElectrode_ne_self hE j]
/-- Away from `j` and `nextElectrode j`, `neighboringCurrent I j` vanishes. -/
theorem neighboringCurrent_of_ne {E : ℕ} [NeZero E] (I : ℝ) {j k : Fin E}
    (hkj : k ≠ j) (hkn : k ≠ nextElectrode j) : neighboringCurrent I j k = 0 := by simp [hkj, hkn]
/-- Every neighboring current pattern satisfies conservation of total current (`∑ k, I_k = 0`). -/
theorem neighboringCurrent_mem_meanZeroSubmodule {E : ℕ} [NeZero E] (I : ℝ) (j : Fin E) :
    neighboringCurrent I j ∈ meanZeroSubmodule (Fin E) := by
  rw [mem_meanZeroSubmodule_iff]; simp [Finset.sum_sub_distrib]
/-- For `2 ≤ E` and `I ≠ 0`, `neighboringCurrent I j` is nonzero. -/
theorem neighboringCurrent_ne_zero {E : ℕ} [NeZero E] (hE : 2 ≤ E) {I : ℝ} (hI : I ≠ 0)
    (j : Fin E) : neighboringCurrent I j ≠ 0 := fun h0 ↦
  hI ((neighboringCurrent_self hE I j).symm.trans (congrArg (fun v : EuclideanSpace ℝ _ ↦ v j) h0))
/-- Summing `neighboringCurrent I j` over all `E` cyclic electrode pairs telescopes to `0`. -/
theorem sum_neighboringCurrent_eq_zero {E : ℕ} [NeZero E] (I : ℝ) :
    ∑ j : Fin E, neighboringCurrent I j = 0 := by
  let f : Fin E → EuclideanSpace ℝ (Fin E) :=
    fun m ↦ WithLp.toLp 2 fun k : Fin E ↦ if k = m then I else 0
  simp_rw [show ∀ j, neighboringCurrent I j = f j - f (nextElectrode j) from fun _ ↦ by ext; rfl]
  exact sum_sub_nextElectrode f

/-! ### 2. Forward CEM Problem, Adjacent Voltages, and Reciprocity -/

section ForwardOperators
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {E : ℕ} [NeZero E] {Ω : Opens (WithLp 2 (ℝ × F))} {L : ℝ≥0}
  (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
  (elec : Fin E → Set (WithLp 2 (ℝ × F))) (z : Fin E → ℝ) (σ : WithLp 2 (ℝ × F) → ℝ)
  (hσ_meas : AEStronglyMeasurable σ (volume.restrict (SetLike.coe Ω)))
  (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), |σ x| ≤ M)

/-- Coupled CEM weak solution `(u^j, U^j)` for the `j`-th neighboring current injection. -/
noncomputable def neighboringCemSolution (I : ℝ) (j : Fin E) : CemSpace Ω (Fin E) :=
  cemSolution hΩ hb elec z σ hσ_meas hσ_bdd (neighboringCurrent I j)
/-- Definitional formula for `neighboringCemSolution`. -/
theorem neighboringCemSolution_def (I : ℝ) (j : Fin E) :
    neighboringCemSolution hΩ hb elec z σ hσ_meas hσ_bdd I j =
      cemSolution hΩ hb elec z σ hσ_meas hσ_bdd (neighboringCurrent I j) := by rfl
/-- Interior potential `u^j ∈ W^{1,2}(Ω)` for the `j`-th neighboring current injection. -/
noncomputable def neighboringPotential (I : ℝ) (j : Fin E) : W1p volume Ω 2 :=
  (neighboringCemSolution hΩ hb elec z σ hσ_meas hσ_bdd I j).fst
/-- Definitional formula for `neighboringPotential`. -/
theorem neighboringPotential_def (I : ℝ) (j : Fin E) :
    neighboringPotential hΩ hb elec z σ hσ_meas hσ_bdd I j =
      (cemSolution hΩ hb elec z σ hσ_meas hσ_bdd (neighboringCurrent I j)).fst := by rfl
/-- Grounded electrode potential `U^j ∈ ℝ^E` for the `j`-th neighboring current injection. -/
noncomputable def neighboringElectrodePotential (I : ℝ) (j : Fin E) : EuclideanSpace ℝ (Fin E) :=
  electrodePotential hΩ hb elec z σ hσ_meas hσ_bdd (neighboringCurrent I j)
/-- Definitional formula for `neighboringElectrodePotential`. -/
theorem neighboringElectrodePotential_def (I : ℝ) (j : Fin E) :
    neighboringElectrodePotential hΩ hb elec z σ hσ_meas hσ_bdd I j =
      electrodePotential hΩ hb elec z σ hσ_meas hσ_bdd (neighboringCurrent I j) := by rfl
/-- Zero grounding of `neighboringElectrodePotential` across all `E` electrodes. -/
@[simp, grind =] theorem sum_neighboringElectrodePotential_eq_zero (I : ℝ) (j : Fin E) :
    ∑ k : Fin E, neighboringElectrodePotential hΩ hb elec z σ hσ_meas hσ_bdd I j k = 0 :=
  sum_electrodePotential_eq_zero hΩ hb elec z σ hσ_meas hσ_bdd (neighboringCurrent I j)
/-- Adjacent boundary voltage `V_i^j[σ] = U_i^j[σ] - U_{i+1}^j[σ]` (`j` = inj., `i` = meas.). -/
noncomputable def adjacentVoltage (I : ℝ) (j i : Fin E) : ℝ :=
  neighboringElectrodePotential hΩ hb elec z σ hσ_meas hσ_bdd I j i -
    neighboringElectrodePotential hΩ hb elec z σ hσ_meas hσ_bdd I j (nextElectrode i)
/-- Definitional formula for `adjacentVoltage`. -/
theorem adjacentVoltage_def (I : ℝ) (j i : Fin E) :
    adjacentVoltage hΩ hb elec z σ hσ_meas hσ_bdd I j i =
      neighboringElectrodePotential hΩ hb elec z σ hσ_meas hσ_bdd I j i -
      neighboringElectrodePotential hΩ hb elec z σ hσ_meas hσ_bdd I j (nextElectrode i) := by rfl
/-- At zero current amplitude `I = 0`, `adjacentVoltage` vanishes. -/
@[simp, grind =] theorem adjacentVoltage_zero (j i : Fin E) :
    adjacentVoltage hΩ hb elec z σ hσ_meas hσ_bdd 0 j i = 0 := by
  simp [adjacentVoltage_def, neighboringElectrodePotential_def]

/-- **Fundamental neighboring impedance-pairing identity**: `I * V_i^j[σ]` equals the CEM
impedance pairing of `neighboringCurrent I i` against `neighboringCurrent I j`. -/
theorem mul_adjacentVoltage_eq_impedancePairing (I : ℝ) (j i : Fin E) :
    I * adjacentVoltage hΩ hb elec z σ hσ_meas hσ_bdd I j i =
      impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd
        (neighboringCurrent I i) (neighboringCurrent I j) := by
  rw [impedancePairing_eq_sum, adjacentVoltage_def, neighboringElectrodePotential_def]
  set U := electrodePotential hΩ hb elec z σ hσ_meas hσ_bdd (neighboringCurrent I j)
  rw [show (∑ k : Fin E, neighboringCurrent I i k * U k) = (∑ k, if k = i then I * U k else 0) -
      ∑ k, if k = nextElectrode i then I * U k else 0 by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [sub_mul, ite_mul]]
  simp [mul_sub]

/-- **Exact CEM voltage reciprocity**: when `cemBilinForm` is coercive, `V_i^j[σ] = V_j^i[σ]`. -/
theorem adjacentVoltage_symm
    (hB : IsCoercive (E := CemSpace Ω (Fin E)) (cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd))
    (I : ℝ) (j i : Fin E) :
    adjacentVoltage hΩ hb elec z σ hσ_meas hσ_bdd I j i =
      adjacentVoltage hΩ hb elec z σ hσ_meas hσ_bdd I i j := by
  rcases eq_or_ne I 0 with rfl | hI; · simp
  refine mul_left_cancel₀ hI ((mul_adjacentVoltage_eq_impedancePairing ..).trans <|
    (impedancePairing_symm hΩ hb elec z σ hσ_meas hσ_bdd hB _ _).trans
      (mul_adjacentVoltage_eq_impedancePairing ..).symm)

/-- **Exact CEM power decomposition of adjacent boundary voltage** into interior Dirichlet
integral plus electrode contact-impedance shunt sum. -/
theorem adjacentVoltage_eq_interior_add_boundary
    (hB : IsCoercive (E := CemSpace Ω (Fin E)) (cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd))
    {I : ℝ} (hI : I ≠ 0) (j i : Fin E) :
    let u_i := neighboringPotential hΩ hb elec z σ hσ_meas hσ_bdd I i
    let u_j := neighboringPotential hΩ hb elec z σ hσ_meas hσ_bdd I j
    let U_i := neighboringElectrodePotential hΩ hb elec z σ hσ_meas hσ_bdd I i
    let U_j := neighboringElectrodePotential hΩ hb elec z σ hσ_meas hσ_bdd I j
    adjacentVoltage hΩ hb elec z σ hσ_meas hσ_bdd I j i =
      I⁻¹ * (∫ x in (SetLike.coe Ω), σ x * ⟪W1p.gradient u_i x, W1p.gradient u_j x⟫_ℝ) +
      I⁻¹ * ∑ k : Fin E, (z k)⁻¹ * ∫ x in elec k,
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u_i x - U_i k) *
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u_j x - U_j k)
        ∂frontierMeasure Ω := by
  intro u_i u_j U_i U_j
  rw [show adjacentVoltage hΩ hb elec z σ hσ_meas hσ_bdd I j i =
      I⁻¹ * (I * adjacentVoltage hΩ hb elec z σ hσ_meas hσ_bdd I j i) by
      rw [← mul_assoc, inv_mul_cancel₀ hI, one_mul],
    mul_adjacentVoltage_eq_impedancePairing,
    impedancePairing_eq_interior_add_boundary hΩ hb elec z σ hσ_meas hσ_bdd hB, mul_add]
  simp only [u_i, u_j, U_i, U_j, neighboringPotential_def,
    neighboringElectrodePotential_def, electrodePotential_def]

/-- **Shunt-model interior reciprocity formula (Section II, Eq. (2))**: for any field-electrode
pair `v = (v_u, V) ∈ CemSpace Ω (Fin E)` whose electrode trace gap vanishes a.e. on every
electrode `elec k`, the adjacent electrode potential difference `V i - V (nextElectrode i)` equals
`I⁻¹ * ∫_Ω σ ⟪∇u^i, ∇v_u⟫`, where `u^i` is the CEM potential for the `i`-th neighboring
injection. -/
theorem adjacentVoltage_eq_interior_of_traceGap_zero
    (hB : IsCoercive (E := CemSpace Ω (Fin E)) (cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd))
    {I : ℝ} (hI : I ≠ 0) (i : Fin E) (v : CemSpace Ω (Fin E))
    (hgap : ∀ k : Fin E, ∀ᵐ x ∂(frontierMeasure Ω).restrict (elec k),
      W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v.fst x =
      (v.snd : EuclideanSpace ℝ (Fin E)) k) :
    (v.snd : EuclideanSpace ℝ (Fin E)) i -
        (v.snd : EuclideanSpace ℝ (Fin E)) (nextElectrode i) =
      I⁻¹ * ∫ x in (SetLike.coe Ω), σ x *
        ⟪W1p.gradient (neighboringPotential hΩ hb elec z σ hσ_meas hσ_bdd I i) x,
          W1p.gradient v.fst x⟫_ℝ := by
  rw [eq_inv_mul_iff_mul_eq₀ hI]
  have hweak := (isWeakCemSolution_iff hΩ hb elec z σ hσ_meas hσ_bdd
    (neighboringCurrent I i) _).mp
    (isWeakCemSolution_cemSolution_of_isCoercive hB (neighboringCurrent I i)) v
  rw [cemBilinForm_apply, currentFunctional_eq_sum] at hweak
  have hsum_bd :
      ∑ k : Fin E, (z k)⁻¹ * ∫ x in elec k,
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
            (neighboringPotential hΩ hb elec z σ hσ_meas hσ_bdd I i) x -
          neighboringElectrodePotential hΩ hb elec z σ hσ_meas hσ_bdd I i k) *
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v.fst x -
          (v.snd : EuclideanSpace ℝ (Fin E)) k) ∂frontierMeasure Ω = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_eq_zero_of_ae (by filter_upwards [hgap k] with x hx; rw [hx, sub_self, mul_zero,
      Pi.zero_apply]), mul_zero]
  have hcurr :
      ∑ k : Fin E, neighboringCurrent I i k * (v.snd : EuclideanSpace ℝ (Fin E)) k =
        I * ((v.snd : EuclideanSpace ℝ (Fin E)) i -
          (v.snd : EuclideanSpace ℝ (Fin E)) (nextElectrode i)) := by
    set V := (v.snd : EuclideanSpace ℝ (Fin E))
    rw [show (∑ k : Fin E, neighboringCurrent I i k * V k) =
        (∑ k, if k = i then I * V k else 0) -
          ∑ k, if k = nextElectrode i then I * V k else 0 by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [sub_mul, ite_mul]]
    simp [mul_sub]
  rw [neighboringPotential_def, neighboringElectrodePotential_def,
    electrodePotential_def] at hsum_bd
  rw [hsum_bd, add_zero, hcurr] at hweak
  rw [neighboringPotential_def]
  exact hweak.symm

/-- **Boundary shunt discrepancy identity**: isolates the exact difference between the CEM
adjacent voltage `V_i^j[σ]` and the interior Dirichlet integral
`I⁻¹ ∫_Ω σ ⟪∇u^i, ∇u^j⟫`. -/
theorem adjacentVoltage_sub_interior_eq_shunt
    (hB : IsCoercive (E := CemSpace Ω (Fin E)) (cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd))
    {I : ℝ} (hI : I ≠ 0) (j i : Fin E) :
    let u_i := neighboringPotential hΩ hb elec z σ hσ_meas hσ_bdd I i
    let u_j := neighboringPotential hΩ hb elec z σ hσ_meas hσ_bdd I j
    let U_i := neighboringElectrodePotential hΩ hb elec z σ hσ_meas hσ_bdd I i
    let U_j := neighboringElectrodePotential hΩ hb elec z σ hσ_meas hσ_bdd I j
    adjacentVoltage hΩ hb elec z σ hσ_meas hσ_bdd I j i -
        I⁻¹ * (∫ x in (SetLike.coe Ω),
          σ x * ⟪W1p.gradient u_i x, W1p.gradient u_j x⟫_ℝ) =
      I⁻¹ * ∑ k : Fin E, (z k)⁻¹ * ∫ x in elec k,
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u_i x - U_i k) *
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u_j x - U_j k)
        ∂frontierMeasure Ω := by
  intro u_i u_j U_i U_j
  rw [adjacentVoltage_eq_interior_add_boundary hΩ hb elec z σ hσ_meas hσ_bdd hB hI j i]
  exact add_sub_cancel_left _ _

/-- **Contact-impedance discrepancy formula (Section II, Eq. (2))**: whenever boundary fluxes
`qn_i, qn_j` satisfy the CEM contact-impedance condition `tr u + z_k q_n = U_k` a.e. on each
electrode `elec k`, the discrepancy `V_i^j[σ] - I⁻¹ ∫_Ω σ ⟪∇u^i, ∇u^j⟫` equals
`I⁻¹ ∑_k z_k ∫_{elec k} qn_i qn_j`, vanishing linearly as `z_k → 0`. -/
theorem adjacentVoltage_sub_interior_eq_contactFlux
    (hB : IsCoercive (E := CemSpace Ω (Fin E)) (cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd))
    {I : ℝ} (hI : I ≠ 0) (hz : ∀ k : Fin E, z k ≠ 0)
    {qn_i qn_j : WithLp 2 (ℝ × F) → ℝ} (j i : Fin E)
    (himped_i : ∀ k : Fin E, ∀ᵐ x ∂(frontierMeasure Ω).restrict (elec k),
      W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
        (neighboringPotential hΩ hb elec z σ hσ_meas hσ_bdd I i) x + z k * qn_i x =
      neighboringElectrodePotential hΩ hb elec z σ hσ_meas hσ_bdd I i k)
    (himped_j : ∀ k : Fin E, ∀ᵐ x ∂(frontierMeasure Ω).restrict (elec k),
      W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
        (neighboringPotential hΩ hb elec z σ hσ_meas hσ_bdd I j) x + z k * qn_j x =
      neighboringElectrodePotential hΩ hb elec z σ hσ_meas hσ_bdd I j k) :
    adjacentVoltage hΩ hb elec z σ hσ_meas hσ_bdd I j i -
        I⁻¹ * (∫ x in (SetLike.coe Ω),
          σ x * ⟪W1p.gradient (neighboringPotential hΩ hb elec z σ hσ_meas hσ_bdd I i) x,
            W1p.gradient (neighboringPotential hΩ hb elec z σ hσ_meas hσ_bdd I j) x⟫_ℝ) =
      I⁻¹ * ∑ k : Fin E, z k * ∫ x in elec k, qn_i x * qn_j x ∂frontierMeasure Ω := by
  rw [adjacentVoltage_sub_interior_eq_shunt hΩ hb elec z σ hσ_meas hσ_bdd hB hI j i]
  refine congrArg (I⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hae : ∀ᵐ x ∂(frontierMeasure Ω).restrict (elec k),
      (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
          (neighboringPotential hΩ hb elec z σ hσ_meas hσ_bdd I i) x -
        neighboringElectrodePotential hΩ hb elec z σ hσ_meas hσ_bdd I i k) *
      (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
          (neighboringPotential hΩ hb elec z σ hσ_meas hσ_bdd I j) x -
        neighboringElectrodePotential hΩ hb elec z σ hσ_meas hσ_bdd I j k) =
      (z k * z k) * (qn_i x * qn_j x) := by
    filter_upwards [himped_i k, himped_j k] with x hxi hxj
    have h1 : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
        (neighboringPotential hΩ hb elec z σ hσ_meas hσ_bdd I i) x -
        neighboringElectrodePotential hΩ hb elec z σ hσ_meas hσ_bdd I i k =
          -(z k * qn_i x) := by
      linarith
    have h2 : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
        (neighboringPotential hΩ hb elec z σ hσ_meas hσ_bdd I j) x -
        neighboringElectrodePotential hΩ hb elec z σ hσ_meas hσ_bdd I j k =
          -(z k * qn_j x) := by
      linarith
    rw [h1, h2]; ring
  rw [integral_congr_ae hae, integral_const_mul, ← mul_assoc, inv_mul_cancel_left₀ (hz k)]
end ForwardOperators

/-! ### 3. Classical-to-Weak Bridge, Solvability, and Perturbation Linearization -/

section PerturbationDefs
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {E : ℕ} [NeZero E] {Ω : Opens (WithLp 2 (ℝ × F))} {L : ℝ≥0}
  (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
  (elec : Fin E → Set (WithLp 2 (ℝ × F))) (z : Fin E → ℝ) (σ σ₀ : WithLp 2 (ℝ × F) → ℝ)
  (hσ_meas : AEStronglyMeasurable σ (volume.restrict (SetLike.coe Ω)))
  (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), |σ x| ≤ M)
  (hσ₀_meas : AEStronglyMeasurable σ₀ (volume.restrict (SetLike.coe Ω)))
  (hσ₀_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), |σ₀ x| ≤ M)

/-- Adjacent boundary voltage perturbation `δV_i^j[σ] = V_i^j[σ] - V_i^j[σ₀]` (`j` = injection,
`i` = measurement). -/
noncomputable def voltagePerturbation (I : ℝ) (j i : Fin E) : ℝ :=
  adjacentVoltage hΩ hb elec z σ hσ_meas hσ_bdd I j i -
    adjacentVoltage hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I j i
/-- Definitional formula for `voltagePerturbation`. -/
theorem voltagePerturbation_def (I : ℝ) (j i : Fin E) :
    voltagePerturbation hΩ hb elec z σ σ₀ hσ_meas hσ_bdd hσ₀_meas hσ₀_bdd I j i =
      adjacentVoltage hΩ hb elec z σ hσ_meas hσ_bdd I j i -
        adjacentVoltage hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I j i := by rfl
/-- At zero current amplitude `I = 0`, `voltagePerturbation` vanishes. -/
@[simp, grind =] theorem voltagePerturbation_zero (j i : Fin E) :
    voltagePerturbation hΩ hb elec z σ σ₀ hσ_meas hσ_bdd hσ₀_meas hσ₀_bdd 0 j i = 0 := by
  simp [voltagePerturbation_def]
/-- When `σ = σ₀`, `voltagePerturbation` vanishes identically. -/
@[simp, grind =] theorem voltagePerturbation_self (I : ℝ) (j i : Fin E) :
    voltagePerturbation hΩ hb elec z σ₀ σ₀ hσ₀_meas hσ₀_bdd hσ₀_meas hσ₀_bdd I j i = 0 :=
  sub_self _
end PerturbationDefs

section SolvabilityAndSensitivity
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {E : ℕ} [NeZero E] {Ω : Opens (WithLp 2 (ℝ × F))} {L : ℝ≥0}

/-- **Classical-to-weak bridge for the neighboring CEM forward system.** -/
theorem isWeakCemSolution_neighboring_of_normalFlux (hE : 2 ≤ E)
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    {elec : Fin E → Set (WithLp 2 (ℝ × F))} (helec_meas : ∀ i : Fin E, MeasurableSet (elec i))
    (helec_disj : Pairwise fun i k ↦ AEDisjoint (frontierMeasure Ω) (elec i) (elec k))
    {z : Fin E → ℝ} (hz : ∀ i : Fin E, z i ≠ 0) {σ : WithLp 2 (ℝ × F) → ℝ}
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (SetLike.coe Ω)))
    (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), |σ x| ≤ M)
    {u : W1p volume Ω 2} {U : meanZeroSubmodule (Fin E)} {qn : WithLp 2 (ℝ × F) → ℝ}
    (hqn : MemLp qn 2 (frontierMeasure Ω))
    (hGreen : ∀ v : W1p volume Ω 2,
      ∫ x in (SetLike.coe Ω), σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ =
      ∫ x, qn x * W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v x ∂frontierMeasure Ω)
    (hinsul : ∀ᵐ x ∂frontierMeasure Ω, (∀ i : Fin E, x ∉ elec i) → qn x = 0) (I : ℝ) (j : Fin E)
    (hcurr_self : ∫ x in elec j, qn x ∂frontierMeasure Ω = I)
    (hcurr_next : ∫ x in elec (nextElectrode j), qn x ∂frontierMeasure Ω = -I)
    (hcurr_other : ∀ k : Fin E, k ≠ j → k ≠ nextElectrode j →
      ∫ x in elec k, qn x ∂frontierMeasure Ω = 0)
    (himped : ∀ i : Fin E, ∀ᵐ x ∂(frontierMeasure Ω).restrict (elec i),
      W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u x + z i * qn x =
        (U : EuclideanSpace ℝ (Fin E)) i) :
    IsWeakCemSolution hΩ hb elec z σ hσ_meas hσ_bdd
      (neighboringCurrent I j) (WithLp.toLp 2 (u, U)) := by
  refine isWeakCemSolution_of_normalFlux hΩ hb helec_meas helec_disj hz hσ_meas hσ_bdd
    hqn hGreen hinsul himped fun k ↦ ?_
  by_cases hkj : k = j; · subst hkj; rw [hcurr_self, neighboringCurrent_self hE I k]
  by_cases hkn : k = nextElectrode j
  · subst hkn; rw [hcurr_next, neighboringCurrent_next hE I j]
  · rw [hcurr_other k hkj hkn, neighboringCurrent_of_ne I hkj hkn]

omit [NeZero E] in
private lemma abs_integral_weighted_inner_gradient_le_local (w : WithLp 2 (ℝ × F) → ℝ) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), |w x| ≤ M) (u v : W1p volume Ω 2) :
    |∫ x in (SetLike.coe Ω), w x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ| ≤
      M * ‖W1p.gradient u‖ * ‖W1p.gradient v‖ := by
  set μ := volume.restrict (Ω : Set (WithLp 2 (ℝ × F)))
  have hgu := (Lp.memLp (W1p.gradient u)).norm; have hgv := (Lp.memLp (W1p.gradient v)).norm
  have hn (q : W1p volume Ω 2) :
      ‖((Lp.memLp (W1p.gradient q)).norm).toLp (fun x ↦ ‖W1p.gradient q x‖)‖ = ‖W1p.gradient q‖ :=
    (Lp.norm_toLp _ _).trans <| (congrArg ENNReal.toReal
      (eLpNorm_norm _ (Lp.aestronglyMeasurable (W1p.gradient q)))).trans (Lp.norm_def _).symm
  have hbound : ∀ᵐ x ∂μ, ‖w x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ‖ ≤
      M * (‖W1p.gradient u x‖ * ‖W1p.gradient v x‖) := hM.mono fun _ hx ↦
    (Real.norm_eq_abs _).trans_le ((abs_mul _ _).trans_le
      (mul_le_mul hx (abs_real_inner_le_norm _ _) (abs_nonneg _) hM0))
  have hcs : ∫ x, ‖W1p.gradient u x‖ * ‖W1p.gradient v x‖ ∂μ ≤
      ‖W1p.gradient u‖ * ‖W1p.gradient v‖ := by
    rw [show ∫ x, ‖W1p.gradient u x‖ * ‖W1p.gradient v x‖ ∂μ =
        ⟪hgv.toLp (fun x ↦ ‖W1p.gradient v x‖), hgu.toLp (fun x ↦ ‖W1p.gradient u x‖)⟫_ℝ from by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hgu.coeFn_toLp, hgv.coeFn_toLp] with x hu hv
      rw [RCLike.inner_apply, RCLike.conj_to_real, hu, hv]]
    exact (real_inner_le_norm _ _).trans_eq (by rw [hn u, hn v, mul_comm])
  refine (Real.norm_eq_abs _).symm.trans_le <|
    (norm_integral_le_of_norm_le ((hgu.integrable_mul hgv).const_mul M) hbound).trans ?_
  rw [integral_const_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hcs hM0

section AdmissibleDomain
variable (hconn : IsConnected (SetLike.coe Ω)) (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L)
  (hb : IsBounded (SetLike.coe Ω)) {elec : Fin E → Set (WithLp 2 (ℝ × F))}
  (helec : ∀ i : Fin E, 0 < frontierMeasure Ω (elec i))
  {z : Fin E → ℝ} (hz : ∀ i : Fin E, 0 < z i)
include hconn helec hz

/-- **Unique weak solvability of the neighboring CEM forward problem** under SCI admissibility. -/
theorem existsUnique_neighboring_cemSolution {σ : WithLp 2 (ℝ × F) → ℝ} {σmin : ℝ}
    (hσmin : 0 < σmin) (hσ_meas : AEStronglyMeasurable σ (volume.restrict (SetLike.coe Ω)))
    (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), |σ x| ≤ M)
    (hσ_lb : ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), σmin ≤ σ x) (I : ℝ) (j : Fin E) :
    ∃! sol : CemSpace Ω (Fin E),
      IsWeakCemSolution hΩ hb elec z σ hσ_meas hσ_bdd (neighboringCurrent I j) sol :=
  existsUnique_isWeakCemSolution hconn hΩ hb helec hz hσmin hσ_meas hσ_bdd hσ_lb
    (neighboringCurrent I j)

section TwoConductivities
variable {σ σ₀ : WithLp 2 (ℝ × F) → ℝ} {σmin : ℝ} (hσmin : 0 < σmin)
  (hσ_meas : AEStronglyMeasurable σ (volume.restrict (SetLike.coe Ω)))
  (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), |σ x| ≤ M)
  (hσ_lb : ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), σmin ≤ σ x)
  (hσ₀_meas : AEStronglyMeasurable σ₀ (volume.restrict (SetLike.coe Ω)))
  (hσ₀_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), |σ₀ x| ≤ M)
  (hσ₀_lb : ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), σmin ≤ σ₀ x)
include hσmin hσ_lb hσ₀_lb

/-- **Exact Calderón–Geselowitz perturbation identity**:
`I * (V_i^j[σ] - V_i^j[σ₀]) = -∫_Ω (σ - σ₀) ⟪∇u_σ^i, ∇u_0^j⟫`. -/
theorem mul_voltagePerturbation_eq_neg_integral (I : ℝ) (j i : Fin E) :
    I * voltagePerturbation hΩ hb elec z σ σ₀ hσ_meas hσ_bdd hσ₀_meas hσ₀_bdd I j i =
      -∫ x in (SetLike.coe Ω), (σ x - σ₀ x) *
        ⟪W1p.gradient (neighboringPotential hΩ hb elec z σ hσ_meas hσ_bdd I i) x,
          W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I j) x⟫_ℝ := by
  rw [voltagePerturbation_def, mul_sub, mul_adjacentVoltage_eq_impedancePairing,
    mul_adjacentVoltage_eq_impedancePairing]
  exact impedancePairing_sub_eq_neg_integral hconn hΩ hb helec hz hσmin
    hσ_meas hσ_bdd hσ_lb hσ₀_meas hσ₀_bdd hσ₀_lb (neighboringCurrent I i) (neighboringCurrent I j)

/-- **Exact quadratic linearization remainder identity** for adjacent boundary voltages. -/
theorem mul_voltagePerturbation_add_integral_eq_remainder (I : ℝ) (j i : Fin E) :
    I * voltagePerturbation hΩ hb elec z σ σ₀ hσ_meas hσ_bdd hσ₀_meas hσ₀_bdd I j i +
        (∫ x in (SetLike.coe Ω), (σ x - σ₀ x) *
          ⟪W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I i) x,
            W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I j) x⟫_ℝ) =
      cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd
        (neighboringCemSolution hΩ hb elec z σ hσ_meas hσ_bdd I i -
          neighboringCemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I i)
        (neighboringCemSolution hΩ hb elec z σ hσ_meas hσ_bdd I j -
          neighboringCemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I j) := by
  rw [voltagePerturbation_def, mul_sub, mul_adjacentVoltage_eq_impedancePairing,
    mul_adjacentVoltage_eq_impedancePairing]
  exact impedancePairing_linearization_remainder hconn hΩ hb helec hz hσmin
    hσ_meas hσ_bdd hσ_lb hσ₀_meas hσ₀_bdd hσ₀_lb (neighboringCurrent I i) (neighboringCurrent I j)

/-- **Uniform `O(ε²)` linearization error bound for `I * δV_i^j[σ]`** when `|σ - σ₀| ≤ ε` a.e. -/
theorem abs_mul_voltagePerturbation_add_integral_le {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), |σ x - σ₀ x| ≤ ε) (I : ℝ) (j i : Fin E) :
    |I * voltagePerturbation hΩ hb elec z σ σ₀ hσ_meas hσ_bdd hσ₀_meas hσ₀_bdd I j i +
        (∫ x in (SetLike.coe Ω), (σ x - σ₀ x) *
          ⟪W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I i) x,
            W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I j) x⟫_ℝ)| ≤
      (‖neighboringCemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I i‖ *
        ‖neighboringCemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I j‖ /
        (min σmin 1 * cemCoercivityConst hconn hΩ hb helec hz)) * ε ^ 2 := by
  have hfst (p : CemSpace Ω (Fin E)) : ‖W1p.gradient p.fst‖ ≤ ‖p‖ := (W1p.norm_gradient_le _).trans
    (by nlinarith [norm_nonneg p.fst, norm_nonneg p, norm_sq_cemSpace p,
      sq_nonneg ‖(p.snd : EuclideanSpace ℝ (Fin E))‖])
  rw [mul_voltagePerturbation_add_integral_eq_remainder hconn hΩ hb helec hz hσmin
      hσ_meas hσ_bdd hσ_lb hσ₀_meas hσ₀_bdd hσ₀_lb I j i,
    neighboringCemSolution_def, neighboringCemSolution_def,
    cemBilinForm_cemSolution_sub_eq hconn hΩ hb helec hz hσmin
      hσ_meas hσ_bdd hσ_lb hσ₀_meas hσ₀_bdd hσ₀_lb (neighboringCurrent I i) _, abs_neg]
  set s₀i := cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd (neighboringCurrent I i)
  set s₀j := cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd (neighboringCurrent I j)
  set dj := cemSolution hΩ hb elec z σ hσ_meas hσ_bdd (neighboringCurrent I j) - s₀j
  have hgj := (hfst dj).trans (norm_cemSolution_sub_le hconn hΩ hb helec hz hσmin
    hσ_meas hσ_bdd hσ_lb hσ₀_meas hσ₀_bdd hσ₀_lb hε hdiff (neighboringCurrent I j))
  refine (abs_integral_weighted_inner_gradient_le_local _ hε hdiff s₀i.fst dj.fst).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left (hfst s₀i) hε) hgj
      (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).trans_eq ?_)
  simp only [neighboringCemSolution_def, s₀i]; ring

/-- **Divided `O(ε²)` linearization error bound for `δV_i^j[σ]`** when `I ≠ 0`. -/
theorem abs_voltagePerturbation_add_inv_mul_integral_le {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), |σ x - σ₀ x| ≤ ε) {I : ℝ} (hI : I ≠ 0)
    (j i : Fin E) :
    |voltagePerturbation hΩ hb elec z σ σ₀ hσ_meas hσ_bdd hσ₀_meas hσ₀_bdd I j i +
        I⁻¹ * (∫ x in (SetLike.coe Ω), (σ x - σ₀ x) *
          ⟪W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I j) x,
            W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I i) x⟫_ℝ)| ≤
      (|I|⁻¹ * (‖neighboringCemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I i‖ *
        ‖neighboringCemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I j‖ /
        (min σmin 1 * cemCoercivityConst hconn hΩ hb helec hz))) * ε ^ 2 := by
  let u₀ := neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I
  have hcomm : (∫ x in (SetLike.coe Ω), (σ x - σ₀ x) * ⟪W1p.gradient (u₀ j) x,
      W1p.gradient (u₀ i) x⟫_ℝ) = ∫ x in (SetLike.coe Ω), (σ x - σ₀ x) *
      ⟪W1p.gradient (u₀ i) x, W1p.gradient (u₀ j) x⟫_ℝ :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [real_inner_comm])
  refine le_of_mul_le_mul_left ?_ (abs_pos.mpr hI)
  rw [← abs_mul, mul_add, mul_inv_cancel_left₀ hI, hcomm, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (abs_ne_zero.mpr hI), one_mul]
  exact abs_mul_voltagePerturbation_add_integral_le hconn hΩ hb helec hz hσmin
    hσ_meas hσ_bdd hσ_lb hσ₀_meas hσ₀_bdd hσ₀_lb hε hdiff I j i
end TwoConductivities

/-- **Directional Fréchet derivative of `t ↦ I * δV_i^j[σ₀ + t δσ]` at `t = 0`**: the exact
first-order sensitivity is `-∫_Ω δσ ⟪∇u_0^i, ∇u_0^j⟫`. -/
theorem hasDerivAt_mul_voltagePerturbation {σ₀ : WithLp 2 (ℝ × F) → ℝ} {σmin : ℝ}
    (hσmin : 0 < σmin) (hσ₀_meas : AEStronglyMeasurable σ₀ (volume.restrict (SetLike.coe Ω)))
    (hσ₀_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), |σ₀ x| ≤ M)
    (hσ₀_lb : ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), σmin ≤ σ₀ x) {δσ : WithLp 2 (ℝ × F) → ℝ}
    (hδσ_meas : AEStronglyMeasurable δσ (volume.restrict (SetLike.coe Ω)))
    (hδσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), |δσ x| ≤ M)
    {hσt_meas : ∀ t : ℝ, AEStronglyMeasurable (fun x ↦ σ₀ x + t * δσ x)
      (volume.restrict (SetLike.coe Ω))}
    {hσt_bdd : ∀ t : ℝ, ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), |σ₀ x + t * δσ x| ≤ M}
    (I : ℝ) (j i : Fin E) :
    HasDerivAt
      (fun t : ℝ ↦ I * voltagePerturbation hΩ hb elec z (fun x ↦ σ₀ x + t * δσ x) σ₀
        (hσt_meas t) (hσt_bdd t) hσ₀_meas hσ₀_bdd I j i)
      (-∫ x in (SetLike.coe Ω), δσ x *
        ⟪W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I i) x,
          W1p.gradient (neighboringPotential hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I j) x⟫_ℝ) 0 := by
  refine ((hasDerivAt_impedancePairing_perturbation hconn hΩ hb helec hz hσmin
    hσ₀_meas hσ₀_bdd hσ₀_lb hδσ_meas hδσ_bdd (neighboringCurrent I i) (neighboringCurrent I j))
    |>.sub_const (impedancePairing hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd
      (neighboringCurrent I i) (neighboringCurrent I j))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ ?_)
  dsimp only; rw [voltagePerturbation_def, mul_sub, mul_adjacentVoltage_eq_impedancePairing,
    mul_adjacentVoltage_eq_impedancePairing]
end AdmissibleDomain
end SolvabilityAndSensitivity

/-! ### 4. 16-Electrode 2D Thorax Disk Instantiation and Sign Counterexample -/

section ThoraxDiskForward

/-- Center of the `m`-th uniformly spaced electrode on `∂(thoraxDiskOpens)` (`r = 0.1` m). -/
noncomputable def thoraxElectrodeCenter (m : Fin 16) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 ((1 / 10 : ℝ) * Real.cos (2 * Real.pi * (m.1 : ℝ) / 16),
    (1 / 10 : ℝ) * Real.sin (2 * Real.pi * (m.1 : ℝ) / 16))
/-- Definitional formula for `thoraxElectrodeCenter`. -/
theorem thoraxElectrodeCenter_def (m : Fin 16) : thoraxElectrodeCenter m =
    WithLp.toLp 2 ((1 / 10 : ℝ) * Real.cos (2 * Real.pi * (m.1 : ℝ) / 16),
      (1 / 10 : ℝ) * Real.sin (2 * Real.pi * (m.1 : ℝ) / 16)) := by rfl
/-- Every `thoraxElectrodeCenter m` lies on `frontier thoraxDiskOpens` (`‖center m‖ = 1 / 10`). -/
theorem thoraxElectrodeCenter_mem_frontier (m : Fin 16) :
    thoraxElectrodeCenter m ∈ frontier (SetLike.coe thoraxDiskOpens) := by
  rw [coe_thoraxDiskOpens, frontier_ball (0 : WithLp 2 (ℝ × ℝ)) (by norm_num),
    mem_sphere_zero_iff_norm]
  refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  rw [thoraxElectrodeCenter_def, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  change ((1 / 10 : ℝ) * Real.cos (2 * Real.pi * (m.1 : ℝ) / 16)) ^ 2 +
      ((1 / 10 : ℝ) * Real.sin (2 * Real.pi * (m.1 : ℝ) / 16)) ^ 2 = (1 / 10 : ℝ) ^ 2
  linear_combination (1 / 10 : ℝ) ^ 2 * Real.cos_sq_add_sin_sq (2 * Real.pi * (m.1 : ℝ) / 16)

/-- Distinct 16-electrode centers on `∂(thoraxDiskOpens)` have chord distance `> 2 * (1 / 200)`. -/
theorem pairwise_dist_thoraxElectrodeCenter :
    Pairwise fun m n : Fin 16 ↦
      2 * (1 / 200 : ℝ) < dist (thoraxElectrodeCenter m) (thoraxElectrodeCenter n) := by
  intro m n hmn
  set α := 2 * Real.pi * (m.1 : ℝ) / 16; set β := 2 * Real.pi * (n.1 : ℝ) / 16
  set θ := (α - β) / 2
  have hdist_sq : dist (thoraxElectrodeCenter m) (thoraxElectrodeCenter n) ^ 2 =
      ((1 / 5 : ℝ) * |Real.sin θ|) ^ 2 := by
    rw [thoraxElectrodeCenter_def, thoraxElectrodeCenter_def, dist_eq_norm,
      WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      mul_pow, sq_abs]
    change ((1 / 10 : ℝ) * Real.cos α - (1 / 10 : ℝ) * Real.cos β) ^ 2 +
        ((1 / 10 : ℝ) * Real.sin α - (1 / 10 : ℝ) * Real.sin β) ^ 2 =
      (1 / 5 : ℝ) ^ 2 * Real.sin θ ^ 2
    have h2 := Real.two_mul_sin_mul_sin θ θ
    rw [sub_self, Real.cos_zero, show θ + θ = α - β by dsimp [θ]; ring] at h2
    linear_combination (1 / 100 : ℝ) * Real.cos_sq_add_sin_sq α +
      (1 / 100 : ℝ) * Real.cos_sq_add_sin_sq β + (1 / 50 : ℝ) * Real.cos_sub α β -
      (1 / 50 : ℝ) * h2
  have hval_ne : m.1 ≠ n.1 := Fin.val_ne_of_ne hmn
  set d : ℕ := if n.1 ≤ m.1 then m.1 - n.1 else n.1 - m.1
  have hd : 1 ≤ d ∧ d ≤ 15 := by have := m.2; have := n.2; dsimp [d]; split_ifs <;> omega
  have hsin_d : |Real.sin θ| = |Real.sin (Real.pi * (d : ℝ) / 16)| := by
    rw [show θ = Real.pi * ((m.1 : ℝ) - (n.1 : ℝ)) / 16 by dsimp [θ, α, β]; ring]
    dsimp [d]; split_ifs with hle; · rw [Nat.cast_sub hle]
    rw [show Real.pi * ((m.1 : ℝ) - (n.1 : ℝ)) / 16 =
      -(Real.pi * ((n.1 - m.1 : ℕ) : ℝ) / 16) by rw [Nat.cast_sub (by omega)]; ring,
      Real.sin_neg, abs_neg]
  set k : ℕ := min d (16 - d)
  have hk : (1 : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ 8 :=
    ⟨Nat.one_le_cast.mpr (by dsimp [k]; omega), Nat.cast_le.mpr (by dsimp [k]; omega)⟩
  have hsin_k : Real.sin (Real.pi * (d : ℝ) / 16) = Real.sin (Real.pi * (k : ℝ) / 16) := by
    by_cases hd8 : d ≤ 8; · rw [show k = d from Nat.min_eq_left (by omega)]
    rw [show Real.pi * (d : ℝ) / 16 = Real.pi - Real.pi * (k : ℝ) / 16 by
      rw [show k = 16 - d from Nat.min_eq_right (by omega), Nat.cast_sub (by omega)]; ring,
      Real.sin_pi_sub]
  have hmono : Real.sin (Real.pi / 16) ≤ Real.sin (Real.pi * (k : ℝ) / 16) :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_gt_d2], by linarith [Real.pi_gt_d2]⟩
      ⟨by nlinarith [hk.1, Real.pi_gt_d2], by nlinarith [hk.2, Real.pi_gt_d2]⟩
      (by nlinarith [hk.1, Real.pi_gt_d2])
  have hsin_lb : (1 / 20 : ℝ) < Real.sin (Real.pi / 16) := by
    have hcube := Real.sin_gt_sub_cube (by linarith [Real.pi_gt_d2] : 0 < Real.pi / 16)
    have hpi_lt : Real.pi / 16 < 1 / 4 := by linarith [Real.pi_lt_d2]
    have hsq_lt : (Real.pi / 16) ^ 2 < 1 / 16 := by nlinarith [Real.pi_gt_d2]
    linarith [Real.pi_gt_d2, show (Real.pi / 16) ^ 3 < 1 / 64 by nlinarith]
  have hlt : 2 * (1 / 200 : ℝ) < (1 / 5 : ℝ) * |Real.sin θ| := by
    linarith [show (1 / 20 : ℝ) < |Real.sin θ| from
      hsin_d ▸ hsin_k ▸ (hsin_lb.trans_le hmono).trans_le (le_abs_self _)]
  exact (sq_lt_sq₀ (by norm_num) dist_nonneg).mp <|
    hdist_sq ▸ (sq_lt_sq₀ (by norm_num) (by positivity)).mpr hlt

/-- Boundary-arc electrode `∂(thoraxDiskOpens) ∩ B(thoraxElectrodeCenter m, 1 / 200)`. -/
noncomputable def thoraxElectrodeCap (m : Fin 16) : Set (WithLp 2 (ℝ × ℝ)) :=
  frontier (SetLike.coe thoraxDiskOpens) ∩ ball (thoraxElectrodeCenter m) (1 / 200 : ℝ)
/-- Definitional formula for `thoraxElectrodeCap`. -/
theorem thoraxElectrodeCap_def (m : Fin 16) : thoraxElectrodeCap m =
    frontier (SetLike.coe thoraxDiskOpens) ∩ ball (thoraxElectrodeCenter m) (1 / 200 : ℝ) := by rfl
/-- Every `thoraxElectrodeCap m` is Borel measurable. -/
theorem thoraxElectrodeCap_measurableSet (m : Fin 16) : MeasurableSet (thoraxElectrodeCap m) :=
  isClosed_frontier.measurableSet.inter isOpen_ball.measurableSet
/-- Every `thoraxElectrodeCap m` has strictly positive boundary measure on `∂(thoraxDiskOpens)`. -/
theorem thoraxElectrodeCap_pos_measure (m : Fin 16) :
    0 < frontierMeasure thoraxDiskOpens (thoraxElectrodeCap m) :=
  frontierMeasure_frontier_inter_ball_pos isLipschitzDomainWith_thoraxDiskOpens
    (thoraxElectrodeCenter_mem_frontier m) (by norm_num)
/-- Closures of the 16 boundary electrodes `thoraxElectrodeCap m` are pairwise disjoint. -/
theorem pairwise_disjoint_closure_thoraxElectrodeCap :
    Pairwise fun m n : Fin 16 ↦
      Disjoint (closure (thoraxElectrodeCap m)) (closure (thoraxElectrodeCap n)) := fun _ _ hmn ↦
  Disjoint.mono ((closure_mono inter_subset_right).trans closure_ball_subset_closedBall)
    ((closure_mono inter_subset_right).trans closure_ball_subset_closedBall)
    (closedBall_disjoint_closedBall (by linarith [pairwise_dist_thoraxElectrodeCenter hmn]))

/-- Essential boundedness witness for unit background conductivity `(fun _ ↦ 1)`. -/
theorem bdd_unitConductivity {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (Ω : Opens (WithLp 2 (ℝ × F))) :
    ∃ M : ℝ, ∀ᵐ _x ∂volume.restrict (SetLike.coe Ω), |(1 : ℝ)| ≤ M :=
  ⟨1, Filter.Eventually.of_forall fun _ ↦ abs_one.le⟩
/-- Essential boundedness witness for `lungPhantomConductivityProd k` on `thoraxDiskOpens`. -/
theorem bdd_lungPhantomConductivityProd (k : ℕ) :
    ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (SetLike.coe thoraxDiskOpens),
      |lungPhantomConductivityProd k x| ≤ M :=
  ⟨11 / 10, Filter.Eventually.of_forall fun x ↦ by
    obtain ⟨hlb, hub⟩ := lungPhantomConductivityProd_bounds k x
    rw [abs_of_nonneg (by linarith)]; exact hub⟩
/-- Almost-everywhere lower bound `1 ≤ lungPhantomConductivityProd k` on `thoraxDiskOpens`. -/
theorem lb_lungPhantomConductivityProd (k : ℕ) :
    ∀ᵐ x ∂volume.restrict (SetLike.coe thoraxDiskOpens), 1 ≤ lungPhantomConductivityProd k x :=
  Filter.Eventually.of_forall fun x ↦ (lungPhantomConductivityProd_bounds k x).1

section ThoraxHelpers
variable {z : Fin 16 → ℝ} (hz : ∀ m, 0 < z m) {σ : WithLp 2 (ℝ × ℝ) → ℝ}
  (hσm : AEStronglyMeasurable σ (volume.restrict (SetLike.coe thoraxDiskOpens)))
  (hσb : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (SetLike.coe thoraxDiskOpens), |σ x| ≤ M)
  (hσlb : ∀ᵐ x ∂volume.restrict (SetLike.coe thoraxDiskOpens), 1 ≤ σ x)
include hz hσlb
private lemma existsUnique_thorax (I : ℝ) (j : Fin 16) :
    ∃! sol : CemSpace thoraxDiskOpens (Fin 16), IsWeakCemSolution
      isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens thoraxElectrodeCap z σ
      hσm hσb (neighboringCurrent I j) sol :=
  existsUnique_neighboring_cemSolution isConnected_thoraxDiskOpens
    isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens thoraxElectrodeCap_pos_measure
    hz zero_lt_one hσm hσb hσlb I j
private lemma isCoercive_thorax_cemBilinForm :
    IsCoercive (E := CemSpace thoraxDiskOpens (Fin 16)) (cemBilinForm
      isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens thoraxElectrodeCap z σ
      hσm hσb) :=
  isCoercive_cemBilinForm isConnected_thoraxDiskOpens isLipschitzDomainWith_thoraxDiskOpens
    isBounded_thoraxDiskOpens thoraxElectrodeCap_pos_measure hz zero_lt_one hσm hσb hσlb
private lemma gradient_thorax_ne_zero {I : ℝ} (hI : I ≠ 0) (j : Fin 16) :
    W1p.gradient (neighboringPotential isLipschitzDomainWith_thoraxDiskOpens
      isBounded_thoraxDiskOpens thoraxElectrodeCap z σ hσm hσb I j) ≠ 0 :=
  gradient_cemSolution_ne_zero_of_disjoint_closure isConnected_thoraxDiskOpens
    isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens (fun _ ↦ inter_subset_left)
    thoraxElectrodeCap_pos_measure pairwise_disjoint_closure_thoraxElectrodeCap hz zero_lt_one
    hσm hσb hσlb (neighboringCurrent_mem_meanZeroSubmodule I j)
    (neighboringCurrent_ne_zero (by omega) hI j)
end ThoraxHelpers

/-- **Unique weak solvability on `thoraxDiskOpens`** at unit background conductivity `σ₀ = 1`. -/
theorem existsUnique_thoraxDisk_unit_cemSolution
    {z : Fin 16 → ℝ} (hz : ∀ m : Fin 16, 0 < z m) (I : ℝ) (j : Fin 16) :
    ∃! sol : CemSpace thoraxDiskOpens (Fin 16),
      IsWeakCemSolution isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens
        thoraxElectrodeCap z (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
        (bdd_unitConductivity thoraxDiskOpens) (neighboringCurrent I j) sol :=
  existsUnique_thorax hz _ _ (Filter.Eventually.of_forall fun _ ↦ le_rfl) I j
/-- **Unique weak solvability on `thoraxDiskOpens`** for `lungPhantomConductivityProd k`. -/
theorem existsUnique_thoraxDisk_lungPhantom_cemSolution
    {z : Fin 16 → ℝ} (hz : ∀ m : Fin 16, 0 < z m) (k : ℕ) (I : ℝ) (j : Fin 16) :
    ∃! sol : CemSpace thoraxDiskOpens (Fin 16), IsWeakCemSolution
      isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens thoraxElectrodeCap z
      (lungPhantomConductivityProd k) (aestronglyMeasurable_lungPhantomConductivityProd k)
      (bdd_lungPhantomConductivityProd k) (neighboringCurrent I j) sol :=
  existsUnique_thorax hz _ _ (lb_lungPhantomConductivityProd k) I j
/-- **Exact adjacent voltage reciprocity on `thoraxDiskOpens`** at unit conductivity. -/
theorem thoraxDisk_unit_adjacentVoltage_symm
    {z : Fin 16 → ℝ} (hz : ∀ m : Fin 16, 0 < z m) (I : ℝ) (j i : Fin 16) :
    adjacentVoltage isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens
        thoraxElectrodeCap z (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
        (bdd_unitConductivity thoraxDiskOpens) I j i =
      adjacentVoltage isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens
        thoraxElectrodeCap z (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
        (bdd_unitConductivity thoraxDiskOpens) I i j :=
  adjacentVoltage_symm _ _ _ _ _ _ _
    (isCoercive_thorax_cemBilinForm hz _ _ (Filter.Eventually.of_forall fun _ ↦ le_rfl)) I j i
/-- **Exact adjacent voltage reciprocity on `thoraxDiskOpens`** for lung phantoms. -/
theorem thoraxDisk_lungPhantom_adjacentVoltage_symm
    {z : Fin 16 → ℝ} (hz : ∀ m : Fin 16, 0 < z m) (k : ℕ) (I : ℝ) (j i : Fin 16) :
    adjacentVoltage isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens
        thoraxElectrodeCap z (lungPhantomConductivityProd k)
        (aestronglyMeasurable_lungPhantomConductivityProd k) (bdd_lungPhantomConductivityProd k)
        I j i = adjacentVoltage isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens
        thoraxElectrodeCap z (lungPhantomConductivityProd k)
        (aestronglyMeasurable_lungPhantomConductivityProd k) (bdd_lungPhantomConductivityProd k)
        I i j :=
  adjacentVoltage_symm _ _ _ _ _ _ _
    (isCoercive_thorax_cemBilinForm hz _ _ (lb_lungPhantomConductivityProd k)) I j i
/-- **Nonvanishing interior potential gradient on `thoraxDiskOpens`** at unit conductivity. -/
theorem gradient_thoraxDisk_unit_neighboringPotential_ne_zero
    {z : Fin 16 → ℝ} (hz : ∀ m : Fin 16, 0 < z m) {I : ℝ} (hI : I ≠ 0) (j : Fin 16) :
    W1p.gradient (neighboringPotential isLipschitzDomainWith_thoraxDiskOpens
      isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
      (bdd_unitConductivity thoraxDiskOpens) I j) ≠ 0 :=
  gradient_thorax_ne_zero hz _ _ (Filter.Eventually.of_forall fun _ ↦ le_rfl) hI j
/-- **Nonvanishing interior potential gradient on `thoraxDiskOpens`** for lung phantoms. -/
theorem gradient_thoraxDisk_lungPhantom_neighboringPotential_ne_zero
    {z : Fin 16 → ℝ} (hz : ∀ m : Fin 16, 0 < z m) (k : ℕ) {I : ℝ} (hI : I ≠ 0) (j : Fin 16) :
    W1p.gradient (neighboringPotential isLipschitzDomainWith_thoraxDiskOpens
      isBounded_thoraxDiskOpens thoraxElectrodeCap z (lungPhantomConductivityProd k)
      (aestronglyMeasurable_lungPhantomConductivityProd k) (bdd_lungPhantomConductivityProd k)
      I j) ≠ 0 :=
  gradient_thorax_ne_zero hz _ _ (lb_lungPhantomConductivityProd k) hI j

/-- **Sign counterexample on the 16-electrode 2D thorax disk (`I = 1`, `σ₀ = 1`)**: for every
positive impedance vector `z` and injection electrode `j : Fin 16`, there exists a measurable,
compactly supported perturbation `0 ≤ δσ ≤ 1` in `thoraxDiskOpens` with
`∫_Ω δσ ⟪∇u_0^j, ∇u_0^j⟫ > 0`, `1 * δV_j^j[1 + δσ] < 0` (strictly opposite sign), and Fréchet
derivative `-∫_Ω δσ ⟪∇u_0^j, ∇u_0^j⟫ < 0` at `t = 0`. -/
theorem exists_thoraxDisk_reci_diff_sign_counterexample
    {z : Fin 16 → ℝ} (hz : ∀ m : Fin 16, 0 < z m) (j : Fin 16) :
    let u₀ := neighboringPotential isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens
      thoraxElectrodeCap z (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
      (bdd_unitConductivity thoraxDiskOpens) 1 j
    ∃ (δσ : WithLp 2 (ℝ × ℝ) → ℝ) (hmeas : Measurable δσ)
      (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (SetLike.coe thoraxDiskOpens), |1 + δσ x| ≤ M)
      (hσt_bdd : ∀ t : ℝ, ∃ M : ℝ,
        ∀ᵐ x ∂volume.restrict (SetLike.coe thoraxDiskOpens), |1 + t * δσ x| ≤ M),
      let δV := voltagePerturbation isLipschitzDomainWith_thoraxDiskOpens
        isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun x ↦ 1 + δσ x) (fun _ ↦ (1 : ℝ))
        (aestronglyMeasurable_const.add hmeas.aestronglyMeasurable) hσ_bdd
        aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) 1 j j
      (∀ x, 0 ≤ δσ x ∧ δσ x ≤ 1) ∧ HasCompactSupport δσ ∧ tsupport δσ ⊆ ↑thoraxDiskOpens ∧
      0 < ∫ x in ↑thoraxDiskOpens, δσ x * ⟪W1p.gradient u₀ x, W1p.gradient u₀ x⟫_ℝ ∧
      1 * δV < 0 ∧
      (∫ x in ↑thoraxDiskOpens, δσ x * ⟪W1p.gradient u₀ x, W1p.gradient u₀ x⟫_ℝ) ≠ 1 * δV ∧
      HasDerivAt
        (fun t : ℝ ↦ 1 * voltagePerturbation isLipschitzDomainWith_thoraxDiskOpens
          isBounded_thoraxDiskOpens thoraxElectrodeCap z (fun x ↦ 1 + t * δσ x) (fun _ ↦ (1 : ℝ))
          (aestronglyMeasurable_const.add (hmeas.aestronglyMeasurable.const_mul t)) (hσt_bdd t)
          aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) 1 j j)
        (-∫ x in ↑thoraxDiskOpens, δσ x * ⟪W1p.gradient u₀ x, W1p.gradient u₀ x⟫_ℝ) 0 := by
  intro u₀; set μ := volume.restrict (SetLike.coe thoraxDiskOpens)
  have hint_pos : 0 < ∫ x, ‖W1p.gradient u₀ x‖ ^ 2 ∂μ :=
    W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u₀ ▸ sq_pos_of_pos (norm_pos_iff.mpr
      (gradient_thoraxDisk_unit_neighboringPotential_ne_zero hz one_ne_zero j))
  let K : ℕ → Set (WithLp 2 (ℝ × ℝ)) :=
    fun n ↦ closedBall 0 ((1 / 10 : ℝ) * (((n : ℝ) + 1) / ((n : ℝ) + 2)))
  have hK_mono : Monotone K := fun m n hmn ↦ closedBall_subset_closedBall <|
    mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn; nlinarith)) (by norm_num)
  have hK_union : (⋃ n : ℕ, K n) = (SetLike.coe thoraxDiskOpens) := by
    ext x; simp only [K, mem_iUnion, mem_closedBall_zero_iff, SetLike.mem_coe,
      mem_thoraxDiskOpens_iff]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hx ↦ ?_⟩
    · linarith [(div_lt_one (by positivity : (0 : ℝ) < n + 2)).mpr
        (by linarith : (n : ℝ) + 1 < n + 2)]
    · obtain ⟨n, hn⟩ := exists_nat_gt ((1 / 10 : ℝ) / (1 / 10 - ‖x‖))
      have h1 : (1 / 10 : ℝ) < (n : ℝ) * (1 / 10 - ‖x‖) := (div_lt_iff₀ (sub_pos.mpr hx)).mp hn
      exact ⟨n, by rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < n + 2)]; nlinarith⟩
  have htend : Tendsto (fun n ↦ ∫ x in K n, ‖W1p.gradient u₀ x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖W1p.gradient u₀ x‖ ^ 2 ∂μ)) := by
    have hsq_int : Integrable (fun x ↦ ‖W1p.gradient u₀ x‖ ^ 2) μ := by
      have hmul := (Lp.memLp (W1p.gradient u₀)).norm.integrable_mul
        (Lp.memLp (W1p.gradient u₀)).norm
      rw [Pi.mul_def] at hmul
      dsimp only [μ]
      simpa only [sq] using hmul
    have ht := tendsto_setIntegral_of_monotone (μ := μ)
      (fun _ ↦ isClosed_closedBall.measurableSet) hK_mono hsq_int.integrableOn
    rw [hK_union] at ht
    simpa only [μ, Measure.restrict_restrict (coe_thoraxDiskOpens ▸ isOpen_ball.measurableSet),
      inter_self] using ht
  obtain ⟨n₀, hn₀⟩ := ((tendsto_order.mp htend).1 0 hint_pos).exists
  let δσ : WithLp 2 (ℝ × ℝ) → ℝ := (K n₀).indicator (fun _ ↦ (1 : ℝ))
  have hmeas : Measurable δσ := measurable_const.indicator isClosed_closedBall.measurableSet
  have hbdd : ∀ x, 0 ≤ δσ x ∧ δσ x ≤ 1 := fun x ↦ by by_cases hx : x ∈ K n₀ <;> simp [δσ, hx]
  have hσt_bdd : ∀ t : ℝ, ∃ M : ℝ, ∀ᵐ x ∂μ, |1 + t * δσ x| ≤ M := fun t ↦
    ⟨1 + |t|, Filter.Eventually.of_forall fun x ↦ (abs_add_le 1 (t * δσ x)).trans (by
      rw [abs_one, abs_mul, abs_of_nonneg (hbdd x).1]; nlinarith [(hbdd x).2, abs_nonneg t])⟩
  have hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂μ, |1 + δσ x| ≤ M := by simpa only [one_mul] using hσt_bdd 1
  have htsupp : tsupport δσ ⊆ K n₀ := closure_minimal
    (fun x hx ↦ by_contra fun hnot ↦ hx (indicator_of_notMem hnot _)) isClosed_closedBall
  have hcomp : HasCompactSupport δσ :=
    (isCompact_of_isClosed_isBounded isClosed_closedBall isBounded_closedBall).of_isClosed_subset
      (isClosed_tsupport δσ) htsupp
  have hI_pos : 0 < ∫ x in ↑thoraxDiskOpens, δσ x * ⟪W1p.gradient u₀ x, W1p.gradient u₀ x⟫_ℝ := by
    rw [show (fun x ↦ δσ x * ⟪W1p.gradient u₀ x, W1p.gradient u₀ x⟫_ℝ) =
        (K n₀).indicator (fun x ↦ ‖W1p.gradient u₀ x‖ ^ 2) by
          ext x; by_cases hx : x ∈ K n₀
          · simp only [δσ, indicator_of_mem hx, one_mul, real_inner_self_eq_norm_sq]
          · simp only [δσ, indicator_of_notMem hx, zero_mul],
      integral_indicator isClosed_closedBall.measurableSet]; exact hn₀
  refine ⟨δσ, hmeas, hσ_bdd, hσt_bdd, ?_⟩; intro δV
  have hpert_le : 1 * δV ≤
      -(1 / 2 : ℝ) * ∫ x in ↑thoraxDiskOpens, δσ x * ⟪W1p.gradient u₀ x, W1p.gradient u₀ x⟫_ℝ := by
    dsimp only [δV]; rw [voltagePerturbation_def, mul_sub,
      mul_adjacentVoltage_eq_impedancePairing, mul_adjacentVoltage_eq_impedancePairing]
    refine (impedancePairing_diff_le_neg_integral (σ := fun x ↦ 1 + δσ x) (σ₀ := fun _ ↦ 1)
      isConnected_thoraxDiskOpens isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens
      thoraxElectrodeCap_pos_measure hz zero_lt_one
      (aestronglyMeasurable_const.add hmeas.aestronglyMeasurable) hσ_bdd
      (Filter.Eventually.of_forall fun x ↦ by linarith [(hbdd x).1])
      aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens)
      (Filter.Eventually.of_forall fun _ ↦ le_rfl) (neighboringCurrent 1 j)).trans_eq ?_
    rw [neg_mul, ← integral_const_mul]
    refine congrArg Neg.neg (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
    dsimp only [u₀]; rw [← neighboringPotential_def, real_inner_self_eq_norm_sq]
    by_cases hx : x ∈ K n₀
    · simp only [δσ, indicator_of_mem hx]; ring
    · simp only [δσ, indicator_of_notMem hx]; norm_num
  refine ⟨hbdd, hcomp, htsupp.trans (hK_union ▸ subset_iUnion K n₀), hI_pos, by linarith,
    by linarith, hasDerivAt_mul_voltagePerturbation isConnected_thoraxDiskOpens
      isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens
      thoraxElectrodeCap_pos_measure hz zero_lt_one aestronglyMeasurable_const
      (bdd_unitConductivity thoraxDiskOpens) (Filter.Eventually.of_forall fun _ ↦ le_rfl)
      hmeas.aestronglyMeasurable
      ⟨1, Filter.Eventually.of_forall fun x ↦ by rw [abs_of_nonneg (hbdd x).1]; exact (hbdd x).2⟩
      1 j j⟩

private example (j i : Fin 16) :
    let z : Fin 16 → ℝ := fun _ ↦ 1
    let σ : WithLp 2 (ℝ × ℝ) → ℝ := fun _ ↦ 1
    let u_i := neighboringPotential isLipschitzDomainWith_thoraxDiskOpens
      isBounded_thoraxDiskOpens thoraxElectrodeCap z σ aestronglyMeasurable_const
      (bdd_unitConductivity thoraxDiskOpens) 1 i
    let u_j := neighboringPotential isLipschitzDomainWith_thoraxDiskOpens
      isBounded_thoraxDiskOpens thoraxElectrodeCap z σ aestronglyMeasurable_const
      (bdd_unitConductivity thoraxDiskOpens) 1 j
    let U_i := neighboringElectrodePotential isLipschitzDomainWith_thoraxDiskOpens
      isBounded_thoraxDiskOpens thoraxElectrodeCap z σ aestronglyMeasurable_const
      (bdd_unitConductivity thoraxDiskOpens) 1 i
    let U_j := neighboringElectrodePotential isLipschitzDomainWith_thoraxDiskOpens
      isBounded_thoraxDiskOpens thoraxElectrodeCap z σ aestronglyMeasurable_const
      (bdd_unitConductivity thoraxDiskOpens) 1 j
    let qn_i : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦
      ∑ k : Fin 16, (thoraxElectrodeCap k).indicator
        (fun y ↦ U_i k - W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top
          isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens u_i y) x
    let qn_j : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦
      ∑ k : Fin 16, (thoraxElectrodeCap k).indicator
        (fun y ↦ U_j k - W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top
          isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens u_j y) x
    adjacentVoltage isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens
        thoraxElectrodeCap z σ aestronglyMeasurable_const
        (bdd_unitConductivity thoraxDiskOpens) 1 j i -
      (1 : ℝ)⁻¹ * (∫ x in (SetLike.coe thoraxDiskOpens),
        σ x * ⟪W1p.gradient u_i x, W1p.gradient u_j x⟫_ℝ) =
      (1 : ℝ)⁻¹ * ∑ k : Fin 16, z k *
        ∫ x in thoraxElectrodeCap k, qn_i x * qn_j x ∂frontierMeasure thoraxDiskOpens := by
  intro z σ u_i u_j U_i U_j qn_i qn_j
  have hB := isCoercive_thorax_cemBilinForm (z := z) (fun _ ↦ zero_lt_one)
    aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens)
    (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  have himped (p : Fin 16) (k : Fin 16) :
      ∀ᵐ x ∂(frontierMeasure thoraxDiskOpens).restrict (thoraxElectrodeCap k),
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top isLipschitzDomainWith_thoraxDiskOpens
          isBounded_thoraxDiskOpens (neighboringPotential isLipschitzDomainWith_thoraxDiskOpens
            isBounded_thoraxDiskOpens thoraxElectrodeCap z σ aestronglyMeasurable_const
            (bdd_unitConductivity thoraxDiskOpens) 1 p) x +
        z k * (∑ m : Fin 16, (thoraxElectrodeCap m).indicator (fun y ↦
          neighboringElectrodePotential isLipschitzDomainWith_thoraxDiskOpens
            isBounded_thoraxDiskOpens thoraxElectrodeCap z σ aestronglyMeasurable_const
            (bdd_unitConductivity thoraxDiskOpens) 1 p m -
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top isLipschitzDomainWith_thoraxDiskOpens
            isBounded_thoraxDiskOpens (neighboringPotential isLipschitzDomainWith_thoraxDiskOpens
              isBounded_thoraxDiskOpens thoraxElectrodeCap z σ aestronglyMeasurable_const
              (bdd_unitConductivity thoraxDiskOpens) 1 p) y) x) =
        neighboringElectrodePotential isLipschitzDomainWith_thoraxDiskOpens
          isBounded_thoraxDiskOpens thoraxElectrodeCap z σ aestronglyMeasurable_const
          (bdd_unitConductivity thoraxDiskOpens) 1 p k := by
    filter_upwards [ae_restrict_mem (thoraxElectrodeCap_measurableSet k)] with x hxk
    rw [Finset.sum_eq_single k (fun m _ hm ↦ indicator_of_notMem (fun hxm ↦
      (pairwise_disjoint_closure_thoraxElectrodeCap hm).le_bot
        ⟨subset_closure hxm, subset_closure hxk⟩) _) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    rw [indicator_of_mem hxk]
    dsimp [z]
    ring
  exact adjacentVoltage_sub_interior_eq_contactFlux isLipschitzDomainWith_thoraxDiskOpens
    isBounded_thoraxDiskOpens thoraxElectrodeCap z σ aestronglyMeasurable_const
    (bdd_unitConductivity thoraxDiskOpens) hB one_ne_zero (fun _ ↦ one_ne_zero) j i
    (himped i) (himped j)

private example :
    let z : Fin 16 → ℝ := fun _ ↦ 1
    let σ : WithLp 2 (ℝ × ℝ) → ℝ := fun _ ↦ 1
    ∃ v : CemSpace thoraxDiskOpens (Fin 16),
      (v.snd : EuclideanSpace ℝ (Fin 16)) 0 -
        (v.snd : EuclideanSpace ℝ (Fin 16)) (nextElectrode (0 : Fin 16)) = 2 ∧
      (v.snd : EuclideanSpace ℝ (Fin 16)) 0 -
        (v.snd : EuclideanSpace ℝ (Fin 16)) (nextElectrode (0 : Fin 16)) =
        (1 : ℝ)⁻¹ * ∫ x in (SetLike.coe thoraxDiskOpens), σ x *
          ⟪W1p.gradient (neighboringPotential isLipschitzDomainWith_thoraxDiskOpens
              isBounded_thoraxDiskOpens thoraxElectrodeCap z σ aestronglyMeasurable_const
              (bdd_unitConductivity thoraxDiskOpens) 1 0) x,
            W1p.gradient v.fst x⟫_ℝ := by
  intro z σ
  have : IsFiniteMeasure (frontierMeasure thoraxDiskOpens) :=
    isFiniteMeasure_frontierMeasure isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens
  have hunit (m : Fin 16) : ∃ u : W1p volume thoraxDiskOpens 2,
      (∀ᵐ x ∂(frontierMeasure thoraxDiskOpens).restrict (thoraxElectrodeCap m),
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top isLipschitzDomainWith_thoraxDiskOpens
          isBounded_thoraxDiskOpens u x = 1) ∧
      (∀ k : Fin 16, k ≠ m →
        ∀ᵐ x ∂(frontierMeasure thoraxDiskOpens).restrict (thoraxElectrodeCap k),
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top isLipschitzDomainWith_thoraxDiskOpens
            isBounded_thoraxDiskOpens u x = 0) := by
    have hKm : IsCompact (closure (thoraxElectrodeCap m)) :=
      isCompact_of_isClosed_isBounded isClosed_closure
        (isBounded_thoraxDiskOpens.closure.subset
          (closure_minimal (inter_subset_left.trans frontier_subset_closure) isClosed_closure))
    set F : Set (WithLp 2 (ℝ × ℝ)) := ⋃ k ∈ Finset.univ.erase m, closure (thoraxElectrodeCap k)
    have hF_closed : IsClosed F := isClosed_biUnion_finset fun _ _ ↦ isClosed_closure
    have hKU : closure (thoraxElectrodeCap m) ⊆ Fᶜ := fun x hx hxF ↦ by
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hxF
      exact Set.disjoint_left.mp
        (pairwise_disjoint_closure_thoraxElectrodeCap (Finset.mem_erase.mp hk).1.symm) hx hxk
    obtain ⟨ψ, hψ_diff, _, hψ_one, _, hψ_supp⟩ :=
      hKm.exists_contDiff_cutoff hF_closed.isOpen_compl hKU
    have hKΩ : IsCompact (closure (thoraxDiskOpens : Set (WithLp 2 (ℝ × ℝ)))) :=
      isCompact_of_isClosed_isBounded isClosed_closure isBounded_thoraxDiskOpens.closure
    obtain ⟨u, hu_val, _⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := thoraxDiskOpens) (p := 2) isOpen_univ
      (hψ_diff.of_le (by norm_cast)).contDiffOn hKΩ subset_closure (subset_univ _)
    have htr := W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top
      isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens
      hψ_diff.continuous.continuousOn hu_val
    have hmem_cl : ∀ s : Set (WithLp 2 (ℝ × ℝ)),
        ∀ᵐ x ∂(frontierMeasure thoraxDiskOpens).restrict s, x ∈ closure s := fun s ↦
      ae_mono (Measure.restrict_mono subset_closure le_rfl)
        (ae_restrict_mem isClosed_closure.measurableSet)
    refine ⟨u, ?_, fun k hkm ↦ ?_⟩
    · filter_upwards [ae_mono Measure.restrict_le_self htr, hmem_cl (thoraxElectrodeCap m)] with
        x hx hcl
      exact hx.trans (mem_singleton_iff.mp (mem_preimage.mp (interior_subset (hψ_one hcl))))
    · filter_upwards [ae_mono Measure.restrict_le_self htr, hmem_cl (thoraxElectrodeCap k)] with
        x hx hcl
      have hxF : x ∈ F :=
        mem_iUnion₂.mpr ⟨k, Finset.mem_erase.mpr ⟨hkm, Finset.mem_univ k⟩, hcl⟩
      exact hx.trans (image_eq_zero_of_notMem_tsupport fun hxt ↦ hψ_supp hxt hxF)
  obtain ⟨u₀, hu₀_one, hu₀_zero⟩ := hunit 0
  obtain ⟨u₁, hu₁_one, hu₁_zero⟩ := hunit 1
  let v : CemSpace thoraxDiskOpens (Fin 16) :=
    WithLp.toLp 2 (u₀ - u₁, ⟨neighboringCurrent 1 0, neighboringCurrent_mem_meanZeroSubmodule 1 0⟩)
  have hv_snd : (v.snd : EuclideanSpace ℝ (Fin 16)) 0 -
      (v.snd : EuclideanSpace ℝ (Fin 16)) (nextElectrode (0 : Fin 16)) = 2 := by
    change neighboringCurrent (E := 16) 1 0 0 -
      neighboringCurrent (E := 16) 1 0 (nextElectrode (0 : Fin 16)) = 2
    rw [neighboringCurrent_self (by omega), neighboringCurrent_next (by omega)]
    norm_num
  have hnext0 : nextElectrode (0 : Fin 16) = 1 :=
    nextElectrode_eq_of_lt (by decide : (0 : Fin 16).1 + 1 < 16)
  have hgap : ∀ k : Fin 16,
      ∀ᵐ x ∂(frontierMeasure thoraxDiskOpens).restrict (thoraxElectrodeCap k),
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top isLipschitzDomainWith_thoraxDiskOpens
          isBounded_thoraxDiskOpens v.fst x = (v.snd : EuclideanSpace ℝ (Fin 16)) k := by
    intro k
    have hsub : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top
        isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens (u₀ - u₁) =ᵐ[
          (frontierMeasure thoraxDiskOpens).restrict (thoraxElectrodeCap k)]
        fun x ↦ W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top
          isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens u₀ x -
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top
            isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens u₁ x := by
      rw [map_sub]
      exact ae_mono Measure.restrict_le_self (Lp.coeFn_sub _ _)
    by_cases hk0 : k = 0
    · subst hk0
      have h01 : (1 : Fin 16) ≠ 0 := by decide
      filter_upwards [hsub, hu₀_one, hu₁_zero 0 h01.symm] with x hxs hx0 hx1
      change W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top
          isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens (u₀ - u₁) x =
        neighboringCurrent (E := 16) 1 0 0
      rw [hxs, hx0, hx1, sub_zero, neighboringCurrent_self (by omega)]
    · by_cases hk1 : k = 1
      · subst hk1
        filter_upwards [hsub, hu₀_zero 1 hk0, hu₁_one] with x hxs hx0 hx1
        change W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top
            isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens (u₀ - u₁) x =
          neighboringCurrent (E := 16) 1 0 1
        rw [hxs, hx0, hx1, zero_sub, ← hnext0, neighboringCurrent_next (by omega)]
      · have hne : k ≠ nextElectrode (0 : Fin 16) := by
          simpa [hnext0] using hk1
        filter_upwards [hsub, hu₀_zero k hk0, hu₁_zero k hk1] with x hxs hx0 hx1
        change W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top
            isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens (u₀ - u₁) x =
          neighboringCurrent (E := 16) 1 0 k
        rw [hxs, hx0, hx1, sub_zero, neighboringCurrent_of_ne 1 hk0 hne]
  have hB := isCoercive_thorax_cemBilinForm (z := z) (fun _ ↦ zero_lt_one)
    aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens)
    (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  exact ⟨v, hv_snd, adjacentVoltage_eq_interior_of_traceGap_zero
    isLipschitzDomainWith_thoraxDiskOpens isBounded_thoraxDiskOpens thoraxElectrodeCap z σ
    aestronglyMeasurable_const (bdd_unitConductivity thoraxDiskOpens) hB one_ne_zero 0 v hgap⟩
end ThoraxDiskForward
end Papers.arxiv_2203_00250
