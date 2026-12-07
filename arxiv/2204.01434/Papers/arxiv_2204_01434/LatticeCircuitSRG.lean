module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Chaffey, Alberto Padoan, "Circuit
   Model Reduction with Scaled Relative Graphs", arXiv:2204.01434 (v2),
   https://arxiv.org/abs/2204.01434. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01434.OnePortCircuits
public import Papers.arxiv_2204_01434.SRGOperationsAndErrors
public import Papers.arxiv_2204_01434.LatticeSRGRegions

/-!
# Lattice Circuit Scaled Relative Graph Derivations and Capacitor-Truncation Error Bounds

Formalization of Sections II, III-C, and V of Thomas Chaffey and Alberto Padoan,
*"Circuit Model Reduction with Scaled Relative Graphs"* (`arXiv:2204.01434v2`):

- Step-by-step graphical SRG derivation for a single unit `latticeStep G_shunt R Z` and for the
  $n$-unit nonlinear RC lattice circuit `latticeImpedance G_RC R n` ($C_n$) and its
  capacitor-removed truncation `capacitorTruncatedLatticeImpedance G_RC G_lin R n r` ($\hat{C}$),
  tracking both the outer secant disk `secantDiskRegion (latticeSecantGain lam n)` and the exact
  crescent region `srgCrescent (1 + μ⁻¹)⁻¹ (latticeSecantGain lam n)` (Figures 1–2, Section V).
- Lumped resistive-tail SRG derivation linking `capacitorTruncatedLatticeImpedance_eq_lumped` to
  `srg_lumpedTailResistor_subset_secantDiskRegion` and
  `srg_latticeWrapper_subset_secantDiskRegion`.
- Zero-input equilibrium preservation and graphical truncation error bounds for $C_n - \hat{C}$
  and general stage-indexed lattices (`srg_errorRelation_generalLattice_subset_gainDiskRegion`,
  `generalLattice_truncation_error_gain_bounds`): containment of $\mathrm{SRG}(C_n - \hat{C})$ in
  `gainDiskRegion (latticeSecantGain lam n)`, output-strict incremental positivity of $C_n$ and
  $\hat{C}$ with incremental secant gain $\lambda_n$, and the $L_2$ error gain inequalities
  $\mathrm{zeroInputErrorGain}(C_n, \hat{C}) \le \mathrm{incrementalErrorGain}(C_n, \hat{C}) \le
  \lambda_n$.
- Voltage-to-current ($v$-$i$) admittance SRG bounds and truncation error bounds for
  $C_{m+1}^{-1} - \hat{C}_{m+1}^{-1}$
  (`srg_capacitorTruncatedLatticeAdmittance_subset_coerciveHalfPlaneRegion`,
  `finiteSRG_capacitorTruncatedLatticeAdmittance_subset_verticalStrip`,
  `srg_errorRelation_latticeAdmittance_subset_gainDiskRegion`,
  `lattice_admittance_truncation_error_gain_bounds`).

## Main declarations
- `srg_opAdd_resistor_subset_secantDiskRegion`,
  `srg_opInv_opAdd_resistor_subset_coerciveHalfPlaneRegion`,
  `srg_opAdd_shunt_subset_coerciveHalfPlaneRegion`, `srg_latticeStep_subset_secantDiskRegion`,
  `finiteSRG_opAdd_resistor_subset_realDiamDisk`,
  `finiteSRG_opInv_opAdd_resistor_subset_realDiamDisk`,
  `finiteSRG_opAdd_shunt_subset_verticalStrip`, `finiteSRG_latticeStep_subset_srgCrescent`
- `srg_generalLatticeImpedance_subset_secantDiskRegion`,
  `srg_latticeImpedance_subset_secantDiskRegion`,
  `srg_capacitorTruncatedLatticeImpedance_subset_secantDiskRegion`,
  `srg_lumpedTailResistor_subset_secantDiskRegion`, `srg_latticeWrapper_subset_secantDiskRegion`,
  `srg_capacitorTruncatedLatticeImpedance_subset_secantDiskRegion_of_lumped`
- `finiteSRG_generalLatticeImpedance_subset_srgCrescent`,
  `finiteSRG_latticeImpedance_subset_srgCrescent`,
  `finiteSRG_capacitorTruncatedLatticeImpedance_subset_srgCrescent`,
  `srg_latticeAdmittance_subset_coerciveHalfPlaneRegion`,
  `srg_capacitorTruncatedLatticeAdmittance_subset_coerciveHalfPlaneRegion`,
  `finiteSRG_latticeAdmittance_subset_verticalStrip`,
  `finiteSRG_capacitorTruncatedLatticeAdmittance_subset_verticalStrip`
- `zero_mem_latticeStep_zero`, `zero_mem_generalLatticeImpedance_zero`,
  `zero_mem_latticeImpedance_zero`, `zero_mem_capacitorTruncatedLatticeImpedance_zero`,
  `zero_mem_latticeAdmittance_zero`, `zero_mem_capacitorTruncatedLatticeAdmittance_zero`
- `srg_errorRelation_generalLattice_subset_gainDiskRegion`,
  `generalLattice_truncation_error_gain_bounds`,
  `srg_errorRelation_lattice_subset_gainDiskRegion`,
  `isOutputStrictlyIncrementallyPositive_latticeImpedance`,
  `isOutputStrictlyIncrementallyPositive_capacitorTruncatedLatticeImpedance`,
  `isInputStrictlyIncrementallyPositive_latticeAdmittance`,
  `isInputStrictlyIncrementallyPositive_capacitorTruncatedLatticeAdmittance`,
  `hasIncrementalGainBound_errorRelation_lattice`, `lattice_truncation_error_gain_bounds`,
  `lattice_truncation_error_gain_bounds_of_sectorBound`,
  `srg_errorRelation_latticeAdmittance_subset_gainDiskRegion`,
  `lattice_admittance_truncation_error_gain_bounds`

## Source correspondence
- Section II (, Figure 2 ) & Section V
  (, diagrams `SRG_derivation_1.pdf`, `SRG_derivation_A1.pdf`,
  `SRG_derivation_A2.pdf`, `SRG_derivation_final.pdf`, lines 514–559) & Section III-C/VI
  (lines 344–346, 737–738):
  `srg_latticeStep_subset_secantDiskRegion`, `finiteSRG_opAdd_resistor_subset_realDiamDisk`,
  `finiteSRG_opInv_opAdd_resistor_subset_realDiamDisk`,
  `finiteSRG_opAdd_shunt_subset_verticalStrip`, `finiteSRG_latticeStep_subset_srgCrescent`,
  `srg_generalLatticeImpedance_subset_secantDiskRegion`,
  `srg_latticeImpedance_subset_secantDiskRegion`,
  `srg_capacitorTruncatedLatticeImpedance_subset_secantDiskRegion`,
  `finiteSRG_generalLatticeImpedance_subset_srgCrescent`,
  `finiteSRG_latticeImpedance_subset_srgCrescent`,
  `finiteSRG_capacitorTruncatedLatticeImpedance_subset_srgCrescent`,
  `srg_latticeAdmittance_subset_coerciveHalfPlaneRegion`,
  `srg_capacitorTruncatedLatticeAdmittance_subset_coerciveHalfPlaneRegion`,
  `finiteSRG_latticeAdmittance_subset_verticalStrip`,
  `finiteSRG_capacitorTruncatedLatticeAdmittance_subset_verticalStrip`.
- Section II (lines 187–191) & Section III-C (lines 346–349):
  `srg_lumpedTailResistor_subset_secantDiskRegion`, `srg_latticeWrapper_subset_secantDiskRegion`,
  `srg_capacitorTruncatedLatticeImpedance_subset_secantDiskRegion_of_lumped`.
- Section V (`SRG_error_updated.pdf`, lines 560–579) & Section VI (lines 736–738):
  `srg_errorRelation_generalLattice_subset_gainDiskRegion`,
  `generalLattice_truncation_error_gain_bounds`,
  `srg_errorRelation_lattice_subset_gainDiskRegion`,
  `isOutputStrictlyIncrementallyPositive_latticeImpedance`,
  `isOutputStrictlyIncrementallyPositive_capacitorTruncatedLatticeImpedance`,
  `isInputStrictlyIncrementallyPositive_latticeAdmittance`,
  `isInputStrictlyIncrementallyPositive_capacitorTruncatedLatticeAdmittance`,
  `lattice_truncation_error_gain_bounds`, `lattice_truncation_error_gain_bounds_of_sectorBound`,
  `srg_errorRelation_latticeAdmittance_subset_gainDiskRegion`,
  `lattice_admittance_truncation_error_gain_bounds`.

## Formalization Notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2204_01434
open ComplexConjugate Set
open scoped InnerProductSpace Pointwise Real

section LatticeSRGPropagation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Single-Step Lattice Unit SRG Propagation: Secant Disk and Exact Crescent -/

/-- Outer secant-disk SRG propagation for the series connection $R + Z$: if $0 \le \lambda$,
$0 \le \gamma_Z$, $\mathrm{SRG}(R) \subseteq \mathrm{secantDiskRegion}(\lambda)$, and
$\mathrm{SRG}(Z) \subseteq \mathrm{secantDiskRegion}(\gamma_Z)$, then
$\mathrm{SRG}(R + Z) \subseteq \mathrm{secantDiskRegion}(\lambda + \gamma_Z)$. -/
theorem srg_opAdd_resistor_subset_secantDiskRegion {lam γ_Z : ℝ} (hlam : 0 ≤ lam)
    (hγ_Z : 0 ≤ γ_Z) {R Z : H → Set H}
    (hR : MonotoneOperator.srg R ⊆ secantDiskRegion lam)
    (hZ : MonotoneOperator.srg Z ⊆ secantDiskRegion γ_Z) :
    MonotoneOperator.srg (MonotoneOperator.opAdd R Z) ⊆ secantDiskRegion (lam + γ_Z) := by
  have hR_inf : OnePoint.infty ∉ MonotoneOperator.srg R :=
    fun h ↦ infty_notMem_secantDiskRegion lam (hR h)
  have hZ_inf : OnePoint.infty ∉ MonotoneOperator.srg Z :=
    fun h ↦ infty_notMem_secantDiskRegion γ_Z (hZ h)
  have hR_fin : MonotoneOperator.finiteSRG R ⊆ realDiamDisk 0 lam := by
    intro w hw; rw [realDiamDisk_zero_left_eq_closedBall]
    exact coe_mem_secantDiskRegion_iff.mp (hR hw)
  have hZ_fin : MonotoneOperator.finiteSRG Z ⊆ realDiamDisk 0 γ_Z := by
    intro w hw; rw [realDiamDisk_zero_left_eq_closedBall]
    exact coe_mem_secantDiskRegion_iff.mp (hZ hw)
  calc MonotoneOperator.srg (MonotoneOperator.opAdd R Z)
      ⊆ ((↑) : ℂ → OnePoint ℂ) '' (MonotoneOperator.finiteSRG R + realDiamDisk 0 γ_Z) :=
        srg_opAdd_subset_image_add hR_inf hZ_inf hZ_fin (hasChordProperty_realDiamDisk 0 γ_Z)
    _ ⊆ ((↑) : ℂ → OnePoint ℂ) '' (realDiamDisk 0 lam + realDiamDisk 0 γ_Z) :=
        Set.image_mono (Set.add_subset_add_right hR_fin)
    _ = secantDiskRegion (lam + γ_Z) := by
        rw [realDiamDisk_add_realDiamDisk hlam hγ_Z, zero_add, realDiamDisk_zero_left]
/-- Outer coercive half-plane SRG propagation for $(R + Z)^{-1}$: if $0 \le \lambda$,
$0 < \gamma_Z$, $\mathrm{SRG}(R) \subseteq \mathrm{secantDiskRegion}(\lambda)$, and
$\mathrm{SRG}(Z) \subseteq \mathrm{secantDiskRegion}(\gamma_Z)$, then
$\mathrm{SRG}((R + Z)^{-1}) \subseteq
\mathrm{coerciveHalfPlaneRegion}((\lambda + \gamma_Z)^{-1})$. -/
theorem srg_opInv_opAdd_resistor_subset_coerciveHalfPlaneRegion {lam γ_Z : ℝ} (hlam : 0 ≤ lam)
    (hγ_Z : 0 < γ_Z) {R Z : H → Set H}
    (hR : MonotoneOperator.srg R ⊆ secantDiskRegion lam)
    (hZ : MonotoneOperator.srg Z ⊆ secantDiskRegion γ_Z) :
    MonotoneOperator.srg (MonotoneOperator.opInv (MonotoneOperator.opAdd R Z)) ⊆
      coerciveHalfPlaneRegion (lam + γ_Z)⁻¹ := by
  have hsum_pos : 0 < lam + γ_Z := add_pos_of_nonneg_of_pos hlam hγ_Z
  rw [srg_subset_coerciveHalfPlaneRegion_iff_isInputStrictlyIncrementallyPositive,
    isInputStrictlyIncrementallyPositive_opInv_iff hsum_pos,
    ← srg_subset_secantDiskRegion_iff_isOutputStrictlyIncrementallyPositive hsum_pos.le]
  exact srg_opAdd_resistor_subset_secantDiskRegion hlam hγ_Z.le hR hZ
/-- Outer coercive half-plane SRG propagation for the parallel shunt stage
$G_{\mathrm{shunt}} + (R + Z)^{-1}$: if $0 \le \lambda$, $0 < \gamma_Z$,
$\mathrm{SRG}(G_{\mathrm{shunt}}) \subseteq \mathrm{coerciveHalfPlaneRegion}(1)$,
$\mathrm{SRG}(R) \subseteq \mathrm{secantDiskRegion}(\lambda)$, and
$\mathrm{SRG}(Z) \subseteq \mathrm{secantDiskRegion}(\gamma_Z)$, then
$\mathrm{SRG}(G_{\mathrm{shunt}} + (R + Z)^{-1}) \subseteq
\mathrm{coerciveHalfPlaneRegion}(1 + (\lambda + \gamma_Z)^{-1})$. -/
theorem srg_opAdd_shunt_subset_coerciveHalfPlaneRegion {lam γ_Z : ℝ} (hlam : 0 ≤ lam)
    (hγ_Z : 0 < γ_Z) {G_shunt R Z : H → Set H}
    (hG : MonotoneOperator.srg G_shunt ⊆ coerciveHalfPlaneRegion 1)
    (hR : MonotoneOperator.srg R ⊆ secantDiskRegion lam)
    (hZ : MonotoneOperator.srg Z ⊆ secantDiskRegion γ_Z) :
    MonotoneOperator.srg
        (MonotoneOperator.opAdd G_shunt (MonotoneOperator.opInv (MonotoneOperator.opAdd R Z))) ⊆
      coerciveHalfPlaneRegion (1 + (lam + γ_Z)⁻¹) := by
  rw [srg_subset_coerciveHalfPlaneRegion_iff_isInputStrictlyIncrementallyPositive]
  have hG' :=
    (srg_subset_coerciveHalfPlaneRegion_iff_isInputStrictlyIncrementallyPositive 1).mp hG
  have hRZ' :=
    (srg_subset_coerciveHalfPlaneRegion_iff_isInputStrictlyIncrementallyPositive
      (lam + γ_Z)⁻¹).mp
      (srg_opInv_opAdd_resistor_subset_coerciveHalfPlaneRegion hlam hγ_Z hR hZ)
  exact hG'.opAdd hRZ'
/-- Outer secant-disk SRG propagation for a single lattice circuit unit `latticeStep G_shunt R Z`:
if $0 \le \lambda$, $0 < \gamma_Z$,
$\mathrm{SRG}(G_{\mathrm{shunt}}) \subseteq \mathrm{coerciveHalfPlaneRegion}(1)$,
$\mathrm{SRG}(R) \subseteq \mathrm{secantDiskRegion}(\lambda)$, and
$\mathrm{SRG}(Z) \subseteq \mathrm{secantDiskRegion}(\gamma_Z)$, then
$\mathrm{SRG}(\mathrm{latticeStep}\ G_{\mathrm{shunt}}\ R\ Z) \subseteq
\mathrm{secantDiskRegion}((1 + (\lambda + \gamma_Z)^{-1})^{-1})$. -/
theorem srg_latticeStep_subset_secantDiskRegion {lam γ_Z : ℝ} (hlam : 0 ≤ lam)
    (hγ_Z : 0 < γ_Z) {G_shunt R Z : H → Set H}
    (hG : MonotoneOperator.srg G_shunt ⊆ coerciveHalfPlaneRegion 1)
    (hR : MonotoneOperator.srg R ⊆ secantDiskRegion lam)
    (hZ : MonotoneOperator.srg Z ⊆ secantDiskRegion γ_Z) :
    MonotoneOperator.srg (latticeStep G_shunt R Z) ⊆
      secantDiskRegion (1 + (lam + γ_Z)⁻¹)⁻¹ := by
  have hsum_pos : 0 < lam + γ_Z := add_pos_of_nonneg_of_pos hlam hγ_Z
  have hcoer_pos : 0 < 1 + (lam + γ_Z)⁻¹ := add_pos zero_lt_one (inv_pos.mpr hsum_pos)
  rw [latticeStep_def,
    srg_subset_secantDiskRegion_iff_isOutputStrictlyIncrementallyPositive
      (inv_pos.mpr hcoer_pos).le,
    isOutputStrictlyIncrementallyPositive_opInv_iff hcoer_pos,
    ← srg_subset_coerciveHalfPlaneRegion_iff_isInputStrictlyIncrementallyPositive]
  exact srg_opAdd_shunt_subset_coerciveHalfPlaneRegion hlam hγ_Z hG hR hZ

private lemma notMem_srg_infty_and_finiteSRG_subset_of_srg_subset_image {A : H → Set H} {S : Set ℂ}
    (h : MonotoneOperator.srg A ⊆ ((↑) : ℂ → OnePoint ℂ) '' S) :
    OnePoint.infty ∉ MonotoneOperator.srg A ∧ MonotoneOperator.finiteSRG A ⊆ S :=
  ⟨fun hinf ↦ by simpa using h hinf, fun _ hw ↦ by simpa using h hw⟩

/-- First step of the exact graphical SRG derivation for a lattice unit: if $\mu \le \lambda$,
$0 \le \gamma_Z$, $\mathrm{SRG}_{\mathrm{fin}}(R) \subseteq D([\mu, \lambda])$, and
$\mathrm{SRG}_{\mathrm{fin}}(Z) \subseteq D([0, \gamma_Z])$, then
$\mathrm{SRG}_{\mathrm{fin}}(R + Z) \subseteq D([\mu, \lambda + \gamma_Z])$. -/
theorem finiteSRG_opAdd_resistor_subset_realDiamDisk {μ lam γ_Z : ℝ} (hμlam : μ ≤ lam)
    (hγ_Z : 0 ≤ γ_Z) {R Z : H → Set H}
    (hR : MonotoneOperator.finiteSRG R ⊆ realDiamDisk μ lam)
    (hZ : MonotoneOperator.finiteSRG Z ⊆ realDiamDisk 0 γ_Z) :
    MonotoneOperator.finiteSRG (MonotoneOperator.opAdd R Z) ⊆ realDiamDisk μ (lam + γ_Z) := by
  calc MonotoneOperator.finiteSRG (MonotoneOperator.opAdd R Z)
      ⊆ MonotoneOperator.finiteSRG R + realDiamDisk 0 γ_Z :=
        finiteSRG_opAdd_subset R Z hZ (hasChordProperty_realDiamDisk 0 γ_Z)
    _ ⊆ realDiamDisk μ lam + realDiamDisk 0 γ_Z := Set.add_subset_add_right hR
    _ = realDiamDisk μ (lam + γ_Z) := by rw [realDiamDisk_add_realDiamDisk hμlam hγ_Z, add_zero]
/-- Second step of the exact graphical SRG derivation for a lattice unit: if $0 < \mu \le \lambda$,
$0 \le \gamma_Z$, $\mathrm{SRG}(R) \subseteq D([\mu, \lambda])$, and
$\mathrm{SRG}(Z) \subseteq D([0, \gamma_Z])$, then
$\mathrm{SRG}_{\mathrm{fin}}((R + Z)^{-1}) \subseteq D([(\lambda + \gamma_Z)^{-1}, \mu^{-1}])$. -/
theorem finiteSRG_opInv_opAdd_resistor_subset_realDiamDisk {μ lam γ_Z : ℝ} (hμ : 0 < μ)
    (hμlam : μ ≤ lam) (hγ_Z : 0 ≤ γ_Z) {R Z : H → Set H}
    (hR : MonotoneOperator.srg R ⊆ ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk μ lam)
    (hZ : MonotoneOperator.srg Z ⊆ ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk 0 γ_Z) :
    MonotoneOperator.finiteSRG (MonotoneOperator.opInv (MonotoneOperator.opAdd R Z)) ⊆
      realDiamDisk (lam + γ_Z)⁻¹ μ⁻¹ := by
  obtain ⟨hR_inf, hR_fin⟩ := notMem_srg_infty_and_finiteSRG_subset_of_srg_subset_image hR
  obtain ⟨hZ_inf, hZ_fin⟩ := notMem_srg_infty_and_finiteSRG_subset_of_srg_subset_image hZ
  have hRZ_srg : MonotoneOperator.srg (MonotoneOperator.opAdd R Z) ⊆
      ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk μ (lam + γ_Z) := by
    calc MonotoneOperator.srg (MonotoneOperator.opAdd R Z)
        ⊆ ((↑) : ℂ → OnePoint ℂ) '' (MonotoneOperator.finiteSRG R + realDiamDisk 0 γ_Z) :=
          srg_opAdd_subset_image_add hR_inf hZ_inf hZ_fin (hasChordProperty_realDiamDisk 0 γ_Z)
      _ ⊆ ((↑) : ℂ → OnePoint ℂ) '' (realDiamDisk μ lam + realDiamDisk 0 γ_Z) :=
          Set.image_mono (Set.add_subset_add_right hR_fin)
      _ = ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk μ (lam + γ_Z) := by
          rw [realDiamDisk_add_realDiamDisk hμlam hγ_Z, add_zero]
  obtain ⟨hRZ_inf, hRZ_fin⟩ := notMem_srg_infty_and_finiteSRG_subset_of_srg_subset_image hRZ_srg
  intro w hw
  change (w : OnePoint ℂ) ∈ MonotoneOperator.srg (MonotoneOperator.opInv _) at hw
  rw [srg_opInv_eq_invSet, OnePoint.mem_invSet_iff] at hw
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [OnePoint.extInv_zero] at hw; exact False.elim (hRZ_inf hw)
  · rw [OnePoint.extInv_coe_of_ne_zero hw0] at hw
    exact (inv_mem_realDiamDisk_iff hμ (hμlam.trans (le_add_of_nonneg_right hγ_Z))).mpr
      ⟨hw0, hRZ_fin hw⟩

private lemma notMem_srg_infty_opInv_opAdd_resistor {μ lam γ_Z : ℝ} (hμ : 0 < μ)
    (hμlam : μ ≤ lam) (hγ_Z : 0 ≤ γ_Z) {R Z : H → Set H}
    (hR : MonotoneOperator.srg R ⊆ ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk μ lam)
    (hZ : MonotoneOperator.srg Z ⊆ ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk 0 γ_Z) :
    OnePoint.infty ∉
      MonotoneOperator.srg (MonotoneOperator.opInv (MonotoneOperator.opAdd R Z)) := by
  obtain ⟨_, hR_fin⟩ := notMem_srg_infty_and_finiteSRG_subset_of_srg_subset_image hR
  obtain ⟨_, hZ_fin⟩ := notMem_srg_infty_and_finiteSRG_subset_of_srg_subset_image hZ
  have hRZ_fin := finiteSRG_opAdd_resistor_subset_realDiamDisk hμlam hγ_Z hR_fin hZ_fin
  rw [srg_opInv_eq_invSet, OnePoint.mem_invSet_iff, OnePoint.extInv_infty]
  exact fun h0 ↦
    zero_notMem_realDiamDisk hμ (hμlam.trans (le_add_of_nonneg_right hγ_Z)) (hRZ_fin h0)

/-- Third step of the exact graphical SRG derivation for a lattice unit: if $0 < \mu \le \lambda$,
$0 \le \gamma_Z$, $\mathrm{SRG}(R) \subseteq D([\mu, \lambda])$,
$\mathrm{SRG}(Z) \subseteq D([0, \gamma_Z])$, and
$\mathrm{SRG}_{\mathrm{fin}}(G_{\mathrm{shunt}}) \subseteq \{z \in \mathbb{C} \mid
\mathrm{Re}(z) = 1\}$, then
$\mathrm{SRG}_{\mathrm{fin}}(G_{\mathrm{shunt}} + (R + Z)^{-1}) \subseteq
\{z \in \mathbb{C} \mid 1 + (\lambda + \gamma_Z)^{-1} \le \mathrm{Re}(z) \le 1 + \mu^{-1}\}$. -/
theorem finiteSRG_opAdd_shunt_subset_verticalStrip {μ lam γ_Z : ℝ} (hμ : 0 < μ)
    (hμlam : μ ≤ lam) (hγ_Z : 0 ≤ γ_Z) {G_shunt R Z : H → Set H}
    (hG : MonotoneOperator.finiteSRG G_shunt ⊆ {z : ℂ | z.re = 1})
    (hR : MonotoneOperator.srg R ⊆ ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk μ lam)
    (hZ : MonotoneOperator.srg Z ⊆ ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk 0 γ_Z) :
    MonotoneOperator.finiteSRG
        (MonotoneOperator.opAdd G_shunt (MonotoneOperator.opInv (MonotoneOperator.opAdd R Z))) ⊆
      {z : ℂ | 1 + (lam + γ_Z)⁻¹ ≤ z.re ∧ z.re ≤ 1 + μ⁻¹} := by
  have hinv_fin := finiteSRG_opInv_opAdd_resistor_subset_realDiamDisk hμ hμlam hγ_Z hR hZ
  have hsum_sub := finiteSRG_opAdd_subset G_shunt
    (MonotoneOperator.opInv (MonotoneOperator.opAdd R Z)) hinv_fin
    (hasChordProperty_realDiamDisk (lam + γ_Z)⁻¹ μ⁻¹)
  have hba_inv : (lam + γ_Z)⁻¹ ≤ μ⁻¹ :=
    inv_anti₀ hμ (hμlam.trans (le_add_of_nonneg_right hγ_Z))
  rintro w hw; obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := hsum_sub hw
  have hre₁ : z₁.re = 1 := hG hz₁
  obtain ⟨hlow, hhigh⟩ := re_mem_Icc_of_mem_realDiamDisk hba_inv hz₂
  change 1 + (lam + γ_Z)⁻¹ ≤ (z₁ + z₂).re ∧ (z₁ + z₂).re ≤ 1 + μ⁻¹
  rw [Complex.add_re, hre₁]; exact ⟨by linarith, by linarith⟩
/-- Fourth step of the exact graphical SRG derivation for a lattice unit: if $0 < \mu \le \lambda$,
$0 \le \gamma_Z$, $\mathrm{SRG}(R) \subseteq D([\mu, \lambda])$,
$\mathrm{SRG}(Z) \subseteq D([0, \gamma_Z])$, $\infty \notin \mathrm{SRG}(G_{\mathrm{shunt}})$, and
$\mathrm{SRG}_{\mathrm{fin}}(G_{\mathrm{shunt}}) \subseteq \{z \in \mathbb{C} \mid
\mathrm{Re}(z) = 1\}$, then
$\mathrm{SRG}_{\mathrm{fin}}(\mathrm{latticeStep}\ G_{\mathrm{shunt}}\ R\ Z) \subseteq
\mathrm{srgCrescent}\ (1 + \mu^{-1})^{-1}\ (1 + (\lambda + \gamma_Z)^{-1})^{-1}$. -/
theorem finiteSRG_latticeStep_subset_srgCrescent {μ lam γ_Z : ℝ} (hμ : 0 < μ)
    (hμlam : μ ≤ lam) (hγ_Z : 0 ≤ γ_Z) {G_shunt R Z : H → Set H}
    (hG_inf : OnePoint.infty ∉ MonotoneOperator.srg G_shunt)
    (hG : MonotoneOperator.finiteSRG G_shunt ⊆ {z : ℂ | z.re = 1})
    (hR : MonotoneOperator.srg R ⊆ ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk μ lam)
    (hZ : MonotoneOperator.srg Z ⊆ ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk 0 γ_Z) :
    MonotoneOperator.finiteSRG (latticeStep G_shunt R Z) ⊆
      srgCrescent (1 + μ⁻¹)⁻¹ (1 + (lam + γ_Z)⁻¹)⁻¹ := by
  let A := MonotoneOperator.opAdd G_shunt (MonotoneOperator.opInv (MonotoneOperator.opAdd R Z))
  have hinv_inf := notMem_srg_infty_opInv_opAdd_resistor hμ hμlam hγ_Z hR hZ
  have hinv_fin := finiteSRG_opInv_opAdd_resistor_subset_realDiamDisk hμ hμlam hγ_Z hR hZ
  have hA_srg := srg_opAdd_subset_image_add hG_inf hinv_inf hinv_fin
    (hasChordProperty_realDiamDisk (lam + γ_Z)⁻¹ μ⁻¹)
  have hA_inf : OnePoint.infty ∉ MonotoneOperator.srg A :=
    (notMem_srg_infty_and_finiteSRG_subset_of_srg_subset_image hA_srg).1
  have hA_strip := finiteSRG_opAdd_shunt_subset_verticalStrip hμ hμlam hγ_Z hG hR hZ
  have hlg_pos : 0 < lam + γ_Z := add_pos_of_pos_of_nonneg (hμ.trans_le hμlam) hγ_Z
  have ha_pos : 0 < 1 + (lam + γ_Z)⁻¹ := add_pos zero_lt_one (inv_pos.mpr hlg_pos)
  have hab : 1 + (lam + γ_Z)⁻¹ ≤ 1 + μ⁻¹ :=
    add_le_add_right (inv_anti₀ hμ (hμlam.trans (le_add_of_nonneg_right hγ_Z))) 1
  intro w hw
  change (w : OnePoint ℂ) ∈ MonotoneOperator.srg (MonotoneOperator.opInv A) at hw
  rw [srg_opInv_eq_invSet, OnePoint.mem_invSet_iff] at hw
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [OnePoint.extInv_zero] at hw; exact False.elim (hA_inf hw)
  · rw [OnePoint.extInv_coe_of_ne_zero hw0] at hw
    exact (inv_mem_verticalStrip_iff_mem_srgCrescent ha_pos hab hw0).mp (hA_strip hw)

/-! ### Recursive SRG Bounds for the $n$-Unit Lattice Circuit and Capacitor-Removed Truncation -/

private lemma latticeSecantGain_pos_local {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ n : ℕ, 0 < latticeSecantGain lam n
  | 0 => by simp
  | n + 1 => by
    have ih := latticeSecantGain_pos_local hlam n
    rw [latticeSecantGain_succ]; positivity

/-- Outer secant-disk SRG bound for the stage-indexed $n$-unit lattice circuit
`generalLatticeImpedance G_stage R n`: if $0 \le \lambda$,
$\mathrm{SRG}(R) \subseteq \mathrm{secantDiskRegion}(\lambda)$, and
$\mathrm{SRG}(G_{\mathrm{stage}}(k)) \subseteq \mathrm{coerciveHalfPlaneRegion}(1)$ for all
$k \le n$, then
$\mathrm{SRG}(\mathrm{generalLatticeImpedance}\ G_{\mathrm{stage}}\ R\ n) \subseteq
\mathrm{secantDiskRegion}(\lambda_n)$. -/
theorem srg_generalLatticeImpedance_subset_secantDiskRegion {lam : ℝ} (hlam : 0 ≤ lam)
    {G_stage : ℕ → H → Set H} {R : H → Set H}
    (hR : MonotoneOperator.srg R ⊆ secantDiskRegion lam) :
    ∀ {n : ℕ}, (∀ k ≤ n, MonotoneOperator.srg (G_stage k) ⊆ coerciveHalfPlaneRegion 1) →
      MonotoneOperator.srg (generalLatticeImpedance G_stage R n) ⊆
        secantDiskRegion (latticeSecantGain lam n)
  | 0, hG => by
    rw [generalLatticeImpedance_zero, latticeSecantGain_zero,
      srg_subset_secantDiskRegion_iff_isOutputStrictlyIncrementallyPositive zero_le_one]
    have hG0 :=
      (srg_subset_coerciveHalfPlaneRegion_iff_isInputStrictlyIncrementallyPositive 1).mp
        (hG 0 le_rfl)
    simpa using hG0.opInv zero_lt_one
  | n + 1, hG => by
    rw [generalLatticeImpedance_succ, latticeSecantGain_succ]
    have ih := srg_generalLatticeImpedance_subset_secantDiskRegion hlam hR
      (fun k hk ↦ hG k (Nat.le_succ_of_le hk))
    exact srg_latticeStep_subset_secantDiskRegion hlam (latticeSecantGain_pos_local hlam n)
      (hG (n + 1) le_rfl) hR ih
/-- Outer secant-disk SRG bound for the $n$-unit nonlinear RC lattice circuit
$C_n = \mathrm{latticeImpedance}\ G_{RC}\ R\ n$: if $0 \le \lambda$,
$\mathrm{SRG}(R) \subseteq \mathrm{secantDiskRegion}(\lambda)$, and
$\mathrm{SRG}(G_{RC}) \subseteq \mathrm{coerciveHalfPlaneRegion}(1)$, then
$\mathrm{SRG}(C_n) \subseteq \mathrm{secantDiskRegion}(\lambda_n)$. -/
theorem srg_latticeImpedance_subset_secantDiskRegion {lam : ℝ} (hlam : 0 ≤ lam)
    {G_RC R : H → Set H} (hG_RC : MonotoneOperator.srg G_RC ⊆ coerciveHalfPlaneRegion 1)
    (hR : MonotoneOperator.srg R ⊆ secantDiskRegion lam) (n : ℕ) :
    MonotoneOperator.srg (latticeImpedance G_RC R n) ⊆
      secantDiskRegion (latticeSecantGain lam n) :=
  srg_generalLatticeImpedance_subset_secantDiskRegion hlam hR (fun _ _ ↦ hG_RC)
/-- Outer secant-disk SRG bound for the capacitor-removed truncated lattice circuit
$\hat{C} = \mathrm{capacitorTruncatedLatticeImpedance}\ G_{RC}\ G_{\mathrm{lin}}\ R\ n\ r$: if
$0 \le \lambda$, $\mathrm{SRG}(R) \subseteq \mathrm{secantDiskRegion}(\lambda)$,
$\mathrm{SRG}(G_{RC}) \subseteq \mathrm{coerciveHalfPlaneRegion}(1)$, and
$\mathrm{SRG}(G_{\mathrm{lin}}) \subseteq \mathrm{coerciveHalfPlaneRegion}(1)$, then
$\mathrm{SRG}(\hat{C}) \subseteq \mathrm{secantDiskRegion}(\lambda_n)$. -/
theorem srg_capacitorTruncatedLatticeImpedance_subset_secantDiskRegion {lam : ℝ} (hlam : 0 ≤ lam)
    {G_RC G_lin R : H → Set H}
    (hG_RC : MonotoneOperator.srg G_RC ⊆ coerciveHalfPlaneRegion 1)
    (hG_lin : MonotoneOperator.srg G_lin ⊆ coerciveHalfPlaneRegion 1)
    (hR : MonotoneOperator.srg R ⊆ secantDiskRegion lam) (n r : ℕ) :
    MonotoneOperator.srg (capacitorTruncatedLatticeImpedance G_RC G_lin R n r) ⊆
      secantDiskRegion (latticeSecantGain lam n) := by
  refine srg_generalLatticeImpedance_subset_secantDiskRegion hlam hR (fun k _ ↦ ?_)
  split_ifs
  · exact hG_lin
  · exact hG_RC
/-- Secant-disk SRG bounds for the lumped resistive tail (Sections II and III-C): for `n, r : ℕ`
(used when `r < n` in `capacitorTruncatedLatticeImpedance_eq_lumped`), the removed-capacitor tail
`latticeImpedance G_lin R (n - r - 1)` lies in
`secantDiskRegion (latticeSecantGain lam (n - r - 1))`, and the series lumped resistor
`opAdd R (latticeImpedance G_lin R (n - r - 1))` lies in
`secantDiskRegion (lam + latticeSecantGain lam (n - r - 1))`. -/
theorem srg_lumpedTailResistor_subset_secantDiskRegion {lam : ℝ} (hlam : 0 ≤ lam)
    {G_lin R : H → Set H}
    (hG_lin : MonotoneOperator.srg G_lin ⊆ coerciveHalfPlaneRegion 1)
    (hR : MonotoneOperator.srg R ⊆ secantDiskRegion lam) (n r : ℕ) :
    MonotoneOperator.srg (latticeImpedance G_lin R (n - r - 1)) ⊆
        secantDiskRegion (latticeSecantGain lam (n - r - 1)) ∧
      MonotoneOperator.srg (MonotoneOperator.opAdd R (latticeImpedance G_lin R (n - r - 1))) ⊆
        secantDiskRegion (lam + latticeSecantGain lam (n - r - 1)) := by
  have htail := srg_latticeImpedance_subset_secantDiskRegion hlam hG_lin hR (n - r - 1)
  exact ⟨htail, srg_opAdd_resistor_subset_secantDiskRegion hlam
    (latticeSecantGain_pos_local hlam (n - r - 1)).le hR htail⟩
/-- Wrapping `k` `latticeStep G_RC R` layers preserves `secantDiskRegion` along
`latticeSecantGain`: if `srg Z_term ⊆ secantDiskRegion (latticeSecantGain lam m)`, then
`srg (latticeWrapper G_RC R k Z_term) ⊆ secantDiskRegion (latticeSecantGain lam (m + k))`. -/
theorem srg_latticeWrapper_subset_secantDiskRegion {lam : ℝ} (hlam : 0 ≤ lam)
    {G_RC R Z_term : H → Set H}
    (hG_RC : MonotoneOperator.srg G_RC ⊆ coerciveHalfPlaneRegion 1)
    (hR : MonotoneOperator.srg R ⊆ secantDiskRegion lam)
    {m : ℕ} (hZ : MonotoneOperator.srg Z_term ⊆ secantDiskRegion (latticeSecantGain lam m)) :
    ∀ k : ℕ, MonotoneOperator.srg (latticeWrapper G_RC R k Z_term) ⊆
      secantDiskRegion (latticeSecantGain lam (m + k))
  | 0 => hZ
  | k + 1 => by
    rw [latticeWrapper_succ, ← Nat.add_assoc, latticeSecantGain_succ]
    exact srg_latticeStep_subset_secantDiskRegion hlam (latticeSecantGain_pos_local hlam (m + k))
      hG_RC hR (srg_latticeWrapper_subset_secantDiskRegion hlam hG_RC hR hZ k)
/-- Alternative lumped-resistance SRG derivation for `capacitorTruncatedLatticeImpedance`
(`r < n`) via `capacitorTruncatedLatticeImpedance_eq_lumped`, routing through the lumped tail
resistor `R + latticeImpedance G_lin R (n - r - 1)` and wrapping `r` outer RC stages. -/
theorem srg_capacitorTruncatedLatticeImpedance_subset_secantDiskRegion_of_lumped {lam : ℝ}
    (hlam : 0 ≤ lam) {G_RC G_lin R : H → Set H}
    (hG_RC : MonotoneOperator.srg G_RC ⊆ coerciveHalfPlaneRegion 1)
    (hG_lin : MonotoneOperator.srg G_lin ⊆ coerciveHalfPlaneRegion 1)
    (hR : MonotoneOperator.srg R ⊆ secantDiskRegion lam) {n r : ℕ} (hrn : r < n) :
    MonotoneOperator.srg (capacitorTruncatedLatticeImpedance G_RC G_lin R n r) ⊆
      secantDiskRegion (latticeSecantGain lam n) := by
  rw [capacitorTruncatedLatticeImpedance_eq_lumped G_RC G_lin R hrn]
  have hlumped := (srg_lumpedTailResistor_subset_secantDiskRegion hlam hG_lin hR n r).2
  have hsum_pos : 0 < lam + latticeSecantGain lam (n - r - 1) :=
    add_pos_of_nonneg_of_pos hlam (latticeSecantGain_pos_local hlam (n - r - 1))
  have hcoer_pos : 0 < 1 + (lam + latticeSecantGain lam (n - r - 1))⁻¹ :=
    add_pos zero_lt_one (inv_pos.mpr hsum_pos)
  have hgain : latticeSecantGain lam (n - r) =
      (1 + (lam + latticeSecantGain lam (n - r - 1))⁻¹)⁻¹ := by
    conv_lhs => rw [show n - r = (n - r - 1) + 1 by omega, latticeSecantGain_succ]
  have hinner :
      MonotoneOperator.srg (latticeStep G_RC R (latticeImpedance G_lin R (n - r - 1))) ⊆
        secantDiskRegion (latticeSecantGain lam (n - r)) := by
    rw [hgain, latticeStep_def,
      srg_subset_secantDiskRegion_iff_isOutputStrictlyIncrementallyPositive
        (inv_pos.mpr hcoer_pos).le,
      isOutputStrictlyIncrementallyPositive_opInv_iff hcoer_pos]
    have hG_RC' :=
      (srg_subset_coerciveHalfPlaneRegion_iff_isInputStrictlyIncrementallyPositive 1).mp hG_RC
    have hlumped' :=
      (srg_subset_secantDiskRegion_iff_isOutputStrictlyIncrementallyPositive
        hsum_pos.le).mp hlumped
    exact hG_RC'.opAdd (hlumped'.opInv hsum_pos)
  simpa [Nat.sub_add_cancel hrn.le] using
    srg_latticeWrapper_subset_secantDiskRegion hlam hG_RC hR hinner r

private lemma srg_subset_coerciveHalfPlaneRegion_one_of_finiteSRG_re_eq_one {G : H → Set H}
    (hG : MonotoneOperator.finiteSRG G ⊆ {z : ℂ | z.re = 1}) :
    MonotoneOperator.srg G ⊆ coerciveHalfPlaneRegion 1 := by
  intro z hz; induction z using OnePoint.rec with
  | infty => exact infty_mem_coerciveHalfPlaneRegion 1
  | coe w => rw [coe_mem_coerciveHalfPlaneRegion_iff]; exact (hG hz).ge

private lemma srg_subset_secantDiskRegion_of_srg_subset_realDiamDisk {μ lam : ℝ} (hμ : 0 ≤ μ)
    {R : H → Set H}
    (hR : MonotoneOperator.srg R ⊆ ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk μ lam) :
    MonotoneOperator.srg R ⊆ secantDiskRegion lam := by
  rw [← realDiamDisk_zero_left]
  exact hR.trans (Set.image_mono (realDiamDisk_subset_realDiamDisk hμ le_rfl))

/-- Exact crescent SRG bound for the stage-indexed $n$-unit lattice circuit ($n \ge 1$): if
$0 < \mu \le \lambda$, $\mathrm{SRG}(R) \subseteq D([\mu, \lambda])$, and for every $k \le n$,
$\infty \notin \mathrm{SRG}(G_{\mathrm{stage}}(k))$ and
$\mathrm{SRG}_{\mathrm{fin}}(G_{\mathrm{stage}}(k)) \subseteq \{z \in \mathbb{C} \mid
\mathrm{Re}(z) = 1\}$, then
$\mathrm{SRG}_{\mathrm{fin}}(\mathrm{generalLatticeImpedance}\ G_{\mathrm{stage}}\ R\ n) \subseteq
\mathrm{srgCrescent}\ (1 + \mu^{-1})^{-1}\ \lambda_n$. -/
theorem finiteSRG_generalLatticeImpedance_subset_srgCrescent {μ lam : ℝ} (hμ : 0 < μ)
    (hμlam : μ ≤ lam) {G_stage : ℕ → H → Set H} {R : H → Set H}
    (hR : MonotoneOperator.srg R ⊆ ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk μ lam)
    {n : ℕ} (hn : 1 ≤ n)
    (hG_inf : ∀ k ≤ n, OnePoint.infty ∉ MonotoneOperator.srg (G_stage k))
    (hG : ∀ k ≤ n, MonotoneOperator.finiteSRG (G_stage k) ⊆ {z : ℂ | z.re = 1}) :
    MonotoneOperator.finiteSRG (generalLatticeImpedance G_stage R n) ⊆
      srgCrescent (1 + μ⁻¹)⁻¹ (latticeSecantGain lam n) := by
  rcases n with _ | m
  · omega
  · rw [generalLatticeImpedance_succ, latticeSecantGain_succ]
    have hlam : 0 ≤ lam := (hμ.trans_le hμlam).le
    have hR_sec : MonotoneOperator.srg R ⊆ secantDiskRegion lam :=
      srg_subset_secantDiskRegion_of_srg_subset_realDiamDisk hμ.le hR
    have hZ_sec : MonotoneOperator.srg (generalLatticeImpedance G_stage R m) ⊆
        ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk 0 (latticeSecantGain lam m) := by
      rw [realDiamDisk_zero_left]
      exact srg_generalLatticeImpedance_subset_secantDiskRegion hlam hR_sec
        (fun k hk ↦ srg_subset_coerciveHalfPlaneRegion_one_of_finiteSRG_re_eq_one
          (hG k (Nat.le_succ_of_le hk)))
    exact finiteSRG_latticeStep_subset_srgCrescent hμ hμlam
      (latticeSecantGain_pos_local hlam m).le
      (hG_inf (m + 1) le_rfl) (hG (m + 1) le_rfl) hR hZ_sec
/-- Exact crescent SRG bound for the $n$-unit nonlinear RC lattice circuit
$C_n = \mathrm{latticeImpedance}\ G_{RC}\ R\ n$ ($n \ge 1$): if $0 < \mu \le \lambda$,
$\mathrm{SRG}(R) \subseteq D([\mu, \lambda])$, $\infty \notin \mathrm{SRG}(G_{RC})$, and
$\mathrm{SRG}_{\mathrm{fin}}(G_{RC}) \subseteq \{z \in \mathbb{C} \mid \mathrm{Re}(z) = 1\}$, then
$\mathrm{SRG}_{\mathrm{fin}}(C_n) \subseteq
\mathrm{srgCrescent}\ (1 + \mu^{-1})^{-1}\ \lambda_n$. -/
theorem finiteSRG_latticeImpedance_subset_srgCrescent {μ lam : ℝ} (hμ : 0 < μ)
    (hμlam : μ ≤ lam) {G_RC R : H → Set H}
    (hG_RC_inf : OnePoint.infty ∉ MonotoneOperator.srg G_RC)
    (hG_RC : MonotoneOperator.finiteSRG G_RC ⊆ {z : ℂ | z.re = 1})
    (hR : MonotoneOperator.srg R ⊆ ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk μ lam)
    {n : ℕ} (hn : 1 ≤ n) :
    MonotoneOperator.finiteSRG (latticeImpedance G_RC R n) ⊆
      srgCrescent (1 + μ⁻¹)⁻¹ (latticeSecantGain lam n) :=
  finiteSRG_generalLatticeImpedance_subset_srgCrescent hμ hμlam hR hn
    (fun _ _ ↦ hG_RC_inf) (fun _ _ ↦ hG_RC)
/-- Exact crescent SRG bound for the capacitor-removed truncated lattice circuit
$\hat{C} = \mathrm{capacitorTruncatedLatticeImpedance}\ G_{RC}\ G_{\mathrm{lin}}\ R\ n\ r$
($n \ge 1$): if $0 < \mu \le \lambda$, $\mathrm{SRG}(R) \subseteq D([\mu, \lambda])$,
$\infty \notin \mathrm{SRG}(G_{RC})$, $\infty \notin \mathrm{SRG}(G_{\mathrm{lin}})$, and
$\mathrm{SRG}_{\mathrm{fin}}(G_{RC}), \mathrm{SRG}_{\mathrm{fin}}(G_{\mathrm{lin}}) \subseteq
\{z \in \mathbb{C} \mid \mathrm{Re}(z) = 1\}$, then
$\mathrm{SRG}_{\mathrm{fin}}(\hat{C}) \subseteq
\mathrm{srgCrescent}\ (1 + \mu^{-1})^{-1}\ \lambda_n$. -/
theorem finiteSRG_capacitorTruncatedLatticeImpedance_subset_srgCrescent {μ lam : ℝ} (hμ : 0 < μ)
    (hμlam : μ ≤ lam) {G_RC G_lin R : H → Set H}
    (hG_RC_inf : OnePoint.infty ∉ MonotoneOperator.srg G_RC)
    (hG_RC : MonotoneOperator.finiteSRG G_RC ⊆ {z : ℂ | z.re = 1})
    (hG_lin_inf : OnePoint.infty ∉ MonotoneOperator.srg G_lin)
    (hG_lin : MonotoneOperator.finiteSRG G_lin ⊆ {z : ℂ | z.re = 1})
    (hR : MonotoneOperator.srg R ⊆ ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk μ lam)
    {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    MonotoneOperator.finiteSRG (capacitorTruncatedLatticeImpedance G_RC G_lin R n r) ⊆
      srgCrescent (1 + μ⁻¹)⁻¹ (latticeSecantGain lam n) := by
  refine finiteSRG_generalLatticeImpedance_subset_srgCrescent hμ hμlam hR hn
    (fun _ _ ↦ by split_ifs <;> assumption) (fun _ _ ↦ by split_ifs <;> assumption)
/-- Coercive half-plane SRG bound for the $n$-unit lattice voltage-to-current relation
$C_n^{-1} = \mathrm{latticeAdmittance}\ G_{RC}\ R\ n$: if $0 \le \lambda$,
$\mathrm{SRG}(R) \subseteq \mathrm{secantDiskRegion}(\lambda)$, and
$\mathrm{SRG}(G_{RC}) \subseteq \mathrm{coerciveHalfPlaneRegion}(1)$, then
$\mathrm{SRG}(C_n^{-1}) \subseteq \mathrm{coerciveHalfPlaneRegion}(\lambda_n^{-1})$. -/
theorem srg_latticeAdmittance_subset_coerciveHalfPlaneRegion {lam : ℝ} (hlam : 0 ≤ lam)
    {G_RC R : H → Set H} (hG_RC : MonotoneOperator.srg G_RC ⊆ coerciveHalfPlaneRegion 1)
    (hR : MonotoneOperator.srg R ⊆ secantDiskRegion lam) (n : ℕ) :
    MonotoneOperator.srg (latticeAdmittance G_RC R n) ⊆
      coerciveHalfPlaneRegion (latticeSecantGain lam n)⁻¹ := by
  have hpos := latticeSecantGain_pos_local hlam n
  rw [latticeAdmittance_def,
    srg_subset_coerciveHalfPlaneRegion_iff_isInputStrictlyIncrementallyPositive,
    isInputStrictlyIncrementallyPositive_opInv_iff hpos,
    ← srg_subset_secantDiskRegion_iff_isOutputStrictlyIncrementallyPositive hpos.le]
  exact srg_latticeImpedance_subset_secantDiskRegion hlam hG_RC hR n
/-- Exact vertical-strip SRG bound for the $(m + 1)$-unit lattice voltage-to-current relation
$C_{m+1}^{-1} = \mathrm{latticeAdmittance}\ G_{RC}\ R\ (m + 1)$ (Section V, `SRG_derivation_A2.pdf`
top): if $0 < \mu \le \lambda$, $\mathrm{SRG}(R) \subseteq D([\mu, \lambda])$, and
$\mathrm{SRG}_{\mathrm{fin}}(G_{RC}) \subseteq \{z \in \mathbb{C} \mid \mathrm{Re}(z) = 1\}$,
then $\mathrm{SRG}_{\mathrm{fin}}(C_{m+1}^{-1}) \subseteq
\{z \in \mathbb{C} \mid 1 + (\lambda + \lambda_m)^{-1} \le \mathrm{Re}(z) \le 1 + \mu^{-1}\}$. -/
theorem finiteSRG_latticeAdmittance_subset_verticalStrip {μ lam : ℝ} (hμ : 0 < μ)
    (hμlam : μ ≤ lam) {G_RC R : H → Set H}
    (hG_RC : MonotoneOperator.finiteSRG G_RC ⊆ {z : ℂ | z.re = 1})
    (hR : MonotoneOperator.srg R ⊆ ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk μ lam) (m : ℕ) :
    MonotoneOperator.finiteSRG (latticeAdmittance G_RC R (m + 1)) ⊆
      {z : ℂ | 1 + (lam + latticeSecantGain lam m)⁻¹ ≤ z.re ∧ z.re ≤ 1 + μ⁻¹} := by
  have hlam : 0 ≤ lam := (hμ.trans_le hμlam).le
  have hR_sec := srg_subset_secantDiskRegion_of_srg_subset_realDiamDisk hμ.le hR
  have hZ_sec : MonotoneOperator.srg (latticeImpedance G_RC R m) ⊆
      ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk 0 (latticeSecantGain lam m) := by
    rw [realDiamDisk_zero_left]
    exact srg_latticeImpedance_subset_secantDiskRegion hlam
      (srg_subset_coerciveHalfPlaneRegion_one_of_finiteSRG_re_eq_one hG_RC) hR_sec m
  rw [latticeAdmittance_def, latticeImpedance_succ, latticeStep_def, MonotoneOperator.opInv_opInv]
  exact finiteSRG_opAdd_shunt_subset_verticalStrip hμ hμlam
    (latticeSecantGain_pos_local hlam m).le hG_RC hR hZ_sec
/-- Coercive half-plane SRG bound for the $n$-unit capacitor-removed truncated lattice
voltage-to-current relation $\hat{C}^{-1} = \mathrm{capacitorTruncatedLatticeAdmittance}\
G_{RC}\ G_{\mathrm{lin}}\ R\ n\ r$ (`paper.tex:344-346, 737-738`): if $0 \le \lambda$,
$\mathrm{SRG}(R) \subseteq \mathrm{secantDiskRegion}(\lambda)$,
$\mathrm{SRG}(G_{RC}) \subseteq \mathrm{coerciveHalfPlaneRegion}(1)$, and
$\mathrm{SRG}(G_{\mathrm{lin}}) \subseteq \mathrm{coerciveHalfPlaneRegion}(1)$, then
$\mathrm{SRG}(\hat{C}^{-1}) \subseteq \mathrm{coerciveHalfPlaneRegion}(\lambda_n^{-1})$. -/
theorem srg_capacitorTruncatedLatticeAdmittance_subset_coerciveHalfPlaneRegion {lam : ℝ}
    (hlam : 0 ≤ lam) {G_RC G_lin R : H → Set H}
    (hG_RC : MonotoneOperator.srg G_RC ⊆ coerciveHalfPlaneRegion 1)
    (hG_lin : MonotoneOperator.srg G_lin ⊆ coerciveHalfPlaneRegion 1)
    (hR : MonotoneOperator.srg R ⊆ secantDiskRegion lam) (n r : ℕ) :
    MonotoneOperator.srg (capacitorTruncatedLatticeAdmittance G_RC G_lin R n r) ⊆
      coerciveHalfPlaneRegion (latticeSecantGain lam n)⁻¹ := by
  have hpos := latticeSecantGain_pos_local hlam n
  rw [capacitorTruncatedLatticeAdmittance_def,
    srg_subset_coerciveHalfPlaneRegion_iff_isInputStrictlyIncrementallyPositive,
    isInputStrictlyIncrementallyPositive_opInv_iff hpos,
    ← srg_subset_secantDiskRegion_iff_isOutputStrictlyIncrementallyPositive hpos.le]
  exact srg_capacitorTruncatedLatticeImpedance_subset_secantDiskRegion hlam hG_RC hG_lin hR n r
/-- Exact vertical-strip SRG bound for the $(m + 1)$-unit capacitor-removed truncated lattice
voltage-to-current relation $\hat{C}^{-1}$ (`paper.tex:344-346, 737-738`): if $0 < \mu \le \lambda$,
$\mathrm{SRG}_{\mathrm{fin}}(G_{RC}) \subseteq \{z \in \mathbb{C} \mid \mathrm{Re}(z) = 1\}$,
$\mathrm{SRG}_{\mathrm{fin}}(G_{\mathrm{lin}}) \subseteq \{z \in \mathbb{C} \mid
\mathrm{Re}(z) = 1\}$, and $\mathrm{SRG}(R) \subseteq D([\mu, \lambda])$, then
$\mathrm{SRG}_{\mathrm{fin}}(\hat{C}^{-1}) \subseteq
\{z \in \mathbb{C} \mid 1 + (\lambda + \lambda_m)^{-1} \le \mathrm{Re}(z) \le 1 + \mu^{-1}\}$. -/
theorem finiteSRG_capacitorTruncatedLatticeAdmittance_subset_verticalStrip {μ lam : ℝ}
    (hμ : 0 < μ) (hμlam : μ ≤ lam) {G_RC G_lin R : H → Set H}
    (hG_RC : MonotoneOperator.finiteSRG G_RC ⊆ {z : ℂ | z.re = 1})
    (hG_lin : MonotoneOperator.finiteSRG G_lin ⊆ {z : ℂ | z.re = 1})
    (hR : MonotoneOperator.srg R ⊆ ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk μ lam) (m r : ℕ) :
    MonotoneOperator.finiteSRG (capacitorTruncatedLatticeAdmittance G_RC G_lin R (m + 1) r) ⊆
      {z : ℂ | 1 + (lam + latticeSecantGain lam m)⁻¹ ≤ z.re ∧ z.re ≤ 1 + μ⁻¹} := by
  have hlam : 0 ≤ lam := (hμ.trans_le hμlam).le
  have hR_sec := srg_subset_secantDiskRegion_of_srg_subset_realDiamDisk hμ.le hR
  have hG_RC_srg := srg_subset_coerciveHalfPlaneRegion_one_of_finiteSRG_re_eq_one hG_RC
  have hG_lin_srg := srg_subset_coerciveHalfPlaneRegion_one_of_finiteSRG_re_eq_one hG_lin
  have hZ_sec : MonotoneOperator.srg (generalLatticeImpedance
      (fun k ↦ if k < (m + 1) - r then G_lin else G_RC) R m) ⊆
      ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk 0 (latticeSecantGain lam m) := by
    rw [realDiamDisk_zero_left]
    refine srg_generalLatticeImpedance_subset_secantDiskRegion hlam hR_sec (fun k _ ↦ ?_)
    split_ifs
    · exact hG_lin_srg
    · exact hG_RC_srg
  rw [capacitorTruncatedLatticeAdmittance_succ_eq_opAdd]
  exact finiteSRG_opAdd_shunt_subset_verticalStrip hμ hμlam
    (latticeSecantGain_pos_local hlam m).le hG_RC hR hZ_sec
end LatticeSRGPropagation

/-! ### Equilibrium Preservation at Zero Input for Lattice Circuits -/

section LatticeZeroEquilibrium
variable {H : Type*} [AddZeroClass H]
/-- If `(0 : H) ∈ G_shunt 0`, `(0 : H) ∈ R 0`, and `(0 : H) ∈ Z 0`, then
`(0 : H) ∈ latticeStep G_shunt R Z 0`. -/
theorem zero_mem_latticeStep_zero {G_shunt R Z : H → Set H}
    (hG0 : (0 : H) ∈ G_shunt 0) (hR0 : (0 : H) ∈ R 0) (hZ0 : (0 : H) ∈ Z 0) :
    (0 : H) ∈ latticeStep G_shunt R Z 0 := by
  rw [latticeStep_def, MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_opAdd_iff]
  refine ⟨0, hG0, 0, ?_, add_zero 0⟩
  rw [MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_opAdd_iff]
  exact ⟨0, hR0, 0, hZ0, add_zero 0⟩
/-- If `(0 : H) ∈ R 0` and `(0 : H) ∈ G_stage k 0` for all $k \le n$, then
`(0 : H) ∈ generalLatticeImpedance G_stage R n 0`. -/
theorem zero_mem_generalLatticeImpedance_zero {G_stage : ℕ → H → Set H} {R : H → Set H}
    (hR0 : (0 : H) ∈ R 0) :
    ∀ {n : ℕ}, (∀ k ≤ n, (0 : H) ∈ G_stage k 0) → (0 : H) ∈ generalLatticeImpedance G_stage R n 0
  | 0, hG0 => hG0 0 le_rfl
  | n + 1, hG0 =>
    zero_mem_latticeStep_zero (hG0 (n + 1) le_rfl) hR0
      (zero_mem_generalLatticeImpedance_zero hR0 (fun k hk ↦ hG0 k (Nat.le_succ_of_le hk)))
/-- If `(0 : H) ∈ G_RC 0` and `(0 : H) ∈ R 0`, then `(0 : H) ∈ latticeImpedance G_RC R n 0`. -/
theorem zero_mem_latticeImpedance_zero {G_RC R : H → Set H}
    (hG_RC0 : (0 : H) ∈ G_RC 0) (hR0 : (0 : H) ∈ R 0) (n : ℕ) :
    (0 : H) ∈ latticeImpedance G_RC R n 0 :=
  zero_mem_generalLatticeImpedance_zero hR0 (fun _ _ ↦ hG_RC0)
/-- If `(0 : H) ∈ G_RC 0`, `(0 : H) ∈ G_lin 0`, and `(0 : H) ∈ R 0`, then
`(0 : H) ∈ capacitorTruncatedLatticeImpedance G_RC G_lin R n r 0`. -/
theorem zero_mem_capacitorTruncatedLatticeImpedance_zero {G_RC G_lin R : H → Set H}
    (hG_RC0 : (0 : H) ∈ G_RC 0) (hG_lin0 : (0 : H) ∈ G_lin 0) (hR0 : (0 : H) ∈ R 0) (n r : ℕ) :
    (0 : H) ∈ capacitorTruncatedLatticeImpedance G_RC G_lin R n r 0 :=
  zero_mem_generalLatticeImpedance_zero hR0 (fun _ _ ↦ by split_ifs <;> assumption)
/-- If `(0 : H) ∈ G_RC 0` and `(0 : H) ∈ R 0`, then `(0 : H) ∈ latticeAdmittance G_RC R n 0`. -/
theorem zero_mem_latticeAdmittance_zero {G_RC R : H → Set H}
    (hG_RC0 : (0 : H) ∈ G_RC 0) (hR0 : (0 : H) ∈ R 0) (n : ℕ) :
    (0 : H) ∈ latticeAdmittance G_RC R n 0 := by
  rw [latticeAdmittance_def, MonotoneOperator.mem_opInv_iff]
  exact zero_mem_latticeImpedance_zero hG_RC0 hR0 n
/-- If `(0 : H) ∈ G_RC 0`, `(0 : H) ∈ G_lin 0`, and `(0 : H) ∈ R 0`, then
`(0 : H) ∈ capacitorTruncatedLatticeAdmittance G_RC G_lin R n r 0`. -/
theorem zero_mem_capacitorTruncatedLatticeAdmittance_zero {G_RC G_lin R : H → Set H}
    (hG_RC0 : (0 : H) ∈ G_RC 0) (hG_lin0 : (0 : H) ∈ G_lin 0) (hR0 : (0 : H) ∈ R 0) (n r : ℕ) :
    (0 : H) ∈ capacitorTruncatedLatticeAdmittance G_RC G_lin R n r 0 := by
  rw [capacitorTruncatedLatticeAdmittance_def, MonotoneOperator.mem_opInv_iff]
  exact zero_mem_capacitorTruncatedLatticeImpedance_zero hG_RC0 hG_lin0 hR0 n r
end LatticeZeroEquilibrium

/-! ### Main Lattice Circuit Secant-Gain and Capacitor-Truncation Error Bound Theorems -/

section LatticeErrorBounds
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- The $n$-unit nonlinear RC lattice circuit $C_n = \mathrm{latticeImpedance}\ G_{RC}\ R\ n$
is $1/\lambda_n$-output strictly incrementally positive with incremental secant gain
$\lambda_n = \mathrm{latticeSecantGain}\ \lambda\ n$. -/
theorem isOutputStrictlyIncrementallyPositive_latticeImpedance {lam : ℝ} (hlam : 0 ≤ lam)
    {G_RC R : H → Set H} (hG_RC : MonotoneOperator.srg G_RC ⊆ coerciveHalfPlaneRegion 1)
    (hR : MonotoneOperator.srg R ⊆ secantDiskRegion lam) (n : ℕ) :
    IsOutputStrictlyIncrementallyPositive (latticeSecantGain lam n)
      (latticeImpedance G_RC R n) := by
  rw [← srg_subset_secantDiskRegion_iff_isOutputStrictlyIncrementallyPositive
    (latticeSecantGain_pos_local hlam n).le]
  exact srg_latticeImpedance_subset_secantDiskRegion hlam hG_RC hR n
/-- The capacitor-removed truncated lattice circuit
$\hat{C} = \mathrm{capacitorTruncatedLatticeImpedance}\ G_{RC}\ G_{\mathrm{lin}}\ R\ n\ r$ is
$1/\lambda_n$-output strictly incrementally positive with the same incremental secant gain
$\lambda_n = \mathrm{latticeSecantGain}\ \lambda\ n$. -/
theorem isOutputStrictlyIncrementallyPositive_capacitorTruncatedLatticeImpedance {lam : ℝ}
    (hlam : 0 ≤ lam) {G_RC G_lin R : H → Set H}
    (hG_RC : MonotoneOperator.srg G_RC ⊆ coerciveHalfPlaneRegion 1)
    (hG_lin : MonotoneOperator.srg G_lin ⊆ coerciveHalfPlaneRegion 1)
    (hR : MonotoneOperator.srg R ⊆ secantDiskRegion lam) (n r : ℕ) :
    IsOutputStrictlyIncrementallyPositive (latticeSecantGain lam n)
      (capacitorTruncatedLatticeImpedance G_RC G_lin R n r) := by
  rw [← srg_subset_secantDiskRegion_iff_isOutputStrictlyIncrementallyPositive
    (latticeSecantGain_pos_local hlam n).le]
  exact srg_capacitorTruncatedLatticeImpedance_subset_secantDiskRegion hlam hG_RC hG_lin hR n r
/-- Graphical SRG disk bound for the lattice capacitor-truncation error relation $C_n - \hat{C}$:
if $0 \le \lambda$, $\mathrm{SRG}(R) \subseteq \mathrm{secantDiskRegion}(\lambda)$,
$\mathrm{SRG}(G_{RC}) \subseteq \mathrm{coerciveHalfPlaneRegion}(1)$, and
$\mathrm{SRG}(G_{\mathrm{lin}}) \subseteq \mathrm{coerciveHalfPlaneRegion}(1)$, then
$\mathrm{SRG}(C_n - \hat{C}) \subseteq \mathrm{gainDiskRegion}(\lambda_n)$. -/
theorem srg_errorRelation_lattice_subset_gainDiskRegion {lam : ℝ} (hlam : 0 ≤ lam)
    {G_RC G_lin R : H → Set H} (hG_RC : MonotoneOperator.srg G_RC ⊆ coerciveHalfPlaneRegion 1)
    (hG_lin : MonotoneOperator.srg G_lin ⊆ coerciveHalfPlaneRegion 1)
    (hR : MonotoneOperator.srg R ⊆ secantDiskRegion lam) (n r : ℕ) :
    MonotoneOperator.srg (errorRelation (latticeImpedance G_RC R n)
      (capacitorTruncatedLatticeImpedance G_RC G_lin R n r)) ⊆
        gainDiskRegion (latticeSecantGain lam n) :=
  srg_errorRelation_subset_gainDiskRegion_of_secantDiskRegion
    (srg_latticeImpedance_subset_secantDiskRegion hlam hG_RC hR n)
    (srg_capacitorTruncatedLatticeImpedance_subset_secantDiskRegion hlam hG_RC hG_lin hR n r)
/-- Incremental gain bound (`HasIncrementalGainBound`) of $\lambda_n$ for the lattice
capacitor-truncation error relation $C_n - \hat{C}$. -/
theorem hasIncrementalGainBound_errorRelation_lattice {lam : ℝ} (hlam : 0 ≤ lam)
    {G_RC G_lin R : H → Set H} (hG_RC : MonotoneOperator.srg G_RC ⊆ coerciveHalfPlaneRegion 1)
    (hG_lin : MonotoneOperator.srg G_lin ⊆ coerciveHalfPlaneRegion 1)
    (hR : MonotoneOperator.srg R ⊆ secantDiskRegion lam) (n r : ℕ) :
    HasIncrementalGainBound (latticeSecantGain lam n)
      (errorRelation (latticeImpedance G_RC R n)
        (capacitorTruncatedLatticeImpedance G_RC G_lin R n r)) :=
  (srg_subset_gainDiskRegion_iff_hasIncrementalGainBound
    (latticeSecantGain_pos_local hlam n).le).mp
    (srg_errorRelation_lattice_subset_gainDiskRegion hlam hG_RC hG_lin hR n r)
/-- Main graphical truncation error bounds for the $n$-unit nonlinear RC lattice circuit $C_n$ and
its capacitor-removed truncation $\hat{C}$: under $0 \le \lambda$,
$\mathrm{SRG}(R) \subseteq \mathrm{secantDiskRegion}(\lambda)$,
$\mathrm{SRG}(G_{RC}) \subseteq \mathrm{coerciveHalfPlaneRegion}(1)$,
$\mathrm{SRG}(G_{\mathrm{lin}}) \subseteq \mathrm{coerciveHalfPlaneRegion}(1)$, and
$0 \in C_n(0)$, $0 \in \hat{C}(0)$, the zero-input and incremental error gains satisfy
$\mathrm{zeroInputErrorGain}(C_n, \hat{C}) \le \mathrm{incrementalErrorGain}(C_n, \hat{C}) \le
\lambda_n$, and $\|v_0 - \hat{v}_0\| \le \lambda_n \|i\|$ for all $i \in H$, $v_0 \in C_n(i)$,
and $\hat{v}_0 \in \hat{C}(i)$. -/
theorem lattice_truncation_error_gain_bounds {lam : ℝ} (hlam : 0 ≤ lam) {G_RC G_lin R : H → Set H}
    (hG_RC : MonotoneOperator.srg G_RC ⊆ coerciveHalfPlaneRegion 1)
    (hG_lin : MonotoneOperator.srg G_lin ⊆ coerciveHalfPlaneRegion 1)
    (hR : MonotoneOperator.srg R ⊆ secantDiskRegion lam) (n r : ℕ)
    (hC0 : (0 : H) ∈ latticeImpedance G_RC R n 0)
    (hC_hat0 : (0 : H) ∈ capacitorTruncatedLatticeImpedance G_RC G_lin R n r 0) :
    (zeroInputErrorGain (latticeImpedance G_RC R n)
        (capacitorTruncatedLatticeImpedance G_RC G_lin R n r) ≤
      incrementalErrorGain (latticeImpedance G_RC R n)
        (capacitorTruncatedLatticeImpedance G_RC G_lin R n r) ∧
      incrementalErrorGain (latticeImpedance G_RC R n)
        (capacitorTruncatedLatticeImpedance G_RC G_lin R n r) ≤ latticeSecantGain lam n) ∧
    ∀ ⦃i v₀ v_hat₀ : H⦄, v₀ ∈ latticeImpedance G_RC R n i →
      v_hat₀ ∈ capacitorTruncatedLatticeImpedance G_RC G_lin R n r i →
      ‖v₀ - v_hat₀‖ ≤ latticeSecantGain lam n * ‖i‖ := by
  have hM : 0 ≤ latticeSecantGain lam n := (latticeSecantGain_pos_local hlam n).le
  have hsrg := srg_errorRelation_lattice_subset_gainDiskRegion hlam hG_RC hG_lin hR n r
  refine ⟨⟨zeroInputErrorGain_le_incrementalErrorGain hC0 hC_hat0
      (bddAbove_incrementalErrorQuotientSet_of_srg_subset_gainDiskRegion hM hsrg),
    incrementalErrorGain_le_of_srg_subset_gainDiskRegion hM hsrg⟩,
    fun _ _ _ hv₀ hv_hat₀ ↦
      norm_output_sub_le_of_srg_subset_gainDiskRegion hM hsrg hC0 hC_hat0 hv₀ hv_hat₀⟩
/-- Sector-bound specialization of the lattice capacitor-truncation error theorem: if $R$ satisfies
`SatisfiesHilbertSectorBound μ lam R` with $0 \le \mu \le \lambda$, $G_{RC}$ and $G_{\mathrm{lin}}$
are $1$-input strictly incrementally positive, and $0 \in R(0)$, $0 \in G_{RC}(0)$,
$0 \in G_{\mathrm{lin}}(0)$, then both $C_n$ and $\hat{C}$ have incremental secant gain
$\lambda_n$, and the zero-input and incremental error gains are bounded by $\lambda_n$. -/
theorem lattice_truncation_error_gain_bounds_of_sectorBound {μ lam : ℝ} (hμ : 0 ≤ μ)
    (hμlam : μ ≤ lam) {G_RC G_lin R : H → Set H}
    (hG_RC : IsInputStrictlyIncrementallyPositive 1 G_RC)
    (hG_lin : IsInputStrictlyIncrementallyPositive 1 G_lin)
    (hR : SatisfiesHilbertSectorBound μ lam R)
    (hG_RC0 : (0 : H) ∈ G_RC 0) (hG_lin0 : (0 : H) ∈ G_lin 0) (hR0 : (0 : H) ∈ R 0) (n r : ℕ) :
    IsOutputStrictlyIncrementallyPositive (latticeSecantGain lam n) (latticeImpedance G_RC R n) ∧
      IsOutputStrictlyIncrementallyPositive (latticeSecantGain lam n)
        (capacitorTruncatedLatticeImpedance G_RC G_lin R n r) ∧
      (zeroInputErrorGain (latticeImpedance G_RC R n)
          (capacitorTruncatedLatticeImpedance G_RC G_lin R n r) ≤
        incrementalErrorGain (latticeImpedance G_RC R n)
          (capacitorTruncatedLatticeImpedance G_RC G_lin R n r) ∧
        incrementalErrorGain (latticeImpedance G_RC R n)
          (capacitorTruncatedLatticeImpedance G_RC G_lin R n r) ≤ latticeSecantGain lam n) ∧
      ∀ ⦃i v₀ v_hat₀ : H⦄, v₀ ∈ latticeImpedance G_RC R n i →
        v_hat₀ ∈ capacitorTruncatedLatticeImpedance G_RC G_lin R n r i →
        ‖v₀ - v_hat₀‖ ≤ latticeSecantGain lam n * ‖i‖ := by
  have hlam : 0 ≤ lam := hμ.trans hμlam
  have hG_RC_srg : MonotoneOperator.srg G_RC ⊆ coerciveHalfPlaneRegion 1 :=
    (srg_subset_coerciveHalfPlaneRegion_iff_isInputStrictlyIncrementallyPositive 1).mpr hG_RC
  have hG_lin_srg : MonotoneOperator.srg G_lin ⊆ coerciveHalfPlaneRegion 1 :=
    (srg_subset_coerciveHalfPlaneRegion_iff_isInputStrictlyIncrementallyPositive 1).mpr hG_lin
  have hR_srg : MonotoneOperator.srg R ⊆ secantDiskRegion lam :=
    (srg_subset_secantDiskRegion_iff_isOutputStrictlyIncrementallyPositive hlam).mpr
      (hR.isOutputStrictlyIncrementallyPositive hμ hμlam)
  have hC0 := zero_mem_latticeImpedance_zero hG_RC0 hR0 n
  have hC_hat0 := zero_mem_capacitorTruncatedLatticeImpedance_zero hG_RC0 hG_lin0 hR0 n r
  exact ⟨isOutputStrictlyIncrementallyPositive_latticeImpedance hlam hG_RC_srg hR_srg n,
    isOutputStrictlyIncrementallyPositive_capacitorTruncatedLatticeImpedance hlam hG_RC_srg
      hG_lin_srg hR_srg n r,
    lattice_truncation_error_gain_bounds hlam hG_RC_srg hG_lin_srg hR_srg n r hC0 hC_hat0⟩

/-! ### General Stage-Indexed Lattice Truncation Error Bounds (`paper.tex:736`) -/

/-- Graphical SRG disk bound for the truncation error relation between two stage-indexed $n$-unit
lattice circuits (`paper.tex:736`): if $0 \le \lambda$,
$\mathrm{SRG}(G_1(k)), \mathrm{SRG}(G_2(k)) \subseteq \mathrm{coerciveHalfPlaneRegion}(1)$ for
all $k \le n$, and $\mathrm{SRG}(R) \subseteq \mathrm{secantDiskRegion}(\lambda)$, then
$\mathrm{SRG}(\mathrm{errorRelation}\ (\mathrm{generalLatticeImpedance}\ G_1\ R\ n)\
(\mathrm{generalLatticeImpedance}\ G_2\ R\ n)) \subseteq \mathrm{gainDiskRegion}(\lambda_n)$. -/
theorem srg_errorRelation_generalLattice_subset_gainDiskRegion {lam : ℝ} (hlam : 0 ≤ lam)
    {G₁ G₂ : ℕ → H → Set H} {R : H → Set H} {n : ℕ}
    (hG₁ : ∀ k ≤ n, MonotoneOperator.srg (G₁ k) ⊆ coerciveHalfPlaneRegion 1)
    (hG₂ : ∀ k ≤ n, MonotoneOperator.srg (G₂ k) ⊆ coerciveHalfPlaneRegion 1)
    (hR : MonotoneOperator.srg R ⊆ secantDiskRegion lam) :
    MonotoneOperator.srg (errorRelation (generalLatticeImpedance G₁ R n)
      (generalLatticeImpedance G₂ R n)) ⊆ gainDiskRegion (latticeSecantGain lam n) :=
  srg_errorRelation_subset_gainDiskRegion_of_secantDiskRegion
    (srg_generalLatticeImpedance_subset_secantDiskRegion hlam hR hG₁)
    (srg_generalLatticeImpedance_subset_secantDiskRegion hlam hR hG₂)

/-- Main graphical truncation error bounds for two general stage-indexed $n$-unit lattice circuits
with arbitrary linear or nonlinear port-closest elements (`paper.tex:736`): under $0 \le \lambda$,
$\mathrm{SRG}(G_1(k)), \mathrm{SRG}(G_2(k)) \subseteq \mathrm{coerciveHalfPlaneRegion}(1)$ for
all $k \le n$, $\mathrm{SRG}(R) \subseteq \mathrm{secantDiskRegion}(\lambda)$, and
$0 \in G_1(k)(0)$, $0 \in G_2(k)(0)$ ($k \le n$), $0 \in R(0)$, both circuits are
$1/\lambda_n$-output strictly incrementally positive, the zero-input and incremental error gains are
bounded by $\lambda_n$, and $\|v_0 - \hat{v}_0\| \le \lambda_n \|i\|$. -/
theorem generalLattice_truncation_error_gain_bounds {lam : ℝ} (hlam : 0 ≤ lam)
    {G₁ G₂ : ℕ → H → Set H} {R : H → Set H} {n : ℕ}
    (hG₁ : ∀ k ≤ n, MonotoneOperator.srg (G₁ k) ⊆ coerciveHalfPlaneRegion 1)
    (hG₂ : ∀ k ≤ n, MonotoneOperator.srg (G₂ k) ⊆ coerciveHalfPlaneRegion 1)
    (hR : MonotoneOperator.srg R ⊆ secantDiskRegion lam)
    (hG₁0 : ∀ k ≤ n, (0 : H) ∈ G₁ k 0) (hG₂0 : ∀ k ≤ n, (0 : H) ∈ G₂ k 0)
    (hR0 : (0 : H) ∈ R 0) :
    IsOutputStrictlyIncrementallyPositive (latticeSecantGain lam n)
        (generalLatticeImpedance G₁ R n) ∧
      IsOutputStrictlyIncrementallyPositive (latticeSecantGain lam n)
        (generalLatticeImpedance G₂ R n) ∧
      (zeroInputErrorGain (generalLatticeImpedance G₁ R n) (generalLatticeImpedance G₂ R n) ≤
        incrementalErrorGain (generalLatticeImpedance G₁ R n) (generalLatticeImpedance G₂ R n) ∧
        incrementalErrorGain (generalLatticeImpedance G₁ R n) (generalLatticeImpedance G₂ R n) ≤
          latticeSecantGain lam n) ∧
      ∀ ⦃i v₀ v_hat₀ : H⦄, v₀ ∈ generalLatticeImpedance G₁ R n i →
        v_hat₀ ∈ generalLatticeImpedance G₂ R n i →
        ‖v₀ - v_hat₀‖ ≤ latticeSecantGain lam n * ‖i‖ := by
  have hM : 0 ≤ latticeSecantGain lam n := (latticeSecantGain_pos_local hlam n).le
  have h1 := srg_generalLatticeImpedance_subset_secantDiskRegion hlam hR hG₁
  have h2 := srg_generalLatticeImpedance_subset_secantDiskRegion hlam hR hG₂
  have h01 := zero_mem_generalLatticeImpedance_zero hR0 hG₁0
  have h02 := zero_mem_generalLatticeImpedance_zero hR0 hG₂0
  have hsrg := srg_errorRelation_generalLattice_subset_gainDiskRegion hlam hG₁ hG₂ hR
  refine ⟨(srg_subset_secantDiskRegion_iff_isOutputStrictlyIncrementallyPositive hM).mp h1,
    (srg_subset_secantDiskRegion_iff_isOutputStrictlyIncrementallyPositive hM).mp h2,
    ⟨zeroInputErrorGain_le_incrementalErrorGain h01 h02
        (bddAbove_incrementalErrorQuotientSet_of_srg_subset_gainDiskRegion hM hsrg),
      incrementalErrorGain_le_of_srg_subset_gainDiskRegion hM hsrg⟩,
    fun _ _ _ hv₀ hv_hat₀ ↦
      norm_output_sub_le_of_srg_subset_gainDiskRegion hM hsrg h01 h02 hv₀ hv_hat₀⟩

/-! ### Voltage-to-Current ($v$-$i$) Lattice Admittance Positivity and Error Bounds -/

/-- The $n$-unit lattice voltage-to-current relation
$Y_n = \mathrm{latticeAdmittance}\ G_{RC}\ R\ n$ is $\lambda_n^{-1}$-input strictly incrementally
positive. -/
theorem isInputStrictlyIncrementallyPositive_latticeAdmittance {lam : ℝ} (hlam : 0 ≤ lam)
    {G_RC R : H → Set H} (hG_RC : MonotoneOperator.srg G_RC ⊆ coerciveHalfPlaneRegion 1)
    (hR : MonotoneOperator.srg R ⊆ secantDiskRegion lam) (n : ℕ) :
    IsInputStrictlyIncrementallyPositive (latticeSecantGain lam n)⁻¹
      (latticeAdmittance G_RC R n) :=
  (srg_subset_coerciveHalfPlaneRegion_iff_isInputStrictlyIncrementallyPositive
    (latticeSecantGain lam n)⁻¹).mp
    (srg_latticeAdmittance_subset_coerciveHalfPlaneRegion hlam hG_RC hR n)

/-- The $n$-unit capacitor-removed truncated lattice voltage-to-current relation
$\hat{Y} = \mathrm{capacitorTruncatedLatticeAdmittance}\ G_{RC}\ G_{\mathrm{lin}}\ R\ n\ r$ is
$\lambda_n^{-1}$-input strictly incrementally positive. -/
theorem isInputStrictlyIncrementallyPositive_capacitorTruncatedLatticeAdmittance {lam : ℝ}
    (hlam : 0 ≤ lam) {G_RC G_lin R : H → Set H}
    (hG_RC : MonotoneOperator.srg G_RC ⊆ coerciveHalfPlaneRegion 1)
    (hG_lin : MonotoneOperator.srg G_lin ⊆ coerciveHalfPlaneRegion 1)
    (hR : MonotoneOperator.srg R ⊆ secantDiskRegion lam) (n r : ℕ) :
    IsInputStrictlyIncrementallyPositive (latticeSecantGain lam n)⁻¹
      (capacitorTruncatedLatticeAdmittance G_RC G_lin R n r) :=
  (srg_subset_coerciveHalfPlaneRegion_iff_isInputStrictlyIncrementallyPositive
    (latticeSecantGain lam n)⁻¹).mp
    (srg_capacitorTruncatedLatticeAdmittance_subset_coerciveHalfPlaneRegion
      hlam hG_RC hG_lin hR n r)

private lemma graph_errorRelation_opAdd_left_subset {G A B : H → Set H}
    (hG : MonotoneOperator.IsAtMostSingleValued G) :
    MonotoneOperator.graph
        (errorRelation (MonotoneOperator.opAdd G A) (MonotoneOperator.opAdd G B)) ⊆
      MonotoneOperator.graph (errorRelation A B) := by
  rintro ⟨x, e⟩ he
  rw [MonotoneOperator.mem_graph_iff, mem_errorRelation_iff] at he ⊢
  obtain ⟨y, hy, y_hat, hy_hat, rfl⟩ := he
  obtain ⟨g₁, hg₁, a, ha, rfl⟩ := MonotoneOperator.mem_opAdd_iff.mp hy
  obtain ⟨g₂, hg₂, b, hb, rfl⟩ := MonotoneOperator.mem_opAdd_iff.mp hy_hat
  obtain rfl : g₁ = g₂ := MonotoneOperator.isAtMostSingleValued_iff.mp hG x hg₁ hg₂
  exact ⟨a, ha, b, hb, by abel⟩

/-- Graphical SRG disk bound for the $(m + 1)$-unit $v$-$i$ lattice admittance truncation error
relation $C_{m+1}^{-1} - \hat{C}_{m+1}^{-1}$ (`paper.tex:344-346, 737-738`): under
$0 < \mu \le \lambda$, single-valuedness of $G_{RC}$,
$\mathrm{SRG}(G_{RC}) \subseteq \mathrm{coerciveHalfPlaneRegion}(1)$,
$\mathrm{SRG}(G_{\mathrm{lin}}) \subseteq \mathrm{coerciveHalfPlaneRegion}(1)$, and
$\mathrm{SRG}(R) \subseteq D([\mu, \lambda])$, the outer shunt admittance $G_{RC}$ cancels in the
difference and
$\mathrm{SRG}(C_{m+1}^{-1} - \hat{C}_{m+1}^{-1}) \subseteq
\mathrm{gainDiskRegion}(\mu^{-1} - (\lambda + \lambda_m)^{-1})$. -/
theorem srg_errorRelation_latticeAdmittance_subset_gainDiskRegion {μ lam : ℝ} (hμ : 0 < μ)
    (hμlam : μ ≤ lam) {G_RC G_lin R : H → Set H}
    (hG_sv : MonotoneOperator.IsAtMostSingleValued G_RC)
    (hG_RC : MonotoneOperator.srg G_RC ⊆ coerciveHalfPlaneRegion 1)
    (hG_lin : MonotoneOperator.srg G_lin ⊆ coerciveHalfPlaneRegion 1)
    (hR : MonotoneOperator.srg R ⊆ ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk μ lam) (m r : ℕ) :
    MonotoneOperator.srg (errorRelation (latticeAdmittance G_RC R (m + 1))
      (capacitorTruncatedLatticeAdmittance G_RC G_lin R (m + 1) r)) ⊆
        gainDiskRegion (μ⁻¹ - (lam + latticeSecantGain lam m)⁻¹) := by
  have hlam : 0 ≤ lam := (hμ.trans_le hμlam).le
  have hγ_nonneg : 0 ≤ latticeSecantGain lam m := (latticeSecantGain_pos_local hlam m).le
  have hR_sec := srg_subset_secantDiskRegion_of_srg_subset_realDiamDisk hμ.le hR
  have hZm_srg : MonotoneOperator.srg (latticeImpedance G_RC R m) ⊆
      ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk 0 (latticeSecantGain lam m) := by
    rw [realDiamDisk_zero_left]
    exact srg_latticeImpedance_subset_secantDiskRegion hlam hG_RC hR_sec m
  have hZhat_srg : MonotoneOperator.srg (generalLatticeImpedance
      (fun k ↦ if k < (m + 1) - r then G_lin else G_RC) R m) ⊆
      ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk 0 (latticeSecantGain lam m) := by
    rw [realDiamDisk_zero_left]
    refine srg_generalLatticeImpedance_subset_secantDiskRegion hlam hR_sec (fun k _ ↦ ?_)
    split_ifs
    · exact hG_lin
    · exact hG_RC
  let A := MonotoneOperator.opInv (MonotoneOperator.opAdd R (latticeImpedance G_RC R m))
  let B := MonotoneOperator.opInv (MonotoneOperator.opAdd R
    (generalLatticeImpedance (fun k ↦ if k < (m + 1) - r then G_lin else G_RC) R m))
  have hA_inf : OnePoint.infty ∉ MonotoneOperator.srg A :=
    notMem_srg_infty_opInv_opAdd_resistor hμ hμlam hγ_nonneg hR hZm_srg
  have hB_inf : OnePoint.infty ∉ MonotoneOperator.srg B :=
    notMem_srg_infty_opInv_opAdd_resistor hμ hμlam hγ_nonneg hR hZhat_srg
  let c : ℝ := ((lam + latticeSecantGain lam m)⁻¹ + μ⁻¹) / 2
  let rad : ℝ := (μ⁻¹ - (lam + latticeSecantGain lam m)⁻¹) / 2
  have hA_fin : MonotoneOperator.finiteSRG A ⊆ Metric.closedBall (c : ℂ) rad :=
    (finiteSRG_opInv_opAdd_resistor_subset_realDiamDisk hμ hμlam hγ_nonneg hR hZm_srg).trans
      (by rw [realDiamDisk_def])
  have hB_fin : MonotoneOperator.finiteSRG B ⊆ Metric.closedBall (c : ℂ) rad :=
    (finiteSRG_opInv_opAdd_resistor_subset_realDiamDisk hμ hμlam hγ_nonneg hR hZhat_srg).trans
      (by rw [realDiamDisk_def])
  have hsrg_sub : MonotoneOperator.srg (errorRelation (latticeAdmittance G_RC R (m + 1))
      (capacitorTruncatedLatticeAdmittance G_RC G_lin R (m + 1) r)) ⊆
      MonotoneOperator.srg (errorRelation A B) := by
    rw [latticeAdmittance_succ, capacitorTruncatedLatticeAdmittance_succ_eq_opAdd]
    exact MonotoneOperator.srg_mono (graph_errorRelation_opAdd_left_subset hG_sv)
  have h2R : 2 * rad = μ⁻¹ - (lam + latticeSecantGain lam m)⁻¹ := by dsimp [rad]; ring
  refine hsrg_sub.trans ?_
  rw [← h2R]
  exact srg_errorRelation_subset_gainDiskRegion_two_mul hA_inf hB_inf hA_fin hB_fin

/-- Main $v$-$i$ admittance truncation error bounds for the $(m + 1)$-unit nonlinear RC lattice
circuit ($Y = C_{m+1}^{-1}$, $\hat{Y} = \hat{C}_{m+1}^{-1}$, `paper.tex:344-346, 737-738`):
under $0 < \mu \le \lambda$, single-valuedness of $G_{RC}$,
$\mathrm{SRG}(G_{RC}) \subseteq \mathrm{coerciveHalfPlaneRegion}(1)$,
$\mathrm{SRG}(G_{\mathrm{lin}}) \subseteq \mathrm{coerciveHalfPlaneRegion}(1)$,
$\mathrm{SRG}(R) \subseteq D([\mu, \lambda])$, and $0 \in G_{RC}(0)$, $0 \in G_{\mathrm{lin}}(0)$,
$0 \in R(0)$, both admittances are $\lambda_{m+1}^{-1}$-input strictly incrementally positive,
satisfy $0 \in Y(0)$ and $0 \in \hat{Y}(0)$, the zero-input and incremental admittance error gains
are bounded by $\mu^{-1} - (\lambda + \lambda_m)^{-1}$, and
$\|i - \hat{i}\| \le (\mu^{-1} - (\lambda + \lambda_m)^{-1}) \|v\|$ for all $v \in H$, $i \in Y(v)$,
and $\hat{i} \in \hat{Y}(v)$. -/
theorem lattice_admittance_truncation_error_gain_bounds {μ lam : ℝ} (hμ : 0 < μ) (hμlam : μ ≤ lam)
    {G_RC G_lin R : H → Set H}
    (hG_sv : MonotoneOperator.IsAtMostSingleValued G_RC)
    (hG_RC : MonotoneOperator.srg G_RC ⊆ coerciveHalfPlaneRegion 1)
    (hG_lin : MonotoneOperator.srg G_lin ⊆ coerciveHalfPlaneRegion 1)
    (hR : MonotoneOperator.srg R ⊆ ((↑) : ℂ → OnePoint ℂ) '' realDiamDisk μ lam)
    (hG_RC0 : (0 : H) ∈ G_RC 0) (hG_lin0 : (0 : H) ∈ G_lin 0) (hR0 : (0 : H) ∈ R 0)
    (m r : ℕ) :
    let Y := latticeAdmittance G_RC R (m + 1)
    let Y_hat := capacitorTruncatedLatticeAdmittance G_RC G_lin R (m + 1) r
    let M := μ⁻¹ - (lam + latticeSecantGain lam m)⁻¹
    IsInputStrictlyIncrementallyPositive (latticeSecantGain lam (m + 1))⁻¹ Y ∧
      IsInputStrictlyIncrementallyPositive (latticeSecantGain lam (m + 1))⁻¹ Y_hat ∧
      (0 : H) ∈ Y 0 ∧ (0 : H) ∈ Y_hat 0 ∧
      (zeroInputErrorGain Y Y_hat ≤ incrementalErrorGain Y Y_hat ∧
        incrementalErrorGain Y Y_hat ≤ M) ∧
      ∀ ⦃v i i_hat : H⦄, i ∈ Y v → i_hat ∈ Y_hat v → ‖i - i_hat‖ ≤ M * ‖v‖ := by
  intro Y Y_hat M
  have hlam : 0 ≤ lam := (hμ.trans_le hμlam).le
  have hR_sec := srg_subset_secantDiskRegion_of_srg_subset_realDiamDisk hμ.le hR
  have hM : 0 ≤ M := sub_nonneg.mpr
    (inv_anti₀ hμ (hμlam.trans (le_add_of_nonneg_right (latticeSecantGain_pos_local hlam m).le)))
  have hY0 : (0 : H) ∈ Y 0 := zero_mem_latticeAdmittance_zero hG_RC0 hR0 (m + 1)
  have hYhat0 : (0 : H) ∈ Y_hat 0 :=
    zero_mem_capacitorTruncatedLatticeAdmittance_zero hG_RC0 hG_lin0 hR0 (m + 1) r
  have hsrg := srg_errorRelation_latticeAdmittance_subset_gainDiskRegion hμ hμlam hG_sv hG_RC hG_lin
    hR m r
  refine ⟨isInputStrictlyIncrementallyPositive_latticeAdmittance hlam hG_RC hR_sec (m + 1),
    isInputStrictlyIncrementallyPositive_capacitorTruncatedLatticeAdmittance
      hlam hG_RC hG_lin hR_sec (m + 1) r,
    hY0, hYhat0,
    ⟨zeroInputErrorGain_le_incrementalErrorGain hY0 hYhat0
        (bddAbove_incrementalErrorQuotientSet_of_srg_subset_gainDiskRegion hM hsrg),
      incrementalErrorGain_le_of_srg_subset_gainDiskRegion hM hsrg⟩,
    fun _ _ _ hi hi_hat ↦
      norm_output_sub_le_of_srg_subset_gainDiskRegion hM hsrg hY0 hYhat0 hi hi_hat⟩
end LatticeErrorBounds
end Papers.arxiv_2204_01434
