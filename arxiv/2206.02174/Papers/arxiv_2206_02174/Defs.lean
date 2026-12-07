module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v2),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.PDE.HalfPlaneBesselGreen.BesselBridge
public import Papers.arxiv_2206_02174.LambDipole

/-!
# Shared QGSW Dynamics and Variational Formulation Definitions

Core definitions, canonical carriers, and basic symmetry/conservation bridges for the
quasi-geostrophic shallow-water (QGSW) Lamb dipole stability formalization of Shanfa Lai, Guolin
Qin, and Weicheng Zhan (`main.tex`, `arXiv:2206.02174v2`), proved
under standard Lean axioms:

1. **Planar geometry and odd extension** (`horizUnit`, `horizTranslate`, `oddExtendSecond`):
   horizontal unit vector `e₁ = (1, 0)`, horizontal shift `f(· + c e₁)`, and odd reflection
   extension from `PDE.upperHalfPlane` (`Π = {x ∈ ℝ² | 0 < x₂}`) to `ℝ²`.
2. **Whole-plane vs. half-plane impulse, stream function, kinetic energy, and QGSW velocity**
   (`impulseHalfPlane`, `impulseWhole`, `besselStreamWhole`, `kineticEnergyWhole`,
   `qgswVelocityKernel`, `qgswVelocity`): bridges between whole-plane `ℝ²` quantities on odd-in-`x₂`
   flows and half-plane `Π` quantities (`impulseWhole (oddExtendSecond ω) = 2 * impulseHalfPlane ω`,
   `besselStreamWhole (oddExtendSecond ω) = PDE.besselPotentialHalfPlane ω` on `Π`, and
   `kineticEnergyWhole (oddExtendSecond ω) = PDE.besselKineticEnergy ω`), together with the
   factor-of-2 discrepancy counterexample `wholePlaneImpulse_lambVorticity_discrepancy`.
3. **`Lᵖ`-regular solutions of the QGSW equations** (`IsLpRegularSolution`, Definition `1.1` /
   `\label{def:1.3}`).
4. **Variational maximization problem on `Π`** (`admissibleSet`, `qgswEnergy`, `supEnergy`,
   `maximizerSet`, `admissibleSetLp`, `maximizerSetLp`, `thresholdNu`) and orbital stability metrics
   (`orbitalNorm`, `orbitalDistMaximizers`, `orbitalDistDipole`).

## Main declarations

* `Papers.«arxiv-2206.02174».horizUnit`, `Papers.«arxiv-2206.02174».horizTranslate`,
  `Papers.«arxiv-2206.02174».oddExtendSecond`: planar shift and odd-in-`x₂` extension.
* `Papers.«arxiv-2206.02174».impulseHalfPlane`, `Papers.«arxiv-2206.02174».impulseWhole`,
  `Papers.«arxiv-2206.02174».impulseWhole_oddExtendSecond`,
  `Papers.«arxiv-2206.02174».wholePlaneImpulse_lambVorticity_discrepancy`: half-plane vs.
  whole-plane impulse and compiled-source factor-of-2 counterexample.
* `Papers.«arxiv-2206.02174».besselStreamWhole`, `Papers.«arxiv-2206.02174».kineticEnergyWhole`,
  `Papers.«arxiv-2206.02174».qgswVelocityKernel`, `Papers.«arxiv-2206.02174».qgswVelocity`,
  `Papers.«arxiv-2206.02174».IsLpRegularSolution`: whole-plane QGSW stream/velocity operators and
  Definition `1.1` (`\label{def:1.3}`, `Lᵖ`-regular weak solutions).
* `Papers.«arxiv-2206.02174».admissibleSet`, `Papers.«arxiv-2206.02174».qgswEnergy`,
  `Papers.«arxiv-2206.02174».supEnergy`, `Papers.«arxiv-2206.02174».maximizerSet`,
  `Papers.«arxiv-2206.02174».admissibleSetLp`, `Papers.«arxiv-2206.02174».maximizerSetLp`,
  `Papers.«arxiv-2206.02174».thresholdNu`, `Papers.«arxiv-2206.02174».orbitalNorm`,
  `Papers.«arxiv-2206.02174».orbitalDistMaximizers`, `Papers.«arxiv-2206.02174».orbitalDistDipole`:
  Section 2 variational problem `(2.3)`–`(2.4)` (`\label{1.11}`–`\label{1.12}`), threshold `ν₀`,
  and orbital distances.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v2`):
  - Section 1.1 (`(1.1)` / `\label{1.1}`) and Section 1.3, Definition `1.1` (`\label{def:1.3}`) and
    Theorem `1.2` (`\label{thm1.4}`): `qgswVelocityKernel`, `qgswVelocity`, `IsLpRegularSolution`,
    `orbitalNorm`, `orbitalDistDipole`.
  - Section 2 (`\label{sec1.5}`, equations `(2.1)`–`(2.4)` / `\label{1.9}`–`\label{1.12}`,
    Proposition `2.1` / `\label{thm1.2}`):
    `impulseHalfPlane`, `impulseWhole`, `admissibleSet`, `qgswEnergy`, `supEnergy`, `maximizerSet`,
    `admissibleSetLp`, `maximizerSetLp`.
  - Section 4 (`\label{sect3}`), Lemma `4.2` (`\label{lm3.2}`): `thresholdNu`.
  - Section 6 (`\label{sect5}`), Theorem `6.1` (`\label{lm5.1}`): `orbitalDistMaximizers`.

## Formalization notes

* Section 2 (`main.tex` line 519 vs. lines 523, 550, 665, 683, and 1060): line 519 writes the
  whole-plane integral `I(ω) = ∫_{ℝ²} x₂ ω(x) dx` under the odd-in-`x₂` extension convention of
  line 485, whereas `𝒜_{μ,ν}` (line 523), `W = μ / I(ω_L^{λ,1})` in Proposition `2.1` / Corollary
  `4.6`, and `ϱ(λ)` (Section 3, line 665) use the half-plane impulse `∫_Π x₂ ω(x) dx = I(ω) / 2`.
  Verified by `wholePlaneImpulse_lambVorticity_discrepancy`; see
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PDE Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2206_02174

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Horizontal translations and odd extension across `{x₂ = 0}` -/

/-- Horizontal unit vector `e₁ = (1, 0)` in `ℝ² = EuclideanSpace ℝ (Fin 2)`. -/
def horizUnit : E2 := !₂[1, 0]

/-- Coordinate formula for `horizUnit`. -/
theorem horizUnit_def : horizUnit = (!₂[1, 0] : E2) := by rfl

@[simp, grind =]
theorem horizUnit_apply_zero : horizUnit 0 = 1 := by rfl

@[simp, grind =]
theorem horizUnit_apply_one : horizUnit 1 = 0 := by rfl

@[simp, grind =]
theorem norm_horizUnit : ‖horizUnit‖ = 1 := by
  have hsq : ‖horizUnit‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, horizUnit_apply_zero,
      horizUnit_apply_one]
    norm_num
  nlinarith [norm_nonneg horizUnit]

/-- Horizontal translation `(horizTranslate c f) x = f (x + c • horizUnit)`. -/
def horizTranslate (c : ℝ) (f : E2 → ℝ) (x : E2) : ℝ :=
  f (x + c • horizUnit)

/-- Unapplied formula for `horizTranslate`. -/
theorem horizTranslate_def (c : ℝ) (f : E2 → ℝ) :
    horizTranslate c f = fun x ↦ f (x + c • horizUnit) := by rfl

@[simp, grind =]
theorem horizTranslate_apply (c : ℝ) (f : E2 → ℝ) (x : E2) :
    horizTranslate c f x = f (x + c • horizUnit) := by rfl

@[simp, grind =]
theorem horizTranslate_zero (f : E2 → ℝ) : horizTranslate 0 f = f := by
  ext x; simp

theorem horizTranslate_horizTranslate (c₁ c₂ : ℝ) (f : E2 → ℝ) :
    horizTranslate c₁ (horizTranslate c₂ f) = horizTranslate (c₁ + c₂) f := by
  ext x; simp [add_smul, add_assoc]

/-- Odd extension across `{x₂ = 0}` from `upperHalfPlane` (`{x | 0 < x 1}`) to `ℝ²`:
equals `ω x` for `x 1 > 0`, `-ω (reflectSecond x)` for `x 1 < 0`, and `0` on `{x 1 = 0}`. -/
def oddExtendSecond (ω : E2 → ℝ) (x : E2) : ℝ :=
  if 0 < x 1 then ω x else if x 1 < 0 then -ω (reflectSecond x) else 0

/-- Unapplied formula for `oddExtendSecond`. -/
theorem oddExtendSecond_def (ω : E2 → ℝ) :
    oddExtendSecond ω = fun x ↦
      if 0 < x 1 then ω x else if x 1 < 0 then -ω (reflectSecond x) else 0 := by rfl

/-- Identification of `oddExtendSecond` with `PDE.halfPlaneOddExtend`. -/
theorem oddExtendSecond_eq_halfPlaneOddExtend (ω : E2 → ℝ) :
    oddExtendSecond ω = PDE.halfPlaneOddExtend ω := by
  ext x
  rw [oddExtendSecond_def, halfPlaneOddExtend_def]

theorem oddExtendSecond_apply (ω : E2 → ℝ) (x : E2) :
    oddExtendSecond ω x =
      if 0 < x 1 then ω x else if x 1 < 0 then -ω (reflectSecond x) else 0 := by rfl

@[simp, grind =]
theorem oddExtendSecond_of_pos (ω : E2 → ℝ) {x : E2} (hx : 0 < x 1) :
    oddExtendSecond ω x = ω x := by
  rw [oddExtendSecond_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

@[simp, grind =]
theorem oddExtendSecond_of_neg (ω : E2 → ℝ) {x : E2} (hx : x 1 < 0) :
    oddExtendSecond ω x = -ω (reflectSecond x) := by
  rw [oddExtendSecond_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_gt,
    ite_eq_left_iff.mpr fun h ↦ absurd hx h]

@[simp, grind =]
theorem oddExtendSecond_of_zero (ω : E2 → ℝ) {x : E2} (hx : x 1 = 0) :
    oddExtendSecond ω x = 0 := by
  simp [oddExtendSecond_apply, hx]

/-- `oddExtendSecond ω` is odd under `reflectSecond` everywhere on `ℝ²`. -/
@[simp, grind =]
theorem oddExtendSecond_reflectSecond (ω : E2 → ℝ) (x : E2) :
    oddExtendSecond ω (reflectSecond x) = -oddExtendSecond ω x := by
  rcases lt_trichotomy (x 1) 0 with hlt | heq | hgt
  · have hr : 0 < (reflectSecond x) 1 := by simp [hlt]
    rw [oddExtendSecond_of_pos ω hr, oddExtendSecond_of_neg ω hlt, neg_neg]
  · have hr : (reflectSecond x) 1 = 0 := by simp [heq]
    rw [oddExtendSecond_of_zero ω hr, oddExtendSecond_of_zero ω heq, neg_zero]
  · have hr : (reflectSecond x) 1 < 0 := by simp [hgt]
    rw [oddExtendSecond_of_neg ω hr, reflectSecond_reflectSecond, oddExtendSecond_of_pos ω hgt]

/-- `oddExtendSecond` commutes with horizontal translations `horizTranslate c`. -/
theorem oddExtendSecond_horizTranslate (c : ℝ) (ω : E2 → ℝ) :
    oddExtendSecond (horizTranslate c ω) = horizTranslate c (oddExtendSecond ω) := by
  ext x
  have h1 : (x + c • horizUnit) 1 = x 1 := by simp
  have href : reflectSecond (x + c • horizUnit) = reflectSecond x + c • horizUnit := by
    ext i; fin_cases i <;> simp
  simp only [horizTranslate_apply, oddExtendSecond_apply, h1, href]

private lemma volume_second_eq_zero : volume {x : E2 | x 1 = 0} = 0 := by
  let e : ℝ × ℝ ≃ᵐ E2 :=
    (MeasurableEquiv.finTwoArrow).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hmp : MeasurePreserving e (volume.prod volume) volume := by
    have h2 : MeasurePreserving (@MeasurableEquiv.finTwoArrow ℝ _).symm
        (volume.prod volume) volume := by
      rw [← Measure.volume_eq_prod]; exact (volume_preserving_finTwoArrow ℝ).symm
    exact (PiLp.volume_preserving_toLp (Fin 2)).comp h2
  have hpre : e ⁻¹' {x : E2 | x 1 = 0} = univ ×ˢ ({0} : Set ℝ) := by
    ext ⟨a, b⟩; simp [e]
  have hm : MeasurableSet {x : E2 | x 1 = 0} :=
    measurableSet_eq_fun (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
      measurable_const
  rw [← hmp.map_eq, Measure.map_apply e.measurable hm, hpre, Measure.prod_prod,
    measure_singleton, mul_zero]

private lemma measurableSet_lowerHalfPlane : MeasurableSet {x : E2 | x 1 < 0} :=
  (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const).measurableSet

private lemma preimage_reflectSecond_upperHalfPlane :
    reflectSecond ⁻¹' upperHalfPlane = {x : E2 | x 1 < 0} := by
  ext x; simp

/-- Decomposition of a whole-plane Bochner integral into upper and lower half-planes via
`reflectSecond`. -/
theorem integral_eq_add_upperHalfPlane {f : E2 → ℝ} (hf : Integrable f volume) :
    ∫ x : E2, f x =
      (∫ x in upperHalfPlane, f x) + ∫ x in upperHalfPlane, f (reflectSecond x) := by
  let L : Set E2 := {x | x 1 < 0}
  let Z : Set E2 := {x | x 1 = 0}
  have hdisj_UL : Disjoint upperHalfPlane L :=
    Set.disjoint_left.mpr fun x hx1 (hx2 : x 1 < 0) ↦ by
      linarith [mem_upperHalfPlane_iff.mp hx1]
  have hdisj_Z : Disjoint (upperHalfPlane ∪ L) Z := by
    refine Set.disjoint_left.mpr fun x hx (hz : x 1 = 0) ↦ ?_
    rcases hx with hx1 | (hx2 : x 1 < 0)
    · linarith [mem_upperHalfPlane_iff.mp hx1]
    · linarith
  have huniv : upperHalfPlane ∪ L ∪ Z = (univ : Set E2) := by
    ext x
    simp only [mem_union, mem_upperHalfPlane_iff, L, Z, Set.mem_ofPred_eq, mem_univ, iff_true]
    rcases lt_trichotomy 0 (x 1) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h.symm
    · exact Or.inl (Or.inr h)
  have hintU : IntegrableOn f upperHalfPlane volume := hf.integrableOn
  have hintL : IntegrableOn f L volume := hf.integrableOn
  have hintZ : IntegrableOn f Z volume := hf.integrableOn
  have hZ0 : ∫ x in Z, f x = 0 := setIntegral_measure_zero f volume_second_eq_zero
  calc ∫ x : E2, f x
      = ∫ x in univ, f x := setIntegral_univ.symm
    _ = ∫ x in (upperHalfPlane ∪ L) ∪ Z, f x := by rw [huniv]
    _ = (∫ x in upperHalfPlane ∪ L, f x) + ∫ x in Z, f x :=
        setIntegral_union hdisj_Z
          (measurableSet_eq_fun (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
            measurable_const) (hintU.union hintL) hintZ
    _ = (∫ x in upperHalfPlane, f x) + ∫ x in L, f x := by
        rw [hZ0, add_zero, setIntegral_union hdisj_UL measurableSet_lowerHalfPlane hintU hintL]
    _ = (∫ x in upperHalfPlane, f x) + ∫ x in upperHalfPlane, f (reflectSecond x) := by
        congr 1
        have h := measurePreserving_reflectSecond.setIntegral_preimage_emb
          reflectSecond.toHomeomorph.measurableEmbedding (fun x ↦ f (reflectSecond x))
          upperHalfPlane
        rw [preimage_reflectSecond_upperHalfPlane] at h
        simpa only [reflectSecond_reflectSecond] using h

/-- Integrability criterion via upper and reflected upper half-planes. -/
theorem integrable_iff_integrableOn_upperHalfPlane_and_reflect {f : E2 → ℝ} :
    Integrable f volume ↔
      IntegrableOn f upperHalfPlane volume ∧
      IntegrableOn (fun x ↦ f (reflectSecond x)) upperHalfPlane volume ∧
      AEStronglyMeasurable f (volume.restrict {x | x 1 = 0}) := by
  let L : Set E2 := {x | x 1 < 0}
  let Z : Set E2 := {x | x 1 = 0}
  have huniv : upperHalfPlane ∪ L ∪ Z = (univ : Set E2) := by
    ext x
    simp only [mem_union, mem_upperHalfPlane_iff, L, Z, Set.mem_ofPred_eq, mem_univ, iff_true]
    rcases lt_trichotomy 0 (x 1) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h.symm
    · exact Or.inl (Or.inr h)
  have href : IntegrableOn (fun x ↦ f (reflectSecond x)) upperHalfPlane volume ↔
      IntegrableOn f L volume := by
    have h := measurePreserving_reflectSecond.integrableOn_comp_preimage
      (f := fun x ↦ f (reflectSecond x))
      reflectSecond.toHomeomorph.measurableEmbedding (s := upperHalfPlane)
    rw [preimage_reflectSecond_upperHalfPlane] at h
    simpa only [Function.comp_def, reflectSecond_reflectSecond] using h.symm
  constructor
  · intro hf
    exact ⟨hf.integrableOn, href.mpr hf.integrableOn, hf.aestronglyMeasurable.restrict⟩
  · rintro ⟨hU, hR, _⟩
    have hZ : IntegrableOn f Z volume := by
      rw [IntegrableOn, Measure.restrict_eq_zero.mpr volume_second_eq_zero]
      exact integrable_zero_measure
    rw [← integrableOn_univ, ← huniv]
    exact (hU.union (href.mp hR)).union hZ

/-- `MemLp` transfer for `oddExtendSecond` from `upperHalfPlane` to `ℝ²`. -/
theorem memLp_oddExtendSecond {ω : E2 → ℝ} {p : ℝ≥0∞}
    (hω : MemLp ω p (volume.restrict upperHalfPlane)) :
    MemLp (oddExtendSecond ω) p volume := by
  let L : Set E2 := {x | x 1 < 0}
  let Z : Set E2 := {x | x 1 = 0}
  have hU_lp : MemLp (oddExtendSecond ω) p (volume.restrict upperHalfPlane) :=
    hω.ae_eq (ae_restrict_of_forall_mem measurableSet_upperHalfPlane
      fun x hx ↦ (oddExtendSecond_of_pos ω (mem_upperHalfPlane_iff.mp hx)).symm)
  have hR_lp : MemLp (fun x ↦ oddExtendSecond ω (reflectSecond x)) p
      (volume.restrict upperHalfPlane) := by
    refine hU_lp.neg.ae_eq (Eventually.of_forall fun x ↦ ?_)
    simp [oddExtendSecond_reflectSecond]
  have hL_lp : MemLp (oddExtendSecond ω) p (volume.restrict L) := by
    have hemb : MeasurableEmbedding reflectSecond :=
      reflectSecond.toHomeomorph.measurableEmbedding
    have hmap : Measure.map reflectSecond (volume.restrict L) =
        volume.restrict upperHalfPlane := by
      have h1 : L = reflectSecond ⁻¹' upperHalfPlane :=
        preimage_reflectSecond_upperHalfPlane.symm
      rw [h1, ← hemb.restrict_map, measurePreserving_reflectSecond.map_eq]
    rw [← hmap] at hR_lp
    have hcomp := (hemb.memLp_map_measure_iff).mp hR_lp
    exact hcomp.ae_eq (Eventually.of_forall fun x ↦ by simp)
  have huniv : volume = volume.restrict (upperHalfPlane ∪ L) := by
    have hdisj : Disjoint (upperHalfPlane ∪ L) Z := by
      refine Set.disjoint_left.mpr fun x hx (hz : x 1 = 0) ↦ ?_
      rcases hx with hx1 | (hx2 : x 1 < 0)
      · linarith [mem_upperHalfPlane_iff.mp hx1]
      · linarith
    have hu : (upperHalfPlane ∪ L) ∪ Z = univ := by
      ext x
      simp only [mem_union, mem_upperHalfPlane_iff, L, Z, Set.mem_ofPred_eq, mem_univ, iff_true]
      rcases lt_trichotomy 0 (x 1) with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h.symm
      · exact Or.inl (Or.inr h)
    have hZ0 : volume.restrict Z = 0 := Measure.restrict_eq_zero.mpr volume_second_eq_zero
    calc volume
        = volume.restrict univ := Measure.restrict_univ.symm
      _ = volume.restrict ((upperHalfPlane ∪ L) ∪ Z) := by rw [hu]
      _ = volume.restrict (upperHalfPlane ∪ L) + volume.restrict Z :=
          Measure.restrict_union hdisj
            (measurableSet_eq_fun (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
              measurable_const)
      _ = volume.restrict (upperHalfPlane ∪ L) := by rw [hZ0, add_zero]
  have hUL_lp : MemLp (oddExtendSecond ω) p (volume.restrict (upperHalfPlane ∪ L)) := by
    have hdisj : Disjoint upperHalfPlane L :=
      Set.disjoint_left.mpr fun x hx1 (hx2 : x 1 < 0) ↦ by
        linarith [mem_upperHalfPlane_iff.mp hx1]
    rw [Measure.restrict_union hdisj measurableSet_lowerHalfPlane]
    exact hU_lp.add_measure hL_lp
  rw [huniv]
  exact hUL_lp

/-! ### 2. Impulse, whole-plane Bessel stream/velocity, and factor-of-2 counterexample -/

/-- Half-plane fluid impulse `I_Π(ω) = ∫_{x ∈ Π} x₂ ω(x) dx`. -/
def impulseHalfPlane (ω : E2 → ℝ) : ℝ :=
  ∫ x in upperHalfPlane, x 1 * ω x

/-- Unapplied formula for `impulseHalfPlane`. -/
theorem impulseHalfPlane_def (ω : E2 → ℝ) :
    impulseHalfPlane ω = ∫ x in upperHalfPlane, x 1 * ω x := by rfl

/-- Whole-plane fluid impulse `I(q) = ∫_{ℝ²} x₂ q(x) dx`. -/
def impulseWhole (q : E2 → ℝ) : ℝ :=
  ∫ x : E2, x 1 * q x

/-- Unapplied formula for `impulseWhole`. -/
theorem impulseWhole_def (q : E2 → ℝ) :
    impulseWhole q = ∫ x : E2, x 1 * q x := by rfl

/-- Under `oddExtendSecond`, `x ↦ x₂ * oddExtendSecond ω x` is integrable on `ℝ²` when
`x ↦ x₂ * ω x` is integrable on `upperHalfPlane`, and the whole-plane impulse equals twice the
half-plane impulse: `impulseWhole (oddExtendSecond ω) = 2 * impulseHalfPlane ω`. -/
theorem impulseWhole_oddExtendSecond {ω : E2 → ℝ}
    (hω : IntegrableOn (fun x ↦ x 1 * ω x) upperHalfPlane volume) :
    Integrable (fun x : E2 ↦ x 1 * oddExtendSecond ω x) volume ∧
      impulseWhole (oddExtendSecond ω) = 2 * impulseHalfPlane ω := by
  have hU : IntegrableOn (fun x : E2 ↦ x 1 * oddExtendSecond ω x) upperHalfPlane volume :=
    hω.congr_fun (fun x hx ↦ by
      dsimp only
      rw [oddExtendSecond_of_pos ω (mem_upperHalfPlane_iff.mp hx)])
      measurableSet_upperHalfPlane
  have hR : IntegrableOn (fun x : E2 ↦ (reflectSecond x) 1 *
      oddExtendSecond ω (reflectSecond x)) upperHalfPlane volume := by
    refine hω.congr_fun (fun x hx ↦ ?_) measurableSet_upperHalfPlane
    dsimp only
    rw [oddExtendSecond_reflectSecond, oddExtendSecond_of_pos ω (mem_upperHalfPlane_iff.mp hx),
      reflectSecond_apply_one]
    ring
  have hZ : AEStronglyMeasurable (fun x : E2 ↦ x 1 * oddExtendSecond ω x)
      (volume.restrict {x | x 1 = 0}) := by
    rw [Measure.restrict_eq_zero.mpr volume_second_eq_zero]
    exact aestronglyMeasurable_zero_measure _
  have hint : Integrable (fun x : E2 ↦ x 1 * oddExtendSecond ω x) volume :=
    integrable_iff_integrableOn_upperHalfPlane_and_reflect.mpr ⟨hU, hR, hZ⟩
  refine ⟨hint, ?_⟩
  rw [impulseWhole_def, integral_eq_add_upperHalfPlane hint, impulseHalfPlane_def]
  have h1 : (∫ x in upperHalfPlane, x 1 * oddExtendSecond ω x) =
      ∫ x in upperHalfPlane, x 1 * ω x :=
    setIntegral_congr_fun measurableSet_upperHalfPlane fun x hx ↦ by
      dsimp only
      rw [oddExtendSecond_of_pos ω (mem_upperHalfPlane_iff.mp hx)]
  have h2 : (∫ x in upperHalfPlane, (reflectSecond x) 1 * oddExtendSecond ω (reflectSecond x)) =
      ∫ x in upperHalfPlane, x 1 * ω x :=
    setIntegral_congr_fun measurableSet_upperHalfPlane fun x hx ↦ by
      dsimp only
      rw [oddExtendSecond_reflectSecond, oddExtendSecond_of_pos ω (mem_upperHalfPlane_iff.mp hx),
        reflectSecond_apply_one]
      ring
  rw [h1, h2, two_mul]

/-- Whole-plane Bessel stream function `ψ(x) = ((-\Delta + I)⁻¹ q)(x) = ∫_{ℝ²} G(x - y) q(y) dy`. -/
def besselStreamWhole (q : E2 → ℝ) (x : E2) : ℝ :=
  ∫ y : E2, besselFundamental2D (x - y) * q y

/-- Unapplied formula for `besselStreamWhole`. -/
theorem besselStreamWhole_def (q : E2 → ℝ) :
    besselStreamWhole q = fun x ↦ ∫ y : E2, besselFundamental2D (x - y) * q y := by rfl

@[simp, grind =]
theorem besselStreamWhole_apply (q : E2 → ℝ) (x : E2) :
    besselStreamWhole q x = ∫ y : E2, besselFundamental2D (x - y) * q y := by rfl

/-- On `ℝ²`, `besselStreamWhole (oddExtendSecond ω)` equals `PDE.besselPotentialHalfPlane ω` for
every `ω ∈ L²(Π)`. -/
theorem besselStreamWhole_oddExtendSecond_eq {ω : E2 → ℝ}
    (hω2 : MemLp ω 2 (volume.restrict upperHalfPlane)) (x : E2) :
    besselStreamWhole (oddExtendSecond ω) x = besselPotentialHalfPlane ω x := by
  have hq2 : MemLp (oddExtendSecond ω) 2 volume :=
    memLp_oddExtendSecond hω2
  have hG2 : MemLp (fun y : E2 ↦ besselFundamental2D (x - y)) 2 volume := by
    have hcomp : (fun y : E2 ↦ besselFundamental2D (x - y)) =
        fun y : E2 ↦ besselFundamental2D (y - x) := by
      ext y; exact besselFundamental2D_sub_comm x y
    rw [hcomp]
    exact memLp_besselFundamental2D_two.comp_measurePreserving
      (measurePreserving_sub_right volume x)
  have hint : Integrable (fun y : E2 ↦ besselFundamental2D (x - y) * oddExtendSecond ω y)
      volume := hG2.integrable_mul hq2
  rw [besselStreamWhole_apply, integral_eq_add_upperHalfPlane hint, besselPotentialHalfPlane_def]
  have h1 : (∫ y in upperHalfPlane, besselFundamental2D (x - y) * oddExtendSecond ω y) =
      ∫ y in upperHalfPlane, besselFundamental2D (x - y) * ω y :=
    setIntegral_congr_fun measurableSet_upperHalfPlane fun y hy ↦ by
      rw [oddExtendSecond_of_pos ω (mem_upperHalfPlane_iff.mp hy)]
  have h2 : (∫ y in upperHalfPlane,
        besselFundamental2D (x - reflectSecond y) * oddExtendSecond ω (reflectSecond y)) =
      ∫ y in upperHalfPlane, -(besselFundamental2D (reflectSecond x - y) * ω y) :=
    setIntegral_congr_fun measurableSet_upperHalfPlane fun y hy ↦ by
      rw [oddExtendSecond_reflectSecond, oddExtendSecond_of_pos ω (mem_upperHalfPlane_iff.mp hy)]
      have hnorm : ‖x - reflectSecond y‖ = ‖reflectSecond x - y‖ := by
        calc ‖x - reflectSecond y‖
            = ‖reflectSecond (x - reflectSecond y)‖ := (norm_reflectSecond _).symm
          _ = ‖reflectSecond x - y‖ := by rw [map_sub, reflectSecond_reflectSecond]
      rw [besselFundamental2D_eq_of_norm_eq hnorm, mul_neg]
  have hintU1 : IntegrableOn (fun y : E2 ↦ besselFundamental2D (x - y) * ω y)
      upperHalfPlane volume :=
    hint.integrableOn.congr_fun (fun y hy ↦ by
      dsimp only
      rw [oddExtendSecond_of_pos ω (mem_upperHalfPlane_iff.mp hy)]) measurableSet_upperHalfPlane
  have hintU2 : IntegrableOn (fun y : E2 ↦ besselFundamental2D (reflectSecond x - y) * ω y)
      upperHalfPlane volume := by
    have hintR : Integrable (fun y : E2 ↦
        besselFundamental2D (reflectSecond x - y) * oddExtendSecond ω y) volume := by
      have hG2' : MemLp (fun y : E2 ↦ besselFundamental2D (reflectSecond x - y)) 2 volume := by
        have hcomp : (fun y : E2 ↦ besselFundamental2D (reflectSecond x - y)) =
            fun y : E2 ↦ besselFundamental2D (y - reflectSecond x) := by
          ext y; exact besselFundamental2D_sub_comm (reflectSecond x) y
        rw [hcomp]
        exact memLp_besselFundamental2D_two.comp_measurePreserving
          (measurePreserving_sub_right volume (reflectSecond x))
      exact hG2'.integrable_mul hq2
    exact hintR.integrableOn.congr_fun
      (fun y hy ↦ by
        dsimp only
        rw [oddExtendSecond_of_pos ω (mem_upperHalfPlane_iff.mp hy)])
      measurableSet_upperHalfPlane
  rw [h1, h2, integral_neg, ← sub_eq_add_neg, ← integral_sub hintU1 hintU2]
  refine setIntegral_congr_fun measurableSet_upperHalfPlane fun y _ ↦ ?_
  rw [besselGreenHalfPlane_def, sub_mul]

/-- Whole-plane fluid kinetic energy `E_{ℝ²}(q) = (1 / 4) ∫_{ℝ²} q(x) (G * q)(x) dx`, normalized so
that `kineticEnergyWhole (oddExtendSecond ω) = PDE.besselKineticEnergy ω`. -/
def kineticEnergyWhole (q : E2 → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∫ x : E2, q x * besselStreamWhole q x

/-- Unapplied formula for `kineticEnergyWhole`. -/
theorem kineticEnergyWhole_def (q : E2 → ℝ) :
    kineticEnergyWhole q = (1 / 4 : ℝ) * ∫ x : E2, q x * besselStreamWhole q x := by rfl

/-- Agreement of `kineticEnergyWhole (oddExtendSecond ω)` with `PDE.besselKineticEnergy ω` for
`ω ∈ L¹(Π) ∩ L²(Π)`. -/
theorem kineticEnergyWhole_oddExtendSecond {ω : E2 → ℝ}
    (hω1 : MemLp ω 1 (volume.restrict upperHalfPlane))
    (hω2 : MemLp ω 2 (volume.restrict upperHalfPlane)) :
    kineticEnergyWhole (oddExtendSecond ω) = besselKineticEnergy ω := by
  have hstream : ∀ x : E2,
      besselStreamWhole (oddExtendSecond ω) x = besselPotentialHalfPlane ω x :=
    besselStreamWhole_oddExtendSecond_eq hω2
  have hpot_odd : ∀ x : E2,
      besselPotentialHalfPlane ω (reflectSecond x) = -besselPotentialHalfPlane ω x := fun x ↦ by
    rw [besselPotentialHalfPlane_def, besselPotentialHalfPlane_def, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_upperHalfPlane fun y _ ↦ ?_
    rw [besselGreenHalfPlane_def, besselGreenHalfPlane_def, reflectSecond_reflectSecond]
    ring
  have hU_int : IntegrableOn (fun x : E2 ↦ ω x * besselPotentialHalfPlane ω x)
      upperHalfPlane volume :=
    integrableOn_mul_besselPotentialHalfPlane hω1 hω1 hω2
  have hint : Integrable (fun x : E2 ↦
      oddExtendSecond ω x * besselStreamWhole (oddExtendSecond ω) x) volume := by
    refine integrable_iff_integrableOn_upperHalfPlane_and_reflect.mpr ⟨?_, ?_, ?_⟩
    · exact hU_int.congr_fun (fun x hx ↦ by
        dsimp only
        rw [oddExtendSecond_of_pos ω (mem_upperHalfPlane_iff.mp hx), hstream x])
        measurableSet_upperHalfPlane
    · exact hU_int.congr_fun (fun x hx ↦ by
        dsimp only
        rw [oddExtendSecond_reflectSecond, oddExtendSecond_of_pos ω (mem_upperHalfPlane_iff.mp hx),
          hstream (reflectSecond x), hpot_odd x]
        ring) measurableSet_upperHalfPlane
    · rw [Measure.restrict_eq_zero.mpr volume_second_eq_zero]
      exact aestronglyMeasurable_zero_measure _
  rw [kineticEnergyWhole_def, integral_eq_add_upperHalfPlane hint, besselKineticEnergy_def]
  have h1 : (∫ x in upperHalfPlane,
        oddExtendSecond ω x * besselStreamWhole (oddExtendSecond ω) x) =
      ∫ x in upperHalfPlane, ω x * besselPotentialHalfPlane ω x :=
    setIntegral_congr_fun measurableSet_upperHalfPlane fun x hx ↦ by
      rw [oddExtendSecond_of_pos ω (mem_upperHalfPlane_iff.mp hx), hstream x]
  have h2 : (∫ x in upperHalfPlane, oddExtendSecond ω (reflectSecond x) *
        besselStreamWhole (oddExtendSecond ω) (reflectSecond x)) =
      ∫ x in upperHalfPlane, ω x * besselPotentialHalfPlane ω x :=
    setIntegral_congr_fun measurableSet_upperHalfPlane fun x hx ↦ by
      rw [oddExtendSecond_reflectSecond, oddExtendSecond_of_pos ω (mem_upperHalfPlane_iff.mp hx),
        hstream (reflectSecond x), hpot_odd x]
      ring
  rw [h1, h2]
  ring

/-- Biot–Savart / screened-Poisson velocity kernel
`K_v(z) = ∇^⊥ G(z) = (K₁(‖z‖) / (2π ‖z‖)) (-z₂, z₁)` (with `K_v(0) = 0`) for the planar QGSW
velocity `v = ∇^⊥ (-Δ + I)⁻¹ q`. -/
def qgswVelocityKernel (z : E2) : E2 :=
  if z = 0 then 0 else (Real.besselK 1 ‖z‖ / (2 * π * ‖z‖)) • !₂[-z 1, z 0]

/-- Unapplied formula for `qgswVelocityKernel`. -/
theorem qgswVelocityKernel_def :
    qgswVelocityKernel = fun z : E2 ↦
      if z = 0 then 0 else (Real.besselK 1 ‖z‖ / (2 * π * ‖z‖)) • (!₂[-z 1, z 0] : E2) := by rfl

theorem qgswVelocityKernel_apply (z : E2) :
    qgswVelocityKernel z =
      if z = 0 then 0 else (Real.besselK 1 ‖z‖ / (2 * π * ‖z‖)) • !₂[-z 1, z 0] := by rfl

@[simp, grind =]
theorem qgswVelocityKernel_zero : qgswVelocityKernel 0 = 0 := by
  simp [qgswVelocityKernel_apply]

/-- QGSW velocity field `v(x) = ∫_{ℝ²} q(y) K_v(x - y) dy` associated to potential vorticity `q`. -/
def qgswVelocity (q : E2 → ℝ) (x : E2) : E2 :=
  ∫ y : E2, q y • qgswVelocityKernel (x - y)

/-- Unapplied formula for `qgswVelocity`. -/
theorem qgswVelocity_def (q : E2 → ℝ) :
    qgswVelocity q = fun x ↦ ∫ y : E2, q y • qgswVelocityKernel (x - y) := by rfl

@[simp, grind =]
theorem qgswVelocity_apply (q : E2 → ℝ) (x : E2) :
    qgswVelocity q x = ∫ y : E2, q y • qgswVelocityKernel (x - y) := by rfl

/-! ### 3. Definition 1.1 (`Lᵖ`-regular solutions of the QGSW equations) -/

/-- `ζ : ℝ → ℝ² → ℝ` is an **`Lᵖ`-regular solution** of the planar QGSW equations on
`[0, ∞) × ℝ²` with initial data `ζ₀ : ℝ² → ℝ` if:
1. `1 ≤ p`, `(t, x) ↦ ζ t x` is a.e. strongly measurable on `[0, ∞) × ℝ²`, and `ζ 0 =ᵐ ζ₀`;
2. `ζ ∈ L^∞_{loc}([0, ∞); L¹(ℝ²)) ∩ L^∞_{loc}([0, ∞); Lᵖ(ℝ²))`;
3. `ζ` satisfies `∂_t ζ + v · ∇ ζ = 0` (`v = qgswVelocity (ζ t)`) with initial data `ζ₀` in the
   sense of distributions on `[0, ∞) × ℝ²`;
4. `kineticEnergyWhole (ζ t)`, `impulseWhole (ζ t)` (when `x₂ ζ₀ ∈ L¹(ℝ²)`), and
   `‖ζ(t)‖_{Lˢ(ℝ²)}` for all `s ∈ [1, p]` are constant for `t ∈ [0, ∞)`;
5. if `ζ₀` is a.e. nonnegative on `Π` and odd-symmetric in `x₂`, then `ζ(t)` is also a.e.
   nonnegative on `Π` and odd-symmetric in `x₂` for all `t ∈ [0, ∞)`. -/
def IsLpRegularSolution (p : ℝ) (ζ₀ : E2 → ℝ) (ζ : ℝ → E2 → ℝ) : Prop :=
  1 ≤ p ∧
  AEStronglyMeasurable (Function.uncurry ζ) ((volume.restrict (Ici (0 : ℝ))).prod volume) ∧
  (ζ 0 =ᵐ[volume] ζ₀) ∧
  (∀ t ≥ 0, MemLp (ζ t) 1 volume ∧ MemLp (ζ t) (ENNReal.ofReal p) volume) ∧
  (∀ T ≥ 0, ∃ M : ℝ≥0∞, M ≠ (∞ : ℝ≥0∞) ∧ ∀ t ∈ Icc 0 T,
    eLpNorm (ζ t) 1 volume ≤ M ∧ eLpNorm (ζ t) (ENNReal.ofReal p) volume ≤ M) ∧
  (∀ φ : ℝ × E2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    (∫ t in Ici (0 : ℝ), ∫ x : E2,
      ζ t x * (deriv (fun s : ℝ ↦ φ (s, x)) t +
        fderiv ℝ (fun y : E2 ↦ φ (t, y)) x (qgswVelocity (ζ t) x))) +
      (∫ x : E2, ζ₀ x * φ (0, x)) = 0) ∧
  (∀ t ≥ 0, kineticEnergyWhole (ζ t) = kineticEnergyWhole ζ₀) ∧
  (Integrable (fun x : E2 ↦ x 1 * ζ₀ x) volume →
    ∀ t ≥ 0, Integrable (fun x : E2 ↦ x 1 * ζ t x) volume ∧
      impulseWhole (ζ t) = impulseWhole ζ₀) ∧
  (∀ s ∈ Icc 1 p, ∀ t ≥ 0,
    eLpNorm (ζ t) (ENNReal.ofReal s) volume = eLpNorm ζ₀ (ENNReal.ofReal s) volume) ∧
  (((∀ᵐ x ∂volume.restrict upperHalfPlane, 0 ≤ ζ₀ x) ∧
      (∀ᵐ x ∂volume, ζ₀ (reflectSecond x) = -ζ₀ x)) →
    ∀ t ≥ 0, (∀ᵐ x ∂volume.restrict upperHalfPlane, 0 ≤ ζ t x) ∧
      (∀ᵐ x ∂volume, ζ t (reflectSecond x) = -ζ t x))

/-- Unfolding equivalence for `IsLpRegularSolution`. -/
theorem isLpRegularSolution_iff {p : ℝ} {ζ₀ : E2 → ℝ} {ζ : ℝ → E2 → ℝ} :
    IsLpRegularSolution p ζ₀ ζ ↔
      1 ≤ p ∧
      AEStronglyMeasurable (Function.uncurry ζ) ((volume.restrict (Ici (0 : ℝ))).prod volume) ∧
      (ζ 0 =ᵐ[volume] ζ₀) ∧
      (∀ t ≥ 0, MemLp (ζ t) 1 volume ∧ MemLp (ζ t) (ENNReal.ofReal p) volume) ∧
      (∀ T ≥ 0, ∃ M : ℝ≥0∞, M ≠ (∞ : ℝ≥0∞) ∧ ∀ t ∈ Icc 0 T,
        eLpNorm (ζ t) 1 volume ≤ M ∧ eLpNorm (ζ t) (ENNReal.ofReal p) volume ≤ M) ∧
      (∀ φ : ℝ × E2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∫ t in Ici (0 : ℝ), ∫ x : E2,
          ζ t x * (deriv (fun s : ℝ ↦ φ (s, x)) t +
            fderiv ℝ (fun y : E2 ↦ φ (t, y)) x (qgswVelocity (ζ t) x))) +
          (∫ x : E2, ζ₀ x * φ (0, x)) = 0) ∧
      (∀ t ≥ 0, kineticEnergyWhole (ζ t) = kineticEnergyWhole ζ₀) ∧
      (Integrable (fun x : E2 ↦ x 1 * ζ₀ x) volume →
        ∀ t ≥ 0, Integrable (fun x : E2 ↦ x 1 * ζ t x) volume ∧
          impulseWhole (ζ t) = impulseWhole ζ₀) ∧
      (∀ s ∈ Icc 1 p, ∀ t ≥ 0,
        eLpNorm (ζ t) (ENNReal.ofReal s) volume = eLpNorm ζ₀ (ENNReal.ofReal s) volume) ∧
      (((∀ᵐ x ∂volume.restrict upperHalfPlane, 0 ≤ ζ₀ x) ∧
          (∀ᵐ x ∂volume, ζ₀ (reflectSecond x) = -ζ₀ x)) →
        ∀ t ≥ 0, (∀ᵐ x ∂volume.restrict upperHalfPlane, 0 ≤ ζ t x) ∧
          (∀ᵐ x ∂volume, ζ t (reflectSecond x) = -ζ t x)) := by rfl

/-! ### 4. Variational problem on `Π`, threshold `ν₀`, and orbital distances -/

/-- Space of admissible half-plane vorticities `𝒜_{μ,ν}` consisting of a.e. nonnegative functions
`ω ∈ L¹(Π) ∩ L²(Π)` with integrable vertical-impulse density `x ↦ x₂ ω(x)`, half-plane impulse
`impulseHalfPlane ω = μ`, and half-plane mass `∫_Π ω ≤ ν`. -/
def admissibleSet (μ ν : ℝ) : Set (E2 → ℝ) :=
  {ω | MemLp ω 2 (volume.restrict upperHalfPlane) ∧
    MemLp ω 1 (volume.restrict upperHalfPlane) ∧
    IntegrableOn (fun x ↦ x 1 * ω x) upperHalfPlane volume ∧
    (∀ᵐ x ∂volume.restrict upperHalfPlane, 0 ≤ ω x) ∧
    impulseHalfPlane ω = μ ∧
    (∫ x in upperHalfPlane, ω x) ≤ ν}

/-- Unapplied formula for `admissibleSet`. -/
theorem admissibleSet_def (μ ν : ℝ) :
    admissibleSet μ ν =
      {ω | MemLp ω 2 (volume.restrict upperHalfPlane) ∧
        MemLp ω 1 (volume.restrict upperHalfPlane) ∧
        IntegrableOn (fun x ↦ x 1 * ω x) upperHalfPlane volume ∧
        (∀ᵐ x ∂volume.restrict upperHalfPlane, 0 ≤ ω x) ∧
        impulseHalfPlane ω = μ ∧
        (∫ x in upperHalfPlane, ω x) ≤ ν} := by rfl

@[simp, grind =]
theorem mem_admissibleSet_iff {μ ν : ℝ} {ω : E2 → ℝ} :
    ω ∈ admissibleSet μ ν ↔
      MemLp ω 2 (volume.restrict upperHalfPlane) ∧
      MemLp ω 1 (volume.restrict upperHalfPlane) ∧
      IntegrableOn (fun x ↦ x 1 * ω x) upperHalfPlane volume ∧
      (∀ᵐ x ∂volume.restrict upperHalfPlane, 0 ≤ ω x) ∧
      impulseHalfPlane ω = μ ∧
      (∫ x in upperHalfPlane, ω x) ≤ ν := by rfl

/-- Whole-plane vs. half-plane impulse normalization discrepancy: for `1 < lam` and `0 < μ`,
setting `I_whole = impulseWhole (oddExtendSecond (lambVorticity lam 1))` and
`W_whole = μ / I_whole` yields `impulseHalfPlane (lambVorticity lam W_whole) = μ / 2`, so
`lambVorticity lam W_whole ∉ admissibleSet μ ν`. -/
theorem wholePlaneImpulse_lambVorticity_discrepancy {lam μ : ℝ} (hlam : 1 < lam) (hμ : 0 < μ)
    (ν : ℝ) :
    let I_whole := impulseWhole (oddExtendSecond (lambVorticity lam 1))
    let W_whole := μ / I_whole
    impulseHalfPlane (lambVorticity lam W_whole) = μ / 2 ∧
      lambVorticity lam W_whole ∉ admissibleSet μ ν := by
  intro I_whole W_whole
  have hI_pos : 0 < impulseHalfPlane (lambVorticity lam 1) := by
    rw [impulseHalfPlane_def, upperHalfPlane_def]
    exact setIntegral_impulse_lambVorticity_pos hlam zero_lt_one
  have hint : IntegrableOn (fun x : E2 ↦ x 1 * lambVorticity lam 1 x) upperHalfPlane volume := by
    rw [upperHalfPlane_def]
    exact integrableOn_impulse_lambVorticity hlam zero_lt_one
  have hwhole : I_whole = 2 * impulseHalfPlane (lambVorticity lam 1) :=
    (impulseWhole_oddExtendSecond hint).2
  have hW_pos : 0 < W_whole := by
    dsimp only [W_whole]; rw [hwhole]; positivity
  have himp : impulseHalfPlane (lambVorticity lam W_whole) = μ / 2 := by
    rw [impulseHalfPlane_def]
    have hscale : (∫ x in upperHalfPlane, x 1 * lambVorticity lam W_whole x) =
        W_whole * impulseHalfPlane (lambVorticity lam 1) := by
      rw [impulseHalfPlane_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_upperHalfPlane fun x _ ↦ ?_
      rw [lambVorticity_eq_mul_one lam hW_pos.le x]
      ring
    rw [hscale]
    dsimp only [W_whole]
    rw [hwhole]
    field_simp [hI_pos.ne']
  refine ⟨himp, fun hmem ↦ ?_⟩
  rw [mem_admissibleSet_iff] at hmem
  linarith [hmem.2.2.2.2.1]

/-- Penalized QGSW variational energy functional
`ℰ_λ(ω) = E(ω) - (1 / (2λ)) ∫_Π ω(x)² dx` on the upper half-plane `Π`. -/
def qgswEnergy (lam : ℝ) (ω : E2 → ℝ) : ℝ :=
  besselKineticEnergy ω - (1 / (2 * lam)) * ∫ x in upperHalfPlane, (ω x) ^ 2

/-- Unapplied formula for `qgswEnergy`. -/
theorem qgswEnergy_def (lam : ℝ) :
    qgswEnergy lam = fun ω : E2 → ℝ ↦
      besselKineticEnergy ω - (1 / (2 * lam)) * ∫ x in upperHalfPlane, (ω x) ^ 2 := by rfl

@[simp, grind =]
theorem qgswEnergy_apply (lam : ℝ) (ω : E2 → ℝ) :
    qgswEnergy lam ω =
      besselKineticEnergy ω - (1 / (2 * lam)) * ∫ x in upperHalfPlane, (ω x) ^ 2 := by rfl

/-- Variational supremum energy `S_{μ,ν,λ} = sup_{ω ∈ 𝒜_{μ,ν}} ℰ_λ(ω)` over `admissibleSet μ ν`. -/
def supEnergy (μ ν lam : ℝ) : ℝ :=
  sSup (qgswEnergy lam '' admissibleSet μ ν)

/-- Unapplied formula for `supEnergy`. -/
theorem supEnergy_def (μ ν lam : ℝ) :
    supEnergy μ ν lam = sSup (qgswEnergy lam '' admissibleSet μ ν) := by rfl

/-- Set of variational maximizers `Σ_{μ,ν,λ} = {ω ∈ 𝒜_{μ,ν} | ℰ_λ(ω) = S_{μ,ν,λ}}`. -/
def maximizerSet (μ ν lam : ℝ) : Set (E2 → ℝ) :=
  {ω ∈ admissibleSet μ ν | qgswEnergy lam ω = supEnergy μ ν lam}

/-- Unapplied formula for `maximizerSet`. -/
theorem maximizerSet_def (μ ν lam : ℝ) :
    maximizerSet μ ν lam = {ω ∈ admissibleSet μ ν | qgswEnergy lam ω = supEnergy μ ν lam} := by rfl

@[simp, grind =]
theorem mem_maximizerSet_iff {μ ν lam : ℝ} {ω : E2 → ℝ} :
    ω ∈ maximizerSet μ ν lam ↔ ω ∈ admissibleSet μ ν ∧ qgswEnergy lam ω = supEnergy μ ν lam := by
  rfl

/-- Canonical `L²(Π)` equivalence-class formulation of `𝒜_{μ,ν}` inside
`Lp ℝ 2 (volume.restrict upperHalfPlane)`. -/
def admissibleSetLp (μ ν : ℝ) : Set (Lp ℝ 2 (volume.restrict upperHalfPlane)) :=
  {u | (u : E2 → ℝ) ∈ admissibleSet μ ν}

/-- Unapplied formula for `admissibleSetLp`. -/
theorem admissibleSetLp_def (μ ν : ℝ) :
    admissibleSetLp μ ν =
      {u : Lp ℝ 2 (volume.restrict upperHalfPlane) | (u : E2 → ℝ) ∈ admissibleSet μ ν} := by rfl

@[simp, grind =]
theorem mem_admissibleSetLp_iff {μ ν : ℝ} {u : Lp ℝ 2 (volume.restrict upperHalfPlane)} :
    u ∈ admissibleSetLp μ ν ↔ (u : E2 → ℝ) ∈ admissibleSet μ ν := by rfl

/-- Canonical `L²(Π)` equivalence-class formulation of `Σ_{μ,ν,λ}` inside
`Lp ℝ 2 (volume.restrict upperHalfPlane)`. -/
def maximizerSetLp (μ ν lam : ℝ) : Set (Lp ℝ 2 (volume.restrict upperHalfPlane)) :=
  {u | (u : E2 → ℝ) ∈ maximizerSet μ ν lam}

/-- Unapplied formula for `maximizerSetLp`. -/
theorem maximizerSetLp_def (μ ν lam : ℝ) :
    maximizerSetLp μ ν lam =
      {u : Lp ℝ 2 (volume.restrict upperHalfPlane) | (u : E2 → ℝ) ∈ maximizerSet μ ν lam} := by rfl

@[simp, grind =]
theorem mem_maximizerSetLp_iff {μ ν lam : ℝ} {u : Lp ℝ 2 (volume.restrict upperHalfPlane)} :
    u ∈ maximizerSetLp μ ν lam ↔ (u : E2 → ℝ) ∈ maximizerSet μ ν lam := by rfl

/-- Horizontal translation `(x ↦ x + c • horizUnit)` preserves `volume.restrict upperHalfPlane`. -/
theorem measurePreserving_add_horizUnit_upperHalfPlane (c : ℝ) :
    MeasurePreserving (fun x : E2 ↦ x + c • horizUnit)
      (volume.restrict upperHalfPlane) (volume.restrict upperHalfPlane) := by
  have hm : Measurable (fun x : E2 ↦ x + c • horizUnit) :=
    continuous_id.add continuous_const |>.measurable
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.restrict_apply hs,
    Measure.restrict_apply (hm hs)]
  have hpre : ((fun x : E2 ↦ x + c • horizUnit) ⁻¹' s) ∩ upperHalfPlane =
      (fun x : E2 ↦ x + c • horizUnit) ⁻¹' (s ∩ upperHalfPlane) := by
    ext x; simp
  rw [hpre, ← Measure.map_apply hm (hs.inter measurableSet_upperHalfPlane),
    (measurePreserving_add_right volume (c • horizUnit)).map_eq]

/-- Canonical `L²(Π)` element associated to the horizontally shifted Lamb dipole
`x ↦ lambVorticity lam W (x + c • horizUnit)`. -/
def lambVorticityLp {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W) (c : ℝ) :
    Lp ℝ 2 (volume.restrict upperHalfPlane) :=
  MemLp.toLp (horizTranslate c (lambVorticity lam W)) (by
    have h2 : MemLp (lambVorticity lam W) 2 (volume.restrict upperHalfPlane) := by
      rw [upperHalfPlane_def]
      exact memLp_two_lambVorticity hlam hW
    exact h2.comp_measurePreserving (measurePreserving_add_horizUnit_upperHalfPlane c))

/-- Almost-everywhere representative identity for `lambVorticityLp` on `upperHalfPlane`. -/
theorem coeFn_lambVorticityLp {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W) (c : ℝ) :
    (lambVorticityLp hlam hW c : E2 → ℝ) =ᵐ[volume.restrict upperHalfPlane]
      horizTranslate c (lambVorticity lam W) :=
  MemLp.coeFn_toLp _

/-- Explicit mass-constraint threshold `ν₀(λ, μ) > μ ϱ(λ)` above which every maximizer in
`maximizerSet μ ν lam` has strict mass slack `(∫_Π ω) < ν` and vanishing mass Lagrange multiplier,
defined from `lambVarRho` and the thin-strip `L¹` constant of `besselFundamental2D`. -/
def thresholdNu (lam μ : ℝ) : ℝ :=
  max (μ * lambVarRho lam + 1)
    (8 * lam * μ * exists_const_setIntegral_besselFundamental2D_strip_le.choose)

/-- Unapplied formula for `thresholdNu`. -/
theorem thresholdNu_def (lam μ : ℝ) :
    thresholdNu lam μ =
      max (μ * lambVarRho lam + 1)
        (8 * lam * μ * exists_const_setIntegral_besselFundamental2D_strip_le.choose) := by rfl

/-- `thresholdNu lam μ` strictly exceeds `μ * lambVarRho lam`. -/
theorem mul_lambVarRho_lt_thresholdNu (lam μ : ℝ) :
    μ * lambVarRho lam < thresholdNu lam μ := by
  rw [thresholdNu_def]
  linarith [le_max_left (μ * lambVarRho lam + 1)
    (8 * lam * μ * exists_const_setIntegral_besselFundamental2D_strip_le.choose)]

/-- For `1 < λ` and `0 < μ`, `0 < thresholdNu lam μ`. -/
theorem thresholdNu_pos {lam μ : ℝ} (hlam : 1 < lam) (hμ : 0 < μ) :
    0 < thresholdNu lam μ := by
  have hpos : 0 < μ * lambVarRho lam := mul_pos hμ (lambVarRho_pos hlam)
  exact hpos.trans (mul_lambVarRho_lt_thresholdNu lam μ)

/-- Combined `L¹(Π) ∩ L²(Π) + x₂ L¹(Π)` perturbation norm
`‖f‖_{L¹(Π)} + ‖f‖_{L²(Π)} + ‖x₂ f‖_{L¹(Π)}` on the upper half-plane `Π`. -/
def orbitalNorm (f : E2 → ℝ) : ℝ :=
  (eLpNorm f 1 (volume.restrict upperHalfPlane)).toReal +
    (eLpNorm f 2 (volume.restrict upperHalfPlane)).toReal +
    (eLpNorm (fun x ↦ x 1 * f x) 1 (volume.restrict upperHalfPlane)).toReal

/-- Unapplied formula for `orbitalNorm`. -/
theorem orbitalNorm_def (f : E2 → ℝ) :
    orbitalNorm f =
      (eLpNorm f 1 (volume.restrict upperHalfPlane)).toReal +
        (eLpNorm f 2 (volume.restrict upperHalfPlane)).toReal +
        (eLpNorm (fun x ↦ x 1 * f x) 1 (volume.restrict upperHalfPlane)).toReal := by rfl

theorem orbitalNorm_nonneg (f : E2 → ℝ) : 0 ≤ orbitalNorm f := by
  rw [orbitalNorm_def]
  positivity

/-- Orbital distance `inf_{ω ∈ Σ_{μ,ν,λ}} orbitalNorm (f - ω)` from `f` to the variational
maximizer set `maximizerSet μ ν lam`. -/
def orbitalDistMaximizers (μ ν lam : ℝ) (f : E2 → ℝ) : ℝ :=
  sInf ((fun ω ↦ orbitalNorm (f - ω)) '' maximizerSet μ ν lam)

/-- Unapplied formula for `orbitalDistMaximizers`. -/
theorem orbitalDistMaximizers_def (μ ν lam : ℝ) (f : E2 → ℝ) :
    orbitalDistMaximizers μ ν lam f =
      sInf ((fun ω ↦ orbitalNorm (f - ω)) '' maximizerSet μ ν lam) := by rfl

/-- Orbital distance `inf_{c ∈ ℝ} orbitalNorm (f - ω_L^{λ,W}(· + c e₁))` from `f` to the
horizontal-translation orbit of the QGSW Lamb dipole `lambVorticity lam W`. -/
def orbitalDistDipole (lam W : ℝ) (f : E2 → ℝ) : ℝ :=
  sInf (Set.range fun c : ℝ ↦ orbitalNorm (f - horizTranslate c (lambVorticity lam W)))

/-- Unapplied formula for `orbitalDistDipole`. -/
theorem orbitalDistDipole_def (lam W : ℝ) (f : E2 → ℝ) :
    orbitalDistDipole lam W f =
      sInf (Set.range fun c : ℝ ↦ orbitalNorm (f - horizTranslate c (lambVorticity lam W))) := by
  rfl

end Papers.arxiv_2206_02174

end
