module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Doust, Michael Leinert, Alan Stoneham,
   "The Banach algebras $AC(\sigma)$ and $BV(\sigma)$", arXiv:2206.00986,
   https://arxiv.org/abs/2206.00986, DOI: https://doi.org/10.1007/s00025-022-01788-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Papers.arxiv_2206_00986.PlanarLines

/-!
# Planar Total Variation and Bundled Algebras `BV(σ)` and `BV_ℝ(σ)`

Curve variation `cvar`, extended planar total variation `ePlanarVar`, extended supremum and BV
norms `eSupNorm` and `eBVNorm`, and the bundled normed commutative algebras `PlanarBV σ` (`BV(σ)`)
and `PlanarBVReal σ` (`BV_ℝ(σ)`), together with complex conjugation isometry and real/imaginary
part decompositions (`arXiv:2206.00986v1`).

## Main declarations

* `cvar`, `ePlanarVar`, `eSupNorm`, `eBVNorm`, `MemPlanarBV`:
  curve variation on finite lists, extended planar total variation
  `sup_{S ≠ []} cvar(f, S) / vf(S)`, extended uniform norm, extended BV norm, and membership in
  `BV(σ)`.
* `ePlanarVar_add_le`, `ePlanarVar_mul_le`, `ePlanarVar_smul`, `ePlanarVar_tsub_le_sub`,
  `ePlanarVar_norm_le`, `eBVNorm_add_le`, `eBVNorm_mul_le`, `eBVNorm_smul`:
  subadditivity, Leibniz product bound, scalar homogeneity, reverse triangle inequality, and modulus
  contraction for extended planar variation and extended BV norm.
* `PlanarBV`, `PlanarBV.supNorm`, `PlanarBV.variation`, `PlanarBV.instNormedCommRing`,
  `PlanarBV.instNormedAlgebraComplex`, `PlanarBV.instNormedAlgebraReal`, `PlanarBV.instStarRing`,
  `PlanarBV.instNormedStarGroup`, `PlanarBV.coeAlgHom`:
  bundled complex normed commutative algebra `BV(σ)` with `‖f‖ = f.supNorm + f.variation`.
* `PlanarBVReal`, `PlanarBVReal.instNormedCommRing`, `PlanarBVReal.instNormedAlgebraReal`,
  `PlanarBVReal.toPlanarBV`, `PlanarBV.reBV`, `PlanarBV.imBV`, `memPlanarBV_iff_re_and_im`:
  bundled real normed commutative algebra `BV_ℝ(σ)`, isometric embedding into `BV(σ)`, and
  real/imaginary part decomposition.

## Source correspondence

* `acbv-sigma-arxiv_A.tex` (`arXiv:2206.00986v1`):
  * `lem:bvc:5540`: `ePlanarVar_add_le`, `ePlanarVar_mul_le`, `ePlanarVar_smul`,
    `ePlanarVar_tsub_le_sub`, `ePlanarVar_norm_le`, `PlanarBV.variation_add_le`,
    `PlanarBV.variation_mul_le`, `PlanarBV.variation_smul`,
    `PlanarBV.abs_variation_sub_variation_le`, `PlanarBV.variation_normComp_le`.
  * `lem:bvc2`: `eBVNorm_add_le`, `eBVNorm_mul_le`, `eBVNorm_smul`,
    `PlanarBV.instNormedCommRing`, `PlanarBV.instNormedAlgebraComplex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_00986

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Curve variation, extended planar variation, and Lemmas 2.7 and 2.8 -/

/-- Curve variation `cvar(f, S) = ∑_{i=1}^n |f(x_i) - f(x_{i-1})|` of `f : σ → ℂ` on
`S : List σ`. -/
def cvar {σ : Set ℂ} (f : σ → ℂ) (S : List σ) : ℝ :=
  ∑ i : Fin (S.length - 1), ‖f S[i.val + 1] - f S[i.val]‖

theorem cvar_def {σ : Set ℂ} (f : σ → ℂ) (S : List σ) :
    cvar f S = ∑ i : Fin (S.length - 1), ‖f S[i.val + 1] - f S[i.val]‖ := rfl

@[simp, grind =]
theorem cvar_nil {σ : Set ℂ} (f : σ → ℂ) : cvar f [] = 0 := by simp [cvar]

@[simp, grind =]
theorem cvar_singleton {σ : Set ℂ} (f : σ → ℂ) (x : σ) : cvar f [x] = 0 := by simp [cvar]

theorem cvar_cons_cons {σ : Set ℂ} (f : σ → ℂ) (x y : σ) (rest : List σ) :
    cvar f (x :: y :: rest) = ‖f y - f x‖ + cvar f (y :: rest) := by
  rw [cvar_def, cvar_def]
  simp only [List.length_cons, Nat.add_one_sub_one]
  rw [Fin.sum_univ_succ]
  simp [Fin.val_succ]

@[simp, grind =]
theorem cvar_pair {σ : Set ℂ} (f : σ → ℂ) (x y : σ) : cvar f [x, y] = ‖f y - f x‖ := by
  rw [cvar_cons_cons, cvar_singleton, add_zero]

theorem cvar_nonneg {σ : Set ℂ} (f : σ → ℂ) (S : List σ) : 0 ≤ cvar f S :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

@[simp]
theorem cvar_const {σ : Set ℂ} (c : ℂ) (S : List σ) : cvar (fun _ : σ ↦ c) S = 0 := by
  simp [cvar]

@[simp, grind =]
theorem cvar_zero {σ : Set ℂ} (S : List σ) : cvar (0 : σ → ℂ) S = 0 := cvar_const 0 S

theorem cvar_add_le {σ : Set ℂ} (f g : σ → ℂ) (S : List σ) :
    cvar (f + g) S ≤ cvar f S + cvar g S := by
  rw [cvar_def, cvar_def, cvar_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [add_sub_add_comm] using norm_add_le (f S[i.val + 1] - f S[i.val])
    (g S[i.val + 1] - g S[i.val])

@[simp, grind =]
theorem cvar_neg {σ : Set ℂ} (f : σ → ℂ) (S : List σ) : cvar (-f) S = cvar f S := by
  rw [cvar_def, cvar_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.neg_apply, Pi.neg_apply, show -f S[i.val + 1] - -f S[i.val] =
    -(f S[i.val + 1] - f S[i.val]) by ring, norm_neg]

@[simp, grind =]
theorem cvar_smul {σ : Set ℂ} (α : ℂ) (f : σ → ℂ) (S : List σ) :
    cvar (α • f) S = ‖α‖ * cvar f S := by
  simp only [cvar_def, Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, Finset.mul_sum]

theorem cvar_mul_le_of_norm_le {σ : Set ℂ} {f g : σ → ℂ} {C D : ℝ}
    (hf : ∀ z, ‖f z‖ ≤ C) (hg : ∀ z, ‖g z‖ ≤ D) (S : List σ) :
    cvar (f * g) S ≤ C * cvar g S + D * cvar f S := by
  rw [cvar_def, cvar_def, cvar_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdecomp : f S[i.val + 1] * g S[i.val + 1] - f S[i.val] * g S[i.val] =
      f S[i.val + 1] * (g S[i.val + 1] - g S[i.val]) +
        (f S[i.val + 1] - f S[i.val]) * g S[i.val] := by ring
  rw [Pi.mul_apply, Pi.mul_apply, hdecomp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, mul_comm ‖f S[i.val + 1] - f S[i.val]‖]
  exact add_le_add (mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (hg _) (norm_nonneg _))

theorem cvar_norm_le {σ : Set ℂ} (f : σ → ℂ) (S : List σ) :
    cvar (fun z ↦ (‖f z‖ : ℂ)) S ≤ cvar f S := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_norm_sub_norm_le _ _

@[simp]
theorem cvar_conj {σ : Set ℂ} (f : σ → ℂ) (S : List σ) :
    cvar (fun z ↦ starRingEnd ℂ (f z)) S = cvar f S := by
  simp only [cvar_def, ← map_sub, Complex.norm_conj]

theorem cvar_re_le {σ : Set ℂ} (f : σ → ℂ) (S : List σ) :
    cvar (fun z ↦ ((f z).re : ℂ)) S ≤ cvar f S := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

theorem cvar_im_le {σ : Set ℂ} (f : σ → ℂ) (S : List σ) :
    cvar (fun z ↦ ((f z).im : ℂ)) S ≤ cvar f S := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_im]
  exact Complex.abs_im_le_norm _

/-- Extended planar total variation `var(f, σ) = sup_{S ≠ []} cvar(f, S) / vf(S)` in `ℝ≥0∞`. -/
def ePlanarVar {σ : Set ℂ} (f : σ → ℂ) : ℝ≥0∞ :=
  sSup (Set.range fun S : {L : List σ // L ≠ []} ↦
    ENNReal.ofReal (cvar f S.val / (vf (S.val.map Subtype.val) : ℝ)))

theorem ePlanarVar_def {σ : Set ℂ} (f : σ → ℂ) :
    ePlanarVar f = sSup (Set.range fun S : {L : List σ // L ≠ []} ↦
      ENNReal.ofReal (cvar f S.val / (vf (S.val.map Subtype.val) : ℝ))) := rfl

theorem ofReal_cvar_div_vf_le_ePlanarVar {σ : Set ℂ} (f : σ → ℂ) {S : List σ} (hS : S ≠ []) :
    ENNReal.ofReal (cvar f S / (vf (S.map Subtype.val) : ℝ)) ≤ ePlanarVar f :=
  le_sSup ⟨⟨S, hS⟩, rfl⟩

theorem ePlanarVar_le_iff {σ : Set ℂ} {f : σ → ℂ} {M : ℝ≥0∞} :
    ePlanarVar f ≤ M ↔
      ∀ S : List σ, S ≠ [] →
        ENNReal.ofReal (cvar f S / (vf (S.map Subtype.val) : ℝ)) ≤ M := by
  rw [ePlanarVar_def, sSup_le_iff]
  refine ⟨fun h S hS ↦ h _ ⟨⟨S, hS⟩, rfl⟩, ?_⟩
  rintro h _ ⟨⟨S, hS⟩, rfl⟩
  exact h S hS

@[simp]
theorem ePlanarVar_const {σ : Set ℂ} (c : ℂ) : ePlanarVar (fun _ : σ ↦ c) = 0 := by
  refine le_antisymm (ePlanarVar_le_iff.mpr fun S _ ↦ by simp) zero_le

@[simp, grind =]
theorem ePlanarVar_zero {σ : Set ℂ} : ePlanarVar (0 : σ → ℂ) = 0 := ePlanarVar_const 0

/-- Extended uniform supremum norm `‖f‖_∞ = sup_{z ∈ σ} |f(z)|` in `ℝ≥0∞`. -/
def eSupNorm {σ : Set ℂ} (f : σ → ℂ) : ℝ≥0∞ :=
  ⨆ z : σ, (‖f z‖₊ : ℝ≥0∞)

theorem eSupNorm_def {σ : Set ℂ} (f : σ → ℂ) : eSupNorm f = ⨆ z : σ, (‖f z‖₊ : ℝ≥0∞) := rfl

theorem coe_nnnorm_le_eSupNorm {σ : Set ℂ} (f : σ → ℂ) (z : σ) :
    (‖f z‖₊ : ℝ≥0∞) ≤ eSupNorm f :=
  le_iSup (fun w : σ ↦ (‖f w‖₊ : ℝ≥0∞)) z

theorem eSupNorm_le_iff {σ : Set ℂ} {f : σ → ℂ} {M : ℝ≥0∞} :
    eSupNorm f ≤ M ↔ ∀ z : σ, (‖f z‖₊ : ℝ≥0∞) ≤ M :=
  iSup_le_iff

@[simp, grind =]
theorem eSupNorm_zero {σ : Set ℂ} : eSupNorm (0 : σ → ℂ) = 0 := by simp [eSupNorm]

theorem eSupNorm_const {σ : Set ℂ} [Nonempty σ] (c : ℂ) :
    eSupNorm (fun _ : σ ↦ c) = (‖c‖₊ : ℝ≥0∞) :=
  ciSup_const

theorem eSupNorm_add_le {σ : Set ℂ} (f g : σ → ℂ) :
    eSupNorm (f + g) ≤ eSupNorm f + eSupNorm g := by
  refine eSupNorm_le_iff.mpr fun z ↦ ?_
  calc (‖(f + g) z‖₊ : ℝ≥0∞) ≤ (‖f z‖₊ : ℝ≥0∞) + (‖g z‖₊ : ℝ≥0∞) := by
        exact_mod_cast nnNorm_add_le (f z) (g z)
    _ ≤ eSupNorm f + eSupNorm g :=
        add_le_add (coe_nnnorm_le_eSupNorm f z) (coe_nnnorm_le_eSupNorm g z)

theorem eSupNorm_mul_le {σ : Set ℂ} (f g : σ → ℂ) :
    eSupNorm (f * g) ≤ eSupNorm f * eSupNorm g := by
  refine eSupNorm_le_iff.mpr fun z ↦ ?_
  rw [Pi.mul_apply, nnNorm_mul, ENNReal.coe_mul]
  exact mul_le_mul' (coe_nnnorm_le_eSupNorm f z) (coe_nnnorm_le_eSupNorm g z)

@[simp, grind =]
theorem eSupNorm_neg {σ : Set ℂ} (f : σ → ℂ) : eSupNorm (-f) = eSupNorm f := by
  simp [eSupNorm]

@[simp, grind =]
theorem eSupNorm_smul {σ : Set ℂ} (α : ℂ) (f : σ → ℂ) :
    eSupNorm (α • f) = (‖α‖₊ : ℝ≥0∞) * eSupNorm f := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp [zero_smul]
  · apply le_antisymm
    · refine eSupNorm_le_iff.mpr fun z ↦ ?_
      rw [Pi.smul_apply, nnNorm_smul, ENNReal.coe_mul]
      exact mul_le_mul_right (coe_nnnorm_le_eSupNorm f z) _
    · have h1 : eSupNorm (α⁻¹ • (α • f)) ≤ (‖α⁻¹‖₊ : ℝ≥0∞) * eSupNorm (α • f) := by
        refine eSupNorm_le_iff.mpr fun z ↦ ?_
        rw [Pi.smul_apply, nnNorm_smul, ENNReal.coe_mul]
        exact mul_le_mul_right (coe_nnnorm_le_eSupNorm (α • f) z) _
      rw [inv_smul_smul₀ hα] at h1
      calc (‖α‖₊ : ℝ≥0∞) * eSupNorm f
          ≤ (‖α‖₊ : ℝ≥0∞) * ((‖α⁻¹‖₊ : ℝ≥0∞) * eSupNorm (α • f)) := mul_le_mul_right h1 _
        _ = (‖α * α⁻¹‖₊ : ℝ≥0∞) * eSupNorm (α • f) := by
              rw [← mul_assoc, ← ENNReal.coe_mul, ← nnNorm_mul]
        _ = eSupNorm (α • f) := by rw [mul_inv_cancel₀ hα, nnNorm_one, ENNReal.coe_one, one_mul]

/-- Extended bounded-variation norm `‖f‖_{BV(σ)} = ‖f‖_∞ + var(f, σ)` in `ℝ≥0∞`. -/
def eBVNorm {σ : Set ℂ} (f : σ → ℂ) : ℝ≥0∞ :=
  eSupNorm f + ePlanarVar f

theorem eBVNorm_def {σ : Set ℂ} (f : σ → ℂ) : eBVNorm f = eSupNorm f + ePlanarVar f := rfl

/-- Membership predicate `f ∈ BV(σ)` defined by `eBVNorm f < ⊤`. -/
def MemPlanarBV {σ : Set ℂ} (f : σ → ℂ) : Prop :=
  eBVNorm f < ⊤

@[simp, grind =]
theorem memPlanarBV_iff {σ : Set ℂ} {f : σ → ℂ} : MemPlanarBV f ↔ eBVNorm f < ⊤ := Iff.rfl

theorem memPlanarBV_iff_lt_top {σ : Set ℂ} {f : σ → ℂ} :
    MemPlanarBV f ↔ eSupNorm f < ⊤ ∧ ePlanarVar f < ⊤ :=
  ENNReal.add_lt_top

/-- On a nonempty planar set `σ`, `f ∈ BV(σ)` iff `ePlanarVar f < ⊤`. -/
theorem memPlanarBV_iff_ePlanarVar_lt_top {σ : Set ℂ} (hσ : σ.Nonempty) {f : σ → ℂ} :
    MemPlanarBV f ↔ ePlanarVar f < ⊤ := by
  rw [memPlanarBV_iff_lt_top]
  refine ⟨fun h ↦ h.2, fun hvar ↦ ⟨?_, hvar⟩⟩
  obtain ⟨z₀, hz₀⟩ := hσ
  let x₀ : σ := ⟨z₀, hz₀⟩
  have hbound : eSupNorm f ≤ (‖f x₀‖₊ : ℝ≥0∞) + ePlanarVar f := by
    refine eSupNorm_le_iff.mpr fun z ↦ ?_
    have hpair := ofReal_cvar_div_vf_le_ePlanarVar f (S := [x₀, z]) (by simp)
    simp only [cvar_pair, List.map_cons, List.map_nil, vf_pair, Nat.cast_one, div_one] at hpair
    have hle : ENNReal.ofReal ‖f z‖ ≤ (‖f x₀‖₊ : ℝ≥0∞) + ENNReal.ofReal ‖f z - f x₀‖ := by
      calc ENNReal.ofReal ‖f z‖
          ≤ ENNReal.ofReal (‖f x₀‖ + ‖f z - f x₀‖) :=
            ENNReal.ofReal_le_ofReal (by simpa using norm_add_le (f x₀) (f z - f x₀))
        _ = ENNReal.ofReal ‖f x₀‖ + ENNReal.ofReal ‖f z - f x₀‖ :=
            ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
        _ = (‖f x₀‖₊ : ℝ≥0∞) + ENNReal.ofReal ‖f z - f x₀‖ := by
            rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
    have hcoe : ENNReal.ofReal ‖f z‖ = (‖f z‖₊ : ℝ≥0∞) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
    rw [hcoe] at hle
    exact hle.trans (add_le_add_right hpair _)
  exact hbound.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, hvar⟩)

/-- Subadditivity of extended planar total variation (, part 1). -/
theorem ePlanarVar_add_le {σ : Set ℂ} (f g : σ → ℂ) :
    ePlanarVar (f + g) ≤ ePlanarVar f + ePlanarVar g := by
  refine ePlanarVar_le_iff.mpr fun S hS ↦ ?_
  have hvf : 0 ≤ (vf (S.map Subtype.val) : ℝ) := Nat.cast_nonneg _
  have hle : cvar (f + g) S / (vf (S.map Subtype.val) : ℝ) ≤
      cvar f S / (vf (S.map Subtype.val) : ℝ) + cvar g S / (vf (S.map Subtype.val) : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (cvar_add_le f g S) hvf
  calc ENNReal.ofReal (cvar (f + g) S / (vf (S.map Subtype.val) : ℝ))
      ≤ ENNReal.ofReal (cvar f S / (vf (S.map Subtype.val) : ℝ) +
          cvar g S / (vf (S.map Subtype.val) : ℝ)) := ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal (cvar f S / (vf (S.map Subtype.val) : ℝ)) +
          ENNReal.ofReal (cvar g S / (vf (S.map Subtype.val) : ℝ)) :=
        ENNReal.ofReal_add (div_nonneg (cvar_nonneg _ _) hvf) (div_nonneg (cvar_nonneg _ _) hvf)
    _ ≤ ePlanarVar f + ePlanarVar g :=
        add_le_add (ofReal_cvar_div_vf_le_ePlanarVar f hS) (ofReal_cvar_div_vf_le_ePlanarVar g hS)

/-- Scalar homogeneity of extended planar total variation (, part 3). -/
@[simp, grind =]
theorem ePlanarVar_smul {σ : Set ℂ} (α : ℂ) (f : σ → ℂ) :
    ePlanarVar (α • f) = (‖α‖₊ : ℝ≥0∞) * ePlanarVar f := by
  have hle_smul : ∀ (β : ℂ) (h : σ → ℂ),
      ePlanarVar (β • h) ≤ (‖β‖₊ : ℝ≥0∞) * ePlanarVar h := by
    intro β h
    refine ePlanarVar_le_iff.mpr fun S hS ↦ ?_
    rw [cvar_smul, mul_div_assoc, ENNReal.ofReal_mul (norm_nonneg β),
      show ENNReal.ofReal ‖β‖ = (‖β‖₊ : ℝ≥0∞) from by
        rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl]
    exact mul_le_mul_right (ofReal_cvar_div_vf_le_ePlanarVar h hS) _
  rcases eq_or_ne α 0 with rfl | hα
  · simp [zero_smul]
  · refine le_antisymm (hle_smul α f) ?_
    have h1 := hle_smul α⁻¹ (α • f)
    rw [inv_smul_smul₀ hα] at h1
    calc (‖α‖₊ : ℝ≥0∞) * ePlanarVar f
        ≤ (‖α‖₊ : ℝ≥0∞) * ((‖α⁻¹‖₊ : ℝ≥0∞) * ePlanarVar (α • f)) := mul_le_mul_right h1 _
      _ = (‖α * α⁻¹‖₊ : ℝ≥0∞) * ePlanarVar (α • f) := by
            rw [← mul_assoc, ← ENNReal.coe_mul, ← nnNorm_mul]
      _ = ePlanarVar (α • f) := by rw [mul_inv_cancel₀ hα, nnNorm_one, ENNReal.coe_one, one_mul]

@[simp, grind =]
theorem ePlanarVar_neg {σ : Set ℂ} (f : σ → ℂ) : ePlanarVar (-f) = ePlanarVar f := by
  simpa using ePlanarVar_smul (-1 : ℂ) f

/-- Truncated reverse triangle inequality for extended planar variation (,
part 4). -/
theorem ePlanarVar_tsub_le_sub {σ : Set ℂ} (f g : σ → ℂ) :
    ePlanarVar f - ePlanarVar g ≤ ePlanarVar (f - g) := by
  rw [tsub_le_iff_right]
  simpa [sub_add_cancel] using ePlanarVar_add_le (f - g) g

/-- Pointwise modulus does not increase extended planar variation (,
part 5). -/
theorem ePlanarVar_norm_le {σ : Set ℂ} (f : σ → ℂ) :
    ePlanarVar (fun z ↦ (‖f z‖ : ℂ)) ≤ ePlanarVar f := by
  refine ePlanarVar_le_iff.mpr fun S hS ↦ ?_
  refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (cvar_norm_le f S)
    (Nat.cast_nonneg _))).trans (ofReal_cvar_div_vf_le_ePlanarVar f hS)

@[simp]
theorem ePlanarVar_conj {σ : Set ℂ} (f : σ → ℂ) :
    ePlanarVar (fun z ↦ starRingEnd ℂ (f z)) = ePlanarVar f := by
  simp only [ePlanarVar_def, cvar_conj]

private lemma eq_const_of_ePlanarVar_eq_zero {σ : Set ℂ} {g : σ → ℂ} (hg : ePlanarVar g = 0)
    (x y : σ) : g x = g y := by
  have h := ofReal_cvar_div_vf_le_ePlanarVar g (S := [x, y]) (by simp)
  rw [hg] at h
  simp only [cvar_pair, List.map_cons, List.map_nil, vf_pair, Nat.cast_one, div_one,
    nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp h)).symm

/-- Leibniz product inequality for extended planar variation (, part 2). -/
theorem ePlanarVar_mul_le {σ : Set ℂ} (f g : σ → ℂ) :
    ePlanarVar (f * g) ≤ eSupNorm f * ePlanarVar g + eSupNorm g * ePlanarVar f := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨z₀, hz₀⟩⟩
  · refine ePlanarVar_le_iff.mpr fun S hS ↦ ?_
    rcases S with _ | ⟨z, _⟩
    · exact absurd rfl hS
    · exact isEmptyElim z
  · let x₀ : σ := ⟨z₀, hz₀⟩
    by_cases hf : eSupNorm f = ⊤
    · rcases eq_or_ne (ePlanarVar g) 0 with hg0 | hg0
      · have hgc : f * g = (g x₀) • f := funext fun z ↦ by
          rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, mul_comm,
            eq_const_of_ePlanarVar_eq_zero hg0 z x₀]
        rw [hgc, ePlanarVar_smul]
        exact le_add_of_le_right (mul_le_mul_left (coe_nnnorm_le_eSupNorm g x₀) _)
      · rw [hf, ENNReal.top_mul hg0, top_add]; exact le_top
    · by_cases hg : eSupNorm g = ⊤
      · rcases eq_or_ne (ePlanarVar f) 0 with hf0 | hf0
        · have hfc : f * g = (f x₀) • g := funext fun z ↦ by
            rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, eq_const_of_ePlanarVar_eq_zero hf0 z x₀]
          rw [hfc, ePlanarVar_smul]
          exact le_add_of_le_left (mul_le_mul_left (coe_nnnorm_le_eSupNorm f x₀) _)
        · rw [hg, ENNReal.top_mul hf0, add_top]; exact le_top
      · refine ePlanarVar_le_iff.mpr fun S hS ↦ ?_
        let Cf : ℝ := (eSupNorm f).toReal
        let Cg : ℝ := (eSupNorm g).toReal
        have hCf0 : 0 ≤ Cf := ENNReal.toReal_nonneg
        have hCg0 : 0 ≤ Cg := ENNReal.toReal_nonneg
        have hfz : ∀ z, ‖f z‖ ≤ Cf := fun z ↦ by
          have h := ENNReal.toReal_mono hf (coe_nnnorm_le_eSupNorm f z)
          simpa using h
        have hgz : ∀ z, ‖g z‖ ≤ Cg := fun z ↦ by
          have h := ENNReal.toReal_mono hg (coe_nnnorm_le_eSupNorm g z)
          simpa using h
        have hvf : 0 ≤ (vf (S.map Subtype.val) : ℝ) := Nat.cast_nonneg _
        have hdiv : cvar (f * g) S / (vf (S.map Subtype.val) : ℝ) ≤
            Cf * (cvar g S / (vf (S.map Subtype.val) : ℝ)) +
              Cg * (cvar f S / (vf (S.map Subtype.val) : ℝ)) := by
          rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
          exact div_le_div_of_nonneg_right (cvar_mul_le_of_norm_le hfz hgz S) hvf
        calc ENNReal.ofReal (cvar (f * g) S / (vf (S.map Subtype.val) : ℝ))
            ≤ ENNReal.ofReal (Cf * (cvar g S / (vf (S.map Subtype.val) : ℝ)) +
                Cg * (cvar f S / (vf (S.map Subtype.val) : ℝ))) := ENNReal.ofReal_le_ofReal hdiv
          _ = eSupNorm f * ENNReal.ofReal (cvar g S / (vf (S.map Subtype.val) : ℝ)) +
                eSupNorm g * ENNReal.ofReal (cvar f S / (vf (S.map Subtype.val) : ℝ)) := by
              rw [ENNReal.ofReal_add (mul_nonneg hCf0 (div_nonneg (cvar_nonneg _ _) hvf))
                  (mul_nonneg hCg0 (div_nonneg (cvar_nonneg _ _) hvf)),
                ENNReal.ofReal_mul hCf0, ENNReal.ofReal_mul hCg0,
                ENNReal.ofReal_toReal hf, ENNReal.ofReal_toReal hg]
          _ ≤ eSupNorm f * ePlanarVar g + eSupNorm g * ePlanarVar f :=
              add_le_add (mul_le_mul_right (ofReal_cvar_div_vf_le_ePlanarVar g hS) _)
                (mul_le_mul_right (ofReal_cvar_div_vf_le_ePlanarVar f hS) _)

/-- Triangle inequality for the extended BV norm (, part 1). -/
theorem eBVNorm_add_le {σ : Set ℂ} (f g : σ → ℂ) :
    eBVNorm (f + g) ≤ eBVNorm f + eBVNorm g := by
  rw [eBVNorm_def, eBVNorm_def, eBVNorm_def, add_add_add_comm]
  exact add_le_add (eSupNorm_add_le f g) (ePlanarVar_add_le f g)

/-- Submultiplicativity of the extended BV norm (, part 2). -/
theorem eBVNorm_mul_le {σ : Set ℂ} (f g : σ → ℂ) :
    eBVNorm (f * g) ≤ eBVNorm f * eBVNorm g := by
  calc eBVNorm (f * g)
      ≤ eSupNorm f * eSupNorm g + (eSupNorm f * ePlanarVar g + eSupNorm g * ePlanarVar f) :=
        add_le_add (eSupNorm_mul_le f g) (ePlanarVar_mul_le f g)
    _ ≤ eSupNorm f * eSupNorm g + eSupNorm f * ePlanarVar g +
          (ePlanarVar f * eSupNorm g + ePlanarVar f * ePlanarVar g) := by
        rw [mul_comm (ePlanarVar f) (eSupNorm g)]
        calc eSupNorm f * eSupNorm g + (eSupNorm f * ePlanarVar g + eSupNorm g * ePlanarVar f)
            = (eSupNorm f * eSupNorm g + eSupNorm f * ePlanarVar g) + eSupNorm g * ePlanarVar f :=
              (add_assoc _ _ _).symm
          _ ≤ (eSupNorm f * eSupNorm g + eSupNorm f * ePlanarVar g) +
                (eSupNorm g * ePlanarVar f + ePlanarVar f * ePlanarVar g) :=
              add_le_add_right le_self_add _
    _ = eBVNorm f * eBVNorm g := by
        rw [eBVNorm_def, eBVNorm_def, add_mul, mul_add, mul_add, add_assoc]

/-- Scalar homogeneity of the extended BV norm (, part 3). -/
@[simp, grind =]
theorem eBVNorm_smul {σ : Set ℂ} (α : ℂ) (f : σ → ℂ) :
    eBVNorm (α • f) = (‖α‖₊ : ℝ≥0∞) * eBVNorm f := by
  rw [eBVNorm_def, eBVNorm_def, eSupNorm_smul, ePlanarVar_smul, mul_add]

/-! ### Bundled planar bounded-variation algebras `PlanarBV` and `PlanarBVReal` -/

/-- The normed commutative `ℂ`-algebra `BV(σ)` of functions `f : σ → ℂ` of bounded planar
variation, equipped with `‖f‖ = f.supNorm + f.variation`. -/
structure PlanarBV (σ : Set ℂ) where
  /-- Underlying function `σ → ℂ`. -/
  toFun : σ → ℂ
  /-- Proof that `eBVNorm toFun < ⊤`. -/
  memPlanarBV' : MemPlanarBV toFun

namespace PlanarBV

variable {σ : Set ℂ}

/-- Coercion of `PlanarBV σ` to functions `σ → ℂ`. -/
instance instFunLike : DFunLike (PlanarBV σ) σ (fun _ ↦ ℂ) where
  coe := PlanarBV.toFun
  coe_injective := fun f g h ↦ by cases f; cases g; congr

@[ext]
theorem ext {f g : PlanarBV σ} (h : ∀ z : σ, f z = g z) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem mk_apply (f : σ → ℂ) (hf : MemPlanarBV f) (z : σ) :
    (⟨f, hf⟩ : PlanarBV σ) z = f z := rfl

theorem coe_mk (f : σ → ℂ) (hf : MemPlanarBV f) : ((⟨f, hf⟩ : PlanarBV σ) : σ → ℂ) = f := rfl

theorem memPlanarBV (f : PlanarBV σ) : MemPlanarBV (f : σ → ℂ) := f.memPlanarBV'

theorem eBVNorm_ne_top (f : PlanarBV σ) : eBVNorm (f : σ → ℂ) ≠ ⊤ := f.memPlanarBV.ne

theorem eSupNorm_ne_top (f : PlanarBV σ) : eSupNorm (f : σ → ℂ) ≠ ⊤ :=
  (memPlanarBV_iff_lt_top.mp f.memPlanarBV).1.ne

theorem ePlanarVar_ne_top (f : PlanarBV σ) : ePlanarVar (f : σ → ℂ) ≠ ⊤ :=
  (memPlanarBV_iff_lt_top.mp f.memPlanarBV).2.ne

/-- Real-valued uniform supremum norm `‖f‖_∞` of `f : PlanarBV σ`. -/
def supNorm (f : PlanarBV σ) : ℝ :=
  (eSupNorm (f : σ → ℂ)).toReal

/-- Real-valued planar total variation `var(f, σ)` of `f : PlanarBV σ`. -/
def variation (f : PlanarBV σ) : ℝ :=
  (ePlanarVar (f : σ → ℂ)).toReal

theorem supNorm_def (f : PlanarBV σ) : f.supNorm = (eSupNorm (f : σ → ℂ)).toReal := rfl

theorem variation_def (f : PlanarBV σ) : f.variation = (ePlanarVar (f : σ → ℂ)).toReal := rfl

@[simp, grind =]
theorem ofReal_supNorm (f : PlanarBV σ) : ENNReal.ofReal f.supNorm = eSupNorm (f : σ → ℂ) :=
  ENNReal.ofReal_toReal f.eSupNorm_ne_top

@[simp, grind =]
theorem ofReal_variation (f : PlanarBV σ) : ENNReal.ofReal f.variation = ePlanarVar (f : σ → ℂ) :=
  ENNReal.ofReal_toReal f.ePlanarVar_ne_top

theorem supNorm_nonneg (f : PlanarBV σ) : 0 ≤ f.supNorm := ENNReal.toReal_nonneg

theorem variation_nonneg (f : PlanarBV σ) : 0 ≤ f.variation := ENNReal.toReal_nonneg

theorem norm_apply_le_supNorm (f : PlanarBV σ) (z : σ) : ‖f z‖ ≤ f.supNorm := by
  rw [supNorm_def]
  simpa using ENNReal.toReal_mono f.eSupNorm_ne_top (coe_nnnorm_le_eSupNorm (f : σ → ℂ) z)

theorem supNorm_le_iff {f : PlanarBV σ} {M : ℝ} (hM : 0 ≤ M) :
    f.supNorm ≤ M ↔ ∀ z : σ, ‖f z‖ ≤ M := by
  rw [← ENNReal.ofReal_le_ofReal_iff hM, f.ofReal_supNorm, eSupNorm_le_iff]
  refine ⟨fun h z ↦ ?_, fun h z ↦ ?_⟩
  · have hz := (ENNReal.ofReal_le_ofReal_iff hM).mp (by
      rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg (f z))]; exact h z)
    exact hz
  · rw [show (‖f z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖f z‖ from
      (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg (f z))).symm]
    exact ENNReal.ofReal_le_ofReal (h z)

theorem cvar_div_vf_le_variation (f : PlanarBV σ) {S : List σ} (hS : S ≠ []) :
    cvar f S / (vf (S.map Subtype.val) : ℝ) ≤ f.variation := by
  have h := ofReal_cvar_div_vf_le_ePlanarVar (f : σ → ℂ) hS
  rw [← f.ofReal_variation] at h
  exact (ENNReal.ofReal_le_ofReal_iff f.variation_nonneg).mp h

theorem variation_le_iff {f : PlanarBV σ} {M : ℝ} (hM : 0 ≤ M) :
    f.variation ≤ M ↔
      ∀ S : List σ, S ≠ [] → cvar f S / (vf (S.map Subtype.val) : ℝ) ≤ M := by
  rw [← ENNReal.ofReal_le_ofReal_iff hM, f.ofReal_variation, ePlanarVar_le_iff]
  exact ⟨fun h S hS ↦ (ENNReal.ofReal_le_ofReal_iff hM).mp (h S hS),
    fun h S hS ↦ ENNReal.ofReal_le_ofReal (h S hS)⟩

/-- Constant function in `PlanarBV σ`. -/
def const (c : ℂ) : PlanarBV σ where
  toFun _ := c
  memPlanarBV' := by
    rw [memPlanarBV_iff_lt_top, ePlanarVar_const]
    refine ⟨?_, ENNReal.zero_lt_top⟩
    exact (eSupNorm_le_iff.mpr fun _ ↦ le_rfl).trans_lt ENNReal.coe_lt_top

@[simp, grind =]
theorem const_apply (c : ℂ) (z : σ) : const c z = c := rfl

@[simp, grind =]
theorem variation_const (c : ℂ) : (const (σ := σ) c).variation = 0 := by
  rw [variation_def]
  change (ePlanarVar (fun _ : σ ↦ c)).toReal = 0
  rw [ePlanarVar_const, ENNReal.toReal_zero]

/-- Pointwise modulus function `z ↦ (‖f z‖ : ℂ)` inside `PlanarBV σ`. -/
def normComp (f : PlanarBV σ) : PlanarBV σ where
  toFun z := (‖f z‖ : ℂ)
  memPlanarBV' := by
    rw [memPlanarBV_iff_lt_top]
    refine ⟨?_, (ePlanarVar_norm_le (f : σ → ℂ)).trans_lt
      (memPlanarBV_iff_lt_top.mp f.memPlanarBV).2⟩
    have heq : eSupNorm (fun z : σ ↦ (‖f z‖ : ℂ)) = eSupNorm (f : σ → ℂ) := by
      simp [eSupNorm]
    rw [heq]
    exact (memPlanarBV_iff_lt_top.mp f.memPlanarBV).1

@[simp, grind =]
theorem normComp_apply (f : PlanarBV σ) (z : σ) : f.normComp z = (‖f z‖ : ℂ) := rfl

instance instZero : Zero (PlanarBV σ) := ⟨const 0⟩
instance instOne : One (PlanarBV σ) := ⟨const 1⟩

instance instAdd : Add (PlanarBV σ) where
  add f g := ⟨⇑f + ⇑g,
    (eBVNorm_add_le f g).trans_lt (ENNReal.add_lt_top.mpr ⟨f.memPlanarBV, g.memPlanarBV⟩)⟩

instance instNeg : Neg (PlanarBV σ) where
  neg f := ⟨-⇑f, by
    rw [MemPlanarBV, eBVNorm_def, eSupNorm_neg, ePlanarVar_neg, ← eBVNorm_def]
    exact f.memPlanarBV⟩

instance instSub : Sub (PlanarBV σ) where
  sub f g := f + -g

instance instMul : Mul (PlanarBV σ) where
  mul f g := ⟨⇑f * ⇑g, (eBVNorm_mul_le f g).trans_lt
    (ENNReal.mul_lt_top f.memPlanarBV g.memPlanarBV)⟩

instance instSMulComplex : SMul ℂ (PlanarBV σ) where
  smul α f := ⟨α • ⇑f, by
    rw [MemPlanarBV, eBVNorm_smul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top f.memPlanarBV⟩

instance instSMulReal : SMul ℝ (PlanarBV σ) where
  smul r f := (r : ℂ) • f

instance instSMulNat : SMul ℕ (PlanarBV σ) where
  smul n f := (n : ℂ) • f

instance instSMulInt : SMul ℤ (PlanarBV σ) where
  smul n f := (n : ℂ) • f

instance instNatCast : NatCast (PlanarBV σ) := ⟨fun n ↦ const n⟩
instance instIntCast : IntCast (PlanarBV σ) := ⟨fun n ↦ const n⟩
instance instPow : Pow (PlanarBV σ) ℕ := ⟨fun f n ↦ npowRec n f⟩

@[simp, grind =] theorem zero_apply (z : σ) : (0 : PlanarBV σ) z = 0 := rfl
@[simp, grind =] theorem one_apply (z : σ) : (1 : PlanarBV σ) z = 1 := rfl
@[simp, grind =] theorem add_apply (f g : PlanarBV σ) (z : σ) : (f + g) z = f z + g z := rfl
@[simp, grind =] theorem neg_apply (f : PlanarBV σ) (z : σ) : (-f) z = -f z := rfl
@[simp, grind =] theorem sub_apply (f g : PlanarBV σ) (z : σ) : (f - g) z = f z - g z := rfl
@[simp, grind =] theorem mul_apply (f g : PlanarBV σ) (z : σ) : (f * g) z = f z * g z := rfl
@[simp, grind =] theorem smul_apply (α : ℂ) (f : PlanarBV σ) (z : σ) :
    (α • f) z = α * f z := rfl
@[simp, grind =] theorem real_smul_apply (r : ℝ) (f : PlanarBV σ) (z : σ) :
    (r • f) z = (r : ℂ) * f z := rfl
@[simp, grind =] theorem nsmul_apply (n : ℕ) (f : PlanarBV σ) (z : σ) :
    (n • f) z = (n : ℂ) * f z := rfl
@[simp, grind =] theorem zsmul_apply (n : ℤ) (f : PlanarBV σ) (z : σ) :
    (n • f) z = (n : ℂ) * f z := rfl
@[simp, grind =] theorem natCast_apply (n : ℕ) (z : σ) : (n : PlanarBV σ) z = n := rfl
@[simp, grind =] theorem intCast_apply (n : ℤ) (z : σ) : (n : PlanarBV σ) z = n := rfl

@[simp, grind =]
theorem pow_apply (f : PlanarBV σ) (n : ℕ) (z : σ) : (f ^ n) z = f z ^ n := by
  induction n with
  | zero => change (1 : PlanarBV σ) z = f z ^ 0; simp
  | succ k ih => change (f ^ k * f) z = f z ^ (k + 1); rw [mul_apply, ih, pow_succ]

/-- Commutative ring structure on `PlanarBV σ`. -/
instance instCommRing : CommRing (PlanarBV σ) :=
  DFunLike.coe_injective.commRing _ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun n f ↦ funext fun z ↦ by rw [nsmul_apply, Pi.smul_apply, nsmul_eq_mul])
    (fun n f ↦ funext fun z ↦ by rw [zsmul_apply, Pi.smul_apply, zsmul_eq_mul])
    (fun f n ↦ funext (pow_apply f n)) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Norm `‖f‖ = f.supNorm + f.variation` on `PlanarBV σ`. -/
instance instNorm : Norm (PlanarBV σ) where
  norm f := f.supNorm + f.variation

theorem norm_def (f : PlanarBV σ) : ‖f‖ = f.supNorm + f.variation := rfl

theorem ofReal_norm (f : PlanarBV σ) : ENNReal.ofReal ‖f‖ = eBVNorm (f : σ → ℂ) := by
  rw [norm_def, ENNReal.ofReal_add f.supNorm_nonneg f.variation_nonneg,
    f.ofReal_supNorm, f.ofReal_variation, eBVNorm_def]

@[simp, grind =]
theorem supNorm_zero : (0 : PlanarBV σ).supNorm = 0 := by
  simp [supNorm, show ⇑(0 : PlanarBV σ) = 0 from rfl]

@[simp, grind =]
theorem variation_zero : (0 : PlanarBV σ).variation = 0 := variation_const 0

@[simp, grind =]
theorem supNorm_neg (f : PlanarBV σ) : (-f).supNorm = f.supNorm := by
  simp [supNorm, show ⇑(-f) = -⇑f from rfl]

@[simp, grind =]
theorem variation_neg (f : PlanarBV σ) : (-f).variation = f.variation := by
  simp [variation, show ⇑(-f) = -⇑f from rfl]

theorem supNorm_add_le (f g : PlanarBV σ) : (f + g).supNorm ≤ f.supNorm + g.supNorm := by
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨f.eSupNorm_ne_top, g.eSupNorm_ne_top⟩)
    (eSupNorm_add_le (f : σ → ℂ) g)
  rwa [ENNReal.toReal_add f.eSupNorm_ne_top g.eSupNorm_ne_top] at h

/-- Subadditivity of real-valued planar variation (, part 1). -/
theorem variation_add_le (f g : PlanarBV σ) : (f + g).variation ≤ f.variation + g.variation := by
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨f.ePlanarVar_ne_top, g.ePlanarVar_ne_top⟩)
    (ePlanarVar_add_le (f : σ → ℂ) g)
  rwa [ENNReal.toReal_add f.ePlanarVar_ne_top g.ePlanarVar_ne_top] at h

/-- Leibniz product inequality for real-valued planar variation (, part 2). -/
theorem variation_mul_le (f g : PlanarBV σ) :
    (f * g).variation ≤ f.supNorm * g.variation + g.supNorm * f.variation := by
  have h1 : eSupNorm (f : σ → ℂ) * ePlanarVar (g : σ → ℂ) ≠ ⊤ :=
    ENNReal.mul_ne_top f.eSupNorm_ne_top g.ePlanarVar_ne_top
  have h2 : eSupNorm (g : σ → ℂ) * ePlanarVar (f : σ → ℂ) ≠ ⊤ :=
    ENNReal.mul_ne_top g.eSupNorm_ne_top f.ePlanarVar_ne_top
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) (ePlanarVar_mul_le (f : σ → ℂ) g)
  rwa [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul] at h

/-- Scalar homogeneity of real-valued planar variation (, part 3). -/
@[simp, grind =]
theorem variation_smul (α : ℂ) (f : PlanarBV σ) : (α • f).variation = ‖α‖ * f.variation := by
  rw [variation_def, variation_def]
  change (ePlanarVar (α • (f : σ → ℂ))).toReal = _
  rw [ePlanarVar_smul, ENNReal.toReal_mul]; simp

@[simp, grind =]
theorem supNorm_smul (α : ℂ) (f : PlanarBV σ) : (α • f).supNorm = ‖α‖ * f.supNorm := by
  rw [supNorm_def, supNorm_def]
  change (eSupNorm (α • (f : σ → ℂ))).toReal = _
  rw [eSupNorm_smul, ENNReal.toReal_mul]; simp

/-- Reverse triangle inequality for real-valued planar variation (,
part 4). -/
theorem abs_variation_sub_variation_le (f g : PlanarBV σ) :
    |f.variation - g.variation| ≤ (f - g).variation := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h := variation_add_le (f - g) g
    have heq : f - g + g = f := sub_add_cancel f g
    rw [heq] at h; linarith
  · have h := variation_add_le (g - f) f
    have heq : g - f + f = g := sub_add_cancel g f
    rw [heq, show g - f = -(f - g) by abel, variation_neg] at h; linarith

/-- Pointwise modulus does not increase real-valued planar variation (,
part 5). -/
theorem variation_normComp_le (f : PlanarBV σ) : f.normComp.variation ≤ f.variation :=
  ENNReal.toReal_mono f.ePlanarVar_ne_top (ePlanarVar_norm_le (f : σ → ℂ))

@[simp, grind =]
theorem supNorm_normComp (f : PlanarBV σ) : f.normComp.supNorm = f.supNorm := by
  simp [supNorm, normComp, eSupNorm]

theorem norm_normComp_le (f : PlanarBV σ) : ‖f.normComp‖ ≤ ‖f‖ := by
  rw [norm_def, norm_def, supNorm_normComp]
  exact add_le_add_right (variation_normComp_le f) _

theorem supNorm_mul_le (f g : PlanarBV σ) : (f * g).supNorm ≤ f.supNorm * g.supNorm := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top f.eSupNorm_ne_top g.eSupNorm_ne_top)
    (eSupNorm_mul_le (f : σ → ℂ) g)
  rwa [ENNReal.toReal_mul] at h

/-- Submultiplicativity `‖f * g‖ ≤ ‖f‖ * ‖g‖` on `PlanarBV σ` (, part 2). -/
theorem norm_mul_le (f g : PlanarBV σ) : ‖f * g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [norm_def, norm_def, norm_def]
  nlinarith [supNorm_mul_le f g, variation_mul_le f g, f.variation_nonneg, g.variation_nonneg]

/-- Normed commutative ring structure on `PlanarBV σ`. -/
instance instNormedCommRing : NormedCommRing (PlanarBV σ) where
  __ := instCommRing
  dist f g := ‖f - g‖
  dist_self f := by rw [sub_self, norm_def, supNorm_zero, variation_zero, add_zero]
  dist_comm f g := by rw [← neg_sub g f, norm_def, norm_def, supNorm_neg, variation_neg]
  dist_triangle f g h := by
    rw [show f - h = (f - g) + (g - h) by abel, norm_def, norm_def, norm_def]
    linarith [supNorm_add_le (f - g) (g - h), variation_add_le (f - g) (g - h)]
  dist_eq f g := by
    change ‖f - g‖ = ‖-f + g‖
    rw [show -f + g = -(f - g) by abel, norm_def, norm_def, supNorm_neg, variation_neg]
  edist_dist f g := rfl
  eq_of_dist_eq_zero {f g} h := by
    rw [norm_def] at h
    have hsup : (f - g).supNorm = 0 := by
      linarith [(f - g).supNorm_nonneg, (f - g).variation_nonneg]
    ext z
    have hz := (f - g).norm_apply_le_supNorm z
    rw [hsup, sub_apply, norm_le_zero_iff, sub_eq_zero] at hz
    exact hz
  norm_mul_le f g := norm_mul_le f g
  mul_comm := instCommRing.mul_comm

/-- Real module structure on `PlanarBV σ`. -/
instance instModuleReal : Module ℝ (PlanarBV σ) :=
  DFunLike.coe_injective.module ℝ
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun r f ↦ funext fun z ↦ by
      change (r • f) z = r • f z
      rw [real_smul_apply, Complex.real_smul])

/-- Complex module structure on `PlanarBV σ`. -/
instance instModuleComplex : Module ℂ (PlanarBV σ) :=
  DFunLike.coe_injective.module ℂ
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

/-- `ℂ`-algebra structure on `PlanarBV σ`. -/
instance instAlgebraComplex : Algebra ℂ (PlanarBV σ) where
  algebraMap :=
    { toFun := const, map_one' := rfl,
      map_mul' := fun _ _ ↦ ext fun _ ↦ rfl,
      map_zero' := rfl,
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl }
  commutes' _ _ := mul_comm _ _
  smul_def' α f := ext fun z ↦ by
    change α * f z = const α z * f z
    rw [const_apply]

/-- `ℝ`-algebra structure on `PlanarBV σ`. -/
instance instAlgebraReal : Algebra ℝ (PlanarBV σ) where
  algebraMap := RingHom.comp
    { toFun := const, map_one' := rfl,
      map_mul' := fun _ _ ↦ ext fun _ ↦ rfl,
      map_zero' := rfl,
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl }
    (algebraMap ℝ ℂ)
  commutes' _ _ := mul_comm _ _
  smul_def' r f := ext fun z ↦ by
    change (r : ℂ) * f z = const (r : ℂ) z * f z
    rw [const_apply]

/-- Scalar tower compatibility `ℝ → ℂ → PlanarBV σ`. -/
instance instIsScalarTower : IsScalarTower ℝ ℂ (PlanarBV σ) where
  smul_assoc r α f := ext fun z ↦ by
    change ((r : ℂ) * α) * f z = (r : ℂ) * (α * f z)
    ring

/-- `PlanarBV σ` is a normed `ℂ`-algebra. -/
instance instNormedAlgebraComplex : NormedAlgebra ℂ (PlanarBV σ) where
  norm_smul_le α f := by
    change (α • f).supNorm + (α • f).variation ≤ ‖α‖ * (f.supNorm + f.variation)
    rw [supNorm_smul, variation_smul, mul_add]

/-- `PlanarBV σ` is a normed `ℝ`-algebra. -/
instance instNormedAlgebraReal : NormedAlgebra ℝ (PlanarBV σ) where
  norm_smul_le r f := by
    change ‖r • f‖ ≤ ‖r‖ * ‖f‖
    rw [show r • f = (r : ℂ) • f from rfl, norm_smul, Complex.norm_real]

/-- On a nonempty domain `σ`, `‖(1 : PlanarBV σ)‖ = 1`. -/
instance instNormOneClass [Nonempty σ] : NormOneClass (PlanarBV σ) where
  norm_one := by
    rw [norm_def]
    have h1 : (1 : PlanarBV σ).supNorm = 1 := by
      simp [supNorm, show ⇑(1 : PlanarBV σ) = fun _ ↦ (1 : ℂ) from rfl, eSupNorm_const]
    have h2 : (1 : PlanarBV σ).variation = 0 := variation_const 1
    linarith

/-- Complex conjugation involution on `PlanarBV σ`. -/
instance instStarRing : StarRing (PlanarBV σ) where
  star f := ⟨fun z ↦ starRingEnd ℂ (f z), by
    rw [MemPlanarBV, eBVNorm_def, ePlanarVar_conj]
    have hs : eSupNorm (fun z : σ ↦ starRingEnd ℂ (f z)) = eSupNorm (f : σ → ℂ) := by
      simp [eSupNorm]
    rw [hs, ← eBVNorm_def]
    exact f.memPlanarBV⟩
  star_involutive f := ext fun z ↦ by
    change starRingEnd ℂ (starRingEnd ℂ (f z)) = f z
    exact Complex.conj_conj (f z)
  star_mul f g := ext fun z ↦ by
    change starRingEnd ℂ (f z * g z) = starRingEnd ℂ (g z) * starRingEnd ℂ (f z)
    rw [map_mul, mul_comm]
  star_add f g := ext fun z ↦ by
    change starRingEnd ℂ (f z + g z) = starRingEnd ℂ (f z) + starRingEnd ℂ (g z)
    exact map_add (starRingEnd ℂ) (f z) (g z)

@[simp, grind =]
theorem star_apply (f : PlanarBV σ) (z : σ) : (star f) z = starRingEnd ℂ (f z) := rfl

@[simp, grind =]
theorem supNorm_star (f : PlanarBV σ) : (star f).supNorm = f.supNorm := by
  rw [supNorm_def, supNorm_def]
  change (eSupNorm (fun z : σ ↦ starRingEnd ℂ (f z))).toReal = (eSupNorm (f : σ → ℂ)).toReal
  simp [eSupNorm]

@[simp, grind =]
theorem variation_star (f : PlanarBV σ) : (star f).variation = f.variation := by
  rw [variation_def, variation_def]
  change (ePlanarVar (fun z : σ ↦ starRingEnd ℂ (f z))).toReal = (ePlanarVar (f : σ → ℂ)).toReal
  rw [ePlanarVar_conj]

/-- Complex conjugation on `PlanarBV σ` is isometric. -/
instance instNormedStarGroup : NormedStarGroup (PlanarBV σ) where
  norm_star_le f := by
    change (star f).supNorm + (star f).variation ≤ f.supNorm + f.variation
    rw [supNorm_star, variation_star]

/-- Conjugate-linear compatibility of `star` with `ℂ`-scalar multiplication on `PlanarBV σ`. -/
instance instStarModule : StarModule ℂ (PlanarBV σ) where
  star_smul α f := ext fun z ↦ by
    change starRingEnd ℂ (α * f z) = star α * starRingEnd ℂ (f z)
    rw [map_mul]; rfl

/-- Canonical `ℂ`-algebra homomorphism forgetting the BV bound `PlanarBV σ →ₐ[ℂ] (σ → ℂ)`. -/
def coeAlgHom (σ : Set ℂ) : PlanarBV σ →ₐ[ℂ] (σ → ℂ) where
  toFun f := f
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' α := funext fun z ↦ by
    change const α z = α
    rfl

@[simp, grind =]
theorem coeAlgHom_apply (f : PlanarBV σ) : coeAlgHom σ f = ⇑f := rfl

end PlanarBV

/-- The real normed commutative algebra `BV_ℝ(σ)` of real-valued functions `f : σ → ℝ` of bounded
planar variation. -/
structure PlanarBVReal (σ : Set ℂ) where
  /-- Underlying real-valued function `σ → ℝ`. -/
  toFun : σ → ℝ
  /-- Proof that `(z ↦ (toFun z : ℂ))` belongs to `BV(σ)`. -/
  memPlanarBV' : MemPlanarBV (fun z ↦ (toFun z : ℂ))

namespace PlanarBVReal

variable {σ : Set ℂ}

/-- Coercion of `PlanarBVReal σ` to functions `σ → ℝ`. -/
instance instFunLike : DFunLike (PlanarBVReal σ) σ (fun _ ↦ ℝ) where
  coe := PlanarBVReal.toFun
  coe_injective := fun f g h ↦ by cases f; cases g; congr

@[ext]
theorem ext {f g : PlanarBVReal σ} (h : ∀ z : σ, f z = g z) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem mk_apply (f : σ → ℝ) (hf : MemPlanarBV (fun z ↦ (f z : ℂ))) (z : σ) :
    (⟨f, hf⟩ : PlanarBVReal σ) z = f z := rfl

/-- Underlying embedding of `PlanarBVReal σ` into `PlanarBV σ` by complexify-codomain coercion. -/
def toPlanarBVFun (f : PlanarBVReal σ) : PlanarBV σ :=
  ⟨fun z ↦ (f z : ℂ), f.memPlanarBV'⟩

@[simp, grind =]
theorem toPlanarBVFun_apply (f : PlanarBVReal σ) (z : σ) :
    toPlanarBVFun f z = (f z : ℂ) := rfl

theorem toPlanarBVFun_injective : Function.Injective (toPlanarBVFun (σ := σ)) := by
  intro f g h
  ext z
  exact Complex.ofReal_injective (DFunLike.congr_fun h z)

/-- Real-valued uniform supremum norm `‖f‖_∞` of `f : PlanarBVReal σ`. -/
def supNorm (f : PlanarBVReal σ) : ℝ := (toPlanarBVFun f).supNorm

/-- Real-valued planar total variation `var(f, σ)` of `f : PlanarBVReal σ`. -/
def variation (f : PlanarBVReal σ) : ℝ := (toPlanarBVFun f).variation

/-- Constant real-valued function in `PlanarBVReal σ`. -/
def const (c : ℝ) : PlanarBVReal σ :=
  ⟨fun _ ↦ c, (PlanarBV.const (c : ℂ)).memPlanarBV⟩

@[simp, grind =]
theorem const_apply (c : ℝ) (z : σ) : const c z = c := rfl

instance instZero : Zero (PlanarBVReal σ) := ⟨const 0⟩
instance instOne : One (PlanarBVReal σ) := ⟨const 1⟩
instance instAdd : Add (PlanarBVReal σ) where
  add f g := ⟨⇑f + ⇑g, by
    have heq : (fun z ↦ ((⇑f + ⇑g) z : ℂ)) = ⇑(toPlanarBVFun f + toPlanarBVFun g) :=
      funext fun z ↦ by simp [Complex.ofReal_add]
    rw [heq]
    exact (toPlanarBVFun f + toPlanarBVFun g).memPlanarBV⟩
instance instNeg : Neg (PlanarBVReal σ) where
  neg f := ⟨-⇑f, by
    have heq : (fun z ↦ ((-⇑f) z : ℂ)) = ⇑(-toPlanarBVFun f) :=
      funext fun z ↦ by simp
    rw [heq]
    exact (-toPlanarBVFun f).memPlanarBV⟩
instance instSub : Sub (PlanarBVReal σ) := ⟨fun f g ↦ f + -g⟩
instance instMul : Mul (PlanarBVReal σ) where
  mul f g := ⟨⇑f * ⇑g, by
    have heq : (fun z ↦ ((⇑f * ⇑g) z : ℂ)) = ⇑(toPlanarBVFun f * toPlanarBVFun g) :=
      funext fun z ↦ by simp [Complex.ofReal_mul]
    rw [heq]
    exact (toPlanarBVFun f * toPlanarBVFun g).memPlanarBV⟩
instance instSMulReal : SMul ℝ (PlanarBVReal σ) where
  smul r f := ⟨r • ⇑f, by
    have heq : (fun z ↦ ((r • ⇑f) z : ℂ)) = ⇑(r • toPlanarBVFun f) :=
      funext fun z ↦ by simp [Complex.ofReal_mul]
    rw [heq]
    exact (r • toPlanarBVFun f).memPlanarBV⟩
instance instSMulNat : SMul ℕ (PlanarBVReal σ) := ⟨fun n f ↦ (n : ℝ) • f⟩
instance instSMulInt : SMul ℤ (PlanarBVReal σ) := ⟨fun n f ↦ (n : ℝ) • f⟩
instance instNatCast : NatCast (PlanarBVReal σ) := ⟨fun n ↦ const n⟩
instance instIntCast : IntCast (PlanarBVReal σ) := ⟨fun n ↦ const n⟩
instance instPow : Pow (PlanarBVReal σ) ℕ := ⟨fun f n ↦ npowRec n f⟩

@[simp, grind =] theorem zero_apply (z : σ) : (0 : PlanarBVReal σ) z = 0 := rfl
@[simp, grind =] theorem one_apply (z : σ) : (1 : PlanarBVReal σ) z = 1 := rfl
@[simp, grind =] theorem add_apply (f g : PlanarBVReal σ) (z : σ) : (f + g) z = f z + g z := rfl
@[simp, grind =] theorem neg_apply (f : PlanarBVReal σ) (z : σ) : (-f) z = -f z := rfl
@[simp, grind =] theorem sub_apply (f g : PlanarBVReal σ) (z : σ) : (f - g) z = f z - g z := rfl
@[simp, grind =] theorem mul_apply (f g : PlanarBVReal σ) (z : σ) : (f * g) z = f z * g z := rfl
@[simp, grind =] theorem smul_apply (r : ℝ) (f : PlanarBVReal σ) (z : σ) :
    (r • f) z = r * f z := rfl
@[simp, grind =] theorem nsmul_apply (n : ℕ) (f : PlanarBVReal σ) (z : σ) :
    (n • f) z = (n : ℝ) * f z := rfl
@[simp, grind =] theorem zsmul_apply (n : ℤ) (f : PlanarBVReal σ) (z : σ) :
    (n • f) z = (n : ℝ) * f z := rfl
@[simp, grind =] theorem natCast_apply (n : ℕ) (z : σ) : (n : PlanarBVReal σ) z = n := rfl
@[simp, grind =] theorem intCast_apply (n : ℤ) (z : σ) : (n : PlanarBVReal σ) z = n := rfl

@[simp, grind =]
theorem pow_apply (f : PlanarBVReal σ) (n : ℕ) (z : σ) : (f ^ n) z = f z ^ n := by
  induction n with
  | zero => change (1 : PlanarBVReal σ) z = f z ^ 0; simp
  | succ k ih => change (f ^ k * f) z = f z ^ (k + 1); rw [mul_apply, ih, pow_succ]

/-- Commutative ring structure on `PlanarBVReal σ`. -/
instance instCommRing : CommRing (PlanarBVReal σ) :=
  DFunLike.coe_injective.commRing _ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun n f ↦ funext fun z ↦ by rw [nsmul_apply, Pi.smul_apply, nsmul_eq_mul])
    (fun n f ↦ funext fun z ↦ by rw [zsmul_apply, Pi.smul_apply, zsmul_eq_mul])
    (fun f n ↦ funext (pow_apply f n)) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Norm `‖f‖ = f.supNorm + f.variation` on `PlanarBVReal σ`. -/
instance instNorm : Norm (PlanarBVReal σ) where
  norm f := f.supNorm + f.variation

theorem norm_def (f : PlanarBVReal σ) : ‖f‖ = f.supNorm + f.variation := rfl

theorem toPlanarBVFun_add (f g : PlanarBVReal σ) :
    toPlanarBVFun (f + g) = toPlanarBVFun f + toPlanarBVFun g := by
  ext z
  change (((f + g) z : ℝ) : ℂ) = (f z : ℂ) + (g z : ℂ)
  rw [add_apply, Complex.ofReal_add]

theorem toPlanarBVFun_sub (f g : PlanarBVReal σ) :
    toPlanarBVFun (f - g) = toPlanarBVFun f - toPlanarBVFun g := by
  ext z
  change (((f - g) z : ℝ) : ℂ) = (f z : ℂ) - (g z : ℂ)
  rw [sub_apply, Complex.ofReal_sub]

theorem toPlanarBVFun_mul (f g : PlanarBVReal σ) :
    toPlanarBVFun (f * g) = toPlanarBVFun f * toPlanarBVFun g := by
  ext z
  change (((f * g) z : ℝ) : ℂ) = (f z : ℂ) * (g z : ℂ)
  rw [mul_apply, Complex.ofReal_mul]

theorem toPlanarBVFun_smul (r : ℝ) (f : PlanarBVReal σ) :
    toPlanarBVFun (r • f) = r • toPlanarBVFun f := by
  ext z
  change (((r • f) z : ℝ) : ℂ) = (r : ℂ) * (f z : ℂ)
  rw [smul_apply, Complex.ofReal_mul]

/-- Normed commutative ring structure on `PlanarBVReal σ`. -/
instance instNormedCommRing : NormedCommRing (PlanarBVReal σ) where
  __ := instCommRing
  dist f g := ‖f - g‖
  dist_self f := by
    change ‖toPlanarBVFun (f - f)‖ = 0
    rw [toPlanarBVFun_sub, sub_self, norm_zero]
  dist_comm f g := by
    change ‖toPlanarBVFun (f - g)‖ = ‖toPlanarBVFun (g - f)‖
    rw [toPlanarBVFun_sub, toPlanarBVFun_sub, norm_sub_rev]
  dist_triangle f g h := by
    change ‖toPlanarBVFun (f - h)‖ ≤ ‖toPlanarBVFun (f - g)‖ + ‖toPlanarBVFun (g - h)‖
    rw [toPlanarBVFun_sub, toPlanarBVFun_sub, toPlanarBVFun_sub]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  dist_eq f g := by
    change ‖toPlanarBVFun (f - g)‖ = ‖toPlanarBVFun (-f + g)‖
    rw [show -f + g = -(f - g) by abel, toPlanarBVFun_sub,
      show toPlanarBVFun (-(f - g)) = -(toPlanarBVFun f - toPlanarBVFun g) by
        ext z
        change (((-(f - g)) z : ℝ) : ℂ) = -((f z : ℂ) - (g z : ℂ))
        rw [neg_apply, sub_apply, Complex.ofReal_neg, Complex.ofReal_sub],
      norm_neg]
  edist_dist f g := rfl
  eq_of_dist_eq_zero {f g} h := by
    change ‖toPlanarBVFun (f - g)‖ = 0 at h
    rw [toPlanarBVFun_sub, norm_eq_zero, sub_eq_zero] at h
    exact toPlanarBVFun_injective h
  norm_mul_le f g := by
    change ‖toPlanarBVFun (f * g)‖ ≤ ‖toPlanarBVFun f‖ * ‖toPlanarBVFun g‖
    rw [toPlanarBVFun_mul]
    exact PlanarBV.norm_mul_le _ _
  mul_comm := instCommRing.mul_comm

/-- Real module structure on `PlanarBVReal σ`. -/
instance instModuleReal : Module ℝ (PlanarBVReal σ) :=
  DFunLike.coe_injective.module ℝ
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

/-- `ℝ`-algebra structure on `PlanarBVReal σ`. -/
instance instAlgebraReal : Algebra ℝ (PlanarBVReal σ) where
  algebraMap :=
    { toFun := const, map_one' := rfl,
      map_mul' := fun _ _ ↦ ext fun _ ↦ rfl,
      map_zero' := rfl,
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl }
  commutes' _ _ := mul_comm _ _
  smul_def' r f := ext fun z ↦ by
    change r * f z = const r z * f z
    rw [const_apply]

/-- `PlanarBVReal σ` is a normed `ℝ`-algebra. -/
instance instNormedAlgebraReal : NormedAlgebra ℝ (PlanarBVReal σ) where
  norm_smul_le r f := by
    change ‖toPlanarBVFun (r • f)‖ ≤ ‖r‖ * ‖toPlanarBVFun f‖
    rw [toPlanarBVFun_smul, norm_smul]

/-- On a nonempty domain `σ`, `‖(1 : PlanarBVReal σ)‖ = 1`. -/
instance instNormOneClass [Nonempty σ] : NormOneClass (PlanarBVReal σ) where
  norm_one := by
    have h1 : toPlanarBVFun (1 : PlanarBVReal σ) = 1 := by
      ext z
      change ((1 : PlanarBVReal σ) z : ℂ) = (1 : ℂ)
      rw [one_apply, Complex.ofReal_one]
    change ‖toPlanarBVFun (1 : PlanarBVReal σ)‖ = 1
    rw [h1, norm_one]

/-- Isometric `ℝ`-linear embedding of `PlanarBVReal σ` into `PlanarBV σ`. -/
def toPlanarBV : PlanarBVReal σ →ₗᵢ[ℝ] PlanarBV σ where
  toFun := toPlanarBVFun
  map_add' := toPlanarBVFun_add
  map_smul' := toPlanarBVFun_smul
  norm_map' _ := rfl

/-- Unital ring homomorphism embedding `PlanarBVReal σ` into `PlanarBV σ`. -/
def toPlanarBVRingHom : PlanarBVReal σ →+* PlanarBV σ where
  toFun := toPlanarBVFun
  map_one' := by
    ext z
    change ((1 : PlanarBVReal σ) z : ℂ) = (1 : ℂ)
    rw [one_apply, Complex.ofReal_one]
  map_mul' := toPlanarBVFun_mul
  map_zero' := by
    ext z
    change ((0 : PlanarBVReal σ) z : ℂ) = (0 : ℂ)
    rw [zero_apply, Complex.ofReal_zero]
  map_add' := toPlanarBVFun_add

@[simp, grind =]
theorem toPlanarBV_apply (f : PlanarBVReal σ) (z : σ) :
    (toPlanarBV f) z = (f z : ℂ) := rfl

@[simp, grind =]
theorem toPlanarBVRingHom_apply (f : PlanarBVReal σ) (z : σ) :
    (toPlanarBVRingHom f) z = (f z : ℂ) := rfl

@[simp, grind =]
theorem supNorm_toPlanarBV (f : PlanarBVReal σ) : (toPlanarBV f).supNorm = f.supNorm := rfl

@[simp, grind =]
theorem variation_toPlanarBV (f : PlanarBVReal σ) : (toPlanarBV f).variation = f.variation := rfl

end PlanarBVReal

namespace PlanarBV

variable {σ : Set ℂ}

/-- Real part `Re f : PlanarBVReal σ` of `f : PlanarBV σ`. -/
def reBV (f : PlanarBV σ) : PlanarBVReal σ where
  toFun z := (f z).re
  memPlanarBV' := by
    rw [memPlanarBV_iff_lt_top]
    have hs : eSupNorm (fun z : σ ↦ (((f z).re : ℝ) : ℂ)) ≤ eSupNorm (f : σ → ℂ) := by
      refine eSupNorm_le_iff.mpr fun z ↦ ?_
      have hre : (‖((f z).re : ℂ)‖₊ : ℝ≥0∞) ≤ (‖f z‖₊ : ℝ≥0∞) := by
        exact_mod_cast Complex.abs_re_le_norm (f z)
      exact hre.trans (coe_nnnorm_le_eSupNorm (f : σ → ℂ) z)
    have hv : ePlanarVar (fun z : σ ↦ (((f z).re : ℝ) : ℂ)) ≤ ePlanarVar (f : σ → ℂ) := by
      refine ePlanarVar_le_iff.mpr fun S hS ↦ ?_
      exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (cvar_re_le f S)
        (Nat.cast_nonneg _))).trans (ofReal_cvar_div_vf_le_ePlanarVar (f : σ → ℂ) hS)
    exact ⟨hs.trans_lt (memPlanarBV_iff_lt_top.mp f.memPlanarBV).1,
      hv.trans_lt (memPlanarBV_iff_lt_top.mp f.memPlanarBV).2⟩

/-- Imaginary part `Im f : PlanarBVReal σ` of `f : PlanarBV σ`. -/
def imBV (f : PlanarBV σ) : PlanarBVReal σ where
  toFun z := (f z).im
  memPlanarBV' := by
    rw [memPlanarBV_iff_lt_top]
    have hs : eSupNorm (fun z : σ ↦ (((f z).im : ℝ) : ℂ)) ≤ eSupNorm (f : σ → ℂ) := by
      refine eSupNorm_le_iff.mpr fun z ↦ ?_
      have him : (‖((f z).im : ℂ)‖₊ : ℝ≥0∞) ≤ (‖f z‖₊ : ℝ≥0∞) := by
        exact_mod_cast Complex.abs_im_le_norm (f z)
      exact him.trans (coe_nnnorm_le_eSupNorm (f : σ → ℂ) z)
    have hv : ePlanarVar (fun z : σ ↦ (((f z).im : ℝ) : ℂ)) ≤ ePlanarVar (f : σ → ℂ) := by
      refine ePlanarVar_le_iff.mpr fun S hS ↦ ?_
      exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (cvar_im_le f S)
        (Nat.cast_nonneg _))).trans (ofReal_cvar_div_vf_le_ePlanarVar (f : σ → ℂ) hS)
    exact ⟨hs.trans_lt (memPlanarBV_iff_lt_top.mp f.memPlanarBV).1,
      hv.trans_lt (memPlanarBV_iff_lt_top.mp f.memPlanarBV).2⟩

@[simp, grind =]
theorem reBV_apply (f : PlanarBV σ) (z : σ) : f.reBV z = (f z).re := rfl

@[simp, grind =]
theorem imBV_apply (f : PlanarBV σ) (z : σ) : f.imBV z = (f z).im := rfl

/-- Decomposition `f = Re f + i Im f` in `PlanarBV σ`. -/
theorem reBV_add_I_smul_imBV (f : PlanarBV σ) :
    f.reBV.toPlanarBV + Complex.I • f.imBV.toPlanarBV = f := by
  ext z
  change (f.reBV.toPlanarBV z : ℂ) + (Complex.I • f.imBV.toPlanarBV z : ℂ) = f z
  rw [PlanarBVReal.toPlanarBV_apply, PlanarBVReal.toPlanarBV_apply,
    reBV_apply, imBV_apply, smul_eq_mul, mul_comm Complex.I, Complex.re_add_im]

end PlanarBV

/-- A function `f : σ → ℂ` belongs to `BV(σ)` iff both its real and imaginary parts do. -/
theorem memPlanarBV_iff_re_and_im {σ : Set ℂ} {f : σ → ℂ} :
    MemPlanarBV f ↔
      MemPlanarBV (fun z ↦ ((f z).re : ℂ)) ∧ MemPlanarBV (fun z ↦ ((f z).im : ℂ)) := by
  refine ⟨fun hf ↦ ⟨(PlanarBV.reBV ⟨f, hf⟩).memPlanarBV', (PlanarBV.imBV ⟨f, hf⟩).memPlanarBV'⟩,
    fun ⟨hre, him⟩ ↦ ?_⟩
  let g : PlanarBV σ := ⟨fun z ↦ ((f z).re : ℂ), hre⟩ + Complex.I • ⟨fun z ↦ ((f z).im : ℂ), him⟩
  have hg : (g : σ → ℂ) = f := funext fun z ↦ by
    change ((f z).re : ℂ) + Complex.I * ((f z).im : ℂ) = f z
    rw [mul_comm Complex.I, Complex.re_add_im]
  exact hg ▸ g.memPlanarBV

end

end Papers.arxiv_2206_00986
