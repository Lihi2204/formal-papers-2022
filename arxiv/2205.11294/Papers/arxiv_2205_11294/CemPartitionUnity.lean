module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Mai, Siu Wun Cheung, Jun Sur Richard
   Park, "Constraint Energy Minimizing Generalized Multiscale Finite Element Method for
   multi-continuum Richards equations", arXiv:2205.11294 (v1), https://arxiv.org/abs/2205.11294,
   DOI: https://doi.org/10.1016/j.jcp.2023.111915. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11294.BilinearForms
public import Papers.arxiv_2205_11294.RectangularMesh

import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Subdomain Operators and Coarse-Grid Multilinear Partition of Unity

Formalizes coarse-grid subdomain restriction and zero-extension operators on multi-continuum
Sobolev and $L^2$ spaces, together with the tensor-product piecewise multilinear nodal partition
of unity $\{\chi_k\}_{k=1}^{N_v}$ on `CartesianBoxGrid` and uniform positive lower and upper
bounds on $\sum_k |\nabla \chi_k(x)|^2$ (`arXiv:2205.11294v1`, Section 4.1) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2205_11294.restrictMultiContinuumL`,
  `Papers.arxiv_2205_11294.extendMultiContinuumByZeroL`,
  `Papers.arxiv_2205_11294.localMultiContinuumValueL`,
  `Papers.arxiv_2205_11294.restrictMultiContinuumL2L`: subdomain restriction, zero-extension,
  and value inclusion operators on $\mathbf{V}(D)$ and $[L^2(D)]^N$.
- `Papers.arxiv_2205_11294.CartesianBoxGrid.VertexIndex`,
  `Papers.arxiv_2205_11294.coarseHat1D`,
  `Papers.arxiv_2205_11294.coarseVertexHat`,
  `Papers.arxiv_2205_11294.sum_coarseVertexHat_eq_one_of_mem_cellBox`: coarse-grid vertices and
  multilinear nodal partition of unity $\{\chi_k\}$.
- `Papers.arxiv_2205_11294.coarseGradSumSq`,
  `Papers.arxiv_2205_11294.coarseGradLowerBound`,
  `Papers.arxiv_2205_11294.coarseGradUpperBound`,
  `Papers.arxiv_2205_11294.coarseGradSumSq_bounds_of_mem_cellBox`: measurability and uniform
  cellwise bounds on $\sum_k |\nabla \chi_k(x)|^2$.

## Source correspondence

- `CEM_Multicontinuum_Richards_Eqs.tex` (`arXiv:2205.11294v1`),
  Section 4.1 (, lines 809--860): subdomain spaces $\mathbf{V}(D)$ and
  $\mathbf{V}_0(D)$, and coarse-grid partition of unity $\{\chi_k\}_{k=1}^{N_v}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_11294

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Subdomain Restriction, Zero-Extension, and Local Value Operators -/

section SubdomainOperators

private def mapPiLp2L {N : ℕ} {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X →L[ℝ] Y) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) :
    PiLp 2 (fun _ : Fin N ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin N ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ f (v i))
      map_add' := fun u v ↦ PiLp.ext fun i ↦ map_add f (u i) (v i)
      map_smul' := fun c u ↦ PiLp.ext fun i ↦ map_smul f c (u i) }
    1 fun v ↦ le_of_sq_le_sq (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, one_mul, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hf (v i)) 2)
      (mul_nonneg zero_le_one (norm_nonneg v))

variable {d N : ℕ} {D U Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Coordinatewise Sobolev restriction $\mathbf{V}(\Omega) \to \mathbf{V}(D)$ on $D \le \Omega$. -/
def restrictMultiContinuumL (hD : D ≤ Ω) :
    MultiContinuumSpace N Ω →L[ℝ] LocalContinuumSpace N D :=
  mapPiLp2L ((TauCeti.W1p.restrictL hD).comp
    (TauCeti.w1p0Submodule (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2).toSubmodule.subtypeL)
    fun x ↦ (TauCeti.W1p.norm_restrictL_le hD x.1).trans_eq (Submodule.norm_coe x)

/-- Definitional unfolding of `restrictMultiContinuumL`. -/
theorem restrictMultiContinuumL_def (hD : D ≤ Ω) (v : MultiContinuumSpace N Ω) :
    restrictMultiContinuumL hD v = WithLp.toLp 2 (fun i ↦
      TauCeti.W1p.restrictL hD ((v i : RichardsSpace Ω) : TauCeti.W1p volume Ω 2)) := by rfl

/-- Coordinatewise evaluation of `restrictMultiContinuumL`. -/
@[simp, grind =]
theorem restrictMultiContinuumL_apply (hD : D ≤ Ω) (v : MultiContinuumSpace N Ω) (i : Fin N) :
    restrictMultiContinuumL hD v i =
      TauCeti.W1p.restrictL hD ((v i : RichardsSpace Ω) : TauCeti.W1p volume Ω 2) := by rfl

/-- Coordinatewise zero-extension $\mathbf{V}_0(D) \to \mathbf{V}(\Omega)$ on $D \le \Omega$. -/
def extendMultiContinuumByZeroL (hD : D ≤ Ω) :
    MultiContinuumSpace N D →L[ℝ] MultiContinuumSpace N Ω :=
  mapPiLp2L (TauCeti.W1p0.extendByZeroL hD) fun x ↦ (TauCeti.W1p0.norm_extendByZeroL hD x).le

/-- Definitional unfolding of `extendMultiContinuumByZeroL`. -/
theorem extendMultiContinuumByZeroL_def (hD : D ≤ Ω) (v : MultiContinuumSpace N D) :
    extendMultiContinuumByZeroL hD v =
      WithLp.toLp 2 (fun i ↦ TauCeti.W1p0.extendByZeroL hD (v i)) := by rfl

/-- Coordinatewise evaluation of `extendMultiContinuumByZeroL`. -/
@[simp, grind =]
theorem extendMultiContinuumByZeroL_apply (hD : D ≤ Ω) (v : MultiContinuumSpace N D) (i : Fin N) :
    extendMultiContinuumByZeroL hD v i = TauCeti.W1p0.extendByZeroL hD (v i) := by rfl

/-- Isometric property of `extendMultiContinuumByZeroL`. -/
@[simp, grind =]
theorem norm_extendMultiContinuumByZeroL (hD : D ≤ Ω) (v : MultiContinuumSpace N D) :
    ‖extendMultiContinuumByZeroL hD v‖ = ‖v‖ := by
  have hsq : ‖extendMultiContinuumByZeroL hD v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  nlinarith [norm_nonneg (extendMultiContinuumByZeroL hD v), norm_nonneg v]

/-- Restricting a zero-extended field back to its own subdomain recovers its components. -/
@[grind =]
theorem restrictMultiContinuumL_extendMultiContinuumByZeroL_self (hD : D ≤ Ω)
    (u : MultiContinuumSpace N D) (i : Fin N) :
    restrictMultiContinuumL hD (extendMultiContinuumByZeroL hD u) i =
      ((u i : RichardsSpace D) : TauCeti.W1p volume D 2) := by
  simp [TauCeti.W1p0.restrictL_extendByZeroL]

/-- Zero-extension from $D$ restricted to a disjoint open set $U \le \Omega$ vanishes. -/
theorem restrictMultiContinuumL_extendMultiContinuumByZeroL_eq_zero_of_disjoint
    (hD : D ≤ Ω) (hU : U ≤ Ω) (hdisj : Disjoint U D) (u : MultiContinuumSpace N D) :
    restrictMultiContinuumL hU (extendMultiContinuumByZeroL hD u) = 0 := by
  ext i; simp [restrictL_extendByZeroL_eq_zero_of_disjoint hD hU hdisj (u i)]

/-- Continuous linear coordinatewise value inclusion $\mathbf{V}(D) \to [L^2(D)]^N$. -/
def localMultiContinuumValueL : LocalContinuumSpace N D →L[ℝ] MultiContinuumL2 N D :=
  mapPiLp2L TauCeti.W1p.valueL fun x ↦ by
    rw [TauCeti.W1p.valueL_apply]; exact TauCeti.W1p.norm_value_le x

/-- Definitional unfolding of `localMultiContinuumValueL`. -/
theorem localMultiContinuumValueL_def (v : LocalContinuumSpace N D) :
    localMultiContinuumValueL v = WithLp.toLp 2 (fun i ↦ TauCeti.W1p.value (v i)) := by
  ext i : 1; simp [localMultiContinuumValueL, mapPiLp2L, TauCeti.W1p.valueL_apply]

/-- Coordinatewise evaluation of `localMultiContinuumValueL`. -/
@[simp, grind =]
theorem localMultiContinuumValueL_apply (v : LocalContinuumSpace N D) (i : Fin N) :
    localMultiContinuumValueL v i = TauCeti.W1p.value (v i) := by
  simp [localMultiContinuumValueL_def]

/-- Injectivity of `localMultiContinuumValueL` on $\mathbf{V}(D) = [H^1(D)]^N$. -/
theorem localMultiContinuumValueL_injective :
    Function.Injective (localMultiContinuumValueL (N := N) (D := D)) := fun _ _ huv ↦
  PiLp.ext fun i ↦ TauCeti.W1p.ext_value (by simpa using congrArg (fun w ↦ w i) huv)

/-- Coordinatewise $L^2$ restriction $[L^2(\Omega)]^N \to [L^2(D)]^N$ on $D \le \Omega$. -/
def restrictMultiContinuumL2L (hD : D ≤ Ω) : MultiContinuumL2 N Ω →L[ℝ] MultiContinuumL2 N D :=
  let hmeas : (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict D ≤
      (1 : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω := by
    simpa only [one_smul] using Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hD)
  mapPiLp2L (Lp.LpToLpOfMeasureLeSMul (by simp) hmeas) fun x ↦ by
    rw [Lp.norm_def, Lp.norm_def]; refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top x) ?_
    rw [eLpNorm_congr_ae (Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hmeas x)]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hD))

/-- Almost-everywhere agreement of `restrictMultiContinuumL2L` on $D \le \Omega$. -/
theorem restrictMultiContinuumL2L_coeFn_ae (hD : D ≤ Ω) (v : MultiContinuumL2 N Ω) (i : Fin N) :
    (restrictMultiContinuumL2L hD v i : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D]
      (v i : EuclideanSpace ℝ (Fin d) → ℝ) :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (by simp)
    (by simpa only [one_smul] using
      Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hD)) (v i)

/-- Compatibility between `restrictMultiContinuumL2L` and `restrictMultiContinuumL`. -/
@[simp, grind =]
theorem restrictMultiContinuumL2L_multiContinuumValueL (hD : D ≤ Ω)
    (v : MultiContinuumSpace N Ω) :
    restrictMultiContinuumL2L hD (multiContinuumValueL N Ω v) =
      localMultiContinuumValueL (restrictMultiContinuumL hD v) := by
  ext i : 1; apply Lp.ext
  filter_upwards [restrictMultiContinuumL2L_coeFn_ae hD (multiContinuumValueL N Ω v) i,
    TauCeti.W1p.value_restrictL_ae hD (v i).1] with x hx1 hx2
  rw [hx1, multiContinuumValueL_apply, localMultiContinuumValueL_apply,
    restrictMultiContinuumL_apply, hx2]

end SubdomainOperators

/-! ### 2. Coarse-Grid Bilinear Partition of Unity and Spectral Weight -/

section CoarsePartitionOfUnity

variable {d : ℕ} {a b : Fin d → ℝ}

/-- Multi-index type `∀ r : Fin d, Fin (G.cells r + 1)` indexing the $N_v$ coarse-grid vertices. -/
abbrev CartesianBoxGrid.VertexIndex (G : CartesianBoxGrid d a b) : Type :=
  ∀ r : Fin d, Fin (G.cells r + 1)

/-- Total vertex count `Fintype.card G.VertexIndex = ∏ r, (G.cells r + 1)`. -/
theorem CartesianBoxGrid.card_vertexIndex (G : CartesianBoxGrid d a b) :
    Fintype.card G.VertexIndex = ∏ r : Fin d, (G.cells r + 1) := by simp [VertexIndex]

/-- One-dimensional piecewise linear nodal hat function along coordinate `r` at knot `k`. -/
def coarseHat1D (G : CartesianBoxGrid d a b) (r : Fin d) (k : Fin (G.cells r + 1)) (s : ℝ) : ℝ :=
  (if s = G.knot r k then 1 else 0) + ∑ j : Fin (G.cells r),
    if s ∈ Ioo (G.knot r j.castSucc) (G.knot r j.succ) then
      if k = j.castSucc then
        (G.knot r j.succ - s) / (G.knot r j.succ - G.knot r j.castSucc)
      else if k = j.succ then
        (s - G.knot r j.castSucc) / (G.knot r j.succ - G.knot r j.castSucc)
      else 0
    else 0

/-- Definitional unfolding of `coarseHat1D`. -/
theorem coarseHat1D_def (G : CartesianBoxGrid d a b) (r : Fin d) (k : Fin (G.cells r + 1))
    (s : ℝ) : coarseHat1D G r k s = (if s = G.knot r k then 1 else 0) + ∑ j : Fin (G.cells r),
      if s ∈ Ioo (G.knot r j.castSucc) (G.knot r j.succ) then
        if k = j.castSucc then
          (G.knot r j.succ - s) / (G.knot r j.succ - G.knot r j.castSucc)
        else if k = j.succ then
          (s - G.knot r j.castSucc) / (G.knot r j.succ - G.knot r j.castSucc)
        else 0
      else 0 := by rfl

/-- Explicit affine formula for `coarseHat1D` on each open cell interval. -/
theorem coarseHat1D_eq_on_Ioo (G : CartesianBoxGrid d a b) (r : Fin d) (j : Fin (G.cells r))
    (k : Fin (G.cells r + 1)) {s : ℝ} (hs : s ∈ Ioo (G.knot r j.castSucc) (G.knot r j.succ)) :
    coarseHat1D G r k s =
      if k = j.castSucc then
        (G.knot r j.succ - s) / (G.knot r j.succ - G.knot r j.castSucc)
      else if k = j.succ then
        (s - G.knot r j.castSucc) / (G.knot r j.succ - G.knot r j.castSucc)
      else 0 := by
  rw [coarseHat1D_def]
  have hsk : s ≠ G.knot r k := fun heq ↦ by
    rw [heq] at hs
    have h1 := (G.knot_strictMono r).lt_iff_lt.mp hs.1
    have h2 := (G.knot_strictMono r).lt_iff_lt.mp hs.2
    rw [Fin.lt_def] at h1 h2; simp at h1 h2; omega
  rw [ite_eq_right_iff.mpr fun h ↦ (hsk h).elim, zero_add, Finset.sum_eq_single j]
  · simp [hs]
  · intro j' _ hj'; refine ite_eq_right_iff.mpr fun hs' ↦ False.elim ?_
    rcases lt_trichotomy j' j with hlt | rfl | hgt
    · linarith [(G.knot_strictMono r).monotone (Fin.succ_le_castSucc_iff.mpr hlt), hs'.2, hs.1]
    · exact hj' rfl
    · linarith [(G.knot_strictMono r).monotone (Fin.succ_le_castSucc_iff.mpr hgt), hs.2, hs'.1]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Bounds $0 \le \mathrm{coarseHat1D}\,G\,r\,k\,s \le 1$ on every open cell interval. -/
theorem coarseHat1D_bounds_of_mem_Ioo (G : CartesianBoxGrid d a b) (r : Fin d)
    (j : Fin (G.cells r)) (k : Fin (G.cells r + 1)) {s : ℝ}
    (hs : s ∈ Ioo (G.knot r j.castSucc) (G.knot r j.succ)) :
    0 ≤ coarseHat1D G r k s ∧ coarseHat1D G r k s ≤ 1 := by
  have hden : 0 < G.knot r j.succ - G.knot r j.castSucc :=
    sub_pos.mpr (G.knot_strictMono r j.castSucc_lt_succ)
  rw [coarseHat1D_eq_on_Ioo G r j k hs]; split_ifs
  · exact ⟨div_nonneg (by linarith [hs.2]) hden.le, (div_le_one hden).mpr (by linarith [hs.1])⟩
  · exact ⟨div_nonneg (by linarith [hs.1]) hden.le, (div_le_one hden).mpr (by linarith [hs.2])⟩
  · exact ⟨le_rfl, zero_le_one⟩

private theorem sum_coarseHat1D_pair (G : CartesianBoxGrid d a b) (r : Fin d)
    (j : Fin (G.cells r)) {s : ℝ} (hs : s ∈ Ioo (G.knot r j.castSucc) (G.knot r j.succ)) :
    coarseHat1D G r j.castSucc s + coarseHat1D G r j.succ s = 1 := by
  have hden : G.knot r j.succ - G.knot r j.castSucc ≠ 0 :=
    (sub_pos.mpr (G.knot_strictMono r j.castSucc_lt_succ)).ne'
  rw [coarseHat1D_eq_on_Ioo G r j j.castSucc hs, coarseHat1D_eq_on_Ioo G r j j.succ hs]
  simp only [j.castSucc_lt_succ.ne', ↓reduceIte, ← add_div]
  rw [show G.knot r j.succ - s + (s - G.knot r j.castSucc) =
    G.knot r j.succ - G.knot r j.castSucc by ring, div_self hden]

/-- One-dimensional partition of unity $\sum_k \mathrm{coarseHat1D}\,G\,r\,k\,s = 1$ on each
cell. -/
theorem sum_coarseHat1D_eq_one_of_mem_Ioo (G : CartesianBoxGrid d a b) (r : Fin d)
    (j : Fin (G.cells r)) {s : ℝ} (hs : s ∈ Ioo (G.knot r j.castSucc) (G.knot r j.succ)) :
    ∑ k : Fin (G.cells r + 1), coarseHat1D G r k s = 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j.castSucc),
    ← Finset.add_sum_erase (Finset.univ.erase j.castSucc) _
      (Finset.mem_erase.mpr ⟨j.castSucc_lt_succ.ne', Finset.mem_univ j.succ⟩)]
  have hz : ∑ k ∈ (Finset.univ.erase j.castSucc).erase j.succ, coarseHat1D G r k s = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [coarseHat1D_eq_on_Ioo G r j k hs]
      simp [(Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
  rw [hz, add_zero, sum_coarseHat1D_pair G r j hs]

/-- Tensor-product coarse-grid multilinear partition-of-unity function $\chi_k(x)$. -/
def coarseVertexHat (G : CartesianBoxGrid d a b) (vtx : G.VertexIndex)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∏ r : Fin d, coarseHat1D G r (vtx r) (x r)

/-- Definitional unfolding of `coarseVertexHat`. -/
theorem coarseVertexHat_def (G : CartesianBoxGrid d a b) (vtx : G.VertexIndex) :
    coarseVertexHat G vtx = fun x ↦ ∏ r : Fin d, coarseHat1D G r (vtx r) (x r) := by rfl

/-- Pointwise evaluation of `coarseVertexHat`. -/
@[simp, grind =]
theorem coarseVertexHat_apply (G : CartesianBoxGrid d a b) (vtx : G.VertexIndex)
    (x : EuclideanSpace ℝ (Fin d)) :
    coarseVertexHat G vtx x = ∏ r : Fin d, coarseHat1D G r (vtx r) (x r) := by rfl

/-- Nonnegativity of `coarseVertexHat` on every coarse cell `G.cellBox j`. -/
theorem coarseVertexHat_nonneg_of_mem_cellBox (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (vtx : G.VertexIndex) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G.cellBox j) :
    0 ≤ coarseVertexHat G vtx x :=
  Finset.prod_nonneg fun r _ ↦
    (coarseHat1D_bounds_of_mem_Ioo G r (j r) (vtx r) ((G.mem_cellBox_iff.mp hx) r)).1

/-- Exact multilinear partition of unity $\sum_{\mathrm{vtx}} \chi_{\mathrm{vtx}}(x) = 1$ on every
coarse cell `G.cellBox j`. -/
theorem sum_coarseVertexHat_eq_one_of_mem_cellBox (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G.cellBox j) :
    ∑ vtx : G.VertexIndex, coarseVertexHat G vtx x = 1 := by
  simp only [coarseVertexHat_apply, ← Fintype.prod_sum (fun r k ↦ coarseHat1D G r k (x r))]
  exact Finset.prod_eq_one fun r _ ↦
    sum_coarseHat1D_eq_one_of_mem_Ioo G r (j r) ((G.mem_cellBox_iff.mp hx) r)

/-- Sum of squared Fréchet-derivative norms $\sum_{k=1}^{N_v} |\nabla \chi_k(x)|^2$. -/
def coarseGradSumSq (G : CartesianBoxGrid d a b) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ vtx : G.VertexIndex, ‖fderiv ℝ (coarseVertexHat G vtx) x‖ ^ 2

/-- Definitional unfolding of `coarseGradSumSq`. -/
theorem coarseGradSumSq_def (G : CartesianBoxGrid d a b) (x : EuclideanSpace ℝ (Fin d)) :
    coarseGradSumSq G x = ∑ vtx : G.VertexIndex, ‖fderiv ℝ (coarseVertexHat G vtx) x‖ ^ 2 := by
  rfl

/-- Borel measurability and nonnegativity of `coarseGradSumSq G`. -/
theorem measurable_coarseGradSumSq (G : CartesianBoxGrid d a b) :
    Measurable (coarseGradSumSq G) :=
  Finset.measurable_sum Finset.univ fun _ _ ↦ ((measurable_fderiv ℝ _).norm).pow_const 2

/-- Nonnegativity of `coarseGradSumSq G x`. -/
theorem coarseGradSumSq_nonneg (G : CartesianBoxGrid d a b) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ coarseGradSumSq G x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Explicit positive lower bound $((1/2)^{d-1} / H)^2$ for `coarseGradSumSq G` on every cell. -/
def coarseGradLowerBound (G : CartesianBoxGrid d a b) : ℝ :=
  ((1 / 2 : ℝ) ^ (d - 1) / G.gridMeshSize) ^ 2

/-- Explicit finite upper bound for `coarseGradSumSq G` across all coarse cells of `G`. -/
def coarseGradUpperBound (G : CartesianBoxGrid d a b) : ℝ :=
  (Fintype.card G.VertexIndex : ℝ) *
    Finset.univ.sup' ⟨G.originCell, Finset.mem_univ _⟩ fun j : G.CellIndex ↦
      (∑ r : Fin d, (G.knot r (j r).succ - G.knot r (j r).castSucc)⁻¹) ^ 2

/-- Strict positivity of `coarseGradLowerBound G` in positive spatial dimension $d > 0$. -/
theorem coarseGradLowerBound_pos (hd : 0 < d) (G : CartesianBoxGrid d a b) :
    0 < coarseGradLowerBound G := by
  unfold coarseGradLowerBound; have := G.gridMeshSize_pos hd; positivity

/-- Nonnegativity of `coarseGradUpperBound G`. -/
theorem coarseGradUpperBound_nonneg (G : CartesianBoxGrid d a b) :
    0 ≤ coarseGradUpperBound G := by
  unfold coarseGradUpperBound
  exact mul_nonneg (Nat.cast_nonneg _) ((sq_nonneg _).trans (Finset.le_sup'
    (fun K : G.CellIndex ↦ (∑ r : Fin d, (G.knot r (K r).succ - G.knot r (K r).castSucc)⁻¹) ^ 2)
    (Finset.mem_univ G.originCell)))

private theorem hasFDerivAt_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) [DecidableEq ι] (f : ι → E → ℝ) (f' : ι → E →L[ℝ] ℝ) (x : E)
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y ↦ ∏ i ∈ s, f i y) (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) • f' i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (1 : ℝ) x
  | @insert a t hat ih =>
    rw [show (fun y ↦ ∏ i ∈ insert a t, f i y) = fun y ↦ f a y * ∏ i ∈ t, f i y from
      funext fun _ ↦ Finset.prod_insert hat]
    refine ((hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr_fderiv ?_
    rw [Finset.sum_insert hat, Finset.erase_insert hat, add_comm, Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hai : a ≠ i := fun h ↦ hat (h ▸ hi)
    rw [Finset.erase_insert_of_ne hai,
      Finset.prod_insert (fun h ↦ hat (Finset.mem_of_mem_erase h)), mul_smul]

private def cellHatDeriv1D (G : CartesianBoxGrid d a b) (j : G.CellIndex) (r : Fin d)
    (k : Fin (G.cells r + 1)) : ℝ :=
  if k = (j r).castSucc then -(G.knot r (j r).succ - G.knot r (j r).castSucc)⁻¹
  else if k = (j r).succ then (G.knot r (j r).succ - G.knot r (j r).castSucc)⁻¹ else 0

private theorem fderiv_coarseVertexHat_of_mem_cellBox (G : CartesianBoxGrid d a b)
    (j : G.CellIndex) (vtx : G.VertexIndex) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ G.cellBox j) :
    fderiv ℝ (coarseVertexHat G vtx) x =
      ∑ r : Fin d, ((∏ r' ∈ Finset.univ.erase r, coarseHat1D G r' (vtx r') (x r')) •
        (cellHatDeriv1D G j r (vtx r) •
          (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))) := by
  let cell1D (r : Fin d) (s : ℝ) : ℝ :=
    if vtx r = (j r).castSucc then
      (G.knot r (j r).succ - s) / (G.knot r (j r).succ - G.knot r (j r).castSucc)
    else if vtx r = (j r).succ then
      (s - G.knot r (j r).castSucc) / (G.knot r (j r).succ - G.knot r (j r).castSucc)
    else 0
  have hev : coarseVertexHat G vtx =ᶠ[𝓝 x] fun y ↦ ∏ r : Fin d, cell1D r (y r) := by
    filter_upwards [(G.cellBox j).isOpen.mem_nhds hx] with y hy
    rw [coarseVertexHat_apply]; exact Finset.prod_congr rfl fun r _ ↦
      coarseHat1D_eq_on_Ioo G r (j r) (vtx r) ((G.mem_cellBox_iff.mp hy) r)
  have h1d (r : Fin d) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ cell1D r (y r))
      (cellHatDeriv1D G j r (vtx r) •
        (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x := by
    dsimp only [cell1D]; unfold cellHatDeriv1D
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y r)
        (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) r).hasFDerivAt
    by_cases hk0 : vtx r = (j r).castSucc
    · simp only [hk0, ↓reduceIte]
      refine ((hproj.const_sub (G.knot r (j r).succ)).mul_const
        (G.knot r (j r).succ - G.knot r (j r).castSucc)⁻¹).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm) |>.congr_fderiv ?_
      ext v; simp [mul_comm]
    · by_cases hk1 : vtx r = (j r).succ
      · simp only [hk1, (j r).castSucc_lt_succ.ne', ↓reduceIte]
        refine ((hproj.sub_const (G.knot r (j r).castSucc)).mul_const
          (G.knot r (j r).succ - G.knot r (j r).castSucc)⁻¹).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm) |>.congr_fderiv ?_
        ext v; simp [mul_comm]
      · simp only [hk0, hk1, ↓reduceIte, zero_smul]; exact hasFDerivAt_const (0 : ℝ) x
  rw [((hasFDerivAt_finset_prod Finset.univ _ _ x fun r _ ↦ h1d r).congr_of_eventuallyEq
    hev).fderiv]
  exact Finset.sum_congr rfl fun r _ ↦ congrArg (· • _) (Finset.prod_congr rfl fun r' _ ↦
    (coarseHat1D_eq_on_Ioo G r' (j r') (vtx r') ((G.mem_cellBox_iff.mp hx) r')).symm)

/-- Uniform positive lower and upper bounds on `coarseGradSumSq G x` on every coarse cell
($d > 0$). -/
theorem coarseGradSumSq_bounds_of_mem_cellBox (hd : 0 < d) (G : CartesianBoxGrid d a b)
    (j : G.CellIndex) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G.cellBox j) :
    coarseGradLowerBound G ≤ coarseGradSumSq G x ∧
      coarseGradSumSq G x ≤ coarseGradUpperBound G := by
  constructor
  · let r0 : Fin d := ⟨0, hd⟩
    let vtx0 : G.VertexIndex := fun r ↦
      if r = r0 then (j r).succ
      else if (1 / 2 : ℝ) ≤ coarseHat1D G r (j r).castSucc (x r) then
        (j r).castSucc
      else (j r).succ
    let e0 : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (Pi.single (M := fun _ : Fin d ↦ ℝ) r0 (1 : ℝ))
    have he0_norm : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single r0]
        · simp [e0]
        · intro r _ hr; simp [e0, Pi.single_eq_of_ne hr]
        · intro hr0; exact absurd (Finset.mem_univ r0) hr0
      nlinarith [norm_nonneg e0]
    have happ_le : |fderiv ℝ (coarseVertexHat G vtx0) x e0| ≤
        ‖fderiv ℝ (coarseVertexHat G vtx0) x‖ := by
      simpa [Real.norm_eq_abs, he0_norm] using (fderiv ℝ (coarseVertexHat G vtx0) x).le_opNorm e0
    have happ_eq : fderiv ℝ (coarseVertexHat G vtx0) x e0 =
        (∏ r' ∈ Finset.univ.erase r0, coarseHat1D G r' (vtx0 r') (x r')) *
          (G.knot r0 (j r0).succ - G.knot r0 (j r0).castSucc)⁻¹ := by
      rw [fderiv_coarseVertexHat_of_mem_cellBox G j vtx0 hx, FunLike.coe_sum,
        Finset.sum_apply, Finset.sum_eq_single r0]
      · simp [e0, vtx0, cellHatDeriv1D, (j r0).castSucc_lt_succ.ne']
      · intro r _ hr
        have he0r : e0 r = 0 := Pi.single_eq_of_ne (M := fun _ : Fin d ↦ ℝ) hr 1
        simp [he0r]
      · intro hr0; exact absurd (Finset.mem_univ r0) hr0
    have hprod_ge : (1 / 2 : ℝ) ^ (d - 1) ≤
        ∏ r' ∈ Finset.univ.erase r0, coarseHat1D G r' (vtx0 r') (x r') := by
      rw [← show (Finset.univ.erase r0).card = d - 1 by simp, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun r' hr' ↦ ?_
      have hs := sum_coarseHat1D_pair G r' (j r') ((G.mem_cellBox_iff.mp hx) r')
      dsimp only [vtx0]; simp only [(Finset.mem_erase.mp hr').1, ↓reduceIte]
      split_ifs <;> linarith
    have hinv_ge : G.gridMeshSize⁻¹ ≤ (G.knot r0 (j r0).succ - G.knot r0 (j r0).castSucc)⁻¹ :=
      inv_anti₀ (sub_pos.mpr (G.knot_strictMono r0 (j r0).castSucc_lt_succ))
        ((FiniteElement.le_boxMeshSize (fun r ↦ G.knot r (j r).castSucc)
          (fun r ↦ G.knot r (j r).succ) r0).trans (G.boxMeshSize_cell_le_gridMeshSize j))
    have hval_ge : (1 / 2 : ℝ) ^ (d - 1) / G.gridMeshSize ≤
        |fderiv ℝ (coarseVertexHat G vtx0) x e0| := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul hprod_ge hinv_ge (inv_nonneg.mpr G.gridMeshSize_nonneg)
        ((by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (d - 1)).trans hprod_ge)).trans
        (happ_eq ▸ le_abs_self _)
    unfold coarseGradLowerBound; rw [coarseGradSumSq_def]
    exact (pow_le_pow_left₀ (div_nonneg (by positivity) G.gridMeshSize_nonneg)
      (hval_ge.trans happ_le) 2).trans (Finset.single_le_sum
        (f := fun vtx ↦ ‖fderiv ℝ (coarseVertexHat G vtx) x‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ vtx0))
  · rw [coarseGradSumSq_def]; unfold coarseGradUpperBound
    let Mj : ℝ := ∑ r : Fin d, (G.knot r (j r).succ - G.knot r (j r).castSucc)⁻¹
    have hvtx_le (vtx : G.VertexIndex) : ‖fderiv ℝ (coarseVertexHat G vtx) x‖ ≤ Mj := by
      rw [fderiv_coarseVertexHat_of_mem_cellBox G j vtx hx]
      refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hb1 (r' : Fin d) :=
        coarseHat1D_bounds_of_mem_Ioo G r' (j r') (vtx r') ((G.mem_cellBox_iff.mp hx) r')
      have hprod_le : |∏ r' ∈ Finset.univ.erase r, coarseHat1D G r' (vtx r') (x r')| ≤ 1 := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun r' _ ↦ (hb1 r').1)]
        exact Finset.prod_le_one₀ (fun r' _ ↦ (hb1 r').1) (fun r' _ ↦ (hb1 r').2)
      have hpos : 0 < (G.knot r (j r).succ - G.knot r (j r).castSucc)⁻¹ :=
        inv_pos.mpr (sub_pos.mpr (G.knot_strictMono r (j r).castSucc_lt_succ))
      have hderiv_le : |cellHatDeriv1D G j r (vtx r)| ≤
          (G.knot r (j r).succ - G.knot r (j r).castSucc)⁻¹ := by
        unfold cellHatDeriv1D; split_ifs <;> simp [abs_of_pos hpos, hpos.le]
      have hproj_le : ‖(EuclideanSpace.proj r : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
          rw [one_mul]; exact PiLp.norm_apply_le v r
      exact (mul_le_mul hprod_le (mul_le_mul hderiv_le hproj_le (norm_nonneg _) hpos.le)
        (mul_nonneg (abs_nonneg _) (norm_nonneg _)) zero_le_one).trans_eq (by ring)
    exact ((Finset.sum_le_sum fun vtx _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hvtx_le vtx) 2).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])).trans
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun K : G.CellIndex ↦
        (∑ r : Fin d, (G.knot r (K r).succ - G.knot r (K r).castSucc)⁻¹) ^ 2) (Finset.mem_univ j))
        (Nat.cast_nonneg _))

/-- Almost-everywhere upper bound on `coarseGradSumSq G` over `FiniteElement.openBox a b`. -/
theorem ae_coarseGradSumSq_le_upperBound (G : CartesianBoxGrid d a b) :
    ∀ᵐ x ∂volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))),
      coarseGradSumSq G x ≤ coarseGradUpperBound G := by
  rw [G.toOpenBlockPartition.ae_restrict_iff_forall_block]; intro k
  rw [G.toOpenBlockPartition_block]
  filter_upwards [ae_restrict_mem (G.cellBox _).isOpen.measurableSet] with x hx
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 (vtx : G.VertexIndex) : fderiv ℝ (coarseVertexHat G vtx) x = 0 := by
      rw [fderiv_coarseVertexHat_of_mem_cellBox G _ vtx hx]; simp
    simp [coarseGradSumSq_def, h0, coarseGradUpperBound_nonneg G]
  · exact (coarseGradSumSq_bounds_of_mem_cellBox hd G _ hx).2

/-- Almost-everywhere positive lower bound on `coarseGradSumSq G` over `FiniteElement.openBox a b`
for $d > 0$. -/
theorem ae_coarseGradLowerBound_le (hd : 0 < d) (G : CartesianBoxGrid d a b) :
    ∀ᵐ x ∂volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))),
      coarseGradLowerBound G ≤ coarseGradSumSq G x := by
  rw [G.toOpenBlockPartition.ae_restrict_iff_forall_block]; intro k
  rw [G.toOpenBlockPartition_block]
  filter_upwards [ae_restrict_mem (G.cellBox _).isOpen.measurableSet] with x hx
  exact (coarseGradSumSq_bounds_of_mem_cellBox hd G _ hx).1

end CoarsePartitionOfUnity

end Papers.arxiv_2205_11294
