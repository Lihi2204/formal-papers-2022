module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihua Fan, Pengfei Zhang, Yingfei Gu,
   "Generalized Real-space Chern Number Formula and Entanglement Hamiltonian", arXiv:2211.04510
   (v1), https://arxiv.org/abs/2211.04510, DOI: https://doi.org/10.21468/SciPostPhys.15.6.249.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04510.Defs

public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Slow-Varying Functions, Diagonal Operators, and Smooth Half-Space Ramps

Defines coordinate partial derivatives, bounded $C^2$ slow-varying functions on $\mathbb{R}^2$,
diagonal multiplication operators on $\ell^2(\mathbb{Z}^2 \times \sigma, \mathbb{C})$, stable
angular asymptotics, and smooth half-space ramp projectors $\Pi_x^{\Delta x}, \Pi_y^{\Delta y}$.

## Main declarations

- `partialX`, `partialY`, `partialXY_eq_partialYX`: coordinate partial derivatives and Schwarz
  symmetry on $\mathbb{R}^2$.
- `SlowVaryingFn`, `SlowVaryingFn.rescale`: $C^2$ slow-varying functions at scale $L > 0$.
- `diagMulOp`: bounded diagonal multiplication operators on `SingleParticleHilbert σ`.
- `HasStableAngularAsymptotics`: radial stability outside radius $R$.
- `smoothRampX`, `smoothRampY`: smooth half-space ramp profiles (Eq. B.5).
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2211_04510

/-! ### Slow-varying functions, diagonal operators, and angular asymptotics -/

/-- Partial derivative $\partial_x f(x, y)$ of a function $f : \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$ with respect to the first coordinate. -/
def partialX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ f (x, p.2)) p.1

theorem partialX_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX f p = deriv (fun x ↦ f (x, p.2)) p.1 := by
  rw [partialX]

/-- Partial derivative $\partial_y f(x, y)$ of a function $f : \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$ with respect to the second coordinate. -/
def partialY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y ↦ f (p.1, y)) p.2

theorem partialY_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialY f p = deriv (fun y ↦ f (p.1, y)) p.2 := by
  rw [partialY]

/-- Expression of $\partial_x f(p)$ via the Fréchet derivative along $(1, 0)$. -/
theorem partialX_eq_fderiv {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (p : ℝ × ℝ) :
    partialX f p = fderiv ℝ f p (1, 0) := by
  rw [partialX_def]
  have hline : HasDerivAt (fun x : ℝ ↦ (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt p.1 hline).deriv

/-- Expression of $\partial_y f(p)$ via the Fréchet derivative along $(0, 1)$. -/
theorem partialY_eq_fderiv {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (p : ℝ × ℝ) :
    partialY f p = fderiv ℝ f p (0, 1) := by
  rw [partialY_def]
  have hline : HasDerivAt (fun y : ℝ ↦ (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt p.2 hline).deriv

/-- Continuous differentiability of $\partial_x f$ when $f$ is $C^2$. -/
theorem contDiff_partialX {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (partialX f) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
  have heq : partialX f = fun p ↦ fderiv ℝ f p (1, 0) := funext (partialX_eq_fderiv hf1)
  rw [heq]
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by decide)
  exact hf'.clm_apply contDiff_const

/-- Continuous differentiability of $\partial_y f$ when $f$ is $C^2$. -/
theorem contDiff_partialY {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (partialY f) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
  have heq : partialY f = fun p ↦ fderiv ℝ f p (0, 1) := funext (partialY_eq_fderiv hf1)
  rw [heq]
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by decide)
  exact hf'.clm_apply contDiff_const

/-- Symmetry of mixed second partial derivatives $\partial_x \partial_y f = \partial_y \partial_x f$
for $C^2$ functions on $\mathbb{R}^2$. -/
theorem partialXY_eq_partialYX {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (p : ℝ × ℝ) :
    partialX (partialY f) p = partialY (partialX f) p := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
  have hpx : Differentiable ℝ (partialX f) := (contDiff_partialX hf).differentiable one_ne_zero
  have hpy : Differentiable ℝ (partialY f) := (contDiff_partialY hf).differentiable one_ne_zero
  rw [partialX_eq_fderiv hpy, partialY_eq_fderiv hpx]
  have heqX : partialX f = fun q ↦ fderiv ℝ f q (1, 0) := funext (partialX_eq_fderiv hf1)
  have heqY : partialY f = fun q ↦ fderiv ℝ f q (0, 1) := funext (partialY_eq_fderiv hf1)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero p
  have hclmX : HasFDerivAt (fun q ↦ fderiv ℝ f q (1, 0))
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ f) p)) p :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p hfd.hasFDerivAt
  have hclmY : HasFDerivAt (fun q ↦ fderiv ℝ f q (0, 1))
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ f) p)) p :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p hfd.hasFDerivAt
  rw [heqY, hclmY.fderiv, heqX, hclmX.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have hsymm : IsSymmSndFDerivAt ℝ f p :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp)
  exact hsymm.eq (1, 0) (0, 1)

/-- A bounded $C^2$ slow-varying function on $\mathbb{R}^2$ at spatial scale $L > 0$,
satisfying $|f| \le M_0$, $|\partial_x f|, |\partial_y f| \le M_1 / L$, and second partial
derivatives bounded by $M_2 / L^2$ (Appendix B, Eq. B.3). -/
structure SlowVaryingFn (L : ℝ) where
  /-- Underlying real-valued function on $\mathbb{R}^2$. -/
  toFun : ℝ × ℝ → ℝ
  /-- Positivity of the characteristic variation length scale $L$. -/
  scale_pos : 0 < L
  /-- Twice continuous differentiability on $\mathbb{R}^2$. -/
  contDiff : ContDiff ℝ 2 toFun
  /-- Uniform amplitude bound $M_0 \ge 0$. -/
  bound₀ : ℝ
  /-- First-derivative numerator bound $M_1 \ge 0$. -/
  bound₁ : ℝ
  /-- Second-derivative numerator bound $M_2 \ge 0$. -/
  bound₂ : ℝ
  /-- Nonnegativity of $M_0$. -/
  bound₀_nonneg : 0 ≤ bound₀
  /-- Nonnegativity of $M_1$. -/
  bound₁_nonneg : 0 ≤ bound₁
  /-- Nonnegativity of $M_2$. -/
  bound₂_nonneg : 0 ≤ bound₂
  /-- Uniform bound $|f(p)| \le M_0$. -/
  norm_le : ∀ p : ℝ × ℝ, |toFun p| ≤ bound₀
  /-- Gradient $x$-component bound $|\partial_x f(p)| \le M_1 / L$. -/
  partialX_le : ∀ p : ℝ × ℝ, |partialX toFun p| ≤ bound₁ / L
  /-- Gradient $y$-component bound $|\partial_y f(p)| \le M_1 / L$. -/
  partialY_le : ∀ p : ℝ × ℝ, |partialY toFun p| ≤ bound₁ / L
  /-- Second partial $\partial_x^2 f$ bound $|\partial_x^2 f(p)| \le M_2 / L^2$. -/
  partialXX_le : ∀ p : ℝ × ℝ, |partialX (partialX toFun) p| ≤ bound₂ / L ^ 2
  /-- Mixed partial $\partial_x \partial_y f$ bound $|\partial_x \partial_y f(p)| \le M_2 / L^2$. -/
  partialXY_le : ∀ p : ℝ × ℝ, |partialX (partialY toFun) p| ≤ bound₂ / L ^ 2
  /-- Second partial $\partial_y^2 f$ bound $|\partial_y^2 f(p)| \le M_2 / L^2$. -/
  partialYY_le : ∀ p : ℝ × ℝ, |partialY (partialY toFun) p| ≤ bound₂ / L ^ 2

theorem SlowVaryingFn.bdd {L : ℝ} (f : SlowVaryingFn L) :
    ∃ M : ℝ, ∀ p : ℝ × ℝ, |f.toFun p| ≤ M :=
  ⟨f.bound₀, f.norm_le⟩

private lemma partialX_rescale {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (L : ℝ) (p : ℝ × ℝ) :
    partialX (fun q ↦ f (q.1 / L, q.2 / L)) p =
      L⁻¹ * partialX f (p.1 / L, p.2 / L) := by
  rw [partialX_def, partialX_eq_fderiv hf]
  have h1 : HasDerivAt (fun x : ℝ ↦ (x / L, p.2 / L)) (L⁻¹, (0 : ℝ)) p.1 := by
    have hx : HasDerivAt (fun x : ℝ ↦ x / L) L⁻¹ p.1 := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id p.1).mul_const L⁻¹
    exact hx.prodMk (hasDerivAt_const p.1 (p.2 / L))
  have h2 : HasDerivAt (fun x : ℝ ↦ f (x / L, p.2 / L))
      (fderiv ℝ f (p.1 / L, p.2 / L) (L⁻¹, 0)) p.1 :=
    hf.differentiableAt.hasFDerivAt.comp_hasDerivAt p.1 h1
  rw [h2.deriv]
  have hvec : ((L⁻¹ : ℝ), (0 : ℝ)) = L⁻¹ • ((1 : ℝ), (0 : ℝ)) := by simp
  rw [hvec, map_smul, smul_eq_mul]

private lemma partialY_rescale {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (L : ℝ) (p : ℝ × ℝ) :
    partialY (fun q ↦ f (q.1 / L, q.2 / L)) p =
      L⁻¹ * partialY f (p.1 / L, p.2 / L) := by
  rw [partialY_def, partialY_eq_fderiv hf]
  have h1 : HasDerivAt (fun y : ℝ ↦ (p.1 / L, y / L)) ((0 : ℝ), L⁻¹) p.2 := by
    have hy : HasDerivAt (fun y : ℝ ↦ y / L) L⁻¹ p.2 := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id p.2).mul_const L⁻¹
    exact (hasDerivAt_const p.2 (p.1 / L)).prodMk hy
  have h2 : HasDerivAt (fun y : ℝ ↦ f (p.1 / L, y / L))
      (fderiv ℝ f (p.1 / L, p.2 / L) (0, L⁻¹)) p.2 :=
    hf.differentiableAt.hasFDerivAt.comp_hasDerivAt p.2 h1
  rw [h2.deriv]
  have hvec : ((0 : ℝ), (L⁻¹ : ℝ)) = L⁻¹ • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [hvec, map_smul, smul_eq_mul]

/-- Rescaling a unit-scale slow-varying function $f$ to spatial scale $L > 0$ via
$f^{(L)}(x, y) := f(x / L, y / L)$. -/
def SlowVaryingFn.rescale (f : SlowVaryingFn 1) {L : ℝ} (hL : 0 < L) : SlowVaryingFn L where
  toFun p := f.toFun (p.1 / L, p.2 / L)
  scale_pos := hL
  contDiff := f.contDiff.comp ((contDiff_fst.div_const L).prodMk (contDiff_snd.div_const L))
  bound₀ := f.bound₀
  bound₁ := f.bound₁
  bound₂ := f.bound₂
  bound₀_nonneg := f.bound₀_nonneg
  bound₁_nonneg := f.bound₁_nonneg
  bound₂_nonneg := f.bound₂_nonneg
  norm_le p := f.norm_le (p.1 / L, p.2 / L)
  partialX_le p := by
    have hf1 : Differentiable ℝ f.toFun := f.contDiff.differentiable (by decide)
    rw [partialX_rescale hf1 L p, abs_mul, abs_of_pos (inv_pos.mpr hL)]
    have h1 : |partialX f.toFun (p.1 / L, p.2 / L)| ≤ f.bound₁ := by
      simpa using f.partialX_le (p.1 / L, p.2 / L)
    calc
      L⁻¹ * |partialX f.toFun (p.1 / L, p.2 / L)| ≤ L⁻¹ * f.bound₁ :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hL.le)
      _ = f.bound₁ / L := by ring
  partialY_le p := by
    have hf1 : Differentiable ℝ f.toFun := f.contDiff.differentiable (by decide)
    rw [partialY_rescale hf1 L p, abs_mul, abs_of_pos (inv_pos.mpr hL)]
    have h1 : |partialY f.toFun (p.1 / L, p.2 / L)| ≤ f.bound₁ := by
      simpa using f.partialY_le (p.1 / L, p.2 / L)
    calc
      L⁻¹ * |partialY f.toFun (p.1 / L, p.2 / L)| ≤ L⁻¹ * f.bound₁ :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hL.le)
      _ = f.bound₁ / L := by ring
  partialXX_le p := by
    have hf1 : Differentiable ℝ f.toFun := f.contDiff.differentiable (by decide)
    have hpx : Differentiable ℝ (partialX f.toFun) :=
      (contDiff_partialX f.contDiff).differentiable one_ne_zero
    have hfun : partialX (fun q ↦ f.toFun (q.1 / L, q.2 / L)) =
        fun q ↦ L⁻¹ * partialX f.toFun (q.1 / L, q.2 / L) := funext (partialX_rescale hf1 L)
    have hconst : partialX (fun q ↦ L⁻¹ * partialX f.toFun (q.1 / L, q.2 / L)) p =
        L⁻¹ * partialX (fun q ↦ partialX f.toFun (q.1 / L, q.2 / L)) p := by
      rw [partialX_def, partialX_def, deriv_const_mul]
      exact hpx.differentiableAt.comp p.1
        ((differentiableAt_id.div_const L).prodMk (differentiableAt_const (p.2 / L)))
    rw [hfun, hconst, partialX_rescale hpx L p, ← mul_assoc, abs_mul,
      abs_of_pos (mul_pos (inv_pos.mpr hL) (inv_pos.mpr hL))]
    have h2 : |partialX (partialX f.toFun) (p.1 / L, p.2 / L)| ≤ f.bound₂ := by
      simpa using f.partialXX_le (p.1 / L, p.2 / L)
    calc L⁻¹ * L⁻¹ * |partialX (partialX f.toFun) (p.1 / L, p.2 / L)|
        ≤ L⁻¹ * L⁻¹ * f.bound₂ :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (inv_nonneg.mpr hL.le) (inv_nonneg.mpr hL.le))
      _ = f.bound₂ / L ^ 2 := by ring
  partialXY_le p := by
    have hf1 : Differentiable ℝ f.toFun := f.contDiff.differentiable (by decide)
    have hpy : Differentiable ℝ (partialY f.toFun) :=
      (contDiff_partialY f.contDiff).differentiable one_ne_zero
    have hfun : partialY (fun q ↦ f.toFun (q.1 / L, q.2 / L)) =
        fun q ↦ L⁻¹ * partialY f.toFun (q.1 / L, q.2 / L) := funext (partialY_rescale hf1 L)
    have hconst : partialX (fun q ↦ L⁻¹ * partialY f.toFun (q.1 / L, q.2 / L)) p =
        L⁻¹ * partialX (fun q ↦ partialY f.toFun (q.1 / L, q.2 / L)) p := by
      rw [partialX_def, partialX_def, deriv_const_mul]
      exact hpy.differentiableAt.comp p.1
        ((differentiableAt_id.div_const L).prodMk (differentiableAt_const (p.2 / L)))
    rw [hfun, hconst, partialX_rescale hpy L p, ← mul_assoc, abs_mul,
      abs_of_pos (mul_pos (inv_pos.mpr hL) (inv_pos.mpr hL))]
    have h2 : |partialX (partialY f.toFun) (p.1 / L, p.2 / L)| ≤ f.bound₂ := by
      simpa using f.partialXY_le (p.1 / L, p.2 / L)
    calc L⁻¹ * L⁻¹ * |partialX (partialY f.toFun) (p.1 / L, p.2 / L)|
        ≤ L⁻¹ * L⁻¹ * f.bound₂ :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (inv_nonneg.mpr hL.le) (inv_nonneg.mpr hL.le))
      _ = f.bound₂ / L ^ 2 := by ring
  partialYY_le p := by
    have hf1 : Differentiable ℝ f.toFun := f.contDiff.differentiable (by decide)
    have hpy : Differentiable ℝ (partialY f.toFun) :=
      (contDiff_partialY f.contDiff).differentiable one_ne_zero
    have hfun : partialY (fun q ↦ f.toFun (q.1 / L, q.2 / L)) =
        fun q ↦ L⁻¹ * partialY f.toFun (q.1 / L, q.2 / L) := funext (partialY_rescale hf1 L)
    have hconst : partialY (fun q ↦ L⁻¹ * partialY f.toFun (q.1 / L, q.2 / L)) p =
        L⁻¹ * partialY (fun q ↦ partialY f.toFun (q.1 / L, q.2 / L)) p := by
      rw [partialY_def, partialY_def, deriv_const_mul]
      exact hpy.differentiableAt.comp p.2
        ((differentiableAt_const (p.1 / L)).prodMk (differentiableAt_id.div_const L))
    rw [hfun, hconst, partialY_rescale hpy L p, ← mul_assoc, abs_mul,
      abs_of_pos (mul_pos (inv_pos.mpr hL) (inv_pos.mpr hL))]
    have h2 : |partialY (partialY f.toFun) (p.1 / L, p.2 / L)| ≤ f.bound₂ := by
      simpa using f.partialYY_le (p.1 / L, p.2 / L)
    calc L⁻¹ * L⁻¹ * |partialY (partialY f.toFun) (p.1 / L, p.2 / L)|
        ≤ L⁻¹ * L⁻¹ * f.bound₂ :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (inv_nonneg.mpr hL.le) (inv_nonneg.mpr hL.le))
      _ = f.bound₂ / L ^ 2 := by ring

theorem SlowVaryingFn.rescale_apply (f : SlowVaryingFn 1) {L : ℝ} (hL : 0 < L) (p : ℝ × ℝ) :
    (f.rescale hL).toFun p = f.toFun (p.1 / L, p.2 / L) := by
  rw [SlowVaryingFn.rescale]

section DiagMulOp

private lemma exists_nonneg_bound {f : ℝ × ℝ → ℝ} (hf : ∃ M : ℝ, ∀ p : ℝ × ℝ, |f p| ≤ M) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℝ × ℝ, |f p| ≤ M := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨max M 0, le_max_right _ _, fun p ↦ (hM p).trans (le_max_left _ _)⟩

private lemma memℓp_diagMul {σ : Type*} {f : ℝ × ℝ → ℝ} {M : ℝ}
    (hM : ∀ p : ℝ × ℝ, |f p| ≤ M) (ψ : SingleParticleHilbert σ) :
    Memℓp (fun j : LatticeSite σ ↦ (f ((j.1.1 : ℝ), (j.1.2 : ℝ)) : ℂ) • ψ j) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hdom : Summable fun j : LatticeSite σ ↦ M ^ (2 : ℝ) * ‖ψ j‖ ^ (2 : ℝ) :=
    (ψ.2.summable (by norm_num)).mul_left (M ^ (2 : ℝ))
  refine hdom.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) (hM _) (by norm_num)) (by positivity)

private def diagMulOpAux {σ : Type*} (f : ℝ × ℝ → ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p : ℝ × ℝ, |f p| ≤ M) :
    SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦
        ⟨fun j ↦ (f ((j.1.1 : ℝ), (j.1.2 : ℝ)) : ℂ) • ψ j, memℓp_diagMul hM ψ⟩
      map_add' := fun ψ φ ↦ by
        ext j
        simp only [lp.coeFn_add, Pi.add_apply, smul_eq_mul]
        ring
      map_smul' := fun c ψ ↦ by
        ext j
        simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        ring }
    M fun ψ ↦ by
      rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      have hle : (∑' j : LatticeSite σ,
            ‖(f ((j.1.1 : ℝ), (j.1.2 : ℝ)) : ℂ) • ψ j‖ ^ (2 : ℝ)) ≤
          M ^ (2 : ℝ) * ∑' j : LatticeSite σ, ‖ψ j‖ ^ (2 : ℝ) := by
        rw [← tsum_mul_left]
        refine (memℓp_diagMul hM ψ).summable (by norm_num) |>.tsum_le_tsum (fun j ↦ ?_)
          ((ψ.2.summable (by norm_num)).mul_left _)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) (hM _) (by norm_num)) (by positivity)
      calc
        (∑' j : LatticeSite σ,
              ‖(f ((j.1.1 : ℝ), (j.1.2 : ℝ)) : ℂ) • ψ j‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
          ≤ (M ^ (2 : ℝ) * ∑' j : LatticeSite σ, ‖ψ j‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) hle (by norm_num)
        _ = (M ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
              (∑' j : LatticeSite σ, ‖ψ j‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
            Real.mul_rpow (by positivity) (tsum_nonneg fun _ ↦ by positivity)
        _ = M * (∑' j : LatticeSite σ, ‖ψ j‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_mul hM0]; norm_num

/-- Diagonal multiplication operator on $\ell^2(\mathbb{Z}^2 \times \sigma, \mathbb{C})$
associated to a bounded function $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, acting at
site $j = ((x, y), a)$ by $f(x, y) \, \psi(j)$ (and totalized to $0$ outside bounded functions). -/
def diagMulOp {σ : Type*} (f : ℝ × ℝ → ℝ) :
    SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
  @dite _ (∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℝ × ℝ, |f p| ≤ M) (Classical.propDecidable _)
    (fun h ↦ diagMulOpAux f h.choose_spec.1 h.choose_spec.2)
    (fun _ ↦ 0)

private lemma diagMulOp_eq_of_exists_nonneg {σ : Type*} {f : ℝ × ℝ → ℝ}
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℝ × ℝ, |f p| ≤ M) :
    (diagMulOp f : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      diagMulOpAux f hb.choose_spec.1 hb.choose_spec.2 := by
  classical
  rw [diagMulOp]
  split_ifs
  rfl

@[simp]
theorem diagMulOp_apply {σ : Type*} {f : ℝ × ℝ → ℝ} (hf : ∃ M : ℝ, ∀ p : ℝ × ℝ, |f p| ≤ M)
    (ψ : SingleParticleHilbert σ) (j : LatticeSite σ) :
    diagMulOp f ψ j = (f ((j.1.1 : ℝ), (j.1.2 : ℝ)) : ℂ) • ψ j := by
  rw [diagMulOp_eq_of_exists_nonneg (exists_nonneg_bound hf)]
  rfl

theorem diagMulOp_siteBasis {σ : Type*} {f : ℝ × ℝ → ℝ}
    (hf : ∃ M : ℝ, ∀ p : ℝ × ℝ, |f p| ≤ M) (j : LatticeSite σ) :
    diagMulOp f (siteBasis j) = (f ((j.1.1 : ℝ), (j.1.2 : ℝ)) : ℂ) • siteBasis j := by
  ext k
  simp only [diagMulOp_apply hf, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hkj : k.1 = j.1
  · rw [hkj]
  · have hsp : siteBasis j k = 0 := by
      have h1 := congr_arg (fun ψ : SingleParticleHilbert σ ↦ ψ k)
        (spatialProj_siteBasis ({j.1} : Set (ℤ × ℤ)) j)
      simpa [spatialProj_apply, hkj] using h1.symm
    rw [hsp, mul_zero, mul_zero]

theorem diagMulOp_isSelfAdjoint {σ : Type*} (f : ℝ × ℝ → ℝ) :
    IsSelfAdjoint (diagMulOp f : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) := by
  classical
  by_cases hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℝ × ℝ, |f p| ≤ M
  · obtain ⟨M, _, hM⟩ := hb
    have hf : ∃ M : ℝ, ∀ p : ℝ × ℝ, |f p| ≤ M := ⟨M, hM⟩
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro ψ φ
    change ⟪diagMulOp f ψ, φ⟫_ℂ = ⟪ψ, diagMulOp f φ⟫_ℂ
    simp only [lp.inner_eq_tsum, diagMulOp_apply hf]
    refine tsum_congr fun j ↦ ?_
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  · have hzero : (diagMulOp f : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) = 0 := by
      rw [diagMulOp]
      split_ifs
      rfl
    rw [hzero]
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ by simp

theorem diagMulOp_indicator {σ : Type*} (S : Set (ℤ × ℤ)) {f : ℝ × ℝ → ℝ}
    (hf : ∃ M : ℝ, ∀ p : ℝ × ℝ, |f p| ≤ M)
    (hagree : ∀ p : ℤ × ℤ,
      f ((p.1 : ℝ), (p.2 : ℝ)) = @ite _ (p ∈ S) (Classical.propDecidable _) 1 0) :
    (diagMulOp f : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) = spatialProj S := by
  ext ψ j
  rw [diagMulOp_apply hf, spatialProj_apply, hagree j.1]
  split_ifs <;> simp

end DiagMulOp

/-- Stable angular asymptotics outside radius $R$ (Appendix B, Eq. B.7):
$f(r \cos \theta, r \sin \theta) = f_{\mathrm{ang}}(\theta)$ for all $r > R$ and $\theta \in
\mathbb{R}$. -/
def HasStableAngularAsymptotics (f : ℝ × ℝ → ℝ) (R : ℝ) (f_ang : ℝ → ℝ) : Prop :=
  ∀ r θ : ℝ, R < r → f (r * Real.cos θ, r * Real.sin θ) = f_ang θ

theorem hasStableAngularAsymptotics_def (f : ℝ × ℝ → ℝ) (R : ℝ) (f_ang : ℝ → ℝ) :
    HasStableAngularAsymptotics f R f_ang =
      (∀ r θ : ℝ, R < r → f (r * Real.cos θ, r * Real.sin θ) = f_ang θ) := by
  rw [HasStableAngularAsymptotics]

theorem HasStableAngularAsymptotics.apply {f : ℝ × ℝ → ℝ} {R : ℝ} {f_ang : ℝ → ℝ}
    (h : HasStableAngularAsymptotics f R f_ang) {r θ : ℝ} (hr : R < r) :
    f (r * Real.cos θ, r * Real.sin θ) = f_ang θ :=
  h r θ hr

theorem HasStableAngularAsymptotics.rescale {f : SlowVaryingFn 1} {R : ℝ} {f_ang : ℝ → ℝ}
    (h : HasStableAngularAsymptotics f.toFun R f_ang) {L : ℝ} (hL : 0 < L) :
    HasStableAngularAsymptotics (f.rescale hL).toFun (L * R) f_ang := by
  intro r θ hr
  rw [SlowVaryingFn.rescale_apply]
  have hr' : R < r / L := (lt_div_iff₀ hL).mpr (by simpa [mul_comm] using hr)
  have hcoord : (r * Real.cos θ / L, r * Real.sin θ / L) =
      (r / L * Real.cos θ, r / L * Real.sin θ) := by
    ext <;> ring
  rw [hcoord]
  exact h (r / L) θ hr'

theorem HasStableAngularAsymptotics.periodic {f : ℝ × ℝ → ℝ} {R : ℝ} {f_ang : ℝ → ℝ}
    (h : HasStableAngularAsymptotics f R f_ang) :
    Function.Periodic f_ang (2 * Real.pi) := by
  intro θ
  have hr : R < max R 0 + 1 := by linarith [le_max_left R 0]
  rw [← h (max R 0 + 1) (θ + 2 * Real.pi) hr, ← h (max R 0 + 1) θ hr,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-! ### Smooth ramp half-space projectors (Appendix B, Eqs. B.4–B.5) -/

/-- Smooth ramp approximation $\Pi_x^{\Delta x}(x)$ of the right half-plane step function
(Eq. B.5): $0$ for $x < 0$, $x / \Delta x$ for $0 \le x \le \Delta x$, and $1$ for
$x > \Delta x$. -/
def smoothRampX (Δx x : ℝ) : ℝ :=
  if x < 0 then 0 else if x ≤ Δx then x / Δx else 1

theorem smoothRampX_def (Δx x : ℝ) :
    smoothRampX Δx x = if x < 0 then 0 else if x ≤ Δx then x / Δx else 1 := by
  rw [smoothRampX]

/-- Smooth ramp approximation $\Pi_y^{\Delta y}(y)$ of the upper half-plane step function
(Eq. B.5): $0$ for $y < 0$, $y / \Delta y$ for $0 \le y \le \Delta y$, and $1$ for
$y > \Delta y$. -/
def smoothRampY (Δy y : ℝ) : ℝ :=
  smoothRampX Δy y

theorem smoothRampY_def (Δy y : ℝ) :
    smoothRampY Δy y = smoothRampX Δy y := by
  rw [smoothRampY]

theorem smoothRampX_of_lt_zero {Δx x : ℝ} (hx : x < 0) : smoothRampX Δx x = 0 := by
  rw [smoothRampX_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

theorem smoothRampX_of_mem_Icc {Δx x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Δx) :
    smoothRampX Δx x = x / Δx := by
  rw [smoothRampX_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx0),
    ite_eq_left_iff.mpr fun h ↦ absurd hx1 h]

theorem smoothRampX_of_gt {Δx x : ℝ} (hΔ : 0 < Δx) (hx : Δx < x) :
    smoothRampX Δx x = 1 := by
  have hx0 : ¬ x < 0 := not_lt.mpr (hΔ.trans hx).le
  rw [smoothRampX_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx0,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]

theorem smoothRampX_nonneg {Δx x : ℝ} (hΔ : 0 < Δx) : 0 ≤ smoothRampX Δx x := by
  rw [smoothRampX_def]
  split_ifs with h1 h2
  · exact le_rfl
  · exact div_nonneg (not_lt.mp h1) hΔ.le
  · exact zero_le_one

theorem smoothRampX_le_one {Δx x : ℝ} (hΔ : 0 < Δx) : smoothRampX Δx x ≤ 1 := by
  rw [smoothRampX_def]
  split_ifs with h1 h2
  · exact zero_le_one
  · exact (div_le_one hΔ).mpr h2
  · exact le_rfl

theorem smoothRampX_bdd {Δx : ℝ} (hΔ : 0 < Δx) :
    ∃ M : ℝ, ∀ p : ℝ × ℝ, |smoothRampX Δx p.1| ≤ M :=
  ⟨1, fun p ↦ abs_le.mpr ⟨by linarith [smoothRampX_nonneg (x := p.1) hΔ], smoothRampX_le_one hΔ⟩⟩

theorem smoothRampY_bdd {Δy : ℝ} (hΔ : 0 < Δy) :
    ∃ M : ℝ, ∀ p : ℝ × ℝ, |smoothRampY Δy p.2| ≤ M := by
  refine ⟨1, fun p ↦ ?_⟩
  rw [smoothRampY_def]
  exact abs_le.mpr ⟨by linarith [smoothRampX_nonneg (x := p.2) hΔ], smoothRampX_le_one hΔ⟩


end Papers.arxiv_2211_04510
