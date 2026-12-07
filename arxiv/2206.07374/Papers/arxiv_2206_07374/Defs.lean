module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. L. Yakovlev, "Wave function asymptotics
   for scattering of three-particles with Coulomb interaction", arXiv:2206.07374,
   https://arxiv.org/abs/2206.07374, DOI: https://doi.org/10.1134/S0021364022601348. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.RingTheory.MvPolynomial.Harmonic

import PaperLib.Geometry.Sphere.LinearIsometry
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Core Definitions for Hyperspherical Three-Body Scattering

Core types, coordinate maps, hyperspherical harmonic bases, and channel operators for the
formalization of S. L. Yakovlev, *Wave function asymptotics for scattering of three particles with
Coulomb interaction* (`arXiv:2206.07374`).

## Main declarations

* `ConfigSpace`, `HyperSphere`, `hyperSphereMeasure`: six-dimensional Jacobi configuration space,
  unit hypersphere $S^5$, and canonical spherical surface measure.
* `jacobiSplit`, `jacobiX`, `jacobiY`, `jacobiPair`, `JacobiFrame`, `jacobiXβ`, `jacobiYβ`,
  `jacobiBlockRotation`, `canonicalJacobiFrame`: orthogonal Jacobi coordinate splittings and
  channel transformations.
* `hyperradius`, `hyperangle`, `hyperEll`: hyperspherical radius, hyperangle, and grand orbital
  angular momentum parameter $\ell_k = k + 3/2$.
* `mapPoly6D`, `canonicalHarmonicPoly6D`, `HypersphericalHarmonicBasis`,
  `canonicalHypersphericalHarmonics`: $L^2(S^5)$-orthonormal hyperspherical harmonic systems.
* `unitSphereProj`, `hypersphericalWave`, `hypersphericalScatteringWave`, `channelPotential`:
  finite-mode partial-wave expansions and coupled-channel potential matrix elements.

## Source correspondence

* `3B-Coulomb-en.tex` (Section 2, lines 96–170):
  - `ConfigSpace`, `HyperSphere`, `jacobiSplit`, `JacobiFrame`, `canonicalJacobiFrame`,
    `hyperradius`, `hyperangle`, `hyperEll`, `HypersphericalHarmonicBasis`,
    `hypersphericalWave`, `hypersphericalScatteringWave`, `channelPotential`.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set
open scoped Real Topology

namespace Papers.arxiv_2206_07374

/-! ### Six-dimensional Jacobi configuration space and orthogonal Jacobi frames -/

/-- Six-dimensional reduced Jacobi configuration space $\mathbb{R}^6$. -/
abbrev ConfigSpace : Type := EuclideanSpace ℝ (Fin 6)

theorem ConfigSpace_def : ConfigSpace = EuclideanSpace ℝ (Fin 6) := rfl

/-- Unit hypersphere $S^5 \subset \mathbb{R}^6$ of hyperangular configurations. -/
abbrev HyperSphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1

theorem HyperSphere_def : HyperSphere = Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 := rfl

/-- Canonical spherical surface measure on $S^5$. -/
def hyperSphereMeasure : Measure HyperSphere :=
  (MeasureTheory.volume : Measure ConfigSpace).toSphere

theorem hyperSphereMeasure_def :
    hyperSphereMeasure = (MeasureTheory.volume : Measure ConfigSpace).toSphere := by rfl

scoped instance instIsFiniteMeasureHyperSphereMeasure : IsFiniteMeasure hyperSphereMeasure :=
  inferInstanceAs (IsFiniteMeasure (MeasureTheory.volume : Measure ConfigSpace).toSphere)

scoped instance instIsOpenPosMeasureHyperSphereMeasure :
    Measure.IsOpenPosMeasure hyperSphereMeasure :=
  inferInstanceAs (Measure.IsOpenPosMeasure (MeasureTheory.volume : Measure ConfigSpace).toSphere)

private lemma withLp_prod_ext {p : ENNReal} {α β : Type*} {x y : WithLp p (α × β)}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective p (Prod.ext h1 h2)

/-- Isometric splitting of $\mathbb{R}^6$ into the $L^2$ orthogonal direct sum of two
three-dimensional Jacobi coordinate spaces $\mathbb{R}^3 \oplus_2 \mathbb{R}^3$. -/
def jacobiSplit :
    ConfigSpace ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) where
  toFun X := WithLp.toLp 2
    (WithLp.toLp 2 fun i : Fin 3 ↦ X ⟨i.1, by omega⟩,
     WithLp.toLp 2 fun i : Fin 3 ↦ X ⟨i.1 + 3, by omega⟩)
  invFun p := WithLp.toLp 2 fun i : Fin 6 ↦
    if h : i.1 < 3 then p.fst ⟨i.1, h⟩ else p.snd ⟨i.1 - 3, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv X := by
    ext i; rcases Nat.lt_or_ge i.1 3 with hi | hi
    · simp [hi]
    · have hadd : i.1 - 3 + 3 = i.1 := by omega
      simp [not_lt.mpr hi, hadd]
  right_inv p := by refine withLp_prod_ext ?_ ?_ <;> ext i <;> simp
  norm_map' X := by
    change ‖WithLp.toLp 2 (WithLp.toLp 2 fun i : Fin 3 ↦ X ⟨i.1, by omega⟩,
      WithLp.toLp 2 fun i : Fin 3 ↦ X ⟨i.1 + 3, by omega⟩)‖ = ‖X‖
    rw [WithLp.prod_norm_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, Fin.sum_univ_six]
    congr 1; simp only [add_assoc]; rfl

/-- First three-dimensional Jacobi vector $\bm{x}$ extracted from $X \in \mathbb{R}^6$. -/
def jacobiX (X : ConfigSpace) : EuclideanSpace ℝ (Fin 3) := (jacobiSplit X).fst

theorem jacobiX_def (X : ConfigSpace) : jacobiX X = (jacobiSplit X).fst := by rfl

@[simp, grind =]
theorem jacobiX_apply (X : ConfigSpace) (i : Fin 3) : jacobiX X i = X ⟨i.1, by omega⟩ := by rfl

/-- Second three-dimensional Jacobi vector $\bm{y}$ extracted from $X \in \mathbb{R}^6$. -/
def jacobiY (X : ConfigSpace) : EuclideanSpace ℝ (Fin 3) := (jacobiSplit X).snd

theorem jacobiY_def (X : ConfigSpace) : jacobiY X = (jacobiSplit X).snd := by rfl

@[simp, grind =]
theorem jacobiY_apply (X : ConfigSpace) (i : Fin 3) : jacobiY X i = X ⟨i.1 + 3, by omega⟩ := by rfl

/-- Inverse pairing assembling two three-dimensional Jacobi vectors into $X \in \mathbb{R}^6$. -/
def jacobiPair (x y : EuclideanSpace ℝ (Fin 3)) : ConfigSpace :=
  jacobiSplit.symm (WithLp.toLp 2 (x, y))

theorem jacobiPair_def (x y : EuclideanSpace ℝ (Fin 3)) :
    jacobiPair x y = jacobiSplit.symm (WithLp.toLp 2 (x, y)) := by rfl

@[simp, grind =]
theorem jacobiX_jacobiPair (x y : EuclideanSpace ℝ (Fin 3)) :
    jacobiX (jacobiPair x y) = x := by
  simp [jacobiX_def, jacobiPair_def]

@[simp, grind =]
theorem jacobiY_jacobiPair (x y : EuclideanSpace ℝ (Fin 3)) :
    jacobiY (jacobiPair x y) = y := by
  simp [jacobiY_def, jacobiPair_def]

@[simp, grind =]
theorem jacobiPair_jacobiX_jacobiY (X : ConfigSpace) :
    jacobiPair (jacobiX X) (jacobiY X) = X := by
  rw [jacobiPair_def, jacobiX_def, jacobiY_def]
  exact jacobiSplit.symm_apply_apply X

@[simp, grind =]
theorem jacobiX_add (X Y : ConfigSpace) : jacobiX (X + Y) = jacobiX X + jacobiX Y := by
  ext i; simp

@[simp, grind =]
theorem jacobiY_add (X Y : ConfigSpace) : jacobiY (X + Y) = jacobiY X + jacobiY Y := by
  ext i; simp

@[simp, grind =]
theorem jacobiX_smul (c : ℝ) (X : ConfigSpace) : jacobiX (c • X) = c • jacobiX X := by
  ext i; simp

@[simp, grind =]
theorem jacobiY_smul (c : ℝ) (X : ConfigSpace) : jacobiY (c • X) = c • jacobiY X := by
  ext i; simp

theorem jacobiPair_add (a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin 3)) :
    jacobiPair (a₁ + a₂) (b₁ + b₂) = jacobiPair a₁ b₁ + jacobiPair a₂ b₂ := by
  simp only [jacobiPair_def, ← map_add, ← WithLp.toLp_add, Prod.mk_add_mk]

theorem jacobiPair_smul (c : ℝ) (a b : EuclideanSpace ℝ (Fin 3)) :
    jacobiPair (c • a) (c • b) = c • jacobiPair a b := by
  simp only [jacobiPair_def, ← map_smul, ← WithLp.toLp_smul, Prod.smul_mk]

/-- Squared Euclidean norm in $\mathbb{R}^6$ decomposes as $\|\bm{x}\|^2 + \|\bm{y}\|^2$. -/
theorem norm_sq_eq_jacobi_norm_sq (X : ConfigSpace) :
    ‖X‖ ^ 2 = ‖jacobiX X‖ ^ 2 + ‖jacobiY X‖ ^ 2 := by
  rw [← jacobiSplit.norm_map X, WithLp.prod_norm_sq_eq_of_L2, jacobiX_def, jacobiY_def]

/-- Orthogonal Jacobi frame indexing three channel pairs $(\bm{x}_\beta, \bm{y}_\beta)$
related by orthogonal transformations on $\mathbb{R}^6$. -/
@[ext]
structure JacobiFrame where
  /-- Orthogonal coordinate rotation on $\mathbb{R}^6$ for channel $\beta \in \{0, 1, 2\}$. -/
  rot : Fin 3 → ConfigSpace ≃ₗᵢ[ℝ] ConfigSpace
  rot_zero : rot 0 = LinearIsometryEquiv.refl ℝ ConfigSpace

/-- First Jacobi vector $\bm{x}_\beta$ in channel $\beta \in \{0, 1, 2\}$. -/
def jacobiXβ (frame : JacobiFrame) (β : Fin 3) (X : ConfigSpace) : EuclideanSpace ℝ (Fin 3) :=
  jacobiX (frame.rot β X)

theorem jacobiXβ_def (frame : JacobiFrame) (β : Fin 3) (X : ConfigSpace) :
    jacobiXβ frame β X = jacobiX (frame.rot β X) := by rfl

@[simp, grind =]
theorem jacobiXβ_zero (frame : JacobiFrame) (X : ConfigSpace) :
    jacobiXβ frame 0 X = jacobiX X := by
  simp [jacobiXβ_def, frame.rot_zero]

@[simp, grind =]
theorem jacobiXβ_smul (frame : JacobiFrame) (β : Fin 3) (c : ℝ) (X : ConfigSpace) :
    jacobiXβ frame β (c • X) = c • jacobiXβ frame β X := by
  rw [jacobiXβ_def frame, map_smul, jacobiX_smul, jacobiXβ_def frame]

/-- Second Jacobi vector $\bm{y}_\beta$ in channel $\beta \in \{0, 1, 2\}$. -/
def jacobiYβ (frame : JacobiFrame) (β : Fin 3) (X : ConfigSpace) : EuclideanSpace ℝ (Fin 3) :=
  jacobiY (frame.rot β X)

theorem jacobiYβ_def (frame : JacobiFrame) (β : Fin 3) (X : ConfigSpace) :
    jacobiYβ frame β X = jacobiY (frame.rot β X) := by rfl

@[simp, grind =]
theorem jacobiYβ_zero (frame : JacobiFrame) (X : ConfigSpace) :
    jacobiYβ frame 0 X = jacobiY X := by
  simp [jacobiYβ_def, frame.rot_zero]

@[simp, grind =]
theorem jacobiYβ_smul (frame : JacobiFrame) (β : Fin 3) (c : ℝ) (X : ConfigSpace) :
    jacobiYβ frame β (c • X) = c • jacobiYβ frame β X := by
  rw [jacobiYβ_def frame, map_smul, jacobiY_smul, jacobiYβ_def frame]

/-- Orthogonal $6 \times 6$ block rotation mixing the two three-dimensional Jacobi vectors by
angle $\theta$: $(\bm{x}, \bm{y}) \mapsto (\cos\theta\,\bm{x} + \sin\theta\,\bm{y},
-\sin\theta\,\bm{x} + \cos\theta\,\bm{y})$. -/
def jacobiBlockRotation (θ : ℝ) : ConfigSpace ≃ₗᵢ[ℝ] ConfigSpace where
  toFun X := jacobiPair
    (Real.cos θ • jacobiX X + Real.sin θ • jacobiY X)
    ((-Real.sin θ) • jacobiX X + Real.cos θ • jacobiY X)
  invFun X := jacobiPair
    (Real.cos θ • jacobiX X - Real.sin θ • jacobiY X)
    (Real.sin θ • jacobiX X + Real.cos θ • jacobiY X)
  map_add' X Y := by
    rw [← jacobiPair_add, jacobiX_add, jacobiY_add]; congr 1 <;> module
  map_smul' c X := by
    rw [RingHom.id_apply, ← jacobiPair_smul, jacobiX_smul, jacobiY_smul]; congr 1 <;> module
  left_inv X := by
    conv_rhs => rw [← jacobiPair_jacobiX_jacobiY X]
    simp only [jacobiX_jacobiPair, jacobiY_jacobiPair]
    congr 1 <;> ext i <;> simp <;> ring_nf <;> rw [Real.cos_sq'] <;> ring
  right_inv X := by
    conv_rhs => rw [← jacobiPair_jacobiX_jacobiY X]
    simp only [jacobiX_jacobiPair, jacobiY_jacobiPair]
    congr 1 <;> ext i <;> simp <;> ring_nf <;> rw [Real.cos_sq'] <;> ring
  norm_map' X := by
    have hnorm (a b : EuclideanSpace ℝ (Fin 3)) :
        ‖jacobiPair a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      rw [norm_sq_eq_jacobi_norm_sq, jacobiX_jacobiPair, jacobiY_jacobiPair]
    change ‖jacobiPair _ _‖ = ‖X‖
    rw [← Real.sqrt_sq (norm_nonneg (jacobiPair _ _)), ← Real.sqrt_sq (norm_nonneg X),
      hnorm, norm_sq_eq_jacobi_norm_sq X]
    simp only [norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, mul_pow, sq_abs]
    congr 1; ring_nf; rw [Real.cos_sq']; ring

theorem jacobiBlockRotation_apply (θ : ℝ) (X : ConfigSpace) :
    jacobiBlockRotation θ X = jacobiPair
      (Real.cos θ • jacobiX X + Real.sin θ • jacobiY X)
      ((-Real.sin θ) • jacobiX X + Real.cos θ • jacobiY X) := by rfl

@[simp, grind =]
theorem jacobiBlockRotation_zero :
    jacobiBlockRotation 0 = LinearIsometryEquiv.refl ℝ ConfigSpace := by
  ext X i; rw [jacobiBlockRotation_apply]; simp

@[simp, grind =]
theorem jacobiX_jacobiBlockRotation (θ : ℝ) (X : ConfigSpace) :
    jacobiX (jacobiBlockRotation θ X) =
      Real.cos θ • jacobiX X + Real.sin θ • jacobiY X := by
  rw [jacobiBlockRotation_apply, jacobiX_jacobiPair]

@[simp, grind =]
theorem jacobiY_jacobiBlockRotation (θ : ℝ) (X : ConfigSpace) :
    jacobiY (jacobiBlockRotation θ X) =
      (-Real.sin θ) • jacobiX X + Real.cos θ • jacobiY X := by
  rw [jacobiBlockRotation_apply, jacobiY_jacobiPair]

/-- Canonical equal-mass Jacobi frame with $2\pi\beta/3$ rotations for $\beta \in \{0, 1, 2\}$. -/
def canonicalJacobiFrame : JacobiFrame where
  rot β := jacobiBlockRotation (2 * Real.pi * (β : ℝ) / 3)
  rot_zero := by simp [jacobiBlockRotation_zero]

theorem canonicalJacobiFrame_def : canonicalJacobiFrame.rot = fun β : Fin 3 ↦
    jacobiBlockRotation (2 * Real.pi * (β : ℝ) / 3) := by rfl

@[simp, grind =]
theorem jacobiXβ_canonicalJacobiFrame (β : Fin 3) (X : ConfigSpace) :
    jacobiXβ canonicalJacobiFrame β X =
      Real.cos (2 * Real.pi * (β : ℝ) / 3) • jacobiX X +
        Real.sin (2 * Real.pi * (β : ℝ) / 3) • jacobiY X := by
  simp [jacobiXβ_def, canonicalJacobiFrame_def]

@[simp, grind =]
theorem jacobiYβ_canonicalJacobiFrame (β : Fin 3) (X : ConfigSpace) :
    jacobiYβ canonicalJacobiFrame β X =
      (-Real.sin (2 * Real.pi * (β : ℝ) / 3)) • jacobiX X +
        Real.cos (2 * Real.pi * (β : ℝ) / 3) • jacobiY X := by
  simp [jacobiYβ_def, canonicalJacobiFrame_def]

scoped instance instNonemptyJacobiFrame : Nonempty JacobiFrame := ⟨canonicalJacobiFrame⟩

/-- Hyperradius $R = \|X\|$ on six-dimensional configuration space. -/
def hyperradius (X : ConfigSpace) : ℝ := ‖X‖

theorem hyperradius_def (X : ConfigSpace) : hyperradius X = ‖X‖ := by rfl

/-- Frame independence of the hyperradius: $R = \sqrt{\|\bm{x}_\beta\|^2 + \|\bm{y}_\beta\|^2}$
for every Jacobi frame and channel index $\beta \in \{0, 1, 2\}$. -/
theorem hyperradius_eq_sqrt_jacobi_sq (frame : JacobiFrame) (β : Fin 3) (X : ConfigSpace) :
    hyperradius X = √(‖jacobiXβ frame β X‖ ^ 2 + ‖jacobiYβ frame β X‖ ^ 2) := by
  rw [jacobiXβ_def, jacobiYβ_def, ← norm_sq_eq_jacobi_norm_sq,
    (frame.rot β).norm_map X, Real.sqrt_sq (norm_nonneg X), hyperradius_def]

/-- Hyperangle $\alpha = \arctan(\|\bm{y}\| / \|\bm{x}\|) \in [0, \pi/2]$ (taking value $\pi/2$
when $\bm{x} = 0$). -/
def hyperangle (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if x = 0 then Real.pi / 2 else Real.arctan (‖y‖ / ‖x‖)

theorem hyperangle_def (x y : EuclideanSpace ℝ (Fin 3)) :
    hyperangle x y = if x = 0 then Real.pi / 2 else Real.arctan (‖y‖ / ‖x‖) := by rfl

theorem hyperangle_eq_arctan {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    hyperangle x y = Real.arctan (‖y‖ / ‖x‖) := by
  rw [hyperangle_def]; split_ifs with h <;> [exact (hx h).elim; rfl]

@[simp, grind =]
theorem hyperangle_zero_left (y : EuclideanSpace ℝ (Fin 3)) : hyperangle 0 y = Real.pi / 2 := by
  rw [hyperangle_def]; split_ifs with h <;> [rfl; exact (h rfl).elim]

private lemma sqrt_one_add_div_sq {a b : ℝ} (ha : 0 < a) :
    √(1 + (b / a) ^ 2) = √(a ^ 2 + b ^ 2) / a := by
  calc √(1 + (b / a) ^ 2) = √((a ^ 2 + b ^ 2) / a ^ 2) := by congr 1; field_simp
    _ = √(a ^ 2 + b ^ 2) / √(a ^ 2) := Real.sqrt_div (by positivity) _
    _ = √(a ^ 2 + b ^ 2) / a := by rw [Real.sqrt_sq ha.le]

/-- Exact cosine formula $\cos\alpha = \|\bm{x}\| / \sqrt{\|\bm{x}\|^2 + \|\bm{y}\|^2}$
and positivity of the denominator whenever $(\bm{x}, \bm{y}) \ne (0, 0)$. -/
theorem cos_hyperangle_eq {x y : EuclideanSpace ℝ (Fin 3)} (hxy : (x, y) ≠ (0, 0)) :
    0 < √(‖x‖ ^ 2 + ‖y‖ ^ 2) ∧ Real.cos (hyperangle x y) = ‖x‖ / √(‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hsum_pos : 0 < ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    by_contra hle; push Not at hle
    have hx0 : ‖x‖ = 0 := by nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
    have hy0 : ‖y‖ = 0 := by nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
    exact hxy (Prod.ext (norm_eq_zero.mp hx0) (norm_eq_zero.mp hy0))
  refine ⟨Real.sqrt_pos.mpr hsum_pos, ?_⟩
  by_cases hx : x = 0
  · subst hx; simp [hyperangle_zero_left]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [hyperangle_eq_arctan hx, Real.cos_arctan, sqrt_one_add_div_sq hxpos, one_div_div]

/-- Exact sine formula $\sin\alpha = \|\bm{y}\| / \sqrt{\|\bm{x}\|^2 + \|\bm{y}\|^2}$
whenever $(\bm{x}, \bm{y}) \ne (0, 0)$. -/
theorem sin_hyperangle_eq {x y : EuclideanSpace ℝ (Fin 3)} (hxy : (x, y) ≠ (0, 0)) :
    Real.sin (hyperangle x y) = ‖y‖ / √(‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  by_cases hx : x = 0
  · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr fun hy ↦ hxy (Prod.ext hx hy)
    rw [hx, hyperangle_zero_left, Real.sin_pi_div_two]
    simp [Real.sqrt_sq hypos.le, div_self hypos.ne']
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [hyperangle_eq_arctan hx, Real.sin_arctan, sqrt_one_add_div_sq hxpos]; field_simp

/-- On the unit hypersphere $S^5$, $\cos\alpha_\beta = \|\bm{x}_\beta\|$ and
$\sin\alpha_\beta = \|\bm{y}_\beta\|$. -/
theorem cos_sin_hyperangle_on_sphere (frame : JacobiFrame) (β : Fin 3) (u : HyperSphere) :
    Real.cos (hyperangle (jacobiXβ frame β u) (jacobiYβ frame β u)) =
      ‖jacobiXβ frame β u‖ ∧
    Real.sin (hyperangle (jacobiXβ frame β u) (jacobiYβ frame β u)) =
      ‖jacobiYβ frame β u‖ := by
  have hu_norm : ‖(u : ConfigSpace)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hsq : √(‖jacobiXβ frame β u‖ ^ 2 + ‖jacobiYβ frame β u‖ ^ 2) = 1 := by
    rw [← hyperradius_eq_sqrt_jacobi_sq frame β u, hyperradius_def, hu_norm]
  have hne : (jacobiXβ frame β u, jacobiYβ frame β u) ≠ (0, 0) := by
    intro h
    have ⟨hx0, hy0⟩ := Prod.ext_iff.mp h
    dsimp only at hx0 hy0
    have h0 : (0 : ℝ) = 1 := by
      calc (0 : ℝ) = √(‖(0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 +
            ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2) := by simp
        _ = √(‖jacobiXβ frame β u‖ ^ 2 + ‖jacobiYβ frame β u‖ ^ 2) := by rw [hx0, hy0]
        _ = 1 := hsq
    exact zero_ne_one h0
  refine ⟨?_, ?_⟩
  · simpa [hsq] using (cos_hyperangle_eq hne).2
  · simpa [hsq] using sin_hyperangle_eq hne

/-! ### Grand orbital angular momentum and hyperspherical harmonics -/

/-- Grand orbital angular momentum parameter $\ell_k = k + 3/2$ in $\mathbb{R}^6$. -/
def hyperEll (k : ℕ) : ℝ := (k : ℝ) + 3 / 2

theorem hyperEll_def (k : ℕ) : hyperEll k = (k : ℝ) + 3 / 2 := by rfl

theorem hyperEll_nonneg (k : ℕ) : 0 ≤ hyperEll k := by rw [hyperEll_def]; positivity

theorem hyperEll_pos (k : ℕ) : 0 < hyperEll k := by rw [hyperEll_def]; positivity

/-- Coordinatewise real-linear projection of a complex 6-variable polynomial. -/
def mapPoly6D (f : ℂ →+ ℝ) (P : MvPolynomial (Fin 6) ℂ) : MvPolynomial (Fin 6) ℝ :=
  ∑ d ∈ P.support, MvPolynomial.monomial d (f (P.coeff d))

theorem mapPoly6D_def (f : ℂ →+ ℝ) (P : MvPolynomial (Fin 6) ℂ) :
    mapPoly6D f P = ∑ d ∈ P.support, MvPolynomial.monomial d (f (P.coeff d)) := by rfl

private lemma coeff_mapPoly6D (f : ℂ →+ ℝ) (P : MvPolynomial (Fin 6) ℂ) (m : Fin 6 →₀ ℕ) :
    (mapPoly6D f P).coeff m = f (P.coeff m) := by
  classical
  rw [mapPoly6D_def, MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦ (hb h).elim)
      (fun h ↦ (h hm).elim), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  · rw [Finset.sum_eq_zero (fun b hb ↦ ite_eq_right_iff.mpr fun h ↦
      False.elim (by subst h; exact hm hb)), MvPolynomial.notMem_support_iff.mp hm, map_zero]

private lemma pderiv_mapPoly6D (f : ℂ →+ ℝ) (hf : ∀ (z : ℂ) (r : ℝ), f (z * r) = f z * r)
    (i : Fin 6) (P : MvPolynomial (Fin 6) ℂ) :
    MvPolynomial.pderiv i (mapPoly6D f P) = mapPoly6D f (MvPolynomial.pderiv i P) := by
  ext m; rw [MvPolynomial.coeff_pderiv, coeff_mapPoly6D, coeff_mapPoly6D, MvPolynomial.coeff_pderiv,
    show ((m i : ℂ) + 1) = (((m i : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, hf]

theorem eval_mapPoly6D (f : ℂ →+ ℝ) (hf : ∀ (z : ℂ) (r : ℝ), f (z * r) = f z * r)
    (P : MvPolynomial (Fin 6) ℂ) (x : Fin 6 → ℝ) :
    MvPolynomial.eval x (mapPoly6D f P) = f (MvPolynomial.eval (fun i ↦ (x i : ℂ)) P) := by
  classical
  conv_rhs => rw [← P.support_sum_monomial_coeff]
  rw [mapPoly6D_def, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  have hprod : (d.prod fun i e ↦ (x i : ℂ) ^ e) = ((d.prod fun i e ↦ x i ^ e : ℝ) : ℂ) := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    push_cast; rfl
  rw [hprod, hf]

theorem harmonic_mapPoly6D (f : ℂ →+ ℝ) (hf : ∀ (z : ℂ) (r : ℝ), f (z * r) = f z * r)
    {P : MvPolynomial (Fin 6) ℂ} {k : ℕ}
    (hhom : P.IsHomogeneous k) (hlap : MvPolynomial.laplacian P = 0) :
    mapPoly6D f P ∈ MvPolynomial.harmonicSubmodule (Fin 6) ℝ k := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff]
  refine ⟨?_, ?_⟩
  · rw [mapPoly6D_def]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
    have hdeg : Finsupp.degree d = k := by
      have h := hhom (MvPolynomial.mem_support_iff.mp hd)
      simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at h; exact h
    exact MvPolynomial.isHomogeneous_monomial _ hdeg
  · rw [MvPolynomial.laplacian_apply]; simp_rw [pderiv_mapPoly6D f hf]
    ext m; have hlapm := congrArg (fun q : MvPolynomial (Fin 6) ℂ ↦ q.coeff m) hlap
    rw [MvPolynomial.laplacian_apply, MvPolynomial.coeff_sum] at hlapm
    rw [MvPolynomial.coeff_sum]; simp_rw [coeff_mapPoly6D]; rw [← map_sum, hlapm]
    change f 0 = (0 : ℝ); exact map_zero f

theorem complexPlanarPoly_isHomogeneous (k : ℕ) :
    ((MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1 :
      MvPolynomial (Fin 6) ℂ) ^ k).IsHomogeneous k := by
  have hZ : (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1 :
      MvPolynomial (Fin 6) ℂ).IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X ℂ 0).add ((MvPolynomial.isHomogeneous_X ℂ 1).C_mul Complex.I)
  simpa only [one_mul] using hZ.pow k

theorem complexPlanarPoly_laplacian (k : ℕ) : MvPolynomial.laplacian
    ((MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1 :
      MvPolynomial (Fin 6) ℂ) ^ k) = 0 := by
  set Z : MvPolynomial (Fin 6) ℂ := MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1
  have hp0 : MvPolynomial.pderiv 0 Z = 1 := by simp [Z]
  have hp1 : MvPolynomial.pderiv 1 Z = MvPolynomial.C Complex.I := by simp [Z]
  have hp25 : ∀ i : Fin 6, 2 ≤ i.1 → MvPolynomial.pderiv i Z = 0 := by
    intro i hi; fin_cases i <;> simp_all [Z]
  have hp2 := hp25 2 (by decide); have hp3 := hp25 3 (by decide)
  have hp4 := hp25 4 (by decide); have hp5 := hp25 5 (by decide)
  rw [MvPolynomial.laplacian_apply, Fin.sum_univ_six]
  simp only [MvPolynomial.pderiv_pow, hp0, hp1, hp2, hp3, hp4, hp5, mul_one, mul_zero, map_zero]
  have hII : MvPolynomial.C Complex.I * MvPolynomial.C Complex.I =
      (-1 : MvPolynomial (Fin 6) ℂ) := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  have h1 : MvPolynomial.pderiv 1 ((k : MvPolynomial (Fin 6) ℂ) * Z ^ (k - 1) *
      MvPolynomial.C Complex.I) =
      -((k : MvPolynomial (Fin 6) ℂ) * ((k - 1 : ℕ) : MvPolynomial (Fin 6) ℂ) *
        Z ^ (k - 1 - 1)) := by
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, mul_zero, add_zero,
      ← MvPolynomial.C_eq_natCast, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, hp1]
    calc MvPolynomial.C (k : ℂ) * (((k - 1 : ℕ) : MvPolynomial (Fin 6) ℂ) *
            Z ^ (k - 1 - 1) * MvPolynomial.C Complex.I) * MvPolynomial.C Complex.I
        = MvPolynomial.C (k : ℂ) * ((k - 1 : ℕ) : MvPolynomial (Fin 6) ℂ) *
            Z ^ (k - 1 - 1) * (MvPolynomial.C Complex.I * MvPolynomial.C Complex.I) := by ring
      _ = _ := by rw [hII, MvPolynomial.C_eq_natCast]; ring
  have h0 : MvPolynomial.pderiv 0 ((k : MvPolynomial (Fin 6) ℂ) * Z ^ (k - 1)) =
      (k : MvPolynomial (Fin 6) ℂ) * ((k - 1 : ℕ) : MvPolynomial (Fin 6) ℂ) * Z ^ (k - 1 - 1) := by
    rw [← MvPolynomial.C_eq_natCast, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, hp0,
      mul_one, MvPolynomial.C_eq_natCast]; ring
  rw [h0, h1]; ring

/-- Explicit degree-$k$ harmonic homogeneous polynomial $\mathrm{Re}\bigl((X_0 + i X_1)^k\bigr)$
on $\mathbb{R}^6$. -/
def canonicalHarmonicPoly6D (k : ℕ) : MvPolynomial (Fin 6) ℝ :=
  mapPoly6D Complex.reCLM.toAddMonoidHom
    ((MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) ^ k)

theorem canonicalHarmonicPoly6D_def (k : ℕ) : canonicalHarmonicPoly6D k =
    mapPoly6D Complex.reCLM.toAddMonoidHom
      ((MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) ^ k) := by rfl

@[simp, grind =]
theorem eval_canonicalHarmonicPoly6D (k : ℕ) (x : Fin 6 → ℝ) :
    MvPolynomial.eval x (canonicalHarmonicPoly6D k) =
      (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ k).re := by
  rw [canonicalHarmonicPoly6D_def]
  exact (eval_mapPoly6D Complex.reCLM.toAddMonoidHom (fun z r ↦ by simp) _ x).trans (by simp)

/-- Every `canonicalHarmonicPoly6D k` belongs to the degree-$k$ harmonic polynomial submodule
of $\mathbb{R}^6$. -/
theorem canonicalHarmonicPoly6D_mem_harmonicSubmodule (k : ℕ) :
    canonicalHarmonicPoly6D k ∈ MvPolynomial.harmonicSubmodule (Fin 6) ℝ k :=
  harmonic_mapPoly6D Complex.reCLM.toAddMonoidHom (fun z r ↦ by simp)
    (complexPlanarPoly_isHomogeneous k) (complexPlanarPoly_laplacian k)

/-- `canonicalHarmonicPoly6D k` is nonvanishing for every degree $k \in \mathbb{N}$. -/
theorem canonicalHarmonicPoly6D_ne_zero (k : ℕ) : canonicalHarmonicPoly6D k ≠ 0 := by
  intro h; have hev := congrArg (MvPolynomial.eval (Pi.single 0 (1 : ℝ))) h; simp at hev

/-- Orthonormal system of spherical harmonics $\{Y_K\}_{K \in \mathbb{N}}$ on $S^5$, realized
as restrictions of complex degree-`deg K` harmonic homogeneous polynomials and orthonormal in
$L^2(S^5, \mathrm{hyperSphereMeasure})$. -/
structure HypersphericalHarmonicBasis where
  /-- Polynomial degree $k$ (grand orbital quantum number) of mode $K$. -/
  deg : ℕ → ℕ
  /-- Real part degree-`deg K` harmonic homogeneous polynomial on $\mathbb{R}^6$. -/
  polyRe : ℕ → MvPolynomial (Fin 6) ℝ
  /-- Imaginary part degree-`deg K` harmonic homogeneous polynomial on $\mathbb{R}^6$. -/
  polyIm : ℕ → MvPolynomial (Fin 6) ℝ
  polyRe_mem : ∀ K : ℕ, polyRe K ∈ MvPolynomial.harmonicSubmodule (Fin 6) ℝ (deg K)
  polyIm_mem : ∀ K : ℕ, polyIm K ∈ MvPolynomial.harmonicSubmodule (Fin 6) ℝ (deg K)
  /-- Complex-valued spherical harmonic $Y_K : S^5 \to \mathbb{C}$. -/
  Y : ℕ → HyperSphere → ℂ
  Y_eq : ∀ (K : ℕ) (u : HyperSphere), Y K u =
      ((MvPolynomial.eval (fun i ↦ (u : ConfigSpace) i) (polyRe K) : ℝ) : ℂ) +
        Complex.I * ((MvPolynomial.eval (fun i ↦ (u : ConfigSpace) i) (polyIm K) : ℝ) : ℂ)
  orthonormal : ∀ K K' : ℕ, ∫ u : HyperSphere, star (Y K u) * Y K' u ∂hyperSphereMeasure =
      if K = K' then 1 else 0

namespace HypersphericalHarmonicBasis

theorem contDiff_ambient (B : HypersphericalHarmonicBasis) (K : ℕ) :
    ContDiff ℝ ⊤ (fun X : ConfigSpace ↦ ((MvPolynomial.eval (fun i ↦ X i) (B.polyRe K) : ℝ) : ℂ) +
        Complex.I * ((MvPolynomial.eval (fun i ↦ X i) (B.polyIm K) : ℝ) : ℂ)) :=
  (Complex.ofRealCLM.contDiff.comp (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin 6) ℝ).toContinuousLinearMap (B.polyRe K)).contDiff).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin 6) ℝ).toContinuousLinearMap (B.polyIm K)).contDiff))

@[fun_prop]
theorem continuous (B : HypersphericalHarmonicBasis) (K : ℕ) : Continuous (B.Y K) := by
  have heq : B.Y K = (fun X : ConfigSpace ↦
      ((MvPolynomial.eval (fun i ↦ X i) (B.polyRe K) : ℝ) : ℂ) +
        Complex.I * ((MvPolynomial.eval (fun i ↦ X i) (B.polyIm K) : ℝ) : ℂ)) ∘
      ((↑) : HyperSphere → ConfigSpace) := funext (B.Y_eq K)
  rw [heq]; exact (B.contDiff_ambient K).continuous.comp continuous_subtype_val

theorem exists_norm_le (B : HypersphericalHarmonicBasis) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : HyperSphere, ‖B.Y K u‖ ≤ C := by
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMaxOn
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩, Set.mem_univ _⟩ (B.continuous K).norm.continuousOn
  exact ⟨‖B.Y K u₀‖, norm_nonneg _, fun u ↦ hu₀ (Set.mem_univ u)⟩

theorem integrable (B : HypersphericalHarmonicBasis) (K : ℕ) :
    Integrable (B.Y K) hyperSphereMeasure :=
  (B.continuous K).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end HypersphericalHarmonicBasis

private def planeRot01 (θ : ℝ) : ConfigSpace ≃ₗᵢ[ℝ] ConfigSpace where
  toFun X := WithLp.toLp 2 ![
    Real.cos θ * X 0 - Real.sin θ * X 1, Real.sin θ * X 0 + Real.cos θ * X 1, X 2, X 3, X 4, X 5]
  invFun X := WithLp.toLp 2 ![
    Real.cos θ * X 0 + Real.sin θ * X 1, -Real.sin θ * X 0 + Real.cos θ * X 1, X 2, X 3, X 4, X 5]
  map_add' X Y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c X := by ext i; fin_cases i <;> simp <;> ring
  left_inv X := by ext i; fin_cases i <;> simp <;> ring_nf <;> rw [Real.cos_sq'] <;> ring
  right_inv X := by ext i; fin_cases i <;> simp <;> ring_nf <;> rw [Real.cos_sq'] <;> ring
  norm_map' X := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_six, Fin.sum_univ_six]
    simp only [Real.norm_eq_abs, sq_abs]
    change √((Real.cos θ * X 0 - Real.sin θ * X 1) ^ 2 + (Real.sin θ * X 0 + Real.cos θ * X 1) ^ 2 +
        X 2 ^ 2 + X 3 ^ 2 + X 4 ^ 2 + X 5 ^ 2) =
      √(X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 + X 4 ^ 2 + X 5 ^ 2)
    congr 1; ring_nf; rw [Real.cos_sq']; ring

private lemma canonicalModeNormSq_pos (k : ℕ) : 0 < ∫ u : HyperSphere,
    (((u : ConfigSpace) 0) ^ 2 + ((u : ConfigSpace) 1) ^ 2) ^ k ∂hyperSphereMeasure := by
  let f : HyperSphere → ℝ := fun u ↦ (((u : ConfigSpace) 0) ^ 2 + ((u : ConfigSpace) 1) ^ 2) ^ k
  have hf_cont : Continuous f := by fun_prop
  have hf_int : Integrable f hyperSphereMeasure :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu0 : f ⟨EuclideanSpace.single 0 1, by simp⟩ ≠ 0 := by simp [f]
  exact (integral_pos_iff_support_of_nonneg (fun u ↦ by positivity) hf_int).2
    (hf_cont.isOpen_support.measure_pos hyperSphereMeasure ⟨_, hu0⟩)

private lemma integral_planarHarmonic_ne {K K' : ℕ} (hKK' : K ≠ K') : ∫ u : HyperSphere,
    star ((((u : ConfigSpace) 0 : ℂ) + Complex.I * ((u : ConfigSpace) 1 : ℂ)) ^ K) *
      (((u : ConfigSpace) 0 : ℂ) + Complex.I * ((u : ConfigSpace) 1 : ℂ)) ^ K'
    ∂hyperSphereMeasure = 0 := by
  let z : HyperSphere → ℂ := fun u ↦
    ((u : ConfigSpace) 0 : ℂ) + Complex.I * ((u : ConfigSpace) 1 : ℂ)
  have hne_real : (K' : ℝ) - (K : ℝ) ≠ 0 :=
    fun h ↦ hKK' (Nat.cast_injective (sub_eq_zero.mp h).symm)
  let θ : ℝ := Real.pi / ((K' : ℝ) - (K : ℝ))
  have hemp : MeasurableEmbedding ((planeRot01 θ).sphereEquiv 1) := by
    have heq : (((planeRot01 θ).sphereEquiv 1 : HyperSphere → HyperSphere)) =
        (planeRot01 θ).sphereHomeomorph 1 := funext fun x ↦ Subtype.ext (by simp)
    exact heq ▸ ((planeRot01 θ).sphereHomeomorph 1).measurableEmbedding
  have hmp : MeasurePreserving ((planeRot01 θ).sphereEquiv 1)
      (volume : Measure ConfigSpace).toSphere (volume : Measure ConfigSpace).toSphere := by
    have hfun : (((planeRot01 θ).sphereEquiv 1 : HyperSphere → HyperSphere)) =
        Subtype.map (planeRot01 θ) fun x hx ↦ ((planeRot01 θ).map_mem_sphere_iff 1 x).mpr hx :=
      funext fun x ↦ Subtype.ext (by simp)
    refine ⟨hemp.measurable, ?_⟩
    rw [hfun, LinearIsometryEquiv.map_toSphere (planeRot01 θ) (volume : Measure ConfigSpace),
      (planeRot01 θ).measurePreserving.map_eq]
  have hz_rot : ∀ u : HyperSphere,
      z ((planeRot01 θ).sphereEquiv 1 u) = Complex.exp ((θ : ℂ) * Complex.I) * z u := by
    intro u; have hcoe : (((planeRot01 θ).sphereEquiv 1 u : HyperSphere) : ConfigSpace) =
        planeRot01 θ u := by simp
    dsimp [z]; rw [hcoe]
    change (((Real.cos θ * (u : ConfigSpace) 0 - Real.sin θ * (u : ConfigSpace) 1 : ℝ) : ℂ) +
        Complex.I * ((Real.sin θ * (u : ConfigSpace) 0 +
          Real.cos θ * (u : ConfigSpace) 1 : ℝ) : ℂ)) = _
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hI_eq : ∫ u : HyperSphere, star (z u ^ K) * z u ^ K' ∂hyperSphereMeasure =
      -(∫ u : HyperSphere, star (z u ^ K) * z u ^ K' ∂hyperSphereMeasure) := by
    calc ∫ u : HyperSphere, star (z u ^ K) * z u ^ K' ∂hyperSphereMeasure
        = ∫ u : HyperSphere, star (z ((planeRot01 θ).sphereEquiv 1 u) ^ K) *
              z ((planeRot01 θ).sphereEquiv 1 u) ^ K' ∂hyperSphereMeasure :=
          (hmp.integral_comp hemp (fun u : HyperSphere ↦ star (z u ^ K) * z u ^ K')).symm
      _ = ∫ u : HyperSphere, (-1 : ℂ) * (star (z u ^ K) * z u ^ K') ∂hyperSphereMeasure := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_); dsimp only
          rw [hz_rot u, mul_pow, mul_pow, star_mul', Complex.star_def,
            ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_conj]
          have hconj : starRingEnd ℂ ((K : ℕ) * ((θ : ℂ) * Complex.I)) =
              -((K : ℂ) * (θ : ℂ) * Complex.I) := by
            simp only [map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]; ring
          have hexp : Complex.exp (-((K : ℂ) * (θ : ℂ) * Complex.I)) *
              Complex.exp ((K' : ℕ) * ((θ : ℂ) * Complex.I)) = -1 := by
            rw [← Complex.exp_add]
            have hθ : (((K' : ℝ) - (K : ℝ) : ℝ) : ℂ) * (θ : ℂ) = (Real.pi : ℂ) := by
              rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hne_real]
            have harg : -((K : ℂ) * (θ : ℂ) * Complex.I) +
                (K' : ℕ) * ((θ : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
              calc -((K : ℂ) * (θ : ℂ) * Complex.I) + (K' : ℕ) * ((θ : ℂ) * Complex.I)
                  = (((K' : ℝ) - (K : ℝ) : ℝ) : ℂ) * (θ : ℂ) * Complex.I := by push_cast; ring
                _ = (Real.pi : ℂ) * Complex.I := by rw [hθ]
            rw [harg, Complex.exp_pi_mul_I]
          rw [hconj]
          calc (Complex.exp (-((K : ℂ) * (θ : ℂ) * Complex.I)) * star (z u ^ K)) *
                (Complex.exp ((K' : ℕ) * ((θ : ℂ) * Complex.I)) * z u ^ K')
              = (Complex.exp (-((K : ℂ) * (θ : ℂ) * Complex.I)) *
                  Complex.exp ((K' : ℕ) * ((θ : ℂ) * Complex.I))) *
                  (star (z u ^ K) * z u ^ K') := by ring
            _ = (-1 : ℂ) * (star (z u ^ K) * z u ^ K') := by rw [hexp]
      _ = -(∫ u : HyperSphere, star (z u ^ K) * z u ^ K' ∂hyperSphereMeasure) := by
          rw [integral_const_mul, neg_one_mul]
  have h2 : (2 : ℂ) * ∫ u : HyperSphere, star (z u ^ K) * z u ^ K' ∂hyperSphereMeasure = 0 := by
    linear_combination hI_eq
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma eval_imMapPoly6D (k : ℕ) (x : Fin 6 → ℝ) :
    MvPolynomial.eval x (mapPoly6D Complex.imCLM.toAddMonoidHom
      ((MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) ^ k)) =
      (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ k).im :=
  (eval_mapPoly6D Complex.imCLM.toAddMonoidHom (fun z r ↦ by simp) _ x).trans (by simp)

/-- Concrete orthonormal system of hyperspherical harmonics on $S^5$ built from the planar
complex harmonics $c_k (u_0 + i u_1)^k$. -/
def canonicalHypersphericalHarmonics : HypersphericalHarmonicBasis where
  deg k := k
  polyRe k := ((Real.sqrt (∫ u : HyperSphere,
    (((u : ConfigSpace) 0) ^ 2 + ((u : ConfigSpace) 1) ^ 2) ^ k ∂hyperSphereMeasure))⁻¹) •
    canonicalHarmonicPoly6D k
  polyIm k := ((Real.sqrt (∫ u : HyperSphere,
    (((u : ConfigSpace) 0) ^ 2 + ((u : ConfigSpace) 1) ^ 2) ^ k ∂hyperSphereMeasure))⁻¹) •
    mapPoly6D Complex.imCLM.toAddMonoidHom
      ((MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) ^ k)
  polyRe_mem k := Submodule.smul_mem _ _ (canonicalHarmonicPoly6D_mem_harmonicSubmodule k)
  polyIm_mem k := Submodule.smul_mem _ _
    (harmonic_mapPoly6D Complex.imCLM.toAddMonoidHom (fun z r ↦ by simp)
      (complexPlanarPoly_isHomogeneous k) (complexPlanarPoly_laplacian k))
  Y k u := (((Real.sqrt (∫ v : HyperSphere,
    (((v : ConfigSpace) 0) ^ 2 + ((v : ConfigSpace) 1) ^ 2) ^ k ∂hyperSphereMeasure))⁻¹ : ℝ) : ℂ) *
    (((u : ConfigSpace) 0 : ℂ) + Complex.I * ((u : ConfigSpace) 1 : ℂ)) ^ k
  Y_eq k u := by
    set z : ℂ := ((u : ConfigSpace) 0 : ℂ) + Complex.I * ((u : ConfigSpace) 1 : ℂ)
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul,
      MvPolynomial.eval_mul, MvPolynomial.eval_C, eval_canonicalHarmonicPoly6D, eval_imMapPoly6D]
    conv_lhs => rw [← Complex.re_add_im (z ^ k)]
    push_cast; ring
  orthonormal K K' := by
    let z : HyperSphere → ℂ := fun u ↦
      ((u : ConfigSpace) 0 : ℂ) + Complex.I * ((u : ConfigSpace) 1 : ℂ)
    let normSq : ℕ → ℝ := fun k ↦ ∫ u : HyperSphere,
      (((u : ConfigSpace) 0) ^ 2 + ((u : ConfigSpace) 1) ^ 2) ^ k ∂hyperSphereMeasure
    let c : ℕ → ℝ := fun k ↦ (Real.sqrt (normSq k))⁻¹
    have hfactor : (fun u : HyperSphere ↦ star ((c K : ℂ) * z u ^ K) * ((c K' : ℂ) * z u ^ K')) =
        fun u : HyperSphere ↦ ((c K * c K' : ℝ) : ℂ) * (star (z u ^ K) * z u ^ K') := by
      ext u; simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]; ring
    change ∫ u : HyperSphere, star ((c K : ℂ) * z u ^ K) * ((c K' : ℂ) * z u ^ K')
      ∂hyperSphereMeasure = if K = K' then 1 else 0
    rw [hfactor, integral_const_mul]
    split_ifs with hKK'
    · subst hKK'
      have hsq : (fun u : HyperSphere ↦ star (z u ^ K) * z u ^ K) = fun u : HyperSphere ↦
            (((((u : ConfigSpace) 0) ^ 2 + ((u : ConfigSpace) 1) ^ 2) ^ K : ℝ) : ℂ) := by
        ext u; simp only [z, Complex.star_def, map_pow, ← mul_pow]
        have hmul : starRingEnd ℂ (((u : ConfigSpace) 0 : ℂ) +
              Complex.I * ((u : ConfigSpace) 1 : ℂ)) *
            (((u : ConfigSpace) 0 : ℂ) + Complex.I * ((u : ConfigSpace) 1 : ℂ)) =
            ((((u : ConfigSpace) 0) ^ 2 + ((u : ConfigSpace) 1) ^ 2 : ℝ) : ℂ) := by
          simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
          push_cast; ring_nf; rw [Complex.I_sq]; ring
        rw [hmul, ← Complex.ofReal_pow]
      have hf_int : Integrable (fun u : HyperSphere ↦
          (((u : ConfigSpace) 0) ^ 2 + ((u : ConfigSpace) 1) ^ 2) ^ K) hyperSphereMeasure :=
        (by fun_prop : Continuous fun u : HyperSphere ↦ (((u : ConfigSpace) 0) ^ 2 +
            ((u : ConfigSpace) 1) ^ 2) ^ K).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_real : (∫ u : HyperSphere,
          (((((u : ConfigSpace) 0) ^ 2 + ((u : ConfigSpace) 1) ^ 2) ^ K : ℝ) : ℂ)
          ∂hyperSphereMeasure) = (normSq K : ℂ) := by
        have h := Complex.ofRealCLM.integral_comp_comm hf_int
        simp only [Complex.ofRealCLM_apply] at h; exact h
      rw [hsq, hint_real]; have hpos : 0 < normSq K := canonicalModeNormSq_pos K
      have hreal : (c K * c K) * normSq K = 1 := by
        dsimp [c]; rw [← mul_inv, ← Real.sqrt_mul hpos.le, Real.sqrt_mul_self hpos.le,
          inv_mul_cancel₀ hpos.ne']
      exact_mod_cast hreal
    · rw [integral_planarHarmonic_ne hKK', mul_zero]

theorem canonicalHypersphericalHarmonics_deg :
    canonicalHypersphericalHarmonics.deg = fun k : ℕ ↦ k := by rfl

scoped instance instNonemptyHypersphericalHarmonicBasis :
    Nonempty HypersphericalHarmonicBasis := ⟨canonicalHypersphericalHarmonics⟩

/-- Radial unit-sphere projection $X \mapsto X / \|X\|$ on $\mathbb{R}^6 \setminus \{0\}$. -/
def unitSphereProj (X : ConfigSpace) : HyperSphere :=
  if hX : X = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
  else ⟨‖X‖⁻¹ • X, by simp [norm_smul, hX]⟩

theorem unitSphereProj_def (X : ConfigSpace) : unitSphereProj X =
    if hX : X = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
    else ⟨‖X‖⁻¹ • X, by simp [norm_smul, hX]⟩ := by rfl

@[simp, grind =]
theorem unitSphereProj_smul {r : ℝ} (hr : 0 < r) (u : HyperSphere) :
    unitSphereProj (r • (u : ConfigSpace)) = u := by
  have hu_norm : ‖(u : ConfigSpace)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hru_ne : r • (u : ConfigSpace) ≠ 0 := by
    intro h; have hn : ‖r • (u : ConfigSpace)‖ = 0 := by rw [h, norm_zero]
    rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hr.le] at hn; exact hr.ne' hn
  apply Subtype.ext; rw [unitSphereProj_def]
  split_ifs with h
  · exact (hru_ne h).elim
  · simp only [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hr.le, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul]

/-- Single-channel-column finite-mode hyperspherical partial-wave expansion
$\Psi(X) = (P R)^{-5/2} \sum_{K \in S} \psi_K(R) Y_K(X / R)$ with $R = \|X\|$. -/
def hypersphericalWave (B : HypersphericalHarmonicBasis) (S : Finset ℕ)
    (ψ : ℕ → ℝ → ℂ) (P : ℝ) (X : ConfigSpace) : ℂ :=
  ((P * ‖X‖ : ℂ) ^ (-(5 : ℂ) / 2)) * ∑ K ∈ S, ψ K ‖X‖ * B.Y K (unitSphereProj X)

theorem hypersphericalWave_def (B : HypersphericalHarmonicBasis) (S : Finset ℕ)
    (ψ : ℕ → ℝ → ℂ) (P : ℝ) (X : ConfigSpace) : hypersphericalWave B S ψ P X =
    ((P * ‖X‖ : ℂ) ^ (-(5 : ℂ) / 2)) * ∑ K ∈ S, ψ K ‖X‖ * B.Y K (unitSphereProj X) := by rfl

/-- Two-index finite-mode hyperspherical scattering wave expansion (`Eq. Psi-pw`)
$\Psi(\bm{X}, \bm{P}) = (P R)^{-5/2} \sum_{K \in S_X,\, N \in S_P} \Psi_{K, N}(R, P)
Y_K(\hat X) Y^*_N(\hat P)$ with $R = \|\bm{X}\|$ and $P = \|\bm{P}\|$. -/
def hypersphericalScatteringWave (B : HypersphericalHarmonicBasis) (S_X S_P : Finset ℕ)
    (Ψ : ℕ → ℕ → ℝ → ℝ → ℂ) (X Pvec : ConfigSpace) : ℂ :=
  ((‖Pvec‖ * ‖X‖ : ℂ) ^ (-(5 : ℂ) / 2)) *
    ∑ K ∈ S_X, ∑ N ∈ S_P,
      Ψ K N ‖X‖ ‖Pvec‖ * B.Y K (unitSphereProj X) * star (B.Y N (unitSphereProj Pvec))

theorem hypersphericalScatteringWave_def (B : HypersphericalHarmonicBasis) (S_X S_P : Finset ℕ)
    (Ψ : ℕ → ℕ → ℝ → ℝ → ℂ) (X Pvec : ConfigSpace) :
    hypersphericalScatteringWave B S_X S_P Ψ X Pvec =
      ((‖Pvec‖ * ‖X‖ : ℂ) ^ (-(5 : ℂ) / 2)) *
        ∑ K ∈ S_X, ∑ N ∈ S_P,
          Ψ K N ‖X‖ ‖Pvec‖ * B.Y K (unitSphereProj X) *
            star (B.Y N (unitSphereProj Pvec)) := by rfl

/-- Decomposition of the two-index scattering expansion (`Eq. Psi-pw`) into a sum over incident
channels $N \in S_P$ of single-index expansions `hypersphericalWave`. -/
theorem hypersphericalScatteringWave_eq_sum_hypersphericalWave (B : HypersphericalHarmonicBasis)
    (S_X S_P : Finset ℕ) (Ψ : ℕ → ℕ → ℝ → ℝ → ℂ) (X Pvec : ConfigSpace) :
    hypersphericalScatteringWave B S_X S_P Ψ X Pvec =
      ∑ N ∈ S_P, star (B.Y N (unitSphereProj Pvec)) *
        hypersphericalWave B S_X (fun K R ↦ Ψ K N R ‖Pvec‖) ‖Pvec‖ X := by
  rw [hypersphericalScatteringWave_def B, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  rw [hypersphericalWave_def B]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  ring

/-- Channel coupling potential matrix element
$V_{K, K'}(R) = \int_{S^5} Y^*_K(\hat X) V(R \hat X) Y_{K'}(\hat X) \, d\hat X$. -/
def channelPotential (B : HypersphericalHarmonicBasis) (V : ConfigSpace → ℂ)
    (K K' : ℕ) (R : ℝ) : ℂ :=
  ∫ u : HyperSphere, star (B.Y K u) * V (R • (u : ConfigSpace)) * B.Y K' u
    ∂hyperSphereMeasure

theorem channelPotential_def (B : HypersphericalHarmonicBasis) (V : ConfigSpace → ℂ)
    (K K' : ℕ) (R : ℝ) : channelPotential B V K K' R =
    ∫ u : HyperSphere, star (B.Y K u) * V (R • (u : ConfigSpace)) * B.Y K' u
      ∂hyperSphereMeasure := by rfl

end Papers.arxiv_2206_07374
