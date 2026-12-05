module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José F. Cariñena, José Fernández-Núñez,
   "Some Applications of Affine in Velocities Lagrangians in Two-dimensional Systems",
   arXiv:2211.14264 (v1), https://arxiv.org/abs/2211.14264. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Convex.Star
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Higher-Dimensional Affine Lagrangians, Differential Forms, and Birkhoff Equations

This module formalizes the geometric theory of Section 6 of Cariñena and Fernández-Núñez
(`arXiv:2211.14264v1`), generalizing affine-in-velocities Lagrangians to $m$-dimensional
configuration spaces ($m = 2n$), deriving the variational equivalence with Birkhoff's
first-order Euler–Lagrange equations, formulating the invariant 2-form characterization
$d\alpha = 0$ and $i(\Gamma)\alpha = 0$, and proving the Section 6 inverse-problem theorem
on star-convex open domains via the Poincaré lemma. The 4-dimensional examples are in
`Papers.arxiv_2211_14264.HigherDimensionalExamples`.

## Main declarations

* `Papers.arxiv_2211_14264.AffineLagrangianMD`: affine-in-velocities Lagrangian
  $L(t,x,v) = \sum_{i=1}^m m_i(t,x) v^i + H(t,x)$ (`(\ref{nL})`).
* `Papers.arxiv_2211_14264.AffineLagrangianMD.BirkhoffEqAt` and `variational_birkhoff_iff`:
  Birkhoff first-order Euler–Lagrange equations $\sum_{j=1}^m \mu_{ij} v^j = \mathrm{w}_i$
  (`(\ref{beq})`) and equivalence with the variational Euler–Lagrange equations.
* `Papers.arxiv_2211_14264.AffineLagrangianMD.oneForm`, `oneForm_apply_totalTimeVectorMD`,
  and `mextDeriv_oneForm`: smooth 1-form $\lambda = \sum_i m_i\,dx^i + H\,dt$ with
  $i_{\mathbf{T}}\lambda = L$ and exterior derivative $d\lambda$.
* `Papers.arxiv_2211_14264.twoFormMD`, `interior_twoFormMD_eq_zero_iff`,
  `mextDeriv_twoFormMD_eq_zero_iff`, and `mextDeriv_twoFormMD_eq_zero_of_interior_iff`:
  equivalence of $i(\Gamma)\alpha = 0$ and $d\alpha = 0$ with $B_i = \sum_j A_{ij} X^j$,
  `ClosedSpatialTwoForm`, and the invariant 2-form PDE system `(\ref{theA})`.
* `Papers.arxiv_2211_14264.exists_invariantTwoForm_of_affineLagrangianMD`,
  `exists_affineLagrangianMD_of_invariantTwoForm_of_starConvex`,
  `exists_affineLagrangianMD_iff_exists_invariantTwoForm_of_starConvex`, and
  `exists_affineLagrangianMD_iff_exists_invariantTwoForm_top`: Section 6 inverse-problem
  characterization on star-convex open sets and $\mathbb{R} \times \mathbb{R}^m$.

## Source correspondence

* Equations `(\ref{nL})`–`(\ref{theA})` and `main.tex:775–811` (Section 6).

## Formalization notes

None in the theoretical results of this module; see
`Papers.arxiv_2211_14264.HigherDimensionalExamples` and `README.md#formalization-notes` for
`main.tex:846, 850`.
-/

public section

noncomputable section

open Set Filter TopologicalSpace TauCeti
open scoped Manifold Topology ContDiff Matrix BigOperators

namespace Papers.arxiv_2211_14264

/-! ### Coordinate Calculus on $\mathbb{R} \times \mathbb{R}^m$ -/

/-- Extended configuration space $\mathbb{R} \times \mathbb{R}^m$ with coordinates `(t, x)`. -/
abbrev PhasePoint (m : ℕ) : Type := ℝ × (Fin m → ℝ)

/-- Time unit vector $\partial_t = (1, 0)$ in `PhasePoint m`. -/
def eT_m (m : ℕ) : PhasePoint m := (1, 0)

/-- Spatial coordinate unit vector $\partial_{x^i} = (0, e_i)$ in `PhasePoint m`. -/
def eX_m {m : ℕ} (i : Fin m) : PhasePoint m := (0, Pi.single i 1)

lemma eT_m_eq (m : ℕ) : eT_m m = (1, 0) := by rw [eT_m]
lemma eX_m_eq {m : ℕ} (i : Fin m) : eX_m i = (0, Pi.single i 1) := by rw [eX_m]

/-- Partial derivative $\partial_t f$ on `PhasePoint m`. -/
def dtPart_m {m : ℕ} (f : PhasePoint m → ℝ) (p : PhasePoint m) : ℝ :=
  fderiv ℝ f p (eT_m m)

/-- Partial derivative $\partial_{x^i} f$ on `PhasePoint m`. -/
def dxPart_m {m : ℕ} (i : Fin m) (f : PhasePoint m → ℝ) (p : PhasePoint m) : ℝ :=
  fderiv ℝ f p (eX_m i)

@[simp] lemma dtPart_m_apply {m : ℕ} (f : PhasePoint m → ℝ) (p : PhasePoint m) :
    dtPart_m f p = fderiv ℝ f p (eT_m m) := by rw [dtPart_m]

@[simp] lemma dxPart_m_apply {m : ℕ} (i : Fin m) (f : PhasePoint m → ℝ) (p : PhasePoint m) :
    dxPart_m i f p = fderiv ℝ f p (eX_m i) := by rw [dxPart_m]

/-- Expand a vector `v : PhasePoint m` in the coordinate basis `(eT_m m, eX_m i)`. -/
lemma phasePoint_eq_sum_basis {m : ℕ} (v : PhasePoint m) :
    v = v.1 • eT_m m + ∑ i : Fin m, v.2 i • eX_m i := by
  ext
  · simp [eT_m, eX_m, Prod.fst_sum]
  · simp [eT_m, eX_m, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

/-- Directional derivative of a function on `PhasePoint m` in coordinates. -/
lemma fderiv_phasePoint_apply {m : ℕ} (f : PhasePoint m → ℝ) (p v : PhasePoint m) :
    fderiv ℝ f p v = v.1 * dtPart_m f p + ∑ i : Fin m, v.2 i * dxPart_m i f p := by
  conv_lhs => rw [phasePoint_eq_sum_basis v]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, dtPart_m, dxPart_m]

/-- Zero extension of a function `g : U → ℝ` on an open subset `U : Opens (PhasePoint m)`. -/
def extendByZeroMD {m : ℕ} {U : Opens (PhasePoint m)} (g : U → ℝ) (p : PhasePoint m) : ℝ := by
  classical
  exact if hp : p ∈ U then g ⟨p, hp⟩ else 0

@[simp]
lemma extendByZeroMD_of_mem {m : ℕ} {U : Opens (PhasePoint m)} (g : U → ℝ)
    {p : PhasePoint m} (hp : p ∈ U) : extendByZeroMD g p = g ⟨p, hp⟩ := by
  classical
  simp [extendByZeroMD, hp]

/-- Partial derivative $\partial_t g$ of `g : U → ℝ` on `U : Opens (PhasePoint m)`. -/
def dtPartOnMD {m : ℕ} {U : Opens (PhasePoint m)} (g : U → ℝ) (u : U) : ℝ :=
  dtPart_m (extendByZeroMD g) u.1

/-- Partial derivative $\partial_{x^i} g$ of `g : U → ℝ` on `U : Opens (PhasePoint m)`. -/
def dxPartOnMD {m : ℕ} {U : Opens (PhasePoint m)} (i : Fin m) (g : U → ℝ) (u : U) : ℝ :=
  dxPart_m i (extendByZeroMD g) u.1

@[simp] lemma dtPartOnMD_apply {m : ℕ} {U : Opens (PhasePoint m)} (g : U → ℝ) (u : U) :
    dtPartOnMD g u = fderiv ℝ (extendByZeroMD g) u.1 (eT_m m) := by
  rw [dtPartOnMD, dtPart_m]

@[simp] lemma dxPartOnMD_apply {m : ℕ} {U : Opens (PhasePoint m)} (i : Fin m) (g : U → ℝ)
    (u : U) : dxPartOnMD i g u = fderiv ℝ (extendByZeroMD g) u.1 (eX_m i) := by
  rw [dxPartOnMD, dxPart_m]

lemma dtPartOnMD_eq_of_hasFDerivAt {m : ℕ} {U : Opens (PhasePoint m)} {g : U → ℝ}
    {G : PhasePoint m → ℝ} (hagree : ∀ (p : PhasePoint m) (hp : p ∈ U), g ⟨p, hp⟩ = G p)
    {u : U} {G' : PhasePoint m →L[ℝ] ℝ} (hG : HasFDerivAt G G' u.1) :
    dtPartOnMD g u = G' (eT_m m) := by
  have heq : extendByZeroMD g =ᶠ[𝓝 u.1] G := by
    filter_upwards [U.isOpen.mem_nhds u.2] with p hp
    rw [extendByZeroMD_of_mem _ hp, hagree p hp]
  simp only [dtPartOnMD, dtPart_m, heq.fderiv_eq, hG.fderiv]

lemma dxPartOnMD_eq_of_hasFDerivAt {m : ℕ} {U : Opens (PhasePoint m)} {g : U → ℝ}
    {G : PhasePoint m → ℝ} (hagree : ∀ (p : PhasePoint m) (hp : p ∈ U), g ⟨p, hp⟩ = G p)
    {u : U} {G' : PhasePoint m →L[ℝ] ℝ} (hG : HasFDerivAt G G' u.1) (i : Fin m) :
    dxPartOnMD i g u = G' (eX_m i) := by
  have heq : extendByZeroMD g =ᶠ[𝓝 u.1] G := by
    filter_upwards [U.isOpen.mem_nhds u.2] with p hp
    rw [extendByZeroMD_of_mem _ hp, hagree p hp]
  simp only [dxPartOnMD, dxPart_m, heq.fderiv_eq, hG.fderiv]

/-- Near `u.1`, `(chartAt (PhasePoint m) u).symm p` maps back into `U` with value `p`. -/
lemma subtype_val_chartAt_symm_eventuallyEq_MD {m : ℕ} {U : Opens (PhasePoint m)} (u : U) :
    (fun p : PhasePoint m ↦ ((chartAt (PhasePoint m) u).symm p : PhasePoint m)) =ᶠ[𝓝 u.1] id := by
  have h := U.chartAt_subtype_val_symm_eventuallyEq (H := PhasePoint m) (x := u)
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_apply] at h
  exact h.symm

/-- On an open subset `U : Opens (PhasePoint m)`, `writtenInExtChartAt` of a function `g : U → ℝ`
agrees near `u.1` with `extendByZeroMD g`. -/
lemma writtenInExtChartAt_opens_eventuallyEq_MD {m : ℕ} {U : Opens (PhasePoint m)}
    (g : U → ℝ) (u : U) :
    writtenInExtChartAt 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) u g =ᶠ[𝓝 u.1] extendByZeroMD g := by
  have hsub : ∀ᶠ p in 𝓝 u.1, ((chartAt (PhasePoint m) u).symm p : PhasePoint m) = p :=
    subtype_val_chartAt_symm_eventuallyEq_MD u
  filter_upwards [U.isOpen.mem_nhds u.2, hsub] with p hp hsp
  have hidx : (chartAt (PhasePoint m) u).symm p = ⟨p, hp⟩ := Subtype.ext hsp
  change g ((chartAt (PhasePoint m) u).symm p) = extendByZeroMD g p
  rw [hidx, extendByZeroMD_of_mem _ hp]

/-- If `g : U → ℝ` is $C^n$ on the open submanifold `U`, its zero extension is $C^n$ near every
point of `U`. -/
lemma contDiffAt_extendByZeroMD {m : ℕ} {U : Opens (PhasePoint m)} {g : U → ℝ} {n : WithTop ℕ∞}
    (hg : ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) n g) (u : U) :
    ContDiffAt ℝ n (extendByZeroMD g) u.1 := by
  have h1 := hg u
  rw [contMDiffAt_iff] at h1
  have h2 := h1.2
  simp only [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] at h2
  have hpt : (extChartAt 𝓘(ℝ, PhasePoint m) u) u = u.1 := rfl
  rw [hpt] at h2
  exact h2.congr_of_eventuallyEq (writtenInExtChartAt_opens_eventuallyEq_MD g u).symm

/-- Directional derivative along a constant vector `v` preserves smoothness on `U`. -/
lemma contMDiff_dirPartOnMD {m : ℕ} {U : Opens (PhasePoint m)} {g : U → ℝ}
    (hg : ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ g) (v : PhasePoint m) :
    ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞
      (fun u : U ↦ fderiv ℝ (extendByZeroMD g) u.1 v) := by
  intro u
  have hd : ContDiffAt ℝ ∞ (fun p ↦ fderiv ℝ (extendByZeroMD g) p v) u.1 :=
    ((contDiffAt_extendByZeroMD hg u).fderiv_right (m := ∞)
      (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffAt_const
  exact hd.contMDiffAt.comp u (contMDiff_subtype_val (U := U) u)

/-- Smoothness of $\partial_t g$ for smooth `g : U → ℝ`. -/
lemma contMDiff_dtPartOnMD {m : ℕ} {U : Opens (PhasePoint m)} {g : U → ℝ}
    (hg : ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ g) :
    ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (dtPartOnMD g) :=
  contMDiff_dirPartOnMD hg (eT_m m)

/-- Smoothness of $\partial_{x^i} g$ for smooth `g : U → ℝ`. -/
lemma contMDiff_dxPartOnMD {m : ℕ} {U : Opens (PhasePoint m)} (i : Fin m) {g : U → ℝ}
    (hg : ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ g) :
    ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (dxPartOnMD i g) :=
  contMDiff_dirPartOnMD hg (eX_m i)

private lemma dirPartOnMD_comm {m : ℕ} {U : Opens (PhasePoint m)} {g : U → ℝ}
    (hg : ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) 2 g) (v w : PhasePoint m) (u : U) :
    fderiv ℝ (extendByZeroMD (fun z : U ↦ fderiv ℝ (extendByZeroMD g) z.1 w)) u.1 v =
      fderiv ℝ (extendByZeroMD (fun z : U ↦ fderiv ℝ (extendByZeroMD g) z.1 v)) u.1 w := by
  have hg2 := contDiffAt_extendByZeroMD hg u
  have heq_w : extendByZeroMD (fun z : U ↦ fderiv ℝ (extendByZeroMD g) z.1 w) =ᶠ[𝓝 u.1]
      fun p ↦ fderiv ℝ (extendByZeroMD g) p w := by
    filter_upwards [U.isOpen.mem_nhds u.2] with p hp; rw [extendByZeroMD_of_mem _ hp]
  have heq_v : extendByZeroMD (fun z : U ↦ fderiv ℝ (extendByZeroMD g) z.1 v) =ᶠ[𝓝 u.1]
      fun p ↦ fderiv ℝ (extendByZeroMD g) p v := by
    filter_upwards [U.isOpen.mem_nhds u.2] with p hp; rw [extendByZeroMD_of_mem _ hp]
  have hd : DifferentiableAt ℝ (fderiv ℝ (extendByZeroMD g)) u.1 :=
    (hg2.fderiv_right (m := 1) (le_rfl : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have h1 : fderiv ℝ (fun p ↦ fderiv ℝ (extendByZeroMD g) p w) u.1 v =
      fderiv ℝ (fderiv ℝ (extendByZeroMD g)) u.1 v w := by
    have := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp u.1 hd.hasFDerivAt
    exact congrFun (congrArg DFunLike.coe this.fderiv) v
  have h2 : fderiv ℝ (fun p ↦ fderiv ℝ (extendByZeroMD g) p v) u.1 w =
      fderiv ℝ (fderiv ℝ (extendByZeroMD g)) u.1 w v := by
    have := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp u.1 hd.hasFDerivAt
    exact congrFun (congrArg DFunLike.coe this.fderiv) w
  rw [heq_w.fderiv_eq, heq_v.fderiv_eq, h1, h2]
  exact hg2.isSymmSndFDerivAt (by simp) v w

/-- Schwarz symmetry $\partial_t\partial_{x^i} g = \partial_{x^i}\partial_t g$ for $C^2$ functions
on `U`. -/
lemma dtPartOnMD_dxPartOnMD_comm {m : ℕ} {U : Opens (PhasePoint m)} {g : U → ℝ}
    (hg : ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) 2 g) (i : Fin m) (u : U) :
    dtPartOnMD (dxPartOnMD i g) u = dxPartOnMD i (dtPartOnMD g) u :=
  dirPartOnMD_comm hg (eT_m m) (eX_m i) u

/-- Schwarz symmetry $\partial_{x^i}\partial_{x^j} g = \partial_{x^j}\partial_{x^i} g$ for $C^2$
functions on `U`. -/
lemma dxPartOnMD_comm {m : ℕ} {U : Opens (PhasePoint m)} {g : U → ℝ}
    (hg : ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) 2 g) (i j : Fin m) (u : U) :
    dxPartOnMD i (dxPartOnMD j g) u = dxPartOnMD j (dxPartOnMD i g) u :=
  dirPartOnMD_comm hg (eX_m i) (eX_m j) u

private lemma dxPartOnMD_mul {m : ℕ} {U : Opens (PhasePoint m)} (i : Fin m) {f g : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ g) (u : U) :
    dxPartOnMD i (fun w ↦ f w * g w) u =
      dxPartOnMD i f u * g u + f u * dxPartOnMD i g u := by
  have heq : extendByZeroMD (fun w ↦ f w * g w) =ᶠ[𝓝 u.1]
      extendByZeroMD f * extendByZeroMD g := by
    filter_upwards [U.isOpen.mem_nhds u.2] with p hp
    have hp' : p ∈ U := hp
    simp [Pi.mul_apply, extendByZeroMD_of_mem, hp']
  have hdf := ((contDiffAt_extendByZeroMD hf u).differentiableAt (by simp)).hasFDerivAt
  have hdg := ((contDiffAt_extendByZeroMD hg u).differentiableAt (by simp)).hasFDerivAt
  have hmul := congrFun (congrArg DFunLike.coe (hdf.mul hdg).fderiv) (eX_m i)
  simp only [dxPartOnMD_apply, heq.fderiv_eq, hmul, add_apply, smul_apply, smul_eq_mul,
    extendByZeroMD_of_mem _ u.2]
  ring

private lemma dxPartOnMD_sum {m : ℕ} {U : Opens (PhasePoint m)} {ι : Type*} (s : Finset ι)
    (i : Fin m) (f : ι → U → ℝ)
    (hf : ∀ k ∈ s, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (f k)) (u : U) :
    dxPartOnMD i (fun w ↦ ∑ k ∈ s, f k w) u = ∑ k ∈ s, dxPartOnMD i (f k) u := by
  have heq : extendByZeroMD (fun w ↦ ∑ k ∈ s, f k w) =ᶠ[𝓝 u.1]
      fun p ↦ ∑ k ∈ s, extendByZeroMD (f k) p := by
    filter_upwards [U.isOpen.mem_nhds u.2] with p hp
    rw [extendByZeroMD_of_mem _ hp]
    exact Finset.sum_congr rfl fun k _ ↦ (extendByZeroMD_of_mem _ hp).symm
  have hdiff : ∀ k ∈ s, DifferentiableAt ℝ (extendByZeroMD (f k)) u.1 :=
    fun k hk ↦ (contDiffAt_extendByZeroMD (hf k hk) u).differentiableAt (by simp)
  have hsum := HasFDerivAt.fun_sum (u := s) (fun k hk ↦ (hdiff k hk).hasFDerivAt)
  simp only [dxPartOnMD_apply, heq.fderiv_eq, hsum.fderiv, FunLike.coe_sum, Finset.sum_apply]

private lemma dxPartOnMD_neg {m : ℕ} {U : Opens (PhasePoint m)} (i : Fin m) (f : U → ℝ) (u : U) :
    dxPartOnMD i (fun w ↦ -f w) u = -dxPartOnMD i f u := by
  have heq : extendByZeroMD (fun w ↦ -f w) =ᶠ[𝓝 u.1] fun p ↦ -extendByZeroMD f p := by
    filter_upwards [U.isOpen.mem_nhds u.2] with p hp
    rw [extendByZeroMD_of_mem _ hp, extendByZeroMD_of_mem _ hp]
  simp only [dxPartOnMD_apply, heq.fderiv_eq, fderiv_fun_neg, neg_apply]

/-! ### Coordinate Differential Forms on Open Subsets of `PhasePoint m` -/

/-- Constant linear 1-form $dt$ on `PhasePoint m`. -/
def dtCLM_m (m : ℕ) : PhasePoint m [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (PhasePoint m) ℝ (0 : Fin 1)
    (ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ))

/-- Constant linear 1-form $dx^i$ on `PhasePoint m`. -/
def dxCLM_m {m : ℕ} (i : Fin m) : PhasePoint m [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (PhasePoint m) ℝ (0 : Fin 1)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ)))

@[simp] lemma dtCLM_m_apply (m : ℕ) (v : Fin 1 → PhasePoint m) : dtCLM_m m v = (v 0).1 := by
  simp [dtCLM_m]

@[simp] lemma dxCLM_m_apply {m : ℕ} (i : Fin m) (v : Fin 1 → PhasePoint m) :
    dxCLM_m i v = (v 0).2 i := by
  simp [dxCLM_m]

/-- Smooth coordinate 1-form $dt$ on an open subset `U : Opens (PhasePoint m)`. -/
def dtFormMD (m : ℕ) (U : Opens (PhasePoint m)) : SmoothForm 𝓘(ℝ, PhasePoint m) U ℝ 1 :=
  SmoothForm.mpullback (Subtype.val : U → PhasePoint m) contMDiff_subtype_val
    (SmoothForm.const (dtCLM_m m) : SmoothForm 𝓘(ℝ, PhasePoint m) (PhasePoint m) ℝ 1)

/-- Smooth coordinate 1-form $dx^i$ on an open subset `U : Opens (PhasePoint m)`. -/
def dxFormMD {m : ℕ} (i : Fin m) (U : Opens (PhasePoint m)) :
    SmoothForm 𝓘(ℝ, PhasePoint m) U ℝ 1 :=
  SmoothForm.mpullback (Subtype.val : U → PhasePoint m) contMDiff_subtype_val
    (SmoothForm.const (dxCLM_m i) : SmoothForm 𝓘(ℝ, PhasePoint m) (PhasePoint m) ℝ 1)

@[simp] lemma dtFormMD_apply (m : ℕ) (U : Opens (PhasePoint m)) (u : U)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, PhasePoint m) u) :
    (dtFormMD m U).1 u v = (v 0).1 := by
  rw [dtFormMD, SmoothForm.mpullback_apply, SmoothForm.const_apply]
  simp only [TauCeti.Manifold.mfderiv_subtype_val, TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
    NormedSpace.fromTangentSpace, ContinuousLinearEquiv.coe_coe, dtCLM_m_apply]
  rfl

@[simp] lemma dxFormMD_apply {m : ℕ} (i : Fin m) (U : Opens (PhasePoint m)) (u : U)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, PhasePoint m) u) :
    (dxFormMD i U).1 u v = (v 0).2 i := by
  rw [dxFormMD, SmoothForm.mpullback_apply, SmoothForm.const_apply]
  simp only [TauCeti.Manifold.mfderiv_subtype_val, TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
    NormedSpace.fromTangentSpace, ContinuousLinearEquiv.coe_coe, dxCLM_m_apply]
  rfl

/-- Smooth scalar multiplication of a smooth `k`-form on `U : Opens (PhasePoint m)` by a smooth
function `f : U → ℝ`. -/
def smulSmoothFormMD {m : ℕ} {U : Opens (PhasePoint m)} {k : ℕ} (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ f)
    (φ : SmoothForm 𝓘(ℝ, PhasePoint m) U ℝ k) : SmoothForm 𝓘(ℝ, PhasePoint m) U ℝ k :=
  ⟨fun u ↦ f u • φ.1 u, (φ.isSmoothForm.fun_smul hf).mem_smoothBundleForms⟩

@[simp] lemma smulSmoothFormMD_apply {m : ℕ} {U : Opens (PhasePoint m)} {k : ℕ} (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ f)
    (φ : SmoothForm 𝓘(ℝ, PhasePoint m) U ℝ k) (u : U)
    (v : Fin k → TangentSpace 𝓘(ℝ, PhasePoint m) u) :
    (smulSmoothFormMD f hf φ).1 u v = f u * φ.1 u v := by
  simp [smulSmoothFormMD]

private lemma smoothForm_sum_apply {m : ℕ} {U : Opens (PhasePoint m)} {k : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → SmoothForm 𝓘(ℝ, PhasePoint m) U ℝ k) (u : U)
    (v : Fin k → TangentSpace 𝓘(ℝ, PhasePoint m) u) :
    (∑ i ∈ s, f i).1 u v = ∑ i ∈ s, (f i).1 u v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    simp only [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply, ih]

/-- Total-time-derivative tangent vector $\mathbf{T} = \partial_t + \sum_{i=1}^m v^i \partial_{x^i}$
at `u : U` with velocity `v : Fin m → ℝ` (`main.tex:786`). -/
def totalTimeVectorMD {m : ℕ} {U : Opens (PhasePoint m)} (v : Fin m → ℝ) (u : U) :
    TangentSpace 𝓘(ℝ, PhasePoint m) u :=
  (1, v)

@[simp] lemma totalTimeVectorMD_apply {m : ℕ} {U : Opens (PhasePoint m)} (v : Fin m → ℝ) (u : U) :
    (totalTimeVectorMD v u : PhasePoint m) = (1, v) := by
  rw [totalTimeVectorMD]

/-- Non-autonomous suspended vector field section $\Gamma = \partial_t + \sum_{k=1}^m X^k
\partial_{x^k}$ on `U : Opens (PhasePoint m)` (`main.tex:795`). -/
def nonAutonomousSectionMD {m : ℕ} {U : Opens (PhasePoint m)} (X : Fin m → U → ℝ) (u : U) :
    TangentSpace 𝓘(ℝ, PhasePoint m) u :=
  (1, fun j ↦ X j u)

@[simp] lemma nonAutonomousSectionMD_apply {m : ℕ} {U : Opens (PhasePoint m)}
    (X : Fin m → U → ℝ) (u : U) :
    (nonAutonomousSectionMD X u : PhasePoint m) = (1, fun j ↦ X j u) := by
  rw [nonAutonomousSectionMD]

/-- Smooth 2-form $\alpha = \frac{1}{2}\sum_{i,j} A_{ij}\,dx^i \wedge dx^j +
\sum_i B_i\,dt \wedge dx^i$ on `U : Opens (PhasePoint m)` (`main.tex:801`). -/
def twoFormMD {m : ℕ} {U : Opens (PhasePoint m)}
    (A : Fin m → Fin m → U → ℝ)
    (hA : ∀ i j, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (A i j))
    (B : Fin m → U → ℝ)
    (hB : ∀ i, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (B i)) :
    SmoothForm 𝓘(ℝ, PhasePoint m) U ℝ 2 :=
  (1 / 2 : ℝ) • (∑ i : Fin m, ∑ j : Fin m,
      smulSmoothFormMD (A i j) (hA i j) (SmoothForm.wedge (dxFormMD i U) (dxFormMD j U))) +
    ∑ i : Fin m, smulSmoothFormMD (B i) (hB i) (SmoothForm.wedge (dtFormMD m U) (dxFormMD i U))

lemma twoFormMD_apply {m : ℕ} {U : Opens (PhasePoint m)}
    (A : Fin m → Fin m → U → ℝ)
    (hA : ∀ i j, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (A i j))
    (B : Fin m → U → ℝ)
    (hB : ∀ i, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (B i))
    (u : U) (w : Fin 2 → TangentSpace 𝓘(ℝ, PhasePoint m) u) :
    (twoFormMD A hA B hB).1 u w =
      (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m,
        A i j u * ((w 0).2 i * (w 1).2 j - (w 1).2 i * (w 0).2 j)) +
      ∑ i : Fin m, B i u * ((w 0).1 * (w 1).2 i - (w 1).1 * (w 0).2 i) := by
  have hw : w = ![w 0, w 1] := by funext k; fin_cases k <;> rfl
  rw [hw, twoFormMD]
  simp only [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    SetLike.val_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    smoothForm_sum_apply, smulSmoothFormMD_apply, SmoothForm.wedge_apply_one_one,
    dtFormMD_apply, dxFormMD_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

private lemma twoFormMD_apply_eX_eX {m : ℕ} {U : Opens (PhasePoint m)}
    (A : Fin m → Fin m → U → ℝ)
    (hA : ∀ i j, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (A i j))
    (hskew : ∀ u i j, A j i u = -A i j u)
    (B : Fin m → U → ℝ)
    (hB : ∀ i, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (B i))
    (u : U) (a b : Fin m) :
    (twoFormMD A hA B hB).1 u
      (![(eX_m a : TangentSpace 𝓘(ℝ, PhasePoint m) u),
        (eX_m b : TangentSpace 𝓘(ℝ, PhasePoint m) u)]) = A a b u := by
  rw [twoFormMD_apply]
  change (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, A i j u *
      ((eX_m a).2 i * (eX_m b).2 j - (eX_m b).2 i * (eX_m a).2 j)) +
    ∑ i : Fin m, B i u * ((eX_m a).1 * (eX_m b).2 i - (eX_m b).1 * (eX_m a).2 i) = A a b u
  have hB0 : ∑ i : Fin m, B i u * ((eX_m a).1 * (eX_m b).2 i - (eX_m b).1 * (eX_m a).2 i) = 0 := by
    simp [eX_m]
  have hA1 : ∑ i : Fin m, ∑ j : Fin m, A i j u *
      ((eX_m a).2 i * (eX_m b).2 j - (eX_m b).2 i * (eX_m a).2 j) = A a b u - A b a u := by
    simp only [eX_m, Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin m, ∑ j : Fin m,
        A i j u * ((if i = a then (1 : ℝ) else 0) * (if j = b then 1 else 0)) = A a b u := by
      simp [eq_comm]
    have h2 : ∑ i : Fin m, ∑ j : Fin m,
        A i j u * ((if i = b then (1 : ℝ) else 0) * (if j = a then 1 else 0)) = A b a u := by
      simp [eq_comm]
    rw [h1, h2]
  rw [hB0, add_zero, hA1, hskew u a b]
  ring

private lemma twoFormMD_apply_eT_eX {m : ℕ} {U : Opens (PhasePoint m)}
    (A : Fin m → Fin m → U → ℝ)
    (hA : ∀ i j, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (A i j))
    (B : Fin m → U → ℝ)
    (hB : ∀ i, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (B i))
    (u : U) (a : Fin m) :
    (twoFormMD A hA B hB).1 u
      (![(eT_m m : TangentSpace 𝓘(ℝ, PhasePoint m) u),
        (eX_m a : TangentSpace 𝓘(ℝ, PhasePoint m) u)]) = B a u := by
  rw [twoFormMD_apply]
  change (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, A i j u *
      ((eT_m m).2 i * (eX_m a).2 j - (eX_m a).2 i * (eT_m m).2 j)) +
    ∑ i : Fin m, B i u * ((eT_m m).1 * (eX_m a).2 i - (eX_m a).1 * (eT_m m).2 i) = B a u
  simp [eT_m, eX_m, Pi.single_apply, eq_comm]

/-! ### Higher-Dimensional Affine Lagrangians and Birkhoff Equations -/

/-- An affine-in-velocities Lagrangian $L(t,x,v) = \sum_{i=1}^m m_i(t,x) v^i + H(t,x)$ on an
open subset `U : Opens (PhasePoint m)` (equation `(\ref{nL})`). -/
structure AffineLagrangianMD {m : ℕ} (U : Opens (PhasePoint m)) where
  /-- Velocity coefficients $m_i(t,x)$. -/
  m_coeff : Fin m → U → ℝ
  /-- Potential/autonomous term $H(t,x)$. -/
  H : U → ℝ
  /-- Smoothness of each $m_i$. -/
  m_smooth : ∀ i : Fin m, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (m_coeff i)
  /-- Smoothness of $H$. -/
  H_smooth : ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ H

namespace AffineLagrangianMD

variable {m : ℕ} {U : Opens (PhasePoint m)} (L : AffineLagrangianMD U)

/-- Evaluation $L(t,x,v) = \sum_{i=1}^m m_i(t,x) v^i + H(t,x)$ (`(\ref{nL})`). -/
def eval (u : U) (v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, L.m_coeff i u * v i + L.H u

lemma eval_def (u : U) (v : Fin m → ℝ) :
    L.eval u v = ∑ i : Fin m, L.m_coeff i u * v i + L.H u := by
  rw [eval]

/-- Associated smooth 1-form $\lambda = \sum_{i=1}^m m_i\,dx^i + H\,dt$ on `U`
(`main.tex:785`). -/
def oneForm : SmoothForm 𝓘(ℝ, PhasePoint m) U ℝ 1 :=
  (∑ i : Fin m, smulSmoothFormMD (L.m_coeff i) (L.m_smooth i) (dxFormMD i U)) +
    smulSmoothFormMD L.H L.H_smooth (dtFormMD m U)

/-- Contraction $i_{\mathbf{T}}\lambda = L$ (`main.tex:785–786`). -/
theorem oneForm_apply_totalTimeVectorMD (u : U) (v : Fin m → ℝ) :
    L.oneForm.1 u ![totalTimeVectorMD v u] = L.eval u v := by
  simp only [oneForm, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, smoothForm_sum_apply, smulSmoothFormMD_apply,
    dxFormMD_apply, dtFormMD_apply, Matrix.cons_val_zero, eval]
  simp [totalTimeVectorMD]

/-- Skew-symmetric Birkhoff matrix entries $\mu_{ij} = \partial_{x^i} m_j - \partial_{x^j} m_i$
(equation `(\ref{beq})`). -/
def muMat (u : U) (i j : Fin m) : ℝ :=
  dxPartOnMD i (L.m_coeff j) u - dxPartOnMD j (L.m_coeff i) u

lemma muMat_def (u : U) (i j : Fin m) :
    L.muMat u i j = dxPartOnMD i (L.m_coeff j) u - dxPartOnMD j (L.m_coeff i) u := by
  rw [muMat]

/-- Smoothness of each matrix entry $\mu_{ij}$. -/
lemma muMat_smooth (i j : Fin m) :
    ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (fun u : U ↦ L.muMat u i j) :=
  (contMDiff_dxPartOnMD i (L.m_smooth j)).sub (contMDiff_dxPartOnMD j (L.m_smooth i))

/-- Right-hand side components $\mathrm{w}_i = \partial_t m_i - \partial_{x^i} H$
(equation `(\ref{beq})`). -/
def wVec (u : U) (i : Fin m) : ℝ :=
  dtPartOnMD (L.m_coeff i) u - dxPartOnMD i L.H u

lemma wVec_def (u : U) (i : Fin m) :
    L.wVec u i = dtPartOnMD (L.m_coeff i) u - dxPartOnMD i L.H u := by
  rw [wVec]

/-- Smoothness of each component $\mathrm{w}_i$. -/
lemma wVec_smooth (i : Fin m) :
    ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (fun u : U ↦ L.wVec u i) :=
  (contMDiff_dtPartOnMD (L.m_smooth i)).sub (contMDiff_dxPartOnMD i L.H_smooth)

lemma muMat_skew (u : U) (i j : Fin m) : L.muMat u j i = -L.muMat u i j := by
  simp only [muMat]
  ring

/-- Birkhoff's first-order Euler–Lagrange equations $\sum_{j=1}^m \mu_{ij} v^j = \mathrm{w}_i$
(equation `(\ref{beq})`). -/
def BirkhoffEqAt (u : U) (v : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, ∑ j : Fin m, L.muMat u i j * v j = L.wVec u i

lemma birkhoffEqAt_def (u : U) (v : Fin m → ℝ) :
    L.BirkhoffEqAt u v ↔ ∀ i : Fin m, ∑ j : Fin m, L.muMat u i j * v j = L.wVec u i := by
  rw [BirkhoffEqAt]

/-- Equivalence between the variational Euler–Lagrange equations
$\frac{d}{dt}(\partial_{v^i} L) - \partial_{x^i} L = 0$ along a differentiable curve
$x : \mathbb{R} \to \mathbb{R}^m$ and Birkhoff's first-order system `(\ref{beq})`
(`main.tex:786–791`). -/
theorem variational_birkhoff_iff (x : ℝ → Fin m → ℝ) (t : ℝ)
    (hx : HasDerivAt x (deriv x t) t) (hu : (t, x t) ∈ U) :
    let u : U := ⟨(t, x t), hu⟩
    (∀ i : Fin m,
      deriv (fun s ↦ extendByZeroMD (L.m_coeff i) (s, x s)) t -
        (∑ j : Fin m, dxPartOnMD i (L.m_coeff j) u * deriv x t j + dxPartOnMD i L.H u) = 0) ↔
    L.BirkhoffEqAt ⟨(t, x t), hu⟩ (deriv x t) := by
  dsimp only
  let u : U := ⟨(t, x t), hu⟩
  have hγ : HasDerivAt (fun s : ℝ ↦ ((s, x s) : PhasePoint m)) (1, deriv x t) t :=
    (hasDerivAt_id t).prodMk hx
  have hm_tot (i : Fin m) :
      deriv (fun s ↦ extendByZeroMD (L.m_coeff i) (s, x s)) t =
        dtPartOnMD (L.m_coeff i) u + ∑ j : Fin m, dxPartOnMD j (L.m_coeff i) u * deriv x t j := by
    have hd := ((contDiffAt_extendByZeroMD (L.m_smooth i) u).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hγ
    have hd_eq : deriv (fun s ↦ extendByZeroMD (L.m_coeff i) (s, x s)) t =
        fderiv ℝ (extendByZeroMD (L.m_coeff i)) u.1 (1, deriv x t) := hd.deriv
    rw [hd_eq, fderiv_phasePoint_apply]
    simp only [u, dtPartOnMD_apply, dxPartOnMD_apply, dtPart_m_apply, dxPart_m_apply, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hdiff (i : Fin m) :
      dtPartOnMD (L.m_coeff i) u + ∑ j : Fin m, dxPartOnMD j (L.m_coeff i) u * deriv x t j -
        (∑ j : Fin m, dxPartOnMD i (L.m_coeff j) u * deriv x t j + dxPartOnMD i L.H u) =
      L.wVec u i - ∑ j : Fin m, L.muMat u i j * deriv x t j := by
    simp only [wVec, muMat, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [birkhoffEqAt_def]
  constructor
  · intro h i; have hi := h i; rw [hm_tot i, hdiff i] at hi; linarith
  · intro h i; rw [hm_tot i, hdiff i, h i, sub_self]

/-- In the regular case $\det(\mu_{ij}(u)) \neq 0$, Birkhoff's system `(\ref{beq})` determines
the velocity vector `v` uniquely. -/
theorem birkhoffEqAt_unique_of_det_ne_zero (u : U)
    (hdet : (Matrix.of (L.muMat u)).det ≠ 0) {v₁ v₂ : Fin m → ℝ}
    (hv₁ : L.BirkhoffEqAt u v₁) (hv₂ : L.BirkhoffEqAt u v₂) : v₁ = v₂ := by
  have hmul : (Matrix.of (L.muMat u)) *ᵥ v₁ = (Matrix.of (L.muMat u)) *ᵥ v₂ := by
    ext i
    simpa [Matrix.mulVec, dotProduct] using (hv₁ i).trans (hv₂ i).symm
  have hinv := congrArg ((Matrix.of (L.muMat u))⁻¹ *ᵥ ·) hmul
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit hdet)] using hinv

end AffineLagrangianMD

private lemma mfderivWithin_extChartAt_symm_MD {m : ℕ} {U : Opens (PhasePoint m)} (u : U)
    {p : PhasePoint m}
    (hsub_p : ∀ᶠ q in 𝓝 p, ((chartAt (PhasePoint m) u).symm q : PhasePoint m) = q)
    (z : PhasePoint m) :
    (mfderivWithin 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, PhasePoint m)
      (extChartAt 𝓘(ℝ, PhasePoint m) u).symm (range 𝓘(ℝ, PhasePoint m)) p) z = z := by
  have hid : writtenInExtChartAt 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, PhasePoint m) p
      (extChartAt 𝓘(ℝ, PhasePoint m) u).symm =ᶠ[𝓝 p] id := by
    filter_upwards [hsub_p] with q hq
    change ((chartAt (PhasePoint m) u).symm q : PhasePoint m) = q
    exact hq
  have hmd : MDifferentiableWithinAt 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, PhasePoint m)
      (extChartAt 𝓘(ℝ, PhasePoint m) u).symm (range 𝓘(ℝ, PhasePoint m)) p := by
    rw [mdifferentiableWithinAt_iff]
    refine ⟨?_, ?_⟩
    · rw [Topology.IsInducing.subtypeVal.continuousWithinAt_iff]
      exact (continuousAt_id.congr_of_eventuallyEq hsub_p).continuousWithinAt
    · simp only [modelWithCornersSelf_coe, range_id, extChartAt_self_apply,
        preimage_univ, univ_inter, differentiableWithinAt_univ, id_eq]
      exact differentiableAt_id.congr_of_eventuallyEq hid
  rw [hmd.mfderivWithin]
  simp only [modelWithCornersSelf_coe, range_id, extChartAt_self_apply,
    preimage_univ, univ_inter, fderivWithin_univ, id_eq]
  rw [hid.fderiv_eq, fderiv_id]
  rfl

/-- Exterior derivative of the affine Lagrangian 1-form $\lambda = \sum_i m_i\,dx^i + H\,dt$:
$d\lambda = \frac{1}{2}\sum_{i,j} \mu_{ij}\,dx^i \wedge dx^j + \sum_i \mathrm{w}_i\,dt \wedge dx^i$
(`main.tex:785–801`). -/
theorem AffineLagrangianMD.mextDeriv_oneForm {m : ℕ} {U : Opens (PhasePoint m)}
    (L : AffineLagrangianMD U) :
    mextDeriv L.oneForm.1 =
      (twoFormMD (fun i j u ↦ L.muMat u i j) L.muMat_smooth
        (fun i u ↦ L.wVec u i) L.wVec_smooth).1 := by
  funext u
  ext v
  have hv : v = ![v 0, v 1] := by funext k; fin_cases k <;> rfl
  rw [hv]
  let η : PhasePoint m → PhasePoint m [⋀^Fin 1]→L[ℝ] ℝ := fun p ↦
    (∑ i : Fin m, extendByZeroMD (L.m_coeff i) p • dxCLM_m i) +
      extendByZeroMD L.H p • dtCLM_m m
  have heq : RoughForm.inChartAt L.oneForm.1 u =ᶠ[𝓝 u.1] η := by
    have hsub := subtype_val_chartAt_symm_eventuallyEq_MD u
    filter_upwards [U.isOpen.mem_nhds u.2, hsub, hsub.eventually_nhds] with p hp hsp hsub_p
    have hp' : p ∈ U := hp
    have hidx : (extChartAt 𝓘(ℝ, PhasePoint m) u).symm p = ⟨p, hp'⟩ := Subtype.ext hsp
    ext w
    rw [RoughForm.inChartAt_apply]
    have hmf := mfderivWithin_extChartAt_symm_MD u hsub_p (w 0)
    have harg : (fun k : Fin 1 ↦ mfderivWithin 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, PhasePoint m)
        (extChartAt 𝓘(ℝ, PhasePoint m) u).symm (range 𝓘(ℝ, PhasePoint m)) p (w k)) = w := by
      funext k; fin_cases k; exact hmf
    rw [harg, hidx]
    let u' : U := ⟨p, hp'⟩
    let w' : Fin 1 → TangentSpace 𝓘(ℝ, PhasePoint m) u' := w
    change L.oneForm.1 u' w' = η p w
    simp only [η, AffineLagrangianMD.oneForm, SmoothForm.add_toRoughForm, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, smoothForm_sum_apply,
      smulSmoothFormMD_apply, dxFormMD_apply, dtFormMD_apply,
      extendByZeroMD_of_mem _ hp', dxCLM_m_apply, dtCLM_m_apply]
    rfl
  simp only [mextDeriv_def, modelWithCornersSelf_coe, range_id, extDerivWithin_univ]
  have hpt : (extChartAt 𝓘(ℝ, PhasePoint m) u) u = u.1 := rfl
  rw [hpt, heq.extDeriv_eq, twoFormMD_apply]
  let w₀ : PhasePoint m := v 0
  let w₁ : PhasePoint m := v 1
  change (extDeriv η u.1) ![w₀, w₁] =
    (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m,
      L.muMat u i j * (w₀.2 i * w₁.2 j - w₁.2 i * w₀.2 j)) +
    ∑ i : Fin m, L.wVec u i * (w₀.1 * w₁.2 i - w₁.1 * w₀.2 i)
  rw [extDeriv_apply_pair]
  have hfderiv (w : PhasePoint m) :
      fderiv ℝ η u.1 w =
        (∑ i : Fin m, fderiv ℝ (extendByZeroMD (L.m_coeff i)) u.1 w • dxCLM_m i) +
          fderiv ℝ (extendByZeroMD L.H) u.1 w • dtCLM_m m := by
    have hm (i : Fin m) :=
      ((contDiffAt_extendByZeroMD (L.m_smooth i) u).differentiableAt (by simp)).hasFDerivAt
    have hH := ((contDiffAt_extendByZeroMD L.H_smooth u).differentiableAt (by simp)).hasFDerivAt
    have htot := (HasFDerivAt.fun_sum (u := Finset.univ)
      (fun i _ ↦ (hm i).smul_const (dxCLM_m i))).add (hH.smul_const (dtCLM_m m))
    have h := congrFun (congrArg DFunLike.coe htot.fderiv) w
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply] at h
    exact h
  simp only [hfderiv, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, dxCLM_m_apply, dtCLM_m_apply]
  simp_rw [fderiv_phasePoint_apply]
  simp only [AffineLagrangianMD.muMat, AffineLagrangianMD.wVec, dtPartOnMD_apply, dxPartOnMD_apply,
    dtPart_m_apply, dxPart_m_apply]
  let dm (i : Fin m) (z : PhasePoint m) := fderiv ℝ (extendByZeroMD (L.m_coeff i)) u.1 z
  let dH (z : PhasePoint m) := fderiv ℝ (extendByZeroMD L.H) u.1 z
  change ((∑ i, (w₀.1 * dm i (eT_m m) + ∑ j, w₀.2 j * dm i (eX_m j)) * w₁.2 i) +
      (w₀.1 * dH (eT_m m) + ∑ i, w₀.2 i * dH (eX_m i)) * w₁.1) -
    ((∑ i, (w₁.1 * dm i (eT_m m) + ∑ j, w₁.2 j * dm i (eX_m j)) * w₀.2 i) +
      (w₁.1 * dH (eT_m m) + ∑ i, w₁.2 i * dH (eX_m i)) * w₀.1) =
    (1 / 2 : ℝ) * (∑ i, ∑ j, (dm j (eX_m i) - dm i (eX_m j)) *
      (w₀.2 i * w₁.2 j - w₁.2 i * w₀.2 j)) +
    ∑ i, (dm i (eT_m m) - dH (eX_m i)) * (w₀.1 * w₁.2 i - w₁.1 * w₀.2 i)
  have hspatial :
      (∑ i, (∑ j, w₀.2 j * dm i (eX_m j)) * w₁.2 i) -
        (∑ i, (∑ j, w₁.2 j * dm i (eX_m j)) * w₀.2 i) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, (dm j (eX_m i) - dm i (eX_m j)) *
        (w₀.2 i * w₁.2 j - w₁.2 i * w₀.2 j) := by
    have hA : ∑ i, (∑ j, w₀.2 j * dm i (eX_m j)) * w₁.2 i =
        ∑ i, ∑ j, dm j (eX_m i) * (w₀.2 i * w₁.2 j) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hB : ∑ i, (∑ j, w₁.2 j * dm i (eX_m j)) * w₀.2 i =
        ∑ i, ∑ j, dm j (eX_m i) * (w₁.2 i * w₀.2 j) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hswap : ∑ i, ∑ j, dm i (eX_m j) * (w₀.2 i * w₁.2 j - w₁.2 i * w₀.2 j) =
        -(∑ i, ∑ j, dm j (eX_m i) * (w₀.2 i * w₁.2 j - w₁.2 i * w₀.2 j)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsub : ∑ i, ∑ j, dm j (eX_m i) * (w₀.2 i * w₁.2 j) -
        ∑ i, ∑ j, dm j (eX_m i) * (w₁.2 i * w₀.2 j) =
        ∑ i, ∑ j, dm j (eX_m i) * (w₀.2 i * w₁.2 j - w₁.2 i * w₀.2 j) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    have hsplit_s :
        ∑ i, ∑ j, (dm j (eX_m i) - dm i (eX_m j)) * (w₀.2 i * w₁.2 j - w₁.2 i * w₀.2 j) =
        ∑ i, ∑ j, dm j (eX_m i) * (w₀.2 i * w₁.2 j - w₁.2 i * w₀.2 j) -
        ∑ i, ∑ j, dm i (eX_m j) * (w₀.2 i * w₁.2 j - w₁.2 i * w₀.2 j) := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hA, hB, hsub, hsplit_s, hswap]
    ring
  have htime :
      (∑ i, w₀.1 * dm i (eT_m m) * w₁.2 i) + (∑ i, w₀.2 i * dH (eX_m i) * w₁.1) -
        ((∑ i, w₁.1 * dm i (eT_m m) * w₀.2 i) + (∑ i, w₁.2 i * dH (eX_m i) * w₀.1)) =
      ∑ i, (dm i (eT_m m) - dH (eX_m i)) * (w₀.1 * w₁.2 i - w₁.1 * w₀.2 i) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hd0 : (∑ i, w₀.2 i * dH (eX_m i)) * w₁.1 = ∑ i, w₀.2 i * dH (eX_m i) * w₁.1 :=
    Finset.sum_mul ..
  have hd1 : (∑ i, w₁.2 i * dH (eX_m i)) * w₀.1 = ∑ i, w₁.2 i * dH (eX_m i) * w₀.1 :=
    Finset.sum_mul ..
  have hc : w₀.1 * dH (eT_m m) * w₁.1 = w₁.1 * dH (eT_m m) * w₀.1 := by ring
  simp only [add_mul, Finset.sum_add_distrib, hd0, hd1]
  linarith

/-! ### Invariant 2-Forms, PDE System `(\ref{theA})`, and Inverse Problem Theorem -/

/-- PDE system `(\ref{theA})` for the skew-symmetric coefficients $A_{ij}(t,x)$ of an invariant
2-form $\alpha$ associated to $\Gamma = \partial_t + \sum_{k=1}^m X^k\partial_{x^k}$:
$\partial_t A_{ij} + \sum_{k=1}^m (X^k \partial_{x^k} A_{ij} + A_{kj} \partial_{x^i} X^k +
A_{ik} \partial_{x^j} X^k) = 0$. -/
def InvariantTwoFormPDE {m : ℕ} (U : Opens (PhasePoint m))
    (X : Fin m → U → ℝ) (A : Fin m → Fin m → U → ℝ) : Prop :=
  ∀ (u : U) (i j : Fin m),
    dtPartOnMD (A i j) u +
      ∑ k : Fin m, (X k u * dxPartOnMD k (A i j) u +
        A k j u * dxPartOnMD i (X k) u + A i k u * dxPartOnMD j (X k) u) = 0

/-- Spatial closedness condition $\partial_{x^k} A_{ij} + \partial_{x^i} A_{jk} +
\partial_{x^j} A_{ki} = 0$ for the 2-form $\alpha$. -/
def ClosedSpatialTwoForm {m : ℕ} (U : Opens (PhasePoint m))
    (A : Fin m → Fin m → U → ℝ) : Prop :=
  ∀ (u : U) (i j k : Fin m),
    dxPartOnMD k (A i j) u + dxPartOnMD i (A j k) u + dxPartOnMD j (A k i) u = 0

/-- If $L$ integrates $\alpha$ ($\mu_{ij} = A_{ij}$ and $\mathrm{w}_i = \sum_j A_{ij} X^j$),
then $v = X(u)$ solves Birkhoff's equations `(\ref{beq})`. -/
theorem birkhoffEqAt_of_integrates_twoForm {m : ℕ} {U : Opens (PhasePoint m)}
    (L : AffineLagrangianMD U) (X : Fin m → U → ℝ) (A : Fin m → Fin m → U → ℝ)
    (hmu : ∀ u i j, L.muMat u i j = A i j u)
    (hw : ∀ u i, L.wVec u i = ∑ j : Fin m, A i j u * X j u) (u : U) :
    L.BirkhoffEqAt u (fun j ↦ X j u) := by
  intro i
  simp only [hmu, hw]

/-- Contraction condition $i(\Gamma)\alpha = 0$ for $\alpha = \frac{1}{2}\sum_{i,j} A_{ij}\,
dx^i\wedge dx^j + \sum_i B_i\,dt\wedge dx^i$ and $\Gamma = \partial_t + \sum_k X^k\partial_{x^k}$
is equivalent to $B_i = \sum_j A_{ij} X^j$ (`main.tex:801–804`). -/
theorem interior_twoFormMD_eq_zero_iff {m : ℕ} {U : Opens (PhasePoint m)}
    (A : Fin m → Fin m → U → ℝ)
    (hA : ∀ i j, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (A i j))
    (hskew : ∀ u i j, A j i u = -A i j u)
    (B : Fin m → U → ℝ)
    (hB : ∀ i, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (B i))
    (X : Fin m → U → ℝ) :
    RoughForm.interior (nonAutonomousSectionMD X) (twoFormMD A hA B hB).1 = 0 ↔
      ∀ (u : U) (i : Fin m), B i u = ∑ j : Fin m, A i j u * X j u := by
  have heval (u : U) (w : TangentSpace 𝓘(ℝ, PhasePoint m) u) :
      RoughForm.interior (nonAutonomousSectionMD X) (twoFormMD A hA B hB).1 u ![w] =
        (∑ i : Fin m, (B i u - ∑ j : Fin m, A i j u * X j u) * w.2 i) -
          w.1 * ∑ i : Fin m, B i u * X i u := by
    rw [RoughForm.interior_apply, twoFormMD_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    simp only [nonAutonomousSectionMD_apply, one_mul]
    have hspatial :
        (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, A i j u * (X i u * w.2 j - w.2 i * X j u) =
        -(∑ i : Fin m, (∑ j : Fin m, A i j u * X j u) * w.2 i) := by
      have h1 : ∑ i : Fin m, ∑ j : Fin m, A i j u * (X i u * w.2 j) =
          -(∑ i : Fin m, ∑ j : Fin m, A i j u * (w.2 i * X j u)) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hskew u i j]; ring
      have h2 : ∑ i : Fin m, (∑ j : Fin m, A i j u * X j u) * w.2 i =
          ∑ i : Fin m, ∑ j : Fin m, A i j u * (w.2 i * X j u) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp only [mul_sub, Finset.sum_sub_distrib, h1, h2]
      ring
    have hBsplit :
        ∑ i : Fin m, B i u * (w.2 i - w.1 * X i u) =
        (∑ i : Fin m, B i u * w.2 i) - w.1 * ∑ i : Fin m, B i u * X i u := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hspatial, hBsplit]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  constructor
  · intro h0 u k
    let vk : TangentSpace 𝓘(ℝ, PhasePoint m) u := eX_m k
    have hk := DFunLike.congr_fun (congrFun h0 u) ![vk]
    rw [heval u vk] at hk
    change _ = (0 : ℝ) at hk
    simp only [vk, eX_m, zero_mul, sub_zero, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
    linarith
  · intro hB_eq
    funext u; ext v
    have hv : v = ![v 0] := by funext k; fin_cases k; rfl
    rw [hv, heval u (v 0)]
    have hquad : ∑ i : Fin m, B i u * X i u = 0 := by
      have hsum : ∑ i : Fin m, B i u * X i u =
          ∑ i : Fin m, ∑ j : Fin m, A i j u * X j u * X i u := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hB_eq u i, Finset.sum_mul]
      have hneg : ∑ i : Fin m, ∑ j : Fin m, A i j u * X j u * X i u =
          -(∑ i : Fin m, ∑ j : Fin m, A i j u * X j u * X i u) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hskew u i j]; ring
      linarith
    rw [hquad]
    simp [hB_eq u]

private lemma alternating3_eq_zero_of_basis {m : ℕ}
    (η : PhasePoint m [⋀^Fin 3]→L[ℝ] ℝ)
    (ht : ∀ i j : Fin m, η ![eT_m m, eX_m i, eX_m j] = 0)
    (hx : ∀ i j k : Fin m, η ![eX_m i, eX_m j, eX_m k] = 0) : η = 0 := by
  have hT_swap01 (i j : Fin m) : η ![eX_m i, eT_m m, eX_m j] = 0 := by
    have h := η.map_swap ![eT_m m, eX_m i, eX_m j] (by decide : (0 : Fin 3) ≠ 1)
    have harg : (![eT_m m, eX_m i, eX_m j] ∘ Equiv.swap (0 : Fin 3) 1) =
        ![eX_m i, eT_m m, eX_m j] := by funext r; fin_cases r <;> rfl
    change η (![eT_m m, eX_m i, eX_m j] ∘ Equiv.swap (0 : Fin 3) 1) =
      -η ![eT_m m, eX_m i, eX_m j] at h
    rw [harg, ht i j, neg_zero] at h; exact h
  have hT_swap02 (i j : Fin m) : η ![eX_m i, eX_m j, eT_m m] = 0 := by
    have h := η.map_swap ![eX_m i, eT_m m, eX_m j] (by decide : (1 : Fin 3) ≠ 2)
    have harg : (![eX_m i, eT_m m, eX_m j] ∘ Equiv.swap (1 : Fin 3) 2) =
        ![eX_m i, eX_m j, eT_m m] := by funext r; fin_cases r <;> rfl
    change η (![eX_m i, eT_m m, eX_m j] ∘ Equiv.swap (1 : Fin 3) 2) =
      -η ![eX_m i, eT_m m, eX_m j] at h
    rw [harg, hT_swap01 i j, neg_zero] at h; exact h
  have hbasis (b₀ b₁ b₂ : PhasePoint m)
      (hb₀ : b₀ = eT_m m ∨ ∃ i, b₀ = eX_m i)
      (hb₁ : b₁ = eT_m m ∨ ∃ i, b₁ = eX_m i)
      (hb₂ : b₂ = eT_m m ∨ ∃ i, b₂ = eX_m i) : η ![b₀, b₁, b₂] = 0 := by
    rcases hb₀ with rfl | ⟨i, rfl⟩ <;> rcases hb₁ with rfl | ⟨j, rfl⟩ <;>
      rcases hb₂ with rfl | ⟨k, rfl⟩
    · exact η.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
    · exact η.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
    · exact η.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
    · exact ht j k
    · exact η.map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
    · exact hT_swap01 i k
    · exact hT_swap02 i j
    · exact hx i j k
  have hstep (f : Fin 3 → PhasePoint m) (idx : Fin 3)
      (h0 : η (Function.update f idx (eT_m m)) = 0)
      (hi : ∀ k : Fin m, η (Function.update f idx (eX_m k)) = 0) (z : PhasePoint m) :
      η (Function.update f idx z) = 0 := by
    rw [phasePoint_eq_sum_basis z, η.map_update_add, η.map_update_smul, h0, smul_zero, zero_add]
    have hsum (s : Finset (Fin m)) :
        η (Function.update f idx (∑ k ∈ s, z.2 k • eX_m k)) = 0 := by
      classical
      induction s using Finset.induction_on with
      | empty => simp [η.map_update_zero]
      | insert a t hat ih =>
        rw [Finset.sum_insert hat, η.map_update_add, η.map_update_smul, hi a, smul_zero, zero_add,
          ih]
    exact hsum Finset.univ
  ext v
  have hv : v = ![v 0, v 1, v 2] := by funext r; fin_cases r <;> rfl
  rw [hv]
  have h2 (b₀ b₁ : PhasePoint m) (hb₀ : b₀ = eT_m m ∨ ∃ i, b₀ = eX_m i)
      (hb₁ : b₁ = eT_m m ∨ ∃ i, b₁ = eX_m i) (z : PhasePoint m) : η ![b₀, b₁, z] = 0 := by
    have hu (x : PhasePoint m) : ![b₀, b₁, x] = Function.update ![b₀, b₁, 0] 2 x := by
      funext r; fin_cases r <;> rfl
    rw [hu]; refine hstep ![b₀, b₁, 0] 2 ?_ ?_ z
    · rw [← hu]; exact hbasis b₀ b₁ (eT_m m) hb₀ hb₁ (Or.inl rfl)
    · intro k; rw [← hu]; exact hbasis b₀ b₁ (eX_m k) hb₀ hb₁ (Or.inr ⟨k, rfl⟩)
  have h1 (b₀ : PhasePoint m) (hb₀ : b₀ = eT_m m ∨ ∃ i, b₀ = eX_m i) (y z : PhasePoint m) :
      η ![b₀, y, z] = 0 := by
    have hu (x : PhasePoint m) : ![b₀, x, z] = Function.update ![b₀, 0, z] 1 x := by
      funext r; fin_cases r <;> rfl
    rw [hu]; refine hstep ![b₀, 0, z] 1 ?_ ?_ y
    · rw [← hu]; exact h2 b₀ (eT_m m) hb₀ (Or.inl rfl) z
    · intro j; rw [← hu]; exact h2 b₀ (eX_m j) hb₀ (Or.inr ⟨j, rfl⟩) z
  have hu (x : PhasePoint m) : ![x, v 1, v 2] = Function.update ![0, v 1, v 2] 0 x := by
    funext r; fin_cases r <;> rfl
  rw [hu]; refine hstep ![0, v 1, v 2] 0 ?_ ?_ (v 0)
  · rw [← hu]; exact h1 (eT_m m) (Or.inl rfl) (v 1) (v 2)
  · intro i; rw [← hu]; exact h1 (eX_m i) (Or.inr ⟨i, rfl⟩) (v 1) (v 2)

private def twoFormChart {m : ℕ} {U : Opens (PhasePoint m)}
    (A : Fin m → Fin m → U → ℝ) (B : Fin m → U → ℝ) :
    PhasePoint m → PhasePoint m [⋀^Fin (1 + 1)]→L[ℝ] ℝ := fun p ↦
  (1 / 2 : ℝ) • (∑ i : Fin m, ∑ j : Fin m,
      extendByZeroMD (A i j) p • (dxCLM_m i).wedge (dxCLM_m j)) +
    ∑ i : Fin m, extendByZeroMD (B i) p • (dtCLM_m m).wedge (dxCLM_m i)

private lemma inChartAt_twoFormMD_eventuallyEq {m : ℕ} {U : Opens (PhasePoint m)}
    (A : Fin m → Fin m → U → ℝ)
    (hA : ∀ i j, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (A i j))
    (B : Fin m → U → ℝ)
    (hB : ∀ i, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (B i)) (u : U) :
    RoughForm.inChartAt (twoFormMD A hA B hB).1 u =ᶠ[𝓝 u.1] twoFormChart A B := by
  have hsub := subtype_val_chartAt_symm_eventuallyEq_MD u
  filter_upwards [U.isOpen.mem_nhds u.2, hsub, hsub.eventually_nhds] with p hp hsp hsub_p
  have hp' : p ∈ U := hp
  have hidx : (extChartAt 𝓘(ℝ, PhasePoint m) u).symm p = ⟨p, hp'⟩ := Subtype.ext hsp
  ext w
  have hw : w = ![w 0, w 1] := by funext r; fin_cases r <;> rfl
  rw [hw, RoughForm.inChartAt_apply]
  have harg : (fun k : Fin 2 ↦ mfderivWithin 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, PhasePoint m)
      (extChartAt 𝓘(ℝ, PhasePoint m) u).symm (range 𝓘(ℝ, PhasePoint m)) p (![w 0, w 1] k)) =
      ![w 0, w 1] := by
    funext k; exact mfderivWithin_extChartAt_symm_MD u hsub_p _
  rw [harg, hidx]
  let u' : U := ⟨p, hp'⟩
  let w' : Fin 2 → TangentSpace 𝓘(ℝ, PhasePoint m) u' := ![w 0, w 1]
  change (twoFormMD A hA B hB).1 u' w' = twoFormChart A B p ![w 0, w 1]
  rw [twoFormMD_apply]
  simp only [twoFormChart, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sum_apply, smul_eq_mul, ContinuousAlternatingMap.wedge_apply_one_one,
    dtCLM_m_apply, dxCLM_m_apply, extendByZeroMD_of_mem _ hp', Matrix.cons_val_fin_one]
  rfl

private lemma differentiableAt_twoFormChart {m : ℕ} {U : Opens (PhasePoint m)}
    (A : Fin m → Fin m → U → ℝ)
    (hA : ∀ i j, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (A i j))
    (B : Fin m → U → ℝ)
    (hB : ∀ i, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (B i)) (u : U) :
    DifferentiableAt ℝ (twoFormChart A B) u.1 := by
  have hAd (i j : Fin m) : DifferentiableAt ℝ (extendByZeroMD (A i j)) u.1 :=
    (contDiffAt_extendByZeroMD (hA i j) u).differentiableAt (by simp)
  have hBd (i : Fin m) : DifferentiableAt ℝ (extendByZeroMD (B i)) u.1 :=
    (contDiffAt_extendByZeroMD (hB i) u).differentiableAt (by simp)
  have h1 : DifferentiableAt ℝ
      (fun p ↦ ∑ i : Fin m, ∑ j : Fin m,
        extendByZeroMD (A i j) p • (dxCLM_m i).wedge (dxCLM_m j)) u.1 :=
    DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ (hAd i j).smul_const _
  have h2 : DifferentiableAt ℝ
      (fun p ↦ ∑ i : Fin m, extendByZeroMD (B i) p • (dtCLM_m m).wedge (dxCLM_m i)) u.1 :=
    DifferentiableAt.fun_sum fun i _ ↦ (hBd i).smul_const _
  exact (h1.const_smul (1 / 2 : ℝ)).add h2

private lemma twoFormChart_apply_eX_eX {m : ℕ} {U : Opens (PhasePoint m)}
    (A : Fin m → Fin m → U → ℝ) (hskew : ∀ u i j, A j i u = -A i j u)
    (B : Fin m → U → ℝ) (u : U) (a b : Fin m) :
    (fun p ↦ twoFormChart A B p ![eX_m a, eX_m b]) =ᶠ[𝓝 u.1] extendByZeroMD (A a b) := by
  filter_upwards [U.isOpen.mem_nhds u.2] with p hp
  have hp' : p ∈ U := hp
  simp only [twoFormChart, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sum_apply, smul_eq_mul, ContinuousAlternatingMap.wedge_apply_one_one,
    dtCLM_m_apply, dxCLM_m_apply, Matrix.cons_val_fin_one, eX_m, zero_mul, sub_self, mul_zero,
    Finset.sum_const_zero, add_zero, Pi.single_apply, mul_sub, Finset.sum_sub_distrib,
    extendByZeroMD_of_mem _ hp']
  have h1 : ∑ i : Fin m, ∑ j : Fin m,
      A i j ⟨p, hp'⟩ * ((if i = a then (1 : ℝ) else 0) * (if j = b then 1 else 0)) =
      A a b ⟨p, hp'⟩ := by simp [eq_comm]
  have h2 : ∑ i : Fin m, ∑ j : Fin m,
      A i j ⟨p, hp'⟩ * ((if i = b then (1 : ℝ) else 0) * (if j = a then 1 else 0)) =
      A b a ⟨p, hp'⟩ := by simp [eq_comm]
  rw [h1, h2, hskew ⟨p, hp'⟩ a b]
  ring

private lemma twoFormChart_apply_eT_eX {m : ℕ} {U : Opens (PhasePoint m)}
    (A : Fin m → Fin m → U → ℝ) (B : Fin m → U → ℝ) (u : U) (a : Fin m) :
    (fun p ↦ twoFormChart A B p ![eT_m m, eX_m a]) =ᶠ[𝓝 u.1] extendByZeroMD (B a) := by
  filter_upwards [U.isOpen.mem_nhds u.2] with p hp
  simp [twoFormChart, ContinuousAlternatingMap.wedge_apply_one_one, eT_m, eX_m, Pi.single_apply,
    eq_comm]

/-- Closedness $d\alpha = 0$ of $\alpha = \frac{1}{2}\sum_{i,j} A_{ij}\,dx^i\wedge dx^j +
\sum_i B_i\,dt\wedge dx^i$ is equivalent to spatial closedness `ClosedSpatialTwoForm U A`
together with $\partial_t A_{ij} + \partial_{x^j} B_i - \partial_{x^i} B_j = 0$
(`main.tex:801–808`). -/
theorem mextDeriv_twoFormMD_eq_zero_iff {m : ℕ} {U : Opens (PhasePoint m)}
    (A : Fin m → Fin m → U → ℝ)
    (hA : ∀ i j, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (A i j))
    (hskew : ∀ u i j, A j i u = -A i j u)
    (B : Fin m → U → ℝ)
    (hB : ∀ i, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (B i)) :
    mextDeriv (twoFormMD A hA B hB).1 = 0 ↔
      ClosedSpatialTwoForm U A ∧
        ∀ (u : U) (i j : Fin m),
          dtPartOnMD (A i j) u + dxPartOnMD j (B i) u - dxPartOnMD i (B j) u = 0 := by
  have hmext (u : U) : mextDeriv (twoFormMD A hA B hB).1 u = extDeriv (twoFormChart A B) u.1 := by
    simp only [mextDeriv_def, modelWithCornersSelf_coe, range_id, extDerivWithin_univ]
    have hpt : (extChartAt 𝓘(ℝ, PhasePoint m) u) u = u.1 := rfl
    rw [hpt, (inChartAt_twoFormMD_eventuallyEq A hA B hB u).extDeriv_eq]
  have heval_tx (u : U) (i j : Fin m) :
      extDeriv (twoFormChart A B) u.1 ![eT_m m, eX_m i, eX_m j] =
        dtPartOnMD (A i j) u + dxPartOnMD j (B i) u - dxPartOnMD i (B j) u := by
    rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three]
    have hr0 : (0 : Fin 3).removeNth ![eT_m m, eX_m i, eX_m j] = ![eX_m i, eX_m j] := by
      funext r; fin_cases r <;> rfl
    have hr1 : (1 : Fin 3).removeNth ![eT_m m, eX_m i, eX_m j] = ![eT_m m, eX_m j] := by
      funext r; fin_cases r <;> rfl
    have hr2 : (2 : Fin 3).removeNth ![eT_m m, eX_m i, eX_m j] = ![eT_m m, eX_m i] := by
      funext r; fin_cases r <;> rfl
    have hd := differentiableAt_twoFormChart A hA B hB u
    have hv2 : (![eT_m m, eX_m i, eX_m j] : Fin 3 → PhasePoint m) 2 = eX_m j := rfl
    simp only [Fin.val_zero, pow_zero, one_smul, hr0, Fin.val_one, pow_one, neg_smul, hr1,
      Fin.val_two, even_two, Even.neg_pow, one_pow, hr2, Matrix.cons_val_zero, Matrix.cons_val_one,
      hv2]
    rw [← fderiv_continuousAlternatingMap_apply_const_apply hd ![eX_m i, eX_m j] (eT_m m),
      ← fderiv_continuousAlternatingMap_apply_const_apply hd ![eT_m m, eX_m j] (eX_m i),
      ← fderiv_continuousAlternatingMap_apply_const_apply hd ![eT_m m, eX_m i] (eX_m j),
      (twoFormChart_apply_eX_eX A hskew B u i j).fderiv_eq,
      (twoFormChart_apply_eT_eX A B u j).fderiv_eq,
      (twoFormChart_apply_eT_eX A B u i).fderiv_eq]
    simp only [dtPartOnMD_apply, dxPartOnMD_apply]
    ring
  have heval_xx (u : U) (k i j : Fin m) :
      extDeriv (twoFormChart A B) u.1 ![eX_m k, eX_m i, eX_m j] =
        dxPartOnMD k (A i j) u + dxPartOnMD i (A j k) u + dxPartOnMD j (A k i) u := by
    rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three]
    have hr0 : (0 : Fin 3).removeNth ![eX_m k, eX_m i, eX_m j] = ![eX_m i, eX_m j] := by
      funext r; fin_cases r <;> rfl
    have hr1 : (1 : Fin 3).removeNth ![eX_m k, eX_m i, eX_m j] = ![eX_m k, eX_m j] := by
      funext r; fin_cases r <;> rfl
    have hr2 : (2 : Fin 3).removeNth ![eX_m k, eX_m i, eX_m j] = ![eX_m k, eX_m i] := by
      funext r; fin_cases r <;> rfl
    have hd := differentiableAt_twoFormChart A hA B hB u
    have hv2 : (![eX_m k, eX_m i, eX_m j] : Fin 3 → PhasePoint m) 2 = eX_m j := rfl
    simp only [Fin.val_zero, pow_zero, one_smul, hr0, Fin.val_one, pow_one, neg_smul, hr1,
      Fin.val_two, even_two, Even.neg_pow, one_pow, hr2, Matrix.cons_val_zero, Matrix.cons_val_one,
      hv2]
    rw [← fderiv_continuousAlternatingMap_apply_const_apply hd ![eX_m i, eX_m j] (eX_m k),
      ← fderiv_continuousAlternatingMap_apply_const_apply hd ![eX_m k, eX_m j] (eX_m i),
      ← fderiv_continuousAlternatingMap_apply_const_apply hd ![eX_m k, eX_m i] (eX_m j),
      (twoFormChart_apply_eX_eX A hskew B u i j).fderiv_eq,
      (twoFormChart_apply_eX_eX A hskew B u k j).fderiv_eq,
      (twoFormChart_apply_eX_eX A hskew B u k i).fderiv_eq]
    have hneg : dxPartOnMD i (A k j) u = -dxPartOnMD i (A j k) u := by
      have hfun : A k j = fun w ↦ -A j k w := funext fun w ↦ hskew w j k
      rw [hfun, dxPartOnMD_neg]
    simp only [dxPartOnMD_apply] at hneg ⊢
    linarith
  constructor
  · intro h0
    have h0' (u : U) : extDeriv (twoFormChart A B) u.1 = 0 := by
      rw [← hmext u]
      exact congrFun h0 u
    refine ⟨fun u i j k ↦ ?_, fun u i j ↦ ?_⟩
    · rw [← heval_xx u k i j, h0' u]; rfl
    · rw [← heval_tx u i j, h0' u]; rfl
  · rintro ⟨hclosed, htx⟩
    funext u
    rw [hmext u]
    exact alternating3_eq_zero_of_basis (extDeriv (twoFormChart A B) u.1)
      (fun i j ↦ by rw [heval_tx u i j]; exact htx u i j)
      (fun k i j ↦ by rw [heval_xx u k i j]; exact hclosed u i j k)

/-- Under the contraction condition $B_i = \sum_j A_{ij} X^j$ (i.e. $i(\Gamma)\alpha = 0$),
closedness $d\alpha = 0$ is equivalent to spatial closedness `ClosedSpatialTwoForm U A` together
with the invariant 2-form PDE system `InvariantTwoFormPDE U X A` (`(\ref{theA})`,
`main.tex:799–808`). -/
theorem mextDeriv_twoFormMD_eq_zero_of_interior_iff {m : ℕ} {U : Opens (PhasePoint m)}
    (A : Fin m → Fin m → U → ℝ)
    (hA : ∀ i j, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (A i j))
    (hskew : ∀ u i j, A j i u = -A i j u)
    (B : Fin m → U → ℝ)
    (hB : ∀ i, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (B i))
    (X : Fin m → U → ℝ)
    (hX : ∀ i, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (X i))
    (hBX : ∀ u i, B i u = ∑ j : Fin m, A i j u * X j u) :
    mextDeriv (twoFormMD A hA B hB).1 = 0 ↔
      ClosedSpatialTwoForm U A ∧ InvariantTwoFormPDE U X A := by
  rw [mextDeriv_twoFormMD_eq_zero_iff A hA hskew B hB]
  have hBderiv (r i : Fin m) (u : U) :
      dxPartOnMD r (B i) u =
        ∑ k : Fin m, (dxPartOnMD r (A i k) u * X k u + A i k u * dxPartOnMD r (X k) u) := by
    have hfun : B i = fun w ↦ ∑ k : Fin m, A i k w * X k w := funext fun w ↦ hBX w i
    rw [hfun, dxPartOnMD_sum Finset.univ r (fun k w ↦ A i k w * X k w)
      (fun k _ ↦ (hA i k).mul (hX k)) u]
    exact Finset.sum_congr rfl fun k _ ↦ dxPartOnMD_mul r (hA i k) (hX k) u
  have hident (hclosed : ClosedSpatialTwoForm U A) (u : U) (i j : Fin m) :
      dtPartOnMD (A i j) u + dxPartOnMD j (B i) u - dxPartOnMD i (B j) u =
        dtPartOnMD (A i j) u +
          ∑ k : Fin m, (X k u * dxPartOnMD k (A i j) u +
            A k j u * dxPartOnMD i (X k) u + A i k u * dxPartOnMD j (X k) u) := by
    rw [hBderiv j i u, hBderiv i j u]
    have hsum :
        (∑ k : Fin m, (dxPartOnMD j (A i k) u * X k u + A i k u * dxPartOnMD j (X k) u)) -
        (∑ k : Fin m, (dxPartOnMD i (A j k) u * X k u + A j k u * dxPartOnMD i (X k) u)) =
        ∑ k : Fin m, (X k u * dxPartOnMD k (A i j) u +
          A k j u * dxPartOnMD i (X k) u + A i k u * dxPartOnMD j (X k) u) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hneg1 : dxPartOnMD j (A i k) u = -dxPartOnMD j (A k i) u := by
        have hfun : A i k = fun w ↦ -A k i w := funext fun w ↦ hskew w k i
        rw [hfun, dxPartOnMD_neg]
      have hneg2 : A j k u = -A k j u := hskew u k j
      have hcl := hclosed u i j k
      rw [hneg1, hneg2]
      have hx : (-dxPartOnMD j (A k i) u - dxPartOnMD i (A j k) u) = dxPartOnMD k (A i j) u := by
        linarith
      calc (-dxPartOnMD j (A k i) u * X k u + A i k u * dxPartOnMD j (X k) u) -
            (dxPartOnMD i (A j k) u * X k u + -A k j u * dxPartOnMD i (X k) u)
          = (-dxPartOnMD j (A k i) u - dxPartOnMD i (A j k) u) * X k u +
              A k j u * dxPartOnMD i (X k) u + A i k u * dxPartOnMD j (X k) u := by ring
        _ = X k u * dxPartOnMD k (A i j) u +
              A k j u * dxPartOnMD i (X k) u + A i k u * dxPartOnMD j (X k) u := by
            rw [hx]; ring
    linarith
  constructor
  · rintro ⟨hclosed, htx⟩
    exact ⟨hclosed, fun u i j ↦ by rw [← hident hclosed u i j]; exact htx u i j⟩
  · rintro ⟨hclosed, hpde⟩
    exact ⟨hclosed, fun u i j ↦ by rw [hident hclosed u i j]; exact hpde u i j⟩

/-- Section 6 inverse-problem theorem (forward direction, `main.tex:795–808`):
given a regular affine Lagrangian `L` on `U` whose Birkhoff equations are solved by a smooth
vector field `X`, setting $A_{ij} = \mu_{ij}$ and $B_i = \mathrm{w}_i$ yields a smooth
skew-symmetric non-degenerate solution of `ClosedSpatialTwoForm U A` and
`InvariantTwoFormPDE U X A` with $\alpha = d\lambda$, $d\alpha = 0$, and $i(\Gamma)\alpha = 0$. -/
theorem exists_invariantTwoForm_of_affineLagrangianMD {m : ℕ} {U : Opens (PhasePoint m)}
    (L : AffineLagrangianMD U) (hdet : ∀ u : U, (Matrix.of (L.muMat u)).det ≠ 0)
    (X : Fin m → U → ℝ) (hX : ∀ i, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (X i))
    (hsol : ∀ u : U, L.BirkhoffEqAt u (fun j ↦ X j u)) :
    let A : Fin m → Fin m → U → ℝ := fun i j u ↦ L.muMat u i j
    let B : Fin m → U → ℝ := fun i u ↦ L.wVec u i
    (∀ u i j, A j i u = -A i j u) ∧
    (∀ u : U, (Matrix.of (fun i j ↦ A i j u)).det ≠ 0) ∧
    (∀ u i, B i u = ∑ j : Fin m, A i j u * X j u) ∧
    (twoFormMD A L.muMat_smooth B L.wVec_smooth).1 = mextDeriv L.oneForm.1 ∧
    mextDeriv (twoFormMD A L.muMat_smooth B L.wVec_smooth).1 = 0 ∧
    RoughForm.interior (nonAutonomousSectionMD X)
      (twoFormMD A L.muMat_smooth B L.wVec_smooth).1 = 0 ∧
    ClosedSpatialTwoForm U A ∧
    InvariantTwoFormPDE U X A := by
  dsimp only
  have hskew : ∀ u i j, L.muMat u j i = -L.muMat u i j := fun u i j ↦ L.muMat_skew u i j
  have hBX : ∀ u i, L.wVec u i = ∑ j : Fin m, L.muMat u i j * X j u :=
    fun u i ↦ (hsol u i).symm
  have htwo : (twoFormMD (fun i j u ↦ L.muMat u i j) L.muMat_smooth
      (fun i u ↦ L.wVec u i) L.wVec_smooth).1 = mextDeriv L.oneForm.1 :=
    L.mextDeriv_oneForm.symm
  have hd0 : mextDeriv (twoFormMD (fun i j u ↦ L.muMat u i j) L.muMat_smooth
      (fun i u ↦ L.wVec u i) L.wVec_smooth).1 = 0 := by
    rw [htwo]
    exact SmoothForm.mextDeriv_mextDeriv L.oneForm
  have hint0 : RoughForm.interior (nonAutonomousSectionMD X)
      (twoFormMD (fun i j u ↦ L.muMat u i j) L.muMat_smooth
        (fun i u ↦ L.wVec u i) L.wVec_smooth).1 = 0 :=
    (interior_twoFormMD_eq_zero_iff (fun i j u ↦ L.muMat u i j) L.muMat_smooth hskew
      (fun i u ↦ L.wVec u i) L.wVec_smooth X).mpr hBX
  have hcp := (mextDeriv_twoFormMD_eq_zero_of_interior_iff (fun i j u ↦ L.muMat u i j)
    L.muMat_smooth hskew (fun i u ↦ L.wVec u i) L.wVec_smooth X hX hBX).mp hd0
  exact ⟨hskew, hdet, hBX, htwo, hd0, hint0, hcp.1, hcp.2⟩

private def evalAlt1CLM {m : ℕ} (w : PhasePoint m) :
    (PhasePoint m [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun α ↦ α ![w]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ‖w‖
    (fun α ↦ by
      have h := α.le_opNorm ![w]
      have hprod : ∏ i : Fin 1, ‖(![w] : Fin 1 → PhasePoint m) i‖ = ‖w‖ := by simp
      simpa [hprod, mul_comm] using h)

/-- Section 6 inverse-problem theorem (converse direction on star-convex open domains,
`main.tex:795–808`): given a smooth non-autonomous vector field $X$ and a smooth skew-symmetric
non-degenerate solution $A$ of `ClosedSpatialTwoForm U A` and `InvariantTwoFormPDE U X A` on a
star-convex open domain `U`, the Poincaré lemma constructs a regular affine Lagrangian
`L : AffineLagrangianMD U` integrating $\alpha$ whose Birkhoff equations are equivalent to
$\dot{x} = X(t, x)$. -/
theorem exists_affineLagrangianMD_of_invariantTwoForm_of_starConvex {m : ℕ}
    {U : Opens (PhasePoint m)} (hstar : ∃ p₀ ∈ U, StarConvex ℝ p₀ (U : Set (PhasePoint m)))
    (X : Fin m → U → ℝ) (hX : ∀ i, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (X i))
    (A : Fin m → Fin m → U → ℝ)
    (hA : ∀ i j, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (A i j))
    (hskew : ∀ u i j, A j i u = -A i j u)
    (hdet : ∀ u : U, (Matrix.of (fun i j ↦ A i j u)).det ≠ 0)
    (hclosed : ClosedSpatialTwoForm U A) (hpde : InvariantTwoFormPDE U X A) :
    let B : Fin m → U → ℝ := fun i u ↦ ∑ j : Fin m, A i j u * X j u
    have hB : ∀ i, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (B i) :=
      fun i ↦ ContMDiff.sum fun j _ ↦ (hA i j).mul (hX j)
    ∃ L : AffineLagrangianMD U,
      (∀ u i j, L.muMat u i j = A i j u) ∧
      (∀ u i, L.wVec u i = B i u) ∧
      (∀ u v, L.BirkhoffEqAt u v ↔ v = fun j ↦ X j u) ∧
      mextDeriv L.oneForm.1 = (twoFormMD A hA B hB).1 := by
  dsimp only
  let B : Fin m → U → ℝ := fun i u ↦ ∑ j : Fin m, A i j u * X j u
  have hB : ∀ i, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (B i) :=
    fun i ↦ ContMDiff.sum fun j _ ↦ (hA i j).mul (hX j)
  obtain ⟨p₀, _, hsc⟩ := hstar
  have hd_two : mextDeriv (twoFormMD A hA B hB).1 = 0 :=
    (mextDeriv_twoFormMD_eq_zero_of_interior_iff A hA hskew B hB X hX (fun _ _ ↦ rfl)).mpr
      ⟨hclosed, hpde⟩
  have hη_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (twoFormChart A B) (U : Set (PhasePoint m)) := by
    intro p hp
    let u : U := ⟨p, hp⟩
    have hAs (i j : Fin m) : ContDiffAt ℝ (⊤ : ℕ∞) (extendByZeroMD (A i j)) p :=
      contDiffAt_extendByZeroMD (hA i j) u
    have hBs (i : Fin m) : ContDiffAt ℝ (⊤ : ℕ∞) (extendByZeroMD (B i)) p :=
      contDiffAt_extendByZeroMD (hB i) u
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q ↦ ∑ i : Fin m, ∑ j : Fin m,
          extendByZeroMD (A i j) q • (dxCLM_m i).wedge (dxCLM_m j)) p :=
      ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ (hAs i j).smul contDiffAt_const
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q ↦ ∑ i : Fin m, extendByZeroMD (B i) q • (dtCLM_m m).wedge (dxCLM_m i)) p :=
      ContDiffAt.sum fun i _ ↦ (hBs i).smul contDiffAt_const
    exact (((contDiffAt_const (c := (1 / 2 : ℝ))).smul h1).add h2).contDiffWithinAt
  have hη_closed : ∀ y ∈ (U : Set (PhasePoint m)), extDeriv (twoFormChart A B) y = 0 := by
    intro y hy
    let u : U := ⟨y, hy⟩
    have h0 := congrFun hd_two u
    simp only [mextDeriv_def, modelWithCornersSelf_coe, range_id, extDerivWithin_univ] at h0
    have hpt : (extChartAt 𝓘(ℝ, PhasePoint m) u) u = u.1 := rfl
    rw [hpt, (inChartAt_twoFormMD_eventuallyEq A hA B hB u).extDeriv_eq] at h0
    exact h0
  obtain ⟨ψ, hψ_smooth, _, hdψ⟩ :=
    hsc.exists_contDiffOn_forall_extDeriv_eq U.isOpen (le_top : (1 : ℕ∞) ≤ ⊤) hη_smooth hη_closed
  have hψ_eval_smooth (w : PhasePoint m) :
      ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (fun u : U ↦ ψ u.1 ![w]) := by
    intro u
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p ↦ evalAlt1CLM w (ψ p)) u.1 :=
      (evalAlt1CLM w).contDiff.contDiffAt.comp u.1 (hψ_smooth.contDiffAt (U.isOpen.mem_nhds u.2))
    exact hcd.contMDiffAt.comp u (contMDiff_subtype_val (U := U) u)
  let L : AffineLagrangianMD U := {
    m_coeff := fun i u ↦ ψ u.1 ![eX_m i]
    H := fun u ↦ ψ u.1 ![eT_m m]
    m_smooth := fun i ↦ hψ_eval_smooth (eX_m i)
    H_smooth := hψ_eval_smooth (eT_m m)
  }
  have hone_chart (u : U) : RoughForm.inChartAt L.oneForm.1 u =ᶠ[𝓝 u.1] ψ := by
    have hsub := subtype_val_chartAt_symm_eventuallyEq_MD u
    filter_upwards [U.isOpen.mem_nhds u.2, hsub, hsub.eventually_nhds] with p hp hsp hsub_p
    have hp' : p ∈ U := hp
    have hidx : (extChartAt 𝓘(ℝ, PhasePoint m) u).symm p = ⟨p, hp'⟩ := Subtype.ext hsp
    ext w
    have hw : w = ![w 0] := by funext r; fin_cases r; rfl
    rw [RoughForm.inChartAt_apply]
    have hmf := mfderivWithin_extChartAt_symm_MD u hsub_p (w 0)
    have harg : (fun k : Fin 1 ↦ mfderivWithin 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, PhasePoint m)
        (extChartAt 𝓘(ℝ, PhasePoint m) u).symm (range 𝓘(ℝ, PhasePoint m)) p (w k)) = w := by
      funext k; fin_cases k; exact hmf
    rw [harg, hidx]
    let L₁ : PhasePoint m →L[ℝ] ℝ :=
      (ContinuousAlternatingMap.ofSubsingleton ℝ (PhasePoint m) ℝ (0 : Fin 1)).symm (ψ p)
    have hL₁ (z : PhasePoint m) : ψ p ![z] = L₁ z := by
      have hz : (![z] : Fin 1 → PhasePoint m) = fun _ ↦ z := by funext r; fin_cases r; rfl
      rw [hz, ← ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply]
    have hlin : ψ p ![w 0] =
        (w 0).1 * ψ p ![eT_m m] + ∑ i : Fin m, (w 0).2 i * ψ p ![eX_m i] := by
      rw [hL₁ (w 0), hL₁ (eT_m m)]
      simp_rw [hL₁]
      conv_lhs => rw [phasePoint_eq_sum_basis (w 0)]
      simp only [map_add, map_sum, map_smul, smul_eq_mul]
    let u' : U := ⟨p, hp'⟩
    let w' : Fin 1 → TangentSpace 𝓘(ℝ, PhasePoint m) u' := w
    conv_rhs => rw [hw]
    change L.oneForm.1 u' w' = ψ p ![w 0]
    simp only [L, AffineLagrangianMD.oneForm, SmoothForm.add_toRoughForm, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, smoothForm_sum_apply, smulSmoothFormMD_apply,
      dxFormMD_apply, dtFormMD_apply, hlin]
    change (∑ x : Fin m, ψ p ![eX_m x] * (w 0).2 x) + ψ p ![eT_m m] * (w 0).1 =
      (w 0).1 * ψ p ![eT_m m] + ∑ i : Fin m, (w 0).2 i * ψ p ![eX_m i]
    rw [add_comm]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hdL : mextDeriv L.oneForm.1 = (twoFormMD A hA B hB).1 := by
    funext u
    simp only [mextDeriv_def, modelWithCornersSelf_coe, range_id, extDerivWithin_univ]
    have hpt : (extChartAt 𝓘(ℝ, PhasePoint m) u) u = u.1 := rfl
    rw [hpt, (hone_chart u).extDeriv_eq, hdψ u.1 u.2]
    ext w
    have hw : w = ![w 0, w 1] := by funext r; fin_cases r <;> rfl
    let w' : Fin 2 → TangentSpace 𝓘(ℝ, PhasePoint m) u := w
    change twoFormChart A B u.1 w = (twoFormMD A hA B hB).1 u w'
    conv_lhs => rw [hw]
    rw [twoFormMD_apply]
    simp only [twoFormChart, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul,
      ContinuousAlternatingMap.wedge_apply_one_one, dtCLM_m_apply, dxCLM_m_apply,
      extendByZeroMD_of_mem _ u.2, Matrix.cons_val_fin_one, Subtype.coe_eta]
    rfl
  have hmu (u : U) (i j : Fin m) : L.muMat u i j = A i j u := by
    let v : Fin 2 → TangentSpace 𝓘(ℝ, PhasePoint m) u :=
      ![(eX_m i : TangentSpace 𝓘(ℝ, PhasePoint m) u),
        (eX_m j : TangentSpace 𝓘(ℝ, PhasePoint m) u)]
    have h := DFunLike.congr_fun (congrFun (L.mextDeriv_oneForm.symm.trans hdL) u) v
    rw [twoFormMD_apply_eX_eX (fun a b w ↦ L.muMat w a b) L.muMat_smooth
        (fun w a b ↦ L.muMat_skew w a b) (fun a w ↦ L.wVec w a) L.wVec_smooth u i j,
      twoFormMD_apply_eX_eX A hA hskew B hB u i j] at h
    exact h
  have hw_eq (u : U) (i : Fin m) : L.wVec u i = B i u := by
    let v : Fin 2 → TangentSpace 𝓘(ℝ, PhasePoint m) u :=
      ![(eT_m m : TangentSpace 𝓘(ℝ, PhasePoint m) u),
        (eX_m i : TangentSpace 𝓘(ℝ, PhasePoint m) u)]
    have h := DFunLike.congr_fun (congrFun (L.mextDeriv_oneForm.symm.trans hdL) u) v
    rw [twoFormMD_apply_eT_eX (fun a b w ↦ L.muMat w a b) L.muMat_smooth
        (fun a w ↦ L.wVec w a) L.wVec_smooth u i,
      twoFormMD_apply_eT_eX A hA B hB u i] at h
    exact h
  have hbirk (u : U) (v : Fin m → ℝ) : L.BirkhoffEqAt u v ↔ v = fun j ↦ X j u := by
    have hsol : L.BirkhoffEqAt u (fun j ↦ X j u) :=
      birkhoffEqAt_of_integrates_twoForm L X A hmu hw_eq u
    have hdetL : (Matrix.of (L.muMat u)).det ≠ 0 := by
      have hm : Matrix.of (L.muMat u) = Matrix.of (fun i j ↦ A i j u) := by
        ext i j; exact hmu u i j
      rw [hm]
      exact hdet u
    exact ⟨fun hv ↦ L.birkhoffEqAt_unique_of_det_ne_zero u hdetL hv hsol, fun hv ↦ hv ▸ hsol⟩
  exact ⟨L, hmu, hw_eq, hbirk, hdL⟩

/-- Section 6 inverse-problem characterization on a star-convex open domain
(`main.tex:795–808`): a smooth non-autonomous first-order ODE system $\dot{x}^i = X^i(t, x)$
admits a regular affine-in-velocities Lagrangian if and only if there exists a smooth
skew-symmetric non-degenerate solution $A$ of `ClosedSpatialTwoForm U A` and
`InvariantTwoFormPDE U X A`. -/
theorem exists_affineLagrangianMD_iff_exists_invariantTwoForm_of_starConvex {m : ℕ}
    {U : Opens (PhasePoint m)} (hstar : ∃ p₀ ∈ U, StarConvex ℝ p₀ (U : Set (PhasePoint m)))
    (X : Fin m → U → ℝ) (hX : ∀ i, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (X i)) :
    (∃ L : AffineLagrangianMD U,
        (∀ u : U, (Matrix.of (L.muMat u)).det ≠ 0) ∧
        (∀ u v, L.BirkhoffEqAt u v ↔ v = fun j ↦ X j u)) ↔
      (∃ (A : Fin m → Fin m → U → ℝ),
        (∀ i j, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (A i j)) ∧
        (∀ u i j, A j i u = -A i j u) ∧
        (∀ u : U, (Matrix.of (fun i j ↦ A i j u)).det ≠ 0) ∧
        ClosedSpatialTwoForm U A ∧
        InvariantTwoFormPDE U X A) := by
  constructor
  · rintro ⟨L, hdet, hbirk⟩
    have hsol : ∀ u : U, L.BirkhoffEqAt u (fun j ↦ X j u) := fun u ↦ (hbirk u _).mpr rfl
    obtain ⟨hskew, hdetA, _, _, _, _, hclosed, hpde⟩ :=
      exists_invariantTwoForm_of_affineLagrangianMD L hdet X hX hsol
    exact ⟨fun i j u ↦ L.muMat u i j, L.muMat_smooth, hskew, hdetA, hclosed, hpde⟩
  · rintro ⟨A, hA, hskew, hdet, hclosed, hpde⟩
    obtain ⟨L, hmu, _, hbirk, _⟩ :=
      exists_affineLagrangianMD_of_invariantTwoForm_of_starConvex hstar X hX A hA hskew hdet
        hclosed hpde
    refine ⟨L, fun u ↦ ?_, hbirk⟩
    have hm : Matrix.of (L.muMat u) = Matrix.of (fun i j ↦ A i j u) := by
      ext i j; exact hmu u i j
    rw [hm]
    exact hdet u

/-- Section 6 inverse-problem characterization on the full extended configuration space
$\mathbb{R} \times \mathbb{R}^m$ (`main.tex:795–808`). -/
theorem exists_affineLagrangianMD_iff_exists_invariantTwoForm_top {m : ℕ}
    (X : Fin m → (⊤ : Opens (PhasePoint m)) → ℝ)
    (hX : ∀ i, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (X i)) :
    (∃ L : AffineLagrangianMD (⊤ : Opens (PhasePoint m)),
        (∀ u, (Matrix.of (L.muMat u)).det ≠ 0) ∧
        (∀ u v, L.BirkhoffEqAt u v ↔ v = fun j ↦ X j u)) ↔
      (∃ (A : Fin m → Fin m → (⊤ : Opens (PhasePoint m)) → ℝ),
        (∀ i j, ContMDiff 𝓘(ℝ, PhasePoint m) 𝓘(ℝ, ℝ) ∞ (A i j)) ∧
        (∀ u i j, A j i u = -A i j u) ∧
        (∀ u, (Matrix.of (fun i j ↦ A i j u)).det ≠ 0) ∧
        ClosedSpatialTwoForm (⊤ : Opens (PhasePoint m)) A ∧
        InvariantTwoFormPDE (⊤ : Opens (PhasePoint m)) X A) :=
  exists_affineLagrangianMD_iff_exists_invariantTwoForm_of_starConvex
    ⟨(0, 0), trivial, starConvex_univ (0, 0)⟩ X hX

end Papers.arxiv_2211_14264
