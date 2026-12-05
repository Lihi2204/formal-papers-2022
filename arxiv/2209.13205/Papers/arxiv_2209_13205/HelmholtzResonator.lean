module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Pradovera, "Adaptive approximation
   of nonlinear eigenproblems by minimal rational interpolation", arXiv:2209.13205,
   https://arxiv.org/abs/2209.13205, DOI: https://doi.org/10.1002/pamm.202200032. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.OrderClosed

/-!
# Parametric Helmholtz Resonator Domain, Diffeomorphism, and Pullback PDE

This module formalizes Section 3 and Appendix A of Davide Pradovera, *Adaptive approximation of
nonlinear eigenproblems by minimal rational interpolation*
(`paper.tex`), establishing the geometry of the 2D parametric
Helmholtz resonator, the global $C^1$-diffeomorphism $\phi_z$ onto $\Omega(z)$, its Jacobian
$J\phi_z$ and inverse-transpose coefficients $a_1, a_2, a_3, a_4$, a compiling disproof of the
literal pulled-back PDE written in the paper, and the sharp repaired chain-rule pullback PDE and
boundary conditions under standard Lean axioms.

## Main declarations

- **Reference domain and inlet**: `HelmholtzResonator.unitDisk`,
  `HelmholtzResonator.mem_unitDisk_iff`, `HelmholtzResonator.mem_unitDisk_iff_euclidNorm`,
  `HelmholtzResonator.isOpen_unitDisk`, `HelmholtzResonator.refDomain`,
  `HelmholtzResonator.isClosed_refDomain`, `HelmholtzResonator.isCompact_refDomain`,
  `HelmholtzResonator.frontier_refDomain_eq`, `HelmholtzResonator.refInlet`,
  `HelmholtzResonator.refInlet_subset_refDomain`,
  `HelmholtzResonator.origin_mem_interior_refDomain`,
  `HelmholtzResonator.one_tenth_eleven_tenths_mem_interior_refDomain`,
  `HelmholtzResonator.curved_neck_walls_mem_frontier`,
  `HelmholtzResonator.nonempty_interior_refDomain`.
- **Parametric neck diffeomorphism**: `HelmholtzResonator.neckScale`,
  `HelmholtzResonator.neckScaleDeriv`, `HelmholtzResonator.neckScale_two`,
  `HelmholtzResonator.neckScale_pos`, `HelmholtzResonator.neckScale_pos_of_mem_Icc`,
  `HelmholtzResonator.hasDerivAt_neckScale`, `HelmholtzResonator.contDiff_neckScale`,
  `HelmholtzResonator.neckMap`, `HelmholtzResonator.neckMapInv`,
  `HelmholtzResonator.deformedDomain`, `HelmholtzResonator.neckMap_two`,
  `HelmholtzResonator.deformedDomain_two`, `HelmholtzResonator.neckMapInv_neckMap`,
  `HelmholtzResonator.neckMap_neckMapInv`, `HelmholtzResonator.bijOn_neckMap`,
  `HelmholtzResonator.contDiff_neckMap`, `HelmholtzResonator.contDiff_neckMapInv`,
  `HelmholtzResonator.neckHomeomorph`.
- **Jacobian and inverse-transpose pullback coefficients**:
  `HelmholtzResonator.neckJacobian`, `HelmholtzResonator.hasFDerivAt_neckMap`,
  `HelmholtzResonator.toMatrix_fderiv_neckMap`,
  `HelmholtzResonator.pullbackCoeffA1`,
  `HelmholtzResonator.pullbackCoeffA2`, `HelmholtzResonator.pullbackCoeffA3`,
  `HelmholtzResonator.pullbackCoeffA4`, `HelmholtzResonator.pullbackCoeffMatrix`,
  `HelmholtzResonator.pullbackCoeffMatrix_mul_jacobianTranspose`,
  `HelmholtzResonator.jacobianTranspose_mul_pullbackCoeffMatrix`.
- **Physical Helmholtz PDE, literal pullback disproof, and repaired pullback PDE**:
  `HelmholtzResonator.partialX`, `HelmholtzResonator.partialY`,
  `HelmholtzResonator.helmholtzOp`, `HelmholtzResonator.SatisfiesPhysicalHelmholtz`,
  `HelmholtzResonator.literalRefDir1`, `HelmholtzResonator.literalRefDir2`,
  `HelmholtzResonator.literalRefHelmholtzOp`,
  `HelmholtzResonator.not_literalRefHelmholtzOp_equiv_at_two`,
  `HelmholtzResonator.repairedRefDir1`, `HelmholtzResonator.repairedRefDir2`,
  `HelmholtzResonator.repairedRefHelmholtzOp`,
  `HelmholtzResonator.SatisfiesRepairedRefHelmholtz`,
  `HelmholtzResonator.repairedRefDir1_comp_neckMap`,
  `HelmholtzResonator.repairedRefDir2_comp_neckMap`,
  `HelmholtzResonator.repairedRefHelmholtzOp_comp_neckMap`,
  `HelmholtzResonator.partialX_comp_neckMap_of_lt_zero`,
  `HelmholtzResonator.satisfiesRepairedRefHelmholtz_comp_neckMap_iff`.

## Source correspondence

- `\label{sec:a}` (reference domain $\Omega^\star$, inlet $\Gamma_{\mathrm{inlet}}^\star$,
  parametric mapping $\phi_z$, deformed domain $\Omega(z)$, Jacobian $J\phi_z$, and
  inverse-transpose matrix $(J\phi_z)^{-\top}$): `HelmholtzResonator.unitDisk`,
  `HelmholtzResonator.refDomain`, `HelmholtzResonator.refInlet`,
  `HelmholtzResonator.neckScale`, `HelmholtzResonator.neckMap`,
  `HelmholtzResonator.neckMapInv`, `HelmholtzResonator.deformedDomain`,
  `HelmholtzResonator.contDiff_neckMap`, `HelmholtzResonator.contDiff_neckMapInv`,
  `HelmholtzResonator.neckJacobian`, `HelmholtzResonator.toMatrix_fderiv_neckMap`,
  `HelmholtzResonator.pullbackCoeffMatrix`,
  `HelmholtzResonator.pullbackCoeffMatrix_mul_jacobianTranspose`.
- `\label{sec:3}`, and `\label{eq:pderef}` (physical Helmholtz boundary-value
  problem, disproof of literal printed pullback, and sharp repaired pullback):
  `HelmholtzResonator.helmholtzOp`, `HelmholtzResonator.SatisfiesPhysicalHelmholtz`,
  `HelmholtzResonator.literalRefHelmholtzOp`,
  `HelmholtzResonator.not_literalRefHelmholtzOp_equiv_at_two`,
  `HelmholtzResonator.repairedRefHelmholtzOp`,
  `HelmholtzResonator.repairedRefHelmholtzOp_comp_neckMap`,
  `HelmholtzResonator.satisfiesRepairedRefHelmholtz_comp_neckMap_iff`.
-/

public noncomputable section

open Filter Metric Topology
open scoped Matrix

namespace Papers.arxiv_2209_13205

namespace HelmholtzResonator

/-! ### Reference Domain and Inlet -/

/-- Open Euclidean unit disk $B(\widehat{x}, \widehat{y}) = \{(x, y) \in \mathbb{R}^2 :
(x - c_1)^2 + (y - c_2)^2 < 1\}$ centered at `c`. -/
def unitDisk (c : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 < 1}

/-- Definitional expansion of `unitDisk`. -/
theorem unitDisk_apply (c : ℝ × ℝ) :
    unitDisk c = {p : ℝ × ℝ | (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 < 1} := by
  rw [unitDisk.eq_def]

@[simp]
theorem mem_unitDisk_iff (c p : ℝ × ℝ) :
    p ∈ unitDisk c ↔ (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 < 1 := by
  rw [unitDisk_apply]; rfl

/-- Characterization of `unitDisk` in terms of the Euclidean norm on `EuclideanSpace ℝ (Fin 2)`. -/
theorem mem_unitDisk_iff_euclidNorm (c p : ℝ × ℝ) :
    p ∈ unitDisk c ↔ ‖WithLp.toLp 2 ![p.1 - c.1, p.2 - c.2]‖ < 1 := by
  have hsq : ‖WithLp.toLp 2 ![p.1 - c.1, p.2 - c.2]‖ ^ 2 =
      (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [mem_unitDisk_iff, ← hsq]
  constructor
  · intro h
    nlinarith [norm_nonneg (WithLp.toLp 2 ![p.1 - c.1, p.2 - c.2])]
  · intro h
    exact pow_lt_one₀ (norm_nonneg _) h (by decide)

/-- Each unit disk cutout `unitDisk c` is an open subset of $\mathbb{R}^2$. -/
theorem isOpen_unitDisk (c : ℝ × ℝ) : IsOpen (unitDisk c) := by
  rw [unitDisk_apply]
  exact isOpen_lt
    (((continuous_fst.sub continuous_const).pow 2).add
      ((continuous_snd.sub continuous_const).pow 2))
    continuous_const

/-- Reference Helmholtz resonator domain
$\Omega^\star = [-\frac{1}{4}, 5] \times [-2, 2] \setminus (B(1, 2) \cup B(1, -2))$. -/
def refDomain : Set (ℝ × ℝ) :=
  (Set.Icc (-1 / 4 : ℝ) 5 ×ˢ Set.Icc (-2 : ℝ) 2) \ (unitDisk (1, 2) ∪ unitDisk (1, -2))

/-- The reference domain $\Omega^\star$ is closed in $\mathbb{R}^2$. -/
theorem isClosed_refDomain : IsClosed refDomain := by
  rw [refDomain.eq_def]
  exact (isClosed_Icc.prod isClosed_Icc).sdiff
    ((isOpen_unitDisk (1, 2)).union (isOpen_unitDisk (1, -2)))

/-- The reference domain $\Omega^\star$ is compact in $\mathbb{R}^2$. -/
theorem isCompact_refDomain : IsCompact refDomain := by
  have hsub : refDomain ⊆ Set.Icc (-1 / 4 : ℝ) 5 ×ˢ Set.Icc (-2 : ℝ) 2 := by
    rw [refDomain.eq_def]; exact Set.sdiff_subset
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_refDomain hsub

/-- Since $\Omega^\star$ is closed, its topological frontier equals
$\Omega^\star \setminus \mathrm{int}(\Omega^\star)$. -/
theorem frontier_refDomain_eq : frontier refDomain = refDomain \ interior refDomain :=
  isClosed_refDomain.frontier_eq

/-- Reference inlet boundary $\Gamma_{\mathrm{inlet}}^\star = \{-\frac{1}{4}\} \times [-2, 2]$. -/
def refInlet : Set (ℝ × ℝ) :=
  {-1 / 4} ×ˢ Set.Icc (-2 : ℝ) 2

/-- The reference inlet $\Gamma_{\mathrm{inlet}}^\star$ is a subset of $\Omega^\star$. -/
theorem refInlet_subset_refDomain : refInlet ⊆ refDomain := by
  intro p ⟨hx, hy⟩
  rw [Set.mem_singleton_iff] at hx
  rw [refDomain.eq_def]
  refine ⟨⟨⟨by linarith, by linarith⟩, hy⟩, ?_⟩
  rintro (h1 | h2)
  · rw [mem_unitDisk_iff, hx] at h1
    nlinarith [sq_nonneg (p.2 - 2)]
  · rw [mem_unitDisk_iff, hx] at h2
    nlinarith [sq_nonneg (p.2 + 2)]

/-- The origin $(0, 0)$ lies in the topological interior of $\Omega^\star$. -/
theorem origin_mem_interior_refDomain : ((0 : ℝ), (0 : ℝ)) ∈ interior refDomain := by
  let U : Set (ℝ × ℝ) :=
    (Set.Ioo (-1 / 4 : ℝ) 5 ×ˢ Set.Ioo (-2 : ℝ) 2) \
      (closure (unitDisk (1, 2)) ∪ closure (unitDisk (1, -2)))
  have hsub : U ⊆ refDomain := fun p ⟨hp1, hp2⟩ ↦ by
    rw [refDomain.eq_def]
    refine ⟨⟨Set.Ioo_subset_Icc_self hp1.1, Set.Ioo_subset_Icc_self hp1.2⟩, ?_⟩
    rintro (h | h)
    · exact hp2 (Or.inl (subset_closure h))
    · exact hp2 (Or.inr (subset_closure h))
  refine mem_interior.mpr ⟨U, hsub, (isOpen_Ioo.prod isOpen_Ioo).sdiff
    (isClosed_closure.union isClosed_closure), ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num,
      by norm_num⟩⟩, ?_⟩⟩
  rintro (h1 | h2)
  · have hcls : closure (unitDisk (1, 2)) ⊆ {p : ℝ × ℝ | (p.1 - 1) ^ 2 + (p.2 - 2) ^ 2 ≤ 1} :=
      closure_minimal (fun p hp ↦ (mem_unitDisk_iff _ _).mp hp |>.le)
        (isClosed_le (((continuous_fst.sub continuous_const).pow 2).add
          ((continuous_snd.sub continuous_const).pow 2)) continuous_const)
    have hle := hcls h1
    norm_num at hle
  · have hcls : closure (unitDisk (1, -2)) ⊆ {p : ℝ × ℝ | (p.1 - 1) ^ 2 + (p.2 + 2) ^ 2 ≤ 1} :=
      closure_minimal (fun p hp ↦ by
        have h' := (mem_unitDisk_iff _ _).mp hp
        dsimp only at h'
        rw [sub_neg_eq_add] at h'
        exact h'.le)
        (isClosed_le (((continuous_fst.sub continuous_const).pow 2).add
          ((continuous_snd.add continuous_const).pow 2)) continuous_const)
    have hle := hcls h2
    norm_num at hle

/-- Geometry witness distinguishing the circular cutout from an $L^\infty$ square:
the point $(1/10, 11/10)$ lies inside $\mathrm{int}(\Omega^\star)$. -/
theorem one_tenth_eleven_tenths_mem_interior_refDomain :
    ((1 / 10 : ℝ), (11 / 10 : ℝ)) ∈ interior refDomain := by
  let U : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | -1 / 4 < p.1 ∧ p.1 < 5 ∧ -2 < p.2 ∧ p.2 < 2 ∧
      1 < (p.1 - 1) ^ 2 + (p.2 - 2) ^ 2 ∧ 1 < (p.1 - 1) ^ 2 + (p.2 + 2) ^ 2}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {p : ℝ × ℝ | (-1 / 4 : ℝ) < p.1} := isOpen_lt continuous_const continuous_fst
    have h2 : IsOpen {p : ℝ × ℝ | p.1 < 5} := isOpen_lt continuous_fst continuous_const
    have h3 : IsOpen {p : ℝ × ℝ | (-2 : ℝ) < p.2} := isOpen_lt continuous_const continuous_snd
    have h4 : IsOpen {p : ℝ × ℝ | p.2 < 2} := isOpen_lt continuous_snd continuous_const
    have h5 : IsOpen {p : ℝ × ℝ | (1 : ℝ) < (p.1 - 1) ^ 2 + (p.2 - 2) ^ 2} :=
      isOpen_lt continuous_const
        (((continuous_fst.sub continuous_const).pow 2).add
          ((continuous_snd.sub continuous_const).pow 2))
    have h6 : IsOpen {p : ℝ × ℝ | (1 : ℝ) < (p.1 - 1) ^ 2 + (p.2 + 2) ^ 2} :=
      isOpen_lt continuous_const
        (((continuous_fst.sub continuous_const).pow 2).add
          ((continuous_snd.add continuous_const).pow 2))
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))
  have hsub : U ⊆ refDomain := fun p ⟨hx1, hx2, hy1, hy2, hd1, hd2⟩ ↦ by
    rw [refDomain.eq_def]
    refine ⟨⟨⟨hx1.le, hx2.le⟩, ⟨hy1.le, hy2.le⟩⟩, ?_⟩
    rintro (h | h)
    · rw [mem_unitDisk_iff] at h; linarith
    · rw [mem_unitDisk_iff] at h; simp only at h; linarith
  refine mem_interior.mpr ⟨U, hsub, hU_open, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Curved circular-arc neck wall witness: both $(1, 1)$ and $(1, -1)$ lie on the sound-soft
Dirichlet boundary $\partial\Omega^\star \setminus \Gamma_{\mathrm{inlet}}^\star$. -/
theorem curved_neck_walls_mem_frontier :
    ((1 : ℝ), (1 : ℝ)) ∈ frontier refDomain \ refInlet ∧
      ((1 : ℝ), (-1 : ℝ)) ∈ frontier refDomain \ refInlet := by
  have htop_mem : ((1 : ℝ), (1 : ℝ)) ∈ refDomain := by
    rw [refDomain.eq_def]
    refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
    rintro (h | h) <;> rw [mem_unitDisk_iff] at h <;> norm_num at h
  have hbot_mem : ((1 : ℝ), (-1 : ℝ)) ∈ refDomain := by
    rw [refDomain.eq_def]
    refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
    rintro (h | h) <;> rw [mem_unitDisk_iff] at h <;> norm_num at h
  have htop_nint : ((1 : ℝ), (1 : ℝ)) ∉ interior refDomain := by
    intro h
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (1, 1) h
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
    have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hmem_ball : ((1 : ℝ), 1 + δ) ∈ Metric.ball ((1 : ℝ), (1 : ℝ)) ε := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      norm_num [abs_of_pos hδ_pos]
      exact ⟨hε, hδ_lt⟩
    have hmem_ref : ((1 : ℝ), 1 + δ) ∈ refDomain := interior_subset (hball hmem_ball)
    rw [refDomain.eq_def] at hmem_ref
    apply hmem_ref.2 (Or.inl ?_)
    rw [mem_unitDisk_iff]
    nlinarith
  have hbot_nint : ((1 : ℝ), (-1 : ℝ)) ∉ interior refDomain := by
    intro h
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (1, -1) h
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
    have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hmem_ball : ((1 : ℝ), -1 - δ) ∈ Metric.ball ((1 : ℝ), (-1 : ℝ)) ε := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [sub_self, abs_zero, max_lt_iff]
      refine ⟨hε, ?_⟩
      rw [show -1 - δ - -1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      exact hδ_lt
    have hmem_ref : ((1 : ℝ), -1 - δ) ∈ refDomain := interior_subset (hball hmem_ball)
    rw [refDomain.eq_def] at hmem_ref
    apply hmem_ref.2 (Or.inr ?_)
    rw [mem_unitDisk_iff]
    nlinarith
  have htop_nin : ((1 : ℝ), (1 : ℝ)) ∉ refInlet := by
    intro h; rw [refInlet.eq_def] at h; have h1 := Set.mem_singleton_iff.mp h.1; norm_num at h1
  have hbot_nin : ((1 : ℝ), (-1 : ℝ)) ∉ refInlet := by
    intro h; rw [refInlet.eq_def] at h; have h1 := Set.mem_singleton_iff.mp h.1; norm_num at h1
  rw [frontier_refDomain_eq]
  exact ⟨⟨⟨htop_mem, htop_nint⟩, htop_nin⟩, ⟨⟨hbot_mem, hbot_nint⟩, hbot_nin⟩⟩

/-- The topological interior of $\Omega^\star$ is nonempty. -/
theorem nonempty_interior_refDomain : (interior refDomain).Nonempty :=
  ⟨(0, 0), origin_mem_interior_refDomain⟩

/-! ### Parametric Neck Scaling and Global $C^1$-Diffeomorphism $\phi_z$ -/

private def neckScaleSmooth (z x : ℝ) : ℝ :=
  (2 + z) / 4 + (2 - z) / 4 * Real.cos (Real.pi * x)

private def neckScaleSmoothDeriv (z x : ℝ) : ℝ :=
  Real.pi * ((z - 2) / 4) * Real.sin (Real.pi * x)

private theorem neckScaleSmooth_zero (z : ℝ) : neckScaleSmooth z 0 = 1 := by
  simp only [neckScaleSmooth, mul_zero, Real.cos_zero]
  ring

private theorem neckScaleSmooth_two (z : ℝ) : neckScaleSmooth z 2 = 1 := by
  have hcos : Real.cos (Real.pi * 2) = 1 := by simpa [mul_comm] using Real.cos_two_pi
  simp only [neckScaleSmooth, hcos]
  ring

private theorem neckScaleSmoothDeriv_zero (z : ℝ) : neckScaleSmoothDeriv z 0 = 0 := by
  simp [neckScaleSmoothDeriv]

private theorem neckScaleSmoothDeriv_two (z : ℝ) : neckScaleSmoothDeriv z 2 = 0 := by
  have hsin : Real.sin (Real.pi * 2) = 0 := by simpa [mul_comm] using Real.sin_two_pi
  rw [neckScaleSmoothDeriv, hsin]
  ring

private theorem hasDerivAt_neckScaleSmooth (z x : ℝ) :
    HasDerivAt (neckScaleSmooth z) (neckScaleSmoothDeriv z x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * t)) (-Real.sin (Real.pi * x) * Real.pi) x :=
    h1.cos
  have h3 :
      HasDerivAt (fun t : ℝ ↦ (2 - z) / 4 * Real.cos (Real.pi * t))
        ((2 - z) / 4 * (-Real.sin (Real.pi * x) * Real.pi)) x :=
    h2.const_mul ((2 - z) / 4)
  convert h3.const_add ((2 + z) / 4) using 2 <;>
    simp only [neckScaleSmooth, neckScaleSmoothDeriv]; ring

/-- Vertical neck scaling factor in $\phi_z((\widehat{x}, \widehat{y}))$: equal to
$\frac{2 + z}{4} + \frac{2 - z}{4} \cos(\pi \widehat{x})$ for $0 < \widehat{x} < 2$ and $1$
otherwise. -/
def neckScale (z x : ℝ) : ℝ :=
  if 0 < x ∧ x < 2 then (2 + z) / 4 + (2 - z) / 4 * Real.cos (Real.pi * x) else 1

/-- Applied definitional equality for `neckScale`. -/
theorem neckScale_apply (z x : ℝ) :
    neckScale z x =
      if 0 < x ∧ x < 2 then (2 + z) / 4 + (2 - z) / 4 * Real.cos (Real.pi * x) else 1 := by
  rw [neckScale.eq_def]

/-- Derivative of `neckScale z` with respect to $\widehat{x}$, equal to
$\pi \frac{z - 2}{4} \sin(\pi \widehat{x})$ on $(0, 2)$ and $0$ otherwise. -/
def neckScaleDeriv (z x : ℝ) : ℝ :=
  if 0 < x ∧ x < 2 then Real.pi * ((z - 2) / 4) * Real.sin (Real.pi * x) else 0

/-- Applied definitional equality for `neckScaleDeriv`. -/
theorem neckScaleDeriv_apply (z x : ℝ) :
    neckScaleDeriv z x =
      if 0 < x ∧ x < 2 then Real.pi * ((z - 2) / 4) * Real.sin (Real.pi * x) else 0 := by
  rw [neckScaleDeriv.eq_def]

private theorem neckScale_eq_smooth_of_mem_Icc {z x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    neckScale z x = neckScaleSmooth z x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx0'
  · simp [neckScale, neckScaleSmooth_zero]
  · rcases eq_or_lt_of_le hx2 with rfl | hx2'
    · simp [neckScale, neckScaleSmooth_two]
    · simp [neckScale, neckScaleSmooth, hx0', hx2']

/-- At the reference parameter $z = 2$, the neck scaling factor is identically $1$. -/
@[simp]
theorem neckScale_two (x : ℝ) : neckScale 2 x = 1 := by
  simp only [neckScale_apply]
  split_ifs <;> norm_num

/-- For any $z > 0$ and $\widehat{x} \in \mathbb{R}$, the vertical neck scale is strictly
positive. -/
theorem neckScale_pos {z : ℝ} (hz : 0 < z) (x : ℝ) : 0 < neckScale z x := by
  simp only [neckScale_apply]
  split_ifs with hx
  · set c := Real.cos (Real.pi * x)
    have hc1 : -1 ≤ c := Real.neg_one_le_cos (Real.pi * x)
    have hc2 : c ≤ 1 := Real.cos_le_one (Real.pi * x)
    have hrew : (2 + z) / 4 + (2 - z) / 4 * c = ((1 + c) * 2 + (1 - c) * z) / 4 := by ring
    rw [hrew]
    rcases eq_or_lt_of_le hc1 with hc1' | hc1'
    · rw [← hc1']; linarith
    · have hterm1 : 0 < (1 + c) * 2 := by linarith
      have hterm2 : 0 ≤ (1 - c) * z := mul_nonneg (by linarith) hz.le
      linarith
  · norm_num

/-- On the paper's parameter interval $z \in [1, 3]$, the neck scale is strictly positive. -/
theorem neckScale_pos_of_mem_Icc {z : ℝ} (hz : z ∈ Set.Icc (1 : ℝ) 3) (x : ℝ) :
    0 < neckScale z x :=
  neckScale_pos (by linarith [hz.1]) x

/-- Global differentiability of `neckScale z` on $\mathbb{R}$, including smooth $C^1$ gluing at
$\widehat{x} = 0$ and $\widehat{x} = 2$. -/
theorem hasDerivAt_neckScale (z x : ℝ) : HasDerivAt (neckScale z) (neckScaleDeriv z x) x := by
  by_cases hx0 : x < 0
  · have h0 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 x := hasDerivAt_const x (1 : ℝ)
    have heq : neckScale z =ᶠ[nhds x] fun _ : ℝ ↦ (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx0] with y hy
      simp [neckScale, not_lt.mpr hy.le]
    have hd : neckScaleDeriv z x = 0 := by simp [neckScaleDeriv, not_lt.mpr hx0.le]
    rw [hd]; exact h0.congr_of_eventuallyEq heq
  push Not at hx0
  rcases eq_or_lt_of_le hx0 with rfl | hx0'
  · have hleft : HasDerivWithinAt (neckScale z) 0 (Set.Iic (0 : ℝ)) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iic (0 : ℝ)) (1 : ℝ)).congr ?_ ?_
      · intro y hy; simp [neckScale, not_lt.mpr hy]
      · simp [neckScale]
    have hright0 : HasDerivWithinAt (neckScaleSmooth z) 0 (Set.Ici (0 : ℝ)) 0 := by
      simpa [neckScaleSmoothDeriv_zero] using (hasDerivAt_neckScaleSmooth z 0).hasDerivWithinAt
    have hright : HasDerivWithinAt (neckScale z) 0 (Set.Ici (0 : ℝ)) 0 := by
      refine hright0.congr_of_eventuallyEq ?_ (by simp [neckScale, neckScaleSmooth_zero])
      have hmem : Set.Iio (2 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ici (0 : ℝ)) :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
      filter_upwards [self_mem_nhdsWithin, hmem] with y hy0 hy2
      exact neckScale_eq_smooth_of_mem_Icc hy0 hy2.le
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    have hd : neckScaleDeriv z 0 = 0 := by simp [neckScaleDeriv]
    rw [hd]; exact hunion
  · by_cases hx2 : x < 2
    · have heq : neckScale z =ᶠ[nhds x] neckScaleSmooth z := by
        filter_upwards [Ioo_mem_nhds hx0' hx2] with y hy
        simp [neckScale, neckScaleSmooth, hy.1, hy.2]
      have hd : neckScaleDeriv z x = neckScaleSmoothDeriv z x := by
        simp [neckScaleDeriv, neckScaleSmoothDeriv, hx0', hx2]
      rw [hd]; exact (hasDerivAt_neckScaleSmooth z x).congr_of_eventuallyEq heq
    push Not at hx2
    rcases eq_or_lt_of_le hx2 with rfl | hx2'
    · have hleft0 : HasDerivWithinAt (neckScaleSmooth z) 0 (Set.Iic (2 : ℝ)) 2 := by
        simpa [neckScaleSmoothDeriv_two] using (hasDerivAt_neckScaleSmooth z 2).hasDerivWithinAt
      have hleft : HasDerivWithinAt (neckScale z) 0 (Set.Iic (2 : ℝ)) 2 := by
        refine hleft0.congr_of_eventuallyEq ?_ (by simp [neckScale, neckScaleSmooth_two])
        have hmem : Set.Ioi (0 : ℝ) ∈ nhdsWithin (2 : ℝ) (Set.Iic (2 : ℝ)) :=
          nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
        filter_upwards [hmem, self_mem_nhdsWithin] with y hy0 hy2
        exact neckScale_eq_smooth_of_mem_Icc hy0.le hy2
      have hright : HasDerivWithinAt (neckScale z) 0 (Set.Ici (2 : ℝ)) 2 := by
        refine (hasDerivWithinAt_const (2 : ℝ) (Set.Ici (2 : ℝ)) (1 : ℝ)).congr ?_ ?_
        · intro y hy
          have hnot : ¬(0 < y ∧ y < 2) := fun h ↦ not_lt.mpr hy h.2
          simp [neckScale, hnot]
        · simp [neckScale]
      have hunion := hleft.union hright
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      have hd : neckScaleDeriv z 2 = 0 := by simp [neckScaleDeriv]
      rw [hd]; exact hunion
    · have h0 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 x := hasDerivAt_const x (1 : ℝ)
      have heq : neckScale z =ᶠ[nhds x] fun _ : ℝ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hx2'] with y hy
        have hnot : ¬(0 < y ∧ y < 2) := fun h ↦ not_lt.mpr hy.le h.2
        simp [neckScale, hnot]
      have hd : neckScaleDeriv z x = 0 := by
        have hnot : ¬(0 < x ∧ x < 2) := fun h ↦ not_lt.mpr hx2'.le h.2
        simp [neckScaleDeriv, hnot]
      rw [hd]; exact h0.congr_of_eventuallyEq heq

/-- Global $C^1(\mathbb{R})$ regularity of `neckScale z`. -/
theorem contDiff_neckScale (z : ℝ) : ContDiff ℝ 1 (neckScale z) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_neckScale z x).differentiableAt, ?_⟩
  have hderiv : deriv (neckScale z) = neckScaleDeriv z :=
    funext fun x ↦ (hasDerivAt_neckScale z x).deriv
  rw [hderiv]
  have hsmooth_cont : Continuous (neckScaleSmoothDeriv z) := by
    unfold neckScaleSmoothDeriv
    exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hpiece :
      neckScaleDeriv z =
        fun x ↦ if x ≤ 0 then (0 : ℝ) else if x ≤ 2 then neckScaleSmoothDeriv z x else 0 := by
    ext x
    by_cases hx0 : x ≤ 0
    · have hnot : ¬(0 < x ∧ x < 2) := fun h ↦ not_lt.mpr hx0 h.1
      simp [neckScaleDeriv, hx0, hnot]
    · push Not at hx0
      by_cases hx2 : x ≤ 2
      · rcases eq_or_lt_of_le hx2 with rfl | hx2'
        · simp [neckScaleDeriv, neckScaleSmoothDeriv_two]
        · simp [neckScaleDeriv, neckScaleSmoothDeriv, hx0, hx2, hx2', not_le.mpr hx0]
      · have hnot : ¬(0 < x ∧ x < 2) := fun h ↦ not_lt.mpr (le_of_not_ge hx2) h.2
        simp [neckScaleDeriv, hx2, hnot, not_le.mpr hx0]
  rw [hpiece]
  refine continuous_const.if_le ?_ continuous_id continuous_const (fun x hx ↦ ?_)
  · refine hsmooth_cont.if_le continuous_const continuous_id continuous_const (fun x hx ↦ ?_)
    subst hx; exact neckScaleSmoothDeriv_two z
  · subst hx; simp [neckScaleSmoothDeriv_zero]

/-- Parametric geometric mapping $\phi_z : \mathbb{R}^2 \to \mathbb{R}^2$ sending
$(\widehat{x}, \widehat{y}) \mapsto (\widehat{x}, \mathrm{neckScale}(z, \widehat{x})\,\widehat{y})$.
-/
def neckMap (z : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, neckScale z p.1 * p.2)

/-- Applied definitional equality for `neckMap`. -/
theorem neckMap_apply (z : ℝ) (p : ℝ × ℝ) : neckMap z p = (p.1, neckScale z p.1 * p.2) := by
  rw [neckMap.eq_def]

/-- Explicit inverse mapping $\phi_z^{-1} : \mathbb{R}^2 \to \mathbb{R}^2$ for $z > 0$. -/
def neckMapInv (z : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, (neckScale z p.1)⁻¹ * p.2)

/-- Applied definitional equality for `neckMapInv`. -/
theorem neckMapInv_apply (z : ℝ) (p : ℝ × ℝ) :
    neckMapInv z p = (p.1, (neckScale z p.1)⁻¹ * p.2) := by
  rw [neckMapInv.eq_def]

/-- Deformed Helmholtz resonator domain $\Omega(z) = \phi_z(\Omega^\star)$. -/
def deformedDomain (z : ℝ) : Set (ℝ × ℝ) :=
  neckMap z '' refDomain

/-- At $z = 2$, the parametric mapping $\phi_2$ is the identity map. -/
@[simp]
theorem neckMap_two : neckMap 2 = id := by
  ext p <;> simp [neckMap]

/-- At $z = 2$, the deformed domain $\Omega(2)$ coincides with $\Omega^\star$. -/
@[simp]
theorem deformedDomain_two : deformedDomain 2 = refDomain := by
  rw [deformedDomain, neckMap_two, Set.image_id]

/-- Left inverse property $\phi_z^{-1}(\phi_z(p)) = p$ for $z > 0$. -/
theorem neckMapInv_neckMap {z : ℝ} (hz : 0 < z) (p : ℝ × ℝ) :
    neckMapInv z (neckMap z p) = p := by
  have hpos : neckScale z p.1 ≠ 0 := (neckScale_pos hz p.1).ne'
  ext
  · rfl
  · dsimp [neckMapInv, neckMap]
    exact inv_mul_cancel_left₀ hpos p.2

/-- Right inverse property $\phi_z(\phi_z^{-1}(p)) = p$ for $z > 0$. -/
theorem neckMap_neckMapInv {z : ℝ} (hz : 0 < z) (p : ℝ × ℝ) :
    neckMap z (neckMapInv z p) = p := by
  have hpos : neckScale z p.1 ≠ 0 := (neckScale_pos hz p.1).ne'
  ext
  · rfl
  · dsimp [neckMapInv, neckMap]
    exact mul_inv_cancel_left₀ hpos p.2

/-- For $z > 0$, $\phi_z$ restricts to a bijection between $\Omega^\star$ and $\Omega(z)$. -/
theorem bijOn_neckMap {z : ℝ} (hz : 0 < z) : Set.BijOn (neckMap z) refDomain (deformedDomain z) :=
  ⟨Set.mapsTo_image (neckMap z) refDomain,
   fun p _ q _ hpq ↦ by
     calc
       p = neckMapInv z (neckMap z p) := (neckMapInv_neckMap hz p).symm
       _ = neckMapInv z (neckMap z q) := congrArg (neckMapInv z) hpq
       _ = q := neckMapInv_neckMap hz q,
   Set.surjOn_image (neckMap z) refDomain⟩

/-- Global $C^1(\mathbb{R}^2)$ regularity of $\phi_z$. -/
theorem contDiff_neckMap (z : ℝ) : ContDiff ℝ 1 (neckMap z) :=
  contDiff_fst.prodMk (((contDiff_neckScale z).comp contDiff_fst).mul contDiff_snd)

/-- Global $C^1(\mathbb{R}^2)$ regularity of $\phi_z^{-1}$ for $z > 0$. -/
theorem contDiff_neckMapInv {z : ℝ} (hz : 0 < z) : ContDiff ℝ 1 (neckMapInv z) :=
  contDiff_fst.prodMk
    ((((contDiff_neckScale z).comp contDiff_fst).inv
      fun p ↦ (neckScale_pos hz p.1).ne').mul contDiff_snd)

/-- Global homeomorphism $\mathbb{R}^2 \simeq_t \mathbb{R}^2$ induced by $\phi_z$ for $z > 0$. -/
def neckHomeomorph {z : ℝ} (hz : 0 < z) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := neckMap z
  invFun := neckMapInv z
  left_inv := neckMapInv_neckMap hz
  right_inv := neckMap_neckMapInv hz
  continuous_toFun := (contDiff_neckMap z).continuous
  continuous_invFun := (contDiff_neckMapInv hz).continuous

@[simp]
theorem neckHomeomorph_apply {z : ℝ} (hz : 0 < z) (p : ℝ × ℝ) :
    neckHomeomorph hz p = neckMap z p := by
  rw [neckHomeomorph.eq_def]; rfl

@[simp]
theorem neckHomeomorph_symm_apply {z : ℝ} (hz : 0 < z) (p : ℝ × ℝ) :
    (neckHomeomorph hz).symm p = neckMapInv z p := by
  rw [neckHomeomorph.eq_def]; rfl

/-! ### Jacobian $J\phi_z$ and Inverse-Transpose Pullback Coefficients -/

/-- Jacobian matrix $J\phi_z((\widehat{x}, \widehat{y})) \in \mathbb{R}^{2 \times 2}$ from
Appendix A. -/
def neckJacobian (z : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => neckScaleDeriv z p.1 * p.2
    | 1, 1 => neckScale z p.1

/-- Explicit Fréchet derivative of $\phi_z$ at any point $p \in \mathbb{R}^2$. -/
theorem hasFDerivAt_neckMap (z : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (neckMap z)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((neckScaleDeriv z p.1 * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (neckScale z p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hns : HasFDerivAt (fun q : ℝ × ℝ ↦ neckScale z q.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (neckScaleDeriv z p.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    (hasDerivAt_neckScale z p.1).hasFDerivAt.comp p hfst
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have hmul : HasFDerivAt (fun q : ℝ × ℝ ↦ neckScale z q.1 * q.2)
      ((neckScaleDeriv z p.1 * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (neckScale z p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine (hns.mul hsnd).congr_fderiv ?_
    ext <;> simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_comm]
  have hfun : neckMap z = fun q : ℝ × ℝ ↦ (q.1, neckScale z q.1 * q.2) :=
    funext (neckMap_apply z)
  rw [hfun]
  exact hfst.prodMk hmul

/-- In the standard basis of $\mathbb{R}^2$, the matrix of `fderiv ℝ (neckMap z) p` equals
`neckJacobian z p`. -/
theorem toMatrix_fderiv_neckMap (z : ℝ) (p : ℝ × ℝ) :
    LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
        (fderiv ℝ (neckMap z) p).toLinearMap =
      neckJacobian z p := by
  have hf : fderiv ℝ (neckMap z) p =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((neckScaleDeriv z p.1 * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (neckScale z p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    (hasFDerivAt_neckMap z p).fderiv
  rw [hf]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix_apply, neckJacobian.eq_def, Module.Basis.finTwoProd]

/-- Pullback coefficient $a_1((\widehat{x}, \widehat{y}), z) = 1$. -/
def pullbackCoeffA1 (_z : ℝ) (_p : ℝ × ℝ) : ℝ :=
  1

/-- Pullback coefficient $a_2((\widehat{x}, \widehat{y}), z)$ from Appendix A. -/
def pullbackCoeffA2 (z : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 ∧ p.1 < 2 then
    (Real.pi * ((2 - z) / 4) * Real.sin (Real.pi * p.1) * p.2) /
      ((2 + z) / 4 + (2 - z) / 4 * Real.cos (Real.pi * p.1))
  else 0

/-- Pullback coefficient $a_3((\widehat{x}, \widehat{y}), z) = 0$. -/
def pullbackCoeffA3 (_z : ℝ) (_p : ℝ × ℝ) : ℝ :=
  0

/-- Pullback coefficient $a_4((\widehat{x}, \widehat{y}), z)$ from Appendix A. -/
def pullbackCoeffA4 (z : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 ∧ p.1 < 2 then
    ((2 + z) / 4 + (2 - z) / 4 * Real.cos (Real.pi * p.1))⁻¹
  else 1

/-- Inverse-transpose Jacobian matrix $\begin{bmatrix} a_1 & a_2 \\ a_3 & a_4 \end{bmatrix}$. -/
def pullbackCoeffMatrix (z : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => pullbackCoeffA1 z p
    | 0, 1 => pullbackCoeffA2 z p
    | 1, 0 => pullbackCoeffA3 z p
    | 1, 1 => pullbackCoeffA4 z p

private theorem pullbackCoeffA2_eq (z : ℝ) (p : ℝ × ℝ) :
    pullbackCoeffA2 z p = -(neckScaleDeriv z p.1 * p.2) / neckScale z p.1 := by
  simp only [pullbackCoeffA2, neckScaleDeriv_apply, neckScale_apply]
  split_ifs with hp
  · congr 1; ring
  · simp

private theorem pullbackCoeffA4_eq (z : ℝ) (p : ℝ × ℝ) :
    pullbackCoeffA4 z p = (neckScale z p.1)⁻¹ := by
  simp only [pullbackCoeffA4, neckScale_apply]
  split_ifs <;> simp

/-- For $z > 0$, `pullbackCoeffMatrix z p` is a left inverse to $(J\phi_z(p))^\top$. -/
theorem pullbackCoeffMatrix_mul_jacobianTranspose {z : ℝ} (hz : 0 < z) (p : ℝ × ℝ) :
    pullbackCoeffMatrix z p * (neckJacobian z p)ᵀ = 1 := by
  have hpos : neckScale z p.1 ≠ 0 := (neckScale_pos hz p.1).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, pullbackCoeffMatrix, neckJacobian,
      pullbackCoeffA1, pullbackCoeffA3, pullbackCoeffA2_eq, pullbackCoeffA4_eq] <;>
    field_simp; ring

/-- For $z > 0$, `pullbackCoeffMatrix z p` is a right inverse to $(J\phi_z(p))^\top$. -/
theorem jacobianTranspose_mul_pullbackCoeffMatrix {z : ℝ} (hz : 0 < z) (p : ℝ × ℝ) :
    (neckJacobian z p)ᵀ * pullbackCoeffMatrix z p = 1 := by
  have hpos : neckScale z p.1 ≠ 0 := (neckScale_pos hz p.1).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, pullbackCoeffMatrix, neckJacobian,
      pullbackCoeffA1, pullbackCoeffA3, pullbackCoeffA2_eq, pullbackCoeffA4_eq] <;>
    field_simp; ring

/-! ### Physical Helmholtz PDE, Literal Pullback Disproof, and Sharp Repaired Pullback -/

/-- First spatial partial derivative $\partial_x f(p)$ on $\mathbb{R}^2$. -/
def partialX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ f (x, p.2)) p.1

/-- Second spatial partial derivative $\partial_y f(p)$ on $\mathbb{R}^2$. -/
def partialY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y ↦ f (p.1, y)) p.2

/-- Physical Helmholtz operator $(-\partial_{xx} - \partial_{yy} - k^2)w$ in `\label{eq:pde}`. -/
def helmholtzOp (k : ℝ) (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -partialX (partialX w) p - partialY (partialY w) p - k ^ 2 * w p

/-- Physical Helmholtz boundary-value problem `\label{eq:pde}` on $\Omega(z)$: continuity on
$\Omega(z)$, interior Helmholtz equation with directional differentiability, homogeneous Neumann
condition on $\Gamma_{\mathrm{inlet}}(z) = \phi_z(\Gamma^\star)$, and homogeneous Dirichlet
condition on the sound-soft walls $\partial\Omega(z) \setminus \Gamma_{\mathrm{inlet}}(z)$. -/
def SatisfiesPhysicalHelmholtz (k z : ℝ) (w : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn w (deformedDomain z) ∧
    (∀ p ∈ interior (deformedDomain z),
      DifferentiableAt ℝ (fun x ↦ w (x, p.2)) p.1 ∧
      DifferentiableAt ℝ (fun y ↦ w (p.1, y)) p.2 ∧
      DifferentiableAt ℝ (fun x ↦ partialX w (x, p.2)) p.1 ∧
      DifferentiableAt ℝ (fun y ↦ partialY w (p.1, y)) p.2 ∧
      helmholtzOp k w p = 0) ∧
    (∀ p ∈ neckMap z '' refInlet,
      DifferentiableAt ℝ (fun x ↦ w (x, p.2)) p.1 ∧ -partialX w p = 0) ∧
    (∀ p ∈ frontier (deformedDomain z) \ (neckMap z '' refInlet), w p = 0)

/-- First directional derivative operator $a_1 \partial_{\widehat{x}} + a_2 \partial_{\widehat{x}}$
as literally printed in `\label{eq:pderef}`. -/
def literalRefDir1 (z : ℝ) (wHat : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  pullbackCoeffA1 z p * partialX wHat p + pullbackCoeffA2 z p * partialX wHat p

/-- Second directional derivative operator $a_3 \partial_{\widehat{x}} + a_4 \partial_{\widehat{x}}$
as literally printed in `\label{eq:pderef}` (with $\partial_{\widehat{x}}$ instead of
$\partial_{\widehat{y}}$). -/
def literalRefDir2 (z : ℝ) (wHat : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  pullbackCoeffA3 z p * partialX wHat p + pullbackCoeffA4 z p * partialX wHat p

/-- Literal pulled-back Helmholtz operator
$(-(a_1\partial_{\widehat{x}} + a_2\partial_{\widehat{x}})^2 +
(a_3\partial_{\widehat{x}} + a_4\partial_{\widehat{x}})^2 - k^2)\widehat{w}$
from `\label{eq:pderef}` (retaining both the $\partial_{\widehat{x}}$ typo and the $+$ sign
typo). -/
def literalRefHelmholtzOp (k z : ℝ) (wHat : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -literalRefDir1 z (literalRefDir1 z wHat) p + literalRefDir2 z (literalRefDir2 z wHat) p -
    k ^ 2 * wHat p

private theorem pullbackCoeffA2_two (p : ℝ × ℝ) : pullbackCoeffA2 2 p = 0 := by
  simp only [pullbackCoeffA2]
  split_ifs <;> ring

private theorem pullbackCoeffA4_two (p : ℝ × ℝ) : pullbackCoeffA4 2 p = 1 := by
  simp only [pullbackCoeffA4]
  split_ifs <;> norm_num

private theorem literalRefHelmholtzOp_at_two (k : ℝ) (wHat : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    literalRefHelmholtzOp k 2 wHat p = -k ^ 2 * wHat p := by
  have h1 : ∀ f : ℝ × ℝ → ℝ, literalRefDir1 2 f = partialX f := by
    intro f; ext q; simp [literalRefDir1, pullbackCoeffA1, pullbackCoeffA2_two]
  have h2 : ∀ f : ℝ × ℝ → ℝ, literalRefDir2 2 f = partialX f := by
    intro f; ext q; simp [literalRefDir2, pullbackCoeffA3, pullbackCoeffA4_two]
  rw [literalRefHelmholtzOp, h1, h1, h2, h2]
  ring

/-- **Disproof of literal `\label{eq:pderef}`**: at $z = 2 \in [1, 3]$ and $k = 10$, the plane
wave $w(x, y) = \cos(10(x + \frac{1}{4}))$ solves $(-\partial_{xx} - \partial_{yy} - 10^2)w = 0$
everywhere on $\mathbb{R}^2$ and $-\partial_x w = 0$ on $\Gamma_{\mathrm{inlet}}^\star$, yet the
literal operator of `\label{eq:pderef}` collapses to $-100\,\widehat{w}$, evaluating to
$-100 \cos(5/2) \neq 0$ at the interior point $(0, 0) \in \mathrm{int}(\Omega^\star)$, to $-100$ at
$(-\frac{1}{4}, 0) \in \Gamma_{\mathrm{inlet}}^\star$, and forcing every solution to vanish
identically. -/
theorem not_literalRefHelmholtzOp_equiv_at_two :
    let w : ℝ × ℝ → ℝ := fun p ↦ Real.cos (10 * (p.1 + 1 / 4))
    (2 : ℝ) ∈ Set.Icc (1 : ℝ) 3 ∧
      (∀ p : ℝ × ℝ, helmholtzOp 10 w p = 0) ∧
      (∀ p ∈ refInlet, -partialX w p = 0) ∧
      literalRefHelmholtzOp 10 2 (w ∘ neckMap 2) (0, 0) = -100 * Real.cos (5 / 2) ∧
      literalRefHelmholtzOp 10 2 (w ∘ neckMap 2) (0, 0) ≠ 0 ∧
      literalRefHelmholtzOp 10 2 (w ∘ neckMap 2) (-1 / 4, 0) = -100 ∧
      ∀ (wHat : ℝ × ℝ → ℝ) (p : ℝ × ℝ), literalRefHelmholtzOp 10 2 wHat p = 0 → wHat p = 0 := by
  intro w
  have hpx : ∀ p : ℝ × ℝ, partialX w p = -10 * Real.sin (10 * (p.1 + 1 / 4)) := by
    intro p
    have ha : HasDerivAt (fun x : ℝ ↦ 10 * (x + 1 / 4)) 10 p.1 := by
      simpa using ((hasDerivAt_id p.1).add_const (1 / 4 : ℝ)).const_mul (10 : ℝ)
    have hd :
        HasDerivAt (fun x : ℝ ↦ Real.cos (10 * (x + 1 / 4)))
          (-10 * Real.sin (10 * (p.1 + 1 / 4))) p.1 := by
      convert ha.cos using 1; ring
    exact hd.deriv
  have hpxx : ∀ p : ℝ × ℝ, partialX (partialX w) p = -100 * w p := by
    intro p
    have hfun : (fun x : ℝ ↦ partialX w (x, p.2)) = fun x : ℝ ↦ -10 * Real.sin (10 * (x + 1 / 4)) :=
      funext fun x ↦ hpx (x, p.2)
    have ha : HasDerivAt (fun x : ℝ ↦ 10 * (x + 1 / 4)) 10 p.1 := by
      simpa using ((hasDerivAt_id p.1).add_const (1 / 4 : ℝ)).const_mul (10 : ℝ)
    have hd :
        HasDerivAt (fun x : ℝ ↦ -10 * Real.sin (10 * (x + 1 / 4)))
          (-100 * Real.cos (10 * (p.1 + 1 / 4))) p.1 := by
      convert ha.sin.const_mul (-10 : ℝ) using 1; ring
    rw [partialX, hfun]; exact hd.deriv
  have hpy : ∀ p : ℝ × ℝ, partialY w p = 0 := fun p ↦
    (hasDerivAt_const p.2 (Real.cos (10 * (p.1 + 1 / 4)))).deriv
  have hpyy : ∀ p : ℝ × ℝ, partialY (partialY w) p = 0 := fun p ↦ by
    have hfun : (fun y : ℝ ↦ partialY w (p.1, y)) = fun _ : ℝ ↦ (0 : ℝ) :=
      funext fun y ↦ hpy (p.1, y)
    rw [partialY, hfun]; exact (hasDerivAt_const p.2 (0 : ℝ)).deriv
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; simp only [helmholtzOp, hpxx, hpyy]; ring
  · intro p hp
    have hx : p.1 = -1 / 4 := Set.mem_singleton_iff.mp hp.1
    rw [hpx, hx]; norm_num
  · rw [literalRefHelmholtzOp_at_two]
    simp only [Function.comp_apply, neckMap_two, id_eq, w]; norm_num
  · rw [literalRefHelmholtzOp_at_two]
    have hcos_neg : Real.cos (5 / 2) < 0 := by
      refine Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_
      · linarith [Real.pi_lt_four]
      · linarith [Real.pi_gt_three]
    have hw0 : w (neckMap 2 (0, 0)) = Real.cos (5 / 2) := by
      simp only [neckMap_two, id_eq, w]; norm_num
    simp only [Function.comp_apply, hw0]; nlinarith
  · rw [literalRefHelmholtzOp_at_two]
    have hw_in : w (neckMap 2 (-1 / 4, 0)) = 1 := by
      simp only [neckMap_two, id_eq, w]; norm_num
    simp only [Function.comp_apply, hw_in]; norm_num
  · intro wHat p h0; rw [literalRefHelmholtzOp_at_two] at h0; linarith

/-- Repaired first directional derivative operator
$a_1 \partial_{\widehat{x}} + a_2 \partial_{\widehat{y}}$ corresponding to row 1 of
$(J\phi_z)^{-\top} \nabla_{\widehat{x}, \widehat{y}}$. -/
def repairedRefDir1 (z : ℝ) (wHat : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  pullbackCoeffA1 z p * partialX wHat p + pullbackCoeffA2 z p * partialY wHat p

/-- Repaired second directional derivative operator
$a_3 \partial_{\widehat{x}} + a_4 \partial_{\widehat{y}}$ corresponding to row 2 of
$(J\phi_z)^{-\top} \nabla_{\widehat{x}, \widehat{y}}$. -/
def repairedRefDir2 (z : ℝ) (wHat : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  pullbackCoeffA3 z p * partialX wHat p + pullbackCoeffA4 z p * partialY wHat p

/-- Sharp repaired pulled-back Helmholtz operator on $\Omega^\star$:
$-(a_1\partial_{\widehat{x}} + a_2\partial_{\widehat{y}})^2 \widehat{w}
-(a_3\partial_{\widehat{x}} + a_4\partial_{\widehat{y}})^2 \widehat{w} - k^2 \widehat{w}$. -/
def repairedRefHelmholtzOp (k z : ℝ) (wHat : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -repairedRefDir1 z (repairedRefDir1 z wHat) p - repairedRefDir2 z (repairedRefDir2 z wHat) p -
    k ^ 2 * wHat p

/-- Sharp repaired pulled-back boundary-value problem on the reference domain $\Omega^\star$,
including $C^0$ regularity on $\Omega^\star$, directional differentiability of all first- and
second-order operators in the interior and along the inlet, and sound-soft Dirichlet boundary
conditions on $\partial\Omega^\star \setminus \Gamma_{\mathrm{inlet}}^\star$. -/
def SatisfiesRepairedRefHelmholtz (k z : ℝ) (wHat : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn wHat refDomain ∧
    (∀ p ∈ interior refDomain,
      DifferentiableAt ℝ (fun x ↦ wHat (x, p.2)) p.1 ∧
      DifferentiableAt ℝ (fun y ↦ wHat (p.1, y)) p.2 ∧
      DifferentiableAt ℝ (fun x ↦ repairedRefDir1 z wHat (x, p.2)) p.1 ∧
      DifferentiableAt ℝ (fun y ↦ repairedRefDir1 z wHat (p.1, y)) p.2 ∧
      DifferentiableAt ℝ (fun x ↦ repairedRefDir2 z wHat (x, p.2)) p.1 ∧
      DifferentiableAt ℝ (fun y ↦ repairedRefDir2 z wHat (p.1, y)) p.2 ∧
      repairedRefHelmholtzOp k z wHat p = 0) ∧
    (∀ p ∈ refInlet,
      DifferentiableAt ℝ (fun x ↦ wHat (x, p.2)) p.1 ∧ -partialX wHat p = 0) ∧
    (∀ p ∈ frontier refDomain \ refInlet, wHat p = 0)

private theorem partialX_eq_fderiv {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w) (q : ℝ × ℝ) :
    partialX w q = fderiv ℝ w q (1, 0) := by
  have hfw : HasFDerivAt w (fderiv ℝ w q) q := (hw.differentiable (by decide) q).hasFDerivAt
  have hline : HasDerivAt (fun x : ℝ ↦ (x, q.2)) (1, 0) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  exact (hfw.comp_hasDerivAt q.1 hline).deriv

private theorem partialY_eq_fderiv {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w) (q : ℝ × ℝ) :
    partialY w q = fderiv ℝ w q (0, 1) := by
  have hfw : HasFDerivAt w (fderiv ℝ w q) q := (hw.differentiable (by decide) q).hasFDerivAt
  have hline : HasDerivAt (fun y : ℝ ↦ (q.1, y)) (0, 1) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  exact (hfw.comp_hasDerivAt q.2 hline).deriv

private theorem partialX_comp_neckMap (z : ℝ) {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w) (p : ℝ × ℝ) :
    partialX (w ∘ neckMap z) p =
      partialX w (neckMap z p) + neckScaleDeriv z p.1 * p.2 * partialY w (neckMap z p) := by
  set q := neckMap z p
  have hfw : HasFDerivAt w (fderiv ℝ w q) q := (hw.differentiable (by decide) q).hasFDerivAt
  have hcurve :
      HasDerivAt (fun x : ℝ ↦ neckMap z (x, p.2)) (1, neckScaleDeriv z p.1 * p.2) p.1 := by
    simpa [neckMap.eq_def] using
      HasDerivAt.prodMk (hasDerivAt_id p.1) ((hasDerivAt_neckScale z p.1).mul_const p.2)
  have hderiv :
      partialX (w ∘ neckMap z) p = fderiv ℝ w q (1, neckScaleDeriv z p.1 * p.2) := by
    rw [partialX.eq_def]
    exact (hfw.comp_hasDerivAt p.1 hcurve).deriv
  have hvec :
      (1, neckScaleDeriv z p.1 * p.2) =
        ((1, 0) : ℝ × ℝ) + (neckScaleDeriv z p.1 * p.2) • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [hderiv, hvec, map_add, map_smul, smul_eq_mul, partialX_eq_fderiv hw q,
    partialY_eq_fderiv hw q]

private theorem partialY_comp_neckMap (z : ℝ) {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w) (p : ℝ × ℝ) :
    partialY (w ∘ neckMap z) p = neckScale z p.1 * partialY w (neckMap z p) := by
  set q := neckMap z p
  have hfw : HasFDerivAt w (fderiv ℝ w q) q := (hw.differentiable (by decide) q).hasFDerivAt
  have hcurve : HasDerivAt (fun y : ℝ ↦ neckMap z (p.1, y)) (0, neckScale z p.1) p.2 := by
    simpa [neckMap.eq_def] using
      HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) ((hasDerivAt_id p.2).const_mul (neckScale z p.1))
  have hderiv : partialY (w ∘ neckMap z) p = fderiv ℝ w q (0, neckScale z p.1) := by
    rw [partialY.eq_def]
    exact (hfw.comp_hasDerivAt p.2 hcurve).deriv
  have hvec : ((0, neckScale z p.1) : ℝ × ℝ) = neckScale z p.1 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [hderiv, hvec, map_smul, smul_eq_mul, partialY_eq_fderiv hw q]

private theorem contDiff_partialX {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 2 w) :
    ContDiff ℝ 1 (partialX w) := by
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have heq : partialX w = fun q ↦ fderiv ℝ w q (1, 0) := funext (partialX_eq_fderiv hw1)
  rw [heq]
  have h2 : ContDiff ℝ (1 + 1) w := hw
  exact (contDiff_succ_iff_fderiv_apply.mp h2).2.2 (1, 0)

private theorem contDiff_partialY {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 2 w) :
    ContDiff ℝ 1 (partialY w) := by
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have heq : partialY w = fun q ↦ fderiv ℝ w q (0, 1) := funext (partialY_eq_fderiv hw1)
  rw [heq]
  have h2 : ContDiff ℝ (1 + 1) w := hw
  exact (contDiff_succ_iff_fderiv_apply.mp h2).2.2 (0, 1)

private theorem differentiableAt_partialX_slice {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (p : ℝ × ℝ) : DifferentiableAt ℝ (fun x ↦ f (x, p.2)) p.1 :=
  ((hf.differentiable (by decide) p).comp p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).differentiableAt)

private theorem differentiableAt_partialY_slice {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (p : ℝ × ℝ) : DifferentiableAt ℝ (fun y ↦ f (p.1, y)) p.2 :=
  ((hf.differentiable (by decide) p).comp p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).differentiableAt)

/-- First-order chain rule:
$(a_1 \partial_{\widehat{x}} + a_2 \partial_{\widehat{y}})(w \circ \phi_z)
= (\partial_x w) \circ \phi_z$ for all $z > 0$ and $w \in C^1(\mathbb{R}^2)$. -/
theorem repairedRefDir1_comp_neckMap {z : ℝ} (hz : 0 < z) {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (p : ℝ × ℝ) :
    repairedRefDir1 z (w ∘ neckMap z) p = partialX w (neckMap z p) := by
  have hpos : neckScale z p.1 ≠ 0 := (neckScale_pos hz p.1).ne'
  simp only [repairedRefDir1.eq_def, pullbackCoeffA1.eq_def, pullbackCoeffA2_eq,
    partialX_comp_neckMap z hw p, partialY_comp_neckMap z hw p]
  field_simp; ring

/-- First-order chain rule:
$(a_3 \partial_{\widehat{x}} + a_4 \partial_{\widehat{y}})(w \circ \phi_z)
= (\partial_y w) \circ \phi_z$ for all $z > 0$ and $w \in C^1(\mathbb{R}^2)$. -/
theorem repairedRefDir2_comp_neckMap {z : ℝ} (hz : 0 < z) {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (p : ℝ × ℝ) :
    repairedRefDir2 z (w ∘ neckMap z) p = partialY w (neckMap z p) := by
  have hpos : neckScale z p.1 ≠ 0 := (neckScale_pos hz p.1).ne'
  simp only [repairedRefDir2.eq_def, pullbackCoeffA3.eq_def, pullbackCoeffA4_eq,
    partialX_comp_neckMap z hw p, partialY_comp_neckMap z hw p]
  field_simp; ring

/-- Second-order chain rule: the sharp repaired pulled-back Helmholtz operator on $\Omega^\star$
intertwines $\phi_z$ with the physical Helmholtz operator on $\Omega(z)$ for all $z > 0$ and
$w \in C^2(\mathbb{R}^2)$. -/
theorem repairedRefHelmholtzOp_comp_neckMap (k : ℝ) {z : ℝ} (hz : 0 < z) {w : ℝ × ℝ → ℝ}
    (hw : ContDiff ℝ 2 w) (p : ℝ × ℝ) :
    repairedRefHelmholtzOp k z (w ∘ neckMap z) p = helmholtzOp k w (neckMap z p) := by
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hd1 : repairedRefDir1 z (w ∘ neckMap z) = partialX w ∘ neckMap z :=
    funext (repairedRefDir1_comp_neckMap hz hw1)
  have hd2 : repairedRefDir2 z (w ∘ neckMap z) = partialY w ∘ neckMap z :=
    funext (repairedRefDir2_comp_neckMap hz hw1)
  simp only [repairedRefHelmholtzOp.eq_def, helmholtzOp.eq_def, hd1, hd2,
    repairedRefDir1_comp_neckMap hz (contDiff_partialX hw) p,
    repairedRefDir2_comp_neckMap hz (contDiff_partialY hw) p, Function.comp_apply]

/-- For $\widehat{x} < 0$ (in particular along the inlet $\Gamma_{\mathrm{inlet}}^\star$ where
$\widehat{x} = -\frac{1}{4}$), the normal derivative transforms identically:
$-\partial_{\widehat{x}}(w \circ \phi_z) = -(\partial_x w) \circ \phi_z$. -/
theorem partialX_comp_neckMap_of_lt_zero (z : ℝ) {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    {p : ℝ × ℝ} (hp : p.1 < 0) :
    -partialX (w ∘ neckMap z) p = -partialX w (neckMap z p) := by
  have hd0 : neckScaleDeriv z p.1 = 0 := by
    rw [neckScaleDeriv_apply]; simp [not_lt.mpr hp.le]
  rw [partialX_comp_neckMap z hw p, hd0]; ring

/-- Complete equivalence between the sharp repaired pulled-back boundary-value problem on
$\Omega^\star$ for $\widehat{w} = w \circ \phi_z$ and the physical Helmholtz problem on
$\Omega(z)$ for $w \in C^2(\mathbb{R}^2)$ and $z > 0$. -/
theorem satisfiesRepairedRefHelmholtz_comp_neckMap_iff (k : ℝ) {z : ℝ} (hz : 0 < z)
    {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 2 w) :
    SatisfiesRepairedRefHelmholtz k z (w ∘ neckMap z) ↔ SatisfiesPhysicalHelmholtz k z w := by
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hcw : Continuous w := hw.continuous
  have hcwHat : Continuous (w ∘ neckMap z) := hcw.comp (contDiff_neckMap z).continuous
  have hpx_c1 : ContDiff ℝ 1 (partialX w) := contDiff_partialX hw
  have hpy_c1 : ContDiff ℝ 1 (partialY w) := contDiff_partialY hw
  have hdir1_c1 : ContDiff ℝ 1 (repairedRefDir1 z (w ∘ neckMap z)) := by
    have heq : repairedRefDir1 z (w ∘ neckMap z) = partialX w ∘ neckMap z :=
      funext (repairedRefDir1_comp_neckMap hz hw1)
    rw [heq]; exact hpx_c1.comp (contDiff_neckMap z)
  have hdir2_c1 : ContDiff ℝ 1 (repairedRefDir2 z (w ∘ neckMap z)) := by
    have heq : repairedRefDir2 z (w ∘ neckMap z) = partialY w ∘ neckMap z :=
      funext (repairedRefDir2_comp_neckMap hz hw1)
    rw [heq]; exact hpy_c1.comp (contDiff_neckMap z)
  have hwHat_c1 : ContDiff ℝ 1 (w ∘ neckMap z) := hw1.comp (contDiff_neckMap z)
  let h := neckHomeomorph hz
  have hint_img : neckMap z '' interior refDomain = interior (deformedDomain z) :=
    h.image_interior refDomain
  have hbnd_img :
      neckMap z '' (frontier refDomain \ refInlet) =
        frontier (deformedDomain z) \ (neckMap z '' refInlet) := by
    have hh : (h : ℝ × ℝ → ℝ × ℝ) = neckMap z := funext (neckHomeomorph_apply hz)
    rw [deformedDomain.eq_def, ← hh, ← h.image_frontier refDomain,
      Set.image_sdiff h.injective]
  refine ⟨fun ⟨_, hint, hin, hbnd⟩ ↦ ⟨hcw.continuousOn, ?_, ?_, ?_⟩,
      fun ⟨_, hint, hin, hbnd⟩ ↦ ⟨hcwHat.continuousOn, ?_, ?_, ?_⟩⟩
  · intro q hq
    rw [← hint_img] at hq
    rcases hq with ⟨p, hp, rfl⟩
    refine ⟨differentiableAt_partialX_slice hw1 _, differentiableAt_partialY_slice hw1 _,
      differentiableAt_partialX_slice hpx_c1 _, differentiableAt_partialY_slice hpy_c1 _, ?_⟩
    rw [← repairedRefHelmholtzOp_comp_neckMap k hz hw p]
    exact (hint p hp).2.2.2.2.2.2
  · intro q hq
    rcases hq with ⟨p, hp, rfl⟩
    have hp1 : p.1 < 0 := by
      have hx : p.1 = -1 / 4 := Set.mem_singleton_iff.mp hp.1; linarith
    refine ⟨differentiableAt_partialX_slice hw1 _, ?_⟩
    rw [← partialX_comp_neckMap_of_lt_zero z hw1 hp1]
    exact (hin p hp).2
  · intro q hq
    rw [← hbnd_img] at hq
    rcases hq with ⟨p, hp, rfl⟩
    exact hbnd p hp
  · intro p hp
    refine ⟨differentiableAt_partialX_slice hwHat_c1 p,
      differentiableAt_partialY_slice hwHat_c1 p,
      differentiableAt_partialX_slice hdir1_c1 p,
      differentiableAt_partialY_slice hdir1_c1 p,
      differentiableAt_partialX_slice hdir2_c1 p,
      differentiableAt_partialY_slice hdir2_c1 p, ?_⟩
    rw [repairedRefHelmholtzOp_comp_neckMap k hz hw p]
    exact (hint _ (hint_img ▸ Set.mem_image_of_mem (neckMap z) hp)).2.2.2.2
  · intro p hp
    have hp1 : p.1 < 0 := by
      have hx : p.1 = -1 / 4 := Set.mem_singleton_iff.mp hp.1; linarith
    refine ⟨differentiableAt_partialX_slice hwHat_c1 p, ?_⟩
    rw [partialX_comp_neckMap_of_lt_zero z hw1 hp1]
    exact (hin (neckMap z p) (Set.mem_image_of_mem (neckMap z) hp)).2
  · intro p hp
    exact hbnd _ (hbnd_img ▸ Set.mem_image_of_mem (neckMap z) hp)

end HelmholtzResonator

end Papers.arxiv_2209_13205
