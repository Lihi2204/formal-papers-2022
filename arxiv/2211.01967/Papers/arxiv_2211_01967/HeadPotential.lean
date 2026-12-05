module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viviana Giunzioni, John E. Ortiz G., Adrien
   Merlini, Simon B. Adrian, Francesco P. Andriulli, "On a Calder\'on preconditioner for the
   symmetric formulation of the electroencephalography forward problem without barycentric
   refinements", arXiv:2211.01967 (v1), https://arxiv.org/abs/2211.01967, DOI:
   https://doi.org/10.1016/j.jcp.2023.112374. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution

/-!
# Nested Multi-Compartment Head Geometry and 3D EEG Potential Theory

This module formalizes Sections 2.1–2.2 and 5.1 of Giunzioni, Ortiz G., Merlini, Adrian, and
Andriulli (`arXiv:2211.01967v1`): nested $N$-compartment head geometry in $\mathbb{R}^3$,
concentric spherical shells and the canonical three-sphere model, piecewise isotropic conductivity
and the EEG Poisson transmission problem, the 3D Laplace Green's function and Newtonian volume
and harmonic auxiliary potentials $u_{\Omega_i}$, plus counterexamples to the unconvolved
volume-potential formula.

## Main declarations

* `NestedHeadGeometry`, `NestedHeadGeometry.exterior`, `NestedHeadGeometry.extendedCompartment`,
  `NestedHeadGeometry.interface`, `NestedHeadGeometry.nonempty_interface`,
  `NestedHeadGeometry.pairwise_disjoint_interface`, `NestedHeadGeometry.isCompact_interface`.
* `concentricSphericalHead`, `interface_concentricSphericalHead`, `canonicalThreeSphereRadii`,
  `canonicalThreeSphereConductivities`, `canonicalThreeSphereHead`.
* `piecewiseConductivity`, `HasInterfaceJumpAt`, `interfaceJump`, `IsEEGTransmissionSolution`,
  `hasInterfaceJumpAt_outer_flux_zero_iff`,
  `exists_nontrivial_isEEGTransmissionSolution_canonicalThreeSphereHead`.
* `laplaceGreen3D`, `normalDerivLaplaceGreen3D`, `normalDerivLaplaceGreen3D_sphere`,
  `newtonianPotential3D`, `laplacian_newtonianPotential3D`, `compartmentSource`,
  `compartmentPotential`, `harmonicAuxPotential`,
  `harmonicOnNhd_harmonicAuxPotential_compartment`,
  `harmonicOnNhd_harmonicAuxPotential_compl_closure`.
* `unconvolvedVolumePotential`, `not_integrable_unconvolvedVolumePotential_univ`,
  `exists_not_integrable_unconvolvedVolumePotential_univ`,
  `not_laplacian_unconvolvedVolumePotential_threeSphere`.

## Source correspondence

* Section 2.1–2.2 (`\label{sec:background}`, lines 188–270): `NestedHeadGeometry`,
  `concentricSphericalHead`, `piecewiseConductivity`, `IsEEGTransmissionSolution`,
  `laplaceGreen3D`, `normalDerivLaplaceGreen3D`, `newtonianPotential3D`, `compartmentPotential`,
  `harmonicAuxPotential`, `unconvolvedVolumePotential`.
* Section 5.1 (`\label{sec:results_sphere}`, lines 1067–1071): `canonicalThreeSphereRadii`,
  `canonicalThreeSphereConductivities`, `canonicalThreeSphereHead`,
  `exists_nontrivial_isEEGTransmissionSolution_canonicalThreeSphereHead`.

## Formalization Notes

* Section 2.2 (`jcomp-template.tex:244,247`, `arXiv:2211.01967v1`) evaluates the source at
  $\bm{r}$ rather than $\bm{r}'$ inside the $\mathrm{d}\bm{r}'$ integral; `newtonianPotential3D`
  and `compartmentPotential` evaluate at $\bm{r}'$ (`laplacian_newtonianPotential3D`), while
  `not_integrable_unconvolvedVolumePotential_univ` /
  `not_laplacian_unconvolvedVolumePotential_threeSphere` formally refute the unconvolved formula.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_01967

open Bundle ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open Topology
open scoped ContDiff Convolution RealInnerProductSpace

/-! ### Section 2.1–2.2: Nested Multi-Compartment Head Geometry -/

/-- A nested $N$-compartment head geometry in $\mathbb{R}^3$: an open head domain
$\Omega \subset \mathbb{R}^3$ partitioned up to closure into $N$ pairwise-disjoint open biological
tissue compartments $\Omega_1, \dots, \Omega_N \subseteq \Omega$ satisfying
$\overline{\Omega} = \bigcup_{i=1}^N \overline{\Omega}_i$. -/
@[ext]
structure NestedHeadGeometry (N : ℕ) where
  /-- The $N$ open tissue compartments $\Omega_i \subset \mathbb{R}^3$. -/
  compartment : Fin N → Set (EuclideanSpace ℝ (Fin 3))
  /-- The open head domain $\Omega \subset \mathbb{R}^3$. -/
  headDomain : Set (EuclideanSpace ℝ (Fin 3))
  /-- At least one interior compartment ($N \ge 1$). -/
  nonempty_N : 0 < N
  /-- Each compartment $\Omega_i$ is open in $\mathbb{R}^3$. -/
  isOpen_compartment : ∀ i, IsOpen (compartment i)
  /-- The head domain $\Omega$ is open in $\mathbb{R}^3$. -/
  isOpen_headDomain : IsOpen headDomain
  /-- The head domain $\Omega$ is bounded in $\mathbb{R}^3$. -/
  isBounded_headDomain : Bornology.IsBounded headDomain
  /-- Every compartment $\Omega_i$ is nonempty. -/
  nonempty_compartment : ∀ i : Fin N, (compartment i).Nonempty
  /-- Distinct compartments $\Omega_i$ and $\Omega_j$ ($i \ne j$) are disjoint. -/
  pairwise_disjoint_compartment : Pairwise fun i j ↦ Disjoint (compartment i) (compartment j)
  /-- Non-adjacent compartments $\Omega_i$ and $\Omega_j$ ($i + 1 < j$) have disjoint closures. -/
  nonadjacent_closure_disjoint : ∀ i j : Fin N, i.1 + 1 < j.1 →
    Disjoint (closure (compartment i)) (closure (compartment j))
  /-- Every compartment $\Omega_i$ is contained in the head domain $\Omega$. -/
  compartment_subset_headDomain : ∀ i, compartment i ⊆ headDomain
  /-- Any interior compartment $\Omega_i$ ($i + 1 < N$) has closure disjoint from the closure
  of the exterior $\Omega_{N+1}$. -/
  closure_compartment_disjoint_exterior_of_lt : ∀ i : Fin N, i.1 + 1 < N →
    Disjoint (closure (compartment i)) (closure (closure headDomain)ᶜ)
  /-- The closure of the head domain equals the union of the closures of the compartments. -/
  closure_headDomain : closure headDomain = ⋃ i, closure (compartment i)
  /-- Adjacent closed compartments (or $\overline{\Omega}_N$ and $\overline{\Omega}_{N+1}$)
  meet at a nonempty interface $\Gamma_i$. -/
  nonempty_adjacent_boundary : ∀ i : Fin N,
    (closure (compartment i) ∩
      closure (if h : i.1 + 1 < N then
        compartment ⟨i.1 + 1, h⟩ else (closure headDomain)ᶜ)).Nonempty

namespace NestedHeadGeometry

variable {N : ℕ} (G : NestedHeadGeometry N)

/-- The exterior region $\Omega_{N+1} := \mathbb{R}^3 \setminus \overline{\Omega}$ outside the
closed head volume. -/
def exterior : Set (EuclideanSpace ℝ (Fin 3)) := (closure G.headDomain)ᶜ

theorem exterior_def : G.exterior = (closure G.headDomain)ᶜ := by rfl

@[simp, grind =]
theorem mem_exterior_iff {r : EuclideanSpace ℝ (Fin 3)} :
    r ∈ G.exterior ↔ r ∉ closure G.headDomain := by rw [exterior_def, mem_compl_iff]

/-- The exterior region $\Omega_{N+1}$ is open in $\mathbb{R}^3$. -/
theorem isOpen_exterior : IsOpen G.exterior := by
  rw [exterior_def]; exact isClosed_closure.isOpen_compl

/-- The head domain $\Omega$ and its exterior $\Omega_{N+1}$ are disjoint. -/
theorem disjoint_headDomain_exterior : Disjoint G.headDomain G.exterior := by
  rw [exterior_def]; exact disjoint_compl_right.mono_left subset_closure

/-- Every tissue compartment $\Omega_i$ is disjoint from the exterior $\Omega_{N+1}$. -/
theorem disjoint_compartment_exterior (i : Fin N) : Disjoint (G.compartment i) G.exterior :=
  G.disjoint_headDomain_exterior.mono_left (G.compartment_subset_headDomain i)

/-- The $(N + 1)$-indexed family of extended compartments $(\Omega_1, \dots, \Omega_N,
\Omega_{N+1})$ obtained by appending `G.exterior` to `G.compartment`. -/
def extendedCompartment : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin 3)) :=
  Fin.snoc G.compartment G.exterior

theorem extendedCompartment_def :
    G.extendedCompartment = Fin.snoc G.compartment G.exterior := by rfl

@[simp, grind =]
theorem extendedCompartment_castSucc (i : Fin N) :
    G.extendedCompartment i.castSucc = G.compartment i := by
  rw [extendedCompartment_def, Fin.snoc_castSucc]

@[simp, grind =]
theorem extendedCompartment_last : G.extendedCompartment (Fin.last N) = G.exterior := by
  rw [extendedCompartment_def, Fin.snoc_last]

/-- Case characterization of the successor extended compartment `G.extendedCompartment i.succ`. -/
theorem extendedCompartment_succ_eq_ite (i : Fin N) :
    G.extendedCompartment i.succ =
      if h : i.1 + 1 < N then G.compartment ⟨i.1 + 1, h⟩ else G.exterior := by
  split_ifs with h
  · rw [show i.succ = (⟨i.1 + 1, h⟩ : Fin N).castSucc from Fin.ext rfl,
      G.extendedCompartment_castSucc]
  · rw [show i.succ = Fin.last N from Fin.ext (by simp; omega), G.extendedCompartment_last]

/-- Every extended compartment $\Omega_i$ ($1 \le i \le N + 1$) is open in $\mathbb{R}^3$. -/
theorem isOpen_extendedCompartment (i : Fin (N + 1)) : IsOpen (G.extendedCompartment i) :=
  Fin.lastCases (by simpa using G.isOpen_exterior) (fun j ↦ by simpa using G.isOpen_compartment j) i

/-- The extended compartments $\Omega_1, \dots, \Omega_{N+1}$ are pairwise disjoint. -/
theorem pairwise_disjoint_extendedCompartment :
    Pairwise fun i j ↦ Disjoint (G.extendedCompartment i) (G.extendedCompartment j) := by
  intro i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> intro hij
  · exact (hij rfl).elim
  · simpa using (G.disjoint_compartment_exterior j').symm
  · simpa using G.disjoint_compartment_exterior i'
  · simpa using G.pairwise_disjoint_compartment fun h ↦ hij (congrArg Fin.castSucc h)

/-- The $i$-th interface $\Gamma_i := \overline{\Omega}_i \cap \overline{\Omega}_{i+1}$ between
compartment $\Omega_i$ and the next extended compartment $\Omega_{i+1}$. -/
def interface (i : Fin N) : Set (EuclideanSpace ℝ (Fin 3)) :=
  closure (G.compartment i) ∩ closure (G.extendedCompartment i.succ)

theorem interface_def (i : Fin N) :
    G.interface i = closure (G.compartment i) ∩ closure (G.extendedCompartment i.succ) := by rfl

@[simp, grind =]
theorem mem_interface_iff {i : Fin N} {r : EuclideanSpace ℝ (Fin 3)} :
    r ∈ G.interface i ↔
      r ∈ closure (G.compartment i) ∧ r ∈ closure (G.extendedCompartment i.succ) := by
  rw [interface_def, mem_inter_iff]

/-- Every interface $\Gamma_i$ is a closed subset of $\mathbb{R}^3$. -/
theorem isClosed_interface (i : Fin N) : IsClosed (G.interface i) := by
  rw [interface_def]; exact isClosed_closure.inter isClosed_closure

/-- Every interface $\Gamma_i$ is compact in $\mathbb{R}^3$. -/
theorem isCompact_interface (i : Fin N) : IsCompact (G.interface i) :=
  G.isBounded_headDomain.isCompact_closure.of_isClosed_subset (G.isClosed_interface i)
    (inter_subset_left.trans (closure_mono (G.compartment_subset_headDomain i)))

/-- Every interface $\Gamma_i$ is nonempty. -/
theorem nonempty_interface (i : Fin N) : (G.interface i).Nonempty := by
  simpa only [interface_def, extendedCompartment_succ_eq_ite, exterior_def] using
    G.nonempty_adjacent_boundary i

private lemma disjoint_interface_of_lt {i j : Fin N} (hij : i < j) :
    Disjoint (G.interface i) (G.interface j) := by
  rw [Set.disjoint_left]; intro r hri hrj; rw [mem_interface_iff] at hri hrj
  by_cases hgap : i.1 + 1 < j.1
  · exact Set.disjoint_left.mp (G.nonadjacent_closure_disjoint i j hgap) hri.1 hrj.1
  · have hjeq : j.1 = i.1 + 1 := by have : i.1 < j.1 := hij; omega
    by_cases hj : j.1 + 1 < N
    · rw [G.extendedCompartment_succ_eq_ite, dite_eq_left hj] at hrj
      exact Set.disjoint_left.mp
        (G.nonadjacent_closure_disjoint i ⟨j.1 + 1, hj⟩ (by dsimp; omega)) hri.1 hrj.2
    · rw [G.extendedCompartment_succ_eq_ite, dite_eq_right hj, exterior_def] at hrj
      exact Set.disjoint_left.mp
        (G.closure_compartment_disjoint_exterior_of_lt i (by omega)) hri.1 hrj.2

/-- Distinct interfaces $\Gamma_i$ and $\Gamma_j$ ($i \ne j$) are disjoint. -/
theorem pairwise_disjoint_interface :
    Pairwise fun i j ↦ Disjoint (G.interface i) (G.interface j) := fun _ _ hij ↦
  (lt_or_gt_of_ne hij).elim G.disjoint_interface_of_lt fun h ↦ (G.disjoint_interface_of_lt h).symm

/-- Every interface $\Gamma_i$ is disjoint from every open extended compartment $\Omega_j$
($1 \le j \le N + 1$). -/
theorem disjoint_interface_extendedCompartment (i : Fin N) (j : Fin (N + 1)) :
    Disjoint (G.interface i) (G.extendedCompartment j) := by
  rw [Set.disjoint_left]; intro r hr hdj; rw [mem_interface_iff] at hr
  rcases eq_or_ne j i.castSucc with rfl | hj
  · exact Set.disjoint_left.mp ((G.pairwise_disjoint_extendedCompartment
      Fin.castSucc_lt_succ.ne).closure_right (G.isOpen_extendedCompartment i.castSucc)) hdj hr.2
  · have hdisj : Disjoint (G.extendedCompartment j) (closure (G.compartment i)) := by
      simpa using (G.pairwise_disjoint_extendedCompartment hj).closure_right
        (G.isOpen_extendedCompartment j)
    exact Set.disjoint_left.mp hdisj hdj hr.1

/-- No point of an interface $\Gamma_i$ belongs to any open extended compartment $\Omega_j$. -/
theorem notMem_extendedCompartment_of_mem_interface {i : Fin N} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ G.interface i) (j : Fin (N + 1)) : r ∉ G.extendedCompartment j :=
  Set.disjoint_left.mp (G.disjoint_interface_extendedCompartment i j) hr

/-- At any point of $\Gamma_i$, the within-neighborhood filter from $\Omega_i$ is nontrivial. -/
theorem nhdsWithin_compartment_neBot_of_mem_interface {i : Fin N} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ G.interface i) : (𝓝[G.compartment i] r).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp ((G.mem_interface_iff.mp hr).1)

/-- At any point of $\Gamma_i$, the within-neighborhood filter from $\Omega_{i+1}$ is
nontrivial. -/
theorem nhdsWithin_extendedCompartment_succ_neBot_of_mem_interface {i : Fin N}
    {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∈ G.interface i) :
    (𝓝[G.extendedCompartment i.succ] r).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp ((G.mem_interface_iff.mp hr).2)

end NestedHeadGeometry

/-! ### Concentric Spherical Shells and Canonical Three-Sphere Model -/

private lemma closure_ball_diff_closedBall {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    closure (ball (0 : EuclideanSpace ℝ (Fin 3)) b \ closedBall 0 a) =
      {x : EuclideanSpace ℝ (Fin 3) | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} := by
  have hb : 0 < b := ha.trans hab
  refine Set.Subset.antisymm (closure_minimal (fun x hx ↦ ?_)
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))) fun x ⟨hax, hxb⟩ ↦ ?_
  · simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le] at hx
    exact ⟨hx.2.le, hx.1.le⟩
  · rw [Metric.mem_closure_iff]; intro ε hε
    let δ := min ((b - a) / (4 * b)) (ε / (2 * b))
    have hδ0 : 0 < δ := lt_min (div_pos (sub_pos.mpr hab) (by positivity)) (by positivity)
    have hδb1 : δ * b ≤ (b - a) / 4 := (mul_le_mul_of_nonneg_right (min_le_left _ _) hb.le).trans_eq
      (by field_simp [hb.ne'])
    have hδb2 : δ * b ≤ ε / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hb.le).trans_eq
      (by field_simp [hb.ne'])
    have hδx : δ * ‖x‖ ≤ δ * b := mul_le_mul_of_nonneg_left hxb hδ0.le
    by_cases hmid : ‖x‖ ≤ (a + b) / 2
    · refine ⟨(1 + δ) • x, ?_, ?_⟩
      · have hn : ‖(1 + δ) • x‖ = (1 + δ) * ‖x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, hn]
        exact ⟨by linarith, by nlinarith⟩
      · rw [dist_eq_norm, show x - (1 + δ) • x = (-δ) • x by module, norm_smul, norm_neg,
          Real.norm_of_nonneg hδ0.le]; linarith
    · have hδ1 : δ < 1 := by nlinarith
      refine ⟨(1 - δ) • x, ?_, ?_⟩
      · have hn : ‖(1 - δ) • x‖ = (1 - δ) * ‖x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, hn]
        exact ⟨by nlinarith, by linarith⟩
      · rw [dist_eq_norm, show x - (1 - δ) • x = δ • x by module, norm_smul,
          Real.norm_of_nonneg hδ0.le]; linarith

private lemma closure_compl_closedBall_zero {r : ℝ} (hr : 0 < r) :
    closure ((closedBall (0 : EuclideanSpace ℝ (Fin 3)) r)ᶜ) =
      {x : EuclideanSpace ℝ (Fin 3) | r ≤ ‖x‖} := by
  refine Set.Subset.antisymm (closure_minimal (fun x hx ↦ (not_le.mp (by simpa using hx)).le)
    (isClosed_le continuous_const continuous_norm)) fun x hx ↦ ?_
  change r ≤ ‖x‖ at hx
  have hx0 : 0 < ‖x‖ := hr.trans_le hx
  rw [Metric.mem_closure_iff]; intro ε hε
  let δ := ε / (2 * ‖x‖); have hδ : 0 < δ := by positivity
  refine ⟨(1 + δ) • x, ?_, ?_⟩
  · simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 + δ)]; nlinarith
  · rw [dist_eq_norm, show x - (1 + δ) • x = (-δ) • x by module, norm_smul, norm_neg,
      Real.norm_of_nonneg hδ.le, show δ * ‖x‖ = ε / 2 by simp only [δ]; field_simp [hx0.ne']]
    linarith

private lemma disjoint_sphericalShell_of_lt {N : ℕ} (R : Fin N → ℝ) (hRmono : StrictMono R)
    {i j : Fin N} (hij : i < j) :
    Disjoint
      (if _ : i.1 = 0 then ball (0 : EuclideanSpace ℝ (Fin 3)) (R i)
       else ball 0 (R i) \ closedBall 0 (R ⟨i.1 - 1, by omega⟩))
      (if _ : j.1 = 0 then ball 0 (R j)
       else ball 0 (R j) \ closedBall 0 (R ⟨j.1 - 1, by omega⟩)) := by
  have hj0 : j.1 ≠ 0 := by omega
  simp only [hj0, ↓reduceDIte, Set.disjoint_left]
  intro x hxi hxj
  have hlt : x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (R i) := by
    split_ifs at hxi <;> [exact hxi; exact hxi.1]
  exact hxj.2 (mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hlt).le.trans
    (hRmono.monotone (Fin.mk_le_mk.mpr (by omega)))))

private lemma closure_concentricShell_subset {N : ℕ} (R : Fin N → ℝ) (i : Fin N) :
    closure (if _ : i.1 = 0 then ball (0 : EuclideanSpace ℝ (Fin 3)) (R i)
      else ball 0 (R i) \ closedBall 0 (R ⟨i.1 - 1, by omega⟩)) ⊆ closedBall 0 (R i) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  split_ifs at hx <;> [exact ball_subset_closedBall hx; exact ball_subset_closedBall hx.1]

private lemma mem_closure_concentricShell_of_norm {N : ℕ} (R : Fin N → ℝ) (hR0 : ∀ i, 0 < R i)
    (hRmono : StrictMono R) (i : Fin N) {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = R i) :
    x ∈ closure (if _ : i.1 = 0 then ball (0 : EuclideanSpace ℝ (Fin 3)) (R i)
      else ball 0 (R i) \ closedBall 0 (R ⟨i.1 - 1, by omega⟩)) := by
  by_cases hi0 : i.1 = 0
  · simp only [hi0, ↓reduceDIte]
    rw [closure_ball (0 : EuclideanSpace ℝ (Fin 3)) (hR0 i).ne', mem_closedBall_zero_iff]
    exact hx.le
  · have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi0
    have hlt : R ⟨i.1 - 1, by omega⟩ < R i := hRmono (Fin.mk_lt_mk.mpr (Nat.sub_lt hpos one_pos))
    simp only [hi0, ↓reduceDIte]
    rw [closure_ball_diff_closedBall (hR0 _) hlt]
    exact ⟨hlt.le.trans_eq hx.symm, hx.le⟩

/-- The concentric spherical $N$-compartment head model in $\mathbb{R}^3$ with strictly increasing
positive interface radii $R_0 < R_1 < \dots < R_{N-1}$: the innermost compartment is the open ball
$B(0, R_0)$, the $i$-th shell ($i > 0$) is $B(0, R_i) \setminus \overline{B}(0, R_{i-1})$, and the
head domain is $B(0, R_{N-1})$. -/
def concentricSphericalHead {N : ℕ} (hN : 0 < N) (R : Fin N → ℝ)
    (hR0 : ∀ i, 0 < R i) (hRmono : StrictMono R) : NestedHeadGeometry N where
  compartment i :=
    if _ : i.1 = 0 then ball 0 (R i)
    else ball 0 (R i) \ closedBall 0 (R ⟨i.1 - 1, by omega⟩)
  headDomain := ball 0 (R ⟨N - 1, by omega⟩)
  nonempty_N := hN
  isOpen_compartment i := by
    split_ifs <;> [exact isOpen_ball; exact isOpen_ball.sdiff isClosed_closedBall]
  isOpen_headDomain := isOpen_ball
  isBounded_headDomain := isBounded_ball
  nonempty_compartment i := by
    by_cases hi0 : i.1 = 0
    · exact ⟨0, by simp [hi0, hR0 i]⟩
    · simp only [hi0, ↓reduceDIte]
      have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi0
      have hlt : R ⟨i.1 - 1, by omega⟩ < R i := hRmono (Fin.mk_lt_mk.mpr (Nat.sub_lt hpos one_pos))
      have hmid_pos : 0 < (R ⟨i.1 - 1, by omega⟩ + R i) / 2 := by
        have := hR0 ⟨i.1 - 1, by omega⟩; linarith
      refine ⟨((R ⟨i.1 - 1, by omega⟩ + R i) / 2) • EuclideanSpace.single 0 1, ?_⟩
      have hnorm : ‖((R ⟨i.1 - 1, by omega⟩ + R i) / 2) •
          (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ =
          (R ⟨i.1 - 1, by omega⟩ + R i) / 2 := by
        simp [norm_smul, Real.norm_of_nonneg hmid_pos.le, PiLp.norm_single]
      simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, hnorm]
      exact ⟨by linarith, by linarith⟩
  pairwise_disjoint_compartment i j hij := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact disjoint_sphericalShell_of_lt R hRmono hlt
    · exact (disjoint_sphericalShell_of_lt R hRmono hgt).symm
  nonadjacent_closure_disjoint i j hij := by
    have hjpos : 0 < j.1 := by omega
    have hj_lt : R i < R ⟨j.1 - 1, by omega⟩ := hRmono (Fin.mk_lt_mk.mpr (by omega))
    have hlt_j : R ⟨j.1 - 1, by omega⟩ < R j :=
      hRmono (Fin.mk_lt_mk.mpr (Nat.sub_lt hjpos one_pos))
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hle_i : ‖x‖ ≤ R i := mem_closedBall_zero_iff.mp (closure_concentricShell_subset R i hxi)
    simp only [hjpos.ne', ↓reduceDIte] at hxj
    rw [closure_ball_diff_closedBall (hR0 _) hlt_j] at hxj
    linarith [hxj.1]
  compartment_subset_headDomain i x hx := by
    have hlt : x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (R i) := by
      split_ifs at hx <;> [exact hx; exact hx.1]
    exact mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hlt).trans_le
      (hRmono.monotone (Fin.mk_le_mk.mpr (by omega))))
  closure_compartment_disjoint_exterior_of_lt i hi := by
    have hlt : R i < R ⟨N - 1, by omega⟩ := hRmono (Fin.mk_lt_mk.mpr (by omega))
    rw [closure_ball (0 : EuclideanSpace ℝ (Fin 3)) (hR0 _).ne',
      closure_compl_closedBall_zero (hR0 _), Set.disjoint_left]
    intro x hxi hxe
    have hle_i : ‖x‖ ≤ R i := mem_closedBall_zero_iff.mp (closure_concentricShell_subset R i hxi)
    change R ⟨N - 1, by omega⟩ ≤ ‖x‖ at hxe
    linarith
  closure_headDomain := by
    have hlast : 0 < R ⟨N - 1, by omega⟩ := hR0 _
    rw [closure_ball (0 : EuclideanSpace ℝ (Fin 3)) hlast.ne']
    apply Set.Subset.antisymm
    · intro x hx
      rw [mem_closedBall_zero_iff] at hx
      let S : Finset (Fin N) := Finset.univ.filter fun i ↦ ‖x‖ ≤ R i
      have hS : S.Nonempty := ⟨⟨N - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      let i₀ : Fin N := S.min' hS
      have hi₀ : ‖x‖ ≤ R i₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      rw [mem_iUnion]; refine ⟨i₀, ?_⟩
      by_cases h0 : i₀.1 = 0
      · simp only [h0, ↓reduceDIte]
        rwa [closure_ball (0 : EuclideanSpace ℝ (Fin 3)) (hR0 i₀).ne', mem_closedBall_zero_iff]
      · simp only [h0, ↓reduceDIte]
        have hpos : 0 < i₀.1 := Nat.pos_of_ne_zero h0
        let j : Fin N := ⟨i₀.1 - 1, by omega⟩
        have hjlt : j < i₀ := Fin.mk_lt_mk.mpr (Nat.sub_lt hpos zero_lt_one)
        have hjgt : R j < ‖x‖ := by
          simpa [S] using fun hjS ↦ (Finset.min'_le S j hjS).not_gt hjlt
        rw [closure_ball_diff_closedBall (hR0 j) (hRmono hjlt)]
        exact ⟨hjgt.le, hi₀⟩
    · refine iUnion_subset fun i ↦ (closure_mono (t := ball 0 (R ⟨N - 1, by omega⟩))
        fun x hx ↦ ?_).trans (closure_ball (0 : EuclideanSpace ℝ (Fin 3)) hlast.ne').subset
      have hlt : x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (R i) := by
        split_ifs at hx <;> [exact hx; exact hx.1]
      exact mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hlt).trans_le
        (hRmono.monotone (Fin.mk_le_mk.mpr (by omega))))
  nonempty_adjacent_boundary i := by
    let x : EuclideanSpace ℝ (Fin 3) := (R i) • EuclideanSpace.single 0 1
    have hx : ‖x‖ = R i := by
      simp [x, norm_smul, Real.norm_of_nonneg (hR0 i).le, PiLp.norm_single]
    refine ⟨x, mem_closure_concentricShell_of_norm R hR0 hRmono i hx, ?_⟩
    by_cases hlast : i.1 + 1 < N
    · have hjpos : 0 < (⟨i.1 + 1, hlast⟩ : Fin N).1 := Nat.succ_pos _
      have hjlt : R i < R ⟨i.1 + 1, hlast⟩ := hRmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
      have hjprev : (⟨(⟨i.1 + 1, hlast⟩ : Fin N).1 - 1, by omega⟩ : Fin N) = i :=
        Fin.ext (Nat.add_sub_cancel _ _)
      rw [dite_eq_left hlast, dite_eq_right hjpos.ne', hjprev,
        closure_ball_diff_closedBall (hR0 _) hjlt]
      exact ⟨hx.ge, hx.le.trans hjlt.le⟩
    · have hi_eq : (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
      rw [dite_eq_right hlast, closure_ball (0 : EuclideanSpace ℝ (Fin 3)) (hR0 _).ne',
        closure_compl_closedBall_zero (hR0 _), hi_eq]
      exact hx.ge

@[simp, grind =]
theorem concentricSphericalHead_headDomain {N : ℕ} (hN : 0 < N) (R : Fin N → ℝ)
    (hR0 : ∀ i, 0 < R i) (hRmono : StrictMono R) :
    (concentricSphericalHead hN R hR0 hRmono).headDomain =
      ball 0 (R ⟨N - 1, by omega⟩) := by rfl

@[simp, grind =]
theorem concentricSphericalHead_compartment_zero {N : ℕ} (hN : 0 < N) (R : Fin N → ℝ)
    (hR0 : ∀ i, 0 < R i) (hRmono : StrictMono R) :
    (concentricSphericalHead hN R hR0 hRmono).compartment ⟨0, hN⟩ = ball 0 (R ⟨0, hN⟩) := by
  simp [concentricSphericalHead]

/-- For $i > 0$, the $i$-th compartment of `concentricSphericalHead` is the spherical shell
$B(0, R_i) \setminus \overline{B}(0, R_{i-1})$. -/
theorem concentricSphericalHead_compartment_of_pos {N : ℕ} (hN : 0 < N) (R : Fin N → ℝ)
    (hR0 : ∀ i, 0 < R i) (hRmono : StrictMono R) {i : Fin N} (hi : 0 < i.1) :
    (concentricSphericalHead hN R hR0 hRmono).compartment i =
      ball 0 (R i) \ closedBall 0 (R ⟨i.1 - 1, by omega⟩) := by
  simp [concentricSphericalHead, hi.ne']

@[simp, grind =]
theorem concentricSphericalHead_exterior {N : ℕ} (hN : 0 < N) (R : Fin N → ℝ)
    (hR0 : ∀ i, 0 < R i) (hRmono : StrictMono R) :
    (concentricSphericalHead hN R hR0 hRmono).exterior =
      (closedBall 0 (R ⟨N - 1, by omega⟩))ᶜ := by
  rw [NestedHeadGeometry.exterior_def, concentricSphericalHead_headDomain,
    closure_ball (0 : EuclideanSpace ℝ (Fin 3)) (hR0 _).ne']

/-- Every interface $\Gamma_i$ ($0 \le i < N$) of a concentric spherical $N$-compartment head
model is the Euclidean two-sphere $S^2(0, R_i)$ of radius $R_i$. -/
@[simp, grind =]
theorem interface_concentricSphericalHead {N : ℕ} (hN : 0 < N) (R : Fin N → ℝ)
    (hR0 : ∀ i, 0 < R i) (hRmono : StrictMono R) (i : Fin N) :
    (concentricSphericalHead hN R hR0 hRmono).interface i =
      sphere (0 : EuclideanSpace ℝ (Fin 3)) (R i) := by
  set G := concentricSphericalHead hN R hR0 hRmono
  have hcl_in : ∀ x, (x ∈ closure (G.compartment i) → ‖x‖ ≤ R i) ∧
      (‖x‖ = R i → x ∈ closure (G.compartment i)) := fun x ↦ by
    by_cases hi0 : i.1 = 0
    · have hcomp : G.compartment i = ball 0 (R i) := by simp [G, concentricSphericalHead, hi0]
      rw [hcomp, closure_ball (0 : EuclideanSpace ℝ (Fin 3)) (hR0 i).ne', mem_closedBall_zero_iff]
      exact ⟨id, le_of_eq⟩
    · have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi0
      have hlt : R ⟨i.1 - 1, by omega⟩ < R i := hRmono (Fin.mk_lt_mk.mpr (by omega))
      rw [concentricSphericalHead_compartment_of_pos hN R hR0 hRmono hpos,
        closure_ball_diff_closedBall (hR0 _) hlt]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hlt.le.trans_eq h.symm, h.le⟩⟩
  have hcl_out : closure (G.extendedCompartment i.succ) =
      if hlast : i.1 + 1 < N then
        {x : EuclideanSpace ℝ (Fin 3) | R i ≤ ‖x‖ ∧ ‖x‖ ≤ R ⟨i.1 + 1, hlast⟩}
      else {x : EuclideanSpace ℝ (Fin 3) | R i ≤ ‖x‖} := by
    split_ifs with hlast
    · let j : Fin N := ⟨i.1 + 1, hlast⟩
      have hsucc : i.succ = j.castSucc := Fin.ext rfl
      have hjprev : (⟨j.1 - 1, by omega⟩ : Fin N) = i := Fin.ext (Nat.add_sub_cancel _ _)
      rw [hsucc, G.extendedCompartment_castSucc,
        concentricSphericalHead_compartment_of_pos hN R hR0 hRmono (Nat.succ_pos _), hjprev,
        closure_ball_diff_closedBall (hR0 i) (hRmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))]
    · have hi_eq : i = ⟨N - 1, by omega⟩ := Fin.ext (by simp; omega)
      have hsucc : i.succ = Fin.last N := Fin.ext (by simp; omega)
      rw [hsucc, G.extendedCompartment_last, concentricSphericalHead_exterior, ← hi_eq,
        closure_compl_closedBall_zero (hR0 i)]
  ext x
  rw [G.mem_interface_iff, mem_sphere_zero_iff_norm, hcl_out]
  split_ifs with hlast
  · have hlt : R i < R ⟨i.1 + 1, hlast⟩ := hRmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm ((hcl_in x).1 h1) h2.1,
      fun hx ↦ ⟨(hcl_in x).2 hx, hx.ge, hx.le.trans hlt.le⟩⟩
  · exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm ((hcl_in x).1 h1) h2,
      fun hx ↦ ⟨(hcl_in x).2 hx, hx.ge⟩⟩

/-- Radial norm characterization of membership in the $i$-th compartment of
`concentricSphericalHead`. -/
theorem mem_concentricSphericalHead_compartment_iff {N : ℕ} (hN : 0 < N) (R : Fin N → ℝ)
    (hR0 : ∀ i, 0 < R i) (hRmono : StrictMono R) {i : Fin N}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ (concentricSphericalHead hN R hR0 hRmono).compartment i ↔
      if i.1 = 0 then ‖x‖ < R i else R ⟨i.1 - 1, by omega⟩ < ‖x‖ ∧ ‖x‖ < R i := by
  by_cases hi0 : i.1 = 0
  · simp [concentricSphericalHead, hi0]
  · simp [concentricSphericalHead, hi0, Set.mem_sdiff, and_comm]

/-- Radial norm characterization of membership in the successor extended compartment
$\Omega_{i+1}$ of `concentricSphericalHead`. -/
theorem mem_concentricSphericalHead_extendedCompartment_succ_iff {N : ℕ} (hN : 0 < N)
    (R : Fin N → ℝ) (hR0 : ∀ i, 0 < R i) (hRmono : StrictMono R) {i : Fin N}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ (concentricSphericalHead hN R hR0 hRmono).extendedCompartment i.succ ↔
      if h : i.1 + 1 < N then R i < ‖x‖ ∧ ‖x‖ < R ⟨i.1 + 1, h⟩ else R i < ‖x‖ := by
  rw [NestedHeadGeometry.extendedCompartment_succ_eq_ite]
  by_cases h : i.1 + 1 < N
  · have hj0 : (⟨i.1 + 1, h⟩ : Fin N).1 ≠ 0 := by dsimp; omega
    have hjprev : (⟨(⟨i.1 + 1, h⟩ : Fin N).1 - 1, by omega⟩ : Fin N) = i := Fin.ext (by simp)
    rw [dite_eq_left h, dite_eq_left h, mem_concentricSphericalHead_compartment_iff,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hj0, hjprev]
  · have hi_eq : (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
    rw [dite_eq_right h, dite_eq_right h, concentricSphericalHead_exterior, hi_eq,
      mem_compl_iff, mem_closedBall_zero_iff, not_le]

/-- Interface radii (in SI meters) of the canonical three-compartment brain/skull/scalp spherical
head model: $R_1 = 0.087\,\mathrm{m}$, $R_2 = 0.092\,\mathrm{m}$, $R_3 = 0.1\,\mathrm{m}$. -/
def canonicalThreeSphereRadii : Fin 3 → ℝ := ![87 / 1000, 92 / 1000, 1 / 10]

theorem canonicalThreeSphereRadii_def :
    canonicalThreeSphereRadii = ![87 / 1000, 92 / 1000, 1 / 10] := by rfl

/-- Every radius in `canonicalThreeSphereRadii` is strictly positive. -/
theorem canonicalThreeSphereRadii_pos (i : Fin 3) : 0 < canonicalThreeSphereRadii i := by
  fin_cases i <;> norm_num [canonicalThreeSphereRadii]

/-- The radii in `canonicalThreeSphereRadii` are strictly increasing. -/
theorem strictMono_canonicalThreeSphereRadii : StrictMono canonicalThreeSphereRadii := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp only [Fin.mk_lt_mk] at hij <;>
    first | omega | norm_num [canonicalThreeSphereRadii]

/-- Isotropic conductivities (in $\mathrm{S/m}$) of the canonical three-sphere head model and its
insulating exterior: $\sigma_1 = 1/3$, $\sigma_2 = 1/240$, $\sigma_3 = 1/3$, $\sigma_4 = 0$. -/
def canonicalThreeSphereConductivities : Fin 4 → ℝ := ![1 / 3, 1 / 240, 1 / 3, 0]

theorem canonicalThreeSphereConductivities_def :
    canonicalThreeSphereConductivities = ![1 / 3, 1 / 240, 1 / 3, 0] := by rfl

/-- Each interior tissue conductivity in `canonicalThreeSphereConductivities` is strictly
positive. -/
theorem canonicalThreeSphereConductivities_pos_of_castSucc (i : Fin 3) :
    0 < canonicalThreeSphereConductivities i.castSucc := by
  fin_cases i <;> norm_num [canonicalThreeSphereConductivities]

@[simp, grind =]
theorem canonicalThreeSphereConductivities_last :
    canonicalThreeSphereConductivities (Fin.last 3) = 0 := by
  norm_num [canonicalThreeSphereConductivities, Fin.last]

/-- The canonical three-compartment brain/skull/scalp concentric spherical head geometry. -/
def canonicalThreeSphereHead : NestedHeadGeometry 3 :=
  concentricSphericalHead (by decide) canonicalThreeSphereRadii
    canonicalThreeSphereRadii_pos strictMono_canonicalThreeSphereRadii

theorem canonicalThreeSphereHead_def :
    canonicalThreeSphereHead = concentricSphericalHead (by decide) canonicalThreeSphereRadii
      canonicalThreeSphereRadii_pos strictMono_canonicalThreeSphereRadii := by rfl

@[simp, grind =]
theorem interface_canonicalThreeSphereHead (i : Fin 3) :
    canonicalThreeSphereHead.interface i =
      sphere (0 : EuclideanSpace ℝ (Fin 3)) (canonicalThreeSphereRadii i) := by
  rw [canonicalThreeSphereHead_def, interface_concentricSphericalHead]

/-! ### Piecewise-Constant Isotropic Conductivity and EEG Transmission Problem -/

/-- Piecewise-constant isotropic conductivity profile
$\sigma(\bm{r}) = \sum_{i=1}^{N+1} \sigma_i \mathbf{1}_{\Omega_i}(\bm{r})$ associated with a
nested $N$-compartment head geometry `G` and scalar conductivities `σ : Fin (N + 1) → ℝ`. -/
def piecewiseConductivity {N : ℕ} (G : NestedHeadGeometry N) (σ : Fin (N + 1) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin (N + 1), σ i * (G.extendedCompartment i).indicator 1 r

theorem piecewiseConductivity_def {N : ℕ} (G : NestedHeadGeometry N) (σ : Fin (N + 1) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : piecewiseConductivity G σ r =
      ∑ i : Fin (N + 1), σ i * (G.extendedCompartment i).indicator 1 r := by rfl

theorem piecewiseConductivity_of_mem_extendedCompartment {N : ℕ} (G : NestedHeadGeometry N)
    (σ : Fin (N + 1) → ℝ) {i : Fin (N + 1)} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ G.extendedCompartment i) : piecewiseConductivity G σ r = σ i := by
  rw [piecewiseConductivity_def, Finset.sum_eq_single i]
  · simp [Set.indicator_of_mem hr]
  · intro j _ hji
    simp [Set.indicator_of_notMem
      (Set.disjoint_left.mp (G.pairwise_disjoint_extendedCompartment hji.symm) hr)]
  · simp

theorem piecewiseConductivity_of_mem_compartment {N : ℕ} (G : NestedHeadGeometry N)
    (σ : Fin (N + 1) → ℝ) {i : Fin N} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ G.compartment i) : piecewiseConductivity G σ r = σ i.castSucc :=
  piecewiseConductivity_of_mem_extendedCompartment G σ (by simpa using hr)

@[simp, grind =]
theorem piecewiseConductivity_of_mem_exterior {N : ℕ} (G : NestedHeadGeometry N)
    (σ : Fin (N + 1) → ℝ) {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∈ G.exterior) :
    piecewiseConductivity G σ r = σ (Fin.last N) :=
  piecewiseConductivity_of_mem_extendedCompartment G σ (by simpa using hr)

/-- When the exterior conductivity $\sigma_{N+1}$ vanishes, `piecewiseConductivity` vanishes
identically on the exterior $\Omega_{N+1}$. -/
theorem piecewiseConductivity_eq_zero_of_mem_exterior {N : ℕ} (G : NestedHeadGeometry N)
    {σ : Fin (N + 1) → ℝ} (hσ : σ (Fin.last N) = 0) {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ G.exterior) : piecewiseConductivity G σ r = 0 := by
  rw [piecewiseConductivity_of_mem_exterior G σ hr, hσ]

theorem piecewiseConductivity_of_mem_interface {N : ℕ} (G : NestedHeadGeometry N)
    (σ : Fin (N + 1) → ℝ) {i : Fin N} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ G.interface i) : piecewiseConductivity G σ r = 0 := by
  rw [piecewiseConductivity_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp [Set.indicator_of_notMem (G.notMem_extendedCompartment_of_mem_interface hr j)]

/-- Predicate asserting that `u` admits finite interior and exterior one-sided limits at `r` from
$\Omega_i$ and $\Omega_{i+1}$ whose jump $u^- - u^+$ equals `J`. -/
def HasInterfaceJumpAt {N : ℕ} (G : NestedHeadGeometry N) (i : Fin N)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) (J : ℝ) : Prop :=
  ∃ uIn uOut : ℝ, Tendsto u (𝓝[G.compartment i] r) (𝓝 uIn) ∧
    Tendsto u (𝓝[G.extendedCompartment i.succ] r) (𝓝 uOut) ∧ J = uIn - uOut

theorem hasInterfaceJumpAt_def {N : ℕ} (G : NestedHeadGeometry N) (i : Fin N)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) (J : ℝ) :
    HasInterfaceJumpAt G i u r J ↔ ∃ uIn uOut : ℝ,
      Tendsto u (𝓝[G.compartment i] r) (𝓝 uIn) ∧
      Tendsto u (𝓝[G.extendedCompartment i.succ] r) (𝓝 uOut) ∧ J = uIn - uOut := Iff.rfl

/-- A function continuous at `r` has zero jump across every interface $\Gamma_i$. -/
theorem HasInterfaceJumpAt.zero_of_continuousAt {N : ℕ} (G : NestedHeadGeometry N) (i : Fin N)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} {r : EuclideanSpace ℝ (Fin 3)} (hu : ContinuousAt u r) :
    HasInterfaceJumpAt G i u r 0 :=
  ⟨u r, u r, hu.tendsto.mono_left nhdsWithin_le_nhds,
    hu.tendsto.mono_left nhdsWithin_le_nhds, (sub_self _).symm⟩

/-- Jump $[u]_{\Gamma_i}(\bm{r})$ of a scalar function $u$ across the $i$-th interface $\Gamma_i$,
defined as the interior limit from $\Omega_i$ minus the exterior limit from $\Omega_{i+1}$. -/
def interfaceJump {N : ℕ} (G : NestedHeadGeometry N) (i : Fin N)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  limUnder (𝓝[G.compartment i] r) u - limUnder (𝓝[G.extendedCompartment i.succ] r) u

theorem interfaceJump_def {N : ℕ} (G : NestedHeadGeometry N) (i : Fin N)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    interfaceJump G i u r =
      limUnder (𝓝[G.compartment i] r) u -
        limUnder (𝓝[G.extendedCompartment i.succ] r) u := by rfl

/-- At `r ∈ Γ_i`, if `u` has one-sided jump `J` via `HasInterfaceJumpAt`, then
`interfaceJump G i u r = J`. -/
theorem interfaceJump_eq_of_hasInterfaceJumpAt {N : ℕ} (G : NestedHeadGeometry N) {i : Fin N}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} {r : EuclideanSpace ℝ (Fin 3)} {J : ℝ}
    (hr : r ∈ G.interface i) (hJ : HasInterfaceJumpAt G i u r J) :
    interfaceJump G i u r = J := by
  rw [hasInterfaceJumpAt_def] at hJ; obtain ⟨uIn, uOut, hIn, hOut, rfl⟩ := hJ
  have := G.nhdsWithin_compartment_neBot_of_mem_interface hr
  have := G.nhdsWithin_extendedCompartment_succ_neBot_of_mem_interface hr
  rw [interfaceJump_def, hIn.limUnder_eq, hOut.limUnder_eq]

/-- Forward EEG Poisson transmission boundary-value problem on a nested $N$-compartment head
geometry `G` with conductivities `σ`, outward interface unit normal fields `n`, current-source
divergence `divJ = \nabla \cdot \bm{j}`, and electrostatic potential `V`:
* $V$ is $C^2$ on every open compartment $\Omega_i$ and satisfies
  $\sigma_i \Delta V = \nabla \cdot \bm{j}$ on $\Omega_i$;
* the potential jump $[V]_{\Gamma_i}$ vanishes across every interface $\Gamma_i$;
* the normal current jump $[\sigma \partial_{\bm{n}_i} V]_{\Gamma_i}$ vanishes across every
  interface $\Gamma_i$. -/
structure IsEEGTransmissionSolution {N : ℕ} (G : NestedHeadGeometry N) (σ : Fin (N + 1) → ℝ)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (divJ V : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop where
  /-- Outward interface normal vectors have Euclidean norm $1$ everywhere on $\Gamma_i$. -/
  unit_normal : ∀ i : Fin N, ∀ r ∈ G.interface i, ‖n i r‖ = 1
  /-- Moving an arbitrarily small positive distance along $-\bm{n}_i(\bm{r})$ enters $\Omega_i$
  and along $+\bm{n}_i(\bm{r})$ enters $\Omega_{i+1}$. -/
  outward_normal : ∀ i : Fin N, ∀ r ∈ G.interface i,
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      r - t • n i r ∈ G.compartment i ∧ r + t • n i r ∈ G.extendedCompartment i.succ
  /-- The potential $V$ is twice continuously differentiable at every point of each compartment
  $\Omega_i$. -/
  contDiffAt_compartment : ∀ i : Fin N, ∀ r ∈ G.compartment i, ContDiffAt ℝ 2 V r
  /-- Compartmentwise Poisson equation $\sigma_i \Delta V(\bm{r}) = \mathrm{div}\,\bm{j}(\bm{r})$
  for $\bm{r} \in \Omega_i$. -/
  poisson_compartment : ∀ i : Fin N, ∀ r ∈ G.compartment i, σ i.castSucc • Δ V r = divJ r
  /-- Continuity of the electrostatic potential $[V]_{\Gamma_i} = 0$ across every interface
  $\Gamma_i$. -/
  potential_jump_zero : ∀ i : Fin N, ∀ r ∈ G.interface i, HasInterfaceJumpAt G i V r 0
  /-- Continuity of the normal current $[\sigma \partial_{\bm{n}_i} V]_{\Gamma_i} = 0$ across
  every interface $\Gamma_i$. -/
  flux_jump_zero : ∀ i : Fin N, ∀ r ∈ G.interface i,
    HasInterfaceJumpAt G i (fun y ↦ piecewiseConductivity G σ y * fderiv ℝ V y (n i r)) r 0

/-- For any solution of `IsEEGTransmissionSolution`, `interfaceJump G i V r = 0` at every point
of $\Gamma_i$. -/
theorem IsEEGTransmissionSolution.interfaceJump_potential_eq_zero {N : ℕ}
    {G : NestedHeadGeometry N} {σ : Fin (N + 1) → ℝ}
    {n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {divJ V : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hBVP : IsEEGTransmissionSolution G σ n divJ V) {i : Fin N} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ G.interface i) :
    interfaceJump G i V r = 0 :=
  interfaceJump_eq_of_hasInterfaceJumpAt G hr (hBVP.potential_jump_zero i r hr)

/-- For any solution of `IsEEGTransmissionSolution`, `interfaceJump` of the normal current flux
vanishes at every point of $\Gamma_i$. -/
theorem IsEEGTransmissionSolution.interfaceJump_flux_eq_zero {N : ℕ}
    {G : NestedHeadGeometry N} {σ : Fin (N + 1) → ℝ}
    {n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {divJ V : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hBVP : IsEEGTransmissionSolution G σ n divJ V) {i : Fin N} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ G.interface i) :
    interfaceJump G i (fun y ↦ piecewiseConductivity G σ y * fderiv ℝ V y (n i r)) r = 0 :=
  interfaceJump_eq_of_hasInterfaceJumpAt G hr (hBVP.flux_jump_zero i r hr)

/-- When the exterior conductivity $\sigma_{N+1}$ vanishes, the zero normal-current jump condition
across the outermost head boundary $\Gamma_N$ is equivalent to the homogeneous interior Neumann
condition $\sigma_N \partial_{\bm{n}_N} V \to 0$ from inside $\Omega_N$. -/
theorem hasInterfaceJumpAt_outer_flux_zero_iff {N : ℕ} (hN : 0 < N) (G : NestedHeadGeometry N)
    {σ : Fin (N + 1) → ℝ} (hσ : σ (Fin.last N) = 0)
    (n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ G.interface ⟨N - 1, by omega⟩) :
    HasInterfaceJumpAt G ⟨N - 1, by omega⟩
        (fun y ↦ piecewiseConductivity G σ y * fderiv ℝ V y (n ⟨N - 1, by omega⟩ r)) r 0 ↔
      Tendsto (fun y ↦ σ (⟨N - 1, by omega⟩ : Fin N).castSucc *
          fderiv ℝ V y (n ⟨N - 1, by omega⟩ r))
        (𝓝[G.compartment ⟨N - 1, by omega⟩] r) (𝓝 0) := by
  set iLast : Fin N := ⟨N - 1, by omega⟩
  have hsucc : iLast.succ = Fin.last N := Fin.ext (by simp [iLast]; omega)
  have hext_zero :
      (fun y ↦ piecewiseConductivity G σ y * fderiv ℝ V y (n iLast r)) =ᶠ[𝓝[G.exterior] r] 0 :=
    Eventually.mono self_mem_nhdsWithin fun y hy ↦ by
      simp [piecewiseConductivity_eq_zero_of_mem_exterior G hσ hy]
  have hin_eq : (fun y ↦ piecewiseConductivity G σ y * fderiv ℝ V y (n iLast r)) =ᶠ[
      𝓝[G.compartment iLast] r] fun y ↦ σ iLast.castSucc * fderiv ℝ V y (n iLast r) :=
    Eventually.mono self_mem_nhdsWithin fun y hy ↦ by
      simp [piecewiseConductivity_of_mem_compartment G σ hy]
  have hne : (𝓝[G.exterior] r).NeBot := by
    simpa [hsucc] using G.nhdsWithin_extendedCompartment_succ_neBot_of_mem_interface hr
  rw [hasInterfaceJumpAt_def]
  constructor
  · rintro ⟨qIn, qOut, hIn, hOut, hsub⟩
    rw [hsucc, G.extendedCompartment_last] at hOut
    have hqOut : qOut = 0 := tendsto_nhds_unique hOut (tendsto_const_nhds.congr' hext_zero.symm)
    have hqIn : qIn = 0 := by linarith
    exact (hqIn ▸ hIn).congr' hin_eq
  · intro hIn; refine ⟨0, 0, hIn.congr' hin_eq.symm, ?_, (sub_self _).symm⟩
    rw [hsucc, G.extendedCompartment_last]; exact tendsto_const_nhds.congr' hext_zero.symm

/-- Every solution of `IsEEGTransmissionSolution` with insulating exterior ($\sigma_{N+1} = 0$)
satisfies the homogeneous interior Neumann boundary condition
$\sigma_N \partial_{\bm{n}_N} V \to 0$ at the outer scalp surface $\Gamma_N$. -/
theorem IsEEGTransmissionSolution.tendsto_outer_normal_flux_eq_zero {N : ℕ} (hN : 0 < N)
    {G : NestedHeadGeometry N} {σ : Fin (N + 1) → ℝ} (hσ : σ (Fin.last N) = 0)
    {n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {divJ V : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hBVP : IsEEGTransmissionSolution G σ n divJ V) {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ G.interface ⟨N - 1, by omega⟩) :
    Tendsto (fun y ↦ σ (⟨N - 1, by omega⟩ : Fin N).castSucc *
        fderiv ℝ V y (n ⟨N - 1, by omega⟩ r))
      (𝓝[G.compartment ⟨N - 1, by omega⟩] r) (𝓝 0) :=
  (hasInterfaceJumpAt_outer_flux_zero_iff hN G hσ n V hr).mp (hBVP.flux_jump_zero _ r hr)

private lemma norm_radial_sub_add {R t : ℝ} (hR : 0 < R) (ht0 : 0 < t) (htR : t < R)
    {r : EuclideanSpace ℝ (Fin 3)} (hr : ‖r‖ = R) :
    ‖r - t • (R⁻¹ • r)‖ = R - t ∧ ‖r + t • (R⁻¹ • r)‖ = R + t := by
  have h1 : 0 < 1 - t * R⁻¹ := by rw [← div_eq_mul_inv, sub_pos, div_lt_one hR]; exact htR
  have h2 : 0 < 1 + t * R⁻¹ := by positivity
  refine ⟨?_, ?_⟩
  · rw [show r - t • (R⁻¹ • r) = (1 - t * R⁻¹) • r by simp [sub_smul, smul_smul], norm_smul,
      Real.norm_of_nonneg h1.le, hr, sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hR.ne', mul_one]
  · rw [show r + t • (R⁻¹ • r) = (1 + t * R⁻¹) • r by simp [add_smul, smul_smul], norm_smul,
      Real.norm_of_nonneg h2.le, hr, add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hR.ne', mul_one]

/-- Concrete intended-domain non-vacuity witness: on `canonicalThreeSphereHead` with
`canonicalThreeSphereConductivities` and outward unit radial normals on each sphere $\Gamma_i$,
there exist a smooth potential $V \in C^\infty(\mathbb{R}^3)$ with $V(0) = 1$ and a smooth
cortical source divergence `divJ` supported strictly inside the brain compartment $\Omega_1$
(with $\mathrm{div}\,\bm{j} \not\equiv 0$ on $\Omega_1$) solving `IsEEGTransmissionSolution`. -/
theorem exists_nontrivial_isEEGTransmissionSolution_canonicalThreeSphereHead :
    ∃ (n : Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (divJ V : EuclideanSpace ℝ (Fin 3) → ℝ),
      (∀ i, ∀ r ∈ canonicalThreeSphereHead.interface i, ‖n i r‖ = 1) ∧
      ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ divJ ∧ V 0 = 1 ∧
      tsupport divJ ⊆ canonicalThreeSphereHead.compartment 0 ∧
      (∃ r ∈ canonicalThreeSphereHead.compartment 0, divJ r ≠ 0) ∧
      IsEEGTransmissionSolution canonicalThreeSphereHead canonicalThreeSphereConductivities
        n divJ V := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
    { rIn := 1 / 40, rOut := 1 / 20, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let V : EuclideanSpace ℝ (Fin 3) → ℝ := b
  let divJ : EuclideanSpace ℝ (Fin 3) → ℝ := (1 / 3 : ℝ) • Δ V
  let n : Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun i r ↦ (canonicalThreeSphereRadii i)⁻¹ • r
  have hVb : ContDiff ℝ ∞ V := b.contDiff
  have hdivJb : ContDiff ℝ ∞ divJ := (hVb.laplacian le_rfl).const_smul (1 / 3 : ℝ)
  have hV0 : V 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
  have hsuppV : tsupport V = closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 20) := b.tsupport_eq
  have hcomp0 : canonicalThreeSphereHead.compartment 0 = ball 0 (87 / 1000) := by
    rw [canonicalThreeSphereHead_def]
    change (concentricSphericalHead _ _ _ _).compartment ⟨0, by decide⟩ = _
    rw [concentricSphericalHead_compartment_zero]; congr 1
  have hsupp_sub : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 20) ⊆
      canonicalThreeSphereHead.compartment 0 := fun x hx ↦ by
    rw [hcomp0, mem_ball_zero_iff]; exact (mem_closedBall_zero_iff.mp hx).trans_lt (by norm_num)
  have htsupp_divJ : tsupport divJ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 20) :=
    closure_minimal (fun x hx ↦ hsuppV ▸ TauCeti.tsupport_laplacian_subset V
      (subset_tsupport _ fun h0 ↦ hx (by simp [divJ, h0]))) isClosed_closedBall
  have hΔ_zero_of_gt : ∀ {r : EuclideanSpace ℝ (Fin 3)}, 1 / 20 < ‖r‖ → Δ V r = 0 := by
    intro r hr; refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have hr' := mem_closedBall_zero_iff.mp (hsuppV ▸ TauCeti.tsupport_laplacian_subset V hmem)
    linarith
  have hn_unit : ∀ i, ∀ r ∈ canonicalThreeSphereHead.interface i, ‖n i r‖ = 1 := by
    intro i r hr; rw [interface_canonicalThreeSphereHead, mem_sphere_zero_iff_norm] at hr
    have hRi := canonicalThreeSphereRadii_pos i
    simp [n, norm_smul, Real.norm_eq_abs, abs_of_pos hRi, hr, inv_mul_cancel₀ hRi.ne']
  refine ⟨n, divJ, V, hn_unit, hVb, hdivJb, hV0, htsupp_divJ.trans hsupp_sub, ?_, ?_⟩
  · by_contra! hall
    have hΔzero : ∀ r : EuclideanSpace ℝ (Fin 3), Δ V r = 0 := fun r ↦ by
      by_cases hr : r ∈ canonicalThreeSphereHead.compartment 0
      · have hd := hall r hr; simp only [divJ, Pi.smul_apply, smul_eq_mul] at hd; linarith
      · refine hΔ_zero_of_gt (lt_of_not_ge fun hle ↦ hr (hsupp_sub ?_))
        exact mem_closedBall_zero_iff.mpr hle
    have hharm : HarmonicOnNhd V univ := fun x _ ↦
      ⟨(hVb.of_le (by simp)).contDiffAt, Eventually.of_forall fun y ↦ hΔzero y⟩
    have hcocomp : Tendsto V (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) :=
      tendsto_const_nhds.congr' (Eventually.mono b.hasCompactSupport.isCompact.compl_mem_cocompact
        fun _ hx ↦ (image_eq_zero_of_notMem_tsupport hx).symm)
    have h01 : (0 : ℝ) = 1 := by simpa [hharm.eq_zero_of_tendsto_cocompact hcocomp] using hV0.symm
    norm_num at h01
  · refine
      { unit_normal := hn_unit
        outward_normal := fun i r hr ↦ ?_
        contDiffAt_compartment := fun _ _ _ ↦ (hVb.of_le (by simp)).contDiffAt
        poisson_compartment := fun i r hr ↦ ?_
        potential_jump_zero := fun i r _ ↦
          HasInterfaceJumpAt.zero_of_continuousAt _ i hVb.continuous.continuousAt
        flux_jump_zero := fun i r hr ↦ ?_ }
    · rw [interface_canonicalThreeSphereHead, mem_sphere_zero_iff_norm] at hr
      have hRi := canonicalThreeSphereRadii_pos i
      have hR_gt : (1 / 1000 : ℝ) < canonicalThreeSphereRadii i := by
        fin_cases i <;> norm_num [canonicalThreeSphereRadii_def]
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 1000)] with t ht
      obtain ⟨hsub, hadd⟩ := norm_radial_sub_add hRi ht.1 (ht.2.trans hR_gt) hr
      rw [canonicalThreeSphereHead_def, mem_concentricSphericalHead_compartment_iff,
        mem_concentricSphericalHead_extendedCompartment_succ_iff]
      dsimp only [n] at hsub hadd ⊢; rw [hsub, hadd]
      fin_cases i <;> norm_num [canonicalThreeSphereRadii_def]
      · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · exact ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
      · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · fin_cases i
      · change canonicalThreeSphereConductivities (0 : Fin 3).castSucc • Δ V r = divJ r
        rw [show canonicalThreeSphereConductivities (0 : Fin 3).castSucc = 1 / 3 by
          norm_num [canonicalThreeSphereConductivities_def]]; rfl
      all_goals
        rw [canonicalThreeSphereHead_def, mem_concentricSphericalHead_compartment_iff] at hr
        norm_num [canonicalThreeSphereRadii_def] at hr
        simp [divJ, hΔ_zero_of_gt (by linarith [hr.1] : 1 / 20 < ‖r‖)]
    · rw [interface_canonicalThreeSphereHead, mem_sphere_zero_iff_norm] at hr
      have hRgt : 1 / 20 < ‖r‖ := by
        rw [hr]; fin_cases i <;> norm_num [canonicalThreeSphereRadii_def]
      let U : Set (EuclideanSpace ℝ (Fin 3)) := {y | (1 / 20 : ℝ) < ‖y‖}
      have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
      have hfderiv_zero : (fun y ↦ piecewiseConductivity canonicalThreeSphereHead
          canonicalThreeSphereConductivities y * fderiv ℝ V y (n i r)) =ᶠ[𝓝 r] 0 := by
        filter_upwards [hU.mem_nhds hRgt] with y hy
        have hev_y : V =ᶠ[𝓝 y] 0 := Eventually.mono (hU.mem_nhds hy) fun z hz ↦
          image_eq_zero_of_notMem_tsupport fun hmem ↦
            hz.not_ge (mem_closedBall_zero_iff.mp (hsuppV ▸ hmem))
        rw [Filter.EventuallyEq.fderiv_eq hev_y]; simp
      exact ⟨0, 0,
        tendsto_const_nhds.congr' (hfderiv_zero.filter_mono nhdsWithin_le_nhds).symm,
        tendsto_const_nhds.congr' (hfderiv_zero.filter_mono nhdsWithin_le_nhds).symm,
        (sub_self _).symm⟩

/-! ### Section 2.2: 3D Laplace Green's Function, Newtonian & Auxiliary Potentials -/

/-- The three-dimensional free-space Laplace Green's function
$G(\bm{r}, \bm{r}') := \frac{1}{4\pi \|\bm{r} - \bm{r}'\|}$ on $\mathbb{R}^3$. -/
def laplaceGreen3D (r r' : EuclideanSpace ℝ (Fin 3)) : ℝ := 1 / (4 * Real.pi * ‖r - r'‖)

theorem laplaceGreen3D_def (r r' : EuclideanSpace ℝ (Fin 3)) :
    laplaceGreen3D r r' = 1 / (4 * Real.pi * ‖r - r'‖) := by rfl

/-- `laplaceGreen3D` coincides with `TauCeti.newtonianKernel 3` evaluated at `r - r'`. -/
theorem laplaceGreen3D_eq_newtonianKernel_three (r r' : EuclideanSpace ℝ (Fin 3)) :
    laplaceGreen3D r r' = TauCeti.newtonianKernel 3 (r - r') := by
  rw [laplaceGreen3D_def, TauCeti.newtonianKernel_three, one_div]

/-- Symmetry $G(\bm{r}, \bm{r}') = G(\bm{r}', \bm{r})$ of the 3D Laplace Green's function. -/
theorem laplaceGreen3D_symm (r r' : EuclideanSpace ℝ (Fin 3)) :
    laplaceGreen3D r r' = laplaceGreen3D r' r := by
  rw [laplaceGreen3D_eq_newtonianKernel_three, laplaceGreen3D_eq_newtonianKernel_three,
    TauCeti.newtonianKernel_sub_comm]

/-- Away from the diagonal ($\bm{r} \ne \bm{r}'$), `laplaceGreen3D r r'` is strictly positive. -/
theorem laplaceGreen3D_pos {r r' : EuclideanSpace ℝ (Fin 3)} (h : r ≠ r') :
    0 < laplaceGreen3D r r' := by
  rw [laplaceGreen3D_eq_newtonianKernel_three]
  exact TauCeti.newtonianKernel_pos 3 (by decide) (sub_ne_zero.mpr h)

@[simp, grind =]
theorem laplaceGreen3D_self (r : EuclideanSpace ℝ (Fin 3)) :
    laplaceGreen3D r r = 0 := by simp [laplaceGreen3D_def]

/-- Scaling homogeneity $G(c\bm{r}, c\bm{r}') = |c|^{-1} G(\bm{r}, \bm{r}')$ of the 3D Laplace
Green's function under arbitrary real dilations. -/
theorem laplaceGreen3D_smul (c : ℝ) (r r' : EuclideanSpace ℝ (Fin 3)) :
    laplaceGreen3D (c • r) (c • r') = |c|⁻¹ * laplaceGreen3D r r' := by
  rw [laplaceGreen3D_def, laplaceGreen3D_def, ← smul_sub, norm_smul, Real.norm_eq_abs]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hc]

/-- Positive-dilation homogeneity $G(c\bm{r}, c\bm{r}') = c^{-1} G(\bm{r}, \bm{r}')$ ($c > 0$). -/
theorem laplaceGreen3D_smul_of_pos {c : ℝ} (hc : 0 < c) (r r' : EuclideanSpace ℝ (Fin 3)) :
    laplaceGreen3D (c • r) (c • r') = c⁻¹ * laplaceGreen3D r r' := by
  rw [laplaceGreen3D_smul, abs_of_pos hc]

private lemma volume_real_unitBall_fin_three :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 * Real.pi / 3 := by
  rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three]
  simp only [one_pow, ENNReal.ofReal_one, one_mul,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ Real.pi * 4 / 3)]; ring

/-- Fr\'echet derivative of `y ↦ laplaceGreen3D y r'` at `r ≠ r'`. -/
theorem hasFDerivAt_laplaceGreen3D {r r' : EuclideanSpace ℝ (Fin 3)} (h : r ≠ r') :
    HasFDerivAt (fun y ↦ laplaceGreen3D y r')
      ((-(4 * Real.pi * ‖r - r'‖ ^ 3)⁻¹) • innerSL ℝ (r - r')) r := by
  rw [show (fun y ↦ laplaceGreen3D y r') = fun y ↦ TauCeti.newtonianKernel 3 (y - r') from
    funext fun y ↦ laplaceGreen3D_eq_newtonianKernel_three y r']
  refine (TauCeti.hasFDerivAt_newtonianKernel_sub 3 (by decide) h).congr_fderiv ?_
  congr 1; rw [volume_real_unitBall_fin_three]
  have hnorm : ‖r - r'‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hrpow : ‖r - r'‖ ^ (-(3 : ℝ)) = (‖r - r'‖ ^ 3)⁻¹ := by
    rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (norm_nonneg (r - r')), Real.rpow_natCast]
  push_cast; rw [hrpow]; field_simp [Real.pi_ne_zero, hnorm]

/-- Fr\'echet derivative of the source map `y' ↦ laplaceGreen3D r y'` at `r'` for `r ≠ r'`. -/
theorem hasFDerivAt_laplaceGreen3D_right {r r' : EuclideanSpace ℝ (Fin 3)} (h : r ≠ r') :
    HasFDerivAt (fun y' ↦ laplaceGreen3D r y')
      (((4 * Real.pi * ‖r - r'‖ ^ 3)⁻¹) • innerSL ℝ (r - r')) r' := by
  rw [show (fun y' ↦ laplaceGreen3D r y') = fun y' ↦ laplaceGreen3D y' r from
    funext (laplaceGreen3D_symm r)]
  refine (hasFDerivAt_laplaceGreen3D h.symm).congr_fderiv ?_; ext v
  simp only [norm_sub_rev r' r, smul_apply, smul_eq_mul, innerSL_apply_apply]
  rw [show ⟪r' - r, v⟫_ℝ = -⟪r - r', v⟫_ℝ by rw [← neg_sub r r', inner_neg_left]]; ring

/-- Source normal derivative kernel
$\partial_{\bm{n}'} G(\bm{r}, \bm{r}') := \frac{\langle \bm{r} - \bm{r}', \bm{n}' \rangle}
{4\pi \|\bm{r} - \bm{r}'\|^3}$ appearing in the double-layer boundary integral operator. -/
def normalDerivLaplaceGreen3D (r r' n' : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪r - r', n'⟫_ℝ / (4 * Real.pi * ‖r - r'‖ ^ 3)

theorem normalDerivLaplaceGreen3D_def (r r' n' : EuclideanSpace ℝ (Fin 3)) :
    normalDerivLaplaceGreen3D r r' n' = ⟪r - r', n'⟫_ℝ / (4 * Real.pi * ‖r - r'‖ ^ 3) := by rfl

@[simp, grind =]
theorem normalDerivLaplaceGreen3D_self (r n' : EuclideanSpace ℝ (Fin 3)) :
    normalDerivLaplaceGreen3D r r n' = 0 := by simp [normalDerivLaplaceGreen3D_def]

/-- For `r ≠ r'`, `normalDerivLaplaceGreen3D r r' n'` is the Fr\'echet derivative of
`y' ↦ laplaceGreen3D r y'` at `r'` applied to the direction `n'`. -/
theorem fderiv_laplaceGreen3D_right_apply {r r' : EuclideanSpace ℝ (Fin 3)} (h : r ≠ r')
    (n' : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y' ↦ laplaceGreen3D r y') r' n' = normalDerivLaplaceGreen3D r r' n' := by
  rw [(hasFDerivAt_laplaceGreen3D_right h).fderiv, normalDerivLaplaceGreen3D_def]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, div_eq_inv_mul]

/-- For `r ≠ r'`, `normalDerivLaplaceGreen3D r r' n'` equals the directional line derivative of
`y' ↦ laplaceGreen3D r y'` at `r'` along `n'`. -/
theorem hasLineDerivAt_laplaceGreen3D_right {r r' : EuclideanSpace ℝ (Fin 3)} (h : r ≠ r')
    (n' : EuclideanSpace ℝ (Fin 3)) :
    HasLineDerivAt ℝ (fun y' ↦ laplaceGreen3D r y')
      (normalDerivLaplaceGreen3D r r' n') r' n' := by
  have hd := (hasFDerivAt_laplaceGreen3D_right h).hasLineDerivAt n'
  rwa [smul_apply, smul_eq_mul, innerSL_apply_apply, ← div_eq_inv_mul,
    ← normalDerivLaplaceGreen3D_def] at hd

/-- Directional derivative identity `lineDeriv ℝ (fun y' ↦ laplaceGreen3D r y') r' n' =
normalDerivLaplaceGreen3D r r' n'` for `r ≠ r'`. -/
theorem lineDeriv_laplaceGreen3D_right {r r' : EuclideanSpace ℝ (Fin 3)} (h : r ≠ r')
    (n' : EuclideanSpace ℝ (Fin 3)) :
    lineDeriv ℝ (fun y' ↦ laplaceGreen3D r y') r' n' = normalDerivLaplaceGreen3D r r' n' :=
  (hasLineDerivAt_laplaceGreen3D_right h n').lineDeriv

/-- Spherical double-layer kernel factorization: for any $\bm{r}, \bm{r}'$ on the Euclidean
sphere $S^2(0, R)$ ($R > 0$) with outward unit normal $\bm{n}' = R^{-1} \bm{r}'$,
$\partial_{\bm{n}'} G(\bm{r}, \bm{r}') = -\frac{1}{2 R} G(\bm{r}, \bm{r}')$. -/
theorem normalDerivLaplaceGreen3D_sphere {R : ℝ} (hR : 0 < R)
    {r r' : EuclideanSpace ℝ (Fin 3)} (hr : r ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hr' : r' ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) R) :
    normalDerivLaplaceGreen3D r r' (R⁻¹ • r') = -(1 / (2 * R)) * laplaceGreen3D r r' := by
  rcases eq_or_ne r r' with rfl | hne
  · simp
  · rw [mem_sphere_zero_iff_norm] at hr hr'
    have hnorm : ‖r - r'‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
    have hsq : ‖r - r'‖ ^ 2 = 2 * (R ^ 2 - ⟪r, r'⟫_ℝ) := by rw [norm_sub_sq_real, hr, hr']; ring
    have hinner : ⟪r - r', R⁻¹ • r'⟫_ℝ = -(1 / (2 * R)) * ‖r - r'‖ ^ 2 := by
      rw [inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq, hr', hsq]
      field_simp [hR.ne']; ring
    rw [normalDerivLaplaceGreen3D_def, laplaceGreen3D_def, hinner]
    field_simp [Real.pi_ne_zero, hnorm, hR.ne']

/-- Off-diagonal pointwise Laplace equation $\Delta_{\bm{r}} G(\bm{r}, \bm{r}') = 0$ for
$\bm{r} \ne \bm{r}'$. -/
theorem laplacian_laplaceGreen3D_eq_zero {r r' : EuclideanSpace ℝ (Fin 3)} (h : r ≠ r') :
    Δ (fun y ↦ laplaceGreen3D y r') r = 0 := by
  rw [show (fun y ↦ laplaceGreen3D y r') = fun y ↦ TauCeti.newtonianKernel 3 (y - r') from
    funext fun y ↦ laplaceGreen3D_eq_newtonianKernel_three y r']
  exact TauCeti.laplacian_newtonianKernel_sub 3 h

/-- For $\bm{r} \ne \bm{r}'$, `y ↦ laplaceGreen3D y r'` is harmonic in a neighborhood of
$\bm{r}$. -/
theorem harmonicAt_laplaceGreen3D {r r' : EuclideanSpace ℝ (Fin 3)} (h : r ≠ r') :
    HarmonicAt (fun y ↦ laplaceGreen3D y r') r := by
  rw [show (fun y ↦ laplaceGreen3D y r') = fun y ↦ TauCeti.newtonianKernel 3 (y - r') from
    funext fun y ↦ laplaceGreen3D_eq_newtonianKernel_three y r']
  exact TauCeti.harmonicAt_newtonianKernel_sub 3 h

/-- The 3D Laplace Green's function with pole at $\bm{r}'$ is harmonic on $\mathbb{R}^3 \setminus
\{\bm{r}'\}$. -/
theorem harmonicOnNhd_laplaceGreen3D (r' : EuclideanSpace ℝ (Fin 3)) :
    HarmonicOnNhd (fun r ↦ laplaceGreen3D r r') ({r'}ᶜ) :=
  fun _ hr ↦ harmonicAt_laplaceGreen3D (mem_compl_singleton_iff.mp hr)

/-- The three-dimensional free-space Newtonian volume potential
$v(\bm{r}) := -\int_{\mathbb{R}^3} f(\bm{r}') G(\bm{r}, \bm{r}')\,\mathrm{d}\bm{r}'$ associated
with the positive-sign Poisson equation $\Delta v = f$. -/
def newtonianPotential3D (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ := -∫ r', f r' * laplaceGreen3D r r'

theorem newtonianPotential3D_def (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    newtonianPotential3D f r = -∫ r', f r' * laplaceGreen3D r r' := by rfl

/-- `newtonianPotential3D f` equals `-(TauCeti.newtonianKernel 3 ⋆ f)`. -/
theorem newtonianPotential3D_eq_neg_newtonianKernel_convolution
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    newtonianPotential3D f = -(TauCeti.newtonianKernel 3 ⋆ f) := by
  funext r; rw [newtonianPotential3D_def, Pi.neg_apply, convolution_lsmul_swap]
  congr 1; refine integral_congr_ae (ae_of_all _ fun r' ↦ ?_)
  dsimp only; rw [laplaceGreen3D_eq_newtonianKernel_three, smul_eq_mul, mul_comm]

/-- If $f \in C^k_c(\mathbb{R}^3)$, then `newtonianPotential3D f` is of class $C^k$ on
$\mathbb{R}^3$. -/
theorem contDiff_newtonianPotential3D {k : ℕ∞} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiff ℝ k f) (hc : HasCompactSupport f) :
    ContDiff ℝ k (newtonianPotential3D f) := by
  rw [newtonianPotential3D_eq_neg_newtonianKernel_convolution]
  exact (TauCeti.contDiff_newtonianKernel_convolution hf hc).neg

/-- **Poisson's equation in 3D.** For every $f \in C^2_c(\mathbb{R}^3)$, the volume potential
`newtonianPotential3D f` satisfies $\Delta(\mathrm{newtonianPotential3D}\, f) = f$ everywhere on
$\mathbb{R}^3$. -/
theorem laplacian_newtonianPotential3D {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) : Δ (newtonianPotential3D f) = f := by
  rw [newtonianPotential3D_eq_neg_newtonianKernel_convolution, laplacian_neg,
    TauCeti.laplacian_newtonianKernel_convolution (by decide) (by decide) hf hc, neg_neg]

/-- For $f \in C^2_c(\mathbb{R}^3)$, `newtonianPotential3D f` is harmonic off `tsupport f`. -/
theorem harmonicOnNhd_newtonianPotential3D {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    HarmonicOnNhd (newtonianPotential3D f) (tsupport f)ᶜ := by
  rw [newtonianPotential3D_eq_neg_newtonianKernel_convolution]
  exact (TauCeti.harmonicOnNhd_newtonianKernel_convolution hf hc).neg

/-- For compactly supported $f$, `newtonianPotential3D f` vanishes at infinity. -/
theorem tendsto_newtonianPotential3D_cocompact {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc : HasCompactSupport f) :
    Tendsto (newtonianPotential3D f) (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
  have h := (TauCeti.tendsto_newtonianKernel_convolution_cocompact (by decide) hc).neg
  rw [neg_zero] at h
  exact h.congr fun r ↦ by
    rw [congrFun (newtonianPotential3D_eq_neg_newtonianKernel_convolution f) r, Pi.neg_apply]

/-- Restricted source density $f_{\Omega_i}(\bm{r}) := (\nabla \cdot \bm{j}(\bm{r}))
\mathbf{1}_{\Omega_i}(\bm{r})$ on the $i$-th compartment $\Omega_i$. -/
def compartmentSource {N : ℕ} (G : NestedHeadGeometry N) (divJ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (i : Fin N) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  divJ r * (G.compartment i).indicator 1 r

theorem compartmentSource_def {N : ℕ} (G : NestedHeadGeometry N)
    (divJ : EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin N) (r : EuclideanSpace ℝ (Fin 3)) :
    compartmentSource G divJ i r = divJ r * (G.compartment i).indicator 1 r := by rfl

@[simp, grind =]
theorem compartmentSource_eq_indicator {N : ℕ} (G : NestedHeadGeometry N)
    (divJ : EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin N) :
    compartmentSource G divJ i = (G.compartment i).indicator divJ := by
  funext r; by_cases hr : r ∈ G.compartment i <;> simp [compartmentSource_def, hr]

@[simp, grind =]
theorem compartmentSource_of_mem {N : ℕ} (G : NestedHeadGeometry N)
    (divJ : EuclideanSpace ℝ (Fin 3) → ℝ) {i : Fin N} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ G.compartment i) :
    compartmentSource G divJ i r = divJ r := by simp [compartmentSource_eq_indicator, hr]

@[simp, grind =]
theorem compartmentSource_of_notMem {N : ℕ} (G : NestedHeadGeometry N)
    (divJ : EuclideanSpace ℝ (Fin 3) → ℝ) {i : Fin N} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∉ G.compartment i) :
    compartmentSource G divJ i r = 0 := by simp [compartmentSource_eq_indicator, hr]

/-- Compartment volume potential $v_{\Omega_i}(\bm{r}) := -\int_{\Omega_i} f_{\Omega_i}(\bm{r}')
G(\bm{r}, \bm{r}')\,\mathrm{d}\bm{r}'$ associated with the $i$-th compartment $\Omega_i$. -/
def compartmentPotential {N : ℕ} (G : NestedHeadGeometry N) (divJ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (i : Fin N) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -∫ r' in G.compartment i, compartmentSource G divJ i r' * laplaceGreen3D r r'

theorem compartmentPotential_def {N : ℕ} (G : NestedHeadGeometry N)
    (divJ : EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin N) (r : EuclideanSpace ℝ (Fin 3)) :
    compartmentPotential G divJ i r =
      -∫ r' in G.compartment i, compartmentSource G divJ i r' * laplaceGreen3D r r' := by rfl

/-- `compartmentPotential G divJ i` equals `newtonianPotential3D (compartmentSource G divJ i)`. -/
theorem compartmentPotential_eq_newtonianPotential3D {N : ℕ} (G : NestedHeadGeometry N)
    (divJ : EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin N) :
    compartmentPotential G divJ i = newtonianPotential3D (compartmentSource G divJ i) := by
  funext r; rw [compartmentPotential_def, newtonianPotential3D_def,
    ← integral_indicator (G.isOpen_compartment i).measurableSet]
  congr 1; refine integral_congr_ae (ae_of_all _ fun r' ↦ ?_)
  by_cases hr' : r' ∈ G.compartment i <;> simp [hr']

/-- Harmonic auxiliary function $u_{\Omega_i}$ of the symmetric formulation: equal to
$V - v_{\Omega_i} / \sigma_i$ in $\Omega_i$ and to $-v_{\Omega_i} / \sigma_i$ outside. -/
def harmonicAuxPotential {N : ℕ} (G : NestedHeadGeometry N) (σ : Fin (N + 1) → ℝ)
    (divJ V : EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin N)
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (G.compartment i).indicator V r - compartmentPotential G divJ i r / σ i.castSucc

theorem harmonicAuxPotential_def {N : ℕ} (G : NestedHeadGeometry N) (σ : Fin (N + 1) → ℝ)
    (divJ V : EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin N) (r : EuclideanSpace ℝ (Fin 3)) :
    harmonicAuxPotential G σ divJ V i r =
      (G.compartment i).indicator V r - compartmentPotential G divJ i r / σ i.castSucc := by rfl

@[simp, grind =]
theorem harmonicAuxPotential_of_mem {N : ℕ} (G : NestedHeadGeometry N) (σ : Fin (N + 1) → ℝ)
    (divJ V : EuclideanSpace ℝ (Fin 3) → ℝ) {i : Fin N} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ G.compartment i) :
    harmonicAuxPotential G σ divJ V i r =
      V r - compartmentPotential G divJ i r / σ i.castSucc := by simp [harmonicAuxPotential_def, hr]

@[simp, grind =]
theorem harmonicAuxPotential_of_notMem {N : ℕ} (G : NestedHeadGeometry N) (σ : Fin (N + 1) → ℝ)
    (divJ V : EuclideanSpace ℝ (Fin 3) → ℝ) {i : Fin N} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∉ G.compartment i) :
    harmonicAuxPotential G σ divJ V i r = -(compartmentPotential G divJ i r / σ i.castSucc) := by
  simp [harmonicAuxPotential_def, hr]

/-- Interior harmonicity of $u_{\Omega_i}$: when `compartmentSource G divJ i` is $C^2_c$ and
$V$ is $C^2$ on $\Omega_i$ solving $\sigma_i \Delta V = f_{\Omega_i}$ on $\Omega_i$
($\sigma_i \ne 0$), `harmonicAuxPotential G σ divJ V i` is harmonic on $\Omega_i$. -/
theorem harmonicOnNhd_harmonicAuxPotential_compartment {N : ℕ} (G : NestedHeadGeometry N)
    (σ : Fin (N + 1) → ℝ) {divJ V : EuclideanSpace ℝ (Fin 3) → ℝ} {i : Fin N}
    (hσ : σ i.castSucc ≠ 0) (hf : ContDiff ℝ 2 (compartmentSource G divJ i))
    (hc : HasCompactSupport (compartmentSource G divJ i))
    (hV : ∀ r ∈ G.compartment i, ContDiffAt ℝ 2 V r)
    (hPDE : ∀ r ∈ G.compartment i, σ i.castSucc * Δ V r = compartmentSource G divJ i r) :
    HarmonicOnNhd (harmonicAuxPotential G σ divJ V i) (G.compartment i) := by
  set v_i := newtonianPotential3D (compartmentSource G divJ i)
  have hv_i : ContDiff ℝ 2 v_i := contDiff_newtonianPotential3D hf hc
  have hΔv_i : Δ v_i = compartmentSource G divJ i := laplacian_newtonianPotential3D hf hc
  set w : EuclideanSpace ℝ (Fin 3) → ℝ := V - (σ i.castSucc)⁻¹ • v_i
  have heq_on : ∀ y ∈ G.compartment i, harmonicAuxPotential G σ divJ V i y = w y := fun y hy ↦ by
    rw [harmonicAuxPotential_of_mem G σ divJ V hy, compartmentPotential_eq_newtonianPotential3D,
      div_eq_inv_mul]; rfl
  intro r hr
  have hmem : G.compartment i ∈ 𝓝 r := (G.isOpen_compartment i).mem_nhds hr
  rw [harmonicAt_congr_nhds (Eventually.mono hmem heq_on)]
  have hsv : ContDiff ℝ 2 ((σ i.castSucc)⁻¹ • v_i) := hv_i.const_smul (σ i.castSucc)⁻¹
  refine ⟨(hV r hr).sub hsv.contDiffAt, ?_⟩
  filter_upwards [hmem] with y hy
  rw [Pi.zero_apply, (hV y hy).laplacian_sub hsv.contDiffAt, laplacian_smul _ hv_i.contDiffAt,
    smul_eq_mul, hΔv_i, ← hPDE y hy, inv_mul_cancel_left₀ hσ, sub_self]

/-- Exterior harmonicity of $u_{\Omega_i}$: when `compartmentSource G divJ i` is $C^2_c$,
`harmonicAuxPotential G σ divJ V i` is harmonic on $(\overline{\Omega}_i)^c$. -/
theorem harmonicOnNhd_harmonicAuxPotential_compl_closure {N : ℕ} (G : NestedHeadGeometry N)
    (σ : Fin (N + 1) → ℝ) (divJ V : EuclideanSpace ℝ (Fin 3) → ℝ) {i : Fin N}
    (hf : ContDiff ℝ 2 (compartmentSource G divJ i))
    (hc : HasCompactSupport (compartmentSource G divJ i)) :
    HarmonicOnNhd (harmonicAuxPotential G σ divJ V i) (closure (G.compartment i))ᶜ := by
  set v_i := newtonianPotential3D (compartmentSource G divJ i)
  have htsupp : tsupport (compartmentSource G divJ i) ⊆ closure (G.compartment i) :=
    closure_minimal (fun x hx ↦ subset_closure (by
      by_contra hxnot; exact hx (compartmentSource_of_notMem G divJ hxnot))) isClosed_closure
  intro r hr
  have hmem : (closure (G.compartment i))ᶜ ∈ 𝓝 r := isClosed_closure.isOpen_compl.mem_nhds hr
  have hev : harmonicAuxPotential G σ divJ V i =ᶠ[𝓝 r] (-(σ i.castSucc)⁻¹) • v_i :=
    Eventually.mono hmem fun y hy ↦ by
      rw [harmonicAuxPotential_of_notMem G σ divJ V (fun h ↦ hy (subset_closure h)),
        compartmentPotential_eq_newtonianPotential3D, Pi.smul_apply, smul_eq_mul]; ring
  rw [harmonicAt_congr_nhds hev]
  exact (harmonicOnNhd_newtonianPotential3D hf hc r fun h ↦ hr (htsupp h)).const_smul

/-- Combined interior and exterior harmonicity of $u_{\Omega_i}$ for any solution of
`IsEEGTransmissionSolution` whose $i$-th compartment source is $C^2_c$ and $\sigma_i \ne 0$. -/
theorem IsEEGTransmissionSolution.harmonicOnNhd_harmonicAuxPotential {N : ℕ}
    {G : NestedHeadGeometry N} {σ : Fin (N + 1) → ℝ}
    {n : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {divJ V : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hBVP : IsEEGTransmissionSolution G σ n divJ V) {i : Fin N} (hσ : σ i.castSucc ≠ 0)
    (hf : ContDiff ℝ 2 (compartmentSource G divJ i))
    (hc : HasCompactSupport (compartmentSource G divJ i)) :
    HarmonicOnNhd (harmonicAuxPotential G σ divJ V i) (G.compartment i) ∧
      HarmonicOnNhd (harmonicAuxPotential G σ divJ V i) (closure (G.compartment i))ᶜ := by
  refine ⟨harmonicOnNhd_harmonicAuxPotential_compartment G σ hσ hf hc
    (hBVP.contDiffAt_compartment i) fun r hr ↦ ?_,
    harmonicOnNhd_harmonicAuxPotential_compl_closure G σ divJ V hf hc⟩
  rw [compartmentSource_of_mem G divJ hr, ← smul_eq_mul]
  exact hBVP.poisson_compartment i r hr

/-! ### Section 2.2 Formalization Note: Refutation of the Unconvolved Volume Potential Formula -/

/-- Unconvolved volume potential $-\int_S f(\bm{r}) G(\bm{r}, \bm{r}')\,\mathrm{d}\bm{r}'$
obtained by evaluating the source density at the field point $\bm{r}$ instead of $\bm{r}'$
(`jcomp-template.tex:244,247`, `arXiv:2211.01967v1`). -/
def unconvolvedVolumePotential (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 3))) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -∫ r' in S, f r * laplaceGreen3D r r'

theorem unconvolvedVolumePotential_def (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 3))) (r : EuclideanSpace ℝ (Fin 3)) :
    unconvolvedVolumePotential f S r = -∫ r' in S, f r * laplaceGreen3D r r' := by rfl

private lemma not_integrable_newtonianKernel_three :
    ¬ Integrable (TauCeti.newtonianKernel 3 : EuclideanSpace ℝ (Fin 3) → ℝ) := by
  intro hint
  let C : ℝ := ∫ x : EuclideanSpace ℝ (Fin 3), ‖TauCeti.newtonianKernel 3 x‖
  let R : ℝ := max 1 (3 * C + 1)
  have hC0 : 0 ≤ C := integral_nonneg fun _ ↦ norm_nonneg _
  have hR1 : 1 ≤ R := le_max_left _ _; have hR0 : 0 < R := by linarith
  let S₀ : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 R \ {0}
  have hvol_S₀ : volume.real S₀ = 4 * Real.pi * R ^ 3 / 3 := by
    rw [Measure.real_def, measure_sdiff_null (measure_singleton 0),
      EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hR0.le, ENNReal.toReal_ofReal (by positivity)]; ring
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (4 * Real.pi * R)⁻¹) S₀ :=
    integrableOn_const (hs := ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne)
  have hle_pt : ∀ x ∈ S₀, (4 * Real.pi * R)⁻¹ ≤ ‖TauCeti.newtonianKernel 3 x‖ := fun x hx ↦ by
    rw [Real.norm_of_nonneg (TauCeti.newtonianKernel_pos 3 (by decide) hx.2).le,
      TauCeti.newtonianKernel_three]
    exact inv_anti₀ (mul_pos (by positivity) (norm_pos_iff.mpr hx.2))
      (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hx.1).le (by positivity))
  have h1 : (4 * Real.pi * R)⁻¹ * volume.real S₀ ≤ ∫ x in S₀, ‖TauCeti.newtonianKernel 3 x‖ := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on hconst_int hint.norm.integrableOn
      (measurableSet_ball.diff (measurableSet_singleton 0)) hle_pt
  have hRC : R ^ 2 / 3 ≤ C :=
    (show (4 * Real.pi * R)⁻¹ * volume.real S₀ = R ^ 2 / 3 by
      rw [hvol_S₀]; field_simp [Real.pi_ne_zero, hR0.ne']) ▸
      h1.trans (setIntegral_le_integral hint.norm (ae_of_all _ fun _ ↦ norm_nonneg _))
  have hR_le_sq : R ≤ R ^ 2 := by nlinarith
  linarith [le_max_right (1 : ℝ) (3 * C + 1)]

/-- **Refutation of the free-space unconvolved volume potential (`jcomp-template.tex:244`,
`arXiv:2211.01967v1`).** Over `S = Set.univ`, for any $f$ with $f(\bm{r}) \ne 0$, the integrand
$\bm{r}' \mapsto f(\bm{r}) G(\bm{r}, \bm{r}')$ of line 244 is not Lebesgue integrable on
$\mathbb{R}^3$. -/
theorem not_integrable_unconvolvedVolumePotential_univ
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} {r : EuclideanSpace ℝ (Fin 3)} (hf : f r ≠ 0) :
    ¬ Integrable (fun r' ↦ f r * laplaceGreen3D r r') := by
  intro hint
  have hgreen : Integrable (fun r' ↦ laplaceGreen3D r r') := by
    simpa [← mul_assoc, inv_mul_cancel₀ hf] using hint.const_mul (f r)⁻¹
  rw [show (fun r' ↦ laplaceGreen3D r r') = fun r' ↦ TauCeti.newtonianKernel 3 (r - r') from
    funext (laplaceGreen3D_eq_newtonianKernel_three r)] at hgreen
  have hmp := (volume : Measure (EuclideanSpace ℝ (Fin 3))).measurePreserving_sub_left r
  exact not_integrable_newtonianKernel_three
    ((hmp.integrable_comp_emb (MeasurableEquiv.subLeft r).measurableEmbedding).mp hgreen)

/-- **Concrete witness for `not_integrable_unconvolvedVolumePotential_univ`**: there exists a
smooth compactly supported bump source $f \in C^\infty_c(\mathbb{R}^3)$ with $f(0) = 1$ for
which the free-space integrand $f(0) G(0, \bm{r}')$ is not integrable on $\mathbb{R}^3$. -/
theorem exists_not_integrable_unconvolvedVolumePotential_univ :
    ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ f 0 = 1 ∧
      ¬ Integrable (fun r' ↦ f 0 * laplaceGreen3D 0 r') := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
  exact ⟨b, b.contDiff, b.hasCompactSupport, hb0,
    not_integrable_unconvolvedVolumePotential_univ (by simp [hb0])⟩

/-- **Refutation of the bounded-compartment unconvolved volume potential
(`jcomp-template.tex:247`, `arXiv:2211.01967v1`).** On $S = \Omega_1 = B(0, 0.087)$ of
`canonicalThreeSphereHead`, a smooth bump source $f(\bm{r}) = \chi(\bm{r})\|\bm{r}\|^2$ supported
inside $B(0, 1/20) \subset \Omega_1$ satisfies $f(0) = 0$, $\nabla f(0) = 0$, $\Delta f(0) = 6$, and
$\Delta(\mathrm{unconvolvedVolumePotential}\,f\,\Omega_1)(0) =
6\bigl(-\int_{\Omega_1} G(0, \bm{r}')\,\mathrm{d}\bm{r}'\bigr) < 0 \ne f(0)$. -/
theorem not_laplacian_unconvolvedVolumePotential_threeSphere :
    ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ canonicalThreeSphereHead.compartment 0 ∧
      Δ (unconvolvedVolumePotential f (canonicalThreeSphereHead.compartment 0)) 0 ≠ f 0 := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
    { rIn := 1 / 40, rOut := 1 / 20, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun r ↦ ‖r‖ ^ 2
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun r ↦ χ r * q r
  let S : Set (EuclideanSpace ℝ (Fin 3)) := canonicalThreeSphereHead.compartment 0
  have hS_eq : S = ball 0 (87 / 1000) := by
    rw [show S = canonicalThreeSphereHead.compartment ⟨0, by decide⟩ by rfl,
      canonicalThreeSphereHead_def, concentricSphericalHead_compartment_zero]; congr 1
  have hclosed_sub : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 20) ⊆ S := fun x hx ↦ by
    rw [hS_eq, mem_ball_zero_iff]; exact (mem_closedBall_zero_iff.mp hx).trans_lt (by norm_num)
  have hf_cont : ContDiff ℝ ∞ f := χ.contDiff.mul (contDiff_norm_sq ℝ)
  have hf_csupp : HasCompactSupport f := χ.hasCompactSupport.mul_right
  have hf_tsupp : tsupport f ⊆ S :=
    (tsupport_mul_subset_left (f := (χ : EuclideanSpace ℝ (Fin 3) → ℝ)) (g := q)).trans
      (χ.tsupport_eq.symm ▸ hclosed_sub)
  have hfq_nhds : f =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 3))] q :=
    Eventually.mono (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 40)) fun r hr ↦ by
      simp [f, χ.one_of_mem_closedBall (ball_subset_closedBall hr)]
  have hf0 : f 0 = 0 := by simp [f, q]
  have hf_grad0 : gradient f 0 = 0 := by
    have hq : fderiv ℝ q 0 = 0 := by
      rw [show q = fun r ↦ ‖r‖ ^ 2 by rfl,
        (hasStrictFDerivAt_norm_sq (0 : EuclideanSpace ℝ (Fin 3))).hasFDerivAt.fderiv]; simp
    simp [gradient, hfq_nhds.fderiv_eq, hq]
  have hf_Δ0 : Δ f 0 = 6 := by
    rw [(InnerProductSpace.laplacian_congr_nhds hfq_nhds).eq_of_nhds,
      TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]; norm_num
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun r ↦ -∫ r' in S, laplaceGreen3D r r'
  have hunconv_eq : unconvolvedVolumePotential f S = fun r ↦ f r * g r := by
    funext r; rw [unconvolvedVolumePotential_def, integral_const_mul]; simp only [g]; ring
  let u : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 (1 / 80)
  let s₀ : Set (EuclideanSpace ℝ (Fin 3)) := S \ ball 0 (1 / 40)
  let k : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 (87 / 1000) \ ball 0 (1 / 40)
  let K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun r r' ↦ (1 - χ r') * laplaceGreen3D r r'
  have hK_cd : ContDiffOn ℝ (2 : ℕ∞) (Function.uncurry K) (u ×ˢ k) := fun p hp ↦ by
    have hp1 : ‖p.1‖ < 1 / 80 := mem_ball_zero_iff.mp hp.1
    have hp2 : 1 / 40 ≤ ‖p.2‖ := by
      simpa [k, Set.mem_sdiff, mem_ball_zero_iff, not_lt] using hp.2.2
    have hdiff_ne : p.1 - p.2 ≠ 0 := fun h0 ↦ by rw [sub_eq_zero.mp h0] at hp1; linarith
    have hG_cd : ContDiffAt ℝ ((2 : ℕ∞) : ℕ∞ω)
        (fun q : EuclideanSpace ℝ (Fin 3) × _ ↦ laplaceGreen3D q.1 q.2) p := by
      simp only [laplaceGreen3D_def, one_div]
      exact ((contDiffAt_const (c := 4 * Real.pi)).mul
        ((contDiffAt_fst.sub contDiffAt_snd).norm ℝ hdiff_ne)).inv
        (mul_ne_zero (by positivity) (norm_ne_zero_iff.mpr hdiff_ne))
    exact ((contDiffAt_const.sub
      ((χ.contDiff (n := (2 : ℕ∞))).contDiffAt.comp p contDiffAt_snd)).mul hG_cd).contDiffWithinAt
  have hparam : ContDiffOn ℝ (2 : ℕ∞) (fun r ↦ ∫ r' in s₀, K r r') u :=
    ContDiffOn.parametric_integral isOpen_ball ((isCompact_closedBall _ _).diff isOpen_ball)
      (fun _ hr' ↦ ⟨ball_subset_closedBall (hS_eq ▸ hr'.1), hr'.2⟩) hK_cd
      ((measure_mono (sdiff_subset.trans (hS_eq.symm ▸ (ball_subset_closedBall :
        ball (0 : EuclideanSpace ℝ (Fin 3)) (87 / 1000) ⊆ closedBall 0 (87 / 1000))))).trans_lt
        measure_closedBall_lt_top).ne
  have hg_split : ∀ r, g r = newtonianPotential3D χ r - ∫ r' in s₀, K r r' := fun r ↦ by
    have hS_int : IntegrableOn (fun r' ↦ laplaceGreen3D r r') S volume := by
      have hmp := (volume : Measure (EuclideanSpace ℝ (Fin 3))).measurePreserving_sub_left r
      have hpre : (fun r' ↦ r - r') ⁻¹' closedBall r (87 / 1000) = closedBall 0 (87 / 1000) := by
        ext r'; simp [dist_eq_norm]
      have hcb := (TauCeti.locallyIntegrable_newtonianKernel 3).integrableOn_isCompact
        (isCompact_closedBall r (87 / 1000))
      rw [← hmp.integrableOn_comp_preimage (MeasurableEquiv.subLeft r).measurableEmbedding,
        hpre] at hcb
      rw [show (fun r' ↦ laplaceGreen3D r r') = fun r' ↦ TauCeti.newtonianKernel 3 (r - r') from
        funext (laplaceGreen3D_eq_newtonianKernel_three r)]
      exact hcb.mono_set (hS_eq ▸ ball_subset_closedBall)
    have hχ_int : IntegrableOn (fun r' ↦ χ r' * laplaceGreen3D r r') S volume :=
      hS_int.integrable.norm.mono'
        (χ.continuous.aestronglyMeasurable.mul hS_int.aestronglyMeasurable) (ae_of_all _ fun r' ↦ by
          rw [norm_mul, Real.norm_of_nonneg χ.nonneg]
          exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one)
    have h1χ_int : IntegrableOn (fun r' ↦ K r r') S volume :=
      (hS_int.sub hχ_int).congr_fun (fun _ _ ↦ by simp only [Pi.sub_apply, K]; ring)
        (hS_eq ▸ measurableSet_ball)
    have hχ_full : ∫ r', χ r' * laplaceGreen3D r r' = ∫ r' in S, χ r' * laplaceGreen3D r r' :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun r' hr' ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hr' (hclosed_sub (χ.tsupport_eq ▸ hm))]
        ).symm
    have h1χ_s₀ : ∫ r' in S, K r r' = ∫ r' in s₀, K r r' :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hS_eq ▸ measurableSet_ball) sdiff_subset
        fun r' hr' ↦ by
          simp [K, χ.one_of_mem_closedBall (ball_subset_closedBall
            (by_contra fun hnot ↦ hr'.2 ⟨hr'.1, hnot⟩ : r' ∈ ball 0 (1 / 40)))]
    have hsum_int : ∫ r' in S, laplaceGreen3D r r' =
        (∫ r' in S, χ r' * laplaceGreen3D r r') + ∫ r' in S, K r r' := by
      rw [← integral_add hχ_int h1χ_int]; refine setIntegral_congr_fun (hS_eq ▸ measurableSet_ball)
        fun _ _ ↦ by simp only [K]; ring
    rw [show g r = -∫ r' in S, laplaceGreen3D r r' by rfl, hsum_int, ← hχ_full, h1χ_s₀,
      newtonianPotential3D_def]; ring
  have hg_cd : ContDiffAt ℝ 2 g 0 := by
    rw [show g = fun r ↦ newtonianPotential3D χ r - ∫ r' in s₀, K r r' from funext hg_split]
    exact (contDiff_newtonianPotential3D (χ.contDiff (n := (2 : ℕ∞)))
      χ.hasCompactSupport).contDiffAt.sub
      ((hparam.of_le (by simp)).contDiffAt (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 80)))
  have hg0_neg : g 0 < 0 := by
    have hint_S : IntegrableOn (fun r' ↦ laplaceGreen3D 0 r') S volume := by
      rw [show (fun r' : EuclideanSpace ℝ (Fin 3) ↦ laplaceGreen3D 0 r') =
        TauCeti.newtonianKernel 3 from funext fun r' ↦ by
          rw [laplaceGreen3D_eq_newtonianKernel_three, TauCeti.newtonianKernel_sub_comm, sub_zero]]
      exact ((TauCeti.locallyIntegrable_newtonianKernel 3).integrableOn_isCompact
        (isCompact_closedBall 0 (87 / 1000))).mono_set (hS_eq ▸ ball_subset_closedBall)
    have hnonneg : 0 ≤ᵐ[volume.restrict S] fun r' ↦ laplaceGreen3D 0 r' := ae_of_all _ fun r' ↦ by
      rcases eq_or_ne 0 r' with rfl | hne <;> [simp; exact (laplaceGreen3D_pos hne).le]
    have hpos_int : 0 < ∫ r' in S, laplaceGreen3D 0 r' := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint_S]
      refine lt_of_lt_of_le ?_ (measure_mono (s := S \ {0}) fun r' hr' ↦
        ⟨(laplaceGreen3D_pos fun h ↦ hr'.2 h.symm).ne', hr'.1⟩)
      rw [measure_sdiff_null (measure_singleton 0), hS_eq]
      exact Metric.measure_ball_pos volume 0 (by norm_num)
    simpa [g] using hpos_int
  have hΔ_prod : Δ (unconvolvedVolumePotential f S) 0 = 6 * g 0 := by
    rw [hunconv_eq, (hf_cont.of_le (by simp)).contDiffAt.laplacian_fun_mul hg_cd,
      hf0, hf_grad0, hf_Δ0]; simp [mul_comm]
  refine ⟨f, hf_cont, hf_csupp, hf_tsupp, ?_⟩
  rw [hΔ_prod, hf0]; linarith

end Papers.arxiv_2211_01967

end
