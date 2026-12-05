module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Marsic, Christophe Geuzaine,
   Herbert De Gersem, "Transmission operators for the non-overlapping Schwarz method for solving
   Helmholtz problems in rectangular cavities", arXiv:2205.06518,
   https://arxiv.org/abs/2205.06518v2, DOI: https://doi.org/10.1016/j.camwa.2023.02.019. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.NumericalAnalysis.Approximation.PadeCotangent.MittagLeffler
public import PaperLib.NumericalAnalysis.Approximation.PadeCotangent.PoleConvergence
public import PaperLib.NumericalAnalysis.Approximation.PadeCotangent.Polynomials
public import Papers.arxiv_2205_06518.DirichletToNeumann

/-!
# Multi-Subdomain One-Dimensional Partitions and Neumann Cavity Transmission Conditions

This module formalizes Section 5 (`Generalizations`) and the uniform multi-subdomain wall-distance
geometry of Section 7.2 from N. Marsic, C. Geuzaine, and H. De Gersem, *Transmission operators for
the non-overlapping Schwarz method for solving Helmholtz problems in rectangular cavities*
(`arXiv:2205.06518v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_06518.SubdomainPartition`,
  `Papers.arxiv_2205_06518.uniformSubdomainPartition`,
  `Papers.arxiv_2205_06518.twoSubdomainPartition`,
  `Papers.arxiv_2205_06518.SubdomainPartition.subdomain`,
  `Papers.arxiv_2205_06518.SubdomainPartition.width`,
  `Papers.arxiv_2205_06518.SubdomainPartition.sum_width`,
  `Papers.arxiv_2205_06518.SubdomainPartition.iUnion_subdomain`,
  `Papers.arxiv_2205_06518.SubdomainPartition.subdomain_inter_succ`: horizontal strip partition of
  $[-\ell/2, \ell/2] \times [0, h]$ into $D$ non-overlapping subdomains with uniform and
  two-subdomain instantiations, telescoping width sum, cavity union, and adjacent interface lines.
* `Papers.arxiv_2205_06518.SubdomainPartition.leftWallDist`,
  `Papers.arxiv_2205_06518.SubdomainPartition.rightWallDist`,
  `Papers.arxiv_2205_06518.SubdomainPartition.leftWallDist_add_rightWallDist`,
  `Papers.arxiv_2205_06518.SubdomainPartition.leftWallDist_eq_sum_width`,
  `Papers.arxiv_2205_06518.SubdomainPartition.rightWallDist_eq_sum_width`,
  `Papers.arxiv_2205_06518.SubdomainPartition.rightWallDist_three_zero`,
  `Papers.arxiv_2205_06518.SubdomainPartition.leftWallDist_three_one`,
  `Papers.arxiv_2205_06518.uniformSubdomainPartition_leftWallDist`,
  `Papers.arxiv_2205_06518.uniformSubdomainPartition_rightWallDist`,
  `Papers.arxiv_2205_06518.uniformSubdomainPartition_eight_max_wallDist`: reflecting-wall
  distances
  $\ell_{ji}$, cumulative subdomain-width formulas, $D = 2$ and $D = 3$ specializations, and
  uniform $D$-subdomain wall-distance bounds attaining $(7/8)\ell$ at $D = 8$.
* `Papers.arxiv_2205_06518.neumannCavityDtNSymbol`,
  `Papers.arxiv_2205_06518.neumannCavityDtNSymbol01`,
  `Papers.arxiv_2205_06518.neumannCavityDtNSymbol10`,
  `Papers.arxiv_2205_06518.neumannCavityDtNOp`,
  `Papers.arxiv_2205_06518.neumannCavityDtNOp01`,
  `Papers.arxiv_2205_06518.neumannCavityDtNOp10`,
  `Papers.arxiv_2205_06518.ofReal_neumannCavityDtNSymbol_eq_modeExponent_mul_tanh`,
  `Papers.arxiv_2205_06518.IsSubdomainNeumannNonResonant`,
  `Papers.arxiv_2205_06518.cavityDtNSymbol_mul_neumannCavityDtNSymbol`: hard-wall cavity DtN
  Fourier
  symbol $\lambda_{ij}^{\mathrm{c,dtn,neumann}}(s)$, unified complex $\alpha(s)\tanh(\alpha(s) L)$
  identity across all three frequency regimes, transverse sine-mode operators, subdomain Neumann
  non-resonance, and Dirichlet–Neumann DtN product duality.
* `eq_mul_cosh_div_cosh_of_isModeHelmholtzODE_of_derivWithin_left_eq_zero`,
  `derivWithin_right_of_isModeHelmholtzODE_of_derivWithin_left_eq_zero`,
  `eq_mul_cosh_div_cosh_of_isModeHelmholtzODE_of_derivWithin_right_eq_zero`,
  `derivWithin_left_of_isModeHelmholtzODE_of_derivWithin_right_eq_zero`,
  `IsNeumannFourierModeSchwarzStep`, `neumannSchwarzNumer`, `neumannSchwarzDenom`,
  `neumannSchwarzConvFactorSq`, `IsNeumannFourierModeSchwarzStep.two_step_convFactorSq`,
  `IsNeumannFourierModeSchwarzStep.eq_zero_of_two_step_neumannCavityDtNSymbol`:
  hard-wall 1D Helmholtz mode profiles, endpoint DtN identities, two-step non-overlapping Schwarz
  convergence factor, and exact two-step nilpotency of the optimal Neumann DtN symbol.
* `neumannCavityOO0Symbol`, `neumannCavityMLSymbol`,
  `neumannCavityDtNSymbol_eq_two_div_mul_tsum`, `tendsto_neumannCavityMLSymbol`,
  `neumannCavityPadeSymbol`, `neumannCavityPadeSymbol_eq_neg_inv_mul_lambertTanContFract_convs`,
  `tendsto_neumannCavityPadeSymbol`: zeroth-order, truncated Mittag-Leffler, and Lambert–Padé
  rational localizations of the Neumann cavity DtN symbol with three-regime pointwise convergence.

## Source correspondence

* `\label{sec:generalization}`, `\label{fig:domain:lij}`
  (`ddm.tex:994–1031, 1650–1660`): `SubdomainPartition`, `uniformSubdomainPartition`,
  `twoSubdomainPartition`, `SubdomainPartition.subdomain`, `SubdomainPartition.width`,
  `SubdomainPartition.sum_width`, `SubdomainPartition.iUnion_subdomain`,
  `SubdomainPartition.subdomain_inter_succ`, `SubdomainPartition.leftWallDist`,
  `SubdomainPartition.rightWallDist`, `SubdomainPartition.leftWallDist_add_rightWallDist`,
  `SubdomainPartition.leftWallDist_eq_sum_width`, `SubdomainPartition.rightWallDist_eq_sum_width`,
  `SubdomainPartition.rightWallDist_three_zero`, `SubdomainPartition.leftWallDist_three_one`,
  `uniformSubdomainPartition_leftWallDist`, `uniformSubdomainPartition_rightWallDist`,
  `uniformSubdomainPartition_eight_max_wallDist`.
* `\label{eq:close:lambda:dtn:neumann}` (`ddm.tex:1033–1056`): `neumannCavityDtNSymbol`,
  `neumannCavityDtNSymbol01`, `neumannCavityDtNSymbol10`, `neumannCavityDtNOp`,
  `ofReal_neumannCavityDtNSymbol_eq_modeExponent_mul_tanh`, `IsSubdomainNeumannNonResonant`,
  `cavityDtNSymbol_mul_neumannCavityDtNSymbol`,
  `derivWithin_right_of_isModeHelmholtzODE_of_derivWithin_left_eq_zero`,
  `derivWithin_left_of_isModeHelmholtzODE_of_derivWithin_right_eq_zero`,
  `IsNeumannFourierModeSchwarzStep.two_step_convFactorSq`,
  `IsNeumannFourierModeSchwarzStep.eq_zero_of_two_step_neumannCavityDtNSymbol`.
* `\label{eq:closed:ml:tan}`, `\label{eq:closed:pade:tan:cfrac}` (`ddm.tex:1057–1077`):
  `Papers.arxiv_2205_06518.neumannCavityOO0Symbol`,
  `Papers.arxiv_2205_06518.neumannCavityDtNSymbol_zero_right`,
  `Papers.arxiv_2205_06518.neumannCavityMLSymbol`,
  `Papers.arxiv_2205_06518.neumannCavityDtNSymbol_eq_two_div_mul_tsum`,
  `Papers.arxiv_2205_06518.tendsto_neumannCavityMLSymbol`,
  `Papers.arxiv_2205_06518.neumannCavityPadeSymbol`,
  `Papers.arxiv_2205_06518.neumannCavityPadeSymbol_eq_neg_inv_mul_lambertTanContFract_convs`,
  `Papers.arxiv_2205_06518.tendsto_neumannCavityPadeSymbol`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_06518

open Filter Set
open scoped Nat Polynomial Real Topology

/-! ### 1. One-dimensional partitioning into $D$ subdomains -/

section MultiSubdomainPartition

/-- One-dimensional horizontal partition of $[-\ell/2, \ell/2]$ into $D$ non-overlapping strips
determined by strictly increasing interface nodes
$-\ell/2 = x_0 < x_1 < \dots < x_D = \ell/2$. -/
@[ext] structure SubdomainPartition (ℓ : ℝ) (D : ℕ) where
  /-- Ordered horizontal coordinates $x_0, \dots, x_D$ of the partition nodes. -/
  node : Fin (D + 1) → ℝ
  /-- Leftmost node at the left reflecting wall $x_0 = -\ell/2$. -/
  node_zero : node 0 = -ℓ / 2
  /-- Rightmost node at the right reflecting wall $x_D = \ell/2$. -/
  node_last : node (Fin.last D) = ℓ / 2
  /-- Strict monotonicity $x_0 < x_1 < \dots < x_D$ of the partition nodes. -/
  strictMono_node : StrictMono node

attribute [simp, grind =] SubdomainPartition.node_zero SubdomainPartition.node_last

namespace SubdomainPartition

section GeneralD

variable {ℓ : ℝ} {D : ℕ} (P : SubdomainPartition ℓ D)

/-- Every `SubdomainPartition ℓ D` forces $\ell \ge 0$. -/
theorem length_nonneg (P : SubdomainPartition ℓ D) : 0 ≤ ℓ := by
  have hle : P.node 0 ≤ P.node (Fin.last D) := P.strictMono_node.monotone (Fin.zero_le _)
  rw [P.node_zero, P.node_last] at hle; linarith

/-- Every `SubdomainPartition ℓ D` with $D > 0$ forces $\ell > 0$. -/
theorem length_pos (P : SubdomainPartition ℓ D) (hD : 0 < D) : 0 < ℓ := by
  have hlt : P.node 0 < P.node (Fin.last D) := P.strictMono_node (Fin.lt_def.mpr hD)
  rw [P.node_zero, P.node_last] at hlt; linarith

/-- Lower bound $-\ell/2 \le x_j$ for every partition node. -/
theorem neg_half_le_node (j : Fin (D + 1)) : -ℓ / 2 ≤ P.node j := by
  rw [← P.node_zero]; exact P.strictMono_node.monotone (Fin.zero_le j)

/-- Upper bound $x_j \le \ell/2$ for every partition node. -/
theorem node_le_half (j : Fin (D + 1)) : P.node j ≤ ℓ / 2 := by
  rw [← P.node_last]; exact P.strictMono_node.monotone (Fin.le_last j)

/-- The $i$-th closed rectangular subdomain $\Omega_i = [x_i, x_{i+1}] \times [0, h]$. -/
def subdomain (h : ℝ) (i : Fin D) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | P.node i.castSucc ≤ q 0 ∧ q 0 ≤ P.node i.succ ∧ 0 ≤ q 1 ∧ q 1 ≤ h}

/-- Definitional expansion of `SubdomainPartition.subdomain`. -/
theorem subdomain_def (h : ℝ) (i : Fin D) :
    P.subdomain h i =
      {q | P.node i.castSucc ≤ q 0 ∧ q 0 ≤ P.node i.succ ∧ 0 ≤ q 1 ∧ q 1 ≤ h} := rfl

@[simp, grind =] theorem mem_subdomain_iff (h : ℝ) (i : Fin D) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ P.subdomain h i ↔
      P.node i.castSucc ≤ q 0 ∧ q 0 ≤ P.node i.succ ∧ 0 ≤ q 1 ∧ q 1 ≤ h := Iff.rfl

/-- Every closed strip `P.subdomain h i` is closed in $\mathbb{R}^2$. -/
theorem isClosed_subdomain (h : ℝ) (i : Fin D) : IsClosed (P.subdomain h i) := by
  have hc0 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) := PiLp.continuous_apply 2 _ 1
  exact (isClosed_le continuous_const hc0).inter ((isClosed_le hc0 continuous_const).inter
    ((isClosed_le continuous_const hc1).inter (isClosed_le hc1 continuous_const)))

/-- Horizontal width $x_{i+1} - x_i$ of the $i$-th subdomain $\Omega_i$. -/
def width (i : Fin D) : ℝ := P.node i.succ - P.node i.castSucc

/-- Definitional expansion of `SubdomainPartition.width`. -/
theorem width_def (i : Fin D) : P.width i = P.node i.succ - P.node i.castSucc := rfl

/-- Every subdomain width `P.width i` is strictly positive. -/
theorem width_pos (i : Fin D) : 0 < P.width i :=
  sub_pos.mpr (P.strictMono_node Fin.castSucc_lt_succ)

private lemma sum_width_filter_lt {m : ℕ} (hm : m ≤ D) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin D ↦ r.val < m), P.width r =
      P.node ⟨m, Nat.lt_succ_of_le hm⟩ - P.node 0 := by
  let g : ℕ → ℝ := fun k ↦ if hk : k < D + 1 then P.node ⟨k, hk⟩ else 0
  have hbij : ∑ r ∈ Finset.univ.filter (fun r : Fin D ↦ r.val < m), P.width r =
      ∑ k ∈ Finset.range m, (g (k + 1) - g k) := by
    refine Finset.sum_bij (fun r _ ↦ r.val)
      (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      fun r hr ↦ ?_
    have hrm : r.val < m := (Finset.mem_filter.mp hr).2
    simp only [width_def, g, dite_eq_left (by omega : r.val + 1 < D + 1),
      dite_eq_left (by omega : r.val < D + 1)]
    rfl
  rw [hbij, Finset.sum_range_sub g m]
  simp only [g, dite_eq_left (Nat.lt_succ_of_le hm), dite_eq_left (Nat.zero_lt_succ D)]
  rfl

/-- The subdomain widths sum to the total cavity length: $\sum_{i=0}^{D-1} (x_{i+1} - x_i) = \ell$.
-/
@[simp] theorem sum_width : ∑ i : Fin D, P.width i = ℓ := by
  have hall : Finset.univ.filter (fun r : Fin D ↦ r.val < D) = Finset.univ :=
    Finset.filter_true_of_mem fun r _ ↦ r.isLt
  have h := P.sum_width_filter_lt (le_rfl : D ≤ D)
  have hlast : (⟨D, Nat.lt_succ_self D⟩ : Fin (D + 1)) = Fin.last D := rfl
  rw [hall, hlast, P.node_last, P.node_zero] at h; linarith

/-- For $D > 0$, $\bigcup_{i=0}^{D-1} \Omega_i$ equals the closed cavity $\Omega$. -/
theorem iUnion_subdomain (h : ℝ) (hD : 0 < D) :
    (⋃ i : Fin D, P.subdomain h i) = cavityDomain ℓ h := by
  ext q
  simp only [mem_iUnion, mem_subdomain_iff, mem_cavityDomain_iff]
  refine ⟨fun ⟨i, hlo, hhi, hy0, hyh⟩ ↦
    ⟨(P.neg_half_le_node i.castSucc).trans hlo, hhi.trans (P.node_le_half i.succ), hy0, hyh⟩,
    fun ⟨hx_lo, hx_hi, hy0, hyh⟩ ↦ ?_⟩
  let S : Finset (Fin D) := Finset.univ.filter (fun i : Fin D ↦ P.node i.castSucc ≤ q 0)
  have h0_mem : (⟨0, hD⟩ : Fin D) ∈ S := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    have hcast : (⟨0, hD⟩ : Fin D).castSucc = 0 := rfl
    rwa [hcast, P.node_zero]
  let imax : Fin D := S.max' ⟨⟨0, hD⟩, h0_mem⟩
  refine ⟨imax, (Finset.mem_filter.mp (S.max'_mem _)).2, ?_, hy0, hyh⟩
  by_cases htop : imax.val + 1 = D
  · have hsucc : imax.succ = Fin.last D := Fin.ext htop
    rwa [hsucc, P.node_last]
  · let inext : Fin D := ⟨imax.val + 1, by omega⟩
    have hnot : inext ∉ S := fun hmem ↦
      absurd (Fin.le_def.mp (S.le_max' inext hmem)) (by dsimp [inext]; omega)
    have hgt : q 0 < P.node inext.castSucc :=
      lt_of_not_ge fun hle ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    exact hgt.le

/-- The intersection $\Omega_i \cap \Omega_{i+1}$ of adjacent subdomains is $\{x_{i+1}\} \times
[0, h]$. -/
theorem subdomain_inter_succ (h : ℝ) (i : Fin (D - 1)) :
    P.subdomain h ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le D 1)⟩ ∩
        P.subdomain h ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ =
      {q | q 0 = P.node ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le D 1))⟩ ∧
        0 ≤ q 1 ∧ q 1 ≤ h} := by
  let i₀ : Fin D := ⟨i.val, by omega⟩
  let i₁ : Fin D := ⟨i.val + 1, by omega⟩
  have hmid : i₀.succ = (⟨i.val + 1, by omega⟩ : Fin (D + 1)) := rfl
  have hmid' : i₁.castSucc = (⟨i.val + 1, by omega⟩ : Fin (D + 1)) := rfl
  ext q
  simp only [mem_inter_iff, mem_subdomain_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨_, hhi, hy0, hyh⟩, ⟨hlo, _, _, _⟩⟩ ↦ ?_, fun ⟨hq0, hy0, hyh⟩ ↦ ?_⟩
  · rw [hmid] at hhi; rw [hmid'] at hlo; exact ⟨le_antisymm hhi hlo, hy0, hyh⟩
  · rw [hq0]
    refine ⟨⟨?_, le_rfl, hy0, hyh⟩, ⟨le_rfl, ?_, hy0, hyh⟩⟩
    · rw [← hmid]; exact (P.strictMono_node (Fin.castSucc_lt_succ (i := i₀))).le
    · rw [← hmid']; exact (P.strictMono_node (Fin.castSucc_lt_succ (i := i₁))).le

/-- Non-adjacent subdomains ($i + 1 < j$) are pairwise disjoint. -/
theorem subdomain_inter_eq_empty_of_lt (h : ℝ) {i j : Fin D} (hij : i.val + 1 < j.val) :
    P.subdomain h i ∩ P.subdomain h j = ∅ := by
  ext q
  simp only [mem_inter_iff, mem_subdomain_iff, mem_empty_iff_false, iff_false]
  rintro ⟨⟨_, hhi, _, _⟩, ⟨hlo, _, _, _⟩⟩
  linarith [P.strictMono_node (Fin.lt_def.mpr hij : i.succ < j.castSucc)]

/-- Distance $\ell_{i+1, i} = \ell/2 - x_{i+1}$ from internal interface $\Sigma_{i, i+1}$ to the
right reflecting wall $\Gamma_r$ in direction $+\mathbf{n}_{i, i+1}$. -/
def rightWallDist (i : Fin (D - 1)) : ℝ :=
  ℓ / 2 - P.node ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le D 1))⟩

/-- Definitional expansion of `SubdomainPartition.rightWallDist`. -/
theorem rightWallDist_def (i : Fin (D - 1)) :
    P.rightWallDist i =
      ℓ / 2 - P.node ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le D 1))⟩ :=
  rfl

/-- Distance $\ell_{i, i+1} = x_{i+1} - (-\ell/2)$ from internal interface $\Sigma_{i+1, i}$ to the
left reflecting wall $\Gamma_l$ in direction $\mathbf{n}_{i+1, i} = -\mathbf{n}_{i, i+1}$. -/
def leftWallDist (i : Fin (D - 1)) : ℝ :=
  P.node ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le D 1))⟩ - (-ℓ / 2)

/-- Definitional expansion of `SubdomainPartition.leftWallDist`. -/
theorem leftWallDist_def (i : Fin (D - 1)) :
    P.leftWallDist i =
      P.node ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le D 1))⟩ -
        (-ℓ / 2) := rfl

/-- Strict positivity of `P.leftWallDist i` at every internal interface. -/
theorem leftWallDist_pos (i : Fin (D - 1)) : 0 < P.leftWallDist i := by
  rw [leftWallDist_def, ← P.node_zero, sub_pos]
  exact P.strictMono_node (Fin.lt_def.mpr (Nat.succ_pos i.val))

/-- Strict positivity of `P.rightWallDist i` at every internal interface. -/
theorem rightWallDist_pos (i : Fin (D - 1)) : 0 < P.rightWallDist i := by
  rw [rightWallDist_def, ← P.node_last, sub_pos]
  exact P.strictMono_node (Fin.lt_def.mpr (by change i.val + 1 < D; omega))

@[simp] theorem leftWallDist_add_rightWallDist (i : Fin (D - 1)) :
    P.leftWallDist i + P.rightWallDist i = ℓ := by
  rw [leftWallDist_def, rightWallDist_def]; ring

/-- Strict upper bound `P.leftWallDist i < ℓ` at every internal interface. -/
theorem leftWallDist_lt (i : Fin (D - 1)) : P.leftWallDist i < ℓ := by
  linarith [P.leftWallDist_add_rightWallDist i, P.rightWallDist_pos i]

/-- Strict upper bound `P.rightWallDist i < ℓ` at every internal interface. -/
theorem rightWallDist_lt (i : Fin (D - 1)) : P.rightWallDist i < ℓ := by
  linarith [P.leftWallDist_add_rightWallDist i, P.leftWallDist_pos i]

/-- Cumulative subdomain-width formula $\ell_{i, i+1} = \sum_{r \le i} \mathrm{width}(\Omega_r)$. -/
theorem leftWallDist_eq_sum_width (i : Fin (D - 1)) :
    P.leftWallDist i =
      ∑ r ∈ Finset.univ.filter (fun r : Fin D ↦ r.val ≤ i.val), P.width r := by
  have hflt : Finset.univ.filter (fun r : Fin D ↦ r.val ≤ i.val) =
      Finset.univ.filter (fun r : Fin D ↦ r.val < i.val + 1) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hflt, P.sum_width_filter_lt (by omega : i.val + 1 ≤ D), P.node_zero, leftWallDist_def]

/-- Cumulative subdomain-width formula $\ell_{i+1, i} = \sum_{r > i} \mathrm{width}(\Omega_r)$. -/
theorem rightWallDist_eq_sum_width (i : Fin (D - 1)) :
    P.rightWallDist i =
      ∑ r ∈ Finset.univ.filter (fun r : Fin D ↦ i.val < r.val), P.width r := by
  have hnot : Finset.univ.filter (fun r : Fin D ↦ i.val < r.val) =
      Finset.univ.filter (fun r : Fin D ↦ ¬ r.val ≤ i.val) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun r : Fin D ↦ r.val ≤ i.val) (f := P.width)
  rw [← P.leftWallDist_eq_sum_width i, P.sum_width, ← hnot] at hsplit
  linarith [P.leftWallDist_add_rightWallDist i, hsplit]

end GeneralD

section ThreeSubdomains

variable {ℓ : ℝ} (P : SubdomainPartition ℓ 3)

/-- Three-subdomain specialization ($D = 3$) at $\Sigma_{01}$: $\ell_{10} = \mathrm{width}(\Omega_1)
+ \mathrm{width}(\Omega_2)$. -/
theorem rightWallDist_three_zero : P.rightWallDist ⟨0, by decide⟩ = P.width 1 + P.width 2 := by
  rw [P.rightWallDist_eq_sum_width]
  have hset : Finset.univ.filter (fun r : Fin 3 ↦ 0 < r.val) = {1, 2} := by decide
  rw [hset, Finset.sum_pair (by decide)]

/-- Three-subdomain specialization ($D = 3$) at $\Sigma_{21}$: $\ell_{12} = \mathrm{width}(\Omega_0)
+ \mathrm{width}(\Omega_1)$. -/
theorem leftWallDist_three_one : P.leftWallDist ⟨1, by decide⟩ = P.width 0 + P.width 1 := by
  rw [P.leftWallDist_eq_sum_width]
  have hset : Finset.univ.filter (fun r : Fin 3 ↦ r.val ≤ 1) = {0, 1} := by decide
  rw [hset, Finset.sum_pair (by decide)]

/-- Three-subdomain specialization ($D = 3$) at $\Sigma_{10}$: $\ell_{01} =
\mathrm{width}(\Omega_0)$. -/
theorem leftWallDist_three_zero : P.leftWallDist ⟨0, by decide⟩ = P.width 0 := by
  rw [P.leftWallDist_eq_sum_width]
  have hset : Finset.univ.filter (fun r : Fin 3 ↦ r.val ≤ 0) = {0} := by decide
  rw [hset, Finset.sum_singleton]

/-- Three-subdomain specialization ($D = 3$) at $\Sigma_{12}$: $\ell_{21} =
\mathrm{width}(\Omega_2)$. -/
theorem rightWallDist_three_one : P.rightWallDist ⟨1, by decide⟩ = P.width 2 := by
  rw [P.rightWallDist_eq_sum_width]
  have hset : Finset.univ.filter (fun r : Fin 3 ↦ 1 < r.val) = {2} := by decide
  rw [hset, Finset.sum_singleton]

end ThreeSubdomains

end SubdomainPartition

/-- Uniform horizontal partition of $[-\ell/2, \ell/2]$ into $D > 0$ equal-width subdomains for
$\ell > 0$, with nodes $x_j = -\ell/2 + (j / D)\ell$. -/
def uniformSubdomainPartition (ℓ : ℝ) (D : ℕ) (hℓ : 0 < ℓ) (hD : 0 < D) :
    SubdomainPartition ℓ D where
  node j := -ℓ / 2 + (j.val : ℝ) / (D : ℝ) * ℓ
  node_zero := by simp
  node_last := by
    have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    change -ℓ / 2 + (D : ℝ) / (D : ℝ) * ℓ = ℓ / 2
    rw [div_self hD0, one_mul]; ring
  strictMono_node a b hab := by
    have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    have habR : (a.val : ℝ) < b.val := Nat.cast_lt.mpr (Fin.lt_def.mp hab)
    linarith [mul_lt_mul_of_pos_right (div_lt_div_of_pos_right habR hD_pos) hℓ]

@[simp, grind =] theorem uniformSubdomainPartition_node (ℓ : ℝ) (D : ℕ) (hℓ : 0 < ℓ) (hD : 0 < D)
    (j : Fin (D + 1)) :
    (uniformSubdomainPartition ℓ D hℓ hD).node j = -ℓ / 2 + (j.val : ℝ) / (D : ℝ) * ℓ := rfl

@[simp] theorem uniformSubdomainPartition_width (ℓ : ℝ) (D : ℕ) (hℓ : 0 < ℓ) (hD : 0 < D)
    (i : Fin D) :
    (uniformSubdomainPartition ℓ D hℓ hD).width i = ℓ / (D : ℝ) := by
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [SubdomainPartition.width_def, uniformSubdomainPartition_node, uniformSubdomainPartition_node]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  field_simp [hD0]; ring

/-- Left reflecting-wall distance $\ell_{i, i+1} = ((i + 1) / D)\ell$ in
`uniformSubdomainPartition`. -/
theorem uniformSubdomainPartition_leftWallDist (ℓ : ℝ) (D : ℕ) (hℓ : 0 < ℓ) (hD : 0 < D)
    (i : Fin (D - 1)) :
    (uniformSubdomainPartition ℓ D hℓ hD).leftWallDist i =
      ((i.val + 1 : ℕ) : ℝ) / (D : ℝ) * ℓ := by
  rw [SubdomainPartition.leftWallDist_def, uniformSubdomainPartition_node]; ring

/-- Right reflecting-wall distance $\ell_{i+1, i} = ((D - 1 - i) / D)\ell$ in
`uniformSubdomainPartition`. -/
theorem uniformSubdomainPartition_rightWallDist (ℓ : ℝ) (D : ℕ) (hℓ : 0 < ℓ) (hD : 0 < D)
    (i : Fin (D - 1)) :
    (uniformSubdomainPartition ℓ D hℓ hD).rightWallDist i =
      ((D - 1 - i.val : ℕ) : ℝ) / (D : ℝ) * ℓ := by
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hsub : ((D - 1 - i.val : ℕ) : ℝ) = (D : ℝ) - ((i.val + 1 : ℕ) : ℝ) := by
    rw [show D - 1 - i.val = D - (i.val + 1) by omega, Nat.cast_sub (by omega : i.val + 1 ≤ D)]
  rw [SubdomainPartition.rightWallDist_def, uniformSubdomainPartition_node, hsub]
  change ℓ / 2 - (-ℓ / 2 + ((i.val + 1 : ℕ) : ℝ) / (D : ℝ) * ℓ) = _
  field_simp [hD0]; ring

/-- Upper bound $\ell_{i, i+1} \le ((D - 1) / D)\ell$ on all left wall distances of
`uniformSubdomainPartition`. -/
theorem uniformSubdomainPartition_leftWallDist_le (ℓ : ℝ) (D : ℕ) (hℓ : 0 < ℓ) (hD : 0 < D)
    (i : Fin (D - 1)) :
    (uniformSubdomainPartition ℓ D hℓ hD).leftWallDist i ≤
      ((D - 1 : ℕ) : ℝ) / (D : ℝ) * ℓ := by
  rw [uniformSubdomainPartition_leftWallDist]
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hD_pos.le) hℓ.le

/-- Upper bound $\ell_{i+1, i} \le ((D - 1) / D)\ell$ on all right wall distances of
`uniformSubdomainPartition`. -/
theorem uniformSubdomainPartition_rightWallDist_le (ℓ : ℝ) (D : ℕ) (hℓ : 0 < ℓ) (hD : 0 < D)
    (i : Fin (D - 1)) :
    (uniformSubdomainPartition ℓ D hℓ hD).rightWallDist i ≤
      ((D - 1 : ℕ) : ℝ) / (D : ℝ) * ℓ := by
  rw [uniformSubdomainPartition_rightWallDist]
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hD_pos.le) hℓ.le

/-- For $D \ge 2$, `rightWallDist` attains $((D - 1) / D)\ell$ at $i = 0$. -/
theorem uniformSubdomainPartition_rightWallDist_zero (ℓ : ℝ) {D : ℕ} (hℓ : 0 < ℓ) (hD2 : 2 ≤ D) :
    (uniformSubdomainPartition ℓ D hℓ (by omega)).rightWallDist ⟨0, by omega⟩ =
      ((D - 1 : ℕ) : ℝ) / (D : ℝ) * ℓ := by
  rw [uniformSubdomainPartition_rightWallDist]; simp

/-- For $D \ge 2$, `leftWallDist` attains $((D - 1) / D)\ell$ at $i = D - 2$. -/
theorem uniformSubdomainPartition_leftWallDist_last (ℓ : ℝ) {D : ℕ} (hℓ : 0 < ℓ) (hD2 : 2 ≤ D) :
    (uniformSubdomainPartition ℓ D hℓ (by omega)).leftWallDist ⟨D - 2, by omega⟩ =
      ((D - 1 : ℕ) : ℝ) / (D : ℝ) * ℓ := by
  rw [uniformSubdomainPartition_leftWallDist]; simp [show D - 2 + 1 = D - 1 by omega]

/-- Eight-subdomain uniform partition ($D = 8$): every wall distance is at most $(7/8)\ell$. -/
theorem uniformSubdomainPartition_eight_wallDist_le {ℓ : ℝ} (hℓ : 0 < ℓ) (i : Fin 7) :
    (uniformSubdomainPartition ℓ 8 hℓ (by decide)).leftWallDist i ≤ (7 / 8 : ℝ) * ℓ ∧
      (uniformSubdomainPartition ℓ 8 hℓ (by decide)).rightWallDist i ≤ (7 / 8 : ℝ) * ℓ := by
  have h78 : (((8 - 1 : ℕ) : ℝ) / (8 : ℝ) * ℓ) = (7 / 8 : ℝ) * ℓ := by norm_num
  exact ⟨h78 ▸ uniformSubdomainPartition_leftWallDist_le ℓ 8 hℓ (by decide) i,
    h78 ▸ uniformSubdomainPartition_rightWallDist_le ℓ 8 hℓ (by decide) i⟩

/-- Eight-subdomain uniform partition ($D = 8$): the maximum wall distance $(7/8)\ell$ is attained
at interfaces $i = 0$ and $i = 6$. -/
theorem uniformSubdomainPartition_eight_max_wallDist {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (uniformSubdomainPartition ℓ 8 hℓ (by decide)).rightWallDist 0 = (7 / 8 : ℝ) * ℓ ∧
      (uniformSubdomainPartition ℓ 8 hℓ (by decide)).leftWallDist 6 = (7 / 8 : ℝ) * ℓ := by
  exact ⟨by rw [uniformSubdomainPartition_rightWallDist]; norm_num,
    by rw [uniformSubdomainPartition_leftWallDist]; norm_num⟩

/-- Canonical two-subdomain partition ($D = 2$) of $[-\ell/2, \ell/2]$ at $\gamma(t) =
t\ell - \ell/2$ for $\ell > 0$ and $t \in (0, 1)$. -/
def twoSubdomainPartition (ℓ t : ℝ) (hℓ : 0 < ℓ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    SubdomainPartition ℓ 2 where
  node := ![-ℓ / 2, interfacePos ℓ t, ℓ / 2]
  node_zero := rfl
  node_last := rfl
  strictMono_node i j hij := by
    have hlo : -ℓ / 2 < interfacePos ℓ t := by rw [interfacePos_def]; nlinarith [ht.1]
    have hhi : interfacePos ℓ t < ℓ / 2 := by rw [interfacePos_def]; nlinarith [ht.2]
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact absurd hij (lt_irrefl _)
      | exact absurd (Fin.lt_def.mp hij) (by decide)
      | simpa using hlo
      | simpa using hhi
      | simpa using hlo.trans hhi

@[simp, grind =] theorem twoSubdomainPartition_node_one (ℓ t : ℝ) (hℓ : 0 < ℓ)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (twoSubdomainPartition ℓ t hℓ ht).node 1 = interfacePos ℓ t := rfl

@[simp] theorem twoSubdomainPartition_subdomain_zero (ℓ h t : ℝ) (hℓ : 0 < ℓ)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (twoSubdomainPartition ℓ t hℓ ht).subdomain h 0 = subdomain0 ℓ h t := rfl

@[simp] theorem twoSubdomainPartition_subdomain_one (ℓ h t : ℝ) (hℓ : 0 < ℓ)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (twoSubdomainPartition ℓ t hℓ ht).subdomain h 1 = subdomain1 ℓ h t := rfl

@[simp] theorem twoSubdomainPartition_width_zero (ℓ t : ℝ) (hℓ : 0 < ℓ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (twoSubdomainPartition ℓ t hℓ ht).width 0 = subdomainLen01 ℓ t :=
  interfacePos_sub_neg_half ℓ t

@[simp] theorem twoSubdomainPartition_width_one (ℓ t : ℝ) (hℓ : 0 < ℓ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (twoSubdomainPartition ℓ t hℓ ht).width 1 = subdomainLen10 ℓ t :=
  half_sub_interfacePos ℓ t

@[simp] theorem twoSubdomainPartition_leftWallDist_zero (ℓ t : ℝ) (hℓ : 0 < ℓ)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (twoSubdomainPartition ℓ t hℓ ht).leftWallDist 0 = subdomainLen01 ℓ t :=
  interfacePos_sub_neg_half ℓ t

@[simp] theorem twoSubdomainPartition_rightWallDist_zero (ℓ t : ℝ) (hℓ : 0 < ℓ)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (twoSubdomainPartition ℓ t hℓ ht).rightWallDist 0 = subdomainLen10 ℓ t :=
  half_sub_interfacePos ℓ t

end MultiSubdomainPartition

/-! ### 2. Neumann boundary conditions and hard-wall Schwarz convergence -/

section NeumannBoundaryConditions

/-- Exact real Fourier symbol $\lambda^{\mathrm{c,dtn,neumann}}(L, k, s)$ of the
Dirichlet-to-Neumann map for a rectangular cavity strip of horizontal width $L$ with a homogeneous
Neumann (hard-wall) boundary condition on the opposite wall:
$-\sqrt{k^2 - s^2}\tan(L\sqrt{k^2 - s^2})$ for $s^2 < k^2$, $0$ for $s^2 = k^2$, and
$\sqrt{s^2 - k^2}\tanh(L\sqrt{s^2 - k^2})$ for $s^2 > k^2$. -/
def neumannCavityDtNSymbol (L k s : ℝ) : ℝ :=
  if s ^ 2 < k ^ 2 then -Real.sqrt (k ^ 2 - s ^ 2) * Real.tan (L * Real.sqrt (k ^ 2 - s ^ 2))
  else if s ^ 2 = k ^ 2 then 0
  else Real.sqrt (s ^ 2 - k ^ 2) * Real.tanh (L * Real.sqrt (s ^ 2 - k ^ 2))

/-- Definitional expansion of `Papers.arxiv_2205_06518.neumannCavityDtNSymbol`. -/
theorem neumannCavityDtNSymbol_def (L k s : ℝ) :
    neumannCavityDtNSymbol L k s =
      if s ^ 2 < k ^ 2 then -Real.sqrt (k ^ 2 - s ^ 2) * Real.tan (L * Real.sqrt (k ^ 2 - s ^ 2))
      else if s ^ 2 = k ^ 2 then 0
      else Real.sqrt (s ^ 2 - k ^ 2) * Real.tanh (L * Real.sqrt (s ^ 2 - k ^ 2)) := rfl

/-- Propagating-mode evaluation ($s^2 < k^2$) of `neumannCavityDtNSymbol`. -/
theorem neumannCavityDtNSymbol_of_lt {L k s : ℝ} (h : s ^ 2 < k ^ 2) :
    neumannCavityDtNSymbol L k s =
      -Real.sqrt (k ^ 2 - s ^ 2) * Real.tan (L * Real.sqrt (k ^ 2 - s ^ 2)) := ite_eq_left h

/-- Cutoff-mode evaluation ($s^2 = k^2$) of `neumannCavityDtNSymbol`. -/
theorem neumannCavityDtNSymbol_of_eq {L k s : ℝ} (h : s ^ 2 = k ^ 2) :
    neumannCavityDtNSymbol L k s = 0 := by
  rw [neumannCavityDtNSymbol_def, ite_eq_right h.not_lt, ite_eq_left h]

/-- Evanescent-mode evaluation ($s^2 > k^2$) of `neumannCavityDtNSymbol`. -/
theorem neumannCavityDtNSymbol_of_gt {L k s : ℝ} (h : k ^ 2 < s ^ 2) :
    neumannCavityDtNSymbol L k s =
      Real.sqrt (s ^ 2 - k ^ 2) * Real.tanh (L * Real.sqrt (s ^ 2 - k ^ 2)) := by
  rw [neumannCavityDtNSymbol_def, ite_eq_right h.not_gt, ite_eq_right h.ne']

@[simp, grind =] theorem neumannCavityDtNSymbol_neg_right (L k s : ℝ) :
    neumannCavityDtNSymbol L k (-s) = neumannCavityDtNSymbol L k s := by
  simp only [neumannCavityDtNSymbol_def, neg_sq]

@[simp, grind =] theorem neumannCavityDtNSymbol_neg_mid (L k s : ℝ) :
    neumannCavityDtNSymbol L (-k) s = neumannCavityDtNSymbol L k s := by
  simp only [neumannCavityDtNSymbol_def, neg_sq]

@[simp] theorem neumannCavityDtNSymbol_zero_left (k s : ℝ) :
    neumannCavityDtNSymbol 0 k s = 0 := by
  rw [neumannCavityDtNSymbol_def]; split_ifs <;> simp

/-- For $L > 0$ and $s^2 > k^2$, `neumannCavityDtNSymbol L k s` is strictly positive. -/
theorem neumannCavityDtNSymbol_pos_of_gt {L k s : ℝ} (hL : 0 < L) (hs : k ^ 2 < s ^ 2) :
    0 < neumannCavityDtNSymbol L k s := by
  rw [neumannCavityDtNSymbol_of_gt hs, Real.tanh_eq_sinh_div_cosh]
  have hα : 0 < Real.sqrt (s ^ 2 - k ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hs)
  exact mul_pos hα (div_pos (Real.sinh_pos_iff.mpr (mul_pos hL hα)) (Real.cosh_pos _))

/-- Unified complex hyperbolic tangent formula
`(neumannCavityDtNSymbol L k s : ℂ) = modeExponent k s * Complex.tanh (modeExponent k s * L)`
holding unconditionally across all three regimes ($s^2 < k^2$, $s^2 = k^2$, and $s^2 > k^2$). -/
theorem ofReal_neumannCavityDtNSymbol_eq_modeExponent_mul_tanh (L k s : ℝ) :
    (neumannCavityDtNSymbol L k s : ℂ) =
      modeExponent k s * Complex.tanh (modeExponent k s * L) := by
  rcases lt_trichotomy (s ^ 2) (k ^ 2) with hlt | heq | hgt
  · rw [neumannCavityDtNSymbol_of_lt hlt, modeExponent_of_lt hlt]
    set β : ℝ := Real.sqrt (k ^ 2 - s ^ 2)
    have harg : -Complex.I * (β : ℂ) * (L : ℂ) = -(((L * β : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have htanh : Complex.tanh (-(((L * β : ℝ) : ℂ) * Complex.I)) =
        -Complex.I * Complex.tan ((L * β : ℝ) : ℂ) := by
      rw [Complex.tanh, Complex.sinh_neg, Complex.cosh_neg, Complex.sinh_mul_I,
        Complex.cosh_mul_I, Complex.tan_eq_sin_div_cos]
      ring
    rw [harg, htanh, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_tan]
    calc -(β : ℂ) * Complex.tan ((L * β : ℝ) : ℂ)
        = (Complex.I * Complex.I) * (β : ℂ) * Complex.tan ((L * β : ℝ) : ℂ) := by
            rw [Complex.I_mul_I]; ring
      _ = -Complex.I * (β : ℂ) * (-Complex.I * Complex.tan ((L * β : ℝ) : ℂ)) := by ring
  · rw [neumannCavityDtNSymbol_of_eq heq, modeExponent_of_eq heq]; simp
  · rw [neumannCavityDtNSymbol_of_gt hgt, modeExponent_of_gt hgt]
    set α : ℝ := Real.sqrt (s ^ 2 - k ^ 2)
    have harg : (α : ℂ) * (L : ℂ) = ((L * α : ℝ) : ℂ) := by push_cast; ring
    rw [harg, Complex.ofReal_mul, Complex.ofReal_tanh]

/-- Neumann cavity DtN Fourier symbol $\lambda_{01}^{\mathrm{c,dtn,neumann}}(s)$ on $\Sigma_{01}$,
governed by the opposite subdomain width $\ell_{10} = (1 - t)\ell$. -/
def neumannCavityDtNSymbol01 (ℓ t k s : ℝ) : ℝ :=
  neumannCavityDtNSymbol (subdomainLen10 ℓ t) k s

/-- Definitional expansion of `Papers.arxiv_2205_06518.neumannCavityDtNSymbol01`. -/
theorem neumannCavityDtNSymbol01_def (ℓ t k s : ℝ) :
    neumannCavityDtNSymbol01 ℓ t k s = neumannCavityDtNSymbol (subdomainLen10 ℓ t) k s := rfl

/-- Neumann cavity DtN Fourier symbol $\lambda_{10}^{\mathrm{c,dtn,neumann}}(s)$ on $\Sigma_{10}$,
governed by the opposite subdomain width $\ell_{01} = t\ell$. -/
def neumannCavityDtNSymbol10 (ℓ t k s : ℝ) : ℝ :=
  neumannCavityDtNSymbol (subdomainLen01 ℓ t) k s

/-- Definitional expansion of `Papers.arxiv_2205_06518.neumannCavityDtNSymbol10`. -/
theorem neumannCavityDtNSymbol10_def (ℓ t k s : ℝ) :
    neumannCavityDtNSymbol10 ℓ t k s = neumannCavityDtNSymbol (subdomainLen01 ℓ t) k s := rfl

/-- Non-local Neumann cavity DtN operator $\mathrm{Op}\{\lambda^{\mathrm{c,dtn,neumann}}(L, k,
\cdot)\}$ for a strip of height $h$ and reflecting-wall distance $L$. -/
def neumannCavityDtNOp (h L k : ℝ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
  sineSymbolOp h (fun s ↦ (neumannCavityDtNSymbol L k s : ℂ))

/-- Definitional expansion of `Papers.arxiv_2205_06518.neumannCavityDtNOp`. -/
theorem neumannCavityDtNOp_def (h L k : ℝ) :
    neumannCavityDtNOp h L k = sineSymbolOp h (fun s ↦ (neumannCavityDtNSymbol L k s : ℂ)) := rfl

/-- Action of `neumannCavityDtNOp h L k` on any admissible transverse sine mode $s \in \mathbb{S}$
($h > 0$). -/
theorem neumannCavityDtNOp_sine {h L k s : ℝ} (hh : 0 < h) (hs : s ∈ fourierFreqSet h) :
    neumannCavityDtNOp h L k (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ (neumannCavityDtNSymbol L k s : ℂ) * Complex.ofReal (Real.sin (s * y)) :=
  sineSymbolOp_sine hh _ hs

/-- Optimal non-local Neumann cavity DtN operator $\mathcal{S}_{01}^{\mathrm{c,dtn,neumann}}$ on
$\Sigma_{01}$. -/
def neumannCavityDtNOp01 (ℓ h t k : ℝ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
  neumannCavityDtNOp h (subdomainLen10 ℓ t) k

/-- Definitional expansion of `Papers.arxiv_2205_06518.neumannCavityDtNOp01`. -/
theorem neumannCavityDtNOp01_def (ℓ h t k : ℝ) :
    neumannCavityDtNOp01 ℓ h t k = neumannCavityDtNOp h (subdomainLen10 ℓ t) k := rfl

/-- Action of `neumannCavityDtNOp01 ℓ h t k` on any admissible transverse sine mode
$s \in \mathbb{S}$ ($h > 0$). -/
theorem neumannCavityDtNOp01_sine {ℓ h t k s : ℝ} (hh : 0 < h) (hs : s ∈ fourierFreqSet h) :
    neumannCavityDtNOp01 ℓ h t k (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ (neumannCavityDtNSymbol01 ℓ t k s : ℂ) * Complex.ofReal (Real.sin (s * y)) :=
  neumannCavityDtNOp_sine hh hs

/-- Optimal non-local Neumann cavity DtN operator $\mathcal{S}_{10}^{\mathrm{c,dtn,neumann}}$ on
$\Sigma_{10}$. -/
def neumannCavityDtNOp10 (ℓ h t k : ℝ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
  neumannCavityDtNOp h (subdomainLen01 ℓ t) k

/-- Definitional expansion of `Papers.arxiv_2205_06518.neumannCavityDtNOp10`. -/
theorem neumannCavityDtNOp10_def (ℓ h t k : ℝ) :
    neumannCavityDtNOp10 ℓ h t k = neumannCavityDtNOp h (subdomainLen01 ℓ t) k := rfl

/-- Action of `neumannCavityDtNOp10 ℓ h t k` on any admissible transverse sine mode
$s \in \mathbb{S}$ ($h > 0$). -/
theorem neumannCavityDtNOp10_sine {ℓ h t k s : ℝ} (hh : 0 < h) (hs : s ∈ fourierFreqSet h) :
    neumannCavityDtNOp10 ℓ h t k (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ (neumannCavityDtNSymbol10 ℓ t k s : ℂ) * Complex.ofReal (Real.sin (s * y)) :=
  neumannCavityDtNOp_sine hh hs

/-- Subdomain mixed Dirichlet–Neumann non-resonance at transverse frequency $s$ on a strip of
width $L > 0$: $\cos(L\sqrt{k^2 - s^2}) \neq 0$ whenever $s^2 < k^2$. -/
def IsSubdomainNeumannNonResonant (L k s : ℝ) : Prop :=
  0 < L ∧ (s ^ 2 < k ^ 2 → Real.cos (L * Real.sqrt (k ^ 2 - s ^ 2)) ≠ 0)

@[simp, grind =] theorem isSubdomainNeumannNonResonant_iff (L k s : ℝ) :
    IsSubdomainNeumannNonResonant L k s ↔
      0 < L ∧ (s ^ 2 < k ^ 2 → Real.cos (L * Real.sqrt (k ^ 2 - s ^ 2)) ≠ 0) := Iff.rfl

/-- Complex hyperbolic cosine characterization of `IsSubdomainNeumannNonResonant` across all three
frequency regimes ($s^2 < k^2$, $s^2 = k^2$, and $s^2 > k^2$). -/
theorem isSubdomainNeumannNonResonant_iff_cosh_ne_zero (L k s : ℝ) :
    IsSubdomainNeumannNonResonant L k s ↔
      0 < L ∧ Complex.cosh (modeExponent k s * L) ≠ 0 := by
  rw [isSubdomainNeumannNonResonant_iff]
  refine and_congr_right fun _ ↦ ⟨fun hcos ↦ ?_, fun hcosh hlt hcos0 ↦ ?_⟩
  · rcases lt_trichotomy (s ^ 2) (k ^ 2) with hlt | heq | hgt
    · rw [modeExponent_of_lt hlt]
      have harg : -Complex.I * ↑(Real.sqrt (k ^ 2 - s ^ 2)) * (L : ℂ) =
          -(↑(L * Real.sqrt (k ^ 2 - s ^ 2)) * Complex.I) := by push_cast; ring
      rw [harg, Complex.cosh_neg, Complex.cosh_mul_I, ← Complex.ofReal_cos]
      exact Complex.ofReal_ne_zero.mpr (hcos hlt)
    · rw [modeExponent_of_eq heq, zero_mul, Complex.cosh_zero]; exact one_ne_zero
    · rw [modeExponent_of_gt hgt]
      have harg : (↑(Real.sqrt (s ^ 2 - k ^ 2)) : ℂ) * (L : ℂ) =
          ↑(L * Real.sqrt (s ^ 2 - k ^ 2)) := by push_cast; ring
      rw [harg, ← Complex.ofReal_cosh]
      exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  · apply hcosh; rw [modeExponent_of_lt hlt]
    have harg : -Complex.I * ↑(Real.sqrt (k ^ 2 - s ^ 2)) * (L : ℂ) =
        -(↑(L * Real.sqrt (k ^ 2 - s ^ 2)) * Complex.I) := by push_cast; ring
    rw [harg, Complex.cosh_neg, Complex.cosh_mul_I, ← Complex.ofReal_cos, hcos0,
      Complex.ofReal_zero]

/-- Half-integer $\pi$-multiple characterization of `IsSubdomainNeumannNonResonant`. -/
theorem isSubdomainNeumannNonResonant_iff_ne_half_int_pi (L k s : ℝ) :
    IsSubdomainNeumannNonResonant L k s ↔
      0 < L ∧ (s ^ 2 < k ^ 2 → ∀ m : ℤ,
        L * Real.sqrt (k ^ 2 - s ^ 2) ≠ ((m : ℝ) + 1 / 2) * Real.pi) := by
  rw [isSubdomainNeumannNonResonant_iff]
  refine and_congr_right fun _ ↦ ⟨fun hcos hlt m hm ↦ hcos hlt ?_, fun hne hlt hcos0 ↦ ?_⟩
  · rw [hm, show ((m : ℝ) + 1 / 2) * Real.pi = (2 * (m : ℝ) + 1) * Real.pi / 2 by ring]
    exact Real.cos_eq_zero_iff.mpr ⟨m, rfl⟩
  · obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.mp hcos0
    exact hne hlt m (hm.trans (by ring))

/-- Every cutoff or evanescent mode ($k^2 \le s^2$) is Neumann non-resonant for $L > 0$. -/
theorem isSubdomainNeumannNonResonant_of_le {L k s : ℝ} (hL : 0 < L) (hs : k ^ 2 ≤ s ^ 2) :
    IsSubdomainNeumannNonResonant L k s :=
  ⟨hL, fun hlt ↦ absurd hlt hs.not_gt⟩

/-- Product duality between the soft-wall (Dirichlet) and hard-wall (Neumann) cavity DtN symbols
across all three regimes when the strip is non-resonant for both boundary conditions:
$\lambda^{\mathrm{c,dtn}}(L, k, s)\,\lambda^{\mathrm{c,dtn,neumann}}(L, k, s) = s^2 - k^2$. -/
theorem cavityDtNSymbol_mul_neumannCavityDtNSymbol {L k s : ℝ}
    (hD : IsSubdomainDirichletNonResonant L k s)
    (hN : IsSubdomainNeumannNonResonant L k s) :
    cavityDtNSymbol L k s * neumannCavityDtNSymbol L k s = s ^ 2 - k ^ 2 := by
  by_cases hs : s ^ 2 = k ^ 2
  · rw [neumannCavityDtNSymbol_of_eq hs, mul_zero, hs, sub_self]
  · have hsinh : Complex.sinh (modeExponent k s * L) ≠ 0 :=
      ((isSubdomainDirichletNonResonant_iff_sinh_ne_zero L k s).mp hD).2 hs
    have hcosh : Complex.cosh (modeExponent k s * L) ≠ 0 :=
      ((isSubdomainNeumannNonResonant_iff_cosh_ne_zero L k s).mp hN).2
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, ofReal_cavityDtNSymbol_eq_modeExponent_mul_coth hs,
      ofReal_neumannCavityDtNSymbol_eq_modeExponent_mul_tanh, Complex.coth_def, Complex.tanh]
    have hprod : modeExponent k s *
          (Complex.cosh (modeExponent k s * L) / Complex.sinh (modeExponent k s * L)) *
          (modeExponent k s *
            (Complex.sinh (modeExponent k s * L) / Complex.cosh (modeExponent k s * L))) =
        modeExponent k s ^ 2 := by
      field_simp [hsinh, hcosh]
    rw [hprod, modeExponent_sq]; push_cast; rfl

/-- Hard-wall normalized profile on $[a, b]$ ($a < b$) with $u'(a) = 0$:
$u(x) = u(b)\,\frac{\cosh(\alpha(x - a))}{\cosh(\alpha(b - a))}$ across all three regimes. -/
theorem eq_mul_cosh_div_cosh_of_isModeHelmholtzODE_of_derivWithin_left_eq_zero {k s a b : ℝ}
    (hab : a < b) (hres : IsSubdomainNeumannNonResonant (b - a) k s) {u : ℝ → ℂ}
    (hu : IsModeHelmholtzODE k s (Icc a b) u) (ha : derivWithin u (Icc a b) a = 0) {x : ℝ}
    (hx : x ∈ Icc a b) :
    u x = u b * (Complex.cosh (modeExponent k s * (x - a)) /
      Complex.cosh (modeExponent k s * (b - a))) := by
  by_cases hs : s ^ 2 = k ^ 2
  · have hx_eq := eq_linear_of_isModeHelmholtzODE hab hs hu hx
    have hb_eq := eq_linear_of_isModeHelmholtzODE hab hs hu (right_mem_Icc.mpr hab.le)
    rw [ha, zero_mul, add_zero] at hx_eq hb_eq
    rw [modeExponent_of_eq hs, zero_mul, zero_mul, Complex.cosh_zero, div_one, mul_one,
      hx_eq, hb_eq]
  · let α := modeExponent k s
    have hcosh_ne : Complex.cosh (α * ((b : ℂ) - a)) ≠ 0 := by
      simpa [α, Complex.ofReal_sub] using
        ((isSubdomainNeumannNonResonant_iff_cosh_ne_zero (b - a) k s).mp hres).2
    have hform : ∀ y ∈ Icc a b, u y = u a * Complex.cosh (α * ((y : ℂ) - a)) := fun y hy ↦ by
      have h := eq_cosh_add_sinh_of_isModeHelmholtzODE hab hs hu hy
      rw [ha, zero_div, zero_mul, add_zero] at h; exact h
    have hua : u a = u b / Complex.cosh (α * ((b : ℂ) - a)) := by
      rw [hform b (right_mem_Icc.mpr hab.le), mul_div_cancel_right₀ _ hcosh_ne]
    rw [hform x hx, hua]; ring

/-- Right-endpoint Dirichlet-to-Neumann identity on $[a, b]$ ($a < b$) with $u'(a) = 0$:
$u'(b) = \lambda^{\mathrm{c,dtn,neumann}}(b - a, k, s)\,u(b)$. -/
theorem derivWithin_right_of_isModeHelmholtzODE_of_derivWithin_left_eq_zero {k s a b : ℝ}
    (hab : a < b) (hres : IsSubdomainNeumannNonResonant (b - a) k s) {u : ℝ → ℂ}
    (hu : IsModeHelmholtzODE k s (Icc a b) u) (ha : derivWithin u (Icc a b) a = 0) :
    derivWithin u (Icc a b) b = (neumannCavityDtNSymbol (b - a) k s : ℂ) * u b := by
  by_cases hs : s ^ 2 = k ^ 2
  · rw [neumannCavityDtNSymbol_of_eq hs,
      derivWithin_eq_const_of_isModeHelmholtzODE hab hs hu (right_mem_Icc.mpr hab.le), ha]; simp
  · let α := modeExponent k s
    have hcosh_ne : Complex.cosh (α * ((b : ℂ) - a)) ≠ 0 := by
      simpa [α, Complex.ofReal_sub] using
        ((isSubdomainNeumannNonResonant_iff_cosh_ne_zero (b - a) k s).mp hres).2
    have hb := eq_cosh_add_sinh_of_isModeHelmholtzODE hab hs hu (right_mem_Icc.mpr hab.le)
    have hdb := derivWithin_eq_sinh_add_cosh_of_isModeHelmholtzODE hab hs hu
      (right_mem_Icc.mpr hab.le)
    rw [ha, zero_div, zero_mul, add_zero] at hb; rw [ha, zero_mul, add_zero] at hdb
    have hua : u a = u b / Complex.cosh (α * ((b : ℂ) - a)) := by
      rw [hb, mul_div_cancel_right₀ _ hcosh_ne]
    rw [hdb, hua, ofReal_neumannCavityDtNSymbol_eq_modeExponent_mul_tanh, Complex.tanh,
      Complex.ofReal_sub]
    dsimp [α]; ring

/-- Hard-wall normalized profile on $[a, b]$ ($a < b$) with $u'(b) = 0$:
$u(x) = u(a)\,\frac{\cosh(\alpha(b - x))}{\cosh(\alpha(b - a))}$ across all three regimes. -/
theorem eq_mul_cosh_div_cosh_of_isModeHelmholtzODE_of_derivWithin_right_eq_zero {k s a b : ℝ}
    (hab : a < b) (hres : IsSubdomainNeumannNonResonant (b - a) k s) {u : ℝ → ℂ}
    (hu : IsModeHelmholtzODE k s (Icc a b) u) (hb : derivWithin u (Icc a b) b = 0) {x : ℝ}
    (hx : x ∈ Icc a b) :
    u x = u a * (Complex.cosh (modeExponent k s * (b - x)) /
      Complex.cosh (modeExponent k s * (b - a))) := by
  by_cases hs : s ^ 2 = k ^ 2
  · have hda : derivWithin u (Icc a b) a = 0 := by
      rw [← derivWithin_eq_const_of_isModeHelmholtzODE hab hs hu (right_mem_Icc.mpr hab.le), hb]
    have hx_eq := eq_linear_of_isModeHelmholtzODE hab hs hu hx
    rw [hda, zero_mul, add_zero] at hx_eq
    rw [modeExponent_of_eq hs, zero_mul, zero_mul, Complex.cosh_zero, div_one, mul_one, hx_eq]
  · let α := modeExponent k s
    have hα : α ≠ 0 := modeExponent_ne_zero_iff.mpr hs
    have hcosh_ne : Complex.cosh (α * ((b : ℂ) - a)) ≠ 0 := by
      simpa [α, Complex.ofReal_sub] using
        ((isSubdomainNeumannNonResonant_iff_cosh_ne_zero (b - a) k s).mp hres).2
    have hdb := derivWithin_eq_sinh_add_cosh_of_isModeHelmholtzODE hab hs hu
      (right_mem_Icc.mpr hab.le)
    rw [hb] at hdb
    have hda_cosh : derivWithin u (Icc a b) a * Complex.cosh (α * ((b : ℂ) - a)) =
        -(u a * α * Complex.sinh (α * ((b : ℂ) - a))) := by linear_combination -hdb
    have hx_eq := eq_cosh_add_sinh_of_isModeHelmholtzODE hab hs hu hx
    have hcross : u x * Complex.cosh (α * ((b : ℂ) - a)) =
        u a * Complex.cosh (α * ((b : ℂ) - x)) := by
      have harg : α * ((b : ℂ) - a) - α * ((x : ℂ) - a) = α * ((b : ℂ) - x) := by ring
      calc u x * Complex.cosh (α * ((b : ℂ) - a))
          = u a * Complex.cosh (α * ((x : ℂ) - a)) * Complex.cosh (α * ((b : ℂ) - a)) +
              (derivWithin u (Icc a b) a * Complex.cosh (α * ((b : ℂ) - a))) / α *
                Complex.sinh (α * ((x : ℂ) - a)) := by
              rw [hx_eq]; dsimp [α]; field_simp [hα]
        _ = u a * (Complex.cosh (α * ((b : ℂ) - a)) * Complex.cosh (α * ((x : ℂ) - a)) -
              Complex.sinh (α * ((b : ℂ) - a)) * Complex.sinh (α * ((x : ℂ) - a))) := by
              rw [hda_cosh]; field_simp [hα]; ring
        _ = u a * Complex.cosh (α * ((b : ℂ) - x)) := by rw [← Complex.cosh_sub, harg]
    calc u x = (u x * Complex.cosh (α * ((b : ℂ) - a))) / Complex.cosh (α * ((b : ℂ) - a)) := by
          rw [mul_div_cancel_right₀ _ hcosh_ne]
      _ = u a * (Complex.cosh (α * ((b : ℂ) - x)) / Complex.cosh (α * ((b : ℂ) - a))) := by
          rw [hcross]; ring

/-- Left-endpoint Dirichlet-to-Neumann identity on $[a, b]$ ($a < b$) with $u'(b) = 0$:
$u'(a) = -\lambda^{\mathrm{c,dtn,neumann}}(b - a, k, s)\,u(a)$. -/
theorem derivWithin_left_of_isModeHelmholtzODE_of_derivWithin_right_eq_zero {k s a b : ℝ}
    (hab : a < b) (hres : IsSubdomainNeumannNonResonant (b - a) k s) {u : ℝ → ℂ}
    (hu : IsModeHelmholtzODE k s (Icc a b) u) (hb : derivWithin u (Icc a b) b = 0) :
    derivWithin u (Icc a b) a = -(neumannCavityDtNSymbol (b - a) k s : ℂ) * u a := by
  by_cases hs : s ^ 2 = k ^ 2
  · rw [neumannCavityDtNSymbol_of_eq hs,
      ← derivWithin_eq_const_of_isModeHelmholtzODE hab hs hu (right_mem_Icc.mpr hab.le), hb]; simp
  · let α := modeExponent k s
    have hcosh_ne : Complex.cosh (α * ((b : ℂ) - a)) ≠ 0 := by
      simpa [α, Complex.ofReal_sub] using
        ((isSubdomainNeumannNonResonant_iff_cosh_ne_zero (b - a) k s).mp hres).2
    have hdb := derivWithin_eq_sinh_add_cosh_of_isModeHelmholtzODE hab hs hu
      (right_mem_Icc.mpr hab.le)
    rw [hb] at hdb
    apply mul_right_cancel₀ hcosh_ne
    rw [ofReal_neumannCavityDtNSymbol_eq_modeExponent_mul_tanh, Complex.tanh, Complex.ofReal_sub]
    dsimp [α]
    calc derivWithin u (Icc a b) a * Complex.cosh (α * ((b : ℂ) - a))
        = -(u a * α * Complex.sinh (α * ((b : ℂ) - a))) := by linear_combination -hdb
      _ = -(α * (Complex.sinh (α * ((b : ℂ) - a)) / Complex.cosh (α * ((b : ℂ) - a)))) * u a *
            Complex.cosh (α * ((b : ℂ) - a)) := by field_simp [hcosh_ne]

/-- One iteration $(\widehat{p}_0^n, \widehat{p}_1^n) \mapsto
(\widehat{p}_0^{n+1}, \widehat{p}_1^{n+1})$ of the 1D Fourier-mode non-overlapping Schwarz scheme
at frequency $s$ with homogeneous Neumann (hard-wall) boundary conditions on $x = \pm\ell/2$. -/
def IsNeumannFourierModeSchwarzStep (ℓ t k s : ℝ) (lam01 lam10 : ℂ)
    (u0Prev u1Prev u0Next u1Next : ℝ → ℂ) : Prop :=
  IsModeHelmholtzODE k s (Icc (-ℓ / 2) (interfacePos ℓ t)) u0Next ∧
    derivWithin u0Next (Icc (-ℓ / 2) (interfacePos ℓ t)) (interfacePos ℓ t) +
        lam01 * u0Next (interfacePos ℓ t) =
      derivWithin u1Prev (Icc (interfacePos ℓ t) (ℓ / 2)) (interfacePos ℓ t) +
        lam01 * u1Prev (interfacePos ℓ t) ∧
    derivWithin u0Next (Icc (-ℓ / 2) (interfacePos ℓ t)) (-ℓ / 2) = 0 ∧
    IsModeHelmholtzODE k s (Icc (interfacePos ℓ t) (ℓ / 2)) u1Next ∧
    -derivWithin u1Next (Icc (interfacePos ℓ t) (ℓ / 2)) (interfacePos ℓ t) +
        lam10 * u1Next (interfacePos ℓ t) =
      -derivWithin u0Prev (Icc (-ℓ / 2) (interfacePos ℓ t)) (interfacePos ℓ t) +
        lam10 * u0Prev (interfacePos ℓ t) ∧
    derivWithin u1Next (Icc (interfacePos ℓ t) (ℓ / 2)) (ℓ / 2) = 0

@[simp, grind =] theorem isNeumannFourierModeSchwarzStep_iff (ℓ t k s : ℝ) (lam01 lam10 : ℂ)
    (u0Prev u1Prev u0Next u1Next : ℝ → ℂ) :
    IsNeumannFourierModeSchwarzStep ℓ t k s lam01 lam10 u0Prev u1Prev u0Next u1Next ↔
      IsModeHelmholtzODE k s (Icc (-ℓ / 2) (interfacePos ℓ t)) u0Next ∧
        derivWithin u0Next (Icc (-ℓ / 2) (interfacePos ℓ t)) (interfacePos ℓ t) +
            lam01 * u0Next (interfacePos ℓ t) =
          derivWithin u1Prev (Icc (interfacePos ℓ t) (ℓ / 2)) (interfacePos ℓ t) +
            lam01 * u1Prev (interfacePos ℓ t) ∧
        derivWithin u0Next (Icc (-ℓ / 2) (interfacePos ℓ t)) (-ℓ / 2) = 0 ∧
        IsModeHelmholtzODE k s (Icc (interfacePos ℓ t) (ℓ / 2)) u1Next ∧
        -derivWithin u1Next (Icc (interfacePos ℓ t) (ℓ / 2)) (interfacePos ℓ t) +
            lam10 * u1Next (interfacePos ℓ t) =
          -derivWithin u0Prev (Icc (-ℓ / 2) (interfacePos ℓ t)) (interfacePos ℓ t) +
            lam10 * u0Prev (interfacePos ℓ t) ∧
        derivWithin u1Next (Icc (interfacePos ℓ t) (ℓ / 2)) (ℓ / 2) = 0 := Iff.rfl

/-- Hard-wall Schwarz numerator factor $\lambda - \lambda^{\mathrm{c,dtn,neumann}}(L, k, s)$. -/
def neumannSchwarzNumer (L k s : ℝ) (lam : ℂ) : ℂ := lam - neumannCavityDtNSymbol L k s

/-- Definitional expansion of `Papers.arxiv_2205_06518.neumannSchwarzNumer`. -/
theorem neumannSchwarzNumer_def (L k s : ℝ) (lam : ℂ) :
    neumannSchwarzNumer L k s lam = lam - neumannCavityDtNSymbol L k s := rfl

@[simp] theorem neumannSchwarzNumer_self (L k s : ℝ) :
    neumannSchwarzNumer L k s (neumannCavityDtNSymbol L k s) = 0 := sub_self _

/-- Hard-wall Schwarz denominator factor $\lambda + \lambda^{\mathrm{c,dtn,neumann}}(L, k, s)$. -/
def neumannSchwarzDenom (L k s : ℝ) (lam : ℂ) : ℂ := lam + neumannCavityDtNSymbol L k s

/-- Definitional expansion of `Papers.arxiv_2205_06518.neumannSchwarzDenom`. -/
theorem neumannSchwarzDenom_def (L k s : ℝ) (lam : ℂ) :
    neumannSchwarzDenom L k s lam = lam + neumannCavityDtNSymbol L k s := rfl

/-- Squared non-overlapping Fourier Schwarz convergence factor $\rho_{\mathrm{neumann}}^2(s)$ for
hard-wall cavity boundary conditions. -/
def neumannSchwarzConvFactorSq (ℓ t k s : ℝ) (lam01 lam10 : ℂ) : ℂ :=
  (neumannSchwarzNumer (subdomainLen10 ℓ t) k s lam01 /
      neumannSchwarzDenom (subdomainLen01 ℓ t) k s lam01) *
    (neumannSchwarzNumer (subdomainLen01 ℓ t) k s lam10 /
      neumannSchwarzDenom (subdomainLen10 ℓ t) k s lam10)

/-- Definitional expansion of `Papers.arxiv_2205_06518.neumannSchwarzConvFactorSq`. -/
theorem neumannSchwarzConvFactorSq_def (ℓ t k s : ℝ) (lam01 lam10 : ℂ) :
    neumannSchwarzConvFactorSq ℓ t k s lam01 lam10 =
      ((lam01 - neumannCavityDtNSymbol01 ℓ t k s) /
          (lam01 + neumannCavityDtNSymbol10 ℓ t k s)) *
        ((lam10 - neumannCavityDtNSymbol10 ℓ t k s) /
          (lam10 + neumannCavityDtNSymbol01 ℓ t k s)) := rfl

@[simp] theorem neumannSchwarzConvFactorSq_neumannCavityDtNSymbol01 (ℓ t k s : ℝ) (lam10 : ℂ) :
    neumannSchwarzConvFactorSq ℓ t k s (neumannCavityDtNSymbol01 ℓ t k s) lam10 = 0 := by
  simp [neumannSchwarzConvFactorSq_def]

@[simp] theorem neumannSchwarzConvFactorSq_neumannCavityDtNSymbol10 (ℓ t k s : ℝ) (lam01 : ℂ) :
    neumannSchwarzConvFactorSq ℓ t k s lam01 (neumannCavityDtNSymbol10 ℓ t k s) = 0 := by
  simp [neumannSchwarzConvFactorSq_def]

private lemma neumann_subdomain_interval_props {ℓ t k s : ℝ} (hℓ : 0 < ℓ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hres0 : IsSubdomainNeumannNonResonant (subdomainLen01 ℓ t) k s)
    (hres1 : IsSubdomainNeumannNonResonant (subdomainLen10 ℓ t) k s) :
    -ℓ / 2 < interfacePos ℓ t ∧ interfacePos ℓ t < ℓ / 2 ∧
      IsSubdomainNeumannNonResonant (interfacePos ℓ t - (-ℓ / 2)) k s ∧
      IsSubdomainNeumannNonResonant (ℓ / 2 - interfacePos ℓ t) k s :=
  ⟨by rw [interfacePos_def]; nlinarith [ht.1],
   by rw [interfacePos_def]; nlinarith [ht.2],
   by rwa [interfacePos_sub_neg_half],
   by rwa [half_sub_interfacePos]⟩

/-- Single-step interface amplitude recurrence on $[-\ell/2, \gamma(t)]$ for
`IsNeumannFourierModeSchwarzStep`:
$(\lambda_{01} + \lambda_{10}^{\mathrm{c,dtn,neumann}}) P_0^{n+1} =
(\lambda_{01} - \lambda_{01}^{\mathrm{c,dtn,neumann}}) P_1^n$. -/
theorem IsNeumannFourierModeSchwarzStep.interface_rel0 {ℓ t k s : ℝ} {lam01 lam10 : ℂ}
    {u0Prev u1Prev u0Next u1Next : ℝ → ℂ} (hℓ : 0 < ℓ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hres0 : IsSubdomainNeumannNonResonant (subdomainLen01 ℓ t) k s)
    (hres1 : IsSubdomainNeumannNonResonant (subdomainLen10 ℓ t) k s)
    (hPrev1 : IsModeHelmholtzODE k s (Icc (interfacePos ℓ t) (ℓ / 2)) u1Prev)
    (hbcPrev1 : derivWithin u1Prev (Icc (interfacePos ℓ t) (ℓ / 2)) (ℓ / 2) = 0)
    (hStep : IsNeumannFourierModeSchwarzStep ℓ t k s lam01 lam10 u0Prev u1Prev u0Next u1Next) :
    (lam01 + neumannCavityDtNSymbol10 ℓ t k s) * u0Next (interfacePos ℓ t) =
      (lam01 - neumannCavityDtNSymbol01 ℓ t k s) * u1Prev (interfacePos ℓ t) := by
  obtain ⟨hγ_lo, hγ_hi, hres0', hres1'⟩ := neumann_subdomain_interval_props hℓ ht hres0 hres1
  rcases hStep with ⟨hode0, htr0, hbc0, _, _, _⟩
  have hd0 :=
    derivWithin_right_of_isModeHelmholtzODE_of_derivWithin_left_eq_zero hγ_lo hres0' hode0 hbc0
  have hd1 :=
    derivWithin_left_of_isModeHelmholtzODE_of_derivWithin_right_eq_zero hγ_hi hres1' hPrev1 hbcPrev1
  rw [interfacePos_sub_neg_half] at hd0; rw [half_sub_interfacePos] at hd1
  change derivWithin u0Next (Icc (-ℓ / 2) (interfacePos ℓ t)) (interfacePos ℓ t) +
        lam01 * u0Next (interfacePos ℓ t) =
      derivWithin u1Prev (Icc (interfacePos ℓ t) (ℓ / 2)) (interfacePos ℓ t) +
        lam01 * u1Prev (interfacePos ℓ t) at htr0
  rw [hd0, hd1] at htr0; rw [neumannCavityDtNSymbol01_def, neumannCavityDtNSymbol10_def]
  linear_combination htr0

/-- Single-step interface amplitude recurrence on $[\gamma(t), \ell/2]$ for
`IsNeumannFourierModeSchwarzStep`:
$(\lambda_{10} + \lambda_{01}^{\mathrm{c,dtn,neumann}}) P_1^{n+1} =
(\lambda_{10} - \lambda_{10}^{\mathrm{c,dtn,neumann}}) P_0^n$. -/
theorem IsNeumannFourierModeSchwarzStep.interface_rel1 {ℓ t k s : ℝ} {lam01 lam10 : ℂ}
    {u0Prev u1Prev u0Next u1Next : ℝ → ℂ} (hℓ : 0 < ℓ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hres0 : IsSubdomainNeumannNonResonant (subdomainLen01 ℓ t) k s)
    (hres1 : IsSubdomainNeumannNonResonant (subdomainLen10 ℓ t) k s)
    (hPrev0 : IsModeHelmholtzODE k s (Icc (-ℓ / 2) (interfacePos ℓ t)) u0Prev)
    (hbcPrev0 : derivWithin u0Prev (Icc (-ℓ / 2) (interfacePos ℓ t)) (-ℓ / 2) = 0)
    (hStep : IsNeumannFourierModeSchwarzStep ℓ t k s lam01 lam10 u0Prev u1Prev u0Next u1Next) :
    (lam10 + neumannCavityDtNSymbol01 ℓ t k s) * u1Next (interfacePos ℓ t) =
      (lam10 - neumannCavityDtNSymbol10 ℓ t k s) * u0Prev (interfacePos ℓ t) := by
  obtain ⟨hγ_lo, hγ_hi, hres0', hres1'⟩ := neumann_subdomain_interval_props hℓ ht hres0 hres1
  rcases hStep with ⟨_, _, _, hode1, htr1, hbc1⟩
  have hd1 :=
    derivWithin_left_of_isModeHelmholtzODE_of_derivWithin_right_eq_zero hγ_hi hres1' hode1 hbc1
  have hd0 :=
    derivWithin_right_of_isModeHelmholtzODE_of_derivWithin_left_eq_zero hγ_lo hres0' hPrev0 hbcPrev0
  rw [interfacePos_sub_neg_half] at hd0; rw [half_sub_interfacePos] at hd1
  change -derivWithin u1Next (Icc (interfacePos ℓ t) (ℓ / 2)) (interfacePos ℓ t) +
        lam10 * u1Next (interfacePos ℓ t) =
      -derivWithin u0Prev (Icc (-ℓ / 2) (interfacePos ℓ t)) (interfacePos ℓ t) +
        lam10 * u0Prev (interfacePos ℓ t) at htr1
  rw [hd1, hd0] at htr1; rw [neumannCavityDtNSymbol01_def, neumannCavityDtNSymbol10_def]
  linear_combination htr1

/-- **Neumann two-step non-overlapping Schwarz convergence theorem.**
After two parallel Schwarz steps with hard-wall boundary conditions at $x = \pm\ell/2$, the
interface mode amplitudes are multiplied by `neumannSchwarzConvFactorSq ℓ t k s lam01 lam10`. -/
theorem IsNeumannFourierModeSchwarzStep.two_step_convFactorSq {ℓ t k s : ℝ} {lam01 lam10 : ℂ}
    {u0_0 u1_0 u0_1 u1_1 u0_2 u1_2 : ℝ → ℂ} (hℓ : 0 < ℓ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hres0 : IsSubdomainNeumannNonResonant (subdomainLen01 ℓ t) k s)
    (hres1 : IsSubdomainNeumannNonResonant (subdomainLen10 ℓ t) k s)
    (hPrev0 : IsModeHelmholtzODE k s (Icc (-ℓ / 2) (interfacePos ℓ t)) u0_0)
    (hbcPrev0 : derivWithin u0_0 (Icc (-ℓ / 2) (interfacePos ℓ t)) (-ℓ / 2) = 0)
    (hPrev1 : IsModeHelmholtzODE k s (Icc (interfacePos ℓ t) (ℓ / 2)) u1_0)
    (hbcPrev1 : derivWithin u1_0 (Icc (interfacePos ℓ t) (ℓ / 2)) (ℓ / 2) = 0)
    (hStep1 : IsNeumannFourierModeSchwarzStep ℓ t k s lam01 lam10 u0_0 u1_0 u0_1 u1_1)
    (hStep2 : IsNeumannFourierModeSchwarzStep ℓ t k s lam01 lam10 u0_1 u1_1 u0_2 u1_2)
    (hden0 : lam01 + neumannCavityDtNSymbol10 ℓ t k s ≠ 0)
    (hden1 : lam10 + neumannCavityDtNSymbol01 ℓ t k s ≠ 0) :
    u0_2 (interfacePos ℓ t) =
        neumannSchwarzConvFactorSq ℓ t k s lam01 lam10 * u0_0 (interfacePos ℓ t) ∧
      u1_2 (interfacePos ℓ t) =
        neumannSchwarzConvFactorSq ℓ t k s lam01 lam10 * u1_0 (interfacePos ℓ t) := by
  have r0_2 := hStep2.interface_rel0 hℓ ht hres0 hres1 hStep1.2.2.2.1 hStep1.2.2.2.2.2
  have r1_1 := hStep1.interface_rel1 hℓ ht hres0 hres1 hPrev0 hbcPrev0
  have r1_2 := hStep2.interface_rel1 hℓ ht hres0 hres1 hStep1.1 hStep1.2.2.1
  have r0_1 := hStep1.interface_rel0 hℓ ht hres0 hres1 hPrev1 hbcPrev1
  rw [neumannSchwarzConvFactorSq_def]
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero hden0 hden1)
    calc (lam01 + neumannCavityDtNSymbol10 ℓ t k s) *
            (lam10 + neumannCavityDtNSymbol01 ℓ t k s) * u0_2 (interfacePos ℓ t)
        = (lam10 + neumannCavityDtNSymbol01 ℓ t k s) *
            ((lam01 - neumannCavityDtNSymbol01 ℓ t k s) * u1_1 (interfacePos ℓ t)) := by
          rw [← r0_2]; ring
      _ = (lam01 - neumannCavityDtNSymbol01 ℓ t k s) *
            ((lam10 - neumannCavityDtNSymbol10 ℓ t k s) * u0_0 (interfacePos ℓ t)) := by
          rw [← r1_1]; ring
      _ = (lam01 + neumannCavityDtNSymbol10 ℓ t k s) *
            (lam10 + neumannCavityDtNSymbol01 ℓ t k s) *
            (((lam01 - neumannCavityDtNSymbol01 ℓ t k s) /
                (lam01 + neumannCavityDtNSymbol10 ℓ t k s)) *
              ((lam10 - neumannCavityDtNSymbol10 ℓ t k s) /
                (lam10 + neumannCavityDtNSymbol01 ℓ t k s)) *
              u0_0 (interfacePos ℓ t)) := by field_simp [hden0, hden1]
  · apply mul_left_cancel₀ (mul_ne_zero hden0 hden1)
    calc (lam01 + neumannCavityDtNSymbol10 ℓ t k s) *
            (lam10 + neumannCavityDtNSymbol01 ℓ t k s) * u1_2 (interfacePos ℓ t)
        = (lam01 + neumannCavityDtNSymbol10 ℓ t k s) *
            ((lam10 - neumannCavityDtNSymbol10 ℓ t k s) * u0_1 (interfacePos ℓ t)) := by
          rw [← r1_2]; ring
      _ = (lam10 - neumannCavityDtNSymbol10 ℓ t k s) *
            ((lam01 - neumannCavityDtNSymbol01 ℓ t k s) * u1_0 (interfacePos ℓ t)) := by
          rw [← r0_1]; ring
      _ = (lam01 + neumannCavityDtNSymbol10 ℓ t k s) *
            (lam10 + neumannCavityDtNSymbol01 ℓ t k s) *
            (((lam01 - neumannCavityDtNSymbol01 ℓ t k s) /
                (lam01 + neumannCavityDtNSymbol10 ℓ t k s)) *
              ((lam10 - neumannCavityDtNSymbol10 ℓ t k s) /
                (lam10 + neumannCavityDtNSymbol01 ℓ t k s)) *
              u1_0 (interfacePos ℓ t)) := by field_simp [hden0, hden1]

/-- **Exact two-step nilpotency of the optimal Neumann cavity DtN symbol in 1D.**
When $\lambda_{01} = \lambda_{01}^{\mathrm{c,dtn,neumann}}(s)$,
$\lambda_{10} = \lambda_{10}^{\mathrm{c,dtn,neumann}}(s)$, and their sum is nonzero, two parallel
Schwarz iterations annihilate the error identically across both subdomains. -/
theorem IsNeumannFourierModeSchwarzStep.eq_zero_of_two_step_neumannCavityDtNSymbol {ℓ t k s : ℝ}
    {u0_0 u1_0 u0_1 u1_1 u0_2 u1_2 : ℝ → ℂ} (hℓ : 0 < ℓ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hres0 : IsSubdomainNeumannNonResonant (subdomainLen01 ℓ t) k s)
    (hres1 : IsSubdomainNeumannNonResonant (subdomainLen10 ℓ t) k s)
    (hPrev0 : IsModeHelmholtzODE k s (Icc (-ℓ / 2) (interfacePos ℓ t)) u0_0)
    (hbcPrev0 : derivWithin u0_0 (Icc (-ℓ / 2) (interfacePos ℓ t)) (-ℓ / 2) = 0)
    (hPrev1 : IsModeHelmholtzODE k s (Icc (interfacePos ℓ t) (ℓ / 2)) u1_0)
    (hbcPrev1 : derivWithin u1_0 (Icc (interfacePos ℓ t) (ℓ / 2)) (ℓ / 2) = 0)
    (hStep1 : IsNeumannFourierModeSchwarzStep ℓ t k s
      (neumannCavityDtNSymbol01 ℓ t k s) (neumannCavityDtNSymbol10 ℓ t k s)
      u0_0 u1_0 u0_1 u1_1)
    (hStep2 : IsNeumannFourierModeSchwarzStep ℓ t k s
      (neumannCavityDtNSymbol01 ℓ t k s) (neumannCavityDtNSymbol10 ℓ t k s)
      u0_1 u1_1 u0_2 u1_2)
    (hsum : (neumannCavityDtNSymbol01 ℓ t k s : ℂ) + neumannCavityDtNSymbol10 ℓ t k s ≠ 0) :
    (∀ x ∈ Icc (-ℓ / 2) (interfacePos ℓ t), u0_2 x = 0) ∧
      (∀ x ∈ Icc (interfacePos ℓ t) (ℓ / 2), u1_2 x = 0) := by
  have hsum' : (neumannCavityDtNSymbol10 ℓ t k s : ℂ) + neumannCavityDtNSymbol01 ℓ t k s ≠ 0 := by
    rwa [add_comm]
  obtain ⟨hu0_γ, hu1_γ⟩ := hStep1.two_step_convFactorSq hℓ ht hres0 hres1 hPrev0 hbcPrev0
    hPrev1 hbcPrev1 hStep2 hsum hsum'
  rw [neumannSchwarzConvFactorSq_neumannCavityDtNSymbol01, zero_mul] at hu0_γ hu1_γ
  obtain ⟨hγ_lo, hγ_hi, hres0', hres1'⟩ := neumann_subdomain_interval_props hℓ ht hres0 hres1
  exact ⟨fun x hx ↦ by
      rw [eq_mul_cosh_div_cosh_of_isModeHelmholtzODE_of_derivWithin_left_eq_zero hγ_lo hres0'
        hStep2.1 hStep2.2.2.1 hx, hu0_γ, zero_mul],
    fun x hx ↦ by
      rw [eq_mul_cosh_div_cosh_of_isModeHelmholtzODE_of_derivWithin_right_eq_zero hγ_hi hres1'
        hStep2.2.2.2.1 hStep2.2.2.2.2.2 hx, hu1_γ, zero_mul]⟩

/-- Propagating-mode non-vacuity benchmark: at $\ell = 1$, $t = 1/2$, $k = 1$, and $s = 0$
($s^2 < k^2$), both subdomains satisfy `IsSubdomainNeumannNonResonant`, the optimal Neumann DtN
symbol sum is nonzero, and $u_0(x) = \cosh(\alpha(x + 1/2))$ is a nontrivial hard-wall mode
solution. -/
theorem neumann_propagating_nonvacuity_witness :
    let ℓ : ℝ := 1
    let t : ℝ := 1 / 2
    let k : ℝ := 1
    let s : ℝ := 0
    let u0 : ℝ → ℂ := fun x ↦ Complex.cosh (modeExponent k s * ((x : ℂ) - (-ℓ / 2 : ℝ)))
    IsSubdomainNeumannNonResonant (subdomainLen01 ℓ t) k s ∧
      IsSubdomainNeumannNonResonant (subdomainLen10 ℓ t) k s ∧
      (neumannCavityDtNSymbol01 ℓ t k s : ℂ) + neumannCavityDtNSymbol10 ℓ t k s ≠ 0 ∧
      IsModeHelmholtzODE k s (Icc (-ℓ / 2) (interfacePos ℓ t)) u0 ∧
      derivWithin u0 (Icc (-ℓ / 2) (interfacePos ℓ t)) (-ℓ / 2) = 0 ∧
      u0 (interfacePos ℓ t) ≠ 0 := by
  intro ℓ t k s u0
  have hlen0 : subdomainLen01 ℓ t = 1 / 2 := by rw [subdomainLen01_def]; norm_num [ℓ, t]
  have hlen1 : subdomainLen10 ℓ t = 1 / 2 := by rw [subdomainLen10_def]; norm_num [ℓ, t]
  have hγ : interfacePos ℓ t = 0 := by rw [interfacePos_def]; norm_num [ℓ, t]
  have hhalf_lt_pi2 : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.two_le_pi]
  have hcos_pos : 0 < Real.cos (1 / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhalf_lt_pi2⟩
  have hsin_pos : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  have hres : IsSubdomainNeumannNonResonant (1 / 2) k s := by
    rw [isSubdomainNeumannNonResonant_iff]
    refine ⟨by norm_num, fun _ ↦ ?_⟩
    have hsq : Real.sqrt (k ^ 2 - s ^ 2) = 1 := by norm_num [k, s]
    rw [hsq, mul_one]; exact hcos_pos.ne'
  have hlt : s ^ 2 < k ^ 2 := by norm_num [k, s]
  have hsym : neumannCavityDtNSymbol (1 / 2) k s = -Real.tan (1 / 2) := by
    rw [neumannCavityDtNSymbol_of_lt hlt]
    have hsq : Real.sqrt (k ^ 2 - s ^ 2) = 1 := by norm_num [k, s]
    rw [hsq]; norm_num
  have htan_pos : 0 < Real.tan (1 / 2) := by
    rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos_pos
  have hab : -ℓ / 2 < interfacePos ℓ t := by rw [hγ]; norm_num [ℓ]
  have hode : IsModeHelmholtzODE k s (Icc (-ℓ / 2) (interfacePos ℓ t)) u0 := by
    simpa [u0] using isModeHelmholtzODE_cosh_add_sinh k s (-ℓ / 2) (interfacePos ℓ t) hab 1 0
  have hderiv_left : derivWithin u0 (Icc (-ℓ / 2) (interfacePos ℓ t)) (-ℓ / 2) = 0 := by
    have hlin : HasDerivAt (fun y : ℝ ↦ modeExponent k s * ((y : ℂ) - (-ℓ / 2 : ℝ)))
        (modeExponent k s) (-ℓ / 2) := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := -ℓ / 2)).sub_const _).const_mul _
    have hcosh_d : HasDerivAt u0
        (modeExponent k s *
          Complex.sinh (modeExponent k s * (((-ℓ / 2 : ℝ) : ℂ) - (-ℓ / 2 : ℝ)))) (-ℓ / 2) := by
      simpa [u0, Function.comp_def, mul_comm] using (Complex.hasDerivAt_cosh _).comp (-ℓ / 2) hlin
    rw [hcosh_d.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab _ (left_mem_Icc.mpr hab.le)),
      sub_self, mul_zero, Complex.sinh_zero, mul_zero]
  refine ⟨hlen0 ▸ hres, hlen1 ▸ hres, ?_, hode, hderiv_left, ?_⟩
  · rw [neumannCavityDtNSymbol01_def, neumannCavityDtNSymbol10_def, hlen0, hlen1, hsym]
    exact_mod_cast (by linarith : (-Real.tan (1 / 2) : ℝ) + -Real.tan (1 / 2) ≠ 0)
  · rw [hγ]
    have harg : modeExponent k s * (((0 : ℝ) : ℂ) - (-ℓ / 2 : ℝ)) =
        -(((1 / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [modeExponent_of_lt hlt]
      have hsq : Real.sqrt (k ^ 2 - s ^ 2) = 1 := by norm_num [k, s]
      rw [hsq]; push_cast [ℓ]; ring
    change Complex.cosh (modeExponent k s * (((0 : ℝ) : ℂ) - (-ℓ / 2 : ℝ))) ≠ 0
    rw [harg, Complex.cosh_neg, Complex.cosh_mul_I, ← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr hcos_pos.ne'

end NeumannBoundaryConditions

/-! ### 3. Zeroth-order, Mittag-Leffler, and Lambert–Padé localizations -/

section NeumannLocalizations

/-- Zeroth-order normal-incidence Fourier symbol $\lambda^{\mathrm{c,oo0,neumann}}(L, k) =
-k \tan(k L)$. -/
def neumannCavityOO0Symbol (L k : ℝ) : ℝ := -k * Real.tan (k * L)

/-- Definitional expansion of `Papers.arxiv_2205_06518.neumannCavityOO0Symbol`. -/
theorem neumannCavityOO0Symbol_def (L k : ℝ) :
    neumannCavityOO0Symbol L k = -k * Real.tan (k * L) := rfl

/-- For $k \ge 0$, evaluating `neumannCavityDtNSymbol L k s` at $s = 0$ yields
`neumannCavityOO0Symbol L k`. -/
theorem neumannCavityDtNSymbol_zero_right {L k : ℝ} (hk : 0 ≤ k) :
    neumannCavityDtNSymbol L k 0 = neumannCavityOO0Symbol L k := by
  rcases eq_or_lt_of_le hk with rfl | hk_pos
  · rw [neumannCavityDtNSymbol_of_eq rfl, neumannCavityOO0Symbol_def]; simp
  · have hlt : (0 : ℝ) ^ 2 < k ^ 2 := by nlinarith
    rw [neumannCavityDtNSymbol_of_lt hlt, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hk,
      mul_comm L k, neumannCavityOO0Symbol_def]

/-- $N$-term truncated Mittag-Leffler Fourier symbol
$\lambda^{\mathrm{c,ml}(N),\mathrm{neumann}}(L, k, s) =
\frac{2}{L} \sum_{n=0}^{N-1} \frac{k^2 - s^2}{(k^2 - s^2) - ((n + 1/2)\pi / L)^2}$. -/
def neumannCavityMLSymbol (N : ℕ) (L k s : ℝ) : ℝ :=
  (2 / L) * ∑ n ∈ Finset.range N,
    (k ^ 2 - s ^ 2) / ((k ^ 2 - s ^ 2) - (((n : ℝ) + 1 / 2) * Real.pi / L) ^ 2)

/-- Definitional expansion of `Papers.arxiv_2205_06518.neumannCavityMLSymbol`. -/
theorem neumannCavityMLSymbol_def (N : ℕ) (L k s : ℝ) :
    neumannCavityMLSymbol N L k s =
      (2 / L) * ∑ n ∈ Finset.range N,
        (k ^ 2 - s ^ 2) / ((k ^ 2 - s ^ 2) - (((n : ℝ) + 1 / 2) * Real.pi / L) ^ 2) := rfl

/-- Transverse sine-mode operator $\mathrm{Op}\{\lambda^{\mathrm{c,ml}(N),\mathrm{neumann}}\}$
associated with `neumannCavityMLSymbol`. -/
def neumannCavityMLOp (N : ℕ) (h L k : ℝ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
  sineSymbolOp h (fun s ↦ (neumannCavityMLSymbol N L k s : ℂ))

/-- Definitional expansion of `Papers.arxiv_2205_06518.neumannCavityMLOp`. -/
theorem neumannCavityMLOp_def (N : ℕ) (h L k : ℝ) :
    neumannCavityMLOp N h L k =
      sineSymbolOp h (fun s ↦ (neumannCavityMLSymbol N L k s : ℂ)) := rfl

/-- Action of `neumannCavityMLOp N h L k` on any admissible transverse sine mode $s \in \mathbb{S}$
($h > 0$). -/
theorem neumannCavityMLOp_sine {N : ℕ} {h L k s : ℝ} (hh : 0 < h) (hs : s ∈ fourierFreqSet h) :
    neumannCavityMLOp N h L k (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ (neumannCavityMLSymbol N L k s : ℂ) * Complex.ofReal (Real.sin (s * y)) :=
  sineSymbolOp_sine hh _ hs

/-- **Exact Mittag-Leffler partial-fraction expansion of `neumannCavityDtNSymbol`** across all
three regimes ($s^2 < k^2$, $s^2 = k^2$, and $s^2 > k^2$) whenever `IsSubdomainNeumannNonResonant`:
$\lambda^{\mathrm{c,dtn,neumann}}(L, k, s) =
\frac{2}{L} \sum_{n=0}^\infty \frac{k^2 - s^2}{(k^2 - s^2) - ((n + 1/2)\pi / L)^2}$. -/
theorem neumannCavityDtNSymbol_eq_two_div_mul_tsum {L k s : ℝ}
    (hres : IsSubdomainNeumannNonResonant L k s) :
    neumannCavityDtNSymbol L k s =
      (2 / L) * ∑' n : ℕ,
        (k ^ 2 - s ^ 2) / ((k ^ 2 - s ^ 2) - (((n : ℝ) + 1 / 2) * Real.pi / L) ^ 2) := by
  obtain ⟨hL, hpoles⟩ := (isSubdomainNeumannNonResonant_iff_ne_half_int_pi L k s).mp hres
  rcases lt_trichotomy (s ^ 2) (k ^ 2) with hlt | heq | hgt
  · rw [neumannCavityDtNSymbol_of_lt hlt]
    set x : ℝ := Real.sqrt (k ^ 2 - s ^ 2)
    have hx_sq : x ^ 2 = k ^ 2 - s ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hlt.le)
    have hm := Real.mul_tan_mul_eq_neg_two_div_mul_tsum hL.ne' (hpoles hlt)
    calc -x * Real.tan (L * x) = -(x * Real.tan (L * x)) := by ring
      _ = -(-(2 / L) * ∑' n : ℕ, x ^ 2 / (x ^ 2 - (((n : ℝ) + 1 / 2) * Real.pi / L) ^ 2)) := by
            rw [hm]
      _ = (2 / L) * ∑' n : ℕ,
            (k ^ 2 - s ^ 2) / ((k ^ 2 - s ^ 2) - (((n : ℝ) + 1 / 2) * Real.pi / L) ^ 2) := by
            rw [hx_sq]; ring
  · rw [neumannCavityDtNSymbol_of_eq heq, heq, sub_self]; simp
  · rw [neumannCavityDtNSymbol_of_gt hgt]
    set x : ℝ := Real.sqrt (s ^ 2 - k ^ 2)
    have hx_sq : k ^ 2 - s ^ 2 = -(x ^ 2) := by
      rw [Real.sq_sqrt (sub_nonneg.mpr hgt.le)]; ring
    rw [Real.mul_tanh_mul_eq_two_div_mul_tsum hL.ne' x]
    congr 1; refine tsum_congr fun n ↦ ?_
    rw [hx_sq, show -(x ^ 2) - (((n : ℝ) + 1 / 2) * Real.pi / L) ^ 2 =
      -(x ^ 2 + (((n : ℝ) + 1 / 2) * Real.pi / L) ^ 2) by ring, neg_div_neg_eq]

/-- **Pointwise convergence of `neumannCavityMLSymbol N L k s` to `neumannCavityDtNSymbol L k s`**
as $N \to \infty$ across all three regimes under `IsSubdomainNeumannNonResonant L k s`. -/
theorem tendsto_neumannCavityMLSymbol {L k s : ℝ} (hres : IsSubdomainNeumannNonResonant L k s) :
    Tendsto (fun N : ℕ ↦ neumannCavityMLSymbol N L k s) atTop
      (𝓝 (neumannCavityDtNSymbol L k s)) := by
  obtain ⟨hL, hpoles⟩ := (isSubdomainNeumannNonResonant_iff_ne_half_int_pi L k s).mp hres
  rcases lt_trichotomy (s ^ 2) (k ^ 2) with hlt | heq | hgt
  · rw [neumannCavityDtNSymbol_of_lt hlt]
    set x : ℝ := Real.sqrt (k ^ 2 - s ^ 2)
    have hx_sq : x ^ 2 = k ^ 2 - s ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hlt.le)
    have ht := (Real.tendsto_sum_mul_tan_mul hL.ne' (hpoles hlt)).neg
    rw [neg_mul_eq_neg_mul] at ht
    exact ht.congr fun N ↦ by rw [neumannCavityMLSymbol_def, ← hx_sq]; ring
  · rw [neumannCavityDtNSymbol_of_eq heq]
    have h0 : ∀ N : ℕ, neumannCavityMLSymbol N L k s = 0 := fun N ↦ by
      rw [neumannCavityMLSymbol_def, heq, sub_self]; simp
    simpa only [h0] using tendsto_const_nhds
  · rw [neumannCavityDtNSymbol_of_gt hgt]
    set x : ℝ := Real.sqrt (s ^ 2 - k ^ 2)
    have hx_sq : k ^ 2 - s ^ 2 = -(x ^ 2) := by
      rw [Real.sq_sqrt (sub_nonneg.mpr hgt.le)]; ring
    refine (Real.tendsto_sum_mul_tanh_mul hL.ne' x).congr fun N ↦ ?_
    rw [neumannCavityMLSymbol_def]; congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hx_sq, show -(x ^ 2) - (((n : ℝ) + 1 / 2) * Real.pi / L) ^ 2 =
      -(x ^ 2 + (((n : ℝ) + 1 / 2) * Real.pi / L) ^ 2) by ring, neg_div_neg_eq]

/-- $m$-th Lambert–Padé rational Fourier symbol
$\lambda^{\mathrm{c,pade}(m),\mathrm{neumann}}(L, k, s) =
L (s^2 - k^2) Q_m(L^2 (k^2 - s^2)) / P_m(L^2 (k^2 - s^2))$ localizing the Neumann cavity DtN map. -/
def neumannCavityPadeSymbol (m : ℕ) (L k s : ℝ) : ℝ :=
  L * (s ^ 2 - k ^ 2) * (Polynomial.padeCotDen m).eval (L ^ 2 * (k ^ 2 - s ^ 2)) /
    (Polynomial.padeCotNum m).eval (L ^ 2 * (k ^ 2 - s ^ 2))

/-- Definitional expansion of `Papers.arxiv_2205_06518.neumannCavityPadeSymbol`. -/
theorem neumannCavityPadeSymbol_def (m : ℕ) (L k s : ℝ) :
    neumannCavityPadeSymbol m L k s =
      L * (s ^ 2 - k ^ 2) * (Polynomial.padeCotDen m).eval (L ^ 2 * (k ^ 2 - s ^ 2)) /
        (Polynomial.padeCotNum m).eval (L ^ 2 * (k ^ 2 - s ^ 2)) := rfl

/-- Transverse sine-mode operator $\mathrm{Op}\{\lambda^{\mathrm{c,pade}(m),\mathrm{neumann}}\}$
associated with `neumannCavityPadeSymbol`. -/
def neumannCavityPadeOp (m : ℕ) (h L k : ℝ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
  sineSymbolOp h (fun s ↦ (neumannCavityPadeSymbol m L k s : ℂ))

/-- Definitional expansion of `Papers.arxiv_2205_06518.neumannCavityPadeOp`. -/
theorem neumannCavityPadeOp_def (m : ℕ) (h L k : ℝ) :
    neumannCavityPadeOp m h L k =
      sineSymbolOp h (fun s ↦ (neumannCavityPadeSymbol m L k s : ℂ)) := rfl

/-- Action of `neumannCavityPadeOp m h L k` on any admissible transverse sine mode
$s \in \mathbb{S}$ ($h > 0$). -/
theorem neumannCavityPadeOp_sine {m : ℕ} {h L k s : ℝ} (hh : 0 < h) (hs : s ∈ fourierFreqSet h) :
    neumannCavityPadeOp m h L k (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ (neumannCavityPadeSymbol m L k s : ℂ) * Complex.ofReal (Real.sin (s * y)) :=
  sineSymbolOp_sine hh _ hs

/-- Closed-form $(m + 1)$-st convergent `(Polynomial.lambertTanContFract z).convs (m + 1) =
z ^ 2 * Q_m(z ^ 2) / P_m(z ^ 2)`. -/
theorem lambertTanContFract_convs_succ (z : ℝ) (m : ℕ) :
    (Polynomial.lambertTanContFract z).convs (m + 1) =
      z ^ 2 * (Polynomial.padeCotDen m).eval (z ^ 2) /
        (Polynomial.padeCotNum m).eval (z ^ 2) := by
  rw [GenContFract.convs, Polynomial.nums_lambertTanContFract_succ,
    Polynomial.dens_lambertTanContFract_succ]

/-- Pointwise convergence of `(Polynomial.lambertTanContFract z).convs (m + 1)` to $z \tan z$ away
from half-integer poles $z \in (\mathbb{Z} + 1/2)\pi$. -/
theorem tendsto_lambertTanContFract_convs_succ {z : ℝ}
    (hz : ∀ r : ℤ, z ≠ ((r : ℝ) + 1 / 2) * Real.pi) :
    Tendsto (fun m : ℕ ↦ (Polynomial.lambertTanContFract z).convs (m + 1))
      atTop (𝓝 (z * Real.tan z)) := by
  simpa only [lambertTanContFract_convs_succ] using
    (Polynomial.tendsto_padeTan_eval_sq_mul_tan hz).2

/-- Across the propagating and cutoff regimes ($s^2 \le k^2$, $L \neq 0$),
`neumannCavityPadeSymbol m L k s` equals $-L^{-1}$ times the $(m + 1)$-st convergent of
`Polynomial.lambertTanContFract (L * Real.sqrt (k ^ 2 - s ^ 2))`. -/
theorem neumannCavityPadeSymbol_eq_neg_inv_mul_lambertTanContFract_convs (m : ℕ) {L k s : ℝ}
    (hL : L ≠ 0) (hs : s ^ 2 ≤ k ^ 2) :
    neumannCavityPadeSymbol m L k s =
      -L⁻¹ * (Polynomial.lambertTanContFract (L * Real.sqrt (k ^ 2 - s ^ 2))).convs (m + 1) := by
  rw [lambertTanContFract_convs_succ, neumannCavityPadeSymbol_def]
  have hsq : (L * Real.sqrt (k ^ 2 - s ^ 2)) ^ 2 = L ^ 2 * (k ^ 2 - s ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hs)]
  rw [hsq]; field_simp [hL]; ring

/-- **Eventual denominator nonvanishing and pointwise convergence of `neumannCavityPadeSymbol`**
to `neumannCavityDtNSymbol L k s` as $m \to \infty$ across all three regimes ($s^2 < k^2$,
$s^2 = k^2$, and $s^2 > k^2$) whenever `IsSubdomainNeumannNonResonant L k s`. -/
theorem tendsto_neumannCavityPadeSymbol {L k s : ℝ} (hres : IsSubdomainNeumannNonResonant L k s) :
    (∀ᶠ m : ℕ in atTop, (Polynomial.padeCotNum m).eval (L ^ 2 * (k ^ 2 - s ^ 2)) ≠ 0) ∧
      Tendsto (fun m : ℕ ↦ neumannCavityPadeSymbol m L k s) atTop
        (𝓝 (neumannCavityDtNSymbol L k s)) := by
  obtain ⟨hL, hpoles⟩ := (isSubdomainNeumannNonResonant_iff_ne_half_int_pi L k s).mp hres
  rcases le_or_gt (s ^ 2) (k ^ 2) with hle | hgt
  · set z : ℝ := L * Real.sqrt (k ^ 2 - s ^ 2)
    have hz_sq : z ^ 2 = L ^ 2 * (k ^ 2 - s ^ 2) := by
      dsimp [z]; rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hle)]
    have hz_poles : ∀ r : ℤ, z ≠ ((r : ℝ) + 1 / 2) * Real.pi := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · intro r hr
        have hz0 : z = 0 := by dsimp [z]; rw [heq, sub_self, Real.sqrt_zero, mul_zero]
        rw [hz0] at hr
        have hr0 : (r : ℝ) + 1 / 2 ≠ 0 := fun h0 ↦ by
          have h2R : (2 * (r : ℝ) + 1 : ℝ) = 0 := by linarith
          have h2Z : 2 * r + 1 = 0 := by exact_mod_cast h2R
          omega
        exact mul_ne_zero hr0 Real.pi_ne_zero hr.symm
      · exact hpoles hlt
    obtain ⟨hne, htend⟩ := Polynomial.tendsto_padeTan_eval_sq_mul_tan hz_poles
    rw [hz_sq] at hne
    refine ⟨hne, ?_⟩
    have hmul := htend.const_mul (-L⁻¹)
    have hlim : -L⁻¹ * (z * Real.tan z) = neumannCavityDtNSymbol L k s := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hz0 : z = 0 := by dsimp [z]; rw [heq, sub_self, Real.sqrt_zero, mul_zero]
        rw [hz0, zero_mul, mul_zero, neumannCavityDtNSymbol_of_eq heq]
      · rw [neumannCavityDtNSymbol_of_lt hlt]; dsimp [z]; field_simp [hL.ne']
    rw [hlim] at hmul
    refine hmul.congr fun m ↦ ?_
    rw [neumannCavityPadeSymbol_eq_neg_inv_mul_lambertTanContFract_convs m hL.ne' hle,
      lambertTanContFract_convs_succ]
  · set α : ℝ := Real.sqrt (s ^ 2 - k ^ 2)
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (sub_pos.mpr hgt)
    have hα_sq : α ^ 2 = s ^ 2 - k ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hgt.le)
    set y : ℝ := L * α
    have hy_pos : 0 < y := mul_pos hL hα_pos
    have hw_eq : L ^ 2 * (k ^ 2 - s ^ 2) = -(y ^ 2) := by
      dsimp [y]; rw [mul_pow, hα_sq]; ring
    have hmem : -(y ^ 2) ∈ Icc (-(y ^ 2)) (y ^ 2) := ⟨le_rfl, by nlinarith [sq_nonneg y]⟩
    have hnum : Tendsto
        (fun m : ℕ ↦ (Polynomial.padeCotNum m).eval (-(y ^ 2)) / ((2 * m + 1)‼ : ℝ))
        atTop (𝓝 (Real.cosh y)) := by
      simpa [Polynomial.evenCos_neg_sq] using
        (Polynomial.tendstoUniformlyOn_padeCotNum_div (y ^ 2)).tendsto_at hmem
    have hden : Tendsto
        (fun m : ℕ ↦ (Polynomial.padeCotDen m).eval (-(y ^ 2)) / ((2 * m + 1)‼ : ℝ))
        atTop (𝓝 (Real.sinh y / y)) := by
      have h := (Polynomial.tendstoUniformlyOn_padeCotDen_div (y ^ 2)).tendsto_at hmem
      rwa [Polynomial.evenSinc_neg_sq, ite_eq_right hy_pos.ne'] at h
    have hcosh_ne : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
    have hne : ∀ᶠ m : ℕ in atTop, (Polynomial.padeCotNum m).eval (-(y ^ 2)) ≠ 0 :=
      (hnum.eventually_ne hcosh_ne).mono fun m hm hev ↦ hm (by simp [hev])
    rw [hw_eq]; refine ⟨hne, ?_⟩
    have hdiv := (hden.const_mul (L * (s ^ 2 - k ^ 2))).div hnum hcosh_ne
    have htarget : L * (s ^ 2 - k ^ 2) * (Real.sinh y / y) / Real.cosh y =
        neumannCavityDtNSymbol L k s := by
      rw [neumannCavityDtNSymbol_of_gt hgt, Real.tanh_eq_sinh_div_cosh]
      change L * (s ^ 2 - k ^ 2) * (Real.sinh y / y) / Real.cosh y =
        α * (Real.sinh y / Real.cosh y)
      rw [← hα_sq]; dsimp [y]; field_simp [hL.ne', hα_pos.ne', hcosh_ne]
    rw [htarget] at hdiv
    refine hdiv.congr fun m ↦ ?_
    have hdf : ((2 * m + 1)‼ : ℝ) ≠ 0 := by positivity
    dsimp only [Pi.div_apply]
    rw [neumannCavityPadeSymbol_def, hw_eq]; field_simp [hdf]

end NeumannLocalizations

end Papers.arxiv_2205_06518

end
