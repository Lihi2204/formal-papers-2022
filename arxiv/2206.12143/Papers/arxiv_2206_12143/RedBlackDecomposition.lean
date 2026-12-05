module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr N. Vabishchevich, "Subdomain solution
   decomposition method for nonstationary problems", arXiv:2206.12143 (v1),
   https://arxiv.org/abs/2206.12143, DOI: https://doi.org/10.1016/j.jcp.2022.111679. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12143.SubdomainDecomposition
public import PaperLib.NumericalAnalysis.TimeIntegration.SolutionSplitting.SplitSchemes

/-!
# Red-Black Quadrant Decomposition, Block Decoupling, and Model Problem Stability

This module formalizes the two-color red-black four-quadrant domain decomposition, exact
five-point stencil block-diagonal decoupling, interface perimeter bounds, and model parabolic
test problem stability and non-vacuity witnesses from Section 5 of `arXiv:2206.12143v1`, proved
strictly under standard Lean axioms:

- **Four-quadrant and two-color red-black decompositions**: rectangular quadrants `quadrant00`,
  `quadrant11`, `quadrant01`, `quadrant10`, the four-subdomain cover `fourQuadrantCover`, and the
  enlarged two-color ($p = 2$) red-black cover `redBlackCover` ($\omega_1 = Q_{00} \cup Q_{11}$,
  $\omega_2 = Q_{01} \cup Q_{10}$), with pairwise disjointness and `IsNonOverlappingCover`.
- **Zero diagonal-quadrant five-point coupling and exact block-diagonal decoupling**: absence of
  five-point grid adjacency between opposite diagonal quadrants
  (`not_isGridNeighbor_quadrant00_quadrant11`, `not_isGridNeighbor_quadrant01_quadrant10`),
  pointwise locality of each color's diagonal block $R_\alpha A R_\alpha^*$, exact operator
  intertwining with the four individual quadrant blocks of `fourQuadrantCover`, and equivalence
  of each enlarged red-black implicit diagonal solve with four independent quadrant subproblems at
  the $p = 2$ stability thresholds $\sigma \ge 1$ (two-level) and $\sigma \ge \tfrac{1}{2}$
  (three-level).
- **Red-black interface zone cardinality and perimeter scaling**: universal cardinality bound
  `|(interfaceZone (redBlackCover N₁ N₂ m₁ m₂ α))| ≤ 2 * (N₁ + N₂)`, explicit perimeter bound
  `C_bdry / h₀` with $C_{\mathrm{bdry}} = 4 \max(l_1, l_2)$, and specialized $O(h^{-3/2})$
  subdomain projection norm estimate.
- **Model parabolic test problem and intended-domain joint witnesses**: unit-square coefficients
  `testK`, `testC`, localized heat source `testSourceRegion` and `testF`, elliptic coercivity of
  `testOp`, and complete existence, uniqueness, nontriviality, and unconditional energy stability
  witnesses on the $64 \times 64$ red-black grid ($\tau = 10^{-3}$, $N = 100$, $T = 0.1$) for the
  two-level, three-level, and alternating-triangular schemes, together with the four-subdomain
  overlapping cover `figTwoOverlappingCover` ($p = 4$, nontrivial synthesis kernel).
-/

public section

namespace Papers.arxiv_2206_12143

open scoped InnerProductSpace Papers.arxiv_2206_12143
open PaperLib.NumericalAnalysis.SolutionSplitting

/-! ### 1. Four-Quadrant and Two-Color Red-Black Non-Overlapping Decompositions -/

section RedBlackGeometry

/-- Bottom-left rectangular grid quadrant $Q_{00} = \{p \mid p_1 < m_1 \wedge p_2 < m_2\}$. -/
def quadrant00 (N₁ N₂ m₁ m₂ : ℕ) : Finset (Fin N₁ × Fin N₂) :=
  Finset.univ.filter fun p ↦ p.1.1 < m₁ ∧ p.2.1 < m₂

theorem quadrant00_def (N₁ N₂ m₁ m₂ : ℕ) :
    quadrant00 N₁ N₂ m₁ m₂ = Finset.univ.filter fun p ↦ p.1.1 < m₁ ∧ p.2.1 < m₂ := by rfl

@[simp, grind =]
theorem mem_quadrant00_iff (N₁ N₂ m₁ m₂ : ℕ) (p : Fin N₁ × Fin N₂) :
    p ∈ quadrant00 N₁ N₂ m₁ m₂ ↔ p.1.1 < m₁ ∧ p.2.1 < m₂ := by simp [quadrant00_def]

/-- Top-right rectangular grid quadrant $Q_{11} = \{p \mid m_1 \le p_1 \wedge m_2 \le p_2\}$. -/
def quadrant11 (N₁ N₂ m₁ m₂ : ℕ) : Finset (Fin N₁ × Fin N₂) :=
  Finset.univ.filter fun p ↦ m₁ ≤ p.1.1 ∧ m₂ ≤ p.2.1

theorem quadrant11_def (N₁ N₂ m₁ m₂ : ℕ) :
    quadrant11 N₁ N₂ m₁ m₂ = Finset.univ.filter fun p ↦ m₁ ≤ p.1.1 ∧ m₂ ≤ p.2.1 := by rfl

@[simp, grind =]
theorem mem_quadrant11_iff (N₁ N₂ m₁ m₂ : ℕ) (p : Fin N₁ × Fin N₂) :
    p ∈ quadrant11 N₁ N₂ m₁ m₂ ↔ m₁ ≤ p.1.1 ∧ m₂ ≤ p.2.1 := by simp [quadrant11_def]

/-- Top-left rectangular grid quadrant $Q_{01} = \{p \mid p_1 < m_1 \wedge m_2 \le p_2\}$. -/
def quadrant01 (N₁ N₂ m₁ m₂ : ℕ) : Finset (Fin N₁ × Fin N₂) :=
  Finset.univ.filter fun p ↦ p.1.1 < m₁ ∧ m₂ ≤ p.2.1

theorem quadrant01_def (N₁ N₂ m₁ m₂ : ℕ) :
    quadrant01 N₁ N₂ m₁ m₂ = Finset.univ.filter fun p ↦ p.1.1 < m₁ ∧ m₂ ≤ p.2.1 := by rfl

@[simp, grind =]
theorem mem_quadrant01_iff (N₁ N₂ m₁ m₂ : ℕ) (p : Fin N₁ × Fin N₂) :
    p ∈ quadrant01 N₁ N₂ m₁ m₂ ↔ p.1.1 < m₁ ∧ m₂ ≤ p.2.1 := by simp [quadrant01_def]

/-- Bottom-right rectangular grid quadrant $Q_{10} = \{p \mid m_1 \le p_1 \wedge p_2 < m_2\}$. -/
def quadrant10 (N₁ N₂ m₁ m₂ : ℕ) : Finset (Fin N₁ × Fin N₂) :=
  Finset.univ.filter fun p ↦ m₁ ≤ p.1.1 ∧ p.2.1 < m₂

theorem quadrant10_def (N₁ N₂ m₁ m₂ : ℕ) :
    quadrant10 N₁ N₂ m₁ m₂ = Finset.univ.filter fun p ↦ m₁ ≤ p.1.1 ∧ p.2.1 < m₂ := by rfl

@[simp, grind =]
theorem mem_quadrant10_iff (N₁ N₂ m₁ m₂ : ℕ) (p : Fin N₁ × Fin N₂) :
    p ∈ quadrant10 N₁ N₂ m₁ m₂ ↔ m₁ ≤ p.1.1 ∧ p.2.1 < m₂ := by simp [quadrant10_def]

/-- Four-subdomain rectangular quadrant decomposition indexed by `Fin 4` in the order
$(Q_{00}, Q_{11}, Q_{01}, Q_{10})$. -/
def fourQuadrantCover (N₁ N₂ m₁ m₂ : ℕ) : Fin 4 → Finset (Fin N₁ × Fin N₂) :=
  fun j ↦
    if j = 0 then quadrant00 N₁ N₂ m₁ m₂
    else if j = 1 then quadrant11 N₁ N₂ m₁ m₂
    else if j = 2 then quadrant01 N₁ N₂ m₁ m₂
    else quadrant10 N₁ N₂ m₁ m₂

theorem fourQuadrantCover_def (N₁ N₂ m₁ m₂ : ℕ) :
    fourQuadrantCover N₁ N₂ m₁ m₂ = fun j ↦
      if j = 0 then quadrant00 N₁ N₂ m₁ m₂
      else if j = 1 then quadrant11 N₁ N₂ m₁ m₂
      else if j = 2 then quadrant01 N₁ N₂ m₁ m₂
      else quadrant10 N₁ N₂ m₁ m₂ := by rfl

@[simp, grind =]
theorem fourQuadrantCover_zero (N₁ N₂ m₁ m₂ : ℕ) :
    fourQuadrantCover N₁ N₂ m₁ m₂ 0 = quadrant00 N₁ N₂ m₁ m₂ := by rfl

@[simp, grind =]
theorem fourQuadrantCover_one (N₁ N₂ m₁ m₂ : ℕ) :
    fourQuadrantCover N₁ N₂ m₁ m₂ 1 = quadrant11 N₁ N₂ m₁ m₂ := by rfl

@[simp, grind =]
theorem fourQuadrantCover_two (N₁ N₂ m₁ m₂ : ℕ) :
    fourQuadrantCover N₁ N₂ m₁ m₂ 2 = quadrant01 N₁ N₂ m₁ m₂ := by rfl

@[simp, grind =]
theorem fourQuadrantCover_three (N₁ N₂ m₁ m₂ : ℕ) :
    fourQuadrantCover N₁ N₂ m₁ m₂ 3 = quadrant10 N₁ N₂ m₁ m₂ := by rfl

/-- All four rectangular quadrants in `fourQuadrantCover` are pairwise disjoint. -/
theorem quadrant_pairwise_disjoint (N₁ N₂ m₁ m₂ : ℕ) :
    Pairwise fun i j : Fin 4 ↦
      Disjoint (fourQuadrantCover N₁ N₂ m₁ m₂ i) (fourQuadrantCover N₁ N₂ m₁ m₂ j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro p hpi hpj
  fin_cases i <;> fin_cases j <;> simp at hij hpi hpj <;> omega

/-- The four rectangular quadrants partition `Fin N₁ × Fin N₂` into a non-overlapping cover. -/
theorem fourQuadrantCover_isNonOverlappingCover (N₁ N₂ m₁ m₂ : ℕ) :
    IsNonOverlappingCover (fourQuadrantCover N₁ N₂ m₁ m₂) := by
  rw [isNonOverlappingCover_iff, isGridCover_iff]
  refine ⟨fun p ↦ ?_, quadrant_pairwise_disjoint N₁ N₂ m₁ m₂⟩
  by_cases h1 : p.1.1 < m₁ <;> by_cases h2 : p.2.1 < m₂
  · exact ⟨0, by simp [h1, h2]⟩
  · exact ⟨2, by simp [h1]; omega⟩
  · exact ⟨3, by simp [h2]; omega⟩
  · exact ⟨1, by simp; omega⟩

/-- Two-color ($p = 2$) enlarged red-black domain decomposition grouping opposite diagonal
quadrants into $\omega_0 = Q_{00} \cup Q_{11}$ and $\omega_1 = Q_{01} \cup Q_{10}$. -/
def redBlackCover (N₁ N₂ m₁ m₂ : ℕ) : Fin 2 → Finset (Fin N₁ × Fin N₂) :=
  fun α ↦
    if α = 0 then quadrant00 N₁ N₂ m₁ m₂ ∪ quadrant11 N₁ N₂ m₁ m₂
    else quadrant01 N₁ N₂ m₁ m₂ ∪ quadrant10 N₁ N₂ m₁ m₂

theorem redBlackCover_def (N₁ N₂ m₁ m₂ : ℕ) :
    redBlackCover N₁ N₂ m₁ m₂ = fun α ↦
      if α = 0 then quadrant00 N₁ N₂ m₁ m₂ ∪ quadrant11 N₁ N₂ m₁ m₂
      else quadrant01 N₁ N₂ m₁ m₂ ∪ quadrant10 N₁ N₂ m₁ m₂ := by rfl

@[simp, grind =]
theorem redBlackCover_zero (N₁ N₂ m₁ m₂ : ℕ) :
    redBlackCover N₁ N₂ m₁ m₂ 0 = quadrant00 N₁ N₂ m₁ m₂ ∪ quadrant11 N₁ N₂ m₁ m₂ := by rfl

@[simp, grind =]
theorem redBlackCover_one (N₁ N₂ m₁ m₂ : ℕ) :
    redBlackCover N₁ N₂ m₁ m₂ 1 = quadrant01 N₁ N₂ m₁ m₂ ∪ quadrant10 N₁ N₂ m₁ m₂ := by rfl

/-- When $0 < m_1 < N_1$ and $0 < m_2 < N_2$, all four quadrants are nonempty. -/
theorem quadrants_nonempty {N₁ N₂ m₁ m₂ : ℕ} (hm₁_pos : 0 < m₁) (hm₁_lt : m₁ < N₁)
    (hm₂_pos : 0 < m₂) (hm₂_lt : m₂ < N₂) :
    (quadrant00 N₁ N₂ m₁ m₂).Nonempty ∧ (quadrant11 N₁ N₂ m₁ m₂).Nonempty ∧
      (quadrant01 N₁ N₂ m₁ m₂).Nonempty ∧ (quadrant10 N₁ N₂ m₁ m₂).Nonempty :=
  ⟨⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp [hm₁_pos, hm₂_pos]⟩,
    ⟨(⟨m₁, hm₁_lt⟩, ⟨m₂, hm₂_lt⟩), by simp⟩,
    ⟨(⟨0, by omega⟩, ⟨m₂, hm₂_lt⟩), by simp [hm₁_pos]⟩,
    ⟨(⟨m₁, hm₁_lt⟩, ⟨0, by omega⟩), by simp [hm₂_pos]⟩⟩

/-- `redBlackCover` covers the computational grid `Fin N₁ × Fin N₂`. -/
theorem redBlackCover_isGridCover (N₁ N₂ m₁ m₂ : ℕ) :
    IsGridCover (redBlackCover N₁ N₂ m₁ m₂) := by
  rw [isGridCover_iff]
  intro p
  by_cases h1 : p.1.1 < m₁ <;> by_cases h2 : p.2.1 < m₂
  · exact ⟨0, by simp [h1, h2]⟩
  · exact ⟨1, by simp [h1]; omega⟩
  · exact ⟨1, by simp [h2]; omega⟩
  · exact ⟨0, by simp; omega⟩

/-- `redBlackCover` is a pairwise disjoint two-subdomain cover (`IsNonOverlappingCover`). -/
theorem redBlackCover_isNonOverlappingCover (N₁ N₂ m₁ m₂ : ℕ) :
    IsNonOverlappingCover (redBlackCover N₁ N₂ m₁ m₂) := by
  rw [isNonOverlappingCover_iff]
  refine ⟨redBlackCover_isGridCover N₁ N₂ m₁ m₂, fun α β hne ↦ ?_⟩
  dsimp only
  rw [Finset.disjoint_left]
  intro p hpα hpβ
  fin_cases α <;> fin_cases β <;> simp at hne hpα hpβ <;> omega

/-- **Zero diagonal-quadrant five-point coupling (red color)**: no node in `quadrant00` is a
five-point nearest neighbor of any node in `quadrant11`. -/
theorem not_isGridNeighbor_quadrant00_quadrant11 {N₁ N₂ m₁ m₂ : ℕ} {p q : Fin N₁ × Fin N₂}
    (hp : p ∈ quadrant00 N₁ N₂ m₁ m₂) (hq : q ∈ quadrant11 N₁ N₂ m₁ m₂) :
    ¬ IsGridNeighbor p q := by
  rw [mem_quadrant00_iff] at hp; rw [mem_quadrant11_iff] at hq; rw [isGridNeighbor_iff]
  rintro (⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
  · have := congrArg Fin.val h2; omega
  · have := congrArg Fin.val h2; omega
  · have := congrArg Fin.val h1; omega
  · have := congrArg Fin.val h1; omega

/-- **Zero diagonal-quadrant five-point coupling (black color)**: no node in `quadrant01` is a
five-point nearest neighbor of any node in `quadrant10`. -/
theorem not_isGridNeighbor_quadrant01_quadrant10 {N₁ N₂ m₁ m₂ : ℕ} {p q : Fin N₁ × Fin N₂}
    (hp : p ∈ quadrant01 N₁ N₂ m₁ m₂) (hq : q ∈ quadrant10 N₁ N₂ m₁ m₂) :
    ¬ IsGridNeighbor p q := by
  rw [mem_quadrant01_iff] at hp; rw [mem_quadrant10_iff] at hq; rw [isGridNeighbor_iff]
  rintro (⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
  · have := congrArg Fin.val h2; omega
  · have := congrArg Fin.val h2; omega
  · have := congrArg Fin.val h1; omega
  · have := congrArg Fin.val h1; omega

/-! ### 2. Exact Block-Diagonal Decoupling of the Enlarged Red-Black Subproblems -/

/-- Restriction of a color-`0` subdomain function on $\omega_0 = Q_{00} \cup Q_{11}$ to
$H_{Q_{00}}$. -/
noncomputable def quadRestrict00 {N₁ N₂ m₁ m₂ : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    SubdomainH (redBlackCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂ 0 →ₗ[ℝ]
      SubdomainH (fourQuadrantCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂ 0 where
  toFun u := subdomainFunOf (fourQuadrantCover N₁ N₂ m₁ m₂) hh₁ hh₂ 0 fun x ↦
    u ⟨x.1, by simp [show x.1 ∈ quadrant00 N₁ N₂ m₁ m₂ by simpa using x.2]⟩
  map_add' _ _ := subdomainH_ext fun _ ↦ by simp
  map_smul' _ _ := subdomainH_ext fun _ ↦ by simp

theorem quadRestrict00_def {N₁ N₂ m₁ m₂ : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (u : SubdomainH (redBlackCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂ 0) :
    quadRestrict00 hh₁ hh₂ u = subdomainFunOf (fourQuadrantCover N₁ N₂ m₁ m₂) hh₁ hh₂ 0 fun x ↦
      u ⟨x.1, by simp [show x.1 ∈ quadrant00 N₁ N₂ m₁ m₂ by simpa using x.2]⟩ := by rfl

@[simp, grind =]
theorem quadRestrict00_apply {N₁ N₂ m₁ m₂ : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (u : SubdomainH (redBlackCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂ 0)
    (x : {x : Fin N₁ × Fin N₂ // x ∈ fourQuadrantCover N₁ N₂ m₁ m₂ 0}) :
    quadRestrict00 hh₁ hh₂ u x =
      u ⟨x.1, by simp [show x.1 ∈ quadrant00 N₁ N₂ m₁ m₂ by simpa using x.2]⟩ :=
  subdomainFunOf_apply _ hh₁ hh₂ 0 _ x

/-- Restriction of a color-`0` subdomain function on $\omega_0 = Q_{00} \cup Q_{11}$ to
$H_{Q_{11}}$. -/
noncomputable def quadRestrict11 {N₁ N₂ m₁ m₂ : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    SubdomainH (redBlackCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂ 0 →ₗ[ℝ]
      SubdomainH (fourQuadrantCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂ 1 where
  toFun u := subdomainFunOf (fourQuadrantCover N₁ N₂ m₁ m₂) hh₁ hh₂ 1 fun x ↦
    u ⟨x.1, by simp [show x.1 ∈ quadrant11 N₁ N₂ m₁ m₂ by simpa using x.2]⟩
  map_add' _ _ := subdomainH_ext fun _ ↦ by simp
  map_smul' _ _ := subdomainH_ext fun _ ↦ by simp

theorem quadRestrict11_def {N₁ N₂ m₁ m₂ : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (u : SubdomainH (redBlackCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂ 0) :
    quadRestrict11 hh₁ hh₂ u = subdomainFunOf (fourQuadrantCover N₁ N₂ m₁ m₂) hh₁ hh₂ 1 fun x ↦
      u ⟨x.1, by simp [show x.1 ∈ quadrant11 N₁ N₂ m₁ m₂ by simpa using x.2]⟩ := by rfl

@[simp, grind =]
theorem quadRestrict11_apply {N₁ N₂ m₁ m₂ : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (u : SubdomainH (redBlackCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂ 0)
    (x : {x : Fin N₁ × Fin N₂ // x ∈ fourQuadrantCover N₁ N₂ m₁ m₂ 1}) :
    quadRestrict11 hh₁ hh₂ u x =
      u ⟨x.1, by simp [show x.1 ∈ quadrant11 N₁ N₂ m₁ m₂ by simpa using x.2]⟩ :=
  subdomainFunOf_apply _ hh₁ hh₂ 1 _ x

/-- Restriction of a color-`1` subdomain function on $\omega_1 = Q_{01} \cup Q_{10}$ to
$H_{Q_{01}}$. -/
noncomputable def quadRestrict01 {N₁ N₂ m₁ m₂ : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    SubdomainH (redBlackCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂ 1 →ₗ[ℝ]
      SubdomainH (fourQuadrantCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂ 2 where
  toFun u := subdomainFunOf (fourQuadrantCover N₁ N₂ m₁ m₂) hh₁ hh₂ 2 fun x ↦
    u ⟨x.1, by simp [show x.1 ∈ quadrant01 N₁ N₂ m₁ m₂ by simpa using x.2]⟩
  map_add' _ _ := subdomainH_ext fun _ ↦ by simp
  map_smul' _ _ := subdomainH_ext fun _ ↦ by simp

theorem quadRestrict01_def {N₁ N₂ m₁ m₂ : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (u : SubdomainH (redBlackCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂ 1) :
    quadRestrict01 hh₁ hh₂ u = subdomainFunOf (fourQuadrantCover N₁ N₂ m₁ m₂) hh₁ hh₂ 2 fun x ↦
      u ⟨x.1, by simp [show x.1 ∈ quadrant01 N₁ N₂ m₁ m₂ by simpa using x.2]⟩ := by rfl

@[simp, grind =]
theorem quadRestrict01_apply {N₁ N₂ m₁ m₂ : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (u : SubdomainH (redBlackCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂ 1)
    (x : {x : Fin N₁ × Fin N₂ // x ∈ fourQuadrantCover N₁ N₂ m₁ m₂ 2}) :
    quadRestrict01 hh₁ hh₂ u x =
      u ⟨x.1, by simp [show x.1 ∈ quadrant01 N₁ N₂ m₁ m₂ by simpa using x.2]⟩ :=
  subdomainFunOf_apply _ hh₁ hh₂ 2 _ x

/-- Restriction of a color-`1` subdomain function on $\omega_1 = Q_{01} \cup Q_{10}$ to
$H_{Q_{10}}$. -/
noncomputable def quadRestrict10 {N₁ N₂ m₁ m₂ : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    SubdomainH (redBlackCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂ 1 →ₗ[ℝ]
      SubdomainH (fourQuadrantCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂ 3 where
  toFun u := subdomainFunOf (fourQuadrantCover N₁ N₂ m₁ m₂) hh₁ hh₂ 3 fun x ↦
    u ⟨x.1, by simp [show x.1 ∈ quadrant10 N₁ N₂ m₁ m₂ by simpa using x.2]⟩
  map_add' _ _ := subdomainH_ext fun _ ↦ by simp
  map_smul' _ _ := subdomainH_ext fun _ ↦ by simp

theorem quadRestrict10_def {N₁ N₂ m₁ m₂ : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (u : SubdomainH (redBlackCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂ 1) :
    quadRestrict10 hh₁ hh₂ u = subdomainFunOf (fourQuadrantCover N₁ N₂ m₁ m₂) hh₁ hh₂ 3 fun x ↦
      u ⟨x.1, by simp [show x.1 ∈ quadrant10 N₁ N₂ m₁ m₂ by simpa using x.2]⟩ := by rfl

@[simp, grind =]
theorem quadRestrict10_apply {N₁ N₂ m₁ m₂ : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (u : SubdomainH (redBlackCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂ 1)
    (x : {x : Fin N₁ × Fin N₂ // x ∈ fourQuadrantCover N₁ N₂ m₁ m₂ 3}) :
    quadRestrict10 hh₁ hh₂ u x =
      u ⟨x.1, by simp [show x.1 ∈ quadrant10 N₁ N₂ m₁ m₂ by simpa using x.2]⟩ :=
  subdomainFunOf_apply _ hh₁ hh₂ 3 _ x

private lemma subdomainBlock_eq_of_halo_disjoint {N₁ N₂ p₁ p₂ : ℕ}
    {ω₁ : Fin p₁ → Finset (Fin N₁ × Fin N₂)} {ω₂ : Fin p₂ → Finset (Fin N₁ × Fin N₂)}
    (hcov₁ : IsNonOverlappingCover ω₁) (hcov₂ : IsNonOverlappingCover ω₂)
    {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (k c : EuclideanSpace ℝ (Fin 2) → ℝ)
    {α₁ : Fin p₁} {α₂ : Fin p₂} (hsub : ω₂ α₂ ⊆ ω₁ α₁)
    (hdisj : ∀ p ∈ ω₂ α₂, ∀ q ∈ ω₁ α₁, q ∉ ω₂ α₂ → ¬ IsGridNeighbor p q)
    (u : SubdomainH ω₁ h₁ h₂ hh₁ hh₂ α₁) (v : SubdomainH ω₂ h₁ h₂ hh₁ hh₂ α₂)
    (huv : ∀ y : {y // y ∈ ω₂ α₂}, u ⟨y.1, hsub y.2⟩ = v y)
    (x : {x // x ∈ ω₂ α₂}) :
    subdomainRestrict ω₁ hh₁ hh₂ α₁
        (gridEllipticOp hh₁ hh₂ k c ((subdomainRestrict ω₁ hh₁ hh₂ α₁).adjoint u))
        ⟨x.1, hsub x.2⟩ =
      subdomainRestrict ω₂ hh₁ hh₂ α₂
        (gridEllipticOp hh₁ hh₂ k c ((subdomainRestrict ω₂ hh₁ hh₂ α₂).adjoint v)) x := by
  rw [subdomainRestrict_apply_of_nonOverlapping hcov₁,
    subdomainRestrict_apply_of_nonOverlapping hcov₂]
  refine gridEllipticOp_eq_of_eq_on_halo hh₁ hh₂ k c (ω₂ α₂) (fun q hq ↦ ?_) x.2
  rw [subdomainRestrict_adjoint_apply_of_nonOverlapping hcov₁,
    subdomainRestrict_adjoint_apply_of_nonOverlapping hcov₂]
  rcases Finset.mem_union.mp hq with hq_in | hq_nb
  · have hq₁ : q ∈ ω₁ α₁ := hsub hq_in
    simp only [hq₁, hq_in, ↓reduceDIte]
    exact huv ⟨q, hq_in⟩
  · obtain ⟨hq_not₂, p, hp₂, hpq⟩ := (mem_nearBorderNodes_iff _ q).mp hq_nb
    have hq_not₁ : q ∉ ω₁ α₁ := fun hq₁ ↦ hdisj p hp₂ q hq₁ hq_not₂ hpq
    simp only [hq_not₁, hq_not₂, ↓reduceDIte]

private lemma color0_ext_quadrants {N₁ N₂ m₁ m₂ : ℕ} {h₁ h₂ : ℝ} {hh₁ : 0 < h₁} {hh₂ : 0 < h₂}
    {u v : SubdomainH (redBlackCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂ 0} :
    u = v ↔ quadRestrict00 hh₁ hh₂ u = quadRestrict00 hh₁ hh₂ v ∧
      quadRestrict11 hh₁ hh₂ u = quadRestrict11 hh₁ hh₂ v := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨h00, h11⟩ ↦ subdomainH_ext fun x ↦ ?_⟩
  have hx : x.1 ∈ quadrant00 N₁ N₂ m₁ m₂ ∪ quadrant11 N₁ N₂ m₁ m₂ := by
    simpa only [redBlackCover_zero] using x.2
  rcases Finset.mem_union.mp hx with hx00 | hx11
  · have hval := congrArg (fun z : SubdomainH _ _ _ _ _ 0 ↦
      z ⟨x.1, by simpa only [fourQuadrantCover_zero] using hx00⟩) h00
    rwa [quadRestrict00_apply, quadRestrict00_apply] at hval
  · have hval := congrArg (fun z : SubdomainH _ _ _ _ _ 1 ↦
      z ⟨x.1, by simpa only [fourQuadrantCover_one] using hx11⟩) h11
    rwa [quadRestrict11_apply, quadRestrict11_apply] at hval

private lemma color1_ext_quadrants {N₁ N₂ m₁ m₂ : ℕ} {h₁ h₂ : ℝ} {hh₁ : 0 < h₁} {hh₂ : 0 < h₂}
    {u v : SubdomainH (redBlackCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂ 1} :
    u = v ↔ quadRestrict01 hh₁ hh₂ u = quadRestrict01 hh₁ hh₂ v ∧
      quadRestrict10 hh₁ hh₂ u = quadRestrict10 hh₁ hh₂ v := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨h01, h10⟩ ↦ subdomainH_ext fun x ↦ ?_⟩
  have hx : x.1 ∈ quadrant01 N₁ N₂ m₁ m₂ ∪ quadrant10 N₁ N₂ m₁ m₂ := by
    simpa only [redBlackCover_one] using x.2
  rcases Finset.mem_union.mp hx with hx01 | hx10
  · have hval := congrArg (fun z : SubdomainH _ _ _ _ _ 2 ↦
      z ⟨x.1, by simpa only [fourQuadrantCover_two] using hx01⟩) h01
    rwa [quadRestrict01_apply, quadRestrict01_apply] at hval
  · have hval := congrArg (fun z : SubdomainH _ _ _ _ _ 3 ↦
      z ⟨x.1, by simpa only [fourQuadrantCover_three] using hx10⟩) h10
    rwa [quadRestrict10_apply, quadRestrict10_apply] at hval

/-- **Exact intertwining of the color-`0` diagonal block on `quadrant00` and `quadrant11`**: the
action of $R_{\mathrm{rb}, 0} A R_{\mathrm{rb}, 0}^* w_0$ restricted to $Q_{00}$ (resp. $Q_{11}$)
equals the isolated quadrant block $R_{q, 0} A R_{q, 0}^* (w_0|_{Q_{00}})$ (resp.
$R_{q, 1} A R_{q, 1}^* (w_0|_{Q_{11}})$), demonstrating zero coupling between `quadrant00` and
`quadrant11`. -/
theorem redBlack_diagBlock_color0_decouples {N₁ N₂ m₁ m₂ : ℕ} {h₁ h₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (k c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (w₀ : SubdomainH (redBlackCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂ 0) :
    let R_rb := subdomainRestrict (redBlackCover N₁ N₂ m₁ m₂) hh₁ hh₂
    let R_q := subdomainRestrict (fourQuadrantCover N₁ N₂ m₁ m₂) hh₁ hh₂
    let A := gridEllipticOp hh₁ hh₂ k c
    quadRestrict00 hh₁ hh₂ (R_rb 0 (A ((R_rb 0).adjoint w₀))) =
        R_q 0 (A ((R_q 0).adjoint (quadRestrict00 hh₁ hh₂ w₀))) ∧
      quadRestrict11 hh₁ hh₂ (R_rb 0 (A ((R_rb 0).adjoint w₀))) =
        R_q 1 (A ((R_q 1).adjoint (quadRestrict11 hh₁ hh₂ w₀))) := by
  intro R_rb R_q A
  have hrb := redBlackCover_isNonOverlappingCover N₁ N₂ m₁ m₂
  have hq := fourQuadrantCover_isNonOverlappingCover N₁ N₂ m₁ m₂
  refine ⟨subdomainH_ext fun x ↦ ?_, subdomainH_ext fun x ↦ ?_⟩
  · rw [quadRestrict00_apply]
    exact subdomainBlock_eq_of_halo_disjoint hrb hq hh₁ hh₂ k c
      (by intro p hp; simp only [fourQuadrantCover_zero] at hp; simp [hp])
      (fun p hp q hq_in hq_not ↦ by
        simp only [fourQuadrantCover_zero] at hp hq_not
        simp only [redBlackCover_zero, Finset.mem_union] at hq_in
        exact not_isGridNeighbor_quadrant00_quadrant11 hp (hq_in.resolve_left hq_not))
      w₀ (quadRestrict00 hh₁ hh₂ w₀) (fun y ↦ (quadRestrict00_apply hh₁ hh₂ w₀ y).symm) x
  · rw [quadRestrict11_apply]
    exact subdomainBlock_eq_of_halo_disjoint hrb hq hh₁ hh₂ k c
      (by intro p hp; simp only [fourQuadrantCover_one] at hp; simp [hp])
      (fun p hp q hq_in hq_not hpq ↦ by
        simp only [fourQuadrantCover_one] at hp hq_not
        simp only [redBlackCover_zero, Finset.mem_union] at hq_in
        exact not_isGridNeighbor_quadrant00_quadrant11 (hq_in.resolve_right hq_not) hp
          (isGridNeighbor_symm hpq))
      w₀ (quadRestrict11 hh₁ hh₂ w₀) (fun y ↦ (quadRestrict11_apply hh₁ hh₂ w₀ y).symm) x

/-- **Exact intertwining of the color-`1` diagonal block on `quadrant01` and `quadrant10`**: the
action of $R_{\mathrm{rb}, 1} A R_{\mathrm{rb}, 1}^* w_1$ restricted to $Q_{01}$ (resp. $Q_{10}$)
equals the isolated quadrant block $R_{q, 2} A R_{q, 2}^* (w_1|_{Q_{01}})$ (resp.
$R_{q, 3} A R_{q, 3}^* (w_1|_{Q_{10}})$), demonstrating zero coupling between `quadrant01` and
`quadrant10`. -/
theorem redBlack_diagBlock_color1_decouples {N₁ N₂ m₁ m₂ : ℕ} {h₁ h₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (k c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (w₁ : SubdomainH (redBlackCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂ 1) :
    let R_rb := subdomainRestrict (redBlackCover N₁ N₂ m₁ m₂) hh₁ hh₂
    let R_q := subdomainRestrict (fourQuadrantCover N₁ N₂ m₁ m₂) hh₁ hh₂
    let A := gridEllipticOp hh₁ hh₂ k c
    quadRestrict01 hh₁ hh₂ (R_rb 1 (A ((R_rb 1).adjoint w₁))) =
        R_q 2 (A ((R_q 2).adjoint (quadRestrict01 hh₁ hh₂ w₁))) ∧
      quadRestrict10 hh₁ hh₂ (R_rb 1 (A ((R_rb 1).adjoint w₁))) =
        R_q 3 (A ((R_q 3).adjoint (quadRestrict10 hh₁ hh₂ w₁))) := by
  intro R_rb R_q A
  have hrb := redBlackCover_isNonOverlappingCover N₁ N₂ m₁ m₂
  have hq := fourQuadrantCover_isNonOverlappingCover N₁ N₂ m₁ m₂
  refine ⟨subdomainH_ext fun x ↦ ?_, subdomainH_ext fun x ↦ ?_⟩
  · rw [quadRestrict01_apply]
    exact subdomainBlock_eq_of_halo_disjoint hrb hq hh₁ hh₂ k c
      (by intro p hp; simp only [fourQuadrantCover_two] at hp; simp [hp])
      (fun p hp q hq_in hq_not ↦ by
        simp only [fourQuadrantCover_two] at hp hq_not
        simp only [redBlackCover_one, Finset.mem_union] at hq_in
        exact not_isGridNeighbor_quadrant01_quadrant10 hp (hq_in.resolve_left hq_not))
      w₁ (quadRestrict01 hh₁ hh₂ w₁) (fun y ↦ (quadRestrict01_apply hh₁ hh₂ w₁ y).symm) x
  · rw [quadRestrict10_apply]
    exact subdomainBlock_eq_of_halo_disjoint hrb hq hh₁ hh₂ k c
      (by intro p hp; simp only [fourQuadrantCover_three] at hp; simp [hp])
      (fun p hp q hq_in hq_not hpq ↦ by
        simp only [fourQuadrantCover_three] at hp hq_not
        simp only [redBlackCover_one, Finset.mem_union] at hq_in
        exact not_isGridNeighbor_quadrant01_quadrant10 (hq_in.resolve_right hq_not) hp
          (isGridNeighbor_symm hpq))
      w₁ (quadRestrict10 hh₁ hh₂ w₁) (fun y ↦ (quadRestrict10_apply hh₁ hh₂ w₁ y).symm) x

/-- Pointwise locality on `redBlackCover`: at any node $x \in Q_{00}$ (resp. $x \in Q_{11}$), the
diagonal block $R_0 A R_0^* w_0$ depends solely on the values of $w_0$ on $Q_{00}$ (resp.
$Q_{11}$), and similarly for color $1$ on $Q_{01}$ and $Q_{10}$. -/
theorem redBlack_diagBlock_pointwise_locality {N₁ N₂ m₁ m₂ : ℕ} {h₁ h₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (k c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    let R := subdomainRestrict (redBlackCover N₁ N₂ m₁ m₂) hh₁ hh₂
    let A := gridEllipticOp hh₁ hh₂ k c
    (∀ (u v : SubdomainH (redBlackCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂ 0),
        (∀ y : {y // y ∈ redBlackCover N₁ N₂ m₁ m₂ 0}, y.1 ∈ quadrant00 N₁ N₂ m₁ m₂ → u y = v y) →
        ∀ x : {x // x ∈ redBlackCover N₁ N₂ m₁ m₂ 0}, x.1 ∈ quadrant00 N₁ N₂ m₁ m₂ →
          R 0 (A ((R 0).adjoint u)) x = R 0 (A ((R 0).adjoint v)) x) ∧
      (∀ (u v : SubdomainH (redBlackCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂ 0),
        (∀ y : {y // y ∈ redBlackCover N₁ N₂ m₁ m₂ 0}, y.1 ∈ quadrant11 N₁ N₂ m₁ m₂ → u y = v y) →
        ∀ x : {x // x ∈ redBlackCover N₁ N₂ m₁ m₂ 0}, x.1 ∈ quadrant11 N₁ N₂ m₁ m₂ →
          R 0 (A ((R 0).adjoint u)) x = R 0 (A ((R 0).adjoint v)) x) ∧
      (∀ (u v : SubdomainH (redBlackCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂ 1),
        (∀ y : {y // y ∈ redBlackCover N₁ N₂ m₁ m₂ 1}, y.1 ∈ quadrant01 N₁ N₂ m₁ m₂ → u y = v y) →
        ∀ x : {x // x ∈ redBlackCover N₁ N₂ m₁ m₂ 1}, x.1 ∈ quadrant01 N₁ N₂ m₁ m₂ →
          R 1 (A ((R 1).adjoint u)) x = R 1 (A ((R 1).adjoint v)) x) ∧
      (∀ (u v : SubdomainH (redBlackCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂ 1),
        (∀ y : {y // y ∈ redBlackCover N₁ N₂ m₁ m₂ 1}, y.1 ∈ quadrant10 N₁ N₂ m₁ m₂ → u y = v y) →
        ∀ x : {x // x ∈ redBlackCover N₁ N₂ m₁ m₂ 1}, x.1 ∈ quadrant10 N₁ N₂ m₁ m₂ →
          R 1 (A ((R 1).adjoint u)) x = R 1 (A ((R 1).adjoint v)) x) := by
  intro R A
  refine ⟨fun u v huv x hx ↦ ?_, fun u v huv x hx ↦ ?_,
    fun u v huv x hx ↦ ?_, fun u v huv x hx ↦ ?_⟩
  · have hq : quadRestrict00 hh₁ hh₂ u = quadRestrict00 hh₁ hh₂ v := subdomainH_ext fun y ↦ by
      rw [quadRestrict00_apply, quadRestrict00_apply]
      exact huv _ (by simpa only [fourQuadrantCover_zero] using y.2)
    have h := congrArg (fun z : SubdomainH _ _ _ _ _ 0 ↦
        z ⟨x.1, by simpa only [fourQuadrantCover_zero] using hx⟩)
      ((redBlack_diagBlock_color0_decouples hh₁ hh₂ k c u).1.trans
        (hq ▸ (redBlack_diagBlock_color0_decouples hh₁ hh₂ k c v).1.symm))
    rwa [quadRestrict00_apply, quadRestrict00_apply] at h
  · have hq : quadRestrict11 hh₁ hh₂ u = quadRestrict11 hh₁ hh₂ v := subdomainH_ext fun y ↦ by
      rw [quadRestrict11_apply, quadRestrict11_apply]
      exact huv _ (by simpa only [fourQuadrantCover_one] using y.2)
    have h := congrArg (fun z : SubdomainH _ _ _ _ _ 1 ↦
        z ⟨x.1, by simpa only [fourQuadrantCover_one] using hx⟩)
      ((redBlack_diagBlock_color0_decouples hh₁ hh₂ k c u).2.trans
        (hq ▸ (redBlack_diagBlock_color0_decouples hh₁ hh₂ k c v).2.symm))
    rwa [quadRestrict11_apply, quadRestrict11_apply] at h
  · have hq : quadRestrict01 hh₁ hh₂ u = quadRestrict01 hh₁ hh₂ v := subdomainH_ext fun y ↦ by
      rw [quadRestrict01_apply, quadRestrict01_apply]
      exact huv _ (by simpa only [fourQuadrantCover_two] using y.2)
    have h := congrArg (fun z : SubdomainH _ _ _ _ _ 2 ↦
        z ⟨x.1, by simpa only [fourQuadrantCover_two] using hx⟩)
      ((redBlack_diagBlock_color1_decouples hh₁ hh₂ k c u).1.trans
        (hq ▸ (redBlack_diagBlock_color1_decouples hh₁ hh₂ k c v).1.symm))
    rwa [quadRestrict01_apply, quadRestrict01_apply] at h
  · have hq : quadRestrict10 hh₁ hh₂ u = quadRestrict10 hh₁ hh₂ v := subdomainH_ext fun y ↦ by
      rw [quadRestrict10_apply, quadRestrict10_apply]
      exact huv _ (by simpa only [fourQuadrantCover_three] using y.2)
    have h := congrArg (fun z : SubdomainH _ _ _ _ _ 3 ↦
        z ⟨x.1, by simpa only [fourQuadrantCover_three] using hx⟩)
      ((redBlack_diagBlock_color1_decouples hh₁ hh₂ k c u).2.trans
        (hq ▸ (redBlack_diagBlock_color1_decouples hh₁ hh₂ k c v).2.symm))
    rwa [quadRestrict10_apply, quadRestrict10_apply] at h

/-- **Exact four-quadrant decoupling of enlarged red-black diagonal linear solves**: for any step
factor `μ : ℝ` (such as $\mu = \sigma \tau$ in the two-level scheme or $\mu = 2 \sigma \tau$ in
the three-level scheme), solving $(I + \mu R_0 A R_0^*) w_0 = \psi_0$ on $\omega_0 = Q_{00} \cup
Q_{11}$ and $(I + \mu R_1 A R_1^*) w_1 = \psi_1$ on $\omega_1 = Q_{01} \cup Q_{10}$ is equivalent
to four independent quadrant equations on $Q_{00}$, $Q_{11}$, $Q_{01}$, and $Q_{10}$. -/
theorem redBlack_step_system_iff_four_quadrants {N₁ N₂ m₁ m₂ : ℕ} {h₁ h₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (k c : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : ℝ)
    (w ψ : DecomposedGridH (redBlackCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂) :
    let R_rb := subdomainRestrict (redBlackCover N₁ N₂ m₁ m₂) hh₁ hh₂
    let R_q := subdomainRestrict (fourQuadrantCover N₁ N₂ m₁ m₂) hh₁ hh₂
    let A := gridEllipticOp hh₁ hh₂ k c
    (∀ α : Fin 2, (1 + μ • (R_rb α).comp (A.comp (R_rb α).adjoint)) (w α) = ψ α) ↔
      ((1 + μ • (R_q 0).comp (A.comp (R_q 0).adjoint)) (quadRestrict00 hh₁ hh₂ (w 0)) =
          quadRestrict00 hh₁ hh₂ (ψ 0)) ∧
      ((1 + μ • (R_q 1).comp (A.comp (R_q 1).adjoint)) (quadRestrict11 hh₁ hh₂ (w 0)) =
          quadRestrict11 hh₁ hh₂ (ψ 0)) ∧
      ((1 + μ • (R_q 2).comp (A.comp (R_q 2).adjoint)) (quadRestrict01 hh₁ hh₂ (w 1)) =
          quadRestrict01 hh₁ hh₂ (ψ 1)) ∧
      ((1 + μ • (R_q 3).comp (A.comp (R_q 3).adjoint)) (quadRestrict10 hh₁ hh₂ (w 1)) =
          quadRestrict10 hh₁ hh₂ (ψ 1)) := by
  intro R_rb R_q A
  rw [Fin.forall_fin_two, color0_ext_quadrants, color1_ext_quadrants]
  rcases redBlack_diagBlock_color0_decouples hh₁ hh₂ k c (w 0) with ⟨hd00, hd11⟩
  rcases redBlack_diagBlock_color1_decouples hh₁ hh₂ k c (w 1) with ⟨hd01, hd10⟩
  have h00 : quadRestrict00 hh₁ hh₂ ((1 + μ • (R_rb 0).comp (A.comp (R_rb 0).adjoint)) (w 0)) =
      (1 + μ • (R_q 0).comp (A.comp (R_q 0).adjoint)) (quadRestrict00 hh₁ hh₂ (w 0)) := by
    simp only [add_apply, one_apply_eq_self, smul_apply, ContinuousLinearMap.comp_apply, map_add,
      map_smul]; dsimp only [R_rb, R_q, A]; rw [hd00]
  have h11 : quadRestrict11 hh₁ hh₂ ((1 + μ • (R_rb 0).comp (A.comp (R_rb 0).adjoint)) (w 0)) =
      (1 + μ • (R_q 1).comp (A.comp (R_q 1).adjoint)) (quadRestrict11 hh₁ hh₂ (w 0)) := by
    simp only [add_apply, one_apply_eq_self, smul_apply, ContinuousLinearMap.comp_apply, map_add,
      map_smul]; dsimp only [R_rb, R_q, A]; rw [hd11]
  have h01 : quadRestrict01 hh₁ hh₂ ((1 + μ • (R_rb 1).comp (A.comp (R_rb 1).adjoint)) (w 1)) =
      (1 + μ • (R_q 2).comp (A.comp (R_q 2).adjoint)) (quadRestrict01 hh₁ hh₂ (w 1)) := by
    simp only [add_apply, one_apply_eq_self, smul_apply, ContinuousLinearMap.comp_apply, map_add,
      map_smul]; dsimp only [R_rb, R_q, A]; rw [hd01]
  have h10 : quadRestrict10 hh₁ hh₂ ((1 + μ • (R_rb 1).comp (A.comp (R_rb 1).adjoint)) (w 1)) =
      (1 + μ • (R_q 3).comp (A.comp (R_q 3).adjoint)) (quadRestrict10 hh₁ hh₂ (w 1)) := by
    simp only [add_apply, one_apply_eq_self, smul_apply, ContinuousLinearMap.comp_apply, map_add,
      map_smul]; dsimp only [R_rb, R_q, A]; rw [hd10]
  rw [h00, h11, h01, h10, and_assoc]

/-- **Red-black $p = 2$ stability thresholds with four-quadrant step decoupling**: for nonnegative
elliptic operator `A = gridEllipticOp hh₁ hh₂ k c` (`0 ≤ A`) on `redBlackCover N₁ N₂ m₁ m₂`,
every two-level diagonal splitting step decouples into four independent quadrant solves and is
unconditionally stable for `1 ≤ σ` ($p / 2 = 1$), while every three-level diagonal splitting step
decouples into four independent quadrant solves and is unconditionally stable for `1 / 2 ≤ σ`
($p / 4 = 1 / 2$). -/
theorem redBlack_fourQuadrant_stability_thresholds {N₁ N₂ m₁ m₂ : ℕ} {h₁ h₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hA : 0 ≤ gridEllipticOp (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ k c) :
    let R := subdomainRestrict (redBlackCover N₁ N₂ m₁ m₂) hh₁ hh₂
    let A := gridEllipticOp hh₁ hh₂ k c
    (∀ {σ τ : ℝ}, 1 ≤ σ → 0 < τ →
      ∀ {w φ : ℕ → DecomposedGridH (redBlackCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂} (n : ℕ),
        (∀ m ≤ n, IsTwoLevelDiagSplitStep R A σ τ (w m) (w (m + 1)) (φ m)) →
        ⟪w (n + 1), liftedBlockOp R A (w (n + 1))⟫_ℝ ≤
          ⟪w 0, liftedBlockOp R A (w 0)⟫_ℝ +
            (1 / 2 : ℝ) * ∑ m ∈ Finset.range (n + 1), τ * ‖φ m‖ ^ 2) ∧
    (∀ {σ τ : ℝ}, 1 / 2 ≤ σ → 0 < τ →
      ∀ {w φ : ℕ → DecomposedGridH (redBlackCover N₁ N₂ m₁ m₂) h₁ h₂ hh₁ hh₂} (n : ℕ),
        (∀ m, 1 ≤ m → m ≤ n →
          IsThreeLevelDiagSplitStep R A σ τ (w (m - 1)) (w m) (w (m + 1)) (φ m)) →
        ⟪threeLevelAvg (w n) (w (n + 1)),
            liftedBlockOp R A (threeLevelAvg (w n) (w (n + 1)))⟫_ℝ ≤
          ⟪w 1 - w 0, (σ • diagBlockOp R A - (1 / 4 : ℝ) • liftedBlockOp R A) (w 1 - w 0)⟫_ℝ +
            ⟪threeLevelAvg (w 0) (w 1), liftedBlockOp R A (threeLevelAvg (w 0) (w 1))⟫_ℝ +
            (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 n, τ * ‖φ m‖ ^ 2) := by
  intro R A
  refine ⟨fun {σ τ} hσ hτ {w φ} n hstep ↦ ?_, fun {σ τ} hσ hτ {w φ} n hstep ↦ ?_⟩
  · exact twoLevelDiagSplit_energy_bound hA (by simpa using hσ) hτ n hstep
  · have hσ4 : (Fintype.card (Fin 2) : ℝ) / 4 ≤ σ := by
      have : ((Fintype.card (Fin 2) : ℝ) / 4) = 1 / 2 := by norm_num
      linarith
    exact threeLevelDiagSplit_energy_bound hA hσ4 hτ n hstep

/-! ### 3. Red-Black Interface Zone Cardinality and Perimeter Bound -/

private lemma card_splitPair_le_two (N m : ℕ) :
    (Finset.univ.filter fun i : Fin N ↦ i.1 + 1 = m ∨ i.1 = m).card ≤ 2 := by
  have hunion :
      (Finset.univ.filter fun i : Fin N ↦ i.1 + 1 = m ∨ i.1 = m) =
        (Finset.univ.filter fun i : Fin N ↦ i.1 + 1 = m) ∪
          (Finset.univ.filter fun i : Fin N ↦ i.1 = m) := by ext i; simp
  have h1 : (Finset.univ.filter fun i : Fin N ↦ i.1 + 1 = m).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; exact Fin.ext (by omega)
  have h2 : (Finset.univ.filter fun i : Fin N ↦ i.1 = m).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; exact Fin.ext (by omega)
  rw [hunion]; exact (Finset.card_union_le _ _).trans (by omega)

private lemma mem_redBlackCover_zero_iff_lt_iff {N₁ N₂ m₁ m₂ : ℕ} (p : Fin N₁ × Fin N₂) :
    p ∈ redBlackCover N₁ N₂ m₁ m₂ 0 ↔ (p.1.1 < m₁ ↔ p.2.1 < m₂) := by
  simp only [redBlackCover_zero, Finset.mem_union, mem_quadrant00_iff, mem_quadrant11_iff]; omega

private lemma mem_redBlackCover_one_iff_not_zero {N₁ N₂ m₁ m₂ : ℕ} (p : Fin N₁ × Fin N₂) :
    p ∈ redBlackCover N₁ N₂ m₁ m₂ 1 ↔ p ∉ redBlackCover N₁ N₂ m₁ m₂ 0 := by
  rw [mem_redBlackCover_zero_iff_lt_iff]
  simp only [redBlackCover_one, Finset.mem_union, mem_quadrant01_iff, mem_quadrant10_iff]; omega

private lemma interfaceZone_redBlack_mem_strips {N₁ N₂ m₁ m₂ : ℕ} (α : Fin 2)
    {p : Fin N₁ × Fin N₂} (hp : p ∈ interfaceZone (redBlackCover N₁ N₂ m₁ m₂ α)) :
    (p.1.1 + 1 = m₁ ∨ p.1.1 = m₁) ∨ (p.2.1 + 1 = m₂ ∨ p.2.1 = m₂) := by
  have hdiff : ∃ q : Fin N₁ × Fin N₂,
      IsGridNeighbor p q ∧
        ¬ (p ∈ redBlackCover N₁ N₂ m₁ m₂ 0 ↔ q ∈ redBlackCover N₁ N₂ m₁ m₂ 0) := by
    rcases Fin.eq_zero_or_eq_succ α with rfl | ⟨β, rfl⟩
    · rcases (mem_interfaceZone_iff _ p).mp hp with hin | hnb
      · obtain ⟨hp0, q, hq0, hpq⟩ := (mem_interfaceInnerNodes_iff _ p).mp hin
        exact ⟨q, hpq, fun hiff ↦ hq0 (hiff.mp hp0)⟩
      · obtain ⟨hp0, q, hq0, hqp⟩ := (mem_nearBorderNodes_iff _ p).mp hnb
        exact ⟨q, isGridNeighbor_symm hqp, fun hiff ↦ hp0 (hiff.mpr hq0)⟩
    · rw [Subsingleton.elim β 0, Fin.succ_zero_eq_one] at hp
      rcases (mem_interfaceZone_iff _ p).mp hp with hin | hnb
      · obtain ⟨hp1, q, hq1, hpq⟩ := (mem_interfaceInnerNodes_iff _ p).mp hin
        rw [mem_redBlackCover_one_iff_not_zero] at hp1 hq1
        exact ⟨q, hpq, by tauto⟩
      · obtain ⟨hp1, q, hq1, hqp⟩ := (mem_nearBorderNodes_iff _ p).mp hnb
        rw [mem_redBlackCover_one_iff_not_zero] at hp1 hq1
        exact ⟨q, isGridNeighbor_symm hqp, by tauto⟩
  obtain ⟨q, hpq, hcol⟩ := hdiff
  rw [mem_redBlackCover_zero_iff_lt_iff, mem_redBlackCover_zero_iff_lt_iff] at hcol
  rw [isGridNeighbor_iff] at hpq
  rcases hpq with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · have := congrArg Fin.val h2; exact Or.inl (by omega)
  · have := congrArg Fin.val h2; exact Or.inl (by omega)
  · have := congrArg Fin.val h1; exact Or.inr (by omega)
  · have := congrArg Fin.val h1; exact Or.inr (by omega)

/-- **Exact red-black interface zone cardinality bound**: for any grid dimensions `N₁ N₂`, split
indices `m₁ m₂`, and color `α : Fin 2`, the two-sided exchange zone of `redBlackCover` contains at
most `2 * (N₁ + N₂)` grid nodes. -/
theorem card_interfaceZone_redBlackCover_le (N₁ N₂ m₁ m₂ : ℕ) (α : Fin 2) :
    (interfaceZone (redBlackCover N₁ N₂ m₁ m₂ α)).card ≤ 2 * (N₁ + N₂) := by
  let Ix : Finset (Fin N₁) := Finset.univ.filter fun i : Fin N₁ ↦ i.1 + 1 = m₁ ∨ i.1 = m₁
  let Iy : Finset (Fin N₂) := Finset.univ.filter fun j : Fin N₂ ↦ j.1 + 1 = m₂ ∨ j.1 = m₂
  have hsub : interfaceZone (redBlackCover N₁ N₂ m₁ m₂ α) ⊆
      (Ix ×ˢ (Finset.univ : Finset (Fin N₂))) ∪ ((Finset.univ : Finset (Fin N₁)) ×ˢ Iy) := by
    intro p hp
    rcases interfaceZone_redBlack_mem_strips α hp with hx | hy
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨by simp [Ix, hx], Finset.mem_univ _⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp [Iy, hy]⟩)
  have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin] at hcard_le
  have hIx : Ix.card * N₂ ≤ 2 * N₂ := Nat.mul_le_mul_right N₂ (card_splitPair_le_two N₁ m₁)
  have hIy : N₁ * Iy.card ≤ N₁ * 2 := Nat.mul_le_mul_left N₁ (card_splitPair_le_two N₂ m₂)
  omega

/-- Perimeter scaling of `interfaceZone (redBlackCover N₁ N₂ m₁ m₂ α)` on a square mesh
$h_1 = h_2 = h_0$ ($N_1 h_0 = l_1$, $N_2 h_0 = l_2$): the interface cardinality satisfies the
$C_{\mathrm{bdry}} / h_0$ hypothesis with $C_{\mathrm{bdry}} = 4 \max(l_1, l_2)$. -/
theorem card_interfaceZone_redBlackCover_le_perimeter {N₁ N₂ m₁ m₂ : ℕ} {h₀ l₁ l₂ : ℝ}
    (hh₀ : 0 < h₀) (hl₁ : (N₁ : ℝ) * h₀ = l₁) (hl₂ : (N₂ : ℝ) * h₀ = l₂) (α : Fin 2) :
    ((interfaceZone (redBlackCover N₁ N₂ m₁ m₂ α)).card : ℝ) ≤ (4 * max l₁ l₂) / h₀ := by
  have hcard : ((interfaceZone (redBlackCover N₁ N₂ m₁ m₂ α)).card : ℝ) ≤
      2 * ((N₁ : ℝ) + (N₂ : ℝ)) := by
    exact_mod_cast card_interfaceZone_redBlackCover_le N₁ N₂ m₁ m₂ α
  rw [le_div_iff₀ hh₀]
  calc ((interfaceZone (redBlackCover N₁ N₂ m₁ m₂ α)).card : ℝ) * h₀
      ≤ 2 * ((N₁ : ℝ) + (N₂ : ℝ)) * h₀ := mul_le_mul_of_nonneg_right hcard hh₀.le
    _ = 2 * ((N₁ : ℝ) * h₀ + (N₂ : ℝ) * h₀) := by ring
    _ = 2 * (l₁ + l₂) := by rw [hl₁, hl₂]
    _ ≤ 4 * max l₁ l₂ := by linarith [le_max_left l₁ l₂, le_max_right l₁ l₂]

/-- Specialized $O(h^{-3/2})$ red-black projection commutator bound on a square mesh
$h_1 = h_2 = h_0$ ($h = \sqrt{h_0^2 + h_0^2}$) with $C_{\mathrm{bdry}} = 4 \max(l_1, l_2)$. -/
theorem redBlackCover_norm_gridEllipticOp_proj_le_rpow {N₁ N₂ m₁ m₂ : ℕ}
    [NeZero N₁] [NeZero N₂] {h₀ h l₁ l₂ k₂ : ℝ}
    (hh₀ : 0 < h₀) (hh : h = Real.sqrt (h₀ ^ 2 + h₀ ^ 2))
    (hl₁ : (N₁ : ℝ) * h₀ = l₁) (hl₂ : (N₂ : ℝ) * h₀ = l₂)
    (hk₂ : 0 ≤ k₂) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, |k x| ≤ k₂)
    (α : Fin 2) (w : GridH N₁ N₂ h₀ h₀ hh₀ hh₀) :
    ‖gridEllipticOp hh₀ hh₀ k c
        ((subdomainRestrict (redBlackCover N₁ N₂ m₁ m₂) hh₀ hh₀ α).adjoint
          (subdomainRestrict (redBlackCover N₁ N₂ m₁ m₂) hh₀ hh₀ α w))‖ ≤
      ‖gridEllipticOp hh₀ hh₀ k c w‖ +
        4 * (2 : ℝ) ^ (3 / 4 : ℝ) * k₂ * Real.sqrt (4 * max l₁ l₂) *
          h ^ (-(3 / 2 : ℝ)) * gridMaxNorm w := by
  have hl₁_nn : 0 ≤ l₁ := hl₁ ▸ mul_nonneg (Nat.cast_nonneg _) hh₀.le
  have hC_nn : 0 ≤ 4 * max l₁ l₂ := by linarith [le_max_left l₁ l₂]
  have hproj := norm_gridEllipticOp_proj_le (c := c)
    (redBlackCover_isNonOverlappingCover N₁ N₂ m₁ m₂) hh₀ hh₀ hl₁ hl₂ hk₂ hk α w
  have hfac := interface_factor_le_rpow_neg_three_halves hh₀ hh hk₂ hC_nn
    (card_interfaceZone_redBlackCover_le_perimeter (m₁ := m₁) (m₂ := m₂) hh₀ hl₁ hl₂ α)
  linarith [mul_le_mul_of_nonneg_right hfac (gridMaxNorm_nonneg w)]

end RedBlackGeometry

/-! ### 4. Model Parabolic Test Problem and Intended-Domain Joint Stability Witnesses -/

section TestProblem

/-- Unit diffusion coefficient $k(x) = 1$ of the unit-square model test problem. -/
def testK : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1

theorem testK_def : testK = fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem testK_apply (x : EuclideanSpace ℝ (Fin 2)) : testK x = 1 := by rfl

/-- Unit reaction coefficient $c(x) = 1$ of the unit-square model test problem. -/
def testC : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1

theorem testC_def : testC = fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem testC_apply (x : EuclideanSpace ℝ (Fin 2)) : testC x = 1 := by rfl

/-- Localized heat-source support $\Omega_f = [1/2, 3/4] \times [0, 3/4] \subset \mathbb{R}^2$. -/
def testSourceRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 3 / 4 ∧ 0 ≤ x 1 ∧ x 1 ≤ 3 / 4}

theorem testSourceRegion_def :
    testSourceRegion = {x | (1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 3 / 4 ∧ 0 ≤ x 1 ∧ x 1 ≤ 3 / 4} := by rfl

@[simp, grind =]
theorem mem_testSourceRegion_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ testSourceRegion ↔ (1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 3 / 4 ∧ 0 ≤ x 1 ∧ x 1 ≤ 3 / 4 := by rfl

/-- Classical decidability of membership in `testSourceRegion` for evaluating `testF`. -/
noncomputable instance instDecidableMemTestSourceRegion (x : EuclideanSpace ℝ (Fin 2)) :
    Decidable (x ∈ testSourceRegion) :=
  Classical.propDecidable _

/-- Piecewise-constant source term $f(x, t) = 25$ on `testSourceRegion` and $0$ outside. -/
noncomputable def testF (x : EuclideanSpace ℝ (Fin 2)) (_t : ℝ) : ℝ :=
  if x ∈ testSourceRegion then 25 else 0

theorem testF_def : testF = fun x _t ↦ if x ∈ testSourceRegion then 25 else 0 := by rfl

@[simp, grind =]
theorem testF_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    testF x t = if x ∈ testSourceRegion then 25 else 0 := by rfl

/-- Elliptic finite-difference operator `gridEllipticOp hh₁ hh₂ testK testC` for the model test
problem on `GridH N₁ N₂ h₁ h₂ hh₁ hh₂`. -/
noncomputable def testOp {N₁ N₂ : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    GridH N₁ N₂ h₁ h₂ hh₁ hh₂ →L[ℝ] GridH N₁ N₂ h₁ h₂ hh₁ hh₂ :=
  gridEllipticOp hh₁ hh₂ testK testC

theorem testOp_def {N₁ N₂ : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    testOp (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ = gridEllipticOp hh₁ hh₂ testK testC := by rfl

/-- Uniform elliptic coefficient bounds $0 < 1 \le k(x) \le 1$ and $0 < 1 \le c(x) \le 1$ for
`testK` and `testC`, together with symmetry, nonnegativity, and $L^2$-coercivity
$1 \cdot \|v\|^2 \le \langle v, \mathrm{testOp}\, v \rangle$ on any rectangular grid. -/
theorem testProblem_coeff_and_coercivity {N₁ N₂ : ℕ} {h₁ h₂ l₁ l₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂) :
    (∀ x : EuclideanSpace ℝ (Fin 2), (0 : ℝ) < 1 ∧ 1 ≤ testK x ∧ testK x ≤ 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), (0 : ℝ) < 1 ∧ 1 ≤ testC x ∧ testC x ≤ 1) ∧
      (testOp (N₁ := N₁) (N₂ := N₂) hh₁ hh₂).IsSymmetric ∧
      0 ≤ testOp (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ ∧
      ∀ v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂, 1 * ‖v‖ ^ 2 ≤ ⟪v, testOp hh₁ hh₂ v⟫_ℝ := by
  rw [testOp_def]
  exact ⟨fun _ ↦ by simp, fun _ ↦ by simp, gridEllipticOp_isSymmetric hh₁ hh₂ testK testC,
    nonneg_gridEllipticOp hh₁ hh₂ hl₁ hl₂ zero_le_one (fun _ _ ↦ by simp) (fun _ _ ↦ by simp),
    coercive_gridEllipticOp hh₁ hh₂ hl₁ hl₂ (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)⟩

private lemma testSample_ne_zero_of_node {N₁ N₂ : ℕ} {h : ℝ} (hh : 0 < h) (t : ℝ)
    (p : Fin N₁ × Fin N₂) (hp : gridNode h h p ∈ testSourceRegion) :
    gridSample N₁ N₂ hh hh (fun x ↦ testF x t) ≠ 0 := by
  intro hzero
  have hval := congrArg (fun v : GridH N₁ N₂ h h hh hh ↦ v p) hzero
  rw [gridSample_apply, testF_apply, SimpleGraph.weightedL2_apply_zero] at hval
  simp only [hp, ↓reduceIte] at hval
  norm_num at hval

private lemma adjoint_ne_zero_of_tightFrame {ι : Type*} [Fintype ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Hα : ι → Type*} [∀ α, NormedAddCommGroup (Hα α)] [∀ α, InnerProductSpace ℝ (Hα α)]
    [∀ α, CompleteSpace (Hα α)] {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R)
    {u : H} (hu : u ≠ 0) : (frameSynthesis R).adjoint u ≠ 0 := by
  intro h0
  have hnorm := frameSynthesis_adjoint_norm hR u
  rw [h0, norm_zero, eq_comm, norm_eq_zero] at hnorm
  exact hu hnorm

private lemma existsUnique_oneStep_traj {E : Type*} (step : ℕ → E → E → Prop)
    (hex : ∀ k u, ∃! v, step k u v) (N : ℕ) (u₀ : E) :
    (∃ w : ℕ → E, w 0 = u₀ ∧ ∀ n < N, step n (w n) (w (n + 1))) ∧
      ∀ w₁ w₂ : ℕ → E,
        w₁ 0 = u₀ → (∀ n < N, step n (w₁ n) (w₁ (n + 1))) →
        w₂ 0 = u₀ → (∀ n < N, step n (w₂ n) (w₂ (n + 1))) →
        ∀ n ≤ N, w₁ n = w₂ n := by
  let w : ℕ → E := fun n ↦ Nat.rec u₀ (fun k wk ↦ (hex k wk).choose) n
  refine ⟨⟨w, rfl, fun k _ ↦ (hex k (w k)).choose_spec.1⟩,
    fun w₁ w₂ hw₁0 hs₁ hw₂0 hs₂ n hn ↦ ?_⟩
  induction n with
  | zero => rw [hw₁0, hw₂0]
  | succ m ih =>
    have hm : m < N := Nat.lt_of_succ_le hn
    exact (hex m (w₁ m)).unique (hs₁ m hm) (ih (Nat.le_of_lt hm) ▸ hs₂ m hm)

private lemma existsUnique_twoStep_traj {E : Type*} (step : ℕ → E → E → E → Prop)
    (hex : ∀ m a b, ∃! c, step m a b c) (N : ℕ) (u₀ u₁ : E) :
    (∃ w : ℕ → E, w 0 = u₀ ∧ w 1 = u₁ ∧
        ∀ n, 1 ≤ n → n < N → step n (w (n - 1)) (w n) (w (n + 1))) ∧
      ∀ v₁ v₂ : ℕ → E,
        v₁ 0 = u₀ → v₁ 1 = u₁ → (∀ n, 1 ≤ n → n < N → step n (v₁ (n - 1)) (v₁ n) (v₁ (n + 1))) →
        v₂ 0 = u₀ → v₂ 1 = u₁ → (∀ n, 1 ≤ n → n < N → step n (v₂ (n - 1)) (v₂ n) (v₂ (n + 1))) →
        ∀ n ≤ N, v₁ n = v₂ n := by
  let pair : ℕ → E × E := Nat.rec (u₀, u₁) fun k p ↦ (p.2, (hex (k + 1) p.1 p.2).choose)
  let w : ℕ → E := fun n ↦ (pair n).1
  have hpair : ∀ k, (pair (k + 1)).1 = (pair k).2 := fun _ ↦ rfl
  refine ⟨⟨w, rfl, rfl, fun n hn1 _ ↦ ?_⟩,
    fun v₁ v₂ h10 h11 hs₁ h20 h21 hs₂ n hn ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    change step (k + 1) (pair k).1 (pair (k + 1)).1 (pair (k + 2)).1
    rw [hpair k, hpair (k + 1)]
    exact (hex (k + 1) (pair k).1 (pair k).2).choose_spec.1
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | m
      · rw [h10, h20]
      · rw [h11, h21]
      · have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
        have hmN : m + 1 < N := Nat.lt_of_succ_le hn
        have heq0 : v₁ m = v₂ m := ih m (by omega) (by omega)
        have heq1 : v₁ (m + 1) = v₂ (m + 1) := ih (m + 1) (by omega) (by omega)
        have hu := hs₁ (m + 1) hm1 hmN
        have hv := hs₂ (m + 1) hm1 hmN
        simp only [Nat.add_sub_cancel] at hu hv
        exact (hex (m + 1) (v₁ m) (v₁ (m + 1))).unique hu (heq0 ▸ heq1 ▸ hv)

/-- Positivity of the uniform $64 \times 64$ unit-square grid step $h = 1 / 64$. -/
theorem testStep64_pos : (0 : ℝ) < 1 / 64 := by norm_num

/-- Positivity of the uniform $4 \times 4$ unit-square grid step $h = 1 / 4$. -/
theorem testStep4_pos : (0 : ℝ) < 1 / 4 := by norm_num

/-- Unit-square $64 \times 64$ scalar grid Hilbert space for the model test problem. -/
abbrev TestGridH64 : Type := GridH 64 64 (1 / 64) (1 / 64) testStep64_pos testStep64_pos

/-- Decomposed $64 \times 64$ two-color red-black Hilbert space ($m_1 = m_2 = 32$). -/
abbrev TestRedBlackH64 : Type :=
  DecomposedGridH (redBlackCover 64 64 32 32) (1 / 64) (1 / 64) testStep64_pos testStep64_pos

/-- Restriction operator family $R_\alpha$ for `redBlackCover 64 64 32 32` on `TestGridH64`. -/
noncomputable def testRedBlackRestrict64 :
    ∀ α : Fin 2, TestGridH64 →L[ℝ]
      SubdomainH (redBlackCover 64 64 32 32) (1 / 64) (1 / 64) testStep64_pos testStep64_pos α :=
  subdomainRestrict (redBlackCover 64 64 32 32) testStep64_pos testStep64_pos

theorem testRedBlackRestrict64_def :
    testRedBlackRestrict64 =
      subdomainRestrict (redBlackCover 64 64 32 32) testStep64_pos testStep64_pos := by rfl

/-- Model elliptic operator `testOp` on `TestGridH64`. -/
noncomputable def testOp64 : TestGridH64 →L[ℝ] TestGridH64 :=
  testOp testStep64_pos testStep64_pos

theorem testOp64_def : testOp64 = testOp testStep64_pos testStep64_pos := by rfl

/-- Sampled right-hand side `gridSample 64 64 ... (fun x ↦ testF x t)` on `TestGridH64`. -/
noncomputable def testSource64 (t : ℝ) : TestGridH64 :=
  gridSample 64 64 testStep64_pos testStep64_pos (fun x ↦ testF x t)

theorem testSource64_def :
    testSource64 =
      fun t ↦ gridSample 64 64 testStep64_pos testStep64_pos (fun x ↦ testF x t) := by
  rfl

@[simp, grind =]
theorem testSource64_apply (t : ℝ) (p : Fin 64 × Fin 64) :
    testSource64 t p = testF (gridNode (1 / 64) (1 / 64) p) t := by
  rw [testSource64_def, gridSample_apply]

private lemma testProblem64_props :
    IsNonOverlappingCover (redBlackCover 64 64 32 32) ∧
      IsTightFrame testRedBlackRestrict64 ∧
      testOp64.IsSymmetric ∧
      0 ≤ testOp64 ∧
      (∀ v : TestGridH64, 1 * ‖v‖ ^ 2 ≤ ⟪v, testOp64 v⟫_ℝ) ∧
      ∀ t : ℝ, testSource64 t ≠ 0 := by
  have hl : ((64 : ℕ) : ℝ) * (1 / 64 : ℝ) = 1 := by norm_num
  have hcov := redBlackCover_isNonOverlappingCover 64 64 32 32
  have htf : IsTightFrame testRedBlackRestrict64 := by
    rw [testRedBlackRestrict64_def]
    exact isTightFrame_subdomainRestrict (((isNonOverlappingCover_iff _).mp hcov).1)
      testStep64_pos testStep64_pos
  rcases testProblem_coeff_and_coercivity (N₁ := 64) (N₂ := 64)
    testStep64_pos testStep64_pos hl hl with ⟨_, _, hAsym, hAnonneg, hAcoer⟩
  rw [← testOp64_def] at hAsym hAnonneg hAcoer
  refine ⟨hcov, htf, hAsym, hAnonneg, hAcoer, fun t ↦ ?_⟩
  rw [testSource64_def]
  exact testSample_ne_zero_of_node testStep64_pos t (⟨32, by decide⟩, ⟨0, by decide⟩)
    (by rw [mem_testSourceRegion_iff, gridNode_apply_zero, gridNode_apply_one]; norm_num)

private lemma ne_zero_of_twoLevelWeighted_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B : E →L[ℝ] E} {σ τ : ℝ} {u ψ : E}
    (hstep : IsTwoLevelWeightedStep B σ τ 0 u ψ) (hψ : ψ ≠ 0) : u ≠ 0 := by
  rintro rfl; rw [isTwoLevelWeightedStep_iff] at hstep; simp at hstep; exact hψ hstep.symm

private lemma ne_zero_of_diagTwoLevel_zero {ι : Type*} [Fintype ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Hα : ι → Type*} [∀ α, NormedAddCommGroup (Hα α)] [∀ α, InnerProductSpace ℝ (Hα α)]
    [∀ α, CompleteSpace (Hα α)] {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H} {σ τ : ℝ}
    {w₁ ψ : PiLp 2 Hα} (hstep : IsTwoLevelDiagSplitStep R A σ τ 0 w₁ ψ) (hψ : ψ ≠ 0) :
    w₁ ≠ 0 := by
  rintro rfl; rw [isTwoLevelDiagSplitStep_iff] at hstep; simp at hstep; exact hψ hstep.symm

/-- **Joint intended-domain witness for two-level schemes on the $64 \times 64$ red-black grid**:
on the unit square ($l_1 = l_2 = 1$) with $N_1 = N_2 = 64$, $m_1 = m_2 = 32$, $\tau = 10^{-3}$,
and $N = 100$ steps ($T = 0.1$), both the reference fully implicit scheme ($\sigma = 1$) and the
two-level red-black diagonal splitting scheme ($\sigma = 1 = 2 / 2$) admit unique, strictly
nonzero discrete evolutions satisfying unconditional scalar, vector, and coercive $L^2$ stability
estimates. -/
theorem testProblem_twoLevel_redBlack_stable :
    let τ : ℝ := 1 / 1000
    let N : ℕ := 100
    let φ : ℕ → TestGridH64 := fun n ↦ testSource64 ((n : ℝ) * τ)
    let φ_vec : ℕ → TestRedBlackH64 :=
      fun n ↦ (frameSynthesis testRedBlackRestrict64).adjoint (φ n)
    ∃ (y : ℕ → TestGridH64) (w : ℕ → TestRedBlackH64),
      (IsNonOverlappingCover (redBlackCover 64 64 32 32) ∧
        IsTightFrame testRedBlackRestrict64 ∧ (N : ℝ) * τ = 1 / 10) ∧
      (IsGridTwoLevelScheme testOp64 1 τ N 0 φ y ∧
        ∀ y' : ℕ → TestGridH64,
          IsGridTwoLevelScheme testOp64 1 τ N 0 φ y' → ∀ n ≤ N, y' n = y n) ∧
      (w 0 = 0 ∧
        (∀ n < N, IsTwoLevelDiagSplitStep testRedBlackRestrict64 testOp64 1 τ
          (w n) (w (n + 1)) (φ_vec (n + 1))) ∧
        ∀ w' : ℕ → TestRedBlackH64, w' 0 = 0 →
          (∀ n < N, IsTwoLevelDiagSplitStep testRedBlackRestrict64 testOp64 1 τ
            (w' n) (w' (n + 1)) (φ_vec (n + 1))) →
          ∀ n ≤ N, w' n = w n) ∧
      (y 1 ≠ 0 ∧ w 1 ≠ 0) ∧
      (∀ n < N, energyNormSq testOp64 (y (n + 1)) ≤
        (1 / 2 : ℝ) * ∑ m ∈ Finset.range (n + 1), τ * ‖φ (m + 1)‖ ^ 2) ∧
      (∀ n < N,
        energyNormSq (liftedBlockOp testRedBlackRestrict64 testOp64) (w (n + 1)) ≤
          (1 / 2 : ℝ) * ∑ m ∈ Finset.range (n + 1), τ * ‖φ (m + 1)‖ ^ 2 ∧
        1 * ‖frameSynthesis testRedBlackRestrict64 (w (n + 1))‖ ^ 2 ≤
          energyNormSq testOp64 (frameSynthesis testRedBlackRestrict64 (w (n + 1)))) := by
  intro τ N φ φ_vec
  have hτ : 0 < τ := by norm_num [τ]
  rcases testProblem64_props with ⟨hcov, htf, hAsym, hAnonneg, hAcoer, hsrc_ne⟩
  obtain ⟨⟨y, hy⟩, hy_uniq⟩ := existsUnique_gridTwoLevelScheme hAnonneg zero_le_one hτ N 0 φ
  obtain ⟨⟨w, hw0, hw_step⟩, hw_uniq⟩ := existsUnique_oneStep_traj
    (fun k u v ↦ IsTwoLevelDiagSplitStep testRedBlackRestrict64 testOp64 1 τ u v (φ_vec (k + 1)))
    (fun k u ↦ existsUnique_twoLevelDiagSplit_step testRedBlackRestrict64 hAnonneg zero_le_one hτ
      u (φ_vec (k + 1))) N 0
  rcases (isGridTwoLevelScheme_iff testOp64 1 τ N 0 φ y).mp hy with ⟨hy0, hst⟩
  have hy1_ne : y 1 ≠ 0 := ne_zero_of_twoLevelWeighted_zero
    (hy0 ▸ weightedTimeSource_one_weight φ 0 ▸ hst 0 (by decide : 0 < N)) (hsrc_ne _)
  have hw1_ne : w 1 ≠ 0 := ne_zero_of_diagTwoLevel_zero
    (hw0 ▸ hw_step 0 (by decide : 0 < N)) (adjoint_ne_zero_of_tightFrame htf (hsrc_ne _))
  refine ⟨y, w, ⟨hcov, htf, by norm_num [N, τ]⟩,
    ⟨hy, fun y' hy' n hn ↦ hy_uniq y' y hy' hy n hn⟩,
    ⟨hw0, hw_step, fun w' hw'0 hw's n hn ↦ hw_uniq w' w hw'0 hw's hw0 hw_step n hn⟩,
    ⟨hy1_ne, hw1_ne⟩, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · simpa [weightedTimeSource_one_weight] using
      twoLevelScheme_energy_bound hAnonneg (by norm_num) hτ hy hn
  · have hAsym_lift := liftedBlockOp_isSymmetric (R := testRedBlackRestrict64) hAsym
    have hb := twoLevelDiagSplit_energy_bound hAnonneg
      (by norm_num : (Fintype.card (Fin 2) : ℝ) / 2 ≤ 1) hτ n
      (φ := fun m ↦ φ_vec (m + 1)) fun m hm ↦ hw_step m (Nat.lt_of_le_of_lt hm hn)
    have hsum : ∑ m ∈ Finset.range (n + 1), τ * ‖φ_vec (m + 1)‖ ^ 2 =
        ∑ m ∈ Finset.range (n + 1), τ * ‖φ (m + 1)‖ ^ 2 :=
      Finset.sum_congr rfl fun m _ ↦ by rw [frameSynthesis_adjoint_norm htf]
    rw [← energyNormSq_eq_inner_right hAsym_lift (w (n + 1)),
      ← energyNormSq_eq_inner_right hAsym_lift (w 0), hw0, energyNormSq_zero, zero_add,
      hsum] at hb
    exact ⟨hb, by rw [energyNormSq_eq_inner_right hAsym]; exact hAcoer _⟩

/-- **Joint intended-domain witness for three-level schemes on the $64 \times 64$ red-black
grid**: with Crank–Nicolson first step and homogeneous initial state $y^0 = 0$, both the
second-order reference three-level scheme ($\sigma = 1/4$) and the three-level red-black diagonal
splitting scheme ($\sigma = 1/2 = 2/4$) admit unique, strictly nonzero discrete evolutions
satisfying unconditional midpoint-average energy stability on $N_1 = N_2 = 64$, $\tau = 10^{-3}$,
$N = 100$. -/
theorem testProblem_threeLevel_redBlack_stable :
    let τ : ℝ := 1 / 1000
    let N : ℕ := 100
    let φ_half : TestGridH64 := testSource64 (τ / 2)
    let φ : ℕ → TestGridH64 := fun n ↦ testSource64 ((n : ℝ) * τ)
    let φ_vec : ℕ → TestRedBlackH64 :=
      fun n ↦ (frameSynthesis testRedBlackRestrict64).adjoint (φ n)
    ∃ (y : ℕ → TestGridH64) (w : ℕ → TestRedBlackH64),
      (y 0 = 0 ∧ IsTwoLevelWeightedStep testOp64 (1 / 2) τ (y 0) (y 1) φ_half ∧
        ∀ n, 1 ≤ n → n < N →
          IsThreeLevelWeightedStep testOp64 (1 / 4) τ (y (n - 1)) (y n) (y (n + 1)) (φ n)) ∧
      (∀ y' : ℕ → TestGridH64,
        y' 0 = 0 → IsTwoLevelWeightedStep testOp64 (1 / 2) τ (y' 0) (y' 1) φ_half →
        (∀ n, 1 ≤ n → n < N →
          IsThreeLevelWeightedStep testOp64 (1 / 4) τ (y' (n - 1)) (y' n) (y' (n + 1)) (φ n)) →
        ∀ n ≤ N, y' n = y n) ∧
      (w 0 = 0 ∧ w 1 = (frameSynthesis testRedBlackRestrict64).adjoint (y 1) ∧
        ∀ n, 1 ≤ n → n < N → IsThreeLevelDiagSplitStep testRedBlackRestrict64 testOp64 (1 / 2) τ
          (w (n - 1)) (w n) (w (n + 1)) (φ_vec n)) ∧
      (∀ w' : ℕ → TestRedBlackH64,
        w' 0 = 0 → w' 1 = (frameSynthesis testRedBlackRestrict64).adjoint (y 1) →
        (∀ n, 1 ≤ n → n < N → IsThreeLevelDiagSplitStep testRedBlackRestrict64 testOp64 (1 / 2) τ
          (w' (n - 1)) (w' n) (w' (n + 1)) (φ_vec n)) →
        ∀ n ≤ N, w' n = w n) ∧
      (y 1 ≠ 0 ∧ w 1 ≠ 0) ∧
      (∀ n < N, energyNormSq testOp64 (threeLevelAvg (y n) (y (n + 1))) ≤
        energyNormSq testOp64 (threeLevelAvg 0 (y 1)) +
          (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 n, τ * ‖φ m‖ ^ 2) ∧
      (∀ n < N, energyNormSq (liftedBlockOp testRedBlackRestrict64 testOp64)
          (threeLevelAvg (w n) (w (n + 1))) ≤
        ⟪w 1 - w 0,
            ((1 / 2 : ℝ) • diagBlockOp testRedBlackRestrict64 testOp64 -
              (1 / 4 : ℝ) • liftedBlockOp testRedBlackRestrict64 testOp64) (w 1 - w 0)⟫_ℝ +
          energyNormSq testOp64 (threeLevelAvg 0 (y 1)) +
          (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 n, τ * ‖φ m‖ ^ 2) := by
  intro τ N φ_half φ φ_vec
  have hτ : 0 < τ := by norm_num [τ]
  rcases testProblem64_props with ⟨_, htf, hAsym, hAnonneg, _, hsrc_ne⟩
  have hcn_ex := existsUnique_twoLevelWeighted_step hAnonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hτ 0
    φ_half
  let y₁ := hcn_ex.choose
  have hy₁_cn : IsTwoLevelWeightedStep testOp64 (1 / 2) τ 0 y₁ φ_half := hcn_ex.choose_spec.1
  obtain ⟨⟨y, hy0, hy1, hy_step⟩, hy_uniq⟩ := existsUnique_twoStep_traj
    (fun m a b c ↦ IsThreeLevelWeightedStep testOp64 (1 / 4) τ a b c (φ m))
    (fun m a b ↦ existsUnique_threeLevelWeighted_step_of_nonneg hAnonneg (by norm_num) hτ a b
      (φ m)) N 0 y₁
  obtain ⟨⟨w, hw0, hw1, hw_step⟩, hw_uniq⟩ := existsUnique_twoStep_traj
    (fun m a b c ↦
      IsThreeLevelDiagSplitStep testRedBlackRestrict64 testOp64 (1 / 2) τ a b c (φ_vec m))
    (fun m a b ↦ existsUnique_threeLevelDiagSplit_step testRedBlackRestrict64 hAnonneg
      (by norm_num) hτ a b (φ_vec m))
    N 0 ((frameSynthesis testRedBlackRestrict64).adjoint (y 1))
  have hy1_ne : y 1 ≠ 0 := ne_zero_of_twoLevelWeighted_zero (hy1 ▸ hy₁_cn) (hsrc_ne _)
  have hw1_ne : w 1 ≠ 0 := hw1 ▸ adjoint_ne_zero_of_tightFrame htf hy1_ne
  refine ⟨y, w, ⟨hy0, hy0 ▸ hy1 ▸ hy₁_cn, hy_step⟩,
    fun y' hy'0 hy'cn hy's n hn ↦
      hy_uniq y' y hy'0 (hcn_ex.unique (hy'0 ▸ hy'cn) hy₁_cn) hy's hy0 hy1 hy_step n hn,
    ⟨hw0, hw1, hw_step⟩,
    fun w' hw'0 hw'1 hw's n hn ↦ hw_uniq w' w hw'0 hw'1 hw's hw0 hw1 hw_step n hn,
    ⟨hy1_ne, hw1_ne⟩, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · have hb := threeLevelWeighted_energy_bound hAnonneg (le_rfl : (1 / 4 : ℝ) ≤ 1 / 4) hτ n
      fun k hk1 hkn ↦ hy_step k hk1 (Nat.lt_of_le_of_lt hkn hn)
    rw [← energyNormSq_eq_inner_right hAsym (threeLevelAvg (y n) (y (n + 1))),
      ← energyNormSq_eq_inner_right hAsym (threeLevelAvg (y 0) (y 1)), hy0] at hb
    linarith
  · have hAsym_lift := liftedBlockOp_isSymmetric (R := testRedBlackRestrict64) hAsym
    have hb := threeLevelDiagSplit_energy_bound hAnonneg
      (by norm_num : (Fintype.card (Fin 2) : ℝ) / 4 ≤ 1 / 2) hτ n
      fun k hk1 hkn ↦ hw_step k hk1 (Nat.lt_of_le_of_lt hkn hn)
    have hsum : ∑ m ∈ Finset.Icc 1 n, τ * ‖φ_vec m‖ ^ 2 =
        ∑ m ∈ Finset.Icc 1 n, τ * ‖φ m‖ ^ 2 :=
      Finset.sum_congr rfl fun m _ ↦ by rw [frameSynthesis_adjoint_norm htf]
    have havg0 : ⟪threeLevelAvg (w 0) (w 1),
          liftedBlockOp testRedBlackRestrict64 testOp64 (threeLevelAvg (w 0) (w 1))⟫_ℝ =
        energyNormSq testOp64 (threeLevelAvg 0 (y 1)) := by
      have hS : frameSynthesis testRedBlackRestrict64 (threeLevelAvg (w 0) (w 1)) =
          threeLevelAvg 0 (y 1) := by
        rw [threeLevelAvg_def, threeLevelAvg_def, hw0, hw1, map_smul, map_add, map_zero,
          show frameSynthesis testRedBlackRestrict64
              ((frameSynthesis testRedBlackRestrict64).adjoint (y 1)) = y 1 from
            DFunLike.congr_fun (frameSynthesis_comp_adjoint htf) (y 1)]
      rw [real_inner_comm, inner_liftedBlockOp, real_inner_comm, hS,
        ← energyNormSq_eq_inner_right hAsym]
    rwa [← energyNormSq_eq_inner_right hAsym_lift (threeLevelAvg (w n) (w (n + 1))), havg0, hsum]
      at hb

/-- **Joint intended-domain witness for the alternating-triangular scheme on the $64 \times 64$
red-black grid**: verifies the self-adjoint triangular operator decomposition, Peaceman–Rachford
two-half-step equivalence, unique solvability, nontrivial discrete evolution, and parameter-free
unconditional energy stability on the model test problem. -/
theorem testProblem_altTri_redBlack_stable :
    let τ : ℝ := 1 / 1000
    let N : ℕ := 100
    let φ_mid : ℕ → TestGridH64 := fun n ↦ testSource64 (((n : ℝ) + 1 / 2) * τ)
    let φ_mid_vec : ℕ → TestRedBlackH64 :=
      fun n ↦ (frameSynthesis testRedBlackRestrict64).adjoint (φ_mid n)
    ∃ (w whalf : ℕ → TestRedBlackH64),
      (lowerTriBlockOp testRedBlackRestrict64 testOp64 +
          upperTriBlockOp testRedBlackRestrict64 testOp64 =
          liftedBlockOp testRedBlackRestrict64 testOp64 ∧
        (lowerTriBlockOp testRedBlackRestrict64 testOp64).adjoint =
          upperTriBlockOp testRedBlackRestrict64 testOp64) ∧
      (w 0 = 0 ∧ ∀ n < N,
        IsAltTriFactorizedStep testRedBlackRestrict64 testOp64 τ (w n) (w (n + 1))
          (φ_mid_vec n)) ∧
      (∀ n < N,
        IsAltTriHalfStepSystem testRedBlackRestrict64 testOp64 τ (w n) (whalf n) (w (n + 1))
          (φ_mid_vec n)) ∧
      (∀ w' : ℕ → TestRedBlackH64, w' 0 = 0 →
        (∀ n < N, IsAltTriFactorizedStep testRedBlackRestrict64 testOp64 τ (w' n) (w' (n + 1))
          (φ_mid_vec n)) →
        ∀ n ≤ N, w' n = w n) ∧
      w 1 ≠ 0 ∧
      (∀ n < N,
        energyNormSq (liftedBlockOp testRedBlackRestrict64 testOp64) (w (n + 1)) ≤
          (1 / 2 : ℝ) * ∑ m ∈ Finset.range (n + 1), τ * ‖φ_mid m‖ ^ 2 ∧
        energyNormSq testOp64 (frameSynthesis testRedBlackRestrict64 (w (n + 1))) ≤
          (1 / 2 : ℝ) * ∑ m ∈ Finset.range (n + 1), τ * ‖φ_mid m‖ ^ 2) := by
  intro τ N φ_mid φ_mid_vec
  have hτ : 0 < τ := by norm_num [τ]
  rcases testProblem64_props with ⟨_, htf, hAsym, hAnonneg, _, hsrc_ne⟩
  obtain ⟨⟨w, hw0, hw_step⟩, hw_uniq⟩ := existsUnique_oneStep_traj
    (fun k u v ↦ IsAltTriFactorizedStep testRedBlackRestrict64 testOp64 τ u v (φ_mid_vec k))
    (fun k u ↦ existsUnique_altTriFactorized_step testRedBlackRestrict64 hAnonneg hτ u
      (φ_mid_vec k)) N 0
  let whalf : ℕ → TestRedBlackH64 := fun n ↦ w n + (1 / 2 : ℝ) •
    (1 + (τ / 2) • upperTriBlockOp testRedBlackRestrict64 testOp64) (w (n + 1) - w n)
  have hw1_ne : w 1 ≠ 0 := by
    rintro hw1
    have h0 := hw_step 0 (by decide : 0 < N)
    rw [isAltTriFactorizedStep_iff, hw0, hw1] at h0
    simp at h0
    exact adjoint_ne_zero_of_tightFrame htf (hsrc_ne _) h0.symm
  refine ⟨w, whalf,
    ⟨lowerTriBlockOp_add_upperTriBlockOp _ _, lowerTriBlockOp_adjoint hAsym⟩,
    ⟨hw0, hw_step⟩,
    fun n hn ↦ (isAltTriHalfStepSystem_iff_factorized _ _ hτ.ne' _ _ _ _).mpr ⟨hw_step n hn, rfl⟩,
    fun w' hw'0 hw's n hn ↦ hw_uniq w' w hw'0 hw's hw0 hw_step n hn,
    hw1_ne, fun n hn ↦ ?_⟩
  have hAsym_lift := liftedBlockOp_isSymmetric (R := testRedBlackRestrict64) hAsym
  have hb_vec := altTriFactorized_energy_bound hAnonneg hτ n
    fun m hm ↦ hw_step m (Nat.lt_of_le_of_lt hm hn)
  have hsum : ∑ m ∈ Finset.range (n + 1), τ * ‖φ_mid_vec m‖ ^ 2 =
      ∑ m ∈ Finset.range (n + 1), τ * ‖φ_mid m‖ ^ 2 :=
    Finset.sum_congr rfl fun m _ ↦ by rw [frameSynthesis_adjoint_norm htf]
  rw [← energyNormSq_eq_inner_right hAsym_lift (w (n + 1)),
    ← energyNormSq_eq_inner_right hAsym_lift (w 0), hw0, energyNormSq_zero, zero_add,
    hsum] at hb_vec
  have hb_scal := altTriFactorized_synthesized_energy_bound htf hAnonneg hτ (v₀ := 0)
    (φ_H := φ_mid) n (fun m hm ↦ hw_step m (Nat.lt_of_le_of_lt hm hn))
    (by simp [hw0]) (fun _ _ ↦ rfl)
  rw [← energyNormSq_eq_inner_right hAsym (frameSynthesis testRedBlackRestrict64 (w (n + 1))),
    map_zero, inner_zero_right, zero_add] at hb_scal
  exact ⟨hb_vec, hb_scal⟩

/-- **Joint intended-domain witness on the overlapping four-subdomain cover
`figTwoOverlappingCover` ($p = 4$)**: on the unit square with `testK = 1` and `testC = 1`,
`frameSynthesis R` has a nontrivial kernel (`v_ker ≠ 0` with `frameSynthesis R v_ker = 0` and
`liftedBlockOp R A v_ker = 0`), while both the two-level ($\sigma = 2 = 4 / 2$) and three-level
($\sigma = 1 = 4 / 4$) diagonal splitting schemes remain uniquely solvable, strictly nonzero under
`testF`, and unconditionally energy-stable. -/
theorem testProblem_overlapping_figTwo_stable :
    let τ : ℝ := 1 / 1000
    let N : ℕ := 100
    let R := subdomainRestrict figTwoOverlappingCover testStep4_pos testStep4_pos
    let A := testOp (N₁ := 4) (N₂ := 4) testStep4_pos testStep4_pos
    let φ_half : GridH 4 4 (1 / 4) (1 / 4) testStep4_pos testStep4_pos :=
      gridSample 4 4 testStep4_pos testStep4_pos (fun x ↦ testF x (τ / 2))
    let φ : ℕ → GridH 4 4 (1 / 4) (1 / 4) testStep4_pos testStep4_pos :=
      fun n ↦ gridSample 4 4 testStep4_pos testStep4_pos (fun x ↦ testF x ((n : ℝ) * τ))
    let φ_vec : ℕ → DecomposedGridH figTwoOverlappingCover (1 / 4) (1 / 4)
        testStep4_pos testStep4_pos :=
      fun n ↦ (frameSynthesis R).adjoint (φ n)
    ∃ (v_ker : DecomposedGridH figTwoOverlappingCover (1 / 4) (1 / 4) testStep4_pos testStep4_pos)
      (w₂ w₃ : ℕ → DecomposedGridH figTwoOverlappingCover (1 / 4) (1 / 4)
        testStep4_pos testStep4_pos),
      (IsGridCover figTwoOverlappingCover ∧ ¬ IsNonOverlappingCover figTwoOverlappingCover ∧
        IsTightFrame R) ∧
      (v_ker ≠ 0 ∧ frameSynthesis R v_ker = 0 ∧ liftedBlockOp R A v_ker = 0) ∧
      (w₂ 0 = 0 ∧ (∀ n < N, IsTwoLevelDiagSplitStep R A 2 τ (w₂ n) (w₂ (n + 1)) (φ_vec (n + 1))) ∧
        w₂ 1 ≠ 0 ∧
        ∀ n < N, energyNormSq A (frameSynthesis R (w₂ (n + 1))) ≤
          (1 / 2 : ℝ) * ∑ m ∈ Finset.range (n + 1), τ * ‖φ (m + 1)‖ ^ 2) ∧
      (w₃ 0 = 0 ∧
        (∃ y₁ : GridH 4 4 (1 / 4) (1 / 4) testStep4_pos testStep4_pos,
          IsTwoLevelWeightedStep A (1 / 2) τ 0 y₁ φ_half ∧ w₃ 1 = (frameSynthesis R).adjoint y₁) ∧
        (∀ n, 1 ≤ n → n < N →
          IsThreeLevelDiagSplitStep R A 1 τ (w₃ (n - 1)) (w₃ n) (w₃ (n + 1)) (φ_vec n)) ∧
        w₃ 1 ≠ 0 ∧
        ∀ n < N, energyNormSq A (frameSynthesis R (threeLevelAvg (w₃ n) (w₃ (n + 1)))) ≤
          ⟪w₃ 1 - w₃ 0,
              ((1 : ℝ) • diagBlockOp R A - (1 / 4 : ℝ) • liftedBlockOp R A) (w₃ 1 - w₃ 0)⟫_ℝ +
            energyNormSq A (frameSynthesis R (threeLevelAvg (w₃ 0) (w₃ 1))) +
            (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 n, τ * ‖φ m‖ ^ 2) := by
  intro τ N R A φ_half φ φ_vec
  have hl : ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 := by norm_num
  have hτ : 0 < τ := by norm_num [τ]
  have hcov : IsGridCover figTwoOverlappingCover := figTwoOverlappingCover_isGridCover
  have hm4 : nodeMultiplicity figTwoOverlappingCover (1, 1) = 4 :=
    figTwoOverlappingCover_multiplicity_values.2.2.1
  have hnot_no : ¬ IsNonOverlappingCover figTwoOverlappingCover := fun hno ↦ by
    have hm1 := nodeMultiplicity_eq_one hno (1, 1); omega
  have htf : IsTightFrame R := isTightFrame_subdomainRestrict hcov testStep4_pos testStep4_pos
  rcases testProblem_coeff_and_coercivity testStep4_pos testStep4_pos hl hl with
    ⟨_, _, hAsym, hAnonneg, _⟩
  let p₁ : Fin 4 × Fin 4 := (1, 1)
  have hp₁_all : ∀ α : Fin 4, p₁ ∈ figTwoOverlappingCover α := by
    have hcard : (Finset.univ.filter fun α : Fin 4 ↦ p₁ ∈ figTwoOverlappingCover α).card =
        (Finset.univ : Finset (Fin 4)).card := by
      rw [← nodeMultiplicity_eq_card_filter, hm4]; rfl
    have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
    intro α
    have hmem : α ∈ Finset.univ.filter (fun β : Fin 4 ↦ p₁ ∈ figTwoOverlappingCover β) :=
      hall.symm ▸ Finset.mem_univ α
    exact (Finset.mem_filter.mp hmem).2
  let v_ker : DecomposedGridH figTwoOverlappingCover (1 / 4) (1 / 4)
      testStep4_pos testStep4_pos :=
    (PiLp.continuousLinearEquiv 2 ℝ
      (SubdomainH figTwoOverlappingCover (1 / 4) (1 / 4) testStep4_pos testStep4_pos)).symm
      fun α ↦ subdomainFunOf figTwoOverlappingCover testStep4_pos testStep4_pos α fun x ↦
        if x.1 = p₁ then (if α = 0 then 1 else if α = 1 then -1 else 0) else 0
  have hv_apply : ∀ (α : Fin 4) (x : {x // x ∈ figTwoOverlappingCover α}),
      v_ker α x = if x.1 = p₁ then (if α = 0 then 1 else if α = 1 then -1 else 0) else 0 :=
    fun α x ↦ subdomainFunOf_apply figTwoOverlappingCover testStep4_pos testStep4_pos α _ x
  have hv_ne : v_ker ≠ 0 := fun hv0 ↦ by
    have hval := congrArg (fun z : DecomposedGridH figTwoOverlappingCover (1 / 4) (1 / 4)
        testStep4_pos testStep4_pos ↦ z 0 ⟨p₁, hp₁_all 0⟩) hv0
    rw [hv_apply 0 ⟨p₁, hp₁_all 0⟩] at hval; norm_num at hval
  have hSv_ker : frameSynthesis R v_ker = 0 := by
    refine gridH_ext fun q ↦ ?_
    rw [frameSynthesis_apply]
    have hsum_eval : (∑ α : Fin 4, (R α).adjoint (v_ker α)) q =
        ∑ α : Fin 4, ((R α).adjoint (v_ker α)) q := by
      have hfin : ∀ (s : Finset (Fin 4))
          (f : Fin 4 → GridH 4 4 (1 / 4) (1 / 4) testStep4_pos testStep4_pos),
          (∑ α ∈ s, f α) q = ∑ α ∈ s, f α q := fun s f ↦ by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s _ ih =>
            rw [Finset.sum_cons, Finset.sum_cons, SimpleGraph.weightedL2_apply_add, ih]
      exact hfin Finset.univ _
    rw [hsum_eval, SimpleGraph.weightedL2_apply_zero, Fin.sum_univ_four]
    simp only [R, subdomainRestrict_adjoint_apply]
    by_cases hqp : q = p₁
    · subst hqp
      have hm0 := hp₁_all 0; have hm1 := hp₁_all 1
      have hm2 := hp₁_all 2; have hm3 := hp₁_all 3
      simp only [hm0, hm1, hm2, hm3, ↓reduceDIte]
      rw [hv_apply 0 ⟨p₁, hm0⟩, hv_apply 1 ⟨p₁, hm1⟩, hv_apply 2 ⟨p₁, hm2⟩, hv_apply 3 ⟨p₁, hm3⟩]
      norm_num
    · split_ifs <;> simp [hv_apply, hqp]
  have hAv_ker : liftedBlockOp R A v_ker = 0 := by
    rw [liftedBlockOp_apply, hSv_ker, map_zero, map_zero]
  obtain ⟨⟨w₂, hw₂0, hw₂_step⟩, _⟩ := existsUnique_oneStep_traj
    (fun k u v ↦ IsTwoLevelDiagSplitStep R A 2 τ u v (φ_vec (k + 1)))
    (fun k u ↦ existsUnique_twoLevelDiagSplit_step R hAnonneg (by norm_num) hτ u (φ_vec (k + 1)))
    N 0
  have hcn_ex := existsUnique_twoLevelWeighted_step hAnonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hτ 0
    φ_half
  let y₁ := hcn_ex.choose
  have hy₁_cn : IsTwoLevelWeightedStep A (1 / 2) τ 0 y₁ φ_half := hcn_ex.choose_spec.1
  obtain ⟨⟨w₃, hw₃0, hw₃1, hw₃_step⟩, _⟩ := existsUnique_twoStep_traj
    (fun m a b c ↦ IsThreeLevelDiagSplitStep R A 1 τ a b c (φ_vec m))
    (fun m a b ↦ existsUnique_threeLevelDiagSplit_step R hAnonneg zero_le_one hτ a b (φ_vec m))
    N 0 ((frameSynthesis R).adjoint y₁)
  have hp4 : gridNode (1 / 4) (1 / 4) ((⟨2, by decide⟩, ⟨0, by decide⟩) : Fin 4 × Fin 4) ∈
      testSourceRegion := by
    rw [mem_testSourceRegion_iff, gridNode_apply_zero, gridNode_apply_one]; norm_num
  have hw₂1_ne : w₂ 1 ≠ 0 := ne_zero_of_diagTwoLevel_zero (hw₂0 ▸ hw₂_step 0 (by decide : 0 < N))
    (adjoint_ne_zero_of_tightFrame htf (testSample_ne_zero_of_node testStep4_pos _ _ hp4))
  have hy₁_ne : y₁ ≠ 0 := ne_zero_of_twoLevelWeighted_zero hy₁_cn
    (testSample_ne_zero_of_node testStep4_pos _ _ hp4)
  have hw₃1_ne : w₃ 1 ≠ 0 := hw₃1 ▸ adjoint_ne_zero_of_tightFrame htf hy₁_ne
  refine ⟨v_ker, w₂, w₃, ⟨hcov, hnot_no, htf⟩, ⟨hv_ne, hSv_ker, hAv_ker⟩,
    ⟨hw₂0, hw₂_step, hw₂1_ne, fun n hn ↦ ?_⟩,
    ⟨hw₃0, ⟨y₁, hy₁_cn, hw₃1⟩, hw₃_step, hw₃1_ne, fun n hn ↦ ?_⟩⟩
  · have hb := twoLevelDiagSplit_synthesized_energy_bound htf hAnonneg
      (by norm_num : (Fintype.card (Fin 4) : ℝ) / 2 ≤ 2) hτ (v₀ := 0)
      (φ_H := fun m ↦ φ (m + 1)) n (fun m hm ↦ hw₂_step m (Nat.lt_of_le_of_lt hm hn))
      (by simp [hw₂0]) (fun _ _ ↦ rfl)
    rwa [← energyNormSq_eq_inner_right hAsym (frameSynthesis R (w₂ (n + 1))),
      map_zero, inner_zero_right, zero_add] at hb
  · have hb := threeLevelDiagSplit_synthesized_energy_bound htf hAnonneg
      (by norm_num : (Fintype.card (Fin 4) : ℝ) / 4 ≤ 1) hτ (φ_H := φ) n
      (fun m hm1 hmn ↦ hw₃_step m hm1 (Nat.lt_of_le_of_lt hmn hn)) (fun _ _ _ ↦ rfl)
    rwa [← energyNormSq_eq_inner_right hAsym
        (frameSynthesis R (threeLevelAvg (w₃ n) (w₃ (n + 1)))),
      ← energyNormSq_eq_inner_right hAsym
        (frameSynthesis R (threeLevelAvg (w₃ 0) (w₃ 1)))] at hb

end TestProblem

end Papers.arxiv_2206_12143
