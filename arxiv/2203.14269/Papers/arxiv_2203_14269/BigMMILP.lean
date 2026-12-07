module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Koegel, Mohamed Ibrahim, Christian
   Kallies, Rolf Findeisen, "Safe Hierarchical Model Predictive Control and Planning for
   Autonomous Systems", arXiv:2203.14269 (v1), https://arxiv.org/abs/2203.14269v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Papers.arxiv_2203_14269.UpperPlanner

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Big-M Mixed-Integer Linear Programming Reformulation of the Upper-Layer Planner

This module formalizes Section 3.3 of `arXiv:2203.14269v1`:

1. **Polyhedral H-representations of mode constraints**: `PolyhedralModeData` and
   `PolyhedralModeData.MatchesSets` representing `ℤ_i`, `𝕏_i ⊖ ℤ_i`, and `𝕌_i ⊖ K ℤ_i` as
   finite systems of linear inequalities.
2. **Big-M operating-mode scheduling**: `IsBigMModeFeasible`, unique active-mode extraction
   `existsUnique_active_mode_of_isBinary_sum_one`, soundness
   `activeMode_polyhedral_of_isBigMModeFeasible`, and completeness
   `isBigMModeFeasible_of_activeMode`.
3. **Big-M obstacle avoidance**: `EnlargedObstacleTightened`,
   `not_mem_enlarged_obstacle_of_tightened`, `IsBigMObstacleFeasible`, soundness
   `enlargedObstacle_avoided_of_isBigMObstacleFeasible`, and completeness
   `isBigMObstacleFeasible_of_enlargedObstacle_avoided`.
4. **Epigraph MILP linearization of the `\ell_\infty` objective**: `IsInfNormEpigraphFeasible`
   and exact equivalence `exists_infNormEpigraph_le_iff_upperPlanCost_le`.

## Main declarations

- `PolyhedralModeData`, `PolyhedralModeData.MatchesSets`.
- `IsBigMModeFeasible`, `existsUnique_active_mode_of_isBinary_sum_one`,
  `activeMode_polyhedral_of_isBigMModeFeasible`, `isBigMModeFeasible_of_activeMode`.
- `EnlargedObstacleTightened`, `not_mem_enlarged_obstacle_of_tightened`,
  `IsBigMObstacleFeasible`, `enlargedObstacle_avoided_of_isBigMObstacleFeasible`,
  `isBigMObstacleFeasible_of_enlargedObstacle_avoided`.
- `IsInfNormEpigraphFeasible`, `exists_infNormEpigraph_le_iff_upperPlanCost_le`.

## Source correspondence

Corresponds to `arXiv:2203.14269v1` (`paper.tex`), Section 3.3:
- Mode polyhedra `ℤ_i = {x | F_i^z x ≤ G_i^z}`, `𝕏_i ⊖ ℤ_i = {x | F_i^x x ≤ G_i^x}`,
  `𝕌_i ⊖ K ℤ_i = {u | F_i^u u ≤ G_i^u}`: `PolyhedralModeData`, `PolyhedralModeData.MatchesSets`.
- Big-M mode scheduling inequalities with binary `d_i` and `∑_{i=1}^{N_w} d_i = 1`:
  `IsBigMModeFeasible`, `existsUnique_active_mode_of_isBinary_sum_one`,
  `activeMode_polyhedral_of_isBigMModeFeasible`, `isBigMModeFeasible_of_activeMode`.
- Big-M obstacle avoidance inequalities with binary `b_{\ell, a}^i(j)` and
  `∑_{a=1}^{q_\ell} b_{\ell, a}^i(j) ≤ q_\ell - d_i`: `EnlargedObstacleTightened`,
  `not_mem_enlarged_obstacle_of_tightened`, `IsBigMObstacleFeasible`,
  `enlargedObstacle_avoided_of_isBigMObstacleFeasible`,
  `isBigMObstacleFeasible_of_enlargedObstacle_avoided`.
- Linear epigraph reformulation of `J_p`: `IsInfNormEpigraphFeasible`,
  `exists_infNormEpigraph_le_iff_upperPlanCost_le`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped Pointwise

namespace Papers.arxiv_2203_14269

section BigMModeScheduling

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Polyhedral half-space representation `(F_i^z, G_i^z)`, `(F_i^x, G_i^x)`, `(F_i^u, G_i^u)`
for mode `i`'s contract set `ℤ_i`, tightened state set `𝕏_i ⊖ ℤ_i`, and tightened input set
`𝕌_i ⊖ K ℤ_i`. -/
@[ext]
structure PolyhedralModeData (n m : Type*) where
  /-- Number of inequalities defining `ℤ_i`. -/
  qz : ℕ
  /-- Left-hand matrix `F_i^z`. -/
  Fz : Matrix (Fin qz) n ℝ
  /-- Right-hand vector `G_i^z`. -/
  Gz : Fin qz → ℝ
  /-- Number of inequalities defining `𝕏_i ⊖ ℤ_i`. -/
  qx : ℕ
  /-- Left-hand matrix `F_i^x`. -/
  Fx : Matrix (Fin qx) n ℝ
  /-- Right-hand vector `G_i^x`. -/
  Gx : Fin qx → ℝ
  /-- Number of inequalities defining `𝕌_i ⊖ K ℤ_i`. -/
  qu : ℕ
  /-- Left-hand matrix `F_i^u`. -/
  Fu : Matrix (Fin qu) m ℝ
  /-- Right-hand vector `G_i^u`. -/
  Gu : Fin qu → ℝ

/-- Exact agreement between the H-polyhedra of `PolyhedralModeData` and the sets `ℤ_i`,
`𝕏_i ⊖ ℤ_i`, and `𝕌_i ⊖ K ℤ_i`. -/
@[expose]
def PolyhedralModeData.MatchesSets (P : PolyhedralModeData n m)
    (K : Matrix m n ℝ) (mode : OperatingMode n m) (Z : ContractSet n) : Prop :=
  {x : n → ℝ | ∀ r : Fin P.qz, (P.Fz *ᵥ x) r ≤ P.Gz r} = Z.set ∧
  {x : n → ℝ | ∀ r : Fin P.qx, (P.Fx *ᵥ x) r ≤ P.Gx r} =
    Set.minkowskiSub mode.stateSet Z.set ∧
  {u : m → ℝ | ∀ r : Fin P.qu, (P.Fu *ᵥ u) r ≤ P.Gu r} =
    Set.minkowskiSub mode.inputSet ((fun z : n → ℝ ↦ K *ᵥ z) '' Z.set)

/-- Big-M mode scheduling MILP constraints (Section 3.3) with binary mode indicators `d_i`
summing to `1`. -/
@[expose]
def IsBigMModeFeasible {Nw : ℕ} (poly : Fin Nw → PolyhedralModeData n m)
    (Mbig : ℝ) (N : ℕ) (x_init : n → ℝ) (x_p : ℕ → n → ℝ) (u_p : ℕ → m → ℝ)
    (d : Fin Nw → ℝ) : Prop :=
  (∀ i : Fin Nw, Optimization.IsBinary (d i)) ∧
  ∑ i : Fin Nw, d i = 1 ∧
  (∀ i : Fin Nw, ∀ r : Fin (poly i).qz,
    ((poly i).Fz *ᵥ (x_init - x_p 0)) r ≤ (poly i).Gz r + Mbig * (1 - d i)) ∧
  (∀ i : Fin Nw, ∀ j < N, ∀ r : Fin (poly i).qx,
    ((poly i).Fx *ᵥ x_p j) r ≤ (poly i).Gx r + Mbig * (1 - d i)) ∧
  (∀ i : Fin Nw, ∀ j < N, ∀ r : Fin (poly i).qu,
    ((poly i).Fu *ᵥ u_p j) r ≤ (poly i).Gu r + Mbig * (1 - d i))

/-- Any family of binary scalars `d : Fin Nw → ℝ` summing to `1` selects a unique active mode
`i_star : Fin Nw` with `d i_star = 1` and `d i = 0` for all `i ≠ i_star`. -/
theorem existsUnique_active_mode_of_isBinary_sum_one {Nw : ℕ} {d : Fin Nw → ℝ}
    (hbin : ∀ i : Fin Nw, Optimization.IsBinary (d i))
    (hsum : ∑ i : Fin Nw, d i = 1) :
    ∃! i_star : Fin Nw, d i_star = 1 := by
  have hex : ∃ i_star : Fin Nw, d i_star = 1 := by
    by_contra hall
    push Not at hall
    have hzero : ∀ i : Fin Nw, d i = 0 := fun i ↦ (hbin i).eq_zero_of_ne_one (hall i)
    have hsum0 : ∑ i : Fin Nw, d i = 0 := Finset.sum_eq_zero fun i _ ↦ hzero i
    linarith
  obtain ⟨i_star, hi_star⟩ := hex
  refine ⟨i_star, hi_star, fun i hi ↦ ?_⟩
  by_contra hne
  have hle : d i_star + d i ≤ ∑ k : Fin Nw, d k :=
    Finset.add_le_sum (fun k _ ↦ (hbin k).nonneg) (Finset.mem_univ i_star) (Finset.mem_univ i)
      (Ne.symm hne)
  linarith

/-- **Big-M mode scheduling soundness**: if `(x_p, u_p, d)` satisfies `IsBigMModeFeasible` and
`d i_star = 1`, then `(x_p, u_p)` satisfies all unrelaxed polyhedral constraints of mode
`i_star`. -/
theorem activeMode_polyhedral_of_isBigMModeFeasible {Nw : ℕ}
    {poly : Fin Nw → PolyhedralModeData n m} {Mbig : ℝ} {N : ℕ}
    {x_init : n → ℝ} {x_p : ℕ → n → ℝ} {u_p : ℕ → m → ℝ} {d : Fin Nw → ℝ}
    (hfeas : IsBigMModeFeasible poly Mbig N x_init x_p u_p d)
    {i_star : Fin Nw} (hi_star : d i_star = 1) :
    (∀ r : Fin (poly i_star).qz, ((poly i_star).Fz *ᵥ (x_init - x_p 0)) r ≤ (poly i_star).Gz r) ∧
    (∀ j < N, ∀ r : Fin (poly i_star).qx, ((poly i_star).Fx *ᵥ x_p j) r ≤ (poly i_star).Gx r) ∧
    (∀ j < N, ∀ r : Fin (poly i_star).qu, ((poly i_star).Fu *ᵥ u_p j) r ≤ (poly i_star).Gu r) := by
  rcases hfeas with ⟨_, _, hFz, hFx, hFu⟩
  refine ⟨fun r ↦ ?_, fun j hj r ↦ ?_, fun j hj r ↦ ?_⟩
  · simpa [hi_star] using hFz i_star r
  · simpa [hi_star] using hFx i_star j hj r
  · simpa [hi_star] using hFu i_star j hj r

/-- **Big-M mode scheduling completeness**: if mode `i_star` satisfies its unrelaxed polyhedral
constraints and `Mbig` upper-bounds the constraint violations on all inactive modes `i ≠ i_star`,
then the one-hot indicator `d i := if i = i_star then 1 else 0` is feasible for
`IsBigMModeFeasible`. -/
theorem isBigMModeFeasible_of_activeMode {Nw : ℕ}
    {poly : Fin Nw → PolyhedralModeData n m} {Mbig : ℝ} {N : ℕ}
    {x_init : n → ℝ} {x_p : ℕ → n → ℝ} {u_p : ℕ → m → ℝ} {i_star : Fin Nw}
    (hFz_act : ∀ r : Fin (poly i_star).qz,
      ((poly i_star).Fz *ᵥ (x_init - x_p 0)) r ≤ (poly i_star).Gz r)
    (hFx_act : ∀ j < N, ∀ r : Fin (poly i_star).qx,
      ((poly i_star).Fx *ᵥ x_p j) r ≤ (poly i_star).Gx r)
    (hFu_act : ∀ j < N, ∀ r : Fin (poly i_star).qu,
      ((poly i_star).Fu *ᵥ u_p j) r ≤ (poly i_star).Gu r)
    (hFz_big : ∀ i ≠ i_star, ∀ r : Fin (poly i).qz,
      ((poly i).Fz *ᵥ (x_init - x_p 0)) r - (poly i).Gz r ≤ Mbig)
    (hFx_big : ∀ i ≠ i_star, ∀ j < N, ∀ r : Fin (poly i).qx,
      ((poly i).Fx *ᵥ x_p j) r - (poly i).Gx r ≤ Mbig)
    (hFu_big : ∀ i ≠ i_star, ∀ j < N, ∀ r : Fin (poly i).qu,
      ((poly i).Fu *ᵥ u_p j) r - (poly i).Gu r ≤ Mbig) :
    IsBigMModeFeasible poly Mbig N x_init x_p u_p
      (fun i : Fin Nw ↦ if i = i_star then (1 : ℝ) else 0) := by
  classical
  refine ⟨fun i ↦ Optimization.isBinary_ite (i = i_star), ?_, ?_, ?_, ?_⟩
  · simp
  · intro i r
    by_cases hi : i = i_star
    · subst hi
      simpa using hFz_act r
    · have hb := hFz_big i hi r
      simp only [hi, ↓reduceIte, sub_zero, mul_one]
      linarith
  · intro i j hj r
    by_cases hi : i = i_star
    · subst hi
      simpa using hFx_act j hj r
    · have hb := hFx_big i hi j hj r
      simp only [hi, ↓reduceIte, sub_zero, mul_one]
      linarith
  · intro i j hj r
    by_cases hi : i = i_star
    · subst hi
      simpa using hFu_act j hj r
    · have hb := hFu_big i hi j hj r
      simp only [hi, ↓reduceIte, sub_zero, mul_one]
      linarith

end BigMModeScheduling

section BigMObstacleAvoidance

variable {n p : Type*} [Fintype n] [Fintype p]

/-- Validity of enlarged obstacle thresholds `f_{ℓ, a}^i`: whenever a face `a` of obstacle `ℓ`
satisfies `f_{ℓ, a}^i ≤ (E_ℓ y)_a`, the perturbed output `y + C z` satisfies
`f_{ℓ, a} ≤ (E_ℓ (y + C z))_a` for every `z ∈ ℤ_i`. -/
@[expose]
def EnlargedObstacleTightened {H Nw : ℕ} (O : Fin H → PolytopeObstacle p)
    (C : Matrix p n ℝ) (Z : Fin Nw → ContractSet n)
    (f_enlarged : Fin Nw → (l : Fin H) → Fin (O l).q → ℝ) : Prop :=
  ∀ (i : Fin Nw) (l : Fin H) (a : Fin (O l).q) (y : p → ℝ),
    f_enlarged i l a ≤ ((O l).E *ᵥ y) a →
      ∀ z ∈ (Z i).set, (O l).f a ≤ ((O l).E *ᵥ (y + C *ᵥ z)) a

/-- If `f_enlarged` is validly tightened for `(O, C, Z)` and for every obstacle `l` some face `a`
satisfies `f_{ℓ, a}^i ≤ (E_ℓ y)_a`, then `y ∉ 𝕆 ⊕ (-C) ℤ_i`. -/
theorem not_mem_enlarged_obstacle_of_tightened {H Nw : ℕ}
    {O : Fin H → PolytopeObstacle p} {C : Matrix p n ℝ} {Z : Fin Nw → ContractSet n}
    {f_enlarged : Fin Nw → (l : Fin H) → Fin (O l).q → ℝ}
    (htight : EnlargedObstacleTightened O C Z f_enlarged)
    {i : Fin Nw} {y : p → ℝ}
    (hface : ∀ l : Fin H, ∃ a : Fin (O l).q, f_enlarged i l a ≤ ((O l).E *ᵥ y) a) :
    y ∉ obstacleSet O + ((fun z : n → ℝ ↦ -(C *ᵥ z)) '' (Z i).set) := by
  rw [not_mem_add_neg_image_iff]
  intro z hz
  rw [not_mem_obstacleSet_iff]
  intro l
  obtain ⟨a, ha⟩ := hface l
  exact ⟨a, htight i l a y ha z hz⟩

/-- Big-M obstacle avoidance MILP constraints (Section 3.3) with binary face selectors
`b_{\ell, a}^i(j)` and coupling `∑_{a=1}^{q_\ell} b_{\ell, a}^i(j) ≤ q_\ell - d_i`. -/
@[expose]
def IsBigMObstacleFeasible {H Nw : ℕ} (O : Fin H → PolytopeObstacle p)
    (C : Matrix p n ℝ) (f_enlarged : Fin Nw → (l : Fin H) → Fin (O l).q → ℝ)
    (Mbig : ℝ) (N : ℕ) (x_p : ℕ → n → ℝ) (d : Fin Nw → ℝ)
    (b : Fin Nw → ℕ → (l : Fin H) → Fin (O l).q → ℝ) : Prop :=
  (∀ (i : Fin Nw) (j : ℕ) (_ : j < N) (l : Fin H) (a : Fin (O l).q),
    Optimization.IsBinary (b i j l a)) ∧
  (∀ (i : Fin Nw) (j : ℕ) (_ : j < N) (l : Fin H) (a : Fin (O l).q),
    f_enlarged i l a - Mbig * b i j l a ≤ ((O l).E *ᵥ (C *ᵥ x_p j)) a) ∧
  (∀ (i : Fin Nw) (j : ℕ) (_ : j < N) (l : Fin H),
    ∑ a : Fin (O l).q, b i j l a ≤ ((O l).q : ℝ) - d i)

/-- **Big-M obstacle avoidance soundness**: for the active mode `d i_star = 1`, the cardinality
constraint `∑_a b_{\ell, a}^{i_star}(j) ≤ q_\ell - 1` forces at least one binary face variable
`b_{\ell, a}^{i_star}(j) = 0`, establishing `f_{\ell, a}^{i_star} ≤ (E_\ell C x_p(j))_a`. -/
theorem enlargedObstacle_avoided_of_isBigMObstacleFeasible {H Nw : ℕ}
    {O : Fin H → PolytopeObstacle p} {C : Matrix p n ℝ}
    {f_enlarged : Fin Nw → (l : Fin H) → Fin (O l).q → ℝ}
    {Mbig : ℝ} {N : ℕ} {x_p : ℕ → n → ℝ} {d : Fin Nw → ℝ}
    {b : Fin Nw → ℕ → (l : Fin H) → Fin (O l).q → ℝ}
    (hobs : IsBigMObstacleFeasible O C f_enlarged Mbig N x_p d b)
    {i_star : Fin Nw} (hi_star : d i_star = 1) :
    ∀ j < N, ∀ l : Fin H, ∃ a : Fin (O l).q,
      f_enlarged i_star l a ≤ ((O l).E *ᵥ (C *ᵥ x_p j)) a := by
  rcases hobs with ⟨hbin, hface, hcard⟩
  intro j hj l
  have hex0 : ∃ a : Fin (O l).q, b i_star j l a = 0 := by
    by_contra hall
    push Not at hall
    have hone : ∀ a : Fin (O l).q, b i_star j l a = 1 :=
      fun a ↦ (hbin i_star j hj l a).eq_one_of_ne_zero (hall a)
    have hsum : ∑ a : Fin (O l).q, b i_star j l a = ((O l).q : ℝ) := by
      simp [hone]
    have hle := hcard i_star j hj l
    rw [hsum, hi_star] at hle
    linarith
  obtain ⟨a, ha⟩ := hex0
  refine ⟨a, ?_⟩
  have hfa := hface i_star j hj l a
  rw [ha, mul_zero, sub_zero] at hfa
  exact hfa

/-- **Big-M obstacle avoidance completeness**: if mode `i_star` avoids every enlarged obstacle
along `j < N` via face witness `a★(j, l)` and `Mbig ≥ 0` bounds the face residuals across all
modes and faces, then setting `b i j l a = 0` iff `i = i_star ∧ a = a★(j, l)` is feasible for
`IsBigMObstacleFeasible`. -/
theorem isBigMObstacleFeasible_of_enlargedObstacle_avoided {H Nw : ℕ}
    {O : Fin H → PolytopeObstacle p} {C : Matrix p n ℝ}
    {f_enlarged : Fin Nw → (l : Fin H) → Fin (O l).q → ℝ}
    {Mbig : ℝ} {N : ℕ} {x_p : ℕ → n → ℝ} {i_star : Fin Nw}
    (a_star : (j : ℕ) → j < N → (l : Fin H) → Fin (O l).q)
    (hact : ∀ (j : ℕ) (hj : j < N) (l : Fin H),
      f_enlarged i_star l (a_star j hj l) ≤ ((O l).E *ᵥ (C *ᵥ x_p j)) (a_star j hj l))
    (hbig : ∀ (i : Fin Nw) (j : ℕ) (_ : j < N) (l : Fin H) (a : Fin (O l).q),
      f_enlarged i l a - ((O l).E *ᵥ (C *ᵥ x_p j)) a ≤ Mbig) :
    IsBigMObstacleFeasible O C f_enlarged Mbig N x_p
      (fun i : Fin Nw ↦ if i = i_star then (1 : ℝ) else 0)
      (fun i j l a ↦
        if i = i_star ∧ ∃ hj : j < N, a = a_star j hj l then (0 : ℝ) else 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j _ l a
    dsimp only
    split_ifs <;> [exact Optimization.isBinary_zero; exact Optimization.isBinary_one]
  · intro i j hj l a
    dsimp only
    split_ifs with h
    · rcases h with ⟨rfl, _, rfl⟩
      simpa using hact j hj l
    · have hb := hbig i j hj l a
      linarith
  · intro i j hj l
    dsimp only
    by_cases hi : i = i_star
    · subst i
      have hterm :
          ∀ a : Fin (O l).q,
            (if i_star = i_star ∧ ∃ hj' : j < N, a = a_star j hj' l then (0 : ℝ) else 1) =
              if a = a_star j hj l then (0 : ℝ) else 1 := by
        intro a
        by_cases ha : a = a_star j hj l
        · split_ifs with h
          · rfl
          · exfalso
            exact h ⟨rfl, hj, ha⟩
        · split_ifs with h
          · exfalso
            exact ha h.2.2
          · rfl
      have hsplit :
          ∀ a : Fin (O l).q,
            (if a = a_star j hj l then (0 : ℝ) else 1) =
              1 - if a = a_star j hj l then (1 : ℝ) else 0 := by
        intro a
        split_ifs <;> norm_num
      calc
        ∑ a : Fin (O l).q,
            (if h : i_star = i_star ∧ ∃ hj' : j < N, a = a_star j hj' l then (0 : ℝ) else 1) =
          ∑ a : Fin (O l).q, (1 - if a = a_star j hj l then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun a _ ↦ (hterm a).trans (hsplit a)
        _ ≤ ((O l).q : ℝ) - if i_star = i_star then 1 else 0 := by
          rw [Finset.sum_sub_distrib]
          simp
    · simp [hi]

end BigMObstacleAvoidance

section InfNormEpigraph

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Linear epigraph constraints bounding the `\ell_\infty` norms in the upper-layer cost `J_p`. -/
@[expose]
def IsInfNormEpigraphFeasible (x_goal : n → ℝ) (N : ℕ)
    (x_p : ℕ → n → ℝ) (u_p : ℕ → m → ℝ)
    (t_goal : ℝ) (t_x t_u : ℕ → ℝ) : Prop :=
  0 ≤ t_goal ∧
  (∀ k : n, |x_goal k - x_p N k| ≤ t_goal) ∧
  (∀ j < N, 0 ≤ t_x j ∧ ∀ k : n, |x_p j k| ≤ t_x j) ∧
  (∀ j < N, 0 ≤ t_u j ∧ ∀ k : m, |u_p j k| ≤ t_u j)

/-- Exact equivalence between the nonlinear `\ell_\infty` cost bound `upperPlanCost ≤ γ` and
existence of linear epigraph variables `(t_goal, t_x, t_u)` satisfying
`IsInfNormEpigraphFeasible`. -/
theorem exists_infNormEpigraph_le_iff_upperPlanCost_le {x_goal : n → ℝ}
    {α_x α_u : ℝ} (hαx : 0 ≤ α_x) (hαu : 0 ≤ α_u) (N : ℕ)
    (x_p : ℕ → n → ℝ) (u_p : ℕ → m → ℝ) (γ : ℝ) :
    (∃ (t_goal : ℝ) (t_x t_u : ℕ → ℝ),
      IsInfNormEpigraphFeasible x_goal N x_p u_p t_goal t_x t_u ∧
      t_goal + ∑ j ∈ Finset.range N, (α_x * t_x j + α_u * t_u j) ≤ γ) ↔
    upperPlanCost x_goal α_x α_u N x_p u_p ≤ γ := by
  constructor
  · rintro ⟨t_goal, t_x, t_u, ⟨htg0, htg, htx, htu⟩, hbound⟩
    have hnorm_goal : ‖x_goal - x_p N‖ ≤ t_goal := by
      rw [pi_norm_le_iff_of_nonneg htg0]
      intro k
      simpa [Real.norm_eq_abs] using htg k
    have hsum_le :
        ∑ j ∈ Finset.range N, (α_x * ‖x_p j‖ + α_u * ‖u_p j‖) ≤
          ∑ j ∈ Finset.range N, (α_x * t_x j + α_u * t_u j) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjN : j < N := Finset.mem_range.mp hj
      have hxj : ‖x_p j‖ ≤ t_x j := by
        rw [pi_norm_le_iff_of_nonneg (htx j hjN).1]
        intro k
        simpa [Real.norm_eq_abs] using (htx j hjN).2 k
      have huj : ‖u_p j‖ ≤ t_u j := by
        rw [pi_norm_le_iff_of_nonneg (htu j hjN).1]
        intro k
        simpa [Real.norm_eq_abs] using (htu j hjN).2 k
      exact add_le_add (mul_le_mul_of_nonneg_left hxj hαx) (mul_le_mul_of_nonneg_left huj hαu)
    rw [upperPlanCost_def]
    linarith
  · intro hcost
    rw [upperPlanCost_def] at hcost
    refine ⟨‖x_goal - x_p N‖, fun j ↦ ‖x_p j‖, fun j ↦ ‖u_p j‖, ?_, hcost⟩
    refine ⟨norm_nonneg _, fun k ↦ ?_, fun j _ ↦ ⟨norm_nonneg _, fun k ↦ ?_⟩,
      fun j _ ↦ ⟨norm_nonneg _, fun k ↦ ?_⟩⟩
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (x_goal - x_p N) k
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (x_p j) k
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (u_p j) k

end InfNormEpigraph

end Papers.arxiv_2203_14269
