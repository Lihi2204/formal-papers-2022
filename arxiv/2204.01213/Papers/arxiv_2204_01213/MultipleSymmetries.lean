module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Hagemeyer, "Learning Linear
   Symmetries in Data Using Moment Matching", arXiv:2204.01213 (v1),
   https://arxiv.org/abs/2204.01213. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2204_01213.SpectralSymmetry

import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distributions with Multiple Non-Trivial Symmetries

This module formalizes Section 4.3 (*Distributions with Multiple Non-trivial Symmetries*) of
Colin Hagemeyer, *Learning Linear Symmetries in Data Using Moment Matching* (`arXiv:2204.01213v1`),
proving under standard Lean axioms:

- **Definitions (Section 4.3)** (`positiveCone`, `IsUnfixedIdx`, `stabilizerSet`,
  `IsDownwardUnfixedSeq`, `signFlipIsometry`, `downwardGenerator`): Positive orthant cones
  `X_V^+`, unfixed eigenbasis indices, pointwise stabilizers of eigenbasis subsets, greedy
  downward sequences of unfixed indices, and diagonal sign-flip isometric equivalences.
- **Lemma 1** (`downward_orbit_eq_of_downwardSeq`, `lemma_downward_orbit_and_symmetry`,
  `downward_mem_full_symmetryGroup`): Orbit characterization
  `⋃ g ∈ G, g '' positiveCone F = {x | ∀ v ∈ F, ⟪v, x⟫ ≠ 0}`, the group-averaging measure
  identity `∑ g : G, ((μ.restrict (positiveCone F)).map g) Z = Nat.card (stabilizerSet G F) * μ Z`,
  and the downward symmetry lifting criterion for linear maps preserving
  `μ.restrict (positiveCone F)` and commuting with `G`.
- **Proposition 8** (`prop_downward_generating_set`): For a maximal greedy downward sequence of
  unfixed indices of length `n` with `Fintype.card G = 2 ^ n`, the diagonal sign-flip operators
  `downwardGenerator G b idx j` belong to `G \ {1}`, negate `b (idx j)` while fixing `b (idx k)`
  for `k ≠ j`, generate `G`, and induce an isomorphism `G ≃* Multiplicative (Fin n → ZMod 2)`.
-/

public section

open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace BigOperators

namespace Papers.arxiv_2204_01213

section MultipleSymmetriesDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma basis_ne_neg {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (i : Fin d) :
    b i ≠ -b i := by
  intro h
  have h2 : (2 : ℝ) • b i = 0 := by rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel _
  exact b.orthonormal.ne_zero i ((smul_eq_zero.mp h2).resolve_left (by norm_num))

/-- **Positive cone `X_V^+`** (`arXiv:2204.01213v1`, Section 4.3, line 470): The open polyhedral
cone `{x : E | ∀ v ∈ V, 0 < ⟪v, x⟫}` where every vector `v ∈ V` has strictly positive inner
product with `x`. -/
def positiveCone (V : Set E) : Set E :=
  {x : E | ∀ v ∈ V, 0 < ⟪v, x⟫}

@[simp]
theorem mem_positiveCone_iff (V : Set E) (x : E) :
    x ∈ positiveCone V ↔ ∀ v ∈ V, 0 < ⟪v, x⟫ :=
  Iff.rfl

theorem isOpen_positiveCone {V : Set E} (hV : V.Finite) : IsOpen (positiveCone V) := by
  have heq : positiveCone V = ⋂ v ∈ V, {x : E | 0 < ⟪v, x⟫} := by ext x; simp
  rw [heq]
  exact hV.isOpen_biInter fun v _ =>
    isOpen_lt continuous_const (continuous_const.inner continuous_id)

theorem measurableSet_positiveCone [MeasurableSpace E] [BorelSpace E] {V : Set E}
    (hV : V.Finite) : MeasurableSet (positiveCone V) :=
  (isOpen_positiveCone hV).measurableSet

/-- **Unfixed eigenbasis index** (`arXiv:2204.01213v1`, Section 4.3, line 461): An index
`i : Fin d` of an orthonormal basis `b` is *unfixed* for a subgroup `G ≤ (E ≃ₗᵢ[ℝ] E)` if some
`g ∈ G` negates `b i`. -/
def IsUnfixedIdx {d : ℕ} (G : Subgroup (E ≃ₗᵢ[ℝ] E))
    (b : OrthonormalBasis (Fin d) ℝ E) (i : Fin d) : Prop :=
  ∃ g ∈ G, g (b i) = -b i

@[simp]
theorem isUnfixedIdx_iff {d : ℕ} (G : Subgroup (E ≃ₗᵢ[ℝ] E))
    (b : OrthonormalBasis (Fin d) ℝ E) (i : Fin d) :
    IsUnfixedIdx G b i ↔ ∃ g ∈ G, g (b i) = -b i :=
  Iff.rfl

/-- Connection between `IsUnfixedIdx` and `IsUnfixedVector` on the eigenbasis of the centered
covariance operator `centeredCovarianceOperator μ`. -/
theorem isUnfixedIdx_iff_isUnfixedVector [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (G : Subgroup (E ≃ₗᵢ[ℝ] E)) (i : Fin (Module.finrank ℝ E)) :
    let b := (centeredCovarianceOperator_isSymmetric μ).eigenvectorBasis rfl
    let instMA : MulAction G E :=
      { smul := fun g x => g.1 x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    @IsUnfixedVector E _ _ _ _ _ μ G _ instMA (b i) ↔ IsUnfixedIdx G b i := by
  dsimp only
  let instMA : MulAction G E :=
    { smul := fun g x => g.1 x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have hiff := @isUnfixedVector_eigenvectorBasis_iff E _ _ _ _ _ μ G _ instMA i
  dsimp only at hiff
  rw [hiff, isUnfixedIdx_iff]
  exact ⟨fun ⟨⟨g, hg⟩, hneg⟩ => ⟨g, hg, hneg⟩, fun ⟨g, hg, hneg⟩ => ⟨⟨g, hg⟩, hneg⟩⟩

/-- **Pointwise stabilizer subgroup** (`arXiv:2204.01213v1`, Section 4.3, line 467): The subgroup
`stabilizerSet G F ≤ G` consisting of all `g ∈ G` that fix every `v ∈ F`. -/
def stabilizerSet (G : Subgroup (E ≃ₗᵢ[ℝ] E)) (F : Set E) : Subgroup (E ≃ₗᵢ[ℝ] E) where
  carrier := {g ∈ G | ∀ v ∈ F, g v = v}
  mul_mem' {a b} ha hb :=
    ⟨G.mul_mem ha.1 hb.1, fun v hv => by
      simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, hb.2 v hv, ha.2 v hv]⟩
  one_mem' := ⟨G.one_mem, fun _ _ => rfl⟩
  inv_mem' {a} ha :=
    ⟨G.inv_mem ha.1, fun v hv => by simpa using (congrArg a.symm (ha.2 v hv)).symm⟩

@[simp]
theorem mem_stabilizerSet_iff (G : Subgroup (E ≃ₗᵢ[ℝ] E)) (F : Set E) (g : E ≃ₗᵢ[ℝ] E) :
    g ∈ stabilizerSet G F ↔ g ∈ G ∧ ∀ v ∈ F, g v = v :=
  Iff.rfl

theorem stabilizerSet_le (G : Subgroup (E ≃ₗᵢ[ℝ] E)) (F : Set E) :
    stabilizerSet G F ≤ G :=
  fun _ hg => hg.1

/-- **Greedy downward sequence of unfixed indices** (`arXiv:2204.01213v1`, Section 4.3,
line 470): A sequence `idx : Fin n → Fin d` is *downward-unfixed* for `(G, b)` if for each step
`k : Fin n`, there exists `h ∈ G` fixing `b (idx j)` for all `j < k` and negating `b (idx k)`. -/
def IsDownwardUnfixedSeq {d n : ℕ} (G : Subgroup (E ≃ₗᵢ[ℝ] E))
    (b : OrthonormalBasis (Fin d) ℝ E) (idx : Fin n → Fin d) : Prop :=
  ∀ k : Fin n, ∃ h ∈ G,
    (∀ j : Fin n, j < k → h (b (idx j)) = b (idx j)) ∧ h (b (idx k)) = -b (idx k)

@[simp]
theorem isDownwardUnfixedSeq_iff {d n : ℕ} (G : Subgroup (E ≃ₗᵢ[ℝ] E))
    (b : OrthonormalBasis (Fin d) ℝ E) (idx : Fin n → Fin d) :
    IsDownwardUnfixedSeq G b idx ↔
      ∀ k : Fin n, ∃ h ∈ G,
        (∀ j : Fin n, j < k → h (b (idx j)) = b (idx j)) ∧ h (b (idx k)) = -b (idx k) :=
  Iff.rfl

/-- Any downward-unfixed sequence of basis indices is injective. -/
theorem IsDownwardUnfixedSeq.injective {d n : ℕ} {G : Subgroup (E ≃ₗᵢ[ℝ] E)}
    {b : OrthonormalBasis (Fin d) ℝ E} {idx : Fin n → Fin d}
    (hseq : IsDownwardUnfixedSeq G b idx) :
    Function.Injective idx := by
  intro j k hjk
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨h, _, hfix, hneg⟩ := hseq k
    have h1 : h (b (idx j)) = b (idx j) := hfix j hlt
    rw [hjk, hneg] at h1
    exact basis_ne_neg b (idx k) h1.symm
  · obtain ⟨h, _, hfix, hneg⟩ := hseq j
    have h1 : h (b (idx k)) = b (idx k) := hfix k hgt
    rw [← hjk, hneg] at h1
    exact basis_ne_neg b (idx j) h1.symm

private noncomputable def signFlipLin {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (U : Set (Fin d)) [DecidablePred (· ∈ U)] : E →ₗ[ℝ] E :=
  b.toBasis.constr ℝ (fun i => (if i ∈ U then (-1 : ℝ) else 1) • b i)

private lemma signFlipLin_apply_basis {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (U : Set (Fin d)) [DecidablePred (· ∈ U)] (i : Fin d) :
    signFlipLin b U (b i) = if i ∈ U then -b i else b i := by
  dsimp only [signFlipLin]
  rw [← congrFun b.coe_toBasis i, b.toBasis.constr_basis ℝ]
  split_ifs <;> simp

private lemma signFlipLin_involutive {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (U : Set (Fin d)) [DecidablePred (· ∈ U)] (x : E) :
    signFlipLin b U (signFlipLin b U x) = x := by
  have hlin : (signFlipLin b U).comp (signFlipLin b U) = LinearMap.id := by
    apply b.toBasis.ext; intro i
    rw [congrFun b.coe_toBasis i, LinearMap.comp_apply, LinearMap.id_apply, signFlipLin_apply_basis]
    split_ifs with hi <;> simp [signFlipLin_apply_basis, hi]
  exact LinearMap.congr_fun hlin x

private lemma signFlipLin_symm_inner {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (U : Set (Fin d)) [DecidablePred (· ∈ U)] (x y : E) :
    ⟪signFlipLin b U x, y⟫ = ⟪x, signFlipLin b U y⟫ := by
  rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; rw [real_inner_comm]
  · rw [signFlipLin_apply_basis, signFlipLin_apply_basis]
    split_ifs <;> simp [b.orthonormal.2 (Ne.symm hij)]

private lemma signFlipLin_inner {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (U : Set (Fin d)) [DecidablePred (· ∈ U)] (x y : E) :
    ⟪signFlipLin b U x, signFlipLin b U y⟫ = ⟪x, y⟫ := by
  rw [signFlipLin_symm_inner, signFlipLin_involutive]

/-- **Diagonal sign-flip linear isometric equivalence** (`arXiv:2204.01213v1`, Section 4.3,
line 489): Given an orthonormal basis `b` of `E` and an index subset `U : Set (Fin d)`, the
orthogonal involutive linear isometry sending `b i ↦ -b i` for `i ∈ U` and `b i ↦ b i` for
`i ∉ U`. -/
noncomputable def signFlipIsometry {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (U : Set (Fin d)) [DecidablePred (· ∈ U)] : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv :=
    { toFun := signFlipLin b U
      invFun := signFlipLin b U
      left_inv := signFlipLin_involutive b U
      right_inv := signFlipLin_involutive b U
      map_add' := (signFlipLin b U).map_add
      map_smul' := (signFlipLin b U).map_smul }
  norm_map' x := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    exact congrArg Real.sqrt (signFlipLin_inner b U x x)

@[simp]
theorem signFlipIsometry_apply_basis {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (U : Set (Fin d)) [DecidablePred (· ∈ U)] (i : Fin d) :
    signFlipIsometry b U (b i) = if i ∈ U then -b i else b i :=
  signFlipLin_apply_basis b U i

@[simp]
theorem signFlipIsometry_symm {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (U : Set (Fin d)) [DecidablePred (· ∈ U)] :
    (signFlipIsometry b U).symm = signFlipIsometry b U := by
  ext x; rfl

theorem signFlipIsometry_sq {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (U : Set (Fin d)) [DecidablePred (· ∈ U)] :
    signFlipIsometry b U ^ 2 = 1 := by
  ext x; rw [sq]; exact signFlipLin_involutive b U x

/-- **Downward generator `g_j`** (`arXiv:2204.01213v1`, Section 4.3, Proposition 8, line 489):
For a greedy downward sequence `idx : Fin n → Fin d`, `downwardGenerator G b idx j` negates
every eigenbasis vector `b i` that is unfixed in both `G` and `stabilizerSet G {b (idx k) | k ≠ j}`,
and fixes all other eigenbasis vectors. -/
noncomputable def downwardGenerator {d n : ℕ} (G : Subgroup (E ≃ₗᵢ[ℝ] E))
    (b : OrthonormalBasis (Fin d) ℝ E) (idx : Fin n → Fin d) (j : Fin n) : E ≃ₗᵢ[ℝ] E :=
  let F_minus_j : Set E := {v : E | ∃ k : Fin n, k ≠ j ∧ v = b (idx k)}
  let U_j : Set (Fin d) :=
    {i : Fin d | IsUnfixedIdx G b i ∧ IsUnfixedIdx (stabilizerSet G F_minus_j) b i}
  have : DecidablePred (· ∈ U_j) := Classical.decPred _
  signFlipIsometry b U_j

theorem downwardGenerator_apply_basis {d n : ℕ} (G : Subgroup (E ≃ₗᵢ[ℝ] E))
    (b : OrthonormalBasis (Fin d) ℝ E) (idx : Fin n → Fin d) (j : Fin n) (i : Fin d) :
    let F_minus_j : Set E := {v : E | ∃ k : Fin n, k ≠ j ∧ v = b (idx k)}
    downwardGenerator G b idx j (b i) =
      by
        classical
        exact if IsUnfixedIdx G b i ∧ IsUnfixedIdx (stabilizerSet G F_minus_j) b i then
          -b i
        else
          b i := by
  classical
  dsimp only [downwardGenerator]
  rw [signFlipIsometry_apply_basis]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

end MultipleSymmetriesDefs

section Lemma1Downward

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma diag_isometry_symm_basis {d : ℕ} {b : OrthonormalBasis (Fin d) ℝ E}
    {g : E ≃ₗᵢ[ℝ] E} (hg : ∀ i : Fin d, g (b i) = b i ∨ g (b i) = -b i) (i : Fin d) :
    g.symm (b i) = g (b i) := by
  rcases hg i with hpos | hneg
  · rw [hpos]; nth_rw 1 [← hpos]; exact g.symm_apply_apply (b i)
  · have h1 : g.symm (g (b i)) = g.symm (-b i) := congrArg g.symm hneg
    rw [g.symm_apply_apply, map_neg] at h1
    calc
      g.symm (b i) = -(-g.symm (b i)) := (neg_neg _).symm
      _ = -(b i) := by rw [← h1]
      _ = g (b i) := hneg.symm

private lemma diag_isometry_inner_basis {d : ℕ} {b : OrthonormalBasis (Fin d) ℝ E}
    {g : E ≃ₗᵢ[ℝ] E} (hg : ∀ i : Fin d, g (b i) = b i ∨ g (b i) = -b i) (i : Fin d) (x : E) :
    ⟪b i, g x⟫ = ⟪g (b i), x⟫ := by
  calc
    ⟪b i, g x⟫ = ⟪g.symm (b i), g.symm (g x)⟫ := (g.symm.inner_map_map (b i) (g x)).symm
    _ = ⟪g (b i), x⟫ := by rw [diag_isometry_symm_basis hg i, g.symm_apply_apply]

/-- **Lemma 1 (orbit covering for downward sequences)** (`arXiv:2204.01213v1`, Section 4.3,
line 476): At any stage `k` of the greedy downward algorithm with sequence `idx : Fin k → Fin d`,
the `G`-translates of the positive cone `positiveCone F` cover the complement of the coordinate
hyperplanes `{x : E | ∀ v ∈ F, ⟪v, x⟫ ≠ 0}`. -/
theorem downward_orbit_eq_of_downwardSeq {d k : ℕ} {G : Subgroup (E ≃ₗᵢ[ℝ] E)}
    {b : OrthonormalBasis (Fin d) ℝ E}
    (hG_diag : ∀ g ∈ G, ∀ i : Fin d, g (b i) = b i ∨ g (b i) = -b i)
    {idx : Fin k → Fin d} (hseq : IsDownwardUnfixedSeq G b idx) :
    let F : Set E := Set.range (fun m : Fin k => b (idx m))
    (⋃ g ∈ G, (g : E ≃ₗᵢ[ℝ] E) '' positiveCone F) = {x : E | ∀ v ∈ F, ⟪v, x⟫ ≠ 0} := by
  intro F; ext x
  simp only [Set.mem_iUnion, Set.mem_image, mem_positiveCone_iff, Set.mem_ofPred_eq, F,
    Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · rintro ⟨g, hg, y, hy, rfl⟩ m
    rw [diag_isometry_inner_basis (hG_diag g hg) (idx m) y]
    rcases hG_diag g hg (idx m) with hpos | hneg
    · rw [hpos]; exact (hy m).ne'
    · rw [hneg, inner_neg_left]; exact neg_ne_zero.mpr (hy m).ne'
  · intro hx
    suffices hstep : ∀ (r : ℕ) (hr : r ≤ k),
        ∃ g ∈ G, ∀ (m : Fin k), m.val < r → 0 < ⟪b (idx m), g x⟫ by
      obtain ⟨g, hg, hgpos⟩ := hstep k le_rfl
      exact ⟨g.symm, G.inv_mem hg, g x, fun m => hgpos m m.isLt, g.symm_apply_apply x⟩
    intro r
    induction r with
    | zero => exact fun _ => ⟨1, G.one_mem, fun _ hm => (Nat.not_lt_zero _ hm).elim⟩
    | succ r ih =>
      intro hr
      obtain ⟨g, hg, hg_prev⟩ := ih (Nat.le_of_succ_le hr)
      let m₀ : Fin k := ⟨r, hr⟩
      have hm₀_ne : ⟪b (idx m₀), g x⟫ ≠ 0 := by
        rw [diag_isometry_inner_basis (hG_diag g hg) (idx m₀) x]
        rcases hG_diag g hg (idx m₀) with hpos | hneg
        · rw [hpos]; exact hx m₀
        · rw [hneg, inner_neg_left]; exact neg_ne_zero.mpr (hx m₀)
      rcases lt_or_gt_of_ne hm₀_ne with hlt | hgt
      · obtain ⟨h, hh, hh_fix, hh_neg⟩ := hseq m₀
        refine ⟨h * g, G.mul_mem hh hg, fun m hm => ?_⟩
        change 0 < ⟪b (idx m), h (g x)⟫
        rw [diag_isometry_inner_basis (hG_diag h hh) (idx m) (g x)]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm_lt | hm_eq
        · rw [hh_fix m hm_lt]; exact hg_prev m hm_lt
        · have hm_fin : m = m₀ := Fin.ext hm_eq
          subst hm_fin; rw [hh_neg, inner_neg_left]; linarith
      · refine ⟨g, hg, fun m hm => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm_lt | hm_eq
        · exact hg_prev m hm_lt
        · have hm_fin : m = m₀ := Fin.ext hm_eq
          subst hm_fin; exact hgt

private lemma mem_stabilizerSet_iff_disjoint_cone {d : ℕ} {G : Subgroup (E ≃ₗᵢ[ℝ] E)}
    {b : OrthonormalBasis (Fin d) ℝ E}
    (hG_diag : ∀ g ∈ G, ∀ i : Fin d, g (b i) = b i ∨ g (b i) = -b i)
    {F : Set E} (hF : F ⊆ Set.range b) {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ G) :
    (g ∈ stabilizerSet G F → g '' positiveCone F = positiveCone F) ∧
      (g ∉ stabilizerSet G F → Disjoint (g '' positiveCone F) (positiveCone F)) := by
  constructor
  · intro hstab; ext y; simp only [Set.mem_image, mem_positiveCone_iff]
    refine ⟨fun ⟨x, hx, hxy⟩ v hv => ?_, fun hy => ⟨g.symm y, fun v hv => ?_, g.apply_symm_apply y⟩⟩
    · rw [← hxy, ← hstab.2 v hv, g.inner_map_map]; exact hx v hv
    · rw [← g.inner_map_map v (g.symm y), hstab.2 v hv, g.apply_symm_apply]; exact hy v hv
  · intro hnot; rw [Set.disjoint_left]; rintro y ⟨x, hx, rfl⟩ hy
    have hnot_all : ¬ ∀ v ∈ F, g v = v := fun hall => hnot ⟨hg, hall⟩
    push Not at hnot_all
    obtain ⟨v, hvF, hgv_ne⟩ := hnot_all
    obtain ⟨i, rfl⟩ := hF hvF
    have h3 : ⟪b i, g x⟫ = -⟪b i, x⟫ := by
      rw [diag_isometry_inner_basis (hG_diag g hg) i x,
        (hG_diag g hg i).resolve_left hgv_ne, inner_neg_left]
    linarith [hx (b i) hvF, hy (b i) hvF]

private lemma orbit_pointwise_fiber_card {d : ℕ} {G : Subgroup (E ≃ₗᵢ[ℝ] E)}
    {b : OrthonormalBasis (Fin d) ℝ E}
    (hG_diag : ∀ g ∈ G, ∀ i : Fin d, g (b i) = b i ∨ g (b i) = -b i)
    {F : Set E} (hF : F ⊆ Set.range b)
    (horbit : (⋃ g ∈ G, (g : E ≃ₗᵢ[ℝ] E) '' positiveCone F) = {x : E | ∀ v ∈ F, ⟪v, x⟫ ≠ 0})
    {x : E} (hx : ∀ v ∈ F, ⟪v, x⟫ ≠ 0) :
    Nat.card {g : G | x ∈ (g : E ≃ₗᵢ[ℝ] E) '' positiveCone F} =
      Nat.card (stabilizerSet G F) := by
  have hx_orbit : x ∈ ⋃ g ∈ G, (g : E ≃ₗᵢ[ℝ] E) '' positiveCone F := horbit.symm ▸ hx
  simp only [Set.mem_iUnion] at hx_orbit
  obtain ⟨g₀, hg₀, hxg₀⟩ := hx_orbit
  let g₀' : G := ⟨g₀, hg₀⟩
  refine Nat.card_congr (Equiv.ofBijective
    (fun (g : {g : G | x ∈ (g : E ≃ₗᵢ[ℝ] E) '' positiveCone F}) =>
      (⟨(g₀'⁻¹ * g.1 : G).1, ?_⟩ : stabilizerSet G F)) ?_)
  · by_contra hnot_stab
    have hdisj := (mem_stabilizerSet_iff_disjoint_cone hG_diag hF (g₀'⁻¹ * g.1).2).2 hnot_stab
    obtain ⟨u, hu, hux⟩ := hxg₀
    obtain ⟨w, hw, hwx⟩ := g.2
    have huw : g₀.symm ((g.1 : E ≃ₗᵢ[ℝ] E) w) = u :=
      g₀.injective (by rw [g₀.apply_symm_apply, hux]; exact hwx)
    exact Set.disjoint_left.mp hdisj ⟨w, hw, huw⟩ hu
  · refine ⟨fun g₁ g₂ h => ?_, fun h => ⟨⟨g₀' * ⟨h.1, h.2.1⟩, ?_⟩, by ext; simp⟩⟩
    · dsimp only at h
      exact Subtype.ext (mul_left_cancel
        (Subtype.ext (congrArg (fun z : stabilizerSet G F => (z : E ≃ₗᵢ[ℝ] E)) h)))
    · have hcone := (mem_stabilizerSet_iff_disjoint_cone hG_diag hF h.2.1).1 h.2
      obtain ⟨u, hu, hux⟩ := hxg₀
      obtain ⟨w, hw, hwu⟩ := (hcone.symm ▸ hu : u ∈ (h.1 : E ≃ₗᵢ[ℝ] E) '' positiveCone F)
      exact ⟨w, hw, by change g₀ (h.1 w) = x; rw [hwu, hux]⟩

private lemma lintegral_finset_sum_simple {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {ι : Type*} (S : Finset ι) (f : ι → α → ENNReal) (hf : ∀ i ∈ S, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ S, f i x ∂ν) = ∑ i ∈ S, ∫⁻ x, f i x ∂ν := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hsum_eq : (fun x => ∑ i ∈ insert a S, f i x) = fun x => f a x + ∑ i ∈ S, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum_eq, lintegral_add_left (hf a (Finset.mem_insert_self a S)),
      Finset.sum_insert ha, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- **Lemma 1** (`arXiv:2204.01213v1`, Section 4.3, lines 474–484):
Let `G ≤ (E ≃ₗᵢ[ℝ] E)` be a finite subgroup of orthogonal linear symmetries of `(E, μ)` acting
diagonally in the orthonormal eigenbasis `b : OrthonormalBasis (Fin d) ℝ E`, and let
`F ⊆ Set.range b` satisfy the orbit covering condition
`⋃ g ∈ G, g '' positiveCone F = {x | ∀ v ∈ F, ⟪v, x⟫ ≠ 0}` and the null-hyperplane condition
`∀ v ∈ F, μ {x | ⟪v, x⟫ = 0} = 0`. Then:
1. (**Group-averaging identity, Eq. 481**) For every measurable set `Z : Set E`,
   `∑ g : G, ((μ.restrict (positiveCone F)).map g) Z = Nat.card (stabilizerSet G F) * μ Z`.
2. (**Downward symmetry criterion**) Every linear map `h : E →ₗ[ℝ] E` preserving
   `μ.restrict (positiveCone F)` and commuting with every `g ∈ G` is a linear symmetry of `μ`
   (`IsLinearSymmetry μ h`). -/
theorem lemma_downward_orbit_and_symmetry [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {d : ℕ}
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} [Fintype G]
    {b : OrthonormalBasis (Fin d) ℝ E}
    (hG_sym : ∀ g ∈ G, IsLinearSymmetry μ g.toLinearEquiv.toLinearMap)
    (hG_diag : ∀ g ∈ G, ∀ i : Fin d, g (b i) = b i ∨ g (b i) = -b i)
    {F : Set E} (hF : F ⊆ Set.range b)
    (horbit : (⋃ g ∈ G, (g : E ≃ₗᵢ[ℝ] E) '' positiveCone F) = {x : E | ∀ v ∈ F, ⟪v, x⟫ ≠ 0})
    (hnull : ∀ v ∈ F, μ {x : E | ⟪v, x⟫ = 0} = 0) :
    (∀ Z : Set E, MeasurableSet Z →
      ∑ g : G, ((μ.restrict (positiveCone F)).map (g : E ≃ₗᵢ[ℝ] E)) Z =
        (Nat.card (stabilizerSet G F) : ENNReal) * μ Z) ∧
    (∀ h : E →ₗ[ℝ] E,
      MeasurePreserving h (μ.restrict (positiveCone F)) (μ.restrict (positiveCone F)) →
      (∀ g ∈ G, h.comp g.toLinearEquiv.toLinearMap = g.toLinearEquiv.toLinearMap.comp h) →
      IsLinearSymmetry μ h) := by
  classical
  have hF_fin : F.Finite := (Set.finite_range b).subset hF
  have hcone_meas : MeasurableSet (positiveCone F) := measurableSet_positiveCone hF_fin
  have hsum : ∀ Z : Set E, MeasurableSet Z →
      ∑ g : G, ((μ.restrict (positiveCone F)).map (g : E ≃ₗᵢ[ℝ] E)) Z =
        (Nat.card (stabilizerSet G F) : ENNReal) * μ Z := by
    intro Z hZ
    let S_good : Set E := {x : E | ∀ v ∈ F, ⟪v, x⟫ ≠ 0}
    have hS_good_meas : MeasurableSet S_good := by
      rw [show S_good = ⋂ v ∈ F, {x : E | ⟪v, x⟫ ≠ 0} by ext x; simp [S_good]]
      exact MeasurableSet.biInter hF_fin.countable fun v _ =>
        (isOpen_ne_fun (continuous_const.inner continuous_id) continuous_const).measurableSet
    let A : G → Set E := fun g => Z ∩ ((g : E ≃ₗᵢ[ℝ] E) '' positiveCone F)
    have hA_meas : ∀ g : G, MeasurableSet (A g) := by
      intro g
      have himg : ((g : E ≃ₗᵢ[ℝ] E) '' positiveCone F) =
          (g : E ≃ₗᵢ[ℝ] E).symm ⁻¹' positiveCone F := by
        ext x; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy,
          fun hx => ⟨(g : E ≃ₗᵢ[ℝ] E).symm x, hx, (g : E ≃ₗᵢ[ℝ] E).apply_symm_apply x⟩⟩
      rw [show A g = Z ∩ ((g : E ≃ₗᵢ[ℝ] E).symm ⁻¹' positiveCone F) by simp [A, himg]]
      exact hZ.inter ((g : E ≃ₗᵢ[ℝ] E).symm.continuous.measurable hcone_meas)
    have hterm : ∀ g : G, ((μ.restrict (positiveCone F)).map (g : E ≃ₗᵢ[ℝ] E)) Z = μ (A g) := by
      intro g
      have hg_meas : Measurable (g : E ≃ₗᵢ[ℝ] E) := (g : E ≃ₗᵢ[ℝ] E).continuous.measurable
      rw [Measure.map_apply hg_meas hZ, Measure.restrict_apply (hg_meas hZ)]
      have hset : ((g : E ≃ₗᵢ[ℝ] E) ⁻¹' Z) ∩ positiveCone F = (g : E ≃ₗᵢ[ℝ] E) ⁻¹' A g := by
        ext x; simp [A, (g : E ≃ₗᵢ[ℝ] E).injective.mem_set_image]
      rw [hset]
      exact ((isLinearSymmetry_iff μ _).mp (hG_sym g g.2)).measure_preimage
        (hA_meas g).nullMeasurableSet
    have hptwise : ∀ x : E,
        (∑ g : G, (A g).indicator (1 : E → ENNReal) x) =
          (Z ∩ S_good).indicator (fun _ => (Nat.card (stabilizerSet G F) : ENNReal)) x := by
      intro x
      by_cases hxZ : x ∈ Z
      · by_cases hxS : x ∈ S_good
        · have hxZS : x ∈ Z ∩ S_good := ⟨hxZ, hxS⟩
          rw [Set.indicator_of_mem hxZS]
          have hsum_card :
              (∑ g : G, (A g).indicator (1 : E → ENNReal) x) =
                ((Finset.univ.filter (fun g : G =>
                  x ∈ (g : E ≃ₗᵢ[ℝ] E) '' positiveCone F)).card : ENNReal) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            by_cases hg : x ∈ (g : E ≃ₗᵢ[ℝ] E) '' positiveCone F
            · have hxAg : x ∈ A g := ⟨hxZ, hg⟩
              rw [ite_eq_left_iff.mpr (fun h => absurd hg h), Set.indicator_of_mem hxAg,
                Pi.one_apply, Nat.cast_one]
            · have hxAg : x ∉ A g := fun h => hg h.2
              rw [ite_eq_right_iff.mpr (fun h => absurd h hg), Set.indicator_of_notMem hxAg,
                Nat.cast_zero]
          have hfilter_card :
              (Finset.univ.filter (fun g : G => x ∈ (g : E ≃ₗᵢ[ℝ] E) '' positiveCone F)).card =
                Nat.card {g : G | x ∈ (g : E ≃ₗᵢ[ℝ] E) '' positiveCone F} := by
            rw [Nat.card_eq_fintype_card]
            exact (Fintype.card_ofFinset
              (Finset.univ.filter (fun g : G => x ∈ (g : E ≃ₗᵢ[ℝ] E) '' positiveCone F))
              (fun g => by simp)).symm
          rw [hsum_card, hfilter_card, orbit_pointwise_fiber_card hG_diag hF horbit hxS]
        · have hxZS : x ∉ Z ∩ S_good := fun h => hxS h.2
          rw [Set.indicator_of_notMem hxZS]
          refine Finset.sum_eq_zero fun g _ => ?_
          have hxAg : x ∉ A g := by
            rintro ⟨_, hg⟩; apply hxS; dsimp only [S_good]; rw [← horbit]
            exact Set.mem_biUnion g.2 hg
          exact Set.indicator_of_notMem hxAg _
      · have hxZS : x ∉ Z ∩ S_good := fun h => hxZ h.1
        rw [Set.indicator_of_notMem hxZS]
        refine Finset.sum_eq_zero fun g _ => ?_
        have hxAg : x ∉ A g := fun h => hxZ h.1
        exact Set.indicator_of_notMem hxAg _
    have hμZS : μ (Z ∩ S_good) = μ Z := by
      have hdiff_sub : Z \ S_good ⊆ ⋃ v ∈ F, {x : E | ⟪v, x⟫ = 0} := by
        intro x ⟨_, hxS⟩
        simp only [S_good, Set.mem_ofPred_eq, not_forall, Classical.not_not] at hxS
        obtain ⟨v, hvF, hv0⟩ := hxS
        exact Set.mem_biUnion hvF hv0
      rw [← Set.sdiff_sdiff_right_self]
      exact measure_sdiff_null (measure_mono_null hdiff_sub
        ((measure_biUnion_null_iff hF_fin.countable).mpr hnull))
    calc
      ∑ g : G, ((μ.restrict (positiveCone F)).map (g : E ≃ₗᵢ[ℝ] E)) Z
          = ∑ g : G, μ (A g) := Finset.sum_congr rfl fun g _ => hterm g
      _ = ∑ g : G, ∫⁻ x, (A g).indicator (1 : E → ENNReal) x ∂μ :=
          Finset.sum_congr rfl fun g _ => (lintegral_indicator_one (hA_meas g)).symm
      _ = ∫⁻ x, ∑ g : G, (A g).indicator (1 : E → ENNReal) x ∂μ :=
          (lintegral_finset_sum_simple μ Finset.univ _ fun g _ =>
            measurable_const.indicator (hA_meas g)).symm
      _ = ∫⁻ x, (Z ∩ S_good).indicator
            (fun _ => (Nat.card (stabilizerSet G F) : ENNReal)) x ∂μ :=
          lintegral_congr hptwise
      _ = (Nat.card (stabilizerSet G F) : ENNReal) * μ (Z ∩ S_good) :=
          lintegral_indicator_const (hZ.inter hS_good_meas) _
      _ = (Nat.card (stabilizerSet G F) : ENNReal) * μ Z := by rw [hμZS]
  refine ⟨hsum, fun h hh_cone hh_comm => ?_⟩
  rw [isLinearSymmetry_iff]
  have hh_meas : Measurable h := h.continuous_of_finiteDimensional.measurable
  refine ⟨hh_meas, Measure.ext fun Z hZ => ?_⟩
  rw [Measure.map_apply hh_meas hZ]
  let c : ENNReal := Nat.card (stabilizerSet G F)
  have hc_ne_zero : c ≠ 0 := by
    have hfin_stab : Finite (stabilizerSet G F) :=
      Finite.of_injective (Subgroup.inclusion (stabilizerSet_le G F))
        (Subgroup.inclusion_injective _)
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt
      (Nat.card_pos_iff.mpr ⟨⟨⟨1, (stabilizerSet G F).one_mem⟩⟩, hfin_stab⟩))
  have hterm_comm : ∀ g : G,
      ((μ.restrict (positiveCone F)).map (g : E ≃ₗᵢ[ℝ] E)) (h ⁻¹' Z) =
        ((μ.restrict (positiveCone F)).map (g : E ≃ₗᵢ[ℝ] E)) Z := by
    intro g
    have hg_meas : Measurable (g : E ≃ₗᵢ[ℝ] E) := (g : E ≃ₗᵢ[ℝ] E).continuous.measurable
    have hcomp_eq : (g : E ≃ₗᵢ[ℝ] E) ∘ h = h ∘ (g : E ≃ₗᵢ[ℝ] E) :=
      funext fun x => (LinearMap.congr_fun (hh_comm g g.2) x).symm
    calc
      ((μ.restrict (positiveCone F)).map (g : E ≃ₗᵢ[ℝ] E)) (h ⁻¹' Z)
          = (((μ.restrict (positiveCone F)).map (g : E ≃ₗᵢ[ℝ] E)).map h) Z :=
            (Measure.map_apply hh_meas hZ).symm
      _ = ((μ.restrict (positiveCone F)).map (h ∘ (g : E ≃ₗᵢ[ℝ] E))) Z := by
            rw [Measure.map_map hh_meas hg_meas]
      _ = ((μ.restrict (positiveCone F)).map ((g : E ≃ₗᵢ[ℝ] E) ∘ h)) Z := by rw [← hcomp_eq]
      _ = (((μ.restrict (positiveCone F)).map h).map (g : E ≃ₗᵢ[ℝ] E)) Z := by
            rw [← Measure.map_map hg_meas hh_meas]
      _ = ((μ.restrict (positiveCone F)).map (g : E ≃ₗᵢ[ℝ] E)) Z := by rw [hh_cone.map_eq]
  refine (ENNReal.mul_right_inj hc_ne_zero (ENNReal.natCast_ne_top _)).mp ?_
  calc
    c * μ (h ⁻¹' Z)
        = ∑ g : G, ((μ.restrict (positiveCone F)).map (g : E ≃ₗᵢ[ℝ] E)) (h ⁻¹' Z) :=
          (hsum (h ⁻¹' Z) (hh_meas hZ)).symm
    _ = ∑ g : G, ((μ.restrict (positiveCone F)).map (g : E ≃ₗᵢ[ℝ] E)) Z :=
          Finset.sum_congr rfl fun g _ => hterm_comm g
    _ = c * μ Z := hsum Z hZ

/-- **Corollary (full orthogonal symmetry group membership)** (`arXiv:2204.01213v1`, Section 4.3,
line 483): When `G` contains every orthogonal linear symmetry of `μ`, any orthogonal linear map
`h : E ≃ₗᵢ[ℝ] E` preserving `μ.restrict (positiveCone F)` and commuting with every `g ∈ G`
belongs to `G`. -/
theorem downward_mem_full_symmetryGroup [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {d : ℕ}
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} [Finite G]
    {b : OrthonormalBasis (Fin d) ℝ E}
    (hG_full : ∀ u : E ≃ₗᵢ[ℝ] E, IsLinearSymmetry μ u.toLinearEquiv.toLinearMap → u ∈ G)
    (hG_sym : ∀ g ∈ G, IsLinearSymmetry μ g.toLinearEquiv.toLinearMap)
    (hG_diag : ∀ g ∈ G, ∀ i : Fin d, g (b i) = b i ∨ g (b i) = -b i)
    {F : Set E} (hF : F ⊆ Set.range b)
    (horbit : (⋃ g ∈ G, (g : E ≃ₗᵢ[ℝ] E) '' positiveCone F) = {x : E | ∀ v ∈ F, ⟪v, x⟫ ≠ 0})
    (hnull : ∀ v ∈ F, μ {x : E | ⟪v, x⟫ = 0} = 0)
    (h : E ≃ₗᵢ[ℝ] E)
    (hh_cone : MeasurePreserving h (μ.restrict (positiveCone F)) (μ.restrict (positiveCone F)))
    (hh_comm : ∀ g ∈ G,
      h.toLinearEquiv.toLinearMap.comp g.toLinearEquiv.toLinearMap =
        g.toLinearEquiv.toLinearMap.comp h.toLinearEquiv.toLinearMap) :
    h ∈ G := by
  have : Fintype G := Fintype.ofFinite G
  exact hG_full h ((lemma_downward_orbit_and_symmetry hG_sym hG_diag hF horbit hnull).2
    h.toLinearEquiv.toLinearMap hh_cone hh_comm)

end Lemma1Downward

section Proposition8GeneratingSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def seqSignChar {d n : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (idx : Fin n → Fin d) (g : E ≃ₗᵢ[ℝ] E) (k : Fin n) : ZMod 2 := by
  classical
  exact if g (b (idx k)) = b (idx k) then 0 else 1

private lemma seqSignChar_mul {d n : ℕ} {G : Subgroup (E ≃ₗᵢ[ℝ] E)}
    {b : OrthonormalBasis (Fin d) ℝ E}
    (hG_diag : ∀ g ∈ G, ∀ i : Fin d, g (b i) = b i ∨ g (b i) = -b i)
    (idx : Fin n → Fin d) (g₁ g₂ : G) (k : Fin n) :
    seqSignChar b idx (g₁ * g₂ : G) k = seqSignChar b idx g₁ k + seqSignChar b idx g₂ k := by
  classical
  dsimp only [seqSignChar, Subgroup.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
  have hne := basis_ne_neg b (idx k)
  rcases hG_diag g₁ g₁.2 (idx k) with h1 | h1 <;> rcases hG_diag g₂ g₂.2 (idx k) with h2 | h2
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp only [h1, h2, map_neg, neg_neg, Ne.symm hne, ite_true, ite_false]
    decide

private lemma seqSignChar_surjective {d n : ℕ} {G : Subgroup (E ≃ₗᵢ[ℝ] E)}
    {b : OrthonormalBasis (Fin d) ℝ E}
    (hG_diag : ∀ g ∈ G, ∀ i : Fin d, g (b i) = b i ∨ g (b i) = -b i)
    {idx : Fin n → Fin d} (hseq : IsDownwardUnfixedSeq G b idx) :
    Function.Surjective (fun g : G => seqSignChar b idx g) := by
  intro t
  suffices hstep : ∀ (r : ℕ) (hr : r ≤ n),
      ∃ g : G, ∀ (k : Fin n), k.val < r → seqSignChar b idx g k = t k by
    obtain ⟨g, hg⟩ := hstep n le_rfl
    exact ⟨g, funext fun k => hg k k.isLt⟩
  intro r
  induction r with
  | zero => exact fun _ => ⟨1, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  | succ r ih =>
    intro hr
    obtain ⟨g, hg⟩ := ih (Nat.le_of_succ_le hr)
    let k₀ : Fin n := ⟨r, hr⟩
    by_cases hmatch : seqSignChar b idx g k₀ = t k₀
    · refine ⟨g, fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk_lt | hk_eq
      · exact hg k hk_lt
      · have hk_fin : k = k₀ := Fin.ext hk_eq
        subst hk_fin; exact hmatch
    · obtain ⟨h, hh, hh_fix, hh_neg⟩ := hseq k₀
      let h' : G := ⟨h, hh⟩
      refine ⟨h' * g, fun k hk => ?_⟩
      rw [seqSignChar_mul hG_diag idx h' g k]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk_lt | hk_eq
      · have hh_char0 : seqSignChar b idx h' k = 0 := by
          classical
          dsimp only [seqSignChar, h']
          simp [hh_fix k hk_lt]
        rw [hh_char0, zero_add]; exact hg k hk_lt
      · have hk_fin : k = k₀ := Fin.ext hk_eq
        subst hk_fin
        have hh_char1 : seqSignChar b idx h' k₀ = 1 := by
          classical
          dsimp only [seqSignChar, h']
          rw [hh_neg, ite_eq_right_iff.mpr
            (fun h0 => absurd h0 (Ne.symm (basis_ne_neg b (idx k₀))))]
        rw [hh_char1]
        exact (by decide : ∀ a b : ZMod 2, a ≠ b → 1 + a = b) _ _ hmatch

private lemma seqSignChar_bijective {d n : ℕ} {G : Subgroup (E ≃ₗᵢ[ℝ] E)} [Fintype G]
    {b : OrthonormalBasis (Fin d) ℝ E}
    (hG_diag : ∀ g ∈ G, ∀ i : Fin d, g (b i) = b i ∨ g (b i) = -b i)
    {idx : Fin n → Fin d} (hseq : IsDownwardUnfixedSeq G b idx)
    (hcard : Fintype.card G = 2 ^ n) :
    Function.Bijective (fun g : G => seqSignChar b idx g) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  exact ⟨seqSignChar_surjective hG_diag hseq,
    by rw [hcard, Fintype.card_fun, ZMod.card, Fintype.card_fin]⟩

/-- **Proposition 8** (`arXiv:2204.01213v1`, Section 4.3, lines 488–495):
Let `G ≤ (E ≃ₗᵢ[ℝ] E)` be a finite subgroup of orthogonal linear symmetries acting diagonally
in the orthonormal eigenbasis `b : OrthonormalBasis (Fin d) ℝ E`, and let `idx : Fin n → Fin d`
be a maximal greedy downward sequence of unfixed indices (`IsDownwardUnfixedSeq G b idx` with
`Fintype.card G = 2 ^ n`). Let `genOp := downwardGenerator G b idx`. Then:
1. `genOp j ∈ G` and `genOp j ≠ 1` for every `j : Fin n`.
2. `genOp j (b (idx k)) = if k = j then -b (idx k) else b (idx k)` for all `j, k : Fin n`.
3. `Subgroup.closure (Set.range genOp) = G` (the elements `genOp j` generate `G`).
4. `G ≃* Multiplicative (Fin n → ZMod 2)` (so `G ≅ (ℤ/2ℤ)^n`). -/
theorem prop_downward_generating_set {d n : ℕ}
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} [Fintype G]
    {b : OrthonormalBasis (Fin d) ℝ E}
    (hG_diag : ∀ g ∈ G, ∀ i : Fin d, g (b i) = b i ∨ g (b i) = -b i)
    {idx : Fin n → Fin d} (hseq : IsDownwardUnfixedSeq G b idx)
    (hcard : Fintype.card G = 2 ^ n) :
    let genOp := downwardGenerator G b idx
    (∀ j : Fin n, genOp j ∈ G ∧ genOp j ≠ 1) ∧
    (∀ j k : Fin n, genOp j (b (idx k)) = if k = j then -b (idx k) else b (idx k)) ∧
    Subgroup.closure (Set.range genOp) = G ∧
    Nonempty (G ≃* Multiplicative (Fin n → ZMod 2)) := by
  intro genOp; classical
  have hbij := seqSignChar_bijective hG_diag hseq hcard
  have hgen_eq : ∀ j : Fin n, ∃ g : G, (g : E ≃ₗᵢ[ℝ] E) = genOp j ∧
      (∀ k : Fin n, (g : E ≃ₗᵢ[ℝ] E) (b (idx k)) = if k = j then -b (idx k) else b (idx k)) := by
    intro j
    obtain ⟨g, hg_char⟩ := hbij.2 (Pi.single j (1 : ZMod 2))
    have hg_basis : ∀ k : Fin n,
        (g : E ≃ₗᵢ[ℝ] E) (b (idx k)) = if k = j then -b (idx k) else b (idx k) := by
      intro k
      have hk := congrFun hg_char k
      dsimp only [seqSignChar] at hk
      by_cases hkj : k = j
      · subst hkj; rw [Pi.single_eq_same] at hk; simp only [ite_true]
        split_ifs at hk with hfix
        · exact absurd hk (by decide)
        · exact (hG_diag g g.2 (idx k)).resolve_left hfix
      · rw [Pi.single_eq_of_ne hkj] at hk; simp only [hkj, ite_false]
        split_ifs at hk with hfix
        · exact hfix
        · exact absurd hk (by decide)
    have hg_eq_gen : (g : E ≃ₗᵢ[ℝ] E) = genOp j := by
      ext x
      have hlin : ((g : E ≃ₗᵢ[ℝ] E).toLinearEquiv.toLinearMap) =
          (genOp j).toLinearEquiv.toLinearMap := by
        apply b.toBasis.ext; intro i
        rw [congrFun b.coe_toBasis i]
        change (g : E ≃ₗᵢ[ℝ] E) (b i) = genOp j (b i)
        rw [downwardGenerator_apply_basis]
        let F_minus_j : Set E := {v : E | ∃ k : Fin n, k ≠ j ∧ v = b (idx k)}
        have hg_stab : g.1 ∈ stabilizerSet G F_minus_j :=
          ⟨g.2, by
            rintro v ⟨k, hkj, rfl⟩
            rw [hg_basis k, ite_eq_right_iff.mpr (fun h => absurd h hkj)]⟩
        split_ifs with hcond
        · obtain ⟨u, hu_stab, hu_neg⟩ := hcond.2
          let u' : G := ⟨u, hu_stab.1⟩
          have hu_char : seqSignChar b idx u' = Pi.single j (1 : ZMod 2) ∨
              seqSignChar b idx u' = 0 := by
            by_cases hu_j : u (b (idx j)) = b (idx j)
            · right; ext k; dsimp only [seqSignChar, u']
              by_cases hkj : k = j
              · subst hkj; simp [hu_j]
              · simp [hu_stab.2 _ ⟨k, hkj, rfl⟩]
            · left; ext k; dsimp only [seqSignChar, u']
              by_cases hkj : k = j
              · subst hkj; simp [hu_j]
              · simp [hu_stab.2 _ ⟨k, hkj, rfl⟩, hkj]
          rcases hu_char with hu1 | hu0
          · have hug : u' = g := hbij.1 (hu1.trans hg_char.symm)
            exact (congrArg (fun z : G => (z : E ≃ₗᵢ[ℝ] E) (b i)) hug).symm.trans hu_neg
          · have h1_char : seqSignChar b idx (1 : G) = 0 := by ext k; dsimp [seqSignChar]; simp
            have hu_one : u' = 1 := hbij.1 (hu0.trans h1_char.symm)
            have hu_id : u (b i) = b i := congrArg (fun z : G => (z : E ≃ₗᵢ[ℝ] E) (b i)) hu_one
            exact absurd (hu_id.symm.trans hu_neg) (basis_ne_neg b i)
        · rcases hG_diag g g.2 i with hpos | hneg
          · exact hpos
          · exact False.elim (hcond ⟨⟨g.1, g.2, hneg⟩, ⟨g.1, hg_stab, hneg⟩⟩)
      exact LinearMap.congr_fun hlin x
    exact ⟨g, hg_eq_gen, hg_basis⟩
  have h1 : ∀ j : Fin n, genOp j ∈ G ∧ genOp j ≠ 1 := by
    intro j; obtain ⟨g, hgeq, hg_basis⟩ := hgen_eq j
    refine ⟨hgeq ▸ g.2, fun hone => ?_⟩
    have hjj : genOp j (b (idx j)) = -b (idx j) := by rw [← hgeq, hg_basis j]; simp
    rw [hone] at hjj; exact basis_ne_neg b (idx j) hjj
  have h2 : ∀ j k : Fin n, genOp j (b (idx k)) = if k = j then -b (idx k) else b (idx k) := by
    intro j k; obtain ⟨g, hgeq, hg_basis⟩ := hgen_eq j; rw [← hgeq, hg_basis k]
  have h3 : Subgroup.closure (Set.range genOp) = G := by
    apply le_antisymm
    · rw [Subgroup.closure_le]; rintro _ ⟨j, rfl⟩; exact (h1 j).1
    · intro g hg
      let g' : G := ⟨g, hg⟩
      let term : Fin n → G := fun j =>
        if seqSignChar b idx g' j = 1 then ⟨genOp j, (h1 j).1⟩ else 1
      let p : G := ((List.finRange n).map term).prod
      have hlist_char : ∀ (L : List (Fin n)) (k : Fin n),
          seqSignChar b idx (L.map term).prod k =
            (L.map (fun j => if k = j then seqSignChar b idx g' j else 0)).sum := by
        intro L k; induction L with
        | nil => simp [seqSignChar]
        | cons a tl ih =>
          simp only [List.map_cons, List.prod_cons, List.sum_cons]
          rw [seqSignChar_mul hG_diag idx (term a) (tl.map term).prod k, ih]; congr 1
          by_cases hka : k = a
          · subst hka; simp only [ite_true]
            by_cases hga : seqSignChar b idx g' k = 1
            · simp only [term, hga, ite_true]
              dsimp only [seqSignChar]
              rw [h2 k k]
              simp [Ne.symm (basis_ne_neg b (idx k))]
            · have hga0 : seqSignChar b idx g' k = 0 :=
                (by decide : ∀ x : ZMod 2, x ≠ 1 → x = 0) _ hga
              simp only [term, hga0]
              dsimp only [seqSignChar]; simp
          · simp only [hka, ite_false]
            by_cases hga : seqSignChar b idx g' a = 1
            · simp only [term, hga, ite_true]; dsimp only [seqSignChar]; rw [h2 a k]; simp [hka]
            · simp only [term, hga, ite_false]; dsimp only [seqSignChar]; simp
      have hp_char : seqSignChar b idx p = seqSignChar b idx g' := by
        ext k
        rw [show p = ((List.finRange n).map term).prod from rfl, hlist_char (List.finRange n) k,
          ← List.ofFn_eq_map, Fin.sum_ofFn, Finset.sum_ite_eq Finset.univ k]
        simp
      have hp_mem : (p : E ≃ₗᵢ[ℝ] E) ∈ Subgroup.closure (Set.range genOp) := by
        have hlist_mem : ∀ (L : List (Fin n)),
            ((L.map term).prod : E ≃ₗᵢ[ℝ] E) ∈ Subgroup.closure (Set.range genOp) := by
          intro L; induction L with
          | nil => simp
          | cons a tl ih =>
            simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul]
            refine Subgroup.mul_mem _ ?_ ih
            dsimp only [term]; split_ifs
            · exact Subgroup.subset_closure ⟨a, rfl⟩
            · exact Subgroup.one_mem _
        exact hlist_mem (List.finRange n)
      rwa [congrArg Subtype.val (hbij.1 hp_char)] at hp_mem
  have h4 : Nonempty (G ≃* Multiplicative (Fin n → ZMod 2)) := by
    let e : G ≃ (Fin n → ZMod 2) := Equiv.ofBijective _ hbij
    refine ⟨{
      toFun := fun g => Multiplicative.ofAdd (e g)
      invFun := fun f => e.symm (Multiplicative.toAdd f)
      left_inv := fun g => e.symm_apply_apply g
      right_inv := fun f =>
        congrArg Multiplicative.ofAdd (e.apply_symm_apply (Multiplicative.toAdd f))
      map_mul' := fun g₁ g₂ => by
        have hadd : seqSignChar b idx (g₁ * g₂ : G) =
            seqSignChar b idx g₁ + seqSignChar b idx g₂ :=
          funext fun k => seqSignChar_mul hG_diag idx g₁ g₂ k
        change Multiplicative.ofAdd (seqSignChar b idx (g₁ * g₂ : G)) =
          Multiplicative.ofAdd (seqSignChar b idx g₁) *
            Multiplicative.ofAdd (seqSignChar b idx g₂)
        rw [hadd, ofAdd_add]
    }⟩
  exact ⟨h1, h2, h3, h4⟩

end Proposition8GeneratingSet

end Papers.arxiv_2204_01213
