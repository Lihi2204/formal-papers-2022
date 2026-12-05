module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Ferrandi, Michiel E. Hochstenbach,
   Natasa Krejic, "A harmonic framework for stepsize selection in gradient methods",
   arXiv:2202.10213, https://arxiv.org/abs/2202.10213. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10213.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Analysis and Continuous Extension of the ABB Scheme

This module formalizes Section 4 of Ferrandi, Hochstenbach, and Krejić (`arXiv:2202.10213`):
1. The cosine-angle switching characterization of the Adaptive Barzilai–Borwein (`ABB`) method and
   the asymptotic sandwich inequality relating `tan ∠(s, x)` and `sin ∠(s, A s)` near a simple
   eigenvector `x` (Section 4.1, Proposition `prop:abb-cos`).
2. Local relative sensitivity bounds for `β^{BB1}_A(x + u)` and `β^{BB2}_A(x + u)` with respect to
   an orthogonal perturbation `u ⊥ x` and unrestricted neighborhoods `nhds x` (Section 4.1,
   Proposition `prop:sens-bb`).
3. Local relative sensitivity bounds for the general TBB stepsize `β_A(x + u, τ)` and
   unrestricted `nhds x` with `τ ≠ λ`, plus limiting behavior of the eigenvalue shift factor
   `|λ_i - τ| / |λ - τ|` as `τ → ±∞` and `τ → 0` (Section 4.2).
-/

public section

open Filter Set Topology Asymptotics
open scoped InnerProductSpace Real

namespace Papers.arxiv_2202_10213

section ABBSwitching

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Under `0 < ⟪s, y⟫_ℝ`, the `ABB` switching condition `β^{BB2}(s, y) < η β^{BB1}(s, y)` is
equivalent to `cos² ∠(s, y) < η` (Section 4.1). -/
theorem abbStep_eq_ite_cos_sq {s y : H} (hsy : 0 < ⟪s, y⟫_ℝ) (η : ℝ) :
    abbStep s y η =
      if Real.cos (InnerProductGeometry.angle s y) ^ 2 < η then bb2Step s y else bb1Step s y := by
  have hs0 : s ≠ 0 := by
    intro h0
    simp [h0] at hsy
  have hy0 : y ≠ 0 := by
    intro h0
    simp [h0] at hsy
  have hbb1 : 0 < bb1Step s y := Optimization.bbStepLong_pos hsy
  rw [abbStep_def, ← bb2Step_div_bb1Step_eq_cos_sq hs0 hy0 hsy.ne']
  simp only [div_lt_iff₀ hbb1]

end ABBSwitching

section SimpleEigenpairAndGap

variable {n : ℕ}

/-- `lam` is a simple eigenvalue of a real symmetric matrix `A` (Section 4.1). -/
@[expose] def IsSimpleEigenvalue {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (lam : ℝ) : Prop :=
  ∃ i₀ : Fin n, sortedEigenvalues hA i₀ = lam ∧
    ∀ j : Fin n, sortedEigenvalues hA j = lam → j = i₀

theorem isSimpleEigenvalue_def {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (lam : ℝ) :
    IsSimpleEigenvalue hA lam ↔
      ∃ i₀ : Fin n, sortedEigenvalues hA i₀ = lam ∧
        ∀ j : Fin n, sortedEigenvalues hA j = lam → j = i₀ := Iff.rfl

/-- `(lam, x)` is a simple eigenpair of a real symmetric matrix `A`, i.e., `x ≠ 0`, `A x = lam x`,
and `lam` has algebraic multiplicity `1` (Section 4.1). -/
@[expose] def IsSimpleEigenpair {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ≠ 0 ∧ matOp A x = lam • x ∧ IsSimpleEigenvalue hA lam

theorem isSimpleEigenpair_def {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsSimpleEigenpair hA lam x ↔
      x ≠ 0 ∧ matOp A x = lam • x ∧ IsSimpleEigenvalue hA lam := Iff.rfl

theorem IsSimpleEigenpair.pos_of_posDef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {lam : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : IsSimpleEigenpair hA.isHermitian lam x) :
    0 < lam := by
  rcases hx with ⟨hx0, heig, _⟩
  have hpos : 0 < ⟪x, matOp A x⟫_ℝ := (matOp_isSPD hA).inner_pos hx0
  rw [heig, inner_smul_right] at hpos
  exact pos_of_mul_pos_left hpos real_inner_self_nonneg

theorem IsSimpleEigenpair.ne_zero_of_posDef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {lam : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : IsSimpleEigenpair hA.isHermitian lam x) :
    lam ≠ 0 :=
  (hx.pos_of_posDef hA).ne'

/-- Minimum spectral distance `min_{λ_j ≠ λ} |λ_j - λ|` away from `lam` (Section 4.1). -/
@[expose] noncomputable def eigengapMin {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (lam : ℝ) : ℝ :=
  let S := Finset.univ.filter fun j : Fin n ↦ sortedEigenvalues hA j ≠ lam
  if hS : S.Nonempty then S.inf' hS fun j ↦ |sortedEigenvalues hA j - lam| else 0

theorem eigengapMin_def {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (lam : ℝ) :
    eigengapMin hA lam =
      let S := Finset.univ.filter fun j : Fin n ↦ sortedEigenvalues hA j ≠ lam
      if hS : S.Nonempty then S.inf' hS fun j ↦ |sortedEigenvalues hA j - lam| else 0 := rfl

/-- Maximum spectral distance `max_{λ_j ≠ λ} |λ_j - λ|` away from `lam` (Section 4.1). -/
@[expose] noncomputable def eigengapMax {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (lam : ℝ) : ℝ :=
  let S := Finset.univ.filter fun j : Fin n ↦ sortedEigenvalues hA j ≠ lam
  if hS : S.Nonempty then S.sup' hS fun j ↦ |sortedEigenvalues hA j - lam| else 0

theorem eigengapMax_def {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (lam : ℝ) :
    eigengapMax hA lam =
      let S := Finset.univ.filter fun j : Fin n ↦ sortedEigenvalues hA j ≠ lam
      if hS : S.Nonempty then S.sup' hS fun j ↦ |sortedEigenvalues hA j - lam| else 0 := rfl

private theorem otherEigenvalues_nonempty {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hn : 2 ≤ n) {lam : ℝ} (hlam : IsSimpleEigenvalue hA lam) :
    (Finset.univ.filter fun j : Fin n ↦ sortedEigenvalues hA j ≠ lam).Nonempty := by
  rcases hlam with ⟨i₀, _, huniq⟩
  have herase : (Finset.univ.erase i₀).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Fintype.card_fin]
    omega
  rcases herase with ⟨j, hj⟩
  have hji₀ : j ≠ i₀ := (Finset.mem_erase.mp hj).1
  refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
  exact fun hjl ↦ hji₀ (huniq j hjl)

theorem eigengapMin_pos_of_isSimpleEigenvalue {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hn : 2 ≤ n) {lam : ℝ} (hlam : IsSimpleEigenvalue hA lam) :
    0 < eigengapMin hA lam := by
  have hS := otherEigenvalues_nonempty hA hn hlam
  rw [eigengapMin_def]
  dsimp only
  split_ifs
  rw [Finset.lt_inf'_iff]
  intro j hj
  have hne : sortedEigenvalues hA j ≠ lam := (Finset.mem_filter.mp hj).2
  exact abs_pos.mpr (sub_ne_zero.mpr hne)

theorem eigengapMin_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hn : 2 ≤ n) {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : IsSimpleEigenpair hA lam x) :
    0 < eigengapMin hA lam :=
  eigengapMin_pos_of_isSimpleEigenvalue hA hn hx.2.2

theorem eigengapMin_le_eigengapMax {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hn : 2 ≤ n) {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : IsSimpleEigenpair hA lam x) :
    eigengapMin hA lam ≤ eigengapMax hA lam := by
  have hS := otherEigenvalues_nonempty hA hn hx.2.2
  rw [eigengapMin_def, eigengapMax_def]
  dsimp only
  split_ifs
  rcases hS with ⟨j, hj⟩
  exact (Finset.inf'_le (fun k ↦ |sortedEigenvalues hA k - lam|) hj).trans
    (Finset.le_sup' (fun k ↦ |sortedEigenvalues hA k - lam|) hj)

private theorem eigengapMin_le_abs_sub {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {lam : ℝ} {j : Fin n} (hj : sortedEigenvalues hA j ≠ lam) :
    eigengapMin hA lam ≤ |sortedEigenvalues hA j - lam| := by
  have hmem : j ∈ Finset.univ.filter fun k : Fin n ↦ sortedEigenvalues hA k ≠ lam :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  rw [eigengapMin_def]
  dsimp only
  split_ifs with hS
  · exact Finset.inf'_le (fun k ↦ |sortedEigenvalues hA k - lam|) hmem
  · exact absurd ⟨j, hmem⟩ hS

private theorem abs_sub_le_eigengapMax {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {lam : ℝ} {j : Fin n} (hj : sortedEigenvalues hA j ≠ lam) :
    |sortedEigenvalues hA j - lam| ≤ eigengapMax hA lam := by
  have hmem : j ∈ Finset.univ.filter fun k : Fin n ↦ sortedEigenvalues hA k ≠ lam :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  rw [eigengapMax_def]
  dsimp only
  split_ifs with hS
  · exact Finset.le_sup' (fun k ↦ |sortedEigenvalues hA k - lam|) hmem
  · exact absurd ⟨j, hmem⟩ hS

private theorem sortedEigenvectorBasis_repr_matOp {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (sortedEigenvectorBasis hA).repr (matOp A v) i =
      sortedEigenvalues hA i * (sortedEigenvectorBasis hA).repr v i := by
  rw [OrthonormalBasis.repr_apply_apply, ← (matOp_isSelfAdjoint hA).adjoint_eq,
    ContinuousLinearMap.adjoint_inner_right, matOp_sortedEigenvectorBasis,
    inner_smul_left, conj_trivial, OrthonormalBasis.repr_apply_apply]

private theorem norm_sq_eq_sum_repr_sq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = ∑ i : Fin n, ((sortedEigenvectorBasis hA).repr v i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← (sortedEigenvectorBasis hA).repr.inner_map_map v v,
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sq]

private theorem inner_matOp_eq_sum_repr_sq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, matOp A v⟫_ℝ =
      ∑ i : Fin n, sortedEigenvalues hA i * ((sortedEigenvectorBasis hA).repr v i) ^ 2 := by
  rw [← (sortedEigenvectorBasis hA).repr.inner_map_map v (matOp A v), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sortedEigenvectorBasis_repr_matOp]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private theorem inner_matOp_self_eq_sum_repr_sq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪matOp A v, matOp A v⟫_ℝ =
      ∑ i : Fin n, sortedEigenvalues hA i ^ 2 * ((sortedEigenvectorBasis hA).repr v i) ^ 2 := by
  rw [← (sortedEigenvectorBasis hA).repr.inner_map_map (matOp A v) (matOp A v), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sortedEigenvectorBasis_repr_matOp]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private theorem simpleEigenpair_coord_spec {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : IsSimpleEigenpair hA lam x) :
    ∃ i₀ : Fin n, sortedEigenvalues hA i₀ = lam ∧
      (∀ j : Fin n, sortedEigenvalues hA j = lam → j = i₀) ∧
      (∀ j : Fin n, j ≠ i₀ → (sortedEigenvectorBasis hA).repr x j = 0) ∧
      (sortedEigenvectorBasis hA).repr x i₀ ≠ 0 := by
  rcases hx with ⟨hx0, heig, i₀, hi₀, huniq⟩
  let b := sortedEigenvectorBasis hA
  have hzero : ∀ j : Fin n, j ≠ i₀ → b.repr x j = 0 := by
    intro j hj
    have h1 : b.repr (matOp A x) j = b.repr (lam • x) j := by rw [heig]
    rw [sortedEigenvectorBasis_repr_matOp, map_smul, PiLp.smul_apply, smul_eq_mul] at h1
    have hdiff : (sortedEigenvalues hA j - lam) * b.repr x j = 0 := by linear_combination h1
    rcases mul_eq_zero.mp hdiff with h_eig | h_coord
    · exact absurd (huniq j (sub_eq_zero.mp h_eig)) hj
    · exact h_coord
  have hne : b.repr x i₀ ≠ 0 := by
    intro hi₀0
    apply hx0
    apply b.repr.injective
    ext j
    simp only [map_zero, PiLp.zero_apply]
    by_cases hji₀ : j = i₀
    · subst hji₀; exact hi₀0
    · exact hzero j hji₀
  exact ⟨i₀, hi₀, huniq, hzero, hne⟩

private theorem simpleEigenpair_orth_coord_zero {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {x u : EuclideanSpace ℝ (Fin n)} (horth : ⟪x, u⟫_ℝ = 0) {i₀ : Fin n}
    (hzero : ∀ j : Fin n, j ≠ i₀ → (sortedEigenvectorBasis hA).repr x j = 0)
    (hne : (sortedEigenvectorBasis hA).repr x i₀ ≠ 0) :
    (sortedEigenvectorBasis hA).repr u i₀ = 0 := by
  let b := sortedEigenvectorBasis hA
  have hinner : ⟪x, u⟫_ℝ = ∑ j : Fin n, b.repr x j * b.repr u j := by
    rw [← b.repr.inner_map_map x u, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  rw [horth, Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)] at hinner
  · exact (mul_eq_zero.mp hinner.symm).resolve_left hne
  · intro j _ hj
    have hxj : b.repr x j = 0 := hzero j hj
    simp [hxj]

private theorem norm_sub_smul_sq_eq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (lam : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    ‖matOp A u - lam • u‖ ^ 2 =
      ∑ j : Fin n, (sortedEigenvalues hA j - lam) ^ 2 *
        ((sortedEigenvectorBasis hA).repr u j) ^ 2 := by
  rw [norm_sq_eq_sum_repr_sq hA]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    sortedEigenvectorBasis_repr_matOp]
  ring

/-- For an orthogonal perturbation `x + u` with `⟪x, u⟫_ℝ = 0` and `x ≠ 0`,
`tan ∠(x + u, x) = ‖u‖ / ‖x‖` (Section 4.1). -/
theorem tan_angle_add_orth {x u : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (horth : ⟪x, u⟫_ℝ = 0) :
    Real.tan (InnerProductGeometry.angle (x + u) x) = ‖u‖ / ‖x‖ := by
  have hux : ⟪u, x⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  have hinner : ⟪x + u, x⟫_ℝ = ‖x‖ ^ 2 := by
    rw [inner_add_left, hux, add_zero, real_inner_self_eq_norm_sq]
  have hpyth : ‖x + u‖ ^ 2 = ‖x‖ ^ 2 + ‖u‖ ^ 2 := by
    rw [norm_add_sq_real, horth]
    ring
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hupos : 0 < ‖x + u‖ := by
    have hmulpos : 0 < ‖x + u‖ * ‖x + u‖ := by nlinarith [hpyth, sq_nonneg ‖u‖]
    exact pos_of_mul_pos_left hmulpos (norm_nonneg _)
  let θ := InnerProductGeometry.angle (x + u) x
  have hcos : Real.cos θ = ‖x‖ / ‖x + u‖ := by
    rw [InnerProductGeometry.cos_angle, hinner]
    field_simp [hxpos.ne', hupos.ne']
  have hsin_nonneg : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _)
  have hsin_sq : Real.sin θ ^ 2 = (‖u‖ / ‖x + u‖) ^ 2 := by
    have htrig := Real.sin_sq_add_cos_sq θ
    rw [hcos] at htrig
    have h1 : Real.sin θ ^ 2 = 1 - (‖x‖ / ‖x + u‖) ^ 2 := by linarith
    rw [h1]
    field_simp [hupos.ne']
    linarith [hpyth]
  have hsin : Real.sin θ = ‖u‖ / ‖x + u‖ := by
    have habs := congr_arg Real.sqrt hsin_sq
    rwa [Real.sqrt_sq hsin_nonneg, Real.sqrt_sq (div_nonneg (norm_nonneg _) hupos.le)] at habs
  rw [Real.tan_eq_sin_div_cos, hsin, hcos]
  field_simp [hxpos.ne', hupos.ne']

/-- Lower spectral gap bound `γ_min ‖u‖ ≤ ‖(A - λ I) u‖` for `u ⊥ x` (Section 4.1). -/
theorem eigengapMin_mul_le_norm_sub_smul {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {lam : ℝ} {x u : EuclideanSpace ℝ (Fin n)} (hx : IsSimpleEigenpair hA lam x)
    (horth : ⟪x, u⟫_ℝ = 0) :
    eigengapMin hA lam * ‖u‖ ≤ ‖matOp A u - lam • u‖ := by
  rcases simpleEigenpair_coord_spec hA hx with ⟨i₀, _, huniq, hzero, hne⟩
  have hui₀ := simpleEigenpair_orth_coord_zero hA horth hzero hne
  rw [eigengapMin_def]
  dsimp only
  split_ifs with hS
  · have hgap_nonneg : 0 ≤ (Finset.univ.filter fun j : Fin n ↦ sortedEigenvalues hA j ≠ lam).inf' hS
        fun j ↦ |sortedEigenvalues hA j - lam| :=
      Finset.le_inf' hS _ fun _ _ ↦ abs_nonneg _
    have hsq : (((Finset.univ.filter fun j : Fin n ↦ sortedEigenvalues hA j ≠ lam).inf' hS
        fun j ↦ |sortedEigenvalues hA j - lam|) * ‖u‖) ^ 2 ≤ ‖matOp A u - lam • u‖ ^ 2 := by
      rw [mul_pow, norm_sq_eq_sum_repr_sq hA u, norm_sub_smul_sq_eq hA lam u, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hji₀ : j = i₀
      · subst hji₀; simp [hui₀]
      · have hne_eig : sortedEigenvalues hA j ≠ lam := fun hjl ↦ hji₀ (huniq j hjl)
        have hmem : j ∈ Finset.univ.filter fun k : Fin n ↦ sortedEigenvalues hA k ≠ lam :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_eig⟩
        have hle := Finset.inf'_le (fun k ↦ |sortedEigenvalues hA k - lam|) hmem
        have hsq_le : ((Finset.univ.filter fun k : Fin n ↦ sortedEigenvalues hA k ≠ lam).inf' hS
            fun k ↦ |sortedEigenvalues hA k - lam|) ^ 2 ≤ (sortedEigenvalues hA j - lam) ^ 2 := by
          rw [← sq_abs (sortedEigenvalues hA j - lam)]
          exact pow_le_pow_left₀ hgap_nonneg hle 2
        exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
    nlinarith [mul_nonneg hgap_nonneg (norm_nonneg u), norm_nonneg (matOp A u - lam • u)]
  · rw [zero_mul]
    exact norm_nonneg _

/-- Upper spectral gap bound `‖(A - λ I) u‖ ≤ γ_max ‖u‖` for `u ⊥ x` (Section 4.1). -/
theorem norm_sub_smul_le_eigengapMax_mul {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {lam : ℝ} {x u : EuclideanSpace ℝ (Fin n)} (hx : IsSimpleEigenpair hA lam x)
    (horth : ⟪x, u⟫_ℝ = 0) :
    ‖matOp A u - lam • u‖ ≤ eigengapMax hA lam * ‖u‖ := by
  rcases simpleEigenpair_coord_spec hA hx with ⟨i₀, _, huniq, hzero, hne⟩
  have hui₀ := simpleEigenpair_orth_coord_zero hA horth hzero hne
  rw [eigengapMax_def]
  dsimp only
  split_ifs with hS
  · have hgap_nonneg : 0 ≤ (Finset.univ.filter fun j : Fin n ↦ sortedEigenvalues hA j ≠ lam).sup' hS
        fun j ↦ |sortedEigenvalues hA j - lam| := by
      rcases hS with ⟨j, hj⟩
      exact (abs_nonneg _).trans
        (Finset.le_sup' (fun k ↦ |sortedEigenvalues hA k - lam|) hj)
    have hsq : ‖matOp A u - lam • u‖ ^ 2 ≤
        (((Finset.univ.filter fun j : Fin n ↦ sortedEigenvalues hA j ≠ lam).sup' hS
          fun j ↦ |sortedEigenvalues hA j - lam|) * ‖u‖) ^ 2 := by
      rw [mul_pow, norm_sq_eq_sum_repr_sq hA u, norm_sub_smul_sq_eq hA lam u, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hji₀ : j = i₀
      · subst hji₀; simp [hui₀]
      · have hne_eig : sortedEigenvalues hA j ≠ lam := fun hjl ↦ hji₀ (huniq j hjl)
        have hmem : j ∈ Finset.univ.filter fun k : Fin n ↦ sortedEigenvalues hA k ≠ lam :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_eig⟩
        have hle := Finset.le_sup' (fun k ↦ |sortedEigenvalues hA k - lam|) hmem
        have hsq_le : (sortedEigenvalues hA j - lam) ^ 2 ≤
            ((Finset.univ.filter fun k : Fin n ↦ sortedEigenvalues hA k ≠ lam).sup' hS
              fun k ↦ |sortedEigenvalues hA k - lam|) ^ 2 := by
          rw [← sq_abs (sortedEigenvalues hA j - lam)]
          exact pow_le_pow_left₀ (abs_nonneg _) hle 2
        exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
    nlinarith [mul_nonneg hgap_nonneg (norm_nonneg u), norm_nonneg (matOp A u - lam • u)]
  · have hu0 : u = 0 := by
      apply (sortedEigenvectorBasis hA).repr.injective
      ext j
      simp only [map_zero, PiLp.zero_apply]
      by_cases hji₀ : j = i₀
      · subst hji₀; exact hui₀
      · have hne_eig : sortedEigenvalues hA j ≠ lam := fun hjl ↦ hji₀ (huniq j hjl)
        exact absurd ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_eig⟩⟩ hS
    simp [hu0]

private theorem sin_sq_angle_orth_identity {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {lam : ℝ} {x u : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (heig : matOp A x = lam • x) (horth : ⟪x, u⟫_ℝ = 0)
    (hy0 : matOp A (x + u) ≠ 0) :
    let w := matOp A u - lam • u
    let s := x + u
    let y := matOp A s
    lam ^ 2 * Real.sin (InnerProductGeometry.angle s y) ^ 2 - (‖w‖ / ‖x‖) ^ 2 =
      (-(‖w‖ / ‖x‖) ^ 2 * lam ^ 2 * ‖u‖ ^ 2 * ‖s‖ ^ 2 - lam ^ 2 * ⟪u, w⟫_ℝ ^ 2 -
        (‖w‖ / ‖x‖) ^ 2 * ‖s‖ ^ 2 * (2 * lam * ⟪u, w⟫_ℝ + ‖w‖ ^ 2)) /
        (‖s‖ ^ 2 * ‖y‖ ^ 2) := by
  intro w s y
  have hux : ⟪u, x⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  have hxAu : ⟪x, matOp A u⟫_ℝ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, (matOp_isSelfAdjoint hA).adjoint_eq,
      heig, inner_smul_left, conj_trivial, horth, mul_zero]
  have hxw : ⟪x, w⟫_ℝ = 0 := by
    change ⟪x, matOp A u - lam • u⟫_ℝ = 0
    rw [inner_sub_right, inner_smul_right, hxAu, horth, mul_zero, sub_zero]
  have hy_decomp : y = lam • x + (lam • u + w) := by
    change matOp A (x + u) = lam • x + (lam • u + (matOp A u - lam • u))
    rw [map_add, heig]; abel
  have hs_sq : ‖s‖ ^ 2 = ‖x‖ ^ 2 + ‖u‖ ^ 2 := by
    change ‖x + u‖ ^ 2 = ‖x‖ ^ 2 + ‖u‖ ^ 2; rw [norm_add_sq_real, horth]; ring
  have hsy : ⟪s, y⟫_ℝ = lam * ‖s‖ ^ 2 + ⟪u, w⟫_ℝ := by
    have : ⟪x + u, lam • x + (lam • u + w)⟫_ℝ =
        lam * ‖x‖ ^ 2 + lam * ‖u‖ ^ 2 + ⟪u, w⟫_ℝ := by
      simp only [inner_add_left, inner_add_right, inner_smul_right,
        horth, hux, hxw, real_inner_self_eq_norm_sq]; ring
    rw [show s = x + u from rfl, hy_decomp, this, hs_sq]; ring
  have hy_sq : ‖y‖ ^ 2 = lam ^ 2 * ‖s‖ ^ 2 + 2 * lam * ⟪u, w⟫_ℝ + ‖w‖ ^ 2 := by
    rw [hy_decomp, norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
    have hcross1 : ⟪lam • x, lam • u + w⟫_ℝ = 0 := by
      rw [inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right,
        conj_trivial, horth, hxw]; ring
    have hcross2 : ⟪lam • u, w⟫_ℝ = lam * ⟪u, w⟫_ℝ := by rw [inner_smul_left, conj_trivial]
    rw [hcross1, hcross2, hs_sq]; ring
  have hs0 : s ≠ 0 := fun h0 ↦ by
    have hsq0 : ‖s‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, mul_zero]
    have hxpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    nlinarith [hs_sq, sq_nonneg ‖u‖]
  have hs_norm_ne : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs0
  have hy_norm_ne : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
  have hx_norm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hsin_sq : Real.sin (InnerProductGeometry.angle s y) ^ 2 =
      (‖s‖ ^ 2 * ‖y‖ ^ 2 - ⟪s, y⟫_ℝ ^ 2) / (‖s‖ ^ 2 * ‖y‖ ^ 2) := by
    have h1 := Real.sin_sq_add_cos_sq (InnerProductGeometry.angle s y)
    rw [InnerProductGeometry.cos_angle] at h1
    have h2 : Real.sin (InnerProductGeometry.angle s y) ^ 2 =
        1 - (⟪s, y⟫_ℝ / (‖s‖ * ‖y‖)) ^ 2 := by linarith
    rw [h2]; field_simp [hs_norm_ne, hy_norm_ne]
  rw [hsin_sq]
  have hden_ne : ‖s‖ ^ 2 * ‖y‖ ^ 2 ≠ 0 := by positivity
  rw [mul_div_assoc', div_pow, div_sub_div _ _ hden_ne (pow_ne_zero 2 hx_norm_ne),
    div_eq_div_iff (mul_ne_zero hden_ne (pow_ne_zero 2 hx_norm_ne)) hden_ne, hsy, hy_sq]
  have hdiff : ‖u‖ ^ 2 = ‖s‖ ^ 2 - ‖x‖ ^ 2 := by linarith [hs_sq]
  rw [hdiff]
  field_simp [hx_norm_ne]
  ring

/-- General fourth-order asymptotic identity for `λ² sin² ∠(x + u, A(x + u))` around any nonzero
eigenvector `x` with `A x = λ x` and `λ ≠ 0` (Section 4.1). -/
theorem sin_sq_angle_map_asymptotic_general {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {lam : ℝ} (hlam : lam ≠ 0) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (heig : matOp A x = lam • x) :
    (fun u ↦ lam ^ 2 * Real.sin (InnerProductGeometry.angle (x + u) (matOp A (x + u))) ^ 2 -
        (‖matOp A u - lam • u‖ / ‖x‖) ^ 2)
      =O[nhdsWithin (0 : EuclideanSpace ℝ (Fin n)) {u | ⟪x, u⟫_ℝ = 0}]
        fun u ↦ ‖u‖ ^ 4 := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    matOp A - lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hw_bound : ∀ u, ‖matOp A u - lam • u‖ ≤ ‖T‖ * ‖u‖ := fun u ↦ T.le_opNorm u
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy0_cont : ContinuousAt (fun u : EuclideanSpace ℝ (Fin n) ↦ matOp A (x + u)) 0 :=
    ((matOp A).continuous.comp (continuous_const.add continuous_id)).continuousAt
  have hy0_ne : matOp A (x + (0 : EuclideanSpace ℝ (Fin n))) ≠ 0 := by
    rw [show matOp A (x + (0 : EuclideanSpace ℝ (Fin n))) = lam • x by simp [heig]]
    exact smul_ne_zero hlam hx
  have hy_norm_pos : 0 < ‖matOp A (x + (0 : EuclideanSpace ℝ (Fin n)))‖ :=
    norm_pos_iff.mpr hy0_ne
  have hev_y : ∀ᶠ u in nhdsWithin (0 : EuclideanSpace ℝ (Fin n)) {u | ⟪x, u⟫_ℝ = 0},
      ‖matOp A (x + (0 : EuclideanSpace ℝ (Fin n)))‖ / 2 ≤ ‖matOp A (x + u)‖ ∧
        matOp A (x + u) ≠ 0 := nhdsWithin_le_nhds <|
    (hy0_cont.norm.eventually (Ici_mem_nhds (half_lt_self hy_norm_pos))).mono fun u hu ↦
      ⟨hu, fun h0 ↦ by rw [h0, norm_zero] at hu; linarith [half_pos hy_norm_pos]⟩
  have hev_u : ∀ᶠ u in nhdsWithin (0 : EuclideanSpace ℝ (Fin n)) {u | ⟪x, u⟫_ℝ = 0},
      ‖u‖ ≤ 1 := nhdsWithin_le_nhds <|
    continuous_norm.continuousAt.eventually (Iic_mem_nhds (by simp))
  let δ := ‖matOp A (x + (0 : EuclideanSpace ℝ (Fin n)))‖ / 2
  have hδ : 0 < δ := half_pos hy_norm_pos
  let C : ℝ := ((‖T‖ / ‖x‖) ^ 2 * lam ^ 2 * (‖x‖ ^ 2 + 1) + lam ^ 2 * ‖T‖ ^ 2 +
    (‖T‖ / ‖x‖) ^ 2 * (‖x‖ ^ 2 + 1) * (2 * |lam| * ‖T‖ + ‖T‖ ^ 2)) / (‖x‖ ^ 2 * δ ^ 2)
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hev_y, hev_u] with u horth ⟨hy_ge, hy_ne⟩ hu1
  have horth' : ⟪x, u⟫_ℝ = 0 := horth
  rw [sin_sq_angle_orth_identity hA hx heig horth' hy_ne]
  set w := matOp A u - lam • u
  set s := x + u
  set y := matOp A s
  have hs_sq : ‖s‖ ^ 2 = ‖x‖ ^ 2 + ‖u‖ ^ 2 := by
    dsimp [s]; rw [norm_add_sq_real, horth']; ring
  have hs_ge : ‖x‖ ^ 2 ≤ ‖s‖ ^ 2 := by nlinarith [hs_sq, sq_nonneg ‖u‖]
  have hs_le : ‖s‖ ^ 2 ≤ ‖x‖ ^ 2 + 1 := by
    have hu_sq1 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    linarith
  have hw_le : ‖w‖ ≤ ‖T‖ * ‖u‖ := hw_bound u
  have huw_le : |⟪u, w⟫_ℝ| ≤ ‖T‖ * ‖u‖ ^ 2 := calc
    |⟪u, w⟫_ℝ| ≤ ‖u‖ * ‖w‖ := abs_real_inner_le_norm u w
    _ ≤ ‖u‖ * (‖T‖ * ‖u‖) := mul_le_mul_of_nonneg_left hw_le (norm_nonneg u)
    _ = ‖T‖ * ‖u‖ ^ 2 := by ring
  have hw_sq_le : ‖w‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖u‖ ^ 2 := by
    calc ‖w‖ ^ 2 ≤ (‖T‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw_le 2
      _ = ‖T‖ ^ 2 * ‖u‖ ^ 2 := by ring
  have huw_sq_le : ⟪u, w⟫_ℝ ^ 2 ≤ ‖T‖ ^ 2 * ‖u‖ ^ 4 := by
    rw [← sq_abs ⟪u, w⟫_ℝ]
    calc |⟪u, w⟫_ℝ| ^ 2 ≤ (‖T‖ * ‖u‖ ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) huw_le 2
      _ = ‖T‖ ^ 2 * ‖u‖ ^ 4 := by ring
  have hw_div_sq : (‖w‖ / ‖x‖) ^ 2 ≤ (‖T‖ / ‖x‖) ^ 2 * ‖u‖ ^ 2 := by
    rw [div_pow, div_pow, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (sq_pos_of_pos hxpos)]
    exact hw_sq_le
  have hmid_le : |2 * lam * ⟪u, w⟫_ℝ + ‖w‖ ^ 2| ≤ (2 * |lam| * ‖T‖ + ‖T‖ ^ 2) * ‖u‖ ^ 2 := calc
    |2 * lam * ⟪u, w⟫_ℝ + ‖w‖ ^ 2| ≤ |2 * lam * ⟪u, w⟫_ℝ| + |‖w‖ ^ 2| := abs_add_le _ _
    _ = 2 * |lam| * |⟪u, w⟫_ℝ| + ‖w‖ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (sq_nonneg ‖w‖)]
    _ ≤ 2 * |lam| * (‖T‖ * ‖u‖ ^ 2) + ‖T‖ ^ 2 * ‖u‖ ^ 2 := by gcongr
    _ = (2 * |lam| * ‖T‖ + ‖T‖ ^ 2) * ‖u‖ ^ 2 := by ring
  have hnum_le :
      |-(‖w‖ / ‖x‖) ^ 2 * lam ^ 2 * ‖u‖ ^ 2 * ‖s‖ ^ 2 - lam ^ 2 * ⟪u, w⟫_ℝ ^ 2 -
          (‖w‖ / ‖x‖) ^ 2 * ‖s‖ ^ 2 * (2 * lam * ⟪u, w⟫_ℝ + ‖w‖ ^ 2)| ≤
        ((‖T‖ / ‖x‖) ^ 2 * lam ^ 2 * (‖x‖ ^ 2 + 1) + lam ^ 2 * ‖T‖ ^ 2 +
          (‖T‖ / ‖x‖) ^ 2 * (‖x‖ ^ 2 + 1) * (2 * |lam| * ‖T‖ + ‖T‖ ^ 2)) * ‖u‖ ^ 4 := calc
    |-(‖w‖ / ‖x‖) ^ 2 * lam ^ 2 * ‖u‖ ^ 2 * ‖s‖ ^ 2 - lam ^ 2 * ⟪u, w⟫_ℝ ^ 2 -
          (‖w‖ / ‖x‖) ^ 2 * ‖s‖ ^ 2 * (2 * lam * ⟪u, w⟫_ℝ + ‖w‖ ^ 2)|
      ≤ |-(‖w‖ / ‖x‖) ^ 2 * lam ^ 2 * ‖u‖ ^ 2 * ‖s‖ ^ 2 - lam ^ 2 * ⟪u, w⟫_ℝ ^ 2| +
          |(‖w‖ / ‖x‖) ^ 2 * ‖s‖ ^ 2 * (2 * lam * ⟪u, w⟫_ℝ + ‖w‖ ^ 2)| := abs_sub _ _
    _ ≤ (|-(‖w‖ / ‖x‖) ^ 2 * lam ^ 2 * ‖u‖ ^ 2 * ‖s‖ ^ 2| + |lam ^ 2 * ⟪u, w⟫_ℝ ^ 2|) +
          |(‖w‖ / ‖x‖) ^ 2 * ‖s‖ ^ 2 * (2 * lam * ⟪u, w⟫_ℝ + ‖w‖ ^ 2)| := by
        gcongr; exact abs_sub _ _
    _ = (‖w‖ / ‖x‖) ^ 2 * lam ^ 2 * ‖u‖ ^ 2 * ‖s‖ ^ 2 + lam ^ 2 * ⟪u, w⟫_ℝ ^ 2 +
          (‖w‖ / ‖x‖) ^ 2 * ‖s‖ ^ 2 * |2 * lam * ⟪u, w⟫_ℝ + ‖w‖ ^ 2| := by
        rw [show -(‖w‖ / ‖x‖) ^ 2 * lam ^ 2 * ‖u‖ ^ 2 * ‖s‖ ^ 2 =
            -((‖w‖ / ‖x‖) ^ 2 * lam ^ 2 * ‖u‖ ^ 2 * ‖s‖ ^ 2) by ring, abs_neg,
          abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_mul, abs_mul,
          abs_of_nonneg (sq_nonneg (‖w‖ / ‖x‖)), abs_of_nonneg (sq_nonneg ‖s‖)]
    _ ≤ ((‖T‖ / ‖x‖) ^ 2 * ‖u‖ ^ 2) * lam ^ 2 * ‖u‖ ^ 2 * (‖x‖ ^ 2 + 1) +
          lam ^ 2 * (‖T‖ ^ 2 * ‖u‖ ^ 4) +
          ((‖T‖ / ‖x‖) ^ 2 * ‖u‖ ^ 2) * (‖x‖ ^ 2 + 1) *
            ((2 * |lam| * ‖T‖ + ‖T‖ ^ 2) * ‖u‖ ^ 2) := by gcongr
    _ = ((‖T‖ / ‖x‖) ^ 2 * lam ^ 2 * (‖x‖ ^ 2 + 1) + lam ^ 2 * ‖T‖ ^ 2 +
          (‖T‖ / ‖x‖) ^ 2 * (‖x‖ ^ 2 + 1) * (2 * |lam| * ‖T‖ + ‖T‖ ^ 2)) * ‖u‖ ^ 4 := by ring
  have hden_ge : ‖x‖ ^ 2 * δ ^ 2 ≤ ‖s‖ ^ 2 * ‖y‖ ^ 2 :=
    mul_le_mul hs_ge (pow_le_pow_left₀ hδ.le hy_ge 2) (sq_nonneg δ) (sq_nonneg ‖s‖)
  have hden_pos : 0 < ‖x‖ ^ 2 * δ ^ 2 := mul_pos (sq_pos_of_pos hxpos) (sq_pos_of_pos hδ)
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (mul_nonneg (sq_nonneg ‖s‖) (sq_nonneg ‖y‖)),
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg u) 4)]
  calc |-(‖w‖ / ‖x‖) ^ 2 * lam ^ 2 * ‖u‖ ^ 2 * ‖s‖ ^ 2 - lam ^ 2 * ⟪u, w⟫_ℝ ^ 2 -
          (‖w‖ / ‖x‖) ^ 2 * ‖s‖ ^ 2 * (2 * lam * ⟪u, w⟫_ℝ + ‖w‖ ^ 2)| / (‖s‖ ^ 2 * ‖y‖ ^ 2)
      ≤ (((‖T‖ / ‖x‖) ^ 2 * lam ^ 2 * (‖x‖ ^ 2 + 1) + lam ^ 2 * ‖T‖ ^ 2 +
            (‖T‖ / ‖x‖) ^ 2 * (‖x‖ ^ 2 + 1) * (2 * |lam| * ‖T‖ + ‖T‖ ^ 2)) * ‖u‖ ^ 4) /
          (‖x‖ ^ 2 * δ ^ 2) := div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
    _ = C * ‖u‖ ^ 4 := by dsimp [C]; ring

/-- Fourth-order asymptotic identity `λ² sin² ∠(x + u, A(x + u)) - ‖(A - λ I) u‖² = O(‖u‖⁴)` for a
unit eigenvector `x` with `‖x‖ = 1` (Section 4.1). -/
theorem sin_sq_angle_map_asymptotic {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {lam : ℝ} (hlam : lam ≠ 0) {x : EuclideanSpace ℝ (Fin n)} (hxnorm : ‖x‖ = 1)
    (heig : matOp A x = lam • x) :
    (fun u ↦ lam ^ 2 * Real.sin (InnerProductGeometry.angle (x + u) (matOp A (x + u))) ^ 2 -
        ‖matOp A u - lam • u‖ ^ 2)
      =O[nhdsWithin (0 : EuclideanSpace ℝ (Fin n)) {u | ⟪x, u⟫_ℝ = 0}]
        fun u ↦ ‖u‖ ^ 4 := by
  have hx : x ≠ 0 := fun h0 ↦ by simp [h0] at hxnorm
  simpa [hxnorm] using sin_sq_angle_map_asymptotic_general hA hlam hx heig

/-- Third-order asymptotic relation `λ sin ∠(x + u, A(x + u)) - ‖(A - λ I) u‖ / ‖x‖ = O(‖u‖³)`
near a simple eigenvector `x` of an SPD matrix `A` (Section 4.1, Proposition `prop:abb-cos`). -/
theorem sin_angle_map_asymptotic_general {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hn : 2 ≤ n) {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : IsSimpleEigenpair hA.isHermitian lam x) :
    (fun u ↦ lam * Real.sin (InnerProductGeometry.angle (x + u) (matOp A (x + u))) -
        ‖matOp A u - lam • u‖ / ‖x‖)
      =O[nhdsWithin (0 : EuclideanSpace ℝ (Fin n)) {u | ⟪x, u⟫_ℝ = 0}]
        fun u ↦ ‖u‖ ^ 3 := by
  have hlam : 0 < lam := hx.pos_of_posDef hA
  have hx0 : x ≠ 0 := hx.1
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hgap : 0 < eigengapMin hA.isHermitian lam := eigengapMin_pos hA.isHermitian hn hx
  have hbigO := sin_sq_angle_map_asymptotic_general hA.isHermitian hlam.ne' hx0 hx.2.1
  rw [Asymptotics.isBigO_iff] at hbigO ⊢
  rcases hbigO with ⟨C₀, hC₀⟩
  let C₁ := max C₀ 1 * ‖x‖ / eigengapMin hA.isHermitian lam
  refine ⟨C₁, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hC₀] with u horth hu
  have horth' : ⟪x, u⟫_ℝ = 0 := horth
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg u) 4)] at hu
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg u) 3)]
  set a := lam * Real.sin (InnerProductGeometry.angle (x + u) (matOp A (x + u)))
  set b := ‖matOp A u - lam • u‖ / ‖x‖
  have ha_nonneg : 0 ≤ a := mul_nonneg hlam.le
    (Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _))
  have hb_nonneg : 0 ≤ b := div_nonneg (norm_nonneg _) hxpos.le
  have hsq_diff : |a ^ 2 - b ^ 2| ≤ max C₀ 1 * ‖u‖ ^ 4 := by
    have heq : a ^ 2 - b ^ 2 =
        lam ^ 2 * Real.sin (InnerProductGeometry.angle (x + u) (matOp A (x + u))) ^ 2 -
          (‖matOp A u - lam • u‖ / ‖x‖) ^ 2 := by
      dsimp [a, b]; ring
    rw [heq]
    exact hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  by_cases hu0 : u = 0
  · subst hu0
    have ha0 : a = 0 := by
      simp only [a, add_zero, hx.2.1, InnerProductGeometry.angle_smul_right_of_pos x x hlam,
        InnerProductGeometry.angle_self hx0, Real.sin_zero, mul_zero]
    have hb0 : b = 0 := by
      simp only [b, map_zero, zero_sub, smul_zero, neg_zero, norm_zero, zero_div]
    simp [ha0, hb0]
  · have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hb_ge : (eigengapMin hA.isHermitian lam / ‖x‖) * ‖u‖ ≤ b := by
      dsimp [b]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (eigengapMin_mul_le_norm_sub_smul hA.isHermitian hx horth')
        hxpos.le
    have hab_pos : 0 < (eigengapMin hA.isHermitian lam / ‖x‖) * ‖u‖ := by positivity
    have hab_le : (eigengapMin hA.isHermitian lam / ‖x‖) * ‖u‖ ≤ a + b := by linarith
    have hab_nonneg : 0 ≤ a + b := by linarith
    have hmul : ((eigengapMin hA.isHermitian lam / ‖x‖) * ‖u‖) * |a - b| ≤
        ((eigengapMin hA.isHermitian lam / ‖x‖) * ‖u‖) * (C₁ * ‖u‖ ^ 3) := by
      calc ((eigengapMin hA.isHermitian lam / ‖x‖) * ‖u‖) * |a - b|
          ≤ (a + b) * |a - b| := mul_le_mul_of_nonneg_right hab_le (abs_nonneg _)
        _ = |(a + b) * (a - b)| := by rw [abs_mul, abs_of_nonneg hab_nonneg]
        _ = |a ^ 2 - b ^ 2| := by ring_nf
        _ ≤ max C₀ 1 * ‖u‖ ^ 4 := hsq_diff
        _ = ((eigengapMin hA.isHermitian lam / ‖x‖) * ‖u‖) * (C₁ * ‖u‖ ^ 3) := by
          dsimp [C₁]
          field_simp [hgap.ne', hxpos.ne', hupos.ne']
    exact le_of_mul_le_mul_left hmul hab_pos

/-- Third-order asymptotic relation `λ sin ∠(x + u, A(x + u)) - ‖(A - λ I) u‖ = O(‖u‖³)` for a
unit simple eigenvector `x` with `‖x‖ = 1` (Section 4.1, Proposition `prop:abb-cos`). -/
theorem sin_angle_map_asymptotic {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hn : 2 ≤ n) {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : IsSimpleEigenpair hA.isHermitian lam x) (hxnorm : ‖x‖ = 1) :
    (fun u ↦ lam * Real.sin (InnerProductGeometry.angle (x + u) (matOp A (x + u))) -
        ‖matOp A u - lam • u‖)
      =O[nhdsWithin (0 : EuclideanSpace ℝ (Fin n)) {u | ⟪x, u⟫_ℝ = 0}]
        fun u ↦ ‖u‖ ^ 3 := by
  simpa [hxnorm] using sin_angle_map_asymptotic_general hA hn hx

/-- Proposition `prop:abb-cos` (Section 4.1): near a simple eigenvector `x` of an SPD matrix `A`,
`tan ∠(x + u, x)` is sandwiched between `(λ / γ_max) sin ∠(x + u, A(x + u)) - C tan³ ∠(x + u, x)`
and `(λ / γ_min) sin ∠(x + u, A(x + u)) + C tan³ ∠(x + u, x)` as `u → 0` with `u ⊥ x`. -/
theorem abb_cos_sandwich {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hn : 2 ≤ n)
    {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : IsSimpleEigenpair hA.isHermitian lam x) :
    ∃ C > 0, ∀ᶠ u in nhdsWithin (0 : EuclideanSpace ℝ (Fin n)) {u | ⟪x, u⟫_ℝ = 0},
      (lam / eigengapMax hA.isHermitian lam) *
          Real.sin (InnerProductGeometry.angle (x + u) (matOp A (x + u))) -
        C * Real.tan (InnerProductGeometry.angle (x + u) x) ^ 3 ≤
          Real.tan (InnerProductGeometry.angle (x + u) x) ∧
      Real.tan (InnerProductGeometry.angle (x + u) x) ≤
        (lam / eigengapMin hA.isHermitian lam) *
          Real.sin (InnerProductGeometry.angle (x + u) (matOp A (x + u))) +
        C * Real.tan (InnerProductGeometry.angle (x + u) x) ^ 3 := by
  have hx0 : x ≠ 0 := hx.1
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hgapMin : 0 < eigengapMin hA.isHermitian lam := eigengapMin_pos hA.isHermitian hn hx
  have hgapMax : 0 < eigengapMax hA.isHermitian lam :=
    lt_of_lt_of_le hgapMin (eigengapMin_le_eigengapMax hA.isHermitian hn hx)
  have hbigO := sin_angle_map_asymptotic_general hA hn hx
  rw [Asymptotics.isBigO_iff] at hbigO
  rcases hbigO with ⟨C₀, hC₀⟩
  let C₁ := max C₀ 1
  let C := max (C₁ * ‖x‖ ^ 3 / eigengapMax hA.isHermitian lam)
    (C₁ * ‖x‖ ^ 3 / eigengapMin hA.isHermitian lam)
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hC₀] with u horth hu
  have horth' : ⟪x, u⟫_ℝ = 0 := horth
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg u) 3)] at hu
  have hdiff : |lam * Real.sin (InnerProductGeometry.angle (x + u) (matOp A (x + u))) -
      ‖matOp A u - lam • u‖ / ‖x‖| ≤ C₁ * ‖u‖ ^ 3 :=
    hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have htan : Real.tan (InnerProductGeometry.angle (x + u) x) = ‖u‖ / ‖x‖ :=
    tan_angle_add_orth hx0 horth'
  have htan_nonneg : 0 ≤ Real.tan (InnerProductGeometry.angle (x + u) x) := by
    rw [htan]
    positivity
  have hu_cube : ‖u‖ ^ 3 = ‖x‖ ^ 3 * Real.tan (InnerProductGeometry.angle (x + u) x) ^ 3 := by
    rw [htan]
    field_simp [hxpos.ne']
  have h_abs := abs_le.mp hdiff
  constructor
  · have hlow1 : (‖matOp A u - lam • u‖ / ‖x‖) / eigengapMax hA.isHermitian lam ≤
        ‖u‖ / ‖x‖ := by
      rw [div_le_iff₀ hgapMax, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        ((norm_sub_smul_le_eigengapMax_mul hA.isHermitian hx horth').trans_eq (mul_comm _ _))
        hxpos.le
    have hlow2 : (lam * Real.sin (InnerProductGeometry.angle (x + u) (matOp A (x + u))) -
        C₁ * ‖u‖ ^ 3) / eigengapMax hA.isHermitian lam ≤
        (‖matOp A u - lam • u‖ / ‖x‖) / eigengapMax hA.isHermitian lam := by
      exact div_le_div_of_nonneg_right (by linarith [h_abs.2]) hgapMax.le
    calc (lam / eigengapMax hA.isHermitian lam) *
            Real.sin (InnerProductGeometry.angle (x + u) (matOp A (x + u))) -
          C * Real.tan (InnerProductGeometry.angle (x + u) x) ^ 3
        ≤ (lam * Real.sin (InnerProductGeometry.angle (x + u) (matOp A (x + u))) -
            C₁ * ‖u‖ ^ 3) / eigengapMax hA.isHermitian lam := by
          rw [hu_cube, sub_div, div_mul_eq_mul_div]
          refine sub_le_sub_left ?_ _
          calc (C₁ * (‖x‖ ^ 3 * Real.tan (InnerProductGeometry.angle (x + u) x) ^ 3)) /
                  eigengapMax hA.isHermitian lam
              = (C₁ * ‖x‖ ^ 3 / eigengapMax hA.isHermitian lam) *
                  Real.tan (InnerProductGeometry.angle (x + u) x) ^ 3 := by ring
            _ ≤ C * Real.tan (InnerProductGeometry.angle (x + u) x) ^ 3 :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg htan_nonneg 3)
      _ ≤ ‖u‖ / ‖x‖ := hlow2.trans hlow1
      _ = Real.tan (InnerProductGeometry.angle (x + u) x) := htan.symm
  · have hup1 : ‖u‖ / ‖x‖ ≤
        (‖matOp A u - lam • u‖ / ‖x‖) / eigengapMin hA.isHermitian lam := by
      rw [le_div_iff₀ hgapMin, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        ((mul_comm _ _).trans_le (eigengapMin_mul_le_norm_sub_smul hA.isHermitian hx horth'))
        hxpos.le
    have hup2 : (‖matOp A u - lam • u‖ / ‖x‖) / eigengapMin hA.isHermitian lam ≤
        (lam * Real.sin (InnerProductGeometry.angle (x + u) (matOp A (x + u))) +
          C₁ * ‖u‖ ^ 3) / eigengapMin hA.isHermitian lam := by
      exact div_le_div_of_nonneg_right (by linarith [h_abs.1]) hgapMin.le
    calc Real.tan (InnerProductGeometry.angle (x + u) x)
        = ‖u‖ / ‖x‖ := htan
      _ ≤ (lam * Real.sin (InnerProductGeometry.angle (x + u) (matOp A (x + u))) +
            C₁ * ‖u‖ ^ 3) / eigengapMin hA.isHermitian lam := hup1.trans hup2
      _ ≤ (lam / eigengapMin hA.isHermitian lam) *
            Real.sin (InnerProductGeometry.angle (x + u) (matOp A (x + u))) +
          C * Real.tan (InnerProductGeometry.angle (x + u) x) ^ 3 := by
        rw [hu_cube, add_div, div_mul_eq_mul_div]
        refine add_le_add_right ?_ _
        calc (C₁ * (‖x‖ ^ 3 * Real.tan (InnerProductGeometry.angle (x + u) x) ^ 3)) /
                eigengapMin hA.isHermitian lam
            = (C₁ * ‖x‖ ^ 3 / eigengapMin hA.isHermitian lam) *
                Real.tan (InnerProductGeometry.angle (x + u) x) ^ 3 := by ring
          _ ≤ C * Real.tan (InnerProductGeometry.angle (x + u) x) ^ 3 :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg htan_nonneg 3)

end SimpleEigenpairAndGap

section SensitivityAnalysis

variable {n : ℕ}

/-- Maximum absolute eigenvalue deviation `max_i |λ_i - λ|`
(Section 4.1, Proposition `prop:sens-bb`). -/
@[expose] noncomputable def maxEigDiff {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    [NeZero n] (lam : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ |sortedEigenvalues hA i - lam|

theorem maxEigDiff_def {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) [NeZero n] (lam : ℝ) :
    maxEigDiff hA lam =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ |sortedEigenvalues hA i - lam| := rfl

/-- Maximum weighted eigenvalue deviation `max_i |λ_i (λ_i - λ)|`
(Section 4.1, Proposition `prop:sens-bb`). -/
@[expose] noncomputable def maxEigWeightedDiff {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    [NeZero n] (lam : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    |sortedEigenvalues hA i * (sortedEigenvalues hA i - lam)|

theorem maxEigWeightedDiff_def {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) [NeZero n]
    (lam : ℝ) :
    maxEigWeightedDiff hA lam =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        |sortedEigenvalues hA i * (sortedEigenvalues hA i - lam)| := rfl

/-- Maximum TBB stepsize sensitivity factor `max_i (|λ_i - τ| |λ_i - λ|) / (|λ - τ| λ)`
(Section 4.2). -/
@[expose] noncomputable def maxTargetSensitivity {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    [NeZero n] (lam τ : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    (|sortedEigenvalues hA i - τ| * |sortedEigenvalues hA i - lam|) / (|lam - τ| * lam)

theorem maxTargetSensitivity_def {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) [NeZero n]
    (lam τ : ℝ) :
    maxTargetSensitivity hA lam τ =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        (|sortedEigenvalues hA i - τ| * |sortedEigenvalues hA i - lam|) / (|lam - τ| * lam) := rfl

private theorem maxTargetSensitivity_zero_eq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    [NeZero n] {lam : ℝ} (hlam : 0 < lam) :
    maxTargetSensitivity hA lam 0 = maxEigWeightedDiff hA lam / lam ^ 2 := by
  rw [maxTargetSensitivity_def, maxEigWeightedDiff_def]
  have h1 : ∀ i : Fin n,
      (|sortedEigenvalues hA i - 0| * |sortedEigenvalues hA i - lam|) / (|lam - 0| * lam) =
        |sortedEigenvalues hA i * (sortedEigenvalues hA i - lam)| / lam ^ 2 := by
    intro i
    rw [sub_zero, sub_zero, abs_of_pos hlam, ← abs_mul, sq]
  simp_rw [h1]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    exact div_le_div_of_nonneg_right
      (Finset.le_sup' (fun j ↦ |sortedEigenvalues hA j * (sortedEigenvalues hA j - lam)|)
        (Finset.mem_univ i))
      (sq_nonneg lam)
  · rw [div_le_iff₀ (sq_pos_of_pos hlam), Finset.sup'_le_iff]
    intro i _
    rw [← div_le_iff₀ (sq_pos_of_pos hlam)]
    exact Finset.le_sup'
      (fun j ↦ |sortedEigenvalues hA j * (sortedEigenvalues hA j - lam)| / lam ^ 2)
      (Finset.mem_univ i)

private theorem orth_spectral_decomp {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {lam : ℝ} {x u : EuclideanSpace ℝ (Fin n)} (hx : IsSimpleEigenpair hA lam x)
    (horth : ⟪x, u⟫_ℝ = 0) :
    ∃ i₀ : Fin n, ‖x‖ ^ 2 = ((sortedEigenvectorBasis hA).repr x i₀) ^ 2 ∧
      (sortedEigenvectorBasis hA).repr u i₀ = 0 ∧
      ‖u‖ ^ 2 = ∑ j ∈ Finset.univ.erase i₀, ((sortedEigenvectorBasis hA).repr u j) ^ 2 ∧
      ‖x + u‖ ^ 2 = ‖x‖ ^ 2 + ‖u‖ ^ 2 ∧
      ⟪x + u, matOp A (x + u)⟫_ℝ = lam * ‖x‖ ^ 2 + ∑ j ∈ Finset.univ.erase i₀,
        sortedEigenvalues hA j * ((sortedEigenvectorBasis hA).repr u j) ^ 2 ∧
      ⟪matOp A (x + u), matOp A (x + u)⟫_ℝ = lam ^ 2 * ‖x‖ ^ 2 + ∑ j ∈ Finset.univ.erase i₀,
        sortedEigenvalues hA j ^ 2 * ((sortedEigenvectorBasis hA).repr u j) ^ 2 := by
  rcases simpleEigenpair_coord_spec hA hx with ⟨i₀, hi₀, _, hzero, hne⟩
  have hui₀ := simpleEigenpair_orth_coord_zero hA horth hzero hne
  let b := sortedEigenvectorBasis hA
  have hx_sq : ‖x‖ ^ 2 = (b.repr x i₀) ^ 2 := by
    rw [norm_sq_eq_sum_repr_sq hA x, Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)]
    intro j _ hj; simp [hzero j hj]
  have hu_sq : ‖u‖ ^ 2 = ∑ j ∈ Finset.univ.erase i₀, (b.repr u j) ^ 2 := by
    rw [norm_sq_eq_sum_repr_sq hA u]
    change ∑ j : Fin n, (b.repr u j) ^ 2 = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hui₀]; ring
  have hxu_sq : ‖x + u‖ ^ 2 = ‖x‖ ^ 2 + ‖u‖ ^ 2 := by
    rw [norm_add_sq_real, horth]; ring
  have hrepr_add : ∀ j : Fin n, b.repr (x + u) j = b.repr x j + b.repr u j := fun j ↦ by
    simp [map_add]
  have hinner1 : ⟪x + u, matOp A (x + u)⟫_ℝ = lam * ‖x‖ ^ 2 +
      ∑ j ∈ Finset.univ.erase i₀, sortedEigenvalues hA j * (b.repr u j) ^ 2 := by
    rw [inner_matOp_eq_sum_repr_sq hA (x + u)]
    change ∑ j : Fin n, sortedEigenvalues hA j * (b.repr (x + u) j) ^ 2 = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hrepr_add i₀, hui₀, add_zero, hi₀,
      ← hx_sq]
    exact congrArg (lam * ‖x‖ ^ 2 + ·) <| Finset.sum_congr rfl fun j hj ↦ by
      rw [hrepr_add j, hzero j (Finset.ne_of_mem_erase hj), zero_add]
  have hinner2 : ⟪matOp A (x + u), matOp A (x + u)⟫_ℝ = lam ^ 2 * ‖x‖ ^ 2 +
      ∑ j ∈ Finset.univ.erase i₀, sortedEigenvalues hA j ^ 2 * (b.repr u j) ^ 2 := by
    rw [inner_matOp_self_eq_sum_repr_sq hA (x + u)]
    change ∑ j : Fin n, sortedEigenvalues hA j ^ 2 * (b.repr (x + u) j) ^ 2 = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hrepr_add i₀, hui₀, add_zero, hi₀,
      ← hx_sq]
    exact congrArg (lam ^ 2 * ‖x‖ ^ 2 + ·) <| Finset.sum_congr rfl fun j hj ↦ by
      rw [hrepr_add j, hzero j (Finset.ne_of_mem_erase hj), zero_add]
  exact ⟨i₀, hx_sq, hui₀, hu_sq, hxu_sq, hinner1, hinner2⟩

/-- Proposition `prop:sens-bb` (part 1, Section 4.1): local relative sensitivity of the quadratic
BB1 stepsize `β^{BB1}_A(x + u)` with respect to an orthogonal perturbation `u ⊥ x`. -/
theorem quadBB1Step_rel_err_bound {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : IsSimpleEigenpair hA.isHermitian lam x) :
    ∃ C > 0, ∀ᶠ u in nhdsWithin (0 : EuclideanSpace ℝ (Fin n)) {u | ⟪x, u⟫_ℝ = 0},
      |(quadBB1Step A (x + u) - lam⁻¹) / lam⁻¹| ≤
        (maxEigDiff hA.isHermitian lam / lam) *
          Real.tan (InnerProductGeometry.angle (x + u) x) ^ 2 + C * ‖u‖ ^ 4 := by
  have hlam : 0 < lam := hx.pos_of_posDef hA
  have hx0 : x ≠ 0 := hx.1
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u horth
  have horth' : ⟪x, u⟫_ℝ = 0 := horth
  rcases orth_spectral_decomp hA.isHermitian hx horth' with
    ⟨i₀, _, _, hu_sq, hxu_sq, hinner1, _⟩
  let b := sortedEigenvectorBasis hA.isHermitian
  have htail_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i₀,
      sortedEigenvalues hA.isHermitian j * (b.repr u j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (sortedEigenvalues_pos hA j).le (sq_nonneg _)
  have hden_ge : lam * ‖x‖ ^ 2 ≤ ⟪x + u, matOp A (x + u)⟫_ℝ := by linarith
  have hden_pos : 0 < ⟪x + u, matOp A (x + u)⟫_ℝ :=
    lt_of_lt_of_le (mul_pos hlam (sq_pos_of_pos hxpos)) hden_ge
  have hrel : (quadBB1Step A (x + u) - lam⁻¹) / lam⁻¹ =
      (∑ j ∈ Finset.univ.erase i₀,
        (lam - sortedEigenvalues hA.isHermitian j) * (b.repr u j) ^ 2) /
        ⟪x + u, matOp A (x + u)⟫_ℝ := by
    have hsum_diff : (‖x‖ ^ 2 + ‖u‖ ^ 2) * lam - (lam * ‖x‖ ^ 2 +
        ∑ j ∈ Finset.univ.erase i₀, sortedEigenvalues hA.isHermitian j * (b.repr u j) ^ 2) =
        ∑ j ∈ Finset.univ.erase i₀,
          (lam - sortedEigenvalues hA.isHermitian j) * (b.repr u j) ^ 2 := by
      have h1 : ‖u‖ ^ 2 * lam = ∑ j ∈ Finset.univ.erase i₀, lam * (b.repr u j) ^ 2 := by
        rw [hu_sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : ∑ j ∈ Finset.univ.erase i₀,
            (lam - sortedEigenvalues hA.isHermitian j) * (b.repr u j) ^ 2 =
          ∑ j ∈ Finset.univ.erase i₀, lam * (b.repr u j) ^ 2 -
            ∑ j ∈ Finset.univ.erase i₀,
              sortedEigenvalues hA.isHermitian j * (b.repr u j) ^ 2 := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      linarith [h1, h2]
    calc (quadBB1Step A (x + u) - lam⁻¹) / lam⁻¹
        = quadBB1Step A (x + u) * lam - 1 := by field_simp [hlam.ne']
      _ = ((‖x‖ ^ 2 + ‖u‖ ^ 2) * lam - ⟪x + u, matOp A (x + u)⟫_ℝ) /
            ⟪x + u, matOp A (x + u)⟫_ℝ := by
          rw [quadBB1Step_def, real_inner_self_eq_norm_sq, hxu_sq]
          field_simp [hden_pos.ne']
      _ = (∑ j ∈ Finset.univ.erase i₀,
            (lam - sortedEigenvalues hA.isHermitian j) * (b.repr u j) ^ 2) /
            ⟪x + u, matOp A (x + u)⟫_ℝ := by
          rw [hinner1, hsum_diff]
  have hnum_le : |∑ j ∈ Finset.univ.erase i₀,
      (lam - sortedEigenvalues hA.isHermitian j) * (b.repr u j) ^ 2| ≤
      maxEigDiff hA.isHermitian lam * ‖u‖ ^ 2 := by
    calc |∑ j ∈ Finset.univ.erase i₀,
            (lam - sortedEigenvalues hA.isHermitian j) * (b.repr u j) ^ 2|
        ≤ ∑ j ∈ Finset.univ.erase i₀,
            |(lam - sortedEigenvalues hA.isHermitian j) * (b.repr u j) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.univ.erase i₀,
            |sortedEigenvalues hA.isHermitian j - lam| * (b.repr u j) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_sub_comm, abs_of_nonneg (sq_nonneg (b.repr u j))]
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, maxEigDiff hA.isHermitian lam * (b.repr u j) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun k ↦ |sortedEigenvalues hA.isHermitian k - lam|)
              (Finset.mem_univ j)) (sq_nonneg _)
      _ = maxEigDiff hA.isHermitian lam * ‖u‖ ^ 2 := by rw [← Finset.mul_sum, hu_sq]
  have hmax_nonneg : 0 ≤ maxEigDiff hA.isHermitian lam := (abs_nonneg _).trans
    (Finset.le_sup' (fun k ↦ |sortedEigenvalues hA.isHermitian k - lam|)
      (Finset.mem_univ ⟨0, NeZero.pos n⟩))
  rw [hrel, abs_div, abs_of_pos hden_pos, tan_angle_add_orth hx0 horth', div_pow]
  calc |∑ j ∈ Finset.univ.erase i₀,
          (lam - sortedEigenvalues hA.isHermitian j) * (b.repr u j) ^ 2| /
          ⟪x + u, matOp A (x + u)⟫_ℝ
      ≤ (maxEigDiff hA.isHermitian lam * ‖u‖ ^ 2) / (lam * ‖x‖ ^ 2) :=
        div_le_div₀ (mul_nonneg hmax_nonneg (sq_nonneg ‖u‖)) hnum_le
          (mul_pos hlam (sq_pos_of_pos hxpos)) hden_ge
    _ = (maxEigDiff hA.isHermitian lam / lam) * (‖u‖ ^ 2 / ‖x‖ ^ 2) := by ring
    _ ≤ (maxEigDiff hA.isHermitian lam / lam) * (‖u‖ ^ 2 / ‖x‖ ^ 2) + 1 * ‖u‖ ^ 4 := by
        linarith [show (0 : ℝ) ≤ 1 * ‖u‖ ^ 4 by positivity]

/-- Section 4.2 sensitivity bound: for any target `τ ≠ λ`, the relative error
`|(β_A(x + u, τ) - λ⁻¹) / λ⁻¹|` satisfies
`|(β_A(x + u, τ) - λ⁻¹) / λ⁻¹| ≤ maxTargetSensitivity(A, λ, τ) tan² ∠(x + u, x) + O(‖u‖⁴)`
as `u → 0` along `{u | ⟪x, u⟫_ℝ = 0}`. -/
theorem quadTBBStep_rel_err_bound {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {lam τ : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : IsSimpleEigenpair hA.isHermitian lam x)
    (hτ : τ ≠ lam) :
    ∃ C > 0, ∀ᶠ u in nhdsWithin (0 : EuclideanSpace ℝ (Fin n)) {u | ⟪x, u⟫_ℝ = 0},
      |(quadTBBStep A (x + u) τ - lam⁻¹) / lam⁻¹| ≤
        maxTargetSensitivity hA.isHermitian lam τ *
          Real.tan (InnerProductGeometry.angle (x + u) x) ^ 2 + C * ‖u‖ ^ 4 := by
  have hlam : 0 < lam := hx.pos_of_posDef hA
  have hx0 : x ≠ 0 := hx.1
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hlamτ : |lam - τ| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hτ.symm)
  let b := sortedEigenvectorBasis hA.isHermitian
  let D₀ : ℝ := lam * (lam - τ) * ‖x‖ ^ 2
  have hD₀_abs : |D₀| = lam * |lam - τ| * ‖x‖ ^ 2 := by
    dsimp [D₀]; rw [abs_mul, abs_mul, abs_of_pos hlam, abs_of_nonneg (sq_nonneg ‖x‖)]
  have hD₀_pos : 0 < |D₀| := by rw [hD₀_abs]; positivity
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
    |sortedEigenvalues hA.isHermitian i * (sortedEigenvalues hA.isHermitian i - τ)|
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (Finset.le_sup' (fun i : Fin n ↦
    |sortedEigenvalues hA.isHermitian i * (sortedEigenvalues hA.isHermitian i - τ)|)
    (Finset.mem_univ ⟨0, NeZero.pos n⟩))
  let S_num : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
    |sortedEigenvalues hA.isHermitian i - τ| * |sortedEigenvalues hA.isHermitian i - lam|
  have hS_num_nonneg : 0 ≤ S_num := (mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans
    (Finset.le_sup' (fun i : Fin n ↦
      |sortedEigenvalues hA.isHermitian i - τ| * |sortedEigenvalues hA.isHermitian i - lam|)
      (Finset.mem_univ ⟨0, NeZero.pos n⟩))
  have hS_num_div : S_num / |D₀| = maxTargetSensitivity hA.isHermitian lam τ / ‖x‖ ^ 2 := by
    rw [hD₀_abs, maxTargetSensitivity_def]
    have h1 : ∀ i : Fin n,
        (|sortedEigenvalues hA.isHermitian i - τ| * |sortedEigenvalues hA.isHermitian i - lam|) /
          (lam * |lam - τ| * ‖x‖ ^ 2) = ((|sortedEigenvalues hA.isHermitian i - τ| *
            |sortedEigenvalues hA.isHermitian i - lam|) / (|lam - τ| * lam)) / ‖x‖ ^ 2 :=
      fun i ↦ by ring
    apply le_antisymm
    · rw [div_le_iff₀ (by positivity), Finset.sup'_le_iff]; intro i _
      rw [← div_le_iff₀ (by positivity), h1 i]
      exact div_le_div_of_nonneg_right (Finset.le_sup' (fun j : Fin n ↦
        (|sortedEigenvalues hA.isHermitian j - τ| * |sortedEigenvalues hA.isHermitian j - lam|) /
          (|lam - τ| * lam)) (Finset.mem_univ i)) (sq_nonneg ‖x‖)
    · rw [div_le_iff₀ (sq_pos_of_pos hxpos), Finset.sup'_le_iff]; intro i _
      rw [← div_le_iff₀ (sq_pos_of_pos hxpos), ← h1 i]
      exact div_le_div_of_nonneg_right (Finset.le_sup' (fun j : Fin n ↦
        |sortedEigenvalues hA.isHermitian j - τ| * |sortedEigenvalues hA.isHermitian j - lam|)
        (Finset.mem_univ i)) (by positivity)
  let C : ℝ := 2 * S_num * M / |D₀| ^ 2 + 1
  refine ⟨C, by positivity, ?_⟩
  have hev : ∀ᶠ u in nhdsWithin (0 : EuclideanSpace ℝ (Fin n)) {u | ⟪x, u⟫_ℝ = 0},
      M * ‖u‖ ^ 2 ≤ |D₀| / 2 := nhdsWithin_le_nhds <| by
    have hcont : ContinuousAt (fun u : EuclideanSpace ℝ (Fin n) ↦ M * ‖u‖ ^ 2) 0 :=
      (continuous_const.mul (continuous_norm.pow 2)).continuousAt
    exact hcont.eventually (Iic_mem_nhds (by simp [half_pos hD₀_pos]))
  filter_upwards [self_mem_nhdsWithin, hev] with u horth hu_small
  have horth' : ⟪x, u⟫_ℝ = 0 := horth
  rcases orth_spectral_decomp hA.isHermitian hx horth' with
    ⟨i₀, _, _, hu_sq, hxu_sq, hinner1, hinner2⟩
  have hsymm : ⟪matOp A (x + u), x + u⟫_ℝ = ⟪x + u, matOp A (x + u)⟫_ℝ := real_inner_comm _ _
  let R : ℝ := ∑ j ∈ Finset.univ.erase i₀,
    sortedEigenvalues hA.isHermitian j * (sortedEigenvalues hA.isHermitian j - τ) *
      (b.repr u j) ^ 2
  have hden_eq : ⟪matOp A (x + u), matOp A (x + u)⟫_ℝ - τ * ⟪matOp A (x + u), x + u⟫_ℝ =
      D₀ + R := by
    rw [hsymm, hinner2, hinner1]; dsimp [D₀, R]; rw [mul_add, Finset.mul_sum]
    have hrew : ∑ j ∈ Finset.univ.erase i₀,
          sortedEigenvalues hA.isHermitian j ^ 2 * (b.repr u j) ^ 2 -
        ∑ j ∈ Finset.univ.erase i₀, τ * (sortedEigenvalues hA.isHermitian j * (b.repr u j) ^ 2) =
        ∑ j ∈ Finset.univ.erase i₀, sortedEigenvalues hA.isHermitian j *
          (sortedEigenvalues hA.isHermitian j - τ) * (b.repr u j) ^ 2 := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith [hrew]
  have hR_le : |R| ≤ M * ‖u‖ ^ 2 := calc
    |R| ≤ ∑ j ∈ Finset.univ.erase i₀, |sortedEigenvalues hA.isHermitian j *
          (sortedEigenvalues hA.isHermitian j - τ) * (b.repr u j) ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.univ.erase i₀, |sortedEigenvalues hA.isHermitian j *
          (sortedEigenvalues hA.isHermitian j - τ)| * (b.repr u j) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (sq_nonneg (b.repr u j))]
    _ ≤ ∑ j ∈ Finset.univ.erase i₀, M * (b.repr u j) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (Finset.le_sup' (fun k : Fin n ↦
          |sortedEigenvalues hA.isHermitian k * (sortedEigenvalues hA.isHermitian k - τ)|)
          (Finset.mem_univ j)) (sq_nonneg _)
    _ = M * ‖u‖ ^ 2 := by rw [← Finset.mul_sum, hu_sq]
  have hden_abs_ge : |D₀| / 2 ≤ |D₀ + R| := by
    have htri := abs_sub_abs_le_abs_sub D₀ (-R)
    simp only [abs_neg, sub_neg_eq_add] at htri; linarith
  have hden_ne : D₀ + R ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at hden_abs_ge; linarith [half_pos hD₀_pos]
  let N : ℝ := ∑ j ∈ Finset.univ.erase i₀,
    (lam - sortedEigenvalues hA.isHermitian j) * (sortedEigenvalues hA.isHermitian j - τ) *
      (b.repr u j) ^ 2
  have hrel : (quadTBBStep A (x + u) τ - lam⁻¹) / lam⁻¹ = N / (D₀ + R) := by
    rw [quadTBBStep_eq_shifted_quad, hden_eq, real_inner_self_eq_norm_sq, hxu_sq, hinner1]
    field_simp [hlam.ne', hden_ne]; dsimp [D₀, N, R]
    have h1 : lam * ∑ j ∈ Finset.univ.erase i₀,
          sortedEigenvalues hA.isHermitian j * (b.repr u j) ^ 2 - lam * (τ * ‖u‖ ^ 2) -
        ∑ j ∈ Finset.univ.erase i₀, sortedEigenvalues hA.isHermitian j *
          (sortedEigenvalues hA.isHermitian j - τ) * (b.repr u j) ^ 2 =
        ∑ j ∈ Finset.univ.erase i₀, (lam - sortedEigenvalues hA.isHermitian j) *
          (sortedEigenvalues hA.isHermitian j - τ) * (b.repr u j) ^ 2 := by
      rw [hu_sq, ← mul_assoc lam τ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith [h1]
  have hN_le : |N| ≤ S_num * ‖u‖ ^ 2 := calc
    |N| ≤ ∑ j ∈ Finset.univ.erase i₀, |(lam - sortedEigenvalues hA.isHermitian j) *
          (sortedEigenvalues hA.isHermitian j - τ) * (b.repr u j) ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.univ.erase i₀, (|sortedEigenvalues hA.isHermitian j - τ| *
          |sortedEigenvalues hA.isHermitian j - lam|) * (b.repr u j) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_mul, abs_sub_comm lam,
            mul_comm |sortedEigenvalues hA.isHermitian j - lam|,
            abs_of_nonneg (sq_nonneg (b.repr u j))]
    _ ≤ ∑ j ∈ Finset.univ.erase i₀, S_num * (b.repr u j) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (Finset.le_sup' (fun k : Fin n ↦
          |sortedEigenvalues hA.isHermitian k - τ| * |sortedEigenvalues hA.isHermitian k - lam|)
          (Finset.mem_univ j)) (sq_nonneg _)
    _ = S_num * ‖u‖ ^ 2 := by rw [← Finset.mul_sum, hu_sq]
  have hinv_diff : 1 / |D₀ + R| ≤ 1 / |D₀| + 2 * M * ‖u‖ ^ 2 / |D₀| ^ 2 := by
    have hden_abs_pos : 0 < |D₀ + R| := lt_of_lt_of_le (half_pos hD₀_pos) hden_abs_ge
    have hstep : 1 / |D₀ + R| - 1 / |D₀| = (|D₀| - |D₀ + R|) / (|D₀| * |D₀ + R|) := by
      field_simp [hD₀_pos.ne', hden_abs_pos.ne']
    have hsub_le : |D₀| - |D₀ + R| ≤ M * ‖u‖ ^ 2 := by
      have htri := abs_sub_abs_le_abs_sub D₀ (-R)
      simp only [abs_neg, sub_neg_eq_add] at htri; linarith
    have hprod_ge : |D₀| ^ 2 / 2 ≤ |D₀| * |D₀ + R| := by nlinarith [hD₀_pos, hden_abs_ge]
    have hfrac : (|D₀| - |D₀ + R|) / (|D₀| * |D₀ + R|) ≤ (M * ‖u‖ ^ 2) / (|D₀| ^ 2 / 2) :=
      div_le_div₀ (mul_nonneg hM_nonneg (sq_nonneg ‖u‖)) hsub_le (by positivity) hprod_ge
    have hrew2 : (M * ‖u‖ ^ 2) / (|D₀| ^ 2 / 2) = 2 * M * ‖u‖ ^ 2 / |D₀| ^ 2 := by ring
    linarith
  rw [hrel, abs_div, tan_angle_add_orth hx0 horth', div_pow]
  calc |N| / |D₀ + R| = |N| * (1 / |D₀ + R|) := by ring
    _ ≤ (S_num * ‖u‖ ^ 2) * (1 / |D₀| + 2 * M * ‖u‖ ^ 2 / |D₀| ^ 2) :=
        mul_le_mul hN_le hinv_diff (by positivity) (mul_nonneg hS_num_nonneg (sq_nonneg ‖u‖))
    _ = (S_num / |D₀|) * ‖u‖ ^ 2 + (2 * S_num * M / |D₀| ^ 2) * ‖u‖ ^ 4 := by ring
    _ = maxTargetSensitivity hA.isHermitian lam τ * (‖u‖ ^ 2 / ‖x‖ ^ 2) +
          (2 * S_num * M / |D₀| ^ 2) * ‖u‖ ^ 4 := by rw [hS_num_div]; ring
    _ ≤ maxTargetSensitivity hA.isHermitian lam τ * (‖u‖ ^ 2 / ‖x‖ ^ 2) + C * ‖u‖ ^ 4 := by
        dsimp [C]; nlinarith [show (0 : ℝ) ≤ ‖u‖ ^ 4 by positivity]

/-- Proposition `prop:sens-bb` (part 2, Section 4.1): local relative sensitivity of the quadratic
BB2 stepsize `β^{BB2}_A(x + u)` with respect to an orthogonal perturbation `u ⊥ x`, obtained from
`quadTBBStep_rel_err_bound` at `τ = 0`. -/
theorem quadBB2Step_rel_err_bound {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : IsSimpleEigenpair hA.isHermitian lam x) :
    ∃ C > 0, ∀ᶠ u in nhdsWithin (0 : EuclideanSpace ℝ (Fin n)) {u | ⟪x, u⟫_ℝ = 0},
      |(quadBB2Step A (x + u) - lam⁻¹) / lam⁻¹| ≤
        (maxEigWeightedDiff hA.isHermitian lam / lam ^ 2) *
          Real.tan (InnerProductGeometry.angle (x + u) x) ^ 2 + C * ‖u‖ ^ 4 := by
  have hlam : 0 < lam := hx.pos_of_posDef hA
  have h0 := quadTBBStep_rel_err_bound hA (τ := 0) hx hlam.ne
  simpa only [quadTBBStep_zero, maxTargetSensitivity_zero_eq hA.isHermitian hlam] using h0

/-- Limiting behavior of the TBB shift factor `|a - τ| / |b - τ| → 1` as `τ → +∞`
(Section 4.2). -/
theorem tendsto_abs_sub_div_abs_sub_atTop (a b : ℝ) :
    Tendsto (fun τ : ℝ ↦ |a - τ| / |b - τ|) atTop (nhds 1) := by
  have hev : ∀ᶠ τ : ℝ in atTop, |a - τ| / |b - τ| = (1 - a * τ⁻¹) / (1 - b * τ⁻¹) := by
    filter_upwards [eventually_gt_atTop a, eventually_gt_atTop b, eventually_gt_atTop (0 : ℝ)]
      with τ ha hb h0
    have hbτ : b - τ ≠ 0 := (sub_neg.mpr hb).ne
    rw [abs_of_neg (sub_neg.mpr ha), abs_of_neg (sub_neg.mpr hb)]
    field_simp [h0.ne', hbτ]; ring
  rw [tendsto_congr' hev]
  have hnum : Tendsto (fun τ : ℝ ↦ 1 - a * τ⁻¹) atTop (nhds 1) := by
    simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := a)).mul tendsto_inv_atTop_zero)
  have hden : Tendsto (fun τ : ℝ ↦ 1 - b * τ⁻¹) atTop (nhds 1) := by
    simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := b)).mul tendsto_inv_atTop_zero)
  have hdiv : Tendsto (fun τ : ℝ ↦ (1 - a * τ⁻¹) / (1 - b * τ⁻¹)) atTop (nhds (1 / 1)) :=
    hnum.div hden one_ne_zero
  simpa only [div_one] using hdiv

/-- Limiting behavior of the TBB shift factor `|a - τ| / |b - τ| → 1` as `τ → -∞`
(Section 4.2). -/
theorem tendsto_abs_sub_div_abs_sub_atBot (a b : ℝ) :
    Tendsto (fun τ : ℝ ↦ |a - τ| / |b - τ|) atBot (nhds 1) := by
  have hev : ∀ᶠ τ : ℝ in atBot, |a - τ| / |b - τ| = (a * τ⁻¹ - 1) / (b * τ⁻¹ - 1) := by
    filter_upwards [eventually_lt_atBot a, eventually_lt_atBot b, eventually_lt_atBot (0 : ℝ)]
      with τ ha hb h0
    have hbτ : b - τ ≠ 0 := (sub_pos.mpr hb).ne'
    have hden_ne : b * τ⁻¹ - 1 ≠ 0 := fun h0' ↦ by
      have hbt : b * τ⁻¹ = 1 := sub_eq_zero.mp h0'
      have : b = τ := calc b = b * (τ⁻¹ * τ) := by rw [inv_mul_cancel₀ h0.ne, mul_one]
        _ = (b * τ⁻¹) * τ := by ring
        _ = τ := by rw [hbt, one_mul]
      exact hb.ne' this
    rw [abs_of_pos (sub_pos.mpr ha), abs_of_pos (sub_pos.mpr hb)]; field_simp [h0.ne, hbτ, hden_ne]
  rw [tendsto_congr' hev]
  have hnum : Tendsto (fun τ : ℝ ↦ a * τ⁻¹ - 1) atBot (nhds (-1)) := by
    simpa only [mul_zero, zero_sub] using
      ((tendsto_const_nhds (x := a)).mul tendsto_inv_atBot_zero).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
  have hden : Tendsto (fun τ : ℝ ↦ b * τ⁻¹ - 1) atBot (nhds (-1)) := by
    simpa only [mul_zero, zero_sub] using
      ((tendsto_const_nhds (x := b)).mul tendsto_inv_atBot_zero).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
  have hdiv : Tendsto (fun τ : ℝ ↦ (a * τ⁻¹ - 1) / (b * τ⁻¹ - 1))
      atBot (nhds ((-1) / (-1))) :=
    hnum.div hden (by norm_num : (-1 : ℝ) ≠ 0)
  simpa only [div_self (by norm_num : (-1 : ℝ) ≠ 0)] using hdiv

/-- Limiting behavior of the TBB shift factor `|a - τ| / |b - τ| → |a| / |b|` as `τ → 0` for
`b ≠ 0` (Section 4.2). -/
theorem tendsto_abs_sub_div_abs_sub_zero (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    Tendsto (fun τ : ℝ ↦ |a - τ| / |b - τ|) (nhds 0) (nhds (|a| / |b|)) := by
  have hnum : Tendsto (fun τ : ℝ ↦ |a - τ|) (nhds 0) (nhds |a|) := by
    have hcont : Continuous (fun τ : ℝ ↦ |a - τ|) := (continuous_const.sub continuous_id).abs
    simpa only [sub_zero] using hcont.continuousAt (x := (0 : ℝ)) |>.tendsto
  have hden : Tendsto (fun τ : ℝ ↦ |b - τ|) (nhds 0) (nhds |b|) := by
    have hcont : Continuous (fun τ : ℝ ↦ |b - τ|) := (continuous_const.sub continuous_id).abs
    simpa only [sub_zero] using hcont.continuousAt (x := (0 : ℝ)) |>.tendsto
  exact hnum.div hden (abs_ne_zero.mpr hb)

/-- Comparison of the BB2 and BB1 sensitivity prefactors in Proposition `prop:sens-bb`:
`max_i |λ_i (λ_i - λ)| / λ² ≤ (λₙ / λ) · (max_i |λ_i - λ| / λ)` (Section 4.1). -/
theorem maxEigWeightedDiff_div_sq_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {lam : ℝ} (hlam : 0 < lam) :
    maxEigWeightedDiff hA.isHermitian lam / lam ^ 2 ≤
      (lambdaMax hA / lam) * (maxEigDiff hA.isHermitian lam / lam) := by
  have hmax_pos : 0 < lambdaMax hA := lambdaMax_pos hA
  have hsup_le : maxEigWeightedDiff hA.isHermitian lam ≤
      lambdaMax hA * maxEigDiff hA.isHermitian lam := by
    rw [maxEigWeightedDiff_def, Finset.sup'_le_iff]
    intro i _
    have hi_pos : 0 < sortedEigenvalues hA.isHermitian i := sortedEigenvalues_pos hA i
    have hi_le : sortedEigenvalues hA.isHermitian i ≤ lambdaMax hA :=
      sortedEigenvalues_le_lambdaMax hA i
    have hdiff_le : |sortedEigenvalues hA.isHermitian i - lam| ≤ maxEigDiff hA.isHermitian lam :=
      Finset.le_sup' (fun j ↦ |sortedEigenvalues hA.isHermitian j - lam|) (Finset.mem_univ i)
    rw [abs_mul, abs_of_pos hi_pos]
    exact mul_le_mul hi_le hdiff_le (abs_nonneg _) hmax_pos.le
  calc
    maxEigWeightedDiff hA.isHermitian lam / lam ^ 2
        ≤ (lambdaMax hA * maxEigDiff hA.isHermitian lam) / lam ^ 2 :=
      div_le_div_of_nonneg_right hsup_le (sq_nonneg lam)
    _ = (lambdaMax hA / lam) * (maxEigDiff hA.isHermitian lam / lam) := by
      field_simp [hlam.ne']

private lemma tendsto_finset_univ_sup' [NeZero n] {α : Type*} {F : Filter α}
    (f : Fin n → α → ℝ) (L : Fin n → ℝ) (hlim : ∀ i, Tendsto (f i) F (nhds (L i))) :
    Tendsto (fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i x)) F
      (nhds (Finset.univ.sup' Finset.univ_nonempty L)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev : ∀ᶠ x in F, ∀ i : Fin n, dist (f i x) (L i) < ε :=
    eventually_all.mpr fun i ↦ (Metric.tendsto_nhds.mp (hlim i)) ε hε
  refine hev.mono fun x hx ↦ ?_
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hsup : Finset.univ.sup' Finset.univ_nonempty L <
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i x) + ε := by
      rw [Finset.sup'_lt_iff]
      intro i _
      have hi := (abs_lt.mp (by simpa [Real.dist_eq] using hx i)).1
      have hle := Finset.le_sup' (fun j ↦ f j x) (Finset.mem_univ i)
      linarith
    linarith
  · have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i x) <
        Finset.univ.sup' Finset.univ_nonempty L + ε := by
      rw [Finset.sup'_lt_iff]
      intro i _
      have hi := (abs_lt.mp (by simpa [Real.dist_eq] using hx i)).2
      have hle := Finset.le_sup' L (Finset.mem_univ i)
      linarith
    linarith

private theorem maxEigDiff_div_eq_sup' {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    [NeZero n] {lam : ℝ} (hlam : 0 < lam) :
    maxEigDiff hA lam / lam =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ |sortedEigenvalues hA i - lam| / lam := by
  rw [maxEigDiff_def]
  apply le_antisymm
  · rw [div_le_iff₀ hlam, Finset.sup'_le_iff]
    intro i _
    rw [← div_le_iff₀ hlam]
    exact Finset.le_sup' (fun j ↦ |sortedEigenvalues hA j - lam| / lam) (Finset.mem_univ i)
  · rw [Finset.sup'_le_iff]
    intro i _
    exact div_le_div_of_nonneg_right
      (Finset.le_sup' (fun j ↦ |sortedEigenvalues hA j - lam|) (Finset.mem_univ i)) hlam.le

private theorem tendsto_maxTargetSensitivity_of {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) [NeZero n] (lam : ℝ) {F : Filter ℝ} {c : Fin n → ℝ}
    (hc : ∀ i : Fin n,
      Tendsto (fun τ : ℝ ↦ |sortedEigenvalues hA i - τ| / |lam - τ|) F (nhds (c i))) :
    Tendsto (maxTargetSensitivity hA lam) F
      (nhds (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        c i * (|sortedEigenvalues hA i - lam| / lam))) := by
  have hdef : maxTargetSensitivity hA lam = fun τ : ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        (|sortedEigenvalues hA i - τ| * |sortedEigenvalues hA i - lam|) / (|lam - τ| * lam) :=
    funext (maxTargetSensitivity_def hA lam)
  rw [hdef]
  refine tendsto_finset_univ_sup' _ _ fun i ↦ ?_
  have hrew : (fun τ : ℝ ↦ (|sortedEigenvalues hA i - τ| * |sortedEigenvalues hA i - lam|) /
        (|lam - τ| * lam)) =
      fun τ : ℝ ↦ (|sortedEigenvalues hA i - τ| / |lam - τ|) *
        (|sortedEigenvalues hA i - lam| / lam) := by
    funext τ; ring
  rw [hrew]
  exact (hc i).mul_const (|sortedEigenvalues hA i - lam| / lam)

/-- As `τ → +∞`, the TBB sensitivity prefactor converges to the BB1 sensitivity prefactor
`max_i |λ_i - λ| / λ` (Section 4.2). -/
theorem tendsto_maxTargetSensitivity_atTop {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    [NeZero n] {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (maxTargetSensitivity hA lam) atTop (nhds (maxEigDiff hA lam / lam)) := by
  rw [maxEigDiff_div_eq_sup' hA hlam]
  simpa using tendsto_maxTargetSensitivity_of hA lam fun i ↦
    tendsto_abs_sub_div_abs_sub_atTop (sortedEigenvalues hA i) lam

/-- As `τ → -∞`, the TBB sensitivity prefactor converges to the BB1 sensitivity prefactor
`max_i |λ_i - λ| / λ` (Section 4.2). -/
theorem tendsto_maxTargetSensitivity_atBot {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    [NeZero n] {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (maxTargetSensitivity hA lam) atBot (nhds (maxEigDiff hA lam / lam)) := by
  rw [maxEigDiff_div_eq_sup' hA hlam]
  simpa using tendsto_maxTargetSensitivity_of hA lam fun i ↦
    tendsto_abs_sub_div_abs_sub_atBot (sortedEigenvalues hA i) lam

/-- As `τ → 0`, the TBB sensitivity prefactor converges to the BB2 sensitivity prefactor
`max_i |λ_i (λ_i - λ)| / λ²` (Section 4.2). -/
theorem tendsto_maxTargetSensitivity_zero {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    [NeZero n] {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (maxTargetSensitivity hA lam) (nhds 0)
      (nhds (maxEigWeightedDiff hA lam / lam ^ 2)) := by
  rw [← maxTargetSensitivity_zero_eq hA hlam, maxTargetSensitivity_def]
  convert tendsto_maxTargetSensitivity_of hA lam fun i ↦
    tendsto_abs_sub_div_abs_sub_zero (sortedEigenvalues hA i) hlam.ne' using 2
  congr 1
  funext i
  rw [sub_zero, sub_zero]
  ring

end SensitivityAnalysis

section UnrestrictedNeighborhoodSensitivity

variable {n : ℕ}

private theorem quadTBBStep_smul_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : c ≠ 0) (τ : ℝ) :
    quadTBBStep A (c • v) τ = quadTBBStep A v τ := by
  have hsub : matOp A (c • v) - τ • (c • v) = c • (matOp A v - τ • v) := by
    rw [map_smul, smul_sub, smul_comm τ c v]
  rw [quadTBBStep_def, quadTBBStep_def, hsub, map_smul, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc, ← mul_assoc]
  exact mul_div_mul_left _ _ (mul_ne_zero hc hc)

private theorem quadBB1Step_smul_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : c ≠ 0) :
    quadBB1Step A (c • v) = quadBB1Step A v := by
  rw [quadBB1Step_def, quadBB1Step_def, map_smul, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc, ← mul_assoc]
  exact mul_div_mul_left _ _ (mul_ne_zero hc hc)

private theorem quadBB2Step_smul_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : c ≠ 0) :
    quadBB2Step A (c • v) = quadBB2Step A v := by
  rw [quadBB2Step_def, quadBB2Step_def, map_smul, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc, ← mul_assoc]
  exact mul_div_mul_left _ _ (mul_ne_zero hc hc)

private theorem angle_map_smul_of_pos (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : 0 < c) :
    InnerProductGeometry.angle (c • v) (matOp A (c • v)) =
      InnerProductGeometry.angle v (matOp A v) := by
  rw [map_smul, InnerProductGeometry.angle_smul_left_of_pos _ _ hc,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hc]

private theorem orthProj_eventually_and_tendsto {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    let c : EuclideanSpace ℝ (Fin n) → ℝ := fun s ↦ ⟪x, s⟫_ℝ / ⟪x, x⟫_ℝ
    let u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun s ↦ (c s)⁻¹ • s - x
    (∀ᶠ s in nhds x,
      0 < c s ∧ s = c s • (x + u s) ∧ ⟪x, u s⟫_ℝ = 0 ∧ ‖u s‖ ≤ 4 * ‖s - x‖) ∧
      Tendsto u (nhds x) (nhdsWithin 0 {u | ⟪x, u⟫_ℝ = 0}) := by
  intro c u
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hxx : 0 < ⟪x, x⟫_ℝ := real_inner_self_pos.mpr hx
  have hc_cont : ContinuousAt c x :=
    ((continuous_const.inner continuous_id).div_const ⟪x, x⟫_ℝ).continuousAt
  have hcx : c x = 1 := div_self hxx.ne'
  have hc_lim : Tendsto c (nhds x) (nhds 1) := by
    simpa [hcx] using hc_cont.tendsto
  have hc_half : ∀ᶠ s in nhds x, (1 / 2 : ℝ) ≤ c s :=
    hc_lim.eventually (Ici_mem_nhds (by norm_num))
  have hev : ∀ᶠ s in nhds x,
      0 < c s ∧ s = c s • (x + u s) ∧ ‖u s‖ ≤ 4 * ‖s - x‖ := by
    filter_upwards [hc_half] with s hs
    have hc_pos : 0 < c s := lt_of_lt_of_le (by norm_num) hs
    have hcs_eq : s = c s • (x + u s) := by
      dsimp [u]
      rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
    have hu_eq : u s = (c s)⁻¹ • ((s - x) - (c s - 1) • x) := by
      dsimp [u]
      simp only [smul_sub, sub_smul, one_smul, smul_smul, inv_mul_cancel₀ hc_pos.ne']
      abel
    have hcoeff_le : |c s - 1| ≤ ‖s - x‖ / ‖x‖ := by
      have hdiff : c s - 1 = ⟪x, s - x⟫_ℝ / ‖x‖ ^ 2 := by
        dsimp [c]
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
        field_simp [hxpos.ne']
      rw [hdiff, abs_div, abs_of_pos (sq_pos_of_pos hxpos)]
      calc
        |⟪x, s - x⟫_ℝ| / ‖x‖ ^ 2
            ≤ (‖x‖ * ‖s - x‖) / ‖x‖ ^ 2 :=
          div_le_div_of_nonneg_right (abs_real_inner_le_norm x (s - x)) (sq_nonneg _)
        _ = ‖s - x‖ / ‖x‖ := by field_simp [hxpos.ne']
    have hsmul_le : ‖(c s - 1) • x‖ ≤ ‖s - x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        |c s - 1| * ‖x‖ ≤ (‖s - x‖ / ‖x‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right hcoeff_le hxpos.le
        _ = ‖s - x‖ := div_mul_cancel₀ _ hxpos.ne'
    have hdiff_le : ‖(s - x) - (c s - 1) • x‖ ≤ 2 * ‖s - x‖ := by
      calc
        ‖(s - x) - (c s - 1) • x‖
            ≤ ‖s - x‖ + ‖(c s - 1) • x‖ := norm_sub_le _ _
        _ ≤ ‖s - x‖ + ‖s - x‖ := by linarith
        _ = 2 * ‖s - x‖ := by ring
    have hinv_le : |(c s)⁻¹| ≤ 2 := by
      rw [abs_of_pos (inv_pos.mpr hc_pos)]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hu_le : ‖u s‖ ≤ 4 * ‖s - x‖ := by
      rw [hu_eq, norm_smul, Real.norm_eq_abs]
      calc
        |(c s)⁻¹| * ‖(s - x) - (c s - 1) • x‖
            ≤ 2 * (2 * ‖s - x‖) := mul_le_mul hinv_le hdiff_le (norm_nonneg _) (by norm_num)
        _ = 4 * ‖s - x‖ := by ring
    exact ⟨hc_pos, hcs_eq, hu_le⟩
  have hev_full : ∀ᶠ s in nhds x,
      0 < c s ∧ s = c s • (x + u s) ∧ ⟪x, u s⟫_ℝ = 0 ∧ ‖u s‖ ≤ 4 * ‖s - x‖ := by
    refine hev.mono fun s hs ↦ ?_
    refine ⟨hs.1, hs.2.1, ?_, hs.2.2⟩
    dsimp [u]
    rw [inner_sub_right, real_inner_smul_right]
    have hxs_eq : ⟪x, s⟫_ℝ = c s * ⟪x, x⟫_ℝ := by
      dsimp [c]
      exact (div_mul_cancel₀ _ hxx.ne').symm
    rw [hxs_eq, ← mul_assoc, inv_mul_cancel₀ hs.1.ne', one_mul, sub_self]
  refine ⟨hev_full, tendsto_nhdsWithin_iff.mpr ⟨?_, hev_full.mono fun s hs ↦ hs.2.2.1⟩⟩
  have hlim4 : Tendsto (fun s : EuclideanSpace ℝ (Fin n) ↦ 4 * ‖s - x‖) (nhds x) (nhds 0) := by
    have h0 : ContinuousAt (fun s : EuclideanSpace ℝ (Fin n) ↦ 4 * ‖s - x‖) x :=
      (continuous_const.mul (continuous_id.sub continuous_const).norm).continuousAt
    simpa using h0.tendsto
  exact squeeze_zero_norm' (hev_full.mono fun s hs ↦ hs.2.2.2) hlim4

/-- Unrestricted neighborhood form of Proposition `prop:abb-cos` (Section 4.1): near a simple
eigenvector `x` of an SPD matrix `A`, the angle sandwich holds for all `s` in `nhds x` without
restricting `s` to the affine hyperplane `{x + u | ⟪x, u⟫ = 0}`. -/
theorem abb_cos_sandwich_nhds {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hn : 2 ≤ n)
    {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : IsSimpleEigenpair hA.isHermitian lam x) :
    ∃ C > 0, ∀ᶠ s in nhds x,
      (lam / eigengapMax hA.isHermitian lam) *
          Real.sin (InnerProductGeometry.angle s (matOp A s)) -
        C * Real.tan (InnerProductGeometry.angle s x) ^ 3 ≤
          Real.tan (InnerProductGeometry.angle s x) ∧
      Real.tan (InnerProductGeometry.angle s x) ≤
        (lam / eigengapMin hA.isHermitian lam) *
          Real.sin (InnerProductGeometry.angle s (matOp A s)) +
        C * Real.tan (InnerProductGeometry.angle s x) ^ 3 := by
  rcases abb_cos_sandwich hA hn hx with ⟨C, hC, hev⟩
  rcases orthProj_eventually_and_tendsto hx.1 with ⟨hev_proj, hu_tendsto⟩
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev_proj, hu_tendsto.eventually hev] with s hs hs_orth
  rcases hs with ⟨hc_pos, hcs_eq, _, _⟩
  have h1 : InnerProductGeometry.angle s (matOp A s) =
      InnerProductGeometry.angle (x + ((⟪x, s⟫_ℝ / ⟪x, x⟫_ℝ)⁻¹ • s - x))
        (matOp A (x + ((⟪x, s⟫_ℝ / ⟪x, x⟫_ℝ)⁻¹ • s - x))) := by
    conv_lhs => rw [hcs_eq]
    exact angle_map_smul_of_pos A _ hc_pos
  have h2 : InnerProductGeometry.angle s x =
      InnerProductGeometry.angle (x + ((⟪x, s⟫_ℝ / ⟪x, x⟫_ℝ)⁻¹ • s - x)) x := by
    conv_lhs => rw [hcs_eq]
    exact InnerProductGeometry.angle_smul_left_of_pos _ _ hc_pos
  rwa [h1, h2]

/-- Unrestricted neighborhood form of Section 4.2 TBB local sensitivity: for `τ ≠ λ`,
`|(β_A(s, τ) - λ⁻¹) / λ⁻¹| ≤ maxTargetSensitivity(A, λ, τ) tan² ∠(s, x) + O(tan⁴ ∠(s, x))`
for all `s` in `nhds x`. -/
theorem quadTBBStep_rel_err_bound_nhds {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {lam τ : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : IsSimpleEigenpair hA.isHermitian lam x)
    (hτ : τ ≠ lam) :
    ∃ C > 0, ∀ᶠ s in nhds x,
      |(quadTBBStep A s τ - lam⁻¹) / lam⁻¹| ≤
        maxTargetSensitivity hA.isHermitian lam τ *
          Real.tan (InnerProductGeometry.angle s x) ^ 2 +
        C * Real.tan (InnerProductGeometry.angle s x) ^ 4 := by
  rcases quadTBBStep_rel_err_bound hA hx hτ with ⟨C, hC, hev⟩
  rcases orthProj_eventually_and_tendsto hx.1 with ⟨hev_proj, hu_tendsto⟩
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx.1
  refine ⟨C * ‖x‖ ^ 4, by positivity, ?_⟩
  filter_upwards [hev_proj, hu_tendsto.eventually hev] with s hs hs_orth
  rcases hs with ⟨hc_pos, hcs_eq, horth_u, _⟩
  have hstep : quadTBBStep A s τ =
      quadTBBStep A (x + ((⟪x, s⟫_ℝ / ⟪x, x⟫_ℝ)⁻¹ • s - x)) τ := by
    conv_lhs => rw [hcs_eq]
    exact quadTBBStep_smul_eq A _ hc_pos.ne' τ
  have hang : InnerProductGeometry.angle s x =
      InnerProductGeometry.angle (x + ((⟪x, s⟫_ℝ / ⟪x, x⟫_ℝ)⁻¹ • s - x)) x := by
    conv_lhs => rw [hcs_eq]
    exact InnerProductGeometry.angle_smul_left_of_pos _ _ hc_pos
  have htan : Real.tan (InnerProductGeometry.angle s x) =
      ‖(⟪x, s⟫_ℝ / ⟪x, x⟫_ℝ)⁻¹ • s - x‖ / ‖x‖ := by
    rw [hang]
    exact tan_angle_add_orth hx.1 horth_u
  have hrem : C * ‖(⟪x, s⟫_ℝ / ⟪x, x⟫_ℝ)⁻¹ • s - x‖ ^ 4 =
      C * ‖x‖ ^ 4 * Real.tan (InnerProductGeometry.angle s x) ^ 4 := by
    rw [htan, div_pow]
    field_simp [hxpos.ne']
  rw [← hstep, ← hang, hrem] at hs_orth
  exact hs_orth

/-- Unrestricted neighborhood form of Proposition `prop:sens-bb` (part 1, Section 4.1) for
`β^{BB1}_A(s)` over `s` in `nhds x`. -/
theorem quadBB1Step_rel_err_bound_nhds {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : IsSimpleEigenpair hA.isHermitian lam x) :
    ∃ C > 0, ∀ᶠ s in nhds x,
      |(quadBB1Step A s - lam⁻¹) / lam⁻¹| ≤
        (maxEigDiff hA.isHermitian lam / lam) *
          Real.tan (InnerProductGeometry.angle s x) ^ 2 +
        C * Real.tan (InnerProductGeometry.angle s x) ^ 4 := by
  rcases quadBB1Step_rel_err_bound hA hx with ⟨C, hC, hev⟩
  rcases orthProj_eventually_and_tendsto hx.1 with ⟨hev_proj, hu_tendsto⟩
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx.1
  refine ⟨C * ‖x‖ ^ 4, by positivity, ?_⟩
  filter_upwards [hev_proj, hu_tendsto.eventually hev] with s hs hs_orth
  rcases hs with ⟨hc_pos, hcs_eq, horth_u, _⟩
  have hstep : quadBB1Step A s =
      quadBB1Step A (x + ((⟪x, s⟫_ℝ / ⟪x, x⟫_ℝ)⁻¹ • s - x)) := by
    conv_lhs => rw [hcs_eq]
    exact quadBB1Step_smul_eq A _ hc_pos.ne'
  have hang : InnerProductGeometry.angle s x =
      InnerProductGeometry.angle (x + ((⟪x, s⟫_ℝ / ⟪x, x⟫_ℝ)⁻¹ • s - x)) x := by
    conv_lhs => rw [hcs_eq]
    exact InnerProductGeometry.angle_smul_left_of_pos _ _ hc_pos
  have htan : Real.tan (InnerProductGeometry.angle s x) =
      ‖(⟪x, s⟫_ℝ / ⟪x, x⟫_ℝ)⁻¹ • s - x‖ / ‖x‖ := by
    rw [hang]
    exact tan_angle_add_orth hx.1 horth_u
  have hrem : C * ‖(⟪x, s⟫_ℝ / ⟪x, x⟫_ℝ)⁻¹ • s - x‖ ^ 4 =
      C * ‖x‖ ^ 4 * Real.tan (InnerProductGeometry.angle s x) ^ 4 := by
    rw [htan, div_pow]
    field_simp [hxpos.ne']
  rw [← hstep, ← hang, hrem] at hs_orth
  exact hs_orth

/-- Unrestricted neighborhood form of Proposition `prop:sens-bb` (part 2, Section 4.1) for
`β^{BB2}_A(s)` over `s` in `nhds x`. -/
theorem quadBB2Step_rel_err_bound_nhds {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : IsSimpleEigenpair hA.isHermitian lam x) :
    ∃ C > 0, ∀ᶠ s in nhds x,
      |(quadBB2Step A s - lam⁻¹) / lam⁻¹| ≤
        (maxEigWeightedDiff hA.isHermitian lam / lam ^ 2) *
          Real.tan (InnerProductGeometry.angle s x) ^ 2 +
        C * Real.tan (InnerProductGeometry.angle s x) ^ 4 := by
  have hlam : 0 < lam := hx.pos_of_posDef hA
  have h0 := quadTBBStep_rel_err_bound_nhds hA (τ := 0) hx hlam.ne
  simpa only [quadTBBStep_zero, maxTargetSensitivity_zero_eq hA.isHermitian hlam] using h0

end UnrestrictedNeighborhoodSensitivity

end Papers.arxiv_2202_10213

end
