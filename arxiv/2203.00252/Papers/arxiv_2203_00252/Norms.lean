module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Jiang, Lieven Vandenberghe, "Bregman
   three-operator splitting methods", arXiv:2203.00252 (v1), https://arxiv.org/abs/2203.00252,
   DOI: https://doi.org/10.1007/s10957-022-02125-9. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.NormedConvexDuality
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Dual-Norm Pairs and Induced Operator Norm `(e-norm)`

Section 5.1 norm infrastructure for *"Bregman three-operator splitting methods"*
(`arXiv:2203.00252`):

* Triangle inequality, definiteness, and finite-dimensional Lipschitz and coercivity bounds for
  `TauCeti.IsDualNormPair`.
* Induced operator norm `dualPairOpNorm` `(e-norm)` for a linear map `A : E →L[ℝ] F` between paired
  normed spaces, its dual-norm bounds on `A u` and `Aᵀ v`, equality with `‖A‖` in the Euclidean
  case, and equivalence with all three supremum formulas in `(e-norm)`.
-/

public section

noncomputable section

open Filter Set Topology
open TauCeti (IsDualNormPair)
open scoped InnerProductSpace

namespace Papers.arxiv_2203_00252

section DualNormSection

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Triangle inequality for the left norm in `TauCeti.IsDualNormPair`. -/
theorem dualNormPair_add_le_left {p q : E → ℝ} (hpq : IsDualNormPair p q) (x y : E) :
    p (x + y) ≤ p x + p y := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨v, hv, hle⟩ := hpq.exists_dual_left (x + y) hε
  have h1 := hpq.inner_le x v
  have h2 := hpq.inner_le y v
  have hlin : ⟪x + y, v⟫_ℝ = ⟪x, v⟫_ℝ + ⟪y, v⟫_ℝ := inner_add_left x y v
  have h3 : p x * q v ≤ p x := mul_le_of_le_one_right (hpq.nonneg_left x) hv
  have h4 : p y * q v ≤ p y := mul_le_of_le_one_right (hpq.nonneg_left y) hv
  linarith

/-- Triangle inequality for the right norm in `TauCeti.IsDualNormPair`. -/
theorem dualNormPair_add_le_right {p q : E → ℝ} (hpq : IsDualNormPair p q) (x y : E) :
    q (x + y) ≤ q x + q y :=
  dualNormPair_add_le_left hpq.symm x y

/-- Definiteness of `p` in `TauCeti.IsDualNormPair`: `p x = 0 ↔ x = 0`. -/
theorem dualNormPair_eq_zero_iff_left {p q : E → ℝ} (hpq : IsDualNormPair p q) {x : E} :
    p x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hpq.map_zero_left⟩
  have hnorm : ‖x‖ ^ 2 ≤ p x * q x := by
    rw [← real_inner_self_eq_norm_sq]; exact hpq.inner_le x x
  rw [hx, zero_mul] at hnorm
  have h0 : ‖x‖ = 0 := by nlinarith [sq_nonneg ‖x‖, norm_nonneg x]
  exact norm_eq_zero.1 h0

/-- Lipschitz upper bound `∃ C ≥ 0, ∀ x, p x ≤ C * ‖x‖` in finite dimensions. -/
theorem dualNormPair_exists_le_mul_norm_left [FiniteDimensional ℝ E] {p q : E → ℝ}
    (hpq : IsDualNormPair p q) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, p x ≤ C * ‖x‖ := by
  let b := stdOrthonormalBasis ℝ E
  refine ⟨∑ i, p (b i), Finset.sum_nonneg fun i _ ↦ hpq.nonneg_left (b i), fun x ↦ ?_⟩
  have hrep : x = ∑ i, ⟪b i, x⟫_ℝ • b i := (b.sum_repr' x).symm
  have hsum_le : ∀ s : Finset (Fin (Module.finrank ℝ E)), ∀ f : Fin (Module.finrank ℝ E) → E,
      p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
    classical
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [hpq.map_zero_left]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (dualNormPair_add_le_left hpq _ _).trans (add_le_add le_rfl ih)
  calc p x = p (∑ i, ⟪b i, x⟫_ℝ • b i) := by rw [← hrep]
    _ ≤ ∑ i, p (⟪b i, x⟫_ℝ • b i) := hsum_le Finset.univ _
    _ = ∑ i, |⟪b i, x⟫_ℝ| * p (b i) := Finset.sum_congr rfl fun i _ ↦ hpq.smul_left _ _
    _ ≤ ∑ i, ‖x‖ * p (b i) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hpq.nonneg_left (b i))
      calc |⟪b i, x⟫_ℝ| ≤ ‖b i‖ * ‖x‖ := abs_real_inner_le_norm (b i) x
        _ = ‖x‖ := by rw [b.orthonormal.norm_eq_one, one_mul]
    _ = (∑ i, p (b i)) * ‖x‖ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Coercivity lower bound `∃ c > 0, ∀ x, c * ‖x‖ ≤ p x` in finite dimensions. -/
theorem dualNormPair_exists_pos_mul_norm_le_left [FiniteDimensional ℝ E] {p q : E → ℝ}
    (hpq : IsDualNormPair p q) : ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ p x := by
  by_cases hsub : Subsingleton E
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    rw [Subsingleton.elim x 0, norm_zero, mul_zero, hpq.map_zero_left]
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.1 hsub
    obtain ⟨C, hC0, hC⟩ := dualNormPair_exists_le_mul_norm_left hpq
    have hp_cont : Continuous p := by
      rw [Metric.continuous_iff]
      intro x ε hε
      refine ⟨ε / (C + 1), div_pos hε (by positivity), fun y hy ↦ ?_⟩
      have h1 : p y ≤ p (y - x) + p x := by
        simpa [sub_add_cancel] using dualNormPair_add_le_left hpq (y - x) x
      have h2 : p x ≤ p (y - x) + p y := by
        have h' := dualNormPair_add_le_left hpq (x - y) y
        rw [sub_add_cancel, ← neg_sub y x, hpq.neg_left] at h'
        exact h'
      rw [Real.dist_eq, abs_lt]
      have hsub_le : p (y - x) < ε := by
        have hyC := hC (y - x)
        rw [dist_eq_norm] at hy
        calc p (y - x) ≤ C * ‖y - x‖ := hyC
          _ < (C + 1) * (ε / (C + 1)) := by
            by_cases hC0' : C = 0
            · rw [hC0', zero_mul]; positivity
            · have hCp : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hC0')
              have hlt1 : C * ‖y - x‖ < C * (ε / (C + 1)) := mul_lt_mul_of_pos_left hy hCp
              have hlt2 : C * (ε / (C + 1)) < (C + 1) * (ε / (C + 1)) :=
                mul_lt_mul_of_pos_right (lt_add_one C) (div_pos hε (by positivity))
              exact hlt1.trans hlt2
          _ = ε := mul_div_cancel₀ ε (by positivity)
      exact ⟨by linarith, by linarith⟩
    have hS_ne : (Metric.sphere (0 : E) 1).Nonempty := by
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
      refine ⟨‖v‖⁻¹ • v, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvn.le),
        inv_mul_cancel₀ hvn.ne']
    obtain ⟨u, huS, hu_min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hS_ne
      hp_cont.continuousOn
    have hu_norm : ‖u‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using huS
    have hpu_pos : 0 < p u := by
      have hne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
      have hne0 : p u ≠ 0 := fun h ↦ hne ((dualNormPair_eq_zero_iff_left hpq).1 h)
      exact lt_of_le_of_ne (hpq.nonneg_left u) (Ne.symm hne0)
    refine ⟨p u, hpu_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · rw [hx, norm_zero, mul_zero]; exact hpq.nonneg_left 0
    · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hmem : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hxn.le),
          inv_mul_cancel₀ hxn.ne']
      have hle : p u ≤ p (‖x‖⁻¹ • x) := hu_min hmem
      rw [hpq.smul_left, abs_of_nonneg (inv_nonneg.2 hxn.le)] at hle
      have hmul := mul_le_mul_of_nonneg_right hle hxn.le
      rwa [mul_assoc, mul_comm (p x), ← mul_assoc, inv_mul_cancel₀ hxn.ne', one_mul] at hmul

/-- Induced operator norm `(e-norm)` for a bounded linear operator `A : E →L[ℝ] F` between
paired inner product spaces `(E, p)` and `(F, q)`:
`‖A‖ = inf { M ≥ 0 | ∀ u v, ⟪v, A u⟫_ℝ ≤ M * q v * p u }`. -/
def dualPairOpNorm (p : E → ℝ) (q : F → ℝ) (A : E →L[ℝ] F) : ℝ :=
  sInf {M : ℝ | 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * q v * p u}

theorem dualPairOpNorm_def (p : E → ℝ) (q : F → ℝ) (A : E →L[ℝ] F) :
    dualPairOpNorm p q A =
      sInf {M : ℝ | 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * q v * p u} := (rfl)

theorem dualPairOpNorm_nonneg (p : E → ℝ) (q : F → ℝ) (A : E →L[ℝ] F) :
    0 ≤ dualPairOpNorm p q A := by
  rw [dualPairOpNorm_def]
  exact Real.sInf_nonneg fun _ h ↦ h.1

theorem dualPairOpNorm_bounded [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {p pStar : E → ℝ} {q qStar : F → ℝ} (hp : IsDualNormPair p pStar)
    (hq : IsDualNormPair q qStar) (A : E →L[ℝ] F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * q v * p u := by
  obtain ⟨cp, hcp, hp_lb⟩ := dualNormPair_exists_pos_mul_norm_le_left hp
  obtain ⟨cq, hcq, hq_lb⟩ := dualNormPair_exists_pos_mul_norm_le_left hq
  refine ⟨‖A‖ / (cq * cp), by positivity, fun u v ↦ ?_⟩
  have h1 : ⟪v, A u⟫_ℝ ≤ ‖v‖ * (‖A‖ * ‖u‖) :=
    (real_inner_le_norm v (A u)).trans (mul_le_mul_of_nonneg_left (A.le_opNorm u) (norm_nonneg v))
  have h2 : ‖v‖ ≤ q v / cq := (le_div_iff₀ hcq).2 (by linarith [hq_lb v])
  have h3 : ‖u‖ ≤ p u / cp := (le_div_iff₀ hcp).2 (by linarith [hp_lb u])
  have h4 : ‖A‖ * ‖u‖ ≤ ‖A‖ * (p u / cp) := mul_le_mul_of_nonneg_left h3 (norm_nonneg A)
  calc ⟪v, A u⟫_ℝ ≤ ‖v‖ * (‖A‖ * ‖u‖) := h1
    _ ≤ (q v / cq) * (‖A‖ * (p u / cp)) :=
      mul_le_mul h2 h4 (mul_nonneg (norm_nonneg A) (norm_nonneg u))
        (div_nonneg (hq.nonneg_left v) hcq.le)
    _ = (‖A‖ / (cq * cp)) * q v * p u := by ring

theorem inner_le_dualPairOpNorm {p : E → ℝ} {q : F → ℝ} {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * q v * p u)
    (u : E) (v : F) :
    ⟪v, A u⟫_ℝ ≤ dualPairOpNorm p q A * q v * p u := by
  have hclosed : IsClosed {M : ℝ | 0 ≤ M ∧ ∀ u' : E, ∀ v' : F, ⟪v', A u'⟫_ℝ ≤ M * q v' * p u'} := by
    have heq : {M : ℝ | 0 ≤ M ∧ ∀ u' : E, ∀ v' : F, ⟪v', A u'⟫_ℝ ≤ M * q v' * p u'} =
        {M : ℝ | 0 ≤ M} ∩
          ⋂ u' : E, ⋂ v' : F, {M : ℝ | ⟪v', A u'⟫_ℝ ≤ M * (q v' * p u')} := by
      ext M; simp [mul_assoc]
    rw [heq]
    exact isClosed_Ici.inter (isClosed_iInter fun u' ↦ isClosed_iInter fun v' ↦
      isClosed_le continuous_const (continuous_id.mul continuous_const))
  have hmem := hclosed.csInf_mem hbdd ⟨0, fun _ h ↦ h.1⟩
  exact hmem.2 u v

theorem dualPairOpNorm_le {p : E → ℝ} {q : F → ℝ} {A : E →L[ℝ] F} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * q v * p u) :
    dualPairOpNorm p q A ≤ M :=
  csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hM, h⟩

theorem dualNorm_apply_le_dualPairOpNorm {p : E → ℝ} {q qStar : F → ℝ}
    (hp_nn : ∀ u, 0 ≤ p u) (hq : IsDualNormPair q qStar) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * q v * p u) (u : E) :
    qStar (A u) ≤ dualPairOpNorm p q A * p u := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨v, hv, hle⟩ := hq.exists_dual_right (A u) hε
  have hin := inner_le_dualPairOpNorm hbdd u v
  have hmul : dualPairOpNorm p q A * q v * p u ≤ dualPairOpNorm p q A * p u := by
    have h1 : dualPairOpNorm p q A * q v ≤ dualPairOpNorm p q A :=
      mul_le_of_le_one_right (dualPairOpNorm_nonneg p q A) hv
    exact mul_le_mul_of_nonneg_right h1 (hp_nn u)
  linarith

theorem dualNorm_adjoint_le_dualPairOpNorm [CompleteSpace E] [CompleteSpace F]
    {p pStar : E → ℝ} {q : F → ℝ} (hq_nn : ∀ v, 0 ≤ q v) (hp : IsDualNormPair p pStar)
    {A : E →L[ℝ] F} (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * q v * p u)
    (v : F) :
    pStar (ContinuousLinearMap.adjoint A v) ≤ dualPairOpNorm p q A * q v := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨u, hu, hle⟩ := hp.exists_dual_right (ContinuousLinearMap.adjoint A v) hε
  have hin := inner_le_dualPairOpNorm hbdd u v
  rw [real_inner_comm (A u) v, ← ContinuousLinearMap.adjoint_inner_right A u v] at hin
  have hmul : dualPairOpNorm p q A * q v * p u ≤ dualPairOpNorm p q A * q v :=
    mul_le_of_le_one_right (mul_nonneg (dualPairOpNorm_nonneg p q A) (hq_nn v)) hu
  linarith

@[simp] theorem dualPairOpNorm_eq_norm (A : E →L[ℝ] F) :
    dualPairOpNorm (norm : E → ℝ) (norm : F → ℝ) A = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · refine dualPairOpNorm_le (norm_nonneg A) fun u v ↦ ?_
    calc ⟪v, A u⟫_ℝ ≤ ‖v‖ * ‖A u‖ := real_inner_le_norm v (A u)
      _ ≤ ‖v‖ * (‖A‖ * ‖u‖) := mul_le_mul_of_nonneg_left (A.le_opNorm u) (norm_nonneg v)
      _ = ‖A‖ * ‖v‖ * ‖u‖ := by ring
  · refine ContinuousLinearMap.opNorm_le_bound A (dualPairOpNorm_nonneg norm norm A) fun u ↦ ?_
    have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u' : E, ∀ v' : F, ⟪v', A u'⟫_ℝ ≤ M * ‖v'‖ * ‖u'‖ :=
      ⟨‖A‖, norm_nonneg A, fun u' v' ↦ by
        calc ⟪v', A u'⟫_ℝ ≤ ‖v'‖ * ‖A u'‖ := real_inner_le_norm v' (A u')
          _ ≤ ‖v'‖ * (‖A‖ * ‖u'‖) := mul_le_mul_of_nonneg_left (A.le_opNorm u') (norm_nonneg v')
          _ = ‖A‖ * ‖v'‖ * ‖u'‖ := by ring⟩
    have h := dualNorm_apply_le_dualPairOpNorm norm_nonneg TauCeti.isDualNormPair_norm hbdd u
    simpa using h

/-- First supremum formula in `(e-norm)`: `‖A‖ = sup_{u ≠ 0, v ≠ 0} ⟪v, A u⟫ / (q v * p u)`. -/
theorem dualPairOpNorm_eq_sSup_inner [Nontrivial E] [Nontrivial F]
    {p pStar : E → ℝ} {q qStar : F → ℝ} (hp : IsDualNormPair p pStar) (hq : IsDualNormPair q qStar)
    {A : E →L[ℝ] F} (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * q v * p u) :
    dualPairOpNorm p q A =
      sSup ((fun uv : E × F ↦ ⟪uv.2, A uv.1⟫_ℝ / (q uv.2 * p uv.1)) ''
        {uv : E × F | uv.1 ≠ 0 ∧ uv.2 ≠ 0}) := by
  set S := (fun uv : E × F ↦ ⟪uv.2, A uv.1⟫_ℝ / (q uv.2 * p uv.1)) ''
    {uv : E × F | uv.1 ≠ 0 ∧ uv.2 ≠ 0}
  have hS_bdd : BddAbove S := by
    refine ⟨dualPairOpNorm p q A, ?_⟩
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hpu : 0 < p u := lt_of_le_of_ne (hp.nonneg_left u)
      (fun h ↦ hu ((dualNormPair_eq_zero_iff_left hp).1 h.symm))
    have hqv : 0 < q v := lt_of_le_of_ne (hq.nonneg_left v)
      (fun h ↦ hv ((dualNormPair_eq_zero_iff_left hq).1 h.symm))
    rw [div_le_iff₀ (mul_pos hqv hpu), ← mul_assoc]
    exact inner_le_dualPairOpNorm hbdd u v
  have hS_nonneg : 0 ≤ sSup S := by
    obtain ⟨u₀, hu₀⟩ := exists_ne (0 : E)
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
    have hpu : 0 < p u₀ := lt_of_le_of_ne (hp.nonneg_left u₀)
      (fun h ↦ hu₀ ((dualNormPair_eq_zero_iff_left hp).1 h.symm))
    have hqv : 0 < q v₀ := lt_of_le_of_ne (hq.nonneg_left v₀)
      (fun h ↦ hv₀ ((dualNormPair_eq_zero_iff_left hq).1 h.symm))
    rcases le_total 0 ⟪v₀, A u₀⟫_ℝ with hpos | hneg
    · exact (div_nonneg hpos (mul_pos hqv hpu).le).trans
        (le_csSup hS_bdd ⟨(u₀, v₀), ⟨hu₀, hv₀⟩, rfl⟩)
    · have hpos' : 0 ≤ ⟪-v₀, A u₀⟫_ℝ := by rw [inner_neg_left]; linarith
      have hqv' : 0 < q (-v₀) := by rwa [hq.neg_left]
      exact (div_nonneg hpos' (mul_pos hqv' hpu).le).trans
        (le_csSup hS_bdd ⟨(u₀, -v₀), ⟨hu₀, neg_ne_zero.2 hv₀⟩, rfl⟩)
  refine le_antisymm ?_ (csSup_le ?_ ?_)
  · refine dualPairOpNorm_le hS_nonneg fun u v ↦ ?_
    by_cases hu : u = 0
    · simp [hu, hp.map_zero_left]
    by_cases hv : v = 0
    · simp [hv, hq.map_zero_left]
    have hpu : 0 < p u := lt_of_le_of_ne (hp.nonneg_left u)
      (fun h ↦ hu ((dualNormPair_eq_zero_iff_left hp).1 h.symm))
    have hqv : 0 < q v := lt_of_le_of_ne (hq.nonneg_left v)
      (fun h ↦ hv ((dualNormPair_eq_zero_iff_left hq).1 h.symm))
    have hle : ⟪v, A u⟫_ℝ / (q v * p u) ≤ sSup S := le_csSup hS_bdd ⟨(u, v), ⟨hu, hv⟩, rfl⟩
    rwa [div_le_iff₀ (mul_pos hqv hpu), ← mul_assoc] at hle
  · obtain ⟨u₀, hu₀⟩ := exists_ne (0 : E); obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
    exact ⟨_, ⟨(u₀, v₀), ⟨hu₀, hv₀⟩, rfl⟩⟩
  · rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hpu : 0 < p u := lt_of_le_of_ne (hp.nonneg_left u)
      (fun h ↦ hu ((dualNormPair_eq_zero_iff_left hp).1 h.symm))
    have hqv : 0 < q v := lt_of_le_of_ne (hq.nonneg_left v)
      (fun h ↦ hv ((dualNormPair_eq_zero_iff_left hq).1 h.symm))
    rw [div_le_iff₀ (mul_pos hqv hpu), ← mul_assoc]
    exact inner_le_dualPairOpNorm hbdd u v

/-- Second supremum formula in `(e-norm)`: `‖A‖ = sup_{u ≠ 0} ‖A u‖_{d,*} / ‖u‖_p`. -/
theorem dualPairOpNorm_eq_sSup_dual [Nontrivial E]
    {p pStar : E → ℝ} {q qStar : F → ℝ} (hp : IsDualNormPair p pStar) (hq : IsDualNormPair q qStar)
    {A : E →L[ℝ] F} (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * q v * p u) :
    dualPairOpNorm p q A =
      sSup ((fun u : E ↦ qStar (A u) / p u) '' {u : E | u ≠ 0}) := by
  set S := (fun u : E ↦ qStar (A u) / p u) '' {u : E | u ≠ 0}
  have hS_bdd : BddAbove S := by
    refine ⟨dualPairOpNorm p q A, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hpu : 0 < p u := lt_of_le_of_ne (hp.nonneg_left u)
      (fun h ↦ hu ((dualNormPair_eq_zero_iff_left hp).1 h.symm))
    rw [div_le_iff₀ hpu]
    exact dualNorm_apply_le_dualPairOpNorm hp.nonneg_left hq hbdd u
  have hS_nonneg : 0 ≤ sSup S := by
    obtain ⟨u₀, hu₀⟩ := exists_ne (0 : E)
    have hpu : 0 < p u₀ := lt_of_le_of_ne (hp.nonneg_left u₀)
      (fun h ↦ hu₀ ((dualNormPair_eq_zero_iff_left hp).1 h.symm))
    exact (div_nonneg (hq.nonneg_right (A u₀)) hpu.le).trans
      (le_csSup hS_bdd ⟨u₀, hu₀, rfl⟩)
  refine le_antisymm ?_ (csSup_le (let ⟨u₀, hu₀⟩ := exists_ne (0 : E); ⟨_, ⟨u₀, hu₀, rfl⟩⟩) ?_)
  · refine dualPairOpNorm_le hS_nonneg fun u v ↦ ?_
    by_cases hu : u = 0
    · simp [hu, hp.map_zero_left]
    have hpu : 0 < p u := lt_of_le_of_ne (hp.nonneg_left u)
      (fun h ↦ hu ((dualNormPair_eq_zero_iff_left hp).1 h.symm))
    have hq_le : qStar (A u) ≤ sSup S * p u :=
      (div_le_iff₀ hpu).1 (le_csSup hS_bdd ⟨u, hu, rfl⟩)
    have hcs : ⟪v, A u⟫_ℝ ≤ q v * qStar (A u) := hq.inner_le v (A u)
    calc ⟪v, A u⟫_ℝ ≤ q v * qStar (A u) := hcs
      _ ≤ q v * (sSup S * p u) := mul_le_mul_of_nonneg_left hq_le (hq.nonneg_left v)
      _ = sSup S * q v * p u := by ring
  · rintro _ ⟨u, hu, rfl⟩
    have hpu : 0 < p u := lt_of_le_of_ne (hp.nonneg_left u)
      (fun h ↦ hu ((dualNormPair_eq_zero_iff_left hp).1 h.symm))
    rw [div_le_iff₀ hpu]
    exact dualNorm_apply_le_dualPairOpNorm hp.nonneg_left hq hbdd u

/-- Third supremum formula in `(e-norm)`: `‖A‖ = sup_{v ≠ 0} ‖Aᵀ v‖_{p,*} / ‖v‖_d`. -/
theorem dualPairOpNorm_eq_sSup_adjoint [CompleteSpace E] [CompleteSpace F] [Nontrivial F]
    {p pStar : E → ℝ} {q qStar : F → ℝ} (hp : IsDualNormPair p pStar) (hq : IsDualNormPair q qStar)
    {A : E →L[ℝ] F} (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * q v * p u) :
    dualPairOpNorm p q A =
      sSup ((fun v : F ↦ pStar (ContinuousLinearMap.adjoint A v) / q v) '' {v : F | v ≠ 0}) := by
  set S := (fun v : F ↦ pStar (ContinuousLinearMap.adjoint A v) / q v) '' {v : F | v ≠ 0}
  have hS_bdd : BddAbove S := by
    refine ⟨dualPairOpNorm p q A, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have hqv : 0 < q v := lt_of_le_of_ne (hq.nonneg_left v)
      (fun h ↦ hv ((dualNormPair_eq_zero_iff_left hq).1 h.symm))
    rw [div_le_iff₀ hqv]
    exact dualNorm_adjoint_le_dualPairOpNorm hq.nonneg_left hp hbdd v
  have hS_nonneg : 0 ≤ sSup S := by
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
    have hqv : 0 < q v₀ := lt_of_le_of_ne (hq.nonneg_left v₀)
      (fun h ↦ hv₀ ((dualNormPair_eq_zero_iff_left hq).1 h.symm))
    exact (div_nonneg (hp.nonneg_right _) hqv.le).trans (le_csSup hS_bdd ⟨v₀, hv₀, rfl⟩)
  refine le_antisymm ?_ (csSup_le (let ⟨v₀, hv₀⟩ := exists_ne (0 : F); ⟨_, ⟨v₀, hv₀, rfl⟩⟩) ?_)
  · refine dualPairOpNorm_le hS_nonneg fun u v ↦ ?_
    by_cases hv : v = 0
    · simp [hv, hq.map_zero_left]
    have hqv : 0 < q v := lt_of_le_of_ne (hq.nonneg_left v)
      (fun h ↦ hv ((dualNormPair_eq_zero_iff_left hq).1 h.symm))
    have hp_le : pStar (ContinuousLinearMap.adjoint A v) ≤ sSup S * q v :=
      (div_le_iff₀ hqv).1 (le_csSup hS_bdd ⟨v, hv, rfl⟩)
    rw [real_inner_comm (A u) v, ← ContinuousLinearMap.adjoint_inner_right A u v]
    calc ⟪u, ContinuousLinearMap.adjoint A v⟫_ℝ ≤
          p u * pStar (ContinuousLinearMap.adjoint A v) := hp.inner_le u _
      _ ≤ p u * (sSup S * q v) := mul_le_mul_of_nonneg_left hp_le (hp.nonneg_left u)
      _ = sSup S * q v * p u := by ring
  · rintro _ ⟨v, hv, rfl⟩
    have hqv : 0 < q v := lt_of_le_of_ne (hq.nonneg_left v)
      (fun h ↦ hv ((dualNormPair_eq_zero_iff_left hq).1 h.symm))
    rw [div_le_iff₀ hqv]
    exact dualNorm_adjoint_le_dualPairOpNorm hq.nonneg_left hp hbdd v

end DualNormSection

end Papers.arxiv_2203_00252

end

end
