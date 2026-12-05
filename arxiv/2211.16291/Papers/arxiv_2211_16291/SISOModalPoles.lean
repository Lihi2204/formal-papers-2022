module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolin Ren, Yang Zheng, Maryam Fazel, Na
   Li, "On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds",
   arXiv:2211.16291 (v1), https://arxiv.org/abs/2211.16291. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16291.ModalTruncation

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# SISO Closed-Loop Operator Divergence, Jordan Pole Disjointness, and Product Regularity

This module establishes the analytical and pole-cancellation foundations for `arxiv.tex` Section 5.2
(Theorem 3 and Erratum 2):

1. **Sensitivity-operator divergence (`Erratum 2c`)**: `not_isStrictlyProper_inv_one_sub` and
   `not_integrable_matrixFrobNormSq_evalTransfer_Y` prove that `Y = (1 - G K)⁻¹ → 1` at infinity,
   so `Y ∉ RH_2`, `Y ∉ RL_2`, and `ω ↦ ‖Y(jω)‖_F^2` is not integrable on `ℝ`.
2. **Lower bound and SISO commutativity**: `one_le_lInfNorm_inv_one_sub` proves
   `1 ≤ ‖(1 - F)⁻¹‖_{L_∞}` for strictly proper `F` with `(1 - F)⁻¹ ∈ RL_∞`, together with SISO
   `1 × 1` multiplication (`siso_mul_default`, `siso_mul_comm`) and commutativity of
   `(1 - A * B)⁻¹` and `(1 - B * A)⁻¹` (`siso_inv_one_sub_comm_entry`).
3. **SISO Jordan nonderogatory spectrum and pole disjointness**:
   `jordan_eigenvalues_injective_of_isObservable` proves distinct Jordan eigenvalues for minimal
   SISO realizations, `hasNoPole_of_jordan_subset` proves pole disjointness of complementary Jordan
   sums, and `siso_modal_closedLoop_products_memRHInf` proves unconditionally that
   `X * (K_r - K)`, `(K_r - K) * Y`, and `(K_r - K) * X` lie in `RH_∞`.
-/

@[expose] public section

noncomputable section

open Complex Filter Matrix MeasureTheory Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### 1. Divergence of `Y`, Lower Bound `1 ≤ ‖(1 - F)⁻¹‖_{L_∞}`, and SISO `1 × 1` Algebra -/

section SISOAlgebraAndDivergence

/-- If `G` is strictly proper and `K` is proper, then `Y = (1 - G * K)⁻¹` satisfies
`Y - Y * G * K = 1` and cannot be strictly proper (so `Y ∉ RH_2` and `Y ∉ RL_2`). -/
theorem not_isStrictlyProper_inv_one_sub {p m : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
    [Fintype m] {G : Matrix p m (RatFunc ℝ)} {K : Matrix m p (RatFunc ℝ)}
    (hG : IsStrictlyProper G) (hK : IsProper K) :
    let Y := (1 - G * K)⁻¹
    ¬ IsStrictlyProper Y ∧ ¬ MemRH2 Y ∧ ¬ MemRL2 Y := by
  classical
  intro Y
  have h1GK := isUnit_one_sub_feedback hG hK
  have hY_eq := (closedLoop_transfer_identities h1GK.1).1
  have hX_sp : IsStrictlyProper (Y * G) := isProper_mul_isStrictlyProper h1GK.2.1 hG
  have hXK_sp : IsStrictlyProper (Y * G * K) := isStrictlyProper_mul_isProper hX_sp hK
  have hnot_sp : ¬ IsStrictlyProper Y := by
    intro hY_sp
    have h1_sp : IsStrictlyProper (1 : Matrix p p (RatFunc ℝ)) := by
      have hsub : (1 : Matrix p p (RatFunc ℝ)) = Y - Y * G * K := by
        dsimp only [Y]
        exact (eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact hY_eq.symm))
      rw [hsub]
      exact isStrictlyProper_sub hY_sp hXK_sp
    obtain ⟨i₀⟩ := ‹Nonempty p›
    rcases h1_sp i₀ i₀ with h0 | hdeg
    · simp at h0
    · simp at hdeg
  exact ⟨hnot_sp, fun h ↦ hnot_sp h.1, fun h ↦ hnot_sp h.1⟩

/-- Whenever `G` is strictly proper and `K` is proper, the frequency-domain `H₂` integrand
`ω ↦ ‖(1 - G * K)⁻¹(jω)‖_F^2` is bounded below by `1 / 4` for all sufficiently large `ω`, so
it is not integrable over `ℝ`. -/
theorem not_integrable_matrixFrobNormSq_evalTransfer_Y {p m : Type*}
    [Fintype p] [DecidableEq p] [Nonempty p] [Fintype m]
    {G : Matrix p m (RatFunc ℝ)} {K : Matrix m p (RatFunc ℝ)}
    (hG : IsStrictlyProper G) (hK : IsProper K) :
    ¬ Integrable (fun ω : ℝ ↦
      matrixFrobNormSq (evalTransfer (1 - G * K)⁻¹ (Complex.I * ω))) volume := by
  classical
  intro hint
  set Y := (1 - G * K)⁻¹
  set F := Y * G * K
  have h1GK := isUnit_one_sub_feedback hG hK
  have hY_eq : Y = F + 1 := (closedLoop_transfer_identities h1GK.1).1
  have hF_sp : IsStrictlyProper F :=
    isStrictlyProper_mul_isProper (isProper_mul_isStrictlyProper h1GK.2.1 hG) hK
  obtain ⟨i₀⟩ := ‹Nonempty p›
  obtain ⟨R, hR1, hR_bd⟩ := tendsto_evalEntry_zero_of_isStrictlyProper (hF_sp i₀ i₀) (1 / 2)
    (by norm_num)
  have hlow : ∀ ω ∈ Set.Ici R, (1 / 4 : ℝ) ≤
      matrixFrobNormSq (evalTransfer Y (Complex.I * ω)) := fun ω hω ↦ by
    have hωR : R ≤ ω := hω
    have hω_pos : 0 < ω := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hR1) hωR
    have hnorm : R ≤ ‖Complex.I * (ω : ℂ)‖ := by
      simpa [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hω_pos]
        using hωR
    obtain ⟨hF_den, hF_le⟩ := hR_bd (Complex.I * ω) hnorm
    have h1_den : (denomPolyℂ (1 : RatFunc ℝ)).eval (Complex.I * ω) ≠ 0 := by simp
    have hY_ev : evalEntry (Y i₀ i₀) (Complex.I * ω) =
        evalEntry (F i₀ i₀) (Complex.I * ω) + 1 := by
      have hY_ent : Y i₀ i₀ = F i₀ i₀ + 1 := by
        rw [hY_eq, Matrix.add_apply, Matrix.one_apply_eq]
      rw [hY_ent, evalEntry_add hF_den h1_den, evalEntry_one]
    have hnorm_lb : (1 / 2 : ℝ) ≤ ‖evalEntry (Y i₀ i₀) (Complex.I * ω)‖ := by
      rw [hY_ev, add_comm]
      have hsub := norm_sub_norm_le (1 : ℂ) (-(evalEntry (F i₀ i₀) (Complex.I * ω)))
      rw [sub_neg_eq_add, norm_one, norm_neg] at hsub
      linarith
    have hsq_lb : (1 / 4 : ℝ) ≤ ‖evalEntry (Y i₀ i₀) (Complex.I * ω)‖ ^ 2 := by
      nlinarith
    have hterm : ‖evalTransfer Y (Complex.I * ω) i₀ i₀‖ ^ 2 ≤
        ∑ j : p, ‖evalTransfer Y (Complex.I * ω) i₀ j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : p ↦ ‖evalTransfer Y (Complex.I * ω) i₀ j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
    have hrow : (∑ j : p, ‖evalTransfer Y (Complex.I * ω) i₀ j‖ ^ 2) ≤
        matrixFrobNormSq (evalTransfer Y (Complex.I * ω)) := by
      rw [matrixFrobNormSq_def]
      exact Finset.single_le_sum
        (f := fun i : p ↦ ∑ j : p, ‖evalTransfer Y (Complex.I * ω) i j‖ ^ 2)
        (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
    rw [evalTransfer_apply] at hterm
    exact hsq_lb.trans (hterm.trans hrow)
  have hintOn_Y : IntegrableOn (fun ω : ℝ ↦ matrixFrobNormSq (evalTransfer Y (Complex.I * ω)))
      (Set.Ici R) volume := hint.integrableOn
  have hintOn_const : IntegrableOn (fun _ : ℝ ↦ (1 / 4 : ℝ)) (Set.Ici R) volume := by
    refine hintOn_Y.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with ω hω
    rw [Real.norm_of_nonneg (by norm_num)]
    exact hlow ω hω
  rw [integrableOn_const_iff] at hintOn_const
  rcases hintOn_const with hc0 | hvol
  · norm_num at hc0
  · rw [Real.volume_Ici] at hvol
    exact hvol.ne rfl

/-- If `F` is strictly proper and `(1 - F)⁻¹ ∈ RL_∞` (on a nonempty type `p`), then
`1 ≤ lInfNorm (1 - F)⁻¹` because `(1 - F)⁻¹(jω) → 1` as `ω → ∞`. -/
theorem one_le_lInfNorm_inv_one_sub {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
    {F : Matrix p p (RatFunc ℝ)} (hF : IsStrictlyProper F) (hInv : MemRLInf (1 - F)⁻¹) :
    1 ≤ lInfNorm (1 - F)⁻¹ := by
  have h1F_u := (isUnit_one_sub_and_isProper_inv_of_isStrictlyProper hF).1
  have hinv_eq : (1 - F)⁻¹ = (1 - F)⁻¹ * F + 1 := by
    have hmul : (1 - F)⁻¹ * (1 - F) = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h1F_u)
    rw [Matrix.mul_sub, Matrix.mul_one] at hmul
    exact (eq_add_of_sub_eq hmul).trans (add_comm _ _)
  set Q := (1 - F)⁻¹ * F
  have hQ_sp : IsStrictlyProper Q := isProper_mul_isStrictlyProper hInv.1 hF
  have hQ_im : HasNoImagPole Q := by
    have hsub : Q = (1 - F)⁻¹ - 1 := by rw [hinv_eq]; simp
    rw [hsub]
    exact hasNoImagPole_sub hInv.2 hasNoImagPole_one
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨i₀⟩ := ‹Nonempty p›
  have hdim_pos : (0 : ℝ) < Fintype.card p * Fintype.card p :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  set δ : ℝ := ε / Real.sqrt (Fintype.card p * Fintype.card p)
  have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr hdim_pos)
  have hQ_entry (i j : p) : ∃ Rij : ℝ, 1 ≤ Rij ∧ ∀ z : ℂ, Rij ≤ ‖z‖ →
      (denomPolyℂ (Q i j)).eval z ≠ 0 ∧ ‖evalEntry (Q i j) z‖ ≤ δ :=
    tendsto_evalEntry_zero_of_isStrictlyProper (hQ_sp i j) δ hδ
  choose Rmat hR1 hRbd using hQ_entry
  set R : ℝ := Finset.univ.sup' ⟨(i₀, i₀), Finset.mem_univ _⟩ (fun ij : p × p ↦ Rmat ij.1 ij.2)
  have hR_ge1 : 1 ≤ R :=
    (hR1 i₀ i₀).trans (Finset.le_sup' (fun ij : p × p ↦ Rmat ij.1 ij.2) (Finset.mem_univ (i₀, i₀)))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hnorm_R : R ≤ ‖Complex.I * (R : ℂ)‖ := by
    simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
  have hQ_op : matrixOpNorm (evalTransfer Q (Complex.I * R)) ≤ ε := by
    refine (matrixOpNorm_le_sqrt_matrixFrobNormSq _).trans ?_
    have hfrob : matrixFrobNormSq (evalTransfer Q (Complex.I * R)) ≤
        (Fintype.card p * Fintype.card p : ℝ) * δ ^ 2 := by
      rw [matrixFrobNormSq_def]
      calc ∑ i : p, ∑ j : p, ‖evalTransfer Q (Complex.I * R) i j‖ ^ 2
          ≤ ∑ i : p, ∑ j : p, δ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have hij : Rmat i j ≤ R :=
              Finset.le_sup' (fun ij : p × p ↦ Rmat ij.1 ij.2) (Finset.mem_univ (i, j))
            have hle := (hRbd i j (Complex.I * R) (hij.trans hnorm_R)).2
            rw [evalTransfer_apply]
            have hnn : 0 ≤ ‖evalEntry (Q i j) (Complex.I * R)‖ + δ :=
              add_nonneg (norm_nonneg _) hδ.le
            exact sq_le_sq' (by linarith) hle
        _ = (Fintype.card p * Fintype.card p : ℝ) * δ ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    refine (Real.sqrt_le_sqrt hfrob).trans_eq ?_
    rw [Real.sqrt_mul hdim_pos.le, Real.sqrt_sq hδ.le]
    dsimp only [δ]
    field_simp
  have hev_inv : evalTransfer (1 - F)⁻¹ (Complex.I * R) =
      evalTransfer Q (Complex.I * R) + 1 := by
    conv_lhs => rw [hinv_eq]
    rw [evalTransfer_add (fun i j ↦ hQ_im i j R) (fun i j ↦ hasNoImagPole_one i j R),
      evalTransfer_one]
  have h1_le : (1 : ℝ) ≤ matrixOpNorm (evalTransfer (1 - F)⁻¹ (Complex.I * R)) +
      matrixOpNorm (evalTransfer Q (Complex.I * R)) := by
    have h1_eq : (1 : Matrix p p ℂ) =
        evalTransfer (1 - F)⁻¹ (Complex.I * R) - evalTransfer Q (Complex.I * R) := by
      rw [hev_inv]; simp
    calc (1 : ℝ) = matrixOpNorm (1 : Matrix p p ℂ) := matrixOpNorm_one.symm
      _ = matrixOpNorm (evalTransfer (1 - F)⁻¹ (Complex.I * R) -
            evalTransfer Q (Complex.I * R)) := by rw [← h1_eq]
      _ ≤ matrixOpNorm (evalTransfer (1 - F)⁻¹ (Complex.I * R)) +
            matrixOpNorm (evalTransfer Q (Complex.I * R)) := matrixOpNorm_sub_le _ _
  have hsup : matrixOpNorm (evalTransfer (1 - F)⁻¹ (Complex.I * R)) ≤ lInfNorm (1 - F)⁻¹ :=
    le_ciSup (bddAbove_lInfNorm_of_memRLInf hInv) R
  linarith

/-- Negation invariance of `l2Norm`. -/
theorem l2Norm_neg {p m : Type*} [Fintype p] [Fintype m] (F : Matrix p m (RatFunc ℝ)) :
    l2Norm (-F) = l2Norm F := by
  have hfrob : (fun ω : ℝ ↦ matrixFrobNormSq (evalTransfer (-F) (Complex.I * ω))) =
      fun ω : ℝ ↦ matrixFrobNormSq (evalTransfer F (Complex.I * ω)) := by
    ext ω
    simp [matrixFrobNormSq_def, evalTransfer_neg]
  rw [l2Norm_def, l2Norm_def, l2NormSq_def, l2NormSq_def, hfrob]

theorem siso_matrixOpNorm_eq_norm {p m : Type*} [Fintype p] [Unique p] [Fintype m]
    [DecidableEq m] [Unique m] (M : Matrix p m ℂ) :
    matrixOpNorm M = ‖M default default‖ := by
  refine le_antisymm ?_ (norm_apply_le_matrixOpNorm M default default)
  refine (matrixOpNorm_le_sqrt_matrixFrobNormSq M).trans ?_
  have hfrob : matrixFrobNormSq M = ‖M default default‖ ^ 2 := by
    rw [matrixFrobNormSq_def, Fintype.sum_unique, Fintype.sum_unique]
  rw [hfrob, Real.sqrt_sq (norm_nonneg _)]

theorem siso_mul_default {a b c R : Type*} [Unique a] [Fintype b] [Unique b] [Unique c]
    [Mul R] [AddCommMonoid R] (M : Matrix a b R) (N : Matrix b c R) :
    (M * N) default default = M default default * N default default := by
  rw [Matrix.mul_apply, Fintype.sum_unique]

theorem siso_mul_comm {p m R : Type*} [Fintype p] [Unique p] [Fintype m] [Unique m]
    [CommSemiring R] (A : Matrix p m R) (B : Matrix m p R) :
    (A * B) default default = (B * A) default default := by
  rw [siso_mul_default A B, siso_mul_default B A, mul_comm]

private lemma siso_inv_default_eq {q : Type*} [Fintype q] [DecidableEq q] [Unique q]
    (M : Matrix q q (RatFunc ℝ)) : M⁻¹ default default = (M default default)⁻¹ := by
  by_cases h0 : M default default = 0
  · have hM0 : M = 0 := Matrix.ext fun i j ↦ by
      rw [Unique.eq_default i, Unique.eq_default j]; exact h0
    have hinv0 : M⁻¹ = 0 := by rw [hM0, Matrix.inv_zero]
    rw [hinv0, h0, _root_.inv_zero]; rfl
  · have hmul : M * (Matrix.of fun _ _ : q ↦ (M default default)⁻¹) = 1 :=
      Matrix.ext fun i j ↦ by
        rw [Unique.eq_default i, Unique.eq_default j, Matrix.mul_apply, Fintype.sum_unique]
        simp [mul_inv_cancel₀ h0]
    have hinveq : M⁻¹ = Matrix.of fun _ _ : q ↦ (M default default)⁻¹ :=
      Matrix.inv_eq_right_inv hmul
    rw [hinveq]; rfl

theorem siso_inv_one_sub_comm_entry {p m : Type*}
    [Fintype p] [DecidableEq p] [Unique p] [Fintype m] [DecidableEq m] [Unique m]
    (A : Matrix p m (RatFunc ℝ)) (B : Matrix m p (RatFunc ℝ)) :
    ((1 - A * B)⁻¹ : Matrix p p (RatFunc ℝ)) default default =
      ((1 - B * A)⁻¹ : Matrix m m (RatFunc ℝ)) default default := by
  set M₁ : Matrix p p (RatFunc ℝ) := 1 - A * B
  set M₂ : Matrix m m (RatFunc ℝ) := 1 - B * A
  have hM₁₂ : M₁ default default = M₂ default default := by
    simp [M₁, M₂, siso_mul_comm A B]
  rw [siso_inv_default_eq M₁, siso_inv_default_eq M₂, hM₁₂]

theorem siso_memRLInf_inv_one_sub_comm {p m : Type*}
    [Fintype p] [DecidableEq p] [Unique p] [Fintype m] [DecidableEq m] [Unique m]
    (A : Matrix p m (RatFunc ℝ)) (B : Matrix m p (RatFunc ℝ)) :
    MemRLInf (1 - B * A)⁻¹ ↔ MemRLInf (1 - A * B)⁻¹ := by
  have hcomm : ((1 - A * B)⁻¹ : Matrix p p (RatFunc ℝ)) default default =
      ((1 - B * A)⁻¹ : Matrix m m (RatFunc ℝ)) default default :=
    siso_inv_one_sub_comm_entry A B
  constructor <;> intro ⟨hp, him⟩ <;> refine ⟨fun i j ↦ ?_, fun i j ω ↦ ?_⟩
  · rw [Unique.eq_default i, Unique.eq_default j, hcomm]; exact hp default default
  · rw [Unique.eq_default i, Unique.eq_default j, hcomm]; exact him default default ω
  · rw [Unique.eq_default i, Unique.eq_default j, ← hcomm]; exact hp default default
  · rw [Unique.eq_default i, Unique.eq_default j, ← hcomm]; exact him default default ω

theorem siso_memRHInf_inv_one_sub_comm {p m : Type*}
    [Fintype p] [DecidableEq p] [Unique p] [Fintype m] [DecidableEq m] [Unique m]
    (A : Matrix p m (RatFunc ℝ)) (B : Matrix m p (RatFunc ℝ)) :
    MemRHInf (1 - B * A)⁻¹ ↔ MemRHInf (1 - A * B)⁻¹ := by
  have hcomm : ((1 - A * B)⁻¹ : Matrix p p (RatFunc ℝ)) default default =
      ((1 - B * A)⁻¹ : Matrix m m (RatFunc ℝ)) default default :=
    siso_inv_one_sub_comm_entry A B
  constructor <;> intro ⟨hp, hrh⟩ <;> refine ⟨fun i j ↦ ?_, fun i j s hs ↦ ?_⟩
  · rw [Unique.eq_default i, Unique.eq_default j, hcomm]; exact hp default default
  · rw [Unique.eq_default i, Unique.eq_default j, hcomm]; exact hrh default default s hs
  · rw [Unique.eq_default i, Unique.eq_default j, ← hcomm]; exact hp default default
  · rw [Unique.eq_default i, Unique.eq_default j, ← hcomm]; exact hrh default default s hs

theorem siso_lInfNorm_inv_one_sub_comm {p m : Type*}
    [Fintype p] [DecidableEq p] [Unique p] [Fintype m] [DecidableEq m] [Unique m]
    (A : Matrix p m (RatFunc ℝ)) (B : Matrix m p (RatFunc ℝ)) :
    lInfNorm (1 - B * A)⁻¹ = lInfNorm (1 - A * B)⁻¹ := by
  have hev : (fun ω : ℝ ↦ matrixOpNorm (evalTransfer (1 - B * A)⁻¹ (Complex.I * ω))) =
      fun ω : ℝ ↦ matrixOpNorm (evalTransfer (1 - A * B)⁻¹ (Complex.I * ω)) := by
    ext ω
    rw [siso_matrixOpNorm_eq_norm, siso_matrixOpNorm_eq_norm, evalTransfer_apply,
      evalTransfer_apply, siso_inv_one_sub_comm_entry A B]
  rw [lInfNorm_def, lInfNorm_def, hev]

end SISOAlgebraAndDivergence

/-! ### 2. SISO Jordan Nonderogatory Spectrum, Pole Disjointness, and Product Regularity -/

section SISOJordanPoles

/-- In a minimal SISO controller realization `(A_K, B_K, C_K)` (`[Unique m]`), every Jordan block
of `A_K` over `ℂ` has a **distinct** eigenvalue (`Function.Injective μ`). -/
theorem jordan_eigenvalues_injective_of_isObservable {q m : Type*} [Fintype q] [DecidableEq q]
    [Unique m] {A_K : Matrix q q ℝ} {C_K : Matrix m q ℝ} (hobs : A_K.IsObservable C_K)
    {k : ℕ} {r : Fin k → ℕ} {μ : Fin k → ℂ} {hsum : ∑ i, r i = Fintype.card q}
    (hr_pos : ∀ i, 0 < r i)
    {P : (Matrix (Fin (Fintype.card q)) (Fin (Fintype.card q)) ℂ)ˣ}
    (hJ : P.val * (A_K.reindex (Fintype.equivFin q) (Fintype.equivFin q)).map Complex.ofRealHom *
        P.inv = Matrix.jordanNormalMatrix r μ hsum) :
    Function.Injective μ := by
  classical
  set e_q := (Fintype.equivFin q).symm
  set A_c : Matrix (Fin (Fintype.card q)) (Fin (Fintype.card q)) ℂ :=
    (A_K.reindex e_q.symm e_q.symm).map Complex.ofRealHom
  set C_c : Matrix m (Fin (Fintype.card q)) ℂ :=
    (C_K.reindex (Equiv.refl m) e_q.symm).map Complex.ofRealHom
  set C_J : Matrix m (Fin (Fintype.card q)) ℂ := C_c * P.inv
  have ho_c : A_c.IsObservable C_c :=
    (Matrix.isObservable_map_iff Complex.ofRealHom _ _).mpr
      ((isObservable_reindex_iff e_q A_K C_K).mpr hobs)
  have hJ_obs : (Matrix.jordanNormalMatrix r μ hsum).IsObservable C_J := by
    rw [← hJ, Matrix.isObservable_iff_pbh]
    intro lam v hv heig hCv
    rw [Matrix.isObservable_iff_pbh] at ho_c
    let w : Fin (Fintype.card q) → ℂ := P.inv *ᵥ v
    have hw_ne : w ≠ 0 := fun h0 ↦ hv (by
      have hp : P.val *ᵥ w = v := by
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, P.val_inv, Matrix.one_mulVec]
      rw [← hp, h0, Matrix.mulVec_zero])
    have heig_w : A_c *ᵥ w = lam • w := by
      have h2 := congrArg (fun u ↦ P.inv *ᵥ u) heig
      rw [Matrix.mulVec_smul] at h2
      have h3 : P.inv *ᵥ ((P.val * A_c * P.inv) *ᵥ v) = A_c *ᵥ w := by
        calc P.inv *ᵥ ((P.val * A_c * P.inv) *ᵥ v)
            = ((P.inv * P.val) * A_c * P.inv) *ᵥ v := by
              rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
          _ = A_c *ᵥ w := by rw [P.inv_val, Matrix.one_mul, ← Matrix.mulVec_mulVec]
      exact h3.symm.trans h2
    have hCw : C_c *ᵥ w = 0 := by
      change C_c *ᵥ (P.inv *ᵥ v) = 0
      rw [Matrix.mulVec_mulVec]
      exact hCv
    exact ho_c lam w hw_ne heig_w hCw
  rw [Matrix.isObservable_iff_pbh] at hJ_obs
  intro i₁ i₂ hμ
  set ν := μ i₁
  let Kker := LinearMap.ker ((Matrix.jordanNormalMatrix r μ hsum -
    algebraMap ℂ (Matrix (Fin (Fintype.card q)) (Fin (Fintype.card q)) ℂ) ν).mulVecLin)
  let f_res : Kker →ₗ[ℂ] (m → ℂ) := C_J.mulVecLin.comp Kker.subtype
  have hinj : Function.Injective f_res := (injective_iff_map_eq_zero f_res).mpr fun v hv ↦ by
    ext a
    by_contra hne
    have hv_ne : v.1 ≠ 0 := fun h0 ↦ hne (congrFun h0 a)
    have hker := LinearMap.mem_ker.mp v.2
    have heig : Matrix.jordanNormalMatrix r μ hsum *ᵥ v.1 = ν • v.1 := by
      rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hker
      exact hker
    exact hJ_obs ν v.1 hv_ne heig hv
  have hfin_le : Module.finrank ℂ Kker ≤ 1 := by
    calc Module.finrank ℂ Kker
        ≤ Module.finrank ℂ (m → ℂ) := LinearMap.finrank_le_finrank_of_injective hinj
      _ = 1 := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_unique]
  rw [Matrix.finrank_ker_jordanNormalMatrix_sub r μ hsum hr_pos ν] at hfin_le
  by_contra hne
  have hsub : ({i₁, i₂} : Finset (Fin k)) ⊆ Finset.univ.filter (fun i ↦ μ i = ν) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · rw [Finset.mem_singleton] at hi2; subst hi2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ.symm⟩
  have hcard2 := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hcard2
  omega

private lemma charpoly_upperJordanBlock (r : ℕ) (μ : ℂ) :
    (Matrix.upperJordanBlock r μ).charpoly = (Polynomial.X - Polynomial.C μ) ^ r := by
  rw [Matrix.charpoly_of_isUpperTriangular _ (Matrix.upperJordanBlock_isUpperTriangular r μ)]
  simp

private lemma map_mul_hom_poly {α β γ : Type*} [Fintype β] {R S : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S)
    (U : Matrix α β R) (V : Matrix β γ R) :
    (U * V).map f = U.map f * V.map f :=
  Matrix.ext fun a b ↦ by simp [Matrix.mul_apply, map_sum, map_mul]

private lemma complexTransferMatrix_upperJordanBlock_eq_div {m p : Type*} (r : ℕ) (μ : ℂ)
    (B : Matrix (Fin r) p ℂ) (C : Matrix m (Fin r) ℂ) (l : m) (j : p) :
    ∃ N : ℂ[X],
      complexTransferMatrix (Matrix.upperJordanBlock r μ) B C l j =
        algebraMap ℂ[X] (RatFunc ℂ) N /
          algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C μ) ^ r) := by
  set φ : ℂ[X] →+* RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ)
  set A := Matrix.upperJordanBlock r μ
  set M_poly : Matrix (Fin r) (Fin r) ℂ[X] :=
    (Polynomial.X : ℂ[X]) • (1 : Matrix (Fin r) (Fin r) ℂ[X]) - A.map Polynomial.C
  set M : Matrix (Fin r) (Fin r) (RatFunc ℂ) :=
    (RatFunc.X : RatFunc ℂ) • (1 : Matrix (Fin r) (Fin r) (RatFunc ℂ)) -
      A.map (algebraMap ℂ (RatFunc ℂ))
  have hM_eq : M = M_poly.map φ := Matrix.ext fun a b ↦ by
    by_cases hab : a = b <;> simp [M, M_poly, φ, hab, RatFunc.algebraMap_eq_C]
  have hM_char : M.det = φ ((Polynomial.X - Polynomial.C μ) ^ r) := by
    have hsm : M = (Matrix.charmatrix A).map φ := Matrix.ext fun a b ↦ by
      by_cases hab : a = b
      · subst hab; simp [M, φ, Matrix.charmatrix, Matrix.scalar_apply, RatFunc.algebraMap_eq_C]
      · simp [M, φ, Matrix.charmatrix, hab, RatFunc.algebraMap_eq_C]
    rw [hsm, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    change φ A.charpoly = _
    rw [charpoly_upperJordanBlock]
  have hadj : M.adjugate = M_poly.adjugate.map φ := by
    rw [hM_eq]; exact (φ.map_adjugate M_poly).symm
  have hinv : M⁻¹ = (φ ((Polynomial.X - Polynomial.C μ) ^ r))⁻¹ • (M_poly.adjugate.map φ) := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, hadj, hM_char]
  have hB : B.map (algebraMap ℂ (RatFunc ℂ)) = (B.map Polynomial.C).map φ :=
    Matrix.ext fun a b ↦ by simp [φ, RatFunc.algebraMap_eq_C]
  have hC : C.map (algebraMap ℂ (RatFunc ℂ)) = (C.map Polynomial.C).map φ :=
    Matrix.ext fun a b ↦ by simp [φ, RatFunc.algebraMap_eq_C]
  refine ⟨(C.map Polynomial.C * M_poly.adjugate * B.map Polynomial.C) l j, ?_⟩
  rw [complexTransferMatrix_def]
  change (C.map (algebraMap ℂ (RatFunc ℂ)) * M⁻¹ * B.map (algebraMap ℂ (RatFunc ℂ))) l j = _
  rw [hinv, Matrix.mul_smul, Matrix.smul_mul, hB, hC,
    ← map_mul_hom_poly φ (C.map Polynomial.C) M_poly.adjugate,
    ← map_mul_hom_poly φ (C.map Polynomial.C * M_poly.adjugate) (B.map Polynomial.C)]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem exists_complexTransferMatrix_sum_eq_div {k : ℕ} {m p : Type*}
    (r : Fin k → ℕ) (μ : Fin k → ℂ)
    (B_blk : ∀ i, Matrix (Fin (r i)) p ℂ) (C_blk : ∀ i, Matrix m (Fin (r i)) ℂ)
    (S : Finset (Fin k)) (l : m) (j : p) :
    ∃ N : ℂ[X],
      (∑ i ∈ S, complexTransferMatrix (Matrix.upperJordanBlock (r i) (μ i))
          (B_blk i) (C_blk i)) l j =
        algebraMap ℂ[X] (RatFunc ℂ) N /
          algebraMap ℂ[X] (RatFunc ℂ) (∏ i ∈ S, (Polynomial.X - Polynomial.C (μ i)) ^ (r i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨N_S, hS⟩ := ih
    obtain ⟨N_a, ha_eq⟩ := complexTransferMatrix_upperJordanBlock_eq_div (r a) (μ a)
      (B_blk a) (C_blk a) l j
    rw [Matrix.sum_apply] at hS
    rw [Finset.sum_insert ha, Matrix.add_apply, Matrix.sum_apply, ha_eq, hS]
    set Da := (Polynomial.X - Polynomial.C (μ a)) ^ (r a)
    set DS := ∏ i ∈ S, (Polynomial.X - Polynomial.C (μ i)) ^ (r i)
    have hDa : algebraMap ℂ[X] (RatFunc ℂ) Da ≠ 0 :=
      RatFunc.algebraMap_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
    have hDS : algebraMap ℂ[X] (RatFunc ℂ) DS ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
    refine ⟨N_a * DS + N_S * Da, ?_⟩
    rw [Finset.prod_insert ha, map_mul, map_add, map_mul, map_mul, mul_comm (algebraMap _ _ N_S)]
    exact div_add_div _ _ hDa hDS

theorem denomPolyℂ_dvd_of_ratFuncRealToComplex_div
    {f : RatFunc ℝ} {N D : ℂ[X]} (hD : D ≠ 0)
    (heq : ratFuncRealToComplex f =
      algebraMap ℂ[X] (RatFunc ℂ) N / algebraMap ℂ[X] (RatFunc ℂ) D) :
    denomPolyℂ f ∣ D := by
  set u : ℂ[X] := f.num.map Complex.ofRealHom
  set v : ℂ[X] := denomPolyℂ f
  have hv0 : v ≠ 0 := Polynomial.map_ne_zero f.denom_ne_zero
  have hcop : IsCoprime v u :=
    ((RatFunc.isCoprime_num_denom f).symm).map (Polynomial.mapRingHom Complex.ofRealHom)
  have hf_eq : ratFuncRealToComplex f =
      algebraMap ℂ[X] (RatFunc ℂ) u / algebraMap ℂ[X] (RatFunc ℂ) v := by
    conv_lhs => rw [← RatFunc.num_div_denom f, map_div₀, ratFuncRealToComplex_algebraMap,
      ratFuncRealToComplex_algebraMap]
    rfl
  rw [hf_eq, div_eq_div_iff (RatFunc.algebraMap_ne_zero hv0) (RatFunc.algebraMap_ne_zero hD),
    ← map_mul, ← map_mul] at heq
  have hpoly : u * D = N * v := IsFractionRing.injective ℂ[X] (RatFunc ℂ) heq
  exact hcop.dvd_of_dvd_mul_left ⟨N, hpoly.trans (mul_comm N v)⟩

theorem hasNoPole_of_jordan_subset {k : ℕ} {m p : Type*} [Unique m] [Unique p]
    (r : Fin k → ℕ) (μ : Fin k → ℂ) (hμ_inj : Function.Injective μ)
    (B_blk : ∀ i, Matrix (Fin (r i)) p ℂ) (C_blk : ∀ i, Matrix m (Fin (r i)) ℂ)
    (S_drop : Finset (Fin k))
    {f_r f_Δ : RatFunc ℝ}
    (hf_r : ratFuncRealToComplex f_r =
      (∑ i ∈ S_dropᶜ, complexTransferMatrix (Matrix.upperJordanBlock (r i) (μ i))
        (B_blk i) (C_blk i)) default default)
    (hf_Δ : ratFuncRealToComplex f_Δ =
      (∑ i ∈ S_drop, complexTransferMatrix (Matrix.upperJordanBlock (r i) (μ i))
        (B_blk i) (C_blk i)) default default)
    {s₀ : ℂ} (hpole_Δ : (denomPolyℂ f_Δ).eval s₀ = 0) :
    (denomPolyℂ f_r).eval s₀ ≠ 0 := by
  obtain ⟨N_Δ, hN_Δ⟩ := exists_complexTransferMatrix_sum_eq_div r μ B_blk C_blk S_drop
    default default
  obtain ⟨N_r, hN_r⟩ := exists_complexTransferMatrix_sum_eq_div r μ B_blk C_blk S_dropᶜ
    default default
  set D_Δ : ℂ[X] := ∏ i ∈ S_drop, (Polynomial.X - Polynomial.C (μ i)) ^ (r i)
  set D_r : ℂ[X] := ∏ i ∈ S_dropᶜ, (Polynomial.X - Polynomial.C (μ i)) ^ (r i)
  have hDΔ0 : D_Δ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hDr0 : D_r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hdvd_Δ : denomPolyℂ f_Δ ∣ D_Δ :=
    denomPolyℂ_dvd_of_ratFuncRealToComplex_div hDΔ0 (hf_Δ.trans hN_Δ)
  have hdvd_r : denomPolyℂ f_r ∣ D_r :=
    denomPolyℂ_dvd_of_ratFuncRealToComplex_div hDr0 (hf_r.trans hN_r)
  have hDΔ_ev : D_Δ.eval s₀ = 0 := by
    obtain ⟨c, hc⟩ := hdvd_Δ
    rw [hc, Polynomial.eval_mul, hpole_Δ, zero_mul]
  have hs₀_mem : ∃ i ∈ S_drop, s₀ = μ i := by
    dsimp only [D_Δ] at hDΔ_ev
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hDΔ_ev
    obtain ⟨i, hi, hi0⟩ := hDΔ_ev
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      pow_eq_zero_iff', sub_eq_zero] at hi0
    exact ⟨i, hi, hi0.1⟩
  obtain ⟨i₀, hi₀, rfl⟩ := hs₀_mem
  have hDr_ne : D_r.eval (μ i₀) ≠ 0 := by
    dsimp only [D_r]
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      ne_eq, pow_eq_zero_iff', sub_eq_zero, not_and]
    intro heq _
    have hji : j = i₀ := hμ_inj heq.symm
    subst hji
    exact (Finset.mem_compl.mp hj) hi₀
  intro hfr0
  apply hDr_ne
  obtain ⟨c, hc⟩ := hdvd_r
  rw [hc, Polynomial.eval_mul, hfr0, zero_mul]

private lemma denomPolyℂ_pt_add {f g : RatFunc ℝ} {s₀ : ℂ}
    (hf : (denomPolyℂ f).eval s₀ ≠ 0) (hg : (denomPolyℂ g).eval s₀ ≠ 0) :
    (denomPolyℂ (f + g)).eval s₀ ≠ 0 :=
  evalEntry_denom_dvd (RatFunc.denom_add_dvd f g) fun h0 ↦ by
    rw [Polynomial.map_mul, Polynomial.eval_mul] at h0
    exact mul_ne_zero hf hg h0

private lemma denomPolyℂ_pt_sub {f g : RatFunc ℝ} {s₀ : ℂ}
    (hf : (denomPolyℂ f).eval s₀ ≠ 0) (hg : (denomPolyℂ g).eval s₀ ≠ 0) :
    (denomPolyℂ (f - g)).eval s₀ ≠ 0 := by
  rw [sub_eq_add_neg]
  exact denomPolyℂ_pt_add hf (by simpa using hg)

private lemma denomPolyℂ_pt_mul {f g : RatFunc ℝ} {s₀ : ℂ}
    (hf : (denomPolyℂ f).eval s₀ ≠ 0) (hg : (denomPolyℂ g).eval s₀ ≠ 0) :
    (denomPolyℂ (f * g)).eval s₀ ≠ 0 :=
  evalEntry_denom_dvd (RatFunc.denom_mul_dvd f g) fun h0 ↦ by
    rw [Polynomial.map_mul, Polynomial.eval_mul] at h0
    exact mul_ne_zero hf hg h0

/-- **Unconditional SISO product regularity**: for a minimal SISO controller `(A_K, B_K, C_K)`
internally stabilizing `(A, B, C)` and a Jordan-subset truncation `K_r`, the perturbed loop
products `X * (K_r - K)`, `(K_r - K) * Y`, and `(K_r - K) * X` automatically belong to `RH_∞`
(even when `Δ = K - K_r` has unstable or imaginary-axis poles). -/
theorem siso_modal_closedLoop_products_memRHInf {n q q_r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    [Fintype q_r] [DecidableEq q_r]
    [Fintype m] [Unique m] [Fintype p] [DecidableEq p] [Unique p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    {A_Kr : Matrix q_r q_r ℝ} {B_Kr : Matrix q_r p ℝ} {C_Kr : Matrix m q_r ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K)
    (hK_obs : A_K.IsObservable C_K)
    {k : ℕ} {r : Fin k → ℕ} {μ : Fin k → ℂ} {hsum : ∑ i, r i = Fintype.card q}
    {B_blk : ∀ i, Matrix (Fin (r i)) p ℂ} {C_blk : ∀ i, Matrix m (Fin (r i)) ℂ}
    {P : (Matrix (Fin (Fintype.card q)) (Fin (Fintype.card q)) ℂ)ˣ}
    (hr_pos : ∀ i, 0 < r i)
    (hJ : P.val * (A_K.reindex (Fintype.equivFin q) (Fintype.equivFin q)).map Complex.ofRealHom *
        P.inv = Matrix.jordanNormalMatrix r μ hsum)
    (hK_sum : ratFuncRealToComplexMat (transferMatrix A_K B_K C_K) =
      ∑ i : Fin k, complexTransferMatrix (Matrix.upperJordanBlock (r i) (μ i))
        (B_blk i) (C_blk i))
    (S_drop : Finset (Fin k))
    (hKr_sum : ratFuncRealToComplexMat (transferMatrix A_Kr B_Kr C_Kr) =
      ∑ i ∈ S_dropᶜ, complexTransferMatrix (Matrix.upperJordanBlock (r i) (μ i))
        (B_blk i) (C_blk i)) :
    let G := transferMatrix A B C
    let K := transferMatrix A_K B_K C_K
    let K_r := transferMatrix A_Kr B_Kr C_Kr
    let Y := (1 - G * K)⁻¹
    let X := Y * G
    MemRHInf (X * (K_r - K)) ∧ MemRHInf ((K_r - K) * Y) ∧ MemRHInf ((K_r - K) * X) := by
  classical
  intro G K K_r Y X
  have hG_sp : IsStrictlyProper G := isStrictlyProper_transferMatrix A B C
  have hK_sp : IsStrictlyProper K := isStrictlyProper_transferMatrix A_K B_K C_K
  have hKr_sp : IsStrictlyProper K_r := isStrictlyProper_transferMatrix A_Kr B_Kr C_Kr
  have hΔ'_sp : IsStrictlyProper (K_r - K) := isStrictlyProper_sub hKr_sp hK_sp
  have hT_rhinf : MemRHInf (closedLoopTransfer G K) := (lemma_stability_frequency_forward hstab).2
  obtain ⟨hX_rh2, hXK_rh2, hY_rhinf, hKX_rh2, hKY_rh2⟩ :=
    closedLoop_blocks_memRH_of_memRHInf hG_sp hK_sp hT_rhinf
  have hKX_rh2' : MemRH2 (K * X) := by simpa [X, Y, Matrix.mul_assoc] using hKX_rh2
  have hμ_inj : Function.Injective μ :=
    jordan_eigenvalues_injective_of_isObservable hK_obs hr_pos hJ
  have hΔ_sum : ratFuncRealToComplexMat (K - K_r) =
      ∑ i ∈ S_drop, complexTransferMatrix (Matrix.upperJordanBlock (r i) (μ i))
        (B_blk i) (C_blk i) := by
    change ratFuncRealToComplexMat (transferMatrix A_K B_K C_K - transferMatrix A_Kr B_Kr C_Kr) = _
    have hmap_sub : ratFuncRealToComplexMat (transferMatrix A_K B_K C_K -
        transferMatrix A_Kr B_Kr C_Kr) =
        ratFuncRealToComplexMat (transferMatrix A_K B_K C_K) -
          ratFuncRealToComplexMat (transferMatrix A_Kr B_Kr C_Kr) :=
      Matrix.ext fun i j ↦ by simp [ratFuncRealToComplexMat_apply, map_sub]
    rw [hmap_sub, hK_sum, hKr_sum]
    have hpart := (Finset.sum_add_sum_compl S_drop fun i ↦
      complexTransferMatrix (Matrix.upperJordanBlock (r i) (μ i)) (B_blk i) (C_blk i)).symm
    rw [hpart]; abel
  have hKr_avoid : ∀ s₀ : ℂ, (denomPolyℂ ((K_r - K) default default)).eval s₀ = 0 →
      (denomPolyℂ (K_r default default)).eval s₀ ≠ 0 := fun s₀ hs₀ ↦ by
    have hΔ_neg : denomPolyℂ ((K_r - K) default default) =
        denomPolyℂ ((K - K_r) default default) := by
      rw [show (K_r - K) default default = -((K - K_r) default default) by simp]
      exact denomPolyℂ_neg _
    rw [hΔ_neg] at hs₀
    exact hasNoPole_of_jordan_subset r μ hμ_inj B_blk C_blk S_drop
      (by simpa [ratFuncRealToComplexMat_apply] using congrFun (congrFun hKr_sum default) default)
      (by simpa [ratFuncRealToComplexMat_apply] using congrFun (congrFun hΔ_sum default) default)
      hs₀
  have hXΔ'_pole : HasNoClosedRHPPole (X * (K_r - K)) := fun i j s₀ hs₀ ↦ by
    rw [Unique.eq_default i, Unique.eq_default j]
    by_cases h0 : (denomPolyℂ ((K_r - K) default default)).eval s₀ = 0
    · rw [Matrix.mul_sub, Matrix.sub_apply, siso_mul_default X K_r]
      exact denomPolyℂ_pt_sub
        (denomPolyℂ_pt_mul (hX_rh2.2 default default s₀ hs₀) (hKr_avoid s₀ h0))
        (hXK_rh2.2 default default s₀ hs₀)
    · rw [siso_mul_default X (K_r - K)]
      exact denomPolyℂ_pt_mul (hX_rh2.2 default default s₀ hs₀) h0
  have hΔ'Y_pole : HasNoClosedRHPPole ((K_r - K) * Y) := fun i j s₀ hs₀ ↦ by
    rw [Unique.eq_default i, Unique.eq_default j]
    by_cases h0 : (denomPolyℂ ((K_r - K) default default)).eval s₀ = 0
    · rw [Matrix.sub_mul, Matrix.sub_apply, siso_mul_default K_r Y]
      exact denomPolyℂ_pt_sub
        (denomPolyℂ_pt_mul (hKr_avoid s₀ h0) (hY_rhinf.2 default default s₀ hs₀))
        (hKY_rh2.2 default default s₀ hs₀)
    · rw [siso_mul_default (K_r - K) Y]
      exact denomPolyℂ_pt_mul h0 (hY_rhinf.2 default default s₀ hs₀)
  have hΔ'X_pole : HasNoClosedRHPPole ((K_r - K) * X) := fun i j s₀ hs₀ ↦ by
    rw [Unique.eq_default i, Unique.eq_default j]
    by_cases h0 : (denomPolyℂ ((K_r - K) default default)).eval s₀ = 0
    · rw [Matrix.sub_mul, Matrix.sub_apply, siso_mul_default K_r X]
      exact denomPolyℂ_pt_sub
        (denomPolyℂ_pt_mul (hKr_avoid s₀ h0) (hX_rh2.2 default default s₀ hs₀))
        (hKX_rh2'.2 default default s₀ hs₀)
    · rw [siso_mul_default (K_r - K) X]
      exact denomPolyℂ_pt_mul h0 (hX_rh2.2 default default s₀ hs₀)
  exact ⟨⟨(isStrictlyProper_mul_isProper hX_rh2.1 hΔ'_sp.isProper).isProper, hXΔ'_pole⟩,
    ⟨(isStrictlyProper_mul_isProper hΔ'_sp hY_rhinf.1).isProper, hΔ'Y_pole⟩,
    ⟨(isStrictlyProper_mul_isProper hΔ'_sp hX_rh2.1.isProper).isProper, hΔ'X_pole⟩⟩

end SISOJordanPoles

end Papers.arxiv_2211_16291
