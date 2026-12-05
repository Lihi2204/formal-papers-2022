module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Guo Liu, Zibu Liu, "Convergence of
   Oja's online principal component flow", arXiv:2202.11308, https://arxiv.org/abs/2202.11308.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2202_11308.ConvergenceRate
public import Papers.arxiv_2202_11308.Defs
public import Papers.arxiv_2202_11308.GlobalConvergence
public import Papers.arxiv_2202_11308.GlobalFlows
public import Papers.arxiv_2202_11308.MinorPerm

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2202_11308.CholeskyFormula

/-!
# Stable Manifolds, Rank Invariance, and Column Alignment for Oja's Flow

Formalization of Section 5.2.2 (Theorem 5.2, ,
`\eqref{eq:stablemanifolds}`; Corollary 5.1, ), Section 5.2.3
(4 × 4 example `\mb{Q_1}`), and the eigenvector Euclidean-norm convergence rate corollary of
Section 1.3 (`(205)`) / Section 5.3 for Jian-Guo Liu and Zibu Liu, *Convergence of Oja's online
principal component flow* (`arXiv:2202.11308`), together with the dynamical Erratum #3 witness on
`swapOrthogonal2`.

## Source correspondence

- Theorem 5.2 (, `\eqref{eq:stablemanifolds}`, Section 5.2.2,
  lines 853–911): `ojaLimitMatrix`, `ojaLimitMatrix_col`, `tendsto_of_hasDerivAt_ojaFlowField`,
  `tendsto_col_of_hasDerivAt_ojaFlowField`, `tendsto_ojaFlowSol_ojaLimitMatrix`,
  `tendsto_ojaFlowSol_col`, `mem_ojaStableManifold_ojaLimitMatrix`,
  `mem_ojaStableManifold_signedPerm_iff`, `mem_ojaStableManifold_diagonal_iff`.
- Corollary 5.1 (, Section 5.2.2, lines 913–944):
  `minorPerm_eq_of_hasDerivAt_ojaFlowField`, `minorPerm_ojaFlowSol`,
  `sign_minorPivotRatio_ojaFlowSol`.
- Section 5.2.3 (lines 945–967): `ojaLimitMatrix_ojaExampleQ1`,
  `tendsto_ojaFlowSol_ojaExampleQ1`, `ojaExampleQ1_nontrivial_benchmark`.
- Section 1.3 (`(205)`, lines 203–206) & Section 5.3:
  `exists_pos_l2Norm_col_sub_sign_single_le_exp_of_hasDerivAt`,
  `exists_pos_l2Norm_col_sub_sign_single_le_exp`.

## Formalization Notes

- **Erratum #3 dynamical witness (`\eqref{def:z_m}`, Theorem 5.2)**: on `swapOrthogonal2 ∈ O(2)`,
  `ojaFlowSol` stays constant at `swapOrthogonal2` (`swapOrthogonal2.col 0 = ![0, 1]`), matching
  `Real.sign (minorPivotRatio swapOrthogonal2 _ 1) • Pi.single 1 1`, whereas using
  `literalSortedMinorRatio swapOrthogonal2 _ 1 = -1` (omitting `(-1)^{\mathrm{inv}_m}`) yields
  `![0, -1] ≠ ![0, 1]` (`erratum3_ojaFlowSol_swapOrthogonal2_ne_literalSortedMinorRatio`).
- **Section 5.2.3 (`\mb{Q_1}`, line 964)**: `minorPivotRatio_ojaExampleQ1_three = √3` (positive,
  printed as `2√3`), giving the exact limit columns `-e₂, e₀, e₁, e₃`
  (`tendsto_ojaFlowSol_ojaExampleQ1`).
-/

public section

noncomputable section

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.Frobenius BigOperators

namespace Papers.arxiv_2202_11308

section StableManifoldHelpers

variable {n : ℕ}

/-- Every orthogonal matrix `Q ∈ O(n)` has unit determinant. -/
theorem isUnit_det_of_mem_orthogonalGroup {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : IsUnit Q.det := by
  have hmul : Q.det * Q.det = 1 := by
    have h := congr_arg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ)
    simpa [Matrix.det_mul, Matrix.det_transpose] using h
  exact isUnit_iff_exists_inv.mpr ⟨Q.det, hmul⟩

/-- The explicit limiting signed permutation matrix predicted by Theorem 5.2: column
`minorPerm Q₀ hQ₀ m` equals `Real.sign (minorPivotRatio Q₀ hQ₀ m) • Pi.single m (1 : ℝ)`. -/
def ojaLimitMatrix (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : IsUnit Q₀.det) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun m ↦ Real.sign (minorPivotRatio Q₀ hQ₀ m)) * (minorPerm Q₀ hQ₀).permMatrix ℝ

theorem ojaLimitMatrix_def (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : IsUnit Q₀.det) :
    ojaLimitMatrix Q₀ hQ₀ =
      Matrix.diagonal (fun m ↦ Real.sign (minorPivotRatio Q₀ hQ₀ m)) *
        (minorPerm Q₀ hQ₀).permMatrix ℝ := by rfl

private lemma permMatrix_apply_eq (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    σ.permMatrix ℝ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply]

@[simp]
theorem ojaLimitMatrix_apply (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : IsUnit Q₀.det) (i j : Fin n) :
    ojaLimitMatrix Q₀ hQ₀ i j =
      if minorPerm Q₀ hQ₀ i = j then Real.sign (minorPivotRatio Q₀ hQ₀ i) else 0 := by
  simp only [ojaLimitMatrix_def, Matrix.diagonal_mul, permMatrix_apply_eq]
  split_ifs <;> ring

@[simp]
theorem ojaLimitMatrix_col (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : IsUnit Q₀.det) (m : Fin n) :
    (ojaLimitMatrix Q₀ hQ₀).col (minorPerm Q₀ hQ₀ m) =
      Real.sign (minorPivotRatio Q₀ hQ₀ m) • Pi.single m (1 : ℝ) := by
  ext i
  simp only [Matrix.col_apply, ojaLimitMatrix_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    (minorPerm Q₀ hQ₀).injective.eq_iff]
  by_cases hi : i = m
  · subst hi; simp
  · simp [hi]

/-- `ojaLimitMatrix Q₀ hQ₀` belongs to the equilibrium set `signedPermSet n`. -/
theorem ojaLimitMatrix_mem_signedPermSet (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : IsUnit Q₀.det) :
    ojaLimitMatrix Q₀ hQ₀ ∈ signedPermSet n := by
  rw [mem_signedPermSet_iff]
  refine ⟨fun m ↦ Real.sign (minorPivotRatio Q₀ hQ₀ m), minorPerm Q₀ hQ₀, fun m ↦ ?_, rfl⟩
  rw [or_comm]
  exact Real.sign_apply_eq_of_ne_zero _ (minorPivotRatio_ne_zero Q₀ hQ₀ m)

/-- `ojaLimitMatrix Q₀ hQ₀` belongs to `O(n)`. -/
theorem ojaLimitMatrix_mem_orthogonalGroup (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : IsUnit Q₀.det) :
    ojaLimitMatrix Q₀ hQ₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  mem_orthogonalGroup_of_mem_signedPermSet (ojaLimitMatrix_mem_signedPermSet Q₀ hQ₀)

/-- When all leading principal minors of `Q₀` are nonzero, `ojaLimitMatrix Q₀ hQ₀` is diagonal. -/
theorem ojaLimitMatrix_eq_diagonal_of_hasAllLeadingPrincipalMinors
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : IsUnit Q₀.det)
    (hlead : HasAllLeadingPrincipalMinors Q₀) :
    ojaLimitMatrix Q₀ hQ₀ = Matrix.diagonal (fun m ↦ Real.sign (minorPivotRatio Q₀ hQ₀ m)) := by
  rw [ojaLimitMatrix_def, (minorPerm_eq_refl_iff_hasAllLeadingPrincipalMinors Q₀ hQ₀).mpr hlead]
  simp

private lemma exp_smul_diagonal {c : ℝ} (lmb : Fin n → ℝ) :
    NormedSpace.exp (c • Matrix.diagonal lmb) = Matrix.diagonal fun i ↦ Real.exp (c * lmb i) := by
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1; ext i; simp [Pi.coe_exp, Real.exp_eq_exp_ℝ]

private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : α ↦ (0 : β))
  | insert a s ha ih =>
      rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
        funext fun x ↦ Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum_finset {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {s : Set α} (S : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ S, ContinuousOn (f i) s) : ContinuousOn (fun x ↦ ∑ i ∈ S, f i x) s :=
  (Finset.sum_induction f (fun g ↦ ContinuousOn g s) (fun _ _ ha hb ↦ ha.add hb)
    continuousOn_const hf).congr fun x _ ↦ (Finset.sum_apply x S f).symm

private lemma tendsto_sum_finset {ι α : Type*} [TopologicalSpace α] [AddCommMonoid α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℝ → α} {L : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
      have h1 := (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      simpa only [Finset.sum_insert ha] using h1

private lemma tendsto_abs_exp_div_ojaColumnNormFactor_atTop_of_lt {lmb : Fin n → ℝ}
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (hQ_cont : ContinuousOn Q (Set.Ici 0))
    {k m p : Fin n} (hmp : m < p) (hlmb : StrictAnti lmb) {εp : ℝ} (hεp : εp = 1 ∨ εp = -1)
    (hcol_lim : Tendsto (fun t ↦ (Q t).col k) atTop (𝓝 (εp • Pi.single p (1 : ℝ)))) :
    Tendsto (fun t ↦ Real.exp (lmb m * t) / ojaColumnNormFactor (Matrix.diagonal lmb) Q k t)
      atTop atTop := by
  let g : ℝ → ℝ := fun s ↦ (Q s).col k ⬝ᵥ (Matrix.diagonal lmb *ᵥ (Q s).col k)
  have hg_cont : ContinuousOn g (Set.Ici 0) := by
    have hE (r : Fin n) : ContinuousOn (fun s ↦ Q s r k) (Set.Ici 0) :=
      (continuous_matrixEntry r k).comp_continuousOn hQ_cont
    have hg_eq : g = fun s ↦ ∑ r : Fin n, Q s r k * (lmb r * Q s r k) := by
      funext s
      simp only [g, dotProduct, Matrix.mulVec_diagonal, Matrix.col_apply]
    rw [hg_eq]
    refine continuousOn_sum_finset Finset.univ fun r _ ↦ (hE r).mul (continuousOn_const.mul (hE r))
  have hg_lim : Tendsto g atTop (𝓝 (lmb p)) := by
    have hmul : Continuous fun v : Fin n → ℝ ↦ v ⬝ᵥ (Matrix.diagonal lmb *ᵥ v) := by
      rw [show (fun v : Fin n → ℝ ↦ v ⬝ᵥ (Matrix.diagonal lmb *ᵥ v)) =
          fun v ↦ ∑ r : Fin n, v r * (lmb r * v r) from funext fun v ↦ by
        simp [dotProduct, Matrix.mulVec_diagonal]]
      exact continuous_sum_finset Finset.univ fun r _ ↦
        (continuous_apply r).mul (continuous_const.mul (continuous_apply r))
    have hlim := (hmul.continuousAt.tendsto.comp hcol_lim)
    have hval : (εp • Pi.single p (1 : ℝ)) ⬝ᵥ
        (Matrix.diagonal lmb *ᵥ (εp • Pi.single p (1 : ℝ))) = lmb p := by
      have hsq : εp * εp = 1 := by rcases hεp with rfl | rfl <;> ring
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte, mul_one]; calc εp * (lmb p * εp) = lmb p * (εp * εp) := by ring
          _ = lmb p := by rw [hsq, mul_one]
      · intro r _ hrp; simp [hrp]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    rwa [hval] at hlim
  let δ : ℝ := (lmb m - lmb p) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr (hlmb hmp))
  obtain ⟨T, hT_mem⟩ := eventually_atTop.mp (hg_lim.eventually (gt_mem_nhds
    (show lmb p < lmb p + δ by linarith)))
  let T₁ : ℝ := max T 0
  have hbound : ∀ t ≥ T₁, lmb m * T₁ - (∫ s in (0 : ℝ)..T₁, g s) + δ * (t - T₁) ≤
      lmb m * t - ∫ s in (0 : ℝ)..t, g s := by
    intro t ht
    have h0T₁ : 0 ≤ T₁ := le_max_right T 0
    have uIcc_sub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Set.uIcc a b ⊆ Set.Ici 0 :=
      fun _ hx ↦ (le_min ha hb).trans hx.1
    have hsplit : ∫ s in (0 : ℝ)..t, g s =
        (∫ s in (0 : ℝ)..T₁, g s) + ∫ s in T₁..t, g s := by
      have hi1 : IntervalIntegrable g MeasureTheory.volume 0 T₁ :=
        (hg_cont.mono (uIcc_sub 0 T₁ le_rfl h0T₁)).intervalIntegrable
      have hi2 : IntervalIntegrable g MeasureTheory.volume T₁ t :=
        (hg_cont.mono (uIcc_sub T₁ t h0T₁ (h0T₁.trans ht))).intervalIntegrable
      exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    have hi_le : ∫ s in T₁..t, g s ≤ (lmb m - δ) * (t - T₁) := by
      have hi_g : IntervalIntegrable g MeasureTheory.volume T₁ t :=
        (hg_cont.mono (uIcc_sub T₁ t h0T₁ (h0T₁.trans ht))).intervalIntegrable
      have hconst := intervalIntegral.integral_const (a := T₁) (b := t) (c := lmb m - δ)
      simp only [smul_eq_mul, mul_comm (t - T₁)] at hconst
      rw [← hconst]
      refine intervalIntegral.integral_mono_on ht hi_g intervalIntegrable_const fun s hs ↦ ?_
      have hsT : T ≤ s := (le_max_left T 0).trans hs.1
      have hgs := hT_mem s hsT
      dsimp only [δ] at hgs ⊢
      linarith
    rw [hsplit]
    linarith
  have hlin : Tendsto (fun t ↦ lmb m * T₁ - (∫ s in (0 : ℝ)..T₁, g s) + δ * (t - T₁))
      atTop atTop :=
    tendsto_atTop_add_const_left atTop _
      (Tendsto.const_mul_atTop hδ (tendsto_atTop_add_const_right atTop (-T₁) tendsto_id))
  have hexp_eq (t : ℝ) : Real.exp (lmb m * t) / ojaColumnNormFactor (Matrix.diagonal lmb) Q k t =
      Real.exp (lmb m * t - ∫ s in (0 : ℝ)..t, g s) := by
    rw [ojaColumnNormFactor_def, Real.exp_sub]
  simp_rw [hexp_eq]
  refine Real.tendsto_exp_atTop.comp ?_
  exact tendsto_atTop_mono' atTop (eventually_ge_atTop T₁ |>.mono fun t ht ↦ hbound t ht) hlin

end StableManifoldHelpers

section Theorem52

variable {n : ℕ}

/-- **Theorem 5.2 (, `\eqref{eq:stablemanifolds}`) — forward
solution form**: for strictly decreasing `lmb`, any forward solution `Q` of
`\dot Q = ojaFlowField (diag lmb) Q` starting at `Q₀ ∈ O(n)` converges as `t → ∞` to the
explicit equilibrium `ojaLimitMatrix Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀)`. -/
theorem tendsto_of_hasDerivAt_ojaFlowField {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaFlowField (Matrix.diagonal lmb) (Q t)) t) :
    Tendsto Q atTop (𝓝 (ojaLimitMatrix Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀))) := by
  have heq : Set.EqOn Q (ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀)
      (Set.Ici 0) :=
    eqOn_Ici_ojaFlowSol (Matrix.isSymm_diagonal lmb) hQ₀ h0 hQ
  obtain ⟨Q_star, hQ_star_mem, hlim_sol⟩ := tendsto_ojaFlowSol hlmb.injective Q₀ hQ₀
  have hlim : Tendsto Q atTop (𝓝 Q_star) :=
    hlim_sol.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (heq ht).symm)
  rw [mem_signedPermSet_iff] at hQ_star_mem
  rcases hQ_star_mem with ⟨ε, τ, hε, rfl⟩
  let hdet := isUnit_det_of_mem_orthogonalGroup hQ₀
  let σ : Equiv.Perm (Fin n) := minorPerm Q₀ hdet
  let z : Fin n → ℝ := minorPivotRatio Q₀ hdet
  have hQ_cont : ContinuousOn Q (Set.Ici 0) := fun t ht ↦ (hQ t ht).continuousAt.continuousWithinAt
  have hclaim : ∀ k (m : Fin n), m.val = k → τ m = σ m ∧ ε m = Real.sign (z m) := fun k ↦
    Nat.strong_induction_on k fun k ih m hm ↦ by
      let colIdx := σ m
      let p : Fin n := τ.symm colIdx
      have hτp : τ p = colIdx := τ.apply_symm_apply colIdx
      have hnot_lt : ¬ p < m := by
        intro hpm
        have hih := (ih p.val (hm ▸ hpm) p rfl).1
        exact hpm.ne (σ.injective (hih.symm.trans hτp))
      have hcol_lim : Tendsto (fun t ↦ (Q t).col colIdx) atTop (𝓝 (ε p • Pi.single p (1 : ℝ))) := by
        have hmap : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.col colIdx :=
          continuous_pi fun r ↦ continuous_matrixEntry r colIdx
        have hcomp := hmap.continuousAt.tendsto.comp hlim
        have hcol_eq : (Matrix.diagonal ε * τ.permMatrix ℝ).col colIdx =
            ε p • Pi.single p (1 : ℝ) := by
          ext r
          by_cases hr : r = p
          · subst hr; simp [Matrix.col_apply, Matrix.diagonal_mul, hτp]
          · have hne : τ r ≠ colIdx := fun h ↦ hr (τ.injective (h.trans hτp.symm))
            simp [Matrix.col_apply, Matrix.diagonal_mul, hr, hne]
        rwa [hcol_eq] at hcomp
      have hm_le_p : m ≤ p := le_of_not_gt hnot_lt
      let c := minorRowComb Q₀ hdet m
      have hrow_elim : ∀ t ≥ 0,
          Q t m colIdx =
            (∑ i : Fin m.val, c i * Real.exp ((lmb m - lmb ⟨i.val, i.is_lt.trans m.is_lt⟩) * t) *
                Q t ⟨i.val, i.is_lt.trans m.is_lt⟩ colIdx) +
              (Real.exp (lmb m * t) / ojaColumnNormFactor (Matrix.diagonal lmb) Q colIdx t) *
                z m := by
        intro t ht
        have hrep := col_exp_neg_smul_mul_eq_sum_ojaFactorG
          (Matrix.isSymm_diagonal lmb) hQ₀ h0 hQ colIdx ht
        have hcomp (r : Fin n) :
            Real.exp (-t * lmb r) * Q t r colIdx =
              ∑ l ∈ Finset.Iic colIdx, ojaFactorG (Matrix.diagonal lmb) Q t l colIdx * Q₀ r l := by
          have hr := congr_fun hrep r
          simp only [Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            exp_smul_diagonal, Matrix.diagonal_mul] at hr
          simpa using hr
        have hsub :
            ∑ l ∈ Finset.Iic colIdx, ojaFactorG (Matrix.diagonal lmb) Q t l colIdx * Q₀ m l =
            (∑ i : Fin m.val, c i * ∑ l ∈ Finset.Iic colIdx,
                ojaFactorG (Matrix.diagonal lmb) Q t l colIdx *
                  Q₀ ⟨i.val, i.is_lt.trans m.is_lt⟩ l) +
              (1 / ojaColumnNormFactor (Matrix.diagonal lmb) Q colIdx t) * z m := by
          calc ∑ l ∈ Finset.Iic colIdx, ojaFactorG (Matrix.diagonal lmb) Q t l colIdx * Q₀ m l
              = ∑ l ∈ Finset.Iic colIdx,
                  ((∑ i : Fin m.val, c i * (ojaFactorG (Matrix.diagonal lmb) Q t l colIdx *
                      Q₀ ⟨i.val, i.is_lt.trans m.is_lt⟩ l)) +
                    (if l = colIdx then
                      ojaFactorG (Matrix.diagonal lmb) Q t l colIdx * z m else 0)) := by
                refine Finset.sum_congr rfl fun l hl ↦ ?_
                rw [submatrix_row_eq_minorRowComb_add_minorPivotRatio Q₀ hdet m l
                  (Finset.mem_Iic.mp hl)]
                rw [mul_add, Finset.mul_sum]
                congr 1
                · refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [c]; ring
                · split_ifs <;> simp [z]
            _ = (∑ l ∈ Finset.Iic colIdx, ∑ i : Fin m.val,
                    c i * (ojaFactorG (Matrix.diagonal lmb) Q t l colIdx *
                      Q₀ ⟨i.val, i.is_lt.trans m.is_lt⟩ l)) +
                  ∑ l ∈ Finset.Iic colIdx,
                    (if l = colIdx then
                      ojaFactorG (Matrix.diagonal lmb) Q t l colIdx * z m else 0) :=
                Finset.sum_add_distrib
            _ = _ := by
                congr 1
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [← Finset.mul_sum]
                · rw [Finset.sum_ite_eq' (Finset.Iic colIdx) colIdx]
                  simp [Finset.mem_Iic, ojaFactorG_diag]
        have hm_eq := hcomp m
        rw [hsub] at hm_eq
        have hmul := congr_arg (Real.exp (t * lmb m) * ·) hm_eq
        rw [← mul_assoc, ← Real.exp_add, show t * lmb m + -t * lmb m = 0 by ring,
          Real.exp_zero, one_mul] at hmul
        rw [hmul, mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← hcomp ⟨i.val, i.is_lt.trans m.is_lt⟩]
          have hexp : Real.exp (t * lmb m) * Real.exp (-t * lmb ⟨i.val, i.is_lt.trans m.is_lt⟩) =
              Real.exp ((lmb m - lmb ⟨i.val, i.is_lt.trans m.is_lt⟩) * t) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.exp (t * lmb m) *
                (c i * (Real.exp (-t * lmb ⟨i.val, i.is_lt.trans m.is_lt⟩) *
                  Q t ⟨i.val, i.is_lt.trans m.is_lt⟩ colIdx))
              = c i * (Real.exp (t * lmb m) *
                  Real.exp (-t * lmb ⟨i.val, i.is_lt.trans m.is_lt⟩)) *
                  Q t ⟨i.val, i.is_lt.trans m.is_lt⟩ colIdx := by ring
            _ = _ := by rw [hexp]
        · rw [mul_comm (lmb m) t]; ring
      have hsum_lim : Tendsto (fun t ↦
          ∑ i : Fin m.val, c i * Real.exp ((lmb m - lmb ⟨i.val, i.is_lt.trans m.is_lt⟩) * t) *
            Q t ⟨i.val, i.is_lt.trans m.is_lt⟩ colIdx) atTop (𝓝 0) := by
        have h0 : (0 : ℝ) = ∑ _i : Fin m.val, (0 : ℝ) := by simp
        rw [h0]
        refine tendsto_sum_finset Finset.univ fun i _ ↦ ?_
        have him : (⟨i.val, i.is_lt.trans m.is_lt⟩ : Fin n) < m := i.is_lt
        have hdiff_neg : lmb m - lmb ⟨i.val, i.is_lt.trans m.is_lt⟩ < 0 := sub_neg.mpr (hlmb him)
        have hexp0 : Tendsto (fun t ↦
            Real.exp ((lmb m - lmb ⟨i.val, i.is_lt.trans m.is_lt⟩) * t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hdiff_neg)
        have hQ_lim : Tendsto (fun t ↦ Q t ⟨i.val, i.is_lt.trans m.is_lt⟩ colIdx) atTop
            (𝓝 ((Matrix.diagonal ε * τ.permMatrix ℝ) ⟨i.val, i.is_lt.trans m.is_lt⟩ colIdx)) :=
          ((continuous_matrixEntry ⟨i.val, i.is_lt.trans m.is_lt⟩ colIdx).continuousAt.tendsto.comp
            hlim)
        simpa using (tendsto_const_nhds.mul hexp0).mul hQ_lim
      have hm_eq_p : m = p := by
        by_contra hne
        have hmp : m < p := lt_of_le_of_ne hm_le_p hne
        have hpos_ratio := tendsto_abs_exp_div_ojaColumnNormFactor_atTop_of_lt
          hQ_cont hmp hlmb (hε p) hcol_lim
        have hz_ne : z m ≠ 0 := minorPivotRatio_ne_zero Q₀ hdet m
        have hdiff_lim : Tendsto (fun t ↦
            (Real.exp (lmb m * t) / ojaColumnNormFactor (Matrix.diagonal lmb) Q colIdx t) *
              z m) atTop (𝓝 ((Matrix.diagonal ε * τ.permMatrix ℝ) m colIdx - 0)) := by
          have hQm : Tendsto (fun t ↦ Q t m colIdx) atTop
              (𝓝 ((Matrix.diagonal ε * τ.permMatrix ℝ) m colIdx)) :=
            (continuous_matrixEntry m colIdx).continuousAt.tendsto.comp hlim
          exact (hQm.sub hsum_lim).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
            rw [hrow_elim t ht]; ring)
        have habs_lim : Tendsto (fun t ↦
            |Real.exp (lmb m * t) / ojaColumnNormFactor (Matrix.diagonal lmb) Q colIdx t| *
              |z m|) atTop atTop := by
          refine Tendsto.atTop_mul_const (abs_pos.mpr hz_ne) ?_
          exact hpos_ratio.congr' (Eventually.of_forall fun t ↦
            (abs_of_pos (div_pos (Real.exp_pos _) (ojaColumnNormFactor_pos _ _ _ _))).symm)
        have habs_nhds : Tendsto (fun t ↦
            |Real.exp (lmb m * t) / ojaColumnNormFactor (Matrix.diagonal lmb) Q colIdx t| *
              |z m|) atTop (𝓝 |(Matrix.diagonal ε * τ.permMatrix ℝ) m colIdx - 0|) := by
          simpa only [← abs_mul] using hdiff_lim.abs
        exact not_tendsto_nhds_of_tendsto_atTop habs_lim _ habs_nhds
      have hτm : τ m = σ m := by nth_rw 1 [hm_eq_p]; exact hτp
      have hzm_lim : Tendsto (fun t ↦
          (Real.exp (lmb m * t) / ojaColumnNormFactor (Matrix.diagonal lmb) Q colIdx t) * z m)
          atTop (𝓝 (ε m)) := by
        have hQm : Tendsto (fun t ↦ Q t m colIdx) atTop
            (𝓝 ((Matrix.diagonal ε * τ.permMatrix ℝ) m colIdx)) :=
          (continuous_matrixEntry m colIdx).continuousAt.tendsto.comp hlim
        have hval : (Matrix.diagonal ε * τ.permMatrix ℝ) m colIdx = ε m := by
          simp [Matrix.diagonal_mul, colIdx, hτm]
        rw [hval] at hQm
        simpa only [sub_zero] using (hQm.sub hsum_lim).congr'
          ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by rw [hrow_elim t ht]; ring)
      have hsign : ε m = Real.sign (z m) := by
        rcases lt_trichotomy (z m) 0 with hneg | hz0 | hpos
        · have hle : ε m ≤ 0 := le_of_tendsto hzm_lim (Eventually.of_forall fun t ↦
            mul_nonpos_of_nonneg_of_nonpos
              (div_pos (Real.exp_pos _) (ojaColumnNormFactor_pos _ _ _ _)).le hneg.le)
          rcases hε m with h1 | h1
          · linarith
          · rw [h1, Real.sign_of_neg hneg]
        · exact absurd hz0 (minorPivotRatio_ne_zero Q₀ hdet m)
        · have hge : 0 ≤ ε m := ge_of_tendsto hzm_lim (Eventually.of_forall fun t ↦
            mul_nonneg (div_pos (Real.exp_pos _) (ojaColumnNormFactor_pos _ _ _ _)).le hpos.le)
          rcases hε m with h1 | h1
          · rw [h1, Real.sign_of_pos hpos]
          · linarith
      exact ⟨hτm, hsign⟩
  have hQ_eq : Matrix.diagonal ε * τ.permMatrix ℝ = ojaLimitMatrix Q₀ hdet := by
    rw [ojaLimitMatrix_def]
    have hε_eq : ε = fun m ↦ Real.sign (z m) := funext fun m ↦ (hclaim m.val m rfl).2
    have hτ_eq : τ = σ := Equiv.ext fun m ↦ (hclaim m.val m rfl).1
    rw [hε_eq, hτ_eq]
  rwa [hQ_eq] at hlim

/-- **Theorem 5.2 (, `\eqref{eq:stablemanifolds}`) — columnwise
form for arbitrary forward solutions**: column `minorPerm Q₀ hQ₀_det m` of `Q(t)` converges to
`Real.sign (minorPivotRatio Q₀ hQ₀_det m) • e_m`. -/
theorem tendsto_col_of_hasDerivAt_ojaFlowField {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaFlowField (Matrix.diagonal lmb) (Q t)) t) (m : Fin n) :
    Tendsto (fun t ↦ (Q t).col (minorPerm Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀) m)) atTop
      (𝓝 (Real.sign (minorPivotRatio Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀) m) •
        Pi.single m (1 : ℝ))) := by
  have hmap : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦
      M.col (minorPerm Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀) m) :=
    continuous_pi fun r ↦ continuous_matrixEntry r _
  simpa only [Function.comp_def, ojaLimitMatrix_col] using
    hmap.continuousAt.tendsto.comp (tendsto_of_hasDerivAt_ojaFlowField hlmb hQ₀ h0 hQ)

/-- **Theorem 5.2 for `ojaFlowSol`**: full matrix convergence to
`ojaLimitMatrix Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀)`. -/
theorem tendsto_ojaFlowSol_ojaLimitMatrix {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Tendsto (ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀) atTop
      (𝓝 (ojaLimitMatrix Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀))) :=
  tendsto_of_hasDerivAt_ojaFlowField hlmb hQ₀
    (ojaFlowSol_zero (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀)
    (fun t _ ↦ hasDerivAt_ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ t)

/-- **Theorem 5.2 (, `\eqref{eq:stablemanifolds}`) for `ojaFlowSol`**:
columnwise limit `q_{σ_m(Q₀)}(t) → sgn(z_m) e_m`. -/
theorem tendsto_ojaFlowSol_col {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (m : Fin n) :
    Tendsto
      (fun t ↦ (ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ t).col
        (minorPerm Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀) m))
      atTop
      (𝓝 (Real.sign (minorPivotRatio Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀) m) •
        Pi.single m (1 : ℝ))) :=
  tendsto_col_of_hasDerivAt_ojaFlowField hlmb hQ₀
    (ojaFlowSol_zero (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀)
    (fun t _ ↦ hasDerivAt_ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ t)
    m

/-- Every `Q₀ ∈ O(n)` belongs to `ojaStableManifold (Matrix.diagonal lmb) _ (ojaLimitMatrix Q₀ _)`.
-/
theorem mem_ojaStableManifold_ojaLimitMatrix {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Q₀ ∈ ojaStableManifold (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb)
      (ojaLimitMatrix Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀)) :=
  (mem_ojaStableManifold_iff_tendsto (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) hQ₀).mpr
    (tendsto_ojaFlowSol_ojaLimitMatrix hlmb Q₀ hQ₀)

/-- **Complete explicit characterization of all stable manifolds (`\eqref{eq:stablemanifolds}`)**:
for an equilibrium `Q_* = diag ε * σ.permMatrix ℝ ∈ signedPermSet n` (with `ε m ∈ {1, -1}`),
`Q₀ ∈ ojaStableManifold (Matrix.diagonal lmb) _ Q_*` iff `Q₀ ∈ O(n)`, `minorPerm Q₀ _ = σ`, and
`∀ m, Real.sign (minorPivotRatio Q₀ _ m) = ε m`. -/
theorem mem_ojaStableManifold_signedPerm_iff {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    {ε : Fin n → ℝ} (hε : ∀ m, ε m = 1 ∨ ε m = -1) (σ : Equiv.Perm (Fin n))
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) :
    Q₀ ∈ ojaStableManifold (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb)
        (Matrix.diagonal ε * σ.permMatrix ℝ) ↔
      ∃ hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ,
        let hdet := isUnit_det_of_mem_orthogonalGroup hQ₀
        minorPerm Q₀ hdet = σ ∧ ∀ m : Fin n, Real.sign (minorPivotRatio Q₀ hdet m) = ε m := by
  constructor
  · intro hmem
    have hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      mem_orthogonalGroup_of_mem_ojaStableManifold _ _ hmem
    have hlim :=
      (mem_ojaStableManifold_iff_tendsto (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) hQ₀).mp
        hmem
    have heq := tendsto_nhds_unique (tendsto_ojaFlowSol_ojaLimitMatrix hlmb Q₀ hQ₀) hlim
    refine ⟨hQ₀, ?_, ?_⟩
    · refine Equiv.ext fun m ↦ ?_
      by_contra hne
      have hval := congr_fun (congr_fun heq m) (σ m)
      have hnot : minorPerm Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀) m ≠ σ m := hne
      simp only [ojaLimitMatrix_apply, hnot, ↓reduceIte, Matrix.diagonal_mul, permMatrix_apply_eq]
        at hval
      rcases hε m with h1 | h1 <;> linarith
    · intro m
      have hσ : minorPerm Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀) = σ := by
        refine Equiv.ext fun k ↦ ?_
        by_contra hne
        have hval := congr_fun (congr_fun heq k) (σ k)
        simp only [ojaLimitMatrix_apply, hne, ↓reduceIte, Matrix.diagonal_mul, permMatrix_apply_eq]
          at hval
        rcases hε k with h1 | h1 <;> linarith
      have hval := congr_fun (congr_fun heq m) (σ m)
      simp only [ojaLimitMatrix_apply, hσ, ↓reduceIte, Matrix.diagonal_mul, permMatrix_apply_eq,
        mul_one] at hval
      exact hval
  · rintro ⟨hQ₀, hperm, hsign⟩
    have hdet := isUnit_det_of_mem_orthogonalGroup hQ₀
    have heq : ojaLimitMatrix Q₀ hdet = Matrix.diagonal ε * σ.permMatrix ℝ := by
      rw [ojaLimitMatrix_def, hperm, show (fun m ↦ Real.sign (minorPivotRatio Q₀ hdet m)) = ε from
        funext hsign]
    rw [← heq]
    exact mem_ojaStableManifold_ojaLimitMatrix hlmb Q₀ hQ₀

/-- Specialization of `mem_ojaStableManifold_signedPerm_iff` to stable diagonal equilibria
`Matrix.diagonal ε` (`\eqref{eq:stable}` and `\eqref{eq:stablecondition}`). -/
theorem mem_ojaStableManifold_diagonal_iff {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    {ε : Fin n → ℝ} (hε : ∀ m, ε m = 1 ∨ ε m = -1) (Q₀ : Matrix (Fin n) (Fin n) ℝ) :
    Q₀ ∈ ojaStableManifold (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb)
        (Matrix.diagonal ε) ↔
      ∃ hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ,
        HasAllLeadingPrincipalMinors Q₀ ∧
          ∀ m : Fin n,
            Real.sign (minorPivotRatio Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀) m) = ε m := by
  have heq : Matrix.diagonal ε * (1 : Equiv.Perm (Fin n)).permMatrix ℝ = Matrix.diagonal ε := by
    simp
  rw [← heq, mem_ojaStableManifold_signedPerm_iff hlmb hε 1 Q₀]
  constructor
  · rintro ⟨hQ₀, hperm, hsign⟩
    have hlead := (minorPerm_eq_refl_iff_hasAllLeadingPrincipalMinors Q₀
      (isUnit_det_of_mem_orthogonalGroup hQ₀)).mp hperm
    exact ⟨hQ₀, hlead, hsign⟩
  · rintro ⟨hQ₀, hlead, hsign⟩
    have hperm := (minorPerm_eq_refl_iff_hasAllLeadingPrincipalMinors Q₀
      (isUnit_det_of_mem_orthogonalGroup hQ₀)).mpr hlead
    exact ⟨hQ₀, hperm, hsign⟩

/-- **Erratum #3 dynamical stationary witness (`\eqref{def:z_m}`, Theorem 5.2)**: starting at the
orthogonal equilibrium `swapOrthogonal2 ∈ signedPermSet 2`, `ojaFlowSol` stays constant at
`swapOrthogonal2`, whose column `minorPerm swapOrthogonal2 _ 1 = 0` is `![0, 1]`. This matches
`Real.sign (minorPivotRatio swapOrthogonal2 _ 1) • Pi.single 1 1` and refutes the un-signed sorted
minor ratio formula `Real.sign (literalSortedMinorRatio swapOrthogonal2 _ 1) • Pi.single 1 1`
(which equals `![0, -1]`). -/
theorem erratum3_ojaFlowSol_swapOrthogonal2_ne_literalSortedMinorRatio
    (lmb : Fin 2 → ℝ) :
    let hQ₀ := swapOrthogonal2_mem_orthogonalGroup
    let hdet := isUnit_det_swapOrthogonal2
    (∀ t : ℝ, ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb)
      swapOrthogonal2 hQ₀ t = swapOrthogonal2) ∧
      Tendsto (fun t ↦ (ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb)
          swapOrthogonal2 hQ₀ t).col (minorPerm swapOrthogonal2 hdet 1)) atTop
        (𝓝 (Real.sign (minorPivotRatio swapOrthogonal2 hdet 1) • Pi.single (1 : Fin 2) (1 : ℝ))) ∧
      ¬ Tendsto (fun t ↦ (ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb)
          swapOrthogonal2 hQ₀ t).col (minorPerm swapOrthogonal2 hdet 1)) atTop
        (𝓝 (Real.sign (literalSortedMinorRatio swapOrthogonal2 hdet 1) •
          Pi.single (1 : Fin 2) (1 : ℝ))) := by
  dsimp only
  have hmem : swapOrthogonal2 ∈ signedPermSet 2 := by
    rw [mem_signedPermSet_iff]
    refine ⟨fun _ ↦ 1, Equiv.swap 0 1, fun _ ↦ Or.inl rfl, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [swapOrthogonal2_def]
  have hconst : ∀ t : ℝ, ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb)
      swapOrthogonal2 swapOrthogonal2_mem_orthogonalGroup t = swapOrthogonal2 :=
    ojaFlowSol_eq_const_of_mem_signedPermSet lmb hmem swapOrthogonal2_mem_orthogonalGroup
  have hcol_eq : swapOrthogonal2.col (minorPerm swapOrthogonal2 isUnit_det_swapOrthogonal2 1) =
      Real.sign (minorPivotRatio swapOrthogonal2 isUnit_det_swapOrthogonal2 1) •
        Pi.single (1 : Fin 2) (1 : ℝ) := by
    rw [minorPerm_swapOrthogonal2_one, minorPivotRatio_swapOrthogonal2_one, Real.sign_one,
      one_smul]
    ext i; fin_cases i <;> simp [swapOrthogonal2_def]
  have hcol_ne : swapOrthogonal2.col (minorPerm swapOrthogonal2 isUnit_det_swapOrthogonal2 1) ≠
      Real.sign (literalSortedMinorRatio swapOrthogonal2 isUnit_det_swapOrthogonal2 1) •
        Pi.single (1 : Fin 2) (1 : ℝ) := by
    have hs : Real.sign (-1 : ℝ) = -1 := Real.sign_of_neg (by norm_num)
    rw [hcol_eq, minorPivotRatio_swapOrthogonal2_one, Real.sign_one,
      literalSortedMinorRatio_swapOrthogonal2_one, hs]
    intro heq
    have h1 := congr_fun heq 1
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte] at h1
    norm_num at h1
  refine ⟨hconst, ?_, ?_⟩
  · simpa only [hconst, hcol_eq] using tendsto_const_nhds
  · intro hbad
    exact hcol_ne (tendsto_nhds_unique (by simpa only [hconst] using tendsto_const_nhds) hbad)

end Theorem52

section Corollary51AndExample

variable {n : ℕ}

private lemma hasDerivAt_ojaFlowSol_shift {lmb : Fin n → ℝ}
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (t s : ℝ) :
    HasDerivAt
      (fun u ↦ ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ (u + t))
      (ojaFlowField (Matrix.diagonal lmb)
        (ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ (s + t)))
      s := by
  rw [hasDerivAt_matrix_iff]
  intro r c
  exact ((hasDerivAt_matrix_iff.mp (hasDerivAt_ojaFlowSol (Matrix.diagonal lmb)
    (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ (s + t))) r c).comp_add_const s t

/-- **Corollary 5.1 — forward solution form**: along any forward
solution `Q` of `\dot Q = ojaFlowField (diag lmb) Q` starting at `Q₀ ∈ O(n)` with strictly
decreasing `lmb`, `minorPerm (Q t) _ = minorPerm Q₀ _` for all `t ≥ 0`. -/
theorem minorPerm_eq_of_hasDerivAt_ojaFlowField {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaFlowField (Matrix.diagonal lmb) (Q t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    minorPerm (Q t) (isUnit_det_of_mem_orthogonalGroup
        (mem_orthogonalGroup_of_hasDerivAt_ojaFlowField (Matrix.isSymm_diagonal lmb)
          (h0 ▸ hQ₀) hQ t ht)) =
      minorPerm Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀) := by
  have heq : Set.EqOn Q (ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀)
      (Set.Ici 0) :=
    eqOn_Ici_ojaFlowSol (Matrix.isSymm_diagonal lmb) hQ₀ h0 hQ
  let R : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦
    ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ (s + t)
  have hQt_mem : Q t ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    mem_orthogonalGroup_of_hasDerivAt_ojaFlowField (Matrix.isSymm_diagonal lmb) (h0 ▸ hQ₀) hQ t ht
  have hR0 : R 0 = Q t := by simp only [R, zero_add, heq ht]
  have hR_deriv : ∀ s ≥ 0, HasDerivAt R (ojaFlowField (Matrix.diagonal lmb) (R s)) s :=
    fun s _ ↦ hasDerivAt_ojaFlowSol_shift Q₀ hQ₀ t s
  have hlim_R1 := tendsto_of_hasDerivAt_ojaFlowField hlmb hQt_mem hR0 hR_deriv
  have hlim_R2 : Tendsto R atTop
      (𝓝 (ojaLimitMatrix Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀))) :=
    (tendsto_ojaFlowSol_ojaLimitMatrix hlmb Q₀ hQ₀).comp (tendsto_atTop_add_const_right atTop t
      tendsto_id)
  have hmat := tendsto_nhds_unique hlim_R1 hlim_R2
  refine Equiv.ext fun m ↦ ?_
  by_contra hne
  have hval := congr_fun (congr_fun hmat m)
    (minorPerm Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀) m)
  simp only [ojaLimitMatrix_apply, hne, ↓reduceIte] at hval
  have hne0 := minorPivotRatio_ne_zero Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀) m
  rcases Real.sign_apply_eq_of_ne_zero _ hne0 with hs | hs <;> linarith

/-- **Corollary 5.1 — global flow invariance**: along `ojaFlowSol`,
`minorPerm (ojaFlowSol ... Q₀ hQ₀ t) _` equals `minorPerm Q₀ _` for all `t : ℝ`. -/
theorem minorPerm_ojaFlowSol {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (t : ℝ) :
    minorPerm (ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ t)
        (isUnit_det_of_mem_orthogonalGroup
          (mem_orthogonalGroup_ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb)
            Q₀ hQ₀ t)) =
      minorPerm Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀) := by
  let R : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦
    ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ (s + t)
  have hQt_mem := mem_orthogonalGroup_ojaFlowSol (Matrix.diagonal lmb)
    (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ t
  have hR0 : R 0 = ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ t := by
    simp only [R, zero_add]
  have hR_deriv : ∀ s ≥ 0, HasDerivAt R (ojaFlowField (Matrix.diagonal lmb) (R s)) s :=
    fun s _ ↦ hasDerivAt_ojaFlowSol_shift Q₀ hQ₀ t s
  have hlim_R1 := tendsto_of_hasDerivAt_ojaFlowField hlmb hQt_mem hR0 hR_deriv
  have hlim_R2 : Tendsto R atTop
      (𝓝 (ojaLimitMatrix Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀))) :=
    (tendsto_ojaFlowSol_ojaLimitMatrix hlmb Q₀ hQ₀).comp (tendsto_atTop_add_const_right atTop t
      tendsto_id)
  have hmat := tendsto_nhds_unique hlim_R1 hlim_R2
  refine Equiv.ext fun m ↦ ?_
  by_contra hne
  have hval := congr_fun (congr_fun hmat m)
    (minorPerm Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀) m)
  simp only [ojaLimitMatrix_apply, hne, ↓reduceIte] at hval
  have hne0 := minorPivotRatio_ne_zero Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀) m
  rcases Real.sign_apply_eq_of_ne_zero _ hne0 with hs | hs <;> linarith

/-- Along `ojaFlowSol`, the orientation signs `Real.sign (minorPivotRatio (Q t) _ m)` are also
preserved for all `t : ℝ`. -/
theorem sign_minorPivotRatio_ojaFlowSol {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (t : ℝ) (m : Fin n) :
    Real.sign (minorPivotRatio
        (ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ t)
        (isUnit_det_of_mem_orthogonalGroup
          (mem_orthogonalGroup_ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb)
            Q₀ hQ₀ t))
        m) =
      Real.sign (minorPivotRatio Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀) m) := by
  let R : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦
    ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ (s + t)
  have hQt_mem := mem_orthogonalGroup_ojaFlowSol (Matrix.diagonal lmb)
    (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ t
  have hR0 : R 0 = ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ t := by
    simp only [R, zero_add]
  have hR_deriv : ∀ s ≥ 0, HasDerivAt R (ojaFlowField (Matrix.diagonal lmb) (R s)) s :=
    fun s _ ↦ hasDerivAt_ojaFlowSol_shift Q₀ hQ₀ t s
  have hmat := tendsto_nhds_unique (tendsto_of_hasDerivAt_ojaFlowField hlmb hQt_mem hR0 hR_deriv)
    ((tendsto_ojaFlowSol_ojaLimitMatrix hlmb Q₀ hQ₀).comp (tendsto_atTop_add_const_right atTop t
      tendsto_id))
  have hperm := minorPerm_ojaFlowSol hlmb Q₀ hQ₀ t
  have hval := congr_fun (congr_fun hmat m)
    (minorPerm Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀) m)
  simp only [ojaLimitMatrix_apply, hperm, ↓reduceIte] at hval
  exact hval

/-- Exact limiting matrix for `ojaExampleQ1` (Section 5.2.3). -/
theorem ojaLimitMatrix_ojaExampleQ1 :
    ojaLimitMatrix ojaExampleQ1 isUnit_det_ojaExampleQ1 =
      Matrix.of ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]] := by
  ext i j
  rw [ojaLimitMatrix_apply]
  have hperm : ∀ r : Fin 4, minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1 r = ![1, 2, 0, 3] r :=
    congr_fun minorPerm_ojaExampleQ1
  have hz : ∀ r : Fin 4, Real.sign (minorPivotRatio ojaExampleQ1 isUnit_det_ojaExampleQ1 r) =
      ![1, 1, -1, 1] r := fun r ↦ by
    match r with
    | 0 => exact Real.sign_of_pos minorPivotRatio_ojaExampleQ1_zero_pos
    | 1 => exact Real.sign_of_pos minorPivotRatio_ojaExampleQ1_one_pos
    | 2 => exact Real.sign_of_neg minorPivotRatio_ojaExampleQ1_two_neg
    | 3 => exact Real.sign_of_pos minorPivotRatio_ojaExampleQ1_three_pos
  rw [hperm i, hz i]
  fin_cases i <;> fin_cases j <;> simp

/-- **Section 5.2.3 example**: starting at `ojaExampleQ1 ∈ O(4)` with strictly decreasing `lmb`,
`ojaFlowSol (diag lmb) _ ojaExampleQ1 _ t` converges to `![![0, 1, 0, 0], ![0, 0, 1, 0],
![-1, 0, 0, 0], ![0, 0, 0, 1]]` (`q_0 → -e_2`, `q_1 → e_0`, `q_2 → e_1`, `q_3 → e_3`). -/
theorem tendsto_ojaFlowSol_ojaExampleQ1 {lmb : Fin 4 → ℝ} (hlmb : StrictAnti lmb) :
    let Q_sol := ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb)
      ojaExampleQ1 ojaExampleQ1_mem_orthogonalGroup
    Tendsto Q_sol atTop
      (𝓝 (Matrix.of ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]])) ∧
      Tendsto (fun t ↦ (Q_sol t).col 0) atTop (𝓝 (-Pi.single (2 : Fin 4) (1 : ℝ))) ∧
      Tendsto (fun t ↦ (Q_sol t).col 1) atTop (𝓝 (Pi.single (0 : Fin 4) (1 : ℝ))) ∧
      Tendsto (fun t ↦ (Q_sol t).col 2) atTop (𝓝 (Pi.single (1 : Fin 4) (1 : ℝ))) ∧
      Tendsto (fun t ↦ (Q_sol t).col 3) atTop (𝓝 (Pi.single (3 : Fin 4) (1 : ℝ))) := by
  dsimp only
  have hlim : Tendsto (ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb)
      ojaExampleQ1 ojaExampleQ1_mem_orthogonalGroup) atTop
      (𝓝 (Matrix.of ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]])) := by
    simpa only [ojaLimitMatrix_ojaExampleQ1] using
      tendsto_ojaFlowSol_ojaLimitMatrix hlmb ojaExampleQ1 ojaExampleQ1_mem_orthogonalGroup
  have hcol (c : Fin 4) (v : Fin 4 → ℝ)
      (hv : (Matrix.of ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]).col c = v) :
      Tendsto (fun t ↦ (ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb)
        ojaExampleQ1 ojaExampleQ1_mem_orthogonalGroup t).col c) atTop (𝓝 v) := by
    rw [← hv]
    exact (continuous_pi fun r ↦ continuous_matrixEntry r c).continuousAt.tendsto.comp hlim
  refine ⟨hlim, hcol 0 _ ?_, hcol 1 _ ?_, hcol 2 _ ?_, hcol 3 _ ?_⟩ <;>
    ext i <;> fin_cases i <;> simp

/-- Non-vacuity witness for Theorem 5.2 and Section 5.2.3 on `lmb = ![4, 3, 2, 1]` and
`ojaExampleQ1 ∈ O(4) \ signedPermSet 4`. -/
theorem ojaExampleQ1_nontrivial_benchmark :
    let lmb : Fin 4 → ℝ := ![4, 3, 2, 1]
    StrictAnti lmb ∧
      ojaExampleQ1 ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
      ojaExampleQ1 ∉ signedPermSet 4 ∧
      Tendsto (ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb)
        ojaExampleQ1 ojaExampleQ1_mem_orthogonalGroup) atTop
        (𝓝 (Matrix.of ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]])) := by
  dsimp only
  let lmb : Fin 4 → ℝ := ![4, 3, 2, 1]
  have hlmb : StrictAnti lmb := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (dsimp only [lmb]; norm_num)
  have hnot : ojaExampleQ1 ∉ signedPermSet 4 := by
    intro hmem
    rw [mem_signedPermSet_iff] at hmem
    rcases hmem with ⟨ε, σ, hε, heq⟩
    have h01 := congr_fun (congr_fun heq 0) 1
    simp only [Matrix.diagonal_mul, permMatrix_apply_eq] at h01
    rw [ojaExampleQ1_def] at h01
    by_cases hσ : σ 0 = 1
    · simp only [hσ, ↓reduceIte, mul_one, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h01
      have hsq : ε 0 ^ 2 = 1 := by rcases hε 0 with h | h <;> simp [h]
      have h01_sq := congr_arg (fun x : ℝ ↦ x ^ 2) h01
      rw [hsq, div_pow, Real.sq_sqrt (by norm_num)] at h01_sq
      norm_num at h01_sq
    · simp only [hσ, ↓reduceIte, mul_zero, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h01
      have hpos : (0 : ℝ) < √2 / 2 := by positivity
      linarith
  exact ⟨hlmb, ojaExampleQ1_mem_orthogonalGroup, hnot, (tendsto_ojaFlowSol_ojaExampleQ1 hlmb).1⟩

end Corollary51AndExample

section EigenvectorNormRate

variable {n : ℕ}

private lemma l2Norm_sq_col_sub_sign_single {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (k : Fin n) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ‖WithLp.toLp 2 (Q.col k - ε • Pi.single k (1 : ℝ))‖ ^ 2 = 2 * (1 - ε * Q k k) := by
  have hcol1 : ∑ i : Fin n, Q i k ^ 2 = 1 := by
    have h := congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ) k) k
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] using h
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> ring
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Pi.sub_apply, Matrix.col_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
  have hsplit : ∑ i : Fin n, (Q i k - if i = k then ε else 0) ^ 2 =
      ∑ i : Fin n, (Q i k ^ 2 - 2 * ε * (if i = k then Q i k else 0) +
        (if i = k then ε ^ 2 else 0)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcol1, ← Finset.mul_sum,
    Finset.sum_ite_eq' Finset.univ k, Finset.sum_ite_eq' Finset.univ k]
  simp only [Finset.mem_univ, ↓reduceIte, hε2]
  ring

/-- **Section 1.3 (`(205)`) & Theorem 5.3 corollary**: when `Q₀ ∈ O(n)` satisfies
`HasAllLeadingPrincipalMinors Q₀` and `lmb` is strictly decreasing, each column `k` of a forward
solution `Q(t)` converges in Euclidean `ℓ_2` norm at rate `ojaExpRate lmb k`:
`‖q_k(t) - sgn(z_k) e_k‖_2 ≤ C * exp(-ν_k * t)` for all `t ≥ 0`. -/
theorem exists_pos_l2Norm_col_sub_sign_single_le_exp_of_hasDerivAt
    {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaFlowField (Matrix.diagonal lmb) (Q t)) t)
    (hlead : HasAllLeadingPrincipalMinors Q₀) (k : Fin n) :
    ∃ C > 0, ∀ t ≥ 0,
      ‖WithLp.toLp 2 ((Q t).col k -
        Real.sign (minorPivotRatio Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀) k) •
          Pi.single k (1 : ℝ))‖ ≤ C * Real.exp (-ojaExpRate lmb k * t) := by
  let hdet := isUnit_det_of_mem_orthogonalGroup hQ₀
  let ε : ℝ := Real.sign (minorPivotRatio Q₀ hdet k)
  have hε : ε = 1 ∨ ε = -1 := by
    rw [or_comm]
    exact Real.sign_apply_eq_of_ne_zero _ (minorPivotRatio_ne_zero Q₀ hdet k)
  have hε2 : ε ^ 2 = 1 := by rcases hε with h1 | h1 <;> simp [h1]
  by_cases hn : 2 ≤ n
  · obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
      exists_pos_abs_sq_sub_kroneckerDelta_le_exp hn hlmb hQ₀ h0 hQ hlead
    have hperm : minorPerm Q₀ hdet = Equiv.refl (Fin n) :=
      (minorPerm_eq_refl_iff_hasAllLeadingPrincipalMinors Q₀ hdet).mpr hlead
    have hcol_lim := tendsto_col_of_hasDerivAt_ojaFlowField hlmb hQ₀ h0 hQ k
    rw [hperm, Equiv.refl_apply] at hcol_lim
    have hdiag_lim : Tendsto (fun t ↦ ε * Q t k k) atTop (𝓝 1) := by
      have hcoord : Tendsto (fun t ↦ Q t k k) atTop (𝓝 ε) := by
        have h := (continuous_apply k).continuousAt.tendsto.comp hcol_lim
        dsimp only [ε, hdet]
        simpa only [Function.comp_def, Matrix.col_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply, ↓reduceIte, mul_one] using h
      have hε_mul : ε * ε = 1 := by simpa [sq] using hε2
      simpa [hε_mul] using hcoord.const_mul ε
    obtain ⟨T₀, hT₀⟩ :=
      eventually_atTop.mp (hdiag_lim.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    let T : ℝ := max T₀ 0
    let C₁ : ℝ := Real.sqrt (2 * C₀)
    let C : ℝ := max C₁ (2 * Real.exp (ojaExpRate lmb k * T))
    have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
    have hmem := mem_orthogonalGroup_of_hasDerivAt_ojaFlowField (Matrix.isSymm_diagonal lmb)
      (h0 ▸ hQ₀) hQ t ht
    have hkk_le : Q t k k ^ 2 ≤ 1 := by
      have h1 : ∑ i : Fin n, Q t i k ^ 2 = 1 := by
        have h := congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hmem) k) k
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] using h
      exact (Finset.single_le_sum (f := fun i : Fin n ↦ Q t i k ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans_eq h1
    have hεQ_sq : (ε * Q t k k) ^ 2 ≤ 1 := by
      calc (ε * Q t k k) ^ 2 = ε ^ 2 * Q t k k ^ 2 := by ring
        _ = Q t k k ^ 2 := by rw [hε2, one_mul]
        _ ≤ 1 := hkk_le
    by_cases htT : T ≤ t
    · have hpos_diag : 0 ≤ ε * Q t k k := (hT₀ t ((le_max_left T₀ 0).trans htT)).le
      have hεQ_le : ε * Q t k k ≤ 1 := by nlinarith
      have hsq_le : ‖WithLp.toLp 2 ((Q t).col k - ε • Pi.single k (1 : ℝ))‖ ^ 2 ≤
          2 * (1 - Q t k k ^ 2) := by
        rw [l2Norm_sq_col_sub_sign_single hmem k hε]
        have hfac : 1 - Q t k k ^ 2 = (1 - ε * Q t k k) * (1 + ε * Q t k k) := by nlinarith [hε2]
        nlinarith [hfac, hpos_diag, hεQ_le]
      have hrate := hC₀ t ht k k
      have hkk : |Q t k k ^ 2 - 1| = 1 - Q t k k ^ 2 := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hkk_le)]
      simp only [↓reduceIte, min_self] at hrate
      rw [hkk] at hrate
      have hnorm_sq : ‖WithLp.toLp 2 ((Q t).col k - ε • Pi.single k (1 : ℝ))‖ ^ 2 ≤
          (C₁ * Real.exp (-ojaExpRate lmb k * t)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), sq (Real.exp _), ← Real.exp_add,
          show -ojaExpRate lmb k * t + -ojaExpRate lmb k * t = -2 * ojaExpRate lmb k * t by ring]
        linarith
      have hnorm_le : ‖WithLp.toLp 2 ((Q t).col k - ε • Pi.single k (1 : ℝ))‖ ≤
          C₁ * Real.exp (-ojaExpRate lmb k * t) := by
        nlinarith [norm_nonneg (WithLp.toLp 2 ((Q t).col k - ε • Pi.single k (1 : ℝ))),
          mul_nonneg (Real.sqrt_nonneg (2 * C₀)) (Real.exp_pos (-ojaExpRate lmb k * t)).le]
      exact hnorm_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · have ht_lt : t ≤ T := le_of_not_ge htT
      have hnorm_le2 : ‖WithLp.toLp 2 ((Q t).col k - ε • Pi.single k (1 : ℝ))‖ ≤ 2 := by
        have hsq : ‖WithLp.toLp 2 ((Q t).col k - ε • Pi.single k (1 : ℝ))‖ ^ 2 ≤ 4 := by
          rw [l2Norm_sq_col_sub_sign_single hmem k hε]
          have hq_ge : -1 ≤ ε * Q t k k := by nlinarith
          linarith
        nlinarith [norm_nonneg (WithLp.toLp 2 ((Q t).col k - ε • Pi.single k (1 : ℝ)))]
      have hrate_nn : 0 ≤ ojaExpRate lmb k := (ojaExpRate_pos hn hlmb k).le
      have hexp_ge : Real.exp (-ojaExpRate lmb k * T) ≤ Real.exp (-ojaExpRate lmb k * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h2_le :
          2 ≤ (2 * Real.exp (ojaExpRate lmb k * T)) * Real.exp (-ojaExpRate lmb k * t) := by
        calc (2 : ℝ) =
              (2 * Real.exp (ojaExpRate lmb k * T)) * Real.exp (-ojaExpRate lmb k * T) := by
              rw [mul_assoc, ← Real.exp_add, show ojaExpRate lmb k * T + -ojaExpRate lmb k * T = 0
                by ring, Real.exp_zero, mul_one]
          _ ≤ (2 * Real.exp (ojaExpRate lmb k * T)) * Real.exp (-ojaExpRate lmb k * t) := by
              gcongr
      exact hnorm_le2.trans (h2_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.exp_pos _).le))
  · have hn_lt : n < 2 := lt_of_not_ge hn
    have hconst_n : n = 1 := by
      have hne0 : n ≠ 0 := by rintro rfl; exact Fin.elim0 k
      omega
    subst hconst_n
    obtain rfl : k = 0 := Subsingleton.elim k 0
    have hQ00_sq : Q₀ 0 0 ^ 2 = 1 := by
      have h := congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff' (Fin 1) ℝ).mp hQ₀) 0) 0
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ← sq] using h
    have hQ₀_sp : Q₀ ∈ signedPermSet 1 := by
      rw [mem_signedPermSet_iff]
      refine ⟨fun _ ↦ Q₀ 0 0, 1, fun _ ↦ sq_eq_one_iff.mp hQ00_sq, ?_⟩
      rw [Matrix.permMatrix_one, Matrix.mul_one]
      ext i j
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0
      simp
    have heq_sol := eqOn_Ici_ojaFlowSol (Matrix.isSymm_diagonal lmb) hQ₀ h0 hQ
    refine ⟨1, one_pos, fun t ht ↦ ?_⟩
    have hQt_eq : Q t = Q₀ := by
      rw [heq_sol ht, ojaFlowSol_eq_const_of_mem_signedPermSet lmb hQ₀_sp hQ₀ t]
    have hε_eq : ε = Q₀ 0 0 := by
      dsimp only [ε]
      rw [minorPivotRatio_zero, show minorPerm Q₀ hdet 0 = 0 from Subsingleton.elim _ _]
      rcases sq_eq_one_iff.mp hQ00_sq with h1 | h1
      · rw [h1, Real.sign_one]
      · rw [h1, Real.sign_of_neg (by norm_num)]
    have hsq_0 : ‖WithLp.toLp 2 ((Q t).col 0 - ε • Pi.single (0 : Fin 1) (1 : ℝ))‖ = 0 := by
      have h0' : ‖WithLp.toLp 2 ((Q t).col 0 - ε • Pi.single (0 : Fin 1) (1 : ℝ))‖ ^ 2 = 0 := by
        rw [l2Norm_sq_col_sub_sign_single (hQt_eq ▸ hQ₀) 0 hε, hQt_eq, ← hε_eq]
        have hε_mul : ε * ε = 1 := by simpa [sq] using hε2
        rw [hε_mul, sub_self, mul_zero]
      exact sq_eq_zero_iff.mp h0'
    rw [hsq_0]
    positivity

/-- **Section 1.3 (`(205)`) & Theorem 5.3 corollary for `ojaFlowSol`**: Euclidean `ℓ_2` norm
exponential convergence `‖q_k(t) - sgn(z_k) e_k‖_2 ≤ C * exp(-ν_k * t)` on `[0, ∞)`. -/
theorem exists_pos_l2Norm_col_sub_sign_single_le_exp
    {lmb : Fin n → ℝ} (hlmb : StrictAnti lmb)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hlead : HasAllLeadingPrincipalMinors Q₀) (k : Fin n) :
    ∃ C > 0, ∀ t ≥ 0,
      ‖WithLp.toLp 2 ((ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ t).col
          k -
        Real.sign (minorPivotRatio Q₀ (isUnit_det_of_mem_orthogonalGroup hQ₀) k) •
          Pi.single k (1 : ℝ))‖ ≤ C * Real.exp (-ojaExpRate lmb k * t) :=
  exists_pos_l2Norm_col_sub_sign_single_le_exp_of_hasDerivAt hlmb hQ₀
    (ojaFlowSol_zero (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀)
    (fun t _ ↦ hasDerivAt_ojaFlowSol (Matrix.diagonal lmb) (Matrix.isSymm_diagonal lmb) Q₀ hQ₀ t)
    hlead k

end EigenvectorNormRate

end Papers.arxiv_2202_11308
