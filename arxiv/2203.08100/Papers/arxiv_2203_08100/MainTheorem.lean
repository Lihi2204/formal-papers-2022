module

public import Papers.arxiv_2203_08100.NonlinearFixedPoint

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Existence, Regularity, and Uniqueness Theorem (`arXiv:2203.08100`, §§1.1, 3)

Complete formalization of `Proposition \ref{last-pr}`, `Theorem \ref{main}`, the power-decay
initial-data `Remark`, and the Levi-condition power nonlinearity `F(θ) = θ^b` (`b ≥ a`) in
Yuusuke Sugiyama, *Local solvability for a quasilinear wave equation with the far field
degeneracy: 1D case* (`arXiv:2203.08100`, `main.tex` lines 180–230,
806–854).

## Main declarations

* `Papers.arxiv_2203_08100.last_pr`: `Proposition \ref{last-pr}` (`main.tex` lines 817–820) —
  under `(u₀, u₁) ∈ C²(ℝ) × C¹_b(ℝ)` and `\eqref{fs20}`, the Picard limit `u` is `C²` on
  `[0, T] × ℝ`, solves `\eqref{req}` with Riemann invariants `(R, S)`, and satisfies the
  weighted bounds `\eqref{dc1}`–`\eqref{dc3}`.
* `Papers.arxiv_2203_08100.wave_sol_is_fixed_point`: characteristic representation showing any
  `C²` solution to `\eqref{req}` satisfying `\eqref{dc1}`–`\eqref{dc3}` induces a fixed point of
  `(phiU, phiR, phiS)` in `X_α × Y_{β, 1} × Y_{β, 2}`.
* `Papers.arxiv_2203_08100.main_theorem`: `Theorem \ref{main}` (`main.tex` lines 210–219) —
  local existence, weighted bounds `\eqref{dc1}`–`\eqref{dc3}`, and global-on-`[0, T]` uniqueness
  of `C²` classical solutions to the degenerate 1D quasilinear wave Cauchy problem `\eqref{req}`.
* `Papers.arxiv_2203_08100.remark_power_initial_data`,
  `Papers.arxiv_2203_08100.remark_ab1_implies_ab2`,
  `Papers.arxiv_2203_08100.remark_ab2_implies_ab1`: `Remark` (`main.tex` lines 227–230) on
  `(u₀(x), u₁(x)) = (⟨x⟩^{-α₁}, ⟨x⟩^{-α₂})` and exponent redundancies when `a ≤ 1` or `a ≥ 1`.
* `Papers.arxiv_2203_08100.power_nonlinearity_assumptions`,
  `Papers.arxiv_2203_08100.main_theorem_inhabited`: verification of `\eqref{f-con}`–
  `\eqref{f-con2}` for `F(θ) = θ^b` (`0 ≤ a ≤ b`) and joint non-vacuity instantiation of
  `main_theorem`.

## Source correspondence

* `main.tex` (`arXiv:2203.08100`):
  * Lines 180–208 (`\eqref{ini-con}`–`\eqref{f-con2}`): `power_nonlinearity_assumptions`.
  * Lines 210–219 (`Theorem \ref{main}`, `\eqref{dc1}`–`\eqref{dc3}`): `main_theorem`,
    `main_theorem_inhabited`.
  * Lines 227–230 (`Remark`): `remark_power_initial_data`, `remark_ab1_implies_ab2`,
    `remark_ab2_implies_ab1`.
  * Lines 806–854 (`\eqref{fs20}`, `Proposition \ref{last-pr}`, `\eqref{u-bibun}`–`\eqref{ux-rel}`):
    `last_pr`, `wave_sol_is_fixed_point`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2203_08100

/-! ### 1. Regularity Improvement and Classical Wave Solution (`Proposition \ref{last-pr}`) -/

section PropositionLastPr

/-- **Proposition `\ref{last-pr}`** (`main.tex` lines 817–820): in addition to the assumptions of
`Proposition \ref{pr-non}`, assume `u₀ ∈ C²(ℝ)`, `u₁ ∈ C¹_b(ℝ)`, and `\eqref{fs20}`. Then for
sufficiently small `T > 0`, `u = picardLimitU T a F u₀ R₀ S₀` belongs to `C²([0, T] × ℝ)`, solves
the quasilinear wave Cauchy problem `\eqref{req}` with `riemannR T a u = R` and
`riemannS T a u = S`, and satisfies the weighted bounds `\eqref{dc1}`–`\eqref{dc3}`. -/
theorem last_pr {a α β A₀ A₁ A₃ A₄ B₁ CF : ℝ} {u₀ u₁ R₀ S₀ F : ℝ → ℝ}
    (ha : 0 ≤ a) (hα : 0 ≤ α) (hαβ : α ≤ β) (haαβ : a * α ≤ β)
    (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hA₃ : 0 < A₃) (hA₄ : 0 < A₄) (hB₁ : 0 ≤ B₁) (hCF : 0 < CF)
    (hu₀_cd2 : ContDiff ℝ 2 u₀) (_hu₁_c1b : IsC1b u₁)
    (hR₀_cd : ContDiff ℝ 1 R₀) (hS₀_cd : ContDiff ℝ 1 S₀)
    (hu₀_bnd : ∀ x : ℝ, 2 * A₀ * japaneseBracket x ^ (-α) ≤ u₀ x ∧ u₀ x ≤ A₁ / 2)
    (hRS₀_bnd : ∀ x : ℝ, japaneseBracket x ^ β * |R₀ x| + japaneseBracket x ^ β * |S₀ x| ≤ A₃ / 4)
    (hRS₀_deriv : ∀ x : ℝ,
      japaneseBracket x ^ gammaExp a α * |deriv R₀ x| +
        japaneseBracket x ^ gammaExp a α * |deriv S₀ x| ≤ A₄ / 8)
    (hu₀_grad : ∀ x : ℝ, japaneseBracket x ^ β * (u₀ x ^ a * |deriv u₀ x|) ≤ B₁)
    (hF_cd : ContDiffOn ℝ 1 F (Set.Ioi 0))
    (hF_bnd : ∀ θ ∈ Set.Ioc 0 A₁, |F θ| ≤ CF * θ ^ a ∧ |deriv F θ| ≤ CF * θ ^ (a - 1))
    (hfs20_1 : ∀ x : ℝ, deriv u₀ x = (R₀ x - S₀ x) / (2 * u₀ x ^ a))
    (hfs20_2 : ∀ x : ℝ, u₁ x = (R₀ x + S₀ x) / 2) :
    let A₅ : ℝ := chosenA5 a A₀ A₁ A₃ A₄ CF
    ∃ T_n > 0, ∀ T ∈ Set.Ioc 0 T_n,
      let u := picardLimitU T a F u₀ R₀ S₀
      let R := picardLimitR T a F u₀ R₀ S₀
      let S := picardLimitS T a F u₀ R₀ S₀
      IsWaveCauchySol T a u₀ u₁ F u ∧
      (∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, riemannR T a u p = R p ∧ riemannS T a u p = S p) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ A₁) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        |riemannR T a u (t, x)| ≤ A₃ * japaneseBracket x ^ (-β) ∧
        |riemannS T a u (t, x)| ≤ A₃ * japaneseBracket x ^ (-β)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        |timeDeriv T (riemannR T a u) (t, x)| + |spaceDeriv (riemannR T a u) (t, x)| ≤
          (A₄ + A₅) * japaneseBracket x ^ (-gammaExp a α) ∧
        |timeDeriv T (riemannS T a u) (t, x)| + |spaceDeriv (riemannS T a u) (t, x)| ≤
          (A₄ + A₅) * japaneseBracket x ^ (-gammaExp a α)) := by
  intro A₅
  have hu₀_cd1 : ContDiff ℝ 1 u₀ := hu₀_cd2.of_le (by norm_num)
  obtain ⟨T_n, hTn, hpr⟩ := pr_non ha hα hαβ haαβ hA₀ hA₁ hA₃ hA₄ hB₁ hCF
    hu₀_cd1 hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  dsimp only at hpr
  refine ⟨T_n, hTn, fun T hT ↦ ?_⟩
  intro u R S
  obtain ⟨hu_inX, hR_inY, hS_inY, hfix, _, hpde⟩ := hpr T hT
  let A₂ : ℝ := chosenA2 a A₀ A₃ B₁
  have hu_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ u).mp hu_inX
  have hR_prop := (inSetY_iff T a α β A₃ A₄ A₅ R₀ R).mp hR_inY
  have hS_prop := (inSetY_iff T a α β A₃ A₄ A₅ S₀ S).mp hS_inY
  have hu_def : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      u (t, x) = u₀ x + ∫ s in (0 : ℝ)..t, (R (s, x) + S (s, x)) / 2 := fun t ht x ↦ by
    simpa [phiU_def] using (hfix t ht x).2.2
  obtain ⟨hwave, hRS_eq⟩ := wave_sol_of_transport_and_init_compat hpde hu₀_cd1 hu_def
    hR_prop.2.1 hS_prop.2.1 hfs20_1 hfs20_2
  refine ⟨hwave, hRS_eq, hu_prop.2.2.1, fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · rw [(hRS_eq (t, x) ⟨ht, mem_univ x⟩).1, (hRS_eq (t, x) ⟨ht, mem_univ x⟩).2]
    exact ⟨hR_prop.2.2.1 t ht x, hS_prop.2.2.1 t ht x⟩
  · have hRt_eq : timeDeriv T (riemannR T a u) (t, x) = timeDeriv T R (t, x) :=
      timeDeriv_congrOn (fun q hq ↦ (hRS_eq q hq).1) ⟨ht, mem_univ x⟩
    have hRx_eq : spaceDeriv (riemannR T a u) (t, x) = spaceDeriv R (t, x) :=
      spaceDeriv_congrOn (fun q hq ↦ (hRS_eq q hq).1) ⟨ht, mem_univ x⟩
    have hSt_eq : timeDeriv T (riemannS T a u) (t, x) = timeDeriv T S (t, x) :=
      timeDeriv_congrOn (fun q hq ↦ (hRS_eq q hq).2) ⟨ht, mem_univ x⟩
    have hSx_eq : spaceDeriv (riemannS T a u) (t, x) = spaceDeriv S (t, x) :=
      spaceDeriv_congrOn (fun q hq ↦ (hRS_eq q hq).2) ⟨ht, mem_univ x⟩
    rw [hRt_eq, hRx_eq, hSt_eq, hSx_eq]
    refine ⟨?_, ?_⟩
    · calc |timeDeriv T R (t, x)| + |spaceDeriv R (t, x)|
          ≤ A₅ * japaneseBracket x ^ (-gammaExp a α) + A₄ * japaneseBracket x ^ (-gammaExp a α) :=
            add_le_add (hR_prop.2.2.2.2 t ht x) (hR_prop.2.2.2.1 t ht x)
        _ = (A₄ + A₅) * japaneseBracket x ^ (-gammaExp a α) := by ring
    · calc |timeDeriv T S (t, x)| + |spaceDeriv S (t, x)|
          ≤ A₅ * japaneseBracket x ^ (-gammaExp a α) + A₄ * japaneseBracket x ^ (-gammaExp a α) :=
            add_le_add (hS_prop.2.2.2.2 t ht x) (hS_prop.2.2.2.1 t ht x)
        _ = (A₄ + A₅) * japaneseBracket x ^ (-gammaExp a α) := by ring

end PropositionLastPr

/-! ### 2. Characteristic Fixed-Point Representation for Classical Solutions -/

section CharacteristicRepresentation

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {T a b : ℝ}
    {f f' : ℝ → ℝ} (hf_c : ContinuousOn f (Set.Icc 0 T)) (hf'_c : ContinuousOn f' (Set.Icc 0 T))
    (hderiv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt f (f' s) (Set.Icc 0 T) s)
    (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) :
    ∫ s in a..b, f' s = f b - f a := by
  have hsub : Set.uIcc a b ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ha hb
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right (hf_c.mono hsub)
    (fun s hs ↦ ?_) ((hf'_c.mono hsub).intervalIntegrable)
  have hs0 : 0 < s := lt_of_le_of_lt (le_min ha.1 hb.1) hs.1
  have hsT : s < T := lt_of_lt_of_le hs.2 (max_le ha.2 hb.2)
  exact ((hderiv s ⟨hs0.le, hsT.le⟩).hasDerivAt (Icc_mem_nhds hs0 hsT)).hasDerivWithinAt

/-- **Characteristic fixed-point representation of classical wave solutions**: any `C²`
solution `v` to `\eqref{req}` on `[0, T] × ℝ` satisfying `\eqref{dc1}`–`\eqref{dc3}` with
positive constants `(C₁, C₂, C₃, C₄)` produces `(v, R, S) ∈ InSetX × InSetY × InSetY` solving
`R = phiR T a F R₀ v R S`, `S = phiS T a F S₀ v R S`, and `v = phiU u₀ R S` with uniform
constants `(A₀', A₁', A₃', A₄', B₁')` depending only on `(C₁, C₂, C₃, C₄)`. -/
theorem wave_sol_is_fixed_point {T a α β C₁ C₂ C₃ C₄ CF : ℝ} {u₀ u₁ F : ℝ → ℝ}
    {v : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (_hα : 0 ≤ α) (hαβ : α ≤ β)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₄ : 0 < C₄) (hCF : 0 < CF)
    (hF_cont : ContinuousOn F (Set.Ici 0))
    (hwave : IsWaveCauchySol T a u₀ u₁ F v)
    (hdc1 : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, C₁ * japaneseBracket x ^ (-α) ≤ v (t, x) ∧ v (t, x) ≤ C₂)
    (hdc2 : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |riemannR T a v (t, x)| ≤ C₃ * japaneseBracket x ^ (-β) ∧
      |riemannS T a v (t, x)| ≤ C₃ * japaneseBracket x ^ (-β))
    (hdc3 : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |timeDeriv T (riemannR T a v) (t, x)| + |spaceDeriv (riemannR T a v) (t, x)| ≤
        C₄ * japaneseBracket x ^ (-gammaExp a α) ∧
      |timeDeriv T (riemannS T a v) (t, x)| + |spaceDeriv (riemannS T a v) (t, x)| ≤
        C₄ * japaneseBracket x ^ (-gammaExp a α)) :
    let R₀ : ℝ → ℝ := fun x ↦ u₁ x + u₀ x ^ a * deriv u₀ x
    let S₀ : ℝ → ℝ := fun x ↦ u₁ x - u₀ x ^ a * deriv u₀ x
    let A₀' : ℝ := C₁ / 2
    let A₁' : ℝ := max 1 (max (2 * C₂) C₂)
    let A₃' : ℝ := max (8 * C₃) (2 * C₃)
    let A₄' : ℝ := max (16 * C₄) (2 * C₄)
    let B₁' : ℝ := C₃
    let A₂' : ℝ := chosenA2 a A₀' A₃' B₁'
    let A₅' : ℝ := chosenA5 a A₀' A₁' A₃' A₄' CF
    let R := riemannR T a v
    let S := riemannS T a v
    InSetX T a α β A₀' A₁' A₂' A₃' u₀ v ∧
    InSetY T a α β A₃' A₄' A₅' R₀ R ∧
    InSetY T a α β A₃' A₄' A₅' S₀ S ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      R (t, x) = phiR T a F R₀ v R S (t, x) ∧
      S (t, x) = phiS T a F S₀ v R S (t, x) ∧
      v (t, x) = phiU u₀ R S (t, x)) := by
  intro R₀ S₀ A₀' A₁' A₃' A₄' B₁' A₂' A₅' R S
  have hRS_pde := isRiemannTransportSol_of_isWaveCauchySol hwave hF_cont
  rw [isWaveCauchySol_def] at hwave
  rcases hwave with ⟨hT, hv2, hv_pos, hv0, hv1_init, _⟩
  rw [isRiemannTransportSol_def] at hRS_pde
  rcases hRS_pde with ⟨_, hv1, hR1, hS1, _, hpde⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hA₀'_pos : 0 < A₀' := by dsimp [A₀']; positivity
  have hA₁'_ge1 : 1 ≤ A₁' := le_max_left _ _
  have hA₁'_pos : 0 < A₁' := lt_of_lt_of_le zero_lt_one hA₁'_ge1
  have hA₃'_ge : 4 * C₃ ≤ A₃' := by linarith [le_max_left (8 * C₃) (2 * C₃)]
  have hA₃'_pos : 0 < A₃' := by linarith
  have hA₄'_ge : 8 * C₄ ≤ A₄' := by linarith [le_max_left (16 * C₄) (2 * C₄)]
  have hA₄'_pos : 0 < A₄' := by linarith
  have hB₁'_nn : 0 ≤ B₁' := hC₃.le
  have hA₂'_ge : B₁' ≤ A₂' := by
    dsimp [A₂', B₁']; rw [chosenA2_def]
    have h2 : 1 ≤ (2 : ℝ) ^ a := Real.one_le_rpow one_le_two ha
    have h4 : 0 < (4 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) a
    nlinarith [div_nonneg (mul_nonneg ha (sq_nonneg A₃')) hA₀'_pos.le]
  have hA₅'_ge : A₄' ≤ A₅' := by
    dsimp [A₅']; rw [chosenA5_def]
    have h1a : 1 ≤ A₁' ^ a := Real.one_le_rpow hA₁'_ge1 ha
    nlinarith [div_nonneg (mul_nonneg ha (sq_nonneg A₃')) hA₀'_pos.le,
      mul_nonneg hCF.le hA₃'_pos.le]
  have hv_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      A₀' * japaneseBracket x ^ (-α) ≤ v (t, x) ∧ v (t, x) ≤ A₁' := fun t ht x ↦ by
    refine ⟨?_, ?_⟩
    · calc A₀' * japaneseBracket x ^ (-α)
          ≤ C₁ * japaneseBracket x ^ (-α) :=
            mul_le_mul_of_nonneg_right (by dsimp [A₀']; linarith)
              (japaneseBracket_rpow_nonneg x (-α))
        _ ≤ v (t, x) := (hdc1 t ht x).1
    · calc v (t, x) ≤ C₂ := (hdc1 t ht x).2
        _ ≤ 2 * C₂ := by linarith
        _ ≤ max (2 * C₂) C₂ := le_max_left _ _
        _ ≤ A₁' := le_max_right _ _
  have hv_grad : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      v (t, x) ^ a * |spaceDeriv v (t, x)| ≤ A₂' * japaneseBracket x ^ (-β) := fun t ht x ↦ by
    have hpos : 0 < v (t, x) := hv_pos (t, x) ⟨ht, mem_univ x⟩
    have hpow_pos : 0 < v (t, x) ^ a := Real.rpow_pos_of_pos hpos a
    have hdiff : R (t, x) - S (t, x) = 2 * (v (t, x) ^ a * spaceDeriv v (t, x)) := by
      dsimp [R, S]; rw [riemannR_def, riemannS_def]; ring
    have h1 : v (t, x) ^ a * |spaceDeriv v (t, x)| = |R (t, x) - S (t, x)| / 2 := by
      rw [hdiff, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_mul,
        abs_of_pos hpow_pos]; ring
    rw [h1]
    calc |R (t, x) - S (t, x)| / 2
        ≤ (|R (t, x)| + |S (t, x)|) / 2 :=
          div_le_div_of_nonneg_right (abs_sub _ _) zero_le_two
      _ ≤ (C₃ * japaneseBracket x ^ (-β) + C₃ * japaneseBracket x ^ (-β)) / 2 := by
          linarith [(hdc2 t ht x).1, (hdc2 t ht x).2]
      _ = B₁' * japaneseBracket x ^ (-β) := by dsimp [B₁']; ring
      _ ≤ A₂' * japaneseBracket x ^ (-β) :=
          mul_le_mul_of_nonneg_right hA₂'_ge (japaneseBracket_rpow_nonneg x (-β))
  have hv_inX : InSetX T a α β A₀' A₁' A₂' A₃' u₀ v := by
    refine (inSetX_iff T a α β A₀' A₁' A₂' A₃' u₀ v).mpr
      ⟨hv1, hv0, hv_bnd, hv_grad, fun t ht x ↦ ?_⟩
    have hsum : R (t, x) + S (t, x) = 2 * timeDeriv T v (t, x) := by
      dsimp [R, S]; rw [riemannR_def, riemannS_def]; ring
    have h1 : |timeDeriv T v (t, x)| = |R (t, x) + S (t, x)| / 2 := by
      rw [hsum, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; ring
    rw [h1]
    calc |R (t, x) + S (t, x)| / 2
        ≤ (|R (t, x)| + |S (t, x)|) / 2 :=
          div_le_div_of_nonneg_right (abs_add_le _ _) zero_le_two
      _ ≤ C₃ * japaneseBracket x ^ (-β) := by linarith [(hdc2 t ht x).1, (hdc2 t ht x).2]
      _ ≤ A₃' * japaneseBracket x ^ (-β) :=
          mul_le_mul_of_nonneg_right (by linarith) (japaneseBracket_rpow_nonneg x (-β))
  have hR_init : ∀ x : ℝ, R (0, x) = R₀ x := fun x ↦ by
    have hux0 : spaceDeriv v (0, x) = deriv u₀ x := by
      rw [spaceDeriv_def]
      exact congrArg (deriv · x) (funext fun y ↦ hv0 y)
    dsimp [R, R₀]; rw [riemannR_def, hv0 x, hv1_init x, hux0]
  have hS_init : ∀ x : ℝ, S (0, x) = S₀ x := fun x ↦ by
    have hux0 : spaceDeriv v (0, x) = deriv u₀ x := by
      rw [spaceDeriv_def]
      exact congrArg (deriv · x) (funext fun y ↦ hv0 y)
    dsimp [S, S₀]; rw [riemannS_def, hv0 x, hv1_init x, hux0]
  have hR_inY : InSetY T a α β A₃' A₄' A₅' R₀ R := by
    refine (inSetY_iff T a α β A₃' A₄' A₅' R₀ R).mpr ⟨hR1, hR_init, fun t ht x ↦ ?_,
      fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
    · exact (hdc2 t ht x).1.trans
        (mul_le_mul_of_nonneg_right (by linarith) (japaneseBracket_rpow_nonneg x (-β)))
    · calc |spaceDeriv R (t, x)|
          ≤ |timeDeriv T R (t, x)| + |spaceDeriv R (t, x)| := le_add_of_nonneg_left (abs_nonneg _)
        _ ≤ C₄ * japaneseBracket x ^ (-gammaExp a α) := (hdc3 t ht x).1
        _ ≤ A₄' * japaneseBracket x ^ (-gammaExp a α) :=
            mul_le_mul_of_nonneg_right (by linarith) (japaneseBracket_rpow_nonneg x _)
    · calc |timeDeriv T R (t, x)|
          ≤ |timeDeriv T R (t, x)| + |spaceDeriv R (t, x)| := le_add_of_nonneg_right (abs_nonneg _)
        _ ≤ C₄ * japaneseBracket x ^ (-gammaExp a α) := (hdc3 t ht x).1
        _ ≤ A₄' * japaneseBracket x ^ (-gammaExp a α) :=
            mul_le_mul_of_nonneg_right (by linarith) (japaneseBracket_rpow_nonneg x _)
        _ ≤ A₅' * japaneseBracket x ^ (-gammaExp a α) :=
            mul_le_mul_of_nonneg_right hA₅'_ge (japaneseBracket_rpow_nonneg x _)
  have hS_inY : InSetY T a α β A₃' A₄' A₅' S₀ S := by
    refine (inSetY_iff T a α β A₃' A₄' A₅' S₀ S).mpr ⟨hS1, hS_init, fun t ht x ↦ ?_,
      fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
    · exact (hdc2 t ht x).2.trans
        (mul_le_mul_of_nonneg_right (by linarith) (japaneseBracket_rpow_nonneg x (-β)))
    · calc |spaceDeriv S (t, x)|
          ≤ |timeDeriv T S (t, x)| + |spaceDeriv S (t, x)| := le_add_of_nonneg_left (abs_nonneg _)
        _ ≤ C₄ * japaneseBracket x ^ (-gammaExp a α) := (hdc3 t ht x).2
        _ ≤ A₄' * japaneseBracket x ^ (-gammaExp a α) :=
            mul_le_mul_of_nonneg_right (by linarith) (japaneseBracket_rpow_nonneg x _)
    · calc |timeDeriv T S (t, x)|
          ≤ |timeDeriv T S (t, x)| + |spaceDeriv S (t, x)| := le_add_of_nonneg_right (abs_nonneg _)
        _ ≤ C₄ * japaneseBracket x ^ (-gammaExp a α) := (hdc3 t ht x).2
        _ ≤ A₄' * japaneseBracket x ^ (-gammaExp a α) :=
            mul_le_mul_of_nonneg_right (by linarith) (japaneseBracket_rpow_nonneg x _)
        _ ≤ A₅' * japaneseBracket x ^ (-gammaExp a α) :=
            mul_le_mul_of_nonneg_right hA₅'_ge (japaneseBracket_rpow_nonneg x _)
  have hv_grad_alpha : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      v (t, x) ^ a * |spaceDeriv v (t, x)| ≤ A₂' * japaneseBracket x ^ (-α) :=
    fun t ht x ↦ hv_inX.grad_alpha (by linarith) hαβ ht x
  refine ⟨hv_inX, hR_inY, hS_inY, fun t ht x ↦ ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · -- R = phiR T a F R₀ v R S along backward characteristic charMinus
    have hch_c := continuousOn_charCurve ha hA₀'_pos (by linarith) hv1 hv_bnd hv_grad_alpha
      (sign := -1)
    let g : ℝ → ℝ := fun s ↦ R (s, charCurve T a (-1) v s t x)
    let g' : ℝ → ℝ := fun s ↦ rhsN1L a F v R S (s, charCurve T a (-1) v s t x)
    have hch_sl : ContinuousOn (fun s ↦ charCurve T a (-1) v s t x) (Set.Icc 0 T) :=
      hch_c.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
        fun s hs ↦ ⟨hs, ht, mem_univ _⟩
    have hg_c : ContinuousOn g (Set.Icc 0 T) :=
      hR1.continuousOn.comp (continuousOn_id.prodMk hch_sl) fun s hs ↦ ⟨hs, mem_univ _⟩
    have hH1_c : ContinuousOn (rhsN1L a F v R S) (Set.Icc 0 T ×ˢ Set.univ) := by
      have hua_c : ContinuousOn (fun p : ℝ × ℝ ↦ v p ^ a) (Set.Icc 0 T ×ˢ Set.univ) :=
        hv1.continuousOn.rpow_const fun p hp ↦ Or.inl (hv_pos p hp).ne'
      have hF_c : ContinuousOn (fun p : ℝ × ℝ ↦ F (v p)) (Set.Icc 0 T ×ˢ Set.univ) :=
        hF_cont.comp hv1.continuousOn fun p hp ↦ (hv_pos p hp).le
      exact ((((continuousOn_const (c := a)).div (continuousOn_const.mul hv1.continuousOn)
        fun p hp ↦ mul_ne_zero two_ne_zero (hv_pos p hp).ne').mul
        ((hR1.continuousOn.pow 2).sub (hR1.continuousOn.mul hS1.continuousOn))).add
        ((hF_c.mul (hR1.continuousOn.sub hS1.continuousOn)).div
          (continuousOn_const.mul hua_c)
          fun p hp ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hv_pos p hp) a).ne')).congr
        fun p _ ↦ by dsimp [R, S]; rw [rhsN1L_def, nonlinN1_def, linTermL_def]
    have hg'_c : ContinuousOn g' (Set.Icc 0 T) :=
      hH1_c.comp (continuousOn_id.prodMk hch_sl) fun s hs ↦ ⟨hs, mem_univ _⟩
    have hderiv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt g (g' s) (Set.Icc 0 T) s := by
      intro s hs
      set y := charCurve T a (-1) v s t x
      have hy_d : HasDerivWithinAt (fun τ ↦ charCurve T a (-1) v τ t x) (-v (s, y) ^ a)
          (Set.Icc 0 T) s := by
        simpa [charField_def] using
          hasDerivWithinAt_charCurve ha hA₀'_pos (by linarith) hv1 hv_bnd hv_grad_alpha hs ht x
            (sign := -1)
      have hfd := (hR1.differentiableOn one_ne_zero (s, y) ⟨hs, mem_univ _⟩).hasFDerivWithinAt
      have hpath : HasDerivWithinAt (fun τ ↦ (τ, charCurve T a (-1) v τ t x))
          ((1 : ℝ), -v (s, y) ^ a) (Set.Icc 0 T) s :=
        (hasDerivWithinAt_id s _).prodMk hy_d
      have hcomp := hfd.comp_hasDerivWithinAt (t := Set.Icc 0 T ×ˢ Set.univ) s hpath
        (fun τ hτ ↦ ⟨hτ, mem_univ _⟩)
      refine hcomp.congr_deriv ?_
      have hvec : ((1 : ℝ), -v (s, y) ^ a) = (1, 0) + (-v (s, y) ^ a) • (0, 1) := by
        ext <;> simp
      rw [hvec, map_add, map_smul, smul_eq_mul,
        ← ContDiffOn.timeDeriv_eq_fderivWithin hR1 hT hs,
        ← ContDiffOn.spaceDeriv_eq_fderivWithin hR1 hs]
      obtain ⟨hReq, _⟩ := hpde (s, y) ⟨hs, mem_univ y⟩
      dsimp [g']; rw [rhsN1L_def]; linarith
    have hint := integral_eq_sub_of_hasDerivWithinAt_Icc hg_c hg'_c hderiv h0_mem ht
    dsimp [g, g'] at hint
    rw [charCurve_init ht, hR_init] at hint
    rw [phiR_def]; simp_rw [charMinus_def]; linarith
  · -- S = phiS T a F S₀ v R S along forward characteristic charPlus
    have hch_c := continuousOn_charCurve ha hA₀'_pos (by linarith) hv1 hv_bnd hv_grad_alpha
      (sign := 1)
    let g : ℝ → ℝ := fun s ↦ S (s, charCurve T a 1 v s t x)
    let g' : ℝ → ℝ := fun s ↦ rhsN2L a F v R S (s, charCurve T a 1 v s t x)
    have hch_sl : ContinuousOn (fun s ↦ charCurve T a 1 v s t x) (Set.Icc 0 T) :=
      hch_c.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
        fun s hs ↦ ⟨hs, ht, mem_univ _⟩
    have hg_c : ContinuousOn g (Set.Icc 0 T) :=
      hS1.continuousOn.comp (continuousOn_id.prodMk hch_sl) fun s hs ↦ ⟨hs, mem_univ _⟩
    have hH2_c : ContinuousOn (rhsN2L a F v R S) (Set.Icc 0 T ×ˢ Set.univ) := by
      have hua_c : ContinuousOn (fun p : ℝ × ℝ ↦ v p ^ a) (Set.Icc 0 T ×ˢ Set.univ) :=
        hv1.continuousOn.rpow_const fun p hp ↦ Or.inl (hv_pos p hp).ne'
      have hF_c : ContinuousOn (fun p : ℝ × ℝ ↦ F (v p)) (Set.Icc 0 T ×ˢ Set.univ) :=
        hF_cont.comp hv1.continuousOn fun p hp ↦ (hv_pos p hp).le
      exact ((((continuousOn_const (c := a)).div (continuousOn_const.mul hv1.continuousOn)
        fun p hp ↦ mul_ne_zero two_ne_zero (hv_pos p hp).ne').mul
        ((hS1.continuousOn.pow 2).sub (hR1.continuousOn.mul hS1.continuousOn))).add
        ((hF_c.mul (hR1.continuousOn.sub hS1.continuousOn)).div
          (continuousOn_const.mul hua_c)
          fun p hp ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hv_pos p hp) a).ne')).congr
        fun p _ ↦ by dsimp [R, S]; rw [rhsN2L_def, nonlinN2_def, linTermL_def]
    have hg'_c : ContinuousOn g' (Set.Icc 0 T) :=
      hH2_c.comp (continuousOn_id.prodMk hch_sl) fun s hs ↦ ⟨hs, mem_univ _⟩
    have hderiv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt g (g' s) (Set.Icc 0 T) s := by
      intro s hs
      set y := charCurve T a 1 v s t x
      have hy_d : HasDerivWithinAt (fun τ ↦ charCurve T a 1 v τ t x) (v (s, y) ^ a)
          (Set.Icc 0 T) s := by
        simpa [charField_def] using
          hasDerivWithinAt_charCurve ha hA₀'_pos (by linarith) hv1 hv_bnd hv_grad_alpha hs ht x
            (sign := 1)
      have hfd := (hS1.differentiableOn one_ne_zero (s, y) ⟨hs, mem_univ _⟩).hasFDerivWithinAt
      have hpath : HasDerivWithinAt (fun τ ↦ (τ, charCurve T a 1 v τ t x))
          ((1 : ℝ), v (s, y) ^ a) (Set.Icc 0 T) s :=
        (hasDerivWithinAt_id s _).prodMk hy_d
      have hcomp := hfd.comp_hasDerivWithinAt (t := Set.Icc 0 T ×ˢ Set.univ) s hpath
        (fun τ hτ ↦ ⟨hτ, mem_univ _⟩)
      refine hcomp.congr_deriv ?_
      have hvec : ((1 : ℝ), v (s, y) ^ a) = (1, 0) + (v (s, y) ^ a) • (0, 1) := by
        ext <;> simp
      rw [hvec, map_add, map_smul, smul_eq_mul,
        ← ContDiffOn.timeDeriv_eq_fderivWithin hS1 hT hs,
        ← ContDiffOn.spaceDeriv_eq_fderivWithin hS1 hs]
      obtain ⟨_, hSeq⟩ := hpde (s, y) ⟨hs, mem_univ y⟩
      dsimp [g']; rw [rhsN2L_def]; linarith
    have hint := integral_eq_sub_of_hasDerivWithinAt_Icc hg_c hg'_c hderiv h0_mem ht
    dsimp [g, g'] at hint
    rw [charCurve_init ht, hS_init] at hint
    rw [phiS_def]; simp_rw [charPlus_def]; linarith
  · -- v = phiU u₀ R S
    have hut1 := (ContDiffOn.timeDeriv_contDiffOn hv2 hT (m := 1)).continuousOn
    have hint := integral_eq_sub_of_hasDerivWithinAt_Icc
      (hv1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨hs, mem_univ _⟩)
      (hut1.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩)
      (fun s hs ↦ ContDiffOn.hasDerivWithinAt_timeDeriv hv1 hT hs (x := x)) h0_mem ht
    dsimp at hint
    rw [hv0 x] at hint
    have havg : (fun s ↦ (R (s, x) + S (s, x)) / 2) = fun s ↦ timeDeriv T v (s, x) :=
      funext fun s ↦ by dsimp [R, S]; rw [riemannR_def, riemannS_def]; ring
    rw [phiU_def, havg, hint]; ring

end CharacteristicRepresentation

/-! ### 3. Main Theorem (`Theorem \ref{main}`) and Remarks -/

section MainTheorem

private lemma isWaveCauchySol_shift {T t₀ a : ℝ} {u₀ u₁ F : ℝ → ℝ} {w : ℝ × ℝ → ℝ}
    (ht₀_nn : 0 ≤ t₀) (ht₀_lt : t₀ < T)
    (hwave : IsWaveCauchySol T a u₀ u₁ F w) :
    let T' : ℝ := T - t₀
    let w_sh : ℝ × ℝ → ℝ := fun q ↦ w (t₀ + q.1, q.2)
    IsWaveCauchySol T' a (fun x ↦ w (t₀, x)) (fun x ↦ timeDeriv T w (t₀, x)) F w_sh ∧
    (∀ τ ∈ Set.Icc 0 T', ∀ x : ℝ,
      timeDeriv T' w_sh (τ, x) = timeDeriv T w (t₀ + τ, x) ∧
      spaceDeriv w_sh (τ, x) = spaceDeriv w (t₀ + τ, x) ∧
      riemannR T' a w_sh (τ, x) = riemannR T a w (t₀ + τ, x) ∧
      riemannS T' a w_sh (τ, x) = riemannS T a w (t₀ + τ, x) ∧
      timeDeriv T' (riemannR T' a w_sh) (τ, x) = timeDeriv T (riemannR T a w) (t₀ + τ, x) ∧
      spaceDeriv (riemannR T' a w_sh) (τ, x) = spaceDeriv (riemannR T a w) (t₀ + τ, x) ∧
      timeDeriv T' (riemannS T' a w_sh) (τ, x) = timeDeriv T (riemannS T a w) (t₀ + τ, x) ∧
      spaceDeriv (riemannS T' a w_sh) (τ, x) = spaceDeriv (riemannS T a w) (t₀ + τ, x)) := by
  intro T' w_sh
  have hT' : 0 < T' := sub_pos.mpr ht₀_lt
  rw [isWaveCauchySol_def] at hwave
  rcases hwave with ⟨hT, hw2, hw_pos, _, _, hpde⟩
  have hw1 : ContDiffOn ℝ 1 w (Set.Icc 0 T ×ˢ Set.univ) := hw2.of_le (by norm_num)
  have hshift_map : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ (t₀ + q.1, q.2)) :=
    (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have hmaps : MapsTo (fun q : ℝ × ℝ ↦ (t₀ + q.1, q.2))
      (Set.Icc 0 T' ×ˢ Set.univ) (Set.Icc 0 T ×ˢ Set.univ) := fun q hq ↦
    ⟨⟨by linarith [hq.1.1], by dsimp [T'] at hq; linarith [hq.1.2]⟩, mem_univ _⟩
  have hw_sh2 : ContDiffOn ℝ 2 w_sh (Set.Icc 0 T' ×ˢ Set.univ) :=
    hw2.comp hshift_map.contDiffOn hmaps
  have hw_sh1 : ContDiffOn ℝ 1 w_sh (Set.Icc 0 T' ×ˢ Set.univ) := hw_sh2.of_le (by norm_num)
  have hwt_eq : ∀ τ ∈ Set.Icc 0 T', ∀ x : ℝ,
      timeDeriv T' w_sh (τ, x) = timeDeriv T w (t₀ + τ, x) := fun τ hτ x ↦ by
    have hmem : t₀ + τ ∈ Set.Icc 0 T :=
      ⟨by linarith [hτ.1], by dsimp [T'] at hτ; linarith [hτ.2]⟩
    have hd1 := ContDiffOn.hasDerivWithinAt_timeDeriv hw1 hT hmem (x := x)
    have hlin : HasDerivWithinAt (fun s ↦ t₀ + s) 1 (Set.Icc 0 T') τ :=
      ((hasDerivAt_id' τ).const_add t₀).hasDerivWithinAt
    have hcomp := hd1.comp τ hlin
      (fun s hs ↦ ⟨by linarith [hs.1], by dsimp [T'] at hs; linarith [hs.2]⟩)
    rw [timeDeriv_def]; dsimp [w_sh]
    change derivWithin ((fun s ↦ w (s, x)) ∘ fun s ↦ t₀ + s) (Set.Icc 0 T') τ =
      timeDeriv T w (t₀ + τ, x)
    simpa only [mul_one] using hcomp.derivWithin ((uniqueDiffOn_Icc hT') τ hτ)
  have hwx_eq : ∀ τ ∈ Set.Icc 0 T', ∀ x : ℝ,
      spaceDeriv w_sh (τ, x) = spaceDeriv w (t₀ + τ, x) := fun _ _ _ ↦ by
    rw [spaceDeriv_def, spaceDeriv_def]
  have hR_eq : ∀ τ ∈ Set.Icc 0 T', ∀ x : ℝ,
      riemannR T' a w_sh (τ, x) = riemannR T a w (t₀ + τ, x) := fun τ hτ x ↦ by
    dsimp [w_sh]; rw [riemannR_def, riemannR_def, hwt_eq τ hτ x, hwx_eq τ hτ x]
  have hS_eq : ∀ τ ∈ Set.Icc 0 T', ∀ x : ℝ,
      riemannS T' a w_sh (τ, x) = riemannS T a w (t₀ + τ, x) := fun τ hτ x ↦ by
    dsimp [w_sh]; rw [riemannS_def, riemannS_def, hwt_eq τ hτ x, hwx_eq τ hτ x]
  have hR1 : ContDiffOn ℝ 1 (riemannR T a w) (Set.Icc 0 T ×ˢ Set.univ) := by
    have hwt1 := ContDiffOn.timeDeriv_contDiffOn hw2 hT (m := 1)
    have hwx1 := ContDiffOn.spaceDeriv_contDiffOn hw2 hT (m := 1)
    have hwa1 := hw1.rpow_const_of_ne (p := a) (fun p hp ↦ (hw_pos p hp).ne')
    exact (hwt1.add (hwa1.mul hwx1)).congr fun p _ ↦ riemannR_def T a w p
  have hS1 : ContDiffOn ℝ 1 (riemannS T a w) (Set.Icc 0 T ×ˢ Set.univ) := by
    have hwt1 := ContDiffOn.timeDeriv_contDiffOn hw2 hT (m := 1)
    have hwx1 := ContDiffOn.spaceDeriv_contDiffOn hw2 hT (m := 1)
    have hwa1 := hw1.rpow_const_of_ne (p := a) (fun p hp ↦ (hw_pos p hp).ne')
    exact (hwt1.sub (hwa1.mul hwx1)).congr fun p _ ↦ riemannS_def T a w p
  have hRt_eq : ∀ τ ∈ Set.Icc 0 T', ∀ x : ℝ,
      timeDeriv T' (riemannR T' a w_sh) (τ, x) = timeDeriv T (riemannR T a w) (t₀ + τ, x) := by
    intro τ hτ x
    rw [timeDeriv_congrOn (fun q hq ↦ hR_eq q.1 hq.1 q.2) ⟨hτ, mem_univ x⟩]
    have hmem : t₀ + τ ∈ Set.Icc 0 T :=
      ⟨by linarith [hτ.1], by dsimp [T'] at hτ; linarith [hτ.2]⟩
    have hd1 := ContDiffOn.hasDerivWithinAt_timeDeriv hR1 hT hmem (x := x)
    have hlin : HasDerivWithinAt (fun s ↦ t₀ + s) 1 (Set.Icc 0 T') τ :=
      ((hasDerivAt_id' τ).const_add t₀).hasDerivWithinAt
    have hcomp := hd1.comp τ hlin
      (fun s hs ↦ ⟨by linarith [hs.1], by dsimp [T'] at hs; linarith [hs.2]⟩)
    rw [timeDeriv_def]; dsimp only
    change derivWithin ((fun s ↦ riemannR T a w (s, x)) ∘ fun s ↦ t₀ + s) (Set.Icc 0 T') τ =
      timeDeriv T (riemannR T a w) (t₀ + τ, x)
    simpa only [mul_one] using hcomp.derivWithin ((uniqueDiffOn_Icc hT') τ hτ)
  have hSt_eq : ∀ τ ∈ Set.Icc 0 T', ∀ x : ℝ,
      timeDeriv T' (riemannS T' a w_sh) (τ, x) = timeDeriv T (riemannS T a w) (t₀ + τ, x) := by
    intro τ hτ x
    rw [timeDeriv_congrOn (fun q hq ↦ hS_eq q.1 hq.1 q.2) ⟨hτ, mem_univ x⟩]
    have hmem : t₀ + τ ∈ Set.Icc 0 T :=
      ⟨by linarith [hτ.1], by dsimp [T'] at hτ; linarith [hτ.2]⟩
    have hd1 := ContDiffOn.hasDerivWithinAt_timeDeriv hS1 hT hmem (x := x)
    have hlin : HasDerivWithinAt (fun s ↦ t₀ + s) 1 (Set.Icc 0 T') τ :=
      ((hasDerivAt_id' τ).const_add t₀).hasDerivWithinAt
    have hcomp := hd1.comp τ hlin
      (fun s hs ↦ ⟨by linarith [hs.1], by dsimp [T'] at hs; linarith [hs.2]⟩)
    rw [timeDeriv_def]; dsimp only
    change derivWithin ((fun s ↦ riemannS T a w (s, x)) ∘ fun s ↦ t₀ + s) (Set.Icc 0 T') τ =
      timeDeriv T (riemannS T a w) (t₀ + τ, x)
    simpa only [mul_one] using hcomp.derivWithin ((uniqueDiffOn_Icc hT') τ hτ)
  have hRx_eq : ∀ τ ∈ Set.Icc 0 T', ∀ x : ℝ,
      spaceDeriv (riemannR T' a w_sh) (τ, x) = spaceDeriv (riemannR T a w) (t₀ + τ, x) := by
    intro τ hτ x
    rw [spaceDeriv_congrOn (fun q hq ↦ hR_eq q.1 hq.1 q.2) ⟨hτ, mem_univ x⟩,
      spaceDeriv_def, spaceDeriv_def]
  have hSx_eq : ∀ τ ∈ Set.Icc 0 T', ∀ x : ℝ,
      spaceDeriv (riemannS T' a w_sh) (τ, x) = spaceDeriv (riemannS T a w) (t₀ + τ, x) := by
    intro τ hτ x
    rw [spaceDeriv_congrOn (fun q hq ↦ hS_eq q.1 hq.1 q.2) ⟨hτ, mem_univ x⟩,
      spaceDeriv_def, spaceDeriv_def]
  refine ⟨?_, fun τ hτ x ↦ ⟨hwt_eq τ hτ x, hwx_eq τ hτ x, hR_eq τ hτ x, hS_eq τ hτ x,
    hRt_eq τ hτ x, hRx_eq τ hτ x, hSt_eq τ hτ x, hSx_eq τ hτ x⟩⟩
  rw [isWaveCauchySol_def]
  refine ⟨hT', hw_sh2, fun q hq ↦ hw_pos (t₀ + q.1, q.2) (hmaps hq),
    fun x ↦ by dsimp [w_sh]; rw [add_zero],
    fun x ↦ by rw [hwt_eq 0 ⟨le_rfl, hT'.le⟩ x, add_zero],
    fun τ hτ x ↦ ?_⟩
  have hτ_icc : τ ∈ Set.Icc 0 T' := Ioc_subset_Icc_self hτ
  have hmem : t₀ + τ ∈ Set.Ioc 0 T :=
    ⟨by linarith [hτ.1], by dsimp [T'] at hτ; linarith [hτ.2]⟩
  have hwt1 := ContDiffOn.timeDeriv_contDiffOn hw2 hT (m := 1)
  have hd1 := ContDiffOn.hasDerivWithinAt_timeDeriv hwt1 hT (Ioc_subset_Icc_self hmem) (x := x)
  have hlin : HasDerivWithinAt (fun s ↦ t₀ + s) 1 (Set.Icc 0 T') τ :=
    ((hasDerivAt_id' τ).const_add t₀).hasDerivWithinAt
  have hcomp := hd1.comp τ hlin
    (fun s hs ↦ ⟨by linarith [hs.1], by dsimp [T'] at hs; linarith [hs.2]⟩)
  have hwtt_eq : timeDeriv T' (timeDeriv T' w_sh) (τ, x) =
      timeDeriv T (timeDeriv T w) (t₀ + τ, x) := by
    rw [timeDeriv_congrOn (fun q hq ↦ hwt_eq q.1 hq.1 q.2) ⟨hτ_icc, mem_univ x⟩, timeDeriv_def]
    dsimp only
    change derivWithin ((fun s ↦ timeDeriv T w (s, x)) ∘ fun s ↦ t₀ + s) (Set.Icc 0 T') τ =
      timeDeriv T (timeDeriv T w) (t₀ + τ, x)
    simpa only [mul_one] using hcomp.derivWithin ((uniqueDiffOn_Icc hT') τ hτ_icc)
  have hrhs_eq : spaceDeriv (fun q ↦ w_sh q ^ (2 * a) * spaceDeriv w_sh q) (τ, x) =
      spaceDeriv (fun q ↦ w q ^ (2 * a) * spaceDeriv w q) (t₀ + τ, x) := by
    rw [spaceDeriv_def, spaceDeriv_def]
    congr 1; funext y; dsimp [w_sh]; rw [spaceDeriv_def, spaceDeriv_def]
  rw [hwtt_eq, hrhs_eq, hwx_eq τ hτ_icc x, hpde (t₀ + τ) hmem x]

/-- **Main Theorem (`Theorem \ref{main}`, `main.tex` lines 210–219)**:
Let `u₀ ∈ C²(ℝ)` and `u₁ ∈ C¹_b(ℝ)` satisfy `\eqref{ini-con}`–`\eqref{ab2}`, and let
`F ∈ C([0, ∞)) ∩ C¹((0, ∞))` satisfy `\eqref{f-con}`–`\eqref{f-con2}`. Then there exists `T > 0`
(depending only on the constants in `\eqref{ini-con}`–`\eqref{f-con2}`) such that the 1D
quasilinear wave Cauchy problem `\eqref{req}` has a unique local `C²` classical solution
`u` on `[0, T] × ℝ` satisfying `\eqref{dc1}`–`\eqref{dc3}` for positive constants
`C₁, C₂, C₃, C₄`. -/
theorem main_theorem {a α β c₁ c₂ c₃ c₄ : ℝ} {u₀ u₁ F : ℝ → ℝ}
    (ha : 0 ≤ a) (hα : 0 ≤ α) (hαβ : α ≤ β) (haαβ : a * α ≤ β)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄)
    (hu₀_cd2 : ContDiff ℝ 2 u₀) (hu₁_c1b : IsC1b u₁)
    (hini1 : ∀ x : ℝ, c₁ * japaneseBracket x ^ (-α) ≤ u₀ x ∧ u₀ x ≤ c₂)
    (hini2 : ∀ x : ℝ,
      |u₁ x + u₀ x ^ a * deriv u₀ x| ≤ c₃ * japaneseBracket x ^ (-β) ∧
      |u₁ x - u₀ x ^ a * deriv u₀ x| ≤ c₃ * japaneseBracket x ^ (-β))
    (hini4 : ∀ x : ℝ,
      |deriv (fun y ↦ u₁ y + u₀ y ^ a * deriv u₀ y) x| ≤ c₄ * japaneseBracket x ^ (-gammaExp a α) ∧
      |deriv (fun y ↦ u₁ y - u₀ y ^ a * deriv u₀ y) x| ≤ c₄ * japaneseBracket x ^ (-gammaExp a α))
    (hF_cont : ContinuousOn F (Set.Ici 0))
    (hF_cd : ContDiffOn ℝ 1 F (Set.Ioi 0))
    (hF_bnd : ∀ K > 0, ∃ C_K > 0, ∀ θ ∈ Set.Ioc 0 K,
      |F θ| ≤ C_K * θ ^ a ∧ |deriv F θ| ≤ C_K * θ ^ (a - 1)) :
    ∃ T > 0, ∃ u : ℝ × ℝ → ℝ,
      IsWaveCauchySol T a u₀ u₁ F u ∧
      (∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0, ∃ C₄ > 0,
        ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
          C₁ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ C₂ ∧
          |riemannR T a u (t, x)| ≤ C₃ * japaneseBracket x ^ (-β) ∧
          |riemannS T a u (t, x)| ≤ C₃ * japaneseBracket x ^ (-β) ∧
          |timeDeriv T (riemannR T a u) (t, x)| + |spaceDeriv (riemannR T a u) (t, x)| ≤
            C₄ * japaneseBracket x ^ (-gammaExp a α) ∧
          |timeDeriv T (riemannS T a u) (t, x)| + |spaceDeriv (riemannS T a u) (t, x)| ≤
            C₄ * japaneseBracket x ^ (-gammaExp a α)) ∧
      (∀ v : ℝ × ℝ → ℝ,
        IsWaveCauchySol T a u₀ u₁ F v →
        (∃ C₁' > 0, ∃ C₂' > 0, ∃ C₃' > 0, ∃ C₄' > 0,
          ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
            C₁' * japaneseBracket x ^ (-α) ≤ v (t, x) ∧ v (t, x) ≤ C₂' ∧
            |riemannR T a v (t, x)| ≤ C₃' * japaneseBracket x ^ (-β) ∧
            |riemannS T a v (t, x)| ≤ C₃' * japaneseBracket x ^ (-β) ∧
            |timeDeriv T (riemannR T a v) (t, x)| + |spaceDeriv (riemannR T a v) (t, x)| ≤
              C₄' * japaneseBracket x ^ (-gammaExp a α) ∧
            |timeDeriv T (riemannS T a v) (t, x)| + |spaceDeriv (riemannS T a v) (t, x)| ≤
              C₄' * japaneseBracket x ^ (-gammaExp a α)) →
        ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, v p = u p) := by
  let R₀ : ℝ → ℝ := fun x ↦ u₁ x + u₀ x ^ a * deriv u₀ x
  let S₀ : ℝ → ℝ := fun x ↦ u₁ x - u₀ x ^ a * deriv u₀ x
  let A₀ : ℝ := c₁ / 2
  let A₁ : ℝ := 2 * c₂
  let A₃ : ℝ := 8 * c₃
  let A₄ : ℝ := 16 * c₄
  let B₁ : ℝ := c₃
  have hA₀ : 0 < A₀ := by dsimp [A₀]; linarith
  have hA₁ : 0 < A₁ := by dsimp [A₁]; linarith
  have hA₃ : 0 < A₃ := by dsimp [A₃]; linarith
  have hA₄ : 0 < A₄ := by dsimp [A₄]; linarith
  have hB₁ : 0 ≤ B₁ := hc₃.le
  obtain ⟨CF, hCF, hF_A1⟩ := hF_bnd A₁ hA₁
  have hu₁_cd1 : ContDiff ℝ 1 u₁ := ((isC1b_iff u₁).mp hu₁_c1b).1
  have hu₀_deriv_cd1 : ContDiff ℝ 1 (deriv u₀) := by
    have hu₀' := hu₀_cd2
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by norm_num] at hu₀'
    have hfd : ContDiff ℝ 1 (fderiv ℝ u₀) := (contDiff_succ_iff_fderiv.mp hu₀').2.2
    have heq : ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ u₀) = deriv u₀ := rfl
    exact heq ▸ ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp hfd)
  have hR₀_cd : ContDiff ℝ 1 R₀ :=
    hu₁_cd1.add ((hu₀_cd2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).rpow_const_of_ne (fun x ↦
      (lt_of_lt_of_le (mul_pos hc₁ (japaneseBracket_rpow_pos x (-α))) (hini1 x).1).ne') |>.mul
      hu₀_deriv_cd1)
  have hS₀_cd : ContDiff ℝ 1 S₀ :=
    hu₁_cd1.sub ((hu₀_cd2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).rpow_const_of_ne (fun x ↦
      (lt_of_lt_of_le (mul_pos hc₁ (japaneseBracket_rpow_pos x (-α))) (hini1 x).1).ne') |>.mul
      hu₀_deriv_cd1)
  have hu₀_bnd : ∀ x : ℝ, 2 * A₀ * japaneseBracket x ^ (-α) ≤ u₀ x ∧ u₀ x ≤ A₁ / 2 := fun x ↦ by
    dsimp [A₀, A₁]; ring_nf; exact hini1 x
  have hRS₀_bnd : ∀ x : ℝ,
      japaneseBracket x ^ β * |R₀ x| + japaneseBracket x ^ β * |S₀ x| ≤ A₃ / 4 :=
    fun x ↦ by
      have hjb_pos : 0 < japaneseBracket x ^ β := japaneseBracket_rpow_pos x β
      have hc : japaneseBracket x ^ β * japaneseBracket x ^ (-β) = 1 := by
        rw [← Real.rpow_add (japaneseBracket_pos x), add_neg_cancel, Real.rpow_zero]
      have h1 : japaneseBracket x ^ β * |R₀ x| ≤ c₃ := by
        calc japaneseBracket x ^ β * |R₀ x|
            ≤ japaneseBracket x ^ β * (c₃ * japaneseBracket x ^ (-β)) :=
              mul_le_mul_of_nonneg_left (hini2 x).1 hjb_pos.le
          _ = c₃ * (japaneseBracket x ^ β * japaneseBracket x ^ (-β)) := by ring
          _ = c₃ := by rw [hc, mul_one]
      have h2 : japaneseBracket x ^ β * |S₀ x| ≤ c₃ := by
        calc japaneseBracket x ^ β * |S₀ x|
            ≤ japaneseBracket x ^ β * (c₃ * japaneseBracket x ^ (-β)) :=
              mul_le_mul_of_nonneg_left (hini2 x).2 hjb_pos.le
          _ = c₃ * (japaneseBracket x ^ β * japaneseBracket x ^ (-β)) := by ring
          _ = c₃ := by rw [hc, mul_one]
      dsimp [A₃]; linarith
  have hRS₀_deriv : ∀ x : ℝ,
      japaneseBracket x ^ gammaExp a α * |deriv R₀ x| +
        japaneseBracket x ^ gammaExp a α * |deriv S₀ x| ≤ A₄ / 8 := fun x ↦ by
    have hjb_pos : 0 < japaneseBracket x ^ gammaExp a α := japaneseBracket_rpow_pos x _
    have hc : japaneseBracket x ^ gammaExp a α * japaneseBracket x ^ (-gammaExp a α) = 1 := by
      rw [← Real.rpow_add (japaneseBracket_pos x), add_neg_cancel, Real.rpow_zero]
    have h1 : japaneseBracket x ^ gammaExp a α * |deriv R₀ x| ≤ c₄ := by
      calc japaneseBracket x ^ gammaExp a α * |deriv R₀ x|
          ≤ japaneseBracket x ^ gammaExp a α * (c₄ * japaneseBracket x ^ (-gammaExp a α)) :=
            mul_le_mul_of_nonneg_left (hini4 x).1 hjb_pos.le
        _ = c₄ * (japaneseBracket x ^ gammaExp a α * japaneseBracket x ^ (-gammaExp a α)) := by ring
        _ = c₄ := by rw [hc, mul_one]
    have h2 : japaneseBracket x ^ gammaExp a α * |deriv S₀ x| ≤ c₄ := by
      calc japaneseBracket x ^ gammaExp a α * |deriv S₀ x|
          ≤ japaneseBracket x ^ gammaExp a α * (c₄ * japaneseBracket x ^ (-gammaExp a α)) :=
            mul_le_mul_of_nonneg_left (hini4 x).2 hjb_pos.le
        _ = c₄ * (japaneseBracket x ^ gammaExp a α * japaneseBracket x ^ (-gammaExp a α)) := by ring
        _ = c₄ := by rw [hc, mul_one]
    dsimp [A₄]; linarith
  have hu₀_grad : ∀ x : ℝ, japaneseBracket x ^ β * (u₀ x ^ a * |deriv u₀ x|) ≤ B₁ := fun x ↦ by
    have hpos : 0 < u₀ x :=
      lt_of_lt_of_le (mul_pos hc₁ (japaneseBracket_rpow_pos x (-α))) (hini1 x).1
    have hpow_pos : 0 < u₀ x ^ a := Real.rpow_pos_of_pos hpos a
    have hdiff : R₀ x - S₀ x = 2 * (u₀ x ^ a * deriv u₀ x) := by dsimp [R₀, S₀]; ring
    have h1 : u₀ x ^ a * |deriv u₀ x| ≤ c₃ * japaneseBracket x ^ (-β) := by
      have heq : u₀ x ^ a * |deriv u₀ x| = |R₀ x - S₀ x| / 2 := by
        rw [hdiff, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_mul,
          abs_of_pos hpow_pos]; ring
      rw [heq]
      calc |R₀ x - S₀ x| / 2 ≤ (|R₀ x| + |S₀ x|) / 2 :=
            div_le_div_of_nonneg_right (abs_sub _ _) zero_le_two
        _ ≤ c₃ * japaneseBracket x ^ (-β) := by linarith [(hini2 x).1, (hini2 x).2]
    have hc : japaneseBracket x ^ β * japaneseBracket x ^ (-β) = 1 := by
      rw [← Real.rpow_add (japaneseBracket_pos x), add_neg_cancel, Real.rpow_zero]
    calc japaneseBracket x ^ β * (u₀ x ^ a * |deriv u₀ x|)
        ≤ japaneseBracket x ^ β * (c₃ * japaneseBracket x ^ (-β)) :=
          mul_le_mul_of_nonneg_left h1 (japaneseBracket_rpow_nonneg x β)
      _ = c₃ * (japaneseBracket x ^ β * japaneseBracket x ^ (-β)) := by ring
      _ = B₁ := by dsimp [B₁]; rw [hc, mul_one]
  have hfs20_1 : ∀ x : ℝ, deriv u₀ x = (R₀ x - S₀ x) / (2 * u₀ x ^ a) := fun x ↦ by
    have hpos : 0 < u₀ x :=
      lt_of_lt_of_le (mul_pos hc₁ (japaneseBracket_rpow_pos x (-α))) (hini1 x).1
    have hpow_ne : u₀ x ^ a ≠ 0 := (Real.rpow_pos_of_pos hpos a).ne'
    dsimp [R₀, S₀]; field_simp; ring
  have hfs20_2 : ∀ x : ℝ, u₁ x = (R₀ x + S₀ x) / 2 := fun x ↦ by dsimp [R₀, S₀]; ring
  obtain ⟨T_n, hTn, hlast⟩ := last_pr ha hα hαβ haαβ hA₀ hA₁ hA₃ hA₄ hB₁ hCF
    hu₀_cd2 hu₁_c1b hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_A1 hfs20_1 hfs20_2
  dsimp only at hlast
  let T := T_n
  have hT_pos : 0 < T := hTn
  let u := picardLimitU T a F u₀ R₀ S₀
  obtain ⟨hwave_u, hRS_u_eq, hubnd_u, hRSbnd_u, hRSd_u⟩ := hlast T ⟨hT_pos, le_rfl⟩
  let A₅ : ℝ := chosenA5 a A₀ A₁ A₃ A₄ CF
  have hA₅_pos : 0 < A₅ := chosenA5_pos ha hA₀ hA₁ hA₃ hA₄ hCF
  refine ⟨T, hT_pos, u, hwave_u, ⟨A₀, hA₀, A₁, hA₁, A₃, hA₃, A₄ + A₅, by linarith, fun t ht x ↦
    ⟨(hubnd_u t ht x).1, (hubnd_u t ht x).2, (hRSbnd_u t ht x).1, (hRSbnd_u t ht x).2,
      (hRSd_u t ht x).1, (hRSd_u t ht x).2⟩⟩, ?_⟩
  -- Global uniqueness on [0, T] × ℝ via connectedness / supremum stepping
  intro v hwave_v ⟨C₁', hC₁', C₂', hC₂', C₃', hC₃', C₄', hC₄', hvbnd⟩
  let C₁m : ℝ := min A₀ C₁'
  let C₂m : ℝ := max A₁ C₂'
  let C₃m : ℝ := max A₃ C₃'
  let C₄m : ℝ := max (A₄ + A₅) C₄'
  have hC₁m : 0 < C₁m := lt_min hA₀ hC₁'
  have hC₂m : 0 < C₂m := lt_of_lt_of_le hA₁ (le_max_left _ _)
  have hC₃m : 0 < C₃m := lt_of_lt_of_le hA₃ (le_max_left _ _)
  have hC₄m : 0 < C₄m := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let A₀' : ℝ := C₁m / 2
  let A₁' : ℝ := max 1 (max (2 * C₂m) C₂m)
  let A₃' : ℝ := max (8 * C₃m) (2 * C₃m)
  let A₄' : ℝ := max (16 * C₄m) (2 * C₄m)
  let B₁' : ℝ := C₃m
  have hA₀' : 0 < A₀' := by dsimp [A₀']; positivity
  have hA₁' : 0 < A₁' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hA₃' : 0 < A₃' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hA₄' : 0 < A₄' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hB₁' : 0 ≤ B₁' := hC₃m.le
  obtain ⟨CF', hCF', hF_A1'⟩ := hF_bnd A₁' hA₁'
  let S_eq : Set ℝ := {t ∈ Set.Icc 0 T | ∀ s ∈ Set.Icc 0 t, ∀ x : ℝ,
    v (s, x) = u (s, x) ∧
    riemannR T a v (s, x) = riemannR T a u (s, x) ∧
    riemannS T a v (s, x) = riemannS T a u (s, x)}
  have h0_in : (0 : ℝ) ∈ S_eq := by
    refine ⟨⟨le_rfl, hT_pos.le⟩, fun s hs x ↦ ?_⟩
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    subst hs0
    have hwave_u' := hwave_u; rw [isWaveCauchySol_def] at hwave_u'
    have hwave_v' := hwave_v; rw [isWaveCauchySol_def] at hwave_v'
    have hux0 : spaceDeriv u (0, x) = deriv u₀ x := by
      rw [spaceDeriv_def]; exact congrArg (deriv · x) (funext fun y ↦ hwave_u'.2.2.2.1 y)
    have hvx0 : spaceDeriv v (0, x) = deriv u₀ x := by
      rw [spaceDeriv_def]; exact congrArg (deriv · x) (funext fun y ↦ hwave_v'.2.2.2.1 y)
    refine ⟨by dsimp [u]; rw [hwave_v'.2.2.2.1 x, hwave_u'.2.2.2.1 x], ?_, ?_⟩
    · dsimp [u]; rw [riemannR_def, riemannR_def, hwave_v'.2.2.2.1 x, hwave_u'.2.2.2.1 x,
        hwave_v'.2.2.2.2.1 x, hwave_u'.2.2.2.2.1 x, hvx0, hux0]
    · dsimp [u]; rw [riemannS_def, riemannS_def, hwave_v'.2.2.2.1 x, hwave_u'.2.2.2.1 x,
        hwave_v'.2.2.2.2.1 x, hwave_u'.2.2.2.2.1 x, hvx0, hux0]
  have hS_bdd : BddAbove S_eq := ⟨T, fun _ ht ↦ ht.1.2⟩
  let t_star : ℝ := sSup S_eq
  have ht_star_mem : t_star ∈ Set.Icc 0 T :=
    ⟨le_csSup hS_bdd h0_in, csSup_le ⟨0, h0_in⟩ fun _ ht ↦ ht.1.2⟩
  have hwave_u' := hwave_u; rw [isWaveCauchySol_def] at hwave_u'
  have hwave_v' := hwave_v; rw [isWaveCauchySol_def] at hwave_v'
  have hu1 : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ) :=
    hwave_u'.2.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hv1 : ContDiffOn ℝ 1 v (Set.Icc 0 T ×ˢ Set.univ) :=
    hwave_v'.2.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hRu1 : ContinuousOn (riemannR T a u) (Set.Icc 0 T ×ˢ Set.univ) := by
    have hwt1 := (ContDiffOn.timeDeriv_contDiffOn hwave_u'.2.1 hT_pos (m := 1)).continuousOn
    have hwx1 := (ContDiffOn.spaceDeriv_contDiffOn hwave_u'.2.1 hT_pos (m := 1)).continuousOn
    have hwa1 : ContinuousOn (fun p ↦ u p ^ a) (Set.Icc 0 T ×ˢ Set.univ) :=
      hu1.continuousOn.rpow_const fun p hp ↦ Or.inl (hwave_u'.2.2.1 p hp).ne'
    exact (hwt1.add (hwa1.mul hwx1)).congr fun p _ ↦ riemannR_def T a u p
  have hSu1 : ContinuousOn (riemannS T a u) (Set.Icc 0 T ×ˢ Set.univ) := by
    have hwt1 := (ContDiffOn.timeDeriv_contDiffOn hwave_u'.2.1 hT_pos (m := 1)).continuousOn
    have hwx1 := (ContDiffOn.spaceDeriv_contDiffOn hwave_u'.2.1 hT_pos (m := 1)).continuousOn
    have hwa1 : ContinuousOn (fun p ↦ u p ^ a) (Set.Icc 0 T ×ˢ Set.univ) :=
      hu1.continuousOn.rpow_const fun p hp ↦ Or.inl (hwave_u'.2.2.1 p hp).ne'
    exact (hwt1.sub (hwa1.mul hwx1)).congr fun p _ ↦ riemannS_def T a u p
  have hRv1 : ContinuousOn (riemannR T a v) (Set.Icc 0 T ×ˢ Set.univ) := by
    have hwt1 := (ContDiffOn.timeDeriv_contDiffOn hwave_v'.2.1 hT_pos (m := 1)).continuousOn
    have hwx1 := (ContDiffOn.spaceDeriv_contDiffOn hwave_v'.2.1 hT_pos (m := 1)).continuousOn
    have hwa1 : ContinuousOn (fun p ↦ v p ^ a) (Set.Icc 0 T ×ˢ Set.univ) :=
      hv1.continuousOn.rpow_const fun p hp ↦ Or.inl (hwave_v'.2.2.1 p hp).ne'
    exact (hwt1.add (hwa1.mul hwx1)).congr fun p _ ↦ riemannR_def T a v p
  have hSv1 : ContinuousOn (riemannS T a v) (Set.Icc 0 T ×ˢ Set.univ) := by
    have hwt1 := (ContDiffOn.timeDeriv_contDiffOn hwave_v'.2.1 hT_pos (m := 1)).continuousOn
    have hwx1 := (ContDiffOn.spaceDeriv_contDiffOn hwave_v'.2.1 hT_pos (m := 1)).continuousOn
    have hwa1 : ContinuousOn (fun p ↦ v p ^ a) (Set.Icc 0 T ×ˢ Set.univ) :=
      hv1.continuousOn.rpow_const fun p hp ↦ Or.inl (hwave_v'.2.2.1 p hp).ne'
    exact (hwt1.sub (hwa1.mul hwx1)).congr fun p _ ↦ riemannS_def T a v p
  have ht_star_in : t_star ∈ S_eq := by
    refine ⟨ht_star_mem, fun s hs x ↦ ?_⟩
    rcases lt_or_eq_of_le hs.2 with hs_lt | rfl
    · obtain ⟨t', ht'_mem, hs_lt'⟩ := exists_lt_of_lt_csSup ⟨0, h0_in⟩ hs_lt
      exact ht'_mem.2 s ⟨hs.1, hs_lt'.le⟩ x
    · -- Continuity up to s = t_star
      rcases eq_or_lt_of_le hs.1 with hs0 | hs_pos
      · rw [← hs0]; exact h0_in.2 0 ⟨le_rfl, le_rfl⟩ x
      · have hclo : t_star ∈ closure (S_eq ∩ Set.Iio t_star) := by
          rw [mem_closure_iff_nhds]
          intro U hU
          obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
          have hmin_pos : 0 < min (ε / 2) (t_star / 2) := lt_min (half_pos hε) (half_pos hs_pos)
          let r : ℝ := t_star - min (ε / 2) (t_star / 2)
          have hr_lt : r < t_star := sub_lt_self t_star hmin_pos
          have hr_pos : 0 < r := by
            have hle : min (ε / 2) (t_star / 2) ≤ t_star / 2 := min_le_right _ _
            linarith
          obtain ⟨t', ht'_mem, hlt'⟩ := exists_lt_of_lt_csSup ⟨0, h0_in⟩ hr_lt
          have hr_mem : r ∈ S_eq :=
            ⟨⟨hr_pos.le, hr_lt.le.trans ht_star_mem.2⟩,
              fun s' hs' x' ↦ ht'_mem.2 s' ⟨hs'.1, hs'.2.trans hlt'.le⟩ x'⟩
          refine ⟨r, hball ?_, hr_mem, hr_lt⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt), neg_sub]
          have hle1 : min (ε / 2) (t_star / 2) ≤ ε / 2 := min_le_left _ _
          dsimp [r]
          linarith
        have hne : (𝓝[S_eq ∩ Set.Iio t_star] t_star).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp hclo
        have hsub_icc : S_eq ∩ Set.Iio t_star ⊆ Set.Icc 0 T := fun r hr ↦ hr.1.1
        refine ⟨?_, ?_, ?_⟩
        · exact tendsto_nhds_unique
            ((hv1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
              fun r hr ↦ ⟨hr, mem_univ x⟩) t_star ht_star_mem |>.mono_left
                (nhdsWithin_mono _ hsub_icc))
            (((hu1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
              fun r hr ↦ ⟨hr, mem_univ x⟩) t_star ht_star_mem |>.mono_left
                (nhdsWithin_mono _ hsub_icc)).congr'
              (eventuallyEq_of_mem self_mem_nhdsWithin fun r hr ↦
                (hr.1.2 r ⟨hr.1.1.1, le_rfl⟩ x).1.symm))
        · exact tendsto_nhds_unique
            ((hRv1.comp (continuousOn_id.prodMk continuousOn_const)
              fun r hr ↦ ⟨hr, mem_univ x⟩) t_star ht_star_mem |>.mono_left
                (nhdsWithin_mono _ hsub_icc))
            (((hRu1.comp (continuousOn_id.prodMk continuousOn_const)
              fun r hr ↦ ⟨hr, mem_univ x⟩) t_star ht_star_mem |>.mono_left
                (nhdsWithin_mono _ hsub_icc)).congr'
              (eventuallyEq_of_mem self_mem_nhdsWithin fun r hr ↦
                (hr.1.2 r ⟨hr.1.1.1, le_rfl⟩ x).2.1.symm))
        · exact tendsto_nhds_unique
            ((hSv1.comp (continuousOn_id.prodMk continuousOn_const)
              fun r hr ↦ ⟨hr, mem_univ x⟩) t_star ht_star_mem |>.mono_left
                (nhdsWithin_mono _ hsub_icc))
            (((hSu1.comp (continuousOn_id.prodMk continuousOn_const)
              fun r hr ↦ ⟨hr, mem_univ x⟩) t_star ht_star_mem |>.mono_left
                (nhdsWithin_mono _ hsub_icc)).congr'
              (eventuallyEq_of_mem self_mem_nhdsWithin fun r hr ↦
                (hr.1.2 r ⟨hr.1.1.1, le_rfl⟩ x).2.2.symm))
  have ht_star_eq_T : t_star = T := by
    by_contra hne_T
    have ht_star_lt : t_star < T := lt_of_le_of_ne ht_star_mem.2 hne_T
    let T' : ℝ := T - t_star
    have hT'_pos : 0 < T' := sub_pos.mpr ht_star_lt
    let u₀_s : ℝ → ℝ := fun x ↦ u (t_star, x)
    let u₁_s : ℝ → ℝ := fun x ↦ timeDeriv T u (t_star, x)
    let R₀_s : ℝ → ℝ := fun x ↦ u₁_s x + u₀_s x ^ a * deriv u₀_s x
    let S₀_s : ℝ → ℝ := fun x ↦ u₁_s x - u₀_s x ^ a * deriv u₀_s x
    have hu₀_s_cd : ContDiff ℝ 1 u₀_s :=
      contDiffOn_univ.mp (hu1.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun _ _ ↦ ⟨ht_star_mem, mem_univ _⟩))
    have hR₀_s_eq : R₀_s = fun x ↦ riemannR T a u (t_star, x) :=
      funext fun x ↦ by dsimp [R₀_s, u₀_s, u₁_s]; rw [riemannR_def, spaceDeriv_def]
    have hS₀_s_eq : S₀_s = fun x ↦ riemannS T a u (t_star, x) :=
      funext fun x ↦ by dsimp [S₀_s, u₀_s, u₁_s]; rw [riemannS_def, spaceDeriv_def]
    have hR₀_s_cd : ContDiff ℝ 1 R₀_s := by
      rw [hR₀_s_eq]
      dsimp [u] at hu1 ⊢
      have hR1 : ContDiffOn ℝ 1 (riemannR T a (picardLimitU T a F u₀ R₀ S₀))
          (Set.Icc 0 T ×ˢ Set.univ) :=
        ((ContDiffOn.timeDeriv_contDiffOn hwave_u'.2.1 hT_pos (m := 1)).add
          ((hu1.rpow_const_of_ne (p := a) (fun p hp ↦ (hwave_u'.2.2.1 p hp).ne')).mul
            (ContDiffOn.spaceDeriv_contDiffOn hwave_u'.2.1 hT_pos (m := 1)))).congr
          fun p _ ↦ riemannR_def T a (picardLimitU T a F u₀ R₀ S₀) p
      exact contDiffOn_univ.mp (hR1.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun _ _ ↦ ⟨ht_star_mem, mem_univ _⟩))
    have hS₀_s_cd : ContDiff ℝ 1 S₀_s := by
      rw [hS₀_s_eq]
      dsimp [u] at hu1 ⊢
      have hS1 : ContDiffOn ℝ 1 (riemannS T a (picardLimitU T a F u₀ R₀ S₀))
          (Set.Icc 0 T ×ˢ Set.univ) :=
        ((ContDiffOn.timeDeriv_contDiffOn hwave_u'.2.1 hT_pos (m := 1)).sub
          ((hu1.rpow_const_of_ne (p := a) (fun p hp ↦ (hwave_u'.2.2.1 p hp).ne')).mul
            (ContDiffOn.spaceDeriv_contDiffOn hwave_u'.2.1 hT_pos (m := 1)))).congr
          fun p _ ↦ riemannS_def T a (picardLimitU T a F u₀ R₀ S₀) p
      exact contDiffOn_univ.mp (hS1.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun _ _ ↦ ⟨ht_star_mem, mem_univ _⟩))
    have hu₀_s_bnd : ∀ x : ℝ, 2 * A₀' * japaneseBracket x ^ (-α) ≤ u₀_s x ∧ u₀_s x ≤ A₁' / 2 := by
      intro x
      refine ⟨?_, ?_⟩
      · calc 2 * A₀' * japaneseBracket x ^ (-α)
            = C₁m * japaneseBracket x ^ (-α) := by dsimp [A₀']; ring
          _ ≤ A₀ * japaneseBracket x ^ (-α) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (japaneseBracket_rpow_nonneg x (-α))
          _ ≤ u₀_s x := (hubnd_u t_star ht_star_mem x).1
      · calc u₀_s x ≤ A₁ := (hubnd_u t_star ht_star_mem x).2
          _ ≤ C₂m := le_max_left _ _
          _ = (2 * C₂m) / 2 := by ring
          _ ≤ (max (2 * C₂m) C₂m) / 2 := div_le_div_of_nonneg_right (le_max_left _ _) zero_le_two
          _ ≤ A₁' / 2 := div_le_div_of_nonneg_right (le_max_right _ _) zero_le_two
    have hRS₀_s_bnd : ∀ x : ℝ,
        japaneseBracket x ^ β * |R₀_s x| + japaneseBracket x ^ β * |S₀_s x| ≤ A₃' / 4 := by
      intro x
      rw [hR₀_s_eq, hS₀_s_eq]
      have hjb_pos : 0 < japaneseBracket x ^ β := japaneseBracket_rpow_pos x β
      have hc : japaneseBracket x ^ β * japaneseBracket x ^ (-β) = 1 := by
        rw [← Real.rpow_add (japaneseBracket_pos x), add_neg_cancel, Real.rpow_zero]
      have h1 : japaneseBracket x ^ β * |riemannR T a u (t_star, x)| ≤ C₃m := by
        calc japaneseBracket x ^ β * |riemannR T a u (t_star, x)|
            ≤ japaneseBracket x ^ β * (A₃ * japaneseBracket x ^ (-β)) :=
              mul_le_mul_of_nonneg_left (hRSbnd_u t_star ht_star_mem x).1 hjb_pos.le
          _ = A₃ * (japaneseBracket x ^ β * japaneseBracket x ^ (-β)) := by ring
          _ = A₃ := by rw [hc, mul_one]
          _ ≤ C₃m := le_max_left _ _
      have h2 : japaneseBracket x ^ β * |riemannS T a u (t_star, x)| ≤ C₃m := by
        calc japaneseBracket x ^ β * |riemannS T a u (t_star, x)|
            ≤ japaneseBracket x ^ β * (A₃ * japaneseBracket x ^ (-β)) :=
              mul_le_mul_of_nonneg_left (hRSbnd_u t_star ht_star_mem x).2 hjb_pos.le
          _ = A₃ * (japaneseBracket x ^ β * japaneseBracket x ^ (-β)) := by ring
          _ = A₃ := by rw [hc, mul_one]
          _ ≤ C₃m := le_max_left _ _
      have hA3 : 8 * C₃m ≤ A₃' := le_max_left _ _
      linarith
    have hRS₀_s_deriv : ∀ x : ℝ,
        japaneseBracket x ^ gammaExp a α * |deriv R₀_s x| +
          japaneseBracket x ^ gammaExp a α * |deriv S₀_s x| ≤ A₄' / 8 := by
      intro x
      rw [hR₀_s_eq, hS₀_s_eq]
      have hjb_pos : 0 < japaneseBracket x ^ gammaExp a α := japaneseBracket_rpow_pos x _
      have hc : japaneseBracket x ^ gammaExp a α * japaneseBracket x ^ (-gammaExp a α) = 1 := by
        rw [← Real.rpow_add (japaneseBracket_pos x), add_neg_cancel, Real.rpow_zero]
      have hdR : |deriv (fun y ↦ riemannR T a u (t_star, y)) x| ≤
          C₄m * japaneseBracket x ^ (-gammaExp a α) := by
        rw [← spaceDeriv_def (p := (t_star, x))]
        calc |spaceDeriv (riemannR T a u) (t_star, x)|
            ≤ |timeDeriv T (riemannR T a u) (t_star, x)| +
                |spaceDeriv (riemannR T a u) (t_star, x)| := le_add_of_nonneg_left (abs_nonneg _)
          _ ≤ (A₄ + A₅) * japaneseBracket x ^ (-gammaExp a α) := (hRSd_u t_star ht_star_mem x).1
          _ ≤ C₄m * japaneseBracket x ^ (-gammaExp a α) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (japaneseBracket_rpow_nonneg x _)
      have hdS : |deriv (fun y ↦ riemannS T a u (t_star, y)) x| ≤
          C₄m * japaneseBracket x ^ (-gammaExp a α) := by
        rw [← spaceDeriv_def (p := (t_star, x))]
        calc |spaceDeriv (riemannS T a u) (t_star, x)|
            ≤ |timeDeriv T (riemannS T a u) (t_star, x)| +
                |spaceDeriv (riemannS T a u) (t_star, x)| := le_add_of_nonneg_left (abs_nonneg _)
          _ ≤ (A₄ + A₅) * japaneseBracket x ^ (-gammaExp a α) := (hRSd_u t_star ht_star_mem x).2
          _ ≤ C₄m * japaneseBracket x ^ (-gammaExp a α) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (japaneseBracket_rpow_nonneg x _)
      have h1 : japaneseBracket x ^ gammaExp a α * |deriv (fun y ↦ riemannR T a u (t_star, y)) x| ≤
          C₄m := by
        calc _ ≤ japaneseBracket x ^ gammaExp a α * (C₄m * japaneseBracket x ^ (-gammaExp a α)) :=
              mul_le_mul_of_nonneg_left hdR hjb_pos.le
          _ = C₄m * (japaneseBracket x ^ gammaExp a α * japaneseBracket x ^ (-gammaExp a α)) := by
              ring
          _ = C₄m := by rw [hc, mul_one]
      have h2 : japaneseBracket x ^ gammaExp a α * |deriv (fun y ↦ riemannS T a u (t_star, y)) x| ≤
          C₄m := by
        calc _ ≤ japaneseBracket x ^ gammaExp a α * (C₄m * japaneseBracket x ^ (-gammaExp a α)) :=
              mul_le_mul_of_nonneg_left hdS hjb_pos.le
          _ = C₄m * (japaneseBracket x ^ gammaExp a α * japaneseBracket x ^ (-gammaExp a α)) := by
              ring
          _ = C₄m := by rw [hc, mul_one]
      have hA4 : 16 * C₄m ≤ A₄' := le_max_left _ _
      linarith
    have hu₀_s_grad : ∀ x : ℝ,
        japaneseBracket x ^ β * (u₀_s x ^ a * |deriv u₀_s x|) ≤ B₁' := by
      intro x
      have hpos : 0 < u₀_s x := lt_of_lt_of_le
        (mul_pos hA₀ (japaneseBracket_rpow_pos x (-α))) (hubnd_u t_star ht_star_mem x).1
      have hpow_pos : 0 < u₀_s x ^ a := Real.rpow_pos_of_pos hpos a
      have hdiff : R₀_s x - S₀_s x = 2 * (u₀_s x ^ a * deriv u₀_s x) := by dsimp [R₀_s, S₀_s]; ring
      have h1 : u₀_s x ^ a * |deriv u₀_s x| ≤ C₃m * japaneseBracket x ^ (-β) := by
        have heq : u₀_s x ^ a * |deriv u₀_s x| = |R₀_s x - S₀_s x| / 2 := by
          rw [hdiff, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_mul, abs_of_pos hpow_pos]
          ring
        rw [heq, hR₀_s_eq, hS₀_s_eq]
        calc |riemannR T a u (t_star, x) - riemannS T a u (t_star, x)| / 2
            ≤ (|riemannR T a u (t_star, x)| + |riemannS T a u (t_star, x)|) / 2 :=
              div_le_div_of_nonneg_right (abs_sub _ _) zero_le_two
          _ ≤ A₃ * japaneseBracket x ^ (-β) := by
              linarith [(hRSbnd_u t_star ht_star_mem x).1, (hRSbnd_u t_star ht_star_mem x).2]
          _ ≤ C₃m * japaneseBracket x ^ (-β) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (japaneseBracket_rpow_nonneg x (-β))
      have hc : japaneseBracket x ^ β * japaneseBracket x ^ (-β) = 1 := by
        rw [← Real.rpow_add (japaneseBracket_pos x), add_neg_cancel, Real.rpow_zero]
      calc japaneseBracket x ^ β * (u₀_s x ^ a * |deriv u₀_s x|)
          ≤ japaneseBracket x ^ β * (C₃m * japaneseBracket x ^ (-β)) :=
            mul_le_mul_of_nonneg_left h1 (japaneseBracket_rpow_nonneg x β)
        _ = C₃m * (japaneseBracket x ^ β * japaneseBracket x ^ (-β)) := by ring
        _ = B₁' := by dsimp [B₁']; rw [hc, mul_one]
    obtain ⟨T_u, hTu, huniq⟩ := pr_non_unique ha hα hαβ haαβ hA₀' hA₁' hA₃' hA₄' hB₁' hCF'
      hu₀_s_cd hR₀_s_cd hS₀_s_cd hu₀_s_bnd hRS₀_s_bnd hRS₀_s_deriv hu₀_s_grad hF_cd hF_A1'
    let δ : ℝ := min T' T_u
    have hδ_pos : 0 < δ := lt_min hT'_pos hTu
    have hδ_mem : δ ∈ Set.Ioc 0 T_u := ⟨hδ_pos, min_le_right _ _⟩
    have hδ_le_T' : δ ≤ T' := min_le_left _ _
    obtain ⟨hu_sh_w, hu_sh_d⟩ := isWaveCauchySol_shift ht_star_mem.1 ht_star_lt hwave_u
    obtain ⟨hv_sh_w, hv_sh_d⟩ := isWaveCauchySol_shift ht_star_mem.1 ht_star_lt hwave_v
    have hv_sh_w' : IsWaveCauchySol T' a u₀_s u₁_s F (fun q ↦ v (t_star + q.1, q.2)) := by
      have heq0 : (fun x ↦ v (t_star, x)) = u₀_s :=
        funext fun x ↦ (ht_star_in.2 t_star ⟨ht_star_mem.1, le_rfl⟩ x).1
      have heq1 : (fun x ↦ timeDeriv T v (t_star, x)) = u₁_s := funext fun x ↦ by
        have hR := (ht_star_in.2 t_star ⟨ht_star_mem.1, le_rfl⟩ x).2.1
        have hS := (ht_star_in.2 t_star ⟨ht_star_mem.1, le_rfl⟩ x).2.2
        rw [riemannR_def, riemannR_def] at hR
        rw [riemannS_def, riemannS_def] at hS
        dsimp [u₁_s]; linarith
      rw [← heq0, ← heq1]; exact hv_sh_w
    have hmem_shift : ∀ {τ : ℝ}, τ ∈ Set.Icc 0 T' → t_star + τ ∈ Set.Icc 0 T :=
      fun hτ ↦ ⟨by linarith [ht_star_mem.1, hτ.1], by dsimp [T'] at hτ; linarith [hτ.2]⟩
    have hu_fp := wave_sol_is_fixed_point (T := T') (C₁ := C₁m) (C₂ := C₂m) (C₃ := C₃m) (C₄ := C₄m)
      (CF := CF') ha hα hαβ hC₁m hC₂m hC₃m hC₄m hCF' hF_cont hu_sh_w
      (fun τ hτ x ↦ by
        have hmem := hmem_shift hτ
        refine ⟨?_, ?_⟩
        · exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
            (japaneseBracket_rpow_nonneg x (-α))).trans (hubnd_u _ hmem x).1
        · exact (hubnd_u _ hmem x).2.trans (le_max_left _ _))
      (fun τ hτ x ↦ by
        have hmem := hmem_shift hτ
        rw [(hu_sh_d τ hτ x).2.2.1, (hu_sh_d τ hτ x).2.2.2.1]
        exact ⟨(hRSbnd_u _ hmem x).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (japaneseBracket_rpow_nonneg x (-β))),
          (hRSbnd_u _ hmem x).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (japaneseBracket_rpow_nonneg x (-β)))⟩)
      (fun τ hτ x ↦ by
        have hmem := hmem_shift hτ
        rw [(hu_sh_d τ hτ x).2.2.2.2.1, (hu_sh_d τ hτ x).2.2.2.2.2.1,
          (hu_sh_d τ hτ x).2.2.2.2.2.2.1, (hu_sh_d τ hτ x).2.2.2.2.2.2.2]
        exact ⟨(hRSd_u _ hmem x).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (japaneseBracket_rpow_nonneg x _)),
          (hRSd_u _ hmem x).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (japaneseBracket_rpow_nonneg x _))⟩)
    have hv_fp := wave_sol_is_fixed_point (T := T') (C₁ := C₁m) (C₂ := C₂m) (C₃ := C₃m) (C₄ := C₄m)
      (CF := CF') ha hα hαβ hC₁m hC₂m hC₃m hC₄m hCF' hF_cont hv_sh_w'
      (fun τ hτ x ↦ by
        have hmem := hmem_shift hτ
        refine ⟨?_, ?_⟩
        · exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
            (japaneseBracket_rpow_nonneg x (-α))).trans (hvbnd _ hmem x).1
        · exact (hvbnd _ hmem x).2.1.trans (le_max_right _ _))
      (fun τ hτ x ↦ by
        have hmem := hmem_shift hτ
        rw [(hv_sh_d τ hτ x).2.2.1, (hv_sh_d τ hτ x).2.2.2.1]
        exact ⟨(hvbnd _ hmem x).2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (japaneseBracket_rpow_nonneg x (-β))),
          (hvbnd _ hmem x).2.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (japaneseBracket_rpow_nonneg x (-β)))⟩)
      (fun τ hτ x ↦ by
        have hmem := hmem_shift hτ
        rw [(hv_sh_d τ hτ x).2.2.2.2.1, (hv_sh_d τ hτ x).2.2.2.2.2.1,
          (hv_sh_d τ hτ x).2.2.2.2.2.2.1, (hv_sh_d τ hτ x).2.2.2.2.2.2.2]
        exact ⟨(hvbnd _ hmem x).2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (japaneseBracket_rpow_nonneg x _)),
          (hvbnd _ hmem x).2.2.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (japaneseBracket_rpow_nonneg x _))⟩)
    have hu_fp' : InSetX T' a α β A₀' A₁' (chosenA2 a A₀' A₃' B₁') A₃' u₀_s
          (fun q ↦ u (t_star + q.1, q.2)) ∧
        InSetY T' a α β A₃' A₄' (chosenA5 a A₀' A₁' A₃' A₄' CF') R₀_s
          (riemannR T' a fun q ↦ u (t_star + q.1, q.2)) ∧
        InSetY T' a α β A₃' A₄' (chosenA5 a A₀' A₁' A₃' A₄' CF') S₀_s
          (riemannS T' a fun q ↦ u (t_star + q.1, q.2)) ∧
        ∀ t ∈ Set.Icc 0 T', ∀ x : ℝ,
          riemannR T' a (fun q ↦ u (t_star + q.1, q.2)) (t, x) =
            phiR T' a F R₀_s (fun q ↦ u (t_star + q.1, q.2))
              (riemannR T' a fun q ↦ u (t_star + q.1, q.2))
              (riemannS T' a fun q ↦ u (t_star + q.1, q.2)) (t, x) ∧
          riemannS T' a (fun q ↦ u (t_star + q.1, q.2)) (t, x) =
            phiS T' a F S₀_s (fun q ↦ u (t_star + q.1, q.2))
              (riemannR T' a fun q ↦ u (t_star + q.1, q.2))
              (riemannS T' a fun q ↦ u (t_star + q.1, q.2)) (t, x) ∧
          u (t_star + t, x) =
            phiU u₀_s (riemannR T' a fun q ↦ u (t_star + q.1, q.2))
              (riemannS T' a fun q ↦ u (t_star + q.1, q.2)) (t, x) := hu_fp
    have hv_fp' : InSetX T' a α β A₀' A₁' (chosenA2 a A₀' A₃' B₁') A₃' u₀_s
          (fun q ↦ v (t_star + q.1, q.2)) ∧
        InSetY T' a α β A₃' A₄' (chosenA5 a A₀' A₁' A₃' A₄' CF') R₀_s
          (riemannR T' a fun q ↦ v (t_star + q.1, q.2)) ∧
        InSetY T' a α β A₃' A₄' (chosenA5 a A₀' A₁' A₃' A₄' CF') S₀_s
          (riemannS T' a fun q ↦ v (t_star + q.1, q.2)) ∧
        ∀ t ∈ Set.Icc 0 T', ∀ x : ℝ,
          riemannR T' a (fun q ↦ v (t_star + q.1, q.2)) (t, x) =
            phiR T' a F R₀_s (fun q ↦ v (t_star + q.1, q.2))
              (riemannR T' a fun q ↦ v (t_star + q.1, q.2))
              (riemannS T' a fun q ↦ v (t_star + q.1, q.2)) (t, x) ∧
          riemannS T' a (fun q ↦ v (t_star + q.1, q.2)) (t, x) =
            phiS T' a F S₀_s (fun q ↦ v (t_star + q.1, q.2))
              (riemannR T' a fun q ↦ v (t_star + q.1, q.2))
              (riemannS T' a fun q ↦ v (t_star + q.1, q.2)) (t, x) ∧
          v (t_star + t, x) =
            phiU u₀_s (riemannR T' a fun q ↦ v (t_star + q.1, q.2))
              (riemannS T' a fun q ↦ v (t_star + q.1, q.2)) (t, x) := hv_fp
    -- Restrict hu_fp' and hv_fp' from [0, T'] to [0, δ]
    have hsub_δ : Set.Icc 0 δ ×ˢ (Set.univ : Set ℝ) ⊆ Set.Icc 0 T' ×ˢ Set.univ :=
      prod_mono_left (Icc_subset_Icc_right hδ_le_T')
    have hchar_res : ∀ (w : ℝ × ℝ → ℝ)
        (hw : InSetX T' a α β A₀' A₁' (chosenA2 a A₀' A₃' B₁') A₃' u₀_s w)
        (s τ x : ℝ), s ∈ Set.Icc 0 δ → τ ∈ Set.Icc 0 δ → ∀ (sign : ℝ), |sign| ≤ 1 →
        charCurve δ a sign w s τ x = charCurve T' a sign w s τ x := by
      intro w hw s τ x hs hτ sign hsign
      have hw_p := (inSetX_iff T' a α β A₀' A₁' (chosenA2 a A₀' A₃' B₁') A₃' u₀_s w).mp hw
      have hA₂'_pos : 0 < chosenA2 a A₀' A₃' B₁' := chosenA2_pos ha hA₀' hA₃' hB₁'
      have hw_grad := fun r hr y ↦ hw.grad_alpha hA₂'_pos.le hαβ (t := r) hr y
      have hγ_deriv : ∀ r ∈ Set.Icc 0 δ,
          HasDerivWithinAt (fun r ↦ charCurve T' a sign w r τ x)
            (sign * w (r, charCurve T' a sign w r τ x) ^ a) (Set.Icc 0 δ) r := fun r hr ↦
        (hasDerivWithinAt_charCurve ha hA₀' hA₂'_pos.le hw_p.1 hw_p.2.2.1 hw_grad
          (Icc_subset_Icc_right hδ_le_T' hr) (Icc_subset_Icc_right hδ_le_T' hτ) x).mono
          (Icc_subset_Icc_right hδ_le_T')
      exact (eq_charCurve_of_hasDerivWithinAt ha hA₀' hA₂'_pos.le
        (hw_p.1.mono hsub_δ) (fun r hr y ↦ hw_p.2.2.1 r (Icc_subset_Icc_right hδ_le_T' hr) y)
        (fun r hr y ↦ hw_grad r (Icc_subset_Icc_right hδ_le_T' hr) y)
        hτ (γ := fun r ↦ charCurve T' a sign w r τ x)
        (fun r hr ↦ (hγ_deriv r hr).continuousWithinAt)
        (charCurve_init (Icc_subset_Icc_right hδ_le_T' hτ) x) hγ_deriv hs).symm
    have mk_res_X : ∀ (w : ℝ × ℝ → ℝ)
        (hw : InSetX T' a α β A₀' A₁' (chosenA2 a A₀' A₃' B₁') A₃' u₀_s w),
        InSetX δ a α β A₀' A₁' (chosenA2 a A₀' A₃' B₁') A₃' u₀_s w := fun w hw ↦ by
      have hp := (inSetX_iff T' a α β A₀' A₁' (chosenA2 a A₀' A₃' B₁') A₃' u₀_s w).mp hw
      refine (inSetX_iff δ a α β A₀' A₁' (chosenA2 a A₀' A₃' B₁') A₃' u₀_s w).mpr
        ⟨hp.1.mono hsub_δ, hp.2.1,
          fun r hr y ↦ hp.2.2.1 r (Icc_subset_Icc_right hδ_le_T' hr) y,
          fun r hr y ↦ hp.2.2.2.1 r (Icc_subset_Icc_right hδ_le_T' hr) y,
          fun r hr y ↦ ?_⟩
      have hd1 := ContDiffOn.hasDerivWithinAt_timeDeriv hp.1 hT'_pos
        (Icc_subset_Icc_right hδ_le_T' hr) (x := y)
      rw [timeDeriv_def,
        (hd1.mono (Icc_subset_Icc_right hδ_le_T')).derivWithin ((uniqueDiffOn_Icc hδ_pos) r hr)]
      exact hp.2.2.2.2 r (Icc_subset_Icc_right hδ_le_T' hr) y
    have mk_res_Y : ∀ {g₀ : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
        (hg : InSetY T' a α β A₃' A₄' (chosenA5 a A₀' A₁' A₃' A₄' CF') g₀ g),
        InSetY δ a α β A₃' A₄' (chosenA5 a A₀' A₁' A₃' A₄' CF') g₀ g := fun {g₀ g} hg ↦ by
      have hp := (inSetY_iff T' a α β A₃' A₄' (chosenA5 a A₀' A₁' A₃' A₄' CF') g₀ g).mp hg
      refine (inSetY_iff δ a α β A₃' A₄' (chosenA5 a A₀' A₁' A₃' A₄' CF') g₀ g).mpr
        ⟨hp.1.mono hsub_δ, hp.2.1,
          fun r hr y ↦ hp.2.2.1 r (Icc_subset_Icc_right hδ_le_T' hr) y,
          fun r hr y ↦ hp.2.2.2.1 r (Icc_subset_Icc_right hδ_le_T' hr) y,
          fun r hr y ↦ ?_⟩
      have hd1 := ContDiffOn.hasDerivWithinAt_timeDeriv hp.1 hT'_pos
        (Icc_subset_Icc_right hδ_le_T' hr) (x := y)
      rw [timeDeriv_def,
        (hd1.mono (Icc_subset_Icc_right hδ_le_T')).derivWithin ((uniqueDiffOn_Icc hδ_pos) r hr)]
      exact hp.2.2.2.2 r (Icc_subset_Icc_right hδ_le_T' hr) y
    have hstep := huniq δ hδ_mem
      (mk_res_X _ hu_fp'.1) (mk_res_Y hu_fp'.2.1) (mk_res_Y hu_fp'.2.2.1)
      (mk_res_X _ hv_fp'.1) (mk_res_Y hv_fp'.2.1) (mk_res_Y hv_fp'.2.2.1)
      (fun τ hτ x ↦ by
        obtain ⟨h1, h2, h3⟩ := hu_fp'.2.2.2 τ (Icc_subset_Icc_right hδ_le_T' hτ) x
        refine ⟨?_, ?_, h3⟩
        · rw [h1, phiR_def, phiR_def]; simp_rw [charMinus_def]
          have h0c := hchar_res _ hu_fp'.1 0 τ x ⟨le_rfl, hδ_pos.le⟩ hτ (-1) (by norm_num)
          rw [h0c]; congr 1
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          have hs_mem := Set.uIcc_subset_Icc ⟨le_rfl, hδ_pos.le⟩ hτ hs
          rw [hchar_res _ hu_fp'.1 s τ x hs_mem hτ (-1) (by norm_num)]
        · rw [h2, phiS_def, phiS_def]; simp_rw [charPlus_def]
          have h0c := hchar_res _ hu_fp'.1 0 τ x ⟨le_rfl, hδ_pos.le⟩ hτ 1 (by norm_num)
          rw [h0c]; congr 1
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          have hs_mem := Set.uIcc_subset_Icc ⟨le_rfl, hδ_pos.le⟩ hτ hs
          rw [hchar_res _ hu_fp'.1 s τ x hs_mem hτ 1 (by norm_num)])
      (fun τ hτ x ↦ by
        obtain ⟨h1, h2, h3⟩ := hv_fp'.2.2.2 τ (Icc_subset_Icc_right hδ_le_T' hτ) x
        refine ⟨?_, ?_, h3⟩
        · rw [h1, phiR_def, phiR_def]; simp_rw [charMinus_def]
          have h0c := hchar_res _ hv_fp'.1 0 τ x ⟨le_rfl, hδ_pos.le⟩ hτ (-1) (by norm_num)
          rw [h0c]; congr 1
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          have hs_mem := Set.uIcc_subset_Icc ⟨le_rfl, hδ_pos.le⟩ hτ hs
          rw [hchar_res _ hv_fp'.1 s τ x hs_mem hτ (-1) (by norm_num)]
        · rw [h2, phiS_def, phiS_def]; simp_rw [charPlus_def]
          have h0c := hchar_res _ hv_fp'.1 0 τ x ⟨le_rfl, hδ_pos.le⟩ hτ 1 (by norm_num)
          rw [h0c]; congr 1
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          have hs_mem := Set.uIcc_subset_Icc ⟨le_rfl, hδ_pos.le⟩ hτ hs
          rw [hchar_res _ hv_fp'.1 s τ x hs_mem hτ 1 (by norm_num)])
    have h_next_in : t_star + δ ∈ S_eq := by
      refine ⟨⟨by linarith [ht_star_mem.1], by dsimp [T'] at hδ_le_T'; linarith⟩, fun s hs x ↦ ?_⟩
      rcases le_or_gt s t_star with hle | hgt
      · exact ht_star_in.2 s ⟨hs.1, hle⟩ x
      · let τ : ℝ := s - t_star
        have hτ : τ ∈ Set.Icc 0 δ := ⟨by linarith, by dsimp [τ]; linarith [hs.2]⟩
        have hτ' : τ ∈ Set.Icc 0 T' := Icc_subset_Icc_right hδ_le_T' hτ
        obtain ⟨hu_eq, hR_eq, hS_eq⟩ := hstep τ hτ x
        have hs_eq : t_star + τ = s := by dsimp [τ]; ring
        rw [← hs_eq]
        refine ⟨hu_eq.symm, ?_, ?_⟩
        · rw [← (hv_sh_d τ hτ' x).2.2.1, ← (hu_sh_d τ hτ' x).2.2.1]; exact hR_eq.symm
        · rw [← (hv_sh_d τ hτ' x).2.2.2.1, ← (hu_sh_d τ hτ' x).2.2.2.1]; exact hS_eq.symm
    linarith [le_csSup hS_bdd h_next_in]
  intro p hp
  rw [← ht_star_eq_T] at hp
  exact (ht_star_in.2 p.1 hp.1 p.2).1

/-- **Exponent redundancy remarks (`Remark`, `main.tex` lines 229–230)**:
when `0 ≤ a ≤ 1`, `\eqref{ab1}` (`α ≤ β`) implies `\eqref{ab2}` (`a * α ≤ β`). -/
theorem remark_ab1_implies_ab2 {a α β : ℝ} (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hα : 0 ≤ α)
    (hαβ : α ≤ β) : a * α ≤ β := by
  nlinarith

/-- **Exponent redundancy remarks (`Remark`, `main.tex` lines 229–230)**:
when `1 ≤ a`, `\eqref{ab2}` (`a * α ≤ β`) implies `\eqref{ab1}` (`α ≤ β`). -/
theorem remark_ab2_implies_ab1 {a α β : ℝ} (ha1 : 1 ≤ a) (hα : 0 ≤ α)
    (haαβ : a * α ≤ β) : α ≤ β := by
  nlinarith

/-- **Power-decay initial data verification (`Remark`, `main.tex` lines 227–230)**:
for `(u₀(x), u₁(x)) = (⟨x⟩^{-α₁}, ⟨x⟩^{-α₂})` with `α₁, α₂ ≥ 0`, `α₂ ≥ α₁`, and
`a * α₁ ≤ α₂`, all initial-data assumptions `\eqref{ini-con}`–`\eqref{ab2}` are satisfied
with `α = α₁` and `β = min α₂ ((a + 1) * α₁ + 1)`. -/
theorem remark_power_initial_data {a α₁ α₂ : ℝ} (ha : 0 ≤ a) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (h12 : α₁ ≤ α₂) (ha12 : a * α₁ ≤ α₂) :
    let u₀ : ℝ → ℝ := fun x ↦ japaneseBracket x ^ (-α₁)
    let u₁ : ℝ → ℝ := fun x ↦ japaneseBracket x ^ (-α₂)
    ContDiff ℝ 2 u₀ ∧ IsC1b u₁ ∧
    ∃ β ≥ 0, α₁ ≤ β ∧ a * α₁ ≤ β ∧
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ c₃ > 0, ∃ c₄ > 0,
      (∀ x : ℝ, c₁ * japaneseBracket x ^ (-α₁) ≤ u₀ x ∧ u₀ x ≤ c₂) ∧
      (∀ x : ℝ,
        |u₁ x + u₀ x ^ a * deriv u₀ x| ≤ c₃ * japaneseBracket x ^ (-β) ∧
        |u₁ x - u₀ x ^ a * deriv u₀ x| ≤ c₃ * japaneseBracket x ^ (-β)) ∧
      (∀ x : ℝ,
        |deriv (fun y ↦ u₁ y + u₀ y ^ a * deriv u₀ y) x| ≤
          c₄ * japaneseBracket x ^ (-gammaExp a α₁) ∧
        |deriv (fun y ↦ u₁ y - u₀ y ^ a * deriv u₀ y) x| ≤
          c₄ * japaneseBracket x ^ (-gammaExp a α₁)) := by
  intro u₀ u₁
  have hjb_ne : ∀ x : ℝ, japaneseBracket x ≠ 0 := fun x ↦ (japaneseBracket_pos x).ne'
  have hu₀_cd2 : ContDiff ℝ 2 u₀ :=
    contDiff_japaneseBracket.rpow_const_of_ne hjb_ne
  have hu₁_cd1 : ContDiff ℝ 1 u₁ :=
    contDiff_japaneseBracket.rpow_const_of_ne hjb_ne
  have hd_pow : ∀ (p x : ℝ),
      HasDerivAt (fun y : ℝ ↦ japaneseBracket y ^ p)
        (p * x * japaneseBracket x ^ (p - 2)) x := by
    intro p x
    have hcomp := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (hjb_ne x))).comp x
      (hasDerivAt_japaneseBracket x)
    refine hcomp.congr_deriv ?_
    have hsub : japaneseBracket x ^ (p - 1) / japaneseBracket x = japaneseBracket x ^ (p - 2) := by
      rw [← Real.rpow_sub_one (hjb_ne x)]
      congr 1; ring
    calc p * japaneseBracket x ^ (p - 1) * (x / japaneseBracket x)
        = p * x * (japaneseBracket x ^ (p - 1) / japaneseBracket x) := by ring
      _ = p * x * japaneseBracket x ^ (p - 2) := by rw [hsub]
  have hu₁_c1b : IsC1b u₁ := by
    rw [isC1b_iff]
    refine ⟨hu₁_cd1, ⟨1 + α₂, fun x ↦ ?_⟩⟩
    have h1 : |u₁ x| ≤ 1 := by
      dsimp [u₁]
      rw [abs_of_pos (japaneseBracket_rpow_pos x (-α₂))]
      exact japaneseBracket_rpow_neg_le_one x hα₂
    have h2 : |deriv u₁ x| ≤ α₂ := by
      rw [(hd_pow (-α₂) x).deriv, abs_mul, abs_mul, abs_neg, abs_of_nonneg hα₂,
        abs_of_pos (japaneseBracket_rpow_pos x (-α₂ - 2))]
      have hjb_ge1 : 1 ≤ japaneseBracket x := one_le_japaneseBracket x
      have hx_le : |x| ≤ japaneseBracket x ^ (1 : ℝ) := by
        simpa using abs_le_japaneseBracket x
      have hpow_le : japaneseBracket x ^ (-α₂ - 2) ≤ japaneseBracket x ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hjb_ge1 (by linarith)
      calc α₂ * |x| * japaneseBracket x ^ (-α₂ - 2)
          ≤ α₂ * japaneseBracket x ^ (1 : ℝ) * japaneseBracket x ^ (-1 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hx_le hα₂) hpow_le
              (japaneseBracket_rpow_nonneg x _) (by positivity)
        _ = α₂ * (japaneseBracket x ^ (1 : ℝ) * japaneseBracket x ^ (-1 : ℝ)) := by ring
        _ = α₂ := by
            rw [← Real.rpow_add (japaneseBracket_pos x), add_neg_cancel, Real.rpow_zero, mul_one]
    linarith
  let q : ℝ := (a + 1) * α₁ + 2
  let β : ℝ := min α₂ ((a + 1) * α₁ + 1)
  have hβ_nn : 0 ≤ β := le_min hα₂ (by positivity)
  have hα₁_β : α₁ ≤ β := le_min h12 (by nlinarith)
  have haα₁_β : a * α₁ ≤ β := le_min ha12 (by linarith)
  have hprod_eq : ∀ x : ℝ, u₀ x ^ a * deriv u₀ x = -α₁ * x * japaneseBracket x ^ (-q) := by
    intro x
    dsimp [u₀]
    rw [(hd_pow (-α₁) x).deriv, ← Real.rpow_mul (japaneseBracket_pos x).le]
    calc japaneseBracket x ^ (-α₁ * a) * (-α₁ * x * japaneseBracket x ^ (-α₁ - 2))
        = -α₁ * x * (japaneseBracket x ^ (-α₁ * a) * japaneseBracket x ^ (-α₁ - 2)) := by ring
      _ = -α₁ * x * japaneseBracket x ^ (-q) := by
          rw [← Real.rpow_add (japaneseBracket_pos x)]
          congr 2; dsimp [q]; ring
  have hprod_le : ∀ x : ℝ, |u₀ x ^ a * deriv u₀ x| ≤ α₁ * japaneseBracket x ^ (-β) := by
    intro x
    rw [hprod_eq x, abs_mul, abs_mul, abs_neg, abs_of_nonneg hα₁,
      abs_of_pos (japaneseBracket_rpow_pos x (-q))]
    have hjb_ge1 : 1 ≤ japaneseBracket x := one_le_japaneseBracket x
    have hx_le : |x| ≤ japaneseBracket x ^ (1 : ℝ) := by simpa using abs_le_japaneseBracket x
    calc α₁ * |x| * japaneseBracket x ^ (-q)
        ≤ α₁ * japaneseBracket x ^ (1 : ℝ) * japaneseBracket x ^ (-q) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_le hα₁)
            (japaneseBracket_rpow_nonneg x (-q))
      _ = α₁ * japaneseBracket x ^ (1 - q) := by
          rw [mul_assoc, ← Real.rpow_add (japaneseBracket_pos x), sub_eq_add_neg]
      _ ≤ α₁ * japaneseBracket x ^ (-β) := by
          have hβ_le : β ≤ (a + 1) * α₁ + 1 := min_le_right _ _
          have hle : 1 - q ≤ -β := by dsimp [q]; linarith
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hjb_ge1 hle) hα₁
  let c₃ : ℝ := 1 + α₁
  let c₄ : ℝ := α₂ + α₁ * (1 + q) + 1
  refine ⟨hu₀_cd2, hu₁_c1b, β, hβ_nn, hα₁_β, haα₁_β, 1, zero_lt_one, 1, zero_lt_one,
    c₃, by dsimp [c₃]; linarith, c₄, by dsimp [c₄, q]; positivity, ?_, ?_, ?_⟩
  · intro x
    dsimp [u₀]
    rw [one_mul]
    exact ⟨le_rfl, japaneseBracket_rpow_neg_le_one x hα₁⟩
  · intro x
    have hjb_ge1 : 1 ≤ japaneseBracket x := one_le_japaneseBracket x
    have hβ_le_α₂ : β ≤ α₂ := min_le_left _ _
    have hu₁_le : |u₁ x| ≤ 1 * japaneseBracket x ^ (-β) := by
      dsimp [u₁]
      rw [abs_of_pos (japaneseBracket_rpow_pos x (-α₂)), one_mul]
      exact Real.rpow_le_rpow_of_exponent_le hjb_ge1 (by linarith)
    refine ⟨?_, ?_⟩
    · calc |u₁ x + u₀ x ^ a * deriv u₀ x| ≤ |u₁ x| + |u₀ x ^ a * deriv u₀ x| := abs_add_le _ _
        _ ≤ 1 * japaneseBracket x ^ (-β) + α₁ * japaneseBracket x ^ (-β) :=
          add_le_add hu₁_le (hprod_le x)
        _ = c₃ * japaneseBracket x ^ (-β) := by dsimp [c₃]; ring
    · calc |u₁ x - u₀ x ^ a * deriv u₀ x| ≤ |u₁ x| + |u₀ x ^ a * deriv u₀ x| := abs_sub _ _
        _ ≤ 1 * japaneseBracket x ^ (-β) + α₁ * japaneseBracket x ^ (-β) :=
          add_le_add hu₁_le (hprod_le x)
        _ = c₃ * japaneseBracket x ^ (-β) := by dsimp [c₃]; ring
  · intro x
    have hjb_ge1 : 1 ≤ japaneseBracket x := one_le_japaneseBracket x
    have hγ_le_α₁ : gammaExp a α₁ ≤ α₁ := gammaExp_le_left ha hα₁
    have hdu₁_le : |deriv u₁ x| ≤ α₂ * japaneseBracket x ^ (-gammaExp a α₁) := by
      rw [(hd_pow (-α₂) x).deriv, abs_mul, abs_mul, abs_neg, abs_of_nonneg hα₂,
        abs_of_pos (japaneseBracket_rpow_pos x (-α₂ - 2))]
      have hx_le : |x| ≤ japaneseBracket x ^ (1 : ℝ) := by simpa using abs_le_japaneseBracket x
      calc α₂ * |x| * japaneseBracket x ^ (-α₂ - 2)
          ≤ α₂ * japaneseBracket x ^ (1 : ℝ) * japaneseBracket x ^ (-α₂ - 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_le hα₂)
              (japaneseBracket_rpow_nonneg x _)
        _ = α₂ * japaneseBracket x ^ (-α₂ - 1) := by
            rw [mul_assoc, ← Real.rpow_add (japaneseBracket_pos x)]; congr 2; ring
        _ ≤ α₂ * japaneseBracket x ^ (-gammaExp a α₁) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hjb_ge1 (by linarith)) hα₂
    have hd_prod : HasDerivAt (fun y ↦ u₀ y ^ a * deriv u₀ y)
        (-α₁ * japaneseBracket x ^ (-q) +
          α₁ * q * x ^ 2 * japaneseBracket x ^ (-q - 2)) x := by
      have heq : (fun y ↦ u₀ y ^ a * deriv u₀ y) = fun y ↦ -α₁ * y * japaneseBracket y ^ (-q) :=
        funext hprod_eq
      rw [heq]
      have h1 : HasDerivAt (fun y : ℝ ↦ -α₁ * y) (-α₁) x := by
        simpa using (hasDerivAt_id x).const_mul (-α₁)
      have h2 := hd_pow (-q) x
      refine (h1.mul h2).congr_deriv ?_
      ring
    have hd_prod_le : |deriv (fun y ↦ u₀ y ^ a * deriv u₀ y) x| ≤
        α₁ * (1 + q) * japaneseBracket x ^ (-gammaExp a α₁) := by
      rw [hd_prod.deriv]
      have hx2_le : x ^ 2 ≤ japaneseBracket x ^ (2 : ℝ) := by
        norm_cast; rw [japaneseBracket_eq_sqrt, Real.sq_sqrt (by positivity)]; linarith
      have hq_nn : 0 ≤ q := by dsimp [q]; positivity
      have hterm1 : |-α₁ * japaneseBracket x ^ (-q)| ≤
          α₁ * japaneseBracket x ^ (-gammaExp a α₁) := by
        rw [abs_mul, abs_neg, abs_of_nonneg hα₁, abs_of_pos (japaneseBracket_rpow_pos x (-q))]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hjb_ge1 (by dsimp [q]; nlinarith)) hα₁
      have hterm2 : |α₁ * q * x ^ 2 * japaneseBracket x ^ (-q - 2)| ≤
          α₁ * q * japaneseBracket x ^ (-gammaExp a α₁) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hα₁, abs_of_nonneg hq_nn,
          abs_of_nonneg (sq_nonneg x), abs_of_pos (japaneseBracket_rpow_pos x (-q - 2))]
        calc α₁ * q * x ^ 2 * japaneseBracket x ^ (-q - 2)
            ≤ α₁ * q * japaneseBracket x ^ (2 : ℝ) * japaneseBracket x ^ (-q - 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx2_le (by positivity))
                (japaneseBracket_rpow_nonneg x _)
          _ = α₁ * q * japaneseBracket x ^ (-q) := by
              rw [mul_assoc, ← Real.rpow_add (japaneseBracket_pos x)]; congr 2; ring
          _ ≤ α₁ * q * japaneseBracket x ^ (-gammaExp a α₁) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hjb_ge1 (by dsimp [q]; nlinarith)) (by positivity)
      calc |-α₁ * japaneseBracket x ^ (-q) + α₁ * q * x ^ 2 * japaneseBracket x ^ (-q - 2)|
          ≤ |-α₁ * japaneseBracket x ^ (-q)| + |α₁ * q * x ^ 2 * japaneseBracket x ^ (-q - 2)| :=
            abs_add_le _ _
        _ ≤ α₁ * japaneseBracket x ^ (-gammaExp a α₁) +
              α₁ * q * japaneseBracket x ^ (-gammaExp a α₁) :=
            add_le_add hterm1 hterm2
        _ = α₁ * (1 + q) * japaneseBracket x ^ (-gammaExp a α₁) := by ring
    have hd1 : DifferentiableAt ℝ u₁ x := (hu₁_cd1.differentiable one_ne_zero x)
    have hd2 : DifferentiableAt ℝ (fun y ↦ u₀ y ^ a * deriv u₀ y) x := hd_prod.differentiableAt
    refine ⟨?_, ?_⟩
    · change |deriv (u₁ + fun y ↦ u₀ y ^ a * deriv u₀ y) x| ≤ _
      rw [deriv_add hd1 hd2]
      calc |deriv u₁ x + deriv (fun y ↦ u₀ y ^ a * deriv u₀ y) x|
          ≤ |deriv u₁ x| + |deriv (fun y ↦ u₀ y ^ a * deriv u₀ y) x| := abs_add_le _ _
        _ ≤ (α₂ + α₁ * (1 + q)) * japaneseBracket x ^ (-gammaExp a α₁) := by
            calc |deriv u₁ x| + |deriv (fun y ↦ u₀ y ^ a * deriv u₀ y) x|
                ≤ α₂ * japaneseBracket x ^ (-gammaExp a α₁) +
                    α₁ * (1 + q) * japaneseBracket x ^ (-gammaExp a α₁) :=
                  add_le_add hdu₁_le hd_prod_le
              _ = (α₂ + α₁ * (1 + q)) * japaneseBracket x ^ (-gammaExp a α₁) := by ring
        _ ≤ c₄ * japaneseBracket x ^ (-gammaExp a α₁) :=
            mul_le_mul_of_nonneg_right (by dsimp [c₄]; linarith)
              (japaneseBracket_rpow_nonneg x (-gammaExp a α₁))
    · change |deriv (u₁ - fun y ↦ u₀ y ^ a * deriv u₀ y) x| ≤ _
      rw [deriv_sub hd1 hd2]
      calc |deriv u₁ x - deriv (fun y ↦ u₀ y ^ a * deriv u₀ y) x|
          ≤ |deriv u₁ x| + |deriv (fun y ↦ u₀ y ^ a * deriv u₀ y) x| := abs_sub _ _
        _ ≤ (α₂ + α₁ * (1 + q)) * japaneseBracket x ^ (-gammaExp a α₁) := by
            calc |deriv u₁ x| + |deriv (fun y ↦ u₀ y ^ a * deriv u₀ y) x|
                ≤ α₂ * japaneseBracket x ^ (-gammaExp a α₁) +
                    α₁ * (1 + q) * japaneseBracket x ^ (-gammaExp a α₁) :=
                  add_le_add hdu₁_le hd_prod_le
              _ = (α₂ + α₁ * (1 + q)) * japaneseBracket x ^ (-gammaExp a α₁) := by ring
        _ ≤ c₄ * japaneseBracket x ^ (-gammaExp a α₁) :=
            mul_le_mul_of_nonneg_right (by dsimp [c₄]; linarith)
              (japaneseBracket_rpow_nonneg x (-gammaExp a α₁))

/-- **Power-nonlinearity Levi condition (`main.tex` line 207)**:
`F(θ) = θ ^ b` with `0 ≤ a ≤ b` belongs to `C([0, ∞)) ∩ C¹((0, ∞))` and satisfies
`\eqref{f-con}`–`\eqref{f-con2}` on `(0, K]` for every `K > 0`. -/
theorem power_nonlinearity_assumptions {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    let F : ℝ → ℝ := fun θ ↦ θ ^ b
    ContinuousOn F (Set.Ici 0) ∧ ContDiffOn ℝ 1 F (Set.Ioi 0) ∧
    ∀ K > 0, ∃ C_K > 0, ∀ θ ∈ Set.Ioc 0 K,
      |F θ| ≤ C_K * θ ^ a ∧ |deriv F θ| ≤ C_K * θ ^ (a - 1) := by
  intro F
  have hb : 0 ≤ b := ha.trans hab
  refine ⟨continuousOn_id.rpow_const fun _ _ ↦ Or.inr hb,
    contDiffOn_id.rpow_const_of_ne fun _ hθ ↦ ne_of_gt hθ, fun K hK ↦ ?_⟩
  let C_K : ℝ := (b + 1) * K ^ (b - a)
  refine ⟨C_K, by positivity, fun θ hθ ↦ ?_⟩
  have hθ_pos : 0 < θ := hθ.1
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hpow_le : θ ^ (b - a) ≤ K ^ (b - a) := Real.rpow_le_rpow hθ_pos.le hθ.2 hba_nn
  refine ⟨?_, ?_⟩
  · dsimp [F]
    rw [abs_of_pos (Real.rpow_pos_of_pos hθ_pos b)]
    calc θ ^ b = θ ^ (b - a) * θ ^ a := by rw [← Real.rpow_add hθ_pos]; congr 1; ring
      _ ≤ K ^ (b - a) * θ ^ a := mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hθ_pos.le a)
      _ ≤ C_K * θ ^ a :=
          mul_le_mul_of_nonneg_right (by dsimp [C_K]; nlinarith [Real.rpow_nonneg hK.le (b - a)])
            (Real.rpow_nonneg hθ_pos.le a)
  · have hd : deriv F θ = b * θ ^ (b - 1) := (Real.hasDerivAt_rpow_const (Or.inl hθ_pos.ne')).deriv
    rw [hd, abs_mul, abs_of_nonneg hb, abs_of_pos (Real.rpow_pos_of_pos hθ_pos (b - 1))]
    calc b * θ ^ (b - 1) = b * θ ^ (b - a) * θ ^ (a - 1) := by
          rw [mul_assoc, ← Real.rpow_add hθ_pos]; congr 2; ring
      _ ≤ b * K ^ (b - a) * θ ^ (a - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hb)
            (Real.rpow_nonneg hθ_pos.le (a - 1))
      _ ≤ C_K * θ ^ (a - 1) :=
          mul_le_mul_of_nonneg_right (by dsimp [C_K]; nlinarith [Real.rpow_nonneg hK.le (b - a)])
            (Real.rpow_nonneg hθ_pos.le (a - 1))

/-- **Joint intended-domain non-vacuity of `main_theorem`**:
for the degenerate model `a = 1`, `α = 1`, `β = 1`, `u₀(x) = ⟨x⟩⁻¹`, `u₁(x) = ⟨x⟩⁻¹`, and
`F(θ) = θ`, all hypotheses of `Theorem \ref{main}` are jointly inhabited and yield a unique
local `C²` classical solution `u` on `[0, T] × ℝ`. -/
theorem main_theorem_inhabited :
    ∃ T > 0, ∃ u : ℝ × ℝ → ℝ,
      IsWaveCauchySol T 1 (fun x ↦ japaneseBracket x ^ (-1 : ℝ))
        (fun x ↦ japaneseBracket x ^ (-1 : ℝ)) (fun θ ↦ θ ^ (1 : ℝ)) u := by
  obtain ⟨hu₀, hu₁, β, _, hαβ, haαβ, c₁, hc₁, c₂, hc₂, c₃, hc₃, c₄, hc₄, h1, h2, h4⟩ :=
    remark_power_initial_data (a := 1) (α₁ := 1) (α₂ := 1) zero_le_one zero_le_one zero_le_one
      le_rfl (by norm_num)
  obtain ⟨hFc, hFcd, hFb⟩ := power_nonlinearity_assumptions (a := 1) (b := 1) zero_le_one le_rfl
  obtain ⟨T, hT, u, hwave, _, _⟩ := main_theorem zero_le_one zero_le_one hαβ haαβ
    hc₁ hc₂ hc₃ hc₄ hu₀ hu₁ h1 h2 h4 hFc hFcd hFb
  exact ⟨T, hT, u, hwave⟩

end MainTheorem

end Papers.arxiv_2203_08100
