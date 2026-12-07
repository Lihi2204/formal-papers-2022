module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Pinamonti, Simone Verzellesi, and Changyou Wang, "The Aronsson Equation for Absolute
Minimizers of Supremal Functionals in Carnot-Carathéodory Spaces", arXiv:2202.14008,
https://arxiv.org/abs/2202.14008 (DOI: https://doi.org/10.1112/blms.12773). Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2202_14008.HormanderJet

import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Hörmander Vector Fields, Ball–Box Estimates, and Carnot–Carathéodory Spaces

Proposition 2.1 of `arXiv:2202.14008` (Section 2.2, citing Nagel–Stein–Wainger 1985 and Gromov
1996): every step-`r` Hörmander bracket-generating family of smooth vector fields on an open
connected set `U ⊆ ℝⁿ` generates a Carnot–Carathéodory space `(U, d_X)` satisfying the compact
ball–box estimate `C_K⁻¹ |x - y| ≤ d_X(x, y) ≤ C_K |x - y|^(1/r)` and both conditions `(X1)` and
`(X2)`, together with concrete Euclidean (`r = 1`) and 3D Heisenberg (`r = 2`) witnesses.

## Main declarations

- **Local and global Hörmander / ball–box theorems (Proposition 2.1)**:
  - `isCarnotSpace_of_satisfiesHormanderStep`: Chow–Rashevskii theorem (`IsCarnotSpace`).
  - `exists_ballBox_bounds_of_satisfiesHormanderStep`: Nagel–Stein–Wainger / Gromov
    compact ball–box estimate `C_K⁻¹ ‖x - y‖ ≤ d_X(x, y) ≤ C_K ‖x - y‖^(1/r)`.
  - `proposition_hormander_carnot`: combined Proposition 2.1.
  - `conditionX1_of_satisfiesHormanderStep`: `(X1)` and `(X2)` follow from the Hörmander
    condition on any open connected `U ⊆ ℝⁿ`.
- **Concrete witnesses**:
  - `euclideanVectorFields`: coordinate vector fields on `ℝⁿ` (`r = 1`, `ConditionX1`,
    `ConditionX2`, and exact `ccDist = dist` on `Set.univ`).
  - `heisenbergVectorFields`: `X₀(x, y, z) = (1, 0, -y / 2)`,
    `X₁(x, y, z) = (0, 1, x / 2)` on `ℝ³` (`[X₀, X₁] = (0, 0, 1)`, `r = 2`, `ConditionX1`,
    `ConditionX2`).

## Source correspondence

- `main.tex` (`arXiv:2202.14008v1`), Section 2.2, lines 253–269:
  Proposition 2.1 and the subsequent deduction of `(X1)`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Nat NNReal

namespace Papers.arxiv_2202_14008

/-! ### 1. Uniform Taylor Remainder, Multi-Word Endpoint Map, and Local Ball–Box Estimate -/

section LocalBallBox

variable {m n : ℕ}

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma exists_uniform_flowJet_remainder {d : ℕ} (hd : 1 ≤ d) {V : Euc n → Euc n}
    {phi : ℝ → Euc n → Euc n} (hphi : HasFlowJet d V phi) (x₀ : Euc n) (R : ℝ) :
    ∃ C > 0, ∀ x ∈ closedBall x₀ R, ∀ s : ℝ, |s| ≤ 1 →
      ‖phi s x - (x + s ^ d • V x)‖ ≤ C * |s| ^ (d + 1) := by
  have hcoord : ∀ i : Fin n, ∃ Cᵢ > 0, ∀ x ∈ closedBall x₀ R, ∀ s : ℝ, |s| ≤ 1 →
      |(phi s x - (x + s ^ d • V x)) i| ≤ Cᵢ * |s| ^ (d + 1) := fun i ↦ by
    let pᵢ : Euc n →L[ℝ] ℝ := EuclideanSpace.proj i
    have hpᵢ_cd : ContDiff ℝ ∞ pᵢ := pᵢ.contDiff
    let g : ℝ × Euc n → ℝ := fun q ↦ pᵢ (phi q.1 q.2)
    have hg_cd : ContDiff ℝ ∞ g := hpᵢ_cd.comp hphi.smooth
    obtain ⟨M₀, hM₀⟩ :=
      (isCompact_Icc.prod (isCompact_closedBall x₀ R)).exists_bound_of_continuousOn
        (contDiff_iteratedDeriv_param hg_cd (d + 1)).continuous.continuousOn
    set Cᵢ : ℝ := max M₀ 1
    refine ⟨Cᵢ, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx s hs ↦ ?_⟩
    have hpoly_val : ∀ x' : Euc n, ∀ s' : ℝ,
        taylorWithinEval (fun u ↦ g (u, x')) d univ 0 s' = x' i + s' ^ d * (V x' i) := by
      intro x' s'
      rw [taylor_within_apply]; simp only [iteratedDerivWithin_univ, sub_zero, smul_eq_mul]
      have hsplit : Finset.range (d + 1) = insert d (insert 0 (Finset.Ico 1 d)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp [show d ≠ 0 by omega]), Finset.sum_insert (by simp)]
      have hmid : ∑ k ∈ Finset.Ico 1 d,
          ((k ! : ℝ)⁻¹ * s' ^ k) * iteratedDeriv k (fun u ↦ g (u, x')) 0 = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [Finset.mem_Ico] at hk; dsimp only [g]
          rw [hphi.vanish hpᵢ_cd x' hk.1 hk.2, mul_zero]
      have h0 : ((0 ! : ℝ)⁻¹ * s' ^ 0) * iteratedDeriv 0 (fun u ↦ g (u, x')) 0 = x' i := by
        simp [g, pᵢ, hphi.init x']
      have hd_term : ((d ! : ℝ)⁻¹ * s' ^ d) * iteratedDeriv d (fun u ↦ g (u, x')) 0 =
          s' ^ d * (V x' i) := by
        have hp_fd : fderiv ℝ (⇑pᵢ) x' (V x') = V x' i := by rw [pᵢ.fderiv]; rfl
        dsimp only [g]; rw [hphi.leading hpᵢ_cd x', hp_fd]
        have hdf : (d ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
        field_simp [hdf]
      rw [hmid, h0, hd_term]; ring
    rcases eq_or_ne s 0 with rfl | hs0
    · simp [zero_pow (Nat.one_le_iff_ne_zero.mp hd), hphi.init]
    · have h0s : (0 : ℝ) ≠ s := hs0.symm
      have hg_x : ContDiff ℝ ∞ (fun u ↦ g (u, x)) :=
        hg_cd.comp (contDiff_id.prodMk contDiff_const)
      obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := d) h0s
        (hg_x.contDiffOn.of_le (by simp))
      have hpoly_uIcc : taylorWithinEval (fun u ↦ g (u, x)) d (uIcc 0 s) 0 s =
          taylorWithinEval (fun u ↦ g (u, x)) d univ 0 s := by
        simp only [taylor_within_apply, iteratedDerivWithin_univ]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h0s)
            (hg_x.contDiffAt.of_le (by simp)) left_mem_uIcc]
      rw [hpoly_uIcc, hpoly_val x s] at hlag
      have hξ_mem : ξ ∈ Icc (-1 : ℝ) 1 := by
        have hu' := uIoo_subset_uIcc_self hξ; rw [abs_le] at hs
        rcases le_total 0 s with h0 | h0
        · rw [uIcc_of_le h0] at hu'; exact ⟨by linarith [hu'.1], by linarith [hu'.2, hs.2]⟩
        · rw [uIcc_of_ge h0] at hu'; exact ⟨by linarith [hu'.1, hs.1], by linarith [hu'.2]⟩
      have hbound_ξ : |iteratedDeriv (d + 1) (fun u ↦ g (u, x)) ξ| ≤ Cᵢ :=
        (hM₀ (ξ, x) ⟨hξ_mem, hx⟩).trans (le_max_left _ _)
      have hlhs : (phi s x - (x + s ^ d • V x)) i = g (s, x) - (x i + s ^ d * V x i) := by
        simp [g, pᵢ]
      rw [hlhs, hlag, sub_zero, abs_div, abs_mul, abs_pow, Nat.abs_cast]
      have hfac_ge : (1 : ℝ) ≤ ((d + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos (d + 1)
      calc |iteratedDeriv (d + 1) (fun u ↦ g (u, x)) ξ| * |s| ^ (d + 1) / ((d + 1)! : ℝ)
          ≤ (Cᵢ * |s| ^ (d + 1)) / ((d + 1)! : ℝ) := by gcongr
        _ ≤ (Cᵢ * |s| ^ (d + 1)) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac_ge
        _ = Cᵢ * |s| ^ (d + 1) := div_one _
  choose Cᵢ hCᵢ_pos hCᵢ_le using hcoord
  let C : ℝ := 1 + ∑ i : Fin n, Cᵢ i
  refine ⟨C, by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (hCᵢ_pos i).le],
    fun x hx s hs ↦ ?_⟩
  have hnorm_le : ∀ v : Euc n, ‖v‖ ≤ ∑ i : Fin n, |v i| := fun v ↦ by
    have hv_eq : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; change v.ofLp j = (WithLp.ofLp (∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ))) j
      rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [PiLp.single_apply]
    conv_lhs => rw [hv_eq]
    exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by
      simp [norm_smul, Real.norm_eq_abs]))
  calc ‖phi s x - (x + s ^ d • V x)‖
      ≤ ∑ i : Fin n, |(phi s x - (x + s ^ d • V x)) i| := hnorm_le _
    _ ≤ ∑ i : Fin n, Cᵢ i * |s| ^ (d + 1) := Finset.sum_le_sum fun i _ ↦ hCᵢ_le i x hx s hs
    _ = (∑ i : Fin n, Cᵢ i) * |s| ^ (d + 1) := (Finset.sum_mul _ _ _).symm
    _ ≤ C * |s| ^ (d + 1) := by
        have hp : 0 ≤ |s| ^ (d + 1) := by positivity
        dsimp only [C]; nlinarith

private noncomputable def signedStep {n : ℕ} (d : ℕ) (phiPos phiNeg : ℝ → Euc n → Euc n)
    (t : ℝ) (x : Euc n) : Euc n :=
  if 0 ≤ t then phiPos (t ^ (1 / (d : ℝ))) x else phiNeg ((-t) ^ (1 / (d : ℝ))) x

private lemma continuous_signedStep {n : ℕ} {d : ℕ} (hd : 1 ≤ d)
    {phiPos phiNeg : ℝ → Euc n → Euc n} (hP_cont : Continuous (Function.uncurry phiPos))
    (hN_cont : Continuous (Function.uncurry phiNeg))
    (hP0 : ∀ x, phiPos 0 x = x) (hN0 : ∀ x, phiNeg 0 x = x) :
    Continuous (Function.uncurry (signedStep d phiPos phiNeg)) := by
  have hd_pos : 0 < (1 / (d : ℝ)) := by
    have hdp : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have h1 : Continuous (fun p : ℝ × Euc n ↦ phiPos ((max p.1 0) ^ (1 / (d : ℝ))) p.2) :=
    hP_cont.comp (((continuous_fst.max continuous_const).rpow_const
      fun _ ↦ Or.inr hd_pos.le).prodMk continuous_snd)
  have h2 : Continuous (fun p : ℝ × Euc n ↦ phiNeg ((max (-p.1) 0) ^ (1 / (d : ℝ))) p.2) :=
    hN_cont.comp (((continuous_fst.neg.max continuous_const).rpow_const
      fun _ ↦ Or.inr hd_pos.le).prodMk continuous_snd)
  have hif : Continuous (fun p : ℝ × Euc n ↦
      if 0 ≤ p.1 then phiPos ((max p.1 0) ^ (1 / (d : ℝ))) p.2
      else phiNeg ((max (-p.1) 0) ^ (1 / (d : ℝ))) p.2) := by
    refine Continuous.if_le h1 h2 continuous_const continuous_fst fun p hp ↦ ?_
    rw [show p.1 = 0 from hp.symm, neg_zero, max_self, Real.zero_rpow hd_pos.ne', hP0, hN0]
  refine hif.congr fun p ↦ ?_
  dsimp only [Function.uncurry, signedStep]
  split_ifs with hp
  · rw [max_eq_left hp]
  · rw [max_eq_left (by linarith [not_le.mp hp])]

private lemma exists_signedStep_remainder {n : ℕ} {d r : ℕ} (hd : 1 ≤ d) (hdr : d ≤ r)
    {V : Euc n → Euc n} {phiPos phiNeg : ℝ → Euc n → Euc n}
    (hphiP : HasFlowJet d V phiPos) (hphiN : HasFlowJet d (-V) phiNeg)
    (x₀ : Euc n) (R : ℝ) :
    ∃ C > 0, ∀ x ∈ closedBall x₀ R, ∀ t : ℝ, |t| ≤ 1 →
      ‖signedStep d phiPos phiNeg t x - (x + t • V x)‖ ≤ C * |t| ^ (1 + 1 / (r : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_uniform_flowJet_remainder hd hphiP x₀ R
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_uniform_flowJet_remainder hd hphiN x₀ R
  let C : ℝ := max C₁ C₂
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hd)
  have hdr_le : (1 : ℝ) + 1 / (r : ℝ) ≤ 1 + 1 / (d : ℝ) := by
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hdr' : (d : ℝ) ≤ r := by exact_mod_cast hdr
    gcongr
  have hstep_pos : ∀ {phi : ℝ → Euc n → Euc n} {W : Euc n → Euc n} {C' : ℝ},
      (∀ x ∈ closedBall x₀ R, ∀ s : ℝ, |s| ≤ 1 →
        ‖phi s x - (x + s ^ d • W x)‖ ≤ C' * |s| ^ (d + 1)) →
      C' ≤ C → ∀ x ∈ closedBall x₀ R, ∀ u : ℝ, 0 < u → u ≤ 1 →
        ‖phi (u ^ (1 / (d : ℝ))) x - (x + u • W x)‖ ≤ C * u ^ (1 + 1 / (r : ℝ)) := by
    intro phi W C' hC' hC'C x hx u hu hu1
    set s := u ^ (1 / (d : ℝ))
    have hs_nn : 0 ≤ s := Real.rpow_nonneg hu.le _
    have hs_le1 : |s| ≤ 1 := by
      rw [abs_of_nonneg hs_nn]; exact Real.rpow_le_one hu.le hu1 (by positivity)
    have hpow_d : s ^ d = u := by
      rw [← Real.rpow_natCast s d, ← Real.rpow_mul hu.le, one_div_mul_cancel hd_ne, Real.rpow_one]
    have hs_pow_d1 : |s| ^ (d + 1) = u ^ (1 + 1 / (d : ℝ)) := by
      rw [abs_of_nonneg hs_nn, ← Real.rpow_natCast s (d + 1), ← Real.rpow_mul hu.le]
      congr 1; push_cast; field_simp [hd_ne]
    have hrem := hC' x hx s hs_le1
    rw [hpow_d, hs_pow_d1] at hrem
    exact hrem.trans (mul_le_mul hC'C (Real.rpow_le_rpow_of_exponent_ge hu hu1 hdr_le)
      (by positivity) hC_pos.le)
  refine ⟨C, hC_pos, fun x hx t ht ↦ ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    have hr_pos : 0 < 1 + 1 / (r : ℝ) := by
      have hrr : (0 : ℝ) < r := by exact_mod_cast (hd.trans hdr)
      positivity
    simp only [signedStep, le_refl, ↓reduceIte, zero_smul, add_zero, abs_zero]
    rw [Real.zero_rpow (one_div_ne_zero hd_ne), hphiP.init, sub_self, norm_zero,
      Real.zero_rpow hr_pos.ne', mul_zero]
  · by_cases hnonneg : 0 ≤ t
    · simp only [signedStep, ite_eq_left hnonneg]
      have ht_pos : 0 < t := lt_of_le_of_ne hnonneg (Ne.symm ht0)
      rw [abs_of_pos ht_pos] at ht ⊢
      exact hstep_pos hC₁ (le_max_left _ _) x hx t ht_pos ht
    · simp only [signedStep, ite_eq_right hnonneg]
      have hnt_pos : 0 < -t := by linarith [not_le.mp hnonneg]
      rw [abs_of_neg (not_le.mp hnonneg)] at ht ⊢
      simpa only [Pi.neg_apply, smul_neg, neg_smul, neg_neg] using
        hstep_pos hC₂ (le_max_right _ _) x hx (-t) hnt_pos ht

private noncomputable def multiStep {m n : ℕ} (Y : Fin m → Euc n → Euc n) {K : ℝ≥0}
    (hK : ∀ j, LipschitzWith K (Y j)) :
    ∀ (k : ℕ), (Fin k → BracketWord m) → (Fin k → ℝ) → Euc n → Euc n
  | 0, _, _, x => x
  | k + 1, w, u, x =>
    let prev := multiStep Y hK k (fun i ↦ w i.castSucc) (fun i ↦ u i.castSucc) x
    let wk := w (Fin.last k)
    signedStep wk.length (wordFlow Y hK wk).1 (wordFlow Y hK wk).2 (u (Fin.last k)) prev

private lemma continuous_multiStep {m n : ℕ} {Y : Fin m → Euc n → Euc n} {K : ℝ≥0}
    (hY : ∀ j, ContDiff ℝ ∞ (Y j)) (hK : ∀ j, LipschitzWith K (Y j)) :
    ∀ (k : ℕ) (w : Fin k → BracketWord m),
      Continuous (fun p : (Fin k → ℝ) × Euc n ↦ multiStep Y hK k w p.1 p.2) := by
  intro k
  induction k with
  | zero => intro _; exact continuous_snd
  | succ k ih =>
    intro w
    obtain ⟨hwP, hwN, _, _⟩ := hasFlowJet_wordFlow hY hK (w (Fin.last k))
    have hsc := continuous_signedStep (w (Fin.last k)).length_pos
      hwP.smooth.continuous hwN.smooth.continuous hwP.init hwN.init
    have hprev : Continuous (fun p : (Fin (k + 1) → ℝ) × Euc n ↦
        multiStep Y hK k (fun i ↦ w i.castSucc) (fun i ↦ p.1 i.castSucc) p.2) :=
      (ih (fun i ↦ w i.castSucc)).comp
        ((continuous_pi fun i ↦ (continuous_apply i.castSucc).comp continuous_fst).prodMk
          continuous_snd)
    exact hsc.comp (((continuous_apply (Fin.last k)).comp continuous_fst).prodMk hprev)

private lemma exists_multiStep_approx_and_subunit {m n r : ℕ} (hr : 1 ≤ r)
    {X Y : Fin m → Euc n → Euc n} {U : Set (Euc n)} {K : ℝ≥0} {M : ℝ}
    (hM : 0 < M) (hY : ∀ j, ContDiff ℝ ∞ (Y j)) (hK : ∀ j, LipschitzWith K (Y j))
    (hY_bound : ∀ j z, ‖Y j z‖ ≤ M) (hXY : ∀ j, EqOn (Y j) (X j) U)
    (x₀ : Euc n) {R R_U : ℝ} (hRU : R < R_U) (hballU : ball x₀ R_U ⊆ U) :
    ∀ (k : ℕ) (w : Fin k → BracketWord m), (∀ i, (w i).length ≤ r) →
      ∃ (C ρ₀ S_steps : ℝ), 0 < C ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ 0 ≤ S_steps ∧
        ∀ x ∈ closedBall x₀ R, ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → ∀ u : Fin k → ℝ, (∀ i, |u i| ≤ ρ) →
          ‖multiStep Y hK k w u x - (x + ∑ i : Fin k, u i • (w i).eval Y x)‖ ≤
            C * ρ ^ (1 + 1 / (r : ℝ)) ∧
          ∃ (δ : ℝ) (γ : ℝ → Euc n), 0 ≤ δ ∧ δ ≤ S_steps * ρ ^ (1 / (r : ℝ)) ∧
            IsSubunitCurve X U δ γ ∧ γ 0 = x ∧ γ δ = multiStep Y hK k w u x := by
  intro k
  induction k with
  | zero =>
    intro w _
    refine ⟨1, 1, 0, zero_lt_one, zero_lt_one, le_rfl, le_rfl, fun x hx ρ hρ _ u _ ↦ ⟨?_, ?_⟩⟩
    · simp only [multiStep, Finset.univ_eq_empty, Finset.sum_empty, add_zero, sub_self, norm_zero,
        one_mul]; positivity
    · exact ⟨0, fun _ ↦ x, le_rfl, by simp,
        isSubunitCurve_const X (hballU (closedBall_subset_ball hRU hx)), rfl, rfl⟩
  | succ k ih =>
    intro w hw_len
    let w' : Fin k → BracketWord m := fun i ↦ w i.castSucc
    let wk : BracketWord m := w (Fin.last k)
    obtain ⟨C₀, ρ₀', S₀, hC₀, hρ₀', hρ₀'_le1, hS₀_nn, hprev⟩ := ih w' (fun i ↦ hw_len i.castSucc)
    obtain ⟨L_wk, hL_wk⟩ := (wk.eval_contDiff hY).contDiffOn.exists_lipschitzOnWith (by simp)
      (convex_closedBall x₀ (R + 2)) (isCompact_closedBall x₀ (R + 2))
    obtain ⟨hwP, hwN, _, _⟩ := hasFlowJet_wordFlow hY hK wk
    obtain ⟨C_step, hC_step, hstep_rem⟩ :=
      exists_signedStep_remainder wk.length_pos (hw_len (Fin.last k)) hwP hwN x₀ (R + 2)
    obtain ⟨B_raw, hB_raw⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
      (continuous_finsetSum Finset.univ fun i : Fin k ↦
        fun _ ↦ ((w' i).eval_contDiff hY).continuous.norm).continuousOn
    set B_prev : ℝ := max B_raw 0
    have hB_prev_nn : 0 ≤ B_prev := le_max_right _ _
    have hB_prev : ∀ x ∈ closedBall x₀ R, ∑ i : Fin k, ‖(w' i).eval Y x‖ ≤ B_prev := fun x hx ↦ by
      have h1 := hB_raw x hx
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    set gap : ℝ := min 1 ((R_U - R) / 4)
    have hgap_pos : 0 < gap := lt_min zero_lt_one (by linarith)
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
    have hwk_pos : (0 : ℝ) < wk.length := by exact_mod_cast wk.length_pos
    set ρ₁ : ℝ := min ρ₀' (gap / (B_prev + C₀ + 1))
    set ρ₂ : ℝ := (gap / ((wordSteps wk : ℝ) * M + 1)) ^ (wk.length : ℝ)
    set ρ₀ : ℝ := min ρ₁ ρ₂
    have hρ₀_pos : 0 < ρ₀ := lt_min (lt_min hρ₀' (by positivity))
      (Real.rpow_pos_of_pos (by positivity) _)
    have hρ₀_le1 : ρ₀ ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans hρ₀'_le1)
    set C_new : ℝ := C₀ + C_step + (L_wk : ℝ) * (B_prev + C₀) + 1
    set S_new : ℝ := S₀ + (wordSteps wk : ℝ)
    refine ⟨C_new, ρ₀, S_new, by positivity, hρ₀_pos, hρ₀_le1,
      add_nonneg hS₀_nn (Nat.cast_nonneg _), fun x hx ρ hρ_nn hρ_le u hu ↦ ?_⟩
    have hρ_le1 : ρ ≤ 1 := hρ_le.trans hρ₀_le1
    obtain ⟨hprev_approx, δ₁, γ₁, hδ₁_nn, hδ₁_le, hγ₁_sub, hγ₁0, hγ₁e⟩ :=
      hprev x hx ρ hρ_nn (hρ_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
        (fun i ↦ u i.castSucc) (fun i ↦ hu i.castSucc)
    set p_pt : Euc n := multiStep Y hK k w' (fun i ↦ u i.castSucc) x
    have hp_sub_x : ‖p_pt - x‖ ≤ (B_prev + C₀) * ρ := by
      have hlin : ‖∑ i : Fin k, u i.castSucc • (w' i).eval Y x‖ ≤ B_prev * ρ := by
        calc ‖∑ i : Fin k, u i.castSucc • (w' i).eval Y x‖
            ≤ ∑ i : Fin k, |u i.castSucc| * ‖(w' i).eval Y x‖ :=
              (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by
                rw [norm_smul, Real.norm_eq_abs]))
          _ ≤ ∑ i : Fin k, ρ * ‖(w' i).eval Y x‖ :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hu i.castSucc) (norm_nonneg _)
          _ = ρ * ∑ i : Fin k, ‖(w' i).eval Y x‖ := (Finset.mul_sum _ _ _).symm
          _ ≤ ρ * B_prev := mul_le_mul_of_nonneg_left (hB_prev x hx) hρ_nn
          _ = B_prev * ρ := mul_comm _ _
      have hpow_le : ρ ^ (1 + 1 / (r : ℝ)) ≤ ρ := by
        by_cases hρ0 : ρ = 0
        · subst hρ0; rw [Real.zero_rpow (by positivity)]
        · exact (Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hρ_nn (Ne.symm hρ0)) hρ_le1
            (le_add_of_nonneg_right (by positivity))).trans_eq (Real.rpow_one ρ)
      have htri : ‖p_pt - x‖ ≤ ‖p_pt - (x + ∑ i : Fin k, u i.castSucc • (w' i).eval Y x)‖ +
          ‖∑ i : Fin k, u i.castSucc • (w' i).eval Y x‖ := by
        have h1 := norm_add_le (p_pt - (x + ∑ i : Fin k, u i.castSucc • (w' i).eval Y x))
          (∑ i : Fin k, u i.castSucc • (w' i).eval Y x)
        have h2 : (p_pt - (x + ∑ i : Fin k, u i.castSucc • (w' i).eval Y x)) +
            (∑ i : Fin k, u i.castSucc • (w' i).eval Y x) = p_pt - x := by abel
        rwa [h2] at h1
      calc ‖p_pt - x‖ ≤ C₀ * ρ ^ (1 + 1 / (r : ℝ)) + B_prev * ρ :=
            htri.trans (add_le_add hprev_approx hlin)
        _ ≤ C₀ * ρ + B_prev * ρ := by gcongr
        _ = (B_prev + C₀) * ρ := by ring
    have hp_gap : ‖p_pt - x‖ ≤ gap := by
      have hρ_gap := hρ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
      calc ‖p_pt - x‖ ≤ (B_prev + C₀) * ρ := hp_sub_x
        _ ≤ (B_prev + C₀) * (gap / (B_prev + C₀ + 1)) :=
            mul_le_mul_of_nonneg_left hρ_gap (by positivity)
        _ ≤ (B_prev + C₀ + 1) * (gap / (B_prev + C₀ + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = gap := mul_div_cancel₀ _ (by positivity)
    have hp_in_R2 : p_pt ∈ closedBall x₀ (R + 2) := by
      rw [mem_closedBall, dist_eq_norm] at hx ⊢
      have htri := norm_sub_le_norm_sub_add_norm_sub p_pt x x₀
      have hg1 : gap ≤ 1 := min_le_left _ _
      linarith
    set t := u (Fin.last k)
    have ht_le_ρ : |t| ≤ ρ := hu (Fin.last k)
    have hstep_t := hstep_rem p_pt hp_in_R2 t (ht_le_ρ.trans hρ_le1)
    have hV_diff : ‖wk.eval Y p_pt - wk.eval Y x‖ ≤ (L_wk : ℝ) * (B_prev + C₀) * ρ := by
      have hlip := hL_wk.dist_le_mul p_pt hp_in_R2 x (closedBall_subset_closedBall (by linarith) hx)
      rw [dist_eq_norm, dist_eq_norm] at hlip
      calc ‖wk.eval Y p_pt - wk.eval Y x‖ ≤ (L_wk : ℝ) * ‖p_pt - x‖ := hlip
        _ ≤ (L_wk : ℝ) * ((B_prev + C₀) * ρ) :=
            mul_le_mul_of_nonneg_left hp_sub_x (NNReal.coe_nonneg _)
        _ = (L_wk : ℝ) * (B_prev + C₀) * ρ := by ring
    refine ⟨?_, ?_⟩
    · have hdecomp : multiStep Y hK (k + 1) w u x - (x + ∑ i : Fin (k + 1), u i • (w i).eval Y x) =
          (signedStep wk.length (wordFlow Y hK wk).1 (wordFlow Y hK wk).2 t p_pt -
            (p_pt + t • wk.eval Y p_pt)) +
          (p_pt - (x + ∑ i : Fin k, u i.castSucc • (w' i).eval Y x)) +
          t • (wk.eval Y p_pt - wk.eval Y x) := by
        rw [Fin.sum_univ_castSucc]; dsimp only [multiStep, p_pt, t, wk, w']; rw [smul_sub]; abel
      rw [hdecomp]
      have h1 : |t| ^ (1 + 1 / (r : ℝ)) ≤ ρ ^ (1 + 1 / (r : ℝ)) :=
        Real.rpow_le_rpow (abs_nonneg t) ht_le_ρ (by positivity)
      have h2 : |t| * ρ ≤ ρ ^ (1 + 1 / (r : ℝ)) := by
        have hsq : |t| * ρ ≤ ρ * ρ := mul_le_mul_of_nonneg_right ht_le_ρ hρ_nn
        have hr_le2 : 1 + 1 / (r : ℝ) ≤ 2 := by
          have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
          linarith [div_le_one_of_le₀ hr1 hr_pos.le]
        by_cases hρ0 : ρ = 0
        · subst hρ0; rw [Real.zero_rpow (by positivity)]; nlinarith [abs_nonneg t]
        · calc |t| * ρ ≤ ρ * ρ := hsq
            _ = ρ ^ (2 : ℝ) := by norm_num [sq]
            _ ≤ ρ ^ (1 + 1 / (r : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hρ_nn (Ne.symm hρ0)) hρ_le1 hr_le2
      have h3 : ‖t • (wk.eval Y p_pt - wk.eval Y x)‖ ≤
          ((L_wk : ℝ) * (B_prev + C₀)) * ρ ^ (1 + 1 / (r : ℝ)) := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |t| * ‖wk.eval Y p_pt - wk.eval Y x‖
            ≤ |t| * ((L_wk : ℝ) * (B_prev + C₀) * ρ) :=
              mul_le_mul_of_nonneg_left hV_diff (abs_nonneg t)
          _ = ((L_wk : ℝ) * (B_prev + C₀)) * (|t| * ρ) := by ring
          _ ≤ ((L_wk : ℝ) * (B_prev + C₀)) * ρ ^ (1 + 1 / (r : ℝ)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
      refine ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
      calc ‖signedStep wk.length (wordFlow Y hK wk).1 (wordFlow Y hK wk).2 t p_pt -
              (p_pt + t • wk.eval Y p_pt)‖ +
            ‖p_pt - (x + ∑ i : Fin k, u i.castSucc • (w' i).eval Y x)‖ +
            ‖t • (wk.eval Y p_pt - wk.eval Y x)‖
          ≤ C_step * |t| ^ (1 + 1 / (r : ℝ)) + C₀ * ρ ^ (1 + 1 / (r : ℝ)) +
              ((L_wk : ℝ) * (B_prev + C₀)) * ρ ^ (1 + 1 / (r : ℝ)) :=
            add_le_add (add_le_add hstep_t hprev_approx) h3
        _ ≤ C_step * ρ ^ (1 + 1 / (r : ℝ)) + C₀ * ρ ^ (1 + 1 / (r : ℝ)) +
              ((L_wk : ℝ) * (B_prev + C₀)) * ρ ^ (1 + 1 / (r : ℝ)) := by gcongr
        _ ≤ C_new * ρ ^ (1 + 1 / (r : ℝ)) := by
            have hp : 0 ≤ ρ ^ (1 + 1 / (r : ℝ)) := by positivity
            dsimp only [C_new]; nlinarith
    · set s_step : ℝ := |t| ^ (1 / (wk.length : ℝ))
      have hs_step_nn : 0 ≤ s_step := Real.rpow_nonneg (abs_nonneg t) _
      have hs_step_le_ρ : s_step ≤ ρ ^ (1 / (r : ℝ)) := by
        have ht_rpow := Real.rpow_le_rpow (abs_nonneg t) ht_le_ρ (show 0 ≤ 1 / (wk.length : ℝ) by
          positivity)
        by_cases hρ0 : ρ = 0
        · subst hρ0
          rw [Real.zero_rpow (one_div_ne_zero hr_pos.ne')]
          rwa [Real.zero_rpow (one_div_ne_zero hwk_pos.ne')] at ht_rpow
        · have hdiv_ge : 1 / (r : ℝ) ≤ 1 / (wk.length : ℝ) :=
            one_div_le_one_div_of_le hwk_pos (by exact_mod_cast hw_len (Fin.last k))
          exact ht_rpow.trans (Real.rpow_le_rpow_of_exponent_ge
            (lt_of_le_of_ne hρ_nn (Ne.symm hρ0)) hρ_le1 hdiv_ge)
      have hs_stay : ∀ y, ‖y - p_pt‖ ≤ (wordSteps wk : ℝ) * M * |s_step| → y ∈ U := fun y hy ↦ by
        apply hballU; rw [mem_ball, dist_eq_norm]
        have hs_gap : s_step ≤ gap / ((wordSteps wk : ℝ) * M + 1) := by
          calc s_step ≤ ρ ^ (1 / (wk.length : ℝ)) :=
                Real.rpow_le_rpow (abs_nonneg t) ht_le_ρ (by positivity)
            _ ≤ ρ₂ ^ (1 / (wk.length : ℝ)) :=
                Real.rpow_le_rpow hρ_nn (hρ_le.trans (min_le_right _ _)) (by positivity)
            _ = gap / ((wordSteps wk : ℝ) * M + 1) := by
                dsimp only [ρ₂]
                rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hwk_pos.ne', Real.rpow_one]
        have hy_gap : ‖y - p_pt‖ ≤ gap := by
          rw [abs_of_nonneg hs_step_nn] at hy
          calc ‖y - p_pt‖ ≤ (wordSteps wk : ℝ) * M * s_step := hy
            _ ≤ ((wordSteps wk : ℝ) * M) * (gap / ((wordSteps wk : ℝ) * M + 1)) :=
                mul_le_mul_of_nonneg_left hs_gap (by positivity)
            _ ≤ ((wordSteps wk : ℝ) * M + 1) * (gap / ((wordSteps wk : ℝ) * M + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = gap := mul_div_cancel₀ _ (by positivity)
        have htri1 := norm_sub_le_norm_sub_add_norm_sub y p_pt x
        have htri2 := norm_sub_le_norm_sub_add_norm_sub y x x₀
        rw [mem_closedBall, dist_eq_norm] at hx
        have hgap_RU : gap ≤ (R_U - R) / 4 := min_le_right _ _
        linarith
      have hreach := isSubunitReachable_wordFlow hM.le hK hY_bound hXY wk s_step p_pt hs_stay
      rw [abs_of_nonneg hs_step_nn] at hreach
      have hstep_sub : ∃ γ₂ : ℝ → Euc n, IsSubunitCurve X U ((wordSteps wk : ℝ) * s_step) γ₂ ∧
          γ₂ 0 = p_pt ∧ γ₂ ((wordSteps wk : ℝ) * s_step) =
            signedStep wk.length (wordFlow Y hK wk).1 (wordFlow Y hK wk).2 t p_pt := by
        by_cases ht_nn : 0 ≤ t
        · obtain ⟨_, γ₂, hγ₂, hγ₂0, hγ₂e⟩ := hreach.1
          exact ⟨γ₂, hγ₂, hγ₂0, hγ₂e.trans (by simp [signedStep, ite_eq_left ht_nn, s_step,
            abs_of_nonneg ht_nn])⟩
        · obtain ⟨_, γ₂, hγ₂, hγ₂0, hγ₂e⟩ := hreach.2
          exact ⟨γ₂, hγ₂, hγ₂0, hγ₂e.trans (by simp [signedStep, ite_eq_right ht_nn, s_step,
            abs_of_neg (not_le.mp ht_nn)])⟩
      obtain ⟨γ₂, hγ₂_sub, hγ₂0, hγ₂e⟩ := hstep_sub
      obtain ⟨γ, hγ_sub, hγ0, hγe⟩ := hγ₁_sub.concat hγ₂_sub (hγ₁e.trans hγ₂0.symm)
      refine ⟨δ₁ + (wordSteps wk : ℝ) * s_step, γ, by positivity, ?_, hγ_sub,
        hγ0.trans hγ₁0, by dsimp only [multiStep, wk, w', t, p_pt]; rw [hγe, hγ₂e]⟩
      calc δ₁ + (wordSteps wk : ℝ) * s_step
          ≤ S₀ * ρ ^ (1 / (r : ℝ)) + (wordSteps wk : ℝ) * ρ ^ (1 / (r : ℝ)) :=
            add_le_add hδ₁_le (mul_le_mul_of_nonneg_left hs_step_le_ρ (Nat.cast_nonneg _))
        _ = S_new * ρ ^ (1 / (r : ℝ)) := by dsimp only [S_new]; ring

private lemma exists_preimage_of_approx_linearEquiv {n : ℕ} {F : Euc n → Euc n}
    (L : Euc n ≃L[ℝ] Euc n) {x y : Euc n} {ρ δ : ℝ} (hρ : 0 < ρ)
    (hF_cont : ContinuousOn F (closedBall 0 ρ))
    (happrox : ∀ u ∈ closedBall (0 : Euc n) ρ, ‖F u - (x + L u)‖ ≤ δ)
    (hy : ‖y - x‖ ≤ δ) (hrho_bound : ‖(L.symm : Euc n →L[ℝ] Euc n)‖ * (2 * δ) ≤ ρ) :
    ∃ u ∈ closedBall (0 : Euc n) ρ, F u = y := by
  let G : Euc n → Euc n := fun u ↦ L.symm (y - x - (F u - (x + L u)))
  have hG_cont : ContinuousOn G (closedBall 0 ρ) :=
    L.symm.continuous.comp_continuousOn
      (continuousOn_const.sub (hF_cont.sub (continuousOn_const.add L.continuous.continuousOn)))
  have hG_maps : MapsTo G (closedBall 0 ρ) (closedBall 0 ρ) := fun u hu ↦ by
    rw [mem_closedBall_zero_iff]
    calc ‖G u‖ ≤ ‖(L.symm : Euc n →L[ℝ] Euc n)‖ * ‖(y - x) - (F u - (x + L u))‖ :=
          (L.symm : Euc n →L[ℝ] Euc n).le_opNorm _
      _ ≤ ‖(L.symm : Euc n →L[ℝ] Euc n)‖ * (‖y - x‖ + ‖F u - (x + L u)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ ‖(L.symm : Euc n →L[ℝ] Euc n)‖ * (δ + δ) :=
          mul_le_mul_of_nonneg_left (add_le_add hy (happrox u hu)) (norm_nonneg _)
      _ = ‖(L.symm : Euc n →L[ℝ] Euc n)‖ * (2 * δ) := by ring
      _ ≤ ρ := hrho_bound
  let G_map : C(closedBall (0 : Euc n) ρ, closedBall (0 : Euc n) ρ) :=
    ⟨hG_maps.restrict G _ _, hG_cont.mapsToRestrict hG_maps⟩
  obtain ⟨⟨u, hu⟩, hfix⟩ := TauCeti.schauderFixedPoint_compactConvex
    (isCompact_closedBall (0 : Euc n) ρ) (convex_closedBall 0 ρ)
    (nonempty_closedBall.mpr hρ.le) G_map
  have hGu : G u = u := congrArg Subtype.val hfix
  have hLu := congrArg L hGu
  simp only [G, ContinuousLinearEquiv.apply_symm_apply] at hLu
  refine ⟨u, hu, ?_⟩
  have h1 : F u - (x + L u) = y - x - L u := by
    calc F u - (x + L u) = (y - x) - (y - x - (F u - (x + L u))) := by abel
      _ = y - x - L u := by rw [hLu]
  calc F u = (x + L u) + (F u - (x + L u)) := by abel
    _ = (x + L u) + (y - x - L u) := by rw [h1]
    _ = y := by abel

private lemma exists_local_ccEDist_le_rpow {m n r : ℕ}
    {X : Fin m → Euc n → Euc n} {U : Set (Euc n)} (hU : IsOpen U)
    (hH : SatisfiesHormanderStep X U r) {x₀ : Euc n} (hx₀ : x₀ ∈ U) :
    ∃ (δ₀ C₀ : ℝ), 0 < δ₀ ∧ 0 < C₀ ∧ ball x₀ δ₀ ⊆ U ∧
      ∀ x ∈ ball x₀ δ₀, ∀ y ∈ ball x₀ δ₀,
        ccEDist X U x y ≤ ENNReal.ofReal (C₀ * ‖x - y‖ ^ (1 / (r : ℝ))) := by
  by_cases hn0 : n = 0
  · subst hn0
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    refine ⟨δ₀, 1, hδ₀, zero_lt_one, hball, fun x hx y _ ↦ ?_⟩
    have hxy : x = y := Subsingleton.elim x y
    subst hxy; rw [ccEDist_self X (hball hx)]; exact zero_le
  obtain ⟨hr, hX_cd, hspan⟩ := hH
  let S₀ : Set (Euc n) := {v | ∃ w : BracketWord m, w.length ≤ r ∧ v = w.eval X x₀}
  obtain ⟨b_set, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ S₀
  rw [hspan x₀ hx₀] at hb_span
  let B₀ : Module.Basis b_set ℝ (Euc n) :=
    Module.Basis.mk hb_li (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using
      hb_span.ge)
  have hfin_b : Finite b_set := Module.Finite.finite_basis B₀
  let : Fintype b_set := Fintype.ofFinite b_set
  have hcard : Fintype.card b_set = n := by
    have h1 := Module.finrank_eq_card_basis B₀; rw [finrank_euclideanSpace_fin] at h1; exact h1.symm
  let e_idx : Fin n ≃ b_set := (finCongr hcard).symm.trans (Fintype.equivFin b_set).symm
  let B : Module.Basis (Fin n) ℝ (Euc n) := B₀.reindex e_idx.symm
  have hB_mem : ∀ i : Fin n, ∃ w : BracketWord m, w.length ≤ r ∧ w.eval X x₀ = B i := fun i ↦ by
    have hm : B i ∈ S₀ := by
      rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.mk_apply]
      exact hb_sub (e_idx i).2
    rcases hm with ⟨w, hw_len, hw_eq⟩; exact ⟨w, hw_len, hw_eq.symm⟩
  choose w hw_len hw_eval using hB_mem
  obtain ⟨R₀, hR₀, hR₀_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  set R_cut : ℝ := R₀ / 2
  have hR_cut : 0 < R_cut := half_pos hR₀
  have hK_cut_sub : closedBall x₀ R_cut ⊆ U :=
    (closedBall_subset_ball (half_lt_self hR₀)).trans hR₀_sub
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cpt, hχ_tsupp⟩ :=
    (isCompact_closedBall x₀ R_cut).exists_contDiff_cutoff hU hK_cut_sub
  let Y : Fin m → Euc n → Euc n := fun j z ↦ χ z • X j z
  have hY_cd : ∀ j, ContDiff ℝ ∞ (Y j) := fun j ↦
    (hX_cd j).contDiff_smul_of_tsupport_subset hU hχ_cd.contDiffOn hχ_tsupp
  have hY_cpt : ∀ j, HasCompactSupport (Y j) := fun j ↦ hχ_cpt.smul_right
  have hXY_ball : ∀ j, EqOn (Y j) (X j) (ball x₀ R_cut) := fun j z hz ↦ by
    have hz1 : χ z = 1 := interior_subset (hχ_one (ball_subset_closedBall hz))
    simp [Y, hz1]
  choose K_j hK_j using fun j ↦ (hY_cd j).lipschitzWith_of_hasCompactSupport (hY_cpt j) (by simp)
  let K : ℝ≥0 := Finset.univ.sup K_j
  have hK : ∀ j, LipschitzWith K (Y j) := fun j ↦
    (hK_j j).weaken (Finset.le_sup (Finset.mem_univ j))
  choose M_j hM_j using fun j ↦ (hY_cpt j).exists_bound_of_continuous (hY_cd j).continuous
  let M : ℝ := 1 + ∑ j : Fin m, max (M_j j) 0
  have hM_pos : 0 < M := by
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ le_max_right (M_j j) 0]
  have hY_bound : ∀ j z, ‖Y j z‖ ≤ M := fun j z ↦ by
    have h1 : ‖Y j z‖ ≤ max (M_j j) 0 := (hM_j j z).trans (le_max_left _ _)
    have h2 : max (M_j j) 0 ≤ ∑ i : Fin m, max (M_j i) 0 :=
      Finset.single_le_sum (fun i _ ↦ le_max_right (M_j i) 0) (Finset.mem_univ j)
    dsimp only [M]; linarith
  have hw_eval_Y_eq_X : ∀ (bw : BracketWord m), EqOn (bw.eval Y) (bw.eval X) (ball x₀ R_cut) := by
    intro bw
    induction bw with
    | gen j => exact hXY_ball j
    | bracket a b iha ihb =>
      intro z hz
      have ha_ev : a.eval Y =ᶠ[𝓝 z] a.eval X :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) iha
      have hb_ev : b.eval Y =ᶠ[𝓝 z] b.eval X :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) ihb
      simp only [BracketWord.eval_bracket, vecFieldBracket_apply, ha_ev.fderiv_eq,
        hb_ev.fderiv_eq, iha hz, ihb hz]
  have hw_eval_Y_x₀ : ∀ i : Fin n, (w i).eval Y x₀ = B i := fun i ↦
    (hw_eval_Y_eq_X (w i) (mem_ball_self hR_cut)).trans (hw_eval i)
  set R₁ : ℝ := R_cut / 2
  have hR₁_lt : R₁ < R_cut := half_lt_self hR_cut
  obtain ⟨C_ms, ρ₀, S_steps, hC_ms, hρ₀_pos, _, hS_nn, hms⟩ :=
    exists_multiStep_approx_and_subunit hr hM_pos hY_cd hK hY_bound hXY_ball
      x₀ hR₁_lt subset_rfl n w hw_len
  let L₀ : Euc n ≃L[ℝ] Euc n :=
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.equiv B
      (Equiv.refl (Fin n))).toContinuousLinearEquiv
  have hL₀_apply : ∀ u : Euc n, L₀ u = ∑ i : Fin n, u i • B i := fun u ↦ by
    change ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.equiv B (Equiv.refl (Fin n))) u = _
    have hu : u = ∑ i : Fin n, u i • (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i := by
      ext j
      change u.ofLp j =
        (WithLp.ofLp (∑ i : Fin n, u i • (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i)) j
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]
    conv_lhs => rw [hu, map_sum]
    simp only [map_smul, Module.Basis.equiv_apply, Equiv.refl_apply]
  set N_inv : ℝ := max ‖(L₀.symm : Euc n →L[ℝ] Euc n)‖ 1
  have hN_inv_pos : 0 < N_inv := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcont_diff_B : Continuous (fun x : Euc n ↦ ∑ i : Fin n, ‖(w i).eval Y x - B i‖) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (((w i).eval_contDiff hY_cd).continuous.sub continuous_const).norm
  have hcont_at0 : (∑ i : Fin n, ‖(w i).eval Y x₀ - B i‖) = 0 := by simp [hw_eval_Y_x₀]
  obtain ⟨r_x, hr_x_pos, hr_x_bound⟩ :=
    Metric.continuousAt_iff.mp (hcont_diff_B.continuousAt (x := x₀)) (1 / (8 * N_inv))
      (by positivity)
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  set ρ_small : ℝ := ((8 * N_inv * C_ms)⁻¹) ^ (r : ℝ)
  set ρ_max : ℝ := min ρ₀ ρ_small
  have hρ_max_pos : 0 < ρ_max := lt_min hρ₀_pos (Real.rpow_pos_of_pos (by positivity) _)
  set δ_rad : ℝ := min (min R₁ r_x) (ρ_max / (8 * N_inv))
  have hδ_rad_pos : 0 < δ_rad := lt_min (lt_min (half_pos hR_cut) hr_x_pos) (by positivity)
  have hδ_rad_U : ball x₀ δ_rad ⊆ U :=
    (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans
      ((ball_subset_ball hR₁_lt.le).trans (ball_subset_closedBall.trans hK_cut_sub))
  set C₀ : ℝ := (S_steps + 1) * (4 * N_inv) ^ (1 / (r : ℝ))
  refine ⟨δ_rad, C₀, hδ_rad_pos, mul_pos (by linarith) (Real.rpow_pos_of_pos (by positivity) _),
    hδ_rad_U, fun x hx y hy ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; rw [ccEDist_self X (hδ_rad_U hx)]; exact zero_le
  · have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hxy_symm : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
    set ρ : ℝ := 4 * N_inv * ‖y - x‖
    have hρ_pos : 0 < ρ := by dsimp only [ρ]; rw [hxy_symm]; positivity
    have hρ_le_max : ρ ≤ ρ_max := by
      have hdist : ‖y - x‖ < 2 * δ_rad := by
        have h1 : ‖y - x₀‖ < δ_rad := by simpa [dist_eq_norm] using hy
        have h2 : ‖x - x₀‖ < δ_rad := by simpa [dist_eq_norm] using hx
        have htri := norm_sub_le_norm_sub_add_norm_sub y x₀ x
        rw [norm_sub_rev x₀ x] at htri; linarith
      have hδ_le : δ_rad ≤ ρ_max / (8 * N_inv) := min_le_right _ _
      calc ρ = 4 * N_inv * ‖y - x‖ := rfl
        _ ≤ 4 * N_inv * (2 * (ρ_max / (8 * N_inv))) := by nlinarith [hN_inv_pos]
        _ = ρ_max := by field_simp [hN_inv_pos.ne']; ring
    have hρ_le_ρ₀ : ρ ≤ ρ₀ := hρ_le_max.trans (min_le_left _ _)
    have hx_R₁ : x ∈ closedBall x₀ R₁ :=
      ball_subset_closedBall (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx)
    have hB_var : ∑ i : Fin n, ‖(w i).eval Y x - B i‖ < 1 / (8 * N_inv) := by
      have h1 := hr_x_bound (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx)
      rwa [hcont_at0, Real.dist_eq, sub_zero,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at h1
    let F : Euc n → Euc n := fun u ↦ multiStep Y hK n w (fun i ↦ u i) x
    have hF_cont : Continuous F :=
      (continuous_multiStep hY_cd hK n w).comp
        ((continuous_pi fun i ↦ (EuclideanSpace.proj i).continuous).prodMk continuous_const)
    set δ_err : ℝ := ρ / (4 * N_inv)
    have hy_le_δ : ‖y - x‖ ≤ δ_err := by
      dsimp only [δ_err, ρ]; field_simp [hN_inv_pos.ne']; linarith
    have hF_approx : ∀ u ∈ closedBall (0 : Euc n) ρ, ‖F u - (x + L₀ u)‖ ≤ δ_err := by
      intro u hu; rw [mem_closedBall_zero_iff] at hu
      have hu_coord : ∀ i : Fin n, |u i| ≤ ρ := fun i ↦ (PiLp.norm_apply_le u i).trans hu
      have hms_u := (hms x hx_R₁ ρ hρ_pos.le hρ_le_ρ₀ (fun i ↦ u i) hu_coord).1
      have hlin_diff : ‖∑ i : Fin n, u i • (w i).eval Y x - L₀ u‖ ≤ ρ / (8 * N_inv) := by
        rw [hL₀_apply, ← Finset.sum_sub_distrib]
        calc ‖∑ i : Fin n, (u i • (w i).eval Y x - u i • B i)‖
            ≤ ∑ i : Fin n, ‖u i • ((w i).eval Y x - B i)‖ := by
              simp_rw [← smul_sub]; exact norm_sum_le _ _
          _ = ∑ i : Fin n, |u i| * ‖(w i).eval Y x - B i‖ :=
              Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ∑ i : Fin n, ρ * ‖(w i).eval Y x - B i‖ :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hu_coord i) (norm_nonneg _)
          _ = ρ * ∑ i : Fin n, ‖(w i).eval Y x - B i‖ := (Finset.mul_sum _ _ _).symm
          _ ≤ ρ * (1 / (8 * N_inv)) := mul_le_mul_of_nonneg_left hB_var.le hρ_pos.le
          _ = ρ / (8 * N_inv) := by ring
      have hC_ms_term : C_ms * ρ ^ (1 + 1 / (r : ℝ)) ≤ ρ / (8 * N_inv) := by
        have h1r : ρ ^ (1 / (r : ℝ)) ≤ (8 * N_inv * C_ms)⁻¹ := by
          calc ρ ^ (1 / (r : ℝ)) ≤ ρ_small ^ (1 / (r : ℝ)) :=
                Real.rpow_le_rpow hρ_pos.le (hρ_le_max.trans (min_le_right _ _)) (by positivity)
            _ = (8 * N_inv * C_ms)⁻¹ := by
                dsimp only [ρ_small]
                rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hr_pos.ne', Real.rpow_one]
        calc C_ms * ρ ^ (1 + 1 / (r : ℝ))
            = ρ * (C_ms * ρ ^ (1 / (r : ℝ))) := by rw [Real.rpow_add hρ_pos, Real.rpow_one]; ring
          _ ≤ ρ * (C_ms * (8 * N_inv * C_ms)⁻¹) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1r hC_ms.le) hρ_pos.le
          _ = ρ / (8 * N_inv) := by field_simp [hC_ms.ne', hN_inv_pos.ne']
      have htri : ‖F u - (x + L₀ u)‖ ≤
          ‖F u - (x + ∑ i : Fin n, u i • (w i).eval Y x)‖ +
            ‖∑ i : Fin n, u i • (w i).eval Y x - L₀ u‖ := by
        have h := norm_add_le (F u - (x + ∑ i : Fin n, u i • (w i).eval Y x))
          (∑ i : Fin n, u i • (w i).eval Y x - L₀ u)
        have heq : (F u - (x + ∑ i : Fin n, u i • (w i).eval Y x)) +
            (∑ i : Fin n, u i • (w i).eval Y x - L₀ u) = F u - (x + L₀ u) := by abel
        rwa [heq] at h
      calc ‖F u - (x + L₀ u)‖
          ≤ C_ms * ρ ^ (1 + 1 / (r : ℝ)) + ρ / (8 * N_inv) :=
            htri.trans (add_le_add hms_u hlin_diff)
        _ ≤ ρ / (8 * N_inv) + ρ / (8 * N_inv) := add_le_add_left hC_ms_term _
        _ = δ_err := by dsimp only [δ_err]; ring
    have hrho_bound : ‖(L₀.symm : Euc n →L[ℝ] Euc n)‖ * (2 * δ_err) ≤ ρ := by
      calc ‖(L₀.symm : Euc n →L[ℝ] Euc n)‖ * (2 * δ_err)
          ≤ N_inv * (2 * (ρ / (4 * N_inv))) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = ρ / 2 := by field_simp [hN_inv_pos.ne']; ring
        _ ≤ ρ := by linarith
    obtain ⟨u, hu, hFu⟩ := exists_preimage_of_approx_linearEquiv L₀ hρ_pos hF_cont.continuousOn
      hF_approx hy_le_δ hrho_bound
    rw [mem_closedBall_zero_iff] at hu
    obtain ⟨δ_c, γ_c, _, hδ_c_le, ⟨hδ_nn, A_c, hHc, hn_c⟩, hγ_c0, hγ_ce⟩ :=
      (hms x hx_R₁ ρ hρ_pos.le hρ_le_ρ₀ (fun i ↦ u i)
        fun i ↦ (PiLp.norm_apply_le u i).trans hu).2
    have hγ_sub_U : IsSubunitCurve X U δ_c γ_c :=
      ⟨hδ_nn, A_c, hHc.mono_domain (ball_subset_closedBall.trans hK_cut_sub), hn_c⟩
    refine (ccEDist_le_of_isSubunitCurve hγ_sub_U hγ_c0 (hγ_ce.trans hFu)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    calc δ_c ≤ S_steps * ρ ^ (1 / (r : ℝ)) := hδ_c_le
      _ ≤ (S_steps + 1) * ρ ^ (1 / (r : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (S_steps + 1) * ((4 * N_inv) * ‖x - y‖) ^ (1 / (r : ℝ)) := by
          dsimp only [ρ]; rw [hxy_symm]
      _ = C₀ * ‖x - y‖ ^ (1 / (r : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (norm_nonneg _)]; dsimp only [C₀]; ring

end LocalBallBox

/-! ### 2. Proposition 2.1: Chow–Rashevskii, Compact Ball–Box Bounds, and `(X1)` -/

section GlobalHormander

variable {m n r : ℕ}
variable {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {U : Set (EuclideanSpace ℝ (Fin n))}

/-- **Proposition 2.1 (i), Chow–Rashevskii theorem (`arXiv:2202.14008`, Section 2.2)**:
if `U ⊆ ℝⁿ` is open and connected and `X` satisfies the step-`r` Hörmander condition on `U`,
then `(U, d_X)` is a Carnot–Carathéodory space (`IsCarnotSpace X U`). -/
theorem isCarnotSpace_of_satisfiesHormanderStep (hU : IsOpen U) (hconn : IsConnected U)
    (hH : SatisfiesHormanderStep X U r) :
    IsCarnotSpace X U := by
  refine ⟨hU, hconn, fun j ↦ (hH.2.1 j).continuousOn, fun x₀ hx₀ y₀ hy₀ ↦ ?_⟩
  let S : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ U | ccEDist X U x₀ y < ⊤}
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]; intro y ⟨hyU, hy_fin⟩
    obtain ⟨δ₀, C₀, hδ₀, _, hball, hloc⟩ := exists_local_ccEDist_le_rpow hU hH hyU
    refine ⟨δ₀, hδ₀, fun z hz ↦ ⟨hball hz, ?_⟩⟩
    have htri := (ccEDist_triangle X U x₀ y z).trans
      (add_le_add_right (hloc y (mem_ball_self hδ₀) z hz) _)
    exact htri.trans_lt (ENNReal.add_lt_top.mpr ⟨hy_fin, ENNReal.ofReal_lt_top⟩)
  have hSc_open : IsOpen (U \ S) := by
    rw [Metric.isOpen_iff]; intro y ⟨hyU, hy_inf⟩
    obtain ⟨δ₀, C₀, hδ₀, _, hball, hloc⟩ := exists_local_ccEDist_le_rpow hU hH hyU
    refine ⟨δ₀, hδ₀, fun z hz ↦ ⟨hball hz, fun ⟨_, hz_fin⟩ ↦ hy_inf ⟨hyU, ?_⟩⟩⟩
    have htri := (ccEDist_triangle X U x₀ z y).trans
      (add_le_add_right (hloc z hz y (mem_ball_self hδ₀)) _)
    exact htri.trans_lt (ENNReal.add_lt_top.mpr ⟨hz_fin, ENNReal.ofReal_lt_top⟩)
  have hx₀S : x₀ ∈ S := ⟨hx₀, by simp [ccEDist_self X hx₀]⟩
  have hUS_empty : (U ∩ (U \ S)) = ∅ := by
    by_contra hne
    have hcov : U ⊆ S ∪ (U \ S) := fun z hz ↦ by
      by_cases hzS : z ∈ S
      · exact Or.inl hzS
      · exact Or.inr ⟨hz, hzS⟩
    obtain ⟨_, _, hwS, _, hwNotS⟩ :=
      hconn.2 S (U \ S) hS_open hSc_open hcov ⟨x₀, hx₀, hx₀S⟩ (nonempty_iff_ne_empty.mpr hne)
    exact hwNotS hwS
  have hy₀S : y₀ ∈ S := by
    by_contra hnot
    have hmem : y₀ ∈ U ∩ (U \ S) := ⟨hy₀, hy₀, hnot⟩
    rw [hUS_empty] at hmem; exact hmem
  exact hy₀S.2.ne

private lemma exists_near_upper_ccDist_on_compact (hU : IsOpen U)
    (hH : SatisfiesHormanderStep X U r) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ (η C_near : ℝ), 0 < η ∧ 0 < C_near ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ < η → ccDist X U x y ≤ C_near * ‖x - y‖ ^ (1 / (r : ℝ)) := by
  choose δ_z C_z hδ_z hC_z _ hloc_z using
    fun z : K ↦ exists_local_ccEDist_le_rpow hU hH (hKU z.2)
  obtain ⟨s_fin, hs_cov⟩ := hK.elim_finite_subcover
    (fun z : K ↦ ball (z : EuclideanSpace ℝ (Fin n)) (δ_z z)) (fun _ ↦ isOpen_ball)
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hδ_z ⟨x, hx⟩)⟩
  obtain ⟨η, hη_pos, hlebesgue⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun i : s_fin ↦ ball (i.1.1 : EuclideanSpace ℝ (Fin n)) (δ_z i.1))
    (fun _ ↦ isOpen_ball)
    (hs_cov.trans fun x hx ↦ by
      simp only [mem_iUnion] at hx ⊢
      rcases hx with ⟨z, hz_mem, hxz⟩; exact ⟨⟨z, hz_mem⟩, hxz⟩)
  set C_near : ℝ := 1 + ∑ i ∈ s_fin, C_z i
  have hC_near_pos : 0 < C_near := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ s_fin) ↦ (hC_z i).le]
  refine ⟨η, C_near, hη_pos, hC_near_pos, fun x hx y _ hxy_lt ↦ ?_⟩
  obtain ⟨i, hi_sub⟩ := hlebesgue x hx
  have hx_b : x ∈ ball (i.1.1 : EuclideanSpace ℝ (Fin n)) (δ_z i.1) := hi_sub (mem_ball_self hη_pos)
  have hy_b : y ∈ ball (i.1.1 : EuclideanSpace ℝ (Fin n)) (δ_z i.1) :=
    hi_sub (by rwa [mem_ball, dist_comm, dist_eq_norm])
  have hdist_le : ccDist X U x y ≤ C_z i.1 * ‖x - y‖ ^ (1 / (r : ℝ)) := by
    rw [ccDist_def]
    have hnn : 0 ≤ C_z i.1 * ‖x - y‖ ^ (1 / (r : ℝ)) :=
      mul_nonneg (hC_z i.1).le (Real.rpow_nonneg (norm_nonneg _) _)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hloc_z i.1 x hx_b y hy_b)).trans_eq
      (ENNReal.toReal_ofReal hnn)
  have hCi_le : C_z i.1 ≤ C_near := by
    linarith [Finset.single_le_sum (fun j _ ↦ (hC_z j).le) i.2]
  exact hdist_le.trans (mul_le_mul_of_nonneg_right hCi_le (Real.rpow_nonneg (norm_nonneg _) _))

private lemma exists_diam_ccDist_on_compact {K : Set (EuclideanSpace ℝ (Fin n))}
    (hcarnot : IsCarnotSpace X U) (hK : IsCompact K) (hKU : K ⊆ U)
    {η C_near : ℝ} (hη_pos : 0 < η) (hC_near_pos : 0 < C_near)
    (hnear_bound : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ < η →
      ccDist X U x y ≤ C_near * ‖x - y‖ ^ (1 / (r : ℝ))) :
    ∃ M_diam : ℝ, 0 ≤ M_diam ∧ ∀ x ∈ K, ∀ y ∈ K, ccDist X U x y ≤ M_diam := by
  have hcov_ball : K ⊆ ⋃ z ∈ K, ball z (η / 2) := fun x hx ↦
    mem_biUnion hx (mem_ball_self (half_pos hη_pos))
  obtain ⟨t_fin, ht_sub, ht_fin, ht_cov⟩ := hK.elim_finite_subcover_image
    (fun z _ ↦ isOpen_ball (x := z) (ε := η / 2)) hcov_ball
  have hD_exists : ∃ D_centers : ℝ, 0 ≤ D_centers ∧
      ∀ a ∈ t_fin, ∀ b ∈ t_fin, ccDist X U a b ≤ D_centers := by
    have hfin_img : ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ccDist X U p.1 p.2) '' (t_fin ×ˢ t_fin)).Finite :=
      (ht_fin.prod ht_fin).image _
    obtain ⟨B, hB⟩ := hfin_img.bddAbove
    refine ⟨max B 0, le_max_right _ _, fun a ha b hb ↦
      (hB ⟨(a, b), ⟨ha, hb⟩, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨D_centers, hD_nn, hD_le⟩ := hD_exists
  have hηr_nn : 0 ≤ η ^ (1 / (r : ℝ)) := Real.rpow_nonneg hη_pos.le _
  have hM_nn : 0 ≤ D_centers + 2 * (C_near * η ^ (1 / (r : ℝ))) :=
    add_nonneg hD_nn (mul_nonneg zero_le_two (mul_nonneg hC_near_pos.le hηr_nn))
  refine ⟨D_centers + 2 * (C_near * η ^ (1 / (r : ℝ))), hM_nn, fun x hx y hy ↦ ?_⟩
  obtain ⟨a, ha_mem, hxa⟩ := mem_iUnion₂.mp (ht_cov hx)
  obtain ⟨b, hb_mem, hyb⟩ := mem_iUnion₂.mp (ht_cov hy)
  have haK : a ∈ K := ht_sub ha_mem
  have hbK : b ∈ K := ht_sub hb_mem
  rw [mem_ball, dist_eq_norm] at hxa hyb
  have hxa_lt : ‖x - a‖ < η := hxa.trans (half_lt_self hη_pos)
  have hby_lt : ‖b - y‖ < η := by rw [norm_sub_rev]; exact hyb.trans (half_lt_self hη_pos)
  have h1r_nn : 0 ≤ 1 / (r : ℝ) := by positivity
  have hd_xa : ccDist X U x a ≤ C_near * η ^ (1 / (r : ℝ)) :=
    (hnear_bound x hx a haK hxa_lt).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hxa_lt.le h1r_nn) hC_near_pos.le)
  have hd_by : ccDist X U b y ≤ C_near * η ^ (1 / (r : ℝ)) :=
    (hnear_bound b hbK y hy hby_lt).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hby_lt.le h1r_nn) hC_near_pos.le)
  have hd_ab : ccDist X U a b ≤ D_centers := hD_le a ha_mem b hb_mem
  have ht1 : ccDist X U x y ≤ ccDist X U x a + ccDist X U a y :=
    hcarnot.ccDist_triangle (hKU hx) (hKU haK) (hKU hy)
  have ht2 : ccDist X U a y ≤ ccDist X U a b + ccDist X U b y :=
    hcarnot.ccDist_triangle (hKU haK) (hKU hbK) (hKU hy)
  linarith

/-- **Proposition 2.1 (ii), Nagel–Stein–Wainger / Gromov compact ball–box bounds
(`arXiv:2202.14008`, Section 2.2)**:
if `U ⊆ ℝⁿ` is open and connected and `X` satisfies the step-`r` Hörmander condition on `U`,
then for every compact `K ⊆ U` there exists `C_K > 0` such that
`C_K⁻¹ * ‖x - y‖ ≤ ccDist X U x y ≤ C_K * ‖x - y‖ ^ (1 / r)` for all `x, y ∈ K`. -/
theorem exists_ballBox_bounds_of_satisfiesHormanderStep (hU : IsOpen U) (hconn : IsConnected U)
    (hH : SatisfiesHormanderStep X U r) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C_K > 0, ∀ x ∈ K, ∀ y ∈ K,
      C_K⁻¹ * ‖x - y‖ ≤ ccDist X U x y ∧
        ccDist X U x y ≤ C_K * ‖x - y‖ ^ (1 / (r : ℝ)) := by
  by_cases hKempty : K = ∅
  · subst hKempty; exact ⟨1, zero_lt_one, by simp⟩
  have hcarnot := isCarnotSpace_of_satisfiesHormanderStep hU hconn hH
  obtain ⟨C₁, hC₁_pos, hlower_edist⟩ :=
    exists_le_ccEDist_on_compact hU (fun j ↦ (hH.2.1 j).continuousOn) hK hKU
  obtain ⟨η, C_near, hη_pos, hC_near_pos, hnear_bound⟩ :=
    exists_near_upper_ccDist_on_compact hU hH hK hKU
  obtain ⟨M_diam, hM_diam_nn, hdiam_bound⟩ :=
    exists_diam_ccDist_on_compact hcarnot hK hKU hη_pos hC_near_pos hnear_bound
  set C_far : ℝ := M_diam / η ^ (1 / (r : ℝ))
  set C_K : ℝ := max C₁ (max C_near C_far)
  have hC_K_pos : 0 < C_K := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  refine ⟨C_K, hC_K_pos, fun x hx y hy ↦ ⟨?_, ?_⟩⟩
  · have h1 : C₁⁻¹ * ‖x - y‖ ≤ ccDist X U x y := by
      rw [ccDist_def]
      exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
        (ENNReal.toReal_mono (hcarnot.2.2.2 x (hKU hx) y (hKU hy)) (hlower_edist x hx y hy))
    exact (mul_le_mul_of_nonneg_right (inv_anti₀ hC₁_pos (le_max_left _ _))
      (norm_nonneg _)).trans h1
  · by_cases hlt : ‖x - y‖ < η
    · exact (hnear_bound x hx y hy hlt).trans (mul_le_mul_of_nonneg_right
        ((le_max_left C_near C_far).trans (le_max_right _ _)) (Real.rpow_nonneg (norm_nonneg _) _))
    · have hη_rpow_pos : 0 < η ^ (1 / (r : ℝ)) := Real.rpow_pos_of_pos hη_pos _
      have h1 : ccDist X U x y ≤ C_far * ‖x - y‖ ^ (1 / (r : ℝ)) := by
        calc ccDist X U x y ≤ M_diam := hdiam_bound x hx y hy
          _ = C_far * η ^ (1 / (r : ℝ)) := by
              dsimp only [C_far]; exact (div_mul_cancel₀ _ hη_rpow_pos.ne').symm
          _ ≤ C_far * ‖x - y‖ ^ (1 / (r : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hη_pos.le (not_lt.mp hlt) (by positivity))
                (div_nonneg hM_diam_nn hη_rpow_pos.le)
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((le_max_right C_near C_far).trans (le_max_right _ _)) (Real.rpow_nonneg (norm_nonneg _) _))

/-- **Proposition 2.1 (`arXiv:2202.14008`, Section 2.2, lines 258–268)**:
if `U ⊆ ℝⁿ` is open and connected and `X` satisfies the step-`r` Hörmander condition on `U`,
then `(i)` `(U, d_X)` is a Carnot–Carathéodory space and `(ii)` for every compact `K ⊆ U` there
exists `C_K > 0` such that `C_K⁻¹ |x - y| ≤ d_X(x, y) ≤ C_K |x - y|^{1/r}` for all `x, y ∈ K`. -/
theorem proposition_hormander_carnot (hU : IsOpen U) (hconn : IsConnected U)
    (hH : SatisfiesHormanderStep X U r) :
    IsCarnotSpace X U ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U →
        ∃ C_K > 0, ∀ x ∈ K, ∀ y ∈ K,
          C_K⁻¹ * ‖x - y‖ ≤ ccDist X U x y ∧
            ccDist X U x y ≤ C_K * ‖x - y‖ ^ (1 / (r : ℝ)) :=
  ⟨isCarnotSpace_of_satisfiesHormanderStep hU hconn hH,
   fun _ hK hKU ↦ exists_ballBox_bounds_of_satisfiesHormanderStep hU hconn hH hK hKU⟩

/-- **Corollary (`arXiv:2202.14008`, line 269)**:
every Hörmander family of vector fields on an open connected domain `U ⊆ ℝⁿ` satisfies both
`ConditionX1 X U` and `ConditionX2 X U`. -/
theorem conditionX1_of_satisfiesHormanderStep (hU : IsOpen U) (hconn : IsConnected U)
    (hH : SatisfiesHormanderStep X U r) :
    ConditionX1 X U ∧ ConditionX2 X U := by
  have hcarnot := isCarnotSpace_of_satisfiesHormanderStep hU hconn hH
  refine ⟨⟨hcarnot, ?_⟩, fun j ↦ (hH.2.1 j).of_le (by simp)⟩
  intro ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩
  obtain ⟨rx, hrx, hbx⟩ := exists_ball_compactlyContained hU hx₀
  obtain ⟨ry, hry, hby⟩ := exists_ball_compactlyContained hU hy₀
  let K : Set (EuclideanSpace ℝ (Fin n)) := closedBall x₀ (rx / 2) ∪ closedBall y₀ (ry / 2)
  have hK_cpt : IsCompact K := (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  have hKU : K ⊆ U := union_subset
    ((closedBall_subset_ball (half_lt_self hrx)).trans hbx.subset)
    ((closedBall_subset_ball (half_lt_self hry)).trans hby.subset)
  obtain ⟨C_K, hC_K, hbounds⟩ :=
    exists_ballBox_bounds_of_satisfiesHormanderStep hU hconn hH hK_cpt hKU
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hH.1
  set δ₁ : ℝ := (ε / (4 * C_K)) ^ (r : ℝ)
  set δ : ℝ := min (min (rx / 2) (ry / 2)) δ₁
  refine ⟨δ, lt_min (lt_min (half_pos hrx) (half_pos hry)) (Real.rpow_pos_of_pos (by positivity) _),
    fun ⟨x, y⟩ ⟨hxU, hyU⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq] at hdist
  have hdx : dist x x₀ < δ := (le_max_left _ _).trans_lt hdist
  have hdy : dist y y₀ < δ := (le_max_right _ _).trans_lt hdist
  have hxK : x ∈ K := Or.inl (mem_closedBall.mpr
    (hdx.le.trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hyK : y ∈ K := Or.inr (mem_closedBall.mpr
    (hdy.le.trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hsmall : ∀ {a b : EuclideanSpace ℝ (Fin n)}, a ∈ K → b ∈ K → dist a b ≤ δ₁ →
      ccDist X U a b ≤ ε / 4 := fun {a b} ha hb hab ↦ by
    calc ccDist X U a b ≤ C_K * ‖a - b‖ ^ (1 / (r : ℝ)) := (hbounds a ha b hb).2
      _ ≤ C_K * δ₁ ^ (1 / (r : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) (dist_eq_norm a b ▸ hab) (by positivity)) hC_K.le
      _ = C_K * (ε / (4 * C_K)) := by
          dsimp only [δ₁]
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hr_pos.ne', Real.rpow_one]
      _ = ε / 4 := by field_simp [hC_K.ne']
  have hd_xx₀ := hsmall hxK (Or.inl (mem_closedBall_self (half_pos hrx).le))
    (hdx.le.trans (min_le_right _ _))
  have hd_yy₀ := hsmall hyK (Or.inr (mem_closedBall_self (half_pos hry).le))
    (hdy.le.trans (min_le_right _ _))
  have ht1 : ccDist X U x y ≤ ccDist X U x x₀ + (ccDist X U x₀ y₀ + ccDist X U y₀ y) :=
    (hcarnot.ccDist_triangle hxU hx₀ hyU).trans
      (add_le_add_right (hcarnot.ccDist_triangle hx₀ hy₀ hyU) _)
  have ht2 : ccDist X U x₀ y₀ ≤ ccDist X U x₀ x + (ccDist X U x y + ccDist X U y y₀) :=
    (hcarnot.ccDist_triangle hx₀ hxU hy₀).trans
      (add_le_add_right (hcarnot.ccDist_triangle hxU hyU hy₀) _)
  rw [ccDist_comm X U x₀ x] at ht2
  rw [ccDist_comm X U y₀ y] at ht1
  change dist (ccDist X U x y) (ccDist X U x₀ y₀) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end GlobalHormander

/-! ### 3. Concrete Intended-Domain Witnesses: Euclidean (`r = 1`) and 3D Heisenberg (`r = 2`) -/

section Witnesses

/-- Standard orthonormal coordinate vector fields on `ℝⁿ`: `X_j(x) = e_j`. -/
@[expose] noncomputable def euclideanVectorFields
    (n : ℕ) (j : Fin n) (_ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single j (1 : ℝ)

lemma euclideanVectorFields_def (n : ℕ) (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanVectorFields n j x = EuclideanSpace.single j (1 : ℝ) := rfl

@[simp, grind =]
lemma euclideanVectorFields_apply (n : ℕ) (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanVectorFields n j x = EuclideanSpace.single j (1 : ℝ) := rfl

/-- The standard Euclidean coordinate vector fields satisfy the step-`1` Hörmander condition on
every set `U ⊆ ℝⁿ`. -/
theorem satisfiesHormanderStep_euclideanVectorFields (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) :
    SatisfiesHormanderStep (euclideanVectorFields n) U 1 := by
  refine ⟨le_rfl, fun j ↦ contDiffOn_const, fun x _ ↦ eq_top_iff.mpr fun v _ ↦ ?_⟩
  have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; change v.ofLp k = (WithLp.ofLp (∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ))) k
    rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [PiLp.single_apply]
  rw [hv]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨BracketWord.gen j, le_rfl, rfl⟩)

/-- The Euclidean coordinate vector fields satisfy `(X1)` and `(X2)` on every open connected
domain `U ⊆ ℝⁿ`. -/
theorem conditionX1_euclideanVectorFields (n : ℕ) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hconn : IsConnected U) :
    ConditionX1 (euclideanVectorFields n) U ∧ ConditionX2 (euclideanVectorFields n) U :=
  conditionX1_of_satisfiesHormanderStep hU hconn (satisfiesHormanderStep_euclideanVectorFields n U)

/-- On all of `ℝⁿ`, the Carnot–Carathéodory distance induced by `euclideanVectorFields n` coincides
identically with the Euclidean metric `dist x y`. -/
theorem ccDist_euclideanVectorFields_univ (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    ccDist (euclideanVectorFields n) univ x y = dist x y := by
  have hupper : ccEDist (euclideanVectorFields n) univ x y ≤ ENNReal.ofReal (dist x y) := by
    by_cases hxy : x = y
    · subst hxy; simp [ccEDist_self]
    · set δ : ℝ := dist x y
      have hδ_pos : 0 < δ := dist_pos.mpr hxy
      let v : EuclideanSpace ℝ (Fin n) := δ⁻¹ • (y - x)
      let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • v
      have hγ_cd : ContDiff ℝ 1 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
      have hv_norm : ‖v‖ = 1 := by
        simp [v, norm_smul, δ, dist_eq_norm, norm_sub_rev,
          inv_mul_cancel₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)).ne']
      have hsum_v : ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) = v := by
        ext k
        change (WithLp.ofLp (∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ))) k = v.ofLp k
        rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [PiLp.single_apply]
      have hsub : IsSubunitCurve (euclideanVectorFields n) univ δ γ := by
        refine ⟨hδ_pos.le, fun _ ↦ v, ⟨hγ_cd.contDiffOn.absolutelyContinuousOnInterval,
          fun _ _ ↦ mem_univ _, aestronglyMeasurable_const, Eventually.of_forall fun t ↦ ?_⟩,
          Eventually.of_forall fun _ ↦ by rw [hv_norm]⟩
        simp only [euclideanVectorFields_apply, hsum_v]
        have hd : HasDerivAt (fun s : ℝ ↦ x + s • v) ((1 : ℝ) • v) t :=
          ((hasDerivAt_id t).smul_const v).const_add x
        simpa only [one_smul] using hd
      have hγδ : γ δ = y := by
        simp [γ, v, smul_smul, mul_inv_cancel₀ hδ_pos.ne']
      exact ccEDist_le_of_isSubunitCurve hsub (by simp [γ]) hγδ
  have hlower : ENNReal.ofReal (dist x y) ≤ ccEDist (euclideanVectorFields n) univ x y := by
    rw [ccEDist_def]
    refine le_iInf₂ fun δ ⟨γ, ⟨hδ, A, hH, hnorm⟩, hγ0, hγδ⟩ ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
    have hAC : AbsolutelyContinuousOnInterval γ 0 (δ : ℝ) := hH.1
    have hderiv : ∀ᵐ s, s ∈ uIoc 0 (δ : ℝ) → HasDerivAt γ (A s) s := by
      have h1 := hH.2.2.2
      rw [ae_restrict_iff' measurableSet_Ioc] at h1
      rw [uIoc_of_le hδ]
      filter_upwards [h1] with s hs hm
      have hsum_A : ∑ j : Fin n, A s j • EuclideanSpace.single j (1 : ℝ) = A s := by
        ext k; change (WithLp.ofLp (∑ j : Fin n, A s j • EuclideanSpace.single j (1 : ℝ))) k =
          (A s).ofLp k
        rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [PiLp.single_apply]
      simpa only [euclideanVectorFields_apply, hsum_A] using hs hm
    have hint : ∫ s in (0 : ℝ)..(δ : ℝ), A s = y - x := by
      rw [← hγ0, ← hγδ]; exact hAC.integral_eq_sub_of_ae_hasDerivAt hderiv
    have hconst : (∫ _ in (0 : ℝ)..(δ : ℝ), (1 : ℝ)) = δ := by simp
    calc dist x y = ‖y - x‖ := by rw [dist_eq_norm, norm_sub_rev]
      _ = ‖∫ s in (0 : ℝ)..(δ : ℝ), A s‖ := by rw [hint]
      _ ≤ ∫ s in (0 : ℝ)..(δ : ℝ), ‖A s‖ := intervalIntegral.norm_integral_le_integral_norm hδ
      _ ≤ ∫ _ in (0 : ℝ)..(δ : ℝ), (1 : ℝ) := by
          refine intervalIntegral.integral_mono_ae_restrict hδ
            (hAC.intervalIntegrable_of_ae_hasDerivAt hderiv).norm intervalIntegrable_const ?_
          rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]; exact hnorm
      _ = δ := hconst
  have hEq := le_antisymm hupper hlower
  rw [ccDist_def, hEq, ENNReal.toReal_ofReal dist_nonneg]

/-- The 3D Heisenberg horizontal vector fields on `ℝ³`:
`X₀(x, y, z) = (1, 0, -y / 2)` and `X₁(x, y, z) = (0, 1, x / 2)`. -/
@[expose] noncomputable def heisenbergVectorFields (j : Fin 2)
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if j = 0 then
    EuclideanSpace.single 0 (1 : ℝ) + (-(p 1 / 2)) • EuclideanSpace.single 2 (1 : ℝ)
  else
    EuclideanSpace.single 1 (1 : ℝ) + (p 0 / 2) • EuclideanSpace.single 2 (1 : ℝ)

lemma heisenbergVectorFields_def (j : Fin 2) (p : EuclideanSpace ℝ (Fin 3)) :
    heisenbergVectorFields j p =
      if j = 0 then
        EuclideanSpace.single 0 (1 : ℝ) + (-(p 1 / 2)) • EuclideanSpace.single 2 (1 : ℝ)
      else
        EuclideanSpace.single 1 (1 : ℝ) + (p 0 / 2) • EuclideanSpace.single 2 (1 : ℝ) := rfl

@[simp, grind =]
lemma heisenbergVectorFields_zero (p : EuclideanSpace ℝ (Fin 3)) :
    heisenbergVectorFields 0 p =
      EuclideanSpace.single 0 (1 : ℝ) + (-(p 1 / 2)) • EuclideanSpace.single 2 (1 : ℝ) := rfl

@[simp, grind =]
lemma heisenbergVectorFields_one (p : EuclideanSpace ℝ (Fin 3)) :
    heisenbergVectorFields 1 p =
      EuclideanSpace.single 1 (1 : ℝ) + (p 0 / 2) • EuclideanSpace.single 2 (1 : ℝ) := by
  simp [heisenbergVectorFields]

private noncomputable def heisLin0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((-(1 / 2 : ℝ)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))).smulRight
    (EuclideanSpace.single 2 (1 : ℝ))

private noncomputable def heisLin1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((1 / 2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))).smulRight
    (EuclideanSpace.single 2 (1 : ℝ))

private lemma heisenbergVectorFields_zero_eq :
    heisenbergVectorFields 0 = fun p ↦ EuclideanSpace.single 0 (1 : ℝ) + heisLin0 p := by
  ext p i; simp [heisLin0, div_eq_inv_mul]

private lemma heisenbergVectorFields_one_eq :
    heisenbergVectorFields 1 = fun p ↦ EuclideanSpace.single 1 (1 : ℝ) + heisLin1 p := by
  ext p i; simp [heisLin1, div_eq_inv_mul]

/-- Fundamental Heisenberg commutator relation `[X₀, X₁](p) = (0, 0, 1) = e₂`. -/
theorem heisenbergVectorFields_bracket (p : EuclideanSpace ℝ (Fin 3)) :
    vecFieldBracket (heisenbergVectorFields 0) (heisenbergVectorFields 1) p =
      EuclideanSpace.single 2 (1 : ℝ) := by
  have hfd0 : fderiv ℝ (heisenbergVectorFields 0) p = heisLin0 := by
    rw [heisenbergVectorFields_zero_eq]
    exact (heisLin0.hasFDerivAt.const_add (EuclideanSpace.single 0 (1 : ℝ))).fderiv
  have hfd1 : fderiv ℝ (heisenbergVectorFields 1) p = heisLin1 := by
    rw [heisenbergVectorFields_one_eq]
    exact (heisLin1.hasFDerivAt.const_add (EuclideanSpace.single 1 (1 : ℝ))).fderiv
  rw [vecFieldBracket_apply, hfd0, hfd1]
  ext i
  simp only [heisLin0, heisLin1, heisenbergVectorFields_zero, heisenbergVectorFields_one,
    ContinuousLinearMap.smulRight_apply, smul_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.single_apply, PiLp.proj_apply]
  fin_cases i <;> norm_num

/-- The 3D Heisenberg vector fields satisfy the step-`2` Hörmander bracket-generating condition on
every set `U ⊆ ℝ³`. -/
theorem satisfiesHormanderStep_heisenbergVectorFields (U : Set (EuclideanSpace ℝ (Fin 3))) :
    SatisfiesHormanderStep heisenbergVectorFields U 2 := by
  refine ⟨by norm_num, fun j ↦ ?_, fun p _ ↦ eq_top_iff.mpr fun v _ ↦ ?_⟩
  · fin_cases j
    · change ContDiffOn ℝ ∞ (heisenbergVectorFields 0) U
      rw [heisenbergVectorFields_zero_eq]; exact (contDiff_const.add heisLin0.contDiff).contDiffOn
    · change ContDiffOn ℝ ∞ (heisenbergVectorFields 1) U
      rw [heisenbergVectorFields_one_eq]; exact (contDiff_const.add heisLin1.contDiff).contDiffOn
  · let S := Submodule.span ℝ
      {w_v | ∃ w : BracketWord 2, w.length ≤ 2 ∧ w_v = w.eval heisenbergVectorFields p}
    have hX0 : heisenbergVectorFields 0 p ∈ S :=
      Submodule.subset_span ⟨BracketWord.gen 0, by norm_num, rfl⟩
    have hX1 : heisenbergVectorFields 1 p ∈ S :=
      Submodule.subset_span ⟨BracketWord.gen 1, by norm_num, rfl⟩
    have he2 : EuclideanSpace.single 2 (1 : ℝ) ∈ S :=
      Submodule.subset_span ⟨BracketWord.bracket (.gen 0) (.gen 1), by norm_num,
        (heisenbergVectorFields_bracket p).symm⟩
    have he0 : EuclideanSpace.single 0 (1 : ℝ) ∈ S := by
      have h := Submodule.add_mem S hX0 (Submodule.smul_mem S (p 1 / 2) he2)
      have heq : heisenbergVectorFields 0 p + (p 1 / 2) • EuclideanSpace.single 2 (1 : ℝ) =
          EuclideanSpace.single 0 (1 : ℝ) := by
        rw [heisenbergVectorFields_zero, add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
      rwa [heq] at h
    have he1 : EuclideanSpace.single 1 (1 : ℝ) ∈ S := by
      have h := Submodule.sub_mem S hX1 (Submodule.smul_mem S (p 0 / 2) he2)
      have heq : heisenbergVectorFields 1 p - (p 0 / 2) • EuclideanSpace.single 2 (1 : ℝ) =
          EuclideanSpace.single 1 (1 : ℝ) := by
        rw [heisenbergVectorFields_one, add_sub_cancel_right]
      rwa [heq] at h
    have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
        v 1 • EuclideanSpace.single 1 (1 : ℝ) + v 2 • EuclideanSpace.single 2 (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    rw [hv]
    exact Submodule.add_mem S (Submodule.add_mem S (Submodule.smul_mem S _ he0)
      (Submodule.smul_mem S _ he1)) (Submodule.smul_mem S _ he2)

/-- The 3D Heisenberg vector fields (`m = 2 < n = 3`, step `r = 2`) satisfy both `(X1)` and `(X2)`
on every open connected domain `U ⊆ ℝ³` (in particular on `Set.univ`). -/
theorem conditionX1_heisenbergVectorFields {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) (hconn : IsConnected U) :
    ConditionX1 heisenbergVectorFields U ∧ ConditionX2 heisenbergVectorFields U :=
  conditionX1_of_satisfiesHormanderStep hU hconn (satisfiesHormanderStep_heisenbergVectorFields U)

end Witnesses

end Papers.arxiv_2202_14008
