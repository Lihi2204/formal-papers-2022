module
/- Source paper attribution (adapted work):
   Adapted from: Théo Moins, Julyan Arbel, Anne Dutfoy, and Stéphane Girard,
   "On the use of a local R-hat to improve MCMC convergence diagnostic",
   arXiv:2205.06694, https://arxiv.org/abs/2205.06694.
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/
public import PaperLib.Probability.Copula.Multivariate.Calculus
public import Papers.arxiv_2205_06694.Population

/-!
# Copula Standardization and Multivariate Upper Bounds

This module formalizes the multivariate copula theory for the localized Gelman--Rubin convergence
diagnostic $R(\boldsymbol{u})$ and its supremum $R_\infty(C_1, \dots, C_m)$, including global
Fréchet--Hoeffding bounds and continuous-margin standardization, anchored to Section 3.1,
Section 3.2, and Appendix B.2 of Théo Moins, Julyan Arbel, Anne Dutfoy, and Stéphane Girard,
*"On the use of a local $\hat{R}$ to improve MCMC convergence diagnostic"* (`arXiv:2205.06694`).

## Main declarations

* `Papers.arxiv_2205_06694.copulaR`, `Papers.arxiv_2205_06694.copulaRInf`,
  `Papers.arxiv_2205_06694.copulaR2`, `Papers.arxiv_2205_06694.copulaRInf2`,
  `Papers.arxiv_2205_06694.twoChainRVal`: copula local $R(\boldsymbol{u})$, supremum $R_\infty$,
  and two-chain specializations, together with the two-chain closed form
  `Papers.arxiv_2205_06694.copulaR2_eq` and pointwise monotonicity
  `Papers.arxiv_2205_06694.twoChainRVal_le_of_bounds`.
* `Papers.arxiv_2205_06694.copulaRInf2_le_of_bounds`,
  `Papers.arxiv_2205_06694.copulaRInf2_le_of_le`: monotonicity of two-chain $R_\infty(C_1, C_2)$
  under pointwise copula envelopes.
* `Papers.arxiv_2205_06694.copulaRInf2_frechetLower_frechetUpper`,
  `Papers.arxiv_2205_06694.copulaRInf2_le_global_bound`,
  `Papers.arxiv_2205_06694.copulaRInf2_frechetLower_frechetUpper_two`: exact value
  $R_\infty(W_d, M_d) = \sqrt{(d + 1) / 2}$, global two-chain copula bound, and planar tightness.
* `Papers.arxiv_2205_06694.copulaRInf_le_global_bound`,
  `Papers.arxiv_2205_06694.bddAbove_range_copulaR`: $m$-chain upper bound
  $R_\infty(C_1, \dots, C_m) \le \sqrt{1 + \frac{m - 1}{2}(d - 1)}$.
* `Papers.arxiv_2205_06694.localRInf_eq_copulaRInf_of_sklar`: standardization of continuous
  margins $R_\infty(F_1, \dots, F_m) = R_\infty(C_1, \dots, C_m)$.

## Source correspondence

Anchored to `arXiv:2205.06694`:

* Equation `eq:R_theorique_2D` (`content/multivariate.tex`, lines 43--47):
  `Papers.arxiv_2205_06694.twoChainRVal_eq`, `Papers.arxiv_2205_06694.copulaR2_eq`.
* Lemma `lem-invariance` (`content/multivariate.tex`, lines 23--24; `content/appendix.tex`,
  lines 216--234): `Papers.arxiv_2205_06694.localRInf_eq_copulaRInf_of_sklar`.
* Lemma `lem:copule_bound` (`content/multivariate.tex`, lines 49--61; `content/appendix.tex`,
  lines 236--256): `Papers.arxiv_2205_06694.twoChainRVal_le_of_bounds`,
  `Papers.arxiv_2205_06694.copulaRInf2_le_of_bounds`,
  `Papers.arxiv_2205_06694.copulaRInf2_le_of_le`.
* Proposition `prop:global_bound` (`content/multivariate.tex`, lines 70--74; `content/appendix.tex`,
  lines 258--347): `Papers.arxiv_2205_06694.copulaRInf2_frechetLower_frechetUpper`,
  `Papers.arxiv_2205_06694.copulaRInf2_le_global_bound`,
  `Papers.arxiv_2205_06694.copulaRInf2_frechetLower_frechetUpper_two`.
* Corollary `cor:global_bound_d` (`content/multivariate.tex`, lines 82--88; `content/appendix.tex`,
  lines 348--363): `Papers.arxiv_2205_06694.copulaRInf_le_global_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_06694

open Filter Finset Function ProbabilityTheory Set
open scoped Topology

/-! ### 1. Copula Local R, Two-Chain Closed Form, and Pointwise Monotonicity -/

section CopulaDefs

/-- Pointwise local $R$-function on the unit hypercube $[0, 1]^d$ associated with an $m$-tuple of
functions $C_1, \dots, C_m : [0, 1]^d \to \mathbb{R}$. -/
def copulaR {m d : ℕ} (C : Fin m → (Fin d → unitInterval) → ℝ)
    (u : Fin d → unitInterval) : ℝ :=
  localR C u

/-- Supremum diagnostic $R_\infty(C_1, \dots, C_m) = \sup_{\boldsymbol{u} \in [0, 1]^d}
R(\boldsymbol{u})$ on the unit hypercube $[0, 1]^d$. -/
def copulaRInf {m d : ℕ} (C : Fin m → (Fin d → unitInterval) → ℝ) : ℝ :=
  localRInf C

/-- Two-chain local $R(\boldsymbol{u})$ evaluated on a pair of functions on $[0, 1]^d$. -/
def copulaR2 {d : ℕ} (C₁ C₂ : (Fin d → unitInterval) → ℝ) (u : Fin d → unitInterval) : ℝ :=
  copulaR ![C₁, C₂] u

/-- Two-chain supremum diagnostic $R_\infty(C_1, C_2)$ on $[0, 1]^d$. -/
def copulaRInf2 {d : ℕ} (C₁ C₂ : (Fin d → unitInterval) → ℝ) : ℝ :=
  copulaRInf ![C₁, C₂]

/-- Algebraic two-chain local $R$-value $\tilde{R}(c_1, c_2) = \mathrm{localRVal}(![c_1, c_2])$. -/
def twoChainRVal (c₁ c₂ : ℝ) : ℝ :=
  localRVal ![c₁, c₂]

/-- Explicit unfolding of `copulaR`. -/
theorem copulaR_def {m d : ℕ} (C : Fin m → (Fin d → unitInterval) → ℝ)
    (u : Fin d → unitInterval) : copulaR C u = localR C u := (rfl)

/-- Explicit unfolding of `copulaRInf`. -/
theorem copulaRInf_def {m d : ℕ} (C : Fin m → (Fin d → unitInterval) → ℝ) :
    copulaRInf C = localRInf C := (rfl)

/-- Explicit unfolding of `copulaR2`. -/
theorem copulaR2_def {d : ℕ} (C₁ C₂ : (Fin d → unitInterval) → ℝ) (u : Fin d → unitInterval) :
    copulaR2 C₁ C₂ u = copulaR ![C₁, C₂] u := (rfl)

/-- Explicit unfolding of `copulaRInf2`. -/
theorem copulaRInf2_def {d : ℕ} (C₁ C₂ : (Fin d → unitInterval) → ℝ) :
    copulaRInf2 C₁ C₂ = copulaRInf ![C₁, C₂] := (rfl)

/-- Explicit unfolding of `twoChainRVal`. -/
theorem twoChainRVal_def (c₁ c₂ : ℝ) : twoChainRVal c₁ c₂ = localRVal ![c₁, c₂] := (rfl)

@[simp, grind =]
theorem copulaR2_eq_twoChainRVal {d : ℕ} (C₁ C₂ : (Fin d → unitInterval) → ℝ)
    (u : Fin d → unitInterval) :
    copulaR2 C₁ C₂ u = twoChainRVal (C₁ u) (C₂ u) := by
  have heq : (fun j : Fin 2 ↦ ![C₁, C₂] j u) = ![C₁ u, C₂ u] := by ext j; fin_cases j <;> rfl
  rw [copulaR2_def, copulaR_def, localR_def, heq, twoChainRVal_def]

/-- Closed-form expression for `twoChainRVal c₁ c₂`. -/
theorem twoChainRVal_eq (c₁ c₂ : ℝ) :
    twoChainRVal c₁ c₂ =
      √(1 + (c₁ - c₂) ^ 2 / (2 * (c₁ * (1 - c₁) + c₂ * (1 - c₂)))) := by
  rw [twoChainRVal_def, localRVal_eq_pairwise_sum]
  have hnum :
      ∑ j : Fin 2, ∑ k ∈ univ.filter (j < ·), (![c₁, c₂] j - ![c₁, c₂] k) ^ 2 = (c₁ - c₂) ^ 2 := by
    rw [Fin.sum_univ_two, show univ.filter ((0 : Fin 2) < ·) = {1} by decide,
      show univ.filter ((1 : Fin 2) < ·) = ∅ by decide]; simp
  have hden : ((2 : ℕ) : ℝ) * ∑ j : Fin 2, ![c₁, c₂] j * (1 - ![c₁, c₂] j) =
      2 * (c₁ * (1 - c₁) + c₂ * (1 - c₂)) := by rw [Fin.sum_univ_two]; simp
  rw [hnum, hden]

/-- Closed-form expression for the two-chain copula local $R(\boldsymbol{u})$. -/
theorem copulaR2_eq {d : ℕ} (C₁ C₂ : (Fin d → unitInterval) → ℝ) (u : Fin d → unitInterval) :
    copulaR2 C₁ C₂ u =
      √(1 + (C₁ u - C₂ u) ^ 2 / (2 * (C₁ u * (1 - C₁ u) + C₂ u * (1 - C₂ u)))) := by
  rw [copulaR2_eq_twoChainRVal, twoChainRVal_eq]

/-- Non-negativity of `twoChainRVal`. -/
theorem twoChainRVal_nonneg (c₁ c₂ : ℝ) : 0 ≤ twoChainRVal c₁ c₂ := by
  rw [twoChainRVal_eq]; exact Real.sqrt_nonneg _

@[simp, grind =]
theorem twoChainRVal_self (c : ℝ) : twoChainRVal c c = 1 := by rw [twoChainRVal_eq]; simp

/-- Symmetry of `twoChainRVal` in its two arguments. -/
theorem twoChainRVal_comm (c₁ c₂ : ℝ) : twoChainRVal c₁ c₂ = twoChainRVal c₂ c₁ := by
  rw [twoChainRVal_eq, twoChainRVal_eq]; congr 2
  rw [show (c₁ - c₂) ^ 2 = (c₂ - c₁) ^ 2 by ring,
    show c₁ * (1 - c₁) + c₂ * (1 - c₂) = c₂ * (1 - c₂) + c₁ * (1 - c₁) by ring]

/-- Survival symmetry `twoChainRVal (1 - c₁) (1 - c₂) = twoChainRVal c₁ c₂`. -/
@[simp]
theorem twoChainRVal_one_sub (c₁ c₂ : ℝ) :
    twoChainRVal (1 - c₁) (1 - c₂) = twoChainRVal c₁ c₂ := by
  rw [twoChainRVal_eq, twoChainRVal_eq]; congr 2
  rw [show (1 - c₁ - (1 - c₂)) ^ 2 = (c₁ - c₂) ^ 2 by ring,
    show (1 - c₁) * (1 - (1 - c₁)) + (1 - c₂) * (1 - (1 - c₂)) =
      c₁ * (1 - c₁) + c₂ * (1 - c₂) by ring]

/-- Lower bound `1 ≤ twoChainRVal c₁ c₂` whenever `c₁, c₂ ∈ [0, 1]`. -/
theorem one_le_twoChainRVal {c₁ c₂ : ℝ} (h₁ : c₁ ∈ Set.Icc 0 1) (h₂ : c₂ ∈ Set.Icc 0 1) :
    1 ≤ twoChainRVal c₁ c₂ := by
  rw [twoChainRVal_def]
  exact localRVal_ge_one fun j ↦ by fin_cases j <;> simpa using ‹_›

/-- Symmetry of `copulaR2` in its two functions. -/
theorem copulaR2_comm {d : ℕ} (C₁ C₂ : (Fin d → unitInterval) → ℝ) (u : Fin d → unitInterval) :
    copulaR2 C₁ C₂ u = copulaR2 C₂ C₁ u := by
  rw [copulaR2_eq_twoChainRVal, copulaR2_eq_twoChainRVal, twoChainRVal_comm]

/-- Symmetry of `copulaRInf2` in its two functions. -/
theorem copulaRInf2_comm {d : ℕ} (C₁ C₂ : (Fin d → unitInterval) → ℝ) :
    copulaRInf2 C₁ C₂ = copulaRInf2 C₂ C₁ := by
  rw [copulaRInf2_def, copulaRInf2_def, copulaRInf_def, copulaRInf_def, localRInf_def,
    localRInf_def]
  congr 1; ext y; simp only [Set.mem_range]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, (copulaR2_comm C₁ C₂ u).symm.trans hu⟩,
    fun ⟨u, hu⟩ ↦ ⟨u, (copulaR2_comm C₁ C₂ u).trans hu⟩⟩

/-- Right-argument monotonicity of `twoChainRVal a ·` on `[a, 1]` excluding the degenerate endpoint
pair `(0, 1)`. -/
theorem twoChainRVal_mono_right {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ 1) (hne : ¬(a = 0 ∧ c = 1)) :
    twoChainRVal a b ≤ twoChainRVal a c := by
  have ha01 : a ∈ Set.Icc 0 1 := ⟨ha, hab.trans (hbc.trans hc)⟩
  have hb01 : b ∈ Set.Icc 0 1 := ⟨ha.trans hab, hbc.trans hc⟩
  have hc01 : c ∈ Set.Icc 0 1 := ⟨ha.trans (hab.trans hbc), hc⟩
  have hDa : 0 ≤ a * (1 - a) := mul_nonneg ha01.1 (sub_nonneg.mpr ha01.2)
  have hDb : 0 ≤ b * (1 - b) := mul_nonneg hb01.1 (sub_nonneg.mpr hb01.2)
  have hDc : 0 ≤ c * (1 - c) := mul_nonneg hc01.1 (sub_nonneg.mpr hc01.2)
  rcases eq_or_lt_of_le (add_nonneg hDa hDb) with hDab0 | hDab_pos
  · rw [show twoChainRVal a b = 1 by rw [twoChainRVal_eq, ← hDab0]; simp]
    exact one_le_twoChainRVal ha01 hc01
  · have hDac_pos : 0 < a * (1 - a) + c * (1 - c) := by
      refine lt_of_le_of_ne (add_nonneg hDa hDc) fun h0 ↦ ?_
      rcases mul_eq_zero.mp (show a * (1 - a) = 0 by linarith) with rfl | ha1 <;>
        rcases mul_eq_zero.mp (show c * (1 - c) = 0 by linarith) with rfl | hc1
      · have : b = 0 := by linarith
        subst this; norm_num at hDab_pos
      · exact hne ⟨rfl, by linarith⟩
      · linarith
      · have ha' : a = 1 := by linarith
        have hb' : b = 1 := by linarith
        subst ha' hb'; norm_num at hDab_pos
    rw [twoChainRVal_eq, twoChainRVal_eq]
    refine Real.sqrt_le_sqrt (add_le_add_right ?_ 1)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    set t : ℝ := b - a; set s : ℝ := c - b; set w : ℝ := 1 - c
    have ht : 0 ≤ t := sub_nonneg.mpr hab
    have hs : 0 ≤ s := sub_nonneg.mpr hbc
    have hw : 0 ≤ w := sub_nonneg.mpr hc
    have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha01.2
    have hdiff :
        (c - a) ^ 2 * (2 * (a * (1 - a) + b * (1 - b))) -
            (b - a) ^ 2 * (2 * (a * (1 - a) + c * (1 - c))) =
          2 * s *
            ((2 * t + s) * a * (1 - a) +
              (t ^ 2 * a + t ^ 3 + 2 * t * a * w + 2 * t * s * a + t ^ 2 * w +
                2 * t ^ 2 * s + s * a * w + s ^ 2 * a + s * t * w + s ^ 2 * t)) := by
      dsimp [t, s, w]; ring
    have hnonneg :
        0 ≤ (c - a) ^ 2 * (2 * (a * (1 - a) + b * (1 - b))) -
          (b - a) ^ 2 * (2 * (a * (1 - a) + c * (1 - c))) := by
      rw [hdiff]; positivity
    linarith

/-- Pointwise two-chain monotonicity: if `c₁, c₂ ∈ [c_lo, c_hi] ⊆ [0, 1]` and
`¬(c_lo = 0 ∧ c_hi = 1)`, then `twoChainRVal c₁ c₂ ≤ twoChainRVal c_lo c_hi`. -/
theorem twoChainRVal_le_of_bounds {c₁ c₂ c_lo c_hi : ℝ}
    (hlo0 : 0 ≤ c_lo) (h1_lo : c_lo ≤ c₁) (h1_hi : c₁ ≤ c_hi)
    (h2_lo : c_lo ≤ c₂) (h2_hi : c₂ ≤ c_hi) (hhi1 : c_hi ≤ 1)
    (hne : ¬(c_lo = 0 ∧ c_hi = 1)) :
    twoChainRVal c₁ c₂ ≤ twoChainRVal c_lo c_hi := by
  suffices hord : ∀ a b : ℝ, c_lo ≤ a → a ≤ b → b ≤ c_hi →
      twoChainRVal a b ≤ twoChainRVal c_lo c_hi by
    rcases le_total c₁ c₂ with hle | hle
    · exact hord c₁ c₂ h1_lo hle h2_hi
    · rw [twoChainRVal_comm]; exact hord c₂ c₁ h2_lo hle h1_hi
  intro a b hloa hab hbhi
  have hstep1 : twoChainRVal a b ≤ twoChainRVal c_lo b := by
    rw [← twoChainRVal_one_sub a b, twoChainRVal_comm (1 - a) (1 - b),
      ← twoChainRVal_one_sub c_lo b, twoChainRVal_comm (1 - c_lo) (1 - b)]
    exact twoChainRVal_mono_right (by linarith) (by linarith) (by linarith) (by linarith)
      (fun ⟨hb1, hlo_eq⟩ ↦ hne ⟨by linarith, by linarith⟩)
  exact hstep1.trans (twoChainRVal_mono_right hlo0 (hloa.trans hab) hbhi hhi1 hne)

end CopulaDefs

/-! ### 2. Global Upper Bounds (Lemma 3.1, Proposition 3.1, Corollary 3.1) -/

section GlobalBounds

/-- Pointwise upper bound on `twoChainRVal (frechetLowerFun d u) (frechetUpper d u)` for every
dimension `d ≥ 1` (`[NeZero d]`). -/
theorem twoChainRVal_frechetLower_frechetUpper_le {d : ℕ} [NeZero d]
    (u : Fin d → unitInterval) :
    twoChainRVal (frechetLowerFun d u) (MultivariateCopula.frechetUpper d u) ≤
      √(((d : ℝ) + 1) / 2) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (NeZero.one_le (n := d))
  have hrhs_ge1 : (1 : ℝ) ≤ √(((d : ℝ) + 1) / 2) := Real.le_sqrt_of_sq_le (by linarith)
  set y : ℝ := MultivariateCopula.frechetUpper d u
  set x : ℝ := frechetLowerFun d u
  have hy0 : 0 ≤ y := (MultivariateCopula.frechetUpper d).nonneg u
  have hy1 : y ≤ 1 := (MultivariateCopula.frechetUpper d).le_one u
  have hx0 : 0 ≤ x := frechetLowerFun_nonneg d u
  have hxy : x ≤ y := (MultivariateCopula.frechetUpper d).frechetLowerFun_le u
  have hsum_ge : (d : ℝ) * y ≤ ∑ i : Fin d, (u i : ℝ) := by
    calc (d : ℝ) * y = ∑ _i : Fin d, y := by simp
      _ ≤ ∑ i : Fin d, (u i : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          dsimp only [y]; rw [MultivariateCopula.frechetUpper_apply]
          exact Finset.inf'_le (fun j : Fin d ↦ (u j : ℝ)) (Finset.mem_univ i)
  rcases eq_or_lt_of_le hy1 with hy_eq1 | hy_lt1
  · rw [hy_eq1, mul_one] at hsum_ge
    have hx_le_1 : 1 ≤ x := by
      dsimp only [x]; rw [frechetLowerFun_def]; exact le_trans (by linarith) (le_max_left _ _)
    have hx_eq1 : x = 1 := le_antisymm (hxy.trans hy1) hx_le_1
    rw [hx_eq1, hy_eq1, twoChainRVal_self]; exact hrhs_ge1
  · set t : ℝ := 1 - y
    have ht_pos : 0 < t := sub_pos.mpr hy_lt1
    have h1dt_le_x : 1 - (d : ℝ) * t ≤ x := by
      dsimp only [x, t]; rw [frechetLowerFun_def]; exact le_trans (by linarith) (le_max_left _ _)
    rcases le_or_gt 1 ((d : ℝ) * t) with hdt_ge | hdt_lt
    · refine (twoChainRVal_le_of_bounds le_rfl hx0 hxy hy0 le_rfl hy1
        (fun h ↦ hy_lt1.ne h.2)).trans ?_
      rcases eq_or_lt_of_le hy0 with hy0_eq | hy_pos
      · rw [← hy0_eq, twoChainRVal_self]; exact hrhs_ge1
      · rw [twoChainRVal_eq]; refine Real.sqrt_le_sqrt ?_
        have hden : 0 < 2 * (0 * (1 - 0) + y * (1 - y)) := by
          have : 0 < 1 - y := ht_pos; positivity
        have hfrac : (0 - y) ^ 2 / (2 * (0 * (1 - 0) + y * (1 - y))) ≤ ((d : ℝ) - 1) / 2 := by
          rw [div_le_div_iff₀ hden zero_lt_two]
          have hyt : y ≤ ((d : ℝ) - 1) * t := by dsimp [t] at hdt_ge ⊢; linarith
          have hmul := mul_le_mul_of_nonneg_left hyt hy0
          dsimp [t] at hmul; linarith
        linarith
    · set x₀ : ℝ := 1 - (d : ℝ) * t
      have hx₀_pos : 0 < x₀ := sub_pos.mpr hdt_lt
      have hx₀_le_y : x₀ ≤ y := by dsimp [x₀, t]; nlinarith
      refine (twoChainRVal_le_of_bounds hx₀_pos.le h1dt_le_x hxy hx₀_le_y le_rfl hy1
        (fun h ↦ hx₀_pos.ne' h.1)).trans ?_
      rw [twoChainRVal_eq]; refine Real.sqrt_le_sqrt ?_
      have hx₀_lt1 : x₀ < 1 := by dsimp [x₀]; nlinarith
      have hden_pos : 0 < 2 * (x₀ * (1 - x₀) + y * (1 - y)) := by
        have h1 : 0 < x₀ * (1 - x₀) := mul_pos hx₀_pos (sub_pos.mpr hx₀_lt1)
        have h2 : 0 ≤ y * (1 - y) := mul_nonneg hy0 ht_pos.le
        linarith
      have hfrac : (x₀ - y) ^ 2 / (2 * (x₀ * (1 - x₀) + y * (1 - y))) ≤ ((d : ℝ) - 1) / 2 := by
        rw [div_le_div_iff₀ hden_pos zero_lt_two]
        have hid :
            ((d : ℝ) - 1) * (2 * (x₀ * (1 - x₀) + y * (1 - y))) - (x₀ - y) ^ 2 * 2 =
              2 * ((d : ℝ) - 1) * ((d : ℝ) + 1) * t * (1 - (d : ℝ) * t) := by
          rw [show y = 1 - t by dsimp [t]; ring]; dsimp [x₀]; ring
        have hnonneg :
            0 ≤ ((d : ℝ) - 1) * (2 * (x₀ * (1 - x₀) + y * (1 - y))) - (x₀ - y) ^ 2 * 2 := by
          rw [hid]
          have hd_sub : 0 ≤ (d : ℝ) - 1 := sub_nonneg.mpr hd1
          have h1dt : 0 ≤ 1 - (d : ℝ) * t := sub_nonneg.mpr hdt_lt.le
          positivity
        linarith
      linarith

/-- Pointwise non-degeneracy of lower and upper envelopes when `C_lo 1 = 1` and
`C_hi ≤ frechetUpper d`: `(C_lo u, C_hi u)` never equals `(0, 1)`. -/
private lemma not_eq_zero_and_one_of_le_frechetUpper {d : ℕ} [NeZero d]
    {C_lo C_hi : (Fin d → unitInterval) → ℝ} (hlo1 : C_lo 1 = 1)
    (hhi_le : ∀ u, C_hi u ≤ MultivariateCopula.frechetUpper d u) (u : Fin d → unitInterval) :
    ¬(C_lo u = 0 ∧ C_hi u = 1) := by
  rintro ⟨h0, h1⟩
  have hu1 : u = 1 := by
    ext i
    have hM : MultivariateCopula.frechetUpper d u ≤ (u i : ℝ) := by
      rw [MultivariateCopula.frechetUpper_apply]
      exact Finset.inf'_le (fun j : Fin d ↦ (u j : ℝ)) (Finset.mem_univ i)
    have h1u : (1 : ℝ) ≤ (u i : ℝ) := by linarith [hhi_le u]
    exact le_antisymm (unitInterval.le_one (u i)) h1u
  rw [hu1, hlo1] at h0; exact one_ne_zero h0

/-- Boundedness above of `Set.range (copulaR2 C₁ C₂)` for any functions bounded between `W_d`
and `M_d`. -/
theorem bddAbove_range_copulaR2_of_frechet_bounds {d : ℕ} [NeZero d]
    {C₁ C₂ : (Fin d → unitInterval) → ℝ}
    (h1 : ∀ u, frechetLowerFun d u ≤ C₁ u ∧ C₁ u ≤ MultivariateCopula.frechetUpper d u)
    (h2 : ∀ u, frechetLowerFun d u ≤ C₂ u ∧ C₂ u ≤ MultivariateCopula.frechetUpper d u) :
    BddAbove (Set.range (copulaR2 C₁ C₂)) := by
  refine ⟨√(((d : ℝ) + 1) / 2), ?_⟩
  rintro _ ⟨u, rfl⟩
  rw [copulaR2_eq_twoChainRVal]
  exact (twoChainRVal_le_of_bounds (frechetLowerFun_nonneg d u) (h1 u).1 (h1 u).2
    (h2 u).1 (h2 u).2 ((MultivariateCopula.frechetUpper d).le_one u)
    (not_eq_zero_and_one_of_le_frechetUpper frechetLowerFun_one (fun _ ↦ le_rfl) u)).trans
      (twoChainRVal_frechetLower_frechetUpper_le u)

/-- Exact evaluation of `R_∞(W_d, M_d) = √((d + 1) / 2)` for every dimension `d ≥ 1`
(`[NeZero d]`). -/
theorem copulaRInf2_frechetLower_frechetUpper (d : ℕ) [NeZero d] :
    copulaRInf2 (frechetLowerFun d) (MultivariateCopula.frechetUpper d) =
      √(((d : ℝ) + 1) / 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (NeZero.one_le (n := d))
  rw [copulaRInf2_def, copulaRInf_def, localRInf_def]
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨u, rfl⟩
    rw [← copulaR_def, ← copulaR2_def, copulaR2_eq_twoChainRVal]
    exact twoChainRVal_frechetLower_frechetUpper_le u
  · have hbdd :
        BddAbove (Set.range (copulaR2 (frechetLowerFun d) (MultivariateCopula.frechetUpper d))) :=
      bddAbove_range_copulaR2_of_frechet_bounds
        (fun u ↦ ⟨le_rfl, (MultivariateCopula.frechetUpper d).frechetLowerFun_le u⟩)
        (fun u ↦ ⟨(MultivariateCopula.frechetUpper d).frechetLowerFun_le u, le_rfl⟩)
    let p : unitInterval :=
      ⟨((d : ℝ) - 1) / (d : ℝ), div_nonneg (sub_nonneg.mpr hd1) hd_pos.le,
        (div_le_one hd_pos).mpr (by linarith)⟩
    let uStar : Fin d → unitInterval := fun _ ↦ p
    have hW : frechetLowerFun d uStar = 0 := by
      rw [frechetLowerFun_def]
      have hsum : (∑ _i : Fin d, (p : ℝ)) = (d : ℝ) - 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, p]
        field_simp [hd_pos.ne']
      simp [uStar, hsum]
    have hM : MultivariateCopula.frechetUpper d uStar = ((d : ℝ) - 1) / (d : ℝ) := by
      rw [MultivariateCopula.frechetUpper_apply]; simp [uStar, p]
    have heval :
        copulaR2 (frechetLowerFun d) (MultivariateCopula.frechetUpper d) uStar =
          √(((d : ℝ) + 1) / 2) := by
      rw [copulaR2_eq_twoChainRVal, hW, hM, twoChainRVal_eq]
      rcases eq_or_lt_of_le hd1 with hd_eq1 | hd_gt1
      · rw [← hd_eq1]; norm_num
      · congr 1
        have hdm1 : (d : ℝ) - 1 ≠ 0 := (sub_pos.mpr hd_gt1).ne'
        field_simp [hd_pos.ne', hdm1]; ring
    rw [← heval]; exact le_csSup hbdd ⟨uStar, rfl⟩

/-- Monotonicity of two-chain `copulaRInf2` under arbitrary `[0, 1]`-valued envelope functions
`C_lo ≤ C₁, C₂ ≤ C_hi` satisfying `¬(C_lo u = 0 ∧ C_hi u = 1)`. -/
theorem copulaRInf2_le_of_bounds {d : ℕ}
    {C₁ C₂ C_lo C_hi : (Fin d → unitInterval) → ℝ}
    (hlo0 : ∀ u, 0 ≤ C_lo u) (hhi1 : ∀ u, C_hi u ≤ 1)
    (h1 : ∀ u, C_lo u ≤ C₁ u ∧ C₁ u ≤ C_hi u)
    (h2 : ∀ u, C_lo u ≤ C₂ u ∧ C₂ u ≤ C_hi u)
    (hne : ∀ u, ¬(C_lo u = 0 ∧ C_hi u = 1))
    (hbdd : BddAbove (Set.range (copulaR2 C_lo C_hi))) :
    copulaRInf2 C₁ C₂ ≤ copulaRInf2 C_lo C_hi := by
  rw [copulaRInf2_def, copulaRInf2_def, copulaRInf_def, copulaRInf_def, localRInf_def,
    localRInf_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨u, rfl⟩
  have hle : copulaR2 C₁ C₂ u ≤ copulaR2 C_lo C_hi u := by
    rw [copulaR2_eq_twoChainRVal, copulaR2_eq_twoChainRVal]
    exact twoChainRVal_le_of_bounds (hlo0 u) (h1 u).1 (h1 u).2 (h2 u).1 (h2 u).2 (hhi1 u) (hne u)
  exact hle.trans (le_csSup hbdd ⟨u, rfl⟩)

/-- Monotonicity of two-chain `copulaRInf2` on bundled `d`-copulas: if `C_lo ≤ C₁, C₂ ≤ C_hi`,
then `R_∞(C₁, C₂) ≤ R_∞(C_lo, C_hi)`. -/
theorem copulaRInf2_le_of_le {d : ℕ} [NeZero d]
    {C₁ C₂ C_lo C_hi : MultivariateCopula d}
    (h1_lo : C_lo ≤ C₁) (h1_hi : C₁ ≤ C_hi)
    (h2_lo : C_lo ≤ C₂) (h2_hi : C₂ ≤ C_hi) :
    copulaRInf2 C₁ C₂ ≤ copulaRInf2 C_lo C_hi :=
  copulaRInf2_le_of_bounds
    (fun u ↦ C_lo.nonneg u) (fun u ↦ C_hi.le_one u)
    (fun u ↦ ⟨h1_lo u, h1_hi u⟩) (fun u ↦ ⟨h2_lo u, h2_hi u⟩)
    (not_eq_zero_and_one_of_le_frechetUpper C_lo.map_one C_hi.le_frechetUpper)
    (bddAbove_range_copulaR2_of_frechet_bounds
      (fun u ↦ ⟨C_lo.frechetLowerFun_le u, C_lo.le_frechetUpper u⟩)
      (fun u ↦ ⟨C_hi.frechetLowerFun_le u, C_hi.le_frechetUpper u⟩))

/-- Global two-chain copula upper bound: for any two `d`-variate copulas `C₁` and `C₂` (`d ≥ 1`),
`R_∞(C₁, C₂) ≤ √((d + 1) / 2)`. -/
theorem copulaRInf2_le_global_bound {d : ℕ} [NeZero d] (C₁ C₂ : MultivariateCopula d) :
    copulaRInf2 C₁ C₂ ≤ √(((d : ℝ) + 1) / 2) := by
  rw [← copulaRInf2_frechetLower_frechetUpper d]
  exact copulaRInf2_le_of_bounds
    (frechetLowerFun_nonneg d) (MultivariateCopula.frechetUpper d).le_one
    (fun u ↦ ⟨C₁.frechetLowerFun_le u, C₁.le_frechetUpper u⟩)
    (fun u ↦ ⟨C₂.frechetLowerFun_le u, C₂.le_frechetUpper u⟩)
    (not_eq_zero_and_one_of_le_frechetUpper frechetLowerFun_one (fun _ ↦ le_rfl))
    (bddAbove_range_copulaR2_of_frechet_bounds
      (fun u ↦ ⟨le_rfl, (MultivariateCopula.frechetUpper d).frechetLowerFun_le u⟩)
      (fun u ↦ ⟨(MultivariateCopula.frechetUpper d).frechetLowerFun_le u, le_rfl⟩))

/-- Tightness of the global two-chain copula bound in dimension `d = 2`:
`R_∞(W₂, M₂) = √(3 / 2)`. -/
theorem copulaRInf2_frechetLower_frechetUpper_two :
    copulaRInf2 (MultivariateCopula.equivBivariate.symm Copula.frechetLower)
      (MultivariateCopula.frechetUpper 2) = √(3 / 2) := by
  have heq :
      ((MultivariateCopula.equivBivariate.symm Copula.frechetLower : MultivariateCopula 2) :
        (Fin 2 → unitInterval) → ℝ) = frechetLowerFun 2 := by
    ext u
    simp only [MultivariateCopula.equivBivariate_symm_apply, Copula.frechetLower_apply,
      frechetLowerFun_def, Fin.sum_univ_two, Nat.cast_ofNat]
    congr 1; ring
  rw [heq, copulaRInf2_frechetLower_frechetUpper 2]; norm_num

/-- Pointwise `m`-chain upper bound on `copulaR` for any `m`-tuple of `d`-copulas (`m ≥ 1`,
`d ≥ 1`). -/
private lemma copulaR_le_global_bound {m d : ℕ} [NeZero m] [NeZero d]
    (C : Fin m → MultivariateCopula d) (u : Fin d → unitInterval) :
    copulaR (fun j ↦ (C j : (Fin d → unitInterval) → ℝ)) u ≤
      √(1 + (((m : ℝ) - 1) / 2) * ((d : ℝ) - 1)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (NeZero.one_le (n := m))
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (NeZero.one_le (n := d))
  set p : Fin m → ℝ := fun j ↦ C j u
  have hp01 : ∀ j, p j ∈ Set.Icc 0 1 := fun j ↦ (C j).mem_Icc u
  rw [copulaR_def, localR_def, localRVal_def]
  refine Real.sqrt_le_sqrt (add_le_add_right ?_ 1)
  by_cases hw : withinVar p = 0
  · rw [hw, div_zero]; exact mul_nonneg (by linarith) (sub_nonneg.mpr hd1)
  · set S : ℝ := ∑ l : Fin m, p l * (1 - p l)
    have hterm_nonneg : ∀ l : Fin m, 0 ≤ p l * (1 - p l) :=
      fun l ↦ mul_nonneg (hp01 l).1 (sub_nonneg.mpr (hp01 l).2)
    have hS_pos : 0 < S := by
      have hw_pos : 0 < withinVar p := lt_of_le_of_ne (withinVar_nonneg hp01) (Ne.symm hw)
      rw [withinVar_def] at hw_pos
      exact (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < 1 / (m : ℝ))).mp hw_pos
    have hrewrite :
        betweenVar p / withinVar p =
          (1 / (2 * (m : ℝ))) * ∑ j : Fin m, ∑ k : Fin m, (p j - p k) ^ 2 / S := by
      rw [betweenVar_eq_half_sum_sq, withinVar_def]
      have hdiv : ∑ j : Fin m, ∑ k : Fin m, (p j - p k) ^ 2 / S =
          (∑ j : Fin m, ∑ k : Fin m, (p j - p k) ^ 2) / S := by simp_rw [← Finset.sum_div]
      rw [hdiv]; change _ = (1 / (2 * (m : ℝ))) * ((∑ j, ∑ k, (p j - p k) ^ 2) / S)
      have hS_eq : ∑ l : Fin m, p l * (1 - p l) = S := rfl
      rw [hS_eq]; field_simp [hm_pos.ne', hS_pos.ne']
    have hpair : ∀ j k : Fin m, j ≠ k → (p j - p k) ^ 2 / S ≤ (d : ℝ) - 1 := by
      intro j k hjk
      set D : ℝ := p j * (1 - p j) + p k * (1 - p k)
      rcases eq_or_lt_of_le (add_nonneg (hterm_nonneg j) (hterm_nonneg k)) with hD0 | hD_pos
      · have hnot01 : ¬(p j = 0 ∧ p k = 1) :=
          not_eq_zero_and_one_of_le_frechetUpper (C j).map_one (C k).le_frechetUpper u
        have hnot10 : ¬(p k = 0 ∧ p j = 1) :=
          not_eq_zero_and_one_of_le_frechetUpper (C k).map_one (C j).le_frechetUpper u
        have hjz : p j * (1 - p j) = 0 := by linarith [hterm_nonneg j, hterm_nonneg k]
        have hkz : p k * (1 - p k) = 0 := by linarith [hterm_nonneg j, hterm_nonneg k]
        have heq : p j = p k := by
          rcases mul_eq_zero.mp hjz with h1 | h1 <;> rcases mul_eq_zero.mp hkz with h2 | h2
          · rw [h1, h2]
          · exact (hnot01 ⟨h1, by linarith⟩).elim
          · exact (hnot10 ⟨h2, by linarith⟩).elim
          · linarith
        rw [heq, sub_self, zero_pow two_ne_zero, zero_div]; exact sub_nonneg.mpr hd1
      · have hD_le_S : D ≤ S := by
          calc D = ∑ l ∈ ({j, k} : Finset (Fin m)), p l * (1 - p l) := by rw [Finset.sum_pair hjk]
            _ ≤ ∑ l ∈ Finset.univ, p l * (1 - p l) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  fun l _ _ ↦ hterm_nonneg l
        have h2bound : twoChainRVal (p j) (p k) ≤ √(((d : ℝ) + 1) / 2) :=
          (twoChainRVal_le_of_bounds (frechetLowerFun_nonneg d u)
            ((C j).frechetLowerFun_le u) ((C j).le_frechetUpper u)
            ((C k).frechetLowerFun_le u) ((C k).le_frechetUpper u)
            ((MultivariateCopula.frechetUpper d).le_one u)
            (not_eq_zero_and_one_of_le_frechetUpper frechetLowerFun_one (fun _ ↦ le_rfl) u)).trans
              (twoChainRVal_frechetLower_frechetUpper_le u)
        have hsq : twoChainRVal (p j) (p k) ^ 2 ≤ ((d : ℝ) + 1) / 2 := by
          have hsq' := pow_le_pow_left₀ (twoChainRVal_nonneg (p j) (p k)) h2bound 2
          rwa [Real.sq_sqrt (by linarith)] at hsq'
        rw [twoChainRVal_eq, Real.sq_sqrt (by positivity)] at hsq
        have hdiv2 : (p j - p k) ^ 2 / (2 * D) = ((p j - p k) ^ 2 / D) / 2 := by
          rw [div_div, mul_comm]
        rw [hdiv2] at hsq
        exact (div_le_div_of_nonneg_left (sq_nonneg _) hD_pos hD_le_S).trans (by linarith)
    have hsum_le :
        ∑ j : Fin m, ∑ k : Fin m, (p j - p k) ^ 2 / S ≤
          (m : ℝ) * (((m : ℝ) - 1) * ((d : ℝ) - 1)) := by
      calc ∑ j : Fin m, ∑ k : Fin m, (p j - p k) ^ 2 / S
          = ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, (p j - p k) ^ 2 / S :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]; simp
        _ ≤ ∑ j : Fin m, ∑ _k ∈ Finset.univ.erase j, ((d : ℝ) - 1) :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k hk ↦
              hpair j k (Finset.ne_of_mem_erase hk).symm
        _ = (m : ℝ) * (((m : ℝ) - 1) * ((d : ℝ) - 1)) := by
            have hcard : ∀ j : Fin m, ((Finset.univ.erase j : Finset (Fin m)).card : ℝ) =
                (m : ℝ) - 1 := fun j ↦ by
              rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
                Nat.cast_sub (NeZero.one_le (n := m)), Nat.cast_one]
            simp_rw [Finset.sum_const, nsmul_eq_mul, hcard]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hrewrite]
    calc (1 / (2 * (m : ℝ))) * ∑ j : Fin m, ∑ k : Fin m, (p j - p k) ^ 2 / S
        ≤ (1 / (2 * (m : ℝ))) * ((m : ℝ) * (((m : ℝ) - 1) * ((d : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (((m : ℝ) - 1) / 2) * ((d : ℝ) - 1) := by field_simp [hm_pos.ne']

/-- Boundedness above of `Set.range (copulaR (fun j ↦ (C j : ...)))` for any `m`-tuple of
`d`-copulas (`d ≥ 1`). -/
theorem bddAbove_range_copulaR {m d : ℕ} [NeZero d] (C : Fin m → MultivariateCopula d) :
    BddAbove (Set.range (copulaR (fun j ↦ (C j : (Fin d → unitInterval) → ℝ)))) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · exact ⟨1, by rintro _ ⟨u, rfl⟩; simp [copulaR_def, localR_def, localRVal_def, withinVar_def]⟩
  · have : NeZero m := ⟨hm0⟩
    exact ⟨√(1 + (((m : ℝ) - 1) / 2) * ((d : ℝ) - 1)),
      by rintro _ ⟨u, rfl⟩; exact copulaR_le_global_bound C u⟩

/-- General `m`-chain multivariate copula upper bound: for `m ≥ 2`, `d ≥ 1` (`[NeZero d]`), and
any `m`-tuple of `d`-copulas `C`, `R_∞(C_1, ..., C_m) ≤ √(1 + ((m - 1) / 2) * (d - 1))`. -/
theorem copulaRInf_le_global_bound {m d : ℕ} (hm : 2 ≤ m) [NeZero d]
    (C : Fin m → MultivariateCopula d) :
    copulaRInf (fun j ↦ (C j : (Fin d → unitInterval) → ℝ)) ≤
      √(1 + (((m : ℝ) - 1) / 2) * ((d : ℝ) - 1)) := by
  have : NeZero m := ⟨by omega⟩
  rw [copulaRInf_def, localRInf_def]
  exact csSup_le (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ hu ▸ copulaR_le_global_bound C u

end GlobalBounds

/-! ### 3. Standardization of Margins (Lemma B.1) -/

section MarginInvariance

/-- Any point in `(0, 1)^d` lies in the coordinatewise image of continuous marginal cumulative
distribution functions `φ i` tending to `0` at `-∞` and `1` at `+∞`. -/
theorem exists_preimage_of_continuous_margins {d : ℕ} {φ : Fin d → ℝ → ℝ}
    (hφ_cont : ∀ i, Continuous (φ i))
    (hφ_bot : ∀ i, Tendsto (φ i) atBot (𝓝 0))
    (hφ_top : ∀ i, Tendsto (φ i) atTop (𝓝 1))
    {u : Fin d → unitInterval} (hu : ∀ i, 0 < (u i : ℝ) ∧ (u i : ℝ) < 1) :
    ∃ x : Fin d → ℝ, ∀ i, φ i (x i) = u i := by
  have hcoord : ∀ i : Fin d, ∃ x : ℝ, φ i x = u i := fun i ↦ by
    obtain ⟨a, ha⟩ := mem_atBot_sets.mp ((hφ_bot i).eventually (gt_mem_nhds (hu i).1))
    obtain ⟨b, hb⟩ := mem_atTop_sets.mp ((hφ_top i).eventually (lt_mem_nhds (hu i).2))
    have hfa : φ i a < u i := ha a le_rfl
    have hfb : (u i : ℝ) < φ i b := hb b le_rfl
    rcases le_total a b with hab | hba
    · obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab (hφ_cont i).continuousOn ⟨hfa.le, hfb.le⟩
      exact ⟨x, hx⟩
    · obtain ⟨x, _, hx⟩ := intermediate_value_Icc' hba (hφ_cont i).continuousOn ⟨hfa.le, hfb.le⟩
      exact ⟨x, hx⟩
  exact ⟨fun i ↦ (hcoord i).choose, fun i ↦ (hcoord i).choose_spec⟩

/-- **Standardization of margins**: if `F₁, ..., F_m` are multivariate cumulative distribution
functions on `ℝ^d` (`d ≥ 1`) sharing continuous marginal CDFs `φ₁, ..., φ_d` linked to `d`-copulas
`C₁, ..., C_m` via Sklar's representation, then `R_∞(F_1, ..., F_m) = R_∞(C_1, ..., C_m)`. Holds
for all continuous margins, including those taking values strictly inside `(0, 1)`. -/
theorem localRInf_eq_copulaRInf_of_sklar {m d : ℕ} [NeZero d]
    {F : Fin m → (Fin d → ℝ) → ℝ} {φ : Fin d → ℝ → ℝ} {C : Fin m → MultivariateCopula d}
    (hφ_cont : ∀ i, Continuous (φ i))
    (hφ_mem : ∀ i x, φ i x ∈ Set.Icc (0 : ℝ) 1)
    (hφ_bot : ∀ i, Tendsto (φ i) atBot (𝓝 0))
    (hφ_top : ∀ i, Tendsto (φ i) atTop (𝓝 1))
    (hsklar : ∀ j (x : Fin d → ℝ), F j x = C j (fun i ↦ ⟨φ i (x i), hφ_mem i (x i)⟩)) :
    localRInf F = copulaRInf (fun j ↦ (C j : (Fin d → unitInterval) → ℝ)) := by
  let Φ : (Fin d → ℝ) → (Fin d → unitInterval) := fun x i ↦ ⟨φ i (x i), hφ_mem i (x i)⟩
  let RC : (Fin d → unitInterval) → ℝ := copulaR (fun j ↦ (C j : (Fin d → unitInterval) → ℝ))
  have hRF_eq : ∀ x, localR F x = RC (Φ x) := fun x ↦ by
    simp only [localR_def, RC, copulaR_def, Φ, hsklar]
  have hbddC : BddAbove (Set.range RC) := bddAbove_range_copulaR C
  have hsub : Set.range (localR F) ⊆ Set.range RC := fun _ ⟨x, hx⟩ ↦ ⟨Φ x, hx ▸ (hRF_eq x).symm⟩
  have hbddF : BddAbove (Set.range (localR F)) := hbddC.mono hsub
  rw [copulaRInf_def, localRInf_def, localRInf_def]
  refine le_antisymm (csSup_le_csSup hbddC (Set.range_nonempty _) hsub)
    (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨u, rfl⟩
  by_cases hw : withinVar (fun j ↦ C j u) = 0
  · have h1 : RC u = 1 := by simp [RC, copulaR_def, localR_def, localRVal_def, hw]
    have hge1 : 1 ≤ localR F 0 :=
      localR_ge_one fun j ↦ by rw [hsklar j 0]; exact (C j).mem_Icc _
    exact h1.le.trans (hge1.trans (le_csSup hbddF ⟨0, rfl⟩))
  · have hu_pos : ∀ i : Fin d, 0 < (u i : ℝ) := fun i ↦ by
      refine lt_of_le_of_ne (unitInterval.nonneg (u i)) fun h0 ↦ hw ?_
      have hCz : (fun j : Fin m ↦ C j u) = 0 := by
        ext j; exact (C j).map_eq_zero_of_apply_eq_zero (Subtype.ext h0.symm)
      rw [hCz, withinVar_zero]
    let seq : ℕ → Fin d → unitInterval := fun n i ↦
      ⟨min (u i : ℝ) (1 - 1 / ((n : ℝ) + 2)),
        le_min (unitInterval.nonneg (u i)) (by
          have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          linarith),
        (min_le_left _ _).trans (unitInterval.le_one (u i))⟩
    have hseq_tendsto : Tendsto seq atTop (𝓝 u) := by
      rw [tendsto_pi_nhds]; intro i; rw [tendsto_subtype_rng]
      have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
        have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      simpa [seq, min_eq_left (unitInterval.le_one (u i))] using
        (tendsto_const_nhds (x := (u i : ℝ))).min h1
    have hRC_cont : ContinuousAt RC u := by
      have hC_cont : ∀ j : Fin m, Continuous (fun v : Fin d → unitInterval ↦ C j v) :=
        fun j ↦ (C j).continuous
      have hcont_w : Continuous (fun v ↦ withinVar (fun j ↦ C j v)) := by
        simp only [withinVar_def]; fun_prop
      have hcont_b : Continuous (fun v ↦ betweenVar (fun j ↦ C j v)) := by
        simp only [betweenVar_def]; fun_prop
      have hRC_form :
          RC = fun v ↦ √(1 + betweenVar (fun j ↦ C j v) / withinVar (fun j ↦ C j v)) := by
        funext v; simp [RC, copulaR_def, localR_def, localRVal_def]
      rw [hRC_form]
      exact Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.add (hcont_b.continuousAt.div hcont_w.continuousAt hw))
    refine le_of_tendsto (hRC_cont.tendsto.comp hseq_tendsto) (Eventually.of_forall fun n ↦ ?_)
    have hseq_ioo : ∀ i : Fin d, 0 < (seq n i : ℝ) ∧ (seq n i : ℝ) < 1 := fun i ↦ by
      have hlt1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      exact ⟨lt_min (hu_pos i) (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
    obtain ⟨x, hx⟩ := exists_preimage_of_continuous_margins hφ_cont hφ_bot hφ_top hseq_ioo
    have hΦx : Φ x = seq n := by ext i; exact hx i
    change RC (seq n) ≤ _
    rw [← hΦx, ← hRF_eq x]
    exact le_csSup hbddF ⟨x, rfl⟩

end MarginInvariance

end Papers.arxiv_2205_06694
