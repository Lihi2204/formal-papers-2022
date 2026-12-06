module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Huo-Jun Ruan, "Box dimension of
   generalized affine fractal interpolation functions", arXiv:2208.04126,
   https://arxiv.org/abs/2208.04126, DOI: https://doi.org/10.4171/jfg/136. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04126.LowerEstimate

/-!
# Exact Box Dimension Formula and Constant-Sum Corollaries (Section 4.4)

Establishes the exact box dimension formula for normalized and general generalized affine FIFs
(Theorem 4.9), the computable sufficient condition (Theorem 4.10 and Remark 4.11), and the
constant-sum corollaries (Corollary 4.12 and Remark 4.13, including the steady-scaling case).
Re-exports Section 4.3 (`LowerEstimate.lean`: Lemma 4.7 and Theorem 4.8).

## Main declarations

- `Papers.arxiv_2208_04126.coordBoxDim_graphOn_eq_of_normalized`,
  `Papers.arxiv_2208_04126.coordBoxDim_graphOn_eq`: Theorem 4.9.
- `Papers.arxiv_2208_04126.isLipschitzOnIcc_sumFunction_of_isLipschitzOnIcc`,
  `Papers.arxiv_2208_04126.coordBoxDim_graphOn_eq_of_sumFunctionInf_gt_one`,
  `Papers.arxiv_2208_04126.coordBoxDim_graphOn_eq_of_sumFunctionInf_gt_one_lipS`:
  Theorem 4.10 and Remark 4.11.
- `Papers.arxiv_2208_04126.coordBoxDim_graphOn_eq_of_sumFunction_const`,
  `Papers.arxiv_2208_04126.coordBoxDim_graphOn_eq_of_isSteadyOnIcc_of_sumFunction_const`,
  `Papers.arxiv_2208_04126.coordBoxDim_graphOn_eq_of_nonneg_of_sumFunction_const`:
  Corollary 4.12 and Remark 4.13.

## Source correspondence

- `FIF-JR.tex`:
  - Section 4.4 (`lines 1147–1282`): Theorem 4.9 (`thm-bdim`), Theorem 4.10 (`thm:sufficient`),
    Remark 4.11 (`rem:5-2`), Corollary 4.12 (`cor:4-12`), Remark 4.13 (`rem:4-13`).

## Formalization Notes

Remark 4.13 (`coordBoxDim_graphOn_eq_of_isSteadyOnIcc_of_sumFunction_const`) is proved in full
under standard Lean axioms by reducing non-collinear steady constant-sum FIFs to oscillation
divergence via a linear boundary-drift adjustment.
-/

public section

namespace Papers.arxiv_2208_04126

open Bornology Filter Set
open scoped Matrix Topology

/-! ### Exact Box Dimension Formula (Theorem `thm-bdim`, Section 4.4) -/

section ExactBoxDimensionFormula

private lemma upperBoxDim_graphOn_le_one_of_not_tendsto_levelOscillation {N : ℕ} (hN : 2 ≤ N)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hnot : ¬ Tendsto (levelOscillation N g 0 1) atTop atTop) :
    coordUpperBoxDim (graphOn 0 1 g) ≤ 1 := by
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hmono : ∀ {m k : ℕ}, m ≤ k → levelOscillation N g 0 1 m ≤ levelOscillation N g 0 1 k :=
    fun hmk ↦ levelOscillation_monotone (by omega : 1 ≤ N) zero_le_one hg hmk
  have hbdd_osc : ∃ B : ℝ, ∀ n : ℕ, levelOscillation N g 0 1 n ≤ B := by
    by_contra hunbdd
    push Not at hunbdd
    refine hnot (Filter.tendsto_atTop.mpr fun b ↦ ?_)
    obtain ⟨n₀, hn₀⟩ := hunbdd b
    exact Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ hn₀.le.trans (hmono hn)⟩
  obtain ⟨B, hB⟩ := hbdd_osc
  let B' : ℝ := max B 0
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ Real.log (levelOscillation N g 0 1 (k + 1) + 1) /
        (((k + 1 : ℕ) : ℝ) * Real.log N)) :=
    IsBoundedUnder.isCoboundedUnder_le ⟨0, eventually_map.mpr (Eventually.of_forall fun k ↦
      div_nonneg (Real.log_nonneg (by linarith [levelOscillation_nonneg N g 0 1 (k + 1)]))
        (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hlogN_pos).le)⟩
  let ub : ℕ → ℝ := fun k ↦ Real.log (B' + 1) / (((k + 1 : ℕ) : ℝ) * Real.log N)
  have hub_tend : Tendsto ub atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hlogN_pos)
  have hub_bdd : IsBoundedUnder (· ≤ ·) atTop ub :=
    ⟨1, eventually_map.mpr (((tendsto_order.1 hub_tend).2 1 zero_lt_one).mono fun _ h ↦ h.le)⟩
  have hlim_le : limsup (fun k : ℕ ↦ Real.log (levelOscillation N g 0 1 (k + 1) + 1) /
      (((k + 1 : ℕ) : ℝ) * Real.log N)) atTop ≤ 0 := by
    have h1 := limsup_le_limsup (Eventually.of_forall fun k ↦
      div_le_div_of_nonneg_right
        (Real.log_le_log (by linarith [levelOscillation_nonneg N g 0 1 (k + 1)])
          (by linarith [hB (k + 1), le_max_left B 0]))
        (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hlogN_pos).le) hcobdd hub_bdd
    rwa [hub_tend.limsup_eq] at h1
  linarith [upperBoxDim_graphOn_le_limsup_levelOscillation hN hg]

/-- Theorem 4.9 (`thm-bdim`, normalized domain $[0, 1]$ with
$y_0 = y_N = 0$): assume `(A1)`–`(A6)`. If $\lim_{p \to \infty} O_p(f, I) = \infty$ and
$\rho_S > 1$, then $\dim_B \Gamma f = 1 + \frac{\log \rho_S}{\log N}$; otherwise
$\dim_B \Gamma f = 1$. -/
theorem coordBoxDim_graphOn_eq_of_normalized {N : ℕ} (hN : 2 ≤ N)
    {y : Fin (N + 1) → ℝ} (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0) {S f : ℝ → ℝ} {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam) (hS_pos : IsPositiveOnIcc S 0 1)
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f) :
    ((Tendsto (levelOscillation N f 0 1) atTop atTop ∧ 1 < verticalSpectralRadius S N) →
      coordLowerBoxDim (graphOn 0 1 f) = 1 + Real.log (verticalSpectralRadius S N) / Real.log N ∧
      coordUpperBoxDim (graphOn 0 1 f) = 1 + Real.log (verticalSpectralRadius S N) / Real.log N) ∧
    (¬ (Tendsto (levelOscillation N f 0 1) atTop atTop ∧ 1 < verticalSpectralRadius S N) →
      coordLowerBoxDim (graphOn 0 1 f) = 1 ∧ coordUpperBoxDim (graphOn 0 1 f) = 1) := by
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hf_cont := continuousOn_Icc_of_isGeneralizedAffineFIF_uniformGrid hN hf
  have hbdd_gr : Bornology.IsBounded (graphOn 0 1 f) :=
    (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hf_cont)).isBounded
  have hne_gr : (graphOn 0 1 f).Nonempty := ⟨(0, f 0), 0, left_mem_Icc.mpr zero_le_one, rfl⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨hosc_inf, hρ_gt1⟩
    have hlow := one_add_log_verticalSpectralRadius_le_coordLowerBoxDim_graphOn
      hN hy0 hyN hS hS_pos hf hosc_inf
    have hup := coordUpperBoxDim_graphOn_le_max_one_add_log_upperSpectralLimit
      hN hy0 hyN hS hS_pos.notIdenticallyZeroOnSubintervals hf
    rw [← verticalSpectralRadius_def] at hup
    have hlog_pos : 0 ≤ Real.log (verticalSpectralRadius S N) / Real.log N :=
      div_nonneg (Real.log_nonneg hρ_gt1.le) hlogN_pos.le
    rw [max_eq_right (by linarith)] at hup
    have hmid := coordLowerBoxDim_le_coordUpperBoxDim hbdd_gr hne_gr
    exact ⟨le_antisymm (hmid.trans hup) hlow, le_antisymm hup (hlow.trans hmid)⟩
  · intro hnot
    have hlow1 : 1 ≤ coordLowerBoxDim (graphOn 0 1 f) :=
      one_le_coordLowerBoxDim_graphOn zero_lt_one hf_cont
    have hmid := coordLowerBoxDim_le_coordUpperBoxDim hbdd_gr hne_gr
    have hup1 : coordUpperBoxDim (graphOn 0 1 f) ≤ 1 := by
      by_cases hosc_inf : Tendsto (levelOscillation N f 0 1) atTop atTop
      · have hρ_le1 : verticalSpectralRadius S N ≤ 1 := by
          by_contra hgt; exact hnot ⟨hosc_inf, lt_of_not_ge hgt⟩
        have hρ_pos := verticalSpectralRadius_pos hN hS hS_pos
        have hup := coordUpperBoxDim_graphOn_le_max_one_add_log_upperSpectralLimit
          hN hy0 hyN hS hS_pos.notIdenticallyZeroOnSubintervals hf
        rw [← verticalSpectralRadius_def] at hup
        have hlog_le : Real.log (verticalSpectralRadius S N) / Real.log N ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hρ_pos.le hρ_le1) hlogN_pos.le
        rw [max_eq_left (by linarith)] at hup
        exact hup
      · exact upperBoxDim_graphOn_le_one_of_not_tendsto_levelOscillation hN hf_cont hosc_inf
    exact ⟨le_antisymm (hmid.trans hup1) hlow1, le_antisymm hup1 (hlow1.trans hmid)⟩

/-- Theorem 4.9 (`thm-bdim`, general domain $[x_0, x_N]$): under
`(A1)`–`(A6)` on any uniform grid $x_0 < x_1 < \dots < x_N$, letting $f^*$ and $S^*$ denote the
normalized FIF and scaling function on $[0, 1]$ (`normFunc x y f` and `normScale x S`),
$\dim_B \Gamma f = 1 + \frac{\log \rho_{S^*}}{\log N}$ if
$\lim_{p \to \infty} O_p(f^*, [0, 1]) = \infty$ and $\rho_{S^*} > 1$, and $\dim_B \Gamma f = 1$
otherwise. -/
theorem coordBoxDim_graphOn_eq {N : ℕ} (hN : 2 ≤ N) {x y : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (hx_uni : IsUniformGrid x) {S f : ℝ → ℝ} {lam : ℝ}
    (hS : IsLipschitzOnIcc S (x 0) (x (Fin.last N)) lam)
    (hS_pos : IsPositiveOnIcc S (x 0) (x (Fin.last N)))
    (hf : IsGeneralizedAffineFIF x y S f) :
    ((Tendsto (levelOscillation N (normFunc x y f) 0 1) atTop atTop ∧
        1 < verticalSpectralRadius (normScale x S) N) →
      coordLowerBoxDim (graphOn (x 0) (x (Fin.last N)) f) =
        1 + Real.log (verticalSpectralRadius (normScale x S) N) / Real.log N ∧
      coordUpperBoxDim (graphOn (x 0) (x (Fin.last N)) f) =
        1 + Real.log (verticalSpectralRadius (normScale x S) N) / Real.log N) ∧
    (¬ (Tendsto (levelOscillation N (normFunc x y f) 0 1) atTop atTop ∧
        1 < verticalSpectralRadius (normScale x S) N) →
      coordLowerBoxDim (graphOn (x 0) (x (Fin.last N)) f) = 1 ∧
      coordUpperBoxDim (graphOn (x 0) (x (Fin.last N)) f) = 1) := by
  have : NeZero N := ⟨by omega⟩
  have hf_star := isGeneralizedAffineFIF_normFunc hx hf
  rw [normNodes_eq_uniformGrid hx hx_uni] at hf_star
  have hx0 : x 0 < x (Fin.last N) := hx (Fin.lt_def.mpr (by simp; omega))
  have hS_star := isLipschitzOnIcc_normScale hx0 hS
  have hS_star_pos := isPositiveOnIcc_normScale hx0.le hS_pos
  have hdim_low := coordLowerBoxDim_graphOn_normFunc (y := y) hx hf.1
  have hdim_up := coordUpperBoxDim_graphOn_normFunc (y := y) hx hf.1
  rw [← hdim_low, ← hdim_up]
  exact coordBoxDim_graphOn_eq_of_normalized hN
    (normValues_zero x y) (normValues_last hx y) hS_star hS_star_pos hf_star

end ExactBoxDimensionFormula

/-! ### Sufficient Condition and Constant-Sum Corollaries (Section 4.4) -/

section SufficientConditionAndConstantSum

/-- If $S$ is Lipschitz on $[0, 1]$ with constant $\lambda$, then the sum function
$\gamma(x) = \sum_{i=0}^{N-1} |S(L_i(x))|$ is also Lipschitz on $[0, 1]$ with constant $\lambda$. -/
theorem isLipschitzOnIcc_sumFunction_of_isLipschitzOnIcc {N : ℕ} (hN : 2 ≤ N) {S : ℝ → ℝ}
    {lam : ℝ} (hS : IsLipschitzOnIcc S 0 1 lam) :
    IsLipschitzOnIcc (sumFunction S N) 0 1 lam := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  refine ⟨hS.1, fun x' hx' x'' hx'' ↦ ?_⟩
  rw [sumFunction_apply, sumFunction_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i : Fin N,
      |(|S (Dynamics.fifSubMap (uniformGrid N) i x')| -
        |S (Dynamics.fifSubMap (uniformGrid N) i x'')|)| ≤
        lam * |x' - x''| / (N : ℝ) := fun i ↦ by
    have hpart : Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg N))
        ((div_le_one (Nat.cast_pos.mpr hN1)).mpr (by exact_mod_cast (i.isLt : i.val + 1 ≤ N)))
    have hm1 := hpart (fifSubMap_uniformGrid_mem_Icc hN1 i hx')
    have hm2 := hpart (fifSubMap_uniformGrid_mem_Icc hN1 i hx'')
    have hdiff : Dynamics.fifSubMap (uniformGrid N) i x' -
        Dynamics.fifSubMap (uniformGrid N) i x'' = (x' - x'') / (N : ℝ) := by
      simp only [fifSubMap_uniformGrid hN1]; ring
    calc |(|S (Dynamics.fifSubMap (uniformGrid N) i x')| -
            |S (Dynamics.fifSubMap (uniformGrid N) i x'')|)|
        ≤ |S (Dynamics.fifSubMap (uniformGrid N) i x') -
            S (Dynamics.fifSubMap (uniformGrid N) i x'')| := abs_abs_sub_abs_le _ _
      _ ≤ lam * |Dynamics.fifSubMap (uniformGrid N) i x' -
            Dynamics.fifSubMap (uniformGrid N) i x''| := hS.2 _ hm1 _ hm2
      _ = lam * |x' - x''| / (N : ℝ) := by
          rw [hdiff, abs_div, abs_of_pos hN_pos]; ring
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]

private abbrev prodFinSuccEquiv (N k : ℕ) : Fin N × Fin (N ^ k) ≃ Fin (N ^ (k + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' N k).symm)

private lemma dyadicSubinterval_eq_subinterval_succ {N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    (i : Fin N) (j : Fin (N ^ k)) :
    dyadicSubinterval N k i j =
      subinterval N 0 1 (k + 1) (prodFinSuccEquiv N k (i, j)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hNk_ne : (N : ℝ) ^ k ≠ 0 := (pow_pos hN_pos k).ne'
  have hpow : (N : ℝ) ^ (k + 1) = (N : ℝ) * (N : ℝ) ^ k := pow_succ' (N : ℝ) k
  rw [dyadicSubinterval_def, subinterval_def, subinterval_def]
  dsimp [prodFinSuccEquiv, finProdFinEquiv]
  simp only [zero_add, sub_zero, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hpow]
  congr 1 <;> (field_simp [hN_ne, hNk_ne]; ring)

private lemma sum_oscillationOn_dyadicSubinterval_eq_levelOscillation {N : ℕ} (hN : 1 ≤ N)
    (g : ℝ → ℝ) (k : ℕ) :
    ∑ j : Fin (N ^ k), ∑ i : Fin N, oscillationOn g (dyadicSubinterval N k i j) =
      levelOscillation N g 0 1 (k + 1) := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', levelOscillation_def]
  simp_rw [dyadicSubinterval_eq_subinterval_succ hN k]
  exact Equiv.sum_comp (prodFinSuccEquiv N k)
    (fun idx ↦ oscillationOn g (subinterval N 0 1 (k + 1) idx))

/-- Unified lower oscillation recurrence under sign-weight alignment $\varepsilon_i S(u) = |S(u)|$
on $I_i$: $O_{k+1}(f, I) \ge \gamma_{\min} O_k(f, I) - (L_\gamma M_f + |C_h|)$. -/
private lemma levelOscillation_succ_ge_of_sign_weights {N : ℕ} (hN : 2 ≤ N)
    {y : Fin (N + 1) → ℝ} (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0) {S f : ℝ → ℝ}
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f)
    {ε : Fin N → ℝ} (hε_abs : ∀ i : Fin N, |ε i| = 1)
    (hε_mul : ∀ (i : Fin N) {u : ℝ},
      u ∈ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) → ε i * S u = |S u|)
    {γ_min L_γ : ℝ} (hγ_nn : 0 ≤ γ_min) (hLγ_nn : 0 ≤ L_γ)
    (hγ_min : ∀ x ∈ Icc (0 : ℝ) 1, γ_min ≤ sumFunction S N x)
    (hγ_lip : ∀ x' ∈ Icc (0 : ℝ) 1, ∀ x'' ∈ Icc (0 : ℝ) 1,
      |sumFunction S N x' - sumFunction S N x''| ≤ L_γ * |x' - x''|)
    (k : ℕ) :
    γ_min * levelOscillation N f 0 1 k -
      (L_γ * sSup ((fun x : ℝ ↦ |f x|) '' Icc 0 1) +
        |∑ i : Fin N, ε i * (y i.succ - y i.castSucc)|) ≤
      levelOscillation N f 0 1 (k + 1) := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hx : StrictMono (uniformGrid N) := strictMono_uniformGrid hN
  have h0 : uniformGrid N 0 = 0 := by simp [uniformGrid_apply]
  have h1 : uniformGrid N (Fin.last N) = 1 := by
    simp only [uniformGrid_apply, Fin.val_last]; exact div_self hN_ne
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) := by have h := hf.1; rwa [h0, h1] at h
  have hcomp_abs : IsCompact ((fun x : ℝ ↦ |f x|) '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hf_cont.abs
  let M_f : ℝ := sSup ((fun x : ℝ ↦ |f x|) '' Icc 0 1)
  have habs_f_le : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M_f := fun x hx01 ↦
    le_csSup hcomp_abs.bddAbove ⟨x, hx01, rfl⟩
  let C_h : ℝ := ∑ i : Fin N, ε i * (y i.succ - y i.castSucc)
  have hsum_f : ∀ x ∈ Icc (0 : ℝ) 1,
      ∑ i : Fin N, ε i * f (Dynamics.fifSubMap (uniformGrid N) i x) =
        sumFunction S N x * f x + ∑ i : Fin N, ε i *
          piecewiseLinearInterp (uniformGrid N) y
            (Dynamics.fifSubMap (uniformGrid N) i x) := fun x hx01 ↦ by
    have hterm : ∀ i : Fin N,
        ε i * f (Dynamics.fifSubMap (uniformGrid N) i x) =
          |S (Dynamics.fifSubMap (uniformGrid N) i x)| * f x +
            ε i * piecewiseLinearInterp (uniformGrid N) y
              (Dynamics.fifSubMap (uniformGrid N) i x) := fun i ↦ by
      have hm := fifSubMap_uniformGrid_mem_Icc hN1 i hx01
      have hrec := isGeneralizedAffineFIF_eq_on_Icc_of_normalized hN hy0 hyN hf i hm
      rw [Dynamics.fifSubInvMap_fifSubMap hx i x] at hrec
      calc ε i * f (Dynamics.fifSubMap (uniformGrid N) i x)
          = (ε i * S (Dynamics.fifSubMap (uniformGrid N) i x)) * f x +
              ε i * piecewiseLinearInterp (uniformGrid N) y
                (Dynamics.fifSubMap (uniformGrid N) i x) := by rw [hrec]; ring
        _ = |S (Dynamics.fifSubMap (uniformGrid N) i x)| * f x +
              ε i * piecewiseLinearInterp (uniformGrid N) y
                (Dynamics.fifSubMap (uniformGrid N) i x) := by rw [hε_mul i hm]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← sumFunction_apply]
  have hsum_h_diff : ∀ {x' x'' : ℝ}, x' ∈ Icc (0 : ℝ) 1 → x'' ∈ Icc (0 : ℝ) 1 →
      (∑ i : Fin N, ε i * piecewiseLinearInterp (uniformGrid N) y
        (Dynamics.fifSubMap (uniformGrid N) i x')) -
      (∑ i : Fin N, ε i * piecewiseLinearInterp (uniformGrid N) y
        (Dynamics.fifSubMap (uniformGrid N) i x'')) = (x' - x'') * C_h := by
    intro x' x'' hx' hx''
    have heval : ∀ (x : ℝ), x ∈ Icc (0 : ℝ) 1 → ∀ i : Fin N,
        piecewiseLinearInterp (uniformGrid N) y (Dynamics.fifSubMap (uniformGrid N) i x) =
          (1 - x) * y i.castSucc + x * y i.succ := fun x hx01 i ↦ by
      have hmem := fifSubMap_uniformGrid_mem_Icc hN1 i hx01
      have hmem' : Dynamics.fifSubMap (uniformGrid N) i x ∈
          Icc (uniformGrid N i.castSucc) (uniformGrid N i.succ) := by
        simpa [uniformGrid_apply, Fin.val_castSucc, Fin.val_succ] using hmem
      rw [piecewiseLinearInterp_eq_segmentInterp hx i hmem', segmentInterp_apply,
        fifSubMap_uniformGrid hN1, uniformGrid_apply, uniformGrid_apply]
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      field_simp [hN_ne]; ring
    simp_rw [heval x' hx', heval x'' hx'']
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hcell : ∀ j : Fin (N ^ k),
      γ_min * oscillationOn f (unitSubinterval N k j) -
        (L_γ * M_f + |C_h|) * (N : ℝ) ^ (-(k : ℤ)) ≤
      ∑ i : Fin N, oscillationOn f (dyadicSubinterval N k i j) := fun j ↦ by
    have hI_sub := unitSubinterval_subset_Icc hN1 k j
    have hI_comp : IsCompact (unitSubinterval N k j) := isCompact_subinterval N 0 1 k j
    have hI_ne := unitSubinterval_nonempty hN1 k j
    obtain ⟨x'_0, hx'_0, hmax⟩ := hI_comp.exists_isMaxOn hI_ne (hf_cont.mono hI_sub)
    obtain ⟨x''_0, hx''_0, hmin⟩ := hI_comp.exists_isMinOn hI_ne (hf_cont.mono hI_sub)
    have hosc_le : oscillationOn f (unitSubinterval N k j) ≤ f x'_0 - f x''_0 := by
      rw [oscillationOn_def]
      refine csSup_le (by
        obtain ⟨x0, hx0⟩ := hI_ne; exact ⟨0, x0, hx0, x0, hx0, by simp⟩) ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have ha_le : f a ≤ f x'_0 := hmax ha
      have hb_le : f b ≤ f x'_0 := hmax hb
      have ha_ge : f x''_0 ≤ f a := hmin ha
      have hb_ge : f x''_0 ≤ f b := hmin hb
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hx'01 := hI_sub hx'_0
    have hx''01 := hI_sub hx''_0
    have hdist_le : |x'_0 - x''_0| ≤ (N : ℝ) ^ (-(k : ℤ)) := by
      have hd := Metric.dist_le_diam_of_mem hI_comp.isBounded hx'_0 hx''_0
      rwa [Real.dist_eq, diam_unitSubinterval hN1 k j] at hd
    have hdiff_sum :
        ∑ i : Fin N, ε i * (f (Dynamics.fifSubMap (uniformGrid N) i x'_0) -
          f (Dynamics.fifSubMap (uniformGrid N) i x''_0)) =
        sumFunction S N x'_0 * (f x'_0 - f x''_0) +
          (sumFunction S N x'_0 - sumFunction S N x''_0) * f x''_0 +
          (x'_0 - x''_0) * C_h := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hsum_f x'_0 hx'01, hsum_f x''_0 hx''01]
      have hh := hsum_h_diff hx'01 hx''01
      linarith
    have herr_γ : |(sumFunction S N x'_0 - sumFunction S N x''_0) * f x''_0| ≤
        L_γ * M_f * (N : ℝ) ^ (-(k : ℤ)) := by
      rw [abs_mul]
      exact (mul_le_mul
        ((hγ_lip _ hx'01 _ hx''01).trans (mul_le_mul_of_nonneg_left hdist_le hLγ_nn))
        (habs_f_le _ hx''01) (abs_nonneg _)
        (mul_nonneg hLγ_nn (zpow_nonneg (Nat.cast_nonneg N) _))).trans_eq (by ring)
    have herr_h : |(x'_0 - x''_0) * C_h| ≤ |C_h| * (N : ℝ) ^ (-(k : ℤ)) := by
      rw [abs_mul, mul_comm |x'_0 - x''_0|]
      exact mul_le_mul_of_nonneg_left hdist_le (abs_nonneg C_h)
    have hterm_osc : ∀ i : Fin N,
        ε i * (f (Dynamics.fifSubMap (uniformGrid N) i x'_0) -
          f (Dynamics.fifSubMap (uniformGrid N) i x''_0)) ≤
          oscillationOn f (dyadicSubinterval N k i j) := fun i ↦ by
      have hbdd := bddAbove_oscillationSet_of_continuousOn'
        (hf_cont.mono (dyadicSubinterval_subset_Icc hN1 k i j))
      have hm1 : Dynamics.fifSubMap (uniformGrid N) i x'_0 ∈ dyadicSubinterval N k i j := by
        rw [← image_fifSubMap_unitSubinterval hN k i j]; exact ⟨x'_0, hx'_0, rfl⟩
      have hm2 : Dynamics.fifSubMap (uniformGrid N) i x''_0 ∈ dyadicSubinterval N k i j := by
        rw [← image_fifSubMap_unitSubinterval hN k i j]; exact ⟨x''_0, hx''_0, rfl⟩
      calc ε i * (f (Dynamics.fifSubMap (uniformGrid N) i x'_0) -
              f (Dynamics.fifSubMap (uniformGrid N) i x''_0))
          ≤ |ε i * (f (Dynamics.fifSubMap (uniformGrid N) i x'_0) -
              f (Dynamics.fifSubMap (uniformGrid N) i x''_0))| := le_abs_self _
        _ = |f (Dynamics.fifSubMap (uniformGrid N) i x'_0) -
              f (Dynamics.fifSubMap (uniformGrid N) i x''_0)| := by
            rw [abs_mul, hε_abs i, one_mul]
        _ ≤ oscillationOn f (dyadicSubinterval N k i j) := by
            rw [oscillationOn_def]; exact le_csSup hbdd ⟨_, hm1, _, hm2, rfl⟩
    have h0_le_osc : 0 ≤ f x'_0 - f x''_0 :=
      (oscillationOn_nonneg f (unitSubinterval N k j)).trans hosc_le
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm_osc i
    rw [hdiff_sum] at h1
    have h2 : γ_min * (f x'_0 - f x''_0) ≤ sumFunction S N x'_0 * (f x'_0 - f x''_0) :=
      mul_le_mul_of_nonneg_right (hγ_min x'_0 hx'01) h0_le_osc
    have h3 : γ_min * oscillationOn f (unitSubinterval N k j) ≤ γ_min * (f x'_0 - f x''_0) :=
      mul_le_mul_of_nonneg_left hosc_le hγ_nn
    have h4 := (abs_le.mp herr_γ).1
    have h5 := (abs_le.mp herr_h).1
    dsimp [M_f] at *
    have hdist_c : (L_γ * sSup ((fun x : ℝ ↦ |f x|) '' Icc 0 1) + |C_h|) *
        (N : ℝ) ^ (-(k : ℤ)) =
        L_γ * sSup ((fun x : ℝ ↦ |f x|) '' Icc 0 1) * (N : ℝ) ^ (-(k : ℤ)) +
          |C_h| * (N : ℝ) ^ (-(k : ℤ)) := add_mul _ _ _
    linarith
  rw [← sum_oscillationOn_dyadicSubinterval_eq_levelOscillation hN1 f k]
  refine (Finset.sum_le_sum fun j _ ↦ hcell j).trans_eq' ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, levelOscillation_def]
  simp only [unitSubinterval_def]
  congr 1
  rw [Nat.cast_pow, ← zpow_natCast]
  calc (N : ℝ) ^ (k : ℤ) *
        ((L_γ * sSup ((fun x : ℝ ↦ |f x|) '' Icc 0 1) + |C_h|) * (N : ℝ) ^ (-(k : ℤ)))
      = (L_γ * sSup ((fun x : ℝ ↦ |f x|) '' Icc 0 1) + |C_h|) *
          ((N : ℝ) ^ (k : ℤ) * (N : ℝ) ^ (-(k : ℤ))) := by ring
    _ = L_γ * sSup ((fun x : ℝ ↦ |f x|) '' Icc 0 1) + |C_h| := by
        rw [← zpow_add₀ hN_ne, add_neg_cancel, zpow_zero, mul_one]

/-- Theorem 4.10 and Remark 4.11: assume `(A1)`–`(A6)` with
$y_0 = y_N = 0$, $\gamma_* > 1$, and $\gamma$ Lipschitz on $[0, 1]$ with constant $\lambda'$.
If there exists $k_0 \ge 1$ such that
$O_{k_0}(f, [0, 1]) > \lambda' M_f / (\gamma_* - 1)$, where
$M_f = \sup_{x \in [0, 1]} |f(x)|$, then
$\dim_B \Gamma f = 1 + \frac{\log \rho_S}{\log N}$. -/
theorem coordBoxDim_graphOn_eq_of_sumFunctionInf_gt_one {N : ℕ} (hN : 2 ≤ N)
    {y : Fin (N + 1) → ℝ} (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0) {S f : ℝ → ℝ}
    {lam lam' : ℝ} (hS : IsLipschitzOnIcc S 0 1 lam) (hS_pos : IsPositiveOnIcc S 0 1)
    (hgamma_lip : IsLipschitzOnIcc (sumFunction S N) 0 1 lam')
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f)
    (hgamma_gt1 : 1 < sumFunctionInf S N)
    {k₀ : ℕ}
    (hosc₀ : lam' * sSup ((fun x : ℝ ↦ |f x|) '' Icc 0 1) / (sumFunctionInf S N - 1) <
      levelOscillation N f 0 1 k₀) :
    coordLowerBoxDim (graphOn 0 1 f) = 1 + Real.log (verticalSpectralRadius S N) / Real.log N ∧
    coordUpperBoxDim (graphOn 0 1 f) = 1 + Real.log (verticalSpectralRadius S N) / Real.log N := by
  have hN1 : 1 ≤ N := by omega
  have hCh0 : ∑ i : Fin N, (1 : ℝ) * (y i.succ - y i.castSucc) = 0 := by
    simp only [one_mul]
    rw [Fin.sum_univ_succ_sub_castSucc, hy0, hyN, sub_self]
  have hγ_inf_le : ∀ x ∈ Icc (0 : ℝ) 1, sumFunctionInf S N ≤ sumFunction S N x := fun x hx ↦ by
    rw [sumFunctionInf_def]
    exact csInf_le (isCompact_Icc.image_of_continuousOn
      (continuousOn_sumFunction hN1 hS.continuousOn)).bddBelow ⟨x, hx, rfl⟩
  let γ_star : ℝ := sumFunctionInf S N
  let M_f : ℝ := sSup ((fun x : ℝ ↦ |f x|) '' Icc 0 1)
  let c : ℝ := lam' * M_f / (γ_star - 1)
  let δ : ℝ := levelOscillation N f 0 1 k₀ - c
  have hδ_pos : 0 < δ := sub_pos.mpr hosc₀
  have hγ_sub_ne : γ_star - 1 ≠ 0 := (sub_pos.mpr hgamma_gt1).ne'
  have hiter : ∀ m : ℕ, c + γ_star ^ m * δ ≤ levelOscillation N f 0 1 (k₀ + m) := by
    intro m
    induction m with
    | zero => dsimp [δ]; ring_nf; exact le_rfl
    | succ m ih =>
      have hstep := levelOscillation_succ_ge_of_sign_weights (ε := fun _ ↦ 1) hN hy0 hyN hf
        (fun _ ↦ by norm_num)
        (fun i {u} hu ↦ by
          have hu01 : u ∈ Icc (0 : ℝ) 1 :=
            Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg N))
              ((div_le_one (Nat.cast_pos.mpr hN1)).mpr
                (by exact_mod_cast (i.isLt : i.val + 1 ≤ N))) hu
          rw [one_mul, abs_of_pos (hS_pos u hu01)])
        (zero_lt_one.trans hgamma_gt1).le hgamma_lip.1.le hγ_inf_le hgamma_lip.2 (k₀ + m)
      rw [hCh0, abs_zero, add_zero, Nat.add_assoc] at hstep
      have hc_id : γ_star * c - lam' * M_f = c := by dsimp [c]; field_simp [hγ_sub_ne]; ring
      have hpow : c + γ_star ^ (m + 1) * δ =
          γ_star * (c + γ_star ^ m * δ) - lam' * M_f := by
        rw [pow_succ']; linarith [hc_id]
      have hmul : γ_star * (c + γ_star ^ m * δ) ≤
          γ_star * levelOscillation N f 0 1 (k₀ + m) :=
        mul_le_mul_of_nonneg_left ih (zero_lt_one.trans hgamma_gt1).le
      dsimp [γ_star, M_f] at *
      linarith
  have hosc_inf : Tendsto (levelOscillation N f 0 1) atTop atTop := by
    have hsub_tend : Tendsto (fun m : ℕ ↦ c + γ_star ^ m * δ) atTop atTop := by
      change Tendsto (fun m : ℕ ↦ c + sumFunctionInf S N ^ m * δ) atTop atTop
      exact Filter.Tendsto.add_atTop tendsto_const_nhds
        ((tendsto_pow_atTop_atTop_of_one_lt hgamma_gt1).atTop_mul_const hδ_pos)
    refine Filter.tendsto_atTop.mpr fun b ↦ ?_
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hsub_tend.eventually (eventually_ge_atTop b))
    refine Filter.eventually_atTop.mpr ⟨k₀ + m₀, fun n hn ↦ ?_⟩
    have hm := hm₀ (n - k₀) (by omega)
    have hidx : k₀ + (n - k₀) = n := Nat.add_sub_cancel' (by omega)
    have hle := hiter (n - k₀)
    rw [hidx] at hle
    exact hm.trans hle
  have hρ_gt1 : 1 < verticalSpectralRadius S N :=
    hgamma_gt1.trans_le (sumFunctionInf_le_verticalSpectralRadius hN hS hS_pos)
  exact (coordBoxDim_graphOn_eq_of_normalized hN hy0 hyN hS hS_pos hf).1 ⟨hosc_inf, hρ_gt1⟩

/-- Theorem 4.10 specialized to $\lambda' = \lambda_S$ (the Lipschitz
constant of $S$ on $[0, 1]$). -/
theorem coordBoxDim_graphOn_eq_of_sumFunctionInf_gt_one_lipS {N : ℕ} (hN : 2 ≤ N)
    {y : Fin (N + 1) → ℝ} (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0) {S f : ℝ → ℝ} {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam) (hS_pos : IsPositiveOnIcc S 0 1)
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f)
    (hgamma_gt1 : 1 < sumFunctionInf S N)
    {k₀ : ℕ}
    (hosc₀ : lam * sSup ((fun x : ℝ ↦ |f x|) '' Icc 0 1) / (sumFunctionInf S N - 1) <
      levelOscillation N f 0 1 k₀) :
    coordLowerBoxDim (graphOn 0 1 f) = 1 + Real.log (verticalSpectralRadius S N) / Real.log N ∧
    coordUpperBoxDim (graphOn 0 1 f) = 1 + Real.log (verticalSpectralRadius S N) / Real.log N :=
  coordBoxDim_graphOn_eq_of_sumFunctionInf_gt_one hN hy0 hyN hS hS_pos
    (isLipschitzOnIcc_sumFunction_of_isLipschitzOnIcc hN hS) hf hgamma_gt1 hosc₀

private lemma eqOn_zero_of_isGeneralizedAffineFIF_zero_nodes {N : ℕ} (hN : 2 ≤ N)
    {y : Fin (N + 1) → ℝ} (hy_zero : ∀ k : Fin (N + 1), y k = 0) {S f : ℝ → ℝ} {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam) (hS_vc : IsVerticallyContractiveOnIcc S 0 1)
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f) :
    EqOn f (fun _ ↦ 0) (Icc (0 : ℝ) 1) := by
  have : NeZero N := ⟨by omega⟩
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx : StrictMono (uniformGrid N) := strictMono_uniformGrid hN
  have h0 : uniformGrid N 0 = 0 := by simp [uniformGrid_apply]
  have h1 : uniformGrid N (Fin.last N) = 1 := by
    simp only [uniformGrid_apply, Fin.val_last]; exact div_self hN_ne
  have hzero_fif : IsGeneralizedAffineFIF (uniformGrid N) y S (fun _ ↦ 0) := by
    refine ⟨continuousOn_const, fun k ↦ (hy_zero k).symm, fun i u hu ↦ ?_⟩
    have hu' : Dynamics.fifSubMap (uniformGrid N) i u ∈
        Icc (uniformGrid N i.castSucc) (uniformGrid N i.succ) := by
      rw [h0, h1] at hu
      have hm := fifSubMap_uniformGrid_mem_Icc (by omega) i hu
      simpa [uniformGrid_apply, Fin.val_castSucc, Fin.val_succ] using hm
    have hh0 : piecewiseLinearInterp (uniformGrid N) y
        (Dynamics.fifSubMap (uniformGrid N) i u) = 0 := by
      rw [piecewiseLinearInterp_eq_segmentInterp hx i hu', segmentInterp_apply,
        hy_zero i.castSucc, hy_zero i.succ]
      simp
    have hb0 : Dynamics.fifBoundaryInterp (uniformGrid N) y u = 0 := by
      rw [Dynamics.fifBoundaryInterp_apply, hy_zero 0, hy_zero (Fin.last N)]; simp
    simp [generalizedAffineMap_apply, hh0, hb0]
  have hS_cont' : ContinuousOn S (Icc (uniformGrid N 0) (uniformGrid N (Fin.last N))) := by
    rw [h0, h1]; exact hS.continuousOn
  have hS_vc' : IsVerticallyContractiveOnIcc S (uniformGrid N 0) (uniformGrid N (Fin.last N)) := by
    rw [h0, h1]; exact hS_vc
  have heq := (eqOn_generalizedAffineFIF_of_isGeneralizedAffineFIF hx hS_cont' hS_vc' hf).trans
    (eqOn_generalizedAffineFIF_of_isGeneralizedAffineFIF hx hS_cont' hS_vc' hzero_fif).symm
  rwa [h0, h1] at heq

private lemma levelOscillation_succ_le_const_sum_add {N : ℕ} (hN : 2 ≤ N)
    {y : Fin (N + 1) → ℝ} (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0) {S f : ℝ → ℝ} {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam)
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f) {gamma0 : ℝ}
    (hconst : ∀ x ∈ Icc (0 : ℝ) 1, sumFunction S N x = gamma0) :
    ∃ beta ≥ 0, ∀ k : ℕ,
      levelOscillation N f 0 1 (k + 1) ≤ gamma0 * levelOscillation N f 0 1 k + beta := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  obtain ⟨beta, hbeta_nn, hbeta⟩ := oscillationOn_sub_abs_mul_le hN hy0 hyN hS hf
  refine ⟨beta, hbeta_nn, fun k ↦ ?_⟩
  have hcell : ∀ j : Fin (N ^ k),
      ∑ i : Fin N, oscillationOn f (dyadicSubinterval N k i j) ≤
        gamma0 * oscillationOn f (unitSubinterval N k j) + beta * (N : ℝ) ^ (-(k : ℤ)) := fun j ↦ by
    let x_j : ℝ := ((j : ℝ) + 1 / 2) / (N : ℝ) ^ k
    have hx_j_mem : x_j ∈ unitSubinterval N k j := by
      rw [unitSubinterval_def, subinterval_def, mem_Icc]
      simp only [zero_add, sub_zero, mul_one]
      have hpow_pos : (0 : ℝ) < (N : ℝ) ^ k := pow_pos hN_pos k
      exact ⟨div_le_div_of_nonneg_right (by linarith) hpow_pos.le,
        div_le_div_of_nonneg_right (by linarith) hpow_pos.le⟩
    have hx_j_01 : x_j ∈ Icc (0 : ℝ) 1 := unitSubinterval_subset_Icc hN1 k j hx_j_mem
    have hterm : ∀ i : Fin N,
        oscillationOn f (dyadicSubinterval N k i j) ≤
          |S (Dynamics.fifSubMap (uniformGrid N) i x_j)| *
            oscillationOn f (unitSubinterval N k j) +
            beta * (N : ℝ) ^ (-(k + 1 : ℤ)) := fun i ↦ by
      have ht_mem : Dynamics.fifSubMap (uniformGrid N) i x_j ∈ dyadicSubinterval N k i j := by
        rw [← image_fifSubMap_unitSubinterval hN k i j]; exact ⟨x_j, hx_j_mem, rfl⟩
      have h1 := oscillationOn_dyadicSubinterval_sub_le hN hbeta k i j ht_mem
      linarith [(abs_le.mp h1).2]
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← sumFunction_apply, hconst x_j hx_j_01,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    have hz : -(k + 1 : ℤ) = (-1 : ℤ) + (-(k : ℤ)) := by ring
    rw [hz, zpow_add₀ hN_ne, zpow_neg_one]; field_simp [hN_ne]
  rw [← sum_oscillationOn_dyadicSubinterval_eq_levelOscillation hN1 f k]
  refine (Finset.sum_le_sum fun j _ ↦ hcell j).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, levelOscillation_def]
  simp only [unitSubinterval_def]
  congr 1
  rw [Nat.cast_pow, ← zpow_natCast]
  calc
    (N : ℝ) ^ (k : ℤ) * (beta * (N : ℝ) ^ (-(k : ℤ))) =
        beta * ((N : ℝ) ^ (k : ℤ) * (N : ℝ) ^ (-(k : ℤ))) := by ring
    _ = beta := by rw [← zpow_add₀ hN_ne, add_neg_cancel, zpow_zero, mul_one]

/-- Remark 4.13 auxiliary form: when $S$ is steady on $[0, 1]$ (`IsSteadyOnIcc S N`) and
$\gamma(x) \equiv \gamma_0$ on $[0, 1]$, $\dim_B \Gamma f = 1 + \frac{\log \gamma_0}{\log N}$
if $\gamma_0 > 1$ and $\lim_{p \to \infty} O_p(f, [0, 1]) = \infty$, and $\dim_B \Gamma f = 1$
otherwise. -/
private theorem coordBoxDim_graphOn_eq_of_isSteadyOnIcc_of_sumFunction_const_of_tendsto {N : ℕ}
    (hN : 2 ≤ N) {y : Fin (N + 1) → ℝ} (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0)
    {S f : ℝ → ℝ} {lam : ℝ} (hS : IsLipschitzOnIcc S 0 1 lam) (hS_steady : IsSteadyOnIcc S N)
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f) {gamma0 : ℝ}
    (hconst : ∀ x ∈ Icc (0 : ℝ) 1, sumFunction S N x = gamma0) :
    ((1 < gamma0 ∧ Tendsto (levelOscillation N f 0 1) atTop atTop) →
      coordLowerBoxDim (graphOn 0 1 f) = 1 + Real.log gamma0 / Real.log N ∧
      coordUpperBoxDim (graphOn 0 1 f) = 1 + Real.log gamma0 / Real.log N) ∧
    (¬ (1 < gamma0 ∧ Tendsto (levelOscillation N f 0 1) atTop atTop) →
      coordLowerBoxDim (graphOn 0 1 f) = 1 ∧ coordUpperBoxDim (graphOn 0 1 f) = 1) := by
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hf_cont := continuousOn_Icc_of_isGeneralizedAffineFIF_uniformGrid hN hf
  have hbdd_gr : Bornology.IsBounded (graphOn 0 1 f) :=
    (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hf_cont)).isBounded
  have hne_gr : (graphOn 0 1 f).Nonempty := ⟨(0, f 0), 0, left_mem_Icc.mpr zero_le_one, rfl⟩
  have hγ_nn : 0 ≤ gamma0 := by
    rw [← hconst 0 (left_mem_Icc.mpr zero_le_one), sumFunction_apply]
    exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  obtain ⟨beta, hbeta_nn, hup_rec⟩ :=
    levelOscillation_succ_le_const_sum_add hN hy0 hyN hS hf hconst
  obtain ⟨M_osc, hM_osc⟩ := log_levelOscillation_div_bounded' hN hf_cont
  have hlow1 : 1 ≤ coordLowerBoxDim (graphOn 0 1 f) :=
    one_le_coordLowerBoxDim_graphOn zero_lt_one hf_cont
  have hmid := coordLowerBoxDim_le_coordUpperBoxDim hbdd_gr hne_gr
  refine ⟨?_, ?_⟩
  · rintro ⟨hγ_gt1, hosc_inf⟩
    have hsub_ne : gamma0 - 1 ≠ 0 := (sub_pos.mpr hγ_gt1).ne'
    have hup_iter : ∀ k : ℕ, levelOscillation N f 0 1 k ≤
        gamma0 ^ k * (levelOscillation N f 0 1 0 + beta / (gamma0 - 1)) -
          beta / (gamma0 - 1) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hrem : gamma0 * (beta / (gamma0 - 1)) - beta = beta / (gamma0 - 1) := by
          field_simp [hsub_ne]; ring
        have hmul := mul_le_mul_of_nonneg_left ih hγ_nn
        rw [mul_sub, ← mul_assoc, ← pow_succ'] at hmul
        linarith [hup_rec k]
    have hup_dim : coordUpperBoxDim (graphOn 0 1 f) ≤ 1 + Real.log gamma0 / Real.log N := by
      let C₀ : ℝ := levelOscillation N f 0 1 0 + beta / (gamma0 - 1) + 1
      have hC₀_pos : 0 < C₀ := by
        dsimp [C₀]
        linarith [levelOscillation_nonneg N f 0 1 0, div_nonneg hbeta_nn (sub_pos.mpr hγ_gt1).le]
      have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
          (fun k : ℕ ↦ Real.log (levelOscillation N f 0 1 (k + 1) + 1) /
            (((k + 1 : ℕ) : ℝ) * Real.log N)) :=
        IsBoundedUnder.isCoboundedUnder_le ⟨0, eventually_map.mpr (Eventually.of_forall fun k ↦
          div_nonneg (Real.log_nonneg (by linarith [levelOscillation_nonneg N f 0 1 (k + 1)]))
            (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hlogN_pos).le)⟩
      let ub : ℕ → ℝ := fun k ↦
        Real.log C₀ / (((k + 1 : ℕ) : ℝ) * Real.log N) + Real.log gamma0 / Real.log N
      have hub_tend : Tendsto ub atTop (𝓝 (Real.log gamma0 / Real.log N)) := by
        change Tendsto (fun k : ℕ ↦
          Real.log C₀ / (((k + 1 : ℕ) : ℝ) * Real.log N) + Real.log gamma0 / Real.log N)
          atTop (𝓝 (Real.log gamma0 / Real.log N))
        simpa only [Function.comp_def, zero_add] using
          (tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const
              hlogN_pos)).add tendsto_const_nhds
      have hub_bdd : IsBoundedUnder (· ≤ ·) atTop ub :=
        ⟨Real.log gamma0 / Real.log N + 1,
          eventually_map.mpr (((tendsto_order.1 hub_tend).2 _ (by linarith)).mono fun _ h ↦ h.le)⟩
      have hlim_le : limsup (fun k : ℕ ↦ Real.log (levelOscillation N f 0 1 (k + 1) + 1) /
          (((k + 1 : ℕ) : ℝ) * Real.log N)) atTop ≤ Real.log gamma0 / Real.log N := by
        have h1 := limsup_le_limsup (Eventually.of_forall fun k ↦ by
          have hden_pos : 0 < ((k + 1 : ℕ) : ℝ) * Real.log N :=
            mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hlogN_pos
          have hpow1 : (1 : ℝ) ≤ gamma0 ^ (k + 1) := one_le_pow₀ hγ_gt1.le
          have hc_nn : 0 ≤ beta / (gamma0 - 1) := div_nonneg hbeta_nn (sub_pos.mpr hγ_gt1).le
          have harg : levelOscillation N f 0 1 (k + 1) + 1 ≤ gamma0 ^ (k + 1) * C₀ := by
            dsimp [C₀]; nlinarith [hup_iter (k + 1)]
          have hlog_le := Real.log_le_log
            (by linarith [levelOscillation_nonneg N f 0 1 (k + 1)]) harg
          rw [Real.log_mul (pow_pos (zero_lt_one.trans hγ_gt1) (k + 1)).ne' hC₀_pos.ne',
            Real.log_pow] at hlog_le
          refine (div_le_div_of_nonneg_right hlog_le hden_pos.le).trans_eq ?_
          have hne_k1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          dsimp [ub]; field_simp [hne_k1, hlogN_pos.ne']; ring) hcobdd hub_bdd
        rwa [hub_tend.limsup_eq] at h1
      linarith [upperBoxDim_graphOn_le_limsup_levelOscillation hN hf_cont]
    have hlow_dim : 1 + Real.log gamma0 / Real.log N ≤ coordLowerBoxDim (graphOn 0 1 f) := by
      classical
      let ε : Fin N → ℝ := fun i ↦
        if ∀ u ∈ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)), 0 ≤ S u then 1 else -1
      have hε_abs : ∀ i : Fin N, |ε i| = 1 := fun i ↦ by dsimp [ε]; split_ifs <;> norm_num
      have hε_mul : ∀ (i : Fin N) {u : ℝ},
          u ∈ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) → ε i * S u = |S u| :=
        fun i {u} hu ↦ by
          dsimp [ε]; split_ifs with hpos
          · rw [one_mul, abs_of_nonneg (hpos u hu)]
          · rcases hS_steady i with hp | hn
            · exact absurd hp hpos
            · rw [neg_one_mul, abs_of_nonpos (hn u hu)]
      let C_h : ℝ := ∑ i : Fin N, ε i * (y i.succ - y i.castSucc)
      let c : ℝ := |C_h| / (gamma0 - 1)
      obtain ⟨k₀, hk₀_gt⟩ := Filter.eventually_atTop.mp
        (hosc_inf.eventually (eventually_gt_atTop (c + 1)))
      have hk₀ : c < levelOscillation N f 0 1 k₀ := by linarith [hk₀_gt k₀ le_rfl]
      let δ : ℝ := levelOscillation N f 0 1 k₀ - c
      have hδ_pos : 0 < δ := sub_pos.mpr hk₀
      have hiter : ∀ m : ℕ, c + gamma0 ^ m * δ ≤ levelOscillation N f 0 1 (k₀ + m) := by
        intro m
        induction m with
        | zero => dsimp [δ]; ring_nf; exact le_rfl
        | succ m ih =>
          have hstep := levelOscillation_succ_ge_of_sign_weights hN hy0 hyN hf
            hε_abs hε_mul hγ_nn le_rfl
            (fun x hx01 ↦ (hconst x hx01).ge)
            (fun x' hx' x'' hx'' ↦ by rw [hconst x' hx', hconst x'' hx'']; simp) (k₀ + m)
          rw [zero_mul, zero_add, Nat.add_assoc] at hstep
          have hc_id : gamma0 * c - |C_h| = c := by dsimp [c]; field_simp [hsub_ne]; ring
          have hpow : c + gamma0 ^ (m + 1) * δ =
              gamma0 * (c + gamma0 ^ m * δ) - |C_h| := by
            rw [pow_succ']; linarith [hc_id]
          have hmul : gamma0 * (c + gamma0 ^ m * δ) ≤
              gamma0 * levelOscillation N f 0 1 (k₀ + m) :=
            mul_le_mul_of_nonneg_left ih hγ_nn
          dsimp [C_h] at *
          linarith
      let d : ℕ := k₀
      set a : ℕ → ℝ := fun n ↦
        Real.log (levelOscillation N f 0 1 (n + 1) + 1) / (((n + 1 : ℕ) : ℝ) * Real.log N)
      refine (lowerBoxDim_graphOn_ge_liminf_levelOscillation hN hf_cont).trans' ?_
      rw [liminf_nat_shift_clean hM_osc d]
      have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ a (n + d)) :=
        IsBoundedUnder.isCoboundedUnder_ge
          ⟨M_osc, eventually_map.mpr (Eventually.of_forall fun n ↦ (hM_osc (n + d)).2)⟩
      let lb : ℕ → ℝ := fun n : ℕ ↦
        (((n + 1 : ℕ) : ℝ) * Real.log gamma0 + Real.log δ) /
          (((n + d + 1 : ℕ) : ℝ) * Real.log N)
      have hlb_tend : Tendsto lb atTop (𝓝 (Real.log gamma0 / Real.log N)) := by
        have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / ((n + d + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
          have hrew : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / ((n + d + 1 : ℕ) : ℝ)) =
              fun n : ℕ ↦ 1 - (d : ℝ) / ((n + d + 1 : ℕ) : ℝ) := by
            ext n
            have hden : (n : ℝ) + (d : ℝ) + 1 ≠ 0 := by
              exact_mod_cast Nat.succ_ne_zero (n + d)
            push_cast; field_simp [hden]; ring
          rw [hrew]
          simpa only [Function.comp_def, Nat.add_assoc, sub_zero] using
            (tendsto_const_nhds (x := (1 : ℝ))).sub
              ((tendsto_const_nhds (x := (d : ℝ))).div_atTop
                (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (d + 1))))
        have h2 : Tendsto (fun n : ℕ ↦ Real.log δ / (((n + d + 1 : ℕ) : ℝ) * Real.log N))
            atTop (𝓝 0) :=
          (tendsto_const_nhds (x := Real.log δ)).div_atTop
            ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (d + 1))).atTop_mul_const
              hlogN_pos)
        have h3 := (h1.mul (tendsto_const_nhds (x := Real.log gamma0 / Real.log N))).add h2
        rw [one_mul, add_zero] at h3
        refine h3.congr fun n ↦ ?_
        dsimp [lb]
        have hden : ((n + d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        field_simp [hden, hlogN_pos.ne']
      have hlb_le : ∀ n : ℕ, lb n ≤ a (n + d) := fun n ↦ by
        dsimp [lb, d, a]
        have hidx : n + k₀ + 1 = k₀ + (n + 1) := by omega
        rw [hidx]
        have hden_pos : 0 < ((k₀ + (n + 1) : ℕ) : ℝ) * Real.log N :=
          mul_pos (Nat.cast_pos.mpr (by omega)) hlogN_pos
        refine div_le_div_of_nonneg_right ?_ hden_pos.le
        have hc_nn : 0 ≤ c := div_nonneg (abs_nonneg _) (sub_pos.mpr hγ_gt1).le
        have hpos1 : 0 < gamma0 ^ (n + 1) * δ :=
          mul_pos (pow_pos (zero_lt_one.trans hγ_gt1) (n + 1)) hδ_pos
        rw [← Real.log_pow,
          ← Real.log_mul (pow_pos (zero_lt_one.trans hγ_gt1) (n + 1)).ne' hδ_pos.ne']
        exact Real.log_le_log hpos1 (by linarith [hiter (n + 1)])
      have hle_liminf : Real.log gamma0 / Real.log N ≤ liminf (fun n : ℕ ↦ a (n + d)) atTop := by
        refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
        refine le_liminf_of_le hcobdd ?_
        exact (((tendsto_order.1 hlb_tend).1 y hy).mono fun n hn ↦ hn.le.trans (hlb_le n))
      dsimp [a] at hle_liminf
      linarith
    exact ⟨le_antisymm (hmid.trans hup_dim) hlow_dim,
      le_antisymm hup_dim (hlow_dim.trans hmid)⟩
  · intro hnot
    have hup1 : coordUpperBoxDim (graphOn 0 1 f) ≤ 1 := by
      by_cases hosc_inf : Tendsto (levelOscillation N f 0 1) atTop atTop
      · have hγ_le1 : gamma0 ≤ 1 := by
          by_contra hgt; exact hnot ⟨lt_of_not_ge hgt, hosc_inf⟩
        have hiter1 : ∀ k : ℕ,
            levelOscillation N f 0 1 k ≤ levelOscillation N f 0 1 0 + (k : ℝ) * beta := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have hstep := hup_rec k
            have hosc_nn := levelOscillation_nonneg N f 0 1 k
            push_cast; nlinarith
        have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
            (fun k : ℕ ↦ Real.log (levelOscillation N f 0 1 (k + 1) + 1) /
              (((k + 1 : ℕ) : ℝ) * Real.log N)) :=
          IsBoundedUnder.isCoboundedUnder_le ⟨0, eventually_map.mpr (Eventually.of_forall fun k ↦
            div_nonneg (Real.log_nonneg (by linarith [levelOscillation_nonneg N f 0 1 (k + 1)]))
              (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hlogN_pos).le)⟩
        let C₁ : ℝ := levelOscillation N f 0 1 0 + beta + 1
        have hC₁_pos : 0 < C₁ := by dsimp [C₁]; linarith [levelOscillation_nonneg N f 0 1 0]
        let ub : ℕ → ℝ := fun k ↦
          Real.log C₁ / (((k + 1 : ℕ) : ℝ) * Real.log N) +
            (Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) / Real.log N
        have hub_tend : Tendsto ub atTop (𝓝 0) := by
          change Tendsto (fun k : ℕ ↦
            Real.log C₁ / (((k + 1 : ℕ) : ℝ) * Real.log N) +
              (Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) / Real.log N) atTop (𝓝 0)
          have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
            simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
          simpa only [Function.comp_def, add_zero, zero_div] using
            (tendsto_const_nhds.div_atTop
              ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const
                hlogN_pos)).add
              ((hlog_div.comp
                (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).div_const _)
        have hub_bdd : IsBoundedUnder (· ≤ ·) atTop ub :=
          ⟨1, eventually_map.mpr (((tendsto_order.1 hub_tend).2 1 zero_lt_one).mono fun _ h ↦ h.le)⟩
        have hlim_le : limsup (fun k : ℕ ↦ Real.log (levelOscillation N f 0 1 (k + 1) + 1) /
            (((k + 1 : ℕ) : ℝ) * Real.log N)) atTop ≤ 0 := by
          have h1 := limsup_le_limsup (Eventually.of_forall fun k ↦ by
            have hden_pos : 0 < ((k + 1 : ℕ) : ℝ) * Real.log N :=
              mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hlogN_pos
            have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
            have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
            have hO0_nn := levelOscillation_nonneg N f 0 1 0
            have harg : levelOscillation N f 0 1 (k + 1) + 1 ≤
                ((k + 1 : ℕ) : ℝ) * C₁ := by
              dsimp [C₁]; nlinarith [hiter1 (k + 1)]
            have hlog_le := Real.log_le_log
              (by linarith [levelOscillation_nonneg N f 0 1 (k + 1)]) harg
            rw [Real.log_mul hk1_pos.ne' hC₁_pos.ne'] at hlog_le
            refine (div_le_div_of_nonneg_right hlog_le hden_pos.le).trans_eq ?_
            dsimp [ub]; rw [add_div, div_div]; ring) hcobdd hub_bdd
          rwa [hub_tend.limsup_eq] at h1
        linarith [upperBoxDim_graphOn_le_limsup_levelOscillation hN hf_cont]
      · exact upperBoxDim_graphOn_le_one_of_not_tendsto_levelOscillation hN hf_cont hosc_inf
    exact ⟨le_antisymm (hmid.trans hup1) hlow1, le_antisymm hup1 (hlow1.trans hmid)⟩

private lemma tendsto_levelOscillation_of_isSteadyOnIcc_of_sumFunction_const {N : ℕ}
    (hN : 2 ≤ N) {y : Fin (N + 1) → ℝ} (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0) {S f : ℝ → ℝ}
    (hS_steady : IsSteadyOnIcc S N) (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f)
    {gamma0 : ℝ} (hconst : ∀ x ∈ Icc (0 : ℝ) 1, sumFunction S N x = gamma0)
    (hγ_gt1 : 1 < gamma0) (hne : ∃ k : Fin (N + 1), y k ≠ 0) :
    Tendsto (levelOscillation N f 0 1) atTop atTop := by
  classical
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hx : StrictMono (uniformGrid N) := strictMono_uniformGrid hN
  have h0 : uniformGrid N 0 = 0 := by simp [uniformGrid_apply]
  have h1 : uniformGrid N (Fin.last N) = 1 := by
    simp only [uniformGrid_apply, Fin.val_last]; exact div_self hN_ne
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) := by have h := hf.1; rwa [h0, h1] at h
  let ε : Fin N → ℝ := fun i ↦
    if ∀ u ∈ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)), 0 ≤ S u then 1 else -1
  have hε_abs : ∀ i : Fin N, |ε i| = 1 := fun i ↦ by dsimp [ε]; split_ifs <;> norm_num
  have hε_le_one : ∀ i : Fin N, ε i ≤ 1 := fun i ↦ (abs_le.mp (hε_abs i).le).2
  have hε_mul : ∀ (i : Fin N) {u : ℝ},
      u ∈ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) → ε i * S u = |S u| :=
    fun i {u} hu ↦ by
      dsimp [ε]; split_ifs with hpos
      · rw [one_mul, abs_of_nonneg (hpos u hu)]
      · rcases hS_steady i with hp | hn
        · exact absurd hp hpos
        · rw [neg_one_mul, abs_of_nonpos (hn u hu)]
  let E_ε : ℝ := ∑ i : Fin N, ε i
  have hE_le : E_ε ≤ (N : ℝ) := by
    simpa [E_ε] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hε_le_one i
  have hden_pos : 0 < gamma0 - E_ε / (N : ℝ) := by
    have : E_ε / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hE_le
    linarith
  let A : ℝ := ∑ i : Fin N, ε i * y i.castSucc
  let B : ℝ := ∑ i : Fin N, ε i * y i.succ
  let c₀ : ℝ := (A - B) / (gamma0 - E_ε / (N : ℝ))
  let g : ℝ → ℝ := fun x ↦ f x - c₀ * x
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    hf_cont.sub (continuousOn_const.mul continuousOn_id)
  have hsum_f : ∀ x ∈ Icc (0 : ℝ) 1,
      ∑ i : Fin N, ε i * f (Dynamics.fifSubMap (uniformGrid N) i x) =
        gamma0 * f x + ((1 - x) * A + x * B) := fun x hx01 ↦ by
    have heval : ∀ i : Fin N,
        piecewiseLinearInterp (uniformGrid N) y (Dynamics.fifSubMap (uniformGrid N) i x) =
          (1 - x) * y i.castSucc + x * y i.succ := fun i ↦ by
      have hmem := fifSubMap_uniformGrid_mem_Icc hN1 i hx01
      have hmem' : Dynamics.fifSubMap (uniformGrid N) i x ∈
          Icc (uniformGrid N i.castSucc) (uniformGrid N i.succ) := by
        simpa [uniformGrid_apply, Fin.val_castSucc, Fin.val_succ] using hmem
      rw [piecewiseLinearInterp_eq_segmentInterp hx i hmem', segmentInterp_apply,
        fifSubMap_uniformGrid hN1, uniformGrid_apply, uniformGrid_apply]
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      field_simp [hN_ne]; ring
    have hterm : ∀ i : Fin N,
        ε i * f (Dynamics.fifSubMap (uniformGrid N) i x) =
          |S (Dynamics.fifSubMap (uniformGrid N) i x)| * f x +
            ((1 - x) * (ε i * y i.castSucc) + x * (ε i * y i.succ)) := fun i ↦ by
      have hm := fifSubMap_uniformGrid_mem_Icc hN1 i hx01
      have hrec := isGeneralizedAffineFIF_eq_on_Icc_of_normalized hN hy0 hyN hf i hm
      rw [Dynamics.fifSubInvMap_fifSubMap hx i x] at hrec
      calc ε i * f (Dynamics.fifSubMap (uniformGrid N) i x)
          = (ε i * S (Dynamics.fifSubMap (uniformGrid N) i x)) * f x +
              ε i * piecewiseLinearInterp (uniformGrid N) y
                (Dynamics.fifSubMap (uniformGrid N) i x) := by rw [hrec]; ring
        _ = |S (Dynamics.fifSubMap (uniformGrid N) i x)| * f x +
              ((1 - x) * (ε i * y i.castSucc) + x * (ε i * y i.succ)) := by
            rw [hε_mul i hm, heval i]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← sumFunction_apply,
      hconst x hx01, ← Finset.mul_sum]
    rfl
  have hg_diff : ∀ {x' x'' : ℝ}, x' ∈ Icc (0 : ℝ) 1 → x'' ∈ Icc (0 : ℝ) 1 →
      ∑ i : Fin N, ε i * (g (Dynamics.fifSubMap (uniformGrid N) i x') -
        g (Dynamics.fifSubMap (uniformGrid N) i x'')) = gamma0 * (g x' - g x'') := by
    intro x' x'' hx' hx''
    have hlin : ∀ i : Fin N,
        ε i * (g (Dynamics.fifSubMap (uniformGrid N) i x') -
          g (Dynamics.fifSubMap (uniformGrid N) i x'')) =
          ε i * f (Dynamics.fifSubMap (uniformGrid N) i x') -
          ε i * f (Dynamics.fifSubMap (uniformGrid N) i x'') -
          c₀ * ((x' - x'') / (N : ℝ)) * ε i := fun i ↦ by
      have hdiff_L : Dynamics.fifSubMap (uniformGrid N) i x' -
          Dynamics.fifSubMap (uniformGrid N) i x'' = (x' - x'') / (N : ℝ) := by
        simp only [fifSubMap_uniformGrid hN1]; ring
      dsimp [g]
      calc ε i * ((f (Dynamics.fifSubMap (uniformGrid N) i x') -
              c₀ * Dynamics.fifSubMap (uniformGrid N) i x') -
            (f (Dynamics.fifSubMap (uniformGrid N) i x'') -
              c₀ * Dynamics.fifSubMap (uniformGrid N) i x''))
          = ε i * f (Dynamics.fifSubMap (uniformGrid N) i x') -
            ε i * f (Dynamics.fifSubMap (uniformGrid N) i x'') -
            c₀ * (Dynamics.fifSubMap (uniformGrid N) i x' -
              Dynamics.fifSubMap (uniformGrid N) i x'') * ε i := by ring
        _ = ε i * f (Dynamics.fifSubMap (uniformGrid N) i x') -
            ε i * f (Dynamics.fifSubMap (uniformGrid N) i x'') -
            c₀ * ((x' - x'') / (N : ℝ)) * ε i := by rw [hdiff_L]
    simp_rw [hlin, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_f x' hx', hsum_f x'' hx'']
    have hc₀_mul : c₀ * (gamma0 - E_ε / (N : ℝ)) = A - B :=
      div_mul_cancel₀ _ hden_pos.ne'
    dsimp [g, E_ε] at *
    have hrew : (gamma0 * f x' + ((1 - x') * A + x' * B)) -
        (gamma0 * f x'' + ((1 - x'') * A + x'' * B)) -
        c₀ * ((x' - x'') / (N : ℝ)) * E_ε =
        gamma0 * (f x' - c₀ * x' - (f x'' - c₀ * x'')) +
          (x' - x'') * (c₀ * (gamma0 - E_ε / (N : ℝ)) - (A - B)) := by
      field_simp [hN_ne]; ring
    rw [hrew, hc₀_mul, sub_self, mul_zero, add_zero]
  have hcell_g : ∀ (p : ℕ) (j : Fin (N ^ p)),
      gamma0 * oscillationOn g (unitSubinterval N p j) ≤
        ∑ i : Fin N, oscillationOn g (dyadicSubinterval N p i j) := fun p j ↦ by
    have hI_sub := unitSubinterval_subset_Icc hN1 p j
    have hI_ne := unitSubinterval_nonempty hN1 p j
    have hγ_pos : 0 < gamma0 := zero_lt_one.trans hγ_gt1
    rw [oscillationOn_def, ← le_div_iff₀' hγ_pos]
    refine csSup_le (by obtain ⟨x0, hx0⟩ := hI_ne; exact ⟨0, x0, hx0, x0, hx0, by simp⟩) ?_
    rintro _ ⟨x', hx', x'', hx'', rfl⟩
    refine (le_div_iff₀' hγ_pos).mpr ?_
    calc gamma0 * |g x' - g x''|
        = |gamma0 * (g x' - g x'')| := by rw [abs_mul, abs_of_pos hγ_pos]
      _ = |∑ i : Fin N, ε i * (g (Dynamics.fifSubMap (uniformGrid N) i x') -
            g (Dynamics.fifSubMap (uniformGrid N) i x''))| := by
          rw [hg_diff (hI_sub hx') (hI_sub hx'')]
      _ ≤ ∑ i : Fin N, |ε i * (g (Dynamics.fifSubMap (uniformGrid N) i x') -
            g (Dynamics.fifSubMap (uniformGrid N) i x''))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin N, |g (Dynamics.fifSubMap (uniformGrid N) i x') -
            g (Dynamics.fifSubMap (uniformGrid N) i x'')| :=
          Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, hε_abs i, one_mul]
      _ ≤ ∑ i : Fin N, oscillationOn g (dyadicSubinterval N p i j) :=
          Finset.sum_le_sum fun i _ ↦ by
            have hbdd := bddAbove_oscillationSet_of_continuousOn'
              (hg_cont.mono (dyadicSubinterval_subset_Icc hN1 p i j))
            have hm1 : Dynamics.fifSubMap (uniformGrid N) i x' ∈ dyadicSubinterval N p i j := by
              rw [← image_fifSubMap_unitSubinterval hN p i j]; exact ⟨x', hx', rfl⟩
            have hm2 : Dynamics.fifSubMap (uniformGrid N) i x'' ∈ dyadicSubinterval N p i j := by
              rw [← image_fifSubMap_unitSubinterval hN p i j]; exact ⟨x'', hx'', rfl⟩
            rw [oscillationOn_def]
            exact le_csSup hbdd ⟨_, hm1, _, hm2, rfl⟩
  have hstep_g : ∀ p : ℕ,
      gamma0 * levelOscillation N g 0 1 p ≤ levelOscillation N g 0 1 (p + 1) := fun p ↦ by
    rw [levelOscillation_def, Finset.mul_sum,
      ← sum_oscillationOn_dyadicSubinterval_eq_levelOscillation hN1 g p]
    exact Finset.sum_le_sum fun j _ ↦ hcell_g p j
  have hpow_g : ∀ p : ℕ,
      gamma0 ^ p * levelOscillation N g 0 1 0 ≤ levelOscillation N g 0 1 p := fun p ↦ by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (zero_lt_one.trans hγ_gt1).le).trans (hstep_g p)
  have hg0_pos : 0 < levelOscillation N g 0 1 0 := by
    by_contra hnot_pos
    have hO0 : levelOscillation N g 0 1 0 = 0 :=
      le_antisymm (not_lt.mp hnot_pos) (levelOscillation_nonneg N g 0 1 0)
    rw [levelOscillation_def, ← Equiv.sum_comp (finCongr (pow_zero N)).symm,
      Fin.sum_univ_one] at hO0
    simp only [subinterval_def, finCongr_symm_apply, CharP.cast_eq_zero, pow_zero, div_one,
      zero_mul, add_zero, sub_zero, zero_add, one_mul] at hO0
    have hg_eq0 : ∀ x ∈ Icc (0 : ℝ) 1, g x = g 0 := fun x hx01 ↦ by
      have hle : |g x - g 0| ≤ oscillationOn g (Icc 0 1) := by
        rw [oscillationOn_def]
        exact le_csSup (bddAbove_oscillationSet_of_continuousOn' hg_cont)
          ⟨x, hx01, 0, left_mem_Icc.mpr zero_le_one, rfl⟩
      rw [hO0] at hle
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
    have hg0_val : g 0 = 0 := by
      have hf0 : f 0 = 0 := by simpa [h0, hy0] using hf.2.1 0
      simp [g, hf0]
    have hc0 : c₀ = 0 := by
      have hg1 := hg_eq0 1 (right_mem_Icc.mpr zero_le_one)
      have hf1 : f 1 = 0 := by have h := hf.2.1 (Fin.last N); rwa [h1, hyN] at h
      rw [hg0_val] at hg1
      dsimp [g] at hg1
      linarith
    obtain ⟨k₁, hyk₁⟩ := hne
    have hk₁_mem : uniformGrid N k₁ ∈ Icc (0 : ℝ) 1 := by
      rw [← h0, ← h1]
      exact ⟨hx.monotone (Fin.zero_le k₁), hx.monotone (Fin.le_last k₁)⟩
    have hgk₁ := hg_eq0 (uniformGrid N k₁) hk₁_mem
    rw [hg0_val] at hgk₁
    have hgk₁' : f (uniformGrid N k₁) - c₀ * uniformGrid N k₁ = 0 := hgk₁
    rw [hf.2.1 k₁, hc0, zero_mul, sub_zero] at hgk₁'
    exact hyk₁ hgk₁'
  have hcomp_gf :
      ∀ p : ℕ, levelOscillation N g 0 1 p ≤ levelOscillation N f 0 1 p + |c₀| := by
    intro p
    have hcell_gf : ∀ j : Fin (N ^ p),
        oscillationOn g (unitSubinterval N p j) ≤
          oscillationOn f (unitSubinterval N p j) +
            |c₀| * (N : ℝ) ^ (-(p : ℤ)) := fun j ↦ by
      have hI_sub := unitSubinterval_subset_Icc hN1 p j
      have hI_ne := unitSubinterval_nonempty hN1 p j
      have hI_comp : IsCompact (unitSubinterval N p j) := isCompact_subinterval N 0 1 p j
      rw [oscillationOn_def]
      refine csSup_le
        (by obtain ⟨x0, hx0⟩ := hI_ne; exact ⟨0, x0, hx0, x0, hx0, by simp⟩) ?_
      rintro _ ⟨x', hx', x'', hx'', rfl⟩
      have hfx : |f x' - f x''| ≤ oscillationOn f (unitSubinterval N p j) := by
        rw [oscillationOn_def]
        exact le_csSup (bddAbove_oscillationSet_of_continuousOn' (hf_cont.mono hI_sub))
          ⟨x', hx', x'', hx'', rfl⟩
      have hdist : |x' - x''| ≤ (N : ℝ) ^ (-(p : ℤ)) := by
        have hd := Metric.dist_le_diam_of_mem hI_comp.isBounded hx' hx''
        rwa [Real.dist_eq, diam_unitSubinterval hN1 p j] at hd
      calc |g x' - g x''|
          = |(f x' - f x'') - c₀ * (x' - x'')| := by dsimp [g]; ring_nf
        _ ≤ |f x' - f x''| + |c₀ * (x' - x'')| := abs_sub _ _
        _ = |f x' - f x''| + |c₀| * |x' - x''| := by rw [abs_mul]
        _ ≤ oscillationOn f (unitSubinterval N p j) + |c₀| * (N : ℝ) ^ (-(p : ℤ)) :=
            add_le_add hfx (mul_le_mul_of_nonneg_left hdist (abs_nonneg _))
    rw [levelOscillation_def, levelOscillation_def]
    simp only [unitSubinterval_def] at hcell_gf
    refine (Finset.sum_le_sum fun j _ ↦ hcell_gf j).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    rw [Nat.cast_pow, ← zpow_natCast]
    calc (N : ℝ) ^ (p : ℤ) * (|c₀| * (N : ℝ) ^ (-(p : ℤ)))
        = |c₀| * ((N : ℝ) ^ (p : ℤ) * (N : ℝ) ^ (-(p : ℤ))) := by ring
      _ = |c₀| := by rw [← zpow_add₀ hN_ne, add_neg_cancel, zpow_zero, mul_one]
  have hlow_tend :
      Tendsto (fun p : ℕ ↦ gamma0 ^ p * levelOscillation N g 0 1 0 - |c₀|) atTop atTop :=
    Filter.Tendsto.atTop_add
      ((tendsto_pow_atTop_atTop_of_one_lt hγ_gt1).atTop_mul_const hg0_pos) tendsto_const_nhds
  refine Filter.tendsto_atTop.mpr fun b ↦ ?_
  obtain ⟨p₀, hp₀⟩ :=
    Filter.eventually_atTop.mp (hlow_tend.eventually (eventually_ge_atTop b))
  refine Filter.eventually_atTop.mpr ⟨p₀, fun p hp ↦ ?_⟩
  linarith [hp₀ p hp, hpow_g p, hcomp_gf p]

/-- Remark 4.13: when $S$ is steady on $[0, 1]$ (`IsSteadyOnIcc S N`) and
$\gamma(x) \equiv \gamma_0$ on $[0, 1]$, Corollary 4.12 still holds:
$\dim_B \Gamma f = 1 + \frac{\log \gamma_0}{\log N}$ if $\gamma_0 > 1$ and the interpolation
points are not collinear ($\exists k, y_k \ne 0$), and $\dim_B \Gamma f = 1$ otherwise. -/
theorem coordBoxDim_graphOn_eq_of_isSteadyOnIcc_of_sumFunction_const {N : ℕ} (hN : 2 ≤ N)
    {y : Fin (N + 1) → ℝ} (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0)
    {S f : ℝ → ℝ} {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam) (hS_steady : IsSteadyOnIcc S N)
    (hS_vc : IsVerticallyContractiveOnIcc S 0 1)
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f) {gamma0 : ℝ}
    (hconst : ∀ x ∈ Icc (0 : ℝ) 1, sumFunction S N x = gamma0) :
    ((1 < gamma0 ∧ ∃ k : Fin (N + 1), y k ≠ 0) →
      coordLowerBoxDim (graphOn 0 1 f) = 1 + Real.log gamma0 / Real.log N ∧
      coordUpperBoxDim (graphOn 0 1 f) = 1 + Real.log gamma0 / Real.log N) ∧
    (¬ (1 < gamma0 ∧ ∃ k : Fin (N + 1), y k ≠ 0) →
      coordLowerBoxDim (graphOn 0 1 f) = 1 ∧ coordUpperBoxDim (graphOn 0 1 f) = 1) := by
  have hN1 : 1 ≤ N := by omega
  have hmain := coordBoxDim_graphOn_eq_of_isSteadyOnIcc_of_sumFunction_const_of_tendsto
    hN hy0 hyN hS hS_steady hf hconst
  refine ⟨?_, ?_⟩
  · rintro ⟨hγ_gt1, hne⟩
    exact hmain.1 ⟨hγ_gt1, tendsto_levelOscillation_of_isSteadyOnIcc_of_sumFunction_const
      hN hy0 hyN hS_steady hf hconst hγ_gt1 hne⟩
  · intro hnot
    by_cases hγ_gt1 : 1 < gamma0
    · have hy_zero : ∀ k : Fin (N + 1), y k = 0 := fun k ↦ by
        by_contra hyk; exact hnot ⟨hγ_gt1, ⟨k, hyk⟩⟩
      have hf0 := eqOn_zero_of_isGeneralizedAffineFIF_zero_nodes hN hy_zero hS hS_vc hf
      have hosc_zero : ∀ n : ℕ, levelOscillation N f 0 1 n = 0 := fun n ↦
        Finset.sum_eq_zero fun j _ ↦ by
          rw [oscillationOn_def]
          have hset : {d : ℝ | ∃ x' ∈ subinterval N 0 1 n j,
              ∃ x'' ∈ subinterval N 0 1 n j, |f x' - f x''| = d} = {0} :=
            Set.Subset.antisymm
              (fun d ⟨a, ha, b, hb, hd⟩ ↦ by
                have hsub := subinterval_subset_Icc' hN1 zero_le_one n j
                simp [← hd, hf0 (hsub ha), hf0 (hsub hb)])
              (Set.singleton_subset_iff.mpr (by
                obtain ⟨a, ha⟩ := subinterval_nonempty hN1 zero_le_one n j
                exact ⟨a, ha, a, ha, by simp⟩))
          rw [hset, csSup_singleton]
      have hnot_inf : ¬ Tendsto (levelOscillation N f 0 1) atTop atTop := fun hinf ↦ by
        obtain ⟨n, hn⟩ :=
          Filter.eventually_atTop.mp (hinf.eventually (eventually_gt_atTop (1 : ℝ)))
        linarith [hn n le_rfl, hosc_zero n]
      exact hmain.2 (fun h ↦ hnot_inf h.2)
    · exact hmain.2 (fun h ↦ hγ_gt1 h.1)

/-- Barnsley–Massopust nonnegative-scaling case noted in Remark 4.13: when
$S(x) \ge 0$ on $[0, 1]$ and $\gamma(x) \equiv \gamma_0$ on $[0, 1]$,
$\dim_B \Gamma f = 1 + \frac{\log \gamma_0}{\log N}$ if $\gamma_0 > 1$ and the interpolation
points are not collinear ($\exists k, y_k \ne 0$), and $\dim_B \Gamma f = 1$ otherwise. -/
theorem coordBoxDim_graphOn_eq_of_nonneg_of_sumFunction_const {N : ℕ} (hN : 2 ≤ N)
    {y : Fin (N + 1) → ℝ} (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0)
    {S f : ℝ → ℝ} {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam) (hS_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ S x)
    (hS_vc : IsVerticallyContractiveOnIcc S 0 1)
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f) {gamma0 : ℝ}
    (hconst : ∀ x ∈ Icc (0 : ℝ) 1, sumFunction S N x = gamma0) :
    ((1 < gamma0 ∧ ∃ k : Fin (N + 1), y k ≠ 0) →
      coordLowerBoxDim (graphOn 0 1 f) = 1 + Real.log gamma0 / Real.log N ∧
      coordUpperBoxDim (graphOn 0 1 f) = 1 + Real.log gamma0 / Real.log N) ∧
    (¬ (1 < gamma0 ∧ ∃ k : Fin (N + 1), y k ≠ 0) →
      coordLowerBoxDim (graphOn 0 1 f) = 1 ∧ coordUpperBoxDim (graphOn 0 1 f) = 1) := by
  have hN1 : 1 ≤ N := by omega
  have hpart :
      ∀ i : Fin N, Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) ⊆ Icc (0 : ℝ) 1 :=
    fun i ↦ Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg N))
      ((div_le_one (Nat.cast_pos.mpr hN1)).mpr (by exact_mod_cast (i.isLt : i.val + 1 ≤ N)))
  exact coordBoxDim_graphOn_eq_of_isSteadyOnIcc_of_sumFunction_const
    hN hy0 hyN hS (fun i ↦ Or.inl fun x hx_i ↦ hS_nn x (hpart i hx_i)) hS_vc hf hconst

/-- Corollary 4.12: assume `(A1)`–`(A6)` with $y_0 = y_N = 0$ and
$\gamma(x) \equiv \gamma_0$ on $[0, 1]$. If $\gamma_0 > 1$ and the interpolation points
$\{(k/N, y_k)\}_{k=0}^N$ are not collinear ($\exists k, y_k \ne 0$), then
$\dim_B \Gamma f = 1 + \frac{\log \gamma_0}{\log N}$; otherwise $\dim_B \Gamma f = 1$. -/
theorem coordBoxDim_graphOn_eq_of_sumFunction_const {N : ℕ} (hN : 2 ≤ N)
    {y : Fin (N + 1) → ℝ} (hy0 : y 0 = 0) (hyN : y (Fin.last N) = 0) {S f : ℝ → ℝ} {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam) (hS_pos : IsPositiveOnIcc S 0 1)
    (hS_vc : IsVerticallyContractiveOnIcc S 0 1)
    (hf : IsGeneralizedAffineFIF (uniformGrid N) y S f) {gamma0 : ℝ}
    (hconst : ∀ x ∈ Icc (0 : ℝ) 1, sumFunction S N x = gamma0) :
    ((1 < gamma0 ∧ ∃ k : Fin (N + 1), y k ≠ 0) →
      coordLowerBoxDim (graphOn 0 1 f) = 1 + Real.log gamma0 / Real.log N ∧
      coordUpperBoxDim (graphOn 0 1 f) = 1 + Real.log gamma0 / Real.log N) ∧
    (¬ (1 < gamma0 ∧ ∃ k : Fin (N + 1), y k ≠ 0) →
      coordLowerBoxDim (graphOn 0 1 f) = 1 ∧ coordUpperBoxDim (graphOn 0 1 f) = 1) :=
  coordBoxDim_graphOn_eq_of_nonneg_of_sumFunction_const
    hN hy0 hyN hS (fun x hx ↦ (hS_pos x hx).le) hS_vc hf hconst

/-- Joint-hypothesis non-vacuity witness for Remark 4.13
(`coordBoxDim_graphOn_eq_of_isSteadyOnIcc_of_sumFunction_const`) with a genuinely sign-changing
steady vertical scaling function ($S \le 0$ on $[0, 1/3]$, $S \ge 0$ on $[1/3, 1]$) and constant
sum $\gamma(x) \equiv 3 / 2 > 1$. -/
example :
    ∃ (f : ℝ → ℝ),
      IsGeneralizedAffineFIF (uniformGrid 3) ![0, 1, 1, 0]
        (fun x ↦ min ((3 / 4 : ℝ) * (3 * x - 1)) (3 / 4)) f ∧
      coordLowerBoxDim (graphOn 0 1 f) = 1 + Real.log (3 / 2) / Real.log (3 : ℕ) ∧
      coordUpperBoxDim (graphOn 0 1 f) = 1 + Real.log (3 / 2) / Real.log (3 : ℕ) := by
  let S : ℝ → ℝ := fun x ↦ min ((3 / 4 : ℝ) * (3 * x - 1)) (3 / 4)
  let y : Fin 4 → ℝ := ![0, 1, 1, 0]
  have hS : IsLipschitzOnIcc S 0 1 (9 / 4) := by
    refine ⟨by norm_num, fun u _ v _ ↦ ?_⟩
    dsimp [S]
    have hlin :
        |(3 / 4 : ℝ) * (3 * u - 1) - (3 / 4 : ℝ) * (3 * v - 1)| = (9 / 4 : ℝ) * |u - v| := by
      have hfac :
          (3 / 4 : ℝ) * (3 * u - 1) - (3 / 4 : ℝ) * (3 * v - 1) = (9 / 4 : ℝ) * (u - v) := by
        ring
      rw [hfac, abs_mul, abs_of_pos (by norm_num)]
    rw [← hlin, abs_le]
    rcases le_total ((3 / 4 : ℝ) * (3 * u - 1)) (3 / 4) with hu | hu <;>
      rcases le_total ((3 / 4 : ℝ) * (3 * v - 1)) (3 / 4) with hv | hv <;>
      simp only [min_eq_left, min_eq_right, hu, hv] <;>
      constructor <;>
      linarith [neg_abs_le ((3 / 4 : ℝ) * (3 * u - 1) - (3 / 4 : ℝ) * (3 * v - 1)),
        le_abs_self ((3 / 4 : ℝ) * (3 * u - 1) - (3 / 4 : ℝ) * (3 * v - 1))]
  have hS_vc : IsVerticallyContractiveOnIcc S 0 1 := fun u hu ↦ by
    dsimp [S]
    rw [abs_lt]
    constructor
    · exact lt_min (by linarith [hu.1]) (by norm_num)
    · exact (min_le_right _ _).trans_lt (by norm_num)
  have hS_steady : IsSteadyOnIcc S 3 := fun i ↦ by
    fin_cases i
    · exact Or.inr fun x hx ↦ (min_le_left _ _).trans (by linarith [hx.2])
    · exact Or.inl fun x hx ↦ le_min (by linarith [hx.1]) (by norm_num)
    · exact Or.inl fun x hx ↦ le_min (by linarith [hx.1]) (by norm_num)
  have _ : NeZero (3 : ℕ) := ⟨by norm_num⟩
  have hx := strictMono_uniformGrid (N := 3) (by norm_num)
  have h0 : uniformGrid 3 0 = 0 := by simp [uniformGrid_apply]
  have h1 : uniformGrid 3 (Fin.last 3) = 1 := by simp [uniformGrid_apply]
  have hS_cont' : ContinuousOn S (Icc (uniformGrid 3 0) (uniformGrid 3 (Fin.last 3))) := by
    rw [h0, h1]; exact hS.continuousOn
  have hS_vc' :
      IsVerticallyContractiveOnIcc S (uniformGrid 3 0) (uniformGrid 3 (Fin.last 3)) := by
    rw [h0, h1]; exact hS_vc
  let f : ℝ → ℝ := generalizedAffineFIF y hx hS_cont' hS_vc'
  have hf : IsGeneralizedAffineFIF (uniformGrid 3) y S f :=
    isGeneralizedAffineFIF_generalizedAffineFIF hx hS_cont' hS_vc'
  have hconst : ∀ x ∈ Icc (0 : ℝ) 1, sumFunction S 3 x = 3 / 2 := fun x hx01 ↦ by
    rw [sumFunction_apply, Fin.sum_univ_three]
    simp only [fifSubMap_uniformGrid (by norm_num : 1 ≤ 3), Fin.val_zero, Fin.val_one,
      Fin.val_two, CharP.cast_eq_zero, zero_div, zero_add, Nat.cast_one, Nat.cast_ofNat]
    have hs0 : S (x / 3) = (3 / 4 : ℝ) * (x - 1) := by
      dsimp [S]
      have harg : (3 / 4 : ℝ) * (3 * (x / 3) - 1) = (3 / 4 : ℝ) * (x - 1) := by ring
      rw [harg, min_eq_left (by linarith [hx01.2])]
    have hs1 : S (1 / 3 + x / 3) = (3 / 4 : ℝ) * x := by
      dsimp [S]
      have harg : (3 / 4 : ℝ) * (3 * (1 / 3 + x / 3) - 1) = (3 / 4 : ℝ) * x := by ring
      rw [harg, min_eq_left (by linarith [hx01.2])]
    have hs2 : S (2 / 3 + x / 3) = 3 / 4 := by
      dsimp [S]
      have harg : (3 / 4 : ℝ) * (3 * (2 / 3 + x / 3) - 1) = (3 / 4 : ℝ) * (x + 1) := by ring
      rw [harg, min_eq_right (by linarith [hx01.1])]
    rw [hs0, hs1, hs2, abs_of_nonpos (by linarith [hx01.2]),
      abs_of_nonneg (by linarith [hx01.1]), abs_of_pos (by norm_num)]
    ring
  have hdim := (coordBoxDim_graphOn_eq_of_isSteadyOnIcc_of_sumFunction_const (by norm_num)
    (by simp [y]) (by simp [y]) hS hS_steady hS_vc hf hconst).1
    ⟨by norm_num, ⟨1, by simp [y]⟩⟩
  exact ⟨f, hf, hdim.1, hdim.2⟩

end SufficientConditionAndConstantSum

end Papers.arxiv_2208_04126
