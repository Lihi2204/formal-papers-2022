module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Hillairet, Anthony Reveillac, "On
   the chaotic expansion for counting processes", arXiv:2209.01972,
   https://arxiv.org/abs/2209.01972, DOI: https://doi.org/10.1214/24-ejp1193. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01972.StochasticExponential

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Chaotic Expansion, Uniqueness, and Truncated Chaos Space $L^{2,T,M}(\Omega)$

Formalizes the $L^2(\Omega)$ chaotic expansion, kernel uniqueness, and the truncated chaos space
$L^{2,T,M}(\Omega)$ from Sections 2.2.2 and 3 of Hillairet and Réveillac, *On the chaotic
expansion for counting processes* (`arXiv:2209.01972`), under standard Lean axioms:

- $L^2(\Omega)$ chaotic expansion `chaotic_expansion_L2` of any $F \in L^2(\mathbb{P})$ in terms
  of `chaosKernel j F`.
- Kernel uniqueness `chaotic_expansion_unique` for $L^2$-convergent symmetric chaos expansions.
- Truncated $L^2$ chaos space `MemL2TM` ($L^{2,T,M}(\Omega)$), vanishing of chaos kernels outside
  $([0, T] \times [0, M])^j$, and membership of window-measurable $L^2$ variables.

## Main declarations

- `Papers.«arxiv-2209.01972».chaotic_expansion_L2`,
  `Papers.«arxiv-2209.01972».chaotic_expansion_unique`.
- `Papers.«arxiv-2209.01972».MemL2TM`,
  `Papers.«arxiv-2209.01972».chaosKernel_ae_eq_zero_of_memL2TM`,
  `Papers.«arxiv-2209.01972».ae_eq_chaosKernel_of_memL2TM`,
  `Papers.«arxiv-2209.01972».memL2TM_of_window_measurable`.

## Source correspondence

- `main.tex`:
  - `\label{th:chaoticgeneral}`: `chaotic_expansion_L2`, `chaotic_expansion_unique`.
  - `\label{definition:truncatedstuff}`: `MemL2TM`, `chaosKernel_ae_eq_zero_of_memL2TM`,
    `ae_eq_chaosKernel_of_memL2TM`, `memL2TM_of_window_measurable`.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2209_01972

/-! ### 1. $L^2(\Omega)$ Chaotic Expansion, Uniqueness, and `MemL2TM` -/

/-- **$L^2(\Omega)$ chaotic expansion**: for every $F \in L^2(\mathbb{P})$, the series
$\mathbb{E}[F] + \sum_{j=1}^N \frac{1}{j!} I_j(f_j^F)$ converges in $L^2(\mathbb{P})$ to $F$,
where $f_j^F(x) = \mathbb{E}[D^j_x F] = \mathtt{chaosKernel}\; j\; F\; x$. -/
theorem chaotic_expansion_L2 {F : ConfigX → ℝ} (hF : Measurable F) (hF2 : MemLp F 2 poissonP) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ F ω - ((∫ η, F η ∂poissonP) +
        ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) *
          wienerItoInt j (chaosKernel j F) ω)) 2 poissonP) atTop (𝓝 0) := by
  let term (j : ℕ) (ω : ConfigX) : ℝ :=
    if j = 0 then ∫ η, F η ∂poissonP else
      (1 / (j.factorial : ℝ)) * wienerItoInt j (chaosKernel j F) ω
  have hterm_zero : ∀ ω, term 0 ω = ∫ η, F η ∂poissonP := fun _ ↦ by simp [term]
  have hterm_pos : ∀ {j : ℕ}, j ≠ 0 → ∀ ω,
      term j ω = (1 / (j.factorial : ℝ)) * wienerItoInt j (chaosKernel j F) ω :=
    fun hj _ ↦ by simp [term, hj]
  have hX_lp : ∀ j : ℕ, MemLp (term j) 2 poissonP := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; simpa only [show term 0 = fun _ ↦ ∫ η, F η ∂poissonP from
        funext hterm_zero] using memLp_const (∫ η, F η ∂poissonP)
    · simpa only [show term j = fun ω ↦ (1 / (j.factorial : ℝ)) *
          wienerItoInt j (chaosKernel j F) ω from funext (hterm_pos hj)] using
        (memLp_wienerItoInt_two j (isSymmetricFun_chaosKernel j F)
          (measurable_chaosKernel j hF) (memLp_chaosKernel_two j hF hF2)).const_mul _
  have hX_orth : ∀ j k : ℕ, j ≠ k → (∫ ω, term j ω * term k ω ∂poissonP) = 0 := by
    have aux : ∀ {a b : ℕ}, a < b → (∫ ω, term a ω * term b ω ∂poissonP) = 0 := fun {a b} hab ↦ by
      have hb0 : b ≠ 0 := by omega
      simp_rw [hterm_pos hb0]
      by_cases ha0 : a = 0
      · subst ha0; simp_rw [hterm_zero]
        rw [show (fun ω ↦ (∫ η, F η ∂poissonP) *
            ((1 / (b.factorial : ℝ)) * wienerItoInt b (chaosKernel b F) ω)) =
            fun ω ↦ ((∫ η, F η ∂poissonP) * (1 / (b.factorial : ℝ))) *
              wienerItoInt b (chaosKernel b F) ω from funext fun _ ↦ by ring,
          integral_const_mul,
          integral_wienerItoInt_eq_zero (by omega : 1 ≤ b) (isSymmetricFun_chaosKernel b F)
            (measurable_chaosKernel b hF) (memLp_chaosKernel_two b hF hF2), mul_zero]
      · simp_rw [hterm_pos ha0]
        simp_rw [show ∀ ω, ((1 / (a.factorial : ℝ)) * wienerItoInt a (chaosKernel a F) ω) *
            ((1 / (b.factorial : ℝ)) * wienerItoInt b (chaosKernel b F) ω) =
            ((1 / (a.factorial : ℝ)) * (1 / (b.factorial : ℝ))) *
              (wienerItoInt a (chaosKernel a F) ω * wienerItoInt b (chaosKernel b F) ω)
            from fun _ ↦ by ring,
          integral_const_mul,
          integral_wienerItoInt_mul_ne hab.ne (isSymmetricFun_chaosKernel a F)
            (isSymmetricFun_chaosKernel b F) (measurable_chaosKernel a hF)
            (memLp_chaosKernel_two a hF hF2) (measurable_chaosKernel b hF)
            (memLp_chaosKernel_two b hF hF2), mul_zero]
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact aux hlt
    · simp_rw [mul_comm (term j _) (term k _)]; exact aux hgt
  let S (N : ℕ) (ω : ConfigX) : ℝ := ∑ j ∈ Finset.range (N + 1), term j ω
  have hS_eq : ∀ N ω, S N ω = (∫ η, F η ∂poissonP) +
      ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) * wienerItoInt j (chaosKernel j F) ω := by
    intro N ω
    have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    dsimp only [S]
    rw [hr, Finset.sum_insert (by simp), hterm_zero]
    refine congrArg ((∫ η, F η ∂poissonP) + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
    exact hterm_pos (by have := (Finset.mem_Icc.mp hj).1; omega) ω
  have hS_lp : ∀ N, MemLp (S N) 2 poissonP := fun N ↦ memLp_finsetSum _ fun j _ ↦ hX_lp j
  let u : ℕ → Lp ℝ 2 poissonP := fun N ↦ (hS_lp N).toLp (S N)
  let uF : Lp ℝ 2 poissonP := hF2.toLp F
  have hX_orth_F : ∀ j : ℕ, (∫ ω, (F ω - term j ω) * term j ω ∂poissonP) = 0 := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; simp_rw [hterm_zero]
      have hint : Integrable (fun ω ↦ F ω * (∫ η, F η ∂poissonP)) poissonP :=
        (hF2.integrable one_le_two).mul_const _
      have heq : (fun ω ↦ (F ω - ∫ η, F η ∂poissonP) * (∫ η, F η ∂poissonP)) = fun ω ↦
          F ω * (∫ η, F η ∂poissonP) - (∫ η, F η ∂poissonP) ^ 2 := funext fun ω ↦ by ring
      rw [heq, integral_sub hint (integrable_const _), integral_mul_const, integral_const]
      simp [sq]
    · simp_rw [hterm_pos hj]
      have hIj := memLp_wienerItoInt_two j (isSymmetricFun_chaosKernel j F)
        (measurable_chaosKernel j hF) (memLp_chaosKernel_two j hF hF2)
      have hsplit : (∫ ω, (F ω - (1 / (j.factorial : ℝ)) * wienerItoInt j (chaosKernel j F) ω) *
          ((1 / (j.factorial : ℝ)) * wienerItoInt j (chaosKernel j F) ω) ∂poissonP) =
          (∫ ω, (1 / (j.factorial : ℝ)) * (F ω * wienerItoInt j (chaosKernel j F) ω) ∂poissonP) -
            ∫ ω, (1 / (j.factorial : ℝ)) ^ 2 *
              (wienerItoInt j (chaosKernel j F) ω) ^ 2 ∂poissonP := by
        rw [show (fun ω ↦ (F ω - (1 / (j.factorial : ℝ)) * wienerItoInt j (chaosKernel j F) ω) *
            ((1 / (j.factorial : ℝ)) * wienerItoInt j (chaosKernel j F) ω)) = fun ω ↦
            (1 / (j.factorial : ℝ)) * (F ω * wienerItoInt j (chaosKernel j F) ω) -
              (1 / (j.factorial : ℝ)) ^ 2 * (wienerItoInt j (chaosKernel j F) ω) ^ 2 from
            funext fun ω ↦ by ring]
        exact integral_sub ((hF2.integrable_mul hIj).const_mul _) (hIj.integrable_sq.const_mul _)
      rw [hsplit, integral_const_mul, integral_const_mul,
        ← generalized_malliavin_ibp_chaosKernel j (isSymmetricFun_chaosKernel j F)
          (measurable_chaosKernel j hF) (memLp_chaosKernel_two j hF hF2) hF hF2,
        integral_sq_wienerItoInt j (isSymmetricFun_chaosKernel j F) (measurable_chaosKernel j hF)
          (memLp_chaosKernel_two j hF hF2)]
      have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hck : (∫ x, chaosKernel j F x * chaosKernel j F x ∂spaceMeasure j) =
          ∫ x, (chaosKernel j F x) ^ 2 ∂spaceMeasure j :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (sq _).symm)
      rw [hck]; field_simp; ring
  have hS_orth : ∀ N : ℕ, (∫ ω, (F ω - S N ω) * S N ω ∂poissonP) = 0 := fun N ↦ by
    have hsum : (fun ω ↦ (F ω - S N ω) * S N ω) =
        fun ω ↦ ∑ j ∈ Finset.range (N + 1), ((F ω - term j ω) * term j ω -
          ∑ k ∈ (Finset.range (N + 1)).erase j, term k ω * term j ω) := funext fun ω ↦ by
      dsimp only [S]
      have heq_j : ∀ j ∈ Finset.range (N + 1),
          (F ω - term j ω) * term j ω -
            ∑ k ∈ (Finset.range (N + 1)).erase j, term k ω * term j ω =
            (F ω - ∑ k ∈ Finset.range (N + 1), term k ω) * term j ω := fun j hj ↦ by
        rw [← Finset.sum_mul,
          ← Finset.sum_erase_add (Finset.range (N + 1)) (fun k ↦ term k ω) hj]
        ring
      rw [Finset.sum_congr rfl heq_j, ← Finset.mul_sum]
    have hint_j : ∀ j ∈ Finset.range (N + 1), Integrable (fun ω ↦
        (F ω - term j ω) * term j ω -
          ∑ k ∈ (Finset.range (N + 1)).erase j, term k ω * term j ω) poissonP := fun j _ ↦
      ((hF2.sub (hX_lp j)).integrable_mul (hX_lp j)).sub
        (integrable_finsetSum _ fun k _ ↦ (hX_lp k).integrable_mul (hX_lp j))
    rw [hsum, integral_finsetSum (f := fun j ω ↦ (F ω - term j ω) * term j ω -
        ∑ k ∈ (Finset.range (N + 1)).erase j, term k ω * term j ω) _ hint_j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h1 : Integrable (fun ω ↦ (F ω - term j ω) * term j ω) poissonP :=
      (hF2.sub (hX_lp j)).integrable_mul (hX_lp j)
    have h2 : Integrable (fun ω ↦ ∑ k ∈ (Finset.range (N + 1)).erase j,
        term k ω * term j ω) poissonP :=
      integrable_finsetSum _ fun k _ ↦ (hX_lp k).integrable_mul (hX_lp j)
    rw [integral_sub h1 h2, hX_orth_F j,
      integral_finsetSum (f := fun k ω ↦ term k ω * term j ω) _ fun k _ ↦
        (hX_lp k).integrable_mul (hX_lp j),
      Finset.sum_eq_zero fun k hk ↦ hX_orth k j (Finset.mem_erase.mp hk).1, sub_zero]
  have hS_sq_le : ∀ N : ℕ, (∑ j ∈ Finset.range (N + 1), ∫ ω, (term j ω) ^ 2 ∂poissonP) ≤
      ∫ ω, (F ω) ^ 2 ∂poissonP := fun N ↦ by
    have h1 : Integrable (fun ω ↦ (F ω - S N ω) ^ 2 + (S N ω) ^ 2) poissonP :=
      (hF2.sub (hS_lp N)).integrable_sq.add (hS_lp N).integrable_sq
    have h2 : Integrable (fun ω ↦ 2 * ((F ω - S N ω) * S N ω)) poissonP :=
      ((hF2.sub (hS_lp N)).integrable_mul (hS_lp N)).const_mul 2
    have hF_sq : (∫ ω, (F ω) ^ 2 ∂poissonP) =
        (∫ ω, (F ω - S N ω) ^ 2 ∂poissonP) + ∫ ω, (S N ω) ^ 2 ∂poissonP := by
      have heq_f : (∫ ω, (F ω) ^ 2 ∂poissonP) =
          (∫ ω, ((F ω - S N ω) ^ 2 + (S N ω) ^ 2) + 2 * ((F ω - S N ω) * S N ω) ∂poissonP) :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
      rw [heq_f, integral_add h1 h2,
        integral_add (f := fun ω ↦ (F ω - S N ω) ^ 2) (g := fun ω ↦ (S N ω) ^ 2)
          (hF2.sub (hS_lp N)).integrable_sq (hS_lp N).integrable_sq,
        integral_const_mul, hS_orth N, mul_zero, add_zero]
    have hS_sum : (∫ ω, (S N ω) ^ 2 ∂poissonP) =
        ∑ j ∈ Finset.range (N + 1), ∫ ω, (term j ω) ^ 2 ∂poissonP :=
      orthogonal_finset_sum_sq (fun j _ ↦ hX_lp j) (fun j _ k _ hjk ↦ hX_orth j k hjk)
    linarith [integral_nonneg (μ := poissonP) fun ω ↦ sq_nonneg (F ω - S N ω)]
  have hsum_sq : Summable fun j : ℕ ↦ ∫ ω, (term j ω) ^ 2 ∂poissonP :=
    summable_of_sum_range_le (fun j ↦ integral_nonneg fun ω ↦ sq_nonneg _)
      fun n ↦ (hS_sq_le n).trans' (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_succ n)) fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hcauchy_u : CauchySeq u := by
    rw [Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
    have hdist_le : ∀ (m n : ℕ), m ≤ n →
        eLpNorm (⇑(u m) - ⇑(u n)) 2 poissonP ≤
          ENNReal.ofReal (∑ j ∈ Finset.Ico (m + 1) (n + 1),
            ∫ ω, (term j ω) ^ 2 ∂poissonP) ^ (1 / 2 : ℝ) := fun m n hmn ↦ by
      have hae : (⇑(u m) - ⇑(u n) : ConfigX → ℝ) =ᵐ[poissonP]
          fun ω ↦ - ∑ j ∈ Finset.Ico (m + 1) (n + 1), term j ω := by
        filter_upwards [(hS_lp m).coeFn_toLp, (hS_lp n).coeFn_toLp] with ω hm hn
        simp only [Pi.sub_apply, u] at hm hn ⊢
        rw [hm, hn]; dsimp only [S]
        have hsplit : Finset.range (n + 1) = Finset.range (m + 1) ∪ Finset.Ico (m + 1) (n + 1) := by
          ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) (n + 1)) := by
          rw [Finset.disjoint_left]; simp only [Finset.mem_range, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_union hdisj]; ring
      have hlp_sub : MemLp (fun ω ↦ - ∑ j ∈ Finset.Ico (m + 1) (n + 1), term j ω) 2 poissonP :=
        (memLp_finsetSum _ fun j _ ↦ hX_lp j).neg
      rw [eLpNorm_congr_ae hae, eLpNorm_two_sq_eq_integral_sq hlp_sub.aestronglyMeasurable hlp_sub]
      simp_rw [neg_sq]
      rw [orthogonal_finset_sum_sq (fun j _ ↦ hX_lp j) (fun j _ k _ hjk ↦ hX_orth j k hjk)]
    have hsum_t : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, ∫ ω, (term j ω) ^ 2 ∂poissonP)
        atTop (𝓝 (∑' j, ∫ ω, (term j ω) ^ 2 ∂poissonP)) := hsum_sq.hasSum.tendsto_sum_nat
    have hdiff_t : Tendsto (fun p : ℕ × ℕ ↦
        ∑ j ∈ Finset.Ico (min p.1 p.2 + 1) (max p.1 p.2 + 1),
          ∫ ω, (term j ω) ^ 2 ∂poissonP) atTop (𝓝 0) := by
      have ht_max : Tendsto (fun p : ℕ × ℕ ↦ max p.1 p.2 + 1) atTop atTop :=
        tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨(b, b), fun p hp ↦ by
          simp only [Prod.le_def] at hp; omega⟩
      have ht_min : Tendsto (fun p : ℕ × ℕ ↦ min p.1 p.2 + 1) atTop atTop :=
        tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨(b, b), fun p hp ↦ by
          simp only [Prod.le_def] at hp; omega⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [sub_self] using (hsum_t.comp ht_max).sub (hsum_t.comp ht_min))
        (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun p ↦ ?_
      rw [Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ min_le_max)]
    have ht_tail : Tendsto (fun p : ℕ × ℕ ↦
        ENNReal.ofReal (∑ j ∈ Finset.Ico (min p.1 p.2 + 1) (max p.1 p.2 + 1),
          ∫ ω, (term j ω) ^ 2 ∂poissonP) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have ht2 := (ENNReal.continuous_ofReal.tendsto 0).comp hdiff_t
      rw [ENNReal.ofReal_zero] at ht2
      have ht3 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp ht2
      rw [ENNReal.zero_rpow_of_pos (by positivity)] at ht3
      exact ht3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_tail (fun _ ↦ bot_le)
      fun p ↦ ?_
    rcases le_total p.1 p.2 with h12 | h21
    · rw [min_eq_left h12, max_eq_right h12]; exact hdist_le p.1 p.2 h12
    · rw [min_eq_right h21, max_eq_left h21]
      have hsymm : eLpNorm (⇑(u p.1) - ⇑(u p.2)) 2 poissonP =
          eLpNorm (⇑(u p.2) - ⇑(u p.1)) 2 poissonP := by
        rw [← eLpNorm_neg]; congr 1; funext ω; simp [Pi.sub_apply]
      rw [hsymm]; exact hdist_le p.2 p.1 h21
  obtain ⟨uG, huG⟩ := cauchySeq_tendsto_of_complete hcauchy_u
  let R : ConfigX → ℝ := fun ω ↦ F ω - uG ω
  have hR_lp : MemLp R 2 poissonP := hF2.sub (Lp.memLp uG)
  have hR_orth_I : ∀ (j : ℕ), 1 ≤ j → ∀ {g : (Fin j → SpaceX) → ℝ}, IsSymmetricFun g →
      Measurable g → MemLp g 2 (spaceMeasure j) →
      (∫ ω, R ω * wienerItoInt j g ω ∂poissonP) = 0 := by
    intro j hj g hg_symm hg hg2
    let uI : Lp ℝ 2 poissonP := (memLp_wienerItoInt_two j hg_symm hg hg2).toLp (wienerItoInt j g)
    have hinner_u : ∀ N : ℕ, j ≤ N → (⟪uF - u N, uI⟫_ℝ) = 0 := fun N hjN ↦ by
      have hint_eq : (⟪uF - u N, uI⟫_ℝ) = ∫ ω, (F ω - S N ω) * wienerItoInt j g ω ∂poissonP := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hF2.coeFn_toLp, (hS_lp N).coeFn_toLp,
          (memLp_wienerItoInt_two j hg_symm hg hg2).coeFn_toLp,
          Lp.coeFn_sub uF (u N)] with ω h1 h2 h3 hsub
        rw [hsub, Pi.sub_apply]
        simp [uF, u, uI, h1, h2, h3, mul_comm]
      rw [hint_eq]
      have hsub_int : (∫ ω, (F ω - S N ω) * wienerItoInt j g ω ∂poissonP) =
          (∫ ω, F ω * wienerItoInt j g ω ∂poissonP) -
            ∫ ω, S N ω * wienerItoInt j g ω ∂poissonP := by
        rw [show (fun ω ↦ (F ω - S N ω) * wienerItoInt j g ω) = fun ω ↦
            F ω * wienerItoInt j g ω - S N ω * wienerItoInt j g ω from funext fun ω ↦ by ring]
        exact integral_sub (hF2.integrable_mul (memLp_wienerItoInt_two j hg_symm hg hg2))
          ((hS_lp N).integrable_mul (memLp_wienerItoInt_two j hg_symm hg hg2))
      rw [hsub_int, ← generalized_malliavin_ibp_chaosKernel j hg_symm hg hg2 hF hF2]
      have hS_dot : (∫ ω, S N ω * wienerItoInt j g ω ∂poissonP) =
          ∫ x, g x * chaosKernel j F x ∂spaceMeasure j := by
        have hmul : (fun ω ↦ S N ω * wienerItoInt j g ω) =
            fun ω ↦ ∑ k ∈ Finset.range (N + 1), term k ω * wienerItoInt j g ω := funext fun ω ↦ by
          dsimp only [S]; rw [Finset.sum_mul]
        rw [hmul, integral_finsetSum (f := fun k ω ↦ term k ω * wienerItoInt j g ω) _ fun k _ ↦
            (hX_lp k).integrable_mul (memLp_wienerItoInt_two j hg_symm hg hg2),
          Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun hnot ↦
            False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hjN))))]
        · have hj0 : j ≠ 0 := by omega
          simp_rw [hterm_pos hj0, mul_assoc, integral_const_mul,
            integral_wienerItoInt_mul_eq j (isSymmetricFun_chaosKernel j F) hg_symm
              (measurable_chaosKernel j hF) (memLp_chaosKernel_two j hF hF2) hg hg2]
          have hj_fac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          have hsym_mul : (∫ x, chaosKernel j F x * g x ∂spaceMeasure j) =
              ∫ x, g x * chaosKernel j F x ∂spaceMeasure j :=
            integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
          rw [hsym_mul]; field_simp
        · by_cases hk0 : k = 0
          · subst hk0; simp_rw [hterm_zero]
            rw [integral_const_mul, integral_wienerItoInt_eq_zero hj hg_symm hg hg2, mul_zero]
          · simp_rw [hterm_pos hk0, mul_assoc, integral_const_mul,
              integral_wienerItoInt_mul_ne hkj (isSymmetricFun_chaosKernel k F) hg_symm
                (measurable_chaosKernel k hF) (memLp_chaosKernel_two k hF hF2) hg hg2, mul_zero]
      rw [hS_dot, sub_self]
    have ht_lim : Tendsto (fun N : ℕ ↦ ⟪uF - u N, uI⟫_ℝ) atTop (𝓝 (⟪uF - uG, uI⟫_ℝ)) :=
      ((tendsto_const_nhds (x := uF)).sub huG).inner tendsto_const_nhds
    have hinner_eq : (⟪uF - uG, uI⟫_ℝ) = 0 :=
      tendsto_nhds_unique ht_lim
        (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨j, fun N hN ↦ (hinner_u N hN).symm⟩))
    have hR_eq : (∫ ω, R ω * wienerItoInt j g ω ∂poissonP) = ⟪uF - uG, uI⟫_ℝ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hF2.coeFn_toLp, Lp.coeFn_sub uF uG,
        (memLp_wienerItoInt_two j hg_symm hg hg2).coeFn_toLp] with ω h1 hsub h3
      rw [hsub, Pi.sub_apply]
      simp [R, uF, uI, h1, h3, mul_comm]
    exact hR_eq.trans hinner_eq
  have hR0 : (∫ ω, R ω ∂poissonP) = 0 := by
    let u1 : Lp ℝ 2 poissonP := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
    have hu1 : (u1 : ConfigX → ℝ) =ᵐ[poissonP] fun _ ↦ 1 := (memLp_const (1 : ℝ)).coeFn_toLp
    have hinner_1 : ∀ N : ℕ, (⟪uF - u N, u1⟫_ℝ) = 0 := by
      intro N
      have hmul : (⟪uF - u N, u1⟫_ℝ) = ∫ ω, (F ω - S N ω) ∂poissonP := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hF2.coeFn_toLp, (hS_lp N).coeFn_toLp, Lp.coeFn_sub uF (u N),
          hu1] with ω h1 h2 hsub h3
        rw [hsub, Pi.sub_apply]
        simp [uF, u, h1, h2, h3]
      rw [hmul, integral_sub (hF2.integrable one_le_two) ((hS_lp N).integrable one_le_two)]
      have hS_int : (∫ ω, S N ω ∂poissonP) = ∫ η, F η ∂poissonP := by
        have heq : (fun ω ↦ S N ω) = fun ω ↦ ∑ j ∈ Finset.range (N + 1), term j ω := rfl
        rw [heq, integral_finsetSum (f := term) _ fun j _ ↦ (hX_lp j).integrable one_le_two,
          Finset.sum_eq_single 0 (fun j _ hj0 ↦ ?_) (fun h0 ↦ False.elim (h0 (Finset.mem_range.mpr
            (Nat.succ_pos N))))]
        · simp_rw [hterm_zero, integral_const]; simp
        · simp_rw [hterm_pos hj0, integral_const_mul,
            integral_wienerItoInt_eq_zero (Nat.pos_of_ne_zero hj0) (isSymmetricFun_chaosKernel j F)
              (measurable_chaosKernel j hF) (memLp_chaosKernel_two j hF hF2), mul_zero]
      rw [hS_int, sub_self]
    have ht1 : Tendsto (fun N ↦ ⟪uF - u N, u1⟫_ℝ) atTop (𝓝 ⟪uF - uG, u1⟫_ℝ) :=
      ((tendsto_const_nhds (x := uF)).sub huG).inner tendsto_const_nhds
    have hz : (⟪uF - uG, u1⟫_ℝ) = 0 :=
      tendsto_nhds_unique ht1 (by simp_rw [hinner_1]; exact tendsto_const_nhds)
    rw [L2.inner_def] at hz
    refine (integral_congr_ae ?_).trans hz
    filter_upwards [hF2.coeFn_toLp, Lp.coeFn_sub uF uG, hu1] with ω h1 hsub h3
    rw [hsub, Pi.sub_apply]
    simp [R, uF, h1, h3]
  have hR_ae0 : R =ᵐ[poissonP] 0 := by
    refine ae_eq_zero_of_integral_wienerItoIntTM_tensorPow_eq_zero hR_lp hR0 ?_
    intro T M j hj h hh ⟨C, hC⟩
    let h' : SpaceX → ℝ := (rectTM T M).indicator h
    have hh'_meas : Measurable h' := hh.indicator (measurableSet_rectTM T M)
    have hh'_lp : MemLp h' 2 lebesgueX := by
      rw [show h' = (rectTM T M).indicator h from rfl,
        memLp_indicator_iff_restrict (measurableSet_rectTM T M).nullMeasurableSet]
      have _ := instIsFiniteMeasureRectRestrict T M
      exact MemLp.of_bound hh.aestronglyMeasurable C
        (Filter.Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hC z)
    have hsupp : ∀ x : Fin j → SpaceX, (∃ i, x i ∉ rectTM T M) → tensorPow h' j x = 0 := by
      rintro x ⟨i, hi⟩; rw [tensorPow_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi h)
    have heq_int : ∀ ω,
        wienerItoIntTM T M j (tensorPow h j) ω = wienerItoInt j (tensorPow h' j) ω :=
      fun ω ↦ by
        rw [wienerItoInt_eq_wienerItoIntTM_of_support j hsupp ω, wienerItoIntTM_def,
          wienerItoIntTM_def]
        refine Finset.sum_congr rfl fun J _ ↦ congrArg ((_ : ℝ) * ·) ?_
        rw [factorialIntTM_def, factorialIntTM_def]; refine tsum_congr fun v ↦ ?_
        rw [rectMeasureTM_eq_restrict_rectBox]
        refine setIntegral_congr_fun (measurableSet_rectBox T M (j - J.card)) fun y hy ↦ ?_
        rw [tensorPow_apply, tensorPow_apply]; refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [mergeTuple_eq_elim]; dsimp only [Function.comp_apply, h']
        refine (Set.indicator_of_mem ?_ h).symm
        rcases (mergeEquiv J).symm i with a | b
        · exact ((mem_distinctTuples_iff.mp v.2).2 ⟨a, rfl⟩).2
        · exact (mem_rectBox_iff.mp hy) b
    simp_rw [heq_int]
    exact hR_orth_I j hj (isSymmetricFun_tensorPow h' j) (measurable_tensorPow hh'_meas j)
      (memLp_tensorPow_two hh'_meas hh'_lp j).1
  have huF_eq : uG = uF := by
    apply Lp.ext
    filter_upwards [hF2.coeFn_toLp, hR_ae0] with ω hF_lp hRω
    have h0 : F ω - uG ω = 0 := hRω
    rw [hF_lp]; linarith
  have h_lp_tend := (Lp.tendsto_Lp_iff_tendsto_eLpNorm u F hF2).mp (huF_eq ▸ huG)
  refine h_lp_tend.congr fun N ↦ ?_
  rw [← eLpNorm_neg]
  refine eLpNorm_congr_ae ?_
  filter_upwards [(hS_lp N).coeFn_toLp] with ω hSN
  simp only [Pi.neg_apply, Pi.sub_apply, u, hSN, hS_eq N ω, neg_sub]

/-- **Uniqueness of the $L^2(\Omega)$ chaotic expansion**: if $F$ admits an $L^2$-convergent
expansion $\mathbb{E}[F] + \sum_{j=1}^N \frac{1}{j!} I_j(g_j)$ with symmetric kernels
$g_j \in L^2_s(\mathbb{X}^j)$, then $g_j = \mathtt{chaosKernel}\; j\; F$
$\mathbb{P}_{\mathbb{X}^j}$-a.e. for all $j \ge 1$. -/
theorem chaotic_expansion_unique {F : ConfigX → ℝ} (hF : Measurable F) (hF2 : MemLp F 2 poissonP)
    (g : ∀ j : ℕ, (Fin j → SpaceX) → ℝ)
    (hg_symm : ∀ j, 1 ≤ j → IsSymmetricFun (g j))
    (hg_meas : ∀ j, 1 ≤ j → Measurable (g j))
    (hg_lp : ∀ j, 1 ≤ j → MemLp (g j) 2 (spaceMeasure j))
    (hconv : Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ F ω - ((∫ η, F η ∂poissonP) +
        ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) * wienerItoInt j (g j) ω)) 2 poissonP)
      atTop (𝓝 0)) :
    ∀ j : ℕ, 1 ≤ j → g j =ᵐ[spaceMeasure j] chaosKernel j F := by
  intro j hj
  let d : (Fin j → SpaceX) → ℝ := fun x ↦ g j x - chaosKernel j F x
  have hd_symm : IsSymmetricFun d := by
    rw [isSymmetricFun_iff]; intro σ x
    dsimp only [d]
    rw [(isSymmetricFun_iff.mp (hg_symm j hj)) σ x,
      (isSymmetricFun_iff.mp (isSymmetricFun_chaosKernel j F)) σ x]
  have hd_meas : Measurable d := (hg_meas j hj).sub (measurable_chaosKernel j hF)
  have hd_lp : MemLp d 2 (spaceMeasure j) := (hg_lp j hj).sub (memLp_chaosKernel_two j hF hF2)
  let I_d := wienerItoInt j d
  have hId_lp : MemLp I_d 2 poissonP := memLp_wienerItoInt_two j hd_symm hd_meas hd_lp
  have hS_g : ∀ N : ℕ, MemLp (fun ω ↦ (∫ η, F η ∂poissonP) +
      ∑ k ∈ Finset.Icc 1 N, (1 / (k.factorial : ℝ)) * wienerItoInt k (g k) ω) 2 poissonP :=
    fun N ↦ (memLp_const _).add (memLp_finsetSum _ fun k hk ↦
      (memLp_wienerItoInt_two k (hg_symm k (Finset.mem_Icc.mp hk).1)
        (hg_meas k (Finset.mem_Icc.mp hk).1) (hg_lp k (Finset.mem_Icc.mp hk).1)).const_mul _)
  have ht_g := tendsto_integral_mul_of_eLpNorm_two (fun N ↦ hS_g N) hF2 (by
    refine hconv.congr fun N ↦ ?_
    rw [← eLpNorm_neg]
    refine eLpNorm_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [Pi.neg_apply])
    (fun _ ↦ hId_lp) hId_lp (by simp)
  have heq_g : ∀ N : ℕ, j ≤ N → (∫ ω, ((∫ η, F η ∂poissonP) +
      ∑ k ∈ Finset.Icc 1 N, (1 / (k.factorial : ℝ)) * wienerItoInt k (g k) ω) * I_d ω ∂poissonP) =
      ∫ x, g j x * d x ∂spaceMeasure j := fun N hjN ↦ by
    have hmul : (fun ω ↦ ((∫ η, F η ∂poissonP) +
        ∑ k ∈ Finset.Icc 1 N, (1 / (k.factorial : ℝ)) * wienerItoInt k (g k) ω) * I_d ω) =
        fun ω ↦ (∫ η, F η ∂poissonP) * I_d ω +
          ∑ k ∈ Finset.Icc 1 N, (1 / (k.factorial : ℝ)) * (wienerItoInt k (g k) ω * I_d ω) :=
      funext fun ω ↦ by
        rw [add_mul, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hint_k : ∀ k ∈ Finset.Icc 1 N, Integrable (fun ω ↦ (1 / (k.factorial : ℝ)) *
        (wienerItoInt k (g k) ω * I_d ω)) poissonP := fun k hk ↦
      ((memLp_wienerItoInt_two k (hg_symm k (Finset.mem_Icc.mp hk).1)
        (hg_meas k (Finset.mem_Icc.mp hk).1)
        (hg_lp k (Finset.mem_Icc.mp hk).1)).integrable_mul hId_lp).const_mul _
    rw [hmul, integral_add ((hId_lp.integrable one_le_two).const_mul _)
        (integrable_finsetSum _ hint_k), integral_const_mul,
      integral_wienerItoInt_eq_zero hj hd_symm hd_meas hd_lp, mul_zero, zero_add,
      integral_finsetSum (f := fun k ω ↦ (1 / (k.factorial : ℝ)) *
        (wienerItoInt k (g k) ω * I_d ω)) _ hint_k,
      Finset.sum_eq_single j (fun k hk hkj ↦ ?_)
        (fun hnot ↦ False.elim (hnot (Finset.mem_Icc.mpr ⟨hj, hjN⟩)))]
    · rw [integral_const_mul, integral_wienerItoInt_mul_eq j (hg_symm j hj) hd_symm (hg_meas j hj)
        (hg_lp j hj) hd_meas hd_lp]
      have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      field_simp
    · rw [integral_const_mul, integral_wienerItoInt_mul_ne hkj
        (hg_symm k (Finset.mem_Icc.mp hk).1) hd_symm (hg_meas k (Finset.mem_Icc.mp hk).1)
        (hg_lp k (Finset.mem_Icc.mp hk).1) hd_meas hd_lp, mul_zero]
  have hF_Id_eq : (∫ ω, F ω * I_d ω ∂poissonP) = ∫ x, g j x * d x ∂spaceMeasure j :=
    tendsto_nhds_unique ht_g (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨j, fun N hN ↦
      (heq_g N hN).symm⟩))
  have hsq0 : (∫ x, (d x) ^ 2 ∂spaceMeasure j) = 0 := by
    have hck_eq := generalized_malliavin_ibp_chaosKernel j hd_symm hd_meas hd_lp hF hF2
    have hd_mul : (∫ x, d x * (g j x - chaosKernel j F x) ∂spaceMeasure j) =
        ∫ x, g j x * d x ∂spaceMeasure j - ∫ x, d x * chaosKernel j F x ∂spaceMeasure j := by
      rw [show (fun x ↦ d x * (g j x - chaosKernel j F x)) = fun x ↦
          g j x * d x - d x * chaosKernel j F x from funext fun x ↦ by ring]
      exact integral_sub ((hg_lp j hj).integrable_mul hd_lp)
        (hd_lp.integrable_mul (memLp_chaosKernel_two j hF hF2))
    have hsq_eq : (∫ x, (d x) ^ 2 ∂spaceMeasure j) =
        ∫ x, d x * (g j x - chaosKernel j F x) ∂spaceMeasure j :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp [d]; ring)
    rw [hsq_eq, hd_mul, ← hF_Id_eq, ← hck_eq, sub_self]
  have hae_sq0 : (fun x ↦ (d x) ^ 2) =ᵐ[spaceMeasure j] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)
      hd_lp.integrable_sq).mp hsq0
  filter_upwards [hae_sq0] with x hx
  have hdx : (d x) ^ 2 = 0 := hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdx)

/-- Truncated $L^2$ chaos space $L^{2,T,M}(\Omega)$ of random variables admitting an
$L^2(\mathbb{P})$ chaotic expansion with respect to $N^{T,M}$ (on $([0, T] \times [0, M])^j$). -/
def MemL2TM (T M : ℝ≥0) (F : ConfigX → ℝ) : Prop :=
  Measurable F ∧ MemLp F 2 poissonP ∧
    ∃ f : ∀ j : ℕ, (Fin j → SpaceX) → ℝ,
      (∀ j, 1 ≤ j → IsSymmetricFun (f j) ∧ Measurable (f j) ∧
        MemLp (f j) 2 (rectMeasureTM T M j)) ∧
      Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ F ω - ((∫ η, F η ∂poissonP) +
        ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) * wienerItoIntTM T M j (f j) ω)) 2 poissonP)
        atTop (𝓝 0)

/-- Definitional unfolding of `MemL2TM`. -/
lemma MemL2TM_def (T M : ℝ≥0) (F : ConfigX → ℝ) :
    MemL2TM T M F = (Measurable F ∧ MemLp F 2 poissonP ∧
      ∃ f : ∀ j : ℕ, (Fin j → SpaceX) → ℝ,
        (∀ j, 1 ≤ j → IsSymmetricFun (f j) ∧ Measurable (f j) ∧
          MemLp (f j) 2 (rectMeasureTM T M j)) ∧
        Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ F ω - ((∫ η, F η ∂poissonP) +
          ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) * wienerItoIntTM T M j (f j) ω))
          2 poissonP) atTop (𝓝 0)) := (rfl)

private lemma truncKernel_ae_eq_chaosKernel_of_memL2TM {T M : ℝ≥0} {F : ConfigX → ℝ}
    (hF : Measurable F) (hF2 : MemLp F 2 poissonP)
    {f : ∀ j : ℕ, (Fin j → SpaceX) → ℝ}
    (hf_prop : ∀ j, 1 ≤ j → IsSymmetricFun (f j) ∧ Measurable (f j) ∧
      MemLp (f j) 2 (rectMeasureTM T M j))
    (hconv : Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ F ω - ((∫ η, F η ∂poissonP) +
        ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) * wienerItoIntTM T M j (f j) ω))
        2 poissonP) atTop (𝓝 0))
    {j : ℕ} (hj : 1 ≤ j) :
    truncKernel T M j (f j) =ᵐ[spaceMeasure j] chaosKernel j F := by
  let g (k : ℕ) : (Fin k → SpaceX) → ℝ := truncKernel T M k (f k)
  refine chaotic_expansion_unique hF hF2 g
    (fun k hk ↦ isSymmetricFun_truncKernel T M k (hf_prop k hk).1)
    (fun k hk ↦ measurable_truncKernel T M k (hf_prop k hk).2.1)
    (fun k hk ↦ by
      dsimp only [g]
      rw [truncKernel_def,
        memLp_indicator_iff_restrict (measurableSet_rectBox T M k).nullMeasurableSet,
        ← rectMeasureTM_eq_restrict_rectBox]
      exact (hf_prop k hk).2.2) ?_ j hj
  refine hconv.congr fun N ↦ ?_; congr 1; funext ω; congr 1; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [(wienerItoInt_eq_wienerItoIntTM_of_support k
    (truncKernel_eq_zero_of_notMem T M k (f k)) ω).trans
    (wienerItoIntTM_truncKernel_eq T M k (f k) ω)]

/-- If $F \in L^{2,T,M}(\Omega)$, then for every $j \ge 1$, its chaos kernel `chaosKernel j F`
vanishes `spaceMeasure j`-a.e. outside `([0, T] × [0, M])^j`. -/
theorem chaosKernel_ae_eq_zero_of_memL2TM {T M : ℝ≥0} {F : ConfigX → ℝ}
    (hF_mem : MemL2TM T M F) {j : ℕ} (hj : 1 ≤ j) :
    ∀ᵐ x ∂spaceMeasure j, (∃ i, x i ∉ rectTM T M) → chaosKernel j F x = 0 := by
  rcases hF_mem with ⟨hF, hF2, f, hf_prop, hconv⟩
  filter_upwards [truncKernel_ae_eq_chaosKernel_of_memL2TM hF hF2 hf_prop hconv hj] with x hx hnot
  rw [← hx, truncKernel_eq_zero_of_notMem T M j (f j) x hnot]

/-- If $F \in L^{2,T,M}(\Omega)$ with truncated kernels $(f_j)_{j \ge 1}$, then
$f_j = \mathtt{chaosKernel}\; j\; F$ `rectMeasureTM T M j`-a.e. for all $j \ge 1$. -/
theorem ae_eq_chaosKernel_of_memL2TM {T M : ℝ≥0} {F : ConfigX → ℝ}
    (hF : Measurable F) (hF2 : MemLp F 2 poissonP)
    {f : ∀ j : ℕ, (Fin j → SpaceX) → ℝ}
    (hf_prop : ∀ j, 1 ≤ j → IsSymmetricFun (f j) ∧ Measurable (f j) ∧
      MemLp (f j) 2 (rectMeasureTM T M j))
    (hconv : Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ F ω - ((∫ η, F η ∂poissonP) +
        ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) * wienerItoIntTM T M j (f j) ω))
        2 poissonP) atTop (𝓝 0))
    {j : ℕ} (hj : 1 ≤ j) :
    f j =ᵐ[rectMeasureTM T M j] chaosKernel j F := by
  have hae := truncKernel_ae_eq_chaosKernel_of_memL2TM hF hF2 hf_prop hconv hj
  rw [rectMeasureTM_eq_restrict_rectBox]
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem (measurableSet_rectBox T M j)]
    with x hx hbox
  simpa [truncKernel_apply, hbox] using hx

/-- Every $F \in L^2(\mathbb{P})$ measurable with respect to $\omega \cap ([0, T] \times [0, M])$
(i.e. invariant under `PointConfig.window (rectTM T M)`) belongs to $L^{2,T,M}(\Omega)$. -/
theorem memL2TM_of_window_measurable {T M : ℝ≥0} {F : ConfigX → ℝ}
    (hF : Measurable F) (hF2 : MemLp F 2 poissonP)
    (hwin : ∀ ω : ConfigX, F (ω.window (rectTM T M)) = F ω) :
    MemL2TM T M F := by
  refine ⟨hF, hF2, fun j ↦ chaosKernel j F, fun j _ ↦
    ⟨isSymmetricFun_chaosKernel j F, measurable_chaosKernel j hF,
      memLp_rectMeasureTM_of_spaceMeasure T M j (memLp_chaosKernel_two j hF hF2)⟩, ?_⟩
  have heq : ∀ j : ℕ, ∀ ω : ConfigX,
      wienerItoIntTM T M j (chaosKernel j F) ω = wienerItoInt j (chaosKernel j F) ω := fun j ω ↦ by
    refine (wienerItoInt_eq_wienerItoIntTM_of_support j (fun x hx ↦ ?_) ω).symm
    rw [chaosKernel_apply]
    simp_rw [iterDiff_eq_zero_of_window_invariant hwin x hx]
    simp
  refine (chaotic_expansion_L2 hF hF2).congr fun N ↦ ?_
  congr 1; funext ω; congr 1; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [heq j ω]

end Papers.arxiv_2209_01972
