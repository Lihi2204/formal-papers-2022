module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: José Pedro Gaivão, "Hausdorff dimension of the exceptional
set of interval piecewise affine contractions", arXiv:2211.14140 (v1,
2022-11-25), https://arxiv.org/abs/2211.14140. Original paper copyright (c) 2022
the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2211_14140.GapRotation
public import Papers.arxiv_2211_14140.TheoremB

/-!
# Theorem A: Zero Hausdorff Dimension for Interval Piecewise $\lambda$-Affine Maps

This module formalizes Theorem A (`thmA`, Sections 1 and 4) of José Pedro Gaivão, *Hausdorff
dimension of the exceptional set of interval piecewise affine contractions*
(`arXiv:2211.14140v1`), proved under standard Lean axioms strictly inside
`namespace Papers.arxiv_2211_14140`:
1. **Real IFS extension on gap intervals**: when $-1 < \lambda < 1$, $\lambda \neq 0$, and a
   piecewise $\lambda$-affine map $g : [0, 1) \to [0, 1)$ has image contained in $[\ell, 1 - \ell]$
   with $0 < \ell < \frac{1}{4}$, extending the branches of $g$ to an injective IFS $\Phi$ on
   $\mathbb{R}$ relates $R_\delta \circ g$ to $f_{\Phi, a - \delta / (1 - \lambda)}$ for
   $\delta \in (-\ell, \ell)$.
2. **Local zero Hausdorff dimension around any parameter**: combining the gap-rotation conjugacy
   (`GapRotation`) with Theorem B (`TheoremB`) shows that every $\delta_0 \in \mathbb{R}$ admits
   $\ell > 0$ with $\dim_H(\mathcal{E}_f \cap B(\delta_0, \ell)) = 0$.
3. **Theorem A (`thmA`)**: for every $-1 < \lambda < 1$ and every piecewise $\lambda$-affine
   interval map $f : [0, 1) \to [0, 1)$, the exceptional set
   $\mathcal{E}_f = \{\delta \in \mathbb{R} : R_\delta \circ f \text{ is not asymptotically
   periodic}\}$ satisfies $\dim_H \mathcal{E}_f = 0$ (handling $\lambda = 0$ via finite range and
   $\lambda \neq 0$ via Lindelöf countable cover).
4. **Concrete non-degenerate witness**: instantiation of Theorem A on the contracted rotation
   $f(x) = \{\frac{1}{2}x + \frac{3}{4}\}$ on $[0, 1)$ from Section 1 (`main2.tex:93`).

## Main declarations

- `Papers.arxiv_2211_14140.dimH_exceptionalSet_eq_zero`
- `Papers.arxiv_2211_14140.contractedRotationHalfThreeQuarters`
- `Papers.arxiv_2211_14140.contractedRotationHalfThreeQuarters_def`
- `Papers.arxiv_2211_14140.coe_contractedRotationHalfThreeQuarters`
- `Papers.arxiv_2211_14140.isPiecewiseLambdaAffine_contractedRotationHalfThreeQuarters`
- `Papers.arxiv_2211_14140.dimH_exceptionalSet_contractedRotationHalfThreeQuarters`

## Source correspondence

- Section 1 & Section 4 (`thmA`, `proof thmA`):
  `dimH_exceptionalSet_eq_zero`,
  `contractedRotationHalfThreeQuarters`,
  `isPiecewiseLambdaAffine_contractedRotationHalfThreeQuarters`,
  `dimH_exceptionalSet_contractedRotationHalfThreeQuarters`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_14140

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology MeasureTheory

/-! ### 1. Real IFS Extension on Gap Intervals -/

section DynamicalEquivalence

private lemma exists_ifs_extension_of_isPiecewiseLambdaAffine_gap {slope ℓ : ℝ}
    (hsl1 : -1 < slope) (hsl2 : slope < 1) (hsl0 : slope ≠ 0)
    {g : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1} (hg : IsPiecewiseLambdaAffine slope g)
    (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < 1 / 4)
    (hg_gap : ∀ y : Set.Ico (0 : ℝ) 1, (g y : ℝ) ∈ Set.Icc ℓ (1 - ℓ)) :
    ∃ (k : ℕ) (_ : 2 ≤ k) (Φ : Fin k → ℝ → ℝ) (a : Fin (k - 1) → ℝ),
      IsInjectiveIFS Φ ∧ a ∈ omegaSimplex k ∧
      ∀ δ ∈ Set.Ioo (-ℓ) ℓ,
        IsAsymptoticallyPeriodic (rotPerturb g δ) ↔
          IsAsymptoticallyPeriodic
            (piecewiseContraction Φ (shiftBreakpoints a (-δ / (1 - slope)))) := by
  obtain ⟨k, hk, a_g, b_g, ha0, hak, ha_mono, hg_eq⟩ := isPiecewiseLambdaAffine_iff.mp hg
  let Φ : Fin k → ℝ → ℝ := fun i x ↦ slope * x + b_g i
  let a : Fin (k - 1) → ℝ := fun j ↦ a_g ⟨j.1 + 1, by omega⟩
  have hΦ : IsInjectiveIFS Φ := by
    refine isInjectiveIFS_iff.mpr ⟨Dynamics.isHyperbolicIFS_iff.mpr
      ⟨Real.toNNReal |slope|, Real.toNNReal_lt_one.mpr (abs_lt.mpr ⟨hsl1, hsl2⟩), fun i ↦ ?_⟩,
      fun i x y hxy ↦ ?_⟩
    · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.coe_toNNReal _ (abs_nonneg _), Real.dist_eq, Real.dist_eq]
      dsimp [Φ]
      have hsub : (slope * x + b_g i) - (slope * y + b_g i) = slope * (x - y) := by ring
      rw [hsub, abs_mul]
    · dsimp [Φ] at hxy
      exact mul_left_cancel₀ hsl0 (by linarith)
  have ha : a ∈ omegaSimplex k := by
    rw [mem_omegaSimplex_iff]
    intro j₁ j₂ hj
    exact ha_mono (show (⟨j₁.1 + 1, by omega⟩ : Fin (k + 1)) < ⟨j₂.1 + 1, by omega⟩ by
      change j₁.1 + 1 < j₂.1 + 1; omega)
  have hG_agree : ∀ y : Set.Ico (0 : ℝ) 1, piecewiseContraction Φ a (y : ℝ) = (g y : ℝ) := by
    intro y
    obtain ⟨i, hyi⟩ := exists_partition_index_of_strictMono hk ha0 hak y.2
    rw [hg_eq i y hyi]
    by_cases hi0 : i.1 = 0
    · have hlt_a0 : (y : ℝ) < a ⟨0, by omega⟩ := by
        have hfin : (⟨0 + 1, by omega⟩ : Fin (k + 1)) = i.succ := Fin.ext (by dsimp; omega)
        change (y : ℝ) < a_g ⟨0 + 1, by omega⟩; rw [hfin]; exact hyi.2
      rw [piecewiseContraction_of_lt_first hk Φ ha hlt_a0]
      have hi_eq : (⟨0, by omega⟩ : Fin k) = i := Fin.ext hi0.symm
      rw [hi_eq]
    · by_cases hik : i.1 < k - 1
      · have hmem : (y : ℝ) ∈ Set.Ico (a ⟨i.1 - 1, by omega⟩) (a ⟨i.1, hik⟩) := by
          have hfin1 : (⟨(i.1 - 1) + 1, by omega⟩ : Fin (k + 1)) = i.castSucc :=
            Fin.ext (by dsimp; omega)
          have hfin2 : (⟨i.1 + 1, by omega⟩ : Fin (k + 1)) = i.succ := Fin.ext rfl
          change (y : ℝ) ∈ Set.Ico (a_g ⟨(i.1 - 1) + 1, by omega⟩) (a_g ⟨i.1 + 1, by omega⟩)
          rw [hfin1, hfin2]; exact hyi
        rw [piecewiseContraction_of_mem_Ico hk Φ ha i.1 (by omega) hik hmem]
      · have hge_last : a ⟨k - 2, by omega⟩ ≤ (y : ℝ) := by
          have hfin : (⟨(k - 2) + 1, by omega⟩ : Fin (k + 1)) = i.castSucc :=
            Fin.ext (by dsimp; omega)
          change a_g ⟨(k - 2) + 1, by omega⟩ ≤ (y : ℝ); rw [hfin]; exact hyi.1
        rw [piecewiseContraction_of_last_le hk Φ ha hge_last]
        have hi_eq : (⟨k - 1, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
        rw [hi_eq]
  refine ⟨k, hk, Φ, a, hΦ, ha, fun δ hδ ↦ ?_⟩
  have habs_δ : |δ| < ℓ := abs_lt.mpr hδ
  let G_δ : ℝ → ℝ := fun x ↦ piecewiseContraction Φ a x + δ
  have hGδ_val : ∀ y : Set.Ico (0 : ℝ) 1, G_δ (y : ℝ) = (g y : ℝ) + δ := fun y ↦ by
    dsimp [G_δ]; rw [hG_agree y]
  have hGδ_agree : ∀ y : Set.Ico (0 : ℝ) 1, G_δ (y : ℝ) = (rotPerturb g δ y : ℝ) := fun y ↦ by
    rw [hGδ_val y, rotPerturb_apply, coe_intervalRot]
    have hgy := hg_gap y
    exact (Int.fract_eq_self.mpr ⟨by linarith [hgy.1, hδ.1], by linarith [hgy.2, hδ.2]⟩).symm
  have hGδ_iter_agree : ∀ (n : ℕ) (y : Set.Ico (0 : ℝ) 1),
      G_δ^[n] (y : ℝ) = ((rotPerturb g δ)^[n] y : ℝ) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply' G_δ, Function.iterate_succ_apply' (rotPerturb g δ),
        ih, hGδ_agree]
  have hGδ_maps : ∀ u ∈ Set.Ico (0 : ℝ) 1, G_δ u ∈ Set.Icc (ℓ - |δ|) (1 - ℓ + |δ|) := by
    intro u hu
    rw [hGδ_val ⟨u, hu⟩]
    have hgy := hg_gap ⟨u, hu⟩
    exact ⟨by linarith [hgy.1, neg_abs_le δ], by linarith [hgy.2, le_abs_self δ]⟩
  have hC0_mem : b_g ⟨0, by omega⟩ + δ ∈ Set.Icc (ℓ - |δ|) (1 - ℓ + |δ|) := by
    have h0_lt : (0 : ℝ) < a ⟨0, by omega⟩ := by
      rw [← ha0]
      exact ha_mono (show (0 : Fin (k + 1)) < ⟨0 + 1, by omega⟩ by change 0 < 0 + 1; omega)
    have hval : G_δ 0 = b_g ⟨0, by omega⟩ + δ := by
      dsimp [G_δ]
      rw [piecewiseContraction_of_lt_first hk Φ ha h0_lt]
      dsimp [Φ]; ring
    rw [← hval]
    exact hGδ_maps 0 ⟨le_rfl, zero_lt_one⟩
  have hC1_mem : slope + b_g ⟨k - 1, by omega⟩ + δ ∈ Set.Icc (ℓ - |δ|) (1 - ℓ + |δ|) := by
    let last_idx : Fin k := ⟨k - 1, by omega⟩
    have hlast_eq : last_idx.succ = Fin.last k := Fin.ext (by dsimp [last_idx]; omega)
    have hlt_1 : a_g last_idx.castSucc < 1 := by
      rw [← hak, ← hlast_eq]
      exact ha_mono (Fin.castSucc_lt_succ : last_idx.castSucc < last_idx.succ)
    have h0_le : 0 ≤ a_g last_idx.castSucc := by
      rw [← ha0]; exact ha_mono.monotone (Nat.zero_le _)
    have hmem_all : ∀ t : ℝ, a_g last_idx.castSucc ≤ t → t < 1 →
        slope * t + b_g last_idx + δ ∈ Set.Icc (ℓ - |δ|) (1 - ℓ + |δ|) := by
      intro t ht0 ht1
      have ht_Ico : t ∈ Set.Ico (0 : ℝ) 1 := ⟨h0_le.trans ht0, ht1⟩
      have ht_piece : t ∈ Set.Ico (a_g last_idx.castSucc) (a_g last_idx.succ) := by
        rw [hlast_eq, hak]; exact ⟨ht0, ht1⟩
      have hvt : G_δ t = slope * t + b_g last_idx + δ := by
        rw [hGδ_agree ⟨t, ht_Ico⟩, rotPerturb_apply, coe_intervalRot]
        have hgy := hg_gap ⟨t, ht_Ico⟩
        rw [Int.fract_eq_self.mpr ⟨by linarith [hgy.1, hδ.1], by linarith [hgy.2, hδ.2]⟩,
          hg_eq last_idx ⟨t, ht_Ico⟩ ht_piece]
      rw [← hvt]
      exact hGδ_maps t ht_Ico
    have htend_lim :
        Tendsto (fun n : ℕ ↦ slope * (1 - (1 - a_g last_idx.castSucc) / (n + 2 : ℝ)) +
          b_g last_idx + δ) atTop (nhds (slope + b_g last_idx + δ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 - a_g last_idx.castSucc) / (n + 2 : ℝ))
          atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      have h1 : Tendsto (fun n : ℕ ↦ 1 - (1 - a_g last_idx.castSucc) / (n + 2 : ℝ))
          atTop (nhds 1) := by simpa using tendsto_const_nhds.sub h0
      simpa using ((h1.const_mul slope).add_const (b_g last_idx)).add_const δ
    have hev_mem : ∀ᶠ n : ℕ in atTop,
        slope * (1 - (1 - a_g last_idx.castSucc) / (n + 2 : ℝ)) + b_g last_idx + δ ∈
          Set.Icc (ℓ - |δ|) (1 - ℓ + |δ|) := by
      refine Filter.Eventually.of_forall fun n ↦ hmem_all _ ?_ ?_
      · have hpos : (1 - a_g last_idx.castSucc) / (n + 2 : ℝ) ≤ 1 - a_g last_idx.castSucc :=
          div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
      · have hpos : 0 < (1 - a_g last_idx.castSucc) / (n + 2 : ℝ) := by positivity
        linarith
    exact isClosed_Icc.mem_of_tendsto htend_lim hev_mem
  have hGδ_neg : ∀ u : ℝ, u < 0 → G_δ u = slope * u + (b_g ⟨0, by omega⟩ + δ) := by
    intro u hu_neg
    have hu_lt_a0 : u < a ⟨0, by omega⟩ := by
      change u < a_g ⟨0 + 1, by omega⟩
      have h0 : 0 ≤ a_g ⟨0 + 1, by omega⟩ := by
        rw [← ha0]; exact ha_mono.monotone (Nat.zero_le _)
      linarith
    dsimp [G_δ]; rw [piecewiseContraction_of_lt_first hk Φ ha hu_lt_a0]; dsimp [Φ]; ring
  have hGδ_ge1 : ∀ u : ℝ, 1 ≤ u →
      G_δ u = slope * (u - 1) + (slope + b_g ⟨k - 1, by omega⟩ + δ) := by
    intro u hu_ge1
    have hge_last : a ⟨k - 2, by omega⟩ ≤ u := by
      have h1 : a ⟨k - 2, by omega⟩ ≤ 1 := by
        change a_g ⟨(k - 2) + 1, by omega⟩ ≤ 1
        rw [← hak]; exact ha_mono.monotone (Fin.le_last _)
      linarith
    dsimp [G_δ]; rw [piecewiseContraction_of_last_le hk Φ ha hge_last]; dsimp [Φ]; ring
  let d01 : ℝ → ℝ := fun u ↦ max 0 (max (-u) (u - 1))
  have hd01_nn : ∀ u : ℝ, 0 ≤ d01 u := fun u ↦ le_max_left _ _
  have hd01_neg : ∀ u : ℝ, u < 0 → d01 u = -u := fun u hu ↦ by
    dsimp [d01]; rw [max_eq_right (le_max_of_le_left (by linarith)), max_eq_left (by linarith)]
  have hd01_ge1 : ∀ u : ℝ, 1 ≤ u → d01 u = u - 1 := fun u hu ↦ by
    dsimp [d01]; rw [max_eq_right (le_max_of_le_right (by linarith)), max_eq_right (by linarith)]
  have hd01_step : ∀ u : ℝ, u ∉ Set.Ico (0 : ℝ) 1 → d01 (G_δ u) ≤ |slope| * d01 u := by
    intro u hu
    rcases lt_or_ge u 0 with hu_neg | hu_ge
    · have h1 : -G_δ u ≤ |slope| * d01 u := by
        rw [hGδ_neg u hu_neg, hd01_neg u hu_neg]
        have h := le_abs_self (-slope * u)
        rw [abs_mul, abs_neg, abs_of_neg hu_neg] at h
        linarith [hC0_mem.1, sub_pos.mpr habs_δ]
      have h2 : G_δ u - 1 ≤ |slope| * d01 u := by
        rw [hGδ_neg u hu_neg, hd01_neg u hu_neg]
        have h := le_abs_self (slope * u)
        rw [abs_mul, abs_of_neg hu_neg] at h
        linarith [hC0_mem.2, sub_pos.mpr habs_δ]
      exact max_le (mul_nonneg (abs_nonneg _) (hd01_nn u)) (max_le h1 h2)
    · have hu_ge1 : 1 ≤ u := by by_contra! hu_lt1; exact hu ⟨hu_ge, hu_lt1⟩
      have h1 : -G_δ u ≤ |slope| * d01 u := by
        rw [hGδ_ge1 u hu_ge1, hd01_ge1 u hu_ge1]
        have habs : -slope * (u - 1) ≤ |slope| * (u - 1) :=
          (le_abs_self _).trans_eq
            (by rw [abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ u - 1)])
        linarith [hC1_mem.1, sub_pos.mpr habs_δ]
      have h2 : G_δ u - 1 ≤ |slope| * d01 u := by
        rw [hGδ_ge1 u hu_ge1, hd01_ge1 u hu_ge1]
        have habs : slope * (u - 1) ≤ |slope| * (u - 1) :=
          (le_abs_self _).trans_eq (by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ u - 1)])
        linarith [hC1_mem.2, sub_pos.mpr habs_δ]
      exact max_le (mul_nonneg (abs_nonneg _) (hd01_nn u)) (max_le h1 h2)
  have hGδ_enters : ∀ x : ℝ, ∃ n : ℕ, G_δ^[n] x ∈ Set.Ico (0 : ℝ) 1 := by
    intro x
    by_contra! hnever
    have hpow : ∀ n : ℕ, d01 (G_δ^[n] x) ≤ |slope| ^ n * d01 x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        calc d01 (G_δ (G_δ^[n] x))
            ≤ |slope| * d01 (G_δ^[n] x) := hd01_step _ (hnever n)
          _ ≤ |slope| * (|slope| ^ n * d01 x) := mul_le_mul_of_nonneg_left ih (abs_nonneg _)
          _ = |slope| ^ (n + 1) * d01 x := by ring
    have hhalf_pos : 0 < (ℓ - |δ|) / 2 := half_pos (sub_pos.mpr habs_δ)
    have htend : Tendsto (fun n : ℕ ↦ |slope| ^ n * d01 x) atTop (nhds 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _)
          (abs_lt.mpr ⟨hsl1, hsl2⟩)).mul_const (d01 x)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds hhalf_pos))
    have hlt_half : d01 (G_δ^[N] x) < (ℓ - |δ|) / 2 := (hpow N).trans_lt (hN N le_rfl)
    let u := G_δ^[N] x
    have hu_not : u ∉ Set.Ico (0 : ℝ) 1 := hnever N
    have hstep_in : G_δ u ∈ Set.Ico (0 : ℝ) 1 := by
      rcases lt_or_ge u 0 with hu_neg | hu_ge
      · have habs_u : |slope * u| ≤ (ℓ - |δ|) / 2 := by
          calc |slope * u| = |slope| * (-u) := by rw [abs_mul, abs_of_neg hu_neg]
            _ ≤ 1 * d01 u := by
                rw [hd01_neg u hu_neg]
                exact mul_le_mul_of_nonneg_right (abs_lt.mpr ⟨hsl1, hsl2⟩).le (by linarith)
            _ ≤ (ℓ - |δ|) / 2 := by linarith
        rcases abs_le.mp habs_u with ⟨h1, h2⟩
        rw [hGδ_neg u hu_neg]
        exact ⟨by linarith [hC0_mem.1, sub_pos.mpr habs_δ],
          by linarith [hC0_mem.2, hℓ_lt, abs_nonneg δ]⟩
      · have hu_ge1 : 1 ≤ u := by by_contra! h1; exact hu_not ⟨hu_ge, h1⟩
        have habs_u : |slope * (u - 1)| ≤ (ℓ - |δ|) / 2 := by
          calc |slope * (u - 1)| = |slope| * (u - 1) := by
                rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ u - 1)]
            _ ≤ 1 * d01 u := by
                rw [hd01_ge1 u hu_ge1]
                exact mul_le_mul_of_nonneg_right (abs_lt.mpr ⟨hsl1, hsl2⟩).le (by linarith)
            _ ≤ (ℓ - |δ|) / 2 := by linarith
        rcases abs_le.mp habs_u with ⟨h1, h2⟩
        rw [hGδ_ge1 u hu_ge1]
        exact ⟨by linarith [hC1_mem.1, sub_pos.mpr habs_δ],
          by linarith [hC1_mem.2, hℓ_lt, abs_nonneg δ]⟩
    exact hnever (N + 1) (by rw [Function.iterate_succ_apply']; exact hstep_in)
  have hGδ_iter_maps : ∀ (r : ℕ) {u : ℝ},
      u ∈ Set.Ico (0 : ℝ) 1 → G_δ^[r] u ∈ Set.Ico (0 : ℝ) 1 := by
    intro r
    induction r with
    | zero => intro u hu; exact hu
    | succ r ih =>
      intro u hu
      rw [Function.iterate_succ_apply']
      have hm := hGδ_maps _ (ih hu)
      exact ⟨by linarith [hm.1, sub_pos.mpr habs_δ], by linarith [hm.2, hℓ_lt, abs_nonneg δ]⟩
  have hper_in_Ico : ∀ {x : ℝ} {p : ℕ}, 0 < p → Function.IsPeriodicPt G_δ p x →
      x ∈ Set.Ico (0 : ℝ) 1 := by
    intro x p hp hxp
    obtain ⟨n, hn⟩ := hGδ_enters x
    have hsplit : n * p = n * (p - 1) + n := by
      rcases p with _ | p'
      · omega
      · simp [Nat.mul_succ]
    have hx_in : G_δ^[n * p] x ∈ Set.Ico (0 : ℝ) 1 := by
      rw [hsplit, Function.iterate_add_apply]
      exact hGδ_iter_maps _ hn
    rwa [(hxp.const_mul n).eq] at hx_in
  have hap_equiv : IsAsymptoticallyPeriodic (rotPerturb g δ) ↔ IsAsymptoticallyPeriodic G_δ := by
    rw [isAsymptoticallyPeriodic_iff, isAsymptoticallyPeriodic_iff]
    constructor
    · rintro ⟨hfin_per, horb⟩
      rw [finite_setOf_isPeriodicOrbit_iff] at hfin_per ⊢
      refine ⟨(hfin_per.image Subtype.val).subset fun x ⟨p, hp, hxp⟩ ↦ ?_, fun x ↦ ?_⟩
      · refine ⟨⟨x, hper_in_Ico hp hxp⟩, ⟨p, hp, ?_⟩, rfl⟩
        ext; rw [← hGδ_iter_agree]; exact hxp.eq
      · obtain ⟨n₀, hn₀⟩ := hGδ_enters x
        let y₀ : Set.Ico (0 : ℝ) 1 := ⟨G_δ^[n₀] x, hn₀⟩
        obtain ⟨z, ⟨p, hp, hzp⟩, hz_orb⟩ := isPeriodicOrbit_iff.mp (horb y₀)
        refine isPeriodicOrbit_iff.mpr ⟨(z : ℝ), ⟨p, hp, ?_⟩, ?_⟩
        · change G_δ^[p] (z : ℝ) = (z : ℝ); rw [hGδ_iter_agree, hzp.eq]
        · rw [← omegaLimitPt_iterate G_δ n₀ x]
          have hiter_eq : (fun m : ℕ ↦ G_δ^[m] (G_δ^[n₀] x)) =
              fun m : ℕ ↦ ((rotPerturb g δ)^[m] y₀ : ℝ) := by
            ext m; exact hGδ_iter_agree m y₀
          have hlim_sub : omegaLimitPt G_δ (G_δ^[n₀] x) =
              Subtype.val '' omegaLimitPt (rotPerturb g δ) y₀ := by
            apply Set.Subset.antisymm
            · intro u hu
              rw [mem_omegaLimitPt_iff_mapClusterPt, hiter_eq] at hu
              obtain ⟨φ, hφ_mono, hφ_tend⟩ := subseq_tendsto_of_neBot hu
              have hu_mem : u ∈ Set.Icc (ℓ - |δ|) (1 - ℓ + |δ|) := by
                refine isClosed_Icc.mem_of_tendsto hφ_tend
                  (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
                dsimp only [Function.comp_apply]
                have hpos : 1 ≤ φ m := hm.trans (hφ_mono.id_le m)
                have hsplit : φ m = (φ m - 1) + 1 := by omega
                rw [hsplit, Function.iterate_succ_apply', ← hGδ_agree]
                exact hGδ_maps _ ((rotPerturb g δ)^[φ m - 1] y₀).2
              have hu01 : u ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩
              refine ⟨⟨u, hu01⟩, mem_omegaLimitPt_iff_mapClusterPt.mpr ?_, rfl⟩
              have htend_sub : Tendsto ((fun m : ℕ ↦ (rotPerturb g δ)^[m] y₀) ∘ φ) atTop
                  (nhds (⟨u, hu01⟩ : Set.Ico (0 : ℝ) 1)) :=
                isEmbedding_Ico_val.tendsto_nhds_iff.mpr hφ_tend
              exact MapClusterPt.of_comp hφ_mono.tendsto_atTop htend_sub.mapClusterPt
            · rintro _ ⟨w, hw, rfl⟩
              obtain ⟨φ, hφ_mono, hφ_tend⟩ :=
                subseq_tendsto_of_neBot (mem_omegaLimitPt_iff_mapClusterPt.mp hw)
              rw [mem_omegaLimitPt_iff_mapClusterPt, hiter_eq]
              have htend_val : Tendsto ((fun m : ℕ ↦ ((rotPerturb g δ)^[m] y₀ : ℝ)) ∘ φ) atTop
                  (nhds (w : ℝ)) :=
                continuous_subtype_val.continuousAt.tendsto.comp hφ_tend
              exact MapClusterPt.of_comp hφ_mono.tendsto_atTop htend_val.mapClusterPt
          rw [hlim_sub, hz_orb]
          ext u
          simp only [Set.mem_image, Set.mem_range]
          refine ⟨fun ⟨_, ⟨m, rfl⟩, hu⟩ ↦ ⟨m, (hGδ_iter_agree m z).trans hu⟩, fun ⟨m, hm⟩ ↦ ?_⟩
          have hmemR :
              (rotPerturb g δ)^[m] z ∈ Set.range fun n : ℕ ↦ (rotPerturb g δ)^[n] z :=
            ⟨m, rfl⟩
          exact ⟨(rotPerturb g δ)^[m] z, hmemR, (hGδ_iter_agree m z).symm.trans hm⟩
    · rintro ⟨hfin_per, horb⟩
      rw [finite_setOf_isPeriodicOrbit_iff] at hfin_per ⊢
      refine ⟨(hfin_per.preimage Subtype.val_injective.injOn).subset fun y ⟨p, hp, hyp⟩ ↦ ?_,
        fun y ↦ ?_⟩
      · refine ⟨p, hp, ?_⟩
        change G_δ^[p] (y : ℝ) = (y : ℝ); rw [hGδ_iter_agree, hyp.eq]
      · obtain ⟨z, ⟨p, hp, hzp⟩, hz_orb⟩ := isPeriodicOrbit_iff.mp (horb (y : ℝ))
        let z_sub : Set.Ico (0 : ℝ) 1 := ⟨z, hper_in_Ico hp hzp⟩
        refine isPeriodicOrbit_iff.mpr ⟨z_sub, ⟨p, hp, ?_⟩, ?_⟩
        · ext; rw [← hGδ_iter_agree]; exact hzp.eq
        · ext w
          simp only [mem_omegaLimitPt_iff_mapClusterPt, Set.mem_range]
          constructor
          · intro hw
            have hw_real : (w : ℝ) ∈ omegaLimitPt G_δ (y : ℝ) := by
              rw [mem_omegaLimitPt_iff_mapClusterPt]
              obtain ⟨φ, hφ_mono, hφ_tend⟩ := subseq_tendsto_of_neBot hw
              have htend_val : Tendsto ((fun n ↦ G_δ^[n] (y : ℝ)) ∘ φ) atTop (nhds (w : ℝ)) := by
                have hcomp : ((fun n ↦ G_δ^[n] (y : ℝ)) ∘ φ) =
                    Subtype.val ∘ ((fun n ↦ (rotPerturb g δ)^[n] y) ∘ φ) := by
                  ext n; exact hGδ_iter_agree _ y
                rw [hcomp]
                exact continuous_subtype_val.continuousAt.tendsto.comp hφ_tend
              exact MapClusterPt.of_comp hφ_mono.tendsto_atTop htend_val.mapClusterPt
            rw [hz_orb] at hw_real
            obtain ⟨m, hm⟩ := hw_real
            refine ⟨m, Subtype.ext ?_⟩
            rw [← hGδ_iter_agree]; exact hm
          · rintro ⟨m, rfl⟩
            have hm_lim : G_δ^[m] z ∈ omegaLimitPt G_δ (y : ℝ) := by
              rw [hz_orb]; exact ⟨m, rfl⟩
            obtain ⟨φ, hφ_mono, hφ_tend⟩ :=
              subseq_tendsto_of_neBot (mem_omegaLimitPt_iff_mapClusterPt.mp hm_lim)
            have hcomp : Subtype.val ∘ ((fun n ↦ (rotPerturb g δ)^[n] y) ∘ φ) =
                ((fun n ↦ G_δ^[n] (y : ℝ)) ∘ φ) := by
              ext n; exact (hGδ_iter_agree _ y).symm
            have hsub_tend : Tendsto ((fun n ↦ (rotPerturb g δ)^[n] y) ∘ φ) atTop
                (nhds ((rotPerturb g δ)^[m] z_sub)) := by
              rw [isEmbedding_Ico_val.tendsto_nhds_iff, hcomp, ← hGδ_iter_agree]
              exact hφ_tend
            exact MapClusterPt.of_comp hφ_mono.tendsto_atTop hsub_tend.mapClusterPt
  let s := δ / (1 - slope)
  let e : ℝ ≃ₜ ℝ := Homeomorph.addRight s
  have h1_sub_ne : 1 - slope ≠ 0 := sub_ne_zero.mpr hsl2.ne'
  have hconj_real : G_δ = e ∘ piecewiseContraction Φ (shiftBreakpoints a (-s)) ∘ e.symm := by
    ext x
    change piecewiseContraction Φ a x + δ =
      piecewiseContraction Φ (shiftBreakpoints a (-s)) (x + -s) + s
    have hcard_eq :
        (Finset.univ.filter fun j : Fin (k - 1) ↦ shiftBreakpoints a (-s) j ≤ x + -s) =
          (Finset.univ.filter fun j : Fin (k - 1) ↦ a j ≤ x) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [shiftBreakpoints_apply]
      constructor <;> intro h <;> linarith
    have hcard_lt : ∀ (p : Fin (k - 1) → Prop) [DecidablePred p], (Finset.univ.filter p).card < k :=
      fun p _ ↦ (Finset.card_le_univ _).trans_lt (by simp; omega)
    rw [piecewiseContraction_def, piecewiseContraction_def, dite_eq_left (by omega : 0 < k),
      dite_eq_left (by omega : 0 < k)]
    have hidx_eq :
        (⟨(Finset.univ.filter
          fun j : Fin (k - 1) ↦ shiftBreakpoints a (-s) j ≤ x + -s).card,
          hcard_lt _⟩ : Fin k) =
        ⟨(Finset.univ.filter fun j : Fin (k - 1) ↦ a j ≤ x).card, hcard_lt _⟩ := by
      congr 1
      exact congr_arg Finset.card hcard_eq
    rw [hidx_eq]
    dsimp [Φ, s]
    field_simp [h1_sub_ne]; ring
  rw [hap_equiv, hconj_real, isAsymptoticallyPeriodic_conj_iff e]
  have hneg_s : -s = -δ / (1 - slope) := by
    change -(δ / (1 - slope)) = -δ / (1 - slope); ring
  rw [hneg_s]

end DynamicalEquivalence

/-! ### 2. Proof of Theorem A and Concrete Contracted Rotation Witness -/

section TheoremA

private lemma exists_pos_dimH_exceptionalSet_inter_ball_eq_zero {slope : ℝ}
    (hsl1 : -1 < slope) (hsl2 : slope < 1) (hsl0 : slope ≠ 0)
    {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    (hf : IsPiecewiseLambdaAffine slope f) (δ₀ : ℝ) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ dimH (exceptionalSet f ∩ Metric.ball δ₀ ℓ) = 0 := by
  let h := rotPerturb f δ₀
  obtain ⟨c, ℓ, hc, hℓ_pos, hℓ_lt, hc0, hc1, hdisj⟩ :=
    exists_gap_ball_rotPerturb hsl1 hsl2 hf δ₀
  obtain ⟨hg_aff, hg_gap⟩ :=
    isPiecewiseLambdaAffine_conj_intervalRot_of_gap hf hℓ_pos hc0 hc1 hdisj
  let g := rotPerturb (h ∘ intervalRot c) (-c)
  obtain ⟨k, hk, Φ, a, hΦ, ha, h_equiv⟩ :=
    exists_ifs_extension_of_isPiecewiseLambdaAffine_gap hsl1 hsl2 hsl0 hg_aff hℓ_pos hℓ_lt hg_gap
  let w₁c : Set.Ico (0 : ℝ) 1 := ⟨1 - c, by linarith [hc.2], by linarith [hc.1]⟩
  let P_per := {δ ∈ Set.Ioo (-ℓ) ℓ | w₁c ∈ Function.periodicPts (rotPerturb g δ)}
  let B_ifs :=
    {η : ℝ | ¬ IsAsymptoticallyPeriodic (piecewiseContraction Φ (shiftBreakpoints a η))}
  let ψ : ℝ → ℝ := fun δ ↦ -δ / (1 - slope)
  have h1_sub_pos : 0 < 1 - slope := sub_pos.mpr hsl2
  have hdim_B : dimH B_ifs = 0 :=
    dimH_setOf_not_isAsymptoticallyPeriodic_piecewiseContraction hk hΦ ha
  have hdim_P : dimH P_per = 0 :=
    (countable_setOf_mem_periodicPts_rotPerturb hsl1 hsl2 hg_aff hg_gap w₁c).dimH_zero
  have hsub_h : exceptionalSet h ∩ Metric.ball 0 ℓ ⊆ P_per ∪ (ψ ⁻¹' B_ifs) := by
    intro δ ⟨hδ_exc, hδ_ball⟩
    have hδ_Ioo : δ ∈ Set.Ioo (-ℓ) ℓ := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hδ_ball
    by_cases hw₁c : w₁c ∈ Function.periodicPts (rotPerturb g δ)
    · exact Or.inl ⟨hδ_Ioo, hw₁c⟩
    · refine Or.inr ?_
      rw [Set.mem_preimage]
      intro hap_ifs
      rw [mem_exceptionalSet_iff] at hδ_exc
      apply hδ_exc
      exact isAsymptoticallyPeriodic_rotPerturb_of_conj_gap hc hδ_Ioo
        hg_gap hw₁c ((h_equiv δ hδ_Ioo).mpr hap_ifs)
  have hdim_pre : dimH (ψ ⁻¹' B_ifs) = 0 := by
    let ψ_inv : ℝ → ℝ := fun η ↦ -(1 - slope) * η
    have hpre_eq : ψ ⁻¹' B_ifs = ψ_inv '' B_ifs := by
      ext δ
      simp only [Set.mem_preimage, Set.mem_image, ψ, ψ_inv]
      refine ⟨fun h ↦ ⟨-δ / (1 - slope), h, ?_⟩, fun ⟨η, hη, h_eq⟩ ↦ ?_⟩
      · field_simp [h1_sub_pos.ne']
      · subst h_eq
        have hdiv : -(-(1 - slope) * η) / (1 - slope) = η := by
          field_simp [h1_sub_pos.ne']
        rwa [hdiv]
    have hlip : LipschitzWith (Real.toNNReal (1 - slope)) ψ_inv := by
      refine LipschitzWith.of_dist_le_mul fun η₁ η₂ ↦ ?_
      rw [Real.coe_toNNReal _ h1_sub_pos.le, Real.dist_eq, Real.dist_eq]
      dsimp [ψ_inv]
      have hsub : -(1 - slope) * η₁ - -(1 - slope) * η₂ = -(1 - slope) * (η₁ - η₂) := by ring
      rw [hsub, abs_mul, abs_neg, abs_of_pos h1_sub_pos]
    rw [hpre_eq]
    exact nonpos_iff_eq_zero.mp ((hlip.dimH_image_le B_ifs).trans_eq hdim_B)
  have hdim_h : dimH (exceptionalSet h ∩ Metric.ball 0 ℓ) = 0 :=
    nonpos_iff_eq_zero.mp ((dimH_mono hsub_h).trans_eq (by simp [dimH_union, hdim_P, hdim_pre]))
  refine ⟨ℓ, hℓ_pos, ?_⟩
  have himg_eq :
      exceptionalSet f ∩ Metric.ball δ₀ ℓ =
        (fun η ↦ η + δ₀) '' (exceptionalSet h ∩ Metric.ball 0 ℓ) := by
    rw [exceptionalSet_rotPerturb_add f δ₀]
    ext δ
    simp only [Set.mem_inter_iff, Set.mem_image, Metric.mem_ball, Real.dist_eq, sub_zero]
    refine ⟨fun ⟨⟨η, hη, hηδ⟩, hball⟩ ↦ ⟨η, ⟨hη, ?_⟩, hηδ⟩,
      fun ⟨η, ⟨hη, hball⟩, hηδ⟩ ↦ ⟨⟨η, hη, hηδ⟩, ?_⟩⟩
    · rw [← hηδ, add_sub_cancel_right] at hball; exact hball
    · rw [← hηδ, add_sub_cancel_right]; exact hball
  rw [himg_eq, (isometry_add_right δ₀).dimH_image, hdim_h]

/-- **Theorem A (`thmA`)**: For every $-1 < \lambda < 1$ and every piecewise $\lambda$-affine
interval map $f : [0, 1) \to [0, 1)$, the exceptional set
$\mathcal{E}_f = \{\delta \in \mathbb{R} : R_\delta \circ f \text{ is not asymptotically
periodic}\}$ has Hausdorff dimension $0$. -/
theorem dimH_exceptionalSet_eq_zero {slope : ℝ} (hsl1 : -1 < slope) (hsl2 : slope < 1)
    {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    (hf : IsPiecewiseLambdaAffine slope f) :
    dimH (exceptionalSet f) = 0 := by
  by_cases hsl0 : slope = 0
  · obtain ⟨k, hk, a, b, ha0, hak, _, hf_eq⟩ := isPiecewiseLambdaAffine_iff.mp hf
    have hfin_f : (Set.range f).Finite := by
      have hsub_val : Subtype.val '' Set.range f ⊆ Set.range b := by
        rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        obtain ⟨i, hxi⟩ := exists_partition_index_of_strictMono hk ha0 hak x.2
        exact ⟨i, by rw [hf_eq i x hxi, hsl0, zero_mul, zero_add]⟩
      exact ((Set.finite_range b).subset hsub_val).of_finite_image Subtype.val_injective.injOn
    have hempty : exceptionalSet f = ∅ := by
      ext δ
      simp only [mem_exceptionalSet_iff, Set.mem_empty_iff_false, iff_false, not_not]
      have hrange : Set.range (rotPerturb f δ) = intervalRot δ '' Set.range f := by
        ext y
        simp only [Set.mem_range, Set.mem_image, rotPerturb_apply]
        exact ⟨fun ⟨x, hx⟩ ↦ ⟨f x, ⟨x, rfl⟩, hx⟩, fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦ ⟨x, hy⟩⟩
      exact isAsymptoticallyPeriodic_of_finite_range (hrange ▸ hfin_f.image _)
    rw [hempty, dimH_empty]
  · have hloc : ∀ δ₀ ∈ exceptionalSet f,
        ∃ U ∈ nhdsWithin δ₀ (exceptionalSet f), dimH U = 0 := by
      intro δ₀ _
      obtain ⟨ℓ, hℓ_pos, hdim0⟩ :=
        exists_pos_dimH_exceptionalSet_inter_ball_eq_zero hsl1 hsl2 hsl0 hf δ₀
      exact ⟨exceptionalSet f ∩ Metric.ball δ₀ ℓ,
        inter_mem_nhdsWithin _ (Metric.ball_mem_nhds δ₀ hℓ_pos), hdim0⟩
    choose! U hU_nhds hU_dim using hloc
    obtain ⟨S, hS_sub, hS_count, hS_cov⟩ :=
      TopologicalSpace.countable_cover_nhdsWithin hU_nhds
    refine nonpos_iff_eq_zero.mp ?_
    calc dimH (exceptionalSet f)
        ≤ dimH (⋃ δ₀ ∈ S, U δ₀) := dimH_mono hS_cov
      _ = ⨆ δ₀ ∈ S, dimH (U δ₀) := dimH_bUnion hS_count U
      _ ≤ 0 := iSup₂_le fun δ₀ hδ₀ ↦ (hU_dim δ₀ (hS_sub hδ₀)).le

/-- The contracted rotation $f(x) = \{\frac{1}{2}x + \frac{3}{4}\}$ on $[0, 1)$, highlighted in
Section 1 of Gaivão (`arXiv:2211.14140v1`). -/
noncomputable def contractedRotationHalfThreeQuarters (x : Set.Ico (0 : ℝ) 1) :
    Set.Ico (0 : ℝ) 1 :=
  ⟨Int.fract ((1 / 2 : ℝ) * (x : ℝ) + 3 / 4), Int.fract_nonneg _, Int.fract_lt_one _⟩

lemma contractedRotationHalfThreeQuarters_def (x : Set.Ico (0 : ℝ) 1) :
    contractedRotationHalfThreeQuarters x =
      ⟨Int.fract ((1 / 2 : ℝ) * (x : ℝ) + 3 / 4), Int.fract_nonneg _, Int.fract_lt_one _⟩ := by
  rfl

/-- Coercion of `contractedRotationHalfThreeQuarters x` to $\mathbb{R}$ equals
$\{\frac{1}{2}x + \frac{3}{4}\}$. -/
@[simp]
theorem coe_contractedRotationHalfThreeQuarters (x : Set.Ico (0 : ℝ) 1) :
    (contractedRotationHalfThreeQuarters x : ℝ) = Int.fract ((1 / 2 : ℝ) * (x : ℝ) + 3 / 4) := by
  rfl

/-- Concrete intended-domain witness: the contracted rotation
$f(x) = \{\frac{1}{2}x + \frac{3}{4}\}$ on $[0, 1)$ is piecewise $\frac{1}{2}$-affine on the
two-interval partition $0 < \frac{1}{2} < 1$. -/
theorem isPiecewiseLambdaAffine_contractedRotationHalfThreeQuarters :
    IsPiecewiseLambdaAffine (1 / 2 : ℝ) contractedRotationHalfThreeQuarters := by
  refine isPiecewiseLambdaAffine_iff.mpr
    ⟨2, le_rfl, ![0, 1 / 2, 1], ![3 / 4, -1 / 4], rfl, rfl, ?_, fun i x hx ↦ ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
  · fin_cases i
    · have hx' : (0 : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < 1 / 2 := hx
      rw [coe_contractedRotationHalfThreeQuarters]
      exact Int.fract_eq_self.mpr ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    · have hx' : (1 / 2 : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < 1 := hx
      have hfl : ⌊(1 / 2 : ℝ) * (x : ℝ) + 3 / 4⌋ = 1 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hx'.1], by norm_num; linarith [hx'.2]⟩
      rw [coe_contractedRotationHalfThreeQuarters, Int.fract, hfl, Int.cast_one]
      change (1 / 2 : ℝ) * (x : ℝ) + 3 / 4 - 1 = (1 / 2 : ℝ) * (x : ℝ) + (-1 / 4 : ℝ)
      ring

/-- Concrete intended-domain instantiation of Theorem A on the contracted rotation
$f(x) = \{\frac{1}{2}x + \frac{3}{4}\}$ on $[0, 1)$. -/
theorem dimH_exceptionalSet_contractedRotationHalfThreeQuarters :
    dimH (exceptionalSet contractedRotationHalfThreeQuarters) = 0 :=
  dimH_exceptionalSet_eq_zero (by norm_num) (by norm_num)
    isPiecewiseLambdaAffine_contractedRotationHalfThreeQuarters

end TheoremA

end Papers.arxiv_2211_14140
