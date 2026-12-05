module

/- Source paper attribution (adapted work):
   Adapted from: Giovanni Domenico Di Salvo (Giovanni D. Di Salvo), "Extended explanation of
   Orevkov's paper on proper holomorphic embeddings of complements of Cantor sets in C^2 and a
   discussion of their measure", arXiv:2211.05046 (v2), https://arxiv.org/abs/2211.05046
   (DOI: 10.48550/arXiv.2211.05046v2). Copyright (c) 2022 Giovanni Domenico Di Salvo, retained
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensor is implied.
-/

public import «Papers».arxiv_2211_05046.ParameterTower
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Proper Holomorphic Embedding of the Complement of a Zero-Dimensional Cantor Set

This module completes the formalization of Giovanni D. Di Salvo's exposition `arXiv:2211.05046v2`
of S. Yu. Orevkov's theorem (Theorem 1.1 `\label{main}`, Section 4.2 `\label{phe}`, Section 4.3,
and Section 4.4 `\label{orevkovdef}`, `\label{lastdefinition}`):

1. **Open domain and locally uniform holomorphic limit** (Section 4.2): the open complement
   `Papers.arxiv_2211_05046.cantorDomain` of `cantorSetC ε a R` in `OnePoint ℂ`, the pointwise
   limit `Papers.arxiv_2211_05046.gammaAffineLimit`, uniform Cauchy bounds on compact exhaustion
   pieces `compactK ε a R k`, and complex differentiability
   `Papers.arxiv_2211_05046.IsOrevkovTower.differentiableOn_gammaAffineLimit`.
2. **Local and global embedding, shell lower bounds, and properness** (Section 4.2):
   nonvanishing complex derivative and global injectivity of `gammaAffineLimit`, shell norm lower
   bounds on `K_n \ K_{n-1}`
   (`Papers.arxiv_2211_05046.IsOrevkovTower.norm_gammaLimit_shell_lower_bound`), properness
   `Papers.arxiv_2211_05046.IsOrevkovTower.isProperMap_gammaLimit`, and complex-analytic smooth
   embedding `Papers.arxiv_2211_05046.IsOrevkovTower.isSmoothEmbedding_gammaLimit`.
3. **One-point extension and Theorem 1.1** (Sections 1.1, 4.3, and 4.4): continuous extension of
   `gammaLimit` to `OnePoint ℂ` sending `C` to `∞` (`\label{orevkovdef}`), closure-of-poles
   characterization (`\label{lastdefinition}`), and Theorem 1.1 (`\label{main}`) in both
   `EuclideanSpace ℂ (Fin 2)` and `ℂ × ℂ` models.

## Main declarations

* `Papers.arxiv_2211_05046.cantorDomain`,
  `Papers.arxiv_2211_05046.IsOrevkovTower.domain`,
  `Papers.arxiv_2211_05046.gammaAffineLimit`,
  `Papers.arxiv_2211_05046.gammaLimit`.
* `Papers.arxiv_2211_05046.IsOrevkovTower.norm_gammaAffineLimit_sub_self_le_delta`,
  `Papers.arxiv_2211_05046.IsOrevkovTower.tendstoUniformlyOn_gammaAffineHol`,
  `Papers.arxiv_2211_05046.IsOrevkovTower.differentiableOn_gammaAffineLimit`,
  `Papers.arxiv_2211_05046.IsOrevkovTower.deriv_gammaAffineLimit_ne_zero`,
  `Papers.arxiv_2211_05046.IsOrevkovTower.injOn_gammaAffineLimit`.
* `Papers.arxiv_2211_05046.IsOrevkovTower.isProperMap_gammaLimit`,
  `Papers.arxiv_2211_05046.IsOrevkovTower.isSmoothEmbedding_gammaLimit`,
  `Papers.arxiv_2211_05046.IsOrevkovTower.continuous_onePointExtend_gammaLimit`,
  `Papers.arxiv_2211_05046.IsOrevkovTower.preimage_infty_onePointExtend_gammaLimit`.
* `Papers.arxiv_2211_05046.exists_cantorSet_zero_dimH_proper_holomorphic_embedding`,
  `Papers.arxiv_2211_05046.exists_cantorSet_zero_dimH_proper_holomorphic_embedding_prod`.

## Source correspondence

* Section 1.1, Theorem 1.1 (`\label{main}`, `main.tex` lines 117–120):
  `Papers.arxiv_2211_05046.exists_cantorSet_zero_dimH_proper_holomorphic_embedding`,
  `Papers.arxiv_2211_05046.exists_cantorSet_zero_dimH_proper_holomorphic_embedding_prod`.
* Section 4.2 (`\label{phe}`, `\label{proper}`, `main.tex` lines 519–584):
  `Papers.arxiv_2211_05046.cantorDomain`,
  `Papers.arxiv_2211_05046.gammaAffineLimit`,
  `Papers.arxiv_2211_05046.gammaLimit`,
  `Papers.arxiv_2211_05046.IsOrevkovTower.norm_gammaAffineLimit_sub_self_le_delta`,
  `Papers.arxiv_2211_05046.IsOrevkovTower.tendstoUniformlyOn_gammaAffineHol`,
  `Papers.arxiv_2211_05046.IsOrevkovTower.differentiableOn_gammaAffineLimit`,
  `Papers.arxiv_2211_05046.IsOrevkovTower.isProperMap_gammaLimit`,
  `Papers.arxiv_2211_05046.IsOrevkovTower.isSmoothEmbedding_gammaLimit`.
* Section 4.4 (`\label{orevkovdef}`, `\label{lastdefinition}`, `main.tex` lines 614–634):
  `Papers.arxiv_2211_05046.IsOrevkovTower.continuous_onePointExtend_gammaLimit`,
  `Papers.arxiv_2211_05046.IsOrevkovTower.preimage_infty_onePointExtend_gammaLimit`,
  `Papers.arxiv_2211_05046.IsOrevkovTower.tendsto_norm_gammaLimit_atTop_of_mem_cantorSetC`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Manifold NNReal OnePoint

namespace Papers.arxiv_2211_05046

/-! ### 1. Open complement domain and locally uniform holomorphic limit -/

/-- The open complement $U = \overline{\mathbb{C}} \setminus C$ of `cantorSetC ε a R` in the
Riemann sphere `OnePoint ℂ`. -/
noncomputable def cantorDomain {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R) :
    TopologicalSpace.Opens (OnePoint ℂ) :=
  ⟨(cantorSetC ε a R)ᶜ, isOpen_compl_cantorSetC hgen hP⟩

/-- Explicit carrier formula for `cantorDomain`. -/
theorem cantorDomain_def {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R) :
    (cantorDomain hgen hP : Set (OnePoint ℂ)) = (cantorSetC ε a R)ᶜ :=
  rfl

@[simp, grind =]
theorem cantorDomain_coe {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R) :
    (cantorDomain hgen hP : Set (OnePoint ℂ)) = (cantorSetC ε a R)ᶜ :=
  rfl

/-- `∞` never belongs to `cantorDomain hgen hP`. -/
theorem infty_notMem_cantorDomain {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ}
    (hgen : ∀ N, IsGenericPrefix N ε a)
    (hP : ∀ (n : ℕ) (hn1 : 1 ≤ n), HasPairOfPantsStep (hgen (n + 1)) hn1 le_rfl R) :
    (∞ : OnePoint ℂ) ∉ (cantorDomain hgen hP : Set (OnePoint ℂ)) :=
  fun h ↦ h (infty_mem_cantorSetC ε a R)

/-- Pointwise limit $\lim_{n \to \infty} \gamma_n(z)$ in `EuclideanSpace ℂ (Fin 2)` on the affine
complement of `cantorSetC ε a R`. -/
noncomputable def gammaAffineLimit (ε : ℕ → ℝ) (a : ℕ → ℂ) (z : ℂ) :
    EuclideanSpace ℂ (Fin 2) :=
  limUnder atTop (fun n ↦ gammaAffineHol ε a n z)

/-- Explicit `limUnder` formula for `gammaAffineLimit`. -/
theorem gammaAffineLimit_def (ε : ℕ → ℝ) (a : ℕ → ℂ) (z : ℂ) :
    gammaAffineLimit ε a z = limUnder atTop (fun n ↦ gammaAffineHol ε a n z) :=
  rfl

/-- The open complement $\overline{\mathbb{C}} \setminus C$ associated to an `IsOrevkovTower`. -/
noncomputable def IsOrevkovTower.domain {ε : ℕ → ℝ} {a : ℕ → ℂ} {R δ : ℕ → ℝ}
    (hT : IsOrevkovTower ε a R δ) : TopologicalSpace.Opens (OnePoint ℂ) :=
  cantorDomain hT.generic (fun _ ↦ hT.pairOfPants)

namespace IsOrevkovTower

variable {ε : ℕ → ℝ} {a : ℕ → ℂ} {R δ : ℕ → ℝ}

@[simp, grind =]
theorem domain_coe (hT : IsOrevkovTower ε a R δ) :
    (hT.domain : Set (OnePoint ℂ)) = (cantorSetC ε a R)ᶜ :=
  rfl

/-- `∞` never belongs to `hT.domain`. -/
theorem infty_notMem_domain (hT : IsOrevkovTower ε a R δ) :
    (∞ : OnePoint ℂ) ∉ (hT.domain : Set (OnePoint ℂ)) :=
  infty_notMem_cantorDomain hT.generic (fun _ ↦ hT.pairOfPants)

/-- Single-step difference bound `‖gammaAffineHol ε a (n + 1) z - gammaAffineHol ε a n z‖ ≤
δ k / 2 ^ (k + (n + 1))` for `1 ≤ k ≤ n` and `(z : OnePoint ℂ) ∈ compactK ε a R k`
(`main.tex` line 536). -/
theorem norm_gammaAffineHol_succ_sub_le (hT : IsOrevkovTower ε a R δ) {k n : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {z : ℂ} (hz : (z : OnePoint ℂ) ∈ compactK ε a R k) :
    ‖gammaAffineHol ε a (n + 1) z - gammaAffineHol ε a n z‖ ≤
      δ k / (2 : ℝ) ^ (k + (n + 1)) := by
  have hz_reg : (z : OnePoint ℂ) ∈ gammaRegularOpens (hT.generic k) le_rfl :=
    compactK_subset_gammaRegular (hT.generic k) le_rfl R hz
  have hz_mem_Bk : gammaAffineHol ε a k z ∈ bidiskB R k := by
    have hK_pre : (z : OnePoint ℂ) ∈ gammaMap ε a k ⁻¹'
        (((↑) : EuclideanSpace ℂ (Fin 2) → OnePoint _) '' bidiskB R k) := by
      rw [← compactK_eq_preimage_bidisk hk1]
      exact hz
    rw [Set.mem_preimage, gammaMap_coe_eq_gammaAffineHol (hT.generic k) le_rfl hz_reg,
      (OnePoint.coe_injective).mem_set_image] at hK_pre
    exact hK_pre
  have hiter_eq : gammaAffineHol ε a n z =
      iterShearRange ε a (k + 1) n (gammaAffineHol ε a k z) :=
    gammaAffineHol_eq_iterShearRange ε a hkn z
  have hthick := (hT.mem_openThickening_and_norm_iterShearRange_sub_self_le
    (by omega : 1 ≤ k + 1) n hz_mem_Bk).1
  rw [Nat.add_sub_cancel, ← hiter_eq] at hthick
  have hstep := (hT.2.2.2.2.2.2.2.2.2 k (n + 1) (by omega)
    (gammaAffineHol ε a n z) (subset_closure hthick)).2
  rw [gammaAffineHol_succ]
  exact hstep.le

/-- Multi-step Cauchy bound `‖gammaAffineHol ε a m z - gammaAffineHol ε a n z‖ ≤
∑ i ∈ Finset.Ico (n + 1) (m + 1), δ k / 2 ^ (k + i)` for `1 ≤ k ≤ n ≤ m` and
`(z : OnePoint ℂ) ∈ compactK ε a R k`. -/
theorem norm_gammaAffineHol_sub_le (hT : IsOrevkovTower ε a R δ) {k n m : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hnm : n ≤ m) {z : ℂ}
    (hz : (z : OnePoint ℂ) ∈ compactK ε a R k) :
    ‖gammaAffineHol ε a m z - gammaAffineHol ε a n z‖ ≤
      ∑ i ∈ Finset.Ico (n + 1) (m + 1), δ k / (2 : ℝ) ^ (k + i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero =>
    have h_emp : Finset.Ico (n + 1) (n + 0 + 1) = ∅ := Finset.Ico_self (n + 1)
    rw [h_emp, Finset.sum_empty, Nat.add_zero, sub_self, norm_zero]
  | succ l ih =>
    have htri : ‖gammaAffineHol ε a (n + (l + 1)) z - gammaAffineHol ε a n z‖ ≤
        ‖gammaAffineHol ε a (n + l + 1) z - gammaAffineHol ε a (n + l) z‖ +
          ‖gammaAffineHol ε a (n + l) z - gammaAffineHol ε a n z‖ := by
      rw [show n + (l + 1) = n + l + 1 by omega]
      simpa [dist_eq_norm] using dist_triangle
        (gammaAffineHol ε a (n + l + 1) z) (gammaAffineHol ε a (n + l) z) (gammaAffineHol ε a n z)
    have hstep := hT.norm_gammaAffineHol_succ_sub_le hk1 (by omega : k ≤ n + l) hz
    have hih := ih (Nat.le_add_right n l)
    have hsum_top :
        ∑ i ∈ Finset.Ico (n + 1) (n + (l + 1) + 1), δ k / (2 : ℝ) ^ (k + i) =
          (∑ i ∈ Finset.Ico (n + 1) (n + l + 1), δ k / (2 : ℝ) ^ (k + i)) +
            δ k / (2 : ℝ) ^ (k + (n + l + 1)) := by
      rw [show n + (l + 1) + 1 = (n + l + 1) + 1 by omega]
      exact Finset.sum_Ico_succ_top (f := fun i : ℕ ↦ δ k / (2 : ℝ) ^ (k + i)) (by omega)
    linarith

/-- Tail geometric sum bound `∑ i ∈ Finset.Ico (n + 1) (m + 1), δ k / 2 ^ (k + i) ≤
δ k / 2 ^ (k + n)` for `n ≤ m`. -/
private lemma sum_Ico_delta_div_pow_le (hT : IsOrevkovTower ε a R δ) (k n m : ℕ) :
    ∑ i ∈ Finset.Ico (n + 1) (m + 1), δ k / (2 : ℝ) ^ (k + i) ≤
      δ k / (2 : ℝ) ^ (k + n) := by
  rcases lt_or_ge n m with hnm | hmn
  · have hpos : 0 < δ k / (2 : ℝ) ^ (k + n) := div_pos (hT.delta_pos k) (by positivity)
    have hfactor : ∀ i ∈ Finset.Ico (n + 1) (m + 1), δ k / (2 : ℝ) ^ (k + i) =
        (δ k / (2 : ℝ) ^ (k + n)) * (1 / (2 : ℝ) ^ (i - n)) := by
      intro i hi
      have hni : n ≤ i := Nat.le_of_succ_le (Finset.mem_Ico.mp hi).1
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hni
      rw [Nat.add_sub_cancel_left, show k + (n + d) = (k + n) + d by omega, pow_add]
      field_simp
    have hshift :
        ∑ i ∈ Finset.Ico (n + 1) (m + 1), (1 / (2 : ℝ) ^ (i - n)) =
          ∑ d ∈ Finset.Ico 1 (m - n + 1), (1 / (2 : ℝ) ^ d) := by
      refine Finset.sum_bij (fun i _ ↦ i - n) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_Ico] at hi ⊢
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        rw [Finset.mem_Ico] at hi₁ hi₂
        omega
      · intro d hd
        rw [Finset.mem_Ico] at hd
        refine ⟨n + d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel_left n d⟩
      · intro _ _; rfl
    calc ∑ i ∈ Finset.Ico (n + 1) (m + 1), δ k / (2 : ℝ) ^ (k + i)
        = ∑ i ∈ Finset.Ico (n + 1) (m + 1),
            (δ k / (2 : ℝ) ^ (k + n)) * (1 / (2 : ℝ) ^ (i - n)) :=
          Finset.sum_congr rfl fun i hi ↦ hfactor i hi
      _ = (δ k / (2 : ℝ) ^ (k + n)) *
            ∑ i ∈ Finset.Ico (n + 1) (m + 1), (1 / (2 : ℝ) ^ (i - n)) := by
          rw [← Finset.mul_sum]
      _ = (δ k / (2 : ℝ) ^ (k + n)) *
            ∑ d ∈ Finset.Ico 1 (m - n + 1), (1 / (2 : ℝ) ^ d) := by rw [hshift]
      _ ≤ (δ k / (2 : ℝ) ^ (k + n)) * 1 := by
          gcongr
          have hgeom : ∑ d ∈ Finset.Ico 1 (m - n + 1), (1 / (2 : ℝ)) ^ d =
              1 - (1 / (2 : ℝ)) ^ (m - n) := by
            induction (m - n) with
            | zero => simp
            | succ r ihr =>
              rw [show r + 1 + 1 = (r + 1) + 1 by rfl,
                Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1), ihr]
              ring
          have hsum_eq : ∑ d ∈ Finset.Ico 1 (m - n + 1), (1 / (2 : ℝ) ^ d) =
              1 - (1 / (2 : ℝ)) ^ (m - n) := by
            simpa [one_div_pow] using hgeom
          rw [hsum_eq]
          have hnonneg : 0 ≤ (1 / (2 : ℝ)) ^ (m - n) := by positivity
          linarith
      _ = δ k / (2 : ℝ) ^ (k + n) := mul_one _
  · have h_emp : Finset.Ico (n + 1) (m + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [h_emp, Finset.sum_empty]
    exact div_nonneg (hT.delta_pos k).le (by positivity)

/-- Pointwise convergence `gammaAffineHol ε a n z → gammaAffineLimit ε a z` for every
`z ∈ affineDomain hT.domain`. -/
theorem tendsto_gammaAffineHol (hT : IsOrevkovTower ε a R δ) {z : ℂ}
    (hz : z ∈ affineDomain hT.domain) :
    Tendsto (fun n ↦ gammaAffineHol ε a n z) atTop (𝓝 (gammaAffineLimit ε a z)) := by
  have hz_union : (z : OnePoint ℂ) ∈ ⋃ k : ℕ, compactK ε a R k := by
    rw [← compl_cantorSetC_eq_iUnion_compactK]
    exact hz
  obtain ⟨k₀, hzk₀⟩ := Set.mem_iUnion.mp hz_union
  let k : ℕ := max 1 k₀
  have hk1 : 1 ≤ k := le_max_left 1 k₀
  have hzk : (z : OnePoint ℂ) ∈ compactK ε a R k :=
    compactK_mono hT.generic (fun _ ↦ hT.pairOfPants) (le_max_right 1 k₀) hzk₀
  have hcauchy : CauchySeq (fun n ↦ gammaAffineHol ε a n z) := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    have hpow_lim : Tendsto (fun n : ℕ ↦ δ k / (2 : ℝ) ^ (k + n)) atTop (𝓝 0) := by
      have hhalf : Tendsto (fun n : ℕ ↦ (1 / (2 : ℝ)) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      have hmul : Tendsto (fun n : ℕ ↦ (δ k / (2 : ℝ) ^ k) * (1 / (2 : ℝ)) ^ n) atTop (𝓝 0) := by
        simpa using hhalf.const_mul (δ k / (2 : ℝ) ^ k)
      refine hmul.congr fun n ↦ ?_
      rw [pow_add, one_div_pow]
      ring
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp hpow_lim).2 η hη)
    refine ⟨max k N₀, fun m hm n hn ↦ ?_⟩
    have hbound : ∀ {p q : ℕ}, max k N₀ ≤ p → p ≤ q →
        dist (gammaAffineHol ε a q z) (gammaAffineHol ε a p z) < η := by
      intro p q hp hpq
      have hkp : k ≤ p := (le_max_left k N₀).trans hp
      have hdiff := (hT.norm_gammaAffineHol_sub_le hk1 hkp hpq hzk).trans
        (hT.sum_Ico_delta_div_pow_le k p q)
      rw [dist_eq_norm]
      exact hdiff.trans_lt (hN₀ p ((le_max_right k N₀).trans hp))
    rcases le_total n m with hnm | hmn
    · exact hbound hn hnm
    · rw [dist_comm]
      exact hbound hm hmn
  exact hcauchy.tendsto_limUnder

/-- Limit tail bound `‖gammaAffineLimit ε a z - gammaAffineHol ε a n z‖ ≤ δ k / 2 ^ (k + n)` for
`1 ≤ k ≤ n` and `(z : OnePoint ℂ) ∈ compactK ε a R k`. -/
theorem norm_gammaAffineLimit_sub_gammaAffineHol_le (hT : IsOrevkovTower ε a R δ)
    {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {z : ℂ}
    (hz : (z : OnePoint ℂ) ∈ compactK ε a R k) :
    ‖gammaAffineLimit ε a z - gammaAffineHol ε a n z‖ ≤ δ k / (2 : ℝ) ^ (k + n) := by
  have hz_dom : z ∈ affineDomain hT.domain := by
    change (z : OnePoint ℂ) ∈ (cantorSetC ε a R)ᶜ
    rw [compl_cantorSetC_eq_iUnion_compactK]
    exact Set.mem_iUnion.mpr ⟨k, hz⟩
  have hlim : Tendsto (fun m ↦ ‖gammaAffineHol ε a m z - gammaAffineHol ε a n z‖) atTop
      (𝓝 ‖gammaAffineLimit ε a z - gammaAffineHol ε a n z‖) :=
    ((hT.tendsto_gammaAffineHol hz_dom).sub_const (gammaAffineHol ε a n z)).norm
  refine le_of_tendsto hlim (eventually_atTop.mpr ⟨n, fun m hnm ↦ ?_⟩)
  exact (hT.norm_gammaAffineHol_sub_le hk1 hkn hnm hz).trans (hT.sum_Ico_delta_div_pow_le k n m)

/-- **Compact perturbation bound (`main.tex` lines 550–552):** for `1 ≤ k` and
`(z : OnePoint ℂ) ∈ compactK ε a R k`,
`‖gammaAffineLimit ε a z - gammaAffineHol ε a k z‖ ≤ δ k / 2 ^ (2 * k) ≤ δ k`. -/
theorem norm_gammaAffineLimit_sub_self_le_delta (hT : IsOrevkovTower ε a R δ)
    {k : ℕ} (hk1 : 1 ≤ k) {z : ℂ} (hz : (z : OnePoint ℂ) ∈ compactK ε a R k) :
    ‖gammaAffineLimit ε a z - gammaAffineHol ε a k z‖ ≤ δ k / (2 : ℝ) ^ (2 * k) ∧
      ‖gammaAffineLimit ε a z - gammaAffineHol ε a k z‖ ≤ δ k := by
  have hle := hT.norm_gammaAffineLimit_sub_gammaAffineHol_le hk1 le_rfl hz
  rw [show k + k = 2 * k by omega] at hle
  have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := one_le_pow₀ (by norm_num)
  exact ⟨hle, hle.trans (div_le_self (hT.delta_pos k).le hpow_ge)⟩

/-- Uniform convergence `gammaAffineHol ε a → gammaAffineLimit ε a` on each compact exhaustion
piece `OnePoint.some ⁻¹' compactK ε a R k` (`1 ≤ k`, `main.tex` line 543). -/
theorem tendstoUniformlyOn_gammaAffineHol (hT : IsOrevkovTower ε a R δ) {k : ℕ} (hk1 : 1 ≤ k) :
    TendstoUniformlyOn (gammaAffineHol ε a) (gammaAffineLimit ε a) atTop
      (OnePoint.some ⁻¹' compactK ε a R k) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  have hpow_lim : Tendsto (fun n : ℕ ↦ δ k / (2 : ℝ) ^ (k + n)) atTop (𝓝 0) := by
    have hhalf : Tendsto (fun n : ℕ ↦ (1 / (2 : ℝ)) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have hmul : Tendsto (fun n : ℕ ↦ (δ k / (2 : ℝ) ^ k) * (1 / (2 : ℝ)) ^ n) atTop (𝓝 0) := by
      simpa using hhalf.const_mul (δ k / (2 : ℝ) ^ k)
    refine hmul.congr fun n ↦ ?_
    rw [pow_add, one_div_pow]
    ring
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp hpow_lim).2 η hη)
  refine eventually_atTop.mpr ⟨max k N₀, fun n hn z hz ↦ ?_⟩
  rw [dist_eq_norm]
  exact (hT.norm_gammaAffineLimit_sub_gammaAffineHol_le hk1
    ((le_max_left k N₀).trans hn) hz).trans_lt (hN₀ n ((le_max_right k N₀).trans hn))

/-- Complex differentiability (`DifferentiableOn ℂ`) of `gammaAffineLimit ε a` on
`affineDomain hT.domain` (`main.tex` lines 544–547). -/
theorem differentiableOn_gammaAffineLimit (hT : IsOrevkovTower ε a R δ) :
    DifferentiableOn ℂ (gammaAffineLimit ε a) (affineDomain hT.domain) := by
  intro z₀ hz₀
  have hz₀_int : (z₀ : OnePoint ℂ) ∈ ⋃ k : ℕ, interior (compactK ε a R k) := by
    rw [iUnion_interior_compactK_eq hT.generic (fun _ ↦ hT.pairOfPants),
      ← compl_cantorSetC_eq_iUnion_compactK]
    exact hz₀
  obtain ⟨k₀, hzk₀⟩ := Set.mem_iUnion.mp hz₀_int
  let k : ℕ := max 1 k₀
  have hk1 : 1 ≤ k := le_max_left 1 k₀
  have hzk : (z₀ : OnePoint ℂ) ∈ interior (compactK ε a R k) :=
    interior_mono (compactK_mono hT.generic (fun _ ↦ hT.pairOfPants) (le_max_right 1 k₀)) hzk₀
  let V : Set ℂ := interior (OnePoint.some ⁻¹' compactK ε a R k)
  have hV_open : IsOpen V := isOpen_interior
  have hz₀_V : z₀ ∈ V :=
    preimage_interior_subset_interior_preimage OnePoint.continuous_coe hzk
  have hV_sub_K : V ⊆ OnePoint.some ⁻¹' compactK ε a R k := interior_subset
  have hunif : TendstoUniformlyOn (gammaAffineHol ε a) (gammaAffineLimit ε a) atTop V :=
    (hT.tendstoUniformlyOn_gammaAffineHol hk1).mono hV_sub_K
  have hdiff_seq : ∀ᶠ n in atTop, DifferentiableOn ℂ (gammaAffineHol ε a n) V := by
    refine eventually_atTop.mpr ⟨k, fun n hnk ↦ ?_⟩
    have hV_reg : V ⊆ affineDomain (gammaRegularOpens (hT.generic n) le_rfl) :=
      hV_sub_K.trans
        ((Set.preimage_mono (compactK_mono hT.generic (fun _ ↦ hT.pairOfPants) hnk)).trans
          (Set.preimage_mono (compactK_subset_gammaRegular (hT.generic n) le_rfl R)))
    exact (differentiableOn_gammaAffineHol (hT.generic n) le_rfl).mono hV_reg
  have hdiff_V : DifferentiableOn ℂ (gammaAffineLimit ε a) V :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn hdiff_seq hV_open
  exact (hdiff_V.differentiableAt (hV_open.mem_nhds hz₀_V)).differentiableWithinAt

/-! ### 2. Local and global embedding properties of `gammaAffineLimit` -/

/-- For every `k ≥ 1`, `gammaAffineLimit ε a` has nonvanishing derivative, is injective, and is a
topological embedding on `OnePoint.some ⁻¹' compactK ε a R (k - 1)` (`main.tex` lines 548–553). -/
theorem local_embedding_on_compactK (hT : IsOrevkovTower ε a R δ) {k : ℕ} (hk1 : 1 ≤ k) :
    (∀ z ∈ OnePoint.some ⁻¹' compactK ε a R (k - 1), deriv (gammaAffineLimit ε a) z ≠ 0) ∧
    Set.InjOn (gammaAffineLimit ε a) (OnePoint.some ⁻¹' compactK ε a R (k - 1)) ∧
    Topology.IsEmbedding
      ((OnePoint.some ⁻¹' compactK ε a R (k - 1)).domRestrict (gammaAffineLimit ε a)) := by
  have hint_sub : interior (OnePoint.some ⁻¹' compactK ε a R k) ⊆ affineDomain hT.domain := by
    refine interior_subset.trans fun z hz ↦ ?_
    change (z : OnePoint ℂ) ∈ (cantorSetC ε a R)ᶜ
    rw [compl_cantorSetC_eq_iUnion_compactK]
    exact Set.mem_iUnion.mpr ⟨k, hz⟩
  exact hT.2.2.2.2.2.2.2.2.1 k hk1 (gammaAffineLimit ε a)
    (hT.differentiableOn_gammaAffineLimit.mono hint_sub)
    (fun z hz ↦ (hT.norm_gammaAffineLimit_sub_self_le_delta hk1
      (interior_subset (s := OnePoint.some ⁻¹' compactK ε a R k) hz)).2)

/-- Everywhere nonvanishing complex derivative of `gammaAffineLimit ε a` on
`affineDomain hT.domain`. -/
theorem deriv_gammaAffineLimit_ne_zero (hT : IsOrevkovTower ε a R δ) {z : ℂ}
    (hz : z ∈ affineDomain hT.domain) :
    deriv (gammaAffineLimit ε a) z ≠ 0 := by
  have hz_union : (z : OnePoint ℂ) ∈ ⋃ m : ℕ, compactK ε a R m := by
    rw [← compl_cantorSetC_eq_iUnion_compactK]
    exact hz
  obtain ⟨m, hzm⟩ := Set.mem_iUnion.mp hz_union
  have hk1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
  exact (hT.local_embedding_on_compactK hk1).1 z hzm

/-- Global injectivity of `gammaAffineLimit ε a` on `affineDomain hT.domain`
(`main.tex` line 554). -/
theorem injOn_gammaAffineLimit (hT : IsOrevkovTower ε a R δ) :
    Set.InjOn (gammaAffineLimit ε a) (affineDomain hT.domain) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have hz₁_union : (z₁ : OnePoint ℂ) ∈ ⋃ m : ℕ, compactK ε a R m := by
    rw [← compl_cantorSetC_eq_iUnion_compactK]
    exact hz₁
  have hz₂_union : (z₂ : OnePoint ℂ) ∈ ⋃ m : ℕ, compactK ε a R m := by
    rw [← compl_cantorSetC_eq_iUnion_compactK]
    exact hz₂
  obtain ⟨m₁, hzm₁⟩ := Set.mem_iUnion.mp hz₁_union
  obtain ⟨m₂, hzm₂⟩ := Set.mem_iUnion.mp hz₂_union
  let m : ℕ := max m₁ m₂
  have hmono := compactK_mono hT.generic (fun _ ↦ hT.pairOfPants)
  have hz₁m : z₁ ∈ OnePoint.some ⁻¹' compactK ε a R ((m + 1) - 1) :=
    hmono (le_max_left m₁ m₂) hzm₁
  have hz₂m : z₂ ∈ OnePoint.some ⁻¹' compactK ε a R ((m + 1) - 1) :=
    hmono (le_max_right m₁ m₂) hzm₂
  exact (hT.local_embedding_on_compactK (Nat.le_add_left 1 m)).2.1 hz₁m hz₂m heq

end IsOrevkovTower

/-! ### 3. Proper holomorphic embedding `gammaLimit`, extensions, and Theorem 1.1 -/

/-- The limit holomorphic map $\gamma : \overline{\mathbb{C}} \setminus C \to \mathbb{C}^2$ on
`hT.domain` (`main.tex` line 546). -/
noncomputable def gammaLimit {ε : ℕ → ℝ} {a : ℕ → ℂ} {R δ : ℕ → ℝ}
    (hT : IsOrevkovTower ε a R δ) : hT.domain → EuclideanSpace ℂ (Fin 2) :=
  liftFromAffine hT.domain (gammaAffineLimit ε a)

namespace IsOrevkovTower

variable {ε : ℕ → ℝ} {a : ℕ → ℂ} {R δ : ℕ → ℝ}

/-- Complex differentiability (`MDifferentiable`) of `gammaLimit hT` on `hT.domain`. -/
theorem mdifferentiable_gammaLimit (hT : IsOrevkovTower ε a R δ) :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) (gammaLimit hT) :=
  mdifferentiable_liftFromAffine hT.domain hT.infty_notMem_domain
    hT.differentiableOn_gammaAffineLimit

/-- Complex analyticity (`ContMDiff ... ω`) of `gammaLimit hT` on `hT.domain`. -/
theorem contMDiff_gammaLimit (hT : IsOrevkovTower ε a R δ) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) ω (gammaLimit hT) :=
  contMDiff_liftFromAffine hT.domain hT.infty_notMem_domain
    hT.differentiableOn_gammaAffineLimit

/-- **Shell lower bound for the limit map (`main.tex` line 564):** for `n ≥ 3` and
`z ∈ compactK ε a R n \ compactK ε a R (n - 1)`,
`R (n - 3) + 3 / 4 ≤ ‖gammaLimit hT ⟨z, hz⟩‖`. -/
theorem norm_gammaLimit_shell_lower_bound (hT : IsOrevkovTower ε a R δ) {n : ℕ} (hn3 : 3 ≤ n)
    {z : OnePoint ℂ} (hz : z ∈ (hT.domain : Set (OnePoint ℂ)))
    (hshell : z ∈ compactK ε a R n \ compactK ε a R (n - 1)) :
    R (n - 3) + 3 / 4 ≤ ‖gammaLimit hT ⟨z, hz⟩‖ := by
  have hz_ne_inf : z ≠ (∞ : OnePoint ℂ) := fun hinf ↦
    hT.infty_notMem_domain (hinf ▸ hz)
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hz_ne_inf
  have hval_eq : gammaLimit hT ⟨(w : OnePoint ℂ), hz⟩ = gammaAffineLimit ε a w :=
    liftFromAffine_coe hT.domain (gammaAffineLimit ε a) hz
  rw [hval_eq]
  have hlim : Tendsto (fun j : ℕ ↦ ‖gammaAffineHol ε a (n + j) w‖) atTop
      (𝓝 ‖gammaAffineLimit ε a w‖) := by
    simpa only [Function.comp_def, Nat.add_comm] using
      ((hT.tendsto_gammaAffineHol hz).comp (tendsto_add_atTop_nat n)).norm
  refine ge_of_tendsto hlim (Eventually.of_forall fun j ↦ ?_)
  exact (hT.tail_shell_lower_bound hn3 j hshell).le

/-- **Properness of `gammaLimit hT` (`main.tex` lines 555–584):**
`gammaLimit hT : hT.domain → EuclideanSpace ℂ (Fin 2)` is a proper continuous map. -/
theorem isProperMap_gammaLimit (hT : IsOrevkovTower ε a R δ) :
    IsProperMap (gammaLimit hT) :=
  isProperMap_of_exhaustion_shell_lower_bound
    (compactK_zero ε a R)
    (fun n ↦ isCompact_compactK (hT.generic n) le_rfl R)
    (fun n ↦ compactK_mono hT.generic (fun _ ↦ hT.pairOfPants) (Nat.le_succ n))
    (compl_cantorSetC_eq_iUnion_compactK ε a R).symm
    hT.tendsto_R_atTop
    hT.mdifferentiable_gammaLimit.continuous
    (fun _ hn3 _ hz hshell ↦
      (by linarith [hT.norm_gammaLimit_shell_lower_bound hn3 hz hshell] :
        R (_ - 3) ≤ ‖gammaLimit hT ⟨_, hz⟩‖))

/-- **Proper holomorphic smooth embedding (`main.tex` line 554):** `gammaLimit hT` is a
complex-analytic smooth embedding (`Manifold.IsSmoothEmbedding 𝓘(ℂ, ℂ)
𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) ω`). -/
theorem isSmoothEmbedding_gammaLimit (hT : IsOrevkovTower ε a R δ) :
    Manifold.IsSmoothEmbedding 𝓘(ℂ, ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) ω (gammaLimit hT) :=
  isSmoothEmbedding_liftFromAffine_of_isProperMap
    hT.domain hT.infty_notMem_domain hT.differentiableOn_gammaAffineLimit
    (fun _ hz ↦ hT.deriv_gammaAffineLimit_ne_zero hz)
    hT.injOn_gammaAffineLimit hT.isProperMap_gammaLimit

/-- Continuous extension of `gammaLimit hT` across `cantorSetC ε a R` into
`OnePoint (EuclideanSpace ℂ (Fin 2))` sending `cantorSetC ε a R` to `∞` (Section 4.4,
`main.tex` lines 619–623). -/
theorem continuous_onePointExtend_gammaLimit (hT : IsOrevkovTower ε a R δ) :
    Continuous (onePointExtend (cantorSetC ε a R) (gammaLimit hT)) :=
  continuous_onePointExtend_of_isProperMap (cantorSetC ε a R)
    (isClosed_cantorSetC hT.generic (fun _ ↦ hT.pairOfPants)) hT.isProperMap_gammaLimit

/-- **Equation (4.7) (`\label{orevkovdef}`):** under the continuous extension
`onePointExtend (cantorSetC ε a R) (gammaLimit hT)`, the preimage of `∞` equals
`cantorSetC ε a R`. -/
theorem preimage_infty_onePointExtend_gammaLimit (hT : IsOrevkovTower ε a R δ) :
    onePointExtend (cantorSetC ε a R) (gammaLimit hT) ⁻¹'
      {(∞ : OnePoint (EuclideanSpace ℂ (Fin 2)))} = cantorSetC ε a R :=
  preimage_infty_onePointExtend (cantorSetC ε a R) (gammaLimit hT)

/-- Boundary norm blowup (`main.tex` line 621): `‖gammaLimit hT x‖ → +∞` as `x` approaches any
point `z₀ ∈ cantorSetC ε a R`. -/
theorem tendsto_norm_gammaLimit_atTop_of_mem_cantorSetC (hT : IsOrevkovTower ε a R δ)
    {z₀ : OnePoint ℂ} (hz₀ : z₀ ∈ cantorSetC ε a R) :
    Tendsto (fun x : hT.domain ↦ ‖gammaLimit hT x‖) (comap Subtype.val (𝓝 z₀)) atTop :=
  tendsto_norm_atTop_of_isProperMap (cantorSetC ε a R)
    (isClosed_cantorSetC hT.generic (fun _ ↦ hT.pairOfPants)) hT.isProperMap_gammaLimit hz₀

end IsOrevkovTower

/-- **Theorem 1.1 (`\label{main}`, `main.tex` lines 117–120):** there exists a closed Cantor set
$C \subset \overline{\mathbb{C}}$ of Hausdorff dimension zero ($\dim_H(C) = 0$) and a proper
holomorphic (complex-analytic) smooth embedding
$\gamma : \overline{\mathbb{C}} \setminus C \hookrightarrow \mathbb{C}^2$ into complex Euclidean
2-space `EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_cantorSet_zero_dimH_proper_holomorphic_embedding :
    ∃ (C : Set (OnePoint ℂ)) (hC : IsClosed C),
      IsCantorSet C ∧
      dimH C = 0 ∧
      dimH (OnePoint.some ⁻¹' C) = 0 ∧
      ∃ γ : (⟨Cᶜ, hC.isOpen_compl⟩ : TopologicalSpace.Opens (OnePoint ℂ)) →
          EuclideanSpace ℂ (Fin 2),
        IsProperMap γ ∧
        Manifold.IsSmoothEmbedding 𝓘(ℂ, ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) ω γ := by
  obtain ⟨ε, a, R, δ, hT⟩ := exists_orevkovTower
  refine ⟨cantorSetC ε a R, isClosed_cantorSetC hT.generic (fun _ ↦ hT.pairOfPants),
    isCantorSet_cantorSetC hT.generic (fun _ ↦ hT.poleDiskDecomp) (fun _ ↦ hT.pairOfPants),
    dimH_cantorSetC_eq_zero hT.generic (fun _ ↦ hT.poleDiskDecomp),
    dimH_affine_cantorSetC_eq_zero hT.generic (fun _ ↦ hT.poleDiskDecomp),
    gammaLimit hT, hT.isProperMap_gammaLimit, hT.isSmoothEmbedding_gammaLimit⟩

/-- **Theorem 1.1 (`\label{main}`, `ℂ × ℂ` model):** there exists a closed Cantor set
$C \subset \overline{\mathbb{C}}$ of Hausdorff dimension zero ($\dim_H(C) = 0$) and a proper
holomorphic (complex-analytic) smooth embedding
$\gamma : \overline{\mathbb{C}} \setminus C \hookrightarrow \mathbb{C} \times \mathbb{C}$. -/
theorem exists_cantorSet_zero_dimH_proper_holomorphic_embedding_prod :
    ∃ (C : Set (OnePoint ℂ)) (hC : IsClosed C),
      IsCantorSet C ∧
      dimH C = 0 ∧
      dimH (OnePoint.some ⁻¹' C) = 0 ∧
      ∃ γ : (⟨Cᶜ, hC.isOpen_compl⟩ : TopologicalSpace.Opens (OnePoint ℂ)) → ℂ × ℂ,
        IsProperMap γ ∧
        Manifold.IsSmoothEmbedding 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ω γ := by
  obtain ⟨C, hC, hCantor, hdim, hdim_aff, γ, hprop, hemb⟩ :=
    exists_cantorSet_zero_dimH_proper_holomorphic_embedding
  refine ⟨C, hC, hCantor, hdim, hdim_aff, complex2LinearEquivProd ∘ γ,
    isProperMap_complex2LinearEquivProd_comp_iff.mpr hprop,
    isSmoothEmbedding_complex2LinearEquivProd_comp_iff.mpr hemb⟩

end Papers.arxiv_2211_05046
