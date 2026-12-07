module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Ching-pei Lee,
   "Global convergence and acceleration of projection methods for feasibility problems involving
   union convex sets", arXiv:2202.10052, https://arxiv.org/abs/2202.10052. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10052.PdmcGlobal

import TauCeti.Data.EReal.Operations

/-!
# Accelerated PDMC and Component-Identification Algorithms

Formalizes Section 5.5 (active component triple domains , consecutive active-set
indicator , Algorithm 2  and its subsequential
convergence theorems, and Algorithm 3  with active triple identification) of
Jan Harold Alcantara and Ching-pei Lee, *Global convergence and acceleration of projection methods
for feasibility problems involving union convex sets* (`arXiv:2202.10052v4`,
`pm-lcp.tex`, lines 3660–3775), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_10052.activeTripleDom`, `Papers.arxiv_2202_10052.sameActiveIndicator`.
- `Papers.arxiv_2202_10052.IsAccelPdmcSeq`,
  `Papers.arxiv_2202_10052.isAccelPdmcSeq_of_isFixedPtSeq`,
  `Papers.arxiv_2202_10052.isAccelFixedPtSeq_of_isAccelPdmcSeq`,
  `Papers.arxiv_2202_10052.bounded_and_cluster_mem_fixedPoints_of_isAccelPdmcSeq`,
  `Papers.arxiv_2202_10052.bounded_and_cluster_mem_fixedPoints_of_isAccelPdmcSeq_of_convex`.
- `Papers.arxiv_2202_10052.IsPdmcPlusStep`, `Papers.arxiv_2202_10052.IsPdmcPlusRun`,
  `Papers.arxiv_2202_10052.isPdmcPlusRun_unchanged_bounds`.
- `Papers.arxiv_2202_10052.isClosed_activeTripleDom_of_common_dom`,
  `Papers.arxiv_2202_10052.iUnion_activeTripleDom`,
  `Papers.arxiv_2202_10052.eventually_activeIndices_activeTripleDom_subset`.

## Source correspondence

- ,  (`pm-lcp.tex` lines 3660–3680): `activeTripleDom`,
  `sameActiveIndicator`.
-  (lines 3681–3712): `IsAccelPdmcSeq`,
  `isAccelPdmcSeq_of_isFixedPtSeq`, `isAccelFixedPtSeq_of_isAccelPdmcSeq`,
  `bounded_and_cluster_mem_fixedPoints_of_isAccelPdmcSeq`,
  `bounded_and_cluster_mem_fixedPoints_of_isAccelPdmcSeq_of_convex`.
-  and component identification (lines 3713–3775): `IsPdmcPlusStep`,
  `IsPdmcPlusRun`, `isPdmcPlusRun_unchanged_bounds`, `isClosed_activeTripleDom_of_common_dom`,
  `iUnion_activeTripleDom`, `eventually_activeIndices_activeTripleDom_subset`.

## Source notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_10052

open Filter Set Topology Optimization SetValuedMap
open scoped ENNReal NNReal RealInnerProductSpace

section AccelerationAndIdentification

/-- Active component triple domain $\hat{D}_{(i,j,m)} = D_i(f) \cap D_j(g) \cap D_m(h)$. -/
def activeTripleDom {E ιI ιJ ιM : Type*} (fᵢ : ιI → E → ℝ) (gⱼ : ιJ → E → EReal)
    (hₘ : ιM → E → ℝ) (p : ιI × ιJ × ιM) : Set E :=
  activeMinLocus fᵢ p.1 ∩ {w | (⨅ k, gⱼ k w) ≠ ⊤ ∧ (⨅ k, gⱼ k w) = gⱼ p.2.1 w} ∩
    activeMaxLocus hₘ p.2.2

theorem activeTripleDom_def {E ιI ιJ ιM : Type*} (fᵢ : ιI → E → ℝ) (gⱼ : ιJ → E → EReal)
    (hₘ : ιM → E → ℝ) (p : ιI × ιJ × ιM) :
    activeTripleDom fᵢ gⱼ hₘ p =
      activeMinLocus fᵢ p.1 ∩ {w | (⨅ k, gⱼ k w) ≠ ⊤ ∧ (⨅ k, gⱼ k w) = gⱼ p.2.1 w} ∩
        activeMaxLocus hₘ p.2.2 := by rfl

@[simp, grind =]
theorem mem_activeTripleDom_iff {E ιI ιJ ιM : Type*} {fᵢ : ιI → E → ℝ} {gⱼ : ιJ → E → EReal}
    {hₘ : ιM → E → ℝ} {p : ιI × ιJ × ιM} {w : E} :
    w ∈ activeTripleDom fᵢ gⱼ hₘ p ↔
      w ∈ activeMinLocus fᵢ p.1 ∧ (⨅ k, gⱼ k w) ≠ ⊤ ∧ (⨅ k, gⱼ k w) = gⱼ p.2.1 w ∧
        w ∈ activeMaxLocus hₘ p.2.2 := by
  simp only [activeTripleDom_def, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]

/-- Consecutive active-component agreement indicator $\chi_k$. -/
def sameActiveIndicator {E ιI ιJ ιM : Type*} (fᵢ : ιI → E → ℝ) (gⱼ : ιJ → E → EReal)
    (hₘ : ιM → E → ℝ) (w : ℕ → E) (k : ℕ) : ℝ := by
  classical
  exact if 1 ≤ k ∧
      (SetValuedMap.activeIndices (activeTripleDom fᵢ gⱼ hₘ) (w k) ∩
        SetValuedMap.activeIndices (activeTripleDom fᵢ gⱼ hₘ) (w (k - 1))).Nonempty
    then 1 else 0

theorem sameActiveIndicator_def {E ιI ιJ ιM : Type*} (fᵢ : ιI → E → ℝ) (gⱼ : ιJ → E → EReal)
    (hₘ : ιM → E → ℝ) (w : ℕ → E) (k : ℕ) :
    sameActiveIndicator fᵢ gⱼ hₘ w k = (by
      classical
      exact if 1 ≤ k ∧
          (SetValuedMap.activeIndices (activeTripleDom fᵢ gⱼ hₘ) (w k) ∩
            SetValuedMap.activeIndices (activeTripleDom fᵢ gⱼ hₘ) (w (k - 1))).Nonempty
        then 1 else 0) := by rfl

@[simp]
theorem sameActiveIndicator_zero {E ιI ιJ ιM : Type*} (fᵢ : ιI → E → ℝ) (gⱼ : ιJ → E → EReal)
    (hₘ : ιM → E → ℝ) (w : ℕ → E) : sameActiveIndicator fᵢ gⱼ hₘ w 0 = 0 := by
  classical
  simp [sameActiveIndicator_def]

theorem sameActiveIndicator_nonneg {E ιI ιJ ιM : Type*} (fᵢ : ιI → E → ℝ) (gⱼ : ιJ → E → EReal)
    (hₘ : ιM → E → ℝ) (w : ℕ → E) (k : ℕ) : 0 ≤ sameActiveIndicator fᵢ gⱼ hₘ w k := by
  classical
  rw [sameActiveIndicator_def]; split_ifs <;> norm_num

theorem sameActiveIndicator_eq_one_iff {E ιI ιJ ιM : Type*} {fᵢ : ιI → E → ℝ}
    {gⱼ : ιJ → E → EReal} {hₘ : ιM → E → ℝ} {w : ℕ → E} {k : ℕ} :
    sameActiveIndicator fᵢ gⱼ hₘ w k = 1 ↔
      1 ≤ k ∧ (SetValuedMap.activeIndices (activeTripleDom fᵢ gⱼ hₘ) (w k) ∩
        SetValuedMap.activeIndices (activeTripleDom fᵢ gⱼ hₘ) (w (k - 1))).Nonempty := by
  classical
  rw [sameActiveIndicator_def]; split_ifs with hc <;> simp [hc]

/-- **Algorithm 2 (Accelerated PDMC)**: sequence `(w, t)` with
`σ > 0`, `t k ≥ 0`, safeguarded extrapolation `z k = w k + (t k * χ_k) • (w k - w (k - 1))`
satisfying sufficient decrease `V(z k) + (σ / 2) * (t k * χ_k)^2 * ‖w k - w (k - 1)‖^2 ≤ V(w k)`,
and proximal step `w (k + 1) ∈ pdmcOp ... lam (z k)`. -/
def IsAccelPdmcSeq {E ιI ιJ ιM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fᵢ : ιI → E → ℝ) (gradfᵢ : ιI → E → E) (gⱼ : ιJ → E → EReal)
    (hₘ : ιM → E → ℝ) (gradhₘ : ιM → E → E)
    (lam : ℝ≥0) (σ : ℝ) (w : ℕ → E) (t : ℕ → ℝ) : Prop :=
  0 < σ ∧ ∀ k, 0 ≤ t k ∧
    let z := w k + (t k * sameActiveIndicator fᵢ gⱼ hₘ w k) • (w k - w (k - 1))
    minConvexObj fᵢ gⱼ hₘ z +
        (((σ / 2) * (t k * sameActiveIndicator fᵢ gⱼ hₘ w k) ^ 2 *
          ‖w k - w (k - 1)‖ ^ 2 : ℝ) : EReal) ≤
      minConvexObj fᵢ gⱼ hₘ (w k) ∧
    w (k + 1) ∈ pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam z

theorem isAccelPdmcSeq_def {E ιI ιJ ιM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fᵢ : ιI → E → ℝ) (gradfᵢ : ιI → E → E) (gⱼ : ιJ → E → EReal)
    (hₘ : ιM → E → ℝ) (gradhₘ : ιM → E → E)
    (lam : ℝ≥0) (σ : ℝ) (w : ℕ → E) (t : ℕ → ℝ) :
    IsAccelPdmcSeq fᵢ gradfᵢ gⱼ hₘ gradhₘ lam σ w t ↔
      0 < σ ∧ ∀ k, 0 ≤ t k ∧
        let z := w k + (t k * sameActiveIndicator fᵢ gⱼ hₘ w k) • (w k - w (k - 1))
        minConvexObj fᵢ gⱼ hₘ z +
            (((σ / 2) * (t k * sameActiveIndicator fᵢ gⱼ hₘ w k) ^ 2 *
              ‖w k - w (k - 1)‖ ^ 2 : ℝ) : EReal) ≤
          minConvexObj fᵢ gⱼ hₘ (w k) ∧
        w (k + 1) ∈ pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam z := by rfl

@[simp, grind =]
theorem isAccelPdmcSeq_iff {E ιI ιJ ιM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {gⱼ : ιJ → E → EReal}
    {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E}
    {lam : ℝ≥0} {σ : ℝ} {w : ℕ → E} {t : ℕ → ℝ} :
    IsAccelPdmcSeq fᵢ gradfᵢ gⱼ hₘ gradhₘ lam σ w t ↔
      0 < σ ∧ ∀ k, 0 ≤ t k ∧
        let z := w k + (t k * sameActiveIndicator fᵢ gⱼ hₘ w k) • (w k - w (k - 1))
        minConvexObj fᵢ gⱼ hₘ z +
            (((σ / 2) * (t k * sameActiveIndicator fᵢ gⱼ hₘ w k) ^ 2 *
              ‖w k - w (k - 1)‖ ^ 2 : ℝ) : EReal) ≤
          minConvexObj fᵢ gⱼ hₘ (w k) ∧
        w (k + 1) ∈ pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam z := by rfl

/-- Every unaccelerated PDMC fixed-point sequence is an accelerated PDMC sequence with `t ≡ 0`. -/
theorem isAccelPdmcSeq_of_isFixedPtSeq {E ιI ιJ ιM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {gⱼ : ιJ → E → EReal}
    {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E} {lam : ℝ≥0} {w : ℕ → E}
    (hw : SetValuedMap.IsFixedPtSeq (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam) w) :
    IsAccelPdmcSeq fᵢ gradfᵢ gⱼ hₘ gradhₘ lam 1 w (fun _ ↦ 0) :=
  ⟨zero_lt_one, fun k ↦ ⟨le_rfl, by simpa using isFixedPtSeq_iff.1 hw k⟩⟩

/-- Bridge from Algorithm 2 (`IsAccelPdmcSeq`) to the abstract accelerated fixed-point iteration
`SetValuedMap.IsAccelFixedPtSeq` with effective stepsizes `t' k = t k * χ_k`. -/
theorem isAccelFixedPtSeq_of_isAccelPdmcSeq {E ιI ιJ ιM : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {gⱼ : ιJ → E → EReal}
    {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E} {lam : ℝ≥0} {σ : ℝ} {w : ℕ → E} {t : ℕ → ℝ}
    (hacc : IsAccelPdmcSeq fᵢ gradfᵢ gⱼ hₘ gradhₘ lam σ w t) :
    SetValuedMap.IsAccelFixedPtSeq (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam)
      (minConvexObj fᵢ gⱼ hₘ) σ w
      (fun k ↦ w k + (t k * sameActiveIndicator fᵢ gⱼ hₘ w k) • (w k - w (k - 1)))
      (fun k ↦ t k * sameActiveIndicator fᵢ gⱼ hₘ w k) := by
  obtain ⟨hσ, hstep⟩ := isAccelPdmcSeq_iff.1 hacc
  exact isAccelFixedPtSeq_iff.2 ⟨hσ,
    fun k ↦ mul_nonneg (hstep k).1 (sameActiveIndicator_nonneg fᵢ gⱼ hₘ w k),
    by simp, fun _ _ ↦ rfl, fun k _ ↦ (hstep k).2.1, fun k ↦ (hstep k).2.2⟩

private lemma bounded_and_cluster_of_accel_descent_of_isUnionUsc {E ιI ιJ ιM : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nonempty ιI] [Finite ιI] [Nonempty ιJ]
    [Finite ιJ] [Nonempty ιM] [Finite ιM] {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {Lᵢ : ιI → ℝ}
    {gⱼ : ιJ → E → EReal} {ρ : ℝ} {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E}
    (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) {lam : ℝ≥0}
    (hT : SetValuedMap.IsUnionUsc (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam)) {c : ℝ} (hc : 0 < c)
    (hfin : ∀ x y, y ∈ pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam x → minConvexObj fᵢ gⱼ hₘ y ≠ ⊤)
    (hdesc : ∀ x y, y ∈ pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam x →
      minConvexObj fᵢ gⱼ hₘ y + ((c * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ minConvexObj fᵢ gⱼ hₘ x)
    {σ : ℝ} {w : ℕ → E} {t : ℕ → ℝ}
    (hacc : IsAccelPdmcSeq fᵢ gradfᵢ gⱼ hₘ gradhₘ lam σ w t) :
    Bornology.IsBounded (Set.range w) ∧
      ∀ wStar, MapClusterPt wStar atTop w →
        wStar ∈ SetValuedMap.fixedPoints (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam) := by
  obtain ⟨hσ, hstep⟩ := isAccelPdmcSeq_iff.1 hacc
  set V := minConvexObj fᵢ gⱼ hₘ
  let α : ℕ → ℝ := fun k ↦ t k * sameActiveIndicator fᵢ gⱼ hₘ w k
  let z : ℕ → E := fun k ↦ w k + α k • (w k - w (k - 1))
  have hα_nonneg : ∀ k, 0 ≤ α k := fun k ↦
    mul_nonneg (hstep k).1 (sameActiveIndicator_nonneg fᵢ gⱼ hₘ w k)
  have hcomb : ∀ k, V (w (k + 1)) +
      ((c * ‖w (k + 1) - z k‖ ^ 2 + (σ / 2) * ‖z k - w k‖ ^ 2 : ℝ) : EReal) ≤ V (w k) := by
    intro k
    have h1 := hdesc (z k) (w (k + 1)) (hstep k).2.2
    have h2 : V (z k) + (((σ / 2) * ‖z k - w k‖ ^ 2 : ℝ) : EReal) ≤ V (w k) := by
      have h2' := (hstep k).2.1
      have hnorm : ‖z k - w k‖ ^ 2 = α k ^ 2 * ‖w k - w (k - 1)‖ ^ 2 := by
        simp only [z, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hα_nonneg k), mul_pow]
      simpa only [α, hnorm, mul_assoc] using h2'
    rw [EReal.coe_add, ← add_assoc]
    exact (add_le_add h1 le_rfl).trans h2
  have hanti : ∀ k, V (w (k + 1)) ≤ V (w k) := fun k ↦
    (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity))).trans (hcomb k)
  have hw1_top : V (w 1) ≠ ⊤ := hfin (z 0) (w 1) (hstep 0).2.2
  have hle1 : ∀ k ≥ 1, V (w k) ≤ V (w 1) := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact (hanti m).trans ih
  have hne_top : ∀ k ≥ 1, V (w k) ≠ ⊤ := fun k hk htop ↦ hw1_top (top_le_iff.1 (htop ▸ hle1 k hk))
  have hbdd : Bornology.IsBounded (Set.range w) := by
    let M : ℝ := (V (w 1)).toReal
    have hM_eq : (M : EReal) = V (w 1) := EReal.coe_toReal hw1_top (h.minConvexObj_ne_bot (w 1))
    obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.1
      ((EReal.tendsto_nhds_top_iff_real.1 h.tendsto_minConvexObj_cocompact_top) M)
    refine (hK_comp.isBounded.insert (w 0)).subset fun x ⟨k, hk⟩ ↦ hk ▸ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · exact Set.mem_insert (w 0) K
    · exact Set.mem_insert_of_mem _ <| Classical.byContradiction fun hxK ↦
        not_lt_of_ge (hle1 k (Nat.one_le_iff_ne_zero.2 hk0)) (hM_eq ▸ hK_sub hxK)
  let v : ℕ → ℝ := fun k ↦ (V (w (k + 1))).toReal
  have hv_anti : Antitone v := antitone_nat_of_succ_le fun k ↦
    EReal.toReal_le_toReal (hanti (k + 1)) (h.minConvexObj_ne_bot _) (hne_top (k + 1) (by omega))
  obtain ⟨c₀, hc₀⟩ := h.bddBelow_minConvexObj
  have hv_bdd : BddBelow (Set.range v) := ⟨c₀, by
    rintro _ ⟨k, rfl⟩; have hck : (c₀ : EReal) ≤ V (w (k + 1)) := hc₀ (w (k + 1))
    rwa [← EReal.coe_toReal (hne_top (k + 1) (by omega)) (h.minConvexObj_ne_bot _),
      EReal.coe_le_coe_iff] at hck⟩
  have hv_lim := tendsto_atTop_ciInf hv_anti hv_bdd
  have hdiff_lim : Tendsto (fun k ↦ v k - v (k + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using
      hv_lim.sub (hv_lim.comp (tendsto_add_atTop_nat 1))
  have hsum_le : ∀ k, c * ‖w (k + 2) - z (k + 1)‖ ^ 2 + (σ / 2) * ‖z (k + 1) - w (k + 1)‖ ^ 2 ≤
      v k - v (k + 1) := fun k ↦ by
    have h2 := EReal.toReal_le_toReal (hcomb (k + 1))
      (EReal.add_ne_bot_iff.2 ⟨h.minConvexObj_ne_bot _, EReal.coe_ne_bot _⟩)
      (hne_top (k + 1) (by omega))
    rw [EReal.toReal_add (hne_top (k + 2) (by omega)) (h.minConvexObj_ne_bot _)
      (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe] at h2
    dsimp only [v]; linarith
  have hwz_lim : Tendsto (fun k ↦ ‖w (k + 1) - z k‖) atTop (𝓝 0) := by
    have hbound : ∀ k, ‖w (k + 2) - z (k + 1)‖ ^ 2 ≤ (v k - v (k + 1)) / c := fun k ↦
      (le_div_iff₀' hc).2 (by nlinarith [hsum_le k, sq_nonneg ‖z (k + 1) - w (k + 1)‖])
    have hsq : Tendsto (fun k ↦ ‖w (k + 2) - z (k + 1)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall hbound)
        (by simpa only [zero_div] using hdiff_lim.div_const c)
    exact (tendsto_add_atTop_iff_nat 1).1 <| by
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq
  have hzw_lim : Tendsto (fun k ↦ ‖z k - w k‖) atTop (𝓝 0) := by
    have hσ2 : 0 < σ / 2 := by positivity
    have hbound : ∀ k, ‖z (k + 1) - w (k + 1)‖ ^ 2 ≤ (v k - v (k + 1)) / (σ / 2) := fun k ↦
      (le_div_iff₀' hσ2).2 (by nlinarith [hsum_le k, sq_nonneg ‖w (k + 2) - z (k + 1)‖])
    have hsq : Tendsto (fun k ↦ ‖z (k + 1) - w (k + 1)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall hbound)
        (by simpa only [zero_div] using hdiff_lim.div_const (σ / 2))
    exact (tendsto_add_atTop_iff_nat 1).1 <| by
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq
  refine ⟨hbdd, fun wStar hwStar ↦ ?_⟩
  obtain ⟨φ, hφ_mono, hwφ⟩ := hwStar.tendsto_subseq
  have hzφ : Tendsto (fun r ↦ z (φ r)) atTop (𝓝 wStar) := by
    have h0 := tendsto_zero_iff_norm_tendsto_zero.2 (hzw_lim.comp hφ_mono.tendsto_atTop)
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using h0.add hwφ
  have hwφ1 : Tendsto (fun r ↦ w (φ r + 1)) atTop (𝓝 wStar) := by
    have h0 := tendsto_zero_iff_norm_tendsto_zero.2 (hwz_lim.comp hφ_mono.tendsto_atTop)
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using h0.add hzφ
  exact mem_fixedPoints_iff.2 <| (SetValuedMap.IsUscWithin.bounded_and_tendsto_mem
    ((hT.isUscAt wStar).isUscWithin (Set.mem_univ wStar)) (hT.isCompact_apply wStar)
    (fun _ ↦ Set.mem_univ _) hzφ (fun r ↦ (hstep (φ r)).2.2)).2 wStar hwφ1.mapClusterPt

/-- **Global subsequential convergence of Algorithm 2 (Accelerated PDMC)**: under
`IsMinConvexAssump`, for `0 < lam < min bar_lam L⁻¹`, every
accelerated PDMC sequence is bounded and every cluster point is a fixed point of `pdmcOp`. -/
theorem bounded_and_cluster_mem_fixedPoints_of_isAccelPdmcSeq {E ιI ιJ ιM : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nonempty ιI] [Finite ιI] [Nonempty ιJ] [Finite ιJ] [Nonempty ιM] [Finite ιM]
    {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {Lᵢ : ιI → ℝ} {gⱼ : ιJ → E → EReal} {ρ : ℝ}
    {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E}
    (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) {lam : ℝ≥0} (hlam_pos : 0 < lam)
    (hlam_lt : ((lam : ℝ) : EReal) < min (rhoStepThreshold ρ) (((pdmcLipMax Lᵢ)⁻¹ : ℝ) : EReal))
    {σ : ℝ} {w : ℕ → E} {t : ℕ → ℝ}
    (hacc : IsAccelPdmcSeq fᵢ gradfᵢ gⱼ hₘ gradhₘ lam σ w t) :
    Bornology.IsBounded (Set.range w) ∧
      ∀ wStar, MapClusterPt wStar atTop w →
        wStar ∈ SetValuedMap.fixedPoints (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam) := by
  have hlam_L : (lam : ℝ) < (pdmcLipMax Lᵢ)⁻¹ := EReal.coe_lt_coe_iff.1 (lt_min_iff.1 hlam_lt).2
  have hL_pos : 0 < pdmcLipMax Lᵢ := pdmcLipMax_pos h.lip_pos
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam_pos
  have hcoeff_pos : 0 < (1 - (lam : ℝ) * pdmcLipMax Lᵢ) / (2 * (lam : ℝ)) :=
    div_pos (sub_pos.2 (by simpa [inv_mul_cancel₀ hL_pos.ne'] using
      mul_lt_mul_of_pos_right hlam_L hL_pos)) (by positivity)
  exact bounded_and_cluster_of_accel_descent_of_isUnionUsc h
    (pdmcOp_isUnionUsc h hlam_pos (lt_min_iff.1 hlam_lt).1) hcoeff_pos
    (fun _ _ hwPlus ↦ apply_ne_top_of_mem_pdmcOp h hlam_pos hwPlus)
    (fun _ _ hwPlus ↦ minConvexObj_step_descent h hlam_pos hwPlus) hacc

/-- **Global subsequential convergence of Algorithm 2 when `g` is convex**: extends convergence
up to full step size `0 < lam ≤ L⁻¹` (matching Algorithm 2 and Corollary
). -/
theorem bounded_and_cluster_mem_fixedPoints_of_isAccelPdmcSeq_of_convex {E ιI ιJ ιM : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nonempty ιI] [Finite ιI] [Nonempty ιJ] [Finite ιJ] [Nonempty ιM] [Finite ιM]
    {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {Lᵢ : ιI → ℝ} {gⱼ : ιJ → E → EReal} {ρ : ℝ}
    {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E}
    (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ)
    (hconv : Convex ℝ {p : E × ℝ | (⨅ j, gⱼ j p.1) ≤ (p.2 : EReal)})
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_le : (lam : ℝ) ≤ (pdmcLipMax Lᵢ)⁻¹)
    {σ : ℝ} {w : ℕ → E} {t : ℕ → ℝ}
    (hacc : IsAccelPdmcSeq fᵢ gradfᵢ gⱼ hₘ gradhₘ lam σ w t) :
    Bornology.IsBounded (Set.range w) ∧
      ∀ wStar, MapClusterPt wStar atTop w →
        wStar ∈ SetValuedMap.fixedPoints (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam) :=
  bounded_and_cluster_of_accel_descent_of_isUnionUsc h
    (pdmcOp_isUnionUscDecomp_of_convex h hconv hlam_pos).isUnionUsc (inv_pos.2 (by positivity))
    (fun _ _ hwPlus ↦ apply_ne_top_of_mem_pdmcOp h hlam_pos hwPlus)
    (fun _ _ hwPlus ↦ minConvexObj_step_descent_of_convex h hconv hlam_pos hlam_le hwPlus) hacc

/-- Single iteration transition of **Algorithm 3 (PDMC with component identification)**. -/
def IsPdmcPlusStep {E ιI ιJ ιM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fᵢ : ιI → E → ℝ) (gradfᵢ : ιI → E → E) (gⱼ : ιJ → E → EReal)
    (hₘ : ιM → E → ℝ) (gradhₘ : ιM → E → E)
    (lam : ℝ≥0) (N : ℕ) (w : ℕ → E) (k : ℕ) (unchangedCur unchangedNext : ℤ) : Prop :=
  let u : ℤ := if sameActiveIndicator fᵢ gⱼ hₘ w k = 1 then unchangedCur + 1 else 0
  (u < (N : ℤ) ∧ unchangedNext = u ∧ w (k + 1) ∈ pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam (w k)) ∨
    (u = (N : ℤ) ∧ unchangedNext = -1 ∧
      ∃ p ∈ SetValuedMap.activeIndices (activeTripleDom fᵢ gⱼ hₘ) (w k),
        IsMinOn (fun z ↦ ((fᵢ p.1 z - hₘ p.2.2 z : ℝ) : EReal) + gⱼ p.2.1 z) Set.univ (w (k + 1)))

theorem isPdmcPlusStep_def {E ιI ιJ ιM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fᵢ : ιI → E → ℝ) (gradfᵢ : ιI → E → E) (gⱼ : ιJ → E → EReal)
    (hₘ : ιM → E → ℝ) (gradhₘ : ιM → E → E)
    (lam : ℝ≥0) (N : ℕ) (w : ℕ → E) (k : ℕ) (unchangedCur unchangedNext : ℤ) :
    IsPdmcPlusStep fᵢ gradfᵢ gⱼ hₘ gradhₘ lam N w k unchangedCur unchangedNext ↔
      let u : ℤ := if sameActiveIndicator fᵢ gⱼ hₘ w k = 1 then unchangedCur + 1 else 0
      (u < (N : ℤ) ∧ unchangedNext = u ∧ w (k + 1) ∈ pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam (w k)) ∨
        (u = (N : ℤ) ∧ unchangedNext = -1 ∧
          ∃ p ∈ SetValuedMap.activeIndices (activeTripleDom fᵢ gⱼ hₘ) (w k),
            IsMinOn (fun z ↦ ((fᵢ p.1 z - hₘ p.2.2 z : ℝ) : EReal) + gⱼ p.2.1 z)
              Set.univ (w (k + 1))) := by rfl

@[simp, grind =]
theorem isPdmcPlusStep_iff {E ιI ιJ ιM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {gⱼ : ιJ → E → EReal}
    {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E}
    {lam : ℝ≥0} {N : ℕ} {w : ℕ → E} {k : ℕ} {unchangedCur unchangedNext : ℤ} :
    IsPdmcPlusStep fᵢ gradfᵢ gⱼ hₘ gradhₘ lam N w k unchangedCur unchangedNext ↔
      let u : ℤ := if sameActiveIndicator fᵢ gⱼ hₘ w k = 1 then unchangedCur + 1 else 0
      (u < (N : ℤ) ∧ unchangedNext = u ∧ w (k + 1) ∈ pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam (w k)) ∨
        (u = (N : ℤ) ∧ unchangedNext = -1 ∧
          ∃ p ∈ SetValuedMap.activeIndices (activeTripleDom fᵢ gⱼ hₘ) (w k),
            IsMinOn (fun z ↦ ((fᵢ p.1 z - hₘ p.2.2 z : ℝ) : EReal) + gⱼ p.2.1 z)
              Set.univ (w (k + 1))) := by rfl

/-- Full execution trace `(w, unchanged)` of **Algorithm 3**: starts with
`unchanged 0 = 0` and performs `IsPdmcPlusStep` at every step `k` prior to termination
`w (j + 1) = w j`. -/
def IsPdmcPlusRun {E ιI ιJ ιM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fᵢ : ιI → E → ℝ) (gradfᵢ : ιI → E → E) (gⱼ : ιJ → E → EReal)
    (hₘ : ιM → E → ℝ) (gradhₘ : ιM → E → E)
    (lam : ℝ≥0) (N : ℕ) (w : ℕ → E) (unchanged : ℕ → ℤ) : Prop :=
  unchanged 0 = 0 ∧
    ∀ k, (∀ j < k, w (j + 1) ≠ w j) →
      IsPdmcPlusStep fᵢ gradfᵢ gⱼ hₘ gradhₘ lam N w k (unchanged k) (unchanged (k + 1))

theorem isPdmcPlusRun_def {E ιI ιJ ιM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fᵢ : ιI → E → ℝ) (gradfᵢ : ιI → E → E) (gⱼ : ιJ → E → EReal)
    (hₘ : ιM → E → ℝ) (gradhₘ : ιM → E → E)
    (lam : ℝ≥0) (N : ℕ) (w : ℕ → E) (unchanged : ℕ → ℤ) :
    IsPdmcPlusRun fᵢ gradfᵢ gⱼ hₘ gradhₘ lam N w unchanged ↔
      unchanged 0 = 0 ∧
        ∀ k, (∀ j < k, w (j + 1) ≠ w j) →
          IsPdmcPlusStep fᵢ gradfᵢ gⱼ hₘ gradhₘ lam N w k (unchanged k) (unchanged (k + 1)) := by
  rfl

@[simp, grind =]
theorem isPdmcPlusRun_iff {E ιI ιJ ιM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {gⱼ : ιJ → E → EReal}
    {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E}
    {lam : ℝ≥0} {N : ℕ} {w : ℕ → E} {unchanged : ℕ → ℤ} :
    IsPdmcPlusRun fᵢ gradfᵢ gⱼ hₘ gradhₘ lam N w unchanged ↔
      unchanged 0 = 0 ∧
        ∀ k, (∀ j < k, w (j + 1) ≠ w j) →
          IsPdmcPlusStep fᵢ gradfᵢ gⱼ hₘ gradhₘ lam N w k (unchanged k) (unchanged (k + 1)) := by
  rfl

/-- Counter invariant of Algorithm 3: when `0 < N`, before termination the counter `unchanged k`
stays in `[-1, N - 1]`. -/
theorem isPdmcPlusRun_unchanged_bounds {E ιI ιJ ιM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {gⱼ : ιJ → E → EReal}
    {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E} {lam : ℝ≥0} {N : ℕ} (hN : 0 < N)
    {w : ℕ → E} {unchanged : ℕ → ℤ}
    (hrun : IsPdmcPlusRun fᵢ gradfᵢ gⱼ hₘ gradhₘ lam N w unchanged) :
    ∀ k, (∀ j < k, w (j + 1) ≠ w j) → -1 ≤ unchanged k ∧ unchanged k < (N : ℤ) := by
  intro k
  induction k with
  | zero => intro _; rw [hrun.1]; omega
  | succ k ih =>
    intro hne
    have hprev := ih (fun j hj ↦ hne j (Nat.lt_succ_of_lt hj))
    have hstep := hrun.2 k (fun j hj ↦ hne j (Nat.lt_succ_of_lt hj))
    rw [isPdmcPlusStep_iff] at hstep
    dsimp only at hstep
    rcases hstep with ⟨hu_lt, hnext, _⟩ | ⟨_, hnext, _⟩
    · split_ifs at hu_lt hnext <;> omega
    · omega

/-- Closedness of each active triple domain `activeTripleDom fᵢ gⱼ hₘ p` under `IsMinConvexAssump`
when all pieces `gⱼ` share a common effective domain. -/
theorem isClosed_activeTripleDom_of_common_dom {E ιI ιJ ιM : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Finite ιI] [Nonempty ιJ] [Finite ιJ] [Finite ιM]
    {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {Lᵢ : ιI → ℝ} {gⱼ : ιJ → E → EReal} {ρ : ℝ}
    {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E}
    (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ)
    (hdom : ∀ j k, {w | gⱼ j w ≠ ⊤} = {w | gⱼ k w ≠ ⊤}) (p : ιI × ιJ × ιM) :
    IsClosed (activeTripleDom fᵢ gⱼ hₘ p) := by
  rw [activeTripleDom_def]
  exact ((h.isClosed_activeMinSet p.1).inter
    (h.isClosed_activeMinSet_g_of_common_dom (fun k ↦ hdom k (Classical.arbitrary ιJ)) p.2.1)).inter
    (h.isClosed_activeMaxSet p.2.2)

/-- Effective-domain union decomposition
`⋃ p, activeTripleDom fᵢ gⱼ hₘ p = {w | (⨅ j, gⱼ j w) ≠ ⊤}`. -/
theorem iUnion_activeTripleDom {E ιI ιJ ιM : Type*} [Nonempty ιI] [Finite ιI] [Nonempty ιJ]
    [Finite ιJ] [Nonempty ιM] [Finite ιM] (fᵢ : ιI → E → ℝ) (gⱼ : ιJ → E → EReal)
    (hₘ : ιM → E → ℝ) :
    (⋃ p, activeTripleDom fᵢ gⱼ hₘ p) = {w | (⨅ j, gⱼ j w) ≠ ⊤} := by
  ext w
  simp only [Set.mem_iUnion, mem_activeTripleDom_iff, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨_, _, _, _, hne, _, _⟩; exact hne
  · intro hne
    obtain ⟨i, hi⟩ := exists_mem_activeMinLocus fᵢ w
    obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun k ↦ gⱼ k w)
    obtain ⟨m, hm⟩ := exists_mem_activeMaxLocus hₘ w
    exact ⟨i, j, m, hi, hne, hj.symm, hm⟩

/-- **Component identification for PDMC** (`pm-lcp.tex` lines 3713–3742): under `IsMinConvexAssump`
with a common effective domain across pieces `gⱼ`, any convergent sequence `w k → wStar` eventually
activates only component triples already active at `wStar`. -/
theorem eventually_activeIndices_activeTripleDom_subset {E ιI ιJ ιM : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Finite ιI] [Nonempty ιJ] [Finite ιJ] [Finite ιM]
    {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {Lᵢ : ιI → ℝ} {gⱼ : ιJ → E → EReal} {ρ : ℝ}
    {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E}
    (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ)
    (hdom : ∀ j k, {w | gⱼ j w ≠ ⊤} = {w | gⱼ k w ≠ ⊤}) {w : ℕ → E} {wStar : E}
    (hw_lim : Tendsto w atTop (𝓝 wStar)) :
    ∃ K, ∀ k ≥ K,
      SetValuedMap.activeIndices (activeTripleDom fᵢ gⱼ hₘ) (w k) ⊆
        SetValuedMap.activeIndices (activeTripleDom fᵢ gⱼ hₘ) wStar := by
  obtain ⟨U, hU_nhds, hU_sub⟩ := SetValuedMap.exists_nhds_activeIndices_subset
    (isClosed_activeTripleDom_of_common_dom h hdom) wStar
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hw_lim.eventually hU_nhds)
  exact ⟨K, fun k hk ↦ hU_sub (w k) (hK k hk)⟩

end AccelerationAndIdentification

end Papers.arxiv_2202_10052

end
