module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari-Pekka Perkkiö, Erick Treviño-Aguilar,
   "Michael selections and Castaing representations with cadlag functions", arXiv:2204.04632,
   https://arxiv.org/abs/2204.04632v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Topology.Compactness.Lindelof
public import Papers.arxiv_2204_04632.LeftLimits

/-!
# Hereditary Lindelöfness of the Sorgenfrey Line and Countability of Jump Sets

This module establishes that every subset of `TopologicalSpace.SorgenfreyLine` is Lindelöf
(hereditary Lindelöfness of the lower-limit topology), deduces countable subcover and countable
half-open interval decomposition theorems for relatively $\tau_r$-open subsets of $[0, T]$, proves
countability of subsets of $\mathbb{R}$ isolated from the right or from the left, and formalizes
the countability of the jump/discontinuity sets comparing a correspondence
$\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$ with its left-limit mapping $\vec{\Gamma}$.

## Main declarations

- `Papers.arxiv_2204_04632.isLindelof_sorgenfreyLine`,
  `Papers.arxiv_2204_04632.hereditarilyLindelofSpace_sorgenfreyLine`: every subset of
  `TopologicalSpace.SorgenfreyLine` is Lindelöf.
- `Papers.arxiv_2204_04632.exists_countable_subcover_tauROpen`,
  `Papers.arxiv_2204_04632.exists_countable_Ico_eq_of_isTauROpen`: countable subcovers for
  families of relatively $\tau_r$-open sets on $[0, T]$ and representation of any relatively
  $\tau_r$-open set $U \subseteq [0, T]$ as a countable union of relative half-open intervals
  $[x, b) \cap [0, T]$.
- `Papers.arxiv_2204_04632.countable_of_forall_exists_disjoint_Ioo_right`,
  `Papers.arxiv_2204_04632.countable_of_forall_exists_disjoint_Ioo_left`: any subset of
  $\mathbb{R}$ whose points admit disjoint open right (respectively, left) intervals is countable.
- `Papers.arxiv_2204_04632.discontinuitySet`,
  `Papers.arxiv_2204_04632.countable_discontinuitySet`,
  `Papers.arxiv_2204_04632.subset_leftLimitSetMap_of_notMem_discontinuitySet`,
  `Papers.arxiv_2204_04632.preimage_mem_nhds_of_notMem_discontinuitySet`: the jump set
  $D_1(\Gamma) = \{t \in (0, T] \mid \Gamma(t) \not\subseteq \vec{\Gamma}(t)\}$, its countability
  under $\tau_r$-inner-semicontinuity alone, and relative Euclidean inner-semicontinuity at
  continuity points $t \in (0, T] \setminus D_1(\Gamma)$.
- `Papers.arxiv_2204_04632.leftLimitExcessSet`,
  `Papers.arxiv_2204_04632.countable_leftLimitExcessSet`,
  `Papers.arxiv_2204_04632.countable_leftLimitSetMap_ne`: the excess set
  $\{t \in (0, T] \mid \vec{\Gamma}(t) \not\subseteq \Gamma(t)\}$, its countability for
  closed-valued $\Gamma$, and countability of
  $\{t \in (0, T] \mid \vec{\Gamma}(t) \neq \Gamma(t)\}$ for $\tau_r$-inner-semicontinuous
  closed-valued $\Gamma$.

## Source correspondence

- Source file: `MichaelSelections_11feb2022.tex`
  (`arXiv:2204.04632v1`)
- Section 4:
  - Two-sided ($\tau_e$) inner-semicontinuity outside $D_1$:
    `Papers.arxiv_2204_04632.subset_leftLimitSetMap_of_notMem_discontinuitySet`,
    `Papers.arxiv_2204_04632.preimage_mem_nhds_of_notMem_discontinuitySet`.
  - One-sided accumulation-point countability arguments:
    `Papers.arxiv_2204_04632.countable_of_forall_exists_disjoint_Ioo_right`,
    `Papers.arxiv_2204_04632.countable_of_forall_exists_disjoint_Ioo_left`.
  - Lemma 4: `Papers.arxiv_2204_04632.discontinuitySet`,
    `Papers.arxiv_2204_04632.discontinuitySet_def`,
    `Papers.arxiv_2204_04632.mem_discontinuitySet_iff`,
    `Papers.arxiv_2204_04632.countable_discontinuitySet`.
  - Lemma 5: `Papers.arxiv_2204_04632.leftLimitExcessSet`,
    `Papers.arxiv_2204_04632.leftLimitExcessSet_def`,
    `Papers.arxiv_2204_04632.mem_leftLimitExcessSet_iff`,
    `Papers.arxiv_2204_04632.leftLimitSetMap_subset_of_notMem_leftLimitExcessSet`,
    `Papers.arxiv_2204_04632.countable_leftLimitExcessSet`.
  - Corollary 6: `Papers.arxiv_2204_04632.countable_leftLimitSetMap_ne`.
- Section 5, Proposition 10
  and Section 7, Theorem 15:
  - Hereditary Lindelöfness of $\tau_r$ and countable half-open interval decompositions:
    `Papers.arxiv_2204_04632.isLindelof_sorgenfreyLine`,
    `Papers.arxiv_2204_04632.hereditarilyLindelofSpace_sorgenfreyLine`,
    `Papers.arxiv_2204_04632.exists_countable_subcover_tauROpen`,
    `Papers.arxiv_2204_04632.exists_countable_Ico_eq_of_isTauROpen`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace

namespace Papers.arxiv_2204_04632

/-! ### Hereditary Lindelöfness of `SorgenfreyLine` and $\tau_r$-open sets -/

section HereditaryLindelof

/-- Every subset of `TopologicalSpace.SorgenfreyLine` is Lindelöf. -/
theorem isLindelof_sorgenfreyLine (S : Set SorgenfreyLine) : IsLindelof S := by
  refine isLindelof_of_countable_subcover fun {ι} U hU hcov ↦ ?_
  classical
  have hex : ∀ x : S, ∃ i : ι, ∃ b : SorgenfreyLine,
      x.1 < b ∧ Set.Ico x.1 b ⊆ U i := by
    intro x
    rcases Set.mem_iUnion.mp (hcov x.2) with ⟨i, hxi⟩
    rcases SorgenfreyLine.isOpen_iff_forall_exists_Ico.mp (hU i) x.1 hxi with ⟨b, hxb, hsub⟩
    exact ⟨i, b, hxb, hsub⟩
  choose idx b hb_lt hb_sub using hex
  let W : S → Set ℝ := fun x ↦ Set.Ioo x.1.toReal (b x).toReal
  rcases TopologicalSpace.isOpen_iUnion_countable W (fun _ ↦ isOpen_Ioo) with
    ⟨T₁, hT₁_cnt, hT₁_eq⟩
  let V : Set ℝ := ⋃ x : S, W x
  let R : Set S := {x : S | x.1.toReal ∉ V}
  have hR_rat : ∀ u : R, ∃ q : ℚ, u.1.1.toReal < (q : ℝ) ∧ (q : ℝ) < (b u.1).toReal :=
    fun u ↦ exists_rat_btwn (SorgenfreyLine.toReal_lt_toReal.mpr (hb_lt u.1))
  choose q hq_gt hq_lt using hR_rat
  have hq_inj : Function.Injective q := by
    intro u v huv
    rcases lt_trichotomy u.1.1.toReal v.1.1.toReal with hlt | heq | hgt
    · exfalso
      apply v.2
      refine Set.mem_iUnion.mpr ⟨u.1, hlt, ?_⟩
      calc v.1.1.toReal < (q v : ℝ) := hq_gt v
        _ = (q u : ℝ) := by rw [huv]
        _ < (b u.1).toReal := hq_lt u
    · exact Subtype.ext (Subtype.ext (SorgenfreyLine.toReal_injective heq))
    · exfalso
      apply u.2
      refine Set.mem_iUnion.mpr ⟨v.1, hgt, ?_⟩
      calc u.1.1.toReal < (q u : ℝ) := hq_gt u
        _ = (q v : ℝ) := by rw [huv]
        _ < (b v.1).toReal := hq_lt v
  have hcntR_type : Countable R := hq_inj.countable
  have hR_cnt : R.Countable := Set.countable_coe_iff.mp hcntR_type
  refine ⟨idx '' (T₁ ∪ R), (hT₁_cnt.union hR_cnt).image idx, fun z hz ↦ ?_⟩
  by_cases hzV : z.toReal ∈ V
  · have hzT₁ : z.toReal ∈ ⋃ x ∈ T₁, W x := by rwa [hT₁_eq]
    rcases Set.mem_iUnion₂.mp hzT₁ with ⟨x, hxT₁, hx_gt, hx_lt⟩
    refine Set.mem_iUnion₂.mpr ⟨idx x, ⟨x, Or.inl hxT₁, rfl⟩, hb_sub x ?_⟩
    exact ⟨SorgenfreyLine.toReal_le_toReal.mp hx_gt.le,
      SorgenfreyLine.toReal_lt_toReal.mp hx_lt⟩
  · let zS : S := ⟨z, hz⟩
    have hzR : zS ∈ R := hzV
    refine Set.mem_iUnion₂.mpr ⟨idx zS, ⟨zS, Or.inr hzR, rfl⟩, hb_sub zS ?_⟩
    exact ⟨le_rfl, hb_lt zS⟩

/-- `TopologicalSpace.SorgenfreyLine` is a hereditarily Lindelöf space. -/
theorem hereditarilyLindelofSpace_sorgenfreyLine :
    HereditarilyLindelofSpace SorgenfreyLine :=
  ⟨fun S _ ↦ isLindelof_sorgenfreyLine S⟩

/-- Every cover of a subset $S \subseteq [0, T]$ by relatively $\tau_r$-open sets admits a
countable subcover. -/
theorem exists_countable_subcover_tauROpen {T : ℝ} {ι : Type*}
    (S : Set (Set.Icc (0 : ℝ) T)) (U : ι → Set (Set.Icc (0 : ℝ) T))
    (hU : ∀ i, IsTauROpen T (U i)) (hcov : S ⊆ ⋃ i, U i) :
    ∃ J : Set ι, J.Countable ∧ S ⊆ ⋃ i ∈ J, U i := by
  let S' : Set (sorgenfreySubtype T) := (sorgenfreyIntervalEquiv T).symm ⁻¹' S
  let U' : ι → Set (sorgenfreySubtype T) := fun i ↦ (sorgenfreyIntervalEquiv T).symm ⁻¹' U i
  have hL : IsLindelof S' :=
    Subtype.isLindelof_iff.mpr (isLindelof_sorgenfreyLine (Subtype.val '' S'))
  have hcov' : S' ⊆ ⋃ i, U' i := by
    intro x hx
    rcases Set.mem_iUnion.mp (hcov hx) with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  rcases hL.elim_countable_subcover U' hU hcov' with ⟨J, hJ_cnt, hJ_sub⟩
  refine ⟨J, hJ_cnt, fun t ht ↦ ?_⟩
  have hmem : sorgenfreyIntervalEquiv T t ∈ S' := by
    change (sorgenfreyIntervalEquiv T).symm (sorgenfreyIntervalEquiv T t) ∈ S
    simpa using ht
  rcases Set.mem_iUnion₂.mp (hJ_sub hmem) with ⟨i, hiJ, hit⟩
  refine Set.mem_iUnion₂.mpr ⟨i, hiJ, ?_⟩
  change (sorgenfreyIntervalEquiv T).symm (sorgenfreyIntervalEquiv T t) ∈ U i at hit
  simpa using hit

/-- Every relatively $\tau_r$-open subset $U \subseteq [0, T]$ can be written as a countable union
of relative half-open intervals $[x, b_x) \cap [0, T]$ with $x \in U$ and $x < b_x$. -/
theorem exists_countable_Ico_eq_of_isTauROpen {T : ℝ} {U : Set (Set.Icc (0 : ℝ) T)}
    (hU : IsTauROpen T U) :
    ∃ (J : Set (Set.Icc (0 : ℝ) T)) (b : J → ℝ),
      J.Countable ∧ J ⊆ U ∧ (∀ x : J, x.1.1 < b x) ∧
        U = ⋃ x : J, {s : Set.Icc (0 : ℝ) T | x.1.1 ≤ s.1 ∧ s.1 < b x} := by
  classical
  have hex : ∀ u : U, ∃ r : ℝ, u.1.1 < r ∧
      {s : Set.Icc (0 : ℝ) T | u.1.1 ≤ s.1 ∧ s.1 < r} ⊆ U := by
    intro u
    by_cases hlt : u.1.1 < T
    · rcases isTauROpen_iff.mp hU u.1 u.2 hlt with ⟨δ, hδ, hsub⟩
      exact ⟨u.1.1 + δ, by linarith, fun s hs ↦ hsub s hs.1 hs.2⟩
    · refine ⟨u.1.1 + 1, by linarith, fun s hs ↦ ?_⟩
      have huT : u.1.1 = T := le_antisymm u.1.2.2 (not_lt.mp hlt)
      have hsu : s = u.1 := Subtype.ext (le_antisymm (s.2.2.trans_eq huT.symm) hs.1)
      exact hsu ▸ u.2
  choose r hr_gt hr_sub using hex
  let W : U → Set (Set.Icc (0 : ℝ) T) :=
    fun u ↦ {s : Set.Icc (0 : ℝ) T | u.1.1 ≤ s.1 ∧ s.1 < r u}
  have hcov : U ⊆ ⋃ u : U, W u := fun t ht ↦
    Set.mem_iUnion.mpr ⟨⟨t, ht⟩, le_rfl, hr_gt ⟨t, ht⟩⟩
  rcases exists_countable_subcover_tauROpen U W
      (fun u ↦ isTauROpen_Ico T u.1.1 (r u)) hcov with ⟨J₀, hJ₀_cnt, hJ₀_sub⟩
  let J : Set (Set.Icc (0 : ℝ) T) := Subtype.val '' J₀
  have hJU : J ⊆ U := by
    rintro _ ⟨u, -, rfl⟩
    exact u.2
  let b : J → ℝ := fun x ↦ r ⟨x.1, hJU x.2⟩
  refine ⟨J, b, hJ₀_cnt.image Subtype.val, hJU, fun x ↦ hr_gt ⟨x.1, hJU x.2⟩, ?_⟩
  refine Set.Subset.antisymm (fun t ht ↦ ?_) ?_
  · rcases Set.mem_iUnion₂.mp (hJ₀_sub ht) with ⟨u, huJ₀, htu⟩
    exact Set.mem_iUnion.mpr ⟨⟨u.1, ⟨u, huJ₀, rfl⟩⟩, htu⟩
  · refine Set.iUnion_subset fun x ↦ ?_
    exact hr_sub ⟨x.1, hJU x.2⟩

end HereditaryLindelof

/-! ### Countability of subsets of $\mathbb{R}$ isolated from the right or left -/

section OneSidedIsolatedSets

/-- If every point $x$ of $A \subseteq \mathbb{R}$ admits $\delta > 0$ such that $(x, x + \delta)$
is disjoint from $A$, then $A$ is countable. -/
theorem countable_of_forall_exists_disjoint_Ioo_right {A : Set ℝ}
    (h : ∀ x ∈ A, ∃ δ > 0, Disjoint (Set.Ioo x (x + δ)) A) : A.Countable := by
  classical
  choose δ hδ_pos hδ_disj using fun x : A ↦ h x.1 x.2
  let S : Set SorgenfreyLine := SorgenfreyLine.ofReal '' A
  let U : A → Set SorgenfreyLine := fun x ↦
    Set.Ico (SorgenfreyLine.ofReal x.1) (SorgenfreyLine.ofReal (x.1 + δ x))
  have hcov : S ⊆ ⋃ x : A, U x := by
    rintro _ ⟨a, ha, rfl⟩
    refine Set.mem_iUnion.mpr ⟨⟨a, ha⟩, ?_⟩
    rw [Set.mem_Ico, SorgenfreyLine.ofReal_le_ofReal, SorgenfreyLine.ofReal_lt_ofReal]
    exact ⟨le_rfl, by linarith [hδ_pos ⟨a, ha⟩]⟩
  rcases (isLindelof_sorgenfreyLine S).elim_countable_subcover U
      (fun _ ↦ SorgenfreyLine.isOpen_Ico _ _) hcov with ⟨J, hJ_cnt, hJ_sub⟩
  refine (hJ_cnt.image Subtype.val).mono fun a ha ↦ ?_
  have hmem : SorgenfreyLine.ofReal a ∈ S := ⟨a, ha, rfl⟩
  rcases Set.mem_iUnion₂.mp (hJ_sub hmem) with ⟨x, hxJ, hax⟩
  rw [Set.mem_Ico, SorgenfreyLine.ofReal_le_ofReal, SorgenfreyLine.ofReal_lt_ofReal] at hax
  rcases eq_or_lt_of_le hax.1 with rfl | hlt
  · exact ⟨x, hxJ, rfl⟩
  · exact False.elim (Set.disjoint_left.mp (hδ_disj x) ⟨hlt, hax.2⟩ ha)

/-- If every point $x$ of $A \subseteq \mathbb{R}$ admits $\delta > 0$ such that $(x - \delta, x)$
is disjoint from $A$, then $A$ is countable. -/
theorem countable_of_forall_exists_disjoint_Ioo_left {A : Set ℝ}
    (h : ∀ x ∈ A, ∃ δ > 0, Disjoint (Set.Ioo (x - δ) x) A) : A.Countable := by
  let B : Set ℝ := (fun y : ℝ ↦ -y) ⁻¹' A
  have hB : B.Countable := by
    refine countable_of_forall_exists_disjoint_Ioo_right fun y hy ↦ ?_
    rcases h (-y) hy with ⟨δ, hδ_pos, hδ_disj⟩
    refine ⟨δ, hδ_pos, Set.disjoint_left.mpr fun z hz hzB ↦ ?_⟩
    exact Set.disjoint_left.mp hδ_disj ⟨by linarith [hz.2], by linarith [hz.1]⟩ hzB
  refine (hB.image (fun y : ℝ ↦ -y)).mono fun x hx ↦ ?_
  exact ⟨-x, by simpa [B] using hx, neg_neg x⟩

end OneSidedIsolatedSets

/-! ### Countability of discontinuity and left-limit excess sets -/

section JumpSets

/-- The jump/discontinuity set $D_1(\Gamma) := \{t \in (0, T] \mid \Gamma(t) \not\subseteq
\vec{\Gamma}(t)\}$ of a set-valued map $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$. -/
def discontinuitySet {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))) : Set (Set.Icc (0 : ℝ) T) :=
  {t : Set.Icc (0 : ℝ) T | 0 < t.1 ∧ ¬ Γ t ⊆ leftLimitSetMap Γ t}

lemma discontinuitySet_def {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))) :
    discontinuitySet Γ = {t : Set.Icc (0 : ℝ) T | 0 < t.1 ∧ ¬ Γ t ⊆ leftLimitSetMap Γ t} := rfl

@[simp, grind =]
lemma mem_discontinuitySet_iff {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))} {t : Set.Icc (0 : ℝ) T} :
    t ∈ discontinuitySet Γ ↔ 0 < t.1 ∧ ¬ Γ t ⊆ leftLimitSetMap Γ t := Iff.rfl

/-- At every $t \in (0, T] \setminus D_1(\Gamma)$, the fiber $\Gamma(t)$ is contained in the
left-limit set $\vec{\Gamma}(t)$. -/
theorem subset_leftLimitSetMap_of_notMem_discontinuitySet {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    {t : Set.Icc (0 : ℝ) T} (ht : 0 < t.1) (hnot : t ∉ discontinuitySet Γ) :
    Γ t ⊆ leftLimitSetMap Γ t := by
  by_contra hnsub
  exact hnot ⟨ht, hnsub⟩

/-- If $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$ is $\tau_r$-inner-semicontinuous and
$t \in (0, T] \setminus D_1(\Gamma)$ belongs to $\Gamma^{-1}(O)$ for an open set
$O \subseteq \mathbb{R}^d$, then $\Gamma^{-1}(O)$ is a relative Euclidean neighborhood of $t$ in
$[0, T]$. -/
theorem preimage_mem_nhds_of_notMem_discontinuitySet {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))} (hisc : IsTauRIsc Γ)
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO : IsOpen O)
    {t : Set.Icc (0 : ℝ) T} (ht : 0 < t.1) (hnot : t ∉ discontinuitySet Γ)
    (hmem : t ∈ SetValuedMap.preimage Γ O) :
    SetValuedMap.preimage Γ O ∈ 𝓝 t := by
  have hsub : Γ t ⊆ leftLimitSetMap Γ t :=
    subset_leftLimitSetMap_of_notMem_discontinuitySet ht hnot
  have hmemL : t ∈ SetValuedMap.preimage (leftLimitSetMap Γ) O := by
    rcases hmem with ⟨y, hyΓ, hyO⟩
    exact ⟨y, hsub hyΓ, hyO⟩
  rcases exists_Ioo_subset_preimage_of_mem_leftLimitSetMap hO ht hmemL with
    ⟨δ₁, hδ₁, -, hleft⟩
  by_cases hlt : t.1 < T
  · rcases isTauROpen_iff.mp (hisc O hO) t hmem hlt with ⟨δ₂, hδ₂, hright⟩
    rw [Metric.mem_nhds_iff]
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs ↦ ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hs
    have hs_lo : t.1 - δ₁ < s.1 := by linarith [(abs_lt.mp hs).1, min_le_left δ₁ δ₂]
    have hs_hi : s.1 < t.1 + δ₂ := by linarith [(abs_lt.mp hs).2, min_le_right δ₁ δ₂]
    rcases lt_or_ge s.1 t.1 with hslt | hsge
    · exact hleft s hs_lo hslt
    · exact hright s hsge hs_hi
  · have htT : t.1 = T := le_antisymm t.2.2 (not_lt.mp hlt)
    rw [Metric.mem_nhds_iff]
    refine ⟨δ₁, hδ₁, fun s hs ↦ ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hs
    have hs_lo : t.1 - δ₁ < s.1 := by linarith [(abs_lt.mp hs).1]
    rcases lt_or_eq_of_le (s.2.2.trans_eq htT.symm) with hslt | hseq
    · exact hleft s hs_lo hslt
    · exact Subtype.ext hseq ▸ hmem

/-- For any $\tau_r$-inner-semicontinuous mapping $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$,
the set $D_1(\Gamma) = \{t \in (0, T] \mid \Gamma(t) \not\subseteq \vec{\Gamma}(t)\}$ is
countable. -/
theorem countable_discontinuitySet {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hisc : IsTauRIsc Γ) : (discontinuitySet Γ).Countable := by
  rcases TopologicalSpace.exists_countable_basis (EuclideanSpace ℝ (Fin d)) with
    ⟨B, hB_cnt, -, hB_basis⟩
  have hcntB : Countable B := hB_cnt.to_subtype
  let S : B → Set (Set.Icc (0 : ℝ) T) := fun U ↦
    {t : Set.Icc (0 : ℝ) T |
      t ∈ SetValuedMap.preimage Γ U.1 ∧
        ∃ s : ℕ → Set.Icc (0 : ℝ) T, StrictMono s ∧ Tendsto s atTop (𝓝 t) ∧
          ∃ᶠ n in atTop, s n ∉ SetValuedMap.preimage Γ U.1}
  have hcov : discontinuitySet Γ ⊆ ⋃ U : B, S U := by
    rintro t ⟨ht0, hnsub⟩
    rcases Set.not_subset.mp hnsub with ⟨y, hyΓ, hynot⟩
    rw [mem_leftLimitSetMap_iff_of_pos ht0] at hynot
    push Not at hynot
    rcases hynot with ⟨s, hs_mono, hs_lim, hy_lim⟩
    rw [TopologicalSpace.mem_seqSetLiminf_iff_isOpen] at hy_lim
    push Not at hy_lim
    rcases hy_lim with ⟨V, hV_open, hyV, hV_not⟩
    rcases hB_basis.exists_subset_of_mem_open hyV hV_open with ⟨U, hUB, hyU, hUV⟩
    refine Set.mem_iUnion.mpr ⟨⟨U, hUB⟩, ⟨y, hyΓ, hyU⟩, s, hs_mono, hs_lim, ?_⟩
    refine hV_not.mono fun n hn ⟨z, hzΓ, hzU⟩ ↦ ?_
    exact Set.notMem_empty z (hn ▸ ⟨hUV hzU, hzΓ⟩)
  have hS_cnt : ∀ U : B, (S U).Countable := by
    intro U
    have hval_cnt : (Subtype.val '' S U).Countable := by
      refine countable_of_forall_exists_disjoint_Ioo_right ?_
      rintro _ ⟨t, htS, rfl⟩
      by_cases hlt : t.1 < T
      · rcases isTauROpen_iff.mp (hisc U.1 (hB_basis.isOpen U.2)) t htS.1 hlt with
          ⟨δ, hδ_pos, hδ_sub⟩
        refine ⟨δ, hδ_pos, Set.disjoint_left.mpr ?_⟩
        rintro _ ⟨htu, huδ⟩ ⟨u, huS, rfl⟩
        rcases huS.2 with ⟨s, hs_mono, hs_lim, hfreq⟩
        have hev : ∀ᶠ n in atTop, t.1 < (s n).1 :=
          ((continuous_subtype_val.tendsto u).comp hs_lim).eventually (Ioi_mem_nhds htu)
        rcases (hfreq.and_eventually hev).exists with ⟨n, hnot_mem, htn⟩
        have hsnu : (s n).1 < u.1 :=
          Subtype.coe_lt_coe.mpr (strictMono_lt_of_tendsto hs_mono hs_lim n)
        exact hnot_mem (hδ_sub (s n) htn.le (hsnu.trans huδ))
      · refine ⟨1, zero_lt_one, Set.disjoint_left.mpr ?_⟩
        rintro _ ⟨htu, -⟩ ⟨u, -, rfl⟩
        have htT : t.1 = T := le_antisymm t.2.2 (not_lt.mp hlt)
        linarith [u.2.2]
    exact (hval_cnt.preimage Subtype.val_injective).mono (Set.subset_preimage_image _ _)
  exact (Set.countable_iUnion hS_cnt).mono hcov

/-- The left-limit excess set $\{t \in (0, T] \mid \vec{\Gamma}(t) \not\subseteq \Gamma(t)\}$ of a
set-valued map $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$. -/
def leftLimitExcessSet {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))) : Set (Set.Icc (0 : ℝ) T) :=
  {t : Set.Icc (0 : ℝ) T | 0 < t.1 ∧ ¬ leftLimitSetMap Γ t ⊆ Γ t}

lemma leftLimitExcessSet_def {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))) :
    leftLimitExcessSet Γ = {t : Set.Icc (0 : ℝ) T | 0 < t.1 ∧ ¬ leftLimitSetMap Γ t ⊆ Γ t} := rfl

@[simp, grind =]
lemma mem_leftLimitExcessSet_iff {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))} {t : Set.Icc (0 : ℝ) T} :
    t ∈ leftLimitExcessSet Γ ↔ 0 < t.1 ∧ ¬ leftLimitSetMap Γ t ⊆ Γ t := Iff.rfl

/-- At every $t \in (0, T]$ outside `leftLimitExcessSet Γ`, the left-limit set $\vec{\Gamma}(t)$
is contained in $\Gamma(t)$. -/
theorem leftLimitSetMap_subset_of_notMem_leftLimitExcessSet {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    {t : Set.Icc (0 : ℝ) T} (ht : 0 < t.1) (hnot : t ∉ leftLimitExcessSet Γ) :
    leftLimitSetMap Γ t ⊆ Γ t := by
  by_contra hnsub
  exact hnot ⟨ht, hnsub⟩

/-- For any closed-valued mapping $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$, the left-limit
excess set $\{t \in (0, T] \mid \vec{\Gamma}(t) \not\subseteq \Gamma(t)\}$ is countable. -/
theorem countable_leftLimitExcessSet {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : ∀ t, IsClosed (Γ t)) : (leftLimitExcessSet Γ).Countable := by
  rcases TopologicalSpace.exists_countable_basis (EuclideanSpace ℝ (Fin d)) with
    ⟨B, hB_cnt, -, hB_basis⟩
  have hcntB : Countable B := hB_cnt.to_subtype
  let E : B → Set (Set.Icc (0 : ℝ) T) := fun U ↦
    {t : Set.Icc (0 : ℝ) T |
      0 < t.1 ∧ t ∉ SetValuedMap.preimage Γ U.1 ∧
        t ∈ SetValuedMap.preimage (leftLimitSetMap Γ) U.1}
  have hcov : leftLimitExcessSet Γ ⊆ ⋃ U : B, E U := by
    rintro t ⟨ht0, hnsub⟩
    rcases Set.not_subset.mp hnsub with ⟨y, hyL, hynot⟩
    rcases hB_basis.exists_subset_of_mem_open hynot (hclosed t).isOpen_compl with
      ⟨U, hUB, hyU, hU_sub⟩
    refine Set.mem_iUnion.mpr ⟨⟨U, hUB⟩, ht0, ?_, ⟨y, hyL, hyU⟩⟩
    rintro ⟨z, hzΓ, hzU⟩
    exact hU_sub hzU hzΓ
  have hE_cnt : ∀ U : B, (E U).Countable := by
    intro U
    have hval_cnt : (Subtype.val '' E U).Countable := by
      refine countable_of_forall_exists_disjoint_Ioo_left ?_
      rintro _ ⟨t, ⟨ht0, _, htL⟩, rfl⟩
      rcases exists_Ioo_subset_preimage_of_mem_leftLimitSetMap
          (hB_basis.isOpen U.2) ht0 htL with ⟨δ, hδ_pos, -, hδ_sub⟩
      refine ⟨δ, hδ_pos, Set.disjoint_left.mpr ?_⟩
      rintro _ ⟨hlo, hhi⟩ ⟨s, ⟨-, hs_not, -⟩, rfl⟩
      exact hs_not (hδ_sub s hlo hhi)
    exact (hval_cnt.preimage Subtype.val_injective).mono (Set.subset_preimage_image _ _)
  exact (Set.countable_iUnion hE_cnt).mono hcov

/-- For any $\tau_r$-inner-semicontinuous closed-valued mapping
$\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$, the set
$\{t \in (0, T] \mid \vec{\Gamma}(t) \neq \Gamma(t)\}$ is countable. -/
theorem countable_leftLimitSetMap_ne {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hisc : IsTauRIsc Γ) (hclosed : ∀ t, IsClosed (Γ t)) :
    {t : Set.Icc (0 : ℝ) T | 0 < t.1 ∧ leftLimitSetMap Γ t ≠ Γ t}.Countable := by
  refine ((countable_discontinuitySet hisc).union (countable_leftLimitExcessSet hclosed)).mono ?_
  rintro t ⟨ht0, hne⟩
  by_contra hnot
  rcases not_or.mp hnot with ⟨hnot₁, hnot₂⟩
  exact hne (Set.Subset.antisymm
    (leftLimitSetMap_subset_of_notMem_leftLimitExcessSet ht0 hnot₂)
    (subset_leftLimitSetMap_of_notMem_discontinuitySet ht0 hnot₁))

end JumpSets

end Papers.arxiv_2204_04632
