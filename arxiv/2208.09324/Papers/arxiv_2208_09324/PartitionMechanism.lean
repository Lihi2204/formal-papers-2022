module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Connor, "A Ptolemaic Partitioning
   Mechanism", arXiv:2208.09324, https://arxiv.org/abs/2208.09324, DOI:
   https://doi.org/10.1007/978-3-031-17849-8_12. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09324.Projection2D

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Metric Partitioning Mechanisms, Ptolemaic Ternary Partition, and Hybrid Exclusion

This module formalizes all five metric partitioning mechanisms, the novel Ptolemaic ternary
partitioning mechanism, exact comparisons, and the hybrid Hilbert–Ptolemaic mechanism from
Richard Connor's *A Ptolemaic Partitioning Mechanism* (`arXiv:2208.09324`, Sections 1.1, 2.1, 3,
4, and Appendix A):

* **Query task and sound exclusion** (`querySolutions`, `IsSoundExclusion`, `main.tex` L42, L86,
  L257–265).
* **Table 2, Rows 1–5** (`pivotInner_exclusion`, `pivotOuter_exclusion`, `hyperplane_exclusion`,
  `hilbert_exclusion`, `ptolemaic_row5_exclusion`, `main.tex` L95–143).
* **Section 2.1 & Appendix A static/dynamic separation** (`ptolemaicPart1`,
  `ptolemaicDynamicSet`, `ptolemaic_static_dynamic_separation`, `main.tex` L357–362, L617–623).
* **Section 3 ternary partition** (`ptolemaicPart1`, `ptolemaicPart2`, `ptolemaicPart3`,
  `ptolemaicPart_union`, pairwise disjointness, `main.tex` L406–412) and exclusion criteria
  (`ptolemaicExclude1`, `ptolemaicExclude2`, `ptolemaicExclude3`, `ptolemaicExcluded_sound`,
  `main.tex` L416–425).
* **Formalization note on `main.tex` L420** (`ptolemaicExclude2Literal`):
  - `ptolemaicExclude2Literal_counterexample` proves that for every `τ > 1 / 2`, the literal weak
    inequality `A - B ≥ t / τ` printed on `main.tex` L420 admits a boundary point `s ∈ S₂` with
    `dist q s = t` when `q = p₁` and `t = τ * dist p₀ p₁`.
  - Sharp repairs: strict `A - B > t / τ` (`ptolemaicExclude2_sound`, matching Table 2 Row 5 and
    the symmetric `S₁` condition), or weak `A - B ≥ t / τ` under either `0 < dist q p₁`
    (`ptolemaicExclude2Literal_sound_of_dist_pos`) or `τ ≤ 1 / 2`
    (`ptolemaicExclude2Literal_sound_of_tau_le_half`).
* **Section 4 comparisons and hybrid mechanism** (`main.tex` L33, L537–589):
  - Exact collapse to hyperplane exclusion at `τ = 1 / 2` (`ptolemaicPart3_eq_empty_of_tau_le_half`,
    `ptolemaicPart1_tau_half`, `ptolemaicPart2_tau_half`, `ptolemaicExclude1_tau_half_iff`,
    `ptolemaicExclude2_tau_half_iff`).
  - Dominance of Hilbert over hyperplane exclusion (`hilbert_dominates_hyperplane`) and containment
    of hyperplane/ball query regions inside the Ptolemaic exclusion regions.
  - Strict incomparability of Ptolemaic and Hilbert exclusion
    (`exists_hilbert_excluded_not_ptolemaic`, `exists_ptolemaic_excluded_not_hilbert`).
  - Soundness and strict dominance of the hybrid Hilbert + Ptolemaic mechanism
    (`hybridExcluded_sound`, `exists_hybrid_strictly_larger`) and multi-pivot aggregation
    (`multiPivotHybridExcluded_sound`, `pivotPairs`, `card_pivotPairs_eq_choose`,
    `pivotPair_counts_paper`).
  - Non-vacuity on both `EuclideanSpace ℝ (Fin 2)` and the non-supermetric Ptolemaic space
    `Tripod4`.
-/

public section

namespace Papers.arxiv_2208_09324

/-! ### 1. Query Solutions and Sound Exclusion -/

section Framework

variable {U : Type*} [PseudoMetricSpace U]

/-- The exact range-query solution set `{s ∈ S | dist q s ≤ t}` (`main.tex` Section 1, L42). -/
def querySolutions (S : Set U) (q : U) (t : ℝ) : Set U :=
  {s ∈ S | dist q s ≤ t}

/-- A subset `E ⊆ U` is **soundly excluded** for query `(q, t)` if every `s ∈ E` satisfies
`t < dist q s` (`main.tex` Section 1.1 L86, Section 2 L264). -/
def IsSoundExclusion (E : Set U) (q : U) (t : ℝ) : Prop :=
  ∀ s ∈ E, t < dist q s

/-- Unfolding characterization of `IsSoundExclusion`. -/
theorem isSoundExclusion_iff {E : Set U} {q : U} {t : ℝ} :
    IsSoundExclusion E q t ↔ ∀ s ∈ E, t < dist q s :=
  Iff.rfl

/-- Any soundly excluded subset is disjoint from `querySolutions S q t`. -/
theorem IsSoundExclusion.disjoint_querySolutions {S E : Set U} {q : U} {t : ℝ}
    (hE : IsSoundExclusion E q t) : Disjoint E (querySolutions S q t) := by
  rw [Set.disjoint_left]
  intro s hsE hsQ
  exact not_lt_of_ge hsQ.2 (hE s hsE)

/-- Removing a soundly excluded subset from `S` preserves all query solutions. -/
theorem IsSoundExclusion.querySolutions_subset_diff {S E : Set U} {q : U} {t : ℝ}
    (hE : IsSoundExclusion E q t) : querySolutions S q t ⊆ S \ E := by
  intro s hs
  exact ⟨hs.1, fun hsE ↦ not_lt_of_ge hs.2 (hE s hsE)⟩

/-- The empty set is vacuously soundly excluded. -/
theorem isSoundExclusion_empty (q : U) (t : ℝ) : IsSoundExclusion (∅ : Set U) q t := by
  intro _ hs; exact False.elim hs

/-- The union of two soundly excluded subsets is soundly excluded. -/
theorem IsSoundExclusion.union {E₁ E₂ : Set U} {q : U} {t : ℝ}
    (h1 : IsSoundExclusion E₁ q t) (h2 : IsSoundExclusion E₂ q t) :
    IsSoundExclusion (E₁ ∪ E₂) q t := by
  rintro s (hs | hs)
  · exact h1 s hs
  · exact h2 s hs

end Framework

/-! ### 2. Table 2 (Rows 1–5): Five Partitioning Mechanisms -/

section Table2

variable {U : Type*} [PseudoMetricSpace U]

/-- **Table 2, Row 1 (inner ball / pivot exclusion)** (`main.tex` L108–113):
in any pseudometric space, `dist s p ≤ M` and `M + t < dist q p` imply `t < dist q s`. -/
theorem pivotInner_exclusion {p q s : U} {M t : ℝ}
    (hpart : dist s p ≤ M) (hexcl : M + t < dist q p) : t < dist q s := by
  have htri : dist q p ≤ dist q s + dist s p := dist_triangle q s p
  linarith

/-- **Table 2, Row 2 (outer ball / pivot exclusion)** (`main.tex` L115–119):
in any pseudometric space, `M ≤ dist s p` and `dist q p < M - t` imply `t < dist q s`. -/
theorem pivotOuter_exclusion {p q s : U} {M t : ℝ}
    (hpart : M ≤ dist s p) (hexcl : dist q p < M - t) : t < dist q s := by
  have htri : dist s p ≤ dist s q + dist q p := dist_triangle s q p
  rw [dist_comm s q] at htri
  linarith

/-- **Table 2, Row 3 (hyperplane / hyperbolic exclusion)** (`main.tex` L121–125):
in any pseudometric space, `dist s p₀ ≤ dist s p₁` and `2 * t < dist q p₀ - dist q p₁` imply
`t < dist q s`. -/
theorem hyperplane_exclusion {p₀ p₁ q s : U} {t : ℝ}
    (hpart : dist s p₀ ≤ dist s p₁) (hexcl : 2 * t < dist q p₀ - dist q p₁) : t < dist q s := by
  have h1 : dist q p₀ ≤ dist q s + dist s p₀ := dist_triangle q s p₀
  have h2 : dist s p₁ ≤ dist s q + dist q p₁ := dist_triangle s q p₁
  rw [dist_comm s q] at h2
  linarith

/-- **Table 2, Row 4 (four-point / Hilbert exclusion)** (`main.tex` L127–131):
in any supermetric space with `0 < dist p₀ p₁`, `dist s p₀ ≤ dist s p₁` and
`2 * t < (dist q p₀ ^ 2 - dist q p₁ ^ 2) / dist p₀ p₁` imply `t < dist q s`. -/
theorem hilbert_exclusion (hU : IsSupermetric U) {p₀ p₁ q s : U} {t : ℝ}
    (hK : 0 < dist p₀ p₁) (hpart : dist s p₀ ≤ dist s p₁)
    (hexcl : 2 * t < (dist q p₀ ^ 2 - dist q p₁ ^ 2) / dist p₀ p₁) : t < dist q s := by
  have h4 := dist_proj2D_le_dist hU hK q s
  have hx_le : proj2DX p₀ p₁ q - proj2DX p₀ p₁ s ≤ dist (proj2D p₀ p₁ q) (proj2D p₀ p₁ s) :=
    le_trans (le_abs_self _) (abs_proj2DX_sub_le_dist_proj2D p₀ p₁ q s)
  have hxs_le : proj2DX p₀ p₁ s - dist p₀ p₁ / 2 ≤ 0 := by
    rw [proj2DX_sub_half_dist hK s]
    have hsq : dist s p₀ ^ 2 ≤ dist s p₁ ^ 2 := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hpart
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) (by positivity)
  have hxq_sub := proj2DX_sub_half_dist hK q
  have ht_lt : t < proj2DX p₀ p₁ q - dist p₀ p₁ / 2 := by
    rw [hxq_sub]
    have hdiv : (dist q p₀ ^ 2 - dist q p₁ ^ 2) / (2 * dist p₀ p₁) =
        ((dist q p₀ ^ 2 - dist q p₁ ^ 2) / dist p₀ p₁) / 2 := by
      field_simp [hK.ne']
    linarith
  linarith

/-- **Table 2, Row 5 (Ptolemaic partitioning exclusion)** (`main.tex` L133–138):
in any Ptolemaic space, for `0 < τ`, if `dist s p₀ ≤ dist s p₁`,
`τ * dist p₀ p₁ ≤ dist s p₁`, and `t / τ < dist q p₀ - dist q p₁`, then `t < dist q s`. -/
theorem ptolemaic_row5_exclusion (hU : IsPtolemaic U) {p₀ p₁ q s : U} {τ t : ℝ}
    (hτ : 0 < τ) (hpart1 : dist s p₀ ≤ dist s p₁) (hpart2 : τ * dist p₀ p₁ ≤ dist s p₁)
    (hexcl : t / τ < dist q p₀ - dist q p₁) : t < dist q s := by
  by_cases ht : t < 0
  · exact lt_of_lt_of_le ht dist_nonneg
  push Not at ht
  have hdiff_pos : 0 < dist q p₀ - dist q p₁ := lt_of_le_of_lt (div_nonneg ht hτ.le) hexcl
  have hK_pos : 0 < dist p₀ p₁ := by
    by_contra hK0
    have hKeq : dist p₀ p₁ = 0 := le_antisymm (not_lt.mp hK0) dist_nonneg
    have h1 : dist q p₀ ≤ dist q p₁ := by
      have h := dist_triangle q p₁ p₀; rw [dist_comm p₁ p₀, hKeq, add_zero] at h; exact h
    linarith
  have hptol := hU.ptolemy_ineq q p₁ p₀ s
  rw [dist_comm p₁ p₀, dist_comm s q, dist_comm p₁ s, dist_comm p₀ s] at hptol
  have hBC : dist q p₁ * dist s p₀ ≤ dist q p₁ * dist s p₁ :=
    mul_le_mul_of_nonneg_left hpart1 dist_nonneg
  have hKX : dist s p₁ * (dist q p₀ - dist q p₁) ≤ dist p₀ p₁ * dist q s := by linarith
  have hlow : τ * dist p₀ p₁ * (dist q p₀ - dist q p₁) ≤ dist s p₁ * (dist q p₀ - dist q p₁) :=
    mul_le_mul_of_nonneg_right hpart2 hdiff_pos.le
  have hstrict : dist p₀ p₁ * t < τ * dist p₀ p₁ * (dist q p₀ - dist q p₁) := by
    have h1 : τ * dist p₀ p₁ * (t / τ) < τ * dist p₀ p₁ * (dist q p₀ - dist q p₁) :=
      mul_lt_mul_of_pos_left hexcl (mul_pos hτ hK_pos)
    have h2 : τ * dist p₀ p₁ * (t / τ) = dist p₀ p₁ * t := by field_simp [hτ.ne']
    linarith
  have hKlt : dist p₀ p₁ * t < dist p₀ p₁ * dist q s := by linarith [hKX, hlow, hstrict]
  exact lt_of_mul_lt_mul_left hKlt hK_pos.le

end Table2

/-! ### 3. Section 2.1, Section 3, and Appendix A: The Ternary Ptolemaic Mechanism -/

section TernaryMechanism

variable {U : Type*} [PseudoMetricSpace U]

/-- Static region `S` of Section 2.1 (`main.tex` L358) and Appendix A (`main.tex` L618);
identical to the first class `S₁` of Section 3 (`main.tex` L409). -/
def ptolemaicPart1 (S : Set U) (p₀ p₁ : U) (τ : ℝ) : Set U :=
  {s ∈ S | dist s p₁ ≤ dist s p₀ ∧ τ * dist p₀ p₁ ≤ dist s p₀}

/-- Second class `S₂` of the ternary Ptolemaic partition (`main.tex` Section 3, L410). -/
def ptolemaicPart2 (S : Set U) (p₀ p₁ : U) (τ : ℝ) : Set U :=
  {s ∈ S | dist s p₀ < dist s p₁ ∧ τ * dist p₀ p₁ ≤ dist s p₁}

/-- Third (central) class `S₃` of the ternary Ptolemaic partition (`main.tex` Section 3, L411). -/
def ptolemaicPart3 (S : Set U) (p₀ p₁ : U) (τ : ℝ) : Set U :=
  {s ∈ S | dist s p₀ < τ * dist p₀ p₁ ∧ dist s p₁ < τ * dist p₀ p₁}

/-- Dynamic hyperbolic query region `Q` of Section 2.1 (`main.tex` L359) and Appendix A
(`main.tex` L619). -/
def ptolemaicDynamicSet (p₀ p₁ : U) (τ t : ℝ) : Set U :=
  {q : U | t / τ < dist q p₁ - dist q p₀}

/-- **Covering property of the ternary partition** (`main.tex` Section 3, L406–412):
`S₁ ∪ S₂ ∪ S₃ = S`. -/
theorem ptolemaicPart_union (S : Set U) (p₀ p₁ : U) (τ : ℝ) :
    ptolemaicPart1 S p₀ p₁ τ ∪ ptolemaicPart2 S p₀ p₁ τ ∪ ptolemaicPart3 S p₀ p₁ τ = S := by
  ext s
  simp only [Set.mem_union, ptolemaicPart1, ptolemaicPart2, ptolemaicPart3, Set.mem_ofPred_eq]
  constructor
  · rintro ((⟨hs, _⟩ | ⟨hs, _⟩) | ⟨hs, _⟩) <;> exact hs
  · intro hs
    by_cases hcmp : dist s p₁ ≤ dist s p₀
    · by_cases hrad : τ * dist p₀ p₁ ≤ dist s p₀
      · exact Or.inl (Or.inl ⟨hs, hcmp, hrad⟩)
      · push Not at hrad
        exact Or.inr ⟨hs, hrad, lt_of_le_of_lt hcmp hrad⟩
    · push Not at hcmp
      by_cases hrad : τ * dist p₀ p₁ ≤ dist s p₁
      · exact Or.inl (Or.inr ⟨hs, hcmp, hrad⟩)
      · push Not at hrad
        exact Or.inr ⟨hs, lt_trans hcmp hrad, hrad⟩

/-- `S₁` and `S₂` are disjoint. -/
theorem ptolemaicPart1_disjoint_part2 (S : Set U) (p₀ p₁ : U) (τ : ℝ) :
    Disjoint (ptolemaicPart1 S p₀ p₁ τ) (ptolemaicPart2 S p₀ p₁ τ) := by
  rw [Set.disjoint_left]
  intro s h1 h2
  exact not_lt_of_ge h1.2.1 h2.2.1

/-- `S₁` and `S₃` are disjoint. -/
theorem ptolemaicPart1_disjoint_part3 (S : Set U) (p₀ p₁ : U) (τ : ℝ) :
    Disjoint (ptolemaicPart1 S p₀ p₁ τ) (ptolemaicPart3 S p₀ p₁ τ) := by
  rw [Set.disjoint_left]
  intro s h1 h3
  exact not_lt_of_ge h1.2.2 h3.2.1

/-- `S₂` and `S₃` are disjoint. -/
theorem ptolemaicPart2_disjoint_part3 (S : Set U) (p₀ p₁ : U) (τ : ℝ) :
    Disjoint (ptolemaicPart2 S p₀ p₁ τ) (ptolemaicPart3 S p₀ p₁ τ) := by
  rw [Set.disjoint_left]
  intro s h2 h3
  exact not_lt_of_ge h2.2.2 h3.2.2

/-- **Section 2.1 & Appendix A static–dynamic separation** (`main.tex` L357–362, L617–623):
in any Ptolemaic space, for `0 < τ`, every `q ∈ Q` and `s ∈ S₁` satisfy `t < dist q s`. -/
theorem ptolemaic_static_dynamic_separation (hU : IsPtolemaic U) (S : Set U) {p₀ p₁ : U}
    {τ t : ℝ} (hτ : 0 < τ) {q : U} (hq : q ∈ ptolemaicDynamicSet p₀ p₁ τ t) :
    IsSoundExclusion (ptolemaicPart1 S p₀ p₁ τ) q t := by
  intro s hs
  have hpart2 : τ * dist p₁ p₀ ≤ dist s p₀ := by rw [dist_comm]; exact hs.2.2
  exact ptolemaic_row5_exclusion hU hτ hs.2.1 hpart2 hq

/-- Exclusion condition for class `S₁` (`main.tex` Section 3, L419):
`d(q, p₁) - d(q, p₀) > t / τ ∨ d(q, p₀) < τ * d(p₀, p₁) - t`. -/
def ptolemaicExclude1 (p₀ p₁ q : U) (τ t : ℝ) : Prop :=
  t / τ < dist q p₁ - dist q p₀ ∨ dist q p₀ < τ * dist p₀ p₁ - t

/-- Repaired symmetric exclusion condition for class `S₂` (matching Table 2 Row 5 and `S₁`):
`d(q, p₀) - d(q, p₁) > t / τ ∨ d(q, p₁) < τ * d(p₀, p₁) - t`. -/
def ptolemaicExclude2 (p₀ p₁ q : U) (τ t : ℝ) : Prop :=
  t / τ < dist q p₀ - dist q p₁ ∨ dist q p₁ < τ * dist p₀ p₁ - t

/-- Literal exclusion condition for class `S₂` printed on `main.tex` Section 3, L420, using the
non-strict inequality `d(q, p₀) - d(q, p₁) ≥ t / τ`. -/
def ptolemaicExclude2Literal (p₀ p₁ q : U) (τ t : ℝ) : Prop :=
  t / τ ≤ dist q p₀ - dist q p₁ ∨ dist q p₁ < τ * dist p₀ p₁ - t

/-- Exclusion condition for class `S₃` (`main.tex` Section 3, L421):
`d(q, p₀) ≥ τ * d(p₀, p₁) + t ∨ d(q, p₁) ≥ τ * d(p₀, p₁) + t`. -/
def ptolemaicExclude3 (p₀ p₁ q : U) (τ t : ℝ) : Prop :=
  τ * dist p₀ p₁ + t ≤ dist q p₀ ∨ τ * dist p₀ p₁ + t ≤ dist q p₁

/-- **Soundness of `S₁` exclusion** (`main.tex` Section 3, L419). -/
theorem ptolemaicExclude1_sound (hU : IsPtolemaic U) (S : Set U) {p₀ p₁ q : U} {τ t : ℝ}
    (hτ : 0 < τ) (hexcl : ptolemaicExclude1 p₀ p₁ q τ t) :
    IsSoundExclusion (ptolemaicPart1 S p₀ p₁ τ) q t := by
  intro s hs
  rcases hexcl with hptol | hball
  · exact ptolemaic_static_dynamic_separation hU S hτ hptol s hs
  · exact pivotOuter_exclusion hs.2.2 hball

/-- **Soundness of repaired `S₂` exclusion** (`main.tex` Section 3, L420 with strict `>` matching
Table 2 Row 5). -/
theorem ptolemaicExclude2_sound (hU : IsPtolemaic U) (S : Set U) {p₀ p₁ q : U} {τ t : ℝ}
    (hτ : 0 < τ) (hexcl : ptolemaicExclude2 p₀ p₁ q τ t) :
    IsSoundExclusion (ptolemaicPart2 S p₀ p₁ τ) q t := by
  intro s hs
  rcases hexcl with hptol | hball
  · exact ptolemaic_row5_exclusion hU hτ hs.2.1.le hs.2.2 hptol
  · exact pivotOuter_exclusion hs.2.2 hball

/-- **Boundary counterexample to the literal weak inequality on `main.tex` L420**:
for every `τ > 1 / 2`, in `EuclideanSpace ℝ (Fin 2)` with `p₀ = (0, 0)`, `p₁ = (1, 0)`,
`q = p₁`, `s = (1 - τ, 0)`, and `t = τ`, we have `p₀ ≠ p₁`, `0 < t`, `s ∈ S₂`, and
`ptolemaicExclude2Literal p₀ p₁ q τ t`, yet `dist q s = t` (so `s` is a valid query solution
and is falsely excluded by the non-strict condition `A - B ≥ t / τ`). -/
theorem ptolemaicExclude2Literal_counterexample {τ : ℝ} (hτ : 1 / 2 < τ) :
    ∃ (p₀ p₁ q s : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      p₀ ≠ p₁ ∧ 0 < t ∧
      s ∈ ptolemaicPart2 Set.univ p₀ p₁ τ ∧
      ptolemaicExclude2Literal p₀ p₁ q τ t ∧
      dist q s = t ∧ ¬ t < dist q s := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 - τ, 0]
  have hdist01 : dist p₀ p₁ = 1 := by
    have hsq : dist p₀ p₁ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
      simp only [p₀, p₁, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
  have hds0 : dist s p₀ = |1 - τ| := by
    have hsq : dist s p₀ ^ 2 = |1 - τ| ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
        sq_abs]
      simp only [s, p₀, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      ring
    exact (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp hsq
  have hds1 : dist s p₁ = τ := by
    have hsq : dist s p₁ ^ 2 = τ ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
      simp only [s, p₁, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    exact (sq_eq_sq₀ dist_nonneg (by linarith)).mp hsq
  refine ⟨p₀, p₁, p₁, s, τ, ?_, by linarith, ?_, ?_, ?_, ?_⟩
  · intro h; rw [h, dist_self] at hdist01; norm_num at hdist01
  · refine ⟨Set.mem_univ _, ?_, ?_⟩
    · rw [hds0, hds1, abs_lt]; constructor <;> linarith
    · rw [hds1, hdist01, mul_one]
  · left
    rw [dist_comm p₁ p₀, hdist01, dist_self, sub_zero, div_self (by linarith : τ ≠ 0)]
  · rw [dist_comm, hds1]
  · rw [dist_comm, hds1]; exact lt_irrefl τ

/-- **Sharp repair (1) for the literal `main.tex` L420 condition**:
the weak inequality `A - B ≥ t / τ` IS sound in every Ptolemaic space whenever `0 < dist q p₁`
(i.e. `q ≠ p₁` in a metric space). -/
theorem ptolemaicExclude2Literal_sound_of_dist_pos (hU : IsPtolemaic U) (S : Set U)
    {p₀ p₁ q : U} {τ t : ℝ} (hτ : 0 < τ) (hq1 : 0 < dist q p₁)
    (hexcl : ptolemaicExclude2Literal p₀ p₁ q τ t) :
    IsSoundExclusion (ptolemaicPart2 S p₀ p₁ τ) q t := by
  intro s hs
  rcases hexcl with hptol | hball
  · by_cases ht : t < 0
    · exact lt_of_lt_of_le ht dist_nonneg
    push Not at ht
    have hK_pos : 0 < dist p₀ p₁ := by
      by_contra hK0
      have hKeq : dist p₀ p₁ = 0 := le_antisymm (not_lt.mp hK0) dist_nonneg
      have hle : dist s p₁ ≤ dist s p₀ := by
        have h := dist_triangle s p₀ p₁; rw [hKeq, add_zero] at h; exact h
      linarith [hs.2.1]
    have hptol_ineq := hU.ptolemy_ineq q p₁ p₀ s
    rw [dist_comm p₁ p₀, dist_comm s q, dist_comm p₁ s, dist_comm p₀ s] at hptol_ineq
    have hstrict_BC : dist q p₁ * dist s p₀ < dist q p₁ * dist s p₁ :=
      mul_lt_mul_of_pos_left hs.2.1 hq1
    have hKX : dist s p₁ * (dist q p₀ - dist q p₁) < dist p₀ p₁ * dist q s := by linarith
    have hdiff_nonneg : 0 ≤ dist q p₀ - dist q p₁ := le_trans (div_nonneg ht hτ.le) hptol
    have hlow : dist p₀ p₁ * t ≤ dist s p₁ * (dist q p₀ - dist q p₁) := by
      have h1 : τ * dist p₀ p₁ * (t / τ) ≤ τ * dist p₀ p₁ * (dist q p₀ - dist q p₁) :=
        mul_le_mul_of_nonneg_left hptol (mul_nonneg hτ.le hK_pos.le)
      have h2 : τ * dist p₀ p₁ * (dist q p₀ - dist q p₁) ≤
          dist s p₁ * (dist q p₀ - dist q p₁) :=
        mul_le_mul_of_nonneg_right hs.2.2 hdiff_nonneg
      have h3 : τ * dist p₀ p₁ * (t / τ) = dist p₀ p₁ * t := by field_simp [hτ.ne']
      linarith
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hlow hKX) hK_pos.le
  · exact pivotOuter_exclusion hs.2.2 hball

/-- **Sharp repair (2) for the literal `main.tex` L420 condition**:
when `0 < τ ≤ 1 / 2`, the weak inequality `A - B ≥ t / τ` IS sound for every `q`, including
`q = p₁` (since `dist s p₀ < dist s p₁` forces `dist s p₁ > dist p₀ p₁ / 2 ≥ τ * dist p₀ p₁`). -/
theorem ptolemaicExclude2Literal_sound_of_tau_le_half (hU : IsPtolemaic U) (S : Set U)
    {p₀ p₁ q : U} {τ t : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 2)
    (hexcl : ptolemaicExclude2Literal p₀ p₁ q τ t) :
    IsSoundExclusion (ptolemaicPart2 S p₀ p₁ τ) q t := by
  by_cases hq1 : 0 < dist q p₁
  · exact ptolemaicExclude2Literal_sound_of_dist_pos hU S hτ0 hq1 hexcl
  · have hq1_eq : dist q p₁ = 0 := le_antisymm (not_lt.mp hq1) dist_nonneg
    intro s hs
    rcases hexcl with hptol | hball
    · have hA_le : dist q p₀ ≤ dist p₀ p₁ := by
        have h := dist_triangle q p₁ p₀
        rw [hq1_eq, zero_add, dist_comm p₁ p₀] at h
        exact h
      have hqs_ge : dist s p₁ ≤ dist q s := by
        have h := dist_triangle s q p₁
        rw [hq1_eq, add_zero, dist_comm s q] at h
        exact h
      have htri : dist p₀ p₁ ≤ dist s p₀ + dist s p₁ := by
        have h := dist_triangle p₀ s p₁; rw [dist_comm p₀ s] at h; exact h
      have hD_gt : dist p₀ p₁ / 2 < dist s p₁ := by linarith [hs.2.1]
      have ht_le : t ≤ τ * dist p₀ p₁ := by
        rw [hq1_eq, sub_zero, div_le_iff₀ hτ0] at hptol
        nlinarith
      have hτK_le : τ * dist p₀ p₁ ≤ dist p₀ p₁ / 2 := by
        have hK0 : 0 ≤ dist p₀ p₁ := dist_nonneg
        nlinarith
      linarith
    · exact pivotOuter_exclusion hs.2.2 hball

/-- **Soundness of `S₃` exclusion** (`main.tex` Section 3, L421):
holds in any pseudometric space (by triangle inequality alone). -/
theorem ptolemaicExclude3_sound (S : Set U) {p₀ p₁ q : U} {τ t : ℝ}
    (hexcl : ptolemaicExclude3 p₀ p₁ q τ t) :
    IsSoundExclusion (ptolemaicPart3 S p₀ p₁ τ) q t := by
  intro s hs
  rcases hexcl with h0 | h1
  · have htri : dist q p₀ ≤ dist q s + dist s p₀ := dist_triangle q s p₀
    linarith [hs.2.1]
  · have htri : dist q p₁ ≤ dist q s + dist s p₁ := dist_triangle q s p₁
    linarith [hs.2.2]

/-- The total subset of `S` excluded by the ternary Ptolemaic partitioning mechanism for pivot
pair `(p₀, p₁)`, parameter `τ`, query `q`, and threshold `t`. -/
def ptolemaicExcluded (S : Set U) (p₀ p₁ q : U) (τ t : ℝ) : Set U :=
  {s ∈ S |
    (s ∈ ptolemaicPart1 S p₀ p₁ τ ∧ ptolemaicExclude1 p₀ p₁ q τ t) ∨
    (s ∈ ptolemaicPart2 S p₀ p₁ τ ∧ ptolemaicExclude2 p₀ p₁ q τ t) ∨
    (s ∈ ptolemaicPart3 S p₀ p₁ τ ∧ ptolemaicExclude3 p₀ p₁ q τ t)}

/-- **Full soundness of the ternary Ptolemaic partitioning mechanism** (`main.tex` Section 3):
in any Ptolemaic space with `0 < τ`, every point in `ptolemaicExcluded` satisfies `t < dist q s`,
so pruning excluded classes preserves 100% of exact query solutions. -/
theorem ptolemaicExcluded_sound (hU : IsPtolemaic U) (S : Set U) (p₀ p₁ q : U) {τ t : ℝ}
    (hτ : 0 < τ) : IsSoundExclusion (ptolemaicExcluded S p₀ p₁ q τ t) q t := by
  rintro s ⟨_, ⟨hs1, he1⟩ | ⟨hs2, he2⟩ | ⟨hs3, he3⟩⟩
  · exact ptolemaicExclude1_sound hU S hτ he1 s hs1
  · exact ptolemaicExclude2_sound hU S hτ he2 s hs2
  · exact ptolemaicExclude3_sound S he3 s hs3

/-- Helper computing Euclidean distance between x-axis points in `EuclideanSpace ℝ (Fin 2)`. -/
private lemma dist_xaxis_fin2 (a b : ℝ) :
    dist (WithLp.toLp 2 ![a, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![b, 0]) = |a - b| := by
  have hsq : dist (WithLp.toLp 2 ![a, 0] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![b, 0]) ^ 2 = |a - b| ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
      sq_abs]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  exact (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp hsq

/-- Simultaneous exclusion of `S₃` together with `S₁` (and symmetrically `S₂`) is possible
(`main.tex` Section 3, L425). -/
theorem exists_simultaneous_exclude_part3 :
    ∃ (p₀ p₁ q₁ q₂ : EuclideanSpace ℝ (Fin 2)) (τ t : ℝ),
      p₀ ≠ p₁ ∧ 1 / 2 < τ ∧ 0 < t ∧
      (ptolemaicExclude1 p₀ p₁ q₁ τ t ∧ ptolemaicExclude3 p₀ p₁ q₁ τ t) ∧
      (ptolemaicExclude2 p₀ p₁ q₂ τ t ∧ ptolemaicExclude3 p₀ p₁ q₂ τ t) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let q₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, 0]
  let q₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 0]
  refine ⟨p₀, p₁, q₁, q₂, 1, 1 / 5, ?_, by norm_num, by norm_num, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h; have := dist_xaxis_fin2 0 1
    rw [show p₀ = WithLp.toLp 2 ![0, 0] from rfl,
      show p₁ = WithLp.toLp 2 ![1, 0] from rfl] at h
    rw [h, dist_self] at this; norm_num at this
  · left; simp only [p₀, p₁, q₁, dist_xaxis_fin2]; norm_num
  · right; simp only [p₀, p₁, q₁, dist_xaxis_fin2]; norm_num
  · left; simp only [p₀, p₁, q₂, dist_xaxis_fin2]; norm_num
  · left; simp only [p₀, p₁, q₂, dist_xaxis_fin2]; norm_num

end TernaryMechanism

/-! ### 4. Section 4: Special Cases, Comparisons, Hybrid Mechanism, and Multi-Pivot Union -/

section ComparisonsAndHybrid

variable {U : Type*} [PseudoMetricSpace U]

/-- **Reduction at `τ ≤ 1 / 2`**: the central region `S₃` is empty (`main.tex` L554, L559). -/
theorem ptolemaicPart3_eq_empty_of_tau_le_half (S : Set U) (p₀ p₁ : U) {τ : ℝ}
    (hτ : τ ≤ 1 / 2) : ptolemaicPart3 S p₀ p₁ τ = ∅ := by
  ext s
  simp only [ptolemaicPart3, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, h0, h1⟩
  have htri : dist p₀ p₁ ≤ dist s p₀ + dist s p₁ := by
    have h := dist_triangle p₀ s p₁; rw [dist_comm p₀ s] at h; exact h
  have hK0 : 0 ≤ dist p₀ p₁ := dist_nonneg
  nlinarith

/-- At `τ = 1 / 2`, `S₁` coincides with the standard hyperplane half-space
`{s ∈ S | dist s p₁ ≤ dist s p₀}` (`main.tex` L554, L559). -/
theorem ptolemaicPart1_tau_half (S : Set U) (p₀ p₁ : U) :
    ptolemaicPart1 S p₀ p₁ (1 / 2) = {s ∈ S | dist s p₁ ≤ dist s p₀} := by
  ext s
  simp only [ptolemaicPart1, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hs, hcmp, _⟩; exact ⟨hs, hcmp⟩
  · rintro ⟨hs, hcmp⟩
    have htri : dist p₀ p₁ ≤ dist s p₀ + dist s p₁ := by
      have h := dist_triangle p₀ s p₁; rw [dist_comm p₀ s] at h; exact h
    exact ⟨hs, hcmp, by linarith⟩

/-- At `τ = 1 / 2`, `S₂` coincides with the complementary hyperplane half-space
`{s ∈ S | dist s p₀ < dist s p₁}` (`main.tex` L554, L559). -/
theorem ptolemaicPart2_tau_half (S : Set U) (p₀ p₁ : U) :
    ptolemaicPart2 S p₀ p₁ (1 / 2) = {s ∈ S | dist s p₀ < dist s p₁} := by
  ext s
  simp only [ptolemaicPart2, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hs, hcmp, _⟩; exact ⟨hs, hcmp⟩
  · rintro ⟨hs, hcmp⟩
    have htri : dist p₀ p₁ ≤ dist s p₀ + dist s p₁ := by
      have h := dist_triangle p₀ s p₁; rw [dist_comm p₀ s] at h; exact h
    exact ⟨hs, hcmp, by linarith⟩

/-- At `τ = 1 / 2`, the full exclusion condition for `S₁` (including the triangle-inequality ball
branch) is logically equivalent to traditional hyperplane exclusion `2 * t < d(q, p₁) - d(q, p₀)`
(`main.tex` L554, L559). -/
theorem ptolemaicExclude1_tau_half_iff (p₀ p₁ q : U) (t : ℝ) :
    ptolemaicExclude1 p₀ p₁ q (1 / 2) t ↔ 2 * t < dist q p₁ - dist q p₀ := by
  unfold ptolemaicExclude1
  constructor
  · rintro (h | h)
    · linarith
    · have htri : dist p₀ p₁ ≤ dist q p₀ + dist q p₁ := by
        have h1 := dist_triangle p₀ q p₁; rw [dist_comm p₀ q] at h1; exact h1
      linarith
  · intro h; left; linarith

/-- At `τ = 1 / 2`, the full exclusion condition for `S₂` is logically equivalent to traditional
hyperplane exclusion `2 * t < d(q, p₀) - d(q, p₁)` (`main.tex` L554, L559). -/
theorem ptolemaicExclude2_tau_half_iff (p₀ p₁ q : U) (t : ℝ) :
    ptolemaicExclude2 p₀ p₁ q (1 / 2) t ↔ 2 * t < dist q p₀ - dist q p₁ := by
  unfold ptolemaicExclude2
  constructor
  · rintro (h | h)
    · linarith
    · have htri : dist p₀ p₁ ≤ dist q p₀ + dist q p₁ := by
        have h1 := dist_triangle p₀ q p₁; rw [dist_comm p₀ q] at h1; exact h1
      linarith
  · intro h; left; linarith

/-- **Hilbert exclusion dominates hyperplane exclusion** (`main.tex` Section 4.3, L577):
for `0 < dist p₀ p₁` and `0 ≤ t`, every query excluded by hyperplane exclusion is also excluded
by Hilbert exclusion. -/
theorem hilbert_dominates_hyperplane {p₀ p₁ q : U} {t : ℝ}
    (hK : 0 < dist p₀ p₁) (ht : 0 ≤ t)
    (hhyp : 2 * t < dist q p₀ - dist q p₁) :
    2 * t < (dist q p₀ ^ 2 - dist q p₁ ^ 2) / dist p₀ p₁ := by
  have htri : dist p₀ p₁ ≤ dist q p₀ + dist q p₁ := by
    have h := dist_triangle p₀ q p₁; rw [dist_comm p₀ q] at h; exact h
  have hdiff_pos : 0 < dist q p₀ - dist q p₁ := by linarith
  have hfac : dist q p₀ ^ 2 - dist q p₁ ^ 2 =
      (dist q p₀ - dist q p₁) * (dist q p₀ + dist q p₁) := by ring
  rw [lt_div_iff₀ hK, hfac]
  have h1 : (dist q p₀ - dist q p₁) * dist p₀ p₁ ≤
      (dist q p₀ - dist q p₁) * (dist q p₀ + dist q p₁) :=
    mul_le_mul_of_nonneg_left htri hdiff_pos.le
  have h2 : 2 * t * dist p₀ p₁ < (dist q p₀ - dist q p₁) * dist p₀ p₁ :=
    mul_lt_mul_of_pos_right hhyp hK
  linarith

/-- For `1 / 2 ≤ τ` and `0 ≤ t`, the Ptolemaic exclusion condition for `S₁` is implied by both
hyperplane exclusion and outer-ball pivot exclusion (`main.tex` Abstract L33, Section 3 L377). -/
theorem hyperplane_imp_ptolemaicExclude1 {p₀ p₁ q : U} {τ t : ℝ}
    (hτ : 1 / 2 ≤ τ) (ht : 0 ≤ t) (hhyp : 2 * t < dist q p₁ - dist q p₀) :
    ptolemaicExclude1 p₀ p₁ q τ t := by
  left
  have hτ_pos : 0 < τ := by linarith
  have hle : t / τ ≤ 2 * t := by
    rw [div_le_iff₀ hτ_pos]; nlinarith
  linarith

/-- Outer-ball pivot exclusion implies `ptolemaicExclude1` (`main.tex` L377). -/
theorem pivotOuter_imp_ptolemaicExclude1 {p₀ p₁ q : U} {τ t : ℝ}
    (hball : dist q p₀ < τ * dist p₀ p₁ - t) : ptolemaicExclude1 p₀ p₁ q τ t :=
  Or.inr hball

/-- Inner-ball pivot exclusion implies `ptolemaicExclude3` (`main.tex` L398). -/
theorem pivotInner_imp_ptolemaicExclude3 {p₀ p₁ q : U} {τ t : ℝ}
    (hball : τ * dist p₀ p₁ + t ≤ dist q p₀) : ptolemaicExclude3 p₀ p₁ q τ t :=
  Or.inl hball

/-- First half-space `{s ∈ S | dist s p₁ ≤ dist s p₀}` of Hilbert partitioning. -/
def hilbertPart1 (S : Set U) (p₀ p₁ : U) : Set U :=
  {s ∈ S | dist s p₁ ≤ dist s p₀}

/-- Second half-space `{s ∈ S | dist s p₀ < dist s p₁}` of Hilbert partitioning. -/
def hilbertPart2 (S : Set U) (p₀ p₁ : U) : Set U :=
  {s ∈ S | dist s p₀ < dist s p₁}

/-- Hilbert exclusion condition for `hilbertPart1` (`main.tex` Table 2 Row 4, L130). -/
def hilbertExclude1 (p₀ p₁ q : U) (t : ℝ) : Prop :=
  2 * t < (dist q p₁ ^ 2 - dist q p₀ ^ 2) / dist p₀ p₁

/-- Hilbert exclusion condition for `hilbertPart2` (`main.tex` Table 2 Row 4, L130). -/
def hilbertExclude2 (p₀ p₁ q : U) (t : ℝ) : Prop :=
  2 * t < (dist q p₀ ^ 2 - dist q p₁ ^ 2) / dist p₀ p₁

/-- Subset of `S` excluded by the Hilbert (four-point) partitioning mechanism for pivot pair
`(p₀, p₁)`. -/
def hilbertExcluded (S : Set U) (p₀ p₁ q : U) (t : ℝ) : Set U :=
  {s ∈ S |
    (s ∈ hilbertPart1 S p₀ p₁ ∧ hilbertExclude1 p₀ p₁ q t) ∨
    (s ∈ hilbertPart2 S p₀ p₁ ∧ hilbertExclude2 p₀ p₁ q t)}

/-- Soundness of Hilbert partitioning exclusion in any supermetric space with `0 < dist p₀ p₁`. -/
theorem hilbertExcluded_sound (hU : IsSupermetric U) (S : Set U) {p₀ p₁ : U}
    (hK : 0 < dist p₀ p₁) (q : U) (t : ℝ) :
    IsSoundExclusion (hilbertExcluded S p₀ p₁ q t) q t := by
  rintro s ⟨_, ⟨hs1, he1⟩ | ⟨hs2, he2⟩⟩
  · have hK' : 0 < dist p₁ p₀ := by rw [dist_comm]; exact hK
    have he1' : 2 * t < (dist q p₁ ^ 2 - dist q p₀ ^ 2) / dist p₁ p₀ := by
      rw [dist_comm p₁ p₀]; exact he1
    exact hilbert_exclusion hU hK' hs1.2 he1'
  · exact hilbert_exclusion hU hK hs2.2.le he2

/-- **Hybrid Hilbert + Ptolemaic exclusion set** (`main.tex` Section 4.1 & 4.3, L537, L577–581):
union of all points excluded by either the two Hilbert classes or the three Ptolemaic classes
for the same pair of reference points `(p₀, p₁)`. -/
def hybridExcluded (S : Set U) (p₀ p₁ q : U) (τ t : ℝ) : Set U :=
  hilbertExcluded S p₀ p₁ q t ∪ ptolemaicExcluded S p₀ p₁ q τ t

/-- **Soundness of the hybrid Hilbert + Ptolemaic mechanism** (`main.tex` L537, L577–581). -/
theorem hybridExcluded_sound (hU : IsSupermetric U) (S : Set U) {p₀ p₁ : U}
    (hK : 0 < dist p₀ p₁) (q : U) {τ t : ℝ} (hτ : 0 < τ) :
    IsSoundExclusion (hybridExcluded S p₀ p₁ q τ t) q t :=
  (hilbertExcluded_sound hU S hK q t).union (ptolemaicExcluded_sound hU.isPtolemaic S p₀ p₁ q hτ)

/-- The hybrid excluded set always contains the Hilbert excluded set. -/
theorem hilbertExcluded_subset_hybridExcluded (S : Set U) (p₀ p₁ q : U) (τ t : ℝ) :
    hilbertExcluded S p₀ p₁ q t ⊆ hybridExcluded S p₀ p₁ q τ t :=
  Set.subset_union_left

/-- The hybrid excluded set always contains the Ptolemaic excluded set. -/
theorem ptolemaicExcluded_subset_hybridExcluded (S : Set U) (p₀ p₁ q : U) (τ t : ℝ) :
    ptolemaicExcluded S p₀ p₁ q τ t ⊆ hybridExcluded S p₀ p₁ q τ t :=
  Set.subset_union_right

/-- **Strict incomparability (direction 1)**: there exist pivots `p₀, p₁`, query `(q, t)`,
parameter `τ = 1`, and point `s` in `EuclideanSpace ℝ (Fin 2)` such that `s` is excluded by
Hilbert exclusion but NOT by Ptolemaic exclusion (`main.tex` L537, L579, L589). -/
theorem exists_hilbert_excluded_not_ptolemaic :
    ∃ (p₀ p₁ q s : EuclideanSpace ℝ (Fin 2)) (τ t : ℝ),
      p₀ ≠ p₁ ∧ 1 / 2 < τ ∧ 0 < t ∧
      s ∈ hilbertExcluded Set.univ p₀ p₁ q t ∧
      s ∉ ptolemaicExcluded Set.univ p₀ p₁ q τ t := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 5, 0]
  let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 0]
  refine ⟨p₀, p₁, q, s, 1, 1 / 5, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · intro h; have := dist_xaxis_fin2 0 1
    rw [show p₀ = WithLp.toLp 2 ![0, 0] from rfl, show p₁ = WithLp.toLp 2 ![1, 0] from rfl] at h
    rw [h, dist_self] at this; norm_num at this
  · refine ⟨Set.mem_univ _, Or.inl ⟨⟨Set.mem_univ _, ?_⟩, ?_⟩⟩
    · simp only [s, p₀, p₁, dist_xaxis_fin2]; norm_num
    · unfold hilbertExclude1; simp only [q, p₀, p₁, dist_xaxis_fin2]; norm_num
  · rintro ⟨_, ⟨⟨_, _, h1⟩, _⟩ | ⟨⟨_, _, h2⟩, _⟩ | ⟨_, h3⟩⟩
    · simp only [s, p₀, p₁, dist_xaxis_fin2] at h1; norm_num at h1
    · simp only [s, p₀, p₁, dist_xaxis_fin2] at h2; norm_num at h2
    · unfold ptolemaicExclude3 at h3
      simp only [q, p₀, p₁, dist_xaxis_fin2] at h3; norm_num at h3

/-- **Strict incomparability (direction 2 — pure Ptolemaic hyperbolic branch)**:
there exist pivots `p₀, p₁`, query `(q, t)`, parameter `τ = 1`, and point `s` in
`EuclideanSpace ℝ (Fin 2)` such that `s` is excluded by the pure Ptolemaic hyperbolic condition
`t / τ < d(q, p₁) - d(q, p₀)` (with neither the ball-exclusion branch nor Hilbert exclusion
firing!) (`main.tex` L537, L579, L589). -/
theorem exists_ptolemaic_excluded_not_hilbert :
    ∃ (p₀ p₁ q s : EuclideanSpace ℝ (Fin 2)) (τ t : ℝ),
      p₀ ≠ p₁ ∧ 1 / 2 < τ ∧ 0 < t ∧
      t / τ < dist q p₁ - dist q p₀ ∧
      ¬ (dist q p₀ < τ * dist p₀ p₁ - t) ∧
      s ∈ ptolemaicExcluded Set.univ p₀ p₁ q τ t ∧
      s ∉ hilbertExcluded Set.univ p₀ p₁ q t := by
  -- Exact integer Heron triangle `(A, B, K) = (10, 17, 21)` via `q = (6, 8)`, `p₀ = (0, 0)`,
  -- `p₁ = (21, 0)`, with `τ = 7 / 10` and `t = 24 / 5`: pure Ptolemaic fires (`7 > 48 / 7`),
  -- while both ball exclusion (`10 ≥ 99 / 10`) and Hilbert exclusion (`9 ≤ 48 / 5`) fail.
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![21, 0]
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![6, 8]
  let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![21, 0]
  have hK : dist p₀ p₁ = 21 := by
    have hsq : dist p₀ p₁ ^ 2 = 21 ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
      simp only [p₀, p₁, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
  have hA : dist q p₀ = 10 := by
    have hsq : dist q p₀ ^ 2 = 10 ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
      simp only [q, p₀, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
  have hB : dist q p₁ = 17 := by
    have hsq : dist q p₁ ^ 2 = 17 ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
      simp only [q, p₁, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
  refine ⟨p₀, p₁, q, s, 7 / 10, 24 / 5, ?_, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro h; rw [h, dist_self] at hK; norm_num at hK
  · rw [hA, hB]; norm_num
  · rw [hA, hK]; norm_num
  · refine ⟨Set.mem_univ _, Or.inl ⟨⟨Set.mem_univ _, ?_, ?_⟩, Or.inl ?_⟩⟩
    · change dist p₁ p₁ ≤ dist p₁ p₀; rw [dist_self, dist_comm, hK]; norm_num
    · change (7 / 10 : ℝ) * dist p₀ p₁ ≤ dist p₁ p₀; rw [dist_comm p₁ p₀, hK]; norm_num
    · rw [hA, hB]; norm_num
  · rintro ⟨_, ⟨_, he1⟩ | ⟨⟨_, hlt⟩, _⟩⟩
    · unfold hilbertExclude1 at he1; rw [hA, hB, hK] at he1; norm_num at he1
    · change dist p₁ p₀ < dist p₁ p₁ at hlt; rw [dist_self, dist_comm, hK] at hlt; norm_num at hlt

/-- **Strict dominance of the hybrid Hilbert + Ptolemaic mechanism on a single query**
(`main.tex` Section 4.1 & 4.3, L537, L579, L589):
there exist pivots `p₀, p₁`, a two-point dataset `S = {s_H, s_P}`, a single query `(q, t)`,
and parameter `τ = 1` in `EuclideanSpace ℝ (Fin 2)` such that `hybridExcluded` strictly contains
both `hilbertExcluded` and `ptolemaicExcluded`. -/
theorem exists_hybrid_strictly_larger :
    ∃ (p₀ p₁ q : EuclideanSpace ℝ (Fin 2)) (S : Set (EuclideanSpace ℝ (Fin 2))) (τ t : ℝ),
      p₀ ≠ p₁ ∧ 1 / 2 < τ ∧ 0 < t ∧
      hilbertExcluded S p₀ p₁ q t ⊂ hybridExcluded S p₀ p₁ q τ t ∧
      ptolemaicExcluded S p₀ p₁ q τ t ⊂ hybridExcluded S p₀ p₁ q τ t := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 12 / 5]
  let sH : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let sP : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {sH, sP}
  have hK : dist p₀ p₁ = 1 := by simpa [p₀, p₁] using dist_xaxis_fin2 0 1
  have hA : dist q p₀ = 12 / 5 := by
    have hsq : dist q p₀ ^ 2 = (12 / 5 : ℝ) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
      simp only [q, p₀, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
  have hB : dist q p₁ = 13 / 5 := by
    have hsq : dist q p₁ ^ 2 = (13 / 5 : ℝ) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
      simp only [q, p₁, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
  have hsH0 : dist sH p₀ = 2 := by
    have := dist_xaxis_fin2 2 0; norm_num at this; exact this
  have hsH1 : dist sH p₁ = 1 := by
    have := dist_xaxis_fin2 2 1; norm_num at this; exact this
  have hsP0 : dist sP p₀ = 1 / 4 := by
    have := dist_xaxis_fin2 (1 / 4) 0; norm_num at this; exact this
  have hsP1 : dist sP p₁ = 3 / 4 := by
    have := dist_xaxis_fin2 (1 / 4) 1; norm_num at this; exact this
  have hsH_in_hilb : sH ∈ hilbertExcluded S p₀ p₁ q (2 / 5) := by
    refine ⟨by simp [S], Or.inl ⟨⟨by simp [S], ?_⟩, ?_⟩⟩
    · rw [hsH0, hsH1]; norm_num
    · unfold hilbertExclude1; rw [hA, hB, hK]; norm_num
  have hsP_in_ptol : sP ∈ ptolemaicExcluded S p₀ p₁ q 1 (2 / 5) := by
    refine ⟨by simp [S], Or.inr (Or.inr ⟨⟨by simp [S], ?_, ?_⟩, Or.inl ?_⟩)⟩
    · rw [hsP0, hK]; norm_num
    · rw [hsP1, hK]; norm_num
    · rw [hA, hK]; norm_num
  have hsP_not_hilb : sP ∉ hilbertExcluded S p₀ p₁ q (2 / 5) := by
    rintro ⟨_, ⟨⟨_, hle⟩, _⟩ | ⟨_, he2⟩⟩
    · rw [hsP0, hsP1] at hle; norm_num at hle
    · unfold hilbertExclude2 at he2; rw [hA, hB, hK] at he2; norm_num at he2
  have hsH_not_ptol : sH ∉ ptolemaicExcluded S p₀ p₁ q 1 (2 / 5) := by
    rintro ⟨_, ⟨_, he1⟩ | ⟨⟨_, hlt, _⟩, _⟩ | ⟨⟨_, hlt, _⟩, _⟩⟩
    · unfold ptolemaicExclude1 at he1; rw [hA, hB, hK] at he1; norm_num at he1
    · rw [hsH0, hsH1] at hlt; norm_num at hlt
    · rw [hsH0, hK] at hlt; norm_num at hlt
  refine ⟨p₀, p₁, q, S, 1, 2 / 5, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · intro h; rw [h, dist_self] at hK; norm_num at hK
  · refine ⟨hilbertExcluded_subset_hybridExcluded _ _ _ _ _ _, fun hsub ↦ hsP_not_hilb ?_⟩
    exact hsub (ptolemaicExcluded_subset_hybridExcluded _ _ _ _ _ _ hsP_in_ptol)
  · refine ⟨ptolemaicExcluded_subset_hybridExcluded _ _ _ _ _ _, fun hsub ↦ hsH_not_ptol ?_⟩
    exact hsub (hilbertExcluded_subset_hybridExcluded _ _ _ _ _ _ hsH_in_hilb)

/-- Multi-pivot hybrid exclusion union over all distinct unordered pivot pairs `i < j` from a
family `p : Fin m → U` (`main.tex` Section 4.2–4.3, L542, L581). -/
def multiPivotHybridExcluded {m : ℕ} (S : Set U) (p : Fin m → U) (q : U) (τ t : ℝ) : Set U :=
  ⋃ (i : Fin m) (j : Fin m) (_ : i < j), hybridExcluded S (p i) (p j) q τ t

/-- **Soundness of multi-pivot hybrid exclusion** (`main.tex` L542, L581):
in any supermetric space, if pivot pairs have positive separation (`i < j → 0 < dist (p i) (p j)`)
and `0 < τ`, every element excluded by any pivot pair satisfies `t < dist q s`. -/
theorem multiPivotHybridExcluded_sound (hU : IsSupermetric U) {m : ℕ} (S : Set U)
    {p : Fin m → U} (hp : ∀ i j : Fin m, i < j → 0 < dist (p i) (p j))
    (q : U) {τ t : ℝ} (hτ : 0 < τ) :
    IsSoundExclusion (multiPivotHybridExcluded S p q τ t) q t := by
  intro s hs
  simp only [multiPivotHybridExcluded, Set.mem_iUnion] at hs
  rcases hs with ⟨i, j, hij, hmem⟩
  exact hybridExcluded_sound hU S (hp i j hij) q hτ s hmem

/-- The finite set of unordered distinct pivot pairs `{(i, j) : Fin m × Fin m | i < j}`
(`main.tex` L542, L581). -/
def pivotPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun e : Fin m × Fin m ↦ e.1 < e.2)

/-- Exact cardinality of `pivotPairs m` equals `Nat.choose m 2` (`main.tex` L542, L581). -/
theorem card_pivotPairs_eq_choose (m : ℕ) : (pivotPairs m).card = m.choose 2 := by
  unfold pivotPairs
  induction m with
  | zero => simp
  | succ n ih =>
    have hsplit :
        Finset.univ.filter (fun e : Fin (n + 1) × Fin (n + 1) ↦ e.1 < e.2) =
          (Finset.univ.filter (fun e : Fin (n + 1) × Fin (n + 1) ↦
              e.1 < e.2 ∧ e.2.1 < n)) ∪
          (Finset.univ.filter (fun e : Fin (n + 1) × Fin (n + 1) ↦
              e.1 < e.2 ∧ e.2.1 = n)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    have hdisj :
        Disjoint
          (Finset.univ.filter (fun e : Fin (n + 1) × Fin (n + 1) ↦ e.1 < e.2 ∧ e.2.1 < n))
          (Finset.univ.filter (fun e : Fin (n + 1) × Fin (n + 1) ↦ e.1 < e.2 ∧ e.2.1 = n)) := by
      rw [Finset.disjoint_filter]
      intro e _ h1 h2
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Nat.choose_succ_succ, Nat.choose_one_right]
    have h1 :
        (Finset.univ.filter (fun e : Fin (n + 1) × Fin (n + 1) ↦ e.1 < e.2 ∧ e.2.1 < n)).card =
          (Finset.univ.filter (fun e : Fin n × Fin n ↦ e.1 < e.2)).card := by
      refine Finset.card_bij
        (fun e he ↦
          let hlt : e.1.1 < n := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            exact lt_trans he.1 he.2
          let hlt2 : e.2.1 < n := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            exact he.2
          (⟨e.1.1, hlt⟩, ⟨e.2.1, hlt2⟩)) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact he.1
      · intro e₁ _ e₂ _ heq
        have hfst : e₁.1.1 = e₂.1.1 := congrArg (fun p : Fin n × Fin n ↦ p.1.1) heq
        have hsnd : e₁.2.1 = e₂.2.1 := congrArg (fun p : Fin n × Fin n ↦ p.2.1) heq
        exact Prod.ext (Fin.ext hfst) (Fin.ext hsnd)
      · intro ⟨i, j⟩ hij
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
        refine ⟨(i.castSucc, j.castSucc), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
        exact ⟨hij, j.2⟩
    have h2 :
        (Finset.univ.filter (fun e : Fin (n + 1) × Fin (n + 1) ↦ e.1 < e.2 ∧ e.2.1 = n)).card =
          (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij
        (fun e he ↦
          let hlt : e.1.1 < n := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            exact lt_of_lt_of_eq he.1 he.2
          (⟨e.1.1, hlt⟩ : Fin n)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro e₁ he₁ e₂ he₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        have hfst : e₁.1.1 = e₂.1.1 := congrArg (Fin.val : Fin n → ℕ) heq
        exact Prod.ext (Fin.ext hfst) (Fin.ext (by omega))
      · intro i _
        refine ⟨(i.castSucc, Fin.last n), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Fin.castSucc_lt_last i, rfl⟩
    rw [h1, ih, h2, Finset.card_univ, Fintype.card_fin, add_comm]

/-- Concrete pivot-pair counts reported in `main.tex` L542 and L581:
`(pivotPairs 10).card = 45`, `(pivotPairs 20).card = 190`, and `(pivotPairs 50).card = 1225`. -/
theorem pivotPair_counts_paper :
    (pivotPairs 10).card = 45 ∧ (pivotPairs 20).card = 190 ∧ (pivotPairs 50).card = 1225 := by
  simp only [card_pivotPairs_eq_choose]
  decide

/-- **Non-vacuity on a non-supermetric Ptolemaic space (`Tripod4`)**:
the Ptolemaic partitioning mechanism validly excludes elements of the four-point star `Tripod4`
even though `Tripod4` is not supermetric (so four-point / Hilbert exclusion does not apply). -/
theorem ptolemaicExcluded_tripod4_witness :
    ¬ IsSupermetric Tripod4 ∧
      Tripod4.a ∈ ptolemaicExcluded (Set.univ : Set Tripod4) Tripod4.center Tripod4.a
        Tripod4.b (1 : ℝ) (1 / 2) ∧
      (1 / 2 : ℝ) < dist Tripod4.b Tripod4.a := by
  refine ⟨not_isSupermetric_tripod4, ?_, ?_⟩
  · refine ⟨Set.mem_univ _, Or.inl ⟨⟨Set.mem_univ _, ?_, ?_⟩, Or.inl ?_⟩⟩
    · simp only [dist_tripod4_eq_ite]; norm_num
    · simp only [dist_tripod4_eq_ite]; norm_num
    · simp only [dist_tripod4_eq_ite]; norm_num
  · simp only [dist_tripod4_eq_ite]; norm_num

end ComparisonsAndHybrid

end Papers.arxiv_2208_09324
