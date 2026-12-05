module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Mordechai Etkind, Nir Lev, "Functions
   tiling simultaneously with two arithmetic progressions", arXiv:2211.16058,
   https://arxiv.org/abs/2211.16058, DOI: https://doi.org/10.1112/plms.12570. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16058.EulerCharacteristic

/-!
# Graph Limit, Total Jump Set, and Jump Representatives

Graph-limit analysis (`lemLim`), total jump set decomposition and measure lower bound
(`lemJMlower`), and finite-tree unique jump-representative exhaustion (`JRep`) for Etkind & Lev,
*Functions tiling simultaneously with two arithmetic progressions*, Section 7 (Subsection 7.7).

## Main declarations

- Graph limit & Euler characteristic limit: `Papers.arxiv_2211_16058.graphLimitSet`,
  `Papers.arxiv_2211_16058.graphLimit`,
  `Papers.arxiv_2211_16058.inducedLeftVerts_graphLimitSet_eq_iInter`,
  `Papers.arxiv_2211_16058.inducedRightVerts_graphLimitSet_eq_iInter`,
  `Papers.arxiv_2211_16058.tendsto_eulerChar_atTop`, `Papers.arxiv_2211_16058.lemLim`.
- Total jump set & lower jump-measure bound: `Papers.arxiv_2211_16058.totalJumpLeft`,
  `Papers.arxiv_2211_16058.totalJumpRight`, `Papers.arxiv_2211_16058.totalJumpSet`,
  `Papers.arxiv_2211_16058.pairwise_disjoint_jumpVertsLeft`,
  `Papers.arxiv_2211_16058.pairwise_disjoint_jumpVertsRight`,
  `Papers.arxiv_2211_16058.pairwise_disjoint_jumpSet`,
  `Papers.arxiv_2211_16058.volume_totalJumpLeft_eq_tsum`,
  `Papers.arxiv_2211_16058.volume_totalJumpRight_eq_tsum`, `Papers.arxiv_2211_16058.lemJMlower`,
  `Papers.arxiv_2211_16058.lemJMlower_ennreal`.
- Active vertices & unique jump representatives: `Papers.arxiv_2211_16058.activeVerts`,
  `Papers.arxiv_2211_16058.activeVerts_iterRemoveLeaves_antitone`,
  `Papers.arxiv_2211_16058.activeVerts_iterRemoveLeaves_succ`,
  `Papers.arxiv_2211_16058.mem_supp_subset_activeVerts`, `Papers.arxiv_2211_16058.JRep`.

## Source correspondence

- : `Papers.arxiv_2211_16058.graphLimitSet`,
  `Papers.arxiv_2211_16058.graphLimit`,
  `Papers.arxiv_2211_16058.tendsto_eulerChar_atTop`, `Papers.arxiv_2211_16058.lemLim`
- : `Papers.arxiv_2211_16058.totalJumpLeft`,
  `Papers.arxiv_2211_16058.totalJumpRight`, `Papers.arxiv_2211_16058.totalJumpSet`
- : `Papers.arxiv_2211_16058.lemJMlower`,
  `Papers.arxiv_2211_16058.lemJMlower_ennreal`
- : `Papers.arxiv_2211_16058.JRep`

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2211_16058

section GraphLimit

/-- The graph-limit real set `Ω^(ω) = ⋂ n, Ω^(n)` from iterative leaf removal. -/
def graphLimitSet (α β : ℝ) (Ω : Set ℝ) : Set ℝ :=
  ⋂ n : ℕ, iterRemoveLeaves α β Ω n

theorem graphLimitSet_def (α β : ℝ) (Ω : Set ℝ) :
    graphLimitSet α β Ω = ⋂ n : ℕ, iterRemoveLeaves α β Ω n := rfl

@[simp, grind =]
theorem mem_graphLimitSet_iff {α β : ℝ} {Ω : Set ℝ} {x : ℝ} :
    x ∈ graphLimitSet α β Ω ↔ ∀ n : ℕ, x ∈ iterRemoveLeaves α β Ω n :=
  Set.mem_iInter

/-- Inclusion of `graphLimitSet α β Ω` in each iterate `iterRemoveLeaves α β Ω n`. -/
theorem graphLimitSet_subset (α β : ℝ) (Ω : Set ℝ) (n : ℕ) :
    graphLimitSet α β Ω ⊆ iterRemoveLeaves α β Ω n := Set.iInter_subset _ n

/-- Inclusion of `graphLimitSet α β Ω` in the base set `Ω`. -/
theorem graphLimitSet_subset_base (α β : ℝ) (Ω : Set ℝ) :
    graphLimitSet α β Ω ⊆ Ω := by simpa using graphLimitSet_subset α β Ω 0

/-- Measurability of `graphLimitSet α β Ω` when `0 < α`, `0 < β`, and `Ω` is measurable. -/
theorem measurableSet_graphLimitSet {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {Ω : Set ℝ} (hΩ : MeasurableSet Ω) : MeasurableSet (graphLimitSet α β Ω) :=
  MeasurableSet.iInter fun n ↦ measurableSet_iterRemoveLeaves hα hβ hΩ n

/-- Preservation of `FiniteDegrees` from `Ω` to `graphLimitSet α β Ω`. -/
theorem FiniteDegrees.graphLimitSet {α β : ℝ} {Ω : Set ℝ} (h : FiniteDegrees α β Ω) :
    FiniteDegrees α β (graphLimitSet α β Ω) :=
  h.subset (graphLimitSet_subset_base α β Ω)

/-- The limit bipartite simple graph `inducedGraph α β (graphLimitSet α β Ω)` obtained by
intersecting all iterative leaf-removal stages `iterRemoveLeaves α β Ω n`. -/
def graphLimit (α β : ℝ) (Ω : Set ℝ) : SimpleGraph (AddCircle α ⊕ AddCircle β) :=
  inducedGraph α β (graphLimitSet α β Ω)

theorem graphLimit_def (α β : ℝ) (Ω : Set ℝ) :
    graphLimit α β Ω = inducedGraph α β (graphLimitSet α β Ω) := rfl

@[simp, grind =]
theorem graphLimit_adj_inl_inr (α β : ℝ) (Ω : Set ℝ) (a : AddCircle α) (b : AddCircle β) :
    (graphLimit α β Ω).Adj (.inl a) (.inr b) ↔
      ∃ x ∈ graphLimitSet α β Ω, (x : AddCircle α) = a ∧ (x : AddCircle β) = b :=
  inducedGraph_adj_inl_inr α β (graphLimitSet α β Ω) a b

@[simp, grind =]
theorem graphLimit_adj_inr_inl (α β : ℝ) (Ω : Set ℝ) (b : AddCircle β) (a : AddCircle α) :
    (graphLimit α β Ω).Adj (.inr b) (.inl a) ↔
      ∃ x ∈ graphLimitSet α β Ω, (x : AddCircle α) = a ∧ (x : AddCircle β) = b :=
  inducedGraph_adj_inr_inl α β (graphLimitSet α β Ω) b a

@[simp, grind =]
theorem graphLimit_adj_inl_inl (α β : ℝ) (Ω : Set ℝ) (a a' : AddCircle α) :
    (graphLimit α β Ω).Adj (.inl a) (.inl a') ↔ False :=
  inducedGraph_adj_inl_inl α β (graphLimitSet α β Ω) a a'

@[simp, grind =]
theorem graphLimit_adj_inr_inr (α β : ℝ) (Ω : Set ℝ) (b b' : AddCircle β) :
    (graphLimit α β Ω).Adj (.inr b) (.inr b') ↔ False :=
  inducedGraph_adj_inr_inr α β (graphLimitSet α β Ω) b b'

private lemma nonempty_iInter_of_antitone_finite {ι : Type*} {F : ℕ → Set ι}
    (hfin : (F 0).Finite) (hant : Antitone F) (hne : ∀ n, (F n).Nonempty) :
    (⋂ n, F n).Nonempty := by
  classical
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hnot : ∀ x ∈ hfin.toFinset, ∃ n, x ∉ F n := fun x _ ↦ by
    by_contra hall; push Not at hall
    have hx : x ∈ ⋂ n, F n := Set.mem_iInter.mpr hall
    rw [hemp] at hx; exact hx
  choose nfun hnfun using hnot
  let N : ℕ := hfin.toFinset.sup fun x ↦ if hx : x ∈ hfin.toFinset then nfun x hx else 0
  obtain ⟨y, hyN⟩ := hne N
  have hy0 : y ∈ hfin.toFinset := hfin.mem_toFinset.mpr (hant (Nat.zero_le N) hyN)
  have hle : nfun y hy0 ≤ N := by
    simpa only [N, hy0, ↓reduceDIte] using
      Finset.le_sup (f := fun x ↦ if hx : x ∈ hfin.toFinset then nfun x hx else 0) hy0
  exact hnfun y hy0 (hant hle hyN)

private lemma inducedVerts_graphLimitSet_eq_iInter_aux {γ α β : ℝ} {Ω : Set ℝ}
    (hfin : ∀ v : AddCircle γ, {x ∈ Ω | (x : AddCircle γ) = v}.Finite) :
    inducedLeftVerts γ (graphLimitSet α β Ω) =
      ⋂ n : ℕ, inducedLeftVerts γ (iterRemoveLeaves α β Ω n) := by
  ext v
  simp only [mem_inducedLeftVerts_iff, mem_iInter, mem_graphLimitSet_iff]
  refine ⟨fun ⟨x, hx, hxv⟩ n ↦ ⟨x, hx n, hxv⟩, fun hall ↦ ?_⟩
  let F : ℕ → Set ℝ := fun n ↦ {x ∈ iterRemoveLeaves α β Ω n | (x : AddCircle γ) = v}
  have hne : ∀ n, (F n).Nonempty := fun n ↦ let ⟨x, hx, hxv⟩ := hall n; ⟨x, ⟨hx, hxv⟩⟩
  obtain ⟨x, hx⟩ := nonempty_iInter_of_antitone_finite (F := F) (hfin v)
    (fun _ _ hmn _ hx ↦ ⟨iterRemoveLeaves_antitone α β Ω hmn hx.1, hx.2⟩) hne
  rw [Set.mem_iInter] at hx
  exact ⟨x, fun n ↦ (hx n).1, (hx 0).2⟩

/-- Under finite degrees, the left vertex set of `graphLimit` equals `⋂ n, A^(n)`. -/
theorem inducedLeftVerts_graphLimitSet_eq_iInter {α β : ℝ} {Ω : Set ℝ}
    (hfin : FiniteDegrees α β Ω) :
    inducedLeftVerts α (graphLimitSet α β Ω) =
      ⋂ n : ℕ, inducedLeftVerts α (iterRemoveLeaves α β Ω n) :=
  inducedVerts_graphLimitSet_eq_iInter_aux hfin.1

/-- Under finite degrees, the right vertex set of `graphLimit` equals `⋂ n, B^(n)`. -/
theorem inducedRightVerts_graphLimitSet_eq_iInter {α β : ℝ} {Ω : Set ℝ}
    (hfin : FiniteDegrees α β Ω) :
    inducedRightVerts β (graphLimitSet α β Ω) =
      ⋂ n : ℕ, inducedRightVerts β (iterRemoveLeaves α β Ω n) := by
  simpa only [inducedRightVerts_def, ← inducedLeftVerts_def] using
    inducedVerts_graphLimitSet_eq_iInter_aux (α := α) (β := β) hfin.2

private lemma tendsto_volume_toReal_iInter {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {S : ℕ → Set E} (hm : ∀ n, MeasurableSet (S n)) (hant : Antitone S) (h0 : μ (S 0) ≠ ⊤) :
    Tendsto (fun n ↦ (μ (S n)).toReal) atTop (𝓝 (μ (⋂ n, S n)).toReal) := by
  have ht := tendsto_measure_iInter_atTop (fun n ↦ (hm n).nullMeasurableSet) hant ⟨0, h0⟩
  have hfin : μ (⋂ n, S n) ≠ ⊤ := ne_top_of_le_ne_top h0 (measure_mono (Set.iInter_subset S 0))
  exact (ENNReal.continuousAt_toReal hfin).tendsto.comp ht

/-- If `0 < α`, `0 < β`, and `Ω ⊆ ℝ` is Borel measurable with finite measure and
`FiniteDegrees α β Ω`, then `eulerChar α β (iterRemoveLeaves α β Ω n)` converges as `n → ∞` to
`eulerChar α β (graphLimitSet α β Ω)`. -/
theorem tendsto_eulerChar_atTop {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤) (hfin : FiniteDegrees α β Ω) :
    Tendsto (fun n ↦ eulerChar α β (iterRemoveLeaves α β Ω n)) atTop
      (𝓝 (eulerChar α β (graphLimitSet α β Ω))) := by
  have hα : 0 < α := Fact.out; have hβ : 0 < β := Fact.out
  have hmΩ := measurableSet_iterRemoveLeaves hα hβ hΩ
  have htL : Tendsto (fun n ↦ (volume (inducedLeftVerts α (iterRemoveLeaves α β Ω n))).toReal)
      atTop (𝓝 (volume (inducedLeftVerts α (graphLimitSet α β Ω))).toReal) := by
    rw [inducedLeftVerts_graphLimitSet_eq_iInter hfin]
    exact tendsto_volume_toReal_iInter (fun n ↦ measurableSet_inducedLeftVerts hα (hmΩ n))
      (fun _ _ h ↦ inducedLeftVerts_mono (iterRemoveLeaves_antitone α β Ω h))
      (circle_subset_measure_ne_top _)
  have htR : Tendsto (fun n ↦ (volume (inducedRightVerts β (iterRemoveLeaves α β Ω n))).toReal)
      atTop (𝓝 (volume (inducedRightVerts β (graphLimitSet α β Ω))).toReal) := by
    rw [inducedRightVerts_graphLimitSet_eq_iInter hfin]
    exact tendsto_volume_toReal_iInter (fun n ↦ measurableSet_inducedRightVerts hβ (hmΩ n))
      (fun _ _ h ↦ inducedRightVerts_mono (iterRemoveLeaves_antitone α β Ω h))
      (circle_subset_measure_ne_top _)
  have htΩ : Tendsto (fun n ↦ (volume (iterRemoveLeaves α β Ω n)).toReal) atTop
      (𝓝 (volume (graphLimitSet α β Ω)).toReal) := by
    rw [graphLimitSet_def]
    exact tendsto_volume_toReal_iInter hmΩ (iterRemoveLeaves_antitone α β Ω) hΩ_fin
  simpa only [eulerChar_def] using (htL.add htR).sub htΩ

private lemma exists_step_fiber_eq_singleton {γ α β : ℝ} {Ω : Set ℝ}
    (hfin : ∀ v : AddCircle γ, {x ∈ Ω | (x : AddCircle γ) = v}.Finite)
    {v : AddCircle γ} (hv : v ∈ inducedLeftLeaves γ (graphLimitSet α β Ω)) :
    ∃ (x₀ : ℝ) (M : ℕ), x₀ ∈ graphLimitSet α β Ω ∧ (x₀ : AddCircle γ) = v ∧
      ∀ N ≥ M, {x ∈ iterRemoveLeaves α β Ω N | (x : AddCircle γ) = v} = {x₀} := by
  classical
  obtain ⟨x₀, hx₀⟩ := Set.ncard_eq_one.mp hv.2
  have hx₀_mem : x₀ ∈ {x ∈ graphLimitSet α β Ω | (x : AddCircle γ) = v} := hx₀ ▸ rfl
  let s : Finset ℝ := (hfin v).toFinset.erase x₀
  have hnot : ∀ x ∈ s, ∃ n, x ∉ iterRemoveLeaves α β Ω n := fun x hx ↦ by
    have hx' := Finset.mem_erase.mp hx
    by_contra hall; push Not at hall
    have hmem : x ∈ {y ∈ graphLimitSet α β Ω | (y : AddCircle γ) = v} :=
      ⟨mem_graphLimitSet_iff.mpr hall, ((hfin v).mem_toFinset.mp hx'.2).2⟩
    rw [hx₀, Set.mem_singleton_iff] at hmem; exact hx'.1 hmem
  choose nfun hnfun using hnot
  let M : ℕ := s.sup fun x ↦ if hx : x ∈ s then nfun x hx else 0
  refine ⟨x₀, M, hx₀_mem.1, hx₀_mem.2, fun N hMN ↦ ?_⟩
  ext x; simp only [mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨hxN, hxv⟩ ↦ ?_, fun h ↦ h ▸ ⟨graphLimitSet_subset α β Ω N hx₀_mem.1, hx₀_mem.2⟩⟩
  by_contra hne
  have hxs : x ∈ s := Finset.mem_erase.mpr
    ⟨hne, (hfin v).mem_toFinset.mpr ⟨iterRemoveLeaves_subset α β Ω N hxN, hxv⟩⟩
  have hle : nfun x hxs ≤ M := by
    simpa [hxs] using Finset.le_sup (f := fun y ↦ if hy : y ∈ s then nfun y hy else 0) hxs
  exact hnfun x hxs (iterRemoveLeaves_antitone α β Ω (hle.trans hMN) hxN)

/-- Euler characteristics limit: if `0 < α`, `0 < β`, and `Ω ⊆ ℝ` is Borel measurable with finite
measure and `FiniteDegrees α β Ω`, then `eulerChar α β (graphLimitSet α β Ω) ≤ 0`, and any limit
`l` of `eulerChar α β (iterRemoveLeaves α β Ω n)` satisfies `l ≤ 0`. -/
theorem lemLim {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤) (hfin : FiniteDegrees α β Ω) :
    eulerChar α β (graphLimitSet α β Ω) ≤ 0 ∧
      ∀ l : ℝ, Tendsto (fun n ↦ eulerChar α β (iterRemoveLeaves α β Ω n)) atTop (𝓝 l) → l ≤ 0 := by
  have hα : 0 < α := Fact.out; have hβ : 0 < β := Fact.out
  have hω_le : eulerChar α β (graphLimitSet α β Ω) ≤ 0 := by
    by_contra hpos; push Not at hpos
    have hle := lemLeavsExist (measurableSet_graphLimitSet hα hβ hΩ)
      (ne_top_of_le_ne_top hΩ_fin (measure_mono (graphLimitSet_subset_base α β Ω)))
      hfin.graphLimitSet
    by_cases hL : 0 < (volume (inducedLeftLeaves α (graphLimitSet α β Ω))).toReal
    · have hne : (inducedLeftLeaves α (graphLimitSet α β Ω)).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun h0 ↦ by
          rw [h0, measure_empty, ENNReal.toReal_zero] at hL; exact lt_irrefl 0 hL
      obtain ⟨a, ha⟩ := hne
      obtain ⟨x₀, M, hx₀_lim, hx₀_a, hfib⟩ := exists_step_fiber_eq_singleton hfin.1 ha
      have hx₀_N1 := graphLimitSet_subset α β Ω (2 * M + 1) hx₀_lim
      rw [iterRemoveLeaves_succ_even (even_two_mul M), mem_removeLeftLeaves_iff] at hx₀_N1
      exact hx₀_N1.2 (hx₀_a.symm ▸ ⟨⟨x₀, graphLimitSet_subset α β Ω (2 * M) hx₀_lim, hx₀_a⟩,
        by rw [inducedLeftDeg_apply, hfib (2 * M) (by omega), Set.ncard_singleton]⟩)
    · have hR : 0 < (volume (inducedRightLeaves β (graphLimitSet α β Ω))).toReal := by linarith
      have hne : (inducedRightLeaves β (graphLimitSet α β Ω)).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun h0 ↦ by
          rw [h0, measure_empty, ENNReal.toReal_zero] at hR; exact lt_irrefl 0 hR
      obtain ⟨b, hb⟩ := hne
      obtain ⟨x₀, M, hx₀_lim, hx₀_b, hfib⟩ := exists_step_fiber_eq_singleton hfin.2 hb
      have hx₀_N1 := graphLimitSet_subset α β Ω (2 * M + 1 + 1) hx₀_lim
      rw [iterRemoveLeaves_succ_odd (⟨M, rfl⟩ : Odd (2 * M + 1)),
        mem_removeRightLeaves_iff] at hx₀_N1
      exact hx₀_N1.2 (hx₀_b.symm ▸ ⟨⟨x₀, graphLimitSet_subset α β Ω (2 * M + 1) hx₀_lim, hx₀_b⟩,
        by rw [inducedRightDeg_apply, hfib (2 * M + 1) (by omega), Set.ncard_singleton]⟩)
  exact ⟨hω_le, fun l hl ↦
    (tendsto_nhds_unique hl (tendsto_eulerChar_atTop hΩ hΩ_fin hfin)) ▸ hω_le⟩

end GraphLimit

section TotalJumpSet

/-- The `AddCircle α`-side total jump set `⋃ n, jumpVertsLeft α β Ω n` accumulated across all odd
leaf-removal stages. -/
def totalJumpLeft (α β : ℝ) (Ω : Set ℝ) : Set (AddCircle α) :=
  ⋃ n : ℕ, jumpVertsLeft α β Ω n

theorem totalJumpLeft_def (α β : ℝ) (Ω : Set ℝ) :
    totalJumpLeft α β Ω = ⋃ n : ℕ, jumpVertsLeft α β Ω n := rfl

@[simp, grind =]
theorem mem_totalJumpLeft_iff {α β : ℝ} {Ω : Set ℝ} {a : AddCircle α} :
    a ∈ totalJumpLeft α β Ω ↔ ∃ n : ℕ, a ∈ jumpVertsLeft α β Ω n := Set.mem_iUnion

/-- The `AddCircle β`-side total jump set `⋃ n, jumpVertsRight α β Ω n` accumulated across all even
leaf-removal stages. -/
def totalJumpRight (α β : ℝ) (Ω : Set ℝ) : Set (AddCircle β) :=
  ⋃ n : ℕ, jumpVertsRight α β Ω n

theorem totalJumpRight_def (α β : ℝ) (Ω : Set ℝ) :
    totalJumpRight α β Ω = ⋃ n : ℕ, jumpVertsRight α β Ω n := rfl

@[simp, grind =]
theorem mem_totalJumpRight_iff {α β : ℝ} {Ω : Set ℝ} {b : AddCircle β} :
    b ∈ totalJumpRight α β Ω ↔ ∃ n : ℕ, b ∈ jumpVertsRight α β Ω n := Set.mem_iUnion

/-- The unified total jump set `⋃ n, jumpSet α β Ω n` in `AddCircle α ⊕ AddCircle β`. -/
def totalJumpSet (α β : ℝ) (Ω : Set ℝ) : Set (AddCircle α ⊕ AddCircle β) :=
  ⋃ n : ℕ, jumpSet α β Ω n

theorem totalJumpSet_def (α β : ℝ) (Ω : Set ℝ) :
    totalJumpSet α β Ω = ⋃ n : ℕ, jumpSet α β Ω n := rfl

@[simp, grind =]
theorem mem_totalJumpSet_iff {α β : ℝ} {Ω : Set ℝ} {v : AddCircle α ⊕ AddCircle β} :
    v ∈ totalJumpSet α β Ω ↔ ∃ n : ℕ, v ∈ jumpSet α β Ω n := Set.mem_iUnion

/-- Decomposition of `totalJumpSet` into its left and right summand projections. -/
theorem totalJumpSet_eq_union (α β : ℝ) (Ω : Set ℝ) :
    totalJumpSet α β Ω = Sum.inl '' totalJumpLeft α β Ω ∪ Sum.inr '' totalJumpRight α β Ω := by
  ext (a | b) <;> simp [totalJumpSet_def, totalJumpLeft_def, totalJumpRight_def, jumpSet_def]

/-- Inclusion of `totalJumpLeft α β Ω` in `inducedLeftVerts α Ω`. -/
theorem totalJumpLeft_subset (α β : ℝ) (Ω : Set ℝ) :
    totalJumpLeft α β Ω ⊆ inducedLeftVerts α Ω := fun _ ha ↦ by
  rcases mem_totalJumpLeft_iff.mp ha with ⟨n, hn⟩
  by_cases he : Even n
  · rw [jumpVertsLeft_even he] at hn; exact False.elim hn
  · rw [jumpVertsLeft_odd (Nat.not_even_iff_odd.mp he)] at hn
    exact inducedLeftVerts_mono (iterRemoveLeaves_subset α β Ω n) (inducedLeftStars_subset _ _ _ hn)

/-- Inclusion of `totalJumpRight α β Ω` in `inducedRightVerts β Ω`. -/
theorem totalJumpRight_subset (α β : ℝ) (Ω : Set ℝ) :
    totalJumpRight α β Ω ⊆ inducedRightVerts β Ω := fun _ hb ↦ by
  rcases mem_totalJumpRight_iff.mp hb with ⟨n, hn⟩
  by_cases he : Even n
  · rw [jumpVertsRight_even he] at hn
    exact inducedRightVerts_mono (iterRemoveLeaves_subset α β Ω n)
      (inducedRightStars_subset _ _ _ hn)
  · rw [jumpVertsRight_odd (Nat.not_even_iff_odd.mp he)] at hn; exact False.elim hn

/-- Measurability of the step-`n` left jump set `jumpVertsLeft α β Ω n`. -/
theorem measurableSet_jumpVertsLeft {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {Ω : Set ℝ} (hΩ : MeasurableSet Ω) (n : ℕ) :
    MeasurableSet (jumpVertsLeft α β Ω n) := by
  by_cases hn : Even n
  · rw [jumpVertsLeft_even hn]; exact MeasurableSet.empty
  · rw [jumpVertsLeft_odd (Nat.not_even_iff_odd.mp hn)]
    exact measurableSet_inducedLeftStars hα hβ (measurableSet_iterRemoveLeaves hα hβ hΩ n)

/-- Measurability of the step-`n` right jump set `jumpVertsRight α β Ω n`. -/
theorem measurableSet_jumpVertsRight {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {Ω : Set ℝ} (hΩ : MeasurableSet Ω) (n : ℕ) :
    MeasurableSet (jumpVertsRight α β Ω n) := by
  by_cases hn : Even n
  · rw [jumpVertsRight_even hn]
    exact measurableSet_inducedRightStars hα hβ (measurableSet_iterRemoveLeaves hα hβ hΩ n)
  · rw [jumpVertsRight_odd (Nat.not_even_iff_odd.mp hn)]; exact MeasurableSet.empty

/-- If `0 < α`, `0 < β`, and `Ω ⊆ ℝ` is Borel measurable, then `totalJumpLeft α β Ω` is Borel
measurable. -/
theorem measurableSet_totalJumpLeft {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {Ω : Set ℝ} (hΩ : MeasurableSet Ω) : MeasurableSet (totalJumpLeft α β Ω) :=
  MeasurableSet.iUnion (measurableSet_jumpVertsLeft hα hβ hΩ)

/-- If `0 < α`, `0 < β`, and `Ω ⊆ ℝ` is Borel measurable, then `totalJumpRight α β Ω` is Borel
measurable. -/
theorem measurableSet_totalJumpRight {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {Ω : Set ℝ} (hΩ : MeasurableSet Ω) : MeasurableSet (totalJumpRight α β Ω) :=
  MeasurableSet.iUnion (measurableSet_jumpVertsRight hα hβ hΩ)

private lemma pairwise_disjoint_of_lt {γ : Type*} {f : ℕ → Set γ}
    (hlt : ∀ ⦃i j : ℕ⦄, i < j → Disjoint (f i) (f j)) : Pairwise fun i j ↦ Disjoint (f i) (f j) :=
  fun _ _ hij ↦ (lt_or_gt_of_ne hij).elim (fun h ↦ hlt h) fun h ↦ (hlt h).symm

/-- Pairwise disjointness of `jumpVertsLeft α β Ω n` across steps `n`. -/
theorem pairwise_disjoint_jumpVertsLeft (α β : ℝ) (Ω : Set ℝ) :
    Pairwise fun i j ↦ Disjoint (jumpVertsLeft α β Ω i) (jumpVertsLeft α β Ω j) :=
  pairwise_disjoint_of_lt fun i j hij ↦ by
    by_cases hi : Even i <;> by_cases hj : Even j
    · rw [jumpVertsLeft_even hi]; exact disjoint_bot_left
    · rw [jumpVertsLeft_even hi]; exact disjoint_bot_left
    · rw [jumpVertsLeft_even hj]; exact disjoint_bot_right
    · rw [jumpVertsLeft_odd (Nat.not_even_iff_odd.mp hi),
        jumpVertsLeft_odd (Nat.not_even_iff_odd.mp hj), Set.disjoint_left]
      intro a hai haj
      have ha := inducedLeftVerts_mono (iterRemoveLeaves_antitone α β Ω hij)
        (inducedLeftStars_subset _ _ _ haj)
      rw [iterRemoveLeaves_succ_odd (Nat.not_even_iff_odd.mp hi),
        inducedLeftVerts_removeRightLeaves] at ha
      exact ha.2 hai

/-- Pairwise disjointness of `jumpVertsRight α β Ω n` across steps `n`. -/
theorem pairwise_disjoint_jumpVertsRight (α β : ℝ) (Ω : Set ℝ) :
    Pairwise fun i j ↦ Disjoint (jumpVertsRight α β Ω i) (jumpVertsRight α β Ω j) :=
  pairwise_disjoint_of_lt fun i j hij ↦ by
    by_cases hi : Even i <;> by_cases hj : Even j
    · rw [jumpVertsRight_even hi, jumpVertsRight_even hj, Set.disjoint_left]
      intro b hbi hbj
      have hb := inducedRightVerts_mono (iterRemoveLeaves_antitone α β Ω hij)
        (inducedRightStars_subset _ _ _ hbj)
      rw [iterRemoveLeaves_succ_even hi, inducedRightVerts_removeLeftLeaves] at hb
      exact hb.2 hbi
    · rw [jumpVertsRight_odd (Nat.not_even_iff_odd.mp hj)]; exact disjoint_bot_right
    · rw [jumpVertsRight_odd (Nat.not_even_iff_odd.mp hi)]; exact disjoint_bot_left
    · rw [jumpVertsRight_odd (Nat.not_even_iff_odd.mp hi)]; exact disjoint_bot_left

/-- Pairwise disjointness of `jumpSet α β Ω n` across steps `n`. -/
theorem pairwise_disjoint_jumpSet (α β : ℝ) (Ω : Set ℝ) :
    Pairwise fun i j ↦ Disjoint (jumpSet α β Ω i) (jumpSet α β Ω j) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro (a | b) hi hj
  · rw [jumpSet_def] at hi hj
    rcases hi with ⟨a', ha'i, ha'⟩ | ⟨_, _, hb⟩
    · obtain rfl := Sum.inl.inj ha'
      rcases hj with ⟨a'', ha''j, ha''⟩ | ⟨_, _, hb⟩
      · obtain rfl := Sum.inl.inj ha''
        exact (pairwise_disjoint_jumpVertsLeft α β Ω hij).le_bot ⟨ha'i, ha''j⟩
      · exact Sum.inr_ne_inl hb
    · exact Sum.inr_ne_inl hb
  · rw [jumpSet_def] at hi hj
    rcases hi with ⟨_, _, ha⟩ | ⟨b', hb'i, hb'⟩
    · exact Sum.inl_ne_inr ha
    · obtain rfl := Sum.inr.inj hb'
      rcases hj with ⟨_, _, ha⟩ | ⟨b'', hb''j, hb''⟩
      · exact Sum.inl_ne_inr ha
      · obtain rfl := Sum.inr.inj hb''
        exact (pairwise_disjoint_jumpVertsRight α β Ω hij).le_bot ⟨hb'i, hb''j⟩

/-- Countable additivity of `volume` over `totalJumpLeft α β Ω = ⋃ n, jumpVertsLeft α β Ω n`. -/
theorem volume_totalJumpLeft_eq_tsum {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) :
    volume (totalJumpLeft α β Ω) = ∑' n : ℕ, volume (jumpVertsLeft α β Ω n) :=
  measure_iUnion (pairwise_disjoint_jumpVertsLeft α β Ω)
    (measurableSet_jumpVertsLeft Fact.out Fact.out hΩ)

/-- Countable additivity of `volume` over `totalJumpRight α β Ω = ⋃ n, jumpVertsRight α β Ω n`. -/
theorem volume_totalJumpRight_eq_tsum {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) :
    volume (totalJumpRight α β Ω) = ∑' n : ℕ, volume (jumpVertsRight α β Ω n) :=
  measure_iUnion (pairwise_disjoint_jumpVertsRight α β Ω)
    (measurableSet_jumpVertsRight Fact.out Fact.out hΩ)

/-- Lower bound on total jump measure: if `0 < α`, `0 < β`, and `Ω ⊆ ℝ` is Borel measurable with
finite measure and `FiniteDegrees α β Ω`, then `m(inducedLeftVerts α Ω) + m(inducedRightVerts β Ω)
- m(Ω) ≤ m(totalJumpLeft) + m(totalJumpRight)`. -/
theorem lemJMlower {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤) (hfin : FiniteDegrees α β Ω) :
    (volume (inducedLeftVerts α Ω)).toReal + (volume (inducedRightVerts β Ω)).toReal -
        (volume Ω).toReal ≤
      (volume (totalJumpLeft α β Ω)).toReal + (volume (totalJumpRight α β Ω)).toReal := by
  have hpartial : ∀ n : ℕ, eulerChar α β Ω - eulerChar α β (iterRemoveLeaves α β Ω n) ≤
      (volume (totalJumpLeft α β Ω)).toReal + (volume (totalJumpRight α β Ω)).toReal := fun n ↦ by
    have htele : eulerChar α β Ω - eulerChar α β (iterRemoveLeaves α β Ω n) =
        ∑ k ∈ Finset.range n,
          ((volume (jumpVertsLeft α β Ω k)).toReal + (volume (jumpVertsRight α β Ω k)).toReal) := by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih, ← eulerChar_sub_succ_eq hΩ hΩ_fin hfin m]; ring
    rw [htele, Finset.sum_add_distrib]
    have hsumL : (∑ k ∈ Finset.range n, (volume (jumpVertsLeft α β Ω k)).toReal) ≤
        (volume (totalJumpLeft α β Ω)).toReal := by
      rw [← ENNReal.toReal_sum fun _ _ ↦ circle_subset_measure_ne_top _]
      refine ENNReal.toReal_mono (circle_subset_measure_ne_top _) ?_
      rw [volume_totalJumpLeft_eq_tsum hΩ]; exact sum_le_tsum (Finset.range n)
    have hsumR : (∑ k ∈ Finset.range n, (volume (jumpVertsRight α β Ω k)).toReal) ≤
        (volume (totalJumpRight α β Ω)).toReal := by
      rw [← ENNReal.toReal_sum fun _ _ ↦ circle_subset_measure_ne_top _]
      refine ENNReal.toReal_mono (circle_subset_measure_ne_top _) ?_
      rw [volume_totalJumpRight_eq_tsum hΩ]; exact sum_le_tsum (Finset.range n)
    linarith
  have hlim_le : eulerChar α β Ω ≤
      (volume (totalJumpLeft α β Ω)).toReal + (volume (totalJumpRight α β Ω)).toReal := by
    have ht := (tendsto_const_nhds (x := eulerChar α β Ω)).sub
      (tendsto_eulerChar_atTop hΩ hΩ_fin hfin)
    have hle_lim : eulerChar α β Ω - eulerChar α β (graphLimitSet α β Ω) ≤
        (volume (totalJumpLeft α β Ω)).toReal + (volume (totalJumpRight α β Ω)).toReal :=
      le_of_tendsto ht (Eventually.of_forall hpartial)
    have hω := (lemLim hΩ hΩ_fin hfin).1
    linarith
  simpa only [eulerChar_def] using hlim_le

/-- Extended-nonnegative-real form of `lemJMlower` for measurable finite-measure `Ω ⊆ ℝ` with
`FiniteDegrees α β Ω`: `m(A) + m(B) ≤ m(Ω) + m(totalJumpLeft α β Ω) + m(totalJumpRight α β Ω)`. -/
theorem lemJMlower_ennreal {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤) (hfin : FiniteDegrees α β Ω) :
    volume (inducedLeftVerts α Ω) + volume (inducedRightVerts β Ω) ≤
      volume Ω + volume (totalJumpLeft α β Ω) + volume (totalJumpRight α β Ω) := by
  have hreal := lemJMlower hΩ hΩ_fin hfin
  have hle : (volume (inducedLeftVerts α Ω)).toReal + (volume (inducedRightVerts β Ω)).toReal ≤
      (volume Ω).toReal + (volume (totalJumpLeft α β Ω)).toReal +
        (volume (totalJumpRight α β Ω)).toReal := by linarith
  have hmL := circle_subset_measure_ne_top (inducedLeftVerts α Ω)
  have hmR := circle_subset_measure_ne_top (inducedRightVerts β Ω)
  have hjL := circle_subset_measure_ne_top (totalJumpLeft α β Ω)
  have hjR := circle_subset_measure_ne_top (totalJumpRight α β Ω)
  rw [← ENNReal.ofReal_toReal hmL, ← ENNReal.ofReal_toReal hmR, ← ENNReal.ofReal_toReal hΩ_fin,
    ← ENNReal.ofReal_toReal hjL, ← ENNReal.ofReal_toReal hjR,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hle

end TotalJumpSet

section JumpRepresentatives

/-- Active vertices in `AddCircle α ⊕ AddCircle β` supported by `Ω' ⊆ ℝ`. -/
def activeVerts (α β : ℝ) (Ω' : Set ℝ) : Set (AddCircle α ⊕ AddCircle β) :=
  Sum.inl '' inducedLeftVerts α Ω' ∪ Sum.inr '' inducedRightVerts β Ω'

theorem activeVerts_def (α β : ℝ) (Ω' : Set ℝ) :
    activeVerts α β Ω' = Sum.inl '' inducedLeftVerts α Ω' ∪ Sum.inr '' inducedRightVerts β Ω' :=
  rfl

theorem mem_activeVerts_iff {α β : ℝ} {Ω' : Set ℝ} {v : AddCircle α ⊕ AddCircle β} :
    v ∈ activeVerts α β Ω' ↔
      v ∈ Sum.inl '' inducedLeftVerts α Ω' ∪ Sum.inr '' inducedRightVerts β Ω' := Iff.rfl

@[simp, grind =]
theorem mem_activeVerts_inl_iff {α β : ℝ} {Ω' : Set ℝ} {a : AddCircle α} :
    Sum.inl a ∈ activeVerts α β Ω' ↔ a ∈ inducedLeftVerts α Ω' := by
  simp [activeVerts_def]

@[simp, grind =]
theorem mem_activeVerts_inr_iff {α β : ℝ} {Ω' : Set ℝ} {b : AddCircle β} :
    Sum.inr b ∈ activeVerts α β Ω' ↔ b ∈ inducedRightVerts β Ω' := by
  simp [activeVerts_def]

/-- Antitonicity of `activeVerts α β (iterRemoveLeaves α β Ω n)` in the step `n`. -/
theorem activeVerts_iterRemoveLeaves_antitone (α β : ℝ) (Ω : Set ℝ) :
    Antitone (fun n ↦ activeVerts α β (iterRemoveLeaves α β Ω n)) :=
  fun _ _ h ↦ Set.union_subset_union
    (Set.image_mono (inducedLeftVerts_mono (iterRemoveLeaves_antitone α β Ω h)))
    (Set.image_mono (inducedRightVerts_mono (iterRemoveLeaves_antitone α β Ω h)))

private lemma jumpSet_subset_activeVerts (α β : ℝ) (Ω : Set ℝ) (n : ℕ) :
    jumpSet α β Ω n ⊆ activeVerts α β (iterRemoveLeaves α β Ω n) := by
  by_cases hn : Even n
  · exact (jumpSet_even hn) ▸
      Set.subset_union_of_subset_right (Set.image_mono (inducedRightStars_subset _ _ _)) _
  · exact (jumpSet_odd (Nat.not_even_iff_odd.mp hn)) ▸
      Set.subset_union_of_subset_left (Set.image_mono (inducedLeftStars_subset _ _ _)) _

/-- One-step active-vertex update under iterative leaf removal: stepping from `n` to `n + 1`
removes both `removedLeaves α β Ω n` and `jumpSet α β Ω n`. -/
theorem activeVerts_iterRemoveLeaves_succ (α β : ℝ) (Ω : Set ℝ) (n : ℕ) :
    activeVerts α β (iterRemoveLeaves α β Ω (n + 1)) =
      activeVerts α β (iterRemoveLeaves α β Ω n) \
        (removedLeaves α β Ω n ∪ jumpSet α β Ω n) := by
  ext (a | b) <;> by_cases hn : Even n
  · simp [activeVerts_def, iterRemoveLeaves_succ_even hn, removedLeaves_even hn, jumpSet_even hn,
      inducedLeftVerts_removeLeftLeaves]
  · simp [activeVerts_def, iterRemoveLeaves_succ_odd (Nat.not_even_iff_odd.mp hn),
      removedLeaves_odd (Nat.not_even_iff_odd.mp hn),
      jumpSet_odd (Nat.not_even_iff_odd.mp hn), inducedLeftVerts_removeRightLeaves]
  · simp [activeVerts_def, iterRemoveLeaves_succ_even hn, removedLeaves_even hn, jumpSet_even hn,
      inducedRightVerts_removeLeftLeaves]
  · simp [activeVerts_def, iterRemoveLeaves_succ_odd (Nat.not_even_iff_odd.mp hn),
      removedLeaves_odd (Nat.not_even_iff_odd.mp hn),
      jumpSet_odd (Nat.not_even_iff_odd.mp hn), inducedRightVerts_removeRightLeaves]

private lemma mem_activeVerts_succ_of_adj {α β : ℝ} {Ω : Set ℝ} {m : ℕ}
    {u v : AddCircle α ⊕ AddCircle β}
    (hadj_m : (inducedGraph α β (iterRemoveLeaves α β Ω m)).Adj u v)
    (hu : u ∈ activeVerts α β (iterRemoveLeaves α β Ω m))
    (huL : u ∉ removedLeaves α β Ω m) (hvL : v ∉ removedLeaves α β Ω m) :
    u ∈ activeVerts α β (iterRemoveLeaves α β Ω (m + 1)) := by
  rw [activeVerts_iterRemoveLeaves_succ]
  refine ⟨hu, fun hor ↦ hor.elim huL fun hJ ↦ ?_⟩
  rcases u with a | b <;> rcases v with a' | b'
  · exact False.elim ((inducedGraph_adj_inl_inl _ _ _ a a').mp hadj_m)
  · rcases (inducedGraph_adj_inl_inr _ _ _ a b').mp hadj_m with ⟨x, hx, hxa, hxb⟩
    by_cases hm : Even m
    · rw [jumpSet_even hm] at hJ; rcases hJ with ⟨_, _, hb⟩; exact Sum.inr_ne_inl hb
    · have hodd := Nat.not_even_iff_odd.mp hm; rw [jumpSet_odd hodd] at hJ
      rcases hJ with ⟨a₀, ha₀, ha₀'⟩; obtain rfl := Sum.inl.inj ha₀'
      exact (removedLeaves_odd hodd ▸ hvL) ⟨b', hxb ▸ ha₀.2 x hx hxa, rfl⟩
  · rcases (inducedGraph_adj_inr_inl _ _ _ b a').mp hadj_m with ⟨x, hx, hxa, hxb⟩
    by_cases hm : Even m
    · rw [jumpSet_even hm] at hJ
      rcases hJ with ⟨b₀, hb₀, hb₀'⟩; obtain rfl := Sum.inr.inj hb₀'
      exact (removedLeaves_even hm ▸ hvL) ⟨a', hxa ▸ hb₀.2 x hx hxb, rfl⟩
    · rw [jumpSet_odd (Nat.not_even_iff_odd.mp hm)] at hJ
      rcases hJ with ⟨_, _, ha⟩; exact Sum.inl_ne_inr ha
  · exact False.elim ((inducedGraph_adj_inr_inr _ _ _ b b').mp hadj_m)

private lemma adj_iterRemoveLeaves_iff (α β : ℝ) (Ω : Set ℝ) (n : ℕ)
    (u v : AddCircle α ⊕ AddCircle β) :
    (inducedGraph α β (iterRemoveLeaves α β Ω n)).Adj u v ↔
      (inducedGraph α β Ω).Adj u v ∧
        u ∈ activeVerts α β (iterRemoveLeaves α β Ω n) ∧
        v ∈ activeVerts α β (iterRemoveLeaves α β Ω n) := by
  induction n generalizing u v with
  | zero =>
    simp only [iterRemoveLeaves_zero]
    refine ⟨fun hadj ↦ ⟨hadj, ?_, ?_⟩, fun h ↦ h.1⟩
    · rcases u with a | b <;> rcases v with a' | b'
      · exact False.elim ((inducedGraph_adj_inl_inl _ _ _ a a').mp hadj)
      · rcases (inducedGraph_adj_inl_inr _ _ _ a b').mp hadj with ⟨x, hx, hxa, _⟩
        exact Or.inl ⟨a, ⟨x, hx, hxa⟩, rfl⟩
      · rcases (inducedGraph_adj_inr_inl _ _ _ b a').mp hadj with ⟨x, hx, _, hxb⟩
        exact Or.inr ⟨b, ⟨x, hx, hxb⟩, rfl⟩
      · exact False.elim ((inducedGraph_adj_inr_inr _ _ _ b b').mp hadj)
    · rcases u with a | b <;> rcases v with a' | b'
      · exact False.elim ((inducedGraph_adj_inl_inl _ _ _ a a').mp hadj)
      · rcases (inducedGraph_adj_inl_inr _ _ _ a b').mp hadj with ⟨x, hx, _, hxb⟩
        exact Or.inr ⟨b', ⟨x, hx, hxb⟩, rfl⟩
      · rcases (inducedGraph_adj_inr_inl _ _ _ b a').mp hadj with ⟨x, hx, hxa, _⟩
        exact Or.inl ⟨a', ⟨x, hx, hxa⟩, rfl⟩
      · exact False.elim ((inducedGraph_adj_inr_inr _ _ _ b b').mp hadj)
  | succ m ih =>
    rw [inducedGraph_iterRemoveLeaves_succ_adj_iff]
    constructor
    · rintro ⟨hadj_m, huL, hvL⟩
      obtain ⟨hadj, hu, hv⟩ := (ih u v).mp hadj_m
      exact ⟨hadj, mem_activeVerts_succ_of_adj hadj_m hu huL hvL,
        mem_activeVerts_succ_of_adj hadj_m.symm hv hvL huL⟩
    · rintro ⟨hadj, hu', hv'⟩
      have hu := activeVerts_iterRemoveLeaves_antitone α β Ω (Nat.le_succ m) hu'
      have hv := activeVerts_iterRemoveLeaves_antitone α β Ω (Nat.le_succ m) hv'
      rw [activeVerts_iterRemoveLeaves_succ] at hu' hv'
      exact ⟨(ih u v).mpr ⟨hadj, hu, hv⟩, fun h ↦ hu'.2 (Or.inl h), fun h ↦ hv'.2 (Or.inl h)⟩

/-- If a connected component `c` of `inducedGraph α β Ω` meets `activeVerts α β Ω`, then its
entire support `c.supp` is contained in `activeVerts α β Ω`. -/
theorem mem_supp_subset_activeVerts {α β : ℝ} {Ω : Set ℝ}
    {c : (inducedGraph α β Ω).ConnectedComponent}
    (hc_vert : ∃ u ∈ c.supp, u ∈ activeVerts α β Ω) : c.supp ⊆ activeVerts α β Ω := by
  obtain ⟨u₀, hu₀_supp, hu₀_vert⟩ := hc_vert
  intro v hv
  by_cases heq : v = u₀
  · exact heq ▸ hu₀_vert
  · obtain ⟨pw⟩ := c.reachable_of_mem_supp hu₀_supp hv
    exact (adj_iterRemoveLeaves_iff α β Ω 0 _ _).mp
      (pw.adj_penultimate (SimpleGraph.Walk.not_nil_of_ne (Ne.symm heq))) |>.2.2

private lemma activeVerts_has_adj {α β : ℝ} {Ω' : Set ℝ} {u : AddCircle α ⊕ AddCircle β}
    (hu : u ∈ activeVerts α β Ω') :
    ∃ w ∈ activeVerts α β Ω', w ≠ u ∧ (inducedGraph α β Ω').Adj u w := by
  rcases hu with ⟨a, ⟨x, hx, rfl⟩, rfl⟩ | ⟨b, ⟨x, hx, rfl⟩, rfl⟩
  · exact ⟨.inr (x : AddCircle β), Or.inr ⟨_, ⟨x, hx, rfl⟩, rfl⟩, Sum.inr_ne_inl,
      (inducedGraph_adj_inl_inr α β Ω' _ _).mpr ⟨x, hx, rfl, rfl⟩⟩
  · exact ⟨.inl (x : AddCircle α), Or.inl ⟨_, ⟨x, hx, rfl⟩, rfl⟩, Sum.inl_ne_inr,
      (inducedGraph_adj_inr_inl α β Ω' _ _).mpr ⟨x, hx, rfl, rfl⟩⟩

private lemma subsingleton_neighborSet_of_mem_removedLeaves {α β : ℝ} (hirr : Irrational (α / β))
    (Ω : Set ℝ) (n : ℕ) {u : AddCircle α ⊕ AddCircle β} (hu : u ∈ removedLeaves α β Ω n) :
    ((inducedGraph α β (iterRemoveLeaves α β Ω n)).neighborSet u).Subsingleton := by
  by_cases hn : Even n
  · rw [removedLeaves_even hn] at hu; rcases hu with ⟨a, ha, rfl⟩
    obtain ⟨w₀, hw₀⟩ := Set.ncard_eq_one.mp ((ncard_neighborSet_inl_eq_one_iff hirr _ a).mpr ha)
    exact hw₀ ▸ Set.subsingleton_singleton
  · rw [removedLeaves_odd (Nat.not_even_iff_odd.mp hn)] at hu; rcases hu with ⟨b, hb, rfl⟩
    obtain ⟨w₀, hw₀⟩ := Set.ncard_eq_one.mp ((ncard_neighborSet_inr_eq_one_iff hirr _ b).mpr hb)
    exact hw₀ ▸ Set.subsingleton_singleton

private lemma neighborSet_jumpSet_subset_removedLeaves {α β : ℝ} {Ω : Set ℝ} {n : ℕ}
    {v : AddCircle α ⊕ AddCircle β} (hv : v ∈ jumpSet α β Ω n) :
    (inducedGraph α β (iterRemoveLeaves α β Ω n)).neighborSet v ⊆ removedLeaves α β Ω n := by
  intro w hw
  by_cases hn : Even n
  · rw [jumpSet_even hn] at hv; rcases hv with ⟨b, hb, rfl⟩
    rcases w with a | b'
    · rcases (inducedGraph_adj_inr_inl _ _ _ b a).mp hw with ⟨x, hx, hxa, hxb⟩
      rw [removedLeaves_even hn]; exact ⟨a, hxa ▸ hb.2 x hx hxb, rfl⟩
    · exact False.elim
        ((inducedGraph_adj_inr_inr α β (iterRemoveLeaves α β Ω n) b b').mp hw)
  · have hodd := Nat.not_even_iff_odd.mp hn
    rw [jumpSet_odd hodd] at hv; rcases hv with ⟨a, ha, rfl⟩
    rcases w with a' | b
    · exact False.elim
        ((inducedGraph_adj_inl_inl α β (iterRemoveLeaves α β Ω n) a a').mp hw)
    · rcases (inducedGraph_adj_inl_inr _ _ _ a b).mp hw with ⟨x, hx, hxa, hxb⟩
      rw [removedLeaves_odd hodd]; exact ⟨b, hxb ▸ ha.2 x hx hxa, rfl⟩

private lemma comp_induce_subset_insert_neighborSet_of_mem_jumpSet {α β : ℝ}
    (hirr : Irrational (α / β)) {Ω : Set ℝ} {c : (inducedGraph α β Ω).ConnectedComponent}
    {n : ℕ} (hpre : ((inducedGraph α β (iterRemoveLeaves α β Ω n)).induce
      (c.supp ∩ activeVerts α β (iterRemoveLeaves α β Ω n))).Preconnected)
    {v : AddCircle α ⊕ AddCircle β}
    (hvS : v ∈ c.supp ∩ activeVerts α β (iterRemoveLeaves α β Ω n))
    (hvJ : v ∈ jumpSet α β Ω n) :
    c.supp ∩ activeVerts α β (iterRemoveLeaves α β Ω n) ⊆
      insert v ((inducedGraph α β (iterRemoveLeaves α β Ω n)).neighborSet v) := by
  intro w hwS
  obtain ⟨p⟩ := hpre ⟨w, hwS⟩ ⟨v, hvS⟩
  have hwalk : ∀ {u z : ↑(c.supp ∩ activeVerts α β (iterRemoveLeaves α β Ω n))}
      (q : ((inducedGraph α β (iterRemoveLeaves α β Ω n)).induce
        (c.supp ∩ activeVerts α β (iterRemoveLeaves α β Ω n))).Walk u z),
      z = ⟨v, hvS⟩ →
      u.1 ∈ insert v ((inducedGraph α β (iterRemoveLeaves α β Ω n)).neighborSet v) := by
    intro u z q hz
    induction q with
    | nil => subst hz; exact Or.inl rfl
    | @cons u₁ u₂ _ hadj _ ih =>
      rcases ih hz with h2 | h2
      · exact Or.inr (h2 ▸ hadj.symm)
      · exact Or.inl (subsingleton_neighborSet_of_mem_removedLeaves hirr Ω n
          (neighborSet_jumpSet_subset_removedLeaves hvJ h2) hadj.symm
          (SimpleGraph.Adj.symm (G := inducedGraph α β (iterRemoveLeaves α β Ω n)) h2))
  exact hwalk p rfl

private lemma inter_activeVerts_succ_eq_empty_of_mem_jumpSet {α β : ℝ}
    (hirr : Irrational (α / β)) {Ω : Set ℝ} {c : (inducedGraph α β Ω).ConnectedComponent}
    {n : ℕ} (hpre : ((inducedGraph α β (iterRemoveLeaves α β Ω n)).induce
      (c.supp ∩ activeVerts α β (iterRemoveLeaves α β Ω n))).Preconnected)
    {v : AddCircle α ⊕ AddCircle β}
    (hvS : v ∈ c.supp ∩ activeVerts α β (iterRemoveLeaves α β Ω n))
    (hvJ : v ∈ jumpSet α β Ω n) :
    c.supp ∩ activeVerts α β (iterRemoveLeaves α β Ω (n + 1)) = ∅ := by
  ext w; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hw_supp hw_act
  have hw_act_n := activeVerts_iterRemoveLeaves_antitone α β Ω (Nat.le_succ n) hw_act
  rw [activeVerts_iterRemoveLeaves_succ] at hw_act
  rcases comp_induce_subset_insert_neighborSet_of_mem_jumpSet hirr hpre hvS hvJ ⟨hw_supp, hw_act_n⟩
    with rfl | hwN
  · exact hw_act.2 (Or.inr hvJ)
  · exact hw_act.2 (Or.inl (neighborSet_jumpSet_subset_removedLeaves hvJ hwN))

private lemma two_le_ncard_inter_activeVerts {α β : ℝ} {Ω : Set ℝ}
    {c : (inducedGraph α β Ω).ConnectedComponent} (hc_fin : c.supp.Finite) (n : ℕ)
    (hne : (c.supp ∩ activeVerts α β (iterRemoveLeaves α β Ω n)).Nonempty) :
    2 ≤ (c.supp ∩ activeVerts α β (iterRemoveLeaves α β Ω n)).ncard := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨w, hw_act, hne_wu, hadj⟩ := activeVerts_has_adj hu.2
  have hw_supp := c.mem_supp_of_adj_mem_supp hu.1 ((adj_iterRemoveLeaves_iff α β Ω n u w).mp hadj).1
  have hsub : ({u, w} : Set _) ⊆ c.supp ∩ activeVerts α β (iterRemoveLeaves α β Ω n) :=
    fun x hx ↦ hx.elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ ⟨hw_supp, hw_act⟩)
  have hle := Set.ncard_le_ncard hsub (hc_fin.inter_of_left _)
  rwa [Set.ncard_pair hne_wu.symm] at hle

private lemma comp_induce_preconnected {α β : ℝ} (hirr : Irrational (α / β)) {Ω : Set ℝ}
    {c : (inducedGraph α β Ω).ConnectedComponent}
    (hc_vert : ∃ u ∈ c.supp, u ∈ activeVerts α β Ω) (n : ℕ) :
    ((inducedGraph α β (iterRemoveLeaves α β Ω n)).induce
      (c.supp ∩ activeVerts α β (iterRemoveLeaves α β Ω n))).Preconnected := by
  induction n with
  | zero =>
    have hS0 : c.supp ∩ activeVerts α β (iterRemoveLeaves α β Ω 0) = c.supp :=
      Set.inter_eq_left.mpr (mem_supp_subset_activeVerts hc_vert)
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    have hu' : u ∈ c.supp := hS0 ▸ hu; have hv' : v ∈ c.supp := hS0 ▸ hv
    obtain ⟨p⟩ := c.connected_toSimpleGraph.preconnected ⟨u, hu'⟩ ⟨v, hv'⟩
    let φ : c.toSimpleGraph →g (inducedGraph α β (iterRemoveLeaves α β Ω 0)).induce
        (c.supp ∩ activeVerts α β (iterRemoveLeaves α β Ω 0)) :=
      ⟨fun x ↦ ⟨x.1, hS0.symm ▸ x.2⟩, fun h ↦ h⟩
    exact ⟨p.map φ⟩
  | succ m ih =>
    let S := fun k ↦ c.supp ∩ activeVerts α β (iterRemoveLeaves α β Ω k)
    by_cases hex : ∃ v ∈ S m, v ∈ jumpSet α β Ω m
    · obtain ⟨v, hvS, hvJ⟩ := hex
      have hS_empty : S (m + 1) = ∅ :=
        inter_activeVerts_succ_eq_empty_of_mem_jumpSet hirr ih hvS hvJ
      rintro ⟨u, hu⟩; change u ∈ S (m + 1) at hu; rw [hS_empty] at hu; exact False.elim hu
    · push Not at hex
      let s_sub : Set (S m) := {x : S m | x.1 ∈ S (m + 1)}
      have hsub_pre := SimpleGraph.Preconnected.induce_of_degree_eq_one ih (s := s_sub)
          fun x hx ↦ by
        have hx_not : x.1 ∉ activeVerts α β (iterRemoveLeaves α β Ω (m + 1)) :=
          fun h ↦ hx ⟨x.2.1, h⟩
        rw [activeVerts_iterRemoveLeaves_succ] at hx_not
        have hx_rem : x.1 ∈ removedLeaves α β Ω m := by
          by_contra hnot
          exact hx_not ⟨x.2.2, fun hor ↦ hor.elim hnot fun hJ ↦ hex x.1 x.2 hJ⟩
        exact fun y₁ hy₁ y₂ hy₂ ↦
          Subtype.ext (subsingleton_neighborSet_of_mem_removedLeaves hirr Ω m hx_rem hy₁ hy₂)
      rintro ⟨u, hu⟩ ⟨v, hv⟩
      obtain ⟨p⟩ := hsub_pre
        ⟨⟨u, hu.1, activeVerts_iterRemoveLeaves_antitone α β Ω (Nat.le_succ m) hu.2⟩, hu⟩
        ⟨⟨v, hv.1, activeVerts_iterRemoveLeaves_antitone α β Ω (Nat.le_succ m) hv.2⟩, hv⟩
      let φ : ((inducedGraph α β (iterRemoveLeaves α β Ω m)).induce (S m)).induce s_sub →g
          (inducedGraph α β (iterRemoveLeaves α β Ω (m + 1))).induce (S (m + 1)) :=
        ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun {x y} hxy ↦
          (adj_iterRemoveLeaves_iff α β Ω (m + 1) x.1.1 y.1.1).mpr
            ⟨((adj_iterRemoveLeaves_iff α β Ω m x.1.1 y.1.1).mp hxy).1, x.2.2, y.2.2⟩⟩
      exact ⟨p.map φ⟩

private lemma comp_induce_isTree {α β : ℝ} (hirr : Irrational (α / β)) {Ω : Set ℝ}
    {c : (inducedGraph α β Ω).ConnectedComponent} (hc_tree : c.toSimpleGraph.IsTree)
    (hc_vert : ∃ u ∈ c.supp, u ∈ activeVerts α β Ω) (n : ℕ)
    (hne : (c.supp ∩ activeVerts α β (iterRemoveLeaves α β Ω n)).Nonempty) :
    ((inducedGraph α β (iterRemoveLeaves α β Ω n)).induce
      (c.supp ∩ activeVerts α β (iterRemoveLeaves α β Ω n))).IsTree := by
  refine ⟨{ preconnected := comp_induce_preconnected hirr hc_vert n
            nonempty := ⟨⟨hne.some, hne.some_mem⟩⟩ }, fun x w hw ↦ ?_⟩
  let f : ((inducedGraph α β (iterRemoveLeaves α β Ω n)).induce
      (c.supp ∩ activeVerts α β (iterRemoveLeaves α β Ω n))) →g c.toSimpleGraph :=
    ⟨fun z ↦ ⟨z.1, z.2.1⟩, fun huv ↦ ((adj_iterRemoveLeaves_iff α β Ω n _ _).mp huv).1⟩
  exact hc_tree.isAcyclic (w.map f) (hw.map fun _ _ h ↦
    Subtype.ext (congrArg (fun z : c ↦ (z : AddCircle α ⊕ AddCircle β)) h))

private lemma comp_step_ncard_drop {α β : ℝ} (hirr : Irrational (α / β)) {Ω : Set ℝ}
    {c : (inducedGraph α β Ω).ConnectedComponent} (hc_fin : c.supp.Finite)
    (hc_tree : c.toSimpleGraph.IsTree) (hc_vert : ∃ u ∈ c.supp, u ∈ activeVerts α β Ω)
    {n : ℕ} (hn : 1 ≤ n)
    (hne : (c.supp ∩ activeVerts α β (iterRemoveLeaves α β Ω n)).Nonempty) :
    (c.supp ∩ activeVerts α β (iterRemoveLeaves α β Ω (n + 1))).ncard + 2 ≤
      (c.supp ∩ activeVerts α β (iterRemoveLeaves α β Ω n)).ncard := by
  classical
  let S := fun k ↦ c.supp ∩ activeVerts α β (iterRemoveLeaves α β Ω k)
  let G := inducedGraph α β (iterRemoveLeaves α β Ω n)
  let H := G.induce (S n)
  have hSn_fin : (S n).Finite := hc_fin.inter_of_left _
  have : Fintype (S n) := hSn_fin.fintype
  have : Nontrivial (S n) := by
    obtain ⟨u, hu⟩ := hne
    obtain ⟨w, hw_act, hne_wu, hadj⟩ := activeVerts_has_adj hu.2
    have hw_supp := c.mem_supp_of_adj_mem_supp hu.1
      ((adj_iterRemoveLeaves_iff α β Ω n u w).mp hadj).1
    exact ⟨⟨⟨u, hu⟩, ⟨w, hw_supp, hw_act⟩, fun h ↦ hne_wu (Subtype.ext_iff.mp h).symm⟩⟩
  obtain ⟨u₁, u₂, hu_ne, hdeg₁, hdeg₂⟩ :=
    (comp_induce_isTree hirr hc_tree hc_vert n hne).exists_ne_and_degree_eq_one
  have hmem_rem : ∀ u : S n, H.degree u = 1 → u.1 ∈ removedLeaves α β Ω n := fun u hdeg ↦ by
    have himg : Subtype.val '' (H.neighborSet u) = G.neighborSet u.1 := by
      ext w; simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Subtype.exists, H]
      refine ⟨fun ⟨_, _, huv, hvw⟩ ↦ hvw ▸ huv, fun huw ↦ ?_⟩
      have hadj := (adj_iterRemoveLeaves_iff α β Ω n u.1 w).mp huw
      exact ⟨w, ⟨c.mem_supp_of_adj_mem_supp u.2.1 hadj.1, hadj.2.2⟩, huw, rfl⟩
    have hncard1 : (G.neighborSet u.1).ncard = 1 := by
      rw [← himg, Set.InjOn.ncard_image (fun _ _ _ _ h ↦ Subtype.ext h),
        SimpleGraph.ncard_neighborSet]; exact hdeg
    rcases hu_eq : u.1 with a | b
    · have ha := (ncard_neighborSet_inl_eq_one_iff hirr _ a).mp (hu_eq ▸ hncard1)
      by_cases he : Even n
      · rw [removedLeaves_even he]; exact ⟨a, ha, rfl⟩
      · have hemp := inducedLeftLeaves_iterRemoveLeaves_odd (α := α) (β := β) (Ω := Ω)
          (Nat.not_even_iff_odd.mp he)
        rw [hemp] at ha; exact False.elim ha
    · have hb := (ncard_neighborSet_inr_eq_one_iff hirr _ b).mp (hu_eq ▸ hncard1)
      by_cases he : Even n
      · have hemp := inducedRightLeaves_iterRemoveLeaves_even_pos (α := α) (β := β) (Ω := Ω) he hn
        rw [hemp] at hb; exact False.elim hb
      · rw [removedLeaves_odd (Nat.not_even_iff_odd.mp he)]; exact ⟨b, hb, rfl⟩
  have hsub : S (n + 1) ⊆ S n \ {u₁.1, u₂.1} := fun w hw ↦ by
    have hw_act := hw.2; rw [activeVerts_iterRemoveLeaves_succ] at hw_act
    refine ⟨⟨hw.1, hw_act.1⟩, fun hor ↦ ?_⟩
    rcases hor with rfl | rfl
    · exact hw_act.2 (Or.inl (hmem_rem u₁ hdeg₁))
    · exact hw_act.2 (Or.inl (hmem_rem u₂ hdeg₂))
  have hpair_sub : ({u₁.1, u₂.1} : Set (AddCircle α ⊕ AddCircle β)) ⊆ S n := fun x hx ↦ by
    rcases hx with rfl | rfl <;> exact Subtype.coe_prop _
  have hcard_diff : (S n \ {u₁.1, u₂.1}).ncard = (S n).ncard - 2 := by
    rw [Set.ncard_sdiff hpair_sub (by simp), Set.ncard_pair (fun h ↦ hu_ne (Subtype.ext h))]
  have hle := Set.ncard_le_ncard hsub (hSn_fin.subset Set.sdiff_subset)
  have htwo := two_le_ncard_inter_activeVerts hc_fin n hne
  change (S (n + 1)).ncard + 2 ≤ (S n).ncard; change 2 ≤ (S n).ncard at htwo; omega

/-- Exhaustion and unique jump-set representative for a finite tree component:
(1) Every finite tree component meeting `activeVerts α β Ω` is exhausted by step `c.supp.ncard`
and meets `totalJumpSet α β Ω` at a unique vertex `v`, with `c.supp` already exhausted at step
`k + 1` where `v ∈ jumpSet α β Ω k` (and `k + 1 ≤ c.supp.ncard`).
(2) Conversely, every vertex `v ∈ totalJumpSet α β Ω` lies in a finite tree component. -/
theorem JRep {α β : ℝ} (hirr : Irrational (α / β)) {Ω : Set ℝ}
    (hfin : FiniteDegrees α β Ω) :
    (∀ c : (inducedGraph α β Ω).ConnectedComponent,
      c.supp.Finite → c.toSimpleGraph.IsTree →
      (∃ u ∈ c.supp, u ∈ Sum.inl '' inducedLeftVerts α Ω ∪ Sum.inr '' inducedRightVerts β Ω) →
      (∃! v ∈ c.supp, v ∈ totalJumpSet α β Ω) ∧
      (c.supp ∩ (Sum.inl '' inducedLeftVerts α (iterRemoveLeaves α β Ω c.supp.ncard) ∪
        Sum.inr '' inducedRightVerts β (iterRemoveLeaves α β Ω c.supp.ncard)) = ∅) ∧
      (∀ v k, v ∈ c.supp → v ∈ jumpSet α β Ω k →
        k + 1 ≤ c.supp.ncard ∧
        c.supp ∩ (Sum.inl '' inducedLeftVerts α (iterRemoveLeaves α β Ω (k + 1)) ∪
          Sum.inr '' inducedRightVerts β (iterRemoveLeaves α β Ω (k + 1))) = ∅)) ∧
    (∀ v ∈ totalJumpSet α β Ω,
      ((inducedGraph α β Ω).connectedComponentMk v).supp.Finite ∧
      ((inducedGraph α β Ω).connectedComponentMk v).toSimpleGraph.IsTree) := by
  refine ⟨fun c hc_fin hc_tree hc_vert ↦ ?_, fun v hv ↦ ?_⟩
  · let S : ℕ → Set (AddCircle α ⊕ AddCircle β) :=
      fun n ↦ c.supp ∩ activeVerts α β (iterRemoveLeaves α β Ω n)
    have hS0 : S 0 = c.supp := Set.inter_eq_left.mpr (mem_supp_subset_activeVerts hc_vert)
    have hS0_ne : (S 0).Nonempty := let ⟨u, hu, _⟩ := hc_vert; hS0 ▸ ⟨u, hu⟩
    have hS0_two : 2 ≤ c.supp.ncard := by
      have h := two_le_ncard_inter_activeVerts hc_fin 0 hS0_ne
      rwa [show c.supp ∩ activeVerts α β (iterRemoveLeaves α β Ω 0) = c.supp from hS0] at h
    have hbound : ∀ m ≥ 1, (S m).Nonempty →
        2 ≤ (S m).ncard ∧ (S m).ncard + 2 * (m - 1) ≤ c.supp.ncard := fun m hm hne_m ↦ by
      induction m, hm using Nat.le_induction with
      | base => exact ⟨two_le_ncard_inter_activeVerts hc_fin 1 hne_m,
          by simpa using Set.ncard_le_ncard Set.inter_subset_left hc_fin⟩
      | succ k hk ih =>
        have hne_k : (S k).Nonempty := let ⟨u, hu⟩ := hne_m
          ⟨u, hu.1, activeVerts_iterRemoveLeaves_antitone α β Ω (Nat.le_succ k) hu.2⟩
        have ih_k := ih hne_k
        have hdrop : (S (k + 1)).ncard + 2 ≤ (S k).ncard :=
          comp_step_ncard_drop hirr hc_fin hc_tree hc_vert hk hne_k
        exact ⟨two_le_ncard_inter_activeVerts hc_fin (k + 1) hne_m, by omega⟩
    have hSM_empty : S c.supp.ncard = ∅ := by
      by_contra hne
      obtain ⟨_, _⟩ := hbound c.supp.ncard (by omega) (Set.nonempty_iff_ne_empty.mpr hne); omega
    have hex_jump : ∀ k : ℕ, (S k).Nonempty → S (k + 1) = ∅ →
        ∃ v, v ∈ S k ∩ jumpSet α β Ω k := fun k ⟨u, hu⟩ hemp_k1 ↦ by
      obtain ⟨w, hw_act, _, hadj⟩ := activeVerts_has_adj hu.2
      have hw_Sk : w ∈ S k := ⟨c.mem_supp_of_adj_mem_supp hu.1
        ((adj_iterRemoveLeaves_iff α β Ω k u w).mp hadj).1, hw_act⟩
      have hnotin : ∀ z ∈ S k, z ∈ removedLeaves α β Ω k ∪ jumpSet α β Ω k := fun z hz ↦ by
        by_contra hnot
        have hz1 : z ∈ S (k + 1) := ⟨hz.1, (activeVerts_iterRemoveLeaves_succ α β Ω k).symm ▸
          ⟨hz.2, hnot⟩⟩
        rw [hemp_k1] at hz1; exact hz1
      by_cases hkJ : u ∈ jumpSet α β Ω k
      · exact ⟨u, hu, hkJ⟩
      · by_cases hwJ : w ∈ jumpSet α β Ω k
        · exact ⟨w, hw_Sk, hwJ⟩
        · exfalso
          have hu_rem := (hnotin u hu).resolve_right hkJ
          have hw_rem := (hnotin w hw_Sk).resolve_right hwJ
          by_cases hk : Even k
          · rw [removedLeaves_even hk] at hu_rem hw_rem
            rcases hu_rem with ⟨_, _, rfl⟩; rcases hw_rem with ⟨_, _, rfl⟩
            exact (inducedGraph_adj_inl_inl _ _ _ _ _).mp hadj
          · rw [removedLeaves_odd (Nat.not_even_iff_odd.mp hk)] at hu_rem hw_rem
            rcases hu_rem with ⟨_, _, rfl⟩; rcases hw_rem with ⟨_, _, rfl⟩
            exact (inducedGraph_adj_inr_inr _ _ _ _ _).mp hadj
    classical
    have hex_empty : ∃ n, S n = ∅ := ⟨c.supp.ncard, hSM_empty⟩
    let m₀ := Nat.find hex_empty
    have hm₀_pos : 1 ≤ m₀ := by
      by_contra h0; have hS0' : S 0 = ∅ := (by omega : m₀ = 0) ▸ Nat.find_spec hex_empty
      obtain ⟨_, hu⟩ := hS0_ne; rw [hS0'] at hu; exact hu
    let k₀ := m₀ - 1
    have hk₀_succ : k₀ + 1 = m₀ := Nat.sub_add_cancel hm₀_pos
    have hk₀_empty : S (k₀ + 1) = ∅ := hk₀_succ.symm ▸ Nat.find_spec hex_empty
    obtain ⟨v₀, hv₀S, hv₀J⟩ := hex_jump k₀
      (Set.nonempty_iff_ne_empty.mpr (Nat.find_min hex_empty (by omega : k₀ < m₀))) hk₀_empty
    have huniq_step : ∀ v k, v ∈ c.supp → v ∈ jumpSet α β Ω k → v = v₀ ∧ k = k₀ := by
      intro v k hv_supp hv_J
      have hv_Sk : v ∈ S k := ⟨hv_supp, jumpSet_subset_activeVerts α β Ω k hv_J⟩
      have hk_le : k ≤ k₀ := by
        by_contra hlt; push Not at hlt
        have hv_emp : v ∈ S (k₀ + 1) :=
          ⟨hv_Sk.1, activeVerts_iterRemoveLeaves_antitone α β Ω (by omega : k₀ + 1 ≤ k) hv_Sk.2⟩
        rw [hk₀_empty] at hv_emp; exact hv_emp
      have hk_ge : k₀ ≤ k := by
        by_contra hlt; push Not at hlt
        exact Nat.find_min hex_empty (by omega : k + 1 < m₀)
          (inter_activeVerts_succ_eq_empty_of_mem_jumpSet hirr
            (comp_induce_preconnected hirr hc_vert k) hv_Sk hv_J)
      obtain rfl : k₀ = k := (le_antisymm hk_le hk_ge).symm
      rcases comp_induce_subset_insert_neighborSet_of_mem_jumpSet hirr
          (comp_induce_preconnected hirr hc_vert k₀) hv₀S hv₀J hv_Sk with rfl | hvN
      · exact ⟨rfl, rfl⟩
      · exfalso; have hv_rem := neighborSet_jumpSet_subset_removedLeaves hv₀J hvN
        by_cases hk : Even k₀
        · rw [removedLeaves_even hk] at hv_rem; rw [jumpSet_even hk] at hv_J
          rcases hv_rem with ⟨_, _, ha⟩; rcases hv_J with ⟨_, _, hb⟩
          exact Sum.inl_ne_inr (ha.trans hb.symm)
        · rw [removedLeaves_odd (Nat.not_even_iff_odd.mp hk)] at hv_rem
          rw [jumpSet_odd (Nat.not_even_iff_odd.mp hk)] at hv_J
          rcases hv_rem with ⟨_, _, hb⟩; rcases hv_J with ⟨_, _, ha⟩
          exact Sum.inr_ne_inl (hb.trans ha.symm)
    refine ⟨⟨v₀, ⟨hv₀S.1, mem_totalJumpSet_iff.mpr ⟨k₀, hv₀J⟩⟩, fun v ⟨hv_supp, hv_tot⟩ ↦ ?_⟩,
      hSM_empty, fun v k hv_supp hv_J ↦ ?_⟩
    · obtain ⟨k, hkJ⟩ := mem_totalJumpSet_iff.mp hv_tot; exact (huniq_step v k hv_supp hkJ).1
    · obtain ⟨rfl, rfl⟩ := huniq_step v k hv_supp hv_J
      exact ⟨hk₀_succ ▸ Nat.find_min' hex_empty hSM_empty, hk₀_empty⟩
  · obtain ⟨n, hn⟩ := mem_totalJumpSet_iff.mp hv; exact (lemJump hirr hfin n).1 v hn

end JumpRepresentatives

end Papers.arxiv_2211_16058
