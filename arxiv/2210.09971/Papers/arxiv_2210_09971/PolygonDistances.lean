module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talant Talipov, "Gromov-Hausdorff distance
   between vertex sets of regular polygons inscribed in a given circle", arXiv:2210.09971 (v1),
   https://arxiv.org/abs/2210.09971, DOI: https://doi.org/10.3103/S0027132223030075. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09971.CircleGeometry
public import Papers.arxiv_2210_09971.Preliminaries

/-!
# Gromov–Hausdorff Distances Between Inscribed Regular Polygons

This module formalizes Section 3 of Talant Talipov, *Gromov–Hausdorff distance between vertex sets
of regular polygons inscribed in a given circle* (`arXiv:2210.09971v1`), in Lean with standard
axioms:

1. Exact identifications of Mémoli's ultrametric quotients $\mathbf{U}(S^1) \simeq_{\mathrm{isom}}
   \Delta_1$ and $\mathbf{U}(P_m) \simeq_{\mathrm{isom}} \frac{2\pi}{m}\Delta_m$ ($m \ge 2$),
   together with the strict simplex-to-simplex Gromov–Hausdorff distance formula ($n < m$) and its
   counterexample at $n = m$.
2. Proposition `\label{MemoliPrep}`: $d_{\mathrm{GH}}(S^1, P_m) = \pi / m$ and
   $p_{m, m+1} = \pi / (m + 1)$ for all $m \ge 2$.
3. Theorem `\label{MainTh}`: $p_{n, m} = \pi / n - \pi / m$ whenever $2 \le n \le m$ and $n \mid m$.
4. The complete $2$-gon and $3$-gon distance formulas:
   $p_{2, m}$ for all $m \ge 2$ and $p_{3, m}$ for all $m \ge 3$.
5. Concrete non-degenerate intended-domain benchmark evaluations.

## Main declarations

- `Papers.arxiv_2210_09971.ultrametricChainDist_roundCircle_eq_zero`,
  `Papers.arxiv_2210_09971.ultrametricQuotientRoundCircleIsometryEquivPUnit`
- `Papers.arxiv_2210_09971.ultrametricChainDist_regularPolygon_eq`,
  `Papers.arxiv_2210_09971.twoPiDivNNReal`,
  `Papers.arxiv_2210_09971.ultrametricQuotientRegularPolygonIsometryEquiv`
- `Papers.arxiv_2210_09971.regularPolygonTwoIsometryEquivSimplex`,
  `Papers.arxiv_2210_09971.regularPolygonThreeIsometryEquivSimplex`
- `Papers.arxiv_2210_09971.ghDist_ultrametricQuotient_regularPolygon_of_lt`,
  `Papers.arxiv_2210_09971.ghDist_ultrametricQuotient_regularPolygon_self_ne`
- `Papers.arxiv_2210_09971.half_diam_le_ghDist_punit`,
  `Papers.arxiv_2210_09971.ghDist_roundCircle_regularPolygon`,
  `Papers.arxiv_2210_09971.polygonGHDist_succ`,
  `Papers.arxiv_2210_09971.ghDist_regularPolygon_succ`
- `Papers.arxiv_2210_09971.polygonGHDist_of_dvd`
- `Papers.arxiv_2210_09971.polygonGHDist_two_of_even`,
  `Papers.arxiv_2210_09971.polygonGHDist_two_of_odd`,
  `Papers.arxiv_2210_09971.polygonGHDist_two`
- `Papers.arxiv_2210_09971.polygonGHDist_three_of_dvd`,
  `Papers.arxiv_2210_09971.polygonGHDist_three_of_mod_eq_one`,
  `Papers.arxiv_2210_09971.polygonGHDist_three_of_mod_eq_two`,
  `Papers.arxiv_2210_09971.polygonGHDist_three`
- Benchmarks: `polygonGHDist_two_three`, `polygonGHDist_two_four`,
  `polygonGHDist_three_five`, `polygonGHDist_three_six`, `polygonGHDist_four_twelve`

## Source correspondence

- Section 3 (`\label{MemoliPrep}`, `main.tex`, lines 111–120):
  `ultrametricQuotientRoundCircleIsometryEquivPUnit`, `half_diam_le_ghDist_punit`,
  `ghDist_roundCircle_regularPolygon`, `polygonGHDist_succ`, `ghDist_regularPolygon_succ`.
- Section 3 (`\label{MainTh}`, `main.tex`, lines 167–195):
  `ultrametricChainDist_regularPolygon_eq`, `ultrametricQuotientRegularPolygonIsometryEquiv`,
  `ghDist_ultrametricQuotient_regularPolygon_of_lt`, `polygonGHDist_of_dvd`.
- Section 3 ($2$-gon theorem, `main.tex`, lines 196–228):
  `regularPolygonTwoIsometryEquivSimplex`, `polygonGHDist_two_of_even`,
  `polygonGHDist_two_of_odd`, `polygonGHDist_two`.
- Section 3 ($3$-gon theorem, `main.tex`, lines 229–286):
  `regularPolygonThreeIsometryEquivSimplex`, `polygonGHDist_three_of_dvd`,
  `polygonGHDist_three_of_mod_eq_one`, `polygonGHDist_three_of_mod_eq_two`, `polygonGHDist_three`.

## Formalization Notes

- In `main.tex` line 181 (proof of Theorem `\label{MainTh}`), the equality
  $d_{\mathrm{GH}}(\mathbf{U}(P_m), \mathbf{U}(P_n)) = \frac{1}{2}\max\{\frac{2\pi}{m},
  \frac{2\pi}{n} - \frac{2\pi}{m}\}$ is written under $n \le m$, whereas at $n = m$ the left-hand
  side is $0$ while the right-hand side is $\pi / n > 0$
  (`ghDist_ultrametricQuotient_regularPolygon_self_ne`). The identity holds strictly for $n < m$
  (`ghDist_ultrametricQuotient_regularPolygon_of_lt`), and the $n = m$ case of Theorem
  `\label{MainTh}` holds directly since $p_{n, n} = 0 = \pi / n - \pi / n$.
-/

@[expose] public section
noncomputable section

open scoped ENNReal NNReal Cardinal

namespace Papers.arxiv_2210_09971

/-! ### Auxiliary invariance and partition helpers -/

private lemma ghDist_isometryEquiv_left {X X' Y : Type*}
    [MetricSpace X] [Nonempty X] [CompactSpace X]
    [MetricSpace X'] [Nonempty X'] [CompactSpace X']
    [MetricSpace Y] [Nonempty Y] [CompactSpace Y]
    (e : X ≃ᵢ X') :
    GromovHausdorff.ghDist X Y = GromovHausdorff.ghDist X' Y := by
  rw [GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist,
    GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist,
    Metric.correspondenceEGHDist_isometryEquiv_left e]

private lemma ghDist_isometryEquiv_right {X Y Y' : Type*}
    [MetricSpace X] [Nonempty X] [CompactSpace X]
    [MetricSpace Y] [Nonempty Y] [CompactSpace Y]
    [MetricSpace Y'] [Nonempty Y'] [CompactSpace Y']
    (e : Y ≃ᵢ Y') :
    GromovHausdorff.ghDist X Y = GromovHausdorff.ghDist X Y' := by
  rw [GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist,
    GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist,
    Metric.correspondenceEGHDist_isometryEquiv_right e]

private lemma ghDist_self_eq_zero (X : Type*) [MetricSpace X] [Nonempty X] [CompactSpace X] :
    GromovHausdorff.ghDist X X = 0 := by
  refine le_antisymm ?_ ?_
  · have h := GromovHausdorff.ghDist_le_hausdorffDist
      (isometry_id : Isometry (id : X → X)) (isometry_id : Isometry (id : X → X))
    simpa only [Set.range_id, Metric.hausdorffDist_self_zero] using h
  · rw [← realizationGHDist_eq_ghDist]
    exact realizationGHDist_nonneg X X

private lemma card_regularPolygon_eq {m : ℕ} [NeZero m] :
    #(RegularPolygon m) = (m : Cardinal) := by
  rw [Cardinal.mk_fintype, fintypeCard_regularPolygon]

private lemma polygonVertexInt_nat_of_lt {m a : ℕ} [NeZero m] (ha : a < m) :
    polygonVertexInt m a = polygonVertexFin m ⟨a, ha⟩ := by
  rw [polygonVertexFin_eq_polygonVertexInt]

private lemma mem_finPartitions_two_of_cover {α : Type} {X₁ X₂ : Set α}
    (h₁ : X₁.Nonempty) (h₂ : X₂.Nonempty) (hdisj : Disjoint X₁ X₂)
    (hcov : X₁ ∪ X₂ = Set.univ) :
    ({X₁, X₂} : Set (Set α)) ∈ finPartitions 2 α := by
  have hne : X₁ ≠ X₂ := by
    intro heq
    obtain ⟨x, hx⟩ := h₁
    exact hdisj.le_bot ⟨hx, heq ▸ hx⟩
  refine ⟨⟨?_, fun x ↦ ?_⟩, ?_⟩
  · rintro (rfl | rfl)
    · exact h₁.ne_empty rfl
    · exact h₂.ne_empty rfl
  · have hx : x ∈ X₁ ∪ X₂ := hcov.symm ▸ Set.mem_univ x
    rcases hx with hx₁ | hx₂
    · refine ⟨X₁, ⟨Set.mem_insert _ _, hx₁⟩, ?_⟩
      rintro A ⟨rfl | rfl, hxA⟩
      · rfl
      · exact False.elim (hdisj.le_bot ⟨hx₁, hxA⟩)
    · refine ⟨X₂, ⟨Set.mem_insert_of_mem _ (Set.mem_singleton _), hx₂⟩, ?_⟩
      rintro A ⟨rfl | rfl, hxA⟩
      · exact False.elim (hdisj.le_bot ⟨hxA, hx₂⟩)
      · rfl
  · let f : Fin 2 → ↥({X₁, X₂} : Set (Set α)) := fun i ↦
      if i = 0 then ⟨X₁, Set.mem_insert _ _⟩
      else ⟨X₂, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun i j hij ↦ ?_, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [f, hne, hne.symm] at hij ⊢
      · rintro ⟨A, rfl | rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨1, by simp [f]⟩
    exact (Cardinal.mk_congr (Equiv.ofBijective f hbij)).symm.trans (Cardinal.mk_fin 2)

private lemma eq_pair_of_mem_finPartitions_two {α : Type} {D : Set (Set α)}
    (hD : D ∈ finPartitions 2 α) :
    ∃ X₁ X₂ : Set α, X₁ ∈ D ∧ X₂ ∈ D ∧ X₁ ≠ X₂ ∧
      X₁.Nonempty ∧ X₂.Nonempty ∧ Disjoint X₁ X₂ ∧ X₁ ∪ X₂ = Set.univ := by
  have heq : #(Fin 2) = #D := (Cardinal.mk_fin 2).trans hD.2.symm
  let e : Fin 2 ≃ D := Classical.choice (Cardinal.eq.mp heq)
  let X₁ : Set α := (e 0).1
  let X₂ : Set α := (e 1).1
  have hne : X₁ ≠ X₂ := fun h ↦ by
    have h01 : (0 : Fin 2) = 1 := e.injective (Subtype.ext h)
    norm_num at h01
  have hX₁ : X₁ ∈ D := (e 0).2
  have hX₂ : X₂ ∈ D := (e 1).2
  refine ⟨X₁, X₂, hX₁, hX₂, hne,
    Setoid.nonempty_of_mem_partition hD.1 hX₁,
    Setoid.nonempty_of_mem_partition hD.1 hX₂, ?_, ?_⟩
  · rw [Set.disjoint_iff]
    intro x ⟨hx₁, hx₂⟩
    obtain ⟨C, -, huniq⟩ := hD.1.2 x
    exact hne ((huniq X₁ ⟨hX₁, hx₁⟩).trans (huniq X₂ ⟨hX₂, hx₂⟩).symm)
  · ext x
    refine ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ ?_⟩
    obtain ⟨A, ⟨hAD, hxA⟩, -⟩ := hD.1.2 x
    let i := e.symm ⟨A, hAD⟩
    have hAe : A = (e i).1 := congrArg Subtype.val (e.apply_symm_apply ⟨A, hAD⟩).symm
    by_cases hi : i = 0
    · exact Or.inl (by rw [hAe, hi] at hxA; exact hxA)
    · have hi1 : i = 1 := Fin.ext (by omega)
      exact Or.inr (by rw [hAe, hi1] at hxA; exact hxA)

private lemma mem_finPartitions_three_of_cover {α : Type} {X₁ X₂ X₃ : Set α}
    (h₁ : X₁.Nonempty) (h₂ : X₂.Nonempty) (h₃ : X₃.Nonempty)
    (h12 : Disjoint X₁ X₂) (h13 : Disjoint X₁ X₃) (h23 : Disjoint X₂ X₃)
    (hcov : X₁ ∪ X₂ ∪ X₃ = Set.univ) :
    ({X₁, X₂, X₃} : Set (Set α)) ∈ finPartitions 3 α := by
  have hne12 : X₁ ≠ X₂ := fun h ↦ by obtain ⟨x, hx⟩ := h₁; exact h12.le_bot ⟨hx, h ▸ hx⟩
  have hne13 : X₁ ≠ X₃ := fun h ↦ by obtain ⟨x, hx⟩ := h₁; exact h13.le_bot ⟨hx, h ▸ hx⟩
  have hne23 : X₂ ≠ X₃ := fun h ↦ by obtain ⟨x, hx⟩ := h₂; exact h23.le_bot ⟨hx, h ▸ hx⟩
  refine ⟨⟨?_, fun x ↦ ?_⟩, ?_⟩
  · rintro (rfl | rfl | rfl)
    · exact h₁.ne_empty rfl
    · exact h₂.ne_empty rfl
    · exact h₃.ne_empty rfl
  · have hx : x ∈ X₁ ∪ X₂ ∪ X₃ := hcov.symm ▸ Set.mem_univ x
    rcases hx with (hx₁ | hx₂) | hx₃
    · refine ⟨X₁, ⟨Set.mem_insert _ _, hx₁⟩, ?_⟩
      rintro A ⟨rfl | rfl | rfl, hxA⟩
      · rfl
      · exact False.elim (h12.le_bot ⟨hx₁, hxA⟩)
      · exact False.elim (h13.le_bot ⟨hx₁, hxA⟩)
    · refine ⟨X₂, ⟨Set.mem_insert_of_mem _ (Set.mem_insert _ _), hx₂⟩, ?_⟩
      rintro A ⟨rfl | rfl | rfl, hxA⟩
      · exact False.elim (h12.le_bot ⟨hxA, hx₂⟩)
      · rfl
      · exact False.elim (h23.le_bot ⟨hx₂, hxA⟩)
    · refine ⟨X₃, ⟨Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)), hx₃⟩,
        ?_⟩
      rintro A ⟨rfl | rfl | rfl, hxA⟩
      · exact False.elim (h13.le_bot ⟨hxA, hx₃⟩)
      · exact False.elim (h23.le_bot ⟨hxA, hx₃⟩)
      · rfl
  · let f : Fin 3 → ↥({X₁, X₂, X₃} : Set (Set α)) := fun i ↦
      if i = 0 then ⟨X₁, Set.mem_insert _ _⟩
      else if i = 1 then ⟨X₂, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
      else ⟨X₃, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun i j hij ↦ ?_, ?_⟩
      · fin_cases i <;> fin_cases j <;>
          simp [f, hne12, hne13, hne23, hne12.symm, hne13.symm, hne23.symm] at hij ⊢
      · rintro ⟨A, rfl | rfl | rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨1, by simp [f]⟩
        · exact ⟨2, by simp [f]⟩
    exact (Cardinal.mk_congr (Equiv.ofBijective f hbij)).symm.trans (Cardinal.mk_fin 3)

/-! ### 1. Ultrametric Quotients of `RoundCircle`, `RegularPolygon`, and Simplexes -/

/-- Any two points on the unit circle `RoundCircle` have vanishing chain pseudo-ultrametric
distance $u_{S^1}(x, y) = 0$. -/
theorem ultrametricChainDist_roundCircle_eq_zero (x y : RoundCircle) :
    ultrametricChainDist x y = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (ultrametricChainDist_nonneg x y)
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (addCircleIsometryEquivRoundCircle.symm x)
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (addCircleIsometryEquivRoundCircle.symm y)
  have hx : addCircleIsometryEquivRoundCircle (a : AddCircle (2 * Real.pi)) = x := by
    rw [ha, addCircleIsometryEquivRoundCircle.apply_symm_apply]
  have hy : addCircleIsometryEquivRoundCircle (b : AddCircle (2 * Real.pi)) = y := by
    rw [hb, addCircleIsometryEquivRoundCircle.apply_symm_apply]
  let N : ℕ := Nat.floor (|b - a| / ε)
  let c : Fin (N + 2) → RoundCircle := fun k ↦
    addCircleIsometryEquivRoundCircle
      (((a + (k.val : ℝ) / (N + 1 : ℝ) * (b - a) : ℝ) : AddCircle (2 * Real.pi)))
  have hc0 : c 0 = x := by
    dsimp only [c]
    rw [Fin.val_zero, Nat.cast_zero, zero_div, zero_mul, add_zero, hx]
  have hclast : c (Fin.last (N + 1)) = y := by
    dsimp only [c]
    have hN : ((N + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) = 1 := by
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [Nat.cast_add, Nat.cast_one, div_self hpos.ne']
    rw [Fin.val_last, hN, one_mul, add_sub_cancel, hy]
  have hstep : chainMaxStep c ≤ 0 + ε := by
    rw [chainMaxStep_le_iff, zero_add]
    intro i
    dsimp only [c]
    rw [addCircleIsometryEquivRoundCircle.isometry.dist_eq, dist_eq_norm, ← AddCircle.coe_sub]
    have hdiff : (a + (i.castSucc.val : ℝ) / (N + 1 : ℝ) * (b - a)) -
        (a + (i.succ.val : ℝ) / (N + 1 : ℝ) * (b - a)) = -(b - a) / (N + 1 : ℝ) := by
      rw [Fin.val_castSucc, Fin.val_succ]
      push_cast
      ring
    rw [hdiff]
    refine QuotientAddGroup.norm_mk_le_norm.trans ?_
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hlt : |b - a| / ε < (N : ℝ) + 1 := Nat.lt_floor_add_one (|b - a| / ε)
    have hdiv : |b - a| / ((N : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hN_pos]
      have hmul := (div_lt_iff₀ hε).mp hlt
      linarith
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hN_pos]
    exact hdiv.le
  exact (ultrametricChainDist_le_chainMaxStep c hc0 hclast).trans hstep

/-- Mémoli's ultrametric quotient $\mathbf{U}(S^1)$ of the intrinsic unit circle is isometric to
the one-point metric space `PUnit`. -/
def ultrametricQuotientRoundCircleIsometryEquivPUnit :
    UltrametricQuotient RoundCircle ≃ᵢ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := ultrametricQuotientMk ⟨1⟩
  left_inv q := by
    obtain ⟨x, rfl⟩ := ultrametricQuotientMk_surjective q
    exact (ultrametricQuotientMk_eq_iff _ _).mpr (ultrametricChainDist_roundCircle_eq_zero _ _)
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun q₁ q₂ ↦ by
    obtain ⟨x₁, rfl⟩ := ultrametricQuotientMk_surjective q₁
    obtain ⟨x₂, rfl⟩ := ultrametricQuotientMk_surjective q₂
    rw [dist_ultrametricQuotientMk, ultrametricChainDist_roundCircle_eq_zero,
      Subsingleton.elim PUnit.unit PUnit.unit, dist_self]

/-- For distinct vertices $x \ne y$ of `RegularPolygon m` ($m \ge 2$), Mémoli's chain
pseudo-ultrametric distance equals $2\pi / m$. -/
theorem ultrametricChainDist_regularPolygon_eq {m : ℕ} (hm : 2 ≤ m)
    {x y : RegularPolygon m} (hxy : x ≠ y) :
    ultrametricChainDist x y = 2 * Real.pi / m := by
  let _ : NeZero m := ⟨by omega⟩
  refine le_antisymm ?_ ?_
  · classical
    obtain ⟨a, s, _, hpair, _⟩ := exists_polygonVertexInt_arc x y
    have hs_pos : 1 ≤ s := by
      by_contra! hs0
      have hs_eq : s = 0 := by omega
      subst hs_eq
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hxy (by simp)
    let k : ℕ := s - 1
    have hsk : s = k + 1 := by omega
    let c : Fin (k + 2) → RegularPolygon m := fun j ↦
      if h : (x = polygonVertexInt m a ∧ y = polygonVertexInt m (a + s)) then
        polygonVertexInt m (a + j.val)
      else
        polygonVertexInt m (a + (k + 1 - j.val : ℕ))
    have hc0 : c 0 = x := by
      dsimp only [c]
      split_ifs with h
      · simpa using h.1.symm
      · rcases hpair with h1 | h2
        · exact False.elim (h h1)
        · simp [← hsk, h2.2]
    have hclast : c (Fin.last (k + 1)) = y := by
      dsimp only [c]
      split_ifs with h
      · simp [← hsk, h.2]
      · rcases hpair with h1 | h2
        · exact False.elim (h h1)
        · simpa using h2.1.symm
    refine (ultrametricChainDist_le_chainMaxStep c hc0 hclast).trans ?_
    rw [chainMaxStep_le_iff]
    intro i
    dsimp only [c]
    split_ifs with h
    · have hsucc : (a + (i.succ.val : ℤ)) = (a + i.castSucc.val) + 1 := by
        rw [Fin.val_castSucc, Fin.val_succ]; omega
      rw [hsucc, dist_polygonVertexInt_succ hm]
    · have hcast : (a + ((k + 1 - i.castSucc.val : ℕ) : ℤ)) =
          (a + ((k + 1 - i.succ.val : ℕ) : ℤ)) + 1 := by
        have hi : i.val ≤ k := by omega
        rw [Fin.val_castSucc, Fin.val_succ]
        omega
      rw [hcast, dist_comm, dist_polygonVertexInt_succ hm]
  · refine le_ultrametricChainDist_iff.mpr fun n c hc0 hclast ↦ ?_
    have hex : ∃ i : Fin (n + 1), c i.castSucc ≠ c i.succ := by
      by_contra! hall
      have hconst : ∀ j : ℕ, (hj : j ≤ n + 1) → c ⟨j, by omega⟩ = c 0 := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j ih =>
          have hj0 : j ≤ n := by omega
          exact (hall ⟨j, by omega⟩).symm.trans (ih (by omega))
      have hlast_eq : c (Fin.last (n + 1)) = c 0 := hconst (n + 1) le_rfl
      rw [hc0, hclast] at hlast_eq
      exact hxy hlast_eq.symm
    obtain ⟨i, hi⟩ := hex
    exact (two_pi_div_le_dist_of_ne hm hi).trans (dist_step_le_chainMaxStep c i)

/-- Nonnegative real parameter $2\pi / m$ used as the edge length of $\mathbf{U}(P_m)$. -/
def twoPiDivNNReal (m : ℕ) : ℝ≥0 :=
  NNReal.mk (2 * Real.pi / m) (by positivity)

/-- Equational unfolding of `twoPiDivNNReal`. -/
theorem twoPiDivNNReal_def (m : ℕ) :
    twoPiDivNNReal m = NNReal.mk (2 * Real.pi / m) (by positivity) :=
  rfl

@[simp, grind =]
theorem coe_twoPiDivNNReal (m : ℕ) : (twoPiDivNNReal m : ℝ) = 2 * Real.pi / m :=
  rfl

instance instNeZeroTwoPiDivNNReal (m : ℕ) [NeZero m] : NeZero (twoPiDivNNReal m) := by
  refine ⟨fun h ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  exact (div_pos Real.two_pi_pos hm_pos).ne' (congrArg NNReal.toReal h)

/-- Isometric identification $\mathbf{U}(P_m) \simeq_{\mathrm{isom}} \frac{2\pi}{m}\Delta_m$ for
every $m \ge 2$. -/
def ultrametricQuotientRegularPolygonIsometryEquiv {m : ℕ} (hm : 2 ≤ m) :
    UltrametricQuotient (RegularPolygon m) ≃ᵢ MetricSimplexOn (twoPiDivNNReal m) (Fin m) :=
  let _ : NeZero m := ⟨by omega⟩
  { toFun := SeparationQuotient.lift
      (fun x : ChainPseudoUltrametric (RegularPolygon m) ↦ ⟨(polygonVertexEquivFin m).symm x.val⟩)
      fun x y h ↦ by
        have hd : dist x y = 0 := Metric.inseparable_iff.mp h
        rw [ChainPseudoUltrametric.dist_eq] at hd
        have hxy : x.val = y.val := by
          by_contra hne
          rw [ultrametricChainDist_regularPolygon_eq hm hne] at hd
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
          exact (div_pos Real.two_pi_pos hm_pos).ne' hd
        rw [hxy]
    invFun := fun s ↦ ultrametricQuotientMk (polygonVertexFin m s.val)
    left_inv := fun q ↦ by
      obtain ⟨x, rfl⟩ := ultrametricQuotientMk_surjective q
      simp only [ultrametricQuotientMk_def, SeparationQuotient.lift_mk]
      rw [← polygonVertexEquivFin_apply, Equiv.apply_symm_apply]
    right_inv := fun s ↦ by
      simp only [ultrametricQuotientMk_def, SeparationQuotient.lift_mk]
      ext1
      dsimp only
      rw [← polygonVertexEquivFin_apply, Equiv.symm_apply_apply]
    isometry_toFun := Isometry.of_dist_eq fun q₁ q₂ ↦ by
      obtain ⟨x, rfl⟩ := ultrametricQuotientMk_surjective q₁
      obtain ⟨y, rfl⟩ := ultrametricQuotientMk_surjective q₂
      rw [dist_ultrametricQuotientMk]
      simp only [ultrametricQuotientMk_def, SeparationQuotient.lift_mk]
      by_cases hxy : x = y
      · subst hxy
        rw [dist_self, ultrametricChainDist_self]
      · have hne :
            (⟨(polygonVertexEquivFin m).symm x⟩ : MetricSimplexOn (twoPiDivNNReal m) (Fin m)) ≠
              ⟨(polygonVertexEquivFin m).symm y⟩ := fun h ↦ by
          have hinj := MetricSimplexOn.ext_iff.mp h
          exact hxy ((polygonVertexEquivFin m).symm.injective hinj)
        rw [MetricSimplexOn.dist_eq_of_ne hne, coe_twoPiDivNNReal,
          ultrametricChainDist_regularPolygon_eq hm hxy] }

/-- Isometric identification $P_2 \simeq_{\mathrm{isom}} \pi \Delta_2$. -/
def regularPolygonTwoIsometryEquivSimplex :
    RegularPolygon 2 ≃ᵢ MetricSimplexOn (NNReal.mk Real.pi Real.pi_pos.le) (Fin 2) where
  toFun u := ⟨(polygonVertexEquivFin 2).symm u⟩
  invFun s := polygonVertexFin 2 s.val
  left_inv u := by
    dsimp only
    rw [← polygonVertexEquivFin_apply, Equiv.apply_symm_apply]
  right_inv s := by
    ext1
    dsimp only
    rw [← polygonVertexEquivFin_apply, Equiv.symm_apply_apply]
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy
      rw [dist_self, dist_self]
    · have hne :
          (⟨(polygonVertexEquivFin 2).symm x⟩ :
            MetricSimplexOn (NNReal.mk Real.pi Real.pi_pos.le) (Fin 2)) ≠
            ⟨(polygonVertexEquivFin 2).symm y⟩ := fun h ↦
        hxy ((polygonVertexEquivFin 2).symm.injective (MetricSimplexOn.ext_iff.mp h))
      rw [MetricSimplexOn.dist_eq_of_ne hne, dist_ne_regularPolygon_two hxy]
      rfl

/-- Isometric identification $P_3 \simeq_{\mathrm{isom}} \frac{2\pi}{3} \Delta_3$. -/
def regularPolygonThreeIsometryEquivSimplex :
    RegularPolygon 3 ≃ᵢ MetricSimplexOn (twoPiDivNNReal 3) (Fin 3) where
  toFun u := ⟨(polygonVertexEquivFin 3).symm u⟩
  invFun s := polygonVertexFin 3 s.val
  left_inv u := by
    dsimp only
    rw [← polygonVertexEquivFin_apply, Equiv.apply_symm_apply]
  right_inv s := by
    ext1
    dsimp only
    rw [← polygonVertexEquivFin_apply, Equiv.symm_apply_apply]
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy
      rw [dist_self, dist_self]
    · have hne :
          (⟨(polygonVertexEquivFin 3).symm x⟩ :
            MetricSimplexOn (twoPiDivNNReal 3) (Fin 3)) ≠
            ⟨(polygonVertexEquivFin 3).symm y⟩ := fun h ↦
        hxy ((polygonVertexEquivFin 3).symm.injective (MetricSimplexOn.ext_iff.mp h))
      rw [MetricSimplexOn.dist_eq_of_ne hne, coe_twoPiDivNNReal,
        dist_ne_regularPolygon_three hxy]
      norm_num

/-- Exact Gromov–Hausdorff distance between the ultrametric quotients $\mathbf{U}(P_n)$ and
$\mathbf{U}(P_m)$ for $2 \le n < m$. -/
theorem ghDist_ultrametricQuotient_regularPolygon_of_lt {n m : ℕ} (hn : 2 ≤ n) (hnm : n < m) :
    GromovHausdorff.ghDist (UltrametricQuotient (RegularPolygon n))
        (UltrametricQuotient (RegularPolygon m)) =
      (1 / 2) * max (2 * Real.pi / m) (2 * Real.pi / n - 2 * Real.pi / m) := by
  have hm : 2 ≤ m := hn.trans hnm.le
  let _ : NeZero n := ⟨by omega⟩
  let _ : NeZero m := ⟨by omega⟩
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let _ : Nontrivial (Fin m) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  rw [ghDist_isometryEquiv_left (ultrametricQuotientRegularPolygonIsometryEquiv hn),
    ghDist_isometryEquiv_right (ultrametricQuotientRegularPolygonIsometryEquiv hm)]
  let X := MetricSimplexOn (twoPiDivNNReal m) (Fin m)
  have hcard : (n : Cardinal) ≤ #X := by
    rw [mk_metricSimplexOn, Cardinal.mk_fin]
    exact Nat.cast_le.mpr hnm.le
  have htwo := two_mul_ghDist_metricSimplexOn_fin (X := X) hn hcard (twoPiDivNNReal n)
  let Φ : Set (Set X) → ℝ := fun D ↦
    max (partitionDiam D)
      (max ((twoPiDivNNReal n : ℝ) - partitionAlpha D)
        (Metric.diam (Set.univ : Set X) - (twoPiDivNNReal n : ℝ)))
  have hdiamX : Metric.diam (Set.univ : Set X) = 2 * Real.pi / m := by
    rw [diam_univ_metricSimplexOn, coe_twoPiDivNNReal]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hstep_m_pos : 0 < 2 * Real.pi / m := div_pos Real.two_pi_pos hm_pos
  have hnm_real : (n : ℝ) < m := Nat.cast_lt.mpr hnm
  have hconst : ∀ D ∈ finPartitions n X,
      Φ D = max (2 * Real.pi / m) (2 * Real.pi / n - 2 * Real.pi / m) := by
    intro D hD
    have halpha : partitionAlpha D = 2 * Real.pi / m := by
      have hcardD : (2 : Cardinal) ≤ #D := hD.2.symm ▸ Nat.cast_le.mpr hn
      have hntD : Nontrivial D := Cardinal.one_lt_iff_nontrivial.mp
        (lt_of_lt_of_le (by norm_num) hcardD)
      obtain ⟨⟨A₀, hA₀⟩, ⟨B₀, hB₀⟩, hAB₀⟩ := exists_pair_ne D
      have hDpair : ∃ A ∈ D, ∃ B ∈ D, A ≠ B := ⟨A₀, hA₀, B₀, hB₀, Subtype.coe_ne_coe.mpr hAB₀⟩
      refine le_antisymm ?_ ?_
      · obtain ⟨a₀, ha₀⟩ := Setoid.nonempty_of_mem_partition hD.1 hA₀
        obtain ⟨b₀, hb₀⟩ := Setoid.nonempty_of_mem_partition hD.1 hB₀
        have hab₀ : a₀ ≠ b₀ := fun heq ↦ by
          obtain ⟨C, -, huniq⟩ := hD.1.2 a₀
          exact hAB₀ (Subtype.ext ((huniq A₀ ⟨hA₀, ha₀⟩).trans
            (huniq B₀ ⟨hB₀, heq ▸ hb₀⟩).symm))
        calc
          partitionAlpha D ≤ setPairDist A₀ B₀ :=
            partitionAlpha_le_setPairDist hA₀ hB₀ (Subtype.coe_ne_coe.mpr hAB₀)
          _ ≤ dist a₀ b₀ := setPairDist_le_dist ha₀ hb₀
          _ = 2 * Real.pi / m := by
            rw [MetricSimplexOn.dist_eq_of_ne hab₀, coe_twoPiDivNNReal]
      · rw [le_partitionAlpha_iff hDpair]
        intro A hA B hB hAB
        rw [le_setPairDist_iff (Setoid.nonempty_of_mem_partition hD.1 hA)
          (Setoid.nonempty_of_mem_partition hD.1 hB)]
        intro a ha b hb
        have hab : a ≠ b := fun heq ↦ by
          obtain ⟨C, -, huniq⟩ := hD.1.2 a
          exact hAB ((huniq A ⟨hA, ha⟩).trans (huniq B ⟨hB, heq ▸ hb⟩).symm)
        rw [MetricSimplexOn.dist_eq_of_ne hab, coe_twoPiDivNNReal]
    have hpdiam : partitionDiam D = 2 * Real.pi / m := by
      refine le_antisymm ?_ ?_
      · let x₀ : X := ⟨⟨0, by omega⟩⟩
        obtain ⟨A₀, ⟨hA₀, -⟩, -⟩ := hD.1.2 x₀
        rw [partitionDiam_le_iff ⟨A₀, hA₀⟩]
        intro A hA
        exact (Metric.diam_mono (Set.subset_univ A) BoundedSpace.bounded_univ).trans_eq hdiamX
      · have hex : ∃ A ∈ D, ∃ x ∈ A, ∃ y ∈ A, x ≠ y := by
          by_contra! hsub
          let f : X → D := fun x ↦
            ⟨(hD.1.2 x).choose, (hD.1.2 x).choose_spec.1.1⟩
          have hf_inj : Function.Injective f := fun x y hxy ↦ by
            have hx : x ∈ (f x).1 := (hD.1.2 x).choose_spec.1.2
            have hy : y ∈ (f y).1 := (hD.1.2 y).choose_spec.1.2
            rw [← hxy] at hy
            exact hsub (f x).1 (f x).2 x hx y hy
          have hle : #X ≤ #D := Cardinal.mk_le_of_injective hf_inj
          rw [mk_metricSimplexOn, Cardinal.mk_fin, hD.2, Nat.cast_le] at hle
          omega
        obtain ⟨A, hA, x, hx, y, hy, hxy⟩ := hex
        calc
          2 * Real.pi / m = dist x y := by
            rw [MetricSimplexOn.dist_eq_of_ne hxy, coe_twoPiDivNNReal]
          _ ≤ Metric.diam A :=
            Metric.dist_le_diam_of_mem (BoundedSpace.bounded_univ.subset (Set.subset_univ A)) hx hy
          _ ≤ partitionDiam D := diam_le_partitionDiam hA
    have hdiff_le : 2 * Real.pi / m - 2 * Real.pi / n ≤ 2 * Real.pi / n - 2 * Real.pi / m := by
      have hlt_step : 2 * Real.pi / m < 2 * Real.pi / n :=
        div_lt_div_of_pos_left Real.two_pi_pos hn_pos hnm_real
      linarith
    dsimp only [Φ]
    rw [hpdiam, halpha, hdiamX, coe_twoPiDivNNReal, max_eq_left hdiff_le]
  have hne_part : (finPartitions n X).Nonempty :=
    cardPartitions_nonempty (Nat.cast_le.mpr hn) hcard
  have himage : Φ '' finPartitions n X =
      {max (2 * Real.pi / m) (2 * Real.pi / n - 2 * Real.pi / m)} := by
    ext r
    simp only [Set.mem_image, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨D, hD, rfl⟩
      exact hconst D hD
    · intro hr
      obtain ⟨D, hD⟩ := hne_part
      exact ⟨D, hD, (hconst D hD).trans hr.symm⟩
  have h2 : 2 * GromovHausdorff.ghDist (MetricSimplexOn (twoPiDivNNReal n) (Fin n)) X =
      max (2 * Real.pi / m) (2 * Real.pi / n - 2 * Real.pi / m) := by
    calc
      2 * GromovHausdorff.ghDist (MetricSimplexOn (twoPiDivNNReal n) (Fin n)) X
        = sInf (Φ '' finPartitions n X) := htwo
      _ = max (2 * Real.pi / m) (2 * Real.pi / n - 2 * Real.pi / m) := by
        rw [himage, csInf_singleton]
  linarith

/-- At $n = m$, the strict-inequality simplex distance formula fails: the left-hand side is $0$
while the right-hand side is $\pi / n > 0$. -/
theorem ghDist_ultrametricQuotient_regularPolygon_self_ne {n : ℕ} (hn : 2 ≤ n) :
    GromovHausdorff.ghDist (UltrametricQuotient (RegularPolygon n))
        (UltrametricQuotient (RegularPolygon n)) ≠
      (1 / 2) * max (2 * Real.pi / n) (2 * Real.pi / n - 2 * Real.pi / n) := by
  have hn_pos : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  rw [ghDist_self_eq_zero, sub_self, max_eq_left (div_pos Real.two_pi_pos hn_pos).le]
  have hrhs : 0 < (1 / 2 : ℝ) * (2 * Real.pi / n) := by positivity
  exact hrhs.ne

/-! ### 2. Proposition `\label{MemoliPrep}`: $d_{\mathrm{GH}}(S^1, P_m)$ and $p_{m, m+1}$ -/

/-- For any nonempty compact metric space $Y$,
$\frac{1}{2} \mathrm{diam}(Y) \le d_{\mathrm{GH}}(\Delta_1, Y)$. -/
theorem half_diam_le_ghDist_punit {Y : Type*} [MetricSpace Y] [Nonempty Y] [CompactSpace Y] :
    (1 / 2) * Metric.diam (Set.univ : Set Y) ≤ GromovHausdorff.ghDist PUnit.{1} Y := by
  have : BoundedSpace Y := Bornology.isBounded_univ.mp Metric.isBounded_of_compactSpace
  rw [ghDist_eq_half_sInf_distortion]
  refine mul_le_mul_of_nonneg_left (le_csInf ?_ ?_) (by norm_num)
  · refine ⟨Metric.distortion (Set.univ : Set (PUnit.{1} × Y)), Set.univ, ?_, rfl⟩
    change Metric.IsCorrespondence (Set.univ : Set (PUnit.{1} × Y))
    rw [Metric.isCorrespondence_iff]
    exact ⟨fun _ ↦ ⟨Classical.arbitrary Y, trivial⟩, fun _ ↦ ⟨PUnit.unit, trivial⟩⟩
  · rintro _ ⟨R, hR, rfl⟩
    have hfin : Metric.edistortion R ≠ ⊤ := Metric.edistortion_ne_top_of_boundedSpace R
    refine Metric.diam_le_of_forall_dist_le (Metric.distortion_nonneg R) fun y₁ _ y₂ _ ↦ ?_
    obtain ⟨u₁, hu₁⟩ := hR.2 y₁
    obtain ⟨u₂, hu₂⟩ := hR.2 y₂
    have hsub := Metric.abs_dist_sub_le_distortion hfin hu₁ hu₂
    rwa [Subsingleton.elim u₁ u₂, dist_self, zero_sub, abs_neg,
      abs_of_nonneg dist_nonneg] at hsub

/-- For every $m \ge 2$, the Gromov–Hausdorff distance between the intrinsic unit circle $S^1$
and the regular $m$-gon $P_m$ equals $\pi / m$. -/
theorem ghDist_roundCircle_regularPolygon {m : ℕ} (hm : 2 ≤ m) :
    GromovHausdorff.ghDist RoundCircle (RegularPolygon m) = Real.pi / m := by
  let _ : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  refine le_antisymm ?_ ?_
  · have hgh := GromovHausdorff.ghDist_le_hausdorffDist
      (isometry_id : Isometry (id : RoundCircle → RoundCircle))
      (isometry_subtype_coe : Isometry (Subtype.val : RegularPolygon m → RoundCircle))
    have hhd : Metric.hausdorffDist (Set.range (id : RoundCircle → RoundCircle))
        (Set.range (Subtype.val : RegularPolygon m → RoundCircle)) ≤ Real.pi / m := by
      refine Metric.hausdorffDist_le_of_mem_dist (div_pos Real.pi_pos hm_pos).le ?_ ?_
      · rintro z -
        obtain ⟨u, hu⟩ := exists_polygonVertex_dist_le (m := m) z
        exact ⟨u.1, Set.mem_range_self u, hu⟩
      · rintro _ ⟨u, rfl⟩
        exact ⟨u.1, Set.mem_range_self u.1, by simpa using (div_pos Real.pi_pos hm_pos).le⟩
    exact hgh.trans hhd
  · let _ : Nontrivial (Fin m) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
    calc
      Real.pi / m = (1 / 2) * (2 * Real.pi / m) := by ring
      _ = (1 / 2) * Metric.diam (Set.univ : Set (MetricSimplexOn (twoPiDivNNReal m) (Fin m))) := by
        rw [diam_univ_metricSimplexOn, coe_twoPiDivNNReal]
      _ ≤ GromovHausdorff.ghDist PUnit.{1} (MetricSimplexOn (twoPiDivNNReal m) (Fin m)) :=
        half_diam_le_ghDist_punit
      _ = GromovHausdorff.ghDist (UltrametricQuotient RoundCircle)
          (UltrametricQuotient (RegularPolygon m)) := by
        rw [← ghDist_isometryEquiv_left ultrametricQuotientRoundCircleIsometryEquivPUnit,
          ← ghDist_isometryEquiv_right (ultrametricQuotientRegularPolygonIsometryEquiv hm)]
      _ ≤ GromovHausdorff.ghDist RoundCircle (RegularPolygon m) :=
        ghDist_ultrametricQuotient_le RoundCircle (RegularPolygon m)

/-- For every $m \ge 2$, $p_{m, m+1} = \pi / (m + 1)$. -/
theorem polygonGHDist_succ {m : ℕ} (hm : 2 ≤ m) :
    polygonGHDist m (m + 1) = Real.pi / (m + 1) := by
  let _ : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hlt : m < m + 1 := Nat.lt_succ_self m
  rw [polygonGHDist_def]
  refine le_antisymm ?_ ?_
  · let R : Set (RegularPolygon m × RegularPolygon (m + 1)) := {p | ∃ i j : ℤ,
      0 ≤ i ∧ i < m ∧ 0 ≤ j ∧ j ≤ m ∧ (i = 0 ∧ j = 0 ∨ j = i + 1) ∧
        p.1 = polygonVertexInt m i ∧ p.2 = polygonVertexInt (m + 1) j}
    have hR : Metric.IsCorrespondence R := by
      refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
      · let i : Fin m := (polygonVertexEquivFin m).symm u
        have hu : u = polygonVertexInt m i.val := by
          rw [← polygonVertexFin_eq_polygonVertexInt, ← polygonVertexEquivFin_apply,
            Equiv.apply_symm_apply]
        exact ⟨polygonVertexInt (m + 1) (i.val + 1), i.val, (i.val : ℤ) + 1,
          Int.natCast_nonneg _, Int.ofNat_lt.mpr i.isLt, by omega, by omega, Or.inr rfl, hu, rfl⟩
      · let j : Fin (m + 1) := (polygonVertexEquivFin (m + 1)).symm v
        have hv : v = polygonVertexInt (m + 1) j.val := by
          rw [← polygonVertexFin_eq_polygonVertexInt, ← polygonVertexEquivFin_apply,
            Equiv.apply_symm_apply]
        by_cases hj0 : j.val = 0
        · refine ⟨polygonVertexInt m 0, 0, 0, le_rfl, Int.natCast_pos.mpr (NeZero.pos m),
            le_rfl, Int.natCast_nonneg _, Or.inl ⟨rfl, rfl⟩, rfl, ?_⟩
          simpa [hj0] using hv
        · refine ⟨polygonVertexInt m ((j.val : ℤ) - 1), (j.val : ℤ) - 1, j.val,
            by omega, by omega, Int.natCast_nonneg _, by omega, Or.inr (by omega), rfl, hv⟩
    have hdis : Metric.distortion R ≤ 2 * Real.pi / ((m : ℝ) + 1) := by
      rw [Metric.distortion_def]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (Metric.edistortion_le_iff.mpr ?_)
      rintro p ⟨i₁, j₁, hi₁0, hi₁m, _, _, hrel₁, hp₁, hq₁⟩
        q ⟨i₂, j₂, hi₂0, hi₂m, _, _, hrel₂, hp₂, hq₂⟩
      rw [edist_dist, Real.dist_eq, hp₁, hp₂, hq₁, hq₂]
      refine ENNReal.ofReal_le_ofReal ((abs_dist_polygonVertexInt_sub_le i₁ i₂ j₁ j₂).trans ?_)
      let s₁ : ℝ := (m : ℝ) * j₁ - ((m : ℝ) + 1) * i₁
      let s₂ : ℝ := (m : ℝ) * j₂ - ((m : ℝ) + 1) * i₂
      have hs₁_bounds : 0 ≤ s₁ ∧ s₁ ≤ m := by
        rcases hrel₁ with ⟨rfl, rfl⟩ | rfl
        · simp [s₁]
        · simp only [s₁, Int.cast_add, Int.cast_one]
          have h1 : (i₁ : ℝ) ≤ m - 1 := by exact_mod_cast (by omega : i₁ ≤ (m : ℤ) - 1)
          have h2 : (0 : ℝ) ≤ i₁ := by exact_mod_cast hi₁0
          constructor <;> linarith
      have hs₂_bounds : 0 ≤ s₂ ∧ s₂ ≤ m := by
        rcases hrel₂ with ⟨rfl, rfl⟩ | rfl
        · simp [s₂]
        · simp only [s₂, Int.cast_add, Int.cast_one]
          have h1 : (i₂ : ℝ) ≤ m - 1 := by exact_mod_cast (by omega : i₂ ≤ (m : ℤ) - 1)
          have h2 : (0 : ℝ) ≤ i₂ := by exact_mod_cast hi₂0
          constructor <;> linarith
      have hs_abs : |s₂ - s₁| ≤ m := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hfrac : ((i₁ : ℝ) - i₂) / m - ((j₁ : ℝ) - j₂) / ((m : ℝ) + 1) =
          (s₂ - s₁) / ((m : ℝ) * ((m : ℝ) + 1)) := by
        dsimp only [s₁, s₂]
        field_simp [hm_pos.ne', hm1_pos.ne']
        ring
      have hcast_m1 : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast_m1, hfrac, abs_div, abs_of_pos (mul_pos hm_pos hm1_pos)]
      calc
        2 * Real.pi * (|s₂ - s₁| / ((m : ℝ) * ((m : ℝ) + 1)))
          ≤ 2 * Real.pi * ((m : ℝ) / ((m : ℝ) * ((m : ℝ) + 1))) := by gcongr
        _ = 2 * Real.pi / ((m : ℝ) + 1) := by
          field_simp [hm_pos.ne', hm1_pos.ne']
    calc
      GromovHausdorff.ghDist (RegularPolygon m) (RegularPolygon (m + 1))
        ≤ (1 / 2) * Metric.distortion R := ghDist_le_of_isCorrespondence hR
      _ ≤ (1 / 2) * (2 * Real.pi / ((m : ℝ) + 1)) := by gcongr
      _ = Real.pi / ((m : ℝ) + 1) := by ring
  · have hcast_m1 : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by push_cast; ring
    have hle : 2 * Real.pi / m - 2 * Real.pi / ((m : ℝ) + 1) ≤
        2 * Real.pi / ((m : ℝ) + 1) := by
      have h1 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
      have hdiff : 2 * Real.pi / m - 2 * Real.pi / ((m : ℝ) + 1) =
          2 * Real.pi / ((m : ℝ) * ((m : ℝ) + 1)) := by
        field_simp [hm_pos.ne', hm1_pos.ne']
        ring
      rw [hdiff]
      gcongr
      nlinarith
    calc
      Real.pi / ((m : ℝ) + 1) = (1 / 2) * (2 * Real.pi / ((m : ℝ) + 1)) := by ring
      _ = (1 / 2) * max (2 * Real.pi / ((m : ℝ) + 1))
          (2 * Real.pi / m - 2 * Real.pi / ((m : ℝ) + 1)) := by
        rw [max_eq_left hle]
      _ = GromovHausdorff.ghDist (UltrametricQuotient (RegularPolygon m))
          (UltrametricQuotient (RegularPolygon (m + 1))) := by
        rw [ghDist_ultrametricQuotient_regularPolygon_of_lt hm hlt, hcast_m1]
      _ ≤ GromovHausdorff.ghDist (RegularPolygon m) (RegularPolygon (m + 1)) :=
        ghDist_ultrametricQuotient_le (RegularPolygon m) (RegularPolygon (m + 1))

/-- For every $m \ge 2$, $d_{\mathrm{GH}}(P_m, P_{m+1}) = \pi / (m + 1)$. -/
theorem ghDist_regularPolygon_succ {m : ℕ} (hm : 2 ≤ m) :
    GromovHausdorff.ghDist (RegularPolygon m) (RegularPolygon (m + 1)) = Real.pi / (m + 1) := by
  rw [← polygonGHDist_def]
  exact polygonGHDist_succ hm

/-! ### 3. Theorem `\label{MainTh}`: Divisible Polygons $n \mid m$ -/

private lemma dist_polygonVertexInt_of_abs_sub_le {n : ℕ} [NeZero n] {a b : ℤ}
    (hab : |a - b| ≤ n) :
    dist (polygonVertexInt n a) (polygonVertexInt n b) =
      (2 * Real.pi / n) * min |(a : ℝ) - b| ((n : ℝ) - |(a : ℝ) - b|) := by
  rcases le_total a b with hle | hle
  · let d : ℕ := Int.toNat (b - a)
    have hd_cast : (d : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
    have hd_le : d ≤ n := by
      have h1 : b - a ≤ n := by rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hab; linarith
      omega
    have hb_eq : b = a + d := by omega
    rw [hb_eq, dist_polygonVertexInt_add_nat a hd_le]
    have habs : |(a : ℝ) - (a + (d : ℕ) : ℤ)| = (d : ℝ) := by
      push_cast
      rw [show (a : ℝ) - ((a : ℝ) + d) = -(d : ℝ) by ring, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg d)]
    rw [habs]
  · let d : ℕ := Int.toNat (a - b)
    have hd_cast : (d : ℤ) = a - b := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
    have hd_le : d ≤ n := by
      have h1 : a - b ≤ n := by rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hab; linarith
      omega
    have ha_eq : a = b + d := by omega
    rw [ha_eq, dist_comm, dist_polygonVertexInt_add_nat b hd_le]
    have habs : |((b + (d : ℕ) : ℤ) : ℝ) - b| = (d : ℝ) := by
      push_cast
      rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg d)]
    rw [habs]

/-- For all $2 \le n \le m$ with $n \mid m$, $p_{n, m} = \pi / n - \pi / m$. -/
theorem polygonGHDist_of_dvd {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) (hdvd : n ∣ m) :
    polygonGHDist n m = Real.pi / n - Real.pi / m := by
  obtain ⟨p, hm_eq⟩ := hdvd
  have hp_pos : 1 ≤ p := by
    by_contra! hp0
    have hp_zero : p = 0 := by omega
    rw [hp_zero, mul_zero] at hm_eq
    omega
  rcases eq_or_lt_of_le hp_pos with rfl | hp_gt
  · have hmn : m = n := by omega
    subst hmn
    rw [polygonGHDist_self, sub_self]
  · have hlt : n < m := by nlinarith
    let _ : NeZero n := ⟨by omega⟩
    let _ : NeZero m := ⟨by omega⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hp_real_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
    have hm_real : (m : ℝ) = (n : ℝ) * p := by exact_mod_cast hm_eq
    refine le_antisymm ?_ ?_
    · rw [polygonGHDist_def]
      let R : Set (RegularPolygon n × RegularPolygon m) := {uv | ∃ i k : ℕ,
        1 ≤ i ∧ i ≤ n ∧ k < p ∧ uv.1 = polygonVertexInt n i ∧
          uv.2 = polygonVertexInt m ((p * i : ℕ) - k)}
      have hR : Metric.IsCorrespondence R := by
        refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
        · let i₀ : Fin n := (polygonVertexEquivFin n).symm u
          have hu₀ : u = polygonVertexInt n i₀.val := by
            rw [← polygonVertexFin_eq_polygonVertexInt, ← polygonVertexEquivFin_apply,
              Equiv.apply_symm_apply]
          by_cases hi₀ : i₀.val = 0
          · refine ⟨polygonVertexInt m (p * n : ℕ), n, 0, by omega, le_rfl, by omega, ?_, by simp⟩
            rw [hu₀, hi₀, Nat.cast_zero, ← zero_add (n : ℤ), polygonVertexInt_add_natCast]
          · refine ⟨polygonVertexInt m (p * i₀.val : ℕ), i₀.val, 0, by omega, i₀.isLt.le,
              by omega, hu₀, by simp⟩
        · let j : Fin m := (polygonVertexEquivFin m).symm v
          have hv : v = polygonVertexInt m j.val := by
            rw [← polygonVertexFin_eq_polygonVertexInt, ← polygonVertexEquivFin_apply,
              Equiv.apply_symm_apply]
          by_cases hj0 : j.val = 0
          · refine ⟨polygonVertexInt n n, n, 0, by omega, le_rfl, by omega, rfl, ?_⟩
            simp only [hv, hj0, Nat.cast_zero, sub_zero, mul_comm p n, ← hm_eq]
            rw [← zero_add (m : ℤ), polygonVertexInt_add_natCast]
          · let q := j.val / p
            let r := j.val % p
            have hdiv : p * q + r = j.val := Nat.div_add_mod j.val p
            have hr_lt : r < p := Nat.mod_lt j.val hp_pos
            by_cases hr0 : r = 0
            · have hq1 : 1 ≤ q := by
                by_contra! hq0
                have hq_zero : q = 0 := Nat.lt_one_iff.mp hq0
                rw [hq_zero, hr0, mul_zero, add_zero] at hdiv
                exact hj0 hdiv.symm
              have hqn : q ≤ n := by
                have hlt_pq : p * q < p * n := by
                  have h1 : p * q = j.val := by rw [← hdiv, hr0, add_zero]
                  have h2 : j.val < p * n := by rw [mul_comm p n, ← hm_eq]; exact j.isLt
                  omega
                exact (Nat.lt_of_mul_lt_mul_left hlt_pq).le
              refine ⟨polygonVertexInt n q, q, 0, hq1, hqn, by omega, rfl, ?_⟩
              have hpq_eq : p * q = j.val := by rw [← hdiv, hr0, add_zero]
              simp only [Nat.cast_zero, sub_zero, hpq_eq, hv]
            · have hlt_pq : p * q < p * n := by
                have h1 : p * q ≤ j.val := by
                  rw [← hdiv]
                  exact Nat.le_add_right (p * q) r
                have h2 : j.val < p * n := by rw [mul_comm p n, ← hm_eq]; exact j.isLt
                omega
              have hq_lt : q < n := Nat.lt_of_mul_lt_mul_left hlt_pq
              have hqn : q + 1 ≤ n := Nat.succ_le_of_lt hq_lt
              have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
              have hk_lt : p - r < p := Nat.sub_lt hp_pos hr_pos
              refine ⟨polygonVertexInt n (q + 1), q + 1, p - r, Nat.succ_pos q, hqn, hk_lt, rfl, ?_⟩
              have heq_idx : ((p * (q + 1) : ℕ) : ℤ) - (p - r : ℕ) = (j.val : ℤ) := by
                have hr_le : r ≤ p := hr_lt.le
                have hdiv_z : (p : ℤ) * q + r = j.val := by exact_mod_cast hdiv
                push_cast [hr_le]
                linarith
              rw [heq_idx, hv]
      have hdis : Metric.distortion R ≤ 2 * (Real.pi / n - Real.pi / m) := by
        rw [Metric.distortion_def]
        refine ENNReal.toReal_le_of_le_ofReal ?_ (Metric.edistortion_le_iff.mpr ?_)
        · rw [hm_real]
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_gt
          have hle_np : (n : ℝ) ≤ (n : ℝ) * p := by nlinarith
          have hdiv_le : Real.pi / ((n : ℝ) * p) ≤ Real.pi / n :=
            div_le_div_of_nonneg_left Real.pi_pos.le hn_pos hle_np
          linarith
        · rintro ⟨_, _⟩ ⟨i₁, k₁, hi₁1, hi₁n, hk₁, rfl, rfl⟩
            ⟨_, _⟩ ⟨i₂, k₂, hi₂1, hi₂n, hk₂, rfl, rfl⟩
          rw [edist_dist, Real.dist_eq]
          have hu_dist : dist (polygonVertexInt n (i₁ : ℤ)) (polygonVertexInt n (i₂ : ℤ)) =
              (2 * Real.pi / n) * min |(i₁ : ℝ) - i₂| ((n : ℝ) - |(i₁ : ℝ) - i₂|) :=
            dist_polygonVertexInt_of_abs_sub_le (abs_le.mpr ⟨by omega, by omega⟩)
          let a₁ : ℤ := (p * i₁ : ℕ) - k₁
          let a₂ : ℤ := (p * i₂ : ℕ) - k₂
          have ha_abs : |a₁ - a₂| ≤ m := by
            dsimp only [a₁, a₂]
            have h1 : p * 1 ≤ p * i₁ := Nat.mul_le_mul_left p hi₁1
            have h2 : p * 1 ≤ p * i₂ := Nat.mul_le_mul_left p hi₂1
            have h3 : p * i₁ ≤ m := by rw [hm_eq, mul_comm]; exact Nat.mul_le_mul_right p hi₁n
            have h4 : p * i₂ ≤ m := by rw [hm_eq, mul_comm]; exact Nat.mul_le_mul_right p hi₂n
            exact abs_le.mpr ⟨by omega, by omega⟩
          have hv_dist : dist (polygonVertexInt m a₁) (polygonVertexInt m a₂) =
              (2 * Real.pi / m) * min |(a₁ : ℝ) - a₂| ((m : ℝ) - |(a₁ : ℝ) - a₂|) :=
            dist_polygonVertexInt_of_abs_sub_le ha_abs
          have hv_scaled : dist (polygonVertexInt m a₁) (polygonVertexInt m a₂) =
              (2 * Real.pi / n) *
                min |(i₁ : ℝ) - i₂ + ((k₂ : ℝ) - k₁) / p|
                  ((n : ℝ) - |(i₁ : ℝ) - i₂ + ((k₂ : ℝ) - k₁) / p|) := by
            rw [hv_dist, hm_real]
            have ha_eq : (a₁ : ℝ) - a₂ =
                (p : ℝ) * ((i₁ : ℝ) - i₂ + ((k₂ : ℝ) - k₁) / p) := by
              dsimp only [a₁, a₂]
              push_cast
              field_simp [hp_real_pos.ne']
              ring
            rw [ha_eq, abs_mul, abs_of_pos hp_real_pos]
            have hmul_min : min ((p : ℝ) * |(i₁ : ℝ) - i₂ + ((k₂ : ℝ) - k₁) / p|)
                ((n : ℝ) * p - p * |(i₁ : ℝ) - i₂ + ((k₂ : ℝ) - k₁) / p|) =
                (p : ℝ) * min |(i₁ : ℝ) - i₂ + ((k₂ : ℝ) - k₁) / p|
                  ((n : ℝ) - |(i₁ : ℝ) - i₂ + ((k₂ : ℝ) - k₁) / p|) := by
              rw [show (n : ℝ) * p - p * |(i₁ : ℝ) - i₂ + ((k₂ : ℝ) - k₁) / p| =
                p * ((n : ℝ) - |(i₁ : ℝ) - i₂ + ((k₂ : ℝ) - k₁) / p|) by ring]
              exact (mul_min_of_nonneg _ _ hp_real_pos.le).symm
            rw [hmul_min]
            field_simp [hn_pos.ne', hp_real_pos.ne']
          rw [hu_dist, hv_scaled, ← mul_sub, abs_mul,
            abs_of_pos (div_pos Real.two_pi_pos hn_pos)]
          have hlem := abs_min_sub_min_div_le hp_pos n i₁ i₂ k₂ k₁
          have hk_abs : |(k₂ : ℝ) - k₁| ≤ (p : ℝ) - 1 := by
            have h1_nat : (k₁ : ℝ) + 1 ≤ p := by exact_mod_cast hk₁
            have h2_nat : (k₂ : ℝ) + 1 ≤ p := by exact_mod_cast hk₂
            exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
          refine ENNReal.ofReal_le_ofReal ?_
          calc
            2 * Real.pi / n *
                |min |(i₁ : ℝ) - i₂| ((n : ℝ) - |(i₁ : ℝ) - i₂|) -
                  min |(i₁ : ℝ) - i₂ + ((k₂ : ℝ) - k₁) / p|
                    ((n : ℝ) - |(i₁ : ℝ) - i₂ + ((k₂ : ℝ) - k₁) / p|)|
              ≤ 2 * Real.pi / n * (|(k₂ : ℝ) - k₁| / p) := by
                gcongr
                simpa only [Int.cast_natCast] using hlem
            _ ≤ 2 * Real.pi / n * (((p : ℝ) - 1) / p) := by gcongr
            _ = 2 * (Real.pi / n - Real.pi / m) := by
              rw [hm_real]
              field_simp [hn_pos.ne', hp_real_pos.ne']
      calc
        GromovHausdorff.ghDist (RegularPolygon n) (RegularPolygon m)
          ≤ (1 / 2) * Metric.distortion R := ghDist_le_of_isCorrespondence hR
        _ ≤ (1 / 2) * (2 * (Real.pi / n - Real.pi / m)) := by gcongr
        _ = Real.pi / n - Real.pi / m := by ring
    · rw [polygonGHDist_def]
      calc
        Real.pi / n - Real.pi / m = (1 / 2) * (2 * Real.pi / n - 2 * Real.pi / m) := by ring
        _ ≤ (1 / 2) * max (2 * Real.pi / m) (2 * Real.pi / n - 2 * Real.pi / m) := by
          gcongr
          exact le_max_right _ _
        _ = GromovHausdorff.ghDist (UltrametricQuotient (RegularPolygon n))
            (UltrametricQuotient (RegularPolygon m)) :=
          (ghDist_ultrametricQuotient_regularPolygon_of_lt hn hlt).symm
        _ ≤ GromovHausdorff.ghDist (RegularPolygon n) (RegularPolygon m) :=
          ghDist_ultrametricQuotient_le (RegularPolygon n) (RegularPolygon m)

/-! ### 4. Complete Formula for $p_{2, m}$ -/

/-- Even case of the $2$-gon theorem: for even $m \ge 2$, $p_{2, m} = \pi / 2 - \pi / m$. -/
theorem polygonGHDist_two_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    polygonGHDist 2 m = Real.pi / 2 - Real.pi / m :=
  polygonGHDist_of_dvd le_rfl hm (even_iff_two_dvd.mp heven)

/-- Odd case of the $2$-gon theorem: for odd $m \ge 2$, $p_{2, m} = \pi / 2 - \pi / (2m)$. -/
theorem polygonGHDist_two_of_odd {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) :
    polygonGHDist 2 m = Real.pi / 2 - Real.pi / (2 * m) := by
  have hm3 : 3 ≤ m := by
    by_contra! hlt
    have hm2 : m = 2 := by omega
    subst hm2
    exact (by decide : ¬ Odd 2) hodd
  let _ : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let _ : NeZero (NNReal.mk Real.pi Real.pi_pos.le) :=
    ⟨fun h ↦ Real.pi_pos.ne' (congrArg NNReal.toReal h)⟩
  have hcard : (2 : Cardinal) ≤ #(RegularPolygon m) := by
    rw [card_regularPolygon_eq]
    exact_mod_cast hm
  have htwo := two_mul_ghDist_metricSimplexOn_fin (X := RegularPolygon m) (n := 2)
    le_rfl hcard (NNReal.mk Real.pi Real.pi_pos.le)
  rw [polygonGHDist_def, ghDist_isometryEquiv_left regularPolygonTwoIsometryEquivSimplex]
  suffices h2 : 2 * GromovHausdorff.ghDist
      (MetricSimplexOn (NNReal.mk Real.pi Real.pi_pos.le) (Fin 2)) (RegularPolygon m) =
      Real.pi - Real.pi / m by
    have hpi : Real.pi / 2 - Real.pi / (2 * (m : ℝ)) = (Real.pi - Real.pi / m) / 2 := by ring
    rw [hpi]
    linarith
  rw [htwo]
  let Φ : Set (Set (RegularPolygon m)) → ℝ := fun D ↦
    max (partitionDiam D)
      (max ((NNReal.mk Real.pi Real.pi_pos.le : ℝ) - partitionAlpha D)
        (Metric.diam (Set.univ : Set (RegularPolygon m)) -
          (NNReal.mk Real.pi Real.pi_pos.le : ℝ)))
  refine le_antisymm ?_ ?_
  · rcases hodd with ⟨k, hm_eq⟩
    have hodd' : Odd m := ⟨k, hm_eq⟩
    have hk1 : 1 ≤ k := by omega
    let X₁ : Set (RegularPolygon m) :=
      Set.range fun j : Fin (k + 1) ↦ polygonVertexInt m j.val
    let X₂ : Set (RegularPolygon m) :=
      Set.range fun j : Fin ((k - 1) + 1) ↦ polygonVertexInt m ((k + 1 : ℕ) + j.val)
    have hX₁_ne : X₁.Nonempty := ⟨polygonVertexInt m 0, ⟨0, by omega⟩, by simp⟩
    have hX₂_ne : X₂.Nonempty := ⟨polygonVertexInt m (k + 1 : ℕ), ⟨0, by omega⟩, by simp⟩
    have hdisj : Disjoint X₁ X₂ := by
      rw [Set.disjoint_iff]
      rintro _ ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      have hi_eq : polygonVertexInt m i.val = polygonVertexFin m ⟨i.val, by omega⟩ :=
        polygonVertexInt_nat_of_lt (by omega)
      have hj_eq : polygonVertexInt m ((k + 1 : ℕ) + j.val) =
          polygonVertexFin m ⟨(k + 1) + j.val, by omega⟩ := by
        rw [← Nat.cast_add]
        exact polygonVertexInt_nat_of_lt (by omega)
      have hij : (⟨i.val, by omega⟩ : Fin m) = ⟨(k + 1) + j.val, by omega⟩ :=
        polygonVertexFin_injective m (hi_eq.symm.trans (hi.trans hj.symm |>.trans hj_eq))
      have hij_val := congrArg Fin.val hij
      dsimp only at hij_val
      omega
    have hcov : X₁ ∪ X₂ = Set.univ := by
      ext u
      refine ⟨fun _ ↦ Set.mem_univ u, fun _ ↦ ?_⟩
      let i : Fin m := (polygonVertexEquivFin m).symm u
      have hu : u = polygonVertexInt m i.val := by
        rw [← polygonVertexFin_eq_polygonVertexInt, ← polygonVertexEquivFin_apply,
          Equiv.apply_symm_apply]
      by_cases hik : i.val < k + 1
      · exact Or.inl ⟨⟨i.val, hik⟩, hu.symm⟩
      · have hlt2 : i.val - (k + 1) < (k - 1) + 1 := by omega
        refine Or.inr ⟨⟨i.val - (k + 1), hlt2⟩, ?_⟩
        refine Eq.trans ?_ hu.symm
        dsimp only
        congr 1
        have hi_ge : k + 1 ≤ i.val := Nat.le_of_not_lt hik
        rw [Nat.cast_sub hi_ge]
        push_cast
        ring
    let D₀ : Set (Set (RegularPolygon m)) := {X₁, X₂}
    have hD₀ : D₀ ∈ finPartitions 2 (RegularPolygon m) :=
      mem_finPartitions_two_of_cover hX₁_ne hX₂_ne hdisj hcov
    have hk_target : (k : ℝ) * (2 * Real.pi / m) = Real.pi - Real.pi / m := by
      have hm_cast : (m : ℝ) = 2 * (k : ℝ) + 1 := by rw [hm_eq]; push_cast; ring
      field_simp [hm_pos.ne']
      linarith [hm_cast]
    have hdiam₁ : Metric.diam X₁ ≤ Real.pi - Real.pi / m := by
      have h := diam_range_polygonVertexInt_fin (m := m) (k := k) (by omega) 0
      simpa only [Int.cast_zero, zero_add] using (h.trans hk_target).le
    have hdiam₂ : Metric.diam X₂ ≤ Real.pi - Real.pi / m := by
      have h := diam_range_polygonVertexInt_fin (m := m) (k := k - 1) (by omega) (k + 1 : ℕ)
      have hle : ((k - 1 : ℕ) : ℝ) * (2 * Real.pi / m) ≤ (k : ℝ) * (2 * Real.pi / m) := by
        gcongr
        exact Nat.cast_le.mpr (Nat.sub_le k 1)
      simpa only [X₂] using h.le.trans (hle.trans hk_target.le)
    have hpdiam : partitionDiam D₀ ≤ Real.pi - Real.pi / m := by
      rw [partitionDiam_le_iff ⟨X₁, Set.mem_insert _ _⟩]
      rintro A (rfl | rfl)
      · exact hdiam₁
      · exact hdiam₂
    have hX₁₂_ne : X₁ ≠ X₂ := fun h ↦ by
      obtain ⟨x, hx⟩ := hX₁_ne
      exact hdisj.le_bot ⟨hx, h ▸ hx⟩
    have halpha : 2 * Real.pi / m ≤ partitionAlpha D₀ := by
      rw [le_partitionAlpha_iff ⟨X₁, Set.mem_insert _ _, X₂,
        Set.mem_insert_of_mem _ (Set.mem_singleton _), hX₁₂_ne⟩]
      rintro A (rfl | rfl) B (rfl | rfl) hAB
      · exact False.elim (hAB rfl)
      · rw [le_setPairDist_iff hX₁_ne hX₂_ne]
        intro x hx y hy
        have hxy : x ≠ y := fun h ↦ hdisj.le_bot ⟨hx, h ▸ hy⟩
        exact two_pi_div_le_dist_of_ne hm hxy
      · rw [le_setPairDist_iff hX₂_ne hX₁_ne]
        intro x hx y hy
        have hxy : x ≠ y := fun h ↦ hdisj.le_bot ⟨h ▸ hy, hx⟩
        exact two_pi_div_le_dist_of_ne hm hxy
      · exact False.elim (hAB rfl)
    have halpha_le : (NNReal.mk Real.pi Real.pi_pos.le : ℝ) - partitionAlpha D₀ ≤
        Real.pi - Real.pi / m := by
      change Real.pi - partitionAlpha D₀ ≤ Real.pi - Real.pi / m
      have hdiv_le : Real.pi / m ≤ 2 * Real.pi / m :=
        div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hm_pos.le
      linarith
    have hdiam_univ : Metric.diam (Set.univ : Set (RegularPolygon m)) -
        (NNReal.mk Real.pi Real.pi_pos.le : ℝ) ≤ Real.pi - Real.pi / m := by
      rw [diam_regularPolygon_odd hm3 hodd']
      change (Real.pi - Real.pi / m) - Real.pi ≤ Real.pi - Real.pi / m
      linarith [Real.pi_pos]
    have hbdd : BddBelow (Φ '' finPartitions 2 (RegularPolygon m)) :=
      ⟨0, by rintro _ ⟨D, -, rfl⟩; exact (partitionDiam_nonneg D).trans (le_max_left _ _)⟩
    exact (csInf_le hbdd ⟨D₀, hD₀, rfl⟩).trans
      (max_le hpdiam (max_le halpha_le hdiam_univ))
  · refine le_csInf ((cardPartitions_nonempty (Nat.cast_le.mpr le_rfl) hcard).image Φ) ?_
    rintro _ ⟨D, hD, rfl⟩
    obtain ⟨X₁, X₂, hX₁, hX₂, _, hX₁_ne, hX₂_ne, hdisj, hcov⟩ :=
      eq_pair_of_mem_finPartitions_two hD
    have hmax := le_max_diam_of_cover_regularPolygon_odd hm3 hodd hX₁_ne hX₂_ne hdisj hcov
    exact hmax.trans ((max_le (diam_le_partitionDiam hX₁) (diam_le_partitionDiam hX₂)).trans
      (le_max_left _ _))

/-- Complete $2$-gon formula: for all $m \ge 2$, $p_{2, m} = \pi / 2 - \pi / (2m)$ if $m$ is odd
and $p_{2, m} = \pi / 2 - \pi / m$ if $m$ is even. -/
theorem polygonGHDist_two {m : ℕ} (hm : 2 ≤ m) :
    polygonGHDist 2 m =
      if Odd m then Real.pi / 2 - Real.pi / (2 * m)
      else Real.pi / 2 - Real.pi / m := by
  split_ifs with hodd
  · exact polygonGHDist_two_of_odd hm hodd
  · exact polygonGHDist_two_of_even hm (Nat.not_odd_iff_even.mp hodd)

/-! ### 5. Complete Formula for $p_{3, m}$ -/

private lemma diam_eq_nat_mul_regularPolygon {m : ℕ} [NeZero m]
    {Y : Set (RegularPolygon m)} (hY : Y.Nonempty) :
    ∃ s : ℕ, Metric.diam Y = (s : ℝ) * (2 * Real.pi / m) := by
  classical
  have hfin : (Y.toFinset ×ˢ Y.toFinset).Nonempty := by
    have hYf : Y.toFinset.Nonempty := Set.toFinset_nonempty.mpr hY
    exact hYf.product hYf
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (Y.toFinset ×ˢ Y.toFinset)
    (fun q : RegularPolygon m × RegularPolygon m ↦ dist q.1 q.2) hfin
  rw [Finset.mem_product, Set.mem_toFinset, Set.mem_toFinset] at hp
  have hdiam : Metric.diam Y = dist p.1 p.2 := by
    refine le_antisymm ?_ (Metric.dist_le_diam_of_mem Y.toFinite.isBounded hp.1 hp.2)
    refine Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy ↦ ?_
    exact hmax (x, y) (Finset.mem_product.mpr ⟨Set.mem_toFinset.mpr hx, Set.mem_toFinset.mpr hy⟩)
  obtain ⟨_, s, _, _, hdist⟩ := exists_polygonVertexInt_arc p.1 p.2
  exact ⟨s, hdiam.trans hdist⟩

private lemma two_mul_polygonGHDist_three_of_five_le {m : ℕ} (hm : 5 ≤ m) (hmod : m % 3 ≠ 0) :
    2 * polygonGHDist 3 m = ((m / 3 : ℕ) : ℝ) * (2 * Real.pi / m) := by
  let _ : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hstep_pos : 0 < 2 * Real.pi / m := div_pos Real.two_pi_pos hm_pos
  have hcard : (3 : Cardinal) ≤ #(RegularPolygon m) := by
    rw [card_regularPolygon_eq]
    exact_mod_cast (by omega : 3 ≤ m)
  have htwo := two_mul_ghDist_metricSimplexOn_fin (X := RegularPolygon m) (n := 3)
    (by decide) hcard (twoPiDivNNReal 3)
  rw [polygonGHDist_def, ghDist_isometryEquiv_left regularPolygonThreeIsometryEquivSimplex, htwo]
  let Φ : Set (Set (RegularPolygon m)) → ℝ := fun D ↦
    max (partitionDiam D)
      (max ((twoPiDivNNReal 3 : ℝ) - partitionAlpha D)
        (Metric.diam (Set.univ : Set (RegularPolygon m)) - (twoPiDivNNReal 3 : ℝ)))
  let q : ℕ := m / 3
  let r : ℕ := m % 3
  have hqr : 3 * q + r = m := by omega
  have hr_bounds : r = 1 ∨ r = 2 := by omega
  have hq_pos : 1 ≤ q := by omega
  refine le_antisymm ?_ ?_
  · let k₁ : ℕ := q - 1
    let k₂ : ℕ := q + r - 2
    let k₃ : ℕ := q
    have hk₁_succ : k₁ + 1 = q := by omega
    have hk₂_succ : k₂ + 1 = q + r - 1 := by omega
    have hk₃_succ : k₃ + 1 = q + 1 := rfl
    have hb_eq : q + (k₂ + 1) = 2 * q + r - 1 := by omega
    have hsum_m : (k₁ + 1) + (k₂ + 1) + (k₃ + 1) = m := by omega
    let X₁ : Set (RegularPolygon m) :=
      Set.range fun j : Fin (k₁ + 1) ↦ polygonVertexInt m j.val
    let X₂ : Set (RegularPolygon m) :=
      Set.range fun j : Fin (k₂ + 1) ↦ polygonVertexInt m ((q : ℤ) + j.val)
    let X₃ : Set (RegularPolygon m) :=
      Set.range fun j : Fin (k₃ + 1) ↦ polygonVertexInt m ((2 * q + r - 1 : ℕ) + j.val)
    have hX₁_ne : X₁.Nonempty := ⟨polygonVertexInt m 0, ⟨0, by omega⟩, by simp⟩
    have hX₂_ne : X₂.Nonempty := ⟨polygonVertexInt m q, ⟨0, by omega⟩, by simp⟩
    have hX₃_ne : X₃.Nonempty := ⟨polygonVertexInt m (2 * q + r - 1 : ℕ), ⟨0, by omega⟩, by simp⟩
    have h12 : Disjoint X₁ X₂ := by
      rw [Set.disjoint_iff]
      rintro _ ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      have hi_eq : polygonVertexInt m i.val = polygonVertexFin m ⟨i.val, by omega⟩ :=
        polygonVertexInt_nat_of_lt (by omega)
      have hj_eq : polygonVertexInt m ((q : ℤ) + j.val) =
          polygonVertexFin m ⟨q + j.val, by omega⟩ := by
        rw [← Nat.cast_add]
        exact polygonVertexInt_nat_of_lt (by omega)
      have hij := congrArg Fin.val (polygonVertexFin_injective m
        (hi_eq.symm.trans (hi.trans hj.symm |>.trans hj_eq)))
      dsimp only at hij
      omega
    have h13 : Disjoint X₁ X₃ := by
      rw [Set.disjoint_iff]
      rintro _ ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      have hi_eq : polygonVertexInt m i.val = polygonVertexFin m ⟨i.val, by omega⟩ :=
        polygonVertexInt_nat_of_lt (by omega)
      have hj_eq : polygonVertexInt m ((2 * q + r - 1 : ℕ) + j.val) =
          polygonVertexFin m ⟨(2 * q + r - 1) + j.val, by omega⟩ := by
        rw [← Nat.cast_add]
        exact polygonVertexInt_nat_of_lt (by omega)
      have hij := congrArg Fin.val (polygonVertexFin_injective m
        (hi_eq.symm.trans (hi.trans hj.symm |>.trans hj_eq)))
      dsimp only at hij
      omega
    have h23 : Disjoint X₂ X₃ := by
      rw [Set.disjoint_iff]
      rintro _ ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      have hi_eq : polygonVertexInt m ((q : ℤ) + i.val) =
          polygonVertexFin m ⟨q + i.val, by omega⟩ := by
        rw [← Nat.cast_add]
        exact polygonVertexInt_nat_of_lt (by omega)
      have hj_eq : polygonVertexInt m ((2 * q + r - 1 : ℕ) + j.val) =
          polygonVertexFin m ⟨(2 * q + r - 1) + j.val, by omega⟩ := by
        rw [← Nat.cast_add]
        exact polygonVertexInt_nat_of_lt (by omega)
      have hij := congrArg Fin.val (polygonVertexFin_injective m
        (hi_eq.symm.trans (hi.trans hj.symm |>.trans hj_eq)))
      dsimp only at hij
      omega
    have hcov : X₁ ∪ X₂ ∪ X₃ = Set.univ := by
      ext u
      refine ⟨fun _ ↦ Set.mem_univ u, fun _ ↦ ?_⟩
      let i : Fin m := (polygonVertexEquivFin m).symm u
      have hu : u = polygonVertexInt m i.val := by
        rw [← polygonVertexFin_eq_polygonVertexInt, ← polygonVertexEquivFin_apply,
          Equiv.apply_symm_apply]
      by_cases hi1 : i.val < q
      · exact Or.inl (Or.inl ⟨⟨i.val, by omega⟩, hu.symm⟩)
      · by_cases hi2 : i.val < 2 * q + r - 1
        · have hlt2 : i.val - q < k₂ + 1 := by
            dsimp only [k₂]
            omega
          refine Or.inl (Or.inr ⟨⟨i.val - q, hlt2⟩, ?_⟩)
          refine Eq.trans ?_ hu.symm
          dsimp only
          congr 1
          have hi_ge : q ≤ i.val := Nat.le_of_not_lt hi1
          rw [Nat.cast_sub hi_ge]
          ring
        · have hlt3 : i.val - (2 * q + r - 1) < k₃ + 1 := by
            dsimp only [k₃]
            omega
          refine Or.inr ⟨⟨i.val - (2 * q + r - 1), hlt3⟩, ?_⟩
          refine Eq.trans ?_ hu.symm
          dsimp only
          congr 1
          have hi_ge : 2 * q + r - 1 ≤ i.val := Nat.le_of_not_lt hi2
          have h1 : 1 ≤ 2 * q + r := by omega
          rw [Nat.cast_sub hi_ge, Nat.cast_sub h1]
          push_cast
          ring
    let D₀ : Set (Set (RegularPolygon m)) := {X₁, X₂, X₃}
    have hD₀ : D₀ ∈ finPartitions 3 (RegularPolygon m) :=
      mem_finPartitions_three_of_cover hX₁_ne hX₂_ne hX₃_ne h12 h13 h23 hcov
    have hdiam₁ : Metric.diam X₁ ≤ (q : ℝ) * (2 * Real.pi / m) := by
      have h := diam_range_polygonVertexInt_fin (m := m) (k := k₁) (by omega) 0
      have hle : (k₁ : ℝ) ≤ q := by exact_mod_cast (by omega : k₁ ≤ q)
      simpa only [X₁, Int.cast_zero, zero_add] using
        h.le.trans (mul_le_mul_of_nonneg_right hle hstep_pos.le)
    have hdiam₂ : Metric.diam X₂ ≤ (q : ℝ) * (2 * Real.pi / m) := by
      have h := diam_range_polygonVertexInt_fin (m := m) (k := k₂) (by omega) q
      have hle : (k₂ : ℝ) ≤ q := by exact_mod_cast (by omega : k₂ ≤ q)
      simpa only [X₂] using h.le.trans (mul_le_mul_of_nonneg_right hle hstep_pos.le)
    have hdiam₃ : Metric.diam X₃ ≤ (q : ℝ) * (2 * Real.pi / m) := by
      have h := diam_range_polygonVertexInt_fin (m := m) (k := k₃) (by omega) (2 * q + r - 1 : ℕ)
      simpa only [X₃] using h.le
    have hpdiam : partitionDiam D₀ ≤ (q : ℝ) * (2 * Real.pi / m) := by
      rw [partitionDiam_le_iff ⟨X₁, Set.mem_insert _ _⟩]
      rintro A (rfl | rfl | rfl)
      · exact hdiam₁
      · exact hdiam₂
      · exact hdiam₃
    have hne12 : X₁ ≠ X₂ := fun h ↦ by obtain ⟨x, hx⟩ := hX₁_ne; exact h12.le_bot ⟨hx, h ▸ hx⟩
    have halpha : 2 * Real.pi / m ≤ partitionAlpha D₀ := by
      rw [le_partitionAlpha_iff ⟨X₁, Set.mem_insert _ _, X₂,
        Set.mem_insert_of_mem _ (Set.mem_insert _ _), hne12⟩]
      have hpair_dist : ∀ {A B : Set (RegularPolygon m)},
          A.Nonempty → B.Nonempty → Disjoint A B → 2 * Real.pi / m ≤ setPairDist A B := by
        intro A B hA hB hAB
        rw [le_setPairDist_iff hA hB]
        intro x hx y hy
        exact two_pi_div_le_dist_of_ne (by omega) (fun h ↦ hAB.le_bot ⟨hx, h ▸ hy⟩)
      rintro A (rfl | rfl | rfl) B (rfl | rfl | rfl) hAB
      · exact False.elim (hAB rfl)
      · exact hpair_dist hX₁_ne hX₂_ne h12
      · exact hpair_dist hX₁_ne hX₃_ne h13
      · exact hpair_dist hX₂_ne hX₁_ne h12.symm
      · exact False.elim (hAB rfl)
      · exact hpair_dist hX₂_ne hX₃_ne h23
      · exact hpair_dist hX₃_ne hX₁_ne h13.symm
      · exact hpair_dist hX₃_ne hX₂_ne h23.symm
      · exact False.elim (hAB rfl)
    have halpha_le : (twoPiDivNNReal 3 : ℝ) - partitionAlpha D₀ ≤ (q : ℝ) * (2 * Real.pi / m) := by
      rw [coe_twoPiDivNNReal, Nat.cast_ofNat]
      have hm_cast : (m : ℝ) = 3 * (q : ℝ) + r := by exact_mod_cast hqr.symm
      have hr_cast : (r : ℝ) ≤ 2 := by exact_mod_cast (by omega : r ≤ 2)
      have hdiff : 2 * Real.pi / 3 - 2 * Real.pi / m ≤ (q : ℝ) * (2 * Real.pi / m) := by
        rw [← sub_nonneg]
        have heq : (q : ℝ) * (2 * Real.pi / m) - (2 * Real.pi / 3 - 2 * Real.pi / m) =
            (2 * Real.pi / (3 * m)) * (3 - r) := by
          field_simp [hm_pos.ne']
          linarith [hm_cast]
        rw [heq]
        exact mul_nonneg (by positivity) (by linarith)
      linarith
    have hdiam_univ : Metric.diam (Set.univ : Set (RegularPolygon m)) - (twoPiDivNNReal 3 : ℝ) ≤
        (q : ℝ) * (2 * Real.pi / m) := by
      rw [coe_twoPiDivNNReal, Nat.cast_ofNat]
      rcases eq_or_lt_of_le hm with rfl | hm6
      · rw [diam_regularPolygon_odd (by decide) ⟨2, rfl⟩]
        have hq5 : (q : ℝ) = 1 := by norm_num [q]
        rw [hq5]
        norm_num
        linarith [Real.pi_pos]
      · have hq2 : 2 ≤ q := by omega
        have hq_real : (2 : ℝ) ≤ q := by exact_mod_cast hq2
        have hm_cast : (m : ℝ) = 3 * (q : ℝ) + r := by exact_mod_cast hqr.symm
        have hr_cast : (r : ℝ) ≤ 2 := by exact_mod_cast (by omega : r ≤ 2)
        have hle_pi := diam_regularPolygon_le_pi m
        have hpi3 : Real.pi / 3 ≤ (q : ℝ) * (2 * Real.pi / m) := by
          rw [← sub_nonneg]
          have heq : (q : ℝ) * (2 * Real.pi / m) - Real.pi / 3 =
              (Real.pi / (3 * m)) * (3 * (q : ℝ) - r) := by
            field_simp [hm_pos.ne']
            linarith [hm_cast]
          rw [heq]
          exact mul_nonneg (by positivity) (by linarith)
        linarith
    have hbdd : BddBelow (Φ '' finPartitions 3 (RegularPolygon m)) :=
      ⟨0, by rintro _ ⟨D, -, rfl⟩; exact (partitionDiam_nonneg D).trans (le_max_left _ _)⟩
    exact (csInf_le hbdd ⟨D₀, hD₀, rfl⟩).trans
      (max_le hpdiam (max_le halpha_le hdiam_univ))
  · refine le_csInf ((cardPartitions_nonempty (Nat.cast_le.mpr (by decide)) hcard).image Φ) ?_
    rintro _ ⟨D, hD, rfl⟩
    suffices hdiamD : (q : ℝ) * (2 * Real.pi / m) ≤ partitionDiam D by
      exact hdiamD.trans (le_max_left _ _)
    by_contra! hlt
    have hD_fin : D.Finite := Set.toFinite D
    have hY_card : ∀ Y ∈ D, Y.ncard ≤ q := by
      intro Y hY
      have hY_ne : Y.Nonempty := Setoid.nonempty_of_mem_partition hD.1 hY
      obtain ⟨s, hs⟩ := diam_eq_nat_mul_regularPolygon hY_ne
      have hs_lt : s < q := by
        have h1 : (s : ℝ) * (2 * Real.pi / m) < (q : ℝ) * (2 * Real.pi / m) :=
          hs ▸ (diam_le_partitionDiam hY).trans_lt hlt
        exact_mod_cast lt_of_mul_lt_mul_right h1 hstep_pos.le
      have h3k : 3 * (q - 1) < m := by omega
      have hdiam_Y : Metric.diam Y ≤ ((q - 1 : ℕ) : ℝ) * (2 * Real.pi / m) := by
        rw [hs]
        gcongr
        exact_mod_cast (by omega : s ≤ q - 1)
      exact (ncard_le_succ_of_diam_le_regularPolygon h3k hY_ne hdiam_Y).trans (by omega)
    classical
    have hD_toFinset_card : hD_fin.toFinset.card = 3 := by
      have he : D ≃ Fin 3 :=
        Classical.choice (Cardinal.eq.mp (hD.2.trans (Cardinal.mk_fin 3).symm))
      have hcard_nat : Nat.card D = 3 := by rw [Nat.card_congr he, Nat.card_fin]
      rw [← hD_fin.coe_toFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hcard_nat
      exact hcard_nat
    have huniv_eq : (Finset.univ : Finset (RegularPolygon m)) =
        hD_fin.toFinset.biUnion (fun Y ↦ Y.toFinset) := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_toFinset,
        true_iff]
      obtain ⟨Y, ⟨hYD, hxY⟩, -⟩ := hD.1.2 x
      exact ⟨Y, hYD, hxY⟩
    have hdisj_fin : (hD_fin.toFinset : Set (Set (RegularPolygon m))).PairwiseDisjoint
        (fun Y ↦ Y.toFinset) := by
      intro A hA B hB hAB
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rw [Set.mem_toFinset] at hxA hxB
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hA hB
      obtain ⟨C, -, huniq⟩ := hD.1.2 x
      exact hAB ((huniq A ⟨hA, hxA⟩).trans (huniq B ⟨hB, hxB⟩).symm)
    have hm_le : m ≤ 3 * q := by
      calc
        m = Fintype.card (RegularPolygon m) := (fintypeCard_regularPolygon m).symm
        _ = (Finset.univ : Finset (RegularPolygon m)).card := rfl
        _ = ∑ Y ∈ hD_fin.toFinset, Y.toFinset.card := by
          rw [huniv_eq, Finset.card_biUnion hdisj_fin]
        _ = ∑ Y ∈ hD_fin.toFinset, Y.ncard := by
          refine Finset.sum_congr rfl fun Y _ ↦ ?_
          rw [← Set.ncard_coe_finset Y.toFinset, Set.coe_toFinset]
        _ ≤ ∑ _ ∈ hD_fin.toFinset, q := by
          refine Finset.sum_le_sum fun Y hY ↦ hY_card Y (hD_fin.mem_toFinset.mp hY)
        _ = hD_fin.toFinset.card * q := by rw [Finset.sum_const, smul_eq_mul]
        _ = 3 * q := by rw [hD_toFinset_card]
    omega

/-- Divisible case of the $3$-gon theorem: for $3 \le m$ with $3 \mid m$,
$p_{3, m} = \pi / 3 - \pi / m$. -/
theorem polygonGHDist_three_of_dvd {m : ℕ} (hm : 3 ≤ m) (hdvd : 3 ∣ m) :
    polygonGHDist 3 m = Real.pi / 3 - Real.pi / m :=
  polygonGHDist_of_dvd (by decide) hm hdvd

/-- Remainder-$1$ case of the $3$-gon theorem: for $3 \le m$ with $m \equiv 1 \pmod 3$,
$p_{3, m} = \pi / 3 - \pi / (3m)$. -/
theorem polygonGHDist_three_of_mod_eq_one {m : ℕ} (hm : 3 ≤ m) (hmod : m % 3 = 1) :
    polygonGHDist 3 m = Real.pi / 3 - Real.pi / (3 * m) := by
  by_cases hm4 : m = 4
  · subst hm4
    rw [polygonGHDist_succ (by decide : 2 ≤ 3)]
    norm_num
    ring
  · have hm5 : 5 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := by
      have : (5 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm5
      linarith
    have h2 := two_mul_polygonGHDist_three_of_five_le hm5 (by omega)
    have hqr : 3 * (m / 3) + 1 = m := by omega
    have hqr_real : 3 * ((m / 3 : ℕ) : ℝ) + 1 = m := by exact_mod_cast hqr
    have heq : ((m / 3 : ℕ) : ℝ) * (2 * Real.pi / m) = 2 * (Real.pi / 3 - Real.pi / (3 * m)) := by
      field_simp [hm_pos.ne']
      linarith [hqr_real]
    linarith

/-- Remainder-$2$ case of the $3$-gon theorem: for $3 \le m$ with $m \equiv 2 \pmod 3$,
$p_{3, m} = \pi / 3 - 2\pi / (3m)$. -/
theorem polygonGHDist_three_of_mod_eq_two {m : ℕ} (hm : 3 ≤ m) (hmod : m % 3 = 2) :
    polygonGHDist 3 m = Real.pi / 3 - 2 * Real.pi / (3 * m) := by
  have hm5 : 5 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by
    have : (5 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm5
    linarith
  have h2 := two_mul_polygonGHDist_three_of_five_le hm5 (by omega)
  have hqr : 3 * (m / 3) + 2 = m := by omega
  have hqr_real : 3 * ((m / 3 : ℕ) : ℝ) + 2 = m := by exact_mod_cast hqr
  have heq : ((m / 3 : ℕ) : ℝ) * (2 * Real.pi / m) =
      2 * (Real.pi / 3 - 2 * Real.pi / (3 * m)) := by
    field_simp [hm_pos.ne']
    linarith [hqr_real]
  linarith

/-- Complete $3$-gon formula: for all $m \ge 3$, $p_{3, m} = \pi / 3 - \pi / m$ when $3 \mid m$,
and $p_{3, m} = \pi / 3 - (m \bmod 3)\pi / (3m)$ otherwise. -/
theorem polygonGHDist_three {m : ℕ} (hm : 3 ≤ m) :
    polygonGHDist 3 m =
      if m % 3 = 0 then Real.pi / 3 - Real.pi / m
      else Real.pi / 3 - ((m % 3 : ℕ) : ℝ) * Real.pi / (3 * m) := by
  split_ifs with h0
  · exact polygonGHDist_three_of_dvd hm (Nat.dvd_of_mod_eq_zero h0)
  · have hmod : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hmod with h1 | h2
    · rw [polygonGHDist_three_of_mod_eq_one hm h1, h1, Nat.cast_one, one_mul]
    · rw [polygonGHDist_three_of_mod_eq_two hm h2, h2, Nat.cast_ofNat]

/-! ### 6. Concrete Non-Degenerate Intended-Domain Benchmarks -/

/-- Benchmark: $p_{2, 3} = \pi / 3$. -/
theorem polygonGHDist_two_three : polygonGHDist 2 3 = Real.pi / 3 := by
  rw [polygonGHDist_succ (by decide)]
  norm_num

/-- Benchmark: $p_{2, 4} = \pi / 4$. -/
theorem polygonGHDist_two_four : polygonGHDist 2 4 = Real.pi / 4 := by
  rw [polygonGHDist_two_of_even (by decide) ⟨2, rfl⟩]
  norm_num
  ring

/-- Benchmark: $p_{3, 5} = \pi / 5$. -/
theorem polygonGHDist_three_five : polygonGHDist 3 5 = Real.pi / 5 := by
  rw [polygonGHDist_three_of_mod_eq_two (by decide) (by decide)]
  norm_num
  ring

/-- Benchmark: $p_{3, 6} = \pi / 6$. -/
theorem polygonGHDist_three_six : polygonGHDist 3 6 = Real.pi / 6 := by
  rw [polygonGHDist_three_of_dvd (by decide) ⟨2, rfl⟩]
  norm_num
  ring

/-- Benchmark: $p_{4, 12} = \pi / 6$. -/
theorem polygonGHDist_four_twelve : polygonGHDist 4 12 = Real.pi / 6 := by
  rw [polygonGHDist_of_dvd (by decide) (by decide) ⟨3, rfl⟩]
  norm_num
  ring

end Papers.arxiv_2210_09971
