module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Porras, Concepción Domínguez, Juan
   M. Morales, Salvador Pineda, "Tight and Compact Sample Average Approximation for Joint
   Chance-constrained Problems with Applications to Optimal Power Flow", arXiv:2205.03370,
   https://arxiv.org/abs/2205.03370. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2205_03370.LowerHullCuts

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Lower-Hull Valid Inequalities, `TS+V(κ)` Coupling, and Theorem 2.6 Strength

This module formalizes the second half of Subsection 2.2, the `TS+V(κ)` coupling from Subsection
2.1 and Section 4, Theorem 2.6, and Corollary A.12 (`\ref{cor:clausuramedianteVVII}`) of Porras,
Domínguez, Morales, and Pineda (`arXiv:2205.03370`, `arXiv.tex`, lines 248, 313–324, 349–372,
646, and 924).

## Main declarations

- `RankOneJCCPProblem.rowRiderHullVertices`, `RankOneJCCPProblem.SatisfiesLowerHullCuts`,
  `RankOneJCCPProblem.lowerHullValidRegion`: linear valid inequalities extracted from the lower
  hull of the `(p + 1)`-upper envelope of row `j`, and their validity for single-row and joint
  MIPs (Corollary 2.5, `\ref{cor:VVIIconvexificadas}`, `\eqref{eq:VVII_versionupperhull}`).
- `RankOneJCCPProblem.validCutIntersection`: joint lower-hull polyhedron powering `TS+V(κ)` LP
  tightening, Big-$M$ strengthening (`κ = 1`), exact screening (`κ = 1` weak and `κ ≥ 1` strict),
  and accelerated Iterative Coefficient Strengthening.
- `RankOneJCCPProblem.convexHull_rowFeasibleRegion_subset_lowerHullValidRegion`,
  `RankOneJCCPProblem.lowerHullValidRegion_eq_convexHull_rowFeasibleRegion_of_fiberRealizable`,
  `RankOneJCCPProblem.lowerHullValidRegion_eq_convexHull_rowFeasibleRegion_of_boxFiber`,
  `boxEpigraphProblem`, `thm26Counterexample`: unconditional outer containment, sharp
  biorthogonal fiber-realizability and decoupled-box exactness with Corollary A.12 limit
  convergence, a non-convex 2D box witness on `[0, 2] × [0, 10]`, and a genuine 2D counterexample
  on `[0, 2]^2` separating the lower-hull valid region from `conv(ℱℛ_j)` and `X̄_j`.

## Formalization Notes

Theorem 2.6 (`arXiv.tex`, lines 351–365) and Corollary A.12 (`arXiv.tex`, line 924) assert that
when `X` is nonempty and compact, the lower-hull valid inequalities
`\eqref{eq:VVII_versionupperhull}` for all `j ∈ J` yield exact equality with `⋂_j conv(ℱℛ_j)`.
While `conv(ℱℛ_j) ⊆ lowerHullValidRegion j` holds unconditionally when `X` is convex, the reverse
inclusion requires that the lower-hull vertices on `[z_j^d, z_j^u]` and upper envelope caps
decompose along `X` in the `(â_j ⬝ᵥ x, -(x ⬝ᵥ a_j^0))` plane. When `â_j ⬝ᵥ x` and `-(x ⬝ᵥ a_j^0)`
are coupled across `X`, `ℱℛ_j` can be clipped more tightly than the 2D lower hull of `U_j^{p+1}` on
`[z_j^d, z_j^u]`, as witnessed on `X = [0, 2]^2` by `thm26Counterexample` (`![1, 0] ∈
lowerHullValidRegion ()` while `![1, 0] ∉ convexHull ℝ (rowFeasibleRegion ())` and the minimum of
`f x = x 0` jumps from `1` to `5 / 3`).

All results in this module rely only on the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_03370

/-! ### Private continuity and piecewise-chain helpers -/

private lemma continuous_dotProduct_left' {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Continuous (fun x : ι → ℝ ↦ v ⬝ᵥ x) := by
  simp only [dotProduct]; fun_prop

private lemma continuous_dotProduct_right' {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Continuous (fun x : ι → ℝ ↦ x ⬝ᵥ v) := by
  simp only [dotProduct]; fun_prop

private lemma exists_segment_of_isChain_lt_local :
    ∀ (L : List (ℝ × ℝ)) (h2 : 2 ≤ L.length)
      (_hchain : List.IsChain (fun p q ↦ p.1 < q.1) L)
      {z : ℝ}, L[0].1 ≤ z → z ≤ (L.getLast (List.length_pos_iff.mp (by omega))).1 →
      ∃ r : ℕ, ∃ hr : r + 1 < L.length, z ∈ Set.Icc L[r].1 L[r + 1].1
  | [], h2, _, _, _, _ => by simp at h2
  | [_], h2, _, _, _, _ => by simp at h2
  | [_, _], _, _, _, hp, hq => ⟨0, by simp, hp, hq⟩
  | _ :: q :: s :: rest, _, hchain, z, hp, hlast => by
      rcases le_or_gt z q.1 with hzq | hqz
      · exact ⟨0, by simp, hp, hzq⟩
      · obtain ⟨r, hr, hmem⟩ := exists_segment_of_isChain_lt_local (q :: s :: rest) (by simp)
          (List.isChain_cons.mp hchain).2 hqz.le (by simpa using hlast)
        exact ⟨r + 1, Nat.add_lt_add_right hr 1, hmem⟩

private lemma isChain_rel_getElem_local :
    ∀ {L : List (ℝ × ℝ)}, List.IsChain (fun u v : ℝ × ℝ ↦ u.1 < v.1) L →
      ∀ (k : ℕ) (hk : k + 1 < L.length), L[k].1 < L[k + 1].1
  | [], _, _, hk => by simp at hk
  | [_], _, _, hk => by simp at hk
  | a :: b :: _, hc, 0, _ => (List.isChain_cons.mp hc).1 b (by simp)
  | _ :: b :: rest, hc, k + 1, hk =>
      isChain_rel_getElem_local (List.isChain_cons.mp hc).2 k (Nat.lt_of_succ_lt_succ hk)

namespace RankOneJCCPProblem

/-! ### 1. Lower-Hull Vertices and Valid Inequalities (Corollary 2.5) -/

section LowerHullCuts
variable {ι J S : Type*} [Fintype ι] [Fintype S]

/-- Ordered lower-hull vertex chain `{(z^{r'}, t^{r'})}` obtained by applying Jarvis March
(Algorithm 3) to the Rider Algorithm vertices of the `(p + 1)`-upper envelope of row `j` over
`[z_j^d, z_j^u]`. -/
noncomputable def rowRiderHullVertices (P : RankOneJCCPProblem ι J S) (j : J) :
    List (ℝ × ℝ) :=
  jarvisMarchLowerHull (riderVertices (P.Ω j) (P.b j) (P.p + 1) (P.zLower j) (P.zUpper j))

theorem rowRiderHullVertices_def (P : RankOneJCCPProblem ι J S) (j : J) :
    P.rowRiderHullVertices j =
      jarvisMarchLowerHull
        (riderVertices (P.Ω j) (P.b j) (P.p + 1) (P.zLower j) (P.zUpper j)) := by
  rfl

theorem two_le_length_rowRiderHullVertices (P : RankOneJCCPProblem ι J S) (j : J)
    (hp : P.p < Fintype.card S)
    (hgp : LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j)) :
    2 ≤ (P.rowRiderHullVertices j).length :=
  two_le_length_jarvisMarchLowerHull
    (two_le_length_riderVertices hgp (by omega) (by omega))

theorem rowRiderHullVertices_ne_nil (P : RankOneJCCPProblem ι J S) (j : J)
    (hp : P.p < Fintype.card S)
    (hgp : LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j)) :
    P.rowRiderHullVertices j ≠ [] :=
  jarvisMarchLowerHull_ne_nil (two_le_length_riderVertices hgp (by omega) (by omega))

theorem mem_riderVertices_of_mem_rowRiderHullVertices (P : RankOneJCCPProblem ι J S) (j : J)
    {pt : ℝ × ℝ} (hpt : pt ∈ P.rowRiderHullVertices j) :
    pt ∈ riderVertices (P.Ω j) (P.b j) (P.p + 1) (P.zLower j) (P.zUpper j) :=
  mem_of_mem_jarvisMarchLowerHull hpt

theorem rowRiderHullVertices_getElem_zero (P : RankOneJCCPProblem ι J S) (j : J)
    (hp : P.p < Fintype.card S)
    (hgp : LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j)) :
    (P.rowRiderHullVertices j)[0]'(by
      have := P.two_le_length_rowRiderHullVertices j hp hgp; omega) =
      (P.zLower j, kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) (P.zLower j)) := by
  have h2 := two_le_length_riderVertices hgp (k := P.p + 1) (by omega) (by omega)
  change (jarvisMarchLowerHull
      (riderVertices (P.Ω j) (P.b j) (P.p + 1) (P.zLower j) (P.zUpper j)))[0]'(by
      have := two_le_length_jarvisMarchLowerHull h2; omega) = _
  rw [jarvisMarchLowerHull_getElem_zero h2]
  exact riderVertices_getElem_zero hgp (by omega) (by omega)

theorem rowRiderHullVertices_getLast (P : RankOneJCCPProblem ι J S) (j : J)
    (hp : P.p < Fintype.card S)
    (hgp : LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j)) :
    (P.rowRiderHullVertices j).getLast (P.rowRiderHullVertices_ne_nil j hp hgp) =
      (P.zUpper j, kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) (P.zUpper j)) := by
  have h2 := two_le_length_riderVertices hgp (k := P.p + 1) (by omega) (by omega)
  change (jarvisMarchLowerHull
      (riderVertices (P.Ω j) (P.b j) (P.p + 1) (P.zLower j) (P.zUpper j))).getLast
      (jarvisMarchLowerHull_ne_nil h2) = _
  rw [jarvisMarchLowerHull_getLast h2]
  exact riderVertices_getLast_eq hgp (by omega) (by omega)

theorem rowRiderHullVertices_isChain_fst_lt (P : RankOneJCCPProblem ι J S) (j : J)
    (hp : P.p < Fintype.card S)
    (hgp : LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j)) :
    List.IsChain (fun p q ↦ p.1 < q.1) (P.rowRiderHullVertices j) :=
  jarvisMarchLowerHull_isChain_fst_lt (riderVertices_isChain_fst_lt hgp (by omega) (by omega))

theorem rowRiderHullVertices_secantSlope_mono (P : RankOneJCCPProblem ι J S) (j : J)
    (hp : P.p < Fintype.card S)
    (hgp : LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j))
    {a b : ℕ} (hab : a ≤ b) (hb : b + 1 < (P.rowRiderHullVertices j).length) :
    secantSlope (P.rowRiderHullVertices j)[a] (P.rowRiderHullVertices j)[a + 1] ≤
      secantSlope (P.rowRiderHullVertices j)[b] (P.rowRiderHullVertices j)[b + 1] :=
  jarvisMarchLowerHull_secantSlope_mono
    (riderVertices_isChain_fst_lt hgp (by omega) (by omega)) hab hb

theorem fst_mem_Icc_of_mem_rowRiderHullVertices (P : RankOneJCCPProblem ι J S) (j : J)
    (hp : P.p < Fintype.card S)
    (hgp : LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j))
    {pt : ℝ × ℝ} (hpt : pt ∈ P.rowRiderHullVertices j) :
    pt.1 ∈ Set.Icc (P.zLower j) (P.zUpper j) :=
  fst_mem_Icc_of_mem_riderVertices hgp (by omega) (by omega)
    (P.mem_riderVertices_of_mem_rowRiderHullVertices j hpt)

theorem snd_eq_kUpperEnvelopeFun_of_mem_rowRiderHullVertices (P : RankOneJCCPProblem ι J S)
    (j : J) (hp : P.p < Fintype.card S)
    (hgp : LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j))
    {pt : ℝ × ℝ} (hpt : pt ∈ P.rowRiderHullVertices j) :
    pt.2 = kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) pt.1 :=
  snd_eq_kUpperEnvelopeFun_of_mem_riderVertices hgp (by omega) (by omega)
    (P.mem_riderVertices_of_mem_rowRiderHullVertices j hpt)

/-- Core lower-hull majorization for Corollary 2.5 (`arXiv.tex`, line 323): every affine secant
edge `(h_r, h_{r+1})` of `P.rowRiderHullVertices j` lies everywhere on or below the `(p + 1)`-upper
envelope `U_j^{p+1}(z)` across `[z_j^d, z_j^u]`. -/
theorem secantEval_rowRiderHullVertices_le_kUpperEnvelopeFun (P : RankOneJCCPProblem ι J S)
    (j : J) (hp : P.p < Fintype.card S)
    (hgp : LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j))
    {r : ℕ} (hr : r + 1 < (P.rowRiderHullVertices j).length)
    {z : ℝ} (hz : z ∈ Set.Icc (P.zLower j) (P.zUpper j)) :
    secantEval (P.rowRiderHullVertices j)[r] (P.rowRiderHullVertices j)[r + 1] z ≤
      kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) z := by
  have hk1 : 1 ≤ P.p + 1 := by omega
  have hk2 : P.p + 1 ≤ Fintype.card S := by omega
  obtain ⟨q, hq, hzq, hU⟩ := exists_riderSegment_kUpperEnvelopeFun_eq hgp hk1 hk2 hz
  set pts := riderVertices (P.Ω j) (P.b j) (P.p + 1) (P.zLower j) (P.zUpper j)
  have hr' : r + 1 < (jarvisMarchLowerHull pts).length := by
    simpa [rowRiderHullVertices_def] using hr
  set p₀ := pts[q]
  set p₁ := pts[q + 1]
  have hp_lt : p₀.1 < p₁.1 := riderVertices_fst_lt_succ hgp hk1 hk2 hq
  have hdx : 0 < p₁.1 - p₀.1 := sub_pos.mpr hp_lt
  have hchain : List.IsChain (fun u v : ℝ × ℝ ↦ u.1 < v.1) pts :=
    riderVertices_isChain_fst_lt hgp hk1 hk2
  have hp0_le : secantEval (jarvisMarchLowerHull pts)[r] (jarvisMarchLowerHull pts)[r + 1] p₀.1 ≤
      p₀.2 :=
    secantEval_jarvisMarchLowerHull_le hchain hr' (pt := p₀) (List.getElem_mem _)
  have hp1_le : secantEval (jarvisMarchLowerHull pts)[r] (jarvisMarchLowerHull pts)[r + 1] p₁.1 ≤
      p₁.2 :=
    secantEval_jarvisMarchLowerHull_le hchain hr' (pt := p₁) (List.getElem_mem _)
  set t : ℝ := (z - p₀.1) / (p₁.1 - p₀.1)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hzq.1) hdx.le
  have ht1 : t ≤ 1 := (div_le_one hdx).mpr (sub_le_sub_right hzq.2 p₀.1)
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
  have hz_comb : z = (1 - t) * p₀.1 + t * p₁.1 := by
    dsimp [t]; field_simp [hdx.ne']; ring
  have hU_comb : kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) z =
      (1 - t) * p₀.2 + t * p₁.2 := by
    rw [hU]; dsimp [t]; field_simp [hdx.ne']; ring
  change secantEval (jarvisMarchLowerHull pts)[r] (jarvisMarchLowerHull pts)[r + 1] z ≤ _
  rw [hU_comb]
  conv_lhs => rw [hz_comb, secantEval_affine_comb _ _ hsum]
  exact add_le_add (mul_le_mul_of_nonneg_left hp0_le h1t) (mul_le_mul_of_nonneg_left hp1_le ht0)

/-- Predicate stating that `x` satisfies all linear lower-hull valid inequalities
`\eqref{eq:VVII_versionupperhull}` extracted from row `j`. -/
def SatisfiesLowerHullCuts (P : RankOneJCCPProblem ι J S) (j : J) (x : ι → ℝ) : Prop :=
  ∀ (r : ℕ) (hr : r + 1 < (P.rowRiderHullVertices j).length),
    secantEval (P.rowRiderHullVertices j)[r] (P.rowRiderHullVertices j)[r + 1]
      (P.aHat j ⬝ᵥ x) ≤ -(x ⬝ᵥ P.aZero j)

theorem satisfiesLowerHullCuts_def (P : RankOneJCCPProblem ι J S) (j : J) :
    P.SatisfiesLowerHullCuts j = fun x ↦
      ∀ (r : ℕ) (hr : r + 1 < (P.rowRiderHullVertices j).length),
        secantEval (P.rowRiderHullVertices j)[r] (P.rowRiderHullVertices j)[r + 1]
          (P.aHat j ⬝ᵥ x) ≤ -(x ⬝ᵥ P.aZero j) := by
  rfl

@[simp, grind =]
theorem satisfiesLowerHullCuts_iff (P : RankOneJCCPProblem ι J S) (j : J) (x : ι → ℝ) :
    P.SatisfiesLowerHullCuts j x ↔
      ∀ (r : ℕ) (hr : r + 1 < (P.rowRiderHullVertices j).length),
        secantEval (P.rowRiderHullVertices j)[r] (P.rowRiderHullVertices j)[r + 1]
          (P.aHat j ⬝ᵥ x) ≤ -(x ⬝ᵥ P.aZero j) := by
  rfl

/-- Convexity of the half-space intersection `{x | P.SatisfiesLowerHullCuts j x}`. -/
theorem convex_satisfiesLowerHullCuts (P : RankOneJCCPProblem ι J S) (j : J) :
    Convex ℝ {x : ι → ℝ | P.SatisfiesLowerHullCuts j x} := by
  intro x hx y hy u v hu hv huv
  rw [Set.mem_ofPred_eq, satisfiesLowerHullCuts_iff] at hx hy ⊢
  intro r hr
  have h1 : P.aHat j ⬝ᵥ (u • x + v • y) = u * (P.aHat j ⬝ᵥ x) + v * (P.aHat j ⬝ᵥ y) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h2 : -((u • x + v • y) ⬝ᵥ P.aZero j) =
      u * (-(x ⬝ᵥ P.aZero j)) + v * (-(y ⬝ᵥ P.aZero j)) := by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  rw [h1, secantEval_affine_comb _ _ huv, h2]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx r hr) hu)
    (mul_le_mul_of_nonneg_left (hy r hr) hv)

/-- Closedness of `{x | P.SatisfiesLowerHullCuts j x}`. -/
theorem isClosed_satisfiesLowerHullCuts (P : RankOneJCCPProblem ι J S) (j : J) :
    IsClosed {x : ι → ℝ | P.SatisfiesLowerHullCuts j x} := by
  have hEq : {x : ι → ℝ | P.SatisfiesLowerHullCuts j x} =
      ⋂ (r : ℕ) (hr : r + 1 < (P.rowRiderHullVertices j).length),
        {x : ι → ℝ |
          secantEval (P.rowRiderHullVertices j)[r] (P.rowRiderHullVertices j)[r + 1]
            (P.aHat j ⬝ᵥ x) ≤ -(x ⬝ᵥ P.aZero j)} := by
    ext x; simp
  rw [hEq]
  refine isClosed_iInter fun r ↦ isClosed_iInter fun hr ↦ isClosed_le ?_ ?_
  · exact (continuous_secantEval _ _).comp (continuous_dotProduct_left' (P.aHat j))
  · exact (continuous_dotProduct_right' (P.aZero j)).neg

/-- Single-row lower-hull valid region `{x ∈ P.X | P.SatisfiesLowerHullCuts j x}`. -/
def lowerHullValidRegion (P : RankOneJCCPProblem ι J S) (j : J) : Set (ι → ℝ) :=
  {x : ι → ℝ | x ∈ P.X ∧ P.SatisfiesLowerHullCuts j x}

theorem lowerHullValidRegion_def (P : RankOneJCCPProblem ι J S) (j : J) :
    P.lowerHullValidRegion j = {x : ι → ℝ | x ∈ P.X ∧ P.SatisfiesLowerHullCuts j x} := by
  rfl

@[simp, grind =]
theorem mem_lowerHullValidRegion_iff (P : RankOneJCCPProblem ι J S) (j : J) (x : ι → ℝ) :
    x ∈ P.lowerHullValidRegion j ↔ x ∈ P.X ∧ P.SatisfiesLowerHullCuts j x := by
  rfl

theorem lowerHullValidRegion_subset_X (P : RankOneJCCPProblem ι J S) (j : J) :
    P.lowerHullValidRegion j ⊆ P.X := fun _ hx ↦ hx.1

theorem convex_lowerHullValidRegion (P : RankOneJCCPProblem ι J S) (j : J)
    (hX : Convex ℝ P.X) : Convex ℝ (P.lowerHullValidRegion j) :=
  hX.inter (P.convex_satisfiesLowerHullCuts j)

theorem isClosed_lowerHullValidRegion (P : RankOneJCCPProblem ι J S) (j : J)
    (hX : IsClosed P.X) : IsClosed (P.lowerHullValidRegion j) :=
  hX.inter (P.isClosed_satisfiesLowerHullCuts j)

/-- Corollary 2.5 (`\ref{cor:VVIIconvexificadas}`, `\eqref{eq:VVII_versionupperhull}`): every `x`
with `x ∈ P.X` satisfying the piecewise upper-envelope inequality `U_j^{p+1}(â_j ⬝ᵥ x) ≤
-(x ⬝ᵥ a_j^0)` also satisfies all linear lower-hull valid inequalities for row `j`. -/
theorem satisfiesLowerHullCuts_of_upperEnvelope_le (P : RankOneJCCPProblem ι J S) (j : J)
    (hX : IsCompact P.X) (hp : P.p < Fintype.card S)
    (hgp : LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j))
    {x : ι → ℝ} (hx : x ∈ P.X)
    (hU : kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) (P.aHat j ⬝ᵥ x) +
      (x ⬝ᵥ P.aZero j) ≤ 0) :
    P.SatisfiesLowerHullCuts j x := by
  intro r hr
  have hz : P.aHat j ⬝ᵥ x ∈ Set.Icc (P.zLower j) (P.zUpper j) := P.dotProduct_mem_Icc hX hx j
  exact (P.secantEval_rowRiderHullVertices_le_kUpperEnvelopeFun j hp hgp hr hz).trans
    (by linarith)

/-- Corollary 2.5 (single-row MIP feasibility): every `(x, y)` feasible for the single-row MIP
at row `j` satisfies all linear lower-hull cuts `\eqref{eq:VVII_versionupperhull}`. -/
theorem satisfiesLowerHullCuts_of_isRowMIPFeasible (P : RankOneJCCPProblem ι J S) (j : J)
    (hX : IsCompact P.X) (hp : P.p < Fintype.card S)
    (hgp : LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j))
    {Mj : S → ℝ} {x : ι → ℝ} {y : S → ℝ} (hfeas : P.IsRowMIPFeasible j Mj x y) :
    P.SatisfiesLowerHullCuts j x :=
  P.satisfiesLowerHullCuts_of_upperEnvelope_le j hX hp hgp
    ((P.isRowMIPFeasible_iff j Mj x y).mp hfeas).1
    (P.upperEnvelope_valid_of_isRowMIPFeasible j hp hfeas)

/-- Corollary 2.5 (joint MIP feasibility): every `(x, y)` feasible for the rank-one Big-$M$ MIP
satisfies all linear lower-hull cuts `\eqref{eq:VVII_versionupperhull}` for every row `j`. -/
theorem satisfiesLowerHullCuts_of_isMIPFeasible (P : RankOneJCCPProblem ι J S) (j : J)
    (hX : IsCompact P.X) (hp : P.p < Fintype.card S)
    (hgp : LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j))
    {M : J → S → ℝ} {x : ι → ℝ} {y : S → ℝ} (hfeas : P.IsMIPFeasible M x y) :
    P.SatisfiesLowerHullCuts j x :=
  P.satisfiesLowerHullCuts_of_upperEnvelope_le j hX hp hgp
    ((P.isMIPFeasible_iff M x y).mp hfeas).1
    (P.upperEnvelope_valid_of_isMIPFeasible j hp hfeas)

theorem satisfiesLowerHullCuts_of_mem_rowFeasibleRegion (P : RankOneJCCPProblem ι J S) (j : J)
    (hX : IsCompact P.X) (hp : P.p < Fintype.card S)
    (hgp : LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j))
    {x : ι → ℝ} (hx : x ∈ P.rowFeasibleRegion j) :
    P.SatisfiesLowerHullCuts j x :=
  P.satisfiesLowerHullCuts_of_upperEnvelope_le j hX hp hgp
    ((P.mem_rowFeasibleRegion_iff j x).mp hx).1
    (P.upperEnvelope_valid_of_mem_rowFeasibleRegion j hp hx)

theorem satisfiesLowerHullCuts_of_mem_feasibleRegion (P : RankOneJCCPProblem ι J S) (j : J)
    (hX : IsCompact P.X) (hp : P.p < Fintype.card S)
    (hgp : LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j))
    {x : ι → ℝ} (hx : x ∈ P.feasibleRegion) :
    P.SatisfiesLowerHullCuts j x :=
  P.satisfiesLowerHullCuts_of_mem_rowFeasibleRegion j hX hp hgp
    (Set.mem_iInter.mp (P.feasibleRegion_subset_iInter_rowFeasibleRegion hx) j)

/-- Validity of `lowerHullValidRegion j` for `rowFeasibleRegion j`. -/
theorem rowFeasibleRegion_subset_lowerHullValidRegion (P : RankOneJCCPProblem ι J S) (j : J)
    (hX : IsCompact P.X) (hp : P.p < Fintype.card S)
    (hgp : LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j)) :
    P.rowFeasibleRegion j ⊆ P.lowerHullValidRegion j := fun x hx ↦
  ⟨((P.mem_rowFeasibleRegion_iff j x).mp hx).1,
    P.satisfiesLowerHullCuts_of_mem_rowFeasibleRegion j hX hp hgp hx⟩

/-- Validity of `lowerHullValidRegion j` for `P.feasibleRegion`. -/
theorem feasibleRegion_subset_lowerHullValidRegion (P : RankOneJCCPProblem ι J S) (j : J)
    (hX : IsCompact P.X) (hp : P.p < Fintype.card S)
    (hgp : LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j)) :
    P.feasibleRegion ⊆ P.lowerHullValidRegion j := fun x hx ↦
  ⟨((P.mem_feasibleRegion_iff x).mp hx).1,
    P.satisfiesLowerHullCuts_of_mem_feasibleRegion j hX hp hgp hx⟩

end LowerHullCuts

/-! ### 2. Joint Valid-Cut Polyhedron and `TS+V(κ)` Coupling -/

section TSVCoupling
variable {ι J S : Type*} [Fintype ι] [Fintype S]

/-- Joint valid-cut polyhedron `{x ∈ P.X | ∀ j, P.SatisfiesLowerHullCuts j x}` intersecting `P.X`
with all linear lower-hull valid inequalities `\eqref{eq:VVII_versionupperhull}`. -/
def validCutIntersection (P : RankOneJCCPProblem ι J S) : Set (ι → ℝ) :=
  {x : ι → ℝ | x ∈ P.X ∧ ∀ j : J, P.SatisfiesLowerHullCuts j x}

theorem validCutIntersection_def (P : RankOneJCCPProblem ι J S) :
    P.validCutIntersection = {x : ι → ℝ | x ∈ P.X ∧ ∀ j : J, P.SatisfiesLowerHullCuts j x} := by
  rfl

@[simp, grind =]
theorem mem_validCutIntersection_iff (P : RankOneJCCPProblem ι J S) (x : ι → ℝ) :
    x ∈ P.validCutIntersection ↔ x ∈ P.X ∧ ∀ j : J, P.SatisfiesLowerHullCuts j x := by
  rfl

theorem validCutIntersection_eq_iInter [Nonempty J] (P : RankOneJCCPProblem ι J S) :
    P.validCutIntersection = ⋂ j : J, P.lowerHullValidRegion j := by
  ext x
  simp only [mem_validCutIntersection_iff, Set.mem_iInter, mem_lowerHullValidRegion_iff]
  exact ⟨fun ⟨hx, h⟩ j ↦ ⟨hx, h j⟩, fun h ↦ ⟨(h (Classical.arbitrary J)).1, fun j ↦ (h j).2⟩⟩

theorem validCutIntersection_subset_X (P : RankOneJCCPProblem ι J S) :
    P.validCutIntersection ⊆ P.X := fun _ hx ↦ hx.1

theorem convex_validCutIntersection (P : RankOneJCCPProblem ι J S) (hX : Convex ℝ P.X) :
    Convex ℝ P.validCutIntersection := by
  have hEq : P.validCutIntersection =
      P.X ∩ ⋂ j : J, {x : ι → ℝ | P.SatisfiesLowerHullCuts j x} := by
    ext x; simp
  rw [hEq]
  exact hX.inter (convex_iInter fun j ↦ P.convex_satisfiesLowerHullCuts j)

theorem isClosed_validCutIntersection (P : RankOneJCCPProblem ι J S) (hX : IsClosed P.X) :
    IsClosed P.validCutIntersection := by
  have hEq : P.validCutIntersection =
      P.X ∩ ⋂ j : J, {x : ι → ℝ | P.SatisfiesLowerHullCuts j x} := by
    ext x; simp
  rw [hEq]
  exact hX.inter (isClosed_iInter fun j ↦ P.isClosed_satisfiesLowerHullCuts j)

theorem feasibleRegion_subset_validCutIntersection (P : RankOneJCCPProblem ι J S)
    (hX : IsCompact P.X) (hp : P.p < Fintype.card S)
    (hgp : ∀ j : J, LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j)) :
    P.feasibleRegion ⊆ P.validCutIntersection := fun x hx ↦
  ⟨((P.mem_feasibleRegion_iff x).mp hx).1,
    fun j ↦ P.satisfiesLowerHullCuts_of_mem_feasibleRegion j hX hp (hgp j) hx⟩

private lemma validCutIntersection_valid_for_toSAAMIP (P : RankOneJCCPProblem ι J S)
    (hX : IsCompact P.X) (hp : P.p < Fintype.card S)
    (hgp : ∀ j : J, LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j)) :
    ∀ x ∈ P.toSAAMIPProblem.feasibleRegion, x ∈ P.validCutIntersection := fun x hx ↦
  P.feasibleRegion_subset_validCutIntersection hX hp hgp
    ((P.toSAAMIPProblem_feasibleRegion ▸ hx : x ∈ P.feasibleRegion))

/-- Adding `P.validCutIntersection` tightens the initial LP relaxation feasible set of
Algorithm 1 (`arXiv.tex`, line 248). -/
theorem relMIPSetWithCuts_validCutIntersection_subset (P : RankOneJCCPProblem ι J S)
    (M : J → S → WithTop ℝ) :
    P.toSAAMIPProblem.relMIPSetWithCuts P.validCutIntersection M ⊆
      P.toSAAMIPProblem.relMIPSet M := by
  intro xy hxy
  rw [SAAMIPProblem.mem_relMIPSet_iff, SAAMIPProblem.isRelMIPFeasible_iff]
  rw [SAAMIPProblem.mem_relMIPSetWithCuts_iff, SAAMIPProblem.isRelMIPFeasibleWithCuts_iff] at hxy
  exact ⟨hxy.1, hxy.2.2.1, hxy.2.2.2.1, hxy.2.2.2.2⟩

/-- Adding the lower-hull valid cuts strictly or weakly decreases the iteration-1 Big-$M$ constants
(`TS+V(1)`, `arXiv.tex`, lines 248 and 646) whenever the cut-strengthened feasible region is
nonempty. -/
theorem tunedBigMWithCuts_validCutIntersection_one_le_tunedBigM (P : RankOneJCCPProblem ι J S)
    (hX : IsCompact P.X) (hp : P.p < Fintype.card S)
    (hgp : ∀ j : J, LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j))
    (hne : P.feasibleRegion.Nonempty) (j : J) (s : S) :
    P.toSAAMIPProblem.tunedBigMWithCuts P.validCutIntersection 1 j s ≤
      P.toSAAMIPProblem.tunedBigM 1 j s := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀X : x₀ ∈ P.toSAAMIPProblem.X := by
    rw [P.toSAAMIPProblem_X]; exact ((P.mem_feasibleRegion_iff x₀).mp hx₀).1
  have hxy₀ : (x₀, fun _ : S ↦ (0 : ℝ)) ∈
      P.toSAAMIPProblem.relMIPSetWithCuts P.validCutIntersection (fun _ _ ↦ ⊤) := by
    rw [SAAMIPProblem.mem_relMIPSetWithCuts_iff, SAAMIPProblem.isRelMIPFeasibleWithCuts_iff]
    refine ⟨hx₀X, P.feasibleRegion_subset_validCutIntersection hX hp hgp hx₀, ?_, by simp,
      fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
    intro j' s' m hm
    simp at hm
  rw [SAAMIPProblem.tunedBigMWithCuts_one, SAAMIPProblem.tightenStepWithCuts_apply,
    SAAMIPProblem.tunedBigM_one, ← SAAMIPProblem.tightenStepWithCuts_univ]
  refine csSup_le (Set.Nonempty.image _ ⟨(x₀, fun _ ↦ 0), hxy₀⟩) ?_
  rintro _ ⟨xy, hxy, rfl⟩
  have hxy' : xy ∈ P.toSAAMIPProblem.relMIPSetWithCuts Set.univ (fun _ _ ↦ ⊤) := by
    rw [SAAMIPProblem.relMIPSetWithCuts_univ]
    exact P.relMIPSetWithCuts_validCutIntersection_subset (fun _ _ ↦ ⊤) hxy
  exact P.toSAAMIPProblem.le_tightenStepWithCuts (P.toSAAMIPProblem_X ▸ hX) hxy' j s

/-- The step-1 `TS+V(1)` LP relaxation is contained in the un-cut `TS(1)` LP relaxation. -/
theorem relMIPSetWithCuts_validCutIntersection_one_subset (P : RankOneJCCPProblem ι J S)
    (hX : IsCompact P.X) (hp : P.p < Fintype.card S)
    (hgp : ∀ j : J, LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j))
    (hne : P.feasibleRegion.Nonempty) :
    P.toSAAMIPProblem.relMIPSetWithCuts P.validCutIntersection
        (P.toSAAMIPProblem.iteratedBigMWithCuts P.validCutIntersection 1) ⊆
      P.toSAAMIPProblem.relMIPSet (P.toSAAMIPProblem.iteratedBigM 1) := by
  rintro ⟨x, y⟩ hxy
  rw [SAAMIPProblem.mem_relMIPSetWithCuts_iff, SAAMIPProblem.isRelMIPFeasibleWithCuts_iff] at hxy
  rw [SAAMIPProblem.mem_relMIPSet_iff, SAAMIPProblem.isRelMIPFeasible_iff]
  refine ⟨hxy.1, ?_, hxy.2.2.2.1, hxy.2.2.2.2⟩
  intro j s m hm
  have hcoe2 : (P.toSAAMIPProblem.tunedBigM 1 j s : WithTop ℝ) =
      P.toSAAMIPProblem.iteratedBigM 1 j s := P.toSAAMIPProblem.coe_tunedBigM le_rfl j s
  rw [← hcoe2, WithTop.coe_inj] at hm
  subst hm
  have hle_m := P.tunedBigMWithCuts_validCutIntersection_one_le_tunedBigM hX hp hgp hne j s
  have hc := hxy.2.2.1 j s (P.toSAAMIPProblem.tunedBigMWithCuts P.validCutIntersection 1 j s)
    (P.toSAAMIPProblem.coe_tunedBigMWithCuts P.validCutIntersection le_rfl j s).symm
  dsimp only at hc ⊢
  exact hc.trans (mul_le_mul_of_nonneg_right hle_m (hxy.2.2.2.2 s).1)

/-- Nonemptiness of `P.feasibleRegion` yields nonemptiness of the cut-strengthened LP relaxation
at every step `k : ℕ`. -/
theorem nonempty_relMIPSetWithCuts_validCutIntersection (P : RankOneJCCPProblem ι J S)
    (hX : IsCompact P.X) (hp : P.p < Fintype.card S)
    (hgp : ∀ j : J, LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j))
    (hne : P.feasibleRegion.Nonempty) (k : ℕ) :
    (P.toSAAMIPProblem.relMIPSetWithCuts P.validCutIntersection
      (P.toSAAMIPProblem.iteratedBigMWithCuts P.validCutIntersection k)).Nonempty := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  let M₀ : J → S → ℝ :=
    fun j s ↦ sSup ((fun x : ι → ℝ ↦ P.toSAAMIPProblem.a j s ⬝ᵥ x - P.b j s) '' P.X)
  have hM₀ : P.toSAAMIPProblem.IsValidBigM M₀ := by
    rw [SAAMIPProblem.isValidBigM_iff]
    intro x hx j s
    rw [P.toSAAMIPProblem_X] at hx
    rw [P.toSAAMIPProblem_b]
    exact le_csSup
      (hX.image ((continuous_dotProduct_left' (P.toSAAMIPProblem.a j s)).sub
        continuous_const)).bddAbove ⟨x, hx, rfl⟩
  have hx₀M : x₀ ∈ P.toSAAMIPProblem.mipProjX M₀ := by
    rw [P.toSAAMIPProblem.mipProjX_eq_feasibleRegion hM₀, P.toSAAMIPProblem_feasibleRegion]
    exact hx₀
  obtain ⟨y₀, hy₀⟩ := (P.toSAAMIPProblem.mem_mipProjX_iff M₀ x₀).mp hx₀M
  exact ⟨(x₀, y₀), hy₀.mem_relMIPSetWithCuts_iteratedBigMWithCuts (P.toSAAMIPProblem_X ▸ hX)
    (P.validCutIntersection_valid_for_toSAAMIP hX hp hgp) k⟩

/-- Exactness of `T+V(κ)` Big-$M$ MIP tightening with lower-hull valid cuts (`arXiv.tex`, lines
248 and 646). -/
theorem mipProjX_tunedBigMWithCuts_validCutIntersection (P : RankOneJCCPProblem ι J S)
    (hX : IsCompact P.X) (hp : P.p < Fintype.card S)
    (hgp : ∀ j : J, LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j))
    {κ : ℕ} (hκ : 1 ≤ κ) :
    P.toSAAMIPProblem.mipProjX
        (P.toSAAMIPProblem.tunedBigMWithCuts P.validCutIntersection κ) =
      P.feasibleRegion := by
  rw [← P.toSAAMIPProblem_feasibleRegion]
  exact P.toSAAMIPProblem.mipProjX_tunedBigMWithCuts_eq_feasibleRegion (P.toSAAMIPProblem_X ▸ hX)
    (P.validCutIntersection_valid_for_toSAAMIP hX hp hgp) hκ

/-- Unconditional exactness of `TS+V(1)` under weak `M^1_{js} ≤ 0` screening. -/
theorem screenedMIPProjXWithCuts_validCutIntersection_weak_one (P : RankOneJCCPProblem ι J S)
    (hX : IsCompact P.X) (hp : P.p < Fintype.card S)
    (hgp : ∀ j : J, LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j)) :
    P.toSAAMIPProblem.screenedMIPProjXWithCuts P.validCutIntersection
        (P.toSAAMIPProblem.tunedBigMWithCuts P.validCutIntersection 1)
        {q : J × S | 0 < P.toSAAMIPProblem.tunedBigMWithCuts P.validCutIntersection 1 q.1 q.2} =
      P.feasibleRegion := by
  rw [← P.toSAAMIPProblem_feasibleRegion]
  exact P.toSAAMIPProblem.screenedMIPProjXWithCuts_weak_one_eq_feasibleRegion
    (P.toSAAMIPProblem_X ▸ hX) (P.validCutIntersection_valid_for_toSAAMIP hX hp hgp)

/-- Exactness of `TS+V(κ)` under strict `M^κ_{js} < 0` screening for all `κ ≥ 1` on compact
convex domains `P.X`. -/
theorem screenedMIPProjXWithCuts_validCutIntersection_strict [Finite J]
    (P : RankOneJCCPProblem ι J S) (hX : IsCompact P.X) (hXconv : Convex ℝ P.X)
    (hp : P.p < Fintype.card S)
    (hgp : ∀ j : J, LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j))
    {κ : ℕ} (hκ : 1 ≤ κ) (hne : P.feasibleRegion.Nonempty) :
    P.toSAAMIPProblem.screenedMIPProjXWithCuts P.validCutIntersection
        (P.toSAAMIPProblem.tunedBigMWithCuts P.validCutIntersection κ)
        {q : J × S | 0 ≤ P.toSAAMIPProblem.tunedBigMWithCuts P.validCutIntersection κ q.1 q.2} =
      P.feasibleRegion := by
  rw [← P.toSAAMIPProblem_feasibleRegion]
  exact P.toSAAMIPProblem.screenedMIPProjXWithCuts_strict_eq_feasibleRegion
    (P.toSAAMIPProblem_X ▸ hX) (P.toSAAMIPProblem_X ▸ hXconv)
    (P.convex_validCutIntersection hXconv) (P.validCutIntersection_valid_for_toSAAMIP hX hp hgp)
    hκ (P.nonempty_relMIPSetWithCuts_validCutIntersection hX hp hgp hne (κ - 1))

/-- Preservation of optimal objective value under `TS+V(κ)` (`κ ≥ 1`) with strict screening. -/
theorem sInf_image_screenedMIPProjXWithCuts_validCutIntersection_strict [Finite J]
    (P : RankOneJCCPProblem ι J S) (hX : IsCompact P.X) (hXconv : Convex ℝ P.X)
    (hp : P.p < Fintype.card S)
    (hgp : ∀ j : J, LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j))
    {κ : ℕ} (hκ : 1 ≤ κ) (hne : P.feasibleRegion.Nonempty) :
    sInf (P.f '' P.toSAAMIPProblem.screenedMIPProjXWithCuts P.validCutIntersection
        (P.toSAAMIPProblem.tunedBigMWithCuts P.validCutIntersection κ)
        {q : J × S | 0 ≤ P.toSAAMIPProblem.tunedBigMWithCuts P.validCutIntersection κ q.1 q.2}) =
      sInf (P.f '' P.feasibleRegion) := by
  rw [P.screenedMIPProjXWithCuts_validCutIntersection_strict hX hXconv hp hgp hκ hne]

/-- Exact accelerated Iterative Coefficient Strengthening equivalence for `TS+V(κ)`. -/
theorem accelIteratedBigMWithCuts_validCutIntersection_eq [Finite J]
    (P : RankOneJCCPProblem ι J S) (hX : IsCompact P.X) (hXconv : Convex ℝ P.X)
    (hp : P.p < Fintype.card S)
    (hgp : ∀ j : J, LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j))
    {κ : ℕ} (hne : P.feasibleRegion.Nonempty) :
    ∀ k ≤ κ,
      P.toSAAMIPProblem.accelIteratedBigMWithCuts P.validCutIntersection k =
        P.toSAAMIPProblem.iteratedBigMWithCuts P.validCutIntersection k :=
  P.toSAAMIPProblem.accelIteratedBigMWithCuts_eq_iteratedBigMWithCuts
    (P.toSAAMIPProblem_X ▸ hX) (P.toSAAMIPProblem_X ▸ hXconv)
    (P.convex_validCutIntersection hXconv)
    (P.nonempty_relMIPSetWithCuts_validCutIntersection hX hp hgp hne (κ - 1))

end TSVCoupling

/-! ### 3. Theorem 2.6 Outer Containment, Sharp Fiber Realizability, and Quantile-Closure Bridge -/

section Theorem26
variable {ι J S : Type*} [Fintype ι] [Fintype S]

/-- Unconditional outer containment in Theorem 2.6 (`arXiv.tex`, lines 351–365): whenever `P.X` is
compact and convex, `P.p < Fintype.card S`, and row `j` lines are in general position,
`convexHull ℝ (P.rowFeasibleRegion j) ⊆ P.lowerHullValidRegion j`. -/
theorem convexHull_rowFeasibleRegion_subset_lowerHullValidRegion (P : RankOneJCCPProblem ι J S)
    (j : J) (hX : IsCompact P.X) (hXconv : Convex ℝ P.X) (hp : P.p < Fintype.card S)
    (hgp : LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j)) :
    convexHull ℝ (P.rowFeasibleRegion j) ⊆ P.lowerHullValidRegion j :=
  convexHull_min (P.rowFeasibleRegion_subset_lowerHullValidRegion j hX hp hgp)
    (P.convex_lowerHullValidRegion j hXconv)

/-- Unconditional containment of the limit single-row quantile closure `X̄_j` in
`P.lowerHullValidRegion j` (`arXiv.tex`, lines 371–372 and 924). -/
theorem limitRowQuantileClosure_subset_lowerHullValidRegion (P : RankOneJCCPProblem ι J S)
    (j : J) (hX : IsCompact P.X) (hXconv : Convex ℝ P.X) (hp : P.p < Fintype.card S)
    (hgp : LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j)) :
    P.limitRowQuantileClosure j ⊆ P.lowerHullValidRegion j := by
  rw [P.limitRowQuantileClosure_eq_convexHull_rowFeasibleRegion j hp hX hXconv]
  exact P.convexHull_rowFeasibleRegion_subset_lowerHullValidRegion j hX hXconv hp hgp

/-- Joint outer containment `⋂ j, conv(ℱℛ_j) ⊆ P.validCutIntersection` for Theorem 2.6 when `J` is
nonempty and `P.X` is compact and convex. -/
theorem iInter_convexHull_rowFeasibleRegion_subset_validCutIntersection [Nonempty J]
    (P : RankOneJCCPProblem ι J S) (hX : IsCompact P.X) (hXconv : Convex ℝ P.X)
    (hp : P.p < Fintype.card S)
    (hgp : ∀ j : J, LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j)) :
    (⋂ j : J, convexHull ℝ (P.rowFeasibleRegion j)) ⊆ P.validCutIntersection := by
  rw [P.validCutIntersection_eq_iInter]
  exact Set.iInter_mono fun j ↦
    P.convexHull_rowFeasibleRegion_subset_lowerHullValidRegion j hX hXconv hp (hgp j)

/-- Unconditional containment of the limit joint quantile closure `X̄` in `P.validCutIntersection`
when `J` is nonempty and `P.X` is compact and convex. -/
theorem limitQuantileClosure_subset_validCutIntersection [Nonempty J]
    (P : RankOneJCCPProblem ι J S) (hX : IsCompact P.X) (hXconv : Convex ℝ P.X)
    (hp : P.p < Fintype.card S)
    (hgp : ∀ j : J, LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j)) :
    P.limitQuantileClosure ⊆ P.validCutIntersection :=
  P.limitQuantileClosure_subset_iInter_limitRowQuantileClosure.trans <| by
    rw [P.validCutIntersection_eq_iInter]
    exact Set.iInter_mono fun j ↦
      P.limitRowQuantileClosure_subset_lowerHullValidRegion j hX hXconv hp (hgp j)

/-- Active-segment characterization of lower-hull cuts: for any `x ∈ P.X`,
`P.SatisfiesLowerHullCuts j x` holds if and only if `- (x ⬝ᵥ P.aZero j)` lies above the
active segment `[H[r], H[r+1]]` containing `P.aHat j ⬝ᵥ x`. -/
theorem forall_secantEval_rowRiderHullVertices_le_iff_exists_segment (P : RankOneJCCPProblem ι J S)
    (j : J) (hX : IsCompact P.X) (hp : P.p < Fintype.card S)
    (hgp : LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j))
    {x : ι → ℝ} (hx : x ∈ P.X) :
    P.SatisfiesLowerHullCuts j x ↔
      ∃ r : ℕ, ∃ hr : r + 1 < (P.rowRiderHullVertices j).length,
        P.aHat j ⬝ᵥ x ∈ Set.Icc (P.rowRiderHullVertices j)[r].1
          (P.rowRiderHullVertices j)[r + 1].1 ∧
          secantEval (P.rowRiderHullVertices j)[r] (P.rowRiderHullVertices j)[r + 1]
            (P.aHat j ⬝ᵥ x) ≤ -(x ⬝ᵥ P.aZero j) := by
  have hk1 : 1 ≤ P.p + 1 := by omega
  have hk2 : P.p + 1 ≤ Fintype.card S := by omega
  set pts := riderVertices (P.Ω j) (P.b j) (P.p + 1) (P.zLower j) (P.zUpper j)
  set H := P.rowRiderHullVertices j
  have h2H := P.two_le_length_rowRiderHullVertices j hp hgp
  have hchainH := P.rowRiderHullVertices_isChain_fst_lt j hp hgp
  have hz_mem : P.aHat j ⬝ᵥ x ∈ Set.Icc (P.zLower j) (P.zUpper j) := P.dotProduct_mem_Icc hX hx j
  have h0_fst : H[0].1 = P.zLower j := by rw [P.rowRiderHullVertices_getElem_zero j hp hgp]
  have hlast_fst : (H.getLast (P.rowRiderHullVertices_ne_nil j hp hgp)).1 = P.zUpper j := by
    rw [P.rowRiderHullVertices_getLast j hp hgp]
  constructor
  · intro hcuts
    obtain ⟨r, hr, hseg⟩ := exists_segment_of_isChain_lt_local H h2H hchainH
      (h0_fst ▸ hz_mem.1) (hlast_fst ▸ hz_mem.2)
    exact ⟨r, hr, hseg, hcuts r hr⟩
  · rintro ⟨r, hr, hseg, hle⟩ q hq
    have hlt_H : H[r].1 < H[r + 1].1 := by
      have hc := hchainH
      exact isChain_rel_getElem_local hc r hr
    have hdx : 0 < H[r + 1].1 - H[r].1 := sub_pos.mpr hlt_H
    set z := P.aHat j ⬝ᵥ x
    set t : ℝ := (z - H[r].1) / (H[r + 1].1 - H[r].1)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hseg.1) hdx.le
    have ht1 : t ≤ 1 := (div_le_one hdx).mpr (sub_le_sub_right hseg.2 H[r].1)
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
    have hz_comb : z = (1 - t) * H[r].1 + t * H[r + 1].1 := by
      dsimp [t]; field_simp [hdx.ne']; ring
    have hchain_pts : List.IsChain (fun u v : ℝ × ℝ ↦ u.1 < v.1) pts :=
      riderVertices_isChain_fst_lt hgp hk1 hk2
    have hr0_mem : H[r] ∈ pts :=
      P.mem_riderVertices_of_mem_rowRiderHullVertices j (List.getElem_mem _)
    have hr1_mem : H[r + 1] ∈ pts :=
      P.mem_riderVertices_of_mem_rowRiderHullVertices j (List.getElem_mem _)
    have hq_r0 : secantEval H[q] H[q + 1] H[r].1 ≤ H[r].2 :=
      secantEval_jarvisMarchLowerHull_le hchain_pts hq (pt := H[r]) hr0_mem
    have hq_r1 : secantEval H[q] H[q + 1] H[r + 1].1 ≤ H[r + 1].2 :=
      secantEval_jarvisMarchLowerHull_le hchain_pts hq (pt := H[r + 1]) hr1_mem
    have hr_comb : secantEval H[r] H[r + 1] z = (1 - t) * H[r].2 + t * H[r + 1].2 := by
      rw [hz_comb, secantEval_affine_comb _ _ hsum, secantEval_fst, secantEval_snd hlt_H.ne]
    change secantEval H[q] H[q + 1] z ≤ -(x ⬝ᵥ P.aZero j)
    rw [hz_comb, secantEval_affine_comb _ _ hsum]
    calc
      (1 - t) * secantEval H[q] H[q + 1] H[r].1 + t * secantEval H[q] H[q + 1] H[r + 1].1
        ≤ (1 - t) * H[r].2 + t * H[r + 1].2 :=
            add_le_add (mul_le_mul_of_nonneg_left hq_r0 h1t) (mul_le_mul_of_nonneg_left hq_r1 ht0)
      _ = secantEval H[r] H[r + 1] z := hr_comb.symm
      _ ≤ -(x ⬝ᵥ P.aZero j) := hle

/-- Exact convex-hull characterization for Theorem 2.6 (`arXiv.tex`, lines 351–365) and Corollary
A.12 (`\ref{cor:clausuramedianteVVII}`, `arXiv.tex`, line 924) under biorthogonal fiber
realizability in `(â_j ⬝ᵥ x, -(x ⬝ᵥ a_j^0))`: if there exist dual directions `u, v` for
`(â_j, -a_j^0)` and an envelope cap `t_u` such that every `x ∈ P.X` admits an upper cap lift
at `(â_j ⬝ᵥ x, t_u)` and vertex lifts at all lower-hull vertices `h ∈ P.rowRiderHullVertices j`
within `P.X`, then `P.lowerHullValidRegion j = convexHull ℝ (P.rowFeasibleRegion j) = X̄_j`. -/
theorem lowerHullValidRegion_eq_convexHull_rowFeasibleRegion_of_fiberRealizable
    (P : RankOneJCCPProblem ι J S) (j : J) (hX : IsCompact P.X) (hXconv : Convex ℝ P.X)
    (hp : P.p < Fintype.card S)
    (hgp : LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j))
    (u v : ι → ℝ) (t_u : ℝ)
    (hu1 : P.aHat j ⬝ᵥ u = 1) (hu0 : u ⬝ᵥ P.aZero j = 0)
    (hv1 : P.aHat j ⬝ᵥ v = 0) (hv0 : -(v ⬝ᵥ P.aZero j) = 1)
    (htop : ∀ z ∈ Set.Icc (P.zLower j) (P.zUpper j),
      kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) z ≤ t_u)
    (hcap : ∀ x ∈ P.X, x + (t_u + x ⬝ᵥ P.aZero j) • v ∈ P.X)
    (hvert : ∀ x ∈ P.X, ∀ h ∈ P.rowRiderHullVertices j,
      x + (h.1 - P.aHat j ⬝ᵥ x) • u + (h.2 + x ⬝ᵥ P.aZero j) • v ∈ P.X) :
    P.lowerHullValidRegion j = convexHull ℝ (P.rowFeasibleRegion j) := by
  refine Set.Subset.antisymm ?_
    (P.convexHull_rowFeasibleRegion_subset_lowerHullValidRegion j hX hXconv hp hgp)
  intro x hxL
  rcases (P.mem_lowerHullValidRegion_iff j x).mp hxL with ⟨hxX, hcuts⟩
  set z := P.aHat j ⬝ᵥ x
  set tx := -(x ⬝ᵥ P.aZero j)
  have hz_Icc : z ∈ Set.Icc (P.zLower j) (P.zUpper j) := P.dotProduct_mem_Icc hX hxX j
  rcases le_or_gt (kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) z) tx with hU | hU
  · have hmem_fr : x ∈ P.rowFeasibleRegion j := by
      rw [← P.upperEnvelopeRegion_eq_rowFeasibleRegion j hp, P.mem_upperEnvelopeRegion_iff]
      exact ⟨hxX, hU⟩
    exact subset_convexHull ℝ (P.rowFeasibleRegion j) hmem_fr
  · obtain ⟨r, hr, hseg, hcut⟩ :=
      (P.forall_secantEval_rowRiderHullVertices_le_iff_exists_segment j hX hp hgp hxX).mp hcuts
    set H := P.rowRiderHullVertices j
    have hlt_H : H[r].1 < H[r + 1].1 := by
      have hchain := P.rowRiderHullVertices_isChain_fst_lt j hp hgp
      rw [List.isChain_iff_getElem] at hchain
      exact hchain r hr
    have hdx : 0 < H[r + 1].1 - H[r].1 := sub_pos.mpr hlt_H
    set lam : ℝ := (z - H[r].1) / (H[r + 1].1 - H[r].1)
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hseg.1) hdx.le
    have hlam1 : lam ≤ 1 := (div_le_one hdx).mpr (sub_le_sub_right hseg.2 H[r].1)
    have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
    have hlam_sum : (1 - lam) + lam = 1 := sub_add_cancel 1 lam
    have hz_eq : (1 - lam) * H[r].1 + lam * H[r + 1].1 = z := by
      dsimp [lam]; field_simp [hdx.ne']; ring
    set t_L : ℝ := (1 - lam) * H[r].2 + lam * H[r + 1].2
    have ht_L_eq : t_L = secantEval H[r] H[r + 1] z := by
      rw [← hz_eq, secantEval_affine_comb _ _ hlam_sum, secantEval_fst, secantEval_snd hlt_H.ne]
    have htL_le : t_L ≤ tx := ht_L_eq ▸ hcut
    have htu_gt : t_L < t_u := lt_of_le_of_lt htL_le (hU.trans_le (htop z hz_Icc))
    have hlift_row : ∀ h ∈ H,
        x + (h.1 - z) • u + (h.2 - tx) • v ∈ P.rowFeasibleRegion j := by
      intro h hh
      rw [← P.upperEnvelopeRegion_eq_rowFeasibleRegion j hp, P.mem_upperEnvelopeRegion_iff]
      refine ⟨by simpa [z, tx, sub_neg_eq_add] using hvert x hxX h hh, ?_⟩
      have haHat : P.aHat j ⬝ᵥ (x + (h.1 - z) • u + (h.2 - tx) • v) = h.1 := by
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hu1, hv1, mul_one, mul_zero,
          add_zero]
        dsimp [z]; ring
      have haZero : -((x + (h.1 - z) • u + (h.2 - tx) • v) ⬝ᵥ P.aZero j) = h.2 := by
        simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hu0, mul_zero, add_zero]
        have hv0' : v ⬝ᵥ P.aZero j = -1 := by linarith
        rw [hv0']
        dsimp [tx]; ring
      rw [haHat, haZero, P.snd_eq_kUpperEnvelopeFun_of_mem_rowRiderHullVertices j hp hgp hh]
    let y₁ : ι → ℝ := x + (H[r].1 - z) • u + (H[r].2 - tx) • v
    let y₂ : ι → ℝ := x + (H[r + 1].1 - z) • u + (H[r + 1].2 - tx) • v
    let y_L : ι → ℝ := (1 - lam) • y₁ + lam • y₂
    have hy₁_mem : y₁ ∈ P.rowFeasibleRegion j := hlift_row H[r] (List.getElem_mem _)
    have hy₂_mem : y₂ ∈ P.rowFeasibleRegion j := hlift_row H[r + 1] (List.getElem_mem _)
    have hyL_hull : y_L ∈ convexHull ℝ (P.rowFeasibleRegion j) :=
      (convex_convexHull ℝ (P.rowFeasibleRegion j))
        (subset_convexHull ℝ (P.rowFeasibleRegion j) hy₁_mem)
        (subset_convexHull ℝ (P.rowFeasibleRegion j) hy₂_mem) h1lam hlam0 hlam_sum
    let y_top : ι → ℝ := x + (t_u - tx) • v
    have hytop_mem : y_top ∈ P.rowFeasibleRegion j := by
      rw [← P.upperEnvelopeRegion_eq_rowFeasibleRegion j hp, P.mem_upperEnvelopeRegion_iff]
      refine ⟨by simpa [y_top, tx, sub_neg_eq_add] using hcap x hxX, ?_⟩
      have haHat : P.aHat j ⬝ᵥ y_top = z := by
        simp only [y_top, dotProduct_add, dotProduct_smul, smul_eq_mul, hv1, mul_zero, add_zero, z]
      have haZero : -(y_top ⬝ᵥ P.aZero j) = t_u := by
        simp only [y_top, add_dotProduct, smul_dotProduct, smul_eq_mul]
        have hv0' : v ⬝ᵥ P.aZero j = -1 := by linarith
        rw [hv0']
        dsimp [tx]; ring
      rw [haHat, haZero]
      exact htop z hz_Icc
    have hytop_hull : y_top ∈ convexHull ℝ (P.rowFeasibleRegion j) :=
      subset_convexHull ℝ (P.rowFeasibleRegion j) hytop_mem
    have hdt : 0 < t_u - t_L := sub_pos.mpr htu_gt
    set mu : ℝ := (tx - t_L) / (t_u - t_L)
    have hmu0 : 0 ≤ mu := div_nonneg (sub_nonneg.mpr htL_le) hdt.le
    have hmu1 : mu ≤ 1 :=
      (div_le_one hdt).mpr (sub_le_sub_right (hU.trans_le (htop z hz_Icc)).le t_L)
    have h1mu : 0 ≤ 1 - mu := sub_nonneg.mpr hmu1
    have hmu_sum : (1 - mu) + mu = 1 := sub_add_cancel 1 mu
    have hyL_eq : y_L = x + (t_L - tx) • v := by
      dsimp [y_L, y₁, y₂]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hsub1 : (1 - lam) * (H[r].1 - z) + lam * (H[r + 1].1 - z) = 0 := by linarith
      have hsub2 : (1 - lam) * (H[r].2 - tx) + lam * (H[r + 1].2 - tx) = t_L - tx := by
        dsimp [t_L]; linear_combination -tx * hlam_sum
      linear_combination (u i) * hsub1 + (v i) * hsub2 + (x i) * hlam_sum
    have hx_eq : x = (1 - mu) • y_L + mu • y_top := by
      rw [hyL_eq]
      dsimp [y_top]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hmu_t : (1 - mu) * (t_L - tx) + mu * (t_u - tx) = 0 := by
        dsimp [mu]; field_simp [hdt.ne']; ring
      linear_combination -(v i) * hmu_t - (x i) * hmu_sum
    rw [hx_eq]
    exact (convex_convexHull ℝ (P.rowFeasibleRegion j)) hyL_hull hytop_hull h1mu hmu0 hmu_sum

/-- Pure decoupled-box specialization of Theorem 2.6 (`arXiv.tex`, lines 351–365): if `P.X`
splits as a box-fiber `[z_j^d, z_j^u] × [t_d, t_u]` along biorthogonal directions `u, v` where
`t_d ≤ U_j^{p+1}(z) ≤ t_u` on `[z_j^d, z_j^u]`, then `P.lowerHullValidRegion j =
convexHull ℝ (P.rowFeasibleRegion j)` (and hence equals `P.limitRowQuantileClosure j`). -/
theorem lowerHullValidRegion_eq_convexHull_rowFeasibleRegion_of_boxFiber
    (P : RankOneJCCPProblem ι J S) (j : J) (hX : IsCompact P.X) (hXconv : Convex ℝ P.X)
    (hp : P.p < Fintype.card S)
    (hgp : LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j))
    (u v : ι → ℝ) (t_d t_u : ℝ)
    (hu1 : P.aHat j ⬝ᵥ u = 1) (hu0 : u ⬝ᵥ P.aZero j = 0)
    (hv1 : P.aHat j ⬝ᵥ v = 0) (hv0 : -(v ⬝ᵥ P.aZero j) = 1)
    (hrange : ∀ z ∈ Set.Icc (P.zLower j) (P.zUpper j),
      kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) z ∈ Set.Icc t_d t_u)
    (hfiber : ∀ x ∈ P.X, ∀ z ∈ Set.Icc (P.zLower j) (P.zUpper j), ∀ t ∈ Set.Icc t_d t_u,
      x + (z - P.aHat j ⬝ᵥ x) • u + (t + x ⬝ᵥ P.aZero j) • v ∈ P.X) :
    P.lowerHullValidRegion j = convexHull ℝ (P.rowFeasibleRegion j) := by
  refine P.lowerHullValidRegion_eq_convexHull_rowFeasibleRegion_of_fiberRealizable j hX hXconv
    hp hgp u v t_u hu1 hu0 hv1 hv0 (fun z hz ↦ (hrange z hz).2) (fun x hx ↦ ?_)
    (fun x hx h hh ↦ ?_)
  · have hz_Icc := P.dotProduct_mem_Icc hX hx j
    have htu_Icc : t_u ∈ Set.Icc t_d t_u := by
      have h0 := hrange (P.zLower j) ⟨le_rfl, hgp.lt.le⟩
      exact ⟨h0.1.trans h0.2, le_rfl⟩
    simpa using hfiber x hx (P.aHat j ⬝ᵥ x) hz_Icc t_u htu_Icc
  · have hh_z := P.fst_mem_Icc_of_mem_rowRiderHullVertices j hp hgp hh
    have hh_t := P.snd_eq_kUpperEnvelopeFun_of_mem_rowRiderHullVertices j hp hgp hh
    exact hfiber x hx h.1 hh_z h.2 (hh_t ▸ hrange h.1 hh_z)

/-- Quantile-closure limit equality (Corollary A.12, `\ref{cor:clausuramedianteVVII}`,
`arXiv.tex`, line 924) when `P.lowerHullValidRegion j = convexHull ℝ (P.rowFeasibleRegion j)`. -/
theorem lowerHullValidRegion_eq_limitRowQuantileClosure_of_eq_convexHull
    (P : RankOneJCCPProblem ι J S) (j : J) (hX : IsCompact P.X) (hXconv : Convex ℝ P.X)
    (hp : P.p < Fintype.card S)
    (heq : P.lowerHullValidRegion j = convexHull ℝ (P.rowFeasibleRegion j)) :
    P.lowerHullValidRegion j = P.limitRowQuantileClosure j ∧
      P.lowerHullValidRegion j = convexHull ℝ (P.upperEnvelopeRegion j) ∧
      Filter.Tendsto
        (fun r : ℕ ↦ Metric.hausdorffDist (P.rowQuantileClosure j r) (P.lowerHullValidRegion j))
        Filter.atTop (nhds 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [heq, P.limitRowQuantileClosure_eq_convexHull_rowFeasibleRegion j hp hX hXconv]
  · rw [heq, P.convexHull_upperEnvelopeRegion_eq_convexHull_rowFeasibleRegion j hp]
  · rw [heq]
    exact P.tendsto_hausdorffDist_rowQuantileClosure j hp hX hXconv

/-- Joint Theorem 2.6 convex-hull intersection equality across all rows `j : J` under
row-by-row biorthogonal fiber realizability. -/
theorem validCutIntersection_eq_iInter_convexHull_of_fiberRealizable [Nonempty J]
    (P : RankOneJCCPProblem ι J S) (hX : IsCompact P.X) (hXconv : Convex ℝ P.X)
    (hp : P.p < Fintype.card S)
    (hgp : ∀ j : J, LinesInGeneralPositionOn (P.Ω j) (P.b j) (P.zLower j) (P.zUpper j))
    (u v : J → ι → ℝ) (t_u : J → ℝ)
    (hu1 : ∀ j, P.aHat j ⬝ᵥ u j = 1) (hu0 : ∀ j, u j ⬝ᵥ P.aZero j = 0)
    (hv1 : ∀ j, P.aHat j ⬝ᵥ v j = 0) (hv0 : ∀ j, -(v j ⬝ᵥ P.aZero j) = 1)
    (htop : ∀ j, ∀ z ∈ Set.Icc (P.zLower j) (P.zUpper j),
      kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) z ≤ t_u j)
    (hcap : ∀ j, ∀ x ∈ P.X, x + (t_u j + x ⬝ᵥ P.aZero j) • v j ∈ P.X)
    (hvert : ∀ j, ∀ x ∈ P.X, ∀ h ∈ P.rowRiderHullVertices j,
      x + (h.1 - P.aHat j ⬝ᵥ x) • u j + (h.2 + x ⬝ᵥ P.aZero j) • v j ∈ P.X) :
    P.validCutIntersection = ⋂ j : J, convexHull ℝ (P.rowFeasibleRegion j) := by
  rw [P.validCutIntersection_eq_iInter]
  refine Set.iInter_congr fun j ↦ ?_
  exact P.lowerHullValidRegion_eq_convexHull_rowFeasibleRegion_of_fiberRealizable j hX hXconv hp
    (hgp j) (u j) (v j) (t_u j) (hu1 j) (hu0 j) (hv1 j) (hv0 j) (htop j) (hcap j) (hvert j)

end Theorem26

end RankOneJCCPProblem

/-! ### 4. Shared Line Family Helpers for the 2D Box Witness and Counterexample -/

private noncomputable def tentLineΩ : Fin 3 → ℝ := ![2, -2, 0]
private noncomputable def tentLineB : Fin 3 → ℝ := ![-1, -5, 4]

private lemma tentLines_generalPosition :
    LinesInGeneralPositionOn tentLineΩ tentLineB 0 2 := by
  rw [linesInGeneralPositionOn_iff]
  refine ⟨by norm_num, fun i j hij ↦ ?_, fun i j l hij hil hjl z _ ⟨h1, h2⟩ ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp [tentLineΩ, tentLineB, affineLineEval_apply] at hij ⊢ <;>
      norm_num at hij
  · fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp only [ne_eq, not_true_eq_false] at hij hil hjl
    all_goals simp [tentLineΩ, tentLineB, affineLineEval_apply] at h1 h2; linarith

private lemma tentLines_kUpperEnvelopeFun_eq {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 2) :
    kUpperEnvelopeFun tentLineΩ tentLineB 2 z = min (2 * z + 1) (-2 * z + 5) := by
  have h1 : (1 : ℕ) ≤ 2 := by decide
  have h2 : (2 : ℕ) ≤ Fintype.card (Fin 3) := by simp
  set m : ℝ := min (2 * z + 1) (-2 * z + 5)
  apply le_antisymm
  · rw [kUpperEnvelopeFun_le_iff tentLineΩ tentLineB h1 h2 z m]
    rcases le_total (2 * z + 1) (-2 * z + 5) with hle | hle
    · have hm : m = 2 * z + 1 := min_eq_left hle
      have hsub :
          {s : Fin 3 | m < affineLineEval (tentLineΩ s) (tentLineB s) z} ⊆ {(1 : Fin 3)} := by
        intro s hs; fin_cases s
        · simp [tentLineΩ, tentLineB, affineLineEval_apply, hm] at hs
        · rfl
        · simp [tentLineΩ, tentLineB, affineLineEval_apply, hm] at hs; linarith [hz.1]
      exact (Set.ncard_le_ncard hsub).trans_lt (by simp)
    · have hm : m = -2 * z + 5 := min_eq_right hle
      have hsub :
          {s : Fin 3 | m < affineLineEval (tentLineΩ s) (tentLineB s) z} ⊆ {(0 : Fin 3)} := by
        intro s hs; fin_cases s
        · rfl
        · simp [tentLineΩ, tentLineB, affineLineEval_apply, hm] at hs
        · simp [tentLineΩ, tentLineB, affineLineEval_apply, hm] at hs; linarith [hz.2]
      exact (Set.ncard_le_ncard hsub).trans_lt (by simp)
  · rw [le_kUpperEnvelopeFun_iff tentLineΩ tentLineB h1 h2 z m]
    have hpair : ({0, 1} : Set (Fin 3)).ncard = 2 := Set.ncard_pair (by decide)
    refine hpair.symm.le.trans (Set.ncard_le_ncard fun s hs ↦ ?_)
    rcases hs with rfl | rfl
    · simp [tentLineΩ, tentLineB, affineLineEval_apply, m]
    · simp [tentLineΩ, tentLineB, affineLineEval_apply, m]

/-! ### 5. Exact 2D Box Epigraph Instantiation (`[0, 2] × [0, 10]`) -/

/-- Non-convex 2D box epigraph instance on `X = [0, 2] × [0, 10]` where `â_j = (1, 0)` and
`a_j^0 = (0, -1)` decouple across the box coordinates, the `2`-upper envelope is the non-convex
tent `min (2 z + 1) (-2 z + 5)` on `[0, 2]`, and Theorem 2.6 / Corollary A.12 hold exactly. -/
noncomputable def boxEpigraphProblem : RankOneJCCPProblem (Fin 2) Unit (Fin 3) where
  f := fun x ↦ x 1
  X := {x : Fin 2 → ℝ | x 0 ∈ Set.Icc 0 2 ∧ x 1 ∈ Set.Icc 0 10}
  aZero := fun _ ↦ ![0, -1]
  aHat := fun _ ↦ ![1, 0]
  Ω := fun _ ↦ tentLineΩ
  b := fun _ ↦ tentLineB
  p := 1

private lemma boxEpigraphProblem_dot_hat (x : Fin 2 → ℝ) :
    boxEpigraphProblem.aHat () ⬝ᵥ x = x 0 := by
  simp [boxEpigraphProblem, dotProduct, Fin.sum_univ_two]

private lemma boxEpigraphProblem_dot_zero (x : Fin 2 → ℝ) :
    -(x ⬝ᵥ boxEpigraphProblem.aZero ()) = x 1 := by
  simp [boxEpigraphProblem, dotProduct, Fin.sum_univ_two]

theorem boxEpigraphProblem_isCompact : IsCompact boxEpigraphProblem.X := by
  have hEq : boxEpigraphProblem.X =
      Set.pi Set.univ (fun i : Fin 2 ↦ if i = 0 then Set.Icc (0 : ℝ) 2 else Set.Icc 0 10) := by
    ext x
    simp only [boxEpigraphProblem, Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · rintro ⟨h0, h1⟩ i; fin_cases i <;> assumption
    · intro h; exact ⟨by simpa using h 0, by simpa using h 1⟩
  rw [hEq]
  exact isCompact_univ_pi fun i ↦ by split_ifs <;> exact isCompact_Icc

theorem boxEpigraphProblem_convex : Convex ℝ boxEpigraphProblem.X := by
  rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ u v hu hv huv
  refine ⟨convex_Icc (0 : ℝ) 2 hx0 hy0 hu hv huv, convex_Icc (0 : ℝ) 10 hx1 hy1 hu hv huv⟩

theorem boxEpigraphProblem_zLower_zUpper :
    boxEpigraphProblem.zLower () = 0 ∧ boxEpigraphProblem.zUpper () = 2 := by
  rw [RankOneJCCPProblem.zLower_apply, RankOneJCCPProblem.zUpper_apply]
  refine ⟨IsLeast.csInf_eq ⟨⟨![0, 0], ⟨by norm_num [boxEpigraphProblem], by norm_num⟩, ?_⟩, ?_⟩,
    IsGreatest.csSup_eq ⟨⟨![2, 0], ⟨by norm_num [boxEpigraphProblem], by norm_num⟩, ?_⟩, ?_⟩⟩
  · simp [boxEpigraphProblem_dot_hat]
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only at hx ⊢
    rw [boxEpigraphProblem_dot_hat]
    dsimp only [boxEpigraphProblem] at hx
    exact hx.1.1
  · simp [boxEpigraphProblem_dot_hat]
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only at hx ⊢
    rw [boxEpigraphProblem_dot_hat]
    dsimp only [boxEpigraphProblem] at hx
    exact hx.1.2

theorem boxEpigraphProblem_generalPosition :
    LinesInGeneralPositionOn (boxEpigraphProblem.Ω ()) (boxEpigraphProblem.b ())
      (boxEpigraphProblem.zLower ()) (boxEpigraphProblem.zUpper ()) := by
  obtain ⟨hzL, hzU⟩ := boxEpigraphProblem_zLower_zUpper
  rw [hzL, hzU]
  exact tentLines_generalPosition

/-- Exact Theorem 2.6 equality on `boxEpigraphProblem`:
`lowerHullValidRegion () = convexHull ℝ (rowFeasibleRegion ())`. -/
theorem boxEpigraphProblem_lowerHullValidRegion_eq_convexHull :
    boxEpigraphProblem.lowerHullValidRegion () =
      convexHull ℝ (boxEpigraphProblem.rowFeasibleRegion ()) := by
  obtain ⟨hzL, hzU⟩ := boxEpigraphProblem_zLower_zUpper
  refine boxEpigraphProblem.lowerHullValidRegion_eq_convexHull_rowFeasibleRegion_of_boxFiber ()
    boxEpigraphProblem_isCompact boxEpigraphProblem_convex (by decide)
    boxEpigraphProblem_generalPosition ![1, 0] ![0, 1] 0 10
    (by simp [boxEpigraphProblem, dotProduct, Fin.sum_univ_two])
    (by simp [boxEpigraphProblem, dotProduct, Fin.sum_univ_two])
    (by simp [boxEpigraphProblem, dotProduct, Fin.sum_univ_two])
    (by simp [boxEpigraphProblem, dotProduct, Fin.sum_univ_two]) ?_ ?_
  · intro z hz
    rw [hzL, hzU] at hz
    dsimp only [boxEpigraphProblem]
    rw [tentLines_kUpperEnvelopeFun_eq hz]
    refine ⟨le_min (by linarith [hz.1]) (by linarith [hz.2]),
      (min_le_left _ _).trans (by linarith [hz.2])⟩
  · intro x _ z hz t ht
    rw [hzL, hzU] at hz
    rw [boxEpigraphProblem_dot_hat]
    have hx_zero : x ⬝ᵥ boxEpigraphProblem.aZero () = - x 1 := by
      simp [boxEpigraphProblem, dotProduct, Fin.sum_univ_two]
    rw [hx_zero]
    dsimp only [boxEpigraphProblem, Set.mem_ofPred_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ⟨by simpa using hz, by simpa using ht⟩

/-- Exact box characterization `lowerHullValidRegion () = [0, 2] × [1, 10]`, together with
Corollary A.12 (`limitRowQuantileClosure () = [0, 2] × [1, 10]`) and non-convexity of
`rowFeasibleRegion ()`. -/
theorem boxEpigraphProblem_summary :
    boxEpigraphProblem.lowerHullValidRegion () =
        {x : Fin 2 → ℝ | x 0 ∈ Set.Icc 0 2 ∧ x 1 ∈ Set.Icc 1 10} ∧
      boxEpigraphProblem.limitRowQuantileClosure () =
        {x : Fin 2 → ℝ | x 0 ∈ Set.Icc 0 2 ∧ x 1 ∈ Set.Icc 1 10} ∧
      ¬ Convex ℝ (boxEpigraphProblem.rowFeasibleRegion ()) ∧
      boxEpigraphProblem.rowFeasibleRegion () ⊂ boxEpigraphProblem.lowerHullValidRegion () := by
  have heq := boxEpigraphProblem_lowerHullValidRegion_eq_convexHull
  have hlim :=
    (boxEpigraphProblem.lowerHullValidRegion_eq_limitRowQuantileClosure_of_eq_convexHull ()
      boxEpigraphProblem_isCompact boxEpigraphProblem_convex (by decide) heq).1
  have hbox : convexHull ℝ (boxEpigraphProblem.rowFeasibleRegion ()) =
      {x : Fin 2 → ℝ | x 0 ∈ Set.Icc 0 2 ∧ x 1 ∈ Set.Icc 1 10} := by
    apply Set.Subset.antisymm
    · refine convexHull_min (fun x hx ↦ ?_) ?_
      · rw [← boxEpigraphProblem.upperEnvelopeRegion_eq_rowFeasibleRegion () (by decide),
          boxEpigraphProblem.mem_upperEnvelopeRegion_iff, boxEpigraphProblem_dot_hat,
          boxEpigraphProblem_dot_zero] at hx
        dsimp only [boxEpigraphProblem, Set.mem_ofPred_eq] at hx
        rw [tentLines_kUpperEnvelopeFun_eq hx.1.1] at hx
        have hmin1 : 1 ≤ min (2 * x 0 + 1) (-2 * x 0 + 5) :=
          le_min (by linarith [hx.1.1.1]) (by linarith [hx.1.1.2])
        exact ⟨hx.1.1, ⟨hmin1.trans hx.2, hx.1.2.2⟩⟩
      · rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ u v hu hv huv
        exact ⟨convex_Icc (0 : ℝ) 2 hx0 hy0 hu hv huv, convex_Icc (1 : ℝ) 10 hx1 hy1 hu hv huv⟩
    · intro x ⟨hx0, hx1⟩
      have h01 : (![0, 1] : Fin 2 → ℝ) ∈ boxEpigraphProblem.rowFeasibleRegion () := by
        rw [← boxEpigraphProblem.upperEnvelopeRegion_eq_rowFeasibleRegion () (by decide),
          boxEpigraphProblem.mem_upperEnvelopeRegion_iff, boxEpigraphProblem_dot_hat,
          boxEpigraphProblem_dot_zero]
        dsimp only [boxEpigraphProblem, Set.mem_ofPred_eq, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
        rw [tentLines_kUpperEnvelopeFun_eq ⟨le_rfl, by norm_num⟩]; norm_num
      have h21 : (![2, 1] : Fin 2 → ℝ) ∈ boxEpigraphProblem.rowFeasibleRegion () := by
        rw [← boxEpigraphProblem.upperEnvelopeRegion_eq_rowFeasibleRegion () (by decide),
          boxEpigraphProblem.mem_upperEnvelopeRegion_iff, boxEpigraphProblem_dot_hat,
          boxEpigraphProblem_dot_zero]
        dsimp only [boxEpigraphProblem, Set.mem_ofPred_eq, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
        rw [tentLines_kUpperEnvelopeFun_eq ⟨by norm_num, le_rfl⟩]; norm_num
      have htop : (![x 0, 10] : Fin 2 → ℝ) ∈ boxEpigraphProblem.rowFeasibleRegion () := by
        rw [← boxEpigraphProblem.upperEnvelopeRegion_eq_rowFeasibleRegion () (by decide),
          boxEpigraphProblem.mem_upperEnvelopeRegion_iff, boxEpigraphProblem_dot_hat,
          boxEpigraphProblem_dot_zero]
        dsimp only [boxEpigraphProblem, Set.mem_ofPred_eq, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        refine ⟨⟨hx0, by norm_num⟩, ?_⟩
        rw [tentLines_kUpperEnvelopeFun_eq hx0]
        exact (min_le_left _ _).trans (by linarith [hx0.2])
      let y_bot : Fin 2 → ℝ := ![x 0, 1]
      have hy_bot : y_bot ∈ convexHull ℝ (boxEpigraphProblem.rowFeasibleRegion ()) := by
        have hyb_eq : y_bot = (1 - x 0 / 2) • (![0, 1] : Fin 2 → ℝ) +
            (x 0 / 2) • (![2, 1] : Fin 2 → ℝ) := by
          ext i; fin_cases i <;> simp [y_bot]
        rw [hyb_eq]
        exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ h01) (subset_convexHull ℝ _ h21)
          (by linarith [hx0.2]) (by linarith [hx0.1]) (by ring)
      let mu : ℝ := (x 1 - 1) / 9
      have hx_comb : x = (1 - mu) • y_bot + mu • (![x 0, 10] : Fin 2 → ℝ) := by
        ext i; fin_cases i <;> simp [y_bot, mu] <;> field_simp <;> ring
      rw [hx_comb]
      exact (convex_convexHull ℝ _) hy_bot (subset_convexHull ℝ _ htop)
        (by dsimp [mu]; linarith [hx1.2]) (by dsimp [mu]; linarith [hx1.1]) (by ring)
  have hnc : ¬ Convex ℝ (boxEpigraphProblem.rowFeasibleRegion ()) := by
    intro hc
    have h01 : (![0, 1] : Fin 2 → ℝ) ∈ boxEpigraphProblem.rowFeasibleRegion () := by
      rw [← boxEpigraphProblem.upperEnvelopeRegion_eq_rowFeasibleRegion () (by decide),
        boxEpigraphProblem.mem_upperEnvelopeRegion_iff, boxEpigraphProblem_dot_hat,
        boxEpigraphProblem_dot_zero]
      dsimp only [boxEpigraphProblem, Set.mem_ofPred_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
      rw [tentLines_kUpperEnvelopeFun_eq ⟨le_rfl, by norm_num⟩]; norm_num
    have h21 : (![2, 1] : Fin 2 → ℝ) ∈ boxEpigraphProblem.rowFeasibleRegion () := by
      rw [← boxEpigraphProblem.upperEnvelopeRegion_eq_rowFeasibleRegion () (by decide),
        boxEpigraphProblem.mem_upperEnvelopeRegion_iff, boxEpigraphProblem_dot_hat,
        boxEpigraphProblem_dot_zero]
      dsimp only [boxEpigraphProblem, Set.mem_ofPred_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
      rw [tentLines_kUpperEnvelopeFun_eq ⟨by norm_num, le_rfl⟩]; norm_num
    have hmid := hc h01 h21 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    rw [← boxEpigraphProblem.upperEnvelopeRegion_eq_rowFeasibleRegion () (by decide),
      boxEpigraphProblem.mem_upperEnvelopeRegion_iff, boxEpigraphProblem_dot_hat,
      boxEpigraphProblem_dot_zero] at hmid
    have hmid_val := hmid.2
    dsimp only [boxEpigraphProblem] at hmid_val
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hmid_val
    rw [show (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 2 = 1 by ring,
      tentLines_kUpperEnvelopeFun_eq ⟨by norm_num, by norm_num⟩] at hmid_val
    norm_num at hmid_val
  refine ⟨heq.trans hbox, hlim.symm.trans (heq.trans hbox), hnc, ?_⟩
  refine ⟨boxEpigraphProblem.rowFeasibleRegion_subset_lowerHullValidRegion ()
    boxEpigraphProblem_isCompact (by decide) boxEpigraphProblem_generalPosition, fun hsub ↦ ?_⟩
  have h11 : (![1, 1] : Fin 2 → ℝ) ∈ boxEpigraphProblem.lowerHullValidRegion () := by
    rw [heq.trans hbox]; norm_num
  have hmem := hsub h11
  rw [← boxEpigraphProblem.upperEnvelopeRegion_eq_rowFeasibleRegion () (by decide),
    boxEpigraphProblem.mem_upperEnvelopeRegion_iff, boxEpigraphProblem_dot_hat,
    boxEpigraphProblem_dot_zero] at hmem
  have hle := hmem.2
  dsimp only [boxEpigraphProblem] at hle
  rw [tentLines_kUpperEnvelopeFun_eq ⟨by norm_num, by norm_num⟩] at hle
  norm_num at hle

/-! ### 6. Concrete 2D Counterexample to Unconditional Theorem 2.6 on `[0, 2]^2` -/

/-- Nonempty compact convex 2D rank-one JCCP on `X = [0, 2]^2` (`|J| = 1`, `|S| = 3`, `p = 1`)
under general position witnessing that Theorem 2.6 (`arXiv.tex`, lines 351–365) and Corollary A.12
(`arXiv.tex`, line 924) fail without a realizability condition coupling `X` to `(â_j, a_j^0)`:
here `â_j = (1, 0)` and `a_j^0 = (-1, 0)`, so `lowerHullValidRegion () = [1, 2] × [0, 2]` strictly
contains `convexHull ℝ (rowFeasibleRegion ()) = [5 / 3, 2] × [0, 2]`. -/
noncomputable def thm26Counterexample : RankOneJCCPProblem (Fin 2) Unit (Fin 3) where
  f := fun x ↦ x 0
  X := Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 2)
  aZero := fun _ ↦ ![-1, 0]
  aHat := fun _ ↦ ![1, 0]
  Ω := fun _ ↦ tentLineΩ
  b := fun _ ↦ tentLineB
  p := 1

private lemma thm26Counterexample_dot_hat (x : Fin 2 → ℝ) :
    thm26Counterexample.aHat () ⬝ᵥ x = x 0 := by
  simp [thm26Counterexample, dotProduct, Fin.sum_univ_two]

private lemma thm26Counterexample_dot_zero (x : Fin 2 → ℝ) :
    -(x ⬝ᵥ thm26Counterexample.aZero ()) = x 0 := by
  simp [thm26Counterexample, dotProduct, Fin.sum_univ_two]

theorem thm26Counterexample_X_nonempty : thm26Counterexample.X.Nonempty :=
  ⟨0, ⟨le_rfl, fun _ ↦ by norm_num⟩⟩

theorem thm26Counterexample_X_isCompact : IsCompact thm26Counterexample.X :=
  isCompact_Icc

theorem thm26Counterexample_X_convex : Convex ℝ thm26Counterexample.X := by
  have hEq : thm26Counterexample.X = Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 2) := by
    ext x; simp [thm26Counterexample, Set.mem_Icc, Pi.le_def]
  rw [hEq]
  exact convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 2

theorem thm26Counterexample_zLower_zUpper :
    thm26Counterexample.zLower () = 0 ∧ thm26Counterexample.zUpper () = 2 := by
  rw [RankOneJCCPProblem.zLower_apply, RankOneJCCPProblem.zUpper_apply]
  refine ⟨IsLeast.csInf_eq ⟨⟨0, ⟨le_rfl, fun _ ↦ by norm_num [thm26Counterexample]⟩, ?_⟩, ?_⟩,
    IsGreatest.csSup_eq ⟨⟨fun _ ↦ 2, ⟨fun _ ↦ by norm_num [thm26Counterexample], le_rfl⟩, ?_⟩,
      ?_⟩⟩
  · simp
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only at hx ⊢
    rw [thm26Counterexample_dot_hat]
    dsimp only [thm26Counterexample] at hx
    exact hx.1 0
  · simp [thm26Counterexample_dot_hat]
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only at hx ⊢
    rw [thm26Counterexample_dot_hat]
    dsimp only [thm26Counterexample] at hx
    exact hx.2 0

theorem thm26Counterexample_generalPosition :
    LinesInGeneralPositionOn (thm26Counterexample.Ω ()) (thm26Counterexample.b ())
      (thm26Counterexample.zLower ()) (thm26Counterexample.zUpper ()) := by
  obtain ⟨hzL, hzU⟩ := thm26Counterexample_zLower_zUpper
  rw [hzL, hzU]
  exact tentLines_generalPosition

/-- Exact single-row feasible region `ℱℛ = [5 / 3, 2] × [0, 2]` of `thm26Counterexample`. -/
theorem thm26Counterexample_rowFeasibleRegion_eq :
    thm26Counterexample.rowFeasibleRegion () =
      {x : Fin 2 → ℝ | x ∈ thm26Counterexample.X ∧ 5 / 3 ≤ x 0} := by
  ext x
  rw [← thm26Counterexample.upperEnvelopeRegion_eq_rowFeasibleRegion () (by decide),
    thm26Counterexample.mem_upperEnvelopeRegion_iff, thm26Counterexample_dot_hat,
    thm26Counterexample_dot_zero, Set.mem_ofPred_eq]
  refine and_congr_right fun hx ↦ ?_
  have hxI : x 0 ∈ Set.Icc (0 : ℝ) 2 := ⟨hx.1 0, hx.2 0⟩
  dsimp only [thm26Counterexample]
  rw [tentLines_kUpperEnvelopeFun_eq hxI]
  constructor
  · intro hmin
    rcases min_le_iff.mp hmin with h1 | h2 <;> linarith [hxI.1]
  · intro hge
    exact (min_le_right _ _).trans (by linarith)

/-- Exact convex hull `conv(ℱℛ) = [5 / 3, 2] × [0, 2]` of `thm26Counterexample`. -/
theorem thm26Counterexample_convexHull_rowFeasibleRegion_eq :
    convexHull ℝ (thm26Counterexample.rowFeasibleRegion ()) =
      {x : Fin 2 → ℝ | x ∈ thm26Counterexample.X ∧ 5 / 3 ≤ x 0} := by
  rw [thm26Counterexample_rowFeasibleRegion_eq]
  refine Convex.convexHull_eq ?_
  rintro x ⟨hxX, hx0⟩ y ⟨hyX, hy0⟩ u v hu hv huv
  refine ⟨thm26Counterexample_X_convex hxX hyX hu hv huv, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith

/-- The point `![1, 0]` belongs to `thm26Counterexample.lowerHullValidRegion ()`. -/
theorem thm26Counterexample_witness_mem_lowerHullValidRegion :
    (![1, 0] : Fin 2 → ℝ) ∈ thm26Counterexample.lowerHullValidRegion () := by
  obtain ⟨hzL, hzU⟩ := thm26Counterexample_zLower_zUpper
  have hgp := thm26Counterexample_generalPosition
  set pts := riderVertices (thm26Counterexample.Ω ()) (thm26Counterexample.b ())
    (thm26Counterexample.p + 1) (thm26Counterexample.zLower ()) (thm26Counterexample.zUpper ())
  have hk1 : 1 ≤ thm26Counterexample.p + 1 := by decide
  have hk2 : thm26Counterexample.p + 1 ≤ Fintype.card (Fin 3) := by decide
  have h2_pts : 2 ≤ pts.length := two_le_length_riderVertices hgp hk1 hk2
  have h0_lt : 0 < pts.length := Nat.lt_of_lt_of_le (by decide) h2_pts
  have hchain_pts : List.IsChain (fun p q : ℝ × ℝ ↦ p.1 < q.1) pts :=
    riderVertices_isChain_fst_lt hgp hk1 hk2
  have h0_eq : pts[0]'h0_lt = (0, 1) := by
    rw [riderVertices_getElem_zero hgp hk1 hk2, hzL]
    dsimp only [thm26Counterexample]
    rw [tentLines_kUpperEnvelopeFun_eq ⟨le_rfl, by norm_num⟩]; norm_num
  have hlast_eq : pts.getLast (riderVertices_ne_nil hgp hk1 hk2) = (2, 1) := by
    rw [riderVertices_getLast_eq hgp hk1 hk2, hzU]
    dsimp only [thm26Counterexample]
    rw [tentLines_kUpperEnvelopeFun_eq ⟨by norm_num, le_rfl⟩]; norm_num
  rw [RankOneJCCPProblem.mem_lowerHullValidRegion_iff,
    RankOneJCCPProblem.satisfiesLowerHullCuts_iff]
  refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [thm26Counterexample],
    fun i ↦ by fin_cases i <;> norm_num [thm26Counterexample]⟩, ?_⟩
  intro r hr
  rw [thm26Counterexample_dot_hat, thm26Counterexample_dot_zero]
  have hr' : r + 1 < (jarvisMarchLowerHull pts).length := by
    simpa [RankOneJCCPProblem.rowRiderHullVertices_def] using hr
  have hle0 := secantEval_jarvisMarchLowerHull_le hchain_pts hr'
    (h0_eq ▸ List.getElem_mem h0_lt)
  have hle2 := secantEval_jarvisMarchLowerHull_le hchain_pts hr'
    (hlast_eq ▸ List.getLast_mem _)
  dsimp only at hle0 hle2
  have hcomb : secantEval (jarvisMarchLowerHull pts)[r] (jarvisMarchLowerHull pts)[r + 1]
      ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 2) =
      (1 / 2 : ℝ) * secantEval (jarvisMarchLowerHull pts)[r]
        (jarvisMarchLowerHull pts)[r + 1] 0 +
      (1 / 2 : ℝ) * secantEval (jarvisMarchLowerHull pts)[r]
        (jarvisMarchLowerHull pts)[r + 1] 2 :=
    secantEval_affine_comb _ _ (by norm_num)
  have heval1 : (![1, 0] : Fin 2 → ℝ) 0 = 1 := by simp
  rw [heval1]
  change secantEval (jarvisMarchLowerHull pts)[r] (jarvisMarchLowerHull pts)[r + 1] 1 ≤ 1
  rw [show (1 : ℝ) = (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 2 by ring, hcomb]
  linarith

/-- Formal discrepancy theorem refuting the unconditional reverse inclusion of Theorem 2.6
(`arXiv.tex`, lines 351–365) and Corollary A.12 (`arXiv.tex`, line 924):
1. `![1, 0] ∈ lowerHullValidRegion ()` yet `![1, 0] ∉ convexHull ℝ (rowFeasibleRegion ())`;
2. `convexHull ℝ (rowFeasibleRegion ()) ⊂ lowerHullValidRegion ()` (strict containment);
3. `limitRowQuantileClosure () ⊂ lowerHullValidRegion ()`;
4. `validCutIntersection ≠ ⋂ j, convexHull ℝ (rowFeasibleRegion j)`;
5. `sInf (f '' lowerHullValidRegion ()) = 1 < 5 / 3 = sInf (f '' convexHull ℝ (ℱℛ ()))`. -/
theorem thm26Counterexample_discrepancy :
    (![1, 0] : Fin 2 → ℝ) ∈ thm26Counterexample.lowerHullValidRegion () ∧
      (![1, 0] : Fin 2 → ℝ) ∉ convexHull ℝ (thm26Counterexample.rowFeasibleRegion ()) ∧
      convexHull ℝ (thm26Counterexample.rowFeasibleRegion ()) ⊂
        thm26Counterexample.lowerHullValidRegion () ∧
      thm26Counterexample.limitRowQuantileClosure () ⊂
        thm26Counterexample.lowerHullValidRegion () ∧
      thm26Counterexample.validCutIntersection ≠
        ⋂ j : Unit, convexHull ℝ (thm26Counterexample.rowFeasibleRegion j) ∧
      sInf (thm26Counterexample.f '' thm26Counterexample.lowerHullValidRegion ()) = 1 ∧
      sInf (thm26Counterexample.f '' convexHull ℝ (thm26Counterexample.rowFeasibleRegion ())) =
        5 / 3 := by
  have hw_mem := thm26Counterexample_witness_mem_lowerHullValidRegion
  have hconv_eq := thm26Counterexample_convexHull_rowFeasibleRegion_eq
  have hw_not_mem :
      (![1, 0] : Fin 2 → ℝ) ∉ convexHull ℝ (thm26Counterexample.rowFeasibleRegion ()) := by
    rw [hconv_eq]
    intro h
    have hge := h.2
    norm_num at hge
  have hssub_conv : convexHull ℝ (thm26Counterexample.rowFeasibleRegion ()) ⊂
      thm26Counterexample.lowerHullValidRegion () :=
    ⟨thm26Counterexample.convexHull_rowFeasibleRegion_subset_lowerHullValidRegion ()
      thm26Counterexample_X_isCompact thm26Counterexample_X_convex (by decide)
      thm26Counterexample_generalPosition, fun hsub ↦ hw_not_mem (hsub hw_mem)⟩
  have hlim_eq : thm26Counterexample.limitRowQuantileClosure () =
      convexHull ℝ (thm26Counterexample.rowFeasibleRegion ()) :=
    thm26Counterexample.limitRowQuantileClosure_eq_convexHull_rowFeasibleRegion () (by decide)
      thm26Counterexample_X_isCompact thm26Counterexample_X_convex
  have hne_inter : thm26Counterexample.validCutIntersection ≠
      ⋂ j : Unit, convexHull ℝ (thm26Counterexample.rowFeasibleRegion j) := by
    rw [thm26Counterexample.validCutIntersection_eq_iInter]
    intro heq
    have hL : (⋂ j : Unit, thm26Counterexample.lowerHullValidRegion j) =
        thm26Counterexample.lowerHullValidRegion () := by
      ext x
      exact ⟨fun h ↦ (Set.mem_iInter.mp h) (), fun h ↦ Set.mem_iInter.mpr fun _ ↦ h⟩
    have hR : (⋂ j : Unit, convexHull ℝ (thm26Counterexample.rowFeasibleRegion j)) =
        convexHull ℝ (thm26Counterexample.rowFeasibleRegion ()) := by
      ext x
      exact ⟨fun h ↦ (Set.mem_iInter.mp h) (), fun h ↦ Set.mem_iInter.mpr fun _ ↦ h⟩
    rw [hL, hR] at heq
    exact hssub_conv.2 heq.le
  have hsInf_low :
      sInf (thm26Counterexample.f '' thm26Counterexample.lowerHullValidRegion ()) = 1 := by
    refine IsLeast.csInf_eq ⟨⟨![1, 0], hw_mem, by simp [thm26Counterexample]⟩, ?_⟩
    rintro _ ⟨x, hxL, rfl⟩
    have hx_mem := ((RankOneJCCPProblem.mem_lowerHullValidRegion_iff _ _ _).mp hxL).1
    have hgp := thm26Counterexample_generalPosition
    obtain ⟨hzL, hzU⟩ := thm26Counterexample_zLower_zUpper
    have hlen : 2 ≤ (thm26Counterexample.rowRiderHullVertices ()).length :=
      thm26Counterexample.two_le_length_rowRiderHullVertices () (by decide) hgp
    have hchain := thm26Counterexample.rowRiderHullVertices_isChain_fst_lt () (by decide) hgp
    have hlast_eq : (thm26Counterexample.rowRiderHullVertices ()).getLast
        (thm26Counterexample.rowRiderHullVertices_ne_nil () (by decide) hgp) = (2, 1) := by
      rw [thm26Counterexample.rowRiderHullVertices_getLast () (by decide) hgp, hzU]
      dsimp only [thm26Counterexample]
      rw [tentLines_kUpperEnvelopeFun_eq ⟨by norm_num, le_rfl⟩]; norm_num
    have h0_eq : (thm26Counterexample.rowRiderHullVertices ())[0]'(by omega) = (0, 1) := by
      rw [thm26Counterexample.rowRiderHullVertices_getElem_zero () (by decide) hgp, hzL]
      dsimp only [thm26Counterexample]
      rw [tentLines_kUpperEnvelopeFun_eq ⟨le_rfl, by norm_num⟩]; norm_num
    have hz_Icc : x 0 ∈ Set.Icc (0 : ℝ) 2 := ⟨hx_mem.1 0, hx_mem.2 0⟩
    have h0_fst : ((thm26Counterexample.rowRiderHullVertices ())[0]'(by omega)).1 = 0 := by
      rw [h0_eq]
    have hlast_fst : ((thm26Counterexample.rowRiderHullVertices ()).getLast
        (List.length_pos_iff.mp (by omega))).1 = 2 := by
      rw [hlast_eq]
    obtain ⟨r, hr, hseg⟩ := exists_segment_of_isChain_lt_local
      (thm26Counterexample.rowRiderHullVertices ()) hlen hchain (z := x 0)
      (h0_fst.symm ▸ hz_Icc.1) (hlast_fst.symm ▸ hz_Icc.2)
    have hcut_r := ((RankOneJCCPProblem.mem_lowerHullValidRegion_iff _ _ _).mp hxL).2 r hr
    rw [thm26Counterexample_dot_hat, thm26Counterexample_dot_zero] at hcut_r
    have hr0_snd : 1 ≤ (thm26Counterexample.rowRiderHullVertices ())[r].2 := by
      have hm := thm26Counterexample.snd_eq_kUpperEnvelopeFun_of_mem_rowRiderHullVertices ()
        (by decide) hgp (List.getElem_mem (n := r) (by omega))
      have hz0 := thm26Counterexample.fst_mem_Icc_of_mem_rowRiderHullVertices ()
        (by decide) hgp (List.getElem_mem (n := r) (by omega))
      rw [hzL, hzU] at hz0
      have hΩ : thm26Counterexample.Ω () = tentLineΩ := by rfl
      have hb : thm26Counterexample.b () = tentLineB := by rfl
      have hp2 : thm26Counterexample.p + 1 = 2 := by decide
      rw [hm, hΩ, hb, hp2, tentLines_kUpperEnvelopeFun_eq hz0]
      exact le_min (by linarith [hz0.1]) (by linarith [hz0.2])
    have hr1_snd : 1 ≤ (thm26Counterexample.rowRiderHullVertices ())[r + 1].2 := by
      have hm := thm26Counterexample.snd_eq_kUpperEnvelopeFun_of_mem_rowRiderHullVertices ()
        (by decide) hgp (List.getElem_mem (n := r + 1) hr)
      have hz1 := thm26Counterexample.fst_mem_Icc_of_mem_rowRiderHullVertices ()
        (by decide) hgp (List.getElem_mem (n := r + 1) hr)
      rw [hzL, hzU] at hz1
      have hΩ : thm26Counterexample.Ω () = tentLineΩ := by rfl
      have hb : thm26Counterexample.b () = tentLineB := by rfl
      have hp2 : thm26Counterexample.p + 1 = 2 := by decide
      rw [hm, hΩ, hb, hp2, tentLines_kUpperEnvelopeFun_eq hz1]
      exact le_min (by linarith [hz1.1]) (by linarith [hz1.2])
    have hlt_H : (thm26Counterexample.rowRiderHullVertices ())[r].1 <
        (thm26Counterexample.rowRiderHullVertices ())[r + 1].1 := by
      rw [List.isChain_iff_getElem] at hchain; exact hchain r hr
    have hdx : 0 < (thm26Counterexample.rowRiderHullVertices ())[r + 1].1 -
        (thm26Counterexample.rowRiderHullVertices ())[r].1 := sub_pos.mpr hlt_H
    set t : ℝ := (x 0 - (thm26Counterexample.rowRiderHullVertices ())[r].1) /
      ((thm26Counterexample.rowRiderHullVertices ())[r + 1].1 -
        (thm26Counterexample.rowRiderHullVertices ())[r].1)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hseg.1) hdx.le
    have ht1 : t ≤ 1 := (div_le_one hdx).mpr (sub_le_sub_right hseg.2 _)
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
    have hx_comb : x 0 = (1 - t) * (thm26Counterexample.rowRiderHullVertices ())[r].1 +
        t * (thm26Counterexample.rowRiderHullVertices ())[r + 1].1 := by
      dsimp [t]; field_simp [hdx.ne']; ring
    have hsec_ge : 1 ≤ secantEval (thm26Counterexample.rowRiderHullVertices ())[r]
        (thm26Counterexample.rowRiderHullVertices ())[r + 1] (x 0) := by
      rw [hx_comb, secantEval_affine_comb _ _ hsum, secantEval_fst, secantEval_snd hlt_H.ne]
      nlinarith
    exact hsec_ge.trans hcut_r
  have hsInf_conv :
      sInf (thm26Counterexample.f '' convexHull ℝ (thm26Counterexample.rowFeasibleRegion ())) =
        5 / 3 := by
    rw [hconv_eq]
    refine IsLeast.csInf_eq ⟨⟨![5 / 3, 0], ⟨⟨fun i ↦ by fin_cases i <;> norm_num,
        fun i ↦ by fin_cases i <;> norm_num⟩, le_rfl⟩, by simp [thm26Counterexample]⟩, ?_⟩
    rintro _ ⟨x, ⟨_, hge⟩, rfl⟩
    exact hge
  exact ⟨hw_mem, hw_not_mem, hssub_conv, hlim_eq ▸ hssub_conv, hne_inter, hsInf_low, hsInf_conv⟩

end Papers.arxiv_2205_03370
