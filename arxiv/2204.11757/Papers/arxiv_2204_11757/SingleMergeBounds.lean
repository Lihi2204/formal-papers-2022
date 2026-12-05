module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Brissette, Andy Huang, George
   Slota, "Parallel coarsening of graph data with spectral guarantees", arXiv:2204.11757,
   https://arxiv.org/abs/2204.11757. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11757.Defs
public import Papers.arxiv_2204_11757.SpectralLift

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Merge Spectral Coarsening Bounds and Repaired Theorem 1 (`arXiv:2204.11757`)

This module proves:

1. **Degree-weighted coarsening isometry** `degIsometry G π` and the exact rank-at-most-2
   orthogonal-projection identity for a single pairwise merge:
   `degIsometry G (pairMergeProj u v) * M(G_c) * (degIsometry G (pairMergeProj u v))ᵀ = Π_+ M Π_+`.
2. **Exact vector-norm and rank-2 quadratic-form bounds**:
   `‖M *ᵥ eMinus‖_2² ≤ (1/2) ‖w_u/d_u - w_v/d_v‖_1` and
   `|yᵀ (M - Π_+ M Π_+) y| ≤ (2/√3) ‖M *ᵥ eMinus‖_2 (yᵀ y)`.
3. **Repaired Theorem 1** (`thm:approx1`, `main.tex:113-116`):
   - `theorem1_repaired_sqrt`: universal sharp square-root bound `‖Λ - Λ̂‖_∞ ≤ √(2 ε / 3)`.
   - `theorem1_repaired_sqrt_loopless_nonadj`: sharper bound `‖Λ - Λ̂‖_∞ ≤ √(ε / 2)` when
     `w(u, u) = w(v, v) = w(u, v) = 0` (attained with equality in `Counterexamples.lean`).
   - `theorem1_exact_twins`: exact spectral preservation `Λ = Λ̂` when `w_u / d_u = w_v / d_v`.
   - `theorem1_linear_of_degRatio` and `theorem1_regular_linear`: the literal linear bound
     `‖Λ - Λ̂‖_∞ ≤ ε` holds for regular graphs and whenever `d_u d_v ≤ (3/4) (d_u + d_v) d_min`.
4. **Theorem 2 Proof Parts 1 & 2** (`main.tex:127-134`):
   - `merge_normalized_adj_diff_eq` and `merge_normalized_adj_diff_le`:
     `‖w_a/d_a - (w_a + w_b)/(d_a + d_b)‖_1 ≤ ε / (d_a/d_b + 1) ≤ ε`.
   - `sequential_merge_l1_discrepancy_le`: after `k - 1` merges of discrepancy `≤ ε`, the next
     pair of distinct supernodes has `ℓ_1` discrepancy at most `k ε` in the coarsened graph.
5. **Repaired Theorem 2** (`thm:approx2`, `main.tex:122-125`):
   - `theorem2_repaired_sqrt`: for any list of `s` merges with pairwise discrepancy `≤ ε`,
     `‖Λ(G) - Λ(Ĝ_s)‖_∞ ≤ ∑_{k=0}^{s-1} √(2 (k + 1) ε / 3)`.
6. **Algorithm 1 (`alg:approxgreedy`, `main.tex:139-158`)**: formal edge-fitness ordering and
   spectral guarantee `approxGreedy_spectral_bound`.
-/

public section

open Finset Matrix

namespace Papers.arxiv_2204_11757

namespace SymmetricWeightGraph

/-! ### 1. Degree-Weighted Coarsening Isometry and Single-Pair Projection -/

section DegreeIsometry

variable {V Vc : Type*} [Fintype V] [Fintype Vc]

/-- The degree-weighted column-orthonormal isometry `Q_deg : Matrix V Vc ℝ` sending supernode `c`
to `x ↦ √(d_x / d_c) · 1_{π x = c}`. -/
noncomputable def degIsometry (G : SymmetricWeightGraph V) (π : V → Vc) : Matrix V Vc ℝ :=
  let _ := Classical.decEq Vc
  Matrix.of fun u c ↦
    if π u = c then
      Real.sqrt (G.weightedDegree u) / Real.sqrt ((G.coarsen π).weightedDegree c)
    else 0

theorem degIsometry_apply [DecidableEq Vc] (G : SymmetricWeightGraph V) (π : V → Vc)
    (u : V) (c : Vc) :
    degIsometry G π u c =
      if π u = c then
        Real.sqrt (G.weightedDegree u) / Real.sqrt ((G.coarsen π).weightedDegree c)
      else 0 := by
  classical
  unfold degIsometry
  simp only [Matrix.of_apply]
  congr!

/-- For `G.HasPosDegrees` and surjective `π`, `degIsometry G π` has orthonormal columns:
`Q_degᵀ * Q_deg = 1`. -/
theorem degIsometry_transpose_mul [DecidableEq Vc] {G : SymmetricWeightGraph V} {π : V → Vc}
    (hpos : G.HasPosDegrees) (hπ : Function.Surjective π) :
    (degIsometry G π)ᵀ * degIsometry G π = 1 := by
  ext c₁ c₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, degIsometry_apply]
  by_cases h : c₁ = c₂
  · subst h
    simp only [↓reduceIte]
    have hdc : 0 < (G.coarsen π).weightedDegree c₁ := (coarsen_hasPosDegrees hpos hπ).pos c₁
    calc ∑ u : V,
            (if π u = c₁ then
              Real.sqrt (G.weightedDegree u) / Real.sqrt ((G.coarsen π).weightedDegree c₁)
            else 0) *
            (if π u = c₁ then
              Real.sqrt (G.weightedDegree u) / Real.sqrt ((G.coarsen π).weightedDegree c₁)
            else 0)
        = ∑ u : V, if π u = c₁ then G.weightedDegree u / (G.coarsen π).weightedDegree c₁
            else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            split_ifs
            · rw [← sq, div_pow, Real.sq_sqrt (hpos.pos u).le, Real.sq_sqrt hdc.le]
            · simp
      _ = ∑ u ∈ fiber π c₁, G.weightedDegree u / (G.coarsen π).weightedDegree c₁ := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext u; simp [mem_fiber]
      _ = (∑ u ∈ fiber π c₁, G.weightedDegree u) / (G.coarsen π).weightedDegree c₁ :=
            (Finset.sum_div _ _ _).symm
      _ = 1 := by rw [← coarsen_weightedDegree, div_self hdc.ne']
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) h
    · simp
    · simp
    · simp

/-- Exact compression identity: `Q_degᵀ * M(G) * Q_deg = M(G.coarsen π)`. -/
theorem degIsometry_transpose_mul_normAdjMatrix_mul {G : SymmetricWeightGraph V} {π : V → Vc}
    (hpos : G.HasPosDegrees) :
    (degIsometry G π)ᵀ * G.normAdjMatrix * degIsometry G π = (G.coarsen π).normAdjMatrix := by
  classical
  ext c₁ c₂
  rw [Matrix.mul_apply, normAdjMatrix_apply, coarsen_weight]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, degIsometry_apply, normAdjMatrix_apply]
  have hinner : ∀ y : V,
      (∑ x : V,
          (if π x = c₁ then
            Real.sqrt (G.weightedDegree x) / Real.sqrt ((G.coarsen π).weightedDegree c₁)
          else 0) *
          (G.weight x y / (Real.sqrt (G.weightedDegree x) * Real.sqrt (G.weightedDegree y)))) *
        (if π y = c₂ then
          Real.sqrt (G.weightedDegree y) / Real.sqrt ((G.coarsen π).weightedDegree c₂)
        else 0) =
      if π y = c₂ then
        (∑ x ∈ fiber π c₁, G.weight x y) /
          (Real.sqrt ((G.coarsen π).weightedDegree c₁) *
            Real.sqrt ((G.coarsen π).weightedDegree c₂))
      else 0 := by
    intro y
    split_ifs with hy
    · have hsy : Real.sqrt (G.weightedDegree y) ≠ 0 := (Real.sqrt_pos.mpr (hpos.pos y)).ne'
      have hx :
          ∑ x : V,
              (if π x = c₁ then
                Real.sqrt (G.weightedDegree x) / Real.sqrt ((G.coarsen π).weightedDegree c₁)
              else 0) *
              (G.weight x y / (Real.sqrt (G.weightedDegree x) * Real.sqrt (G.weightedDegree y))) =
            (∑ x ∈ fiber π c₁, G.weight x y) /
              (Real.sqrt ((G.coarsen π).weightedDegree c₁) * Real.sqrt (G.weightedDegree y)) := by
        calc ∑ x : V,
                (if π x = c₁ then
                  Real.sqrt (G.weightedDegree x) / Real.sqrt ((G.coarsen π).weightedDegree c₁)
                else 0) *
                (G.weight x y /
                  (Real.sqrt (G.weightedDegree x) * Real.sqrt (G.weightedDegree y)))
            = ∑ x : V, if π x = c₁ then
                G.weight x y /
                  (Real.sqrt ((G.coarsen π).weightedDegree c₁) * Real.sqrt (G.weightedDegree y))
              else 0 := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                split_ifs
                · have hsx : Real.sqrt (G.weightedDegree x) ≠ 0 :=
                    (Real.sqrt_pos.mpr (hpos.pos x)).ne'
                  field_simp [hsx, hsy]
                · simp
          _ = ∑ x ∈ fiber π c₁,
                G.weight x y /
                  (Real.sqrt ((G.coarsen π).weightedDegree c₁) *
                    Real.sqrt (G.weightedDegree y)) := by
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ ↦ rfl
                ext x; simp [mem_fiber]
          _ = (∑ x ∈ fiber π c₁, G.weight x y) /
                (Real.sqrt ((G.coarsen π).weightedDegree c₁) * Real.sqrt (G.weightedDegree y)) :=
                (Finset.sum_div _ _ _).symm
      rw [hx]
      field_simp [hsy]
    · simp
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun y : V ↦ π y = c₂) = fiber π c₂ := by
    ext y; simp [mem_fiber]
  rw [hfilt, ← Finset.sum_div, Finset.sum_comm]

/-- The antisymmetric degree-weighted unit vector `e_-` supported on `{u, v}`:
`e_-(u) = √d_v / √(d_u + d_v)`, `e_-(v) = -√d_u / √(d_u + d_v)`, `0` elsewhere. -/
noncomputable def eMinus [DecidableEq V] (G : SymmetricWeightGraph V) (u v : V) : V → ℝ :=
  fun x ↦
    if x = u then
      Real.sqrt (G.weightedDegree v) / Real.sqrt (G.weightedDegree u + G.weightedDegree v)
    else if x = v then
      -Real.sqrt (G.weightedDegree u) / Real.sqrt (G.weightedDegree u + G.weightedDegree v)
    else 0

/-- For distinct vertices `u ≠ v` with positive degrees, `eMinus G u v` has unit `ℓ_2` norm. -/
theorem eMinus_dotProduct_self [DecidableEq V] {G : SymmetricWeightGraph V} {u v : V}
    (hpos : G.HasPosDegrees) (huv : u ≠ v) :
    eMinus G u v ⬝ᵥ eMinus G u v = 1 := by
  have hdu : 0 < G.weightedDegree u := hpos.pos u
  have hdv : 0 < G.weightedDegree v := hpos.pos v
  have hsum : 0 < G.weightedDegree u + G.weightedDegree v := add_pos hdu hdv
  rw [dotProduct]
  have hsupp : ∀ x : V, x ∉ ({u, v} : Finset V) → eMinus G u v x * eMinus G u v x = 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [eMinus, hx.1, hx.2]
  rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset V)) (fun x _ hx ↦ hsupp x hx),
    Finset.sum_pair huv]
  simp only [eMinus, ↓reduceIte, huv.symm]
  have h1 : (Real.sqrt (G.weightedDegree v) / Real.sqrt (G.weightedDegree u + G.weightedDegree v)) *
      (Real.sqrt (G.weightedDegree v) / Real.sqrt (G.weightedDegree u + G.weightedDegree v)) =
      G.weightedDegree v / (G.weightedDegree u + G.weightedDegree v) := by
    rw [← sq, div_pow, Real.sq_sqrt hdv.le, Real.sq_sqrt hsum.le]
  have h2 : (-Real.sqrt (G.weightedDegree u) /
        Real.sqrt (G.weightedDegree u + G.weightedDegree v)) *
      (-Real.sqrt (G.weightedDegree u) / Real.sqrt (G.weightedDegree u + G.weightedDegree v)) =
      G.weightedDegree u / (G.weightedDegree u + G.weightedDegree v) := by
    rw [← sq, div_pow, neg_sq, Real.sq_sqrt hdu.le, Real.sq_sqrt hsum.le]
  rw [h1, h2, ← add_div, add_comm, div_self hsum.ne']

/-- Orthogonal projection identity for a single pairwise merge:
`Q_deg * Q_degᵀ = 1 - e_- e_-ᵀ`. -/
theorem degIsometry_pairMerge_mul_transpose [DecidableEq V] {G : SymmetricWeightGraph V} {u v : V}
    (hpos : G.HasPosDegrees) (huv : u ≠ v) :
    degIsometry G (pairMergeProj u v) * (degIsometry G (pairMergeProj u v))ᵀ =
      1 - Matrix.vecMulVec (eMinus G u v) (eMinus G u v) := by
  classical
  have hdu : 0 < G.weightedDegree u := hpos.pos u
  have hdv : 0 < G.weightedDegree v := hpos.pos v
  have hsum : 0 < G.weightedDegree u + G.weightedDegree v := add_pos hdu hdv
  have hfib_u : fiber (pairMergeProj u v) (pairMergeProj u v u) = {u, v} := by
    ext x
    simp only [mem_fiber, pairMergeProj_eq_iff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hfib_other : ∀ x : V, x ≠ u → x ≠ v →
      fiber (pairMergeProj u v) (pairMergeProj u v x) = {x} := by
    intro x hxu hxv
    ext y
    simp only [mem_fiber, pairMergeProj_eq_iff, Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact absurd rfl hxv
      · exact absurd rfl hxu
    · rintro rfl; exact Or.inl rfl
  have hdc_u : (G.coarsen (pairMergeProj u v)).weightedDegree (pairMergeProj u v u) =
      G.weightedDegree u + G.weightedDegree v := by
    rw [coarsen_weightedDegree, hfib_u, Finset.sum_pair huv]
  have hdc_other : ∀ x : V, x ≠ u → x ≠ v →
      (G.coarsen (pairMergeProj u v)).weightedDegree (pairMergeProj u v x) =
        G.weightedDegree x := by
    intro x hxu hxv
    rw [coarsen_weightedDegree, hfib_other x hxu hxv, Finset.sum_singleton]
  have hpv : pairMergeProj u v v = pairMergeProj u v u :=
    (pairMergeProj_eq_iff u v v u).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  ext x y
  rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
  simp only [Matrix.transpose_apply, degIsometry_apply]
  have hsingle :
      ∑ c : Quotient (pairMergeSetoid u v),
          (if pairMergeProj u v x = c then
            Real.sqrt (G.weightedDegree x) /
              Real.sqrt ((G.coarsen (pairMergeProj u v)).weightedDegree c)
          else 0) *
          (if pairMergeProj u v y = c then
            Real.sqrt (G.weightedDegree y) /
              Real.sqrt ((G.coarsen (pairMergeProj u v)).weightedDegree c)
          else 0) =
      if pairMergeProj u v x = pairMergeProj u v y then
        (Real.sqrt (G.weightedDegree x) /
          Real.sqrt ((G.coarsen (pairMergeProj u v)).weightedDegree (pairMergeProj u v x))) *
        (Real.sqrt (G.weightedDegree y) /
          Real.sqrt ((G.coarsen (pairMergeProj u v)).weightedDegree (pairMergeProj u v x)))
      else 0 := by
    rw [Finset.sum_eq_single (pairMergeProj u v x)]
    · by_cases hxy : pairMergeProj u v x = pairMergeProj u v y
      · simp [hxy]
      · simp [hxy, Ne.symm hxy]
    · intro c _ hc; simp [Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsingle]
  by_cases hxu : x = u
  · subst x
    by_cases hyu : y = u
    · subst y
      simp only [↓reduceIte, hdc_u, eMinus]
      rw [← sq, ← sq, div_pow, div_pow, Real.sq_sqrt hdu.le, Real.sq_sqrt hdv.le,
        Real.sq_sqrt hsum.le]
      field_simp [hsum.ne']
      ring
    · by_cases hyv : y = v
      · subst y
        simp only [hpv, ↓reduceIte, huv, hdc_u, eMinus, huv.symm]
        ring
      · have hne : pairMergeProj u v u ≠ pairMergeProj u v y := by
          rw [ne_eq, pairMergeProj_eq_iff]
          rintro (rfl | ⟨_, rfl⟩ | ⟨h, _⟩)
          · exact hyu rfl
          · exact hyv rfl
          · exact huv h
        simp [hne, hyu, Ne.symm hyu, hyv, eMinus]
  · by_cases hxv : x = v
    · subst x
      by_cases hyu : y = u
      · subst y
        simp only [hpv, ↓reduceIte, huv.symm, hdc_u, eMinus]
        ring
      · by_cases hyv : y = v
        · subst y
          simp only [↓reduceIte, hpv, hdc_u, eMinus, huv.symm]
          rw [← sq, ← sq, div_pow, div_pow, neg_sq, Real.sq_sqrt hdu.le, Real.sq_sqrt hdv.le,
            Real.sq_sqrt hsum.le]
          field_simp [hsum.ne']
          ring
        · have hne : pairMergeProj u v v ≠ pairMergeProj u v y := by
            rw [ne_eq, pairMergeProj_eq_iff]
            rintro (rfl | ⟨h, _⟩ | ⟨_, rfl⟩)
            · exact hyv rfl
            · exact huv h.symm
            · exact hyu rfl
          simp [hne, hyu, hyv, Ne.symm hyv, eMinus]
    · by_cases hxy : x = y
      · subst y
        simp only [↓reduceIte, hdc_other x hxu hxv, eMinus, hxu, hxv, mul_zero, sub_zero]
        rw [div_self (Real.sqrt_pos.mpr (hpos.pos x)).ne', mul_one]
      · have hne : pairMergeProj u v x ≠ pairMergeProj u v y := by
          rw [ne_eq, pairMergeProj_eq_iff]
          rintro (rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩)
          · exact hxy rfl
          · exact hxu rfl
          · exact hxv rfl
        simp [hne, hxy, eMinus, hxu, hxv]

/-- Exact projection formula for a single pairwise merge:
`Q_deg * M(G.coarsenPair u v) * Q_degᵀ = Π_+ * M(G) * Π_+`. -/
theorem degIsometry_pairMerge_conj_eq_proj [DecidableEq V] {G : SymmetricWeightGraph V} {u v : V}
    (hpos : G.HasPosDegrees) (huv : u ≠ v) :
    degIsometry G (pairMergeProj u v) * (G.coarsenPair u v).normAdjMatrix *
        (degIsometry G (pairMergeProj u v))ᵀ =
      (1 - Matrix.vecMulVec (eMinus G u v) (eMinus G u v)) * G.normAdjMatrix *
        (1 - Matrix.vecMulVec (eMinus G u v) (eMinus G u v)) := by
  have hQ := degIsometry_pairMerge_mul_transpose hpos huv
  rw [coarsenPair_eq, ← degIsometry_transpose_mul_normAdjMatrix_mul hpos]
  calc degIsometry G (pairMergeProj u v) *
          ((degIsometry G (pairMergeProj u v))ᵀ * G.normAdjMatrix *
            degIsometry G (pairMergeProj u v)) *
          (degIsometry G (pairMergeProj u v))ᵀ
      = (degIsometry G (pairMergeProj u v) * (degIsometry G (pairMergeProj u v))ᵀ) *
          G.normAdjMatrix *
          (degIsometry G (pairMergeProj u v) * (degIsometry G (pairMergeProj u v))ᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = (1 - Matrix.vecMulVec (eMinus G u v) (eMinus G u v)) * G.normAdjMatrix *
          (1 - Matrix.vecMulVec (eMinus G u v) (eMinus G u v)) := by rw [hQ]

/-! ### 2. Exact Vector Norm Bound and Rank-2 Quadratic-Form Bound -/

/-- Exact entrywise formula for `(M(G) *ᵥ eMinus G u v) x`. -/
theorem normAdjMatrix_mulVec_eMinus_apply [DecidableEq V] {G : SymmetricWeightGraph V} {u v : V}
    (hpos : G.HasPosDegrees) (huv : u ≠ v) (x : V) :
    (G.normAdjMatrix *ᵥ eMinus G u v) x =
      (Real.sqrt (G.weightedDegree u) * Real.sqrt (G.weightedDegree v) /
        (Real.sqrt (G.weightedDegree u + G.weightedDegree v) * Real.sqrt (G.weightedDegree x))) *
        (G.normAdjVec u x - G.normAdjVec v x) := by
  have hdu : 0 < G.weightedDegree u := hpos.pos u
  have hdv : 0 < G.weightedDegree v := hpos.pos v
  have hdx : 0 < G.weightedDegree x := hpos.pos x
  have hsum : 0 < G.weightedDegree u + G.weightedDegree v := add_pos hdu hdv
  have hsu : Real.sqrt (G.weightedDegree u) ≠ 0 := (Real.sqrt_pos.mpr hdu).ne'
  have hsv : Real.sqrt (G.weightedDegree v) ≠ 0 := (Real.sqrt_pos.mpr hdv).ne'
  have hsx : Real.sqrt (G.weightedDegree x) ≠ 0 := (Real.sqrt_pos.mpr hdx).ne'
  have hss : Real.sqrt (G.weightedDegree u + G.weightedDegree v) ≠ 0 := (Real.sqrt_pos.mpr hsum).ne'
  rw [Matrix.mulVec, dotProduct]
  have hsupp : ∀ y : V, y ∉ ({u, v} : Finset V) →
      G.normAdjMatrix x y * eMinus G u v y = 0 := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    simp [eMinus, hy.1, hy.2]
  rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset V)) (fun y _ hy ↦ hsupp y hy),
    Finset.sum_pair huv]
  simp only [eMinus, ↓reduceIte, huv.symm, normAdjMatrix_apply, normAdjVec_apply, G.weight_symm x u,
    G.weight_symm x v]
  have halg : ∀ (a b c s wxu wxv : ℝ), a ≠ 0 → b ≠ 0 → c ≠ 0 → s ≠ 0 →
      wxu / (c * a) * (b / s) + wxv / (c * b) * (-a / s) =
        a * b / (s * c) * (wxu / (a * a) - wxv / (b * b)) := by
    intro a b c s wxu wxv ha hb hc hs
    field_simp
    ring
  have hmain := halg (Real.sqrt (G.weightedDegree u)) (Real.sqrt (G.weightedDegree v))
    (Real.sqrt (G.weightedDegree x)) (Real.sqrt (G.weightedDegree u + G.weightedDegree v))
    (G.weight u x) (G.weight v x) hsu hsv hsx hss
  rwa [Real.mul_self_sqrt hdu.le, Real.mul_self_sqrt hdv.le] at hmain

/-- Universal `ℓ_2`-norm-squared bound for `M(G) *ᵥ eMinus G u v`:
`‖M(G) *ᵥ eMinus G u v‖_2^2 ≤ (1/2) ‖w_u/d_u - w_v/d_v‖_1`. -/
theorem dotProduct_normAdjMatrix_mulVec_eMinus_le [DecidableEq V] {G : SymmetricWeightGraph V}
    {u v : V} (hpos : G.HasPosDegrees) (huv : u ≠ v) :
    (G.normAdjMatrix *ᵥ eMinus G u v) ⬝ᵥ (G.normAdjMatrix *ᵥ eMinus G u v) ≤
      (1 / 2 : ℝ) * G.normAdjL1Dist u v := by
  have hdu : 0 < G.weightedDegree u := hpos.pos u
  have hdv : 0 < G.weightedDegree v := hpos.pos v
  have hsum : 0 < G.weightedDegree u + G.weightedDegree v := add_pos hdu hdv
  let p : V → ℝ := fun x ↦ G.normAdjVec u x - G.normAdjVec v x
  have hp_sum : ∑ x : V, p x = 0 := by
    simp only [p, Finset.sum_sub_distrib, sum_normAdjVec G hdu, sum_normAdjVec G hdv, sub_self]
  have hpos_neg_sub : ∑ x : V, max (p x) 0 - ∑ x : V, max (-p x) 0 = 0 := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ x : V, max (p x) 0 - max (-p x) 0 = p x := fun x ↦ by
      rcases le_total 0 (p x) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    simp_rw [hpt]
    exact hp_sum
  have hpos_neg_add : ∑ x : V, max (p x) 0 + ∑ x : V, max (-p x) 0 = G.normAdjL1Dist u v := by
    rw [← Finset.sum_add_distrib, normAdjL1Dist_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases le_total 0 (p x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
  have hsum_pos : ∑ x : V, max (p x) 0 = (1 / 2 : ℝ) * G.normAdjL1Dist u v := by linarith
  have hsum_neg : ∑ x : V, max (-p x) 0 = (1 / 2 : ℝ) * G.normAdjL1Dist u v := by linarith
  have hpt_bound : ∀ x : V,
      ((G.normAdjMatrix *ᵥ eMinus G u v) x) ^ 2 ≤
        (G.weightedDegree v / (G.weightedDegree u + G.weightedDegree v)) * max (p x) 0 +
          (G.weightedDegree u / (G.weightedDegree u + G.weightedDegree v)) * max (-p x) 0 := by
    intro x
    have hdx : 0 < G.weightedDegree x := hpos.pos x
    rw [normAdjMatrix_mulVec_eMinus_apply hpos huv x, mul_pow, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt hdu.le, Real.sq_sqrt hdv.le, Real.sq_sqrt hsum.le, Real.sq_sqrt hdx.le]
    have hpx_sq : (G.weightedDegree u * G.weightedDegree v /
        ((G.weightedDegree u + G.weightedDegree v) * G.weightedDegree x)) * (p x) ^ 2 =
        (G.weightedDegree u * G.weightedDegree v / (G.weightedDegree u + G.weightedDegree v)) *
          ((p x) ^ 2 / G.weightedDegree x) := by
      field_simp [hsum.ne', hdx.ne']
    change (G.weightedDegree u * G.weightedDegree v /
        ((G.weightedDegree u + G.weightedDegree v) * G.weightedDegree x)) * (p x) ^ 2 ≤ _
    rw [hpx_sq]
    have hw_le : G.weight u x + G.weight v x ≤ G.weightedDegree x :=
      G.weight_add_weight_le_weightedDegree huv x
    rcases le_total 0 (p x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), mul_zero, add_zero]
      have hpu_le : p x ≤ G.weightedDegree x / G.weightedDegree u := by
        have h1 : p x ≤ G.weight u x / G.weightedDegree u := by
          dsimp only [p]
          rw [normAdjVec_apply]
          linarith [G.normAdjVec_nonneg v x]
        have h2 : G.weight u x ≤ G.weightedDegree x := by linarith [G.weight_nonneg v x]
        exact h1.trans (div_le_div_of_nonneg_right h2 hdu.le)
      have hsq_le : (p x) ^ 2 / G.weightedDegree x ≤ p x / G.weightedDegree u := by
        rw [div_le_div_iff₀ hdx hdu]
        have hmul := mul_le_mul_of_nonneg_right hpu_le h
        have hmul2 : p x * p x * G.weightedDegree u ≤
            (G.weightedDegree x / G.weightedDegree u) * p x * G.weightedDegree u :=
          mul_le_mul_of_nonneg_right hmul hdu.le
        have hsimp : (G.weightedDegree x / G.weightedDegree u) * p x * G.weightedDegree u =
            p x * G.weightedDegree x := by field_simp [hdu.ne']
        nlinarith [sq (p x)]
      have hcoeff_nn : 0 ≤ G.weightedDegree u * G.weightedDegree v /
          (G.weightedDegree u + G.weightedDegree v) := by positivity
      calc (G.weightedDegree u * G.weightedDegree v / (G.weightedDegree u + G.weightedDegree v)) *
              ((p x) ^ 2 / G.weightedDegree x)
          ≤ (G.weightedDegree u * G.weightedDegree v / (G.weightedDegree u + G.weightedDegree v)) *
              (p x / G.weightedDegree u) := mul_le_mul_of_nonneg_left hsq_le hcoeff_nn
        _ = (G.weightedDegree v / (G.weightedDegree u + G.weightedDegree v)) * p x := by
              field_simp [hdu.ne', hsum.ne']
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), mul_zero, zero_add]
      have hnp : 0 ≤ -p x := neg_nonneg.mpr h
      have hpv_le : -p x ≤ G.weightedDegree x / G.weightedDegree v := by
        have h1 : -p x ≤ G.weight v x / G.weightedDegree v := by
          dsimp only [p]
          rw [normAdjVec_apply G v x]
          linarith [G.normAdjVec_nonneg u x]
        have h2 : G.weight v x ≤ G.weightedDegree x := by linarith [G.weight_nonneg u x]
        exact h1.trans (div_le_div_of_nonneg_right h2 hdv.le)
      have hsq_le : (p x) ^ 2 / G.weightedDegree x ≤ (-p x) / G.weightedDegree v := by
        rw [div_le_div_iff₀ hdx hdv]
        have hmul := mul_le_mul_of_nonneg_right hpv_le hnp
        have hmul2 : (-p x) * (-p x) * G.weightedDegree v ≤
            (G.weightedDegree x / G.weightedDegree v) * (-p x) * G.weightedDegree v :=
          mul_le_mul_of_nonneg_right hmul hdv.le
        have hsimp : (G.weightedDegree x / G.weightedDegree v) * (-p x) * G.weightedDegree v =
            (-p x) * G.weightedDegree x := by field_simp [hdv.ne']
        nlinarith [sq (p x)]
      have hcoeff_nn : 0 ≤ G.weightedDegree u * G.weightedDegree v /
          (G.weightedDegree u + G.weightedDegree v) := by positivity
      calc (G.weightedDegree u * G.weightedDegree v / (G.weightedDegree u + G.weightedDegree v)) *
              ((p x) ^ 2 / G.weightedDegree x)
          ≤ (G.weightedDegree u * G.weightedDegree v / (G.weightedDegree u + G.weightedDegree v)) *
              ((-p x) / G.weightedDegree v) := mul_le_mul_of_nonneg_left hsq_le hcoeff_nn
        _ = (G.weightedDegree u / (G.weightedDegree u + G.weightedDegree v)) * (-p x) := by
              field_simp [hdv.ne', hsum.ne']
  calc (G.normAdjMatrix *ᵥ eMinus G u v) ⬝ᵥ (G.normAdjMatrix *ᵥ eMinus G u v)
      = ∑ x : V, ((G.normAdjMatrix *ᵥ eMinus G u v) x) ^ 2 := by
          simp only [dotProduct, sq]
    _ ≤ ∑ x : V,
          ((G.weightedDegree v / (G.weightedDegree u + G.weightedDegree v)) * max (p x) 0 +
            (G.weightedDegree u / (G.weightedDegree u + G.weightedDegree v)) * max (-p x) 0) :=
          Finset.sum_le_sum fun x _ ↦ hpt_bound x
    _ = (G.weightedDegree v / (G.weightedDegree u + G.weightedDegree v)) *
          (∑ x : V, max (p x) 0) +
        (G.weightedDegree u / (G.weightedDegree u + G.weightedDegree v)) *
          (∑ x : V, max (-p x) 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (1 / 2 : ℝ) * G.normAdjL1Dist u v := by
          rw [hsum_pos, hsum_neg]
          field_simp [hsum.ne']
          ring

/-- Degree-ratio `ℓ_2`-norm-squared bound for `M(G) *ᵥ eMinus G u v`:
if `0 < d_min ≤ d_x` for all `x`, then
`‖M(G) *ᵥ eMinus G u v‖_2^2 ≤ (d_u d_v / ((d_u + d_v) d_min)) * ‖w_u/d_u - w_v/d_v‖_1^2`. -/
theorem dotProduct_normAdjMatrix_mulVec_eMinus_le_degRatio [DecidableEq V]
    {G : SymmetricWeightGraph V} {u v : V} {dMin : ℝ}
    (hpos : G.HasPosDegrees) (huv : u ≠ v) (hdMin_pos : 0 < dMin)
    (hdMin : ∀ x : V, dMin ≤ G.weightedDegree x) :
    (G.normAdjMatrix *ᵥ eMinus G u v) ⬝ᵥ (G.normAdjMatrix *ᵥ eMinus G u v) ≤
      (G.weightedDegree u * G.weightedDegree v /
        ((G.weightedDegree u + G.weightedDegree v) * dMin)) *
        (G.normAdjL1Dist u v) ^ 2 := by
  have hdu : 0 < G.weightedDegree u := hpos.pos u
  have hdv : 0 < G.weightedDegree v := hpos.pos v
  have hsum : 0 < G.weightedDegree u + G.weightedDegree v := add_pos hdu hdv
  have hsq_le : ∑ x : V, (G.normAdjVec u x - G.normAdjVec v x) ^ 2 ≤
      (G.normAdjL1Dist u v) ^ 2 := by
    rw [normAdjL1Dist_eq_sum]
    have hle := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun x : V ↦ |G.normAdjVec u x - G.normAdjVec v x|) (fun _ _ ↦ abs_nonneg _)
    simpa only [sq_abs] using hle
  calc (G.normAdjMatrix *ᵥ eMinus G u v) ⬝ᵥ (G.normAdjMatrix *ᵥ eMinus G u v)
      = ∑ x : V,
          (G.weightedDegree u * G.weightedDegree v /
            ((G.weightedDegree u + G.weightedDegree v) * G.weightedDegree x)) *
            (G.normAdjVec u x - G.normAdjVec v x) ^ 2 := by
          rw [dotProduct]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← sq, normAdjMatrix_mulVec_eMinus_apply hpos huv x, mul_pow, div_pow, mul_pow,
            mul_pow, Real.sq_sqrt hdu.le, Real.sq_sqrt hdv.le, Real.sq_sqrt hsum.le,
            Real.sq_sqrt (hpos.pos x).le]
    _ ≤ ∑ x : V,
          (G.weightedDegree u * G.weightedDegree v /
            ((G.weightedDegree u + G.weightedDegree v) * dMin)) *
            (G.normAdjVec u x - G.normAdjVec v x) ^ 2 := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left (hdMin x) hsum.le)
    _ = (G.weightedDegree u * G.weightedDegree v /
          ((G.weightedDegree u + G.weightedDegree v) * dMin)) *
          ∑ x : V, (G.normAdjVec u x - G.normAdjVec v x) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (G.weightedDegree u * G.weightedDegree v /
          ((G.weightedDegree u + G.weightedDegree v) * dMin)) *
          (G.normAdjL1Dist u v) ^ 2 := mul_le_mul_of_nonneg_left hsq_le (by positivity)

/-- Elementary Cauchy–Schwarz inequality for `dotProduct` on finite types. -/
private lemma sq_dotProduct_le (x y : V → ℝ) :
    (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  simpa only [dotProduct, sq] using h

/-- Shared orthogonal decomposition identity for `E = M - (1 - e eᵀ) M (1 - e eᵀ)` on a vector
`y = t • e + z` with `e ⬝ᵥ z = 0`. -/
private lemma quad_sub_proj_decomp [DecidableEq V] {M : Matrix V V ℝ} (hM : M.IsSymm)
    {e : V → ℝ} (he : e ⬝ᵥ e = 1) (y : V → ℝ) :
    let P : Matrix V V ℝ := 1 - Matrix.vecMulVec e e
    let t : ℝ := e ⬝ᵥ y
    let z : V → ℝ := y - t • e
    let g : V → ℝ := M *ᵥ e
    let α : ℝ := e ⬝ᵥ g
    y ⬝ᵥ y = t ^ 2 + z ⬝ᵥ z ∧
      e ⬝ᵥ z = 0 ∧
      y ⬝ᵥ ((M - P * M * P) *ᵥ y) = t ^ 2 * α + 2 * t * (z ⬝ᵥ (g - α • e)) ∧
      (g - α • e) ⬝ᵥ (g - α • e) = g ⬝ᵥ g - α ^ 2 := by
  intro P t z g α
  have hPy : P *ᵥ y = z := by
    ext i
    have hvv : (Matrix.vecMulVec e e *ᵥ y) i = e i * t := by
      rw [Matrix.mulVec, dotProduct]
      simp only [Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum, dotProduct, t]
    simp only [P, z, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hvv, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  have hP_symm : P.IsSymm := by
    simp only [P, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_vecMulVec]
  have hz_orth : e ⬝ᵥ z = 0 := by
    simp only [z, t, dotProduct_sub, dotProduct_smul, smul_eq_mul, he, mul_one, sub_self]
  have hze : z ⬝ᵥ e = 0 := by rw [dotProduct_comm]; exact hz_orth
  have hy_norm : y ⬝ᵥ y = t ^ 2 + z ⬝ᵥ z := by
    have hy_eq : y = z + t • e := by simp [z]
    conv_lhs => rw [hy_eq]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      he, hze, hz_orth]
    ring
  have hP_quad : y ⬝ᵥ ((P * M * P) *ᵥ y) = z ⬝ᵥ (M *ᵥ z) := by
    calc y ⬝ᵥ ((P * M * P) *ᵥ y)
        = y ⬝ᵥ (P *ᵥ (M *ᵥ z)) := by
            rw [← Matrix.mulVec_mulVec, hPy, ← Matrix.mulVec_mulVec]
      _ = (y ᵥ* P) ⬝ᵥ (M *ᵥ z) := Matrix.dotProduct_mulVec _ _ _
      _ = (P *ᵥ y) ⬝ᵥ (M *ᵥ z) := by rw [← Matrix.mulVec_transpose, hP_symm.eq]
      _ = z ⬝ᵥ (M *ᵥ z) := by rw [hPy]
  have hy_quad : y ⬝ᵥ (M *ᵥ y) = z ⬝ᵥ (M *ᵥ z) + t ^ 2 * α + 2 * t * (z ⬝ᵥ g) := by
    have hy_eq : y = z + t • e := by simp [z]
    conv_lhs => rw [hy_eq]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hcomm : e ⬝ᵥ (M *ᵥ z) = z ⬝ᵥ g := by
      rw [hM.dotProduct_mulVec_comm, dotProduct_comm]
    rw [hcomm]
    dsimp only [α, g]
    ring
  have hzg : z ⬝ᵥ g = z ⬝ᵥ (g - α • e) := by
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, hze, mul_zero, sub_zero]
  have hE_quad : y ⬝ᵥ ((M - P * M * P) *ᵥ y) = t ^ 2 * α + 2 * t * (z ⬝ᵥ (g - α • e)) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, hy_quad, hP_quad, hzg]
    ring
  have hgPerp_norm : (g - α • e) ⬝ᵥ (g - α • e) = g ⬝ᵥ g - α ^ 2 := by
    have hge : g ⬝ᵥ e = α := by rw [dotProduct_comm]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, he, hge]
    dsimp only [α]
    ring
  exact ⟨hy_norm, hz_orth, hE_quad, hgPerp_norm⟩

/-- Pure scalar inequality behind the rank-2 quadratic-form bound:
if `a^2 + β^2 ≤ r^2` with `0 ≤ r, a, β`, then `a t^2 + 2 β |t| s ≤ (2 / √3) r (t^2 + s^2)`. -/
private lemma rank2_quad_alg {r a β t s : ℝ} (hr : 0 ≤ r) (hαβ : a ^ 2 + β ^ 2 ≤ r ^ 2) :
    a * t ^ 2 + 2 * β * |t| * s ≤ (2 / Real.sqrt 3) * r * (t ^ 2 + s ^ 2) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg β]
    have hβ0 : β = 0 := by nlinarith [sq_nonneg a, sq_nonneg β]
    simp [ha0, hβ0]
  · have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    let c : ℝ := (2 / Real.sqrt 3) * r
    have hc_pos : 0 < c := by positivity
    have hc_sq : c ^ 2 = (4 / 3 : ℝ) * r ^ 2 := by
      dsimp only [c]
      rw [mul_pow, div_pow, hs3_sq]
      ring
    have hdisc : c * (c - a) - β ^ 2 ≥ (a - r / Real.sqrt 3) ^ 2 := by
      have h1 : (a - r / Real.sqrt 3) ^ 2 =
          a ^ 2 - (2 / Real.sqrt 3) * r * a + (1 / 3 : ℝ) * r ^ 2 := by
        have h2 : (r / Real.sqrt 3) ^ 2 = (1 / 3 : ℝ) * r ^ 2 := by
          rw [div_pow, hs3_sq]; ring
        rw [sub_sq, h2]
        ring
      have h2 : c * (c - a) = (4 / 3 : ℝ) * r ^ 2 - (2 / Real.sqrt 3) * r * a := by
        have : c * (c - a) = c ^ 2 - c * a := by ring
        rw [this, hc_sq]
      linarith
    have hkey : 0 ≤ c * (c * (t ^ 2 + s ^ 2) - (a * t ^ 2 + 2 * β * |t| * s)) := by
      have hid : c * (c * (t ^ 2 + s ^ 2) - (a * t ^ 2 + 2 * β * |t| * s)) =
          (c * s - β * |t|) ^ 2 + (c * (c - a) - β ^ 2) * t ^ 2 := by
        have habs_sq : |t| ^ 2 = t ^ 2 := sq_abs t
        linear_combination -β ^ 2 * habs_sq
      rw [hid]
      nlinarith [sq_nonneg (c * s - β * |t|), sq_nonneg (a - r / Real.sqrt 3), sq_nonneg t]
    have hdiff : 0 ≤ c * (t ^ 2 + s ^ 2) - (a * t ^ 2 + 2 * β * |t| * s) :=
      nonneg_of_mul_nonneg_right hkey hc_pos
    linarith

/-- Exact algebraic quadratic-form bound for the rank-at-most-2 symmetric perturbation
`E = M - (1 - e eᵀ) M (1 - e eᵀ)`:
`|yᵀ E y| ≤ (2 / √3) * ‖M e‖_2 * (yᵀ y)` whenever `eᵀ e = 1` and `M` is symmetric. -/
theorem abs_quad_sub_proj_le [DecidableEq V] {M : Matrix V V ℝ} (hM : M.IsSymm)
    {e : V → ℝ} (he : e ⬝ᵥ e = 1) (y : V → ℝ) :
    |y ⬝ᵥ ((M - (1 - Matrix.vecMulVec e e) * M * (1 - Matrix.vecMulVec e e)) *ᵥ y)| ≤
      (2 / Real.sqrt 3) * Real.sqrt ((M *ᵥ e) ⬝ᵥ (M *ᵥ e)) * (y ⬝ᵥ y) := by
  let r : ℝ := Real.sqrt ((M *ᵥ e) ⬝ᵥ (M *ᵥ e))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hg_nn : 0 ≤ (M *ᵥ e) ⬝ᵥ (M *ᵥ e) := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hg : (M *ᵥ e) ⬝ᵥ (M *ᵥ e) ≤ r ^ 2 := by rw [Real.sq_sqrt hg_nn]
  obtain ⟨hy_norm, -, hE_quad, hgPerp_norm⟩ := quad_sub_proj_decomp hM he y
  let t : ℝ := e ⬝ᵥ y
  let z : V → ℝ := y - t • e
  let g : V → ℝ := M *ᵥ e
  let α : ℝ := e ⬝ᵥ g
  let gPerp : V → ℝ := g - α • e
  have hzz_nn : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)
  have hgp_nn : 0 ≤ gPerp ⬝ᵥ gPerp := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (gPerp i)
  let s : ℝ := Real.sqrt (z ⬝ᵥ z)
  let β : ℝ := Real.sqrt (gPerp ⬝ᵥ gPerp)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hβ_nn : 0 ≤ β := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = z ⬝ᵥ z := Real.sq_sqrt hzz_nn
  have hβ_sq : β ^ 2 = gPerp ⬝ᵥ gPerp := Real.sq_sqrt hgp_nn
  have hcs : |z ⬝ᵥ gPerp| ≤ s * β := by
    have h1 : |z ⬝ᵥ gPerp| ^ 2 ≤ (s * β) ^ 2 := by
      rw [sq_abs, mul_pow, hs_sq, hβ_sq]
      exact sq_dotProduct_le z gPerp
    nlinarith [abs_nonneg (z ⬝ᵥ gPerp), mul_nonneg hs_nn hβ_nn]
  have hbound_abs :
      |y ⬝ᵥ ((M - (1 - Matrix.vecMulVec e e) * M * (1 - Matrix.vecMulVec e e)) *ᵥ y)| ≤
        |α| * t ^ 2 + 2 * β * |t| * s := by
    rw [hE_quad]
    calc |t ^ 2 * α + 2 * t * (z ⬝ᵥ gPerp)|
        ≤ |t ^ 2 * α| + |2 * t * (z ⬝ᵥ gPerp)| := abs_add_le _ _
      _ = |α| * t ^ 2 + 2 * |t| * |z ⬝ᵥ gPerp| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t),
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            ring
      _ ≤ |α| * t ^ 2 + 2 * |t| * (s * β) := by gcongr
      _ = |α| * t ^ 2 + 2 * β * |t| * s := by ring
  have hαβ : |α| ^ 2 + β ^ 2 ≤ r ^ 2 := by
    rw [sq_abs]
    linarith [hβ_sq, hgPerp_norm, hg]
  rw [hy_norm, ← hs_sq]
  exact hbound_abs.trans (rank2_quad_alg hr hαβ)

/-- Sharper quadratic-form bound when the diagonal Rayleigh entry `eᵀ M e = 0`:
`|yᵀ (M - Π_+ M Π_+) y| ≤ ‖M e‖_2 * (yᵀ y)`. -/
theorem abs_quad_sub_proj_le_of_diag_zero [DecidableEq V] {M : Matrix V V ℝ} (hM : M.IsSymm)
    {e : V → ℝ} (he : e ⬝ᵥ e = 1) (hα0 : e ⬝ᵥ (M *ᵥ e) = 0) (y : V → ℝ) :
    |y ⬝ᵥ ((M - (1 - Matrix.vecMulVec e e) * M * (1 - Matrix.vecMulVec e e)) *ᵥ y)| ≤
      Real.sqrt ((M *ᵥ e) ⬝ᵥ (M *ᵥ e)) * (y ⬝ᵥ y) := by
  obtain ⟨hy_norm, -, hE_quad, -⟩ := quad_sub_proj_decomp hM he y
  let t : ℝ := e ⬝ᵥ y
  let z : V → ℝ := y - t • e
  let g : V → ℝ := M *ᵥ e
  have hE_simp :
      y ⬝ᵥ ((M - (1 - Matrix.vecMulVec e e) * M * (1 - Matrix.vecMulVec e e)) *ᵥ y) =
        2 * t * (z ⬝ᵥ g) := by
    rw [hE_quad]
    change t ^ 2 * (e ⬝ᵥ g) + 2 * t * (z ⬝ᵥ (g - (e ⬝ᵥ g) • e)) = 2 * t * (z ⬝ᵥ g)
    rw [hα0]
    simp
  have hzz_nn : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)
  have hgg_nn : 0 ≤ g ⬝ᵥ g := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (g i)
  let s : ℝ := Real.sqrt (z ⬝ᵥ z)
  let β : ℝ := Real.sqrt (g ⬝ᵥ g)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hβ_nn : 0 ≤ β := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = z ⬝ᵥ z := Real.sq_sqrt hzz_nn
  have hcs : |z ⬝ᵥ g| ≤ s * β := by
    have h1 : |z ⬝ᵥ g| ^ 2 ≤ (s * β) ^ 2 := by
      rw [sq_abs, mul_pow, hs_sq, Real.sq_sqrt hgg_nn]
      exact sq_dotProduct_le z g
    nlinarith [abs_nonneg (z ⬝ᵥ g), mul_nonneg hs_nn hβ_nn]
  rw [hE_simp, hy_norm, ← hs_sq, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [sq_nonneg (|t| - s), sq_abs t, hs_nn, hβ_nn, abs_nonneg t, hcs]

/-! ### 3. Repaired Theorem 1 (`thm:approx1`, `main.tex:113-116`) -/

/-- Shared reduction from a quadratic-form bound on `M - Π_+ M Π_+` to `spectralInfDist`. -/
private lemma spectralInfDist_liftPair_le_of_quad_bound [DecidableEq V]
    {G : SymmetricWeightGraph V} {u v : V} {C : ℝ}
    (hpos : G.HasPosDegrees) (huv : u ≠ v) (hC : 0 ≤ C)
    (hquad : ∀ y : V → ℝ,
      |y ⬝ᵥ ((G.normAdjMatrix -
        (1 - Matrix.vecMulVec (eMinus G u v) (eMinus G u v)) * G.normAdjMatrix *
          (1 - Matrix.vecMulVec (eMinus G u v) (eMinus G u v))) *ᵥ y)| ≤ C * (y ⬝ᵥ y)) :
    spectralInfDist G (G.liftPair u v) ≤ C := by
  classical
  rw [spectralInfDist_le_iff hC]
  intro i
  let π := pairMergeProj u v
  let P : Matrix V V ℝ := 1 - Matrix.vecMulVec (eMinus G u v) (eMinus G u v)
  let MhatDeg : Matrix V V ℝ := P * G.normAdjMatrix * P
  have hH_lift : (1 - liftIsometry π * (G.coarsenPair u v).normAdjMatrix *
      (liftIsometry π)ᵀ).IsHermitian :=
    Matrix.isHermitian_one.sub
      (isHermitian_conj_isometry (liftIsometry π) (G.coarsenPair u v).isHermitian_normAdjMatrix)
  have hH_deg : (1 - MhatDeg).IsHermitian := by
    have h1 := Matrix.isHermitian_one.sub
      (isHermitian_conj_isometry (degIsometry G π) (G.coarsenPair u v).isHermitian_normAdjMatrix)
    rwa [degIsometry_pairMerge_conj_eq_proj hpos huv] at h1
  have hL_lift : (G.liftPair u v).normLaplacian =
      1 - liftIsometry π * (G.coarsenPair u v).normAdjMatrix * (liftIsometry π)ᵀ := by
    rw [liftPair_eq, normLaplacian_eq_one_sub (lift_hasPosDegrees hpos), normAdjMatrix_lift_eq,
      coarsenPair_eq]
  have heig_eq : (G.liftPair u v).normLapEigenvalue i = hH_deg.eigenvalues₀ i.rev := by
    rw [normLapEigenvalue_apply]
    have h1 : (G.liftPair u v).isHermitian_normLaplacian.eigenvalues₀ i.rev =
        hH_lift.eigenvalues₀ i.rev := by congr 2
    rw [h1]
    have h2 := eigenvalues₀_one_sub_conj_isometry_eq
      (liftIsometry_transpose_mul (pairMergeProj_surjective u v))
      (degIsometry_transpose_mul hpos (pairMergeProj_surjective u v))
      (G.coarsenPair u v).isHermitian_normAdjMatrix
    rw [congr_fun h2 i.rev]
    congr 2
    exact degIsometry_pairMerge_conj_eq_proj hpos huv
  have hL_G : G.normLaplacian = 1 - G.normAdjMatrix := normLaplacian_eq_one_sub hpos
  have hG_eq : G.isHermitian_normLaplacian.eigenvalues₀ i.rev =
      (Matrix.isHermitian_one.sub G.isHermitian_normAdjMatrix).eigenvalues₀ i.rev := by
    congr 2
  rw [heig_eq, normLapEigenvalue_apply, hG_eq]
  refine abs_eigenvalues₀_sub_le_of_quad_bound
    (Matrix.isHermitian_one.sub G.isHermitian_normAdjMatrix) hH_deg (fun y ↦ ?_) i.rev
  have hsub : (1 - G.normAdjMatrix) - (1 - MhatDeg) = -(G.normAdjMatrix - MhatDeg) := by abel
  rw [hsub, Matrix.neg_mulVec, dotProduct_neg, abs_neg]
  exact hquad y

/-- **Repaired Theorem 1 (universal square-root bound)** (`thm:approx1`, `main.tex:113-116`):
for any finite symmetric weighted graph `G` with positive degrees and any two vertices `u, v ∈ V`
satisfying `‖w_u / d_u - w_v / d_v‖_1 ≤ ε`, merging `u` and `v` changes the sorted normalized
Laplacian eigenvalues by at most `√(2 ε / 3)`. -/
theorem theorem1_repaired_sqrt {G : SymmetricWeightGraph V} {u v : V} {ε : ℝ}
    (hpos : G.HasPosDegrees) (hdist : G.normAdjL1Dist u v ≤ ε) :
    spectralInfDist G (G.liftPair u v) ≤ Real.sqrt (2 * ε / 3) := by
  classical
  have hε : 0 ≤ ε := (G.normAdjL1Dist_nonneg u v).trans hdist
  by_cases huv : u = v
  · subst huv
    rw [liftPair_self, spectralInfDist_self]
    exact Real.sqrt_nonneg _
  · refine spectralInfDist_liftPair_le_of_quad_bound hpos huv (Real.sqrt_nonneg _) fun y ↦ ?_
    have hr_le : Real.sqrt ((G.normAdjMatrix *ᵥ eMinus G u v) ⬝ᵥ
        (G.normAdjMatrix *ᵥ eMinus G u v)) ≤ Real.sqrt (ε / 2) :=
      Real.sqrt_le_sqrt (by linarith [dotProduct_normAdjMatrix_mulVec_eMinus_le hpos huv])
    have hC_eq : (2 / Real.sqrt 3) * Real.sqrt (ε / 2) = Real.sqrt (2 * ε / 3) := by
      have hnn1 : 0 ≤ (2 / Real.sqrt 3) * Real.sqrt (ε / 2) := by positivity
      have hnn2 : 0 ≤ Real.sqrt (2 * ε / 3) := Real.sqrt_nonneg _
      have hsq : ((2 / Real.sqrt 3) * Real.sqrt (ε / 2)) ^ 2 = (Real.sqrt (2 * ε / 3)) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith),
          Real.sq_sqrt (by linarith)]
        ring
      nlinarith
    have hy_nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    rw [← hC_eq]
    exact (abs_quad_sub_proj_le G.isSymm_normAdjMatrix (eMinus_dotProduct_self hpos huv) y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le (by positivity)) hy_nn)

/-- **Sharp loopless non-adjacent bound**: when `w(u, u) = w(v, v) = w(u, v) = 0`, the single-merge
spectral shift satisfies `‖Λ - Λ̂‖_∞ ≤ √(ε / 2)` (attained with equality on the bipartite family in
`Counterexamples.lean`). -/
theorem theorem1_repaired_sqrt_loopless_nonadj {G : SymmetricWeightGraph V} {u v : V} {ε : ℝ}
    (hpos : G.HasPosDegrees) (huu : G.weight u u = 0) (hvv : G.weight v v = 0)
    (huv_w : G.weight u v = 0) (hdist : G.normAdjL1Dist u v ≤ ε) :
    spectralInfDist G (G.liftPair u v) ≤ Real.sqrt (ε / 2) := by
  classical
  have hε : 0 ≤ ε := (G.normAdjL1Dist_nonneg u v).trans hdist
  by_cases huv : u = v
  · subst huv
    rw [liftPair_self, spectralInfDist_self]
    exact Real.sqrt_nonneg _
  · refine spectralInfDist_liftPair_le_of_quad_bound hpos huv (Real.sqrt_nonneg _) fun y ↦ ?_
    have hα0 : eMinus G u v ⬝ᵥ (G.normAdjMatrix *ᵥ eMinus G u v) = 0 := by
      rw [dotProduct]
      have hsupp : ∀ x : V, x ∉ ({u, v} : Finset V) →
          eMinus G u v x * (G.normAdjMatrix *ᵥ eMinus G u v) x = 0 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [eMinus, hx.1, hx.2]
      rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset V)) (fun x _ hx ↦ hsupp x hx),
        Finset.sum_pair huv]
      have hgu : (G.normAdjMatrix *ᵥ eMinus G u v) u = 0 := by
        rw [normAdjMatrix_mulVec_eMinus_apply hpos huv u]
        simp [normAdjVec_apply, huu, G.weight_symm v u, huv_w]
      have hgv : (G.normAdjMatrix *ᵥ eMinus G u v) v = 0 := by
        rw [normAdjMatrix_mulVec_eMinus_apply hpos huv v]
        simp [normAdjVec_apply, hvv, huv_w]
      rw [hgu, hgv, mul_zero, mul_zero, add_zero]
    have hr_le : Real.sqrt ((G.normAdjMatrix *ᵥ eMinus G u v) ⬝ᵥ
        (G.normAdjMatrix *ᵥ eMinus G u v)) ≤ Real.sqrt (ε / 2) :=
      Real.sqrt_le_sqrt (by linarith [dotProduct_normAdjMatrix_mulVec_eMinus_le hpos huv])
    have hy_nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    exact (abs_quad_sub_proj_le_of_diag_zero G.isSymm_normAdjMatrix
      (eMinus_dotProduct_self hpos huv) hα0 y).trans (mul_le_mul_of_nonneg_right hr_le hy_nn)

/-- **Exact twin-merge invariance (`ε = 0` case of Theorem 1 / Jin–Loukas Prop. 4.1)**:
if `w_u / d_u = w_v / d_v`, then merging `u` and `v` preserves the normalized Laplacian spectrum
identically (`Λ(G) = Λ(Ĝ)`). -/
theorem theorem1_exact_twins {G : SymmetricWeightGraph V} {u v : V}
    (hpos : G.HasPosDegrees) (htwin : G.normAdjVec u = G.normAdjVec v) :
    (G.liftPair u v).normLapEigenvalue = G.normLapEigenvalue := by
  have hdist : G.normAdjL1Dist u v ≤ 0 := by
    rw [(G.normAdjL1Dist_eq_zero_iff u v).mpr htwin]
  have hle : spectralInfDist G (G.liftPair u v) ≤ 0 := by
    simpa using theorem1_repaired_sqrt hpos hdist
  have h0 : spectralInfDist G (G.liftPair u v) = 0 :=
    le_antisymm hle (spectralInfDist_nonneg _ _)
  exact ((spectralInfDist_eq_zero_iff G (G.liftPair u v)).mp h0).symm

/-- **Linear bound under bounded degree ratio**:
when `0 < d_min ≤ d_x` for all `x` and `d_u d_v ≤ (3/4) (d_u + d_v) d_min`, the literal linear
bound `‖Λ - Λ̂‖_∞ ≤ ε` of Theorem 1 holds unconditionally. -/
theorem theorem1_linear_of_degRatio {G : SymmetricWeightGraph V} {u v : V} {ε dMin : ℝ}
    (hpos : G.HasPosDegrees) (hdMin_pos : 0 < dMin)
    (hdMin : ∀ x : V, dMin ≤ G.weightedDegree x)
    (hratio : G.weightedDegree u * G.weightedDegree v ≤
      (3 / 4 : ℝ) * (G.weightedDegree u + G.weightedDegree v) * dMin)
    (hdist : G.normAdjL1Dist u v ≤ ε) :
    spectralInfDist G (G.liftPair u v) ≤ ε := by
  classical
  have hε : 0 ≤ ε := (G.normAdjL1Dist_nonneg u v).trans hdist
  by_cases huv : u = v
  · subst huv
    rw [liftPair_self, spectralInfDist_self]
    exact hε
  · refine spectralInfDist_liftPair_le_of_quad_bound hpos huv hε fun y ↦ ?_
    have hsum : 0 < G.weightedDegree u + G.weightedDegree v := add_pos (hpos.pos u) (hpos.pos v)
    have hratio_div : G.weightedDegree u * G.weightedDegree v /
        ((G.weightedDegree u + G.weightedDegree v) * dMin) ≤ 3 / 4 :=
      (div_le_iff₀ (mul_pos hsum hdMin_pos)).mpr (by linarith)
    let r : ℝ := (Real.sqrt 3 / 2) * ε
    have hr_nn : 0 ≤ r := by positivity
    have hr_sq : (G.normAdjMatrix *ᵥ eMinus G u v) ⬝ᵥ (G.normAdjMatrix *ᵥ eMinus G u v) ≤
        r ^ 2 := by
      have h1 := dotProduct_normAdjMatrix_mulVec_eMinus_le_degRatio hpos huv hdMin_pos hdMin
      have hdist_sq : (G.normAdjL1Dist u v) ^ 2 ≤ ε ^ 2 :=
        pow_le_pow_left₀ (G.normAdjL1Dist_nonneg u v) hdist 2
      have h2 : (G.weightedDegree u * G.weightedDegree v /
          ((G.weightedDegree u + G.weightedDegree v) * dMin)) * (G.normAdjL1Dist u v) ^ 2 ≤
          (3 / 4 : ℝ) * ε ^ 2 :=
        mul_le_mul hratio_div hdist_sq (sq_nonneg _) (by norm_num)
      have h3 : r ^ 2 = (3 / 4 : ℝ) * ε ^ 2 := by
        dsimp only [r]
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
        ring
      linarith
    have hr_le : Real.sqrt ((G.normAdjMatrix *ᵥ eMinus G u v) ⬝ᵥ
        (G.normAdjMatrix *ᵥ eMinus G u v)) ≤ r := by
      rw [Real.sqrt_le_iff]
      exact ⟨hr_nn, hr_sq⟩
    have hy_nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hC_eq : (2 / Real.sqrt 3) * r = ε := by
      dsimp only [r]
      have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs3]
    rw [← hC_eq]
    exact (abs_quad_sub_proj_le G.isSymm_normAdjMatrix (eMinus_dotProduct_self hpos huv) y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le (by positivity)) hy_nn)

/-- **Regular-graph specialization of Theorem 1**: on any `d`-regular weighted graph (`d > 0`),
the literal linear spectral bound `‖Λ - Λ̂‖_∞ ≤ ε` holds for every pairwise merge. -/
theorem theorem1_regular_linear {G : SymmetricWeightGraph V} {u v : V} {d ε : ℝ}
    (hd_pos : 0 < d) (hreg : ∀ x : V, G.weightedDegree x = d)
    (hdist : G.normAdjL1Dist u v ≤ ε) :
    spectralInfDist G (G.liftPair u v) ≤ ε := by
  refine theorem1_linear_of_degRatio
    ((hasPosDegrees_iff G).mpr fun x ↦ by rw [hreg x]; exact hd_pos)
    hd_pos (fun x ↦ (hreg x).ge) ?_ hdist
  rw [hreg u, hreg v]
  nlinarith

end DegreeIsometry

end SymmetricWeightGraph

end Papers.arxiv_2204_11757
