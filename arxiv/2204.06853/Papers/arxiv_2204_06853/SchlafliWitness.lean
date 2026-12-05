module

/- Source paper attribution (adapted work):
Adapted from "On the Shannon capacity of sums and products of graphs" by Alexander Schrijver,
arXiv:2204.06853 (https://arxiv.org/abs/2204.06853).
Copyright © 2022 Alexander Schrijver.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code at
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: Alexander Schrijver has not endorsed or reviewed this adapted work. -/

public import PaperLib.Combinatorics.SpectralGraph.ShannonPower

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Haemers's Schläfli Graph Counterexample to Multiplicativity of Shannon Capacity

This module formalizes Haemers's (1979) counterexample to Shannon's multiplicativity conjecture
for zero-error capacity, cited in Section 1 of Schrijver's paper: for the 27-vertex Schläfli
graph $G$,
$$\Theta(G)\,\Theta(\overline{G}) \le 21 < 27 = |V(G)| \le \alpha(G \boxtimes \overline{G})
  \le \Theta(G \boxtimes \overline{G}).$$

## Main declarations

* `Papers.arxiv_2204_06853.indepNum_le_of_matrix_factorization`,
  `Papers.arxiv_2204_06853.indepNum_strongPow_le_pow_of_matrix_factorization`,
  `Papers.arxiv_2204_06853.shannonCapacity_le_of_matrix_factorization`:
  Haemers's matrix-factorization upper bound $\Theta(H) \le r$ whenever $B \in \mathbb{R}^{V \times
  \iota}$
  and $C \in \mathbb{R}^{\iota \times V}$ with $|\iota| = r$ satisfy $(BC)_{vv} \ne 0$ for all $v$
  and $(BC)_{uv} = 0$ on non-edges of $H$.
* `Papers.arxiv_2204_06853.SchlafliLine`, `Papers.arxiv_2204_06853.picardVec`,
  `Papers.arxiv_2204_06853.lorentz`, `Papers.arxiv_2204_06853.schlafliGraph`:
  the 27 lines on a smooth cubic surface in $\mathrm{Pic}(S) \cong \mathbb{Z}^{1,6}$ and the
  16-regular Schläfli graph of skew lines.
* `Papers.arxiv_2204_06853.shannonCapacity_schlafliGraph_compl_le_seven`:
  Haemers's bound $\Theta(\overline{G}) \le 7$ via the 7-dimensional Minkowski Gram factorization.
* `Papers.arxiv_2204_06853.lovaszTheta_schlafliGraph_le_three`,
  `Papers.arxiv_2204_06853.shannonCapacity_schlafliGraph_le_three`:
  Lovász's bound $\Theta(G) \le \vartheta(G) \le 3$ via an explicit dual SDP certificate.
* `Papers.arxiv_2204_06853.shannonCapacity_schlafliGraph_mul_lt_card`,
  `Papers.arxiv_2204_06853.shannonCapacity_schlafliGraph_mul_lt_strongProd`,
  `Papers.arxiv_2204_06853.shannonCapacity_lt_lovaszTheta_schlafliGraph_compl`,
  `Papers.arxiv_2204_06853.exists_shannonCapacity_lt_lovaszTheta`:
  Haemers's strict inequality $\Theta(G)\,\Theta(\overline{G}) < |V(G)| \le \alpha(G \boxtimes
  \overline{G}) \le \Theta(G \boxtimes \overline{G})$ and the separation
  $\Theta(\overline{G}) < \vartheta(\overline{G})$.
-/

public section

open scoped Finset Matrix SimpleGraph

namespace Papers.arxiv_2204_06853

/-! ### 1. Haemers's Matrix-Factorization Rank Bound -/

section MatrixFactorization

/-- **Haemers's independence number bound**: if `B * C` has nonzero diagonal entries and vanishes
on all non-edges of `H`, then `H.indepNum ≤ Fintype.card ι`. -/
theorem indepNum_le_of_matrix_factorization {V ι : Type*} [Finite V] [Fintype ι]
    (H : SimpleGraph V) (B : Matrix V ι ℝ) (C : Matrix ι V ℝ)
    (hdiag : ∀ v : V, (B * C) v v ≠ 0)
    (hoff : ∀ u v : V, u ≠ v → ¬ H.Adj u v → (B * C) u v = 0) :
    H.indepNum ≤ Fintype.card ι := by
  have := Fintype.ofFinite V
  obtain ⟨S, hS⟩ := H.exists_isNIndepSet_indepNum
  let B_S : Matrix S ι ℝ := fun u i ↦ B u.1 i
  let C_S : Matrix ι S ℝ := fun i v ↦ C i v.1
  let M_S : Matrix S S ℝ := B_S * C_S
  have hM_entry : ∀ u v : S, M_S u v = (B * C) u.1 v.1 := fun u v ↦ by
    change ∑ i : ι, B u.1 i * C i v.1 = (B * C) u.1 v.1
    simp [Matrix.mul_apply]
  have hM_inj : Function.Injective M_S.mulVecLin := by
    intro x y hxy
    ext u
    have hu := congrFun hxy u
    change ∑ v : S, M_S u v * x v = ∑ v : S, M_S u v * y v at hu
    have hsum_x : ∑ v : S, M_S u v * x v = M_S u u * x u := by
      refine Finset.sum_eq_single u (fun v _ hvu ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ u)))
      rw [hM_entry, hoff u.1 v.1 (Subtype.coe_ne_coe.mpr hvu.symm)
        (hS.isIndepSet u.2 v.2 (Subtype.coe_ne_coe.mpr hvu.symm)), zero_mul]
    have hsum_y : ∑ v : S, M_S u v * y v = M_S u u * y u := by
      refine Finset.sum_eq_single u (fun v _ hvu ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ u)))
      rw [hM_entry, hoff u.1 v.1 (Subtype.coe_ne_coe.mpr hvu.symm)
        (hS.isIndepSet u.2 v.2 (Subtype.coe_ne_coe.mpr hvu.symm)), zero_mul]
    rw [hsum_x, hsum_y] at hu
    exact mul_left_cancel₀ (by rw [hM_entry]; exact hdiag u.1) hu
  have hcomp : M_S.mulVecLin = B_S.mulVecLin.comp C_S.mulVecLin := by
    ext x u
    change (B_S * C_S).mulVec x u = B_S.mulVec (C_S.mulVec x) u
    rw [Matrix.mulVec_mulVec]
  have hC_inj : Function.Injective C_S.mulVecLin := by
    rw [hcomp, LinearMap.coe_comp] at hM_inj
    exact Function.Injective.of_comp hM_inj
  have hfinrank := LinearMap.finrank_le_finrank_of_injective hC_inj
  simpa [Module.finrank_pi, Fintype.card_coe, hS.card_eq] using hfinrank

/-- **Haemers's strong-power independence bound**: `(H.strongPow k).indepNum ≤ Fintype.card ι ^ k`
whenever `H` admits a matrix factorization over `ι`. -/
theorem indepNum_strongPow_le_pow_of_matrix_factorization {V ι : Type*} [Finite V] [Fintype ι]
    (H : SimpleGraph V) (B : Matrix V ι ℝ) (C : Matrix ι V ℝ)
    (hdiag : ∀ v : V, (B * C) v v ≠ 0)
    (hoff : ∀ u v : V, u ≠ v → ¬ H.Adj u v → (B * C) u v = 0) (k : ℕ) :
    (H.strongPow k).indepNum ≤ Fintype.card ι ^ k := by
  have := Fintype.ofFinite V
  let B_k : Matrix (Fin k → V) (Fin k → ι) ℝ := fun u f ↦ ∏ i : Fin k, B (u i) (f i)
  let C_k : Matrix (Fin k → ι) (Fin k → V) ℝ := fun f v ↦ ∏ i : Fin k, C (f i) (v i)
  have hprod : ∀ u v : Fin k → V, (B_k * C_k) u v = ∏ i : Fin k, (B * C) (u i) (v i) := by
    intro u v
    change ∑ f : Fin k → ι, (∏ i : Fin k, B (u i) (f i)) * (∏ i : Fin k, C (f i) (v i)) =
      ∏ i : Fin k, ∑ j : ι, B (u i) j * C j (v i)
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun i j ↦ B (u i) j * C j (v i)).symm
  have hdiag_k : ∀ u : Fin k → V, (B_k * C_k) u u ≠ 0 := fun u ↦ by
    rw [hprod, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ hdiag (u i)
  have hoff_k : ∀ u v : Fin k → V, u ≠ v → ¬ (H.strongPow k).Adj u v → (B_k * C_k) u v = 0 := by
    intro u v huv hnot
    rw [SimpleGraph.strongPow_adj] at hnot
    have hnot_all : ¬ ∀ i : Fin k, u i = v i ∨ H.Adj (u i) (v i) := fun hall ↦ hnot ⟨huv, hall⟩
    push Not at hnot_all
    obtain ⟨i, hui, hadj⟩ := hnot_all
    rw [hprod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hoff (u i) (v i) hui hadj)
  have hle := indepNum_le_of_matrix_factorization (H.strongPow k) B_k C_k hdiag_k hoff_k
  simpa [Fintype.card_fun, Fintype.card_fin] using hle

/-- **Haemers's matrix-factorization Shannon capacity bound**: if `B * C` has nonzero diagonal
entries and vanishes on all non-edges of `H`, then `H.shannonCapacity ≤ Fintype.card ι`. -/
theorem shannonCapacity_le_of_matrix_factorization {V ι : Type*} [Finite V] [Fintype ι]
    (H : SimpleGraph V) (B : Matrix V ι ℝ) (C : Matrix ι V ℝ)
    (hdiag : ∀ v : V, (B * C) v v ≠ 0)
    (hoff : ∀ u v : V, u ≠ v → ¬ H.Adj u v → (B * C) u v = 0) :
    H.shannonCapacity ≤ (Fintype.card ι : ℝ) := by
  refine csSup_le ⟨_, ⟨(1 : ℕ), by simp, rfl⟩⟩ ?_
  rintro _ ⟨k, hk, rfl⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hbase : ((H.strongPow k).indepNum : ℝ) ≤ (Fintype.card ι : ℝ) ^ k := by
    exact_mod_cast indepNum_strongPow_le_pow_of_matrix_factorization H B C hdiag hoff k
  calc ((H.strongPow k).indepNum : ℝ) ^ (1 / (k : ℝ))
    _ ≤ ((Fintype.card ι : ℝ) ^ k) ^ (1 / (k : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hbase (by positivity)
    _ = (Fintype.card ι : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hk_pos.ne',
        Real.rpow_one]

end MatrixFactorization

/-! ### 2. The 27-Vertex Schläfli Graph -/

section SchlafliGraph

/-- The 27 lines on a smooth cubic surface, indexed as $a_i$ (`Sum.inl i`), $b_i$
(`Sum.inr (Sum.inl i)`), and $c_{ik}$ for $i < k$ (`Sum.inr (Sum.inr ⟨(i, k), _⟩)`). -/
abbrev SchlafliLine := Fin 6 ⊕ Fin 6 ⊕ {p : Fin 6 × Fin 6 // p.1 < p.2}

/-- There are `27` lines on a smooth cubic surface. -/
theorem card_schlafliLine : Fintype.card SchlafliLine = 27 := by decide

/-- Coordinate vector in $\mathbb{Z}^{1,6}$ representing the divisor class of each of the 27 lines
in the basis $(h, -e_0, \dots, -e_5)$. -/
@[expose] def picardVec : SchlafliLine → Fin 7 → ℤ
  | Sum.inl i => Fin.cases 0 (fun j ↦ if j = i then -1 else 0)
  | Sum.inr (Sum.inl i) => Fin.cases 2 (fun j ↦ if j = i then 0 else 1)
  | Sum.inr (Sum.inr p) => Fin.cases 1 (fun j ↦ if j = p.1.1 ∨ j = p.1.2 then 1 else 0)

@[simp]
theorem picardVec_inl (i : Fin 6) :
    picardVec (Sum.inl i) = Fin.cases 0 (fun j ↦ if j = i then -1 else 0) :=
  rfl

@[simp]
theorem picardVec_inr_inl (i : Fin 6) :
    picardVec (Sum.inr (Sum.inl i)) = Fin.cases 2 (fun j ↦ if j = i then 0 else 1) :=
  rfl

@[simp]
theorem picardVec_inr_inr (p : {p : Fin 6 × Fin 6 // p.1 < p.2}) :
    picardVec (Sum.inr (Sum.inr p)) =
      Fin.cases 1 (fun j ↦ if j = p.1.1 ∨ j = p.1.2 then 1 else 0) :=
  rfl

/-- The Lorentzian (intersection) bilinear form on $\mathbb{Z}^{1,6}$:
$x_0 y_0 - \sum_{j=1}^6 x_j y_j$. -/
@[expose] def lorentz (x y : SchlafliLine) : ℤ :=
  picardVec x 0 * picardVec y 0 - ∑ j : Fin 6, picardVec x j.succ * picardVec y j.succ

/-- Definitional unfolding of `lorentz`. -/
theorem lorentz_def (x y : SchlafliLine) :
    lorentz x y =
      picardVec x 0 * picardVec y 0 - ∑ j : Fin 6, picardVec x j.succ * picardVec y j.succ :=
  rfl

/-- Every line on a smooth cubic surface has self-intersection `-1`. -/
theorem lorentz_self : ∀ x : SchlafliLine, lorentz x x = -1 := by decide

/-- Symmetry of the intersection pairing `lorentz`. -/
theorem lorentz_symm : ∀ x y : SchlafliLine, lorentz x y = lorentz y x := by decide

/-- Any two distinct lines on a smooth cubic surface are either skew (`lorentz x y = 0`) or
intersect in a single point (`lorentz x y = 1`). -/
theorem lorentz_zero_or_one :
    ∀ x y : SchlafliLine, x ≠ y → lorentz x y = 0 ∨ lorentz x y = 1 := by decide

/-- Canonical degree identity `-K_S · L = 1` for every line on a smooth cubic surface. -/
theorem picardVec_canon :
    ∀ x : SchlafliLine, 3 * picardVec x 0 - ∑ j : Fin 6, picardVec x j.succ = 1 := by decide

/-- The **Schläfli graph** on the 27 lines of a smooth cubic surface, where two distinct lines
are adjacent iff they are skew (`lorentz x y = 0`). -/
@[expose] def schlafliGraph : SimpleGraph SchlafliLine where
  Adj x y := x ≠ y ∧ lorentz x y = 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [lorentz_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `schlafliGraph`. -/
theorem schlafliGraph_def (x y : SchlafliLine) :
    schlafliGraph.Adj x y = (x ≠ y ∧ lorentz x y = 0) :=
  rfl

/-- Adjacency characterization for `schlafliGraph`. -/
@[simp, grind =]
theorem schlafliGraph_adj {x y : SchlafliLine} :
    schlafliGraph.Adj x y ↔ x ≠ y ∧ lorentz x y = 0 :=
  Iff.rfl

/-- Decidability of adjacency in `schlafliGraph`. -/
instance instDecidableRelSchlafliGraphAdj : DecidableRel schlafliGraph.Adj := fun x y ↦
  inferInstanceAs <| Decidable (x ≠ y ∧ lorentz x y = 0)

/-- Adjacency in the complement `schlafliGraphᶜ` holds iff two distinct lines intersect
(`lorentz x y = 1`). -/
theorem schlafliGraph_compl_adj_iff {x y : SchlafliLine} :
    schlafliGraphᶜ.Adj x y ↔ x ≠ y ∧ lorentz x y = 1 := by
  rw [SimpleGraph.compl_adj, schlafliGraph_adj]
  constructor
  · rintro ⟨hne, hnot⟩
    refine ⟨hne, ?_⟩
    rcases lorentz_zero_or_one x y hne with h0 | h1
    · exact False.elim (hnot ⟨hne, h0⟩)
    · exact h1
  · rintro ⟨hne, h1⟩
    exact ⟨hne, fun ⟨_, h0⟩ ↦ by omega⟩

end SchlafliGraph

/-! ### 3. Shannon Capacity Bounds and Haemers's Strict Inequality -/

section HaemersInequality

/-- **Haemers's upper bound on the complement of the Schläfli graph**:
$\Theta(\overline{G}) \le 7$, obtained from the $27 \times 7$ Minkowski Gram factorization of the
Lorentzian intersection matrix. -/
theorem shannonCapacity_schlafliGraph_compl_le_seven : (schlafliGraphᶜ).shannonCapacity ≤ 7 := by
  let B : Matrix SchlafliLine (Fin 7) ℝ := fun x k ↦ (picardVec x k : ℝ)
  let C : Matrix (Fin 7) SchlafliLine ℝ :=
    Fin.cases (fun y ↦ (picardVec y 0 : ℝ)) (fun j y ↦ -(picardVec y j.succ : ℝ))
  have hBC : ∀ x y : SchlafliLine, (B * C) x y = (lorentz x y : ℝ) := by
    intro x y
    change ∑ k : Fin 7, B x k * C k y =
      ((picardVec x 0 * picardVec y 0 -
        ∑ j : Fin 6, picardVec x j.succ * picardVec y j.succ : ℤ) : ℝ)
    rw [Fin.sum_univ_succ]
    simp only [B, C, Fin.cases_zero, Fin.cases_succ, mul_neg, sub_eq_add_neg,
      Finset.sum_neg_distrib]
    push_cast
    rfl
  have hdiag : ∀ x : SchlafliLine, (B * C) x x ≠ 0 := fun x ↦ by
    rw [hBC, lorentz_self]
    norm_num
  have hoff : ∀ x y : SchlafliLine, x ≠ y → ¬ (schlafliGraphᶜ).Adj x y → (B * C) x y = 0 := by
    intro x y hxy hnot
    rw [SimpleGraph.compl_adj, not_and_or, not_not] at hnot
    have hadj : schlafliGraph.Adj x y := not_not.mp (hnot.resolve_left hxy)
    rw [hBC, (schlafliGraph_adj.mp hadj).2, Int.cast_zero]
  have hcap := shannonCapacity_le_of_matrix_factorization (schlafliGraphᶜ) B C hdiag hoff
  simpa using hcap

private noncomputable def schlafliDualMatrix : Matrix SchlafliLine SchlafliLine ℝ :=
  fun x y ↦ (3 : ℝ) / 2 - (3 : ℝ) / 2 * (lorentz x y : ℝ)

private lemma schlafliDualMatrix_sub_ones_posSemidef :
    (schlafliDualMatrix - Matrix.of (fun _ _ : SchlafliLine ↦ (1 : ℝ))).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  let J : Matrix SchlafliLine SchlafliLine ℝ := Matrix.of (fun _ _ : SchlafliLine ↦ (1 : ℝ))
  refine ⟨?_, ?_⟩
  · ext x y
    simp [schlafliDualMatrix, lorentz_symm x y]
  · intro v
    let p : SchlafliLine → Fin 6 → ℝ := fun x k ↦ 3 * (picardVec x k.succ : ℝ) - 1
    let p0 : SchlafliLine → ℝ := fun x ↦ 3 * (picardVec x 0 : ℝ) - 3
    have hp_sum : ∀ x : SchlafliLine, ∑ k : Fin 6, p x k = 3 * p0 x := by
      intro x
      have hcanon : 3 * (picardVec x 0 : ℝ) - ∑ k : Fin 6, (picardVec x k.succ : ℝ) = 1 := by
        exact_mod_cast picardVec_canon x
      simp only [p, p0, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      linarith
    have hentry : ∀ x y : SchlafliLine,
        (schlafliDualMatrix - J) x y =
          (1 / 6 : ℝ) * ((∑ k : Fin 6, p x k * p y k) - p0 x * p0 y) := by
      intro x y
      have hcx : ∑ k : Fin 6, (picardVec x k.succ : ℝ) = 3 * (picardVec x 0 : ℝ) - 1 := by
        have h : 3 * (picardVec x 0 : ℝ) - ∑ k : Fin 6, (picardVec x k.succ : ℝ) = 1 := by
          exact_mod_cast picardVec_canon x
        linarith
      have hcy : ∑ k : Fin 6, (picardVec y k.succ : ℝ) = 3 * (picardVec y 0 : ℝ) - 1 := by
        have h : 3 * (picardVec y 0 : ℝ) - ∑ k : Fin 6, (picardVec y k.succ : ℝ) = 1 := by
          exact_mod_cast picardVec_canon y
        linarith
      have hsum_prod :
          ∑ k : Fin 6, p x k * p y k =
            9 * (∑ k : Fin 6, (picardVec x k.succ : ℝ) * (picardVec y k.succ : ℝ)) -
              3 * (∑ k : Fin 6, (picardVec x k.succ : ℝ)) -
              3 * (∑ k : Fin 6, (picardVec y k.succ : ℝ)) + 6 := by
        have hterm : ∀ k : Fin 6, p x k * p y k =
            9 * ((picardVec x k.succ : ℝ) * (picardVec y k.succ : ℝ)) -
              3 * (picardVec x k.succ : ℝ) - 3 * (picardVec y k.succ : ℝ) + 1 := fun k ↦ by
          dsimp only [p]
          ring
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
          mul_one]
      simp only [Matrix.sub_apply, schlafliDualMatrix, J, Matrix.of_apply, lorentz_def,
        Int.cast_sub, Int.cast_mul, Int.cast_sum, p0, hsum_prod, hcx, hcy]
      ring
    let s : Fin 6 → ℝ := fun k ↦ ∑ x : SchlafliLine, v x * p x k
    let s0 : ℝ := ∑ x : SchlafliLine, v x * p0 x
    have hs_sum : ∑ k : Fin 6, s k = 3 * s0 := by
      simp only [s, s0]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hp_sum]
      calc ∑ x : SchlafliLine, v x * (3 * p0 x)
        _ = 3 * ∑ x : SchlafliLine, v x * p0 x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
    have hquad : star v ⬝ᵥ ((schlafliDualMatrix - J) *ᵥ v) =
        (1 / 6 : ℝ) * ((∑ k : Fin 6, s k ^ 2) - s0 ^ 2) := by
      change ∑ x : SchlafliLine, star (v x) *
          ∑ y : SchlafliLine, (schlafliDualMatrix - J) x y * v y =
        (1 / 6 : ℝ) * ((∑ k : Fin 6, s k ^ 2) - s0 ^ 2)
      simp only [star_trivial, hentry]
      have h1 : ∑ x : SchlafliLine, v x * ∑ y : SchlafliLine,
          (1 / 6 : ℝ) * ((∑ k : Fin 6, p x k * p y k) - p0 x * p0 y) * v y =
          (1 / 6 : ℝ) * ((∑ k : Fin 6, (∑ x : SchlafliLine, v x * p x k) *
              (∑ y : SchlafliLine, v y * p y k)) -
            (∑ x : SchlafliLine, v x * p0 x) * (∑ y : SchlafliLine, v y * p0 y)) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_sub, sub_mul, Finset.sum_sub_distrib]
        congr 1
        · have hswap : ∑ x : SchlafliLine, ∑ y : SchlafliLine, ∑ k : Fin 6,
              v x * ((1 / 6 : ℝ) * (p x k * p y k) * v y) =
              ∑ x : SchlafliLine, ∑ k : Fin 6, ∑ y : SchlafliLine,
              v x * ((1 / 6 : ℝ) * (p x k * p y k) * v y) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          rw [hswap, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦
            Finset.sum_congr rfl fun y _ ↦ by ring
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          refine Finset.sum_congr rfl fun y _ ↦ by ring
      simpa only [s, s0, sq] using h1
    have hcs : 0 ≤ 9 * (∑ k : Fin 6, s k ^ 2) - (∑ k : Fin 6, s k) ^ 2 := by
      simp only [Fin.sum_univ_six]
      have hid : 9 * (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2 + s 4 ^ 2 + s 5 ^ 2) -
          (s 0 + s 1 + s 2 + s 3 + s 4 + s 5) ^ 2 =
          3 * (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2 + s 4 ^ 2 + s 5 ^ 2) +
            ((s 0 - s 1) ^ 2 + (s 0 - s 2) ^ 2 + (s 0 - s 3) ^ 2 +
             (s 0 - s 4) ^ 2 + (s 0 - s 5) ^ 2 + (s 1 - s 2) ^ 2 +
             (s 1 - s 3) ^ 2 + (s 1 - s 4) ^ 2 + (s 1 - s 5) ^ 2 +
             (s 2 - s 3) ^ 2 + (s 2 - s 4) ^ 2 + (s 2 - s 5) ^ 2 +
             (s 3 - s 4) ^ 2 + (s 3 - s 5) ^ 2 + (s 4 - s 5) ^ 2) := by ring
      rw [hid]
      positivity
    rw [hs_sum] at hcs
    rw [hquad]
    linarith

/-- **Lovász $\vartheta$-number upper bound on the Schläfli graph**: $\vartheta(G) \le 3$, proved
via the dual SDP certificate $M_{xy} = \frac{3}{2} - \frac{3}{2}\langle x, y \rangle$. -/
theorem lovaszTheta_schlafliGraph_le_three : schlafliGraph.lovaszTheta ≤ 3 := by
  refine SimpleGraph.lovaszTheta_le_of_dual_certificate (M := schlafliDualMatrix) (t := 3)
    (fun x ↦ ?_) (fun x y hxy hnot ↦ ?_) schlafliDualMatrix_sub_ones_posSemidef
  · simp [schlafliDualMatrix, lorentz_self]
  · have hl : lorentz x y = 1 := by
      rcases lorentz_zero_or_one x y hxy with h0 | h1
      · exact False.elim (hnot ⟨hxy, h0⟩)
      · exact h1
    simp [schlafliDualMatrix, hl]

/-- **Lovász upper bound on the Schläfli graph**: $\Theta(G) \le \vartheta(G) \le 3$. -/
theorem shannonCapacity_schlafliGraph_le_three : schlafliGraph.shannonCapacity ≤ 3 :=
  schlafliGraph.shannonCapacity_le_lovaszTheta.trans lovaszTheta_schlafliGraph_le_three

/-- For every finite simple graph `G`, the diagonal `{(v, v) | v : V}` is an independent set of
`G ⊠ Gᶜ`, yielding `Fintype.card V ≤ (G ⊠ Gᶜ).indepNum`. -/
theorem card_le_indepNum_strongProd_compl {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ (G ⊠ Gᶜ).indepNum := by
  classical
  let diag : Finset (V × V) := Finset.univ.image fun v : V ↦ (v, v)
  have hcard : diag.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ]
  have hind : (G ⊠ Gᶜ).IsIndepSet (diag : Set (V × V)) := by
    intro p hp q hq hpq hadj
    simp only [diag, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hp hq
    obtain ⟨u, rfl⟩ := hp
    obtain ⟨v, rfl⟩ := hq
    rw [SimpleGraph.strongProd_adj, SimpleGraph.compl_adj] at hadj
    rcases hadj with ⟨_, h1, h2⟩
    have huv : u ≠ v := fun h ↦ hpq (by rw [h])
    rcases h1 with rfl | hadj1
    · exact huv rfl
    · rcases h2 with rfl | ⟨_, hnot2⟩
      · exact huv rfl
      · exact hnot2 hadj1
  simpa [hcard] using hind.card_le_indepNum

/-- The strong product `schlafliGraph ⊠ schlafliGraphᶜ` has independence number at least `27`. -/
theorem twenty_seven_le_indepNum_schlafliGraph_strongProd_compl :
    27 ≤ (schlafliGraph ⊠ schlafliGraphᶜ).indepNum := by
  rw [← card_schlafliLine]
  exact card_le_indepNum_strongProd_compl schlafliGraph

/-- **Haemers's strict inequality (vertex-count form)**: for the Schläfli graph $G$,
$\Theta(G)\,\Theta(\overline{G}) < |V(G)|$. -/
theorem shannonCapacity_schlafliGraph_mul_lt_card :
    schlafliGraph.shannonCapacity * (schlafliGraphᶜ).shannonCapacity <
      (Fintype.card SchlafliLine : ℝ) := by
  have h1 : 0 ≤ schlafliGraph.shannonCapacity := schlafliGraph.shannonCapacity_nonneg
  have h2 : 0 ≤ (schlafliGraphᶜ).shannonCapacity := (schlafliGraphᶜ).shannonCapacity_nonneg
  have hle1 : schlafliGraph.shannonCapacity ≤ 3 := shannonCapacity_schlafliGraph_le_three
  have hle2 : (schlafliGraphᶜ).shannonCapacity ≤ 7 := shannonCapacity_schlafliGraph_compl_le_seven
  have hmul : schlafliGraph.shannonCapacity * (schlafliGraphᶜ).shannonCapacity ≤ 21 := by
    nlinarith
  have hcard : (Fintype.card SchlafliLine : ℝ) = 27 := by exact_mod_cast card_schlafliLine
  linarith

/-- **Haemers's strict inequality (strong-product capacity form)**: for the Schläfli graph $G$,
$\Theta(G)\,\Theta(\overline{G}) < \Theta(G \boxtimes \overline{G})$, disproving Shannon's
multiplicativity conjecture. -/
theorem shannonCapacity_schlafliGraph_mul_lt_strongProd :
    schlafliGraph.shannonCapacity * (schlafliGraphᶜ).shannonCapacity <
      (schlafliGraph ⊠ schlafliGraphᶜ).shannonCapacity := by
  calc schlafliGraph.shannonCapacity * (schlafliGraphᶜ).shannonCapacity
    _ < (Fintype.card SchlafliLine : ℝ) := shannonCapacity_schlafliGraph_mul_lt_card
    _ ≤ ((schlafliGraph ⊠ schlafliGraphᶜ).indepNum : ℝ) := by
      exact_mod_cast card_le_indepNum_strongProd_compl schlafliGraph
    _ ≤ (schlafliGraph ⊠ schlafliGraphᶜ).shannonCapacity :=
      (schlafliGraph ⊠ schlafliGraphᶜ).indepNum_le_shannonCapacity

/-- Lower bound $9 \le \vartheta(\overline{G})$ for the complement of the Schläfli graph, from
$27 \le \alpha(G \boxtimes \overline{G}) \le \vartheta(G \boxtimes \overline{G}) =
\vartheta(G)\,\vartheta(\overline{G}) \le 3\,\vartheta(\overline{G})$. -/
theorem nine_le_lovaszTheta_schlafliGraph_compl : 9 ≤ (schlafliGraphᶜ).lovaszTheta := by
  have h27 : (27 : ℝ) ≤ (schlafliGraph ⊠ schlafliGraphᶜ).indepNum := by
    exact_mod_cast twenty_seven_le_indepNum_schlafliGraph_strongProd_compl
  have htheta_prod : ((schlafliGraph ⊠ schlafliGraphᶜ).indepNum : ℝ) ≤
      schlafliGraph.lovaszTheta * (schlafliGraphᶜ).lovaszTheta := by
    simpa [SimpleGraph.lovaszTheta_strongProd] using
      (schlafliGraph ⊠ schlafliGraphᶜ).indepNum_le_lovaszTheta
  have h3 : schlafliGraph.lovaszTheta ≤ 3 := lovaszTheta_schlafliGraph_le_three
  have hnn : 0 ≤ (schlafliGraphᶜ).lovaszTheta :=
    zero_le_one.trans (schlafliGraphᶜ).one_le_lovaszTheta
  nlinarith

/-- Strict separation between Shannon capacity and Lovász's $\vartheta$-number on the complement
of the Schläfli graph (`main.tex`, lines 141–142):
`(schlafliGraphᶜ).shannonCapacity < (schlafliGraphᶜ).lovaszTheta`. -/
theorem shannonCapacity_lt_lovaszTheta_schlafliGraph_compl :
    (schlafliGraphᶜ).shannonCapacity < (schlafliGraphᶜ).lovaszTheta := by
  have h7 : (schlafliGraphᶜ).shannonCapacity ≤ 7 := shannonCapacity_schlafliGraph_compl_le_seven
  have h9 : 9 ≤ (schlafliGraphᶜ).lovaszTheta := nine_le_lovaszTheta_schlafliGraph_compl
  linarith

/-- Existence of a finite simple graph with Shannon capacity strictly smaller than its Lovász
$\vartheta$-number (`main.tex`, lines 141–142). -/
theorem exists_shannonCapacity_lt_lovaszTheta :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.shannonCapacity < G.lovaszTheta :=
  ⟨SchlafliLine, inferInstance, schlafliGraphᶜ, shannonCapacity_lt_lovaszTheta_schlafliGraph_compl⟩

end HaemersInequality

end Papers.arxiv_2204_06853
