module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talya Eden, Shyam Narayanan, Jakub Tětek,
   "Sampling an Edge in Sublinear Time Exactly and Optimally", arXiv:2211.04981,
   https://arxiv.org/abs/2211.04981. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04981.GraphQuery
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Light/Heavy Degree Bounds and 2-Query Coin Lifting

This module establishes the degree threshold `θ = ⌈√(6 m)⌉`, light/heavy vertex definitions, the
structural bound `d_ℓ(v) / d(v) ∈ [2/3, 1]` for every heavy vertex `v` (`main.tex:765-767`), the
quantitative bound `3 * θ ≤ 10 * √m` (`main.tex:776`), and the exact 2-query lifting of any
`CoinAlgorithm` onto random-neighbor lightness trials `B_i = [d(w_i) ≤ θ]` (`main.tex:741-742`).

## Main definitions

* `Papers.arxiv_2211_04981.threshold`, `IsLight`, `IsHeavy`, `lightNeighbors`, `heavyNeighbors`,
  `heavyVertices`, `lightDegree`, `heavyDegree`.
* `Papers.arxiv_2211_04981.runCoinOnNeighborLight`: 2-query coin lifting.

## Main results

* `heavyDegree_le_third_degree`, `two_thirds_le_lightDegree_div_degree`: every heavy vertex has at
  least two thirds of its neighbors light (holding for any upper bound `mHat ≥ m`).
* `three_mul_threshold_le_ten_sqrt`: `3 * ⌈√(6 m)⌉ ≤ 10 * √m` for all `m ≥ 1`.
* `runCoinOnNeighborLight_outputProb`, `runCoinOnNeighborLight_expectedQueries_le_of_hasExpTail`:
  exact output distribution and `2 * C / (1 - ρ)` query bound for lifted coin algorithms.
-/

public section

open scoped ENNReal unitInterval BigOperators
open Finset

namespace Papers.arxiv_2211_04981

/-! ### Light/Heavy Threshold and Structural Degree Bounds -/

/-- The degree threshold `θ = ⌈√(6 * m)⌉` (`main.tex:701, 765`). -/
@[expose] noncomputable def threshold (m : ℕ) : ℕ :=
  Nat.ceil (Real.sqrt (6 * (m : ℝ)))

theorem threshold_eq_ceil_sqrt (m : ℕ) : threshold m = Nat.ceil (Real.sqrt (6 * (m : ℝ))) := rfl

theorem threshold_pos {m : ℕ} (hm : 0 < m) : 0 < threshold m := by
  dsimp [threshold]
  exact Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by positivity))

theorem sqrt_six_mul_le_threshold (m : ℕ) : Real.sqrt (6 * (m : ℝ)) ≤ (threshold m : ℝ) :=
  Nat.le_ceil _

theorem six_mul_le_threshold_sq (m : ℕ) : 6 * m ≤ threshold m * threshold m := by
  have hreal : (6 * (m : ℝ)) ≤ ((threshold m : ℝ)) ^ 2 := by
    calc
      6 * (m : ℝ) = (Real.sqrt (6 * (m : ℝ))) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ (threshold m : ℝ) ^ 2 := by
        gcongr
        exact sqrt_six_mul_le_threshold m
  have hnat : ((6 * m : ℕ) : ℝ) ≤ ((threshold m * threshold m : ℕ) : ℝ) := by
    push_cast; linarith [sq (threshold m : ℝ)]
  exact_mod_cast hnat

/-- Quantitative upper bound `3 * ⌈√(6 m)⌉ ≤ 10 * √m` for all `m ≥ 1` (`main.tex:776`). -/
theorem three_mul_threshold_le_ten_sqrt {m : ℕ} (hm : 0 < m) :
    3 * (threshold m : ℝ) ≤ 10 * Real.sqrt (m : ℝ) := by
  by_cases hm4 : m ≤ 3
  · interval_cases m
    · have hθ : threshold 1 ≤ 3 := Nat.ceil_le.mpr (by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num)
      have hθr : (threshold 1 : ℝ) ≤ 3 := by exact_mod_cast hθ
      simp only [Nat.cast_one, Real.sqrt_one]; linarith
    · have hθ : threshold 2 ≤ 4 := Nat.ceil_le.mpr (by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num)
      have hθr : (threshold 2 : ℝ) ≤ 4 := by exact_mod_cast hθ
      have hsq : (12 : ℝ) ≤ 10 * Real.sqrt 2 := by
        have h1 : (12 : ℝ) ^ 2 ≤ (10 * Real.sqrt 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      simp only [Nat.cast_ofNat]; linarith
    · have hθ : threshold 3 ≤ 5 := Nat.ceil_le.mpr (by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num)
      have hθr : (threshold 3 : ℝ) ≤ 5 := by exact_mod_cast hθ
      have hsq : (15 : ℝ) ≤ 10 * Real.sqrt 3 := by
        have h1 : (15 : ℝ) ^ 2 ≤ (10 * Real.sqrt 3) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 3]
      simp only [Nat.cast_ofNat]; linarith
  · have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 4 ≤ m by omega)
    have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      have : Real.sqrt 4 ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hm_ge4
      have h4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hceil : (threshold m : ℝ) < Real.sqrt (6 * (m : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    have hsqrt6 : Real.sqrt (6 : ℝ) ≤ 17 / 6 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hprod : Real.sqrt (6 * (m : ℝ)) = Real.sqrt 6 * Real.sqrt (m : ℝ) :=
      Real.sqrt_mul (by norm_num) _
    nlinarith [Real.sqrt_nonneg (m : ℝ)]

section DegreeBounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A vertex `v` is light (with threshold `θ`) if `d(v) ≤ θ` (`main.tex:721`). -/
@[expose] def IsLight (θ : ℕ) (v : V) : Prop := G.degree v ≤ θ

theorem isLight_iff (θ : ℕ) (v : V) : IsLight G θ v ↔ G.degree v ≤ θ := Iff.rfl

/-- A vertex `v` is heavy (with threshold `θ`) if `d(v) > θ` (`main.tex:766`). -/
@[expose] def IsHeavy (θ : ℕ) (v : V) : Prop := θ < G.degree v

theorem isHeavy_iff (θ : ℕ) (v : V) : IsHeavy G θ v ↔ θ < G.degree v := Iff.rfl

/-- The finset of light neighbors of `v`, denoted `Γ_L(v)` in `main.tex:726`. -/
@[expose] def lightNeighbors (θ : ℕ) (v : V) : Finset V :=
  (G.neighborFinset v).filter fun w ↦ G.degree w ≤ θ

/-- The finset of heavy neighbors of `v`. -/
@[expose] def heavyNeighbors (θ : ℕ) (v : V) : Finset V :=
  (G.neighborFinset v).filter fun w ↦ θ < G.degree w

/-- The finset of all heavy vertices `H = { w | d(w) > θ }` (`main.tex:765`). -/
@[expose] def heavyVertices (θ : ℕ) : Finset V :=
  Finset.univ.filter fun w ↦ θ < G.degree w

/-- Number of light neighbors of `v`, denoted `d_ℓ(v)` in `main.tex:716`. -/
@[expose] def lightDegree (θ : ℕ) (v : V) : ℕ := #(lightNeighbors G θ v)

theorem lightDegree_eq_card_filter (θ : ℕ) (v : V) :
    lightDegree G θ v = #((G.neighborFinset v).filter fun w ↦ G.degree w ≤ θ) := rfl

/-- Number of heavy neighbors of `v`, denoted `deg_H(v)` in `main.tex:766`. -/
@[expose] def heavyDegree (θ : ℕ) (v : V) : ℕ := #(heavyNeighbors G θ v)

theorem lightDegree_add_heavyDegree (θ : ℕ) (v : V) :
    lightDegree G θ v + heavyDegree G θ v = G.degree v := by
  classical
  have hdisj : Disjoint (lightNeighbors G θ v) (heavyNeighbors G θ v) := by
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [lightNeighbors, heavyNeighbors, Finset.mem_filter] at hw₁ hw₂
    omega
  have hunion : lightNeighbors G θ v ∪ heavyNeighbors G θ v = G.neighborFinset v := by
    ext w
    simp only [Finset.mem_union, lightNeighbors, heavyNeighbors, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hle : G.degree w ≤ θ
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, by omega⟩
  rw [lightDegree, heavyDegree, ← Finset.card_union_of_disjoint hdisj, hunion,
    G.card_neighborFinset_eq_degree]

theorem heavyVertices_card_mul_le (θ : ℕ) :
    #(heavyVertices G θ) * θ ≤ 2 * #G.edgeFinset := by
  calc
    #(heavyVertices G θ) * θ
        = ∑ _w ∈ heavyVertices G θ, θ := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ w ∈ heavyVertices G θ, G.degree w := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          exact (Finset.mem_filter.mp hw).2.le
    _ ≤ ∑ w : V, G.degree w := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges

/-- Key structural inequality (`main.tex:766`, generalized to any upper bound `mHat ≥ m` per
`main.tex:697`): every heavy vertex `v` has at most `d(v) / 3` heavy neighbors. -/
theorem heavyDegree_le_third_degree {mHat : ℕ} (hmHat : 0 < mHat) (hle : #G.edgeFinset ≤ mHat)
    {v : V} (hv : IsHeavy G (threshold mHat) v) :
    3 * heavyDegree G (threshold mHat) v ≤ G.degree v := by
  have hsub : heavyNeighbors G (threshold mHat) v ⊆ heavyVertices G (threshold mHat) := by
    intro w hw
    simp only [heavyNeighbors, heavyVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.2
  have hdeg_le_H : heavyDegree G (threshold mHat) v ≤ #(heavyVertices G (threshold mHat)) :=
    Finset.card_le_card hsub
  have hH_mul : 3 * #(heavyVertices G (threshold mHat)) * threshold mHat ≤
      threshold mHat * threshold mHat := by
    calc
      3 * #(heavyVertices G (threshold mHat)) * threshold mHat
          = 3 * (#(heavyVertices G (threshold mHat)) * threshold mHat) := by ring
      _ ≤ 3 * (2 * #G.edgeFinset) := Nat.mul_le_mul_left 3 (heavyVertices_card_mul_le G _)
      _ ≤ 3 * (2 * mHat) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left 2 hle)
      _ = 6 * mHat := by ring
      _ ≤ threshold mHat * threshold mHat := six_mul_le_threshold_sq mHat
  have h3H_le : 3 * #(heavyVertices G (threshold mHat)) ≤ threshold mHat :=
    Nat.le_of_mul_le_mul_right hH_mul (threshold_pos hmHat)
  exact le_trans (Nat.mul_le_mul_left 3 hdeg_le_H) (le_trans h3H_le hv.le)

/-- Consequently, for every heavy vertex `v`, the fraction of light neighbors
`p = d_ℓ(v) / d(v)` lies in `[2/3, 1]` (`main.tex:767`). -/
theorem two_thirds_le_lightDegree_div_degree {mHat : ℕ} (hmHat : 0 < mHat)
    (hle : #G.edgeFinset ≤ mHat) {v : V} (hv : IsHeavy G (threshold mHat) v) :
    (2 / 3 : ℝ) ≤ (lightDegree G (threshold mHat) v : ℝ) / (G.degree v : ℝ) ∧
      (lightDegree G (threshold mHat) v : ℝ) / (G.degree v : ℝ) ≤ 1 := by
  have hd_pos_nat : 0 < G.degree v := lt_trans (threshold_pos hmHat) hv
  have hd_pos : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr hd_pos_nat
  have hsum : lightDegree G (threshold mHat) v + heavyDegree G (threshold mHat) v = G.degree v :=
    lightDegree_add_heavyDegree G (threshold mHat) v
  have h3 : 3 * heavyDegree G (threshold mHat) v ≤ G.degree v :=
    heavyDegree_le_third_degree G hmHat hle hv
  have hsum_r : (lightDegree G (threshold mHat) v : ℝ) + (heavyDegree G (threshold mHat) v : ℝ) =
      (G.degree v : ℝ) := by exact_mod_cast hsum
  have h3_r : 3 * (heavyDegree G (threshold mHat) v : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast h3
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hd_pos]; linarith
  · rw [div_le_one hd_pos]
    linarith [Nat.cast_nonneg (α := ℝ) (heavyDegree G (threshold mHat) v)]

end DegreeBounds

/-! ### 2-Query Lifting of a Coin Algorithm onto Neighbor-Lightness Trials -/

private def liftQuery {V : Type} {n : ℕ} {S : Type} (v : V) (dv : ℕ) :
    (S × Fin dv) ⊕ (S × V) → GraphQuery V n
  | .inl p => .neighbor v p.2.1
  | .inr p => .degree p.2

private noncomputable def liftEmbed {V : Type} {α : Type}
    (C : CoinAlgorithm α) (dv : ℕ) (hdv : 0 < dv) :
    α ⊕ C.State → PMF (α ⊕ ((C.State × Fin dv) ⊕ (C.State × V)))
  | .inl a => PMF.pure (.inl a)
  | .inr s =>
    let _ : Nonempty (Fin dv) := ⟨⟨0, hdv⟩⟩
    (Cslib.Probability.PMF.uniformOfFintype (Fin dv)).map fun j ↦ .inr (.inl (s, j))

private noncomputable def liftStep {V : Type} {n : ℕ} {α : Type}
    (C : CoinAlgorithm α) (v : V) (dv θ : ℕ) (hdv : 0 < dv) :
    ∀ st : (C.State × Fin dv) ⊕ (C.State × V),
      (liftQuery (n := n) v dv st).Response → PMF (α ⊕ ((C.State × Fin dv) ⊕ (C.State × V)))
  | .inl (s, _), some w => PMF.pure (.inr (.inr (s, w)))
  | .inl (s, _), none => (C.step s false).bind (liftEmbed C dv hdv)
  | .inr (s, _), (dw : ℕ) => (C.step s (decide (dw ≤ θ))).bind (liftEmbed C dv hdv)

/-- Lift any `CoinAlgorithm α` to a `GraphQueryAlg V n α` where each coin trial queries a
uniformly random neighbor `w` of `v` (among `Fin dv`) and then queries `d(w)`, returning
`decide (d(w) ≤ θ)` (`main.tex:741-742`). Each trial uses exactly `2` graph queries. -/
noncomputable def runCoinOnNeighborLight {V : Type} {n : ℕ} {α : Type}
    (C : CoinAlgorithm α) (v : V) (dv θ : ℕ) (hdv : 0 < dv) :
    GraphQueryAlg V n α where
  State := (C.State × Fin dv) ⊕ (C.State × V)
  init := C.init.bind (liftEmbed C dv hdv)
  query := liftQuery v dv
  step := liftStep C v dv θ hdv

private noncomputable def lightFrac {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : ℕ) (v : V) (hdv : 0 < G.degree v) : I :=
  ⟨(lightDegree G θ v : ℝ) / (G.degree v : ℝ), by positivity, by
    have hsum := lightDegree_add_heavyDegree G θ v
    have hd_pos : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr hdv
    rw [div_le_one hd_pos]
    exact_mod_cast (show lightDegree G θ v ≤ G.degree v by omega)⟩

section LiftProofs

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n : ℕ}

private theorem neighborLight_coin_dist (ig : IndexedGraph G n) (v : V) (θ : ℕ)
    (hdv : 0 < G.degree v) :
    let _ : Nonempty (Fin (G.degree v)) := ⟨⟨0, hdv⟩⟩
    (Cslib.Probability.PMF.uniformOfFintype (Fin (G.degree v))).map
        (fun j ↦ decide (G.degree (ig.neighborEquiv v j).1 ≤ θ)) =
      Cslib.Probability.PMF.coin (lightFrac G θ v hdv) := by
  let _ : Nonempty (Fin (G.degree v)) := ⟨⟨0, hdv⟩⟩
  have hsum : lightDegree G θ v + heavyDegree G θ v = G.degree v :=
    lightDegree_add_heavyDegree G θ v
  have hd_pos : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr hdv
  have hcard_light : #(Finset.univ.filter fun j : Fin (G.degree v) ↦
      G.degree (ig.neighborEquiv v j).1 ≤ θ) = lightDegree G θ v := by
    rw [lightDegree]
    refine Finset.card_bij (fun j _ ↦ (ig.neighborEquiv v j).1) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_filter.mpr ⟨(ig.neighborEquiv v j).2, hj⟩
    · intro j₁ _ j₂ _ h
      exact (ig.neighborEquiv v).injective (Subtype.ext h)
    · intro w hw
      obtain ⟨hwN, hwL⟩ := Finset.mem_filter.mp hw
      refine ⟨(ig.neighborEquiv v).symm ⟨w, hwN⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Equiv.apply_symm_apply]; exact hwL
      · simp
  have hcard_heavy : #(Finset.univ.filter fun j : Fin (G.degree v) ↦
      ¬ G.degree (ig.neighborEquiv v j).1 ≤ θ) = heavyDegree G θ v := by
    have hcompl := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (G.degree v))))
      (p := fun j : Fin (G.degree v) ↦ G.degree (ig.neighborEquiv v j).1 ≤ θ)
    rw [Finset.card_univ, Fintype.card_fin, hcard_light] at hcompl
    omega
  ext b
  rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.coin_apply]
  simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
  cases b with
  | true =>
    simp only [↓reduceIte, true_eq_decide_iff, lightFrac]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_light]
    rw [ENNReal.ofReal_div_of_pos hd_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      div_eq_mul_inv]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, false_eq_decide_iff, lightFrac]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_heavy]
    have hsub : 1 - (lightDegree G θ v : ℝ) / (G.degree v : ℝ) =
        (heavyDegree G θ v : ℝ) / (G.degree v : ℝ) := by
      have hsr : (lightDegree G θ v : ℝ) + (heavyDegree G θ v : ℝ) = (G.degree v : ℝ) := by
        exact_mod_cast hsum
      field_simp [hd_pos.ne']; linarith
    rw [hsub, ENNReal.ofReal_div_of_pos hd_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      div_eq_mul_inv]

private noncomputable def liftInl {α : Type} (C : CoinAlgorithm α) (v : V) (dv θ : ℕ)
    (hdv : 0 < dv) (s : C.State) (j : Fin dv) :
    (runCoinOnNeighborLight (n := n) C v dv θ hdv).State :=
  Sum.inl (s, j)

private noncomputable def liftInr {α : Type} (C : CoinAlgorithm α) (v : V) (dv θ : ℕ)
    (hdv : 0 < dv) (s : C.State) (w : V) :
    (runCoinOnNeighborLight (n := n) C v dv θ hdv).State :=
  Sum.inr (s, w)

private theorem runCoinOnNeighborLight_run_eq {α : Type}
    (ig : IndexedGraph G n) (C : CoinAlgorithm α) (v : V) (θ : ℕ) (hdv : 0 < G.degree v)
    (k : ℕ) :
    (runCoinOnNeighborLight C v (G.degree v) θ hdv).run ig.answer (2 * k) =
      C.run (Cslib.Probability.PMF.coin (lightFrac G θ v hdv)) k ∧
    (runCoinOnNeighborLight C v (G.degree v) θ hdv).run ig.answer (2 * k + 1) =
      C.run (Cslib.Probability.PMF.coin (lightFrac G θ v hdv)) k := by
  let _ : Nonempty (Fin (G.degree v)) := ⟨⟨0, hdv⟩⟩
  set L := runCoinOnNeighborLight (n := n) C v (G.degree v) θ hdv
  set p := lightFrac G θ v hdv
  let emb : α ⊕ C.State → PMF (α ⊕ L.State) := liftEmbed C (G.degree v) hdv
  have hstep2 : ∀ (m : ℕ) (s : C.State),
      (emb (.inr s)).bind (L.runFrom ig.answer (m + 2)) =
        (Cslib.Probability.PMF.coin p).bind fun b ↦
          ((C.step s b).bind emb).bind (L.runFrom ig.answer m) := by
    intro m s
    have hemb_s : emb (.inr s) =
        (Cslib.Probability.PMF.uniformOfFintype (Fin (G.degree v))).map
          fun j ↦ .inr (liftInl (n := n) C v (G.degree v) θ hdv s j) := rfl
    rw [hemb_s, PMF.bind_map]
    have h1 : ∀ j : Fin (G.degree v),
        L.runFrom ig.answer (m + 2) (.inr (liftInl (n := n) C v (G.degree v) θ hdv s j)) =
          ((C.step s (decide (G.degree (ig.neighborEquiv v j).1 ≤ θ))).bind emb).bind
            (L.runFrom ig.answer m) := by
      intro j
      rw [GraphQueryAlg.runFrom_succ_inr]
      have hq1 : L.step (liftInl (n := n) C v (G.degree v) θ hdv s j)
          (ig.answer (L.query (liftInl (n := n) C v (G.degree v) θ hdv s j))) =
          PMF.pure (.inr (liftInr (n := n) C v (G.degree v) θ hdv s (ig.neighborEquiv v j).1)) := by
        change liftStep C v (G.degree v) θ hdv (.inl (s, j)) (ig.answer (.neighbor v j.1)) = _
        rw [IndexedGraph.answer_neighbor_of_lt ig v j.2]
        rfl
      rw [hq1, PMF.pure_bind, GraphQueryAlg.runFrom_succ_inr]
      have hq2 : L.step (liftInr (n := n) C v (G.degree v) θ hdv s (ig.neighborEquiv v j).1)
          (ig.answer (L.query (liftInr (n := n) C v (G.degree v) θ hdv s
            (ig.neighborEquiv v j).1))) =
          (C.step s (decide (G.degree (ig.neighborEquiv v j).1 ≤ θ))).bind emb := by
        rfl
      rw [hq2]
    change (Cslib.Probability.PMF.uniformOfFintype (Fin (G.degree v))).bind
      (fun j ↦ L.runFrom ig.answer (m + 2) (.inr (liftInl (n := n) C v (G.degree v) θ hdv s j))) = _
    simp_rw [h1]
    have hdist := neighborLight_coin_dist ig v θ hdv
    rw [← hdist, PMF.bind_map]
    rfl
  have hfrom : ∀ (m : ℕ) (x : α ⊕ C.State),
      (emb x).bind (L.runFrom ig.answer (2 * m)) =
        CoinAlgorithm.runFrom C.step (Cslib.Probability.PMF.coin p) m x ∧
      (emb x).bind (L.runFrom ig.answer (2 * m + 1)) =
        CoinAlgorithm.runFrom C.step (Cslib.Probability.PMF.coin p) m x := by
    intro m
    induction m with
    | zero =>
      intro x
      cases x with
      | inl a =>
        have ha : emb (.inl a) = PMF.pure (.inl a) := rfl
        rw [ha, PMF.pure_bind, PMF.pure_bind, GraphQueryAlg.runFrom_inl,
          GraphQueryAlg.runFrom_inl, CoinAlgorithm.runFrom_inl]
        exact ⟨rfl, rfl⟩
      | inr s =>
        have hemb_s : emb (.inr s) =
            (Cslib.Probability.PMF.uniformOfFintype (Fin (G.degree v))).map
              fun j ↦ .inr (liftInl (n := n) C v (G.degree v) θ hdv s j) := rfl
        constructor
        · rw [hemb_s, PMF.bind_map]
          have h0 : ∀ j : Fin (G.degree v),
              L.runFrom ig.answer 0 (.inr (liftInl (n := n) C v (G.degree v) θ hdv s j)) =
                PMF.pure none := fun j ↦ GraphQueryAlg.runFrom_zero_inr L ig.answer _
          change (Cslib.Probability.PMF.uniformOfFintype (Fin (G.degree v))).bind
            (fun j ↦ L.runFrom ig.answer 0
              (.inr (liftInl (n := n) C v (G.degree v) θ hdv s j))) = _
          simp_rw [h0]
          simp [CoinAlgorithm.runFrom_zero_inr]
        · rw [hemb_s, PMF.bind_map]
          have h1 : ∀ j : Fin (G.degree v),
              L.runFrom ig.answer 1 (.inr (liftInl (n := n) C v (G.degree v) θ hdv s j)) =
                PMF.pure none := by
            intro j
            rw [GraphQueryAlg.runFrom_succ_inr]
            have hq1 : L.step (liftInl (n := n) C v (G.degree v) θ hdv s j)
                (ig.answer (L.query (liftInl (n := n) C v (G.degree v) θ hdv s j))) =
                PMF.pure (.inr (liftInr (n := n) C v (G.degree v) θ hdv s
                  (ig.neighborEquiv v j).1)) := by
              change liftStep C v (G.degree v) θ hdv (.inl (s, j)) (ig.answer (.neighbor v j.1)) = _
              rw [IndexedGraph.answer_neighbor_of_lt ig v j.2]
              rfl
            rw [hq1, PMF.pure_bind, GraphQueryAlg.runFrom_zero_inr]
          change (Cslib.Probability.PMF.uniformOfFintype (Fin (G.degree v))).bind
            (fun j ↦ L.runFrom ig.answer 1
              (.inr (liftInl (n := n) C v (G.degree v) θ hdv s j))) = _
          simp_rw [h1]
          simp [CoinAlgorithm.runFrom_zero_inr]
    | succ m ih =>
      intro x
      cases x with
      | inl a =>
        have ha : emb (.inl a) = PMF.pure (.inl a) := rfl
        rw [ha, PMF.pure_bind, PMF.pure_bind, GraphQueryAlg.runFrom_inl,
          GraphQueryAlg.runFrom_inl, CoinAlgorithm.runFrom_inl]
        exact ⟨rfl, rfl⟩
      | inr s =>
        constructor
        · rw [show 2 * (m + 1) = 2 * m + 2 by ring, hstep2, CoinAlgorithm.runFrom_succ_inr]
          congr 1; funext b
          rw [PMF.bind_bind]
          congr 1; funext y
          exact (ih y).1
        · rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, hstep2,
            CoinAlgorithm.runFrom_succ_inr]
          congr 1; funext b
          rw [PMF.bind_bind]
          congr 1; funext y
          exact (ih y).2
  have hrun : L.run ig.answer (2 * k) =
      C.init.bind fun x ↦ (emb x).bind (L.runFrom ig.answer (2 * k)) := by
    rw [GraphQueryAlg.run_eq_bind]
    change (C.init.bind emb).bind (L.runFrom ig.answer (2 * k)) = _
    rw [PMF.bind_bind]
  have hrun1 : L.run ig.answer (2 * k + 1) =
      C.init.bind fun x ↦ (emb x).bind (L.runFrom ig.answer (2 * k + 1)) := by
    rw [GraphQueryAlg.run_eq_bind]
    change (C.init.bind emb).bind (L.runFrom ig.answer (2 * k + 1)) = _
    rw [PMF.bind_bind]
  constructor
  · rw [hrun, CoinAlgorithm.run_eq_bind]; congr 1; funext x; exact (hfrom k x).1
  · rw [hrun1, CoinAlgorithm.run_eq_bind]; congr 1; funext x; exact (hfrom k x).2

/-- Exact output distribution of `runCoinOnNeighborLight`: matches `C` run on
`Bern(d_ℓ(v)/d(v))`. -/
theorem runCoinOnNeighborLight_outputProb {α : Type}
    (ig : IndexedGraph G n) (C : CoinAlgorithm α) (v : V) (θ : ℕ) (hdv : 0 < G.degree v)
    (a : α) :
    (runCoinOnNeighborLight C v (G.degree v) θ hdv).outputProb ig.answer a =
      C.outputProb (Cslib.Probability.PMF.coin ⟨(lightDegree G θ v : ℝ) / (G.degree v : ℝ),
        by positivity, by
          have hsum := lightDegree_add_heavyDegree G θ v
          have hd_pos : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr hdv
          rw [div_le_one hd_pos]
          exact_mod_cast (show lightDegree G θ v ≤ G.degree v by omega)⟩) a := by
  have heq := runCoinOnNeighborLight_run_eq ig C v θ hdv
  rw [GraphQueryAlg.outputProb_eq_iSup, CoinAlgorithm.outputProb_eq_iSup]
  apply le_antisymm
  · refine iSup_le fun m ↦ ?_
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [(heq k).1]
      exact le_iSup (fun j ↦ C.run (Cslib.Probability.PMF.coin (lightFrac G θ v hdv)) j (some a)) k
    · rw [(heq k).2]
      exact le_iSup (fun j ↦ C.run (Cslib.Probability.PMF.coin (lightFrac G θ v hdv)) j (some a)) k
  · refine iSup_le fun k ↦ ?_
    change C.run (Cslib.Probability.PMF.coin (lightFrac G θ v hdv)) k (some a) ≤ _
    rw [← (heq k).1]
    exact le_iSup (fun m ↦ (runCoinOnNeighborLight C v (G.degree v) θ hdv).run ig.answer m
      (some a)) (2 * k)

/-- Expected query bound for `runCoinOnNeighborLight`: at most `2 * K / (1 - ρ)` queries whenever
`C` has exponential tail `(K, ρ)`. -/
theorem runCoinOnNeighborLight_expectedQueries_le_of_hasExpTail {α : Type}
    (ig : IndexedGraph G n) (C : CoinAlgorithm α) (v : V) (θ : ℕ) (hdv : 0 < G.degree v)
    {K ρ : ℝ} (hK : 0 ≤ K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (htail : C.HasExpTail (Cslib.Probability.PMF.coin ⟨(lightDegree G θ v : ℝ) / (G.degree v : ℝ),
      by positivity, by
        have hsum := lightDegree_add_heavyDegree G θ v
        have hd_pos : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr hdv
        rw [div_le_one hd_pos]
        exact_mod_cast (show lightDegree G θ v ≤ G.degree v by omega)⟩) K ρ) :
    (runCoinOnNeighborLight C v (G.degree v) θ hdv).expectedQueries ig.answer ≤
      ENNReal.ofReal (2 * (K / (1 - ρ))) := by
  have heq := runCoinOnNeighborLight_run_eq ig C v θ hdv
  rw [GraphQueryAlg.expectedQueries_eq_tsum]
  let f : ℕ → ℝ≥0∞ := fun m ↦ (runCoinOnNeighborLight C v (G.degree v) θ hdv).run ig.answer m none
  have hsplit : ∑' m : ℕ, f m = ∑' k : ℕ, (f (2 * k) + f (2 * k + 1)) := by
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
    apply le_antisymm
    · refine iSup_le fun N ↦ ?_
      have h1 : ∑ m ∈ Finset.range N, f m ≤ ∑ m ∈ Finset.range (2 * N), f m :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      have h2 : ∑ m ∈ Finset.range (2 * N), f m =
          ∑ k ∈ Finset.range N, (f (2 * k) + f (2 * k + 1)) := by
        clear h1
        induction N with
        | zero => simp
        | succ N ih =>
          rw [show 2 * (N + 1) = (2 * N + 1) + 1 by ring, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]
      exact le_trans (h1.trans_eq h2)
        (le_iSup (fun K ↦ ∑ k ∈ Finset.range K, (f (2 * k) + f (2 * k + 1))) N)
    · refine iSup_le fun K ↦ ?_
      have h2 : ∑ k ∈ Finset.range K, (f (2 * k) + f (2 * k + 1)) =
          ∑ m ∈ Finset.range (2 * K), f m := by
        induction K with
        | zero => simp
        | succ K ih =>
          rw [show 2 * (K + 1) = (2 * K + 1) + 1 by ring, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]
      rw [h2]
      exact le_iSup (fun N ↦ ∑ m ∈ Finset.range N, f m) (2 * K)
  change ∑' m : ℕ, f m ≤ _
  rw [hsplit]
  have hpair : ∀ k : ℕ, f (2 * k) + f (2 * k + 1) =
      2 * C.run (Cslib.Probability.PMF.coin (lightFrac G θ v hdv)) k none := by
    intro k
    dsimp [f]
    rw [(heq k).1, (heq k).2, two_mul]
  simp_rw [hpair, ENNReal.tsum_mul_left]
  calc
    2 * ∑' k : ℕ, C.run (Cslib.Probability.PMF.coin (lightFrac G θ v hdv)) k none
        ≤ 2 * ∑' k : ℕ, ENNReal.ofReal (K * ρ ^ k) :=
          mul_le_mul_right (tsum_le_tsum htail) 2
    _ = 2 * (ENNReal.ofReal K * (1 - ENNReal.ofReal ρ)⁻¹) := by
          congr 1
          have hterm : ∀ k : ℕ, ENNReal.ofReal (K * ρ ^ k) =
              ENNReal.ofReal K * (ENNReal.ofReal ρ) ^ k := fun k ↦ by
            rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_pow hρ0]
          simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ = ENNReal.ofReal (2 * (K / (1 - ρ))) := by
          have hsub : 0 < 1 - ρ := sub_pos.mpr hρ1
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_sub 1 hρ0, ← ENNReal.ofReal_inv_of_pos hsub,
            ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_mul (by norm_num), div_eq_mul_inv]

end LiftProofs

end Papers.arxiv_2211_04981
