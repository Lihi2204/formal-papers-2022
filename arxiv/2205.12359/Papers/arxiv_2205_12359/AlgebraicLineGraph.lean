module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Alomari, Mohammad Abudayah, Manal
   Ghanem, "The $\gamma$-Signless Laplacian Adjacency Matrix of Mixed Graphs", arXiv:2205.12359,
   https://arxiv.org/abs/2205.12359. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Omar Alomari, Mohammad Abudayah, and Manal
Ghanem, "The $\gamma$-Signless Laplacian Adjacency Matrix of Mixed Graphs", arXiv:2205.12359 (v1),
https://arxiv.org/abs/2205.12359. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md.
-/

public import PaperLib.Combinatorics.MixedGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The $\gamma$-Incidence Matrix and Algebraic Line Mixed Graph

This module formalizes Section 2 of `arXiv:2205.12359v1`, introducing the primitive third root of
unity $\gamma = e^{2\pi i / 3}$, the $\gamma$-incidence matrix $B_\gamma(X)$ of a finite mixed
graph $X$, and the algebraic line mixed graph $AL_X$ on the underlying edge set of $X$, together
with the underlying line-graph identity $\Gamma(AL_X) = L_{\Gamma(X)}$, vertex degrees in $AL_X$,
entrywise Gram matrix identities for $B_\gamma B_\gamma^*$ and $B_\gamma^* B_\gamma$, and the
kernel characterization of $B_\gamma^*$.

## Main declarations

- **Primitive third root of unity**: `thirdRootGamma`, `thirdRootGamma_def`,
  `isPrimitiveRoot_thirdRootGamma`, `norm_thirdRootGamma`, `thirdRootGamma_pow_three`,
  `star_thirdRootGamma`, `star_thirdRootGamma_sq`, `sq_sq_thirdRootGamma`,
  `thirdRootGamma_mul_star`, `star_mul_thirdRootGamma`, `thirdRootGamma_mul_sq`,
  `sq_mul_thirdRootGamma`, `one_add_thirdRootGamma_add_sq`, `thirdRootGamma_add_star`,
  `re_thirdRootGamma`, `thirdRootGamma_ne_zero`, `thirdRootGamma_ne_one`,
  `thirdRootGamma_ne_neg_one`, `neg_one_pow_mul_eq_one_iff_of_pow_three_eq_one`.
- **The $\gamma$-incidence matrix**: `gammaIncMatrix`, `gammaIncMatrix_def`,
  `gammaIncMatrix_apply`, `gammaIncMatrix_of_mem_digon`, `gammaIncMatrix_of_digon_mem`,
  `gammaIncMatrix_of_digon_mem_right`, `gammaIncMatrix_of_arc_initial`,
  `gammaIncMatrix_of_arc_terminal`, `gammaIncMatrix_of_notMem`, `gammaIncMatrix_ofSimpleGraph`,
  `gammaIncMatrix_underlyingGraph`.
- **Algebraic line mixed graph and vertex degrees**: `algebraicLineGraph`,
  `algebraicLineGraph_digon_adj`, `algebraicLineGraph_arc`,
  `instDecidableRelAlgebraicLineGraphDigonAdj`, `instDecidableRelAlgebraicLineGraphArc`,
  `underlyingGraph_algebraicLineGraph`, `two_le_edgeDegreeSum`,
  `degree_algebraicLineGraph_add_two`, `degree_algebraicLineGraph`.
- **Entrywise Gram matrix identities and kernel of $B_\gamma^*$**:
  `gammaIncMatrix_mul_conjTranspose_diag`, `gammaIncMatrix_mul_conjTranspose_offDiag`,
  `conjTranspose_gammaIncMatrix_mul_diag`, `conjTranspose_gammaIncMatrix_mul_offDiag`,
  `conjTranspose_gammaIncMatrix_mulVec_eq_zero_iff`.

## Source correspondence

`signless10.tex` (`arXiv:2205.12359v1`, Sections 2–3):
- Primitive third root of unity $\gamma = e^{2\pi i/3}$ and $\gamma$-incidence matrix $B_\gamma(X)$
  (Section 2, lines 116–125): `thirdRootGamma`, `gammaIncMatrix`, `gammaIncMatrix_of_digon_mem`,
  `gammaIncMatrix_of_arc_initial`, `gammaIncMatrix_of_arc_terminal`, `gammaIncMatrix_of_notMem`.
- Observation 1 (lines 127–135) and Equation (1) (lines 151–153):
  `gammaIncMatrix_ofSimpleGraph`, `gammaIncMatrix_underlyingGraph`,
  `gammaIncMatrix_mul_conjTranspose_diag`, `gammaIncMatrix_mul_conjTranspose_offDiag`,
  `conjTranspose_gammaIncMatrix_mul_diag`, `conjTranspose_gammaIncMatrix_mul_offDiag`.
- Definition 2 (lines 138–148) and Equation (2) (lines 155–157):
  `algebraicLineGraph`, `underlyingGraph_algebraicLineGraph`.
- Vertex degrees in $AL_X$ (Section 3, lines 199, 231): `two_le_edgeDegreeSum`,
  `degree_algebraicLineGraph_add_two`, `degree_algebraicLineGraph`.
- Kernel relation for $B_\gamma^*$ and cube-root parity condition (Section 3, Theorem 3, lines
  209–215): `conjTranspose_gammaIncMatrix_mulVec_eq_zero_iff`,
  `neg_one_pow_mul_eq_one_iff_of_pow_three_eq_one`.
-/

public section

namespace Papers.arxiv_2205_12359

open Finset MixedGraph
open scoped Matrix

/-! ### Primitive Third Root of Unity $\gamma = e^{2\pi i / 3}$ -/

section ThirdRootGamma

/-- The primitive third root of unity $\gamma = e^{2\pi i / 3} \in \mathbb{C}$. -/
noncomputable def thirdRootGamma : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / 3)

/-- Definitional unfolding of `thirdRootGamma`. -/
theorem thirdRootGamma_def :
    thirdRootGamma = Complex.exp (2 * ↑Real.pi * Complex.I / 3) := by
  unfold thirdRootGamma; rfl

/-- `thirdRootGamma` is a primitive cube root of unity in `ℂ`. -/
theorem isPrimitiveRoot_thirdRootGamma : IsPrimitiveRoot thirdRootGamma 3 := by
  simpa [thirdRootGamma_def] using Complex.isPrimitiveRoot_exp 3 (by decide)

/-- `thirdRootGamma` has complex norm `1`. -/
@[simp] theorem norm_thirdRootGamma : ‖thirdRootGamma‖ = 1 :=
  isPrimitiveRoot_thirdRootGamma.norm'_eq_one (by decide)

/-- `thirdRootGamma` cubes to `1`. -/
@[simp] theorem thirdRootGamma_pow_three : thirdRootGamma ^ 3 = 1 :=
  isPrimitiveRoot_thirdRootGamma.pow_eq_one

/-- `thirdRootGamma * thirdRootGamma ^ 2 = 1`. -/
@[simp] theorem thirdRootGamma_mul_sq : thirdRootGamma * thirdRootGamma ^ 2 = 1 := by
  rw [← pow_succ', thirdRootGamma_pow_three]

/-- `thirdRootGamma ^ 2 * thirdRootGamma = 1`. -/
@[simp] theorem sq_mul_thirdRootGamma : thirdRootGamma ^ 2 * thirdRootGamma = 1 := by
  rw [mul_comm, thirdRootGamma_mul_sq]

/-- `(thirdRootGamma ^ 2) ^ 2 = thirdRootGamma`. -/
@[simp] theorem sq_sq_thirdRootGamma : (thirdRootGamma ^ 2) ^ 2 = thirdRootGamma := by
  calc
    (thirdRootGamma ^ 2) ^ 2 = thirdRootGamma ^ 3 * thirdRootGamma := by ring
    _ = thirdRootGamma := by rw [thirdRootGamma_pow_three, one_mul]

/-- `thirdRootGamma` is nonzero. -/
theorem thirdRootGamma_ne_zero : thirdRootGamma ≠ 0 :=
  isPrimitiveRoot_thirdRootGamma.ne_zero (by decide)

/-- `thirdRootGamma` is distinct from `1`. -/
theorem thirdRootGamma_ne_one : thirdRootGamma ≠ 1 :=
  isPrimitiveRoot_thirdRootGamma.ne_one (by decide)

/-- `thirdRootGamma` is distinct from `-1`. -/
theorem thirdRootGamma_ne_neg_one : thirdRootGamma ≠ -1 := by
  intro h; have hpow := thirdRootGamma_pow_three; rw [h] at hpow; norm_num at hpow

/-- Cyclotomic relation `1 + thirdRootGamma + thirdRootGamma ^ 2 = 0`. -/
theorem one_add_thirdRootGamma_add_sq : 1 + thirdRootGamma + thirdRootGamma ^ 2 = 0 := by
  have hfac : (thirdRootGamma - 1) * (1 + thirdRootGamma + thirdRootGamma ^ 2) = 0 := by
    calc
      (thirdRootGamma - 1) * (1 + thirdRootGamma + thirdRootGamma ^ 2)
          = thirdRootGamma ^ 3 - 1 := by ring
      _ = 0 := by rw [thirdRootGamma_pow_three, sub_self]
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr thirdRootGamma_ne_one)

/-- Multiplying `thirdRootGamma` by its complex conjugate gives `1`. -/
theorem thirdRootGamma_mul_star : thirdRootGamma * star thirdRootGamma = 1 := by
  rw [Complex.star_def, Complex.mul_conj', norm_thirdRootGamma]; norm_num

/-- Multiplying `star thirdRootGamma` by `thirdRootGamma` gives `1`. -/
theorem star_mul_thirdRootGamma : star thirdRootGamma * thirdRootGamma = 1 := by
  rw [mul_comm, thirdRootGamma_mul_star]

/-- The complex conjugate of `thirdRootGamma` equals `thirdRootGamma ^ 2`. -/
@[simp] theorem star_thirdRootGamma : star thirdRootGamma = thirdRootGamma ^ 2 := by
  apply mul_left_cancel₀ thirdRootGamma_ne_zero
  rw [thirdRootGamma_mul_star, thirdRootGamma_mul_sq]

/-- The complex conjugate of `thirdRootGamma ^ 2` equals `thirdRootGamma`. -/
theorem star_thirdRootGamma_sq : star (thirdRootGamma ^ 2) = thirdRootGamma := by simp

/-- The sum of `thirdRootGamma` and its conjugate equals `-1`. -/
theorem thirdRootGamma_add_star : thirdRootGamma + star thirdRootGamma = -1 := by
  rw [star_thirdRootGamma]; linear_combination one_add_thirdRootGamma_add_sq

/-- The real part of `thirdRootGamma` equals `-1 / 2`. -/
theorem re_thirdRootGamma : thirdRootGamma.re = -1 / 2 := by
  have hre := congrArg Complex.re thirdRootGamma_add_star
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.neg_re,
    Complex.one_re] at hre
  linarith

/-- For any cube root of unity `z ∈ ℂ` (`z ^ 3 = 1`) and `k : ℕ`, `(-1) ^ k * z = 1` holds if
and only if `z = 1` and `k` is even. -/
theorem neg_one_pow_mul_eq_one_iff_of_pow_three_eq_one {z : ℂ} (hz : z ^ 3 = 1) (k : ℕ) :
    (-1 : ℂ) ^ k * z = 1 ↔ z = 1 ∧ Even k := by
  refine ⟨fun h ↦ ?_, fun ⟨hz1, hk⟩ ↦ by rw [hz1, hk.neg_one_pow, mul_one]⟩
  have hpow : (-1 : ℂ) ^ k = 1 := by
    calc
      (-1 : ℂ) ^ k = ((-1 : ℂ) ^ 3) ^ k * 1 := by norm_num
      _ = ((-1 : ℂ) ^ k) ^ 3 * z ^ 3 := by rw [pow_right_comm, hz]
      _ = ((-1 : ℂ) ^ k * z) ^ 3 := (mul_pow _ _ 3).symm
      _ = 1 := by rw [h, one_pow]
  refine ⟨by rwa [hpow, one_mul] at h, ?_⟩
  by_contra hnot
  rw [(Nat.not_even_iff_odd.mp hnot).neg_one_pow] at hpow
  norm_num at hpow

end ThirdRootGamma

/-! ### Private Vertex-Edge Incidence Role Helpers -/

section RoleHelpers

variable {V : Type*}

private lemma eq_of_mem_inter_of_ne {a b : Sym2 V} (hab : a ≠ b) {x y : V}
    (hx : x ∈ a ∧ x ∈ b) (hy : y ∈ a ∧ y ∈ b) : x = y := by
  by_contra hxy
  exact hab <| ((Sym2.mem_and_mem_iff hxy).mp ⟨hx.1, hy.1⟩).trans
    ((Sym2.mem_and_mem_iff hxy).mp ⟨hx.2, hy.2⟩).symm

private def IsDigonAt (X : MixedGraph V) (e : Sym2 V) (w : V) : Prop :=
  e ∈ X.digon.edgeSet ∧ w ∈ e

private def IsArcTermAt (X : MixedGraph V) (e : Sym2 V) (w : V) : Prop :=
  ∃ u : V, e = s(u, w) ∧ X.arc u w

private def IsArcInitAt (X : MixedGraph V) (e : Sym2 V) (w : V) : Prop :=
  ∃ v : V, e = s(w, v) ∧ X.arc w v

private lemma mem_of_isArcTermAt {X : MixedGraph V} {e : Sym2 V} {w : V}
    (h : IsArcTermAt X e w) : w ∈ e := by
  rcases h with ⟨u, rfl, -⟩; exact Sym2.mem_mk_right u w

private lemma mem_of_isArcInitAt {X : MixedGraph V} {e : Sym2 V} {w : V}
    (h : IsArcInitAt X e w) : w ∈ e := by
  rcases h with ⟨v, rfl, -⟩; exact Sym2.mem_mk_left w v

private lemma role_trichotomy_of_mem {X : MixedGraph V} {e : Sym2 V}
    (he : e ∈ X.underlyingGraph.edgeSet) {w : V} (hw : w ∈ e) :
    IsDigonAt X e w ∨ IsArcTermAt X e w ∨ IsArcInitAt X e w := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases (X.underlyingGraph.mem_edgeSet).mp he with hd | ha | ha
    · exact .inl ⟨(X.digon.mem_edgeSet).mpr hd, hw⟩
    · rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact .inr (.inr ⟨b, rfl, ha⟩)
      · exact .inr (.inl ⟨a, rfl, ha⟩)
    · rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact .inr (.inl ⟨b, Sym2.eq_swap, ha⟩)
      · exact .inr (.inr ⟨a, Sym2.eq_swap, ha⟩)

end RoleHelpers

/-! ### The $\gamma$-Incidence Matrix $B_\gamma(X)$ -/

section GammaIncMatrix

variable {V : Type*} (X : MixedGraph V) [Fintype V] [DecidableEq V]
  [DecidableRel X.digon.Adj] [DecidableRel X.arc]

/-- The $\gamma$-incidence matrix $B_\gamma(X)$ of a finite mixed graph `X`, indexed by vertices
`V` and underlying edges `X.underlyingGraph.edgeSet`, with entry `1` for digon incidence,
`thirdRootGamma` at the terminal vertex of an oriented arc, `thirdRootGamma ^ 2` at the initial
vertex of an oriented arc, and `0` otherwise. -/
noncomputable def gammaIncMatrix : Matrix V X.underlyingGraph.edgeSet ℂ :=
  Matrix.of fun v e ↦
    if (e : Sym2 V) ∈ X.digon.edgeSet ∧ v ∈ (e : Sym2 V) then 1
    else if ∃ u : V, (e : Sym2 V) = s(u, v) ∧ X.arc u v then thirdRootGamma
    else if ∃ w : V, (e : Sym2 V) = s(v, w) ∧ X.arc v w then thirdRootGamma ^ 2
    else 0

/-- Definitional unfolding of `gammaIncMatrix`. -/
theorem gammaIncMatrix_def :
    gammaIncMatrix X =
      Matrix.of fun (v : V) (e : X.underlyingGraph.edgeSet) ↦
        if (e : Sym2 V) ∈ X.digon.edgeSet ∧ v ∈ (e : Sym2 V) then 1
        else if ∃ u : V, (e : Sym2 V) = s(u, v) ∧ X.arc u v then thirdRootGamma
        else if ∃ w : V, (e : Sym2 V) = s(v, w) ∧ X.arc v w then thirdRootGamma ^ 2
        else 0 := by
  unfold gammaIncMatrix; rfl

/-- Pointwise evaluation of `gammaIncMatrix`. -/
theorem gammaIncMatrix_apply (v : V) (e : X.underlyingGraph.edgeSet) :
    gammaIncMatrix X v e =
      if (e : Sym2 V) ∈ X.digon.edgeSet ∧ v ∈ (e : Sym2 V) then 1
      else if ∃ u : V, (e : Sym2 V) = s(u, v) ∧ X.arc u v then thirdRootGamma
      else if ∃ w : V, (e : Sym2 V) = s(v, w) ∧ X.arc v w then thirdRootGamma ^ 2
      else 0 := by
  unfold gammaIncMatrix; rfl

/-- If `e` is a digon of `X` incident to `v`, then `gammaIncMatrix X v e = 1`. -/
theorem gammaIncMatrix_of_mem_digon {v : V} {e : X.underlyingGraph.edgeSet}
    (hd : (e : Sym2 V) ∈ X.digon.edgeSet) (hv : v ∈ (e : Sym2 V)) :
    gammaIncMatrix X v e = 1 := by
  rw [gammaIncMatrix_apply]; simp only [hd, hv, and_self, ↓reduceIte]

/-- At the left endpoint `u` of a digon `s(u, v)`, `gammaIncMatrix X` equals `1`. -/
theorem gammaIncMatrix_of_digon_mem {u v : V} (hd : X.digon.Adj u v)
    (he : s(u, v) ∈ X.underlyingGraph.edgeSet) :
    gammaIncMatrix X u ⟨s(u, v), he⟩ = 1 :=
  gammaIncMatrix_of_mem_digon X ((X.digon.mem_edgeSet).mpr hd) (Sym2.mem_mk_left u v)

/-- At the right endpoint `v` of a digon `s(u, v)`, `gammaIncMatrix X` equals `1`. -/
theorem gammaIncMatrix_of_digon_mem_right {u v : V} (hd : X.digon.Adj u v)
    (he : s(u, v) ∈ X.underlyingGraph.edgeSet) :
    gammaIncMatrix X v ⟨s(u, v), he⟩ = 1 :=
  gammaIncMatrix_of_mem_digon X ((X.digon.mem_edgeSet).mpr hd) (Sym2.mem_mk_right u v)

/-- At the terminal vertex `v` of an oriented arc `u → v`, `gammaIncMatrix X` equals
`thirdRootGamma`. -/
theorem gammaIncMatrix_of_arc_terminal {u v : V} (ha : X.arc u v)
    (he : s(u, v) ∈ X.underlyingGraph.edgeSet) :
    gammaIncMatrix X v ⟨s(u, v), he⟩ = thirdRootGamma := by
  rw [gammaIncMatrix_apply]; split_ifs with hd ht
  · exact (X.disjoint_digon_arc (X.digon.mem_edgeSet.mp hd.1) ha).elim
  · rfl
  all_goals exact (ht ⟨u, rfl, ha⟩).elim

/-- At the initial vertex `u` of an oriented arc `u → v`, `gammaIncMatrix X` equals
`thirdRootGamma ^ 2`. -/
theorem gammaIncMatrix_of_arc_initial {u v : V} (ha : X.arc u v)
    (he : s(u, v) ∈ X.underlyingGraph.edgeSet) :
    gammaIncMatrix X u ⟨s(u, v), he⟩ = thirdRootGamma ^ 2 := by
  rw [gammaIncMatrix_apply]; split_ifs with hd ht hi
  · exact (X.disjoint_digon_arc (X.digon.mem_edgeSet.mp hd.1) ha).elim
  · rcases ht with ⟨w, hsw, haw⟩
    rcases Sym2.eq_iff.mp hsw with ⟨rfl, rfl⟩ | ⟨-, rfl⟩
    · exact (X.arc_irrefl _ ha).elim
    · exact (X.arc_asymm ha haw).elim
  · rfl
  · exact (hi ⟨v, rfl, ha⟩).elim

/-- At any vertex `w` not incident to `e`, `gammaIncMatrix X w e = 0`. -/
theorem gammaIncMatrix_of_notMem {w : V} {e : X.underlyingGraph.edgeSet}
    (hw : w ∉ (e : Sym2 V)) : gammaIncMatrix X w e = 0 := by
  rw [gammaIncMatrix_apply]; split_ifs with hd ht hi
  · exact (hw hd.2).elim
  · exact (hw (mem_of_isArcTermAt ht)).elim
  · exact (hw (mem_of_isArcInitAt hi)).elim
  · rfl

private lemma gammaIncMatrix_of_isArcTermAt {w : V} {e : X.underlyingGraph.edgeSet}
    (ht : IsArcTermAt X (e : Sym2 V) w) : gammaIncMatrix X w e = thirdRootGamma := by
  rcases e with ⟨_, he₀⟩; rcases ht with ⟨u, rfl, ha⟩
  exact gammaIncMatrix_of_arc_terminal X ha he₀

private lemma gammaIncMatrix_of_isArcInitAt {w : V} {e : X.underlyingGraph.edgeSet}
    (hi : IsArcInitAt X (e : Sym2 V) w) : gammaIncMatrix X w e = thirdRootGamma ^ 2 := by
  rcases e with ⟨_, he₀⟩; rcases hi with ⟨v, rfl, ha⟩
  exact gammaIncMatrix_of_arc_initial X ha he₀

private lemma gammaIncMatrix_mul_star_self (v : V) (e : X.underlyingGraph.edgeSet) :
    gammaIncMatrix X v e * star (gammaIncMatrix X v e) =
      if v ∈ (e : Sym2 V) then 1 else 0 := by
  split_ifs with hv
  · rcases role_trichotomy_of_mem e.2 hv with hd | ht | hi
    · rw [gammaIncMatrix_of_mem_digon X hd.1 hd.2, star_one, mul_one]
    · rw [gammaIncMatrix_of_isArcTermAt X ht, thirdRootGamma_mul_star]
    · rw [gammaIncMatrix_of_isArcInitAt X hi, star_thirdRootGamma_sq, sq_mul_thirdRootGamma]
  · rw [gammaIncMatrix_of_notMem X hv, zero_mul]

private lemma star_mul_gammaIncMatrix_self (v : V) (e : X.underlyingGraph.edgeSet) :
    star (gammaIncMatrix X v e) * gammaIncMatrix X v e =
      if v ∈ (e : Sym2 V) then 1 else 0 := by
  rw [mul_comm, gammaIncMatrix_mul_star_self]

end GammaIncMatrix

section GammaIncMatrixSimpleGraph

variable {V : Type*}

/-- For a finite simple graph `G` viewed as the digon-only mixed graph `ofSimpleGraph G`, its
$\gamma$-incidence matrix agrees with the column restriction of the unoriented incidence matrix
`G.incMatrix ℂ` to `(ofSimpleGraph G).underlyingGraph.edgeSet`. -/
theorem gammaIncMatrix_ofSimpleGraph (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    gammaIncMatrix (ofSimpleGraph G) = (G.incMatrix ℂ).submatrix id Subtype.val := by
  ext v e
  rw [gammaIncMatrix_apply, Matrix.submatrix_apply, id_eq, SimpleGraph.incMatrix_apply']
  simp only [ofSimpleGraph_digon, ofSimpleGraph_arc, and_false, exists_false, ite_false]
  rfl

/-- For a finite mixed graph `X`, the $\gamma$-incidence matrix of
`ofSimpleGraph X.underlyingGraph` coincides with the edge-column restriction of
`X.underlyingGraph.incMatrix ℂ`. -/
theorem gammaIncMatrix_underlyingGraph (X : MixedGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    gammaIncMatrix (ofSimpleGraph X.underlyingGraph) =
      (X.underlyingGraph.incMatrix ℂ).submatrix id Subtype.val :=
  gammaIncMatrix_ofSimpleGraph X.underlyingGraph

end GammaIncMatrixSimpleGraph

/-! ### The Algebraic Line Mixed Graph $AL_X$ -/

section AlgebraicLineGraph

variable {V : Type*}

/-- The algebraic line mixed graph $AL_X$ of a mixed graph `X`, with vertex type
`X.underlyingGraph.edgeSet`, where distinct edges `e₁` and `e₂` form:
- a digon if both are digons sharing a vertex, or both are arcs with the same initial vertex or
  same terminal vertex;
- an oriented arc `e₁ → e₂` if `e₁` and `e₂` are arcs with terminal vertex of `e₁` equal to initial
  vertex of `e₂`, or `e₁` is a digon containing the terminal vertex of arc `e₂`, or `e₂` is a digon
  containing the initial vertex of arc `e₁`. -/
@[expose]
def algebraicLineGraph (X : MixedGraph V) : MixedGraph X.underlyingGraph.edgeSet where
  digon :=
    { Adj e₁ e₂ :=
        e₁ ≠ e₂ ∧
          (((e₁ : Sym2 V) ∈ X.digon.edgeSet ∧ (e₂ : Sym2 V) ∈ X.digon.edgeSet ∧
              ((e₁ : Sym2 V) ∩ (e₂ : Sym2 V) : Set V).Nonempty) ∨
            ∃ u₁ v₁ u₂ v₂ : V,
              (e₁ : Sym2 V) = s(u₁, v₁) ∧ X.arc u₁ v₁ ∧
              (e₂ : Sym2 V) = s(u₂, v₂) ∧ X.arc u₂ v₂ ∧ (u₁ = u₂ ∨ v₁ = v₂))
      symm := ⟨by
        rintro e₁ e₂ ⟨hne, ⟨hd₁, hd₂, w, hw₁, hw₂⟩ | ⟨u₁, v₁, u₂, v₂, he₁, ha₁, he₂, ha₂, h⟩⟩
        · exact ⟨hne.symm, .inl ⟨hd₂, hd₁, w, hw₂, hw₁⟩⟩
        · exact ⟨hne.symm, .inr ⟨u₂, v₂, u₁, v₁, he₂, ha₂, he₁, ha₁, h.imp Eq.symm Eq.symm⟩⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  arc e₁ e₂ :=
    e₁ ≠ e₂ ∧
      ((∃ u₁ w v₂ : V,
          (e₁ : Sym2 V) = s(u₁, w) ∧ X.arc u₁ w ∧
          (e₂ : Sym2 V) = s(w, v₂) ∧ X.arc w v₂) ∨
        ((e₁ : Sym2 V) ∈ X.digon.edgeSet ∧
          ∃ u₂ w : V, (e₂ : Sym2 V) = s(u₂, w) ∧ X.arc u₂ w ∧ w ∈ (e₁ : Sym2 V)) ∨
        ((e₂ : Sym2 V) ∈ X.digon.edgeSet ∧
          ∃ w v₁ : V, (e₁ : Sym2 V) = s(w, v₁) ∧ X.arc w v₁ ∧ w ∈ (e₂ : Sym2 V)))
  arc_asymm := by
    rintro e₁ e₂ ⟨hne, h₁₂⟩ ⟨-, h₂₁⟩
    have huniq : ∀ {x y : V}, (x ∈ (e₁ : Sym2 V) ∧ x ∈ (e₂ : Sym2 V)) →
        (y ∈ (e₁ : Sym2 V) ∧ y ∈ (e₂ : Sym2 V)) → x = y := fun hx hy ↦ by
      by_contra hxy
      exact hne <| Subtype.ext <| ((Sym2.mem_and_mem_iff hxy).mp ⟨hx.1, hy.1⟩).trans
        ((Sym2.mem_and_mem_iff hxy).mp ⟨hx.2, hy.2⟩).symm
    have hnot_ti : ∀ {e : Sym2 V} {u w v : V},
        e = s(u, w) → X.arc u w → e = s(w, v) → X.arc w v → False := fun he₁ ha₁ he₂ ha₂ ↦ by
      rcases Sym2.eq_iff.mp (he₁.symm.trans he₂) with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
      · exact X.arc_irrefl _ ha₁
      · exact X.arc_asymm ha₁ ha₂
    rcases h₁₂ with ⟨u₁, w₁, v₂, he₁, ha₁, he₂, ha₂⟩ | ⟨hd₁, u₂, w₁, he₂, ha₂, hw₁⟩ |
        ⟨hd₂, w₁, v₁, he₁, ha₁, hw₂⟩ <;>
      rcases h₂₁ with ⟨u₂', w₂, v₁', he₂', ha₂', he₁', ha₁'⟩ | ⟨hd₂', u₁', w₂, he₁', ha₁', hw₂'⟩ |
        ⟨hd₁', w₂, v₂', he₂', ha₂', hw₁'⟩
    · obtain rfl := huniq ⟨he₁ ▸ Sym2.mem_mk_right u₁ w₁, he₂ ▸ Sym2.mem_mk_left w₁ v₂⟩
        ⟨he₁' ▸ Sym2.mem_mk_left w₂ v₁', he₂' ▸ Sym2.mem_mk_right u₂' w₂⟩
      exact hnot_ti he₁ ha₁ he₁' ha₁'
    · exact X.disjoint_digon_arc (X.digon.mem_edgeSet.mp (he₂ ▸ hd₂')) ha₂
    · exact X.disjoint_digon_arc (X.digon.mem_edgeSet.mp (he₁ ▸ hd₁')) ha₁
    · exact X.disjoint_digon_arc (X.digon.mem_edgeSet.mp (he₁' ▸ hd₁)) ha₁'
    · exact X.disjoint_digon_arc (X.digon.mem_edgeSet.mp (he₁' ▸ hd₁)) ha₁'
    · obtain rfl := huniq ⟨hw₁, he₂ ▸ Sym2.mem_mk_right u₂ w₁⟩
        ⟨hw₁', he₂' ▸ Sym2.mem_mk_left w₂ v₂'⟩
      exact hnot_ti he₂ ha₂ he₂' ha₂'
    · exact X.disjoint_digon_arc (X.digon.mem_edgeSet.mp (he₂' ▸ hd₂)) ha₂'
    · obtain rfl := huniq ⟨he₁ ▸ Sym2.mem_mk_left w₁ v₁, hw₂⟩
        ⟨he₁' ▸ Sym2.mem_mk_right u₁' w₂, hw₂'⟩
      exact hnot_ti he₁' ha₁' he₁ ha₁
    · exact X.disjoint_digon_arc (X.digon.mem_edgeSet.mp (he₂' ▸ hd₂)) ha₂'
  disjoint_digon_arc := by
    rintro e₁ e₂ ⟨hne, hd⟩ ⟨-, ha⟩
    have huniq : ∀ {x y : V}, (x ∈ (e₁ : Sym2 V) ∧ x ∈ (e₂ : Sym2 V)) →
        (y ∈ (e₁ : Sym2 V) ∧ y ∈ (e₂ : Sym2 V)) → x = y := fun hx hy ↦ by
      by_contra hxy
      exact hne <| Subtype.ext <| ((Sym2.mem_and_mem_iff hxy).mp ⟨hx.1, hy.1⟩).trans
        ((Sym2.mem_and_mem_iff hxy).mp ⟨hx.2, hy.2⟩).symm
    have hnot_ti : ∀ {e : Sym2 V} {u w v : V},
        e = s(u, w) → X.arc u w → e = s(w, v) → X.arc w v → False := fun he₁ ha₁ he₂ ha₂ ↦ by
      rcases Sym2.eq_iff.mp (he₁.symm.trans he₂) with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
      · exact X.arc_irrefl _ ha₁
      · exact X.arc_asymm ha₁ ha₂
    rcases hd with ⟨hd₁, hd₂, w₁, hw₁, hw₂⟩ | ⟨u₁, v₁, u₂, v₂, he₁, ha₁, he₂, ha₂, hsame⟩ <;>
      rcases ha with ⟨u₁', w₂, v₂', he₁', ha₁', he₂', ha₂'⟩ | ⟨hd₁', u₂', w₂, he₂', ha₂', hw₁'⟩ |
        ⟨hd₂', w₂, v₁', he₁', ha₁', hw₂'⟩
    · exact X.disjoint_digon_arc (X.digon.mem_edgeSet.mp (he₁' ▸ hd₁)) ha₁'
    · exact X.disjoint_digon_arc (X.digon.mem_edgeSet.mp (he₂' ▸ hd₂)) ha₂'
    · exact X.disjoint_digon_arc (X.digon.mem_edgeSet.mp (he₁' ▸ hd₁)) ha₁'
    · rcases hsame with rfl | rfl
      · obtain rfl := huniq ⟨he₁ ▸ Sym2.mem_mk_left u₁ v₁, he₂ ▸ Sym2.mem_mk_left u₁ v₂⟩
          ⟨he₁' ▸ Sym2.mem_mk_right u₁' w₂, he₂' ▸ Sym2.mem_mk_left w₂ v₂'⟩
        exact hnot_ti he₁' ha₁' he₁ ha₁
      · obtain rfl := huniq ⟨he₁ ▸ Sym2.mem_mk_right u₁ v₁, he₂ ▸ Sym2.mem_mk_right u₂ v₁⟩
          ⟨he₁' ▸ Sym2.mem_mk_right u₁' w₂, he₂' ▸ Sym2.mem_mk_left w₂ v₂'⟩
        exact hnot_ti he₂ ha₂ he₂' ha₂'
    · exact X.disjoint_digon_arc (X.digon.mem_edgeSet.mp (he₁ ▸ hd₁')) ha₁
    · exact X.disjoint_digon_arc (X.digon.mem_edgeSet.mp (he₂ ▸ hd₂')) ha₂

/-- Characterization of digon adjacency in `algebraicLineGraph X`. -/
@[simp] theorem algebraicLineGraph_digon_adj (X : MixedGraph V)
    (e₁ e₂ : X.underlyingGraph.edgeSet) :
    (algebraicLineGraph X).digon.Adj e₁ e₂ ↔
      e₁ ≠ e₂ ∧
        (((e₁ : Sym2 V) ∈ X.digon.edgeSet ∧ (e₂ : Sym2 V) ∈ X.digon.edgeSet ∧
            ((e₁ : Sym2 V) ∩ (e₂ : Sym2 V) : Set V).Nonempty) ∨
          ∃ u₁ v₁ u₂ v₂ : V,
            (e₁ : Sym2 V) = s(u₁, v₁) ∧ X.arc u₁ v₁ ∧
            (e₂ : Sym2 V) = s(u₂, v₂) ∧ X.arc u₂ v₂ ∧ (u₁ = u₂ ∨ v₁ = v₂)) :=
  .rfl

/-- Characterization of oriented arcs in `algebraicLineGraph X`. -/
@[simp] theorem algebraicLineGraph_arc (X : MixedGraph V)
    (e₁ e₂ : X.underlyingGraph.edgeSet) :
    (algebraicLineGraph X).arc e₁ e₂ ↔
      e₁ ≠ e₂ ∧
        ((∃ u₁ w v₂ : V,
            (e₁ : Sym2 V) = s(u₁, w) ∧ X.arc u₁ w ∧
            (e₂ : Sym2 V) = s(w, v₂) ∧ X.arc w v₂) ∨
          ((e₁ : Sym2 V) ∈ X.digon.edgeSet ∧
            ∃ u₂ w : V, (e₂ : Sym2 V) = s(u₂, w) ∧ X.arc u₂ w ∧ w ∈ (e₁ : Sym2 V)) ∨
          ((e₂ : Sym2 V) ∈ X.digon.edgeSet ∧
            ∃ w v₁ : V, (e₁ : Sym2 V) = s(w, v₁) ∧ X.arc w v₁ ∧ w ∈ (e₂ : Sym2 V))) :=
  .rfl

/-- Decidability of digon adjacency in `algebraicLineGraph X` on a finite vertex type. -/
instance instDecidableRelAlgebraicLineGraphDigonAdj (X : MixedGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    DecidableRel (algebraicLineGraph X).digon.Adj :=
  fun e₁ e₂ ↦ decidable_of_iff
    (e₁ ≠ e₂ ∧
      (((e₁ : Sym2 V) ∈ X.digon.edgeSet ∧ (e₂ : Sym2 V) ∈ X.digon.edgeSet ∧
          ∃ w : V, w ∈ (e₁ : Sym2 V) ∧ w ∈ (e₂ : Sym2 V)) ∨
        ∃ u₁ v₁ u₂ v₂ : V,
          (e₁ : Sym2 V) = s(u₁, v₁) ∧ X.arc u₁ v₁ ∧
          (e₂ : Sym2 V) = s(u₂, v₂) ∧ X.arc u₂ v₂ ∧ (u₁ = u₂ ∨ v₁ = v₂)))
    (by simp [Set.Nonempty])

/-- Decidability of the oriented arc relation in `algebraicLineGraph X` on a finite vertex
type. -/
instance instDecidableRelAlgebraicLineGraphArc (X : MixedGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    DecidableRel (algebraicLineGraph X).arc :=
  fun e₁ e₂ ↦ inferInstanceAs <| Decidable <|
    e₁ ≠ e₂ ∧
      ((∃ u₁ w v₂ : V,
          (e₁ : Sym2 V) = s(u₁, w) ∧ X.arc u₁ w ∧
          (e₂ : Sym2 V) = s(w, v₂) ∧ X.arc w v₂) ∨
        ((e₁ : Sym2 V) ∈ X.digon.edgeSet ∧
          ∃ u₂ w : V, (e₂ : Sym2 V) = s(u₂, w) ∧ X.arc u₂ w ∧ w ∈ (e₁ : Sym2 V)) ∨
        ((e₂ : Sym2 V) ∈ X.digon.edgeSet ∧
          ∃ w v₁ : V, (e₁ : Sym2 V) = s(w, v₁) ∧ X.arc w v₁ ∧ w ∈ (e₂ : Sym2 V)))

private lemma algebraicLineGraph_digon_iff_roles (X : MixedGraph V)
    (e₁ e₂ : X.underlyingGraph.edgeSet) :
    (algebraicLineGraph X).digon.Adj e₁ e₂ ↔
      e₁ ≠ e₂ ∧ ∃ w : V,
        (IsDigonAt X e₁.1 w ∧ IsDigonAt X e₂.1 w) ∨
        (IsArcInitAt X e₁.1 w ∧ IsArcInitAt X e₂.1 w) ∨
        (IsArcTermAt X e₁.1 w ∧ IsArcTermAt X e₂.1 w) := by
  rw [algebraicLineGraph_digon_adj]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro (⟨hd₁, hd₂, w, hw₁, hw₂⟩ | ⟨u₁, v₁, u₂, v₂, he₁, ha₁, he₂, ha₂, hsame⟩)
    · exact ⟨w, .inl ⟨⟨hd₁, hw₁⟩, ⟨hd₂, hw₂⟩⟩⟩
    · rcases hsame with rfl | rfl
      · exact ⟨u₁, .inr (.inl ⟨⟨v₁, he₁, ha₁⟩, ⟨v₂, he₂, ha₂⟩⟩)⟩
      · exact ⟨v₁, .inr (.inr ⟨⟨u₁, he₁, ha₁⟩, ⟨u₂, he₂, ha₂⟩⟩)⟩
  · rintro ⟨w, ⟨⟨hd₁, hw₁⟩, ⟨hd₂, hw₂⟩⟩ | ⟨⟨v₁, he₁, ha₁⟩, ⟨v₂, he₂, ha₂⟩⟩ |
      ⟨⟨u₁, he₁, ha₁⟩, ⟨u₂, he₂, ha₂⟩⟩⟩
    · exact .inl ⟨hd₁, hd₂, w, hw₁, hw₂⟩
    · exact .inr ⟨w, v₁, w, v₂, he₁, ha₁, he₂, ha₂, .inl rfl⟩
    · exact .inr ⟨u₁, w, u₂, w, he₁, ha₁, he₂, ha₂, .inr rfl⟩

private lemma algebraicLineGraph_arc_iff_roles (X : MixedGraph V)
    (e₁ e₂ : X.underlyingGraph.edgeSet) :
    (algebraicLineGraph X).arc e₁ e₂ ↔
      e₁ ≠ e₂ ∧ ∃ w : V,
        (IsArcTermAt X e₁.1 w ∧ IsArcInitAt X e₂.1 w) ∨
        (IsDigonAt X e₁.1 w ∧ IsArcTermAt X e₂.1 w) ∨
        (IsArcInitAt X e₁.1 w ∧ IsDigonAt X e₂.1 w) := by
  rw [algebraicLineGraph_arc]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro (⟨u₁, w, v₂, he₁, ha₁, he₂, ha₂⟩ | ⟨hd₁, u₂, w, he₂, ha₂, hw₁⟩ |
      ⟨hd₂, w, v₁, he₁, ha₁, hw₂⟩)
    · exact ⟨w, .inl ⟨⟨u₁, he₁, ha₁⟩, ⟨v₂, he₂, ha₂⟩⟩⟩
    · exact ⟨w, .inr (.inl ⟨⟨hd₁, hw₁⟩, ⟨u₂, he₂, ha₂⟩⟩)⟩
    · exact ⟨w, .inr (.inr ⟨⟨v₁, he₁, ha₁⟩, ⟨hd₂, hw₂⟩⟩)⟩
  · rintro ⟨w, ⟨⟨u₁, he₁, ha₁⟩, ⟨v₂, he₂, ha₂⟩⟩ | ⟨⟨hd₁, hw₁⟩, ⟨u₂, he₂, ha₂⟩⟩ |
      ⟨⟨v₁, he₁, ha₁⟩, ⟨hd₂, hw₂⟩⟩⟩
    · exact .inl ⟨u₁, w, v₂, he₁, ha₁, he₂, ha₂⟩
    · exact .inr (.inl ⟨hd₁, u₂, w, he₂, ha₂, hw₁⟩)
    · exact .inr (.inr ⟨hd₂, w, v₁, he₁, ha₁, hw₂⟩)

/-- The underlying simple graph of the algebraic line mixed graph $AL_X$ coincides with the line
graph $L_{\Gamma(X)}$ of the underlying simple graph of `X`. -/
@[simp] theorem underlyingGraph_algebraicLineGraph (X : MixedGraph V) :
    (algebraicLineGraph X).underlyingGraph = X.underlyingGraph.lineGraph := by
  ext e₁ e₂
  rw [underlyingGraph_adj, SimpleGraph.lineGraph_adj_iff_exists,
    algebraicLineGraph_digon_iff_roles, algebraicLineGraph_arc_iff_roles,
    algebraicLineGraph_arc_iff_roles]
  refine ⟨?_, ?_⟩
  · rintro (⟨hne, w, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ |
      ⟨hne, w, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ |
      ⟨hne, w, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩)
    · exact ⟨hne, w, h₁.2, h₂.2⟩
    · exact ⟨hne, w, mem_of_isArcInitAt h₁, mem_of_isArcInitAt h₂⟩
    · exact ⟨hne, w, mem_of_isArcTermAt h₁, mem_of_isArcTermAt h₂⟩
    · exact ⟨hne, w, mem_of_isArcTermAt h₁, mem_of_isArcInitAt h₂⟩
    · exact ⟨hne, w, h₁.2, mem_of_isArcTermAt h₂⟩
    · exact ⟨hne, w, mem_of_isArcInitAt h₁, h₂.2⟩
    · exact ⟨hne.symm, w, mem_of_isArcInitAt h₂, mem_of_isArcTermAt h₁⟩
    · exact ⟨hne.symm, w, mem_of_isArcTermAt h₂, h₁.2⟩
    · exact ⟨hne.symm, w, h₂.2, mem_of_isArcInitAt h₁⟩
  · rintro ⟨hne, w, hw₁, hw₂⟩
    rcases role_trichotomy_of_mem e₁.2 hw₁ with hd₁ | ht₁ | hi₁ <;>
      rcases role_trichotomy_of_mem e₂.2 hw₂ with hd₂ | ht₂ | hi₂
    · exact .inl ⟨hne, w, .inl ⟨hd₁, hd₂⟩⟩
    · exact .inr (.inl ⟨hne, w, .inr (.inl ⟨hd₁, ht₂⟩)⟩)
    · exact .inr (.inr ⟨hne.symm, w, .inr (.inr ⟨hi₂, hd₁⟩)⟩)
    · exact .inr (.inr ⟨hne.symm, w, .inr (.inl ⟨hd₂, ht₁⟩)⟩)
    · exact .inl ⟨hne, w, .inr (.inr ⟨ht₁, ht₂⟩)⟩
    · exact .inr (.inl ⟨hne, w, .inl ⟨ht₁, hi₂⟩⟩)
    · exact .inr (.inl ⟨hne, w, .inr (.inr ⟨hi₁, hd₂⟩)⟩)
    · exact .inr (.inr ⟨hne.symm, w, .inl ⟨ht₂, hi₁⟩⟩)
    · exact .inl ⟨hne, w, .inr (.inl ⟨hi₁, hi₂⟩)⟩

end AlgebraicLineGraph

/-! ### Vertex Degrees in $AL_X$ -/

section AlgebraicLineGraphDegrees

variable {V : Type*} (X : MixedGraph V) [Fintype V]

/-- Every underlying edge `e` of a finite mixed graph `X` has endpoint degree sum at least `2`. -/
theorem two_le_edgeDegreeSum [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (e : X.underlyingGraph.edgeSet) : 2 ≤ X.edgeDegreeSum e.1 := by
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with
  | _ u v =>
    have hadj : X.underlyingGraph.Adj u v := (X.underlyingGraph.mem_edgeSet).mp he₀
    have hu : 0 < X.degree u := by
      rw [degree_def, SimpleGraph.degree_pos_iff_exists_adj]; exact ⟨v, hadj⟩
    have hv : 0 < X.degree v := by
      rw [degree_def, SimpleGraph.degree_pos_iff_exists_adj]; exact ⟨u, hadj.symm⟩
    rw [edgeDegreeSum_mk]; omega

private lemma card_filter_mem_edgeSet_eq_degree [DecidableEq V]
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (u : V) :
    #(Finset.univ.filter fun e' : X.underlyingGraph.edgeSet ↦ u ∈ (e' : Sym2 V)) = X.degree u := by
  rw [degree_def, ← X.underlyingGraph.card_incidenceFinset_eq_degree u]
  refine Finset.card_bij (fun e' _ ↦ (e' : Sym2 V)) (fun e' he' ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun a ha ↦ ?_
  · rw [SimpleGraph.mem_incidenceFinset]; exact ⟨e'.2, (Finset.mem_filter.mp he').2⟩
  · rw [SimpleGraph.mem_incidenceFinset] at ha
    exact ⟨⟨a, ha.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2⟩, rfl⟩

/-- In the algebraic line mixed graph $AL_X$, the degree of an edge-vertex `e` plus `2` equals the
endpoint degree sum `X.edgeDegreeSum e.1`. -/
theorem degree_algebraicLineGraph_add_two [DecidableEq V]
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (e : X.underlyingGraph.edgeSet) :
    (algebraicLineGraph X).degree e + 2 = X.edgeDegreeSum e.1 := by
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with
  | _ u v =>
    let eu : X.underlyingGraph.edgeSet := ⟨s(u, v), he₀⟩
    have hadj : X.underlyingGraph.Adj u v := (X.underlyingGraph.mem_edgeSet).mp he₀
    let S (w : V) := Finset.univ.filter fun e' : X.underlyingGraph.edgeSet ↦
      e' ≠ eu ∧ w ∈ (e' : Sym2 V)
    have hunion : (algebraicLineGraph X).underlyingGraph.neighborFinset eu = S u ∪ S v := by
      ext e'
      rw [SimpleGraph.mem_neighborFinset, underlyingGraph_algebraicLineGraph,
        SimpleGraph.lineGraph_adj_iff_exists]
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S, eu]
      refine ⟨fun ⟨hne, w, hw, hw'⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact .inl ⟨hne.symm, hw'⟩
        · exact .inr ⟨hne.symm, hw'⟩
      · rcases h with ⟨hne, hu⟩ | ⟨hne, hv⟩
        · exact ⟨hne.symm, u, Sym2.mem_mk_left u v, hu⟩
        · exact ⟨hne.symm, v, Sym2.mem_mk_right u v, hv⟩
    have hdisj : Disjoint (S u) (S v) := by
      rw [Finset.disjoint_left]
      intro e' heu hev
      exact (Finset.mem_filter.mp heu).2.1 <| Subtype.ext <|
        (Sym2.mem_and_mem_iff hadj.ne).mp ⟨(Finset.mem_filter.mp heu).2.2,
          (Finset.mem_filter.mp hev).2.2⟩
    have hcard : ∀ w : V, w ∈ (eu : Sym2 V) → #(S w) + 1 = X.degree w := by
      intro w hw
      have herase : S w = (Finset.univ.filter fun e' : X.underlyingGraph.edgeSet ↦
          w ∈ (e' : Sym2 V)).erase eu := by ext; simp [S, Finset.mem_erase]
      have hmem : eu ∈ Finset.univ.filter (fun e' : X.underlyingGraph.edgeSet ↦
          w ∈ (e' : Sym2 V)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
      rw [herase, Finset.card_erase_add_one hmem, card_filter_mem_edgeSet_eq_degree]
    have hu := hcard u (Sym2.mem_mk_left u v)
    have hv := hcard v (Sym2.mem_mk_right u v)
    change (algebraicLineGraph X).degree eu + 2 = X.edgeDegreeSum s(u, v)
    rw [degree_def, ← SimpleGraph.card_neighborFinset_eq_degree, hunion,
      Finset.card_union_of_disjoint hdisj, edgeDegreeSum_mk]
    omega

/-- In the algebraic line mixed graph $AL_X$, the degree of an edge-vertex `e` equals
`X.edgeDegreeSum e.1 - 2`. -/
theorem degree_algebraicLineGraph [DecidableEq V]
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (e : X.underlyingGraph.edgeSet) :
    (algebraicLineGraph X).degree e = X.edgeDegreeSum e.1 - 2 := by
  have h := degree_algebraicLineGraph_add_two X e; omega

end AlgebraicLineGraphDegrees

/-! ### Entrywise Gram Matrix Identities and Kernel of $B_\gamma^*$ -/

section GramAndKernel

variable {V : Type*} (X : MixedGraph V) [Fintype V] [DecidableEq V]
  [DecidableRel X.digon.Adj] [DecidableRel X.arc]

/-- For any vertex `u` of a finite mixed graph `X`, the `(u, u)`-entry of $B_\gamma B_\gamma^*$
equals the vertex degree `X.degree u`. -/
theorem gammaIncMatrix_mul_conjTranspose_diag (u : V) :
    (gammaIncMatrix X * (gammaIncMatrix X)ᴴ) u u = (X.degree u : ℂ) := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.conjTranspose_apply, gammaIncMatrix_mul_star_self]
  rw [Finset.sum_boole, ← card_filter_mem_edgeSet_eq_degree X u]

/-- For distinct vertices `u ≠ v` of a finite mixed graph `X`, the `(u, v)`-entry of
$B_\gamma B_\gamma^*$ equals `1` on a digon, `thirdRootGamma` on a forward arc `u → v`,
`star thirdRootGamma` on a reverse arc `v → u`, and `0` otherwise. -/
theorem gammaIncMatrix_mul_conjTranspose_offDiag {u v : V} (huv : u ≠ v) :
    (gammaIncMatrix X * (gammaIncMatrix X)ᴴ) u v =
      if X.digon.Adj u v then 1
      else if X.arc u v then thirdRootGamma
      else if X.arc v u then star thirdRootGamma
      else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.conjTranspose_apply]
  have hzero : ∀ e : X.underlyingGraph.edgeSet, (e : Sym2 V) ≠ s(u, v) →
      gammaIncMatrix X u e * star (gammaIncMatrix X v e) = 0 := by
    intro e hne
    by_cases hu : u ∈ (e : Sym2 V)
    · have hv : v ∉ (e : Sym2 V) := fun hv ↦ hne ((Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩)
      rw [gammaIncMatrix_of_notMem X hv, star_zero, mul_zero]
    · rw [gammaIncMatrix_of_notMem X hu, zero_mul]
  by_cases hadj : X.underlyingGraph.Adj u v
  · let e₀ : X.underlyingGraph.edgeSet := ⟨s(u, v), (X.underlyingGraph.mem_edgeSet).mpr hadj⟩
    rw [Finset.sum_eq_single e₀]
    · rcases hadj with hd | ha | ha
      · simp only [hd, ↓reduceIte]
        rw [gammaIncMatrix_of_digon_mem X hd e₀.2,
          gammaIncMatrix_of_digon_mem_right X hd e₀.2, star_one, mul_one]
      · simp only [X.not_digon_of_arc ha, ha, ↓reduceIte]
        rw [gammaIncMatrix_of_arc_initial X ha e₀.2, gammaIncMatrix_of_arc_terminal X ha e₀.2,
          star_thirdRootGamma, ← sq, sq_sq_thirdRootGamma]
      · have he₀' : e₀ =
            ⟨s(v, u), (X.underlyingGraph.mem_edgeSet).mpr (X.adj_underlyingGraph_of_arc ha)⟩ :=
          Subtype.ext Sym2.eq_swap
        simp only [X.not_digon_of_arc_symm ha, X.arc_asymm ha, ha, ↓reduceIte]
        rw [he₀', gammaIncMatrix_of_arc_terminal X ha _, gammaIncMatrix_of_arc_initial X ha _,
          star_thirdRootGamma_sq, star_thirdRootGamma, ← sq]
    · exact fun e _ hne ↦ hzero e fun heq ↦ hne (Subtype.ext heq)
    · exact fun hmem ↦ (hmem (Finset.mem_univ e₀)).elim
  · have hnd : ¬ X.digon.Adj u v := fun hd ↦ hadj (X.adj_underlyingGraph_of_digon hd)
    have hna : ¬ X.arc u v := fun ha ↦ hadj (X.adj_underlyingGraph_of_arc ha)
    have hna' : ¬ X.arc v u := fun ha ↦ hadj (X.adj_underlyingGraph_of_arc_symm ha)
    simp only [hnd, hna, hna', ↓reduceIte]
    refine Finset.sum_eq_zero fun e _ ↦ hzero e fun heq ↦ hadj ?_
    have hmem := e.2
    rwa [heq, SimpleGraph.mem_edgeSet] at hmem

/-- For every underlying edge `e` of a finite mixed graph `X`, the `(e, e)`-entry of
$B_\gamma^* B_\gamma$ equals `2`. -/
theorem conjTranspose_gammaIncMatrix_mul_diag (e : X.underlyingGraph.edgeSet) :
    ((gammaIncMatrix X)ᴴ * gammaIncMatrix X) e e = 2 := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.conjTranspose_apply, star_mul_gammaIncMatrix_self]
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with
  | _ u v =>
    have hadj : X.underlyingGraph.Adj u v := (X.underlyingGraph.mem_edgeSet).mp he₀
    have hfilt : (Finset.univ.filter fun w : V ↦ w ∈ (s(u, v) : Sym2 V)) = {u, v} := by
      ext w; simp [Sym2.mem_iff]
    rw [Finset.sum_boole, hfilt, Finset.card_pair hadj.ne]
    norm_num

/-- For distinct underlying edges `e₁ ≠ e₂` of a finite mixed graph `X`, the `(e₁, e₂)`-entry of
$B_\gamma^* B_\gamma$ equals `1` on a digon of `algebraicLineGraph X`, `thirdRootGamma` on a
forward arc `e₁ → e₂`, `star thirdRootGamma` on a reverse arc `e₂ → e₁`, and `0` otherwise. -/
theorem conjTranspose_gammaIncMatrix_mul_offDiag {e₁ e₂ : X.underlyingGraph.edgeSet}
    (hne : e₁ ≠ e₂) :
    ((gammaIncMatrix X)ᴴ * gammaIncMatrix X) e₁ e₂ =
      if (algebraicLineGraph X).digon.Adj e₁ e₂ then 1
      else if (algebraicLineGraph X).arc e₁ e₂ then thirdRootGamma
      else if (algebraicLineGraph X).arc e₂ e₁ then star thirdRootGamma
      else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.conjTranspose_apply]
  have hne_val : (e₁ : Sym2 V) ≠ (e₂ : Sym2 V) := fun heq ↦ hne (Subtype.ext heq)
  by_cases hinter : ∃ w : V, w ∈ (e₁ : Sym2 V) ∧ w ∈ (e₂ : Sym2 V)
  · rcases hinter with ⟨w, hw₁, hw₂⟩
    rw [Finset.sum_eq_single w]
    · rcases role_trichotomy_of_mem e₁.2 hw₁ with hd₁ | ht₁ | hi₁ <;>
        rcases role_trichotomy_of_mem e₂.2 hw₂ with hd₂ | ht₂ | hi₂
      · simp only [(algebraicLineGraph_digon_iff_roles X e₁ e₂).mpr ⟨hne, w, .inl ⟨hd₁, hd₂⟩⟩,
          ↓reduceIte, gammaIncMatrix_of_mem_digon X hd₁.1 hd₁.2,
          gammaIncMatrix_of_mem_digon X hd₂.1 hd₂.2, star_one, one_mul]
      · have ha := (algebraicLineGraph_arc_iff_roles X e₁ e₂).mpr ⟨hne, w, .inr (.inl ⟨hd₁, ht₂⟩)⟩
        simp only [(algebraicLineGraph X).not_digon_of_arc ha, ha, ↓reduceIte,
          gammaIncMatrix_of_mem_digon X hd₁.1 hd₁.2, gammaIncMatrix_of_isArcTermAt X ht₂,
          star_one, one_mul]
      · have ha' :=
          (algebraicLineGraph_arc_iff_roles X e₂ e₁).mpr ⟨hne.symm, w, .inr (.inr ⟨hi₂, hd₁⟩)⟩
        simp only [(algebraicLineGraph X).not_digon_of_arc_symm ha',
          (algebraicLineGraph X).arc_asymm ha', ha', ↓reduceIte,
          gammaIncMatrix_of_mem_digon X hd₁.1 hd₁.2, gammaIncMatrix_of_isArcInitAt X hi₂,
          star_one, one_mul, star_thirdRootGamma]
      · have ha' :=
          (algebraicLineGraph_arc_iff_roles X e₂ e₁).mpr ⟨hne.symm, w, .inr (.inl ⟨hd₂, ht₁⟩)⟩
        simp only [(algebraicLineGraph X).not_digon_of_arc_symm ha',
          (algebraicLineGraph X).arc_asymm ha', ha', ↓reduceIte,
          gammaIncMatrix_of_isArcTermAt X ht₁, gammaIncMatrix_of_mem_digon X hd₂.1 hd₂.2, mul_one]
      · have hd :=
          (algebraicLineGraph_digon_iff_roles X e₁ e₂).mpr ⟨hne, w, .inr (.inr ⟨ht₁, ht₂⟩)⟩
        simp only [hd, ↓reduceIte, gammaIncMatrix_of_isArcTermAt X ht₁,
          gammaIncMatrix_of_isArcTermAt X ht₂, star_mul_thirdRootGamma]
      · have ha := (algebraicLineGraph_arc_iff_roles X e₁ e₂).mpr ⟨hne, w, .inl ⟨ht₁, hi₂⟩⟩
        simp only [(algebraicLineGraph X).not_digon_of_arc ha, ha, ↓reduceIte,
          gammaIncMatrix_of_isArcTermAt X ht₁, gammaIncMatrix_of_isArcInitAt X hi₂,
          star_thirdRootGamma]
        rw [← sq, sq_sq_thirdRootGamma]
      · have ha := (algebraicLineGraph_arc_iff_roles X e₁ e₂).mpr ⟨hne, w, .inr (.inr ⟨hi₁, hd₂⟩)⟩
        simp only [(algebraicLineGraph X).not_digon_of_arc ha, ha, ↓reduceIte,
          gammaIncMatrix_of_isArcInitAt X hi₁, gammaIncMatrix_of_mem_digon X hd₂.1 hd₂.2,
          star_thirdRootGamma_sq, mul_one]
      · have ha' := (algebraicLineGraph_arc_iff_roles X e₂ e₁).mpr ⟨hne.symm, w, .inl ⟨ht₂, hi₁⟩⟩
        simp only [(algebraicLineGraph X).not_digon_of_arc_symm ha',
          (algebraicLineGraph X).arc_asymm ha', ha', ↓reduceIte,
          gammaIncMatrix_of_isArcInitAt X hi₁, gammaIncMatrix_of_isArcTermAt X ht₂,
          star_thirdRootGamma_sq, star_thirdRootGamma]
        rw [← sq]
      · have hd :=
          (algebraicLineGraph_digon_iff_roles X e₁ e₂).mpr ⟨hne, w, .inr (.inl ⟨hi₁, hi₂⟩)⟩
        simp only [hd, ↓reduceIte, gammaIncMatrix_of_isArcInitAt X hi₁,
          gammaIncMatrix_of_isArcInitAt X hi₂, star_thirdRootGamma_sq, thirdRootGamma_mul_sq]
    · intro v _ hvw
      by_cases hv₁ : v ∈ (e₁ : Sym2 V)
      · rw [gammaIncMatrix_of_notMem X (fun hv₂ ↦
          hvw (eq_of_mem_inter_of_ne hne_val ⟨hv₁, hv₂⟩ ⟨hw₁, hw₂⟩)), mul_zero]
      · rw [gammaIncMatrix_of_notMem X hv₁, star_zero, zero_mul]
    · exact fun hmem ↦ (hmem (Finset.mem_univ w)).elim
  · have hnot_adj : ¬ (algebraicLineGraph X).underlyingGraph.Adj e₁ e₂ := by
      rw [underlyingGraph_algebraicLineGraph, SimpleGraph.lineGraph_adj_iff_exists]
      exact fun h ↦ hinter h.2
    have hnd : ¬ (algebraicLineGraph X).digon.Adj e₁ e₂ :=
      fun hd ↦ hnot_adj ((algebraicLineGraph X).adj_underlyingGraph_of_digon hd)
    have hna : ¬ (algebraicLineGraph X).arc e₁ e₂ :=
      fun ha ↦ hnot_adj ((algebraicLineGraph X).adj_underlyingGraph_of_arc ha)
    have hna' : ¬ (algebraicLineGraph X).arc e₂ e₁ :=
      fun ha ↦ hnot_adj ((algebraicLineGraph X).adj_underlyingGraph_of_arc_symm ha)
    simp only [hnd, hna, hna', ↓reduceIte]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv₁ : v ∈ (e₁ : Sym2 V)
    · rw [gammaIncMatrix_of_notMem X (fun hv₂ ↦ hinter ⟨v, hv₁, hv₂⟩), mul_zero]
    · rw [gammaIncMatrix_of_notMem X hv₁, star_zero, zero_mul]

private lemma conjTranspose_gammaIncMatrix_mulVec_pair (x : V → ℂ) {u v : V}
    (he : s(u, v) ∈ X.underlyingGraph.edgeSet) :
    ((gammaIncMatrix X)ᴴ *ᵥ x) ⟨s(u, v), he⟩ =
      star (gammaIncMatrix X u ⟨s(u, v), he⟩) * x u +
        star (gammaIncMatrix X v ⟨s(u, v), he⟩) * x v := by
  have hadj : X.underlyingGraph.Adj u v := (X.underlyingGraph.mem_edgeSet).mp he
  rw [Matrix.mulVec, dotProduct]
  simp_rw [Matrix.conjTranspose_apply]
  rw [← Finset.sum_subset (Finset.subset_univ {u, v}), Finset.sum_pair hadj.ne]
  intro w _ hw
  have hnot : w ∉ (s(u, v) : Sym2 V) := by
    rw [Sym2.mem_iff]; rintro (rfl | rfl) <;> simp at hw
  rw [gammaIncMatrix_of_notMem X hnot, star_zero, zero_mul]

/-- **Kernel characterization of $B_\gamma^*$**: for a finite mixed graph `X`, a complex vertex
vector `x : V → ℂ` satisfies $B_\gamma^* x = 0$ if and only if `x u = - x v` across every digon
`u -- v` and `x u = - thirdRootGamma * x v` across every oriented arc `u → v`. -/
theorem conjTranspose_gammaIncMatrix_mulVec_eq_zero_iff (x : V → ℂ) :
    (gammaIncMatrix X)ᴴ *ᵥ x = 0 ↔
      (∀ ⦃u v : V⦄, X.digon.Adj u v → x u = - x v) ∧
        (∀ ⦃u v : V⦄, X.arc u v → x u = - thirdRootGamma * x v) := by
  refine ⟨fun hx ↦ ⟨?_, ?_⟩, fun ⟨hdig, harc⟩ ↦ ?_⟩
  · intro u v hd
    have he : s(u, v) ∈ X.underlyingGraph.edgeSet :=
      (X.underlyingGraph.mem_edgeSet).mpr (X.adj_underlyingGraph_of_digon hd)
    have h0 : ((gammaIncMatrix X)ᴴ *ᵥ x) ⟨s(u, v), he⟩ = 0 := congrFun hx ⟨s(u, v), he⟩
    rw [conjTranspose_gammaIncMatrix_mulVec_pair X x he,
      gammaIncMatrix_of_digon_mem X hd he, gammaIncMatrix_of_digon_mem_right X hd he,
      star_one, one_mul, one_mul] at h0
    linear_combination h0
  · intro u v ha
    have he : s(u, v) ∈ X.underlyingGraph.edgeSet :=
      (X.underlyingGraph.mem_edgeSet).mpr (X.adj_underlyingGraph_of_arc ha)
    have h0 : ((gammaIncMatrix X)ᴴ *ᵥ x) ⟨s(u, v), he⟩ = 0 := congrFun hx ⟨s(u, v), he⟩
    rw [conjTranspose_gammaIncMatrix_mulVec_pair X x he,
      gammaIncMatrix_of_arc_initial X ha he, gammaIncMatrix_of_arc_terminal X ha he,
      star_thirdRootGamma_sq, star_thirdRootGamma] at h0
    have hfac : thirdRootGamma * (x u + thirdRootGamma * x v) = 0 := by linear_combination h0
    linear_combination (mul_eq_zero.mp hfac).resolve_left thirdRootGamma_ne_zero
  · have harc_zero : ∀ {a b : V} (ha : X.arc a b) (he : s(a, b) ∈ X.underlyingGraph.edgeSet),
        ((gammaIncMatrix X)ᴴ *ᵥ x) ⟨s(a, b), he⟩ = 0 := fun ha he ↦ by
      rw [conjTranspose_gammaIncMatrix_mulVec_pair X x he,
        gammaIncMatrix_of_arc_initial X ha he, gammaIncMatrix_of_arc_terminal X ha he,
        star_thirdRootGamma_sq, star_thirdRootGamma, harc ha]
      ring
    funext ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with
    | _ u v =>
      change ((gammaIncMatrix X)ᴴ *ᵥ x) ⟨s(u, v), he₀⟩ = 0
      rcases (X.underlyingGraph.mem_edgeSet).mp he₀ with hd | ha | ha
      · rw [conjTranspose_gammaIncMatrix_mulVec_pair X x he₀,
          gammaIncMatrix_of_digon_mem X hd he₀, gammaIncMatrix_of_digon_mem_right X hd he₀,
          star_one, one_mul, one_mul, hdig hd, neg_add_cancel]
      · exact harc_zero ha he₀
      · have hsub : (⟨s(u, v), he₀⟩ : X.underlyingGraph.edgeSet) =
            ⟨s(v, u), (X.underlyingGraph.mem_edgeSet).mpr (X.adj_underlyingGraph_of_arc ha)⟩ :=
          Subtype.ext Sym2.eq_swap
        rw [hsub]; exact harc_zero ha _

end GramAndKernel

end Papers.arxiv_2205_12359
