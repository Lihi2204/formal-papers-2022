module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Panja, Sachchidanand Prasad, "The
   image of polynomials and Waring type problems on upper triangular matrix algebras",
   arXiv:2206.08827, https://arxiv.org/abs/2206.08827, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.04.027. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08827.ZariskiDensity
public import Papers.arxiv_2206_08827.WaringDefs
import Papers.arxiv_2206_08827.MainImage
import Papers.arxiv_2206_08827.Waring

/-!
# Main Summary Theorem on Upper Triangular Polynomial Images

Assembly of the five-part classification theorem `\label{thm:mainThm}` (`sec_waring.tex`,
lines 714–723) for `Papers/arxiv-2206.08827` (*The image of polynomials and Waring type problems on
upper triangular matrix algebras*, Saikat Panja and Sachchidanand Prasad, `arXiv:2206.08827`),
proved under standard Lean axioms and scoped strictly inside `namespace Papers.arxiv_2206_08827`.

## Main declarations

- `Papers.arxiv_2206_08827.main_theorem_upperTriangular_polyImage`: complete five-part summary
  theorem (`\label{thm:mainThm}`, `sec_waring.tex`, lines 714–723).

## Source correspondence

- `sec_waring.tex` (`\label{thm:mainThm}`, lines 714–723):
  `main_theorem_upperTriangular_polyImage`.
-/

public section

namespace Papers.arxiv_2206_08827

/-- **Main summary theorem (`sec_waring.tex`, lines 714–723):**
over an algebraically closed field `K`, for any zero-constant-term noncommutative polynomial
`p : FreeAlgebra K (Fin n)` of order `t` and any matrix size `m : ℕ`:
1. If `t = 0`, then `p(T_m(K))` is Zariski dense in `T_m(K)`.
2. If `t = 1`, then `p(T_m(K)) = T_m(K)^{(0)}`.
3. If `1 < t` and `t + 1 < m`, then `p(T_m(K)) ⊆ T_m(K)^{(t - 1)}` (which can be strict, as
   witnessed by `polyImage_commutatorSqPoly_five_ssubset` at `m = 5, t = 2`), and for `d = min t
   (m - t)` every element of `T_m(K)^{(t - 1)}` is a sum of `d` elements of `p(T_m(K))`.
4. If `2 ≤ m` and `t = m - 1`, then `p(T_m(K)) = T_m(K)^{(m - 2)}`.
5. If `m ≤ t`, then `p(T_m(K)) = {0}`. -/
theorem main_theorem_upperTriangular_polyImage {K : Type*} [Field K] [IsAlgClosed K]
    {n m t : ℕ} {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p)
    (hord : HasPolyOrder K p t) :
    (t = 0 → @Dense (UpperTriangularAlg K m)
      (Module.zariskiTopology K (UpperTriangularAlg K m)) (polyImage m p)) ∧
    (t = 1 → polyImage m p =
      (Matrix.upperTriangularFilter K m 0 : Set (UpperTriangularAlg K m))) ∧
    (1 < t → t + 1 < m →
      polyImage m p ⊆ (Matrix.upperTriangularFilter K m (t - 1) : Set (UpperTriangularAlg K m)) ∧
      ∃ d : ℕ, 1 ≤ d ∧ kFoldSum (polyImage m p) d =
        (Matrix.upperTriangularFilter K m (t - 1) : Set (UpperTriangularAlg K m))) ∧
    (2 ≤ m → t = m - 1 → polyImage m p =
      (Matrix.upperTriangularFilter K m (m - 2) : Set (UpperTriangularAlg K m))) ∧
    (m ≤ t → polyImage m p = {0}) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    exact dense_polyImage_of_hasPolyOrder_zero hp hord
  · rintro rfl
    exact polyImage_eq_upperTriangularFilter_of_hasPolyOrder_one hp hord
  · intro ht htm
    refine ⟨polyImage_subset_upperTriangularFilter_of_hasPolyOrder hp (by omega) hord,
      min t (m - t), by omega,
      kFoldSum_polyImage_eq_upperTriangularFilter hp (by omega) hord⟩
  · intro hm htm
    rw [htm] at hord
    exact polyImage_eq_upperTriangularFilter_of_hasPolyOrder_sub_one hm hp hord
  · exact polyImage_eq_singleton_zero_of_le_order hp hord

end Papers.arxiv_2206_08827
