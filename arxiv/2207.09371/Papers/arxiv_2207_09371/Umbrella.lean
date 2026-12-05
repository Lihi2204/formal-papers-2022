module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Podolskii, Nikolay V. Proskurin,
   "Polynomial Threshold Functions for Decision Lists", arXiv:2207.09371,
   https://arxiv.org/abs/2207.09371, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2022.52. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09371.Defs
public import Papers.arxiv_2207_09371.ChebyshevBounds
public import Papers.arxiv_2207_09371.ChebyshevApprox
public import Papers.arxiv_2207_09371.BooleanCube
public import Papers.arxiv_2207_09371.OptimalPTF
public import Papers.arxiv_2207_09371.HammingBall
public import Papers.arxiv_2207_09371.OnlineLearning
import Mathlib.Tactic.NormNum

/-!
# Polynomial Threshold Functions for Decision Lists (`arXiv:2207.09371`)

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Vladimir Podolskii and Nikolay V. Proskurin,
*Polynomial Threshold Functions for Decision Lists* (`arXiv:2207.09371`,
DOI `10.4230/LIPIcs.ISAAC.2022.52`).

## Modules

* `Papers.arxiv_2207_09371.Defs`: Polynomial $\ell_1$-weights (`polyWeight`, `mvPolyWeight`),
  Hamming balls (`hammingBall`), integer PTFs (`ComputesOn`, `IsIntPTFOn`), $\varepsilon$-
  approximations (`EpsApproxOn`, `HasEpsApproxOn`), literals, decision lists (`DecisionList`),
  modified decision lists (`ModifiedDecisionList`), deduplication, and `oddMaxBit`.
* `Papers.arxiv_2207_09371.ChebyshevBounds`: Chebyshev closed form `\eqref{chebyshev}`, Claims
  , , and , and
  binomial / denominator-clearing lemmas.
* `Papers.arxiv_2207_09371.ChebyshevApprox`: Unconditional proof of Theorem
  (Sherstov-style univariate approximator with degree, $\ell_1$-weight, and denominator bounds).
* `Papers.arxiv_2207_09371.BooleanCube`: Shared modified-decision-list approximation core,
  counterexamples to literal $p(0^n) = 0$ on negated-literal lists, Theorem ,
  and shared-constant / standard Corollary .
* `Papers.arxiv_2207_09371.OptimalPTF`: Appendix A block decomposition proving Theorem
  , Klivans–Servedio Theorem 7, degree-1 fallback, Corollary ,
  and the $O(n^{1/3})$-degree / $2^{O(n^{1/3} \log n)}$-weight corollary.
* `Papers.arxiv_2207_09371.HammingBall`: Hamming-ball approximation theorem (Section 4.1),
  Corollary , Hamming-ball $\mathrm{ODD\text{-}MAX\text{-}BIT}_n$ weight lower
  bound (Theorem , Section 4.2), and Beigel's lower bound (Theorem ).
* `Papers.arxiv_2207_09371.OnlineLearning`: Generic Balanced Winnow (`balancedWinnow`),
  Expanded-Winnow (`expandedWinnow`, Theorem ), and the online learning
  corollaries for decision lists on $\{0, 1\}^n$ and on Hamming balls $\{0, 1\}^n_{\le k}$.

## Main results

* `Papers.arxiv_2207_09371.exists_univariate_approximator`
* `Papers.arxiv_2207_09371.approximate_modifiedDecisionList`
* `Papers.arxiv_2207_09371.ptf_modifiedDecisionList`
* `Papers.arxiv_2207_09371.optimal_decisionList_ptf`
* `Papers.arxiv_2207_09371.optimal_deg_decisionList_ptf`
* `Papers.arxiv_2207_09371.cube_root_decisionList_ptf`
* `Papers.arxiv_2207_09371.approximate_modifiedDecisionList_hammingBall`
* `Papers.arxiv_2207_09371.ptf_decisionList_hammingBall`
* `Papers.arxiv_2207_09371.oddMaxBit_hammingBall_weight_lower_bound`
* `Papers.arxiv_2207_09371.beigel_oddMaxBit_weight_lower_bound`
* `Papers.arxiv_2207_09371.expandedWinnow_mistakeBound`
* `Papers.arxiv_2207_09371.learn_decisionLists_booleanCube`
* `Papers.arxiv_2207_09371.learn_decisionLists_hammingBall`

## References

* V. Podolskii and N. V. Proskurin, *Polynomial Threshold Functions for Decision Lists*,
  33rd International Symposium on Algorithms and Computation (ISAAC 2022), LIPIcs 248, 52:1–52:16,
  DOI `10.4230/LIPIcs.ISAAC.2022.52`, `arXiv:2207.09371`.
-/

public section

namespace Papers.arxiv_2207_09371

open Cslib Cslib.BitString

/-! ### Joint Non-Vacuity Witnesses -/

/-- Non-degenerate joint witness for `oddMaxBit_hammingBall_weight_lower_bound` and
`beigel_oddMaxBit_weight_lower_bound`: on `n = 8`, `k = 7`, `d = 1` (with `6 d^2 + 1 = 7 ≤ k`),
there exists an integer degree-1 polynomial computing `oddMaxBit 8` on the full cube (and hence on
`hammingBall 8 7`). -/
theorem oddMaxBit_nondegenerate_ptf_witness :
    ∃ p : MvPolynomial (Fin 8) ℤ,
      p.totalDegree ≤ 1 ∧
      ComputesOn Set.univ p (oddMaxBit 8) ∧
      ComputesOn (hammingBall 8 7) p (oddMaxBit 8) := by
  have hptf := decisionList_degree_one_ptf (oddMaxBitDecisionList 8)
  obtain ⟨p, hdeg, -, hcomp⟩ := isIntPTFOn_iff.mp hptf
  have hcomp_omb : ComputesOn Set.univ p (oddMaxBit 8) := by
    rw [computesOn_iff]
    intro x hx
    rw [← oddMaxBitDecisionList_eval 8 x]
    exact (computesOn_iff.mp hcomp) x hx
  refine ⟨p, hdeg, hcomp_omb, ?_⟩
  rw [computesOn_iff]
  exact fun x _ => (computesOn_iff.mp hcomp_omb) x (Set.mem_univ x)

/-- Non-degenerate joint witness for `optimal_decisionList_ptf`,
`klivans_servedio_decisionList_ptf`, and `cube_root_decisionList_ptf`: `oddMaxBitDecisionList 3`
has length `3` and is non-constant on `{0, 1}^3`. -/
theorem decisionList_nondegenerate_witness :
    ∃ (L : DecisionList 3) (x₀ x₁ : BitString 3),
      L.length = 3 ∧ L.eval x₀ ≠ L.eval x₁ := by
  refine ⟨oddMaxBitDecisionList 3, fun _ => false, fun _ => true,
    oddMaxBitDecisionList_length 3, ?_⟩
  rw [oddMaxBitDecisionList_eval, oddMaxBitDecisionList_eval, oddMaxBit_all_false]
  have h1 : signVal (oddMaxBit 3 (fun _ => true)) = -1 := by
    have h := signVal_oddMaxBit_eq_of_rightmost (n := 3) (x := fun _ => true) (j := ⟨2, by omega⟩)
      rfl (fun i _ => Nat.le_of_lt_succ i.isLt)
    norm_num at h
    exact h
  intro heq
  rw [← heq, signVal_false] at h1
  norm_num at h1

end Papers.arxiv_2207_09371
