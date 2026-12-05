module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Pakanun Dokyeesun, Sandi
   Klavžar, "Thresholds for the monochromatic clique transversal game", arXiv:2207.03203v1,
   https://arxiv.org/abs/2207.03203, DOI: https://doi.org/10.1016/j.exmath.2022.11.001. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03203.CylinderReductions
public import Papers.arxiv_2207_03203.CylinderTriangular

/-!
# MCT Thresholds for Cylinder Graphs

Formalization of the complete monochromatic clique transversal threshold classification on cylinder
graphs ( and Table ) from Section 4.2 of Csilla Bujtás,
Pakanun Dokyeesun, and Sandi Klavžar, *Thresholds for the monochromatic clique transversal game*
(`arXiv:2207.03203v1`), proved from first principles under standard Lean axioms.

Combining the triangular-cylinder classification on $C_3 \mathbin{\square} P_m$, the prism
classification on $C_n \mathbin{\square} P_2$ for $n \ge 4$, the maximum-degree Bob-start
formula for triangle-free cylinders, the interior-cylinder domination reduction, and the
small-cylinder domination classification, we obtain for every $n \ge 3$
and $m \ge 2$:
- $a_1(C_n \mathbin{\square} P_m) = 2$ when $(n = 3 \land m \le 5)$ or $(n = 4 \land m = 2)$;
- $a_1(C_n \mathbin{\square} P_m) = 3$ when $(n = 3 \land m \ge 6)$,
  $(n = 4 \land 3 \le m \le 5)$, $(n = 5 \land m \le 4)$, $(6 \le n \le 9 \land m \le 3)$, or
  $(n \ge 10 \land m = 2)$;
- $a_1(C_n \mathbin{\square} P_m) = 4$ in all remaining cases;
- $a_1'(C_n \mathbin{\square} P_m) = 2$ when $n = 3 \land m = 2$, $3$ when $n = 3$ or $m = 2$
  (and $(n, m) \ne (3, 2)$), and $4$ when $n \ge 4 \land m \ge 3$.

## Main declarations

- **Complete cylinder-graph MCT threshold classifications**:
  `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_boxProd_pathGraph`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_boxProd_pathGraph`.
- **Concrete representative witnesses across Table **:
  `Papers.arxiv_2207_03203.mctThresholds_cycleGraph_three_boxProd_pathGraph_two`,
  `Papers.arxiv_2207_03203.mctThresholds_cycleGraph_three_boxProd_pathGraph_five`,
  `Papers.arxiv_2207_03203.mctThresholds_cycleGraph_three_boxProd_pathGraph_six`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_four_boxProd_pathGraph_two`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_four_boxProd_pathGraph_two`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_four_boxProd_pathGraph_five`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_four_boxProd_pathGraph_five`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_four_boxProd_pathGraph_six`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_four_boxProd_pathGraph_six`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_five_boxProd_pathGraph_four`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_five_boxProd_pathGraph_four`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_five_boxProd_pathGraph_five`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_five_boxProd_pathGraph_five`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_nine_boxProd_pathGraph_three`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_nine_boxProd_pathGraph_three`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_nine_boxProd_pathGraph_four`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_nine_boxProd_pathGraph_four`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_ten_boxProd_pathGraph_two`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_ten_boxProd_pathGraph_two`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_ten_boxProd_pathGraph_three`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_ten_boxProd_pathGraph_three`.

## Source correspondence

- `main.tex` (Section 4.2, lines 410–468 and 601–612):
  - :
    `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_boxProd_pathGraph`,
    `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_boxProd_pathGraph`.
  - :
    concrete threshold witnesses across all parameter regimes of $C_n \mathbin{\square} P_m$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_03203

open SimpleGraph
open scoped Papers.arxiv_2207_03203

/-! ### 1. Interior-Domination Threshold Synthesis for $n \ge 4$ and $m \ge 3$ -/

section FourLeSynthesis

private lemma not_isIsolated_cycleGraph {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ¬ (cycleGraph n).IsIsolated i := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  intro hiso
  exact hiso (i + 1) (cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left i 1)))

private lemma not_isIsolated_cycleGraph_boxProd_pathGraph {n m : ℕ} (hn : 3 ≤ n)
    (v : Fin n × Fin m) : ¬ (cycleGraph n □ pathGraph m).IsIsolated v := by
  intro hiso
  apply not_isIsolated_cycleGraph hn v.1
  intro u hadj
  exact hiso (u, v.2) (boxProd_adj.mpr (Or.inl ⟨hadj, rfl⟩))

private lemma mctAliceThreshold_cycleGraph_boxProd_pathGraph_le_four {n m : ℕ}
    (hn : 4 ≤ n) (hm : 3 ≤ m) :
    mctAliceThreshold (cycleGraph n □ pathGraph m) 1 ≤ 4 := by
  have hle : mctAliceThreshold (cycleGraph n □ pathGraph m) 1 ≤
      mctBobStartThreshold (cycleGraph n □ pathGraph m) 1 :=
    mctAliceThreshold_le_mctBobStartThreshold
      (not_isIsolated_cycleGraph_boxProd_pathGraph (by omega))
  rw [mctBobStartThreshold_cycleGraph_of_four_le hn (by omega)] at hle
  split_ifs at hle with hm2
  · omega
  · exact hle

private lemma mctAliceThreshold_cycleGraph_boxProd_pathGraph_eq_three_iff_params {n m : ℕ}
    (hn : 4 ≤ n) (hm : 3 ≤ m) :
    mctAliceThreshold (cycleGraph n □ pathGraph m) 1 = 3 ↔
      (n = 4 ∧ 3 ≤ m ∧ m ≤ 5) ∨ (n = 5 ∧ 3 ≤ m ∧ m ≤ 4) ∨ (6 ≤ n ∧ n ≤ 9 ∧ m = 3) := by
  rw [mctAliceThreshold_cycleGraph_boxProd_pathGraph_eq_three_iff hn hm,
    dominationNumber_cycleGraph_boxProd_pathGraph_le_three hn (by omega : 1 ≤ m - 2)]
  omega

private lemma mctAliceThreshold_cycleGraph_boxProd_pathGraph_eq_four_of_cases {n m : ℕ}
    (h : (n = 4 ∧ 6 ≤ m) ∨ (n = 5 ∧ 5 ≤ m) ∨ (6 ≤ n ∧ 4 ≤ m) ∨ (10 ≤ n ∧ m = 3)) :
    mctAliceThreshold (cycleGraph n □ pathGraph m) 1 = 4 := by
  have hn : 4 ≤ n := by omega
  have hm : 3 ≤ m := by omega
  have hgt2 : 2 < mctAliceThreshold (cycleGraph n □ pathGraph m) 1 :=
    two_lt_mctAliceThreshold_cycleGraph_boxProd_pathGraph hn hm
  have hne3 : mctAliceThreshold (cycleGraph n □ pathGraph m) 1 ≠ 3 := by
    rw [ne_eq, mctAliceThreshold_cycleGraph_boxProd_pathGraph_eq_three_iff_params hn hm]
    omega
  have hle4 : mctAliceThreshold (cycleGraph n □ pathGraph m) 1 ≤ 4 :=
    mctAliceThreshold_cycleGraph_boxProd_pathGraph_le_four hn hm
  omega

end FourLeSynthesis

/-! ### 2. Complete MCT Threshold Classification for Cylinder Graphs -/

section MainTheorems

/-- **Alice-start MCT threshold for cylinder graphs**: for all $n \ge 3$ and $m \ge 2$,
$$a_1(C_n \mathbin{\square} P_m) = \begin{cases}
  2, & (n = 3 \land 2 \le m \le 5) \lor (n = 4 \land m = 2), \\
  3, & (n = 3 \land m \ge 6) \lor (n = 4 \land 3 \le m \le 5) \lor (n = 5 \land 2 \le m \le 4) \\
     & \quad \lor (6 \le n \le 9 \land m \in \{2, 3\}) \lor (n \ge 10 \land m = 2), \\
  4, & \text{otherwise}.
\end{cases}$$ -/
theorem mctAliceThreshold_cycleGraph_boxProd_pathGraph {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m) :
    mctAliceThreshold (cycleGraph n □ pathGraph m) 1 =
      if (n = 3 ∧ m ≤ 5) ∨ (n = 4 ∧ m = 2) then 2
      else if (n = 3 ∧ 6 ≤ m) ∨ (n = 4 ∧ 3 ≤ m ∧ m ≤ 5) ∨ (n = 5 ∧ m ≤ 4) ∨
        (6 ≤ n ∧ n ≤ 9 ∧ m ≤ 3) ∨ (10 ≤ n ∧ m = 2) then 3
      else 4 := by
  by_cases hn3 : n = 3
  · subst hn3
    rw [mctAliceThreshold_cycleGraph_three_boxProd_pathGraph hm]
    split_ifs <;> omega
  · have hn4 : 4 ≤ n := by omega
    by_cases hm2 : m = 2
    · subst hm2
      rw [mctAliceThreshold_cycleGraph_boxProd_pathGraph_two hn4]
      split_ifs <;> omega
    · have hm3 : 3 ≤ m := by omega
      split_ifs with hc2 hc3
      · omega
      · exact (mctAliceThreshold_cycleGraph_boxProd_pathGraph_eq_three_iff_params hn4 hm3).mpr
          (by omega)
      · exact mctAliceThreshold_cycleGraph_boxProd_pathGraph_eq_four_of_cases (by omega)

/-- **Bob-start MCT threshold for cylinder graphs**: for all $n \ge 3$ and $m \ge 2$,
$$a_1'(C_n \mathbin{\square} P_m) = \begin{cases}
  2, & n = 3 \land m = 2, \\
  3, & (n = 3 \land m \ge 3) \lor (n \ge 4 \land m = 2), \\
  4, & n \ge 4 \land m \ge 3.
\end{cases}$$ -/
theorem mctBobStartThreshold_cycleGraph_boxProd_pathGraph {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m) :
    mctBobStartThreshold (cycleGraph n □ pathGraph m) 1 =
      if n = 3 ∧ m = 2 then 2 else if n = 3 ∨ m = 2 then 3 else 4 := by
  by_cases hn3 : n = 3
  · subst hn3
    rw [mctBobStartThreshold_cycleGraph_three_boxProd_pathGraph hm]
    split_ifs <;> omega
  · have hn4 : 4 ≤ n := by omega
    rw [mctBobStartThreshold_cycleGraph_of_four_le hn4 hm]
    split_ifs <;> omega

end MainTheorems

/-! ### 3. Concrete Representative Witnesses Across All Cylinder Regimes -/

section Witnesses

/-- On the triangular prism $C_3 \mathbin{\square} P_2$, both Alice-start and Bob-start MCT
thresholds equal $2$: $a_1(C_3 \mathbin{\square} P_2) = 2$ and
$a_1'(C_3 \mathbin{\square} P_2) = 2$. -/
theorem mctThresholds_cycleGraph_three_boxProd_pathGraph_two :
    mctAliceThreshold (cycleGraph 3 □ pathGraph 2) 1 = 2 ∧
      mctBobStartThreshold (cycleGraph 3 □ pathGraph 2) 1 = 2 :=
  ⟨mctAliceThreshold_cycleGraph_boxProd_pathGraph le_rfl le_rfl,
    mctBobStartThreshold_cycleGraph_boxProd_pathGraph le_rfl le_rfl⟩

/-- On $C_3 \mathbin{\square} P_5$, the MCT thresholds are $a_1(C_3 \mathbin{\square} P_5) = 2$
and $a_1'(C_3 \mathbin{\square} P_5) = 3$. -/
theorem mctThresholds_cycleGraph_three_boxProd_pathGraph_five :
    mctAliceThreshold (cycleGraph 3 □ pathGraph 5) 1 = 2 ∧
      mctBobStartThreshold (cycleGraph 3 □ pathGraph 5) 1 = 3 :=
  ⟨mctAliceThreshold_cycleGraph_boxProd_pathGraph le_rfl (by omega),
    mctBobStartThreshold_cycleGraph_boxProd_pathGraph le_rfl (by omega)⟩

/-- On $C_3 \mathbin{\square} P_6$, the Alice-start threshold jumps to $3$ while the Bob-start
threshold stays $3$: $a_1(C_3 \mathbin{\square} P_6) = 3$ and
$a_1'(C_3 \mathbin{\square} P_6) = 3$. -/
theorem mctThresholds_cycleGraph_three_boxProd_pathGraph_six :
    mctAliceThreshold (cycleGraph 3 □ pathGraph 6) 1 = 3 ∧
      mctBobStartThreshold (cycleGraph 3 □ pathGraph 6) 1 = 3 :=
  ⟨mctAliceThreshold_cycleGraph_boxProd_pathGraph le_rfl (by omega),
    mctBobStartThreshold_cycleGraph_boxProd_pathGraph le_rfl (by omega)⟩

/-- Concrete witness for `(4, 2)`: `a₁(C₄ □ P₂) = 2`. -/
theorem mctAliceThreshold_cycleGraph_four_boxProd_pathGraph_two :
    mctAliceThreshold (cycleGraph 4 □ pathGraph 2) 1 = 2 :=
  mctAliceThreshold_cycleGraph_boxProd_pathGraph (by omega) le_rfl

/-- Concrete witness for `(4, 2)`: `a₁'(C₄ □ P₂) = 3`. -/
theorem mctBobStartThreshold_cycleGraph_four_boxProd_pathGraph_two :
    mctBobStartThreshold (cycleGraph 4 □ pathGraph 2) 1 = 3 :=
  mctBobStartThreshold_cycleGraph_boxProd_pathGraph (by omega) le_rfl

/-- Concrete witness for `(4, 5)`: `a₁(C₄ □ P₅) = 3`. -/
theorem mctAliceThreshold_cycleGraph_four_boxProd_pathGraph_five :
    mctAliceThreshold (cycleGraph 4 □ pathGraph 5) 1 = 3 :=
  mctAliceThreshold_cycleGraph_boxProd_pathGraph (by omega) (by omega)

/-- Concrete witness for `(4, 5)`: `a₁'(C₄ □ P₅) = 4`. -/
theorem mctBobStartThreshold_cycleGraph_four_boxProd_pathGraph_five :
    mctBobStartThreshold (cycleGraph 4 □ pathGraph 5) 1 = 4 :=
  mctBobStartThreshold_cycleGraph_boxProd_pathGraph (by omega) (by omega)

/-- Concrete witness for `(4, 6)`: `a₁(C₄ □ P₆) = 4`. -/
theorem mctAliceThreshold_cycleGraph_four_boxProd_pathGraph_six :
    mctAliceThreshold (cycleGraph 4 □ pathGraph 6) 1 = 4 :=
  mctAliceThreshold_cycleGraph_boxProd_pathGraph (by omega) (by omega)

/-- Concrete witness for `(4, 6)`: `a₁'(C₄ □ P₆) = 4`. -/
theorem mctBobStartThreshold_cycleGraph_four_boxProd_pathGraph_six :
    mctBobStartThreshold (cycleGraph 4 □ pathGraph 6) 1 = 4 :=
  mctBobStartThreshold_cycleGraph_boxProd_pathGraph (by omega) (by omega)

/-- Concrete witness for `(5, 4)`: `a₁(C₅ □ P₄) = 3`. -/
theorem mctAliceThreshold_cycleGraph_five_boxProd_pathGraph_four :
    mctAliceThreshold (cycleGraph 5 □ pathGraph 4) 1 = 3 :=
  mctAliceThreshold_cycleGraph_boxProd_pathGraph (by omega) (by omega)

/-- Concrete witness for `(5, 4)`: `a₁'(C₅ □ P₄) = 4`. -/
theorem mctBobStartThreshold_cycleGraph_five_boxProd_pathGraph_four :
    mctBobStartThreshold (cycleGraph 5 □ pathGraph 4) 1 = 4 :=
  mctBobStartThreshold_cycleGraph_boxProd_pathGraph (by omega) (by omega)

/-- Concrete witness for `(5, 5)`: `a₁(C₅ □ P₅) = 4`. -/
theorem mctAliceThreshold_cycleGraph_five_boxProd_pathGraph_five :
    mctAliceThreshold (cycleGraph 5 □ pathGraph 5) 1 = 4 :=
  mctAliceThreshold_cycleGraph_boxProd_pathGraph (by omega) (by omega)

/-- Concrete witness for `(5, 5)`: `a₁'(C₅ □ P₅) = 4`. -/
theorem mctBobStartThreshold_cycleGraph_five_boxProd_pathGraph_five :
    mctBobStartThreshold (cycleGraph 5 □ pathGraph 5) 1 = 4 :=
  mctBobStartThreshold_cycleGraph_boxProd_pathGraph (by omega) (by omega)

/-- Concrete witness for `(9, 3)`: `a₁(C₉ □ P₃) = 3`. -/
theorem mctAliceThreshold_cycleGraph_nine_boxProd_pathGraph_three :
    mctAliceThreshold (cycleGraph 9 □ pathGraph 3) 1 = 3 :=
  mctAliceThreshold_cycleGraph_boxProd_pathGraph (by omega) (by omega)

/-- Concrete witness for `(9, 3)`: `a₁'(C₉ □ P₃) = 4`. -/
theorem mctBobStartThreshold_cycleGraph_nine_boxProd_pathGraph_three :
    mctBobStartThreshold (cycleGraph 9 □ pathGraph 3) 1 = 4 :=
  mctBobStartThreshold_cycleGraph_boxProd_pathGraph (by omega) (by omega)

/-- Concrete witness for `(9, 4)`: `a₁(C₉ □ P₄) = 4`. -/
theorem mctAliceThreshold_cycleGraph_nine_boxProd_pathGraph_four :
    mctAliceThreshold (cycleGraph 9 □ pathGraph 4) 1 = 4 :=
  mctAliceThreshold_cycleGraph_boxProd_pathGraph (by omega) (by omega)

/-- Concrete witness for `(9, 4)`: `a₁'(C₉ □ P₄) = 4`. -/
theorem mctBobStartThreshold_cycleGraph_nine_boxProd_pathGraph_four :
    mctBobStartThreshold (cycleGraph 9 □ pathGraph 4) 1 = 4 :=
  mctBobStartThreshold_cycleGraph_boxProd_pathGraph (by omega) (by omega)

/-- Concrete witness for `(10, 2)`: `a₁(C₁₀ □ P₂) = 3`. -/
theorem mctAliceThreshold_cycleGraph_ten_boxProd_pathGraph_two :
    mctAliceThreshold (cycleGraph 10 □ pathGraph 2) 1 = 3 :=
  mctAliceThreshold_cycleGraph_boxProd_pathGraph (by omega) le_rfl

/-- Concrete witness for `(10, 2)`: `a₁'(C₁₀ □ P₂) = 3`. -/
theorem mctBobStartThreshold_cycleGraph_ten_boxProd_pathGraph_two :
    mctBobStartThreshold (cycleGraph 10 □ pathGraph 2) 1 = 3 :=
  mctBobStartThreshold_cycleGraph_boxProd_pathGraph (by omega) le_rfl

/-- Concrete witness for `(10, 3)`: `a₁(C₁₀ □ P₃) = 4`. -/
theorem mctAliceThreshold_cycleGraph_ten_boxProd_pathGraph_three :
    mctAliceThreshold (cycleGraph 10 □ pathGraph 3) 1 = 4 :=
  mctAliceThreshold_cycleGraph_boxProd_pathGraph (by omega) (by omega)

/-- Concrete witness for `(10, 3)`: `a₁'(C₁₀ □ P₃) = 4`. -/
theorem mctBobStartThreshold_cycleGraph_ten_boxProd_pathGraph_three :
    mctBobStartThreshold (cycleGraph 10 □ pathGraph 3) 1 = 4 :=
  mctBobStartThreshold_cycleGraph_boxProd_pathGraph (by omega) (by omega)

end Witnesses

end Papers.arxiv_2207_03203
