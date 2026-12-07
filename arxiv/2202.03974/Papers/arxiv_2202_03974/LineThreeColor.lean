module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqi Zhou, Onur Günlü, Rafael G. L.
   D'Oliveira, Muriel Médard, Parastoo Sadeghi, Rafael F. Schaefer, "Rainbow Differential
   Privacy", arXiv:2202.03974 (v2), https://arxiv.org/abs/2202.03974. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03974.LineThreeColorCases
public import Papers.arxiv_2202_03974.Defs

/-!
# Three-Colored Optimal Rainbow DP on Line Graphs

This module formalizes Section 4 optimality theorems of *Rainbow Differential Privacy*
(`arXiv:2202.03974v2`) over `SimpleGraph.pathGraph n`: feasibility and optimality of
`lineThreeColorMech`, explicit closed-form uniqueness for `blue`, `red`, and `green`, degenerate
cases ($\varepsilon = 0$ and $B_0 = 0$), and relabeling transfer to arbitrary 3-element spaces.

## Main declarations

- `Papers.arxiv_2202_03974.lineThreeColorMech`,
  `Papers.arxiv_2202_03974.isDiscreteMarkovKernel_lineThreeColorMech`,
  `Papers.arxiv_2202_03974.isPureDP_lineThreeColorMech`,
  `Papers.arxiv_2202_03974.hasLineBoundary_lineThreeColorMech`: closed-form line mechanism.
- `Papers.arxiv_2202_03974.le_bStar_of_dp`, `Papers.arxiv_2202_03974.eq_bStar_prefix_of_eq`,
  `Papers.arxiv_2202_03974.le_rStar_of_dp`,
  `Papers.arxiv_2202_03974.isGreatestMechanism_lineThreeColorMech`,
  `Papers.arxiv_2202_03974.isOptimalMechanism_lineThreeColorMech`: bounds and optimality.
- `Papers.arxiv_2202_03974.optimal_line_blue`,
  `Papers.arxiv_2202_03974.optimal_line_blue_cases`,
  `Papers.arxiv_2202_03974.optimal_line_red`, `Papers.arxiv_2202_03974.optimal_line_red_cases`,
  `Papers.arxiv_2202_03974.optimal_line_green`,
  `Papers.arxiv_2202_03974.optimal_line_green_cases`: Theorems 4–5 and Corollary 1.
- `Papers.arxiv_2202_03974.eq_const_of_isPureDP_zero`,
  `Papers.arxiv_2202_03974.isGreatestMechanism_const_zero_eps`,
  `Papers.arxiv_2202_03974.isOptimalMechanism_const_zero_eps`,
  `Papers.arxiv_2202_03974.optimal_line_zero_eps`, `Papers.arxiv_2202_03974.blue_eq_zero_of_dp`,
  `Papers.arxiv_2202_03974.lineZeroBlueMech`,
  `Papers.arxiv_2202_03974.isGreatestMechanism_lineZeroBlueMech`,
  `Papers.arxiv_2202_03974.optimal_line_zeroBlue_posRed`,
  `Papers.arxiv_2202_03974.optimal_line_zeroBlue_zeroRed`: $\varepsilon = 0$ and $B_0 = 0$ cases.
- `Papers.arxiv_2202_03974.color3Equiv`, `Papers.arxiv_2202_03974.lineThreeColorMechOn`,
  `Papers.arxiv_2202_03974.isGreatestMechanism_lineThreeColorMechOn`,
  `Papers.arxiv_2202_03974.isOptimalMechanism_lineThreeColorMechOn`,
  `Papers.arxiv_2202_03974.optimal_line_threeColor_transfer`: general 3-color transfer.

## Source correspondence

From `ISIT2022Paper_v9_forArxivAdapted.tex` (`arXiv:2202.03974v2`),
Section 4: , , .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_03974

open InformationTheory ProbabilityTheory

section LineMechanismAndFeasibility

/-- Closed-form optimal $\varepsilon$-DP mechanism on the $(n, \mathrm{rainbowBRG})$-line with
boundary probabilities `(B₀, R₀, 1 - B₀ - R₀)` at vertex `0`. -/
noncomputable def lineThreeColorMech (n : ℕ) (ε B₀ R₀ : ℝ) (i : Fin n) : Color3 → ℝ
  | .blue => bStar ε B₀ i.1
  | .red => rStar ε B₀ R₀ i.1
  | .green => gStar ε B₀ R₀ i.1

@[simp] lemma lineThreeColorMech_blue (n : ℕ) (ε B₀ R₀ : ℝ) (i : Fin n) :
    lineThreeColorMech n ε B₀ R₀ i .blue = bStar ε B₀ i.1 := by rfl

@[simp] lemma lineThreeColorMech_red (n : ℕ) (ε B₀ R₀ : ℝ) (i : Fin n) :
    lineThreeColorMech n ε B₀ R₀ i .red = rStar ε B₀ R₀ i.1 := by rfl

@[simp] lemma lineThreeColorMech_green (n : ℕ) (ε B₀ R₀ : ℝ) (i : Fin n) :
    lineThreeColorMech n ε B₀ R₀ i .green = gStar ε B₀ R₀ i.1 := by rfl

private lemma step_dp_of_adj {f : ℕ → ℝ} {ε : ℝ}
    (h : ∀ i, f i ≤ Real.exp ε * f (i + 1) ∧ f (i + 1) ≤ Real.exp ε * f i)
    {u v : ℕ} (hadj : u + 1 = v ∨ v + 1 = u) : f u ≤ Real.exp ε * f v := by
  rcases hadj with rfl | rfl <;> [exact (h u).1; exact (h v).2]

private lemma color3_sum_eq_one {n : ℕ} {M : Fin n → Color3 → ℝ} (hMk : IsDiscreteMarkovKernel M)
    (i : Fin n) : M i .blue + M i .red + M i .green = 1 := by
  rw [← sum_color3]; exact (hMk i).sum_eq_one

private lemma pathGraph_adj_succ (n k : ℕ) (hk : k + 1 < n) :
    (SimpleGraph.pathGraph n).Adj ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ :=
  (SimpleGraph.pathGraph_adj).mpr (Or.inl rfl)

private lemma pathGraph_adj_succ_symm (n k : ℕ) (hk : k + 1 < n) :
    (SimpleGraph.pathGraph n).Adj ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ :=
  (SimpleGraph.pathGraph_adj).mpr (Or.inr rfl)

private lemma exp_neg_mul_le_of_le_exp_mul {a b ε : ℝ} (h : a ≤ Real.exp ε * b) :
    Real.exp (-ε) * a ≤ b := by
  have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (-ε)).le
  rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hm

private lemma le_exp_neg_mul_of_exp_mul_le {a b ε : ℝ} (h : Real.exp ε * a ≤ b) :
    a ≤ Real.exp (-ε) * b := by
  have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (-ε)).le
  rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hm

private lemma prefVec_rainbowBRG_0 {n : ℕ} (M : Fin n → Color3 → ℝ) (i : Fin n) :
    prefVec (linePref n rainbowBRG) M i ⟨0, by simp⟩ = M i .blue := by
  rw [prefVec_apply, linePref_apply, rainbowBRG_zero]

private lemma prefVec_rainbowBRG_1 {n : ℕ} (M : Fin n → Color3 → ℝ) (i : Fin n) :
    prefVec (linePref n rainbowBRG) M i ⟨1, by simp⟩ = M i .red := by
  rw [prefVec_apply, linePref_apply, rainbowBRG_one]

private lemma prefVec_rainbowBRG_2 {n : ℕ} (M : Fin n → Color3 → ℝ) (i : Fin n) :
    prefVec (linePref n rainbowBRG) M i ⟨2, by simp⟩ = M i .green := by
  rw [prefVec_apply, linePref_apply, rainbowBRG_two]

/-- The closed-form mechanism `lineThreeColorMech n ε B₀ R₀` is a discrete Markov kernel. -/
theorem isDiscreteMarkovKernel_lineThreeColorMech (n : ℕ) {ε B₀ R₀ : ℝ}
    (hε : 0 < ε) (hB : 0 < B₀) (hR : 0 ≤ R₀) (hBR : B₀ + R₀ ≤ 1) :
    IsDiscreteMarkovKernel (lineThreeColorMech n ε B₀ R₀) := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun i c ↦ ?_, fun i ↦ ?_⟩
  · cases c
    · exact bStar_nonneg hε hB i.1
    · exact rStar_nonneg hε hB hR i.1
    · exact gStar_nonneg hε hB hR hBR i.1
  · rw [sum_color3]; exact bStar_sum_add_rStar_add_gStar hε hB hR i.1

/-- The closed-form mechanism `lineThreeColorMech n ε B₀ R₀` is $\varepsilon$-pure differentially
private on `SimpleGraph.pathGraph n`. -/
theorem isPureDP_lineThreeColorMech (n : ℕ) {ε B₀ R₀ : ℝ}
    (hε : 0 < ε) (hB : 0 < B₀) (hR : 0 ≤ R₀) (hBR : B₀ + R₀ ≤ 1) :
    IsPureDP (SimpleGraph.pathGraph n).Adj (lineThreeColorMech n ε B₀ R₀) ε := by
  rw [isPureDP_iff_singleton]; intro u v hadj c; rw [SimpleGraph.pathGraph_adj] at hadj
  cases c
  · exact step_dp_of_adj (bStar_dp hε hB (by linarith)) hadj
  · exact step_dp_of_adj (rStar_dp hε hB hR hBR) hadj
  · exact step_dp_of_adj (gStar_dp hε hB hR hBR) hadj

/-- Boundary agreement at vertex `0` for `lineThreeColorMech`. -/
lemma hasLineBoundary_lineThreeColorMech (n : ℕ) [NeZero n] {ε B₀ R₀ G₀ : ℝ}
    (hsum : B₀ + R₀ + G₀ = 1) :
    HasLineBoundary n (lineThreeColorMech n ε B₀ R₀) (boundaryDist3 B₀ R₀ G₀) := by
  rw [hasLineBoundary_iff]; ext c; cases c <;> simp; linarith

private lemma seq_le_bStar_of_dp {n : ℕ} [NeZero n] {ε B₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀)
    {u : Fin n → ℝ} (hu0 : u 0 = B₀)
    (hu_ub : ∀ (k : ℕ) (hk : k + 1 < n),
      u ⟨k + 1, hk⟩ ≤ Real.exp ε * u ⟨k, Nat.lt_of_succ_lt hk⟩)
    (hu_comp : ∀ (k : ℕ) (hk : k + 1 < n),
      1 - u ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ Real.exp ε * (1 - u ⟨k + 1, hk⟩)) :
    ∀ i : Fin n, u i ≤ bStar ε B₀ i.1 := by
  have hind : ∀ (k : ℕ) (hk : k < n), u ⟨k, hk⟩ ≤ bStar ε B₀ k := by
    intro k; induction k with
    | zero => intro hk; rw [show (⟨0, hk⟩ : Fin n) = 0 from rfl, hu0, bStar_zero]
    | succ k ih =>
      intro hk
      have h1 : u ⟨k + 1, hk⟩ ≤ Real.exp ε * bStar ε B₀ k := (hu_ub k hk).trans
        (mul_le_mul_of_nonneg_left (ih (Nat.lt_of_succ_lt hk)) (Real.exp_pos ε).le)
      have h2 : u ⟨k + 1, hk⟩ ≤ 1 - Real.exp (-ε) * (1 - bStar ε B₀ k) := by
        have hc := exp_neg_mul_le_of_le_exp_mul (hu_comp k hk)
        have hexp : 0 ≤ Real.exp (-ε) := (Real.exp_pos (-ε)).le
        nlinarith [ih (Nat.lt_of_succ_lt hk)]
      rw [bStar_succ_eq_min hε hB k]; exact le_min h1 h2
  exact fun i ↦ hind i.1 i.2

private lemma seq_eq_bStar_prefix_of_eq {n : ℕ} [NeZero n] {ε B₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀)
    {u : Fin n → ℝ} (hu0 : u 0 = B₀)
    (hu_ub : ∀ (k : ℕ) (hk : k + 1 < n),
      u ⟨k + 1, hk⟩ ≤ Real.exp ε * u ⟨k, Nat.lt_of_succ_lt hk⟩)
    (hu_comp : ∀ (k : ℕ) (hk : k + 1 < n),
      1 - u ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ Real.exp ε * (1 - u ⟨k + 1, hk⟩)) :
    ∀ (k : ℕ) (hk : k < n), u ⟨k, hk⟩ = bStar ε B₀ k →
      ∀ (j : ℕ) (hj : j ≤ k), u ⟨j, lt_of_le_of_lt hj hk⟩ = bStar ε B₀ j := by
  have hle := seq_le_bStar_of_dp hε hB hu0 hu_ub hu_comp
  intro k; induction k with
  | zero => intro hk heq j hj; have hj0 := Nat.le_zero.mp hj; subst hj0; exact heq
  | succ k ih =>
    intro hk heq j hj; rcases Nat.eq_or_lt_of_le hj with rfl | hjlt
    · exact heq
    · have hk' := Nat.lt_of_succ_lt hk
      have huk_ge : bStar ε B₀ k ≤ u ⟨k, hk'⟩ := by
        by_cases hτ : k + 1 ≤ tauB ε B₀
        · have h1 := hu_ub k hk; rw [heq, bStar_succ_of_le hτ] at h1
          exact (mul_le_mul_iff_right₀ (Real.exp_pos ε)).mp h1
        · have hc := exp_neg_mul_le_of_le_exp_mul (hu_comp k hk)
          rw [heq, bStar_succ_of_ge (by omega)] at hc
          have hexp : 0 < Real.exp (-ε) := Real.exp_pos (-ε); nlinarith
      exact ih hk' (le_antisymm (hle ⟨k, hk'⟩) huk_ge) j (Nat.lt_succ_iff.mp hjlt)

private lemma blue_dp_constraints {n : ℕ} {ε : ℝ} {M : Fin n → Color3 → ℝ}
    (hMk : IsDiscreteMarkovKernel M) (hDp : IsPureDP (SimpleGraph.pathGraph n).Adj M ε)
    (k : ℕ) (hk : k + 1 < n) :
    M ⟨k + 1, hk⟩ .blue ≤ Real.exp ε * M ⟨k, Nat.lt_of_succ_lt hk⟩ .blue ∧
      1 - M ⟨k, Nat.lt_of_succ_lt hk⟩ .blue ≤ Real.exp ε * (1 - M ⟨k + 1, hk⟩ .blue) := by
  have hk' := Nat.lt_of_succ_lt hk; rw [isPureDP_iff_singleton] at hDp
  refine ⟨hDp (pathGraph_adj_succ_symm n k hk) .blue, ?_⟩
  have hsumk := color3_sum_eq_one hMk ⟨k, hk'⟩; have hsumk1 := color3_sum_eq_one hMk ⟨k + 1, hk⟩
  have hr := hDp (pathGraph_adj_succ n k hk) .red; have hg := hDp (pathGraph_adj_succ n k hk) .green
  have hrg : M ⟨k, hk'⟩ .red + M ⟨k, hk'⟩ .green ≤
      Real.exp ε * (M ⟨k + 1, hk⟩ .red + M ⟨k + 1, hk⟩ .green) := by rw [mul_add]; linarith
  have hs1 : M ⟨k, hk'⟩ .red + M ⟨k, hk'⟩ .green = 1 - M ⟨k, hk'⟩ .blue := by linarith
  have hs2 : M ⟨k + 1, hk⟩ .red + M ⟨k + 1, hk⟩ .green = 1 - M ⟨k + 1, hk⟩ .blue := by linarith
  rwa [hs1, hs2] at hrg

/-- Upper bound for `blue`: every feasible $\varepsilon$-DP mechanism with
$M_0(\mathrm{blue}) = B_0$ satisfies $M_i(\mathrm{blue}) \le B^*_i$ for all $i$. -/
theorem le_bStar_of_dp (n : ℕ) [NeZero n] {ε B₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀)
    {M : Fin n → Color3 → ℝ} (hMk : IsDiscreteMarkovKernel M)
    (hDp : IsPureDP (SimpleGraph.pathGraph n).Adj M ε) (hb0 : M 0 .blue = B₀) (i : Fin n) :
    M i .blue ≤ bStar ε B₀ i.1 :=
  seq_le_bStar_of_dp (u := fun x ↦ M x .blue) hε hB hb0
    (fun k hk ↦ (blue_dp_constraints hMk hDp k hk).1)
    (fun k hk ↦ (blue_dp_constraints hMk hDp k hk).2) i

/-- Backward prefix rigidity for `blue`: if $M_i(\mathrm{blue}) = B^*_i$, then
$M_j(\mathrm{blue}) = B^*_j$ for all $j \le i$. -/
theorem eq_bStar_prefix_of_eq (n : ℕ) [NeZero n] {ε B₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀)
    {M : Fin n → Color3 → ℝ} (hMk : IsDiscreteMarkovKernel M)
    (hDp : IsPureDP (SimpleGraph.pathGraph n).Adj M ε) (hb0 : M 0 .blue = B₀) {i : Fin n}
    (heq : M i .blue = bStar ε B₀ i.1) :
    ∀ j : Fin n, j ≤ i → M j .blue = bStar ε B₀ j.1 := fun j hj ↦
  seq_eq_bStar_prefix_of_eq (u := fun x ↦ M x .blue) hε hB hb0
    (fun k hk ↦ (blue_dp_constraints hMk hDp k hk).1)
    (fun k hk ↦ (blue_dp_constraints hMk hDp k hk).2) i.1 i.2 heq j.1 hj

/-- Upper bound for `red`: every feasible $\varepsilon$-DP mechanism with boundary
`boundaryDist3 B₀ R₀ G₀` agreeing with $B^*$ on $[0, i]$ satisfies $M_i(\mathrm{red}) \le R^*_i$. -/
theorem le_rStar_of_dp (n : ℕ) [NeZero n] {ε B₀ R₀ G₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀)
    {M : Fin n → Color3 → ℝ} (hMk : IsDiscreteMarkovKernel M)
    (hDp : IsPureDP (SimpleGraph.pathGraph n).Adj M ε)
    (hbnd : HasLineBoundary n M (boundaryDist3 B₀ R₀ G₀)) (i : Fin n)
    (hblue : ∀ j : Fin n, j ≤ i → M j .blue = bStar ε B₀ j.1) :
    M i .red ≤ rStar ε B₀ R₀ i.1 := by
  rw [hasLineBoundary_iff] at hbnd
  obtain ⟨_, hR, _, hsum0⟩ := (isProbDist_boundaryDist3_iff B₀ R₀ G₀).mp (hbnd ▸ hMk 0)
  have hBR : B₀ + R₀ ≤ 1 := by linarith
  have hRB := tauR_le_tauB hε hB hR; rw [isPureDP_iff_singleton] at hDp
  have hind : ∀ (k : ℕ) (hk : k < n), ⟨k, hk⟩ ≤ i → M ⟨k, hk⟩ .red ≤ rStar ε B₀ R₀ k := by
    intro k; induction k with
    | zero =>
      intro hk _; rw [show (⟨0, hk⟩ : Fin n) = 0 from rfl, hbnd, boundaryDist3_red, rStar_zero]
    | succ k ih =>
      intro hk hle; have hk' := Nat.lt_of_succ_lt hk
      have hlek : (⟨k, hk'⟩ : Fin n) ≤ i := le_trans (Nat.le_succ k) hle
      have ihk := ih hk' hlek
      have hsumk := color3_sum_eq_one hMk ⟨k, hk'⟩; have hsumk1 := color3_sum_eq_one hMk ⟨k + 1, hk⟩
      rw [hblue ⟨k, hk'⟩ hlek] at hsumk; rw [hblue ⟨k + 1, hk⟩ hle] at hsumk1
      by_cases hτ : k + 1 ≤ tauB ε B₀
      · have h1 : M ⟨k + 1, hk⟩ .red ≤ Real.exp ε * rStar ε B₀ R₀ k :=
          (hDp (pathGraph_adj_succ_symm n k hk) .red).trans
            (mul_le_mul_of_nonneg_left ihk (Real.exp_pos ε).le)
        have h2 : M ⟨k + 1, hk⟩ .red ≤ 1 - Real.exp ε * bStar ε B₀ k -
            Real.exp (-ε) * (1 - bStar ε B₀ k - rStar ε B₀ R₀ k) := by
          have hc := exp_neg_mul_le_of_le_exp_mul (hDp (pathGraph_adj_succ n k hk) .green)
          rw [bStar_succ_of_le hτ] at hsumk1
          have hexp : 0 ≤ Real.exp (-ε) := (Real.exp_pos (-ε)).le; nlinarith
        rw [rStar_succ_eq_min hε hB hR hBR hτ]; exact le_min h1 h2
      · have hτ' : tauB ε B₀ ≤ k := by omega
        rw [bStar_succ_of_ge hτ'] at hsumk1
        have hred := hDp (pathGraph_adj_succ n k hk) .red
        have hgrn := hDp (pathGraph_adj_succ n k hk) .green
        have hsum_eq : Real.exp ε * (M ⟨k + 1, hk⟩ .red + M ⟨k + 1, hk⟩ .green) =
            M ⟨k, hk'⟩ .red + M ⟨k, hk'⟩ .green := by
          have hs1 : M ⟨k + 1, hk⟩ .red + M ⟨k + 1, hk⟩ .green =
              Real.exp (-ε) * (1 - bStar ε B₀ k) := by linarith
          rw [hs1, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]; linarith
        have hc := le_exp_neg_mul_of_exp_mul_le
          (by linarith : Real.exp ε * M ⟨k + 1, hk⟩ .red ≤ rStar ε B₀ R₀ k)
        rwa [← rStar_succ_of_tauB_le hRB hτ'] at hc
  exact hind i.1 i.2 le_rfl

private lemma lex_fin3_le_of_coords {u v : Fin (Fintype.card Color3) → ℝ}
    (h0 : u ⟨0, by simp⟩ < v ⟨0, by simp⟩ ∨
      (u ⟨0, by simp⟩ = v ⟨0, by simp⟩ ∧
        (u ⟨1, by simp⟩ < v ⟨1, by simp⟩ ∨
          (u ⟨1, by simp⟩ = v ⟨1, by simp⟩ ∧ u ⟨2, by simp⟩ ≤ v ⟨2, by simp⟩)))) :
    toLex u ≤ toLex v := by
  have hc : Fintype.card Color3 = 3 := card_color3
  rcases h0 with h0lt | ⟨h0eq, h1⟩
  · exact le_of_lt ⟨⟨0, by simp⟩, fun j hj ↦ absurd (Fin.lt_def.mp hj) (Nat.not_lt_zero _), h0lt⟩
  · rcases h1 with h1lt | ⟨h1eq, h2le⟩
    · refine le_of_lt ⟨⟨1, by simp⟩, fun j hj ↦ ?_, h1lt⟩
      have hj0 : j = ⟨0, by simp⟩ := Fin.ext (by change j.1 = 0; change j.1 < 1 at hj; omega)
      subst hj0; exact h0eq
    · rcases eq_or_lt_of_le h2le with h2eq | h2lt
      · have hfun : u = v := by
          ext j; have hj : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 := by have := j.2; omega
          rcases hj with hj | hj | hj
          · rw [show j = ⟨0, by simp⟩ from Fin.ext hj]; exact h0eq
          · rw [show j = ⟨1, by simp⟩ from Fin.ext hj]; exact h1eq
          · rw [show j = ⟨2, by simp⟩ from Fin.ext hj]; exact h2eq
        rw [hfun]
      · refine le_of_lt ⟨⟨2, by simp⟩, fun j hj ↦ ?_, h2lt⟩
        have hj' : j.1 = 0 ∨ j.1 = 1 := by change j.1 < 2 at hj; omega
        rcases hj' with hj' | hj'
        · rw [show j = ⟨0, by simp⟩ from Fin.ext hj']; exact h0eq
        · rw [show j = ⟨1, by simp⟩ from Fin.ext hj']; exact h1eq

/-- `lineThreeColorMech n ε B₀ R₀` is the greatest $\varepsilon$-DP mechanism on the
$(n, \mathrm{rainbowBRG})$-line with boundary `(B₀, R₀, G₀)`. -/
theorem isGreatestMechanism_lineThreeColorMech (n : ℕ) [NeZero n] {ε B₀ R₀ G₀ : ℝ}
    (hε : 0 < ε) (hB : 0 < B₀) (hm₀ : IsProbDist (boundaryDist3 B₀ R₀ G₀)) :
    IsGreatestMechanism (SimpleGraph.pathGraph n) (linePref n rainbowBRG) ε
      (fun M ↦ HasLineBoundary n M (boundaryDist3 B₀ R₀ G₀)) (lineThreeColorMech n ε B₀ R₀) := by
  obtain ⟨_, hR, _, hsum0⟩ := (isProbDist_boundaryDist3_iff B₀ R₀ G₀).mp hm₀
  have hBR : B₀ + R₀ ≤ 1 := by linarith
  rw [isGreatestMechanism_iff]
  refine ⟨isDiscreteMarkovKernel_lineThreeColorMech n hε hB hR hBR,
    isPureDP_lineThreeColorMech n hε hB hR hBR, hasLineBoundary_lineThreeColorMech n hsum0, ?_⟩
  intro M hMk hDp hbnd; simp only [hasLineBoundary_iff] at hbnd
  have hbnd0 : M 0 .blue = B₀ := by rw [hbnd, boundaryDist3_blue]
  rw [dominates_iff]; intro i; apply lex_fin3_le_of_coords
  simp only [prefVec_rainbowBRG_0, prefVec_rainbowBRG_1, prefVec_rainbowBRG_2,
    lineThreeColorMech_blue, lineThreeColorMech_red, lineThreeColorMech_green]
  rcases lt_or_eq_of_le (le_bStar_of_dp n hε hB hMk hDp hbnd0 i) with hblt | hbeq
  · exact Or.inl hblt
  · refine Or.inr ⟨hbeq, ?_⟩
    have hpref := eq_bStar_prefix_of_eq n hε hB hMk hDp hbnd0 hbeq
    have hrle := le_rStar_of_dp n hε hB hMk hDp ((hasLineBoundary_iff n M _).mpr hbnd) i hpref
    rcases lt_or_eq_of_le hrle with hrlt | hreq
    · exact Or.inl hrlt
    · exact Or.inr ⟨hreq, by linarith [color3_sum_eq_one hMk i,
        bStar_sum_add_rStar_add_gStar hε hB hR i.1]⟩

/-- `lineThreeColorMech n ε B₀ R₀` is the unique optimal $\varepsilon$-DP mechanism on the
$(n, \mathrm{rainbowBRG})$-line with boundary `(B₀, R₀, G₀)`. -/
theorem isOptimalMechanism_lineThreeColorMech (n : ℕ) [NeZero n] {ε B₀ R₀ G₀ : ℝ}
    (hε : 0 < ε) (hB : 0 < B₀) (hm₀ : IsProbDist (boundaryDist3 B₀ R₀ G₀)) :
    IsOptimalMechanism (SimpleGraph.pathGraph n) (linePref n rainbowBRG) ε
      (fun M ↦ HasLineBoundary n M (boundaryDist3 B₀ R₀ G₀)) (lineThreeColorMech n ε B₀ R₀) :=
  (isGreatestMechanism_lineThreeColorMech n hε hB hm₀).isOptimalMechanism

end LineMechanismAndFeasibility

section MainTheoremsAndCorollaries

private lemma isProbDist_of_optimal_boundary {n : ℕ} [NeZero n] {V : Type*} [Fintype V]
    {f : Fin n → Rainbow V} {ε : ℝ} {m₀ : V → ℝ} {M : Fin n → V → ℝ}
    (hopt : IsOptimalMechanism (SimpleGraph.pathGraph n) f ε
      (fun M' ↦ HasLineBoundary n M' m₀) M) :
    IsProbDist m₀ := by
  rw [isOptimalMechanism_iff] at hopt; rcases hopt with ⟨hMk, _, hb, _⟩
  simp only [hasLineBoundary_iff] at hb; exact hb ▸ hMk 0

private lemma eq_lineThreeColorMech_of_isOptimalMechanism {n : ℕ} [NeZero n] {ε B₀ R₀ G₀ : ℝ}
    (hε : 0 < ε) (hB : 0 < B₀) {M : Fin n → Color3 → ℝ}
    (hopt : IsOptimalMechanism (SimpleGraph.pathGraph n) (linePref n rainbowBRG) ε
      (fun M' ↦ HasLineBoundary n M' (boundaryDist3 B₀ R₀ G₀)) M) :
    M = lineThreeColorMech n ε B₀ R₀ :=
  hopt.eq_of_isGreatestMechanism
    (isGreatestMechanism_lineThreeColorMech n hε hB (isProbDist_of_optimal_boundary hopt))

/-- Theorem 4 (`theo:resultforblue`): every optimal $\varepsilon$-DP mechanism on the
$(n, \mathrm{rainbowBRG})$-line with boundary `(B₀, R₀, G₀)` satisfies
$M_i(\mathrm{blue}) = B^*_i$ for all $i$. -/
theorem optimal_line_blue (n : ℕ) [NeZero n] {ε B₀ R₀ G₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀)
    {M : Fin n → Color3 → ℝ}
    (hopt : IsOptimalMechanism (SimpleGraph.pathGraph n) (linePref n rainbowBRG) ε
      (fun M' ↦ HasLineBoundary n M' (boundaryDist3 B₀ R₀ G₀)) M) (i : Fin n) :
    M i .blue = bStar ε B₀ i.1 := by
  rw [eq_lineThreeColorMech_of_isOptimalMechanism hε hB hopt, lineThreeColorMech_blue]

/-- Theorem 4 explicit two-regime formula for `blue` (`1 ≤ i ≤ τ_B` and `τ_B < i < n`). -/
theorem optimal_line_blue_cases (n : ℕ) [NeZero n] {ε B₀ R₀ G₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀)
    {M : Fin n → Color3 → ℝ}
    (hopt : IsOptimalMechanism (SimpleGraph.pathGraph n) (linePref n rainbowBRG) ε
      (fun M' ↦ HasLineBoundary n M' (boundaryDist3 B₀ R₀ G₀)) M) :
    (∀ i : Fin n, 1 ≤ i.1 → i.1 ≤ tauB ε B₀ → M i .blue = Real.exp ((i.1 : ℝ) * ε) * B₀) ∧
      (∀ i : Fin n, tauB ε B₀ < i.1 →
        M i .blue = 1 - Real.exp (((tauB ε B₀ : ℝ) - i.1) * ε) +
          Real.exp ((2 * (tauB ε B₀ : ℝ) - i.1) * ε) * B₀) := by
  refine ⟨fun i _ hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [optimal_line_blue n hε hB hopt i, bStar_of_le hi]
  · rw [optimal_line_blue n hε hB hopt i, bStar_of_gt hi]
    have h1 : ((tauB ε B₀ : ℝ) - i.1) * ε = -((i.1 : ℝ) - tauB ε B₀) * ε := by ring
    have h2 : (2 * (tauB ε B₀ : ℝ) - i.1) * ε = -((i.1 : ℝ) - 2 * tauB ε B₀) * ε := by ring
    rw [h1, h2]

/-- Theorem 5 (`theo:resultforred`): every optimal $\varepsilon$-DP mechanism on the
$(n, \mathrm{rainbowBRG})$-line with boundary `(B₀, R₀, G₀)` satisfies
$M_i(\mathrm{red}) = R^*_i$ for all $i$. -/
theorem optimal_line_red (n : ℕ) [NeZero n] {ε B₀ R₀ G₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀)
    {M : Fin n → Color3 → ℝ}
    (hopt : IsOptimalMechanism (SimpleGraph.pathGraph n) (linePref n rainbowBRG) ε
      (fun M' ↦ HasLineBoundary n M' (boundaryDist3 B₀ R₀ G₀)) M) (i : Fin n) :
    M i .red = rStar ε B₀ R₀ i.1 := by
  rw [eq_lineThreeColorMech_of_isOptimalMechanism hε hB hopt, lineThreeColorMech_red]

/-- Theorem 5 explicit three-regime formula for `red` (`1 ≤ i ≤ τ_R`, `τ_R < i ≤ τ_B`, and
`τ_B < i < n`). -/
theorem optimal_line_red_cases (n : ℕ) [NeZero n] {ε B₀ R₀ G₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀)
    {M : Fin n → Color3 → ℝ}
    (hopt : IsOptimalMechanism (SimpleGraph.pathGraph n) (linePref n rainbowBRG) ε
      (fun M' ↦ HasLineBoundary n M' (boundaryDist3 B₀ R₀ G₀)) M) :
    (∀ i : Fin n, 1 ≤ i.1 → i.1 ≤ tauR ε B₀ R₀ → M i .red = Real.exp ((i.1 : ℝ) * ε) * R₀) ∧
      (∀ i : Fin n, tauR ε B₀ R₀ < i.1 → i.1 ≤ tauB ε B₀ → M i .red = rMid ε B₀ R₀ i.1) ∧
      (∀ i : Fin n, tauB ε B₀ < i.1 →
        M i .red = Real.exp (-((i.1 : ℝ) - tauB ε B₀) * ε) * rMid ε B₀ R₀ (tauB ε B₀)) := by
  have hR : 0 ≤ R₀ :=
    ((isProbDist_boundaryDist3_iff B₀ R₀ G₀).mp (isProbDist_of_optimal_boundary hopt)).2.1
  have hRB := tauR_le_tauB hε hB hR
  refine ⟨fun i _ hi ↦ ?_, fun i h1 h2 ↦ ?_, fun i hi ↦ ?_⟩
  · rw [optimal_line_red n hε hB hopt i, rStar_of_le_tauR hi]
  · rw [optimal_line_red n hε hB hopt i, rStar_of_tauR_lt_le_tauB h1 h2]
  · rw [optimal_line_red n hε hB hopt i, rStar_of_tauB_lt (lt_of_le_of_lt hRB hi) hi]

/-- Corollary 1 (`cor:resultforgreen`): every optimal $\varepsilon$-DP mechanism on the
$(n, \mathrm{rainbowBRG})$-line with boundary `(B₀, R₀, G₀)` satisfies
$M_i(\mathrm{green}) = G^*_i$ for all $i$. -/
theorem optimal_line_green (n : ℕ) [NeZero n] {ε B₀ R₀ G₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀)
    {M : Fin n → Color3 → ℝ}
    (hopt : IsOptimalMechanism (SimpleGraph.pathGraph n) (linePref n rainbowBRG) ε
      (fun M' ↦ HasLineBoundary n M' (boundaryDist3 B₀ R₀ G₀)) M) (i : Fin n) :
    M i .green = gStar ε B₀ R₀ i.1 := by
  rw [eq_lineThreeColorMech_of_isOptimalMechanism hε hB hopt, lineThreeColorMech_green]

/-- Corollary 1 explicit two-regime formula for `green` (`1 ≤ i ≤ τ_R` and `τ_R < i < n`). -/
theorem optimal_line_green_cases (n : ℕ) [NeZero n] {ε B₀ R₀ G₀ : ℝ} (hε : 0 < ε) (hB : 0 < B₀)
    {M : Fin n → Color3 → ℝ}
    (hopt : IsOptimalMechanism (SimpleGraph.pathGraph n) (linePref n rainbowBRG) ε
      (fun M' ↦ HasLineBoundary n M' (boundaryDist3 B₀ R₀ G₀)) M) :
    (∀ i : Fin n, 1 ≤ i.1 → i.1 ≤ tauR ε B₀ R₀ →
        M i .green = 1 - Real.exp ((i.1 : ℝ) * ε) * (B₀ + R₀)) ∧
      (∀ i : Fin n, tauR ε B₀ R₀ < i.1 →
        M i .green = Real.exp (-((i.1 : ℝ) - tauR ε B₀ R₀) * ε) *
          (1 - Real.exp ((tauR ε B₀ R₀ : ℝ) * ε) * (B₀ + R₀))) := by
  refine ⟨fun i _ hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [optimal_line_green n hε hB hopt i, gStar_of_le hi]
  · rw [optimal_line_green n hε hB hopt i, gStar_of_gt hi]

end MainTheoremsAndCorollaries

section DegenerateCasesAndTransfer

/-- When $\varepsilon = 0$, every $0$-pure DP mechanism on `SimpleGraph.pathGraph n` is constant. -/
theorem eq_const_of_isPureDP_zero (n : ℕ) [NeZero n] {V : Type*} {M : Fin n → V → ℝ}
    (hDp : IsPureDP (SimpleGraph.pathGraph n).Adj M 0) (i : Fin n) : M i = M 0 := by
  rw [isPureDP_iff_singleton] at hDp
  have hind : ∀ (k : ℕ) (hk : k < n), M ⟨k, hk⟩ = M 0 := by
    intro k; induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk; rw [← ih (Nat.lt_of_succ_lt hk)]; ext v
      have h1 := hDp (pathGraph_adj_succ_symm n k hk) v
      have h2 := hDp (pathGraph_adj_succ n k hk) v
      simp only [Real.exp_zero, one_mul] at h1 h2; exact le_antisymm h1 h2
  exact hind i.1 i.2

/-- When $\varepsilon = 0$, the constant mechanism `fun _ ↦ boundaryDist3 B₀ R₀ G₀` is the
greatest $\varepsilon$-DP mechanism on the $(n, \mathrm{rainbowBRG})$-line. -/
theorem isGreatestMechanism_const_zero_eps (n : ℕ) [NeZero n] {B₀ R₀ G₀ : ℝ}
    (hm₀ : IsProbDist (boundaryDist3 B₀ R₀ G₀)) :
    IsGreatestMechanism (SimpleGraph.pathGraph n) (linePref n rainbowBRG) 0
      (fun M ↦ HasLineBoundary n M (boundaryDist3 B₀ R₀ G₀))
      (fun _ ↦ boundaryDist3 B₀ R₀ G₀) := by
  rw [isGreatestMechanism_iff]
  refine ⟨fun _ ↦ hm₀, isPureDP_const _ _, (hasLineBoundary_iff _ _ _).mpr rfl,
    fun M _ hDp hbnd ↦ ?_⟩
  simp only [hasLineBoundary_iff] at hbnd
  have hM : M = fun _ ↦ boundaryDist3 B₀ R₀ G₀ :=
    funext fun j ↦ (eq_const_of_isPureDP_zero n hDp j).trans hbnd
  subst hM; exact dominates_refl _ _

/-- When $\varepsilon = 0$, the constant mechanism `fun _ ↦ boundaryDist3 B₀ R₀ G₀` is the unique
optimal $\varepsilon$-DP mechanism on the $(n, \mathrm{rainbowBRG})$-line. -/
theorem isOptimalMechanism_const_zero_eps (n : ℕ) [NeZero n] {B₀ R₀ G₀ : ℝ}
    (hm₀ : IsProbDist (boundaryDist3 B₀ R₀ G₀)) :
    IsOptimalMechanism (SimpleGraph.pathGraph n) (linePref n rainbowBRG) 0
      (fun M ↦ HasLineBoundary n M (boundaryDist3 B₀ R₀ G₀))
      (fun _ ↦ boundaryDist3 B₀ R₀ G₀) :=
  (isGreatestMechanism_const_zero_eps n hm₀).isOptimalMechanism

/-- When $\varepsilon = 0$, any optimal mechanism on the $(n, \mathrm{rainbowBRG})$-line equals the
constant boundary mechanism `fun _ ↦ boundaryDist3 B₀ R₀ G₀`. -/
theorem optimal_line_zero_eps (n : ℕ) [NeZero n] {B₀ R₀ G₀ : ℝ} {M : Fin n → Color3 → ℝ}
    (hopt : IsOptimalMechanism (SimpleGraph.pathGraph n) (linePref n rainbowBRG) 0
      (fun M' ↦ HasLineBoundary n M' (boundaryDist3 B₀ R₀ G₀)) M) :
    ∀ i : Fin n, M i = boundaryDist3 B₀ R₀ G₀ := by
  intro i; rw [isOptimalMechanism_iff] at hopt; rcases hopt with ⟨_, hDp, hbnd, _⟩
  simp only [hasLineBoundary_iff] at hbnd; rw [eq_const_of_isPureDP_zero n hDp i, hbnd]

private lemma eq_zero_of_dp_zero (n : ℕ) [NeZero n] {ε : ℝ} {M : Fin n → Color3 → ℝ}
    (hMk : IsDiscreteMarkovKernel M) (hDp : IsPureDP (SimpleGraph.pathGraph n).Adj M ε)
    (c : Color3) (hc0 : M 0 c = 0) : ∀ i : Fin n, M i c = 0 := by
  rw [isPureDP_iff_singleton] at hDp
  have hind : ∀ (k : ℕ) (hk : k < n), M ⟨k, hk⟩ c = 0 := by
    intro k; induction k with
    | zero => intro hk; exact hc0
    | succ k ih =>
      intro hk; have hle := hDp (pathGraph_adj_succ_symm n k hk) c
      rw [ih (Nat.lt_of_succ_lt hk), mul_zero] at hle; exact le_antisymm hle ((hMk _).nonneg c)
  exact fun i ↦ hind i.1 i.2

/-- When $B_0 = 0$, every feasible $\varepsilon$-DP mechanism has $M_i(\mathrm{blue}) = 0$ for all
$i$. -/
theorem blue_eq_zero_of_dp (n : ℕ) [NeZero n] {ε : ℝ} {M : Fin n → Color3 → ℝ}
    (hMk : IsDiscreteMarkovKernel M) (hDp : IsPureDP (SimpleGraph.pathGraph n).Adj M ε)
    (hb0 : M 0 .blue = 0) : ∀ i : Fin n, M i .blue = 0 :=
  eq_zero_of_dp_zero n hMk hDp .blue hb0

/-- Closed-form optimal mechanism in the degenerate case $B_0 = 0$ and $R_0 > 0$: `blue` stays
at $0$, while `red` and `green` follow the binary optimal mechanism $(B^*(\varepsilon, R_0),
1 - B^*(\varepsilon, R_0))$. -/
noncomputable def lineZeroBlueMech (n : ℕ) (ε R₀ : ℝ) (i : Fin n) : Color3 → ℝ
  | .blue => 0
  | .red => bStar ε R₀ i.1
  | .green => 1 - bStar ε R₀ i.1

@[simp] lemma lineZeroBlueMech_blue (n : ℕ) (ε R₀ : ℝ) (i : Fin n) :
    lineZeroBlueMech n ε R₀ i .blue = 0 := by rfl

@[simp] lemma lineZeroBlueMech_red (n : ℕ) (ε R₀ : ℝ) (i : Fin n) :
    lineZeroBlueMech n ε R₀ i .red = bStar ε R₀ i.1 := by rfl

@[simp] lemma lineZeroBlueMech_green (n : ℕ) (ε R₀ : ℝ) (i : Fin n) :
    lineZeroBlueMech n ε R₀ i .green = 1 - bStar ε R₀ i.1 := by rfl

private lemma one_sub_bStar_dp {ε R₀ : ℝ} (hε : 0 < ε) (hR : 0 < R₀) (hR1 : R₀ ≤ 1) (i : ℕ) :
    1 - bStar ε R₀ i ≤ Real.exp ε * (1 - bStar ε R₀ (i + 1)) ∧
      1 - bStar ε R₀ (i + 1) ≤ Real.exp ε * (1 - bStar ε R₀ i) := by
  refine ⟨?_, ?_⟩
  · have hmin : bStar ε R₀ (i + 1) ≤ 1 - Real.exp (-ε) * (1 - bStar ε R₀ i) := by
      rw [bStar_succ_eq_min hε hR i]; exact min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hmin (Real.exp_pos ε).le
    rw [mul_sub, mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      at hmul
    linarith
  · have hle : 1 - bStar ε R₀ (i + 1) ≤ 1 - bStar ε R₀ i := by linarith [bStar_le_succ hε hR hR1 i]
    exact hle.trans (le_mul_of_one_le_left (sub_nonneg.mpr (bStar_le_one hε hR hR1 i))
      (Real.one_le_exp hε.le))

/-- When $B_0 = 0$ and $R_0 > 0$, `lineZeroBlueMech n ε R₀` is the greatest $\varepsilon$-DP
mechanism on the $(n, \mathrm{rainbowBRG})$-line with boundary `(0, R₀, G₀)`. -/
theorem isGreatestMechanism_lineZeroBlueMech (n : ℕ) [NeZero n] {ε R₀ G₀ : ℝ} (hε : 0 < ε)
    (hR : 0 < R₀) (hm₀ : IsProbDist (boundaryDist3 0 R₀ G₀)) :
    IsGreatestMechanism (SimpleGraph.pathGraph n) (linePref n rainbowBRG) ε
      (fun M ↦ HasLineBoundary n M (boundaryDist3 0 R₀ G₀)) (lineZeroBlueMech n ε R₀) := by
  obtain ⟨_, _, _, hsum0⟩ := (isProbDist_boundaryDist3_iff 0 R₀ G₀).mp hm₀
  have hR1 : R₀ ≤ 1 := by linarith
  rw [isGreatestMechanism_iff]
  refine ⟨?_, ?_, ?_, fun M hMk hDp hbnd ↦ ?_⟩
  · rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun i c ↦ ?_, fun i ↦ ?_⟩
    · cases c
      · exact le_rfl
      · exact bStar_nonneg hε hR i.1
      · exact sub_nonneg.mpr (bStar_le_one hε hR hR1 i.1)
    · rw [sum_color3]
      simp only [lineZeroBlueMech_blue, lineZeroBlueMech_red, lineZeroBlueMech_green]; ring
  · rw [isPureDP_iff_singleton]; intro u v hadj c; rw [SimpleGraph.pathGraph_adj] at hadj
    cases c
    · simp
    · exact step_dp_of_adj (bStar_dp hε hR hR1) hadj
    · exact step_dp_of_adj (one_sub_bStar_dp hε hR hR1) hadj
  · simp only [hasLineBoundary_iff]; ext c; cases c <;> simp; linarith
  · simp only [hasLineBoundary_iff] at hbnd
    have hblue := blue_eq_zero_of_dp n hMk hDp (by rw [hbnd, boundaryDist3_blue])
    have hred_ub : ∀ (k : ℕ) (hk : k + 1 < n),
        M ⟨k + 1, hk⟩ .red ≤ Real.exp ε * M ⟨k, Nat.lt_of_succ_lt hk⟩ .red := fun k hk ↦
      (isPureDP_iff_singleton _ _ _).mp hDp (pathGraph_adj_succ_symm n k hk) .red
    have hred_comp : ∀ (k : ℕ) (hk : k + 1 < n),
        1 - M ⟨k, Nat.lt_of_succ_lt hk⟩ .red ≤ Real.exp ε * (1 - M ⟨k + 1, hk⟩ .red) := by
      intro k hk; have hk' := Nat.lt_of_succ_lt hk
      have hgrn := (isPureDP_iff_singleton _ _ _).mp hDp (pathGraph_adj_succ n k hk) .green
      have hs1 := color3_sum_eq_one hMk ⟨k, hk'⟩; have hs2 := color3_sum_eq_one hMk ⟨k + 1, hk⟩
      rw [hblue ⟨k, hk'⟩, zero_add] at hs1; rw [hblue ⟨k + 1, hk⟩, zero_add] at hs2
      have hg1 : M ⟨k, hk'⟩ .green = 1 - M ⟨k, hk'⟩ .red := by linarith
      have hg2 : M ⟨k + 1, hk⟩ .green = 1 - M ⟨k + 1, hk⟩ .red := by linarith
      rwa [hg1, hg2] at hgrn
    have hred_le := seq_le_bStar_of_dp (u := fun x ↦ M x .red) hε hR
      (by rw [hbnd, boundaryDist3_red]) hred_ub hred_comp
    rw [dominates_iff]; intro i; apply lex_fin3_le_of_coords
    simp only [prefVec_rainbowBRG_0, prefVec_rainbowBRG_1, prefVec_rainbowBRG_2,
      lineZeroBlueMech_blue, lineZeroBlueMech_red, lineZeroBlueMech_green, hblue i]
    refine Or.inr ⟨trivial, ?_⟩
    rcases lt_or_eq_of_le (hred_le i) with hrlt | hreq
    · exact Or.inl hrlt
    · exact Or.inr ⟨hreq, by linarith [color3_sum_eq_one hMk i, hblue i]⟩

/-- When $B_0 = 0$ and $R_0 > 0$, any optimal mechanism on the $(n, \mathrm{rainbowBRG})$-line
equals `lineZeroBlueMech n ε R₀`. -/
theorem optimal_line_zeroBlue_posRed (n : ℕ) [NeZero n] {ε R₀ G₀ : ℝ} (hε : 0 < ε) (hR : 0 < R₀)
    {M : Fin n → Color3 → ℝ}
    (hopt : IsOptimalMechanism (SimpleGraph.pathGraph n) (linePref n rainbowBRG) ε
      (fun M' ↦ HasLineBoundary n M' (boundaryDist3 0 R₀ G₀)) M) :
    M = lineZeroBlueMech n ε R₀ :=
  hopt.eq_of_isGreatestMechanism
    (isGreatestMechanism_lineZeroBlueMech n hε hR (isProbDist_of_optimal_boundary hopt))

/-- When $B_0 = 0$ and $R_0 = 0$ (so $G_0 = 1$), every feasible mechanism on the
$(n, \mathrm{rainbowBRG})$-line satisfies $M_i(\mathrm{blue}) = 0$, $M_i(\mathrm{red}) = 0$, and
$M_i(\mathrm{green}) = 1$. -/
theorem optimal_line_zeroBlue_zeroRed (n : ℕ) [NeZero n] {ε G₀ : ℝ} {M : Fin n → Color3 → ℝ}
    (hMk : IsDiscreteMarkovKernel M) (hDp : IsPureDP (SimpleGraph.pathGraph n).Adj M ε)
    (hbnd : HasLineBoundary n M (boundaryDist3 0 0 G₀)) (i : Fin n) :
    M i .blue = 0 ∧ M i .red = 0 ∧ M i .green = 1 := by
  rw [hasLineBoundary_iff] at hbnd
  have hb := eq_zero_of_dp_zero n hMk hDp .blue (by rw [hbnd, boundaryDist3_blue]) i
  have hr := eq_zero_of_dp_zero n hMk hDp .red (by rw [hbnd, boundaryDist3_red]) i
  exact ⟨hb, hr, by linarith [color3_sum_eq_one hMk i]⟩

/-- Canonical equivalence `Color3 ≃ V` induced by a three-element rainbow `c : Rainbow V`. -/
def color3Equiv {V : Type*} [Fintype V] (hcard : Fintype.card V = 3) (c : Rainbow V) :
    Color3 ≃ V :=
  (rainbowBRG.symm.trans (finCongr (card_color3.trans hcard.symm))).trans c

private lemma color3Equiv_apply_rainbowBRG {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 3) (c : Rainbow V) (k : Fin (Fintype.card Color3)) :
    color3Equiv hcard c (rainbowBRG k) = c (finCongr (card_color3.trans hcard.symm) k) := by
  simp [color3Equiv]

@[simp] lemma color3Equiv_blue {V : Type*} [Fintype V] (hcard : Fintype.card V = 3)
    (c : Rainbow V) : color3Equiv hcard c .blue = c ⟨0, by omega⟩ := by
  rw [← rainbowBRG_zero, color3Equiv_apply_rainbowBRG]; rfl

@[simp] lemma color3Equiv_red {V : Type*} [Fintype V] (hcard : Fintype.card V = 3)
    (c : Rainbow V) : color3Equiv hcard c .red = c ⟨1, by omega⟩ := by
  rw [← rainbowBRG_one, color3Equiv_apply_rainbowBRG]; rfl

@[simp] lemma color3Equiv_green {V : Type*} [Fintype V] (hcard : Fintype.card V = 3)
    (c : Rainbow V) : color3Equiv hcard c .green = c ⟨2, by omega⟩ := by
  rw [← rainbowBRG_two, color3Equiv_apply_rainbowBRG]; rfl

/-- Relabeled optimal mechanism `lineThreeColorMechOn` for an arbitrary three-element type `V`
and arbitrary rainbow `c : Rainbow V`. -/
noncomputable def lineThreeColorMechOn {V : Type*} [Fintype V] (n : ℕ)
    (hcard : Fintype.card V = 3) (c : Rainbow V) (ε : ℝ) (m₀ : V → ℝ) (i : Fin n) (v : V) : ℝ :=
  lineThreeColorMech n ε (m₀ (c ⟨0, by omega⟩)) (m₀ (c ⟨1, by omega⟩)) i
    ((color3Equiv hcard c).symm v)

private lemma prefVec_comp_color3Equiv {V : Type*} [Fintype V] (hcard : Fintype.card V = 3)
    (c : Rainbow V) {n : ℕ} (M : Fin n → V → ℝ) (i : Fin n)
    (k : Fin (Fintype.card Color3)) :
    prefVec (linePref n rainbowBRG) (fun d ↦ M d ∘ color3Equiv hcard c) i k =
      prefVec (linePref n c) M i (finCongr (card_color3.trans hcard.symm) k) := by
  rw [prefVec_apply, prefVec_apply, linePref_apply, linePref_apply, Function.comp_apply,
    color3Equiv_apply_rainbowBRG]

private lemma lex_comp_finCongr_iff {m₁ m₂ : ℕ} (h : m₁ = m₂) (x y : Fin m₂ → ℝ) :
    toLex (fun i : Fin m₁ ↦ x (finCongr h i)) ≤ toLex (fun i : Fin m₁ ↦ y (finCongr h i)) ↔
      toLex x ≤ toLex y := by
  subst h; rfl

private lemma dominates_comp_color3Equiv_iff {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 3) (c : Rainbow V) {n : ℕ} (M₁ M₂ : Fin n → V → ℝ) :
    Dominates (linePref n rainbowBRG) (fun d ↦ M₁ d ∘ color3Equiv hcard c)
        (fun d ↦ M₂ d ∘ color3Equiv hcard c) ↔
      Dominates (linePref n c) M₁ M₂ := by
  rw [dominates_iff, dominates_iff]; refine forall_congr' fun i ↦ ?_
  have h1 : prefVec (linePref n rainbowBRG) (fun d ↦ M₁ d ∘ color3Equiv hcard c) i =
      fun k ↦ prefVec (linePref n c) M₁ i (finCongr (card_color3.trans hcard.symm) k) :=
    funext (prefVec_comp_color3Equiv hcard c M₁ i)
  have h2 : prefVec (linePref n rainbowBRG) (fun d ↦ M₂ d ∘ color3Equiv hcard c) i =
      fun k ↦ prefVec (linePref n c) M₂ i (finCongr (card_color3.trans hcard.symm) k) :=
    funext (prefVec_comp_color3Equiv hcard c M₂ i)
  rw [h1, h2]; exact lex_comp_finCongr_iff (card_color3.trans hcard.symm) _ _

private lemma isPureDP_comp_equiv_iff {D V W : Type*} {G : SimpleGraph D} (e : W ≃ V)
    {M : D → V → ℝ} {ε : ℝ} :
    IsPureDP G.Adj (fun d ↦ M d ∘ e) ε ↔ IsPureDP G.Adj M ε := by
  rw [isPureDP_iff_singleton, isPureDP_iff_singleton]
  exact forall₃_congr fun _ _ _ ↦ e.forall_congr (fun _ ↦ Iff.rfl)

private lemma hasLineBoundary_comp_equiv_iff {n : ℕ} [NeZero n] {V W : Type*} (e : W ≃ V)
    (M : Fin n → V → ℝ) (m₀ : V → ℝ) :
    HasLineBoundary n (fun d ↦ M d ∘ e) (m₀ ∘ e) ↔ HasLineBoundary n M m₀ := by
  rw [hasLineBoundary_iff, hasLineBoundary_iff]
  exact ⟨fun h ↦ funext fun v ↦ by simpa using congrFun h (e.symm v), fun h ↦ by simp [h]⟩

private lemma isGreatestMechanism_comp_color3Equiv_iff {V : Type*} [Fintype V] (n : ℕ) [NeZero n]
    (hcard : Fintype.card V = 3) (c : Rainbow V) (ε : ℝ) (m₀ : V → ℝ) (M : Fin n → V → ℝ) :
    IsGreatestMechanism (SimpleGraph.pathGraph n) (linePref n rainbowBRG) ε
        (fun N ↦ HasLineBoundary n N (m₀ ∘ color3Equiv hcard c))
        (fun d ↦ M d ∘ color3Equiv hcard c) ↔
      IsGreatestMechanism (SimpleGraph.pathGraph n) (linePref n c) ε
        (fun N ↦ HasLineBoundary n N m₀) M := by
  let e := color3Equiv hcard c
  have hmk : IsDiscreteMarkovKernel (fun d ↦ M d ∘ e) ↔ IsDiscreteMarkovKernel M :=
    forall_congr' fun d ↦ isProbDist_comp_equiv_iff e
  have hdp := isPureDP_comp_equiv_iff (G := SimpleGraph.pathGraph n) e (M := M) (ε := ε)
  have hbn := hasLineBoundary_comp_equiv_iff (n := n) e M m₀
  rw [isGreatestMechanism_iff, isGreatestMechanism_iff]
  constructor
  · rintro ⟨hk, hd, hb, hdom⟩
    refine ⟨hmk.mp hk, hdp.mp hd, hbn.mp hb, fun N hNk hNd hNb ↦ ?_⟩
    simp only [hasLineBoundary_iff] at hNb
    exact (dominates_comp_color3Equiv_iff hcard c M N).mp (hdom (fun d ↦ N d ∘ e)
      (fun d ↦ (isProbDist_comp_equiv_iff e).mpr (hNk d))
      ((isPureDP_comp_equiv_iff (G := SimpleGraph.pathGraph n) e).mpr hNd)
      ((hasLineBoundary_comp_equiv_iff e N m₀).mpr ((hasLineBoundary_iff n N m₀).mpr hNb)))
  · rintro ⟨hk, hd, hb, hdom⟩
    refine ⟨hmk.mpr hk, hdp.mpr hd, hbn.mpr hb, fun N hNk hNd hNb ↦ ?_⟩
    have hN : N = fun d ↦ (fun d v ↦ N d (e.symm v)) d ∘ e := by ext d w; simp [e]
    have hNb' : HasLineBoundary n (fun d v ↦ N d (e.symm v)) m₀ := by
      simp only [hasLineBoundary_iff] at hNb ⊢; ext v; simpa [e] using congrFun hNb (e.symm v)
    rw [hN]
    refine (dominates_comp_color3Equiv_iff hcard c M (fun d v ↦ N d (e.symm v))).mpr
      (hdom (fun d v ↦ N d (e.symm v)) (fun d ↦ (isProbDist_comp_equiv_iff e.symm).mpr (hNk d))
        ((isPureDP_comp_equiv_iff (G := SimpleGraph.pathGraph n) e.symm).mpr hNd) hNb')

/-- Transfer theorem: for any three-element output space `V` and arbitrary rainbow `c : Rainbow V`,
`lineThreeColorMechOn` is the greatest $\varepsilon$-DP mechanism on
`(SimpleGraph.pathGraph n, linePref n c)` with boundary `m₀` whenever $\varepsilon > 0$ and
`m₀ (c 0) > 0`. -/
theorem isGreatestMechanism_lineThreeColorMechOn {V : Type*} [Fintype V] (n : ℕ) [NeZero n]
    (hcard : Fintype.card V = 3) (c : Rainbow V) {ε : ℝ} {m₀ : V → ℝ}
    (hε : 0 < ε) (hc0 : 0 < m₀ (c ⟨0, by omega⟩)) (hm₀ : IsProbDist m₀) :
    IsGreatestMechanism (SimpleGraph.pathGraph n) (linePref n c) ε
      (fun M ↦ HasLineBoundary n M m₀) (lineThreeColorMechOn n hcard c ε m₀) := by
  let e := color3Equiv hcard c
  let B₀ := m₀ (c ⟨0, by omega⟩); let R₀ := m₀ (c ⟨1, by omega⟩); let G₀ := m₀ (c ⟨2, by omega⟩)
  have heq_comp : (fun i ↦ lineThreeColorMechOn n hcard c ε m₀ i ∘ e) =
      lineThreeColorMech n ε B₀ R₀ := by ext i col; simp [lineThreeColorMechOn, e, B₀, R₀]
  have hm₀_eq : m₀ ∘ e = boundaryDist3 B₀ R₀ G₀ := by
    ext col; cases col <;> simp [e, B₀, R₀, G₀]
  have hm₀' : IsProbDist (boundaryDist3 B₀ R₀ G₀) := by rw [← hm₀_eq]; exact hm₀.comp_equiv e
  rw [← isGreatestMechanism_comp_color3Equiv_iff n hcard c ε m₀, heq_comp, hm₀_eq]
  exact isGreatestMechanism_lineThreeColorMech n hε hc0 hm₀'

/-- Transfer theorem: `lineThreeColorMechOn` is the unique optimal $\varepsilon$-DP mechanism on
`(SimpleGraph.pathGraph n, linePref n c)` with boundary `m₀`. -/
theorem isOptimalMechanism_lineThreeColorMechOn {V : Type*} [Fintype V] (n : ℕ) [NeZero n]
    (hcard : Fintype.card V = 3) (c : Rainbow V) {ε : ℝ} {m₀ : V → ℝ}
    (hε : 0 < ε) (hc0 : 0 < m₀ (c ⟨0, by omega⟩)) (hm₀ : IsProbDist m₀) :
    IsOptimalMechanism (SimpleGraph.pathGraph n) (linePref n c) ε
      (fun M ↦ HasLineBoundary n M m₀) (lineThreeColorMechOn n hcard c ε m₀) :=
  (isGreatestMechanism_lineThreeColorMechOn n hcard c hε hc0 hm₀).isOptimalMechanism

/-- Transfer theorem for optimality: for any three-element output space `V` and arbitrary rainbow
`c : Rainbow V`, any optimal $\varepsilon$-DP mechanism on `(SimpleGraph.pathGraph n, linePref n c)`
with boundary `m₀` ($\varepsilon > 0$, $m_0(c_0) > 0$) agrees with `bStar`, `rStar`, and `gStar`
on `(c 0, c 1, c 2)`. -/
theorem optimal_line_threeColor_transfer {V : Type*} [Fintype V] (n : ℕ) [NeZero n]
    (hcard : Fintype.card V = 3) (c : Rainbow V) {ε : ℝ} {m₀ : V → ℝ}
    (hε : 0 < ε) (hc0 : 0 < m₀ (c ⟨0, by omega⟩)) {M : Fin n → V → ℝ}
    (hopt : IsOptimalMechanism (SimpleGraph.pathGraph n) (linePref n c) ε
      (fun M' ↦ HasLineBoundary n M' m₀) M) :
    (∀ i : Fin n, M i (c ⟨0, by omega⟩) = bStar ε (m₀ (c ⟨0, by omega⟩)) i.1) ∧
      (∀ i : Fin n, M i (c ⟨1, by omega⟩) =
        rStar ε (m₀ (c ⟨0, by omega⟩)) (m₀ (c ⟨1, by omega⟩)) i.1) ∧
      (∀ i : Fin n, M i (c ⟨2, by omega⟩) =
        gStar ε (m₀ (c ⟨0, by omega⟩)) (m₀ (c ⟨1, by omega⟩)) i.1) := by
  have hm₀ := isProbDist_of_optimal_boundary hopt
  have hMeq := hopt.eq_of_isGreatestMechanism
    (isGreatestMechanism_lineThreeColorMechOn n hcard c hε hc0 hm₀)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hMeq, lineThreeColorMechOn, ← color3Equiv_blue hcard c, Equiv.symm_apply_apply]; rfl
  · rw [hMeq, lineThreeColorMechOn, ← color3Equiv_red hcard c, Equiv.symm_apply_apply]; rfl
  · rw [hMeq, lineThreeColorMechOn, ← color3Equiv_green hcard c, Equiv.symm_apply_apply]; rfl

end DegenerateCasesAndTransfer

end Papers.arxiv_2202_03974
