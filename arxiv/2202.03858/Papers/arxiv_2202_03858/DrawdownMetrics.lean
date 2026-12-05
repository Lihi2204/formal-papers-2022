module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Han Hsieh, "On Solving Robust
   Log-Optimal Portfolio: A Supporting Hyperplane Approximation Approach", arXiv:2202.03858,
   https://arxiv.org/abs/2202.03858, DOI: https://doi.org/10.1016/j.ejor.2023.09.040. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03858.ExpectedLogGrowth

/-!
# Maximum Percentage Drawdown and Expected Logarithmic Drawdown Identity

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
multi-period maximum percentage drawdown $d_K^*$, complementary drawdown $D_K = 1 - d_K^*$,
pathwise and expected logarithmic complementary drawdown identities, and outer-relaxation soundness
from Section 5 and Section 6.2 of Chung-Han Hsieh, *On Solving Robust Log-Optimal Portfolio: A
Supporting Hyperplane Approximation Approach* (`arXiv:2202.03858v1`,
`main.tex`).

## Main declarations

- `drawdownPairs`, `maxPercentageDrawdown`, `complementaryDrawdown`,
  `maxPercentageDrawdown_le_iff_complementaryDrawdown_ge`, `complementaryDrawdown_eq_inf_ratio`,
  `complementaryDrawdown_pos`, `log_complementaryDrawdown_accountValue_eq`,
  `maxPercentageDrawdown_accountValue_zero_weight`,
  `complementaryDrawdown_accountValue_zero_weight`,
  `log_complementaryDrawdown_accountValue_zero_weight`.
- `pathLogDrawdownSum`, `log_complementaryDrawdown_eq_pathLogDrawdownSum`,
  `concaveOn_pathLogDrawdownSum`, `abs_pathLogDrawdownSum_sub_le`,
  `continuousOn_pathLogDrawdownSum`, `integrable_pathLogDrawdownSum`,
  `integrable_log_complementaryDrawdown`, `expected_log_complementaryDrawdown_eq`,
  `samplePath_expected_log_complementaryDrawdown_eq`,
  `log_one_sub_le_expected_log_complementaryDrawdown`.

## Source correspondence

- `main.tex` (`arXiv:2202.03858v1`):
  - Section 5 (`lines 1634–1638`) and Section 6.2 (,
    , `lines 1837–1898`): `maxPercentageDrawdown`,
    `complementaryDrawdown`, `log_complementaryDrawdown_accountValue_eq`, `pathLogDrawdownSum`,
    `concaveOn_pathLogDrawdownSum`, `expected_log_complementaryDrawdown_eq`,
    `log_one_sub_le_expected_log_complementaryDrawdown`.
-/

open MeasureTheory Set
open scoped Topology

@[expose] public section

namespace Papers.arxiv_2202_03858

/-! ### 1. Maximum Percentage Drawdown and Complementary Drawdown -/

/-- Ordered pairs `(ℓ, k)` in `Fin (N + 1) × Fin (N + 1)` with `ℓ < k` indexing multi-period
drawdown intervals up to horizon `N`. -/
def drawdownPairs (N : ℕ) : Finset (Fin (N + 1) × Fin (N + 1)) :=
  Finset.univ.filter (fun p ↦ p.1 < p.2)

theorem drawdownPairs_def (N : ℕ) :
    drawdownPairs N = Finset.univ.filter (fun p ↦ p.1 < p.2) := rfl

@[simp, grind =]
theorem mem_drawdownPairs_iff {N : ℕ} {p : Fin (N + 1) × Fin (N + 1)} :
    p ∈ drawdownPairs N ↔ p.1 < p.2 := by simp [drawdownPairs_def]

/-- For any positive trading horizon `0 < N`, `drawdownPairs N` is nonempty. -/
theorem drawdownPairs_nonempty {N : ℕ} (hN : 0 < N) : (drawdownPairs N).Nonempty :=
  ⟨(0, Fin.last N), mem_drawdownPairs_iff.mpr (Fin.lt_def.mpr hN)⟩

/-- Maximum percentage drawdown `max_{0 ≤ ℓ < k ≤ N} (V(ℓ) - V(k)) / V(ℓ)` of an account-value
trajectory `V : Fin (N + 1) → ℝ` over horizon `0 < N`. -/
noncomputable def maxPercentageDrawdown {N : ℕ} (hN : 0 < N) (V : Fin (N + 1) → ℝ) : ℝ :=
  (drawdownPairs N).sup' (drawdownPairs_nonempty hN) (fun p ↦ (V p.1 - V p.2) / V p.1)

theorem maxPercentageDrawdown_def {N : ℕ} (hN : 0 < N) (V : Fin (N + 1) → ℝ) :
    maxPercentageDrawdown hN V =
      (drawdownPairs N).sup' (drawdownPairs_nonempty hN) (fun p ↦ (V p.1 - V p.2) / V p.1) := rfl

/-- Every interval percentage drop `(V ℓ - V k) / V ℓ` with `ℓ < k` is bounded above by
`maxPercentageDrawdown hN V`. -/
theorem le_maxPercentageDrawdown {N : ℕ} (hN : 0 < N) (V : Fin (N + 1) → ℝ)
    {ℓ k : Fin (N + 1)} (hℓk : ℓ < k) :
    (V ℓ - V k) / V ℓ ≤ maxPercentageDrawdown hN V := by
  rw [maxPercentageDrawdown_def]
  exact Finset.le_sup' (fun p : Fin (N + 1) × Fin (N + 1) ↦ (V p.1 - V p.2) / V p.1)
    ((mem_drawdownPairs_iff (p := (ℓ, k))).mpr hℓk)

@[simp, grind =]
theorem maxPercentageDrawdown_le_iff {N : ℕ} {hN : 0 < N} {V : Fin (N + 1) → ℝ} {c : ℝ} :
    maxPercentageDrawdown hN V ≤ c ↔
      ∀ ℓ k : Fin (N + 1), ℓ < k → (V ℓ - V k) / V ℓ ≤ c :=
  ⟨fun h _ _ hℓk ↦ (le_maxPercentageDrawdown hN V hℓk).trans h, fun h ↦ by
    rw [maxPercentageDrawdown_def]
    exact Finset.sup'_le _ _ fun p hp ↦ h p.1 p.2 (mem_drawdownPairs_iff.mp hp)⟩

/-- Complementary drawdown `1 - maxPercentageDrawdown hN V` of an account-value trajectory
`V : Fin (N + 1) → ℝ` over horizon `0 < N`. -/
noncomputable def complementaryDrawdown {N : ℕ} (hN : 0 < N) (V : Fin (N + 1) → ℝ) : ℝ :=
  1 - maxPercentageDrawdown hN V

theorem complementaryDrawdown_def {N : ℕ} (hN : 0 < N) (V : Fin (N + 1) → ℝ) :
    complementaryDrawdown hN V = 1 - maxPercentageDrawdown hN V := rfl

/-- Upper-bounding `maxPercentageDrawdown hN V` by `δ` is equivalent to lower-bounding
`complementaryDrawdown hN V` by `1 - δ`. -/
theorem maxPercentageDrawdown_le_iff_complementaryDrawdown_ge {N : ℕ} (hN : 0 < N)
    (V : Fin (N + 1) → ℝ) (δ : ℝ) :
    maxPercentageDrawdown hN V ≤ δ ↔ 1 - δ ≤ complementaryDrawdown hN V := by
  rw [complementaryDrawdown_def]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Along any strictly positive trajectory `0 < V k`, `complementaryDrawdown hN V` equals the
minimum wealth ratio `min_{0 ≤ ℓ < k ≤ N} V(k) / V(ℓ)`. -/
theorem complementaryDrawdown_eq_inf_ratio {N : ℕ} (hN : 0 < N) {V : Fin (N + 1) → ℝ}
    (hV : ∀ k : Fin (N + 1), 0 < V k) :
    complementaryDrawdown hN V =
      (drawdownPairs N).inf' (drawdownPairs_nonempty hN) (fun p ↦ V p.2 / V p.1) := by
  rw [complementaryDrawdown_def, maxPercentageDrawdown_def]
  have hterm : ∀ p : Fin (N + 1) × Fin (N + 1),
      1 - (V p.1 - V p.2) / V p.1 = V p.2 / V p.1 := fun p ↦ by
    field_simp [(hV p.1).ne']; ring
  refine le_antisymm (Finset.le_inf' _ _ fun p hp ↦ ?_) ?_
  · have hle := Finset.le_sup' (fun q : Fin (N + 1) × Fin (N + 1) ↦ (V q.1 - V q.2) / V q.1) hp
    linarith [hterm p]
  · suffices hsup : (drawdownPairs N).sup' (drawdownPairs_nonempty hN)
        (fun p ↦ (V p.1 - V p.2) / V p.1) ≤
        1 - (drawdownPairs N).inf' (drawdownPairs_nonempty hN) (fun p ↦ V p.2 / V p.1) by linarith
    refine Finset.sup'_le _ _ fun p hp ↦ ?_
    have hle := Finset.inf'_le (fun q : Fin (N + 1) × Fin (N + 1) ↦ V q.2 / V q.1) hp
    linarith [hterm p]

/-- Along any strictly positive trajectory `0 < V k`, `complementaryDrawdown hN V` is strictly
positive. -/
theorem complementaryDrawdown_pos {N : ℕ} (hN : 0 < N) {V : Fin (N + 1) → ℝ}
    (hV : ∀ k : Fin (N + 1), 0 < V k) :
    0 < complementaryDrawdown hN V := by
  rw [complementaryDrawdown_eq_inf_ratio hN hV, Finset.lt_inf'_iff]
  exact fun p _ ↦ div_pos (hV p.2) (hV p.1)

private lemma log_finset_inf'_eq {α : Type*} {s : Finset α} (hne : s.Nonempty) {f : α → ℝ}
    (hf : ∀ a ∈ s, 0 < f a) :
    Real.log (s.inf' hne f) = s.inf' hne (fun a ↦ Real.log (f a)) := by
  rcases Finset.exists_mem_eq_inf' hne f with ⟨a₀, ha₀, heq⟩
  rw [heq]
  refine le_antisymm ?_ (Finset.inf'_le (fun a ↦ Real.log (f a)) ha₀)
  exact Finset.le_inf' _ _ fun a ha ↦ Real.log_le_log (hf a₀ ha₀) (heq ▸ Finset.inf'_le f ha)

/-- Pathwise logarithmic complementary drawdown identity for zero-cost constant-weight account
trajectories: when `0 < v₀` and all per-period gross returns up to `N` are strictly positive,
`log D_K = min_{0 ≤ ℓ < k ≤ N} ∑_{i = ℓ}^{k - 1} log (1 + K^T X(i))`. -/
theorem log_complementaryDrawdown_accountValue_eq {n N : ℕ} (hN : 0 < N) {v₀ : ℝ} (hv₀ : 0 < v₀)
    (K : Fin n → ℝ) (X : ℕ → Fin n → ℝ)
    (hstep : ∀ i < N, 0 < 1 + ∑ a, K a * X i a) :
    Real.log (complementaryDrawdown hN (fun k : Fin (N + 1) ↦ accountValue 0 K v₀ X k)) =
      (drawdownPairs N).inf' (drawdownPairs_nonempty hN)
        (fun p ↦ ∑ i ∈ Finset.Ico (p.1 : ℕ) (p.2 : ℕ), Real.log (1 + ∑ a, K a * X i a)) := by
  let g : ℕ → ℝ := fun i ↦ 1 + ∑ a, K a * X i a
  have hV_pos : ∀ k : Fin (N + 1), 0 < accountValue 0 K v₀ X k := fun k ↦ by
    rw [accountValue_zero_cost_eq_prod]
    exact mul_pos (Finset.prod_pos fun i hi ↦
      hstep i ((Finset.mem_range.mp hi).trans_le (Nat.lt_succ_iff.mp k.isLt))) hv₀
  rw [complementaryDrawdown_eq_inf_ratio hN hV_pos]
  have hratio : ∀ p ∈ drawdownPairs N,
      accountValue 0 K v₀ X p.2 / accountValue 0 K v₀ X p.1 =
        ∏ i ∈ Finset.Ico (p.1 : ℕ) (p.2 : ℕ), g i := fun p hp ↦ by
    have hlt : (p.1 : ℕ) < (p.2 : ℕ) := Fin.lt_def.mp (mem_drawdownPairs_iff.mp hp)
    have hp1_pos : 0 < (∏ i ∈ Finset.range (p.1 : ℕ), g i) * v₀ :=
      accountValue_zero_cost_eq_prod K v₀ X p.1 ▸ hV_pos p.1
    rw [accountValue_zero_cost_eq_prod, accountValue_zero_cost_eq_prod]
    change ((∏ i ∈ Finset.range (p.2 : ℕ), g i) * v₀) /
        ((∏ i ∈ Finset.range (p.1 : ℕ), g i) * v₀) = ∏ i ∈ Finset.Ico (p.1 : ℕ) (p.2 : ℕ), g i
    rw [← Finset.prod_range_mul_prod_Ico g hlt.le, mul_right_comm,
      mul_div_cancel_left₀ _ hp1_pos.ne']
  have hinf_eq : (drawdownPairs N).inf' (drawdownPairs_nonempty hN)
        (fun p ↦ accountValue 0 K v₀ X p.2 / accountValue 0 K v₀ X p.1) =
      (drawdownPairs N).inf' (drawdownPairs_nonempty hN)
        (fun p ↦ ∏ i ∈ Finset.Ico (p.1 : ℕ) (p.2 : ℕ), g i) :=
    Finset.inf'_congr (drawdownPairs_nonempty hN) rfl hratio
  rw [hinf_eq, log_finset_inf'_eq (drawdownPairs_nonempty hN)]
  · refine Finset.inf'_congr (drawdownPairs_nonempty hN) rfl fun p _ ↦ Real.log_prod fun i hi ↦ ?_
    exact (hstep i ((Finset.mem_Ico.mp hi).2.trans_le (Nat.lt_succ_iff.mp p.2.isLt))).ne'
  · exact fun p _ ↦ Finset.prod_pos fun i hi ↦
      hstep i ((Finset.mem_Ico.mp hi).2.trans_le (Nat.lt_succ_iff.mp p.2.isLt))

/-- Under the zero portfolio weight `K = 0`, zero-cost account wealth stays constant at `v₀` and
`maxPercentageDrawdown` vanishes identically. -/
@[simp]
theorem maxPercentageDrawdown_accountValue_zero_weight {n N : ℕ} (hN : 0 < N) (v₀ : ℝ)
    (X : ℕ → Fin n → ℝ) :
    maxPercentageDrawdown hN (fun k : Fin (N + 1) ↦ accountValue 0 (0 : Fin n → ℝ) v₀ X k) = 0 := by
  have hconst : ∀ k : ℕ, accountValue 0 (0 : Fin n → ℝ) v₀ X k = v₀ := fun k ↦ by
    rw [accountValue_zero_cost_eq_prod]; simp
  rw [maxPercentageDrawdown_def]; simp [hconst]

/-- Under the zero portfolio weight `K = 0`, zero-cost `complementaryDrawdown` equals `1`. -/
@[simp]
theorem complementaryDrawdown_accountValue_zero_weight {n N : ℕ} (hN : 0 < N) (v₀ : ℝ)
    (X : ℕ → Fin n → ℝ) :
    complementaryDrawdown hN (fun k : Fin (N + 1) ↦ accountValue 0 (0 : Fin n → ℝ) v₀ X k) = 1 := by
  rw [complementaryDrawdown_def, maxPercentageDrawdown_accountValue_zero_weight, sub_zero]

/-- Under the zero portfolio weight `K = 0`, the logarithmic zero-cost `complementaryDrawdown`
vanishes identically. -/
theorem log_complementaryDrawdown_accountValue_zero_weight {n N : ℕ} (hN : 0 < N) (v₀ : ℝ)
    (X : ℕ → Fin n → ℝ) :
    Real.log (complementaryDrawdown hN
      (fun k : Fin (N + 1) ↦ accountValue 0 (0 : Fin n → ℝ) v₀ X k)) = 0 := by
  rw [complementaryDrawdown_accountValue_zero_weight, Real.log_one]

/-! ### 2. Convex Drawdown Surrogate -/

/-- Pathwise minimum cumulative logarithmic portfolio return
`min_{0 ≤ ℓ < k ≤ N} ∑_{i = ℓ}^{k - 1} log (1 + K^T X(i))` over horizon `0 < N`. -/
noncomputable def pathLogDrawdownSum {n N : ℕ} (hN : 0 < N) (X : ℕ → Fin n → ℝ)
    (K : Fin n → ℝ) : ℝ :=
  (drawdownPairs N).inf' (drawdownPairs_nonempty hN)
    (fun p ↦ ∑ i ∈ Finset.Ico (p.1 : ℕ) (p.2 : ℕ), Real.log (1 + ∑ a, K a * X i a))

theorem pathLogDrawdownSum_def {n N : ℕ} (hN : 0 < N) (X : ℕ → Fin n → ℝ) (K : Fin n → ℝ) :
    pathLogDrawdownSum hN X K =
      (drawdownPairs N).inf' (drawdownPairs_nonempty hN)
        (fun p ↦ ∑ i ∈ Finset.Ico (p.1 : ℕ) (p.2 : ℕ), Real.log (1 + ∑ a, K a * X i a)) := rfl

@[simp, grind =]
theorem pathLogDrawdownSum_zero {n N : ℕ} (hN : 0 < N) (X : ℕ → Fin n → ℝ) :
    pathLogDrawdownSum hN X 0 = 0 := by rw [pathLogDrawdownSum_def]; simp

/-- Reformulation of `log_complementaryDrawdown_accountValue_eq` via `pathLogDrawdownSum`. -/
theorem log_complementaryDrawdown_eq_pathLogDrawdownSum {n N : ℕ} (hN : 0 < N) {v₀ : ℝ}
    (hv₀ : 0 < v₀) (K : Fin n → ℝ) (X : ℕ → Fin n → ℝ)
    (hstep : ∀ i < N, 0 < 1 + ∑ a, K a * X i a) :
    Real.log (complementaryDrawdown hN (fun k : Fin (N + 1) ↦ accountValue 0 K v₀ X k)) =
      pathLogDrawdownSum hN X K :=
  log_complementaryDrawdown_accountValue_eq hN hv₀ K X hstep

private lemma one_add_sum_comb_mul {n : ℕ} (K₁ K₂ v : Fin n → ℝ) {a b : ℝ} (hab : a + b = 1) :
    1 + ∑ c, (a • K₁ + b • K₂) c * v c =
      a * (1 + ∑ c, K₁ c * v c) + b * (1 + ∑ c, K₂ c * v c) := by
  have hsum : ∑ c, (a • K₁ + b • K₂) c * v c =
      a * (∑ c, K₁ c * v c) + b * ∑ c, K₂ c * v c := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hsum]
  calc
    1 + (a * (∑ c, K₁ c * v c) + b * ∑ c, K₂ c * v c)
        = (a + b) + (a * (∑ c, K₁ c * v c) + b * ∑ c, K₂ c * v c) := by rw [hab]
    _ = a * (1 + ∑ c, K₁ c * v c) + b * (1 + ∑ c, K₂ c * v c) := by ring

/-- Pathwise concavity of `K ↦ pathLogDrawdownSum hN X K` on any convex portfolio set `S` whose
elements maintain strictly positive gross returns across stages `0 ≤ i < N`. -/
theorem concaveOn_pathLogDrawdownSum {n N : ℕ} (hN : 0 < N) (X : ℕ → Fin n → ℝ)
    {S : Set (Fin n → ℝ)} (hSconv : Convex ℝ S)
    (hsolv : ∀ K ∈ S, ∀ i < N, 0 < 1 + ∑ a, K a * X i a) :
    ConcaveOn ℝ S (pathLogDrawdownSum hN X) := by
  refine ⟨hSconv, fun K₁ hK₁ K₂ hK₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; rw [pathLogDrawdownSum_def]
  refine Finset.le_inf' _ _ fun p hp ↦ ?_
  have hp2_le : (p.2 : ℕ) ≤ N := Nat.lt_succ_iff.mp p.2.isLt
  have hlin_le : a * pathLogDrawdownSum hN X K₁ + b * pathLogDrawdownSum hN X K₂ ≤
      ∑ i ∈ Finset.Ico (p.1 : ℕ) (p.2 : ℕ),
        (a * Real.log (1 + ∑ c, K₁ c * X i c) + b * Real.log (1 + ∑ c, K₂ c * X i c)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (Finset.inf'_le _ hp) ha)
      (mul_le_mul_of_nonneg_left (Finset.inf'_le _ hp) hb)
  refine hlin_le.trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hi_lt : i < N := (Finset.mem_Ico.mp hi).2.trans_le hp2_le
  rw [one_add_sum_comb_mul K₁ K₂ (X i) hab]
  simpa only [smul_eq_mul] using
    strictConcaveOn_log_Ioi.concaveOn.2 (hsolv K₁ hK₁ i hi_lt) (hsolv K₂ hK₂ i hi_lt) ha hb hab

private lemma abs_finset_inf'_sub_le {α : Type*} {s : Finset α} (hne : s.Nonempty)
    {f₁ f₂ : α → ℝ} {B : ℝ} (hB : ∀ a ∈ s, |f₁ a - f₂ a| ≤ B) :
    |s.inf' hne f₁ - s.inf' hne f₂| ≤ B := by
  rw [abs_sub_le_iff]; refine ⟨?_, ?_⟩
  · suffices h : s.inf' hne f₁ - B ≤ s.inf' hne f₂ by linarith
    exact Finset.le_inf' _ _ fun a ha ↦ by
      linarith [Finset.inf'_le f₁ ha, (abs_sub_le_iff.mp (hB a ha)).1]
  · suffices h : s.inf' hne f₂ - B ≤ s.inf' hne f₁ by linarith
    exact Finset.le_inf' _ _ fun a ha ↦ by
      linarith [Finset.inf'_le f₂ ha, (abs_sub_le_iff.mp (hB a ha)).2]

/-- Uniform pathwise difference bound on `pathLogDrawdownSum` for any trajectory `X` supported on
scenarios `Set.range x` over stages `0 ≤ i < N`. -/
theorem abs_pathLogDrawdownSum_sub_le {m n N : ℕ} (hN : 0 < N) {x : Fin m → Fin n → ℝ}
    {X : ℕ → Fin n → ℝ} (hX_supp : ∀ i < N, X i ∈ Set.range x) (K₁ K₂ : Fin n → ℝ) :
    |pathLogDrawdownSum hN X K₁ - pathLogDrawdownSum hN X K₂| ≤
      (N : ℝ) * ∑ j : Fin m, |scenarioLogReturn x K₁ j - scenarioLogReturn x K₂ j| := by
  let M : ℝ := ∑ j : Fin m, |scenarioLogReturn x K₁ j - scenarioLogReturn x K₂ j|
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [pathLogDrawdownSum_def, pathLogDrawdownSum_def]
  refine abs_finset_inf'_sub_le (drawdownPairs_nonempty hN) fun p _ ↦ ?_
  have hp2_le : (p.2 : ℕ) ≤ N := Nat.lt_succ_iff.mp p.2.isLt
  have hstep : ∀ i ∈ Finset.Ico (p.1 : ℕ) (p.2 : ℕ),
      |Real.log (1 + ∑ a, K₁ a * X i a) - Real.log (1 + ∑ a, K₂ a * X i a)| ≤ M := by
    intro i hi
    rcases hX_supp i ((Finset.mem_Ico.mp hi).2.trans_le hp2_le) with ⟨j, hj⟩
    rw [← hj, ← scenarioLogReturn_def, ← scenarioLogReturn_def]
    exact Finset.single_le_sum
      (fun j' _ ↦ abs_nonneg (scenarioLogReturn x K₁ j' - scenarioLogReturn x K₂ j'))
      (Finset.mem_univ j)
  have hcard_le : ((Finset.Ico (p.1 : ℕ) (p.2 : ℕ)).card : ℝ) ≤ N := by
    exact_mod_cast (Nat.card_Ico (p.1 : ℕ) (p.2 : ℕ) ▸
      (Nat.sub_le (p.2 : ℕ) (p.1 : ℕ)).trans hp2_le)
  calc
    |(∑ i ∈ Finset.Ico (p.1 : ℕ) (p.2 : ℕ), Real.log (1 + ∑ a, K₁ a * X i a)) -
        ∑ i ∈ Finset.Ico (p.1 : ℕ) (p.2 : ℕ), Real.log (1 + ∑ a, K₂ a * X i a)|
        = |∑ i ∈ Finset.Ico (p.1 : ℕ) (p.2 : ℕ),
            (Real.log (1 + ∑ a, K₁ a * X i a) - Real.log (1 + ∑ a, K₂ a * X i a))| := by
          rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i ∈ Finset.Ico (p.1 : ℕ) (p.2 : ℕ),
          |Real.log (1 + ∑ a, K₁ a * X i a) - Real.log (1 + ∑ a, K₂ a * X i a)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.Ico (p.1 : ℕ) (p.2 : ℕ), M := Finset.sum_le_sum hstep
    _ = ((Finset.Ico (p.1 : ℕ) (p.2 : ℕ)).card : ℝ) * M := by simp
    _ ≤ (N : ℝ) * M := mul_le_mul_of_nonneg_right hcard_le hM_nonneg

private lemma continuousOn_finset_inf' {X₀ α : Type*} [TopologicalSpace X₀] {S : Set X₀}
    {s : Finset α} (hne : s.Nonempty) {f : α → X₀ → ℝ} (hf : ∀ a ∈ s, ContinuousOn (f a) S) :
    ContinuousOn (fun x ↦ s.inf' hne (fun a ↦ f a x)) S := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a => exact hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
      simp_rw [Finset.inf'_cons ht]
      exact (hf a (Finset.mem_cons_self a t)).inf
        (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

/-- Continuity of `pathLogDrawdownSum hN X` on any portfolio set `S` whose elements maintain
strictly positive gross returns across stages `0 ≤ i < N`. -/
theorem continuousOn_pathLogDrawdownSum {n N : ℕ} (hN : 0 < N) (X : ℕ → Fin n → ℝ)
    {S : Set (Fin n → ℝ)} (hsolv : ∀ K ∈ S, ∀ i < N, 0 < 1 + ∑ a, K a * X i a) :
    ContinuousOn (pathLogDrawdownSum hN X) S := by
  refine continuousOn_finset_inf' (drawdownPairs_nonempty hN) fun p _ ↦ ?_
  have hp2_le : (p.2 : ℕ) ≤ N := Nat.lt_succ_iff.mp p.2.isLt
  refine continuousOn_finsetSum _ fun i hi K hK ↦ ?_
  have hi_lt : i < N := (Finset.mem_Ico.mp hi).2.trans_le hp2_le
  have haff : Continuous (fun K' : Fin n → ℝ ↦ 1 + ∑ a, K' a * X i a) :=
    continuous_const.add
      (continuous_finsetSum _ fun a _ ↦ (continuous_apply a).mul continuous_const)
  exact ((Real.continuousAt_log (hsolv K hK i hi_lt).ne').comp_of_eq
    haff.continuousAt rfl).continuousWithinAt

private lemma measurable_finset_inf' {Ω α : Type*} [MeasurableSpace Ω] {s : Finset α}
    (hne : s.Nonempty) {f : α → Ω → ℝ} (hf : ∀ a ∈ s, Measurable (f a)) :
    Measurable (fun ω ↦ s.inf' hne (fun a ↦ f a ω)) := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a => exact hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
      simp_rw [Finset.inf'_cons ht]
      exact (hf a (Finset.mem_cons_self a t)).inf
        (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma measurable_pathLogDrawdownSum {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ}
    (hN : 0 < N) {X : ℕ → Ω → Fin n → ℝ} (hX_meas : ∀ i < N, Measurable (X i)) (K : Fin n → ℝ) :
    Measurable (fun ω ↦ pathLogDrawdownSum hN (fun t ↦ X t ω) K) := by
  refine measurable_finset_inf' (drawdownPairs_nonempty hN) fun p _ ↦ ?_
  refine Finset.measurable_sum _ fun i hi ↦ ?_
  have hi_lt : i < N := (Finset.mem_Ico.mp hi).2.trans_le (Nat.lt_succ_iff.mp p.2.isLt)
  exact Real.measurable_log.comp (measurable_const.add (Finset.measurable_sum _ fun a _ ↦
    measurable_const.mul ((measurable_pi_iff.mp (hX_meas i hi_lt)) a)))

/-- Automatic Bochner integrability of `ω ↦ pathLogDrawdownSum hN (fun t ↦ X t ω) K` on any
probability space `(Ω, μ)` for measurable finite-scenario return processes `X` supported on
`Set.range x`. -/
theorem integrable_pathLogDrawdownSum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m n N : ℕ} (hN : 0 < N)
    {x : Fin m → Fin n → ℝ} {X : ℕ → Ω → Fin n → ℝ}
    (hX_meas : ∀ i < N, Measurable (X i)) (hX_supp : ∀ i < N, ∀ ω, X i ω ∈ Set.range x)
    (K : Fin n → ℝ) : Integrable (fun ω ↦ pathLogDrawdownSum hN (fun t ↦ X t ω) K) μ := by
  refine (integrable_const ((N : ℝ) * ∑ j : Fin m, |scenarioLogReturn x K j|)).mono'
    (measurable_pathLogDrawdownSum hN hX_meas K).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  simpa using abs_pathLogDrawdownSum_sub_le hN (fun i hi ↦ hX_supp i hi ω) K 0

private lemma path_solv_of_supp {Ω : Type*} {m n N : ℕ} {x : Fin m → Fin n → ℝ}
    {X : ℕ → Ω → Fin n → ℝ} {K : Fin n → ℝ} (hX_supp : ∀ i < N, ∀ ω, X i ω ∈ Set.range x)
    (hK : ∀ j : Fin m, 0 < 1 + ∑ a, K a * x j a) (ω : Ω) {i : ℕ} (hi : i < N) :
    0 < 1 + ∑ a, K a * X i ω a := by
  rcases hX_supp i hi ω with ⟨j, hj⟩; rw [← hj]; exact hK j

/-- Automatic Bochner integrability of `ω ↦ log (complementaryDrawdown ...)` on any probability
space `(Ω, μ)` for measurable finite-scenario return processes `X` supported on `Set.range x`
when `0 < v₀` and `K` is strictly solvent across all scenarios `j : Fin m`. -/
theorem integrable_log_complementaryDrawdown {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m n N : ℕ} (hN : 0 < N) {v₀ : ℝ} (hv₀ : 0 < v₀)
    {x : Fin m → Fin n → ℝ} {X : ℕ → Ω → Fin n → ℝ} {K : Fin n → ℝ}
    (hX_meas : ∀ i < N, Measurable (X i))
    (hX_supp : ∀ i < N, ∀ ω, X i ω ∈ Set.range x)
    (hK : ∀ j : Fin m, 0 < 1 + ∑ a, K a * x j a) :
    Integrable (fun ω ↦ Real.log (complementaryDrawdown hN
      (fun k : Fin (N + 1) ↦ accountValue 0 K v₀ (fun t ↦ X t ω) k))) μ := by
  have heq : (fun ω ↦ Real.log (complementaryDrawdown hN
        (fun k : Fin (N + 1) ↦ accountValue 0 K v₀ (fun t ↦ X t ω) k))) =
      fun ω ↦ pathLogDrawdownSum hN (fun t ↦ X t ω) K :=
    funext fun ω ↦ log_complementaryDrawdown_eq_pathLogDrawdownSum hN hv₀ K (fun t ↦ X t ω)
      fun _ hi ↦ path_solv_of_supp hX_supp hK ω hi
  rw [heq]; exact integrable_pathLogDrawdownSum μ hN hX_meas hX_supp K

/-- Expected logarithmic complementary drawdown identity on a general measure space `(Ω, μ)`:
for `0 < N`, `0 < v₀`, any finite-scenario process `X` supported on `Set.range x`, and any weight
vector `K` strictly solvent across all scenarios `j`, `∫ log D_K dμ` equals
`∫ pathLogDrawdownSum hN (fun t ↦ X t ω) K dμ`. -/
theorem expected_log_complementaryDrawdown_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {m n N : ℕ} (hN : 0 < N) {v₀ : ℝ} (hv₀ : 0 < v₀)
    {x : Fin m → Fin n → ℝ} {X : ℕ → Ω → Fin n → ℝ} {K : Fin n → ℝ}
    (hX_supp : ∀ i < N, ∀ ω, X i ω ∈ Set.range x)
    (hK : ∀ j : Fin m, 0 < 1 + ∑ a, K a * x j a) :
    (∫ ω, Real.log (complementaryDrawdown hN
        (fun k : Fin (N + 1) ↦ accountValue 0 K v₀ (fun t ↦ X t ω) k)) ∂μ) =
      ∫ ω, pathLogDrawdownSum hN (fun t ↦ X t ω) K ∂μ :=
  congrArg (fun f : Ω → ℝ ↦ ∫ ω, f ω ∂μ) (funext fun ω ↦
    log_complementaryDrawdown_eq_pathLogDrawdownSum hN hv₀ K (fun t ↦ X t ω)
      fun _ hi ↦ path_solv_of_supp hX_supp hK ω hi)

/-- Discrete sample-path expected logarithmic complementary drawdown identity over `Fin N → Fin m`
weighted by product probabilities `∏ t : Fin N, p (ω t)`. -/
theorem samplePath_expected_log_complementaryDrawdown_eq {m n N : ℕ} (hN : 0 < N) {v₀ : ℝ}
    (hv₀ : 0 < v₀) (x : Fin m → Fin n → ℝ) (p : Fin m → ℝ) {K : Fin n → ℝ}
    (hK : ∀ j : Fin m, 0 < 1 + ∑ a, K a * x j a) :
    ∑ ω : Fin N → Fin m,
        (∏ t : Fin N, p (ω t)) *
          Real.log (complementaryDrawdown hN
            (fun k : Fin (N + 1) ↦ accountValue 0 K v₀ (samplePathReturns x ω) k)) =
      ∑ ω : Fin N → Fin m,
        (∏ t : Fin N, p (ω t)) * pathLogDrawdownSum hN (samplePathReturns x ω) K := by
  refine Finset.sum_congr rfl fun ω _ ↦ congrArg ((∏ t : Fin N, p (ω t)) * ·) ?_
  exact log_complementaryDrawdown_eq_pathLogDrawdownSum hN hv₀ K (samplePathReturns x ω)
    fun i hi ↦ by rw [samplePathReturns_of_lt x ω hi]; exact hK (ω ⟨i, hi⟩)

/-- Outer-relaxation soundness of the expected logarithmic drawdown surrogate: if `δ ∈ (0, 1)` and
`maxPercentageDrawdown ≤ δ` holds `μ`-almost everywhere on `(Ω, μ)`, then
`log (1 - δ) ≤ ∫ log D_K dμ`. -/
theorem log_one_sub_le_expected_log_complementaryDrawdown {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m n N : ℕ} (hN : 0 < N) {v₀ : ℝ} (hv₀ : 0 < v₀)
    {x : Fin m → Fin n → ℝ} {X : ℕ → Ω → Fin n → ℝ} {K : Fin n → ℝ} {δ : ℝ}
    (hX_meas : ∀ i < N, Measurable (X i))
    (hX_supp : ∀ i < N, ∀ ω, X i ω ∈ Set.range x)
    (hK : ∀ j : Fin m, 0 < 1 + ∑ a, K a * x j a)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hae : ∀ᵐ ω ∂μ, maxPercentageDrawdown hN
      (fun k : Fin (N + 1) ↦ accountValue 0 K v₀ (fun t ↦ X t ω) k) ≤ δ) :
    Real.log (1 - δ) ≤
      ∫ ω, Real.log (complementaryDrawdown hN
        (fun k : Fin (N + 1) ↦ accountValue 0 K v₀ (fun t ↦ X t ω) k)) ∂μ := by
  have hae_log : ∀ᵐ ω ∂μ, Real.log (1 - δ) ≤
      Real.log (complementaryDrawdown hN
        (fun k : Fin (N + 1) ↦ accountValue 0 K v₀ (fun t ↦ X t ω) k)) :=
    hae.mono fun ω hω ↦ Real.log_le_log (sub_pos.mpr hδ.2)
      ((maxPercentageDrawdown_le_iff_complementaryDrawdown_ge hN _ δ).mp hω)
  simpa [integral_const] using integral_mono_ae (integrable_const (Real.log (1 - δ)))
    (integrable_log_complementaryDrawdown μ hN hv₀ hX_meas hX_supp hK) hae_log

end Papers.arxiv_2202_03858
