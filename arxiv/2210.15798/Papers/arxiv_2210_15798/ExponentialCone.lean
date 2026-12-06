module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruigang Wang, Armaghan Zafar, Ian R.
   Manchester, "Model Predictive Control of Spreading Processes via Sparse Resource Allocation",
   arXiv:2210.15798v1, https://arxiv.org/abs/2210.15798. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.Conic.ExponentialCone
public import Papers.arxiv_2210_15798.Model

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Cone Programming Reformulations

Formalization of Section III-C (`theory.tex:97-144`) of Wang, Zafar, and Manchester
(`arXiv:2210.15798v1`), establishing the logarithmic change-of-variables equivalence between the
dynamic-programming relaxed OCP (Eq. (12)) and the exponential cone program (Eqs. (19a)--(19c)),
and the exponential cone program (Eqs. (20a)--(20b)) for `\Gamma_M`.

## Main declarations
- `logSumExp_le_zero_iff_exists_expCone`, `bellman_logSumExp_iff_expCone`: exponential cone
  epigraph characterizations of log-sum-exp constraints via `ProperCone.exponentialCone`.
- `IsEcpFeasible`, `IsEcpOptimal`: exponential cone program Eqs. (19a)--(19c).
- `relaxedOcp_to_ecp_feasible`, `ecp_to_relaxedOcp_feasible`, `ecp_optimal_iff_relaxedOcp_optimal`,
  `ecp_feasible_expCone_form`: equivalence between Eqs. (19a)--(19c), Eq. (12), and explicit
  `ProperCone.exponentialCone` membership constraints.
- `IsGammaMEcpFeasible`, `gammaMEcp_box_iff_admissible`, `gammaMEcp_mem_stabilizingSet`,
  `exists_isGammaMEcpFeasible_of_mem_stabilizingSet`, `gammaMEcp_feasible_expCone_form`:
  feasibility, conic representation, and invariance of `\mathcal{A}` for the `\Gamma_M` exponential
  cone program.

## Source correspondence
- `theory.tex`.

## Formalization Notes
- The ECP equivalences (`relaxedOcp_to_ecp_feasible`, `ecp_to_relaxedOcp_feasible`,
  `ecp_optimal_iff_relaxedOcp_optimal`) include the strict step-capacity guard
  `h * Δ_bar j < 1` so that `\log(\alpha(1 - h \overline{\Delta}_j))` in Eq. (19b)
  (`theory.tex:115, 122`) is finite rather than hitting `Real.log 0 = 0`, and restrict the
  off-diagonal sum in `IsEcpFeasible` and `IsGammaMEcpFeasible` explicitly to `(i, j) ∈ E`.
-/

public section

namespace Papers.arxiv_2210_15798

section ExponentialConeCharacterization

private lemma expTriple_one_mem_iff_exp_le {a z : ℝ} :
    ProperCone.expTriple a 1 z ∈ ProperCone.exponentialCone ↔ Real.exp a ≤ z := by
  rw [ProperCone.expTriple_mem_exponentialCone_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h0, _⟩)
    · simpa using h
    · exact absurd h0 one_ne_zero
  · intro h; exact Or.inl ⟨zero_lt_one, by simpa using h⟩

private lemma ite_classical_eq {α : Type*} (p : Prop) [d : Decidable p] (x y : α) :
    @ite _ p (Classical.propDecidable p) x y = @ite _ p d x y := by congr 1

private lemma sum_ite_exp_nonneg {ι : Type*} [Fintype ι] (p : ι → Prop) (f : ι → ℝ) :
    0 ≤ ∑ i : ι, @ite _ (p i) (Classical.propDecidable _) (Real.exp (f i)) 0 := by
  classical
  exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity

private lemma exp_sub_log_add_log_sub {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.exp (Real.log a - Real.log b + Real.log c - d) = a * c * Real.exp (-d) / b := by
  rw [sub_eq_add_neg, Real.exp_add, sub_eq_add_neg, Real.exp_add, Real.exp_add,
    Real.exp_log ha, Real.exp_neg, Real.exp_log hb, Real.exp_log hc]; ring

private lemma le_exp_neg_mul_of_le_log {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : u ≤ Real.log (b / a)) : a ≤ Real.exp (-u) * b := by
  have hexp : a / b ≤ Real.exp (-u) := by
    rw [Real.exp_neg, ← inv_div]
    exact inv_anti₀ (Real.exp_pos _) ((Real.le_log_iff_exp_le (div_pos hb ha)).mp hu)
  calc a = (a / b) * b := by field_simp [hb.ne']
    _ ≤ Real.exp (-u) * b := mul_le_mul_of_nonneg_right hexp hb.le

private lemma le_log_div_of_le_exp_neg_mul {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hle : a ≤ Real.exp (-u) * b) : u ≤ Real.log (b / a) := by
  rw [Real.le_log_iff_exp_le (div_pos hb ha), le_div_iff₀ ha,
    ← mul_le_mul_iff_of_pos_left (Real.exp_pos (-u))]
  have hmul : Real.exp (-u) * (Real.exp u * a) = a := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rwa [hmul]

private lemma adm_β_pos {ι : Type*} [Fintype ι] {E : Finset (ι × ι)} {h : ℝ}
    {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {β : ι → ι → ℝ} {δ : ι → ℝ} (ha : IsAdmissibleRate E β_low β_high δ_low δ_high β δ) :
    ∀ e ∈ E, 0 < β e.1 e.2 := fun e he ↦ lt_of_lt_of_le (hb.2.1 e he).1 (ha.1 e he).1

private lemma adm_δ_lt {ι : Type*} [Fintype ι] {E : Finset (ι × ι)} {h : ℝ}
    {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {β : ι → ι → ℝ} {δ : ι → ℝ} (ha : IsAdmissibleRate E β_low β_high δ_low δ_high β δ) :
    ∀ i, δ i < Δ_bar i := fun i ↦ lt_of_le_of_lt (ha.2.2 i).2 (hb.2.2.2.1 i).2.2.1

private lemma sum_exp_log_add_sub_eq_div {ι : Type*} [Fintype ι] {ε r : ℝ} (hε : 0 < ε)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (y₀ : ι → ℝ) :
    (∑ i : ι, Real.exp (Real.log (x i + ε) + y₀ i - r)) =
      (∑ i : ι, Real.exp (y₀ i) * (x i + ε)) / Real.exp r := by
  rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_neg,
    Real.exp_log (add_pos_of_nonneg_of_pos (hx i) hε)]; ring

/-- On a nonempty finite set `s`, `s.logSumExp f ≤ 0` holds if and only if there exist slack
variables `z i` with `ProperCone.expTriple (f i) 1 (z i) ∈ ProperCone.exponentialCone` and
`∑ i ∈ s, z i ≤ 1`. -/
theorem logSumExp_le_zero_iff_exists_expCone {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) : s.logSumExp f ≤ 0 ↔ ∃ z : ι → ℝ,
      (∀ i ∈ s, ProperCone.expTriple (f i) 1 (z i) ∈ ProperCone.exponentialCone) ∧
        ∑ i ∈ s, z i ≤ 1 := by
  have hsum_pos : 0 < ∑ i ∈ s, Real.exp (f i) := Finset.sum_pos (fun i _ ↦ Real.exp_pos _) hs
  rw [Finset.logSumExp_def, Real.log_nonpos_iff hsum_pos.le]
  exact ⟨fun hle ↦ ⟨fun i ↦ Real.exp (f i),
      fun i _ ↦ expTriple_one_mem_iff_exp_le.mpr le_rfl, hle⟩,
    fun ⟨z, hz, hsum⟩ ↦
      (Finset.sum_le_sum fun i hi ↦ expTriple_one_mem_iff_exp_le.mp (hz i hi)).trans hsum⟩

/-- Equivalent `ProperCone.exponentialCone` formulation of the Bellman log-sum-exp constraint
Eq. (19b) at node `j` and horizon step `ℓ`. -/
lemma bellman_logSumExp_iff_expCone {ι : Type*} [Fintype ι] (a_col : ι → ℝ)
    (b_diag c_j d_diag : ℝ) :
    Real.log ((∑ i : ι, Real.exp (a_col i)) + Real.exp b_diag + Real.exp c_j + Real.exp d_diag) ≤
        0 ↔
      ∃ (z_col : ι → ℝ) (z_b z_c z_d : ℝ),
        (∀ i : ι, ProperCone.expTriple (a_col i) 1 (z_col i) ∈ ProperCone.exponentialCone) ∧
          ProperCone.expTriple b_diag 1 z_b ∈ ProperCone.exponentialCone ∧
          ProperCone.expTriple c_j 1 z_c ∈ ProperCone.exponentialCone ∧
          ProperCone.expTriple d_diag 1 z_d ∈ ProperCone.exponentialCone ∧
          (∑ i : ι, z_col i) + z_b + z_c + z_d ≤ 1 := by
  have hpos :
      0 < (∑ i : ι, Real.exp (a_col i)) + Real.exp b_diag + Real.exp c_j + Real.exp d_diag := by
    have h1 : 0 ≤ ∑ i : ι, Real.exp (a_col i) := Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le
    linarith [Real.exp_pos b_diag, Real.exp_pos c_j, Real.exp_pos d_diag]
  rw [Real.log_nonpos_iff hpos.le]
  refine ⟨fun hle ↦ ⟨fun i ↦ Real.exp (a_col i), Real.exp b_diag, Real.exp c_j, Real.exp d_diag,
      fun _ ↦ expTriple_one_mem_iff_exp_le.mpr le_rfl, expTriple_one_mem_iff_exp_le.mpr le_rfl,
      expTriple_one_mem_iff_exp_le.mpr le_rfl, expTriple_one_mem_iff_exp_le.mpr le_rfl, hle⟩, ?_⟩
  rintro ⟨z_col, z_b, z_c, z_d, hcol, hb, hc, hd, hsum⟩
  have hcol_le := Finset.univ.sum_le_sum fun i _ ↦ expTriple_one_mem_iff_exp_le.mp (hcol i)
  linarith [expTriple_one_mem_iff_exp_le.mp hb, expTriple_one_mem_iff_exp_le.mp hc,
    expTriple_one_mem_iff_exp_le.mp hd]

private lemma bellman_edge_sum_pos {ι : Type*} [Fintype ι] (p : ι → Prop)
    (a_col : ι → ℝ) (b_diag c_j d_diag : ℝ) :
    0 < (∑ i : ι, @ite _ (p i) (Classical.propDecidable _) (Real.exp (a_col i)) 0) +
      Real.exp b_diag + Real.exp c_j + Real.exp d_diag := by
  have h1 := sum_ite_exp_nonneg p a_col
  linarith [Real.exp_pos b_diag, Real.exp_pos c_j, Real.exp_pos d_diag]

end ExponentialConeCharacterization

section RelaxedOcpEcp

/-- Feasibility predicate for the exponential cone program Eqs. (19a)--(19c)
(`theory.tex:107-122`) in log-objective `r`, log-priority vectors `y`, and step resource matrices
`U`. -/
@[nolint defsWithUnderscore]
def IsEcpFeasible {ι : Type*} [Fintype ι] (E : Finset (ι × ι)) (h : ℝ) (W : ι → ι → ℝ)
    (Δ_bar : ι → ℝ) (β_low : ι → ι → ℝ) (δ_high : ι → ℝ) (c : ι → ℝ) (α ε Γ_bar : ℝ) (L : ℕ)
    (β_prev : ι → ι → ℝ) (δ_prev : ι → ℝ) (x : ι → ℝ)
    (r : ℝ) (y : ℕ → ι → ℝ) (U : ℕ → Matrix ι ι ℝ) : Prop :=
  1 ≤ L ∧ y L = y (L - 1) ∧
  (Finset.univ.logSumExp (fun i : ι ↦ Real.log (x i + ε) + y 0 i - r) ≤ 0) ∧
  (∀ ℓ < L, ∀ j : ι, Real.log
    ((∑ i : ι, @ite _ ((i, j) ∈ E) (Classical.propDecidable _)
        (Real.exp (y (ℓ + 1) i - y ℓ j + Real.log (α * h * β_prev i j) -
          ∑ s ∈ Finset.range (ℓ + 1), U s i j)) 0) +
      Real.exp (y (ℓ + 1) j - y ℓ j + Real.log (α * h * (Δ_bar j - δ_prev j)) -
        ∑ s ∈ Finset.range (ℓ + 1), U s j j) +
      Real.exp (Real.log (c j) - y ℓ j) +
      Real.exp (y (ℓ + 1) j - y ℓ j + Real.log (α * (1 - h * Δ_bar j)))) ≤ 0) ∧
  (∀ ℓ < L, ∀ i j : ι, 0 ≤ U ℓ i j) ∧ (∀ ℓ < L, ∀ i j : ι, i ≠ j → (i, j) ∉ E → U ℓ i j = 0) ∧
  (∀ i j : ι, ∑ ℓ ∈ Finset.range L, U ℓ i j ≤
    resourceAlloc E Δ_bar β_prev δ_prev β_low δ_high i j) ∧
  (∀ ℓ < L, ∑ i : ι, ∑ j : ι, W i j * U ℓ i j ≤ Γ_bar)

/-- Global optimality predicate for `(r_star, y_star, U_star)` in Eqs. (19a)--(19c). -/
@[nolint defsWithUnderscore]
def IsEcpOptimal {ι : Type*} [Fintype ι] (E : Finset (ι × ι)) (h : ℝ) (W : ι → ι → ℝ)
    (Δ_bar : ι → ℝ) (β_low : ι → ι → ℝ) (δ_high : ι → ℝ) (c : ι → ℝ) (α ε Γ_bar : ℝ) (L : ℕ)
    (β_prev : ι → ι → ℝ) (δ_prev : ι → ℝ) (x : ι → ℝ)
    (r_star : ℝ) (y_star : ℕ → ι → ℝ) (U_star : ℕ → Matrix ι ι ℝ) : Prop :=
  IsEcpFeasible E h W Δ_bar β_low δ_high c α ε Γ_bar L β_prev δ_prev x r_star y_star U_star ∧
  ∀ (r : ℝ) (y : ℕ → ι → ℝ) (U : ℕ → Matrix ι ι ℝ),
    IsEcpFeasible E h W Δ_bar β_low δ_high c α ε Γ_bar L β_prev δ_prev x r y U → r_star ≤ r

/-- Reconstructs the rate plan `(β_plan, δ_plan)` from step resource matrices `U` via cumulative
exponential updates `applyResource`. -/
@[nolint defsWithUnderscore]
noncomputable def ratesOfStepResources {ι : Type*} (E : Finset (ι × ι)) (Δ_bar : ι → ℝ)
    (β_prev : ι → ι → ℝ) (δ_prev : ι → ℝ) (U : ℕ → Matrix ι ι ℝ) (ℓ : ℕ) :
    (ι → ι → ℝ) × (ι → ℝ) :=
  applyResource E Δ_bar β_prev δ_prev (∑ s ∈ Finset.range (ℓ + 1), U s)

private lemma ratesOfStepResources_zero {ι : Type*} (E : Finset (ι × ι)) (Δ_bar : ι → ℝ)
    (β_prev : ι → ι → ℝ) (δ_prev : ι → ℝ) (U : ℕ → Matrix ι ι ℝ) :
    ratesOfStepResources E Δ_bar β_prev δ_prev U 0 =
      applyResource E Δ_bar β_prev δ_prev (U 0) := by simp [ratesOfStepResources]

private lemma ratesOfStepResources_succ {ι : Type*} (E : Finset (ι × ι)) (Δ_bar : ι → ℝ)
    (β_prev : ι → ι → ℝ) (δ_prev : ι → ℝ) (U : ℕ → Matrix ι ι ℝ) (m : ℕ) :
    ratesOfStepResources E Δ_bar β_prev δ_prev U (m + 1) =
      let prev := ratesOfStepResources E Δ_bar β_prev δ_prev U m
      applyResource E Δ_bar prev.1 prev.2 (U (m + 1)) := by
  simp only [ratesOfStepResources, Finset.sum_range_succ]
  exact (applyResource_add E Δ_bar β_prev δ_prev _ _).symm

private lemma resourceAlloc_ratesOfStepResources {ι : Type*} [Fintype ι] {E : Finset (ι × ι)}
    {h : ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {L : ℕ} {β_prev : ι → ι → ℝ} {δ_prev : ι → ℝ}
    (hprev : IsAdmissibleRate E β_low β_high δ_low δ_high β_prev δ_prev) {U : ℕ → Matrix ι ι ℝ}
    (hadm : ∀ ℓ < L, IsAdmissibleRate E β_low β_high δ_low δ_high
      (ratesOfStepResources E Δ_bar β_prev δ_prev U ℓ).1
      (ratesOfStepResources E Δ_bar β_prev δ_prev U ℓ).2)
    (hU_off : ∀ ℓ < L, ∀ i j : ι, i ≠ j → (i, j) ∉ E → U ℓ i j = 0) :
    ∀ ℓ < L, resourceAlloc E Δ_bar
      (if ℓ = 0 then β_prev else (ratesOfStepResources E Δ_bar β_prev δ_prev U (ℓ - 1)).1)
      (if ℓ = 0 then δ_prev else (ratesOfStepResources E Δ_bar β_prev δ_prev U (ℓ - 1)).2)
      (ratesOfStepResources E Δ_bar β_prev δ_prev U ℓ).1
      (ratesOfStepResources E Δ_bar β_prev δ_prev U ℓ).2 = U ℓ := by
  classical
  intro ℓ hℓ; cases ℓ with
  | zero =>
    simp only [↓reduceIte, ratesOfStepResources_zero]
    exact resourceAlloc_applyResource E (adm_β_pos hb hprev) (adm_δ_lt hb hprev) (hU_off 0 hℓ)
  | succ m =>
    have hm := hadm m (Nat.lt_of_succ_lt hℓ)
    simp only [Nat.add_sub_cancel, show m + 1 ≠ 0 by omega, ↓reduceIte, ratesOfStepResources_succ]
    exact resourceAlloc_applyResource E (adm_β_pos hb hm) (adm_δ_lt hb hm) (hU_off (m + 1) hℓ)

private lemma mulVec_sysMatrix_applyResource {ι : Type*} [Fintype ι] {E : Finset (ι × ι)}
    (hE : ∀ e ∈ E, e.1 ≠ e.2) (h : ℝ) (Δ_bar : ι → ℝ) (β_prev : ι → ι → ℝ) (δ_prev : ι → ℝ)
    (S : Matrix ι ι ℝ) (p : ι → ℝ) (j : ι) :
    let res := applyResource E Δ_bar β_prev δ_prev S
    ∑ i : ι, p i * sysMatrix E h res.1 res.2 i j =
      (∑ i : ι, @ite _ ((i, j) ∈ E) (Classical.propDecidable _)
          (p i * (h * β_prev i j * Real.exp (-S i j))) 0) +
        p j * (h * (Δ_bar j - δ_prev j) * Real.exp (-S j j)) + p j * (1 - h * Δ_bar j) := by
  classical
  dsimp only; simp only [applyResource_fst, applyResource_snd]; simp_rw [ite_classical_eq]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hjj : (j, j) ∉ E := fun hmem ↦ hE (j, j) hmem rfl
  have hdiag : p j * sysMatrix E h
      (fun r c ↦ if (r, c) ∈ E then β_prev r c * Real.exp (-S r c) else 0)
      (fun r ↦ (1 - Real.exp (-S r r)) * Δ_bar r + Real.exp (-S r r) * δ_prev r) j j =
      p j * (h * (Δ_bar j - δ_prev j) * Real.exp (-S j j)) + p j * (1 - h * Δ_bar j) := by
    simp only [sysMatrix_apply]; simp_rw [ite_classical_eq]; simp only [↓reduceIte]; ring
  have hoff : ∑ i ∈ Finset.univ.erase j, p i * sysMatrix E h
        (fun r c ↦ if (r, c) ∈ E then β_prev r c * Real.exp (-S r c) else 0)
        (fun r ↦ (1 - Real.exp (-S r r)) * Δ_bar r + Real.exp (-S r r) * δ_prev r) i j =
      ∑ i : ι, if (i, j) ∈ E then p i * (h * β_prev i j * Real.exp (-S i j)) else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; simp only [hjj, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    simp only [sysMatrix_apply, hij, ↓reduceIte]; simp_rw [ite_classical_eq]; split_ifs <;> ring
  linarith

private lemma admissible_of_rate_chains {ι : Type*} {E : Finset (ι × ι)}
    {β_low β_high : ι → ι → ℝ} {δ_low δ_high : ι → ℝ} {L : ℕ} {β_prev : ι → ι → ℝ} {δ_prev : ι → ℝ}
    (hprev : IsAdmissibleRate E β_low β_high δ_low δ_high β_prev δ_prev)
    (β_plan : ℕ → ι → ι → ℝ) (δ_plan : ℕ → ι → ℝ)
    (hβ_off : ∀ ℓ < L, ∀ i j, (i, j) ∉ E → β_plan ℓ i j = 0)
    (hβ_chain : ∀ ℓ < L, ∀ e ∈ E,
      (if ℓ = 0 then β_prev e.1 e.2 else β_plan (ℓ - 1) e.1 e.2) ≥ β_plan ℓ e.1 e.2 ∧
        β_plan ℓ e.1 e.2 ≥ β_low e.1 e.2)
    (hδ_chain : ∀ ℓ < L, ∀ i,
      (if ℓ = 0 then δ_prev i else δ_plan (ℓ - 1) i) ≤ δ_plan ℓ i ∧ δ_plan ℓ i ≤ δ_high i) :
    ∀ ℓ < L, IsAdmissibleRate E β_low β_high δ_low δ_high (β_plan ℓ) (δ_plan ℓ) := by
  classical
  intro ℓ hℓ; induction ℓ with
  | zero =>
    refine ⟨fun e he ↦ ?_, hβ_off 0 hℓ, fun i ↦ ?_⟩
    · have h1 := hβ_chain 0 hℓ e he; simp only [↓reduceIte] at h1
      exact ⟨h1.2, le_trans h1.1 (hprev.1 e he).2⟩
    · have h1 := hδ_chain 0 hℓ i; simp only [↓reduceIte] at h1
      exact ⟨le_trans (hprev.2.2 i).1 h1.1, h1.2⟩
  | succ m ih =>
    have ihm := ih (Nat.lt_of_succ_lt hℓ)
    refine ⟨fun e he ↦ ?_, hβ_off (m + 1) hℓ, fun i ↦ ?_⟩
    · have h1 := hβ_chain (m + 1) hℓ e he
      simp only [Nat.add_sub_cancel, show m + 1 ≠ 0 by omega] at h1
      exact ⟨h1.2, le_trans h1.1 (ihm.1 e he).2⟩
    · have h1 := hδ_chain (m + 1) hℓ i
      simp only [Nat.add_sub_cancel, show m + 1 ≠ 0 by omega] at h1
      exact ⟨le_trans (ihm.2.2 i).1 h1.1, h1.2⟩

variable {ι : Type*} [Fintype ι]

private lemma bellman_logSumExp_ident {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar) (hΔ_lt : ∀ j, h * Δ_bar j < 1)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) {α : ℝ} (hα : 0 < α)
    {β_prev : ι → ι → ℝ} {δ_prev : ι → ℝ}
    (hprev : IsAdmissibleRate E β_low β_high δ_low δ_high β_prev δ_prev)
    (S : Matrix ι ι ℝ) {p_curr p_next : ι → ℝ}
    (hp_curr : ∀ i, 0 < p_curr i) (hp_next : ∀ i, 0 < p_next i) (j : ι) :
    let res := applyResource E Δ_bar β_prev δ_prev S
    (∑ i : ι, @ite _ ((i, j) ∈ E) (Classical.propDecidable _)
        (Real.exp (Real.log (p_next i) - Real.log (p_curr j) + Real.log (α * h * β_prev i j) -
          S i j)) 0) +
      Real.exp (Real.log (p_next j) - Real.log (p_curr j) +
        Real.log (α * h * (Δ_bar j - δ_prev j)) - S j j) +
      Real.exp (Real.log (c j) - Real.log (p_curr j)) +
      Real.exp (Real.log (p_next j) - Real.log (p_curr j) + Real.log (α * (1 - h * Δ_bar j))) =
      (c j + α * ∑ i : ι, p_next i * sysMatrix E h res.1 res.2 i j) / p_curr j := by
  classical
  dsimp only; simp_rw [ite_classical_eq]
  have hmv := mulVec_sysMatrix_applyResource hE h Δ_bar β_prev δ_prev S p_next j
  dsimp only at hmv; simp_rw [ite_classical_eq] at hmv; rw [hmv]
  have hsum_edge :
      (∑ i : ι, if (i, j) ∈ E then Real.exp (Real.log (p_next i) - Real.log (p_curr j) +
        Real.log (α * h * β_prev i j) - S i j) else 0) =
      (α * ∑ i : ι, if (i, j) ∈ E then p_next i * (h * β_prev i j * Real.exp (-S i j)) else 0) /
        p_curr j := by
    rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hij
    · rw [exp_sub_log_add_log_sub (hp_next i) (hp_curr j)
        (mul_pos (mul_pos hα hb.1) (adm_β_pos hb hprev (i, j) hij))]; ring
    · simp
  have hterm_b : Real.exp (Real.log (p_next j) - Real.log (p_curr j) +
      Real.log (α * h * (Δ_bar j - δ_prev j)) - S j j) =
      (α * (p_next j * (h * (Δ_bar j - δ_prev j) * Real.exp (-S j j)))) / p_curr j := by
    rw [exp_sub_log_add_log_sub (hp_next j) (hp_curr j)
      (mul_pos (mul_pos hα hb.1) (sub_pos.mpr (adm_δ_lt hb hprev j)))]; ring
  have hterm_c : Real.exp (Real.log (c j) - Real.log (p_curr j)) = c j / p_curr j := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log (hc j),
      Real.exp_log (hp_curr j), div_eq_mul_inv]
  have hterm_d : Real.exp (Real.log (p_next j) - Real.log (p_curr j) +
      Real.log (α * (1 - h * Δ_bar j))) = (α * (p_next j * (1 - h * Δ_bar j))) / p_curr j := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log (hp_next j),
      Real.exp_log (hp_curr j), Real.exp_log (mul_pos hα (sub_pos.mpr (hΔ_lt j)))]; ring
  rw [hsum_edge, hterm_b, hterm_c, hterm_d]; ring

private lemma relaxedOcpFeasible_pos {E : Finset (ι × ι)} {h : ℝ}
    {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {W : ι → ι → ℝ} {c : ι → ℝ} (hc : ∀ i, 0 < c i) {α Γ_bar : ℝ} (hα : 0 < α) {L : ℕ}
    {β_prev : ι → ι → ℝ} {δ_prev : ι → ℝ}
    (hprev : IsAdmissibleRate E β_low β_high δ_low δ_high β_prev δ_prev)
    {p : ℕ → ι → ℝ} {β_plan : ℕ → ι → ι → ℝ} {δ_plan : ℕ → ι → ℝ}
    (hfeas : IsRelaxedOcpFeasible E h W Δ_bar β_low δ_high c α Γ_bar L β_prev δ_prev
      p β_plan δ_plan) : ∀ ℓ ≤ L, ∀ i, 0 < p ℓ i := by
  rcases hfeas with ⟨⟨hβ_off, hβ_chain, hδ_chain, _⟩, hL, hp_nn, hbell, hpL⟩
  have hadm := admissible_of_rate_chains hprev β_plan δ_plan hβ_off hβ_chain hδ_chain
  have hlt : ∀ ℓ < L, ∀ j, 0 < p ℓ j := fun ℓ hℓ j ↦ by
    have hsum_nn : 0 ≤ α * ∑ i : ι, p (ℓ + 1) i * sysMatrix E h (β_plan ℓ) (δ_plan ℓ) i j :=
      mul_nonneg hα.le (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hp_nn (ℓ + 1) hℓ i) (sysMatrix_nonneg hb (hadm ℓ hℓ) i j))
    linarith [hc j, hbell ℓ hℓ j]
  intro ℓ hℓ i; rcases lt_or_eq_of_le hℓ with h1 | heq
  · exact hlt ℓ h1 i
  · rw [heq, hpL]; exact hlt (L - 1) (Nat.sub_lt hL zero_lt_one) i

/-- Forward translation: every feasible solution `(p, β_plan, δ_plan)` of the relaxed OCP Eq. (12)
with objective bound `regRiskBound ε p x ≤ Real.exp r` induces a feasible solution `(r, y, U)` of
the exponential cone program Eqs. (19a)--(19c) (`y ℓ i = log (p ℓ i)`,
`U ℓ = resourceAlloc (A_{ℓ-1}, A_ℓ)`). -/
theorem relaxedOcp_to_ecp_feasible {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar) (hΔ_lt : ∀ j, h * Δ_bar j < 1)
    (W : ι → ι → ℝ) {c : ι → ℝ} (hc : ∀ i, 0 < c i) {α ε Γ_bar : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {L : ℕ} {β_prev : ι → ι → ℝ} {δ_prev : ι → ℝ}
    (hprev : IsAdmissibleRate E β_low β_high δ_low δ_high β_prev δ_prev)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {p : ℕ → ι → ℝ}
    {β_plan : ℕ → ι → ι → ℝ} {δ_plan : ℕ → ι → ℝ}
    (hfeas : IsRelaxedOcpFeasible E h W Δ_bar β_low δ_high c α Γ_bar L β_prev δ_prev
      p β_plan δ_plan) {r : ℝ} (hr : regRiskBound ε p x ≤ Real.exp r) :
    IsEcpFeasible E h W Δ_bar β_low δ_high c α ε Γ_bar L β_prev δ_prev x r
      (fun ℓ i ↦ Real.log (p ℓ i))
      (fun ℓ ↦ resourceAlloc E Δ_bar (if ℓ = 0 then β_prev else β_plan (ℓ - 1))
        (if ℓ = 0 then δ_prev else δ_plan (ℓ - 1)) (β_plan ℓ) (δ_plan ℓ)) := by
  classical
  have hp_pos := relaxedOcpFeasible_pos hb hc hα hprev hfeas
  rcases hfeas with ⟨⟨hβ_off, hβ_chain, hδ_chain, hγ⟩, ⟨hL, _, hbell, hpL⟩⟩
  have hadm_plan := admissible_of_rate_chains hprev β_plan δ_plan hβ_off hβ_chain hδ_chain
  have hsum_U : ∀ ℓ < L,
      ∑ s ∈ Finset.range (ℓ + 1), resourceAlloc E Δ_bar
        (if s = 0 then β_prev else β_plan (s - 1))
        (if s = 0 then δ_prev else δ_plan (s - 1)) (β_plan s) (δ_plan s) =
      resourceAlloc E Δ_bar β_prev δ_prev (β_plan ℓ) (δ_plan ℓ) := by
    intro ℓ hℓ; induction ℓ with
    | zero => simp
    | succ m ih =>
      have hm := Nat.lt_of_succ_lt hℓ
      rw [Finset.sum_range_succ, ih hm]; simp only [Nat.add_sub_cancel, show m + 1 ≠ 0 by omega]
      exact resourceAlloc_add E (adm_β_pos hb hprev) (adm_β_pos hb (hadm_plan m hm))
        (adm_β_pos hb (hadm_plan (m + 1) hℓ)) (adm_δ_lt hb hprev)
        (adm_δ_lt hb (hadm_plan m hm)) (adm_δ_lt hb (hadm_plan (m + 1) hℓ))
  refine ⟨hL, by ext i; simp [hpL], ?_, ?_, ?_, ?_, ?_, fun ℓ hℓ ↦ hγ ℓ hℓ⟩
  · rw [Finset.logSumExp_def, sum_exp_log_add_sub_eq_div hε hx]
    have hlog0 : (∑ i : ι, Real.exp (Real.log (p 0 i)) * (x i + ε)) = regRiskBound ε p x := by
      rw [regRiskBound_def]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Real.exp_log (hp_pos 0 (Nat.zero_le L) i)]
    have hdiv_nn : 0 ≤ regRiskBound ε p x / Real.exp r := by
      rw [regRiskBound_def]; exact div_nonneg (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hp_pos 0 (Nat.zero_le L) i).le (add_nonneg (hx i) hε.le)) (Real.exp_pos r).le
    rw [hlog0, Real.log_nonpos_iff hdiv_nn]; exact (div_le_one (Real.exp_pos r)).mpr hr
  · intro ℓ hℓ j
    have hp_ℓ : 0 < p ℓ j := hp_pos ℓ hℓ.le j
    have happ := applyResource_resourceAlloc hE (adm_β_pos hb hprev)
      (adm_β_pos hb (hadm_plan ℓ hℓ)) (hβ_off ℓ hℓ) (adm_δ_lt hb hprev)
      (adm_δ_lt hb (hadm_plan ℓ hℓ))
    have hsum_ij : ∀ a b : ι,
        (∑ s ∈ Finset.range (ℓ + 1), resourceAlloc E Δ_bar
          (if s = 0 then β_prev else β_plan (s - 1))
          (if s = 0 then δ_prev else δ_plan (s - 1)) (β_plan s) (δ_plan s) a b) =
        resourceAlloc E Δ_bar β_prev δ_prev (β_plan ℓ) (δ_plan ℓ) a b := fun a b ↦ by
      have h1 := congr_fun (congr_fun (hsum_U ℓ hℓ) a) b; rwa [Matrix.sum_apply] at h1
    have hid := bellman_logSumExp_ident hE hb hΔ_lt hc hα hprev
      (resourceAlloc E Δ_bar β_prev δ_prev (β_plan ℓ) (δ_plan ℓ))
      (hp_pos ℓ hℓ.le) (fun i ↦ hp_pos (ℓ + 1) hℓ i) j
    dsimp only at hid; rw [happ] at hid
    have hsum_eq1 :
        (∑ i : ι, @ite _ ((i, j) ∈ E) (Classical.propDecidable _)
          (Real.exp (Real.log (p (ℓ + 1) i) - Real.log (p ℓ j) + Real.log (α * h * β_prev i j) -
            ∑ s ∈ Finset.range (ℓ + 1), resourceAlloc E Δ_bar
              (if s = 0 then β_prev else β_plan (s - 1))
              (if s = 0 then δ_prev else δ_plan (s - 1)) (β_plan s) (δ_plan s) i j)) 0) =
        (∑ i : ι, @ite _ ((i, j) ∈ E) (Classical.propDecidable _)
          (Real.exp (Real.log (p (ℓ + 1) i) - Real.log (p ℓ j) + Real.log (α * h * β_prev i j) -
            resourceAlloc E Δ_bar β_prev δ_prev (β_plan ℓ) (δ_plan ℓ) i j)) 0) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hsum_ij i j]
    rw [hsum_eq1, hsum_ij j j, hid]
    have hnum_nn :
        0 ≤ c j + α * ∑ i : ι, p (ℓ + 1) i * sysMatrix E h (β_plan ℓ) (δ_plan ℓ) i j :=
      add_nonneg (hc j).le (mul_nonneg hα.le (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hp_pos (ℓ + 1) hℓ i).le (sysMatrix_nonneg hb (hadm_plan ℓ hℓ) i j)))
    rw [Real.log_nonpos_iff (div_nonneg hnum_nn hp_ℓ.le)]
    exact (div_le_one hp_ℓ).mpr (hbell ℓ hℓ j)
  · intro ℓ hℓ i j
    refine resourceAlloc_nonneg (fun e he ↦ ?_) (fun r ↦ ?_) i j
    · have h1 := hβ_chain ℓ hℓ e he
      refine ⟨adm_β_pos hb (hadm_plan ℓ hℓ) e he, ?_⟩; split_ifs at h1 ⊢ <;> exact h1.1
    · have h1 := hδ_chain ℓ hℓ r
      refine ⟨?_, adm_δ_lt hb (hadm_plan ℓ hℓ) r⟩; split_ifs at h1 ⊢ <;> exact h1.1
  · intro ℓ hℓ i j hij hmem; simp [resourceAlloc_apply, hij, hmem]
  · intro i j
    have hL1 : L - 1 < L := Nat.sub_lt hL zero_lt_one
    have hsumL1 := congr_fun (congr_fun (hsum_U (L - 1) hL1) i) j
    rw [Matrix.sum_apply] at hsumL1
    rw [show Finset.range L = Finset.range (L - 1 + 1) by
        congr 1; exact (Nat.sub_add_cancel hL).symm,
      hsumL1]
    have hlow := hadm_plan (L - 1) hL1
    simp only [resourceAlloc_apply]; split_ifs with hij hmem
    · subst hij
      exact Real.log_le_log (div_pos (sub_pos.mpr (adm_δ_lt hb hprev i))
        (sub_pos.mpr (adm_δ_lt hb hlow i)))
        (div_le_div_of_nonneg_left (sub_nonneg.mpr (le_of_lt (adm_δ_lt hb hprev i)))
          (sub_pos.mpr (hb.2.2.2.1 i).2.2.1) (sub_le_sub_left (hlow.2.2 i).2 (Δ_bar i)))
    · exact Real.log_le_log (div_pos (adm_β_pos hb hprev (i, j) hmem)
        (adm_β_pos hb hlow (i, j) hmem))
        (div_le_div_of_nonneg_left (adm_β_pos hb hprev (i, j) hmem).le
          (hb.2.1 (i, j) hmem).1 (hlow.1 (i, j) hmem).1)
    · exact le_rfl

private lemma ecp_step_resource_recovery {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {L : ℕ} {β_prev : ι → ι → ℝ} {δ_prev : ι → ℝ}
    (hprev : IsAdmissibleRate E β_low β_high δ_low δ_high β_prev δ_prev)
    {U : ℕ → Matrix ι ι ℝ} (hU_nonneg : ∀ ℓ < L, ∀ i j : ι, 0 ≤ U ℓ i j)
    (hU_off : ∀ ℓ < L, ∀ i j : ι, i ≠ j → (i, j) ∉ E → U ℓ i j = 0)
    (hU_ub : ∀ i j : ι, ∑ ℓ ∈ Finset.range L, U ℓ i j ≤
      resourceAlloc E Δ_bar β_prev δ_prev β_low δ_high i j) :
    let β_plan := fun ℓ ↦ (ratesOfStepResources E Δ_bar β_prev δ_prev U ℓ).1
    let δ_plan := fun ℓ ↦ (ratesOfStepResources E Δ_bar β_prev δ_prev U ℓ).2
    (∀ ℓ < L, IsAdmissibleRate E β_low β_high δ_low δ_high (β_plan ℓ) (δ_plan ℓ)) ∧
    (∀ ℓ < L, ∀ e ∈ E,
      (if ℓ = 0 then β_prev e.1 e.2 else β_plan (ℓ - 1) e.1 e.2) ≥ β_plan ℓ e.1 e.2 ∧
        β_plan ℓ e.1 e.2 ≥ β_low e.1 e.2) ∧
    (∀ ℓ < L, ∀ i,
      (if ℓ = 0 then δ_prev i else δ_plan (ℓ - 1) i) ≤ δ_plan ℓ i ∧ δ_plan ℓ i ≤ δ_high i) ∧
    (∀ ℓ < L, resourceAlloc E Δ_bar (if ℓ = 0 then β_prev else β_plan (ℓ - 1))
      (if ℓ = 0 then δ_prev else δ_plan (ℓ - 1)) (β_plan ℓ) (δ_plan ℓ) = U ℓ) := by
  classical
  dsimp only
  have hsum_le_L : ∀ ℓ < L, ∀ i j : ι, (∑ s ∈ Finset.range (ℓ + 1), U s) i j ≤
      resourceAlloc E Δ_bar β_prev δ_prev β_low δ_high i j := fun ℓ hℓ i j ↦ by
    rw [Matrix.sum_apply]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hℓ))
      fun s hs _ ↦ hU_nonneg s (Finset.mem_range.mp hs) i j).trans (hU_ub i j)
  have hβ_off : ∀ ℓ < L, ∀ i j, (i, j) ∉ E →
      (ratesOfStepResources E Δ_bar β_prev δ_prev U ℓ).1 i j = 0 := fun ℓ _ i j hmem ↦ by
    dsimp only [ratesOfStepResources]; simp [applyResource_fst, hmem]
  have hβ_chain : ∀ ℓ < L, ∀ e ∈ E,
      (if ℓ = 0 then β_prev e.1 e.2 else
        (ratesOfStepResources E Δ_bar β_prev δ_prev U (ℓ - 1)).1 e.1 e.2) ≥
        (ratesOfStepResources E Δ_bar β_prev δ_prev U ℓ).1 e.1 e.2 ∧
      (ratesOfStepResources E Δ_bar β_prev δ_prev U ℓ).1 e.1 e.2 ≥ β_low e.1 e.2 := by
    intro ℓ hℓ e he
    have hβ_low : 0 < β_low e.1 e.2 := (hb.2.1 e he).1
    have hβ_pr : 0 < β_prev e.1 e.2 := adm_β_pos hb hprev e he
    refine ⟨?_, ?_⟩
    · cases ℓ with
      | zero =>
        rw [ratesOfStepResources_zero]; simp only [applyResource_fst, ↓reduceIte, he, ge_iff_le]
        simpa using mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hU_nonneg 0 hℓ e.1 e.2))) hβ_pr.le
      | succ m =>
        rw [ratesOfStepResources_succ]; dsimp only [ratesOfStepResources]
        simp only [applyResource_fst, Nat.add_sub_cancel, show m + 1 ≠ 0 by omega, ↓reduceIte,
          he, ge_iff_le]
        simpa using mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hU_nonneg (m + 1) hℓ e.1 e.2)))
          (mul_nonneg hβ_pr.le (Real.exp_nonneg _))
    · dsimp only [ratesOfStepResources]; simp only [applyResource_fst, he, ↓reduceIte, ge_iff_le]
      have hub := hsum_le_L ℓ hℓ e.1 e.2
      simp only [resourceAlloc_apply, hE e he, ↓reduceIte, he] at hub
      exact (le_exp_neg_mul_of_le_log hβ_low hβ_pr hub).trans_eq (mul_comm _ _)
  have hδ_chain : ∀ ℓ < L, ∀ i,
      (if ℓ = 0 then δ_prev i else
        (ratesOfStepResources E Δ_bar β_prev δ_prev U (ℓ - 1)).2 i) ≤
        (ratesOfStepResources E Δ_bar β_prev δ_prev U ℓ).2 i ∧
      (ratesOfStepResources E Δ_bar β_prev δ_prev U ℓ).2 i ≤ δ_high i := by
    intro ℓ hℓ i
    have hd_pr : 0 < Δ_bar i - δ_prev i := sub_pos.mpr (adm_δ_lt hb hprev i)
    have hd_hi : 0 < Δ_bar i - δ_high i := sub_pos.mpr (hb.2.2.2.1 i).2.2.1
    refine ⟨?_, ?_⟩
    · cases ℓ with
      | zero =>
        rw [ratesOfStepResources_zero]; simp only [applyResource_snd, ↓reduceIte]
        have hnn : 0 ≤ (1 - Real.exp (-U 0 i i)) * (Δ_bar i - δ_prev i) :=
          mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (hU_nonneg 0 hℓ i i)))) hd_pr.le
        linarith
      | succ m =>
        rw [ratesOfStepResources_succ]; dsimp only [ratesOfStepResources]
        simp only [applyResource_snd, Nat.add_sub_cancel, show m + 1 ≠ 0 by omega, ↓reduceIte]
        have hnn : 0 ≤ (1 - Real.exp (-U (m + 1) i i)) *
            (Real.exp (-(∑ s ∈ Finset.range (m + 1), U s) i i) * (Δ_bar i - δ_prev i)) :=
          mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (hU_nonneg (m + 1) hℓ i i)))) (mul_nonneg (Real.exp_nonneg _) hd_pr.le)
        linarith
    · dsimp only [ratesOfStepResources]; simp only [applyResource_snd]
      have hub := hsum_le_L ℓ hℓ i i; simp only [resourceAlloc_apply, ↓reduceIte] at hub
      linarith [le_exp_neg_mul_of_le_log hd_hi hd_pr hub]
  have hadm := admissible_of_rate_chains hprev
    (fun ℓ ↦ (ratesOfStepResources E Δ_bar β_prev δ_prev U ℓ).1)
    (fun ℓ ↦ (ratesOfStepResources E Δ_bar β_prev δ_prev U ℓ).2) hβ_off hβ_chain hδ_chain
  exact ⟨hadm, hβ_chain, hδ_chain, resourceAlloc_ratesOfStepResources hb hprev hadm hU_off⟩

/-- Converse translation (`theory.tex:107-125`): every feasible solution `(r, y, U)` of the
exponential cone program Eqs. (19a)--(19c) induces a strictly positive feasible solution
`(p, β_plan, δ_plan)` of the relaxed OCP Eq. (12) via `p ℓ i = exp (y ℓ i)` and
`(β_plan ℓ, δ_plan ℓ) = ratesOfStepResources ... U ℓ`, satisfying
`regRiskBound ε p x ≤ Real.exp r`. -/
theorem ecp_to_relaxedOcp_feasible {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar) (hΔ_lt : ∀ j, h * Δ_bar j < 1)
    (W : ι → ι → ℝ) {c : ι → ℝ} (hc : ∀ i, 0 < c i) {α ε Γ_bar : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {L : ℕ} {β_prev : ι → ι → ℝ} {δ_prev : ι → ℝ}
    (hprev : IsAdmissibleRate E β_low β_high δ_low δ_high β_prev δ_prev)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {r : ℝ} {y : ℕ → ι → ℝ} {U : ℕ → Matrix ι ι ℝ}
    (hfeas : IsEcpFeasible E h W Δ_bar β_low δ_high c α ε Γ_bar L β_prev δ_prev x r y U) :
    IsRelaxedOcpFeasible E h W Δ_bar β_low δ_high c α Γ_bar L β_prev δ_prev
        (fun ℓ i ↦ Real.exp (y ℓ i))
        (fun ℓ ↦ (ratesOfStepResources E Δ_bar β_prev δ_prev U ℓ).1)
        (fun ℓ ↦ (ratesOfStepResources E Δ_bar β_prev δ_prev U ℓ).2) ∧
      regRiskBound ε (fun ℓ i ↦ Real.exp (y ℓ i)) x ≤ Real.exp r := by
  classical
  rcases hfeas with ⟨hL, hyL, hcost, hbell_ecp, hU_nonneg, hU_off, hU_ub, hW_bud⟩
  obtain ⟨hadm_plan, hβ_chain, hδ_chain, hrec_U⟩ :=
    ecp_step_resource_recovery hE hb hprev hU_nonneg hU_off hU_ub
  refine ⟨⟨⟨fun _ _ i j hmem ↦ by dsimp only [ratesOfStepResources]; simp [applyResource_fst, hmem],
    hβ_chain, hδ_chain, fun ℓ hℓ ↦ ?_⟩,
    ⟨hL, fun _ _ _ ↦ (Real.exp_pos _).le, fun ℓ hℓ j ↦ ?_,
      by ext i; exact congr_arg Real.exp (congr_fun hyL i)⟩⟩, ?_⟩
  · simp only [resourceCost_def, hrec_U ℓ hℓ]; exact hW_bud ℓ hℓ
  · have hsum_ij : ∀ a b : ι,
        (∑ s ∈ Finset.range (ℓ + 1), U s) a b = ∑ s ∈ Finset.range (ℓ + 1), U s a b := fun a b ↦ by
      rw [Matrix.sum_apply]
    have hid := bellman_logSumExp_ident hE hb hΔ_lt hc hα hprev (∑ s ∈ Finset.range (ℓ + 1), U s)
      (fun i ↦ Real.exp_pos (y ℓ i)) (fun i ↦ Real.exp_pos (y (ℓ + 1) i)) j
    dsimp only [ratesOfStepResources] at hid ⊢
    simp only [Real.log_exp] at hid; simp_rw [hsum_ij] at hid
    have hlog := hbell_ecp ℓ hℓ j; simp_rw [ite_classical_eq] at hlog; rw [hid] at hlog
    have hp_ℓ : 0 < Real.exp (y ℓ j) := Real.exp_pos (y ℓ j)
    have hnum_nn : 0 ≤ c j + α * ∑ i : ι, Real.exp (y (ℓ + 1) i) *
        sysMatrix E h (applyResource E Δ_bar β_prev δ_prev (∑ s ∈ Finset.range (ℓ + 1), U s)).1
          (applyResource E Δ_bar β_prev δ_prev (∑ s ∈ Finset.range (ℓ + 1), U s)).2 i j :=
      add_nonneg (hc j).le (mul_nonneg hα.le (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (Real.exp_pos _).le (sysMatrix_nonneg hb (hadm_plan ℓ hℓ) i j)))
    rw [Real.log_nonpos_iff (div_nonneg hnum_nn hp_ℓ.le)] at hlog
    exact (div_le_one hp_ℓ).mp hlog
  · by_cases hι : Nonempty ι
    · rw [Finset.logSumExp_def, sum_exp_log_add_sub_eq_div hε hx] at hcost
      have hdiv_nn : 0 ≤ regRiskBound ε (fun ℓ i ↦ Real.exp (y ℓ i)) x / Real.exp r := by
        rw [regRiskBound_def]; exact div_nonneg (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (Real.exp_pos _).le (add_nonneg (hx i) hε.le)) (Real.exp_pos r).le
      have hcost' : Real.log (regRiskBound ε (fun ℓ i ↦ Real.exp (y ℓ i)) x / Real.exp r) ≤ 0 := by
        simpa only [regRiskBound_def] using hcost
      rw [Real.log_nonpos_iff hdiv_nn] at hcost'; exact (div_le_one (Real.exp_pos r)).mp hcost'
    · have hempty : IsEmpty ι := not_nonempty_iff.mp hι
      simp [regRiskBound_def, (Real.exp_pos r).le]

private lemma isEcpFeasible_imp_of_congr_U {E : Finset (ι × ι)} {h : ℝ} {W : ι → ι → ℝ}
    {Δ_bar : ι → ℝ} {β_low : ι → ι → ℝ} {δ_high : ι → ℝ} {c : ι → ℝ} {α ε Γ_bar : ℝ} {L : ℕ}
    {β_prev : ι → ι → ℝ} {δ_prev : ι → ℝ} {x : ι → ℝ} {r : ℝ} {y : ℕ → ι → ℝ}
    {U₁ U₂ : ℕ → Matrix ι ι ℝ} (hU : ∀ ℓ < L, U₁ ℓ = U₂ ℓ)
    (hf : IsEcpFeasible E h W Δ_bar β_low δ_high c α ε Γ_bar L β_prev δ_prev x r y U₁) :
    IsEcpFeasible E h W Δ_bar β_low δ_high c α ε Γ_bar L β_prev δ_prev x r y U₂ := by
  have hsum : ∀ ℓ < L, ∀ i j : ι,
      ∑ s ∈ Finset.range (ℓ + 1), U₁ s i j = ∑ s ∈ Finset.range (ℓ + 1), U₂ s i j := fun ℓ hℓ i j ↦
    Finset.sum_congr rfl fun s hs ↦ by
      rw [hU s (lt_of_lt_of_le (Finset.mem_range.mp hs) (Nat.succ_le_of_lt hℓ))]
  rcases hf with ⟨hL, hyL, hcost, hb, hnn, hoff, hub, hbud⟩
  refine ⟨hL, hyL, hcost, fun ℓ hℓ j ↦ ?_, fun ℓ hℓ i j ↦ ?_, fun ℓ hℓ i j hij hmem ↦ ?_,
    fun i j ↦ ?_, fun ℓ hℓ ↦ ?_⟩
  · have h1 := hb ℓ hℓ j; simp_rw [← hsum ℓ hℓ]; exact h1
  · rw [← hU ℓ hℓ]; exact hnn ℓ hℓ i j
  · rw [← hU ℓ hℓ]; exact hoff ℓ hℓ i j hij hmem
  · rw [← Finset.sum_congr rfl fun s hs ↦
      congr_fun (congr_fun (hU s (Finset.mem_range.mp hs)) i) j]; exact hub i j
  · simp_rw [← hU ℓ hℓ]; exact hbud ℓ hℓ

private lemma regRiskBound_pos [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {p : ℕ → ι → ℝ} (hp₀ : ∀ i, 0 < p 0 i) :
    0 < regRiskBound ε p x :=
  Finset.sum_pos (fun i _ ↦ mul_pos (hp₀ i) (add_pos_of_nonneg_of_pos (hx i) hε))
    Finset.univ_nonempty

private lemma ecp_of_relaxedOcp_exp {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar) (hΔ_lt : ∀ j, h * Δ_bar j < 1)
    (W : ι → ι → ℝ) {c : ι → ℝ} (hc : ∀ i, 0 < c i) {α ε Γ_bar : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {L : ℕ} {β_prev : ι → ι → ℝ} {δ_prev : ι → ℝ}
    (hprev : IsAdmissibleRate E β_low β_high δ_low δ_high β_prev δ_prev)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {r : ℝ} (y_star : ℕ → ι → ℝ) (U_star : ℕ → Matrix ι ι ℝ)
    (hU_supp : ∀ ℓ < L, ∀ i j : ι, i ≠ j → (i, j) ∉ E → U_star ℓ i j = 0)
    (hfeas_ocp : IsRelaxedOcpFeasible E h W Δ_bar β_low δ_high c α Γ_bar L β_prev δ_prev
      (fun ℓ i ↦ Real.exp (y_star ℓ i))
      (fun ℓ ↦ (ratesOfStepResources E Δ_bar β_prev δ_prev U_star ℓ).1)
      (fun ℓ ↦ (ratesOfStepResources E Δ_bar β_prev δ_prev U_star ℓ).2))
    (hr : regRiskBound ε (fun ℓ i ↦ Real.exp (y_star ℓ i)) x ≤ Real.exp r) :
    IsEcpFeasible E h W Δ_bar β_low δ_high c α ε Γ_bar L β_prev δ_prev x r y_star U_star := by
  have hadm := admissible_of_rate_chains hprev
    (fun ℓ ↦ (ratesOfStepResources E Δ_bar β_prev δ_prev U_star ℓ).1)
    (fun ℓ ↦ (ratesOfStepResources E Δ_bar β_prev δ_prev U_star ℓ).2)
    hfeas_ocp.1.1 hfeas_ocp.1.2.1 hfeas_ocp.1.2.2.1
  have hf := relaxedOcp_to_ecp_feasible hE hb hΔ_lt W hc hα hε hprev hx hfeas_ocp hr
  have hlog_p : (fun ℓ i ↦ Real.log (Real.exp (y_star ℓ i))) = y_star := by
    ext ℓ i; exact Real.log_exp (y_star ℓ i)
  rw [hlog_p] at hf
  exact isEcpFeasible_imp_of_congr_U (resourceAlloc_ratesOfStepResources hb hprev hadm hU_supp) hf

/-- Global optimality equivalence (`theory.tex:107-125`): for off-graph sparse step resource
matrices `U_star`, `(r_star, y_star, U_star)` is an optimal solution of the exponential cone
program Eqs. (19a)--(19c) if and only if `(p_star, β_star, δ_star)` is globally optimal for
the relaxed OCP Eq. (12) with matching objective `regRiskBound ε p_star x = Real.exp r_star`. -/
theorem ecp_optimal_iff_relaxedOcp_optimal [Nonempty ι]
    {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar) (hΔ_lt : ∀ j, h * Δ_bar j < 1)
    (W : ι → ι → ℝ) {c : ι → ℝ} (hc : ∀ i, 0 < c i) {α ε Γ_bar : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {L : ℕ} {β_prev : ι → ι → ℝ} {δ_prev : ι → ℝ}
    (hprev : IsAdmissibleRate E β_low β_high δ_low δ_high β_prev δ_prev)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (r_star : ℝ) (y_star : ℕ → ι → ℝ) (U_star : ℕ → Matrix ι ι ℝ)
    (hU_supp : ∀ ℓ < L, ∀ i j : ι, i ≠ j → (i, j) ∉ E → U_star ℓ i j = 0) :
    IsEcpOptimal E h W Δ_bar β_low δ_high c α ε Γ_bar L β_prev δ_prev x r_star y_star U_star ↔
      IsRelaxedOcpOptimal E h W Δ_bar β_low δ_high c α ε Γ_bar L β_prev δ_prev x
        (fun ℓ i ↦ Real.exp (y_star ℓ i))
        (fun ℓ ↦ (ratesOfStepResources E Δ_bar β_prev δ_prev U_star ℓ).1)
        (fun ℓ ↦ (ratesOfStepResources E Δ_bar β_prev δ_prev U_star ℓ).2) ∧
      regRiskBound ε (fun ℓ i ↦ Real.exp (y_star ℓ i)) x = Real.exp r_star := by
  let p_star : ℕ → ι → ℝ := fun ℓ i ↦ Real.exp (y_star ℓ i)
  constructor
  · rintro ⟨hfeas_ecp, hopt_ecp⟩
    obtain ⟨hfeas_ocp, hobj_le⟩ :=
      ecp_to_relaxedOcp_feasible hE hb hΔ_lt W hc hα hε hprev hx hfeas_ecp
    have hreg_pos : 0 < regRiskBound ε p_star x :=
      regRiskBound_pos hε hx fun i ↦ Real.exp_pos (y_star 0 i)
    have hr0_feas := ecp_of_relaxedOcp_exp hE hb hΔ_lt W hc hα hε hprev hx y_star U_star hU_supp
      hfeas_ocp (Real.exp_log hreg_pos).ge
    have hobj_eq : regRiskBound ε p_star x = Real.exp r_star :=
      le_antisymm hobj_le ((Real.le_log_iff_exp_le hreg_pos).mp (hopt_ecp _ y_star U_star hr0_feas))
    refine ⟨⟨hfeas_ocp, fun p β_plan δ_plan hf ↦ ?_⟩, hobj_eq⟩
    have hp_pos := relaxedOcpFeasible_pos hb hc hα hprev hf
    have hr_pos := regRiskBound_pos hε hx (hp_pos 0 (Nat.zero_le L))
    have hr_le := hopt_ecp _ _ _ (relaxedOcp_to_ecp_feasible hE hb hΔ_lt W hc hα hε hprev hx
      hf (Real.exp_log hr_pos).ge)
    rw [hobj_eq]; exact (Real.exp_le_exp.mpr hr_le).trans_eq (Real.exp_log hr_pos)
  · rintro ⟨⟨hfeas_ocp, hopt_ocp⟩, hobj_eq⟩
    refine ⟨ecp_of_relaxedOcp_exp hE hb hΔ_lt W hc hα hε hprev hx y_star U_star hU_supp
      hfeas_ocp hobj_eq.le, fun r y U hf ↦ ?_⟩
    obtain ⟨hf_ocp, hle_exp⟩ := ecp_to_relaxedOcp_feasible hE hb hΔ_lt W hc hα hε hprev hx hf
    have hreg_le := hopt_ocp _ _ _ hf_ocp
    rw [hobj_eq] at hreg_le; exact Real.exp_le_exp.mp (hreg_le.trans hle_exp)

/-- Explicit `ProperCone.exponentialCone` representation of `IsEcpFeasible`: on a nonempty node
set `ι`, `(r, y, U)` is feasible for Eqs. (19a)--(19c) if and only if there exist conic slack
variables `(z₀, z_col, z_b, z_c, z_d)` satisfying the linear budget/simplex bounds together with
membership of the corresponding `ProperCone.expTriple` vectors in `ProperCone.exponentialCone`. -/
theorem ecp_feasible_expCone_form [Nonempty ι] (E : Finset (ι × ι)) (h : ℝ) (W : ι → ι → ℝ)
    (Δ_bar : ι → ℝ) (β_low : ι → ι → ℝ) (δ_high : ι → ℝ) (c : ι → ℝ) (α ε Γ_bar : ℝ) (L : ℕ)
    (β_prev : ι → ι → ℝ) (δ_prev : ι → ℝ) (x : ι → ℝ) (r : ℝ)
    (y : ℕ → ι → ℝ) (U : ℕ → Matrix ι ι ℝ) :
    IsEcpFeasible E h W Δ_bar β_low δ_high c α ε Γ_bar L β_prev δ_prev x r y U ↔
      ∃ (z₀ : ι → ℝ) (z_col : ℕ → ι → ι → ℝ) (z_b z_c z_d : ℕ → ι → ℝ),
        1 ≤ L ∧ y L = y (L - 1) ∧
        (∀ i : ι, ProperCone.expTriple (Real.log (x i + ε) + y 0 i - r) 1 (z₀ i) ∈
          ProperCone.exponentialCone) ∧ (∑ i : ι, z₀ i ≤ 1) ∧
        (∀ ℓ < L, ∀ j : ι,
          (∀ i : ι, (i, j) ∈ E → ProperCone.expTriple
            (y (ℓ + 1) i - y ℓ j + Real.log (α * h * β_prev i j) -
              ∑ s ∈ Finset.range (ℓ + 1), U s i j) 1 (z_col ℓ j i) ∈ ProperCone.exponentialCone) ∧
          ProperCone.expTriple
            (y (ℓ + 1) j - y ℓ j + Real.log (α * h * (Δ_bar j - δ_prev j)) -
              ∑ s ∈ Finset.range (ℓ + 1), U s j j) 1 (z_b ℓ j) ∈ ProperCone.exponentialCone ∧
          ProperCone.expTriple (Real.log (c j) - y ℓ j) 1 (z_c ℓ j) ∈ ProperCone.exponentialCone ∧
          ProperCone.expTriple
            (y (ℓ + 1) j - y ℓ j + Real.log (α * (1 - h * Δ_bar j))) 1 (z_d ℓ j) ∈
            ProperCone.exponentialCone ∧
          (∑ i : ι, @ite _ ((i, j) ∈ E) (Classical.propDecidable _) (z_col ℓ j i) 0) +
            z_b ℓ j + z_c ℓ j + z_d ℓ j ≤ 1) ∧
        (∀ ℓ < L, ∀ i j : ι, 0 ≤ U ℓ i j) ∧ (∀ ℓ < L, ∀ i j : ι, i ≠ j → (i, j) ∉ E → U ℓ i j = 0) ∧
        (∀ i j : ι, ∑ ℓ ∈ Finset.range L, U ℓ i j ≤
          resourceAlloc E Δ_bar β_prev δ_prev β_low δ_high i j) ∧
        (∀ ℓ < L, ∑ i : ι, ∑ j : ι, W i j * U ℓ i j ≤ Γ_bar) := by
  classical
  constructor
  · rintro ⟨hL, hyL, hcost, hbell, hU_nn, hU_off, hU_ub, hW_bud⟩
    obtain ⟨z₀, hz₀_cone, hz₀_sum⟩ :=
      (logSumExp_le_zero_iff_exists_expCone Finset.univ_nonempty _).mp hcost
    exact ⟨z₀,
      fun ℓ j i ↦ Real.exp (y (ℓ + 1) i - y ℓ j + Real.log (α * h * β_prev i j) -
        ∑ s ∈ Finset.range (ℓ + 1), U s i j),
      fun ℓ j ↦ Real.exp (y (ℓ + 1) j - y ℓ j + Real.log (α * h * (Δ_bar j - δ_prev j)) -
        ∑ s ∈ Finset.range (ℓ + 1), U s j j),
      fun ℓ j ↦ Real.exp (Real.log (c j) - y ℓ j),
      fun ℓ j ↦ Real.exp (y (ℓ + 1) j - y ℓ j + Real.log (α * (1 - h * Δ_bar j))),
      hL, hyL, fun i ↦ hz₀_cone i (Finset.mem_univ i), hz₀_sum,
      fun ℓ hℓ j ↦ ⟨fun _ _ ↦ expTriple_one_mem_iff_exp_le.mpr le_rfl,
        expTriple_one_mem_iff_exp_le.mpr le_rfl, expTriple_one_mem_iff_exp_le.mpr le_rfl,
        expTriple_one_mem_iff_exp_le.mpr le_rfl,
        (Real.log_nonpos_iff (bellman_edge_sum_pos (fun i ↦ (i, j) ∈ E) _ _ _ _).le).mp
          (hbell ℓ hℓ j)⟩,
      hU_nn, hU_off, hU_ub, hW_bud⟩
  · rintro ⟨z₀, z_col, z_b, z_c, z_d, hL, hyL, hz₀_cone, hz₀_sum, hbell_cone,
      hU_nn, hU_off, hU_ub, hW_bud⟩
    refine ⟨hL, hyL,
      (logSumExp_le_zero_iff_exists_expCone Finset.univ_nonempty _).mpr
        ⟨z₀, fun i _ ↦ hz₀_cone i, hz₀_sum⟩, fun ℓ hℓ j ↦ ?_, hU_nn, hU_off, hU_ub, hW_bud⟩
    rcases hbell_cone ℓ hℓ j with ⟨hcol, hb_c, hc_c, hd_c, hsum⟩
    rw [Real.log_nonpos_iff (bellman_edge_sum_pos (fun i ↦ (i, j) ∈ E) _ _ _ _).le]
    have hcol_le : (∑ i : ι, @ite _ ((i, j) ∈ E) (Classical.propDecidable _)
        (Real.exp (y (ℓ + 1) i - y ℓ j + Real.log (α * h * β_prev i j) -
          ∑ s ∈ Finset.range (ℓ + 1), U s i j)) 0) ≤
        ∑ i : ι, @ite _ ((i, j) ∈ E) (Classical.propDecidable _) (z_col ℓ j i) 0 :=
      Finset.sum_le_sum fun i _ ↦ by
        by_cases hij : (i, j) ∈ E
        · simp only [hij, ↓reduceIte]; exact expTriple_one_mem_iff_exp_le.mp (hcol i hij)
        · simp only [hij, ↓reduceIte, le_rfl]
    linarith [expTriple_one_mem_iff_exp_le.mp hb_c, expTriple_one_mem_iff_exp_le.mp hc_c,
      expTriple_one_mem_iff_exp_le.mp hd_c]

end RelaxedOcpEcp

section GammaMEcp

variable {ι : Type*} [Fintype ι]

/-- Stabilizing rate set `\mathcal{A} = \{A \mid \underline{A} \le A \le \overline{A},
\sum_i c_i \beta_{ij} < c_j \delta_j\}` from Eq. (16) (`theory.tex:76`). -/
@[nolint defsWithUnderscore]
def stabilizingSet (E : Finset (ι × ι)) (β_low β_high : ι → ι → ℝ)
    (δ_low δ_high : ι → ℝ) (c : ι → ℝ) : Set ((ι → ι → ℝ) × (ι → ℝ)) :=
  {p | IsAdmissibleRate E β_low β_high δ_low δ_high p.1 p.2 ∧
    ∀ j : ι, ∑ i : ι, c i * p.1 i j < c j * p.2 j}

/-- Membership characterization for `stabilizingSet`. -/
@[simp]
lemma mem_stabilizingSet_iff {E : Finset (ι × ι)} {β_low β_high : ι → ι → ℝ}
    {δ_low δ_high : ι → ℝ} {c : ι → ℝ} {p : (ι → ι → ℝ) × (ι → ℝ)} :
    p ∈ stabilizingSet E β_low β_high δ_low δ_high c ↔
      IsAdmissibleRate E β_low β_high δ_low δ_high p.1 p.2 ∧
        ∀ j : ι, ∑ i : ι, c i * p.1 i j < c j * p.2 j := Iff.rfl

/-- Feasibility predicate for the exponential cone program Eqs. (20a)--(20b)
(`theory.tex:128-136`) computing `\Gamma_M` with slack `ε₂`. -/
@[nolint defsWithUnderscore]
def IsGammaMEcpFeasible (E : Finset (ι × ι)) (Δ_bar : ι → ℝ) (β_low β_high : ι → ι → ℝ)
    (δ_low δ_high : ι → ℝ) (c : ι → ℝ) (ε₂ : ℝ) (U : Matrix ι ι ℝ) : Prop :=
  (∀ i j : ι, 0 ≤ U i j ∧ U i j ≤ resourceAlloc E Δ_bar β_high δ_low β_low δ_high i j) ∧
  (∀ i j : ι, i ≠ j → (i, j) ∉ E → U i j = 0) ∧
  (∀ j : ι, Real.log
    ((∑ i : ι, @ite _ ((i, j) ∈ E) (Classical.propDecidable _)
        (Real.exp (Real.log (c i * β_high i j / (c j * Δ_bar j)) - U i j)) 0) +
      Real.exp (Real.log ((Δ_bar j - δ_low j) / Δ_bar j) - U j j) + ε₂) ≤ 0)

/-- Box constraint Eq. (20a) (`0 ≤ U ≤ U(\overline{A}, \underline{A})`) is equivalent to
admissibility of `applyResource E Δ_bar β_high δ_low U` within `[β_low, β_high] × [δ_low, δ_high]`.
-/
theorem gammaMEcp_box_iff_admissible {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {U : Matrix ι ι ℝ} (hU_off : ∀ i j : ι, i ≠ j → (i, j) ∉ E → U i j = 0) :
    (∀ i j : ι, 0 ≤ U i j ∧ U i j ≤ resourceAlloc E Δ_bar β_high δ_low β_low δ_high i j) ↔
      let res := applyResource E Δ_bar β_high δ_low U
      IsAdmissibleRate E β_low β_high δ_low δ_high res.1 res.2 := by
  classical
  dsimp only; simp only [applyResource_fst, applyResource_snd]; simp_rw [ite_classical_eq]
  constructor
  · intro hbox
    refine ⟨fun e he ↦ ?_, fun i j hij ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hij, fun i ↦ ?_⟩
    · have h0 := (hbox e.1 e.2).1; have h1 := (hbox e.1 e.2).2
      simp only [resourceAlloc_apply, hE e he, ↓reduceIte, he] at h1
      have hβ_low : 0 < β_low e.1 e.2 := (hb.2.1 e he).1
      have hβ_high : 0 < β_high e.1 e.2 := lt_of_lt_of_le hβ_low (hb.2.1 e he).2
      simp only [he, ↓reduceIte]
      refine ⟨(le_exp_neg_mul_of_le_log hβ_low hβ_high h1).trans_eq (mul_comm _ _), ?_⟩
      simpa using mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h0)) hβ_high.le
    · have h0 := (hbox i i).1; have h1 := (hbox i i).2
      simp only [resourceAlloc_apply, ↓reduceIte] at h1
      have hd_high : 0 < Δ_bar i - δ_high i := sub_pos.mpr (hb.2.2.2.1 i).2.2.1
      have hd_low : 0 < Δ_bar i - δ_low i :=
        sub_pos.mpr (lt_of_le_of_lt (hb.2.2.2.1 i).2.1 (hb.2.2.2.1 i).2.2.1)
      have hexp1 : Real.exp (-U i i) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h0)
      refine ⟨?_, ?_⟩
      · have hnn : 0 ≤ 1 - Real.exp (-U i i) := sub_nonneg.mpr hexp1
        nlinarith [hb.2.2.2.1 i]
      · have hmul := le_exp_neg_mul_of_le_log hd_high hd_low h1
        linarith
  · rintro ⟨hβ_adm, _, hδ_adm⟩ i j
    simp only [resourceAlloc_apply]; split_ifs with hij hmem
    · subst hij
      have hd_high : 0 < Δ_bar i - δ_high i := sub_pos.mpr (hb.2.2.2.1 i).2.2.1
      have hd_low : 0 < Δ_bar i - δ_low i :=
        sub_pos.mpr (lt_of_le_of_lt (hb.2.2.2.1 i).2.1 (hb.2.2.2.1 i).2.2.1)
      have h0 : 0 ≤ U i i := by
        have hle := (hδ_adm i).1; have hexp : Real.exp (-U i i) ≤ 1 := by nlinarith
        exact neg_nonpos.mp (Real.exp_le_one_iff.mp hexp)
      exact ⟨h0, le_log_div_of_le_exp_neg_mul hd_high hd_low (by linarith [(hδ_adm i).2])⟩
    · have hβ_low : 0 < β_low i j := (hb.2.1 (i, j) hmem).1
      have hβ_high : 0 < β_high i j := lt_of_lt_of_le hβ_low (hb.2.1 (i, j) hmem).2
      have hβ_pair := hβ_adm (i, j) hmem; simp only [hmem, ↓reduceIte] at hβ_pair
      have h0 : 0 ≤ U i j := by
        have hexp : Real.exp (-U i j) ≤ 1 := (mul_le_iff_le_one_right hβ_high).mp hβ_pair.2
        exact neg_nonpos.mp (Real.exp_le_one_iff.mp hexp)
      exact ⟨h0, le_log_div_of_le_exp_neg_mul hβ_low hβ_high (hβ_pair.1.trans_eq (mul_comm _ _))⟩
    · rw [hU_off i j hij hmem]; exact ⟨le_rfl, le_rfl⟩

private lemma gammaM_edge_sum_pos (E : Finset (ι × ι)) (Δ_bar : ι → ℝ)
    (β_high : ι → ι → ℝ) (δ_low : ι → ℝ) (c : ι → ℝ) {ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    (U : Matrix ι ι ℝ) (j : ι) :
    0 < (∑ i : ι, @ite _ ((i, j) ∈ E) (Classical.propDecidable _)
          (Real.exp (Real.log (c i * β_high i j / (c j * Δ_bar j)) - U i j)) 0) +
        Real.exp (Real.log ((Δ_bar j - δ_low j) / Δ_bar j) - U j j) + ε₂ := by
  have h1 := sum_ite_exp_nonneg (fun i ↦ (i, j) ∈ E)
    (fun i ↦ Real.log (c i * β_high i j / (c j * Δ_bar j)) - U i j)
  linarith [Real.exp_pos (Real.log ((Δ_bar j - δ_low j) / Δ_bar j) - U j j)]

/-- Soundness of the `\Gamma_M` exponential cone constraints (Eqs. (20a)--(20b),
`theory.tex:137-144`): for `0 < ε₂`, any feasible `U` maps into the stabilizing rate set
`\mathcal{A}`. -/
theorem gammaMEcp_mem_stabilizingSet {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) {ε₂ : ℝ} (hε₂ : 0 < ε₂) {U : Matrix ι ι ℝ}
    (hfeas : IsGammaMEcpFeasible E Δ_bar β_low β_high δ_low δ_high c ε₂ U) :
    applyResource E Δ_bar β_high δ_low U ∈ stabilizingSet E β_low β_high δ_low δ_high c := by
  classical
  rcases hfeas with ⟨hbox, hU_off, hlog⟩
  refine ⟨(gammaMEcp_box_iff_admissible hE hb hU_off).mp hbox, fun j ↦ ?_⟩
  simp only [applyResource_fst, applyResource_snd]; simp_rw [ite_classical_eq]
  have hΔ_pos : 0 < Δ_bar j := lt_trans (lt_of_lt_of_le (hb.2.2.2.1 j).1 (hb.2.2.2.1 j).2.1)
    (hb.2.2.2.1 j).2.2.1
  have hdenom_pos : 0 < c j * Δ_bar j := mul_pos (hc j) hΔ_pos
  have hle1 := (Real.log_nonpos_iff (gammaM_edge_sum_pos E Δ_bar β_high δ_low c hε₂.le U j).le).mp
    (hlog j); simp_rw [ite_classical_eq] at hle1
  have hterm1 : (∑ i : ι, if (i, j) ∈ E then
      Real.exp (Real.log (c i * β_high i j / (c j * Δ_bar j)) - U i j) else 0) =
      (∑ i : ι, c i * (if (i, j) ∈ E then β_high i j * Real.exp (-U i j) else 0)) /
      (c j * Δ_bar j) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hij
    · have hnum : 0 < c i * β_high i j / (c j * Δ_bar j) :=
        div_pos (mul_pos (hc i) (lt_of_lt_of_le (hb.2.1 (i, j) hij).1 (hb.2.1 (i, j) hij).2))
          hdenom_pos
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hnum]; ring
    · simp
  have hterm2 : Real.exp (Real.log ((Δ_bar j - δ_low j) / Δ_bar j) - U j j) =
      (c j * Δ_bar j - c j * ((1 - Real.exp (-U j j)) * Δ_bar j +
        Real.exp (-U j j) * δ_low j)) / (c j * Δ_bar j) := by
    have hd_low : 0 < Δ_bar j - δ_low j :=
      sub_pos.mpr (lt_of_le_of_lt (hb.2.2.2.1 j).2.1 (hb.2.2.2.1 j).2.2.1)
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (div_pos hd_low hΔ_pos)]
    field_simp [(hc j).ne', hΔ_pos.ne']; ring
  have hdiv_lt :
      ((∑ i : ι, c i * (if (i, j) ∈ E then β_high i j * Real.exp (-U i j) else 0)) +
        (c j * Δ_bar j - c j * ((1 - Real.exp (-U j j)) * Δ_bar j +
          Real.exp (-U j j) * δ_low j))) / (c j * Δ_bar j) < 1 := by
    rw [add_div, ← hterm1, ← hterm2]; linarith
  linarith [(div_lt_one hdenom_pos).mp hdiv_lt]

/-- Converse of `gammaMEcp_mem_stabilizingSet` (`theory.tex:137-144`): every stabilizing rate
pair `(β_A, δ_A) ∈ stabilizingSet E β_low β_high δ_low δ_high c` is realized by
`U = resourceAlloc E Δ_bar β_high δ_low β_A δ_A` as a feasible point of `IsGammaMEcpFeasible` for
some positive slack `0 < ε₂`. -/
theorem exists_isGammaMEcpFeasible_of_mem_stabilizingSet {E : Finset (ι × ι)}
    (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) {β_A : ι → ι → ℝ} {δ_A : ι → ℝ}
    (hmem : (β_A, δ_A) ∈ stabilizingSet E β_low β_high δ_low δ_high c) :
    ∃ ε₂ : ℝ, 0 < ε₂ ∧
      IsGammaMEcpFeasible E Δ_bar β_low β_high δ_low δ_high c ε₂
        (resourceAlloc E Δ_bar β_high δ_low β_A δ_A) := by
  classical
  rcases mem_stabilizingSet_iff.mp hmem with ⟨hadm, hstab⟩
  let U : Matrix ι ι ℝ := resourceAlloc E Δ_bar β_high δ_low β_A δ_A
  have hU_off : ∀ i j : ι, i ≠ j → (i, j) ∉ E → U i j = 0 := fun i j hij hnot ↦ by
    simp [U, resourceAlloc_apply, hij, hnot]
  have hadm_high := isAdmissibleRate_high hb
  have happ : applyResource E Δ_bar β_high δ_low U = (β_A, δ_A) :=
    applyResource_resourceAlloc hE (adm_β_pos hb hadm_high) (adm_β_pos hb hadm) hadm.2.1
      (adm_δ_lt hb hadm_high) (adm_δ_lt hb hadm)
  have hbox : ∀ i j : ι, 0 ≤ U i j ∧ U i j ≤ resourceAlloc E Δ_bar β_high δ_low β_low δ_high i j :=
    (gammaMEcp_box_iff_admissible hE hb hU_off).mpr (by rw [happ]; exact hadm)
  have hβ_eq : ∀ i j : ι,
      (if (i, j) ∈ E then β_high i j * Real.exp (-U i j) else 0) = β_A i j := fun i j ↦ by
    have h1 := congr_fun (congr_fun (congr_arg Prod.fst happ) i) j
    simpa only [applyResource_fst, ite_classical_eq] using h1
  have hδ_eq : ∀ j : ι,
      (1 - Real.exp (-U j j)) * Δ_bar j + Real.exp (-U j j) * δ_low j = δ_A j := fun j ↦
    congr_fun (congr_arg Prod.snd happ) j
  let s : ι → ℝ := fun j ↦
    (∑ i : ι, @ite _ ((i, j) ∈ E) (Classical.propDecidable _)
      (Real.exp (Real.log (c i * β_high i j / (c j * Δ_bar j)) - U i j)) 0) +
    Real.exp (Real.log ((Δ_bar j - δ_low j) / Δ_bar j) - U j j)
  have hs_lt : ∀ j : ι, s j < 1 := fun j ↦ by
    have hΔ_pos : 0 < Δ_bar j := lt_trans (lt_of_lt_of_le (hb.2.2.2.1 j).1 (hb.2.2.2.1 j).2.1)
      (hb.2.2.2.1 j).2.2.1
    have hdenom_pos : 0 < c j * Δ_bar j := mul_pos (hc j) hΔ_pos
    have hterm1 : (∑ i : ι, if (i, j) ∈ E then
        Real.exp (Real.log (c i * β_high i j / (c j * Δ_bar j)) - U i j) else 0) =
        (∑ i : ι, c i * β_A i j) / (c j * Δ_bar j) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hβ_eq i j]
      split_ifs with hij
      · have hnum : 0 < c i * β_high i j / (c j * Δ_bar j) :=
          div_pos (mul_pos (hc i) (lt_of_lt_of_le (hb.2.1 (i, j) hij).1 (hb.2.1 (i, j) hij).2))
            hdenom_pos
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hnum]; ring
      · simp
    have hterm2 : Real.exp (Real.log ((Δ_bar j - δ_low j) / Δ_bar j) - U j j) =
        (c j * Δ_bar j - c j * δ_A j) / (c j * Δ_bar j) := by
      have hd_low : 0 < Δ_bar j - δ_low j :=
        sub_pos.mpr (lt_of_le_of_lt (hb.2.2.2.1 j).2.1 (hb.2.2.2.1 j).2.2.1)
      rw [← hδ_eq j, sub_eq_add_neg, Real.exp_add, Real.exp_log (div_pos hd_low hΔ_pos)]
      field_simp [(hc j).ne', hΔ_pos.ne']; ring
    have hs_eq : s j = ((∑ i : ι, c i * β_A i j) + (c j * Δ_bar j - c j * δ_A j)) /
        (c j * Δ_bar j) := by
      dsimp only [s]; simp_rw [ite_classical_eq]; rw [hterm1, hterm2, ← add_div]
    rw [hs_eq, div_lt_one hdenom_pos]
    linarith [hstab j]
  by_cases hι : Nonempty ι
  · refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun j ↦ 1 - s j),
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ sub_pos.mpr (hs_lt j),
      hbox, hU_off, fun j ↦ ?_⟩
    have hε_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun j ↦ 1 - s j) :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ sub_pos.mpr (hs_lt k)
    have hpos := gammaM_edge_sum_pos E Δ_bar β_high δ_low c hε_pos.le U j
    have hle_one : s j + Finset.univ.inf' Finset.univ_nonempty (fun k ↦ 1 - s k) ≤ 1 := by
      have hinf := Finset.inf'_le (fun k ↦ 1 - s k) (Finset.mem_univ j)
      linarith
    exact (Real.log_nonpos_iff hpos.le).mpr hle_one
  · have hempty : IsEmpty ι := not_nonempty_iff.mp hι
    exact ⟨1, zero_lt_one, hbox, hU_off, fun j ↦ hempty.elim j⟩

/-- Explicit `ProperCone.exponentialCone` representation of `IsGammaMEcpFeasible`: for `0 ≤ ε₂`,
a resource matrix `U` satisfies Eqs. (20a)--(20b) if and only if there exist conic
slack variables `(w_col, w_diag)` satisfying the box, sparsity, and linear simplex inequalities
together with membership of the corresponding `ProperCone.expTriple` vectors in
`ProperCone.exponentialCone`. -/
theorem gammaMEcp_feasible_expCone_form (E : Finset (ι × ι)) (Δ_bar : ι → ℝ)
    (β_low β_high : ι → ι → ℝ) (δ_low δ_high : ι → ℝ) (c : ι → ℝ) {ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    (U : Matrix ι ι ℝ) :
    IsGammaMEcpFeasible E Δ_bar β_low β_high δ_low δ_high c ε₂ U ↔
      ∃ (w_col : ι → ι → ℝ) (w_diag : ι → ℝ),
        (∀ i j : ι, 0 ≤ U i j ∧ U i j ≤ resourceAlloc E Δ_bar β_high δ_low β_low δ_high i j) ∧
        (∀ i j : ι, i ≠ j → (i, j) ∉ E → U i j = 0) ∧
        (∀ j : ι,
          (∀ i : ι, (i, j) ∈ E → ProperCone.expTriple
            (Real.log (c i * β_high i j / (c j * Δ_bar j)) - U i j) 1 (w_col i j) ∈
            ProperCone.exponentialCone) ∧
          ProperCone.expTriple
            (Real.log ((Δ_bar j - δ_low j) / Δ_bar j) - U j j) 1 (w_diag j) ∈
            ProperCone.exponentialCone ∧
          (∑ i : ι, @ite _ ((i, j) ∈ E) (Classical.propDecidable _) (w_col i j) 0) +
            w_diag j + ε₂ ≤ 1) := by
  classical
  constructor
  · rintro ⟨hbox, hU_off, hlog⟩
    refine ⟨fun i j ↦ Real.exp (Real.log (c i * β_high i j / (c j * Δ_bar j)) - U i j),
      fun j ↦ Real.exp (Real.log ((Δ_bar j - δ_low j) / Δ_bar j) - U j j),
      hbox, hU_off, fun j ↦ ⟨fun _ _ ↦ expTriple_one_mem_iff_exp_le.mpr le_rfl,
        expTriple_one_mem_iff_exp_le.mpr le_rfl,
        (Real.log_nonpos_iff (gammaM_edge_sum_pos E Δ_bar β_high δ_low c hε₂ U j).le).mp
          (hlog j)⟩⟩
  · rintro ⟨w_col, w_diag, hbox, hU_off, hcone⟩
    refine ⟨hbox, hU_off, fun j ↦ ?_⟩
    rcases hcone j with ⟨hcol, hdiag, hsum⟩
    rw [Real.log_nonpos_iff (gammaM_edge_sum_pos E Δ_bar β_high δ_low c hε₂ U j).le]
    have hcol_le :
        (∑ i : ι, @ite _ ((i, j) ∈ E) (Classical.propDecidable _)
          (Real.exp (Real.log (c i * β_high i j / (c j * Δ_bar j)) - U i j)) 0) ≤
        ∑ i : ι, @ite _ ((i, j) ∈ E) (Classical.propDecidable _) (w_col i j) 0 :=
      Finset.sum_le_sum fun i _ ↦ by
        by_cases hij : (i, j) ∈ E
        · simp only [hij, ↓reduceIte]; exact expTriple_one_mem_iff_exp_le.mp (hcol i hij)
        · simp only [hij, ↓reduceIte, le_rfl]
    linarith [expTriple_one_mem_iff_exp_le.mp hdiag]

end GammaMEcp

end Papers.arxiv_2210_15798
