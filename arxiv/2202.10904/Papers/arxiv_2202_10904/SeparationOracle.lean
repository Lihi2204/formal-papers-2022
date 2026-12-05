module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Levin, "The near exact bin covering
   problem", arXiv:2202.10904, https://arxiv.org/abs/2202.10904, DOI:
   https://doi.org/10.1007/s00453-024-01224-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10904.ConfigLP_I2
public import Papers.arxiv_2202_10904.Knapsack2D

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Separation Oracle for $I_2$ (`arXiv:2202.10904v1`, §5.3)

Formalizes the approximate separation oracle (`approxSepOracle`, `fullSepOracle`) for the dual
configuration LP of $I_2$ (`GRBC_arxiv.tex`, Section 5.3), proving soundness
(`approxSepOracle_sound`), completeness (`approxSepOracle_complete`), combined soundness and
completeness (`fullSepOracle_sound_complete`), polynomial transition-plus-scan bound
(`approxSepOracleSteps_le`), and the weak-duality link
(`primalObj_le_one_add_eps_mul_dualObj_of_approxSepOracle_none`). All results are proved under
standard Lean axioms.

## Main declarations

- `gridDenomI2`: integer DP grid denominator `2 * invEps * k * max n 1`.
- `approxSepOracle`, `fullSepOracle`, `SepOracleOutcome`, `approxSepOracleSteps`: constructive
  separation oracle via `IP¹`, `IP²`, and `IP³`.
- `approxSepOracle_sound`, `approxSepOracle_complete`, `fullSepOracle_sound_complete`:
  exact violation or `(1 + ε)`-scaled dual feasibility guarantees.
- `approxSepOracleSteps_le`, `primalObj_le_one_add_eps_mul_dualObj_of_approxSepOracle_none`:
  polynomial runtime and weak-duality upper bound.

## Source correspondence

- `GRBC_arxiv.tex` (`arXiv:2202.10904v1`):
  Section 5.3, approximate separation oracle via $IP^1, IP^2, IP^3$ (lines 427–480).
-/

public section

namespace Papers.arxiv_2202_10904

open scoped Matrix

section SeparationOracle

/-- Common integer grid denominator `M_grid = 2 * invEps * k * max n 1`. -/
def gridDenomI2 (invEps k n : ℕ) : ℕ := 2 * invEps * k * max n 1

theorem gridDenomI2_def (invEps k n : ℕ) :
    gridDenomI2 invEps k n = 2 * invEps * k * max n 1 := by rfl

theorem gridDenomI2_pos {invEps k : ℕ} (he : 0 < invEps) (hk : 0 < k) (n : ℕ) :
    0 < gridDenomI2 invEps k n := by
  rw [gridDenomI2_def]
  have hmax : 0 < max n 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right n 1)
  positivity

private noncomputable def yGridWeight {m : ℕ} (invEps k n : ℕ) (yTilde : Fin m → ℝ)
    (i : Fin m) : ℕ :=
  k * Nat.ceil (yTilde i * (2 * (invEps : ℝ) * ((max n 1 : ℕ) : ℝ)))

private noncomputable def sUpWeight {m : ℕ} (invEps k n : ℕ) (sType : Fin m → ℝ)
    (i : Fin m) : ℕ :=
  2 * invEps * Nat.ceil (sType i * ((k : ℝ) * ((max n 1 : ℕ) : ℝ)))

private noncomputable def sDownWeight {m : ℕ} (invEps k n : ℕ) (sType : Fin m → ℝ)
    (i : Fin m) : ℕ :=
  2 * invEps * Nat.floor (sType i * ((k : ℝ) * ((max n 1 : ℕ) : ℝ)))

private noncomputable def sHatUp (k n : ℕ) (x : ℝ) : ℝ :=
  (Nat.ceil (x * ((k : ℝ) * ((max n 1 : ℕ) : ℝ))) : ℝ) *
    (1 / ((k : ℝ) * ((max n 1 : ℕ) : ℝ)))

private noncomputable def sHatDown (k n : ℕ) (x : ℝ) : ℝ :=
  (Nat.floor (x * ((k : ℝ) * ((max n 1 : ℕ) : ℝ))) : ℝ) *
    (1 / ((k : ℝ) * ((max n 1 : ℕ) : ℝ)))

private def listFindSome {α β : Type*} (f : α → Option β) : List α → Option β
  | [] => none
  | a :: t => match f a with | some y => some y | none => listFindSome f t

private theorem listFindSome_eq_some {α β : Type*} {f : α → Option β} {l : List α} {y : β}
    (h : listFindSome f l = some y) : ∃ a ∈ l, f a = some y := by
  induction l with
  | nil => simp [listFindSome] at h
  | cons a t ih =>
    dsimp [listFindSome] at h; cases hfa : f a with
    | some z =>
      rw [hfa] at h; simp only [Option.some.injEq] at h; subst h
      exact ⟨a, List.mem_cons_self, hfa⟩
    | none =>
      rw [hfa] at h; obtain ⟨b, hb, hfb⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem a hb, hfb⟩

private theorem listFindSome_eq_none {α β : Type*} {f : α → Option β} {l : List α}
    (h : listFindSome f l = none) : ∀ a ∈ l, f a = none := by
  induction l with
  | nil => intro _ ha; simp at ha
  | cons a t ih =>
    dsimp [listFindSome] at h; cases hfa : f a with
    | some z => rw [hfa] at h; cases h
    | none =>
      rw [hfa] at h; intro b hb
      rcases List.mem_cons.mp hb with rfl | hb <;> [exact hfa; exact ih h b hb]

private def findFirstPair {A B : ℕ} {α : Type*} (f : Fin A → Fin B → Option α) : Option α :=
  listFindSome (fun a : Fin A ↦ listFindSome (f a) (List.finRange B)) (List.finRange A)

private theorem findFirstPair_eq_some {A B : ℕ} {α : Type*} {f : Fin A → Fin B → Option α}
    {x : α} (h : findFirstPair f = some x) : ∃ a b, f a b = some x := by
  obtain ⟨a, _, ha⟩ := listFindSome_eq_some h; obtain ⟨b, _, hb⟩ := listFindSome_eq_some ha
  exact ⟨a, b, hb⟩

private theorem findFirstPair_eq_none {A B : ℕ} {α : Type*} {f : Fin A → Fin B → Option α}
    (h : findFirstPair f = none) : ∀ a b, f a b = none :=
  fun a b ↦ listFindSome_eq_none (listFindSome_eq_none h a (List.mem_finRange a))
    b (List.mem_finRange b)

private noncomputable def runIP1 {m : ℕ} (n invEps k : ℕ) (sType : Fin m → ℝ) (ν : Fin m → ℕ)
    (δ : ℝ) (yTilde : Fin m → ℝ) : Option (BinConfigI2 sType ν δ) := by
  classical
  let M := gridDenomI2 invEps k n
  let dp := solveKnapsack2D true ν (yGridWeight invEps k n yTilde)
    (sUpWeight invEps k n sType) M (2 * M) sType
  exact findFirstPair (A := M) (B := 2 * M + 1) fun ι ι' ↦
    match dp ⟨ι.1, Nat.lt_succ_of_lt ι.2⟩ ι' with
    | none => none
    | some (_, c) =>
      if h : (∀ i, c i ≤ ν i) ∧ 1 ≤ itemSum sType c ∧ itemSum sType c < 1 + 3 * δ ∧
          (∑ i : Fin m, (c i : ℝ) * yTilde i) < 1 then
        some ⟨c, false, h.1, h.2.2.1, fun hb ↦ by cases hb⟩
      else none

private noncomputable def runIP2 {m : ℕ} (n invEps k : ℕ) (sType : Fin m → ℝ) (ν : Fin m → ℕ)
    (δ : ℝ) (yTilde : Fin m → ℝ) : Option (BinConfigI2 sType ν δ) := by
  classical
  let M := gridDenomI2 invEps k n
  let dp := solveKnapsack2D false ν (yGridWeight invEps k n yTilde)
    (sDownWeight invEps k n sType) M (2 * M) sType
  exact findFirstPair (A := M) (B := 2 * M + 1) fun ι ι' ↦
    if M ≤ ι'.1 then
      match dp ⟨ι.1, Nat.lt_succ_of_lt ι.2⟩ ι' with
      | none => none
      | some (_, c) =>
        if h : (∀ i, c i ≤ ν i) ∧ 1 ≤ itemSum sType c ∧ itemSum sType c < 1 + 3 * δ ∧
            (∑ i : Fin m, (c i : ℝ) * yTilde i) < 1 then
          some ⟨c, false, h.1, h.2.2.1, fun hb ↦ by cases hb⟩
        else none
    else none

private noncomputable def runIP3 {m : ℕ} (n invEps k : ℕ) (sType : Fin m → ℝ) (ν : Fin m → ℕ)
    (δ : ℝ) (yTilde : Fin m → ℝ) (z₁ z₂ : ℝ) : Option (BinConfigI2 sType ν δ) := by
  classical
  let M := gridDenomI2 invEps k n
  let dp := solveKnapsack2D true ν (yGridWeight invEps k n yTilde)
    (sDownWeight invEps k n sType) M M sType
  exact findFirstPair (A := M) (B := M + 1) fun ι ι' ↦
    match dp ⟨ι.1, Nat.lt_succ_of_lt ι.2⟩ ι' with
    | none => none
    | some (_, c) =>
      if h : (∀ i, c i ≤ ν i) ∧ itemSum sType c < 1 ∧ itemSum sType c < 1 + 3 * δ ∧
          (∑ i : Fin m, (c i : ℝ) * yTilde i) + (1 - itemSum sType c) * z₁ + z₂ < 1 then
        some ⟨c, true, h.1, h.2.2.1, fun _ ↦ h.2.1⟩
      else none

/-- **Approximate separation oracle** (`GRBC_arxiv.tex` Section 5.3): runs `IP¹`, `IP²`, and
`IP³` to return either a violating configuration or `none` (certifying `(1 + ε)(yTilde, z₁, z₂)` is
dual feasible). -/
noncomputable def approxSepOracle {m : ℕ} (n invEps k : ℕ) (sType : Fin m → ℝ) (ν : Fin m → ℕ)
    (δ : ℝ) (yTilde : Fin m → ℝ) (z₁ z₂ : ℝ) : Option (BinConfigI2 sType ν δ) :=
  match runIP1 n invEps k sType ν δ yTilde with
  | some c => some c
  | none =>
    match runIP2 n invEps k sType ν δ yTilde with
    | some c => some c
    | none => runIP3 n invEps k sType ν δ yTilde z₁ z₂

/-- Total DP transitions plus table-pair scans executed by `approxSepOracle`. -/
noncomputable def approxSepOracleSteps {m : ℕ} (n invEps k : ℕ) (sType : Fin m → ℝ)
    (ν : Fin m → ℕ) (yTilde : Fin m → ℝ) : ℕ :=
  let M := gridDenomI2 invEps k n
  solveKnapsack2D_steps true ν (yGridWeight invEps k n yTilde) (sUpWeight invEps k n sType)
      M (2 * M) sType +
    solveKnapsack2D_steps false ν (yGridWeight invEps k n yTilde) (sDownWeight invEps k n sType)
      M (2 * M) sType +
    solveKnapsack2D_steps true ν (yGridWeight invEps k n yTilde) (sDownWeight invEps k n sType)
      M M sType +
    M * (2 * M + 1) + M * (2 * M + 1) + M * (M + 1)

/-- Full separation oracle outcome handling negative variables and configuration violations. -/
inductive SepOracleOutcome {m : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ) (δ : ℝ) where
  | dualApproxFeasible
  | violatedNegVar (v : Fin m ⊕ Fin 2)
  | violatedConfig (c : BinConfigI2 sType ν δ)

/-- Full separation oracle: checks nonnegativity of `(yTilde, z₁, z₂)`, then runs
`approxSepOracle`. -/
noncomputable def fullSepOracle {m : ℕ} (n invEps k : ℕ) (sType : Fin m → ℝ) (ν : Fin m → ℕ)
    (δ : ℝ) (yTilde : Fin m → ℝ) (z₁ z₂ : ℝ) : SepOracleOutcome sType ν δ := by
  classical
  exact match listFindSome (fun i : Fin m ↦ if yTilde i < 0 then some (Sum.inl i) else none)
      (List.finRange m) with
  | some v => SepOracleOutcome.violatedNegVar v
  | none =>
    if z₁ < 0 then SepOracleOutcome.violatedNegVar (.inr 0)
    else if z₂ < 0 then SepOracleOutcome.violatedNegVar (.inr 1)
    else match approxSepOracle n invEps k sType ν δ yTilde z₁ z₂ with
      | some c => SepOracleOutcome.violatedConfig c
      | none => SepOracleOutcome.dualApproxFeasible

private theorem runIP1_sound {m n invEps k : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ}
    {δ : ℝ} {yTilde : Fin m → ℝ} {z₁ z₂ : ℝ} {c : BinConfigI2 sType ν δ}
    (h : runIP1 n invEps k sType ν δ yTilde = some c) :
    (lpMatrixI2 sType ν δ *ᵥ packDualVar yTilde z₁ z₂) c < lpRHS_I2 sType ν δ c := by
  classical dsimp only [runIP1] at h; obtain ⟨ι, ι', hpair⟩ := findFirstPair_eq_some h
  cases hdp : solveKnapsack2D true ν (yGridWeight invEps k n yTilde)
      (sUpWeight invEps k n sType) (gridDenomI2 invEps k n) (2 * gridDenomI2 invEps k n)
      sType ⟨ι.1, Nat.lt_succ_of_lt ι.2⟩ ι' with
  | none => simp [hdp] at hpair
  | some p =>
    rw [hdp] at hpair; dsimp only at hpair; split_ifs at hpair with hcond
    simp only [Option.some.injEq] at hpair; subst hpair
    rw [lpRHS_I2_apply_of_isUnitReward (BinConfigI2.isUnitReward_iff.mpr (Or.inr hcond.2.1)),
      lpMatrixI2_mulVec_packDualVar, BinConfigI2.sandSpace_of_false rfl]
    simpa using hcond.2.2.2

private theorem runIP2_sound {m n invEps k : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ}
    {δ : ℝ} {yTilde : Fin m → ℝ} {z₁ z₂ : ℝ} {c : BinConfigI2 sType ν δ}
    (h : runIP2 n invEps k sType ν δ yTilde = some c) :
    (lpMatrixI2 sType ν δ *ᵥ packDualVar yTilde z₁ z₂) c < lpRHS_I2 sType ν δ c := by
  classical dsimp only [runIP2] at h; obtain ⟨ι, ι', hpair⟩ := findFirstPair_eq_some h
  split_ifs at hpair with hge
  cases hdp : solveKnapsack2D false ν (yGridWeight invEps k n yTilde)
      (sDownWeight invEps k n sType) (gridDenomI2 invEps k n) (2 * gridDenomI2 invEps k n)
      sType ⟨ι.1, Nat.lt_succ_of_lt ι.2⟩ ι' with
  | none => simp [hdp] at hpair
  | some p =>
    rw [hdp] at hpair; dsimp only at hpair; split_ifs at hpair with hcond
    simp only [Option.some.injEq] at hpair; subst hpair
    rw [lpRHS_I2_apply_of_isUnitReward (BinConfigI2.isUnitReward_iff.mpr (Or.inr hcond.2.1)),
      lpMatrixI2_mulVec_packDualVar, BinConfigI2.sandSpace_of_false rfl]
    simpa using hcond.2.2.2

private theorem runIP3_sound {m n invEps k : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ}
    {δ : ℝ} {yTilde : Fin m → ℝ} {z₁ z₂ : ℝ} {c : BinConfigI2 sType ν δ}
    (h : runIP3 n invEps k sType ν δ yTilde z₁ z₂ = some c) :
    (lpMatrixI2 sType ν δ *ᵥ packDualVar yTilde z₁ z₂) c < lpRHS_I2 sType ν δ c := by
  classical dsimp only [runIP3] at h; obtain ⟨ι, ι', hpair⟩ := findFirstPair_eq_some h
  cases hdp : solveKnapsack2D true ν (yGridWeight invEps k n yTilde)
      (sDownWeight invEps k n sType) (gridDenomI2 invEps k n) (gridDenomI2 invEps k n)
      sType ⟨ι.1, Nat.lt_succ_of_lt ι.2⟩ ι' with
  | none => simp [hdp] at hpair
  | some p =>
    rw [hdp] at hpair; dsimp only at hpair; split_ifs at hpair with hcond
    simp only [Option.some.injEq] at hpair; subst hpair
    rw [lpRHS_I2_apply_of_isUnitReward (BinConfigI2.isUnitReward_iff.mpr (Or.inl rfl)),
      lpMatrixI2_mulVec_packDualVar, BinConfigI2.sandSpace_of_true rfl]
    simpa using hcond.2.2.2

/-- **Soundness of `approxSepOracle`**: any returned `some c` genuinely violates its dual LP
constraint at `(yTilde, z₁, z₂)`. -/
theorem approxSepOracle_sound {m n invEps k : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ}
    {δ : ℝ} {yTilde : Fin m → ℝ} {z₁ z₂ : ℝ} {c : BinConfigI2 sType ν δ}
    (h : approxSepOracle n invEps k sType ν δ yTilde z₁ z₂ = some c) :
    (lpMatrixI2 sType ν δ *ᵥ packDualVar yTilde z₁ z₂) c < lpRHS_I2 sType ν δ c := by
  dsimp only [approxSepOracle] at h
  cases h1 : runIP1 n invEps k sType ν δ yTilde with
  | some c₁ => rw [h1] at h; simp only [Option.some.injEq] at h; subst h; exact runIP1_sound h1
  | none =>
    rw [h1] at h; cases h2 : runIP2 n invEps k sType ν δ yTilde with
    | some c₂ => rw [h2] at h; simp only [Option.some.injEq] at h; subst h; exact runIP2_sound h2
    | none => rw [h2] at h; exact runIP3_sound h

private theorem max_n_one_pos (n : ℕ) : (0 : ℝ) < (max n 1 : ℕ) := by
  exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right n 1)

private theorem sum_grid_div_eq {m : ℕ} (M : ℕ) (w c : Fin m → ℕ) (h : Fin m → ℝ)
    (hw : ∀ i, (w i : ℝ) / (M : ℝ) = h i) :
    ((∑ i : Fin m, c i * w i : ℕ) : ℝ) / (M : ℝ) = ∑ i : Fin m, (c i : ℝ) * h i := by
  push_cast; rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_div_assoc, hw i]

private theorem sum_yGrid_eq_round {m n invEps k : ℕ} (he : 0 < invEps) (hk : 0 < k)
    (yTilde : Fin m → ℝ) (c : Fin m → ℕ) :
    ((∑ i : Fin m, c i * yGridWeight invEps k n yTilde i : ℕ) : ℝ) /
        (gridDenomI2 invEps k n : ℝ) =
      ∑ i : Fin m, (c i : ℝ) * roundDualVar invEps (max n 1) (yTilde i) :=
  sum_grid_div_eq _ _ c _ fun i ↦ by
    have hne := (max_n_one_pos n).ne'
    rw [gridDenomI2_def, roundDualVar_def]; dsimp only [yGridWeight]; push_cast
    field_simp [show (invEps : ℝ) ≠ 0 by exact_mod_cast he.ne',
      show (k : ℝ) ≠ 0 by exact_mod_cast hk.ne', hne]

private theorem sum_sUp_eq_sHatUp {m n invEps k : ℕ} (he : 0 < invEps) (hk : 0 < k)
    (sType : Fin m → ℝ) (c : Fin m → ℕ) :
    ((∑ i : Fin m, c i * sUpWeight invEps k n sType i : ℕ) : ℝ) /
        (gridDenomI2 invEps k n : ℝ) =
      ∑ i : Fin m, (c i : ℝ) * sHatUp k n (sType i) :=
  sum_grid_div_eq _ _ c _ fun i ↦ by
    have hne := (max_n_one_pos n).ne'
    rw [gridDenomI2_def]; dsimp only [sUpWeight, sHatUp]; push_cast
    field_simp [show (invEps : ℝ) ≠ 0 by exact_mod_cast he.ne',
      show (k : ℝ) ≠ 0 by exact_mod_cast hk.ne', hne]

private theorem sum_sDown_eq_sHatDown {m n invEps k : ℕ} (he : 0 < invEps) (hk : 0 < k)
    (sType : Fin m → ℝ) (c : Fin m → ℕ) :
    ((∑ i : Fin m, c i * sDownWeight invEps k n sType i : ℕ) : ℝ) /
        (gridDenomI2 invEps k n : ℝ) =
      ∑ i : Fin m, (c i : ℝ) * sHatDown k n (sType i) :=
  sum_grid_div_eq _ _ c _ fun i ↦ by
    have hne := (max_n_one_pos n).ne'
    rw [gridDenomI2_def]; dsimp only [sDownWeight, sHatDown]; push_cast
    field_simp [show (invEps : ℝ) ≠ 0 by exact_mod_cast he.ne',
      show (k : ℝ) ≠ 0 by exact_mod_cast hk.ne', hne]

private theorem le_sHatUp {k : ℕ} (hk : 0 < k) (n : ℕ) (x : ℝ) : x ≤ sHatUp k n x := by
  have hden : 0 < (k : ℝ) * ((max n 1 : ℕ) : ℝ) := mul_pos (by exact_mod_cast hk) (max_n_one_pos n)
  dsimp only [sHatUp]; rw [mul_one_div, le_div_iff₀ hden]; exact Nat.le_ceil _

private theorem sHatDown_le {k : ℕ} (hk : 0 < k) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    sHatDown k n x ≤ x := by
  have hden : 0 < (k : ℝ) * ((max n 1 : ℕ) : ℝ) :=
    mul_pos (by exact_mod_cast hk) (max_n_one_pos n)
  dsimp only [sHatDown]; rw [mul_one_div, div_le_iff₀ hden]
  exact Nat.floor_le (mul_nonneg hx hden.le)

private theorem sum_y_le_round {m n invEps : ℕ} (he : 0 < invEps) (yTilde : Fin m → ℝ)
    (c : Fin m → ℕ) :
    (∑ i : Fin m, (c i : ℝ) * yTilde i) ≤
      ∑ i : Fin m, (c i : ℝ) * roundDualVar invEps (max n 1) (yTilde i) :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (le_roundDualVar he (lt_of_lt_of_le Nat.zero_lt_one (le_max_right n 1)) (yTilde i))
    (Nat.cast_nonneg _)

private theorem sum_counts_mul_inv_le {m n k : ℕ} (hk : 0 < k) {δ : ℝ} (hδ : δ = 1 / (k : ℝ))
    {c : Fin m → ℕ} (hcnt : (∑ i : Fin m, c i) ≤ max n 1) :
    (∑ i : Fin m, (c i : ℝ)) * (δ / ((max n 1 : ℕ) : ℝ)) ≤ δ := by
  have hmax := max_n_one_pos n; have hδnn : 0 ≤ δ := by rw [hδ]; positivity
  have hcnt_r : (∑ i : Fin m, (c i : ℝ)) ≤ ((max n 1 : ℕ) : ℝ) := by exact_mod_cast hcnt
  exact (mul_le_mul_of_nonneg_right hcnt_r (div_nonneg hδnn hmax.le)).trans_eq (by field_simp)

private theorem sum_sHatUp_lt_add_delta {m n k : ℕ} (hk : 0 < k) {sType : Fin m → ℝ}
    (hs : ∀ i, 0 ≤ sType i) {δ : ℝ} (hδ : δ = 1 / (k : ℝ)) {c : Fin m → ℕ}
    (hcnt : (∑ i : Fin m, c i) ≤ max n 1) :
    (∑ i : Fin m, (c i : ℝ) * sHatUp k n (sType i)) ≤ itemSum sType c + δ := by
  have hmax := max_n_one_pos n
  have hden : 0 < (k : ℝ) * ((max n 1 : ℕ) : ℝ) := mul_pos (by exact_mod_cast hk) hmax
  have hterm : ∀ i : Fin m,
      (c i : ℝ) * sHatUp k n (sType i) ≤ (c i : ℝ) * (sType i + δ / ((max n 1 : ℕ) : ℝ)) := by
    intro i; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hlt : sHatUp k n (sType i) < sType i + 1 / ((k : ℝ) * ((max n 1 : ℕ) : ℝ)) := by
      dsimp only [sHatUp]
      calc _ < (sType i * ((k : ℝ) * ((max n 1 : ℕ) : ℝ)) + 1) *
              (1 / ((k : ℝ) * ((max n 1 : ℕ) : ℝ))) :=
            mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (mul_nonneg (hs i) hden.le))
              (one_div_pos.mpr hden)
        _ = _ := by field_simp
    have hfrac : 1 / ((k : ℝ) * ((max n 1 : ℕ) : ℝ)) = δ / ((max n 1 : ℕ) : ℝ) := by
      rw [hδ]; ring
    exact (hfrac ▸ hlt).le
  have hsum1 : (∑ i : Fin m, (c i : ℝ) * sHatUp k n (sType i)) ≤
      ∑ i : Fin m, (c i : ℝ) * (sType i + δ / ((max n 1 : ℕ) : ℝ)) :=
    Finset.sum_le_sum fun i _ ↦ hterm i
  have hsplit : (∑ i : Fin m, (c i : ℝ) * (sType i + δ / ((max n 1 : ℕ) : ℝ))) =
      itemSum sType c + (∑ i : Fin m, (c i : ℝ)) * (δ / ((max n 1 : ℕ) : ℝ)) := by
    simp only [itemSum_def, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  linarith [sum_counts_mul_inv_le hk hδ hcnt]

private theorem itemSum_sub_delta_lt_sum_sHatDown {m n k : ℕ} (hk : 0 < k) (sType : Fin m → ℝ)
    {δ : ℝ} (hδ : δ = 1 / (k : ℝ)) {c : Fin m → ℕ} (hcne : c ≠ fun _ ↦ 0)
    (hcnt : (∑ i : Fin m, c i) ≤ max n 1) :
    itemSum sType c - δ < ∑ i : Fin m, (c i : ℝ) * sHatDown k n (sType i) := by
  have hmax := max_n_one_pos n
  have hden : 0 < (k : ℝ) * ((max n 1 : ℕ) : ℝ) := mul_pos (by exact_mod_cast hk) hmax
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, 0 < c i₀ := by
    by_contra hnone; push Not at hnone; exact hcne (funext fun i ↦ Nat.eq_zero_of_le_zero (hnone i))
  have hlt_pt : ∀ i : Fin m, sType i - δ / ((max n 1 : ℕ) : ℝ) < sHatDown k n (sType i) := by
    intro i
    have hfl : sType i * ((k : ℝ) * ((max n 1 : ℕ) : ℝ)) - 1 <
        (Nat.floor (sType i * ((k : ℝ) * ((max n 1 : ℕ) : ℝ))) : ℝ) := by
      linarith [Nat.lt_floor_add_one (sType i * ((k : ℝ) * ((max n 1 : ℕ) : ℝ)))]
    have hfrac : 1 / ((k : ℝ) * ((max n 1 : ℕ) : ℝ)) = δ / ((max n 1 : ℕ) : ℝ) := by
      rw [hδ]; ring
    rw [← hfrac]; dsimp only [sHatDown]
    calc sType i - 1 / ((k : ℝ) * ((max n 1 : ℕ) : ℝ))
        = (sType i * ((k : ℝ) * ((max n 1 : ℕ) : ℝ)) - 1) *
            (1 / ((k : ℝ) * ((max n 1 : ℕ) : ℝ))) := by field_simp
      _ < _ := mul_lt_mul_of_pos_right hfl (one_div_pos.mpr hden)
  have hsum_lt := Finset.sum_lt_sum
    (fun i _ ↦ mul_le_mul_of_nonneg_left (hlt_pt i).le (Nat.cast_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hlt_pt i₀) (by exact_mod_cast hi₀)⟩
  have hsplit : (∑ i : Fin m, (c i : ℝ) * (sType i - δ / ((max n 1 : ℕ) : ℝ))) =
      itemSum sType c - (∑ i : Fin m, (c i : ℝ)) * (δ / ((max n 1 : ℕ) : ℝ)) := by
    simp only [itemSum_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  linarith [sum_counts_mul_inv_le hk hδ hcnt]

private theorem dp_yGrid_lt_one {m n invEps k : ℕ} (he : 0 < invEps) (hk : 0 < k)
    (yTilde : Fin m → ℝ) {c : Fin m → ℕ} {ι : ℕ} (hι_lt : ι < gridDenomI2 invEps k n)
    (hcw1 : ∑ i : Fin m, c i * yGridWeight invEps k n yTilde i = ι) :
    (∑ i : Fin m, (c i : ℝ) * roundDualVar invEps (max n 1) (yTilde i)) < 1 ∧
      (∑ i : Fin m, (c i : ℝ) * yTilde i) < 1 := by
  have hMpos_r : (0 : ℝ) < gridDenomI2 invEps k n := by exact_mod_cast gridDenomI2_pos he hk n
  have h1 : (∑ i : Fin m, (c i : ℝ) * roundDualVar invEps (max n 1) (yTilde i)) < 1 := by
    rw [← sum_yGrid_eq_round he hk, hcw1]; exact (div_lt_one hMpos_r).mpr (by exact_mod_cast hι_lt)
  exact ⟨h1, (sum_y_le_round (n := n) he yTilde c).trans_lt h1⟩

private theorem one_add_mul_delta_le_two {k a : ℕ} (hk : 3 ≤ k) (ha : a ≤ 3) {δ : ℝ}
    (hδ : δ = 1 / (k : ℝ)) : 1 + (a : ℝ) * δ ≤ 2 := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have ha' : (a : ℝ) ≤ 3 := by exact_mod_cast ha
  rw [hδ]
  have hle : (a : ℝ) * (1 / (k : ℝ)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  linarith

private theorem runIP1_none_cons3 {m n invEps k : ℕ} (he : 0 < invEps) (hk : 3 ≤ k)
    {sType : Fin m → ℝ} (hs : ∀ i, 0 ≤ sType i) {ν : Fin m → ℕ}
    (hνsum : (∑ i : Fin m, ν i) ≤ max n 1) {δ : ℝ} (hδ : δ = 1 / (k : ℝ))
    {yTilde : Fin m → ℝ} (h1 : runIP1 n invEps k sType ν δ yTilde = none)
    {c' : Fin m → ℕ} (hc'le : ∀ i, c' i ≤ ν i)
    (hlo : 1 ≤ itemSum sType c') (hhi : itemSum sType c' < 1 + δ) :
    1 ≤ ∑ i : Fin m, (c' i : ℝ) * roundDualVar invEps (max n 1) (yTilde i) := by
  classical by_contra hlt; rw [not_le] at hlt
  have hk_pos : 0 < k := by omega
  have hMpos_r : (0 : ℝ) < gridDenomI2 invEps k n := by exact_mod_cast gridDenomI2_pos he hk_pos n
  let ι : ℕ := ∑ i : Fin m, c' i * yGridWeight invEps k n yTilde i
  let ι' : ℕ := ∑ i : Fin m, c' i * sUpWeight invEps k n sType i
  have hι_lt : ι < gridDenomI2 invEps k n := Nat.cast_lt (α := ℝ).mp
    ((div_lt_one hMpos_r).mp (by rw [sum_yGrid_eq_round he hk_pos]; exact hlt))
  have hsHat_lt : (∑ i : Fin m, (c' i : ℝ) * sHatUp k n (sType i)) < 1 + 2 * δ := by
    have hcnt' := (Finset.sum_le_sum fun i _ ↦ hc'le i).trans hνsum
    linarith [sum_sHatUp_lt_add_delta hk_pos hs hδ hcnt']
  have hι'_le : ι' ≤ 2 * gridDenomI2 invEps k n := by
    have h2δ : 1 + (2 : ℝ) * δ ≤ 2 := one_add_mul_delta_le_two hk (a := 2) (by omega) hδ
    have hdiv : (ι' : ℝ) ≤ ((2 * gridDenomI2 invEps k n : ℕ) : ℝ) := by
      push_cast; rw [← div_le_iff₀ hMpos_r, sum_sUp_eq_sHatUp he hk_pos]; linarith
    exact Nat.cast_le (α := ℝ).mp hdiv
  obtain ⟨val, c, hc_eq, hopt⟩ := solveKnapsack2D_optimal true ν (yGridWeight invEps k n yTilde)
    (sUpWeight invEps k n sType) (gridDenomI2 invEps k n) (2 * gridDenomI2 invEps k n) sType
    ⟨ι, Nat.lt_succ_of_lt hι_lt⟩ ⟨ι', Nat.lt_succ_of_le hι'_le⟩ hc'le rfl rfl
  obtain ⟨hcle, hcw1, hcw2, hcobj⟩ := solveKnapsack2D_sound true hc_eq
  have hitem_lo : 1 ≤ itemSum sType c := by
    simp only [↓reduceIte, ← itemSum_def] at hopt
    rw [itemSum_def, hcobj]; exact hlo.trans hopt
  have hitem_hi : itemSum sType c < 1 + 3 * δ := by
    have hle_hat : itemSum sType c ≤ ∑ i : Fin m, (c i : ℝ) * sHatUp k n (sType i) := by
      rw [itemSum_def]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_sHatUp hk_pos n (sType i))
        (Nat.cast_nonneg _)
    have heq_hat : (∑ i : Fin m, (c i : ℝ) * sHatUp k n (sType i)) =
        ∑ i : Fin m, (c' i : ℝ) * sHatUp k n (sType i) := by
      rw [← sum_sUp_eq_sHatUp he hk_pos, hcw2, ← sum_sUp_eq_sHatUp he hk_pos]
    have hδ_pos : 0 < δ := by rw [hδ]; positivity
    linarith
  have hy_lt := (dp_yGrid_lt_one he hk_pos yTilde hι_lt hcw1).2
  dsimp only [runIP1] at h1
  have hnone := findFirstPair_eq_none h1 ⟨ι, hι_lt⟩ ⟨ι', Nat.lt_succ_of_le hι'_le⟩
  dsimp only at hnone; rw [hc_eq] at hnone; dsimp only at hnone
  split_ifs at hnone with hcond; exact absurd ⟨hcle, hitem_lo, hitem_hi, hy_lt⟩ hcond

private theorem runIP2_none_cons3 {m n invEps k : ℕ} (he : 0 < invEps) (hk : 3 ≤ k)
    {sType : Fin m → ℝ} (hs : ∀ i, 0 ≤ sType i) {ν : Fin m → ℕ}
    (hνsum : (∑ i : Fin m, ν i) ≤ max n 1) {δ : ℝ} (hδ : δ = 1 / (k : ℝ))
    {yTilde : Fin m → ℝ} (h2 : runIP2 n invEps k sType ν δ yTilde = none)
    {c' : Fin m → ℕ} (hc'le : ∀ i, c' i ≤ ν i)
    (hlo : 1 + δ ≤ itemSum sType c') (hhi : itemSum sType c' < 1 + 3 * δ) :
    1 ≤ ∑ i : Fin m, (c' i : ℝ) * roundDualVar invEps (max n 1) (yTilde i) := by
  classical by_contra hlt; rw [not_le] at hlt
  have hk_pos : 0 < k := by omega
  have hMpos_r : (0 : ℝ) < gridDenomI2 invEps k n := by exact_mod_cast gridDenomI2_pos he hk_pos n
  let ι : ℕ := ∑ i : Fin m, c' i * yGridWeight invEps k n yTilde i
  let ι' : ℕ := ∑ i : Fin m, c' i * sDownWeight invEps k n sType i
  have hι_lt : ι < gridDenomI2 invEps k n := Nat.cast_lt (α := ℝ).mp
    ((div_lt_one hMpos_r).mp (by rw [sum_yGrid_eq_round he hk_pos]; exact hlt))
  have hδ_pos : 0 < δ := by rw [hδ]; positivity
  have hne0 : c' ≠ fun _ ↦ 0 := fun h0 ↦ by rw [h0, itemSum_zero] at hlo; linarith
  have hsHat_gt : 1 < ∑ i : Fin m, (c' i : ℝ) * sHatDown k n (sType i) := by
    linarith [itemSum_sub_delta_lt_sum_sHatDown hk_pos sType hδ hne0
      ((Finset.sum_le_sum fun i _ ↦ hc'le i).trans hνsum)]
  have hM_le_ι' : gridDenomI2 invEps k n ≤ ι' :=
    (Nat.cast_lt (α := ℝ).mp ((one_lt_div hMpos_r).mp
      (by rw [sum_sDown_eq_sHatDown he hk_pos]; exact hsHat_gt))).le
  have hι'_le : ι' ≤ 2 * gridDenomI2 invEps k n := by
    have hle_sum : (∑ i : Fin m, (c' i : ℝ) * sHatDown k n (sType i)) ≤ itemSum sType c' := by
      rw [itemSum_def]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (sHatDown_le hk_pos n (hs i))
        (Nat.cast_nonneg _)
    have h3δ : 1 + (3 : ℝ) * δ ≤ 2 := one_add_mul_delta_le_two hk (a := 3) le_rfl hδ
    have hdiv : (ι' : ℝ) ≤ ((2 * gridDenomI2 invEps k n : ℕ) : ℝ) := by
      push_cast; rw [← div_le_iff₀ hMpos_r, sum_sDown_eq_sHatDown he hk_pos]; linarith
    exact Nat.cast_le (α := ℝ).mp hdiv
  obtain ⟨val, c, hc_eq, hopt⟩ := solveKnapsack2D_optimal false ν (yGridWeight invEps k n yTilde)
    (sDownWeight invEps k n sType) (gridDenomI2 invEps k n) (2 * gridDenomI2 invEps k n) sType
    ⟨ι, Nat.lt_succ_of_lt hι_lt⟩ ⟨ι', Nat.lt_succ_of_le hι'_le⟩ hc'le rfl rfl
  obtain ⟨hcle, hcw1, hcw2, hcobj⟩ := solveKnapsack2D_sound false hc_eq
  have hitem_lo : 1 ≤ itemSum sType c := by
    have hle_hat : (∑ i : Fin m, (c i : ℝ) * sHatDown k n (sType i)) ≤ itemSum sType c := by
      rw [itemSum_def]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (sHatDown_le hk_pos n (hs i))
        (Nat.cast_nonneg _)
    have heq_hat : (∑ i : Fin m, (c i : ℝ) * sHatDown k n (sType i)) =
        (ι' : ℝ) / (gridDenomI2 invEps k n : ℝ) := by rw [← sum_sDown_eq_sHatDown he hk_pos, hcw2]
    have h1_le : (1 : ℝ) ≤ (ι' : ℝ) / (gridDenomI2 invEps k n : ℝ) :=
      (one_le_div hMpos_r).mpr (by exact_mod_cast hM_le_ι')
    linarith
  have hitem_hi : itemSum sType c < 1 + 3 * δ := by
    simp only [Bool.false_eq_true, ↓reduceIte, ← itemSum_def] at hopt
    rw [itemSum_def, hcobj]; exact hopt.trans_lt hhi
  have hy_lt := (dp_yGrid_lt_one he hk_pos yTilde hι_lt hcw1).2
  dsimp only [runIP2] at h2
  have hnone := findFirstPair_eq_none h2 ⟨ι, hι_lt⟩ ⟨ι', Nat.lt_succ_of_le hι'_le⟩
  dsimp only at hnone; rw [ite_eq_left hM_le_ι', hc_eq] at hnone
  dsimp only at hnone; split_ifs at hnone with hcond
  exact absurd ⟨hcle, hitem_lo, hitem_hi, hy_lt⟩ hcond

private theorem runIP3_none_cons2 {m n invEps k : ℕ} (he : 0 < invEps) (hk : 3 ≤ k)
    {sType : Fin m → ℝ} (hs : ∀ i, 0 ≤ sType i) {ν : Fin m → ℕ}
    (hνsum : (∑ i : Fin m, ν i) ≤ max n 1) {δ : ℝ} (hδ : δ = 1 / (k : ℝ))
    {yTilde : Fin m → ℝ} {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (h1 : runIP1 n invEps k sType ν δ yTilde = none)
    (h3 : runIP3 n invEps k sType ν δ yTilde z₁ z₂ = none)
    {c' : BinConfigI2 sType ν δ} (hc'sand : c'.useSand = true) :
    1 ≤ (∑ i : Fin m, (c'.counts i : ℝ) * roundDualVar invEps (max n 1) (yTilde i)) +
        c'.sandSpace * z₁ + z₂ := by
  classical by_contra hlt; rw [not_le] at hlt
  have hk_pos : 0 < k := by omega
  have hMpos_r : (0 : ℝ) < gridDenomI2 invEps k n := by exact_mod_cast gridDenomI2_pos he hk_pos n
  have hsand_pos : 0 < c'.sandSpace := (c'.sandSpace_pos_iff).mpr hc'sand
  have hcons3_lt :
      (∑ i : Fin m, (c'.counts i : ℝ) * roundDualVar invEps (max n 1) (yTilde i)) < 1 := by
    have hnn : 0 ≤ c'.sandSpace * z₁ + z₂ := add_nonneg (mul_nonneg hsand_pos.le hz₁) hz₂; linarith
  let ι : ℕ := ∑ i : Fin m, c'.counts i * yGridWeight invEps k n yTilde i
  let ι' : ℕ := ∑ i : Fin m, c'.counts i * sDownWeight invEps k n sType i
  have hι_lt : ι < gridDenomI2 invEps k n := Nat.cast_lt (α := ℝ).mp
    ((div_lt_one hMpos_r).mp (by rw [sum_yGrid_eq_round he hk_pos]; exact hcons3_lt))
  have hι'_le : ι' ≤ gridDenomI2 invEps k n := by
    have hc'sum_lt1 := c'.itemSum_lt_one_of_useSand hc'sand
    have hle_sum : (∑ i : Fin m, (c'.counts i : ℝ) * sHatDown k n (sType i)) ≤
        itemSum sType c'.counts := by
      rw [itemSum_def]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (sHatDown_le hk_pos n (hs i))
        (Nat.cast_nonneg _)
    have hdiv : (ι' : ℝ) ≤ (gridDenomI2 invEps k n : ℝ) := by
      rw [← div_le_one hMpos_r, sum_sDown_eq_sHatDown he hk_pos]; linarith
    exact Nat.cast_le (α := ℝ).mp hdiv
  obtain ⟨val, c, hc_eq, hopt⟩ := solveKnapsack2D_optimal true ν (yGridWeight invEps k n yTilde)
    (sDownWeight invEps k n sType) (gridDenomI2 invEps k n) (gridDenomI2 invEps k n) sType
    ⟨ι, Nat.lt_succ_of_lt hι_lt⟩ ⟨ι', Nat.lt_succ_of_le hι'_le⟩ c'.counts_le rfl rfl
  obtain ⟨hcle, hcw1, hcw2, hcobj⟩ := solveKnapsack2D_sound true hc_eq
  have hitem_ge : itemSum sType c'.counts ≤ itemSum sType c := by
    simp only [↓reduceIte] at hopt; simp only [itemSum_def, hcobj] at hopt ⊢; exact hopt
  have hy_round_eq : (∑ i : Fin m, (c i : ℝ) * roundDualVar invEps (max n 1) (yTilde i)) =
      ∑ i : Fin m, (c'.counts i : ℝ) * roundDualVar invEps (max n 1) (yTilde i) := by
    rw [← sum_yGrid_eq_round he hk_pos, hcw1, ← sum_yGrid_eq_round he hk_pos]
  have hy_lt := (dp_yGrid_lt_one he hk_pos yTilde hι_lt hcw1).2
  have hδ_pos : 0 < δ := by rw [hδ]; positivity
  by_cases hlt1 : itemSum sType c < 1
  · have hy_le := sum_y_le_round (n := n) he yTilde c
    have hcons2_c : (∑ i : Fin m, (c i : ℝ) * yTilde i) + (1 - itemSum sType c) * z₁ + z₂ < 1 := by
      have hz1_le : (1 - itemSum sType c) * z₁ ≤ c'.sandSpace * z₁ := by
        rw [c'.sandSpace_of_true hc'sand]
        exact mul_le_mul_of_nonneg_right (sub_le_sub_left hitem_ge 1) hz₁
      linarith
    dsimp only [runIP3] at h3
    have hnone := findFirstPair_eq_none h3 ⟨ι, hι_lt⟩ ⟨ι', Nat.lt_succ_of_le hι'_le⟩
    dsimp only at hnone; rw [hc_eq] at hnone; dsimp only at hnone
    split_ifs at hnone with hcond; exact absurd ⟨hcle, hlt1, by linarith, hcons2_c⟩ hcond
  · rw [not_lt] at hlt1
    have hne0 : c ≠ fun _ ↦ 0 := fun h0 ↦ by rw [h0, itemSum_zero] at hlt1; linarith
    have hcnt : (∑ i : Fin m, c i) ≤ max n 1 := (Finset.sum_le_sum fun i _ ↦ hcle i).trans hνsum
    have hhat_le1 : (∑ i : Fin m, (c i : ℝ) * sHatDown k n (sType i)) ≤ 1 := by
      rw [← sum_sDown_eq_sHatDown he hk_pos, hcw2]
      exact (div_le_one hMpos_r).mpr (by exact_mod_cast hι'_le)
    have hlt_δ : itemSum sType c < 1 + δ := by
      linarith [itemSum_sub_delta_lt_sum_sHatDown hk_pos sType hδ hne0 hcnt]
    linarith [runIP1_none_cons3 he hk hs hνsum hδ h1 hcle hlt1 hlt_δ]

/-- **Completeness of `approxSepOracle`**: when `approxSepOracle` returns `none` on nonnegative
`(yTilde, z₁, z₂)`, `(1 + 1 / invEps) • (yTilde, z₁, z₂)` is genuinely dual LP feasible. -/
theorem approxSepOracle_complete {m n invEps k : ℕ} (he : 1 ≤ invEps) (hk : 3 ≤ k)
    {sType : Fin m → ℝ} (hs : ∀ i, 0 ≤ sType i) {ν : Fin m → ℕ}
    (hνsum : (∑ i : Fin m, ν i) ≤ max n 1) {δ : ℝ} (hδ : δ = 1 / (k : ℝ))
    {yTilde : Fin m → ℝ} (hyTilde : ∀ i, 0 ≤ yTilde i) {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁)
    (hz₂ : 0 ≤ z₂) (hnone : approxSepOracle n invEps k sType ν δ yTilde z₁ z₂ = none) :
    LinearProgramming.IsIneqPrimalFeasible (lpMatrixI2 sType ν δ) (lpRHS_I2 sType ν δ)
      ((1 + 1 / (invEps : ℝ)) • packDualVar yTilde z₁ z₂) := by
  dsimp only [approxSepOracle] at hnone
  cases h1 : runIP1 n invEps k sType ν δ yTilde with
  | some _ => rw [h1] at hnone; cases hnone
  | none =>
    rw [h1] at hnone; cases h2 : runIP2 n invEps k sType ν δ yTilde with
    | some _ => rw [h2] at hnone; cases hnone
    | none =>
      rw [h2] at hnone
      have hround_feas : LinearProgramming.IsIneqPrimalFeasible
          (lpMatrixI2 sType ν δ) (lpRHS_I2 sType ν δ)
          (packDualVar (fun i ↦ roundDualVar invEps (max n 1) (yTilde i)) z₁ z₂) := by
        rw [isIneqPrimalFeasible_lpMatrixI2_iff]
        refine ⟨fun c _ ↦ Finset.sum_nonneg fun i _ ↦
            mul_nonneg (Nat.cast_nonneg _) (roundDualVar_nonneg invEps (max n 1) (yTilde i)),
          fun c _ hspos ↦ runIP3_none_cons2 he hk hs hνsum hδ hz₁ hz₂ h1 hnone
            ((c.sandSpace_pos_iff).mp hspos),
          fun c hc _ ↦ ?_,
          fun i ↦ roundDualVar_nonneg invEps (max n 1) (yTilde i), hz₁, hz₂⟩
        have hf : c.useSand = false := Bool.eq_false_iff.mpr fun h ↦
          by linarith [(c.sandSpace_pos_iff).mpr h]
        have h1_le := (BinConfigI2.isUnitReward_iff.mp hc).resolve_left (by simp [hf])
        by_cases hltδ : itemSum sType c.counts < 1 + δ
        · exact runIP1_none_cons3 he hk hs hνsum hδ h1 c.counts_le h1_le hltδ
        · exact runIP2_none_cons3 he hk hs hνsum hδ h2 c.counts_le (not_lt.mp hltδ) c.itemSum_lt
      exact isIneqPrimalFeasible_smul_of_roundDualVar he (le_max_right n 1) sType ν δ
        (fun c ↦ (Finset.sum_le_sum fun i _ ↦ c.counts_le i).trans hνsum)
        hyTilde hz₁ hz₂ hround_feas

/-- Combined soundness and completeness of `fullSepOracle` on arbitrary dual vectors. -/
theorem fullSepOracle_sound_complete {m n invEps k : ℕ} (he : 1 ≤ invEps) (hk : 3 ≤ k)
    {sType : Fin m → ℝ} (hs : ∀ i, 0 ≤ sType i) {ν : Fin m → ℕ}
    (hνsum : (∑ i : Fin m, ν i) ≤ max n 1) {δ : ℝ} (hδ : δ = 1 / (k : ℝ))
    (yTilde : Fin m → ℝ) (z₁ z₂ : ℝ) :
    match fullSepOracle n invEps k sType ν δ yTilde z₁ z₂ with
    | .dualApproxFeasible =>
      LinearProgramming.IsIneqPrimalFeasible (lpMatrixI2 sType ν δ) (lpRHS_I2 sType ν δ)
        ((1 + 1 / (invEps : ℝ)) • packDualVar yTilde z₁ z₂)
    | .violatedNegVar v => packDualVar yTilde z₁ z₂ v < 0
    | .violatedConfig c =>
      (lpMatrixI2 sType ν δ *ᵥ packDualVar yTilde z₁ z₂) c < lpRHS_I2 sType ν δ c := by
  classical dsimp only [fullSepOracle]
  cases hf : listFindSome (fun i : Fin m ↦ if yTilde i < 0 then some (Sum.inl i) else none)
      (List.finRange m) with
  | some v =>
    obtain ⟨i, _, hi⟩ := listFindSome_eq_some hf; split_ifs at hi with hlt
    simp only [Option.some.injEq] at hi; subst hi; simpa using hlt
  | none =>
    have hyTilde : ∀ i : Fin m, 0 ≤ yTilde i := fun i ↦ by
      have hnone := listFindSome_eq_none hf i (List.mem_finRange i)
      by_contra hlt; rw [not_le] at hlt; simp [hlt] at hnone
    split_ifs with hz1 hz2
    · simpa using hz1
    · simpa using hz2
    · rw [not_lt] at hz1 hz2
      cases ho : approxSepOracle n invEps k sType ν δ yTilde z₁ z₂ with
      | some c => exact approxSepOracle_sound ho
      | none => exact approxSepOracle_complete he hk hs hνsum hδ hyTilde hz1 hz2 ho

/-- **Polynomial runtime bound for `approxSepOracle`**: total DP transitions plus pair scans is
at most `12 * (m + n + 1) * (2 * invEps * k * max n 1 + 1) ^ 2` when `∑ i, ν i ≤ n`. -/
theorem approxSepOracleSteps_le {m n invEps k : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ)
    (hνsum : (∑ i : Fin m, ν i) ≤ n) (yTilde : Fin m → ℝ) :
    approxSepOracleSteps n invEps k sType ν yTilde ≤
      12 * (m + n + 1) * (gridDenomI2 invEps k n + 1) ^ 2 := by
  dsimp only [approxSepOracleSteps]
  set M := gridDenomI2 invEps k n; set U := (m + n + 1) * (M + 1) ^ 2
  have hmn : m + ∑ i : Fin m, ν i ≤ m + n + 1 := Nat.add_le_add_left (hνsum.trans (Nat.le_succ n)) m
  have hdp : ∀ b w₁ w₂ B, B ≤ 2 * M → solveKnapsack2D_steps b ν w₁ w₂ M B sType ≤ 2 * U := by
    intro b w₁ w₂ B hB
    calc _ ≤ (m + ∑ i : Fin m, ν i) * (M + 1) * (B + 1) :=
          solveKnapsack2D_steps_le b ν _ _ M B sType
      _ ≤ (m + n + 1) * (M + 1) * (2 * (M + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hmn) (by omega)
      _ = 2 * U := by dsimp [U]; ring
  have hscan : ∀ B, B ≤ 2 * M + 1 → M * B ≤ 2 * U := fun B hB ↦ by
    calc M * B ≤ (M + 1) * (2 * (M + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * 1 * (M + 1) ^ 2 := by ring
      _ ≤ 2 * (m + n + 1) * (M + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))
      _ = 2 * U := by dsimp [U]; ring
  have h1 := hdp true (yGridWeight invEps k n yTilde) (sUpWeight invEps k n sType) (2 * M) le_rfl
  have h2 := hdp false (yGridWeight invEps k n yTilde) (sDownWeight invEps k n sType) (2 * M) le_rfl
  have h3 := hdp true (yGridWeight invEps k n yTilde) (sDownWeight invEps k n sType) M (by omega)
  have h4 := hscan (2 * M + 1) le_rfl
  have h5 := hscan (M + 1) (by omega)
  rw [show 12 * (m + n + 1) * (M + 1) ^ 2 = 12 * U by dsimp [U]; ring]; omega

/-- Weak-duality link: whenever `approxSepOracle` returns `none`, every primal feasible `x`
satisfies `lpRHS_I2 ⬝ᵥ x ≤ (1 + 1 / invEps) * (lpObjI2 ⬝ᵥ packDualVar yTilde z₁ z₂)`. -/
theorem primalObj_le_one_add_eps_mul_dualObj_of_approxSepOracle_none
    {m n invEps k : ℕ} (he : 1 ≤ invEps) (hk : 3 ≤ k)
    {sType : Fin m → ℝ} (hs : ∀ i, 0 ≤ sType i) {ν : Fin m → ℕ}
    (hνsum : (∑ i : Fin m, ν i) ≤ max n 1) {δ : ℝ} (hδ : δ = 1 / (k : ℝ))
    {sS β_r : ℝ} {yTilde : Fin m → ℝ} (hyTilde : ∀ i, 0 ≤ yTilde i) {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁)
    (hz₂ : 0 ≤ z₂) (hnone : approxSepOracle n invEps k sType ν δ yTilde z₁ z₂ = none)
    {x : BinConfigI2 sType ν δ → ℝ}
    (hx : LinearProgramming.IsIneqDualFeasible (lpMatrixI2 sType ν δ) (lpObjI2 ν sS β_r) x) :
    lpRHS_I2 sType ν δ ⬝ᵥ x ≤
      (1 + 1 / (invEps : ℝ)) * (lpObjI2 ν sS β_r ⬝ᵥ packDualVar yTilde z₁ z₂) := by
  have hfeas := approxSepOracle_complete he hk hs hνsum hδ hyTilde hz₁ hz₂ hnone
  have hweak := LinearProgramming.ineq_weak_duality hfeas hx
  rwa [dotProduct_smul, smul_eq_mul] at hweak

end SeparationOracle

end Papers.arxiv_2202_10904
