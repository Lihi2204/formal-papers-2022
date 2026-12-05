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

public import Papers.arxiv_2202_10904.Defs
public import PaperLib.Optimization.LinearProgramming.StandardForm
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import PaperLib.Optimization.LinearProgramming.DantzigWolfe.BasicFeasible

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Configuration LP and Dual Rounding for $I_2$ (`arXiv:2202.10904v1`, §5.2–5.3)

Formalizes the configuration definitions, Lemma 9, the primal and dual configuration LP for $I_2$
via `LinearProgramming` and `DantzigWolfe.BasicFeasible` (Lemmas 10–11), and the repaired dual
rounding with counterexamples for Section 5.2 and Section 5.3 of `GRBC_arxiv.tex`.

## Main declarations

- `itemSum`, `BinConfigI2`, `allConfigsI2`, `unitConfigsI2`, `sandConfigsI2`: $I_2$ bin
  configurations and sand allocation.
- `allConfigsI2_card_le`, `allConfigsI2_card_le_invEps_delta`: Lemma 9 (`≤ 2(n + 1)^m`).
- `packDualVar`, `lpMatrixI2`, `lpRHS_I2`, `lpObjI2`, `exists_optimal_I2_LP`,
  `exists_basicOptimal_I2_primal`, `one_sub_eps_mul_packing_le_approx_primal`,
  `floor_basicOptimal_I2_bound`: $I_2$ configuration LP, strong duality, support bound `≤ m + 2`,
  Lemma 10, and Lemma 11.
- `roundDualVar`, `dualRounding_l450_counterexample`, `dualRounding_unscaled_z_counterexample`,
  `isIneqPrimalFeasible_smul_of_roundDualVar`: Section 5.3 dual rounding repair and
  counterexamples.

## Source correspondence

- `GRBC_arxiv.tex` (`arXiv:2202.10904v1`):
  Section 5.2 (lines 362–412, Lemmas 9–11) and Section 5.3 (lines 415–432).

## Formalization Notes

In `GRBC_arxiv.tex` Section 5.3 (line 431), rounding $\tilde{y}_i$ up to integer multiples of
$\varepsilon / n$ and scaling only $\tilde{y}$ fails: with $n = m = 1$ and $\varepsilon = 1/12$,
$(y', \tilde{z})$ can be dual feasible while $(1 + \varepsilon)\tilde{y}_0 < 1$ violates `(cons3)`,
and $(1 + \varepsilon)\tilde{y}_0 + s(c)\tilde{z}_1 + \tilde{z}_2 < 1$ violates `(cons2)` at
$\tilde{z}_2 = 1 - \varepsilon/2$. Rounding to multiples of $\varepsilon / (2n)$ and scaling
$(1 + \varepsilon)(\tilde{y}, \tilde{z})$ repairs the claim via
$(1 + \varepsilon)(1 - \varepsilon/2) \ge 1$.
-/

public section

namespace Papers.arxiv_2202_10904

open scoped Matrix
open PaperLib

section ConfigDefinitions

/-- Total rounded-down item size of `counts : Fin m → ℕ`. -/
def itemSum {m : ℕ} (sType : Fin m → ℝ) (counts : Fin m → ℕ) : ℝ :=
  ∑ i : Fin m, (counts i : ℝ) * sType i

theorem itemSum_def {m : ℕ} (sType : Fin m → ℝ) (counts : Fin m → ℕ) :
    itemSum sType counts = ∑ i : Fin m, (counts i : ℝ) * sType i := by rfl

@[simp] theorem itemSum_zero {m : ℕ} (sType : Fin m → ℝ) :
    itemSum sType (fun _ ↦ 0) = 0 := by simp [itemSum_def]

theorem itemSum_nonneg {m : ℕ} {sType : Fin m → ℝ} (hs : ∀ i, 0 ≤ sType i)
    (counts : Fin m → ℕ) : 0 ≤ itemSum sType counts := by
  rw [itemSum_def]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hs i)

/-- A bin configuration for $I_2$: `counts : Fin m → ℕ` bounded by `ν` with `itemSum < 1 + 3 * δ`
and `useSand : Bool` indicating sand allocation (valid only when `itemSum < 1`). -/
@[ext]
structure BinConfigI2 {m : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ) (δ : ℝ) where
  /-- Multiplicity of each rounded item size in the bin configuration. -/
  counts : Fin m → ℕ
  /-- Whether the configuration allocates fractional sand to fill the bin. -/
  useSand : Bool
  counts_le : ∀ i, counts i ≤ ν i
  itemSum_lt : itemSum sType counts < 1 + 3 * δ
  itemSum_lt_one_of_useSand : useSand = true → itemSum sType counts < 1

/-- Allocated space for sand `s(c)` in configuration `c`. -/
def BinConfigI2.sandSpace {m : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ} {δ : ℝ}
    (c : BinConfigI2 sType ν δ) : ℝ :=
  if c.useSand then 1 - itemSum sType c.counts else 0

theorem BinConfigI2.sandSpace_def {m : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ} {δ : ℝ}
    (c : BinConfigI2 sType ν δ) :
    c.sandSpace = if c.useSand then 1 - itemSum sType c.counts else 0 := by rfl

@[simp] theorem BinConfigI2.sandSpace_of_true {m : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ}
    {δ : ℝ} {c : BinConfigI2 sType ν δ} (h : c.useSand = true) :
    c.sandSpace = 1 - itemSum sType c.counts := by simp [BinConfigI2.sandSpace_def, h]

@[simp] theorem BinConfigI2.sandSpace_of_false {m : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ}
    {δ : ℝ} {c : BinConfigI2 sType ν δ} (h : c.useSand = false) :
    c.sandSpace = 0 := by simp [BinConfigI2.sandSpace_def, h]

theorem BinConfigI2.sandSpace_nonneg {m : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ} {δ : ℝ}
    (c : BinConfigI2 sType ν δ) : 0 ≤ c.sandSpace := by
  rw [BinConfigI2.sandSpace_def]; cases h : c.useSand
  · simp
  · simp only [↓reduceIte, sub_nonneg]; exact (c.itemSum_lt_one_of_useSand h).le

theorem BinConfigI2.sandSpace_pos_iff {m : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ} {δ : ℝ}
    (c : BinConfigI2 sType ν δ) : 0 < c.sandSpace ↔ c.useSand = true := by
  rw [BinConfigI2.sandSpace_def]; cases h : c.useSand
  · simp
  · simp only [↓reduceIte, sub_pos]; exact iff_true_intro (c.itemSum_lt_one_of_useSand h)

/-- Unit-reward predicate (`c ∈ C₁`): allocates sand or has `1 ≤ itemSum`. -/
def BinConfigI2.isUnitReward {m : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ} {δ : ℝ}
    (c : BinConfigI2 sType ν δ) : Prop :=
  c.useSand = true ∨ 1 ≤ itemSum sType c.counts

theorem BinConfigI2.isUnitReward_def {m : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ} {δ : ℝ}
    (c : BinConfigI2 sType ν δ) :
    c.isUnitReward = (c.useSand = true ∨ 1 ≤ itemSum sType c.counts) := by rfl

@[simp] theorem BinConfigI2.isUnitReward_iff {m : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ}
    {δ : ℝ} {c : BinConfigI2 sType ν δ} :
    c.isUnitReward ↔ c.useSand = true ∨ 1 ≤ itemSum sType c.counts := Iff.rfl

theorem BinConfigI2.isUnitReward_iff_totalSize {m : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ}
    {δ : ℝ} (hδ : 0 < δ) (c : BinConfigI2 sType ν δ) :
    c.isUnitReward ↔ 1 ≤ itemSum sType c.counts + c.sandSpace ∧
        itemSum sType c.counts + c.sandSpace < 1 + 3 * δ := by
  rw [BinConfigI2.isUnitReward_iff, BinConfigI2.sandSpace_def]; cases h : c.useSand
  · simp only [Bool.false_eq_true, false_or, ↓reduceIte, add_zero]
    exact ⟨fun h1 ↦ ⟨h1, c.itemSum_lt⟩, fun h1 ↦ h1.1⟩
  · simp only [↓reduceIte, true_or, true_iff]; constructor <;> linarith

noncomputable instance instFintypeBinConfigI2 {m : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ)
    (δ : ℝ) : Fintype (BinConfigI2 sType ν δ) := by
  classical
  let S : Finset ((∀ i : Fin m, Fin (ν i + 1)) × Bool) := Finset.univ.filter fun p ↦
    itemSum sType (fun i ↦ (p.1 i).1) < 1 + 3 * δ ∧
      (p.2 = true → itemSum sType (fun i ↦ (p.1 i).1) < 1)
  refine Fintype.ofEquiv {p // p ∈ S}
    { toFun := fun p ↦ let hp := (Finset.mem_filter.mp p.2).2
        ⟨fun i ↦ (p.1.1 i).1, p.1.2, fun i ↦ Nat.le_of_lt_succ (p.1.1 i).2, hp.1, hp.2⟩
      invFun := fun c ↦
        ⟨(fun i ↦ ⟨c.counts i, Nat.lt_succ_of_le (c.counts_le i)⟩, c.useSand),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.itemSum_lt, c.itemSum_lt_one_of_useSand⟩⟩
      left_inv := fun p ↦ by ext <;> rfl
      right_inv := fun c ↦ by ext i <;> rfl }

/-- Finite set of all valid configurations for $I_2$. -/
noncomputable def allConfigsI2 {m : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ) (δ : ℝ) :
    Finset (BinConfigI2 sType ν δ) := Finset.univ

theorem allConfigsI2_def {m : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ) (δ : ℝ) :
    allConfigsI2 sType ν δ = Finset.univ := by rfl

@[simp] theorem mem_allConfigsI2 {m : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ} {δ : ℝ}
    (c : BinConfigI2 sType ν δ) : c ∈ allConfigsI2 sType ν δ := Finset.mem_univ c

/-- Subset `C₁` of unit-reward configurations. -/
noncomputable def unitConfigsI2 {m : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ) (δ : ℝ) :
    Finset (BinConfigI2 sType ν δ) := by
  classical exact Finset.univ.filter (fun c ↦ c.isUnitReward)

@[simp] theorem mem_unitConfigsI2 {m : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ} {δ : ℝ}
    {c : BinConfigI2 sType ν δ} : c ∈ unitConfigsI2 sType ν δ ↔ c.isUnitReward := by
  classical simp [unitConfigsI2]

/-- Subset `{c ∈ C₁ | s(c) > 0}` of configurations allocating positive sand space. -/
noncomputable def sandConfigsI2 {m : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ) (δ : ℝ) :
    Finset (BinConfigI2 sType ν δ) := Finset.univ.filter (fun c ↦ c.useSand = true)

@[simp] theorem mem_sandConfigsI2 {m : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ} {δ : ℝ}
    {c : BinConfigI2 sType ν δ} : c ∈ sandConfigsI2 sType ν δ ↔ c.useSand = true := by
  simp [sandConfigsI2]

/-- Sharp product upper bound on the number of $I_2$ bin configurations. -/
theorem allConfigsI2_card_le_prod {m : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ) (δ : ℝ) :
    (allConfigsI2 sType ν δ).card ≤ 2 * ∏ i : Fin m, (ν i + 1) := by
  rw [allConfigsI2_def, Finset.card_univ]
  let emb : BinConfigI2 sType ν δ → (∀ i : Fin m, Fin (ν i + 1)) × Bool :=
    fun c ↦ (fun i ↦ ⟨c.counts i, Nat.lt_succ_of_le (c.counts_le i)⟩, c.useSand)
  have hinj : Function.Injective emb := fun c₁ c₂ h ↦ by
    rcases Prod.ext_iff.mp h with ⟨hc, hs⟩
    ext i; exacts [Fin.ext_iff.mp (congrFun hc i), hs]
  simpa [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Fintype.card_bool, mul_comm]
    using Fintype.card_le_of_injective emb hinj

/-- **Lemma 9 (`GRBC_arxiv.tex` line 369)**: when `∀ i, ν i ≤ n`, there are at most
`2 * (n + 1) ^ m` bin configurations. -/
theorem allConfigsI2_card_le {m n : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ) (δ : ℝ)
    (hν : ∀ i, ν i ≤ n) : (allConfigsI2 sType ν δ).card ≤ 2 * (n + 1) ^ m := by
  refine (allConfigsI2_card_le_prod sType ν δ).trans (Nat.mul_le_mul_left 2 ?_)
  calc ∏ i : Fin m, (ν i + 1)
      ≤ ∏ _i : Fin m, (n + 1) := Finset.prod_le_prod fun i _ ↦ Nat.add_le_add_right (hν i) 1
    _ = (n + 1) ^ m := by simp

/-- Corollary of Lemma 9 when `m ≤ invEps ^ 2 * k ^ 4`. -/
theorem allConfigsI2_card_le_invEps_delta {m n invEps k : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ)
    (δ : ℝ) (hν : ∀ i, ν i ≤ n) (hm : m ≤ invEps ^ 2 * k ^ 4) :
    (allConfigsI2 sType ν δ).card ≤ 2 * (n + 1) ^ (invEps ^ 2 * k ^ 4) :=
  (allConfigsI2_card_le sType ν δ hν).trans
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (Nat.succ_pos n) hm))

end ConfigDefinitions

section ConfigurationLP

/-- Pack dual LP variables `(y, z₁, z₂)` into `Fin m ⊕ Fin 2 → ℝ`. -/
def packDualVar {m : ℕ} (y : Fin m → ℝ) (z₁ z₂ : ℝ) : Fin m ⊕ Fin 2 → ℝ := Sum.elim y ![z₁, z₂]

theorem packDualVar_def {m : ℕ} (y : Fin m → ℝ) (z₁ z₂ : ℝ) :
    packDualVar y z₁ z₂ = Sum.elim y ![z₁, z₂] := by rfl
@[simp] theorem packDualVar_inl {m : ℕ} (y : Fin m → ℝ) (z₁ z₂ : ℝ) (i : Fin m) :
    packDualVar y z₁ z₂ (.inl i) = y i := by rfl
@[simp] theorem packDualVar_inr_zero {m : ℕ} (y : Fin m → ℝ) (z₁ z₂ : ℝ) :
    packDualVar y z₁ z₂ (.inr 0) = z₁ := by rfl
@[simp] theorem packDualVar_inr_one {m : ℕ} (y : Fin m → ℝ) (z₁ z₂ : ℝ) :
    packDualVar y z₁ z₂ (.inr 1) = z₂ := by rfl

theorem smul_packDualVar {m : ℕ} (a : ℝ) (y : Fin m → ℝ) (z₁ z₂ : ℝ) :
    a • packDualVar y z₁ z₂ = packDualVar (a • y) (a * z₁) (a * z₂) := by
  ext (i | j) <;> [simp [packDualVar_def]; (fin_cases j <;> simp [packDualVar_def])]

/-- Constraint matrix for the $I_2$ dual LP (`IsIneqPrimalFeasible`) and primal configuration LP
(`IsIneqDualFeasible`). -/
noncomputable def lpMatrixI2 {m : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ) (δ : ℝ) :
    Matrix (BinConfigI2 sType ν δ) (Fin m ⊕ Fin 2) ℝ :=
  Matrix.of fun c v ↦ match v with
    | .inl i => (c.counts i : ℝ) | .inr 0 => c.sandSpace
    | .inr 1 => if c.useSand then (1 : ℝ) else 0

theorem lpMatrixI2_def {m : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ) (δ : ℝ) :
    lpMatrixI2 sType ν δ = Matrix.of fun c v ↦ match v with
      | .inl i => (c.counts i : ℝ) | .inr 0 => c.sandSpace
      | .inr 1 => if c.useSand then (1 : ℝ) else 0 := by rfl
@[simp] theorem lpMatrixI2_inl {m : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ) (δ : ℝ)
    (c : BinConfigI2 sType ν δ) (i : Fin m) :
    lpMatrixI2 sType ν δ c (.inl i) = (c.counts i : ℝ) := by rfl
@[simp] theorem lpMatrixI2_inr_zero {m : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ) (δ : ℝ)
    (c : BinConfigI2 sType ν δ) : lpMatrixI2 sType ν δ c (.inr 0) = c.sandSpace := by rfl
@[simp] theorem lpMatrixI2_inr_one {m : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ) (δ : ℝ)
    (c : BinConfigI2 sType ν δ) :
    lpMatrixI2 sType ν δ c (.inr 1) = if c.useSand then (1 : ℝ) else 0 := by rfl

theorem lpMatrixI2_nonneg {m : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ) (δ : ℝ)
    (c : BinConfigI2 sType ν δ) (v : Fin m ⊕ Fin 2) : 0 ≤ lpMatrixI2 sType ν δ c v := by
  rcases v with i | j
  · simp
  · fin_cases j
    · simp [c.sandSpace_nonneg]
    · simp only [Fin.mk_one, Fin.isValue, lpMatrixI2_inr_one]; split_ifs <;> norm_num

/-- Dual LP RHS / primal configuration LP objective: `1` for `c ∈ C₁`, `0` otherwise. -/
noncomputable def lpRHS_I2 {m : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ) (δ : ℝ) :
    BinConfigI2 sType ν δ → ℝ := by
  classical exact fun c ↦ if c.isUnitReward then (1 : ℝ) else 0

theorem lpRHS_I2_apply_of_isUnitReward {m : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ}
    {δ : ℝ} {c : BinConfigI2 sType ν δ} (hc : c.isUnitReward) : lpRHS_I2 sType ν δ c = 1 := by
  classical
  change (if c.isUnitReward then (1 : ℝ) else 0) = 1
  exact ite_eq_left hc

theorem lpRHS_I2_apply_of_not_isUnitReward {m : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ}
    {δ : ℝ} {c : BinConfigI2 sType ν δ} (hc : ¬ c.isUnitReward) : lpRHS_I2 sType ν δ c = 0 := by
  classical
  change (if c.isUnitReward then (1 : ℝ) else 0) = 0
  exact ite_eq_right hc

/-- Dual LP objective vector / primal configuration LP RHS `(ν, s(S), β)`. -/
def lpObjI2 {m : ℕ} (ν : Fin m → ℕ) (sS β_r : ℝ) : Fin m ⊕ Fin 2 → ℝ :=
  packDualVar (fun i ↦ (ν i : ℝ)) sS β_r

theorem lpObjI2_def {m : ℕ} (ν : Fin m → ℕ) (sS β_r : ℝ) :
    lpObjI2 ν sS β_r = packDualVar (fun i ↦ (ν i : ℝ)) sS β_r := by rfl
@[simp] theorem lpObjI2_inl {m : ℕ} (ν : Fin m → ℕ) (sS β_r : ℝ) (i : Fin m) :
    lpObjI2 ν sS β_r (.inl i) = (ν i : ℝ) := by rfl
@[simp] theorem lpObjI2_inr_zero {m : ℕ} (ν : Fin m → ℕ) (sS β_r : ℝ) :
    lpObjI2 ν sS β_r (.inr 0) = sS := by rfl
@[simp] theorem lpObjI2_inr_one {m : ℕ} (ν : Fin m → ℕ) (sS β_r : ℝ) :
    lpObjI2 ν sS β_r (.inr 1) = β_r := by rfl

@[simp] theorem lpMatrixI2_mulVec_packDualVar {m : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ)
    (δ : ℝ) (y : Fin m → ℝ) (z₁ z₂ : ℝ) (c : BinConfigI2 sType ν δ) :
    (lpMatrixI2 sType ν δ *ᵥ packDualVar y z₁ z₂) c =
      (∑ i : Fin m, (c.counts i : ℝ) * y i) + c.sandSpace * z₁ +
        (if c.useSand then z₂ else 0) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]; simp; split_ifs <;> ring

@[simp] theorem lpObjI2_dotProduct_packDualVar {m : ℕ} (ν : Fin m → ℕ) (sS β_r : ℝ)
    (y : Fin m → ℝ) (z₁ z₂ : ℝ) :
    lpObjI2 ν sS β_r ⬝ᵥ packDualVar y z₁ z₂ =
      (∑ i : Fin m, (ν i : ℝ) * y i) + sS * z₁ + β_r * z₂ := by
  rw [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]; simp; ring

theorem lpRHS_I2_dotProduct_eq_sum {m : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ) (δ : ℝ)
    (x : BinConfigI2 sType ν δ → ℝ) :
    lpRHS_I2 sType ν δ ⬝ᵥ x = ∑ c ∈ unitConfigsI2 sType ν δ, x c := by
  rw [dotProduct]
  refine (Finset.sum_subset (Finset.subset_univ (unitConfigsI2 sType ν δ)) fun c _ hc ↦
    ?_).symm.trans (Finset.sum_congr rfl fun c hc ↦ ?_)
  · rw [lpRHS_I2_apply_of_not_isUnitReward (by simpa [mem_unitConfigsI2] using hc), zero_mul]
  · rw [lpRHS_I2_apply_of_isUnitReward (mem_unitConfigsI2.mp hc), one_mul]

/-- Exact characterization of `LinearProgramming.IsIneqPrimalFeasible` on `lpMatrixI2` as `(cons1)`,
`(cons2)`, `(cons3)` and nonnegativity (`GRBC_arxiv.tex` lines 421–424). -/
theorem isIneqPrimalFeasible_lpMatrixI2_iff {m : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ) (δ : ℝ)
    (y : Fin m → ℝ) (z₁ z₂ : ℝ) :
    LinearProgramming.IsIneqPrimalFeasible (lpMatrixI2 sType ν δ) (lpRHS_I2 sType ν δ)
        (packDualVar y z₁ z₂) ↔
      (∀ c : BinConfigI2 sType ν δ, ¬ c.isUnitReward →
          0 ≤ ∑ i : Fin m, (c.counts i : ℝ) * y i) ∧
        (∀ c : BinConfigI2 sType ν δ, c.isUnitReward → 0 < c.sandSpace →
          1 ≤ (∑ i : Fin m, (c.counts i : ℝ) * y i) + c.sandSpace * z₁ + z₂) ∧
        (∀ c : BinConfigI2 sType ν δ, c.isUnitReward → c.sandSpace = 0 →
          1 ≤ ∑ i : Fin m, (c.counts i : ℝ) * y i) ∧
        (∀ i : Fin m, 0 ≤ y i) ∧ 0 ≤ z₁ ∧ 0 ≤ z₂ := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, Sum.forall, Fin.forall_fin_two]
  simp only [packDualVar_inl, packDualVar_inr_zero, packDualVar_inr_one,
    lpMatrixI2_mulVec_packDualVar]
  constructor
  · rintro ⟨hrows, hy, hz1, hz2⟩
    refine ⟨fun c hc ↦ ?_, fun c hc hp ↦ ?_, fun c hc h0 ↦ ?_, hy, hz1, hz2⟩
    · have hs : c.useSand = false := Bool.eq_false_iff.mpr fun h ↦ hc (Or.inl h)
      simpa [lpRHS_I2_apply_of_not_isUnitReward hc, c.sandSpace_of_false hs, hs] using hrows c
    · simpa [lpRHS_I2_apply_of_isUnitReward hc, (c.sandSpace_pos_iff).mp hp] using hrows c
    · have hs : c.useSand = false := Bool.eq_false_iff.mpr fun h ↦
        by linarith [(c.sandSpace_pos_iff).mpr h]
      simpa [lpRHS_I2_apply_of_isUnitReward hc, h0, hs] using hrows c
  · rintro ⟨h1, h2, h3, hy, hz1, hz2⟩
    refine ⟨fun c ↦ ?_, hy, hz1, hz2⟩
    by_cases hc : c.isUnitReward
    · rw [lpRHS_I2_apply_of_isUnitReward hc]
      by_cases hsand : c.useSand = true
      · simpa [hsand] using h2 c hc ((c.sandSpace_pos_iff).mpr hsand)
      · have hf : c.useSand = false := Bool.eq_false_iff.mpr hsand
        simpa [hf, c.sandSpace_of_false hf] using h3 c hc (c.sandSpace_of_false hf)
    · have hf : c.useSand = false := Bool.eq_false_iff.mpr fun h ↦ hc (Or.inl h)
      simpa [lpRHS_I2_apply_of_not_isUnitReward hc, hf, c.sandSpace_of_false hf] using h1 c hc

/-- Exact characterization of `LinearProgramming.IsIneqDualFeasible` on `lpMatrixI2` as the primal
configuration LP constraints (`GRBC_arxiv.tex` lines 383–386). -/
theorem isIneqDualFeasible_lpMatrixI2_iff {m : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ) (δ : ℝ)
    (sS β_r : ℝ) (x : BinConfigI2 sType ν δ → ℝ) :
    LinearProgramming.IsIneqDualFeasible (lpMatrixI2 sType ν δ) (lpObjI2 ν sS β_r) x ↔
      (∀ i : Fin m, (∑ c : BinConfigI2 sType ν δ, (c.counts i : ℝ) * x c) ≤ (ν i : ℝ)) ∧
        (∑ c ∈ unitConfigsI2 sType ν δ, c.sandSpace * x c) ≤ sS ∧
        (∑ c ∈ sandConfigsI2 sType ν δ, x c) ≤ β_r ∧
        (∀ c : BinConfigI2 sType ν δ, 0 ≤ x c) := by
  rw [LinearProgramming.isIneqDualFeasible_iff, Sum.forall, Fin.forall_fin_two]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, lpMatrixI2_inl,
    lpMatrixI2_inr_zero, lpMatrixI2_inr_one, lpObjI2_inl, lpObjI2_inr_zero, lpObjI2_inr_one]
  have hsand_sum : (∑ c : BinConfigI2 sType ν δ, c.sandSpace * x c) =
      ∑ c ∈ unitConfigsI2 sType ν δ, c.sandSpace * x c := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_).symm
    have hf : c.useSand = false :=
      Bool.eq_false_iff.mpr fun h ↦ hc (mem_unitConfigsI2.mpr (Or.inl h))
    rw [c.sandSpace_of_false hf, zero_mul]
  have hbeta_sum : (∑ c : BinConfigI2 sType ν δ, (if c.useSand then (1 : ℝ) else 0) * x c) =
      ∑ c ∈ sandConfigsI2 sType ν δ, x c := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun c hc ↦ by simp [mem_sandConfigsI2.mp hc])
    have hf : c.useSand = false := Bool.eq_false_iff.mpr (by simpa [mem_sandConfigsI2] using hc)
    simp [hf]
  rw [hsand_sum, hbeta_sum]; tauto

/-- Zero is primal LP feasible whenever `0 ≤ sS` and `0 ≤ β_r`. -/
theorem exists_isIneqDualFeasible_lpMatrixI2 {m : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ) (δ : ℝ)
    {sS β_r : ℝ} (hsS : 0 ≤ sS) (hβ : 0 ≤ β_r) :
    ∃ x : BinConfigI2 sType ν δ → ℝ,
      LinearProgramming.IsIneqDualFeasible (lpMatrixI2 sType ν δ) (lpObjI2 ν sS β_r) x :=
  ⟨0, (isIneqDualFeasible_lpMatrixI2_iff sType ν δ sS β_r 0).mpr
    ⟨fun _ ↦ by simp, by simpa using hsS, by simpa using hβ, fun _ ↦ le_rfl⟩⟩

/-- `(sType, 0, 1)` is dual LP feasible whenever `∀ i, 0 ≤ sType i`. -/
theorem exists_isIneqPrimalFeasible_lpMatrixI2 {m : ℕ} {sType : Fin m → ℝ}
    (hs : ∀ i, 0 ≤ sType i) (ν : Fin m → ℕ) (δ : ℝ) :
    ∃ w : Fin m ⊕ Fin 2 → ℝ,
      LinearProgramming.IsIneqPrimalFeasible (lpMatrixI2 sType ν δ) (lpRHS_I2 sType ν δ) w := by
  refine ⟨packDualVar sType 0 1, (isIneqPrimalFeasible_lpMatrixI2_iff _ _ _ _ _ _).mpr
    ⟨fun c _ ↦ itemSum_nonneg hs c.counts, fun c _ _ ↦ ?_, fun c hc _ ↦ ?_,
      hs, le_rfl, zero_le_one⟩⟩
  · have hnn := itemSum_nonneg hs c.counts; rw [← itemSum_def]; linarith
  · have hf : c.useSand = false := Bool.eq_false_iff.mpr fun h ↦
      by linarith [(c.sandSpace_pos_iff).mpr h]
    exact hc.resolve_left (by simp [hf])

/-- **Strong LP duality for the $I_2$ configuration LP**: both dual (`IsIneqPrimalOptimal`) and
primal (`IsIneqDualOptimal`) attain optimality with zero duality gap. -/
theorem exists_optimal_I2_LP {m : ℕ} {sType : Fin m → ℝ} (hs : ∀ i, 0 ≤ sType i)
    (ν : Fin m → ℕ) (δ : ℝ) {sS β_r : ℝ} (hsS : 0 ≤ sS) (hβ : 0 ≤ β_r) :
    ∃ (w : Fin m ⊕ Fin 2 → ℝ) (x : BinConfigI2 sType ν δ → ℝ),
      LinearProgramming.IsIneqPrimalOptimal
        (lpMatrixI2 sType ν δ) (lpRHS_I2 sType ν δ) (lpObjI2 ν sS β_r) w ∧
      LinearProgramming.IsIneqDualOptimal
        (lpMatrixI2 sType ν δ) (lpRHS_I2 sType ν δ) (lpObjI2 ν sS β_r) x ∧
      lpObjI2 ν sS β_r ⬝ᵥ w = lpRHS_I2 sType ν δ ⬝ᵥ x :=
  LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible
    (exists_isIneqPrimalFeasible_lpMatrixI2 hs ν δ)
    (exists_isIneqDualFeasible_lpMatrixI2 sType ν δ hsS hβ)

/-- **Basic optimal solution with support `≤ m + 2`** (`GRBC_arxiv.tex` line 390): the $I_2$
primal configuration LP admits an optimal `xStar` with `(posCoords xStar).card ≤ m + 2`. -/
theorem exists_basicOptimal_I2_primal {m : ℕ} {sType : Fin m → ℝ} (hs : ∀ i, 0 ≤ sType i)
    (ν : Fin m → ℕ) (δ : ℝ) {sS β_r : ℝ} (hsS : 0 ≤ sS) (hβ : 0 ≤ β_r) :
    ∃ xStar : BinConfigI2 sType ν δ → ℝ,
      LinearProgramming.IsIneqDualOptimal
        (lpMatrixI2 sType ν δ) (lpRHS_I2 sType ν δ) (lpObjI2 ν sS β_r) xStar ∧
      (LinearProgramming.posCoords xStar).card ≤ m + 2 := by
  let A_eq : Matrix Empty (BinConfigI2 sType ν δ) ℝ := 0
  let b_eq : Empty → ℝ := Empty.elim
  let A_ge := -(lpMatrixI2 sType ν δ)ᵀ; let b_ge := -(lpObjI2 ν sS β_r)
  let c_min := -(lpRHS_I2 sType ν δ)
  have hmixed : ∀ x, LinearProgramming.IsMixedPrimalFeasible A_eq b_eq A_ge b_ge x ↔
      LinearProgramming.IsIneqDualFeasible (lpMatrixI2 sType ν δ) (lpObjI2 ν sS β_r) x := by
    intro x
    rw [LinearProgramming.isMixedPrimalFeasible_iff, LinearProgramming.isIneqDualFeasible_iff]
    refine ⟨fun ⟨_, hge, hx⟩ ↦ ⟨fun v ↦ ?_, hx⟩,
      fun ⟨hle, hx⟩ ↦ ⟨funext fun i ↦ Empty.elim i, fun v ↦ ?_, hx⟩⟩
    · simpa [A_ge, b_ge, Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hge v
    · simpa [A_ge, b_ge, Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hle v
  obtain ⟨x₀, hx₀⟩ := exists_isIneqDualFeasible_lpMatrixI2 sType ν δ hsS hβ
  obtain ⟨w₀, hw₀⟩ := exists_isIneqPrimalFeasible_lpMatrixI2 hs ν δ
  have hbdd : ∃ L : ℝ, ∀ x',
      LinearProgramming.IsMixedPrimalFeasible A_eq b_eq A_ge b_ge x' → L ≤ c_min ⬝ᵥ x' := by
    refine ⟨-(lpObjI2 ν sS β_r ⬝ᵥ w₀), fun x' hx' ↦ ?_⟩
    dsimp only [c_min]; rw [neg_dotProduct, neg_le_neg_iff]
    exact LinearProgramming.ineq_weak_duality hw₀ ((hmixed x').mp hx')
  obtain ⟨xStar, hxStar_ext, hxStar_min⟩ :=
    LinearProgramming.exists_mem_extremePoints_mixedFeasible_isMinOn_of_bddBelow
      ((hmixed x₀).mpr hx₀) hbdd
  refine ⟨xStar, ⟨(hmixed xStar).mp (extremePoints_subset hxStar_ext), fun x' hx' ↦ ?_⟩, ?_⟩
  · have hmin := hxStar_min x' ((hmixed x').mpr hx')
    dsimp only [c_min] at hmin; rwa [neg_dotProduct, neg_dotProduct, neg_le_neg_iff] at hmin
  · have hcard := LinearProgramming.card_posCoords_le_of_mem_extremePoints_mixedFeasible hxStar_ext
    simpa only [Fintype.card_empty, Fintype.card_sum, Fintype.card_fin, zero_add] using hcard

/-- Histogram primal vector `x c = #{j : Fin b | cfg j = c}` induced by a packing `cfg`. -/
noncomputable def packingConfigVector {m b : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ} {δ : ℝ}
    (cfg : Fin b → BinConfigI2 sType ν δ) (c : BinConfigI2 sType ν δ) : ℝ := by
  classical exact ((Finset.univ.filter fun j : Fin b ↦ cfg j = c).card : ℝ)

theorem packingConfigVector_apply {m b : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ} {δ : ℝ}
    (cfg : Fin b → BinConfigI2 sType ν δ) (c : BinConfigI2 sType ν δ) :
    packingConfigVector cfg c =
      ((@Finset.filter (Fin b) (fun j : Fin b ↦ cfg j = c)
        (Classical.decPred _) Finset.univ).card : ℝ) := by rfl

/-- Any packing `cfg` respecting item, sand, and sand-bin budgets yields a primal feasible
vector with objective `∑ j, lpRHS_I2 (cfg j)`. -/
theorem packing_isIneqDualFeasible {m b : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ} {δ : ℝ}
    {sS β_r : ℝ} (cfg : Fin b → BinConfigI2 sType ν δ)
    (hitems : ∀ i : Fin m, (∑ j : Fin b, (cfg j).counts i) ≤ ν i)
    (hsand : (∑ j : Fin b, (cfg j).sandSpace) ≤ sS)
    (hbeta : ((Finset.univ.filter fun j : Fin b ↦ (cfg j).useSand = true).card : ℝ) ≤ β_r) :
    LinearProgramming.IsIneqDualFeasible (lpMatrixI2 sType ν δ) (lpObjI2 ν sS β_r)
        (packingConfigVector cfg) ∧
      lpRHS_I2 sType ν δ ⬝ᵥ packingConfigVector cfg =
        ∑ j : Fin b, lpRHS_I2 sType ν δ (cfg j) := by
  classical
  have hsum_eq : ∀ f : BinConfigI2 sType ν δ → ℝ,
      (∑ c : BinConfigI2 sType ν δ, f c * packingConfigVector cfg c) =
        ∑ j : Fin b, f (cfg j) := fun f ↦ by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin b)) cfg (fun j ↦ f (cfg j))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc : (∑ j ∈ Finset.univ.filter (fun j : Fin b ↦ cfg j = c), f (cfg j)) =
        ∑ _j ∈ Finset.univ.filter (fun j : Fin b ↦ cfg j = c), f c :=
      Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
  refine ⟨?_, by rw [dotProduct]; exact hsum_eq (lpRHS_I2 sType ν δ)⟩
  rw [LinearProgramming.isIneqDualFeasible_iff]
  refine ⟨fun v ↦ ?_, fun c ↦ by rw [packingConfigVector_apply]; positivity⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [hsum_eq (fun c ↦ lpMatrixI2 sType ν δ c v)]
  rcases v with i | j
  · simp only [lpMatrixI2_inl, lpObjI2_inl]; exact_mod_cast hitems i
  · fin_cases j
    · simpa using hsand
    · simp only [Fin.mk_one, Fin.isValue, lpMatrixI2_inr_one, lpObjI2_inr_one]
      have hcnt : (∑ j : Fin b, if (cfg j).useSand = true then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun j : Fin b ↦ (cfg j).useSand = true).card : ℝ) := by
        rw [Finset.card_filter]; push_cast; rfl
      linarith [hcnt, hbeta]

/-- **Lemma 10 (`lemopt2`, `GRBC_arxiv.tex` line 392)**: any `(1 - ε)`-approximate primal
solution `xStar` achieves at least `(1 - ε)` times the reward of any valid packing `cfg`. -/
theorem one_sub_eps_mul_packing_le_approx_primal {m b : ℕ} {sType : Fin m → ℝ} {ν : Fin m → ℕ}
    {δ sS β_r ε : ℝ} (cfg : Fin b → BinConfigI2 sType ν δ)
    (hitems : ∀ i : Fin m, (∑ j : Fin b, (cfg j).counts i) ≤ ν i)
    (hsand : (∑ j : Fin b, (cfg j).sandSpace) ≤ sS)
    (hbeta : ((Finset.univ.filter fun j : Fin b ↦ (cfg j).useSand = true).card : ℝ) ≤ β_r)
    {xStar : BinConfigI2 sType ν δ → ℝ}
    (happrox : ∀ x, LinearProgramming.IsIneqDualFeasible (lpMatrixI2 sType ν δ)
      (lpObjI2 ν sS β_r) x →
      (1 - ε) * (lpRHS_I2 sType ν δ ⬝ᵥ x) ≤ lpRHS_I2 sType ν δ ⬝ᵥ xStar) :
    (1 - ε) * (∑ j : Fin b, lpRHS_I2 sType ν δ (cfg j)) ≤
      ∑ c ∈ unitConfigsI2 sType ν δ, xStar c := by
  have ⟨hfeas, heq⟩ := packing_isIneqDualFeasible cfg hitems hsand hbeta
  rw [← heq, ← lpRHS_I2_dotProduct_eq_sum]; exact happrox (packingConfigVector cfg) hfeas

/-- **Lemma 11 (`GRBC_arxiv.tex` lines 401–412)**: `Nat.floor` rounding of a basic feasible
solution `xStar` preserves primal feasibility and loses at most `m + 2`. -/
theorem floor_basicOptimal_I2_bound {m : ℕ} (sType : Fin m → ℝ) (ν : Fin m → ℕ) (δ : ℝ)
    {sS β_r : ℝ} {xStar : BinConfigI2 sType ν δ → ℝ}
    (hx : LinearProgramming.IsIneqDualFeasible (lpMatrixI2 sType ν δ) (lpObjI2 ν sS β_r) xStar)
    (hcard : (LinearProgramming.posCoords xStar).card ≤ m + 2) :
    let xFloor : BinConfigI2 sType ν δ → ℝ := fun c ↦ (Nat.floor (xStar c) : ℝ)
    LinearProgramming.IsIneqDualFeasible (lpMatrixI2 sType ν δ) (lpObjI2 ν sS β_r) xFloor ∧
      lpRHS_I2 sType ν δ ⬝ᵥ xStar - (m + 2 : ℝ) ≤ lpRHS_I2 sType ν δ ⬝ᵥ xFloor := by
  classical
  intro xFloor
  have hle_star : ∀ c, 0 ≤ xFloor c ∧ xFloor c ≤ xStar c :=
    fun c ↦ ⟨Nat.cast_nonneg _, Nat.floor_le (hx.nonneg c)⟩
  have hfeas : LinearProgramming.IsIneqDualFeasible (lpMatrixI2 sType ν δ) (lpObjI2 ν sS β_r)
      xFloor := by
    rw [LinearProgramming.isIneqDualFeasible_iff]
    exact ⟨fun v ↦ (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hle_star c).2
      (lpMatrixI2_nonneg sType ν δ c v)).trans (hx.le v), fun c ↦ (hle_star c).1⟩
  refine ⟨hfeas, ?_⟩
  rw [lpRHS_I2_dotProduct_eq_sum, lpRHS_I2_dotProduct_eq_sum]
  have hdiff : ∑ c ∈ unitConfigsI2 sType ν δ, (xStar c - xFloor c) ≤ (m + 2 : ℝ) := by
    have hterm : ∀ c : BinConfigI2 sType ν δ,
        xStar c - xFloor c ≤ if c ∈ LinearProgramming.posCoords xStar then (1 : ℝ) else 0 := by
      intro c; by_cases hpos : c ∈ LinearProgramming.posCoords xStar
      · rw [ite_eq_left hpos]; linarith [Nat.lt_floor_add_one (xStar c)]
      · rw [ite_eq_right hpos,
          LinearProgramming.notMem_posCoords_iff_eq_zero_of_nonneg hx.nonneg |>.mp hpos]
        simp [xFloor]
    calc ∑ c ∈ unitConfigsI2 sType ν δ, (xStar c - xFloor c)
        ≤ ∑ c ∈ unitConfigsI2 sType ν δ,
            if c ∈ LinearProgramming.posCoords xStar then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun c _ ↦ hterm c
      _ ≤ ∑ c : BinConfigI2 sType ν δ,
            if c ∈ LinearProgramming.posCoords xStar then (1 : ℝ) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by
            split_ifs <;> norm_num
      _ = ((LinearProgramming.posCoords xStar).card : ℝ) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (m + 2 : ℝ) := by exact_mod_cast hcard
  rw [Finset.sum_sub_distrib] at hdiff; linarith

end ConfigurationLP

section DualRounding

/-- Paper's dual rounding (`GRBC_arxiv.tex` line 431): integer multiples of `ε / n`. -/
noncomputable def roundDualVarPaper (invEps n : ℕ) (y : ℝ) : ℝ :=
  (Nat.ceil (y * ((invEps : ℝ) * (n : ℝ))) : ℝ) * (1 / ((invEps : ℝ) * (n : ℝ)))

theorem roundDualVarPaper_def (invEps n : ℕ) (y : ℝ) :
    roundDualVarPaper invEps n y =
      (Nat.ceil (y * ((invEps : ℝ) * (n : ℝ))) : ℝ) * (1 / ((invEps : ℝ) * (n : ℝ))) := by rfl

/-- Repaired dual rounding: integer multiples of `ε / (2n)` where `ε = 1 / invEps`. -/
noncomputable def roundDualVar (invEps n : ℕ) (y : ℝ) : ℝ :=
  (Nat.ceil (y * (2 * (invEps : ℝ) * (n : ℝ))) : ℝ) * (1 / (2 * (invEps : ℝ) * (n : ℝ)))

theorem roundDualVar_def (invEps n : ℕ) (y : ℝ) :
    roundDualVar invEps n y = (Nat.ceil (y * (2 * (invEps : ℝ) * (n : ℝ))) : ℝ) *
      (1 / (2 * (invEps : ℝ) * (n : ℝ))) := by rfl

theorem roundDualVar_nonneg (invEps n : ℕ) (y : ℝ) : 0 ≤ roundDualVar invEps n y := by
  rw [roundDualVar_def]; positivity

theorem le_roundDualVar {invEps n : ℕ} (he : 0 < invEps) (hn : 0 < n) (y : ℝ) :
    y ≤ roundDualVar invEps n y := by
  have hden : 0 < 2 * (invEps : ℝ) * (n : ℝ) := by positivity
  rw [roundDualVar_def, mul_one_div, le_div_iff₀ hden]; exact Nat.le_ceil _

theorem roundDualVar_lt_add {invEps n : ℕ} (he : 0 < invEps) (hn : 0 < n)
    {y : ℝ} (hy : 0 ≤ y) : roundDualVar invEps n y < y + 1 / (2 * (invEps : ℝ) * (n : ℝ)) := by
  have hden : 0 < 2 * (invEps : ℝ) * (n : ℝ) := by positivity
  rw [roundDualVar_def]
  calc _ < (y * (2 * (invEps : ℝ) * (n : ℝ)) + 1) * (1 / (2 * (invEps : ℝ) * (n : ℝ))) :=
        mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (mul_nonneg hy hden.le)) (one_div_pos.mpr hden)
    _ = y + 1 / (2 * (invEps : ℝ) * (n : ℝ)) := by field_simp

/-- **Counterexample 1 to `GRBC_arxiv.tex` line 431**: `ε / n` rounding is too coarse;
`(yPaper, 0, 1)` is dual LP feasible yet `(1 + ε) * yTilde 0 < 1` violates `(cons3)`. -/
theorem dualRounding_l450_counterexample :
    let sType : Fin 1 → ℝ := ![1]
    let ν : Fin 1 → ℕ := ![1]
    let δ : ℝ := 1 / 4
    let yTilde : Fin 1 → ℝ := ![11 / 12 + 1 / 1000]
    let yPaper : Fin 1 → ℝ := fun i ↦ roundDualVarPaper 12 1 (yTilde i)
    yPaper = ![1] ∧
      LinearProgramming.IsIneqPrimalFeasible (lpMatrixI2 sType ν δ) (lpRHS_I2 sType ν δ)
        (packDualVar yPaper 0 1) ∧
      ¬ LinearProgramming.IsIneqPrimalFeasible (lpMatrixI2 sType ν δ) (lpRHS_I2 sType ν δ)
        ((1 + 1 / (12 : ℝ)) • packDualVar yTilde 0 1) ∧
      ¬ LinearProgramming.IsIneqPrimalFeasible (lpMatrixI2 sType ν δ) (lpRHS_I2 sType ν δ)
        ((1 + 1 / (12 : ℝ)) • packDualVar yTilde 0 0) := by
  intro sType ν δ yTilde yPaper
  have hyPaper0 : yPaper 0 = 1 := by
    have hceil : Nat.ceil ((11 / 12 + 1 / 1000 : ℝ) * (12 * 1)) = 12 := by
      rw [show (11 / 12 + 1 / 1000 : ℝ) * (12 * 1) = 11 + 3 / 250 by norm_num,
        Nat.ceil_eq_iff (by norm_num)]; norm_num
    simp only [yPaper, roundDualVarPaper_def, yTilde, Matrix.cons_val_zero, Nat.cast_ofNat,
      Nat.cast_one]
    rw [hceil]; norm_num
  have hfeas : LinearProgramming.IsIneqPrimalFeasible (lpMatrixI2 sType ν δ) (lpRHS_I2 sType ν δ)
      (packDualVar yPaper 0 1) := by
    rw [isIneqPrimalFeasible_lpMatrixI2_iff]
    refine ⟨fun c _ ↦ by simp [hyPaper0], fun c _ _ ↦ ?_, fun c hc _ ↦ ?_,
      fun i ↦ by fin_cases i; simp [hyPaper0], le_rfl, zero_le_one⟩
    · simp only [Fin.sum_univ_one, Fin.isValue, hyPaper0, mul_one]
      linarith [show (0 : ℝ) ≤ (c.counts 0 : ℝ) from Nat.cast_nonneg _, c.sandSpace_nonneg]
    · have hf : c.useSand = false := Bool.eq_false_iff.mpr fun h ↦
        by linarith [(c.sandSpace_pos_iff).mpr h]
      have hge1 := hc.resolve_left (by simp [hf])
      simp only [itemSum_def, Fin.sum_univ_one, Fin.isValue, sType, Matrix.cons_val_zero,
        mul_one] at hge1
      have h1 : 1 ≤ c.counts 0 := by exact_mod_cast hge1
      have hle : c.counts 0 ≤ 1 := by simpa [ν] using c.counts_le 0
      simp [(by omega : c.counts 0 = 1), hyPaper0]
  let cBad : BinConfigI2 sType ν δ :=
    ⟨![1], false, fun i ↦ by fin_cases i; simp [ν], by simp [itemSum_def, sType, δ],
      fun h ↦ by cases h⟩
  have hnot : ∀ z₁ z₂ : ℝ, ¬ LinearProgramming.IsIneqPrimalFeasible (lpMatrixI2 sType ν δ)
      (lpRHS_I2 sType ν δ) ((1 + 1 / (12 : ℝ)) • packDualVar yTilde z₁ z₂) := by
    intro z₁ z₂ hinf; rw [smul_packDualVar, isIneqPrimalFeasible_lpMatrixI2_iff] at hinf
    have hcons3 := hinf.2.2.1 cBad (Or.inr (by simp [itemSum_def, sType, cBad]))
      (BinConfigI2.sandSpace_of_false (c := cBad) rfl)
    simp [cBad, yTilde] at hcons3; norm_num at hcons3
  exact ⟨by ext i; fin_cases i; exact hyPaper0, hfeas, hnot 0 1, hnot 0 0⟩

/-- **Counterexample 2 to `GRBC_arxiv.tex` line 431**: omitting `(1 + ε)` scaling on `(z₁, z₂)`
violates `(cons2)` when `z₂ = 1 - ε/2`. -/
theorem dualRounding_unscaled_z_counterexample :
    let sType : Fin 1 → ℝ := ![1 / 2]
    let ν : Fin 1 → ℕ := ![1]
    let δ : ℝ := 1 / 4
    let yTilde : Fin 1 → ℝ := ![1 / 1000]
    let yRep : Fin 1 → ℝ := fun i ↦ roundDualVar 12 1 (yTilde i)
    let z₁ : ℝ := 1 / 24
    let z₂ : ℝ := 1 - (1 / (12 : ℝ)) / 2
    LinearProgramming.IsIneqPrimalFeasible (lpMatrixI2 sType ν δ) (lpRHS_I2 sType ν δ)
        (packDualVar yRep z₁ z₂) ∧
      ¬ LinearProgramming.IsIneqPrimalFeasible (lpMatrixI2 sType ν δ) (lpRHS_I2 sType ν δ)
        (packDualVar ((1 + 1 / (12 : ℝ)) • yTilde) z₁ z₂) := by
  intro sType ν δ yTilde yRep z₁ z₂
  have hyRep0 : yRep 0 = 1 / 24 := by
    have hceil : Nat.ceil ((1 / 1000 : ℝ) * (2 * 12 * 1)) = 1 := by
      rw [show (1 / 1000 : ℝ) * (2 * 12 * 1) = 3 / 125 by norm_num, Nat.ceil_eq_iff (by norm_num)]
      norm_num
    simp only [yRep, roundDualVar_def, yTilde, Matrix.cons_val_zero, Nat.cast_ofNat, Nat.cast_one]
    rw [hceil]; norm_num
  have hfeas : LinearProgramming.IsIneqPrimalFeasible (lpMatrixI2 sType ν δ) (lpRHS_I2 sType ν δ)
      (packDualVar yRep z₁ z₂) := by
    rw [isIneqPrimalFeasible_lpMatrixI2_iff]
    refine ⟨fun c _ ↦ by simp only [Fin.sum_univ_one, Fin.isValue, hyRep0]; positivity,
      fun c _ hspos ↦ ?_, fun c hc _ ↦ ?_, fun i ↦ by fin_cases i; simp [hyRep0],
      by norm_num [z₁], by norm_num [z₂]⟩
    · have hle : c.counts 0 ≤ 1 := by simpa [ν] using c.counts_le 0
      have hsand : c.sandSpace = 1 - (c.counts 0 : ℝ) * (1 / 2) := by
        simp [BinConfigI2.sandSpace_of_true ((c.sandSpace_pos_iff).mp hspos), itemSum_def, sType]
      rcases (by omega : c.counts 0 = 0 ∨ c.counts 0 = 1) with h0 | h1 <;>
        [simp [h0, hsand, z₁, z₂]; simp [h1, hsand, hyRep0, z₁, z₂]] <;> norm_num
    · have hle' : (c.counts 0 : ℝ) ≤ 1 := by exact_mod_cast c.counts_le 0
      have hitem : itemSum sType c.counts ≤ 1 / 2 := by
        simp only [itemSum_def, Fin.sum_univ_one, Fin.isValue, sType, Matrix.cons_val_zero]
        linarith
      have hf : c.useSand = false := Bool.eq_false_iff.mpr fun h ↦
        by linarith [(c.sandSpace_pos_iff).mpr h]
      linarith [hc.resolve_left (by simp [hf])]
  let cBad : BinConfigI2 sType ν δ :=
    ⟨![1], true, fun i ↦ by fin_cases i; simp [ν],
      by simp [itemSum_def, sType, δ]; norm_num, fun _ ↦ by simp [itemSum_def, sType]; norm_num⟩
  have hnot : ¬ LinearProgramming.IsIneqPrimalFeasible (lpMatrixI2 sType ν δ) (lpRHS_I2 sType ν δ)
      (packDualVar ((1 + 1 / (12 : ℝ)) • yTilde) z₁ z₂) := by
    intro hinf; rw [isIneqPrimalFeasible_lpMatrixI2_iff] at hinf
    have hcons2 := hinf.2.1 cBad (Or.inl rfl) ((cBad.sandSpace_pos_iff).mpr rfl)
    have hsand : cBad.sandSpace = 1 / 2 := by
      rw [BinConfigI2.sandSpace_of_true (c := cBad) rfl]
      simp only [itemSum_def, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, cBad, sType]
      norm_num
    rw [hsand] at hcons2
    simp only [cBad, yTilde, z₁, z₂, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
      Pi.smul_apply, smul_eq_mul, one_mul, Nat.cast_one] at hcons2
    norm_num at hcons2
  exact ⟨hfeas, hnot⟩

/-- **Repaired dual rounding theorem**: when `∀ c, ∑ i, c.counts i ≤ n` (`n ≥ 1`) and
`ε = 1 / invEps ≤ 1`, dual feasibility of `(roundDualVar invEps n ∘ yTilde, z₁, z₂)` implies
genuine dual LP feasibility of `(1 + ε) • (yTilde, z₁, z₂)`. -/
theorem isIneqPrimalFeasible_smul_of_roundDualVar {m n invEps : ℕ} (he : 1 ≤ invEps) (hn : 1 ≤ n)
    (sType : Fin m → ℝ) (ν : Fin m → ℕ) (δ : ℝ)
    (hcnt : ∀ c : BinConfigI2 sType ν δ, (∑ i : Fin m, c.counts i) ≤ n)
    {yTilde : Fin m → ℝ} (hyTilde : ∀ i, 0 ≤ yTilde i) {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁)
    (hz₂ : 0 ≤ z₂)
    (hfeas : LinearProgramming.IsIneqPrimalFeasible (lpMatrixI2 sType ν δ) (lpRHS_I2 sType ν δ)
      (packDualVar (fun i ↦ roundDualVar invEps n (yTilde i)) z₁ z₂)) :
    LinearProgramming.IsIneqPrimalFeasible (lpMatrixI2 sType ν δ) (lpRHS_I2 sType ν δ)
      ((1 + 1 / (invEps : ℝ)) • packDualVar yTilde z₁ z₂) := by
  let ε : ℝ := 1 / (invEps : ℝ)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast he) (by positivity)
  have hkey : 1 ≤ (1 + ε) * (1 - ε / 2) := by
    have : 0 ≤ ε * (1 - ε) / 2 :=
      div_nonneg (mul_nonneg hε_pos.le (sub_nonneg.mpr hε_le)) (by norm_num)
    linarith [show (1 + ε) * (1 - ε / 2) - 1 = ε * (1 - ε) / 2 by ring]
  have hsum_round_le : ∀ c : BinConfigI2 sType ν δ,
      (∑ i : Fin m, (c.counts i : ℝ) * roundDualVar invEps n (yTilde i)) ≤
        (∑ i : Fin m, (c.counts i : ℝ) * yTilde i) + ε / 2 := fun c ↦ by
    have hsum1 : (∑ i : Fin m, (c.counts i : ℝ) * roundDualVar invEps n (yTilde i)) ≤
        ∑ i : Fin m, (c.counts i : ℝ) * (yTilde i + ε / (2 * (n : ℝ))) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        ((show 1 / (2 * (invEps : ℝ) * (n : ℝ)) = ε / (2 * (n : ℝ)) by dsimp [ε]; ring) ▸
          (roundDualVar_lt_add he hn (hyTilde i)).le) (Nat.cast_nonneg _)
    have hsplit : (∑ i : Fin m, (c.counts i : ℝ) * (yTilde i + ε / (2 * (n : ℝ)))) =
        (∑ i : Fin m, (c.counts i : ℝ) * yTilde i) +
          (∑ i : Fin m, (c.counts i : ℝ)) * (ε / (2 * (n : ℝ))) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hcnt_r : (∑ i : Fin m, (c.counts i : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hcnt c
    have hbound : (∑ i : Fin m, (c.counts i : ℝ)) * (ε / (2 * (n : ℝ))) ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_right hcnt_r (by positivity)).trans_eq (by field_simp)
    linarith
  have hid_y : ∀ c : BinConfigI2 sType ν δ,
      (1 + ε) * (∑ i : Fin m, (c.counts i : ℝ) * yTilde i) =
        ∑ i : Fin m, (c.counts i : ℝ) * ((1 + ε) • yTilde) i := fun c ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [isIneqPrimalFeasible_lpMatrixI2_iff] at hfeas
  rw [smul_packDualVar, isIneqPrimalFeasible_lpMatrixI2_iff]
  refine ⟨fun c _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (hyTilde i)),
    fun c hc hs_pos ↦ ?_, fun c hc hs0 ↦ ?_,
    fun i ↦ mul_nonneg (by linarith) (hyTilde i),
    mul_nonneg (by linarith) hz₁, mul_nonneg (by linarith) hz₂⟩
  · have hcons2 := hfeas.2.1 c hc hs_pos; have hle := hsum_round_le c
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      1 - ε / 2 ≤ (∑ i : Fin m, (c.counts i : ℝ) * yTilde i) + c.sandSpace * z₁ + z₂)
      (by linarith : 0 ≤ 1 + ε)
    linarith [hid_y c]
  · have hcons3 := hfeas.2.2.1 c hc hs0; have hle := hsum_round_le c
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : 1 - ε / 2 ≤ ∑ i : Fin m, (c.counts i : ℝ) * yTilde i)
      (by linarith : 0 ≤ 1 + ε)
    linarith [hid_y c]

end DualRounding

end Papers.arxiv_2202_10904
