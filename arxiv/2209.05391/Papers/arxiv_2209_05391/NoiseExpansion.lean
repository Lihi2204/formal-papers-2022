module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Barber, Neil I. Gillespie, J. M.
   Taylor, "Post-selection-free preparation of high-quality physical qubits", arXiv:2209.05391v2,
   https://arxiv.org/abs/2209.05391v2, DOI: https://doi.org/10.22331/q-2023-05-04-994. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05391.ErrorModel
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Fault-Count Basis Expansions and Single- and Double-Fault Reductions

Formalizes the perfect-gate polynomial expansion of `pOut`, the four-parameter fault-count
basis expansion (`errorBasisTerm`, `basisDistCoeff`, `basisOutCoeff`), boundary evaluations
(`p₀ = 0, 1/2, 1`, half-symmetry), algebraic recurrences, computable single- and double-fault
weight-sum reductions, and basis-coefficient invariance under `toNoisyOpsWith`.

## Main declarations

- `Papers.«arxiv-2209.05391».perfectCoeff`, `Papers.«arxiv-2209.05391».pOut_perfect_eq_sum`,
  `Papers.«arxiv-2209.05391».pOut_perfect_eq_sum_of_purification`
- `Papers.«arxiv-2209.05391».errorBasisTerm`, `Papers.«arxiv-2209.05391».errorIndexSet`,
  `Papers.«arxiv-2209.05391».basisDistCoeff`, `Papers.«arxiv-2209.05391».basisOutCoeff`
- `Papers.«arxiv-2209.05391».evalNoisyOps_basis_expansion`,
  `Papers.«arxiv-2209.05391».pOut_basis_expansion`, `Papers.«arxiv-2209.05391».pOut_zero`,
  `Papers.«arxiv-2209.05391».basisOutCoeff_zero`, `Papers.«arxiv-2209.05391».pOut_half`,
  `Papers.«arxiv-2209.05391».pOut_one_perfect`, `Papers.«arxiv-2209.05391».pOut_symm_half`
- `Papers.«arxiv-2209.05391».singleIdleErrorSum`,
  `Papers.«arxiv-2209.05391».singleCNOTErrorSum`,
  `Papers.«arxiv-2209.05391».singleToffoliErrorSum`,
  `Papers.«arxiv-2209.05391».doubleIdleErrorSum`,
  `Papers.«arxiv-2209.05391».basisDistCoeff_toNoisyOpsWith`,
  `Papers.«arxiv-2209.05391».basisOutCoeff_toNoisyOpsWith`

## Source correspondence

- `purification.tex` (`arXiv:2209.05391`):
  - Section 4 (`sec:performance`, lines 715–744) and Appendix C (`app:assessing`,
    lines 1091–1106).

## Source notes

None.
-/

public section

namespace Papers.arxiv_2209_05391

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

/-! ### Perfect-gate polynomial expansion -/

/-- Coefficient of `p₀^i * (1 - p₀)^(n - i)` in the noiseless output error rate `pOut`. -/
noncomputable def perfectCoeff {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (σ : Equiv.Perm (ι → ZMod 2)) (i : ℕ) : ℝ :=
  (∑ x : ι → ZMod 2 with hammingNorm x = i, (outputErrorWeight K (σ x) : ℝ)) / K.card

theorem perfectCoeff_def {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (σ : Equiv.Perm (ι → ZMod 2)) (i : ℕ) :
    perfectCoeff K σ i =
      (∑ x : ι → ZMod 2 with hammingNorm x = i, (outputErrorWeight K (σ x) : ℝ)) /
        K.card := by
  rw [perfectCoeff]

theorem perfectCoeff_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (σ : Equiv.Perm (ι → ZMod 2)) (i : ℕ) : 0 ≤ perfectCoeff K σ i :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem perfectCoeff_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    {σ : Equiv.Perm (ι → ZMod 2)} (hσ : σ 0 = 0) : perfectCoeff K σ 0 = 0 := by
  rw [perfectCoeff]
  have hfilt : (Finset.univ.filter (fun x : ι → ZMod 2 ↦ hammingNorm x = 0)) = {0} := by
    ext x; simp
  have hw : outputErrorWeight K (σ 0) = 0 := by rw [hσ, outputErrorWeight_def]; simp
  rw [hfilt, Finset.sum_singleton, hw, Nat.cast_zero, zero_div]

theorem perfectCoeff_eq_zero_of_isPurificationPerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset ι) {e : ℕ} {σ : Equiv.Perm (ι → ZMod 2)}
    (hpur : IsPurificationPerm K e σ) {i : ℕ} (hi : i ≤ e) :
    perfectCoeff K σ i = 0 := by
  rw [perfectCoeff]
  have hsum : ∑ x : ι → ZMod 2 with hammingNorm x = i, (outputErrorWeight K (σ x) : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hzero := (isPurificationPerm_def K e σ).mp hpur x ((Finset.mem_filter.mp hx).2 ▸ hi)
    have hw : outputErrorWeight K (σ x) = 0 := by
      rw [outputErrorWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k hk; simp [hzero k hk]
    simp [hw]
  simp [hsum]

private def vecEquivFinset {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (ι → ZMod 2) ≃ Finset ι where
  toFun x := Finset.univ.filter (fun i ↦ x i ≠ 0)
  invFun s i := if i ∈ s then 1 else 0
  left_inv x := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_cases (x i) with hxi | hxi <;> simp [hxi]
  right_inv s := by ext i; by_cases hi : i ∈ s <;> simp [hi]

theorem card_filter_hammingNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ℕ) :
    (Finset.univ.filter (fun x : ι → ZMod 2 ↦ hammingNorm x = i)).card =
      (Fintype.card ι).choose i := by
  have heq : Finset.univ.filter (fun x : ι → ZMod 2 ↦ hammingNorm x = i) =
      ((Finset.univ : Finset ι).powersetCard i).image vecEquivFinset.symm := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun hx ↦ ⟨vecEquivFinset x, hx, by simp⟩,
      fun ⟨s, hs, hx⟩ ↦ hx ▸ by simpa [hammingNorm, vecEquivFinset] using hs⟩
  rw [heq, Finset.card_image_of_injective _ vecEquivFinset.symm.injective,
    Finset.card_powersetCard, Finset.card_univ]

/-- Express `perfectCoeff K σ a` as a sum over `a`-element subsets of `ι`. -/
theorem perfectCoeff_eq_sum_powersetCard {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset ι) (σ : Equiv.Perm (ι → ZMod 2)) (a : ℕ) :
    perfectCoeff K σ a =
      (∑ s ∈ (Finset.univ : Finset ι).powersetCard a,
        (outputErrorWeight K (σ fun i ↦ if i ∈ s then 1 else 0) : ℝ)) / K.card := by
  rw [perfectCoeff]
  have heq : Finset.univ.filter (fun x : ι → ZMod 2 ↦ hammingNorm x = a) =
      ((Finset.univ : Finset ι).powersetCard a).image vecEquivFinset.symm := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun hx ↦ ⟨vecEquivFinset x, hx, by simp⟩,
      fun ⟨s, hs, hx⟩ ↦ hx ▸ by simpa [hammingNorm, vecEquivFinset] using hs⟩
  rw [heq, Finset.sum_image (fun _ _ _ _ h ↦ vecEquivFinset.symm.injective h)]
  rfl

/-- Weight-1 simplification of `perfectCoeff` avoiding subset enumeration. -/
theorem perfectCoeff_one {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (σ : Equiv.Perm (ι → ZMod 2)) :
    perfectCoeff K σ 1 =
      (∑ i : ι, (outputErrorWeight K (σ (Pi.single i 1)) : ℝ)) / K.card := by
  rw [perfectCoeff_eq_sum_powersetCard]; congr 1
  refine (Finset.sum_bij (fun i _ ↦ {i}) (fun i _ ↦ by simp)
    (fun a _ b _ h ↦ Finset.singleton_injective h) ?_ (fun i _ ↦ ?_)).symm
  · intro s hs; rw [Finset.mem_powersetCard] at hs
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hs.2
    exact ⟨i, Finset.mem_univ i, hi.symm⟩
  · rw [show (fun j : ι ↦ if j ∈ ({i} : Finset ι) then (1 : ZMod 2) else 0) = Pi.single i 1 by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · rw [Pi.single_eq_of_ne hj]; simp [hj]]

theorem perfectCoeff_le_choose {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (σ : Equiv.Perm (ι → ZMod 2)) (i : ℕ) :
    perfectCoeff K σ i ≤ ((Fintype.card ι).choose i : ℝ) := by
  rw [perfectCoeff]; by_cases hK : K.card = 0
  · simp [hK]
  · rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK))]
    calc ∑ x : ι → ZMod 2 with hammingNorm x = i, (outputErrorWeight K (σ x) : ℝ)
        ≤ ∑ _x : ι → ZMod 2 with hammingNorm _x = i, (K.card : ℝ) :=
          Finset.sum_le_sum fun x _ ↦ by exact_mod_cast outputErrorWeight_le_card K (σ x)
      _ = ((Fintype.card ι).choose i : ℝ) * K.card := by
          rw [Finset.sum_const, card_filter_hammingNorm, nsmul_eq_mul]

private lemma pOut_zero_eq_sum_comp {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) (p₀ : ℝ) :
    pOut K ops p₀ 0 0 0 =
      (∑ y : ι → ZMod 2, initDist p₀ y * (outputErrorWeight K (opsPerm ops y) : ℝ)) / K.card := by
  rw [pOut_def]; simp_rw [evalNoisyOps_zero]; congr 1
  rw [← Equiv.sum_comp (opsPerm ops).symm
    (fun y ↦ initDist p₀ y * (outputErrorWeight K (opsPerm ops y) : ℝ))]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Equiv.apply_symm_apply]

/-- Exact polynomial expansion of `pOut` with noiseless gates (`pI = pC = pT = 0`). -/
theorem pOut_perfect_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) (p₀ : ℝ) :
    pOut K ops p₀ 0 0 0 =
      ∑ i ∈ Finset.Icc 1 (Fintype.card ι),
        perfectCoeff K (opsPerm ops) i * p₀ ^ i * (1 - p₀) ^ (Fintype.card ι - i) := by
  rw [pOut_zero_eq_sum_comp]
  have hgroup :
      ∑ x : ι → ZMod 2, initDist p₀ x * (outputErrorWeight K (opsPerm ops x) : ℝ) =
        ∑ i ∈ Finset.range (Fintype.card ι + 1),
          ∑ x : ι → ZMod 2 with hammingNorm x = i,
            initDist p₀ x * (outputErrorWeight K (opsPerm ops x) : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := hammingNorm)
      (t := Finset.range (Fintype.card ι + 1))]
    exact fun x _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le hammingNorm_le_card_fintype)
  rw [hgroup, Finset.sum_div, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _)]
  have h0 : (∑ x : ι → ZMod 2 with hammingNorm x = 0,
      initDist p₀ x * (outputErrorWeight K (opsPerm ops x) : ℝ)) / K.card = 0 := by
    have hfilt : (Finset.univ.filter (fun x : ι → ZMod 2 ↦ hammingNorm x = 0)) = {0} := by
      ext x; simp
    have hw : outputErrorWeight K (opsPerm ops 0) = 0 := by
      rw [opsPerm_zero, outputErrorWeight_def]; simp
    rw [hfilt, Finset.sum_singleton, hw, Nat.cast_zero, mul_zero, zero_div]
  rw [h0, zero_add]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : ∑ x : ι → ZMod 2 with hammingNorm x = i,
        initDist p₀ x * (outputErrorWeight K (opsPerm ops x) : ℝ) =
      (∑ x : ι → ZMod 2 with hammingNorm x = i, (outputErrorWeight K (opsPerm ops x) : ℝ)) *
        (p₀ ^ i * (1 - p₀) ^ (Fintype.card ι - i)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [initDist_apply, (Finset.mem_filter.mp hx).2]; ring
  rw [hterm, mul_div_right_comm, perfectCoeff]; ring

/-- For an `(e, K)`-purification permutation, terms of degree `i ≤ e` vanish in
`pOut K ops p₀ 0 0 0`. -/
theorem pOut_perfect_eq_sum_of_purification {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset ι) (ops : List (NoisyOp ι)) {e : ℕ}
    (hpur : IsPurificationPerm K e (opsPerm ops)) (p₀ : ℝ) :
    pOut K ops p₀ 0 0 0 =
      ∑ i ∈ Finset.Icc (e + 1) (Fintype.card ι),
        perfectCoeff K (opsPerm ops) i * p₀ ^ i * (1 - p₀) ^ (Fintype.card ι - i) := by
  rw [pOut_perfect_eq_sum]; symm
  refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hnot ↦ ?_)
  · rw [Finset.mem_Icc] at hi ⊢; exact ⟨Nat.le_trans (Nat.le_add_left 1 e) hi.1, hi.2⟩
  · rw [Finset.mem_Icc] at hi hnot
    rw [perfectCoeff_eq_zero_of_isPurificationPerm K hpur (by omega), zero_mul, zero_mul]

/-! ### Four-parameter fault-count basis expansion -/

/-- Four-parameter fault-count basis monomial of the error model. -/
noncomputable def errorBasisTerm (n g₁ g₂ g₃ f₀ f₁ f₂ f₃ : ℕ) (p₀ pI pC pT : ℝ) : ℝ :=
  p₀ ^ f₀ * (1 - p₀) ^ (n - f₀) * (pI / 2) ^ f₁ * (1 - pI) ^ (g₁ - f₁) *
  (pC / 4) ^ f₂ * (1 - pC) ^ (g₂ - f₂) * (pT / 8) ^ f₃ * (1 - pT) ^ (g₃ - f₃)

theorem errorBasisTerm_def (n g₁ g₂ g₃ f₀ f₁ f₂ f₃ : ℕ) (p₀ pI pC pT : ℝ) :
    errorBasisTerm n g₁ g₂ g₃ f₀ f₁ f₂ f₃ p₀ pI pC pT =
      p₀ ^ f₀ * (1 - p₀) ^ (n - f₀) * (pI / 2) ^ f₁ * (1 - pI) ^ (g₁ - f₁) *
      (pC / 4) ^ f₂ * (1 - pC) ^ (g₂ - f₂) * (pT / 8) ^ f₃ * (1 - pT) ^ (g₃ - f₃) := by rfl

private lemma errorBasisTerm_eq_zero_of_zero_pos {n g₁ g₂ g₃ f₀ f₁ f₂ f₃ : ℕ} {p₀ pI pC pT : ℝ}
    (h : (p₀ = 0 ∧ f₀ ≠ 0) ∨ (pI = 0 ∧ f₁ ≠ 0) ∨ (pC = 0 ∧ f₂ ≠ 0) ∨ (pT = 0 ∧ f₃ ≠ 0)) :
    errorBasisTerm n g₁ g₂ g₃ f₀ f₁ f₂ f₃ p₀ pI pC pT = 0 := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    simp [errorBasisTerm, zero_div, zero_pow h]

/-- Finite index set of fault tuples `(f₀, f₁, f₂, f₃)` bounded by `(n, g₁, g₂, g₃)`. -/
def errorIndexSet (n g₁ g₂ g₃ : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  Finset.range (n + 1) ×ˢ Finset.range (g₁ + 1) ×ˢ Finset.range (g₂ + 1) ×ˢ Finset.range (g₃ + 1)

@[simp] theorem mem_errorIndexSet_iff {n g₁ g₂ g₃ : ℕ} {f : ℕ × ℕ × ℕ × ℕ} :
    f ∈ errorIndexSet n g₁ g₂ g₃ ↔ f.1 ≤ n ∧ f.2.1 ≤ g₁ ∧ f.2.2.1 ≤ g₂ ∧ f.2.2.2 ≤ g₃ := by
  simp only [errorIndexSet, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]

private lemma mem_errorIndexSet_mk {n g₁ g₂ g₃ a b e d : ℕ} :
    (a, b, e, d) ∈ errorIndexSet n g₁ g₂ g₃ ↔ a ≤ n ∧ b ≤ g₁ ∧ e ≤ g₂ ∧ d ≤ g₃ :=
  mem_errorIndexSet_iff

private def opInc {ι : Type*} : NoisyOp ι → (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ)
  | .idle _ => fun (a, b, e, d) ↦ (a, b + 1, e, d)
  | .gate (.cnot _ _ _) => fun (a, b, e, d) ↦ (a, b, e + 1, d)
  | .gate (.toffoli _ _ _ _ _ _) => fun (a, b, e, d) ↦ (a, b, e, d + 1)

private def opPred {ι : Type*} : NoisyOp ι → (ℕ × ℕ × ℕ × ℕ) → Option (ℕ × ℕ × ℕ × ℕ)
  | .idle _ => fun (a, b, e, d) ↦ match b with | 0 => none | k + 1 => some (a, k, e, d)
  | .gate (.cnot _ _ _) => fun (a, b, e, d) ↦
      match e with | 0 => none | k + 1 => some (a, b, k, d)
  | .gate (.toffoli _ _ _ _ _ _) => fun (a, b, e, d) ↦
      match d with | 0 => none | k + 1 => some (a, b, e, k)

private lemma opInc_injective {ι : Type*} (op : NoisyOp ι) : Function.Injective (opInc op) := by
  rintro ⟨a₁, b₁, e₁, d₁⟩ ⟨a₂, b₂, e₂, d₂⟩ h
  cases op with
  | idle _ =>
    simp only [opInc, Prod.mk.injEq, Nat.add_right_cancel_iff] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
  | gate g => cases g with
    | cnot _ _ _ =>
      simp only [opInc, Prod.mk.injEq, Nat.add_right_cancel_iff] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
    | toffoli _ _ _ _ _ _ =>
      simp only [opInc, Prod.mk.injEq, Nat.add_right_cancel_iff] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

private lemma opPred_opInc {ι : Type*} (op : NoisyOp ι) (f : ℕ × ℕ × ℕ × ℕ) :
    opPred op (opInc op f) = some f := by
  rcases f with ⟨a, b, e, d⟩; cases op with | idle _ => rfl | gate g => cases g <;> rfl

private lemma opInc_eq_of_opPred {ι : Type*} {op : NoisyOp ι} {f f' : ℕ × ℕ × ℕ × ℕ}
    (h : opPred op f = some f') : opInc op f' = f := by
  rcases f with ⟨a, b, e, d⟩
  cases op with
  | idle _ => cases b with | zero => cases h | succ _ => cases h; rfl
  | gate g => cases g with
    | cnot _ _ _ => cases e with | zero => cases h | succ _ => cases h; rfl
    | toffoli _ _ _ _ _ _ => cases d with | zero => cases h | succ _ => cases h; rfl

private lemma opPred_eq_some_iff {ι : Type*} (op : NoisyOp ι) (f f' : ℕ × ℕ × ℕ × ℕ) :
    opPred op f = some f' ↔ f = opInc op f' :=
  ⟨fun h ↦ (opInc_eq_of_opPred h).symm, fun h ↦ h ▸ opPred_opInc op f'⟩

private lemma opInc_mem_errorIndexSet {ι : Type*} (op : NoisyOp ι) {n g₁ g₂ g₃ : ℕ}
    {f : ℕ × ℕ × ℕ × ℕ} (hf : f ∈ errorIndexSet n g₁ g₂ g₃) :
    opInc op f ∈ errorIndexSet n (g₁ + if op.isIdle then 1 else 0)
      (g₂ + if op.isCNOT then 1 else 0) (g₃ + if op.isToffoli then 1 else 0) := by
  rcases f with ⟨a, b, e, d⟩; rw [mem_errorIndexSet_mk] at hf ⊢
  cases op with
  | idle _ =>
    simp only [opInc, NoisyOp.isIdle_idle, ↓reduceIte, NoisyOp.isCNOT_idle, Bool.false_eq_true,
      NoisyOp.isToffoli_idle, add_zero]; omega
  | gate g => cases g with
    | cnot _ _ _ =>
      simp only [opInc, NoisyOp.isIdle_gate, Bool.false_eq_true, ↓reduceIte, add_zero,
        NoisyOp.isCNOT_gate, Gate.isCNOT_cnot, NoisyOp.isToffoli_gate, Gate.isToffoli_cnot]; omega
    | toffoli _ _ _ _ _ _ =>
      simp only [opInc, NoisyOp.isIdle_gate, Bool.false_eq_true, ↓reduceIte, add_zero,
        NoisyOp.isCNOT_gate, Gate.isCNOT_toffoli, NoisyOp.isToffoli_gate,
        Gate.isToffoli_toffoli]; omega

private lemma opPred_mem_errorIndexSet {ι : Type*} (op : NoisyOp ι) {n g₁ g₂ g₃ : ℕ}
    {f f' : ℕ × ℕ × ℕ × ℕ}
    (hf : f ∈ errorIndexSet n (g₁ + if op.isIdle then 1 else 0)
      (g₂ + if op.isCNOT then 1 else 0) (g₃ + if op.isToffoli then 1 else 0))
    (hp : opPred op f = some f') : f' ∈ errorIndexSet n g₁ g₂ g₃ := by
  rcases f with ⟨a, b, e, d⟩; rw [mem_errorIndexSet_mk] at hf
  cases op with
  | idle _ => cases b with
    | zero => cases hp
    | succ _ =>
      cases hp; simp only [NoisyOp.isIdle_idle, ↓reduceIte, NoisyOp.isCNOT_idle,
        Bool.false_eq_true, NoisyOp.isToffoli_idle, add_zero] at hf
      exact mem_errorIndexSet_mk.mpr (by omega)
  | gate g => cases g with
    | cnot _ _ _ => cases e with
      | zero => cases hp
      | succ _ =>
        cases hp; simp only [NoisyOp.isIdle_gate, Bool.false_eq_true, ↓reduceIte, add_zero,
          NoisyOp.isCNOT_gate, Gate.isCNOT_cnot, NoisyOp.isToffoli_gate, Gate.isToffoli_cnot] at hf
        exact mem_errorIndexSet_mk.mpr (by omega)
    | toffoli _ _ _ _ _ _ => cases d with
      | zero => cases hp
      | succ _ =>
        cases hp; simp only [NoisyOp.isIdle_gate, Bool.false_eq_true, ↓reduceIte, add_zero,
          NoisyOp.isCNOT_gate, Gate.isCNOT_toffoli, NoisyOp.isToffoli_gate,
          Gate.isToffoli_toffoli] at hf
        exact mem_errorIndexSet_mk.mpr (by omega)

private noncomputable def basisStepKeep {ι : Type*} [DecidableEq ι] (op : NoisyOp ι)
    (c : (ℕ × ℕ × ℕ × ℕ) → (ι → ZMod 2) → ℝ) (f : ℕ × ℕ × ℕ × ℕ) (x : ι → ZMod 2) : ℝ :=
  c f (op.perm.symm x)

private noncomputable def basisStepFail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (op : NoisyOp ι) (c : (ℕ × ℕ × ℕ × ℕ) → (ι → ZMod 2) → ℝ)
    (f : ℕ × ℕ × ℕ × ℕ) (x : ι → ZMod 2) : ℝ :=
  match opPred op f with
  | none => 0
  | some f' => ∑ v ∈ suppSub op.support, c f' (x + v)

/-- Single-step recurrence operator on fault-count basis coefficients for operation `op`. -/
noncomputable def basisStepCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (op : NoisyOp ι) (c : (ℕ × ℕ × ℕ × ℕ) → (ι → ZMod 2) → ℝ)
    (f : ℕ × ℕ × ℕ × ℕ) (x : ι → ZMod 2) : ℝ :=
  basisStepKeep op c f x + basisStepFail op c f x

/-- Initial fault-count basis coefficient assigning weight `1` to `(hammingNorm x, 0, 0, 0)`. -/
noncomputable def initBasisCoeff {ι : Type*} [Fintype ι]
    (f : ℕ × ℕ × ℕ × ℕ) (x : ι → ZMod 2) : ℝ :=
  if f = (hammingNorm x, 0, 0, 0) then 1 else 0

theorem initBasisCoeff_def {ι : Type*} [Fintype ι] (f : ℕ × ℕ × ℕ × ℕ) (x : ι → ZMod 2) :
    initBasisCoeff f x = if f = (hammingNorm x, 0, 0, 0) then 1 else 0 := by rfl

/-- Propagate fault-count basis coefficients `c` along `ops` from head to tail. -/
noncomputable def evalBasisCoeff {ι : Type*} [Fintype ι] [DecidableEq ι] :
    List (NoisyOp ι) → ((ℕ × ℕ × ℕ × ℕ) → (ι → ZMod 2) → ℝ) →
      (ℕ × ℕ × ℕ × ℕ) → (ι → ZMod 2) → ℝ
  | [], c => c
  | op :: ops, c => evalBasisCoeff ops (basisStepCoeff op c)

@[simp] theorem evalBasisCoeff_nil {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : (ℕ × ℕ × ℕ × ℕ) → (ι → ZMod 2) → ℝ) : evalBasisCoeff [] c = c := by rfl

@[simp] theorem evalBasisCoeff_cons {ι : Type*} [Fintype ι] [DecidableEq ι]
    (op : NoisyOp ι) (ops : List (NoisyOp ι)) (c : (ℕ × ℕ × ℕ × ℕ) → (ι → ZMod 2) → ℝ) :
    evalBasisCoeff (op :: ops) c = evalBasisCoeff ops (basisStepCoeff op c) := by rfl

/-- Nonnegative coefficient of the basis term `f` at basis state `x` after executing `ops`. -/
noncomputable def basisDistCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) (f : ℕ × ℕ × ℕ × ℕ) (x : ι → ZMod 2) : ℝ :=
  evalBasisCoeff ops initBasisCoeff f x

theorem basisDistCoeff_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) (f : ℕ × ℕ × ℕ × ℕ) (x : ι → ZMod 2) :
    basisDistCoeff ops f x = evalBasisCoeff ops initBasisCoeff f x := by rfl

/-- Nonnegative coefficient of the basis term `f` in `pOut K ops`. -/
noncomputable def basisOutCoeff {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) (f : ℕ × ℕ × ℕ × ℕ) : ℝ :=
  (∑ x : ι → ZMod 2, basisDistCoeff ops f x * (outputErrorWeight K x : ℝ)) / K.card

theorem basisOutCoeff_def {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) (f : ℕ × ℕ × ℕ × ℕ) :
    basisOutCoeff K ops f =
      (∑ x : ι → ZMod 2, basisDistCoeff ops f x * (outputErrorWeight K x : ℝ)) / K.card := by rfl

private lemma basisStepCoeff_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (op : NoisyOp ι)
    {c : (ℕ × ℕ × ℕ × ℕ) → (ι → ZMod 2) → ℝ} (hc : ∀ f x, 0 ≤ c f x)
    (f : ℕ × ℕ × ℕ × ℕ) (x : ι → ZMod 2) : 0 ≤ basisStepCoeff op c f x := by
  refine add_nonneg (hc _ _) ?_; dsimp [basisStepFail]
  cases opPred op f with
  | none => exact le_rfl
  | some _ => exact Finset.sum_nonneg fun _ _ ↦ hc _ _

private lemma evalBasisCoeff_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) {c : (ℕ × ℕ × ℕ × ℕ) → (ι → ZMod 2) → ℝ}
    (hc : ∀ f x, 0 ≤ c f x) (f : ℕ × ℕ × ℕ × ℕ) (x : ι → ZMod 2) :
    0 ≤ evalBasisCoeff ops c f x := by
  induction ops generalizing c with
  | nil => exact hc f x
  | cons op ops ih => exact ih (basisStepCoeff_nonneg op hc)

theorem basisDistCoeff_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) (f : ℕ × ℕ × ℕ × ℕ) (x : ι → ZMod 2) :
    0 ≤ basisDistCoeff ops f x := by
  refine evalBasisCoeff_nonneg ops (fun g y ↦ ?_) f x
  rw [initBasisCoeff_def]; split_ifs <;> norm_num

theorem basisOutCoeff_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) (f : ℕ × ℕ × ℕ × ℕ) : 0 ≤ basisOutCoeff K ops f :=
  div_nonneg (Finset.sum_nonneg fun x _ ↦
    mul_nonneg (basisDistCoeff_nonneg ops f x) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

private lemma basisStepCoeff_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (op : NoisyOp ι) {n g₁ g₂ g₃ : ℕ} {c : (ℕ × ℕ × ℕ × ℕ) → (ι → ZMod 2) → ℝ}
    (hsupp : ∀ f ∉ errorIndexSet n g₁ g₂ g₃, ∀ x, c f x = 0) :
    ∀ f ∉ errorIndexSet n (g₁ + if op.isIdle then 1 else 0)
        (g₂ + if op.isCNOT then 1 else 0) (g₃ + if op.isToffoli then 1 else 0),
      ∀ x, basisStepCoeff op c f x = 0 := by
  intro f hf x
  have hk : basisStepKeep op c f x = 0 := hsupp f (fun hmem ↦ hf (by
    rw [mem_errorIndexSet_iff] at hmem ⊢; refine ⟨hmem.1, ?_, ?_, ?_⟩ <;> omega)) _
  have hfail : basisStepFail op c f x = 0 := by
    dsimp [basisStepFail]; rcases h : opPred op f with _ | f'
    · rfl
    · exact Finset.sum_eq_zero fun _ _ ↦
        hsupp f' (fun hmem ↦ hf (opInc_eq_of_opPred h ▸ opInc_mem_errorIndexSet op hmem)) _
  dsimp [basisStepCoeff]; rw [hk, hfail, add_zero]

private lemma sum_shift_eq {α β : Type*} [DecidableEq β] (S : Finset α) (φ : α → β)
    (hφ : Function.Injective φ) (S' : Finset β) (hsub : S.image φ ⊆ S')
    (F : β → ℝ) (hzero : ∀ f ∈ S', f ∉ S.image φ → F f = 0) :
    ∑ f ∈ S', F f = ∑ f ∈ S, F (φ f) := by
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun a _ b _ h ↦ hφ h)]

private lemma basisStep_sum_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n g₁ g₂ g₃ g₁' g₂' g₃' : ℕ} {p₀ pI pC pT pG : ℝ}
    {Q : Finset ι} {σ : Equiv.Perm (ι → ZMod 2)}
    {c fail : (ℕ × ℕ × ℕ × ℕ) → (ι → ZMod 2) → ℝ} {μ : (ι → ZMod 2) → ℝ}
    (hsupp : ∀ f ∉ errorIndexSet n g₁ g₂ g₃, ∀ x, c f x = 0)
    (hμ : ∀ x, μ x = ∑ f ∈ errorIndexSet n g₁ g₂ g₃,
      c f x * errorBasisTerm n g₁ g₂ g₃ f.1 f.2.1 f.2.2.1 f.2.2.2 p₀ pI pC pT)
    (hsub : errorIndexSet n g₁ g₂ g₃ ⊆ errorIndexSet n g₁' g₂' g₃')
    (hkeep : ∀ f ∈ errorIndexSet n g₁ g₂ g₃,
      errorBasisTerm n g₁' g₂' g₃' f.1 f.2.1 f.2.2.1 f.2.2.2 p₀ pI pC pT =
        (1 - pG) * errorBasisTerm n g₁ g₂ g₃ f.1 f.2.1 f.2.2.1 f.2.2.2 p₀ pI pC pT)
    (φ : (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ)) (hφ : Function.Injective φ)
    (hφsub : (errorIndexSet n g₁ g₂ g₃).image φ ⊆ errorIndexSet n g₁' g₂' g₃')
    (hshift : ∀ f, errorBasisTerm n g₁' g₂' g₃'
        (φ f).1 (φ f).2.1 (φ f).2.2.1 (φ f).2.2.2 p₀ pI pC pT =
      (pG / (2 ^ Q.card : ℝ)) *
        errorBasisTerm n g₁ g₂ g₃ f.1 f.2.1 f.2.2.1 f.2.2.2 p₀ pI pC pT)
    (hfail_φ : ∀ f x, fail (φ f) x = ∑ v ∈ suppSub Q, c f (x + v))
    (hfail_zero : ∀ f ∈ errorIndexSet n g₁' g₂' g₃',
      f ∉ (errorIndexSet n g₁ g₂ g₃).image φ → ∀ x, fail f x = 0)
    (x : ι → ZMod 2) :
    depolarizeStep Q pG μ σ x =
      ∑ f ∈ errorIndexSet n g₁' g₂' g₃',
        (c f (σ.symm x) + fail f x) *
          errorBasisTerm n g₁' g₂' g₃' f.1 f.2.1 f.2.2.1 f.2.2.2 p₀ pI pC pT := by
  let S := errorIndexSet n g₁ g₂ g₃; let S' := errorIndexSet n g₁' g₂' g₃'
  have h1 : ∑ f ∈ S', c f (σ.symm x) *
      errorBasisTerm n g₁' g₂' g₃' f.1 f.2.1 f.2.2.1 f.2.2.2 p₀ pI pC pT =
      (1 - pG) * μ (σ.symm x) := by
    rw [← Finset.sum_subset hsub (fun f _ hf ↦ by rw [hsupp f hf (σ.symm x), zero_mul]),
      hμ (σ.symm x), Finset.mul_sum]
    exact Finset.sum_congr rfl fun f hf ↦ by rw [hkeep f hf]; ring
  have h2 : ∑ f ∈ S', fail f x *
      errorBasisTerm n g₁' g₂' g₃' f.1 f.2.1 f.2.2.1 f.2.2.2 p₀ pI pC pT =
      (pG / (2 ^ Q.card : ℝ)) * ∑ v ∈ suppSub Q, μ (x + v) := by
    rw [sum_shift_eq S φ hφ S' hφsub _ (fun f hf hnot ↦ by rw [hfail_zero f hf hnot x, zero_mul])]
    simp_rw [hμ, Finset.mul_sum, Finset.sum_comm (s := suppSub Q)]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [hfail_φ, hshift, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [add_mul, Finset.sum_add_distrib]; rw [h1, h2, depolarizeStep_apply]

private lemma noisyOpStep_basis_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (op : NoisyOp ι) {g₁ g₂ g₃ : ℕ} (p₀ pI pC pT : ℝ)
    {c : (ℕ × ℕ × ℕ × ℕ) → (ι → ZMod 2) → ℝ} {μ : (ι → ZMod 2) → ℝ}
    (hsupp : ∀ f ∉ errorIndexSet (Fintype.card ι) g₁ g₂ g₃, ∀ x, c f x = 0)
    (hμ : ∀ x, μ x = ∑ f ∈ errorIndexSet (Fintype.card ι) g₁ g₂ g₃,
      c f x * errorBasisTerm (Fintype.card ι) g₁ g₂ g₃ f.1 f.2.1 f.2.2.1 f.2.2.2 p₀ pI pC pT)
    (x : ι → ZMod 2) :
    noisyOpStep op pI pC pT μ x =
      ∑ f ∈ errorIndexSet (Fintype.card ι) (g₁ + if op.isIdle then 1 else 0)
          (g₂ + if op.isCNOT then 1 else 0) (g₃ + if op.isToffoli then 1 else 0),
        basisStepCoeff op c f x * errorBasisTerm (Fintype.card ι)
          (g₁ + if op.isIdle then 1 else 0) (g₂ + if op.isCNOT then 1 else 0)
          (g₃ + if op.isToffoli then 1 else 0) f.1 f.2.1 f.2.2.1 f.2.2.2 p₀ pI pC pT := by
  let g₁' := g₁ + if op.isIdle then 1 else 0
  let g₂' := g₂ + if op.isCNOT then 1 else 0
  let g₃' := g₃ + if op.isToffoli then 1 else 0
  have hsub : errorIndexSet (Fintype.card ι) g₁ g₂ g₃ ⊆
      errorIndexSet (Fintype.card ι) g₁' g₂' g₃' := fun f hf ↦ by
    rw [mem_errorIndexSet_iff] at hf ⊢; refine ⟨hf.1, ?_, ?_, ?_⟩ <;> omega
  have hkeep : ∀ f ∈ errorIndexSet (Fintype.card ι) g₁ g₂ g₃,
      errorBasisTerm (Fintype.card ι) g₁' g₂' g₃' f.1 f.2.1 f.2.2.1 f.2.2.2 p₀ pI pC pT =
        (1 - op.errorProb pI pC pT) *
          errorBasisTerm (Fintype.card ι) g₁ g₂ g₃ f.1 f.2.1 f.2.2.1 f.2.2.2 p₀ pI pC pT := by
    intro f hf; rw [mem_errorIndexSet_iff] at hf
    cases op with
    | idle _ =>
      simp only [g₁', g₂', g₃', NoisyOp.isIdle_idle, ↓reduceIte, NoisyOp.isCNOT_idle,
        Bool.false_eq_true, NoisyOp.isToffoli_idle, add_zero, NoisyOp.errorProb_idle,
        errorBasisTerm, show g₁ + 1 - f.2.1 = g₁ - f.2.1 + 1 by omega, pow_succ']; ring
    | gate g => cases g with
      | cnot _ _ _ =>
        simp only [g₁', g₂', g₃', NoisyOp.isIdle_gate, Bool.false_eq_true, ↓reduceIte, add_zero,
          NoisyOp.isCNOT_gate, Gate.isCNOT_cnot, NoisyOp.isToffoli_gate, Gate.isToffoli_cnot,
          NoisyOp.errorProb_cnot, errorBasisTerm,
          show g₂ + 1 - f.2.2.1 = g₂ - f.2.2.1 + 1 by omega, pow_succ']; ring
      | toffoli _ _ _ _ _ _ =>
        simp only [g₁', g₂', g₃', NoisyOp.isIdle_gate, Bool.false_eq_true, ↓reduceIte, add_zero,
          NoisyOp.isCNOT_gate, Gate.isCNOT_toffoli, NoisyOp.isToffoli_gate,
          Gate.isToffoli_toffoli, NoisyOp.errorProb_toffoli, errorBasisTerm,
          show g₃ + 1 - f.2.2.2 = g₃ - f.2.2.2 + 1 by omega, pow_succ']; ring
  have hshift : ∀ f, errorBasisTerm (Fintype.card ι) g₁' g₂' g₃'
      (opInc op f).1 (opInc op f).2.1 (opInc op f).2.2.1 (opInc op f).2.2.2 p₀ pI pC pT =
      (op.errorProb pI pC pT / (2 ^ op.support.card : ℝ)) *
        errorBasisTerm (Fintype.card ι) g₁ g₂ g₃ f.1 f.2.1 f.2.2.1 f.2.2.2 p₀ pI pC pT := by
    intro ⟨a, b, e, d⟩
    cases op with
    | idle _ =>
      simp only [g₁', g₂', g₃', NoisyOp.isIdle_idle, ↓reduceIte, NoisyOp.isCNOT_idle,
        Bool.false_eq_true, NoisyOp.isToffoli_idle, add_zero, NoisyOp.support_idle,
        NoisyOp.errorProb_idle, Finset.card_singleton, opInc, errorBasisTerm,
        Nat.add_sub_add_right, pow_succ']
      ring
    | gate g => cases g with
      | cnot _ _ h =>
        simp only [g₁', g₂', g₃', NoisyOp.isIdle_gate, Bool.false_eq_true, ↓reduceIte, add_zero,
          NoisyOp.isCNOT_gate, Gate.isCNOT_cnot, NoisyOp.isToffoli_gate, Gate.isToffoli_cnot,
          NoisyOp.support_gate, Gate.support_cnot, NoisyOp.errorProb_cnot, Finset.card_pair h,
          opInc, errorBasisTerm, Nat.add_sub_add_right, pow_succ']; norm_num; ring
      | toffoli c₁ c₂ t h₁₂ h₁ h₂ =>
        have hc : ({c₁, c₂, t} : Finset ι).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h₁₂, h₁]), Finset.card_pair h₂]
        simp only [g₁', g₂', g₃', NoisyOp.isIdle_gate, Bool.false_eq_true, ↓reduceIte, add_zero,
          NoisyOp.isCNOT_gate, Gate.isCNOT_toffoli, NoisyOp.isToffoli_gate,
          Gate.isToffoli_toffoli, NoisyOp.support_gate, Gate.support_toffoli,
          NoisyOp.errorProb_toffoli, hc, opInc, errorBasisTerm, Nat.add_sub_add_right, pow_succ']
        norm_num; ring
  rw [noisyOpStep_apply]
  exact basisStep_sum_aux hsupp hμ hsub hkeep (opInc op) (opInc_injective op)
    (Finset.image_subset_iff.mpr fun _ h ↦ opInc_mem_errorIndexSet op h) hshift
    (fun _ _ ↦ by simp [basisStepFail, opPred_opInc])
    (fun f hf hnot _ ↦ by
      dsimp [basisStepFail]; rcases h : opPred op f with _ | f'
      · rfl
      · exact absurd (Finset.mem_image.mpr
          ⟨f', opPred_mem_errorIndexSet op hf h, opInc_eq_of_opPred h⟩) hnot) x

private lemma evalNoisyOps_basis_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) :
    ∀ {g₁ g₂ g₃ : ℕ} (p₀ pI pC pT : ℝ)
      (c : (ℕ × ℕ × ℕ × ℕ) → (ι → ZMod 2) → ℝ) (μ : (ι → ZMod 2) → ℝ),
      (∀ f ∉ errorIndexSet (Fintype.card ι) g₁ g₂ g₃, ∀ x, c f x = 0) →
      (∀ x, μ x = ∑ f ∈ errorIndexSet (Fintype.card ι) g₁ g₂ g₃,
        c f x * errorBasisTerm (Fintype.card ι) g₁ g₂ g₃ f.1 f.2.1 f.2.2.1 f.2.2.2 p₀ pI pC pT) →
      ∀ x, evalNoisyOps ops pI pC pT μ x =
        ∑ f ∈ errorIndexSet (Fintype.card ι)
            (g₁ + countIdle ops) (g₂ + countCNOT ops) (g₃ + countToffoli ops),
          evalBasisCoeff ops c f x * errorBasisTerm (Fintype.card ι)
            (g₁ + countIdle ops) (g₂ + countCNOT ops) (g₃ + countToffoli ops)
            f.1 f.2.1 f.2.2.1 f.2.2.2 p₀ pI pC pT := by
  induction ops with
  | nil => intro _ _ _ _ _ _ _ _ _ _ hμ x; simpa [evalBasisCoeff] using hμ x
  | cons op ops ih =>
    intro g₁ g₂ g₃ p₀ pI pC pT c μ hsupp hμ x
    rw [evalNoisyOps_cons, evalBasisCoeff_cons]
    have hsupp' := basisStepCoeff_support op hsupp
    have hstep := noisyOpStep_basis_step op p₀ pI pC pT hsupp hμ
    rw [show g₁ + countIdle (op :: ops) = (g₁ + if op.isIdle then 1 else 0) + countIdle ops by
        rw [countIdle_cons]; ring,
      show g₂ + countCNOT (op :: ops) = (g₂ + if op.isCNOT then 1 else 0) + countCNOT ops by
        rw [countCNOT_cons]; ring,
      show g₃ + countToffoli (op :: ops) =
        (g₃ + if op.isToffoli then 1 else 0) + countToffoli ops by rw [countToffoli_cons]; ring]
    exact ih p₀ pI pC pT (basisStepCoeff op c) (noisyOpStep op pI pC pT μ) hsupp' hstep x

/-- Four-parameter fault-count basis expansion for the state distribution after `ops`. -/
theorem evalNoisyOps_basis_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) (p₀ pI pC pT : ℝ) (x : ι → ZMod 2) :
    evalNoisyOps ops pI pC pT (initDist p₀) x =
      ∑ f ∈ errorIndexSet (Fintype.card ι)
          (countIdle ops) (countCNOT ops) (countToffoli ops),
        basisDistCoeff ops f x *
          errorBasisTerm (Fintype.card ι)
            (countIdle ops) (countCNOT ops) (countToffoli ops)
            f.1 f.2.1 f.2.2.1 f.2.2.2 p₀ pI pC pT := by
  have h0 := evalNoisyOps_basis_aux ops (g₁ := 0) (g₂ := 0) (g₃ := 0) p₀ pI pC pT
    initBasisCoeff (initDist p₀) ?_ ?_ x
  · simpa [basisDistCoeff] using h0
  · intro f hf y; rw [initBasisCoeff_def]; split_ifs with heq
    · exfalso; apply hf; rw [heq, mem_errorIndexSet_iff]
      exact ⟨hammingNorm_le_card_fintype, le_rfl, le_rfl, le_rfl⟩
    · rfl
  · intro y
    have hmem : (hammingNorm y, 0, 0, 0) ∈ errorIndexSet (Fintype.card ι) 0 0 0 :=
      mem_errorIndexSet_mk.mpr ⟨hammingNorm_le_card_fintype, le_rfl, le_rfl, le_rfl⟩
    rw [Finset.sum_eq_single (hammingNorm y, 0, 0, 0)]
    · simp [initBasisCoeff, errorBasisTerm, initDist_apply]
    · intro f _ hfne; simp [initBasisCoeff, hfne]
    · exact fun hnot ↦ absurd hmem hnot

/-- Four-parameter fault-count basis expansion of `pOut K ops` with nonnegative coefficients. -/
theorem pOut_basis_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) (p₀ pI pC pT : ℝ) :
    pOut K ops p₀ pI pC pT =
      ∑ f ∈ errorIndexSet (Fintype.card ι)
          (countIdle ops) (countCNOT ops) (countToffoli ops),
        basisOutCoeff K ops f *
          errorBasisTerm (Fintype.card ι)
            (countIdle ops) (countCNOT ops) (countToffoli ops)
            f.1 f.2.1 f.2.2.1 f.2.2.2 p₀ pI pC pT := by
  rw [pOut_def]; simp_rw [evalNoisyOps_basis_expansion, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_div]; refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hsum : ∑ x : ι → ZMod 2,
      basisDistCoeff ops f x * errorBasisTerm (Fintype.card ι) (countIdle ops) (countCNOT ops)
        (countToffoli ops) f.1 f.2.1 f.2.2.1 f.2.2.2 p₀ pI pC pT *
        (outputErrorWeight K x : ℝ) =
      (∑ x : ι → ZMod 2, basisDistCoeff ops f x * (outputErrorWeight K x : ℝ)) *
        errorBasisTerm (Fintype.card ι) (countIdle ops) (countCNOT ops) (countToffoli ops)
          f.1 f.2.1 f.2.2.1 f.2.2.2 p₀ pI pC pT := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, mul_div_right_comm, basisOutCoeff]

/-! ### Algebraic recurrences and single- and double-fault reductions for `basisDistCoeff` -/

private lemma evalBasisCoeff_append {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops₁ ops₂ : List (NoisyOp ι)) (c : (ℕ × ℕ × ℕ × ℕ) → (ι → ZMod 2) → ℝ) :
    evalBasisCoeff (ops₁ ++ ops₂) c = evalBasisCoeff ops₂ (evalBasisCoeff ops₁ c) := by
  induction ops₁ generalizing c with
  | nil => rfl
  | cons op ops₁ ih => exact ih (basisStepCoeff op c)

private lemma evalBasisCoeff_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) (f : ℕ × ℕ × ℕ × ℕ) (x : ι → ZMod 2) :
    evalBasisCoeff ops (fun _ _ ↦ 0) f x = 0 := by
  induction ops generalizing f x with
  | nil => rfl
  | cons op ops ih =>
    have h0 : basisStepCoeff op (fun (_ : ℕ × ℕ × ℕ × ℕ) (_ : ι → ZMod 2) ↦ (0 : ℝ)) =
        fun _ _ ↦ 0 := by
      ext g y; dsimp [basisStepCoeff, basisStepKeep, basisStepFail]
      cases opPred op g <;> simp
    rw [evalBasisCoeff_cons, h0, ih]

private lemma evalBasisCoeff_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) (c₁ c₂ : (ℕ × ℕ × ℕ × ℕ) → (ι → ZMod 2) → ℝ)
    (f : ℕ × ℕ × ℕ × ℕ) (x : ι → ZMod 2) :
    evalBasisCoeff ops (fun g y ↦ c₁ g y + c₂ g y) f x =
      evalBasisCoeff ops c₁ f x + evalBasisCoeff ops c₂ f x := by
  induction ops generalizing c₁ c₂ with
  | nil => rfl
  | cons op ops ih =>
    have hadd : basisStepCoeff op (fun g y ↦ c₁ g y + c₂ g y) =
        fun g y ↦ basisStepCoeff op c₁ g y + basisStepCoeff op c₂ g y := by
      ext g y; dsimp [basisStepCoeff, basisStepKeep, basisStepFail]
      cases opPred op g with
      | none => simp
      | some f' => dsimp only; rw [Finset.sum_add_distrib]; ring
    rw [evalBasisCoeff_cons, hadd, ih]; rfl

private lemma evalBasisCoeff_sum {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset α) (ops : List (NoisyOp ι))
    (c : α → (ℕ × ℕ × ℕ × ℕ) → (ι → ZMod 2) → ℝ) (f : ℕ × ℕ × ℕ × ℕ) (x : ι → ZMod 2) :
    evalBasisCoeff ops (fun g y ↦ ∑ s ∈ S, c s g y) f x =
      ∑ s ∈ S, evalBasisCoeff ops (c s) f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using evalBasisCoeff_zero ops f x
  | insert s S hs ih =>
    have hfun : (fun g y ↦ ∑ t ∈ insert s S, c t g y) =
        fun g y ↦ c s g y + ∑ t ∈ S, c t g y := by
      ext g y; exact Finset.sum_insert hs
    rw [hfun, evalBasisCoeff_add, ih, Finset.sum_insert hs]

private lemma evalBasisCoeff_congr_fst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) {a : ℕ} {c₁ c₂ : (ℕ × ℕ × ℕ × ℕ) → (ι → ZMod 2) → ℝ}
    (hc : ∀ b e d y, c₁ (a, b, e, d) y = c₂ (a, b, e, d) y) :
    ∀ b e d x, evalBasisCoeff ops c₁ (a, b, e, d) x = evalBasisCoeff ops c₂ (a, b, e, d) x := by
  induction ops generalizing c₁ c₂ with
  | nil => exact hc
  | cons op ops ih =>
    refine ih fun b e d y ↦ ?_
    dsimp [basisStepCoeff, basisStepKeep, basisStepFail]
    rw [hc b e d (op.perm.symm y)]
    congr 1
    cases h : opPred op (a, b, e, d) with
    | none => rfl
    | some f' =>
      rcases f' with ⟨a', b', e', d'⟩
      have ha : a' = a := by
        have hi := opInc_eq_of_opPred h
        cases op with
        | idle _ => simp only [opInc, Prod.mk.injEq] at hi; exact hi.1
        | gate g => cases g <;> simp only [opInc, Prod.mk.injEq] at hi <;> exact hi.1
      subst ha
      exact Finset.sum_congr rfl fun v _ ↦ hc b' e' d' (y + v)

theorem basisDistCoeff_nil {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℕ × ℕ × ℕ × ℕ) (x : ι → ZMod 2) :
    basisDistCoeff [] f x = if f = (hammingNorm x, 0, 0, 0) then 1 else 0 := by
  rw [basisDistCoeff_def, evalBasisCoeff_nil, initBasisCoeff_def]

theorem basisDistCoeff_cons {ι : Type*} [Fintype ι] [DecidableEq ι]
    (op : NoisyOp ι) (ops : List (NoisyOp ι)) (f : ℕ × ℕ × ℕ × ℕ) (x : ι → ZMod 2) :
    basisDistCoeff (op :: ops) f x = evalBasisCoeff ops (basisStepCoeff op initBasisCoeff) f x := by
  rw [basisDistCoeff_def, evalBasisCoeff_cons]

/-- Snoc recurrence for `basisDistCoeff` upon appending an idle operation. -/
theorem basisDistCoeff_append_singleton_idle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) (q : ι) (a b e d : ℕ) (x : ι → ZMod 2) :
    basisDistCoeff (ops ++ [.idle q]) (a, b, e, d) x =
      basisDistCoeff ops (a, b, e, d) x +
        match b with
        | 0 => 0
        | b' + 1 =>
            basisDistCoeff ops (a, b', e, d) x +
              basisDistCoeff ops (a, b', e, d) (x + Pi.single q 1) := by
  rw [basisDistCoeff_def, evalBasisCoeff_append, evalBasisCoeff_cons, evalBasisCoeff_nil]
  have hid : (1 : Equiv.Perm (ι → ZMod 2)).symm x = x := rfl
  dsimp [basisStepCoeff, basisStepKeep, basisStepFail, opPred]
  rw [hid]
  cases b with
  | zero => rfl
  | succ b' =>
    have hs := sum_suppSub_singleton q (fun v ↦ basisDistCoeff ops (a, b', e, d) (x + v))
    simp only [add_zero] at hs
    simp only [← basisDistCoeff_def, hs]

/-- Snoc recurrence for `basisDistCoeff` upon appending a CNOT gate. -/
theorem basisDistCoeff_append_singleton_cnot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) (c t : ι) (h : c ≠ t) (a b e d : ℕ) (x : ι → ZMod 2) :
    basisDistCoeff (ops ++ [.gate (.cnot c t h)]) (a, b, e, d) x =
      basisDistCoeff ops (a, b, e, d) ((gatePerm (.cnot c t h)).symm x) +
        match e with
        | 0 => 0
        | e' + 1 =>
            basisDistCoeff ops (a, b, e', d) x +
              basisDistCoeff ops (a, b, e', d) (x + Pi.single c 1) +
              basisDistCoeff ops (a, b, e', d) (x + Pi.single t 1) +
              basisDistCoeff ops (a, b, e', d) (x + (Pi.single c 1 + Pi.single t 1)) := by
  rw [basisDistCoeff_def, evalBasisCoeff_append, evalBasisCoeff_cons, evalBasisCoeff_nil]
  dsimp [basisStepCoeff, basisStepKeep, basisStepFail, opPred]
  cases e with
  | zero => rfl
  | succ e' =>
    have hs := sum_suppSub_pair h (fun v ↦ basisDistCoeff ops (a, b, e', d) (x + v))
    simp only [add_zero] at hs
    simp only [← basisDistCoeff_def, hs, add_assoc]

/-- Snoc recurrence for `basisDistCoeff` upon appending a Toffoli gate. -/
theorem basisDistCoeff_append_singleton_toffoli {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) (c₁ c₂ t : ι) (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (a b e d : ℕ) (x : ι → ZMod 2) :
    basisDistCoeff (ops ++ [.gate (.toffoli c₁ c₂ t h₁₂ h₁ h₂)]) (a, b, e, d) x =
      basisDistCoeff ops (a, b, e, d) ((gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂)).symm x) +
        match d with
        | 0 => 0
        | d' + 1 =>
            basisDistCoeff ops (a, b, e, d') x +
              basisDistCoeff ops (a, b, e, d') (x + Pi.single c₁ 1) +
              basisDistCoeff ops (a, b, e, d') (x + Pi.single c₂ 1) +
              basisDistCoeff ops (a, b, e, d') (x + (Pi.single c₁ 1 + Pi.single c₂ 1)) +
              basisDistCoeff ops (a, b, e, d') (x + Pi.single t 1) +
              basisDistCoeff ops (a, b, e, d') (x + (Pi.single c₁ 1 + Pi.single t 1)) +
              basisDistCoeff ops (a, b, e, d') (x + (Pi.single c₂ 1 + Pi.single t 1)) +
              basisDistCoeff ops (a, b, e, d')
                (x + (Pi.single c₁ 1 + Pi.single c₂ 1 + Pi.single t 1)) := by
  rw [basisDistCoeff_def, evalBasisCoeff_append, evalBasisCoeff_cons, evalBasisCoeff_nil]
  dsimp [basisStepCoeff, basisStepKeep, basisStepFail, opPred]
  cases d with
  | zero => rfl
  | succ d' =>
    have hs := sum_suppSub_triple h₁₂ h₁ h₂ (fun v ↦ basisDistCoeff ops (a, b, e, d') (x + v))
    simp only [add_zero] at hs
    simp only [← basisDistCoeff_def, hs, add_assoc]

/-- Exact characterization of `basisDistCoeff` when all idle and gate fault counts are zero. -/
theorem basisDistCoeff_zero_rest {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) (a : ℕ) (x : ι → ZMod 2) :
    basisDistCoeff ops (a, 0, 0, 0) x =
      if hammingNorm ((opsPerm ops).symm x) = a then 1 else 0 := by
  have hgen : ∀ c (y : ι → ZMod 2),
      evalBasisCoeff ops c (a, 0, 0, 0) y = c (a, 0, 0, 0) ((opsPerm ops).symm y) := by
    induction ops with
    | nil => intro c y; rfl
    | cons op ops ih =>
      intro c y
      rw [evalBasisCoeff_cons, ih]
      have hfail : basisStepFail op c (a, 0, 0, 0) ((opsPerm ops).symm y) = 0 := by
        dsimp [basisStepFail]; cases op with | idle _ => rfl | gate g => cases g <;> rfl
      rw [basisStepCoeff, hfail, add_zero, basisStepKeep, opsPerm_cons, Equiv.Perm.mul_def,
        Equiv.symm_trans_apply]
  rw [basisDistCoeff_def, hgen]; simp [initBasisCoeff, eq_comm]

/-- Exact equivalence between zero-gate-fault `basisOutCoeff` and `perfectCoeff`. -/
theorem basisOutCoeff_perfect {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) (a : ℕ) :
    basisOutCoeff K ops (a, 0, 0, 0) = perfectCoeff K (opsPerm ops) a := by
  rw [basisOutCoeff_def, perfectCoeff]; congr 1
  simp_rw [basisDistCoeff_zero_rest]
  rw [← Equiv.sum_comp (opsPerm ops)
    (fun x ↦ (if hammingNorm ((opsPerm ops).symm x) = a then (1 : ℝ) else 0) *
      (outputErrorWeight K x : ℝ))]
  simp_rw [Equiv.symm_apply_apply]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> simp

private noncomputable def deltaBasis {ι : Type*} [Fintype ι]
    (f₀ : ℕ × ℕ × ℕ × ℕ) (x₀ : ι → ZMod 2) (f : ℕ × ℕ × ℕ × ℕ) (x : ι → ZMod 2) : ℝ :=
  if f = f₀ ∧ x = x₀ then 1 else 0

private lemma basisStepCoeff_deltaBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (op : NoisyOp ι) (f₀ : ℕ × ℕ × ℕ × ℕ) (x₀ : ι → ZMod 2) (f : ℕ × ℕ × ℕ × ℕ)
    (y : ι → ZMod 2) :
    basisStepCoeff op (deltaBasis f₀ x₀) f y =
      deltaBasis f₀ (op.perm x₀) f y +
        ∑ v ∈ suppSub op.support, deltaBasis (opInc op f₀) (x₀ + v) f y := by
  have hkeep : basisStepKeep op (deltaBasis f₀ x₀) f y = deltaBasis f₀ (op.perm x₀) f y := by
    simp [basisStepKeep, deltaBasis, Equiv.symm_apply_eq]
  have hfail : basisStepFail op (deltaBasis f₀ x₀) f y =
      ∑ v ∈ suppSub op.support, deltaBasis (opInc op f₀) (x₀ + v) f y := by
    dsimp [basisStepFail]
    rcases h : opPred op f with _ | f'
    · symm; refine Finset.sum_eq_zero fun v _ ↦ ?_
      exact ite_eq_right_iff.mpr fun heq ↦ by
        have h1 := (opPred_eq_some_iff op f f₀).mpr heq.1; rw [h] at h1; cases h1
    · have hf : f = opInc op f' := (opPred_eq_some_iff op f f').mp h
      by_cases hff' : f' = f₀
      · subst hff'; subst hf
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have heqv : y + v = x₀ ↔ y = x₀ + v := by
          constructor <;> intro hxy
          · rw [← hxy]; ext i; simp only [Pi.add_apply]
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
          · rw [hxy]; ext i; simp only [Pi.add_apply]
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        simp [deltaBasis, heqv]
      · have hne : f ≠ opInc op f₀ := fun heq ↦ hff' (opInc_injective op (hf.symm.trans heq))
        dsimp only
        rw [Finset.sum_eq_zero (fun v _ ↦ by
            dsimp [deltaBasis]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc.1 hff'),
          Finset.sum_eq_zero (fun v _ ↦ by
            dsimp [deltaBasis]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc.1 hne)]
  dsimp [basisStepCoeff]; rw [hkeep, hfail]

private lemma evalBasisCoeff_cons_deltaBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (op : NoisyOp ι) (ops : List (NoisyOp ι)) (f₀ : ℕ × ℕ × ℕ × ℕ) (x₀ : ι → ZMod 2)
    (f : ℕ × ℕ × ℕ × ℕ) (x : ι → ZMod 2) :
    evalBasisCoeff (op :: ops) (deltaBasis f₀ x₀) f x =
      evalBasisCoeff ops (deltaBasis f₀ (op.perm x₀)) f x +
        ∑ v ∈ suppSub op.support,
          evalBasisCoeff ops (deltaBasis (opInc op f₀) (x₀ + v)) f x := by
  rw [evalBasisCoeff_cons]
  have hfn : basisStepCoeff op (deltaBasis f₀ x₀) = fun g y ↦
      deltaBasis f₀ (op.perm x₀) g y +
        ∑ v ∈ suppSub op.support, deltaBasis (opInc op f₀) (x₀ + v) g y := by
    ext g y; exact basisStepCoeff_deltaBasis op f₀ x₀ g y
  rw [hfn, evalBasisCoeff_add, evalBasisCoeff_sum]

private lemma evalBasisCoeff_deltaBasis_eq_zero_of_not_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] (ops : List (NoisyOp ι)) :
    ∀ {f₀ f : ℕ × ℕ × ℕ × ℕ} {x₀ x : ι → ZMod 2},
      ¬ (f₀.1 = f.1 ∧ f₀.2.1 ≤ f.2.1 ∧ f₀.2.2.1 ≤ f.2.2.1 ∧ f₀.2.2.2 ≤ f.2.2.2) →
      evalBasisCoeff ops (deltaBasis f₀ x₀) f x = 0 := by
  induction ops with
  | nil =>
    intro f₀ f x₀ x hnot
    rw [evalBasisCoeff_nil, deltaBasis]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (h.1 ▸ ⟨rfl, le_rfl, le_rfl, le_rfl⟩) hnot
  | cons op ops ih =>
    intro ⟨a₀, b₀, e₀, d₀⟩ ⟨a, b, e, d⟩ x₀ x hnot
    dsimp only at hnot
    rw [evalBasisCoeff_cons_deltaBasis, ih hnot, zero_add]
    refine Finset.sum_eq_zero fun v _ ↦ ih fun hle ↦ hnot ?_
    cases op with
    | idle _ => simp only [opInc] at hle; exact ⟨hle.1, by omega, hle.2.2.1, hle.2.2.2⟩
    | gate g => cases g with
      | cnot _ _ _ => simp only [opInc] at hle; exact ⟨hle.1, hle.2.1, by omega, hle.2.2.2⟩
      | toffoli _ _ _ _ _ _ =>
        simp only [opInc] at hle; exact ⟨hle.1, hle.2.1, hle.2.2.1, by omega⟩

private lemma evalBasisCoeff_deltaBasis_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) :
    ∀ {f₀ : ℕ × ℕ × ℕ × ℕ} {x₀ x : ι → ZMod 2},
      evalBasisCoeff ops (deltaBasis f₀ x₀) f₀ x = if x = opsPerm ops x₀ then 1 else 0 := by
  induction ops with
  | nil =>
    intro f₀ x₀ x; simp only [evalBasisCoeff_nil, deltaBasis, true_and, opsPerm_nil,
      Equiv.Perm.one_apply]; by_cases hx : x = x₀ <;> simp [hx]
  | cons op ops ih =>
    intro f₀ x₀ x
    rw [evalBasisCoeff_cons_deltaBasis, ih]
    have hfail : ∑ v ∈ suppSub op.support,
        evalBasisCoeff ops (deltaBasis (opInc op f₀) (x₀ + v)) f₀ x = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ evalBasisCoeff_deltaBasis_eq_zero_of_not_le ops fun h ↦ ?_
      rcases f₀ with ⟨a₀, b₀, e₀, d₀⟩
      cases op with
      | idle _ => simp only [opInc] at h; omega
      | gate g => cases g <;> simp only [opInc] at h <;> omega
    rw [hfail, add_zero, opsPerm_cons, Equiv.Perm.mul_apply]

private lemma basisDistCoeff_eq_sum_powersetCard_delta {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) (a b e d : ℕ) (x : ι → ZMod 2) :
    basisDistCoeff ops (a, b, e, d) x =
      ∑ s ∈ (Finset.univ : Finset ι).powersetCard a,
        evalBasisCoeff ops (deltaBasis (a, 0, 0, 0) (fun i ↦ if i ∈ s then 1 else 0))
          (a, b, e, d) x := by
  rw [basisDistCoeff_def, ← evalBasisCoeff_sum]
  refine evalBasisCoeff_congr_fst ops (a := a) (fun b' e' d' y ↦ ?_) b e d x
  dsimp [initBasisCoeff, deltaBasis]
  rcases eq_or_ne (b', e', d') (0, 0, 0) with hbed | hbed
  · obtain ⟨rfl, rfl, rfl⟩ := hbed
    have hcard : (a, 0, 0, 0) = (hammingNorm y, 0, 0, 0) ↔ hammingNorm y = a := by
      simp [eq_comm]
    by_cases hy : hammingNorm y = a
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hcard.mpr hy) hn)]
      have hmem : vecEquivFinset y ∈ (Finset.univ : Finset ι).powersetCard a := by
        rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, hy⟩
      symm; rw [Finset.sum_eq_single (vecEquivFinset y)]
      · refine ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ⟨rfl, ?_⟩))
        ext i; simp only [vecEquivFinset, Equiv.coe_fn_mk, Finset.mem_filter,
          Finset.mem_univ, true_and]
        rcases zmod2_cases (y i) with h | h <;> simp [h]
      · intro s _ hne
        refine ite_eq_right_iff.mpr (fun ⟨_, hys⟩ ↦ False.elim (hne ?_))
        have hvs : vecEquivFinset y = s := by
          rw [hys]; ext i; by_cases hi : i ∈ s <;> simp [vecEquivFinset, hi]
        exact hvs.symm
      · exact fun hnot ↦ absurd hmem hnot
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hcard.mp h) hy)]; symm
      refine Finset.sum_eq_zero fun s hs ↦ ite_eq_right_iff.mpr (fun ⟨_, hys⟩ ↦ False.elim (hy ?_))
      rw [Finset.mem_powersetCard] at hs
      rw [hys]; simpa [hammingNorm] using hs.2
  · have hne : (a, b', e', d') ≠ (hammingNorm y, 0, 0, 0) := fun h ↦ by
      apply hbed; simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; symm
    refine Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hbed (by
      have h1 := h.1; simp only [Prod.mk.injEq] at h1
      exact Prod.ext h1.2.1 (Prod.ext h1.2.2.1 h1.2.2.2)))

/-- Sum of output error weights across single-idle-fault trajectories starting at `x₀`. -/
def singleIdleErrorSum {ι : Type*} [DecidableEq ι]
    (K : Finset ι) (x₀ : ι → ZMod 2) : List (NoisyOp ι) → ℕ
  | [] => 0
  | .idle q :: ops =>
      singleIdleErrorSum K x₀ ops +
        outputErrorWeight K (opsPerm ops x₀) +
        outputErrorWeight K (opsPerm ops (x₀ + Pi.single q 1))
  | .gate g :: ops => singleIdleErrorSum K (gatePerm g x₀) ops

/-- Sum of output error weights across single-CNOT-fault trajectories starting at `x₀`. -/
def singleCNOTErrorSum {ι : Type*} [DecidableEq ι]
    (K : Finset ι) (x₀ : ι → ZMod 2) : List (NoisyOp ι) → ℕ
  | [] => 0
  | .idle _ :: ops => singleCNOTErrorSum K x₀ ops
  | .gate (.cnot c t h) :: ops =>
      singleCNOTErrorSum K (gatePerm (.cnot c t h) x₀) ops +
        (outputErrorWeight K (opsPerm ops x₀) +
         outputErrorWeight K (opsPerm ops (x₀ + Pi.single c 1)) +
         outputErrorWeight K (opsPerm ops (x₀ + Pi.single t 1)) +
         outputErrorWeight K (opsPerm ops (x₀ + Pi.single c 1 + Pi.single t 1)))
  | .gate (.toffoli c₁ c₂ t h₁₂ h₁ h₂) :: ops =>
      singleCNOTErrorSum K (gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂) x₀) ops

/-- Sum of output error weights across single-Toffoli-fault trajectories starting at `x₀`. -/
def singleToffoliErrorSum {ι : Type*} [DecidableEq ι]
    (K : Finset ι) (x₀ : ι → ZMod 2) : List (NoisyOp ι) → ℕ
  | [] => 0
  | .idle _ :: ops => singleToffoliErrorSum K x₀ ops
  | .gate (.cnot c t h) :: ops =>
      singleToffoliErrorSum K (gatePerm (.cnot c t h) x₀) ops
  | .gate (.toffoli c₁ c₂ t h₁₂ h₁ h₂) :: ops =>
      singleToffoliErrorSum K (gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂) x₀) ops +
        (outputErrorWeight K (opsPerm ops x₀) +
         outputErrorWeight K (opsPerm ops (x₀ + Pi.single c₁ 1)) +
         outputErrorWeight K (opsPerm ops (x₀ + Pi.single c₂ 1)) +
         outputErrorWeight K (opsPerm ops (x₀ + Pi.single c₁ 1 + Pi.single c₂ 1)) +
         outputErrorWeight K (opsPerm ops (x₀ + Pi.single t 1)) +
         outputErrorWeight K (opsPerm ops (x₀ + Pi.single c₁ 1 + Pi.single t 1)) +
         outputErrorWeight K (opsPerm ops (x₀ + Pi.single c₂ 1 + Pi.single t 1)) +
         outputErrorWeight K (opsPerm ops (x₀ + Pi.single c₁ 1 + Pi.single c₂ 1 + Pi.single t 1)))

/-- Sum of output error weights across two-idle-fault trajectories starting at `x₀`. -/
def doubleIdleErrorSum {ι : Type*} [DecidableEq ι]
    (K : Finset ι) (x₀ : ι → ZMod 2) : List (NoisyOp ι) → ℕ
  | [] => 0
  | .idle q :: ops =>
      doubleIdleErrorSum K x₀ ops +
        singleIdleErrorSum K x₀ ops +
        singleIdleErrorSum K (x₀ + Pi.single q 1) ops
  | .gate g :: ops => doubleIdleErrorSum K (gatePerm g x₀) ops

private lemma sum_deltaBasis_self_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset ι) (ops : List (NoisyOp ι)) (f₀ : ℕ × ℕ × ℕ × ℕ) (x₀ : ι → ZMod 2) :
    ∑ x : ι → ZMod 2, evalBasisCoeff ops (deltaBasis f₀ x₀) f₀ x * (outputErrorWeight K x : ℝ) =
      (outputErrorWeight K (opsPerm ops x₀) : ℝ) := by
  simp_rw [evalBasisCoeff_deltaBasis_self]
  rw [Finset.sum_eq_single (opsPerm ops x₀)]
  · simp
  · intro x _ hx; simp [hx]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma sum_deltaBasis_fail_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset ι) (op : NoisyOp ι) (ops : List (NoisyOp ι)) (f₀ f : ℕ × ℕ × ℕ × ℕ)
    (x₀ : ι → ZMod 2)
    (hnot : ¬ ((opInc op f₀).1 = f.1 ∧ (opInc op f₀).2.1 ≤ f.2.1 ∧
      (opInc op f₀).2.2.1 ≤ f.2.2.1 ∧ (opInc op f₀).2.2.2 ≤ f.2.2.2)) :
    ∑ x : ι → ZMod 2, (∑ v ∈ suppSub op.support,
      evalBasisCoeff ops (deltaBasis (opInc op f₀) (x₀ + v)) f x) *
      (outputErrorWeight K x : ℝ) = 0 := by
  refine Finset.sum_eq_zero fun x _ ↦ mul_eq_zero_of_left ?_ _
  exact Finset.sum_eq_zero fun v _ ↦ evalBasisCoeff_deltaBasis_eq_zero_of_not_le ops hnot

private lemma sum_deltaBasis_single_idle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset ι) (ops : List (NoisyOp ι)) (a b e d : ℕ) (x₀ : ι → ZMod 2) :
    ∑ x : ι → ZMod 2,
        evalBasisCoeff ops (deltaBasis (a, b, e, d) x₀) (a, b + 1, e, d) x *
          (outputErrorWeight K x : ℝ) =
      (singleIdleErrorSum K x₀ ops : ℝ) := by
  induction ops generalizing x₀ with
  | nil =>
    simp only [singleIdleErrorSum, Nat.cast_zero]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [evalBasisCoeff_nil, deltaBasis, ite_eq_right_iff.mpr (fun h ↦ by cases h.1), zero_mul]
  | cons op ops ih =>
    simp_rw [evalBasisCoeff_cons_deltaBasis, add_mul, Finset.sum_add_distrib]
    cases op with
    | idle q =>
      rw [NoisyOp.perm_idle, Equiv.Perm.one_apply, ih x₀, NoisyOp.support_idle]
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, sum_suppSub_singleton]
      simp only [opInc, add_zero, sum_deltaBasis_self_weight, singleIdleErrorSum, Nat.cast_add]
      ring
    | gate g =>
      rw [NoisyOp.perm_gate, ih (gatePerm g x₀),
        sum_deltaBasis_fail_zero K (.gate g) ops _ _ x₀ (by cases g <;> simp [opInc]), add_zero]
      cases g <;> rfl

private lemma sum_deltaBasis_single_cnot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset ι) (ops : List (NoisyOp ι)) (a b e d : ℕ) (x₀ : ι → ZMod 2) :
    ∑ x : ι → ZMod 2,
        evalBasisCoeff ops (deltaBasis (a, b, e, d) x₀) (a, b, e + 1, d) x *
          (outputErrorWeight K x : ℝ) =
      (singleCNOTErrorSum K x₀ ops : ℝ) := by
  induction ops generalizing x₀ with
  | nil =>
    simp only [singleCNOTErrorSum, Nat.cast_zero]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [evalBasisCoeff_nil, deltaBasis, ite_eq_right_iff.mpr (fun h ↦ by cases h.1), zero_mul]
  | cons op ops ih =>
    simp_rw [evalBasisCoeff_cons_deltaBasis, add_mul, Finset.sum_add_distrib]
    cases op with
    | idle q =>
      rw [NoisyOp.perm_idle, Equiv.Perm.one_apply, ih x₀,
        sum_deltaBasis_fail_zero K (.idle q) ops _ _ x₀ (by simp [opInc]), add_zero]; rfl
    | gate g => cases g with
      | cnot c t h =>
        rw [NoisyOp.perm_gate, ih (gatePerm (.cnot c t h) x₀), NoisyOp.support_gate,
          Gate.support_cnot]
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, sum_suppSub_pair h]
        simp only [opInc, add_zero, sum_deltaBasis_self_weight, singleCNOTErrorSum, Nat.cast_add,
          add_assoc]
      | toffoli c₁ c₂ t h₁₂ h₁ h₂ =>
        rw [NoisyOp.perm_gate, ih (gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂) x₀),
          sum_deltaBasis_fail_zero K (.gate (.toffoli c₁ c₂ t h₁₂ h₁ h₂)) ops _ _ x₀
            (by simp [opInc]), add_zero]; rfl

private lemma sum_deltaBasis_single_toffoli {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset ι) (ops : List (NoisyOp ι)) (a b e d : ℕ) (x₀ : ι → ZMod 2) :
    ∑ x : ι → ZMod 2,
        evalBasisCoeff ops (deltaBasis (a, b, e, d) x₀) (a, b, e, d + 1) x *
          (outputErrorWeight K x : ℝ) =
      (singleToffoliErrorSum K x₀ ops : ℝ) := by
  induction ops generalizing x₀ with
  | nil =>
    simp only [singleToffoliErrorSum, Nat.cast_zero]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [evalBasisCoeff_nil, deltaBasis, ite_eq_right_iff.mpr (fun h ↦ by cases h.1), zero_mul]
  | cons op ops ih =>
    simp_rw [evalBasisCoeff_cons_deltaBasis, add_mul, Finset.sum_add_distrib]
    cases op with
    | idle q =>
      rw [NoisyOp.perm_idle, Equiv.Perm.one_apply, ih x₀,
        sum_deltaBasis_fail_zero K (.idle q) ops _ _ x₀ (by simp [opInc]), add_zero]; rfl
    | gate g => cases g with
      | cnot c t h =>
        rw [NoisyOp.perm_gate, ih (gatePerm (.cnot c t h) x₀),
          sum_deltaBasis_fail_zero K (.gate (.cnot c t h)) ops _ _ x₀ (by simp [opInc]),
          add_zero]; rfl
      | toffoli c₁ c₂ t h₁₂ h₁ h₂ =>
        rw [NoisyOp.perm_gate, ih (gatePerm (.toffoli c₁ c₂ t h₁₂ h₁ h₂) x₀), NoisyOp.support_gate,
          Gate.support_toffoli]
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, sum_suppSub_triple h₁₂ h₁ h₂]
        simp only [opInc, add_zero, sum_deltaBasis_self_weight, singleToffoliErrorSum, Nat.cast_add,
          add_assoc]

private lemma sum_deltaBasis_double_idle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Finset ι) (ops : List (NoisyOp ι)) (a b e d : ℕ) (x₀ : ι → ZMod 2) :
    ∑ x : ι → ZMod 2,
        evalBasisCoeff ops (deltaBasis (a, b, e, d) x₀) (a, b + 2, e, d) x *
          (outputErrorWeight K x : ℝ) =
      (doubleIdleErrorSum K x₀ ops : ℝ) := by
  induction ops generalizing x₀ with
  | nil =>
    simp only [doubleIdleErrorSum, Nat.cast_zero]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [evalBasisCoeff_nil, deltaBasis, ite_eq_right_iff.mpr (fun h ↦ by cases h.1), zero_mul]
  | cons op ops ih =>
    simp_rw [evalBasisCoeff_cons_deltaBasis, add_mul, Finset.sum_add_distrib]
    cases op with
    | idle q =>
      rw [NoisyOp.perm_idle, Equiv.Perm.one_apply, ih x₀, NoisyOp.support_idle]
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, sum_suppSub_singleton]
      simp only [opInc, add_zero, show b + 2 = (b + 1) + 1 by ring,
        sum_deltaBasis_single_idle, doubleIdleErrorSum, Nat.cast_add]
      ring
    | gate g =>
      rw [NoisyOp.perm_gate, ih (gatePerm g x₀),
        sum_deltaBasis_fail_zero K (.gate g) ops _ _ x₀ (by cases g <;> simp [opInc]), add_zero]
      cases g <;> rfl

/-- Reduction of `basisOutCoeff K ops (a, 1, 0, 0)` to `singleIdleErrorSum`. -/
theorem basisOutCoeff_single_idle {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) (a : ℕ) :
    basisOutCoeff K ops (a, 1, 0, 0) =
      ((∑ s ∈ (Finset.univ : Finset ι).powersetCard a,
        singleIdleErrorSum K (fun i ↦ if i ∈ s then 1 else 0) ops : ℕ) : ℝ) / K.card := by
  rw [basisOutCoeff_def]
  simp_rw [basisDistCoeff_eq_sum_powersetCard_delta, Finset.sum_mul]
  rw [Finset.sum_comm]; push_cast
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  simpa using sum_deltaBasis_single_idle K ops a 0 0 0 (fun i ↦ if i ∈ s then 1 else 0)

/-- Zero-prep specialization of `basisOutCoeff_single_idle`. -/
theorem basisOutCoeff_zero_single_idle {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) :
    basisOutCoeff K ops (0, 1, 0, 0) = (singleIdleErrorSum K 0 ops : ℝ) / K.card := by
  rw [basisOutCoeff_single_idle, Finset.powersetCard_zero, Finset.sum_singleton]
  simp [Pi.zero_def]

/-- Reduction of `basisOutCoeff K ops (a, 0, 1, 0)` to `singleCNOTErrorSum`. -/
theorem basisOutCoeff_single_cnot {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) (a : ℕ) :
    basisOutCoeff K ops (a, 0, 1, 0) =
      ((∑ s ∈ (Finset.univ : Finset ι).powersetCard a,
        singleCNOTErrorSum K (fun i ↦ if i ∈ s then 1 else 0) ops : ℕ) : ℝ) / K.card := by
  rw [basisOutCoeff_def]
  simp_rw [basisDistCoeff_eq_sum_powersetCard_delta, Finset.sum_mul]
  rw [Finset.sum_comm]; push_cast
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  simpa using sum_deltaBasis_single_cnot K ops a 0 0 0 (fun i ↦ if i ∈ s then 1 else 0)

/-- Zero-prep specialization of `basisOutCoeff_single_cnot`. -/
theorem basisOutCoeff_zero_single_cnot {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) :
    basisOutCoeff K ops (0, 0, 1, 0) = (singleCNOTErrorSum K 0 ops : ℝ) / K.card := by
  rw [basisOutCoeff_single_cnot, Finset.powersetCard_zero, Finset.sum_singleton]
  simp [Pi.zero_def]

/-- Reduction of `basisOutCoeff K ops (a, 0, 0, 1)` to `singleToffoliErrorSum`. -/
theorem basisOutCoeff_single_toffoli {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) (a : ℕ) :
    basisOutCoeff K ops (a, 0, 0, 1) =
      ((∑ s ∈ (Finset.univ : Finset ι).powersetCard a,
        singleToffoliErrorSum K (fun i ↦ if i ∈ s then 1 else 0) ops : ℕ) : ℝ) / K.card := by
  rw [basisOutCoeff_def]
  simp_rw [basisDistCoeff_eq_sum_powersetCard_delta, Finset.sum_mul]
  rw [Finset.sum_comm]; push_cast
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  simpa using sum_deltaBasis_single_toffoli K ops a 0 0 0 (fun i ↦ if i ∈ s then 1 else 0)

/-- Zero-prep specialization of `basisOutCoeff_single_toffoli`. -/
theorem basisOutCoeff_zero_single_toffoli {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) :
    basisOutCoeff K ops (0, 0, 0, 1) = (singleToffoliErrorSum K 0 ops : ℝ) / K.card := by
  rw [basisOutCoeff_single_toffoli, Finset.powersetCard_zero, Finset.sum_singleton]
  simp [Pi.zero_def]

/-- Reduction of `basisOutCoeff K ops (a, 2, 0, 0)` to `doubleIdleErrorSum`. -/
theorem basisOutCoeff_double_idle {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) (a : ℕ) :
    basisOutCoeff K ops (a, 2, 0, 0) =
      ((∑ s ∈ (Finset.univ : Finset ι).powersetCard a,
        doubleIdleErrorSum K (fun i ↦ if i ∈ s then 1 else 0) ops : ℕ) : ℝ) / K.card := by
  rw [basisOutCoeff_def]
  simp_rw [basisDistCoeff_eq_sum_powersetCard_delta, Finset.sum_mul]
  rw [Finset.sum_comm]; push_cast
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  simpa using sum_deltaBasis_double_idle K ops a 0 0 0 (fun i ↦ if i ∈ s then 1 else 0)

/-- Zero-prep specialization of `basisOutCoeff_double_idle`. -/
theorem basisOutCoeff_zero_double_idle {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) :
    basisOutCoeff K ops (0, 2, 0, 0) = (doubleIdleErrorSum K 0 ops : ℝ) / K.card := by
  rw [basisOutCoeff_double_idle, Finset.powersetCard_zero, Finset.sum_singleton]
  simp [Pi.zero_def]

/-! ### Basis-coefficient invariance under schedule materialization -/

private lemma basisStepCoeff_idle_comm {ι : Type*} [Fintype ι] [DecidableEq ι] (q₁ q₂ : ι)
    (c : (ℕ × ℕ × ℕ × ℕ) → (ι → ZMod 2) → ℝ) :
    basisStepCoeff (.idle q₁) (basisStepCoeff (.idle q₂) c) =
      basisStepCoeff (.idle q₂) (basisStepCoeff (.idle q₁) c) := by
  ext ⟨a, b, e, d⟩ x
  have hstep : ∀ (q : ι) (c' : (ℕ × ℕ × ℕ × ℕ) → (ι → ZMod 2) → ℝ) (k : ℕ) (y : ι → ZMod 2),
      basisStepCoeff (.idle q) c' (a, k, e, d) y = c' (a, k, e, d) y +
        match k with
        | 0 => 0
        | k' + 1 => c' (a, k', e, d) y + c' (a, k', e, d) (y + Pi.single q 1) := by
    intro q c' k y
    have h1 : (1 : Equiv.Perm (ι → ZMod 2)).symm = 1 := rfl
    dsimp [basisStepCoeff, basisStepKeep, basisStepFail, opPred]
    rw [h1, Equiv.Perm.one_apply]
    cases k with
    | zero => rfl
    | succ k' =>
      have hs := sum_suppSub_singleton q (fun v ↦ c' (a, k', e, d) (y + v))
      simp only [add_zero] at hs
      simp only [hs]
  rcases b with _ | _ | b'
  · simp [hstep]
  · simp [hstep]; ring
  · simp only [hstep]
    rw [add_assoc x (Pi.single q₁ 1) (Pi.single q₂ 1),
      add_comm (Pi.single q₁ 1) (Pi.single q₂ 1), ← add_assoc]
    ring

private lemma evalBasisCoeff_idle_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {qs₁ qs₂ : List ι} (h : qs₁.Perm qs₂) (c : (ℕ × ℕ × ℕ × ℕ) → (ι → ZMod 2) → ℝ) :
    evalBasisCoeff (qs₁.map NoisyOp.idle) c = evalBasisCoeff (qs₂.map NoisyOp.idle) c := by
  induction h generalizing c with
  | nil => rfl
  | cons q _ ih => exact ih _
  | swap q₁ q₂ qs =>
    simp only [List.map_cons, evalBasisCoeff_cons, basisStepCoeff_idle_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ c).trans (ih₂ c)

private lemma roundFilter_perm {ι : Type*} [Fintype ι] [DecidableEq ι] {allQubits : List ι}
    (hnodup : allQubits.Nodup) (hmem : ∀ q : ι, q ∈ allQubits) (r : List (Gate ι)) :
    (allQubits.filter fun q ↦ q ∉ r.foldr (fun g s ↦ g.support ∪ s) ∅).Perm
      (Finset.univ.filter fun q ↦ q ∉ r.foldr (fun g s ↦ g.support ∪ s) ∅).toList := by
  refine (List.perm_ext_iff_of_nodup (hnodup.filter _) (Finset.nodup_toList _)).mpr fun q ↦ ?_
  simp [hmem q]

/-- `S.toNoisyOpsWith allQubits` has the same `basisDistCoeff` as `S.toNoisyOps`. -/
theorem basisDistCoeff_toNoisyOpsWith {ι : Type*} [Fintype ι] [DecidableEq ι]
    {allQubits : List ι} (hnodup : allQubits.Nodup) (hmem : ∀ q : ι, q ∈ allQubits)
    (S : ParallelSchedule ι) :
    basisDistCoeff (S.toNoisyOpsWith allQubits) = basisDistCoeff S.toNoisyOps := by
  ext f x
  rw [basisDistCoeff_def, basisDistCoeff_def, ParallelSchedule.toNoisyOpsWith_def,
    ParallelSchedule.toNoisyOps_def]
  suffices h : ∀ (rs : List (List (Gate ι))) c,
      evalBasisCoeff (rs.map (roundToNoisyOpsWith allQubits)).flatten c =
        evalBasisCoeff (rs.map roundToNoisyOps).flatten c by
    exact congrFun (congrFun (h S.rounds initBasisCoeff) f) x
  intro rs
  induction rs with
  | nil => intro c; rfl
  | cons r rs ih =>
    intro c
    simp only [List.map_cons, List.flatten_cons, evalBasisCoeff_append]
    have hr : evalBasisCoeff (roundToNoisyOpsWith allQubits r) c =
        evalBasisCoeff (roundToNoisyOps r) c := by
      rw [roundToNoisyOpsWith_def, roundToNoisyOps_def, evalBasisCoeff_append,
        evalBasisCoeff_append]
      exact evalBasisCoeff_idle_perm (roundFilter_perm hnodup hmem r) _
    rw [hr]; exact ih _

/-- `S.toNoisyOpsWith allQubits` has the same `basisOutCoeff` as `S.toNoisyOps`. -/
theorem basisOutCoeff_toNoisyOpsWith {ι : Type*} [Fintype ι] [DecidableEq ι]
    {allQubits : List ι} (hnodup : allQubits.Nodup) (hmem : ∀ q : ι, q ∈ allQubits)
    (K : Finset ι) (S : ParallelSchedule ι) :
    basisOutCoeff K (S.toNoisyOpsWith allQubits) = basisOutCoeff K S.toNoisyOps := by
  ext f
  simp only [basisOutCoeff_def, basisDistCoeff_toNoisyOpsWith hnodup hmem]

/-! ### Boundary identities and symmetry -/

/-- With no preparation, idle, or gate faults, `pOut` vanishes identically. -/
@[simp] theorem pOut_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) : pOut K ops 0 0 0 0 = 0 := by
  rw [pOut_perfect_eq_sum]
  exact Finset.sum_eq_zero fun i hi ↦ by simp [zero_pow (Nat.ne_of_gt (Finset.mem_Icc.mp hi).1)]

/-- The zero-fault basis coefficient `(0, 0, 0, 0)` vanishes in `pOut`. -/
@[simp] theorem basisOutCoeff_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) : basisOutCoeff K ops (0, 0, 0, 0) = 0 := by
  have h := pOut_basis_expansion K ops 0 0 0 0; rw [pOut_zero] at h
  have hmem : (0, 0, 0, 0) ∈ errorIndexSet (Fintype.card ι)
      (countIdle ops) (countCNOT ops) (countToffoli ops) :=
    mem_errorIndexSet_mk.mpr ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  rw [Finset.sum_eq_single (0, 0, 0, 0)] at h
  · simp [errorBasisTerm] at h; exact h.symm
  · rintro ⟨a, b, c, d⟩ _ hfne
    have hor : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 := by
      by_contra hnot; push Not at hnot; rcases hnot with ⟨rfl, rfl, rfl, rfl⟩; exact hfne rfl
    rcases hor with ha | hb | hc | hd
    · rw [errorBasisTerm_eq_zero_of_zero_pos (Or.inl ⟨rfl, ha⟩), mul_zero]
    · rw [errorBasisTerm_eq_zero_of_zero_pos (Or.inr (Or.inl ⟨rfl, hb⟩)), mul_zero]
    · rw [errorBasisTerm_eq_zero_of_zero_pos (Or.inr (Or.inr (Or.inl ⟨rfl, hc⟩))), mul_zero]
    · rw [errorBasisTerm_eq_zero_of_zero_pos (Or.inr (Or.inr (Or.inr ⟨rfl, hd⟩))), mul_zero]
  · exact fun hnot ↦ absurd hmem hnot

private lemma sum_outputErrorWeight_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι) :
    ∑ x : ι → ZMod 2, (outputErrorWeight K x : ℝ) = (K.card : ℝ) * 2 ^ (Fintype.card ι - 1) := by
  have hwt : ∀ x : ι → ZMod 2,
      (outputErrorWeight K x : ℝ) = ∑ k ∈ K, if x k ≠ 0 then (1 : ℝ) else 0 := fun x ↦ by
    rw [outputErrorWeight_def, Finset.card_filter, Nat.cast_sum]; simp
  simp_rw [hwt]; rw [Finset.sum_comm]
  have hper : ∀ k : ι,
      (∑ x : ι → ZMod 2, if x k ≠ 0 then (1 : ℝ) else 0) = 2 ^ (Fintype.card ι - 1) := by
    intro k
    let flip : (ι → ZMod 2) ≃ (ι → ZMod 2) := Equiv.addRight (Pi.single k (1 : ZMod 2))
    have hflip : ∑ x : ι → ZMod 2, (if x k ≠ 0 then (1 : ℝ) else 0) =
        ∑ x : ι → ZMod 2, (if (flip x) k ≠ 0 then (1 : ℝ) else 0) :=
      (Equiv.sum_comp flip (fun y ↦ if y k ≠ 0 then (1 : ℝ) else 0)).symm
    have hsplit : (∑ x : ι → ZMod 2, if x k ≠ 0 then (1 : ℝ) else 0) +
        (∑ x : ι → ZMod 2, if x k ≠ 0 then (1 : ℝ) else 0) = 2 ^ Fintype.card ι := by
      conv_lhs => rhs; rw [hflip]
      rw [← Finset.sum_add_distrib]
      calc ∑ x : ι → ZMod 2, ((if x k ≠ 0 then (1 : ℝ) else 0) +
              if (flip x) k ≠ 0 then (1 : ℝ) else 0)
          = ∑ _x : ι → ZMod 2, (1 : ℝ) := Finset.sum_congr rfl fun x _ ↦ by
            simp only [flip, Equiv.coe_addRight, Pi.add_apply, Pi.single_eq_same]
            rcases zmod2_cases (x k) with hxk | hxk
            · simp [hxk]
            · simp [hxk, show (1 + 1 : ZMod 2) = 0 by decide]
        _ = 2 ^ Fintype.card ι := by simp [Finset.sum_const, ZMod.card]
    have hpow : (2 : ℝ) ^ Fintype.card ι = 2 * 2 ^ (Fintype.card ι - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨k⟩)]
    linarith
  calc ∑ k ∈ K, ∑ x : ι → ZMod 2, (if x k ≠ 0 then (1 : ℝ) else 0)
      = ∑ _k ∈ K, (2 : ℝ) ^ (Fintype.card ι - 1) := Finset.sum_congr rfl fun k _ ↦ hper k
    _ = (K.card : ℝ) * 2 ^ (Fintype.card ι - 1) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- At maximal entropy `p₀ = 1 / 2`, `pOut = 1 / 2` for every noise configuration
`(pI, pC, pT)` whenever `K` is nonempty. -/
theorem pOut_half {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Finset ι} (hK : K.Nonempty)
    (ops : List (NoisyOp ι)) (pI pC pT : ℝ) : pOut K ops (1 / 2) pI pC pT = 1 / 2 := by
  have hKpos : (K.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hK).ne'
  obtain ⟨k₀, _⟩ := hK
  rw [pOut_def, show initDist (ι := ι) (1 / 2 : ℝ) = fun _ ↦ (1 / 2 : ℝ) ^ Fintype.card ι from
    funext initDist_half]
  simp_rw [evalNoisyOps_const]; rw [← Finset.mul_sum, sum_outputErrorWeight_eq]
  have hpow : (2 : ℝ) ^ Fintype.card ι = 2 * 2 ^ (Fintype.card ι - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨k₀⟩)]
  have h2n : (2 : ℝ) ^ (Fintype.card ι - 1) ≠ 0 := by positivity
  rw [one_div, inv_pow, hpow]; field_simp [hKpos, h2n]

/-- At `p₀ = 1` with noiseless gates, the circuit deterministically acts on the all-ones
input state `1`. -/
theorem pOut_one_perfect {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) :
    pOut K ops 1 0 0 0 = (outputErrorWeight K (opsPerm ops 1) : ℝ) / K.card := by
  rw [pOut_zero_eq_sum_comp]; simp_rw [initDist_one]
  rw [Finset.sum_eq_single (1 : ι → ZMod 2)]
  · simp
  · intro x _ hx; simp [hx]
  · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot

/-- Odd-symmetry around `p₀ = 1 / 2`: if `opsPerm ops` commutes with bitwise complementation
`x ↦ x + 1`, then `pOut K ops (1 - p₀) 0 0 0 = 1 - pOut K ops p₀ 0 0 0`. -/
theorem pOut_symm_half {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Finset ι}
    (hK : K.Nonempty) (ops : List (NoisyOp ι))
    (hsymm : ∀ x : ι → ZMod 2, opsPerm ops (x + 1) = opsPerm ops x + 1) (p₀ : ℝ) :
    pOut K ops (1 - p₀) 0 0 0 = 1 - pOut K ops p₀ 0 0 0 := by
  rw [pOut_zero_eq_sum_comp, pOut_zero_eq_sum_comp]
  have hcomp :
      ∑ y : ι → ZMod 2, initDist (1 - p₀) y * (outputErrorWeight K (opsPerm ops y) : ℝ) =
        ∑ y : ι → ZMod 2,
          initDist (1 - p₀) (y + 1) * (outputErrorWeight K (opsPerm ops (y + 1)) : ℝ) :=
    (Equiv.sum_comp (Equiv.addRight (1 : ι → ZMod 2))
      (fun y ↦ initDist (1 - p₀) y * (outputErrorWeight K (opsPerm ops y) : ℝ))).symm
  have hwt : ∀ z : ι → ZMod 2,
      (outputErrorWeight K (z + 1) : ℝ) = (K.card : ℝ) - (outputErrorWeight K z : ℝ) := by
    intro z; rw [outputErrorWeight_def, outputErrorWeight_def]
    have hdisj : Disjoint (K.filter fun i ↦ z i ≠ 0) (K.filter fun i ↦ (z + 1) i ≠ 0) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2
      rcases zmod2_cases (z i) with hzi | hzi
      · exact h1 hzi
      · simp only [Pi.add_apply, Pi.one_apply, hzi] at h2; exact h2 (by decide)
    have hunion : K.filter (fun i ↦ z i ≠ 0) ∪ K.filter (fun i ↦ (z + 1) i ≠ 0) = K := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Pi.add_apply, Pi.one_apply]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hi ↦ by
        rcases zmod2_cases (z i) with hzi | hzi
        · exact Or.inr ⟨hi, by rw [hzi]; decide⟩
        · exact Or.inl ⟨hi, by rw [hzi]; decide⟩⟩
    have hnat : (K.filter fun i ↦ z i ≠ 0).card + (K.filter fun i ↦ (z + 1) i ≠ 0).card =
        K.card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hreal : ((K.filter fun i ↦ z i ≠ 0).card : ℝ) +
        ((K.filter fun i ↦ (z + 1) i ≠ 0).card : ℝ) = (K.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hterm : ∀ y : ι → ZMod 2,
      initDist (1 - p₀) (y + 1) * (outputErrorWeight K (opsPerm ops (y + 1)) : ℝ) =
        initDist p₀ y * (K.card : ℝ) -
          initDist p₀ y * (outputErrorWeight K (opsPerm ops y) : ℝ) := fun y ↦ by
    rw [initDist_one_sub, hsymm, hwt, mul_sub]
  rw [hcomp]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_initDist_eq_one, one_mul]
  have hKpos : (K.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hK).ne'
  field_simp [hKpos]

end Papers.arxiv_2209_05391
