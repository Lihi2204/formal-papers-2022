module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Mandelshtam, "On fractal patterns in
   Ulam words", arXiv:2211.14229, https://arxiv.org/abs/2211.14229v2, DOI:
   https://doi.org/10.1016/j.aam.2025.102954. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14229.TensorStructure
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin

import Mathlib.Tactic

/-!
# Internal and External Hierarchical Structures of `c-Ulam`

Formalization of the internal (`i_{d_1,...,d_s}`) and external (`e_{d_1,...,d_s}`) hierarchical
structures and the hierarchical structure theorem from `arXiv:2211.14229` (`namespace
Papers.arxiv_2211_14229`).

## Main declarations

* **Internal hierarchy**: `InternalHierarchySystem`, `culamInternalSystem`,
  `culamInternalSystem_Ie_def`, `culamInternalSystem_Ie_apply`, `culamInternalSystem_Io_def`,
  `culamInternalSystem_Io_apply`, `ExhibitsInternalHierarchy`, `exhibitsInternalHierarchy_iff`.
* **External hierarchy**: `ExternalHierarchySystem`, `culamExternalCombine`,
  `culamExternalCombine_def`, `culamExternalSystem`, `culamExternalSystem_empty`,
  `culamExternalSystem_full`, `culamExternalSystem_combine`, `ExhibitsExternalHierarchy`,
  `exhibitsExternalHierarchy_iff`.
* **Scale sums**: `internalCutoffSum`, `internalCutoffSum_eq_sum`, `externalPrefixSum`,
  `externalPrefixSum_last_eq_sum`, `externalPrefixSum_last_eq_internalCutoffSum`.
* **Hierarchical structure theorem**: `culam_exhibits_internal_hierarchy`,
  `culam_exhibits_external_hierarchy`, `culam_exhibits_hierarchy`.
* **Counterexample & non-vacuity witnesses**: `not_exhibitsExternalHierarchy_step_at_one_four`,
  `culam_twelve_thirteen_hierarchy_witness`.

## Source correspondence

* `preliminary-information.tex`: `\label{internal}` (lines 30–39),
  `\label{external}` (lines 41–52).
* `introduction.tex`: `\label{hierarchy}` (lines 313–321).
* `main-thm.tex`: `\label{hierarchy}` and its proof
  (lines 327–383).

## Formalization notes

* In `preliminary-information.tex:45`, the
  recurrence `c_j^i(x, z) = c_{j-1}^{I(L_{d_j, i}^e(x'', z''), L_{d_j, i}^o(x'', z''))}(x', z')`
  is stated without separating the base level `j = 1` from the inductive step `j ≥ 2`. At `j = 1`
  with `ds = [2]` (`y = 4`), no `c₀ : Fin 6 → B₀ → Fin 3` can satisfy this step for all `i < 4`
  and `(x, z) ∈ B₂`, since `(i = 0, (0, 0))` forces `c₀ 0 (0, 0) = 2` while `(i = 1, (2, 2))`
  forces `c₀ 0 (0, 0) = 1` (`not_exhibitsExternalHierarchy_step_at_one_four`). The sharp
  formulation in `ExhibitsExternalHierarchy` sets the base level (`j = 0`) to `sys.Le ds[0]` or
  `sys.Lo ds[0]` (matching `main-thm.tex:368-373` and `preliminary-information.tex:52`) and
  applies the recurrence for `j + 1 < ds.length`.
-/

public section

namespace Papers.arxiv_2211_14229

/-! ### Internal hierarchy -/

/-- A system of even and odd replacement maps `I_d^e, I_d^o : T → T → (B_d → T)` defining an
internal hierarchical structure (`\label{internal}`, `preliminary-information.tex:30-39`). -/
@[ext]
structure InternalHierarchySystem (T : Type*) where
  /-- Even-parity scale-`d` replacement map `I_d^e`. -/
  Ie : (d : ℕ) → T → T → (Fin (2 ^ d) × Fin (2 ^ d) → T)
  /-- Odd-parity scale-`d` replacement map `I_d^o`. -/
  Io : (d : ℕ) → T → T → (Fin (2 ^ d) × Fin (2 ^ d) → T)

/-- The `c-Ulam` internal hierarchy system on `T = Fin 3` (`main-thm.tex:339-344`). -/
def culamInternalSystem : InternalHierarchySystem (Fin 3) where
  Ie d a b := cavemanBlockAdd (cavemanBlockSMul a (tileE₁ d)) (cavemanBlockSMul b (tileE₂ d))
  Io d a b := cavemanBlockAdd (cavemanBlockSMul a (tileO₁ d)) (cavemanBlockSMul b (tileO₂ d))

/-- Definitional expansion of `culamInternalSystem.Ie`. -/
theorem culamInternalSystem_Ie_def (d : ℕ) (a b : Fin 3) :
    culamInternalSystem.Ie d a b =
      cavemanBlockAdd (cavemanBlockSMul a (tileE₁ d)) (cavemanBlockSMul b (tileE₂ d)) := by
  rfl

/-- Pointwise evaluation of `culamInternalSystem.Ie`. -/
@[simp] theorem culamInternalSystem_Ie_apply (d : ℕ) (a b : Fin 3)
    (p : Fin (2 ^ d) × Fin (2 ^ d)) :
    culamInternalSystem.Ie d a b p =
      cavemanAdd (cavemanMul a (tileE₁ d p)) (cavemanMul b (tileE₂ d p)) := by
  simp [culamInternalSystem_Ie_def]

/-- Definitional expansion of `culamInternalSystem.Io`. -/
theorem culamInternalSystem_Io_def (d : ℕ) (a b : Fin 3) :
    culamInternalSystem.Io d a b =
      cavemanBlockAdd (cavemanBlockSMul a (tileO₁ d)) (cavemanBlockSMul b (tileO₂ d)) := by
  rfl

/-- Pointwise evaluation of `culamInternalSystem.Io`. -/
@[simp] theorem culamInternalSystem_Io_apply (d : ℕ) (a b : Fin 3)
    (p : Fin (2 ^ d) × Fin (2 ^ d)) :
    culamInternalSystem.Io d a b p =
      cavemanAdd (cavemanMul a (tileO₁ d p)) (cavemanMul b (tileO₂ d p)) := by
  simp [culamInternalSystem_Io_def]

/-- A labeling `L : B_{ds.sum + 1} → T` exhibits `i_{d_1,...,d_s}` internal hierarchical structure
with respect to `sys` (`\label{internal}`, `preliminary-information.tex:30-39`). -/
def ExhibitsInternalHierarchy {T : Type*} (sys : InternalHierarchySystem T) (ds : List ℕ)
    (L : Fin (2 ^ (ds.sum + 1)) × Fin (2 ^ (ds.sum + 1)) → T) : Prop :=
  ∃ ce co : ∀ j : ℕ,
      Fin (2 ^ ((ds.drop j).sum + 1)) × Fin (2 ^ ((ds.drop j).sum + 1)) → T,
    (L = ce 0 ∨ L = co 0) ∧
    ∀ j, ∀ hj : j < ds.length,
      ∀ p : Fin (2 ^ ((ds.drop j).sum + 1)) × Fin (2 ^ ((ds.drop j).sum + 1)),
        let d := ds[j]
        let q : Fin (2 ^ ((ds.drop (j + 1)).sum + 1)) ×
            Fin (2 ^ ((ds.drop (j + 1)).sum + 1)) :=
          (⟨p.1.val / 2 ^ d, Nat.div_lt_of_lt_mul (by
              rw [← pow_add, show d + ((ds.drop (j + 1)).sum + 1) = (ds.drop j).sum + 1 by
                rw [List.drop_eq_getElem_cons hj, List.sum_cons]; omega]
              exact p.1.isLt)⟩,
           ⟨p.2.val / 2 ^ d, Nat.div_lt_of_lt_mul (by
              rw [← pow_add, show d + ((ds.drop (j + 1)).sum + 1) = (ds.drop j).sum + 1 by
                rw [List.drop_eq_getElem_cons hj, List.sum_cons]; omega]
              exact p.2.isLt)⟩)
        let r : Fin (2 ^ d) × Fin (2 ^ d) :=
          (⟨p.1.val % 2 ^ d, Nat.mod_lt p.1.val (Nat.two_pow_pos d)⟩,
           ⟨p.2.val % 2 ^ d, Nat.mod_lt p.2.val (Nat.two_pow_pos d)⟩)
        ce j p = sys.Ie d (ce (j + 1) q) (co (j + 1) q) r ∧
          co j p = sys.Io d (ce (j + 1) q) (co (j + 1) q) r

/-- Logical equivalence characterizing `ExhibitsInternalHierarchy`. -/
theorem exhibitsInternalHierarchy_iff {T : Type*} (sys : InternalHierarchySystem T) (ds : List ℕ)
    (L : Fin (2 ^ (ds.sum + 1)) × Fin (2 ^ (ds.sum + 1)) → T) :
    ExhibitsInternalHierarchy sys ds L ↔
      ∃ ce co : ∀ j : ℕ,
          Fin (2 ^ ((ds.drop j).sum + 1)) × Fin (2 ^ ((ds.drop j).sum + 1)) → T,
        (L = ce 0 ∨ L = co 0) ∧
        ∀ j, ∀ hj : j < ds.length,
          ∀ p : Fin (2 ^ ((ds.drop j).sum + 1)) × Fin (2 ^ ((ds.drop j).sum + 1)),
            let d := ds[j]
            let q : Fin (2 ^ ((ds.drop (j + 1)).sum + 1)) ×
                Fin (2 ^ ((ds.drop (j + 1)).sum + 1)) :=
              (⟨p.1.val / 2 ^ d, Nat.div_lt_of_lt_mul (by
                  rw [← pow_add, show d + ((ds.drop (j + 1)).sum + 1) = (ds.drop j).sum + 1 by
                    rw [List.drop_eq_getElem_cons hj, List.sum_cons]; omega]
                  exact p.1.isLt)⟩,
               ⟨p.2.val / 2 ^ d, Nat.div_lt_of_lt_mul (by
                  rw [← pow_add, show d + ((ds.drop (j + 1)).sum + 1) = (ds.drop j).sum + 1 by
                    rw [List.drop_eq_getElem_cons hj, List.sum_cons]; omega]
                  exact p.2.isLt)⟩)
            let r : Fin (2 ^ d) × Fin (2 ^ d) :=
              (⟨p.1.val % 2 ^ d, Nat.mod_lt p.1.val (Nat.two_pow_pos d)⟩,
               ⟨p.2.val % 2 ^ d, Nat.mod_lt p.2.val (Nat.two_pow_pos d)⟩)
            ce j p = sys.Ie d (ce (j + 1) q) (co (j + 1) q) r ∧
              co j p = sys.Io d (ce (j + 1) q) (co (j + 1) q) r :=
  Iff.rfl

/-! ### External hierarchy -/

/-- A system of empty/full labels, index map `I : T → T → Fin 6`, and four-part dyadic labelings
`L_{d,i}^e, L_{d,i}^o` defining an external hierarchical structure (`\label{external}`,
`preliminary-information.tex:41-52`). -/
@[ext]
structure ExternalHierarchySystem (T : Type*) where
  /-- Empty/trivial label `t ∈ T`. -/
  empty : T
  /-- Full label `f ∈ T`. -/
  full : T
  /-- Quadrant-selection map `I : T → T → Fin 6`. -/
  combine : T → T → Fin 6
  /-- Even-parity scale-`d` quadrant labelings `L_{d,i}^e : B_d → T`. -/
  Le : (d : ℕ) → Fin 4 → Fin (2 ^ d) × Fin (2 ^ d) → T
  /-- Odd-parity scale-`d` quadrant labelings `L_{d,i}^o : B_d → T`. -/
  Lo : (d : ℕ) → Fin 4 → Fin (2 ^ d) × Fin (2 ^ d) → T

/-- The `c-Ulam` quadrant-selection map `I : Fin 3 → Fin 3 → Fin 6` (`main-thm.tex:359-363`). -/
def culamExternalCombine (a b : Fin 3) : Fin 6 :=
  if b = 1 then 2
  else if b = 2 then 0
  else if a = 0 then 4
  else if a = 1 then 3
  else 5

/-- Definitional expansion of `culamExternalCombine`. -/
theorem culamExternalCombine_def (a b : Fin 3) :
    culamExternalCombine a b =
      if b = 1 then 2
      else if b = 2 then 0
      else if a = 0 then 4
      else if a = 1 then 3
      else 5 := by
  rfl

/-- Evaluation `culamExternalCombine 0 0 = 4`. -/
@[simp] theorem culamExternalCombine_zero_zero : culamExternalCombine 0 0 = 4 := by rfl

/-- Evaluation `culamExternalCombine 1 0 = 3`. -/
@[simp] theorem culamExternalCombine_one_zero : culamExternalCombine 1 0 = 3 := by rfl

/-- Evaluation `culamExternalCombine 2 0 = 5`. -/
@[simp] theorem culamExternalCombine_two_zero : culamExternalCombine 2 0 = 5 := by rfl

/-- Evaluation `culamExternalCombine a 1 = 2` for all `a : Fin 3`. -/
@[simp] theorem culamExternalCombine_one (a : Fin 3) : culamExternalCombine a 1 = 2 := by
  fin_cases a <;> rfl

/-- Evaluation `culamExternalCombine a 2 = 0` for all `a : Fin 3`. -/
@[simp] theorem culamExternalCombine_two (a : Fin 3) : culamExternalCombine a 2 = 0 := by
  fin_cases a <;> rfl

/-- The `c-Ulam` external hierarchy system on `T = Fin 3` (`main-thm.tex:359-367`). -/
def culamExternalSystem : ExternalHierarchySystem (Fin 3) where
  empty := 0
  full := 2
  combine := culamExternalCombine
  Le d i :=
    match i with
    | 0 => cavemanBlockSMul 2 (tileE₂ d)
    | 1 => cavemanBlockAdd (tileE₁ d) (tileE₂ d)
    | 2 => cavemanBlockAdd (tileE₁ d) (tileE₂ d)
    | 3 => tileE₁ d
  Lo d i :=
    match i with
    | 0 => cavemanBlockSMul 2 (tileO₂ d)
    | 1 => cavemanBlockAdd (tileO₁ d) (tileO₂ d)
    | 2 => cavemanBlockAdd (tileO₁ d) (tileO₂ d)
    | 3 => tileO₁ d

/-- Empty label of `culamExternalSystem`. -/
@[simp] theorem culamExternalSystem_empty : culamExternalSystem.empty = 0 := by rfl

/-- Full label of `culamExternalSystem`. -/
@[simp] theorem culamExternalSystem_full : culamExternalSystem.full = 2 := by rfl

/-- Combine map of `culamExternalSystem`. -/
@[simp] theorem culamExternalSystem_combine :
    culamExternalSystem.combine = culamExternalCombine := by rfl

/-- Evaluation of `culamExternalSystem.Le d 0`. -/
@[simp] theorem culamExternalSystem_Le_zero (d : ℕ) :
    culamExternalSystem.Le d 0 = cavemanBlockSMul 2 (tileE₂ d) := by rfl

/-- Evaluation of `culamExternalSystem.Le d 1`. -/
@[simp] theorem culamExternalSystem_Le_one (d : ℕ) :
    culamExternalSystem.Le d 1 = cavemanBlockAdd (tileE₁ d) (tileE₂ d) := by rfl

/-- Evaluation of `culamExternalSystem.Le d 2`. -/
@[simp] theorem culamExternalSystem_Le_two (d : ℕ) :
    culamExternalSystem.Le d 2 = cavemanBlockAdd (tileE₁ d) (tileE₂ d) := by rfl

/-- Evaluation of `culamExternalSystem.Le d 3`. -/
@[simp] theorem culamExternalSystem_Le_three (d : ℕ) :
    culamExternalSystem.Le d 3 = tileE₁ d := by rfl

/-- Evaluation of `culamExternalSystem.Lo d 0`. -/
@[simp] theorem culamExternalSystem_Lo_zero (d : ℕ) :
    culamExternalSystem.Lo d 0 = cavemanBlockSMul 2 (tileO₂ d) := by rfl

/-- Evaluation of `culamExternalSystem.Lo d 1`. -/
@[simp] theorem culamExternalSystem_Lo_one (d : ℕ) :
    culamExternalSystem.Lo d 1 = cavemanBlockAdd (tileO₁ d) (tileO₂ d) := by rfl

/-- Evaluation of `culamExternalSystem.Lo d 2`. -/
@[simp] theorem culamExternalSystem_Lo_two (d : ℕ) :
    culamExternalSystem.Lo d 2 = cavemanBlockAdd (tileO₁ d) (tileO₂ d) := by rfl

/-- Evaluation of `culamExternalSystem.Lo d 3`. -/
@[simp] theorem culamExternalSystem_Lo_three (d : ℕ) :
    culamExternalSystem.Lo d 3 = tileO₁ d := by rfl

/-- Identification of the four quadrants of `culam (2 ^ d)` with `culamExternalSystem.Le d`. -/
theorem culamPart_two_pow_eq_Le (d : ℕ) (i : Fin 4) :
    culamPart i (2 ^ d) d = culamExternalSystem.Le d i := by
  obtain ⟨h0, _, h1, h2, h3⟩ := structure_of_power_two_even d
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Identification of the four quadrants of `culam (2 ^ d + 1)` with `culamExternalSystem.Lo d`
for `0 < d`. -/
theorem culamPart_two_pow_succ_eq_Lo {d : ℕ} (hd : 0 < d) (i : Fin 4) :
    culamPart i (2 ^ d + 1) d = culamExternalSystem.Lo d i := by
  obtain ⟨h0, _, h1, h2, h3⟩ := structure_of_power_two_odd hd
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- A labeling `L : B_{ds.sum + 1} → T` exhibits `e_{d_1,...,d_s}` external hierarchical structure
with respect to `sys` (`\label{external}`, `preliminary-information.tex:41-52`, with the base
level `j = 0` separated from the inductive step `j + 1 < ds.length`). -/
def ExhibitsExternalHierarchy {T : Type*} (sys : ExternalHierarchySystem T) (ds : List ℕ)
    (L : Fin (2 ^ (ds.sum + 1)) × Fin (2 ^ (ds.sum + 1)) → T) : Prop :=
  ∃ hds : ds ≠ [],
    ∃ c : (j : ℕ) → Fin 6 →
        Fin (2 ^ (ds.take (j + 1)).sum) × Fin (2 ^ (ds.take (j + 1)).sum) → T,
      (∀ j, j < ds.length →
        ∀ p : Fin (2 ^ (ds.take (j + 1)).sum) × Fin (2 ^ (ds.take (j + 1)).sum),
          c j 4 p = sys.empty ∧
            (c j 3 p = sys.empty → c j 5 p = sys.empty) ∧
            (c j 3 p ≠ sys.empty → c j 5 p = sys.full)) ∧
      (let p0 (p : Fin (2 ^ (ds.take 1).sum) × Fin (2 ^ (ds.take 1).sum)) :
          Fin (2 ^ (ds[0]'(List.length_pos_iff.mpr hds))) ×
            Fin (2 ^ (ds[0]'(List.length_pos_iff.mpr hds))) :=
          (⟨p.1.val, lt_of_lt_of_eq p.1.isLt (congrArg (2 ^ ·) (by
              cases ds with
              | nil => exact absurd rfl hds
              | cons d rs => simp))⟩,
           ⟨p.2.val, lt_of_lt_of_eq p.2.isLt (congrArg (2 ^ ·) (by
              cases ds with
              | nil => exact absurd rfl hds
              | cons d rs => simp))⟩);
        (∀ i : Fin 4, ∀ p, c 0 (i.castAdd 2) p =
            sys.Le (ds[0]'(List.length_pos_iff.mpr hds)) i (p0 p)) ∨
        (∀ i : Fin 4, ∀ p, c 0 (i.castAdd 2) p =
            sys.Lo (ds[0]'(List.length_pos_iff.mpr hds)) i (p0 p))) ∧
      (∀ j, ∀ hj : j + 1 < ds.length, ∀ i : Fin 4,
        ∀ p : Fin (2 ^ (ds.take (j + 2)).sum) × Fin (2 ^ (ds.take (j + 2)).sum),
          let k := (ds.take (j + 1)).sum
          let d := ds[j + 1]
          let q : Fin (2 ^ k) × Fin (2 ^ k) :=
            (⟨p.1.val % 2 ^ k, Nat.mod_lt p.1.val (Nat.two_pow_pos k)⟩,
             ⟨p.2.val % 2 ^ k, Nat.mod_lt p.2.val (Nat.two_pow_pos k)⟩)
          let r : Fin (2 ^ d) × Fin (2 ^ d) :=
            (⟨p.1.val / 2 ^ k, Nat.div_lt_of_lt_mul (by
                rw [← pow_add, show k + d = (ds.take (j + 2)).sum by
                  rw [List.take_succ_eq_append_getElem hj, List.sum_append, List.sum_singleton]]
                exact p.1.isLt)⟩,
             ⟨p.2.val / 2 ^ k, Nat.div_lt_of_lt_mul (by
                rw [← pow_add, show k + d = (ds.take (j + 2)).sum by
                  rw [List.take_succ_eq_append_getElem hj, List.sum_append, List.sum_singleton]]
                exact p.2.isLt)⟩)
          c (j + 1) (i.castAdd 2) p = c j (sys.combine (sys.Le d i r) (sys.Lo d i r)) q) ∧
      (∀ p : Fin (2 ^ (ds.take (ds.length - 1 + 1)).sum) ×
          Fin (2 ^ (ds.take (ds.length - 1 + 1)).sum),
        have hlen : ds.length - 1 + 1 = ds.length :=
          Nat.sub_add_cancel (List.length_pos_iff.mpr hds)
        have hp1 : p.1.val < 2 ^ ds.sum := by
          simpa [hlen, List.take_length] using p.1.isLt
        have hp2 : p.2.val < 2 ^ ds.sum := by
          simpa [hlen, List.take_length] using p.2.isLt
        have : 2 ^ (ds.sum + 1) = 2 ^ ds.sum + 2 ^ ds.sum := by
          rw [pow_succ, mul_two]
        c (ds.length - 1) 0 p = L (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩) ∧
        c (ds.length - 1) 1 p = L (⟨2 ^ ds.sum + p.1.val, by omega⟩, ⟨p.2.val, by omega⟩) ∧
        c (ds.length - 1) 2 p = L (⟨p.1.val, by omega⟩, ⟨2 ^ ds.sum + p.2.val, by omega⟩) ∧
        c (ds.length - 1) 3 p =
          L (⟨2 ^ ds.sum + p.1.val, by omega⟩, ⟨2 ^ ds.sum + p.2.val, by omega⟩))

/-- Logical equivalence characterizing `ExhibitsExternalHierarchy`. -/
theorem exhibitsExternalHierarchy_iff {T : Type*} (sys : ExternalHierarchySystem T) (ds : List ℕ)
    (L : Fin (2 ^ (ds.sum + 1)) × Fin (2 ^ (ds.sum + 1)) → T) :
    ExhibitsExternalHierarchy sys ds L ↔
      ∃ hds : ds ≠ [],
        ∃ c : (j : ℕ) → Fin 6 →
            Fin (2 ^ (ds.take (j + 1)).sum) × Fin (2 ^ (ds.take (j + 1)).sum) → T,
          (∀ j, j < ds.length →
            ∀ p : Fin (2 ^ (ds.take (j + 1)).sum) × Fin (2 ^ (ds.take (j + 1)).sum),
              c j 4 p = sys.empty ∧
                (c j 3 p = sys.empty → c j 5 p = sys.empty) ∧
                (c j 3 p ≠ sys.empty → c j 5 p = sys.full)) ∧
          (let p0 (p : Fin (2 ^ (ds.take 1).sum) × Fin (2 ^ (ds.take 1).sum)) :
              Fin (2 ^ (ds[0]'(List.length_pos_iff.mpr hds))) ×
                Fin (2 ^ (ds[0]'(List.length_pos_iff.mpr hds))) :=
              (⟨p.1.val, lt_of_lt_of_eq p.1.isLt (congrArg (2 ^ ·) (by
                  cases ds with
                  | nil => exact absurd rfl hds
                  | cons d rs => simp))⟩,
               ⟨p.2.val, lt_of_lt_of_eq p.2.isLt (congrArg (2 ^ ·) (by
                  cases ds with
                  | nil => exact absurd rfl hds
                  | cons d rs => simp))⟩);
            (∀ i : Fin 4, ∀ p, c 0 (i.castAdd 2) p =
                sys.Le (ds[0]'(List.length_pos_iff.mpr hds)) i (p0 p)) ∨
            (∀ i : Fin 4, ∀ p, c 0 (i.castAdd 2) p =
                sys.Lo (ds[0]'(List.length_pos_iff.mpr hds)) i (p0 p))) ∧
          (∀ j, ∀ hj : j + 1 < ds.length, ∀ i : Fin 4,
            ∀ p : Fin (2 ^ (ds.take (j + 2)).sum) × Fin (2 ^ (ds.take (j + 2)).sum),
              let k := (ds.take (j + 1)).sum
              let d := ds[j + 1]
              let q : Fin (2 ^ k) × Fin (2 ^ k) :=
                (⟨p.1.val % 2 ^ k, Nat.mod_lt p.1.val (Nat.two_pow_pos k)⟩,
                 ⟨p.2.val % 2 ^ k, Nat.mod_lt p.2.val (Nat.two_pow_pos k)⟩)
              let r : Fin (2 ^ d) × Fin (2 ^ d) :=
                (⟨p.1.val / 2 ^ k, Nat.div_lt_of_lt_mul (by
                    rw [← pow_add, show k + d = (ds.take (j + 2)).sum by
                      rw [List.take_succ_eq_append_getElem hj, List.sum_append, List.sum_singleton]]
                    exact p.1.isLt)⟩,
                 ⟨p.2.val / 2 ^ k, Nat.div_lt_of_lt_mul (by
                    rw [← pow_add, show k + d = (ds.take (j + 2)).sum by
                      rw [List.take_succ_eq_append_getElem hj, List.sum_append, List.sum_singleton]]
                    exact p.2.isLt)⟩)
              c (j + 1) (i.castAdd 2) p = c j (sys.combine (sys.Le d i r) (sys.Lo d i r)) q) ∧
          (∀ p : Fin (2 ^ (ds.take (ds.length - 1 + 1)).sum) ×
              Fin (2 ^ (ds.take (ds.length - 1 + 1)).sum),
            have hlen : ds.length - 1 + 1 = ds.length :=
              Nat.sub_add_cancel (List.length_pos_iff.mpr hds)
            have hp1 : p.1.val < 2 ^ ds.sum := by
              simpa [hlen, List.take_length] using p.1.isLt
            have hp2 : p.2.val < 2 ^ ds.sum := by
              simpa [hlen, List.take_length] using p.2.isLt
            have : 2 ^ (ds.sum + 1) = 2 ^ ds.sum + 2 ^ ds.sum := by
              rw [pow_succ, mul_two]
            c (ds.length - 1) 0 p = L (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩) ∧
            c (ds.length - 1) 1 p = L (⟨2 ^ ds.sum + p.1.val, by omega⟩, ⟨p.2.val, by omega⟩) ∧
            c (ds.length - 1) 2 p = L (⟨p.1.val, by omega⟩, ⟨2 ^ ds.sum + p.2.val, by omega⟩) ∧
            c (ds.length - 1) 3 p =
              L (⟨2 ^ ds.sum + p.1.val, by omega⟩, ⟨2 ^ ds.sum + p.2.val, by omega⟩)) :=
  Iff.rfl

/-! ### Dyadic scale sums -/

/-- Recursive internal cutoff sum `y_j = 2^{d_j} (y_{j+1} + 1)` (`main-thm.tex:346`). -/
def internalCutoffSum : List ℕ → ℕ
  | [] => 0
  | d :: rs => 2 ^ d * (internalCutoffSum rs + 1)

/-- Base case `internalCutoffSum [] = 0`. -/
@[simp] theorem internalCutoffSum_nil : internalCutoffSum [] = 0 := by rfl

/-- Recursive step `internalCutoffSum (d :: rs) = 2 ^ d * (internalCutoffSum rs + 1)`. -/
@[simp] theorem internalCutoffSum_cons (d : ℕ) (rs : List ℕ) :
    internalCutoffSum (d :: rs) = 2 ^ d * (internalCutoffSum rs + 1) := by rfl

/-- `internalCutoffSum ds` equals the paper's dyadic sum `∑_{i=1}^s 2^{d_1 + ... + d_i}`. -/
theorem internalCutoffSum_eq_sum (ds : List ℕ) :
    internalCutoffSum ds = ∑ i : Fin ds.length, 2 ^ (ds.take (i.val + 1)).sum := by
  induction ds with
  | nil => simp
  | cons d rs ih =>
    rw [internalCutoffSum_cons, ih, Nat.mul_add, Nat.mul_one, Finset.mul_sum, Nat.add_comm]
    symm
    rw [List.length_cons, Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp [pow_add]

/-- External prefix sum `y_j = ∑_{i=0}^j 2^{d_0 + ... + d_i}` (`main-thm.tex:369`). -/
def externalPrefixSum (ds : List ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (j + 1), 2 ^ (ds.take (i + 1)).sum

/-- Definitional expansion of `externalPrefixSum`. -/
theorem externalPrefixSum_def (ds : List ℕ) (j : ℕ) :
    externalPrefixSum ds j = ∑ i ∈ Finset.range (j + 1), 2 ^ (ds.take (i + 1)).sum := by rfl

/-- Base value `externalPrefixSum (d :: rs) 0 = 2 ^ d`. -/
@[simp] theorem externalPrefixSum_zero (d : ℕ) (rs : List ℕ) :
    externalPrefixSum (d :: rs) 0 = 2 ^ d := by
  simp [externalPrefixSum_def]

/-- Inductive step of `externalPrefixSum`. -/
theorem externalPrefixSum_succ (ds : List ℕ) (j : ℕ) :
    externalPrefixSum ds (j + 1) = externalPrefixSum ds j + 2 ^ (ds.take (j + 2)).sum := by
  simp [externalPrefixSum_def, Finset.sum_range_succ]

/-- At `j = ds.length - 1` (for `ds ≠ []`), `externalPrefixSum` equals the full dyadic sum. -/
theorem externalPrefixSum_last_eq_sum {ds : List ℕ} (hds : ds ≠ []) :
    externalPrefixSum ds (ds.length - 1) =
      ∑ i : Fin ds.length, 2 ^ (ds.take (i.val + 1)).sum := by
  rw [externalPrefixSum_def, Nat.sub_add_cancel (List.length_pos_iff.mpr hds),
    ← Fin.sum_univ_eq_sum_range]

/-- At `j = ds.length - 1` (for `ds ≠ []`), `externalPrefixSum` equals `internalCutoffSum`. -/
theorem externalPrefixSum_last_eq_internalCutoffSum {ds : List ℕ} (hds : ds ≠ []) :
    externalPrefixSum ds (ds.length - 1) = internalCutoffSum ds := by
  rw [externalPrefixSum_last_eq_sum hds, internalCutoffSum_eq_sum]

/-! ### Proof of Theorem `\label{hierarchy}` -/

private theorem even_internalCutoffSum {ds : List ℕ} (hpos : ∀ d ∈ ds, 0 < d) :
    Even (internalCutoffSum ds) := by
  cases ds with
  | nil => exact ⟨0, rfl⟩
  | cons d rs =>
    rw [internalCutoffSum_cons]
    have hd : 0 < d := hpos d (by simp)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
    rw [pow_succ', mul_assoc]
    exact ⟨2 ^ m * (internalCutoffSum rs + 1), by ring⟩

/-- Internal hierarchical structure half of `\label{hierarchy}` (`main-thm.tex:327-358`):
for any `ds : List ℕ` with all `d ∈ ds` positive and `y = ∑ 2^{d_1 + ... + d_i}` or `1 + ...`,
`culam y` on `B_{ds.sum + 1}` exhibits `i_{d_1,...,d_s}` internal hierarchical structure. -/
theorem culam_exhibits_internal_hierarchy {ds : List ℕ} (hpos : ∀ d ∈ ds, 0 < d) {y : ℕ}
    (hy : y = (∑ i : Fin ds.length, 2 ^ (ds.take (i.val + 1)).sum) ∨
      y = 1 + ∑ i : Fin ds.length, 2 ^ (ds.take (i.val + 1)).sum) :
    ExhibitsInternalHierarchy culamInternalSystem ds
      (fun p : Fin (2 ^ (ds.sum + 1)) × Fin (2 ^ (ds.sum + 1)) ↦ culam y p.1.val p.2.val) := by
  refine ⟨fun j p ↦ culam (internalCutoffSum (ds.drop j)) p.1.val p.2.val,
    fun j p ↦ culam (internalCutoffSum (ds.drop j) + 1) p.1.val p.2.val, ?_, ?_⟩
  · rcases hy with rfl | rfl
    · left; funext p; simp [internalCutoffSum_eq_sum]
    · right; funext p; simp [internalCutoffSum_eq_sum, Nat.add_comm]
  · intro j hj p
    have hd : 0 < ds[j] := hpos ds[j] (List.getElem_mem hj)
    have hdrop : ds.drop j = ds[j] :: ds.drop (j + 1) := List.drop_eq_getElem_cons hj
    have hpos_tail : ∀ d ∈ ds.drop (j + 1), 0 < d := fun d hmem ↦
      hpos d (List.mem_of_mem_drop hmem)
    have hev : Even (internalCutoffSum (ds.drop (j + 1))) := even_internalCutoffSum hpos_tail
    have hodd : Odd (internalCutoffSum (ds.drop (j + 1)) + 1) := hev.add_one
    have hcut : internalCutoffSum (ds.drop j) =
        2 ^ ds[j] * (internalCutoffSum (ds.drop (j + 1)) + 1) := by
      rw [hdrop, internalCutoffSum_cons]
    constructor
    · dsimp only
      rw [hcut, adding_to_right_even hd hodd p.1.val p.2.val, Nat.add_sub_cancel,
        culamInternalSystem_Ie_apply]
    · dsimp only
      rw [hcut, adding_to_right_odd hd hodd p.1.val p.2.val, Nat.add_sub_cancel,
        culamInternalSystem_Io_apply]

private def culamSixParts (y k : ℕ) (i : Fin 6) (p : Fin (2 ^ k) × Fin (2 ^ k)) : Fin 3 :=
  match i with
  | 0 => culamPart 0 y k p
  | 1 => culamPart 1 y k p
  | 2 => culamPart 2 y k p
  | 3 => culamPart 3 y k p
  | 4 => 0
  | 5 => if culamPart 3 y k p = 0 then 0 else 2

private theorem culamSixParts_castAdd (y k : ℕ) (i : Fin 4) (p : Fin (2 ^ k) × Fin (2 ^ k)) :
    culamSixParts y k (i.castAdd 2) p = culamPart i y k p := by
  fin_cases i <;> rfl

private theorem fin3_external_combine_aux :
    ∀ a b u v : Fin 3, cavemanMul 2 u ≤ v →
      (match culamExternalCombine a b with
        | 0 => cavemanMul 2 v
        | 1 => v
        | 2 => v
        | 3 => u
        | 4 => 0
        | 5 => if u = 0 then 0 else 2) =
      cavemanAdd (cavemanMul a u) (cavemanMul b v) := by
  decide

private theorem culamSixParts_combine {y k : ℕ} (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1))
    (a b : Fin 3) (p : Fin (2 ^ k) × Fin (2 ^ k)) :
    culamSixParts y k (culamExternalCombine a b) p =
      cavemanAdd (cavemanMul a (culamPart 3 y k p)) (cavemanMul b (culamPart 2 y k p)) := by
  obtain ⟨h12, h32, h02⟩ := four_parts_containment hlo hhi
  have h0p : culamPart 0 y k p = cavemanMul 2 (culamPart 2 y k p) := by
    simpa [cavemanBlockSMul_apply] using congrFun h02 p
  have h1p : culamPart 1 y k p = culamPart 2 y k p := congrFun h12 p
  have h32p : cavemanMul 2 (culamPart 3 y k p) ≤ culamPart 2 y k p := by
    simpa [cavemanBlockSMul_apply] using h32 p
  have haux := fin3_external_combine_aux a b (culamPart 3 y k p) (culamPart 2 y k p) h32p
  rw [← haux]
  generalize culamExternalCombine a b = idx
  fin_cases idx
  · exact h0p
  · exact h1p
  · rfl
  · rfl
  · rfl
  · rfl

private theorem culamPart_adding_to_left {k d ℓ y : ℕ} (hd : 0 < d) (hℓ : k + d = ℓ)
    (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1)) (i : Fin 4)
    (p : Fin (2 ^ ℓ) × Fin (2 ^ ℓ)) :
    let q : Fin (2 ^ k) × Fin (2 ^ k) :=
      (⟨p.1.val % 2 ^ k, Nat.mod_lt p.1.val (Nat.two_pow_pos k)⟩,
       ⟨p.2.val % 2 ^ k, Nat.mod_lt p.2.val (Nat.two_pow_pos k)⟩)
    let r : Fin (2 ^ d) × Fin (2 ^ d) :=
      (⟨p.1.val / 2 ^ k, Nat.div_lt_of_lt_mul (by rw [← pow_add, hℓ]; exact p.1.isLt)⟩,
       ⟨p.2.val / 2 ^ k, Nat.div_lt_of_lt_mul (by rw [← pow_add, hℓ]; exact p.2.isLt)⟩)
    culamPart i (2 ^ ℓ + y) ℓ p =
      culamSixParts y k
        (culamExternalCombine (culamExternalSystem.Le d i r) (culamExternalSystem.Lo d i r)) q := by
  intro q r
  have hkℓ : k ≤ ℓ := by omega
  have hsub : ℓ - k = d := by omega
  have hpow_ℓ : 2 ^ ℓ = 2 ^ k * 2 ^ d := by rw [← hℓ, pow_add]
  have hpow_succ : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [pow_succ, mul_two]
  have hp1_lt : p.1.val < 2 ^ ℓ := p.1.isLt
  have hp2_lt : p.2.val < 2 ^ ℓ := p.2.isLt
  have hdiv_add : ∀ a : ℕ, (2 ^ ℓ + a) / 2 ^ k = 2 ^ d + a / 2 ^ k := fun a ↦ by
    rw [hpow_ℓ, Nat.mul_add_div (Nat.two_pow_pos k)]
  have hmod_add : ∀ a : ℕ, (2 ^ ℓ + a) % 2 ^ k = a % 2 ^ k := fun a ↦ by
    rw [hpow_ℓ, Nat.mul_add_mod]
  rw [culamSixParts_combine hlo hhi, ← culamPart_two_pow_eq_Le d i,
    ← culamPart_two_pow_succ_eq_Lo hd i]
  fin_cases i
  · change culamPart 0 (2 ^ ℓ + y) ℓ p =
      cavemanAdd (cavemanMul (culamPart 0 (2 ^ d) d r) (culamPart 3 y k q))
        (cavemanMul (culamPart 0 (2 ^ d + 1) d r) (culamPart 2 y k q))
    have h := adding_to_left hkℓ hlo hhi (x := p.1.val) (z := p.2.val) (by omega) (by omega)
    simpa [hsub, q, r] using h
  · change culamPart 1 (2 ^ ℓ + y) ℓ p =
      cavemanAdd (cavemanMul (culamPart 1 (2 ^ d) d r) (culamPart 3 y k q))
        (cavemanMul (culamPart 1 (2 ^ d + 1) d r) (culamPart 2 y k q))
    have h := adding_to_left hkℓ hlo hhi (x := 2 ^ ℓ + p.1.val) (z := p.2.val)
      (by omega) (by omega)
    simpa [hsub, q, r, hdiv_add, hmod_add] using h
  · change culamPart 2 (2 ^ ℓ + y) ℓ p =
      cavemanAdd (cavemanMul (culamPart 2 (2 ^ d) d r) (culamPart 3 y k q))
        (cavemanMul (culamPart 2 (2 ^ d + 1) d r) (culamPart 2 y k q))
    have h := adding_to_left hkℓ hlo hhi (x := p.1.val) (z := 2 ^ ℓ + p.2.val)
      (by omega) (by omega)
    simpa [hsub, q, r, hdiv_add, hmod_add] using h
  · change culamPart 3 (2 ^ ℓ + y) ℓ p =
      cavemanAdd (cavemanMul (culamPart 3 (2 ^ d) d r) (culamPart 3 y k q))
        (cavemanMul (culamPart 3 (2 ^ d + 1) d r) (culamPart 2 y k q))
    have h := adding_to_left hkℓ hlo hhi (x := 2 ^ ℓ + p.1.val) (z := 2 ^ ℓ + p.2.val)
      (by omega) (by omega)
    simpa [hsub, q, r, hdiv_add, hmod_add] using h

private theorem externalPrefixSum_bounds {ds : List ℕ} (hpos : ∀ d ∈ ds, 0 < d) :
    ∀ j, j < ds.length →
      2 ^ (ds.take (j + 1)).sum ≤ externalPrefixSum ds j ∧
        externalPrefixSum ds j + 1 < 2 ^ ((ds.take (j + 1)).sum + 1) := by
  intro j
  induction j with
  | zero =>
    intro h0
    cases ds with
    | nil => simp at h0
    | cons d rs =>
      have hd : 0 < d := hpos d (by simp)
      have h2d : 2 ≤ 2 ^ d := Nat.one_lt_pow hd.ne' (by decide)
      simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, Nat.add_zero,
        externalPrefixSum_zero]
      rw [pow_succ, mul_two]
      omega
  | succ j ih =>
    intro hj1
    have hj : j < ds.length := by omega
    obtain ⟨_, hhi⟩ := ih hj
    have hd : 0 < ds[j + 1] := hpos ds[j + 1] (List.getElem_mem hj1)
    have hsum : (ds.take (j + 2)).sum = (ds.take (j + 1)).sum + ds[j + 1] := by
      rw [List.take_succ_eq_append_getElem hj1, List.sum_append, List.sum_singleton]
    have hpow_le : 2 ^ ((ds.take (j + 1)).sum + 1) ≤ 2 ^ (ds.take (j + 2)).sum :=
      Nat.pow_le_pow_right (by decide) (by omega)
    change 2 ^ (ds.take (j + 2)).sum ≤ externalPrefixSum ds (j + 1) ∧
      externalPrefixSum ds (j + 1) + 1 < 2 ^ ((ds.take (j + 2)).sum + 1)
    rw [externalPrefixSum_succ, pow_succ, mul_two]
    omega

/-- External hierarchical structure half of `\label{hierarchy}` (`main-thm.tex:327-383`):
for any nonempty `ds : List ℕ` with all `d ∈ ds` positive and `y = ∑ 2^{d_1 + ... + d_i}` or
`1 + ...`, `culam y` on `B_{ds.sum + 1}` exhibits `e_{d_1,...,d_s}` external hierarchical
structure. -/
theorem culam_exhibits_external_hierarchy {ds : List ℕ} (hds : ds ≠ []) (hpos : ∀ d ∈ ds, 0 < d)
    {y : ℕ}
    (hy : y = (∑ i : Fin ds.length, 2 ^ (ds.take (i.val + 1)).sum) ∨
      y = 1 + ∑ i : Fin ds.length, 2 ^ (ds.take (i.val + 1)).sum) :
    ExhibitsExternalHierarchy culamExternalSystem ds
      (fun p : Fin (2 ^ (ds.sum + 1)) × Fin (2 ^ (ds.sum + 1)) ↦ culam y p.1.val p.2.val) := by
  have hmain : ∀ bit : ℕ, bit ≤ 1 →
      ExhibitsExternalHierarchy culamExternalSystem ds
        (fun p : Fin (2 ^ (ds.sum + 1)) × Fin (2 ^ (ds.sum + 1)) ↦
          culam (externalPrefixSum ds (ds.length - 1) + bit) p.1.val p.2.val) := by
    intro bit hbit
    refine ⟨hds, fun j i p ↦ culamSixParts (externalPrefixSum ds j + bit)
      (ds.take (j + 1)).sum i p, ?_, ?_, ?_, ?_⟩
    · intro j _ p
      refine ⟨rfl, ?_, ?_⟩
      · intro h
        change culamPart 3 (externalPrefixSum ds j + bit) (ds.take (j + 1)).sum p = 0 at h
        change (if culamPart 3 (externalPrefixSum ds j + bit) (ds.take (j + 1)).sum p = 0
          then 0 else 2) = 0
        exact ite_eq_left_iff.mpr fun hne ↦ absurd h hne
      · intro h
        change culamPart 3 (externalPrefixSum ds j + bit) (ds.take (j + 1)).sum p ≠ 0 at h
        change (if culamPart 3 (externalPrefixSum ds j + bit) (ds.take (j + 1)).sum p = 0
          then 0 else 2) = 2
        exact ite_eq_right_iff.mpr fun heq ↦ absurd heq h
    · have h0_lt : 0 < ds.length := List.length_pos_iff.mpr hds
      have htake1 : (ds.take 1).sum = ds[0] := by
        cases ds with
        | nil => exact absurd rfl hds
        | cons d rs => simp
      have hpref0 : externalPrefixSum ds 0 = 2 ^ ds[0] := by
        cases ds with
        | nil => exact absurd rfl hds
        | cons d rs => simp
      rcases show bit = 0 ∨ bit = 1 by omega with rfl | rfl
      · left
        intro i p
        dsimp only
        rw [culamSixParts_castAdd, ← culamPart_two_pow_eq_Le (ds[0]'h0_lt) i, hpref0, Nat.add_zero]
        fin_cases i <;> simp [htake1]
      · right
        intro i p
        dsimp only
        have hd0 : 0 < ds[0] := hpos ds[0] (List.getElem_mem h0_lt)
        rw [culamSixParts_castAdd, ← culamPart_two_pow_succ_eq_Lo hd0 i, hpref0]
        fin_cases i <;> simp [htake1]
    · intro j hj i p
      dsimp only
      have hj_lt : j < ds.length := by omega
      obtain ⟨hlo, hhi⟩ := externalPrefixSum_bounds hpos j hj_lt
      have hd : 0 < ds[j + 1] := hpos ds[j + 1] (List.getElem_mem hj)
      have hsum : (ds.take (j + 1)).sum + ds[j + 1] = (ds.take (j + 2)).sum := by
        rw [List.take_succ_eq_append_getElem hj, List.sum_append, List.sum_singleton]
      have hy_step : externalPrefixSum ds (j + 1) + bit =
          2 ^ (ds.take (j + 2)).sum + (externalPrefixSum ds j + bit) := by
        rw [externalPrefixSum_succ]; omega
      rw [culamSixParts_castAdd, hy_step]
      exact culamPart_adding_to_left hd hsum (by omega) (by omega) i p
    · intro p
      have hlen : ds.length - 1 + 1 = ds.length :=
        Nat.sub_add_cancel (List.length_pos_iff.mpr hds)
      have hsum : (ds.take (ds.length - 1 + 1)).sum = ds.sum := by
        rw [hlen, List.take_length]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [culamSixParts, hsum]
  rcases hy with rfl | rfl
  · have h := hmain 0 (by omega)
    simpa [externalPrefixSum_last_eq_sum hds] using h
  · have h := hmain 1 (by omega)
    simpa [externalPrefixSum_last_eq_sum hds, Nat.add_comm] using h

/-- Theorem `\label{hierarchy}` (`introduction.tex:313-321`, `main-thm.tex:327-383`):
for any nonempty list `ds` of positive integers and `y = ∑ 2^{d_1 + ... + d_i}` or `1 + ...`,
`culam y` exhibits both internal (`i_{d_1,...,d_s}`) and external (`e_{d_1,...,d_s}`) hierarchical
structure. -/
theorem culam_exhibits_hierarchy {ds : List ℕ} (hds : ds ≠ []) (hpos : ∀ d ∈ ds, 0 < d) {y : ℕ}
    (hy : y = (∑ i : Fin ds.length, 2 ^ (ds.take (i.val + 1)).sum) ∨
      y = 1 + ∑ i : Fin ds.length, 2 ^ (ds.take (i.val + 1)).sum) :
    ExhibitsInternalHierarchy culamInternalSystem ds
        (fun p : Fin (2 ^ (ds.sum + 1)) × Fin (2 ^ (ds.sum + 1)) ↦ culam y p.1.val p.2.val) ∧
      ExhibitsExternalHierarchy culamExternalSystem ds
        (fun p : Fin (2 ^ (ds.sum + 1)) × Fin (2 ^ (ds.sum + 1)) ↦ culam y p.1.val p.2.val) :=
  ⟨culam_exhibits_internal_hierarchy hpos hy, culam_exhibits_external_hierarchy hds hpos hy⟩

/-! ### Counterexample and non-vacuity witnesses -/

/-- Counterexample witness for `preliminary-information.tex:45`:
at `ds = [2]` (`y = 4`), applying the external recurrence at `j = 1` from a `B₀` level `c₀` is
inconsistent, because `(i = 0, p = (0, 0))` forces `c₀ 0 (0, 0) = 2` while `(i = 1, p = (2, 2))`
forces `c₀ 0 (0, 0) = 1`. -/
theorem not_exhibitsExternalHierarchy_step_at_one_four :
    ¬ ∃ (c₀ : Fin 6 → Fin (2 ^ 0) × Fin (2 ^ 0) → Fin 3)
        (c₁ : Fin 4 → Fin (2 ^ 2) × Fin (2 ^ 2) → Fin 3),
        (∀ q : Fin (2 ^ 0) × Fin (2 ^ 0),
          c₀ 4 q = culamExternalSystem.empty ∧
            c₀ 5 q = if c₀ 3 q = culamExternalSystem.empty then
              culamExternalSystem.empty else culamExternalSystem.full) ∧
        (∀ i : Fin 4, ∀ p : Fin (2 ^ 2) × Fin (2 ^ 2),
          c₁ i p =
            c₀ (culamExternalCombine (culamExternalSystem.Le 2 i p)
              (culamExternalSystem.Lo 2 i p)) (0, 0)) ∧
        (∀ p : Fin (2 ^ 2) × Fin (2 ^ 2),
          c₁ 0 p = culam 4 p.1.val p.2.val ∧
          c₁ 1 p = culam 4 (2 ^ 2 + p.1.val) p.2.val ∧
          c₁ 2 p = culam 4 p.1.val (2 ^ 2 + p.2.val) ∧
          c₁ 3 p = culam 4 (2 ^ 2 + p.1.val) (2 ^ 2 + p.2.val)) := by
  rintro ⟨c₀, c₁, _, hstep, hquad⟩
  let p00 : Fin (2 ^ 2) × Fin (2 ^ 2) := (⟨0, by decide⟩, ⟨0, by decide⟩)
  let p22 : Fin (2 ^ 2) × Fin (2 ^ 2) := (⟨2, by decide⟩, ⟨2, by decide⟩)
  have hle0 : culamExternalSystem.Le 2 0 p00 = 2 := by
    simp [culamExternalSystem_Le_zero]
  have hlo0 : culamExternalSystem.Lo 2 0 p00 = 2 := by
    rw [culamExternalSystem_Lo_zero, cavemanBlockSMul_apply, tileO₂_apply]
    decide
  have hc1_0 : c₁ 0 p00 = 2 := by
    have hq := (hquad p00).1
    have hp : culam 4 p00.1.val p00.2.val = culamExternalSystem.Le 2 0 p00 := by
      simpa [culamPart_zero] using congrFun (culamPart_two_pow_eq_Le 2 0) p00
    rw [hq, hp, hle0]
  have hval2 : c₀ 0 (0, 0) = 2 := by
    have hs := hstep 0 p00
    rw [hle0, hlo0, culamExternalCombine_two, hc1_0] at hs
    exact hs.symm
  have hte1 : tileE₁ 2 p22 = 0 := tileE₁_eq_zero_of_le (by decide)
  have hle1 : culamExternalSystem.Le 2 1 p22 = 1 := by
    simp [culamExternalSystem_Le_one, hte1]
  have hlo1 : culamExternalSystem.Lo 2 1 p22 = 2 := by
    simp [culamExternalSystem_Lo_one, p22]
  have hc1_1 : c₁ 1 p22 = 1 := by
    have hq := (hquad p22).2.1
    have hp : culam 4 (2 ^ 2 + p22.1.val) p22.2.val = culamExternalSystem.Le 2 1 p22 := by
      simpa [culamPart_one] using congrFun (culamPart_two_pow_eq_Le 2 1) p22
    rw [hq, hp, hle1]
  have hval1 : c₀ 0 (0, 0) = 1 := by
    have hs := hstep 1 p22
    rw [hle1, hlo1, culamExternalCombine_two, hc1_1] at hs
    exact hs.symm
  rw [hval2] at hval1
  exact absurd hval1 (by decide)

/-- Non-vacuity witness for `ds = [2, 1]` (`y = 2 ^ 2 + 2 ^ 3 = 12` and `y = 13`): both
`culam 12` and `culam 13` exhibit `i_{2,1}` and `e_{2,1}` hierarchical structures. -/
theorem culam_twelve_thirteen_hierarchy_witness :
    (ExhibitsInternalHierarchy culamInternalSystem [2, 1]
        (fun p : Fin (2 ^ (([2, 1] : List ℕ).sum + 1)) ×
            Fin (2 ^ (([2, 1] : List ℕ).sum + 1)) ↦ culam 12 p.1.val p.2.val) ∧
      ExhibitsExternalHierarchy culamExternalSystem [2, 1]
        (fun p : Fin (2 ^ (([2, 1] : List ℕ).sum + 1)) ×
            Fin (2 ^ (([2, 1] : List ℕ).sum + 1)) ↦ culam 12 p.1.val p.2.val)) ∧
    (ExhibitsInternalHierarchy culamInternalSystem [2, 1]
        (fun p : Fin (2 ^ (([2, 1] : List ℕ).sum + 1)) ×
            Fin (2 ^ (([2, 1] : List ℕ).sum + 1)) ↦ culam 13 p.1.val p.2.val) ∧
      ExhibitsExternalHierarchy culamExternalSystem [2, 1]
        (fun p : Fin (2 ^ (([2, 1] : List ℕ).sum + 1)) ×
            Fin (2 ^ (([2, 1] : List ℕ).sum + 1)) ↦ culam 13 p.1.val p.2.val)) := by
  have hds : ([2, 1] : List ℕ) ≠ [] := by decide
  have hpos : ∀ d ∈ ([2, 1] : List ℕ), 0 < d := by decide
  have hsum : (∑ i : Fin ([2, 1] : List ℕ).length,
      2 ^ (([2, 1] : List ℕ).take (i.val + 1)).sum) = 12 := by
    rw [← internalCutoffSum_eq_sum]
    decide
  exact ⟨culam_exhibits_hierarchy hds hpos (Or.inl hsum.symm),
    culam_exhibits_hierarchy hds hpos (Or.inr (by omega))⟩

end Papers.arxiv_2211_14229
