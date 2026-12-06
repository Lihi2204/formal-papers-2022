module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomasz Witczak, "Some remarks on
anti-topological spaces", arXiv:2202.10013 (v2), https://arxiv.org/abs/2202.10013v2.
Original paper copyright (c) 2022 Tomasz Witczak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Logic.Modal.Correspondence
public import Papers.arxiv_2202_10013.Defs

/-!
# Anti-Topological Possible-World Modal Semantics

This module formalizes the anti-topological possible-world modal semantics and modal-formula
analysis in Section 7 (*Conclusion and future work*, lines 542–547) of Tomasz Witczak, *Some
remarks on anti-topological spaces* (`arXiv:2202.10013v2`).

Given a world carrier `W` equipped with a set family `𝒯 : Set (Set W)` (in particular an
anti-topology `[Papers.arxiv_2202_10013.IsAntiTopology 𝒯]`) and a propositional valuation
`V : K → Set W`, classical propositional connectives on `ModalFormula K` receive their standard
Boolean truth sets while necessity `□φ` is interpreted globally by membership of the truth set of
`φ` in `𝒯`: `w ⊩ □φ ↔ V(φ) ∈ 𝒯`, where `V(φ) = {z ∈ W | z ⊩ φ}`. Classical dual possibility `◇φ`
is interpreted equivalently as `V(¬φ) ∉ 𝒯`, i.e., `V(φ) ∉ antiCloseds 𝒯`.

Because neither `∅` nor `Set.univ` belongs to an anti-topology `𝒯`, both `¬□⊤` and `¬□⊥` are valid
on every anti-topological space, and the rule of necessitation fails: any model-valid formula `φ`
has truth set `Set.univ ∉ 𝒯` and therefore satisfies `¬□φ` at every world.

We then analyze the formula `γ := □φ ∧ □ψ → ¬□(φ ∨ ψ)` (`Papers.arxiv_2202_10013.antiModalGamma`).
We exhibit a valuation counterexample on `Papers.arxiv_2202_10013.finFourChainSets` refuting `γ` for
distinct propositional variables `p₀, p₁`, characterize model validity of `γ` by semantic
distinctness when `V(φ) ∈ 𝒯`, prove the unconditional anti-topological validity of the
inequivalence-guarded union and intersection formulas `¬(φ ↔ ψ) ∧ □φ ∧ □ψ → ¬□(φ ∨ ψ)`
(`Papers.arxiv_2202_10013.antiModalGuardedGamma`) and `¬(φ ↔ ψ) ∧ □φ ∧ □ψ → ¬□(φ ∧ ψ)`
(`Papers.arxiv_2202_10013.antiModalGuardedInterGamma`), and establish that validity of `¬□⊥`,
`¬□⊤`, and `Papers.arxiv_2202_10013.antiModalGuardedGamma` on a nonempty world carrier
characterizes `Papers.arxiv_2202_10013.IsAntiTopology 𝒯`.

## Main declarations

* `Papers.arxiv_2202_10013.antiModalTruthSet`: recursive Boolean and anti-topological truth-set
  evaluation `ModalFormula K → Set W` with respect to `𝒯 : Set (Set W)` and `V : K → Set W`.
* `Papers.arxiv_2202_10013.SatisfiesAntiModal`, `Papers.arxiv_2202_10013.ValidInAntiModalModel`,
  `Papers.arxiv_2202_10013.ValidOnAntiTopology`: world satisfaction, model validity, and frame
  validity over `(W, 𝒯)`.
* `Papers.arxiv_2202_10013.satisfiesAntiModal_box`,
  `Papers.arxiv_2202_10013.antiModalTruthSet_eq_setOf_satisfiesAntiModal`,
  `Papers.arxiv_2202_10013.satisfiesAntiModal_dia_iff_neg_box_neg`,
  `Papers.arxiv_2202_10013.satisfiesAntiModal_dia_iff_notMem_antiCloseds`: exact anti-topological
  necessity clause, truth-set comprehension identity, and classical diamond duality via
  `Papers.arxiv_2202_10013.antiCloseds`.
* `Papers.arxiv_2202_10013.not_satisfiesAntiModal_box_top`,
  `Papers.arxiv_2202_10013.validOnAntiTopology_neg_box_top`,
  `Papers.arxiv_2202_10013.not_satisfiesAntiModal_box_bot`,
  `Papers.arxiv_2202_10013.validOnAntiTopology_neg_box_bot`,
  `Papers.arxiv_2202_10013.not_satisfiesAntiModal_box_of_validInAntiModalModel`,
  `Papers.arxiv_2202_10013.satisfiesAntiModal_box_iff_of_worlds`: anti-topological exclusion of
  `□⊤` and `□⊥`, anti-necessitation of valid formulas, and world-independence of `□φ`.
* `Papers.arxiv_2202_10013.antiModalGamma`, `Papers.arxiv_2202_10013.antiModalInterGamma`: the
  binary union formula `□φ ∧ □ψ → ¬□(φ ∨ ψ)` and its binary intersection companion
  `□φ ∧ □ψ → ¬□(φ ∧ ψ)`.
* `Papers.arxiv_2202_10013.exists_valuation_not_satisfiesAntiModal_antiModalGamma_finFourChainSets`,
  `Papers.arxiv_2202_10013.not_validOnAntiTopology_antiModalGamma_finFourChainSets`,
  `Papers.arxiv_2202_10013.validOnAntiTopology_antiModalGamma_var_iff_eq_empty`: refutation of
  `antiModalGamma` for distinct propositional variables on `finFourChainSets`
  (and on every nonempty anti-topology).
* `Papers.arxiv_2202_10013.validInAntiModalModel_antiModalGamma_of_truthSet_ne`,
  `Papers.arxiv_2202_10013.validInAntiModalModel_antiModalGamma_iff`: model validity of
  `antiModalGamma` under semantic distinctness `V(φ) ≠ V(ψ)` and exact model-validity
  characterization.
* `Papers.arxiv_2202_10013.modalIff`, `Papers.arxiv_2202_10013.antiModalGuardedGamma`,
  `Papers.arxiv_2202_10013.antiModalGuardedInterGamma`,
  `Papers.arxiv_2202_10013.validOnAntiTopology_guarded_antiModalGamma`,
  `Papers.arxiv_2202_10013.validOnAntiTopology_guarded_antiModalInterGamma`: classical biconditional
  `φ ↔ ψ` and unconditional validity of the inequivalence-guarded union and intersection formulas
  on every anti-topological space.
* `Papers.arxiv_2202_10013.isAntiTopology_iff_validOnAntiTopology`: modal correspondence
  characterizing `Papers.arxiv_2202_10013.IsAntiTopology 𝒯` on a nonempty world carrier via
  validity of `¬□⊥`, `¬□⊤`, and `antiModalGuardedGamma (.var 0) (.var 1)`.

## Source correspondence

* Section 7 (lines 542–545): `Papers.arxiv_2202_10013.antiModalTruthSet`,
  `Papers.arxiv_2202_10013.SatisfiesAntiModal`,
  `Papers.arxiv_2202_10013.ValidInAntiModalModel`,
  `Papers.arxiv_2202_10013.ValidOnAntiTopology`,
  `Papers.arxiv_2202_10013.satisfiesAntiModal_box`,
  `Papers.arxiv_2202_10013.antiModalTruthSet_eq_setOf_satisfiesAntiModal`,
  `Papers.arxiv_2202_10013.satisfiesAntiModal_dia_iff_neg_box_neg`,
  `Papers.arxiv_2202_10013.satisfiesAntiModal_dia_iff_notMem_antiCloseds`,
  `Papers.arxiv_2202_10013.validOnAntiTopology_or_neg`,
  `Papers.arxiv_2202_10013.not_satisfiesAntiModal_box_top`,
  `Papers.arxiv_2202_10013.not_satisfiesAntiModal_box_bot`, and
  `Papers.arxiv_2202_10013.satisfiesAntiModal_box_iff_of_worlds`.
* Section 7 (lines 546–547): `Papers.arxiv_2202_10013.antiModalGamma`,
  `Papers.arxiv_2202_10013.not_validOnAntiTopology_antiModalGamma_finFourChainSets`,
  `Papers.arxiv_2202_10013.validInAntiModalModel_antiModalGamma_of_truthSet_ne`,
  `Papers.arxiv_2202_10013.validInAntiModalModel_antiModalGamma_iff`,
  `Papers.arxiv_2202_10013.antiModalGuardedGamma`,
  `Papers.arxiv_2202_10013.validOnAntiTopology_guarded_antiModalGamma`,
  `Papers.arxiv_2202_10013.validOnAntiTopology_guarded_antiModalInterGamma`, and
  `Papers.arxiv_2202_10013.isAntiTopology_iff_validOnAntiTopology`.
-/

public section

namespace Papers.arxiv_2202_10013

universe u w

/-! ### Anti-topological possible-world truth sets, satisfaction, and validity -/

section Semantics

variable {K : Type u} {W : Type w}

/-- Truth set `{z : W | z ⊩ φ}` of a classical modal formula `φ : ModalFormula K` with respect to a
family `𝒯 : Set (Set W)` of distinguished subsets and an atomic valuation `V : K → Set W`.
Boolean connectives act by standard set operations, necessity `□φ` holds globally iff the truth set
of `φ` belongs to `𝒯`, and possibility `◇φ` is the classical dual `¬□¬φ`. -/
@[expose, nolint defsWithUnderscore]
def antiModalTruthSet (𝒯 : Set (Set W)) (V : K → Set W) : ModalFormula K → Set W
  | .var k => V k
  | .top => Set.univ
  | .bot => ∅
  | .and φ ψ => antiModalTruthSet 𝒯 V φ ∩ antiModalTruthSet 𝒯 V ψ
  | .or φ ψ => antiModalTruthSet 𝒯 V φ ∪ antiModalTruthSet 𝒯 V ψ
  | .neg φ => (antiModalTruthSet 𝒯 V φ)ᶜ
  | .box φ => Set.ofPred fun _ : W ↦ antiModalTruthSet 𝒯 V φ ∈ 𝒯
  | .dia φ => Set.ofPred fun _ : W ↦ (antiModalTruthSet 𝒯 V φ)ᶜ ∉ 𝒯

/-- Structural recursion equation for `antiModalTruthSet`. -/
theorem antiModalTruthSet_def (𝒯 : Set (Set W)) (V : K → Set W) (φ : ModalFormula K) :
    antiModalTruthSet 𝒯 V φ = match φ with
      | .var k => V k
      | .top => Set.univ
      | .bot => ∅
      | .and ψ χ => antiModalTruthSet 𝒯 V ψ ∩ antiModalTruthSet 𝒯 V χ
      | .or ψ χ => antiModalTruthSet 𝒯 V ψ ∪ antiModalTruthSet 𝒯 V χ
      | .neg ψ => (antiModalTruthSet 𝒯 V ψ)ᶜ
      | .box ψ => Set.ofPred fun _ : W ↦ antiModalTruthSet 𝒯 V ψ ∈ 𝒯
      | .dia ψ => Set.ofPred fun _ : W ↦ (antiModalTruthSet 𝒯 V ψ)ᶜ ∉ 𝒯 := by
  cases φ <;> rfl

@[simp, grind =]
theorem antiModalTruthSet_var (𝒯 : Set (Set W)) (V : K → Set W) (k : K) :
    antiModalTruthSet 𝒯 V (.var k) = V k :=
  rfl

@[simp, grind =]
theorem antiModalTruthSet_top (𝒯 : Set (Set W)) (V : K → Set W) :
    antiModalTruthSet 𝒯 V (.top : ModalFormula K) = Set.univ :=
  rfl

@[simp, grind =]
theorem antiModalTruthSet_bot (𝒯 : Set (Set W)) (V : K → Set W) :
    antiModalTruthSet 𝒯 V (.bot : ModalFormula K) = ∅ :=
  rfl

@[simp, grind =]
theorem antiModalTruthSet_and (𝒯 : Set (Set W)) (V : K → Set W) (φ ψ : ModalFormula K) :
    antiModalTruthSet 𝒯 V (φ.and ψ) = antiModalTruthSet 𝒯 V φ ∩ antiModalTruthSet 𝒯 V ψ :=
  rfl

@[simp, grind =]
theorem antiModalTruthSet_or (𝒯 : Set (Set W)) (V : K → Set W) (φ ψ : ModalFormula K) :
    antiModalTruthSet 𝒯 V (φ.or ψ) = antiModalTruthSet 𝒯 V φ ∪ antiModalTruthSet 𝒯 V ψ :=
  rfl

@[simp, grind =]
theorem antiModalTruthSet_neg (𝒯 : Set (Set W)) (V : K → Set W) (φ : ModalFormula K) :
    antiModalTruthSet 𝒯 V φ.neg = (antiModalTruthSet 𝒯 V φ)ᶜ :=
  rfl

@[simp, grind =]
theorem antiModalTruthSet_box (𝒯 : Set (Set W)) (V : K → Set W) (φ : ModalFormula K) :
    antiModalTruthSet 𝒯 V φ.box = Set.ofPred fun _ : W ↦ antiModalTruthSet 𝒯 V φ ∈ 𝒯 :=
  rfl

@[simp, grind =]
theorem antiModalTruthSet_dia (𝒯 : Set (Set W)) (V : K → Set W) (φ : ModalFormula K) :
    antiModalTruthSet 𝒯 V φ.dia = Set.ofPred fun _ : W ↦ (antiModalTruthSet 𝒯 V φ)ᶜ ∉ 𝒯 :=
  rfl

@[simp, grind =]
theorem antiModalTruthSet_imp (𝒯 : Set (Set W)) (V : K → Set W) (φ ψ : ModalFormula K) :
    antiModalTruthSet 𝒯 V (φ.imp ψ) = (antiModalTruthSet 𝒯 V φ)ᶜ ∪ antiModalTruthSet 𝒯 V ψ := by
  rw [ModalFormula.imp_def, antiModalTruthSet_or, antiModalTruthSet_neg]

/-- The truth set of `◇φ` coincides with the truth set of `¬□¬φ`. -/
theorem antiModalTruthSet_dia_eq_neg_box_neg (𝒯 : Set (Set W)) (V : K → Set W)
    (φ : ModalFormula K) :
    antiModalTruthSet 𝒯 V φ.dia = antiModalTruthSet 𝒯 V φ.neg.box.neg :=
  rfl

/-- If `antiModalTruthSet 𝒯 V φ ∈ 𝒯`, the truth set of `□φ` is `Set.univ`. -/
theorem antiModalTruthSet_box_eq_univ_of_mem {𝒯 : Set (Set W)} {V : K → Set W}
    {φ : ModalFormula K} (h : antiModalTruthSet 𝒯 V φ ∈ 𝒯) :
    antiModalTruthSet 𝒯 V φ.box = Set.univ := by
  ext w
  simp [h]

/-- If `antiModalTruthSet 𝒯 V φ ∉ 𝒯`, the truth set of `□φ` is `∅`. -/
theorem antiModalTruthSet_box_eq_empty_of_notMem {𝒯 : Set (Set W)} {V : K → Set W}
    {φ : ModalFormula K} (h : antiModalTruthSet 𝒯 V φ ∉ 𝒯) :
    antiModalTruthSet 𝒯 V φ.box = ∅ := by
  ext w
  simp [h]

/-- For every formula `φ`, the truth set of `□φ` is either `Set.univ` or `∅`. -/
theorem antiModalTruthSet_box_eq_univ_or_empty (𝒯 : Set (Set W)) (V : K → Set W)
    (φ : ModalFormula K) :
    antiModalTruthSet 𝒯 V φ.box = Set.univ ∨ antiModalTruthSet 𝒯 V φ.box = ∅ := by
  by_cases h : antiModalTruthSet 𝒯 V φ ∈ 𝒯
  · exact Or.inl (antiModalTruthSet_box_eq_univ_of_mem h)
  · exact Or.inr (antiModalTruthSet_box_eq_empty_of_notMem h)

/-- Possible-world satisfaction `w ⊩ φ` with respect to a set family `𝒯 : Set (Set W)` and
propositional valuation `V : K → Set W`. -/
@[expose, nolint defsWithUnderscore]
def SatisfiesAntiModal (𝒯 : Set (Set W)) (V : K → Set W) (w : W) (φ : ModalFormula K) : Prop :=
  w ∈ antiModalTruthSet 𝒯 V φ

/-- Unfolding equation for `SatisfiesAntiModal`. -/
theorem satisfiesAntiModal_def (𝒯 : Set (Set W)) (V : K → Set W) (w : W) (φ : ModalFormula K) :
    SatisfiesAntiModal 𝒯 V w φ = (w ∈ antiModalTruthSet 𝒯 V φ) :=
  rfl

/-- Characterization of `SatisfiesAntiModal` as membership in `antiModalTruthSet`. -/
theorem satisfiesAntiModal_iff {𝒯 : Set (Set W)} {V : K → Set W} {w : W} {φ : ModalFormula K} :
    SatisfiesAntiModal 𝒯 V w φ ↔ w ∈ antiModalTruthSet 𝒯 V φ :=
  Iff.rfl

/-- The truth set `antiModalTruthSet 𝒯 V φ` equals `{z : W | SatisfiesAntiModal 𝒯 V z φ}`. -/
theorem antiModalTruthSet_eq_setOf_satisfiesAntiModal (𝒯 : Set (Set W)) (V : K → Set W)
    (φ : ModalFormula K) :
    antiModalTruthSet 𝒯 V φ = {z : W | SatisfiesAntiModal 𝒯 V z φ} :=
  rfl

@[simp, grind =]
theorem satisfiesAntiModal_var {𝒯 : Set (Set W)} {V : K → Set W} {w : W} {k : K} :
    SatisfiesAntiModal 𝒯 V w (.var k) ↔ w ∈ V k :=
  Iff.rfl

@[simp]
theorem satisfiesAntiModal_top (𝒯 : Set (Set W)) (V : K → Set W) (w : W) :
    SatisfiesAntiModal 𝒯 V w (.top : ModalFormula K) :=
  trivial

@[simp]
theorem satisfiesAntiModal_bot (𝒯 : Set (Set W)) (V : K → Set W) (w : W) :
    ¬ SatisfiesAntiModal 𝒯 V w (.bot : ModalFormula K) :=
  id

@[simp, grind =]
theorem satisfiesAntiModal_and {𝒯 : Set (Set W)} {V : K → Set W} {w : W}
    {φ ψ : ModalFormula K} :
    SatisfiesAntiModal 𝒯 V w (φ.and ψ) ↔
      SatisfiesAntiModal 𝒯 V w φ ∧ SatisfiesAntiModal 𝒯 V w ψ :=
  Iff.rfl

@[simp, grind =]
theorem satisfiesAntiModal_or {𝒯 : Set (Set W)} {V : K → Set W} {w : W}
    {φ ψ : ModalFormula K} :
    SatisfiesAntiModal 𝒯 V w (φ.or ψ) ↔
      SatisfiesAntiModal 𝒯 V w φ ∨ SatisfiesAntiModal 𝒯 V w ψ :=
  Iff.rfl

@[simp, grind =]
theorem satisfiesAntiModal_neg {𝒯 : Set (Set W)} {V : K → Set W} {w : W} {φ : ModalFormula K} :
    SatisfiesAntiModal 𝒯 V w φ.neg ↔ ¬ SatisfiesAntiModal 𝒯 V w φ :=
  Iff.rfl

@[simp, grind =]
theorem satisfiesAntiModal_imp {𝒯 : Set (Set W)} {V : K → Set W} {w : W}
    {φ ψ : ModalFormula K} :
    SatisfiesAntiModal 𝒯 V w (φ.imp ψ) ↔
      (SatisfiesAntiModal 𝒯 V w φ → SatisfiesAntiModal 𝒯 V w ψ) := by
  classical
  simp [ModalFormula.imp_def, imp_iff_not_or]

/-- Anti-topological necessity satisfaction clause: `w ⊩ □φ` holds if and only if the truth set of
`φ` belongs to `𝒯`. -/
@[simp, grind =]
theorem satisfiesAntiModal_box {𝒯 : Set (Set W)} {V : K → Set W} {w : W} {φ : ModalFormula K} :
    SatisfiesAntiModal 𝒯 V w φ.box ↔ antiModalTruthSet 𝒯 V φ ∈ 𝒯 :=
  Iff.rfl

@[simp, grind =]
theorem satisfiesAntiModal_dia {𝒯 : Set (Set W)} {V : K → Set W} {w : W} {φ : ModalFormula K} :
    SatisfiesAntiModal 𝒯 V w φ.dia ↔ (antiModalTruthSet 𝒯 V φ)ᶜ ∉ 𝒯 :=
  Iff.rfl

/-- Classical modal duality `◇φ ↔ ¬□¬φ` for `SatisfiesAntiModal`. -/
theorem satisfiesAntiModal_dia_iff_neg_box_neg {𝒯 : Set (Set W)} {V : K → Set W} {w : W}
    {φ : ModalFormula K} :
    SatisfiesAntiModal 𝒯 V w φ.dia ↔ SatisfiesAntiModal 𝒯 V w φ.neg.box.neg :=
  Iff.rfl

/-- Classical modal duality `¬◇¬φ ↔ □φ` for `SatisfiesAntiModal`. -/
theorem satisfiesAntiModal_neg_dia_neg {𝒯 : Set (Set W)} {V : K → Set W} {w : W}
    {φ : ModalFormula K} :
    SatisfiesAntiModal 𝒯 V w φ.neg.dia.neg ↔ SatisfiesAntiModal 𝒯 V w φ.box := by
  simp

/-- Dual characterization of possibility via `antiCloseds`: `w ⊩ ◇φ` holds if and only if the truth
set of `φ` is not in `antiCloseds 𝒯`. -/
theorem satisfiesAntiModal_dia_iff_notMem_antiCloseds {𝒯 : Set (Set W)} {V : K → Set W} {w : W}
    {φ : ModalFormula K} :
    SatisfiesAntiModal 𝒯 V w φ.dia ↔ antiModalTruthSet 𝒯 V φ ∉ antiCloseds 𝒯 := by
  simp

/-- Satisfaction of `□φ` is world-independent (global across `W`). -/
theorem satisfiesAntiModal_box_iff_of_worlds {𝒯 : Set (Set W)} {V : K → Set W} (w v : W)
    (φ : ModalFormula K) :
    SatisfiesAntiModal 𝒯 V w φ.box ↔ SatisfiesAntiModal 𝒯 V v φ.box :=
  Iff.rfl

/-- Satisfaction of `◇φ` is world-independent (global across `W`). -/
theorem satisfiesAntiModal_dia_iff_of_worlds {𝒯 : Set (Set W)} {V : K → Set W} (w v : W)
    (φ : ModalFormula K) :
    SatisfiesAntiModal 𝒯 V w φ.dia ↔ SatisfiesAntiModal 𝒯 V v φ.dia :=
  Iff.rfl

/-- Model validity of `φ` in `(W, 𝒯, V)`: `φ` is satisfied at every world `w : W`. -/
@[expose, nolint defsWithUnderscore]
def ValidInAntiModalModel (𝒯 : Set (Set W)) (V : K → Set W) (φ : ModalFormula K) : Prop :=
  ∀ w : W, SatisfiesAntiModal 𝒯 V w φ

/-- Unfolding equation for `ValidInAntiModalModel`. -/
theorem validInAntiModalModel_def (𝒯 : Set (Set W)) (V : K → Set W) (φ : ModalFormula K) :
    ValidInAntiModalModel 𝒯 V φ = ∀ w : W, SatisfiesAntiModal 𝒯 V w φ :=
  rfl

@[simp, grind =]
theorem validInAntiModalModel_iff {𝒯 : Set (Set W)} {V : K → Set W} {φ : ModalFormula K} :
    ValidInAntiModalModel 𝒯 V φ ↔ ∀ w : W, SatisfiesAntiModal 𝒯 V w φ :=
  Iff.rfl

/-- A formula `φ` is valid in `(W, 𝒯, V)` if and only if its truth set is `Set.univ`. -/
theorem validInAntiModalModel_iff_antiModalTruthSet_eq_univ {𝒯 : Set (Set W)} {V : K → Set W}
    {φ : ModalFormula K} :
    ValidInAntiModalModel 𝒯 V φ ↔ antiModalTruthSet 𝒯 V φ = Set.univ := by
  simp [Set.eq_univ_iff_forall, satisfiesAntiModal_iff]

/-- Validity of `φ` on `(W, 𝒯)` across all valuations `V : K → Set W`. -/
@[expose, nolint defsWithUnderscore]
def ValidOnAntiTopology (𝒯 : Set (Set W)) (φ : ModalFormula K) : Prop :=
  ∀ V : K → Set W, ValidInAntiModalModel 𝒯 V φ

/-- Unfolding equation for `ValidOnAntiTopology`. -/
theorem validOnAntiTopology_def (𝒯 : Set (Set W)) (φ : ModalFormula K) :
    ValidOnAntiTopology 𝒯 φ = ∀ V : K → Set W, ValidInAntiModalModel 𝒯 V φ :=
  rfl

@[simp, grind =]
theorem validOnAntiTopology_iff {𝒯 : Set (Set W)} {φ : ModalFormula K} :
    ValidOnAntiTopology 𝒯 φ ↔ ∀ (V : K → Set W) (w : W), SatisfiesAntiModal 𝒯 V w φ :=
  Iff.rfl

/-- Modus ponens for `ValidInAntiModalModel`. -/
theorem ValidInAntiModalModel.mp {𝒯 : Set (Set W)} {V : K → Set W} {φ ψ : ModalFormula K}
    (himp : ValidInAntiModalModel 𝒯 V (φ.imp ψ)) (hφ : ValidInAntiModalModel 𝒯 V φ) :
    ValidInAntiModalModel 𝒯 V ψ :=
  fun w ↦ satisfiesAntiModal_imp.mp (himp w) (hφ w)

/-- Modus ponens for `ValidOnAntiTopology`. -/
theorem ValidOnAntiTopology.mp {𝒯 : Set (Set W)} {φ ψ : ModalFormula K}
    (himp : ValidOnAntiTopology 𝒯 (φ.imp ψ)) (hφ : ValidOnAntiTopology 𝒯 φ) :
    ValidOnAntiTopology 𝒯 ψ :=
  fun V ↦ (himp V).mp (hφ V)

/-- Classical law of the excluded middle `φ ∨ ¬φ` holds on every `(W, 𝒯)`. -/
theorem validOnAntiTopology_or_neg (𝒯 : Set (Set W)) (φ : ModalFormula K) :
    ValidOnAntiTopology 𝒯 (φ.or φ.neg) := by
  intro V w
  simpa using em (SatisfiesAntiModal 𝒯 V w φ)

end Semantics

/-! ### Basic modal laws on anti-topological spaces -/

section AntiTopologyLaws

variable {K : Type u} {W : Type w}

/-- In an anti-topological space `(W, 𝒯)`, `□φ` is valid in `(W, 𝒯, V)` if and only if the truth
set of `φ` belongs to `𝒯`. -/
theorem validInAntiModalModel_box_iff_mem {𝒯 : Set (Set W)} [IsAntiTopology 𝒯] {V : K → Set W}
    {φ : ModalFormula K} :
    ValidInAntiModalModel 𝒯 V φ.box ↔ antiModalTruthSet 𝒯 V φ ∈ 𝒯 := by
  obtain ⟨w₀⟩ := IsAntiTopology.nonempty_univ (𝒯 := 𝒯)
  exact ⟨fun h ↦ satisfiesAntiModal_box.mp (h w₀), fun h _ ↦ satisfiesAntiModal_box.mpr h⟩

/-- In an anti-topological space `(W, 𝒯)`, no world satisfies `□⊤` because `Set.univ ∉ 𝒯`. -/
theorem not_satisfiesAntiModal_box_top {𝒯 : Set (Set W)} [IsAntiTopology 𝒯] (V : K → Set W)
    (w : W) :
    ¬ SatisfiesAntiModal 𝒯 V w (.top : ModalFormula K).box := by
  simp [IsAntiTopology.univ_notMem]

/-- In an anti-topological space `(W, 𝒯)`, `¬□⊤` is valid across all valuations and worlds. -/
theorem validOnAntiTopology_neg_box_top (𝒯 : Set (Set W)) [IsAntiTopology 𝒯] :
    ValidOnAntiTopology 𝒯 (.top : ModalFormula K).box.neg :=
  fun V w ↦ satisfiesAntiModal_neg.mpr (not_satisfiesAntiModal_box_top V w)

/-- Failure of necessitation for `⊤`: in any anti-topological space `(W, 𝒯)`, `□⊤` is not valid on
`𝒯`. -/
theorem not_validOnAntiTopology_box_top (𝒯 : Set (Set W)) [IsAntiTopology 𝒯] :
    ¬ ValidOnAntiTopology 𝒯 (.top : ModalFormula K).box := by
  obtain ⟨w₀⟩ := IsAntiTopology.nonempty_univ (𝒯 := 𝒯)
  intro h
  exact not_satisfiesAntiModal_box_top (fun _ ↦ ∅) w₀ (h (fun _ ↦ ∅) w₀)

/-- In an anti-topological space `(W, 𝒯)`, no world satisfies `□⊥` because `∅ ∉ 𝒯`. -/
theorem not_satisfiesAntiModal_box_bot {𝒯 : Set (Set W)} [IsAntiTopology 𝒯] (V : K → Set W)
    (w : W) :
    ¬ SatisfiesAntiModal 𝒯 V w (.bot : ModalFormula K).box := by
  simp [IsAntiTopology.empty_notMem]

/-- In an anti-topological space `(W, 𝒯)`, `¬□⊥` is valid across all valuations and worlds. -/
theorem validOnAntiTopology_neg_box_bot (𝒯 : Set (Set W)) [IsAntiTopology 𝒯] :
    ValidOnAntiTopology 𝒯 (.bot : ModalFormula K).box.neg :=
  fun V w ↦ satisfiesAntiModal_neg.mpr (not_satisfiesAntiModal_box_bot V w)

/-- In an anti-topological space `(W, 𝒯)`, every world satisfies `◇⊤`. -/
theorem satisfiesAntiModal_dia_top {𝒯 : Set (Set W)} [IsAntiTopology 𝒯] (V : K → Set W)
    (w : W) :
    SatisfiesAntiModal 𝒯 V w (.top : ModalFormula K).dia := by
  simp [IsAntiTopology.empty_notMem]

/-- In an anti-topological space `(W, 𝒯)`, `◇⊤` is valid across all valuations and worlds. -/
theorem validOnAntiTopology_dia_top (𝒯 : Set (Set W)) [IsAntiTopology 𝒯] :
    ValidOnAntiTopology 𝒯 (.top : ModalFormula K).dia :=
  satisfiesAntiModal_dia_top

/-- In an anti-topological space `(W, 𝒯)`, every world satisfies `◇⊥` because `∅ᶜ = Set.univ ∉ 𝒯`.
-/
theorem satisfiesAntiModal_dia_bot {𝒯 : Set (Set W)} [IsAntiTopology 𝒯] (V : K → Set W)
    (w : W) :
    SatisfiesAntiModal 𝒯 V w (.bot : ModalFormula K).dia := by
  simp [IsAntiTopology.univ_notMem]

/-- In an anti-topological space `(W, 𝒯)`, `◇⊥` is valid across all valuations and worlds. -/
theorem validOnAntiTopology_dia_bot (𝒯 : Set (Set W)) [IsAntiTopology 𝒯] :
    ValidOnAntiTopology 𝒯 (.bot : ModalFormula K).dia :=
  satisfiesAntiModal_dia_bot

/-- Anti-necessitation in models: in an anti-topological space `(W, 𝒯)`, if `φ` is valid in
`(W, 𝒯, V)`, then `w ⊭ □φ` at every world `w`. -/
theorem not_satisfiesAntiModal_box_of_validInAntiModalModel {𝒯 : Set (Set W)} [IsAntiTopology 𝒯]
    {V : K → Set W} {φ : ModalFormula K} (hφ : ValidInAntiModalModel 𝒯 V φ) (w : W) :
    ¬ SatisfiesAntiModal 𝒯 V w φ.box := by
  rw [satisfiesAntiModal_box, validInAntiModalModel_iff_antiModalTruthSet_eq_univ.mp hφ]
  exact IsAntiTopology.univ_notMem

/-- Anti-necessitation on anti-topologies: if `φ` is valid on an anti-topological space `(W, 𝒯)`,
then `¬□φ` is valid on `(W, 𝒯)`. -/
theorem validOnAntiTopology_neg_box_of_validOnAntiTopology {𝒯 : Set (Set W)} [IsAntiTopology 𝒯]
    {φ : ModalFormula K} (hφ : ValidOnAntiTopology 𝒯 φ) :
    ValidOnAntiTopology 𝒯 φ.box.neg :=
  fun V w ↦
    satisfiesAntiModal_neg.mpr (not_satisfiesAntiModal_box_of_validInAntiModalModel (hφ V) w)

/-- If `φ` is valid on an anti-topological space `(W, 𝒯)`, then `□φ` is not valid on `(W, 𝒯)`. -/
theorem not_validOnAntiTopology_box_of_validOnAntiTopology {𝒯 : Set (Set W)} [IsAntiTopology 𝒯]
    {φ : ModalFormula K} (hφ : ValidOnAntiTopology 𝒯 φ) :
    ¬ ValidOnAntiTopology 𝒯 φ.box := by
  obtain ⟨w₀⟩ := IsAntiTopology.nonempty_univ (𝒯 := 𝒯)
  intro hbox
  exact not_satisfiesAntiModal_box_of_validInAntiModalModel (hφ fun _ ↦ ∅) w₀
    (hbox (fun _ ↦ ∅) w₀)

/-- Iterated necessity `□□φ` is never satisfied in an anti-topological space `(W, 𝒯)`, because the
truth set of `□φ` is always `Set.univ` or `∅`. -/
theorem not_satisfiesAntiModal_box_box {𝒯 : Set (Set W)} [IsAntiTopology 𝒯] (V : K → Set W)
    (w : W) (φ : ModalFormula K) :
    ¬ SatisfiesAntiModal 𝒯 V w φ.box.box := by
  rw [satisfiesAntiModal_box]
  rcases antiModalTruthSet_box_eq_univ_or_empty 𝒯 V φ with h | h <;> rw [h]
  · exact IsAntiTopology.univ_notMem
  · exact IsAntiTopology.empty_notMem

/-- For every formula `φ`, `¬□□φ` is valid on any anti-topological space `(W, 𝒯)`. -/
theorem validOnAntiTopology_neg_box_box (𝒯 : Set (Set W)) [IsAntiTopology 𝒯]
    (φ : ModalFormula K) :
    ValidOnAntiTopology 𝒯 φ.box.box.neg :=
  fun V w ↦ satisfiesAntiModal_neg.mpr (not_satisfiesAntiModal_box_box V w φ)

end AntiTopologyLaws

/-! ### Formula `γ`, counterexample on `finFourChainSets`, and sharp repaired tautologies -/

section GammaAndRepairs

variable {K : Type u} {W : Type w}

/-- Classical material biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)` on `ModalFormula K`. -/
@[expose, nolint defsWithUnderscore]
def modalIff (φ ψ : ModalFormula K) : ModalFormula K :=
  (φ.imp ψ).and (ψ.imp φ)

/-- Unfolding equation for `modalIff`. -/
theorem modalIff_def (φ ψ : ModalFormula K) :
    modalIff φ ψ = (φ.imp ψ).and (ψ.imp φ) :=
  rfl

@[simp, grind =]
theorem satisfiesAntiModal_modalIff {𝒯 : Set (Set W)} {V : K → Set W} {w : W}
    {φ ψ : ModalFormula K} :
    SatisfiesAntiModal 𝒯 V w (modalIff φ ψ) ↔
      (SatisfiesAntiModal 𝒯 V w φ ↔ SatisfiesAntiModal 𝒯 V w ψ) := by
  simp [modalIff_def, iff_iff_implies_and_implies]

/-- If a world `w` refutes `modalIff φ ψ`, then `φ` and `ψ` have distinct anti-modal truth sets. -/
theorem antiModalTruthSet_ne_of_not_satisfiesAntiModal_modalIff {𝒯 : Set (Set W)} {V : K → Set W}
    {w : W} {φ ψ : ModalFormula K} (h : ¬ SatisfiesAntiModal 𝒯 V w (modalIff φ ψ)) :
    antiModalTruthSet 𝒯 V φ ≠ antiModalTruthSet 𝒯 V ψ := by
  intro heq
  apply h
  rw [satisfiesAntiModal_modalIff, satisfiesAntiModal_iff, satisfiesAntiModal_iff, heq]

/-- The modal formula `γ := □φ ∧ □ψ → ¬□(φ ∨ ψ)` expressing binary union anti-closure of necessity.
-/
@[expose, nolint defsWithUnderscore]
def antiModalGamma (φ ψ : ModalFormula K) : ModalFormula K :=
  ((ModalFormula.box φ).and (ModalFormula.box ψ)).imp (ModalFormula.neg (ModalFormula.box (φ.or ψ)))

/-- Unfolding equation for `antiModalGamma`. -/
theorem antiModalGamma_def (φ ψ : ModalFormula K) :
    antiModalGamma φ ψ =
      ((ModalFormula.box φ).and (ModalFormula.box ψ)).imp
        (ModalFormula.neg (ModalFormula.box (φ.or ψ))) :=
  rfl

@[simp, grind =]
theorem satisfiesAntiModal_antiModalGamma_iff {𝒯 : Set (Set W)} {V : K → Set W} {w : W}
    {φ ψ : ModalFormula K} :
    SatisfiesAntiModal 𝒯 V w (antiModalGamma φ ψ) ↔
      (antiModalTruthSet 𝒯 V φ ∈ 𝒯 →
        antiModalTruthSet 𝒯 V ψ ∈ 𝒯 →
        antiModalTruthSet 𝒯 V φ ∪ antiModalTruthSet 𝒯 V ψ ∉ 𝒯) := by
  simp [antiModalGamma_def, and_imp]

/-- Companion binary intersection modal formula `□φ ∧ □ψ → ¬□(φ ∧ ψ)`. -/
@[expose, nolint defsWithUnderscore]
def antiModalInterGamma (φ ψ : ModalFormula K) : ModalFormula K :=
  ((ModalFormula.box φ).and (ModalFormula.box ψ)).imp
    (ModalFormula.neg (ModalFormula.box (φ.and ψ)))

/-- Unfolding equation for `antiModalInterGamma`. -/
theorem antiModalInterGamma_def (φ ψ : ModalFormula K) :
    antiModalInterGamma φ ψ =
      ((ModalFormula.box φ).and (ModalFormula.box ψ)).imp
        (ModalFormula.neg (ModalFormula.box (φ.and ψ))) :=
  rfl

@[simp, grind =]
theorem satisfiesAntiModal_antiModalInterGamma_iff {𝒯 : Set (Set W)} {V : K → Set W} {w : W}
    {φ ψ : ModalFormula K} :
    SatisfiesAntiModal 𝒯 V w (antiModalInterGamma φ ψ) ↔
      (antiModalTruthSet 𝒯 V φ ∈ 𝒯 →
        antiModalTruthSet 𝒯 V ψ ∈ 𝒯 →
        antiModalTruthSet 𝒯 V φ ∩ antiModalTruthSet 𝒯 V ψ ∉ 𝒯) := by
  simp [antiModalInterGamma_def, and_imp]

/-- On `finFourChainSets`, assigning both distinct variables `0` and `1` of `Fin 2` the anti-open
set `{0, 1}` refutes `antiModalGamma (.var 0) (.var 1)` at every world `w : Fin 4`. -/
theorem exists_valuation_not_satisfiesAntiModal_antiModalGamma_finFourChainSets :
    ∃ V : Fin 2 → Set (Fin 4),
      ∀ w : Fin 4,
        ¬ SatisfiesAntiModal finFourChainSets V w
            (antiModalGamma (ModalFormula.var 0) (ModalFormula.var 1)) := by
  refine ⟨fun _ ↦ {0, 1}, fun w ↦ ?_⟩
  simp

/-- The unguarded formula `antiModalGamma (.var 0) (.var 1)` for distinct propositional variables
`0, 1 : Fin 2` is not valid on the anti-topology `finFourChainSets`. -/
theorem not_validOnAntiTopology_antiModalGamma_finFourChainSets :
    ¬ ValidOnAntiTopology finFourChainSets
        (antiModalGamma (ModalFormula.var (0 : Fin 2)) (ModalFormula.var (1 : Fin 2))) := by
  intro hval
  obtain ⟨V, hV⟩ := exists_valuation_not_satisfiesAntiModal_antiModalGamma_finFourChainSets
  exact hV 0 (hval V 0)

/-- The unguarded intersection formula `antiModalInterGamma (.var 0) (.var 1)` for distinct
propositional variables `0, 1 : Fin 2` is not valid on `finFourChainSets`. -/
theorem not_validOnAntiTopology_antiModalInterGamma_finFourChainSets :
    ¬ ValidOnAntiTopology finFourChainSets
        (antiModalInterGamma (ModalFormula.var (0 : Fin 2)) (ModalFormula.var (1 : Fin 2))) := by
  intro hval
  have h0 := hval (fun _ ↦ ({0, 1} : Set (Fin 4))) 0
  simp at h0

/-- On any anti-topological space `(W, 𝒯)`, the unguarded atomic formula
`antiModalGamma (.var i) (.var j)` is valid across all valuations if and only if `𝒯 = ∅`. -/
theorem validOnAntiTopology_antiModalGamma_var_iff_eq_empty {𝒯 : Set (Set W)} [IsAntiTopology 𝒯]
    (i j : K) :
    ValidOnAntiTopology 𝒯 (antiModalGamma (.var i) (.var j)) ↔ 𝒯 = ∅ := by
  constructor
  · intro hval
    by_contra hne
    obtain ⟨U, hU⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨w₀⟩ := IsAntiTopology.nonempty_univ (𝒯 := 𝒯)
    have hw := satisfiesAntiModal_antiModalGamma_iff.mp (hval (fun _ ↦ U) w₀)
    simp [hU] at hw
  · rintro rfl V w
    simp

/-- In any anti-topological space `(W, 𝒯)`, if `φ` and `ψ` have distinct truth sets under `V`, then
`antiModalGamma φ ψ` holds at every world of `(W, 𝒯, V)`. -/
theorem validInAntiModalModel_antiModalGamma_of_truthSet_ne {𝒯 : Set (Set W)} [IsAntiTopology 𝒯]
    {V : K → Set W} {φ ψ : ModalFormula K}
    (hne : antiModalTruthSet 𝒯 V φ ≠ antiModalTruthSet 𝒯 V ψ) :
    ValidInAntiModalModel 𝒯 V (antiModalGamma φ ψ) := by
  intro w
  rw [satisfiesAntiModal_antiModalGamma_iff]
  exact fun hφ hψ ↦ union_notMem_of_isAntiTopology hφ hψ hne

/-- Exact model-validity characterization of `antiModalGamma φ ψ` in an anti-topological space
`(W, 𝒯)`: `antiModalGamma φ ψ` is valid in `(W, 𝒯, V)` if and only if membership of `V(φ)` in `𝒯`
implies `V(φ) ≠ V(ψ)`. -/
theorem validInAntiModalModel_antiModalGamma_iff {𝒯 : Set (Set W)} [IsAntiTopology 𝒯]
    {V : K → Set W} {φ ψ : ModalFormula K} :
    ValidInAntiModalModel 𝒯 V (antiModalGamma φ ψ) ↔
      (antiModalTruthSet 𝒯 V φ ∈ 𝒯 →
        antiModalTruthSet 𝒯 V φ ≠ antiModalTruthSet 𝒯 V ψ) := by
  constructor
  · rintro hval hφ heq
    obtain ⟨w₀⟩ := IsAntiTopology.nonempty_univ (𝒯 := 𝒯)
    have hnot := satisfiesAntiModal_antiModalGamma_iff.mp (hval w₀) hφ (heq ▸ hφ)
    rw [← heq, Set.union_self] at hnot
    exact hnot hφ
  · intro h w
    rw [satisfiesAntiModal_antiModalGamma_iff]
    exact fun hφ hψ ↦ union_notMem_of_isAntiTopology hφ hψ (h hφ)

/-- In any anti-topological space `(W, 𝒯)`, if `φ` and `ψ` have distinct truth sets under `V`, then
`antiModalInterGamma φ ψ` holds at every world of `(W, 𝒯, V)`. -/
theorem validInAntiModalModel_antiModalInterGamma_of_truthSet_ne {𝒯 : Set (Set W)}
    [IsAntiTopology 𝒯] {V : K → Set W} {φ ψ : ModalFormula K}
    (hne : antiModalTruthSet 𝒯 V φ ≠ antiModalTruthSet 𝒯 V ψ) :
    ValidInAntiModalModel 𝒯 V (antiModalInterGamma φ ψ) := by
  intro w
  rw [satisfiesAntiModal_antiModalInterGamma_iff]
  exact fun hφ hψ ↦ inter_notMem_of_isAntiTopology hφ hψ hne

/-- Exact model-validity characterization of `antiModalInterGamma φ ψ` in an anti-topological space
`(W, 𝒯)`. -/
theorem validInAntiModalModel_antiModalInterGamma_iff {𝒯 : Set (Set W)} [IsAntiTopology 𝒯]
    {V : K → Set W} {φ ψ : ModalFormula K} :
    ValidInAntiModalModel 𝒯 V (antiModalInterGamma φ ψ) ↔
      (antiModalTruthSet 𝒯 V φ ∈ 𝒯 →
        antiModalTruthSet 𝒯 V φ ≠ antiModalTruthSet 𝒯 V ψ) := by
  constructor
  · rintro hval hφ heq
    obtain ⟨w₀⟩ := IsAntiTopology.nonempty_univ (𝒯 := 𝒯)
    have hnot := satisfiesAntiModal_antiModalInterGamma_iff.mp (hval w₀) hφ (heq ▸ hφ)
    rw [← heq, Set.inter_self] at hnot
    exact hnot hφ
  · intro h w
    rw [satisfiesAntiModal_antiModalInterGamma_iff]
    exact fun hφ hψ ↦ inter_notMem_of_isAntiTopology hφ hψ (h hφ)

/-- Inequivalence-guarded union anti-closure formula `¬(φ ↔ ψ) ∧ (□φ ∧ □ψ) → ¬□(φ ∨ ψ)`. -/
@[expose, nolint defsWithUnderscore]
def antiModalGuardedGamma (φ ψ : ModalFormula K) : ModalFormula K :=
  ((modalIff φ ψ).neg.and ((ModalFormula.box φ).and (ModalFormula.box ψ))).imp
    (ModalFormula.neg (ModalFormula.box (φ.or ψ)))

/-- Unfolding equation for `antiModalGuardedGamma`. -/
theorem antiModalGuardedGamma_def (φ ψ : ModalFormula K) :
    antiModalGuardedGamma φ ψ =
      ((modalIff φ ψ).neg.and ((ModalFormula.box φ).and (ModalFormula.box ψ))).imp
        (ModalFormula.neg (ModalFormula.box (φ.or ψ))) :=
  rfl

@[simp, grind =]
theorem satisfiesAntiModal_antiModalGuardedGamma_iff {𝒯 : Set (Set W)} {V : K → Set W} {w : W}
    {φ ψ : ModalFormula K} :
    SatisfiesAntiModal 𝒯 V w (antiModalGuardedGamma φ ψ) ↔
      (¬ (SatisfiesAntiModal 𝒯 V w φ ↔ SatisfiesAntiModal 𝒯 V w ψ) →
        antiModalTruthSet 𝒯 V φ ∈ 𝒯 →
        antiModalTruthSet 𝒯 V ψ ∈ 𝒯 →
        antiModalTruthSet 𝒯 V φ ∪ antiModalTruthSet 𝒯 V ψ ∉ 𝒯) := by
  simp [antiModalGuardedGamma_def, and_imp]

/-- Unconditional anti-topological union tautology: for every anti-topological space `(W, 𝒯)` and
all modal formulas `φ, ψ`, `antiModalGuardedGamma φ ψ` is valid on `𝒯`. -/
theorem validOnAntiTopology_guarded_antiModalGamma {𝒯 : Set (Set W)} [IsAntiTopology 𝒯]
    (φ ψ : ModalFormula K) :
    ValidOnAntiTopology 𝒯 (antiModalGuardedGamma φ ψ) := by
  intro V w
  rw [satisfiesAntiModal_antiModalGuardedGamma_iff]
  intro hiff hφ hψ
  have hne : antiModalTruthSet 𝒯 V φ ≠ antiModalTruthSet 𝒯 V ψ :=
    antiModalTruthSet_ne_of_not_satisfiesAntiModal_modalIff
      (w := w) (satisfiesAntiModal_modalIff.not.mpr hiff)
  exact union_notMem_of_isAntiTopology hφ hψ hne

/-- Inequivalence-guarded intersection anti-closure formula `¬(φ ↔ ψ) ∧ (□φ ∧ □ψ) → ¬□(φ ∧ ψ)`. -/
@[expose, nolint defsWithUnderscore]
def antiModalGuardedInterGamma (φ ψ : ModalFormula K) : ModalFormula K :=
  ((modalIff φ ψ).neg.and ((ModalFormula.box φ).and (ModalFormula.box ψ))).imp
    (ModalFormula.neg (ModalFormula.box (φ.and ψ)))

/-- Unfolding equation for `antiModalGuardedInterGamma`. -/
theorem antiModalGuardedInterGamma_def (φ ψ : ModalFormula K) :
    antiModalGuardedInterGamma φ ψ =
      ((modalIff φ ψ).neg.and ((ModalFormula.box φ).and (ModalFormula.box ψ))).imp
        (ModalFormula.neg (ModalFormula.box (φ.and ψ))) :=
  rfl

@[simp, grind =]
theorem satisfiesAntiModal_antiModalGuardedInterGamma_iff {𝒯 : Set (Set W)} {V : K → Set W}
    {w : W} {φ ψ : ModalFormula K} :
    SatisfiesAntiModal 𝒯 V w (antiModalGuardedInterGamma φ ψ) ↔
      (¬ (SatisfiesAntiModal 𝒯 V w φ ↔ SatisfiesAntiModal 𝒯 V w ψ) →
        antiModalTruthSet 𝒯 V φ ∈ 𝒯 →
        antiModalTruthSet 𝒯 V ψ ∈ 𝒯 →
        antiModalTruthSet 𝒯 V φ ∩ antiModalTruthSet 𝒯 V ψ ∉ 𝒯) := by
  simp [antiModalGuardedInterGamma_def, and_imp]

/-- Unconditional anti-topological intersection tautology: for every anti-topological space
`(W, 𝒯)` and all modal formulas `φ, ψ`, `antiModalGuardedInterGamma φ ψ` is valid on `𝒯`. -/
theorem validOnAntiTopology_guarded_antiModalInterGamma {𝒯 : Set (Set W)} [IsAntiTopology 𝒯]
    (φ ψ : ModalFormula K) :
    ValidOnAntiTopology 𝒯 (antiModalGuardedInterGamma φ ψ) := by
  intro V w
  rw [satisfiesAntiModal_antiModalGuardedInterGamma_iff]
  intro hiff hφ hψ
  have hne : antiModalTruthSet 𝒯 V φ ≠ antiModalTruthSet 𝒯 V ψ :=
    antiModalTruthSet_ne_of_not_satisfiesAntiModal_modalIff
      (w := w) (satisfiesAntiModal_modalIff.not.mpr hiff)
  exact inter_notMem_of_isAntiTopology hφ hψ hne

/-- Non-vacuity witness on `finFourChainSets`: under the valuation sending `0 ↦ {0, 1}` and
`1 ↦ {1, 2}`, world `0 : Fin 4` simultaneously satisfies the antecedent
`¬(p₀ ↔ p₁) ∧ (□p₀ ∧ □p₁)` and conclusions `¬□(p₀ ∨ p₁)` and `¬□(p₀ ∧ p₁)`. -/
theorem exists_valuation_antecedent_guarded_antiModalGamma_finFourChainSets :
    ∃ (V : Fin 2 → Set (Fin 4)) (w : Fin 4),
      SatisfiesAntiModal finFourChainSets V w
        ((modalIff (.var 0) (.var 1)).neg.and
          ((ModalFormula.var 0).box.and (ModalFormula.var 1).box)) ∧
      SatisfiesAntiModal finFourChainSets V w ((ModalFormula.var 0).or (.var 1)).box.neg ∧
      SatisfiesAntiModal finFourChainSets V w ((ModalFormula.var 0).and (.var 1)).box.neg := by
  let V : Fin 2 → Set (Fin 4) := fun i ↦ if i = 0 then {0, 1} else {1, 2}
  have hne : antiModalTruthSet finFourChainSets V (.var 0) ≠
      antiModalTruthSet finFourChainSets V (.var 1) := by
    intro h
    have h0 := Set.ext_iff.mp h 0
    simp [V] at h0
  refine ⟨V, 0, ?_, ?_, ?_⟩
  · simp [V]
  · rw [satisfiesAntiModal_neg, satisfiesAntiModal_box]
    exact union_notMem_of_isAntiTopology (by simp [V]) (by simp [V]) hne
  · rw [satisfiesAntiModal_neg, satisfiesAntiModal_box]
    exact inter_notMem_of_isAntiTopology (by simp [V]) (by simp [V]) hne

/-- Modal correspondence characterization of anti-topologies: on any nonempty world carrier `W`, a
set family `𝒯 : Set (Set W)` is an anti-topology if and only if `¬□⊥`, `¬□⊤`, and
`antiModalGuardedGamma (.var 0) (.var 1)` are valid on `𝒯`. -/
theorem isAntiTopology_iff_validOnAntiTopology [Nonempty W] {𝒯 : Set (Set W)} :
    IsAntiTopology 𝒯 ↔
      ValidOnAntiTopology 𝒯 (.bot : ModalFormula (Fin 2)).box.neg ∧
        ValidOnAntiTopology 𝒯 (.top : ModalFormula (Fin 2)).box.neg ∧
        ValidOnAntiTopology 𝒯
          (antiModalGuardedGamma
            (ModalFormula.var (0 : Fin 2)) (ModalFormula.var (1 : Fin 2))) := by
  constructor
  · intro _
    exact ⟨validOnAntiTopology_neg_box_bot 𝒯, validOnAntiTopology_neg_box_top 𝒯,
      validOnAntiTopology_guarded_antiModalGamma _ _⟩
  · rintro ⟨hbot, htop, hgamma⟩
    obtain ⟨w₀⟩ := ‹Nonempty W›
    have hempty : (∅ : Set W) ∉ 𝒯 := by
      simpa using hbot (fun _ ↦ ∅) w₀
    have huniv : (Set.univ : Set W) ∉ 𝒯 := by
      simpa using htop (fun _ ↦ ∅) w₀
    refine IsAntiTopology.of_isAntichain hempty huniv ?_
    intro A hA B hB hAB hsub
    have hdiff : ∃ w : W, w ∈ B ∧ w ∉ A := by
      by_contra h
      push Not at h
      exact hAB (Set.Subset.antisymm hsub h)
    obtain ⟨w, hwB, hwA⟩ := hdiff
    let V : Fin 2 → Set W := fun i ↦ if i = 0 then A else B
    have hgw := satisfiesAntiModal_antiModalGuardedGamma_iff.mp (hgamma V w)
    have hiff : ¬ (SatisfiesAntiModal 𝒯 V w (.var 0) ↔ SatisfiesAntiModal 𝒯 V w (.var 1)) := by
      simp [V, hwA, hwB]
    have hnot : A ∪ B ∉ 𝒯 := by
      simpa [V] using hgw hiff (by simpa [V] using hA) (by simpa [V] using hB)
    exact hnot (by rwa [Set.union_eq_right.mpr hsub])

end GammaAndRepairs

end Papers.arxiv_2202_10013
