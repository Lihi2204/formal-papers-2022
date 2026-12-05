module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Harrison-Trainor, Miles Kretschmer,
   "INFINITARY LOGIC HAS NO EXPRESSIVE EFFICIENCY OVER FINITARY LOGIC", arXiv:2209.05615,
   https://arxiv.org/abs/2209.05615, DOI: https://doi.org/10.1017/jsl.2023.19. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import PaperLib.ModelTheory.Infinitary.PositiveHierarchy
public import PaperLib.ModelTheory.Infinitary.VaughtTransform
public import Mathlib.ModelTheory.Equivalence
public import Mathlib.Topology.Metrizable.Basic
public import Papers.arxiv_2209_05615.AlternationHierarchy
public import TauCeti.ModelTheory.RelationalConfiguration.ModelsOf

import PaperLib.ModelTheory.Infinitary.LopezEscobar
import PaperLib.ModelTheory.Encoding.RelationalConfiguration.LopezEscobar
import Mathlib.Basic.Denumerable
import Mathlib.ModelTheory.Satisfiability
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Papers.arxiv_2209_05615.MainTheorems
import TauCeti.ModelTheory.Infinitary.QuantifierClass
import TauCeti.ModelTheory.ModelExistence.CountableModel
import TauCeti.ModelTheory.RelationalConfiguration.Structure

/-!
# Vaught–López–Escobar Characterization for Finitary Sentences (Remark 4.2)

This module establishes the full biconditional of Remark 4.2 in Harrison-Trainor–Kretschmer
(`arXiv:2209.05615`): over any countable relational language `L`, a finitary sentence `φ` is
equivalent over infinite structures (equivalently modulo `L.infiniteTheory`, or on all
`L`-structures on `ℕ`) to a finitary $\exists_n$ (resp. $\forall_n$) sentence ($n \ge 1$) if and
only if its model class `TauCeti.RelationalConfiguration.modelsOf (V := ℕ) φ.toOmega` belongs to
$\boldsymbol{\Sigma}^0_n$ (resp. $\boldsymbol{\Pi}^0_n$). We also cover the $n = 0$ clopen /
quantifier-free case (`remark_vaught_finitary_qf_iff`), extend both equivalences to all `n : ℕ`,
and exhibit a sharpness witness (`Sentence.cardGe L 2`) showing that restriction to infinite /
`ℕ`-structures is necessary.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2209_05615`:

- `isInfExists_of_isLevySigma`, `isInfForall_of_isLevyPi`: finite-level embedding from the
  infinitary Lévy hierarchy ($\Sigma_n^{\mathrm{inf}}, \Pi_n^{\mathrm{inf}}$) into the cumulative
  alternation hierarchy (`IsInfExists n`, `IsInfForall n`).
- `isBorelSigma_of_isBoldfaceSigma0`, `isBorelPi_of_isBoldfacePi0`,
  `isBoldfaceSigma0_iff_isBorelSigma`, `isBoldfacePi0_iff_isBorelPi`: exact identification of the
  finite boldface hierarchy (`Descriptive.IsBoldfaceSigma0`, `Descriptive.IsBoldfacePi0`) with the
  ordinal-indexed Borel hierarchy (`TopologicalSpace.IsBorelSigma`, `TopologicalSpace.IsBorelPi`)
  at positive finite levels `1 ≤ n`.
- `remark_vaught_finitary_exists_iff`, `remark_vaught_finitary_exists_iff_infiniteTheory`,
  `remark_vaught_finitary_exists_iff_nat`, `remark_vaught_finitary_forall_iff`,
  `remark_vaught_finitary_forall_iff_infiniteTheory`, `remark_vaught_finitary_forall_iff_nat`,
  `remark_vaught_finitary_qf_iff`, `remark_vaught_finitary_exists_iff_all`,
  `remark_vaught_finitary_forall_iff_all`: full Remark 4.2 `(1) ↔ (2)` equivalences.
- `cardGe_two_modelsOf_eq_univ`, `not_exists_isFinitaryForall_one_equiv_cardGe_two`: sharpness
  witness showing restriction to infinite structures is essential.

## Source correspondence

Source file: `main6-relative-version.tex` (arXiv:2209.05615).

- Section 2.2 (Comparison of $\Sigma_n/\Pi_n$ and $\exists_n/\forall_n$, lines 197–201):
  `isInfExists_of_isLevySigma`, `isInfForall_of_isLevyPi`.
- Section 4.1 (Remark 4.2 following , lines 544–552):
  `remark_vaught_finitary_exists_iff`, `remark_vaught_finitary_forall_iff`,
  `remark_vaught_finitary_qf_iff`, and sharpness witnesses for `Sentence.cardGe L 2`.

## Formalization Notes

None.
-/

public section

universe u v uα w

namespace Papers.arxiv_2209_05615

open FirstOrder FirstOrder.Language PaperLib

/-! ### 1. Embedding the Finite Lévy Hierarchy into `IsInfExists` / `IsInfForall` -/

section LevyToAlternation

private theorem isInfExists_of_isQF_toOmega {L : Language.{u, v}} {α : Type uα} {k : ℕ}
    {θ : L.BoundedFormula α k} (hθ : θ.IsQF) (n : ℕ) :
    IsInfExists n (θ.toOmega : L.BoundedFormulaω α k) :=
  altSigned_mono (Nat.zero_le n)
    ((finitaryAltSigned_iff_altSigned_toInf false 0 θ).1
      ((finitaryAltSigned_zero_iff_isQF false θ).2 hθ))

private theorem isInfForall_of_isQF_toOmega {L : Language.{u, v}} {α : Type uα} {k : ℕ}
    {θ : L.BoundedFormula α k} (hθ : θ.IsQF) (n : ℕ) :
    IsInfForall n (θ.toOmega : L.BoundedFormulaω α k) :=
  altSigned_mono (Nat.zero_le n)
    ((finitaryAltSigned_iff_altSigned_toInf true 0 θ).1
      ((finitaryAltSigned_zero_iff_isQF true θ).2 hθ))

private theorem isLevy_altSigned_pair {L : Language.{u, v}} {α : Type uα} :
    (∀ {β : Ordinal.{0}} {k : ℕ} {φ : L.BoundedFormulaω α k}, φ.IsLevySigma β →
      ∀ n : ℕ, β = (n : Ordinal.{0}) → IsInfExists n φ) ∧
    (∀ {β : Ordinal.{0}} {k : ℕ} {ψ : L.BoundedFormulaω α k}, ψ.IsLevyPi β →
      ∀ n : ℕ, β = (n : Ordinal.{0}) → IsInfForall n ψ) := by
  let P : Ordinal.{0} → (k : ℕ) → L.BoundedFormulaω α k → Prop :=
    fun β _ φ ↦ ∀ n : ℕ, β = (n : Ordinal.{0}) → IsInfExists n φ
  let Q : Ordinal.{0} → (k : ℕ) → L.BoundedFormulaω α k → Prop :=
    fun β _ ψ ↦ ∀ n : ℕ, β = (n : Ordinal.{0}) → IsInfForall n ψ
  have sqf : ∀ {β} (_ : 1 ≤ β) {k} {θ : L.BoundedFormula α k} (_ : θ.IsQF), P β k θ.toOmega :=
    fun _ _ _ hθ n _ ↦ isInfExists_of_isQF_toOmega hθ n
  have slt : ∀ {γ β} (_ : 1 ≤ γ) (_ : γ < β) {k} {φ : L.BoundedFormulaω α k},
      Q γ k φ → P β k φ := by
    intro γ β _ hγβ _ φ ih n hn; subst hn
    obtain ⟨m, rfl⟩ := Ordinal.eq_natCast_of_le_natCast hγβ.le
    exact altSigned_mono (Nat.cast_lt.1 hγβ) (altSigned_not_succ (ih m rfl))
  have sneg : ∀ {γ β} (_ : 1 ≤ γ) (_ : γ < β) {k} {φ : L.BoundedFormulaω α k},
      P γ k φ → P β k φ.not := by
    intro γ β _ hγβ _ φ ih n hn; subst hn
    obtain ⟨m, rfl⟩ := Ordinal.eq_natCast_of_le_natCast hγβ.le
    exact altSigned_mono (Nat.cast_lt.1 hγβ)
      (altSigned_not_succ ((altSigned_not true m φ).2 (ih m rfl)))
  have sinf : ∀ {β k} {φ ψ : L.BoundedFormulaω α k},
      P β k φ → P β k ψ → P β k (φ ⊓ ψ) :=
    fun ih₁ ih₂ n hn ↦ (altSigned_inf false n _ _).2 ⟨ih₁ n hn, ih₂ n hn⟩
  have ssup : ∀ {β k} {φ ψ : L.BoundedFormulaω α k},
      P β k φ → P β k ψ → P β k (φ ⊔ ψ) :=
    fun ih₁ ih₂ n hn ↦ (altSigned_sup false n _ _).2 ⟨ih₁ n hn, ih₂ n hn⟩
  have siSup : ∀ {β} (_ : 1 ≤ β) {k} {φs : ℕ → L.BoundedFormulaω α k},
      (∀ i, P β k (φs i)) → P β k (.iSup φs) := by
    intro β _ k φs ih n hn
    exact (altSigned_iSup false n _).2 fun i ↦ ih i n hn
  have sex : ∀ {β k} {φ : L.BoundedFormulaω α (k + 1)},
      φ.IsLevySigma β → P β (k + 1) φ → P β k φ.ex := by
    intro β k φ hφ ih n hn
    cases n with
    | zero => exact absurd (hn ▸ hφ.one_le) (by norm_num)
    | succ m => exact (altSigned_ex_succ false m _).2 (ih (m + 1) hn)
  have smono : ∀ {γ β} (_ : γ ≤ β) {k} {φ : L.BoundedFormulaω α k},
      P γ k φ → P β k φ := by
    intro γ β hγβ _ φ ih n hn; subst hn
    obtain ⟨m, rfl⟩ := Ordinal.eq_natCast_of_le_natCast hγβ
    exact altSigned_mono (Nat.cast_le.1 hγβ) (ih m rfl)
  have pqf : ∀ {β} (_ : 1 ≤ β) {k} {θ : L.BoundedFormula α k} (_ : θ.IsQF), Q β k θ.toOmega :=
    fun _ _ _ hθ n _ ↦ isInfForall_of_isQF_toOmega hθ n
  have plt : ∀ {γ β} (_ : 1 ≤ γ) (_ : γ < β) {k} {φ : L.BoundedFormulaω α k},
      P γ k φ → Q β k φ := by
    intro γ β _ hγβ _ φ ih n hn; subst hn
    obtain ⟨m, rfl⟩ := Ordinal.eq_natCast_of_le_natCast hγβ.le
    exact altSigned_mono (Nat.cast_lt.1 hγβ) (altSigned_not_succ (ih m rfl))
  have pneg : ∀ {β k} {φ : L.BoundedFormulaω α k}, P β k φ → Q β k φ.not :=
    fun ih n hn ↦ (altSigned_not true n _).2 (ih n hn)
  have pimp : ∀ {γ β} (_ : 1 ≤ γ) (_ : γ < β) {k} {φ ψ : L.BoundedFormulaω α k},
      P γ k φ → P γ k ψ → Q β k (φ.imp ψ) := by
    intro γ β _ hγβ _ φ ψ ih₁ ih₂ n hn; subst hn
    obtain ⟨m, rfl⟩ := Ordinal.eq_natCast_of_le_natCast hγβ.le
    have hmn : m < n := Nat.cast_lt.1 hγβ
    exact (altSigned_imp true n _ _).2
      ⟨altSigned_mono hmn.le (ih₁ m rfl), altSigned_mono hmn (altSigned_not_succ (ih₂ m rfl))⟩
  have pinf : ∀ {β k} {φ ψ : L.BoundedFormulaω α k},
      Q β k φ → Q β k ψ → Q β k (φ ⊓ ψ) :=
    fun ih₁ ih₂ n hn ↦ (altSigned_inf true n _ _).2 ⟨ih₁ n hn, ih₂ n hn⟩
  have psup : ∀ {β k} {φ ψ : L.BoundedFormulaω α k},
      Q β k φ → Q β k ψ → Q β k (φ ⊔ ψ) :=
    fun ih₁ ih₂ n hn ↦ (altSigned_sup true n _ _).2 ⟨ih₁ n hn, ih₂ n hn⟩
  have piInf : ∀ {β} (_ : 1 ≤ β) {k} {φs : ℕ → L.BoundedFormulaω α k},
      (∀ i, Q β k (φs i)) → Q β k (.iInf φs) := by
    intro β _ k φs ih n hn
    exact (altSigned_iInf true n _).2 fun i ↦ ih i n hn
  have pall : ∀ {β k} {φ : L.BoundedFormulaω α (k + 1)},
      φ.IsLevyPi β → Q β (k + 1) φ → Q β k φ.all := by
    intro β k φ hφ ih n hn
    cases n with
    | zero => exact absurd (hn ▸ hφ.one_le) (by norm_num)
    | succ m => exact (altSigned_all_succ true m _).2 (ih (m + 1) hn)
  have pmono : ∀ {γ β} (_ : γ ≤ β) {k} {φ : L.BoundedFormulaω α k},
      Q γ k φ → Q β k φ := by
    intro γ β hγβ _ φ ih n hn; subst hn
    obtain ⟨m, rfl⟩ := Ordinal.eq_natCast_of_le_natCast hγβ
    exact altSigned_mono (Nat.cast_le.1 hγβ) (ih m rfl)
  refine ⟨fun {β k φ} h ↦ @BoundedFormulaInf.IsLevySigma.rec L α
      (fun β k φ _ ↦ P β k φ) (fun β k ψ _ ↦ Q β k ψ)
      (fun {_} hβ {_ _} hθ ↦ sqf hβ hθ) (fun {_ _} hγ hγβ {_ _ _} ih ↦ slt hγ hγβ ih)
      (fun {_ _} hγ hγβ {_ _ _} ih ↦ sneg hγ hγβ ih) (fun {_ _ _ _ _ _} ih₁ ih₂ ↦ sinf ih₁ ih₂)
      (fun {_ _ _ _ _ _} ih₁ ih₂ ↦ ssup ih₁ ih₂) (fun {_} hβ {_ _ _} ih ↦ siSup hβ ih)
      (fun {_ _ _} hφ ih ↦ sex hφ ih) (fun {_ _} hγβ {_ _ _} ih ↦ smono hγβ ih)
      (fun {_} hβ {_ _} hθ ↦ pqf hβ hθ) (fun {_ _} hγ hγβ {_ _ _} ih ↦ plt hγ hγβ ih)
      (fun {_ _ _ _} ih ↦ pneg ih) (fun {_ _} hγ hγβ {_ _ _ _ _} ih₁ ih₂ ↦ pimp hγ hγβ ih₁ ih₂)
      (fun {_ _ _ _ _ _} ih₁ ih₂ ↦ pinf ih₁ ih₂) (fun {_ _ _ _ _ _} ih₁ ih₂ ↦ psup ih₁ ih₂)
      (fun {_} hβ {_ _ _} ih ↦ piInf hβ ih) (fun {_ _ _} hφ ih ↦ pall hφ ih)
      (fun {_ _} hγβ {_ _ _} ih ↦ pmono hγβ ih) β k φ h,
    fun {β k ψ} h ↦ @BoundedFormulaInf.IsLevyPi.rec L α
      (fun β k φ _ ↦ P β k φ) (fun β k ψ _ ↦ Q β k ψ)
      (fun {_} hβ {_ _} hθ ↦ sqf hβ hθ) (fun {_ _} hγ hγβ {_ _ _} ih ↦ slt hγ hγβ ih)
      (fun {_ _} hγ hγβ {_ _ _} ih ↦ sneg hγ hγβ ih) (fun {_ _ _ _ _ _} ih₁ ih₂ ↦ sinf ih₁ ih₂)
      (fun {_ _ _ _ _ _} ih₁ ih₂ ↦ ssup ih₁ ih₂) (fun {_} hβ {_ _ _} ih ↦ siSup hβ ih)
      (fun {_ _ _} hφ ih ↦ sex hφ ih) (fun {_ _} hγβ {_ _ _} ih ↦ smono hγβ ih)
      (fun {_} hβ {_ _} hθ ↦ pqf hβ hθ) (fun {_ _} hγ hγβ {_ _ _} ih ↦ plt hγ hγβ ih)
      (fun {_ _ _ _} ih ↦ pneg ih) (fun {_ _} hγ hγβ {_ _ _ _ _} ih₁ ih₂ ↦ pimp hγ hγβ ih₁ ih₂)
      (fun {_ _ _ _ _ _} ih₁ ih₂ ↦ pinf ih₁ ih₂) (fun {_ _ _ _ _ _} ih₁ ih₂ ↦ psup ih₁ ih₂)
      (fun {_} hβ {_ _ _} ih ↦ piInf hβ ih) (fun {_ _ _} hφ ih ↦ pall hφ ih)
      (fun {_ _} hγβ {_ _ _} ih ↦ pmono hγβ ih) β k ψ h⟩

/-- Every $\Sigma_n^{\mathrm{inf}}$ formula ($n \in \mathbb{N}$) belongs to the cumulative
infinitary class `IsInfExists n` ($\exists_n$). -/
theorem isInfExists_of_isLevySigma {L : Language.{u, v}} {α : Type uα} {k n : ℕ}
    {φ : L.BoundedFormulaω α k} (h : φ.IsLevySigma (n : Ordinal.{0})) :
    IsInfExists n φ :=
  isLevy_altSigned_pair.1 h n rfl

/-- Every $\Pi_n^{\mathrm{inf}}$ formula ($n \in \mathbb{N}$) belongs to the cumulative
infinitary class `IsInfForall n` ($\forall_n$). -/
theorem isInfForall_of_isLevyPi {L : Language.{u, v}} {α : Type uα} {k n : ℕ}
    {φ : L.BoundedFormulaω α k} (h : φ.IsLevyPi (n : Ordinal.{0})) :
    IsInfForall n φ :=
  isLevy_altSigned_pair.2 h n rfl

end LevyToAlternation

/-! ### 2. Bridge Between `Descriptive.IsBoldfaceSigma0`/`Pi0` and
`TopologicalSpace.IsBorelSigma`/`Pi` -/

section BorelPointclassBridge

open TopologicalSpace

/-- On any topological space, every `Descriptive.IsBoldfaceSigma0 n` set ($1 \le n$) belongs to
`TopologicalSpace.IsBorelSigma (n : Ordinal.{0})`. -/
theorem isBorelSigma_of_isBoldfaceSigma0 {X : Type*} [TopologicalSpace X] :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {s : Set X}, Descriptive.IsBoldfaceSigma0 n s →
      TopologicalSpace.IsBorelSigma (n : Ordinal.{0}) s
  | 0, hn, _, _ => absurd hn (by omega)
  | 1, _, s, hs => by
    simpa only [Nat.cast_one] using
      TopologicalSpace.IsBorelSigma.isOpen (le_rfl : (1 : Ordinal.{0}) ≤ 1)
        (Descriptive.isBoldfaceSigma0_one_iff.mp hs)
  | k + 2, _, s, hs => by
    rcases hs with ⟨F, hF, rfl⟩
    refine .iUnion fun m ↦ ?_
    have hk := isBorelSigma_of_isBoldfaceSigma0 (by omega : 1 ≤ k + 1) (hF m)
    rw [← compl_compl (F m)]
    exact .compl_lt (by norm_cast; omega) (by norm_cast; omega) hk

/-- On any topological space, every `Descriptive.IsBoldfacePi0 n` set ($1 \le n$) belongs to
`TopologicalSpace.IsBorelPi (n : Ordinal.{0})`. -/
theorem isBorelPi_of_isBoldfacePi0 {X : Type*} [TopologicalSpace X] {n : ℕ} (hn : 1 ≤ n)
    {s : Set X} (hs : Descriptive.IsBoldfacePi0 n s) :
    TopologicalSpace.IsBorelPi (n : Ordinal.{0}) s :=
  TopologicalSpace.isBorelPi_iff.mpr (isBorelSigma_of_isBoldfaceSigma0 hn hs)

/-- At level `1`, `Descriptive.IsBoldfaceSigma0 1` coincides with `TopologicalSpace.IsBorelSigma 1`
on any topological space. -/
theorem isBoldfaceSigma0_one_iff_isBorelSigma_one {X : Type*} [TopologicalSpace X] {s : Set X} :
    Descriptive.IsBoldfaceSigma0 1 s ↔ TopologicalSpace.IsBorelSigma 1 s :=
  Descriptive.isBoldfaceSigma0_one_iff.trans TopologicalSpace.isBorelSigma_one_iff.symm

/-- At level `1`, `Descriptive.IsBoldfacePi0 1` coincides with `TopologicalSpace.IsBorelPi 1` on any
topological space. -/
theorem isBoldfacePi0_one_iff_isBorelPi_one {X : Type*} [TopologicalSpace X] {s : Set X} :
    Descriptive.IsBoldfacePi0 1 s ↔ TopologicalSpace.IsBorelPi 1 s :=
  Descriptive.isBoldfacePi0_one_iff.trans TopologicalSpace.isBorelPi_one_iff.symm

private theorem isBoldfaceSigma0_of_isBorelSigma_aux {X : Type*} [TopologicalSpace X]
    [PseudoMetrizableSpace X] {α : Ordinal.{0}} {s : Set X}
    (hs : TopologicalSpace.IsBorelSigma α s) :
    ∀ n : ℕ, 1 ≤ n → α ≤ (n : Ordinal.{0}) → Descriptive.IsBoldfaceSigma0 n s := by
  induction hs with
  | isOpen _ hU =>
    intro n hn _
    exact (Descriptive.isBoldfaceSigma0_one_iff.mpr hU).of_le hn
  | compl_lt hβ hβα _ ih =>
    intro n _ hαn
    obtain ⟨m, rfl⟩ := Ordinal.eq_natCast_of_le_natCast (hβα.le.trans hαn)
    have hm1 : 1 ≤ m := by exact_mod_cast hβ
    have hmn : m < n := by exact_mod_cast hβα.trans_le hαn
    exact (ih m hm1 le_rfl).isBoldfacePi0_compl.isBoldfaceSigma0_succ.of_le hmn
  | iUnion _ ih =>
    intro n hn hαn
    cases n with
    | zero => exact absurd hn (by omega)
    | succ k => exact Descriptive.IsBoldfaceSigma0.iUnion_nat fun m ↦ ih m (k + 1) hn hαn
  | mono hβα _ ih =>
    intro n hn hαn
    exact ih n hn (hβα.trans hαn)

/-- In any pseudometrizable topological space, `Descriptive.IsBoldfaceSigma0 n` agrees with
`TopologicalSpace.IsBorelSigma (n : Ordinal.{0})` for all positive finite levels `1 ≤ n`. -/
theorem isBoldfaceSigma0_iff_isBorelSigma {X : Type*} [TopologicalSpace X]
    [PseudoMetrizableSpace X] {n : ℕ} (hn : 1 ≤ n) {s : Set X} :
    Descriptive.IsBoldfaceSigma0 n s ↔ TopologicalSpace.IsBorelSigma (n : Ordinal.{0}) s :=
  ⟨isBorelSigma_of_isBoldfaceSigma0 hn,
    fun h ↦ isBoldfaceSigma0_of_isBorelSigma_aux h n hn le_rfl⟩

/-- In any pseudometrizable topological space, `Descriptive.IsBoldfacePi0 n` agrees with
`TopologicalSpace.IsBorelPi (n : Ordinal.{0})` for all positive finite levels `1 ≤ n`. -/
theorem isBoldfacePi0_iff_isBorelPi {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
    {n : ℕ} (hn : 1 ≤ n) {s : Set X} :
    Descriptive.IsBoldfacePi0 n s ↔ TopologicalSpace.IsBorelPi (n : Ordinal.{0}) s :=
  ⟨isBorelPi_of_isBoldfacePi0 hn,
    fun h ↦ isBoldfaceSigma0_of_isBorelSigma_aux h n hn le_rfl⟩

end BorelPointclassBridge

/-! ### 3. Full Remark 4.2 Equivalence (`1 ≤ n` and `n = 0`) -/

section VaughtRemarkEquiv

open TauCeti
open TauCeti.RelationalConfiguration
open scoped Ordinal

private theorem sentenceInf_entails_sentence_of_nat_agree {L : Language.{u, v}}
    {χ : L.Sentenceω} {σ : L.Sentence}
    (hagree : ∀ [L.Structure ℕ], SentenceInf.Realize χ ℕ → ℕ ⊨ σ)
    (M : Type w) [L.Structure M] [Infinite M] (hχM : SentenceInf.Realize χ M) :
    M ⊨ σ := by
  by_contra hσM
  let T₀ : L.Theoryω := insert χ (insert (∼σ).toOmega (BoundedFormula.toOmega '' L.infiniteTheory))
  have hT₀_count : T₀.Countable :=
    (((Set.countable_range _).image _).insert _).insert _
  have hT₀M : T₀.Model M := by
    refine Theoryω.model_insert_iff.2 ⟨hχM, Theoryω.model_insert_iff.2 ⟨?_, ?_⟩⟩
    · exact (Sentence.realize_toInf (∼σ) M).2 ((Sentence.realize_not M).2 hσM)
    · exact Theoryω.model_image_toOmega_iff.2 L.model_infiniteTheory
  obtain ⟨N, sN, hNc, hNne, hNT₀⟩ := Theoryω.Model.exists_countable_model.{u, v, w, 0}
    hT₀_count hT₀M
  rw [Theoryω.model_insert_iff, Theoryω.model_insert_iff,
    Theoryω.model_image_toOmega_iff] at hNT₀
  have hNinf : Infinite N := (L.model_infiniteTheory_iff).1 hNT₀.2.2
  let _ : Encodable N := @Encodable.ofCountable N hNc
  let _ : Denumerable N := Denumerable.ofEncodableOfInfinite N
  let e : N ≃ ℕ := Denumerable.eqv N
  let _ : L.Structure ℕ := e.inducedStructure
  have hχNat : SentenceInf.Realize χ ℕ :=
    (StrongHomClass.realize_sentenceInf e.inducedStructureEquiv χ).1 hNT₀.1
  have hσNat : ¬ ℕ ⊨ σ := fun h ↦
    (Sentence.realize_not N).1 ((Sentence.realize_toInf (∼σ) N).1 hNT₀.2.1)
      ((StrongHomClass.realize_sentence e.inducedStructureEquiv σ).2 h)
  exact hσNat (hagree hχNat)

private theorem sentence_entails_sentenceInf_of_nat_agree {L : Language.{u, v}}
    {σ : L.Sentence} {χ : L.Sentenceω}
    (hagree : ∀ [L.Structure ℕ], ℕ ⊨ σ → SentenceInf.Realize χ ℕ)
    (M : Type w) [L.Structure M] [Infinite M] (hσM : M ⊨ σ) :
    SentenceInf.Realize χ M := by
  by_contra hχM
  let T₀ : L.Theoryω := insert χ.not (insert σ.toOmega (BoundedFormula.toOmega '' L.infiniteTheory))
  have hT₀_count : T₀.Countable :=
    (((Set.countable_range _).image _).insert _).insert _
  have hT₀M : T₀.Model M := by
    refine Theoryω.model_insert_iff.2 ⟨SentenceInf.realize_not.2 hχM,
      Theoryω.model_insert_iff.2 ⟨(Sentence.realize_toInf σ M).2 hσM, ?_⟩⟩
    exact Theoryω.model_image_toOmega_iff.2 L.model_infiniteTheory
  obtain ⟨N, sN, hNc, hNne, hNT₀⟩ := Theoryω.Model.exists_countable_model.{u, v, w, 0}
    hT₀_count hT₀M
  rw [Theoryω.model_insert_iff, Theoryω.model_insert_iff,
    Theoryω.model_image_toOmega_iff] at hNT₀
  have hNinf : Infinite N := (L.model_infiniteTheory_iff).1 hNT₀.2.2
  let _ : Encodable N := @Encodable.ofCountable N hNc
  let _ : Denumerable N := Denumerable.ofEncodableOfInfinite N
  let e : N ≃ ℕ := Denumerable.eqv N
  let _ : L.Structure ℕ := e.inducedStructure
  have hσNat : ℕ ⊨ σ :=
    (StrongHomClass.realize_sentence e.inducedStructureEquiv σ).1
      ((Sentence.realize_toInf σ N).1 hNT₀.2.1)
  have hχNat : ¬ SentenceInf.Realize χ ℕ := fun h ↦
    SentenceInf.realize_not.1 hNT₀.1
      ((StrongHomClass.realize_sentenceInf e.inducedStructureEquiv χ).2 h)
  exact hχNat (hagree hσNat)

private theorem realize_sentenceInf_iff_of_nat_equiv {L : Language.{u, v}}
    {ψ : L.Sentenceω} {φ : L.Sentence}
    (hagree : ∀ [L.Structure ℕ], (ℕ ⊨ φ ↔ SentenceInf.Realize ψ ℕ))
    (M : Type w) [L.Structure M] [Infinite M] :
    SentenceInf.Realize ψ M ↔ M ⊨ φ :=
  ⟨sentenceInf_entails_sentence_of_nat_agree (fun h ↦ (hagree).2 h) M,
   sentence_entails_sentenceInf_of_nat_agree (fun h ↦ (hagree).1 h) M⟩

private theorem nat_equiv_of_infinite_equiv {L : Language.{u, v}} {φ θ : L.Sentence}
    (hinf : ∀ (M : Type w) [L.Structure M] [Infinite M], (M ⊨ φ ↔ M ⊨ θ)) :
    ∀ [L.Structure ℕ], (ℕ ⊨ φ ↔ ℕ ⊨ θ) := by
  intro _
  let e : ℕ ≃ ULift.{w} ℕ := Equiv.ulift.symm
  let _ : L.Structure (ULift.{w} ℕ) := e.inducedStructure
  let eqv : ℕ ≃[L] ULift.{w} ℕ := e.inducedStructureEquiv
  have h1 : ℕ ⊨ φ ↔ ULift.{w} ℕ ⊨ φ := StrongHomClass.realize_sentence eqv φ
  have h2 : ℕ ⊨ θ ↔ ULift.{w} ℕ ⊨ θ := StrongHomClass.realize_sentence eqv θ
  exact h1.trans ((hinf (ULift.{w} ℕ)).trans h2.symm)

private theorem infinite_equiv_of_iff_infiniteTheory {L : Language.{u, v}} {φ θ : L.Sentence}
    (hiff : φ ⇔[L.infiniteTheory] θ)
    (M : Type w) [L.Structure M] [Infinite M] :
    M ⊨ φ ↔ M ⊨ θ := by
  have _ : Nonempty M := inferInstance
  have _ : M ⊨ L.infiniteTheory := L.model_infiniteTheory
  exact hiff.models_sentence_iff

/-- **Remark 4.2 ($\boldsymbol{\Sigma}^0_n$ / `L.infiniteTheory` form)**: over a countable
relational language `L`, for every finitary sentence `φ` and `1 ≤ n`, `φ` is equivalent modulo
`L.infiniteTheory` to a finitary $\exists_n$ sentence if and only if `modelsOf (V := ℕ) φ.toOmega`
belongs to $\boldsymbol{\Sigma}^0_n$. -/
theorem remark_vaught_finitary_exists_iff_infiniteTheory {L : Language.{u, v}}
    [L.IsRelational] [∀ k, Countable (L.Relations k)] {n : ℕ} (hn : 1 ≤ n)
    {φ : L.Sentence} :
    (∃ θ : L.Sentence, IsFinitaryExists n θ ∧ (φ ⇔[L.infiniteTheory] θ)) ↔
      Descriptive.IsBoldfaceSigma0 n (modelsOf (V := ℕ) φ.toOmega) := by
  constructor
  · rintro ⟨θ, hθ, hiff⟩
    exact isBoldfaceSigma0_modelsOf_of_isFinitaryExists
      ⟨θ, hθ, fun [L.Structure ℕ] ↦ infinite_equiv_of_iff_infiniteTheory.{u, v, 0} hiff ℕ⟩
  · intro hB
    have hBorel : TopologicalSpace.IsBorelSigma (n : Ordinal.{0}) (modelsOf (V := ℕ) φ.toOmega) :=
      (isBoldfaceSigma0_iff_isBorelSigma hn).1 hB
    have h1n : (1 : Ordinal.{0}) ≤ (n : Ordinal.{0}) := by exact_mod_cast hn
    have hnω : (n : Ordinal.{0}) < ω₁ :=
      (Ordinal.natCast_lt_omega0 n).trans Ordinal.omega0_lt_omega_one
    obtain ⟨ψ, hψ_levy, hmodels⟩ :=
      (isomorphismInvariant_and_isBorelSigma_iff_exists_isLevySigma_modelsOf h1n hnω).1
        ⟨PaperLib.RelationalConfiguration.isomorphismInvariant_modelsOf φ.toOmega, hBorel⟩
    have hψ_ex : IsInfExists n ψ := isInfExists_of_isLevySigma hψ_levy
    have hnat : ∀ [L.Structure ℕ], (ℕ ⊨ φ ↔ SentenceInf.Realize ψ ℕ) := by
      intro sN
      let c := @ofStructure L ℕ sN
      have hmem : c ∈ modelsOf (V := ℕ) φ.toOmega ↔ c ∈ modelsOf (V := ℕ) ψ := by rw [hmodels]
      have hts : c.toStructure = sN := toStructure_ofStructure sN
      rw [mem_modelsOf, mem_modelsOf, hts] at hmem
      simpa only [Sentence.realize_toInf] using hmem
    have heq : ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ L.infiniteTheory →
        ∀ xs : Fin 0 → M, ψ.Realize Empty.elim xs ↔ BoundedFormula.Realize φ Empty.elim xs := by
      intro M _ _ hMinf xs
      have _ : Infinite M := (L.model_infiniteTheory_iff).1 hMinf
      rw [Subsingleton.elim xs default, ← FormulaInf.realize_def, ← SentenceInf.realize_def,
        Subsingleton.elim (Empty.elim : Empty → M) default]
      exact realize_sentenceInf_iff_of_nat_equiv hnat M
    obtain ⟨θ, hθ, hiff, _⟩ := theorem_interpolation_exists hψ_ex heq
    exact ⟨θ, hθ, hiff⟩

/-- **Remark 4.2 ($\boldsymbol{\Sigma}^0_n$ / infinite-models form)**: over a countable relational
language `L`, for every finitary sentence `φ` and `1 ≤ n`, `φ` is equivalent over all infinite
`L`-structures in universe `w` to a finitary $\exists_n$ sentence if and only if
`modelsOf (V := ℕ) φ.toOmega` belongs to $\boldsymbol{\Sigma}^0_n$. -/
theorem remark_vaught_finitary_exists_iff {L : Language.{u, v}} [L.IsRelational]
    [∀ k, Countable (L.Relations k)] {n : ℕ} (hn : 1 ≤ n) {φ : L.Sentence} :
    (∃ θ : L.Sentence, IsFinitaryExists n θ ∧
        ∀ (M : Type w) [L.Structure M] [Infinite M], (M ⊨ φ ↔ M ⊨ θ)) ↔
      Descriptive.IsBoldfaceSigma0 n (modelsOf (V := ℕ) φ.toOmega) :=
  ⟨fun ⟨θ, hθ, hinf⟩ ↦ isBoldfaceSigma0_modelsOf_of_isFinitaryExists
      ⟨θ, hθ, nat_equiv_of_infinite_equiv hinf⟩,
   fun hB ↦
      let ⟨θ, hθ, hiff⟩ := (remark_vaught_finitary_exists_iff_infiniteTheory hn).2 hB
      ⟨θ, hθ, infinite_equiv_of_iff_infiniteTheory hiff⟩⟩

/-- **Remark 4.2 ($\boldsymbol{\Sigma}^0_n$ / `ℕ`-models form)**: over a countable relational
language `L`, for every finitary sentence `φ` and `1 ≤ n`, `φ` is equivalent on all `L`-structures
on `ℕ` to a finitary $\exists_n$ sentence if and only if `modelsOf (V := ℕ) φ.toOmega` belongs to
$\boldsymbol{\Sigma}^0_n$. -/
theorem remark_vaught_finitary_exists_iff_nat {L : Language.{u, v}} [L.IsRelational]
    [∀ k, Countable (L.Relations k)] {n : ℕ} (hn : 1 ≤ n) {φ : L.Sentence} :
    (∃ θ : L.Sentence, IsFinitaryExists n θ ∧ ∀ [L.Structure ℕ], (ℕ ⊨ φ ↔ ℕ ⊨ θ)) ↔
      Descriptive.IsBoldfaceSigma0 n (modelsOf (V := ℕ) φ.toOmega) :=
  ⟨isBoldfaceSigma0_modelsOf_of_isFinitaryExists, fun hB ↦
    let ⟨θ, hθ, hinf⟩ := (remark_vaught_finitary_exists_iff.{u, v, 0} hn).2 hB
    ⟨θ, hθ, fun [L.Structure ℕ] ↦ hinf ℕ⟩⟩

private theorem modelsOf_toOmega_not {L : Language.{u, v}} [L.IsRelational] (φ : L.Sentence) :
    modelsOf (V := ℕ) (∼φ).toOmega = (modelsOf (V := ℕ) φ.toOmega)ᶜ := by
  have hnot : ((∼φ).toOmega : L.Sentenceω) = φ.toOmega.not := by
    change (FirstOrder.Language.BoundedFormula.not φ).toInf = BoundedFormulaInf.not φ.toInf
    exact BoundedFormula.toInf_not φ
  rw [hnot, modelsOf_not]

/-- **Remark 4.2 ($\boldsymbol{\Pi}^0_n$ / `L.infiniteTheory` form)**: over a countable relational
language `L`, for every finitary sentence `φ` and `1 ≤ n`, `φ` is equivalent modulo
`L.infiniteTheory` to a finitary $\forall_n$ sentence if and only if `modelsOf (V := ℕ) φ.toOmega`
belongs to $\boldsymbol{\Pi}^0_n$. -/
theorem remark_vaught_finitary_forall_iff_infiniteTheory {L : Language.{u, v}} [L.IsRelational]
    [∀ k, Countable (L.Relations k)] {n : ℕ} (hn : 1 ≤ n) {φ : L.Sentence} :
    (∃ θ : L.Sentence, IsFinitaryForall n θ ∧ (φ ⇔[L.infiniteTheory] θ)) ↔
      Descriptive.IsBoldfacePi0 n (modelsOf (V := ℕ) φ.toOmega) := by
  rw [Descriptive.isBoldfacePi0_iff, ← modelsOf_toOmega_not φ,
    ← remark_vaught_finitary_exists_iff_infiniteTheory hn]
  refine ⟨fun ⟨θ, hθ, hiff⟩ ↦ ⟨∼θ, by simpa using hθ, hiff.not⟩,
    fun ⟨θ₀, hθ₀, hiff⟩ ↦ ⟨∼θ₀, by simpa using hθ₀, ?_⟩⟩
  exact (BoundedFormula.iff_not_not (T := L.infiniteTheory) φ).trans hiff.not

/-- **Remark 4.2 ($\boldsymbol{\Pi}^0_n$ / infinite-models form)**: over a countable relational
language `L`, for every finitary sentence `φ` and `1 ≤ n`, `φ` is equivalent over all infinite
`L`-structures in universe `w` to a finitary $\forall_n$ sentence if and only if
`modelsOf (V := ℕ) φ.toOmega` belongs to $\boldsymbol{\Pi}^0_n$. -/
theorem remark_vaught_finitary_forall_iff {L : Language.{u, v}} [L.IsRelational]
    [∀ k, Countable (L.Relations k)] {n : ℕ} (hn : 1 ≤ n) {φ : L.Sentence} :
    (∃ θ : L.Sentence, IsFinitaryForall n θ ∧
        ∀ (M : Type w) [L.Structure M] [Infinite M], (M ⊨ φ ↔ M ⊨ θ)) ↔
      Descriptive.IsBoldfacePi0 n (modelsOf (V := ℕ) φ.toOmega) :=
  ⟨fun ⟨θ, hθ, hinf⟩ ↦ isBoldfacePi0_modelsOf_of_isFinitaryForall
      ⟨θ, hθ, nat_equiv_of_infinite_equiv hinf⟩,
   fun hB ↦
      let ⟨θ, hθ, hiff⟩ := (remark_vaught_finitary_forall_iff_infiniteTheory hn).2 hB
      ⟨θ, hθ, infinite_equiv_of_iff_infiniteTheory hiff⟩⟩

/-- **Remark 4.2 ($\boldsymbol{\Pi}^0_n$ / `ℕ`-models form)**: over a countable relational
language `L`, for every finitary sentence `φ` and `1 ≤ n`, `φ` is equivalent on all `L`-structures
on `ℕ` to a finitary $\forall_n$ sentence if and only if `modelsOf (V := ℕ) φ.toOmega` belongs to
$\boldsymbol{\Pi}^0_n$. -/
theorem remark_vaught_finitary_forall_iff_nat {L : Language.{u, v}} [L.IsRelational]
    [∀ k, Countable (L.Relations k)] {n : ℕ} (hn : 1 ≤ n) {φ : L.Sentence} :
    (∃ θ : L.Sentence, IsFinitaryForall n θ ∧ ∀ [L.Structure ℕ], (ℕ ⊨ φ ↔ ℕ ⊨ θ)) ↔
      Descriptive.IsBoldfacePi0 n (modelsOf (V := ℕ) φ.toOmega) :=
  ⟨isBoldfacePi0_modelsOf_of_isFinitaryForall, fun hB ↦
    let ⟨θ, hθ, hinf⟩ := (remark_vaught_finitary_forall_iff.{u, v, 0} hn).2 hB
    ⟨θ, hθ, fun [L.Structure ℕ] ↦ hinf ℕ⟩⟩

/-! #### Quantifier-free (`n = 0`) clopen characterization -/

private def swapBlocksPerm (M : ℕ) : Equiv.Perm ℕ where
  toFun x := if x < M then x + M else if x < 2 * M then x - M else x
  invFun x := if x < M then x + M else if x < 2 * M then x - M else x
  left_inv x := by dsimp only; split_ifs <;> omega
  right_inv x := by dsimp only; split_ifs <;> omega

private theorem swapBlocksPerm_symm (M : ℕ) : (swapBlocksPerm M).symm = swapBlocksPerm M := rfl

private theorem swapBlocksPerm_ge {M x : ℕ} (hx : x < M) : M ≤ swapBlocksPerm M x := by
  change M ≤ if x < M then x + M else _
  split_ifs
  omega

private theorem atom_lt_of_map_val_eq {L : Language.{u, v}} [L.IsRelational] {N k : ℕ}
    {R : L.Relations k} {t : Fin k → ℕ} {y : Atom L (Fin N)}
    (hy : y.map Fin.val = atom R t) : ∀ i : Fin k, t i < N := by
  classical
  let S : L.Structure ℕ := ⟨fun f ↦ isEmptyElim f, fun {_} _ x ↦ ∀ i, x i < N⟩
  let c : TauCeti.RelationalConfiguration L ℕ := @ofStructure L ℕ S
  induction y using Atom.induction_atom with
  | h R' t' =>
    rw [Atom.map_atom] at hy
    have hval : c.eval (atom R' (Fin.val ∘ t')) = true ↔ c.eval (atom R t) = true :=
      congrArg (fun a ↦ c.eval a = true) hy |>.to_iff
    simp only [c, @eval_ofStructure L ℕ S, decide_eq_true_eq] at hval
    exact hval.1 fun i ↦ (t' i).2

private theorem clopen_invariant_depends_on_nullary {L : Language.{u, v}} [L.IsRelational]
    {S : Set (TauCeti.RelationalConfiguration L ℕ)} (hinv : IsomorphismInvariant S)
    (hS : IsClopen S) {c₀ c₁ : TauCeti.RelationalConfiguration L ℕ}
    (h0 : ∀ R : L.Relations 0, c₀.eval (atom R finZeroElim) = c₁.eval (atom R finZeroElim)) :
    c₀ ∈ S ↔ c₁ ∈ S := by
  classical
  suffices H : ∀ ⦃a b : TauCeti.RelationalConfiguration L ℕ⦄,
      (∀ R : L.Relations 0, a.eval (atom R finZeroElim) = b.eval (atom R finZeroElim)) →
      a ∈ S → b ∈ S from
    ⟨H h0, H (fun R ↦ (h0 R).symm)⟩
  intro a b hab ha
  by_contra hb
  obtain ⟨I₀, u₀, hu₀, hsub₀⟩ := isOpen_pi_iff.mp hS.isOpen a ha
  obtain ⟨I₁, u₁, hu₁, hsub₁⟩ := isOpen_pi_iff.mp hS.isClosed.isOpen_compl b hb
  obtain ⟨N₀, hN₀⟩ := Atom.exists_forall_map_val I₀
  obtain ⟨N₁, hN₁⟩ := Atom.exists_forall_map_val I₁
  let M := max N₀ N₁
  let σ := swapBlocksPerm M
  let d : TauCeti.RelationalConfiguration L ℕ :=
    mk fun x ↦ if x ∈ I₀ then a.eval x else (σ • b).eval x
  have hdS : d ∈ S := by
    refine hsub₀ fun x hx ↦ ?_
    have hxI : x ∈ I₀ := Finset.mem_coe.1 hx
    rw [Set.mem_ofPred_eq, ← eval_def d x, eval_mk]
    split_ifs
    rw [eval_def a x]
    exact (hu₀ x hxI).2
  have hσd_eq : ∀ x ∈ I₁, (σ • d).eval x = b.eval x := by
    intro x hx
    rw [eval_perm_smul, swapBlocksPerm_symm]
    change d.eval (x.map σ) = b.eval x
    rw [eval_mk]
    by_cases hx0 : x.map σ ∈ I₀
    · split_ifs
      induction x using Atom.induction_atom with
      | h R t =>
        rename_i k
        cases k with
        | zero =>
          have ht0 : t = finZeroElim := Subsingleton.elim t finZeroElim
          rw [Atom.map_atom]
          have hcomp : (⇑σ ∘ t) = finZeroElim := Subsingleton.elim _ finZeroElim
          rw [hcomp, ht0]
          exact hab R
        | succ k' =>
          obtain ⟨y₀, hy₀⟩ := hN₀ _ hx0
          obtain ⟨y₁, hy₁⟩ := hN₁ _ hx
          rw [Atom.map_atom] at hy₀
          have hlt0 : σ (t 0) < N₀ := atom_lt_of_map_val_eq hy₀ 0
          have hlt1 : t 0 < N₁ := atom_lt_of_map_val_eq hy₁ 0
          exact absurd (swapBlocksPerm_ge (hlt1.trans_le (le_max_right N₀ N₁)))
            (not_le_of_gt (hlt0.trans_le (le_max_left N₀ N₁)))
    · split_ifs
      rw [eval_perm_smul, swapBlocksPerm_symm, ← Atom.map_comp]
      have hid : (σ ∘ σ) = id := funext σ.left_inv
      rw [hid, Atom.map_id]
  have hσd_notS : σ • d ∈ Sᶜ := by
    refine hsub₁ fun x hx ↦ ?_
    have hxI : x ∈ I₁ := Finset.mem_coe.1 hx
    rw [Set.mem_ofPred_eq, ← eval_def (σ • d) x, hσd_eq x hxI, eval_def b x]
    exact (hu₁ x hxI).2
  exact hσd_notS ((hinv.mem_iff (isoSetoid_perm_smul σ d)).1 hdS)

/-- **Remark 4.2 ($n = 0$ clopen / quantifier-free form)**: over any relational language `L`
(not necessarily countable), a finitary sentence `φ` is equivalent over all infinite
`L`-structures in universe `w` to a finitary quantifier-free sentence if and only if
`modelsOf (V := ℕ) φ.toOmega` is clopen (`Descriptive.IsBoldfaceSigma0 0`). -/
theorem remark_vaught_finitary_qf_iff {L : Language.{u, v}} [L.IsRelational] {φ : L.Sentence} :
    (∃ θ : L.Sentence, θ.IsQF ∧
        ∀ (M : Type w) [L.Structure M] [Infinite M], (M ⊨ φ ↔ M ⊨ θ)) ↔
      IsClopen (modelsOf (V := ℕ) φ.toOmega) := by
  classical
  constructor
  · rintro ⟨θ, hθ, hinf⟩
    exact Descriptive.isBoldfaceSigma0_zero_iff.1
      (isBoldfaceSigma0_modelsOf_of_isFinitaryExists
        ⟨θ, (finitaryAltSigned_zero_iff_isQF false θ).2 hθ, nat_equiv_of_infinite_equiv hinf⟩)
  · intro hS
    let π : TauCeti.RelationalConfiguration L ℕ → (L.Relations 0 → Bool) :=
      fun c R ↦ c.eval (atom R finZeroElim)
    let Sfn : (L.Relations 0 → Bool) → L.Structure ℕ := fun g ↦
      ⟨fun f ↦ isEmptyElim f, fun {k} R _ ↦
        match k, R with
        | 0, R => g R = true
        | _ + 1, _ => False⟩
    let ι : (L.Relations 0 → Bool) → TauCeti.RelationalConfiguration L ℕ :=
      fun g ↦ @ofStructure L ℕ (Sfn g)
    have hι_cont : Continuous ι := continuous_iff.2 fun a ↦ by
      induction a using Atom.induction_atom with
      | h R x =>
        rename_i k
        cases k with
        | zero =>
          have heq : (fun g : L.Relations 0 → Bool ↦ (ι g).eval (atom R x)) = fun g ↦ g R := by
            ext g
            rw [Bool.eq_iff_iff, @eval_ofStructure L ℕ (Sfn g), decide_eq_true_eq]
            rfl
          rw [heq]
          exact continuous_apply R (A := fun _ ↦ Bool)
        | succ k' =>
          have heq : (fun g : L.Relations 0 → Bool ↦ (ι g).eval (atom R x)) = fun _ ↦ false := by
            ext g
            simp only [ι, @eval_ofStructure L ℕ (Sfn g)]
            exact decide_eq_false (by exact id : ¬ @Structure.RelMap L ℕ (Sfn g) (k' + 1) R x)
          rw [heq]
          exact continuous_const
    let T : Set (L.Relations 0 → Bool) := ι ⁻¹' modelsOf (V := ℕ) φ.toOmega
    have hT_open : IsOpen T := hS.isOpen.preimage hι_cont
    have hT_closed : IsClosed T := hS.isClosed.preimage hι_cont
    have hmem_iff : ∀ c : TauCeti.RelationalConfiguration L ℕ,
        c ∈ modelsOf (V := ℕ) φ.toOmega ↔ π c ∈ T := fun c ↦ by
      refine clopen_invariant_depends_on_nullary
        (PaperLib.RelationalConfiguration.isomorphismInvariant_modelsOf φ.toOmega) hS fun R ↦ ?_
      rw [Bool.eq_iff_iff, @eval_ofStructure L ℕ (Sfn (π c)), decide_eq_true_eq]
      rfl
    have hcover : ∀ g : T, ∃ J : Finset (L.Relations 0),
        {h : L.Relations 0 → Bool | ∀ R ∈ J, h R = g.1 R} ⊆ T ∧
          IsOpen {h : L.Relations 0 → Bool | ∀ R ∈ J, h R = g.1 R} := by
      intro ⟨g, hg⟩
      obtain ⟨J, u, hu, hsub⟩ := isOpen_pi_iff.mp hT_open g hg
      refine ⟨J, fun h hh ↦ hsub fun R hR ↦ ?_, ?_⟩
      · rw [hh R (Finset.mem_coe.1 hR)]
        exact (hu R (Finset.mem_coe.1 hR)).2
      · have heq : {h : L.Relations 0 → Bool | ∀ R ∈ J, h R = g R} =
            ⋂ R ∈ J, (fun h : L.Relations 0 → Bool ↦ h R) ⁻¹' {g R} := by
          ext h; simp
        rw [heq]
        exact isOpen_biInter_finset fun R _ ↦
          (isOpen_discrete {g R}).preimage (continuous_apply R (A := fun _ ↦ Bool))
    choose J hJ_sub hJ_open using hcover
    obtain ⟨G, hG_cov⟩ := hT_closed.isCompact.elim_finite_subcover
      (fun g : T ↦ {h | ∀ R ∈ J g, h R = g.1 R}) (fun g ↦ hJ_open g)
      (fun g hg ↦ Set.mem_iUnion.2 ⟨⟨g, hg⟩, fun R _ ↦ rfl⟩)
    let lit : T → L.Relations 0 → L.Sentence := fun g R ↦
      if g.1 R then BoundedFormula.rel R finZeroElim
      else (BoundedFormula.rel R finZeroElim).not
    let clause : T → L.Sentence := fun g ↦
      (J g).toList.foldr (fun R acc ↦ lit g R ⊓ acc) ⊤
    have hclause_qf : ∀ g : T, (clause g).IsQF := fun g ↦ by
      dsimp only [clause, lit]
      induction (J g).toList with
      | nil => exact BoundedFormula.IsQF.top
      | cons R l ih =>
        refine BoundedFormula.IsQF.inf ?_ ih
        split_ifs
        · exact (BoundedFormula.IsAtomic.rel R finZeroElim).isQF
        · exact (BoundedFormula.IsAtomic.rel R finZeroElim).isQF.not
    have hclause_real : ∀ (g : T) [L.Structure ℕ],
        ℕ ⊨ clause g ↔
          ∀ R ∈ J g, Structure.RelMap R (finZeroElim : Fin 0 → ℕ) ↔ g.1 R = true := by
      intro g _
      have hfold : ∀ l : List (L.Relations 0),
          (ℕ ⊨ l.foldr (fun R acc ↦ lit g R ⊓ acc) ⊤) ↔ ∀ R ∈ l, ℕ ⊨ lit g R := by
        intro l
        induction l with
        | nil => simp [Sentence.Realize, Formula.Realize]
        | cons R l ih =>
          rw [List.foldr_cons]
          simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf,
            List.mem_cons, forall_eq_or_imp]
          exact and_congr_right fun _ ↦ ih
      change (ℕ ⊨ (J g).toList.foldr (fun R acc ↦ lit g R ⊓ acc) ⊤) ↔ _
      rw [hfold ((J g).toList)]
      simp only [Finset.mem_toList]
      refine forall₂_congr fun R _ ↦ ?_
      dsimp only [lit]
      cases hgr : g.1 R
      · simp only [Bool.false_eq_true, ↓reduceIte, Sentence.Realize, Formula.Realize,
          BoundedFormula.realize_not, iff_false]
        exact Iff.of_eq (congrArg (fun f ↦ ¬ Structure.RelMap R f) (Subsingleton.elim _ _))
      · simp only [↓reduceIte, Sentence.Realize, Formula.Realize, iff_true]
        exact Iff.of_eq (congrArg (Structure.RelMap R) (Subsingleton.elim _ _))
    let θ : L.Sentence := G.toList.foldr (fun g acc ↦ clause g ⊔ acc) ⊥
    have hθ_qf : θ.IsQF := by
      dsimp only [θ]
      induction G.toList with
      | nil => exact BoundedFormula.isQF_bot
      | cons g l ih => exact (hclause_qf g).sup ih
    have hθ_real : ∀ [L.Structure ℕ],
        ℕ ⊨ θ ↔
          ∃ g ∈ G, ∀ R ∈ J g, Structure.RelMap R (finZeroElim : Fin 0 → ℕ) ↔ g.1 R = true := by
      intro _
      have hfold : ∀ l : List T,
          (ℕ ⊨ l.foldr (fun g acc ↦ clause g ⊔ acc) ⊥) ↔ ∃ g ∈ l, ℕ ⊨ clause g := by
        intro l
        induction l with
        | nil => simp [Sentence.Realize, Formula.Realize]
        | cons g l ih =>
          rw [List.foldr_cons]
          simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_sup,
            List.mem_cons, exists_eq_or_imp]
          exact or_congr_right ih
      change (ℕ ⊨ G.toList.foldr (fun g acc ↦ clause g ⊔ acc) ⊥) ↔ _
      rw [hfold G.toList]
      simp only [Finset.mem_toList]
      exact exists_congr fun g ↦ and_congr_right fun _ ↦ hclause_real g
    have hnat : ∀ [L.Structure ℕ], (ℕ ⊨ φ ↔ ℕ ⊨ θ) := by
      intro sN
      let c := @ofStructure L ℕ sN
      have hts : c.toStructure = sN := toStructure_ofStructure sN
      have hφc : ℕ ⊨ φ ↔ c ∈ modelsOf (V := ℕ) φ.toOmega := by
        rw [mem_modelsOf, hts, Sentence.realize_toInf]
      rw [hφc, hmem_iff c, hθ_real]
      have hπc : ∀ R : L.Relations 0, π c R = true ↔ Structure.RelMap R finZeroElim := fun R ↦ by
        simp only [π, c, eval_ofStructure, decide_eq_true_eq]
        exact Iff.of_eq (congrArg (Structure.RelMap R) (Subsingleton.elim _ _))
      constructor
      · intro hcT
        obtain ⟨g, hgG, hg_mem⟩ := Set.mem_iUnion₂.1 (hG_cov hcT)
        refine ⟨g, hgG, fun R hR ↦ ?_⟩
        rw [← hπc R, hg_mem R hR]
      · rintro ⟨g, hgG, hR⟩
        refine hJ_sub g fun R hRJ ↦ ?_
        exact Bool.eq_iff_iff.2 ((hπc R).trans (hR R hRJ))
    refine ⟨θ, hθ_qf, fun M _ _ ↦ ?_⟩
    rw [← Sentence.realize_toInf φ M]
    exact realize_sentenceInf_iff_of_nat_equiv (ψ := φ.toOmega) (φ := θ)
      (fun {sN} ↦ by simp [Sentence.realize_toInf, (@hnat sN).symm]) M

/-- Full finite-level Remark 4.2 ($\boldsymbol{\Sigma}^0_n$) for every `n : ℕ`
(including `n = 0`). -/
theorem remark_vaught_finitary_exists_iff_all {L : Language.{u, v}} [L.IsRelational]
    [∀ k, Countable (L.Relations k)] {n : ℕ} {φ : L.Sentence} :
    (∃ θ : L.Sentence, IsFinitaryExists n θ ∧
        ∀ (M : Type w) [L.Structure M] [Infinite M], (M ⊨ φ ↔ M ⊨ θ)) ↔
      Descriptive.IsBoldfaceSigma0 n (modelsOf (V := ℕ) φ.toOmega) := by
  cases n with
  | zero =>
    simpa [finitaryAltSigned_zero_iff_isQF, Descriptive.isBoldfaceSigma0_zero_iff] using
      remark_vaught_finitary_qf_iff
  | succ k => exact remark_vaught_finitary_exists_iff (Nat.succ_pos k)

/-- Full finite-level Remark 4.2 ($\boldsymbol{\Pi}^0_n$) for every `n : ℕ` (including `n = 0`). -/
theorem remark_vaught_finitary_forall_iff_all {L : Language.{u, v}} [L.IsRelational]
    [∀ k, Countable (L.Relations k)] {n : ℕ} {φ : L.Sentence} :
    (∃ θ : L.Sentence, IsFinitaryForall n θ ∧
        ∀ (M : Type w) [L.Structure M] [Infinite M], (M ⊨ φ ↔ M ⊨ θ)) ↔
      Descriptive.IsBoldfacePi0 n (modelsOf (V := ℕ) φ.toOmega) := by
  cases n with
  | zero =>
    simpa [finitaryAltSigned_zero_iff_isQF, Descriptive.isBoldfacePi0_zero_iff] using
      remark_vaught_finitary_qf_iff
  | succ k => exact remark_vaught_finitary_forall_iff (Nat.succ_pos k)

end VaughtRemarkEquiv

/-! ### 4. Sharpness: Restriction to Infinite / `ℕ`-Structures Is Necessary -/

section Sharpness

open TauCeti.RelationalConfiguration

/-- Over any relational language `L`, the sentence `Sentence.cardGe L 2` ($\exists x\,\exists y,\,
x \ne y$) holds in every configuration on `ℕ`, so its model class is `Set.univ` (hence clopen and
$\boldsymbol{\Pi}^0_1$), and it is equivalent to `⊤` (`IsFinitaryForall 1 ⊤`) on all infinite
structures. -/
theorem cardGe_two_modelsOf_eq_univ {L : Language.{u, v}} [L.IsRelational] :
    modelsOf (V := ℕ) (Sentence.cardGe L 2).toOmega = Set.univ ∧
      Descriptive.IsBoldfacePi0 1 (modelsOf (V := ℕ) (Sentence.cardGe L 2).toOmega) ∧
      ∃ θ : L.Sentence, IsFinitaryForall 1 θ ∧
        ∀ (M : Type w) [L.Structure M] [Infinite M], (M ⊨ Sentence.cardGe L 2 ↔ M ⊨ θ) := by
  refine ⟨?_, ?_, ⊤, by simp, fun M _ _ ↦ ?_⟩
  · ext c
    simp only [mem_modelsOf, Sentence.realize_toInf, Sentence.realize_cardGe, Set.mem_univ,
      iff_true]
    exact le_trans (by norm_num) (Cardinal.infinite_iff.1 (inferInstance : Infinite ℕ))
  · have huniv : modelsOf (V := ℕ) (Sentence.cardGe L 2).toOmega = Set.univ := by
      ext c
      simp only [mem_modelsOf, Sentence.realize_toInf, Sentence.realize_cardGe, Set.mem_univ,
        iff_true]
      exact le_trans (by norm_num) (Cardinal.infinite_iff.1 (inferInstance : Infinite ℕ))
    rw [huniv]
    exact Descriptive.IsBoldfacePi0.univ
  · simp only [Sentence.realize_cardGe, Sentence.realize_top, iff_true]
    exact le_trans (by norm_num) (Cardinal.infinite_iff.1 inferInstance)

/-- **Sharpness of Remark 4.2**: even over the empty language (or any relational language `L`),
`Sentence.cardGe L 2` has model class `Set.univ` ($\boldsymbol{\Pi}^0_1$) on `ℕ`, yet is not
equivalent over all nonempty structures in universe `w` (which include `ULift (Fin 1)` and
`ULift (Fin 2)`) to any finitary $\forall_1$ sentence `θ`. -/
theorem not_exists_isFinitaryForall_one_equiv_cardGe_two {L : Language.{u, v}} [L.IsRelational] :
    ¬ ∃ θ : L.Sentence, IsFinitaryForall 1 θ ∧
        ∀ (M : Type w) [L.Structure M] [Nonempty M], (M ⊨ Sentence.cardGe L 2 ↔ M ⊨ θ) := by
  rintro ⟨θ, hθ, heq⟩
  let _ : L.Structure (ULift.{w} (Fin 1)) := ⟨fun f ↦ isEmptyElim f, fun _ _ ↦ False⟩
  let _ : L.Structure (ULift.{w} (Fin 2)) := ⟨fun f ↦ isEmptyElim f, fun _ _ ↦ False⟩
  let emb : ULift.{w} (Fin 1) ↪[L] ULift.{w} (Fin 2) :=
    { toFun := fun x ↦ ULift.up (Fin.castSucc x.down)
      inj' := fun x y h ↦ by
        cases x; cases y; congr 1
        exact Fin.castSucc_injective 1 (ULift.up.inj h)
      map_fun' := fun f _ ↦ isEmptyElim f
      map_rel' := fun _ _ ↦ Iff.rfl }
  have h2_card : ULift.{w} (Fin 2) ⊨ Sentence.cardGe L 2 := by
    rw [Sentence.realize_cardGe, Cardinal.mk_uLift, Cardinal.mk_fintype, Fintype.card_fin]
    simp
  have h2_θ : ULift.{w} (Fin 2) ⊨ θ := (heq (ULift.{w} (Fin 2))).1 h2_card
  have hθ_univ : (θ.toOmega : L.Sentenceω).IsUniversal :=
    (altSigned_one_iff_universalSigned true _).1
      ((finitaryAltSigned_iff_altSigned_toInf true 1 θ).1 hθ)
  have h1_θ : ULift.{w} (Fin 1) ⊨ θ := (Sentence.realize_toInf θ _).1
    (hθ_univ.realize_sentence_of_embedding emb ((Sentence.realize_toInf θ _).2 h2_θ))
  have h1_card : ULift.{w} (Fin 1) ⊨ Sentence.cardGe L 2 := (heq (ULift.{w} (Fin 1))).2 h1_θ
  rw [Sentence.realize_cardGe, Cardinal.mk_uLift, Cardinal.mk_fintype, Fintype.card_fin] at h1_card
  norm_num at h1_card

end Sharpness

end Papers.arxiv_2209_05615
