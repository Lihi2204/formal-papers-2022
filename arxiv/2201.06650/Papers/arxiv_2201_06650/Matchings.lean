module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Burak Gulen, Alexander McCleary,
   "Galois Connections in Persistent Homology", arXiv:2201.06650v4,
   https://arxiv.org/abs/2201.06650. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.EMetricSpace.Weak
public import Papers.arxiv_2201_06650.PersistenceDiagrams

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Order
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Matchings and Bottleneck Distance

Formalizes Subsection 6.2 of Gülen and McCleary, *Galois Connections in Persistent Homology*
(`arXiv:2201.06650v4`), under standard Lean axioms (`Matching`, `matchingCost`, `bottleneckDist`,
`SignedMatching`, `ex65SignedMatching`, `erratum_triangle_ineq_distinct_posets`, `FiberPoset`,
`gluingMatching`, `Matching.comp`, `bottleneckDist_triangle`, `ex68Nu`, `ex68Eta`, `ex68Gamma`,
`exists_matching_iff_nonneg`, `erratum_exists_matching_empty_counterexample`).

## Formalization Notes

- Proposition 6.8 (`main.tex:1040–1055`) fails on distinct posets
  (`erratum_triangle_ineq_distinct_posets`), fixed via `gluing_of_eq_middle_pushforward` and
  `bottleneckDist_triangle`.
- Proposition 6.10 (`main.tex:1119–1121`) requires nonempty indexing posets `[Nonempty P]
  [Nonempty Q]` (`exists_matching_iff_nonneg`, witnessed by
  `erratum_exists_matching_empty_counterexample`).
-/

public section

namespace Papers.arxiv_2201_06650

open scoped ENNReal NNReal

universe v w

/-! ### 0. Internal Pushforward Helpers -/

private theorem single_one_nonneg {α : Type*} (a x : α) : (0 : ℤ) ≤ Finsupp.single a 1 x := by
  classical
  simp only [Finsupp.single_apply]; split_ifs <;> norm_num

private theorem pushforward_single {α β : Type*} (f : α → β) (x : α) (c : ℤ) :
    pushforward f (Finsupp.single x c) = Finsupp.single (f x) c := by
  rw [pushforward_def, Finsupp.mapDomain_single]

private theorem pushforward_finset_sum {α β ι : Type*} (f : α → β) (s : Finset ι)
    (g : ι → α →₀ ℤ) : pushforward f (∑ i ∈ s, g i) = ∑ i ∈ s, pushforward f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, pushforward_add, ih]

private theorem mem_support_finset_sum {α ι : Type*} (s : Finset ι) (g : ι → α →₀ ℤ) {a : α}
    (ha : a ∈ (∑ i ∈ s, g i).support) : ∃ i ∈ s, a ∈ (g i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ha
  | @insert j s hjs ih =>
    rw [Finset.sum_insert hjs] at ha
    rcases Finset.mem_union.mp (Finsupp.support_add ha) with hj | hs
    · exact ⟨j, Finset.mem_insert_self j s, hj⟩
    · obtain ⟨i, hi, ha'⟩ := ih hs; exact ⟨i, Finset.mem_insert_of_mem hi, ha'⟩

private theorem pushforward_map_id {P : Type*} [PartialOrder P] (w : PersistenceDiagram P) :
    pushforward (ProdInterval.map (OrderHom.id : P →o P)) w = w := by
  rw [ProdInterval.map_id]
  exact pushforward_id w

private theorem pushforward_nonneg {α β : Type*} (f : α → β) {w : α →₀ ℤ}
    (hw : ∀ a, 0 ≤ w a) (b : β) : 0 ≤ pushforward f w b := by
  classical
  rw [pushforward_apply]; exact Finset.sum_nonneg fun a _ ↦ hw a

private theorem le_pushforward_of_nonneg {α β : Type*} (f : α → β) {w : α →₀ ℤ}
    (hw : ∀ a, 0 ≤ w a) (a : α) : w a ≤ pushforward f w (f a) := by
  classical
  by_cases ha : a ∈ w.support
  · rw [pushforward_apply]
    exact Finset.single_le_sum (fun x _ ↦ hw x) (Finset.mem_filter.mpr ⟨ha, rfl⟩)
  · rw [Finsupp.notMem_support_iff.mp ha]; exact pushforward_nonneg f hw _

private theorem mem_support_pushforward {α β : Type*} (f : α → β) (w : α →₀ ℤ) {b : β}
    (hb : b ∈ (pushforward f w).support) : ∃ a ∈ w.support, f a = b := by
  classical
  rw [pushforward_def] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hb); exact ⟨a, ha, rfl⟩

private theorem pushforward_map_comp {P Q R : Type*} [PartialOrder P] [PartialOrder Q]
    [PartialOrder R] (g : Q →o R) (f : P →o Q) (w : PersistenceDiagram P) :
    pushforward (ProdInterval.map (g.comp f)) w =
      pushforward (ProdInterval.map g) (pushforward (ProdInterval.map f) w) := by
  rw [ProdInterval.map_comp]; exact pushforward_comp (ProdInterval.map g) (ProdInterval.map f) w

/-! ### 1. Matchings and Bottleneck Distance -/

/-- A *matching* between `c₁ : DiagramClass P` and
`c₂ : DiagramClass Q`: a poset $R$, a nonnegative diagram $\nu : \bar R \to_0 \mathbb{Z}$, and
monotone legs $f_1 : R \to_o P$, $f_2 : R \to_o Q$ whose pushforwards represent `c₁` and `c₂`. -/
structure Matching {P Q : Type v} [PartialOrder P] [PartialOrder Q]
    (c₁ : DiagramClass P) (c₂ : DiagramClass Q) : Type (v + 1) where
  /-- Underlying indexing poset $R$. -/
  Poset : Type v
  /-- Partial order on `Poset`. -/
  [instPartialOrder : PartialOrder Poset]
  /-- Nonnegative persistence diagram $\nu : \bar R \to_0 \mathbb{Z}$. -/
  diag : PersistenceDiagram Poset
  /-- Nonnegativity condition $\nu(I) \ge 0$ for every $I \in \bar R$. -/
  nonneg : ∀ I : ProdInterval Poset, 0 ≤ diag I
  /-- Order-preserving left leg $f_1 : R \to_o P$. -/
  leftMap : Poset →o P
  /-- Order-preserving right leg $f_2 : R \to_o Q$. -/
  rightMap : Poset →o Q
  /-- Pushforward equivalence $[(\bar f_1)_\sharp \nu] = c_1$. -/
  leftPush :
    Quotient.mk (diagEquivSetoid P) (pushforward (ProdInterval.map leftMap) diag) = c₁
  /-- Pushforward equivalence $[(\bar f_2)_\sharp \nu] = c_2$. -/
  rightPush :
    Quotient.mk (diagEquivSetoid Q) (pushforward (ProdInterval.map rightMap) diag) = c₂

scoped[Papers.arxiv_2201_06650] attribute [instance] Matching.instPartialOrder

section MatchingConstructors
variable {P Q R : Type v} [PartialOrder P] [PartialOrder Q] [PartialOrder R]

/-- Smart constructor building a `Matching` from a nonnegative diagram and `DiagEquiv` legs. -/
@[expose] def Matching.ofDiagram (ν : PersistenceDiagram R) (hν : ∀ I : ProdInterval R, 0 ≤ ν I)
    (f₁ : R →o P) (f₂ : R →o Q) {w₁ : PersistenceDiagram P} {w₂ : PersistenceDiagram Q}
    (h₁ : DiagEquiv (pushforward (ProdInterval.map f₁) ν) w₁)
    (h₂ : DiagEquiv (pushforward (ProdInterval.map f₂) ν) w₂) :
    Matching (Quotient.mk (diagEquivSetoid P) w₁) (Quotient.mk (diagEquivSetoid Q) w₂) where
  Poset := R; diag := ν; nonneg := hν; leftMap := f₁; rightMap := f₂
  leftPush := (diagramClass_mk_eq_iff _ _).mpr h₁
  rightPush := (diagramClass_mk_eq_iff _ _).mpr h₂

section
variable (ν : PersistenceDiagram R) (hν : ∀ I : ProdInterval R, 0 ≤ ν I)
  (f₁ : R →o P) (f₂ : R →o Q) {w₁ : PersistenceDiagram P} {w₂ : PersistenceDiagram Q}
  (h₁ : DiagEquiv (pushforward (ProdInterval.map f₁) ν) w₁)
  (h₂ : DiagEquiv (pushforward (ProdInterval.map f₂) ν) w₂)
@[simp] theorem Matching.ofDiagram_poset : (Matching.ofDiagram ν hν f₁ f₂ h₁ h₂).Poset = R := rfl
@[simp] theorem Matching.ofDiagram_diag : (Matching.ofDiagram ν hν f₁ f₂ h₁ h₂).diag = ν := rfl
@[simp] theorem Matching.ofDiagram_leftMap :
    (Matching.ofDiagram ν hν f₁ f₂ h₁ h₂).leftMap = f₁ := rfl
@[simp] theorem Matching.ofDiagram_rightMap :
    (Matching.ofDiagram ν hν f₁ f₂ h₁ h₂).rightMap = f₂ := rfl
end

/-- Construct a `Matching` from a span in `DiagramCat` with a nonnegative apex diagram `ν`. -/
@[expose] def Matching.ofDiagHomSpan {C₁ C₂ A : DiagramCat.{v}} (φ : A ⟶ C₁) (ψ : A ⟶ C₂)
    {ν : PersistenceDiagram A.Poset}
    (hA : Quotient.mk (diagEquivSetoid A.Poset) ν = A.diagClass)
    (hν : ∀ I : ProdInterval A.Poset, 0 ≤ ν I) : Matching C₁.diagClass C₂.diagClass where
  Poset := A.Poset; diag := ν; nonneg := hν; leftMap := φ.toOrderHom; rightMap := ψ.toOrderHom
  leftPush := by
    obtain ⟨w', _, hw', hv', hpf⟩ := φ.exists_pushforward
    rw [← hv', diagramClass_mk_eq_iff, ← hpf]
    exact DiagEquiv.pushforward_map φ.toOrderHom
      ((diagramClass_mk_eq_iff ν w').mp (hA.trans hw'.symm))
  rightPush := by
    obtain ⟨w', _, hw', hv', hpf⟩ := ψ.exists_pushforward
    rw [← hv', diagramClass_mk_eq_iff, ← hpf]
    exact DiagEquiv.pushforward_map ψ.toOrderHom
      ((diagramClass_mk_eq_iff ν w').mp (hA.trans hw'.symm))

section
variable {C₁ C₂ A : DiagramCat.{v}} (φ : A ⟶ C₁) (ψ : A ⟶ C₂) {ν : PersistenceDiagram A.Poset}
  (hA : Quotient.mk (diagEquivSetoid A.Poset) ν = A.diagClass) (hν : ∀ I, 0 ≤ ν I)
@[simp] theorem Matching.ofDiagHomSpan_poset :
    (Matching.ofDiagHomSpan φ ψ hA hν).Poset = A.Poset := rfl
@[simp] theorem Matching.ofDiagHomSpan_diag :
    (Matching.ofDiagHomSpan φ ψ hA hν).diag = ν := rfl
@[simp] theorem Matching.ofDiagHomSpan_leftMap :
    (Matching.ofDiagHomSpan φ ψ hA hν).leftMap = φ.toOrderHom := rfl
@[simp] theorem Matching.ofDiagHomSpan_rightMap :
    (Matching.ofDiagHomSpan φ ψ hA hν).rightMap = ψ.toOrderHom := rfl
end

/-- Swapping the two legs of `ν : Matching c₁ c₂` gives `ν.symm : Matching c₂ c₁`. -/
@[expose] def Matching.symm {c₁ : DiagramClass P} {c₂ : DiagramClass Q} (ν : Matching c₁ c₂) :
    Matching c₂ c₁ where
  Poset := ν.Poset; instPartialOrder := ν.instPartialOrder; diag := ν.diag; nonneg := ν.nonneg
  leftMap := ν.rightMap; rightMap := ν.leftMap; leftPush := ν.rightPush; rightPush := ν.leftPush

section
variable {c₁ : DiagramClass P} {c₂ : DiagramClass Q} (ν : Matching c₁ c₂)
@[simp] theorem Matching.symm_poset : ν.symm.Poset = ν.Poset := rfl
@[simp] theorem Matching.symm_diag : ν.symm.diag = ν.diag := rfl
@[simp] theorem Matching.symm_leftMap : ν.symm.leftMap = ν.rightMap := rfl
@[simp] theorem Matching.symm_rightMap : ν.symm.rightMap = ν.leftMap := rfl
@[simp] theorem Matching.symm_symm : ν.symm.symm = ν := by cases ν; rfl
end

/-- Identity matching on `c` witnessed by a nonnegative representative `w`. -/
@[expose] def Matching.refl {c : DiagramClass P} {w : PersistenceDiagram P}
    (hc : Quotient.mk (diagEquivSetoid P) w = c) (hw : ∀ I : ProdInterval P, 0 ≤ w I) :
    Matching c c where
  Poset := P; diag := w; nonneg := hw; leftMap := OrderHom.id; rightMap := OrderHom.id
  leftPush := by rw [pushforward_map_id, hc]
  rightPush := by rw [pushforward_map_id, hc]

section
variable {c : DiagramClass P} {w : PersistenceDiagram P}
  (hc : Quotient.mk (diagEquivSetoid P) w = c) (hw : ∀ I : ProdInterval P, 0 ≤ w I)
@[simp] theorem Matching.refl_poset : (Matching.refl hc hw).Poset = P := rfl
@[simp] theorem Matching.refl_diag : (Matching.refl hc hw).diag = w := rfl
@[simp] theorem Matching.refl_leftMap : (Matching.refl hc hw).leftMap = OrderHom.id := rfl
@[simp] theorem Matching.refl_rightMap : (Matching.refl hc hw).rightMap = OrderHom.id := rfl
end
end MatchingConstructors

section MatchingCost
variable {P Q : Type v} [PartialOrder P] [PartialOrder Q]
variable {c₁ : DiagramClass P} {c₂ : DiagramClass Q} {X : Type w} [EDist X]

/-- Cost $\|\nu\|$ of a matching `ν : Matching c₁ c₂` over `ν.diag.support`. -/
noncomputable def matchingCost (embP : P → X) (embQ : Q → X) (ν : Matching c₁ c₂) : ℝ≥0∞ :=
  ⨆ I ∈ ν.diag.support, max (edist (embP (ν.leftMap I.fst)) (embQ (ν.rightMap I.fst)))
    (edist (embP (ν.leftMap I.snd)) (embQ (ν.rightMap I.snd)))

theorem matchingCost_def (embP : P → X) (embQ : Q → X) (ν : Matching c₁ c₂) :
    matchingCost embP embQ ν = ⨆ I ∈ ν.diag.support,
      max (edist (embP (ν.leftMap I.fst)) (embQ (ν.rightMap I.fst)))
        (edist (embP (ν.leftMap I.snd)) (embQ (ν.rightMap I.snd))) := by rfl

theorem matchingCost_le_iff (embP : P → X) (embQ : Q → X) (ν : Matching c₁ c₂) (c : ℝ≥0∞) :
    matchingCost embP embQ ν ≤ c ↔ ∀ I ∈ ν.diag.support,
      edist (embP (ν.leftMap I.fst)) (embQ (ν.rightMap I.fst)) ≤ c ∧
        edist (embP (ν.leftMap I.snd)) (embQ (ν.rightMap I.snd)) ≤ c := by
  rw [matchingCost_def]; simp only [iSup_le_iff, max_le_iff]

theorem le_matchingCost_of_mem_support (embP : P → X) (embQ : Q → X) (ν : Matching c₁ c₂)
    {I : ProdInterval ν.Poset} (hI : I ∈ ν.diag.support) :
    max (edist (embP (ν.leftMap I.fst)) (embQ (ν.rightMap I.fst)))
        (edist (embP (ν.leftMap I.snd)) (embQ (ν.rightMap I.snd))) ≤ matchingCost embP embQ ν := by
  rw [matchingCost_def]
  exact le_iSup₂ (f := fun J (_ : J ∈ ν.diag.support) ↦ max
    (edist (embP (ν.leftMap J.fst)) (embQ (ν.rightMap J.fst)))
    (edist (embP (ν.leftMap J.snd)) (embQ (ν.rightMap J.snd)))) I hI

theorem matchingCost_le_sup_poset (embP : P → X) (embQ : Q → X) (ν : Matching c₁ c₂) (c : ℝ≥0∞)
    (h : ∀ r : ν.Poset, edist (embP (ν.leftMap r)) (embQ (ν.rightMap r)) ≤ c) :
    matchingCost embP embQ ν ≤ c :=
  (matchingCost_le_iff embP embQ ν c).mpr fun I _ ↦ ⟨h I.fst, h I.snd⟩

/-- Bottleneck distance $d_B(c_1, c_2) = \inf_\nu \|\nu\|$ between diagram classes. -/
noncomputable def bottleneckDist (c₁ : DiagramClass P) (c₂ : DiagramClass Q)
    (embP : P → X) (embQ : Q → X) : ℝ≥0∞ := ⨅ ν : Matching c₁ c₂, matchingCost embP embQ ν

theorem bottleneckDist_def (c₁ : DiagramClass P) (c₂ : DiagramClass Q)
    (embP : P → X) (embQ : Q → X) :
    bottleneckDist c₁ c₂ embP embQ = ⨅ ν : Matching c₁ c₂, matchingCost embP embQ ν := by rfl

theorem bottleneckDist_le_of_matching {embP : P → X} {embQ : Q → X} (ν : Matching c₁ c₂) :
    bottleneckDist c₁ c₂ embP embQ ≤ matchingCost embP embQ ν := iInf_le _ ν
end MatchingCost

private theorem matchingCost_symm_le {P Q : Type v} [PartialOrder P] [PartialOrder Q]
    {c₁ : DiagramClass P} {c₂ : DiagramClass Q} {X : Type w}
    [TopologicalSpace X] [WeakPseudoEMetricSpace X] (embP : P → X) (embQ : Q → X)
    (ν : Matching c₁ c₂) : matchingCost embQ embP ν.symm ≤ matchingCost embP embQ ν := by
  rw [matchingCost_le_iff]; intro I hI; have h := le_matchingCost_of_mem_support embP embQ ν hI
  exact ⟨(edist_comm _ _).trans_le ((le_max_left _ _).trans h),
    (edist_comm _ _).trans_le ((le_max_right _ _).trans h)⟩

theorem matchingCost_symm {P Q : Type v} [PartialOrder P] [PartialOrder Q]
    {c₁ : DiagramClass P} {c₂ : DiagramClass Q} {X : Type w}
    [TopologicalSpace X] [WeakPseudoEMetricSpace X] (embP : P → X) (embQ : Q → X)
    (ν : Matching c₁ c₂) : matchingCost embQ embP ν.symm = matchingCost embP embQ ν :=
  le_antisymm (matchingCost_symm_le embP embQ ν) (matchingCost_symm_le embQ embP ν.symm)

@[simp] theorem matchingCost_refl {P : Type v} [PartialOrder P] {c : DiagramClass P}
    {w : PersistenceDiagram P} (hc : Quotient.mk (diagEquivSetoid P) w = c)
    (hw : ∀ I : ProdInterval P, 0 ≤ w I) {X : Type w}
    [TopologicalSpace X] [WeakPseudoEMetricSpace X] (emb : P → X) :
    matchingCost emb emb (Matching.refl hc hw) = 0 :=
  le_antisymm (matchingCost_le_sup_poset emb emb _ 0 fun _ ↦ by simp [edist_self]) bot_le

theorem bottleneckDist_comm {P Q : Type v} [PartialOrder P] [PartialOrder Q]
    (c₁ : DiagramClass P) (c₂ : DiagramClass Q) {X : Type w}
    [TopologicalSpace X] [WeakPseudoEMetricSpace X] (embP : P → X) (embQ : Q → X) :
    bottleneckDist c₁ c₂ embP embQ = bottleneckDist c₂ c₁ embQ embP :=
  le_antisymm
    (le_iInf fun ν ↦ (bottleneckDist_le_of_matching ν.symm).trans_eq (matchingCost_symm _ _ ν))
    (le_iInf fun ν ↦ (bottleneckDist_le_of_matching ν.symm).trans_eq (matchingCost_symm _ _ ν))

theorem bottleneckDist_self_of_nonneg {P : Type v} [PartialOrder P] {c : DiagramClass P}
    {X : Type w} [TopologicalSpace X] [WeakPseudoEMetricSpace X] (emb : P → X)
    (hc : ∃ w : PersistenceDiagram P,
      Quotient.mk (diagEquivSetoid P) w = c ∧ ∀ I : ProdInterval P, 0 ≤ w I) :
    bottleneckDist c c emb emb = 0 := by
  obtain ⟨w, hw_eq, hw_nn⟩ := hc
  exact le_antisymm ((bottleneckDist_le_of_matching (Matching.refl hw_eq hw_nn)).trans_eq
    (matchingCost_refl hw_eq hw_nn emb)) bot_le

/-! ### 2. Signed Matchings and Example 6.6 -/

/-- A *signed matching* omitting nonnegativity on the apex diagram (`negative-matchings.pdf`). -/
structure SignedMatching {P Q : Type v} [PartialOrder P] [PartialOrder Q]
    (c₁ : DiagramClass P) (c₂ : DiagramClass Q) : Type (v + 1) where
  /-- Underlying indexing poset $R$. -/
  Poset : Type v
  /-- Partial order on `Poset`. -/
  [instPartialOrder : PartialOrder Poset]
  /-- Signed persistence diagram $\nu : \bar R \to_0 \mathbb{Z}$. -/
  diag : PersistenceDiagram Poset
  /-- Order-preserving left leg $f_1 : R \to_o P$. -/
  leftMap : Poset →o P
  /-- Order-preserving right leg $f_2 : R \to_o Q$. -/
  rightMap : Poset →o Q
  /-- Pushforward equivalence $[(\bar f_1)_\sharp \nu] = c_1$. -/
  leftPush :
    Quotient.mk (diagEquivSetoid P) (pushforward (ProdInterval.map leftMap) diag) = c₁
  /-- Pushforward equivalence $[(\bar f_2)_\sharp \nu] = c_2$. -/
  rightPush :
    Quotient.mk (diagEquivSetoid Q) (pushforward (ProdInterval.map rightMap) diag) = c₂

scoped[Papers.arxiv_2201_06650] attribute [instance] SignedMatching.instPartialOrder

section SignedMatchingCost
variable {P Q : Type v} [PartialOrder P] [PartialOrder Q]
variable {c₁ : DiagramClass P} {c₂ : DiagramClass Q} {X : Type w} [EDist X]

/-- Cost $\|\nu\|$ of a `SignedMatching` over `ν.diag.support`. -/
noncomputable def signedMatchingCost (embP : P → X) (embQ : Q → X)
    (ν : SignedMatching c₁ c₂) : ℝ≥0∞ :=
  ⨆ I ∈ ν.diag.support, max (edist (embP (ν.leftMap I.fst)) (embQ (ν.rightMap I.fst)))
    (edist (embP (ν.leftMap I.snd)) (embQ (ν.rightMap I.snd)))

theorem signedMatchingCost_def (embP : P → X) (embQ : Q → X) (ν : SignedMatching c₁ c₂) :
    signedMatchingCost embP embQ ν = ⨆ I ∈ ν.diag.support,
      max (edist (embP (ν.leftMap I.fst)) (embQ (ν.rightMap I.fst)))
        (edist (embP (ν.leftMap I.snd)) (embQ (ν.rightMap I.snd))) := by rfl

theorem signedMatchingCost_le_iff (embP : P → X) (embQ : Q → X)
    (ν : SignedMatching c₁ c₂) (c : ℝ≥0∞) :
    signedMatchingCost embP embQ ν ≤ c ↔ ∀ I ∈ ν.diag.support,
      edist (embP (ν.leftMap I.fst)) (embQ (ν.rightMap I.fst)) ≤ c ∧
        edist (embP (ν.leftMap I.snd)) (embQ (ν.rightMap I.snd)) ≤ c := by
  rw [signedMatchingCost_def]; simp only [iSup_le_iff, max_le_iff]

theorem le_signedMatchingCost_of_mem_support (embP : P → X) (embQ : Q → X)
    (ν : SignedMatching c₁ c₂) {I : ProdInterval ν.Poset} (hI : I ∈ ν.diag.support) :
    max (edist (embP (ν.leftMap I.fst)) (embQ (ν.rightMap I.fst)))
        (edist (embP (ν.leftMap I.snd)) (embQ (ν.rightMap I.snd))) ≤
      signedMatchingCost embP embQ ν := by
  rw [signedMatchingCost_def]
  exact le_iSup₂ (f := fun J (_ : J ∈ ν.diag.support) ↦ max
    (edist (embP (ν.leftMap J.fst)) (embQ (ν.rightMap J.fst)))
    (edist (embP (ν.leftMap J.snd)) (embQ (ν.rightMap J.snd)))) I hI

/-- Infimum of costs over all signed matchings between `c₁` and `c₂`. -/
noncomputable def signedBottleneckDist (c₁ : DiagramClass P) (c₂ : DiagramClass Q)
    (embP : P → X) (embQ : Q → X) : ℝ≥0∞ :=
  ⨅ ν : SignedMatching c₁ c₂, signedMatchingCost embP embQ ν

theorem signedBottleneckDist_def (c₁ : DiagramClass P) (c₂ : DiagramClass Q)
    (embP : P → X) (embQ : Q → X) :
    signedBottleneckDist c₁ c₂ embP embQ =
      ⨅ ν : SignedMatching c₁ c₂, signedMatchingCost embP embQ ν := by rfl

theorem signedBottleneckDist_le_of_matching {embP : P → X} {embQ : Q → X}
    (ν : SignedMatching c₁ c₂) :
    signedBottleneckDist c₁ c₂ embP embQ ≤ signedMatchingCost embP embQ ν := iInf_le _ ν
end SignedMatchingCost

/-- First diagram $w_1 = \delta_{[0, 5]}$ on $[0, \infty)$ in Example 6.6. -/
noncomputable def ex65W1 : PersistenceDiagram ℝ≥0 := Finsupp.single ⟨0, 5, by norm_num⟩ 1

/-- Second diagram $w_2 = \delta_{[3, 5]}$ on $[0, \infty)$ in Example 6.6. -/
noncomputable def ex65W2 : PersistenceDiagram ℝ≥0 := Finsupp.single ⟨3, 5, by norm_num⟩ 1

private noncomputable def ex65GridPt (m k : ℕ) : ℝ≥0 :=
  min ((k : ℝ≥0) * 3 / ((2 * m + 1 : ℕ) : ℝ≥0)) 5

private theorem ex65GridPt_le_five (m k : ℕ) : ex65GridPt m k ≤ 5 := min_le_right _ _

private theorem ex65GridPt_eq {m k : ℕ} (hk : k ≤ 2 * m + 1) :
    ex65GridPt m k = (k : ℝ≥0) * 3 / ((2 * m + 1 : ℕ) : ℝ≥0) :=
  min_eq_left <| (div_le_iff₀ (by positivity : (0 : ℝ≥0) < _)).mpr <|
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by norm_num)).trans
      (mul_comm (5 : ℝ≥0) _ ▸ mul_le_mul_of_nonneg_left (by norm_num) (by positivity))

private noncomputable def ex65PosTerm (m j : ℕ) : ProdInterval (ℝ≥0 × ℝ≥0) :=
  ⟨(ex65GridPt m (2 * j), ex65GridPt m (2 * j + 1)), (5, 5),
    ⟨ex65GridPt_le_five m _, ex65GridPt_le_five m _⟩⟩

private noncomputable def ex65NegTerm (m j : ℕ) : ProdInterval (ℝ≥0 × ℝ≥0) :=
  ⟨(ex65GridPt m (2 * j + 2), ex65GridPt m (2 * j + 1)), (5, 5),
    ⟨ex65GridPt_le_five m _, ex65GridPt_le_five m _⟩⟩

private noncomputable def ex65RefinedDiag (m : ℕ) : PersistenceDiagram (ℝ≥0 × ℝ≥0) :=
  (∑ j ∈ Finset.range (m + 1), Finsupp.single (ex65PosTerm m j) 1) -
    ∑ j ∈ Finset.range m, Finsupp.single (ex65NegTerm m j) 1

private theorem ex65_push_sum (π : ℝ≥0 × ℝ≥0 →o ℝ≥0) (m : ℕ) (a b : ℕ → ℕ)
    (h1 : ∀ j, ProdInterval.map π (ex65PosTerm m j) =
      ⟨ex65GridPt m (a j), 5, ex65GridPt_le_five m (a j)⟩)
    (h2 : ∀ j, ProdInterval.map π (ex65NegTerm m j) =
      ⟨ex65GridPt m (b j), 5, ex65GridPt_le_five m (b j)⟩) :
    pushforward (ProdInterval.map π) (ex65RefinedDiag m) =
      (∑ j ∈ Finset.range (m + 1),
        Finsupp.single ⟨ex65GridPt m (a j), 5, ex65GridPt_le_five m (a j)⟩ 1) -
        ∑ j ∈ Finset.range m,
          Finsupp.single ⟨ex65GridPt m (b j), 5, ex65GridPt_le_five m (b j)⟩ 1 := by
  dsimp only [ex65RefinedDiag]; rw [pushforward_sub, pushforward_finset_sum, pushforward_finset_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;>
    [rw [pushforward_single, h1 j]; rw [pushforward_single, h2 j]]

private theorem ex65RefinedDiag_push_fst (m : ℕ) :
    pushforward (ProdInterval.map OrderHom.fst) (ex65RefinedDiag m) = ex65W1 := by
  rw [ex65_push_sum OrderHom.fst m (fun j ↦ 2 * j) (fun j ↦ 2 * (j + 1))
    (fun j ↦ by ext <;> simp [ex65PosTerm]) (fun j ↦ by ext <;> simp [ex65NegTerm, Nat.mul_add]),
    Finset.sum_range_succ', add_sub_cancel_left]
  exact congrArg (fun I ↦ Finsupp.single I (1 : ℤ))
    (ProdInterval.ext (by simp [ex65GridPt]) rfl)

private theorem ex65RefinedDiag_push_snd (m : ℕ) :
    pushforward (ProdInterval.map OrderHom.snd) (ex65RefinedDiag m) = ex65W2 := by
  rw [ex65_push_sum OrderHom.snd m (fun j ↦ 2 * j + 1) (fun j ↦ 2 * j + 1)
    (fun j ↦ by ext <;> simp [ex65PosTerm]) (fun j ↦ by ext <;> simp [ex65NegTerm]),
    Finset.sum_range_succ, add_sub_cancel_left]
  have htop : ex65GridPt m (2 * m + 1) = 3 := by
    rw [ex65GridPt_eq le_rfl]; exact mul_div_cancel_left₀ 3 (by positivity)
  exact congrArg (fun I ↦ Finsupp.single I (1 : ℤ)) (ProdInterval.ext htop rfl)

private noncomputable def ex65RefinedMatching (m : ℕ) :
    SignedMatching (Quotient.mk (diagEquivSetoid ℝ≥0) ex65W1)
      (Quotient.mk (diagEquivSetoid ℝ≥0) ex65W2) where
  Poset := ℝ≥0 × ℝ≥0; diag := ex65RefinedDiag m; leftMap := OrderHom.fst; rightMap := OrderHom.snd
  leftPush := by rw [ex65RefinedDiag_push_fst]
  rightPush := by rw [ex65RefinedDiag_push_snd]

private theorem ex65RefinedMatching_cost_le (m : ℕ) :
    signedMatchingCost (NNReal.toReal : ℝ≥0 → ℝ) NNReal.toReal (ex65RefinedMatching m) ≤
      ENNReal.ofReal (3 / ((2 * m + 1 : ℕ) : ℝ)) := by
  classical
  rw [signedMatchingCost_le_iff]; intro I hI
  change I ∈ (ex65RefinedDiag m).support at hI
  change edist (NNReal.toReal I.fst.1) (NNReal.toReal I.fst.2) ≤ _ ∧
    edist (NNReal.toReal I.snd.1) (NNReal.toReal I.snd.2) ≤ _
  have hstep : ∀ k, k + 1 ≤ 2 * m + 1 → edist (NNReal.toReal (ex65GridPt m k))
      (NNReal.toReal (ex65GridPt m (k + 1))) ≤ ENNReal.ofReal (3 / ((2 * m + 1 : ℕ) : ℝ)) := by
    intro k hk; rw [edist_dist, Real.dist_eq]; refine ENNReal.ofReal_le_ofReal ?_
    rw [ex65GridPt_eq (Nat.le_of_succ_le hk), ex65GridPt_eq hk]
    change |((k : ℝ≥0) * 3 / ((2 * m + 1 : ℕ) : ℝ≥0) : ℝ) -
      (((k + 1 : ℕ) : ℝ≥0) * 3 / ((2 * m + 1 : ℕ) : ℝ≥0) : ℝ)| ≤ _; push_cast
    rw [show (k : ℝ) * 3 / (2 * (m : ℝ) + 1) - ((k : ℝ) + 1) * 3 / (2 * (m : ℝ) + 1) =
      -(3 / (2 * (m : ℝ) + 1)) by ring, abs_neg, abs_of_nonneg (by positivity)]
  rcases Finset.mem_union.mp (Finsupp.support_sub hI) with h | h <;>
    obtain ⟨j, hj, hj'⟩ := mem_support_finset_sum _ _ h <;>
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hj') <;>
    have hjm := Finset.mem_range.mp hj
  · exact ⟨hstep (2 * j) (by omega), by simp [ex65PosTerm]⟩
  · exact ⟨(edist_comm _ _).trans_le (hstep (2 * j + 1) (by omega)), by simp [ex65NegTerm]⟩

/-- The explicit 3-step signed matching between $w_1 = \delta_{[0, 5]}$ and
$w_2 = \delta_{[3, 5]}$ in Example 6.6 (`negative-matchings.pdf`). -/
noncomputable def ex65SignedMatching :
    SignedMatching (Quotient.mk (diagEquivSetoid ℝ≥0) ex65W1)
      (Quotient.mk (diagEquivSetoid ℝ≥0) ex65W2) := ex65RefinedMatching 1

theorem ex65_signed_matching_cost_eq_one :
    signedMatchingCost (NNReal.toReal : ℝ≥0 → ℝ) NNReal.toReal ex65SignedMatching = 1 := by
  classical
  dsimp only [ex65SignedMatching]
  refine le_antisymm (by simpa using ex65RefinedMatching_cost_le 1) ?_
  have hne : ex65GridPt 1 2 ≠ ex65GridPt 1 0 := fun h ↦ by
    rw [ex65GridPt_eq (by omega), ex65GridPt_eq (by omega)] at h
    have := congrArg NNReal.toReal h; norm_num at this
  have hmem : ex65PosTerm 1 0 ∈ (ex65RefinedDiag 1).support := by
    rw [Finsupp.mem_support_iff]; dsimp only [ex65RefinedDiag]
    rw [Finsupp.sub_apply, Finset.sum_apply', Finset.sum_apply', Finset.sum_range_succ,
      Finset.sum_range_one, Finset.sum_range_one]
    simp only [Finsupp.single_apply, ex65PosTerm, ex65NegTerm, ProdInterval.mk.injEq,
      Prod.mk.injEq, hne, false_and, ↓reduceIte, sub_zero]; norm_num
  have hfst : edist (NNReal.toReal (ex65GridPt 1 0)) (NNReal.toReal (ex65GridPt 1 1)) = 1 := by
    rw [edist_dist, Real.dist_eq, ex65GridPt_eq (by omega), ex65GridPt_eq (by omega)]; norm_num
  exact hfst.symm.trans_le ((le_max_left _ _).trans
    (le_signedMatchingCost_of_mem_support _ _ (ex65RefinedMatching 1) hmem))

theorem ex65_signed_matching_inf_zero :
    signedBottleneckDist (Quotient.mk (diagEquivSetoid ℝ≥0) ex65W1)
      (Quotient.mk (diagEquivSetoid ℝ≥0) ex65W2) (NNReal.toReal : ℝ≥0 → ℝ) NNReal.toReal = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  rw [zero_add]; obtain ⟨m, hm⟩ := exists_nat_gt (3 / (ε : ℝ))
  have hm' := (div_lt_iff₀ (NNReal.coe_pos.mpr hε)).mp
    (lt_trans hm ((Nat.cast_lt (α := ℝ)).mpr (show m < 2 * m + 1 by omega)))
  have hm_lt : 3 / ((2 * m + 1 : ℕ) : ℝ) ≤ (ε : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr
      (mul_comm (ε : ℝ) ((2 * m + 1 : ℕ) : ℝ) ▸ hm'.le)
  exact (signedBottleneckDist_le_of_matching (ex65RefinedMatching m)).trans <|
    (ex65RefinedMatching_cost_le m).trans <|
      (ENNReal.ofReal_le_ofReal hm_lt).trans_eq ENNReal.ofReal_coe_nnreal

/-! ### 3. Triangle Inequality Discrepancy, Gluing Lemma, and Shared-Poset Composition -/

private theorem exists_mem_support_of_single_left {P Q : Type v} [PartialOrder P] [PartialOrder Q]
    {I₀ : ProdInterval P} (hnd : ¬ I₀.IsDiag) {c₂ : DiagramClass Q}
    (ν : Matching (Quotient.mk (diagEquivSetoid P) (Finsupp.single I₀ 1)) c₂) :
    ∃ K ∈ ν.diag.support, ProdInterval.map ν.leftMap K = I₀ :=
  mem_support_pushforward _ _ <| Finsupp.mem_support_iff.mpr <| by
    rw [(diagEquiv_iff _ _).mp ((diagramClass_mk_eq_iff _ _).mp ν.leftPush) I₀ hnd,
      Finsupp.single_eq_same]; omega

/-- **Source discrepancy (`main.tex:1040–1055`)**: the distinct-poset triangle inequality fails on
$P_1 = \{0, 2\}$, $P_2 = \{1\}$, $P_3 = \{100\}$ embedded in $\mathbb{R}$, with
$d_B([w_1], [w_2]) = 1$, $d_B([w_2], [w_3]) = 0$, and $d_B([w_1], [w_3]) = 100$. -/
theorem erratum_triangle_ineq_distinct_posets :
    let P₁ : Type := ({(0 : ℝ), 2} : Set ℝ)
    let P₂ : Type := ({(1 : ℝ)} : Set ℝ)
    let P₃ : Type := ({(100 : ℝ)} : Set ℝ)
    let w₁ : PersistenceDiagram P₁ :=
      Finsupp.single ⟨⟨0, by simp⟩, ⟨2, by simp⟩, show (0 : ℝ) ≤ 2 by norm_num⟩ 1
    let w₂ : PersistenceDiagram P₂ := 0
    let w₃ : PersistenceDiagram P₃ := 0
    let c₁ := Quotient.mk (diagEquivSetoid P₁) w₁
    let c₂ := Quotient.mk (diagEquivSetoid P₂) w₂
    let c₃ := Quotient.mk (diagEquivSetoid P₃) w₃
    bottleneckDist c₁ c₂ (Subtype.val : P₁ → ℝ) Subtype.val = 1 ∧
      bottleneckDist c₂ c₃ (Subtype.val : P₂ → ℝ) Subtype.val = 0 ∧
      bottleneckDist c₁ c₃ (Subtype.val : P₁ → ℝ) Subtype.val = 100 ∧
      bottleneckDist c₁ c₂ (Subtype.val : P₁ → ℝ) Subtype.val +
        bottleneckDist c₂ c₃ (Subtype.val : P₂ → ℝ) Subtype.val <
        bottleneckDist c₁ c₃ (Subtype.val : P₁ → ℝ) Subtype.val := by
  intro P₁ P₂ P₃ w₁ w₂ w₃ c₁ c₂ c₃
  let p0 : P₁ := ⟨0, by simp⟩; let q1 : P₂ := ⟨1, by simp⟩; let r100 : P₃ := ⟨100, by simp⟩
  let I02 : ProdInterval P₁ := ⟨p0, ⟨2, by simp⟩, show (0 : ℝ) ≤ 2 by norm_num⟩
  have hI02_nd : ¬ I02.IsDiag := fun h ↦
    absurd (congrArg Subtype.val ((ProdInterval.isDiag_iff _).mp h)) (by norm_num)
  have hsing : ∀ {Q : Type} [PartialOrder Q] [Subsingleton Q] (valQ : Q → ℝ) (q : Q)
      (b : ℝ≥0∞), edist (0 : ℝ) (valQ q) = b → edist (2 : ℝ) (valQ q) ≤ b →
      bottleneckDist c₁ (Quotient.mk (diagEquivSetoid Q) 0) (Subtype.val : P₁ → ℝ) valQ = b := by
    intro Q _ _ valQ q b h0 h2
    let ν₀ : Matching c₁ (Quotient.mk (diagEquivSetoid Q) 0) :=
      { Poset := P₁, diag := w₁, nonneg := single_one_nonneg _, leftMap := OrderHom.id
        rightMap := ⟨fun _ ↦ q, fun _ _ _ ↦ le_rfl⟩, leftPush := by rw [pushforward_map_id]
        rightPush := by
          rw [diagramClass_mk_eq_iff, diagEquiv_iff]
          exact fun J hJ ↦ absurd ((ProdInterval.isDiag_iff J).mpr (Subsingleton.elim _ _)) hJ }
    refine le_antisymm ((bottleneckDist_le_of_matching ν₀).trans
      (matchingCost_le_sup_poset _ _ ν₀ b fun ⟨_, hx⟩ ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> [exact h0.le; exact h2])) (le_iInf fun ν ↦ ?_)
    obtain ⟨K, hK, hKeq⟩ := exists_mem_support_of_single_left hI02_nd ν
    have hfst : (ν.leftMap K.fst : ℝ) = 0 := by
      simpa [I02, p0] using congrArg (fun I : ProdInterval P₁ ↦ (I.fst : ℝ)) hKeq
    exact (h0.symm.trans (by rw [hfst, Subsingleton.elim (ν.rightMap K.fst) q])).trans_le
      ((le_max_left _ _).trans (le_matchingCost_of_mem_support _ _ ν hK))
  have hbd12 : bottleneckDist c₁ c₂ (Subtype.val : P₁ → ℝ) Subtype.val = 1 :=
    hsing _ q1 1 (by rw [edist_dist, Real.dist_eq]; norm_num)
      (by rw [edist_dist, Real.dist_eq]; norm_num)
  have hbd13 : bottleneckDist c₁ c₃ (Subtype.val : P₁ → ℝ) Subtype.val = 100 :=
    hsing _ r100 100 (by rw [edist_dist, Real.dist_eq]; norm_num)
      (by rw [edist_dist, Real.dist_eq]; norm_num)
  let ν₂₃ : Matching c₂ c₃ :=
    { Poset := P₂, diag := 0, nonneg := fun _ ↦ le_rfl, leftMap := OrderHom.id
      rightMap := ⟨fun _ ↦ r100, fun _ _ _ ↦ le_rfl⟩
      leftPush := by rw [pushforward_zero], rightPush := by rw [pushforward_zero] }
  have hbd23 : bottleneckDist c₂ c₃ (Subtype.val : P₂ → ℝ) Subtype.val = 0 := le_antisymm
    ((bottleneckDist_le_of_matching ν₂₃).trans
      ((matchingCost_le_iff _ _ ν₂₃ 0).mpr fun _ hI ↦ by simp [ν₂₃] at hI)) bot_le
  refine ⟨hbd12, hbd23, hbd13, ?_⟩; rw [hbd12, hbd23, hbd13]; norm_num

/-- Fiber product poset $R \times_{P_2} S = \{(r, s) \in R \times S \mid f_2(r) = g_2(s)\}$
(`main.tex:1057`). -/
abbrev FiberPoset {R S P₂ : Type v} (f₂ : R → P₂) (g₂ : S → P₂) : Type v :=
  {p : R × S // f₂ p.1 = g₂ p.2}

/-- Left projection $\pi_R : R \times_{P_2} S \to_o R$. -/
def fiberFst {R S P₂ : Type v} [PartialOrder R] [PartialOrder S] (f₂ : R → P₂) (g₂ : S → P₂) :
    FiberPoset f₂ g₂ →o R := ⟨fun x ↦ x.1.1, fun _ _ h ↦ h.1⟩

/-- Right projection $\pi_S : R \times_{P_2} S \to_o S$. -/
def fiberSnd {R S P₂ : Type v} [PartialOrder R] [PartialOrder S] (f₂ : R → P₂) (g₂ : S → P₂) :
    FiberPoset f₂ g₂ →o S := ⟨fun x ↦ x.1.2, fun _ _ h ↦ h.2⟩

@[simp] theorem fiberFst_apply {R S P₂ : Type v} [PartialOrder R] [PartialOrder S]
    (f₂ : R → P₂) (g₂ : S → P₂) (x : FiberPoset f₂ g₂) : fiberFst f₂ g₂ x = x.1.1 := by rfl

@[simp] theorem fiberSnd_apply {R S P₂ : Type v} [PartialOrder R] [PartialOrder S]
    (f₂ : R → P₂) (g₂ : S → P₂) (x : FiberPoset f₂ g₂) : fiberSnd f₂ g₂ x = x.1.2 := by rfl

private theorem support_sub_single_subset {α : Type*} (w : α →₀ ℤ) {a : α}
    (ha : a ∈ w.support) : (w - Finsupp.single a 1).support ⊆ w.support := fun a' ha' ↦ by
  rcases eq_or_ne a' a with rfl | hne
  · exact ha
  · rw [Finsupp.mem_support_iff] at ha' ⊢; simpa [hne] using ha'

private theorem exists_gluing_diag {R S P₂ : Type v} [PartialOrder R] [PartialOrder S]
    [PartialOrder P₂] (f₂ : R →o P₂) (g₂ : S →o P₂) :
    ∀ (N : ℕ) (ν : PersistenceDiagram R) (η : PersistenceDiagram S),
      (∀ I : ProdInterval R, 0 ≤ ν I) → (∀ J : ProdInterval S, 0 ≤ η J) →
      pushforward (ProdInterval.map f₂) ν = pushforward (ProdInterval.map g₂) η →
      (∑ I ∈ ν.support, (ν I).toNat) = N →
      ∃ γ : PersistenceDiagram (FiberPoset f₂ g₂),
        (∀ K : ProdInterval (FiberPoset f₂ g₂), 0 ≤ γ K) ∧
        pushforward (ProdInterval.map (fiberFst f₂ g₂)) γ = ν ∧
        pushforward (ProdInterval.map (fiberSnd f₂ g₂)) γ = η ∧
        (∀ K ∈ γ.support,
          ProdInterval.map (fiberFst f₂ g₂) K ∈ ν.support ∧
            ProdInterval.map (fiberSnd f₂ g₂) K ∈ η.support) := by
  classical
  intro N; induction N with
  | zero =>
    intro ν η hν hη heq hsum
    have hν0 : ν = 0 := Finsupp.ext fun I ↦ by_contra fun h ↦ by
      rw [Finsupp.coe_zero, Pi.zero_apply] at h
      have h0 := Nat.eq_zero_of_le_zero (hsum ▸ Finset.single_le_sum (f := fun J ↦ (ν J).toNat)
        (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr h))
      have h1 := hν I; omega
    have hη0 : η = 0 := Finsupp.ext fun J ↦ by_contra fun h ↦ by
      rw [Finsupp.coe_zero, Pi.zero_apply] at h
      have h0 := (le_pushforward_of_nonneg _ hη J).trans_eq
        (by rw [← heq, hν0, pushforward_zero, Finsupp.zero_apply])
      have h1 := hη J; omega
    exact ⟨0, fun _ ↦ le_rfl, by rw [pushforward_zero, hν0], by rw [pushforward_zero, hη0],
      fun _ hK ↦ by simp at hK⟩
  | succ N ih =>
    intro ν η hν hη heq hsum
    obtain ⟨I, hI⟩ := (Finset.nonempty_iff_ne_empty (s := ν.support)).mpr fun he ↦ by
      rw [he, Finset.sum_empty] at hsum; omega
    have hIpos := lt_of_le_of_ne (hν I) (Ne.symm (Finsupp.mem_support_iff.mp hI))
    have hpf : 0 < pushforward (ProdInterval.map g₂) η (ProdInterval.map f₂ I) :=
      heq ▸ hIpos.trans_le (le_pushforward_of_nonneg _ hν I)
    rw [pushforward_apply] at hpf
    obtain ⟨J, hJmem⟩ := (Finset.nonempty_iff_ne_empty
      (s := η.support.filter fun J' ↦ ProdInterval.map g₂ J' = ProdInterval.map f₂ I)).mpr
      fun he ↦ by rw [he, Finset.sum_empty] at hpf; omega
    obtain ⟨hJ, hJK⟩ := Finset.mem_filter.mp hJmem
    have hJpos := lt_of_le_of_ne (hη J) (Ne.symm (Finsupp.mem_support_iff.mp hJ))
    let IJ : ProdInterval (FiberPoset f₂ g₂) :=
      ⟨⟨(I.fst, J.fst), by rw [← ProdInterval.map_fst f₂ I, ← ProdInterval.map_fst g₂ J, hJK]⟩,
       ⟨(I.snd, J.snd), by rw [← ProdInterval.map_snd f₂ I, ← ProdInterval.map_snd g₂ J, hJK]⟩,
       ⟨I.fst_le_snd, J.fst_le_snd⟩⟩
    let ν' := ν - Finsupp.single I 1; let η' := η - Finsupp.single J 1
    have hν' : ∀ I', 0 ≤ ν' I' := fun I' ↦ by
      rcases eq_or_ne I' I with rfl | _ <;> simp [ν', *]; omega
    have hη' : ∀ J', 0 ≤ η' J' := fun J' ↦ by
      rcases eq_or_ne J' J with rfl | _ <;> simp [η', *]; omega
    have heq' : pushforward (ProdInterval.map f₂) ν' = pushforward (ProdInterval.map g₂) η' := by
      simp only [ν', η', pushforward_sub, pushforward_single, heq, hJK]
    have hν'_sub := support_sub_single_subset ν hI; have hη'_sub := support_sub_single_subset η hJ
    have hsum' : (∑ I' ∈ ν'.support, (ν' I').toNat) = N := by
      have hsub := Finset.sum_subset (f := fun I' ↦ (ν' I').toNat) hν'_sub fun _ _ hn ↦ by
        rw [Finsupp.notMem_support_iff.mp hn]; rfl
      have hsplit := (Finset.add_sum_erase ν.support (fun I' ↦ (ν' I').toNat) hI).symm
      have her : (∑ I' ∈ ν.support.erase I, (ν' I').toNat) =
          ∑ I' ∈ ν.support.erase I, (ν I').toNat := Finset.sum_congr rfl fun I' hI' ↦ by
        dsimp only [ν']
        rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hI').1, sub_zero]
      have h1 : (ν I).toNat = 1 + (ν' I).toNat := by
        simp only [ν', Finsupp.sub_apply, Finsupp.single_eq_same]; omega
      rw [← Finset.add_sum_erase _ _ hI] at hsum
      rw [hsub, hsplit, her]; omega
    obtain ⟨γ', hγ'_nn, hγ'R, hγ'S, hγ'_supp⟩ := ih ν' η' hν' hη' heq' hsum'
    have hIJ_R : ProdInterval.map (fiberFst f₂ g₂) IJ = I := by ext <;> simp [IJ]
    have hIJ_S : ProdInterval.map (fiberSnd f₂ g₂) IJ = J := by ext <;> simp [IJ]
    refine ⟨γ' + Finsupp.single IJ 1, fun K ↦ add_nonneg (hγ'_nn K) (single_one_nonneg _ _),
      by rw [pushforward_add, pushforward_single, hγ'R, hIJ_R]; exact sub_add_cancel ν _,
      by rw [pushforward_add, pushforward_single, hγ'S, hIJ_S]; exact sub_add_cancel η _,
      fun K hK ↦ ?_⟩
    rcases Finset.mem_union.mp (Finsupp.support_add hK) with hK' | hKs
    · exact ⟨hν'_sub (hγ'_supp K hK').1, hη'_sub (hγ'_supp K hK').2⟩
    · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hKs)
      rw [hIJ_R, hIJ_S]; exact ⟨hI, hJ⟩

/-- Gluing of two matchings `ν` and `η` whose middle pushforwards coincide everywhere on $P_2$. -/
noncomputable def gluingMatching {P₁ P₂ P₃ : Type v}
    [PartialOrder P₁] [PartialOrder P₂] [PartialOrder P₃]
    {c₁ : DiagramClass P₁} {c₂ : DiagramClass P₂} {c₃ : DiagramClass P₃}
    (ν : Matching c₁ c₂) (η : Matching c₂ c₃)
    (heq : pushforward (ProdInterval.map ν.rightMap) ν.diag =
      pushforward (ProdInterval.map η.leftMap) η.diag) : Matching c₁ c₃ :=
  let h := exists_gluing_diag ν.rightMap η.leftMap
    (∑ I ∈ ν.diag.support, (ν.diag I).toNat) ν.diag η.diag ν.nonneg η.nonneg heq rfl
  { Poset := FiberPoset ν.rightMap η.leftMap, diag := h.choose, nonneg := h.choose_spec.1
    leftMap := ν.leftMap.comp (fiberFst ν.rightMap η.leftMap)
    rightMap := η.rightMap.comp (fiberSnd ν.rightMap η.leftMap)
    leftPush := by rw [pushforward_map_comp, h.choose_spec.2.1, ν.leftPush]
    rightPush := by rw [pushforward_map_comp, h.choose_spec.2.2.1, η.rightPush] }

theorem matchingCost_gluingMatching_le {P₁ P₂ P₃ : Type v}
    [PartialOrder P₁] [PartialOrder P₂] [PartialOrder P₃]
    {c₁ : DiagramClass P₁} {c₂ : DiagramClass P₂} {c₃ : DiagramClass P₃}
    (ν : Matching c₁ c₂) (η : Matching c₂ c₃)
    (heq : pushforward (ProdInterval.map ν.rightMap) ν.diag =
      pushforward (ProdInterval.map η.leftMap) η.diag)
    {X : Type w} [TopologicalSpace X] [WeakPseudoEMetricSpace X]
    (emb₁ : P₁ → X) (emb₂ : P₂ → X) (emb₃ : P₃ → X) :
    matchingCost emb₁ emb₃ (gluingMatching ν η heq) ≤
      matchingCost emb₁ emb₂ ν + matchingCost emb₂ emb₃ η := by
  let h := exists_gluing_diag ν.rightMap η.leftMap
    (∑ I ∈ ν.diag.support, (ν.diag I).toNat) ν.diag η.diag ν.nonneg η.nonneg heq rfl
  dsimp only [gluingMatching]; rw [matchingCost_le_iff]; intro K hK
  obtain ⟨hKI, hKJ⟩ := h.choose_spec.2.2.2 K hK
  have hI := le_matchingCost_of_mem_support emb₁ emb₂ ν hKI
  have hJ := le_matchingCost_of_mem_support emb₂ emb₃ η hKJ
  simp only [ProdInterval.map_fst, ProdInterval.map_snd, fiberFst_apply, fiberSnd_apply] at hI hJ
  refine ⟨(edist_triangle _ (emb₂ (ν.rightMap K.fst.1.1)) _).trans (add_le_add
      ((le_max_left _ _).trans hI) (by rw [K.fst.2]; exact (le_max_left _ _).trans hJ)),
    (edist_triangle _ (emb₂ (ν.rightMap K.snd.1.1)) _).trans (add_le_add
      ((le_max_right _ _).trans hI) (by rw [K.snd.2]; exact (le_max_right _ _).trans hJ))⟩

/-- **Proposition 6.8 (gluing version)**: when middle
pushforwards agree everywhere on $P_2$, `gluingMatching` yields a composite matching of cost
at most $\|\nu\| + \|\eta\|$. -/
theorem gluing_of_eq_middle_pushforward {P₁ P₂ P₃ : Type v}
    [PartialOrder P₁] [PartialOrder P₂] [PartialOrder P₃]
    {c₁ : DiagramClass P₁} {c₂ : DiagramClass P₂} {c₃ : DiagramClass P₃}
    (ν : Matching c₁ c₂) (η : Matching c₂ c₃)
    (heq : pushforward (ProdInterval.map ν.rightMap) ν.diag =
      pushforward (ProdInterval.map η.leftMap) η.diag)
    {X : Type w} [TopologicalSpace X] [WeakPseudoEMetricSpace X]
    (emb₁ : P₁ → X) (emb₂ : P₂ → X) (emb₃ : P₃ → X) :
    ∃ γ : Matching c₁ c₃,
      matchingCost emb₁ emb₃ γ ≤ matchingCost emb₁ emb₂ ν + matchingCost emb₂ emb₃ η :=
  ⟨gluingMatching ν η heq, matchingCost_gluingMatching_le ν η heq emb₁ emb₂ emb₃⟩

private noncomputable def diagPad {P : Type v} [PartialOrder P]
    (w₁ w₂ : PersistenceDiagram P) : PersistenceDiagram P := by
  classical
  exact ∑ K ∈ w₂.support.filter (fun K : ProdInterval P ↦ K.IsDiag),
    Finsupp.single K (max (w₂ K - w₁ K) 0)

private theorem diagPad_of_isDiag {P : Type v} [PartialOrder P] {w₁ w₂ : PersistenceDiagram P}
    (hw₁ : ∀ K, 0 ≤ w₁ K) {K : ProdInterval P} (hK : K.IsDiag) :
    diagPad w₁ w₂ K = max (w₂ K - w₁ K) 0 := by
  classical
  dsimp only [diagPad]; rw [Finset.sum_apply']
  simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_filter, Finsupp.mem_support_iff]
  split_ifs with h
  · rfl
  · have := hw₁ K; have : w₂ K = 0 := Classical.byContradiction fun hne ↦ h ⟨hne, hK⟩; omega

private theorem diagPad_of_not_isDiag {P : Type v} [PartialOrder P]
    (w₁ w₂ : PersistenceDiagram P) {K : ProdInterval P} (hK : ¬ K.IsDiag) :
    diagPad w₁ w₂ K = 0 := by
  classical
  dsimp only [diagPad]; rw [Finset.sum_apply']
  exact Finset.sum_eq_zero fun J hJ ↦ by
    simp [show J ≠ K from fun heq ↦ hK (heq ▸ (Finset.mem_filter.mp hJ).2)]

private theorem diagPad_nonneg {P : Type v} [PartialOrder P]
    (w₁ w₂ : PersistenceDiagram P) (K : ProdInterval P) : 0 ≤ diagPad w₁ w₂ K := by
  classical
  dsimp only [diagPad]; rw [Finset.sum_apply']
  refine Finset.sum_nonneg fun J _ ↦ ?_
  simp only [Finsupp.single_apply]; split_ifs <;> [exact le_max_right _ _; exact le_rfl]

private theorem add_diagPad_eq {P : Type v} [PartialOrder P]
    {w₁ w₂ : PersistenceDiagram P} (hw₁ : ∀ K, 0 ≤ w₁ K) (hw₂ : ∀ K, 0 ≤ w₂ K)
    (heq : DiagEquiv w₁ w₂) : w₁ + diagPad w₁ w₂ = w₂ + diagPad w₂ w₁ := by
  ext K; simp only [Finsupp.add_apply]; by_cases h : K.IsDiag
  · rw [diagPad_of_isDiag hw₁ h, diagPad_of_isDiag hw₂ h]; omega
  · rw [diagPad_of_not_isDiag _ _ h, diagPad_of_not_isDiag _ _ h, add_zero, add_zero]
    exact (diagEquiv_iff _ _).mp heq K h

private def sumElimHom {R P Q : Type v} [PartialOrder R] [PartialOrder P] [PartialOrder Q]
    (f : R →o Q) (g : P →o Q) : R ⊕ P →o Q :=
  ⟨Sum.elim f g, fun x y h ↦ by
    cases x <;> cases y <;> first | exact f.monotone (Sum.inl_le_inl_iff.mp h) |
      exact g.monotone (Sum.inr_le_inr_iff.mp h) | cases h⟩

private theorem pushforward_sumElim {R P : Type v} [PartialOrder R] [PartialOrder P]
    (f : R →o P) (ν : PersistenceDiagram R) (pad : PersistenceDiagram P) :
    pushforward (ProdInterval.map (sumElimHom f OrderHom.id))
      (pushforward (ProdInterval.map ⟨Sum.inl, fun _ _ ↦ Sum.inl_le_inl_iff.mpr⟩) ν +
        pushforward (ProdInterval.map ⟨Sum.inr, fun _ _ ↦ Sum.inr_le_inr_iff.mpr⟩) pad) =
      pushforward (ProdInterval.map f) ν + pad := by
  rw [pushforward_add, ← pushforward_map_comp, ← pushforward_map_comp]
  exact congrArg₂ (· + ·) rfl (pushforward_map_id pad)

private noncomputable def padMatching {P : Type v} [PartialOrder P] {c₁ c₂ : DiagramClass P}
    (ν : Matching c₁ c₂) (pad : PersistenceDiagram P) (hpad_nn : ∀ K, 0 ≤ pad K)
    (hpad_zero : DiagEquiv pad 0) : Matching c₁ c₂ where
  Poset := ν.Poset ⊕ P
  diag := pushforward (ProdInterval.map ⟨Sum.inl, fun _ _ ↦ Sum.inl_le_inl_iff.mpr⟩) ν.diag +
    pushforward (ProdInterval.map ⟨Sum.inr, fun _ _ ↦ Sum.inr_le_inr_iff.mpr⟩) pad
  nonneg := fun I ↦ add_nonneg (pushforward_nonneg _ ν.nonneg I) (pushforward_nonneg _ hpad_nn I)
  leftMap := sumElimHom ν.leftMap OrderHom.id
  rightMap := sumElimHom ν.rightMap OrderHom.id
  leftPush := by
    rw [pushforward_sumElim]
    exact ((diagramClass_mk_eq_iff _ _).mpr (by simpa using (DiagEquiv.refl _).add hpad_zero)).trans
      ν.leftPush
  rightPush := by
    rw [pushforward_sumElim]
    exact ((diagramClass_mk_eq_iff _ _).mpr (by simpa using (DiagEquiv.refl _).add hpad_zero)).trans
      ν.rightPush

private theorem pushforward_padMatching_left {P : Type v} [PartialOrder P]
    {c₁ c₂ : DiagramClass P} (ν : Matching c₁ c₂) (pad : PersistenceDiagram P)
    (hpad_nn : ∀ K, 0 ≤ pad K) (hpad_zero : DiagEquiv pad 0) :
    pushforward (ProdInterval.map (padMatching ν pad hpad_nn hpad_zero).leftMap)
      (padMatching ν pad hpad_nn hpad_zero).diag =
      pushforward (ProdInterval.map ν.leftMap) ν.diag + pad := by
  exact pushforward_sumElim ν.leftMap ν.diag pad

private theorem pushforward_padMatching_right {P : Type v} [PartialOrder P]
    {c₁ c₂ : DiagramClass P} (ν : Matching c₁ c₂) (pad : PersistenceDiagram P)
    (hpad_nn : ∀ K, 0 ≤ pad K) (hpad_zero : DiagEquiv pad 0) :
    pushforward (ProdInterval.map (padMatching ν pad hpad_nn hpad_zero).rightMap)
      (padMatching ν pad hpad_nn hpad_zero).diag =
      pushforward (ProdInterval.map ν.rightMap) ν.diag + pad := by
  exact pushforward_sumElim ν.rightMap ν.diag pad

private theorem matchingCost_padMatching_le {P : Type v} [PartialOrder P] {c₁ c₂ : DiagramClass P}
    (ν : Matching c₁ c₂) (pad : PersistenceDiagram P) (hpad_nn : ∀ K, 0 ≤ pad K)
    (hpad_zero : DiagEquiv pad 0) {X : Type w} [TopologicalSpace X] [WeakPseudoEMetricSpace X]
    (emb : P → X) :
    matchingCost emb emb (padMatching ν pad hpad_nn hpad_zero) ≤ matchingCost emb emb ν := by
  classical
  dsimp only [padMatching]; rw [matchingCost_le_iff]; intro K hK
  rcases Finset.mem_union.mp (Finsupp.support_add hK) with hL | hR
  · obtain ⟨I, hI, rfl⟩ := mem_support_pushforward _ _ hL
    simp only [ProdInterval.map_fst, ProdInterval.map_snd]
    change edist (emb (ν.leftMap I.fst)) (emb (ν.rightMap I.fst)) ≤ _ ∧
      edist (emb (ν.leftMap I.snd)) (emb (ν.rightMap I.snd)) ≤ _
    have hc := le_matchingCost_of_mem_support emb emb ν hI
    exact ⟨(le_max_left _ _).trans hc, (le_max_right _ _).trans hc⟩
  · obtain ⟨J, _, rfl⟩ := mem_support_pushforward _ _ hR
    simp only [ProdInterval.map_fst, ProdInterval.map_snd]
    change edist (emb J.fst) (emb J.fst) ≤ _ ∧ edist (emb J.snd) (emb J.snd) ≤ _
    exact ⟨by rw [edist_self]; exact bot_le, by rw [edist_self]; exact bot_le⟩

/-- Composition `ν.comp η` on a shared poset $P$. -/
noncomputable def Matching.comp {P : Type v} [PartialOrder P] {c₁ c₂ c₃ : DiagramClass P}
    (ν : Matching c₁ c₂) (η : Matching c₂ c₃) : Matching c₁ c₃ :=
  let wν := pushforward (ProdInterval.map ν.rightMap) ν.diag
  let wη := pushforward (ProdInterval.map η.leftMap) η.diag
  have hdiag : ∀ a b : PersistenceDiagram P, DiagEquiv (diagPad a b) 0 := fun _ _ ↦
    (diagEquiv_iff _ _).mpr fun _ h ↦ (diagPad_of_not_isDiag _ _ h).trans Finsupp.zero_apply.symm
  gluingMatching
    (padMatching ν (diagPad wν wη) (diagPad_nonneg _ _) (hdiag wν wη))
    (padMatching η (diagPad wη wν) (diagPad_nonneg _ _) (hdiag wη wν))
    (by
      rw [pushforward_padMatching_right, pushforward_padMatching_left]
      exact add_diagPad_eq (pushforward_nonneg _ ν.nonneg) (pushforward_nonneg _ η.nonneg)
        ((diagramClass_mk_eq_iff _ _).mp (ν.rightPush.trans η.leftPush.symm)))

theorem matchingCost_comp_le {P : Type v} [PartialOrder P] {c₁ c₂ c₃ : DiagramClass P}
    (ν : Matching c₁ c₂) (η : Matching c₂ c₃) {X : Type w} [TopologicalSpace X]
    [WeakPseudoEMetricSpace X] (emb : P → X) :
    matchingCost emb emb (ν.comp η) ≤ matchingCost emb emb ν + matchingCost emb emb η := by
  dsimp only [Matching.comp]
  exact (matchingCost_gluingMatching_le _ _ _ emb emb emb).trans
    (add_le_add (matchingCost_padMatching_le _ _ _ _ emb)
      (matchingCost_padMatching_le _ _ _ _ emb))

/-- **Proposition 6.8 (shared-poset triangle inequality)**:
$d_B(c_1, c_3) \le d_B(c_1, c_2) + d_B(c_2, c_3)$ on a shared poset $P$. -/
theorem bottleneckDist_triangle {P : Type v} [PartialOrder P]
    (c₁ c₂ c₃ : DiagramClass P) {X : Type w} [TopologicalSpace X] [WeakPseudoEMetricSpace X]
    (emb : P → X) :
    bottleneckDist c₁ c₃ emb emb ≤
      bottleneckDist c₁ c₂ emb emb + bottleneckDist c₂ c₃ emb emb := by
  by_cases h1 : bottleneckDist c₁ c₂ emb emb = ⊤
  · rw [h1, top_add]; exact le_top
  · by_cases h2 : bottleneckDist c₂ c₃ emb emb = ⊤
    · rw [h2, add_top]; exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hhalf : (0 : ℝ≥0∞) < ↑(ε / 2) := ENNReal.coe_pos.mpr (half_pos hε)
      obtain ⟨ν, hν⟩ := iInf_lt_iff.mp (ENNReal.lt_add_right h1 hhalf.ne')
      obtain ⟨η, hη⟩ := iInf_lt_iff.mp (ENNReal.lt_add_right h2 hhalf.ne')
      have hsum : (↑(ε / 2) : ℝ≥0∞) + ↑(ε / 2) = ↑ε := by rw [← ENNReal.coe_add, add_halves]
      calc bottleneckDist c₁ c₃ emb emb
          ≤ matchingCost emb emb (ν.comp η) := bottleneckDist_le_of_matching (ν.comp η)
        _ ≤ matchingCost emb emb ν + matchingCost emb emb η := matchingCost_comp_le ν η emb
        _ ≤ (bottleneckDist c₁ c₂ emb emb + ↑(ε / 2)) +
              (bottleneckDist c₂ c₃ emb emb + ↑(ε / 2)) := add_le_add hν.le hη.le
        _ = bottleneckDist c₁ c₂ emb emb + bottleneckDist c₂ c₃ emb emb + ↑ε := by
          rw [add_add_add_comm, hsum]

/-- List-folding triangle inequality for finite chains `a :: b :: cs` on a shared poset $P$. -/
theorem bottleneckDist_chain_le {P : Type v} [PartialOrder P] {X : Type w}
    [TopologicalSpace X] [WeakPseudoEMetricSpace X] (emb : P → X)
    (a b : DiagramClass P) (cs : List (DiagramClass P)) :
    bottleneckDist a ((b :: cs).getLast (List.cons_ne_nil b cs)) emb emb ≤
      ((a :: b :: cs).zipWith (fun x y ↦ bottleneckDist x y emb emb) (b :: cs)).sum := by
  induction cs generalizing a b with
  | nil => simp
  | cons c t ih =>
    simp only [List.zipWith_cons_cons, List.sum_cons]
    exact (bottleneckDist_triangle a b ((c :: t).getLast (List.cons_ne_nil c t)) emb).trans
      (add_le_add le_rfl (ih b c))

/-- Range-indexed triangle inequality for `c 0, ..., c n` on a shared poset $P$. -/
theorem bottleneckDist_range_chain_le {P : Type v} [PartialOrder P] {X : Type w}
    [TopologicalSpace X] [WeakPseudoEMetricSpace X] (emb : P → X)
    (c : ℕ → DiagramClass P) (n : ℕ)
    (hc₀ : ∃ w : PersistenceDiagram P,
      Quotient.mk (diagEquivSetoid P) w = c 0 ∧ ∀ I : ProdInterval P, 0 ≤ w I) :
    bottleneckDist (c 0) (c n) emb emb ≤
      ∑ i ∈ Finset.range n, bottleneckDist (c i) (c (i + 1)) emb emb := by
  induction n with
  | zero => rw [Finset.range_zero, Finset.sum_empty, bottleneckDist_self_of_nonneg emb hc₀]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (bottleneckDist_triangle (c 0) (c n) (c (n + 1)) emb).trans (add_le_add ih le_rfl)

/-! ### 4. Example 6.9: Composing Matchings -/

/-- Diagram $w_1 = \delta_{[0, 3]} + \delta_{[1, 2]}$ on $[0, \infty)$ in Example 6.9. -/
noncomputable def ex68W1 : PersistenceDiagram ℝ≥0 :=
  Finsupp.single ⟨0, 3, by norm_num⟩ 1 + Finsupp.single ⟨1, 2, by norm_num⟩ 1

/-- Diagram $w_2 = 2\delta_{[1, 3]}$ on $[0, \infty)$ in Example 6.9. -/
noncomputable def ex68W2 : PersistenceDiagram ℝ≥0 := Finsupp.single ⟨1, 3, by norm_num⟩ 2

/-- Diagram $w_3 = \delta_{[1, 4]} + \delta_{[2, 3]}$ on $[0, \infty)$ in Example 6.9. -/
noncomputable def ex68W3 : PersistenceDiagram ℝ≥0 :=
  Finsupp.single ⟨1, 4, by norm_num⟩ 1 + Finsupp.single ⟨2, 3, by norm_num⟩ 1

private noncomputable def ex68NuDiag : PersistenceDiagram (ℝ≥0 × ℝ≥0) :=
  Finsupp.single ⟨(0, 1), (3, 3), ⟨by norm_num, by norm_num⟩⟩ 1 +
    Finsupp.single ⟨(1, 1), (2, 3), ⟨by norm_num, by norm_num⟩⟩ 1

private noncomputable def ex68EtaDiag : PersistenceDiagram (ℝ≥0 × ℝ≥0) :=
  Finsupp.single ⟨(1, 1), (3, 4), ⟨by norm_num, by norm_num⟩⟩ 1 +
    Finsupp.single ⟨(1, 2), (3, 3), ⟨by norm_num, by norm_num⟩⟩ 1

private theorem ex68NuDiag_push_fst :
    pushforward (ProdInterval.map OrderHom.fst) ex68NuDiag = ex68W1 := by
  dsimp only [ex68NuDiag, ex68W1]; rw [pushforward_add, pushforward_single, pushforward_single]
  congr 2 <;> ext <;> simp

private theorem ex68NuDiag_push_snd :
    pushforward (ProdInterval.map OrderHom.snd) ex68NuDiag = ex68W2 := by
  dsimp only [ex68NuDiag, ex68W2]; rw [show (2 : ℤ) = 1 + 1 by norm_num, Finsupp.single_add,
    pushforward_add, pushforward_single, pushforward_single]; congr 2 <;> ext <;> simp

private theorem ex68EtaDiag_push_fst :
    pushforward (ProdInterval.map OrderHom.fst) ex68EtaDiag = ex68W2 := by
  dsimp only [ex68EtaDiag, ex68W2]; rw [show (2 : ℤ) = 1 + 1 by norm_num, Finsupp.single_add,
    pushforward_add, pushforward_single, pushforward_single]; congr 2 <;> ext <;> simp

private theorem ex68EtaDiag_push_snd :
    pushforward (ProdInterval.map OrderHom.snd) ex68EtaDiag = ex68W3 := by
  dsimp only [ex68EtaDiag, ex68W3]; rw [pushforward_add, pushforward_single, pushforward_single]
  congr 2 <;> ext <;> simp

/-- Explicit matching $\nu$ between $[w_1]$ and $[w_2]$ in Example 6.9
(`composing-matchings.pdf`). -/
noncomputable def ex68Nu :
    Matching (Quotient.mk (diagEquivSetoid ℝ≥0) ex68W1)
      (Quotient.mk (diagEquivSetoid ℝ≥0) ex68W2) :=
  Matching.ofDiagram ex68NuDiag
    (fun _ ↦ add_nonneg (single_one_nonneg _ _) (single_one_nonneg _ _))
    OrderHom.fst OrderHom.snd (by rw [ex68NuDiag_push_fst]) (by rw [ex68NuDiag_push_snd])

/-- Explicit matching $\eta$ between $[w_2]$ and $[w_3]$ in Example 6.9
(`composing-matchings.pdf`). -/
noncomputable def ex68Eta :
    Matching (Quotient.mk (diagEquivSetoid ℝ≥0) ex68W2)
      (Quotient.mk (diagEquivSetoid ℝ≥0) ex68W3) :=
  Matching.ofDiagram ex68EtaDiag
    (fun _ ↦ add_nonneg (single_one_nonneg _ _) (single_one_nonneg _ _))
    OrderHom.fst OrderHom.snd (by rw [ex68EtaDiag_push_fst]) (by rw [ex68EtaDiag_push_snd])

private theorem ex68_cost_eq_one {w₁ w₂ : PersistenceDiagram ℝ≥0}
    (I₁ I₂ : ProdInterval (ℝ≥0 × ℝ≥0))
    (hd_nn : ∀ I, 0 ≤ ((Finsupp.single I₁ (1 : ℤ) + Finsupp.single I₂ 1 :
      PersistenceDiagram (ℝ≥0 × ℝ≥0)) I))
    (h₁ : DiagEquiv (pushforward (ProdInterval.map OrderHom.fst)
      (Finsupp.single I₁ (1 : ℤ) + Finsupp.single I₂ 1)) w₁)
    (h₂ : DiagEquiv (pushforward (ProdInterval.map OrderHom.snd)
      (Finsupp.single I₁ (1 : ℤ) + Finsupp.single I₂ 1)) w₂)
    (h1 : |(I₁.fst.1 : ℝ) - I₁.fst.2| ≤ 1 ∧ |(I₁.snd.1 : ℝ) - I₁.snd.2| ≤ 1)
    (h2 : |(I₂.fst.1 : ℝ) - I₂.fst.2| ≤ 1 ∧ |(I₂.snd.1 : ℝ) - I₂.snd.2| ≤ 1)
    (hlow : |(I₁.fst.1 : ℝ) - I₁.fst.2| = 1 ∨ |(I₁.snd.1 : ℝ) - I₁.snd.2| = 1) :
    matchingCost (NNReal.toReal : ℝ≥0 → ℝ) NNReal.toReal
      (Matching.ofDiagram (Finsupp.single I₁ (1 : ℤ) + Finsupp.single I₂ 1)
        hd_nn OrderHom.fst OrderHom.snd h₁ h₂) = 1 := by
  classical
  have to_ed : ∀ a b : ℝ≥0, |(a : ℝ) - b| ≤ 1 → edist (a : ℝ) (b : ℝ) ≤ 1 := fun a b h ↦ by
    rw [edist_dist, Real.dist_eq]; exact ENNReal.ofReal_le_one.mpr h
  refine le_antisymm ?_ ?_
  · rw [matchingCost_le_iff]; intro (I : ProdInterval (ℝ≥0 × ℝ≥0)) hI
    change I ∈ (Finsupp.single I₁ (1 : ℤ) + Finsupp.single I₂ 1).support at hI
    rcases Finset.mem_union.mp (Finsupp.support_add hI) with h | h <;>
      obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
    · exact ⟨to_ed _ _ h1.1, to_ed _ _ h1.2⟩
    · exact ⟨to_ed _ _ h2.1, to_ed _ _ h2.2⟩
  · have hmem : I₁ ∈ (Matching.ofDiagram (Finsupp.single I₁ (1 : ℤ) + Finsupp.single I₂ 1)
        hd_nn OrderHom.fst OrderHom.snd h₁ h₂).diag.support := by
      change I₁ ∈ (Finsupp.single I₁ (1 : ℤ) + Finsupp.single I₂ 1).support
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
      have := single_one_nonneg I₂ I₁; omega
    have hm := le_matchingCost_of_mem_support (NNReal.toReal : ℝ≥0 → ℝ) NNReal.toReal
      (Matching.ofDiagram (Finsupp.single I₁ (1 : ℤ) + Finsupp.single I₂ 1)
        hd_nn OrderHom.fst OrderHom.snd h₁ h₂) hmem
    change max (edist (I₁.fst.1 : ℝ) (I₁.fst.2 : ℝ))
        (edist (I₁.snd.1 : ℝ) (I₁.snd.2 : ℝ)) ≤ _ at hm
    rw [edist_dist, Real.dist_eq, edist_dist, Real.dist_eq] at hm
    rcases hlow with h | h
    · simpa [h] using (le_max_left _ _).trans hm
    · simpa [h] using (le_max_right _ _).trans hm

theorem ex68Nu_cost_eq_one : matchingCost (NNReal.toReal : ℝ≥0 → ℝ) NNReal.toReal ex68Nu = 1 := by
  dsimp only [ex68Nu, ex68NuDiag]
  exact ex68_cost_eq_one _ _ _ _ _ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (Or.inl (by norm_num))

theorem ex68Eta_cost_eq_one :
    matchingCost (NNReal.toReal : ℝ≥0 → ℝ) NNReal.toReal ex68Eta = 1 := by
  dsimp only [ex68Eta, ex68EtaDiag]
  exact ex68_cost_eq_one _ _ _ _ _ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (Or.inr (by norm_num))

/-- Glued matching between $[w_1]$ and $[w_3]$ in Example 6.9 (`composing-matchings.pdf`). -/
noncomputable def ex68Gamma :
    Matching (Quotient.mk (diagEquivSetoid ℝ≥0) ex68W1)
      (Quotient.mk (diagEquivSetoid ℝ≥0) ex68W3) :=
  gluingMatching ex68Nu ex68Eta (ex68NuDiag_push_snd.trans ex68EtaDiag_push_fst.symm)

theorem ex68Gamma_cost_le_two :
    matchingCost (NNReal.toReal : ℝ≥0 → ℝ) NNReal.toReal ex68Gamma ≤ 2 :=
  (matchingCost_gluingMatching_le _ _ _ _ _ _).trans_eq <| by
    rw [ex68Nu_cost_eq_one, ex68Eta_cost_eq_one]; norm_num

/-! ### 5. Existence of Matchings (Proposition 6.10) -/

/-- **Proposition 6.10**: for nonempty posets $P$ and $Q$,
a matching between `c₁` and `c₂` exists iff both classes admit nonnegative representatives. -/
theorem exists_matching_iff_nonneg {P Q : Type v} [PartialOrder P] [PartialOrder Q]
    [Nonempty P] [Nonempty Q] (c₁ : DiagramClass P) (c₂ : DiagramClass Q) :
    Nonempty (Matching c₁ c₂) ↔
      (∃ w₁ : PersistenceDiagram P,
        Quotient.mk (diagEquivSetoid P) w₁ = c₁ ∧ ∀ I : ProdInterval P, 0 ≤ w₁ I) ∧
      (∃ w₂ : PersistenceDiagram Q,
        Quotient.mk (diagEquivSetoid Q) w₂ = c₂ ∧ ∀ J : ProdInterval Q, 0 ≤ w₂ J) := by
  classical
  refine ⟨fun ⟨ν⟩ ↦ ⟨⟨_, ν.leftPush, pushforward_nonneg _ ν.nonneg⟩,
    ⟨_, ν.rightPush, pushforward_nonneg _ ν.nonneg⟩⟩, ?_⟩
  rintro ⟨⟨w₁, hw₁_eq, hw₁_nn⟩, ⟨w₂, hw₂_eq, hw₂_nn⟩⟩
  let c₀ : DiagramClass (PUnit.{v + 1}) := Quotient.mk (diagEquivSetoid (PUnit.{v + 1})) 0
  have hto : ∀ {A : Type v} [PartialOrder A] [Nonempty A] {c : DiagramClass A}
      {w : PersistenceDiagram A}, Quotient.mk (diagEquivSetoid A) w = c →
      (∀ I, 0 ≤ w I) → ∀ N : ℤ, 0 ≤ N → ∃ ν : Matching c c₀, pushforward
        (ProdInterval.map ν.rightMap) ν.diag (ProdInterval.diag PUnit.unit) =
        (w.sum fun _ v ↦ v) + N := fun {A} _ _ {c} {w} hc hw N hN ↦ by
    let a₀ := Classical.arbitrary A
    let fA : A →o PUnit.{v + 1} := ⟨fun _ ↦ PUnit.unit, fun _ _ _ ↦ le_rfl⟩
    let w' := w + Finsupp.single (ProdInterval.diag a₀) N
    refine ⟨{ Poset := A, diag := w', leftMap := OrderHom.id, rightMap := fA
              nonneg := fun I ↦ add_nonneg (hw I)
                (by by_cases h : ProdInterval.diag a₀ = I <;> simp [h, hN])
              leftPush := by
                rw [pushforward_map_id, ← hc, diagramClass_mk_eq_iff, diagEquiv_iff]; intro I hI
                simp [w', show ProdInterval.diag a₀ ≠ I from
                  fun h ↦ hI (h ▸ ProdInterval.isDiag_diag a₀)]
              rightPush := by
                rw [diagramClass_mk_eq_iff, diagEquiv_iff]
                exact fun K hK ↦
                  absurd ((ProdInterval.isDiag_iff K).mpr (Subsingleton.elim _ _)) hK }, ?_⟩
    change pushforward (ProdInterval.map fA) w' (ProdInterval.diag PUnit.unit) = _
    rw [pushforward_apply, Finset.filter_true_of_mem fun I _ ↦ by ext]
    change w'.sum (fun _ v ↦ v) = _
    rw [Finsupp.sum_add_index (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  obtain ⟨ν₁, hν₁⟩ :=
    hto hw₁_eq hw₁_nn (w₂.sum fun _ v ↦ v) (Finsupp.sum_nonneg fun _ _ ↦ hw₂_nn _)
  obtain ⟨ν₂, hν₂⟩ :=
    hto hw₂_eq hw₂_nn (w₁.sum fun _ v ↦ v) (Finsupp.sum_nonneg fun _ _ ↦ hw₁_nn _)
  refine ⟨gluingMatching ν₁ ν₂.symm ?_⟩
  ext K; rw [show K = ProdInterval.diag PUnit.unit by ext]
  change _ = pushforward (ProdInterval.map ν₂.rightMap) ν₂.diag (ProdInterval.diag PUnit.unit)
  exact hν₁.trans (by rw [hν₂, add_comm])

/-- Witness showing why Proposition 6.10 (`exists_matching_iff_nonneg`) requires
`[Nonempty P] [Nonempty Q]`: between the zero diagram on `Empty` and the single off-diagonal bar
`δ_{[false, true]}` on `Bool`, both classes admit nonnegative representatives yet no matching
exists. -/
theorem erratum_exists_matching_empty_counterexample :
    ∃ (w₁ : PersistenceDiagram Empty) (w₂ : PersistenceDiagram Bool),
      (∀ I, 0 ≤ w₁ I) ∧ (∀ J, 0 ≤ w₂ J) ∧
      IsEmpty (Matching (Quotient.mk (diagEquivSetoid Empty) w₁)
        (Quotient.mk (diagEquivSetoid Bool) w₂)) := by
  let w₁ : PersistenceDiagram Empty := 0
  let J₀ : ProdInterval Bool := ⟨false, true, by decide⟩
  let w₂ : PersistenceDiagram Bool := Finsupp.single J₀ 1
  refine ⟨w₁, w₂, fun _ ↦ le_rfl, fun J ↦ ?_, ⟨fun ν ↦ ?_⟩⟩
  · by_cases h : J₀ = J <;> simp [w₂, h]
  · have hJ₀ : ¬ J₀.IsDiag := by simp [J₀, ProdInterval.isDiag_iff]
    have hEq := (diagEquiv_iff _ _).mp ((diagramClass_mk_eq_iff _ _).mp ν.rightPush) J₀ hJ₀
    have hnz : pushforward (ProdInterval.map ν.rightMap) ν.diag J₀ ≠ 0 := by
      rw [hEq]; simp [w₂]
    have hmem : J₀ ∈ (pushforward (ProdInterval.map ν.rightMap) ν.diag).support :=
      Finsupp.mem_support_iff.mpr hnz
    obtain ⟨I, _, _⟩ := mem_support_pushforward _ _ hmem
    exact Empty.elim (ν.leftMap I.fst)

end Papers.arxiv_2201_06650
