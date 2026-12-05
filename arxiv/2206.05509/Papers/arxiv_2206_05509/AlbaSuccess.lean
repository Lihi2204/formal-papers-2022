module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguang Zhao,
   "Correspondence and Canonicity Theory of Quasi-Inequalities and \Pi_2-Statements
   in Modal Subordination Algebras", arXiv:2206.05509 (v1),
   https://arxiv.org/abs/2206.05509. Original paper copyright (c) 2022 Zhiguang Zhao,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2206_05509.AlbaSoundness
public import Papers.arxiv_2206_05509.InductiveQuasi

/-!
# Success and Topologically Correct Executions of $\mathsf{ALBA}$

Formalizes Section 8 (Success Theorem for inductive quasi-inequalities), Section 9.2 (Topologically
Correct Executions Theorem for restricted inductive quasi-inequalities), and Part II Section 16
(topological correctness for Skeleton consequents) of `arXiv:2206.05509v1`
(`Modal_Subord_Algebra.tex`, lines 1440–1638, 1738–1788, 2373–2401).

Main theorems: `stage1_definite_inductive`, `stage1_definite_restricted_inductive`,
`stage1_skeleton_consequents`, `first_approximation_definite`, `stage2_approx_pos`,
`stage2_approx_neg`, `stage2_approx_slrSkeleton_pos`, `stage2_approx_slrSkeleton_neg`,
`stage2_solvable_residuation`, `stage2_ackermann_loop`, `alba_success_of_isInductive`,
`alba_success`, `alba_success_fo_correspondent`, `alba_topologicallyCorrect_execution`, and
`alba_topologicallyCorrect_execution_skeleton_consequents`. Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2206_05509.ModalSubord

open FirstOrder FirstOrder.Language

universe u v w

variable {P : Type u} {N : Type v}

/-! ## Section 1: Stage 1 Distribution and Definite Inductive Reduction -/

section Stage1Distribution

variable {allowBlack skel : Bool} {active : Set P} {Ω : P → P → Prop} {ε : OrderType P}

/-- `IsSplitTree Q s φ` holds when `φ` is built from leaves satisfying `Q` using only `or`
(`s = .pos`) or only `and` (`s = .neg`), ready for Stage 1 splitting. -/
inductive IsSplitTree (Q : HybridFormula P N → Prop) : Polarity → HybridFormula P N → Prop
  /-- A leaf formula satisfying `Q`. -/
  | leaf {s : Polarity} {φ : HybridFormula P N} : Q φ → IsSplitTree Q s φ
  /-- Positive disjunction node combining two positive split trees. -/
  | posOr {φ ψ : HybridFormula P N} :
      IsSplitTree Q .pos φ → IsSplitTree Q .pos ψ → IsSplitTree Q .pos (.or φ ψ)
  /-- Negative conjunction node combining two negative split trees. -/
  | negAnd {φ ψ : HybridFormula P N} :
      IsSplitTree Q .neg φ → IsSplitTree Q .neg ψ → IsSplitTree Q .neg (.and φ ψ)

/-- Reflexive-transitive closure of `DistribStep` preserves `HasNoBlack`. -/
theorem hasNoBlack_of_distribReduces {s : Polarity} {φ φ' : HybridFormula P N}
    (h : Relation.ReflTransGen (DistribStep allowBlack s) φ φ') (hnb : φ.HasNoBlack) :
    φ'.HasNoBlack := by
  induction h with | refl => exact hnb | tail _ hs ih => exact hasNoBlack_of_distribStep hs ih

/-- Reflexive-transitive closure of `DistribStep` preserves `HasNoNominals`. -/
theorem hasNoNominals_of_distribReduces {s : Polarity} {φ φ' : HybridFormula P N}
    (h : Relation.ReflTransGen (DistribStep allowBlack s) φ φ') (hnn : φ.HasNoNominals) :
    φ'.HasNoNominals := by
  induction h with | refl => exact hnn | tail _ hs ih => exact hasNoNominals_of_distribStep hs ih

/-- Reflexive-transitive closure of `DistribStep` preserves `HasNoDotted`. -/
theorem hasNoDotted_of_distribReduces {s : Polarity} {φ φ' : HybridFormula P N}
    (h : Relation.ReflTransGen (DistribStep allowBlack s) φ φ') (hnd : φ.HasNoDotted) :
    φ'.HasNoDotted := by
  induction h with | refl => exact hnd | tail _ hs ih => exact hasNoDotted_of_distribStep hs ih

/-- Reflexive-transitive closure of `DistribStep` preserves `IsSyntacticallySigned t`. -/
theorem isSyntacticallySigned_of_distribReduces {s t : Polarity} {φ φ' : HybridFormula P N}
    (h : Relation.ReflTransGen (DistribStep allowBlack s) φ φ')
    (hs : φ.IsSyntacticallySigned t) : φ'.IsSyntacticallySigned t := by
  induction h with
  | refl => exact hs | tail _ hstep ih => exact isSyntacticallySigned_of_distribStep hstep ih

private lemma distribReduces_lift {s₁ s₂ : Polarity} (F : HybridFormula P N → HybridFormula P N)
    (hcong : ∀ {a b}, DistribStep allowBlack s₁ a b → DistribStep allowBlack s₂ (F a) (F b))
    {φ φ' : HybridFormula P N} (h : Relation.ReflTransGen (DistribStep allowBlack s₁) φ φ') :
    Relation.ReflTransGen (DistribStep allowBlack s₂) (F φ) (F φ') := by
  induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail (hcong hs)
private abbrev splitBin : Polarity → HybridFormula P N → HybridFormula P N → HybridFormula P N
  | .pos, a, b => .or a b | .neg, a, b => .and a b
private lemma distrib_splitBin {s : Polarity} {a a' b b' : HybridFormula P N}
    (ha : Relation.ReflTransGen (DistribStep allowBlack s) a a')
    (hb : Relation.ReflTransGen (DistribStep allowBlack s) b b') :
    Relation.ReflTransGen (DistribStep allowBlack s) (splitBin s a b) (splitBin s a' b') :=
  match s with
  | .pos => (distribReduces_lift (fun x ↦ .or x b) (.congOrLeft b) ha).trans
      (distribReduces_lift (fun y ↦ .or a' y) (.congOrRight a') hb)
  | .neg => (distribReduces_lift (fun x ↦ .and x b) (.congAndLeft b) ha).trans
      (distribReduces_lift (fun y ↦ .and a' y) (.congAndRight a') hb)
private lemma push_unary {s₁ s₂ : Polarity} {Q : HybridFormula P N → Prop}
    (Q' : HybridFormula P N → Prop) (F : HybridFormula P N → HybridFormula P N)
    {φ : HybridFormula P N} (h : IsSplitTree Q s₁ φ)
    (hdist : ∀ a b, DistribStep allowBlack s₂ (F (splitBin s₁ a b)) (splitBin s₂ (F a) (F b)))
    (hleaf : ∀ a, Q a → Q' (F a)) :
    ∃ φ', Relation.ReflTransGen (DistribStep allowBlack s₂) (F φ) φ' ∧ IsSplitTree Q' s₂ φ' := by
  generalize hs : s₁ = s at h
  induction h with
  | leaf hq => exact ⟨F _, .refl, .leaf (hleaf _ hq)⟩
  | posOr _ _ ih₁ ih₂ | negAnd _ _ ih₁ ih₂ =>
    subst hs; rcases ih₁ rfl with ⟨a', ha, hta⟩; rcases ih₂ rfl with ⟨b', hb, htb⟩
    exact ⟨splitBin s₂ a' b', .head (hdist _ _) (distrib_splitBin ha hb),
      by cases s₂ with | pos => exact .posOr hta htb | neg => exact .negAnd hta htb⟩
private lemma push_binary {s₁ s₂ s : Polarity} {Q₁ Q₂ : HybridFormula P N → Prop}
    (Q' : HybridFormula P N → Prop) (F : HybridFormula P N → HybridFormula P N → HybridFormula P N)
    {φ ψ : HybridFormula P N} (h₁ : IsSplitTree Q₁ s₁ φ) (h₂ : IsSplitTree Q₂ s₂ ψ)
    (hdistL : ∀ a b c,
      DistribStep allowBlack s (F (splitBin s₁ a b) c) (splitBin s (F a c) (F b c)))
    (hdistR : ∀ a b c,
      DistribStep allowBlack s (F a (splitBin s₂ b c)) (splitBin s (F a b) (F a c)))
    (hleaf : ∀ a b, Q₁ a → Q₂ b → Q' (F a b)) :
    ∃ χ, Relation.ReflTransGen (DistribStep allowBlack s) (F φ ψ) χ ∧ IsSplitTree Q' s χ := by
  generalize hs : s₁ = s₀ at h₁
  induction h₁ with
  | leaf hq₁ =>
    subst hs; exact push_unary Q' (fun y ↦ F _ y) h₂ (hdistR _) (fun b hq₂ ↦ hleaf _ b hq₁ hq₂)
  | posOr _ _ ih₁ ih₂ | negAnd _ _ ih₁ ih₂ =>
    subst hs; rcases ih₁ rfl with ⟨a', ha, hta⟩; rcases ih₂ rfl with ⟨b', hb, htb⟩
    exact ⟨splitBin s a' b', .head (hdistL _ _ ψ) (distrib_splitBin ha hb),
      by cases s with | pos => exact .posOr hta htb | neg => exact .negAnd hta htb⟩
private abbrev distribTarget (skel : Bool) (active : Set P) (Ω : P → P → Prop)
    (ε : OrderType P) (s : Polarity) (φ : HybridFormula P N) : Prop :=
  if skel then IsSLRSkeletonTree s φ else IsDefiniteInductiveTreeOn active Ω ε s φ
private abbrev distribInput (skel : Bool) (active : Set P) (Ω : P → P → Prop)
    (ε : OrderType P) (s : Polarity) (φ : HybridFormula P N) : Prop :=
  if skel then IsSkeletonTree s φ else IsInductiveTreeOn active Ω ε s φ
private abbrev DistribGoal (allowBlack skel : Bool) (active : Set P) (Ω : P → P → Prop)
    (ε : OrderType P) (s : Polarity) (φ : HybridFormula P N) : Prop :=
  ∃ φ', Relation.ReflTransGen (DistribStep allowBlack s) φ φ' ∧
    IsSplitTree (distribTarget skel active Ω ε s) s φ'
private lemma ofSkel {T P₁ P₂ : Prop} (h : if skel then T ∧ P₁ else P₂) :
    if skel then P₁ else P₂ := by cases skel <;> [exact h; exact h.2]
private lemma mkSkel {P₁ P₂ : Prop} (h : if skel then P₁ else P₂) :
    if skel then True ∧ P₁ else P₂ := by cases skel <;> [exact h; exact ⟨trivial, h⟩]
private lemma ofSkelL {T A₁ B₁ A₂ B₂ : Prop} (h : if skel then T ∧ A₁ ∧ B₁ else A₂ ∧ B₂) :
    if skel then A₁ else A₂ := by cases skel <;> [exact h.1; exact h.2.1]
private lemma ofSkelR {T A₁ B₁ A₂ B₂ : Prop} (h : if skel then T ∧ A₁ ∧ B₁ else A₂ ∧ B₂) :
    if skel then B₁ else B₂ := by cases skel <;> [exact h.2; exact h.2.2]
private lemma mkSkel2 {A₁ B₁ A₂ B₂ : Prop} (h₁ : if skel then A₁ else A₂)
    (h₂ : if skel then B₁ else B₂) : if skel then True ∧ A₁ ∧ B₁ else A₂ ∧ B₂ := by
  cases skel <;> [exact ⟨h₁, h₂⟩; exact ⟨trivial, h₁, h₂⟩]
private lemma distrib_unary_step {s₁ s₂ : Polarity} (F : HybridFormula P N → HybridFormula P N)
    {ψ : HybridFormula P N}
    (hcong : ∀ {a b}, DistribStep allowBlack s₁ a b → DistribStep allowBlack s₂ (F a) (F b))
    (hdist : ∀ a b, DistribStep allowBlack s₂ (F (splitBin s₁ a b)) (splitBin s₂ (F a) (F b)))
    (hleaf : ∀ a, distribTarget skel active Ω ε s₁ a → distribTarget skel active Ω ε s₂ (F a))
    (hrec : DistribGoal allowBlack skel active Ω ε s₁ ψ) :
    DistribGoal allowBlack skel active Ω ε s₂ (F ψ) :=
  let ⟨_, hψ, ht⟩ := hrec; let ⟨φ', hφ, ht'⟩ := push_unary _ F ht hdist hleaf
  ⟨φ', (distribReduces_lift F hcong hψ).trans hφ, ht'⟩
private lemma distrib_bin_step {s₁ s₂ s : Polarity}
    (F : HybridFormula P N → HybridFormula P N → HybridFormula P N) {ψ χ : HybridFormula P N}
    (hcongL : ∀ {a b} c, DistribStep allowBlack s₁ a b → DistribStep allowBlack s (F a c) (F b c))
    (hcongR : ∀ a {b c}, DistribStep allowBlack s₂ b c → DistribStep allowBlack s (F a b) (F a c))
    (hdistL : ∀ a b c,
      DistribStep allowBlack s (F (splitBin s₁ a b) c) (splitBin s (F a c) (F b c)))
    (hdistR : ∀ a b c,
      DistribStep allowBlack s (F a (splitBin s₂ b c)) (splitBin s (F a b) (F a c)))
    (hleaf : ∀ a b, distribTarget skel active Ω ε s₁ a →
      distribTarget skel active Ω ε s₂ b → distribTarget skel active Ω ε s (F a b))
    (hrec₁ : DistribGoal allowBlack skel active Ω ε s₁ ψ)
    (hrec₂ : DistribGoal allowBlack skel active Ω ε s₂ χ) :
    DistribGoal allowBlack skel active Ω ε s (F ψ χ) :=
  let ⟨ψ', hψ, ht₁⟩ := hrec₁; let ⟨_, hχ, ht₂⟩ := hrec₂
  let ⟨φ', hφ, ht'⟩ := push_binary (distribTarget skel active Ω ε s) F ht₁ ht₂ hdistL hdistR hleaf
  ⟨φ', ((distribReduces_lift (fun x ↦ F x χ) (fun h ↦ hcongL χ h) hψ).trans
    (distribReduces_lift (fun y ↦ F ψ' y) (fun h ↦ hcongR ψ' h) hχ)).trans hφ, ht'⟩
private lemma distrib_black_u {allowBlack : Bool} {s : Polarity}
    (F : HybridFormula P N → HybridFormula P N) {ψ : HybridFormula P N}
    (hnb : allowBlack = false → False)
    (hcong : ∀ {a b}, DistribStep true s a b → DistribStep true s (F a) (F b))
    (hdist : ∀ a b, DistribStep true s (F (splitBin s a b)) (splitBin s (F a) (F b)))
    (hleaf : ∀ a, distribTarget skel active Ω ε s a → distribTarget skel active Ω ε s (F a))
    (hrec : DistribGoal true skel active Ω ε s ψ) :
    DistribGoal allowBlack skel active Ω ε s (F ψ) :=
  match allowBlack with
  | false => False.elim (hnb rfl) | true => distrib_unary_step F hcong hdist hleaf hrec
private lemma distrib_gen {allowBlack : Bool} :
    ∀ (φ : HybridFormula P N) (s : Polarity), distribInput skel active Ω ε s φ →
      (allowBlack = false → φ.HasNoBlack) → DistribGoal allowBlack skel active Ω ε s φ
  | .var _, _, _, _ | .nom _, _, _, _ | .bot, _, _, _ | .top, _, _, _ =>
    ⟨_, .refl, .leaf (by cases skel <;> trivial)⟩
  | .imp _ _, .pos, hin, _ | .box _, .pos, hin, _ | .dotBox _, .pos, hin, _
  | .blackBox _, .pos, hin, _ | .blackDotBox _, .pos, hin, _
  | .dia _, .neg, hin, _ | .dotDia _, .neg, hin, _
  | .blackDia _, .neg, hin, _ | .blackDotDia _, .neg, hin, _ => by
    cases skel with
    | false => exact ⟨_, .refl, .leaf hin⟩ | true => rcases hin.1 with h | h <;> cases h
  | .neg ψ, .pos, hin, hnb => distrib_unary_step .neg .congNeg .posNegAnd
      (fun _ ↦ mkSkel) (distrib_gen ψ .neg (ofSkel hin) hnb)
  | .neg ψ, .neg, hin, hnb => distrib_unary_step .neg .congNeg .negNegOr
      (fun _ ↦ mkSkel) (distrib_gen ψ .pos (ofSkel hin) hnb)
  | .and ψ χ, .neg, hin, hnb =>
    let ⟨_, hψ, ht₁⟩ := distrib_gen ψ .neg (ofSkelL hin) (fun b ↦ (hnb b).1)
    let ⟨_, hχ, ht₂⟩ := distrib_gen χ .neg (ofSkelR hin) (fun b ↦ (hnb b).2)
    ⟨_, distrib_splitBin (s := .neg) hψ hχ, .negAnd ht₁ ht₂⟩
  | .and ψ χ, .pos, hin, hnb => distrib_bin_step .and .congAndLeft .congAndRight
      .posAndOrLeft .posAndOrRight (fun _ _ ↦ mkSkel2)
      (distrib_gen ψ .pos (ofSkelL hin) (fun b ↦ (hnb b).1))
      (distrib_gen χ .pos (ofSkelR hin) (fun b ↦ (hnb b).2))
  | .or ψ χ, .pos, hin, hnb =>
    let ⟨_, hψ, ht₁⟩ := distrib_gen ψ .pos (ofSkelL hin) (fun b ↦ (hnb b).1)
    let ⟨_, hχ, ht₂⟩ := distrib_gen χ .pos (ofSkelR hin) (fun b ↦ (hnb b).2)
    ⟨_, distrib_splitBin (s := .pos) hψ hχ, .posOr ht₁ ht₂⟩
  | .or ψ χ, .neg, hin, hnb => distrib_bin_step .or .congOrLeft .congOrRight
      .negOrAndLeft .negOrAndRight (fun _ _ ↦ mkSkel2)
      (distrib_gen ψ .neg (ofSkelL hin) (fun b ↦ (hnb b).1))
      (distrib_gen χ .neg (ofSkelR hin) (fun b ↦ (hnb b).2))
  | .imp ψ χ, .neg, hin, hnb => distrib_bin_step .imp .congImpLeft .congImpRight
      .negImpOrLeft .negImpAndRight (fun _ _ ↦ mkSkel2)
      (distrib_gen ψ .pos (ofSkelL hin) (fun b ↦ (hnb b).1))
      (distrib_gen χ .neg (ofSkelR hin) (fun b ↦ (hnb b).2))
  | .box ψ, .neg, hin, hnb => distrib_unary_step .box .congBox .negBoxAnd
      (fun _ ↦ mkSkel) (distrib_gen ψ .neg (ofSkel hin) hnb)
  | .dotBox ψ, .neg, hin, hnb => distrib_unary_step .dotBox .congDotBox .negDotBoxAnd
      (fun _ ↦ mkSkel) (distrib_gen ψ .neg (ofSkel hin) hnb)
  | .blackBox ψ, .neg, hin, hnb => distrib_black_u .blackBox hnb .congBlackBox
      (.negBlackBoxAnd rfl) (fun _ ↦ mkSkel) (distrib_gen ψ .neg (ofSkel hin) (fun h ↦ by cases h))
  | .blackDotBox ψ, .neg, hin, hnb => distrib_black_u .blackDotBox hnb .congBlackDotBox
      (.negBlackDotBoxAnd rfl) (fun _ ↦ mkSkel)
      (distrib_gen ψ .neg (ofSkel hin) (fun h ↦ by cases h))
  | .dia ψ, .pos, hin, hnb => distrib_unary_step .dia .congDia .posDiaOr
      (fun _ ↦ mkSkel) (distrib_gen ψ .pos (ofSkel hin) hnb)
  | .dotDia ψ, .pos, hin, hnb => distrib_unary_step .dotDia .congDotDia .posDotDiaOr
      (fun _ ↦ mkSkel) (distrib_gen ψ .pos (ofSkel hin) hnb)
  | .blackDia ψ, .pos, hin, hnb => distrib_black_u .blackDia hnb .congBlackDia
      (.posBlackDiaOr rfl) (fun _ ↦ mkSkel) (distrib_gen ψ .pos (ofSkel hin) (fun h ↦ by cases h))
  | .blackDotDia ψ, .pos, hin, hnb => distrib_black_u .blackDotDia hnb .congBlackDotDia
      (.posBlackDotDiaOr rfl) (fun _ ↦ mkSkel)
      (distrib_gen ψ .pos (ofSkel hin) (fun h ↦ by cases h))

/-- Distribution pushes every $\Delta$-adjoint ($+\lor$, $-\land$) on an $\epsilon$-critical branch
to the top of an inductive tree, producing a split tree of definite $(\Omega, \epsilon)$-inductive
trees. -/
theorem distrib_to_definite {s : Polarity} {φ : HybridFormula P N}
    (hind : IsInductiveTreeOn active Ω ε s φ) (hnb : allowBlack = false → φ.HasNoBlack) :
    ∃ φ', Relation.ReflTransGen (DistribStep allowBlack s) φ φ' ∧
      IsSplitTree (IsDefiniteInductiveTreeOn active Ω ε s) s φ' ∧
      (φ.HasNoBlack → φ'.HasNoBlack) ∧ (φ.HasNoNominals → φ'.HasNoNominals) ∧
      (φ.HasNoDotted → φ'.HasNoDotted) ∧
      (∀ t, φ.IsSyntacticallySigned t → φ'.IsSyntacticallySigned t) :=
  let ⟨φ', hred, htree⟩ := distrib_gen (skel := false) φ s hind hnb
  ⟨φ', hred, htree, hasNoBlack_of_distribReduces hred, hasNoNominals_of_distribReduces hred,
    hasNoDotted_of_distribReduces hred, fun _ ↦ isSyntacticallySigned_of_distribReduces hred⟩

/-- Distribution reduces any Skeleton signed generation tree into a split tree of SLR-Skeleton
trees while preserving absence of nominals and black connectives. -/
theorem distrib_to_slrSkeleton {s : Polarity} {φ : HybridFormula P N}
    (hsk : IsSkeletonTree s φ) (hnb : allowBlack = false → φ.HasNoBlack) :
    ∃ φ', Relation.ReflTransGen (DistribStep allowBlack s) φ φ' ∧
      IsSplitTree (IsSLRSkeletonTree s) s φ' ∧
      (φ.HasNoNominals → φ'.HasNoNominals) ∧ (φ.HasNoBlack → φ'.HasNoBlack) :=
  let ⟨φ', hred, htree⟩ := distrib_gen (skel := true) (active := ∅) (Ω := fun _ _ ↦ False)
    (ε := fun _ ↦ .pos) φ s hsk hnb
  ⟨φ', hred, htree, hasNoNominals_of_distribReduces hred, hasNoBlack_of_distribReduces hred⟩

private lemma isSplitTree_and_prop {Q R : HybridFormula P N → Prop} {s : Polarity}
    {φ : HybridFormula P N} (h : IsSplitTree Q s φ)
    (hor : ∀ a b, R (.or a b) → R a ∧ R b) (hand : ∀ a b, R (.and a b) → R a ∧ R b)
    (hr : R φ) : IsSplitTree (fun x ↦ Q x ∧ R x) s φ := by
  induction h with
  | leaf hq => exact .leaf ⟨hq, hr⟩
  | posOr _ _ ih₁ ih₂ => exact .posOr (ih₁ (hor _ _ hr).1) (ih₂ (hor _ _ hr).2)
  | negAnd _ _ ih₁ ih₂ => exact .negAnd (ih₁ (hand _ _ hr).1) (ih₂ (hand _ _ hr).2)
private lemma stage1_splitCons {Q : HybridFormula P N → Prop} (s : Polarity)
    (ants L₁ L₂ : MetaConjIneq P N) (mk : HybridFormula P N → Inequality P N)
    (hsp : ∀ a b, SplitIneq (mk (splitBin s a b)) (mk a) (mk b))
    {φ : HybridFormula P N} (h : IsSplitTree Q s φ) :
    ∃ out : MetaConjIneq P N,
      Stage1Reduces allowBlack ⟨ants, L₁ ++ mk φ :: L₂⟩ ⟨ants, L₁ ++ out ++ L₂⟩ ∧
      ∀ c ∈ out, ∃ x, c = mk x ∧ Q x := by
  generalize hs : s = s₀ at h
  induction h generalizing L₁ L₂ with
  | leaf hq => exact ⟨[mk _], by simpa using Stage1Reduces.refl _,
      fun _ hc ↦ ⟨_, List.mem_singleton.mp hc, hq⟩⟩
  | posOr _ _ ih₁ ih₂ | negAnd _ _ ih₁ ih₂ =>
    subst hs; rename_i a b _ _; rcases ih₁ L₁ (mk b :: L₂) rfl with ⟨o₁, r₁, ho₁⟩
    rcases ih₂ (L₁ ++ o₁) L₂ rfl with ⟨o₂, r₂, ho₂⟩
    exact ⟨o₁ ++ o₂, ((Stage1Reduces.single (.splitCons ants L₁ L₂ (hsp a b))).trans r₁).trans
      (by simpa only [List.append_assoc] using r₂),
      fun c hc ↦ (List.mem_append.mp hc).elim (ho₁ c) (ho₂ c)⟩
private lemma stage1_cons_map {P₀ P₁ : Inequality P N → Prop} (ants : MetaConjIneq P N)
    (hstep : ∀ (L₁ L₂ : MetaConjIneq P N) (c : Inequality P N), P₀ c →
      ∃ out : MetaConjIneq P N,
        Stage1Reduces allowBlack ⟨ants, L₁ ++ c :: L₂⟩ ⟨ants, L₁ ++ out ++ L₂⟩ ∧ ∀ c' ∈ out, P₁ c')
    (L₁ L L₂ : MetaConjIneq P N) (hL : ∀ c ∈ L, P₀ c) :
    ∃ out : MetaConjIneq P N,
      Stage1Reduces allowBlack ⟨ants, L₁ ++ L ++ L₂⟩ ⟨ants, L₁ ++ out ++ L₂⟩ ∧ ∀ c' ∈ out, P₁ c' :=
  match L with
  | [] => ⟨[], by simpa using Stage1Reduces.refl _, by simp⟩
  | c :: tl =>
    let ⟨o₁, r₁, ho₁⟩ := hstep L₁ (tl ++ L₂) c (hL c (by simp))
    let ⟨o₂, r₂, ho₂⟩ := stage1_cons_map ants hstep (L₁ ++ o₁) tl L₂
      (fun x hx ↦ hL x (List.mem_cons_of_mem _ hx))
    ⟨o₁ ++ o₂, (by simpa only [List.cons_append, List.append_assoc] using r₁ :
        Stage1Reduces allowBlack ⟨ants, L₁ ++ (c :: tl) ++ L₂⟩ ⟨ants, (L₁ ++ o₁) ++ tl ++ L₂⟩).trans
      (by simpa only [List.append_assoc] using r₂),
      fun x hx ↦ (List.mem_append.mp hx).elim (ho₁ x) (ho₂ x)⟩
private lemma stage1_split_and_rewrite {Q₁ Q₂ : HybridFormula P N → Prop} (q : QuasiInequality P N)
    (hcons : ∀ c ∈ q.consequents, ∃ α' β',
      Relation.ReflTransGen (DistribStep allowBlack .pos) c.lhs α' ∧
      Relation.ReflTransGen (DistribStep allowBlack .neg) c.rhs β' ∧
      IsSplitTree Q₁ .pos α' ∧ IsSplitTree Q₂ .neg β') :
    ∃ out : MetaConjIneq P N,
      Stage1Reduces allowBlack q
        ⟨q.antecedents.map Inequality.rewriteSubord, out.map Inequality.rewriteSubord⟩ ∧
      (QuasiInequality.mk (q.antecedents.map Inequality.rewriteSubord)
        (out.map Inequality.rewriteSubord)).AllLe ∧ ∀ o ∈ out, Q₁ o.lhs ∧ Q₂ o.rhs := by
  have hdl : ∀ (L₁ L₂ : MetaConjIneq P N) {s : Polarity} (mk : HybridFormula P N → Inequality P N)
      {x y : HybridFormula P N},
      (∀ {a b}, DistribStep allowBlack s a b → IneqDistribStep allowBlack (mk a) (mk b)) →
      Relation.ReflTransGen (DistribStep allowBlack s) x y →
      Stage1Reduces allowBlack ⟨q.antecedents, L₁ ++ mk x :: L₂⟩
        ⟨q.antecedents, L₁ ++ mk y :: L₂⟩ := fun L₁ L₂ _ mk _ _ hm h ↦ by
    induction h with
    | refl => exact .refl _ | tail _ d ih => exact ih.tail (.distribCons _ L₁ L₂ (hm d))
  let ⟨out, hout, hpout⟩ := stage1_cons_map (allowBlack := allowBlack)
    (P₀ := fun c ↦ c ∈ q.consequents) (P₁ := fun c ↦ Q₁ c.lhs ∧ Q₂ c.rhs) q.antecedents
    (fun L₁ L₂ c hcm ↦ by
      rcases hcons c hcm with ⟨α', β', hα, hβ, ht₁, ht₂⟩; rcases c with ⟨α, rel, β⟩
      have hd := (hdl L₁ L₂ (fun x ↦ ⟨x, rel, β⟩) (fun d ↦ .lhs rel β d) hα).trans
        (hdl L₁ L₂ (fun y ↦ ⟨α', rel, y⟩) (fun d ↦ .rhs α' rel d) hβ)
      let ⟨mid, hm, hmid⟩ := stage1_splitCons (allowBlack := allowBlack) .pos q.antecedents L₁ L₂
        (fun x ↦ ⟨x, rel, β'⟩) (fun a b ↦ .leftOr a b β' rel) ht₁
      let ⟨out, hout, hpout⟩ := stage1_cons_map (allowBlack := allowBlack)
        (P₀ := fun x ↦ ∃ a, x = ⟨a, rel, β'⟩ ∧ Q₁ a) (P₁ := fun x ↦ Q₁ x.lhs ∧ Q₂ x.rhs)
        q.antecedents (fun M₁ M₂ x ⟨a, hx, hq₁⟩ ↦ by
          subst hx
          let ⟨out, ho, hpo⟩ := stage1_splitCons (allowBlack := allowBlack) .neg q.antecedents M₁ M₂
            (fun y ↦ ⟨a, rel, y⟩) (fun b c ↦ .rightAnd a b c rel) ht₂
          exact ⟨out, ho, fun y hy ↦ let ⟨_, hy', hq₂⟩ := hpo y hy; hy' ▸ ⟨hq₁, hq₂⟩⟩)
        L₁ mid L₂ hmid
      exact ⟨out, (hd.trans hm).trans hout, hpout⟩) [] q.consequents [] (fun _ h ↦ h)
  exact ⟨out, (by simpa using hout : Stage1Reduces allowBlack q ⟨q.antecedents, out⟩).trans
      (stage1Reduces_rewriteSubord_all allowBlack _),
    ⟨fun _ hi ↦ by rcases List.mem_map.mp hi with ⟨_, _, rfl⟩; simp,
     fun _ hc ↦ by rcases List.mem_map.mp hc with ⟨_, _, rfl⟩; simp⟩, hpout⟩
private lemma stage1_definite_inductive_aux {q : QuasiInequality P N}
    (hq : q.IsInductive Ω ε) (hnb : allowBlack = false → q.HasNoBlack) :
    ∃ q' : QuasiInequality P N,
      Stage1Reduces allowBlack q q' ∧ q'.AllLe ∧
      (∀ i ∈ q'.antecedents,
        (i.IsReceiving ε ∨ i.IsSolvable Ω ε) ∧ (allowBlack = false → i.HasNoBlack) ∧
        (q.HasNoNominals → q.HasNoBlack → q.HasNoDotted → i.IsTopologicallyCorrect)) ∧
      (∀ c ∈ q'.consequents,
        IsDefiniteInductiveTree Ω ε .pos c.lhs ∧ IsDefiniteInductiveTree Ω ε .neg c.rhs ∧
        (allowBlack = false → c.HasNoBlack) ∧
        (q.HasNoNominals → q.HasNoBlack → q.HasNoDotted →
          (c.lhs.IsSyntacticallyOpen ∨ ∃ ξ, c.lhs = .dotDia ξ ∧ ξ.IsSyntacticallyOpen) ∧
          c.rhs.IsSyntacticallyClosed)) := by
  let SProp (t : Polarity) (x : HybridFormula P N) : Prop := (allowBlack = false → x.HasNoBlack) ∧
    (q.HasNoNominals → q.HasNoBlack → q.HasNoDotted → x.IsSyntacticallySigned t)
  have hsp : ∀ {t} {a b : HybridFormula P N},
      ((allowBlack = false → a.HasNoBlack ∧ b.HasNoBlack) ∧ (q.HasNoNominals → q.HasNoBlack →
        q.HasNoDotted → a.IsSyntacticallySigned t ∧ b.IsSyntacticallySigned t)) →
      SProp t a ∧ SProp t b := fun h ↦
    ⟨⟨fun b ↦ (h.1 b).1, fun a b c ↦ (h.2 a b c).1⟩, ⟨fun b ↦ (h.1 b).2, fun a b c ↦ (h.2 a b c).2⟩⟩
  have hmk : ∀ {s t : Polarity} {φ : HybridFormula P N}, IsInductiveTree Ω ε s φ →
      (allowBlack = false → φ.HasNoBlack) → (q.HasNoNominals → q.HasNoBlack → q.HasNoDotted →
        φ.HasNoNominals ∧ φ.HasNoBlack ∧ φ.HasNoDotted) →
      ∃ φ', Relation.ReflTransGen (DistribStep allowBlack s) φ φ' ∧
        IsSplitTree (fun x ↦ IsDefiniteInductiveTree Ω ε s x ∧ SProp t x) s φ' :=
    fun {s t _} hi h1 hall ↦
      let ⟨φ', hr, ht, hnb', hnn', hnd', _⟩ := distrib_to_definite (allowBlack := allowBlack) hi h1
      ⟨φ', hr, isSplitTree_and_prop ht (fun _ _ ↦ hsp) (fun _ _ ↦ hsp)
        ⟨fun b ↦ hnb' (h1 b), fun a b c ↦ let ⟨x, y, z⟩ := hall a b c
          isSyntacticallySigned_of_noNom_noBlack_noDotted (hnn' x) (hnb' y) (hnd' z) t⟩⟩
  rcases stage1_split_and_rewrite (allowBlack := allowBlack)
      (Q₁ := fun x ↦ IsDefiniteInductiveTree Ω ε .pos x ∧ SProp .neg x)
      (Q₂ := fun x ↦ IsDefiniteInductiveTree Ω ε .neg x ∧ SProp .pos x) q (fun c hcm ↦
        let ⟨α', hα, ht₁⟩ := hmk (hq.2.2 c hcm).1 (fun b ↦ ((hnb b).2 c hcm).1)
          (fun a b d ↦ ⟨(a.2 c hcm).1, (b.2 c hcm).1, (d.2 c hcm).1⟩)
        let ⟨β', hβ, ht₂⟩ := hmk (hq.2.2 c hcm).2 (fun b ↦ ((hnb b).2 c hcm).2)
          (fun a b d ↦ ⟨(a.2 c hcm).2, (b.2 c hcm).2, (d.2 c hcm).2⟩)
        ⟨α', β', hα, hβ, ht₁, ht₂⟩) with ⟨out, hred, hall, hpout⟩
  refine ⟨_, hred, hall, fun i hi ↦ ?_, fun c hc ↦ ?_⟩
  · rcases List.mem_map.mp hi with ⟨o, ho, rfl⟩
    exact ⟨(hq.2.1 o ho).imp Inequality.isReceivingOn_rewriteSubord_iff.mpr
        Inequality.isSolvableOn_rewriteSubord_iff.mpr,
      fun b ↦ by have hob := (hnb b).1 o ho; rcases o with ⟨_, _ | _, _⟩ <;> exact hob,
      fun a b c ↦ Inequality.isTopologicallyCorrect_rewriteSubord_iff.mpr
        ⟨isSyntacticallySigned_of_noNom_noBlack_noDotted (a.1 o ho).1 (b.1 o ho).1 (c.1 o ho).1 _,
         isSyntacticallySigned_of_noNom_noBlack_noDotted (a.1 o ho).2 (b.1 o ho).2 (c.1 o ho).2 _⟩⟩
  · rcases List.mem_map.mp hc with ⟨o, ho, rfl⟩
    rcases hpout o ho with ⟨⟨hd₁, hnb₁, ho₁⟩, ⟨hd₂, hnb₂, hc₂⟩⟩
    have hdef := Inequality.isDefiniteInductiveTreeOn_rewriteSubord_iff.mpr ⟨hd₁, hd₂⟩
    exact ⟨hdef.1, hdef.2, fun b ↦ by
        have h1 := hnb₁ b; have h2 := hnb₂ b; rcases o with ⟨_, _ | _, _⟩ <;> exact ⟨h1, h2⟩,
      fun a b c ↦ by rcases o with ⟨x, _ | _, _⟩ <;>
        [exact ⟨Or.inl (ho₁ a b c), hc₂ a b c⟩; exact ⟨Or.inr ⟨x, rfl, ho₁ a b c⟩, hc₂ a b c⟩]⟩

/-- Stage 1 definite inductive reduction: any
$(\Omega, \epsilon)$-inductive quasi-inequality reduces via Stage 1 to an `AllLe` quasi-inequality
whose antecedents are receiving or solvable and whose consequents are definite inductive. -/
theorem stage1_definite_inductive {q : QuasiInequality P N}
    (hq : q.IsInductive Ω ε) (hnb : allowBlack = false → q.HasNoBlack) :
    ∃ q' : QuasiInequality P N,
      Stage1Reduces allowBlack q q' ∧ q'.AllLe ∧
      (∀ i ∈ q'.antecedents, i.IsReceiving ε ∨ i.IsSolvable Ω ε) ∧
      (∀ c ∈ q'.consequents,
        IsDefiniteInductiveTree Ω ε .pos c.lhs ∧ IsDefiniteInductiveTree Ω ε .neg c.rhs) ∧
      (allowBlack = false → q'.HasNoBlack) :=
  let ⟨q', hred, hall, ha, hc⟩ := stage1_definite_inductive_aux hq hnb
  ⟨q', hred, hall, fun i hi ↦ (ha i hi).1, fun c hcm ↦ ⟨(hc c hcm).1, (hc c hcm).2.1⟩,
    fun b ↦ ⟨fun i hi ↦ (ha i hi).2.1 b, fun c hcm ↦ (hc c hcm).2.2.1 b⟩⟩

/-- Stage 1 preservation of topological correctness for restricted inductive quasi-inequalities
(Section 9.2, lines 1744–1768). -/
theorem stage1_definite_restricted_inductive {q : QuasiInequality P N}
    (hq : q.IsRestrictedInductive Ω ε) :
    ∃ q' : QuasiInequality P N,
      Stage1Reduces false q q' ∧ q'.AllLe ∧
      (∀ i ∈ q'.antecedents,
        (i.IsReceiving ε ∨ i.IsSolvable Ω ε) ∧ i.IsTopologicallyCorrect ∧ i.HasNoBlack) ∧
      (∀ c ∈ q'.consequents,
        IsDefiniteInductiveTree Ω ε .pos c.lhs ∧ IsDefiniteInductiveTree Ω ε .neg c.rhs ∧
        c.HasNoBlack ∧
        (c.lhs.IsSyntacticallyOpen ∨ ∃ ξ, c.lhs = .dotDia ξ ∧ ξ.IsSyntacticallyOpen) ∧
        c.rhs.IsSyntacticallyClosed) :=
  let ⟨hind, hnn, hnb, hnd⟩ := hq
  let ⟨q', hred, hall, ha, hc⟩ :=
    stage1_definite_inductive_aux (allowBlack := false) hind (fun _ ↦ hnb)
  ⟨q', hred, hall, fun i hi ↦ ⟨(ha i hi).1, (ha i hi).2.2 hnn hnb hnd, (ha i hi).2.1 rfl⟩,
    fun c hcm ↦ let ⟨hd₁, hd₂, hcb, htc⟩ := hc c hcm; let ⟨hl, hr⟩ := htc hnn hnb hnd
      ⟨hd₁, hd₂, hcb rfl, hl, hr⟩⟩

/-- Stage 1 reduction for quasi-inequalities with Skeleton consequents (Part II Section 16,
`allowBlack = true`). -/
theorem stage1_skeleton_consequents {q : QuasiInequality P N} (hnn : q.HasNoNominals)
    (hants : ∀ i ∈ q.antecedents,
      (i.IsReceiving ε ∨ i.IsSolvable Ω ε) ∧ i.IsTopologicallyCorrect ∧ i.HasNoBlack)
    (hcons : ∀ c ∈ q.consequents, IsSkeletonTree .pos c.lhs ∧ IsSkeletonTree .neg c.rhs) :
    ∃ q' : QuasiInequality P N,
      Stage1Reduces true q q' ∧ q'.AllLe ∧
      (∀ i ∈ q'.antecedents,
        (i.IsReceiving ε ∨ i.IsSolvable Ω ε) ∧ i.IsTopologicallyCorrect ∧ i.HasNoBlack) ∧
      (∀ c ∈ q'.consequents,
        IsSLRSkeletonTree .pos c.lhs ∧ IsSLRSkeletonTree .neg c.rhs ∧ c.HasNoNominals) := by
  rcases stage1_split_and_rewrite (allowBlack := true)
      (Q₁ := fun x ↦ IsSLRSkeletonTree .pos x ∧ x.HasNoNominals)
      (Q₂ := fun x ↦ IsSLRSkeletonTree .neg x ∧ x.HasNoNominals) q (fun c hcm ↦
        let ⟨α', hα, ht₁, hαnn, _⟩ := distrib_to_slrSkeleton (allowBlack := true) (hcons c hcm).1
          (fun h ↦ by cases h)
        let ⟨β', hβ, ht₂, hβnn, _⟩ := distrib_to_slrSkeleton (allowBlack := true) (hcons c hcm).2
          (fun h ↦ by cases h)
        ⟨α', β', hα, hβ,
          isSplitTree_and_prop ht₁ (fun _ _ h ↦ h) (fun _ _ h ↦ h) (hαnn (hnn.2 c hcm).1),
          isSplitTree_and_prop ht₂ (fun _ _ h ↦ h) (fun _ _ h ↦ h) (hβnn (hnn.2 c hcm).2)⟩) with
    ⟨out, hred, hall, hpout⟩
  refine ⟨_, hred, hall, fun i hi ↦ ?_, fun c hc ↦ ?_⟩
  · rcases List.mem_map.mp hi with ⟨o, ho, rfl⟩; rcases hants o ho with ⟨hrs, htc, hnb⟩
    exact ⟨hrs.imp Inequality.isReceivingOn_rewriteSubord_iff.mpr
        Inequality.isSolvableOn_rewriteSubord_iff.mpr,
      Inequality.isTopologicallyCorrect_rewriteSubord_iff.mpr htc,
      by rcases o with ⟨_, _ | _, _⟩ <;> exact hnb⟩
  · rcases List.mem_map.mp hc with ⟨o, ho, rfl⟩; rcases hpout o ho with ⟨⟨hs₁, hn₁⟩, ⟨hs₂, hn₂⟩⟩
    rcases o with ⟨_, _ | _, _⟩ <;>
      [exact ⟨hs₁, hs₂, hn₁, hn₂⟩; exact ⟨⟨trivial, hs₁⟩, hs₂, hn₁, hn₂⟩]

end Stage1Distribution

/-! ## Section 2: First Approximation Lemma -/

section FirstApproximation

/-- When `N` is infinite, there exist two distinct nominals `i₀ ≠ i₁` fresh for
`⟨ants, [α ≤ β]⟩`. -/
theorem exists_fresh_nom_pair [Infinite N] (ants : MetaConjIneq P N) (α β : HybridFormula P N) :
    ∃ i₀ i₁ : N, i₀ ≠ i₁ ∧
      i₀ ∉ QuasiInequality.nomVars ⟨ants, [.leIneq α β]⟩ ∧
      i₁ ∉ QuasiInequality.nomVars ⟨ants, [.leIneq α β]⟩ := by classical
  let s := QuasiInequality.nomVars ⟨ants, [.leIneq α β]⟩
  rcases Infinite.exists_notMem_finset s with ⟨i₀, hi₀⟩
  rcases Infinite.exists_notMem_finset (insert i₀ s) with ⟨i₁, hi₁⟩
  simp only [Finset.mem_insert, not_or] at hi₁; exact ⟨i₀, i₁, Ne.symm hi₁.1, hi₀, hi₁.2⟩

/-- First-approximation invariants (Section 8, lines 1473–1489): given receiving/solvable `AllLe`
antecedents and definite inductive trees `α, β`, there exist distinct fresh nominals `i₀ ≠ i₁`
whose `initSystem ants i₀ α i₁ β` satisfies all Stage 2 input invariants. -/
theorem first_approximation_definite [Infinite N] {allowBlack : Bool} {Ω : P → P → Prop}
    {ε : OrderType P} {ants : MetaConjIneq P N} {α β : HybridFormula P N}
    (hants_le : System.AllLe ants) (hants : ∀ i ∈ ants, i.IsReceiving ε ∨ i.IsSolvable Ω ε)
    (hα : IsDefiniteInductiveTree Ω ε .pos α) (hβ : IsDefiniteInductiveTree Ω ε .neg β)
    (hnb : allowBlack = false → (∀ i ∈ ants, i.HasNoBlack) ∧ α.HasNoBlack ∧ β.HasNoBlack) :
    ∃ i₀ i₁ : N, i₀ ≠ i₁ ∧
      i₀ ∉ QuasiInequality.nomVars ⟨ants, [.leIneq α β]⟩ ∧
      i₁ ∉ QuasiInequality.nomVars ⟨ants, [.leIneq α β]⟩ ∧
      System.AllLe (initSystem ants i₀ α i₁ β) ∧
      (allowBlack = false → ∀ e ∈ initSystem ants i₀ α i₁ β, e.HasNoBlack) ∧
      (∀ e ∈ initSystem ants i₀ α i₁ β,
        (e.IsReceiving ε ∨ e.IsSolvable Ω ε) ∨
        (e = .leIneq (.nom i₀) α ∧ IsDefiniteInductiveTree Ω ε .pos α) ∨
        (e = .leIneq β (.neg (.nom i₁)) ∧ IsDefiniteInductiveTree Ω ε .neg β)) := by
  rcases exists_fresh_nom_pair ants α β with ⟨i₀, i₁, hne, hi₀, hi₁⟩
  refine ⟨i₀, i₁, hne, hi₀, hi₁, fun e he ↦ ?_, fun hb e he ↦ ?_, fun e he ↦ ?_⟩
  · rcases mem_initSystem_iff.mp he with hm | rfl | rfl <;> [exact hants_le e hm; rfl; rfl]
  · rcases mem_initSystem_iff.mp he with hm | rfl | rfl <;>
      [exact (hnb hb).1 e hm; exact ⟨trivial, (hnb hb).2.1⟩; exact ⟨(hnb hb).2.2, trivial⟩]
  · rcases mem_initSystem_iff.mp he with hm | rfl | rfl <;>
      [exact Or.inl (hants e hm); exact Or.inr (Or.inl ⟨rfl, hα⟩); exact Or.inr (Or.inr ⟨rfl, hβ⟩)]

end FirstApproximation

/-! ## Section 3: Stage 2 Approximation Lemma -/

section Stage2Approximation

variable {allowBlack : Bool} {Ω : P → P → Prop} {ε : OrderType P} {i₀ i₁ : N}

private def traceCast {S₁ S₂ S₁' S₂' : System P N} (h₁ : S₁ = S₁') (h₂ : S₂ = S₂')
    (t : Stage2Trace allowBlack i₀ i₁ S₁ S₂) : Stage2Trace allowBlack i₀ i₁ S₁' S₂' := h₁ ▸ h₂ ▸ t
private lemma ackermannSystems_traceCast {S₁ S₂ S₁' S₂' : System P N} (h₁ : S₁ = S₁')
    (h₂ : S₂ = S₂') (t : Stage2Trace allowBlack i₀ i₁ S₁ S₂) :
    (traceCast h₁ h₂ t).ackermannSystems = t.ackermannSystems := by subst h₁; subst h₂; rfl
private lemma traceReflOne (L₁ L₂ : System P N) (e : Inequality P N) :
    ∃ t : Stage2Trace allowBlack i₀ i₁ (L₁ ++ e :: L₂) (L₁ ++ [e] ++ L₂),
      t.ackermannSystems = [] :=
  ⟨traceCast rfl (by simp) (.refl _), by rw [ackermannSystems_traceCast]; rfl⟩
private lemma tracePair {L₁ L₂ out₁ out₂ : System P N} {e₁ e₂ : Inequality P N}
    (t₁ : Stage2Trace allowBlack i₀ i₁ (L₁ ++ e₁ :: e₂ :: L₂) (L₁ ++ out₁ ++ e₂ :: L₂))
    (t₂ : Stage2Trace allowBlack i₀ i₁ ((L₁ ++ out₁) ++ e₂ :: L₂) ((L₁ ++ out₁) ++ out₂ ++ L₂))
    (ha₁ : t₁.ackermannSystems = []) (ha₂ : t₂.ackermannSystems = []) :
    ∃ t : Stage2Trace allowBlack i₀ i₁ (L₁ ++ e₁ :: e₂ :: L₂) (L₁ ++ (out₁ ++ out₂) ++ L₂),
      t.ackermannSystems = [] :=
  ⟨t₁.trans (traceCast rfl (by simp [List.append_assoc]) t₂), by
    rw [Stage2Trace.ackermannSystems_trans, ackermannSystems_traceCast, ha₁, ha₂]; rfl⟩
private lemma exists_fresh_nom_two [Infinite N] (S : System P N) (i₀ i₁ : N) :
    ∃ j k : N, IsFreshNom j S i₀ i₁ ∧ IsFreshNom k S i₀ i₁ ∧ j ≠ k := by classical
  let s := insert i₀ (insert i₁ (systemNomVars S))
  rcases Infinite.exists_notMem_finset s with ⟨j, hj⟩
  rcases Infinite.exists_notMem_finset (insert j s) with ⟨k, hk⟩
  simp only [s, Finset.mem_insert, not_or] at hj hk
  exact ⟨j, k, isFreshNom_iff_notMem_systemNomVars.mpr ⟨hj.2.2, hj.1, hj.2.1⟩,
    isFreshNom_iff_notMem_systemNomVars.mpr ⟨hk.2.2.2, hk.2.1, hk.2.2.1⟩, Ne.symm hk.1⟩
private lemma exists_fresh_nom [Infinite N] (S : System P N) (i₀ i₁ : N) :
    ∃ j : N, IsFreshNom j S i₀ i₁ :=
  let ⟨j, _, hj, _⟩ := exists_fresh_nom_two S i₀ i₁; ⟨j, hj⟩

/-- Classification of inequalities produced by Stage 2 approximation: ordering inequalities that
are pure, receiving, or
nominal-bounded PIA inequalities $\nomj \le \alpha'$ / $\beta' \le \neg\nomj$ containing an
$\epsilon$-critical branch. -/
@[expose] def Inequality.IsApproxOutput (Ω : P → P → Prop) (ε : OrderType P)
    (e : Inequality P N) : Prop :=
  e.rel = .le ∧
    (e.IsPure ∨ e.IsReceiving ε ∨
      (∃ j α', e = .leIneq (.nom j) α' ∧ HasCriticalBranch ε .pos α' ∧ IsPIATree Ω ε .pos α') ∨
      (∃ j β', e = .leIneq β' (.neg (.nom j)) ∧ HasCriticalBranch ε .neg β' ∧
        IsPIATree Ω ε .neg β'))

/-- Definitional unfolding of `Inequality.IsApproxOutput`. -/
theorem Inequality.isApproxOutput_def (Ω : P → P → Prop) (ε : OrderType P) (e : Inequality P N) :
    e.IsApproxOutput Ω ε = (e.rel = .le ∧
      (e.IsPure ∨ e.IsReceiving ε ∨
        (∃ j α', e = .leIneq (.nom j) α' ∧ HasCriticalBranch ε .pos α' ∧ IsPIATree Ω ε .pos α') ∨
        (∃ j β', e = .leIneq β' (.neg (.nom j)) ∧ HasCriticalBranch ε .neg β' ∧
          IsPIATree Ω ε .neg β'))) := rfl

/-- Characterization of `Inequality.IsApproxOutput`. -/
theorem Inequality.isApproxOutput_iff {e : Inequality P N} :
    e.IsApproxOutput Ω ε ↔ e.rel = .le ∧
      (e.IsPure ∨ e.IsReceiving ε ∨
        (∃ j α', e = .leIneq (.nom j) α' ∧ HasCriticalBranch ε .pos α' ∧ IsPIATree Ω ε .pos α') ∨
        (∃ j β', e = .leIneq β' (.neg (.nom j)) ∧ HasCriticalBranch ε .neg β' ∧
          IsPIATree Ω ε .neg β')) := Iff.rfl

private abbrev approxIneq (s : Polarity) (i : N) (φ : HybridFormula P N) : Inequality P N :=
  match s with | .pos => .leIneq (.nom i) φ | .neg => .leIneq φ (.neg (.nom i))
private abbrev ApproxTC : Polarity → HybridFormula P N → Prop
  | .pos, φ => φ.IsSyntacticallyOpen ∨ ∃ ξ, φ = .dotDia ξ ∧ ξ.IsSyntacticallyOpen
  | .neg, φ => φ.IsSyntacticallyClosed
private abbrev IsSLRApproxOutput (e : Inequality P N) : Prop :=
  e.rel = .le ∧ (e.IsPure ∨ (∃ k p, e = .leIneq (.nom k) (.var p)) ∨
    (∃ k p, e = .leIneq (.var p) (.neg (.nom k))))
private abbrev ApproxGoal (allowBlack : Bool) (Ω : P → P → Prop) (ε : OrderType P)
    (i₀ i₁ : N) (s : Polarity) (i : N) (φ : HybridFormula P N) (L₁ L₂ : System P N) : Prop :=
  ∃ out : System P N,
    ∃ t : Stage2Trace allowBlack i₀ i₁ (L₁ ++ approxIneq s i φ :: L₂) (L₁ ++ out ++ L₂),
      t.ackermannSystems = [] ∧
      (∀ e ∈ out, e.IsApproxOutput Ω ε ∧ (allowBlack = false → e.HasNoBlack)) ∧
      (ApproxTC s φ → ∀ e ∈ out, ¬ e.IsPure → e.IsTopologicallyCorrect) ∧
      (IsSLRSkeletonTree s φ → ∀ e ∈ out, IsSLRApproxOutput e)
private lemma approxIneq_pure_stop {i : N} {s : Polarity} {φ : HybridFormula P N}
    (L₁ L₂ : System P N) (hp : φ.IsPure) (hnb : φ.HasNoBlack) :
    ApproxGoal allowBlack Ω ε i₀ i₁ s i φ L₁ L₂ := by
  let e := approxIneq s i φ
  let ⟨t, ht⟩ := traceReflOne (allowBlack := allowBlack) (i₀ := i₀) (i₁ := i₁) L₁ L₂ e
  have hpi : e.IsPure := by cases s <;> [exact ⟨trivial, hp⟩; exact ⟨hp, trivial⟩]
  have hr : e.rel = .le := by cases s <;> rfl
  exact ⟨[e], t, ht, fun _ he ↦ List.mem_singleton.mp he ▸
      ⟨⟨hr, .inl hpi⟩, fun _ ↦ by cases s <;> [exact ⟨trivial, hnb⟩; exact ⟨hnb, trivial⟩]⟩,
    fun _ _ he hnp ↦ absurd (List.mem_singleton.mp he ▸ hpi) hnp,
    fun _ _ he ↦ List.mem_singleton.mp he ▸ ⟨hr, .inl hpi⟩⟩
private lemma approxIneq_pia_stop {i : N} {s : Polarity} {φ : HybridFormula P N}
    (L₁ L₂ : System P N) (hpia : IsPIATree Ω ε s φ) (hnb : allowBlack = false → φ.HasNoBlack)
    (htc : ApproxTC s φ → (approxIneq s i φ).IsTopologicallyCorrect)
    (hslr : IsSLRSkeletonTree s φ → IsSLRApproxOutput (approxIneq s i φ)) :
    ApproxGoal allowBlack Ω ε i₀ i₁ s i φ L₁ L₂ := by
  let ⟨t, ht⟩ :=
    traceReflOne (allowBlack := allowBlack) (i₀ := i₀) (i₁ := i₁) L₁ L₂ (approxIneq s i φ)
  refine ⟨[approxIneq s i φ], t, ht, fun e he ↦ ?_,
    fun h _ he _ ↦ List.mem_singleton.mp he ▸ htc h,
    fun hsk _ he ↦ List.mem_singleton.mp he ▸ hslr hsk⟩
  rcases List.mem_singleton.mp he with rfl; by_cases hc : HasCriticalBranch ε s φ <;> cases s
  · exact ⟨⟨rfl, .inr (.inr (.inl ⟨i, φ, rfl, hc, hpia⟩))⟩, fun b ↦ ⟨trivial, hnb b⟩⟩
  · exact ⟨⟨rfl, .inr (.inr (.inr ⟨i, φ, rfl, hc, hpia⟩))⟩, fun b ↦ ⟨hnb b, trivial⟩⟩
  · exact ⟨⟨rfl, .inr (.inl ⟨isEpsUniformOn_of_isPure trivial,
      isEpsUniformOn_dual_iff_not_hasCriticalBranchOn.mpr hc⟩)⟩, fun b ↦ ⟨trivial, hnb b⟩⟩
  · exact ⟨⟨rfl, .inr (.inl ⟨isEpsUniformOn_dual_iff_not_hasCriticalBranchOn.mpr hc,
      isEpsUniformOn_of_isPure trivial⟩)⟩, fun b ↦ ⟨hnb b, trivial⟩⟩
private lemma approx_split_bin {i : N} {s : Polarity} {φ θ η : HybridFormula P N}
    (L₁ L₂ : System P N)
    (hstep : NonAckermannStep allowBlack i₀ i₁ (L₁ ++ approxIneq s i φ :: L₂)
      (L₁ ++ approxIneq s i θ :: approxIneq s i η :: L₂))
    (hrec₁ : ApproxGoal allowBlack Ω ε i₀ i₁ s i θ L₁ (approxIneq s i η :: L₂))
    (hrec₂ : ∀ M₁, ApproxGoal allowBlack Ω ε i₀ i₁ s i η M₁ L₂)
    (htc_step : ApproxTC s φ → ApproxTC s θ ∧ ApproxTC s η)
    (hslr_step : IsSLRSkeletonTree s φ → IsSLRSkeletonTree s θ ∧ IsSLRSkeletonTree s η) :
    ApproxGoal allowBlack Ω ε i₀ i₁ s i φ L₁ L₂ :=
  let ⟨out₁, t₁, ha₁, ho₁, htc₁, hslr₁⟩ := hrec₁; let ⟨out₂, t₂, ha₂, ho₂, htc₂, hslr₂⟩ := hrec₂ _
  let ⟨t12, ha12⟩ := tracePair t₁ t₂ ha₁ ha₂
  ⟨out₁ ++ out₂, .nonAck hstep t12, ha12, fun e he ↦ (List.mem_append.mp he).elim (ho₁ e) (ho₂ e),
    fun htc e he hnp ↦ (List.mem_append.mp he).elim
      (fun h ↦ htc₁ (htc_step htc).1 e h hnp) (fun h ↦ htc₂ (htc_step htc).2 e h hnp),
    fun hsk e he ↦ (List.mem_append.mp he).elim
      (hslr₁ (hslr_step hsk).1 e) (hslr₂ (hslr_step hsk).2 e)⟩
private lemma approx_modal [Infinite N] {allowBlack : Bool} {i : N} {s : Polarity}
    {φ ψ : HybridFormula P N} (pureMk : N → Inequality P N) (L₁ L₂ : System P N)
    (hrec : ∀ j, ApproxGoal allowBlack Ω ε i₀ i₁ s j ψ L₁ (pureMk j :: L₂))
    (hstep : ∀ j, IsFreshNom j (L₁ ++ approxIneq s i φ :: L₂) i₀ i₁ →
      NonAckermannStep allowBlack i₀ i₁ (L₁ ++ approxIneq s i φ :: L₂)
        (L₁ ++ approxIneq s j ψ :: pureMk j :: L₂))
    (htc : ApproxTC s φ → ApproxTC s ψ)
    (hslr : IsSLRSkeletonTree s φ → IsSLRSkeletonTree s ψ := by exact (·.2))
    (hpure : ∀ j, (pureMk j).rel = .le ∧ (pureMk j).IsPure ∧
      (allowBlack = false → (pureMk j).HasNoBlack) := by
        intro _; exact ⟨rfl, ⟨trivial, trivial⟩, fun _ ↦ ⟨trivial, trivial⟩⟩) :
    ApproxGoal allowBlack Ω ε i₀ i₁ s i φ L₁ L₂ :=
  let ⟨j, hfj⟩ := exists_fresh_nom (L₁ ++ approxIneq s i φ :: L₂) i₀ i₁
  let ⟨out, t, htack, hout, htc_out, hslr_out⟩ := hrec j; let ⟨hr, hp, hnbp⟩ := hpure j
  ⟨out ++ [pureMk j], .nonAck (hstep j hfj) (traceCast rfl (by simp [List.append_assoc]) t),
    by rw [Stage2Trace.ackermannSystems_nonAck, ackermannSystems_traceCast, htack],
    fun e he ↦ (List.mem_append.mp he).elim (hout e)
      (fun hm ↦ List.mem_singleton.mp hm ▸ ⟨⟨hr, .inl hp⟩, hnbp⟩),
    fun h e he hnp ↦ (List.mem_append.mp he).elim (fun hm ↦ htc_out (htc h) e hm hnp)
      (fun hm ↦ absurd (List.mem_singleton.mp hm ▸ hp) hnp),
    fun h e he ↦ (List.mem_append.mp he).elim (hslr_out (hslr h) e)
      (fun hm ↦ List.mem_singleton.mp hm ▸ ⟨hr, .inl hp⟩)⟩
private lemma approx_modal_b [Infinite N] {allowBlack : Bool} {i : N} {s : Polarity}
    {φ ψ : HybridFormula P N} (pureMk : N → Inequality P N) (L₁ L₂ : System P N)
    (hnb : allowBlack = false → False)
    (hrec : ∀ j, ApproxGoal true Ω ε i₀ i₁ s j ψ L₁ (pureMk j :: L₂))
    (hstep : ∀ j, IsFreshNom j (L₁ ++ approxIneq s i φ :: L₂) i₀ i₁ →
      NonAckermannStep true i₀ i₁ (L₁ ++ approxIneq s i φ :: L₂)
        (L₁ ++ approxIneq s j ψ :: pureMk j :: L₂))
    (htc : ApproxTC s φ → False)
    (hslr : IsSLRSkeletonTree s φ → IsSLRSkeletonTree s ψ := by exact (·.2))
    (hpure : ∀ j, (pureMk j).rel = .le ∧ (pureMk j).IsPure := by
      intro _; exact ⟨rfl, trivial, trivial⟩) :
    ApproxGoal allowBlack Ω ε i₀ i₁ s i φ L₁ L₂ :=
  match allowBlack with
  | false => False.elim (hnb rfl)
  | true => approx_modal pureMk L₁ L₂ hrec hstep (fun h ↦ False.elim (htc h)) hslr
      (fun j ↦ ⟨(hpure j).1, (hpure j).2, fun h ↦ by cases h⟩)
private lemma stage2_approx_aux [Infinite N] {allowBlack : Bool} :
    ∀ (φ : HybridFormula P N) (s : Polarity) (i : N) (L₁ L₂ : System P N),
      IsDefiniteInductiveTree Ω ε s φ → (allowBlack = false → φ.HasNoBlack) →
      ApproxGoal allowBlack Ω ε i₀ i₁ s i φ L₁ L₂
  | .var p, s, i, L₁, L₂, _, _ => approxIneq_pia_stop L₁ L₂ trivial (fun _ ↦ trivial)
      (fun h ↦ by cases s with
        | pos => exact ⟨rfl, h.elim id (fun ⟨_, hc, _⟩ ↦ by cases hc)⟩ | neg => exact ⟨h, rfl⟩)
      (fun _ ↦ by cases s <;> [exact ⟨rfl, .inr (.inl ⟨i, p, rfl⟩)⟩;
        exact ⟨rfl, .inr (.inr ⟨i, p, rfl⟩)⟩])
  | .nom _, _, _, L₁, L₂, _, _ | .bot, _, _, L₁, L₂, _, _ | .top, _, _, L₁, L₂, _, _ =>
    approxIneq_pure_stop L₁ L₂ trivial trivial
  | .or _ _, .pos, _, L₁, L₂, hd, hnb | .imp _ _, .pos, _, L₁, L₂, hd, hnb
  | .box _, .pos, _, L₁, L₂, hd, hnb | .dotBox _, .pos, _, L₁, L₂, hd, hnb
  | .blackBox _, .pos, _, L₁, L₂, hd, hnb | .blackDotBox _, .pos, _, L₁, L₂, hd, hnb =>
    approxIneq_pia_stop L₁ L₂ hd hnb
      (fun h ↦ ⟨rfl, h.elim id (fun ⟨_, hc, _⟩ ↦ by cases hc)⟩) (fun h ↦ by cases h.1)
  | .and _ _, .neg, _, L₁, L₂, hd, hnb | .dia _, .neg, _, L₁, L₂, hd, hnb
  | .dotDia _, .neg, _, L₁, L₂, hd, hnb | .blackDia _, .neg, _, L₁, L₂, hd, hnb
  | .blackDotDia _, .neg, _, L₁, L₂, hd, hnb =>
    approxIneq_pia_stop L₁ L₂ hd hnb (fun h ↦ ⟨h, rfl⟩) (fun h ↦ by cases h.1)
  | .neg θ, .pos, i, L₁, L₂, hd, hnb =>
    let ⟨out, t, ha, ho, htc, hslr⟩ := stage2_approx_aux θ .neg i L₁ L₂ hd hnb
    ⟨out, .nonAck (.residuation L₁ L₂ (.negResRight (.nom i) θ)) t, ha, ho,
      fun h ↦ htc (h.elim id (fun ⟨_, hc, _⟩ ↦ by cases hc)), fun h ↦ hslr h.2⟩
  | .neg θ, .neg, i, L₁, L₂, hd, hnb =>
    let ⟨out, t, ha, ho, htc, hslr⟩ := stage2_approx_aux θ .pos i L₁ L₂ hd hnb
    ⟨out, .nonAck (.residuation L₁ L₂ (.negResContrapos θ (.nom i))) t, ha, ho,
      fun h ↦ htc (.inl h), fun h ↦ hslr h.2⟩
  | .and θ η, .pos, i, L₁, L₂, hd, hnb =>
    approx_split_bin L₁ L₂ (.split L₁ L₂ rfl (.rightAnd (.nom i) θ η .le))
      (stage2_approx_aux θ .pos i L₁ _ hd.1 (fun b ↦ (hnb b).1))
      (fun M₁ ↦ stage2_approx_aux η .pos i M₁ L₂ hd.2 (fun b ↦ (hnb b).2))
      (fun h ↦ h.elim (fun ho ↦ ⟨.inl ho.1, .inl ho.2⟩) (fun ⟨_, hc, _⟩ ↦ by cases hc))
      (fun h ↦ ⟨h.2.1, h.2.2⟩)
  | .or θ η, .neg, i, L₁, L₂, hd, hnb =>
    approx_split_bin L₁ L₂ (.split L₁ L₂ rfl (.leftOr θ η (.neg (.nom i)) .le))
      (stage2_approx_aux θ .neg i L₁ _ hd.1 (fun b ↦ (hnb b).1))
      (fun M₁ ↦ stage2_approx_aux η .neg i M₁ L₂ hd.2 (fun b ↦ (hnb b).2))
      (fun h ↦ ⟨h.1, h.2⟩) (fun h ↦ ⟨h.2.1, h.2.2⟩)
  | .imp θ η, .neg, i, L₁, L₂, hd, hnb =>
    let ⟨j, k, hfj, hfk, hjk⟩ :=
      exists_fresh_nom_two (L₁ ++ approxIneq .neg i (.imp θ η) :: L₂) i₀ i₁
    let pI : Inequality P N := .leIneq (.imp (.nom j) (.neg (.nom k))) (.neg (.nom i))
    let ⟨o₁, t₁, ha₁, ho₁, htc₁, hs₁⟩ :=
      stage2_approx_aux θ .pos j L₁ (approxIneq .neg k η :: pI :: L₂) hd.1 (fun b ↦ (hnb b).1)
    let ⟨o₂, t₂, ha₂, ho₂, htc₂, hs₂⟩ :=
      stage2_approx_aux η .neg k (L₁ ++ o₁) (pI :: L₂) hd.2 (fun b ↦ (hnb b).2)
    let ⟨t12, ha12⟩ := tracePair t₁ t₂ ha₁ ha₂
    have hpP : pI.IsPure := ⟨⟨trivial, trivial⟩, trivial⟩
    ⟨o₁ ++ o₂ ++ [pI], .nonAck (.approx (.impApprox L₁ L₂ i j k i₀ i₁ θ η hfj hfk hjk))
        (traceCast rfl (by simp [List.append_assoc]) t12),
      by rw [Stage2Trace.ackermannSystems_nonAck, ackermannSystems_traceCast, ha12],
      fun e he ↦ (List.mem_append.mp he).elim (fun h ↦ (List.mem_append.mp h).elim (ho₁ e) (ho₂ e))
        (fun hp ↦ List.mem_singleton.mp hp ▸
          ⟨⟨rfl, .inl hpP⟩, fun _ ↦ ⟨⟨trivial, trivial⟩, trivial⟩⟩),
      fun htc e he hnp ↦ (List.mem_append.mp he).elim
        (fun h ↦ (List.mem_append.mp h).elim (fun m ↦ htc₁ (.inl htc.1) e m hnp)
          (fun m ↦ htc₂ htc.2 e m hnp)) (fun hp ↦ absurd (List.mem_singleton.mp hp ▸ hpP) hnp),
      fun hsk e he ↦ (List.mem_append.mp he).elim
        (fun h ↦ (List.mem_append.mp h).elim (hs₁ hsk.2.1 e) (hs₂ hsk.2.2 e))
        (fun hp ↦ List.mem_singleton.mp hp ▸ ⟨rfl, .inl hpP⟩)⟩
  | .dia θ, .pos, i, L₁, L₂, hd, hnb => approx_modal (fun j ↦ .leIneq (.nom i) (.dia (.nom j)))
      L₁ L₂ (fun j ↦ stage2_approx_aux θ .pos j L₁ _ hd hnb)
      (fun j hfj ↦ .approx (.diaApprox L₁ L₂ i j i₀ i₁ θ hfj))
      (fun h ↦ .inl (h.elim id (fun ⟨_, hc, _⟩ ↦ by cases hc)))
  | .dotDia θ, .pos, i, L₁, L₂, hd, hnb => approx_modal
      (fun j ↦ .leIneq (.nom i) (.dotDia (.nom j))) L₁ L₂
      (fun j ↦ stage2_approx_aux θ .pos j L₁ _ hd hnb)
      (fun j hfj ↦ .approx (.dotDiaApprox L₁ L₂ i j i₀ i₁ θ hfj))
      (fun h ↦ h.elim (fun ho ↦ by cases ho.1) (by rintro ⟨_, ⟨⟩, hξ⟩; exact .inl hξ))
  | .blackDia θ, .pos, i, L₁, L₂, hd, hnb => approx_modal_b
      (fun j ↦ .leIneq (.nom i) (.blackDia (.nom j))) L₁ L₂ hnb
      (fun j ↦ stage2_approx_aux θ .pos j L₁ _ hd (fun h ↦ by cases h))
      (fun j hfj ↦ .blackApprox rfl (.blackDiaApprox L₁ L₂ i j i₀ i₁ θ hfj))
      (fun h ↦ h.elim (fun ho ↦ by cases ho.1) (by rintro ⟨_, ⟨⟩, _⟩))
  | .blackDotDia θ, .pos, i, L₁, L₂, hd, hnb => approx_modal_b
      (fun j ↦ .leIneq (.nom i) (.blackDotDia (.nom j))) L₁ L₂ hnb
      (fun j ↦ stage2_approx_aux θ .pos j L₁ _ hd (fun h ↦ by cases h))
      (fun j hfj ↦ .blackApprox rfl (.blackDotDiaApprox L₁ L₂ i j i₀ i₁ θ hfj))
      (fun h ↦ h.elim (fun ho ↦ by cases ho.1) (by rintro ⟨_, ⟨⟩, _⟩))
  | .box θ, .neg, i, L₁, L₂, hd, hnb => approx_modal
      (fun j ↦ .leIneq (.box (.neg (.nom j))) (.neg (.nom i))) L₁ L₂
      (fun j ↦ stage2_approx_aux θ .neg j L₁ _ hd hnb)
      (fun j hfj ↦ .approx (.boxApprox L₁ L₂ i j i₀ i₁ θ hfj)) id
  | .dotBox θ, .neg, i, L₁, L₂, hd, hnb => approx_modal
      (fun j ↦ .leIneq (.dotBox (.neg (.nom j))) (.neg (.nom i))) L₁ L₂
      (fun j ↦ stage2_approx_aux θ .neg j L₁ _ hd hnb)
      (fun j hfj ↦ .approx (.dotBoxApprox L₁ L₂ i j i₀ i₁ θ hfj)) (fun h ↦ by cases h.1)
  | .blackBox θ, .neg, i, L₁, L₂, hd, hnb => approx_modal_b
      (fun j ↦ .leIneq (.blackBox (.neg (.nom j))) (.neg (.nom i))) L₁ L₂ hnb
      (fun j ↦ stage2_approx_aux θ .neg j L₁ _ hd (fun h ↦ by cases h))
      (fun j hfj ↦ .blackApprox rfl (.blackBoxApprox L₁ L₂ i j i₀ i₁ θ hfj)) (fun h ↦ by cases h.1)
  | .blackDotBox θ, .neg, i, L₁, L₂, hd, hnb => approx_modal_b
      (fun j ↦ .leIneq (.blackDotBox (.neg (.nom j))) (.neg (.nom i))) L₁ L₂ hnb
      (fun j ↦ stage2_approx_aux θ .neg j L₁ _ hd (fun h ↦ by cases h))
      (fun j hfj ↦ .blackApprox rfl (.blackDotBoxApprox L₁ L₂ i j i₀ i₁ θ hfj))
      (fun h ↦ by cases h.1)

/-- Stage 2 approximation for $\nomi \le \alpha$ (, positive
side), tracking topological correctness when $\alpha$ is syntactically open or ${\diamdot}\xi$
with $\xi$ syntactically open (Section 9.2, lines 1769–1780). -/
theorem stage2_approx_pos [Infinite N] {i : N} (L₁ L₂ : System P N) {α : HybridFormula P N}
    (hdef : IsDefiniteInductiveTree Ω ε .pos α) (hnb : allowBlack = false → α.HasNoBlack) :
    ∃ out : System P N,
      ∃ t : Stage2Trace allowBlack i₀ i₁
        (L₁ ++ Inequality.leIneq (.nom i) α :: L₂) (L₁ ++ out ++ L₂),
        t.ackermannSystems = [] ∧
        (∀ e ∈ out, e.IsApproxOutput Ω ε ∧ (allowBlack = false → e.HasNoBlack)) ∧
        (allowBlack = false →
          (α.IsSyntacticallyOpen ∨ ∃ ξ, α = .dotDia ξ ∧ ξ.IsSyntacticallyOpen) →
          ∀ e ∈ out, ¬ e.IsPure → e.IsTopologicallyCorrect) :=
  let ⟨out, t, ha, hout, htc, _⟩ := stage2_approx_aux (allowBlack := allowBlack) (Ω := Ω) (ε := ε)
    (i₀ := i₀) (i₁ := i₁) α .pos i L₁ L₂ hdef hnb
  ⟨out, t, ha, hout, fun _ ↦ htc⟩

/-- Stage 2 approximation for $\beta \le \neg\nomi$ (, negative
side), tracking topological correctness when $\beta$ is syntactically closed. -/
theorem stage2_approx_neg [Infinite N] {i : N} (L₁ L₂ : System P N) {β : HybridFormula P N}
    (hdef : IsDefiniteInductiveTree Ω ε .neg β) (hnb : allowBlack = false → β.HasNoBlack) :
    ∃ out : System P N,
      ∃ t : Stage2Trace allowBlack i₀ i₁
        (L₁ ++ Inequality.leIneq β (.neg (.nom i)) :: L₂) (L₁ ++ out ++ L₂),
        t.ackermannSystems = [] ∧
        (∀ e ∈ out, e.IsApproxOutput Ω ε ∧ (allowBlack = false → e.HasNoBlack)) ∧
        (allowBlack = false → β.IsSyntacticallyClosed →
          ∀ e ∈ out, ¬ e.IsPure → e.IsTopologicallyCorrect) :=
  let ⟨out, t, ha, hout, htc, _⟩ := stage2_approx_aux (allowBlack := allowBlack) (Ω := Ω) (ε := ε)
    (i₀ := i₀) (i₁ := i₁) β .neg i L₁ L₂ hdef hnb
  ⟨out, t, ha, hout, fun _ ↦ htc⟩

/-- Stage 2 approximation for an SLR-Skeleton tree $\nomi \le \alpha$ (`allowBlack = true`,
Section 16): reduces to pure inequalities and atomic nominal bounds $\nomk \le p$ or
$p \le \neg\nomk$. -/
theorem stage2_approx_slrSkeleton_pos [Infinite N] {i : N} (L₁ L₂ : System P N)
    {α : HybridFormula P N} (hsk : IsSLRSkeletonTree .pos α) :
    ∃ out : System P N,
      ∃ t : Stage2Trace true i₀ i₁
        (L₁ ++ Inequality.leIneq (.nom i) α :: L₂) (L₁ ++ out ++ L₂),
        t.ackermannSystems = [] ∧
        ∀ e ∈ out, e.rel = .le ∧
          (e.IsPure ∨ (∃ k p, e = .leIneq (.nom k) (.var p)) ∨
            (∃ k p, e = .leIneq (.var p) (.neg (.nom k)))) :=
  let ⟨out, t, ha, _, _, hslr⟩ := stage2_approx_aux (allowBlack := true) (Ω := fun _ _ ↦ False)
    (ε := fun _ ↦ .pos) (i₀ := i₀) (i₁ := i₁) α .pos i L₁ L₂
    (hsk.toDefiniteInductiveTreeOn _ _ _) (fun h ↦ by cases h)
  ⟨out, t, ha, hslr hsk⟩

/-- Stage 2 approximation for an SLR-Skeleton tree $\beta \le \neg\nomi$ (`allowBlack = true`,
Section 16): reduces to pure inequalities and atomic nominal bounds $\nomk \le p$ or
$p \le \neg\nomk$. -/
theorem stage2_approx_slrSkeleton_neg [Infinite N] {i : N} (L₁ L₂ : System P N)
    {β : HybridFormula P N} (hsk : IsSLRSkeletonTree .neg β) :
    ∃ out : System P N,
      ∃ t : Stage2Trace true i₀ i₁
        (L₁ ++ Inequality.leIneq β (.neg (.nom i)) :: L₂) (L₁ ++ out ++ L₂),
        t.ackermannSystems = [] ∧
        ∀ e ∈ out, e.rel = .le ∧
          (e.IsPure ∨ (∃ k p, e = .leIneq (.nom k) (.var p)) ∨
            (∃ k p, e = .leIneq (.var p) (.neg (.nom k)))) :=
  let ⟨out, t, ha, _, _, hslr⟩ := stage2_approx_aux (allowBlack := true) (Ω := fun _ _ ↦ False)
    (ε := fun _ ↦ .pos) (i₀ := i₀) (i₁ := i₁) β .neg i L₁ L₂
    (hsk.toDefiniteInductiveTreeOn _ _ _) (fun h ↦ by cases h)
  ⟨out, t, ha, hslr hsk⟩

end Stage2Approximation

/-! ## Section 4: PIA-to-Solvable Bridge -/

section PIAToSolvable

variable {Ω : P → P → Prop} {ε : OrderType P} {i : N}

/-- Every nominal-bounded positive PIA inequality $\nomi \le \alpha'$ with an $\epsilon$-critical
branch is right-$(\Omega, \epsilon)$-solvable (Section 8, lines 1618–1624). -/
theorem isSolvableRight_of_nom_le_pia {α' : HybridFormula P N} (hcrit : HasCriticalBranch ε .pos α')
    (hpia : IsPIATree Ω ε .pos α') : (Inequality.leIneq (.nom i) α').IsSolvableRight Ω ε :=
  ⟨isEpsUniformOn_of_isPure trivial, hcrit, hpia, fun _ _ q hq ↦ by simp at hq⟩

/-- Every nominal-bounded positive PIA inequality $\nomi \le \alpha'$ with an $\epsilon$-critical
branch is $(\Omega, \epsilon)$-solvable (Section 8, lines 1618–1624). -/
theorem isSolvable_of_nom_le_pia {α' : HybridFormula P N} (hcrit : HasCriticalBranch ε .pos α')
    (hpia : IsPIATree Ω ε .pos α') : (Inequality.leIneq (.nom i) α').IsSolvable Ω ε :=
  Or.inr (isSolvableRight_of_nom_le_pia hcrit hpia)

/-- Every nominal-bounded negative PIA inequality $\beta' \le \neg\nomi$ with an $\epsilon$-critical
branch is left-$(\Omega, \epsilon)$-solvable (Section 8, lines 1618–1624). -/
theorem isSolvableLeft_of_pia_le_neg_nom {β' : HybridFormula P N}
    (hcrit : HasCriticalBranch ε .neg β') (hpia : IsPIATree Ω ε .neg β') :
    (Inequality.leIneq β' (.neg (.nom i))).IsSolvableLeft Ω ε :=
  ⟨isEpsUniformOn_of_isPure trivial, hcrit, hpia, fun _ _ q hq ↦ by simp at hq⟩

/-- Every nominal-bounded negative PIA inequality $\beta' \le \neg\nomi$ with an $\epsilon$-critical
branch is $(\Omega, \epsilon)$-solvable (Section 8, lines 1618–1624). -/
theorem isSolvable_of_pia_le_neg_nom {β' : HybridFormula P N} (hcrit : HasCriticalBranch ε .neg β')
    (hpia : IsPIATree Ω ε .neg β') : (Inequality.leIneq β' (.neg (.nom i))).IsSolvable Ω ε :=
  Or.inl (isSolvableLeft_of_pia_le_neg_nom hcrit hpia)

end PIAToSolvable

/-! ## Section 5: Stage 2 Solvable-Inequality Residuation Lemma -/

section Stage2Residuation

variable {allowBlack : Bool} {Ω : P → P → Prop} {ε : OrderType P} {i₀ i₁ : N}

/-- An ordering inequality is $(\Omega, \epsilon)$-solved if it has the form $\theta \le p$ with
$\epsilon(p) = +$ and $-\theta$ $\epsilon^\partial$-uniform, or $p \le \theta$ with
$\epsilon(p) = -$ and $+\theta$ $\epsilon^\partial$-uniform, and every variable $q$ occurring in
$\theta$ satisfies $q <_\Omega p$. -/
@[expose] def Inequality.IsSolved (Ω : P → P → Prop) (ε : OrderType P)
    (ineq : Inequality P N) : Prop :=
  ineq.rel = .le ∧
    ((∃ θ p, ineq = .leIneq θ (.var p) ∧ ε p = .pos ∧
        IsEpsUniform ε.dual .neg θ ∧ ∀ q ∈ θ.propVars, Ω q p) ∨
      (∃ p θ, ineq = .leIneq (.var p) θ ∧ ε p = .neg ∧
        IsEpsUniform ε.dual .pos θ ∧ ∀ q ∈ θ.propVars, Ω q p))

/-- Definitional unfolding of `Inequality.IsSolved`. -/
theorem Inequality.isSolved_def (Ω : P → P → Prop) (ε : OrderType P) (ineq : Inequality P N) :
    ineq.IsSolved Ω ε = (ineq.rel = .le ∧
      ((∃ θ p, ineq = .leIneq θ (.var p) ∧ ε p = .pos ∧
          IsEpsUniform ε.dual .neg θ ∧ ∀ q ∈ θ.propVars, Ω q p) ∨
        (∃ p θ, ineq = .leIneq (.var p) θ ∧ ε p = .neg ∧
          IsEpsUniform ε.dual .pos θ ∧ ∀ q ∈ θ.propVars, Ω q p))) := rfl

/-- Characterization of `Inequality.IsSolved`. -/
theorem Inequality.isSolved_iff {ineq : Inequality P N} :
    ineq.IsSolved Ω ε ↔ ineq.rel = .le ∧
      ((∃ θ p, ineq = .leIneq θ (.var p) ∧ ε p = .pos ∧
          IsEpsUniform ε.dual .neg θ ∧ ∀ q ∈ θ.propVars, Ω q p) ∨
        (∃ p θ, ineq = .leIneq (.var p) θ ∧ ε p = .neg ∧
          IsEpsUniform ε.dual .pos θ ∧ ∀ q ∈ θ.propVars, Ω q p)) := Iff.rfl

private abbrev solvableIneq (s : Polarity) (φ ψ : HybridFormula P N) : Inequality P N :=
  match s with | .pos => .leIneq φ ψ | .neg => .leIneq ψ φ
private abbrev SolvableGoal (allowBlack : Bool) (Ω : P → P → Prop) (ε : OrderType P)
    (i₀ i₁ : N) (s : Polarity) (φ ψ : HybridFormula P N) (L₁ L₂ : System P N) : Prop :=
  ∃ out : System P N,
    ∃ t : Stage2Trace allowBlack i₀ i₁ (L₁ ++ solvableIneq s φ ψ :: L₂) (L₁ ++ out ++ L₂),
      t.ackermannSystems = [] ∧
      (∀ e ∈ out, e.rel = .le ∧ (e.IsPure ∨ e.IsReceiving ε ∨ e.IsSolved Ω ε)) ∧
      ((solvableIneq s φ ψ).IsTopologicallyCorrect → ψ.HasNoBlack →
        ∀ e ∈ out, e.IsTopologicallyCorrect)

private lemma unif_nc {s : Polarity} {χ : HybridFormula P N} (h : ¬ HasCriticalBranch ε s χ) :
    IsEpsUniform ε.dual s χ := isEpsUniformOn_dual_iff_not_hasCriticalBranchOn.mpr h
private lemma solvable_step_res (L₁ L₂ : System P N) {s s' : Polarity}
    {φ ψ φ' ψ' : HybridFormula P N} (hrec : SolvableGoal allowBlack Ω ε i₀ i₁ s' φ' ψ' L₁ L₂)
    (hr : ResiduationRule (solvableIneq s φ ψ) (solvableIneq s' φ' ψ'))
    (hnb_step : ψ.HasNoBlack → ψ'.HasNoBlack) : SolvableGoal allowBlack Ω ε i₀ i₁ s φ ψ L₁ L₂ :=
  let ⟨out, t, ha, hout, htc⟩ := hrec
  ⟨out, .nonAck (.residuation L₁ L₂ hr) t, ha, hout,
    fun h1 h2 ↦ htc (isTopologicallyCorrect_of_residuationRule hr h1) (hnb_step h2)⟩
private lemma solvable_step_black {allowBlack : Bool} (L₁ L₂ : System P N) {s s' : Polarity}
    {φ ψ φ' ψ' : HybridFormula P N} (hnb : allowBlack = false → False)
    (hrec : SolvableGoal true Ω ε i₀ i₁ s' φ' ψ' L₁ L₂)
    (hr : BlackResiduationRule (solvableIneq s φ ψ) (solvableIneq s' φ' ψ'))
    (hfalse : ¬ ψ.HasNoBlack := by exact id) : SolvableGoal allowBlack Ω ε i₀ i₁ s φ ψ L₁ L₂ :=
  match allowBlack with
  | false => False.elim (hnb rfl)
  | true => let ⟨out, t, ha, hout, _⟩ := hrec
            ⟨out, .nonAck (.blackResiduation rfl L₁ L₂ hr) t, ha, hout, fun _ h ↦ absurd h hfalse⟩
private lemma solvable_split_combine (L₁ L₂ : System P N) {s : Polarity}
    {φ ψ θ η : HybridFormula P N}
    (hs : SplitIneq (solvableIneq s φ ψ) (solvableIneq s φ θ) (solvableIneq s φ η))
    (hnb_step : ψ.HasNoBlack → θ.HasNoBlack ∧ η.HasNoBlack)
    (h₁ : SolvableGoal allowBlack Ω ε i₀ i₁ s φ θ L₁ (solvableIneq s φ η :: L₂))
    (h₂ : ∀ M₁, SolvableGoal allowBlack Ω ε i₀ i₁ s φ η M₁ L₂) :
    SolvableGoal allowBlack Ω ε i₀ i₁ s φ ψ L₁ L₂ :=
  have hrel : (solvableIneq s φ ψ).rel = .le := by cases s <;> rfl
  let ⟨out₁, t₁, ha₁, ho₁, htc₁⟩ := h₁; let ⟨out₂, t₂, ha₂, ho₂, htc₂⟩ := h₂ (L₁ ++ out₁)
  let ⟨t12, ha12⟩ := tracePair t₁ t₂ ha₁ ha₂
  ⟨out₁ ++ out₂, .nonAck (.split L₁ L₂ hrel hs) t12, ha12,
    fun e he ↦ (List.mem_append.mp he).elim (ho₁ e) (ho₂ e), fun htc hnb e he ↦
      have hsp := isTopologicallyCorrect_of_splitIneq hs htc
      (List.mem_append.mp he).elim (htc₁ hsp.1 (hnb_step hnb).1 e) (htc₂ hsp.2 (hnb_step hnb).2 e)⟩
private lemma solvable_branch_or_rec (M₁ M₂ : System P N) {s : Polarity} {φ χ : HybridFormula P N}
    (hunif : IsEpsUniform ε.dual s.flip φ)
    (hcrit_case : HasCriticalBranch ε s χ → SolvableGoal allowBlack Ω ε i₀ i₁ s φ χ M₁ M₂) :
    SolvableGoal allowBlack Ω ε i₀ i₁ s φ χ M₁ M₂ := by
  by_cases hc : HasCriticalBranch ε s χ
  · exact hcrit_case hc
  · let e := solvableIneq s φ χ
    let ⟨t, ht⟩ := traceReflOne (allowBlack := allowBlack) (i₀ := i₀) (i₁ := i₁) M₁ M₂ e
    exact ⟨[e], t, ht, fun _ he ↦ List.mem_singleton.mp he ▸
      (by cases s <;> [exact ⟨rfl, .inr (.inl ⟨hunif, unif_nc hc⟩)⟩;
        exact ⟨rfl, .inr (.inl ⟨unif_nc hc, hunif⟩)⟩]),
      fun htc _ _ he ↦ List.mem_singleton.mp he ▸ htc⟩
private lemma stage2_solvable_aux {allowBlack : Bool} :
    ∀ (ψ : HybridFormula P N) (s : Polarity) (φ : HybridFormula P N) (L₁ L₂ : System P N),
      IsEpsUniform ε.dual s.flip φ → HasCriticalBranch ε s ψ → IsPIATree Ω ε s ψ →
      (∀ p, IsEpsCriticalOcc Set.univ ε s p ψ → ∀ q ∈ φ.propVars, Ω q p) →
      (allowBlack = false → ψ.HasNoBlack) → SolvableGoal allowBlack Ω ε i₀ i₁ s φ ψ L₁ L₂
  | .var p, s, φ, L₁, L₂, hunif, hcrit, _, hord, _ => by
    let e := solvableIneq s φ (.var p)
    let ⟨t, ht⟩ := traceReflOne (allowBlack := allowBlack) (i₀ := i₀) (i₁ := i₁) L₁ L₂ e
    simp only [hasCriticalBranchOn_var, Set.mem_univ, true_and] at hcrit
    have ho : ∀ q ∈ φ.propVars, Ω q p := hord p ⟨trivial, by simp [hcrit]⟩
    exact ⟨[e], t, ht, fun _ he ↦ List.mem_singleton.mp he ▸
      (by cases s <;> [exact ⟨rfl, .inr (.inr ⟨rfl, .inl ⟨φ, p, rfl, hcrit.symm, hunif, ho⟩⟩)⟩;
        exact ⟨rfl, .inr (.inr ⟨rfl, .inr ⟨p, φ, rfl, hcrit.symm, hunif, ho⟩⟩)⟩]),
      fun htc _ _ he ↦ List.mem_singleton.mp he ▸ htc⟩
  | .nom _, _, _, _, _, _, hc, _, _, _ | .bot, _, _, _, _, _, hc, _, _, _
  | .top, _, _, _, _, _, hc, _, _, _ => by simp at hc
  | .imp _ _, .neg, _, _, _, _, hc, hp, _, _ => by
    simp only [hasCriticalBranchOn_imp] at hc; exact False.elim (hc.elim hp.1 hp.2)
  | .box _, .neg, _, _, _, _, hc, hp, _, _ | .dotBox _, .neg, _, _, _, _, hc, hp, _, _
  | .blackBox _, .neg, _, _, _, _, hc, hp, _, _ | .blackDotBox _, .neg, _, _, _, _, hc, hp, _, _
  | .dia _, .pos, _, _, _, _, hc, hp, _, _ | .dotDia _, .pos, _, _, _, _, hc, hp, _, _
  | .blackDia _, .pos, _, _, _, _, hc, hp, _, _ | .blackDotDia _, .pos, _, _, _, _, hc, hp, _, _ =>
    False.elim (hp hc)
  | .neg θ, s, φ, L₁, L₂, hu, hc, hp, ho, hnb =>
    solvable_step_res L₁ L₂ (stage2_solvable_aux θ s.flip (.neg φ) L₁ L₂
      (by cases s <;> exact fun p hp t h ↦ hu p hp t ((HybridFormula.occursInSigned_neg ..).mp h))
      (by simpa using hc) hp
      (fun p ⟨_, h⟩ ↦ ho p ⟨trivial, (HybridFormula.occursInSigned_neg ..).mpr h⟩) hnb)
      (by cases s with | pos => exact .negResRight φ θ | neg => exact .negResLeft θ φ) id
  | .and θ η, .pos, φ, L₁, L₂, hu, _, hp, ho, hnb =>
    solvable_split_combine L₁ L₂ (.rightAnd φ θ η .le) id
      (solvable_branch_or_rec L₁ _ hu fun hc ↦ stage2_solvable_aux θ .pos φ L₁ _ hu hc
        hp.1 (fun p ⟨_, h⟩ ↦ ho p ⟨trivial, .inl h⟩) (fun b ↦ (hnb b).1))
      (fun M₁ ↦ solvable_branch_or_rec M₁ L₂ hu fun hc ↦ stage2_solvable_aux η .pos φ M₁ L₂
        hu hc hp.2 (fun p ⟨_, h⟩ ↦ ho p ⟨trivial, .inr h⟩) (fun b ↦ (hnb b).2))
  | .and θ η, .neg, φ, L₁, L₂, hu, hc, hp, ho, hnb => by
    simp only [hasCriticalBranchOn_and] at hc; rcases hp with ⟨hnc, hp₁, hΩ⟩ | ⟨hnc, hp₂, hΩ⟩
    · exact solvable_step_res L₁ L₂ (stage2_solvable_aux θ .neg (.imp η φ) L₁ L₂
        (fun p hp t h ↦ h.elim (unif_nc hnc p hp t) (hu p hp t)) (hc.resolve_right hnc) hp₁
        (fun p c q h ↦ (HybridFormula.mem_propVars_iff.mp h).elim (hΩ p c q)
          (ho p ⟨trivial, .inl c.2⟩ q)) (fun b ↦ (hnb b).1)) (.andRes1 θ η φ) (·.1)
    · exact solvable_step_res L₁ L₂ (stage2_solvable_aux η .neg (.imp θ φ) L₁ L₂
        (fun p hp t h ↦ h.elim (unif_nc hnc p hp t) (hu p hp t)) (hc.resolve_left hnc) hp₂
        (fun p c q h ↦ (HybridFormula.mem_propVars_iff.mp h).elim (hΩ p c q)
          (ho p ⟨trivial, .inr c.2⟩ q)) (fun b ↦ (hnb b).2)) (.andRes2 θ η φ) (·.2)
  | .or θ η, .neg, φ, L₁, L₂, hu, _, hp, ho, hnb =>
    solvable_split_combine L₁ L₂ (.leftOr θ η φ .le) id
      (solvable_branch_or_rec L₁ _ hu fun hc ↦ stage2_solvable_aux θ .neg φ L₁ _ hu hc
        hp.1 (fun p ⟨_, h⟩ ↦ ho p ⟨trivial, .inl h⟩) (fun b ↦ (hnb b).1))
      (fun M₁ ↦ solvable_branch_or_rec M₁ L₂ hu fun hc ↦ stage2_solvable_aux η .neg φ M₁ L₂
        hu hc hp.2 (fun p ⟨_, h⟩ ↦ ho p ⟨trivial, .inr h⟩) (fun b ↦ (hnb b).2))
  | .or θ η, .pos, φ, L₁, L₂, hu, hc, hp, ho, hnb => by
    simp only [hasCriticalBranchOn_or] at hc; rcases hp with ⟨hnc, hp₁, hΩ⟩ | ⟨hnc, hp₂, hΩ⟩
    · exact solvable_step_res L₁ L₂ (stage2_solvable_aux θ .pos (.and φ (.neg η)) L₁ L₂
        (fun p hp t h ↦ h.elim (hu p hp t) fun h ↦
          unif_nc hnc p hp t ((HybridFormula.occursInSigned_neg ..).mp h))
        (hc.resolve_right hnc) hp₁ (fun p c q h ↦ (HybridFormula.mem_propVars_iff.mp h).elim
          (ho p ⟨trivial, .inl c.2⟩ q) (hΩ p c q)) (fun b ↦ (hnb b).1)) (.orRes2 φ θ η) (·.1)
    · exact solvable_step_res L₁ L₂ (stage2_solvable_aux η .pos (.and φ (.neg θ)) L₁ L₂
        (fun p hp t h ↦ h.elim (hu p hp t) fun h ↦
          unif_nc hnc p hp t ((HybridFormula.occursInSigned_neg ..).mp h))
        (hc.resolve_left hnc) hp₂ (fun p c q h ↦ (HybridFormula.mem_propVars_iff.mp h).elim
          (ho p ⟨trivial, .inr c.2⟩ q) (hΩ p c q)) (fun b ↦ (hnb b).2)) (.orRes1 φ θ η) (·.2)
  | .imp θ η, .pos, φ, L₁, L₂, hu, hc, hp, ho, hnb => by
    simp only [hasCriticalBranchOn_imp] at hc; rcases hp with ⟨hnc, hp₁, hΩ⟩ | ⟨hnc, hp₂, hΩ⟩
    · exact solvable_step_res L₁ L₂ (stage2_solvable_aux θ .neg (.imp φ η) L₁ L₂
        (fun p hp t h ↦ h.elim (hu p hp t) (unif_nc hnc p hp t)) (hc.resolve_right hnc) hp₁
        (fun p c q h ↦ (HybridFormula.mem_propVars_iff.mp h).elim (ho p ⟨trivial, .inl c.2⟩ q)
          (hΩ p c q)) (fun b ↦ (hnb b).1)) (.impRes2 φ θ η) (·.1)
    · exact solvable_step_res L₁ L₂ (stage2_solvable_aux η .pos (.and φ θ) L₁ L₂
        (fun p hp t h ↦ h.elim (hu p hp t) (unif_nc hnc p hp t)) (hc.resolve_left hnc) hp₂
        (fun p c q h ↦ (HybridFormula.mem_propVars_iff.mp h).elim (ho p ⟨trivial, .inr c.2⟩ q)
          (hΩ p c q)) (fun b ↦ (hnb b).2)) (.impRes1 φ θ η) (·.2)
  | .box θ, .pos, φ, L₁, L₂, hu, hc, hp, ho, hnb => solvable_step_res L₁ L₂
      (stage2_solvable_aux θ .pos (.blackDia φ) L₁ L₂ hu hc hp ho hnb) (.boxRes φ θ) id
  | .dotBox θ, .pos, φ, L₁, L₂, hu, hc, hp, ho, hnb => solvable_step_res L₁ L₂
      (stage2_solvable_aux θ .pos (.blackDotDia φ) L₁ L₂ hu hc hp ho hnb) (.dotBoxRes φ θ) id
  | .blackBox θ, .pos, φ, L₁, L₂, hu, hc, hp, ho, hnb => solvable_step_black L₁ L₂ hnb
      (stage2_solvable_aux θ .pos (.dia φ) L₁ L₂ hu hc hp ho (fun h ↦ by cases h)) (.blackBoxRes ..)
  | .blackDotBox θ, .pos, φ, L₁, L₂, hu, hc, hp, ho, hnb => solvable_step_black L₁ L₂ hnb
      (stage2_solvable_aux θ .pos (.dotDia φ) L₁ L₂ hu hc hp ho (fun h ↦ by cases h))
      (.blackDotBoxRes ..)
  | .dia θ, .neg, φ, L₁, L₂, hu, hc, hp, ho, hnb => solvable_step_res L₁ L₂
      (stage2_solvable_aux θ .neg (.blackBox φ) L₁ L₂ hu hc hp ho hnb) (.diaRes θ φ) id
  | .dotDia θ, .neg, φ, L₁, L₂, hu, hc, hp, ho, hnb => solvable_step_res L₁ L₂
      (stage2_solvable_aux θ .neg (.blackDotBox φ) L₁ L₂ hu hc hp ho hnb) (.dotDiaRes θ φ) id
  | .blackDia θ, .neg, φ, L₁, L₂, hu, hc, hp, ho, hnb => solvable_step_black L₁ L₂ hnb
      (stage2_solvable_aux θ .neg (.box φ) L₁ L₂ hu hc hp ho (fun h ↦ by cases h)) (.blackDiaRes ..)
  | .blackDotDia θ, .neg, φ, L₁, L₂, hu, hc, hp, ho, hnb => solvable_step_black L₁ L₂ hnb
      (stage2_solvable_aux θ .neg (.dotBox φ) L₁ L₂ hu hc hp ho (fun h ↦ by cases h))
      (.blackDotDiaRes ..)

/-- Stage 2 solvable-inequality residuation lemma (Section 8, lines 1548–1616): every
$(\Omega, \epsilon)$-solvable ordering inequality reduces without Ackermann steps to pure,
receiving, and solved inequalities, preserving topological correctness whenever the input is
topologically correct and black-free. -/
theorem stage2_solvable_residuation (L₁ L₂ : System P N) {ineq : Inequality P N}
    (hrel : ineq.rel = .le) (hsolv : ineq.IsSolvable Ω ε)
    (hnb : allowBlack = false → ineq.HasNoBlack) :
    ∃ out : System P N,
      ∃ t : Stage2Trace allowBlack i₀ i₁ (L₁ ++ ineq :: L₂) (L₁ ++ out ++ L₂),
        t.ackermannSystems = [] ∧
        (∀ e ∈ out, e.rel = .le ∧ (e.IsPure ∨ e.IsReceiving ε ∨ e.IsSolved Ω ε)) ∧
        (ineq.IsTopologicallyCorrect → ineq.HasNoBlack → ∀ e ∈ out, e.IsTopologicallyCorrect) := by
  rcases ineq with ⟨lhs, rel, rhs⟩; dsimp only at hrel; subst hrel
  rcases hsolv with ⟨hu, hc, hp, ho⟩ | ⟨hu, hc, hp, ho⟩
  · let ⟨o, t, ha, h, c⟩ := stage2_solvable_aux (allowBlack := allowBlack) (i₀ := i₀) (i₁ := i₁)
      lhs .neg rhs L₁ L₂ hu hc hp ho (fun b ↦ (hnb b).1); exact ⟨o, t, ha, h, fun h1 h2 ↦ c h1 h2.1⟩
  · let ⟨o, t, ha, h, c⟩ := stage2_solvable_aux (allowBlack := allowBlack) (i₀ := i₀) (i₁ := i₁)
      rhs .pos lhs L₁ L₂ hu hc hp ho (fun b ↦ (hnb b).2); exact ⟨o, t, ha, h, fun h1 h2 ↦ c h1 h2.2⟩

end Stage2Residuation

/-! ## Section 6: Ackermann Elimination Loop -/

section AckermannLoop

variable {allowBlack : Bool} {Ω : P → P → Prop} {ε : OrderType P} {i₀ i₁ : N}

private lemma isPure_disjList {θs : List (HybridFormula P N)} (h : ∀ θ ∈ θs, θ.IsPure) :
    (HybridFormula.disjList θs).IsPure := match θs with
  | [] => trivial | [θ] => h θ (by simp)
  | θ₁ :: θ₂ :: tl => ⟨h θ₁ (by simp), isPure_disjList (fun θ hθ ↦ h θ (by simp [hθ]))⟩
private lemma isPure_conjList {θs : List (HybridFormula P N)} (h : ∀ θ ∈ θs, θ.IsPure) :
    (HybridFormula.conjList θs).IsPure := match θs with
  | [] => trivial | θ :: tl => ⟨h θ (by simp), isPure_conjList (fun ψ hψ ↦ h ψ (by simp [hψ]))⟩
private lemma occursInSigned_subst_of_isPure {s t : Polarity} {p q : P}
    {φ η : HybridFormula P N} (hη : η.IsPure)
    (h : (φ.subst p η).OccursInSigned s t q) : q ≠ p ∧ φ.OccursInSigned s t q := by classical
  induction φ generalizing s with
  | var r =>
    by_cases hr : r = p
    · subst hr; exact (HybridFormula.not_occursInSigned_of_isPure hη s t q (by simpa using h)).elim
    · simp only [HybridFormula.subst_var_ne hr, HybridFormula.occursInSigned_var] at h
      exact ⟨h.2 ▸ hr, by simp [h.1, h.2]⟩
  | nom _ | bot | top => simp at h
  | neg _ ih =>
    exact (ih (s := s.flip) ((HybridFormula.occursInSigned_neg ..).mp h)).imp_right
      (HybridFormula.occursInSigned_neg ..).mpr
  | box _ ih | dia _ ih | dotDia _ ih | dotBox _ ih | blackBox _ ih | blackDia _ ih
  | blackDotBox _ ih | blackDotDia _ ih => exact ih h
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    exact h.elim (fun h₁ ↦ (ih₁ h₁).imp_right .inl) (fun h₂ ↦ (ih₂ h₂).imp_right .inr)
  | imp _ _ ih₁ ih₂ =>
    exact ((HybridFormula.occursInSigned_imp ..).mp h).elim
      (fun h₁ ↦ (ih₁ (s := s.flip) h₁).imp_right ((HybridFormula.occursInSigned_imp ..).mpr ∘ .inl))
      (fun h₂ ↦ (ih₂ (s := s) h₂).imp_right ((HybridFormula.occursInSigned_imp ..).mpr ∘ .inr))
private lemma mem_propVars_subst_of_isPure {p q : P} {φ η : HybridFormula P N} (hη : η.IsPure)
    (hq : q ∈ (φ.subst p η).propVars) : q ≠ p ∧ q ∈ φ.propVars :=
  let ⟨_, ht⟩ := HybridFormula.mem_propVars_iff_exists_occursInSigned (s := .pos).mp hq
  (occursInSigned_subst_of_isPure hη ht).imp_right HybridFormula.mem_propVars_of_occursInSigned
private lemma isEpsUniform_subst_of_isPure {s : Polarity} {p : P} {φ η : HybridFormula P N}
    (hη : η.IsPure) (h : IsEpsUniform ε s φ) : IsEpsUniform ε s (φ.subst p η) :=
  fun q hq t ho ↦ h q hq t (occursInSigned_subst_of_isPure hη ho).2
private lemma pol_of_isEpsUniform_dual {s : Polarity} {p : P} {φ : HybridFormula P N}
    (h : IsEpsUniform ε.dual s φ) : ¬ φ.OccursWithPolarity (s.mul (ε p)) p := by
  intro ho; have h1 := h p trivial (ε p) ho; cases hε : ε p <;> simp [hε] at h1
private lemma split_bounds (mk : HybridFormula P N → Inequality P N) (S : System P N) :
    ∃ (θs : List (HybridFormula P N)) (rest : System P N),
      List.Perm S (θs.map mk ++ rest) ∧ (∀ θ ∈ θs, mk θ ∈ S) ∧
      (∀ e ∈ rest, e ∈ S ∧ ∀ θ, e ≠ mk θ) := by classical
  induction S with
  | nil => exact ⟨[], [], .refl _, by simp, by simp⟩
  | cons hd tl ih =>
    rcases ih with ⟨θs, rest, hperm, hθ, hr⟩; by_cases h : ∃ θ, hd = mk θ
    · rcases h with ⟨θ, rfl⟩; exact ⟨θ :: θs, rest, hperm.cons _,
        fun _ hx ↦ (List.mem_cons.mp hx).elim (by rintro rfl; simp) (fun hx ↦ by simp [hθ _ hx]),
        fun e he ↦ ⟨List.mem_cons_of_mem _ (hr e he).1, (hr e he).2⟩⟩
    · push Not at h; exact ⟨θs, hd :: rest, (hperm.cons hd).trans List.perm_middle.symm,
        fun x hx ↦ List.mem_cons_of_mem _ (hθ x hx), fun e he ↦ (List.mem_cons.mp he).elim
          (by rintro rfl; exact ⟨by simp, h⟩)
          (fun he ↦ ⟨List.mem_cons_of_mem _ (hr e he).1, (hr e he).2⟩)⟩
private lemma subst_preserves_shape {p : P} {η : HybridFormula P N} (hη : η.IsPure)
    {e : Inequality P N} (hshape : e.IsPure ∨ e.IsReceiving ε ∨ e.IsSolved Ω ε)
    (hno_r : ε p = .pos → ∀ θ, e ≠ .leIneq θ (.var p))
    (hno_l : ε p = .neg → ∀ θ, e ≠ .leIneq (.var p) θ) :
    (e.subst p η).IsPure ∨ (e.subst p η).IsReceiving ε ∨ (e.subst p η).IsSolved Ω ε := by
  rcases hshape with hp | hr | ⟨_, ⟨θ, r, rfl, hεr, hu, ho⟩ | ⟨r, θ, rfl, hεr, hu, ho⟩⟩
  · exact .inl (by rwa [Inequality.subst_of_isPure hp])
  · exact .inr (.inl ⟨isEpsUniform_subst_of_isPure hη hr.1, isEpsUniform_subst_of_isPure hη hr.2⟩)
  · have hne : r ≠ p := fun h ↦ hno_r (h ▸ hεr) θ (by subst h; rfl)
    exact .inr (.inr ⟨rfl, .inl ⟨θ.subst p η, r, by simp [Inequality.subst_def, hne], hεr,
      isEpsUniform_subst_of_isPure hη hu, fun q hq ↦ ho q (mem_propVars_subst_of_isPure hη hq).2⟩⟩)
  · have hne : r ≠ p := fun h ↦ hno_l (h ▸ hεr) θ (by subst h; rfl)
    exact .inr (.inr ⟨rfl, .inr ⟨r, θ.subst p η, by simp [Inequality.subst_def, hne], hεr,
      isEpsUniform_subst_of_isPure hη hu, fun q hq ↦ ho q (mem_propVars_subst_of_isPure hη hq).2⟩⟩)
private lemma card_systemPropVars_lt_of_subst {p : P} {η : HybridFormula P N} {rest S : System P N}
    (hη : η.IsPure) (hp : p ∈ systemPropVars S) (hsub : ∀ e ∈ rest, e ∈ S) :
    (systemPropVars (rest.map fun e ↦ e.subst p η)).card < (systemPropVars S).card := by classical
  have hm := fun {q φ} (h : q ∈ (HybridFormula.subst φ p η).propVars) ↦
    mem_propVars_subst_of_isPure hη h
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun q hq ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [mem_systemPropVars_iff, List.mem_map] at hq ⊢; rcases hq with ⟨_, ⟨e, he, rfl⟩, hqe⟩
    exact ⟨e, hsub e he, Inequality.mem_propVars_iff.mpr
      ((Inequality.mem_propVars_iff.mp hqe).imp (fun h ↦ (hm h).2) (fun h ↦ (hm h).2))⟩
  · rw [← heq] at hp; simp only [mem_systemPropVars_iff, List.mem_map] at hp
    rcases hp with ⟨_, ⟨e, _, rfl⟩, hpe⟩
    exact (Inequality.mem_propVars_iff.mp hpe).elim (fun h ↦ (hm h).1 rfl) (fun h ↦ (hm h).1 rfl)
private lemma ackermann_rest_pol {s : Polarity} {p : P} {e : Inequality P N} (hε : ε p = s)
    (hshape : e.IsPure ∨ e.IsReceiving ε ∨ e.IsSolved Ω ε)
    (hno_r : s = .pos → ∀ θ, e ≠ .leIneq θ (.var p))
    (hno_l : s = .neg → ∀ θ, e ≠ .leIneq (.var p) θ) :
    ¬ e.lhs.OccursWithPolarity s.flip p ∧ ¬ e.rhs.OccursWithPolarity s p := by
  rcases hshape with hp | hr | ⟨_, ⟨θ, r, rfl, hεr, hu, _⟩ | ⟨r, θ, rfl, hεr, hu, _⟩⟩
  · have np := fun {φ : HybridFormula P N} (h : φ.IsPure) t ho ↦
      HybridFormula.not_occursInSigned_of_isPure h .pos t p
        (by simpa [HybridFormula.occursInSigned_def] using ho)
    exact ⟨np hp.1 s.flip, np hp.2 s⟩
  · exact ⟨by simpa [hε] using pol_of_isEpsUniform_dual (p := p) hr.1,
      by simpa [hε] using pol_of_isEpsUniform_dual (p := p) hr.2⟩
  · have hne : r ≠ p := fun h ↦ by subst h; rw [hε] at hεr; exact hno_r hεr θ rfl
    exact ⟨by simpa [hε] using pol_of_isEpsUniform_dual (p := p) hu, by cases s <;> simp [hne]⟩
  · have hne : r ≠ p := fun h ↦ by subst h; rw [hε] at hεr; exact hno_l hεr θ rfl
    exact ⟨by cases s <;> simp [hne], by simpa [hε] using pol_of_isEpsUniform_dual (p := p) hu⟩
private lemma ack_bound_pure {S : System P N} {s : Polarity} {p : P} {θ : HybridFormula P N}
    (hε : ε p = s) (hmin : ∀ q ∈ systemPropVars S, ¬ Ω q p) (hm : solvableIneq s θ (.var p) ∈ S)
    (hs : (solvableIneq s θ (.var p)).IsPure ∨ (solvableIneq s θ (.var p)).IsReceiving ε ∨
      (solvableIneq s θ (.var p)).IsSolved Ω ε) : θ.IsPure := by
  classical
  have hord : (∀ q ∈ θ.propVars, Ω q p) → θ.IsPure := fun ho ↦ by
    rw [HybridFormula.isPure_iff_propVars_eq_empty, Finset.eq_empty_iff_forall_notMem]
    exact fun q hq ↦ hmin q (mem_systemPropVars_iff.mpr ⟨_, hm, Inequality.mem_propVars_iff.mpr
      (by cases s <;> [exact .inl hq; exact .inr hq])⟩) (ho q hq)
  cases s with
  | pos => rcases hs with hp | hr | ⟨_, ⟨_, _, ⟨⟩, _, _, ho⟩ | ⟨_, _, ⟨⟩, _, hu, _⟩⟩ <;>
      [exact hp.1; exact False.elim (by simpa [hε] using pol_of_isEpsUniform_dual (p := p) hr.2);
       exact hord ho; exact False.elim (by simpa [hε] using pol_of_isEpsUniform_dual (p := p) hu)]
  | neg => rcases hs with hp | hr | ⟨_, ⟨_, _, ⟨⟩, _, hu, _⟩ | ⟨_, _, ⟨⟩, _, _, ho⟩⟩ <;>
      [exact hp.2; exact False.elim (by simpa [hε] using pol_of_isEpsUniform_dual (p := p) hr.1);
       exact False.elim (by simpa [hε] using pol_of_isEpsUniform_dual (p := p) hu); exact hord ho]

/-- Ackermann elimination loop (Section 8, lines 1626–1634): given a dependence order `<_Ω` and
an `AllLe` system whose every inequality is pure, receiving, or solved, repeated right- and
left-handed Ackermann steps eliminate all propositional variables, yielding a topologically
correct trace whenever the input system is topologically correct. -/
theorem stage2_ackermann_loop (hΩ : IsDependenceOrder Ω) :
    ∀ (S : System P N), System.AllLe S →
      (∀ e ∈ S, e.IsPure ∨ e.IsReceiving ε ∨ e.IsSolved Ω ε) →
      ∃ S_pure : System P N, ∃ t : Stage2Trace allowBlack i₀ i₁ S S_pure,
        System.IsPure S_pure ∧ (System.IsTopologicallyCorrect S → t.IsTopologicallyCorrect) := by
  classical
  intro S
  induction hn : (systemPropVars S).card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    intro hall hshape; by_cases hV : (systemPropVars S).Nonempty
    · rcases hΩ.exists_minimal hV with ⟨p, hp, hmin⟩
      have hnp : ∀ {θ : HybridFormula P N}, θ.IsPure → p ∉ θ.propVars := fun h ↦ by
        simp [HybridFormula.isPure_iff_propVars_eq_empty.mp h]
      have hrec : ∀ {η : HybridFormula P N} {rest : System P N},
          η.IsPure → (∀ e ∈ rest, e ∈ S) →
          (ε p = .pos → ∀ e ∈ rest, ∀ θ, e ≠ .leIneq θ (.var p)) →
          (ε p = .neg → ∀ e ∈ rest, ∀ θ, e ≠ .leIneq (.var p) θ) →
          ∃ S_pure, ∃ t : Stage2Trace allowBlack i₀ i₁ (rest.map fun e ↦ e.subst p η) S_pure,
            System.IsPure S_pure ∧ (System.IsTopologicallyCorrect _ → t.IsTopologicallyCorrect) :=
        fun hη hsub hnr hnl ↦ ih _ (hn ▸ card_systemPropVars_lt_of_subst hη hp hsub) _ rfl
          (fun _ he ↦ by rcases List.mem_map.mp he with ⟨o, ho, rfl⟩; exact hall o (hsub o ho))
          (fun _ he ↦ by rcases List.mem_map.mp he with ⟨o, ho, rfl⟩
                         exact subst_preserves_shape hη (hshape o (hsub o ho))
                           (fun h ↦ hnr h o ho) (fun h ↦ hnl h o ho))
      cases hε : ε p with
      | pos =>
        rcases split_bounds (fun θ ↦ .leIneq θ (.var p)) S with ⟨θs, rest, hperm, hθm, hrm⟩
        have hθp := fun θ hθ ↦ ack_bound_pure (s := .pos) hε hmin (hθm θ hθ) (hshape _ (hθm θ hθ))
        have hack : RightAckermannStep p θs rest S _ := ⟨hperm, fun θ hθ ↦ hnp (hθp θ hθ),
          fun e he ↦ ⟨hall e (hrm e he).1, ackermann_rest_pol hε
            (hshape e (hrm e he).1) (fun _ ↦ (hrm e he).2) (fun h ↦ by cases h)⟩, rfl⟩
        let ⟨Sp, t, hpo, htco⟩ := hrec (isPure_disjList hθp) (fun e he ↦ (hrm e he).1)
          (fun _ e he ↦ (hrm e he).2) (fun h ↦ by rw [hε] at h; cases h)
        exact ⟨Sp, .rightAck p θs rest hack t, hpo, fun htc X hX ↦ (List.mem_cons.mp hX).elim
          (· ▸ htc) (htco (isTopologicallyCorrect_of_rightAckermannStep hack htc) X)⟩
      | neg =>
        rcases split_bounds (fun θ ↦ .leIneq (.var p) θ) S with ⟨θs, rest, hperm, hθm, hrm⟩
        have hθp := fun θ hθ ↦ ack_bound_pure (s := .neg) hε hmin (hθm θ hθ) (hshape _ (hθm θ hθ))
        have hack : LeftAckermannStep p θs rest S _ := ⟨hperm, fun θ hθ ↦ hnp (hθp θ hθ),
          fun e he ↦ ⟨hall e (hrm e he).1, ackermann_rest_pol hε
            (hshape e (hrm e he).1) (fun h ↦ by cases h) (fun _ ↦ (hrm e he).2)⟩, rfl⟩
        let ⟨Sp, t, hpo, htco⟩ := hrec (isPure_conjList hθp) (fun e he ↦ (hrm e he).1)
          (fun h ↦ by rw [hε] at h; cases h) (fun _ e he ↦ (hrm e he).2)
        exact ⟨Sp, .leftAck p θs rest hack t, hpo, fun htc X hX ↦ (List.mem_cons.mp hX).elim
          (· ▸ htc) (htco (isTopologicallyCorrect_of_leftAckermannStep hack htc) X)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hV
      refine ⟨S, .refl S, fun e he ↦ ?_, fun _ _ hX ↦ by cases hX⟩
      rw [Inequality.isPure_iff_propVars_eq_empty, Finset.eq_empty_iff_forall_notMem]
      exact fun q hq ↦ Finset.notMem_empty q (hV ▸ mem_systemPropVars_iff.mpr ⟨e, he, hq⟩)

end AckermannLoop

/-! ## Section 7: Main Success and Topological-Correctness Theorems -/

section MainTheorems

variable {allowBlack : Bool} {Ω : P → P → Prop} {ε : OrderType P} {i₀ i₁ : N}

private lemma stage2_system_map {P₀ P₁ : Inequality P N → Prop}
    (hstep : ∀ (L₁ L₂ : System P N) (e : Inequality P N), P₀ e →
      ∃ out : System P N, ∃ t : Stage2Trace allowBlack i₀ i₁ (L₁ ++ e :: L₂) (L₁ ++ out ++ L₂),
        t.ackermannSystems = [] ∧ ∀ e' ∈ out, P₁ e')
    (L₁ L L₂ : System P N) (hL : ∀ e ∈ L, P₀ e) :
    ∃ out : System P N, ∃ t : Stage2Trace allowBlack i₀ i₁ (L₁ ++ L ++ L₂) (L₁ ++ out ++ L₂),
      t.ackermannSystems = [] ∧ ∀ e' ∈ out, P₁ e' :=
  match L with
  | [] => ⟨[], traceCast rfl (by simp) (.refl _), by rw [ackermannSystems_traceCast]; rfl, by simp⟩
  | e :: tl =>
    let ⟨o₁, t₁, ha₁, ho₁⟩ := hstep L₁ (tl ++ L₂) e (hL e (by simp))
    let ⟨o₂, t₂, ha₂, ho₂⟩ := stage2_system_map hstep (L₁ ++ o₁) tl L₂
      (fun x hx ↦ hL x (List.mem_cons_of_mem _ hx))
    ⟨o₁ ++ o₂, (traceCast (by simp) (by simp [List.append_assoc]) t₁).trans
        (traceCast rfl (by simp [List.append_assoc]) t₂),
      by simp [ackermannSystems_traceCast, ha₁, ha₂],
      fun x hx ↦ (List.mem_append.mp hx).elim (ho₁ x) (ho₂ x)⟩
private lemma traceInitApprox {ants outα outβ : System P N} {α β : HybridFormula P N}
    (tα : Stage2Trace allowBlack i₀ i₁
      (ants ++ .leIneq (.nom i₀) α :: [.leIneq β (.neg (.nom i₁))])
      (ants ++ outα ++ [.leIneq β (.neg (.nom i₁))]))
    (tβ : Stage2Trace allowBlack i₀ i₁
      ((ants ++ outα) ++ .leIneq β (.neg (.nom i₁)) :: []) ((ants ++ outα) ++ outβ ++ []))
    (haα : tα.ackermannSystems = []) (haβ : tβ.ackermannSystems = []) :
    ∃ t : Stage2Trace allowBlack i₀ i₁ (initSystem ants i₀ α i₁ β) (ants ++ outα ++ outβ),
      t.ackermannSystems = [] :=
  ⟨(traceCast (initSystem_def ants i₀ α i₁ β).symm rfl tα).trans
    (traceCast rfl (List.append_nil _) tβ), by simp [ackermannSystems_traceCast, haα, haβ]⟩
private lemma exists_albaBranchList {ants : MetaConjIneq P N} (Q : System P N → Prop)
    (pairs : List (HybridFormula P N × HybridFormula P N))
    (h : ∀ p ∈ pairs, ∃ b : AlbaBranch allowBlack ants p.1 p.2,
      ∀ S ∈ b.trace.ackermannSystems, Q S) :
    ∃ bs : AlbaBranchList allowBlack ants pairs, ∀ S ∈ bs.ackermannSystems, Q S :=
  match pairs with
  | [] => ⟨.nil, by simp⟩
  | hd :: tl =>
    let ⟨b, hb⟩ := h hd (by simp)
    let ⟨bs, hbs⟩ := exists_albaBranchList Q tl (fun p hp ↦ h p (List.mem_cons_of_mem _ hp))
    ⟨.cons b bs, fun S hS ↦ (List.mem_append.mp hS).elim (hb S) (hbs S)⟩
private abbrev BranchIn (allowBlack : Bool) (Ω : P → P → Prop) (ε : OrderType P) (TC : Prop)
    (e : Inequality P N) : Prop :=
  e.rel = .le ∧
    ((e.IsPure ∨ e.IsReceiving ε ∨ e.IsSolved Ω ε) ∧ (TC → ¬ e.IsPure → e.IsTopologicallyCorrect) ∨
      (e.IsSolvable Ω ε ∧ (allowBlack = false → e.HasNoBlack) ∧
        (TC → e.IsTopologicallyCorrect ∧ e.HasNoBlack)))
private lemma finish_branch_from_system {ants S₁ : MetaConjIneq P N} {α β : HybridFormula P N}
    {TC : Prop} (hΩ : IsDependenceOrder Ω) (hne : i₀ ≠ i₁)
    (hi₀ : i₀ ∉ QuasiInequality.nomVars ⟨ants, [.leIneq α β]⟩)
    (hi₁ : i₁ ∉ QuasiInequality.nomVars ⟨ants, [.leIneq α β]⟩)
    (t_approx : Stage2Trace allowBlack i₀ i₁ (initSystem ants i₀ α i₁ β) S₁)
    (ha_approx : t_approx.ackermannSystems = [])
    (hS₁ : ∀ e ∈ S₁, BranchIn allowBlack Ω ε TC e) :
    ∃ b : AlbaBranch allowBlack ants α β, TC → b.trace.IsTopologicallyCorrect :=
  let ⟨S₂, t_res, ha_res, hS₂⟩ := stage2_system_map (allowBlack := allowBlack) (i₀ := i₀) (i₁ := i₁)
    (P₀ := BranchIn allowBlack Ω ε TC)
    (P₁ := fun e ↦ e.rel = .le ∧ (e.IsPure ∨ e.IsReceiving ε ∨ e.IsSolved Ω ε) ∧
      (TC → ¬ e.IsPure → e.IsTopologicallyCorrect))
    (fun M₁ M₂ e ⟨hrel, hcl⟩ ↦ hcl.elim
      (fun ⟨hdone, htc⟩ ↦
        let ⟨t, ht⟩ := traceReflOne (allowBlack := allowBlack) (i₀ := i₀) (i₁ := i₁) M₁ M₂ e
        ⟨[e], t, ht, fun _ hx ↦ List.mem_singleton.mp hx ▸ ⟨hrel, hdone, htc⟩⟩)
      (fun ⟨hs, henb, htc⟩ ↦
        let ⟨out, t, ha, hout, htc_r⟩ := stage2_solvable_residuation M₁ M₂ hrel hs henb
        ⟨out, t, ha, fun x hx ↦
          ⟨(hout x hx).1, (hout x hx).2, fun hTC _ ↦ htc_r (htc hTC).1 (htc hTC).2 x hx⟩⟩))
    [] S₁ [] hS₁
  let ⟨S_pure, t_ack, hpure, htc_ack⟩ := stage2_ackermann_loop (allowBlack := allowBlack)
    (i₀ := i₀) (i₁ := i₁) hΩ S₂ (fun e he ↦ (hS₂ e he).1) (fun e he ↦ (hS₂ e he).2.1)
  ⟨⟨i₀, i₁, hne, hi₀, hi₁, S_pure,
      (t_approx.trans (traceCast (by simp) (by simp) t_res)).trans t_ack, hpure⟩,
    fun hTC S hS ↦ htc_ack (fun e he hnp ↦ (hS₂ e he).2.2 hTC hnp) S
      (by simpa [ha_approx, ackermannSystems_traceCast, ha_res] using hS)⟩
private lemma build_inductive_branch [Infinite N] {ants : MetaConjIneq P N}
    {α β : HybridFormula P N} (hΩ : IsDependenceOrder Ω) (hants_le : System.AllLe ants)
    (hants : ∀ i ∈ ants, i.IsReceiving ε ∨ i.IsSolvable Ω ε)
    (hα : IsDefiniteInductiveTree Ω ε .pos α) (hβ : IsDefiniteInductiveTree Ω ε .neg β)
    (hnb : allowBlack = false → (∀ i ∈ ants, i.HasNoBlack) ∧ α.HasNoBlack ∧ β.HasNoBlack) :
    ∃ b : AlbaBranch allowBlack ants α β,
      (allowBlack = false ∧ (∀ i ∈ ants, i.IsTopologicallyCorrect) ∧
        (α.IsSyntacticallyOpen ∨ ∃ ξ, α = .dotDia ξ ∧ ξ.IsSyntacticallyOpen) ∧
        β.IsSyntacticallyClosed) → b.trace.IsTopologicallyCorrect := by
  let TC : Prop := allowBlack = false ∧ (∀ i ∈ ants, i.IsTopologicallyCorrect) ∧
    (α.IsSyntacticallyOpen ∨ ∃ ξ, α = .dotDia ξ ∧ ξ.IsSyntacticallyOpen) ∧ β.IsSyntacticallyClosed
  let ⟨i₀, i₁, hne, hi₀, hi₁⟩ := exists_fresh_nom_pair ants α β
  let ⟨oα, tα, hα₁, hoα, cα⟩ := stage2_approx_pos (allowBlack := allowBlack) (Ω := Ω) (ε := ε)
    (i₀ := i₀) (i₁ := i₁) (i := i₀) ants [.leIneq β (.neg (.nom i₁))] hα (fun b ↦ (hnb b).2.1)
  let ⟨oβ, tβ, hβ₁, hoβ, cβ⟩ := stage2_approx_neg (allowBlack := allowBlack) (Ω := Ω) (ε := ε)
    (i₀ := i₀) (i₁ := i₁) (i := i₁) (ants ++ oα) [] hβ (fun b ↦ (hnb b).2.2)
  let ⟨t_ap, ha_ap⟩ := traceInitApprox tα tβ hα₁ hβ₁
  have hnp : ∀ {e : Inequality P N}, e.IsSolvable Ω ε → ¬ e.IsPure := fun hs hp ↦
    hs.elim (fun h ↦ not_hasCriticalBranchOn_of_isPure hp.1 h.2.1)
      (fun h ↦ not_hasCriticalBranchOn_of_isPure hp.2 h.2.1)
  have hfrom : ∀ {e : Inequality P N}, e.IsApproxOutput Ω ε → (allowBlack = false → e.HasNoBlack) →
      (TC → ¬ e.IsPure → e.IsTopologicallyCorrect) → BranchIn allowBlack Ω ε TC e := by
    rintro e ⟨hrel, hp | hr | ⟨j, _, rfl, hcr, hp⟩ | ⟨j, _, rfl, hcr, hp⟩⟩ henb hetc
    · exact ⟨hrel, .inl ⟨.inl hp, hetc⟩⟩
    · exact ⟨hrel, .inl ⟨.inr (.inl hr), hetc⟩⟩
    · let hs := isSolvable_of_nom_le_pia (i := j) hcr hp
      exact ⟨rfl, .inr ⟨hs, henb, fun hTC ↦ ⟨hetc hTC (hnp hs), henb hTC.1⟩⟩⟩
    · let hs := isSolvable_of_pia_le_neg_nom (i := j) hcr hp
      exact ⟨rfl, .inr ⟨hs, henb, fun hTC ↦ ⟨hetc hTC (hnp hs), henb hTC.1⟩⟩⟩
  exact finish_branch_from_system (ε := ε) (TC := TC) hΩ hne hi₀ hi₁ t_ap ha_ap fun e he ↦
    (List.mem_append.mp he).elim (fun h12 ↦ (List.mem_append.mp h12).elim
      (fun ha ↦ ⟨hants_le e ha, (hants e ha).elim
        (fun hr ↦ .inl ⟨.inr (.inl hr), fun hTC _ ↦ hTC.2.1 e ha⟩)
        (fun hs ↦ .inr ⟨hs, fun b ↦ (hnb b).1 e ha, fun hTC ↦ ⟨hTC.2.1 e ha, (hnb hTC.1).1 e ha⟩⟩)⟩)
      (fun hm ↦ hfrom (hoα e hm).1 (hoα e hm).2 (fun hTC h ↦ cα hTC.1 hTC.2.2.1 e hm h)))
      (fun hb ↦ hfrom (hoβ e hb).1 (hoβ e hb).2 (fun hTC h ↦ cβ hTC.1 hTC.2.2.2 e hb h))

/-- General $\mathsf{ALBA}$ success theorem parameterized by `allowBlack`: every
$(\Omega, \epsilon)$-inductive quasi-inequality (black-free when `allowBlack = false`) admits a
complete `AlbaExecution`. -/
theorem alba_success_of_isInductive [Infinite N] {q : QuasiInequality P N}
    (hq : q.IsInductive Ω ε) (hnb : allowBlack = false → q.HasNoBlack) :
    ∃ outQuasis : List (QuasiInequality P N), Nonempty (AlbaExecution allowBlack q outQuasis) := by
  rcases stage1_definite_inductive hq hnb with ⟨q', hred, hall, ha, hc, hnb'⟩
  rcases exists_albaBranchList (allowBlack := allowBlack) (fun _ ↦ True) (preprocessSplit q')
      (fun _ hp ↦ by
        rcases mem_preprocessSplit_iff.mp hp with ⟨c, hcm, rfl⟩
        let ⟨b, _⟩ := build_inductive_branch (allowBlack := allowBlack) hq.1 hall.1 ha (hc c hcm).1
          (hc c hcm).2 (fun b ↦ ⟨(hnb' b).1, ((hnb' b).2 c hcm).1, ((hnb' b).2 c hcm).2⟩)
        exact ⟨b, fun _ _ ↦ trivial⟩) with ⟨bs, _⟩
  exact ⟨bs.outputQuasis, ⟨⟨q', hred, hall, bs, rfl⟩⟩⟩

/-- Success Theorem (, Section 8): every black-free
$(\Omega, \epsilon)$-inductive quasi-inequality admits a complete pure $\mathsf{ALBA}$ execution
reducing it to pure quasi-inequalities. -/
theorem alba_success [Infinite N] {q : QuasiInequality P N} (hq : q.IsInductive Ω ε)
    (hnb : q.HasNoBlack) :
    ∃ outQuasis : List (QuasiInequality P N), Nonempty (PureAlbaExecution q outQuasis) :=
  alba_success_of_isInductive hq (fun _ ↦ hnb)

/-- First-order correspondence corollary of the Success Theorem ( +
): every black-free $(\Omega, \epsilon)$-inductive quasi-inequality has an
equivalent first-order correspondent `albaOutputFO outQuasis` over all birelational frames. -/
theorem alba_success_fo_correspondent [Infinite N] {q : QuasiInequality P N}
    (hq : q.IsInductive Ω ε) (hnb : q.HasNoBlack) :
    ∃ outQuasis : List (QuasiInequality P N),
      (∀ q_out ∈ outQuasis, q_out.IsPure) ∧
      ∀ {X : Type w} (R R' : SetRel X X),
        ArbitrarilyValidQuasi R R' q ↔
          ∀ J : NominalValuation X N,
            @Sentence.Realize (birelLanguage P N) X
              (toBirelStructure R R' (fun _ ↦ ∅) J) (albaOutputFO outQuasis) :=
  let ⟨outQuasis, ⟨exec⟩⟩ := alba_success hq hnb
  ⟨outQuasis, exec.isPure_of_mem_outQuasis, fun R R' ↦ alba_soundness_albaOutputFO R R' exec⟩

/-- Topologically Correct Executions Theorem (Section 9.2, lines 1738–1740): every restricted
inductive quasi-inequality admits a topologically correct pure $\mathsf{ALBA}$ execution. -/
theorem alba_topologicallyCorrect_execution [Infinite N] {q : QuasiInequality P N}
    (hq : q.IsRestrictedInductive Ω ε) :
    ∃ outQuasis : List (QuasiInequality P N),
      ∃ exec : PureAlbaExecution q outQuasis, exec.IsTopologicallyCorrect := by
  rcases stage1_definite_restricted_inductive hq with ⟨q', hred, hall, ha, hc⟩
  rcases exists_albaBranchList System.IsTopologicallyCorrect (preprocessSplit q') (fun _ hp ↦ by
      rcases mem_preprocessSplit_iff.mp hp with ⟨c, hcm, rfl⟩
      let ⟨hd₁, hd₂, hcb, hlo, hrc⟩ := hc c hcm
      let ⟨b, hbtc⟩ := build_inductive_branch (allowBlack := false) hq.1.1 hall.1
        (fun i hi ↦ (ha i hi).1) hd₁ hd₂ (fun _ ↦ ⟨fun i hi ↦ (ha i hi).2.2, hcb.1, hcb.2⟩)
      exact ⟨b, hbtc ⟨rfl, fun i hi ↦ (ha i hi).2.1, hlo, hrc⟩⟩) with ⟨bs, hbs⟩
  exact ⟨bs.outputQuasis, ⟨q', hred, hall, bs, rfl⟩, hbs⟩

/-- Part II second-half topological correctness theorem (Section 16, lines 2373–2401): a
nominal-free quasi-inequality whose antecedents are receiving/solvable, black-free, and
dotted-free, and whose consequents are Skeleton trees, admits a topologically correct
$\mathsf{ALBA}$ execution with `allowBlack = true`. -/
theorem alba_topologicallyCorrect_execution_skeleton_consequents [Infinite N]
    {q : QuasiInequality P N} (hΩ : IsDependenceOrder Ω) (hnn : q.HasNoNominals)
    (hants : ∀ i ∈ q.antecedents,
      (i.IsReceiving ε ∨ i.IsSolvable Ω ε) ∧ i.HasNoBlack ∧ i.HasNoDotted)
    (hcons : ∀ c ∈ q.consequents, IsSkeletonTree .pos c.lhs ∧ IsSkeletonTree .neg c.rhs) :
    ∃ outQuasis : List (QuasiInequality P N),
      ∃ exec : AlbaExecution true q outQuasis, exec.IsTopologicallyCorrect := by
  rcases stage1_skeleton_consequents hnn (fun i hi ↦ let ⟨hrs, hnb, hnd⟩ := hants i hi
      ⟨hrs, ⟨isSyntacticallySigned_of_noNom_noBlack_noDotted (hnn.1 i hi).1 hnb.1 hnd.1 _,
        isSyntacticallySigned_of_noNom_noBlack_noDotted (hnn.1 i hi).2 hnb.2 hnd.2 _⟩, hnb⟩)
      hcons with ⟨q', hred, hall, ha, hc⟩
  have hvu : ∀ {s : Polarity} {v : P}, ε v = s.flip → IsEpsUniform ε.dual s (.var (N := N) v) := by
    intro s v h q _ t ho; simp only [HybridFormula.occursInSigned_var] at ho
    rw [← ho.1, ← ho.2]; cases s <;> simp [h]
  have hfrom : ∀ {e : Inequality P N}, IsSLRApproxOutput e → BranchIn true Ω ε True e := by
    rintro e ⟨hrel, hp | ⟨k, v, rfl⟩ | ⟨k, v, rfl⟩⟩
    · exact ⟨hrel, .inl ⟨.inl hp, fun _ hnp ↦ absurd hp hnp⟩⟩
    · refine ⟨rfl, .inl ⟨?_, fun _ _ ↦ ⟨rfl, trivial⟩⟩⟩
      cases hεv : ε v with
      | pos => exact .inr (.inr ⟨rfl, .inl ⟨.nom k, v, rfl, hεv, isEpsUniformOn_of_isPure trivial,
          fun _ hq ↦ by simp at hq⟩⟩)
      | neg => exact .inr (.inl ⟨isEpsUniformOn_of_isPure trivial, hvu hεv⟩)
    · refine ⟨rfl, .inl ⟨?_, fun _ _ ↦ ⟨trivial, rfl⟩⟩⟩
      cases hεv : ε v with
      | neg => exact .inr (.inr ⟨rfl, .inr ⟨v, .neg (.nom k), rfl, hεv,
          isEpsUniformOn_of_isPure trivial, fun _ hq ↦ by simp at hq⟩⟩)
      | pos => exact .inr (.inl ⟨hvu hεv, isEpsUniformOn_of_isPure trivial⟩)
  rcases exists_albaBranchList (allowBlack := true) System.IsTopologicallyCorrect
      (preprocessSplit q') (fun p hp ↦ by
        rcases mem_preprocessSplit_iff.mp hp with ⟨c, hcm, rfl⟩; let ⟨hs₁, hs₂, _⟩ := hc c hcm
        let ⟨i₀, i₁, hne, hi₀, hi₁⟩ := exists_fresh_nom_pair q'.antecedents c.lhs c.rhs
        let ⟨oα, tα, hα₁, hoα⟩ := stage2_approx_slrSkeleton_pos (i₀ := i₀) (i₁ := i₁) (i := i₀)
          q'.antecedents [.leIneq c.rhs (.neg (.nom i₁))] hs₁
        let ⟨oβ, tβ, hβ₁, hoβ⟩ := stage2_approx_slrSkeleton_neg (i₀ := i₀) (i₁ := i₁) (i := i₁)
          (q'.antecedents ++ oα) [] hs₂
        let ⟨t_ap, ha_ap⟩ := traceInitApprox tα tβ hα₁ hβ₁
        let ⟨b, hbtc⟩ := finish_branch_from_system (ε := ε) (TC := True) hΩ hne hi₀ hi₁ t_ap ha_ap
          (fun e he ↦ (List.mem_append.mp he).elim (fun h12 ↦ (List.mem_append.mp h12).elim
            (fun han ↦ let ⟨hrs, htc, hnb⟩ := ha e han
              ⟨hall.1 e han, hrs.elim (fun hr ↦ .inl ⟨.inr (.inl hr), fun _ _ ↦ htc⟩)
                (fun hs ↦ .inr ⟨hs, (fun h ↦ by cases h), fun _ ↦ ⟨htc, hnb⟩⟩)⟩)
            (fun hαm ↦ hfrom (hoα e hαm))) (fun hb ↦ hfrom (hoβ e hb)))
        exact ⟨b, hbtc trivial⟩) with ⟨bs, hbs⟩
  exact ⟨bs.outputQuasis, ⟨q', hred, hall, bs, rfl⟩, hbs⟩

/-- Non-vacuity witness: the proximity-preserving quasi-inequality
$a \prec b \Rightarrow \Diamond a \prec \Diamond b$ admits a topologically correct pure
$\mathsf{ALBA}$ execution over `N = ℕ`. -/
theorem alba_topologicallyCorrect_proximityPreservingQuasi {a b : P} (hab : a ≠ b) :
    ∃ outQuasis : List (QuasiInequality P ℕ),
      ∃ exec : PureAlbaExecution (proximityPreservingQuasi (N := ℕ) a b) outQuasis,
        exec.IsTopologicallyCorrect :=
  alba_topologicallyCorrect_execution (isRestrictedInductive_proximityPreservingQuasi hab)

end MainTheorems

end Papers.arxiv_2206_05509.ModalSubord
