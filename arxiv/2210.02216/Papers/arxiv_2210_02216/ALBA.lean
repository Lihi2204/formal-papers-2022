module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhiguang Zhao, "Correspondence Theory for Modal Fairtlough-Mendler Semantics of Intuitionistic
Modal Logic", arXiv:2210.02216, https://arxiv.org/abs/2210.02216. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2210_02216.FrameTranslation
public import Papers.arxiv_2210_02216.Preprocessing

/-!
# The Algorithm $\mathsf{ALBA}$, Soundness, and Section 7 Examples

This module implements Stage 2 conclusion reduction and right-handed Ackermann elimination, the
combined three-stage correspondence algorithm $\mathsf{ALBA}$ from Section 7 of `arXiv:2210.02216`,
general frame-level soundness (`Papers.arxiv_2210_02216.alba_soundness`), and both the Section 7
example ($\Box p \to p$) and a negative failure check on the non-inductive formula
$(p \to p) \to q$.

## Main declarations

- Stage 2 conclusion reduction and right-handed Ackermann loop: `reduceConcl`,
  `Formula.hasPropBool`, `Formula.isPolarityBool`, `canAckermann`, `stepAckermann`,
  `eliminatePropsFuel`, and `eliminateProps`.
- Full three-stage $\mathsf{ALBA}$ algorithm: `reduceSystem`, `albaQuasis`, `albaFO`, and `alba`.
- General soundness: `albaQuasis_sound` and `alba_soundness`.
- Section 7 example and negative failure check: `alba_axiomT_eq`,
  `axiomT_validOn_iff_realize_albaFO`, `axiomT_validOn_of_refl`, and
  `alba_nonInductive_example_none`.

## Source correspondence

All references are to `Bi_Relational.tex`:
- Section 7 (, lines 543–595) & Section 8 (lines 619–637): `reduceConcl`,
  `stepAckermann`, `eliminateProps`, `albaQuasis`, `albaFO`, `alba`, and the Example
  (`alba_axiomT_eq`, `axiomT_validOn_iff_realize_albaFO`).
- Section 9 (, lines 644–670): Theorem
  (`alba_soundness`).

## Formalization Notes

None (see `README.md#formalization-notes` for Section 2.2 nucleus note).
-/

public section

namespace Papers.arxiv_2210_02216

universe u v w

/-! ### Stage 2: Conclusion reduction and Right-handed Ackermann loop -/

section Stage2Elimination

variable {P : Type u} {N : Type v}

/-- Stage 2 conclusion reduction, peeling off $\mathsf{PIA}_q \to \mathsf{Suc}'$ and
$\Box \mathsf{Suc}'$ using residuation, the approximation rule with fresh nominals starting at
`nextNom`, premise $\land$-splitting, `reducePremise`, and deleting trivial $\alpha \le \top$
premises and $\mathsf{S} \Rightarrow \alpha \le \top$ premise lists. -/
@[expose] def reduceConcl (nextNom : ℕ) (S : List (Inequality P ℕ))
    (lhs rhs : Formula P ℕ) : QuasiInequality P ℕ :=
  match rhs with
  | .imp α ψ =>
      let j := nextNom
      let prem1 : Inequality P ℕ := ⟨.nom j, lhs⟩
      let prem2s := deleteTopPremises (reducePremise ⟨.nom j, α⟩)
      reduceConcl (nextNom + 1) (prem1 :: prem2s ++ S) (.nom j) ψ
  | .box ψ =>
      let j := nextNom
      let prem1 : Inequality P ℕ := ⟨.nom j, .blackDia lhs⟩
      reduceConcl (nextNom + 1) (prem1 :: S) (.nom j) ψ
  | .top => QuasiInequality.mk [] ⟨lhs, .top⟩
  | _ => QuasiInequality.mk S ⟨lhs, rhs⟩

@[simp] lemma reduceConcl_imp (nextNom : ℕ) (S : List (Inequality P ℕ))
    (lhs α ψ : Formula P ℕ) :
    reduceConcl nextNom S lhs (.imp α ψ) =
      reduceConcl (nextNom + 1)
        (⟨.nom nextNom, lhs⟩ :: deleteTopPremises (reducePremise ⟨.nom nextNom, α⟩) ++ S)
        (.nom nextNom) ψ := rfl
@[simp] lemma reduceConcl_box (nextNom : ℕ) (S : List (Inequality P ℕ)) (lhs ψ : Formula P ℕ) :
    reduceConcl nextNom S lhs (.box ψ) =
      reduceConcl (nextNom + 1) (⟨.nom nextNom, .blackDia lhs⟩ :: S) (.nom nextNom) ψ := rfl
@[simp] lemma reduceConcl_prop (nextNom : ℕ) (S : List (Inequality P ℕ)) (lhs : Formula P ℕ)
    (p : P) : reduceConcl nextNom S lhs (.prop p) = QuasiInequality.mk S ⟨lhs, .prop p⟩ := rfl
@[simp] lemma reduceConcl_bot (nextNom : ℕ) (S : List (Inequality P ℕ)) (lhs : Formula P ℕ) :
    reduceConcl nextNom S lhs .bot = QuasiInequality.mk S ⟨lhs, .bot⟩ := rfl
@[simp] lemma reduceConcl_top (nextNom : ℕ) (S : List (Inequality P ℕ)) (lhs : Formula P ℕ) :
    reduceConcl nextNom S lhs .top = QuasiInequality.mk [] ⟨lhs, .top⟩ := rfl
@[simp] lemma reduceConcl_and (nextNom : ℕ) (S : List (Inequality P ℕ))
    (lhs ψ₁ ψ₂ : Formula P ℕ) :
    reduceConcl nextNom S lhs (.and ψ₁ ψ₂) = QuasiInequality.mk S ⟨lhs, .and ψ₁ ψ₂⟩ := rfl
@[simp] lemma reduceConcl_or (nextNom : ℕ) (S : List (Inequality P ℕ))
    (lhs ψ₁ ψ₂ : Formula P ℕ) :
    reduceConcl nextNom S lhs (.or ψ₁ ψ₂) = QuasiInequality.mk S ⟨lhs, .or ψ₁ ψ₂⟩ := rfl

/-- Strict upper bound on all nominal indices occurring in a quasi-inequality. -/
def QuasiNomsLt (n : ℕ) (q : QuasiInequality P ℕ) : Prop :=
  ∀ i : ℕ, q.HasNom i → i < n

/-- Soundness of `reduceConcl` whenever `nextNom` strictly exceeds all nominal indices occurring in
`QuasiInequality.mk S ⟨lhs, rhs⟩`. -/
theorem validOn_reduceConcl_iff {X : Type w} (F : FMModalFrame X) :
    ∀ (rhs : Formula P ℕ) (nextNom : ℕ) (S : List (Inequality P ℕ)) (lhs : Formula P ℕ),
      QuasiNomsLt nextNom (QuasiInequality.mk S ⟨lhs, rhs⟩) →
      ((QuasiInequality.mk S ⟨lhs, rhs⟩).ValidOn F ↔
        (reduceConcl nextNom S lhs rhs).ValidOn F)
  | .imp α ψ, nextNom, S, lhs, hlt => by
    have hfresh : ¬ (QuasiInequality.mk S ⟨.and lhs α, ψ⟩).HasNom nextNom := by
      intro h
      apply Nat.lt_irrefl nextNom
      apply hlt nextNom
      simpa only [QuasiInequality.hasNom_iff, Inequality.hasNom_iff, Formula.hasNom_and,
        Formula.hasNom_imp, or_assoc] using h
    have h1 : (QuasiInequality.mk S ⟨lhs, .imp α ψ⟩).ValidOn F ↔
        (QuasiInequality.mk S ⟨.and lhs α, ψ⟩).ValidOn F :=
      validOn_quasi_concl_imp_iff F S lhs α ψ
    have h2 : (QuasiInequality.mk S ⟨.and lhs α, ψ⟩).ValidOn F ↔
        (QuasiInequality.mk (⟨.nom nextNom, .and lhs α⟩ :: S) ⟨.nom nextNom, ψ⟩).ValidOn F :=
      validOn_quasi_approx_iff F hfresh
    have h3 : (QuasiInequality.mk (⟨.nom nextNom, .and lhs α⟩ :: S) ⟨.nom nextNom, ψ⟩).ValidOn F ↔
        (QuasiInequality.mk (⟨.nom nextNom, lhs⟩ :: ⟨.nom nextNom, α⟩ :: S)
          ⟨.nom nextNom, ψ⟩).ValidOn F :=
      validOn_quasi_prem_and_iff F S (.nom nextNom) lhs α ⟨.nom nextNom, ψ⟩
    have h4 : (QuasiInequality.mk (⟨.nom nextNom, lhs⟩ :: ⟨.nom nextNom, α⟩ :: S)
          ⟨.nom nextNom, ψ⟩).ValidOn F ↔
        (QuasiInequality.mk (⟨.nom nextNom, lhs⟩ ::
          deleteTopPremises (reducePremise ⟨.nom nextNom, α⟩) ++ S)
          ⟨.nom nextNom, ψ⟩).ValidOn F := by
      refine validOn_quasi_premises_congr F fun V ↦ ?_
      simp only [List.cons_append, List.mem_cons, List.mem_append, forall_eq_or_imp]
      constructor
      · intro ⟨hlhs, hα, hS⟩
        refine ⟨hlhs, ?_⟩
        intro ineq hineq
        rcases hineq with hdel | hS'
        · have hred := (globallyTrue_reducePremise_iff ⟨F, V⟩ ⟨.nom nextNom, α⟩).mp hα
          exact hred ineq (mem_deleteTopPremises_imp hdel)
        · exact hS ineq hS'
      · intro ⟨hlhs, hrest⟩
        refine ⟨hlhs, ?_, fun ineq hi ↦ hrest ineq (Or.inr hi)⟩
        rw [globallyTrue_reducePremise_iff, ← globallyTrue_deleteTopPremises_iff ⟨F, V⟩]
        intro d hd
        exact hrest d (Or.inl hd)
    have hlt' : QuasiNomsLt (nextNom + 1)
        (QuasiInequality.mk (⟨.nom nextNom, lhs⟩ ::
          deleteTopPremises (reducePremise ⟨.nom nextNom, α⟩) ++ S) ⟨.nom nextNom, ψ⟩) := by
      intro i hi
      simp only [QuasiInequality.hasNom_iff, Inequality.hasNom_iff, List.cons_append,
        List.mem_cons, List.mem_append] at hi
      rcases hi with ⟨ineq, rfl | hdel | hS, hni⟩ | (h | h)
      · rcases hni with h | h
        · simp only [Formula.hasNom_nom] at h; subst h; omega
        · exact Nat.lt_succ_of_lt (hlt i (by
            simp only [QuasiInequality.hasNom_iff, Inequality.hasNom_iff]; exact Or.inr (Or.inl h)))
      · have horig := hasNom_reducePremise (mem_deleteTopPremises_imp hdel)
          (Inequality.hasNom_iff.mpr hni)
        rw [Inequality.hasNom_iff] at horig
        rcases horig with h | h
        · simp only [Formula.hasNom_nom] at h; subst h; omega
        · exact Nat.lt_succ_of_lt (hlt i (by
            simp only [QuasiInequality.hasNom_iff, Inequality.hasNom_iff, Formula.hasNom_imp]
            exact Or.inr (Or.inr (Or.inl h))))
      · exact Nat.lt_succ_of_lt (hlt i (by
          simp only [QuasiInequality.hasNom_iff, Inequality.hasNom_iff]
          exact Or.inl ⟨ineq, hS, hni⟩))
      · simp only [Formula.hasNom_nom] at h; subst h; omega
      · exact Nat.lt_succ_of_lt (hlt i (by
          simp only [QuasiInequality.hasNom_iff, Inequality.hasNom_iff, Formula.hasNom_imp]
          exact Or.inr (Or.inr (Or.inr h))))
    have ih := validOn_reduceConcl_iff F ψ (nextNom + 1)
      (⟨.nom nextNom, lhs⟩ :: deleteTopPremises (reducePremise ⟨.nom nextNom, α⟩) ++ S)
      (.nom nextNom) hlt'
    exact h1.trans (h2.trans (h3.trans (h4.trans ih)))
  | .box ψ, nextNom, S, lhs, hlt => by
    have hfresh : ¬ (QuasiInequality.mk S ⟨.blackDia lhs, ψ⟩).HasNom nextNom := by
      intro h
      apply Nat.lt_irrefl nextNom
      apply hlt nextNom
      simpa only [QuasiInequality.hasNom_iff, Inequality.hasNom_iff, Formula.hasNom_blackDia,
        Formula.hasNom_box] using h
    have h1 : (QuasiInequality.mk S ⟨lhs, .box ψ⟩).ValidOn F ↔
        (QuasiInequality.mk S ⟨.blackDia lhs, ψ⟩).ValidOn F :=
      validOn_quasi_concl_box_iff F S lhs ψ
    have h2 : (QuasiInequality.mk S ⟨.blackDia lhs, ψ⟩).ValidOn F ↔
        (QuasiInequality.mk (⟨.nom nextNom, .blackDia lhs⟩ :: S) ⟨.nom nextNom, ψ⟩).ValidOn F :=
      validOn_quasi_approx_iff F hfresh
    have hlt' : QuasiNomsLt (nextNom + 1)
        (QuasiInequality.mk (⟨.nom nextNom, .blackDia lhs⟩ :: S) ⟨.nom nextNom, ψ⟩) := by
      intro i hi
      simp only [QuasiInequality.hasNom_iff, Inequality.hasNom_iff, List.mem_cons] at hi
      rcases hi with ⟨ineq, rfl | hS, hni⟩ | (h | h)
      · rcases hni with h | h
        · simp only [Formula.hasNom_nom] at h; subst h; omega
        · simp only [Formula.hasNom_blackDia] at h
          exact Nat.lt_succ_of_lt (hlt i (by
            simp only [QuasiInequality.hasNom_iff, Inequality.hasNom_iff]; exact Or.inr (Or.inl h)))
      · exact Nat.lt_succ_of_lt (hlt i (by
          simp only [QuasiInequality.hasNom_iff, Inequality.hasNom_iff]
          exact Or.inl ⟨ineq, hS, hni⟩))
      · simp only [Formula.hasNom_nom] at h; subst h; omega
      · exact Nat.lt_succ_of_lt (hlt i (by
          simp only [QuasiInequality.hasNom_iff, Inequality.hasNom_iff, Formula.hasNom_box]
          exact Or.inr (Or.inr h)))
    have ih := validOn_reduceConcl_iff F ψ (nextNom + 1)
      (⟨.nom nextNom, .blackDia lhs⟩ :: S) (.nom nextNom) hlt'
    exact h1.trans (h2.trans ih)
  | .prop _, _, _, _, _ => Iff.rfl
  | .bot, _, _, _, _ => Iff.rfl
  | .top, _, S, lhs, _ => validOn_quasi_delete_concl_top_iff F S lhs
  | .nom _, _, _, _, _ => Iff.rfl
  | .and _ _, _, _, _, _ => Iff.rfl
  | .or _ _, _, _, _, _ => Iff.rfl
  | .blackDia _, _, _, _, _ => Iff.rfl

/-- Decidable check for propositional variable occurrence `φ.HasProp p`. -/
@[expose] def Formula.hasPropBool [DecidableEq P] (p : P) : Formula P N → Bool
  | .prop q => decide (q = p)
  | .bot | .top | .nom _ => false
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.hasPropBool p || ψ.hasPropBool p
  | .box φ | .blackDia φ => φ.hasPropBool p

lemma Formula.hasPropBool_eq_true_iff [DecidableEq P] (p : P) (φ : Formula P N) :
    φ.hasPropBool p = true ↔ φ.HasProp p := by
  induction φ with
  | prop q => simp [Formula.hasPropBool]
  | bot | top | nom _ => simp [Formula.hasPropBool]
  | and _ _ ih₁ ih₂ => simp [Formula.hasPropBool, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [Formula.hasPropBool, ih₁, ih₂]
  | imp _ _ ih₁ ih₂ => simp [Formula.hasPropBool, ih₁, ih₂]
  | box _ ih => simp [Formula.hasPropBool, ih]
  | blackDia _ ih => simp [Formula.hasPropBool, ih]

/-- Decidable check for syntactic polarity `φ.IsPolarityIn b p`. -/
@[expose] def Formula.isPolarityBool [DecidableEq P] (b : Bool) (p : P) : Formula P N → Bool
  | .prop q => if b then true else decide (q ≠ p)
  | .bot | .top | .nom _ => true
  | .and φ ψ | .or φ ψ => φ.isPolarityBool b p && ψ.isPolarityBool b p
  | .imp φ ψ => φ.isPolarityBool (!b) p && ψ.isPolarityBool b p
  | .box φ | .blackDia φ => φ.isPolarityBool b p

lemma Formula.isPolarityBool_true_eq_true_iff [DecidableEq P] (p : P) (φ : Formula P N) :
    (φ.isPolarityBool true p = true ↔ φ.IsPosIn p) ∧
      (φ.isPolarityBool false p = true ↔ φ.IsNegIn p) := by
  induction φ <;> simp [Formula.isPolarityBool, *]

lemma Formula.isPolarityBool_true_iff [DecidableEq P] (p : P) (φ : Formula P N) :
    φ.isPolarityBool true p = true ↔ φ.IsPosIn p :=
  (Formula.isPolarityBool_true_eq_true_iff p φ).1

lemma Formula.isPolarityBool_false_iff [DecidableEq P] (p : P) (φ : Formula P N) :
    φ.isPolarityBool false p = true ↔ φ.IsNegIn p :=
  (Formula.isPolarityBool_true_eq_true_iff p φ).2

/-- Test whether an inequality has the exact shape `θᵢ ≤ p` for variable `p`. -/
@[expose] def isPropRhs [DecidableEq P] (p : P) (ineq : Inequality P N) : Bool :=
  match ineq.rhs with
  | .prop q => decide (q = p)
  | _ => false

lemma isPropRhs_eq_true_iff [DecidableEq P] (p : P) (ineq : Inequality P N) :
    isPropRhs p ineq = true ↔ ineq.rhs = .prop p := by
  cases h : ineq.rhs with
  | prop q => simp [isPropRhs, h]
  | bot | top | nom _ | and _ _ | or _ _ | imp _ _ | box _ | blackDia _ =>
    simp [isPropRhs, h]

/-- Minimal-valuation lower bounds `θᵢ` collected from premises `θᵢ ≤ p`. -/
@[expose] def ackermannThetas [DecidableEq P] (p : P) (S : List (Inequality P N)) :
    List (Formula P N) :=
  (S.filter (isPropRhs p)).map Inequality.lhs

/-- All premises in `S` whose right-hand side is not `.prop p`. -/
@[expose] def ackermannOtherPrems [DecidableEq P] (p : P) (S : List (Inequality P N)) :
    List (Inequality P N) :=
  S.filter (fun ineq ↦ !isPropRhs p ineq)

@[simp, grind =]
lemma mem_ackermannThetas_iff [DecidableEq P] {p : P} {S : List (Inequality P N)}
    {θᵢ : Formula P N} :
    θᵢ ∈ ackermannThetas p S ↔ ∃ ineq ∈ S, ineq.rhs = .prop p ∧ ineq.lhs = θᵢ := by
  simp only [ackermannThetas, List.mem_map, List.mem_filter, isPropRhs_eq_true_iff, and_assoc]

@[simp, grind =]
lemma mem_ackermannOtherPrems_iff [DecidableEq P] {p : P} {S : List (Inequality P N)}
    {ineq : Inequality P N} :
    ineq ∈ ackermannOtherPrems p S ↔ ineq ∈ S ∧ ineq.rhs ≠ .prop p := by
  simp only [ackermannOtherPrems, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, isPropRhs_eq_true_iff]

/-- Decidable eligibility test for eliminating `p` from `q` via the right-handed Ackermann rule.
-/
@[expose] def canAckermann [DecidableEq P] (p : P) (q : QuasiInequality P N) : Bool :=
  (ackermannThetas p q.premises).all (fun θᵢ ↦ !θᵢ.hasPropBool p) &&
    (ackermannOtherPrems p q.premises).all
      (fun ineq ↦ ineq.lhs.isPolarityBool true p && ineq.rhs.isPolarityBool false p) &&
    (q.concl.lhs.isPolarityBool false p && q.concl.rhs.isPolarityBool true p)

/-- Characterization of `canAckermann p q = true` in terms of `HasProp`, `IsPosIn`, and `IsNegIn`.
-/
theorem canAckermann_eq_true_iff [DecidableEq P] {p : P} {q : QuasiInequality P N} :
    canAckermann p q = true ↔
      (∀ θᵢ ∈ ackermannThetas p q.premises, ¬ θᵢ.HasProp p) ∧
      (∀ ineq ∈ ackermannOtherPrems p q.premises, ineq.lhs.IsPosIn p ∧ ineq.rhs.IsNegIn p) ∧
      (q.concl.lhs.IsNegIn p ∧ q.concl.rhs.IsPosIn p) := by
  simp only [canAckermann, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro θᵢ hθᵢ hp
      have := h.1.1 θᵢ hθᵢ
      rw [← Formula.hasPropBool_eq_true_iff] at hp
      simp [hp] at this
    · intro ineq hineq
      have := h.1.2 ineq hineq
      exact ⟨(Formula.isPolarityBool_true_iff p _).mp this.1,
        (Formula.isPolarityBool_false_iff p _).mp this.2⟩
    · exact ⟨(Formula.isPolarityBool_false_iff p _).mp h.2.1,
        (Formula.isPolarityBool_true_iff p _).mp h.2.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro θᵢ hθᵢ
      exact Bool.eq_false_iff.mpr fun hp ↦ h1 θᵢ hθᵢ ((Formula.hasPropBool_eq_true_iff p _).mp hp)
    · intro ineq hineq
      exact ⟨(Formula.isPolarityBool_true_iff p _).mpr (h2 ineq hineq).1,
        (Formula.isPolarityBool_false_iff p _).mpr (h2 ineq hineq).2⟩
    · exact (Formula.isPolarityBool_false_iff p _).mpr h3
    · exact (Formula.isPolarityBool_true_iff p _).mpr h4

/-- Apply one step of the right-handed Ackermann rule eliminating variable `p` from `q`. -/
@[expose] def stepAckermann [DecidableEq P] (p : P) (q : QuasiInequality P N) :
    QuasiInequality P N :=
  let θ := Formula.bigOr (ackermannThetas p q.premises)
  let others := ackermannOtherPrems p q.premises
  QuasiInequality.mk (others.map (Inequality.subst p θ))
    ⟨q.concl.lhs.subst p θ, q.concl.rhs.subst p θ⟩

@[simp, grind =] lemma stepAckermann_premises [DecidableEq P] (p : P)
    (q : QuasiInequality P N) :
    (stepAckermann p q).premises =
      (ackermannOtherPrems p q.premises).map
        (Inequality.subst p (Formula.bigOr (ackermannThetas p q.premises))) := rfl
@[simp, grind =] lemma stepAckermann_concl_lhs [DecidableEq P] (p : P)
    (q : QuasiInequality P N) :
    (stepAckermann p q).concl.lhs =
      q.concl.lhs.subst p (Formula.bigOr (ackermannThetas p q.premises)) := rfl
@[simp, grind =] lemma stepAckermann_concl_rhs [DecidableEq P] (p : P)
    (q : QuasiInequality P N) :
    (stepAckermann p q).concl.rhs =
      q.concl.rhs.subst p (Formula.bigOr (ackermannThetas p q.premises)) := rfl

/-- Soundness of a single `stepAckermann` application whenever `canAckermann p q = true`. -/
theorem validOn_stepAckermann_iff [DecidableEq P] {X : Type w} (F : FMModalFrame X)
    {p : P} {q : QuasiInequality P N} (h : canAckermann p q = true) :
    q.ValidOn F ↔ (stepAckermann p q).ValidOn F := by
  obtain ⟨hthetas, hothers, hconcl⟩ := canAckermann_eq_true_iff.mp h
  have hperm : q.ValidOn F ↔
      (QuasiInequality.mk ((ackermannThetas p q.premises).map (fun θᵢ ↦ ⟨θᵢ, .prop p⟩) ++
        ackermannOtherPrems p q.premises) q.concl).ValidOn F := by
    refine validOn_quasi_premises_congr F fun V ↦ ?_
    simp only [List.mem_append, List.mem_map, mem_ackermannThetas_iff,
      mem_ackermannOtherPrems_iff]
    constructor
    · intro hV ineq hineq
      rcases hineq with ⟨θᵢ, ⟨a, ⟨ha, hpa, rfl⟩⟩, rfl⟩ | ⟨hineq, _⟩
      · have haeq : Inequality.mk a.lhs (.prop p) = a := by ext <;> simp [hpa]
        rw [haeq]
        exact hV a ha
      · exact hV ineq hineq
    · intro hV ineq hineq
      by_cases hp : ineq.rhs = .prop p
      · have hineqEq : ineq = ⟨ineq.lhs, .prop p⟩ := by ext <;> simp [hp]
        rw [hineqEq]
        exact hV ⟨ineq.lhs, .prop p⟩ (Or.inl ⟨ineq.lhs, ⟨ineq, hineq, hp, rfl⟩, rfl⟩)
      · exact hV ineq (Or.inr ⟨hineq, hp⟩)
  rw [hperm]
  simpa [stepAckermann] using validOn_rightAckermann_iff F p (ackermannThetas p q.premises)
    (ackermannOtherPrems p q.premises) q.concl.lhs q.concl.rhs hthetas hothers hconcl.1 hconcl.2

/-- Fuel-indexed Stage 2 Ackermann elimination loop: repeatedly searches for an eligible variable
`p` and applies `stepAckermann`, returning `some q'` when all propositional variables are eliminated
or `none` ("failure") if stuck. -/
@[expose] def eliminatePropsFuel [DecidableEq P] :
    ℕ → QuasiInequality P N → Option (QuasiInequality P N)
  | 0, q => if q.propVars.isEmpty then some q else none
  | fuel + 1, q =>
      match q.propVars.find? (fun p ↦ canAckermann p q) with
      | some p => eliminatePropsFuel fuel (stepAckermann p q)
      | none => if q.propVars.isEmpty then some q else none

@[simp] lemma eliminatePropsFuel_zero [DecidableEq P] (q : QuasiInequality P N) :
    eliminatePropsFuel 0 q = if q.propVars.isEmpty then some q else none := rfl

@[simp] lemma eliminatePropsFuel_succ [DecidableEq P] (fuel : ℕ) (q : QuasiInequality P N) :
    eliminatePropsFuel (fuel + 1) q =
      match q.propVars.find? (fun p ↦ canAckermann p q) with
      | some p => eliminatePropsFuel fuel (stepAckermann p q)
      | none => if q.propVars.isEmpty then some q else none := rfl

/-- Stage 2 Ackermann elimination initialized with fuel `q.propVars.dedup.length`. -/
@[expose] def eliminateProps [DecidableEq P] (q : QuasiInequality P N) :
    Option (QuasiInequality P N) :=
  eliminatePropsFuel q.propVars.dedup.length q

lemma eliminateProps_def [DecidableEq P] (q : QuasiInequality P N) :
    eliminateProps q = eliminatePropsFuel q.propVars.dedup.length q := rfl

/-- Soundness of `eliminatePropsFuel`: if `eliminatePropsFuel fuel q = some q'`, then `q'` is pure
and has the exact same frame validity as `q` on every modal FM frame `F`. -/
theorem eliminatePropsFuel_sound [DecidableEq P] {X : Type w} (F : FMModalFrame X) :
    ∀ (fuel : ℕ) (q q' : QuasiInequality P N),
      eliminatePropsFuel fuel q = some q' → q'.IsPure ∧ (q.ValidOn F ↔ q'.ValidOn F)
  | 0, q, q', h => by
    simp only [eliminatePropsFuel] at h
    split_ifs at h with hemp
    injection h with hqq'
    subst hqq'
    have hnil : q.propVars = [] := List.isEmpty_iff.mp hemp
    exact ⟨QuasiInequality.isPure_iff_propVars_eq_nil.mpr hnil, Iff.rfl⟩
  | fuel + 1, q, q', h => by
    simp only [eliminatePropsFuel] at h
    cases hfind : q.propVars.find? (fun p ↦ canAckermann p q) with
    | some p =>
      rw [hfind] at h
      have hcan : canAckermann p q = true := List.find?_some (p := fun p ↦ canAckermann p q) hfind
      have ih := eliminatePropsFuel_sound F fuel (stepAckermann p q) q' h
      exact ⟨ih.1, (validOn_stepAckermann_iff F hcan).trans ih.2⟩
    | none =>
      rw [hfind] at h
      split_ifs at h with hemp
      injection h with hqq'
      subst hqq'
      have hnil : q.propVars = [] := List.isEmpty_iff.mp hemp
      exact ⟨QuasiInequality.isPure_iff_propVars_eq_nil.mpr hnil, Iff.rfl⟩

/-- Soundness of `eliminateProps`: if `eliminateProps q = some q'`, then `q'` is pure and has the
exact same frame validity as `q` on every modal FM frame `F`. -/
theorem eliminateProps_sound [DecidableEq P] {X : Type w} (F : FMModalFrame X)
    (q q' : QuasiInequality P N) (h : eliminateProps q = some q') :
    q'.IsPure ∧ (q.ValidOn F ↔ q'.ValidOn F) :=
  eliminatePropsFuel_sound F q.propVars.dedup.length q q' h

end Stage2Elimination

/-! ### Full three-stage $\mathsf{ALBA}$ algorithm -/

section FullALBA

variable {P : Type u}

/-- Stage 1 + Stage 2 reduction of a single split inequality `a ≤ b` into a reduced quasi-inequality
before Ackermann elimination. -/
@[expose] def reduceSystem (a b : BasicFormula P) : QuasiInequality P ℕ :=
  let S0 := deleteTopPremises (reducePremise ⟨.nom 0, a.toFormula⟩)
  reduceConcl 1 S0 (.nom 0) b.toFormula

lemma reduceSystem_def (a b : BasicFormula P) :
    reduceSystem a b =
      reduceConcl 1 (deleteTopPremises (reducePremise ⟨.nom 0, a.toFormula⟩))
        (.nom 0) b.toFormula := rfl

/-- Soundness of `reduceSystem`: `QuasiInequality.mk [⟨.nom 0, a.toFormula⟩] ⟨.nom 0, b.toFormula⟩`
is frame-equivalent to `reduceSystem a b`. -/
theorem validOn_reduceSystem_iff {X : Type w} (F : FMModalFrame X) (a b : BasicFormula P) :
    (QuasiInequality.mk [⟨.nom 0, a.toFormula⟩] ⟨.nom 0, b.toFormula⟩).ValidOn F ↔
      (reduceSystem a b).ValidOn F := by
  let S0 := deleteTopPremises (reducePremise ⟨.nom 0, a.toFormula⟩)
  have hs0 : (QuasiInequality.mk [⟨.nom 0, a.toFormula⟩] ⟨.nom 0, b.toFormula⟩).ValidOn F ↔
      (QuasiInequality.mk S0 ⟨.nom 0, b.toFormula⟩).ValidOn F := by
    refine validOn_quasi_premises_congr F fun V ↦ ?_
    rw [globallyTrue_deleteTopPremises_iff]
    simp only [List.mem_singleton, forall_eq]
    exact globallyTrue_reducePremise_iff ⟨F, V⟩ ⟨.nom 0, a.toFormula⟩
  have hlt : QuasiNomsLt 1 (QuasiInequality.mk S0 ⟨.nom 0, b.toFormula⟩) := by
    intro i hi
    simp only [QuasiInequality.hasNom_iff, Inequality.hasNom_iff] at hi
    rcases hi with ⟨ineq, hineq, hni⟩ | (h | h)
    · have hred := hasNom_reducePremise (mem_deleteTopPremises_imp hineq)
        (Inequality.hasNom_iff.mpr hni)
      rw [Inequality.hasNom_iff] at hred
      rcases hred with h | h
      · simp only [Formula.hasNom_nom] at h; subst h; omega
      · exact False.elim (Formula.not_hasNom_toFormula i a h)
    · simp only [Formula.hasNom_nom] at h; subst h; omega
    · exact False.elim (Formula.not_hasNom_toFormula i b h)
  exact hs0.trans (validOn_reduceConcl_iff F b.toFormula 1 S0 (.nom 0) hlt)

/-- Execute Stages 1–2 of $\mathsf{ALBA}$ on a basic modal formula $\theta \in \mathcal{L}$ to
produce a list of pure quasi-inequalities, or `none` if $\theta$ is not an implication or
Ackermann elimination gets stuck. -/
@[expose] def albaQuasis [DecidableEq P] : BasicFormula P → Option (List (QuasiInequality P ℕ))
  | .imp φ ψ =>
      let pairs := (φ.distribAnt).splitOrList.flatMap fun a ↦
        (ψ.distribSuc).splitAndList.map fun b ↦ (a, b)
      pairs.mapM fun p ↦ eliminateProps (reduceSystem p.1 p.2)
  | _ => none

@[simp] lemma albaQuasis_imp [DecidableEq P] (φ ψ : BasicFormula P) :
    albaQuasis (.imp φ ψ) =
      ((φ.distribAnt).splitOrList.flatMap fun a ↦
        (ψ.distribSuc).splitAndList.map fun b ↦ (a, b)).mapM
          (fun p ↦ eliminateProps (reduceSystem p.1 p.2)) := rfl

/-- Stage 3 first-order frame correspondent sentence $\mathsf{FO}(\theta)$ computed by
$\mathsf{ALBA}$ for a basic modal formula $\theta$. -/
@[expose] def albaFO [DecidableEq P] (θ : BasicFormula P) : Option fmFrameLang.Sentence :=
  (albaQuasis θ).map pureQuasiListToFrameSentence

/-- Definitional expansion of `albaFO`. -/
lemma albaFO_def [DecidableEq P] (θ : BasicFormula P) :
    albaFO θ = (albaQuasis θ).map pureQuasiListToFrameSentence := rfl

/-- Full output of $\mathsf{ALBA}$ (Stage 3): the reduced pure quasi-inequalities together with
their universally closed first-order frame sentence. -/
@[expose] def alba [DecidableEq P] (θ : BasicFormula P) :
    Option (List (QuasiInequality P ℕ) × fmFrameLang.Sentence) :=
  (albaQuasis θ).map fun qs ↦ (qs, pureQuasiListToFrameSentence qs)

/-- Definitional expansion of `alba`. -/
lemma alba_def [DecidableEq P] (θ : BasicFormula P) :
    alba θ = (albaQuasis θ).map fun qs ↦ (qs, pureQuasiListToFrameSentence qs) := rfl

/-- Auxiliary one-point modal FM frame on `Unit` with empty relation `R`, used to discharge pureness
independently of frame type parameters. -/
def unitEmptyFrame : FMModalFrame Unit where
  po1 := inferInstance
  po2 := inferInstance
  le1_of_le2 := fun _ _ _ ↦ trivial
  rel := ∅
  box_mem_ro12 := fun Y _ ↦ by
    have hbox : (∅ : SetRel Unit Unit).core Y = Set.univ := by
      ext _
      simp [SetRel.mem_core]
    rw [hbox]
    exact FMFrame.RO12.isRO12_univ _

private lemma mapM_option_eq_some {α β : Type*} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys →
      (∀ y ∈ ys, ∃ x ∈ xs, f x = some y) ∧ (∀ x ∈ xs, ∃ y ∈ ys, f x = some y)
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    simp
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some zs =>
        have h' : some (y :: zs) = some ys := by simpa [hx, hxs] using h
        injection h' with hys
        subst hys
        have ih := mapM_option_eq_some f xs zs hxs
        refine ⟨?_, ?_⟩
        · intro w hw
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact ⟨x, List.mem_cons_self, hx⟩
          · obtain ⟨x', hx', hfx'⟩ := ih.1 w hw
            exact ⟨x', List.mem_cons_of_mem _ hx', hfx'⟩
        · intro w hw
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact ⟨y, List.mem_cons_self, hx⟩
          · obtain ⟨y', hy', hfy'⟩ := ih.2 w hw
            exact ⟨y', List.mem_cons_of_mem _ hy', hfy'⟩

/-- General soundness of `albaQuasis`: whenever `albaQuasis θ = some qs`, every `q ∈ qs` is pure
and `θ.ValidOn F ↔ ∀ q ∈ qs, q.ValidOn F` on every modal FM frame `F`. -/
theorem albaQuasis_sound [DecidableEq P] {X : Type w} (F : FMModalFrame X)
    {θ : BasicFormula P} {qs : List (QuasiInequality P ℕ)} (h : albaQuasis θ = some qs) :
    (∀ q ∈ qs, q.IsPure) ∧ (θ.ValidOn F ↔ ∀ q ∈ qs, q.ValidOn F) := by
  cases θ with
  | imp φ ψ =>
    simp only [albaQuasis] at h
    set pairs := (φ.distribAnt).splitOrList.flatMap fun a ↦
      (ψ.distribSuc).splitAndList.map fun b ↦ (a, b)
    have hm := mapM_option_eq_some (fun p : BasicFormula P × BasicFormula P ↦
      eliminateProps (reduceSystem p.1 p.2)) pairs qs h
    have hpure : ∀ q ∈ qs, q.IsPure := by
      intro q hq
      obtain ⟨p, _, hp⟩ := hm.1 q hq
      exact (eliminateProps_sound F (reduceSystem p.1 p.2) q hp).1
    refine ⟨hpure, ?_⟩
    have hst1 : (BasicFormula.imp φ ψ).ValidOn F ↔
        ∀ p ∈ pairs, (QuasiInequality.mk [⟨.nom 0, p.1.toFormula⟩]
          ⟨.nom 0, p.2.toFormula⟩).ValidOn F := by
      rw [validOn_iff_albaStage1 F (qs := pairs.map fun p ↦
        QuasiInequality.mk [⟨.nom 0, p.1.toFormula⟩] ⟨.nom 0, p.2.toFormula⟩)]
      · simp only [List.mem_map, forall_exists_index, and_imp]
        exact ⟨fun hv p hp ↦ hv _ p hp rfl, fun hv _ p hp heq ↦ heq ▸ hv p hp⟩
      · simp [albaStage1_imp, pairs, List.map_flatMap, List.map_map, Function.comp_def]
    rw [hst1]
    constructor
    · intro hv q hq
      obtain ⟨p, hp, hpe⟩ := hm.1 q hq
      have hsys := (validOn_reduceSystem_iff F p.1 p.2).mp (hv p hp)
      exact (eliminateProps_sound F (reduceSystem p.1 p.2) q hpe).2.mp hsys
    · intro hv p hp
      obtain ⟨q, hq, hpe⟩ := hm.2 p hp
      have hred := (eliminateProps_sound F (reduceSystem p.1 p.2) q hpe).2.mpr (hv q hq)
      exact (validOn_reduceSystem_iff F p.1 p.2).mpr hred
  | prop _ | bot | top | and _ _ | or _ _ | box _ => simp [albaQuasis] at h

/-- General soundness of $\mathsf{ALBA}$: whenever `alba` succeeds on a basic modal formula $\theta$
and outputs `(qs, fo)`, `qs` consists of pure quasi-inequalities,
`fo = pureQuasiListToFrameSentence qs`, and for every modal FM frame $\mathbb{F}$,
$\mathbb{F} \Vdash \theta \iff \mathbb{F} \models \mathsf{FO}(\theta)$. -/
theorem alba_soundness [DecidableEq P] {θ : BasicFormula P} {qs : List (QuasiInequality P ℕ)}
    {fo : fmFrameLang.Sentence} (h : alba θ = some (qs, fo)) :
    (∀ q ∈ qs, q.IsPure) ∧ fo = pureQuasiListToFrameSentence qs ∧
      ∀ {X : Type w} (F : FMModalFrame X), θ.ValidOn F ↔
        @FirstOrder.Language.Sentence.Realize fmFrameLang X F.toFirstOrderStructure fo := by
  simp only [alba, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨qs', hq, rfl, rfl⟩ := h
  have hpure : ∀ q ∈ qs', q.IsPure := (albaQuasis_sound unitEmptyFrame hq).1
  refine ⟨hpure, rfl, fun F ↦ ?_⟩
  exact (albaQuasis_sound F hq).2.trans (validOn_all_pureQuasi_iff_realize_frameSentence F hpure)

end FullALBA

/-! ### Axiom $\mathsf{T}$ ($\Box p \to p$) and non-inductive failure check -/

section Examples

/-- Running $\mathsf{ALBA}$ on the modal axiom $\mathsf{T}$ ($\Box p \to p$, with propositional
variable `0 : ℕ`) produces the single pure quasi-inequality
$\emptyset \Rightarrow \nomi_0 \le \Diamondblack \nomi_0$ and its refined regular open
first-order correspondent sentence. -/
theorem alba_axiomT_eq :
    alba (BasicFormula.imp (.box (.prop (0 : ℕ))) (.prop 0)) =
      some ([QuasiInequality.mk [] ⟨.nom 0, .blackDia (.nom 0)⟩],
        pureQuasiListToFrameSentence
          [QuasiInequality.mk (P := ℕ) [] ⟨.nom 0, .blackDia (.nom 0)⟩]) := by
  rfl

/-- Soundness instantiated on Axiom $\mathsf{T}$: on every modal FM frame $\mathbb{F}$,
$\mathbb{F} \Vdash \Box p \to p$ iff $\mathbb{F}$ satisfies both
$\forall i,\, c(\{i\}) \le \Diamondblack_{\mathsf{RO}_{12}} c(\{i\})$ and the computed
first-order sentence `albaFO (.imp (.box (.prop 0)) (.prop 0))`. -/
theorem axiomT_validOn_iff_realize_albaFO {X : Type w} (F : FMModalFrame X) :
    (BasicFormula.imp (.box (.prop (0 : ℕ))) (.prop 0)).ValidOn F ↔
      (∀ i : X, F.ro12Closure {i} ≤ F.blackDiamondRO12 (F.ro12Closure {i})) ∧
      @FirstOrder.Language.Sentence.Realize fmFrameLang X F.toFirstOrderStructure
        (pureQuasiListToFrameSentence
          [QuasiInequality.mk (P := ℕ) [] ⟨.nom 0, .blackDia (.nom 0)⟩]) := by
  have hsnd := (alba_soundness alba_axiomT_eq).2.2 F
  have hnom : (∀ q ∈ [QuasiInequality.mk (P := ℕ) [] ⟨.nom 0, .blackDia (.nom 0)⟩],
        q.ValidOn F) ↔
      ∀ i : X, F.ro12Closure {i} ≤ F.blackDiamondRO12 (F.ro12Closure {i}) := by
    simp only [List.mem_singleton, forall_eq, QuasiInequality.validOn_iff,
      QuasiInequality.globallyTrue_iff, List.not_mem_nil, false_implies, forall_const,
      Inequality.globallyTrue_iff_evalRO12_le, Formula.evalRO12_nom,
      Formula.evalRO12_blackDia, Valuation.nomVal_apply]
    constructor
    · intro h i
      exact h ⟨fun _ ↦ ⊥, fun _ ↦ i⟩
    · intro h V
      exact h (V.nomPoint 0)
  have hfo : (∀ q ∈ [QuasiInequality.mk (P := ℕ) [] ⟨.nom 0, .blackDia (.nom 0)⟩],
        q.ValidOn F) ↔
      @FirstOrder.Language.Sentence.Realize fmFrameLang X F.toFirstOrderStructure
        (pureQuasiListToFrameSentence
          [QuasiInequality.mk (P := ℕ) [] ⟨.nom 0, .blackDia (.nom 0)⟩]) :=
    validOn_all_pureQuasi_iff_realize_frameSentence F (by simp)
  exact ⟨fun hv ↦ ⟨hnom.mp (hfo.mpr (hsnd.mp hv)), hsnd.mp hv⟩, fun ⟨_, hf⟩ ↦ hsnd.mpr hf⟩

/-- Any modal FM frame with a reflexive accessibility relation satisfies Axiom $\mathsf{T}$ and
its $\mathsf{ALBA}$ first-order correspondent. -/
theorem axiomT_validOn_of_refl {X : Type w} (F : FMModalFrame X)
    (hrefl : ∀ x : X, (x, x) ∈ F.rel) :
    (BasicFormula.imp (.box (.prop (0 : ℕ))) (.prop 0)).ValidOn F := by
  rw [(axiomT_validOn_iff_realize_albaFO F).trans ⟨fun h ↦ h.1, fun h ↦
    ⟨h, (validOn_all_pureQuasi_iff_realize_frameSentence F (by simp)).mp (by
      intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      rw [QuasiInequality.validOn_iff]
      intro V
      rw [QuasiInequality.globallyTrue_iff]
      intro _
      simp only [Inequality.globallyTrue_iff_evalRO12_le, Formula.evalRO12_nom,
        Formula.evalRO12_blackDia, Valuation.nomVal_apply]
      exact h (V.nomPoint 0))⟩⟩]
  intro i
  rw [FMModalFrame.blackDiamondRO12_eq_closure_image]
  refine F.galoisConnection_ro12Closure_ro12Embed.monotone_l ?_
  intro x hx
  simp only [Set.mem_singleton_iff] at hx
  rcases hx with rfl
  exact SetRel.mem_image.mpr
    ⟨x, (FMModalFrame.ro12Embed_apply F (F.ro12Closure {x})).symm ▸ F.subset_ro12Closure {x} rfl,
      hrefl x⟩

/-- Negative check: on the non-inductive formula $(p \to p) \to q$, variable $q$ is eliminated with
$\theta = \bot$ while $p$ cannot be eliminated by right-handed Ackermann, so $\mathsf{ALBA}$
terminates and outputs `none`. -/
theorem alba_nonInductive_example_none :
    alba (BasicFormula.imp (.imp (.prop (0 : ℕ)) (.prop 0)) (.prop 1)) = none := by
  rfl

end Examples

end Papers.arxiv_2210_02216
