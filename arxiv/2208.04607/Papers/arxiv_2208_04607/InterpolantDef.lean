module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, Rosalie
   Iemhoff, and Raheleh Jalali, "Uniform Lyndon interpolation for intuitionistic monotone modal
   logic", arXiv:2208.04607, https://arxiv.org/abs/2208.04607. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04607.G4wRules

/-!
# Explicit Uniform Lyndon Interpolants and Syntactic Variable Properties

Explicit construction of the axiom interpolants (`existsAx`, `forallAx`) and the simultaneous
well-founded recursive uniform Lyndon interpolants `existsInterp` ($\exists^\circ p \Sigma$) and
`forallInterp` ($\forall^\circ p S$) for $\mathbf{G4iM}$ over `P : Type u`, together with clean
unfolding equations and the simultaneous well-founded proof of condition $(var)$
($p^\circ$-freeness and signed-variable inclusion).

## Main declarations

- `Papers.arxiv_2208_04607.existsAx`, `forallAx`: axiom interpolants
  $\exists^\circ_{ax} p \Sigma$ and $\forall^\circ_{ax} p S$ with `(var)` properties
  (`existsAx_isSignedFree`, `existsAx_signedVars_subset`, `forallAx_isSignedFree`,
  `forallAx_signedVars_subset`).
- `Papers.arxiv_2208_04607.existsRulePart`, `existsAtPart`, `existsModPart`, `forallRulePart`,
  `forallAtPart`, `forallModPart`: parameterized rule, atomic-implication, and modal components.
- `Papers.arxiv_2208_04607.existsInterp`, `forallInterp`: uniform interpolants $\exists^\circ p
  \Sigma$ and $\forall^\circ p S$, with unfolding lemmas `existsInterp_zero`,
  `existsInterp_ne_zero`, `forallInterp_of_proves`, and `forallInterp_of_not_proves`.
- `Papers.arxiv_2208_04607.existsInterp_isSignedFree`, `existsInterp_signedVars_subset`,
  `forallInterp_isSignedFree`, `forallInterp_signedVars_subset`: condition $(var)$.

## Source correspondence

- `aiml22.tex` (`\label{LemAxiom}`, lines 622–642):
  `existsAx`, `forallAx`, and their $(var)$ properties.
- `aiml22.tex` (Section 4, lines 656–695):
  simultaneous well-founded definitions of `existsInterp` and `forallInterp`, and $(var)$.

## Formalization Notes

- In `aiml22.tex` (Section 4, line 680), the definition of
  $\forall^\circ_{\mathrm{at}} p S$ writes $\bigwedge_{(q, \psi) \in I^\circ_{\mathrm{at}}(S^a)}
  q \wedge (\exists^\diamond p S^a_{q, \psi} \to \forall^\circ p S_{q, \psi})$ using an outer
  conjunction $\bigwedge$ instead of a disjunction $\bigvee$. Both line 673 and line 926 ("is a
  disjunct in $\forall^\circ p S$") as well as properties $(iii)$ and $(iv)$ require an outer
  disjunction: when $I^\circ_{\mathrm{at}}(S^a) = \varnothing$ and $S$ is unprovable, $\bigwedge
  \varnothing = \top$ violates $(iii)$ ($S \cdot (\top \Rightarrow)$ is unprovable), whereas
  $\bigvee \varnothing = \bot$ satisfies $(iii)$; and when $|I^\circ_{\mathrm{at}}(S^a)| \ge 2$,
  $(iv)$ at line 926 deduces a single pair's formula $q \wedge (\exists^\diamond p S^a_{q,\psi}
  \to \forall^\circ p S_{q,\psi})$ from $\bar{C}$, which implies a disjunct of $\bigvee$ but not
  a conjunction over unrelated pairs. Accordingly, `forallAtPart` uses `IntModalFormula.disjList`.
-/

namespace Papers.arxiv_2208_04607

public section

universe u

section Interpolants
variable {P : Type u}

private lemma isSignedFree_conjList_iff {c : Polarity} {p : P} {l : List (IntModalFormula P)} :
    IntModalFormula.IsSignedFree c p (IntModalFormula.conjList l) ↔
      ∀ φ ∈ l, IntModalFormula.IsSignedFree c p φ := by
  simp [IntModalFormula.isSignedFree_iff]

private lemma isSignedFree_disjList_iff {c : Polarity} {p : P} {l : List (IntModalFormula P)} :
    IntModalFormula.IsSignedFree c p (IntModalFormula.disjList l) ↔
      ∀ φ ∈ l, IntModalFormula.IsSignedFree c p φ := by
  simp [IntModalFormula.isSignedFree_iff]

private lemma signedVars_conjList_subset {d : Polarity} {l : List (IntModalFormula P)}
    {V : Set P} :
    (IntModalFormula.conjList l).signedVars d ⊆ V ↔ ∀ φ ∈ l, φ.signedVars d ⊆ V := by
  rw [IntModalFormula.signedVars_conjList]
  exact ⟨fun h φ hφ q hq ↦ h ⟨φ, hφ, hq⟩, fun h q ⟨φ, hφ, hq⟩ ↦ h φ hφ hq⟩

private lemma signedVars_disjList_subset {d : Polarity} {l : List (IntModalFormula P)}
    {V : Set P} :
    (IntModalFormula.disjList l).signedVars d ⊆ V ↔ ∀ φ ∈ l, φ.signedVars d ⊆ V := by
  rw [IntModalFormula.signedVars_disjList]
  exact ⟨fun h φ hφ q hq ↦ h ⟨φ, hφ, hq⟩, fun h q ⟨φ, hφ, hq⟩ ↦ h φ hφ hq⟩

private lemma var_conjList_map {α : Type*} {c : Polarity} {p : P} {l : List α}
    {f : α → IntModalFormula P} {V : Polarity → Set P}
    (h : ∀ x ∈ l, IntModalFormula.IsSignedFree c p (f x) ∧ ∀ d, (f x).signedVars d ⊆ V d) :
    IntModalFormula.IsSignedFree c p (IntModalFormula.conjList (l.map f)) ∧
      ∀ d, (IntModalFormula.conjList (l.map f)).signedVars d ⊆ V d := by
  refine ⟨isSignedFree_conjList_iff.mpr ?_, fun d ↦ signedVars_conjList_subset.mpr ?_⟩
  · intro χ hχ
    rcases List.mem_map.mp hχ with ⟨x, hx, rfl⟩
    exact (h x hx).1
  · intro χ hχ
    rcases List.mem_map.mp hχ with ⟨x, hx, rfl⟩
    exact (h x hx).2 d

private lemma var_disjList_map {α : Type*} {c : Polarity} {p : P} {l : List α}
    {f : α → IntModalFormula P} {V : Polarity → Set P}
    (h : ∀ x ∈ l, IntModalFormula.IsSignedFree c p (f x) ∧ ∀ d, (f x).signedVars d ⊆ V d) :
    IntModalFormula.IsSignedFree c p (IntModalFormula.disjList (l.map f)) ∧
      ∀ d, (IntModalFormula.disjList (l.map f)).signedVars d ⊆ V d := by
  refine ⟨isSignedFree_disjList_iff.mpr ?_, fun d ↦ signedVars_disjList_subset.mpr ?_⟩
  · intro χ hχ
    rcases List.mem_map.mp hχ with ⟨x, hx, rfl⟩
    exact (h x hx).1
  · intro χ hχ
    rcases List.mem_map.mp hχ with ⟨x, hx, rfl⟩
    exact (h x hx).2 d

private lemma weightLT_ant_of_weightLT {T : ModalSequent P} {w : Multiset (IntModalFormula P)}
    (h : Multiset.IsDershowitzMannaLT T.formMultiset w) :
    Multiset.IsDershowitzMannaLT T.ant w := by
  rw [ModalSequent.formMultiset_def] at h
  exact IntModalFormula.isDershowitzMannaLT_of_le_of_lt le_self_add h

/-! ### 1. Axiom Interpolants (`existsAx`, `forallAx`) and `(var)` -/

/-- Axiom existential uniform interpolant $\exists^\circ_{ax} p \Gamma$: conjunction of all
$p^\circ$-free formulas in $\Gamma$ (Lemma `LemAxiom`, line 632). -/
noncomputable def existsAx (c : Polarity) (p : P)
    (Γ : Multiset (IntModalFormula P)) : IntModalFormula P :=
  let _ := Classical.propDecidable
  IntModalFormula.conjList (Γ.toList.filter fun φ ↦ decide (p ∉ φ.signedVars c))

lemma existsAx_def (c : Polarity) (p : P) (Γ : Multiset (IntModalFormula P)) :
    existsAx c p Γ =
      (let _ := Classical.propDecidable
      IntModalFormula.conjList (Γ.toList.filter fun φ ↦ decide (p ∉ φ.signedVars c))) := by
  rfl

/-- Conjunct list characterization of `existsAx` independent of decidability instances. -/
theorem existsAx_eq_conjList (c : Polarity) (p : P) (Γ : Multiset (IntModalFormula P)) :
    ∃ l : List (IntModalFormula P), existsAx c p Γ = IntModalFormula.conjList l ∧
      ∀ φ : IntModalFormula P, φ ∈ l ↔ φ ∈ Γ ∧ p ∉ φ.signedVars c := by
  classical
  refine ⟨_, existsAx_def c p Γ, fun φ ↦ ?_⟩
  simp only [List.mem_filter, Multiset.mem_toList, decide_eq_true_eq]

theorem existsAx_isSignedFree (c : Polarity) (p : P) (Γ : Multiset (IntModalFormula P)) :
    IntModalFormula.IsSignedFree c p (existsAx c p Γ) := by
  obtain ⟨l, hl, hmem⟩ := existsAx_eq_conjList c p Γ
  rw [hl, isSignedFree_conjList_iff]
  intro φ hφ
  exact IntModalFormula.isSignedFree_iff.mpr ((hmem φ).mp hφ).2

theorem existsAx_signedVars_subset (c d : Polarity) (p : P)
    (Γ : Multiset (IntModalFormula P)) :
    (existsAx c p Γ).signedVars d ⊆ IntModalFormula.multisetSignedVars d Γ := by
  obtain ⟨l, hl, hmem⟩ := existsAx_eq_conjList c p Γ
  rw [hl, signedVars_conjList_subset]
  intro φ hφ q hq
  exact IntModalFormula.mem_multisetSignedVars.mpr ⟨φ, ((hmem φ).mp hφ).1, hq⟩

/-- Axiom universal uniform interpolant $\forall^\circ_{ax} p S$: $\top$ when $S$ is
`G4iM`-provable, and otherwise the disjunction of all $p^\circ$-free formulas in $S^s$
(Lemma `LemAxiom`, line 632). -/
noncomputable def forallAx (c : Polarity) (p : P) (S : ModalSequent P) : IntModalFormula P :=
  let _ := Classical.propDecidable
  if G4iMProves S then .top
  else IntModalFormula.disjList (S.succ.toList.filter fun φ ↦ decide (p ∉ φ.signedVars c))

lemma forallAx_def (c : Polarity) (p : P) (S : ModalSequent P) :
    forallAx c p S =
      (let _ := Classical.propDecidable
      if G4iMProves S then .top
      else
        IntModalFormula.disjList (S.succ.toList.filter fun φ ↦ decide (p ∉ φ.signedVars c))) := by
  rfl

theorem forallAx_of_proves (c : Polarity) (p : P) {S : ModalSequent P} (hS : G4iMProves S) :
    forallAx c p S = .top := by
  classical
  rw [forallAx_def]
  dsimp only
  split_ifs
  rfl

/-- Disjunct list characterization of `forallAx` for unprovable sequents. -/
theorem forallAx_of_not_proves_eq_disjList (c : Polarity) (p : P) {S : ModalSequent P}
    (hS : ¬ G4iMProves S) :
    ∃ l : List (IntModalFormula P), forallAx c p S = IntModalFormula.disjList l ∧
      ∀ φ : IntModalFormula P, φ ∈ l ↔ φ ∈ S.succ ∧ p ∉ φ.signedVars c := by
  classical
  let _ := Classical.propDecidable
  refine ⟨S.succ.toList.filter fun φ ↦ decide (p ∉ φ.signedVars c), ?_, fun φ ↦ ?_⟩
  · rw [forallAx_def]
    dsimp only
    split_ifs
    rfl
  · simp only [List.mem_filter, Multiset.mem_toList, decide_eq_true_eq]

theorem forallAx_isSignedFree (c : Polarity) (p : P) (S : ModalSequent P) :
    IntModalFormula.IsSignedFree c p (forallAx c p S) := by
  classical
  by_cases hS : G4iMProves S
  · rw [forallAx_of_proves c p hS]
    simp
  · obtain ⟨l, hl, hmem⟩ := forallAx_of_not_proves_eq_disjList c p hS
    rw [hl, isSignedFree_disjList_iff]
    intro φ hφ
    exact IntModalFormula.isSignedFree_iff.mpr ((hmem φ).mp hφ).2

theorem forallAx_signedVars_subset (c d : Polarity) (p : P) (S : ModalSequent P) :
    (forallAx c p S).signedVars d ⊆ S.signedVars d := by
  classical
  by_cases hS : G4iMProves S
  · rw [forallAx_of_proves c p hS]
    simp
  · obtain ⟨l, hl, hmem⟩ := forallAx_of_not_proves_eq_disjList c p hS
    rw [hl, signedVars_disjList_subset]
    intro φ hφ q hq
    exact ModalSequent.mem_signedVars.mpr (Or.inr ⟨φ, ((hmem φ).mp hφ).1, hq⟩)

/-! ### 2. Component Formulas of the Recursive Interpolants -/

/-- Left-rule conjunction $\bigwedge_{R \in L\mathcal{R}} (\bigwedge_i (\exists^\circ p S_i^a \to
\forall^\diamond p S_i) \to \bigvee_j \exists^\circ p \Sigma_j)$ in $\exists^\circ p \Gamma$. -/
noncomputable def existsRulePart (Γ : Multiset (IntModalFormula P))
    (ex : Multiset (IntModalFormula P) → IntModalFormula P)
    (faDual : ModalSequent P → IntModalFormula P) : IntModalFormula P :=
  IntModalFormula.conjList
    ((g4wLeftApps Γ).map fun r ↦
      (IntModalFormula.conjList (r.nonCtx.map fun T ↦ (ex T.ant).imp (faDual T))).imp
        (IntModalFormula.disjList (r.ctx.map fun Γ' ↦ ex Γ')))

lemma existsRulePart_def (Γ : Multiset (IntModalFormula P))
    (ex : Multiset (IntModalFormula P) → IntModalFormula P)
    (faDual : ModalSequent P → IntModalFormula P) :
    existsRulePart Γ ex faDual =
      IntModalFormula.conjList
        ((g4wLeftApps Γ).map fun r ↦
          (IntModalFormula.conjList (r.nonCtx.map fun T ↦ (ex T.ant).imp (faDual T))).imp
            (IntModalFormula.disjList (r.ctx.map fun Γ' ↦ ex Γ'))) := by
  rfl

/-- Atomic-implication part $\exists^\circ_{\mathrm{at}} p \Gamma =
\bigwedge_{(q, \psi) \in I^\diamond_{\mathrm{at}}(\Gamma)}
(q \to \exists^\circ p \Gamma_{q,\psi})$ (line 666). -/
noncomputable def existsAtPart (c : Polarity) (p : P) (Γ : Multiset (IntModalFormula P))
    (ex : Multiset (IntModalFormula P) → IntModalFormula P) : IntModalFormula P :=
  IntModalFormula.conjList
    ((impAtomPairs c.dual p Γ).map fun ⟨q, ψ⟩ ↦
      (IntModalFormula.var q).imp (ex (replaceFormula Γ ((IntModalFormula.var q).imp ψ) ψ)))

lemma existsAtPart_def (c : Polarity) (p : P) (Γ : Multiset (IntModalFormula P))
    (ex : Multiset (IntModalFormula P) → IntModalFormula P) :
    existsAtPart c p Γ ex =
      IntModalFormula.conjList
        ((impAtomPairs c.dual p Γ).map fun ⟨q, ψ⟩ ↦
          (IntModalFormula.var q).imp
            (ex (replaceFormula Γ ((IntModalFormula.var q).imp ψ) ψ))) := by
  rfl

/-- Modal part $\exists^\circ_m p \Gamma$ (line 669). -/
noncomputable def existsModPart (Γ : Multiset (IntModalFormula P))
    (ex : Multiset (IntModalFormula P) → IntModalFormula P)
    (faDual : ModalSequent P → IntModalFormula P) : IntModalFormula P :=
  (IntModalFormula.conjList ((modalBoxList Γ).map fun φ ↦ IntModalFormula.box (ex {φ}))).and
    ((IntModalFormula.conjList
      ((boxImpList Γ).map fun ⟨ψ, θ⟩ ↦
        (IntModalFormula.box (faDual (seqOfFormula ψ))).imp
          (ex (replaceFormula Γ ((IntModalFormula.box ψ).imp θ) θ)))).and
    (IntModalFormula.conjList
      ((impBoxTriples Γ).map fun ⟨_, ψ, θ⟩ ↦
        ex (replaceFormula Γ ((IntModalFormula.box ψ).imp θ) θ))))

lemma existsModPart_def (Γ : Multiset (IntModalFormula P))
    (ex : Multiset (IntModalFormula P) → IntModalFormula P)
    (faDual : ModalSequent P → IntModalFormula P) :
    existsModPart Γ ex faDual =
      (IntModalFormula.conjList ((modalBoxList Γ).map fun φ ↦ IntModalFormula.box (ex {φ}))).and
        ((IntModalFormula.conjList
          ((boxImpList Γ).map fun ⟨ψ, θ⟩ ↦
            (IntModalFormula.box (faDual (seqOfFormula ψ))).imp
              (ex (replaceFormula Γ ((IntModalFormula.box ψ).imp θ) θ)))).and
        (IntModalFormula.conjList
          ((impBoxTriples Γ).map fun ⟨_, ψ, θ⟩ ↦
            ex (replaceFormula Γ ((IntModalFormula.box ψ).imp θ) θ)))) := by
  rfl

/-- Rule disjunction $\bigvee_R \bigwedge_i (\exists^\diamond p S_i^a \to \forall^\circ p S_i)$ in
$\forall^\circ p S$ (line 673). -/
noncomputable def forallRulePart (S : ModalSequent P)
    (exDual : Multiset (IntModalFormula P) → IntModalFormula P)
    (fa : ModalSequent P → IntModalFormula P) : IntModalFormula P :=
  IntModalFormula.disjList
    ((g4wRuleApps S).map fun prems ↦
      IntModalFormula.conjList (prems.map fun T ↦ (exDual T.ant).imp (fa T)))

lemma forallRulePart_def (S : ModalSequent P)
    (exDual : Multiset (IntModalFormula P) → IntModalFormula P)
    (fa : ModalSequent P → IntModalFormula P) :
    forallRulePart S exDual fa =
      IntModalFormula.disjList
        ((g4wRuleApps S).map fun prems ↦
          IntModalFormula.conjList (prems.map fun T ↦ (exDual T.ant).imp (fa T))) := by
  rfl

/-- Atomic-implication part $\forall^\circ_{\mathrm{at}} p S =
\bigvee_{(q, \psi) \in I^\circ_{\mathrm{at}}(S^a)} (q \wedge (\exists^\diamond p S^a_{q, \psi}
\to \forall^\circ p S_{q, \psi}))$ (corrected from `\bigwedge` at `aiml22.tex:680` to match lines
673 and 926). -/
noncomputable def forallAtPart (c : Polarity) (p : P) (S : ModalSequent P)
    (exDual : Multiset (IntModalFormula P) → IntModalFormula P)
    (fa : ModalSequent P → IntModalFormula P) : IntModalFormula P :=
  IntModalFormula.disjList
    ((impAtomPairs c p S.ant).map fun ⟨q, ψ⟩ ↦
      (IntModalFormula.var q).and
        ((exDual (seqReplaceAnt S ((IntModalFormula.var q).imp ψ) ψ).ant).imp
          (fa (seqReplaceAnt S ((IntModalFormula.var q).imp ψ) ψ))))

lemma forallAtPart_def (c : Polarity) (p : P) (S : ModalSequent P)
    (exDual : Multiset (IntModalFormula P) → IntModalFormula P)
    (fa : ModalSequent P → IntModalFormula P) :
    forallAtPart c p S exDual fa =
      IntModalFormula.disjList
        ((impAtomPairs c p S.ant).map fun ⟨q, ψ⟩ ↦
          (IntModalFormula.var q).and
            ((exDual (seqReplaceAnt S ((IntModalFormula.var q).imp ψ) ψ).ant).imp
              (fa (seqReplaceAnt S ((IntModalFormula.var q).imp ψ) ψ)))) := by
  rfl

/-- Modal part $\forall^\circ_m p S$ (lines 682–685). -/
noncomputable def forallModPart (S : ModalSequent P)
    (fa : ModalSequent P → IntModalFormula P) : IntModalFormula P :=
  match S.ant.toList, S.succ.toList with
  | [], [.box ψ] => IntModalFormula.box (fa (seqOfFormula ψ))
  | _, _ =>
    (IntModalFormula.disjList
      ((boxImpList S.ant).map fun ⟨ψ, θ⟩ ↦
        (fa (seqReplaceAnt S ((IntModalFormula.box ψ).imp θ) θ)).and
          (IntModalFormula.box (fa (seqOfFormula ψ))))).or
    (IntModalFormula.disjList
      ((impBoxTriples S.ant).map fun ⟨_, ψ, θ⟩ ↦
        fa (seqReplaceAnt S ((IntModalFormula.box ψ).imp θ) θ)))

lemma forallModPart_def (S : ModalSequent P) (fa : ModalSequent P → IntModalFormula P) :
    forallModPart S fa =
      (match S.ant.toList, S.succ.toList with
      | [], [.box ψ] => IntModalFormula.box (fa (seqOfFormula ψ))
      | _, _ =>
        (IntModalFormula.disjList
          ((boxImpList S.ant).map fun ⟨ψ, θ⟩ ↦
            (fa (seqReplaceAnt S ((IntModalFormula.box ψ).imp θ) θ)).and
              (IntModalFormula.box (fa (seqOfFormula ψ))))).or
        (IntModalFormula.disjList
          ((impBoxTriples S.ant).map fun ⟨_, ψ, θ⟩ ↦
            fa (seqReplaceAnt S ((IntModalFormula.box ψ).imp θ) θ)))) := by
  rfl

theorem forallModPart_of_box (ψ : IntModalFormula P)
    (fa : ModalSequent P → IntModalFormula P) :
    forallModPart ⟨0, {.box ψ}⟩ fa = IntModalFormula.box (fa (seqOfFormula ψ)) := by
  rw [forallModPart_def, Multiset.toList_zero, Multiset.toList_singleton]

private lemma eq_box_of_toList {S : ModalSequent P} {ψ : IntModalFormula P}
    (hant : S.ant.toList = []) (hsucc : S.succ.toList = [.box ψ]) :
    S = ⟨0, {.box ψ}⟩ := by
  have ha : S.ant = 0 := by
    have hc := congrArg (fun l : List (IntModalFormula P) ↦ (l : Multiset (IntModalFormula P)))
      hant
    simpa using hc
  have hs : S.succ = {.box ψ} := by
    have hc := congrArg (fun l : List (IntModalFormula P) ↦ (l : Multiset (IntModalFormula P)))
      hsucc
    simpa using hc
  exact ModalSequent.ext ha hs

theorem forallModPart_of_ne_box {S : ModalSequent P}
    (hS : ∀ ψ : IntModalFormula P, S ≠ ⟨0, {.box ψ}⟩)
    (fa : ModalSequent P → IntModalFormula P) :
    forallModPart S fa =
      (IntModalFormula.disjList
        ((boxImpList S.ant).map fun ⟨ψ, θ⟩ ↦
          (fa (seqReplaceAnt S ((IntModalFormula.box ψ).imp θ) θ)).and
            (IntModalFormula.box (fa (seqOfFormula ψ))))).or
      (IntModalFormula.disjList
        ((impBoxTriples S.ant).map fun ⟨_, ψ, θ⟩ ↦
          fa (seqReplaceAnt S ((IntModalFormula.box ψ).imp θ) θ))) := by
  rw [forallModPart_def]
  rcases hant : S.ant.toList with _ | ⟨a, l⟩
  · rcases hsucc : S.succ.toList with _ | ⟨b, l'⟩
    · rfl
    · cases b with
      | box ψ =>
        cases l' with
        | nil => exact absurd (eq_box_of_toList hant hsucc) (hS ψ)
        | cons _ _ => rfl
      | var _ | bot | and _ _ | or _ _ | imp _ _ => rfl
  · rfl

/-! ### 3. Simultaneous Well-Founded Definition and Unfolding Equations -/

private lemma existsRulePart_congr_lt {Γ : Multiset (IntModalFormula P)}
    {ex₁ ex₂ : Multiset (IntModalFormula P) → IntModalFormula P}
    {fa₁ fa₂ : ModalSequent P → IntModalFormula P}
    (hex : ∀ Γ', Multiset.IsDershowitzMannaLT Γ' Γ → ex₁ Γ' = ex₂ Γ')
    (hfa : ∀ T, Multiset.IsDershowitzMannaLT T.formMultiset Γ → fa₁ T = fa₂ T) :
    existsRulePart Γ ex₁ fa₁ = existsRulePart Γ ex₂ fa₂ := by
  rw [existsRulePart_def, existsRulePart_def]
  congr 1
  refine List.map_congr_left fun r hr ↦ ?_
  have hnon : r.nonCtx.map (fun T ↦ (ex₁ T.ant).imp (fa₁ T)) =
      r.nonCtx.map (fun T ↦ (ex₂ T.ant).imp (fa₂ T)) := by
    refine List.map_congr_left fun T hT ↦ ?_
    rw [hex T.ant (G4wLeftApp.weightLT_nonCtx_ant hr T hT),
      hfa T (G4wLeftApp.weightLT_nonCtx hr T hT)]
  have hctx : r.ctx.map ex₁ = r.ctx.map ex₂ :=
    List.map_congr_left fun Γ' hΓ' ↦ hex Γ' (G4wLeftApp.weightLT_ctx hr Γ' hΓ')
  rw [hnon, hctx]

private lemma existsAtPart_congr_lt {c : Polarity} {p : P} {Γ : Multiset (IntModalFormula P)}
    {ex₁ ex₂ : Multiset (IntModalFormula P) → IntModalFormula P}
    (hex : ∀ Γ', Multiset.IsDershowitzMannaLT Γ' Γ → ex₁ Γ' = ex₂ Γ') :
    existsAtPart c p Γ ex₁ = existsAtPart c p Γ ex₂ := by
  rw [existsAtPart_def, existsAtPart_def]
  congr 1
  refine List.map_congr_left fun ⟨q, ψ⟩ hmem ↦ ?_
  have himp : (IntModalFormula.var q).imp ψ ∈ Γ := impAtomPairs_mem_imp hmem
  dsimp only
  rw [hex _ (weightLT_replaceFormula himp (ψ := ψ) (by simp; omega))]

private lemma existsModPart_congr_lt {Γ : Multiset (IntModalFormula P)}
    {ex₁ ex₂ : Multiset (IntModalFormula P) → IntModalFormula P}
    {fa₁ fa₂ : ModalSequent P → IntModalFormula P}
    (hex : ∀ Γ', Multiset.IsDershowitzMannaLT Γ' Γ → ex₁ Γ' = ex₂ Γ')
    (hfa : ∀ T, Multiset.IsDershowitzMannaLT T.formMultiset Γ → fa₁ T = fa₂ T) :
    existsModPart Γ ex₁ fa₁ = existsModPart Γ ex₂ fa₂ := by
  rw [existsModPart_def, existsModPart_def]
  have h1 : (modalBoxList Γ).map (fun φ ↦ IntModalFormula.box (ex₁ {φ})) =
      (modalBoxList Γ).map (fun φ ↦ IntModalFormula.box (ex₂ {φ})) := by
    refine List.map_congr_left fun φ hφ ↦ ?_
    rw [hex {φ} (weightLT_singleton_box (mem_modalBoxList_iff.mp hφ))]
  have h2 : (boxImpList Γ).map (fun ⟨ψ, θ⟩ ↦
        (IntModalFormula.box (fa₁ (seqOfFormula ψ))).imp
          (ex₁ (replaceFormula Γ ((IntModalFormula.box ψ).imp θ) θ))) =
      (boxImpList Γ).map (fun ⟨ψ, θ⟩ ↦
        (IntModalFormula.box (fa₂ (seqOfFormula ψ))).imp
          (ex₂ (replaceFormula Γ ((IntModalFormula.box ψ).imp θ) θ))) := by
    refine List.map_congr_left fun ⟨ψ, θ⟩ hmem ↦ ?_
    have himp := mem_boxImpList_iff.mp hmem
    have hψ := IntModalFormula.weight_pos ψ
    dsimp only
    rw [hfa _ (seqOfFormula_weightLT_ant himp),
      hex _ (weightLT_replaceFormula himp (ψ := θ) (by simp; omega))]
  have h3 : (impBoxTriples Γ).map (fun ⟨_, ψ, θ⟩ ↦
        ex₁ (replaceFormula Γ ((IntModalFormula.box ψ).imp θ) θ)) =
      (impBoxTriples Γ).map (fun ⟨_, ψ, θ⟩ ↦
        ex₂ (replaceFormula Γ ((IntModalFormula.box ψ).imp θ) θ)) := by
    refine List.map_congr_left fun ⟨φ, ψ, θ⟩ hmem ↦ ?_
    have himp := (mem_impBoxTriples_iff.mp hmem).2.1
    have hψ := IntModalFormula.weight_pos ψ
    dsimp only
    rw [hex _ (weightLT_replaceFormula himp (ψ := θ) (by simp; omega))]
  rw [h1, h2, h3]

private lemma forallRulePart_congr_lt {S : ModalSequent P}
    {ex₁ ex₂ : Multiset (IntModalFormula P) → IntModalFormula P}
    {fa₁ fa₂ : ModalSequent P → IntModalFormula P}
    (hex : ∀ Γ', Multiset.IsDershowitzMannaLT Γ' S.formMultiset → ex₁ Γ' = ex₂ Γ')
    (hfa : ∀ T, Multiset.IsDershowitzMannaLT T.formMultiset S.formMultiset → fa₁ T = fa₂ T) :
    forallRulePart S ex₁ fa₁ = forallRulePart S ex₂ fa₂ := by
  rw [forallRulePart_def, forallRulePart_def]
  congr 1
  refine List.map_congr_left fun prems hprems ↦ ?_
  congr 1
  refine List.map_congr_left fun T hT ↦ ?_
  have hlt := ModalSequent.weightLT_iff.mp (g4wRuleApps_weightLT hprems T hT)
  rw [hex T.ant (weightLT_ant_of_weightLT hlt), hfa T hlt]

private lemma forallAtPart_congr_lt {c : Polarity} {p : P} {S : ModalSequent P}
    {ex₁ ex₂ : Multiset (IntModalFormula P) → IntModalFormula P}
    {fa₁ fa₂ : ModalSequent P → IntModalFormula P}
    (hex : ∀ Γ', Multiset.IsDershowitzMannaLT Γ' S.formMultiset → ex₁ Γ' = ex₂ Γ')
    (hfa : ∀ T, Multiset.IsDershowitzMannaLT T.formMultiset S.formMultiset → fa₁ T = fa₂ T) :
    forallAtPart c p S ex₁ fa₁ = forallAtPart c p S ex₂ fa₂ := by
  rw [forallAtPart_def, forallAtPart_def]
  congr 1
  refine List.map_congr_left fun ⟨q, ψ⟩ hmem ↦ ?_
  have himp : (IntModalFormula.var q).imp ψ ∈ S.ant := impAtomPairs_mem_imp hmem
  have hlt := ModalSequent.weightLT_iff.mp (seqReplaceAnt_weightLT himp (ψ := ψ) (by simp; omega))
  dsimp only
  rw [hex _ (weightLT_ant_of_weightLT hlt), hfa _ hlt]

private lemma forallModPart_congr_lt {S : ModalSequent P}
    {fa₁ fa₂ : ModalSequent P → IntModalFormula P}
    (hfa : ∀ T, Multiset.IsDershowitzMannaLT T.formMultiset S.formMultiset → fa₁ T = fa₂ T) :
    forallModPart S fa₁ = forallModPart S fa₂ := by
  classical
  by_cases hbox : ∃ ψ : IntModalFormula P, S = ⟨0, {.box ψ}⟩
  · rcases hbox with ⟨ψ, rfl⟩
    rw [forallModPart_of_box, forallModPart_of_box,
      hfa _ (ModalSequent.weightLT_iff.mp (seqOfFormula_weightLT_box_succ ψ))]
  · have hne : ∀ ψ : IntModalFormula P, S ≠ ⟨0, {.box ψ}⟩ := fun ψ h ↦ hbox ⟨ψ, h⟩
    rw [forallModPart_of_ne_box hne, forallModPart_of_ne_box hne]
    have h1 : (boxImpList S.ant).map (fun ⟨ψ, θ⟩ ↦
          (fa₁ (seqReplaceAnt S ((IntModalFormula.box ψ).imp θ) θ)).and
            (IntModalFormula.box (fa₁ (seqOfFormula ψ)))) =
        (boxImpList S.ant).map (fun ⟨ψ, θ⟩ ↦
          (fa₂ (seqReplaceAnt S ((IntModalFormula.box ψ).imp θ) θ)).and
            (IntModalFormula.box (fa₂ (seqOfFormula ψ)))) := by
      refine List.map_congr_left fun ⟨ψ, θ⟩ hmem ↦ ?_
      have himp := mem_boxImpList_iff.mp hmem
      have hψ := IntModalFormula.weight_pos ψ
      dsimp only
      rw [hfa _ (ModalSequent.weightLT_iff.mp
          (seqReplaceAnt_weightLT himp (ψ := θ) (by simp; omega))),
        hfa _ (ModalSequent.weightLT_iff.mp (seqOfFormula_weightLT_seq himp))]
    have h2 : (impBoxTriples S.ant).map (fun ⟨_, ψ, θ⟩ ↦
          fa₁ (seqReplaceAnt S ((IntModalFormula.box ψ).imp θ) θ)) =
        (impBoxTriples S.ant).map (fun ⟨_, ψ, θ⟩ ↦
          fa₂ (seqReplaceAnt S ((IntModalFormula.box ψ).imp θ) θ)) := by
      refine List.map_congr_left fun ⟨φ, ψ, θ⟩ hmem ↦ ?_
      have himp := (mem_impBoxTriples_iff.mp hmem).2.1
      have hψ := IntModalFormula.weight_pos ψ
      dsimp only
      rw [hfa _ (ModalSequent.weightLT_iff.mp
        (seqReplaceAnt_weightLT himp (ψ := θ) (by simp; omega)))]
    rw [h1, h2]

private abbrev InterpPack (P : Type u) (w : Multiset (IntModalFormula P)) : Type u :=
  (Polarity → IntModalFormula P) ×
    ({S : ModalSequent P // S.formMultiset = w} → Polarity → IntModalFormula P)

private noncomputable def interpStep (p : P) (w : Multiset (IntModalFormula P))
    (rec : ∀ w' : Multiset (IntModalFormula P),
      Multiset.IsDershowitzMannaLT w' w → InterpPack P w') : InterpPack P w :=
  let _ := Classical.propDecidable
  let ex (c : Polarity) (Γ' : Multiset (IntModalFormula P)) : IntModalFormula P :=
    if h : Multiset.IsDershowitzMannaLT Γ' w then (rec Γ' h).1 c else .bot
  let fa (c : Polarity) (T : ModalSequent P) : IntModalFormula P :=
    if h : Multiset.IsDershowitzMannaLT T.formMultiset w then
      (rec T.formMultiset h).2 ⟨T, rfl⟩ c
    else .bot
  let exVal : Polarity → IntModalFormula P := fun c ↦
    if w = 0 then .top
    else
      (existsRulePart w (ex c) (fa c.dual)).and
        ((existsAx c p w).and
          ((existsAtPart c p w (ex c)).and
            (existsModPart w (ex c) (fa c.dual))))
  let faVal : {S : ModalSequent P // S.formMultiset = w} → Polarity → IntModalFormula P :=
    fun ⟨S, _⟩ c ↦
      if G4iMProves S then .top
      else
        (forallRulePart S (ex c.dual) (fa c)).or
          ((forallAx c p S).or
            ((forallAtPart c p S (ex c.dual) (fa c)).or
              (forallModPart S (fa c))))
  ⟨exVal, faVal⟩

private noncomputable def interpFix (p : P) (w : Multiset (IntModalFormula P)) :
    InterpPack P w :=
  Multiset.wellFounded_isDershowitzMannaLT.fix (interpStep p) w

/-- Uniform existential interpolant $\exists^\circ p \Gamma$ (Section 4, lines 656–670). -/
noncomputable def existsInterp (c : Polarity) (p : P)
    (Γ : Multiset (IntModalFormula P)) : IntModalFormula P :=
  (interpFix p Γ).1 c

/-- Uniform universal interpolant $\forall^\circ p S$ (Section 4, lines 671–685). -/
noncomputable def forallInterp (c : Polarity) (p : P)
    (S : ModalSequent P) : IntModalFormula P :=
  (interpFix p S.formMultiset).2 ⟨S, rfl⟩ c

private lemma interpFix_eq (p : P) (w : Multiset (IntModalFormula P)) :
    interpFix p w = interpStep p w (fun w' _ ↦ interpFix p w') :=
  Multiset.wellFounded_isDershowitzMannaLT.fix_eq (interpStep p) w

@[simp] theorem existsInterp_zero (c : Polarity) (p : P) :
    existsInterp c p (0 : Multiset (IntModalFormula P)) = .top := by
  classical
  rw [existsInterp, interpFix_eq, interpStep]
  simp

/-- Component-form unfolding equation for `existsInterp` on nonempty multisets. -/
theorem existsInterp_ne_zero_parts {c : Polarity} {p : P}
    {Γ : Multiset (IntModalFormula P)} (hΓ : Γ ≠ 0) :
    existsInterp c p Γ =
      (existsRulePart Γ (existsInterp c p) (forallInterp c.dual p)).and
        ((existsAx c p Γ).and
          ((existsAtPart c p Γ (existsInterp c p)).and
            (existsModPart Γ (existsInterp c p) (forallInterp c.dual p)))) := by
  classical
  rw [existsInterp, interpFix_eq, interpStep]
  dsimp only
  split_ifs with h0
  · exact absurd h0 hΓ
  · have hex : ∀ Γ', Multiset.IsDershowitzMannaLT Γ' Γ →
        (if h : Multiset.IsDershowitzMannaLT Γ' Γ then (interpFix p Γ').1 c else .bot) =
          existsInterp c p Γ' := fun Γ' hlt ↦ by
      split_ifs
      rfl
    have hfa : ∀ T : ModalSequent P, Multiset.IsDershowitzMannaLT T.formMultiset Γ →
        (if h : Multiset.IsDershowitzMannaLT T.formMultiset Γ then
            (interpFix p T.formMultiset).2 ⟨T, rfl⟩ c.dual else .bot) =
          forallInterp c.dual p T := fun T hlt ↦ by
      split_ifs
      rfl
    rw [existsRulePart_congr_lt hex hfa, existsAtPart_congr_lt hex,
      existsModPart_congr_lt hex hfa]

/-- Unfolding equation for `existsInterp` on nonempty multisets matching `aiml22.tex:660-670`. -/
theorem existsInterp_ne_zero {c : Polarity} {p : P}
    {Γ : Multiset (IntModalFormula P)} (hΓ : Γ ≠ 0) :
    existsInterp c p Γ =
      (IntModalFormula.conjList
        ((g4wLeftApps Γ).map fun r ↦
          (IntModalFormula.conjList
            (r.nonCtx.map fun T ↦
              (existsInterp c p T.ant).imp (forallInterp c.dual p T))).imp
            (IntModalFormula.disjList (r.ctx.map fun Γ' ↦ existsInterp c p Γ')))).and
        ((existsAx c p Γ).and
          ((existsAtPart c p Γ (existsInterp c p)).and
            (existsModPart Γ (existsInterp c p) (forallInterp c.dual p)))) :=
  existsInterp_ne_zero_parts hΓ

theorem forallInterp_of_proves {c : Polarity} {p : P} {S : ModalSequent P}
    (hS : G4iMProves S) : forallInterp c p S = .top := by
  classical
  rw [forallInterp, interpFix_eq, interpStep]
  dsimp only
  split_ifs
  rfl

/-- Component-form unfolding equation for `forallInterp` on unprovable sequents. -/
theorem forallInterp_of_not_proves_parts {c : Polarity} {p : P} {S : ModalSequent P}
    (hS : ¬ G4iMProves S) :
    forallInterp c p S =
      (forallRulePart S (existsInterp c.dual p) (forallInterp c p)).or
        ((forallAx c p S).or
          ((forallAtPart c p S (existsInterp c.dual p) (forallInterp c p)).or
            (forallModPart S (forallInterp c p)))) := by
  classical
  rw [forallInterp, interpFix_eq, interpStep]
  dsimp only
  split_ifs
  have hex : ∀ Γ', Multiset.IsDershowitzMannaLT Γ' S.formMultiset →
      (if h : Multiset.IsDershowitzMannaLT Γ' S.formMultiset then
          (interpFix p Γ').1 c.dual else .bot) =
        existsInterp c.dual p Γ' := fun Γ' hlt ↦ by
    split_ifs
    rfl
  have hfa : ∀ T : ModalSequent P, Multiset.IsDershowitzMannaLT T.formMultiset S.formMultiset →
      (if h : Multiset.IsDershowitzMannaLT T.formMultiset S.formMultiset then
          (interpFix p T.formMultiset).2 ⟨T, rfl⟩ c else .bot) =
        forallInterp c p T := fun T hlt ↦ by
    split_ifs
    rfl
  rw [forallRulePart_congr_lt hex hfa, forallAtPart_congr_lt hex hfa,
    forallModPart_congr_lt hfa]

/-- Unfolding equation for `forallInterp` on unprovable sequents matching `aiml22.tex:673-685`
(with `disjList` in `forallAtPart`). -/
theorem forallInterp_of_not_proves {c : Polarity} {p : P} {S : ModalSequent P}
    (hS : ¬ G4iMProves S) :
    forallInterp c p S =
      (IntModalFormula.disjList
        ((g4wRuleApps S).map fun prems ↦
          IntModalFormula.conjList
            (prems.map fun T ↦ (existsInterp c.dual p T.ant).imp (forallInterp c p T)))).or
        ((forallAx c p S).or
          ((forallAtPart c p S (existsInterp c.dual p) (forallInterp c p)).or
            (forallModPart S (forallInterp c p)))) :=
  forallInterp_of_not_proves_parts hS

/-! ### 4. Simultaneous Well-Founded Proof of `(var)` (`aiml22.tex:694`) -/

private lemma existsRulePart_var {c : Polarity} {p : P} {Γ : Multiset (IntModalFormula P)}
    {ex : Multiset (IntModalFormula P) → IntModalFormula P}
    {faDual : ModalSequent P → IntModalFormula P}
    (hexFree : ∀ Γ', Multiset.IsDershowitzMannaLT Γ' Γ → IntModalFormula.IsSignedFree c p (ex Γ'))
    (hexSub : ∀ d Γ', Multiset.IsDershowitzMannaLT Γ' Γ →
      (ex Γ').signedVars d ⊆ IntModalFormula.multisetSignedVars d Γ')
    (hfaFree : ∀ T : ModalSequent P, Multiset.IsDershowitzMannaLT T.formMultiset Γ →
      IntModalFormula.IsSignedFree c.dual p (faDual T))
    (hfaSub : ∀ d (T : ModalSequent P), Multiset.IsDershowitzMannaLT T.formMultiset Γ →
      (faDual T).signedVars d ⊆ T.signedVars d) :
    IntModalFormula.IsSignedFree c p (existsRulePart Γ ex faDual) ∧
      ∀ d : Polarity,
        (existsRulePart Γ ex faDual).signedVars d ⊆ IntModalFormula.multisetSignedVars d Γ := by
  rw [existsRulePart_def]
  refine var_conjList_map fun r hr ↦ ?_
  have hnon := var_conjList_map (c := c.dual) (p := p) (l := r.nonCtx)
    (f := fun T ↦ (ex T.ant).imp (faDual T))
    (V := fun d ↦ IntModalFormula.multisetSignedVars d.dual Γ) fun T hT ↦ ?_
  · have hctxD := var_disjList_map (c := c) (p := p) (l := r.ctx) (f := ex)
      (V := fun d ↦ IntModalFormula.multisetSignedVars d Γ) fun Γ' hΓ' ↦
      ⟨hexFree Γ' (G4wLeftApp.weightLT_ctx hr Γ' hΓ'),
        fun d ↦ (hexSub d Γ' (G4wLeftApp.weightLT_ctx hr Γ' hΓ')).trans
          (G4wLeftApp.signedVars_ctx hr d Γ' hΓ')⟩
    refine ⟨?_, fun d ↦ ?_⟩
    · rw [IntModalFormula.isSignedFree_iff, IntModalFormula.signedVars_imp, Set.mem_union,
        not_or]
      exact ⟨IntModalFormula.isSignedFree_iff.mp hnon.1,
        IntModalFormula.isSignedFree_iff.mp hctxD.1⟩
    · rw [IntModalFormula.signedVars_imp]
      have h1 := hnon.2 d.dual
      rw [Polarity.dual_dual] at h1
      exact Set.union_subset h1 (hctxD.2 d)
  · refine ⟨?_, fun d ↦ ?_⟩
    · rw [IntModalFormula.isSignedFree_iff, IntModalFormula.signedVars_imp,
        Polarity.dual_dual, Set.mem_union, not_or]
      exact ⟨IntModalFormula.isSignedFree_iff.mp
          (hexFree T.ant (G4wLeftApp.weightLT_nonCtx_ant hr T hT)),
        IntModalFormula.isSignedFree_iff.mp
          (hfaFree T (G4wLeftApp.weightLT_nonCtx hr T hT))⟩
    · rw [IntModalFormula.signedVars_imp]
      exact Set.union_subset
        ((hexSub d.dual T.ant (G4wLeftApp.weightLT_nonCtx_ant hr T hT)).trans
          (G4wLeftApp.signedVars_nonCtx_ant hr d.dual T hT))
        ((hfaSub d T (G4wLeftApp.weightLT_nonCtx hr T hT)).trans
          (G4wLeftApp.signedVars_nonCtx hr d T hT))

private lemma existsAtPart_var {c : Polarity} {p : P} {Γ : Multiset (IntModalFormula P)}
    {ex : Multiset (IntModalFormula P) → IntModalFormula P}
    (hexFree : ∀ Γ', Multiset.IsDershowitzMannaLT Γ' Γ → IntModalFormula.IsSignedFree c p (ex Γ'))
    (hexSub : ∀ d Γ', Multiset.IsDershowitzMannaLT Γ' Γ →
      (ex Γ').signedVars d ⊆ IntModalFormula.multisetSignedVars d Γ') :
    IntModalFormula.IsSignedFree c p (existsAtPart c p Γ ex) ∧
      ∀ d : Polarity,
        (existsAtPart c p Γ ex).signedVars d ⊆ IntModalFormula.multisetSignedVars d Γ := by
  rw [existsAtPart_def]
  refine var_conjList_map fun ⟨q, ψ⟩ hmem ↦ ?_
  have himp : (IntModalFormula.var q).imp ψ ∈ Γ := impAtomPairs_mem_imp hmem
  have hlt := weightLT_replaceFormula himp (ψ := ψ) (by simp; omega)
  refine ⟨?_, fun d ↦ ?_⟩
  · rw [IntModalFormula.isSignedFree_iff, IntModalFormula.signedVars_imp, Set.mem_union, not_or]
    exact ⟨IntModalFormula.isSignedFree_iff.mp (impAtomPairs_free hmem),
      IntModalFormula.isSignedFree_iff.mp (hexFree _ hlt)⟩
  · rw [IntModalFormula.signedVars_imp]
    refine Set.union_subset (fun r hr ↦ ?_)
      ((hexSub d _ hlt).trans (multisetSignedVars_replaceFormula himp (fun _ ↦ by simp) d))
    exact IntModalFormula.mem_multisetSignedVars.mpr
      ⟨(IntModalFormula.var q).imp ψ, himp, by simp [hr]⟩

private lemma existsModPart_var {c : Polarity} {p : P} {Γ : Multiset (IntModalFormula P)}
    {ex : Multiset (IntModalFormula P) → IntModalFormula P}
    {faDual : ModalSequent P → IntModalFormula P}
    (hexFree : ∀ Γ', Multiset.IsDershowitzMannaLT Γ' Γ → IntModalFormula.IsSignedFree c p (ex Γ'))
    (hexSub : ∀ d Γ', Multiset.IsDershowitzMannaLT Γ' Γ →
      (ex Γ').signedVars d ⊆ IntModalFormula.multisetSignedVars d Γ')
    (hfaFree : ∀ T : ModalSequent P, Multiset.IsDershowitzMannaLT T.formMultiset Γ →
      IntModalFormula.IsSignedFree c.dual p (faDual T))
    (hfaSub : ∀ d (T : ModalSequent P), Multiset.IsDershowitzMannaLT T.formMultiset Γ →
      (faDual T).signedVars d ⊆ T.signedVars d) :
    IntModalFormula.IsSignedFree c p (existsModPart Γ ex faDual) ∧
      ∀ d : Polarity,
        (existsModPart Γ ex faDual).signedVars d ⊆ IntModalFormula.multisetSignedVars d Γ := by
  rw [existsModPart_def]
  have hbox := var_conjList_map (c := c) (p := p) (l := modalBoxList Γ)
    (f := fun φ ↦ IntModalFormula.box (ex {φ}))
    (V := fun d ↦ IntModalFormula.multisetSignedVars d Γ) fun φ hφ ↦ by
    have hmem : IntModalFormula.box φ ∈ Γ := mem_modalBoxList_iff.mp hφ
    have hlt := weightLT_singleton_box hmem
    exact ⟨by simpa only [IntModalFormula.isSignedFree_iff, IntModalFormula.signedVars_box] using
        hexFree {φ} hlt,
      fun d ↦ by
        rw [IntModalFormula.signedVars_box]
        exact (hexSub d {φ} hlt).trans (multisetSignedVars_singleton_box hmem d)⟩
  have himp := var_conjList_map (c := c) (p := p) (l := boxImpList Γ)
    (f := fun ⟨ψ, θ⟩ ↦ (IntModalFormula.box (faDual (seqOfFormula ψ))).imp
      (ex (replaceFormula Γ ((IntModalFormula.box ψ).imp θ) θ)))
    (V := fun d ↦ IntModalFormula.multisetSignedVars d Γ) fun ⟨ψ, θ⟩ hmem ↦ by
    have himp := mem_boxImpList_iff.mp hmem
    have hψ := IntModalFormula.weight_pos ψ
    have hlt := weightLT_replaceFormula himp (ψ := θ) (by simp; omega)
    refine ⟨?_, fun d ↦ ?_⟩
    · rw [IntModalFormula.isSignedFree_iff, IntModalFormula.signedVars_imp,
        IntModalFormula.signedVars_box, Set.mem_union, not_or]
      exact ⟨IntModalFormula.isSignedFree_iff.mp (hfaFree _ (seqOfFormula_weightLT_ant himp)),
        IntModalFormula.isSignedFree_iff.mp (hexFree _ hlt)⟩
    · rw [IntModalFormula.signedVars_imp, IntModalFormula.signedVars_box]
      exact Set.union_subset
        ((hfaSub d.dual _ (seqOfFormula_weightLT_ant himp)).trans
          (seqOfFormula_signedVars_subset_ant himp d))
        ((hexSub d _ hlt).trans (multisetSignedVars_replaceFormula himp (fun _ ↦ by simp) d))
  have htrip := var_conjList_map (c := c) (p := p) (l := impBoxTriples Γ)
    (f := fun ⟨_, ψ, θ⟩ ↦ ex (replaceFormula Γ ((IntModalFormula.box ψ).imp θ) θ))
    (V := fun d ↦ IntModalFormula.multisetSignedVars d Γ) fun ⟨φ, ψ, θ⟩ hmem ↦ by
    have himp := (mem_impBoxTriples_iff.mp hmem).2.1
    have hψ := IntModalFormula.weight_pos ψ
    have hlt := weightLT_replaceFormula himp (ψ := θ) (by simp; omega)
    exact ⟨hexFree _ hlt,
      fun d ↦ (hexSub d _ hlt).trans (multisetSignedVars_replaceFormula himp (fun _ ↦ by simp) d)⟩
  refine ⟨?_, fun d ↦ ?_⟩
  · simp only [IntModalFormula.isSignedFree_iff, IntModalFormula.signedVars_and, Set.mem_union,
      not_or]
    exact ⟨IntModalFormula.isSignedFree_iff.mp hbox.1,
      IntModalFormula.isSignedFree_iff.mp himp.1,
      IntModalFormula.isSignedFree_iff.mp htrip.1⟩
  · rw [IntModalFormula.signedVars_and, IntModalFormula.signedVars_and]
    exact Set.union_subset (hbox.2 d) (Set.union_subset (himp.2 d) (htrip.2 d))

private lemma forallRulePart_var {c : Polarity} {p : P} {S : ModalSequent P}
    {exDual : Multiset (IntModalFormula P) → IntModalFormula P}
    {fa : ModalSequent P → IntModalFormula P}
    (hexFree : ∀ Γ', Multiset.IsDershowitzMannaLT Γ' S.formMultiset →
      IntModalFormula.IsSignedFree c.dual p (exDual Γ'))
    (hexSub : ∀ d Γ', Multiset.IsDershowitzMannaLT Γ' S.formMultiset →
      (exDual Γ').signedVars d ⊆ IntModalFormula.multisetSignedVars d Γ')
    (hfaFree : ∀ T : ModalSequent P, Multiset.IsDershowitzMannaLT T.formMultiset S.formMultiset →
      IntModalFormula.IsSignedFree c p (fa T))
    (hfaSub : ∀ d (T : ModalSequent P),
      Multiset.IsDershowitzMannaLT T.formMultiset S.formMultiset →
      (fa T).signedVars d ⊆ T.signedVars d) :
    IntModalFormula.IsSignedFree c p (forallRulePart S exDual fa) ∧
      ∀ d : Polarity, (forallRulePart S exDual fa).signedVars d ⊆ S.signedVars d := by
  rw [forallRulePart_def]
  refine var_disjList_map fun prems hprems ↦ var_conjList_map fun T hT ↦ ?_
  have hlt := ModalSequent.weightLT_iff.mp (g4wRuleApps_weightLT hprems T hT)
  have hltAnt := weightLT_ant_of_weightLT hlt
  refine ⟨?_, fun d ↦ ?_⟩
  · rw [IntModalFormula.isSignedFree_iff, IntModalFormula.signedVars_imp, Set.mem_union, not_or]
    exact ⟨IntModalFormula.isSignedFree_iff.mp (hexFree T.ant hltAnt),
      IntModalFormula.isSignedFree_iff.mp (hfaFree T hlt)⟩
  · rw [IntModalFormula.signedVars_imp]
    exact Set.union_subset
      (((hexSub d.dual T.ant hltAnt).trans
        (by rw [ModalSequent.signedVars_def]; exact Set.subset_union_left)).trans
        (g4wRuleApps_signedVars hprems T hT d))
      ((hfaSub d T hlt).trans (g4wRuleApps_signedVars hprems T hT d))

private lemma forallAtPart_var {c : Polarity} {p : P} {S : ModalSequent P}
    {exDual : Multiset (IntModalFormula P) → IntModalFormula P}
    {fa : ModalSequent P → IntModalFormula P}
    (hexFree : ∀ Γ', Multiset.IsDershowitzMannaLT Γ' S.formMultiset →
      IntModalFormula.IsSignedFree c.dual p (exDual Γ'))
    (hexSub : ∀ d Γ', Multiset.IsDershowitzMannaLT Γ' S.formMultiset →
      (exDual Γ').signedVars d ⊆ IntModalFormula.multisetSignedVars d Γ')
    (hfaFree : ∀ T : ModalSequent P, Multiset.IsDershowitzMannaLT T.formMultiset S.formMultiset →
      IntModalFormula.IsSignedFree c p (fa T))
    (hfaSub : ∀ d (T : ModalSequent P),
      Multiset.IsDershowitzMannaLT T.formMultiset S.formMultiset →
      (fa T).signedVars d ⊆ T.signedVars d) :
    IntModalFormula.IsSignedFree c p (forallAtPart c p S exDual fa) ∧
      ∀ d : Polarity, (forallAtPart c p S exDual fa).signedVars d ⊆ S.signedVars d := by
  rw [forallAtPart_def]
  refine var_disjList_map fun ⟨q, ψ⟩ hmem ↦ ?_
  have himp : (IntModalFormula.var q).imp ψ ∈ S.ant := impAtomPairs_mem_imp hmem
  have hlt := ModalSequent.weightLT_iff.mp (seqReplaceAnt_weightLT himp (ψ := ψ) (by simp; omega))
  have hltAnt := weightLT_ant_of_weightLT hlt
  have hvarSub : ∀ d', (seqReplaceAnt S ((IntModalFormula.var q).imp ψ) ψ).signedVars d' ⊆
      S.signedVars d' := seqReplaceAnt_signedVars_subset himp (fun _ ↦ by simp)
  refine ⟨?_, fun d ↦ ?_⟩
  · rw [IntModalFormula.isSignedFree_iff, IntModalFormula.signedVars_and,
      IntModalFormula.signedVars_imp, Set.mem_union, Set.mem_union, not_or, not_or]
    exact ⟨IntModalFormula.isSignedFree_iff.mp (impAtomPairs_free hmem),
      IntModalFormula.isSignedFree_iff.mp (hexFree _ hltAnt),
      IntModalFormula.isSignedFree_iff.mp (hfaFree _ hlt)⟩
  · rw [IntModalFormula.signedVars_and, IntModalFormula.signedVars_imp]
    refine Set.union_subset (fun r hr ↦ ?_) (Set.union_subset
      (((hexSub d.dual _ hltAnt).trans
        (by rw [ModalSequent.signedVars_def]; exact Set.subset_union_left)).trans (hvarSub d))
      ((hfaSub d _ hlt).trans (hvarSub d)))
    exact ModalSequent.mem_signedVars.mpr
      (Or.inl ⟨(IntModalFormula.var q).imp ψ, himp, by simp [hr]⟩)

private lemma forallModPart_var {c : Polarity} {p : P} {S : ModalSequent P}
    {fa : ModalSequent P → IntModalFormula P}
    (hfaFree : ∀ T : ModalSequent P, Multiset.IsDershowitzMannaLT T.formMultiset S.formMultiset →
      IntModalFormula.IsSignedFree c p (fa T))
    (hfaSub : ∀ d (T : ModalSequent P),
      Multiset.IsDershowitzMannaLT T.formMultiset S.formMultiset →
      (fa T).signedVars d ⊆ T.signedVars d) :
    IntModalFormula.IsSignedFree c p (forallModPart S fa) ∧
      ∀ d : Polarity, (forallModPart S fa).signedVars d ⊆ S.signedVars d := by
  classical
  by_cases hbox : ∃ ψ : IntModalFormula P, S = ⟨0, {.box ψ}⟩
  · rcases hbox with ⟨ψ, rfl⟩
    rw [forallModPart_of_box]
    have hlt := ModalSequent.weightLT_iff.mp (seqOfFormula_weightLT_box_succ ψ)
    refine ⟨?_, fun d ↦ ?_⟩
    · rw [IntModalFormula.isSignedFree_iff, IntModalFormula.signedVars_box]
      exact IntModalFormula.isSignedFree_iff.mp (hfaFree _ hlt)
    · rw [IntModalFormula.signedVars_box]
      exact (hfaSub d _ hlt).trans (seqOfFormula_signedVars_subset_box_succ ψ d)
  · have hne : ∀ ψ : IntModalFormula P, S ≠ ⟨0, {.box ψ}⟩ := fun ψ h ↦ hbox ⟨ψ, h⟩
    rw [forallModPart_of_ne_box hne]
    have h1 := var_disjList_map (c := c) (p := p) (l := boxImpList S.ant)
      (f := fun ⟨ψ, θ⟩ ↦ (fa (seqReplaceAnt S ((IntModalFormula.box ψ).imp θ) θ)).and
        (IntModalFormula.box (fa (seqOfFormula ψ)))) (V := fun d ↦ S.signedVars d)
      fun ⟨ψ, θ⟩ hmem ↦ by
      have himp := mem_boxImpList_iff.mp hmem
      have hψ := IntModalFormula.weight_pos ψ
      have hlt₁ := ModalSequent.weightLT_iff.mp
        (seqReplaceAnt_weightLT himp (ψ := θ) (by simp; omega))
      have hlt₂ := ModalSequent.weightLT_iff.mp (seqOfFormula_weightLT_seq himp)
      refine ⟨?_, fun d ↦ ?_⟩
      · rw [IntModalFormula.isSignedFree_iff, IntModalFormula.signedVars_and,
          IntModalFormula.signedVars_box, Set.mem_union, not_or]
        exact ⟨IntModalFormula.isSignedFree_iff.mp (hfaFree _ hlt₁),
          IntModalFormula.isSignedFree_iff.mp (hfaFree _ hlt₂)⟩
      · rw [IntModalFormula.signedVars_and, IntModalFormula.signedVars_box]
        exact Set.union_subset
          ((hfaSub d _ hlt₁).trans (seqReplaceAnt_signedVars_subset himp (fun _ ↦ by simp) d))
          ((hfaSub d _ hlt₂).trans (seqOfFormula_signedVars_subset_seq himp d))
    have h2 := var_disjList_map (c := c) (p := p) (l := impBoxTriples S.ant)
      (f := fun ⟨_, ψ, θ⟩ ↦ fa (seqReplaceAnt S ((IntModalFormula.box ψ).imp θ) θ))
      (V := fun d ↦ S.signedVars d) fun ⟨φ, ψ, θ⟩ hmem ↦ by
      have himp := (mem_impBoxTriples_iff.mp hmem).2.1
      have hψ := IntModalFormula.weight_pos ψ
      have hlt := ModalSequent.weightLT_iff.mp
        (seqReplaceAnt_weightLT himp (ψ := θ) (by simp; omega))
      exact ⟨hfaFree _ hlt, fun d ↦
        (hfaSub d _ hlt).trans (seqReplaceAnt_signedVars_subset himp (fun _ ↦ by simp) d)⟩
    refine ⟨?_, fun d ↦ ?_⟩
    · rw [IntModalFormula.isSignedFree_iff, IntModalFormula.signedVars_or, Set.mem_union, not_or]
      exact ⟨IntModalFormula.isSignedFree_iff.mp h1.1,
        IntModalFormula.isSignedFree_iff.mp h2.1⟩
    · rw [IntModalFormula.signedVars_or]
      exact Set.union_subset (h1.2 d) (h2.2 d)

private def VarProp (p : P) (w : Multiset (IntModalFormula P)) : Prop :=
  (∀ c : Polarity,
    IntModalFormula.IsSignedFree c p (existsInterp c p w) ∧
    ∀ d : Polarity,
      (existsInterp c p w).signedVars d ⊆ IntModalFormula.multisetSignedVars d w) ∧
  (∀ S : ModalSequent P, S.formMultiset = w → ∀ c : Polarity,
    IntModalFormula.IsSignedFree c p (forallInterp c p S) ∧
    ∀ d : Polarity, (forallInterp c p S).signedVars d ⊆ S.signedVars d)

private theorem varProp_wf (p : P) (w : Multiset (IntModalFormula P)) : VarProp p w := by
  classical
  refine Multiset.wellFounded_isDershowitzMannaLT.induction w fun w ih ↦ ?_
  have hexFree : ∀ (c' : Polarity) (Γ' : Multiset (IntModalFormula P)),
      Multiset.IsDershowitzMannaLT Γ' w →
      IntModalFormula.IsSignedFree c' p (existsInterp c' p Γ') :=
    fun c' Γ' hlt ↦ ((ih Γ' hlt).1 c').1
  have hexSub : ∀ (c' d : Polarity) (Γ' : Multiset (IntModalFormula P)),
      Multiset.IsDershowitzMannaLT Γ' w →
      (existsInterp c' p Γ').signedVars d ⊆ IntModalFormula.multisetSignedVars d Γ' :=
    fun c' d Γ' hlt ↦ ((ih Γ' hlt).1 c').2 d
  have hfaFree : ∀ (c' : Polarity) (T : ModalSequent P),
      Multiset.IsDershowitzMannaLT T.formMultiset w →
      IntModalFormula.IsSignedFree c' p (forallInterp c' p T) :=
    fun c' T hlt ↦ ((ih T.formMultiset hlt).2 T rfl c').1
  have hfaSub : ∀ (c' d : Polarity) (T : ModalSequent P),
      Multiset.IsDershowitzMannaLT T.formMultiset w →
      (forallInterp c' p T).signedVars d ⊆ T.signedVars d :=
    fun c' d T hlt ↦ ((ih T.formMultiset hlt).2 T rfl c').2 d
  refine ⟨fun c ↦ ?_, fun S hSw c ↦ ?_⟩
  · by_cases hw : w = 0
    · subst hw
      rw [existsInterp_zero]
      simp
    · rw [existsInterp_ne_zero_parts hw]
      obtain ⟨hRFree, hRSub⟩ :=
        existsRulePart_var (hexFree c) (hexSub c) (hfaFree c.dual) (hfaSub c.dual)
      obtain ⟨hAFree, hASub⟩ := existsAtPart_var (hexFree c) (hexSub c)
      obtain ⟨hMFree, hMSub⟩ :=
        existsModPart_var (hexFree c) (hexSub c) (hfaFree c.dual) (hfaSub c.dual)
      have hAxFree := existsAx_isSignedFree c p w
      have hAxSub (d : Polarity) := existsAx_signedVars_subset c d p w
      refine ⟨?_, fun d ↦ ?_⟩
      · simp only [IntModalFormula.isSignedFree_iff, IntModalFormula.signedVars_and,
          Set.mem_union, not_or]
        exact ⟨IntModalFormula.isSignedFree_iff.mp hRFree,
          IntModalFormula.isSignedFree_iff.mp hAxFree,
          IntModalFormula.isSignedFree_iff.mp hAFree,
          IntModalFormula.isSignedFree_iff.mp hMFree⟩
      · simp only [IntModalFormula.signedVars_and]
        exact Set.union_subset (hRSub d)
          (Set.union_subset (hAxSub d) (Set.union_subset (hASub d) (hMSub d)))
  · by_cases hS : G4iMProves S
    · rw [forallInterp_of_proves hS]
      simp
    · rw [forallInterp_of_not_proves_parts hS]
      have hexFree' : ∀ Γ', Multiset.IsDershowitzMannaLT Γ' S.formMultiset →
          IntModalFormula.IsSignedFree c.dual p (existsInterp c.dual p Γ') := by
        rw [hSw]; exact hexFree c.dual
      have hexSub' : ∀ d Γ', Multiset.IsDershowitzMannaLT Γ' S.formMultiset →
          (existsInterp c.dual p Γ').signedVars d ⊆ IntModalFormula.multisetSignedVars d Γ' := by
        rw [hSw]; exact hexSub c.dual
      have hfaFree' : ∀ T : ModalSequent P,
          Multiset.IsDershowitzMannaLT T.formMultiset S.formMultiset →
          IntModalFormula.IsSignedFree c p (forallInterp c p T) := by
        rw [hSw]; exact hfaFree c
      have hfaSub' : ∀ d (T : ModalSequent P),
          Multiset.IsDershowitzMannaLT T.formMultiset S.formMultiset →
          (forallInterp c p T).signedVars d ⊆ T.signedVars d := by
        rw [hSw]; exact hfaSub c
      obtain ⟨hRFree, hRSub⟩ := forallRulePart_var hexFree' hexSub' hfaFree' hfaSub'
      obtain ⟨hAFree, hASub⟩ := forallAtPart_var hexFree' hexSub' hfaFree' hfaSub'
      obtain ⟨hMFree, hMSub⟩ := forallModPart_var hfaFree' hfaSub'
      have hAxFree := forallAx_isSignedFree c p S
      have hAxSub (d : Polarity) := forallAx_signedVars_subset c d p S
      refine ⟨?_, fun d ↦ ?_⟩
      · simp only [IntModalFormula.isSignedFree_iff, IntModalFormula.signedVars_or,
          Set.mem_union, not_or]
        exact ⟨IntModalFormula.isSignedFree_iff.mp hRFree,
          IntModalFormula.isSignedFree_iff.mp hAxFree,
          IntModalFormula.isSignedFree_iff.mp hAFree,
          IntModalFormula.isSignedFree_iff.mp hMFree⟩
      · simp only [IntModalFormula.signedVars_or]
        exact Set.union_subset (hRSub d)
          (Set.union_subset (hAxSub d) (Set.union_subset (hASub d) (hMSub d)))

/-- Condition $(var)$ (freeness) for $\exists^\circ p \Gamma$ (`aiml22.tex:694`). -/
theorem existsInterp_isSignedFree (c : Polarity) (p : P)
    (Γ : Multiset (IntModalFormula P)) :
    IntModalFormula.IsSignedFree c p (existsInterp c p Γ) :=
  ((varProp_wf p Γ).1 c).1

/-- Condition $(var)$ (signed-variable inclusion) for $\exists^\circ p \Gamma$
(`aiml22.tex:694`). -/
theorem existsInterp_signedVars_subset (c d : Polarity) (p : P)
    (Γ : Multiset (IntModalFormula P)) :
    (existsInterp c p Γ).signedVars d ⊆ IntModalFormula.multisetSignedVars d Γ :=
  ((varProp_wf p Γ).1 c).2 d

/-- Condition $(var)$ (freeness) for $\forall^\circ p S$ (`aiml22.tex:694`). -/
theorem forallInterp_isSignedFree (c : Polarity) (p : P) (S : ModalSequent P) :
    IntModalFormula.IsSignedFree c p (forallInterp c p S) :=
  ((varProp_wf p S.formMultiset).2 S rfl c).1

/-- Condition $(var)$ (signed-variable inclusion) for $\forall^\circ p S$
(`aiml22.tex:694`). -/
theorem forallInterp_signedVars_subset (c d : Polarity) (p : P) (S : ModalSequent P) :
    (forallInterp c p S).signedVars d ⊆ S.signedVars d :=
  ((varProp_wf p S.formMultiset).2 S rfl c).2 d

end Interpolants

end

end Papers.arxiv_2208_04607
