module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kees van Berkel, Tim S. Lyon, Matteo
   Pascucci, "A logical analysis of instrumentality judgments: means-end relations in the
   context of experience and expectations", arXiv:2209.02287 (v1),
   https://arxiv.org/abs/2209.02287.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02287.CanonicalModel

/-!
# Counterexamples on the Raw Filtration Canonical Frame

Constructs genuine $\mathcal{L}_{\mathsf{TLAE}}$-model counterexamples demonstrating that the raw
filtration canonical frame `canonicalFrame` over $At(\Phi)$ violates determinism of
$R_{[\mathsf{A}]}$ (`pA3`), past linearity of $R_{\blacksquare}$ (`pA12`), and independence of
agents (`pA5`), motivating the augmented seed set $\Phi^{+}$ and forward tree unraveling developed
in `TreeModel.lean`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_02287.canonicalFrame_not_pA3`: over $\Phi = \{p_0\}$ and singleton action
  and agent types, `canonicalFrame` violates determinism of $R_{[\mathsf{A}]}$.
* `Papers.arxiv_2209_02287.canonicalFrame_not_pA12`: over $\Phi = \{p_0\}$ and singleton action
  and agent types, `canonicalFrame` violates past linearity of $R_{\blacksquare}$.
* `Papers.arxiv_2209_02287.canonicalFrame_not_pA5`: over
  $\Phi = \{\Box(\neg \mathfrak{d}^{0}_{()} \lor \neg \mathfrak{d}^{1}_{()})\}$ and two agents,
  `canonicalFrame` violates independence of agents.
* `Papers.arxiv_2209_02287.canonicalModel_not_isTLAEModel`: over $\Phi = \{p_0\}$ and singleton
  action and agent types, the raw filtration canonical model $\mathfrak{M}(\Phi)$ is not an
  $\mathcal{L}_{\mathsf{TLAE}}$-model, directly refuting Lemma 4 without tree unraveling.

## Source correspondence

* Section 4, Definition 11 (, lines 1107–1147) and Lemma 4
  (, lines 1172–1200): formal refutations of the
  un-unraveled filtration frame conditions `pA3`, `pA12`, and `pA5`.

## Formalization Notes

* Section 4, Lemma 4 (, lines 1172–1200) claims that the
  raw filtration canonical model $\mathfrak{M}(\Sigma)$ over $At(\Sigma)$ satisfies all frame
  conditions of an $\mathcal{L}_{\mathsf{TLAE}}$-model. Specifically, the proof of `p(A3)` at line
  1183 infers $(\vdash \widehat{X} \land \langle \mathsf{A} \rangle \widehat{Y} \to \bot) \lor
  (\vdash \widehat{X} \land \langle \mathsf{A} \rangle \widehat{Z} \to \bot)$ from
  $\vdash (\widehat{X} \land \langle \mathsf{A} \rangle \widehat{Y}) \land
  (\widehat{X} \land \langle \mathsf{A} \rangle \widehat{Z}) \to \bot$, which fails because
  atomic sets over a finite closure do not decide arbitrary modal formulae outside
  $\neg Cl(\Sigma)$ (`canonicalFrame_not_pA3`), and the analogous step for $\blacklozenge$ fails
  for `p(A12)` (`canonicalFrame_not_pA12`). Moreover, `p(A5)` fails on un-augmented $\Sigma$ when
  $\Diamond t(\Delta^{\alpha}) \notin \Sigma$ (`canonicalFrame_not_pA5`). All three failures are
  repaired in `TreeModel.lean` while preserving unconditional weak completeness.
-/

public section

namespace Papers.arxiv_2209_02287

universe u v w

/-! ## Counterexamples to `pA3`, `pA12`, and `pA5` on `canonicalFrame` -/

section RawCanonicalCounterexamples

private def modelAtom {Act : Type u} {Agent : Type v} {W : Type w}
    {M : QuasiModel Act Agent W} (hM : M.IsTLAEModel) (x : W)
    (Φ : Set (Formula Act Agent)) : AtomicSet Φ :=
  ⟨{φ ∈ negClosure Φ | M.Satisfies x φ}, by
    rw [isAtomicSet_iff]
    refine ⟨fun _ h ↦ h.1, ?_, fun φ hφ hnot ↦ ?_⟩
    · rw [isConsistentSet_iff, derivable_iff]
      rintro ⟨l, hl, hp⟩
      have hsat := hp.satisfies hM x
      simp only [QuasiModel.satisfies_imp, QuasiModel.satisfies_conjList,
        QuasiModel.satisfies_bot] at hsat
      exact hsat fun θ hθ ↦ (hl θ hθ).2
    · have hsim_sat : M.Satisfies x (simNeg φ) := by
        have hnsat : ¬ M.Satisfies x φ := fun hs ↦ hnot ⟨hφ, hs⟩
        cases φ with
        | neg ψ => simp only [simNeg_neg]; simpa using hnsat
        | _ => rw [simNeg_of_not_neg (by simp), QuasiModel.satisfies_neg]; exact hnsat
      have hsim_mem : simNeg φ ∈ insert φ {θ ∈ negClosure Φ | M.Satisfies x θ} :=
        Set.mem_insert_of_mem φ ⟨simNeg_mem_negClosure hφ, hsim_sat⟩
      exact Derivable.mp
        (Derivable.mp (.mem hsim_mem) (Derivable.mp (.mem (Set.mem_insert φ _))
          (.of_provable ((provable_and_imp_iff φ (simNeg φ) _).mp (provable_id _)))))
        (.of_provable (provable_and_simNeg_imp_bot φ))⟩

private theorem modelAtom_eq_of_agree {Act : Type u} {Agent : Type v} {W₁ W₂ : Type*}
    {M₁ : QuasiModel Act Agent W₁} {M₂ : QuasiModel Act Agent W₂}
    (hM₁ : M₁.IsTLAEModel) (hM₂ : M₂.IsTLAEModel) {x₁ : W₁} {x₂ : W₂}
    {Φ : Set (Formula Act Agent)}
    (h : ∀ φ ∈ negClosure Φ, (M₁.Satisfies x₁ φ ↔ M₂.Satisfies x₂ φ)) :
    modelAtom hM₁ x₁ Φ = modelAtom hM₂ x₂ Φ :=
  Subtype.ext (Set.ext fun φ ↦ and_congr_right (h φ))

private theorem modelAtom_satisfies_atomicConj {Act : Type u} {Agent : Type v} {W : Type w}
    [Finite Act] [Finite Agent] {M : QuasiModel Act Agent W} (hM : M.IsTLAEModel) (x : W)
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite) :
    M.Satisfies x (atomicConj hΦ (modelAtom hM x Φ)) := by
  rw [atomicConj_def, M.satisfies_conjList]
  intro φ hφ
  exact (((negClosure_finite hΦ).subset
    ((isAtomicSet_iff Φ (modelAtom hM x Φ).1).mp (modelAtom hM x Φ).2).1).mem_toFinset.mp
    (Finset.mem_toList.mp hφ)).2

private theorem modelAtom_consistent_diaOp {Act : Type u} {Agent : Type v} {W : Type w}
    [Finite Act] [Finite Agent] {M : QuasiModel Act Agent W} (hM : M.IsTLAEModel)
    {diaOp : Formula Act Agent → Formula Act Agent}
    {x y : W} {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite)
    (hdia : M.Satisfies y (atomicConj hΦ (modelAtom hM y Φ)) →
      M.Satisfies x (diaOp (atomicConj hΦ (modelAtom hM y Φ)))) :
    IsConsistentSet
      {Formula.and (atomicConj hΦ (modelAtom hM x Φ))
        (diaOp (atomicConj hΦ (modelAtom hM y Φ)))} := by
  rw [isConsistentSet_singleton_iff]
  intro hbot
  have hsat := hbot.satisfies hM x
  simp only [QuasiModel.satisfies_imp, QuasiModel.satisfies_and, QuasiModel.satisfies_bot] at hsat
  exact hsat ⟨modelAtom_satisfies_atomicConj hM x hΦ,
    hdia (modelAtom_satisfies_atomicConj hM y hΦ)⟩

private theorem negClosure_singleton_inv {Act : Type u} {Agent : Type v}
    {φ₀ : Formula Act Agent} {P : Formula Act Agent → Prop}
    (hno_dia : ∀ ψ, φ₀ ≠ .dia ψ)
    (hφ₀ : P φ₀)
    (hsub : ∀ {ψ φ}, P ψ → φ ∈ ψ.subformulas → P φ)
    (hatom : (∀ α δ, P (.actWitness α δ)) ∧ ∀ α, P (.expWitness α))
    (hbot : P (.histBox .bot) ∧ P (.histDia (.histBox .bot)))
    (hpast : ∀ {θ}, P (.histBox θ) → P (.pastBox θ) ∧ P (.pastBox (.histBox θ)))
    (hpdia : ∀ {θ}, P (.histBox (.neg θ)) → P (.pastDia θ) ∧ P (.pastDia (.histDia θ)))
    (hneg : ∀ θ, P (.neg θ) ↔ P θ) :
    ∀ φ ∈ negClosure ({φ₀} : Set (Formula Act Agent)), P φ := by
  intro φ hφ; rw [mem_negClosure_iff] at hφ
  induction hφ with
  | base hb =>
    rw [mem_tlaeClosure_iff] at hb
    induction hb with
    | mem hm => rw [Set.mem_singleton_iff] at hm; exact hm ▸ hφ₀
    | subformula _ hs ih => exact hsub ih hs
    | actWitness α δ => exact hatom.1 α δ
    | expWitness α => exact hatom.2 α
    | histBox_bot => exact hbot.1
    | histDia_histBox_bot => exact hbot.2
    | dia_neg_expWitness hm => exact False.elim (hno_dia _ (Set.mem_singleton_iff.mp hm).symm)
    | @dia_conjList_translateAct l hne _ hall =>
      have hhead := Set.mem_singleton_iff.mp (hall (l.head hne) (List.head_mem hne))
      exact False.elim (hno_dia _ hhead.symm)
    | pastBox_of_histBox _ ih => exact (hpast ih).1
    | pastBox_histBox_of_histBox _ ih => exact (hpast ih).2
    | pastDia_of_histBox_neg _ ih => exact (hpdia ih).1
    | pastDia_histDia_of_histBox_neg _ ih => exact (hpdia ih).2
  | @simNeg ψ _ ih =>
    cases ψ with
    | neg θ => simpa only [simNeg_neg] using (hneg θ).mp ih
    | _ => rw [simNeg_of_not_neg (by simp)]; exact (hneg _).mpr ih

private def noFutureModal : Formula Unit Unit → Prop
  | .box _ | .actBox _ => False
  | .neg φ | .pastBox φ | .histBox φ => noFutureModal φ
  | .imp φ ψ => noFutureModal φ ∧ noFutureModal ψ
  | _ => True

private theorem noFutureModal_subformulas {ψ φ : Formula Unit Unit}
    (hψ : noFutureModal ψ) (hφ : φ ∈ ψ.subformulas) : noFutureModal φ := by
  induction ψ with
  | var _ | expWitness _ | actWitness _ _ =>
    simp only [Formula.subformulas_var, Formula.subformulas_expWitness,
      Formula.subformulas_actWitness, List.mem_singleton] at hφ
    subst hφ; trivial
  | box _ _ | actBox _ _ => exact False.elim hψ
  | neg _ ih | pastBox _ ih | histBox _ ih =>
    simp only [Formula.subformulas_neg, Formula.subformulas_pastBox, Formula.subformulas_histBox,
      List.mem_cons] at hφ
    exact hφ.elim (fun h ↦ h ▸ hψ) (ih hψ)
  | imp _ _ ih₁ ih₂ =>
    simp only [Formula.subformulas_imp, List.mem_cons, List.mem_append] at hφ
    rcases hφ with rfl | hm
    · exact hψ
    · exact hm.elim (ih₁ hψ.1) (ih₂ hψ.2)

/-- On $\Phi = \{p_0\}$ over singleton action and agent types, `canonicalFrame` violates
determinism of $R_{[\mathsf{A}]}$ (`pA3`). -/
theorem canonicalFrame_not_pA3 :
    let hΦ : ({.var 0} : Set (Formula Unit Unit)).Finite := Set.finite_singleton _
    ¬ ∀ w u v, (canonicalFrame hΦ).relActBox w u →
        (canonicalFrame hΦ).relActBox w v → u = v := by
  intro hΦ hpA3
  let M₁ : QuasiModel Unit Unit ℕ :=
    { toQuasiFrame := natChainFrame Unit Unit, val := fun k ↦ if k = 0 then {1} else ∅ }
  let M₂ : QuasiModel Unit Unit ℕ := natChainModel Unit Unit
  have hM₁ : M₁.IsTLAEModel := M₁.isTLAEModel_iff.mpr (natChainFrame_isTLAEFrame Unit Unit)
  have hM₂ : M₂.IsTLAEModel := natChainModel_isTLAEModel Unit Unit
  have hXeq : modelAtom hM₁ 0 {.var 0} = modelAtom hM₂ 0 {.var 0} := by
    refine modelAtom_eq_of_agree hM₁ hM₂ fun φ hφ ↦ ?_
    have hnf : noFutureModal φ := negClosure_singleton_inv
      (fun ψ h ↦ by rw [Formula.dia_def] at h; nomatch h) trivial noFutureModal_subformulas
      ⟨fun _ _ ↦ trivial, fun _ ↦ trivial⟩
      ⟨by simp [Formula.bot_def, noFutureModal],
        by simp [Formula.histDia_def, Formula.bot_def, noFutureModal]⟩
      (fun h ↦ ⟨h, h⟩)
      (fun h ↦ by
        simp only [Formula.pastDia_def, Formula.histDia_def, noFutureModal] at h ⊢
        exact ⟨h, h⟩)
      (fun _ ↦ Iff.rfl) φ hφ
    clear hφ
    induction φ with
    | var _ | expWitness _ | actWitness _ _ | pastBox _ _ => simp [M₁, M₂]
    | neg _ ih => simp [ih hnf]
    | imp _ _ ih₁ ih₂ => simp [ih₁ hnf.1, ih₂ hnf.2]
    | box _ _ | actBox _ _ => exact False.elim hnf
    | histBox _ _ =>
      have hno : ∀ v : ℕ, ¬ Relation.TransGen (fun a b : ℕ ↦ a = b + 1) 0 v := fun v hv ↦ by
        have hlt : v < 0 := by induction hv with | single _ => omega | tail _ _ _ => omega
        omega
      simp [M₁, M₂, hno]
  have hr1 : (canonicalFrame hΦ).relActBox (modelAtom hM₁ 0 {.var 0})
      (modelAtom hM₁ 1 {.var 0}) :=
    (canonicalFrame_relActBox hΦ _ _).mpr
      (modelAtom_consistent_diaOp hM₁ hΦ fun hy ↦
        (M₁.satisfies_actDia 0 _).mpr ⟨1, (natChainFrame_relActBox Unit Unit 0 1).mpr rfl, hy⟩)
  have hr2 : (canonicalFrame hΦ).relActBox (modelAtom hM₁ 0 {.var 0})
      (modelAtom hM₂ 1 {.var 0}) := hXeq ▸
    (canonicalFrame_relActBox hΦ _ _).mpr
      (modelAtom_consistent_diaOp hM₂ hΦ fun hy ↦
        (M₂.satisfies_actDia 0 _).mpr ⟨1, by simp [M₂], hy⟩)
  have heq := hpA3 _ _ _ hr1 hr2
  have hmem : Formula.var 0 ∈ (modelAtom hM₁ 1 ({.var 0} : Set (Formula Unit Unit))).1 :=
    ⟨subset_negClosure (Set.mem_singleton _), by simp [M₁]⟩
  rw [heq] at hmem
  have hm2 := hmem.2; simp [M₂] at hm2

private def valInvariant (φ : Formula Unit Unit) : Prop :=
  ∀ (V₁ V₂ : ℕ → Set ℕ) (w : ℕ),
    ({ toQuasiFrame := natChainFrame Unit Unit, val := V₁ } :
        QuasiModel Unit Unit ℕ).Satisfies w φ ↔
      ({ toQuasiFrame := natChainFrame Unit Unit, val := V₂ } :
        QuasiModel Unit Unit ℕ).Satisfies w φ

private theorem valInvariant_bot : valInvariant .bot := fun _ _ _ ↦ by simp
private theorem valInvariant_neg {φ : Formula Unit Unit} (h : valInvariant φ) :
    valInvariant (.neg φ) := fun V₁ V₂ w ↦ by simp [h V₁ V₂ w]
private theorem valInvariant_histBox {φ : Formula Unit Unit} (h : valInvariant φ) :
    valInvariant (.histBox φ) := fun V₁ V₂ w ↦ by
  simp only [QuasiModel.satisfies_histBox, natChainFrame_relHist]
  exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ h V₁ V₂ v

private def pastArgInv : Formula Unit Unit → Prop
  | .var _ | .expWitness _ | .actWitness _ _ => True
  | .neg ψ | .box ψ | .actBox ψ => pastArgInv ψ
  | .imp ψ χ => pastArgInv ψ ∧ pastArgInv χ
  | .pastBox ψ | .histBox ψ => valInvariant ψ ∧ pastArgInv ψ

private theorem pastArgInv_subformulas {ψ φ : Formula Unit Unit}
    (hψ : pastArgInv ψ) (hφ : φ ∈ ψ.subformulas) : pastArgInv φ := by
  induction ψ with
  | var _ | expWitness _ | actWitness _ _ =>
    simp only [Formula.subformulas_var, Formula.subformulas_expWitness,
      Formula.subformulas_actWitness, List.mem_singleton] at hφ
    subst hφ; trivial
  | neg _ ih | box _ ih | actBox _ ih =>
    simp only [Formula.subformulas_neg, Formula.subformulas_box, Formula.subformulas_actBox,
      List.mem_cons] at hφ
    exact hφ.elim (fun h ↦ h ▸ hψ) (ih hψ)
  | pastBox _ ih | histBox _ ih =>
    simp only [Formula.subformulas_pastBox, Formula.subformulas_histBox, List.mem_cons] at hφ
    exact hφ.elim (fun h ↦ h ▸ hψ) (ih hψ.2)
  | imp _ _ ih₁ ih₂ =>
    simp only [Formula.subformulas_imp, List.mem_cons, List.mem_append] at hφ
    rcases hφ with rfl | hm
    · exact hψ
    · exact hm.elim (ih₁ hψ.1) (ih₂ hψ.2)

/-- On $\Phi = \{p_0\}$ over singleton action and agent types, `canonicalFrame` violates past
linearity of $R_{\blacksquare}$ (`pA12`). -/
theorem canonicalFrame_not_pA12 :
    let hΦ : ({.var 0} : Set (Formula Unit Unit)).Finite := Set.finite_singleton _
    ¬ ∀ w u v, (canonicalFrame hΦ).relPastBox w u →
        (canonicalFrame hΦ).relPastBox w v → u = v := by
  intro hΦ hpA12
  let V₁ : ℕ → Set ℕ := fun k ↦ if k = 0 then {0} else ∅
  let V₂ : ℕ → Set ℕ := fun _ ↦ ∅
  let M₁ : QuasiModel Unit Unit ℕ := { toQuasiFrame := natChainFrame Unit Unit, val := V₁ }
  let M₂ : QuasiModel Unit Unit ℕ := { toQuasiFrame := natChainFrame Unit Unit, val := V₂ }
  have hM₁ : M₁.IsTLAEModel := M₁.isTLAEModel_iff.mpr (natChainFrame_isTLAEFrame Unit Unit)
  have hM₂ : M₂.IsTLAEModel := M₂.isTLAEModel_iff.mpr (natChainFrame_isTLAEFrame Unit Unit)
  have hagree : ∀ (φ : Formula Unit Unit), pastArgInv φ → ∀ w ≥ 1,
      (M₁.Satisfies w φ ↔ M₂.Satisfies w φ) := by
    intro φ hinv
    induction φ with
    | var k =>
      intro w hw; have hne : w ≠ 0 := by omega
      simp [M₁, M₂, V₁, V₂, hne]
    | expWitness _ | actWitness _ _ => intro w _; simp [M₁, M₂]
    | neg _ ih => intro w hw; simp [ih hinv w hw]
    | imp _ _ ih₁ ih₂ => intro w hw; simp [ih₁ hinv.1 w hw, ih₂ hinv.2 w hw]
    | box _ ih =>
      intro w _; simp only [QuasiModel.satisfies_box, M₁, M₂, natChainFrame_relBox]
      exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ ih hinv v (by omega)
    | actBox _ ih =>
      intro w _; simp only [QuasiModel.satisfies_actBox, M₁, M₂, natChainFrame_relActBox]
      exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ ih hinv v (by omega)
    | pastBox _ _ =>
      intro w _; simp only [QuasiModel.satisfies_pastBox, M₁, M₂, natChainFrame_relPastBox]
      exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ hinv.1 V₁ V₂ v
    | histBox _ _ =>
      intro w _; simp only [QuasiModel.satisfies_histBox, M₁, M₂, natChainFrame_relHist]
      exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ hinv.1 V₁ V₂ v
  have hpai : ∀ φ ∈ negClosure ({.var 0} : Set (Formula Unit Unit)), pastArgInv φ :=
    negClosure_singleton_inv
      (fun ψ h ↦ by rw [Formula.dia_def] at h; nomatch h) trivial pastArgInv_subformulas
      ⟨fun _ _ ↦ trivial, fun _ ↦ trivial⟩
      ⟨⟨valInvariant_bot, by simp [Formula.bot_def, pastArgInv]⟩,
        by
          rw [Formula.histDia_def]
          exact ⟨valInvariant_neg (valInvariant_histBox valInvariant_bot),
            valInvariant_bot, by simp [Formula.bot_def, pastArgInv]⟩⟩
      (fun h ↦ ⟨h, valInvariant_histBox h.1, h⟩)
      (fun h ↦ by
        rw [Formula.pastDia_def, Formula.pastDia_def, Formula.histDia_def]
        exact ⟨h, valInvariant_neg (valInvariant_neg (valInvariant_histBox h.1)), h⟩)
      (fun _ ↦ Iff.rfl)
  have hXeq : modelAtom hM₁ 1 {.var 0} = modelAtom hM₂ 1 {.var 0} :=
    modelAtom_eq_of_agree hM₁ hM₂ fun φ hφ ↦ hagree φ (hpai φ hφ) 1 (le_refl 1)
  have hr1 : (canonicalFrame hΦ).relPastBox (modelAtom hM₁ 1 {.var 0})
      (modelAtom hM₁ 0 {.var 0}) :=
    (canonicalFrame_relPastBox hΦ _ _).mpr
      (modelAtom_consistent_diaOp hM₁ hΦ fun hy ↦
        (M₁.satisfies_pastDia 1 _).mpr ⟨0, (natChainFrame_relPastBox Unit Unit 1 0).mpr rfl, hy⟩)
  have hr2 : (canonicalFrame hΦ).relPastBox (modelAtom hM₁ 1 {.var 0})
      (modelAtom hM₂ 0 {.var 0}) := hXeq ▸
    (canonicalFrame_relPastBox hΦ _ _).mpr
      (modelAtom_consistent_diaOp hM₂ hΦ fun hy ↦
        (M₂.satisfies_pastDia 1 _).mpr ⟨0, (natChainFrame_relPastBox Unit Unit 1 0).mpr rfl, hy⟩)
  have heq := hpA12 _ _ _ hr1 hr2
  have hmem : Formula.var 0 ∈ (modelAtom hM₁ 0 ({.var 0} : Set (Formula Unit Unit))).1 :=
    ⟨subset_negClosure (Set.mem_singleton _), by simp [M₁, V₁]⟩
  rw [heq] at hmem
  have hm2 := hmem.2; simp [M₂, V₂] at hm2

private def twoStepModel (actFor : Fin 2 → Set (Fin 2)) : QuasiModel Unit (Fin 2) (Fin 2) where
  actSet α _ := actFor α
  expSet _ := ∅
  relBox i j := i = 0 ∧ j = 1
  relActBox i j := i = 0 ∧ j = 1
  relPastBox i j := i = 1 ∧ j = 0
  relHist := Relation.TransGen fun i j : Fin 2 ↦ i = 1 ∧ j = 0
  val _ := ∅

private theorem twoStep_no_relHist_zero {v : Fin 2}
    (hv : Relation.TransGen (fun i j : Fin 2 ↦ i = 1 ∧ j = 0) 0 v) : False := by
  induction hv with
  | single h1 => exact Fin.zero_ne_one h1.1
  | tail _ _ ih => exact ih

private theorem twoStepModel_isTLAEModel (actFor : Fin 2 → Set (Fin 2)) :
    (twoStepModel actFor).IsTLAEModel := by
  rw [QuasiModel.isTLAEModel_iff]
  refine
    { pA3 := fun _ _ _ hu hv ↦ hu.2.trans hv.2.symm
      pA4 := fun _ _ h ↦ h
      pA5 := fun w l hne _ hall ↦ ?_
      pA6 := by rintro _ _ ⟨_, _, hv⟩; exact False.elim hv
      pA10_11 := fun _ _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
      pA12 := fun _ _ _ hu hv ↦ hu.2.trans hv.2.symm
      pA9_14 := fun _ _ ↦ Iff.rfl
      pA13 := fun w ↦ ?_ }
  · obtain ⟨u, hwu, _⟩ := hall (l.head hne) (List.head_mem hne)
    refine ⟨u, hwu, fun p hp ↦ ?_⟩
    obtain ⟨u', hwu', hu'⟩ := hall p hp
    rwa [hwu.2.trans hwu'.2.symm]
  · rcases w with ⟨_ | _ | n, hn⟩
    · exact Or.inl fun _ hv ↦ twoStep_no_relHist_zero hv
    · exact Or.inr ⟨0, .single ⟨rfl, rfl⟩, fun _ hz ↦ twoStep_no_relHist_zero hz⟩
    · omega

private def exclFormula : Formula Unit (Fin 2) :=
  .or (.neg (.actWitness 0 ())) (.neg (.actWitness 1 ()))

private def futureModalIsExcl : Formula Unit (Fin 2) → Prop
  | .var _ | .expWitness _ | .actWitness _ _ => True
  | .neg φ | .pastBox φ | .histBox φ => futureModalIsExcl φ
  | .imp φ ψ => futureModalIsExcl φ ∧ futureModalIsExcl ψ
  | .box φ => φ = exclFormula ∧ futureModalIsExcl φ
  | .actBox _ => False

private theorem futureModalIsExcl_subformulas {ψ φ : Formula Unit (Fin 2)}
    (hψ : futureModalIsExcl ψ) (hφ : φ ∈ ψ.subformulas) : futureModalIsExcl φ := by
  induction ψ with
  | var _ | expWitness _ | actWitness _ _ =>
    simp only [Formula.subformulas_var, Formula.subformulas_expWitness,
      Formula.subformulas_actWitness, List.mem_singleton] at hφ
    subst hφ; trivial
  | actBox _ _ => exact False.elim hψ
  | box _ ih =>
    simp only [Formula.subformulas_box, List.mem_cons] at hφ
    exact hφ.elim (fun h ↦ h ▸ hψ) (ih hψ.2)
  | neg _ ih | pastBox _ ih | histBox _ ih =>
    simp only [Formula.subformulas_neg, Formula.subformulas_pastBox, Formula.subformulas_histBox,
      List.mem_cons] at hφ
    exact hφ.elim (fun h ↦ h ▸ hψ) (ih hψ)
  | imp _ _ ih₁ ih₂ =>
    simp only [Formula.subformulas_imp, List.mem_cons, List.mem_append] at hφ
    rcases hφ with rfl | hm
    · exact hψ
    · exact hm.elim (ih₁ hψ.1) (ih₂ hψ.2)

/-- On $\Phi = \{\Box(\neg \mathfrak{d}^{0}_{()} \lor \neg \mathfrak{d}^{1}_{()})\}$ over two
agents, `canonicalFrame` violates independence of agents (`pA5`). -/
theorem canonicalFrame_not_pA5 :
    let Φ₁ : Set (Formula Unit (Fin 2)) :=
      {.box (.or (.neg (.actWitness 0 ())) (.neg (.actWitness 1 ())))}
    let hΦ₁ : Φ₁.Finite := Set.finite_singleton _
    ¬ ∀ (w : AtomicSet Φ₁) (l : List (Fin 2 × ActionType Unit)),
        l ≠ [] →
        (l.map Prod.fst).Nodup →
        (∀ p ∈ l, ∃ u, (canonicalFrame hΦ₁).relBox w u ∧
          u ∈ (canonicalFrame hΦ₁).actTypeSet p.1 p.2) →
        ∃ v, (canonicalFrame hΦ₁).relBox w v ∧
          ∀ p ∈ l, v ∈ (canonicalFrame hΦ₁).actTypeSet p.1 p.2 := by
  intro Φ₁ hΦ₁ hpA5
  let M₁ := twoStepModel fun α ↦ if α = 0 then {1} else ∅
  let M₂ := twoStepModel fun α ↦ if α = 1 then {1} else ∅
  have hM₁ : M₁.IsTLAEModel := twoStepModel_isTLAEModel _
  have hM₂ : M₂.IsTLAEModel := twoStepModel_isTLAEModel _
  have hfme : ∀ φ ∈ negClosure Φ₁, futureModalIsExcl φ :=
    negClosure_singleton_inv
      (fun ψ h ↦ by rw [Formula.dia_def] at h; nomatch h)
      ⟨rfl, by simp [Formula.or_def, futureModalIsExcl]⟩
      futureModalIsExcl_subformulas ⟨fun _ _ ↦ trivial, fun _ ↦ trivial⟩
      ⟨by simp [Formula.bot_def, futureModalIsExcl],
        by simp [Formula.histDia_def, Formula.bot_def, futureModalIsExcl]⟩
      (fun h ↦ ⟨h, h⟩)
      (fun h ↦ by
        simp only [Formula.pastDia_def, Formula.histDia_def, futureModalIsExcl] at h ⊢
        exact ⟨h, h⟩)
      (fun _ ↦ Iff.rfl)
  have hXeq : modelAtom hM₁ 0 Φ₁ = modelAtom hM₂ 0 Φ₁ := by
    refine modelAtom_eq_of_agree hM₁ hM₂ fun φ hφ ↦ ?_
    have hfm := hfme φ hφ; clear hφ
    induction φ with
    | var _ | expWitness _ | pastBox _ _ => simp [M₁, M₂, twoStepModel]
    | actWitness α _ =>
      rcases α with ⟨_ | _ | n, hn⟩
      · simp [M₁, M₂, twoStepModel]
      · simp [M₁, M₂, twoStepModel]
      · omega
    | neg _ ih => simp [ih hfm]
    | imp _ _ ih₁ ih₂ => simp [ih₁ hfm.1, ih₂ hfm.2]
    | actBox _ _ => exact False.elim hfm
    | histBox _ _ =>
      simp only [QuasiModel.satisfies_histBox]
      exact ⟨fun _ _ hv ↦ False.elim (twoStep_no_relHist_zero hv),
        fun _ _ hv ↦ False.elim (twoStep_no_relHist_zero hv)⟩
    | box _ _ =>
      rcases hfm with ⟨rfl, _⟩
      have hs1 : M₁.Satisfies 0 (.box exclFormula) := by
        dsimp only [exclFormula]; simp [M₁, twoStepModel]
      have hs2 : M₂.Satisfies 0 (.box exclFormula) := by
        dsimp only [exclFormula]; simp [M₂, twoStepModel]
      simp [hs1, hs2]
  let X := modelAtom hM₁ 0 Φ₁
  let Y₁ := modelAtom hM₁ 1 Φ₁
  let Y₂ := modelAtom hM₂ 1 Φ₁
  have hr1 : (canonicalFrame hΦ₁).relBox X Y₁ :=
    (canonicalFrame_relBox hΦ₁ _ _).mpr
      (modelAtom_consistent_diaOp hM₁ hΦ₁ fun hy ↦
        (M₁.satisfies_dia 0 _).mpr ⟨1, ⟨rfl, rfl⟩, hy⟩)
  have hr2 : (canonicalFrame hΦ₁).relBox X Y₂ := by
    change (canonicalFrame hΦ₁).relBox (modelAtom hM₁ 0 Φ₁) Y₂; rw [hXeq]
    exact (canonicalFrame_relBox hΦ₁ _ _).mpr
      (modelAtom_consistent_diaOp hM₂ hΦ₁ fun hy ↦
        (M₂.satisfies_dia 0 _).mpr ⟨1, ⟨rfl, rfl⟩, hy⟩)
  have hy1 : Y₁ ∈ (canonicalFrame hΦ₁).actTypeSet 0 (.atom ()) := by
    simp only [QuasiFrame.actTypeSet_atom, canonicalFrame_actSet, Set.mem_ofPred_eq]
    exact ⟨actWitness_mem_negClosure Φ₁ 0 (), by simp [M₁, twoStepModel]⟩
  have hy2 : Y₂ ∈ (canonicalFrame hΦ₁).actTypeSet 1 (.atom ()) := by
    simp only [QuasiFrame.actTypeSet_atom, canonicalFrame_actSet, Set.mem_ofPred_eq]
    exact ⟨actWitness_mem_negClosure Φ₁ 1 (), by simp [M₂, twoStepModel]⟩
  let l : List (Fin 2 × ActionType Unit) := [(0, .atom ()), (1, .atom ())]
  obtain ⟨Z, hXZ, hZall⟩ := hpA5 X l (by simp [l]) (by decide) fun p hp ↦ by
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨Y₁, hr1, hy1⟩
    · rcases List.mem_singleton.mp hp' with rfl; exact ⟨Y₂, hr2, hy2⟩
  have hZ0 : Z ∈ (canonicalFrame hΦ₁).actSet 0 () := by
    simpa using hZall (0, .atom ()) (by simp [l])
  have hZ1 : Z ∈ (canonicalFrame hΦ₁).actSet 1 () := by
    simpa using hZall (1, .atom ()) (by simp [l])
  have hbox_mem : Formula.box exclFormula ∈ X.1 :=
    ⟨subset_negClosure (Set.mem_singleton _),
      by dsimp only [exclFormula]; simp [M₁, twoStepModel]⟩
  have hsatBox := (canonicalModel_truth_lemma hΦ₁ X
    (subset_negClosure (Set.mem_singleton _))).mpr hbox_mem
  rw [QuasiModel.satisfies_box, canonicalModel_toQuasiFrame] at hsatBox
  have hsatZ := hsatBox Z hXZ
  simp only [QuasiModel.satisfies_or, QuasiModel.satisfies_neg,
    QuasiModel.satisfies_actWitness, canonicalModel_toQuasiFrame] at hsatZ
  exact hsatZ.elim (fun h ↦ h hZ0) (fun h ↦ h hZ1)

/-- Over $\Phi = \{p_0\}$ and singleton action and agent types, the raw filtration canonical
model $\mathfrak{M}(\Phi)$ is not an $\mathcal{L}_{\mathsf{TLAE}}$-model, refuting Lemma 4 as
stated without tree unraveling. -/
theorem canonicalModel_not_isTLAEModel :
    let hΦ : ({.var 0} : Set (Formula Unit Unit)).Finite := Set.finite_singleton _
    ¬ (canonicalModel hΦ).IsTLAEModel := by
  intro hΦ hM
  have hpA3 := ((canonicalModel hΦ).isTLAEModel_iff.mp hM).pA3
  rw [canonicalModel_toQuasiFrame] at hpA3
  exact canonicalFrame_not_pA3 hpA3

end RawCanonicalCounterexamples

end Papers.arxiv_2209_02287
