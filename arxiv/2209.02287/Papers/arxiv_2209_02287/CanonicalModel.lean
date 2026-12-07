module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kees van Berkel, Tim S. Lyon, Matteo
   Pascucci, "A logical analysis of instrumentality judgments: means-end relations in the
   context of experience and expectations", arXiv:2209.02287 (v2),
   https://arxiv.org/abs/2209.02287.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02287.Closure
public import Papers.arxiv_2209_02287.SyntacticInstrumentality

/-!
# Non-Compactness and Raw Filtration Canonical Model over $At(\Phi)$

Formalizes the failure of compactness of $\mathcal{L}_{\mathsf{TLAE}}$, the raw filtration
canonical frame and model $\mathfrak{M}(\Phi)$ over $At(\Phi)$, the one-step and historical
existence lemmas, the filtration truth lemma, and the five frame conditions (`pA4`, `pA6`,
`pA10_11`, `pA9_14`, and `pA13`) that hold unconditionally on the raw filtration canonical frame
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_02287.noncompactSet`: infinite set
  $\{\blacksquare^n p_0 : n \in \mathbb{N}\} \cup \{\neg \mathsf{H} p_0\}$.
* `Papers.arxiv_2209_02287.no_tlaeModel_satisfies_noncompactSet` and
  `Papers.arxiv_2209_02287.finite_subset_noncompactSet_satisfiable`: semantic non-compactness of
  $\mathcal{L}_{\mathsf{TLAE}}$.
* `Papers.arxiv_2209_02287.canonicalFrame` and `Papers.arxiv_2209_02287.canonicalModel`: raw
  filtration canonical quasi-frame and quasi-model $\mathfrak{M}(\Phi)$ over $At(\Phi)$.
* `Papers.arxiv_2209_02287.canonicalModel_dia_mem_iff`,
  `Papers.arxiv_2209_02287.canonicalModel_actDia_mem_iff`,
  `Papers.arxiv_2209_02287.canonicalModel_pastDia_mem_iff`, and
  `Papers.arxiv_2209_02287.canonicalModel_histDia_mem_iff`: modal existence lemmas on
  $\mathfrak{M}(\Phi)$.
* `Papers.arxiv_2209_02287.canonicalModel_truth_lemma`: filtration truth lemma on
  $\mathfrak{M}(\Phi)$ for all formulae in $\neg Cl(\Phi)$.
* `Papers.arxiv_2209_02287.canonicalFrame_pA4`,
  `Papers.arxiv_2209_02287.canonicalFrame_pA6`,
  `Papers.arxiv_2209_02287.canonicalFrame_pA10_11`,
  `Papers.arxiv_2209_02287.canonicalFrame_pA9_14`, and
  `Papers.arxiv_2209_02287.canonicalFrame_pA13`: frame conditions valid on `canonicalFrame`.

## Source correspondence

* Section 4, opening paragraph (`Resubmission2022.tex`, lines 1006–1008): non-compactness witness
  `noncompactSet`, `no_tlaeModel_satisfies_noncompactSet`, and
  `finite_subset_noncompactSet_satisfiable`.
* Section 4, Definition 11 (, lines 1107–1147): `canonicalFrame` and
  `canonicalModel`.
* Section 4, Lemma 3 (, lines 1150–1163):
  `canonicalModel_dia_mem_iff`, `canonicalModel_actDia_mem_iff`,
  `canonicalModel_pastDia_mem_iff`, and `canonicalModel_histDia_mem_iff`.
* Section 4, Lemma 4 (, lines 1172–1200, valid clauses):
  `canonicalFrame_pA4`, `canonicalFrame_pA6`, `canonicalFrame_pA10_11`, `canonicalFrame_pA9_14`,
  and `canonicalFrame_pA13`.
* Section 4, Lemma 5 (, lines 1203–1208): `canonicalModel_truth_lemma`.

## Formalization Notes

* Section 4, Lemma 4 asserts that the raw filtration
  model $\mathfrak{M}(\Sigma)$ over $At(\Sigma)$ is already an
  $\mathcal{L}_{\mathsf{TLAE}}$-model. While `pA4`, `pA6`, `pA10_11`, `pA9_14`, and `pA13` hold
  unconditionally on `canonicalFrame` (proved here), `pA3`, `pA12`, and `pA5` fail on
  `canonicalFrame` (refuted in `FiltrationCounterexamples.lean` and repaired via seed
  augmentation and tree unraveling in `TreeModel.lean`). In addition, `canonicalFrame_pA6` relies
  on the recursive closure of $Cl(\Sigma)$ established in `Closure.lean` so that
  $\neg \mathfrak{e}^\alpha \in \neg Cl(\Sigma)$ for every agent $\alpha$.
-/

public section

namespace Papers.arxiv_2209_02287

universe u v w

/-! ## Non-Compactness of $\mathcal{L}_{\mathsf{TLAE}}$ -/

section NonCompactness

variable {Act : Type u} {Agent : Type v} {W : Type w}

/-- Infinite set $\Sigma = \{\blacksquare^n p_0 : n \in \mathbb{N}\} \cup \{\neg \mathsf{H} p_0\}$
witnessing semantic non-compactness of $\mathcal{L}_{\mathsf{TLAE}}$. -/
def noncompactSet (Act : Type u) (Agent : Type v) : Set (Formula Act Agent) :=
  {ψ | ∃ n : ℕ, ψ = .pastBoxIter n (.var 0)} ∪ {.neg (.histBox (.var 0))}

/-- Definitional equation for `noncompactSet`. -/
theorem noncompactSet_def (Act : Type u) (Agent : Type v) :
    noncompactSet Act Agent =
      {ψ | ∃ n : ℕ, ψ = .pastBoxIter n (.var 0)} ∪ {.neg (.histBox (.var 0))} :=
  noncompactSet.eq_1 Act Agent

/-- Membership characterization for `noncompactSet`. -/
@[simp] theorem mem_noncompactSet_iff (Act : Type u) (Agent : Type v)
    (ψ : Formula Act Agent) :
    ψ ∈ noncompactSet Act Agent ↔
      (∃ n : ℕ, ψ = .pastBoxIter n (.var 0)) ∨ ψ = .neg (.histBox (.var 0)) := by
  rw [noncompactSet_def, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]

private theorem exists_relPastIter_of_transGen (F : QuasiFrame Act Agent W) {x y : W}
    (h : Relation.TransGen F.relPastBox x y) : ∃ n : ℕ, F.relPastIter n x y := by
  induction h with
  | single h1 => exact ⟨1, (F.relPastIter_succ 0 x _).mpr ⟨_, h1, by simp⟩⟩
  | tail _ hbc ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, (F.relPastIter_add n 1 x _).mpr
      ⟨_, hn, (F.relPastIter_succ 0 _ _).mpr ⟨_, hbc, by simp⟩⟩⟩

/-- No $\mathcal{L}_{\mathsf{TLAE}}$-model satisfies every formula of `noncompactSet` at a common
world. -/
theorem no_tlaeModel_satisfies_noncompactSet (M : QuasiModel Act Agent W)
    (hM : M.IsTLAEModel) (w : W) :
    ¬ ∀ ψ ∈ noncompactSet Act Agent, M.Satisfies w ψ := by
  intro hall
  have hneg := hall (.neg (.histBox (.var 0)))
    ((mem_noncompactSet_iff Act Agent _).mpr (Or.inr rfl))
  simp only [QuasiModel.satisfies_neg, QuasiModel.satisfies_histBox, not_forall] at hneg
  rcases hneg with ⟨v, hwv, hnv⟩
  obtain ⟨n, hiter⟩ := exists_relPastIter_of_transGen M.toQuasiFrame
    (((M.isTLAEModel_iff.mp hM).pA9_14 w v).mp hwv)
  exact hnv ((M.satisfies_pastBoxIter_iff w n (.var 0)).mp
    (hall (.pastBoxIter n (.var 0))
      ((mem_noncompactSet_iff Act Agent _).mpr (Or.inl ⟨n, rfl⟩))) v hiter)

private def pastBoxPrefixLen : Formula Act Agent → ℕ
  | .pastBox θ => pastBoxPrefixLen θ + 1
  | _ => 0

private theorem pastBoxPrefixLen_pastBoxIter_var0 (n : ℕ) :
    pastBoxPrefixLen (Formula.pastBoxIter n (.var 0 : Formula Act Agent)) = n := by
  induction n with | zero => simp [pastBoxPrefixLen] | succ n ih => simp [pastBoxPrefixLen, ih]

private theorem le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hm
    · exact Nat.le_max_left x _
    · exact le_trans (ih hm) (Nat.le_max_right y _)

private theorem natChain_relPastIter_eq (n : ℕ) {a b : ℕ}
    (h : (natChainFrame Act Agent).relPastIter n a b) : a = b + n := by
  induction n generalizing a with
  | zero => simpa using h
  | succ n ih =>
    rcases ((natChainFrame Act Agent).relPastIter_succ n a b).mp h with ⟨u, hau, hub⟩
    simp only [natChainFrame_relPastBox] at hau
    have := ih hub; omega

/-- Every finite subset of `noncompactSet` is satisfiable in an
$\mathcal{L}_{\mathsf{TLAE}}$-model over $\mathbb{N}$. -/
theorem finite_subset_noncompactSet_satisfiable {Φ : Set (Formula Act Agent)}
    (hsub : Φ ⊆ noncompactSet Act Agent) (hΦ : Φ.Finite) :
    ∃ M : QuasiModel Act Agent ℕ, M.IsTLAEModel ∧ ∃ w : ℕ, ∀ ψ ∈ Φ, M.Satisfies w ψ := by
  classical
  let N : ℕ := (hΦ.toFinset.toList.map pastBoxPrefixLen).foldr max 0
  let M : QuasiModel Act Agent ℕ :=
    { toQuasiFrame := natChainFrame Act Agent
      val := fun k ↦ if k = 0 then {m : ℕ | 1 ≤ m} else ∅ }
  refine ⟨M, M.isTLAEModel_iff.mpr (natChainFrame_isTLAEFrame Act Agent), N + 1, fun ψ hψ ↦ ?_⟩
  rcases (mem_noncompactSet_iff Act Agent ψ).mp (hsub hψ) with ⟨n, rfl⟩ | rfl
  · rw [M.satisfies_pastBoxIter_iff]
    intro v hv
    have hnN : n ≤ N := le_foldr_max (by
      simpa [pastBoxPrefixLen_pastBoxIter_var0] using
        List.mem_map_of_mem (f := pastBoxPrefixLen)
          (Finset.mem_toList.mpr (hΦ.mem_toFinset.mpr hψ)))
    have hveq : N + 1 = v + n := natChain_relPastIter_eq n hv
    rw [QuasiModel.satisfies_var]
    simp only [M, ↓reduceIte, Set.mem_ofPred_eq]
    omega
  · simp only [QuasiModel.satisfies_neg, QuasiModel.satisfies_histBox, not_forall]
    refine ⟨0, ?_, by simp [M]⟩
    simp only [M, natChainFrame_relHist]
    induction N with | zero => exact .single rfl | succ k ih => exact .head rfl ih

end NonCompactness

/-! ## Raw Filtration Canonical Model over $At(\Phi)$ -/

section CanonicalModel

variable {Act : Type u} {Agent : Type v}

/-- Raw filtration canonical quasi-frame over $At(\Phi)$ for a finite formula set $\Phi$. -/
noncomputable def canonicalFrame [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) : QuasiFrame Act Agent (AtomicSet Φ) where
  actSet α δ := {Y | .actWitness α δ ∈ Y.1}
  expSet α := {Y | .expWitness α ∈ Y.1}
  relBox Y Z := IsConsistentSet {Formula.and (atomicConj hΦ Y) (.dia (atomicConj hΦ Z))}
  relActBox Y Z := IsConsistentSet {Formula.and (atomicConj hΦ Y) (.actDia (atomicConj hΦ Z))}
  relPastBox Y Z := IsConsistentSet {Formula.and (atomicConj hΦ Y) (.pastDia (atomicConj hΦ Z))}
  relHist := Relation.TransGen fun Y Z ↦
    IsConsistentSet {Formula.and (atomicConj hΦ Y) (.pastDia (atomicConj hΦ Z))}

/-- Action-witness valuation on `canonicalFrame`. -/
@[simp] theorem canonicalFrame_actSet [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (α : Agent) (δ : Act) :
    (canonicalFrame hΦ).actSet α δ = {Y | .actWitness α δ ∈ Y.1} := by simp [canonicalFrame]

/-- Expectation-witness valuation on `canonicalFrame`. -/
@[simp] theorem canonicalFrame_expSet [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (α : Agent) :
    (canonicalFrame hΦ).expSet α = {Y | .expWitness α ∈ Y.1} := by simp [canonicalFrame]

/-- Accessibility relation $R_{\Box}$ on `canonicalFrame`. -/
@[simp] theorem canonicalFrame_relBox [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (Y Z : AtomicSet Φ) :
    (canonicalFrame hΦ).relBox Y Z ↔
      IsConsistentSet {Formula.and (atomicConj hΦ Y) (.dia (atomicConj hΦ Z))} := by
  simp [canonicalFrame]

/-- Actual-future accessibility relation $R_{[\mathsf{A}]}$ on `canonicalFrame`. -/
@[simp] theorem canonicalFrame_relActBox [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite) (Y Z : AtomicSet Φ) :
    (canonicalFrame hΦ).relActBox Y Z ↔
      IsConsistentSet {Formula.and (atomicConj hΦ Y) (.actDia (atomicConj hΦ Z))} := by
  simp [canonicalFrame]

/-- Immediate-past accessibility relation $R_{\blacksquare}$ on `canonicalFrame`. -/
@[simp] theorem canonicalFrame_relPastBox [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite) (Y Z : AtomicSet Φ) :
    (canonicalFrame hΦ).relPastBox Y Z ↔
      IsConsistentSet {Formula.and (atomicConj hΦ Y) (.pastDia (atomicConj hΦ Z))} := by
  simp [canonicalFrame]

/-- Historical-past accessibility relation $R_{\mathsf{H}}$ on `canonicalFrame`. -/
@[simp] theorem canonicalFrame_relHist [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (Y Z : AtomicSet Φ) :
    (canonicalFrame hΦ).relHist Y Z ↔
      Relation.TransGen (canonicalFrame hΦ).relPastBox Y Z := by simp [canonicalFrame]

/-- Raw filtration canonical quasi-model $\mathfrak{M}(\Phi)$ over $At(\Phi)$. -/
noncomputable def canonicalModel [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) : QuasiModel Act Agent (AtomicSet Φ) where
  toQuasiFrame := canonicalFrame hΦ
  val k := {Y | .var k ∈ Y.1}

/-- Underlying quasi-frame of `canonicalModel`. -/
@[simp] theorem canonicalModel_toQuasiFrame [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite) :
    (canonicalModel hΦ).toQuasiFrame = canonicalFrame hΦ := by simp [canonicalModel]

/-- Propositional valuation of `canonicalModel`. -/
@[simp] theorem canonicalModel_val [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (k : ℕ) :
    (canonicalModel hΦ).val k = {Y | .var k ∈ Y.1} := by simp [canonicalModel]

private theorem provable_atomicConj_translateAct_pair [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite) (Y : AtomicSet Φ) (α : Agent)
    (Δ : ActionType Act) :
    (Y ∈ (canonicalFrame hΦ).actTypeSet α Δ →
        Provable (.imp (atomicConj hΦ Y) (translateAct α Δ))) ∧
      (Y ∉ (canonicalFrame hΦ).actTypeSet α Δ →
        Provable (.imp (atomicConj hΦ Y) (.neg (translateAct α Δ)))) := by
  induction Δ with
  | atom δ =>
    simp only [QuasiFrame.actTypeSet_atom, canonicalFrame_actSet, Set.mem_ofPred_eq,
      translateAct_atom]
    refine ⟨provable_atomicConj_imp_mem hΦ Y, fun hnm ↦ ?_⟩
    have hsim := (atomicSet_mem_xor_simNeg Y (.actWitness α δ)
      (actWitness_mem_negClosure Φ α δ)).1.resolve_left hnm
    rw [simNeg_of_not_neg (by simp)] at hsim
    exact provable_atomicConj_imp_mem hΦ Y hsim
  | compl Δ ih =>
    simp only [QuasiFrame.actTypeSet_compl, Set.mem_sdiff, Set.mem_univ, true_and, not_not,
      translateAct_compl]
    exact ⟨ih.2, fun hm ↦ provable_imp_trans (ih.1 hm) (provable_dni _)⟩
  | union Δ Γ ihΔ ihΓ =>
    simp only [QuasiFrame.actTypeSet_union, Set.mem_union, not_or, translateAct_union]
    refine ⟨fun h ↦ h.elim (fun h1 ↦ provable_imp_trans (ihΔ.1 h1) (provable_or_inl _ _))
        (fun h2 ↦ provable_imp_trans (ihΓ.1 h2) (provable_or_inr _ _)), fun ⟨hn1, hn2⟩ ↦ ?_⟩
    exact provable_imp_trans (provable_and_intro (ihΔ.2 hn1) (ihΓ.2 hn2))
      (provable_taut fun b hn hi ↦ by
        simp only [Formula.and_def, Formula.or_def, hn, hi]
        cases b (translateAct α Δ) <;> cases b (translateAct α Γ) <;> rfl)

/-- Semantic membership $Y \in W_{t(\Delta^{\alpha})}$ in `canonicalFrame` implies
$\vdash \widehat{Y} \to t(\Delta^{\alpha})$. -/
theorem provable_atomicConj_imp_translateAct [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite) {Y : AtomicSet Φ} {α : Agent}
    {Δ : ActionType Act} (hY : Y ∈ (canonicalFrame hΦ).actTypeSet α Δ) :
    Provable (.imp (atomicConj hΦ Y) (translateAct α Δ)) :=
  (provable_atomicConj_translateAct_pair hΦ Y α Δ).1 hY

/-- Semantic non-membership $Y \notin W_{t(\Delta^{\alpha})}$ in `canonicalFrame` implies
$\vdash \widehat{Y} \to \neg t(\Delta^{\alpha})$. -/
theorem provable_atomicConj_imp_neg_translateAct [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite) {Y : AtomicSet Φ} {α : Agent}
    {Δ : ActionType Act} (hY : Y ∉ (canonicalFrame hΦ).actTypeSet α Δ) :
    Provable (.imp (atomicConj hΦ Y) (.neg (translateAct α Δ))) :=
  (provable_atomicConj_translateAct_pair hΦ Y α Δ).2 hY

/-! ## One-Step and Historical Existence Lemmas and Truth Lemma on $\mathfrak{M}(\Phi)$ -/

/-- A formula $\chi \in \neg Cl(\Phi)$ belongs to an atomic set $X$ iff
$\widehat{X} \land \chi$ is consistent. -/
theorem atomicSet_mem_iff_consistent_and [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite) (X : AtomicSet Φ) {χ : Formula Act Agent}
    (hχ : χ ∈ negClosure Φ) :
    χ ∈ X.1 ↔ IsConsistentSet ({Formula.and (atomicConj hΦ X) χ} : Set (Formula Act Agent)) := by
  rw [isConsistentSet_singleton_iff]
  refine ⟨fun hm hbot ↦ consistent_atomicConj hΦ X (provable_imp_trans
      (provable_and_intro (provable_id _) (provable_atomicConj_imp_mem hΦ X hm)) hbot),
    fun hcons ↦ ?_⟩
  by_contra hnm
  have hsim := (atomicSet_mem_xor_simNeg X χ hχ).1.resolve_left hnm
  exact hcons (provable_imp_trans
    (provable_and_intro (provable_and_right _ _)
      (provable_imp_trans (provable_and_left _ _) (provable_atomicConj_imp_mem hΦ X hsim)))
    (provable_and_simNeg_imp_bot χ))

private theorem consistent_and_congr_right {ξ ψ₁ ψ₂ : Formula Act Agent}
    (hiff : Provable (.iff ψ₁ ψ₂)) :
    IsConsistentSet ({Formula.and ξ ψ₁} : Set (Formula Act Agent)) ↔
      IsConsistentSet ({Formula.and ξ ψ₂} : Set (Formula Act Agent)) := by
  simp only [isConsistentSet_singleton_iff]
  exact ⟨fun h1 h2 ↦ h1 (provable_imp_trans (provable_and_intro (provable_and_left _ _)
      (provable_imp_trans (provable_and_right _ _) (provable_iff_mp hiff))) h2),
    fun h2 h1 ↦ h2 (provable_imp_trans (provable_and_intro (provable_and_left _ _)
      (provable_imp_trans (provable_and_right _ _) (provable_iff_mpr hiff))) h1)⟩

/-- Generic existence characterization for normal diamond operators over $At(\Phi)$:
$\widehat{X} \land \langle ? \rangle \psi$ is consistent iff some accessible $Y \in At(\Phi)$
contains $\psi$. -/
theorem consistent_atomicConj_and_diaOp_iff [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite)
    {diaOp : Formula Act Agent → Formula Act Agent}
    {rel : AtomicSet Φ → AtomicSet Φ → Prop}
    (himp_dia : ∀ {θ₁ θ₂}, Provable (.imp θ₁ θ₂) → Provable (.imp (diaOp θ₁) (diaOp θ₂)))
    (hdia_disjList : ∀ l, Provable (.imp (diaOp (.disjList l)) (.disjList (l.map diaOp))))
    (hrel : ∀ X Y, rel X Y ↔
      IsConsistentSet {Formula.and (atomicConj hΦ X) (diaOp (atomicConj hΦ Y))})
    (X : AtomicSet Φ) {ψ : Formula Act Agent} (hψ : ψ ∈ negClosure Φ) :
    IsConsistentSet ({Formula.and (atomicConj hΦ X) (diaOp ψ)} : Set (Formula Act Agent)) ↔
      ∃ Y : AtomicSet Φ, rel X Y ∧ ψ ∈ Y.1 := by
  classical
  rw [isConsistentSet_singleton_iff]
  refine ⟨fun hcons ↦ ?_, fun ⟨Y, hXY, hψY⟩ hbot ↦ ?_⟩
  · by_contra hno; push Not at hno
    let L := (allAtomicSets hΦ).filter fun Y ↦ @decide (ψ ∈ Y.1) (Classical.propDecidable _)
    have hiff := provable_iff_disjList_atomicConj hΦ hψ (mem_allAtomicSets hΦ)
    have hstep1 : Provable (.imp (diaOp ψ) (.disjList ((L.map (atomicConj hΦ)).map diaOp))) :=
      provable_imp_trans (himp_dia (provable_iff_mp hiff)) (hdia_disjList _)
    have hstep2 : Provable (.imp (.disjList ((L.map (atomicConj hΦ)).map diaOp))
        (.imp (atomicConj hΦ X) .bot)) := by
      rw [provable_disjList_imp_iff]
      intro ξ hξ
      rcases List.mem_map.mp hξ with ⟨ζ, hζ, rfl⟩
      rcases List.mem_map.mp hζ with ⟨Y, hYL, rfl⟩
      have hψY : ψ ∈ Y.1 :=
        @of_decide_eq_true (ψ ∈ Y.1) (Classical.propDecidable _) (List.mem_filter.mp hYL).2
      have hnrel : ¬ rel X Y := fun hr ↦ hno Y hr hψY
      rw [hrel, isConsistentSet_singleton_iff, not_not, provable_and_imp_iff] at hnrel
      exact provable_imp_swap hnrel
    exact hcons ((provable_and_imp_iff _ _ _).mpr
      (provable_imp_swap (provable_imp_trans hstep1 hstep2)))
  · rw [hrel, isConsistentSet_singleton_iff] at hXY
    exact hXY (provable_imp_trans (provable_and_intro (provable_and_left _ _)
      (provable_imp_trans (provable_and_right _ _)
        (himp_dia (provable_atomicConj_imp_mem hΦ Y hψY)))) hbot)

/-- Membership of a dualized diamond formula $\neg [?] \neg \phi$ in $\neg Cl(\Phi)$ implies
$\phi \in \neg Cl(\Phi)$. -/
theorem subformula_of_diaOp_mem_negClosure {Φ : Set (Formula Act Agent)}
    {boxOp : Formula Act Agent → Formula Act Agent} {φ : Formula Act Agent}
    (hsub : ∀ θ, θ ∈ (boxOp θ).subformulas)
    (hm : Formula.neg (boxOp (.neg φ)) ∈ negClosure Φ) : φ ∈ negClosure Φ :=
  subformulas_mem_negClosure hm (Formula.subformulas_trans (Formula.mem_subformulas_neg φ)
    (Formula.subformulas_trans (hsub (.neg φ)) (Formula.mem_subformulas_neg _)))

/-- Existence lemma for $\Diamond$ on the raw filtration canonical model. -/
theorem canonicalModel_dia_mem_iff [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (X : AtomicSet Φ) {φ : Formula Act Agent}
    (hφ : Formula.dia φ ∈ negClosure Φ) :
    Formula.dia φ ∈ X.1 ↔ ∃ Y : AtomicSet Φ, (canonicalFrame hΦ).relBox X Y ∧ φ ∈ Y.1 :=
  (atomicSet_mem_iff_consistent_and hΦ X hφ).trans
    (consistent_atomicConj_and_diaOp_iff hΦ provable_imp_dia provable_dia_disjList
      (canonicalFrame_relBox hΦ) X
      (subformula_of_diaOp_mem_negClosure Formula.mem_subformulas_box (Formula.dia_def φ ▸ hφ)))

/-- Existence lemma for $\langle \mathsf{A} \rangle$ on the raw filtration canonical model. -/
theorem canonicalModel_actDia_mem_iff [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (X : AtomicSet Φ) {φ : Formula Act Agent}
    (hφ : Formula.actDia φ ∈ negClosure Φ) :
    Formula.actDia φ ∈ X.1 ↔ ∃ Y : AtomicSet Φ, (canonicalFrame hΦ).relActBox X Y ∧ φ ∈ Y.1 :=
  (atomicSet_mem_iff_consistent_and hΦ X hφ).trans
    (consistent_atomicConj_and_diaOp_iff hΦ provable_imp_actDia provable_actDia_disjList
      (canonicalFrame_relActBox hΦ) X
      (subformula_of_diaOp_mem_negClosure Formula.mem_subformulas_actBox
        (Formula.actDia_def φ ▸ hφ)))

/-- Existence lemma for $\blacklozenge$ on the raw filtration canonical model. -/
theorem canonicalModel_pastDia_mem_iff [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (X : AtomicSet Φ) {φ : Formula Act Agent}
    (hφ : Formula.pastDia φ ∈ negClosure Φ) :
    Formula.pastDia φ ∈ X.1 ↔
      ∃ Y : AtomicSet Φ, (canonicalFrame hΦ).relPastBox X Y ∧ φ ∈ Y.1 :=
  (atomicSet_mem_iff_consistent_and hΦ X hφ).trans
    (consistent_atomicConj_and_diaOp_iff hΦ provable_imp_pastDia provable_pastDia_disjList
      (canonicalFrame_relPastBox hΦ) X
      (subformula_of_diaOp_mem_negClosure Formula.mem_subformulas_pastBox
        (Formula.pastDia_def φ ▸ hφ)))

private noncomputable def histReachDisj [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite) (X : AtomicSet Φ) : Formula Act Agent :=
  Formula.disjList (((allAtomicSets hΦ).filter fun Z ↦
    @decide ((canonicalFrame hΦ).relHist X Z) (Classical.propDecidable _)).map (atomicConj hΦ))

private theorem provable_atomicConj_imp_pastBox_histReachDisj [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite) (X U : AtomicSet Φ)
    (hU : ∀ V, (canonicalFrame hΦ).relPastBox U V → (canonicalFrame hΦ).relHist X V) :
    Provable (.imp (atomicConj hΦ U) (.pastBox (histReachDisj hΦ X))) := by
  classical
  let χ := histReachDisj hΦ X
  let all := allAtomicSets hΦ
  let comp := all.filter fun V ↦
    @decide (¬ (canonicalFrame hΦ).relPastBox U V) (Classical.propDecidable _)
  have hall_imp : Provable (.imp (.disjList (all.map (atomicConj hΦ)))
      (.imp (.neg χ) (.disjList (comp.map (atomicConj hΦ))))) := by
    rw [provable_disjList_imp_iff]
    intro ξ hξ
    rcases List.mem_map.mp hξ with ⟨V, hVall, rfl⟩
    by_cases hrel : (canonicalFrame hΦ).relPastBox U V
    · have hVreach : V ∈ all.filter fun Z ↦
          @decide ((canonicalFrame hΦ).relHist X Z) (Classical.propDecidable _) :=
        List.mem_filter.mpr ⟨hVall,
          @decide_eq_true ((canonicalFrame hΦ).relHist X V) (Classical.propDecidable _)
            (hU V hrel)⟩
      exact (provable_and_imp_iff _ _ _).mp (provable_imp_trans
        (provable_and_intro (provable_imp_trans (provable_and_left _ _)
          (provable_mem_imp_disjList (List.mem_map_of_mem (f := atomicConj hΦ) hVreach)))
          (provable_and_right _ _))
        (provable_imp_trans (provable_and_neg_imp_bot χ) (provable_bot_imp _)))
    · have hVcomp : V ∈ comp := List.mem_filter.mpr ⟨hVall,
        @decide_eq_true (¬ (canonicalFrame hΦ).relPastBox U V) (Classical.propDecidable _) hrel⟩
      exact provable_imp_trans
        (provable_mem_imp_disjList (List.mem_map_of_mem (f := atomicConj hΦ) hVcomp))
        (provable_imp_const _ _)
  have hneg_imp := Provable.mp (provable_disjList_atomicConj hΦ (mem_allAtomicSets hΦ)) hall_imp
  have hnb_pd : Provable (.imp (.neg (.pastBox χ)) (.pastDia (.neg χ))) := by
    rw [Formula.pastDia_def]; exact provable_contrapos (provable_pastBox_imp (provable_dne χ))
  have hcomp_bot : Provable (.imp (.disjList ((comp.map (atomicConj hΦ)).map .pastDia))
      (.imp (atomicConj hΦ U) .bot)) := by
    rw [provable_disjList_imp_iff]
    intro ξ hξ
    rcases List.mem_map.mp hξ with ⟨ζ, hζ, rfl⟩
    rcases List.mem_map.mp hζ with ⟨V, hVcomp, rfl⟩
    have hnrel : ¬ (canonicalFrame hΦ).relPastBox U V :=
      @of_decide_eq_true (¬ (canonicalFrame hΦ).relPastBox U V) (Classical.propDecidable _)
        (List.mem_filter.mp hVcomp).2
    rw [canonicalFrame_relPastBox, isConsistentSet_singleton_iff, not_not,
      provable_and_imp_iff] at hnrel
    exact provable_imp_swap hnrel
  have hcomb := provable_imp_trans hnb_pd
    (provable_imp_trans (provable_imp_trans (provable_imp_pastDia hneg_imp)
      (provable_pastDia_disjList _)) hcomp_bot)
  exact .mp hcomb (provable_taut fun b hn hi ↦ by
    simp only [Formula.bot_def, hn, hi]
    cases b (atomicConj hΦ U) <;> cases b (.pastBox χ) <;> cases b (.var 0) <;> rfl)

private theorem provable_atomicConj_imp_histBox_histReachDisj [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite) (X : AtomicSet Φ) :
    Provable (.imp (atomicConj hΦ X) (.histBox (histReachDisj hΦ X))) := by
  let χ := histReachDisj hΦ X
  have hind : Provable (.imp χ (.pastBox χ)) := by
    dsimp only [χ, histReachDisj]
    rw [provable_disjList_imp_iff]
    intro ξ hξ
    rcases List.mem_map.mp hξ with ⟨Z, hZ, rfl⟩
    have hXZ : (canonicalFrame hΦ).relHist X Z :=
      @of_decide_eq_true ((canonicalFrame hΦ).relHist X Z) (Classical.propDecidable _)
        (List.mem_filter.mp hZ).2
    exact provable_atomicConj_imp_pastBox_histReachDisj hΦ X Z fun _ hZV ↦ hXZ.tail hZV
  exact provable_imp_trans
    (provable_atomicConj_imp_pastBox_histReachDisj hΦ X X fun _ h ↦ .single h)
    (.mp (.necHist hind) (.ax (.a14 χ)))

/-- Existence lemma for the historical-past diamond $\mathsf{P}$ on the raw filtration canonical
model. -/
theorem canonicalModel_histDia_mem_iff [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (X : AtomicSet Φ) {φ : Formula Act Agent}
    (hφ : Formula.histDia φ ∈ negClosure Φ) :
    Formula.histDia φ ∈ X.1 ↔ ∃ Y : AtomicSet Φ, (canonicalFrame hΦ).relHist X Y ∧ φ ∈ Y.1 := by
  have hsub : φ ∈ negClosure Φ :=
    subformula_of_diaOp_mem_negClosure Formula.mem_subformulas_histBox
      (Formula.histDia_def φ ▸ hφ)
  refine ⟨fun hm ↦ ?_, fun ⟨Y, hXY, hφY⟩ ↦ ?_⟩
  · by_contra hno; push Not at hno
    have hχ_neg : Provable (.imp (histReachDisj hΦ X) (.neg φ)) := by
      rw [histReachDisj, provable_disjList_imp_iff]
      intro ξ hξ
      rcases List.mem_map.mp hξ with ⟨Z, hZ, rfl⟩
      have hXZ : (canonicalFrame hΦ).relHist X Z :=
        @of_decide_eq_true ((canonicalFrame hΦ).relHist X Z) (Classical.propDecidable _)
          (List.mem_filter.mp hZ).2
      have hsim := (atomicSet_mem_xor_simNeg Z φ hsub).1.resolve_left (hno Z hXZ)
      exact provable_imp_trans (provable_atomicConj_imp_mem hΦ Z hsim)
        (provable_iff_mp (provable_iff_simNeg_neg φ))
    have hhb := provable_imp_trans (provable_atomicConj_imp_histBox_histReachDisj hΦ X)
      (provable_histBox_imp hχ_neg)
    have hnhb : Provable (.imp (atomicConj hΦ X) (.neg (.histBox (.neg φ)))) :=
      Formula.histDia_def φ ▸ provable_atomicConj_imp_mem hΦ X hm
    exact consistent_atomicConj hΦ X (provable_imp_trans (provable_and_intro hhb hnhb)
      (provable_and_neg_imp_bot _))
  · rw [canonicalFrame_relHist] at hXY
    refine Relation.TransGen.head_induction_on hXY (fun h1 ↦ ?_) (fun h1 _ ih ↦ ?_)
    · exact (atomicSet_histDia_mem_iff _ hφ).mpr (Or.inl
        ((canonicalModel_pastDia_mem_iff hΦ _
          (pastDia_mem_negClosure_of_histDia hφ).1).mpr ⟨Y, h1, hφY⟩))
    · exact (atomicSet_histDia_mem_iff _ hφ).mpr (Or.inr
        ((canonicalModel_pastDia_mem_iff hΦ _
          (pastDia_mem_negClosure_of_histDia hφ).2).mpr ⟨_, h1, ih⟩))

private theorem canonicalFrame_boxOp_mem_iff [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite)
    {boxOp diaOp : Formula Act Agent → Formula Act Agent}
    {rel : AtomicSet Φ → AtomicSet Φ → Prop}
    (hnot_neg : ∀ θ ξ, boxOp θ ≠ .neg ξ)
    (hsub : ∀ θ, θ ∈ (boxOp θ).subformulas)
    (hneg_box_iff : ∀ θ, Provable (.iff (.neg (boxOp θ)) (diaOp (simNeg θ))))
    (himp_dia : ∀ {θ₁ θ₂}, Provable (.imp θ₁ θ₂) → Provable (.imp (diaOp θ₁) (diaOp θ₂)))
    (hdia_disjList : ∀ l, Provable (.imp (diaOp (.disjList l)) (.disjList (l.map diaOp))))
    (hrel : ∀ X Y, rel X Y ↔
      IsConsistentSet {Formula.and (atomicConj hΦ X) (diaOp (atomicConj hΦ Y))})
    (X : AtomicSet Φ) {θ : Formula Act Agent} (hθbox : boxOp θ ∈ negClosure Φ) :
    (∀ Y : AtomicSet Φ, rel X Y → θ ∈ Y.1) ↔ boxOp θ ∈ X.1 := by
  have hθ : θ ∈ negClosure Φ := subformulas_mem_negClosure hθbox (hsub θ)
  have hsimBox : simNeg (boxOp θ) = .neg (boxOp θ) := simNeg_of_not_neg (hnot_neg θ)
  have hneg_mem : .neg (boxOp θ) ∈ negClosure Φ := hsimBox ▸ simNeg_mem_negClosure hθbox
  rw [← not_iff_not]; push Not
  have h1 : boxOp θ ∉ X.1 ↔ .neg (boxOp θ) ∈ X.1 := by
    have hxor := atomicSet_mem_xor_simNeg X (boxOp θ) hθbox
    rw [hsimBox] at hxor
    exact ⟨fun hn ↦ hxor.1.resolve_left hn, fun hm hc ↦ hxor.2 ⟨hc, hm⟩⟩
  rw [h1, atomicSet_mem_iff_consistent_and hΦ X hneg_mem,
    consistent_and_congr_right (hneg_box_iff θ),
    consistent_atomicConj_and_diaOp_iff hΦ himp_dia hdia_disjList hrel X
      (simNeg_mem_negClosure hθ)]
  refine exists_congr fun Y ↦ and_congr_right fun _ ↦ ?_
  have hxorY := atomicSet_mem_xor_simNeg Y θ hθ
  exact ⟨fun hn ↦ hxorY.1.resolve_left hn, fun hm hc ↦ hxorY.2 ⟨hc, hm⟩⟩

/-- Truth lemma for the raw filtration canonical model $\mathfrak{M}(\Phi)$: for all
$Y \in At(\Phi)$ and $\psi \in \neg Cl(\Phi)$,
$\mathfrak{M}(\Phi), Y \models \psi \iff \psi \in Y$. -/
theorem canonicalModel_truth_lemma [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) (Y : AtomicSet Φ) {ψ : Formula Act Agent} (hψ : ψ ∈ negClosure Φ) :
    (canonicalModel hΦ).Satisfies Y ψ ↔ ψ ∈ Y.1 := by
  induction ψ generalizing Y with
  | var k | expWitness _ | actWitness _ _ => simp
  | neg θ ih =>
    simp only [QuasiModel.satisfies_neg,
      ih Y (subformulas_mem_negClosure hψ (Formula.mem_subformulas_neg θ)),
      atomicSet_neg_mem_iff Y hψ]
  | imp θ₁ θ₂ ih₁ ih₂ =>
    simp only [QuasiModel.satisfies_imp,
      ih₁ Y (subformulas_mem_negClosure hψ (Formula.mem_subformulas_imp_left θ₁ θ₂)),
      ih₂ Y (subformulas_mem_negClosure hψ (Formula.mem_subformulas_imp_right θ₁ θ₂)),
      atomicSet_imp_mem_iff Y hψ]
  | box θ ih =>
    simp only [QuasiModel.satisfies_box, canonicalModel_toQuasiFrame,
      ih _ (subformulas_mem_negClosure hψ (Formula.mem_subformulas_box θ))]
    exact canonicalFrame_boxOp_mem_iff hΦ (by simp) Formula.mem_subformulas_box
      provable_neg_box_iff_dia_simNeg provable_imp_dia provable_dia_disjList
      (canonicalFrame_relBox hΦ) Y hψ
  | actBox θ ih =>
    simp only [QuasiModel.satisfies_actBox, canonicalModel_toQuasiFrame,
      ih _ (subformulas_mem_negClosure hψ (Formula.mem_subformulas_actBox θ))]
    exact canonicalFrame_boxOp_mem_iff hΦ (by simp) Formula.mem_subformulas_actBox
      provable_neg_actBox_iff_actDia_simNeg provable_imp_actDia provable_actDia_disjList
      (canonicalFrame_relActBox hΦ) Y hψ
  | pastBox θ ih =>
    simp only [QuasiModel.satisfies_pastBox, canonicalModel_toQuasiFrame,
      ih _ (subformulas_mem_negClosure hψ (Formula.mem_subformulas_pastBox θ))]
    exact canonicalFrame_boxOp_mem_iff hΦ (by simp) Formula.mem_subformulas_pastBox
      provable_neg_pastBox_iff_pastDia_simNeg provable_imp_pastDia provable_pastDia_disjList
      (canonicalFrame_relPastBox hΦ) Y hψ
  | histBox θ ih =>
    simp only [QuasiModel.satisfies_histBox, canonicalModel_toQuasiFrame,
      ih _ (subformulas_mem_negClosure hψ (Formula.mem_subformulas_histBox θ))]
    obtain ⟨hpb1, hpb2⟩ := pastBox_mem_negClosure_of_histBox hψ
    have hpast1 : ∀ U : AtomicSet Φ,
        (∀ Z, (canonicalFrame hΦ).relPastBox U Z → θ ∈ Z.1) ↔ Formula.pastBox θ ∈ U.1 :=
      fun U ↦ canonicalFrame_boxOp_mem_iff hΦ (by simp) Formula.mem_subformulas_pastBox
        provable_neg_pastBox_iff_pastDia_simNeg provable_imp_pastDia provable_pastDia_disjList
        (canonicalFrame_relPastBox hΦ) U hpb1
    have hpast2 : ∀ U : AtomicSet Φ,
        (∀ Z, (canonicalFrame hΦ).relPastBox U Z → Formula.histBox θ ∈ Z.1) ↔
          Formula.pastBox (.histBox θ) ∈ U.1 :=
      fun U ↦ canonicalFrame_boxOp_mem_iff hΦ (by simp) Formula.mem_subformulas_pastBox
        provable_neg_pastBox_iff_pastDia_simNeg provable_imp_pastDia provable_pastDia_disjList
        (canonicalFrame_relPastBox hΦ) U hpb2
    refine ⟨fun hall ↦ ?_, fun hm Z hYZ ↦ ?_⟩
    · have hχ_θ : Provable (.imp (histReachDisj hΦ Y) θ) := by
        rw [histReachDisj, provable_disjList_imp_iff]
        intro ξ hξ
        rcases List.mem_map.mp hξ with ⟨Z, hZ, rfl⟩
        exact provable_atomicConj_imp_mem hΦ Z (hall Z
          (@of_decide_eq_true ((canonicalFrame hΦ).relHist Y Z) (Classical.propDecidable _)
            (List.mem_filter.mp hZ).2))
      exact atomicSet_mem_of_derivable Y _ hψ ((derivable_iff_provable_atomicConj_imp hΦ Y _).mpr
        (provable_imp_trans (provable_atomicConj_imp_histBox_histReachDisj hΦ Y)
          (provable_histBox_imp hχ_θ)))
    · rw [canonicalFrame_relHist] at hYZ
      exact Relation.TransGen.head_induction_on hYZ
        (fun h1 hmU ↦ (hpast1 _).mpr ((atomicSet_histBox_mem_iff _ hψ).mp hmU).1 _ h1)
        (fun h1 _ ihZ hmU ↦ ihZ ((hpast2 _).mpr ((atomicSet_histBox_mem_iff _ hψ).mp hmU).2 _ h1))
        hm

/-! ## Valid Frame Conditions on `canonicalFrame` -/

/-- Inclusion $R_{[\mathsf{A}]} \subseteq R_{\Box}$ (`pA4`) holds unconditionally on
`canonicalFrame`. -/
theorem canonicalFrame_pA4 [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) :
    ∀ w u : AtomicSet Φ, (canonicalFrame hΦ).relActBox w u → (canonicalFrame hΦ).relBox w u := by
  intro w u hwu
  rw [canonicalFrame_relActBox, isConsistentSet_singleton_iff] at hwu
  rw [canonicalFrame_relBox, isConsistentSet_singleton_iff]
  intro hbot
  have ha4 : Provable (.imp (.actDia (atomicConj hΦ u)) (.dia (atomicConj hΦ u))) := by
    rw [Formula.actDia_def, Formula.dia_def]
    exact provable_contrapos (.ax (.a4 (.neg (atomicConj hΦ u))))
  exact hwu (provable_imp_trans (provable_and_intro (provable_and_left _ _)
    (provable_imp_trans (provable_and_right _ _) ha4)) hbot)

/-- Expectation contingency (`pA6`) holds unconditionally on `canonicalFrame`. -/
theorem canonicalFrame_pA6 [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) :
    ∀ (w : AtomicSet Φ) (α : Agent),
      (∃ v, (canonicalFrame hΦ).relBox w v ∧ v ∈ (canonicalFrame hΦ).expSet α) →
      ∃ u, (canonicalFrame hΦ).relBox w u ∧ u ∉ (canonicalFrame hΦ).expSet α := by
  rintro w α ⟨v, hwv, hv⟩
  simp only [canonicalFrame_expSet, Set.mem_ofPred_eq] at hv ⊢
  have hcons : IsConsistentSet
      ({Formula.and (atomicConj hΦ w) (.dia (.neg (.expWitness α)))} :
        Set (Formula Act Agent)) := by
    rw [canonicalFrame_relBox, isConsistentSet_singleton_iff] at hwv
    rw [isConsistentSet_singleton_iff]
    intro hbot
    exact hwv (provable_imp_trans (provable_and_intro (provable_and_left _ _)
      (provable_imp_trans (provable_and_right _ _)
        (provable_imp_trans (provable_imp_dia (provable_atomicConj_imp_mem hΦ v hv))
          (.ax (.a6 α))))) hbot)
  have hneg_mem : Formula.neg (.expWitness α) ∈ negClosure Φ :=
    simNeg_of_not_neg (φ := .expWitness α) (by simp) ▸
      simNeg_mem_negClosure (expWitness_mem_negClosure Φ α)
  obtain ⟨u, hwu, hnu⟩ := (consistent_atomicConj_and_diaOp_iff hΦ provable_imp_dia
    provable_dia_disjList (canonicalFrame_relBox hΦ) w hneg_mem).mp hcons
  exact ⟨u, hwu, (atomicSet_neg_mem_iff u hneg_mem).mp hnu⟩

/-- Converse duality $w R_{\Box} v \iff v R_{\blacksquare} w$ (`pA10_11`) holds unconditionally on
`canonicalFrame`. -/
theorem canonicalFrame_pA10_11 [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) :
    ∀ w v : AtomicSet Φ,
      (canonicalFrame hΦ).relBox w v ↔ (canonicalFrame hΦ).relPastBox v w := by
  intro w v
  simp only [canonicalFrame_relBox, canonicalFrame_relPastBox, isConsistentSet_singleton_iff,
    not_iff_not]
  refine ⟨fun hbot ↦ ?_, fun hbot ↦ ?_⟩
  · have hw_imp := (provable_and_imp_iff _ _ _).mp hbot
    rw [Formula.bot_def] at hw_imp
    have hw : Provable (.imp (atomicConj hΦ w) (.neg (.dia (atomicConj hΦ v)))) :=
      .mp hw_imp (provable_taut fun b hn hi ↦ by
        simp only [hn, hi]
        cases b (atomicConj hΦ w) <;> cases b (.dia (atomicConj hΦ v)) <;>
          cases b (.var 0) <;> rfl)
    have hcomb := provable_imp_trans (provable_and_intro
      (provable_imp_trans (provable_and_left _ (.pastDia (atomicConj hΦ w)))
        (.ax (.a11 (atomicConj hΦ v))))
      (provable_and_right _ _)) (provable_pastBox_and_pastDia_imp_pastDia_and _ _)
    have hbot_in := provable_imp_trans (provable_and_intro (provable_and_left _ _)
      (provable_imp_trans (provable_and_right _ _) hw)) (provable_and_neg_imp_bot _)
    exact provable_imp_trans hcomb
      (provable_imp_trans (provable_imp_pastDia hbot_in) provable_pastDia_bot_imp_bot)
  · have hv_imp := (provable_and_imp_iff _ _ _).mp hbot
    rw [Formula.bot_def] at hv_imp
    have hv : Provable (.imp (atomicConj hΦ v) (.neg (.pastDia (atomicConj hΦ w)))) :=
      .mp hv_imp (provable_taut fun b hn hi ↦ by
        simp only [hn, hi]
        cases b (atomicConj hΦ v) <;> cases b (.pastDia (atomicConj hΦ w)) <;>
          cases b (.var 0) <;> rfl)
    have hcomb := provable_imp_trans (provable_and_intro
      (provable_imp_trans (provable_and_left _ (.dia (atomicConj hΦ v)))
        (.ax (.a10 (atomicConj hΦ w))))
      (provable_and_right _ _)) (provable_box_and_dia_imp_dia_and _ _)
    have hbot_in := provable_imp_trans (provable_and_intro (provable_and_left _ _)
      (provable_imp_trans (provable_and_right _ _) hv)) (provable_and_neg_imp_bot _)
    exact provable_imp_trans hcomb
      (provable_imp_trans (provable_imp_dia hbot_in) provable_dia_bot_imp_bot)

/-- Transitive-closure identity $R_{\mathsf{H}} = R_{\blacksquare}^{+}$ (`pA9_14`) holds on
`canonicalFrame` by construction. -/
theorem canonicalFrame_pA9_14 [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) :
    ∀ w v : AtomicSet Φ,
      (canonicalFrame hΦ).relHist w v ↔ Relation.TransGen (canonicalFrame hΦ).relPastBox w v :=
  fun _ _ ↦ by simp

private theorem transGen_first {α : Type*} {R : α → α → Prop} {a b : α}
    (h : Relation.TransGen R a b) : ∃ c, R a c := by
  induction h with
  | single h1 => exact ⟨_, h1⟩
  | tail _ _ ih => exact ih

private theorem canonicalFrame_not_relHist_of_histBox_bot [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite) {u : AtomicSet Φ}
    (hu : Formula.histBox .bot ∈ u.1) :
    ∀ z : AtomicSet Φ, ¬ (canonicalFrame hΦ).relHist u z := by
  intro z huz
  rw [canonicalFrame_relHist] at huz
  rcases transGen_first huz with ⟨v, huv⟩
  rw [canonicalFrame_relPastBox, isConsistentSet_singleton_iff] at huv
  have hpb := provable_imp_trans (provable_atomicConj_imp_mem hΦ u hu)
    (provable_histBox_bot_imp_pastBox (.neg (atomicConj hΦ v)))
  exact huv (Formula.pastDia_def (atomicConj hΦ v) ▸ provable_imp_trans
    (provable_and_intro (provable_imp_trans (provable_and_left _ _) hpb) (provable_and_right _ _))
    (provable_and_neg_imp_bot _))

/-- Every atom in $At(\Phi)$ either contains $\mathsf{H}\bot$ itself or reaches via
$R_{\mathsf{H}}$ an atom containing $\mathsf{H}\bot$. -/
theorem exists_histBox_bot_root [Finite Act] [Finite Agent]
    {Φ : Set (Formula Act Agent)} (hΦ : Φ.Finite) (w : AtomicSet Φ) :
    Formula.histBox .bot ∈ w.1 ∨
      ∃ u : AtomicSet Φ, (canonicalFrame hΦ).relHist w u ∧ Formula.histBox .bot ∈ u.1 := by
  by_cases hbot : Formula.histBox .bot ∈ w.1
  · exact Or.inl hbot
  · right
    have hsim := (atomicSet_mem_xor_simNeg w (.histBox .bot)
      (histBox_bot_mem_negClosure Φ)).1.resolve_left hbot
    rw [simNeg_of_not_neg (by simp)] at hsim
    have ha13 : Provable (Act := Act) (Agent := Agent)
        (.imp (.neg (.histBox .bot)) (.histDia (.histBox .bot))) :=
      Formula.or_def (.histBox (.bot : Formula Act Agent)) (.histDia (.histBox .bot)) ▸
        Provable.ax .a13
    exact (canonicalModel_histDia_mem_iff hΦ w (histDia_histBox_bot_mem_negClosure Φ)).mp
      (atomicSet_mem_of_derivable w _ (histDia_histBox_bot_mem_negClosure Φ)
        (Derivable.mp (.mem hsim) (.of_provable ha13)))

/-- Existence of a past-initial root (`pA13`) holds unconditionally on `canonicalFrame`. -/
theorem canonicalFrame_pA13 [Finite Act] [Finite Agent] {Φ : Set (Formula Act Agent)}
    (hΦ : Φ.Finite) :
    ∀ w : AtomicSet Φ,
      (∀ v, ¬ (canonicalFrame hΦ).relHist w v) ∨
        (∃ u, (canonicalFrame hΦ).relHist w u ∧ ∀ z, ¬ (canonicalFrame hΦ).relHist u z) :=
  fun w ↦ (exists_histBox_bot_root hΦ w).elim
    (fun hbot ↦ Or.inl (canonicalFrame_not_relHist_of_histBox_bot hΦ hbot))
    fun ⟨u, hwu, hubot⟩ ↦ Or.inr ⟨u, hwu, canonicalFrame_not_relHist_of_histBox_bot hΦ hubot⟩

end CanonicalModel

end Papers.arxiv_2209_02287
