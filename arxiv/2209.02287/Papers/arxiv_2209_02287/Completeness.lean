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

public import Papers.arxiv_2209_02287.TreeModel
import Mathlib.Data.Set.Finite.Lattice

/-!
# Unconditional Weak Completeness of $\mathcal{L}_{\mathsf{TLAE}}$

Establishes unconditional weak completeness ($\models \phi \implies \vdash \phi$) and the
soundness–completeness equivalence ($\vdash \phi \iff \models \phi$) for
$\mathcal{L}_{\mathsf{TLAE}}$ over arbitrary (possibly empty or infinite) action and agent types
by lifting any formula $\phi$ to the finite sub-signature of actions and agents occurring in
$\phi$ (adjoining one witness action when `Act` is nonempty), extending countermodels from the
finite sub-signature to the ambient signature while preserving all
$\mathcal{L}_{\mathsf{TLAE}}$-frame conditions, and transporting finite-signature Hilbert
derivations back via `Provable.map`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_02287.weak_completeness`: unconditional weak completeness
  ($\models \phi \implies \vdash \phi$) over arbitrary action and agent types.
* `Papers.arxiv_2209_02287.provable_iff_valid`: soundness and weak completeness equivalence
  ($\vdash \phi \iff \models \phi$) for $\mathcal{L}_{\mathsf{TLAE}}$.
* `Papers.arxiv_2209_02287.QuasiModel.IsTLAEModel.satisfies_of_valid`: every valid formula
  holds at every state of any $\mathcal{L}_{\mathsf{TLAE}}$-model across arbitrary world
  universes.

## Source correspondence

* Section 4, Theorem 4 (Weak Completeness, `Resubmission2022.tex`, lines 1212–1216) combined with
  Section 4, Theorem 2 (Soundness, lines 1013–1019): `weak_completeness` and `provable_iff_valid`.

## Formalization Notes

* Section 4, Theorem 4 deduces weak completeness directly from the raw filtration canonical model
  (Lemma 4, ). Here `weak_completeness` is derived from
  the repaired augmented tree-unraveled canonical model (`weak_completeness_of_finite` in
  `TreeModel.lean`) together with finite-signature reduction over arbitrary `Act` and `Agent`
  types.
-/

public section

namespace Papers.arxiv_2209_02287

universe u v w

/-! ## Unconditional Weak Completeness over Arbitrary Signatures -/

section UnconditionalCompleteness

private def ActionType.map {Act₁ Act₂ : Type*} (f : Act₁ → Act₂) :
    ActionType Act₁ → ActionType Act₂
  | .atom δ => .atom (f δ)
  | .union Δ Γ => .union (Δ.map f) (Γ.map f)
  | .compl Δ => .compl (Δ.map f)

private def Formula.map {Act₁ Agent₁ Act₂ Agent₂ : Type*}
    (f : Act₁ → Act₂) (g : Agent₁ → Agent₂) :
    Formula Act₁ Agent₁ → Formula Act₂ Agent₂
  | .var k => .var k
  | .expWitness α => .expWitness (g α)
  | .actWitness α δ => .actWitness (g α) (f δ)
  | .neg φ => .neg (φ.map f g)
  | .imp φ ψ => .imp (φ.map f g) (ψ.map f g)
  | .box φ => .box (φ.map f g)
  | .actBox φ => .actBox (φ.map f g)
  | .pastBox φ => .pastBox (φ.map f g)
  | .histBox φ => .histBox (φ.map f g)

private theorem Formula.map_bot {Act₁ Agent₁ Act₂ Agent₂ : Type*}
    (f : Act₁ → Act₂) (g : Agent₁ → Agent₂) :
    (Formula.bot : Formula Act₁ Agent₁).map f g = .bot := by simp [Formula.bot_def, Formula.map]

private theorem Formula.map_top {Act₁ Agent₁ Act₂ Agent₂ : Type*}
    (f : Act₁ → Act₂) (g : Agent₁ → Agent₂) :
    (Formula.top : Formula Act₁ Agent₁).map f g = .top := by simp [Formula.top_def, Formula.map]

private theorem Formula.map_or {Act₁ Agent₁ Act₂ Agent₂ : Type*}
    (f : Act₁ → Act₂) (g : Agent₁ → Agent₂) (φ ψ : Formula Act₁ Agent₁) :
    (φ.or ψ).map f g = (φ.map f g).or (ψ.map f g) := by simp [Formula.or_def, Formula.map]

private theorem Formula.map_and {Act₁ Agent₁ Act₂ Agent₂ : Type*}
    (f : Act₁ → Act₂) (g : Agent₁ → Agent₂) (φ ψ : Formula Act₁ Agent₁) :
    (φ.and ψ).map f g = (φ.map f g).and (ψ.map f g) := by simp [Formula.and_def, Formula.map]

private theorem Formula.map_iff {Act₁ Agent₁ Act₂ Agent₂ : Type*}
    (f : Act₁ → Act₂) (g : Agent₁ → Agent₂) (φ ψ : Formula Act₁ Agent₁) :
    (φ.iff ψ).map f g = (φ.map f g).iff (ψ.map f g) := by
  simp [Formula.iff_def, Formula.map_and, Formula.map]

private theorem Formula.map_dia {Act₁ Agent₁ Act₂ Agent₂ : Type*}
    (f : Act₁ → Act₂) (g : Agent₁ → Agent₂) (φ : Formula Act₁ Agent₁) :
    φ.dia.map f g = (φ.map f g).dia := by simp [Formula.dia_def, Formula.map]

private theorem Formula.map_actDia {Act₁ Agent₁ Act₂ Agent₂ : Type*}
    (f : Act₁ → Act₂) (g : Agent₁ → Agent₂) (φ : Formula Act₁ Agent₁) :
    φ.actDia.map f g = (φ.map f g).actDia := by simp [Formula.actDia_def, Formula.map]

private theorem Formula.map_pastDia {Act₁ Agent₁ Act₂ Agent₂ : Type*}
    (f : Act₁ → Act₂) (g : Agent₁ → Agent₂) (φ : Formula Act₁ Agent₁) :
    φ.pastDia.map f g = (φ.map f g).pastDia := by simp [Formula.pastDia_def, Formula.map]

private theorem Formula.map_histDia {Act₁ Agent₁ Act₂ Agent₂ : Type*}
    (f : Act₁ → Act₂) (g : Agent₁ → Agent₂) (φ : Formula Act₁ Agent₁) :
    φ.histDia.map f g = (φ.map f g).histDia := by simp [Formula.histDia_def, Formula.map]

private theorem Formula.map_conjList {Act₁ Agent₁ Act₂ Agent₂ : Type*}
    (f : Act₁ → Act₂) (g : Agent₁ → Agent₂) (l : List (Formula Act₁ Agent₁)) :
    (Formula.conjList l).map f g = Formula.conjList (l.map (Formula.map f g)) := by
  induction l with | nil => simp [Formula.map_top] | cons _ _ ih => simp [Formula.map_and, ih]

private theorem map_translateAct {Act₁ Agent₁ Act₂ Agent₂ : Type*}
    (f : Act₁ → Act₂) (g : Agent₁ → Agent₂) (α : Agent₁) (Δ : ActionType Act₁) :
    (translateAct α Δ).map f g = translateAct (g α) (Δ.map f) := by
  induction Δ with
  | atom _ => simp [Formula.map, ActionType.map]
  | compl _ ih => simp [Formula.map, ActionType.map, ih]
  | union _ _ ih₁ ih₂ => simp [Formula.map_or, ActionType.map, ih₁, ih₂]

private theorem IsAxiom.map {Act₁ Agent₁ Act₂ Agent₂ : Type*}
    (f : Act₁ → Act₂) {g : Agent₁ → Agent₂} (hg : Function.Injective g)
    {φ : Formula Act₁ Agent₁} (h : IsAxiom φ) : IsAxiom (φ.map f g) := by
  cases h with
  | a0 htaut =>
    exact .a0 ((Formula.isPropTautology_iff _).mpr fun b hn hi ↦
      (Formula.isPropTautology_iff _).mp htaut (fun ψ ↦ b (ψ.map f g))
        (fun ψ ↦ hn (ψ.map f g)) (fun ψ χ ↦ hi (ψ.map f g) (χ.map f g)))
  | a1 φ ψ => exact .a1 (φ.map f g) (ψ.map f g)
  | a2 φ ψ => exact .a2 (φ.map f g) (ψ.map f g)
  | a3 φ => simpa only [Formula.map, Formula.map_actDia] using .a3 (φ.map f g)
  | a4 φ => exact .a4 (φ.map f g)
  | a5 l hne hnodup =>
    let l₂ := l.map fun p ↦ (g p.1, p.2.map f)
    have hne₂ : l₂ ≠ [] := by simp [l₂, hne]
    have hnodup₂ : (l₂.map Prod.fst).Nodup := by
      have hmap : l₂.map Prod.fst = (l.map Prod.fst).map g := by simp [l₂, List.map_map]
      exact hmap ▸ hnodup.map hg
    have hm1 : (l.map fun p ↦ Formula.dia (translateAct p.1 p.2)).map (Formula.map f g) =
        l₂.map fun q ↦ Formula.dia (translateAct q.1 q.2) := by
      simp [l₂, List.map_map, Formula.map_dia, map_translateAct]
    have hm2 : (l.map fun p ↦ translateAct p.1 p.2).map (Formula.map f g) =
        l₂.map fun q ↦ translateAct q.1 q.2 := by simp [l₂, List.map_map, map_translateAct]
    simpa only [Formula.map, Formula.map_conjList, Formula.map_dia, hm1, hm2] using
      IsAxiom.a5 l₂ hne₂ hnodup₂
  | a6 α => simpa only [Formula.map, Formula.map_dia] using .a6 (g α)
  | a7 φ ψ => exact .a7 (φ.map f g) (ψ.map f g)
  | a8 φ ψ => exact .a8 (φ.map f g) (ψ.map f g)
  | a9 φ => simpa only [Formula.map_iff, Formula.map_and, Formula.map] using .a9 (φ.map f g)
  | a10 φ => simpa only [Formula.map, Formula.map_pastDia] using .a10 (φ.map f g)
  | a11 φ => simpa only [Formula.map, Formula.map_dia] using .a11 (φ.map f g)
  | a12 φ => simpa only [Formula.map, Formula.map_pastDia] using .a12 (φ.map f g)
  | a13 =>
    simpa only [Formula.map_or, Formula.map_histDia, Formula.map, Formula.map_bot] using .a13
  | a14 φ => exact .a14 (φ.map f g)

private theorem Provable.map {Act₁ Agent₁ Act₂ Agent₂ : Type*}
    (f : Act₁ → Act₂) {g : Agent₁ → Agent₂} (hg : Function.Injective g)
    {φ : Formula Act₁ Agent₁} (h : Provable φ) : Provable (φ.map f g) := by
  induction h with
  | ax hax => exact .ax (hax.map f hg)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | necBox _ ih => exact .necBox ih
  | necHist _ ih => exact .necHist ih

private def actsOf {Act : Type u} {Agent : Type v} : Formula Act Agent → List Act
  | .var _ | .expWitness _ => []
  | .actWitness _ δ => [δ]
  | .neg φ | .box φ | .actBox φ | .pastBox φ | .histBox φ => actsOf φ
  | .imp φ ψ => actsOf φ ++ actsOf ψ

private def agentsOf {Act : Type u} {Agent : Type v} : Formula Act Agent → List Agent
  | .var _ => []
  | .expWitness α | .actWitness α _ => [α]
  | .neg φ | .box φ | .actBox φ | .pastBox φ | .histBox φ => agentsOf φ
  | .imp φ ψ => agentsOf φ ++ agentsOf ψ

private def liftToSignature {Act : Type u} {Agent : Type v}
    {S_act : Set Act} {S_ag : Set Agent} (ψ : Formula Act Agent)
    (ha : ∀ δ ∈ actsOf ψ, δ ∈ S_act) (hg : ∀ α ∈ agentsOf ψ, α ∈ S_ag) :
    {ψ₀ : Formula S_act S_ag // ψ₀.map Subtype.val Subtype.val = ψ} :=
  match ψ with
  | .var k => ⟨.var k, rfl⟩
  | .expWitness α => ⟨.expWitness ⟨α, hg α (by simp [agentsOf])⟩, rfl⟩
  | .actWitness α δ =>
    ⟨.actWitness ⟨α, hg α (by simp [agentsOf])⟩ ⟨δ, ha δ (by simp [actsOf])⟩, rfl⟩
  | .neg θ => let ⟨θ₀, hθ⟩ := liftToSignature θ ha hg; ⟨.neg θ₀, congrArg Formula.neg hθ⟩
  | .imp θ₁ θ₂ =>
    let ⟨θ₁₀, h₁⟩ := liftToSignature θ₁
      (fun δ h ↦ ha δ (List.mem_append_left _ h)) (fun α h ↦ hg α (List.mem_append_left _ h))
    let ⟨θ₂₀, h₂⟩ := liftToSignature θ₂
      (fun δ h ↦ ha δ (List.mem_append_right _ h)) (fun α h ↦ hg α (List.mem_append_right _ h))
    ⟨.imp θ₁₀ θ₂₀, congrArg₂ Formula.imp h₁ h₂⟩
  | .box θ => let ⟨θ₀, hθ⟩ := liftToSignature θ ha hg; ⟨.box θ₀, congrArg Formula.box hθ⟩
  | .actBox θ => let ⟨θ₀, hθ⟩ := liftToSignature θ ha hg; ⟨.actBox θ₀, congrArg Formula.actBox hθ⟩
  | .pastBox θ =>
    let ⟨θ₀, hθ⟩ := liftToSignature θ ha hg; ⟨.pastBox θ₀, congrArg Formula.pastBox hθ⟩
  | .histBox θ =>
    let ⟨θ₀, hθ⟩ := liftToSignature θ ha hg; ⟨.histBox θ₀, congrArg Formula.histBox hθ⟩

private theorem ActionType.nonemptyAct {Act : Type u} : ActionType Act → Nonempty Act
  | .atom δ => ⟨δ⟩
  | .union Δ _ | .compl Δ => Δ.nonemptyAct

private theorem actTypeSet_empty_or_univ {Act : Type u} {Agent : Type v} {W : Type w}
    (F : QuasiFrame Act Agent W) {α : Agent} (hemp : ∀ δ, F.actSet α δ = ∅)
    (Δ : ActionType Act) : F.actTypeSet α Δ = ∅ ∨ F.actTypeSet α Δ = Set.univ := by
  induction Δ with
  | atom δ => simp [hemp δ]
  | compl _ ih => rcases ih with h | h <;> simp [h]
  | union _ _ ih₁ ih₂ => rcases ih₁ with h1 | h1 <;> rcases ih₂ with h2 | h2 <;> simp [h1, h2]

private noncomputable def restrictActType {Act : Type u} {S_act : Set Act} (δ₀ : S_act) :
    ActionType Act → ActionType S_act
  | .atom δ =>
    have := Classical.propDecidable (δ ∈ S_act)
    if hδ : δ ∈ S_act then .atom ⟨δ, hδ⟩
    else (ActionType.atom δ₀).inter (.compl (.atom δ₀))
  | .compl Δ => .compl (restrictActType δ₀ Δ)
  | .union Δ Γ => .union (restrictActType δ₀ Δ) (restrictActType δ₀ Γ)

private noncomputable def extendSubModel {Act : Type u} {Agent : Type v} {W : Type w}
    {S_act : Set Act} {S_ag : Set Agent}
    (M₀ : QuasiModel S_act S_ag W) : QuasiModel Act Agent W where
  actSet α δ :=
    have := Classical.propDecidable (α ∈ S_ag)
    have := Classical.propDecidable (δ ∈ S_act)
    if hα : α ∈ S_ag then if hδ : δ ∈ S_act then M₀.actSet ⟨α, hα⟩ ⟨δ, hδ⟩ else ∅ else ∅
  expSet α :=
    have := Classical.propDecidable (α ∈ S_ag)
    if hα : α ∈ S_ag then M₀.expSet ⟨α, hα⟩ else ∅
  relBox := M₀.relBox
  relActBox := M₀.relActBox
  relPastBox := M₀.relPastBox
  relHist := M₀.relHist
  val := M₀.val

private theorem extendSubModel_satisfies_iff {Act : Type u} {Agent : Type v} {W : Type w}
    {S_act : Set Act} {S_ag : Set Agent} (M₀ : QuasiModel S_act S_ag W)
    (ψ₀ : Formula S_act S_ag) (w : W) :
    (extendSubModel M₀).Satisfies w (ψ₀.map Subtype.val Subtype.val) ↔
      M₀.Satisfies w ψ₀ := by
  induction ψ₀ generalizing w with
  | var _ => simp [Formula.map, extendSubModel]
  | expWitness α => simp [Formula.map, extendSubModel, α.2]
  | actWitness α δ => simp [Formula.map, extendSubModel, α.2, δ.2]
  | neg _ ih => simp [Formula.map, ih]
  | imp _ _ ih₁ ih₂ => simp [Formula.map, ih₁, ih₂]
  | box _ ih =>
    simp only [Formula.map, QuasiModel.satisfies_box, extendSubModel]
    exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ ih v
  | actBox _ ih =>
    simp only [Formula.map, QuasiModel.satisfies_actBox, extendSubModel]
    exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ ih v
  | pastBox _ ih =>
    simp only [Formula.map, QuasiModel.satisfies_pastBox, extendSubModel]
    exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ ih v
  | histBox _ ih =>
    simp only [Formula.map, QuasiModel.satisfies_histBox, extendSubModel]
    exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ ih v

private theorem extendSubModel_actTypeSet_of_mem {Act : Type u} {Agent : Type v} {W : Type w}
    {S_act : Set Act} {S_ag : Set Agent} (M₀ : QuasiModel S_act S_ag W)
    (δ₀ : S_act) {α : Agent} (hα : α ∈ S_ag) (Δ : ActionType Act) :
    (extendSubModel M₀).actTypeSet α Δ = M₀.actTypeSet ⟨α, hα⟩ (restrictActType δ₀ Δ) := by
  induction Δ with
  | atom δ =>
    simp only [QuasiFrame.actTypeSet_atom, extendSubModel, restrictActType, hα, ↓reduceDIte]
    split_ifs with hδ
    · simp
    · ext x; simp [QuasiFrame.mem_actTypeSet_inter]
  | compl _ ih => simp [restrictActType, ih]
  | union _ _ ih₁ ih₂ => simp [restrictActType, ih₁, ih₂]

private theorem filterMap_sublist_nodup {α β : Type*} {f : α → Option β} {g : β → α}
    (hfg : ∀ a b, f a = some b → g b = a) {l : List α} (hnd : l.Nodup) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hax, hnd_xs⟩
    simp only [List.filterMap_cons]
    cases hf : f a with
    | none => exact ih hnd_xs
    | some b =>
      refine List.nodup_cons.mpr ⟨fun hmem ↦ ?_, ih hnd_xs⟩
      rcases List.mem_filterMap.mp hmem with ⟨a', ha', hfa'⟩
      exact hax ((hfg a' b hfa').symm.trans (hfg a b hf) ▸ ha')

private theorem filterMap_toSub_map_fst {Act : Type u} {Agent : Type v}
    {S_act : Set Act} {S_ag : Set Agent} [DecidablePred (· ∈ S_ag)]
    (δ₀ : S_act) (l : List (Agent × ActionType Act)) :
    (l.filterMap fun p ↦
        if hα : p.1 ∈ S_ag then some ((⟨p.1, hα⟩ : S_ag), restrictActType δ₀ p.2)
        else none).map Prod.fst =
      (l.map Prod.fst).filterMap fun α ↦
        if hα : α ∈ S_ag then some (⟨α, hα⟩ : S_ag) else none := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.filterMap_cons, List.map_cons]
    by_cases hα : p.1 ∈ S_ag <;> simp [hα, ih]

private theorem extendSubModel_isTLAEModel {Act : Type u} {Agent : Type v} {W : Type w}
    {S_act : Set Act} {S_ag : Set Agent}
    (hS_act : Nonempty Act → S_act.Nonempty)
    {M₀ : QuasiModel S_act S_ag W} (hM₀ : M₀.IsTLAEModel) :
    (extendSubModel M₀).IsTLAEModel := by
  classical
  have hF₀ := M₀.isTLAEModel_iff.mp hM₀
  rw [QuasiModel.isTLAEModel_iff]
  refine
    { pA3 := hF₀.pA3, pA4 := hF₀.pA4, pA5 := ?_, pA6 := ?_,
      pA10_11 := hF₀.pA10_11, pA12 := hF₀.pA12, pA9_14 := hF₀.pA9_14, pA13 := hF₀.pA13 }
  · intro w l hne hnodup hall
    obtain ⟨u₀, hwu₀, _⟩ := hall (l.head hne) (List.head_mem hne)
    obtain ⟨δ₀_val, hδ₀_mem⟩ := hS_act (l.head hne).2.nonemptyAct
    let δ₀ : S_act := ⟨δ₀_val, hδ₀_mem⟩
    let toSub : Agent × ActionType Act → Option (S_ag × ActionType S_act) :=
      fun p ↦ if hα : p.1 ∈ S_ag then some (⟨p.1, hα⟩, restrictActType δ₀ p.2) else none
    let l₀ := l.filterMap toSub
    have huniv_of_not_mem : ∀ p ∈ l, p.1 ∉ S_ag →
        (extendSubModel M₀).actTypeSet p.1 p.2 = Set.univ := by
      intro p hp hnα
      have hemp : ∀ δ, (extendSubModel M₀).actSet p.1 δ = ∅ := fun δ ↦ by
        simp [extendSubModel, hnα]
      rcases actTypeSet_empty_or_univ (extendSubModel M₀).toQuasiFrame hemp p.2 with he | hu
      · obtain ⟨u, _, hu_mem⟩ := hall p hp; rw [he] at hu_mem; exact False.elim hu_mem
      · exact hu
    by_cases hl₀ : l₀ = []
    · refine ⟨u₀, hwu₀, fun p hp ↦ ?_⟩
      by_cases hα : p.1 ∈ S_ag
      · have hm : (⟨p.1, hα⟩, restrictActType δ₀ p.2) ∈ l₀ :=
          List.mem_filterMap.mpr ⟨p, hp, by simp [toSub, hα]⟩
        rw [hl₀] at hm; simp at hm
      · rw [huniv_of_not_mem p hp hα]; exact Set.mem_univ u₀
    · have hnd₀ : (l₀.map Prod.fst).Nodup := by
        let fAg : Agent → Option S_ag := fun α ↦ if hα : α ∈ S_ag then some ⟨α, hα⟩ else none
        have hmap_eq : l₀.map Prod.fst = (l.map Prod.fst).filterMap fAg :=
          filterMap_toSub_map_fst δ₀ l
        rw [hmap_eq]
        exact filterMap_sublist_nodup (g := Subtype.val)
          (fun a b hab ↦ by
            dsimp only [fAg] at hab
            split_ifs at hab with hα
            injection hab with hb
            rw [← hb])
          hnodup
      have hall₀ : ∀ q ∈ l₀, ∃ u, M₀.relBox w u ∧ u ∈ M₀.actTypeSet q.1 q.2 := by
        intro q hq; rcases List.mem_filterMap.mp hq with ⟨p, hp, hto⟩
        dsimp only [toSub] at hto; split_ifs at hto with hα; injection hto with hq_eq
        rw [← hq_eq]; obtain ⟨u, hwu, hu⟩ := hall p hp
        rw [extendSubModel_actTypeSet_of_mem M₀ δ₀ hα p.2] at hu; exact ⟨u, hwu, hu⟩
      obtain ⟨v, hwv, hv⟩ := hF₀.pA5 w l₀ hl₀ hnd₀ hall₀
      refine ⟨v, hwv, fun p hp ↦ ?_⟩
      by_cases hα : p.1 ∈ S_ag
      · rw [extendSubModel_actTypeSet_of_mem M₀ δ₀ hα p.2]
        exact hv (⟨p.1, hα⟩, restrictActType δ₀ p.2)
          (List.mem_filterMap.mpr ⟨p, hp, by simp [toSub, hα]⟩)
      · rw [huniv_of_not_mem p hp hα]; exact Set.mem_univ v
  · rintro w α ⟨v, hwv, hv⟩
    dsimp only [extendSubModel] at hv ⊢
    split_ifs at hv ⊢ with hα
    · exact hF₀.pA6 w ⟨α, hα⟩ ⟨v, hwv, hv⟩
    · exact False.elim hv

/-- Unconditional weak completeness of $\mathcal{L}_{\mathsf{TLAE}}$: every valid formula is
provable ($\models \phi \implies \vdash \phi$). -/
theorem weak_completeness {Act : Type u} {Agent : Type v} {φ : Formula Act Agent}
    (hvalid : φ.Valid) : Provable φ := by
  let S_act : Set Act := {δ | δ ∈ actsOf φ} ∪ {δ | ∃ h : Nonempty Act, δ = Classical.choice h}
  let S_ag : Set Agent := {α | α ∈ agentsOf φ}
  have hfin_extra : ({δ : Act | ∃ h : Nonempty Act, δ = Classical.choice h}).Finite :=
    Set.Subsingleton.finite (by rintro _ ⟨h₁, rfl⟩ _ ⟨h₂, rfl⟩; rfl)
  have : Finite S_act := ((List.finite_toSet (actsOf φ)).union hfin_extra).to_subtype
  have : Finite S_ag := (List.finite_toSet (agentsOf φ)).to_subtype
  let ⟨φ₀, hφ₀⟩ := liftToSignature (S_act := S_act) (S_ag := S_ag) φ
    (fun _ h ↦ Or.inl h) (fun _ h ↦ h)
  have hvalid₀ : φ₀.Valid := by
    rw [Formula.valid_iff]
    intro W M₀ hM₀ w
    have hM := extendSubModel_isTLAEModel (S_ag := S_ag)
      (fun h ↦ ⟨Classical.choice h, Or.inr ⟨h, rfl⟩⟩) hM₀
    have hsat := (Formula.valid_iff φ).mp hvalid W (extendSubModel M₀) hM w
    rw [← hφ₀] at hsat
    exact (extendSubModel_satisfies_iff M₀ φ₀ w).mp hsat
  exact hφ₀ ▸ (weak_completeness_of_finite hvalid₀).map Subtype.val Subtype.val_injective

/-- Soundness and weak completeness equivalence ($\vdash \phi \iff \models \phi$) for
$\mathcal{L}_{\mathsf{TLAE}}$. -/
theorem provable_iff_valid {Act : Type u} {Agent : Type v} (φ : Formula Act Agent) :
    Provable φ ↔ φ.Valid :=
  ⟨soundness, weak_completeness⟩

/-- Every valid formula holds at every state of any $\mathcal{L}_{\mathsf{TLAE}}$-model across
arbitrary world universes. -/
theorem QuasiModel.IsTLAEModel.satisfies_of_valid {Act : Type u} {Agent : Type v}
    {W : Type w} {M : QuasiModel Act Agent W} (hM : M.IsTLAEModel)
    {φ : Formula Act Agent} (hvalid : φ.Valid) (x : W) : M.Satisfies x φ :=
  (weak_completeness hvalid).satisfies hM x

end UnconditionalCompleteness

end Papers.arxiv_2209_02287
