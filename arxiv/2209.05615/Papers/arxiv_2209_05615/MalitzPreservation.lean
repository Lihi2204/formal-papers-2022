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

public import TauCeti.ModelTheory.Infinitary.QuantifierClass
public import TauCeti.ModelTheory.Infinitary.Semantics

import Mathlib.Data.Nat.Nth
import Papers.arxiv_2209_05615.MalitzChain
import TauCeti.ModelTheory.Infinitary.GraphTranslation.BackTranslate
import TauCeti.ModelTheory.Infinitary.GraphTranslation.Reconstruction
import TauCeti.ModelTheory.Infinitary.Sublanguage
import TauCeti.ModelTheory.ModelExistence.CountableModel
import TauCeti.ModelTheory.ModelExistence.TermModel

/-!
# Malitz Preservation Theorem for `L_{ω₁ω}`

This module proves Malitz's preservation theorem relative to a background sentence `σ` for
arbitrary first-order languages: an `L_{ω₁ω}` sentence `φ` is preserved upwards under
`L`-embeddings between models of `σ` if and only if it is equivalent modulo `σ` to an existential
`L_{ω₁ω}` sentence.

## Main declarations

- `Papers.arxiv_2209_05615.malitz_preservation`: Malitz's preservation theorem for arbitrary
  first-order languages `L : Language.{u, v}` and arbitrary target structure universes `w`.

## Source correspondence

Source file: `main6-relative-version.tex` (arXiv:2209.05615).

- : `Papers.arxiv_2209_05615.malitz_preservation`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2209_05615

open FirstOrder FirstOrder.Language BoundedFormulaInf

private theorem mem_list_iff_exists_getElem? {α : Type*} {l : List α} {φ : α} :
    φ ∈ l ↔ ∃ i : ℕ, l[i]? = some φ := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    exact ⟨i, List.getElem?_eq_getElem hi⟩
  · rintro ⟨i, hi⟩
    exact List.mem_of_getElem? hi

private theorem malitzChainRelCore {L : Language.{u, v}} [L.IsRelational]
    [Countable (Σ k, L.Relations k)] (φ σ : L.Sentenceω)
    (hno : ¬ ∃ θ : L.Sentenceω, θ.IsExistential ∧
      ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M],
        SentenceInf.Realize σ M → (SentenceInf.Realize φ M ↔ SentenceInf.Realize θ M)) :
    ∃ (A B : Type (max u v)) (_ : L.Structure A) (_ : L.Structure B),
      Nonempty A ∧ Nonempty B ∧ Nonempty (A ↪[L] B) ∧
      SentenceInf.Realize σ A ∧ SentenceInf.Realize σ B ∧
      SentenceInf.Realize φ A ∧ ¬ SentenceInf.Realize φ B := by
  classical
  have : Countable (ChainRequest L) := countable_chainRequest (L := L)
  have : Nonempty (ChainRequest L) := ⟨.addFresh⟩
  let g := L.lhomWithConstants ℕ
  let σ' := g.onBoundedFormulaInf σ
  let φ' := g.onBoundedFormulaInf φ
  let s₀ : ChainState L := ⟨∅, [σ' ⊓ φ'], [σ' ⊓ φ'.not]⟩
  have hs₀ : ValidState s₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro χ hχ
      simp only [s₀, List.mem_singleton] at hχ
      subst hχ
      simp [σ', φ', g]
    · intro χ hχ
      simp only [s₀, List.mem_singleton] at hχ
      subst hχ
      simp [σ', φ', g]
    · rintro ⟨θ', hθ'ex, hθ's, hΓ, hΔ⟩
      have hθ'empty : θ'.constantSupport = ∅ := by simpa [s₀] using hθ's
      obtain ⟨θ, rfl⟩ := constantSupport_eq_empty_iff.1 hθ'empty
      refine hno ⟨θ, by simpa using hθ'ex, fun M _ _ hσ => ⟨fun hφ => ?_, fun hθ => ?_⟩⟩
      · have hΓ' : Sentenceω.Entails (g.onBoundedFormulaInf (σ ⊓ φ))
            (g.onBoundedFormulaInf θ) := by
          simp only [inf_def, LHom.onBoundedFormulaInf_not, LHom.onBoundedFormulaInf_imp]
          rw [Sentenceω.entails_def]
          simpa [s₀, ChainState.leftSet_def, σ', φ', g, inf_def] using hΓ
        have h1 := (Sentenceω.entails_onBoundedFormulaInf_iff
          (L.lhomWithConstants_injective ℕ)).1 hΓ'
        exact h1.realize M (SentenceInf.realize_inf.2 ⟨hσ, hφ⟩)
      · have hΔ' : Sentenceω.Entails (g.onBoundedFormulaInf (σ ⊓ φ.not))
            (g.onBoundedFormulaInf θ.not) := by
          simp only [inf_def, LHom.onBoundedFormulaInf_not, LHom.onBoundedFormulaInf_imp]
          rw [Sentenceω.entails_def]
          simpa [s₀, ChainState.rightSet_def, σ', φ', g, inf_def] using hΔ
        have h2 := (Sentenceω.entails_onBoundedFormulaInf_iff
          (L.lhomWithConstants_injective ℕ)).1 hΔ'
        by_contra hφ
        exact SentenceInf.realize_not.1
          (h2.realize M (SentenceInf.realize_inf.2 ⟨hσ, SentenceInf.realize_not.2 hφ⟩)) hθ
  obtain ⟨q, hq⟩ := exists_surjective_nat (ChainRequest L)
  let s : ℕ → ChainState L := chainSeq s₀ q
  have hvalid (n : ℕ) : ValidState (s n) := validState_chainSeq hs₀ q n
  let Cinf : Set ℕ := ⋃ n, ((s n).consts : Set ℕ)
  let Γinf : L[[ℕ]].Theoryω := ⋃ n, (s n).leftSet
  let Δinf : L[[ℕ]].Theoryω := ⋃ n, (s n).rightSet
  have fire {N : ℕ} (r : ChainRequest L) : ∃ m ≥ N, s (m + 1) = stepState (s m) r := by
    obtain ⟨i, rfl⟩ := hq r
    exact ⟨Nat.pair i N, Nat.right_le_pair i N, by simp [s, Nat.unpair_pair]⟩
  have hCinf_inf : Cinf.Infinite := by
    have hcard : ∀ k : ℕ, ∃ n : ℕ, k ≤ (s n).consts.card := by
      intro k
      induction k with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨m, hm, hm_eq⟩ := fire (N := n) .addFresh
        refine ⟨m + 1, ?_⟩
        have hn_le : (s n).consts.card ≤ (s m).consts.card :=
          Finset.card_le_card (chainSeq_mono s₀ q hm).1
        have hstep : (s (m + 1)).consts.card = (s m).consts.card + 1 := by
          rw [hm_eq, stepState_addFresh (hvalid m).exists_fresh]
          exact Finset.card_insert_of_notMem (hvalid m).exists_fresh.choose_spec.1
        omega
    intro hfin
    obtain ⟨n, hn⟩ := hcard (hfin.toFinset.card + 1)
    have hsub : (s n).consts ⊆ hfin.toFinset := fun c hc =>
      hfin.mem_toFinset.2 (Set.mem_iUnion.2 ⟨n, hc⟩)
    exact absurd (hn.trans (Finset.card_le_card hsub)) (Nat.not_succ_le_self _)
  have : Infinite Cinf := hCinf_inf.to_subtype
  let e : ℕ ≃o Cinf := Nat.Subtype.orderIsoOfNat Cinf
  let fwd : ℕ → ℕ := fun k => (e k).1
  let bwd : ℕ → ℕ := fun c => if h : c ∈ Cinf then e.symm ⟨c, h⟩ else 0
  have hfwd_bwd {c : ℕ} (hc : c ∈ Cinf) : fwd (bwd c) = c := by
    simp only [bwd, fwd, dite_eq_left hc, e.apply_symm_apply]
  let Γnat : L[[ℕ]].Theoryω := {ψ | (constMap L fwd).onBoundedFormulaInf ψ ∈ Γinf}
  have hΓ_bot : (⊥ : L[[ℕ]].Sentenceω) ∉ Γnat := by
    rintro hbot
    change (constMap L fwd).onBoundedFormulaInf ⊥ ∈ Γinf at hbot
    rw [LHom.onBoundedFormulaInf_bot] at hbot
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hbot
    exact (not_mem_of_noExSep_left (hvalid n).no_sep).1 hn
  have hΓ_con : ∀ ψ ∈ Γnat, ψ.not ∉ Γnat := by
    intro ψ hψ hnψ
    change (constMap L fwd).onBoundedFormulaInf ψ ∈ Γinf at hψ
    change (constMap L fwd).onBoundedFormulaInf ψ.not ∈ Γinf at hnψ
    rw [LHom.onBoundedFormulaInf_not] at hnψ
    obtain ⟨n₁, h₁⟩ := Set.mem_iUnion.1 hψ
    obtain ⟨n₂, h₂⟩ := Set.mem_iUnion.1 hnψ
    exact (not_mem_of_noExSep_left (hvalid (max n₁ n₂)).no_sep).2 _
      ((chainSeq_mono s₀ q (le_max_left n₁ n₂)).2.1.mem h₁)
      ((chainSeq_mono s₀ q (le_max_right n₁ n₂)).2.1.mem h₂)
  have hΔ_bot : (⊥ : L[[ℕ]].Sentenceω) ∉ Δinf := by
    rintro hbot
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hbot
    exact (not_mem_of_noExSep_right (hvalid n).no_sep).1 hn
  have hΔ_con : ∀ ψ ∈ Δinf, ψ.not ∉ Δinf := by
    intro ψ hψ hnψ
    obtain ⟨n₁, h₁⟩ := Set.mem_iUnion.1 hψ
    obtain ⟨n₂, h₂⟩ := Set.mem_iUnion.1 hnψ
    exact (not_mem_of_noExSep_right (hvalid (max n₁ n₂)).no_sep).2 _
      ((chainSeq_mono s₀ q (le_max_left n₁ n₂)).2.2.mem h₁)
      ((chainSeq_mono s₀ q (le_max_right n₁ n₂)).2.2.mem h₂)
  have hΓ_henkin : ConsistencyProperty.HenkinComplete Γnat := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ψ₁ ψ₂ h
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
      obtain ⟨i, hi⟩ := mem_list_iff_exists_getElem?.1 hn
      rw [LHom.onBoundedFormulaInf_imp] at hi
      obtain ⟨m, hm, hm_eq⟩ := fire (N := n) (.impLeft i)
      have him := getElem?_chainSeq_left hm hi
      by_cases hsep : NoExSep (s m).consts
          (insert ((constMap L fwd).onBoundedFormulaInf ψ₁).not (s m).leftSet) (s m).rightSet
      · left; refine Set.mem_iUnion.2 ⟨m + 1, ?_⟩
        rw [hm_eq, stepState_impLeft_pos him hsep]
        simp
      · right; refine Set.mem_iUnion.2 ⟨m + 1, ?_⟩
        rw [hm_eq, stepState_impLeft_neg him hsep]
        simp
    · intro ψ₁ ψ₂ h
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
      obtain ⟨i, hi⟩ := mem_list_iff_exists_getElem?.1 hn
      rw [LHom.onBoundedFormulaInf_not, LHom.onBoundedFormulaInf_imp] at hi
      obtain ⟨m, hm, hm_eq⟩ := fire (N := n) (.notImpLeft i)
      have him : (s m).leftList[i]? = some (.imp (.imp _ _) .falsum) :=
        getElem?_chainSeq_left hm hi
      constructor <;> refine Set.mem_iUnion.2 ⟨m + 1, ?_⟩ <;>
        rw [hm_eq, stepState_notImpLeft him] <;> simp
    · intro ψs h k
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
      obtain ⟨i, hi⟩ := mem_list_iff_exists_getElem?.1 hn
      rw [LHom.onBoundedFormulaInf_iInf] at hi
      obtain ⟨m, hm, hm_eq⟩ := fire (N := n) (.iInfLeft i k)
      have him := getElem?_chainSeq_left hm hi
      refine Set.mem_iUnion.2 ⟨m + 1, ?_⟩
      rw [hm_eq, stepState_iInfLeft him]
      simp
    · intro ψs h
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
      obtain ⟨i, hi⟩ := mem_list_iff_exists_getElem?.1 hn
      rw [LHom.onBoundedFormulaInf_not, LHom.onBoundedFormulaInf_iInf] at hi
      obtain ⟨m, hm, hm_eq⟩ := fire (N := n) (.notIInfLeft i)
      have him : (s m).leftList[i]? = some (.imp (.iInf _) .falsum) :=
        getElem?_chainSeq_left hm hi
      have hmem :
          (BoundedFormulaInf.iInf fun j => (constMap L fwd).onBoundedFormulaInf (ψs j)).not ∈
            (s m).leftList := List.mem_of_getElem? him
      have hex : ∃ k, NoExSep (s m).consts
          (insert ((constMap L fwd).onBoundedFormulaInf (ψs k)).not (s m).leftSet)
          (s m).rightSet :=
        noExSep_exists_insert_left (hvalid m).no_sep _ (Theoryω.entails_iff.2 fun _ _ _ hM =>
          SentenceInf.realize_iSup.2 (hM.realize_of_not_iInf_mem hmem))
      refine ⟨hex.choose, Set.mem_iUnion.2 ⟨m + 1, ?_⟩⟩
      rw [hm_eq, stepState_notIInfLeft him hex]
      simp
    · intro ψs h
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
      obtain ⟨i, hi⟩ := mem_list_iff_exists_getElem?.1 hn
      rw [LHom.onBoundedFormulaInf_iSup] at hi
      obtain ⟨m, hm, hm_eq⟩ := fire (N := n) (.iSupLeft i)
      have him := getElem?_chainSeq_left hm hi
      have hmem : BoundedFormulaInf.iSup (fun j => (constMap L fwd).onBoundedFormulaInf (ψs j)) ∈
          (s m).leftList := List.mem_of_getElem? him
      have hex : ∃ k, NoExSep (s m).consts
          (insert ((constMap L fwd).onBoundedFormulaInf (ψs k)) (s m).leftSet) (s m).rightSet :=
        noExSep_exists_insert_left (hvalid m).no_sep _ (Theoryω.entails_of_mem hmem)
      refine ⟨hex.choose, Set.mem_iUnion.2 ⟨m + 1, ?_⟩⟩
      rw [hm_eq, stepState_iSupLeft him hex]
      simp
    · intro ψs h k
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
      obtain ⟨i, hi⟩ := mem_list_iff_exists_getElem?.1 hn
      rw [LHom.onBoundedFormulaInf_not, LHom.onBoundedFormulaInf_iSup] at hi
      obtain ⟨m, hm, hm_eq⟩ := fire (N := n) (.notISupLeft i k)
      have him : (s m).leftList[i]? = some (.imp (.iSup _) .falsum) :=
        getElem?_chainSeq_left hm hi
      refine Set.mem_iUnion.2 ⟨m + 1, ?_⟩
      rw [hm_eq, stepState_notISupLeft him]
      simp
    · intro ψ h k
      obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.1 h
      obtain ⟨i, hi⟩ := mem_list_iff_exists_getElem?.1 hn₁
      rw [LHom.onBoundedFormulaInf_all] at hi
      obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.1 (e k).2
      obtain ⟨m, hm, hm_eq⟩ := fire (N := max n₁ n₂) (.allLeft i (fwd k))
      have him := getElem?_chainSeq_left (le_trans (le_max_left n₁ n₂) hm) hi
      have hcm : fwd k ∈ (s m).consts :=
        (chainSeq_mono s₀ q (le_trans (le_max_right n₁ n₂) hm)).1 hn₂
      refine Set.mem_iUnion.2 ⟨m + 1, ?_⟩
      change (constMap L fwd).onBoundedFormulaInf (ψ.inst (L.con k).term) ∈ (s (m + 1)).leftSet
      rw [onBoundedFormulaInf_inst, constMap_onTerm_con, hm_eq, stepState_allLeft hcm him]
      simp
    · intro ψ h
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
      obtain ⟨i, hi⟩ := mem_list_iff_exists_getElem?.1 hn
      rw [LHom.onBoundedFormulaInf_not, LHom.onBoundedFormulaInf_all] at hi
      obtain ⟨m, hm, hm_eq⟩ := fire (N := n) (.notAllLeft i)
      have him : (s m).leftList[i]? = some (.imp (.all _) .falsum) :=
        getElem?_chainSeq_left hm hi
      have hf := (hvalid m).exists_fresh
      have hc_mem : hf.choose ∈ Cinf := by
        refine Set.mem_iUnion.2 ⟨m + 1, ?_⟩
        rw [hm_eq, stepState_notAllLeft him hf]
        exact Finset.mem_insert_self _ _
      refine ⟨bwd hf.choose, Set.mem_iUnion.2 ⟨m + 1, ?_⟩⟩
      change (constMap L fwd).onBoundedFormulaInf (ψ.inst (L.con (bwd hf.choose)).term).not ∈
        (s (m + 1)).leftSet
      rw [LHom.onBoundedFormulaInf_not, onBoundedFormulaInf_inst, constMap_onTerm_con,
        hfwd_bwd hc_mem, hm_eq, stepState_notAllLeft him hf]
      simp
    · intro t
      obtain ⟨k, rfl⟩ := Term.exists_eq_con_of_isRelational t
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (e k).2
      obtain ⟨m, hm, hm_eq⟩ := fire (N := n) (.eqReflLeft (fwd k))
      have hcm : fwd k ∈ (s m).consts := (chainSeq_mono s₀ q hm).1 hn
      refine Set.mem_iUnion.2 ⟨m + 1, ?_⟩
      change (constMap L fwd).onBoundedFormulaInf
        (equal (L.con k).term (L.con k).term : L[[ℕ]].Sentenceω) ∈ (s (m + 1)).leftSet
      rw [LHom.onBoundedFormulaInf_equal, constMap_onTerm_con, hm_eq, stepState_eqReflLeft hcm]
      simp
    · intro t t' ψ hψ ht hinst
      obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.1 ht
      obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.1 hinst
      obtain ⟨i, hi⟩ := mem_list_iff_exists_getElem?.1 hn₁
      obtain ⟨j, hj⟩ := mem_list_iff_exists_getElem?.1 hn₂
      rw [LHom.onBoundedFormulaInf_equal] at hi
      rw [onBoundedFormulaInf_inst] at hj
      let ψ' := (constMap L fwd).onBoundedFormulaInf ψ
      have hψ' : ψ'.IsAtomic := isAtomic_onBoundedFormulaInf _ hψ
      obtain ⟨m, hm, hm_eq⟩ := fire (N := max n₁ n₂) (.eqSubstLeft i j ⟨ψ', hψ'⟩)
      have him := getElem?_chainSeq_left (le_trans (le_max_left n₁ n₂) hm) hi
      have hjm := getElem?_chainSeq_left (le_trans (le_max_right n₁ n₂) hm) hj
      refine Set.mem_iUnion.2 ⟨m + 1, ?_⟩
      change (constMap L fwd).onBoundedFormulaInf (ψ.inst t') ∈ (s (m + 1)).leftSet
      rw [onBoundedFormulaInf_inst, hm_eq, stepState_eqSubstLeft him hjm]
      simp [ψ']
    · intro t
      obtain ⟨k, rfl⟩ := Term.exists_eq_con_of_isRelational t
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (e k).2
      obtain ⟨m, hm, hm_eq⟩ := fire (N := n) (.eqReflLeft (fwd k))
      have hcm : fwd k ∈ (s m).consts := (chainSeq_mono s₀ q hm).1 hn
      refine ⟨k, Set.mem_iUnion.2 ⟨m + 1, ?_⟩⟩
      change (constMap L fwd).onBoundedFormulaInf
        (equal (L.con k).term (L.con k).term : L[[ℕ]].Sentenceω) ∈ (s (m + 1)).leftSet
      rw [LHom.onBoundedFormulaInf_equal, constMap_onTerm_con, hm_eq, stepState_eqReflLeft hcm]
      simp
  have hΔ_henkin : ConsistencyProperty.HenkinComplete Δinf := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ψ₁ ψ₂ h
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
      obtain ⟨i, hi⟩ := mem_list_iff_exists_getElem?.1 hn
      obtain ⟨m, hm, hm_eq⟩ := fire (N := n) (.impRight i)
      have him := getElem?_chainSeq_right hm hi
      by_cases hsep : NoExSep (s m).consts (s m).leftSet (insert ψ₁.not (s m).rightSet)
      · left; refine Set.mem_iUnion.2 ⟨m + 1, ?_⟩
        rw [hm_eq, stepState_impRight_pos him hsep]
        simp
      · right; refine Set.mem_iUnion.2 ⟨m + 1, ?_⟩
        rw [hm_eq, stepState_impRight_neg him hsep]
        simp
    · intro ψ₁ ψ₂ h
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
      obtain ⟨i, hi⟩ := mem_list_iff_exists_getElem?.1 hn
      obtain ⟨m, hm, hm_eq⟩ := fire (N := n) (.notImpRight i)
      have him : (s m).rightList[i]? = some (.imp (.imp _ _) .falsum) :=
        getElem?_chainSeq_right hm hi
      constructor <;> refine Set.mem_iUnion.2 ⟨m + 1, ?_⟩ <;>
        rw [hm_eq, stepState_notImpRight him] <;> simp
    · intro ψs h k
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
      obtain ⟨i, hi⟩ := mem_list_iff_exists_getElem?.1 hn
      obtain ⟨m, hm, hm_eq⟩ := fire (N := n) (.iInfRight i k)
      have him := getElem?_chainSeq_right hm hi
      refine Set.mem_iUnion.2 ⟨m + 1, ?_⟩
      rw [hm_eq, stepState_iInfRight him]
      simp
    · intro ψs h
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
      obtain ⟨i, hi⟩ := mem_list_iff_exists_getElem?.1 hn
      obtain ⟨m, hm, hm_eq⟩ := fire (N := n) (.notIInfRight i)
      have him : (s m).rightList[i]? = some (.imp (.iInf _) .falsum) :=
        getElem?_chainSeq_right hm hi
      have hmem : (BoundedFormulaInf.iInf ψs).not ∈ (s m).rightList := List.mem_of_getElem? him
      have hex : ∃ k, NoExSep (s m).consts (s m).leftSet (insert (ψs k).not (s m).rightSet) :=
        noExSep_exists_insert_right (hvalid m).no_sep _ (Theoryω.entails_iff.2 fun _ _ _ hM =>
          SentenceInf.realize_iSup.2 (hM.realize_of_not_iInf_mem hmem))
      refine ⟨hex.choose, Set.mem_iUnion.2 ⟨m + 1, ?_⟩⟩
      rw [hm_eq, stepState_notIInfRight him hex]
      simp
    · intro ψs h
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
      obtain ⟨i, hi⟩ := mem_list_iff_exists_getElem?.1 hn
      obtain ⟨m, hm, hm_eq⟩ := fire (N := n) (.iSupRight i)
      have him := getElem?_chainSeq_right hm hi
      have hmem : BoundedFormulaInf.iSup ψs ∈ (s m).rightList := List.mem_of_getElem? him
      have hex : ∃ k, NoExSep (s m).consts (s m).leftSet (insert (ψs k) (s m).rightSet) :=
        noExSep_exists_insert_right (hvalid m).no_sep _ (Theoryω.entails_of_mem hmem)
      refine ⟨hex.choose, Set.mem_iUnion.2 ⟨m + 1, ?_⟩⟩
      rw [hm_eq, stepState_iSupRight him hex]
      simp
    · intro ψs h k
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
      obtain ⟨i, hi⟩ := mem_list_iff_exists_getElem?.1 hn
      obtain ⟨m, hm, hm_eq⟩ := fire (N := n) (.notISupRight i k)
      have him : (s m).rightList[i]? = some (.imp (.iSup _) .falsum) :=
        getElem?_chainSeq_right hm hi
      refine Set.mem_iUnion.2 ⟨m + 1, ?_⟩
      rw [hm_eq, stepState_notISupRight him]
      simp
    · intro ψ h c
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
      obtain ⟨i, hi⟩ := mem_list_iff_exists_getElem?.1 hn
      obtain ⟨m, hm, hm_eq⟩ := fire (N := n) (.allRight i c)
      have him := getElem?_chainSeq_right hm hi
      refine Set.mem_iUnion.2 ⟨m + 1, ?_⟩
      rw [hm_eq, stepState_allRight him]
      simp
    · intro ψ h
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
      obtain ⟨i, hi⟩ := mem_list_iff_exists_getElem?.1 hn
      obtain ⟨m, hm, hm_eq⟩ := fire (N := n) (.notAllRight i)
      have him : (s m).rightList[i]? = some (.imp (.all _) .falsum) :=
        getElem?_chainSeq_right hm hi
      have hf := (hvalid m).exists_fresh
      refine ⟨hf.choose, Set.mem_iUnion.2 ⟨m + 1, ?_⟩⟩
      rw [hm_eq, stepState_notAllRight him hf]
      simp
    · intro t
      obtain ⟨c, rfl⟩ := Term.exists_eq_con_of_isRelational t
      obtain ⟨m, _, hm_eq⟩ := fire (N := 0) (.eqReflRight c)
      refine Set.mem_iUnion.2 ⟨m + 1, ?_⟩
      rw [hm_eq, stepState_eqReflRight]
      simp
    · intro t t' ψ hψ ht hinst
      obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.1 ht
      obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.1 hinst
      obtain ⟨i, hi⟩ := mem_list_iff_exists_getElem?.1 hn₁
      obtain ⟨j, hj⟩ := mem_list_iff_exists_getElem?.1 hn₂
      obtain ⟨m, hm, hm_eq⟩ := fire (N := max n₁ n₂) (.eqSubstRight i j ⟨ψ, hψ⟩)
      have him := getElem?_chainSeq_right (le_trans (le_max_left n₁ n₂) hm) hi
      have hjm := getElem?_chainSeq_right (le_trans (le_max_right n₁ n₂) hm) hj
      refine Set.mem_iUnion.2 ⟨m + 1, ?_⟩
      rw [hm_eq, stepState_eqSubstRight him hjm]
      simp
    · intro t
      obtain ⟨c, rfl⟩ := Term.exists_eq_con_of_isRelational t
      obtain ⟨m, _, hm_eq⟩ := fire (N := 0) (.eqReflRight c)
      refine ⟨c, Set.mem_iUnion.2 ⟨m + 1, ?_⟩⟩
      rw [hm_eq, stepState_eqReflRight]
      simp
  have hatom_agree : ∀ (α : L[[ℕ]].Sentenceω), α.IsAtomic → α.constantSupport ⊆ Cinf →
      (α ∈ Γinf ↔ α ∈ Δinf) := by
    intro α hα hsupp
    have hfin : α.constantSupport.Finite := by
      cases hα with
      | equal t₁ t₂ =>
        rw [constantSupport_equal]
        exact t₁.finite_constantSupport.union t₂.finite_constantSupport
      | rel R ts =>
        rw [constantSupport_rel]
        exact Set.finite_iUnion fun i => (ts i).finite_constantSupport
    have hexN : ∃ N : ℕ, α.constantSupport ⊆ ((s N).consts : Set ℕ) := by
      have hfin_sub : ∀ c ∈ hfin.toFinset, ∃ n, c ∈ (s n).consts := fun c hc =>
        Set.mem_iUnion.1 (hsupp (hfin.mem_toFinset.1 hc))
      choose fn hfn using hfin_sub
      refine ⟨hfin.toFinset.sup (fun c => if h : c ∈ hfin.toFinset then fn c h else 0),
        fun c hc => ?_⟩
      have hc' : c ∈ hfin.toFinset := hfin.mem_toFinset.2 hc
      have hle : fn c hc' ≤
          hfin.toFinset.sup (fun d => if h : d ∈ hfin.toFinset then fn d h else 0) := by
        have hsup := Finset.le_sup (f := fun d =>
          if h : d ∈ hfin.toFinset then fn d h else 0) hc'
        split_ifs at hsup
        exact hsup
      exact (chainSeq_mono s₀ q hle).1 (hfn c hc')
    obtain ⟨N, hN⟩ := hexN
    obtain ⟨m, hm, hm_eq⟩ := fire (N := N) (.decideAtom ⟨α, hα⟩)
    have hcm : α.constantSupport ⊆ ((s m).consts : Set ℕ) :=
      hN.trans (Finset.coe_subset.2 (chainSeq_mono s₀ q hm).1)
    by_cases hsep : NoExSep (s m).consts (insert α (s m).leftSet) (insert α (s m).rightSet)
    · have h1 : α ∈ Γinf :=
        Set.mem_iUnion.2 ⟨m + 1, by rw [hm_eq, stepState_decideAtom_pos hcm hsep]; simp⟩
      have h2 : α ∈ Δinf :=
        Set.mem_iUnion.2 ⟨m + 1, by rw [hm_eq, stepState_decideAtom_pos hcm hsep]; simp⟩
      exact ⟨fun _ => h2, fun _ => h1⟩
    · have hn1 : α.not ∈ Γinf :=
        Set.mem_iUnion.2 ⟨m + 1, by rw [hm_eq, stepState_decideAtom_neg hcm hsep]; simp⟩
      have hn2 : α.not ∈ Δinf :=
        Set.mem_iUnion.2 ⟨m + 1, by rw [hm_eq, stepState_decideAtom_neg hcm hsep]; simp⟩
      constructor
      · intro hα1
        obtain ⟨n₁, h₁⟩ := Set.mem_iUnion.1 hα1
        obtain ⟨n₂, h₂⟩ := Set.mem_iUnion.1 hn1
        exact ((not_mem_of_noExSep_left (hvalid (max n₁ n₂)).no_sep).2 α
          ((chainSeq_mono s₀ q (le_max_left n₁ n₂)).2.1.mem h₁)
          ((chainSeq_mono s₀ q (le_max_right n₁ n₂)).2.1.mem h₂)).elim
      · intro hα2
        exact (hΔ_con α hα2 hn2).elim
  let A₀ := hΓ_henkin.TermModel
  let B₀ := hΔ_henkin.TermModel
  have hA₀_model : Γnat.Model A₀ := hΓ_henkin.model hΓ_bot hΓ_con
  have hB₀_model : Δinf.Model B₀ := hΔ_henkin.model hΔ_bot hΔ_con
  let f₀_fun : A₀ → B₀ := fun a => (L.con (fwd (hΓ_henkin.con_surjective a).choose) : B₀)
  have hf₀_con (k : ℕ) : f₀_fun (L.con k : A₀) = (L.con (fwd k) : B₀) := by
    let k' := (hΓ_henkin.con_surjective (L.con k : A₀)).choose
    have hk' : (L.con k' : A₀) = (L.con k : A₀) :=
      (hΓ_henkin.con_surjective (L.con k : A₀)).choose_spec
    rw [hΓ_henkin.con_eq_con_iff] at hk'
    change (constMap L fwd).onBoundedFormulaInf (equal (L.con k').term (L.con k).term) ∈ Γinf
      at hk'
    rw [LHom.onBoundedFormulaInf_equal, constMap_onTerm_con, constMap_onTerm_con] at hk'
    have hΔeq : (equal (L.con (fwd k')).term (L.con (fwd k)).term : L[[ℕ]].Sentenceω) ∈ Δinf :=
      (hatom_agree _ (.equal _ _) (by
        simp only [constantSupport_equal, Set.union_subset_iff, Term.constantSupport_con,
          Set.singleton_subset_iff]
        exact ⟨(e k').2, (e k).2⟩)).1 hk'
    exact hΔ_henkin.con_eq_con_iff.2 hΔeq
  let : L.Structure A₀ := g.reduct A₀
  let : L.Structure B₀ := g.reduct B₀
  have hf₀_inj : Function.Injective f₀_fun := by
    intro a₁ a₂ heq
    obtain ⟨k₁, rfl⟩ := hΓ_henkin.con_surjective a₁
    obtain ⟨k₂, rfl⟩ := hΓ_henkin.con_surjective a₂
    rw [hf₀_con, hf₀_con, hΔ_henkin.con_eq_con_iff] at heq
    have hΓeq : (equal (L.con (fwd k₁)).term (L.con (fwd k₂)).term : L[[ℕ]].Sentenceω) ∈ Γinf :=
      (hatom_agree _ (.equal _ _) (by
        simp only [constantSupport_equal, Set.union_subset_iff, Term.constantSupport_con,
          Set.singleton_subset_iff]
        exact ⟨(e k₁).2, (e k₂).2⟩)).2 heq
    have hk : (equal (L.con k₁).term (L.con k₂).term : L[[ℕ]].Sentenceω) ∈ Γnat := by
      change (constMap L fwd).onBoundedFormulaInf _ ∈ Γinf
      simpa [constMap_onTerm_con] using hΓeq
    exact hΓ_henkin.con_eq_con_iff.2 hk
  let f₀ : A₀ ↪[L] B₀ :=
    { toFun := f₀_fun
      inj' := hf₀_inj
      map_fun' := fun f => isEmptyElim f
      map_rel' := by
        intro n R xs
        choose ks hks using fun i => hΓ_henkin.con_surjective (xs i)
        have hxs : xs = fun i => (L.con (ks i) : A₀) := funext fun i => (hks i).symm
        rw [hxs]
        have hfxs : (f₀_fun ∘ fun i => (L.con (ks i) : A₀)) =
            fun i => (L.con (fwd (ks i)) : B₀) := funext fun i => hf₀_con (ks i)
        rw [hfxs]
        have hA_rel : (g.reduct A₀).RelMap R (fun i => (L.con (ks i) : A₀)) ↔
            (rel (g.onRelation R) (fun i => (L.con (ks i)).term) : L[[ℕ]].Sentenceω) ∈ Γnat := by
          have := hΓ_henkin.realize_iff_mem_of_isAtomic (.rel (g.onRelation R)
            (fun i => (L.con (ks i)).term))
          simp only [SentenceInf.realize_def, FormulaInf.realize_def, realize_rel] at this
          have harg : (fun i => Term.realize (Sum.elim Empty.elim default)
              ((L.con (ks i)).term : L[[ℕ]].Term (Empty ⊕ Fin 0))) =
              fun i => (L.con (ks i) : A₀) := funext fun i => by
            simp only [Constants.term, Term.realize_func]
            exact congrArg _ (Subsingleton.elim _ _)
          rw [harg] at this
          change Structure.RelMap (g.onRelation R) _ ↔ _
          exact this
        have hB_rel : (g.reduct B₀).RelMap R (fun i => (L.con (fwd (ks i)) : B₀)) ↔
            (rel (g.onRelation R) (fun i => (L.con (fwd (ks i))).term) :
              L[[ℕ]].Sentenceω) ∈ Δinf := by
          have := hΔ_henkin.realize_iff_mem_of_isAtomic (.rel (g.onRelation R)
            (fun i => (L.con (fwd (ks i))).term))
          simp only [SentenceInf.realize_def, FormulaInf.realize_def, realize_rel] at this
          have harg : (fun i => Term.realize (Sum.elim Empty.elim default)
              ((L.con (fwd (ks i))).term : L[[ℕ]].Term (Empty ⊕ Fin 0))) =
              fun i => (L.con (fwd (ks i)) : B₀) := funext fun i => by
            simp only [Constants.term, Term.realize_func]
            exact congrArg _ (Subsingleton.elim _ _)
          rw [harg] at this
          change Structure.RelMap (g.onRelation R) _ ↔ _
          exact this
        rw [hA_rel, hB_rel]
        have heq_form : (constMap L fwd).onBoundedFormulaInf
            (rel (g.onRelation R) (fun i => (L.con (ks i)).term) : L[[ℕ]].Sentenceω) =
            rel (g.onRelation R) (fun i => (L.con (fwd (ks i))).term) := by
          rw [LHom.onBoundedFormulaInf_rel]
          congr 1
          funext i
          exact constMap_onTerm_con L fwd (ks i)
        change _ ↔ (constMap L fwd).onBoundedFormulaInf _ ∈ Γinf
        rw [heq_form]
        exact (hatom_agree _ (.rel _ _) (by
          rw [constantSupport_rel]
          exact Set.iUnion_subset fun i => by
            simp only [Term.constantSupport_con, Set.singleton_subset_iff]
            exact (e (ks i)).2)).symm }
  let eA : A₀ ≃ ULift.{max u v} A₀ := Equiv.ulift.symm
  let eB : B₀ ≃ ULift.{max u v} B₀ := Equiv.ulift.symm
  let : L.Structure (ULift.{max u v} A₀) := eA.inducedStructure
  let : L.Structure (ULift.{max u v} B₀) := eB.inducedStructure
  let gA : A₀ ≃[L] ULift.{max u v} A₀ := eA.inducedStructureEquiv
  let gB : B₀ ≃[L] ULift.{max u v} B₀ := eB.inducedStructureEquiv
  let f : ULift.{max u v} A₀ ↪[L] ULift.{max u v} B₀ :=
    (gB.toEmbedding.comp f₀).comp gA.symm.toEmbedding
  have hA₀_inf : SentenceInf.Realize (σ' ⊓ φ') A₀ := by
    refine hA₀_model.realize_of_mem ?_
    change (constMap L fwd).onBoundedFormulaInf (σ' ⊓ φ') ∈ Γinf
    simp only [inf_def, LHom.onBoundedFormulaInf_not, LHom.onBoundedFormulaInf_imp]
    dsimp only [σ', φ', g]
    rw [constMap_onBoundedFormulaInf_onLhom, constMap_onBoundedFormulaInf_onLhom]
    exact Set.mem_iUnion.2 ⟨0, by simp [s, s₀, σ', φ', g, inf_def]⟩
  have hB₀_inf : SentenceInf.Realize (σ' ⊓ φ'.not) B₀ := by
    refine hB₀_model.realize_of_mem ?_
    exact Set.mem_iUnion.2 ⟨0, by simp [s, s₀]⟩
  rw [SentenceInf.realize_inf] at hA₀_inf hB₀_inf
  have hσA₀ : SentenceInf.Realize σ A₀ :=
    (LHom.realize_sentenceInf_onBoundedFormulaInf g σ).1 hA₀_inf.1
  have hφA₀ : SentenceInf.Realize φ A₀ :=
    (LHom.realize_sentenceInf_onBoundedFormulaInf g φ).1 hA₀_inf.2
  have hσB₀ : SentenceInf.Realize σ B₀ :=
    (LHom.realize_sentenceInf_onBoundedFormulaInf g σ).1 hB₀_inf.1
  have hφB₀ : ¬ SentenceInf.Realize φ B₀ := by
    have := SentenceInf.realize_not.1 hB₀_inf.2
    rwa [LHom.realize_sentenceInf_onBoundedFormulaInf g φ] at this
  refine ⟨ULift.{max u v} A₀, ULift.{max u v} B₀, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨f⟩,
    (StrongHomClass.realize_sentenceInf gA σ).1 hσA₀,
    (StrongHomClass.realize_sentenceInf gB σ).1 hσB₀,
    (StrongHomClass.realize_sentenceInf gA φ).1 hφA₀, ?_⟩
  rwa [← StrongHomClass.realize_sentenceInf gB φ]

/-! ### Empty-structure evaluation and graph back-translation polarity -/

private def emptyEval {L : Language.{u, v}} :
    ∀ {n : ℕ}, L.BoundedFormulaω Empty n → L.BoundedFormulaω Empty n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .rel R ts => .rel R ts
  | _, .imp φ ψ => (emptyEval φ).imp (emptyEval ψ)
  | _, .all _ => ⊤
  | _, .iSup φs => .iSup fun i => emptyEval (φs i)
  | _, .iInf φs => .iInf fun i => emptyEval (φs i)

private theorem universalSigned_emptyEval {L : Language.{u, v}} (s : Bool) :
    ∀ {n : ℕ} (φ : L.BoundedFormulaω Empty n), universalSigned s (emptyEval φ)
  | _, .falsum => by simp [emptyEval]
  | _, .equal _ _ => by simp [emptyEval]
  | _, .rel _ _ => by simp [emptyEval]
  | _, .imp φ ψ => by
    simp [emptyEval, universalSigned_emptyEval (!s) φ, universalSigned_emptyEval s ψ]
  | _, .all _ => by simp [emptyEval]
  | _, .iSup φs => by simp [emptyEval, fun i => universalSigned_emptyEval s (φs i)]
  | _, .iInf φs => by simp [emptyEval, fun i => universalSigned_emptyEval s (φs i)]

private theorem realize_emptyEval_of_isEmpty {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [IsEmpty M] :
    ∀ {n : ℕ} (φ : L.BoundedFormulaω Empty n) (xs : Fin n → M),
      (emptyEval φ).Realize Empty.elim xs ↔ φ.Realize Empty.elim xs
  | _, .falsum, _ => Iff.rfl
  | _, .equal _ _, _ => Iff.rfl
  | _, .rel _ _, _ => Iff.rfl
  | _, .imp φ ψ, xs => by
    simp only [emptyEval, realize_imp, realize_emptyEval_of_isEmpty φ xs,
      realize_emptyEval_of_isEmpty ψ xs]
  | _, .all _, _ => by
    simp only [emptyEval, realize_top, realize_all, true_iff]
    intro y
    exact isEmptyElim y
  | _, .iSup φs, xs => by
    simp only [emptyEval, realize_iSup, fun i => realize_emptyEval_of_isEmpty (φs i) xs]
  | _, .iInf φs, xs => by
    simp only [emptyEval, realize_iInf, fun i => realize_emptyEval_of_isEmpty (φs i) xs]

private theorem isEmpty_term_of_isEmpty_functions_zero {L : Language.{u, v}}
    [h0 : IsEmpty (L.Functions 0)] : IsEmpty (L.Term (Empty ⊕ Fin 0)) :=
  ⟨fun t => by
    induction t with
    | var x =>
      rcases x with e | i
      · exact e.elim
      · exact i.elim0
    | @func k f ts ih =>
      cases k with
      | zero => exact h0.false f
      | succ k => exact ih 0⟩

@[instance_reducible]
private def emptySubstructure (L : Language.{u, v}) [h0 : IsEmpty (L.Functions 0)]
    (M : Type w) [S : L.Structure M] : L.Structure PEmpty.{w + 1} where
  funMap {k} f xs := by
    cases k with
    | zero => exact h0.elim f
    | succ k => exact (xs 0).elim
  RelMap {k} R xs := S.RelMap R (PEmpty.elim ∘ xs)

private def emptySubstructureEmb (L : Language.{u, v}) [h0 : IsEmpty (L.Functions 0)]
    (M : Type w) [S : L.Structure M] :
    @Language.Embedding L PEmpty.{w + 1} M (emptySubstructure L M) S :=
  @Language.Embedding.mk L PEmpty.{w + 1} M (emptySubstructure L M) S
    ⟨PEmpty.elim, fun a _ _ => a.elim⟩
    (fun {k} f xs => by
      cases k with
      | zero => exact h0.elim f
      | succ k => exact (xs 0).elim)
    (fun _ _ => Iff.rfl)

private theorem realize_emptyEval_iff_emptySubstructure {L : Language.{u, v}}
    [h0 : IsEmpty (L.Functions 0)] {M : Type w} [S : L.Structure M] (φ : L.Sentenceω) :
    SentenceInf.Realize (emptyEval φ) M ↔
      @SentenceInf.Realize L ℕ φ PEmpty.{w + 1} (emptySubstructure L M) := by
  let SE : L.Structure PEmpty.{w + 1} := emptySubstructure L M
  simp only [SentenceInf.realize_def, FormulaInf.realize_def]
  rw [← @realize_emptyEval_of_isEmpty L PEmpty.{w + 1} SE _ 0 φ default]
  have hempty : IsEmpty (L.Term (Empty ⊕ Fin 0)) := isEmpty_term_of_isEmpty_functions_zero
  have aux : ∀ {n : ℕ} (ψ : L.BoundedFormulaω Empty n) (xs : Fin n → M) (ys : Fin n → PEmpty),
      n = 0 →
      (@BoundedFormulaInf.Realize L ℕ Empty M S n (emptyEval ψ) Empty.elim xs ↔
        @BoundedFormulaInf.Realize L ℕ Empty PEmpty.{w + 1} SE n (emptyEval ψ) Empty.elim ys) := by
    intro n ψ xs ys hn
    induction ψ with
    | falsum => rfl
    | equal t₁ _ =>
      subst hn
      exact hempty.elim t₁
    | rel R ts =>
      subst hn
      simp only [emptyEval, realize_rel]
      have hfun : (fun i => (ts i).realize (Sum.elim Empty.elim xs)) =
          fun i => PEmpty.elim ((ts i).realize (Sum.elim Empty.elim ys)) := by
        funext i
        exact hempty.elim (ts i)
      change S.RelMap R _ ↔ S.RelMap R _
      rw [Function.comp_def, ← hfun]
    | imp ψ₁ ψ₂ ih₁ ih₂ => simp only [emptyEval, realize_imp, ih₁ xs ys hn, ih₂ xs ys hn]
    | all => simp only [emptyEval, realize_top]
    | iSup ψs ih => simp only [emptyEval, realize_iSup, fun i => ih i xs ys hn]
    | iInf ψs ih => simp only [emptyEval, realize_iInf, fun i => ih i xs ys hn]
  exact aux φ default default rfl

private theorem universalSigned_backTranslate {L : Language.{u, v}} (s : Bool)
    {α : Type*} {n : ℕ} (φ : L.graphLanguage.BoundedFormulaω α n) :
    universalSigned s φ.backTranslate ↔ universalSigned s φ := by
  induction φ generalizing s with
  | falsum => simp
  | equal => simp
  | rel R _ => cases R <;> simp
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih => simp [ih]
  | iSup φs ih => simp [ih]
  | iInf φs ih => simp [ih]

/-! ### Lifting to arbitrary languages -/

private theorem malitz_nonempty_of_preserved {L : Language.{u, v}} (φ σ : L.Sentenceω)
    (hpres : ∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] (_ : M ↪[L] N),
      SentenceInf.Realize σ M → SentenceInf.Realize σ N →
      SentenceInf.Realize φ M → SentenceInf.Realize φ N) :
    ∃ θ : L.Sentenceω, θ.IsExistential ∧
      ∀ (M : Type w) [L.Structure M] [Nonempty M],
        SentenceInf.Realize σ M → (SentenceInf.Realize φ M ↔ SentenceInf.Realize θ M) := by
  classical
  let F : Set (Σ n, L.Functions n) :=
    if h : Nonempty (L.Functions 0) then
      insert ⟨0, Classical.choice h⟩ (φ.functionsIn ∪ σ.functionsIn)
    else φ.functionsIn ∪ σ.functionsIn
  let R : Set (Σ n, L.Relations n) := φ.relationsIn ∪ σ.relationsIn
  have hF_count : Countable F := by
    by_cases h : Nonempty (L.Functions 0)
    · dsimp only [F]; rw [dite_eq_left h]
      exact ((φ.functionsIn_countable.union σ.functionsIn_countable).insert _).to_subtype
    · dsimp only [F]; rw [dite_eq_right h]
      exact (φ.functionsIn_countable.union σ.functionsIn_countable).to_subtype
  have hR_count : Countable R := (φ.relationsIn_countable.union σ.relationsIn_countable).to_subtype
  have hFφ : φ.functionsIn ⊆ F := by
    by_cases h : Nonempty (L.Functions 0)
    · dsimp only [F]; rw [dite_eq_left h]
      exact fun _ hx => Set.mem_insert_of_mem _ (.inl hx)
    · dsimp only [F]; rw [dite_eq_right h]
      exact Set.subset_union_left
  have hFσ : σ.functionsIn ⊆ F := by
    by_cases h : Nonempty (L.Functions 0)
    · dsimp only [F]; rw [dite_eq_left h]
      exact fun _ hx => Set.mem_insert_of_mem _ (.inr hx)
    · dsimp only [F]; rw [dite_eq_right h]
      exact Set.subset_union_right
  let L₀ := symbSublang F R
  let incl := symbSublangIncl F R
  let φ₀ : L₀.Sentenceω := φ.restrictSymbols hFφ Set.subset_union_left
  let σ₀ : L₀.Sentenceω := σ.restrictSymbols hFσ Set.subset_union_right
  have hφ₀ : incl.onBoundedFormulaInf φ₀ = φ :=
    onBoundedFormulaInf_restrictSymbols φ hFφ Set.subset_union_left
  have hσ₀ : incl.onBoundedFormulaInf σ₀ = σ :=
    onBoundedFormulaInf_restrictSymbols σ hFσ Set.subset_union_right
  let φ_g : L₀.graphLanguage.Sentenceω := φ₀.relationalize
  let σ_g : L₀.graphLanguage.Sentenceω :=
    σ₀.relationalize ⊓ graphAxiomsSentence Set.univ Set.countable_univ
  have hex_g : ∃ θ_g : L₀.graphLanguage.Sentenceω, θ_g.IsExistential ∧
      ∀ (M : Type (max u v)) [L₀.graphLanguage.Structure M] [Nonempty M],
        SentenceInf.Realize σ_g M → (SentenceInf.Realize φ_g M ↔ SentenceInf.Realize θ_g M) := by
    by_contra hno
    obtain ⟨A_g, B_g, _, _, _, _, ⟨emb_g⟩, hσA_g, hσB_g, hφA_g, hφB_g⟩ :=
      malitzChainRelCore φ_g σ_g hno
    rw [SentenceInf.realize_inf] at hσA_g hσB_g
    have hAxA : (graphAxioms (Set.univ : Set (Σ n, L₀.Functions n))).Model A_g :=
      model_graphAxioms_iff.2 fun ⟨k, f⟩ _ =>
        (realize_graphAxiomsSentence Set.univ Set.countable_univ).1 hσA_g.2 f (Set.mem_univ _)
    have hAxB : (graphAxioms (Set.univ : Set (Σ n, L₀.Functions n))).Model B_g :=
      model_graphAxioms_iff.2 fun ⟨k, f⟩ _ =>
        (realize_graphAxiomsSentence Set.univ Set.countable_univ).1 hσB_g.2 f (Set.mem_univ _)
    let A₀ : L₀.Structure A_g := reconstructStructure L₀ A_g
    let B₀ : L₀.Structure B_g := reconstructStructure L₀ B_g
    let emb₀ : @Language.Embedding L₀ A_g B_g A₀ B₀ :=
      { toFun := emb_g
        inj' := emb_g.injective
        map_fun' := fun {k} f xs => by
          have huniqA := model_graphAxioms_iff.1 hAxA ⟨k, f⟩ (Set.mem_univ _) xs
          have huniqB := model_graphAxioms_iff.1 hAxB ⟨k, f⟩ (Set.mem_univ _) (emb_g ∘ xs)
          have hrelA : Structure.RelMap (L := L₀.graphLanguage) (GraphRelation.graph f)
              (Fin.snoc xs (A₀.funMap f xs)) :=
            (funMap_reconstructStructure_eq_iff huniqA).1 rfl
          have hrelB : Structure.RelMap (L := L₀.graphLanguage) (GraphRelation.graph f)
              (Fin.snoc (emb_g ∘ xs) (emb_g (A₀.funMap f xs))) := by
            have := (emb_g.map_rel (GraphRelation.graph f) (Fin.snoc xs (A₀.funMap f xs))).2 hrelA
            rwa [show emb_g ∘ Fin.snoc xs (A₀.funMap f xs) =
              Fin.snoc (emb_g ∘ xs) (emb_g (A₀.funMap f xs)) from (Fin.comp_snoc _ _ _)] at this
          exact ((funMap_reconstructStructure_eq_iff huniqB).2 hrelB).symm
        map_rel' := fun R xs => by
          change B₀.RelMap R (emb_g ∘ xs) ↔ A₀.RelMap R xs
          rw [relMap_reconstructStructure, relMap_reconstructStructure]
          exact emb_g.map_rel (.base R) xs }
    let a₀ : A_g := Classical.arbitrary A_g
    let SA : L.Structure A_g :=
      { funMap := fun {k} f xs =>
          if hf : ⟨k, f⟩ ∈ F then A₀.funMap ⟨f, hf⟩ xs else a₀
        RelMap := fun {k} r xs =>
          if hr : ⟨k, r⟩ ∈ R then A₀.RelMap ⟨r, hr⟩ xs else False }
    let SB : L.Structure B_g :=
      { funMap := fun {k} f xs =>
          if hf : ⟨k, f⟩ ∈ F then B₀.funMap ⟨f, hf⟩ xs else emb_g a₀
        RelMap := fun {k} r xs =>
          if hr : ⟨k, r⟩ ∈ R then B₀.RelMap ⟨r, hr⟩ xs else False }
    have hexpA : @LHom.IsExpansionOn L₀ L incl A_g A₀ SA :=
      @LHom.IsExpansionOn.mk L₀ L incl A_g A₀ SA
        (fun f xs => by
          change dite _ _ _ = _
          simp only [incl, symbSublangIncl_onFunction]
          rw [dite_eq_left f.2])
        (fun r xs => propext (by
          change dite _ _ _ ↔ _
          simp only [incl, symbSublangIncl_onRelation]
          rw [dite_eq_left r.2]))
    have hexpB : @LHom.IsExpansionOn L₀ L incl B_g B₀ SB :=
      @LHom.IsExpansionOn.mk L₀ L incl B_g B₀ SB
        (fun f xs => by
          change dite _ _ _ = _
          simp only [incl, symbSublangIncl_onFunction]
          rw [dite_eq_left f.2])
        (fun r xs => propext (by
          change dite _ _ _ ↔ _
          simp only [incl, symbSublangIncl_onRelation]
          rw [dite_eq_left r.2]))
    let emb : @Language.Embedding L A_g B_g SA SB :=
      { toFun := emb_g
        inj' := emb_g.injective
        map_fun' := fun {k} f xs => by
          change emb_g (if hf : ⟨k, f⟩ ∈ F then A₀.funMap ⟨f, hf⟩ xs else a₀) =
            if hf : ⟨k, f⟩ ∈ F then B₀.funMap ⟨f, hf⟩ (emb_g ∘ xs) else emb_g a₀
          split_ifs with hf
          · exact emb₀.map_fun ⟨f, hf⟩ xs
          · rfl
        map_rel' := fun {k} r xs => by
          change (if hr : ⟨k, r⟩ ∈ R then B₀.RelMap ⟨r, hr⟩ (emb_g ∘ xs) else False) ↔
            (if hr : ⟨k, r⟩ ∈ R then A₀.RelMap ⟨r, hr⟩ xs else False)
          split_ifs with hr
          · exact emb₀.map_rel ⟨r, hr⟩ xs
          · exact Iff.rfl }
    have hσA₀ : @SentenceInf.Realize L₀ ℕ σ₀ A_g A₀ := by
      rw [SentenceInf.realize_def, FormulaInf.realize_def]
      rw [SentenceInf.realize_def, FormulaInf.realize_def] at hσA_g
      exact (BoundedFormulaInf.realize_relationalize_reconstructStructure (M := A_g)
        σ₀ hAxA (Set.subset_univ _) Empty.elim default).1 hσA_g.1
    have hφA₀ : @SentenceInf.Realize L₀ ℕ φ₀ A_g A₀ := by
      rw [SentenceInf.realize_def, FormulaInf.realize_def]
      rw [SentenceInf.realize_def, FormulaInf.realize_def] at hφA_g
      exact (BoundedFormulaInf.realize_relationalize_reconstructStructure (M := A_g)
        φ₀ hAxA (Set.subset_univ _) Empty.elim default).1 hφA_g
    have hσB₀ : @SentenceInf.Realize L₀ ℕ σ₀ B_g B₀ := by
      rw [SentenceInf.realize_def, FormulaInf.realize_def]
      rw [SentenceInf.realize_def, FormulaInf.realize_def] at hσB_g
      exact (BoundedFormulaInf.realize_relationalize_reconstructStructure (M := B_g)
        σ₀ hAxB (Set.subset_univ _) Empty.elim default).1 hσB_g.1
    have hφB₀ : ¬ @SentenceInf.Realize L₀ ℕ φ₀ B_g B₀ := by
      intro h
      apply hφB_g
      rw [SentenceInf.realize_def, FormulaInf.realize_def] at h ⊢
      exact (BoundedFormulaInf.realize_relationalize_reconstructStructure (M := B_g)
        φ₀ hAxB (Set.subset_univ _) Empty.elim default).2 h
    have hσA : @SentenceInf.Realize L ℕ σ A_g SA := by
      rwa [← hσ₀, @LHom.realize_sentenceInf_onBoundedFormulaInf L₀ L ℕ incl A_g A₀ SA hexpA]
    have hφA : @SentenceInf.Realize L ℕ φ A_g SA := by
      rwa [← hφ₀, @LHom.realize_sentenceInf_onBoundedFormulaInf L₀ L ℕ incl A_g A₀ SA hexpA]
    have hσB : @SentenceInf.Realize L ℕ σ B_g SB := by
      rwa [← hσ₀, @LHom.realize_sentenceInf_onBoundedFormulaInf L₀ L ℕ incl B_g B₀ SB hexpB]
    have hφB : ¬ @SentenceInf.Realize L ℕ φ B_g SB := by
      rwa [← hφ₀, @LHom.realize_sentenceInf_onBoundedFormulaInf L₀ L ℕ incl B_g B₀ SB hexpB]
    exact hφB (@hpres A_g B_g SA SB emb hσA hσB hφA)
  obtain ⟨θ_g, hθ_g_ex, hθ_g_eq⟩ := hex_g
  let θ : L.Sentenceω := incl.onBoundedFormulaInf θ_g.backTranslate
  refine ⟨θ, ?_, fun M _ _ hσM => ?_⟩
  · dsimp only [IsExistential] at hθ_g_ex ⊢
    rw [LHom.universalSigned_onBoundedFormulaInf, universalSigned_backTranslate]
    exact hθ_g_ex
  · let M₀ : L₀.Structure M := incl.reduct M
    have hσ₀M : @SentenceInf.Realize L₀ ℕ σ₀ M M₀ := by
      have := hσM
      rwa [← hσ₀, @LHom.realize_sentenceInf_onBoundedFormulaInf L₀ L ℕ incl M M₀ _
        (LHom.isExpansionOn_reduct incl M)] at this
    have hφ₀M : SentenceInf.Realize φ M ↔ @SentenceInf.Realize L₀ ℕ φ₀ M M₀ := by
      rw [← hφ₀, @LHom.realize_sentenceInf_onBoundedFormulaInf L₀ L ℕ incl M M₀ _
        (LHom.isExpansionOn_reduct incl M)]
    have hθ₀M : SentenceInf.Realize θ M ↔ @SentenceInf.Realize L₀ ℕ θ_g.backTranslate M M₀ :=
      @LHom.realize_sentenceInf_onBoundedFormulaInf L₀ L ℕ incl M M₀ _
        (LHom.isExpansionOn_reduct incl M) θ_g.backTranslate
    rw [hφ₀M, hθ₀M]
    let Mg : L₀.graphLanguage.Structure M := graphExpansion L₀ M
    have hσgM : @SentenceInf.Realize L₀.graphLanguage ℕ σ_g M Mg := by
      refine (@SentenceInf.realize_inf L₀.graphLanguage ℕ M Mg _ _).2 ⟨?_, ?_⟩
      · simp only [SentenceInf.realize_def, FormulaInf.realize_def] at hσ₀M ⊢
        exact (BoundedFormulaInf.realize_relationalize (L := L₀) (M := M) σ₀
          Empty.elim default).2 hσ₀M
      · exact realize_graphAxiomsSentence_graphExpansion Set.univ Set.countable_univ M
    have hφgM : @SentenceInf.Realize L₀ ℕ φ₀ M M₀ ↔
        @SentenceInf.Realize L₀.graphLanguage ℕ φ_g M Mg := by
      simp only [SentenceInf.realize_def, FormulaInf.realize_def]
      exact (BoundedFormulaInf.realize_relationalize (L := L₀) (M := M) φ₀
        Empty.elim default).symm
    have hθgM : @SentenceInf.Realize L₀ ℕ θ_g.backTranslate M M₀ ↔
        @SentenceInf.Realize L₀.graphLanguage ℕ θ_g M Mg := by
      simp [SentenceInf.realize_def, FormulaInf.realize_def, Mg]
    rw [hφgM, hθgM]
    constructor
    · intro hφg
      by_contra hθg
      let Tg : L₀.graphLanguage.Theoryω := {σ_g, φ_g, θ_g.not}
      have hTgM : @Theoryω.Model L₀.graphLanguage Tg M Mg := by
        simp [Tg, Theoryω.model_insert_iff, Theoryω.model_singleton_iff, hσgM, hφg, hθg]
      obtain ⟨K, iK, _, hKne, hTgK⟩ :=
        @Theoryω.Model.exists_countable_model.{u, max u v, w, max u v}
          L₀.graphLanguage Tg (by simp [Tg]) M Mg _ hTgM
      have hKσ := hTgK.realize_of_mem (Set.mem_insert _ _)
      have hKφ := hTgK.realize_of_mem (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have hKθ := SentenceInf.realize_not.1
        (hTgK.realize_of_mem (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_singleton _))))
      exact hKθ ((hθ_g_eq K hKσ).1 hKφ)
    · intro hθg
      by_contra hφg
      let Tg : L₀.graphLanguage.Theoryω := {σ_g, θ_g, φ_g.not}
      have hTgM : @Theoryω.Model L₀.graphLanguage Tg M Mg := by
        simp [Tg, Theoryω.model_insert_iff, Theoryω.model_singleton_iff, hσgM, hθg, hφg]
      obtain ⟨K, iK, _, hKne, hTgK⟩ :=
        @Theoryω.Model.exists_countable_model.{u, max u v, w, max u v}
          L₀.graphLanguage Tg (by simp [Tg]) M Mg _ hTgM
      have hKσ := hTgK.realize_of_mem (Set.mem_insert _ _)
      have hKθ := hTgK.realize_of_mem (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have hKφ := SentenceInf.realize_not.1
        (hTgK.realize_of_mem (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_singleton _))))
      exact hKφ ((hθ_g_eq K hKσ).2 hKθ)

/-- **Malitz preservation theorem.** Let `φ` and `σ` be
`L_{ω₁ω}` sentences over an arbitrary first-order language `L`. Then `φ` is preserved upwards
under `L`-embeddings between models of `σ` if and only if there exists an existential `L_{ω₁ω}`
sentence `θ` such that `σ ⊨ φ ↔ θ`. -/
theorem malitz_preservation {L : Language.{u, v}} (φ σ : L.Sentenceω) :
    (∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] (_ : M ↪[L] N),
      SentenceInf.Realize σ M → SentenceInf.Realize σ N →
      SentenceInf.Realize φ M → SentenceInf.Realize φ N) ↔
    ∃ θ : L.Sentenceω, θ.IsExistential ∧
      ∀ (M : Type w) [L.Structure M],
        SentenceInf.Realize σ M → (SentenceInf.Realize φ M ↔ SentenceInf.Realize θ M) := by
  constructor
  · intro hpres
    obtain ⟨θ₁, hθ₁_ex, hθ₁_eq⟩ := malitz_nonempty_of_preserved.{u, v, w} φ σ hpres
    by_cases h0 : Nonempty (L.Functions 0)
    · refine ⟨θ₁, hθ₁_ex, fun M _ hσ => ?_⟩
      have : Nonempty M := ⟨Structure.funMap (Classical.choice h0) finZeroElim⟩
      exact hθ₁_eq M hσ
    · refine ⟨(θ₁ ⊓ (⊤ : L.BoundedFormulaω Empty 1).ex) ⊔ (emptyEval σ ⊓ emptyEval φ),
        ?_, fun M _ hσ => ?_⟩
      · simp [hθ₁_ex, universalSigned_emptyEval]
      · rcases isEmpty_or_nonempty M with _ | _
        · have hnot : ¬ SentenceInf.Realize (⊤ : L.BoundedFormulaω Empty 1).ex M := by
            simp only [SentenceInf.realize_def, FormulaInf.realize_def, realize_ex, realize_top]
            rintro ⟨y, _⟩
            exact isEmptyElim y
          simp only [SentenceInf.realize_sup, SentenceInf.realize_inf, hnot, and_false, false_or]
          simp only [SentenceInf.realize_def, FormulaInf.realize_def, realize_emptyEval_of_isEmpty]
          rw [← FormulaInf.realize_def, ← SentenceInf.realize_def, ← FormulaInf.realize_def,
            ← SentenceInf.realize_def]
          simp [hσ]
        · have hexT : SentenceInf.Realize (⊤ : L.BoundedFormulaω Empty 1).ex M := by
            simp [SentenceInf.realize_def, FormulaInf.realize_def]
          simp only [SentenceInf.realize_sup, SentenceInf.realize_inf, hexT, and_true]
          rw [hθ₁_eq M hσ]
          refine ⟨fun h => .inl h, fun h => h.elim id fun ⟨hσe, hφe⟩ => ?_⟩
          have h0' : IsEmpty (L.Functions 0) := ⟨fun f => h0 ⟨f⟩⟩
          by_contra hθ₁
          have hφM : ¬ SentenceInf.Realize φ M := fun hφ => hθ₁ ((hθ₁_eq M hσ).1 hφ)
          let T : L.Theoryω := {σ, emptyEval σ, emptyEval φ, φ.not}
          have hTM : T.Model M := by
            simp [T, Theoryω.model_insert_iff, Theoryω.model_singleton_iff, hσ, hσe, hφe, hφM]
          obtain ⟨N, _, _, hNne, hTN⟩ :=
            Theoryω.Model.exists_countable_model.{u, v, w, max u v} (by simp [T]) hTM
          have hNσ : SentenceInf.Realize σ N :=
            hTN.realize_of_mem (Set.mem_insert _ _)
          have hNσe : SentenceInf.Realize (emptyEval σ) N :=
            hTN.realize_of_mem (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          have hNφe : SentenceInf.Realize (emptyEval φ) N :=
            hTN.realize_of_mem
              (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
          have hNφ : ¬ SentenceInf.Realize φ N :=
            SentenceInf.realize_not.1
              (hTN.realize_of_mem (Set.mem_insert_of_mem _
                (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
          let EN := @emptySubstructure L h0' N _
          have hEσ : @SentenceInf.Realize L ℕ σ PEmpty.{max u v + 1} EN :=
            (@realize_emptyEval_iff_emptySubstructure L h0' N _ σ).1 hNσe
          have hEφ : @SentenceInf.Realize L ℕ φ PEmpty.{max u v + 1} EN :=
            (@realize_emptyEval_iff_emptySubstructure L h0' N _ φ).1 hNφe
          exact hNφ (@hpres PEmpty.{max u v + 1} N EN _
            (@emptySubstructureEmb L h0' N _) hEσ hNσ hEφ)
  · rintro ⟨θ, hθ_ex, hθ_eq⟩ M N _ _ f hσM hσN hφM
    have hE_empty : ∀ (K : Type (max u v)) [L.Structure K] [IsEmpty K],
        SentenceInf.Realize σ K → (SentenceInf.Realize φ K ↔ SentenceInf.Realize θ K) := by
      intro K _ _ hσK
      let eK : K ≃ PEmpty.{w + 1} := Equiv.equivOfIsEmpty K PEmpty.{w + 1}
      let : L.Structure PEmpty.{w + 1} := eK.inducedStructure
      let gK : K ≃[L] PEmpty.{w + 1} := eK.inducedStructureEquiv
      rw [StrongHomClass.realize_sentenceInf gK φ, StrongHomClass.realize_sentenceInf gK θ]
      exact hθ_eq PEmpty.{w + 1} ((StrongHomClass.realize_sentenceInf gK σ).1 hσK)
    have hE_nonempty : ∀ (K : Type (max u v)) [L.Structure K] [Nonempty K],
        SentenceInf.Realize σ K → (SentenceInf.Realize φ K ↔ SentenceInf.Realize θ K) := by
      intro K _ _ hσK
      constructor
      · intro hφK
        by_contra hθK
        let T : L.Theoryω := {σ, φ, θ.not}
        have hTK : T.Model K := by
          simp [T, Theoryω.model_insert_iff, Theoryω.model_singleton_iff, hσK, hφK, hθK]
        obtain ⟨K', _, _, _, hTK'⟩ :=
          Theoryω.Model.exists_countable_model.{u, v, max u v, w} (by simp [T]) hTK
        have hK'σ := hTK'.realize_of_mem (Set.mem_insert _ _)
        have hK'φ := hTK'.realize_of_mem (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        have hK'θ := SentenceInf.realize_not.1
          (hTK'.realize_of_mem (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_singleton _))))
        exact hK'θ ((hθ_eq K' hK'σ).1 hK'φ)
      · intro hθK
        by_contra hφK
        let T : L.Theoryω := {σ, θ, φ.not}
        have hTK : T.Model K := by
          simp [T, Theoryω.model_insert_iff, Theoryω.model_singleton_iff, hσK, hθK, hφK]
        obtain ⟨K', _, _, _, hTK'⟩ :=
          Theoryω.Model.exists_countable_model.{u, v, max u v, w} (by simp [T]) hTK
        have hK'σ := hTK'.realize_of_mem (Set.mem_insert _ _)
        have hK'θ := hTK'.realize_of_mem (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        have hK'φ := SentenceInf.realize_not.1
          (hTK'.realize_of_mem (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_singleton _))))
        exact hK'φ ((hθ_eq K' hK'σ).2 hK'θ)
    have hθM : SentenceInf.Realize θ M := by
      rcases isEmpty_or_nonempty M with _ | _
      · exact (hE_empty M hσM).1 hφM
      · exact (hE_nonempty M hσM).1 hφM
    have hθN : SentenceInf.Realize θ N := hθ_ex.realize_sentence_embedding f hθM
    rcases isEmpty_or_nonempty N with _ | _
    · exact (hE_empty N hσN).2 hθN
    · exact (hE_nonempty N hσN).2 hθN

end Papers.arxiv_2209_05615
