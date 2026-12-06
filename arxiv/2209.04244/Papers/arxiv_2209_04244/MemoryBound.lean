module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Praveen, S. Hitarth, "Window Expressions
   for Stream Data Processing", arXiv:2209.04244v1, https://arxiv.org/abs/2209.04244v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2209_04244.StreamProcessor

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Memory Requirements of Stream Processing (Section 6)

This module formalizes Section 6 (`main.tex:1067-1355`) of arXiv:2209.04244v1 (*Window Expressions
for Stream Data Processing*): Definition 8 (`BoundedMemory`), a self-contained proof of the finite
multicolor Ramsey theorem, and the sharp repaired Section 6 characterization
`unbounded_wsi_iff_atomicPumpable`. Concrete counterexamples to the literal Section 6 Lemma are
proved in `Papers.arxiv_2209_04244.MemoryCounterexamples`.

## Main definitions

* `Papers.arxiv_2209_04244.BoundedMemory`: Definition 8 (`main.tex:1106-1115`).
* `Papers.arxiv_2209_04244.UnboundedWSI`, `Papers.arxiv_2209_04244.UnboundedPanes`:
  Unboundedness of `WindowStartIndices` and of the pane set `P`.
* `Papers.arxiv_2209_04244.LiteralPumpable`: Literal conditions 1–5 of the Section 6 Lemma
  (`main.tex:1158-1177`).
* `Papers.arxiv_2209_04244.AtomicPumpable`: Repaired conditions 1–5 plus complete atomic-type
  matching on the `k`-suffixes `w₁[:k]` and `(w₁w₂)[:k]`.

## Main results

* `Papers.arxiv_2209_04244.finite_multicolor_ramsey`: Finite multicolor Ramsey theorem on
  `Finset ℕ`.
* `Papers.arxiv_2209_04244.unbounded_wsi_iff_atomicPumpable`: Sharp repaired Section 6
  characterization — over a finite relational theory with the completion property, `UnboundedWSI`
  (equivalently `UnboundedWSI ∧ UnboundedPanes`) holds iff `AtomicPumpable` holds.
-/

public section

namespace Papers.arxiv_2209_04244

/-! ### Definition 8: Bounded Memory & Unboundedness Predicates (`main.tex:1106-1115`) -/

section BoundedMemoryDefs

variable {α Ψ Q_S Q_P Q_W : Type*} {k : ℕ} {𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ}

/-- Definition 8 (`main.tex:1106-1115`): `(PA, WA)` processes every input stream conforming to
input specifier `S` within bounded memory if both `|WindowStartIndices|` and `|P|` remain
uniformly bounded across all conforming streams and loop iterations. -/
def BoundedMemory [Fintype Q_W] (S : KSLA k 𝒜 Q_S)
    (PA : KSLA k 𝒜 Q_P) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_tot : WA.IsTotal) : Prop :=
  ∃ N₁ N₂ : ℕ, ∀ w : ℕ → α, S.ConformsTo w → ∀ t : ℕ,
    (runProcessor PA hPA_tot WA hWA_tot w t).wsiCard ≤ N₁ ∧
      (runProcessor PA hPA_tot WA hWA_tot w t).panes.length ≤ N₂

/-- Unfolding characterization of `BoundedMemory`. -/
theorem boundedMemory_iff [Fintype Q_W] (S : KSLA k 𝒜 Q_S)
    (PA : KSLA k 𝒜 Q_P) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_tot : WA.IsTotal) :
    BoundedMemory S PA hPA_tot WA hWA_tot ↔
      ∃ N₁ N₂ : ℕ, ∀ w : ℕ → α, S.ConformsTo w → ∀ t : ℕ,
        (runProcessor PA hPA_tot WA hWA_tot w t).wsiCard ≤ N₁ ∧
          (runProcessor PA hPA_tot WA hWA_tot w t).panes.length ≤ N₂ :=
  show BoundedMemory S PA hPA_tot WA hWA_tot ↔ _ from Iff.rfl

/-- Unboundedness of `WindowStartIndices` over streams conforming to `S`. -/
def UnboundedWSI [Fintype Q_W] (S : KSLA k 𝒜 Q_S)
    (PA : KSLA k 𝒜 Q_P) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_tot : WA.IsTotal) : Prop :=
  ∀ N : ℕ, ∃ w : ℕ → α, S.ConformsTo w ∧ ∃ t : ℕ,
    N ≤ (runProcessor PA hPA_tot WA hWA_tot w t).wsiCard

/-- Unfolding characterization of `UnboundedWSI`. -/
theorem unboundedWSI_iff [Fintype Q_W] (S : KSLA k 𝒜 Q_S)
    (PA : KSLA k 𝒜 Q_P) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_tot : WA.IsTotal) :
    UnboundedWSI S PA hPA_tot WA hWA_tot ↔
      ∀ N : ℕ, ∃ w : ℕ → α, S.ConformsTo w ∧ ∃ t : ℕ,
        N ≤ (runProcessor PA hPA_tot WA hWA_tot w t).wsiCard :=
  show UnboundedWSI S PA hPA_tot WA hWA_tot ↔ _ from Iff.rfl

/-- Unboundedness of the pane set `P` over streams conforming to `S`. -/
def UnboundedPanes [Fintype Q_W] (S : KSLA k 𝒜 Q_S)
    (PA : KSLA k 𝒜 Q_P) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_tot : WA.IsTotal) : Prop :=
  ∀ N : ℕ, ∃ w : ℕ → α, S.ConformsTo w ∧ ∃ t : ℕ,
    N ≤ (runProcessor PA hPA_tot WA hWA_tot w t).panes.length

/-- Unfolding characterization of `UnboundedPanes`. -/
theorem unboundedPanes_iff [Fintype Q_W] (S : KSLA k 𝒜 Q_S)
    (PA : KSLA k 𝒜 Q_P) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_tot : WA.IsTotal) :
    UnboundedPanes S PA hPA_tot WA hWA_tot ↔
      ∀ N : ℕ, ∃ w : ℕ → α, S.ConformsTo w ∧ ∃ t : ℕ,
        N ≤ (runProcessor PA hPA_tot WA hWA_tot w t).panes.length :=
  show UnboundedPanes S PA hPA_tot WA hWA_tot ↔ _ from Iff.rfl

/-- Unbounded `WindowStartIndices` always implies unbounded panes `P` (via `|WSI| ≤ |P|`). -/
theorem unboundedPanes_of_unboundedWSI [Fintype Q_W] (S : KSLA k 𝒜 Q_S)
    (PA : KSLA k 𝒜 Q_P) (hPA_det : PA.IsDeterministic) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_det : WA.IsDeterministic) (hWA_tot : WA.IsTotal)
    (h : UnboundedWSI S PA hPA_tot WA hWA_tot) :
    UnboundedPanes S PA hPA_tot WA hWA_tot := by
  intro N
  obtain ⟨w, hconf, t, ht⟩ := h N
  exact ⟨w, hconf, t,
    le_trans ht (wsiCard_le_panes_length PA hPA_det hPA_tot WA hWA_det hWA_tot w t)⟩

/-- Unbounded `WindowStartIndices` is equivalent to simultaneous unboundedness of both
`WindowStartIndices` and `P`. -/
theorem unboundedWSI_iff_unboundedWSI_and_panes [Fintype Q_W] (S : KSLA k 𝒜 Q_S)
    (PA : KSLA k 𝒜 Q_P) (hPA_det : PA.IsDeterministic) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_det : WA.IsDeterministic) (hWA_tot : WA.IsTotal) :
    UnboundedWSI S PA hPA_tot WA hWA_tot ↔
      UnboundedWSI S PA hPA_tot WA hWA_tot ∧ UnboundedPanes S PA hPA_tot WA hWA_tot :=
  ⟨fun h ↦ ⟨h, unboundedPanes_of_unboundedWSI S PA hPA_det hPA_tot WA hWA_det hWA_tot h⟩,
    fun h ↦ h.1⟩

/-- Unbounded `WindowStartIndices` implies failure of `BoundedMemory`. -/
theorem not_boundedMemory_of_unboundedWSI [Fintype Q_W] (S : KSLA k 𝒜 Q_S)
    (PA : KSLA k 𝒜 Q_P) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_tot : WA.IsTotal)
    (h : UnboundedWSI S PA hPA_tot WA hWA_tot) :
    ¬ BoundedMemory S PA hPA_tot WA hWA_tot := by
  rintro ⟨N₁, _, hbd⟩
  obtain ⟨w, hconf, t, ht⟩ := h (N₁ + 1)
  have hle := (hbd w hconf t).1
  omega

/-- Sequence of states visited by a deterministic total `k`-SLA starting at `q` while reading
`bs` (uniquely determining the transition sequence `(q_i, δ(q_i, q_{i+1}), q_{i+1})`). -/
noncomputable def runStates {Q : Type*} (M : KSLA k 𝒜 Q) (htot : M.IsTotal)
    (q : Q) : List (Fin (k + 1) → α) → List Q
  | [] => [q]
  | b :: bs => q :: runStates M htot (M.step htot q b) bs

/-- Base case of `runStates`. -/
theorem runStates_nil {Q : Type*} (M : KSLA k 𝒜 Q) (htot : M.IsTotal) (q : Q) :
    runStates M htot q [] = [q] := by rfl

/-- Cons step of `runStates`. -/
theorem runStates_cons {Q : Type*} (M : KSLA k 𝒜 Q) (htot : M.IsTotal) (q : Q)
    (b : Fin (k + 1) → α) (bs : List (Fin (k + 1) → α)) :
    runStates M htot q (b :: bs) = q :: runStates M htot (M.step htot q b) bs := by rfl

/-- Literal conditions 1–5 of the Section 6 Lemma (`main.tex:1158-1177`). -/
def LiteralPumpable (S : KSLA k 𝒜 Q_S) (hS_tot : S.IsTotal)
    (PA : KSLA k 𝒜 Q_P) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_tot : WA.IsTotal) : Prop :=
  ∃ (w₁ w₂ w₃ : List α) (s : Q_S) (p : Q_P) (q : Q_W),
    k + 1 ≤ w₁.length ∧ max 1 k ≤ w₂.length ∧ max 1 k ≤ w₃.length ∧
    ¬ WA.IsDeadState q ∧
    s ∈ S.final ∧ p ∈ PA.final ∧
    let u₁ := wordSuffix k w₁
    let u₂ := wordSuffix k (w₁ ++ w₂)
    S.Reachable S.init (blockList k w₁) s ∧
    S.Reachable s (blockList k (u₁ ++ w₂)) s ∧
    S.Reachable s (blockList k (u₂ ++ w₃)) s ∧
    PA.Reachable PA.init (blockList k w₁) p ∧
    PA.Reachable p (blockList k (u₁ ++ w₂)) p ∧
    PA.Reachable p (blockList k (u₂ ++ w₃)) p ∧
    WA.Reachable WA.init (blockList k (u₁ ++ w₂)) q ∧
    WA.Reachable q (blockList k (u₁ ++ w₂)) q ∧
    WA.Reachable q (blockList k (u₂ ++ w₃)) q ∧
    runStates S hS_tot s ((blockList k (u₁ ++ w₂)).take k) =
      runStates S hS_tot s ((blockList k (u₂ ++ w₃)).take k) ∧
    runStates PA hPA_tot p ((blockList k (u₁ ++ w₂)).take k) =
      runStates PA hPA_tot p ((blockList k (u₂ ++ w₃)).take k) ∧
    runStates WA hWA_tot q ((blockList k (u₁ ++ w₂)).take k) =
      runStates WA hWA_tot q ((blockList k (u₂ ++ w₃)).take k)

/-- Unfolding characterization of `LiteralPumpable`. -/
theorem literalPumpable_iff (S : KSLA k 𝒜 Q_S) (hS_tot : S.IsTotal)
    (PA : KSLA k 𝒜 Q_P) (hPA_tot : PA.IsTotal)
    (WA : KSLA k 𝒜 Q_W) (hWA_tot : WA.IsTotal) :
    LiteralPumpable S hS_tot PA hPA_tot WA hWA_tot ↔
      ∃ (w₁ w₂ w₃ : List α) (s : Q_S) (p : Q_P) (q : Q_W),
        k + 1 ≤ w₁.length ∧ max 1 k ≤ w₂.length ∧ max 1 k ≤ w₃.length ∧
        ¬ WA.IsDeadState q ∧
        s ∈ S.final ∧ p ∈ PA.final ∧
        let u₁ := wordSuffix k w₁
        let u₂ := wordSuffix k (w₁ ++ w₂)
        S.Reachable S.init (blockList k w₁) s ∧
        S.Reachable s (blockList k (u₁ ++ w₂)) s ∧
        S.Reachable s (blockList k (u₂ ++ w₃)) s ∧
        PA.Reachable PA.init (blockList k w₁) p ∧
        PA.Reachable p (blockList k (u₁ ++ w₂)) p ∧
        PA.Reachable p (blockList k (u₂ ++ w₃)) p ∧
        WA.Reachable WA.init (blockList k (u₁ ++ w₂)) q ∧
        WA.Reachable q (blockList k (u₁ ++ w₂)) q ∧
        WA.Reachable q (blockList k (u₂ ++ w₃)) q ∧
        runStates S hS_tot s ((blockList k (u₁ ++ w₂)).take k) =
          runStates S hS_tot s ((blockList k (u₂ ++ w₃)).take k) ∧
        runStates PA hPA_tot p ((blockList k (u₁ ++ w₂)).take k) =
          runStates PA hPA_tot p ((blockList k (u₂ ++ w₃)).take k) ∧
        runStates WA hWA_tot q ((blockList k (u₁ ++ w₂)).take k) =
          runStates WA hWA_tot q ((blockList k (u₂ ++ w₃)).take k) :=
  Iff.rfl

/-- Repaired characterization condition for Section 6 over a relational alphabet theory `𝒯`:
Conditions 1–5 of `LiteralPumpable` together with complete atomic-type agreement between the
`k`-suffixes `w₁[:k]` and `(w₁w₂)[:k]`. -/
def AtomicPumpable {sig : RelSig} (𝒯 : RelAlphabetTheory sig α)
    (S : KSLA k (𝒯.toAlphabetTheory (Fin (k + 1))) Q_S) (hS_tot : S.IsTotal)
    (PA : KSLA k (𝒯.toAlphabetTheory (Fin (k + 1))) Q_P) (hPA_tot : PA.IsTotal)
    (WA : KSLA k (𝒯.toAlphabetTheory (Fin (k + 1))) Q_W) (hWA_tot : WA.IsTotal) : Prop :=
  ∃ (w₁ w₂ w₃ : List α) (s : Q_S) (p : Q_P) (q : Q_W)
    (hw₁ : k + 1 ≤ w₁.length) (_hw₂ : max 1 k ≤ w₂.length) (_hw₃ : max 1 k ≤ w₃.length),
    ¬ WA.IsDeadState q ∧
    s ∈ S.final ∧ p ∈ PA.final ∧
    let u₁ := wordSuffix k w₁
    let u₂ := wordSuffix k (w₁ ++ w₂)
    S.Reachable S.init (blockList k w₁) s ∧
    S.Reachable s (blockList k (u₁ ++ w₂)) s ∧
    S.Reachable s (blockList k (u₂ ++ w₃)) s ∧
    PA.Reachable PA.init (blockList k w₁) p ∧
    PA.Reachable p (blockList k (u₁ ++ w₂)) p ∧
    PA.Reachable p (blockList k (u₂ ++ w₃)) p ∧
    WA.Reachable WA.init (blockList k (u₁ ++ w₂)) q ∧
    WA.Reachable q (blockList k (u₁ ++ w₂)) q ∧
    WA.Reachable q (blockList k (u₂ ++ w₃)) q ∧
    runStates S hS_tot s ((blockList k (u₁ ++ w₂)).take k) =
      runStates S hS_tot s ((blockList k (u₂ ++ w₃)).take k) ∧
    runStates PA hPA_tot p ((blockList k (u₁ ++ w₂)).take k) =
      runStates PA hPA_tot p ((blockList k (u₂ ++ w₃)).take k) ∧
    runStates WA hWA_tot q ((blockList k (u₁ ++ w₂)).take k) =
      runStates WA hWA_tot q ((blockList k (u₂ ++ w₃)).take k) ∧
    𝒯.atomicType (fun j : Fin k ↦ u₁[j.val]'(by
      rw [length_wordSuffix (by omega)]; exact j.isLt)) =
    𝒯.atomicType (fun j : Fin k ↦ u₂[j.val]'(by
      rw [length_wordSuffix (by simp; omega)]; exact j.isLt))

end BoundedMemoryDefs

/-! ### Finite Multicolor Ramsey Theorem -/

section Ramsey

private lemma finite_multicolor_ramsey_aux {C : Type*} [Fintype C] :
    ∀ (s : ℕ) (quota : C → ℕ), (∑ c : C, quota c) = s →
      ∃ R : ℕ, ∀ (V : Finset ℕ), R ≤ V.card →
        ∀ col : ℕ → ℕ → C,
          ∃ c : C, ∃ H ⊆ V, quota c ≤ H.card ∧
            ∀ a ∈ H, ∀ b ∈ H, a < b → col a b = c := by
  classical
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro quota hsum
    by_cases hle1 : ∃ c : C, quota c ≤ 1
    · rcases hle1 with ⟨c, hc⟩
      refine ⟨1, fun V hV _ ↦ ?_⟩
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < V.card)
      refine ⟨c, {v}, Finset.singleton_subset_iff.mpr hv, by simpa using hc, ?_⟩
      intro a ha b hb hab
      rw [Finset.mem_singleton] at ha hb
      omega
    · push Not at hle1
      by_cases hemp : IsEmpty C
      · refine ⟨2, fun V hV col ↦ ?_⟩
        obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by omega : 0 < V.card)
        have hpos : 0 < (V.erase v₁).card := by
          rw [Finset.card_erase_of_mem hv₁]; omega
        obtain ⟨v₂, _⟩ := Finset.card_pos.mp hpos
        exact hemp.elim (col v₁ v₂)
      · rw [not_isEmpty_iff] at hemp
        have hrec : ∀ c : C, ∃ R : ℕ, ∀ (V : Finset ℕ), R ≤ V.card →
            ∀ col : ℕ → ℕ → C,
              ∃ d : C, ∃ H ⊆ V, Function.update quota c (quota c - 1) d ≤ H.card ∧
                ∀ a ∈ H, ∀ b ∈ H, a < b → col a b = d := by
          intro c
          have hlt : ∑ d : C, Function.update quota c (quota c - 1) d < s := by
            rw [← hsum]
            apply Finset.sum_lt_sum
            · intro d _
              by_cases hdc : d = c
              · subst hdc; simp
              · simp [hdc]
            · refine ⟨c, Finset.mem_univ c, ?_⟩
              have := hle1 c
              simp; omega
          exact ih _ hlt (Function.update quota c (quota c - 1)) rfl
        let Rfun : C → ℕ := fun c ↦ Classical.choose (hrec c)
        have hRfun : ∀ c, ∀ (V : Finset ℕ), Rfun c ≤ V.card →
            ∀ col : ℕ → ℕ → C,
              ∃ d : C, ∃ H ⊆ V, Function.update quota c (quota c - 1) d ≤ H.card ∧
                ∀ a ∈ H, ∀ b ∈ H, a < b → col a b = d :=
          fun c ↦ Classical.choose_spec (hrec c)
        refine ⟨1 + ∑ c : C, Rfun c, fun V hV col ↦ ?_⟩
        have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
        let v := V.min' hVne
        have hv : v ∈ V := Finset.min'_mem V hVne
        let V' := V.erase v
        have hV'_card : ∑ c : C, Rfun c ≤ V'.card := by
          rw [Finset.card_erase_of_mem hv]; omega
        let S : C → Finset ℕ := fun c ↦ V'.filter fun u ↦ col v u = c
        have hpart : V'.card = ∑ c : C, (S c).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext u
            simp only [S, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
            exact ⟨fun hu ↦ ⟨col v u, hu, rfl⟩, fun ⟨_, hu, _⟩ ↦ hu⟩
          · intro c₁ _ c₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro u h1 h2
            simp only [S, Finset.mem_filter] at h1 h2
            exact hne (h1.2.symm.trans h2.2)
        have hex : ∃ c₀ : C, Rfun c₀ ≤ (S c₀).card := by
          by_contra hall
          push Not at hall
          have hlt : ∑ c : C, (S c).card < ∑ c : C, Rfun c := by
            obtain ⟨c₀⟩ := hemp
            exact Finset.sum_lt_sum (fun c _ ↦ le_of_lt (hall c)) ⟨c₀, Finset.mem_univ c₀, hall c₀⟩
          omega
        rcases hex with ⟨c₀, hc₀⟩
        obtain ⟨d, H, hHS, hHcard, hHmono⟩ := hRfun c₀ (S c₀) hc₀ col
        have hHV' : H ⊆ V' := Finset.Subset.trans hHS (Finset.filter_subset _ _)
        have hHV : H ⊆ V := Finset.Subset.trans hHV' (Finset.erase_subset _ _)
        by_cases hdc : d = c₀
        · subst hdc
          have hv_not_mem : v ∉ H := fun h ↦ (Finset.mem_erase.mp (hHV' h)).1 rfl
          refine ⟨d, insert v H, Finset.insert_subset hv hHV, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hv_not_mem]
            have hq := hle1 d
            simp only [Function.update_self] at hHcard
            omega
          · intro a ha b hb hab
            rw [Finset.mem_insert] at ha hb
            rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
            · omega
            · exact (Finset.mem_filter.mp (hHS hb')).2
            · exfalso
              have hle : v ≤ a := Finset.min'_le V a (hHV ha')
              omega
            · exact hHmono a ha' b hb' hab
        · refine ⟨d, H, hHV, ?_, hHmono⟩
          simpa [hdc] using hHcard

/-- Finite multicolor Ramsey theorem: for any finite color type `C` and target clique size `m`,
there exists a threshold `R` such that every `C`-coloring of strictly ordered pairs from any
`Finset ℕ` of cardinality `≥ R` admits a monochromatic subset of size `≥ m`. -/
theorem finite_multicolor_ramsey {C : Type*} [Finite C] (m : ℕ) :
    ∃ R : ℕ, ∀ (V : Finset ℕ), R ≤ V.card →
      ∀ col : ℕ → ℕ → C,
        ∃ c : C, ∃ H ⊆ V, m ≤ H.card ∧
          ∀ a ∈ H, ∀ b ∈ H, a < b → col a b = c :=
  let inst : Fintype C := Fintype.ofFinite C
  @finite_multicolor_ramsey_aux C inst ((@Finset.univ C inst).sum fun _ ↦ m) (fun _ ↦ m) rfl

/-- Pigeonhole principle on a finite label type `L`: any `Finset ℕ` of size `≥ 2 * |L| + 1`
contains three strictly ordered elements `a < b < c` carrying the same label. -/
private lemma exists_three_same_label {L : Type*} [Fintype L] (H : Finset ℕ)
    (hcard : 2 * Fintype.card L + 1 ≤ H.card) (lbl : ℕ → L) :
    ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, a < b ∧ b < c ∧ lbl a = lbl b ∧ lbl b = lbl c := by
  classical
  let fiber : L → Finset ℕ := fun l ↦ H.filter fun x ↦ lbl x = l
  have hpart : H.card = ∑ l : L, (fiber l).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [fiber, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun hx ↦ ⟨lbl x, hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
    · intro l₁ _ l₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [fiber, Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hex : ∃ l : L, 3 ≤ (fiber l).card := by
    by_contra hall
    push Not at hall
    have hle : ∑ l : L, (fiber l).card ≤ ∑ _l : L, 2 :=
      Finset.sum_le_sum fun l _ ↦ by have := hall l; omega
    simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at hle
    omega
  rcases hex with ⟨l, hl⟩
  let F := fiber l
  have hFcard : 3 ≤ F.card := hl
  have hFne1 : F.Nonempty := Finset.card_pos.mp (by omega)
  let a := F.min' hFne1
  have haF : a ∈ F := Finset.min'_mem F hFne1
  let F₁ := F.erase a
  have hF₁card : 2 ≤ F₁.card := by rw [Finset.card_erase_of_mem haF]; omega
  have hFne2 : F₁.Nonempty := Finset.card_pos.mp (by omega)
  let b := F₁.min' hFne2
  have hbF₁ : b ∈ F₁ := Finset.min'_mem F₁ hFne2
  have hbF : b ∈ F := Finset.mem_of_mem_erase hbF₁
  let F₂ := F₁.erase b
  have hF₂card : 1 ≤ F₂.card := by rw [Finset.card_erase_of_mem hbF₁]; omega
  obtain ⟨c, hcF₂⟩ := Finset.card_pos.mp (by omega : 0 < F₂.card)
  have hcF₁ : c ∈ F₁ := Finset.mem_of_mem_erase hcF₂
  have hcF : c ∈ F := Finset.mem_of_mem_erase hcF₁
  have hab : a < b :=
    lt_of_le_of_ne (Finset.min'_le F b hbF) (Ne.symm (Finset.mem_erase.mp hbF₁).1)
  have hbc : b < c :=
    lt_of_le_of_ne (Finset.min'_le F₁ c hcF₁) (Ne.symm (Finset.mem_erase.mp hcF₂).1)
  have hfa := Finset.mem_filter.mp haF
  have hfb := Finset.mem_filter.mp hbF
  have hfc := Finset.mem_filter.mp hcF
  exact ⟨a, hfa.1, b, hfb.1, c, hfc.1, hab, hbc, hfa.2.trans hfb.2.symm, hfb.2.trans hfc.2.symm⟩

/-- Extracting a `d`-spaced subset of size `R` from any `Finset ℕ` of size `≥ R * d` (`d ≥ 1`). -/
private lemma exists_spaced_subset (B : Finset ℕ) {R d : ℕ} (hd : 1 ≤ d)
    (hcard : R * d ≤ B.card) :
    ∃ V ⊆ B, V.card = R ∧ ∀ a ∈ V, ∀ b ∈ V, a < b → a + d ≤ b := by
  classical
  let s : List ℕ := B.sort (· ≤ ·)
  have hs_len : s.length = B.card := Finset.length_sort _
  have hs_nodup : s.Nodup := Finset.sort_nodup _ _
  have hs_sorted : s.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort B (· ≤ ·)
    exact (hle.and hs_nodup).imp fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2
  have hs_gap : ∀ (i j : ℕ) (hi : i < s.length) (hj : j < s.length),
      i ≤ j → s[i] + (j - i) ≤ s[j] := by
    intro i j hi hj hij
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := ih (by omega) (by omega)
      have hlt : s[i + m] < s[i + (m + 1)] :=
        List.pairwise_iff_getElem.mp hs_sorted (i + m) (i + (m + 1)) (by omega) hj (by omega)
      omega
  have hbound : ∀ i : Fin R, i.val * d < s.length := fun i ↦ by
    have := i.isLt
    have hmul : i.val * d + d ≤ R * d := by
      have : (i.val + 1) * d ≤ R * d := Nat.mul_le_mul_right d (by omega)
      linarith
    omega
  let f : Fin R → ℕ := fun i ↦ s[i.val * d]'(hbound i)
  have hf_inj : Function.Injective f := by
    intro i j hij
    ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' : i.val * d < j.val * d := Nat.mul_lt_mul_of_pos_right hlt (by omega)
      have := List.pairwise_iff_getElem.mp hs_sorted (i.val * d) (j.val * d)
        (hbound i) (hbound j) hlt'
      exact absurd hij (ne_of_lt this)
    · have hgt' : j.val * d < i.val * d := Nat.mul_lt_mul_of_pos_right hgt (by omega)
      have := List.pairwise_iff_getElem.mp hs_sorted (j.val * d) (i.val * d)
        (hbound j) (hbound i) hgt'
      exact absurd hij.symm (ne_of_lt this)
  let V : Finset ℕ := Finset.univ.image f
  refine ⟨V, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  · intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
    have hij : i.val < j.val := by
      by_contra hge
      have hle : j.val ≤ i.val := Nat.le_of_not_lt hge
      rcases eq_or_lt_of_le hle with heq | hlt
      · have : i = j := Fin.ext heq.symm
        subst this; exact lt_irrefl _ hab
      · have hlt' : j.val * d < i.val * d := Nat.mul_lt_mul_of_pos_right hlt (by omega)
        have hba := List.pairwise_iff_getElem.mp hs_sorted (j.val * d) (i.val * d)
          (hbound j) (hbound i) hlt'
        exact lt_asymm hab hba
    have hmul : i.val * d + d ≤ j.val * d := by
      have : (i.val + 1) * d ≤ j.val * d := Nat.mul_le_mul_right d (by omega)
      linarith
    have hgap := hs_gap (i.val * d) (j.val * d) (hbound i) (hbound j) (by omega)
    dsimp only [f]
    omega

end Ramsey

/-! ### Repaired Section 6 Characterization (`main.tex:1150-1338`) -/

section Characterization

variable {sig : RelSig} {α Q_S Q_P Q_W : Type*} {k : ℕ}

private lemma runBlocks_eq_of_atomic_equiv (𝒯 : RelAlphabetTheory sig α) {Q : Type*}
    (M : KSLA k (𝒯.toAlphabetTheory (Fin (k + 1))) Q) (hdet : M.IsDeterministic)
    (htot : M.IsTotal) (bs₁ bs₂ : List (Fin (k + 1) → α)) (hlen : bs₁.length = bs₂.length)
    (heq : ∀ i : Fin bs₁.length,
      𝒯.atomicType bs₁[i.val] = 𝒯.atomicType (bs₂[i.val]'(by omega))) (q : Q) :
    M.runBlocks htot q bs₁ = M.runBlocks htot q bs₂ := by
  induction bs₁ generalizing bs₂ q with
  | nil =>
    cases bs₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b₁ bs₁ ih =>
    cases bs₂ with
    | nil => simp at hlen
    | cons b₂ bs₂ =>
      simp only [KSLA.runBlocks_cons]
      have h0 : 𝒯.atomicType b₁ = 𝒯.atomicType b₂ := heq 0
      have hstep : M.step htot q b₁ = M.step htot q b₂ := by
        rw [M.step_eq_iff hdet htot]
        have h1 := M.models_delta_step htot q b₂
        rw [RelAlphabetTheory.models_toAlphabetTheory] at h1 ⊢
        exact (𝒯.modelsQF_iff_of_atom_equiv ((𝒯.atomicType_eq_iff b₁ b₂).mp h0) _).mpr h1
      rw [hstep]
      exact ih bs₂ (by simpa using hlen) (fun i ↦ heq i.succ) _

private lemma extend_one_block (𝒯 : RelAlphabetTheory sig α)
    (hcomp : 𝒯.HasCompletionProperty (Fin (k + 1)))
    (u : Fin (k + 1) → α) (prev : Fin k → α)
    (hprev : 𝒯.atomicType prev = 𝒯.atomicType (fun j : Fin k ↦ u j.castSucc)) :
    ∃ x : α, 𝒯.atomicType (Fin.snoc (α := fun _ ↦ α) prev x) = 𝒯.atomicType u := by
  let V' : Set (Fin (k + 1)) := { j | j.val < k }
  let v' : V' → α := fun j ↦ prev ⟨j.1.val, j.2⟩
  have hagree : ∀ (a : AtomicFormula sig (Fin (k + 1))) (ha : ∀ i, a.args i ∈ V'),
      𝒯.interp a.rel (fun i ↦ v' ⟨a.args i, ha i⟩) ↔ 𝒯.modelsAtom u a := by
    intro a ha
    let a' : AtomicFormula sig (Fin k) := ⟨a.rel, fun i ↦ ⟨(a.args i).val, ha i⟩⟩
    have hiff := (𝒯.atomicType_eq_iff prev (fun j : Fin k ↦ u j.castSucc)).mp hprev a'
    exact hiff
  obtain ⟨v, hv_ext, hv_atom⟩ := (𝒯.hasCompletionProperty_iff (Fin (k + 1))).mp hcomp u V' v' hagree
  refine ⟨v (Fin.last k), ?_⟩
  rw [𝒯.atomicType_eq_iff]
  have hv_eq : Fin.snoc (α := fun _ ↦ α) prev (v (Fin.last k)) = v := by
    funext j
    refine Fin.lastCases ?_ ?_ j
    · exact Fin.snoc_last (α := fun _ ↦ α) (v (Fin.last k)) prev
    · intro j'
      rw [Fin.snoc_castSucc (α := fun _ ↦ α)]
      exact (hv_ext ⟨j'.castSucc, j'.isLt⟩).symm
  rw [hv_eq]
  exact hv_atom

private lemma blockList_suffix_append_eq_streamSlice (w : ℕ → α) {a b : ℕ}
    (ha : k ≤ a) (hab : a < b) :
    blockList k (wordSuffix k (streamSlice w 0 a) ++ streamSlice w (a + 1) b) =
      blockList k (streamSlice w (a + 1 - k) b) := by
  have hword : wordSuffix k (streamSlice w 0 a) ++ streamSlice w (a + 1) b =
      streamSlice w (a + 1 - k) b := by
    have hlen1 : (wordSuffix k (streamSlice w 0 a)).length = k :=
      length_wordSuffix (by rw [length_streamSlice]; omega)
    apply List.ext_getElem
    · rw [List.length_append, hlen1, length_streamSlice, length_streamSlice]; omega
    · intro t h₁ h₂
      rw [length_streamSlice] at h₂
      by_cases ht : t < k
      · rw [List.getElem_append_left (by omega), getElem_wordSuffix,
          getElem_streamSlice w 0 a _ (by rw [length_streamSlice]; omega),
          getElem_streamSlice w (a + 1 - k) b t (by omega)]
        rw [length_streamSlice]
        congr 1; omega
      · rw [List.getElem_append_right (by omega),
          getElem_streamSlice w (a + 1) b _ (by omega),
          getElem_streamSlice w (a + 1 - k) b t (by omega)]
        congr 1; omega
  rw [hword]

private lemma streamSlice_concat_blocks (w : ℕ → α) {i m j : ℕ}
    (hi : i + k ≤ m) (hmj : m < j) :
    blockList k (streamSlice w i j) =
      blockList k (streamSlice w i m) ++ blockList k (streamSlice w (m + 1 - k) j) := by
  rw [blockList_streamSlice w (by omega), blockList_streamSlice w hi,
    blockList_streamSlice w (by omega)]
  apply List.ext_getElem
  · simp; omega
  · intro t h₁ h₂
    simp only [List.length_ofFn] at h₁
    by_cases ht : t < m + 1 - i - k
    · rw [List.getElem_append_left (by simpa using ht)]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn, List.getElem_ofFn]
      congr 1; omega

private lemma runStates_eq_of_prefixes {Q : Type*}
    {𝒯 : RelAlphabetTheory sig α}
    (M : KSLA k (𝒯.toAlphabetTheory (Fin (k + 1))) Q)
    (htot : M.IsTotal) (q₀ : Q) (bs₁ bs₂ : List (Fin (k + 1) → α))
    (hl₁ : bs₁.length = k) (hl₂ : bs₂.length = k)
    (hpre : ∀ r : Fin k, M.runBlocks htot q₀ (bs₁.take (r.val + 1)) =
      M.runBlocks htot q₀ (bs₂.take (r.val + 1))) :
    runStates M htot q₀ bs₁ = runStates M htot q₀ bs₂ := by
  have haux : ∀ (n : ℕ) (q₁ q₂ : Q) (l₁ l₂ : List (Fin (k + 1) → α)),
      l₁.length = n → l₂.length = n → q₁ = q₂ →
      (∀ r : Fin n, M.runBlocks htot q₁ (l₁.take (r.val + 1)) =
        M.runBlocks htot q₂ (l₂.take (r.val + 1))) →
      runStates M htot q₁ l₁ = runStates M htot q₂ l₂ := by
    intro n
    induction n with
    | zero =>
      intro q₁ q₂ l₁ l₂ h1 h2 hq _
      cases l₁ <;> cases l₂ <;> simp_all [runStates]
    | succ n ih =>
      intro q₁ q₂ l₁ l₂ h1 h2 hq hpr
      cases l₁ with
      | nil => simp at h1
      | cons x₁ l₁ =>
        cases l₂ with
        | nil => simp at h2
        | cons x₂ l₂ =>
          subst hq
          have hstep : M.step htot q₁ x₁ = M.step htot q₁ x₂ := by
            simpa [KSLA.runBlocks_cons, KSLA.runBlocks_nil] using hpr 0
          simp only [runStates, List.cons.injEq, true_and]
          exact ih _ _ l₁ l₂ (by simpa using h1) (by simpa using h2) hstep fun r ↦ by
            simpa [KSLA.runBlocks_cons] using hpr r.succ
  exact haux k q₀ q₀ bs₁ bs₂ hl₁ hl₂ rfl hpre

/-- Forward direction of the repaired Section 6 Lemma (`main.tex:1180-1243`):
unbounded `WindowStartIndices` over a finite relational theory implies `AtomicPumpable`. -/
theorem atomicPumpable_of_unboundedWSI
    (𝒯 : RelAlphabetTheory sig α) [Finite sig.Rel]
    [Finite Q_S] [Finite Q_P] [Fintype Q_W]
    (S : KSLA k (𝒯.toAlphabetTheory (Fin (k + 1))) Q_S) (hspec : S.IsInputSpecifier)
    (PA : KSLA k (𝒯.toAlphabetTheory (Fin (k + 1))) Q_P)
    (hPA_det : PA.IsDeterministic) (hPA_tot : PA.IsTotal)
    (WA : KSLA k (𝒯.toAlphabetTheory (Fin (k + 1))) Q_W)
    (hWA_det : WA.IsDeterministic) (hWA_tot : WA.IsTotal)
    (hunb : UnboundedWSI S PA hPA_tot WA hWA_tot) :
    AtomicPumpable 𝒯 S hspec.total PA hPA_tot WA hWA_tot := by
  classical
  let VLabel :=
    Q_S × Q_P × (AtomicFormula sig (Fin k) → Bool) ×
      (Fin k → Q_S) × (Fin k → Q_P) × (Q_W → Fin k → Q_W)
  let instRel : Fintype sig.Rel := Fintype.ofFinite sig.Rel
  let instS : Fintype Q_S := Fintype.ofFinite Q_S
  let instP : Fintype Q_P := Fintype.ofFinite Q_P
  let instAtom : Fintype (AtomicFormula sig (Fin k)) :=
    @Fintype.ofEquiv (AtomicFormula sig (Fin k)) (Σ r : sig.Rel, Fin (sig.arity r) → Fin k)
      (@Sigma.instFintype sig.Rel (fun r ↦ Fin (sig.arity r) → Fin k)
        (fun _ ↦ inferInstance) instRel)
      { toFun := fun ⟨r, args⟩ ↦ ⟨r, args⟩
        invFun := fun a ↦ ⟨a.rel, a.args⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  let instV : Fintype VLabel :=
    @instFintypeProd _ _ instS <| @instFintypeProd _ _ instP <|
      @instFintypeProd _ _ (@Pi.instFintype _ _ _ instAtom _) <|
        @instFintypeProd _ _ (@Pi.instFintype _ _ _ _ fun _ ↦ instS) <|
          @instFintypeProd _ _ (@Pi.instFintype _ _ _ _ fun _ ↦ instP) inferInstance
  let m : ℕ := 2 * @Fintype.card VLabel instV + 1
  obtain ⟨R, hRamsey⟩ := finite_multicolor_ramsey (C := Q_W → Q_W) m
  let stepSep : ℕ := max 1 k
  have hsep : 1 ≤ stepSep := le_max_left 1 k
  obtain ⟨w, hconf, t, ht_card⟩ := hunb (R * stepSep + 1)
  have ht_pos : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    subst ht0
    rw [runProcessor_zero, ProcessorState.init_wsiCard] at ht_card
    omega
  -- Step back one iteration so every surviving index `x' ∈ active(t) \ {k + t - 1}` was in a
  -- non-dead state of `WA` at iteration `t - 1`.
  let t' := t - 1
  have ht_eq : t = t' + 1 := by omega
  let A := (runProcessor PA hPA_tot WA hWA_tot w t).activeIndices
  have hA_card : R * stepSep + 1 ≤ A.card := by
    rw [← wsiCard_eq_activeIndices_card PA hPA_det hPA_tot WA hWA_det hWA_tot w t]
    exact ht_card
  let A' := A.erase (k + t')
  have hA'_card : R * stepSep ≤ A'.card := by
    dsimp only [A']
    by_cases hmem : k + t' ∈ A
    · rw [Finset.card_erase_of_mem hmem]; omega
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  -- Every `x' ∈ A'` was in a non-dead state of `WA` at step `t'`.
  have hA'_spec : ∀ x' ∈ A', ∃ i : ℕ, k ≤ i ∧ i + 1 < k + t' ∧ x' = i + 1 ∧
      streamSlice w 0 i ∈ PA.language ∧
      ∃ q' : Q_W, ¬ WA.IsDeadState q' ∧
        WA.Reachable WA.init (blockList k (streamSlice w (i + 1 - k) (k + t' - 1))) q' := by
    intro x' hx'
    rcases Finset.mem_erase.mp hx' with ⟨hne, hxA⟩
    dsimp only [A] at hxA
    rw [ht_eq, runProcessor_succ, mem_stepProcessor_activeIndices_iff, steps_runProcessor] at hxA
    rcases hxA with ⟨q', hnd', ⟨_, _, _, rfl⟩ | hmem'⟩
    · exact False.elim (hne rfl)
    · obtain ⟨i, hki, hilt, rfl, hPA, hWA⟩ :=
        mem_wsi_sound PA hPA_det hPA_tot WA hWA_det hWA_tot w t' q' x' hmem'
      exact ⟨i, hki, hilt, rfl, hPA, q', hnd', hWA⟩
  -- Map `x' ↦ x' - 1` to obtain `B` of valid prefix end positions `i`.
  let B : Finset ℕ := A'.image (· - 1)
  have hB_card : R * stepSep ≤ B.card := by
    have hinj : Set.InjOn (· - 1) (A' : Set ℕ) := by
      intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨i₁, _, _, rfl, _⟩ := hA'_spec x₁ hx₁
      obtain ⟨i₂, _, _, rfl, _⟩ := hA'_spec x₂ hx₂
      dsimp only at heq
      omega
    rw [Finset.card_image_of_injOn hinj]
    exact hA'_card
  have hB_spec : ∀ i ∈ B, k ≤ i ∧ i + 1 < k + t' ∧ streamSlice w 0 i ∈ PA.language ∧
      ∃ q' : Q_W, ¬ WA.IsDeadState q' ∧
        WA.Reachable WA.init (blockList k (streamSlice w (i + 1 - k) (k + t' - 1))) q' := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨x', hx', rfl⟩
    obtain ⟨j, hkj, hjlt, rfl, hPA, q', hnd', hWA⟩ := hA'_spec x' hx'
    simpa using ⟨hkj, hjlt, hPA, q', hnd', hWA⟩
  -- Pick `R` indices in `B` spaced by at least `stepSep = max 1 k`.
  obtain ⟨V, hVB, hVcard, hVgap⟩ := exists_spaced_subset B hsep hB_card
  let col : ℕ → ℕ → (Q_W → Q_W) := fun a b q ↦
    WA.runBlocks hWA_tot q (blockList k (streamSlice w (a + 1 - k) b))
  obtain ⟨f, H, hHV, hHcard, hHmono⟩ := hRamsey V (le_of_eq hVcard.symm) col
  let lbl : ℕ → VLabel := fun i ↦
    (S.runBlocks hspec.total S.init (blockList k (streamSlice w 0 i)),
     PA.runBlocks hPA_tot PA.init (blockList k (streamSlice w 0 i)),
     𝒯.atomicType (fun j : Fin k ↦ w (i + 1 - k + j.val)),
     fun r : Fin k ↦ S.runBlocks hspec.total
       (S.runBlocks hspec.total S.init (blockList k (streamSlice w 0 i)))
       ((List.ofFn fun j : Fin k ↦ streamBlock k w (i + 1 + j.val)).take (r.val + 1)),
     fun r : Fin k ↦ PA.runBlocks hPA_tot
       (PA.runBlocks hPA_tot PA.init (blockList k (streamSlice w 0 i)))
       ((List.ofFn fun j : Fin k ↦ streamBlock k w (i + 1 + j.val)).take (r.val + 1)),
     fun q r ↦ WA.runBlocks hWA_tot q
       ((List.ofFn fun j : Fin k ↦ streamBlock k w (i + 1 + j.val)).take (r.val + 1)))
  obtain ⟨a, haH, b, hbH, c, hcH, hab, hbc, hlab, hlbc⟩ :=
    @exists_three_same_label VLabel instV H hHcard lbl
  have haB : a ∈ B := hVB (hHV haH)
  have hbB : b ∈ B := hVB (hHV hbH)
  have hcB : c ∈ B := hVB (hHV hcH)
  have hab_gap : a + stepSep ≤ b := hVgap a (hHV haH) b (hHV hbH) hab
  have hbc_gap : b + stepSep ≤ c := hVgap b (hHV hbH) c (hHV hcH) hbc
  obtain ⟨hka, halt, hPAa, qend, hnd_end, hWA_end⟩ := hB_spec a haB
  obtain ⟨hkb, hblt, hPAb, _⟩ := hB_spec b hbB
  obtain ⟨hkc, hclt, hPAc, _⟩ := hB_spec c hcB
  let w₁ := streamSlice w 0 a
  let w₂ := streamSlice w (a + 1) b
  let w₃ := streamSlice w (b + 1) c
  let s := S.runBlocks hspec.total S.init (blockList k w₁)
  let p := PA.runBlocks hPA_tot PA.init (blockList k w₁)
  let q := f WA.init
  have hw₁_len : k + 1 ≤ w₁.length := by rw [length_streamSlice]; omega
  have hw₂_len : max 1 k ≤ w₂.length := by rw [length_streamSlice]; omega
  have hw₃_len : max 1 k ≤ w₃.length := by rw [length_streamSlice]; omega
  have hs_fin : s ∈ S.final := by
    have hacc := (S.conformsTo_iff w).mp hconf a hka
    rw [S.accepts_iff_runBlocks hspec.det hspec.total] at hacc
    exact hacc.2
  have hp_fin : p ∈ PA.final := by
    rw [KSLA.mem_language_iff] at hPAa
    rcases hPAa with ⟨qf, hqf, _, hr⟩
    rw [PA.reachable_iff_runBlocks hPA_det hPA_tot] at hr
    rw [← hr] at hqf
    exact hqf
  have hcol_ab : col a b = f := hHmono a haH b hbH hab
  have hcol_bc : col b c = f := hHmono b hbH c hcH hbc
  have hcol_ac : col a c = f := hHmono a haH c hcH (lt_trans hab hbc)
  have hq_reach_ab : WA.Reachable WA.init (blockList k (streamSlice w (a + 1 - k) b)) q := by
    rw [WA.reachable_iff_runBlocks hWA_det hWA_tot]
    exact congr_fun hcol_ab WA.init
  have hq_nd : ¬ WA.IsDeadState q := by
    have hsplit : blockList k (streamSlice w (a + 1 - k) (k + t' - 1)) =
        blockList k (streamSlice w (a + 1 - k) b) ++
          blockList k (streamSlice w (b + 1 - k) (k + t' - 1)) :=
      streamSlice_concat_blocks w (by omega) (by omega)
    rw [hsplit, KSLA.reachable_append] at hWA_end
    rcases hWA_end with ⟨q₁, h1, h2⟩
    have hqq₁ : q₁ = q := WA.reachable_unique hWA_det h1 hq_reach_ab
    subst hqq₁
    exact WA.not_isDeadState_of_reachable h2 hnd_end
  have hfq : f q = q := by
    have hsplit : blockList k (streamSlice w (a + 1 - k) c) =
        blockList k (streamSlice w (a + 1 - k) b) ++
          blockList k (streamSlice w (b + 1 - k) c) :=
      streamSlice_concat_blocks w (by omega) (by omega)
    have h1 : col a c WA.init = f WA.init := congr_fun hcol_ac WA.init
    have h2 : col a c WA.init = col b c (col a b WA.init) := by
      simp only [col, hsplit, WA.runBlocks_append]
    rw [hcol_ab, hcol_bc] at h2
    exact h2.symm.trans h1
  have hw₁₂_eq : w₁ ++ w₂ = streamSlice w 0 b := by
    apply List.ext_getElem
    · rw [List.length_append, length_streamSlice, length_streamSlice, length_streamSlice]; omega
    · intro j h₁ h₂
      rw [length_streamSlice] at h₂
      by_cases hj : j < a + 1
      · rw [List.getElem_append_left (by rw [length_streamSlice]; omega),
          getElem_streamSlice w 0 a j (by omega), getElem_streamSlice w 0 b j (by omega)]
      · rw [List.getElem_append_right (by rw [length_streamSlice]; omega),
          getElem_streamSlice w (a + 1) b _ (by rw [length_streamSlice]; omega),
          getElem_streamSlice w 0 b j (by omega)]
        rw [length_streamSlice]; congr 1; omega
  have hu₁w₂ : blockList k (wordSuffix k w₁ ++ w₂) =
      blockList k (streamSlice w (a + 1 - k) b) :=
    blockList_suffix_append_eq_streamSlice w hka hab
  have hu₂w₃ : blockList k (wordSuffix k (w₁ ++ w₂) ++ w₃) =
      blockList k (streamSlice w (b + 1 - k) c) := by
    rw [hw₁₂_eq]
    exact blockList_suffix_append_eq_streamSlice w hkb hbc
  have hs_b : S.runBlocks hspec.total S.init (blockList k (streamSlice w 0 b)) = s :=
    (congr_arg Prod.fst hlab).symm
  have hs_c : S.runBlocks hspec.total S.init (blockList k (streamSlice w 0 c)) = s :=
    (congr_arg Prod.fst hlbc).symm.trans hs_b
  have hp_b : PA.runBlocks hPA_tot PA.init (blockList k (streamSlice w 0 b)) = p :=
    (congr_arg (fun z ↦ z.2.1) hlab).symm
  have hp_c : PA.runBlocks hPA_tot PA.init (blockList k (streamSlice w 0 c)) = p :=
    (congr_arg (fun z ↦ z.2.1) hlbc).symm.trans hp_b
  have htake_k : ∀ {i j : ℕ} (hi : k ≤ i) (hgap : i + max 1 k ≤ j),
      (blockList k (streamSlice w (i + 1 - k) j)).take k =
        List.ofFn (fun r : Fin k ↦ streamBlock k w (i + 1 + r.val)) := by
    intro i j hi hgap
    rw [blockList_streamSlice w (by omega)]
    apply List.ext_getElem
    · simp; omega
    · intro r h₁ h₂
      simp only [List.getElem_take, List.getElem_ofFn]
      congr 1; omega
  refine ⟨w₁, w₂, w₃, s, p, q, hw₁_len, hw₂_len, hw₃_len, hq_nd, hs_fin, hp_fin,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [S.reachable_iff_runBlocks hspec.det hspec.total]
  · rw [hu₁w₂, S.reachable_iff_runBlocks hspec.det hspec.total]
    have hsp := streamSlice_concat_blocks (k := k) w (i := 0) (m := a) (j := b) (by omega) hab
    rw [hsp, S.runBlocks_append] at hs_b
    exact hs_b
  · rw [hu₂w₃, S.reachable_iff_runBlocks hspec.det hspec.total]
    have hsp := streamSlice_concat_blocks (k := k) w (i := 0) (m := b) (j := c) (by omega) hbc
    rw [hsp, S.runBlocks_append, hs_b] at hs_c
    exact hs_c
  · rw [PA.reachable_iff_runBlocks hPA_det hPA_tot]
  · rw [hu₁w₂, PA.reachable_iff_runBlocks hPA_det hPA_tot]
    have hsp := streamSlice_concat_blocks (k := k) w (i := 0) (m := a) (j := b) (by omega) hab
    rw [hsp, PA.runBlocks_append] at hp_b
    exact hp_b
  · rw [hu₂w₃, PA.reachable_iff_runBlocks hPA_det hPA_tot]
    have hsp := streamSlice_concat_blocks (k := k) w (i := 0) (m := b) (j := c) (by omega) hbc
    rw [hsp, PA.runBlocks_append, hp_b] at hp_c
    exact hp_c
  · rw [hu₁w₂]; exact hq_reach_ab
  · rw [hu₁w₂, WA.reachable_iff_runBlocks hWA_det hWA_tot]
    exact (congr_fun hcol_ab q).trans hfq
  · rw [hu₂w₃, WA.reachable_iff_runBlocks hWA_det hWA_tot]
    exact (congr_fun hcol_bc q).trans hfq
  · rw [hu₁w₂, hu₂w₃, htake_k hka hab_gap, htake_k hkb hbc_gap]
    apply runStates_eq_of_prefixes S hspec.total s _ _ (by simp) (by simp)
    intro r
    have hS_tr := congr_fun (congr_arg (fun z ↦ z.2.2.2.1) hlab) r
    simpa [lbl, s, w₁, hs_b] using hS_tr
  · rw [hu₁w₂, hu₂w₃, htake_k hka hab_gap, htake_k hkb hbc_gap]
    apply runStates_eq_of_prefixes PA hPA_tot p _ _ (by simp) (by simp)
    intro r
    have hP_tr := congr_fun (congr_arg (fun z ↦ z.2.2.2.2.1) hlab) r
    simpa [lbl, p, w₁, hp_b] using hP_tr
  · rw [hu₁w₂, hu₂w₃, htake_k hka hab_gap, htake_k hkb hbc_gap]
    apply runStates_eq_of_prefixes WA hWA_tot q _ _ (by simp) (by simp)
    intro r
    exact congr_fun (congr_fun (congr_arg (fun z ↦ z.2.2.2.2.2) hlab) q) r
  · have hat := congr_arg (fun z ↦ z.2.2.1) hlab
    have heq1 : (fun j : Fin k ↦ (wordSuffix k w₁)[j.val]'(by
        rw [length_wordSuffix (by omega)]; exact j.isLt)) =
        fun j : Fin k ↦ w (a + 1 - k + j.val) := by
      funext j
      rw [getElem_wordSuffix, getElem_streamSlice w 0 a _ (by rw [length_streamSlice]; omega)]
      rw [length_streamSlice]; congr 1; omega
    have heq2 : (fun j : Fin k ↦ (wordSuffix k (w₁ ++ w₂))[j.val]'(by
        rw [length_wordSuffix (by simp; omega)]; exact j.isLt)) =
        fun j : Fin k ↦ w (b + 1 - k + j.val) := by
      funext j
      have : (wordSuffix k (w₁ ++ w₂))[j.val]'(by
          rw [length_wordSuffix (by simp; omega)]; exact j.isLt) =
          (wordSuffix k (streamSlice w 0 b))[j.val]'(by
          rw [length_wordSuffix (by rw [length_streamSlice]; omega)]; exact j.isLt) := by
        simp [hw₁₂_eq]
      rw [this, getElem_wordSuffix,
        getElem_streamSlice w 0 b _ (by rw [length_streamSlice]; omega)]
      rw [length_streamSlice]; congr 1; omega
    rw [heq1, heq2]
    exact hat

private structure PeriodicPrefix (𝒯 : RelAlphabetTheory sig α) (k : ℕ)
    (w₁ : List α) {L : ℕ} (hL : 1 ≤ L) (refBlocks : Fin L → (Fin (k + 1) → α)) (m : ℕ) where
  pref : List α
  hlen : pref.length = w₁.length + m
  hbase : ∀ i (hi : i < w₁.length), pref[i]'(by rw [hlen]; omega) = w₁[i]'hi
  hsuf : ∀ hw₁ : k + 1 ≤ w₁.length,
    𝒯.atomicType (fun j : Fin k ↦ (wordSuffix k pref)[j.val]'(by
      rw [length_wordSuffix (by rw [hlen]; omega)]; exact j.isLt)) =
    𝒯.atomicType (fun j : Fin k ↦ refBlocks ⟨m % L, Nat.mod_lt m (by omega)⟩ j.castSucc)
  hblks : ∀ hw₁ : k + 1 ≤ w₁.length, ∀ j (hj : j < m),
    𝒯.atomicType (fun r : Fin (k + 1) ↦ pref[w₁.length + j - k + r.val]'(by
      rw [hlen]; omega)) =
    𝒯.atomicType (refBlocks ⟨j % L, Nat.mod_lt j (by omega)⟩)

/-- Single extension step for `buildPeriodicPrefix`. -/
private noncomputable def stepPeriodicPrefix (𝒯 : RelAlphabetTheory sig α)
    (hcomp : 𝒯.HasCompletionProperty (Fin (k + 1)))
    (w₁ : List α) (hw₁ : k + 1 ≤ w₁.length)
    {L : ℕ} (hL : 1 ≤ L) (refBlocks : Fin L → (Fin (k + 1) → α))
    (hoverlap : ∀ m : ℕ,
      𝒯.atomicType (fun j : Fin k ↦ refBlocks ⟨m % L, Nat.mod_lt m (by omega)⟩ j.succ) =
      𝒯.atomicType (fun j : Fin k ↦ refBlocks ⟨(m + 1) % L, Nat.mod_lt (m + 1) (by omega)⟩
        j.castSucc))
    {m : ℕ} (prev : PeriodicPrefix 𝒯 k w₁ hL refBlocks m) :
    PeriodicPrefix 𝒯 k w₁ hL refBlocks (m + 1) :=
  let u := refBlocks ⟨m % L, Nat.mod_lt m (by omega)⟩
  let prevSuf : Fin k → α := fun j ↦ (wordSuffix k prev.pref)[j.val]'(by
    rw [length_wordSuffix (by rw [prev.hlen]; omega)]; exact j.isLt)
  let hex := extend_one_block 𝒯 hcomp u prevSuf (prev.hsuf hw₁)
  let x := Classical.choose hex
  let hx : 𝒯.atomicType (Fin.snoc (α := fun _ ↦ α) prevSuf x) = 𝒯.atomicType u :=
    Classical.choose_spec hex
  { pref := prev.pref ++ [x]
    hlen := by rw [List.length_append, List.length_singleton, prev.hlen]; omega
    hbase := fun i hi ↦ by
      rw [List.getElem_append_left (by rw [prev.hlen]; omega)]
      exact prev.hbase i hi
    hsuf := fun _ ↦ by
      have hsuf_eq : (fun j : Fin k ↦ (wordSuffix k (prev.pref ++ [x]))[j.val]'(by
          rw [length_wordSuffix (by rw [List.length_append, prev.hlen]; omega)]; exact j.isLt)) =
          fun j : Fin k ↦ (Fin.snoc (α := fun _ ↦ α) prevSuf x) j.succ := by
        funext j
        rw [getElem_wordSuffix]
        by_cases hlast : j.val + 1 = k
        · have hj_last : j.succ = Fin.last k := by ext; simp [Fin.last, hlast]
          rw [hj_last, Fin.snoc_last (α := fun _ ↦ α)]
          have hge : prev.pref.length ≤ (prev.pref ++ [x]).length - k + j.val := by
            rw [List.length_append, List.length_singleton, prev.hlen]; omega
          rw [List.getElem_append_right hge]
          simp only [List.length_append, List.length_singleton]
          simp
        · have hlt : j.val + 1 < k := by have := j.isLt; omega
          have hj_cs : j.succ = (⟨j.val + 1, hlt⟩ : Fin k).castSucc := by ext; simp
          rw [hj_cs, Fin.snoc_castSucc (α := fun _ ↦ α)]
          simp only [prevSuf]
          have hlt_len : (prev.pref ++ [x]).length - k + j.val < prev.pref.length := by
            rw [List.length_append, List.length_singleton, prev.hlen]; omega
          rw [List.getElem_append_left hlt_len, getElem_wordSuffix]
          congr 1; rw [List.length_append, List.length_singleton, prev.hlen]; omega
      rw [hsuf_eq]
      have hstep_at : 𝒯.atomicType (fun j : Fin k ↦
          (Fin.snoc (α := fun _ ↦ α) prevSuf x) j.succ) =
          𝒯.atomicType (fun j : Fin k ↦ u j.succ) := by
        rw [𝒯.atomicType_eq_iff]
        intro a
        let a' : AtomicFormula sig (Fin (k + 1)) := ⟨a.rel, fun i ↦ (a.args i).succ⟩
        exact (𝒯.atomicType_eq_iff _ _).mp hx a'
      exact hstep_at.trans (hoverlap m)
    hblks := fun _ j hj ↦ by
      by_cases hjm : j < m
      · have heq : (fun r : Fin (k + 1) ↦ (prev.pref ++ [x])[w₁.length + j - k + r.val]'(by
            rw [List.length_append, List.length_singleton, prev.hlen]; omega)) =
            fun r : Fin (k + 1) ↦ prev.pref[w₁.length + j - k + r.val]'(by
              rw [prev.hlen]; omega) := by
          funext r
          rw [List.getElem_append_left (by rw [prev.hlen]; omega)]
        rw [heq]
        exact prev.hblks hw₁ j hjm
      · have hj_eq : j = m := by omega
        subst hj_eq
        have heq : (fun r : Fin (k + 1) ↦ (prev.pref ++ [x])[w₁.length + j - k + r.val]'(by
            rw [List.length_append, List.length_singleton, prev.hlen]; omega)) =
            Fin.snoc (α := fun _ ↦ α) prevSuf x := by
          funext r
          refine Fin.lastCases ?_ ?_ r
          · rw [Fin.snoc_last (α := fun _ ↦ α),
              List.getElem_append_right (by rw [prev.hlen]; simp [Fin.last]; omega)]
            simp
          · intro r'
            rw [Fin.snoc_castSucc (α := fun _ ↦ α)]
            simp only [prevSuf]
            rw [List.getElem_append_left (by
              rw [prev.hlen]; simp [Fin.val_castSucc]; omega), getElem_wordSuffix]
            congr 1; rw [prev.hlen]; simp [Fin.val_castSucc]
        rw [heq]
        exact hx }

/-- Inductive prefix builder for the backward direction of Section 6: given a base word `w₁`,
a reference block cycle `refBlocks : Fin L → (Fin (k + 1) → α)` (`L ≥ 1`) whose consecutive
blocks overlap and wrap around in complete atomic type, construct an infinite sequence of
strictly extending prefixes matching the reference block types periodically. -/
private noncomputable def buildPeriodicPrefix (𝒯 : RelAlphabetTheory sig α)
    (hcomp : 𝒯.HasCompletionProperty (Fin (k + 1)))
    (w₁ : List α) (hw₁ : k + 1 ≤ w₁.length)
    {L : ℕ} (hL : 1 ≤ L) (refBlocks : Fin L → (Fin (k + 1) → α))
    (hinit : 𝒯.atomicType (fun j : Fin k ↦ (wordSuffix k w₁)[j.val]'(by
        rw [length_wordSuffix (by omega)]; exact j.isLt)) =
      𝒯.atomicType (fun j : Fin k ↦ refBlocks ⟨0, by omega⟩ j.castSucc))
    (hoverlap : ∀ m : ℕ,
      𝒯.atomicType (fun j : Fin k ↦ refBlocks ⟨m % L, Nat.mod_lt m (by omega)⟩ j.succ) =
      𝒯.atomicType (fun j : Fin k ↦ refBlocks ⟨(m + 1) % L, Nat.mod_lt (m + 1) (by omega)⟩
        j.castSucc)) :
    (m : ℕ) → PeriodicPrefix 𝒯 k w₁ hL refBlocks m
  | 0 =>
    { pref := w₁
      hlen := by simp
      hbase := fun _ _ ↦ rfl
      hsuf := fun _ ↦ by simpa using hinit
      hblks := fun _ _ hj ↦ absurd hj (Nat.not_lt_zero _) }
  | m + 1 =>
    stepPeriodicPrefix 𝒯 hcomp w₁ hw₁ hL refBlocks hoverlap
      (buildPeriodicPrefix 𝒯 hcomp w₁ hw₁ hL refBlocks hinit hoverlap m)

private lemma buildPeriodicPrefix_mono (𝒯 : RelAlphabetTheory sig α)
    (hcomp : 𝒯.HasCompletionProperty (Fin (k + 1)))
    (w₁ : List α) (hw₁ : k + 1 ≤ w₁.length)
    {L : ℕ} (hL : 1 ≤ L) (refBlocks : Fin L → (Fin (k + 1) → α)) (hinit hoverlap)
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (i : ℕ)
    (hi : i < (buildPeriodicPrefix 𝒯 hcomp w₁ hw₁ hL refBlocks hinit hoverlap m₁).pref.length) :
    (buildPeriodicPrefix 𝒯 hcomp w₁ hw₁ hL refBlocks hinit hoverlap m₂).pref[i]'(by
      have h1 := (buildPeriodicPrefix 𝒯 hcomp w₁ hw₁ hL refBlocks hinit hoverlap m₁).hlen
      have h2 := (buildPeriodicPrefix 𝒯 hcomp w₁ hw₁ hL refBlocks hinit hoverlap m₂).hlen
      omega) =
    (buildPeriodicPrefix 𝒯 hcomp w₁ hw₁ hL refBlocks hinit hoverlap m₁).pref[i]'hi := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (by omega)
    rw [← hprev]
    have hlt : i < (buildPeriodicPrefix 𝒯 hcomp w₁ hw₁ hL refBlocks hinit hoverlap
        (m₁ + d)).pref.length := by
      have h1 := (buildPeriodicPrefix 𝒯 hcomp w₁ hw₁ hL refBlocks hinit hoverlap m₁).hlen
      have h2 := (buildPeriodicPrefix 𝒯 hcomp w₁ hw₁ hL refBlocks hinit hoverlap (m₁ + d)).hlen
      omega
    have hstep : ∃ x : α, (buildPeriodicPrefix 𝒯 hcomp w₁ hw₁ hL refBlocks hinit hoverlap
        (m₁ + (d + 1))).pref =
        (buildPeriodicPrefix 𝒯 hcomp w₁ hw₁ hL refBlocks hinit hoverlap (m₁ + d)).pref ++ [x] :=
      ⟨_, rfl⟩
    rcases hstep with ⟨x, hx⟩
    simp only [hx]
    rw [List.getElem_append_left hlt]

private lemma runBlocks_period_eq {Q : Type*}
    (𝒯 : RelAlphabetTheory sig α) (w : ℕ → α) (w₁ w₂ : List α)
    (hw₁ : k + 1 ≤ w₁.length) (hw₂ : max 1 k ≤ w₂.length)
    (hperiod : ∀ (r : ℕ) (j : Fin w₂.length),
      𝒯.atomicType (streamBlock k w (w₁.length + r * w₂.length + j.val)) =
      𝒯.atomicType ((blockList k (wordSuffix k w₁ ++ w₂))[j.val]'(by
        rw [length_blockList, List.length_append, length_wordSuffix (by omega)]; omega)))
    (M : KSLA k (𝒯.toAlphabetTheory (Fin (k + 1))) Q)
    (hdet : M.IsDeterministic) (htot : M.IsTotal) (q₀ : Q) (r : ℕ) :
    M.runBlocks htot q₀
      (blockList k (streamSlice w (w₁.length + r * w₂.length - k)
        (w₁.length + (r + 1) * w₂.length - 1))) =
    M.runBlocks htot q₀ (blockList k (wordSuffix k w₁ ++ w₂)) := by
  have hL : 1 ≤ w₂.length := le_trans (le_max_left 1 k) hw₂
  have hmul : (r + 1) * w₂.length = r * w₂.length + w₂.length := by ring
  have hbl_len : (blockList k (wordSuffix k w₁ ++ w₂)).length = w₂.length := by
    rw [length_blockList, List.length_append, length_wordSuffix (by omega)]; omega
  have hlen1 : (blockList k (streamSlice w (w₁.length + r * w₂.length - k)
      (w₁.length + (r + 1) * w₂.length - 1))).length = w₂.length := by
    rw [length_blockList, length_streamSlice]; omega
  apply runBlocks_eq_of_atomic_equiv 𝒯 M hdet htot _ _ (by omega)
  intro i
  have hi : i.val < w₂.length := by omega
  have hget : ∀ (t : ℕ) (ht : t < (blockList k (streamSlice w (w₁.length + r * w₂.length - k)
      (w₁.length + (r + 1) * w₂.length - 1))).length),
      (blockList k (streamSlice w (w₁.length + r * w₂.length - k)
        (w₁.length + (r + 1) * w₂.length - 1)))[t]'ht =
      streamBlock k w (w₁.length + r * w₂.length + t) := by
    intro t ht
    have hbl_eq := blockList_streamSlice (k := k) w
      (i := w₁.length + r * w₂.length - k) (j := w₁.length + (r + 1) * w₂.length - 1) (by omega)
    simp only [hbl_eq, List.getElem_ofFn]
    congr 1; omega
  rw [hget i.val i.isLt]
  exact hperiod r ⟨i.val, hi⟩

/-- Backward direction of the repaired Section 6 Lemma (`main.tex:1244-1338`):
over any relational alphabet theory with the Demri–D'Souza completion property on `Fin (k + 1)`,
`AtomicPumpable` implies `UnboundedWSI` (in fact, witnessed by a single infinite conforming
stream `w`). -/
theorem unboundedWSI_of_atomicPumpable [Fintype Q_W]
    (𝒯 : RelAlphabetTheory sig α)
    (hcomp : 𝒯.HasCompletionProperty (Fin (k + 1)))
    (S : KSLA k (𝒯.toAlphabetTheory (Fin (k + 1))) Q_S) (hspec : S.IsInputSpecifier)
    (PA : KSLA k (𝒯.toAlphabetTheory (Fin (k + 1))) Q_P)
    (hPA_det : PA.IsDeterministic) (hPA_tot : PA.IsTotal)
    (WA : KSLA k (𝒯.toAlphabetTheory (Fin (k + 1))) Q_W)
    (hWA_det : WA.IsDeterministic) (hWA_tot : WA.IsTotal)
    (hpump : AtomicPumpable 𝒯 S hspec.total PA hPA_tot WA hWA_tot) :
    UnboundedWSI S PA hPA_tot WA hWA_tot := by
  rcases hpump with ⟨w₁, w₂, w₃, s, p, q, hw₁, hw₂, _, hq_nd, hs_fin, hp_fin,
    hS₁, hS₂, _, hP₁, hP₂, _, hW₁, hW₂, _, _, _, _, hat_eq⟩
  let u₁ := wordSuffix k w₁
  let u₂ := wordSuffix k (w₁ ++ w₂)
  have hL : 1 ≤ w₂.length := le_trans (le_max_left 1 k) hw₂
  have hbl_len : (blockList k (u₁ ++ w₂)).length = w₂.length := by
    rw [length_blockList, List.length_append, length_wordSuffix (by omega)]
    omega
  let refBlocks : Fin w₂.length → (Fin (k + 1) → α) := fun j ↦
    (blockList k (u₁ ++ w₂))[j.val]'(by omega)
  have hinit : 𝒯.atomicType (fun j : Fin k ↦ u₁[j.val]'(by
      rw [length_wordSuffix (by omega)]; exact j.isLt)) =
      𝒯.atomicType (fun j : Fin k ↦ refBlocks ⟨0, by omega⟩ j.castSucc) := by
    congr 1; funext j
    simp only [refBlocks]
    rw [getElem_blockList, List.getElem_append_left (by
      rw [length_wordSuffix (by omega)]; simp)]
    simp
  have hoverlap : ∀ m : ℕ,
      𝒯.atomicType (fun j : Fin k ↦ refBlocks ⟨m % w₂.length, Nat.mod_lt m (by omega)⟩ j.succ) =
      𝒯.atomicType (fun j : Fin k ↦
        refBlocks ⟨(m + 1) % w₂.length, Nat.mod_lt (m + 1) (by omega)⟩ j.castSucc) := by
    intro m
    by_cases hwrap : m % w₂.length + 1 < w₂.length
    · have hmod : (m + 1) % w₂.length = m % w₂.length + 1 := by
        have := Nat.div_add_mod m w₂.length
        have h1 : m + 1 = w₂.length * (m / w₂.length) + (m % w₂.length + 1) := by omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
      congr 1; funext j
      simp only [refBlocks]
      rw [getElem_blockList, getElem_blockList]
      congr 1; simp [hmod]; omega
    · have hlast : m % w₂.length = w₂.length - 1 := by
        have := Nat.mod_lt m (by omega : 0 < w₂.length); omega
      have hmod0 : (m + 1) % w₂.length = 0 := by
        have hdiv := Nat.div_add_mod m w₂.length
        have hmul : w₂.length * (m / w₂.length + 1) = w₂.length * (m / w₂.length) + w₂.length := by
          ring
        have h1 : m + 1 = w₂.length * (m / w₂.length + 1) := by omega
        rw [h1, Nat.mul_mod_right]
      have hright : (fun j : Fin k ↦
          refBlocks ⟨m % w₂.length, Nat.mod_lt m (by omega)⟩ j.succ) =
          fun j : Fin k ↦ u₂[j.val]'(by
            rw [length_wordSuffix (by simp; omega)]; exact j.isLt) := by
        funext j
        simp only [refBlocks, u₂]
        rw [getElem_blockList, getElem_wordSuffix]
        have hu₁_len : u₁.length = k := length_wordSuffix (by omega)
        have hkm : w₂.length - 1 + (j.val + 1) = w₂.length + j.val := by omega
        by_cases hj : w₂.length + j.val < k
        · rw [List.getElem_append_left (by simp [hlast, hu₁_len]; omega), getElem_wordSuffix,
            List.getElem_append_left (by simp; omega)]
          congr 1; simp [hlast]; omega
        · rw [List.getElem_append_right (by simp [hlast, hu₁_len]; omega),
            List.getElem_append_right (by simp; omega)]
          congr 1; simp [hu₁_len, hlast]; omega
      have hleft : (fun j : Fin k ↦
          refBlocks ⟨(m + 1) % w₂.length, Nat.mod_lt (m + 1) (by omega)⟩ j.castSucc) =
          fun j : Fin k ↦ u₁[j.val]'(by rw [length_wordSuffix (by omega)]; exact j.isLt) := by
        funext j
        simp only [refBlocks]
        rw [getElem_blockList,
          List.getElem_append_left (by
            rw [length_wordSuffix (by omega)]; simp [hmod0])]
        simp [hmod0]
      rw [hright, hleft]
      exact hat_eq.symm
  let pref := buildPeriodicPrefix 𝒯 hcomp w₁ hw₁ hL refBlocks hinit hoverlap
  let w : ℕ → α := fun i ↦ (pref (i + 1)).pref[i]'(by have := (pref (i + 1)).hlen; omega)
  have hw_eq : ∀ (m i : ℕ) (hi : i < (pref m).pref.length), w i = (pref m).pref[i]'hi := by
    intro m i hi
    have hlen_m := (pref m).hlen
    by_cases hle : i + 1 ≤ m
    · exact (buildPeriodicPrefix_mono 𝒯 hcomp w₁ hw₁ hL refBlocks hinit hoverlap hle i
        (by
          have := (buildPeriodicPrefix 𝒯 hcomp w₁ hw₁ hL refBlocks hinit hoverlap (i + 1)).hlen
          omega)).symm
    · exact buildPeriodicPrefix_mono 𝒯 hcomp w₁ hw₁ hL refBlocks hinit hoverlap
        (by omega : m ≤ i + 1) i hi
  have hw_init : streamSlice w 0 (w₁.length - 1) = w₁ := by
    apply List.ext_getElem
    · rw [length_streamSlice]; omega
    · intro i h₁ h₂
      rw [getElem_streamSlice w 0 (w₁.length - 1) i (by omega), Nat.zero_add]
      have hi : i < (pref 0).pref.length := by rw [(pref 0).hlen]; omega
      rw [hw_eq 0 i hi]
      exact (pref 0).hbase i h₂
  have hperiod_blocks : ∀ (r : ℕ) (j : Fin w₂.length),
      𝒯.atomicType (streamBlock k w (w₁.length + r * w₂.length + j.val)) =
        𝒯.atomicType (refBlocks j) := by
    intro r j
    let pos := r * w₂.length + j.val
    let m := pos + 1
    have hblk_eq : streamBlock k w (w₁.length + pos) =
        fun x : Fin (k + 1) ↦ (pref m).pref[w₁.length + pos - k + x.val]'(by
          have := (pref m).hlen; omega) := by
      funext x
      rw [streamBlock_apply, hw_eq m _ (by have := (pref m).hlen; omega)]
    rw [Nat.add_assoc, hblk_eq]
    have hmod : pos % w₂.length = j.val := by
      simp only [pos, Nat.mul_add_mod', Nat.mod_eq_of_lt j.isLt]
    have h := (pref m).hblks hw₁ pos (Nat.lt_succ_self pos)
    simpa [hmod] using h
  have hS_at : ∀ r : ℕ,
      S.runBlocks hspec.total S.init
        (blockList k (streamSlice w 0 (w₁.length - 1 + r * w₂.length))) = s := by
    intro r
    induction r with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero, hw_init]
      exact (S.reachable_iff_runBlocks hspec.det hspec.total _ _ _).mp hS₁
    | succ r ih =>
      have hmul : (r + 1) * w₂.length = r * w₂.length + w₂.length := by ring
      have hsp := streamSlice_concat_blocks (k := k) w (i := 0) (m := w₁.length - 1 + r * w₂.length)
        (j := w₁.length - 1 + (r + 1) * w₂.length) (by omega) (by omega)
      rw [hsp, S.runBlocks_append, ih]
      have heq1 : w₁.length - 1 + r * w₂.length + 1 - k = w₁.length + r * w₂.length - k := by
        omega
      have heq2 : w₁.length - 1 + (r + 1) * w₂.length = w₁.length + (r + 1) * w₂.length - 1 := by
        omega
      rw [heq1, heq2,
        runBlocks_period_eq 𝒯 w w₁ w₂ hw₁ hw₂ hperiod_blocks S hspec.det hspec.total s r]
      exact (S.reachable_iff_runBlocks hspec.det hspec.total _ _ _).mp hS₂
  have hPA_at : ∀ r : ℕ,
      streamSlice w 0 (w₁.length - 1 + r * w₂.length) ∈ PA.language := by
    have hrun : ∀ r : ℕ,
        PA.runBlocks hPA_tot PA.init
          (blockList k (streamSlice w 0 (w₁.length - 1 + r * w₂.length))) = p := by
      intro r
      induction r with
      | zero =>
        simp only [Nat.zero_mul, Nat.add_zero, hw_init]
        exact (PA.reachable_iff_runBlocks hPA_det hPA_tot _ _ _).mp hP₁
      | succ r ih =>
        have hmul : (r + 1) * w₂.length = r * w₂.length + w₂.length := by ring
        have hsp := streamSlice_concat_blocks (k := k) w (i := 0)
          (m := w₁.length - 1 + r * w₂.length)
          (j := w₁.length - 1 + (r + 1) * w₂.length) (by omega) (by omega)
        rw [hsp, PA.runBlocks_append, ih]
        have heq1 : w₁.length - 1 + r * w₂.length + 1 - k = w₁.length + r * w₂.length - k := by
          omega
        have heq2 : w₁.length - 1 + (r + 1) * w₂.length = w₁.length + (r + 1) * w₂.length - 1 := by
          omega
        rw [heq1, heq2,
          runBlocks_period_eq 𝒯 w w₁ w₂ hw₁ hw₂ hperiod_blocks PA hPA_det hPA_tot p r]
        exact (PA.reachable_iff_runBlocks hPA_det hPA_tot _ _ _).mp hP₂
    intro r
    rw [KSLA.mem_language_iff]
    refine ⟨p, hp_fin, by rw [length_streamSlice]; omega, ?_⟩
    rw [PA.reachable_iff_runBlocks hPA_det hPA_tot]
    exact hrun r
  have hWA_at : ∀ (r d : ℕ), 1 ≤ d →
      WA.Reachable WA.init
        (blockList k (streamSlice w (w₁.length + r * w₂.length - k)
          (w₁.length - 1 + (r + d) * w₂.length))) q := by
    intro r d hd
    induction d with
    | zero => omega
    | succ d ih =>
      rw [WA.reachable_iff_runBlocks hWA_det hWA_tot]
      cases d with
      | zero =>
        have heq : w₁.length - 1 + (r + 1) * w₂.length = w₁.length + (r + 1) * w₂.length - 1 := by
          omega
        rw [heq, runBlocks_period_eq 𝒯 w w₁ w₂ hw₁ hw₂ hperiod_blocks WA hWA_det hWA_tot WA.init r]
        exact (WA.reachable_iff_runBlocks hWA_det hWA_tot _ _ _).mp hW₁
      | succ d =>
        have hmul1 : (r + (d + 1)) * w₂.length = r * w₂.length + (d + 1) * w₂.length :=
          Nat.add_mul r (d + 1) w₂.length
        have hmul2 : (r + (d + 1 + 1)) * w₂.length =
            (r + (d + 1)) * w₂.length + w₂.length := by ring
        have hgeL : w₂.length ≤ (d + 1) * w₂.length :=
          Nat.le_mul_of_pos_left w₂.length (by omega)
        have hsp := streamSlice_concat_blocks (k := k) w
          (i := w₁.length + r * w₂.length - k)
          (m := w₁.length - 1 + (r + (d + 1)) * w₂.length)
          (j := w₁.length - 1 + (r + (d + 1 + 1)) * w₂.length) (by omega) (by omega)
        rw [hsp, WA.runBlocks_append]
        have ih' := (WA.reachable_iff_runBlocks hWA_det hWA_tot _ _ _).mp (ih (by omega))
        rw [ih']
        have heq1 : w₁.length - 1 + (r + (d + 1)) * w₂.length + 1 - k =
            w₁.length + (r + (d + 1)) * w₂.length - k := by omega
        have heq2 : w₁.length - 1 + (r + (d + 1 + 1)) * w₂.length =
            w₁.length + (r + (d + 1) + 1) * w₂.length - 1 := by
          have hmul3 : (r + (d + 1) + 1) * w₂.length = (r + (d + 1 + 1)) * w₂.length := by ring
          omega
        rw [heq1, heq2,
          runBlocks_period_eq 𝒯 w w₁ w₂ hw₁ hw₂ hperiod_blocks WA hWA_det hWA_tot q (r + (d + 1))]
        exact (WA.reachable_iff_runBlocks hWA_det hWA_tot _ _ _).mp hW₂
  have hconf : S.ConformsTo w := by
    rw [S.conformsTo_iff]
    intro n hkn
    have hle_nm : n ≤ w₁.length - 1 + n * w₂.length := by
      have : n ≤ n * w₂.length := Nat.le_mul_of_pos_right n (by omega)
      omega
    apply S.accepts_prefix_of_isInputSpecifier hspec hkn
      (m := w₁.length - 1 + n * w₂.length) hle_nm
    rw [S.accepts_iff_runBlocks hspec.det hspec.total]
    exact ⟨by rw [length_streamSlice]; omega, by rw [hS_at n]; exact hs_fin⟩
  intro N
  let t := w₁.length + (N + 1) * w₂.length - k
  refine ⟨w, hconf, t, ?_⟩
  let f : ℕ → ℕ := fun r ↦ w₁.length + r * w₂.length
  have hf_inj : Set.InjOn f ((Finset.range N : Finset ℕ) : Set ℕ) := by
    intro r₁ _ r₂ _ heq
    have hmul_eq : r₁ * w₂.length = r₂ * w₂.length := by
      dsimp only [f] at heq
      omega
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < w₂.length) hmul_eq
  have hsub : (Finset.range N).image f ⊆ (runProcessor PA hPA_tot WA hWA_tot w t).wsi q := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    rw [Finset.mem_range] at hr
    have hi_eq : w₁.length - 1 + r * w₂.length + 1 = f r := by simp [f]; omega
    have hlt_t : w₁.length - 1 + r * w₂.length + 1 < k + t := by
      have hmul : (r + 1) * w₂.length ≤ (N + 1) * w₂.length :=
        Nat.mul_le_mul_right w₂.length (by omega)
      have hadd : (r + 1) * w₂.length = r * w₂.length + w₂.length := by ring
      omega
    rw [← hi_eq]
    refine mem_wsi_complete PA hPA_det hPA_tot WA hWA_det hWA_tot w t
      (w₁.length - 1 + r * w₂.length) (by omega) hlt_t (hPA_at r) q ?_ hq_nd
    have h1 : w₁.length - 1 + r * w₂.length + 1 - k = w₁.length + r * w₂.length - k := by omega
    have h2 : k + t - 1 = w₁.length - 1 + (r + (N + 1 - r)) * w₂.length := by
      have hadd : r + (N + 1 - r) = N + 1 := by omega
      rw [hadd]; omega
    rw [h1, h2]
    exact hWA_at r (N + 1 - r) (by omega)
  calc N = (Finset.range N).card := (Finset.card_range N).symm
    _ = ((Finset.range N).image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ ((runProcessor PA hPA_tot WA hWA_tot w t).wsi q).card := Finset.card_le_card hsub
    _ ≤ (runProcessor PA hPA_tot WA hWA_tot w t).wsiCard := by
        rw [ProcessorState.wsiCard_eq]
        exact Finset.single_le_sum
          (f := fun q' ↦ ((runProcessor PA hPA_tot WA hWA_tot w t).wsi q').card)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)

/-- Repaired Section 6 Characterization (`main.tex:1150-1338`): over a finite relational alphabet
theory with the Demri–D'Souza completion property on `Fin (k + 1)`, unbounded `WindowStartIndices`
(equivalently, simultaneous unboundedness of `WindowStartIndices` and `P`) holds if and only if
`AtomicPumpable` holds. -/
theorem unbounded_wsi_iff_atomicPumpable
    (𝒯 : RelAlphabetTheory sig α) [Finite sig.Rel]
    [Finite Q_S] [Finite Q_P] [Fintype Q_W]
    (hcomp : 𝒯.HasCompletionProperty (Fin (k + 1)))
    (S : KSLA k (𝒯.toAlphabetTheory (Fin (k + 1))) Q_S) (hspec : S.IsInputSpecifier)
    (PA : KSLA k (𝒯.toAlphabetTheory (Fin (k + 1))) Q_P)
    (hPA_det : PA.IsDeterministic) (hPA_tot : PA.IsTotal)
    (WA : KSLA k (𝒯.toAlphabetTheory (Fin (k + 1))) Q_W)
    (hWA_det : WA.IsDeterministic) (hWA_tot : WA.IsTotal) :
    UnboundedWSI S PA hPA_tot WA hWA_tot ↔
      AtomicPumpable 𝒯 S hspec.total PA hPA_tot WA hWA_tot :=
  ⟨atomicPumpable_of_unboundedWSI 𝒯 S hspec PA hPA_det hPA_tot WA hWA_det hWA_tot,
   unboundedWSI_of_atomicPumpable 𝒯 hcomp S hspec PA hPA_det hPA_tot WA hWA_det hWA_tot⟩

end Characterization

end Papers.arxiv_2209_04244
