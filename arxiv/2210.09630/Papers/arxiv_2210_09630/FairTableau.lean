module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, "Completeness of Tableau
   Calculi for Two-Dimensional Hybrid Logics", arXiv:2210.09630,
   https://arxiv.org/abs/2210.09630, DOI: https://doi.org/10.1093/logcom/exae018. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09630.Saturation

/-!
# Two-Dimensional Hybrid Product Logic: Fair Tableau Construction and Saturation

This module constructs the deterministic fair tableau scheduler
(`Papers.«arxiv-2210.09630».HplFormula.fairTableau`) and proves saturation of all open maximal
branches across HPL, HdPL, $\mathbf{TAB}+Dec$, and $\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$:
- Minimal-key candidate scheduling (`Papers.«arxiv-2210.09630».HplFormula.fairCandKey`,
  `Papers.«arxiv-2210.09630».HplFormula.SingleRule`,
  `Papers.«arxiv-2210.09630».HplFormula.PairRule`,
  `Papers.«arxiv-2210.09630».HplFormula.FairRule`,
  `Papers.«arxiv-2210.09630».HplFormula.fairStepChildren`).
- Permanent disabling of fired rule instances along descendants and pigeonhole fairness
  along infinite branches
  (`Papers.«arxiv-2210.09630».HplFormula.isSaturated_branchSet_fairTableau`).
- Leaf saturation for any non-closed node admitting no `Step`
  (`Papers.«arxiv-2210.09630».HplFormula.isSaturated_of_not_step`), existence of saturated maximal
  derivation tableaux (`Lemma 5.4`,
  `Papers.«arxiv-2210.09630».HplFormula.exists_saturated_tableau`), and the non-provability
  open-saturated-branch corollary
  (`Papers.«arxiv-2210.09630».HplFormula.exists_open_saturated_branch_of_not_provable`).

## Main declarations

- `Papers.«arxiv-2210.09630».HplFormula.fairCandKey`,
  `Papers.«arxiv-2210.09630».HplFormula.SingleRule`,
  `Papers.«arxiv-2210.09630».HplFormula.PairRule`,
  `Papers.«arxiv-2210.09630».HplFormula.FairRule`,
  `Papers.«arxiv-2210.09630».HplFormula.fairStepChildren`,
  `Papers.«arxiv-2210.09630».HplFormula.fairTableauFrom`,
  `Papers.«arxiv-2210.09630».HplFormula.fairTableau`.
- `Papers.«arxiv-2210.09630».HplFormula.isDerivationTableau_fairTableau`,
  `Papers.«arxiv-2210.09630».HplFormula.isMaximalTableau_fairTableau`.
- `Papers.«arxiv-2210.09630».HplFormula.isSaturated_of_not_step`,
  `Papers.«arxiv-2210.09630».HplFormula.isSaturated_branchSet_of_isMaximalTableau_finite`,
  `Papers.«arxiv-2210.09630».HplFormula.isSaturated_branchSet_fairTableau`.
- `Papers.«arxiv-2210.09630».HplFormula.exists_saturated_tableau`,
  `Papers.«arxiv-2210.09630».HplFormula.exists_open_saturated_branch_of_not_provable`.

## Source correspondence

- `main.tex` (`\label{lemconst}`, Lemma 5.4; Subsection 6.3
  (`\label{defsatd}`) and Subsection 6.4 (Definition 6.14)):
  `Papers.«arxiv-2210.09630».HplFormula.fairTableau`,
  `Papers.«arxiv-2210.09630».HplFormula.isSaturated_branchSet_fairTableau`,
  `Papers.«arxiv-2210.09630».HplFormula.exists_saturated_tableau`,
  `Papers.«arxiv-2210.09630».HplFormula.exists_open_saturated_branch_of_not_provable`.

## Formalization notes

- In `main.tex` (`\label{lemconst}`), the breadth-first
  construction of $\mathcal{T} = \bigcup_n \mathcal{T}_n$ sketches simultaneous rule
  applications without fixing a deterministic scheduler for infinitely many potential fresh
  nominals or two-premise rules; `Papers.«arxiv-2210.09630».HplFormula.fairTableau` supplies an
  explicit minimal-key scheduler weighted by `(pos₁ + pos₂)^2 + pos₁` with deterministic fresh
  nominals from `Papers.«arxiv-2210.09630».HplFormula.exists_fresh_nom1` /
  `Papers.«arxiv-2210.09630».HplFormula.exists_fresh_nom2`.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2210_09630

namespace HplFormula

section FairScheduler

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Candidate key `(pos₁ + pos₂)^2 + pos₁` packed with rule tag `tag : Fin 23` for fair
tableau scheduling. -/
def fairCandKey (tag : Fin 23) (pos₁ pos₂ : ℕ) : ℕ :=
  23 * ((pos₁ + pos₂) * (pos₁ + pos₂) + pos₁) + tag.val

/-- Definitional expansion of `fairCandKey`. -/
lemma fairCandKey_def (tag : Fin 23) (pos₁ pos₂ : ℕ) :
    fairCandKey tag pos₁ pos₂ = 23 * ((pos₁ + pos₂) * (pos₁ + pos₂) + pos₁) + tag.val := rfl

private lemma fairCandKey_inj {t₁ t₂ : Fin 23} {p₁ p₂ q₁ q₂ : ℕ}
    (h : fairCandKey t₁ p₁ p₂ = fairCandKey t₂ q₁ q₂) : t₁ = t₂ ∧ p₁ = q₁ ∧ p₂ = q₂ := by
  rw [fairCandKey_def, fairCandKey_def] at h
  have ht₁ := t₁.isLt; have ht₂ := t₂.isLt
  have hm : (p₁ + p₂) * (p₁ + p₂) + p₁ = (q₁ + q₂) * (q₁ + q₂) + q₁ := by omega
  have ht : t₁.val = t₂.val := by omega
  have hp : p₁ ≤ p₁ + p₂ := Nat.le_add_right _ _
  have hq : q₁ ≤ q₁ + q₂ := Nat.le_add_right _ _
  have hS : p₁ + p₂ = q₁ + q₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : (p₁ + p₂ + 1) * (p₁ + p₂ + 1) ≤ (q₁ + q₂) * (q₁ + q₂) := Nat.mul_le_mul hlt hlt
      have h2 : (p₁ + p₂) * (p₁ + p₂) + 2 * (p₁ + p₂) + 1 = (p₁ + p₂ + 1) * (p₁ + p₂ + 1) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      omega
    · have h1 : (q₁ + q₂ + 1) * (q₁ + q₂ + 1) ≤ (p₁ + p₂) * (p₁ + p₂) := Nat.mul_le_mul hlt hlt
      have h2 : (q₁ + q₂) * (q₁ + q₂) + 2 * (q₁ + q₂) + 1 = (q₁ + q₂ + 1) * (q₁ + q₂ + 1) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      omega
  rw [hS] at hm
  exact ⟨Fin.ext ht, by omega, by omega⟩

/-- Single-premise deterministic-conclusion tableau rules indexed by `Fin 9`. -/
inductive SingleRule : Fin 9 → TabEntry P N₁ N₂ → TabEntry P N₁ N₂ → Prop
  | negNeg (i : N₁) (a : N₂) (φ : HplFormula P N₁ N₂) (acc : Bool) :
      SingleRule 0 ⟨.at1 i (.at2 a (.neg (.neg φ))), acc⟩ ⟨.at1 i (.at2 a φ), false⟩
  | at1 (i j : N₁) (a : N₂) (φ : HplFormula P N₁ N₂) (acc : Bool) :
      SingleRule 1 ⟨.at1 i (.at2 a (.at1 j φ)), acc⟩ ⟨.at1 j (.at2 a φ), false⟩
  | at2 (i : N₁) (a b : N₂) (φ : HplFormula P N₁ N₂) (acc : Bool) :
      SingleRule 2 ⟨.at1 i (.at2 a (.at2 b φ)), acc⟩ ⟨.at1 i (.at2 b φ), false⟩
  | negAt1 (i j : N₁) (a : N₂) (φ : HplFormula P N₁ N₂) (acc : Bool) :
      SingleRule 3 ⟨.at1 i (.at2 a (.neg (.at1 j φ))), acc⟩ ⟨.at1 j (.at2 a (.neg φ)), false⟩
  | negAt2 (i : N₁) (a b : N₂) (φ : HplFormula P N₁ N₂) (acc : Bool) :
      SingleRule 4 ⟨.at1 i (.at2 a (.neg (.at2 b φ))), acc⟩ ⟨.at1 i (.at2 b (.neg φ)), false⟩
  | red1 (i : N₁) (a : N₂) (s : HplFormula P N₁ N₂) (acc : Bool) (hs : IsNom1Lit s) :
      SingleRule 5 ⟨.at1 i (.at2 a s), acc⟩ ⟨.at1 i s, false⟩
  | red2 (i : N₁) (a : N₂) (t : HplFormula P N₁ N₂) (acc : Bool) (ht : IsNom2Lit t) :
      SingleRule 6 ⟨.at1 i (.at2 a t), acc⟩ ⟨.at2 a t, false⟩
  | neg1 (i j : N₁) (acc : Bool) :
      SingleRule 7 ⟨.at1 i (.neg (.nom1 j)), acc⟩ ⟨.at1 j (.nom1 j), false⟩
  | neg2 (a b : N₂) (acc : Bool) :
      SingleRule 8 ⟨.at2 a (.neg (.nom2 b)), acc⟩ ⟨.at2 b (.nom2 b), false⟩

private lemma SingleRule.unique {k : Fin 9} {e₁ eOut₁ eOut₂ : TabEntry P N₁ N₂}
    (h₁ : SingleRule k e₁ eOut₁) (h₂ : SingleRule k e₁ eOut₂) : eOut₁ = eOut₂ := by
  cases h₁ <;> cases h₂ <;> rfl

private lemma SingleRule.step {c : HybridCalculus} {nd : TableauNode P N₁ N₂} {k : Fin 9}
    {e₁ eOut : TabEntry P N₁ N₂} (h : SingleRule k e₁ eOut)
    (hm : e₁ ∈ nd.entries) (hn : eOut ∉ nd.entries) :
    Step c nd [appendNew nd [eOut]] := by
  cases h with
  | negNeg i a φ acc => exact .negNeg c nd i a φ acc hm hn
  | at1 i j a φ acc => exact .at1 c nd i j a φ acc hm hn
  | at2 i a b φ acc => exact .at2 c nd i a b φ acc hm hn
  | negAt1 i j a φ acc => exact .negAt1 c nd i j a φ acc hm hn
  | negAt2 i a b φ acc => exact .negAt2 c nd i a b φ acc hm hn
  | red1 i a s acc hs => exact .red1 c nd i a s acc hs hm hn
  | red2 i a t acc ht => exact .red2 c nd i a t acc ht hm hn
  | neg1 i j acc => exact .neg1 c nd i j acc hm hn
  | neg2 a b acc => exact .neg2 c nd a b acc hm hn

/-- Two-premise deterministic-conclusion tableau rules indexed by `Fin 9`. -/
inductive PairRule :
    HybridCalculus → Fin 9 → TabEntry P N₁ N₂ → TabEntry P N₁ N₂ → TabEntry P N₁ N₂ → Prop
  | negDia1 (c : HybridCalculus) (i j : N₁) (a : N₂) (φ : HplFormula P N₁ N₂)
      (acc₁ acc₂ : Bool) :
      PairRule c 0 ⟨.at1 i (.at2 a (.neg (.dia1 φ))), acc₁⟩ ⟨.at1 i (.dia1 (.nom1 j)), acc₂⟩
        ⟨.at1 j (.at2 a (.neg φ)), false⟩
  | negDia2 (c : HybridCalculus) (hc : c = .hpl) (i : N₁) (a b : N₂) (φ : HplFormula P N₁ N₂)
      (acc₁ acc₂ : Bool) :
      PairRule c 1 ⟨.at1 i (.at2 a (.neg (.dia2 φ))), acc₁⟩ ⟨.at2 a (.dia2 (.nom2 b)), acc₂⟩
        ⟨.at1 i (.at2 b (.neg φ)), false⟩
  | negDia2d (c : HybridCalculus) (hc : c ≠ .hpl) (i : N₁) (a b : N₂) (φ : HplFormula P N₁ N₂)
      (acc₁ acc₂ : Bool) :
      PairRule c 2 ⟨.at1 i (.at2 a (.neg (.dia2 φ))), acc₁⟩
        ⟨.at1 i (.at2 a (.dia2 (.nom2 b))), acc₂⟩ ⟨.at1 i (.at2 b (.neg φ)), false⟩
  | id1 (c : HybridCalculus) (i j : N₁) (a : N₂) (φ : HplFormula P N₁ N₂) (acc₁ acc₂ : Bool)
      (hacc : c = .hpl ∨ (acc₁ = false ∧ acc₂ = false)) :
      PairRule c 3 ⟨.at1 i (.at2 a φ), acc₁⟩ ⟨.at1 i (.nom1 j), acc₂⟩
        ⟨.at1 j (.at2 a φ), false⟩
  | id2 (c : HybridCalculus) (i : N₁) (a b : N₂) (φ : HplFormula P N₁ N₂) (acc₁ acc₂ : Bool)
      (hacc : c = .hpl ∨ (acc₁ = false ∧ acc₂ = false)) :
      PairRule c 4 ⟨.at1 i (.at2 a φ), acc₁⟩ ⟨.at2 a (.nom2 b), acc₂⟩
        ⟨.at1 i (.at2 b φ), false⟩
  | id1' (c : HybridCalculus) (i j : N₁) (s : HplFormula P N₁ N₂) (acc₁ acc₂ : Bool)
      (hs : IsNom1Lit s) :
      PairRule c 5 ⟨.at1 i s, acc₁⟩ ⟨.at1 i (.nom1 j), acc₂⟩ ⟨.at1 j s, false⟩
  | id2' (c : HybridCalculus) (a b : N₂) (t : HplFormula P N₁ N₂) (acc₁ acc₂ : Bool)
      (ht : IsNom2Lit t) :
      PairRule c 6 ⟨.at2 a t, acc₁⟩ ⟨.at2 a (.nom2 b), acc₂⟩ ⟨.at2 b t, false⟩
  | dec (c : HybridCalculus) (hc : c = .tabDec ∨ c = .tabDecBridge) (i j : N₁) (a b : N₂) :
      PairRule c 7 ⟨.at1 i (.dia1 (.nom1 j)), true⟩ ⟨.at1 j (.at2 a (.dia2 (.nom2 b))), true⟩
        ⟨.at1 i (.at2 a (.dia2 (.nom2 b))), true⟩
  | bridge1 (c : HybridCalculus) (hc : c = .tabDecBridge) (i j k : N₁) (acc : Bool) :
      PairRule c 8 ⟨.at1 i (.dia1 (.nom1 j)), true⟩ ⟨.at1 j (.nom1 k), acc⟩
        ⟨.at1 i (.dia1 (.nom1 k)), true⟩

private lemma PairRule.unique {c : HybridCalculus} {k : Fin 9}
    {e₁ e₂ eOut₁ eOut₂ : TabEntry P N₁ N₂}
    (h₁ : PairRule c k e₁ e₂ eOut₁) (h₂ : PairRule c k e₁ e₂ eOut₂) : eOut₁ = eOut₂ := by
  cases h₁ <;> cases h₂ <;> rfl

private lemma PairRule.step {c : HybridCalculus} {nd : TableauNode P N₁ N₂} {k : Fin 9}
    {e₁ e₂ eOut : TabEntry P N₁ N₂} (h : PairRule c k e₁ e₂ eOut)
    (hm₁ : e₁ ∈ nd.entries) (hm₂ : e₂ ∈ nd.entries) (hn : eOut ∉ nd.entries) :
    Step c nd [appendNew nd [eOut]] := by
  cases h with
  | negDia1 i j a φ acc₁ acc₂ => exact .negDia1 c nd i j a φ acc₁ acc₂ hm₁ hm₂ hn
  | negDia2 hc i a b φ acc₁ acc₂ => exact .negDia2 c nd i a b φ acc₁ acc₂ hc hm₁ hm₂ hn
  | negDia2d hc i a b φ acc₁ acc₂ => exact .negDia2d c nd i a b φ acc₁ acc₂ hc hm₁ hm₂ hn
  | id1 i j a φ acc₁ acc₂ hacc => exact .id1 c nd i j a φ acc₁ acc₂ hm₁ hm₂ hacc hn
  | id2 i a b φ acc₁ acc₂ hacc => exact .id2 c nd i a b φ acc₁ acc₂ hm₁ hm₂ hacc hn
  | id1' i j s acc₁ acc₂ hs => exact .id1' c nd i j s acc₁ acc₂ hs hm₁ hm₂ hn
  | id2' a b t acc₁ acc₂ ht => exact .id2' c nd a b t acc₁ acc₂ ht hm₁ hm₂ hn
  | dec hc i j a b => exact .dec c nd i j a b hc hm₁ hm₂ hn
  | bridge1 hc i j k acc => exact .bridge1 c nd i j k acc hc hm₁ hm₂ hn

/-- Indexed fair rule firing relation `FairRule c nd tag pos₁ pos₂ ch` packing all 23 rules of
`Step c` with deterministic fresh nominal choice on `[◇₁]`, `[◇₂]`, and `[◇₂^d]`. -/
inductive FairRule [Infinite N₁] [Infinite N₂] :
    HybridCalculus → TableauNode P N₁ N₂ → Fin 23 → ℕ → ℕ →
    List (TableauNode P N₁ N₂) → Prop
  | single (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (k : Fin 9) (pos₁ : ℕ)
      (e₁ eOut : TabEntry P N₁ N₂) (hp : nd.entries[pos₁]? = some e₁)
      (hr : SingleRule k e₁ eOut) (hn : eOut ∉ nd.entries) :
      FairRule c nd ⟨k.1, by omega⟩ pos₁ 0 [appendNew nd [eOut]]
  | and (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (pos₁ : ℕ) (i : N₁) (a : N₂)
      (φ ψ : HplFormula P N₁ N₂) (acc : Bool)
      (hp : nd.entries[pos₁]? = some ⟨.at1 i (.at2 a (.and φ ψ)), acc⟩)
      (hn : ⟨.at1 i (.at2 a φ), false⟩ ∉ nd.entries ∨
        ⟨.at1 i (.at2 a ψ), false⟩ ∉ nd.entries) :
      FairRule c nd 9 pos₁ 0
        [appendNew nd [⟨.at1 i (.at2 a φ), false⟩, ⟨.at1 i (.at2 a ψ), false⟩]]
  | negAnd (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (pos₁ : ℕ) (i : N₁) (a : N₂)
      (φ ψ : HplFormula P N₁ N₂) (acc : Bool)
      (hp : nd.entries[pos₁]? = some ⟨.at1 i (.at2 a (.neg (.and φ ψ))), acc⟩)
      (hn₁ : ⟨.at1 i (.at2 a (.neg φ)), false⟩ ∉ nd.entries)
      (hn₂ : ⟨.at1 i (.at2 a (.neg ψ)), false⟩ ∉ nd.entries) :
      FairRule c nd 10 pos₁ 0
        [appendNew nd [⟨.at1 i (.at2 a (.neg φ)), false⟩],
         appendNew nd [⟨.at1 i (.at2 a (.neg ψ)), false⟩]]
  | dia1 (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (pos₁ : ℕ) (i : N₁) (a : N₂)
      (φ : HplFormula P N₁ N₂) (hp : nd.entries[pos₁]? = some ⟨.at1 i (.at2 a (.dia1 φ)), false⟩)
      (hun : .at1 i (.at2 a (.dia1 φ)) ∉ nd.expandedDia1) :
      FairRule c nd 11 pos₁ 0
        [⟨nd.entries ++
            [⟨.at1 i (.dia1 (.nom1
                (Classical.choose (exists_fresh_nom1 _ (branchNoms1_finite nd.entries))))),
              true⟩,
             ⟨.at1 (Classical.choose (exists_fresh_nom1 _ (branchNoms1_finite nd.entries)))
                (.at2 a φ), false⟩],
          .at1 i (.at2 a (.dia1 φ)) :: nd.expandedDia1, nd.expandedDia2⟩]
  | dia2 (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (pos₁ : ℕ) (i : N₁) (a : N₂)
      (φ : HplFormula P N₁ N₂) (hc : c = .hpl)
      (hp : nd.entries[pos₁]? = some ⟨.at1 i (.at2 a (.dia2 φ)), false⟩)
      (hun : .at1 i (.at2 a (.dia2 φ)) ∉ nd.expandedDia2) :
      FairRule c nd 12 pos₁ 0
        [⟨nd.entries ++
            [⟨.at2 a (.dia2 (.nom2
                (Classical.choose (exists_fresh_nom2 _ (branchNoms2_finite nd.entries))))),
              false⟩,
             ⟨.at1 i (.at2 (Classical.choose (exists_fresh_nom2 _ (branchNoms2_finite nd.entries)))
                φ), false⟩],
          nd.expandedDia1, .at1 i (.at2 a (.dia2 φ)) :: nd.expandedDia2⟩]
  | dia2d (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (pos₁ : ℕ) (i : N₁) (a : N₂)
      (φ : HplFormula P N₁ N₂) (hc : c ≠ .hpl)
      (hp : nd.entries[pos₁]? = some ⟨.at1 i (.at2 a (.dia2 φ)), false⟩)
      (hun : .at1 i (.at2 a (.dia2 φ)) ∉ nd.expandedDia2) :
      FairRule c nd 13 pos₁ 0
        [⟨nd.entries ++
            [⟨.at1 i (.at2 a (.dia2 (.nom2
                (Classical.choose (exists_fresh_nom2 _ (branchNoms2_finite nd.entries)))))),
              true⟩,
             ⟨.at1 i (.at2 (Classical.choose (exists_fresh_nom2 _ (branchNoms2_finite nd.entries)))
                φ), false⟩],
          nd.expandedDia1, .at1 i (.at2 a (.dia2 φ)) :: nd.expandedDia2⟩]
  | pair (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (k : Fin 9) (pos₁ pos₂ : ℕ)
      (e₁ e₂ eOut : TabEntry P N₁ N₂) (hp₁ : nd.entries[pos₁]? = some e₁)
      (hp₂ : nd.entries[pos₂]? = some e₂) (hr : PairRule c k e₁ e₂ eOut) (hn : eOut ∉ nd.entries) :
      FairRule c nd ⟨k.1 + 14, by omega⟩ pos₁ pos₂ [appendNew nd [eOut]]

private lemma step_of_fairRule [Infinite N₁] [Infinite N₂] {c : HybridCalculus}
    {nd : TableauNode P N₁ N₂} {tag : Fin 23} {pos₁ pos₂ : ℕ} {ch : List (TableauNode P N₁ N₂)}
    (h : FairRule c nd tag pos₁ pos₂ ch) : Step c nd ch := by
  cases h with
  | single k pos₁ e₁ eOut hp hr hn => exact hr.step (List.mem_of_getElem? hp) hn
  | and pos₁ i a φ ψ acc hp hn => exact .and_of_notMem (List.mem_of_getElem? hp) hn
  | negAnd pos₁ i a φ ψ acc hp hn₁ hn₂ =>
    exact .negAnd c nd i a φ ψ acc (List.mem_of_getElem? hp) hn₁ hn₂
  | dia1 pos₁ i a φ hp hun =>
    exact .dia1 c nd i _ a φ (List.mem_of_getElem? hp) hun
      (Classical.choose_spec (exists_fresh_nom1 _ (branchNoms1_finite nd.entries)))
  | dia2 pos₁ i a φ hc hp hun =>
    exact .dia2 c nd i a _ φ hc (List.mem_of_getElem? hp) hun
      (Classical.choose_spec (exists_fresh_nom2 _ (branchNoms2_finite nd.entries)))
  | dia2d pos₁ i a φ hc hp hun =>
    exact .dia2d c nd i a _ φ hc (List.mem_of_getElem? hp) hun
      (Classical.choose_spec (exists_fresh_nom2 _ (branchNoms2_finite nd.entries)))
  | pair k pos₁ pos₂ e₁ e₂ eOut hp₁ hp₂ hr hn =>
    exact hr.step (List.mem_of_getElem? hp₁) (List.mem_of_getElem? hp₂) hn

private lemma exists_fairRule_of_step [Infinite N₁] [Infinite N₂] {c : HybridCalculus}
    {nd : TableauNode P N₁ N₂} {ch : List (TableauNode P N₁ N₂)} (hstep : Step c nd ch) :
    ∃ tag pos₁ pos₂ ch', FairRule c nd tag pos₁ pos₂ ch' := by
  have g1 : ∀ {e₁ eOut : TabEntry P N₁ N₂} {k : Fin 9},
      SingleRule k e₁ eOut → e₁ ∈ nd.entries → eOut ∉ nd.entries →
      ∃ tag pos₁ pos₂ ch', FairRule c nd tag pos₁ pos₂ ch' := fun {e₁ eOut k} hr hm hn ↦
    let ⟨p, hp⟩ := List.mem_iff_getElem?.mp hm
    ⟨_, p, 0, _, .single c nd k p e₁ eOut hp hr hn⟩
  have g2 : ∀ {e₁ e₂ eOut : TabEntry P N₁ N₂} {k : Fin 9},
      PairRule c k e₁ e₂ eOut → e₁ ∈ nd.entries → e₂ ∈ nd.entries → eOut ∉ nd.entries →
      ∃ tag pos₁ pos₂ ch', FairRule c nd tag pos₁ pos₂ ch' := fun {e₁ e₂ eOut k} hr h₁ h₂ hn ↦
    let ⟨p₁, hp₁⟩ := List.mem_iff_getElem?.mp h₁
    let ⟨p₂, hp₂⟩ := List.mem_iff_getElem?.mp h₂
    ⟨_, p₁, p₂, _, .pair c nd k p₁ p₂ e₁ e₂ eOut hp₁ hp₂ hr hn⟩
  cases hstep with
  | negNeg i a φ acc hm hn => exact g1 (.negNeg i a φ acc) hm hn
  | at1 i j a φ acc hm hn => exact g1 (.at1 i j a φ acc) hm hn
  | at2 i a b φ acc hm hn => exact g1 (.at2 i a b φ acc) hm hn
  | negAt1 i j a φ acc hm hn => exact g1 (.negAt1 i j a φ acc) hm hn
  | negAt2 i a b φ acc hm hn => exact g1 (.negAt2 i a b φ acc) hm hn
  | red1 i a s acc hs hm hn => exact g1 (.red1 i a s acc hs) hm hn
  | red2 i a t acc ht hm hn => exact g1 (.red2 i a t acc ht) hm hn
  | neg1 i j acc hm hn => exact g1 (.neg1 i j acc) hm hn
  | neg2 a b acc hm hn => exact g1 (.neg2 a b acc) hm hn
  | negDia1 i j a φ acc₁ acc₂ h₁ h₂ hn => exact g2 (.negDia1 c i j a φ acc₁ acc₂) h₁ h₂ hn
  | negDia2 i a b φ acc₁ acc₂ hc h₁ h₂ hn => exact g2 (.negDia2 c hc i a b φ acc₁ acc₂) h₁ h₂ hn
  | negDia2d i a b φ acc₁ acc₂ hc h₁ h₂ hn => exact g2 (.negDia2d c hc i a b φ acc₁ acc₂) h₁ h₂ hn
  | id1 i j a φ acc₁ acc₂ h₁ h₂ hacc hn => exact g2 (.id1 c i j a φ acc₁ acc₂ hacc) h₁ h₂ hn
  | id2 i a b φ acc₁ acc₂ h₁ h₂ hacc hn => exact g2 (.id2 c i a b φ acc₁ acc₂ hacc) h₁ h₂ hn
  | id1' i j s acc₁ acc₂ hs h₁ h₂ hn => exact g2 (.id1' c i j s acc₁ acc₂ hs) h₁ h₂ hn
  | id2' a b t acc₁ acc₂ ht h₁ h₂ hn => exact g2 (.id2' c a b t acc₁ acc₂ ht) h₁ h₂ hn
  | dec i j a b hc h₁ h₂ hn => exact g2 (.dec c hc i j a b) h₁ h₂ hn
  | bridge1 i j k acc hc h₁ h₂ hn => exact g2 (.bridge1 c hc i j k acc) h₁ h₂ hn
  | and i a φ ψ acc hm hn =>
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hm
    rcases hn with ⟨e, he, hnot⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨9, p, 0, _, .and c nd p i a φ ψ acc hp (Or.inl hnot)⟩
    · exact ⟨9, p, 0, _, .and c nd p i a φ ψ acc hp (Or.inr hnot)⟩
  | negAnd i a φ ψ acc hm hn₁ hn₂ =>
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hm
    exact ⟨10, p, 0, _, .negAnd c nd p i a φ ψ acc hp hn₁ hn₂⟩
  | dia1 i _ a φ hm hun _ =>
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hm
    exact ⟨11, p, 0, _, .dia1 c nd p i a φ hp hun⟩
  | dia2 i a _ φ hc hm hun _ =>
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hm
    exact ⟨12, p, 0, _, .dia2 c nd p i a φ hc hp hun⟩
  | dia2d i a _ φ hc hm hun _ =>
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hm
    exact ⟨13, p, 0, _, .dia2d c nd p i a φ hc hp hun⟩

private lemma getElem?_of_isPrefix {α : Type*} {l₁ l₂ : List α} {p : ℕ} {x : α}
    (hpre : l₁ <+: l₂) (h₁ : l₁[p]? = some x) : l₂[p]? = some x := by
  rcases hpre with ⟨t, rfl⟩
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h₁).1, h₁]

private lemma getElem?_eq_of_isPrefix {α : Type*} {l₁ l₂ : List α} {p : ℕ} {x y : α}
    (hpre : l₁ <+: l₂) (h₁ : l₁[p]? = some x) (h₂ : l₂[p]? = some y) : x = y :=
  Option.some.inj ((getElem?_of_isPrefix hpre h₁).symm.trans h₂)

private lemma fairRule_disabled_of_descendant [Infinite N₁] [Infinite N₂]
    {c : HybridCalculus} {nd nd' nd'' : TableauNode P N₁ N₂}
    {tag : Fin 23} {pos₁ pos₂ : ℕ} {ch ch₂ : List (TableauNode P N₁ N₂)}
    (hEn : FairRule c nd tag pos₁ pos₂ ch) (hmem : nd' ∈ ch)
    (hpre : nd'.entries <+: nd''.entries)
    (hex1 : ∀ f ∈ nd'.expandedDia1, f ∈ nd''.expandedDia1)
    (hex2 : ∀ f ∈ nd'.expandedDia2, f ∈ nd''.expandedDia2) :
    ¬ FairRule c nd'' tag pos₁ pos₂ ch₂ := by
  have hnd_pre : nd.entries <+: nd''.entries :=
    (step_entries_isPrefix (step_of_fairRule hEn) hmem).trans hpre
  have hsub := hpre.subset
  intro hEn2
  obtain ⟨tag', htag_eq, hEn2'⟩ : ∃ tag', tag' = tag ∧ FairRule c nd'' tag' pos₁ pos₂ ch₂ :=
    ⟨tag, rfl, hEn2⟩
  cases hEn with
  | single k pos₁ e₁ eOut hp hr _ =>
    cases hEn2' with
    | single k' _ e₁' eOut' hp' hr' hn' =>
      have hk : k = k' := Fin.ext (by have := congrArg Fin.val htag_eq; simp_all)
      subst hk
      cases getElem?_eq_of_isPrefix hnd_pre hp hp'
      cases hr.unique hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      exact hn' (hsub (by simp))
    | and => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | negAnd => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | dia1 => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | dia2 => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | dia2d => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | pair k' => have := congrArg Fin.val htag_eq; dsimp at this; omega
  | and pos₁ i a φ ψ acc hp _ =>
    cases hEn2' with
    | single k' => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | and _ i' a' φ' ψ' acc' hp' hn' =>
      cases getElem?_eq_of_isPrefix hnd_pre hp hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      rcases hn' with h1 | h2 <;> [exact h1 (hsub (by simp)); exact h2 (hsub (by simp))]
    | negAnd => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | dia1 => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | dia2 => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | dia2d => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | pair k' => have := congrArg Fin.val htag_eq; dsimp at this; omega
  | negAnd pos₁ i a φ ψ acc hp _ _ =>
    cases hEn2' with
    | single k' => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | and => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | negAnd _ i' a' φ' ψ' acc' hp' hn₁' hn₂' =>
      cases getElem?_eq_of_isPrefix hnd_pre hp hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> [exact hn₁' (hsub (by simp)); exact hn₂' (hsub (by simp))]
    | dia1 => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | dia2 => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | dia2d => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | pair k' => have := congrArg Fin.val htag_eq; dsimp at this; omega
  | dia1 pos₁ i a φ hp _ =>
    cases hEn2' with
    | single k' => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | and => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | negAnd => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | dia1 _ i' a' φ' hp' hun' =>
      cases getElem?_eq_of_isPrefix hnd_pre hp hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      exact hun' (hex1 _ List.mem_cons_self)
    | dia2 => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | dia2d => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | pair k' => have := congrArg Fin.val htag_eq; dsimp at this; omega
  | dia2 pos₁ i a φ hc hp _ =>
    cases hEn2' with
    | single k' => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | and => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | negAnd => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | dia1 => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | dia2 _ i' a' φ' _ hp' hun' =>
      cases getElem?_eq_of_isPrefix hnd_pre hp hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      exact hun' (hex2 _ List.mem_cons_self)
    | dia2d => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | pair k' => have := congrArg Fin.val htag_eq; dsimp at this; omega
  | dia2d pos₁ i a φ hc hp _ =>
    cases hEn2' with
    | single k' => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | and => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | negAnd => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | dia1 => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | dia2 => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | dia2d _ i' a' φ' _ hp' hun' =>
      cases getElem?_eq_of_isPrefix hnd_pre hp hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      exact hun' (hex2 _ List.mem_cons_self)
    | pair k' => have := congrArg Fin.val htag_eq; dsimp at this; omega
  | pair k pos₁ pos₂ e₁ e₂ eOut hp₁ hp₂ hr _ =>
    cases hEn2' with
    | single k' => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | and => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | negAnd => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | dia1 => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | dia2 => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | dia2d => have := congrArg Fin.val htag_eq; dsimp at this; omega
    | pair k' _ _ e₁' e₂' eOut' hp₁' hp₂' hr' hn' =>
      have hk : k = k' := Fin.ext (by have := congrArg Fin.val htag_eq; simp_all)
      subst hk
      cases getElem?_eq_of_isPrefix hnd_pre hp₁ hp₁'
      cases getElem?_eq_of_isPrefix hnd_pre hp₂ hp₂'
      cases hr.unique hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      exact hn' (hsub (by simp))

/-- Deterministic minimal-key child selection on node `nd` in calculus `c`. -/
noncomputable def fairStepChildren [Infinite N₁] [Infinite N₂]
    (c : HybridCalculus) (nd : TableauNode P N₁ N₂) : List (TableauNode P N₁ N₂) := by
  classical
  exact if h : ∃ k, ∃ (cand : Fin 23 × ℕ × ℕ) (ch : List (TableauNode P N₁ N₂)),
      fairCandKey cand.1 cand.2.1 cand.2.2 = k ∧ FairRule c nd cand.1 cand.2.1 cand.2.2 ch
    then Classical.choose (Classical.choose_spec (Nat.find_spec h))
    else []

/-- Definitional expansion of `fairStepChildren`. -/
lemma fairStepChildren_def [Infinite N₁] [Infinite N₂]
    (c : HybridCalculus) (nd : TableauNode P N₁ N₂) :
    fairStepChildren c nd = by
      classical
      exact if h : ∃ k, ∃ (cand : Fin 23 × ℕ × ℕ) (ch : List (TableauNode P N₁ N₂)),
          fairCandKey cand.1 cand.2.1 cand.2.2 = k ∧ FairRule c nd cand.1 cand.2.1 cand.2.2 ch
        then Classical.choose (Classical.choose_spec (Nat.find_spec h))
        else [] := rfl

private lemma fairStepChildren_step [Infinite N₁] [Infinite N₂]
    {c : HybridCalculus} {nd : TableauNode P N₁ N₂} (hstep : ∃ ch, Step c nd ch) :
    Step c nd (fairStepChildren c nd) ∧
      ∃ (k : ℕ) (cand : Fin 23 × ℕ × ℕ),
        fairCandKey cand.1 cand.2.1 cand.2.2 = k ∧
        FairRule c nd cand.1 cand.2.1 cand.2.2 (fairStepChildren c nd) ∧
        (∀ tag pos₁ pos₂ ch', FairRule c nd tag pos₁ pos₂ ch' →
          k ≤ fairCandKey tag pos₁ pos₂) := by
  classical
  obtain ⟨ch, hch⟩ := hstep
  obtain ⟨tag, pos₁, pos₂, ch', hEn⟩ := exists_fairRule_of_step hch
  have hex : ∃ k, ∃ (cand : Fin 23 × ℕ × ℕ) (ch : List (TableauNode P N₁ N₂)),
      fairCandKey cand.1 cand.2.1 cand.2.2 = k ∧ FairRule c nd cand.1 cand.2.1 cand.2.2 ch :=
    ⟨fairCandKey tag pos₁ pos₂, ⟨tag, pos₁, pos₂⟩, ch', rfl, hEn⟩
  have hspec := Classical.choose_spec (Classical.choose_spec (Nat.find_spec hex))
  have hfair : fairStepChildren c nd =
      Classical.choose (Classical.choose_spec (Nat.find_spec hex)) := by
    rw [fairStepChildren_def]
    split_ifs
    rfl
  have hmin : ∀ tag' p₁ p₂ ch'', FairRule c nd tag' p₁ p₂ ch'' →
      Nat.find hex ≤ fairCandKey tag' p₁ p₂ := fun tag' p₁ p₂ ch'' hEn' ↦
    Nat.find_min' hex ⟨⟨tag', p₁, p₂⟩, ch'', rfl, hEn'⟩
  rw [← hfair] at hspec
  exact ⟨step_of_fairRule hspec.2, Nat.find hex, Classical.choose (Nat.find_spec hex),
    hspec.1, hspec.2, hmin⟩

/-- Recursive fair tableau subtree rooted at node `nd` in calculus `c`. -/
noncomputable def fairTableauFrom [Infinite N₁] [Infinite N₂]
    (c : HybridCalculus) (nd : TableauNode P N₁ N₂) :
    List Bool → Option (TableauNode P N₁ N₂)
  | [] => some nd
  | b :: rest => by
      classical
      exact if ¬ IsClosedEntries nd.entries ∧ ∃ ch, Step c nd ch then
        match b, fairStepChildren c nd with
        | false, nd₁ :: _ => fairTableauFrom c nd₁ rest
        | true, _ :: ndR :: _ => fairTableauFrom c ndR rest
        | _, _ => none
      else none

/-- Definitional expansion of `fairTableauFrom`. -/
lemma fairTableauFrom_def [Infinite N₁] [Infinite N₂]
    (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (p : List Bool) :
    fairTableauFrom c nd p =
      match p with
      | [] => some nd
      | b :: rest => by
          classical
          exact if ¬ IsClosedEntries nd.entries ∧ ∃ ch, Step c nd ch then
            match b, fairStepChildren c nd with
            | false, nd₁ :: _ => fairTableauFrom c nd₁ rest
            | true, _ :: ndR :: _ => fairTableauFrom c ndR rest
            | _, _ => none
          else none := by
  cases p <;> rfl

/-- Evaluation of `fairTableauFrom` on `[]`. -/
@[simp, grind =]
theorem fairTableauFrom_nil [Infinite N₁] [Infinite N₂]
    (c : HybridCalculus) (nd : TableauNode P N₁ N₂) :
    fairTableauFrom c nd [] = some nd := rfl

private lemma fairTableauFrom_cons [Infinite N₁] [Infinite N₂]
    (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (b : Bool) (rest : List Bool) :
    fairTableauFrom c nd (b :: rest) = by
      classical
      exact if ¬ IsClosedEntries nd.entries ∧ ∃ ch, Step c nd ch then
        match b, fairStepChildren c nd with
        | false, nd₁ :: _ => fairTableauFrom c nd₁ rest
        | true, _ :: ndR :: _ => fairTableauFrom c ndR rest
        | _, _ => none
      else none := rfl

private lemma fairTableauFrom_append [Infinite N₁] [Infinite N₂] (c : HybridCalculus) :
    ∀ (p : List Bool) (nd : TableauNode P N₁ N₂) (b : Bool),
      (fairTableauFrom c nd p = none → fairTableauFrom c nd (p ++ [b]) = none) ∧
      (∀ nd', fairTableauFrom c nd p = some nd' →
        fairTableauFrom c nd (p ++ [b]) = fairTableauFrom c nd' [b])
  | [], nd, _ => ⟨fun h ↦ by simp at h, fun _ h ↦ by
      simp only [fairTableauFrom_nil, Option.some.injEq] at h; subst h; rfl⟩
  | hd :: rest, nd, b => by
    classical
    rw [List.cons_append, fairTableauFrom_cons, fairTableauFrom_cons]
    split_ifs with hcond
    · cases hd
      · cases fairStepChildren c nd with
        | nil => simp
        | cons nd₁ _ => exact fairTableauFrom_append c rest nd₁ b
      · cases fairStepChildren c nd with
        | nil => simp
        | cons _ tl =>
          cases tl with
          | nil => simp
          | cons ndR _ => exact fairTableauFrom_append c rest ndR b
    · exact ⟨fun _ ↦ rfl, fun _ h ↦ by simp at h⟩

/-- Fair derivation tableau rooted at `r` in calculus `c`. -/
noncomputable def fairTableau [Infinite N₁] [Infinite N₂]
    (c : HybridCalculus) (r : HplFormula P N₁ N₂) :
    List Bool → Option (TableauNode P N₁ N₂) :=
  fairTableauFrom c ⟨[⟨r, false⟩], [], []⟩

/-- Definitional expansion of `fairTableau`. -/
lemma fairTableau_def [Infinite N₁] [Infinite N₂]
    (c : HybridCalculus) (r : HplFormula P N₁ N₂) (p : List Bool) :
    fairTableau c r p = fairTableauFrom c ⟨[⟨r, false⟩], [], []⟩ p := rfl

/-- Root value of `fairTableau`. -/
@[simp, grind =]
theorem fairTableau_nil [Infinite N₁] [Infinite N₂]
    (c : HybridCalculus) (r : HplFormula P N₁ N₂) :
    fairTableau c r [] = some ⟨[⟨r, false⟩], [], []⟩ := rfl

/-- `fairTableau c r` is a valid derivation tableau for calculus `c` and root `r`. -/
theorem isDerivationTableau_fairTableau [Infinite N₁] [Infinite N₂]
    (c : HybridCalculus) (r : HplFormula P N₁ N₂) :
    IsDerivationTableau c r (fairTableau c r) := by
  classical
  refine (isDerivationTableau_def c r (fairTableau c r)).mpr ⟨rfl, ?_, ?_⟩
  · intro p b hp; exact (fairTableauFrom_append c p _ b).1 hp
  · intro p nd hp
    have hF := (fairTableauFrom_append c p _ false).2 nd hp
    have hT := (fairTableauFrom_append c p _ true).2 nd hp
    rw [← fairTableau_def] at hF hT
    rw [hF, hT]
    by_cases hcond : ¬ IsClosedEntries nd.entries ∧ ∃ ch, Step c nd ch
    · obtain ⟨hs, _⟩ := fairStepChildren_step hcond.2
      rcases hs.children_length_eq_one_or_two with hlen1 | hlen2
      · obtain ⟨nd₁, heq⟩ := List.length_eq_one_iff.mp hlen1
        refine Or.inr ⟨hcond.1, Or.inl ⟨nd₁, heq ▸ hs, ?_, ?_⟩⟩ <;>
          simp [fairTableauFrom_cons, hcond, heq]
      · obtain ⟨ndL, ndR, heq⟩ := List.length_eq_two.mp hlen2
        refine Or.inr ⟨hcond.1, Or.inr ⟨ndL, ndR, heq ▸ hs, ?_, ?_⟩⟩ <;>
          simp [fairTableauFrom_cons, hcond, heq]
    · left; constructor <;> simp [fairTableauFrom_cons, hcond]

/-- `fairTableau c r` is a maximal derivation tableau. -/
theorem isMaximalTableau_fairTableau [Infinite N₁] [Infinite N₂]
    (c : HybridCalculus) (r : HplFormula P N₁ N₂) :
    IsMaximalTableau c r (fairTableau c r) := by
  classical
  refine (isMaximalTableau_def c r (fairTableau c r)).mpr
    ⟨isDerivationTableau_fairTableau c r, fun p nd hp hF _ hopen hstep ↦ ?_⟩
  have hF' := (fairTableauFrom_append c p ⟨[⟨r, false⟩], [], []⟩ false).2 nd hp
  rw [← fairTableau_def] at hF'; rw [hF] at hF'
  obtain ⟨hs, _⟩ := fairStepChildren_step hstep
  have hne := hs.children_ne_nil
  cases heq : fairStepChildren c nd with
  | nil => exact hne heq
  | cons nd₁ tl =>
    have hcond : ¬ IsClosedEntries nd.entries ∧ ∃ ch, Step c nd ch := ⟨hopen, hstep⟩
    simp [fairTableauFrom_cons, hcond, heq] at hF'

end FairScheduler

section SaturationTheorems

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

private lemma isSaturated_of_fairFamily [Infinite N₁] [Infinite N₂]
    {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (ndAt : ℕ → TableauNode P N₁ N₂) (hexp : ∀ n, ExpandedDiaInv c (ndAt n))
    (hmemS : ∀ n, ∀ e ∈ (ndAt n).entries, e ∈ S) (hfrom : ∀ e ∈ S, ∃ n, e ∈ (ndAt n).entries)
    (hpre : ∀ {m n}, m ≤ n → (ndAt m).entries <+: (ndAt n).entries)
    (hfair : ∀ n (tag : Fin 23) pos₁ pos₂,
      pos₁ < (ndAt n).entries.length → pos₂ < (ndAt n).entries.length →
      ∃ m ≥ n, ∀ ch, ¬ FairRule c (ndAt m) tag pos₁ pos₂ ch) :
    IsSaturated c S := by
  have find1 : ∀ {e : TabEntry P N₁ N₂}, e ∈ S →
      ∀ (tag : Fin 23), ∃ m pos₁, (ndAt m).entries[pos₁]? = some e ∧
        ∀ ch, ¬ FairRule c (ndAt m) tag pos₁ 0 ch := by
    intro e he tag
    obtain ⟨n, hn⟩ := hfrom e he
    obtain ⟨pos₁, hget⟩ := List.mem_iff_getElem?.mp hn
    have hlt := (List.getElem?_eq_some_iff.mp hget).1
    have hne : (ndAt n).entries.length ≠ 0 := by omega
    obtain ⟨m, hnm, hdis⟩ := hfair n tag pos₁ 0 hlt (Nat.pos_of_ne_zero hne)
    exact ⟨m, pos₁, getElem?_of_isPrefix (hpre hnm) hget, hdis⟩
  have find2 : ∀ {e₁ e₂ : TabEntry P N₁ N₂}, e₁ ∈ S → e₂ ∈ S →
      ∀ (tag : Fin 23), ∃ m pos₁ pos₂,
        (ndAt m).entries[pos₁]? = some e₁ ∧ (ndAt m).entries[pos₂]? = some e₂ ∧
        ∀ ch, ¬ FairRule c (ndAt m) tag pos₁ pos₂ ch := by
    intro e₁ e₂ he₁ he₂ tag
    obtain ⟨n₁, hn₁⟩ := hfrom e₁ he₁; obtain ⟨n₂, hn₂⟩ := hfrom e₂ he₂
    let n := max n₁ n₂
    have hn₁' := (hpre (le_max_left n₁ n₂)).subset hn₁
    have hn₂' := (hpre (le_max_right n₁ n₂)).subset hn₂
    obtain ⟨pos₁, hget₁⟩ := List.mem_iff_getElem?.mp hn₁'
    obtain ⟨pos₂, hget₂⟩ := List.mem_iff_getElem?.mp hn₂'
    obtain ⟨m, hnm, hdis⟩ := hfair n tag pos₁ pos₂
      (List.getElem?_eq_some_iff.mp hget₁).1 (List.getElem?_eq_some_iff.mp hget₂).1
    exact ⟨m, pos₁, pos₂, getElem?_of_isPrefix (hpre hnm) hget₁,
      getElem?_of_isPrefix (hpre hnm) hget₂, hdis⟩
  have hSingle : ∀ {k : Fin 9} {e₁ eOut : TabEntry P N₁ N₂},
      SingleRule k e₁ eOut → e₁ ∈ S → eOut ∈ S := by
    intro k e₁ eOut hr he₁
    obtain ⟨m, pos₁, hg, hdis⟩ := find1 he₁ ⟨k.1, by omega⟩
    by_contra hnot
    exact hdis _ (.single c (ndAt m) k pos₁ e₁ eOut hg hr (fun h ↦ hnot (hmemS m _ h)))
  have hPair : ∀ {k : Fin 9} {e₁ e₂ eOut : TabEntry P N₁ N₂},
      PairRule c k e₁ e₂ eOut → e₁ ∈ S → e₂ ∈ S → eOut ∈ S := by
    intro k e₁ e₂ eOut hr he₁ he₂
    obtain ⟨m, pos₁, pos₂, hg₁, hg₂, hdis⟩ := find2 he₁ he₂ ⟨k.1 + 14, by omega⟩
    by_contra hnot
    exact hdis _ (.pair c (ndAt m) k pos₁ pos₂ e₁ e₂ eOut hg₁ hg₂ hr (fun h ↦ hnot (hmemS m _ h)))
  rw [isSaturated_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact fun i a φ ⟨acc, he⟩ ↦ hSingle (.negNeg i a φ acc) he
  · rintro i a φ ψ ⟨acc, he⟩
    obtain ⟨m, pos₁, hg, hdis⟩ := find1 he 9
    constructor <;> by_contra hnot
    · exact hdis _ (.and c (ndAt m) pos₁ i a φ ψ acc hg (Or.inl (fun h ↦ hnot (hmemS m _ h))))
    · exact hdis _ (.and c (ndAt m) pos₁ i a φ ψ acc hg (Or.inr (fun h ↦ hnot (hmemS m _ h))))
  · rintro i a φ ψ ⟨acc, he⟩
    obtain ⟨m, pos₁, hg, hdis⟩ := find1 he 10
    by_contra hnot; push Not at hnot
    exact hdis _ (.negAnd c (ndAt m) pos₁ i a φ ψ acc hg
      (fun h ↦ hnot.1 (hmemS m _ h)) (fun h ↦ hnot.2 (hmemS m _ h)))
  · rintro i a φ he
    obtain ⟨m, pos₁, hg, hdis⟩ := find1 he 11
    have hex : .at1 i (.at2 a (.dia1 φ)) ∈ (ndAt m).expandedDia1 := by
      by_contra hnot; exact hdis _ (.dia1 c (ndAt m) pos₁ i a φ hg hnot)
    rcases ((expandedDiaInv_def c (ndAt m)).mp (hexp m)).1 _ hex with ⟨i', a', φ', heq, j, h1, h2⟩
    cases heq; exact ⟨j, hmemS m _ h1, hmemS m _ h2⟩
  · rintro hc i a φ he
    obtain ⟨m, pos₁, hg, hdis⟩ := find1 he 12
    have hex : .at1 i (.at2 a (.dia2 φ)) ∈ (ndAt m).expandedDia2 := by
      by_contra hnot; exact hdis _ (.dia2 c (ndAt m) pos₁ i a φ hc hg hnot)
    rcases ((expandedDiaInv_def c (ndAt m)).mp (hexp m)).2 _ hex with
      ⟨i', a', φ', heq, ⟨_, b, h1, h2⟩ | ⟨hne, _⟩⟩
    · cases heq; exact ⟨b, hmemS m _ h1, hmemS m _ h2⟩
    · exact False.elim (hne hc)
  · rintro hc i a φ he
    obtain ⟨m, pos₁, hg, hdis⟩ := find1 he 13
    have hex : .at1 i (.at2 a (.dia2 φ)) ∈ (ndAt m).expandedDia2 := by
      by_contra hnot; exact hdis _ (.dia2d c (ndAt m) pos₁ i a φ hc hg hnot)
    rcases ((expandedDiaInv_def c (ndAt m)).mp (hexp m)).2 _ hex with
      ⟨i', a', φ', heq, ⟨heq', _⟩ | ⟨_, b, h1, h2⟩⟩
    · exact False.elim (hc heq')
    · cases heq; exact ⟨b, hmemS m _ h1, hmemS m _ h2⟩
  · exact fun i j a φ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ hPair (.negDia1 c i j a φ _ _) h₁ h₂
  · exact fun hc i a b φ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ hPair (.negDia2 c hc i a b φ _ _) h₁ h₂
  · exact fun hc i a b φ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ hPair (.negDia2d c hc i a b φ _ _) h₁ h₂
  · exact fun i j a φ ⟨_, he⟩ ↦ hSingle (.at1 i j a φ _) he
  · exact fun i a b φ ⟨_, he⟩ ↦ hSingle (.at2 i a b φ _) he
  · exact fun i j a φ ⟨_, he⟩ ↦ hSingle (.negAt1 i j a φ _) he
  · exact fun i a b φ ⟨_, he⟩ ↦ hSingle (.negAt2 i a b φ _) he
  · exact fun i a s hs ⟨_, he⟩ ↦ hSingle (.red1 i a s _ hs) he
  · exact fun i a t ht ⟨_, he⟩ ↦ hSingle (.red2 i a t _ ht) he
  · exact fun i j ⟨_, he⟩ ↦ hSingle (.neg1 i j _) he
  · exact fun a b ⟨_, he⟩ ↦ hSingle (.neg2 a b _) he
  · exact fun i j a φ acc₁ acc₂ h₁ h₂ hacc ↦ hPair (.id1 c i j a φ acc₁ acc₂ hacc) h₁ h₂
  · exact fun i a b φ acc₁ acc₂ h₁ h₂ hacc ↦ hPair (.id2 c i a b φ acc₁ acc₂ hacc) h₁ h₂
  · exact fun i j s hs ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ hPair (.id1' c i j s _ _ hs) h₁ h₂
  · exact fun a b t ht ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ hPair (.id2' c a b t _ _ ht) h₁ h₂
  · exact fun hc i j a b h₁ h₂ ↦ hPair (.dec c hc i j a b) h₁ h₂
  · exact fun hc i j k h₁ ⟨_, h₂⟩ ↦ hPair (.bridge1 c hc i j k _) h₁ h₂

/-- Any active node of a derivation tableau admitting no further `Step` has a saturated entry
set (`isSaturated_of_not_step`). -/
theorem isSaturated_of_not_step [Infinite N₁] [Infinite N₂]
    {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    {p : List Bool} {nd : TableauNode P N₁ N₂} (hp : T p = some nd)
    (hmax : ¬ ∃ children, Step c nd children) :
    IsSaturated c { e | e ∈ nd.entries } := by
  refine isSaturated_of_fairFamily (fun _ ↦ nd)
    (fun _ ↦ expandedDiaInv_of_derivation hT p nd hp) (fun _ _ he ↦ he)
    (fun _ he ↦ ⟨0, he⟩) (fun _ ↦ List.prefix_refl _) ?_
  exact fun n _ _ _ _ _ ↦ ⟨n, le_rfl, fun ch hEn ↦ hmax ⟨ch, step_of_fairRule hEn⟩⟩

/-- Along a finite open maximal branch of a maximal derivation tableau, the branch entry set is
saturated. -/
theorem isSaturated_branchSet_of_isMaximalTableau_finite [Infinite N₁] [Infinite N₂]
    {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hmaxT : IsMaximalTableau c r T)
    {p : List Bool} (hb : IsMaximalBranch T (.finite p))
    (hopen : ¬ IsClosedBranch T (.finite p)) :
    IsSaturated c (BranchSet T (.finite p)) := by
  rcases (isMaximalTableau_def c r T).mp hmaxT with ⟨hT, hleaf⟩
  rcases (isMaximalBranch_finite T p).mp hb with ⟨hsome, hF, hT'⟩
  obtain ⟨nd, hp⟩ := Option.isSome_iff_exists.mp hsome
  rw [branchSet_finite_eq hT hp]
  exact isSaturated_of_not_step hT hp (hleaf p nd hp hF hT'
    (fun hcl ↦ hopen ((isClosedBranch_finite_iff hT hp).mpr hcl)))

/-- Every open maximal branch (finite or infinite) of `fairTableau c r` has a saturated branch
entry set. -/
theorem isSaturated_branchSet_fairTableau [Infinite N₁] [Infinite N₂]
    (c : HybridCalculus) (r : HplFormula P N₁ N₂) {b : BranchPath}
    (hb : IsMaximalBranch (fairTableau c r) b) (hopen : ¬ IsClosedBranch (fairTableau c r) b) :
    IsSaturated c (BranchSet (fairTableau c r) b) := by
  cases b with
  | finite p =>
    exact isSaturated_branchSet_of_isMaximalTableau_finite
      (isMaximalTableau_fairTableau c r) hb hopen
  | infinite f =>
    have hT := isDerivationTableau_fairTableau c r
    have hsome : ∀ n, ∃ nd, fairTableau c r (prefixList f n) = some nd := fun n ↦
      Option.isSome_iff_exists.mp (hb n)
    let ndAt : ℕ → TableauNode P N₁ N₂ := fun n ↦ Classical.choose (hsome n)
    have hndAt : ∀ n, fairTableau c r (prefixList f n) = some (ndAt n) := fun n ↦
      Classical.choose_spec (hsome n)
    have hpre : ∀ {m n}, m ≤ n → (ndAt m).entries <+: (ndAt n).entries := fun {m n} hmn ↦
      entries_isPrefix_prefix hT (prefixList_isPrefix_of_le f hmn) (hndAt m) (hndAt n)
    have hex1 : ∀ {m n}, m ≤ n → ∀ f' ∈ (ndAt m).expandedDia1, f' ∈ (ndAt n).expandedDia1 :=
      fun {m n} hmn ↦ expandedDia1_mono_prefix hT (prefixList_isPrefix_of_le f hmn)
        (hndAt m) (hndAt n)
    have hex2 : ∀ {m n}, m ≤ n → ∀ f' ∈ (ndAt m).expandedDia2, f' ∈ (ndAt n).expandedDia2 :=
      fun {m n} hmn ↦ expandedDia2_mono_prefix hT (prefixList_isPrefix_of_le f hmn)
        (hndAt m) (hndAt n)
    have hstepAt : ∀ n, ∃ (k : ℕ) (cand : Fin 23 × ℕ × ℕ),
        fairCandKey cand.1 cand.2.1 cand.2.2 = k ∧
        FairRule c (ndAt n) cand.1 cand.2.1 cand.2.2 (fairStepChildren c (ndAt n)) ∧
        (∀ tag pos₁ pos₂ ch', FairRule c (ndAt n) tag pos₁ pos₂ ch' →
          k ≤ fairCandKey tag pos₁ pos₂) ∧
        ndAt (n + 1) ∈ fairStepChildren c (ndAt n) := by
      intro n
      have hsucc : fairTableauFrom c (ndAt n) [f n] = some (ndAt (n + 1)) := by
        have h := (fairTableauFrom_append c (prefixList f n) ⟨[⟨r, false⟩], [], []⟩ (f n)).2
          (ndAt n) (hndAt n)
        rw [← fairTableau_def, ← prefixList_succ, hndAt (n + 1)] at h; exact h.symm
      have hcond : ¬ IsClosedEntries (ndAt n).entries ∧ ∃ ch, Step c (ndAt n) ch := by
        classical
        by_contra hnot
        simp [fairTableauFrom_cons, hnot] at hsucc
      obtain ⟨hs, k, cand, hk, hEn, hmin⟩ := fairStepChildren_step hcond.2
      refine ⟨k, cand, hk, hEn, hmin, ?_⟩
      cases heq : fairStepChildren c (ndAt n) with
      | nil => exact False.elim (hs.children_ne_nil heq)
      | cons nd₁ tl =>
        rw [fairTableauFrom_cons, heq] at hsucc
        split_ifs at hsucc
        cases hfn : f n <;> rw [hfn] at hsucc
        · dsimp only at hsucc
          rw [fairTableauFrom_nil, Option.some.injEq] at hsucc
          rw [hsucc]; exact List.mem_cons_self
        · cases tl with
          | nil => dsimp only at hsucc; cases hsucc
          | cons ndR _ =>
            dsimp only at hsucc
            rw [fairTableauFrom_nil, Option.some.injEq] at hsucc
            rw [hsucc]; exact List.mem_cons_of_mem _ List.mem_cons_self
    refine isSaturated_of_fairFamily ndAt
      (fun n ↦ expandedDiaInv_of_derivation hT _ (ndAt n) (hndAt n))
      (fun n e he ↦ (mem_branchSet_infinite _ f e).mpr ⟨n, ndAt n, hndAt n, he⟩)
      (fun e he ↦ by
        rcases (mem_branchSet_infinite _ f e).mp he with ⟨n, nd, hn, he⟩
        rw [hndAt n] at hn; cases hn; exact ⟨n, he⟩)
      hpre ?_
    intro n tag pos₁ pos₂ _ _
    by_contra hall; push Not at hall
    let K := fairCandKey tag pos₁ pos₂
    let key : ℕ → ℕ := fun m ↦ Classical.choose (hstepAt (n + m))
    have hkey_le : ∀ m, key m < K + 1 := fun m ↦ by
      obtain ⟨cand, _, _, hmin, _⟩ := Classical.choose_spec (hstepAt (n + m))
      obtain ⟨ch', hch'⟩ := hall (n + m) (Nat.le_add_right n m)
      exact Nat.lt_succ_of_le (hmin tag pos₁ pos₂ ch' hch')
    have hlt_ne : ∀ {m₁ m₂ : ℕ}, m₁ < m₂ → key m₁ = key m₂ → False := by
      intro m₁ m₂ hlt hEq
      obtain ⟨c₁, hc₁, hEn₁, _, hmem₁⟩ := Classical.choose_spec (hstepAt (n + m₁))
      obtain ⟨c₂, hc₂, hEn₂, _, _⟩ := Classical.choose_spec (hstepAt (n + m₂))
      obtain ⟨htag, hp₁, hp₂⟩ := fairCandKey_inj (hc₁.trans (hEq.trans hc₂.symm))
      have hcc : c₁ = c₂ := Prod.ext htag (Prod.ext hp₁ hp₂)
      have hle : n + m₁ + 1 ≤ n + m₂ := by omega
      rw [← hcc] at hEn₂
      exact fairRule_disabled_of_descendant hEn₁ hmem₁ (hpre hle) (hex1 hle) (hex2 hle) hEn₂
    have hkey_inj : (Finset.range (K + 2) : Set ℕ).InjOn key := by
      intro m₁ _ m₂ _ hEq
      rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
      · exact False.elim (hlt_ne hlt hEq)
      · rfl
      · exact False.elim (hlt_ne hgt hEq.symm)
    have hcard := Finset.card_le_card_of_injOn key
      (fun m _ ↦ Finset.mem_range.mpr (hkey_le m)) hkey_inj
    simp only [Finset.card_range] at hcard; omega

/-- Existence of a maximal derivation tableau for calculus `c` and root `r` whose open maximal
branches are saturated, assuming infinite nominal types `N₁` and `N₂`. -/
theorem exists_saturated_tableau [Infinite N₁] [Infinite N₂]
    (c : HybridCalculus) (r : HplFormula P N₁ N₂) :
    ∃ T : List Bool → Option (TableauNode P N₁ N₂),
      IsDerivationTableau c r T ∧ IsMaximalTableau c r T ∧
      ∀ b : BranchPath, IsMaximalBranch T b → ¬ IsClosedBranch T b →
        IsSaturated c (BranchSet T b) :=
  ⟨fairTableau c r, isDerivationTableau_fairTableau c r, isMaximalTableau_fairTableau c r,
    fun _ hb hopen ↦ isSaturated_branchSet_fairTableau c r hb hopen⟩

/-- Non-provability branch corollary: if `¬ Provable c φ`, then choosing fresh root nominals
`i ∉ φ.noms1` and `a ∉ φ.noms2` yields a derivation tableau rooted at `@_i @_a ¬φ` possessing
an open, saturated maximal branch. -/
theorem exists_open_saturated_branch_of_not_provable [Infinite N₁] [Infinite N₂]
    {c : HybridCalculus} {φ : HplFormula P N₁ N₂} (hnot : ¬ Provable c φ) :
    ∃ (i : N₁) (a : N₂) (T : List Bool → Option (TableauNode P N₁ N₂)) (b : BranchPath),
      i ∉ φ.noms1 ∧ a ∉ φ.noms2 ∧
      IsDerivationTableau c (.at1 i (.at2 a (.neg φ))) T ∧
      IsMaximalBranch T b ∧ ¬ IsClosedBranch T b ∧ IsSaturated c (BranchSet T b) := by
  obtain ⟨i, hi⟩ := exists_fresh_nom1_formula φ
  obtain ⟨a, ha⟩ := exists_fresh_nom2_formula φ
  obtain ⟨T, hT, _, hsat⟩ := exists_saturated_tableau c (.at1 i (.at2 a (.neg φ)))
  have hnot_cl : ¬ IsClosedTableau T := fun hcl ↦
    hnot ((provable_def c φ).mpr ⟨i, a, hi, ha, T, hT, hcl⟩)
  rw [isClosedTableau_def] at hnot_cl; push Not at hnot_cl
  obtain ⟨b, hb, hopen⟩ := hnot_cl
  exact ⟨i, a, T, b, hi, ha, hT, hb, hopen, hsat b hb hopen⟩

end SaturationTheorems

end HplFormula

end Papers.arxiv_2210_09630
