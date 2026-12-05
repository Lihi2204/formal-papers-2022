module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Hammer, Zbyněk Křivka, "Practical
   Aspects of Membership Problem of Watson-Crick Context-free Grammars", arXiv:2209.03655,
   https://arxiv.org/abs/2209.03655, DOI: https://doi.org/10.4204/EPTCS.367.7. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03655.Grammars1to5
import Mathlib.Tactic.Linarith

/-!
# Appendix B Test Grammars 11–15

Formalization of Grammars 11–15 from Appendix B (`main.tex:598-649`) of Hammer and Křivka
(`arXiv:2209.03655`), including exact DS-string characterizations for Grammars 13 and 14 that
are reused by Grammars 19 and 20 (which share the exact same rule sets with modified
complementarity relations `ρ`).

## Main definitions

* `grammar11` through `grammar15`: exact Lean encodings of Appendix B Grammars 11–15.

## Main results

* `grammar11_language`: `L(G₁₁) = {a,b}* \ { w w | w ∈ {a,b}* }` (`main.tex:603`).
* `grammar12_language`: `L(G₁₂) = { rⁿ dⁿ uⁿ rⁿ | n ≥ 1 }` (`main.tex:613`).
* `grammar13_derives_iff`, `grammar13_language`: `L(G₁₃) = { aⁿ cⁿ bⁿ | n ≥ 1 }` (`main.tex:623`).
* `grammar14_derives_iff`, `grammar14_language`: `L(G₁₄) = { aⁿ bᵐ cⁿ dᵐ | n, m ≥ 1 }`
  (`main.tex:636`).
* `grammar15_language`: `L(G₁₅) = { w c w | w ∈ {a,b}* }` (`main.tex:646`).
-/

public section

namespace Papers.arxiv_2209_03655

private def isAB (w : List Char) : Prop :=
  ∀ x ∈ w, x = 'a' ∨ x = 'b'

private theorem isAB_append {u v : List Char} (hu : isAB u) (hv : isAB v) : isAB (u ++ v) := by
  intro x hx
  rcases List.mem_append.mp hx with h1 | h2
  · exact hu x h1
  · exact hv x h2

private theorem isAB_take {w : List Char} (hw : isAB w) (k : ℕ) : isAB (w.take k) :=
  fun x hx => hw x (List.mem_of_mem_take hx)

private theorem isAB_drop {w : List Char} (hw : isAB w) (k : ℕ) : isAB (w.drop k) :=
  fun x hx => hw x (List.mem_of_mem_drop hx)

/-! ### 1. Grammar 11: `{a, b}* \ {w w | w ∈ {a, b}*}` (`main.tex:598-604`) -/

/-- Appendix B Grammar 11 (`main.tex:598-604`, complement of the copy language):
`0=S, 1=A, 2=B`, `ρ = id`. -/
abbrev grammar11 : WKCFG Char where
  cfg :=
    { NT := Fin 3
      initial := 0
      rules :=
        { ⟨0, [.nonterminal 1]⟩,
          ⟨0, [.nonterminal 2]⟩,
          ⟨0, [.nonterminal 1, .nonterminal 2]⟩,
          ⟨0, [.nonterminal 2, .nonterminal 1]⟩,
          ⟨1, [.terminal (['a'], ['a'])]⟩,
          ⟨1, [.terminal (['a'], ['a']), .nonterminal 1, .terminal (['a'], ['a'])]⟩,
          ⟨1, [.terminal (['a'], ['a']), .nonterminal 1, .terminal (['b'], ['b'])]⟩,
          ⟨1, [.terminal (['b'], ['b']), .nonterminal 1, .terminal (['b'], ['b'])]⟩,
          ⟨1, [.terminal (['b'], ['b']), .nonterminal 1, .terminal (['a'], ['a'])]⟩,
          ⟨2, [.terminal (['b'], ['b'])]⟩,
          ⟨2, [.terminal (['a'], ['a']), .nonterminal 2, .terminal (['a'], ['a'])]⟩,
          ⟨2, [.terminal (['a'], ['a']), .nonterminal 2, .terminal (['b'], ['b'])]⟩,
          ⟨2, [.terminal (['b'], ['b']), .nonterminal 2, .terminal (['b'], ['b'])]⟩,
          ⟨2, [.terminal (['b'], ['b']), .nonterminal 2, .terminal (['a'], ['a'])]⟩ } }
  rho := Eq
  rho_symm := fun _ _ h => h.symm

private def hasCenter (c : Char) (w : List Char) : Prop :=
  isAB w ∧ ∃ u v : List Char, u.length = v.length ∧ w = u ++ [c] ++ v

private theorem not_copy_of_center {c : Char} {w : List Char} (h : hasCenter c w) :
    ∀ s : List Char, w ≠ s ++ s := by
  obtain ⟨-, u, v, hlen, rfl⟩ := h
  intro s heq
  have := congrArg List.length heq
  simp only [List.length_append, List.length_singleton] at this
  omega

private theorem not_copy_of_centers {c₁ c₂ : Char} (hne : c₁ ≠ c₂) {w₁ w₂ : List Char}
    (h₁ : hasCenter c₁ w₁) (h₂ : hasCenter c₂ w₂) :
    ∀ s : List Char, w₁ ++ w₂ ≠ s ++ s := by
  obtain ⟨-, u₁, v₁, hlen₁, rfl⟩ := h₁
  obtain ⟨-, u₂, v₂, hlen₂, rfl⟩ := h₂
  intro s heq
  have hlenS : s.length = u₁.length + u₂.length + 1 := by
    have := congrArg List.length heq
    simp only [List.length_append, List.length_singleton] at this
    omega
  have hi1 : (u₁ ++ [c₁] ++ v₁ ++ (u₂ ++ [c₂] ++ v₂))[u₁.length]? = some c₁ := by
    rw [List.append_assoc, List.append_assoc]
    rw [List.getElem?_append_right (by omega)]
    simp
  have hi2 : (u₁ ++ [c₁] ++ v₁ ++ (u₂ ++ [c₂] ++ v₂))[u₁.length + s.length]? = some c₂ := by
    have hidx : u₁.length + s.length = (u₁ ++ [c₁] ++ v₁ ++ u₂).length := by
      simp only [List.length_append, List.length_singleton]
      omega
    have hre : u₁ ++ [c₁] ++ v₁ ++ (u₂ ++ [c₂] ++ v₂) =
        (u₁ ++ [c₁] ++ v₁ ++ u₂) ++ ([c₂] ++ v₂) := by
      simp [List.append_assoc]
    rw [hre, hidx, List.getElem?_append_right (by omega)]
    simp
  have hs1 : (s ++ s)[u₁.length]? = s[u₁.length]? :=
    List.getElem?_append_left (by omega)
  have hs2 : (s ++ s)[u₁.length + s.length]? = s[u₁.length]? := by
    rw [List.getElem?_append_right (by omega)]
    congr 1
    omega
  rw [heq, hs1] at hi1
  rw [heq, hs2] at hi2
  have : some c₁ = some c₂ := hi1.symm.trans hi2
  exact hne (Option.some.inj this)

private def g11Inv : Fin 3 → DSString Char → Prop
  | ⟨1, _⟩, p => p.1 = p.2 ∧ hasCenter 'a' p.1
  | ⟨2, _⟩, p => p.1 = p.2 ∧ hasCenter 'b' p.1
  | ⟨0, _⟩, p => p.1 = p.2 ∧ isAB p.1 ∧ ∀ s : List Char, p.1 ≠ s ++ s

private theorem hasCenter_wrap {c a b : Char} (ha : a = 'a' ∨ a = 'b') (hb : b = 'a' ∨ b = 'b')
    {w : List Char} (hw : hasCenter c w) : hasCenter c ([a] ++ w ++ [b]) := by
  obtain ⟨hab, u, v, hlen, rfl⟩ := hw
  refine ⟨?_, a :: u, v ++ [b], by simp [hlen], by simp [List.append_assoc]⟩
  intro x hx
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with (rfl | hmid) | rfl
  · exact ha
  · exact hab x (by rw [List.mem_append, List.mem_append, List.mem_singleton]; exact hmid)
  · exact hb

/-- Exact language of Grammar 11 (`main.tex:603`):
`{a, b}* \ { w w | w ∈ {a, b}* }` (complement of the copy language). -/
theorem grammar11_language (w : List Char) :
    w ∈ grammar11.language ↔
      (∀ x ∈ w, x = 'a' ∨ x = 'b') ∧ ∀ s : List Char, w ≠ s ++ s := by
  rw [WKCFG.mem_language_of_rho_eq (G := grammar11) rfl]
  constructor
  · intro hder
    have hP := derivesDS_induction (G := grammar11) g11Inv
      (fun r hr p hw => by
        simp only [WKCFG.rules_mk, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl
        · obtain ⟨p₁, _, ⟨e₁, h₁⟩, rfl, rfl⟩ := hw
          exact ⟨by simp [e₁], by simpa [concatDS_mk] using h₁.1,
            by simpa [concatDS_mk] using not_copy_of_center h₁⟩
        · obtain ⟨p₁, _, ⟨e₁, h₁⟩, rfl, rfl⟩ := hw
          exact ⟨by simp [e₁], by simpa [concatDS_mk] using h₁.1,
            by simpa [concatDS_mk] using not_copy_of_center h₁⟩
        · obtain ⟨p₁, _, ⟨e₁, h₁⟩, ⟨p₂, _, ⟨e₂, h₂⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [e₁, e₂], by simpa [concatDS_mk] using isAB_append h₁.1 h₂.1,
            by simpa [concatDS_mk] using not_copy_of_centers (by decide) h₁ h₂⟩
        · obtain ⟨p₁, _, ⟨e₁, h₁⟩, ⟨p₂, _, ⟨e₂, h₂⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [e₁, e₂], by simpa [concatDS_mk] using isAB_append h₁.1 h₂.1,
            by simpa [concatDS_mk] using not_copy_of_centers (by decide) h₁ h₂⟩
        · obtain ⟨_, rfl, rfl⟩ := hw
          exact ⟨rfl, fun x hx => Or.inl (List.mem_singleton.mp (by simpa [concatDS_mk] using hx)),
            [], [], rfl, rfl⟩
        · obtain ⟨_, ⟨p₁, _, ⟨e₁, h₁⟩, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [e₁],
            by simpa [concatDS_mk, List.append_assoc] using hasCenter_wrap (.inl rfl) (.inl rfl) h₁⟩
        · obtain ⟨_, ⟨p₁, _, ⟨e₁, h₁⟩, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [e₁],
            by simpa [concatDS_mk, List.append_assoc] using hasCenter_wrap (.inl rfl) (.inr rfl) h₁⟩
        · obtain ⟨_, ⟨p₁, _, ⟨e₁, h₁⟩, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [e₁],
            by simpa [concatDS_mk, List.append_assoc] using hasCenter_wrap (.inr rfl) (.inr rfl) h₁⟩
        · obtain ⟨_, ⟨p₁, _, ⟨e₁, h₁⟩, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [e₁],
            by simpa [concatDS_mk, List.append_assoc] using hasCenter_wrap (.inr rfl) (.inl rfl) h₁⟩
        · obtain ⟨_, rfl, rfl⟩ := hw
          exact ⟨rfl, fun x hx => Or.inr (List.mem_singleton.mp (by simpa [concatDS_mk] using hx)),
            [], [], rfl, rfl⟩
        · obtain ⟨_, ⟨p₁, _, ⟨e₁, h₁⟩, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [e₁],
            by simpa [concatDS_mk, List.append_assoc] using hasCenter_wrap (.inl rfl) (.inl rfl) h₁⟩
        · obtain ⟨_, ⟨p₁, _, ⟨e₁, h₁⟩, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [e₁],
            by simpa [concatDS_mk, List.append_assoc] using hasCenter_wrap (.inl rfl) (.inr rfl) h₁⟩
        · obtain ⟨_, ⟨p₁, _, ⟨e₁, h₁⟩, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [e₁],
            by simpa [concatDS_mk, List.append_assoc] using hasCenter_wrap (.inr rfl) (.inr rfl) h₁⟩
        · obtain ⟨_, ⟨p₁, _, ⟨e₁, h₁⟩, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
          exact ⟨by simp [e₁],
            by simpa [concatDS_mk, List.append_assoc] using
              hasCenter_wrap (.inr rfl) (.inl rfl) h₁⟩)
      hder
    exact hP.2
  · rintro ⟨hab, hnc⟩
    have hCenter : ∀ (nt : Fin 3) (c : Char),
        (nt = 1 ∧ c = 'a' ∨ nt = 2 ∧ c = 'b') →
        ∀ u v : List Char, isAB u → isAB v → u.length = v.length →
          grammar11.DerivesDS [.nonterminal nt] (u ++ [c] ++ v, u ++ [c] ++ v) := by
      intro nt c hnt u
      induction u with
      | nil =>
        intro v _ _ hlen
        have hv : v = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
        subst hv
        rcases hnt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact WKCFG.derivesDS_of_rule (G := grammar11) (r := ⟨1, [.terminal (['a'], ['a'])]⟩)
            (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
        · exact WKCFG.derivesDS_of_rule (G := grammar11) (r := ⟨2, [.terminal (['b'], ['b'])]⟩)
            (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
      | cons x u ih =>
        intro v hu hv hlen
        cases v using List.reverseRecOn with
        | nil => simp at hlen
        | append_singleton v' y =>
          have hx := hu x List.mem_cons_self
          have hy := hv y (List.mem_append_right _ List.mem_cons_self)
          have hmid := ih v' (fun z hz => hu z (List.mem_cons_of_mem x hz))
            (fun z hz => hv z (List.mem_append_left _ hz))
            (by simp only [List.length_cons, List.length_append, List.length_nil] at hlen; omega)
          have hstep : ∀ (r : ContextFreeRule (DSString Char) (Fin 3)),
              r = ⟨nt, [.terminal ([x], [x]), .nonterminal nt, .terminal ([y], [y])]⟩ →
              r ∈ grammar11.rules →
              grammar11.DerivesDS [.nonterminal nt]
                ((x :: u) ++ [c] ++ (v' ++ [y]), (x :: u) ++ [c] ++ (v' ++ [y])) := by
            intro r hr_eq hr_mem
            subst hr_eq
            simpa [concatDS_mk, List.append_assoc] using WKCFG.derivesDS_of_rule (G := grammar11)
              hr_mem
              (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
                WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hmid,
                  WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩,
                  rfl⟩, rfl⟩)
          rcases hnt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            exact hstep _ rfl (by simp [WKCFG.rules_mk])
    -- Split by parity of `w.length`.
    by_cases hodd : w.length % 2 = 1
    · set k := w.length / 2
      have hlt : k < w.length := by omega
      have hw_split : w = w.take k ++ [w[k]] ++ w.drop (k + 1) := by
        calc
          w = w.take k ++ w.drop k := (List.take_append_drop k w).symm
          _ = w.take k ++ (w[k] :: w.drop (k + 1)) := by rw [List.drop_eq_getElem_cons hlt]
          _ = w.take k ++ [w[k]] ++ w.drop (k + 1) := by simp
      have hlen : (w.take k).length = (w.drop (k + 1)).length := by
        simp only [List.length_take, List.length_drop]; omega
      have hmid_mem : w[k] ∈ w := List.getElem_mem hlt
      rcases hab w[k] hmid_mem with hka | hkb
      · have hA : grammar11.DerivesDS [.nonterminal 1] (w, w) := by
          rw [hw_split, hka]
          exact hCenter 1 'a' (.inl ⟨rfl, rfl⟩) _ _ (isAB_take hab k) (isAB_drop hab (k + 1)) hlen
        simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar11)
          (r := ⟨0, [.nonterminal 1]⟩) (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_nonterminal_iff.mpr
            ⟨_, _, hA, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩)
      · have hB : grammar11.DerivesDS [.nonterminal 2] (w, w) := by
          rw [hw_split, hkb]
          exact hCenter 2 'b' (.inr ⟨rfl, rfl⟩) _ _ (isAB_take hab k) (isAB_drop hab (k + 1)) hlen
        simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar11)
          (r := ⟨0, [.nonterminal 2]⟩) (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_nonterminal_iff.mpr
            ⟨_, _, hB, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩)
    · set n := w.length / 2
      have hlen_w : w.length = 2 * n := by omega
      have hne_halves : w.take n ≠ w.drop n := by
        intro heq
        apply hnc (w.take n)
        calc
          w = w.take n ++ w.drop n := (List.take_append_drop n w).symm
          _ = w.take n ++ w.take n := by rw [heq]
      have hex_diff : ∃ i : ℕ, ∃ hi : i < n, w[i]'(by omega) ≠ w[n + i]'(by omega) := by
        by_contra hall
        push Not at hall
        apply hne_halves
        apply List.ext_getElem
        · simp only [List.length_take, List.length_drop]; omega
        · intro i h1 h2
          have hi : i < n := by simp only [List.length_take] at h1; omega
          simp only [List.getElem_take, List.getElem_drop]
          exact hall i hi
      obtain ⟨i, hi, hdiff⟩ := hex_diff
      set w₁ := w.take (2 * i + 1)
      set w₂ := w.drop (2 * i + 1)
      have hw12 : w = w₁ ++ w₂ := (List.take_append_drop (2 * i + 1) w).symm
      have hw₁_split : w₁ = w₁.take i ++ [w[i]'(by omega)] ++ w₁.drop (i + 1) := by
        have hlt1 : i < w₁.length := by simp only [w₁, List.length_take]; omega
        have h3 : w₁[i] = w[i]'(by omega) := List.getElem_take
        calc
          w₁ = w₁.take i ++ w₁.drop i := (List.take_append_drop i w₁).symm
          _ = w₁.take i ++ (w₁[i] :: w₁.drop (i + 1)) := by rw [List.drop_eq_getElem_cons hlt1]
          _ = w₁.take i ++ [w[i]'(by omega)] ++ w₁.drop (i + 1) := by
            rw [h3]; simp [List.append_assoc]
      have hlen₁ : (w₁.take i).length = (w₁.drop (i + 1)).length := by
        simp only [w₁, List.length_take, List.length_drop]; omega
      set m := n - 1 - i
      have hw₂_split : w₂ = w₂.take m ++ [w[n + i]'(by omega)] ++ w₂.drop (m + 1) := by
        have hlt2 : m < w₂.length := by simp only [w₂, List.length_drop]; omega
        have h3 : w₂[m] = w[n + i]'(by omega) := by
          simp only [w₂, List.getElem_drop]
          congr 1
          omega
        calc
          w₂ = w₂.take m ++ w₂.drop m := (List.take_append_drop m w₂).symm
          _ = w₂.take m ++ (w₂[m] :: w₂.drop (m + 1)) := by rw [List.drop_eq_getElem_cons hlt2]
          _ = w₂.take m ++ [w[n + i]'(by omega)] ++ w₂.drop (m + 1) := by
            rw [h3]; simp [List.append_assoc]
      have hlen₂ : (w₂.take m).length = (w₂.drop (m + 1)).length := by
        simp only [w₂, List.length_take, List.length_drop]; omega
      have hci := hab (w[i]'(by omega)) (List.getElem_mem _)
      have hcn := hab (w[n + i]'(by omega)) (List.getElem_mem _)
      rcases hci with hia | hib <;> rcases hcn with hna | hnb
      · exact absurd (hia.trans hna.symm) hdiff
      · have hA : grammar11.DerivesDS [.nonterminal 1] (w₁, w₁) := by
          rw [hw₁_split, hia]
          exact hCenter 1 'a' (.inl ⟨rfl, rfl⟩) _ _
            (isAB_take (isAB_take hab _) _) (isAB_drop (isAB_take hab _) _) hlen₁
        have hB : grammar11.DerivesDS [.nonterminal 2] (w₂, w₂) := by
          rw [hw₂_split, hnb]
          exact hCenter 2 'b' (.inr ⟨rfl, rfl⟩) _ _
            (isAB_take (isAB_drop hab _) _) (isAB_drop (isAB_drop hab _) _) hlen₂
        rw [hw12]
        simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar11)
          (r := ⟨0, [.nonterminal 1, .nonterminal 2]⟩) (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hA,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hB,
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
      · have hB : grammar11.DerivesDS [.nonterminal 2] (w₁, w₁) := by
          rw [hw₁_split, hib]
          exact hCenter 2 'b' (.inr ⟨rfl, rfl⟩) _ _
            (isAB_take (isAB_take hab _) _) (isAB_drop (isAB_take hab _) _) hlen₁
        have hA : grammar11.DerivesDS [.nonterminal 1] (w₂, w₂) := by
          rw [hw₂_split, hna]
          exact hCenter 1 'a' (.inl ⟨rfl, rfl⟩) _ _
            (isAB_take (isAB_drop hab _) _) (isAB_drop (isAB_drop hab _) _) hlen₂
        rw [hw12]
        simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar11)
          (r := ⟨0, [.nonterminal 2, .nonterminal 1]⟩) (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hB,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hA,
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
      · exact absurd (hib.trans hnb.symm) hdiff

/-! ### 2. Grammar 12: `rⁿ dⁿ uⁿ rⁿ` (`n ≥ 1`, `main.tex:606-616`) -/

/-- Appendix B Grammar 12 (`main.tex:606-616`): `0=S, 1=A, 2=B, 3=C, 4=D`, `ρ = id`. -/
abbrev grammar12 : WKCFG Char where
  cfg :=
    { NT := Fin 5
      initial := 0
      rules :=
        { ⟨0, [.terminal (['r'], []), .nonterminal 0]⟩,
          ⟨0, [.terminal (['r'], []), .nonterminal 1]⟩,
          ⟨1, [.terminal (['d'], ['r']), .nonterminal 1]⟩,
          ⟨1, [.terminal (['d'], ['r']), .nonterminal 2]⟩,
          ⟨2, [.terminal (['u'], ['d']), .nonterminal 2]⟩,
          ⟨2, [.terminal (['u'], ['d']), .nonterminal 3]⟩,
          ⟨3, [.terminal (['r'], ['u']), .nonterminal 3]⟩,
          ⟨3, [.terminal (['r'], ['u']), .nonterminal 4]⟩,
          ⟨4, [.terminal ([], ['r']), .nonterminal 4]⟩,
          ⟨4, [.terminal ([], ['r'])]⟩ } }
  rho := Eq
  rho_symm := fun _ _ h => h.symm

private def g12Inv : Fin 5 → DSString Char → Prop
  | ⟨4, _⟩, p => ∃ n₅ ≥ 1, p = ([], List.replicate n₅ 'r')
  | ⟨3, _⟩, p => ∃ n₄ n₅, n₄ ≥ 1 ∧ n₅ ≥ 1 ∧
      p = (List.replicate n₄ 'r', List.replicate n₄ 'u' ++ List.replicate n₅ 'r')
  | ⟨2, _⟩, p => ∃ n₃ n₄ n₅, n₃ ≥ 1 ∧ n₄ ≥ 1 ∧ n₅ ≥ 1 ∧
      p = (List.replicate n₃ 'u' ++ List.replicate n₄ 'r',
           List.replicate n₃ 'd' ++ List.replicate n₄ 'u' ++ List.replicate n₅ 'r')
  | ⟨1, _⟩, p => ∃ n₂ n₃ n₄ n₅, n₂ ≥ 1 ∧ n₃ ≥ 1 ∧ n₄ ≥ 1 ∧ n₅ ≥ 1 ∧
      p = (List.replicate n₂ 'd' ++ List.replicate n₃ 'u' ++ List.replicate n₄ 'r',
           List.replicate n₂ 'r' ++ List.replicate n₃ 'd' ++ List.replicate n₄ 'u' ++
             List.replicate n₅ 'r')
  | ⟨0, _⟩, p => ∃ n₁ n₂ n₃ n₄ n₅, n₁ ≥ 1 ∧ n₂ ≥ 1 ∧ n₃ ≥ 1 ∧ n₄ ≥ 1 ∧ n₅ ≥ 1 ∧
      p = (List.replicate n₁ 'r' ++ List.replicate n₂ 'd' ++ List.replicate n₃ 'u' ++
             List.replicate n₄ 'r',
           List.replicate n₂ 'r' ++ List.replicate n₃ 'd' ++ List.replicate n₄ 'u' ++
             List.replicate n₅ 'r')

private theorem head_ne_of_replicate_pos {a b : Char} (hab : a ≠ b) {k : ℕ} (hk : 1 ≤ k)
    (rest : List Char) : ∀ x, (List.replicate k b ++ rest).head? = some x → x ≠ a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  intro x hx
  simp only [List.replicate_succ, List.cons_append, List.head?_cons, Option.some.injEq] at hx
  exact hx ▸ hab.symm

/-- Exact language of Grammar 12 (`main.tex:613`): `{ rⁿ dⁿ uⁿ rⁿ | n ≥ 1 }`. -/
theorem grammar12_language (w : List Char) :
    w ∈ grammar12.language ↔
      ∃ n ≥ 1, w = List.replicate n 'r' ++ List.replicate n 'd' ++
        List.replicate n 'u' ++ List.replicate n 'r' := by
  rw [WKCFG.mem_language_of_rho_eq (G := grammar12) rfl]
  constructor
  · intro hder
    have hP := derivesDS_induction (G := grammar12) g12Inv
      (fun r hr p hw => by
        simp only [WKCFG.rules_mk, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · obtain ⟨_, ⟨p₁, _, ⟨n₁, n₂, n₃, n₄, n₅, h1, h2, h3, h4, h5, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨n₁ + 1, n₂, n₃, n₄, n₅, by omega, h2, h3, h4, h5,
            by simp [concatDS_mk, hp₁, List.replicate_succ, List.append_assoc]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨n₂, n₃, n₄, n₅, h2, h3, h4, h5, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨1, n₂, n₃, n₄, n₅, le_rfl, h2, h3, h4, h5,
            by simp [concatDS_mk, hp₁, List.append_assoc]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨n₂, n₃, n₄, n₅, h2, h3, h4, h5, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨n₂ + 1, n₃, n₄, n₅, by omega, h3, h4, h5,
            by simp [concatDS_mk, hp₁, List.replicate_succ, List.append_assoc]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨n₃, n₄, n₅, h3, h4, h5, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨1, n₃, n₄, n₅, le_rfl, h3, h4, h5, by simp [concatDS_mk, hp₁, List.append_assoc]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨n₃, n₄, n₅, h3, h4, h5, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨n₃ + 1, n₄, n₅, by omega, h4, h5,
            by simp [concatDS_mk, hp₁, List.replicate_succ, List.append_assoc]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨n₄, n₅, h4, h5, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨1, n₄, n₅, le_rfl, h4, h5, by simp [concatDS_mk, hp₁]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨n₄, n₅, h4, h5, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨n₄ + 1, n₅, by omega, h5, by simp [concatDS_mk, hp₁, List.replicate_succ]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨n₅, h5, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨1, n₅, le_rfl, h5, by simp [concatDS_mk, hp₁]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨n₅, h5, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨n₅ + 1, by omega, by simp [concatDS_mk, hp₁, List.replicate_succ]⟩
        · obtain ⟨_, rfl, rfl⟩ := hw
          exact ⟨1, le_rfl, by simp⟩)
      hder
    obtain ⟨n₁, n₂, n₃, n₄, n₅, h1, h2, h3, h4, h5, heq⟩ := hP
    obtain ⟨hw1, hw2⟩ := Prod.mk.inj heq
    have hEq := hw1.symm.trans hw2
    simp only [List.append_assoc] at hEq
    obtain ⟨e12, hEq⟩ := replicate_append_eq_replicate_append
      (head_ne_of_replicate_pos (by decide) h2 _) (head_ne_of_replicate_pos (by decide) h3 _) hEq
    obtain ⟨e23, hEq⟩ := replicate_append_eq_replicate_append
      (head_ne_of_replicate_pos (by decide) h3 _) (head_ne_of_replicate_pos (by decide) h4 _) hEq
    obtain ⟨e34, _⟩ := replicate_two_inj (by decide : ('u' : Char) ≠ 'r') hEq
    exact ⟨n₁, h1, by rw [hw1, ← e34, ← e23, ← e12]⟩
  · rintro ⟨n, hn, rfl⟩
    have hD : ∀ k ≥ 1, grammar12.DerivesDS [.nonterminal 4] ([], List.replicate k 'r') := by
      intro k hk; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
      induction k with
      | zero =>
        exact WKCFG.derivesDS_of_rule (G := grammar12) (r := ⟨4, [.terminal ([], ['r'])]⟩)
          (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
      | succ k ih =>
        simpa [concatDS_mk, List.replicate_succ] using
          WKCFG.derivesDS_of_rule (G := grammar12)
            (r := ⟨4, [.terminal ([], ['r']), .nonterminal 4]⟩) (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ih,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
    have hC : ∀ k ≥ 1, grammar12.DerivesDS [.nonterminal 3]
        (List.replicate k 'r', List.replicate k 'u' ++ List.replicate n 'r') := by
      intro k hk; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
      induction k with
      | zero =>
        simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar12)
          (r := ⟨3, [.terminal (['r'], ['u']), .nonterminal 4]⟩) (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hD n hn,
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
      | succ k ih =>
        simpa [concatDS_mk, List.replicate_succ] using
          WKCFG.derivesDS_of_rule (G := grammar12)
            (r := ⟨3, [.terminal (['r'], ['u']), .nonterminal 3]⟩) (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ih,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
    have hB : ∀ k ≥ 1, grammar12.DerivesDS [.nonterminal 2]
        (List.replicate k 'u' ++ List.replicate n 'r',
         List.replicate k 'd' ++ List.replicate n 'u' ++ List.replicate n 'r') := by
      intro k hk; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
      induction k with
      | zero =>
        simpa [concatDS_mk, List.append_assoc] using WKCFG.derivesDS_of_rule (G := grammar12)
          (r := ⟨2, [.terminal (['u'], ['d']), .nonterminal 3]⟩) (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hC n hn,
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
      | succ k ih =>
        simpa [concatDS_mk, List.replicate_succ, List.append_assoc] using
          WKCFG.derivesDS_of_rule (G := grammar12)
            (r := ⟨2, [.terminal (['u'], ['d']), .nonterminal 2]⟩) (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ih,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
    have hA : ∀ k ≥ 1, grammar12.DerivesDS [.nonterminal 1]
        (List.replicate k 'd' ++ List.replicate n 'u' ++ List.replicate n 'r',
         List.replicate k 'r' ++ List.replicate n 'd' ++ List.replicate n 'u' ++
           List.replicate n 'r') := by
      intro k hk; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
      induction k with
      | zero =>
        simpa [concatDS_mk, List.append_assoc] using WKCFG.derivesDS_of_rule (G := grammar12)
          (r := ⟨1, [.terminal (['d'], ['r']), .nonterminal 2]⟩) (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hB n hn,
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
      | succ k ih =>
        simpa [concatDS_mk, List.replicate_succ, List.append_assoc] using
          WKCFG.derivesDS_of_rule (G := grammar12)
            (r := ⟨1, [.terminal (['d'], ['r']), .nonterminal 1]⟩) (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ih,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
    have hS : ∀ k ≥ 1, grammar12.DerivesDS [.nonterminal 0]
        (List.replicate k 'r' ++ List.replicate n 'd' ++ List.replicate n 'u' ++
           List.replicate n 'r',
         List.replicate n 'r' ++ List.replicate n 'd' ++ List.replicate n 'u' ++
           List.replicate n 'r') := by
      intro k hk; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
      induction k with
      | zero =>
        simpa [concatDS_mk, List.append_assoc] using WKCFG.derivesDS_of_rule (G := grammar12)
          (r := ⟨0, [.terminal (['r'], []), .nonterminal 1]⟩) (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hA n hn,
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
      | succ k ih =>
        simpa [concatDS_mk, List.replicate_succ, List.append_assoc] using
          WKCFG.derivesDS_of_rule (G := grammar12)
            (r := ⟨0, [.terminal (['r'], []), .nonterminal 0]⟩) (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ih,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
    exact hS n hn

/-! ### 3. Grammar 13: `aⁿ cⁿ bⁿ` (`n ≥ 1`, `main.tex:618-627`) -/

/-- Underlying CFG shared by Appendix B Grammar 13 and Grammar 19 (`main.tex:618-627, 681-685`):
`0=S, 1=A, 2=B`. -/
abbrev grammar13CFG : ContextFreeGrammar (DSString Char) where
  NT := Fin 3
  initial := 0
  rules :=
    { ⟨0, [.terminal (['a'], []), .nonterminal 0, .terminal (['b'], [])]⟩,
      ⟨0, [.terminal (['a'], []), .nonterminal 1, .terminal (['b'], [])]⟩,
      ⟨1, [.terminal (['c'], ['a']), .nonterminal 1]⟩,
      ⟨1, [.terminal ([], ['c']), .nonterminal 2, .terminal ([], ['b'])]⟩,
      ⟨2, [.terminal ([], ['c']), .nonterminal 2, .terminal ([], ['b'])]⟩,
      ⟨2, [.terminal ([], [])]⟩ }

/-- Appendix B Grammar 13 (`main.tex:618-627`): `grammar13CFG` with `ρ = id`. -/
abbrev grammar13 : WKCFG Char where
  cfg := grammar13CFG
  rho := Eq
  rho_symm := fun _ _ h => h.symm

private def g13Inv : Fin 3 → DSString Char → Prop
  | ⟨2, _⟩, p => ∃ m : ℕ, p = ([], List.replicate m 'c' ++ List.replicate m 'b')
  | ⟨1, _⟩, p => ∃ j k : ℕ, k ≥ 1 ∧
      p = (List.replicate j 'c',
           List.replicate j 'a' ++ List.replicate k 'c' ++ List.replicate k 'b')
  | ⟨0, _⟩, p => ∃ i j k : ℕ, i ≥ 1 ∧ k ≥ 1 ∧
      p = (List.replicate i 'a' ++ List.replicate j 'c' ++ List.replicate i 'b',
           List.replicate j 'a' ++ List.replicate k 'c' ++ List.replicate k 'b')

/-- Exact DS-string characterization for any WK-CFG built on `grammar13CFG` (reused by both
Grammar 13 and Grammar 19). -/
theorem grammar13CFG_derivesDS_iff (G : WKCFG Char) (hcfg : G.cfg = grammar13CFG)
    (p : DSString Char) :
    G.DerivesDS [.nonterminal G.initial] p ↔
      ∃ i j k : ℕ, i ≥ 1 ∧ k ≥ 1 ∧
        p = (List.replicate i 'a' ++ List.replicate j 'c' ++ List.replicate i 'b',
             List.replicate j 'a' ++ List.replicate k 'c' ++ List.replicate k 'b') := by
  cases G with
  | mk cfg rho hsymm =>
    dsimp only at hcfg
    subst hcfg
    constructor
    · intro hder
      exact derivesDS_induction (G := ⟨grammar13CFG, rho, hsymm⟩) g13Inv
        (fun r hr q hw => by
          simp only [WKCFG.rules_mk, Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
          · obtain ⟨_, ⟨p₁, _, ⟨i, j, k, hi, hk, hp₁⟩, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
            refine ⟨i + 1, j, k, by omega, hk, ?_⟩
            rw [List.replicate_succ (n := i) (a := 'a'), List.replicate_succ' (n := i) (a := 'b')]
            simp [concatDS_mk, hp₁, List.append_assoc]
          · obtain ⟨_, ⟨p₁, _, ⟨j, k, hk, hp₁⟩, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
            exact ⟨1, j, k, le_rfl, hk, by simp [concatDS_mk, hp₁, List.append_assoc]⟩
          · obtain ⟨_, ⟨p₁, _, ⟨j, k, hk, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
            exact ⟨j + 1, k, hk,
              by simp [concatDS_mk, hp₁, List.replicate_succ, List.append_assoc]⟩
          · obtain ⟨_, ⟨p₁, _, ⟨m, hp₁⟩, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
            refine ⟨0, m + 1, by omega, ?_⟩
            rw [List.replicate_succ (n := m) (a := 'c'), List.replicate_succ' (n := m) (a := 'b')]
            simp [concatDS_mk, hp₁, List.append_assoc]
          · obtain ⟨_, ⟨p₁, _, ⟨m, hp₁⟩, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
            refine ⟨m + 1, ?_⟩
            rw [List.replicate_succ (n := m) (a := 'c'), List.replicate_succ' (n := m) (a := 'b')]
            simp [concatDS_mk, hp₁, List.append_assoc]
          · obtain ⟨_, rfl, rfl⟩ := hw
            exact ⟨0, by simp⟩)
        hder
    · rintro ⟨i, j, k, hi, hk, rfl⟩
      let G0 : WKCFG Char := ⟨grammar13CFG, rho, hsymm⟩
      have hB : ∀ m : ℕ, G0.DerivesDS [.nonterminal 2]
          ([], List.replicate m 'c' ++ List.replicate m 'b') := by
        intro m
        induction m with
        | zero =>
          exact WKCFG.derivesDS_of_rule (G := G0) (r := ⟨2, [.terminal ([], [])]⟩)
            (by simp [G0, WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
        | succ m ih =>
          have hstep := WKCFG.derivesDS_of_rule (G := G0)
            (r := ⟨2, [.terminal ([], ['c']), .nonterminal 2, .terminal ([], ['b'])]⟩)
            (by simp [G0, WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ih,
                WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩,
                rfl⟩, rfl⟩)
          have hrep : 'c' :: (List.replicate m 'c' ++ (List.replicate m 'b' ++ ['b'])) =
              List.replicate (m + 1) 'c' ++ List.replicate (m + 1) 'b' := by
            rw [List.replicate_succ, List.replicate_succ']
            simp
          simpa [concatDS_mk, List.append_assoc, hrep] using hstep
      have hA : ∀ j' : ℕ, G0.DerivesDS [.nonterminal 1]
          (List.replicate j' 'c',
           List.replicate j' 'a' ++ List.replicate k 'c' ++ List.replicate k 'b') := by
        intro j'
        induction j' with
        | zero =>
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
          have hstep := WKCFG.derivesDS_of_rule (G := G0)
            (r := ⟨1, [.terminal ([], ['c']), .nonterminal 2, .terminal ([], ['b'])]⟩)
            (by simp [G0, WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hB m,
                WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩,
                rfl⟩, rfl⟩)
          have hrep : 'c' :: (List.replicate m 'c' ++ (List.replicate m 'b' ++ ['b'])) =
              List.replicate (m + 1) 'c' ++ List.replicate (m + 1) 'b' := by
            rw [List.replicate_succ, List.replicate_succ']
            simp
          simpa [concatDS_mk, List.append_assoc, hrep] using hstep
        | succ j' ih =>
          simpa [concatDS_mk, List.replicate_succ, List.append_assoc] using
            WKCFG.derivesDS_of_rule (G := G0)
              (r := ⟨1, [.terminal (['c'], ['a']), .nonterminal 1]⟩) (by simp [G0, WKCFG.rules_mk])
              (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
                WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ih,
                  WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
      have hS : ∀ i' ≥ 1, G0.DerivesDS [.nonterminal 0]
          (List.replicate i' 'a' ++ List.replicate j 'c' ++ List.replicate i' 'b',
           List.replicate j 'a' ++ List.replicate k 'c' ++ List.replicate k 'b') := by
        intro i' hi'
        obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' hi'
        clear hi'
        induction i' with
        | zero =>
          simpa [concatDS_mk, List.append_assoc] using WKCFG.derivesDS_of_rule (G := G0)
            (r := ⟨0, [.terminal (['a'], []), .nonterminal 1, .terminal (['b'], [])]⟩)
            (by simp [G0, WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hA j,
                WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩,
                rfl⟩, rfl⟩)
        | succ i' ih =>
          have hstep := WKCFG.derivesDS_of_rule (G := G0)
            (r := ⟨0, [.terminal (['a'], []), .nonterminal 0, .terminal (['b'], [])]⟩)
            (by simp [G0, WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ih,
                WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_, WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩,
                rfl⟩, rfl⟩)
          have hrep : 'a' :: (List.replicate (i' + 1) 'a' ++
              (List.replicate j 'c' ++ (List.replicate (i' + 1) 'b' ++ ['b']))) =
              List.replicate (i' + 1 + 1) 'a' ++ List.replicate j 'c' ++
                List.replicate (i' + 1 + 1) 'b' := by
            rw [List.replicate_succ (n := i' + 1) (a := 'a'),
              List.replicate_succ' (n := i' + 1) (a := 'b')]
            simp [List.append_assoc]
          simpa [concatDS_mk, List.append_assoc, hrep] using hstep
      exact hS i hi

/-- Exact language of Grammar 13 (`main.tex:623`): `{ aⁿ cⁿ bⁿ | n ≥ 1 }`. -/
theorem grammar13_language (w : List Char) :
    w ∈ grammar13.language ↔
      ∃ n ≥ 1, w = List.replicate n 'a' ++ List.replicate n 'c' ++ List.replicate n 'b' := by
  rw [WKCFG.mem_language_of_rho_eq (G := grammar13) rfl,
    grammar13CFG_derivesDS_iff grammar13 rfl]
  constructor
  · rintro ⟨i, j, k, hi, hk, heq⟩
    obtain ⟨hw1, hw2⟩ := Prod.mk.inj heq
    have hEq := hw1.symm.trans hw2
    simp only [List.append_assoc] at hEq
    have hhead1 : ∀ x, (List.replicate j 'c' ++ List.replicate i 'b').head? = some x → x ≠ 'a' := by
      intro x hx
      cases j with
      | zero =>
        exact head_ne_of_replicate_pos (by decide : ('a' : Char) ≠ 'b') hi [] x (by simpa using hx)
      | succ j =>
        simp only [List.replicate_succ, List.cons_append, List.head?_cons, Option.some.injEq] at hx
        exact hx ▸ (by decide)
    have hhead2 : ∀ x, (List.replicate k 'c' ++ List.replicate k 'b').head? = some x → x ≠ 'a' :=
      head_ne_of_replicate_pos (by decide) hk _
    obtain ⟨eij, hEq⟩ := replicate_append_eq_replicate_append hhead1 hhead2 hEq
    obtain ⟨ejk, _⟩ := replicate_two_inj (by decide : ('c' : Char) ≠ 'b') hEq
    exact ⟨i, hi, by rw [hw1, ← eij]⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, n, n, hn, hn, rfl⟩

/-! ### 4. Grammar 14: `aⁿ bᵐ cⁿ dᵐ` (`n, m ≥ 1`, `main.tex:629-639`) -/

/-- Underlying CFG shared by Appendix B Grammar 14 and Grammar 20 (`main.tex:629-639, 687-691`):
`0=S, 1=A, 2=B, 3=C, 4=D`. -/
abbrev grammar14CFG : ContextFreeGrammar (DSString Char) where
  NT := Fin 5
  initial := 0
  rules :=
    { ⟨0, [.terminal (['a'], []), .nonterminal 0]⟩,
      ⟨0, [.terminal (['a'], []), .nonterminal 1]⟩,
      ⟨1, [.terminal (['b'], []), .nonterminal 1]⟩,
      ⟨1, [.terminal (['b'], []), .nonterminal 2]⟩,
      ⟨2, [.terminal (['c'], ['a']), .nonterminal 2]⟩,
      ⟨2, [.terminal (['c'], ['a']), .nonterminal 3]⟩,
      ⟨3, [.terminal (['d'], ['b']), .nonterminal 3]⟩,
      ⟨3, [.terminal (['d'], ['b']), .nonterminal 4]⟩,
      ⟨4, [.terminal ([], ['c']), .nonterminal 4]⟩,
      ⟨4, [.terminal ([], ['d']), .nonterminal 4]⟩,
      ⟨4, [.terminal ([], [])]⟩ }

/-- Appendix B Grammar 14 (`main.tex:629-639`): `grammar14CFG` with `ρ = id`. -/
abbrev grammar14 : WKCFG Char where
  cfg := grammar14CFG
  rho := Eq
  rho_symm := fun _ _ h => h.symm

private def isCD (e : List Char) : Prop :=
  ∀ x ∈ e, x = 'c' ∨ x = 'd'

private def g14Inv : Fin 5 → DSString Char → Prop
  | ⟨4, _⟩, p => ∃ e : List Char, isCD e ∧ p = ([], e)
  | ⟨3, _⟩, p => ∃ q : ℕ, ∃ e : List Char, q ≥ 1 ∧ isCD e ∧
      p = (List.replicate q 'd', List.replicate q 'b' ++ e)
  | ⟨2, _⟩, p => ∃ o q : ℕ, ∃ e : List Char, o ≥ 1 ∧ q ≥ 1 ∧ isCD e ∧
      p = (List.replicate o 'c' ++ List.replicate q 'd',
           List.replicate o 'a' ++ List.replicate q 'b' ++ e)
  | ⟨1, _⟩, p => ∃ n o q : ℕ, ∃ e : List Char, n ≥ 1 ∧ o ≥ 1 ∧ q ≥ 1 ∧ isCD e ∧
      p = (List.replicate n 'b' ++ List.replicate o 'c' ++ List.replicate q 'd',
           List.replicate o 'a' ++ List.replicate q 'b' ++ e)
  | ⟨0, _⟩, p => ∃ m n o q : ℕ, ∃ e : List Char, m ≥ 1 ∧ n ≥ 1 ∧ o ≥ 1 ∧ q ≥ 1 ∧ isCD e ∧
      p = (List.replicate m 'a' ++ List.replicate n 'b' ++ List.replicate o 'c' ++
             List.replicate q 'd',
           List.replicate o 'a' ++ List.replicate q 'b' ++ e)

/-- Exact DS-string characterization for any WK-CFG built on `grammar14CFG` (reused by both
Grammar 14 and Grammar 20). -/
theorem grammar14CFG_derivesDS_iff (G : WKCFG Char) (hcfg : G.cfg = grammar14CFG)
    (p : DSString Char) :
    G.DerivesDS [.nonterminal G.initial] p ↔
      ∃ m n o q : ℕ, ∃ e : List Char,
        m ≥ 1 ∧ n ≥ 1 ∧ o ≥ 1 ∧ q ≥ 1 ∧ (∀ x ∈ e, x = 'c' ∨ x = 'd') ∧
        p = (List.replicate m 'a' ++ List.replicate n 'b' ++ List.replicate o 'c' ++
               List.replicate q 'd',
             List.replicate o 'a' ++ List.replicate q 'b' ++ e) := by
  cases G with
  | mk cfg rho hsymm =>
    dsimp only at hcfg
    subst hcfg
    constructor
    · intro hder
      exact derivesDS_induction (G := ⟨grammar14CFG, rho, hsymm⟩) g14Inv
        (fun r hr q hw => by
          simp only [WKCFG.rules_mk, Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · obtain ⟨_, ⟨p₁, _, ⟨m, n, o, q', e, hm, hn, ho, hq, he, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
            exact ⟨m + 1, n, o, q', e, by omega, hn, ho, hq, he,
              by simp [concatDS_mk, hp₁, List.replicate_succ, List.append_assoc]⟩
          · obtain ⟨_, ⟨p₁, _, ⟨n, o, q', e, hn, ho, hq, he, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
            exact ⟨1, n, o, q', e, le_rfl, hn, ho, hq, he,
              by simp [concatDS_mk, hp₁, List.append_assoc]⟩
          · obtain ⟨_, ⟨p₁, _, ⟨n, o, q', e, hn, ho, hq, he, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
            exact ⟨n + 1, o, q', e, by omega, ho, hq, he,
              by simp [concatDS_mk, hp₁, List.replicate_succ, List.append_assoc]⟩
          · obtain ⟨_, ⟨p₁, _, ⟨o, q', e, ho, hq, he, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
            exact ⟨1, o, q', e, le_rfl, ho, hq, he,
              by simp [concatDS_mk, hp₁, List.append_assoc]⟩
          · obtain ⟨_, ⟨p₁, _, ⟨o, q', e, ho, hq, he, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
            exact ⟨o + 1, q', e, by omega, hq, he,
              by simp [concatDS_mk, hp₁, List.replicate_succ, List.append_assoc]⟩
          · obtain ⟨_, ⟨p₁, _, ⟨q', e, hq, he, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
            exact ⟨1, q', e, le_rfl, hq, he, by simp [concatDS_mk, hp₁]⟩
          · obtain ⟨_, ⟨p₁, _, ⟨q', e, hq, he, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
            exact ⟨q' + 1, e, by omega, he, by simp [concatDS_mk, hp₁, List.replicate_succ]⟩
          · obtain ⟨_, ⟨p₁, _, ⟨e, he, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
            exact ⟨1, e, le_rfl, he, by simp [concatDS_mk, hp₁]⟩
          · obtain ⟨_, ⟨p₁, _, ⟨e, he, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
            exact ⟨'c' :: e, fun x hx => (List.mem_cons.mp hx).elim (fun h => Or.inl h) (he x),
              by simp [concatDS_mk, hp₁]⟩
          · obtain ⟨_, ⟨p₁, _, ⟨e, he, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
            exact ⟨'d' :: e, fun x hx => (List.mem_cons.mp hx).elim (fun h => Or.inr h) (he x),
              by simp [concatDS_mk, hp₁]⟩
          · obtain ⟨_, rfl, rfl⟩ := hw
            exact ⟨[], by simp [isCD], by simp⟩)
        hder
    · rintro ⟨m, n, o, q, e, hm, hn, ho, hq, he, rfl⟩
      let G0 : WKCFG Char := ⟨grammar14CFG, rho, hsymm⟩
      have hD : ∀ v : List Char, isCD v → G0.DerivesDS [.nonterminal 4] ([], v) := by
        intro v hv
        induction v with
        | nil =>
          exact WKCFG.derivesDS_of_rule (G := G0) (r := ⟨4, [.terminal ([], [])]⟩)
            (by simp [G0, WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
        | cons x v ih =>
          have hx := hv x List.mem_cons_self
          have hrest := ih fun y hy => hv y (List.mem_cons_of_mem x hy)
          rcases hx with rfl | rfl
          · simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := G0)
              (r := ⟨4, [.terminal ([], ['c']), .nonterminal 4]⟩) (by simp [G0, WKCFG.rules_mk])
              (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
                WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hrest,
                  WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
          · simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := G0)
              (r := ⟨4, [.terminal ([], ['d']), .nonterminal 4]⟩) (by simp [G0, WKCFG.rules_mk])
              (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
                WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hrest,
                  WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
      have hC : ∀ q' ≥ 1, G0.DerivesDS [.nonterminal 3]
          (List.replicate q' 'd', List.replicate q' 'b' ++ e) := by
        intro q' hq'; obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq'; clear hq'
        induction q' with
        | zero =>
          simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := G0)
            (r := ⟨3, [.terminal (['d'], ['b']), .nonterminal 4]⟩) (by simp [G0, WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hD e he,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
        | succ q' ih =>
          simpa [concatDS_mk, List.replicate_succ] using
            WKCFG.derivesDS_of_rule (G := G0)
              (r := ⟨3, [.terminal (['d'], ['b']), .nonterminal 3]⟩) (by simp [G0, WKCFG.rules_mk])
              (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
                WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ih,
                  WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
      have hB : ∀ o' ≥ 1, G0.DerivesDS [.nonterminal 2]
          (List.replicate o' 'c' ++ List.replicate q 'd',
           List.replicate o' 'a' ++ List.replicate q 'b' ++ e) := by
        intro o' ho'; obtain ⟨o', rfl⟩ := Nat.exists_eq_add_of_le' ho'; clear ho'
        induction o' with
        | zero =>
          simpa [concatDS_mk, List.append_assoc] using WKCFG.derivesDS_of_rule (G := G0)
            (r := ⟨2, [.terminal (['c'], ['a']), .nonterminal 3]⟩) (by simp [G0, WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hC q hq,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
        | succ o' ih =>
          simpa [concatDS_mk, List.replicate_succ, List.append_assoc] using
            WKCFG.derivesDS_of_rule (G := G0)
              (r := ⟨2, [.terminal (['c'], ['a']), .nonterminal 2]⟩) (by simp [G0, WKCFG.rules_mk])
              (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
                WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ih,
                  WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
      have hA : ∀ n' ≥ 1, G0.DerivesDS [.nonterminal 1]
          (List.replicate n' 'b' ++ List.replicate o 'c' ++ List.replicate q 'd',
           List.replicate o 'a' ++ List.replicate q 'b' ++ e) := by
        intro n' hn'; obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn'; clear hn'
        induction n' with
        | zero =>
          simpa [concatDS_mk, List.append_assoc] using WKCFG.derivesDS_of_rule (G := G0)
            (r := ⟨1, [.terminal (['b'], []), .nonterminal 2]⟩) (by simp [G0, WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hB o ho,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
        | succ n' ih =>
          simpa [concatDS_mk, List.replicate_succ, List.append_assoc] using
            WKCFG.derivesDS_of_rule (G := G0)
              (r := ⟨1, [.terminal (['b'], []), .nonterminal 1]⟩) (by simp [G0, WKCFG.rules_mk])
              (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
                WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ih,
                  WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
      have hS : ∀ m' ≥ 1, G0.DerivesDS [.nonterminal 0]
          (List.replicate m' 'a' ++ List.replicate n 'b' ++ List.replicate o 'c' ++
             List.replicate q 'd',
           List.replicate o 'a' ++ List.replicate q 'b' ++ e) := by
        intro m' hm'; obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm'; clear hm'
        induction m' with
        | zero =>
          simpa [concatDS_mk, List.append_assoc] using WKCFG.derivesDS_of_rule (G := G0)
            (r := ⟨0, [.terminal (['a'], []), .nonterminal 1]⟩) (by simp [G0, WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hA n hn,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
        | succ m' ih =>
          simpa [concatDS_mk, List.replicate_succ, List.append_assoc] using
            WKCFG.derivesDS_of_rule (G := G0)
              (r := ⟨0, [.terminal (['a'], []), .nonterminal 0]⟩) (by simp [G0, WKCFG.rules_mk])
              (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
                WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ih,
                  WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
      exact hS m hm

/-- Exact language of Grammar 14 (`main.tex:636`): `{ aⁿ bᵐ cⁿ dᵐ | n, m ≥ 1 }`. -/
theorem grammar14_language (w : List Char) :
    w ∈ grammar14.language ↔
      ∃ n m : ℕ, n ≥ 1 ∧ m ≥ 1 ∧
        w = List.replicate n 'a' ++ List.replicate m 'b' ++
          List.replicate n 'c' ++ List.replicate m 'd' := by
  rw [WKCFG.mem_language_of_rho_eq (G := grammar14) rfl,
    grammar14CFG_derivesDS_iff grammar14 rfl]
  constructor
  · rintro ⟨m, n, o, q, e, hm, hn, ho, hq, he, heq⟩
    obtain ⟨hw1, hw2⟩ := Prod.mk.inj heq
    have hEq := hw1.symm.trans hw2
    simp only [List.append_assoc] at hEq
    obtain ⟨emo, hEq⟩ := replicate_append_eq_replicate_append
      (head_ne_of_replicate_pos (by decide) hn _) (head_ne_of_replicate_pos (by decide) hq _) hEq
    have hheade : ∀ x, e.head? = some x → x ≠ 'b' := by
      intro x hx
      cases e with
      | nil => simp at hx
      | cons c e' =>
        simp only [List.head?_cons, Option.some.injEq] at hx
        subst hx
        rcases he c List.mem_cons_self with rfl | rfl <;> decide
    obtain ⟨enq, _⟩ := replicate_append_eq_replicate_append
      (head_ne_of_replicate_pos (by decide) ho _) hheade hEq
    exact ⟨m, n, hm, hn, by rw [hw1, ← emo, ← enq]⟩
  · rintro ⟨n, m, hn, hm, rfl⟩
    refine ⟨n, m, n, m, List.replicate n 'c' ++ List.replicate m 'd', hn, hm, hn, hm, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · left; exact List.eq_of_mem_replicate h1
      · right; exact List.eq_of_mem_replicate h2
    · simp [List.append_assoc]

/-! ### 5. Grammar 15: `w c w` (`w ∈ {a, b}*`, `main.tex:641-649`) -/

/-- Appendix B Grammar 15 (`main.tex:641-649`, marked copy language):
`0=S, 1=A, 2=B`, `ρ = id`. -/
abbrev grammar15 : WKCFG Char where
  cfg :=
    { NT := Fin 3
      initial := 0
      rules :=
        { ⟨0, [.terminal (['a'], []), .nonterminal 0]⟩,
          ⟨0, [.terminal (['b'], []), .nonterminal 0]⟩,
          ⟨0, [.terminal (['c'], []), .nonterminal 1]⟩,
          ⟨1, [.terminal (['a'], ['a']), .nonterminal 1]⟩,
          ⟨1, [.terminal (['b'], ['b']), .nonterminal 1]⟩,
          ⟨1, [.terminal ([], ['c']), .nonterminal 2]⟩,
          ⟨2, [.terminal ([], ['a']), .nonterminal 2]⟩,
          ⟨2, [.terminal ([], ['b']), .nonterminal 2]⟩,
          ⟨2, [.terminal ([], [])]⟩ } }
  rho := Eq
  rho_symm := fun _ _ h => h.symm

private def g15Inv : Fin 3 → DSString Char → Prop
  | ⟨2, _⟩, p => ∃ z : List Char, isAB z ∧ p = ([], z)
  | ⟨1, _⟩, p => ∃ y z : List Char, isAB y ∧ isAB z ∧ p = (y, y ++ ['c'] ++ z)
  | ⟨0, _⟩, p => ∃ x y z : List Char, isAB x ∧ isAB y ∧ isAB z ∧
      p = (x ++ ['c'] ++ y, y ++ ['c'] ++ z)

private theorem split_unique_sep {x₁ y₁ x₂ y₂ : List Char} (hx₁ : 'c' ∉ x₁) (hx₂ : 'c' ∉ x₂)
    (heq : x₁ ++ ['c'] ++ y₁ = x₂ ++ ['c'] ++ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  induction x₁ generalizing x₂ with
  | nil =>
    cases x₂ with
    | nil => simpa using heq
    | cons a x₂' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1 ▸ List.mem_cons_self) hx₂
  | cons a x₁' ih =>
    cases x₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1.symm ▸ List.mem_cons_self) hx₁
    | cons b x₂' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, hrest⟩ := heq
      obtain ⟨hx, hy⟩ := ih (fun h => hx₁ (List.mem_cons_of_mem _ h))
        (fun h => hx₂ (List.mem_cons_of_mem _ h)) hrest
      exact ⟨congrArg _ hx, hy⟩

/-- Exact language of Grammar 15 (`main.tex:646`): `{ w c w | w ∈ {a, b}* }`. -/
theorem grammar15_language (w : List Char) :
    w ∈ grammar15.language ↔
      ∃ u : List Char, (∀ x ∈ u, x = 'a' ∨ x = 'b') ∧ w = u ++ ['c'] ++ u := by
  rw [WKCFG.mem_language_of_rho_eq (G := grammar15) rfl]
  constructor
  · intro hder
    have hP := derivesDS_induction (G := grammar15) g15Inv
      (fun r hr p hw => by
        simp only [WKCFG.rules_mk, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · obtain ⟨_, ⟨p₁, _, ⟨x, y, z, hx, hy, hz, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨'a' :: x, y, z,
            fun c hc => (List.mem_cons.mp hc).elim (fun h => Or.inl h) (hx c),
            hy, hz, by simp [concatDS_mk, hp₁]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨x, y, z, hx, hy, hz, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨'b' :: x, y, z,
            fun c hc => (List.mem_cons.mp hc).elim (fun h => Or.inr h) (hx c),
            hy, hz, by simp [concatDS_mk, hp₁]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨y, z, hy, hz, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨[], y, z, by simp [isAB], hy, hz, by simp [concatDS_mk, hp₁]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨y, z, hy, hz, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨'a' :: y, z,
            fun c hc => (List.mem_cons.mp hc).elim (fun h => Or.inl h) (hy c),
            hz, by simp [concatDS_mk, hp₁]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨y, z, hy, hz, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨'b' :: y, z,
            fun c hc => (List.mem_cons.mp hc).elim (fun h => Or.inr h) (hy c),
            hz, by simp [concatDS_mk, hp₁]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨z, hz, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨[], z, by simp [isAB], hz, by simp [concatDS_mk, hp₁]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨z, hz, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨'a' :: z,
            fun c hc => (List.mem_cons.mp hc).elim (fun h => Or.inl h) (hz c),
            by simp [concatDS_mk, hp₁]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨z, hz, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨'b' :: z,
            fun c hc => (List.mem_cons.mp hc).elim (fun h => Or.inr h) (hz c),
            by simp [concatDS_mk, hp₁]⟩
        · obtain ⟨_, rfl, rfl⟩ := hw
          exact ⟨[], by simp [isAB], by simp⟩)
      hder
    obtain ⟨x, y, z, hx, hy, hz, heq⟩ := hP
    obtain ⟨hw1, hw2⟩ := Prod.mk.inj heq
    have hcx : 'c' ∉ x := fun h => by rcases hx 'c' h with h1 | h1 <;> cases h1
    have hcy : 'c' ∉ y := fun h => by rcases hy 'c' h with h1 | h1 <;> cases h1
    obtain ⟨exy, _⟩ := split_unique_sep hcx hcy (hw1.symm.trans hw2)
    exact ⟨x, hx, by rw [hw1, exy]⟩
  · rintro ⟨u, hu, rfl⟩
    have hB : ∀ z : List Char, isAB z → grammar15.DerivesDS [.nonterminal 2] ([], z) := by
      intro z hz
      induction z with
      | nil =>
        exact WKCFG.derivesDS_of_rule (G := grammar15) (r := ⟨2, [.terminal ([], [])]⟩)
          (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
      | cons c z ih =>
        have hc := hz c List.mem_cons_self
        have hrest := ih fun y hy => hz y (List.mem_cons_of_mem c hy)
        rcases hc with rfl | rfl
        · simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar15)
            (r := ⟨2, [.terminal ([], ['a']), .nonterminal 2]⟩) (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hrest,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
        · simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar15)
            (r := ⟨2, [.terminal ([], ['b']), .nonterminal 2]⟩) (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hrest,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
    have hA : ∀ y : List Char, isAB y →
        grammar15.DerivesDS [.nonterminal 1] (y, y ++ ['c'] ++ u) := by
      intro y hy
      induction y with
      | nil =>
        simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar15)
          (r := ⟨1, [.terminal ([], ['c']), .nonterminal 2]⟩) (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hB u hu,
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
      | cons c y ih =>
        have hc := hy c List.mem_cons_self
        have hrest := ih fun x hx => hy x (List.mem_cons_of_mem c hx)
        rcases hc with rfl | rfl
        · simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar15)
            (r := ⟨1, [.terminal (['a'], ['a']), .nonterminal 1]⟩) (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hrest,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
        · simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar15)
            (r := ⟨1, [.terminal (['b'], ['b']), .nonterminal 1]⟩) (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hrest,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
    have hS : ∀ x : List Char, isAB x →
        grammar15.DerivesDS [.nonterminal 0] (x ++ ['c'] ++ u, u ++ ['c'] ++ u) := by
      intro x hx
      induction x with
      | nil =>
        simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar15)
          (r := ⟨0, [.terminal (['c'], []), .nonterminal 1]⟩) (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hA u hu,
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
      | cons c x ih =>
        have hc := hx c List.mem_cons_self
        have hrest := ih fun y hy => hx y (List.mem_cons_of_mem c hy)
        rcases hc with rfl | rfl
        · simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar15)
            (r := ⟨0, [.terminal (['a'], []), .nonterminal 0]⟩) (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hrest,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
        · simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar15)
            (r := ⟨0, [.terminal (['b'], []), .nonterminal 0]⟩) (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hrest,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
    exact hS u hu

end Papers.arxiv_2209_03655
