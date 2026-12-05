module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Dassow, Bianca Truthe, "On the
   Generative Capacity of Contextual Grammars with Strictly Locally Testable Selection
   Languages", arXiv:2208.14725, https://arxiv.org/abs/2208.14725, DOI:
   https://doi.org/10.4204/EPTCS.367.5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14725.Defs

import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith

/-!
# Public Disproof of `IC (SLT k) ⊆ IC (SLT (k + 1))` (Theorem `l-ic-th1` / Figure 3)

In `main.tex:1004-1019` and `main.tex:1158-1160`, the paper asserts the chain
`IC (SLT 1) ⊂ IC (SLT 2) ⊂ ⋯ ⊂ IC (SLT k) ⊂ ⋯` by applying Lemma 2.8 (`l-context-gramm-monoton`)
to `SLT k ⊆ SLT (k + 1)`. Under the paper's standing definition of `SLT k` (`main.tex:245-248,
276-278`), `SLT k ⊆ SLT (k + 1)` fails for every `k ≥ 1` (`slt_not_subset_succ` in
`SubregularWitnesses.lean`), and — unlike the external case where `EC (SLT k) ⊆ EC (SLT (k + 1))`
still holds via finite absorption — the internal inclusion `IC (SLT k) ⊆ IC (SLT (k + 1))` ALSO
FAILS for every `k ≥ 1` on any alphabet with at least 5 distinct letters:

- `ic_slt_not_subset_succ`: for all `k ≥ 1` and distinct `a, c, d, e, f : α`, the 1-rule, 2-axiom
  internal contextual grammar
  `G_k = ({a, c, d, e, f}, {({a^k, a^{k+1}}, {([c], [d]), ([e], [f])})},`
  `{a^{k+1}, e^{k+1} c a^{k+2} d f^{k+1}})`
  generates a language `L_k ∈ IC (SLT k) \ IC (SLT (k + 1))`.
-/

public section

namespace Papers.arxiv_2208_14725

open Cslib.Language
open scoped Computability

variable {α : Type*}

/-- Clamping and pumping a `c a^{k+1} d` word inside `SLT (k + 1)`:
if `e^p c a^{k+1} d f^q ∈ sltLanguage (k + 1) B I E F` (`k ≥ 1`), then
`e^{min (k + 1) p} c a^{k+2} d f^{min (k + 1) q} ∈ sltLanguage (k + 1) B I E F`. -/
private theorem slt_succ_pump_mid_a {a c d e f : α} {k p q : ℕ}
    {B I E F : Set (List α)} (hk : 1 ≤ k)
    (hmem : wordPow [e] p ++ [c] ++ wordPow [a] (k + 1) ++ [d] ++ wordPow [f] q ∈
      sltLanguage (k + 1) B I E F) :
    wordPow [e] (min (k + 1) p) ++ [c] ++ wordPow [a] (k + 2) ++ [d] ++
      wordPow [f] (min (k + 1) q) ∈ sltLanguage (k + 1) B I E F := by
  let x2 := wordPow [e] p ++ [c] ++ wordPow [a] (k + 1) ++ [d] ++ wordPow [f] q
  let p' := min (k + 1) p
  let q' := min (k + 1) q
  let y2 := wordPow [e] p' ++ [c] ++ wordPow [a] (k + 2) ++ [d] ++ wordPow [f] q'
  have hx2_len : x2.length = p + 1 + (k + 1) + 1 + q := by
    simp only [x2, List.length_append, List.length_singleton, wordPow_singleton,
      List.length_replicate]
  have hy2_len : y2.length = p' + 1 + (k + 2) + 1 + q' := by
    simp only [y2, List.length_append, List.length_singleton, wordPow_singleton,
      List.length_replicate]
  have hx2_get : ∀ i (hi : i < x2.length),
      x2[i]'hi = if i < p then e else if i = p then c else
        if i < p + 1 + (k + 1) then a else if i = p + 1 + (k + 1) then d else f := by
    intro i hi
    simp only [x2, wordPow_singleton]
    by_cases h1 : i < p
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp [h1]
    · by_cases h2 : i = p
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp [h2]
      · by_cases h3 : i < p + 1 + (k + 1)
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp [h1, h2, h3]
        · by_cases h4 : i = p + 1 + (k + 1)
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega), List.getElem_singleton]
            split_ifs; rfl
          · rw [List.getElem_append_right (by simp; omega)]
            simp [h1, h2, h3, h4]
  have hy2_get : ∀ i (hi : i < y2.length),
      y2[i]'hi = if i < p' then e else if i = p' then c else
        if i < p' + 1 + (k + 2) then a else if i = p' + 1 + (k + 2) then d else f := by
    intro i hi
    simp only [y2, wordPow_singleton]
    by_cases h1 : i < p'
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp [h1]
    · by_cases h2 : i = p'
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp [h2]
      · by_cases h3 : i < p' + 1 + (k + 2)
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp [h1, h2, h3]
        · by_cases h4 : i = p' + 1 + (k + 2)
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega), List.getElem_singleton]
            split_ifs; rfl
          · rw [List.getElem_append_right (by simp; omega)]
            simp [h1, h2, h3, h4]
  rw [mem_sltLanguage_of_ge (by omega : k + 1 ≤ x2.length)] at hmem
  rw [mem_sltLanguage_of_ge (by omega : k + 1 ≤ y2.length)]
  refine ⟨?_, fun j hj1 hj2 ↦ ?_, ?_⟩
  · -- Prefix of length `k + 1`
    have hEq : y2.take (k + 1) = x2.take (k + 1) := by
      apply List.ext_getElem
      · simp [hx2_len, hy2_len]; omega
      · intro i hi1 hi2
        have hik : i < k + 1 := by simp [hy2_len] at hi1; omega
        rw [List.getElem_take, List.getElem_take, hy2_get, hx2_get]
        have hp' : p' = min (k + 1) p := rfl
        split_ifs <;> first | rfl | omega
    rw [hEq]; exact hmem.1
  · -- Proper `(k + 1)`-infixes: 3 cases
    by_cases h1 : j ≤ p' + 1
    · let j' := j + (p - p')
      have hj'1 : 1 ≤ j' := by simp only [j']; omega
      have hj'2 : j' + (k + 1) < x2.length := by simp only [j', p']; omega
      have hEq : (y2.drop j).take (k + 1) = (x2.drop j').take (k + 1) := by
        apply List.ext_getElem
        · simp [hx2_len, hy2_len]; omega
        · intro i hi1 hi2
          have hik : i < k + 1 := by simp [hy2_len] at hi1; omega
          rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop,
            hy2_get, hx2_get]
          have hp' : p' ≤ p := Nat.min_le_right _ _
          simp only [j']
          split_ifs <;> first | rfl | omega
      rw [hEq]; exact hmem.2.1 j' hj'1 hj'2
    · by_cases h2 : j = p' + 2
      · let j' := p + 1
        have hj'1 : 1 ≤ j' := by simp only [j']; omega
        have hj'2 : j' + (k + 1) < x2.length := by simp only [j']; omega
        have hEq : (y2.drop j).take (k + 1) = (x2.drop j').take (k + 1) := by
          apply List.ext_getElem
          · simp [hx2_len, hy2_len]; omega
          · intro i hi1 hi2
            have hik : i < k + 1 := by simp [hy2_len] at hi1; omega
            rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop,
              hy2_get, hx2_get]
            simp only [j']
            split_ifs <;> first | rfl | omega
        rw [hEq]; exact hmem.2.1 j' hj'1 hj'2
      · let j' := j + p - p' - 1
        have hj'1 : 1 ≤ j' := by simp only [j', p']; omega
        have hj'2 : j' + (k + 1) < x2.length := by simp only [j', p']; omega
        have hEq : (y2.drop j).take (k + 1) = (x2.drop j').take (k + 1) := by
          apply List.ext_getElem
          · simp [hx2_len, hy2_len]; omega
          · intro i hi1 hi2
            have hik : i < k + 1 := by simp [hy2_len] at hi1; omega
            rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop,
              hy2_get, hx2_get]
            have hp' : p' ≤ p := Nat.min_le_right _ _
            simp only [j']
            split_ifs <;> first | rfl | omega
        rw [hEq]; exact hmem.2.1 j' hj'1 hj'2
  · -- Suffix of length `k + 1`
    have hEq : y2.drop (y2.length - (k + 1)) = x2.drop (x2.length - (k + 1)) := by
      apply List.ext_getElem
      · simp [hx2_len, hy2_len]; omega
      · intro i hi1 hi2
        have hik : i < k + 1 := by simp [hy2_len] at hi1; omega
        rw [List.getElem_drop, List.getElem_drop, hy2_get, hx2_get]
        have hq' : q' = min (k + 1) q := rfl
        split_ifs <;> first | rfl | omega
    rw [hEq]; exact hmem.2.2

/-- **Public Disproof of `IC (SLT k) ⊆ IC (SLT (k + 1))`** (`main.tex:1004-1019, 1158-1160`):
For every `k ≥ 1` and any 5 pairwise distinct letters `a, c, d, e, f : α`, there exists a language
`L ∈ IC (SLT k)` with `L ∉ IC (SLT (k + 1))`. -/
theorem ic_slt_not_subset_succ {a c d e f : α}
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ L : Language α, L ∈ IC (SLT k) ∧ L ∉ IC (SLT (k + 1)) := by
  classical
  let V : Finset α := {a, c, d, e, f}
  have haV : a ∈ V := by simp [V]
  have hcV : c ∈ V := by simp [V]
  have hdV : d ∈ V := by simp [V]
  have heV : e ∈ V := by simp [V]
  have hfV : f ∈ V := by simp [V]
  have hpowV : ∀ {x : α}, x ∈ V → ∀ n : ℕ, wordPow [x] n ∈ alphabetStar V := fun hx n ↦
    mem_alphabetStar.mpr (fun z hz ↦ by
      simp only [wordPow_singleton, List.mem_replicate] at hz; exact hz.2 ▸ hx)
  let S : Language α :=
    sltLanguage k ({wordPow [a] k} : Finset (List α)) (∅ : Finset (List α))
      ({wordPow [a] k} : Finset (List α)) (∅ : Finset (List α))
  have hS_char : ∀ w : List α, w ∈ S ↔ w = wordPow [a] k ∨ w = wordPow [a] (k + 1) := by
    intro w
    constructor
    · intro hw
      by_cases hlen : w.length < k
      · rw [mem_sltLanguage_of_lt hlen] at hw; simp at hw
      · have hge : k ≤ w.length := Nat.le_of_not_lt hlen
        rw [mem_sltLanguage_of_ge hge] at hw
        have hB : w.take k = wordPow [a] k := Finset.mem_singleton.mp (Finset.mem_coe.mp hw.1)
        have hE : w.drop (w.length - k) = wordPow [a] k :=
          Finset.mem_singleton.mp (Finset.mem_coe.mp hw.2.2)
        have hle : w.length ≤ k + 1 := by
          by_contra hgt
          have hI := hw.2.1 1 (le_refl 1) (by omega)
          simp at hI
        have hAllA : ∀ i (hi : i < w.length), w[i]'hi = a := by
          intro i hi
          by_cases hik : i < k
          · have hg := congrArg (fun l ↦ l[i]?) hB
            simp only [List.getElem?_take_of_lt hik, List.getElem?_eq_getElem hi,
              wordPow_singleton, List.getElem?_replicate, hik, ↓reduceIte, Option.some.injEq] at hg
            exact hg
          · have hg := congrArg (fun l ↦ l[i - (w.length - k)]?) hE
            have hsub : w.length - k + (i - (w.length - k)) = i := by omega
            have hlt : i - (w.length - k) < k := by omega
            rw [List.getElem?_drop, hsub, List.getElem?_eq_getElem hi, wordPow_singleton,
              List.getElem?_replicate] at hg
            simp only [hlt, ↓reduceIte, Option.some.injEq] at hg
            exact hg
        have hwPow : w = wordPow [a] w.length := by
          rw [wordPow_singleton]
          apply List.ext_getElem
          · simp
          · intro i hi _; simp [hAllA i hi]
        rcases show w.length = k ∨ w.length = k + 1 by omega with h | h
        · exact Or.inl (h ▸ hwPow)
        · exact Or.inr (h ▸ hwPow)
    · rintro (rfl | rfl)
      · rw [mem_sltLanguage_of_ge (by simp [wordPow_singleton])]
        refine ⟨by simp [wordPow_singleton],
          fun j _ hj2 ↦ by simp [wordPow_singleton] at hj2,
          by simp [wordPow_singleton]⟩
      · rw [mem_sltLanguage_of_ge (by simp [wordPow_singleton])]
        refine ⟨?_, fun j hj1 hj2 ↦ by simp [wordPow_singleton] at hj2; omega, ?_⟩
        · simp only [wordPow_singleton, List.take_replicate, Finset.coe_singleton,
            Set.mem_singleton_iff]
          congr 1; omega
        · simp only [wordPow_singleton, List.length_replicate, List.drop_replicate,
            Finset.coe_singleton, Set.mem_singleton_iff]
          congr 1; omega
  have hSOver : OverAlphabet V S := overAlphabet_iff.mpr (fun w hw ↦ by
    rcases (hS_char w).mp hw with rfl | rfl <;> exact hpowV haV _)
  let ax1 : List α := wordPow [a] (k + 1)
  let ax2 : List α :=
    wordPow [e] (k + 1) ++ [c] ++ wordPow [a] (k + 2) ++ [d] ++ wordPow [f] (k + 1)
  let p0 : SelectionPair α := ⟨S, [([c], [d]), ([e], [f])]⟩
  let G : ContextualGrammar α := ⟨V, [p0], [ax1, ax2]⟩
  have hValid : ValidGrammar (SLT k) G := by
    rw [validGrammar_iff]
    have hsingV : ∀ {x : α}, x ∈ V → [x] ∈ alphabetStar V := fun hx ↦
      mem_alphabetStar.mpr (fun z hz ↦ by simp only [List.mem_singleton] at hz; exact hz ▸ hx)
    refine ⟨fun w hw ↦ ?_, fun q hq ↦ ?_⟩
    · simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hpowV haV (k + 1)
      · exact append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr
          ⟨append_mem_alphabetStar.mpr ⟨append_mem_alphabetStar.mpr ⟨hpowV heV _, hsingV hcV⟩,
            hpowV haV _⟩, hsingV hdV⟩, hpowV hfV _⟩
    · simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq
      refine ⟨hSOver, mem_slt_iff.mpr ⟨V, isSLTOn_iff.mpr ⟨hk, hSOver, {wordPow [a] k}, ∅,
        {wordPow [a] k}, ∅,
        fun w hw ↦ by simp only [Finset.mem_singleton] at hw; subst hw; exact
          ⟨hpowV haV k, by simp [wordPow_singleton]⟩,
        by simp,
        fun w hw ↦ by simp only [Finset.mem_singleton] at hw; subst hw; exact
          ⟨hpowV haV k, by simp [wordPow_singleton]⟩,
        by simp, rfl⟩⟩, fun ctx hctx ↦ ?_⟩
      simp only [p0, List.mem_cons, List.not_mem_nil, or_false] at hctx
      rcases hctx with rfl | rfl
      · exact ⟨hsingV hcV, hsingV hdV⟩
      · exact ⟨hsingV heV, hsingV hfV⟩
  refine ⟨intLanguage G, mem_ic_iff.mpr ⟨G, hValid, rfl⟩, ?_⟩
  -- Invariants of `intLanguage G`:
  -- (1) `#c = #d`, `#e = #f`, `#a ∈ {k + 1, k + 2}`
  -- (2) `ax2` is the ONLY word in `intLanguage G` containing `wordPow [a] (k + 2)` as a subword!
  have hInv : ∀ w ∈ intLanguage G,
      w.count c = w.count d ∧ w.count e = w.count f ∧
      (w.count a = k + 1 ∨ w.count a = k + 2) ∧
      (∀ u v : List α, w = u ++ wordPow [a] (k + 2) ++ v → w = ax2) := by
    apply intLanguage_induction
    · intro x hx
      simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · refine ⟨by simp [ax1, wordPow_singleton, List.count_replicate, hac, had],
          by simp [ax1, wordPow_singleton, List.count_replicate, hae, haf],
          Or.inl (by simp [ax1, wordPow_singleton]), fun u v hEq ↦ ?_⟩
        have hlen := congrArg List.length hEq
        simp only [ax1, List.length_append, wordPow_singleton, List.length_replicate] at hlen
        omega
      · refine ⟨by simp [ax2, wordPow_singleton, List.count_replicate, hac, had, hcd, hcd.symm,
            hce.symm, hcf.symm, hde.symm, hdf.symm],
          by simp [ax2, wordPow_singleton, List.count_replicate, hae, haf, hce, hcf,
            hde, hdf, hef, hef.symm],
          Or.inr (by simp [ax2, wordPow_singleton, List.count_replicate, hac.symm, had.symm,
            hae.symm, haf.symm]), fun _ _ _ ↦ rfl⟩
    · intro x y _ hxI hstep
      rcases hxI with ⟨hcdx, hefx, hax, huniq⟩
      rw [intStep_iff] at hstep
      rcases hstep with ⟨x1, x2, x3, hxEq, q, hq, hx2S, ctx, hctx, rfl⟩
      simp only [G, List.mem_singleton] at hq; subst hq
      have hcnt_x2 : x2.count a = k ∨ x2.count a = k + 1 := by
        rcases (hS_char x2).mp hx2S with rfl | rfl
        · exact Or.inl (by simp [wordPow_singleton])
        · exact Or.inr (by simp [wordPow_singleton])
      have ha_in_x2 : a ∈ x2 := List.count_pos_iff.mp (by omega)
      simp only [p0, List.mem_cons, List.not_mem_nil, or_false] at hctx
      have hctx_counts : ctx.1.count a = 0 ∧ ctx.2.count a = 0 ∧
          ctx.1.count c + ctx.2.count c = ctx.1.count d + ctx.2.count d ∧
          ctx.1.count e + ctx.2.count e = ctx.1.count f + ctx.2.count f ∧
          (∃ z1 ∈ ctx.1, z1 ≠ a) ∧ (∃ z2 ∈ ctx.2, z2 ≠ a) := by
        rcases hctx with rfl | rfl
        · exact ⟨by simp [hac.symm], by simp [had.symm], by simp [hcd, hcd.symm],
            by simp [hce, hcf, hde, hdf],
            ⟨c, List.mem_singleton_self c, hac.symm⟩, ⟨d, List.mem_singleton_self d, had.symm⟩⟩
        · exact ⟨by simp [hae.symm], by simp [haf.symm],
            by simp [hce.symm, hcf.symm, hde.symm, hdf.symm],
            by simp [hef, hef.symm],
            ⟨e, List.mem_singleton_self e, hae.symm⟩, ⟨f, List.mem_singleton_self f, haf.symm⟩⟩
      rcases hctx_counts with ⟨ha1, ha2, hcd_c, hef_c, ⟨z1, hz1, hz1a⟩, ⟨z2, hz2, hz2a⟩⟩
      have hcnt_eq : ∀ z : α,
          (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3).count z =
            x.count z + ctx.1.count z + ctx.2.count z := by
        intro z
        have h1 := congrArg (List.count z) hxEq
        simp only [List.count_append] at h1 ⊢; omega
      refine ⟨by rw [hcnt_eq c, hcnt_eq d]; omega, by rw [hcnt_eq e, hcnt_eq f]; omega,
        by rw [hcnt_eq a]; omega, fun u v hSub ↦ ?_⟩
      exfalso
      -- Since `y = u ++ a^{k+2} ++ v` has `#a(y) = #a(x) = k + 2`, all `a`'s in `y` lie in
      -- `a^{k+2}`,
      -- so no non-`a` letter can lie strictly between two `a`'s!
      have hca_y : (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3).count a = k + 2 := by
        have hge : k + 2 ≤ (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3).count a := by
          rw [hSub]; simp [wordPow_singleton]; omega
        rw [hcnt_eq a] at hge ⊢; omega
      have hno_between : ∀ (i j t : ℕ) (hi : i < (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3).length)
          (hj : j < (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3).length)
          (ht : t < (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3).length),
          i < t → t < j →
          (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3)[i]'hi = a →
          (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3)[j]'hj = a →
          (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3)[t]'ht = a := by
        intro i j t hi hj ht hit htj hai haj
        have hcu : u.count a = 0 := by
          have h1 := congrArg (List.count a) hSub
          rw [hca_y] at h1; simp only [List.count_append, wordPow_singleton,
            List.count_replicate, beq_self_eq_true, ↓reduceIte] at h1; omega
        have hcv : v.count a = 0 := by
          have h1 := congrArg (List.count a) hSub
          rw [hca_y] at h1; simp only [List.count_append, wordPow_singleton,
            List.count_replicate, beq_self_eq_true, ↓reduceIte] at h1; omega
        have ha_in_mid : ∀ idx (hidx : idx < (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3).length),
            (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3)[idx]'hidx = a →
            u.length ≤ idx ∧ idx < u.length + (k + 2) := by
          intro idx hidx hia
          have hg := congrArg (fun l ↦ l[idx]?) hSub
          rw [List.getElem?_eq_getElem hidx, hia] at hg
          constructor
          · by_contra hlt
            rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
              List.getElem?_append_left (Nat.lt_of_not_ge hlt),
              List.getElem?_eq_getElem (Nat.lt_of_not_ge hlt), Option.some.injEq] at hg
            exact (List.count_eq_zero.mp hcu) (hg ▸ List.getElem_mem (Nat.lt_of_not_ge hlt))
          · by_contra hge
            have hge' : u.length + (k + 2) ≤ idx := Nat.le_of_not_lt hge
            have hle_u : (u ++ wordPow [a] (k + 2)).length ≤ idx := by
              simp only [List.length_append, wordPow_singleton, List.length_replicate]; omega
            rw [List.getElem?_append_right hle_u] at hg
            have hltv : idx - (u ++ wordPow [a] (k + 2)).length < v.length := by
              have hlen := congrArg List.length hSub
              rw [hlen] at hidx
              simp only [List.length_append, wordPow_singleton, List.length_replicate] at hidx ⊢
              omega
            rw [List.getElem?_eq_getElem hltv, Option.some.injEq] at hg
            exact (List.count_eq_zero.mp hcv) (hg ▸ List.getElem_mem hltv)
        have hiB := ha_in_mid i hi hai
        have hjB := ha_in_mid j hj haj
        have hg := congrArg (fun l ↦ l[t]?) hSub
        have hlt_mid : t < (u ++ wordPow [a] (k + 2)).length := by
          simp only [List.length_append, wordPow_singleton, List.length_replicate]; omega
        rw [List.getElem?_eq_getElem ht, List.getElem?_append_left hlt_mid,
          List.getElem?_append_right (by omega : u.length ≤ t), wordPow_singleton,
          List.getElem?_replicate] at hg
        simp only [show t - u.length < k + 2 by omega, ↓reduceIte, Option.some.injEq] at hg
        exact hg
      have hx13_pos : 1 ≤ x1.count a + x3.count a := by
        have h1 := congrArg (List.count a) hxEq
        rw [hcnt_eq a] at hca_y
        simp only [List.count_append] at h1; omega
      by_cases hx1a : 1 ≤ x1.count a
      · have ha1m : a ∈ x1 := List.count_pos_iff.mp (by omega)
        obtain ⟨i1, hi1, hi1Eq⟩ := List.mem_iff_getElem.mp ha1m
        obtain ⟨it, hit, hitEq⟩ := List.mem_iff_getElem.mp hz1
        obtain ⟨i2, hi2, hi2Eq⟩ := List.mem_iff_getElem.mp ha_in_x2
        have hy1 : (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3)[i1]'(by simp; omega) = a := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_append_left hi1]; exact hi1Eq
        have hyt : (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3)[x1.length + it]'(by simp; omega) = z1 := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
          simpa using hitEq
        have hy2 : (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3)[(x1 ++ ctx.1).length + i2]'(by
            simp; omega) = a := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_right (Nat.le_add_right _ _)]
          simpa using hi2Eq
        exact hz1a (hyt.symm.trans (hno_between i1 ((x1 ++ ctx.1).length + i2) (x1.length + it)
          _ _ _ (by omega) (by simp; omega) hy1 hy2))
      · have ha3m : a ∈ x3 := List.count_pos_iff.mp (by omega)
        obtain ⟨i2, hi2, hi2Eq⟩ := List.mem_iff_getElem.mp ha_in_x2
        obtain ⟨it, hit, hitEq⟩ := List.mem_iff_getElem.mp hz2
        obtain ⟨i3, hi3, hi3Eq⟩ := List.mem_iff_getElem.mp ha3m
        have hy2 : (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3)[(x1 ++ ctx.1).length + i2]'(by
            simp; omega) = a := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_right (Nat.le_add_right _ _)]
          simpa using hi2Eq
        have hyt : (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3)[(x1 ++ ctx.1 ++ x2).length + it]'(by
            simp; omega) = z2 := by
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (Nat.le_add_right _ _)]
          simpa using hitEq
        have hy3 : (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3)[(x1 ++ ctx.1 ++ x2 ++ ctx.2).length + i3]'(by
            simp; omega) = a := by
          rw [List.getElem_append_right (Nat.le_add_right _ _)]
          simpa using hi3Eq
        exact hz2a (hyt.symm.trans (hno_between ((x1 ++ ctx.1).length + i2)
          ((x1 ++ ctx.1 ++ x2 ++ ctx.2).length + i3) ((x1 ++ ctx.1 ++ x2).length + it)
          _ _ _ (by simp; omega) (by simp; omega) hy2 hy3))
  -- Also `e^M ++ [c] ++ a^{k+1} ++ [d] ++ f^M ∈ intLanguage G` for every `M`
  have hMemW : ∀ M : ℕ,
      wordPow [e] M ++ [c] ++ wordPow [a] (k + 1) ++ [d] ++ wordPow [f] M ∈ intLanguage G := by
    intro M
    have hEF : wordPow [e] M ++ wordPow [a] (k + 1) ++ wordPow [f] M ∈ intLanguage G := by
      induction M with
      | zero => exact axiom_mem_intLanguage (by simp [G, ax1, wordPow_zero])
      | succ M ih =>
        have hEq : wordPow [e] (M + 1) ++ wordPow [a] (k + 1) ++ wordPow [f] (M + 1) =
            wordPow [e] M ++ [e] ++ wordPow [a] (k + 1) ++ [f] ++ wordPow [f] M := by
          rw [wordPow_succ_right, wordPow_succ]; simp [List.append_assoc]
        rw [hEq]
        exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [e] M, wordPow [a] (k + 1),
          wordPow [f] M, rfl, p0, by simp [G], (hS_char _).mpr (Or.inr rfl),
          ([e], [f]), by simp [p0], rfl⟩)
    exact intStep_mem_intLanguage hEF (intStep_iff.mpr ⟨wordPow [e] M, wordPow [a] (k + 1),
      wordPow [f] M, rfl, p0, by simp [G], (hS_char _).mpr (Or.inr rfl),
      ([c], [d]), by simp [p0], rfl⟩)
  -- Now prove `intLanguage G ∉ IC (SLT (k + 1))`
  intro hSLT
  rw [mem_ic_iff] at hSLT
  rcases hSLT with ⟨G', hValid', hEq⟩
  rw [validGrammar_iff] at hValid'
  let M : ℕ := grammarMaxSize G' + 2 * k + 5
  let w : List α := wordPow [e] M ++ [c] ++ wordPow [a] (k + 1) ++ [d] ++ wordPow [f] M
  have hwG' : w ∈ intLanguage G' := hEq.symm ▸ hMemW M
  have hgt : ∀ ax ∈ G'.axioms, ax.length < w.length := by
    intro ax hax
    have hle := axiom_length_le_grammarMaxSize hax
    have hwl : w.length = 2 * M + k + 3 := by
      simp only [w, List.length_append, List.length_singleton, wordPow_singleton,
        List.length_replicate]; omega
    omega
  obtain ⟨x, hxG', hstep, hlt⟩ := exists_strict_intStep_of_gt_axioms hwG' hgt
  rw [intStep_iff] at hstep
  rcases hstep with ⟨x1, x2, x3, hxEq, p, hp, hx2S, ctx, hctx, hwx⟩
  have hxG : x ∈ intLanguage G := hEq ▸ hxG'
  obtain ⟨hcdx, hefx, hax, _⟩ := hInv x hxG
  have hpSLT := (hValid'.2 p hp).2.1
  rw [mem_slt_iff] at hpSLT
  rcases hpSLT with ⟨U, hSLTOn⟩
  rcases isSLTOn_iff.mp hSLTOn with ⟨_, _, B, I, E, F, _, _, _, _, hSEq⟩
  have hcnt_split : ∀ z : α, w.count z = x.count z + ctx.1.count z + ctx.2.count z := by
    intro z
    have h1 := congrArg (List.count z) hwx
    have h2 := congrArg (List.count z) hxEq
    simp only [List.count_append] at h1 h2; omega
  have hca_w : w.count a = k + 1 := by
    simp [w, wordPow_singleton, List.count_replicate, hac.symm, had.symm, hae.symm, haf.symm]
  have hcc_w : w.count c = 1 := by
    simp [w, wordPow_singleton, List.count_replicate, hac, hcd.symm, hce.symm, hcf.symm]
  have hcd_w : w.count d = 1 := by
    simp [w, wordPow_singleton, List.count_replicate, had, hcd, hde.symm, hdf.symm]
  have hce_w : w.count e = M := by
    simp [w, wordPow_singleton, List.count_replicate, hae, hce, hde, hef.symm]
  have hcf_w : w.count f = M := by
    simp [w, wordPow_singleton, List.count_replicate, haf, hcf, hdf, hef]
  have hca_x : x.count a = k + 1 := by have := hcnt_split a; omega
  have ha_not_ctx1 : a ∉ ctx.1 := List.count_eq_zero.mp (by have := hcnt_split a; omega)
  have ha_not_ctx2 : a ∉ ctx.2 := List.count_eq_zero.mp (by have := hcnt_split a; omega)
  have hw_get : ∀ i (hi : i < w.length),
      w[i]'hi = if i < M then e else if i = M then c else
        if i < M + 1 + (k + 1) then a else if i = M + 1 + (k + 1) then d else f := by
    intro i hi
    simp only [w, wordPow_singleton]
    by_cases h1 : i < M
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp [h1]
    · by_cases h2 : i = M
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
          List.getElem_singleton]
        split_ifs; rfl
      · by_cases h3 : i < M + 1 + (k + 1)
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp [h1, h2, h3]
        · by_cases h4 : i = M + 1 + (k + 1)
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega), List.getElem_singleton]
            split_ifs; rfl
          · rw [List.getElem_append_right (by simp; omega)]
            simp [h1, h2, h3, h4]
  have hwx1 : w = x1 ++ (ctx.1 ++ (x2 ++ ctx.2 ++ x3)) := by simpa [List.append_assoc] using hwx
  have hwx2 : w = (x1 ++ ctx.1 ++ x2) ++ (ctx.2 ++ x3) := by simpa [List.append_assoc] using hwx
  have hwxx2 : w = (x1 ++ ctx.1) ++ (x2 ++ (ctx.2 ++ x3)) := by simpa [List.append_assoc] using hwx
  have hctx_pos : 1 ≤ ctx.1.length + ctx.2.length := by
    have h1 := congrArg List.length hwx
    have h2 := congrArg List.length hxEq
    simp only [List.length_append] at h1 h2; omega
  have hax2G' : ax2 ∈ intLanguage G' := hEq.symm ▸ axiom_mem_intLanguage (by simp [G])
  -- Helper: if `z ∈ ctx.1` and `z` only appears in `w` at indices `≤ hi`, while `a` appears at
  -- `[M+1, M+k+2)`, then `(x1 ++ ctx.1).length ≤ M + 1`!
  have hctx1_before_a : ∀ z ∈ ctx.1, (∀ i (hi : i < w.length), w[i]'hi = z → i ≤ M) →
      (x1 ++ ctx.1).length ≤ M + 1 := by
    intro z hz hloc
    obtain ⟨iz, hiz, hizEq⟩ := List.mem_iff_getElem.mp hz
    have hltz : x1.length + iz < w.length := by rw [hwx]; simp only [List.length_append]; omega
    have hwz : w[x1.length + iz]'hltz = z := by
      have hg := congrArg (fun l ↦ l[x1.length + iz]?) hwx1
      rw [List.getElem?_eq_getElem hltz, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left hiz, List.getElem?_eq_getElem hiz,
        Option.some.injEq] at hg
      exact hg.trans hizEq
    have hleM := hloc _ hltz hwz
    by_contra hgt1
    have ha_idx : M + 1 - x1.length < ctx.1.length := by
      simp only [List.length_append] at hgt1; omega
    have hltw : M + 1 < w.length := by
      simp only [w, List.length_append, List.length_singleton, wordPow_singleton,
        List.length_replicate]; omega
    have hwa : w[M + 1]'hltw = a := by rw [hw_get]; split_ifs <;> first | rfl | omega
    have hg := congrArg (fun l ↦ l[M + 1]?) hwx1
    rw [List.getElem?_eq_getElem hltw, hwa,
      List.getElem?_append_right (by omega : x1.length ≤ M + 1),
      List.getElem?_append_left ha_idx, List.getElem?_eq_getElem ha_idx, Option.some.injEq] at hg
    exact ha_not_ctx1 (hg ▸ List.getElem_mem ha_idx)
  have hctx2_after_a : ∀ z ∈ ctx.2, (∀ i (hi : i < w.length), w[i]'hi = z → M + 1 + (k + 1) ≤ i) →
      M + 1 + (k + 1) ≤ (x1 ++ ctx.1 ++ x2).length := by
    intro z hz hloc
    obtain ⟨iz, hiz, hizEq⟩ := List.mem_iff_getElem.mp hz
    let off := (x1 ++ ctx.1 ++ x2).length
    have hltz : off + iz < w.length := by rw [hwx]; simp only [off, List.length_append]; omega
    have hwz : w[off + iz]'hltz = z := by
      have hg := congrArg (fun l ↦ l[off + iz]?) hwx2
      rw [List.getElem?_eq_getElem hltz, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left hiz, List.getElem?_eq_getElem hiz,
        Option.some.injEq] at hg
      exact hg.trans hizEq
    have hgeD := hloc _ hltz hwz
    by_contra hlt2
    have ha_idx : M + 1 + k - off < ctx.2.length := by omega
    have hltw : M + 1 + k < w.length := by
      simp only [w, List.length_append, List.length_singleton, wordPow_singleton,
        List.length_replicate]; omega
    have hwa : w[M + 1 + k]'hltw = a := by rw [hw_get]; split_ifs <;> first | rfl | omega
    have hg := congrArg (fun l ↦ l[M + 1 + k]?) hwx2
    rw [List.getElem?_eq_getElem hltw, hwa,
      List.getElem?_append_right (by omega : off ≤ M + 1 + k),
      List.getElem?_append_left ha_idx, List.getElem?_eq_getElem ha_idx, Option.some.injEq] at hg
    exact ha_not_ctx2 (hg ▸ List.getElem_mem ha_idx)
  -- Helper: if `z1` only occurs `≤ M` and `z2` only occurs `≥ M + 1 + (k + 1)` and both lie in
  -- `ctx.1 ++ ctx.2`, then `z1 ∈ ctx.1` and `z2 ∈ ctx.2` (since `a ∉ ctx.1, ctx.2`!)
  have hsep_ctx : ∀ z1 z2 : α, z1 ∈ ctx.1 ++ ctx.2 → z2 ∈ ctx.1 ++ ctx.2 →
      (∀ i (hi : i < w.length), w[i]'hi = z1 → i ≤ M) →
      (∀ i (hi : i < w.length), w[i]'hi = z2 → M + 1 + (k + 1) ≤ i) →
      z1 ∈ ctx.1 ∧ z2 ∈ ctx.2 := by
    intro z1 z2 hz1 hz2 hloc1 hloc2
    have hnb1 : ¬ (z1 ∈ ctx.1 ∧ z2 ∈ ctx.1) := by
      rintro ⟨h1, h2⟩
      obtain ⟨i1, hi1, hi1Eq⟩ := List.mem_iff_getElem.mp h1
      obtain ⟨i2, hi2, hi2Eq⟩ := List.mem_iff_getElem.mp h2
      have hlt1 : x1.length + i1 < w.length := by rw [hwx]; simp only [List.length_append]; omega
      have hlt2 : x1.length + i2 < w.length := by rw [hwx]; simp only [List.length_append]; omega
      have hw1 : w[x1.length + i1]'hlt1 = z1 := by
        have hg := congrArg (fun l ↦ l[x1.length + i1]?) hwx1
        rw [List.getElem?_eq_getElem hlt1, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hi1, List.getElem?_eq_getElem hi1,
          Option.some.injEq] at hg
        exact hg.trans hi1Eq
      have hw2 : w[x1.length + i2]'hlt2 = z2 := by
        have hg := congrArg (fun l ↦ l[x1.length + i2]?) hwx1
        rw [List.getElem?_eq_getElem hlt2, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hi2, List.getElem?_eq_getElem hi2,
          Option.some.injEq] at hg
        exact hg.trans hi2Eq
      have := hloc1 _ hlt1 hw1
      have := hloc2 _ hlt2 hw2
      have ha_idx : M + 1 - x1.length < ctx.1.length := by omega
      have hltw : M + 1 < w.length := by
        simp only [w, List.length_append, List.length_singleton, wordPow_singleton,
          List.length_replicate]; omega
      have hwa : w[M + 1]'hltw = a := by rw [hw_get]; split_ifs <;> first | rfl | omega
      have hg := congrArg (fun l ↦ l[M + 1]?) hwx1
      rw [List.getElem?_eq_getElem hltw, hwa,
        List.getElem?_append_right (by omega : x1.length ≤ M + 1),
        List.getElem?_append_left ha_idx, List.getElem?_eq_getElem ha_idx, Option.some.injEq] at hg
      exact ha_not_ctx1 (hg ▸ List.getElem_mem ha_idx)
    have hnb2 : ¬ (z1 ∈ ctx.2 ∧ z2 ∈ ctx.2) := by
      rintro ⟨h1, h2⟩
      obtain ⟨i1, hi1, hi1Eq⟩ := List.mem_iff_getElem.mp h1
      obtain ⟨i2, hi2, hi2Eq⟩ := List.mem_iff_getElem.mp h2
      let off := (x1 ++ ctx.1 ++ x2).length
      have hlt1 : off + i1 < w.length := by rw [hwx]; simp only [off, List.length_append]; omega
      have hlt2 : off + i2 < w.length := by rw [hwx]; simp only [off, List.length_append]; omega
      have hw1 : w[off + i1]'hlt1 = z1 := by
        have hg := congrArg (fun l ↦ l[off + i1]?) hwx2
        rw [List.getElem?_eq_getElem hlt1, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hi1, List.getElem?_eq_getElem hi1,
          Option.some.injEq] at hg
        exact hg.trans hi1Eq
      have hw2 : w[off + i2]'hlt2 = z2 := by
        have hg := congrArg (fun l ↦ l[off + i2]?) hwx2
        rw [List.getElem?_eq_getElem hlt2, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hi2, List.getElem?_eq_getElem hi2,
          Option.some.injEq] at hg
        exact hg.trans hi2Eq
      have := hloc1 _ hlt1 hw1
      have := hloc2 _ hlt2 hw2
      have ha_idx : M + 1 - off < ctx.2.length := by omega
      have hltw : M + 1 < w.length := by
        simp only [w, List.length_append, List.length_singleton, wordPow_singleton,
          List.length_replicate]; omega
      have hwa : w[M + 1]'hltw = a := by rw [hw_get]; split_ifs <;> first | rfl | omega
      have hg := congrArg (fun l ↦ l[M + 1]?) hwx2
      rw [List.getElem?_eq_getElem hltw, hwa,
        List.getElem?_append_right (by omega : off ≤ M + 1),
        List.getElem?_append_left ha_idx, List.getElem?_eq_getElem ha_idx, Option.some.injEq] at hg
      exact ha_not_ctx2 (hg ▸ List.getElem_mem ha_idx)
    rcases List.mem_append.mp hz1 with h1 | h1
    · rcases List.mem_append.mp hz2 with h2 | h2
      · exact False.elim (hnb1 ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
    · rcases List.mem_append.mp hz2 with h2 | h2
      · obtain ⟨i2, hi2, hi2Eq⟩ := List.mem_iff_getElem.mp h2
        obtain ⟨i1, hi1, hi1Eq⟩ := List.mem_iff_getElem.mp h1
        have hlt2 : x1.length + i2 < w.length := by rw [hwx]; simp only [List.length_append]; omega
        let off := (x1 ++ ctx.1 ++ x2).length
        have hlt1 : off + i1 < w.length := by rw [hwx]; simp only [off, List.length_append]; omega
        have hw2 : w[x1.length + i2]'hlt2 = z2 := by
          have hg := congrArg (fun l ↦ l[x1.length + i2]?) hwx1
          rw [List.getElem?_eq_getElem hlt2, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left hi2, List.getElem?_eq_getElem hi2,
            Option.some.injEq] at hg
          exact hg.trans hi2Eq
        have hw1 : w[off + i1]'hlt1 = z1 := by
          have hg := congrArg (fun l ↦ l[off + i1]?) hwx2
          rw [List.getElem?_eq_getElem hlt1, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left hi1, List.getElem?_eq_getElem hi1,
            Option.some.injEq] at hg
          exact hg.trans hi1Eq
        have := hloc1 _ hlt1 hw1
        have := hloc2 _ hlt2 hw2
        simp only [off, List.length_append] at *
        omega
      · exact False.elim (hnb2 ⟨h1, h2⟩)
  by_cases hc_in : c ∈ ctx.1 ++ ctx.2
  · -- Case 1: `c` (hence `d`) is inserted ⇒ `x2 = wordPow [a] (k + 1)`
    have hcx0 : x.count c = 0 := by
      have h1 := List.count_pos_iff.mpr hc_in
      rw [List.count_append] at h1
      have := hcnt_split c; omega
    have hd_in : d ∈ ctx.1 ++ ctx.2 := List.count_pos_iff.mp (by
      rw [List.count_append]; have := hcnt_split d; omega)
    have hloc_c : ∀ i (hi : i < w.length), w[i]'hi = c → i ≤ M := fun i hi hwi ↦ by
      rw [hw_get] at hwi
      split_ifs at hwi
      · omega
      · omega
      · exact False.elim (hac hwi)
      · exact False.elim (hcd hwi.symm)
      · exact False.elim (hcf hwi.symm)
    have hloc_d : ∀ i (hi : i < w.length), w[i]'hi = d → M + 1 + (k + 1) ≤ i := fun i hi hwi ↦ by
      rw [hw_get] at hwi
      split_ifs at hwi
      · exact False.elim (hde hwi.symm)
      · exact False.elim (hcd hwi)
      · exact False.elim (had hwi)
      · omega
      · omega
    obtain ⟨hc1, hd2⟩ := hsep_ctx c d hc_in hd_in hloc_c hloc_d
    have h1le : (x1 ++ ctx.1).length ≤ M + 1 := hctx1_before_a c hc1 hloc_c
    have h2ge : M + 1 + (k + 1) ≤ (x1 ++ ctx.1 ++ x2).length := hctx2_after_a d hd2 hloc_d
    -- Moreover `c` is at index `M`, so `(x1 ++ ctx.1).length ≥ M + 1`, and `d` is at `M+1+(k+1)`,
    -- so `(x1 ++ ctx.1 ++ x2).length ≤ M + 1 + (k + 1)`!
    have h1ge : M + 1 ≤ (x1 ++ ctx.1).length := by
      obtain ⟨ic, hic, hicEq⟩ := List.mem_iff_getElem.mp hc1
      have hltc : x1.length + ic < w.length := by rw [hwx]; simp only [List.length_append]; omega
      have hwc : w[x1.length + ic]'hltc = c := by
        have hg := congrArg (fun l ↦ l[x1.length + ic]?) hwx1
        rw [List.getElem?_eq_getElem hltc, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hic, List.getElem?_eq_getElem hic,
          Option.some.injEq] at hg
        exact hg.trans hicEq
      rw [hw_get] at hwc
      have heqM : x1.length + ic = M := by
        split_ifs at hwc <;> first
          | omega
          | exact False.elim (hce hwc.symm)
          | exact False.elim (hac hwc)
          | exact False.elim (hcd hwc.symm)
          | exact False.elim (hcf hwc.symm)
      simp only [List.length_append]; omega
    have h2le : (x1 ++ ctx.1 ++ x2).length ≤ M + 1 + (k + 1) := by
      obtain ⟨id', hid, hidEq⟩ := List.mem_iff_getElem.mp hd2
      let off := (x1 ++ ctx.1 ++ x2).length
      have hltd : off + id' < w.length := by rw [hwx]; simp only [off, List.length_append]; omega
      have hwd : w[off + id']'hltd = d := by
        have hg := congrArg (fun l ↦ l[off + id']?) hwx2
        rw [List.getElem?_eq_getElem hltd, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hid, List.getElem?_eq_getElem hid,
          Option.some.injEq] at hg
        exact hg.trans hidEq
      rw [hw_get] at hwd
      have heqD : off + id' = M + 1 + (k + 1) := by
        split_ifs at hwd
        · exact False.elim (hde hwd.symm)
        · exact False.elim (hcd hwd)
        · exact False.elim (had hwd)
        · omega
        · exact False.elim (hdf hwd.symm)
      omega
    have hx2_eq : x2 = wordPow [a] (k + 1) := by
      have hlen2 : x2.length = k + 1 := by
        simp only [List.length_append] at h1le h1ge h2le h2ge; omega
      apply List.ext_getElem
      · simp [wordPow_singleton, hlen2]
      · intro i hi1 _
        have hM1 : (x1 ++ ctx.1).length = M + 1 := by omega
        have hltw : (x1 ++ ctx.1).length + i < w.length := by
          simp only [w, List.length_append, List.length_singleton, wordPow_singleton,
            List.length_replicate] at hM1 ⊢; omega
        have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1).length + i]?) hwxx2
        rw [List.getElem?_eq_getElem hltw,
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_append_left hi1, List.getElem?_eq_getElem hi1, Option.some.injEq] at hg
        rw [← hg, hw_get]
        simp only [wordPow_singleton, List.getElem_replicate]
        split_ifs <;> first | rfl | omega
    -- In `SLT (k + 1)`, `a^{k+1} ∈ p.selection` forces `a^{k+2} ∈ p.selection`!
    rw [hSEq, hx2_eq, mem_sltLanguage_of_ge (by simp [wordPow_singleton])] at hx2S
    have hy2S : wordPow [a] (k + 2) ∈ p.selection := by
      rw [hSEq, mem_sltLanguage_of_ge (by simp [wordPow_singleton])]
      refine ⟨?_, fun j hj1 hj2 ↦ by simp [wordPow_singleton] at hj2; omega, ?_⟩
      · have hB := hx2S.1
        simp only [wordPow_singleton, List.take_replicate, min_self] at hB ⊢
        simpa [show min (k + 1) (k + 2) = k + 1 by omega] using hB
      · have hE := hx2S.2.2
        simp only [wordPow_singleton, List.length_replicate, Nat.sub_self,
          List.drop_replicate] at hE ⊢
        simpa [show k + 2 - (k + 2 - (k + 1)) = k + 1 by omega] using hE
    -- Apply `(p, ctx)` to `a^{k+2}` inside `ax2`!
    let bad := (wordPow [e] (k + 1) ++ [c]) ++ ctx.1 ++ wordPow [a] (k + 2) ++ ctx.2 ++
      ([d] ++ wordPow [f] (k + 1))
    have hbadG : bad ∈ intLanguage G := by
      rw [← hEq]
      exact intStep_mem_intLanguage hax2G' (intStep_iff.mpr ⟨wordPow [e] (k + 1) ++ [c],
        wordPow [a] (k + 2), [d] ++ wordPow [f] (k + 1), by simp [ax2, List.append_assoc],
        p, hp, hy2S, ctx, hctx, rfl⟩)
    have hbadEq := (hInv bad hbadG).2.2.2 ((wordPow [e] (k + 1) ++ [c]) ++ ctx.1)
      (ctx.2 ++ ([d] ++ wordPow [f] (k + 1))) (by simp [bad, List.append_assoc])
    have hlen := congrArg List.length hbadEq
    simp only [bad, ax2, List.length_append, List.length_singleton, wordPow_singleton,
      List.length_replicate] at hlen
    omega
  · -- Case 2: `c, d ∉ ctx.1 ++ ctx.2`, so `e, f ∈ ctx.1 ++ ctx.2` and `x2 = e^p c a^{k+1} d f^q`
    have hc1n : c ∉ ctx.1 := fun h ↦ hc_in (List.mem_append_left _ h)
    have hc2n : c ∉ ctx.2 := fun h ↦ hc_in (List.mem_append_right _ h)
    have hcx1 : x.count c = 1 := by
      have := hcnt_split c
      rw [List.count_eq_zero.mpr hc1n, List.count_eq_zero.mpr hc2n] at this; omega
    have hd1n : d ∉ ctx.1 := List.count_eq_zero.mp (by have := hcnt_split d; omega)
    have hd2n : d ∉ ctx.2 := List.count_eq_zero.mp (by have := hcnt_split d; omega)
    -- Every letter of `w` is in `{a, c, d, e, f}`, so `ctx.1 ++ ctx.2` contains `e` or `f`
    have hw_mem : ∀ z ∈ w, z = a ∨ z = c ∨ z = d ∨ z = e ∨ z = f := fun z hz ↦ by
      simp only [w, List.mem_append, List.mem_singleton, wordPow_singleton,
        List.mem_replicate] at hz
      rcases hz with ((((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) <;> simp
    have hef_in : e ∈ ctx.1 ++ ctx.2 ∧ f ∈ ctx.1 ++ ctx.2 := by
      have hne : ctx.1 ++ ctx.2 ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hne
      have hzw : z ∈ w := by
        rw [hwx]
        rcases List.mem_append.mp hz with h | h <;> simp [h]
      rcases hw_mem z hzw with hzEq | hzEq | hzEq | hzEq | hzEq
      · subst hzEq
        rcases List.mem_append.mp hz with h | h
        · exact False.elim (ha_not_ctx1 h)
        · exact False.elim (ha_not_ctx2 h)
      · subst hzEq; exact False.elim (hc_in hz)
      · subst hzEq
        rcases List.mem_append.mp hz with h | h
        · exact False.elim (hd1n h)
        · exact False.elim (hd2n h)
      · rw [hzEq] at hz
        exact ⟨hz, List.count_pos_iff.mp (by
          have h1 := List.count_pos_iff.mpr hz
          rw [List.count_append] at h1 ⊢
          have := hcnt_split e; have := hcnt_split f; omega)⟩
      · rw [hzEq] at hz
        exact ⟨List.count_pos_iff.mp (by
          have h1 := List.count_pos_iff.mpr hz
          rw [List.count_append] at h1 ⊢
          have := hcnt_split e; have := hcnt_split f; omega), hz⟩
    have hloc_e : ∀ i (hi : i < w.length), w[i]'hi = e → i ≤ M := fun i hi hwi ↦ by
      rw [hw_get] at hwi
      split_ifs at hwi
      · omega
      · omega
      · exact False.elim (hae hwi)
      · exact False.elim (hde hwi)
      · exact False.elim (hef hwi.symm)
    have hloc_f : ∀ i (hi : i < w.length), w[i]'hi = f → M + 1 + (k + 1) ≤ i := fun i hi hwi ↦ by
      rw [hw_get] at hwi
      split_ifs at hwi
      · exact False.elim (hef hwi)
      · exact False.elim (hcf hwi)
      · exact False.elim (haf hwi)
      · omega
      · omega
    obtain ⟨he1, hf2⟩ := hsep_ctx e f hef_in.1 hef_in.2 hloc_e hloc_f
    -- Moreover `c` at index `M` is not in `ctx.1`, and `d` at `M+1+(k+1)` is not in `ctx.2`,
    -- so `(x1 ++ ctx.1).length ≤ M` and `M + 1 + (k + 1) + 1 ≤ (x1 ++ ctx.1 ++ x2).length`!
    have h1le : (x1 ++ ctx.1).length ≤ M := by
      have h1le1 := hctx1_before_a e he1 hloc_e
      by_contra hgtM
      have hEq1 : (x1 ++ ctx.1).length = M + 1 := by omega
      have hc_idx : M - x1.length < ctx.1.length := by
        obtain ⟨ie, hie, hieEq⟩ := List.mem_iff_getElem.mp he1
        have hlte : x1.length + ie < w.length := by rw [hwx]; simp only [List.length_append]; omega
        have hwe : w[x1.length + ie]'hlte = e := by
          have hg := congrArg (fun l ↦ l[x1.length + ie]?) hwx1
          rw [List.getElem?_eq_getElem hlte, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left hie, List.getElem?_eq_getElem hie,
            Option.some.injEq] at hg
          exact hg.trans hieEq
        have := hloc_e _ hlte hwe
        simp only [List.length_append] at hEq1; omega
      have hltM : M < w.length := by
        simp only [w, List.length_append, List.length_singleton, wordPow_singleton,
          List.length_replicate]; omega
      have hwc : w[M]'hltM = c := by rw [hw_get]; simp
      have hg := congrArg (fun l ↦ l[M]?) hwx1
      rw [List.getElem?_eq_getElem hltM, hwc,
        List.getElem?_append_right (by simp only [List.length_append] at hEq1; omega),
        List.getElem?_append_left hc_idx, List.getElem?_eq_getElem hc_idx, Option.some.injEq] at hg
      exact hc1n (hg ▸ List.getElem_mem hc_idx)
    have h2ge : M + 1 + (k + 1) + 1 ≤ (x1 ++ ctx.1 ++ x2).length := by
      have h2ge0 := hctx2_after_a f hf2 hloc_f
      by_contra hltD
      have hEq2 : (x1 ++ ctx.1 ++ x2).length = M + 1 + (k + 1) := by omega
      have hd_idx : 0 < ctx.2.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem hf2)
      have hltD' : M + 1 + (k + 1) < w.length := by
        simp only [w, List.length_append, List.length_singleton, wordPow_singleton,
          List.length_replicate]; omega
      have hwd : w[M + 1 + (k + 1)]'hltD' = d := by
        rw [hw_get]; split_ifs <;> first | rfl | omega
      have hg := congrArg (fun l ↦ l[M + 1 + (k + 1)]?) hwx2
      rw [List.getElem?_eq_getElem hltD', hwd, ← hEq2,
        List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_append_left hd_idx, List.getElem?_eq_getElem hd_idx, Option.some.injEq] at hg
      exact hd2n (hg ▸ List.getElem_mem hd_idx)
    let pLen : ℕ := M - (x1 ++ ctx.1).length
    let qLen : ℕ := (x1 ++ ctx.1 ++ x2).length - (M + 1 + (k + 1) + 1)
    have hx2_eq : x2 =
      wordPow [e] pLen ++ [c] ++ wordPow [a] (k + 1) ++ [d] ++ wordPow [f] qLen := by
      have hlen2 : x2.length = pLen + 1 + (k + 1) + 1 + qLen := by
        simp only [pLen, qLen, List.length_append] at h1le h2ge ⊢; omega
      apply List.ext_getElem
      · simp [wordPow_singleton, hlen2]; omega
      · intro i hi1 _
        have hltw : (x1 ++ ctx.1).length + i < w.length := by
          rw [hwx]; simp only [List.length_append]; omega
        have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1).length + i]?) hwxx2
        rw [List.getElem?_eq_getElem hltw,
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_append_left hi1, List.getElem?_eq_getElem hi1, Option.some.injEq] at hg
        rw [← hg, hw_get]
        have hMp : (x1 ++ ctx.1).length + pLen = M := by simp only [pLen]; omega
        simp only [wordPow_singleton]
        by_cases h1 : i < pLen
        · have hL1 : (x1 ++ ctx.1).length + i < M := by omega
          rw [List.getElem_append_left (by
                simp only [List.length_append, List.length_singleton,
                  List.length_replicate]; omega),
            List.getElem_append_left (by
                simp only [List.length_append, List.length_singleton,
                  List.length_replicate]; omega),
            List.getElem_append_left (by
                simp only [List.length_append, List.length_singleton,
                  List.length_replicate]; omega),
            List.getElem_append_left (by simp only [List.length_replicate]; omega),
            List.getElem_replicate]
          simp only [hL1, ↓reduceIte]
        · by_cases h2 : i = pLen
          · have hL1 : ¬ (x1 ++ ctx.1).length + i < M := by omega
            have hL2 : (x1 ++ ctx.1).length + i = M := by omega
            rw [List.getElem_append_left (by
                  simp only [List.length_append, List.length_singleton,
                    List.length_replicate]; omega),
              List.getElem_append_left (by
                  simp only [List.length_append, List.length_singleton,
                    List.length_replicate]; omega),
              List.getElem_append_left (by
                  simp only [List.length_append, List.length_singleton,
                    List.length_replicate]; omega),
              List.getElem_append_right (by simp only [List.length_replicate]; omega),
              List.getElem_singleton]
            simp only [hL1, ↓reduceIte]
            simp only [hL2, ↓reduceIte]
          · by_cases h3 : i < pLen + 1 + (k + 1)
            · have hL1 : ¬ (x1 ++ ctx.1).length + i < M := by omega
              have hL2 : (x1 ++ ctx.1).length + i ≠ M := by omega
              have hL3 : (x1 ++ ctx.1).length + i < M + 1 + (k + 1) := by omega
              rw [List.getElem_append_left (by
                    simp only [List.length_append, List.length_singleton,
                      List.length_replicate]; omega),
                List.getElem_append_left (by
                    simp only [List.length_append, List.length_singleton,
                      List.length_replicate]; omega),
                List.getElem_append_right (by
                    simp only [List.length_append, List.length_singleton,
                      List.length_replicate]; omega),
                List.getElem_replicate]
              simp only [hL1, hL2, hL3, ↓reduceIte]
            · by_cases h4 : i = pLen + 1 + (k + 1)
              · have hL1 : ¬ (x1 ++ ctx.1).length + i < M := by omega
                have hL2 : (x1 ++ ctx.1).length + i ≠ M := by omega
                have hL3 : ¬ (x1 ++ ctx.1).length + i < M + 1 + (k + 1) := by omega
                have hL4 : (x1 ++ ctx.1).length + i = M + 1 + (k + 1) := by omega
                rw [List.getElem_append_left (by
                      simp only [List.length_append, List.length_singleton,
                        List.length_replicate]; omega),
                  List.getElem_append_right (by
                      simp only [List.length_append, List.length_singleton,
                        List.length_replicate]; omega),
                  List.getElem_singleton]
                simp only [hL1, hL2, hL3, ↓reduceIte]
                simp only [hL4, ↓reduceIte]
              · have hL1 : ¬ (x1 ++ ctx.1).length + i < M := by omega
                have hL2 : (x1 ++ ctx.1).length + i ≠ M := by omega
                have hL3 : ¬ (x1 ++ ctx.1).length + i < M + 1 + (k + 1) := by omega
                have hL4 : (x1 ++ ctx.1).length + i ≠ M + 1 + (k + 1) := by omega
                rw [List.getElem_append_right (by
                      simp only [List.length_append, List.length_singleton,
                        List.length_replicate]; omega),
                  List.getElem_replicate]
                simp only [hL1, hL2, hL3, hL4, ↓reduceIte]
    rw [hSEq, hx2_eq] at hx2S
    let p' := min (k + 1) pLen
    let q' := min (k + 1) qLen
    let y2 := wordPow [e] p' ++ [c] ++ wordPow [a] (k + 2) ++ [d] ++ wordPow [f] q'
    have hy2S : y2 ∈ p.selection := by
      rw [hSEq]; exact slt_succ_pump_mid_a hk hx2S
    have hax2_split : ax2 = wordPow [e] (k + 1 - p') ++ y2 ++ wordPow [f] (k + 1 - q') := by
      have hE : wordPow [e] (k + 1 - p') ++ wordPow [e] p' = wordPow [e] (k + 1) := by
        rw [← wordPow_add]; congr 1; simp only [p']; omega
      have hF : wordPow [f] q' ++ wordPow [f] (k + 1 - q') = wordPow [f] (k + 1) := by
        rw [← wordPow_add]; congr 1; simp only [q']; omega
      simp only [ax2, y2]
      calc wordPow [e] (k + 1) ++ [c] ++ wordPow [a] (k + 2) ++ [d] ++ wordPow [f] (k + 1)
          = (wordPow [e] (k + 1 - p') ++ wordPow [e] p') ++ [c] ++ wordPow [a] (k + 2) ++ [d] ++
              (wordPow [f] q' ++ wordPow [f] (k + 1 - q')) := by rw [hE, hF]
        _ = wordPow [e] (k + 1 - p') ++
              (wordPow [e] p' ++ [c] ++ wordPow [a] (k + 2) ++ [d] ++ wordPow [f] q') ++
              wordPow [f] (k + 1 - q') := by simp [List.append_assoc]
    let bad := wordPow [e] (k + 1 - p') ++ ctx.1 ++ y2 ++ ctx.2 ++ wordPow [f] (k + 1 - q')
    have hbadG : bad ∈ intLanguage G := by
      rw [← hEq]
      exact intStep_mem_intLanguage hax2G' (intStep_iff.mpr ⟨wordPow [e] (k + 1 - p'), y2,
        wordPow [f] (k + 1 - q'), hax2_split, p, hp, hy2S, ctx, hctx, rfl⟩)
    have hbadEq := (hInv bad hbadG).2.2.2
      (wordPow [e] (k + 1 - p') ++ ctx.1 ++ wordPow [e] p' ++ [c])
      ([d] ++ wordPow [f] q' ++ ctx.2 ++ wordPow [f] (k + 1 - q'))
      (by simp [bad, y2, List.append_assoc])
    have hlen := congrArg List.length hbadEq
    have hlen2 := congrArg List.length hax2_split
    simp only [bad, List.length_append] at hlen hlen2
    omega

end Papers.arxiv_2208_14725
