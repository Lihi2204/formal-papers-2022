module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis,
   "Constructive Combinatorics of Dickson's Lemma", arXiv:2204.11298 (v1),
   https://arxiv.org/abs/2204.11298v1. Original paper copyright (c) 2022 Iosif Petrakis,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Tactic.TFAE
public import Papers.arxiv_2204_11298.Defs

/-!
# Infinite Cases of Dickson's Lemma and Constructive Reverse Mathematics

This module formalizes Section 4 of Iosif Petrakis, *Constructive Combinatorics of Dickson's Lemma*
(`arXiv:2204.11298v1`), proving the equivalences among the infinite (`\mathrm{DL}(k, \infty)`) and
unbounded (`\mathrm{DL}(k, U)`) forms of Dickson's lemma, their constructive reverse-mathematical
equivalence with the limited principle of omniscience (`\mathrm{LPO}`) via Ratiu's question and
bounded peak descent, their equivalence with Stolzenberg's binary pigeonhole principle
(`\mathrm{PH}(2, \mathbb{N}, \mathbb{N})`), and choice-free `Type`-valued reductions between
`Papers.arxiv_2204_11298.InfiniteGoodSubseq` and `Papers.arxiv_2204_11298.OmniscienceDecider`.

## Main declarations

- `Papers.arxiv_2204_11298.dicksonInfinite_iff_succ`,
  `Papers.arxiv_2204_11298.dicksonInfinite_tfae`,
  `Papers.arxiv_2204_11298.dicksonInfinite_one_iff_dicksonInfinite`,
  `Papers.arxiv_2204_11298.dicksonInfinite_one_iff_dicksonUnbounded_one`,
  `Papers.arxiv_2204_11298.dicksonUnbounded_one_iff_dicksonUnbounded`.
- `Papers.arxiv_2204_11298.limitedPrincipleOfOmniscience_of_dicksonInfinite_one`,
  `Papers.arxiv_2204_11298.limitedPrincipleOfOmniscience_of_dicksonUnbounded`.
- `Papers.arxiv_2204_11298.forall_or_exists_not_of_lpo`,
  `Papers.arxiv_2204_11298.isPeak_or_exists_ge_of_lpo`,
  `Papers.arxiv_2204_11298.dicksonInfinite_one_of_lpo`,
  `Papers.arxiv_2204_11298.dicksonInfinite_one_iff_lpo`.
- `Papers.arxiv_2204_11298.pigeonholeInfSeqInf_two_of_dicksonInfinite_one`,
  `Papers.arxiv_2204_11298.pigeonholeNatInf_two_of_dicksonInfinite_one`,
  `Papers.arxiv_2204_11298.dicksonInfinite_one_iff_pigeonholeNatInf_two`.
- `Papers.arxiv_2204_11298.omniscienceDeciderOfInfiniteGoodSubseq`,
  `Papers.arxiv_2204_11298.infiniteGoodSubseqOfOmniscienceDecider`.

## Source correspondence

- `\label{sec: inf}` (`main.tex`, lines 1261–1465):
  `Papers.arxiv_2204_11298.dicksonInfinite_iff_lpo`,
  `Papers.arxiv_2204_11298.dicksonUnbounded_iff_lpo`.
- `\label{prp: infinity}` (`main.tex`, lines 1271–1308):
  `Papers.arxiv_2204_11298.dicksonInfinite_one_iff_dicksonInfinite`,
  `Papers.arxiv_2204_11298.dicksonInfinite_one_iff_dicksonUnbounded_one`,
  `Papers.arxiv_2204_11298.dicksonUnbounded_one_iff_dicksonUnbounded`,
  `Papers.arxiv_2204_11298.dicksonInfinite_tfae`.
- `\label{prp: DL(1, S) implies LPO}` (`main.tex`, lines 1322–1354):
  `Papers.arxiv_2204_11298.limitedPrincipleOfOmniscience_of_dicksonInfinite_one`,
  `Papers.arxiv_2204_11298.limitedPrincipleOfOmniscience_of_dicksonUnbounded`.
- `\label{prp: LPO implies PEM}` (`main.tex`, lines 1362–1373):
  `Papers.arxiv_2204_11298.forall_or_exists_not_of_lpo`.
- `\label{prp: LPO implies DL(1, S)}` (`main.tex`, lines 1382–1395):
  `Papers.arxiv_2204_11298.isPeak_or_exists_ge_of_lpo`.
- `\label{prp: LPO implies DL(1, S)}` (`main.tex`, lines 1398–1427):
  `Papers.arxiv_2204_11298.dicksonInfinite_one_of_lpo`,
  `Papers.arxiv_2204_11298.dicksonInfinite_one_iff_lpo`.
- `\label{prp: DL implies SP}` (`main.tex`, lines 1453–1464):
  `Papers.arxiv_2204_11298.pigeonholeInfSeqInf_two_of_dicksonInfinite_one`,
  `Papers.arxiv_2204_11298.pigeonholeNatInf_two_of_dicksonInfinite_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_11298

section EquivalenceOfInfiniteForms

/-- Downward monotonicity of `DicksonInfinite` in the number of sequences `k`. -/
theorem dicksonInfinite_anti {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : DicksonInfinite k₂) :
    DicksonInfinite k₁ := by
  rw [dicksonInfinite_iff_forall_le] at h ⊢
  intro α
  obtain ⟨idx, hmono, hle⟩ := h (fun m n ↦ if hm : m.1 < k₁ then α ⟨m.1, hm⟩ n else 0)
  refine ⟨idx, hmono, fun r s hrs m ↦ ?_⟩
  have hm := hle r s hrs ⟨m.1, Nat.lt_of_lt_of_le m.2 hk⟩
  dsimp only at hm
  rwa [dite_eq_left m.2, dite_eq_left m.2] at hm

/-- Inductive step combining `DicksonInfinite 1` with `DicksonInfinite k` to get `k + 1`. -/
theorem dicksonInfinite_succ_of_dicksonInfinite_one (h₁ : DicksonInfinite 1) {k : ℕ}
    (hk : DicksonInfinite k) : DicksonInfinite (k + 1) := by
  rw [dicksonInfinite_iff_forall_le] at h₁ hk ⊢
  intro α
  obtain ⟨idx₁, hmono₁, hle₁⟩ := hk (fun m : Fin k ↦ α m.castSucc)
  obtain ⟨idx₂, hmono₂, hle₂⟩ := h₁ (fun _ r ↦ α (Fin.last k) (idx₁ r))
  refine ⟨idx₁ ∘ idx₂, hmono₁.comp hmono₂, fun r s hrs ↦ Fin.lastCases (hle₂ r s hrs 0) ?_⟩
  exact fun m' ↦ hle₁ (idx₂ r) (idx₂ s) (hmono₂.monotone hrs) m'

/-- For `1 ≤ k`, `DicksonInfinite k` is equivalent to `DicksonInfinite (k + 1)`. -/
theorem dicksonInfinite_iff_succ {k : ℕ} (hk : 1 ≤ k) :
    DicksonInfinite k ↔ DicksonInfinite (k + 1) :=
  ⟨fun h ↦ dicksonInfinite_succ_of_dicksonInfinite_one (dicksonInfinite_anti hk h) h,
    dicksonInfinite_anti (Nat.le_succ k)⟩

/-- `DicksonInfinite 1` implies `DicksonInfinite k` for every `k : ℕ`. -/
theorem dicksonInfinite_of_dicksonInfinite_one (h₁ : DicksonInfinite 1) :
    ∀ k : ℕ, DicksonInfinite k
  | 0 => dicksonInfinite_iff_forall_le.mpr fun _ ↦ ⟨id, strictMono_id, fun _ _ _ m ↦ Fin.elim0 m⟩
  | k + 1 =>
    dicksonInfinite_succ_of_dicksonInfinite_one h₁ (dicksonInfinite_of_dicksonInfinite_one h₁ k)

/-- For `1 ≤ k`, `\mathrm{DL}(1, \infty)` is equivalent to `\mathrm{DL}(k, \infty)`. -/
theorem dicksonInfinite_one_iff_dicksonInfinite {k : ℕ} (hk : 1 ≤ k) :
    DicksonInfinite 1 ↔ DicksonInfinite k :=
  ⟨fun h₁ ↦ dicksonInfinite_of_dicksonInfinite_one h₁ k, dicksonInfinite_anti hk⟩

/-- Every unbounded subset `U : Set ℕ` contains a strictly monotone sequence `s : ℕ → ℕ`. -/
theorem exists_strictMono_mem_of_isUnboundedNatSet {U : Set ℕ} (hU : IsUnboundedNatSet U) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ n : ℕ, s n ∈ U := by
  have hunb : ∀ n : ℕ, ∃ m : ℕ, n < m ∧ m ∈ U := isUnboundedNatSet_iff.mp hU
  let step : ℕ → ℕ := fun n ↦ Classical.choose (hunb n)
  let s : ℕ → ℕ := fun n ↦ Nat.rec (step 0) (fun _ cur ↦ step cur) n
  refine ⟨s, strictMono_nat_of_lt_succ fun n ↦ (Classical.choose_spec (hunb (s n))).1, fun n ↦ ?_⟩
  induction n with
  | zero => exact (Classical.choose_spec (hunb 0)).2
  | succ n _ => exact (Classical.choose_spec (hunb (s n))).2

/-- Equivalence between `\mathrm{DL}(k, \infty)` and `\mathrm{DL}(k, U)` for every `k : ℕ`. -/
theorem dicksonInfinite_iff_dicksonUnbounded (k : ℕ) :
    DicksonInfinite k ↔ DicksonUnbounded k := by
  constructor
  · intro hInf
    rw [dicksonUnbounded_iff]
    intro U hU α
    obtain ⟨s, hs_mono, hs_mem⟩ := exists_strictMono_mem_of_isUnboundedNatSet hU
    obtain ⟨idx, hidx_mono, hgood⟩ :=
      dicksonInfinite_iff_forall_le.mp hInf (fun m n ↦ α m ⟨s n, hs_mem n⟩)
    have hcomp_mono : StrictMono (s ∘ idx) := hs_mono.comp hidx_mono
    refine ⟨Set.range (s ∘ idx), fun _ ⟨n, hn⟩ ↦ hn ▸ hs_mem (idx n),
      strictMono_isUnboundedNatSet_range hcomp_mono, ?_⟩
    rintro _ ⟨r, rfl⟩ _ ⟨t, rfl⟩ hlt m
    exact hgood r t (Nat.le_of_lt (hcomp_mono.lt_iff_lt.mp hlt)) m
  · intro hUnb
    rw [dicksonInfinite_iff]
    intro α
    obtain ⟨M, _, hMunb, hMgood⟩ :=
      dicksonUnbounded_iff_nat.mp hUnb Set.univ isUnboundedNatSet_univ α
    obtain ⟨s, hs_mono, hs_mem⟩ := exists_strictMono_mem_of_isUnboundedNatSet hMunb
    exact ⟨s, hs_mono, IsGoodOn.mono (fun _ ⟨n, hn⟩ ↦ hn ▸ hs_mem n) hMgood⟩

/-- `\mathrm{DL}(1, \infty)` is equivalent to `\mathrm{DL}(1, U)`. -/
theorem dicksonInfinite_one_iff_dicksonUnbounded_one :
    DicksonInfinite 1 ↔ DicksonUnbounded 1 :=
  dicksonInfinite_iff_dicksonUnbounded 1

/-- Downward monotonicity of `DicksonUnbounded` in the number of sequences `k`. -/
theorem dicksonUnbounded_anti {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : DicksonUnbounded k₂) :
    DicksonUnbounded k₁ := by
  rw [dicksonUnbounded_iff] at h ⊢
  intro U hU α
  obtain ⟨I, hIU, hIunb, hgood⟩ :=
    h U hU (fun m u ↦ if hm : m.1 < k₁ then α ⟨m.1, hm⟩ u else 0)
  refine ⟨I, hIU, hIunb, fun i hi j hj hij m ↦ ?_⟩
  have hm := hgood i hi j hj hij ⟨m.1, Nat.lt_of_lt_of_le m.2 hk⟩
  dsimp only at hm
  rwa [dite_eq_left m.2, dite_eq_left m.2] at hm

/-- Direct subdomain inductive step combining `DicksonUnbounded 1` with `DicksonUnbounded k`. -/
theorem dicksonUnbounded_succ_of_dicksonUnbounded_one (h₁ : DicksonUnbounded 1) {k : ℕ}
    (hk : DicksonUnbounded k) : DicksonUnbounded (k + 1) := by
  rw [dicksonUnbounded_iff] at h₁ hk ⊢
  intro U hU α
  obtain ⟨I₁, hI₁U, hI₁unb, hgood₁⟩ := hk U hU (fun m : Fin k ↦ α m.castSucc)
  obtain ⟨I₂, hI₂I₁, hI₂unb, hgood₂⟩ :=
    h₁ I₁ hI₁unb (fun _ (x : I₁) ↦ α (Fin.last k) ⟨x.1, hI₁U x.2⟩)
  refine ⟨I₂, Set.Subset.trans hI₂I₁ hI₁U, hI₂unb,
    fun i hi j hj hij ↦ Fin.lastCases (hgood₂ i hi j hj hij 0) ?_⟩
  exact fun m' ↦ hgood₁ i (hI₂I₁ hi) j (hI₂I₁ hj) hij m'

/-- `DicksonUnbounded 1` implies `DicksonUnbounded k` for every `k : ℕ`. -/
theorem dicksonUnbounded_of_dicksonUnbounded_one (h₁ : DicksonUnbounded 1) :
    ∀ k : ℕ, DicksonUnbounded k
  | 0 => dicksonUnbounded_iff.mpr fun U hU _ ↦
      ⟨U, Set.Subset.rfl, hU, fun _ _ _ _ _ m ↦ Fin.elim0 m⟩
  | k + 1 =>
    dicksonUnbounded_succ_of_dicksonUnbounded_one h₁ (dicksonUnbounded_of_dicksonUnbounded_one h₁ k)

/-- For `1 ≤ k`, `\mathrm{DL}(1, U)` is equivalent to `\mathrm{DL}(k, U)`. -/
theorem dicksonUnbounded_one_iff_dicksonUnbounded {k : ℕ} (hk : 1 ≤ k) :
    DicksonUnbounded 1 ↔ DicksonUnbounded k :=
  ⟨fun h₁ ↦ dicksonUnbounded_of_dicksonUnbounded_one h₁ k, dicksonUnbounded_anti hk⟩

/-- For `1 < k`, `\mathrm{DL}(1, \infty)`, `\mathrm{DL}(k, \infty)`, `\mathrm{DL}(1, U)`, and
`\mathrm{DL}(k, U)` are mutually equivalent. -/
theorem dicksonInfinite_tfae {k : ℕ} (hk : 1 < k) :
    [DicksonInfinite 1, DicksonInfinite k, DicksonUnbounded 1, DicksonUnbounded k].TFAE := by
  tfae_have 1 ↔ 2 := dicksonInfinite_one_iff_dicksonInfinite (Nat.le_of_lt hk)
  tfae_have 1 ↔ 3 := dicksonInfinite_one_iff_dicksonUnbounded_one
  tfae_have 3 ↔ 4 := dicksonUnbounded_one_iff_dicksonUnbounded (Nat.le_of_lt hk)
  tfae_finish

end EquivalenceOfInfiniteForms

section DicksonImpliesOmniscience

/-- Boolean check testing whether a binary sequence `α : ℕ → Fin 2` equals `1` on `{0, …, N}`. -/
def prefixAllOne (α : ℕ → Fin 2) : ℕ → Bool
  | 0 => decide (α 0 = 1)
  | N + 1 => prefixAllOne α N && decide (α (N + 1) = 1)

/-- `prefixAllOne α N` evaluates to `true` if and only if `α m = 1` for every `m ≤ N`. -/
theorem prefixAllOne_eq_true_iff (α : ℕ → Fin 2) :
    ∀ N : ℕ, prefixAllOne α N = true ↔ ∀ m : ℕ, m ≤ N → α m = 1
  | 0 => by
    simp only [prefixAllOne, decide_eq_true_eq]
    exact ⟨fun h0 m hm ↦ by rw [Nat.le_zero.mp hm]; exact h0, fun hall ↦ hall 0 le_rfl⟩
  | N + 1 => by
    simp only [prefixAllOne, Bool.and_eq_true, decide_eq_true_eq, prefixAllOne_eq_true_iff α N]
    refine ⟨fun ⟨hN, hsucc⟩ m hm ↦ ?_, fun hall ↦
      ⟨fun m hm ↦ hall m (Nat.le_succ_of_le hm), hall (N + 1) le_rfl⟩⟩
    rcases Nat.of_le_succ hm with hle | rfl
    · exact hN m hle
    · exact hsucc

/-- Computably locates an index `m ≤ N` with `α m = 0` whenever `prefixAllOne α N = false`. -/
def findZeroOfPrefixAllOneFalse (α : ℕ → Fin 2) :
    ∀ (N : ℕ), prefixAllOne α N = false → { m : ℕ // m ≤ N ∧ α m = 0 }
  | 0, hfalse =>
    ⟨0, le_rfl, Fin.ext (by
      have hne : (α 0).1 ≠ 1 := fun hv ↦ of_decide_eq_false hfalse (Fin.ext hv)
      have hlt : (α 0).1 < 2 := (α 0).2
      omega)⟩
  | N + 1, hfalse =>
    if hN : prefixAllOne α N = false then
      let ⟨m, hm, h0⟩ := findZeroOfPrefixAllOneFalse α N hN
      ⟨m, Nat.le_succ_of_le hm, h0⟩
    else
      ⟨N + 1, le_rfl, Fin.ext (by
        have hN_true : prefixAllOne α N = true := Bool.eq_true_of_not_eq_false hN
        have hdec : decide (α (N + 1) = 1) = false := by
          simpa only [prefixAllOne, hN_true, Bool.true_and] using hfalse
        have hne : (α (N + 1)).1 ≠ 1 := fun hv ↦ of_decide_eq_false hdec (Fin.ext hv)
        have hlt : (α (N + 1)).1 < 2 := (α (N + 1)).2
        omega)⟩

private lemma forall_eq_one_of_prefixAllOne_subseq {α : ℕ → Fin 2} {idx jdx : ℕ → ℕ}
    (hmono : StrictMono idx) (hjmono : StrictMono jdx)
    (hjgood : ∀ l : ℕ,
      ((if prefixAllOne α (idx (jdx 0)) = true then (1 : Fin 2) else 0)).1 ≤
        ((if prefixAllOne α (idx (jdx l)) = true then (1 : Fin 2) else 0)).1)
    (h0 : prefixAllOne α (idx (jdx 0)) = true) (n : ℕ) : α n = 1 := by
  let k : ℕ := n + 1
  let l : ℕ := k + 1
  have h1_le : 1 ≤ ((if prefixAllOne α (idx (jdx l)) = true then (1 : Fin 2) else 0)).1 := by
    have hle := hjgood l
    rwa [ite_eq_left h0] at hle
  have hβl_true : prefixAllOne α (idx (jdx l)) = true := by
    by_cases ht : prefixAllOne α (idx (jdx l)) = true
    · exact ht
    · rw [ite_eq_right ht] at h1_le; exact absurd h1_le (by decide)
  have hn_lt_ik : n < idx k := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hmono.id_le k)
  have hk_lt_jl : k < jdx l := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hjmono.id_le l)
  exact (prefixAllOne_eq_true_iff α (idx (jdx l))).mp hβl_true n
    (Nat.le_of_lt (Nat.lt_trans hn_lt_ik (hmono hk_lt_jl)))

/-- `\mathrm{DL}(1, \infty)` implies `\mathrm{LPO}` via two applications of `\mathrm{DL}(1, \infty)`
to a binary sequence `α` and to its prefix-all-ones indicator along the first subsequence. -/
theorem limitedPrincipleOfOmniscience_of_dicksonInfinite_one (hDL : DicksonInfinite 1) :
    LimitedPrincipleOfOmniscience := by
  rw [limitedPrincipleOfOmniscience_iff_exists_eq_zero]
  intro α
  obtain ⟨idx, hmono, _⟩ := dicksonInfinite_iff_forall_le.mp hDL (fun _ n ↦ (α n).1)
  let β : ℕ → Fin 2 := fun n ↦ if prefixAllOne α (idx n) = true then 1 else 0
  obtain ⟨jdx, hjmono, hjgood⟩ := dicksonInfinite_iff_forall_le.mp hDL (fun _ n ↦ (β n).1)
  by_cases hβ : prefixAllOne α (idx (jdx 0)) = true
  · exact Or.inr (forall_eq_one_of_prefixAllOne_subseq hmono hjmono
      (fun l ↦ hjgood 0 l (Nat.zero_le l) 0) hβ)
  · let ⟨m, _, hm0⟩ := findZeroOfPrefixAllOneFalse α (idx (jdx 0)) (Bool.eq_false_iff.mpr hβ)
    exact Or.inl ⟨m, hm0⟩

/-- Ratiu's question answered affirmatively: for `1 ≤ k`, `\mathrm{DL}(k, U)` implies
`\mathrm{LPO}`. -/
theorem limitedPrincipleOfOmniscience_of_dicksonUnbounded {k : ℕ} (hk : 1 ≤ k)
    (hDL : DicksonUnbounded k) : LimitedPrincipleOfOmniscience :=
  limitedPrincipleOfOmniscience_of_dicksonInfinite_one
    (dicksonInfinite_one_iff_dicksonUnbounded_one.mpr
      ((dicksonUnbounded_one_iff_dicksonUnbounded hk).mpr hDL))

end DicksonImpliesOmniscience

section OmniscienceImpliesDickson

/-- Constructive derivation of `(∀ n, p n = true) ∨ (∃ n, p n = false)` for `p : ℕ → Bool` from
`\mathrm{LPO}` without `Classical.choice`. -/
theorem forall_eq_true_or_exists_eq_false_of_lpo (p : ℕ → Bool)
    (hLPO : LimitedPrincipleOfOmniscience) :
    (∀ n : ℕ, p n = true) ∨ (∃ n : ℕ, p n = false) := by
  let α : ℕ → Fin 2 := fun n ↦ if p n = true then 0 else 1
  rcases limitedPrincipleOfOmniscience_iff.mp hLPO α with ⟨n, hn⟩ | hall
  · refine Or.inr ⟨n, Bool.eq_false_iff.mpr fun hp ↦ ?_⟩
    rw [show α n = 0 from ite_eq_left hp] at hn
    exact absurd hn (by decide)
  · refine Or.inl fun n ↦ ?_
    by_cases hp : p n = true
    · exact hp
    · have h0 := hall n
      rw [show α n = 1 from ite_eq_right hp] at h0
      exact absurd h0 (by decide)

/-- `\mathrm{LPO}` implies `(∀ n, P n) ∨ (∃ n, ¬ P n)` for predicates `P : ℕ → Prop`. -/
theorem forall_or_exists_not_of_lpo (P : ℕ → Prop) (hLPO : LimitedPrincipleOfOmniscience) :
    (∀ n : ℕ, P n) ∨ (∃ n : ℕ, ¬ P n) := by
  classical
  rcases forall_eq_true_or_exists_eq_false_of_lpo (fun n ↦ decide (P n)) hLPO with hall | ⟨n, hn⟩
  · exact Or.inl fun n ↦ of_decide_eq_true (hall n)
  · exact Or.inr ⟨n, of_decide_eq_false hn⟩

/-- Mutual exclusivity between `IsPeak α i` and existence of `n > i` with `α i ≤ α n`. -/
theorem not_isPeak_of_lt_of_le {α : ℕ → ℕ} {i n : ℕ} (hin : i < n) (hle : α i ≤ α n) :
    ¬ IsPeak α i := fun hp ↦ Nat.not_lt.mpr hle (isPeak_iff.mp hp n hin)

/-- Under `\mathrm{LPO}`, every index `i : ℕ` of `α : ℕ → ℕ` is either a peak of `α` or followed by
some `n > i` with `α i ≤ α n`. -/
theorem isPeak_or_exists_ge_of_lpo (α : ℕ → ℕ) (hLPO : LimitedPrincipleOfOmniscience) (i : ℕ) :
    IsPeak α i ∨ ∃ n : ℕ, i < n ∧ α i ≤ α n := by
  rcases forall_eq_true_or_exists_eq_false_of_lpo
      (fun n : ℕ ↦ decide (α ((n + 1) + i) < α i)) hLPO with hall | ⟨n, hge⟩
  · refine Or.inl (isPeak_iff.mpr fun m hm ↦ ?_)
    have hm_eq : ((m - i - 1) + 1) + i = m := by omega
    rw [← hm_eq]
    exact of_decide_eq_true (hall (m - i - 1))
  · exact Or.inr ⟨(n + 1) + i, by omega, Nat.le_of_not_lt (of_decide_eq_false hge)⟩

/-- Under `\mathrm{LPO}`, `¬ IsPeak α i` is equivalent to `∃ n > i, α i ≤ α n`. -/
theorem not_isPeak_iff_exists_ge_of_lpo (α : ℕ → ℕ) (hLPO : LimitedPrincipleOfOmniscience)
    (i : ℕ) : ¬ IsPeak α i ↔ ∃ n : ℕ, i < n ∧ α i ≤ α n :=
  ⟨fun hnot ↦ (isPeak_or_exists_ge_of_lpo α hLPO i).resolve_left hnot,
    fun ⟨_, hin, hle⟩ ↦ not_isPeak_of_lt_of_le hin hle⟩

/-- If every `n : ℕ` admits `m > n` with `α n ≤ α m`, then `α` has a strictly monotone weakly
increasing index sequence starting at `0`. -/
theorem exists_strictMono_le_of_forall_exists_ge {α : ℕ → ℕ}
    (hstep : ∀ n : ℕ, ∃ m : ℕ, n < m ∧ α n ≤ α m) :
    ∃ idx : ℕ → ℕ, StrictMono idx ∧ idx 0 = 0 ∧ ∀ r s : ℕ, r ≤ s → α (idx r) ≤ α (idx s) := by
  let next : ℕ → ℕ := fun n ↦ Classical.choose (hstep n)
  let idx : ℕ → ℕ := fun r ↦ Nat.rec 0 (fun _ cur ↦ next cur) r
  have hcomp_mono : Monotone (fun r ↦ α (idx r)) :=
    monotone_nat_of_le_succ fun r ↦ (Classical.choose_spec (hstep (idx r))).2
  exact ⟨idx, strictMono_nat_of_lt_succ fun r ↦ (Classical.choose_spec (hstep (idx r))).1,
    rfl, fun _ _ hrs ↦ hcomp_mono hrs⟩

/-- Under `\mathrm{LPO}`, `α` either has a peak or satisfies `∀ n, ∃ m > n, α n ≤ α m`. -/
theorem exists_isPeak_or_forall_exists_ge_of_lpo (α : ℕ → ℕ)
    (hLPO : LimitedPrincipleOfOmniscience) :
    (∃ n : ℕ, IsPeak α n) ∨ (∀ n : ℕ, ∃ m : ℕ, n < m ∧ α n ≤ α m) := by
  classical
  let β : ℕ → Fin 2 := fun n ↦ if IsPeak α n then 1 else 0
  rcases limitedPrincipleOfOmniscience_iff.mp hLPO β with ⟨n, hn⟩ | hall
  · refine Or.inl ⟨n, ?_⟩
    by_cases hp : IsPeak α n
    · exact hp
    · rw [show β n = 0 from ite_eq_right hp] at hn
      exact absurd hn (by decide)
  · refine Or.inr fun n ↦ (not_isPeak_iff_exists_ge_of_lpo α hLPO n).mp fun hp ↦ ?_
    have hn := hall n
    rw [show β n = 1 from ite_eq_left hp] at hn
    exact absurd hn (by decide)

private lemma exists_goodSubseq_of_lt_bound_of_lpo (hLPO : LimitedPrincipleOfOmniscience) :
    ∀ (B : ℕ) (γ : ℕ → ℕ), (∀ j : ℕ, γ j < B) →
      ∃ idx : ℕ → ℕ, StrictMono idx ∧ ∀ r s : ℕ, r ≤ s → γ (idx r) ≤ γ (idx s) := by
  intro B
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    intro γ hB
    rcases exists_isPeak_or_forall_exists_ge_of_lpo γ hLPO with ⟨m, hm⟩ | hstep
    · obtain ⟨idx', hmono', hle'⟩ := ih (γ m) (hB m) (fun j ↦ γ (m + 1 + j))
        (fun j ↦ isPeak_iff.mp hm (m + 1 + j) (by omega))
      exact ⟨fun r ↦ m + 1 + idx' r, fun _ _ hab ↦ Nat.add_lt_add_left (hmono' hab) (m + 1), hle'⟩
    · obtain ⟨idx, hmono, _, hle⟩ := exists_strictMono_le_of_forall_exists_ge hstep
      exact ⟨idx, hmono, hle⟩

/-- `\mathrm{LPO}` implies `\mathrm{DL}(1, \infty)` via peak dichotomy and bounded peak descent. -/
theorem dicksonInfinite_one_of_lpo (hLPO : LimitedPrincipleOfOmniscience) : DicksonInfinite 1 := by
  rw [dicksonInfinite_iff_forall_le]
  intro α
  rcases exists_isPeak_or_forall_exists_ge_of_lpo (α 0) hLPO with ⟨n, hn⟩ | hstep
  · obtain ⟨idx', hmono', hle'⟩ := exists_goodSubseq_of_lt_bound_of_lpo hLPO (α 0 n)
      (fun j ↦ α 0 (n + 1 + j)) (fun j ↦ isPeak_iff.mp hn (n + 1 + j) (by omega))
    refine ⟨fun r ↦ n + 1 + idx' r,
      fun _ _ hab ↦ Nat.add_lt_add_left (hmono' hab) (n + 1), fun r s hrs m ↦ ?_⟩
    rw [Subsingleton.elim m 0]
    exact hle' r s hrs
  · obtain ⟨idx, hmono, _, hle⟩ := exists_strictMono_le_of_forall_exists_ge hstep
    refine ⟨idx, hmono, fun r s hrs m ↦ ?_⟩
    rw [Subsingleton.elim m 0]
    exact hle r s hrs

/-- Equivalence between `\mathrm{DL}(1, \infty)` and `\mathrm{LPO}`. -/
theorem dicksonInfinite_one_iff_lpo : DicksonInfinite 1 ↔ LimitedPrincipleOfOmniscience :=
  ⟨limitedPrincipleOfOmniscience_of_dicksonInfinite_one, dicksonInfinite_one_of_lpo⟩

/-- For `1 ≤ k`, `\mathrm{DL}(k, \infty)` is equivalent to `\mathrm{LPO}`. -/
theorem dicksonInfinite_iff_lpo {k : ℕ} (hk : 1 ≤ k) :
    DicksonInfinite k ↔ LimitedPrincipleOfOmniscience :=
  (dicksonInfinite_one_iff_dicksonInfinite hk).symm.trans dicksonInfinite_one_iff_lpo

/-- For `1 ≤ k`, `\mathrm{DL}(k, U)` is equivalent to `\mathrm{LPO}`. -/
theorem dicksonUnbounded_iff_lpo {k : ℕ} (hk : 1 ≤ k) :
    DicksonUnbounded k ↔ LimitedPrincipleOfOmniscience :=
  (dicksonUnbounded_one_iff_dicksonUnbounded hk).symm.trans
    (dicksonInfinite_one_iff_dicksonUnbounded_one.symm.trans dicksonInfinite_one_iff_lpo)

end OmniscienceImpliesDickson

section StolzenbergPrinciple

/-- `\mathrm{DL}(1, \infty)` implies Stolzenberg's binary pigeonhole principle
`\mathrm{PH}(2, \mathbb{N}, \mathbb{N})` on sequences in any type `A`. -/
theorem pigeonholeInfSeqInf_two_of_dicksonInfinite_one {A : Type*} (hDL : DicksonInfinite 1) :
    PigeonholeInfSeqInf A 2 := by
  rw [pigeonholeInfSeqInf_iff]
  intro α χ
  obtain ⟨idx, hmono, hle⟩ := dicksonInfinite_iff_forall_le.mp hDL (fun _ n ↦ (χ (α n)).1)
  have hLPO := limitedPrincipleOfOmniscience_of_dicksonInfinite_one hDL
  rcases limitedPrincipleOfOmniscience_iff.mp hLPO (fun r ↦ χ (α (idx r))) with ⟨n, hn1⟩ | hall0
  · have htail_one : ∀ r : ℕ, χ (α (idx (n + r))) = 1 := fun r ↦ by
      have h1_le : 1 ≤ (χ (α (idx (n + r)))).1 := by
        have hstep := hle n (n + r) (Nat.le_add_right n r) 0
        rwa [hn1] at hstep
      have hlt : (χ (α (idx (n + r)))).1 < 2 := (χ (α (idx (n + r)))).2
      exact Fin.ext (by omega)
    refine ⟨fun r ↦ idx (n + r), fun _ _ hab ↦ hmono (Nat.add_lt_add_left hab n), fun r s ↦ ?_⟩
    rw [htail_one r, htail_one s]
  · refine ⟨idx, hmono, fun r s ↦ ?_⟩
    rw [hall0 r, hall0 s]

/-- Specialization of Stolzenberg's principle `\mathrm{PH}(2, \mathbb{N}, \mathbb{N})` to `ℕ`. -/
theorem pigeonholeNatInf_two_of_dicksonInfinite_one (hDL : DicksonInfinite 1) :
    PigeonholeNatInf 2 :=
  pigeonholeInfSeqInf_two_of_dicksonInfinite_one hDL

/-- Stolzenberg's principle `\mathrm{PH}(2, \mathbb{N}, \mathbb{N})` on `ℕ` implies
`\mathrm{LPO}`. -/
theorem limitedPrincipleOfOmniscience_of_pigeonholeNatInf_two (hPH : PigeonholeNatInf 2) :
    LimitedPrincipleOfOmniscience := by
  rw [limitedPrincipleOfOmniscience_iff_exists_eq_zero]
  intro α
  let χ : ℕ → Fin 2 := fun n ↦ if prefixAllOne α n = true then 1 else 0
  obtain ⟨idx, hmono, hconst⟩ := pigeonholeNatInf_iff.mp hPH id χ
  by_cases h0 : prefixAllOne α (idx 0) = true
  · refine Or.inr fun n ↦ ?_
    have hχn : χ (idx n) = 1 := (hconst n 0).trans (ite_eq_left h0)
    have htrue : prefixAllOne α (idx n) = true := by
      by_cases ht : prefixAllOne α (idx n) = true
      · exact ht
      · rw [show χ (idx n) = 0 from ite_eq_right ht] at hχn
        exact absurd hχn (by decide)
    exact (prefixAllOne_eq_true_iff α (idx n)).mp htrue n (hmono.id_le n)
  · let ⟨m, _, hm0⟩ := findZeroOfPrefixAllOneFalse α (idx 0) (Bool.eq_false_iff.mpr h0)
    exact Or.inl ⟨m, hm0⟩

/-- Equivalence between `\mathrm{DL}(1, \infty)` and `\mathrm{PH}(2, \mathbb{N}, \mathbb{N})`
on `ℕ`. -/
theorem dicksonInfinite_one_iff_pigeonholeNatInf_two :
    DicksonInfinite 1 ↔ PigeonholeNatInf 2 :=
  ⟨pigeonholeNatInf_two_of_dicksonInfinite_one,
    fun hPH ↦ dicksonInfinite_one_of_lpo
      (limitedPrincipleOfOmniscience_of_pigeonholeNatInf_two hPH)⟩

end StolzenbergPrinciple

section ConstructiveReverseWitnesses

/-- Computable `Type`-valued reduction from `InfiniteGoodSubseq` to `OmniscienceDecider`. -/
def omniscienceDeciderOfInfiniteGoodSubseq
    (F : ∀ α : Fin 1 → ℕ → ℕ, InfiniteGoodSubseq α) : OmniscienceDecider :=
  fun α ↦
    let α' : ℕ → Fin 2 := fun n ↦ if α n = 0 then 1 else 0
    let w₁ := F (fun _ n ↦ (α' n).1)
    let w₂ := F (fun _ n ↦ (if prefixAllOne α' (w₁.idx n) = true then (1 : Fin 2) else 0).1)
    if hβ : prefixAllOne α' (w₁.idx (w₂.idx 0)) = true then
      .inr ⟨fun n ↦ by
        have hα'n : α' n = 1 := forall_eq_one_of_prefixAllOne_subseq w₁.strictMono_idx
          w₂.strictMono_idx (fun l ↦ w₂.le (Nat.zero_le l) 0) hβ n
        by_cases hα0 : α n = 0
        · exact hα0
        · rw [show α' n = 0 from ite_eq_right hα0] at hα'n
          exact absurd hα'n (by decide)⟩
    else
      let ⟨m, _, hm0⟩ :=
        findZeroOfPrefixAllOneFalse α' (w₁.idx (w₂.idx 0)) (Bool.eq_false_iff.mpr hβ)
      .inl ⟨m, by
        by_cases hα0 : α m = 0
        · rw [show α' m = 1 from ite_eq_left hα0] at hm0
          exact absurd hm0 (by decide)
        · have hlt : (α m).1 < 2 := (α m).2
          have hne_val : (α m).1 ≠ 0 := fun hv ↦ hα0 (Fin.ext hv)
          exact Fin.ext (by omega)⟩

/-- Erasure of `omniscienceDeciderOfInfiniteGoodSubseq` yields `LimitedPrincipleOfOmniscience`. -/
theorem limitedPrincipleOfOmniscience_of_infiniteGoodSubseq
    (F : ∀ α : Fin 1 → ℕ → ℕ, InfiniteGoodSubseq α) : LimitedPrincipleOfOmniscience :=
  (omniscienceDeciderOfInfiniteGoodSubseq F).limitedPrincipleOfOmniscience

/-- Computably decides whether `i` is a peak of `γ` or exhibits `m > i` with `γ i ≤ γ m`. -/
def peakOrExistsGeOfDecider (dec : OmniscienceDecider) (γ : ℕ → ℕ) (i : ℕ) :
    PLift (IsPeak γ i) ⊕ { m : ℕ // i < m ∧ γ i ≤ γ m } :=
  match dec (fun n ↦ if γ ((n + 1) + i) < γ i then 0 else 1) with
  | .inl ⟨n, hn⟩ =>
    .inr ⟨(n + 1) + i, by omega, by
      by_cases hlt : γ ((n + 1) + i) < γ i
      · rw [ite_eq_left hlt] at hn; exact absurd hn (by decide)
      · exact Nat.le_of_not_lt hlt⟩
  | .inr ⟨hall⟩ =>
    .inl ⟨isPeak_iff.mpr fun m hm ↦ by
      have hm_eq : ((m - i - 1) + 1) + i = m := by omega
      have h0 := hall (m - i - 1)
      by_cases hlt : γ (((m - i - 1) + 1) + i) < γ i
      · rwa [hm_eq] at hlt
      · rw [ite_eq_right hlt] at h0; exact absurd h0 (by decide)⟩

/-- Computably exhibits a peak of `γ` or a step witness `∀ n, { m // n < m ∧ γ n ≤ γ m }`. -/
def stepOrPeakOfDecider (dec : OmniscienceDecider) (γ : ℕ → ℕ) :
    { q : ℕ // IsPeak γ q } ⊕ (∀ n : ℕ, { m : ℕ // n < m ∧ γ n ≤ γ m }) :=
  let ind : ℕ → Fin 2 := fun n ↦
    match peakOrExistsGeOfDecider dec γ n with | .inl _ => 1 | .inr _ => 0
  match dec ind with
  | .inl ⟨q, hq⟩ =>
    .inl ⟨q, by
      cases hdec : peakOrExistsGeOfDecider dec γ q with
      | inl hp => exact hp.1
      | inr _ =>
        have hind0 : ind q = 0 := by dsimp only [ind]; rw [hdec]
        rw [hind0] at hq; exact absurd hq (by decide)⟩
  | .inr ⟨hall0⟩ =>
    .inr fun n ↦
      match hdec : peakOrExistsGeOfDecider dec γ n with
      | .inr hge => hge
      | .inl _ =>
        False.elim <| by
          have hn := hall0 n
          have hind1 : ind n = 1 := by dsimp only [ind]; rw [hdec]
          rw [hind1] at hn; exact absurd hn (by decide)

/-- Constructs an `InfiniteGoodSubseq` starting at `0` from a computable step witness. -/
def goodSubseqOfStepWitness {γ : ℕ → ℕ} (step : ∀ n : ℕ, { m : ℕ // n < m ∧ γ n ≤ γ m }) :
    InfiniteGoodSubseq (fun _ : Fin 1 ↦ γ) :=
  let idx : ℕ → ℕ := fun r ↦ Nat.rec 0 (fun _ cur ↦ (step cur).1) r
  have hmono : StrictMono idx := strictMono_nat_of_lt_succ fun r ↦ (step (idx r)).2.1
  have hcomp : Monotone (fun r ↦ γ (idx r)) := monotone_nat_of_le_succ fun t ↦ (step (idx t)).2.2
  InfiniteGoodSubseq.mk' idx hmono ((isGoodOn_range_nat_iff hmono).mpr fun _ _ hrs _ ↦ hcomp hrs)

/-- Shifts a single-sequence `InfiniteGoodSubseq` on the `(d + ·)`-tail back to `γ`. -/
def shiftGoodSubseq {γ : ℕ → ℕ} (d : ℕ)
    (w : InfiniteGoodSubseq (fun _ : Fin 1 ↦ fun j ↦ γ (d + j))) :
    InfiniteGoodSubseq (fun _ : Fin 1 ↦ γ) :=
  have hmono : StrictMono (fun r ↦ d + w.idx r) :=
    fun _ _ hab ↦ Nat.add_lt_add_left (w.strictMono_idx hab) d
  InfiniteGoodSubseq.mk' (fun r ↦ d + w.idx r) hmono
    ((isGoodOn_range_nat_iff hmono).mpr fun _ _ hrs _ ↦ w.le hrs 0)

/-- Bounded-peak-descent recursion extracting an `InfiniteGoodSubseq` using `OmniscienceDecider`. -/
def goodSubseqBoundedOfDecider (dec : OmniscienceDecider) :
    ∀ (B : ℕ) (γ : ℕ → ℕ), (∀ j : ℕ, γ j < B) → InfiniteGoodSubseq (fun _ : Fin 1 ↦ γ)
  | _, γ, hB =>
    match stepOrPeakOfDecider dec γ with
    | .inl ⟨q, hpeak⟩ =>
      shiftGoodSubseq (q + 1) <| goodSubseqBoundedOfDecider dec (γ q) (fun j ↦ γ (q + 1 + j))
        (fun j ↦ isPeak_iff.mp hpeak (q + 1 + j) (by omega))
    | .inr step => goodSubseqOfStepWitness step
termination_by B => B
decreasing_by exact hB q

/-- Computable `Type`-valued reduction from `OmniscienceDecider` to `InfiniteGoodSubseq`. -/
def infiniteGoodSubseqOfOmniscienceDecider (dec : OmniscienceDecider)
    (α : Fin 1 → ℕ → ℕ) : InfiniteGoodSubseq α :=
  let w0 : InfiniteGoodSubseq (fun _ : Fin 1 ↦ α 0) :=
    match stepOrPeakOfDecider dec (α 0) with
    | .inl ⟨p, hpeak⟩ =>
      shiftGoodSubseq (p + 1) <| goodSubseqBoundedOfDecider dec (α 0 p) (fun j ↦ α 0 (p + 1 + j))
        (fun j ↦ isPeak_iff.mp hpeak (p + 1 + j) (by omega))
    | .inr step => goodSubseqOfStepWitness step
  InfiniteGoodSubseq.mk' w0.idx w0.strictMono_idx
    ((isGoodOn_range_nat_iff w0.strictMono_idx).mpr fun _ _ hrs m ↦ by
      rw [Subsingleton.elim m 0]; exact w0.le hrs 0)

/-- Erasure of `infiniteGoodSubseqOfOmniscienceDecider` yields `DicksonInfinite 1`. -/
theorem dicksonInfinite_one_of_omniscienceDecider (dec : OmniscienceDecider) :
    DicksonInfinite 1 :=
  DicksonInfinite.of_constructive (infiniteGoodSubseqOfOmniscienceDecider dec)

end ConstructiveReverseWitnesses

end Papers.arxiv_2204_11298
