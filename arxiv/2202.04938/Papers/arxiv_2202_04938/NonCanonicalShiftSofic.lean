module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Émilie Charlier, Célia Cisternino, Manon
   Stipulanti, "A full characterization of Bertrand numeration systems", arXiv:2202.04938,
   https://arxiv.org/abs/2202.04938. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.Sofic
public import Mathlib.Computability.MyhillNerode
public import Papers.arxiv_2202_04938.CounterExamples
public import Papers.arxiv_2202_04938.NonCanonicalShift

/-!
# Soficity of the Non-Canonical $\beta$-Shift and Minimal Automata

Formalizes the soficity characterization (`\label{prop:S'-sofic}`) and Figure 1–2 DFA examples
from Section 6 of Charlier–Cisternino–Stipulanti, proving via Lothaire's DFA, its modified simple
Parry variant, and Krieger follower-set finiteness that $S_\beta'$ (and $S_\beta$) is sofic iff
$\beta > 1$ is a Parry number.

## Main declarations

- `subshift_isSofic_iff_isRegular_prefixLanguage`: equivalence between `Y.IsSofic` and
  `Language.IsRegular (prefixLanguage Y)` over finite discrete alphabets.
- `lothaireDFA`, `simpleParryDFA`, `prop_nonCanonicalBetaShift_isSofic_iff`,
  `prop_nonCanonicalBetaShift_isRegular_iff`, `canonicalBetaShift_isSofic_iff`: soficity
  characterization (`\label{prop:S'-sofic}`).
- `accepts_canonicalBase3DFA_prefixLanguage` .. `nonCanonicalBetaShift_goldenRatio_isSofic`:
  Figure 1–2 DFA bridges and soficity of $S_3, S_3', S_\varphi, S_\varphi'$.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2202.04938v1`), Section 6:
- `\label{prop:S'-sofic}` (lines 639–648): `lothaireDFA`, `simpleParryDFA`,
  `prop_nonCanonicalBetaShift_isSofic_iff`, `canonicalBetaShift_isSofic_iff`.
- Example 5 (lines 650–652) and Figures 1–2: `accepts_*_prefixLanguage`, `*_isSofic`.

-/

public section

namespace Papers.arxiv_2202_04938

section SoficCharacterization

open SymbolicDynamics.FullShift

private lemma apply_eq_mod_of_ultimatelyPeriodic' {α : Type*} {m p : ℕ}
    {a : ℕ → α} (hper : ∀ k ≥ m, a (k + p) = a k) {r : ℕ} (hm : m ≤ r) :
    a (m + (r - m) % p) = a r := by
  have hstep : ∀ q t : ℕ, a (m + t + q * p) = a (m + t) := fun q t ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper _ (by omega), ih]
  have hsplit : r = m + (r - m) % p + ((r - m) / p) * p := by
    calc r = m + (r - m) := (Nat.add_sub_cancel' hm).symm
      _ = m + (p * ((r - m) / p) + (r - m) % p) := by rw [Nat.div_add_mod]
      _ = m + (r - m) % p + ((r - m) / p) * p := by ring
  conv_rhs => rw [hsplit, hstep ((r - m) / p) ((r - m) % p)]

/-- A one-sided subshift over a finite discrete alphabet is sofic iff its `prefixLanguage` is a
regular language. -/
theorem subshift_isSofic_iff_isRegular_prefixLanguage {A : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] (Y : Subshift A ℕ) :
    Y.IsSofic ↔ Language.IsRegular (prefixLanguage (Y : Set (ℕ → A))) := by
  let L : Language A := prefixLanguage (Y : Set (ℕ → A))
  change Y.IsSofic ↔ L.IsRegular
  rw [Subshift.isSofic_iff_finite_followerSetFamily,
    Language.isRegular_iff_finite_range_leftQuotient]
  have hquot : ∀ u : List A, (L.leftQuotient u : Set (List A)) = followerSet (Y : Set (ℕ → A)) u :=
    fun _ ↦ rfl
  have hnot : ∀ u : List A, u ∉ prefixLanguage (Y : Set (ℕ → A)) →
      followerSet (Y : Set (ℕ → A)) u = ∅ := fun u hu ↦
    Set.eq_empty_of_forall_notMem fun v hv ↦
      hu (mem_prefixLanguage_of_isPrefix (List.prefix_append u v) hv)
  refine ⟨fun hfin ↦ (hfin.insert ∅).subset ?_, fun hfin ↦ hfin.subset ?_⟩
  · rintro _ ⟨u, rfl⟩
    by_cases hu : u ∈ prefixLanguage (Y : Set (ℕ → A))
    · exact Set.mem_insert_of_mem _ ⟨u, hu, (hquot u).symm⟩
    · exact Set.mem_insert_iff.mpr (Or.inl ((hquot u).trans (hnot u hu)))
  · rintro _ ⟨u, _, rfl⟩; exact ⟨u, hquot u⟩

private lemma wordLexLt_of_wordLexLt_of_wordLexLe {u v w : List ℕ}
    (h1 : wordLexLt u v) (h2 : wordLexLe v w) : wordLexLt u w :=
  (wordLexLe_iff.mp h2).elim (fun h ↦ h ▸ h1) (wordLexLt_trans h1)

private lemma wordLexLe_append_left_cancel (p : List ℕ) {u v : List ℕ}
    (h : wordLexLe (p ++ u) (p ++ v)) : wordLexLe u v := by
  induction p with
  | nil => exact h
  | cons x p ih =>
    rw [List.cons_append, List.cons_append, wordLexLe_cons_cons_iff] at h
    rcases h with ⟨_, hlt | ⟨_, htail⟩⟩
    · exact absurd hlt (lt_irrefl x)
    · exact ih htail

private lemma wordLexLt_singleton_iff {a b : ℕ} : wordLexLt [a] [b] ↔ a < b := by
  rw [wordLexLt_cons_cons_iff]; simp

private def LothaireInv (a : ℕ → ℕ) (w : List ℕ) (r : ℕ) : Prop :=
  r ≤ w.length ∧ w.drop (w.length - r) = List.infPrefix a r ∧
    (∀ k ≤ w.length, wordLexLe (w.drop (w.length - k)) (List.infPrefix a k)) ∧
    ∀ L, r < L → L ≤ w.length → wordLexLt (w.drop (w.length - L)) (List.infPrefix a L)

private lemma lothaireInv_nil (a : ℕ → ℕ) : LothaireInv a [] 0 :=
  ⟨le_rfl, rfl, fun k hk ↦ by rw [Nat.le_zero.mp hk]; exact wordLexLe_refl [],
    fun _ hL1 hL2 ↦ by simp at hL2; omega⟩

private lemma lothaireInv_step_of_le {a : ℕ → ℕ}
    (hshift : ∀ k ≥ 1, toLex (shift k a) ≤ toLex a)
    {w : List ℕ} {r d : ℕ} (hinv : LothaireInv a w r) (hd : d ≤ a r) :
    ∀ k ≤ (w ++ [d]).length,
      (r < k - 1 → wordLexLt ((w ++ [d]).drop ((w ++ [d]).length - k)) (List.infPrefix a k)) ∧
      (d < a r → 1 ≤ k →
        wordLexLt ((w ++ [d]).drop ((w ++ [d]).length - k)) (List.infPrefix a k)) ∧
      wordLexLe ((w ++ [d]).drop ((w ++ [d]).length - k)) (List.infPrefix a k) := by
  obtain ⟨hr_le, hr_eq, hle, hlt⟩ := hinv
  intro k hk
  cases k with
  | zero => simp
  | succ k' =>
    have hk' : k' ≤ w.length := by simp at hk; omega
    have hdrop :
        (w ++ [d]).drop ((w ++ [d]).length - (k' + 1)) = w.drop (w.length - k') ++ [d] := by
      rw [List.length_append, List.length_singleton, Nat.add_sub_add_right,
        List.drop_append_of_le_length (Nat.sub_le _ _)]
    rw [hdrop, List.infPrefix_succ]
    rcases lt_trichotomy k' r with hk_lt | rfl | hk_gt
    · have hslice_le : wordLexLe (List.infSlice a (r - k') k' ++ [a r])
          (List.infPrefix a k' ++ [a k']) := by
        have h := (toLex_le_iff_forall_prefix.mp (hshift (r - k') (by omega))) (k' + 1)
        have hl : List.infPrefix (shift (r - k') a) (k' + 1) =
            List.infSlice a (r - k') k' ++ [a r] := by
          rw [List.infPrefix_succ, shift_apply, show r - k' + k' = r by omega]; congr 1
        rwa [hl, List.infPrefix_succ] at h
      rw [show w.drop (w.length - k') = List.infSlice a (r - k') k' by
        rw [show w.drop (w.length - k') = (w.drop (w.length - r)).drop (r - k') by
          rw [List.drop_drop, show w.length - r + (r - k') = w.length - k' by omega],
          hr_eq, List.infPrefix_drop, show r - (r - k') = k' by omega]]
      have hmain_lt : d < a r →
          wordLexLt (List.infSlice a (r - k') k' ++ [d]) (List.infPrefix a k' ++ [a k']) :=
        fun hdlt ↦ wordLexLt_of_wordLexLt_of_wordLexLe
          (wordLexLt_append_left _ (wordLexLt_singleton_iff.mpr hdlt)) hslice_le
      refine ⟨fun hgt ↦ absurd hgt (by omega), fun hdlt _ ↦ hmain_lt hdlt, ?_⟩
      exact (eq_or_lt_of_le hd).elim (fun h ↦ h ▸ hslice_le) (fun h ↦ (hmain_lt h).le)
    · rw [hr_eq]
      have hmain_lt : d < a k' →
          wordLexLt (List.infPrefix a k' ++ [d]) (List.infPrefix a k' ++ [a k']) :=
        fun hdlt ↦ wordLexLt_append_left _ (wordLexLt_singleton_iff.mpr hdlt)
      refine ⟨fun hgt ↦ absurd hgt (by omega), fun hdlt _ ↦ hmain_lt hdlt, ?_⟩
      exact (eq_or_lt_of_le hd).elim (fun h ↦ h ▸ wordLexLe_refl _) (fun h ↦ (hmain_lt h).le)
    · have hwlt' :
          wordLexLt (w.drop (w.length - k') ++ [d]) (List.infPrefix a k' ++ [a k']) :=
        wordLexLt_append_right (hlt k' hk_gt hk') rfl
      exact ⟨fun _ ↦ hwlt', fun _ _ ↦ hwlt', hwlt'.le⟩

private lemma lothaireInv_succ_eq {a : ℕ → ℕ}
    (hshift : ∀ k ≥ 1, toLex (shift k a) ≤ toLex a)
    {w : List ℕ} {r : ℕ} (hinv : LothaireInv a w r) : LothaireInv a (w ++ [a r]) (r + 1) := by
  have hr_le := hinv.1
  have hstep := lothaireInv_step_of_le hshift hinv (d := a r) le_rfl
  refine ⟨by simp; omega, ?_, fun k hk ↦ (hstep k hk).2.2, fun L hL1 hL2 ↦ ?_⟩
  · rw [List.length_append, List.length_singleton, Nat.add_sub_add_right,
      List.drop_append_of_le_length (Nat.sub_le _ _), hinv.2.1, List.infPrefix_succ]
  · cases L with | zero => omega | succ L' => exact (hstep (L' + 1) hL2).1 (by omega)

private lemma lothaireInv_succ_lt {a : ℕ → ℕ}
    (hshift : ∀ k ≥ 1, toLex (shift k a) ≤ toLex a)
    {w : List ℕ} {r d : ℕ} (hinv : LothaireInv a w r) (hd : d < a r) :
    LothaireInv a (w ++ [d]) 0 := by
  have hstep := lothaireInv_step_of_le hshift hinv hd.le
  exact ⟨Nat.zero_le _, by simp, fun k hk ↦ (hstep k hk).2.2,
    fun L hL1 hL2 ↦ (hstep L hL2).2.1 hd hL1⟩

private lemma append_singleton_notMem_of_gt {a : ℕ → ℕ} (ha0 : 1 ≤ a 0)
    {w : List ℕ} {r d : ℕ} (hinv : LothaireInv a w r) (hd : a r < d) :
    w ++ [d] ∉ infSetFactors {x : ℕ → ℕ | ∀ i : ℕ, toLex (shift i x) ≤ toLex a} := by
  have hr_le := hinv.1; rw [mem_infSetFactors_shiftMax_iff ha0]
  intro hsuff; have h1 := hsuff (r + 1) (by simp; omega)
  rw [List.length_append, List.length_singleton, Nat.add_sub_add_right,
    List.drop_append_of_le_length (Nat.sub_le _ _), hinv.2.1, List.infPrefix_succ] at h1
  exact wordLexLt_irrefl _ (wordLexLt_of_wordLexLt_of_wordLexLe
    (wordLexLt_append_left _ (wordLexLt_singleton_iff.mpr hd)) h1)

private lemma notMem_append_of_notMem {a : ℕ → ℕ} {u : List ℕ} (d : ℕ)
    (hu : u ∉ infSetFactors {x : ℕ → ℕ | ∀ i : ℕ, toLex (shift i x) ≤ toLex a}) :
    u ++ [d] ∉ infSetFactors {x : ℕ → ℕ | ∀ i : ℕ, toLex (shift i x) ≤ toLex a} :=
  fun hmem ↦ let ⟨x, hx, hfac⟩ := mem_infSetFactors_iff.mp hmem
    hu (mem_infSetFactors_iff.mpr ⟨x, hx, hfac.of_infix (List.prefix_append u [d]).isInfix⟩)

private def lothaireState (m n : ℕ) (hn : 1 ≤ n) (r : ℕ) : Fin (m + n) :=
  if h : r < m + n then ⟨r, h⟩
  else ⟨m + (r - m) % n, by have := Nat.mod_lt (r - m) hn; omega⟩

private lemma apply_eq_lothaireState {m n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℕ}
    (hper : ∀ k ≥ m, a (k + n) = a k) (r : ℕ) : a (lothaireState m n hn r).1 = a r := by
  dsimp only [lothaireState]; split_ifs with h
  · rfl
  · exact apply_eq_mod_of_ultimatelyPeriodic' hper (by omega)

private lemma lothaireState_succ {m n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (if h : (lothaireState m n hn r).1 + 1 < m + n then ⟨(lothaireState m n hn r).1 + 1, h⟩
      else ⟨m, by omega⟩) = lothaireState m n hn (r + 1) := by
  ext; dsimp only [lothaireState]
  by_cases h1 : r < m + n
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : r + 1 < m + n
    · simp [h2]
    · simp [show r + 1 = m + n by omega]
  · simp only [h1, ↓reduceDIte, show ¬ r + 1 < m + n by omega]
    have hlt := Nat.mod_lt (r - m) hn; have hr1 : r + 1 - m = r - m + 1 := by omega
    by_cases h2 : (m + (r - m) % n) + 1 < m + n
    · simp only [h2, ↓reduceDIte]
      rw [hr1, ← Nat.mod_add_mod, Nat.mod_eq_of_lt (show (r - m) % n + 1 < n by omega),
        Nat.add_assoc]
    · simp only [h2, ↓reduceDIte]
      rw [hr1, ← Nat.mod_add_mod, show (r - m) % n + 1 = n by omega, Nat.mod_self, Nat.add_zero]

/-- Lothaire's finite automaton $\mathcal{A}_\beta$ (`paper.tex:611-635`) for an ultimately periodic
shift-maximal word `a` with preperiod `m` and period `n ≥ 1`. -/
def lothaireDFA (m n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℕ) : DFA ℕ (Option (Fin (m + n))) where
  step s d := match s with
    | some i =>
      if d = a i.1 then some (if h : i.1 + 1 < m + n then ⟨i.1 + 1, h⟩ else ⟨m, by omega⟩)
      else if d < a i.1 then some ⟨0, by omega⟩ else none
    | none => none
  start := some ⟨0, by omega⟩
  accept := {s | s.isSome}

/-- Definitional unfolding of `lothaireDFA`. -/
lemma lothaireDFA_def (m n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℕ) :
    lothaireDFA m n hn a =
      { step := fun s d ↦ match s with
          | some i =>
            if d = a i.1 then some (if h : i.1 + 1 < m + n then ⟨i.1 + 1, h⟩ else ⟨m, by omega⟩)
            else if d < a i.1 then some ⟨0, by omega⟩ else none
          | none => none
        start := some ⟨0, by omega⟩
        accept := {s | s.isSome} } := by rfl

/-- Initial state of `lothaireDFA`. -/
@[simp] lemma lothaireDFA_start (m n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℕ) :
    (lothaireDFA m n hn a).start = some ⟨0, by omega⟩ := by rfl

/-- Acceptance condition of `lothaireDFA`. -/
@[simp] lemma lothaireDFA_mem_accept (m n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℕ)
    (s : Option (Fin (m + n))) : s ∈ (lothaireDFA m n hn a).accept ↔ s.isSome := by rfl

/-- Sink transition of `lothaireDFA`. -/
@[simp] lemma lothaireDFA_step_none (m n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℕ) (d : ℕ) :
    (lothaireDFA m n hn a).step none d = none := by rfl

/-- Active-state transition of `lothaireDFA`. -/
lemma lothaireDFA_step_some (m n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℕ) (i : Fin (m + n)) (d : ℕ) :
    (lothaireDFA m n hn a).step (some i) d =
      if d = a i.1 then some (if h : i.1 + 1 < m + n then ⟨i.1 + 1, h⟩ else ⟨m, by omega⟩)
      else if d < a i.1 then some ⟨0, by omega⟩ else none := by rfl

/-- `lothaireDFA m n hn a` accepts `infSetFactors {w | ∀ i, σ^i(w) ≤_{lex} a}`. -/
theorem accepts_lothaireDFA {m n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℕ}
    (ha0 : 1 ≤ a 0) (hshift : ∀ k ≥ 1, toLex (shift k a) ≤ toLex a)
    (hper : ∀ k ≥ m, a (k + n) = a k) :
    (lothaireDFA m n hn a).accepts =
      infSetFactors {w : ℕ → ℕ | ∀ i : ℕ, toLex (shift i w) ≤ toLex a} := by
  let S : Set (ℕ → ℕ) := {w : ℕ → ℕ | ∀ i : ℕ, toLex (shift i w) ≤ toLex a}
  have h0 : 0 < m + n := by omega
  have hinv_eval : ∀ w : List ℕ,
      (∃ r : ℕ, LothaireInv a w r ∧ (lothaireDFA m n hn a).eval w = some (lothaireState m n hn r)) ∨
        (w ∉ infSetFactors S ∧ (lothaireDFA m n hn a).eval w = none) := fun w ↦ by
    induction w using List.reverseRecOn with
    | nil => exact Or.inl ⟨0, lothaireInv_nil a, by simp [lothaireDFA_start, lothaireState, h0]⟩
    | append_singleton w d ih =>
      rcases ih with ⟨r, hinv, heval⟩ | ⟨hnot, heval⟩
      · rw [DFA.eval_append_singleton, heval, lothaireDFA_step_some,
          apply_eq_lothaireState hn hper r]
        rcases lt_trichotomy d (a r) with hd_lt | rfl | hd_gt
        · refine Or.inl ⟨0, lothaireInv_succ_lt hshift hinv hd_lt, ?_⟩
          rw [ite_eq_right hd_lt.ne, ite_eq_left hd_lt]; simp [lothaireState, h0]
        · refine Or.inl ⟨r + 1, lothaireInv_succ_eq hshift hinv, ?_⟩
          rw [ite_eq_left rfl, lothaireState_succ]
        · refine Or.inr ⟨append_singleton_notMem_of_gt ha0 hinv hd_gt, ?_⟩
          rw [ite_eq_right hd_gt.ne', ite_eq_right (not_lt.mpr hd_gt.le)]
      · exact Or.inr ⟨notMem_append_of_notMem d hnot, by
          rw [DFA.eval_append_singleton, heval, lothaireDFA_step_none]⟩
  ext w; rw [DFA.mem_accepts, lothaireDFA_mem_accept]
  rcases hinv_eval w with ⟨r, hinv, heval⟩ | ⟨hnot, heval⟩
  · rw [heval]; exact iff_of_true rfl ((mem_infSetFactors_shiftMax_iff ha0).mpr hinv.2.2.1)
  · rw [heval]; exact iff_of_false (by simp) hnot

private def simpleState (n : ℕ) (r : ℕ) : Fin n ⊕ Unit :=
  if h : r < n then .inl ⟨r, h⟩ else .inr ()

private lemma simpleState_zero {n : ℕ} (hn : 1 ≤ n) : simpleState n 0 = .inl ⟨0, hn⟩ := by
  have h0 : 0 < n := hn; simp [simpleState, h0]

/-- Modified Lothaire DFA (`paper.tex:646`) recognizing `Fac(S'_β)` for a simple Parry expansion
`t_0 ⋯ t_{n-1} 0^ω` (`1 ≤ n`). -/
def simpleParryDFA (n : ℕ) (hn : 1 ≤ n) (t : ℕ → ℕ) : DFA ℕ (Option (Fin n ⊕ Unit)) where
  step s d := match s with
    | some (.inl i) =>
      if d = t i.1 then some (if h : i.1 + 1 < n then .inl ⟨i.1 + 1, h⟩ else .inr ())
      else if d < t i.1 then some (.inl ⟨0, hn⟩) else none
    | some (.inr ()) => if d = 0 then some (.inr ()) else none
    | none => none
  start := some (.inl ⟨0, hn⟩)
  accept := {s | s.isSome}

/-- Definitional unfolding of `simpleParryDFA`. -/
lemma simpleParryDFA_def (n : ℕ) (hn : 1 ≤ n) (t : ℕ → ℕ) :
    simpleParryDFA n hn t =
      { step := fun s d ↦ match s with
          | some (.inl i) =>
            if d = t i.1 then some (if h : i.1 + 1 < n then .inl ⟨i.1 + 1, h⟩ else .inr ())
            else if d < t i.1 then some (.inl ⟨0, hn⟩) else none
          | some (.inr ()) => if d = 0 then some (.inr ()) else none
          | none => none
        start := some (.inl ⟨0, hn⟩)
        accept := {s | s.isSome} } := by rfl

/-- Initial state of `simpleParryDFA`. -/
@[simp] lemma simpleParryDFA_start (n : ℕ) (hn : 1 ≤ n) (t : ℕ → ℕ) :
    (simpleParryDFA n hn t).start = some (.inl ⟨0, hn⟩) := by rfl

/-- Acceptance condition of `simpleParryDFA`. -/
@[simp] lemma simpleParryDFA_mem_accept (n : ℕ) (hn : 1 ≤ n) (t : ℕ → ℕ)
    (s : Option (Fin n ⊕ Unit)) : s ∈ (simpleParryDFA n hn t).accept ↔ s.isSome := by rfl

/-- Sink transition of `simpleParryDFA`. -/
@[simp] lemma simpleParryDFA_step_none (n : ℕ) (hn : 1 ≤ n) (t : ℕ → ℕ) (d : ℕ) :
    (simpleParryDFA n hn t).step none d = none := by rfl

/-- State-`q'` transition of `simpleParryDFA`. -/
lemma simpleParryDFA_step_inr (n : ℕ) (hn : 1 ≤ n) (t : ℕ → ℕ) (d : ℕ) :
    (simpleParryDFA n hn t).step (some (.inr ())) d =
      if d = 0 then some (.inr ()) else none := by rfl

/-- State-`q_i` transition of `simpleParryDFA`. -/
lemma simpleParryDFA_step_inl (n : ℕ) (hn : 1 ≤ n) (t : ℕ → ℕ) (i : Fin n) (d : ℕ) :
    (simpleParryDFA n hn t).step (some (.inl i)) d =
      if d = t i.1 then some (if h : i.1 + 1 < n then .inl ⟨i.1 + 1, h⟩ else .inr ())
      else if d < t i.1 then some (.inl ⟨0, hn⟩) else none := by rfl

/-- `simpleParryDFA n hn t` accepts `infSetFactors {w | ∀ i, σ^i(w) ≤_{lex} t}`. -/
theorem accepts_simpleParryDFA {n : ℕ} (hn : 1 ≤ n) {t : ℕ → ℕ}
    (ht0 : 1 ≤ t 0) (hshift : ∀ k ≥ 1, toLex (shift k t) ≤ toLex t)
    (htzero : ∀ k ≥ n, t k = 0) :
    (simpleParryDFA n hn t).accepts =
      infSetFactors {w : ℕ → ℕ | ∀ i : ℕ, toLex (shift i w) ≤ toLex t} := by
  let S : Set (ℕ → ℕ) := {w : ℕ → ℕ | ∀ i : ℕ, toLex (shift i w) ≤ toLex t}
  have hinv_eval : ∀ w : List ℕ,
      (∃ r : ℕ, LothaireInv t w r ∧ (simpleParryDFA n hn t).eval w = some (simpleState n r)) ∨
        (w ∉ infSetFactors S ∧ (simpleParryDFA n hn t).eval w = none) := fun w ↦ by
    induction w using List.reverseRecOn with
    | nil =>
      exact Or.inl ⟨0, lothaireInv_nil t, by simp [simpleParryDFA_start, simpleState_zero hn]⟩
    | append_singleton w d ih =>
      rcases ih with ⟨r, hinv, heval⟩ | ⟨hnot, heval⟩
      · rw [DFA.eval_append_singleton, heval]
        rcases lt_trichotomy d (t r) with hd_lt | rfl | hd_gt
        · refine Or.inl ⟨0, lothaireInv_succ_lt hshift hinv hd_lt, ?_⟩
          by_cases hrn : r < n
          · have h0 : 0 < n := hn
            simp [simpleState, hrn, simpleParryDFA_step_inl, hd_lt.ne, hd_lt, h0]
          · have htr := htzero r (not_lt.mp hrn); omega
        · refine Or.inl ⟨r + 1, lothaireInv_succ_eq hshift hinv, ?_⟩
          by_cases hrn : r < n
          · simp only [simpleState, hrn, ↓reduceDIte, simpleParryDFA_step_inl, ↓reduceIte]
          · have htr := htzero r (not_lt.mp hrn); have hr1 : ¬ r + 1 < n := by omega
            simp [simpleState, hrn, hr1, simpleParryDFA_step_inr, htr]
        · refine Or.inr ⟨append_singleton_notMem_of_gt ht0 hinv hd_gt, ?_⟩
          by_cases hrn : r < n
          · simp only [simpleState, hrn, ↓reduceDIte, simpleParryDFA_step_inl]
            rw [ite_eq_right hd_gt.ne', ite_eq_right (not_lt.mpr hd_gt.le)]
          · have htr := htzero r (not_lt.mp hrn)
            simp [simpleState, hrn, simpleParryDFA_step_inr, show d ≠ 0 by omega]
      · exact Or.inr ⟨notMem_append_of_notMem d hnot, by
          rw [DFA.eval_append_singleton, heval, simpleParryDFA_step_none]⟩
  ext w; rw [DFA.mem_accepts, simpleParryDFA_mem_accept]
  rcases hinv_eval w with ⟨r, hinv, heval⟩ | ⟨hnot, heval⟩
  · rw [heval]; exact iff_of_true rfl ((mem_infSetFactors_shiftMax_iff ht0).mpr hinv.2.2.1)
  · rw [heval]; exact iff_of_false (by simp) hnot

private lemma accepts_comap_val_eq_prefixLanguage {K : ℕ} {S : Set (ℕ → ℕ)}
    {Y : Subshift (Fin K) ℕ}
    (himg : List.map Fin.val '' prefixLanguage (Y : Set (ℕ → Fin K)) = infSetFactors S)
    {σ : Type*} (M : DFA ℕ σ) (hM : M.accepts = infSetFactors S) :
    (M.comap Fin.val).accepts = prefixLanguage (Y : Set (ℕ → Fin K)) := by
  ext u; rw [DFA.accepts_comap]
  change u.map Fin.val ∈ M.accepts ↔ u ∈ prefixLanguage (Y : Set (ℕ → Fin K))
  rw [hM]; refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · rw [← himg] at hu; obtain ⟨v, hv, hmap⟩ := hu
    exact List.map_injective_iff.mpr Fin.val_injective hmap ▸ hv
  · rw [← himg]; exact ⟨u, hu, rfl⟩

private lemma isSofic_of_dfa_accepts {K : ℕ} {S : Set (ℕ → ℕ)} {Y : Subshift (Fin K) ℕ}
    (himg : List.map Fin.val '' prefixLanguage (Y : Set (ℕ → Fin K)) = infSetFactors S)
    {σ : Type*} [Finite σ] (M : DFA ℕ σ) (hM : M.accepts = infSetFactors S) : Y.IsSofic :=
  (subshift_isSofic_iff_isRegular_prefixLanguage _).mpr <|
    Language.isRegular_iff.mpr ⟨σ, Fintype.ofFinite σ, M.comap Fin.val,
      accepts_comap_val_eq_prefixLanguage himg M hM⟩

private lemma isUltimatelyPeriodic_of_shiftMax_isSofic {K : ℕ} {a : ℕ → ℕ}
    (haK : ∀ n : ℕ, a n < K) (ha : ∀ i : ℕ, toLex (shift i a) ≤ toLex a)
    {Y : Subshift (Fin K) ℕ}
    (hY : ∀ w : ℕ → Fin K, w ∈ Y ↔ ∀ i, toLex (shift i fun k ↦ (w k).1) ≤ toLex a)
    (hsofic : Y.IsSofic) : InfiniteWord.IsEventuallyPeriodicOneSided a := by
  have hfin := Subshift.isSofic_iff_finite_followerSetFamily.mp hsofic
  let aFin : ℕ → Fin K := fun n ↦ ⟨a n, haK n⟩
  have haFin : aFin ∈ Y := (hY aFin).mpr ha
  obtain ⟨m, k₂, hlt, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ ↦ followerSet (Y : Set (ℕ → Fin K)) (prefixWord aFin k))
    (fun k ↦ followerSet_mem_followerSetFamily (prefixWord_mem_prefixLanguage haFin k)) hfin
  let p := k₂ - m; have hp : 1 ≤ p := by omega
  rw [show k₂ = m + p by omega] at heq
  have hslice_eq : ∀ ℓ : ℕ, List.infSlice a (m + p) ℓ = List.infSlice a m ℓ := fun ℓ ↦ by
    have hle_of : ∀ k₁ k₂ : ℕ,
        followerSet (Y : Set (ℕ → Fin K)) (prefixWord aFin k₁) =
          followerSet (Y : Set (ℕ → Fin K)) (prefixWord aFin k₂) →
        wordLexLe (List.infSlice a k₂ ℓ) (List.infSlice a k₁ ℓ) := fun k₁ k₂ hfol ↦ by
      have hv : prefixWord (shift k₂ aFin) ℓ ∈
          followerSet (Y : Set (ℕ → Fin K)) (prefixWord aFin k₁) := by
        rw [hfol, mem_followerSet_iff, ← prefixWord_add]
        exact prefixWord_mem_prefixLanguage haFin (k₂ + ℓ)
      obtain ⟨y, hyY, hypre⟩ := mem_followerSet_iff.mp hv
      have hy0 := (toLex_le_iff_forall_prefix.mp ((hY y).mp hyY 0)) (k₁ + ℓ)
      rw [shift_zero, show List.infPrefix (fun j ↦ (y j).1) (k₁ + ℓ) =
          List.infPrefix a k₁ ++ List.infSlice a k₂ ℓ by
        have hm1 : ∀ {u : ℕ → Fin K} (m : ℕ),
            (prefixWord u m).map Fin.val = List.infPrefix (fun k ↦ (u k).1) m := fun m ↦ by
          rw [prefixWord_def, List.infPrefix_eq_ofFn]; simp [Function.comp_def]
        rw [← hm1, show (k₁ + ℓ) = (prefixWord aFin k₁ ++
            prefixWord (shift k₂ aFin) ℓ).length by simp,
          hypre, List.map_append, hm1, hm1]
        congr 1,
        List.infPrefix_add] at hy0
      exact wordLexLe_append_left_cancel (List.infPrefix a k₁) hy0
    exact wordLexLe_antisymm (hle_of m (m + p) heq) (hle_of (m + p) m heq.symm)
  refine InfiniteWord.isEventuallyPeriodicOneSided_iff.mpr ⟨p, hp, m, fun k hk ↦ ?_⟩
  have hget := congrArg (fun l : List ℕ ↦ l[k - m]?) (hslice_eq (k - m + 1))
  rw [List.getElem?_infSlice, List.getElem?_infSlice] at hget
  simp only [show k - m < k - m + 1 by omega, ↓reduceIte, Option.some.injEq] at hget
  rwa [show m + p + (k - m) = k + p by omega, show m + (k - m) = k by omega] at hget

/-- Proposition `\label{prop:S'-sofic}`: a real number `β > 1` is a Parry number if and only if
the non-canonical $\beta$-shift `nonCanonicalBetaShift β` is sofic. -/
theorem prop_nonCanonicalBetaShift_isSofic_iff {β : ℝ} (hβ : 1 < β) :
    IsParry β ↔ (nonCanonicalBetaShift β).IsSofic := by
  constructor
  · intro hpar
    by_cases hsp : IsSimpleParry β
    · classical
      obtain ⟨_, N, hN⟩ := isSimpleParry_iff.mp hsp
      exact isSofic_of_dfa_accepts (image_map_val_prefixLanguage_nonCanonicalBetaShift β)
        (simpleParryDFA (max N 1) (le_max_right N 1) (betaExpansion β 1)) <| by
          rw [nonCanonicalBetaShiftSet_eq β]
          exact accepts_simpleParryDFA (le_max_right N 1) (betaExpansion_one_zero_pos hβ)
            (fun k hk ↦ (toLex_shift_betaExpansion_one_lt hβ hk).le)
            (fun k hk ↦ hN k (le_trans (le_max_left _ _) hk))
    · obtain ⟨_, m, n, hn, hper⟩ := isParry_iff.mp hpar
      exact isSofic_of_dfa_accepts (image_map_val_prefixLanguage_nonCanonicalBetaShift β)
        (lothaireDFA m n hn (betaExpansion β 1)) <| by
          rw [nonCanonicalBetaShiftSet_eq β]
          exact accepts_lothaireDFA hn (betaExpansion_one_zero_pos hβ)
            (fun k hk ↦ (toLex_shift_betaExpansion_one_lt hβ hk).le) hper
  · intro hsofic
    exact isParry_def β ▸ ⟨hβ, isUltimatelyPeriodic_of_shiftMax_isSofic
      (fun n ↦ Nat.lt_add_one_iff.mpr (betaExpansion_le_floor (zero_lt_one.trans hβ).le le_rfl n))
      (toLex_shift_betaExpansion_one_le hβ)
      (fun _ ↦ mem_nonCanonicalBetaShift_iff) hsofic⟩

/-- Regularity characterization of `nonCanonicalBetaShift β` (`1 < β`). -/
theorem prop_nonCanonicalBetaShift_isRegular_iff {β : ℝ} (hβ : 1 < β) :
    IsParry β ↔
      Language.IsRegular
        (prefixLanguage (nonCanonicalBetaShift β : Set (ℕ → Fin (Nat.floor β + 1)))) :=
  (prop_nonCanonicalBetaShift_isSofic_iff hβ).trans
    (subshift_isSofic_iff_isRegular_prefixLanguage _)

/-- Canonical counterpart (`\cite[Theorem 7.2.13]{Lothaire2002}`): a real number `β > 1` is a
Parry number if and only if `canonicalBetaShift β` is sofic. -/
theorem canonicalBetaShift_isSofic_iff {β : ℝ} (hβ : 1 < β) :
    IsParry β ↔ (canonicalBetaShift β).IsSofic := by
  constructor
  · intro hpar
    have hqper : InfiniteWord.IsEventuallyPeriodicOneSided (quasiGreedyBetaExpansion β) := by
      by_cases hsp : IsSimpleParry β
      · obtain ⟨p, hp, hper⟩ := (isSimpleParry_iff_isPeriodicOneSided_quasiGreedy hβ).mp hsp
        exact InfiniteWord.isEventuallyPeriodicOneSided_iff.mpr ⟨p, hp, 0, fun k _ ↦ hper k⟩
      · rw [quasiGreedyBetaExpansion_of_not_isSimpleParry hβ hsp]
        exact (isParry_def β ▸ hpar).2
    obtain ⟨n, hn, m, hper⟩ := InfiniteWord.isEventuallyPeriodicOneSided_iff.mp hqper
    exact isSofic_of_dfa_accepts (image_map_val_prefixLanguage_canonicalBetaShift β)
      (lothaireDFA m n hn (quasiGreedyBetaExpansion β)) <| by
        rw [canonicalBetaShiftSet_eq_of_one_lt hβ]
        exact accepts_lothaireDFA hn (one_le_quasiGreedyBetaExpansion_zero hβ)
          (fun k _ ↦ toLex_shift_quasiGreedyBetaExpansion_le hβ k) hper
  · intro hsofic
    by_cases hsp : IsSimpleParry β
    · exact hsp.isParry
    · refine isParry_def β ▸ ⟨hβ, ?_⟩
      rw [← quasiGreedyBetaExpansion_of_not_isSimpleParry hβ hsp]
      exact isUltimatelyPeriodic_of_shiftMax_isSofic (quasiGreedyBetaExpansion_lt_ceil hβ)
        (toLex_shift_quasiGreedyBetaExpansion_le hβ)
        (fun _ ↦ mem_canonicalBetaShift_iff) hsofic

end SoficCharacterization

section Figures1And2Examples

open SymbolicDynamics.FullShift

/-- Figure 1a (`canonicalBase3DFA`) accepts `prefixLanguage (canonicalBetaShift 3)`. -/
theorem accepts_canonicalBase3DFA_prefixLanguage :
    (canonicalBase3DFA.comap Fin.val).accepts =
      prefixLanguage (canonicalBetaShift 3 : Set (ℕ → Fin (Nat.ceil (3 : ℝ)))) :=
  accepts_comap_val_eq_prefixLanguage (image_map_val_prefixLanguage_canonicalBetaShift 3)
    canonicalBase3DFA accepts_canonicalBase3DFA_eq_factors

/-- Figure 1b (`nonCanonicalBase3DFA`) accepts `prefixLanguage (nonCanonicalBetaShift 3)`. -/
theorem accepts_nonCanonicalBase3DFA_prefixLanguage :
    (nonCanonicalBase3DFA.comap Fin.val).accepts =
      prefixLanguage (nonCanonicalBetaShift 3 : Set (ℕ → Fin (Nat.floor (3 : ℝ) + 1))) :=
  accepts_comap_val_eq_prefixLanguage (image_map_val_prefixLanguage_nonCanonicalBetaShift 3)
    nonCanonicalBase3DFA accepts_nonCanonicalBase3DFA_eq_factors

/-- Figure 2a (`canonicalPhiDFA`) accepts `prefixLanguage (canonicalBetaShift Real.goldenRatio)`.
-/
theorem accepts_canonicalPhiDFA_prefixLanguage :
    (canonicalPhiDFA.comap Fin.val).accepts =
      prefixLanguage
        (canonicalBetaShift Real.goldenRatio : Set (ℕ → Fin (Nat.ceil Real.goldenRatio))) :=
  accepts_comap_val_eq_prefixLanguage
    (image_map_val_prefixLanguage_canonicalBetaShift Real.goldenRatio)
    canonicalPhiDFA accepts_canonicalPhiDFA_eq_factors

/-- Figure 2b (`nonCanonicalPhiDFA`) accepts
`prefixLanguage (nonCanonicalBetaShift Real.goldenRatio)`. -/
theorem accepts_nonCanonicalPhiDFA_prefixLanguage :
    (nonCanonicalPhiDFA.comap Fin.val).accepts =
      prefixLanguage
        (nonCanonicalBetaShift Real.goldenRatio :
          Set (ℕ → Fin (Nat.floor Real.goldenRatio + 1))) :=
  accepts_comap_val_eq_prefixLanguage
    (image_map_val_prefixLanguage_nonCanonicalBetaShift Real.goldenRatio)
    nonCanonicalPhiDFA accepts_nonCanonicalPhiDFA_eq_factors

/-- `canonicalBetaShift 3` is sofic (via Figure 1a `canonicalBase3DFA`). -/
theorem canonicalBetaShift_three_isSofic : (canonicalBetaShift 3).IsSofic :=
  isSofic_of_dfa_accepts (image_map_val_prefixLanguage_canonicalBetaShift 3)
    canonicalBase3DFA accepts_canonicalBase3DFA_eq_factors

/-- `nonCanonicalBetaShift 3` is sofic (via Figure 1b `nonCanonicalBase3DFA`). -/
theorem nonCanonicalBetaShift_three_isSofic : (nonCanonicalBetaShift 3).IsSofic :=
  isSofic_of_dfa_accepts (image_map_val_prefixLanguage_nonCanonicalBetaShift 3)
    nonCanonicalBase3DFA accepts_nonCanonicalBase3DFA_eq_factors

/-- `canonicalBetaShift Real.goldenRatio` is sofic (via Figure 2a `canonicalPhiDFA`). -/
theorem canonicalBetaShift_goldenRatio_isSofic : (canonicalBetaShift Real.goldenRatio).IsSofic :=
  isSofic_of_dfa_accepts (image_map_val_prefixLanguage_canonicalBetaShift Real.goldenRatio)
    canonicalPhiDFA accepts_canonicalPhiDFA_eq_factors

/-- `nonCanonicalBetaShift Real.goldenRatio` is sofic (via Figure 2b `nonCanonicalPhiDFA`). -/
theorem nonCanonicalBetaShift_goldenRatio_isSofic :
    (nonCanonicalBetaShift Real.goldenRatio).IsSofic :=
  isSofic_of_dfa_accepts (image_map_val_prefixLanguage_nonCanonicalBetaShift Real.goldenRatio)
    nonCanonicalPhiDFA accepts_nonCanonicalPhiDFA_eq_factors

end Figures1And2Examples

end Papers.arxiv_2202_04938
