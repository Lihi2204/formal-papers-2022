module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Some Tribonacci
   Conjectures", arXiv:2210.03996v1, https://arxiv.org/abs/2210.03996v1. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.TribonacciWord
public import Mathlib.Computability.DFA
public import Papers.arxiv_2210_03996.Defs
public import Papers.arxiv_2210_03996.SynchronizedAutomata

/-!
# Tribonacci-Automaticity of `β` and `γ` (Theorem 11)

This module proves Theorem 11 of Section 5 of Jeffrey Shallit, *Some Tribonacci Conjectures*
(`arXiv:2210.03996v1`, 2022-10-08): the characteristic sequences `betaSeq` (`β`, OEIS A305385)
and `gammaSeq` (`γ`, OEIS A305386) of `gameX` and `gameY` are Tribonacci-automatic
(`IsTribAutomatic`), and a DFAO for `gammaSeq` is obtained directly from a DFAO for `betaSeq` by
flipping the output of every state except the initial state (`state 0`) between `0` and `1`.

## Main declarations

* `Papers.arxiv_2210_03996.Qxaut`, `Papers.arxiv_2210_03996.betaProjDFA`: subset-construction
  projection of `xautDFA` onto its second coordinate.
* `Papers.arxiv_2210_03996.betaDFAO`, `Papers.arxiv_2210_03996.gammaDFAO`: Tribonacci DFAOs
  for `betaSeq` and `gammaSeq`, where `gammaDFAO` differs from `betaDFAO` by flipping non-start
  state outputs.
* `Papers.arxiv_2210_03996.isTribAutomatic_betaSeq`,
  `Papers.arxiv_2210_03996.isTribAutomatic_gammaSeq`: Theorem 11.

## Source correspondence

Corresponds to Section 5 Theorem 11 and Figure 2 discussion (lines 511–534) of Jeffrey Shallit,
*Some Tribonacci Conjectures*, `arXiv:2210.03996v1` (2022-10-08).

## Formalization Notes

None (in line 512 of `trib1-arxiv.tex`, `\gamma(n) = 1` in the definition of `\beta` is a minor
letter typo for `\beta(n) = 1`; the intended sequences are `betaSeq` and `gammaSeq`).
-/

@[expose] public section

namespace Papers.arxiv_2210_03996

/-- State space of `xautDFA`. -/
abbrev Qxaut : Type := Fin 4 × Fin 4 × Option (Fin boxX.length) × (Bool × Fin 3)

/-- Subset-construction DFA over `Bool` projecting `xautDFA` onto its second coordinate `z`. -/
def betaProjDFA : DFA Bool (Finset Qxaut) where
  step S bz := S.biUnion fun q ↦ {xautDFA.step q (false, bz), xautDFA.step q (true, bz)}
  start := {xautDFA.start}
  accept := {S | ∃ q ∈ S, q ∈ xautDFA.accept}

private lemma mem_eval_betaProjDFA_iff (z : List Bool) (q : Qxaut) :
    q ∈ betaProjDFA.eval z ↔ ∃ w : List Bool, w.length = z.length ∧ xautDFA.eval (w.zip z) = q := by
  induction z using List.reverseRecOn generalizing q with
  | nil =>
    simp only [DFA.eval_nil, betaProjDFA, Finset.mem_singleton, List.length_nil]
    constructor
    · rintro rfl; exact ⟨[], rfl, rfl⟩
    · rintro ⟨w, hw0, hq⟩
      obtain rfl : w = [] := List.length_eq_zero_iff.mp hw0
      exact hq.symm
  | append_singleton z bz ih =>
    rw [DFA.eval_append_singleton]
    change q ∈ (betaProjDFA.eval z).biUnion
        (fun s ↦ {xautDFA.step s (false, bz), xautDFA.step s (true, bz)}) ↔ _
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨s, hs, hqs⟩
      obtain ⟨w, hlen, rfl⟩ := (ih s).mp hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqs
      rcases hqs with rfl | rfl
      · refine ⟨w ++ [false], by simp [hlen], ?_⟩
        rw [List.zip_append hlen,
          show ([false].zip [bz] : List (Bool × Bool)) = [(false, bz)] from rfl,
          DFA.eval_append_singleton]
      · refine ⟨w ++ [true], by simp [hlen], ?_⟩
        rw [List.zip_append hlen,
          show ([true].zip [bz] : List (Bool × Bool)) = [(true, bz)] from rfl,
          DFA.eval_append_singleton]
    · rintro ⟨w', hlen', hq⟩
      have hne : w' ≠ [] := by intro hnil; simp [hnil] at hlen'
      have hex : ∃ w bw, w' = w ++ [bw] := by
        induction w' using List.reverseRecOn with
        | nil => contradiction
        | append_singleton w bw _ => exact ⟨w, bw, rfl⟩
      obtain ⟨w, bw, rfl⟩ := hex
      have hlen : w.length = z.length := by simpa using hlen'
      rw [List.zip_append hlen,
        show ([bw].zip [bz] : List (Bool × Bool)) = [(bw, bz)] from rfl,
        DFA.eval_append_singleton] at hq
      refine ⟨xautDFA.eval (w.zip z), (ih _).mpr ⟨w, hlen, rfl⟩, ?_⟩
      cases bw <;> simp [← hq]

private lemma tribRep_length_le_of_le {i n : ℕ} (hi : i ≤ n) :
    i.tribRep.length ≤ n.tribRep.length := by
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · simp
  · by_contra! hlt
    have hne : i.tribRep ≠ [] := Nat.tribRep_ne_nil_iff.mpr hipos
    have hle : Nat.trib (i.tribRep.length + 1) ≤ i := by
      have h := List.trib_length_add_one_le_tribVal (Nat.isTribRep_tribRep i) hne
      simpa [Nat.tribVal_tribRep] using h
    have hlt_n : n < Nat.trib (n.tribRep.length + 2) := by
      simpa [Nat.tribVal_tribRep] using List.tribVal_lt_trib_length_add_two (Nat.no111_tribRep n)
    have hmono : Nat.trib (n.tribRep.length + 2) ≤ Nat.trib (i.tribRep.length + 1) :=
      Nat.trib_mono (by omega)
    omega

private lemma mem_accepts_betaProjDFA_tribRep (n : ℕ) :
    n.tribRep ∈ betaProjDFA.accepts ↔ n ∈ Set.range gameX := by
  rw [DFA.mem_accepts]
  change (∃ q ∈ betaProjDFA.eval n.tribRep, q ∈ xautDFA.accept) ↔ n ∈ Set.range gameX
  simp only [mem_eval_betaProjDFA_iff]
  constructor
  · rintro ⟨q, ⟨w, hlen, rfl⟩, hacc⟩
    have hzip : w.zip n.tribRep ∈ xautDFA.accepts := hacc
    rw [mem_accepts_xautDFA_iff, List.map_fst_zip hlen.le, List.map_snd_zip hlen.symm.le,
      Nat.tribVal_tribRep] at hzip
    exact ⟨w.tribVal, hzip.2.2.symm⟩
  · rintro ⟨i, hi⟩
    have hlen : i.tribRep.length ≤ n.tribRep.length := tribRep_length_le_of_le (hi ▸ le_gameX i)
    let w := List.replicate (n.tribRep.length - i.tribRep.length) false ++ i.tribRep
    have hwlen : w.length = n.tribRep.length := by simp [w]; omega
    have hwno : w.No111 := (List.no111_replicate_false_append _ _).2 (Nat.no111_tribRep i)
    have hwval : w.tribVal = i := by simp [w]
    have hzip : w.zip n.tribRep ∈ xautDFA.accepts := by
      rw [mem_accepts_xautDFA_iff, List.map_fst_zip hwlen.le, List.map_snd_zip hwlen.symm.le,
        hwval, Nat.tribVal_tribRep]
      exact ⟨hwno, Nat.no111_tribRep n, hi.symm⟩
    exact ⟨xautDFA.eval (w.zip n.tribRep), ⟨w, hwlen, rfl⟩, hzip⟩

/-- Tribonacci DFAO computing `betaSeq`, pairing `betaProjDFA` with a `hasOne : Bool` bit so the
start state is never re-entered on positive representations. -/
noncomputable def betaDFAO : TauCeti.DFAO Bool (Finset Qxaut × Bool) (Fin 2) where
  step q b := (betaProjDFA.step q.1 b, q.2 || b)
  start := (betaProjDFA.start, false)
  output q := @ite _ (q.1 ∈ betaProjDFA.accept) (Classical.propDecidable _) 1 0

/-- Tribonacci DFAO computing `gammaSeq`, obtained from `betaDFAO` by flipping the output of every
state except the start state (`state 0`) from `0` to `1` and vice versa (Section 5, lines
531–533). -/
noncomputable def gammaDFAO : TauCeti.DFAO Bool (Finset Qxaut × Bool) (Fin 2) where
  step := betaDFAO.step
  start := betaDFAO.start
  output q :=
    @ite _ (q = betaDFAO.start) (Classical.propDecidable _)
      (betaDFAO.output q) (1 - betaDFAO.output q)

private lemma eval_betaDFAO (w : List Bool) :
    betaDFAO.eval w = (betaProjDFA.eval w, decide (true ∈ w)) := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [TauCeti.DFAO.eval_nil, DFA.eval_nil]
    rfl
  | append_singleton w b ih =>
    rw [TauCeti.DFAO.eval_append_singleton, ih]
    cases b <;> simp [betaDFAO, DFA.eval_append_singleton]

private lemma eval_gammaDFAO (w : List Bool) :
    gammaDFAO.eval w = betaDFAO.eval w := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [TauCeti.DFAO.eval_nil, TauCeti.DFAO.eval_nil]
    rfl
  | append_singleton w b ih =>
    rw [TauCeti.DFAO.eval_append_singleton, TauCeti.DFAO.eval_append_singleton, ih]
    rfl

private lemma tribVal_pos_iff_mem_true_rep {w : List Bool} : 0 < w.tribVal ↔ true ∈ w := by
  induction w with
  | nil => simp [List.tribVal_nil]
  | cons b u ih =>
    cases b
    · simpa [List.tribVal_false_cons] using ih
    · simp only [List.tribVal_true_cons, List.mem_cons, true_or, iff_true]
      have hpos : 0 < Nat.trib (u.length + 2) := Nat.trib_pos (by omega)
      omega

/-- `betaDFAO` computes `betaSeq n` on `n.tribRep` for every `n : ℕ`. -/
theorem betaDFAO_output_eval_tribRep (n : ℕ) :
    betaSeq n = betaDFAO.output (betaDFAO.eval n.tribRep) := by
  rw [eval_betaDFAO]
  change betaSeq n =
    @ite _ (betaProjDFA.eval n.tribRep ∈ betaProjDFA.accept) (Classical.propDecidable _) 1 0
  split_ifs with ha
  · exact (betaSeq_eq_one_iff n).mpr ((mem_accepts_betaProjDFA_tribRep n).mp ha)
  · exact (betaSeq_eq_zero_iff n).mpr fun h ↦ ha ((mem_accepts_betaProjDFA_tribRep n).mpr h)

/-- `gammaDFAO` computes `gammaSeq n` on `n.tribRep` for every `n : ℕ`. -/
theorem gammaDFAO_output_eval_tribRep (n : ℕ) :
    gammaSeq n = gammaDFAO.output (gammaDFAO.eval n.tribRep) := by
  rw [eval_gammaDFAO]
  change gammaSeq n =
    @ite _ (betaDFAO.eval n.tribRep = betaDFAO.start) (Classical.propDecidable _)
      (betaDFAO.output (betaDFAO.eval n.tribRep)) (1 - betaDFAO.output (betaDFAO.eval n.tribRep))
  split_ifs with hstart
  · have hzero : n = 0 := by
      by_contra hnz
      have hpos : 0 < n := Nat.pos_of_ne_zero hnz
      have ht : true ∈ n.tribRep :=
        tribVal_pos_iff_mem_true_rep.mp (by simpa [Nat.tribVal_tribRep] using hpos)
      rw [eval_betaDFAO] at hstart
      have hsnd : decide (true ∈ n.tribRep) = false := congrArg Prod.snd hstart
      simp [ht] at hsnd
    subst hzero
    rw [← betaDFAO_output_eval_tribRep 0]
    simp
  · have hn : 1 ≤ n := by
      by_contra! hlt
      obtain rfl : n = 0 := by omega
      rw [Nat.tribRep_zero, TauCeti.DFAO.eval_nil] at hstart
      exact hstart rfl
    rw [← betaDFAO_output_eval_tribRep n, gammaSeq_eq_one_sub_betaSeq hn]

/-- **Theorem 11(a)**: `betaSeq` is Tribonacci-automatic. -/
theorem isTribAutomatic_betaSeq : IsTribAutomatic betaSeq :=
  isTribAutomatic_of_dfao betaDFAO betaDFAO_output_eval_tribRep

/-- **Theorem 11(b)**: `gammaSeq` is Tribonacci-automatic. -/
theorem isTribAutomatic_gammaSeq : IsTribAutomatic gammaSeq :=
  isTribAutomatic_of_dfao gammaDFAO gammaDFAO_output_eval_tribRep

end Papers.arxiv_2210_03996
