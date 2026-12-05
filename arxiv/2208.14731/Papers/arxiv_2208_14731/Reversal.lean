module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rauch, Markus Holzer, "On the
   Accepting State Complexity of Operations on Permutation Automata", arXiv:2208.14731,
   https://arxiv.org/abs/2208.14731, DOI: https://doi.org/10.4204/EPTCS.367.12. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2208_14731.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Papers.arxiv_2208_14731.Foundations

/-!
# Accepting State Complexity of Reversal on Permutation Automata

Formalization of Section 3.6 (`main.tex:757-881`) of Christian Rauch and Markus Holzer,
"On the Accepting State Complexity of Operations on Permutation Automata" (`arXiv:2208.14731`,
DOI: `10.4204/EPTCS.367.12`).

## Main results

* `lem_AR_pfa_property`: **Lemma 23** (`lem:AR-pfa-property`, `main.tex:817-820`) — for every
  finite PFA `A`, the reversal automaton `revPFA A hA` is also a PFA.
* `lem_number_AR_empty_disproof` and `lem_number_AR`: **Lemma 22** (`lem:number-AR`,
  `main.tex:794-798`) — disproof for minimal PFAs with empty accepting set, together with the
  repaired uniform-count theorem under `A.accept.Nonempty`.
* `lem_reversal_number_one_nonminimal_disproof` and `lem_reversal_number_one`: **Lemma 24**
  (`lem:reversal-number-one`, `main.tex:833-837`) — disproof for non-minimal PFAs, together with
  the repaired theorem showing no minimal PFA `A` with `acceptCount A ≥ 2` has reversal accepting
  state complexity `1`.
* `thm_reversal`: **Theorem 25** (`thm:reversal`, `main.tex:847-858`) — exact determination of
  `gRevPFA m` for `m ∈ {0, 1, 2}`, non-equality `gRevPFA m ≠ posNat` for `m ≥ 3`, and separation
  `gRevPFA m ≠ gRev m` for all `m ≥ 1`.
* `reversalMagicConjecture`: **Conjecture 26** (`con:reversal`, `main.tex:868-877`).
-/

public section

namespace Papers.arxiv_2208_14731

open scoped Computability

universe u v

/-! ### Lemma 23: `revPFA` is a permutation automaton (`main.tex:817-827`) -/

/-- **Lemma 23** (`lem:AR-pfa-property`, `main.tex:817-820`):
For every finite permutation automaton `A`, the reversal automaton `revPFA A hA` is also a
permutation automaton. -/
theorem lem_AR_pfa_property {α : Type u} {σ : Type v} [Finite σ]
    (A : DFA α σ) (hA : IsPermutationDFA A) :
    IsPermutationDFA (revPFA A hA) := by
  have := Fintype.ofFinite σ
  rw [isPermutationDFA_iff]
  intro a
  refine Finite.injective_iff_bijective.mp ?_
  intro R₁ R₂ hstep
  dsimp only at hstep
  apply Subtype.ext
  ext q
  obtain ⟨p, hp⟩ := (isPermutationDFA_iff.mp hA a).2 q
  dsimp only at hp
  have h1 : p ∈ ((revPFA A hA).step R₁ a).1 ↔ p ∈ ((revPFA A hA).step R₂ a).1 := by
    rw [hstep]
  rw [mem_revPFA_step, mem_revPFA_step, hp] at h1
  exact h1

/-- Reversing a p-regular language preserves `IsPRegular`. -/
theorem IsPRegular.reverse {α : Type u} {L : Language α} (hL : IsPRegular L) :
    IsPRegular L.reverse := by
  obtain ⟨σ, hfin, A, hA, rfl⟩ := isPRegular_iff.mp hL
  have := Fintype.ofFinite σ
  exact isPRegular_iff.mpr
    ⟨RevPFAState A, inferInstance, revPFA A hA, lem_AR_pfa_property A hA, revPFA_accepts A hA⟩

private theorem IsPermutationDFA.evalFrom_injective {α : Type u} {σ : Type v}
    {M : DFA α σ} (hM : IsPermutationDFA M) (w : List α) :
    Function.Injective (fun q ↦ M.evalFrom q w) := by
  induction w with
  | nil =>
    intro q₁ q₂ h
    simpa using h
  | cons a t ih =>
    intro q₁ q₂ h
    dsimp only at h
    rw [DFA.evalFrom_cons, DFA.evalFrom_cons] at h
    exact (isPermutationDFA_iff.mp hM a).1 (ih h)

/-! ### Lemma 22: Uniform count of reachable states in `A_R` (`main.tex:794-810`) -/

/-- Disproof of the literal statement of **Lemma 22** (`lem:number-AR`, `main.tex:794-798`)
without a nonemptiness hypothesis on the accepting states: the 1-state minimal PFA
`cyclicPFA 1 Nat.zero_lt_one ∅` has `0` reachable states of `revPFA` containing its state `0`,
refuting `∃ x ≥ 1, ...`. -/
theorem lem_number_AR_empty_disproof :
    let A := cyclicPFA 1 Nat.zero_lt_one ∅
    let hA := cyclicPFA_isPermutation 1 Nat.zero_lt_one ∅
    IsMinimalDFA A ∧ IsPermutationDFA A ∧
      ¬ ∃ x : ℕ, 1 ≤ x ∧ ∀ q : Fin 1,
        Nat.card { R : RevPFAState A //
          (∃ w, (revPFA A hA).eval w = R) ∧ q ∈ R.1 } = x := by
  dsimp only
  set A := cyclicPFA 1 Nat.zero_lt_one ∅
  set hA := cyclicPFA_isPermutation 1 Nat.zero_lt_one ∅
  refine ⟨?_, hA, ?_⟩
  · refine (isMinimalDFA_iff_surjective_injective A).mpr ⟨?_, ?_⟩
    · intro q
      refine ⟨[], ?_⟩
      exact Subsingleton.elim _ q
    · intro q₁ q₂ _
      exact Subsingleton.elim q₁ q₂
  · rintro ⟨x, hx1, hx⟩
    have hcard0 := hx ⟨0, Nat.zero_lt_one⟩
    have hemp : IsEmpty { R : RevPFAState A //
        (∃ w, (revPFA A hA).eval w = R) ∧ (⟨0, Nat.zero_lt_one⟩ : Fin 1) ∈ R.1 } := by
      refine ⟨fun ⟨R, _, hmem⟩ ↦ ?_⟩
      have hR0 : R.1.card = 0 := by
        rw [R.2, cyclicPFA_acceptCount]
        simp
      rw [Finset.card_eq_zero.mp hR0] at hmem
      exact Finset.notMem_empty _ hmem
    rw [Nat.card_of_isEmpty] at hcard0
    omega

/-- **Lemma 22** (`lem:number-AR`, `main.tex:794-798`, repaired with `A.accept.Nonempty`):
For every finite minimal permutation automaton `A` with at least one accepting state, there is an
integer `x ≥ 1` such that for every state `q` of `A`, exactly `x` initially reachable states of
`revPFA A hA` contain `q`. -/
theorem lem_number_AR {α : Type u} {σ : Type v} [Finite σ]
    (A : DFA α σ) (hmin : IsMinimalDFA A) (hA : IsPermutationDFA A)
    (hne : A.accept.Nonempty) :
    ∃ x : ℕ, 1 ≤ x ∧ ∀ q : σ,
      Nat.card { R : RevPFAState A //
        (∃ w, (revPFA A hA).eval w = R) ∧ q ∈ R.1 } = x := by
  have := Fintype.ofFinite σ
  let S : σ → Type v := fun q ↦
    { R : RevPFAState A // (∃ w, (revPFA A hA).eval w = R) ∧ q ∈ R.1 }
  have hle : ∀ q₁ q₂ : σ, Nat.card (S q₁) ≤ Nat.card (S q₂) := by
    intro q₁ q₂
    obtain ⟨u, hu⟩ := hmin.strongly_connected hA q₂ q₁
    let f : S q₁ → S q₂ := fun x ↦
      ⟨(revPFA A hA).evalFrom x.1 u.reverse,
        by
          obtain ⟨w, hw⟩ := x.2.1
          refine ⟨w ++ u.reverse, ?_⟩
          change (revPFA A hA).evalFrom (revPFA A hA).start (w ++ u.reverse) = _
          rw [DFA.evalFrom_of_append]
          exact congrArg (fun R ↦ (revPFA A hA).evalFrom R u.reverse) hw,
        by
          rw [mem_revPFA_evalFrom, List.reverse_reverse, hu]
          exact x.2.2⟩
    have hfinj : Function.Injective f := by
      rintro ⟨R₁, h₁, m₁⟩ ⟨R₂, h₂, m₂⟩ hEq
      have hval : (revPFA A hA).evalFrom R₁ u.reverse = (revPFA A hA).evalFrom R₂ u.reverse :=
        congrArg Subtype.val hEq
      exact Subtype.ext ((lem_AR_pfa_property A hA).evalFrom_injective u.reverse hval)
    exact Nat.card_le_card_of_injective f hfinj
  obtain ⟨q₀, hq₀⟩ := hne
  refine ⟨Nat.card (S q₀), ?_, fun q ↦ le_antisymm (hle q q₀) (hle q₀ q)⟩
  have hneS : Nonempty (S q₀) :=
    ⟨⟨(revPFA A hA).start, ⟨[], rfl⟩, (mem_revPFA_start A hA q₀).mpr hq₀⟩⟩
  exact Nat.card_pos

/-! ### Lemma 24: `1` is magic for reversal when `m ≥ 2` (`main.tex:833-837`) -/

/-- If `L` is p-regular with `acceptingStateComplexity L = 1`, then
`acceptingStateComplexity L.reverse = 1`. -/
theorem acceptingStateComplexity_reverse_eq_one_of_eq_one {α : Type u} {L : Language α}
    (hL : IsPRegular L) (h1 : acceptingStateComplexity L = 1) :
    acceptingStateComplexity L.reverse = 1 := by
  obtain ⟨σ, hfin, A, hmin, hA, hacc⟩ := hL.exists_minimal_pfa
  have := Fintype.ofFinite σ
  have hcnt : acceptCount A = 1 := by
    rw [← asc_eq_acceptCount_of_isMinimal hmin hacc, h1]
  have hLne : ∃ w, w ∈ L := by
    by_contra h
    push Not at h
    have hL0 : L = 0 := by
      ext w
      simp [h w]
    rw [hL0, acceptingStateComplexity_zero] at h1
    omega
  obtain ⟨w, hw⟩ := hLne
  have hge : 1 ≤ acceptingStateComplexity L.reverse :=
    one_le_acceptingStateComplexity hL.reverse.isRegular
      ⟨w.reverse, by simpa [Language.mem_reverse] using hw⟩
  have hle : acceptingStateComplexity L.reverse ≤ 1 := by
    calc
      acceptingStateComplexity L.reverse
          ≤ acceptCount (revPFA A hA) := by
            rw [← hacc, ← revPFA_accepts A hA]
            exact acceptingStateComplexity_le (revPFA A hA)
      _ ≤ 1 := by
            rw [acceptCount_eq]
            have hinj : Function.Injective (fun _ : (revPFA A hA).accept ↦ ()) := by
              rintro ⟨R₁, hR₁⟩ ⟨R₂, hR₂⟩ _
              apply Subtype.ext
              apply Subtype.ext
              have hcard1 : R₁.1.card = 1 := by rw [R₁.2, hcnt]
              have hcard2 : R₂.1.card = 1 := by rw [R₂.2, hcnt]
              obtain ⟨a₁, ha₁⟩ := Finset.card_eq_one.mp hcard1
              obtain ⟨a₂, ha₂⟩ := Finset.card_eq_one.mp hcard2
              have hs₁ : A.start ∈ R₁.1 := (mem_revPFA_accept A hA R₁).mp hR₁
              have hs₂ : A.start ∈ R₂.1 := (mem_revPFA_accept A hA R₂).mp hR₂
              rw [ha₁, Finset.mem_singleton] at hs₁
              rw [ha₂, Finset.mem_singleton] at hs₂
              rw [ha₁, ha₂, ← hs₁, ← hs₂]
            exact (Nat.card_le_card_of_injective _ hinj).trans (by simp)
  omega

/-- Disproof of the literal statement of **Lemma 24** (`lem:reversal-number-one`,
`main.tex:833-837`) without a minimality hypothesis on `A`: for every `m ≥ 2`, the non-minimal
`m`-state PFA `cyclicPFA m _ Finset.univ` satisfies `acceptCount A = m`, yet both
`acceptCount (revPFA A hA) = 1` and `acceptingStateComplexity (revPFA A hA).accepts = 1`. -/
theorem lem_reversal_number_one_nonminimal_disproof {m : ℕ} (hm : 2 ≤ m) :
    ∃ (A : DFA Unit (Fin m)) (hA : IsPermutationDFA A),
      acceptCount A = m ∧
      acceptCount (revPFA A hA) = 1 ∧
      acceptingStateComplexity (revPFA A hA).accepts = 1 := by
  have hm0 : 0 < m := by omega
  let A := cyclicPFA m hm0 Finset.univ
  have hA : IsPermutationDFA A := cyclicPFA_isPermutation m hm0 Finset.univ
  have hcnt : acceptCount A = m := by
    rw [cyclicPFA_acceptCount, Finset.card_univ, Fintype.card_fin]
  have hacc_top : A.accepts = ⊤ := by
    ext w
    rw [mem_cyclicPFA_accepts]
    simp only [Finset.mem_univ, true_iff]
    trivial
  have hrev_top : (revPFA A hA).accepts = ⊤ := by
    rw [revPFA_accepts, hacc_top]
    ext w
    simp only [Language.mem_reverse]
    trivial
  refine ⟨A, hA, hcnt, ?_, ?_⟩
  · have hle : acceptCount (revPFA A hA) ≤ 1 := by
      rw [acceptCount_eq]
      have hinj : Function.Injective (fun _ : (revPFA A hA).accept ↦ ()) := by
        rintro ⟨R₁, _⟩ ⟨R₂, _⟩ _
        apply Subtype.ext
        apply Subtype.ext
        have h1 : R₁.1 = Finset.univ :=
          Finset.eq_univ_of_card R₁.1 (by rw [R₁.2, hcnt, Fintype.card_fin])
        have h2 : R₂.1 = Finset.univ :=
          Finset.eq_univ_of_card R₂.1 (by rw [R₂.2, hcnt, Fintype.card_fin])
        rw [h1, h2]
      exact (Nat.card_le_card_of_injective _ hinj).trans (by simp)
    have hge : 1 ≤ acceptCount (revPFA A hA) := by
      have h1 := acceptingStateComplexity_le (revPFA A hA)
      rw [hrev_top, acceptingStateComplexity_top] at h1
      exact h1
    omega
  · rw [hrev_top, acceptingStateComplexity_top]

/-- **Lemma 24** (`lem:reversal-number-one`, `main.tex:833-837`, repaired for minimal PFAs):
For every finite minimal permutation automaton `A` with `acceptCount A ≥ 2`, neither
`acceptingStateComplexity (revPFA A hA).accepts` nor `acceptCount (revPFA A hA)` equals `1`. -/
theorem lem_reversal_number_one {α : Type u} {σ : Type v} [Finite σ]
    (A : DFA α σ) (hmin : IsMinimalDFA A) (hA : IsPermutationDFA A)
    (hm : 2 ≤ acceptCount A) :
    acceptingStateComplexity (revPFA A hA).accepts ≠ 1 ∧
      acceptCount (revPFA A hA) ≠ 1 := by
  have := Fintype.ofFinite σ
  have hL : IsPRegular A.accepts := isPRegular_iff_exists.mpr ⟨σ, inferInstance, A, hA, rfl⟩
  have hasc : acceptingStateComplexity A.accepts = acceptCount A :=
    asc_eq_acceptCount_of_isMinimal hmin rfl
  have hne1 : acceptingStateComplexity (revPFA A hA).accepts ≠ 1 := by
    intro h1
    rw [revPFA_accepts] at h1
    have hrev1 := acceptingStateComplexity_reverse_eq_one_of_eq_one hL.reverse h1
    have hrevrev : A.accepts.reverse.reverse = A.accepts := by
      ext w
      simp
    rw [hrevrev, hasc] at hrev1
    omega
  refine ⟨hne1, ?_⟩
  intro hcnt1
  have hle : acceptingStateComplexity (revPFA A hA).accepts ≤ 1 := by
    calc
      acceptingStateComplexity (revPFA A hA).accepts ≤ acceptCount (revPFA A hA) :=
        acceptingStateComplexity_le (revPFA A hA)
      _ = 1 := hcnt1
  have hLne : ∃ w, w ∈ A.accepts := by
    by_contra h
    push Not at h
    have h0 : A.accepts = 0 := by
      ext w
      simp [h w]
    rw [h0, acceptingStateComplexity_zero] at hasc
    omega
  obtain ⟨w, hw⟩ := hLne
  have hge : 1 ≤ acceptingStateComplexity (revPFA A hA).accepts := by
    rw [revPFA_accepts]
    exact one_le_acceptingStateComplexity hL.reverse.isRegular
      ⟨w.reverse, by simpa [Language.mem_reverse] using hw⟩
  exact hne1 (by omega)

/-! ### Construction for `m = 2` and general DFA separation (`main.tex:841-858`) -/

private def revCycleSwapPFA (k : ℕ) (hk : 3 ≤ k) : DFA Bool (Fin k) where
  step q a :=
    match a with
    | false => ⟨(q.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    | true =>
      if q.val = 0 then ⟨1, by omega⟩
      else if q.val = 1 then ⟨0, by omega⟩
      else q
  start := ⟨0, by omega⟩
  accept := { q : Fin k | q.val = 0 ∨ q.val = 1 }

private theorem revCycleSwapPFA_isPermutation (k : ℕ) (hk : 3 ≤ k) :
    IsPermutationDFA (revCycleSwapPFA k hk) := by
  rw [isPermutationDFA_iff]
  intro a
  cases a with
  | false =>
    refine Finite.injective_iff_bijective.mp ?_
    intro x y hxy
    have hval : (x.val + 1) % k = (y.val + 1) % k := congrArg Fin.val hxy
    ext
    by_cases hx : x.val + 1 < k <;> by_cases hy : y.val + 1 < k
    · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hval
      omega
    · have hy' : y.val + 1 = k := by omega
      rw [Nat.mod_eq_of_lt hx, hy', Nat.mod_self] at hval
      omega
    · have hx' : x.val + 1 = k := by omega
      rw [hx', Nat.mod_self, Nat.mod_eq_of_lt hy] at hval
      omega
    · omega
  | true =>
    refine Function.Involutive.bijective ?_
    intro q
    dsimp only [revCycleSwapPFA]
    by_cases h0 : q.val = 0
    · simp only [h0, ite_true]
      exact Fin.ext h0.symm
    · by_cases h1 : q.val = 1
      · simp only [h1, ite_true]
        exact Fin.ext h1.symm
      · simp only [h0, h1, ite_false]

private theorem revCycleSwapPFA_evalFrom_false (k : ℕ) (hk : 3 ≤ k) (q : Fin k) (t : ℕ) :
    (revCycleSwapPFA k hk).evalFrom q (List.replicate t false) =
      ⟨(q.val + t) % k, Nat.mod_lt _ (by omega)⟩ := by
  induction t generalizing q with
  | zero =>
    ext
    simp [Nat.mod_eq_of_lt q.isLt]
  | succ t ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons, ih]
    ext
    change ((q.val + 1) % k + t) % k = (q.val + (t + 1)) % k
    rw [Nat.mod_add_mod]
    exact congrArg (· % k) (by omega)

private theorem revCycleSwapPFA_isMinimal (k : ℕ) (hk : 3 ≤ k) :
    IsMinimalDFA (revCycleSwapPFA k hk) := by
  let A := revCycleSwapPFA k hk
  refine (isMinimalDFA_iff_surjective_injective A).mpr ⟨?_, ?_⟩
  · intro q
    refine ⟨List.replicate q.val false, ?_⟩
    rw [DFA.eval, revCycleSwapPFA_evalFrom_false]
    ext
    change (0 + q.val) % k = q.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt q.isLt]
  · intro p q hpq
    have hchar : ∀ r : Fin k,
        (r ∈ A.accept ∧ A.step r false ∉ A.accept) ↔ r.val = 1 := by
      intro r
      change (r.val = 0 ∨ r.val = 1) ∧ ¬ ((r.val + 1) % k = 0 ∨ (r.val + 1) % k = 1) ↔ r.val = 1
      constructor
      · rintro ⟨h0 | h1, hnext⟩
        · exfalso
          apply hnext
          right
          rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        · exact h1
      · intro h1
        refine ⟨Or.inr h1, ?_⟩
        rw [h1, Nat.mod_eq_of_lt (by omega)]
        omega
    let t : ℕ := (k + 1 - p.val) % k
    have hp1 : (A.evalFrom p (List.replicate t false)).val = 1 := by
      rw [revCycleSwapPFA_evalFrom_false]
      dsimp only
      have h1 : (p.val + (k + 1 - p.val)) % k = 1 := by
        have : p.val + (k + 1 - p.val) = 1 + 1 * k := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.add_mod_mod]
      exact h1
    have hp_acc : List.replicate t false ∈ A.acceptsFrom p := by
      rw [DFA.mem_acceptsFrom]
      exact ((hchar _).mpr hp1).1
    have hp_nacc : List.replicate (t + 1) false ∉ A.acceptsFrom p := by
      rw [DFA.mem_acceptsFrom, List.replicate_succ', DFA.evalFrom_append_singleton]
      exact ((hchar _).mpr hp1).2
    have hq_acc : List.replicate t false ∈ A.acceptsFrom q := by rwa [← hpq]
    have hq_nacc : List.replicate (t + 1) false ∉ A.acceptsFrom q := by rwa [← hpq]
    rw [DFA.mem_acceptsFrom] at hq_acc
    rw [DFA.mem_acceptsFrom, List.replicate_succ', DFA.evalFrom_append_singleton] at hq_nacc
    have hq1 : (A.evalFrom q (List.replicate t false)).val = 1 :=
      (hchar _).mp ⟨hq_acc, hq_nacc⟩
    rw [revCycleSwapPFA_evalFrom_false] at hq1 hp1
    dsimp only at hq1 hp1
    have hmod : (p.val + t) % k = (q.val + t) % k := hp1.trans hq1.symm
    have ht_lt : t < k := Nat.mod_lt _ (by omega)
    ext
    by_cases hp_lt : p.val + t < k <;> by_cases hq_lt : q.val + t < k
    · rw [Nat.mod_eq_of_lt hp_lt, Nat.mod_eq_of_lt hq_lt] at hmod; omega
    · have : q.val + t = (q.val + t - k) + 1 * k := by omega
      rw [Nat.mod_eq_of_lt hp_lt, this, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · have : p.val + t = (p.val + t - k) + 1 * k := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt hq_lt] at hmod
      omega
    · have hp' : p.val + t = (p.val + t - k) + 1 * k := by omega
      have hq' : q.val + t = (q.val + t - k) + 1 * k := by omega
      rw [hp', hq', Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      omega

private theorem revCycleSwapPFA_acceptCount (k : ℕ) (hk : 3 ≤ k) :
    acceptCount (revCycleSwapPFA k hk) = 2 := by
  let S : Finset (Fin k) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have hS : (revCycleSwapPFA k hk).accept = (S : Set (Fin k)) := by
    ext q
    change (q.val = 0 ∨ q.val = 1) ↔ q ∈ S
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  rw [acceptCount_eq, hS, Nat.card_eq_fintype_card]
  change Fintype.card S = 2
  rw [Fintype.card_coe]
  have hne : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  exact Finset.card_pair hne

private theorem mem_gRevPFA_two_of_two_le {α : ℕ} (hα : 2 ≤ α) : α ∈ gRevPFA 2 := by
  classical
  let k := α + 1
  have hk : 3 ≤ k := by omega
  let A := revCycleSwapPFA k hk
  have hA : IsPermutationDFA A := revCycleSwapPFA_isPermutation k hk
  have hmin : IsMinimalDFA A := revCycleSwapPFA_isMinimal k hk
  have hcntA : acceptCount A = 2 := revCycleSwapPFA_acceptCount k hk
  let AR := revPFA A hA
  have hAR_acc : AR.accepts = A.accepts.reverse := revPFA_accepts A hA
  refine mem_unaryOpRangePFA.mpr
    ⟨Bool, inferInstance, inferInstance, A.accepts,
      isPRegular_iff.mpr ⟨Fin k, inferInstance, A, hA, rfl⟩,
      by rw [asc_eq_acceptCount_of_isMinimal hmin rfl, hcntA], ?_⟩
  rw [← hAR_acc]
  have hk0 : 0 < k := by omega
  have hle : acceptingStateComplexity AR.accepts ≤ α := by
    calc
      acceptingStateComplexity AR.accepts ≤ acceptCount AR := acceptingStateComplexity_le AR
      _ = α := by
        rw [acceptCount_eq]
        let f : Fin α → AR.accept := fun i ↦
          ⟨⟨{⟨0, hk0⟩, ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩}, by
            rw [hcntA]
            exact Finset.card_pair (by simp [Fin.ext_iff])⟩, by
            rw [mem_revPFA_accept]
            exact Finset.mem_insert_self _ _⟩
        have hbij : Function.Bijective f := by
          constructor
          · intro i j hij
            have hset : ({⟨0, hk0⟩, ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩} : Finset (Fin k)) =
                {⟨0, hk0⟩, ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩} :=
              congrArg (fun x : AR.accept ↦ x.1.1) hij
            have hmem : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin k) ∈
                ({⟨0, hk0⟩, ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩} : Finset (Fin k)) := by
              rw [← hset]
              simp
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
            ext
            omega
          · rintro ⟨R, hR⟩
            have h0 : (⟨0, hk0⟩ : Fin k) ∈ R.1 := (mem_revPFA_accept A hA R).mp hR
            have hcard : (R.1.erase ⟨0, hk0⟩).card = 1 := by
              rw [Finset.card_erase_of_mem h0, R.2, hcntA]
            obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard
            have hd_mem : d ∈ R.1.erase ⟨0, hk0⟩ := by rw [hd]; simp
            have hd_ne : d ≠ ⟨0, hk0⟩ := (Finset.mem_erase.mp hd_mem).1
            have hd_lt : d.val < k := d.isLt
            have hd_pos : 1 ≤ d.val := by
              have : d.val ≠ 0 := fun h0' ↦ hd_ne (Fin.ext h0')
              omega
            refine ⟨⟨d.val - 1, by omega⟩, ?_⟩
            apply Subtype.ext
            apply Subtype.ext
            have hsub : d.val - 1 + 1 = d.val := by omega
            have hd_eq : (⟨d.val - 1 + 1, by omega⟩ : Fin k) = d := Fin.ext hsub
            change ({⟨0, hk0⟩, ⟨d.val - 1 + 1, by omega⟩} : Finset (Fin k)) = R.1
            rw [hd_eq, ← Finset.insert_erase h0, hd]
        rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card,
          Fintype.card_fin]
  have hreach : ∀ (d : ℕ), 1 ≤ d → (hdα : d ≤ α) →
      ∃ w : List Bool, (AR.eval w).1 = {⟨0, hk0⟩, ⟨d, by omega⟩} := by
    intro d hd1 hdα
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases hd0 : d = 0
      · subst hd0
        refine ⟨[], ?_⟩
        ext q
        change q ∈ AR.start.1 ↔ q ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin k))
        rw [mem_revPFA_start]
        change (q.val = 0 ∨ q.val = 1) ↔ _
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      · obtain ⟨w, hw⟩ := ih (by omega) (by omega)
        refine ⟨w ++ List.replicate (k - 1) false ++ [true], ?_⟩
        ext q
        rw [DFA.eval, DFA.evalFrom_append_singleton, DFA.evalFrom_of_append,
          mem_revPFA_step, mem_revPFA_evalFrom, List.reverse_replicate,
          revCycleSwapPFA_evalFrom_false, ← DFA.eval, hw]
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        dsimp only [A, revCycleSwapPFA]
        split_ifs with hq0 hq1
        · simp only [hq0]
          have h1 : (1 + (k - 1)) % k = 0 := by
            rw [show 1 + (k - 1) = k by omega, Nat.mod_self]
          simp [h1]
        · simp only [hq1]
          have hne0 : k - 1 ≠ 0 := by omega
          have hned : k - 1 ≠ d := by omega
          simp [hne0, hned, hd0]
        · have hq2 : 2 ≤ q.val := by omega
          have hshift : (q.val + (k - 1)) % k = q.val - 1 := by
            have : q.val + (k - 1) = (q.val - 1) + 1 * k := by omega
            rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rw [hshift]
          omega
  let wOf : Fin α → List Bool := fun i ↦ (hreach (i.val + 1) (by omega) (by omega)).choose
  have hwOf : ∀ i : Fin α,
      (AR.eval (wOf i)).1 = {⟨0, by omega⟩, ⟨i.val + 1, by omega⟩} :=
    fun i ↦ (hreach (i.val + 1) (by omega) (by omega)).choose_spec
  have hmem_AR : ∀ i : Fin α, wOf i ∈ AR.accepts := by
    intro i
    rw [DFA.mem_accepts, mem_revPFA_accept, hwOf i]
    exact Finset.mem_insert_self _ _
  have hdist_ij : ∀ i j : Fin α, i ≠ j →
      AR.accepts.leftQuotient (wOf i) ≠ AR.accepts.leftQuotient (wOf j) := by
    intro i j hij hEq
    let v : List Bool := List.replicate (i.val + 1) false
    have hiff : v ∈ AR.accepts.leftQuotient (wOf i) ↔ v ∈ AR.accepts.leftQuotient (wOf j) := by
      rw [hEq]
    have heval_app : ∀ u : List Bool, AR.eval (u ++ v) = AR.evalFrom (AR.eval u) v := fun u ↦ by
      rw [DFA.eval, DFA.evalFrom_of_append, ← DFA.eval]
    rw [Language.mem_leftQuotient, Language.mem_leftQuotient, DFA.mem_accepts, DFA.mem_accepts,
      heval_app (wOf i), heval_app (wOf j), mem_revPFA_accept, mem_revPFA_accept,
      mem_revPFA_evalFrom, mem_revPFA_evalFrom, hwOf i, hwOf j] at hiff
    have hev : A.evalFrom A.start v.reverse = ⟨i.val + 1, by omega⟩ := by
      simp only [v, List.reverse_replicate]
      rw [revCycleSwapPFA_evalFrom_false]
      ext
      change (0 + (i.val + 1)) % k = i.val + 1
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [hev] at hiff
    have hLtrue : (⟨i.val + 1, by omega⟩ : Fin k) ∈
        ({⟨0, by omega⟩, ⟨i.val + 1, by omega⟩} : Finset (Fin k)) := by simp
    have hRtrue := hiff.mp hLtrue
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hRtrue
    exact hij (Fin.ext (by omega))
  have hwOf_inj : Function.Injective wOf := by
    intro i j hij
    by_contra hne
    exact hdist_ij i j hne (by rw [hij])
  let S : Finset (List Bool) := Finset.univ.image wOf
  have hge : α ≤ acceptingStateComplexity AR.accepts := by
    have hreg : AR.accepts.IsRegular :=
      Language.isRegular_iff.mpr ⟨RevPFAState A, inferInstance, AR, rfl⟩
    have hcardS : S.card = α := by
      rw [Finset.card_image_of_injective _ hwOf_inj, Finset.card_univ, Fintype.card_fin]
    rw [← hcardS]
    refine card_le_acceptingStateComplexity_of_distinguishable hreg S ?_ ?_
    · intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      exact hmem_AR i
    · intro w₁ hw₁ w₂ hw₂ hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw₂
      exact hdist_ij i j (fun hij ↦ hne (by rw [hij]))
  omega

/-- The witness language `{ false :: true^i | i < m }` over `Bool`: it has accepting state
complexity `m`, while its reversal `{ true^i ++ [false] | i < m }` has accepting state
complexity `1`. -/
private def revWitnessLang (m : ℕ) : Language Bool :=
  { w : List Bool | ∃ i : Fin m, w = false :: List.replicate i.val true }

private def revWitnessDFA (m : ℕ) : DFA Bool (Fin (m + 2)) where
  step q a :=
    match a with
    | false =>
      if q.val = 0 then ⟨1, by omega⟩ else ⟨m + 1, by omega⟩
    | true =>
      if h : 1 ≤ q.val ∧ q.val < m then ⟨q.val + 1, by omega⟩ else ⟨m + 1, by omega⟩
  start := ⟨0, by omega⟩
  accept := { q : Fin (m + 2) | 1 ≤ q.val ∧ q.val ≤ m }

private theorem revWitnessDFA_evalFrom_dead (m : ℕ) (w : List Bool) :
    (revWitnessDFA m).evalFrom ⟨m + 1, by omega⟩ w = ⟨m + 1, by omega⟩ := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    rw [DFA.evalFrom_cons]
    have hstep : (revWitnessDFA m).step ⟨m + 1, by omega⟩ a = ⟨m + 1, by omega⟩ := by
      cases a with
      | false => simp [revWitnessDFA]
      | true =>
        dsimp [revWitnessDFA]
        split_ifs
        · omega
        · rfl
    rw [hstep, ih]

private theorem revWitnessDFA_evalFrom_acc (m : ℕ) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (w : List Bool) :
    (revWitnessDFA m).evalFrom ⟨k, by omega⟩ w ∈ (revWitnessDFA m).accept ↔
      ∃ t : ℕ, k + t ≤ m ∧ w = List.replicate t true := by
  induction w generalizing k with
  | nil =>
    constructor
    · intro _
      exact ⟨0, by omega, rfl⟩
    · intro _
      change 1 ≤ k ∧ k ≤ m
      omega
  | cons a rest ih =>
    rw [DFA.evalFrom_cons]
    cases a with
    | false =>
      have hstep : (revWitnessDFA m).step ⟨k, by omega⟩ false = ⟨m + 1, by omega⟩ := by
        dsimp [revWitnessDFA]
        split_ifs with h0
        · omega
        · rfl
      rw [hstep, revWitnessDFA_evalFrom_dead]
      constructor
      · intro h
        change 1 ≤ m + 1 ∧ m + 1 ≤ m at h
        omega
      · rintro ⟨t, _, ht⟩
        cases t with
        | zero => simp at ht
        | succ t' => simp [List.replicate_succ] at ht
    | true =>
      by_cases hlt : k < m
      · have hstep : (revWitnessDFA m).step ⟨k, by omega⟩ true = ⟨k + 1, by omega⟩ := by
          dsimp [revWitnessDFA]
          split_ifs with hcond
          · rfl
          · omega
        rw [hstep, ih (k + 1) (by omega) (by omega)]
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨t + 1, by omega, by simp [List.replicate_succ]⟩
        · rintro ⟨t, ht, hcons⟩
          cases t with
          | zero => simp at hcons
          | succ t' =>
            simp only [List.replicate_succ, List.cons.injEq, true_and] at hcons
            exact ⟨t', by omega, hcons⟩
      · have hstep : (revWitnessDFA m).step ⟨k, by omega⟩ true = ⟨m + 1, by omega⟩ := by
          dsimp [revWitnessDFA]
          split_ifs with hcond
          · omega
          · rfl
        rw [hstep, revWitnessDFA_evalFrom_dead]
        constructor
        · intro h
          change 1 ≤ m + 1 ∧ m + 1 ≤ m at h
          omega
        · rintro ⟨t, ht, hcons⟩
          cases t with
          | zero => simp at hcons
          | succ t' => omega

private theorem revWitnessDFA_accepts (m : ℕ) (hm : 1 ≤ m) :
    (revWitnessDFA m).accepts = revWitnessLang m := by
  ext w
  rw [DFA.mem_accepts, DFA.eval]
  cases w with
  | nil =>
    change (1 ≤ 0 ∧ 0 ≤ m) ↔ ∃ i : Fin m, [] = false :: List.replicate i.val true
    simp
  | cons a rest =>
    rw [DFA.evalFrom_cons]
    cases a with
    | false =>
      have hstep : (revWitnessDFA m).step ⟨0, by omega⟩ false = ⟨1, by omega⟩ := by
        simp [revWitnessDFA]
      change (revWitnessDFA m).evalFrom ((revWitnessDFA m).step ⟨0, by omega⟩ false) rest ∈
        (revWitnessDFA m).accept ↔ _
      rw [hstep, revWitnessDFA_evalFrom_acc m 1 le_rfl hm rest]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, by omega⟩, rfl⟩
      · rintro ⟨i, hi⟩
        simp only [List.cons.injEq, true_and] at hi
        exact ⟨i.val, by omega, hi⟩
    | true =>
      have hstep : (revWitnessDFA m).step ⟨0, by omega⟩ true = ⟨m + 1, by omega⟩ := by
        simp [revWitnessDFA]
      change (revWitnessDFA m).evalFrom ((revWitnessDFA m).step ⟨0, by omega⟩ true) rest ∈
        (revWitnessDFA m).accept ↔ _
      rw [hstep, revWitnessDFA_evalFrom_dead]
      constructor
      · intro h
        change 1 ≤ m + 1 ∧ m + 1 ≤ m at h
        omega
      · rintro ⟨i, hi⟩
        simp at hi

private theorem revWitnessLang_asc (m : ℕ) (hm : 1 ≤ m) :
    (revWitnessLang m).IsRegular ∧ acceptingStateComplexity (revWitnessLang m) = m := by
  have hacc := revWitnessDFA_accepts m hm
  have hreg : (revWitnessLang m).IsRegular :=
    Language.isRegular_iff.mpr ⟨Fin (m + 2), inferInstance, revWitnessDFA m, hacc⟩
  refine ⟨hreg, le_antisymm ?_ ?_⟩
  · calc
      acceptingStateComplexity (revWitnessLang m)
          ≤ acceptCount (revWitnessDFA m) := by
            rw [← hacc]
            exact acceptingStateComplexity_le (revWitnessDFA m)
      _ = m := by
        rw [acceptCount_eq]
        let f : Fin m → (revWitnessDFA m).accept := fun i ↦
          ⟨⟨i.val + 1, by omega⟩, by change 1 ≤ i.val + 1 ∧ i.val + 1 ≤ m; omega⟩
        have hbij : Function.Bijective f := by
          constructor
          · intro i j hij
            have hval : i.val + 1 = j.val + 1 := congrArg (fun x ↦ x.1.val) hij
            exact Fin.ext (by omega)
          · rintro ⟨q, hq1, hqm⟩
            exact ⟨⟨q.val - 1, by omega⟩, Subtype.ext (Fin.ext (by dsimp [f]; omega))⟩
        rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card,
          Fintype.card_fin]
  · let wOf : Fin m → List Bool := fun i ↦ false :: List.replicate i.val true
    have hwOf_inj : Function.Injective wOf := by
      intro i j hij
      have hlen : (wOf i).length = (wOf j).length := congrArg List.length hij
      simp only [wOf, List.length_cons, List.length_replicate] at hlen
      exact Fin.ext (by omega)
    let S : Finset (List Bool) := Finset.univ.image wOf
    have hcardS : S.card = m := by
      rw [Finset.card_image_of_injective _ hwOf_inj, Finset.card_univ, Fintype.card_fin]
    calc
      m = S.card := hcardS.symm
      _ ≤ acceptingStateComplexity (revWitnessLang m) := ?_
    refine card_le_acceptingStateComplexity_of_distinguishable hreg S ?_ ?_
    · intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨i, rfl⟩
    · intro w₁ hw₁ w₂ hw₂ hne hEq
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw₂
      have hij : i.val ≠ j.val := fun h ↦ hne (by rw [Fin.ext h])
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · let v := List.replicate (m - 1 - i.val) true
        have hiff : v ∈ (revWitnessLang m).leftQuotient (wOf i) ↔
            v ∈ (revWitnessLang m).leftQuotient (wOf j) := by rw [hEq]
        rw [Language.mem_leftQuotient, Language.mem_leftQuotient] at hiff
        have hL : wOf i ++ v ∈ revWitnessLang m := by
          refine ⟨⟨m - 1, by omega⟩, ?_⟩
          simp only [wOf, v, List.cons_append, ← List.replicate_add]
          congr 2
          omega
        obtain ⟨r, hr⟩ := hiff.mp hL
        have hlen := congrArg List.length hr
        simp only [wOf, v, List.length_append, List.length_cons, List.length_replicate] at hlen
        omega
      · let v := List.replicate (m - 1 - j.val) true
        have hiff : v ∈ (revWitnessLang m).leftQuotient (wOf i) ↔
            v ∈ (revWitnessLang m).leftQuotient (wOf j) := by rw [hEq]
        rw [Language.mem_leftQuotient, Language.mem_leftQuotient] at hiff
        have hR : wOf j ++ v ∈ revWitnessLang m := by
          refine ⟨⟨m - 1, by omega⟩, ?_⟩
          simp only [wOf, v, List.cons_append, ← List.replicate_add]
          congr 2
          omega
        obtain ⟨r, hr⟩ := hiff.mpr hR
        have hlen := congrArg List.length hr
        simp only [wOf, v, List.length_append, List.length_cons, List.length_replicate] at hlen
        omega

private def revWitnessRevDFA (m : ℕ) : DFA Bool (Fin (m + 2)) where
  step q a :=
    match a with
    | true =>
      if h : q.val + 1 < m then ⟨q.val + 1, by omega⟩ else ⟨m + 1, by omega⟩
    | false =>
      if q.val < m then ⟨m, by omega⟩ else ⟨m + 1, by omega⟩
  start := ⟨0, by omega⟩
  accept := {⟨m, by omega⟩}

private theorem revWitnessRevDFA_evalFrom_dead (m : ℕ) (w : List Bool) :
    (revWitnessRevDFA m).evalFrom ⟨m + 1, by omega⟩ w = ⟨m + 1, by omega⟩ := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    rw [DFA.evalFrom_cons]
    have hstep : (revWitnessRevDFA m).step ⟨m + 1, by omega⟩ a = ⟨m + 1, by omega⟩ := by
      cases a with
      | false =>
        dsimp [revWitnessRevDFA]
        split_ifs
        · omega
        · rfl
      | true =>
        dsimp [revWitnessRevDFA]
        split_ifs
        · omega
        · rfl
    rw [hstep, ih]

private theorem revWitnessRevDFA_evalFrom_state (m : ℕ) (k : ℕ) (hk : k < m) (w : List Bool) :
    (revWitnessRevDFA m).evalFrom ⟨k, by omega⟩ w ∈ (revWitnessRevDFA m).accept ↔
      ∃ t : ℕ, k + t < m ∧ w = List.replicate t true ++ [false] := by
  induction w generalizing k with
  | nil =>
    constructor
    · intro h
      change (⟨k, by omega⟩ : Fin (m + 2)) = ⟨m, by omega⟩ at h
      have hval := congrArg Fin.val h
      dsimp only at hval
      omega
    · rintro ⟨t, _, ht⟩
      have := congrArg List.length ht
      simp at this
  | cons a rest ih =>
    rw [DFA.evalFrom_cons]
    cases a with
    | false =>
      have hstep : (revWitnessRevDFA m).step ⟨k, by omega⟩ false = ⟨m, by omega⟩ := by
        simp [revWitnessRevDFA, hk]
      rw [hstep]
      cases rest with
      | nil =>
        constructor
        · intro _
          exact ⟨0, by omega, rfl⟩
        · intro _
          rfl
      | cons b rest' =>
        rw [DFA.evalFrom_cons]
        have hstep2 : (revWitnessRevDFA m).step ⟨m, by omega⟩ b = ⟨m + 1, by omega⟩ := by
          cases b with
          | false =>
            dsimp [revWitnessRevDFA]
            split_ifs
            · omega
            · rfl
          | true =>
            dsimp [revWitnessRevDFA]
            split_ifs
            · omega
            · rfl
        rw [hstep2, revWitnessRevDFA_evalFrom_dead]
        constructor
        · intro h
          change (⟨m + 1, by omega⟩ : Fin (m + 2)) = ⟨m, by omega⟩ at h
          have hval := congrArg Fin.val h
          dsimp only at hval
          omega
        · rintro ⟨t, _, ht⟩
          cases t with
          | zero => simp at ht
          | succ t' => simp [List.replicate_succ] at ht
    | true =>
      by_cases hlt : k + 1 < m
      · have hstep : (revWitnessRevDFA m).step ⟨k, by omega⟩ true = ⟨k + 1, by omega⟩ := by
          simp [revWitnessRevDFA, hlt]
        rw [hstep, ih (k + 1) hlt]
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨t + 1, by omega, by simp [List.replicate_succ]⟩
        · rintro ⟨t, ht, hcons⟩
          cases t with
          | zero => simp at hcons
          | succ t' =>
            simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at hcons
            exact ⟨t', by omega, hcons⟩
      · have hstep : (revWitnessRevDFA m).step ⟨k, by omega⟩ true = ⟨m + 1, by omega⟩ := by
          simp [revWitnessRevDFA, hlt]
        rw [hstep, revWitnessRevDFA_evalFrom_dead]
        constructor
        · intro h
          change (⟨m + 1, by omega⟩ : Fin (m + 2)) = ⟨m, by omega⟩ at h
          have hval := congrArg Fin.val h
          dsimp only at hval
          omega
        · rintro ⟨t, ht, hcons⟩
          cases t with
          | zero => simp at hcons
          | succ t' => omega

private theorem revWitnessLang_reverse_asc (m : ℕ) (hm : 1 ≤ m) :
    (revWitnessLang m).reverse.IsRegular ∧
      acceptingStateComplexity (revWitnessLang m).reverse = 1 := by
  have hacc : (revWitnessRevDFA m).accepts = (revWitnessLang m).reverse := by
    ext w
    rw [DFA.mem_accepts, DFA.eval]
    change (revWitnessRevDFA m).evalFrom ⟨0, by omega⟩ w ∈ (revWitnessRevDFA m).accept ↔
      w ∈ (revWitnessLang m).reverse
    rw [revWitnessRevDFA_evalFrom_state m 0 (by omega) w, Language.mem_reverse]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨t, by omega⟩, ?_⟩
      simp [List.reverse_replicate]
    · rintro ⟨i, hi⟩
      refine ⟨i.val, by omega, ?_⟩
      have hrev := congrArg List.reverse hi
      simpa [List.reverse_replicate] using hrev
  have hreg : (revWitnessLang m).reverse.IsRegular :=
    Language.isRegular_iff.mpr ⟨Fin (m + 2), inferInstance, revWitnessRevDFA m, hacc⟩
  refine ⟨hreg, le_antisymm ?_ ?_⟩
  · calc
      acceptingStateComplexity (revWitnessLang m).reverse
          ≤ acceptCount (revWitnessRevDFA m) := by
            rw [← hacc]
            exact acceptingStateComplexity_le (revWitnessRevDFA m)
      _ = 1 := by
            rw [acceptCount_eq]
            change Nat.card ({⟨m, by omega⟩} : Set (Fin (m + 2))) = 1
            simp
  · refine one_le_acceptingStateComplexity hreg ⟨[false], ?_⟩
    rw [Language.mem_reverse]
    exact ⟨⟨0, by omega⟩, rfl⟩

/-! ### Theorem 25 and Conjecture 26 (`main.tex:847-878`) -/

/-- **Theorem 25** (`thm:reversal`, `main.tex:847-858`):
Exact characterization of `gRevPFA m` for `m ∈ {0, 1, 2}`, non-equality `gRevPFA m ≠ posNat`
for `m ≥ 3`, and separation `gRevPFA m ≠ gRev m` for all `m ≥ 1`. -/
theorem thm_reversal :
    gRevPFA 0 = {0} ∧
    gRevPFA 1 = {1} ∧
    gRevPFA 2 = posNatGe 2 ∧
    (∀ m, 3 ≤ m → gRevPFA m ≠ posNat) ∧
    (∀ m, 1 ≤ m → gRevPFA m ≠ gRev m) := by
  have h0 : gRevPFA 0 = {0} := by
    ext r
    simp only [mem_unaryOpRangePFA, Set.mem_singleton_iff]
    constructor
    · rintro ⟨α, _, _, L, hL, h0, rfl⟩
      have hL0 : L = 0 := (acceptingStateComplexity_eq_zero_iff hL.isRegular).mp h0
      rw [hL0]
      have hrev0 : (0 : Language α).reverse = 0 := by
        ext w
        simp
      rw [hrev0, acceptingStateComplexity_zero]
    · rintro rfl
      refine ⟨Unit, inferInstance, inferInstance, 0, isPRegular_zero,
        acceptingStateComplexity_zero, ?_⟩
      have hrev0 : (0 : Language Unit).reverse = 0 := by
        ext w
        simp
      rw [hrev0, acceptingStateComplexity_zero]
  have h1 : gRevPFA 1 = {1} := by
    ext r
    simp only [mem_unaryOpRangePFA, Set.mem_singleton_iff]
    constructor
    · rintro ⟨α, _, _, L, hL, hL1, rfl⟩
      exact acceptingStateComplexity_reverse_eq_one_of_eq_one hL hL1
    · rintro rfl
      refine ⟨Unit, inferInstance, inferInstance, ⊤, isPRegular_top,
        acceptingStateComplexity_top, ?_⟩
      have hrevtop : (⊤ : Language Unit).reverse = ⊤ := by
        ext w
        simp only [Language.mem_reverse]
        trivial
      rw [hrevtop, acceptingStateComplexity_top]
  have hnot1 : ∀ m, 2 ≤ m → 1 ∉ gRevPFA m := by
    intro m hm hmem
    obtain ⟨α, _, _, L, hL, hmL, hrev1⟩ := mem_unaryOpRangePFA.mp hmem
    obtain ⟨σ, hfin, A, hmin, hA, hacc⟩ := hL.exists_minimal_pfa
    have hcnt : acceptCount A = m := by
      rw [← asc_eq_acceptCount_of_isMinimal hmin hacc, hmL]
    have hneq := (lem_reversal_number_one A hmin hA (by omega)).1
    rw [revPFA_accepts, hacc] at hneq
    exact hneq hrev1
  have h2 : gRevPFA 2 = posNatGe 2 := by
    ext r
    constructor
    · intro hr
      obtain ⟨α, _, _, L, hL, hL2, rfl⟩ := mem_unaryOpRangePFA.mp hr
      have hne1 : acceptingStateComplexity L.reverse ≠ 1 := fun h1' ↦
        hnot1 2 le_rfl (mem_unaryOpRangePFA.mpr ⟨α, ‹_›, ‹_›, L, hL, hL2, h1'⟩)
      have hLne : ∃ w, w ∈ L := by
        by_contra h
        push Not at h
        have hL0 : L = 0 := by
          ext w
          simp [h w]
        rw [hL0, acceptingStateComplexity_zero] at hL2
        omega
      obtain ⟨w, hw⟩ := hLne
      have hge1 : 1 ≤ acceptingStateComplexity L.reverse :=
        one_le_acceptingStateComplexity hL.reverse.isRegular
          ⟨w.reverse, by simpa [Language.mem_reverse] using hw⟩
      exact Set.mem_Ici.mpr (by omega)
    · intro hr
      exact mem_gRevPFA_two_of_two_le (Set.mem_Ici.mp hr)
  refine ⟨h0, h1, h2, ?_, ?_⟩
  · intro m hm heq
    have h1in : 1 ∈ posNat := Set.mem_Ici.mpr le_rfl
    rw [← heq] at h1in
    exact hnot1 m (by omega) h1in
  · intro m hm heq
    by_cases hm1 : m = 1
    · subst hm1
      have h2in : 2 ∈ gRev 1 := by
        have hrev2 := revWitnessLang_reverse_asc 2 (by omega)
        have h2asc := revWitnessLang_asc 2 (by omega)
        refine mem_unaryOpRange.mpr
          ⟨Bool, inferInstance, inferInstance, (revWitnessLang 2).reverse, hrev2.1, hrev2.2, ?_⟩
        have hrr : (revWitnessLang 2).reverse.reverse = revWitnessLang 2 := by
          ext w
          simp
        rw [hrr]
        exact h2asc.2
      rw [← heq, h1] at h2in
      simp at h2in
    · have hm2 : 2 ≤ m := by omega
      have h1in : 1 ∈ gRev m := by
        have hreg := revWitnessLang_asc m hm
        have hrev := revWitnessLang_reverse_asc m hm
        exact mem_unaryOpRange.mpr
          ⟨Bool, inferInstance, inferInstance, revWitnessLang m, hreg.1, hreg.2, hrev.2⟩
      rw [← heq] at h1in
      exact hnot1 m hm2 h1in

/-- **Conjecture 26** (`con:reversal`, `main.tex:868-877`):
For every `m : ℕ`, `gRevPFA m` equals `{0}` if `m = 0`, `{1}` if `m = 1`, and `posNatGe 2` if
`m ≥ 2`. -/
public def reversalMagicConjecture : Prop :=
  ∀ m : ℕ, gRevPFA m =
    if m = 0 then {0}
    else if m = 1 then {1}
    else posNatGe 2

end Papers.arxiv_2208_14731
