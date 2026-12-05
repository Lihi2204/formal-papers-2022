module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2210_08543.BrownianMeander
public import Papers.arxiv_2210_08543.LatticeUniqueness

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Uniqueness and Ergodicity of Pitman's Brownian Meander (`arXiv:2210.08543`)

Lean 4 formalization of uniqueness, tail-ergodicity, and `λ ≥ 1/2` classification on
`latticeSequences (Fin 2)` in Sections 2 and 3.2 of A. M. Vershik, *One-dimensional central
measures on numberings of ordered sets* (`arXiv:2210.08543v1`,
`main.tex`, lines 187–188 and 202, before `\end{document}`), under
standard Lean axioms, deriving limiting empirical frequencies (`empiricalFreq μ`) unconditionally
from centrality and tail ergodicity (`ErgodicFrequencies.lean`):

- `eq_meanderMeasure_of_isLatticeCentral_isTailErgodic`: any tail-ergodic lattice-central
  probability measure on `ℕ → Fin 2` with `empiricalFreq μ 1 = 1 / 2` equals `meanderMeasure`.
- `isTailErgodic_meanderMeasure`: Pitman's discrete Brownian meander `meanderMeasure` is tail
  ergodic.
- `existsUnique_latticeCentral_fairFin2` and `existsUnique_latticeCentral_fin2_ge_half`:
  uniqueness on `Fin 2` for `λ = 1 / 2` and unified classification for all `1 / 2 ≤ Λ 1 ≤ 1`.
- `meanderMeasure_ne_latticeBernoulliMeasure`: `meanderMeasure` is distinct from every conditioned
  Bernoulli measure `latticeBernoulliMeasure hΛ`, showing comparable-element ties fall outside the
  positive-Bernoulli stratum of Step 2 in `main.tex` (lines 181–183).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08543

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Topology

section BallotRatio

private theorem tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ℕ → ι → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (fun n ↦ f n i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f n i) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_prod_finset {ι : Type*} (s : Finset ι) {f : ℕ → ι → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (fun n ↦ f n i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∏ i ∈ s, f n i) atTop (𝓝 (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem choose_succ_le_of_le_two_mul_add_one : ∀ {n r : ℕ}, n ≤ 2 * r + 1 →
    Nat.choose n (r + 1) ≤ Nat.choose n r
  | 0, _, _ => by simp
  | n + 1, 0, hr => by
    have hn0 : n = 0 := by omega
    subst hn0; simp
  | n + 1, r + 1, hr => by
    rcases eq_or_lt_of_le hr with heq | hlt
    · rw [heq, Nat.choose_symm_half (r + 1)]
    · rw [Nat.choose_succ_succ, Nat.choose_succ_succ]
      rcases eq_or_lt_of_le (show n + 1 ≤ 2 * (r + 1) by omega) with heq2 | hlt2
      · have hn : n = 2 * r + 1 := by omega
        subst hn
        have hsym := Nat.choose_symm_half r
        have h2 := choose_succ_le_of_le_two_mul_add_one (n := 2 * r + 1) (r := r + 1) (by omega)
        simp only [Nat.succ_eq_add_one] at *
        omega
      · have h1 := choose_succ_le_of_le_two_mul_add_one (n := n) (r := r) (by omega)
        have h2 := choose_succ_le_of_le_two_mul_add_one (n := n) (r := r + 1) (by omega)
        simp only [Nat.succ_eq_add_one] at *
        omega

private theorem choose_le_of_le_add {r a b : ℕ} (hab : a ≤ b) (hr : r ≤ a + b) :
    Nat.choose r b ≤ Nat.choose r a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a + (d + 1) = (a + d) + 1 by omega] at hr ⊢
    rcases eq_or_lt_of_le (show r ≤ a + (a + d) + 1 by omega) with heq | hlt
    · rw [heq, Nat.choose_symm_of_eq_add (by omega : a + (a + d) + 1 = (a + d + 1) + a)]
    · exact le_trans (choose_succ_le_of_le_two_mul_add_one (by omega)) (ih (by omega))

private def shiftedBallotFormula (h₀ r q : ℕ) : ℕ :=
  if r ≤ 2 * q + h₀ then Nat.choose r q - Nat.choose r (q + h₀ + 1) else 0

private theorem shiftedBallotFormula_succ (h₀ r q : ℕ) :
    shiftedBallotFormula h₀ (r + 1) q =
      if r + 1 ≤ 2 * q + h₀ then
        shiftedBallotFormula h₀ r q +
          (if 1 ≤ q then shiftedBallotFormula h₀ r (q - 1) else 0)
      else 0 := by
  by_cases hle : r + 1 ≤ 2 * q + h₀
  · simp only [shiftedBallotFormula, hle, ↓reduceIte, show r ≤ 2 * q + h₀ by omega]
    have hle_q : r.choose (q + h₀ + 1) ≤ r.choose q :=
      choose_le_of_le_add (by omega) (by omega)
    by_cases hq1 : 1 ≤ q
    · simp only [hq1, ↓reduceIte]
      have hq_eq : q = (q - 1) + 1 := by omega
      by_cases hpre : r ≤ 2 * (q - 1) + h₀
      · simp only [hpre, ↓reduceIte]
        have hle_p : r.choose (q - 1 + h₀ + 1) ≤ r.choose (q - 1) :=
          choose_le_of_le_add (by omega) (by omega)
        conv_lhs => rw [hq_eq]
        rw [Nat.choose_succ_succ r (q - 1),
          show q - 1 + 1 + h₀ + 1 = (q - 1 + h₀ + 1) + 1 by omega,
          Nat.choose_succ_succ r (q - 1 + h₀ + 1)]
        simp only [Nat.succ_eq_add_one]
        have heq1 : q - 1 + h₀ + 1 = q + h₀ := by omega
        have heq2 : q - 1 + 1 = q := by omega
        rw [heq1] at hle_p ⊢
        rw [heq2]
        omega
      · simp only [hpre, ↓reduceIte, add_zero]
        have hr_eq : r = (q - 1) + (q + h₀) := by omega
        have hsym : r.choose (q - 1) = r.choose (q + h₀) :=
          Nat.choose_symm_of_eq_add hr_eq
        conv_lhs => rw [hq_eq]
        rw [Nat.choose_succ_succ r (q - 1),
          show q - 1 + 1 + h₀ + 1 = (q + h₀) + 1 by omega,
          Nat.choose_succ_succ r (q + h₀)]
        simp only [Nat.succ_eq_add_one]
        have heq2 : q - 1 + 1 = q := by omega
        rw [heq2, hsym]
        omega
    · have hq0 : q = 0 := by omega
      subst hq0
      simp [Nat.choose_eq_zero_of_lt (by omega : r + 1 < h₀ + 1),
        Nat.choose_eq_zero_of_lt (by omega : r < h₀ + 1)]
  · simp [shiftedBallotFormula, hle]

private def IsShiftedLatticePrefix (h₀ : ℕ) {r : ℕ} (u : Fin r → Fin 2) : Prop :=
  ∀ j ≤ r, j ≤ 2 * (Finset.univ.filter fun i : Fin r ↦ (i : ℕ) < j ∧ u i = 1).card + h₀

private theorem isShiftedLatticePrefix_snoc_iff (h₀ : ℕ) {r : ℕ} (u : Fin r → Fin 2)
    (b : Fin 2) :
    IsShiftedLatticePrefix h₀ (Fin.snoc u b : Fin (r + 1) → Fin 2) ↔
      IsShiftedLatticePrefix h₀ u ∧
        r + 1 ≤
          2 * Multiset.count 1 (prefixMultiset (Fin.snoc u b : Fin (r + 1) → Fin 2)) + h₀ := by
  have hprefix : ∀ j ≤ r,
      (Finset.univ.filter fun i : Fin (r + 1) ↦
          (i : ℕ) < j ∧ (Fin.snoc u b : Fin (r + 1) → Fin 2) i = 1).card =
        (Finset.univ.filter fun i : Fin r ↦ (i : ℕ) < j ∧ u i = 1).card := by
    intro j hj
    have heq :
        (Finset.univ.filter fun i : Fin (r + 1) ↦
            (i : ℕ) < j ∧ (Fin.snoc u b : Fin (r + 1) → Fin 2) i = 1) =
          (Finset.univ.filter fun i : Fin r ↦ (i : ℕ) < j ∧ u i = 1).map Fin.castSuccEmb := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.coe_castSuccEmb]
      refine ⟨fun ⟨hij, hval⟩ ↦ ?_,
        fun ⟨k, ⟨hkj, hk⟩, hki⟩ ↦ hki ▸ ⟨hkj, by simpa [Fin.snoc_castSucc] using hk⟩⟩
      have hlt : (i : ℕ) < r := lt_of_lt_of_le hij hj
      refine ⟨⟨i.1, hlt⟩, ⟨hij, ?_⟩, Fin.ext rfl⟩
      have hval' : (Fin.snoc u b : Fin (r + 1) → Fin 2) (⟨i.1, hlt⟩ : Fin r).castSucc = 1 := hval
      rwa [Fin.snoc_castSucc] at hval'
    rw [heq, Finset.card_map]
  have hfull :
      (Finset.univ.filter fun i : Fin (r + 1) ↦
          (i : ℕ) < r + 1 ∧ (Fin.snoc u b : Fin (r + 1) → Fin 2) i = 1).card =
        Multiset.count 1 (prefixMultiset (Fin.snoc u b : Fin (r + 1) → Fin 2)) := by
    rw [count_prefixMultiset]; congr 1; ext i; simp [Nat.le_of_lt_succ i.2]
  refine ⟨fun h ↦ ⟨fun j hj ↦ ?_, ?_⟩, fun ⟨hu, hlast⟩ j hj ↦ ?_⟩
  · rw [← hprefix j hj]; exact h j (Nat.le_succ_of_le hj)
  · rw [← hfull]; exact h (r + 1) le_rfl
  · rcases Nat.of_le_succ hj with hjr | rfl
    · rw [hprefix j hjr]; exact hu j hjr
    · rwa [hfull]

private theorem card_shiftedLatticePrefix_count (h₀ r q : ℕ) :
    let _ := Classical.decPred (@IsShiftedLatticePrefix h₀ r)
    ((Finset.univ : Finset (Fin r → Fin 2)).filter
      fun u ↦ IsShiftedLatticePrefix h₀ u ∧ Multiset.count 1 (prefixMultiset u) = q).card =
      shiftedBallotFormula h₀ r q := by
  classical
  change ((Finset.univ : Finset (Fin r → Fin 2)).filter
    fun u ↦ IsShiftedLatticePrefix h₀ u ∧ Multiset.count 1 (prefixMultiset u) = q).card =
    shiftedBallotFormula h₀ r q
  induction r generalizing q with
  | zero =>
    cases q with
    | zero =>
      have huniv : ((Finset.univ : Finset (Fin 0 → Fin 2)).filter
          fun u ↦ IsShiftedLatticePrefix h₀ u ∧ Multiset.count 1 (prefixMultiset u) = 0) =
          Finset.univ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        refine ⟨fun j hj ↦ ?_, by simp [prefixMultiset_def]⟩
        cases Nat.le_zero.mp hj; simp
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      simp [shiftedBallotFormula]
    | succ q =>
      have hemp : ((Finset.univ : Finset (Fin 0 → Fin 2)).filter
          fun u ↦ IsShiftedLatticePrefix h₀ u ∧
            Multiset.count 1 (prefixMultiset u) = q + 1) = ∅ := by
        ext u; simp [prefixMultiset_def]
      rw [hemp, Finset.card_empty]
      simp [shiftedBallotFormula]
  | succ r ih =>
    rw [shiftedBallotFormula_succ]
    let e := (Fin.snocEquiv fun _ : Fin (r + 1) ↦ Fin 2).symm
    have hcard_prod :
        ((Finset.univ : Finset (Fin (r + 1) → Fin 2)).filter
          fun u ↦ IsShiftedLatticePrefix h₀ u ∧ Multiset.count 1 (prefixMultiset u) = q).card =
        ((Finset.univ : Finset (Fin 2 × (Fin r → Fin 2))).filter
          fun p ↦ IsShiftedLatticePrefix h₀ (Fin.snoc p.2 p.1 : Fin (r + 1) → Fin 2) ∧
            Multiset.count 1
              (prefixMultiset (Fin.snoc p.2 p.1 : Fin (r + 1) → Fin 2)) = q).card := by
      refine Finset.card_bij (fun u _ ↦ e u)
        (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hsnoc : (Fin.snoc (e u).2 (e u).1 : Fin (r + 1) → Fin 2) = u :=
            (Fin.snocEquiv _).apply_symm_apply u
          rw [hsnoc]; exact (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun p hp ↦ ⟨(Fin.snoc p.2 p.1 : Fin (r + 1) → Fin 2),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
          (Fin.snocEquiv fun _ : Fin (r + 1) ↦ Fin 2).symm_apply_apply p⟩)
    rw [hcard_prod]
    by_cases hrq : r + 1 ≤ 2 * q + h₀
    · simp only [hrq, ↓reduceIte]
      let f0 : (Fin r → Fin 2) ↪ Fin 2 × (Fin r → Fin 2) :=
        ⟨fun v ↦ ((0 : Fin 2), v), fun _ _ h ↦ (Prod.mk.inj h).2⟩
      let f1 : (Fin r → Fin 2) ↪ Fin 2 × (Fin r → Fin 2) :=
        ⟨fun v ↦ ((1 : Fin 2), v), fun _ _ h ↦ (Prod.mk.inj h).2⟩
      have hsplit :
          ((Finset.univ : Finset (Fin 2 × (Fin r → Fin 2))).filter
            fun p ↦ IsShiftedLatticePrefix h₀ (Fin.snoc p.2 p.1 : Fin (r + 1) → Fin 2) ∧
              Multiset.count 1
                (prefixMultiset (Fin.snoc p.2 p.1 : Fin (r + 1) → Fin 2)) = q) =
          (((Finset.univ : Finset (Fin r → Fin 2)).filter
              fun v ↦ IsShiftedLatticePrefix h₀ v ∧ Multiset.count 1 (prefixMultiset v) = q).map
              f0) ∪
          (if 1 ≤ q then
            ((Finset.univ : Finset (Fin r → Fin 2)).filter
              fun v ↦ IsShiftedLatticePrefix h₀ v ∧
                Multiset.count 1 (prefixMultiset v) = q - 1).map f1
          else ∅) := by
        ext ⟨b, v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          isShiftedLatticePrefix_snoc_iff, count_one_prefixMultiset_snoc]
        by_cases hb : b = 1
        · subst hb
          simp only [↓reduceIte]
          by_cases hq1 : 1 ≤ q
          · simp only [hq1, ↓reduceIte, Finset.mem_map]
            refine ⟨fun ⟨⟨hv, _⟩, hcnt⟩ ↦
              Or.inr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, by omega⟩, rfl⟩, ?_⟩
            rintro (⟨_, _, heq⟩ | ⟨v', hv', heq⟩)
            · exact absurd (Prod.mk.inj heq).1 (by decide)
            · obtain ⟨hv, hcnt⟩ := (Finset.mem_filter.mp hv').2
              rcases Prod.mk.inj heq with ⟨_, rfl⟩
              exact ⟨⟨hv, by omega⟩, by omega⟩
          · simp only [hq1, ↓reduceIte, Finset.mem_map, Finset.notMem_empty, or_false]
            refine ⟨fun ⟨_, hcnt⟩ ↦ by omega, fun ⟨_, _, heq⟩ ↦ ?_⟩
            exact absurd (Prod.mk.inj heq).1 (by decide)
        · have hb0 : b = 0 := fin2_eq_zero_of_ne_one hb
          subst hb0
          simp only [zero_ne_one, ↓reduceIte, add_zero, Finset.mem_map]
          split_ifs with hq1
          · simp only [Finset.mem_map]
            refine ⟨fun ⟨⟨hv, _⟩, hcnt⟩ ↦
              Or.inl ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hcnt⟩, rfl⟩, ?_⟩
            rintro (⟨v', hv', heq⟩ | ⟨_, _, heq⟩)
            · obtain ⟨hv, hcnt⟩ := (Finset.mem_filter.mp hv').2
              rcases Prod.mk.inj heq with ⟨_, rfl⟩
              exact ⟨⟨hv, by omega⟩, hcnt⟩
            · exact absurd (Prod.mk.inj heq).1 (by decide)
          · simp only [Finset.notMem_empty, or_false]
            refine ⟨fun ⟨⟨hv, _⟩, hcnt⟩ ↦
              ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hcnt⟩, rfl⟩, ?_⟩
            rintro ⟨v', hv', heq⟩
            obtain ⟨hv, hcnt⟩ := (Finset.mem_filter.mp hv').2
            rcases Prod.mk.inj heq with ⟨_, rfl⟩
            exact ⟨⟨hv, by omega⟩, hcnt⟩
      have hdisj : Disjoint
          (((Finset.univ : Finset (Fin r → Fin 2)).filter
              fun v ↦ IsShiftedLatticePrefix h₀ v ∧ Multiset.count 1 (prefixMultiset v) = q).map
              f0)
          (if 1 ≤ q then
            ((Finset.univ : Finset (Fin r → Fin 2)).filter
              fun v ↦ IsShiftedLatticePrefix h₀ v ∧
                Multiset.count 1 (prefixMultiset v) = q - 1).map f1
          else ∅) := by
        split_ifs
        · rw [Finset.disjoint_left]; rintro ⟨_, _⟩ h1 h2
          rcases Finset.mem_map.mp h1 with ⟨_, _, h0⟩
          rcases Finset.mem_map.mp h2 with ⟨_, _, h1'⟩
          exact absurd ((Prod.mk.inj (h0.trans h1'.symm)).1) (by decide)
        · exact Finset.disjoint_empty_right _
      rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, ih q]
      split_ifs with hq1
      · rw [Finset.card_map, ih (q - 1)]
      · simp
    · simp only [hrq, ↓reduceIte]
      have hemp : ((Finset.univ : Finset (Fin 2 × (Fin r → Fin 2))).filter
          fun p ↦ IsShiftedLatticePrefix h₀ (Fin.snoc p.2 p.1 : Fin (r + 1) → Fin 2) ∧
            Multiset.count 1
              (prefixMultiset (Fin.snoc p.2 p.1 : Fin (r + 1) → Fin 2)) = q) = ∅ := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isShiftedLatticePrefix_snoc_iff,
          Finset.notMem_empty, iff_false, not_and]
        exact fun ⟨_, hle⟩ hcnt ↦ by omega
      rw [hemp, Finset.card_empty]

private theorem card_latticePrefix_fin2_ext_count {m N : ℕ} (hmN : m ≤ N)
    {w : Fin m → Fin 2} (hw : IsLatticePrefix w) (K : ℕ) :
    let _ := Classical.decPred (@IsLatticePrefix (Fin 2) _ N)
    let k := Multiset.count 1 (prefixMultiset w)
    ((Finset.univ : Finset (Fin N → Fin 2)).filter fun v ↦
      IsLatticePrefix v ∧ Multiset.count 1 (prefixMultiset v) = K ∧
        ∀ i : Fin m, v (Fin.castLE hmN i) = w i).card =
      if k ≤ K then shiftedBallotFormula (2 * k - m) (N - m) (K - k) else 0 := by
  classical
  dsimp only
  set k := Multiset.count 1 (prefixMultiset w)
  have hmk : m ≤ 2 * k := by
    have hle := (isLatticePrefix_fin2_iff w).mp hw m le_rfl
    have hfilt : (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < m ∧ w i = 1) =
        Finset.univ.filter fun i : Fin m ↦ w i = 1 := by ext i; simp
    rwa [hfilt, ← count_prefixMultiset] at hle
  let extWord : (Fin (N - m) → Fin 2) → (Fin N → Fin 2) := fun u i ↦
    if hi : (i : ℕ) < m then w ⟨i, hi⟩ else u ⟨i - m, by omega⟩
  have hext_inj : Function.Injective extWord := by
    intro u₁ u₂ heq
    funext j
    have h0 := congrFun heq ⟨m + j.1, by omega⟩
    have hn : ¬ m + j.1 < m := by omega
    simpa [extWord, hn, Fin.eta] using h0
  have hext_pref : ∀ u i, extWord u (Fin.castLE hmN i) = w i := fun u i ↦ by
    simp [extWord, i.isLt]
  let embR : Fin (N - m) ↪ Fin N :=
    ⟨fun t ↦ ⟨m + t.1, by omega⟩, fun a b h ↦ Fin.ext (by
      have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
  have embR_apply : ∀ t : Fin (N - m), (embR t : ℕ) = m + t.1 := fun _ ↦ rfl
  have hext_embR : ∀ u t, extWord u (embR t) = u t := fun u t ↦ by
    dsimp only [extWord]
    split_ifs with hi
    · rw [embR_apply] at hi; omega
    · congr 1; apply Fin.ext; dsimp only; rw [embR_apply]; omega
  have hhi : ∀ (u : Fin (N - m) → Fin 2) (j : ℕ), j ≤ N - m →
      (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < m + j ∧ extWord u i = 1).card =
        k + (Finset.univ.filter fun t : Fin (N - m) ↦ (t : ℕ) < j ∧ u t = 1).card := by
    intro u j _
    dsimp [k]; rw [count_prefixMultiset]
    have hdisj : Disjoint
        ((Finset.univ.filter fun a : Fin m ↦ w a = 1).map (Fin.castLEEmb hmN))
        ((Finset.univ.filter fun t : Fin (N - m) ↦ (t : ℕ) < j ∧ u t = 1).map embR) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_map.mp h1 with ⟨a, _, ha_eq⟩
      rcases Finset.mem_map.mp h2 with ⟨t, _, ht_eq⟩
      have h1' := congrArg Fin.val ha_eq
      have h2' := congrArg Fin.val ht_eq
      have ha_lt := a.isLt
      simp only [Fin.castLEEmb_apply, Fin.val_castLE] at h1'
      rw [embR_apply] at h2'
      omega
    have hunion :
        ((Finset.univ.filter fun a : Fin m ↦ w a = 1).map (Fin.castLEEmb hmN)) ∪
          ((Finset.univ.filter fun t : Fin (N - m) ↦ (t : ℕ) < j ∧ u t = 1).map embR) =
        Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < m + j ∧ extWord u i = 1 := by
      ext i
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, fun ⟨hij, hval⟩ ↦ ?_⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨t, ⟨htj, ht⟩, rfl⟩)
        · exact ⟨lt_of_lt_of_le a.2 (Nat.le_add_right m j), by simpa [hext_pref] using ha⟩
        · have ht_lt := t.isLt
          exact ⟨by rw [embR_apply]; omega, by simpa [hext_embR] using ht⟩
      · by_cases him : (i : ℕ) < m
        · left; refine ⟨⟨i.1, him⟩, ?_, Fin.ext rfl⟩
          simpa [extWord, him] using hval
        · have hi_lt := i.isLt
          right; refine ⟨⟨i.1 - m, by omega⟩, ⟨by dsimp; omega, ?_⟩,
            Fin.ext (by rw [embR_apply]; dsimp; omega)⟩
          simpa [extWord, him] using hval
    rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  have hext_cnt : ∀ u,
      Multiset.count 1 (prefixMultiset (extWord u)) = k + Multiset.count 1 (prefixMultiset u) := by
    intro u
    have h0 := hhi u (N - m) le_rfl
    have hf1 : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < m + (N - m) ∧ extWord u i = 1) =
        Finset.univ.filter fun i : Fin N ↦ extWord u i = 1 := by
      ext i; simp [show (i : ℕ) < m + (N - m) by have := i.isLt; omega]
    have hf2 : (Finset.univ.filter fun t : Fin (N - m) ↦ (t : ℕ) < N - m ∧ u t = 1) =
        Finset.univ.filter fun t : Fin (N - m) ↦ u t = 1 := by
      ext t; simp
    rw [hf1, hf2] at h0
    rwa [count_prefixMultiset, count_prefixMultiset]
  have hext_lat : ∀ u, IsLatticePrefix (extWord u) ↔ IsShiftedLatticePrefix (2 * k - m) u := by
    intro u
    rw [isLatticePrefix_fin2_iff]
    have hlow : ∀ n ≤ m,
        (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < n ∧ extWord u i = 1).card =
          (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < n ∧ w j = 1).card := fun n hn ↦ by
      refine Finset.card_bij (fun i hi ↦ ⟨i.1, lt_of_lt_of_le (Finset.mem_filter.mp hi).2.1 hn⟩)
        (fun i hi ↦ by
          have hin := (Finset.mem_filter.mp hi).2.1
          have him : (i : ℕ) < m := lt_of_lt_of_le hin hn
          have hval := (Finset.mem_filter.mp hi).2.2
          simp only [extWord, him, ↓reduceDIte] at hval
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin, hval⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j hj ↦ ⟨Fin.castLE hmN j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hj).2.1, by
            rw [hext_pref]; exact (Finset.mem_filter.mp hj).2.2⟩, Fin.ext rfl⟩)
    refine ⟨fun h j hj ↦ ?_, fun h n hn ↦ ?_⟩
    · have h1 := h (m + j) (by omega)
      rw [hhi u j hj] at h1
      omega
    · rcases le_or_gt n m with hnm | hmn
      · rw [hlow n hnm]; exact (isLatticePrefix_fin2_iff w).mp hw n hnm
      · have hj : n - m ≤ N - m := by omega
        have h1 := h (n - m) hj
        have hsum : m + (n - m) = n := by omega
        rw [← hsum, hhi u (n - m) hj]
        omega
  by_cases hkK : k ≤ K
  · simp only [hkK, ↓reduceIte, ← card_shiftedLatticePrefix_count]
    symm
    refine Finset.card_bij (fun u _ ↦ extWord u)
      (fun u hu ↦ by
        obtain ⟨hu_lat, hu_cnt⟩ := (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(hext_lat u).mpr hu_lat, ?_,
          hext_pref u⟩⟩
        rw [hext_cnt u, hu_cnt]; omega)
      (fun _ _ _ _ h ↦ hext_inj h)
      (fun v hv ↦ by
        obtain ⟨hv_lat, hv_cnt, hv_pref⟩ := (Finset.mem_filter.mp hv).2
        let u : Fin (N - m) → Fin 2 := fun j ↦ v ⟨m + j.1, by omega⟩
        have hv_eq : extWord u = v := by
          funext i
          by_cases him : (i : ℕ) < m
          · simp only [extWord, him, ↓reduceDIte]
            exact (hv_pref ⟨i.1, him⟩).symm
          · simp only [extWord, him, ↓reduceDIte, u]
            congr 1; exact Fin.ext (by dsimp; omega)
        refine ⟨u, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨(hext_lat u).mp (hv_eq ▸ hv_lat), ?_⟩⟩, hv_eq⟩
        have hc := hext_cnt u
        rw [hv_eq, hv_cnt] at hc
        omega)
  · simp only [hkK, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ ⟨_, hcnt, hv_pref⟩
    let u : Fin (N - m) → Fin 2 := fun j ↦ v ⟨m + j.1, by omega⟩
    have hv_eq : extWord u = v := by
      funext i
      by_cases him : (i : ℕ) < m
      · simp only [extWord, him, ↓reduceDIte]; exact (hv_pref ⟨i.1, him⟩).symm
      · simp only [extWord, him, ↓reduceDIte, u]; congr 1; exact Fin.ext (by dsimp; omega)
    have hc := hext_cnt u
    rw [hv_eq, hcnt] at hc
    omega

private theorem ballot_sub_pos {N K : ℕ} (hKN : K ≤ N) (hN2K : N ≤ 2 * K) :
    0 < Nat.choose N K - Nat.choose N (K + 1) := by
  have h1 : Nat.choose N (K + 1) * (K + 1) = Nat.choose N K * (N - K) :=
    Nat.choose_succ_right_eq N K
  have hpos : 0 < Nat.choose N K := Nat.choose_pos hKN
  have hlt : Nat.choose N (K + 1) * (K + 1) < Nat.choose N K * (K + 1) := by
    rw [h1]
    exact Nat.mul_lt_mul_of_pos_left (by omega : N - K < K + 1) hpos
  have hlt2 : Nat.choose N (K + 1) < Nat.choose N K := Nat.lt_of_mul_lt_mul_right hlt
  omega

private theorem choose_sub_choose_succ_eq {N K : ℕ} (hKN : K ≤ N) (hN2K : N ≤ 2 * K) :
    ((Nat.choose N K - Nat.choose N (K + 1) : ℕ) : ℝ) =
      (Nat.choose N K : ℝ) * (((2 * (K : ℝ) - N + 1) / ((K : ℝ) + 1))) := by
  have hle : Nat.choose N (K + 1) ≤ Nat.choose N K :=
    choose_le_of_le_add (Nat.le_succ K) (by omega)
  have hsucc : (Nat.choose N (K + 1) : ℝ) * ((K : ℝ) + 1) =
      (Nat.choose N K : ℝ) * ((N : ℝ) - K) := by
    have hnat := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq N K)
    push_cast at hnat
    rwa [Nat.cast_sub hKN] at hnat
  have hk1 : (K : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.cast_sub hle]
  calc
    (Nat.choose N K : ℝ) - (Nat.choose N (K + 1) : ℝ)
      = ((Nat.choose N K : ℝ) * ((K : ℝ) + 1) - (Nat.choose N (K + 1) : ℝ) * ((K : ℝ) + 1)) /
          ((K : ℝ) + 1) := by field_simp
    _ = ((Nat.choose N K : ℝ) * ((K : ℝ) + 1) - (Nat.choose N K : ℝ) * ((N : ℝ) - K)) /
          ((K : ℝ) + 1) := by rw [hsucc]
    _ = (Nat.choose N K : ℝ) * (((2 * (K : ℝ) - N + 1) / ((K : ℝ) + 1))) := by ring

private theorem choose_add_eq_choose_mul_prod (r q d : ℕ) :
    (Nat.choose r (q + d) : ℝ) =
      (Nat.choose r q : ℝ) *
        ∏ s ∈ Finset.range d, (((r : ℝ) - ((q : ℝ) + s)) / ((q : ℝ) + s + 1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, ← Nat.add_assoc]
    have hsucc := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq r (q + d))
    push_cast at hsucc
    have hne : (q : ℝ) + (d : ℝ) + 1 ≠ 0 := by positivity
    by_cases hqr : q + d ≤ r
    · rw [Nat.cast_sub hqr] at hsucc
      push_cast at hsucc
      field_simp
      linear_combination hsucc
    · have hlt : r < q + d := lt_of_not_ge hqr
      have h0 : Nat.choose r (q + d) = 0 := Nat.choose_eq_zero_of_lt hlt
      have h1 : Nat.choose r (q + d + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0, h1]

private theorem one_sub_prod_one_sub (x : ℕ → ℝ) (n : ℕ) :
    1 - ∏ s ∈ Finset.range n, (1 - x s) =
      ∑ s ∈ Finset.range n, x s * ∏ u ∈ Finset.range s, (1 - x u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← ih]
    ring

private theorem eventually_lt_K_of_tendsto (K : ℕ → ℕ)
    (hK_tendsto : Tendsto (fun N : ℕ ↦ (K N : ℝ) / N) atTop (𝓝 (1 / 2))) (c : ℕ) :
    ∀ᶠ N in atTop, (c : ℝ) < K N := by
  filter_upwards [eventually_ge_atTop (4 * c + 1),
    hK_tendsto.eventually (Metric.ball_mem_nhds (1 / 2) (by norm_num : (0 : ℝ) < 1 / 4))]
    with N hN hball
  rw [Real.dist_eq, abs_lt] at hball
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hk1 : (1 / 4 : ℝ) * N < K N := (lt_div_iff₀ hNpos).mp (by linarith [hball.1])
  have hN_r : (4 * c + 1 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

private theorem K_add_const_tendsto_atTop (K : ℕ → ℕ)
    (hK_tendsto : Tendsto (fun N : ℕ ↦ (K N : ℝ) / N) atTop (𝓝 (1 / 2))) (c : ℝ) :
    Tendsto (fun N : ℕ ↦ (K N : ℝ) + c) atTop atTop := by
  rw [tendsto_atTop]
  intro B
  filter_upwards [eventually_lt_K_of_tendsto K hK_tendsto (Nat.ceil (max (B - c) 0))] with N hN
  have hceil : B - c ≤ Nat.ceil (max (B - c) 0) := (le_max_left (B - c) 0).trans (Nat.le_ceil _)
  linarith

private theorem K_add_ratio_tendsto_one (K : ℕ → ℕ)
    (hK_tendsto : Tendsto (fun N : ℕ ↦ (K N : ℝ) / N) atTop (𝓝 (1 / 2))) (c₁ c₂ : ℝ) :
    Tendsto (fun N : ℕ ↦ ((K N : ℝ) + c₁) / ((K N : ℝ) + c₂)) atTop (𝓝 1) := by
  have hnum : Tendsto (fun N : ℕ ↦ (K N : ℝ) / N + c₁ / N) atTop (𝓝 (1 / 2 + 0)) :=
    hK_tendsto.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hden : Tendsto (fun N : ℕ ↦ (K N : ℝ) / N + c₂ / N) atTop (𝓝 (1 / 2 + 0)) :=
    hK_tendsto.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hdiv := hnum.div hden (by norm_num)
  norm_num at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  dsimp only [Pi.div_apply]; field_simp

private theorem choose_sub_choose_sub_ratio_tendsto {m k : ℕ} (hkm : k ≤ m) (K : ℕ → ℕ)
    (hK_le : ∀ᶠ N in atTop, K N ≤ N)
    (hK_tendsto : Tendsto (fun N : ℕ ↦ (K N : ℝ) / N) atTop (𝓝 (1 / 2))) :
    Tendsto (fun N : ℕ ↦ (Nat.choose (N - m) (K N - k) : ℝ) / (Nat.choose N (K N) : ℝ))
      atTop (𝓝 ((1 / 2 : ℝ) ^ m)) := by
  have h1 : Tendsto (fun N : ℕ ↦ (Nat.choose (N - k) (K N - k) : ℝ) / (Nat.choose N (K N) : ℝ))
      atTop (𝓝 ((1 / 2 : ℝ) ^ k)) := by
    have hfact : ∀ N : ℕ, k ≤ K N → K N ≤ N →
        (Nat.choose (N - k) (K N - k) : ℝ) / (Nat.choose N (K N) : ℝ) =
          ∏ i ∈ Finset.range k, ((K N : ℝ) - i) / ((N : ℝ) - i) := by
      intro N hkK hKN
      have hprod_eq :
          ∀ j ≤ k,
            (Nat.choose (N - j) (K N - j) : ℝ) =
              (Nat.choose N (K N) : ℝ) *
                ∏ i ∈ Finset.range j, ((K N : ℝ) - i) / ((N : ℝ) - i) := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ihj =>
          rw [Finset.prod_range_succ, ← mul_assoc, ← ihj (Nat.le_of_succ_le hj)]
          have hadd := congrArg (Nat.cast : ℕ → ℝ)
            (Nat.add_one_mul_choose_eq (N - (j + 1)) (K N - (j + 1)))
          have hNj : N - (j + 1) + 1 = N - j := by omega
          have hKj : K N - (j + 1) + 1 = K N - j := by omega
          rw [hNj, hKj] at hadd
          push_cast at hadd
          rw [Nat.cast_sub (by omega : j ≤ N), Nat.cast_sub (by omega : j ≤ K N)] at hadd
          have hne : (N : ℝ) - (j : ℝ) ≠ 0 := by
            have : (j : ℝ) < N := Nat.cast_lt.mpr (by omega)
            linarith
          apply mul_right_cancel₀ hne
          rw [mul_assoc, div_mul_cancel₀ _ hne]
          linear_combination hadd
      have hcpos : (Nat.choose N (K N) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hKN)
      rw [hprod_eq k le_rfl, mul_div_cancel_left₀ _ hcpos]
    have hterm : ∀ i ∈ Finset.range k,
        Tendsto (fun N : ℕ ↦ ((K N : ℝ) - i) / ((N : ℝ) - i)) atTop (𝓝 (1 / 2 : ℝ)) := by
      intro i _
      have hnum : Tendsto (fun N : ℕ ↦ (K N : ℝ) / N - (i : ℝ) / N) atTop (𝓝 (1 / 2 - 0)) :=
        hK_tendsto.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      have hden : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (i : ℝ) / N) atTop (𝓝 (1 - 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      have hdiv := hnum.div hden (by norm_num)
      norm_num at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop (i + 1)] with N hN
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have hNi0 : (N : ℝ) - i ≠ 0 := by
        have : (i : ℝ) < N := Nat.cast_lt.mpr (by omega)
        linarith
      dsimp only [Pi.div_apply]; field_simp
    have hprod_lim : Tendsto (fun N : ℕ ↦ ∏ i ∈ Finset.range k, ((K N : ℝ) - i) / ((N : ℝ) - i))
        atTop (𝓝 ((1 / 2 : ℝ) ^ k)) := by
      simpa using tendsto_prod_finset (Finset.range k) hterm
    refine hprod_lim.congr' ?_
    filter_upwards [eventually_lt_K_of_tendsto K hK_tendsto k, hK_le] with N hkK hKN
    exact (hfact N (by exact_mod_cast hkK.le) hKN).symm
  have h2 : Tendsto
      (fun N : ℕ ↦ (Nat.choose (N - m) (K N - k) : ℝ) / (Nat.choose (N - k) (K N - k) : ℝ))
      atTop (𝓝 ((1 / 2 : ℝ) ^ (m - k))) := by
    have hfact2 : ∀ N : ℕ, m ≤ N → K N ≤ N → k ≤ K N → m - k ≤ N - K N →
        (Nat.choose (N - m) (K N - k) : ℝ) / (Nat.choose (N - k) (K N - k) : ℝ) =
          ∏ j ∈ Finset.range (m - k), ((N : ℝ) - K N - j) / ((N : ℝ) - k - j) := by
      intro N hmN hKN hkK hmkNK
      have hprod_eq :
          ∀ t ≤ m - k,
            (Nat.choose (N - k - t) (K N - k) : ℝ) =
              (Nat.choose (N - k) (K N - k) : ℝ) *
                ∏ j ∈ Finset.range t, ((N : ℝ) - K N - j) / ((N : ℝ) - k - j) := by
        intro t ht
        induction t with
        | zero => simp
        | succ t iht =>
          rw [Finset.prod_range_succ, ← mul_assoc, ← iht (Nat.le_of_succ_le ht)]
          have hmul := congrArg (Nat.cast : ℕ → ℝ)
            (Nat.choose_mul_succ_eq (N - k - (t + 1)) (K N - k))
          have hNkt : N - k - (t + 1) + 1 = N - k - t := by omega
          have hsub_eq : N - k - t - (K N - k) = N - K N - t := by omega
          rw [hNkt, hsub_eq] at hmul
          push_cast at hmul
          rw [Nat.cast_sub (by omega : t ≤ N - K N), Nat.cast_sub (by omega : K N ≤ N),
            Nat.cast_sub (by omega : t ≤ N - k), Nat.cast_sub (by omega : k ≤ N)] at hmul
          have hne : (N : ℝ) - (k : ℝ) - (t : ℝ) ≠ 0 := by
            have : (k : ℝ) + t < N := by exact_mod_cast (by omega : k + t < N)
            linarith
          apply mul_right_cancel₀ hne
          rw [mul_assoc, div_mul_cancel₀ _ hne]
          linear_combination hmul
      have hcpos : (Nat.choose (N - k) (K N - k) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))
      rw [show N - m = N - k - (m - k) by omega, hprod_eq (m - k) le_rfl,
        mul_div_cancel_left₀ _ hcpos]
    have hlarge : ∀ᶠ N in atTop, m ≤ N ∧ k ≤ K N ∧ m - k ≤ N - K N := by
      filter_upwards [hK_le, eventually_ge_atTop (4 * m + 1),
        hK_tendsto.eventually (Metric.ball_mem_nhds (1 / 2) (by norm_num : (0 : ℝ) < 1 / 4))]
        with N hKN hN hball
      rw [Real.dist_eq, abs_lt] at hball
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hk1 : (1 / 4 : ℝ) * N < K N := (lt_div_iff₀ hNpos).mp (by linarith [hball.1])
      have hk2 : (K N : ℝ) < (3 / 4 : ℝ) * N := (div_lt_iff₀ hNpos).mp (by linarith [hball.2])
      have hN_r : (4 * m + 1 : ℝ) ≤ N := by exact_mod_cast hN
      have hm_r : (k : ℝ) ≤ m := by exact_mod_cast hkm
      have hk_r : (k : ℝ) ≤ K N := by linarith
      have hmk_r : ((m - k : ℕ) : ℝ) ≤ m := by exact_mod_cast (Nat.sub_le m k)
      have hdiff_r : ((m - k : ℕ) : ℝ) ≤ N - K N := by linarith
      refine ⟨by omega, by exact_mod_cast hk_r, ?_⟩
      rw [← @Nat.cast_le ℝ _ _ _, Nat.cast_sub hKN]
      exact hdiff_r
    have hterm : ∀ j ∈ Finset.range (m - k),
        Tendsto (fun N : ℕ ↦ ((N : ℝ) - K N - j) / ((N : ℝ) - k - j)) atTop (𝓝 (1 / 2 : ℝ)) := by
      intro j _
      have hnum : Tendsto (fun N : ℕ ↦ 1 - (K N : ℝ) / N - (j : ℝ) / N) atTop (𝓝 (1 - 1 / 2 - 0)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hK_tendsto).sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      have hden : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (k : ℝ) / N - (j : ℝ) / N)
          atTop (𝓝 (1 - 0 - 0)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      have hdiv := hnum.div hden (by norm_num)
      norm_num at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop (k + j + 1)] with N hN
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have hNkj0 : (N : ℝ) - k - j ≠ 0 := by
        have : (k : ℝ) + j < N := by exact_mod_cast (by omega : k + j < N)
        linarith
      dsimp only [Pi.div_apply]; field_simp
    have hprod_lim :
        Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range (m - k), ((N : ℝ) - K N - j) / ((N : ℝ) - k - j))
          atTop (𝓝 ((1 / 2 : ℝ) ^ (m - k))) := by
      simpa using tendsto_prod_finset (Finset.range (m - k)) hterm
    refine hprod_lim.congr' ?_
    filter_upwards [hK_le, hlarge] with N hKN ⟨hmN, hkK, hmkNK⟩
    exact (hfact2 N hmN hKN hkK hmkNK).symm
  have hmul := h1.mul h2
  rw [← pow_add, Nat.add_sub_of_le hkm] at hmul
  refine hmul.congr' ?_
  filter_upwards [hK_le, eventually_ge_atTop m, eventually_lt_K_of_tendsto K hK_tendsto k]
    with N hKN hmN hkK_r
  have hkK : k ≤ K N := by exact_mod_cast hkK_r.le
  have hpos : (Nat.choose (N - k) (K N - k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))
  field_simp

private theorem ballotRatio_tendsto {m k : ℕ} (hkm : k ≤ m) (hm2k : m ≤ 2 * k) (K : ℕ → ℕ)
    (hK_le : ∀ᶠ N in atTop, K N ≤ N) (hN_le : ∀ᶠ N in atTop, N ≤ 2 * K N)
    (hK_tendsto : Tendsto (fun N : ℕ ↦ (K N : ℝ) / N) atTop (𝓝 (1 / 2))) :
    Tendsto
      (fun N : ℕ ↦
        ((shiftedBallotFormula (2 * k - m) (N - m) (K N - k) : ℕ) : ℝ) /
          ((Nat.choose N (K N) - Nat.choose N (K N + 1) : ℕ) : ℝ))
      atTop (𝓝 (((2 * k - m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)) := by
  let h₀ : ℕ := 2 * k - m
  let x : ℕ → ℕ → ℝ := fun N s ↦
    ((2 * (K N : ℝ) - N + 1) + (2 * (s : ℝ) - h₀)) / ((K N : ℝ) - k + s + 1)
  let P : ℕ → ℕ → ℝ := fun N s ↦ ∏ u ∈ Finset.range s, (1 - x N u)
  let p : ℕ → ℝ := fun N ↦ (2 * (K N : ℝ) - N + 1) / ((K N : ℝ) + 1)
  have hp_pos : ∀ᶠ N in atTop, 0 < p N := by
    filter_upwards [hN_le] with N hN
    have hnum : (0 : ℝ) < 2 * (K N : ℝ) - N + 1 := by
      have : (N : ℝ) ≤ 2 * (K N : ℝ) := by exact_mod_cast hN
      linarith
    positivity
  have hx_tendsto : ∀ s : ℕ, Tendsto (fun N : ℕ ↦ x N s) atTop (𝓝 0) := by
    intro s
    have hnum : Tendsto (fun N : ℕ ↦ (2 * (K N : ℝ) - N + 1 + (2 * (s : ℝ) - h₀)) / N)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ 2 * ((K N : ℝ) / N) - 1 + (1 + (2 * (s : ℝ) - h₀)) / N)
          atTop (𝓝 (2 * (1 / 2 : ℝ) - 1 + 0)) :=
        ((tendsto_const_nhds.mul hK_tendsto).sub tendsto_const_nhds).add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      norm_num at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
      field_simp; ring
    have hden : Tendsto (fun N : ℕ ↦ ((K N : ℝ) - k + s + 1) / N) atTop (𝓝 (1 / 2 : ℝ)) := by
      have h1 : Tendsto (fun N : ℕ ↦ (K N : ℝ) / N + (-(k : ℝ) + s + 1) / N)
          atTop (𝓝 (1 / 2 + 0)) :=
        hK_tendsto.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      norm_num at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
      field_simp; ring
    have hdiv := hnum.div hden (by norm_num)
    norm_num at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    dsimp only [Pi.div_apply, x]; field_simp
  have hP_tendsto : ∀ s : ℕ, Tendsto (fun N : ℕ ↦ P N s) atTop (𝓝 1) := fun s ↦ by
    simpa [P] using tendsto_prod_finset (Finset.range s) fun u _ ↦
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hx_tendsto u)
  have hsum_zero : ∑ s ∈ Finset.range (h₀ + 1), (2 * (s : ℝ) - h₀) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, ← Nat.cast_sum]
    have htwo : (2 : ℝ) * (∑ s ∈ Finset.range (h₀ + 1), s : ℕ) = ((h₀ + 1) * h₀ : ℕ) := by
      exact_mod_cast (by rw [mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel])
    rw [htwo]; push_cast; ring
  have hx_bound : ∀ u ≤ h₀, ∀ᶠ N in atTop, |x N u / p N| ≤ 4 * (h₀ + 1 : ℝ) := by
    intro u hu
    have hrat := K_add_ratio_tendsto_one K hK_tendsto 1 (-(k : ℝ) + u + 1)
    filter_upwards [hN_le, eventually_lt_K_of_tendsto K hK_tendsto k,
      hrat.eventually (Metric.ball_mem_nhds 1 one_pos)] with N hN_leN hk_pos hratball
    have hΔ1 : (1 : ℝ) ≤ 2 * (K N : ℝ) - N + 1 := by
      have : (N : ℝ) ≤ 2 * (K N : ℝ) := by exact_mod_cast hN_leN
      linarith
    have hden_pos : (0 : ℝ) < (K N : ℝ) - k + u + 1 := by linarith
    have hK_pos : (0 : ℝ) < (K N : ℝ) + 1 := by positivity
    have hrat_le : ((K N : ℝ) + 1) / ((K N : ℝ) - k + u + 1) ≤ 2 := by
      rw [Real.dist_eq, abs_lt] at hratball
      have h2 : ((K N : ℝ) + 1) / ((K N : ℝ) + (-(k : ℝ) + u + 1)) < 2 := by linarith [hratball.2]
      have heq : (K N : ℝ) + (-(k : ℝ) + u + 1) = (K N : ℝ) - k + u + 1 := by ring
      rw [heq] at h2
      exact h2.le
    have hdiv_eq : x N u / p N =
        (((K N : ℝ) + 1) / ((K N : ℝ) - k + u + 1)) *
          (1 + (2 * (u : ℝ) - h₀) / (2 * (K N : ℝ) - N + 1)) := by
      dsimp [x, p]; field_simp
    have habs_lin : |2 * (u : ℝ) - h₀| ≤ (h₀ : ℝ) := by
      have hu' : (u : ℝ) ≤ h₀ := by exact_mod_cast hu
      rw [abs_le]; constructor <;> linarith
    have habs_fac : |1 + (2 * (u : ℝ) - h₀) / (2 * (K N : ℝ) - N + 1)| ≤ 1 + (h₀ : ℝ) := by
      calc |1 + (2 * (u : ℝ) - h₀) / (2 * (K N : ℝ) - N + 1)|
          ≤ |(1 : ℝ)| + |(2 * (u : ℝ) - h₀) / (2 * (K N : ℝ) - N + 1)| := abs_add_le _ _
        _ = 1 + |2 * (u : ℝ) - h₀| / (2 * (K N : ℝ) - N + 1) := by
            rw [abs_one, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * (K N : ℝ) - N + 1)]
        _ ≤ 1 + (h₀ : ℝ) / 1 := by gcongr
        _ = 1 + (h₀ : ℝ) := by rw [div_one]
    rw [hdiv_eq, abs_mul, abs_of_nonneg (div_nonneg hK_pos.le hden_pos.le)]
    calc (((K N : ℝ) + 1) / ((K N : ℝ) - k + u + 1)) *
          |1 + (2 * (u : ℝ) - h₀) / (2 * (K N : ℝ) - N + 1)|
        ≤ 2 * (1 + (h₀ : ℝ)) := by gcongr
      _ ≤ 4 * (h₀ + 1 : ℝ) := by linarith
  have hterm1 :
      Tendsto (fun N : ℕ ↦ ∑ s ∈ Finset.range (h₀ + 1),
        ((K N : ℝ) + 1) / ((K N : ℝ) - k + s + 1) * P N s)
      atTop (𝓝 ((h₀ + 1 : ℕ) : ℝ)) := by
    have heach : ∀ s ∈ Finset.range (h₀ + 1),
        Tendsto (fun N : ℕ ↦ ((K N : ℝ) + 1) / ((K N : ℝ) - k + s + 1) * P N s) atTop (𝓝 1) := by
      intro s _
      have hrat := K_add_ratio_tendsto_one K hK_tendsto 1 (-(k : ℝ) + s + 1)
      have hrat' : Tendsto (fun N : ℕ ↦ ((K N : ℝ) + 1) / ((K N : ℝ) - k + s + 1)) atTop (𝓝 1) :=
        hrat.congr' (Eventually.of_forall fun N ↦ by ring)
      simpa using hrat'.mul (hP_tendsto s)
    simpa [Finset.sum_const, Finset.card_range] using
      tendsto_sum_finset (Finset.range (h₀ + 1)) heach
  have hterm2 :
      Tendsto (fun N : ℕ ↦ ∑ s ∈ Finset.range (h₀ + 1),
        (2 * (s : ℝ) - h₀) / ((K N : ℝ) - k + s + 1) * ((P N s - 1) / p N))
      atTop (𝓝 0) := by
    have heach : ∀ s ∈ Finset.range (h₀ + 1),
        Tendsto (fun N : ℕ ↦
          (2 * (s : ℝ) - h₀) / ((K N : ℝ) - k + s + 1) * ((P N s - 1) / p N))
          atTop (𝓝 0) := by
      intro s hs
      have hs_le : s ≤ h₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hdiff_eq : ∀ N, P N s - 1 = - ∑ u ∈ Finset.range s, x N u * P N u := fun N ↦ by
        have h1 := one_sub_prod_one_sub (x N) s
        change 1 - P N s = _ at h1
        linarith
      have hfrac_zero : Tendsto (fun N : ℕ ↦ (2 * (s : ℝ) - h₀) / ((K N : ℝ) - k + s + 1))
          atTop (𝓝 0) := by
        have hden : Tendsto (fun N : ℕ ↦ (K N : ℝ) - k + s + 1) atTop atTop :=
          (K_add_const_tendsto_atTop K hK_tendsto (-(k : ℝ) + s + 1)).congr fun N ↦ by ring
        exact tendsto_const_nhds.div_atTop hden
      have hbdd : ∀ᶠ N in atTop, |(P N s - 1) / p N| ≤ s * (4 * (h₀ + 1 : ℝ) * 2) := by
        have hP_bdd : ∀ u ∈ Finset.range s, ∀ᶠ N in atTop, |P N u| ≤ 2 := fun u _ ↦ by
          filter_upwards [(hP_tendsto u).eventually (Metric.ball_mem_nhds 1 one_pos)] with N hN
          rw [Real.dist_eq, abs_lt] at hN
          rw [abs_le]; constructor <;> linarith
        have hx_all : ∀ u ∈ Finset.range s, ∀ᶠ N in atTop, |x N u / p N| ≤ 4 * (h₀ + 1 : ℝ) :=
          fun u hu ↦ hx_bound u ((Finset.mem_range.mp hu).le.trans hs_le)
        filter_upwards [(eventually_all_finset (Finset.range s)).mpr hP_bdd,
          (eventually_all_finset (Finset.range s)).mpr hx_all] with N hP_N hx_N
        rw [hdiff_eq N, neg_div, abs_neg, Finset.sum_div]
        calc |∑ u ∈ Finset.range s, (x N u * P N u) / p N|
            ≤ ∑ u ∈ Finset.range s, |(x N u * P N u) / p N| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ u ∈ Finset.range s, |x N u / p N| * |P N u| := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [mul_div_right_comm, abs_mul]
          _ ≤ ∑ _u ∈ Finset.range s, (4 * (h₀ + 1 : ℝ) * 2) := by
              refine Finset.sum_le_sum fun u hu ↦ ?_
              exact mul_le_mul (hx_N u hu) (hP_N u hu) (abs_nonneg _) (by positivity)
          _ = s * (4 * (h₀ + 1 : ℝ) * 2) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (g := fun N ↦ |(2 * (s : ℝ) - h₀) / ((K N : ℝ) - k + s + 1)| *
          ((s : ℝ) * (4 * (h₀ + 1 : ℝ) * 2)))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
      · filter_upwards [hbdd] with N hN
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left hN (abs_nonneg _)
      · have hz := (tendsto_zero_iff_norm_tendsto_zero.mp hfrac_zero).mul_const
          ((s : ℝ) * (4 * (h₀ + 1 : ℝ) * 2))
        simpa [Real.norm_eq_abs, abs_div] using hz
    simpa using tendsto_sum_finset (Finset.range (h₀ + 1)) heach
  have hterm3 :
      Tendsto (fun N : ℕ ↦
        (∑ s ∈ Finset.range (h₀ + 1), (2 * (s : ℝ) - h₀) / ((K N : ℝ) - k + s + 1)) / p N)
      atTop (𝓝 0) := by
    have hsplit_eq : ∀ N : ℕ, (k : ℝ) < K N →
        ∑ s ∈ Finset.range (h₀ + 1), (2 * (s : ℝ) - h₀) / ((K N : ℝ) - k + s + 1) =
          ∑ s ∈ Finset.range (h₀ + 1),
            - ((2 * (s : ℝ) - h₀) * s) /
              (((K N : ℝ) - k + s + 1) * ((K N : ℝ) - k + 1)) := by
      intro N hkK
      have hsub0 : ∑ s ∈ Finset.range (h₀ + 1), (2 * (s : ℝ) - h₀) / ((K N : ℝ) - k + 1) = 0 := by
        rw [← Finset.sum_div, hsum_zero, zero_div]
      calc ∑ s ∈ Finset.range (h₀ + 1), (2 * (s : ℝ) - h₀) / ((K N : ℝ) - k + s + 1)
          = ∑ s ∈ Finset.range (h₀ + 1), (2 * (s : ℝ) - h₀) / ((K N : ℝ) - k + s + 1) -
              ∑ s ∈ Finset.range (h₀ + 1), (2 * (s : ℝ) - h₀) / ((K N : ℝ) - k + 1) := by
            rw [hsub0, sub_zero]
        _ = ∑ s ∈ Finset.range (h₀ + 1),
              ((2 * (s : ℝ) - h₀) / ((K N : ℝ) - k + s + 1) -
                (2 * (s : ℝ) - h₀) / ((K N : ℝ) - k + 1)) := by
            rw [← Finset.sum_sub_distrib]
        _ = ∑ s ∈ Finset.range (h₀ + 1),
              - ((2 * (s : ℝ) - h₀) * s) /
                (((K N : ℝ) - k + s + 1) * ((K N : ℝ) - k + 1)) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            have h1 : (K N : ℝ) - k + s + 1 ≠ 0 := by linarith
            have h2 : (K N : ℝ) - k + 1 ≠ 0 := by linarith
            field_simp; ring
    have heach : ∀ s ∈ Finset.range (h₀ + 1),
        Tendsto (fun N : ℕ ↦
          (- ((2 * (s : ℝ) - h₀) * s) /
            (((K N : ℝ) - k + s + 1) * ((K N : ℝ) - k + 1))) / p N) atTop (𝓝 0) := by
      intro s _
      have hrat : Tendsto (fun N : ℕ ↦
          ((K N : ℝ) + 1) / (((K N : ℝ) - k + s + 1) * ((K N : ℝ) - k + 1))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ ↦ ((K N : ℝ) + 1) / ((K N : ℝ) - k + s + 1)) atTop (𝓝 1) :=
          (K_add_ratio_tendsto_one K hK_tendsto 1 (-(k : ℝ) + s + 1)).congr'
            (Eventually.of_forall fun N ↦ by ring)
        have hden : Tendsto (fun N : ℕ ↦ (K N : ℝ) - k + 1) atTop atTop :=
          (K_add_const_tendsto_atTop K hK_tendsto (-(k : ℝ) + 1)).congr fun N ↦ by ring
        have h2 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((K N : ℝ) - k + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hden
        have hm := h1.mul h2
        rw [mul_zero] at hm
        refine hm.congr' (Eventually.of_forall fun N ↦ ?_)
        rw [div_mul_div_comm, mul_one]
      have haux : Tendsto (fun N : ℕ ↦
          (- ((2 * (s : ℝ) - h₀) * s)) *
            (((K N : ℝ) + 1) / (((K N : ℝ) - k + s + 1) * ((K N : ℝ) - k + 1)))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := - ((2 * (s : ℝ) - h₀) * s))).mul hrat
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (g := fun N ↦ |(- ((2 * (s : ℝ) - h₀) * s)) *
          (((K N : ℝ) + 1) / (((K N : ℝ) - k + s + 1) * ((K N : ℝ) - k + 1)))|)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
      · filter_upwards [hN_le, eventually_lt_K_of_tendsto K hK_tendsto k] with N hN_leN hk_pos
        have hΔ1 : (1 : ℝ) ≤ 2 * (K N : ℝ) - N + 1 := by
          have : (N : ℝ) ≤ 2 * (K N : ℝ) := by exact_mod_cast hN_leN
          linarith
        have h1 : (K N : ℝ) - k + s + 1 ≠ 0 := by linarith
        have h2 : (K N : ℝ) - k + 1 ≠ 0 := by linarith
        have hp_eq : ((- ((2 * (s : ℝ) - h₀) * s) /
              (((K N : ℝ) - k + s + 1) * ((K N : ℝ) - k + 1))) / p N) =
            ((- ((2 * (s : ℝ) - h₀) * s)) *
              (((K N : ℝ) + 1) / (((K N : ℝ) - k + s + 1) * ((K N : ℝ) - k + 1)))) /
              (2 * (K N : ℝ) - N + 1) := by
          dsimp [p]; field_simp
        rw [Real.norm_eq_abs, hp_eq, abs_div,
          abs_of_pos (show (0 : ℝ) < 2 * (K N : ℝ) - N + 1 by linarith)]
        exact div_le_self (abs_nonneg _) hΔ1
      · simpa [Real.norm_eq_abs, abs_div, abs_mul] using
          tendsto_zero_iff_norm_tendsto_zero.mp haux
    have hsum_lim :
        Tendsto (fun N : ℕ ↦ ∑ s ∈ Finset.range (h₀ + 1),
          (- ((2 * (s : ℝ) - h₀) * s) /
            (((K N : ℝ) - k + s + 1) * ((K N : ℝ) - k + 1))) / p N) atTop (𝓝 0) := by
      simpa using tendsto_sum_finset (Finset.range (h₀ + 1)) heach
    refine hsum_lim.congr' ?_
    filter_upwards [eventually_lt_K_of_tendsto K hK_tendsto k] with N hk_pos
    rw [← Finset.sum_div, hsplit_eq N hk_pos]
  have hsecond :
      Tendsto (fun N : ℕ ↦ (1 - ∏ s ∈ Finset.range (h₀ + 1), (1 - x N s)) / p N)
        atTop (𝓝 ((h₀ + 1 : ℕ) : ℝ)) := by
    have hcomb := (hterm1.add hterm2).add hterm3
    rw [add_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hp_pos, eventually_lt_K_of_tendsto K hK_tendsto k] with N hpN hk_pos
    have hp0 : p N ≠ 0 := hpN.ne'
    have h1 := one_sub_prod_one_sub (x N) (h₀ + 1)
    change 1 - ∏ s ∈ Finset.range (h₀ + 1), (1 - x N s) =
      ∑ s ∈ Finset.range (h₀ + 1), x N s * P N s at h1
    rw [h1]
    have hx_split : ∀ s ∈ Finset.range (h₀ + 1),
        (x N s * P N s) / p N =
          ((K N : ℝ) + 1) / ((K N : ℝ) - k + s + 1) * P N s +
          (2 * (s : ℝ) - h₀) / ((K N : ℝ) - k + s + 1) * ((P N s - 1) / p N) +
          ((2 * (s : ℝ) - h₀) / ((K N : ℝ) - k + s + 1)) / p N := fun s _ ↦ by
      have hx_eq : x N s / p N =
          ((K N : ℝ) + 1) / ((K N : ℝ) - k + s + 1) +
            ((2 * (s : ℝ) - h₀) / ((K N : ℝ) - k + s + 1)) / p N := by
        have hden0 : (K N : ℝ) - k + s + 1 ≠ 0 := by linarith
        have hK0 : (K N : ℝ) + 1 ≠ 0 := by positivity
        have hΔ0 : 2 * (K N : ℝ) - N + 1 ≠ 0 := by intro h; simp [p, h] at hp0
        dsimp [x, p]; field_simp
      calc (x N s * P N s) / p N
          = (x N s / p N) * P N s := by ring
        _ = (x N s / p N) + (x N s / p N) * (P N s - 1) := by ring
        _ = ((K N : ℝ) + 1) / ((K N : ℝ) - k + s + 1) +
              ((2 * (s : ℝ) - h₀) / ((K N : ℝ) - k + s + 1)) / p N +
              (((K N : ℝ) + 1) / ((K N : ℝ) - k + s + 1) +
                ((2 * (s : ℝ) - h₀) / ((K N : ℝ) - k + s + 1)) / p N) * (P N s - 1) := by
            rw [hx_eq]
        _ = ((K N : ℝ) + 1) / ((K N : ℝ) - k + s + 1) * P N s +
              (2 * (s : ℝ) - h₀) / ((K N : ℝ) - k + s + 1) * ((P N s - 1) / p N) +
              ((2 * (s : ℝ) - h₀) / ((K N : ℝ) - k + s + 1)) / p N := by ring
    have hsum_s :
        ∑ s ∈ Finset.range (h₀ + 1), (x N s * P N s) / p N =
          ∑ s ∈ Finset.range (h₀ + 1),
            (((K N : ℝ) + 1) / ((K N : ℝ) - k + s + 1) * P N s +
              (2 * (s : ℝ) - h₀) / ((K N : ℝ) - k + s + 1) * ((P N s - 1) / p N) +
              ((2 * (s : ℝ) - h₀) / ((K N : ℝ) - k + s + 1)) / p N) :=
      Finset.sum_congr rfl hx_split
    conv_lhs => rw [Finset.sum_div]
    conv_rhs => rw [Finset.sum_div, hsum_s, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hfirst := choose_sub_choose_sub_ratio_tendsto hkm K hK_le hK_tendsto
  have hlim : Tendsto
      (fun N : ℕ ↦ ((Nat.choose (N - m) (K N - k) : ℝ) / (Nat.choose N (K N) : ℝ)) *
        ((1 - ∏ s ∈ Finset.range (h₀ + 1), (1 - x N s)) / p N))
      atTop (𝓝 ((1 / 2 : ℝ) ^ m * ((h₀ + 1 : ℕ) : ℝ))) := hfirst.mul hsecond
  have htarget_eq : (1 / 2 : ℝ) ^ m * ((h₀ + 1 : ℕ) : ℝ) = ((h₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
    rw [one_div, inv_pow, mul_comm, div_eq_mul_inv]
  rw [htarget_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [hK_le, hN_le, hp_pos, eventually_ge_atTop (4 * (m + k + 1)),
    hK_tendsto.eventually (Metric.ball_mem_nhds (1 / 2) (by norm_num : (0 : ℝ) < 1 / 4))]
    with N hKN hN2K hpN hNbig hKball
  rw [Real.dist_eq, abs_lt] at hKball
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hk1 : (1 / 4 : ℝ) * N < K N := (lt_div_iff₀ hNpos).mp (by linarith [hKball.1])
  have hk2 : (K N : ℝ) < (3 / 4 : ℝ) * N := (div_lt_iff₀ hNpos).mp (by linarith [hKball.2])
  have hN_r : (4 * (m + k + 1) : ℝ) ≤ N := by exact_mod_cast hNbig
  have hmN : m ≤ N := by omega
  have hkK_r : (k : ℝ) ≤ K N := by
    have : (k : ℝ) ≤ m + k + 1 := by linarith
    linarith
  have hkK : k ≤ K N := by exact_mod_cast hkK_r
  have hrmq : (K N - k) + h₀ + 1 ≤ N - m := by
    have hdiff_r : ((K N - k : ℕ) : ℝ) + h₀ + 1 ≤ ((N - m : ℕ) : ℝ) := by
      have h1 : (h₀ : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (Nat.sub_le (2 * k) m)
      rw [Nat.cast_sub hkK, Nat.cast_sub hmN]
      linarith
    exact_mod_cast hdiff_r
  have hleq_sh : N - m ≤ 2 * (K N - k) + h₀ := by
    have : 2 * (K N - k) + h₀ = 2 * K N - m := by omega
    omega
  have hch_le : Nat.choose (N - m) (K N - k + h₀ + 1) ≤ Nat.choose (N - m) (K N - k) :=
    choose_le_of_le_add (by omega) (by omega)
  change ((Nat.choose (N - m) (K N - k) : ℝ) / (Nat.choose N (K N) : ℝ)) *
      ((1 - ∏ s ∈ Finset.range (h₀ + 1), (1 - x N s)) / p N) =
    ((shiftedBallotFormula h₀ (N - m) (K N - k) : ℕ) : ℝ) /
      ((Nat.choose N (K N) - Nat.choose N (K N + 1) : ℕ) : ℝ)
  simp only [shiftedBallotFormula, hleq_sh, ↓reduceIte]
  rw [Nat.cast_sub hch_le, show K N - k + h₀ + 1 = (K N - k) + (h₀ + 1) by omega,
    choose_add_eq_choose_mul_prod (N - m) (K N - k) (h₀ + 1)]
  have hprod_x :
      ∏ s ∈ Finset.range (h₀ + 1),
          ((((N - m : ℕ) : ℝ) - (((K N - k : ℕ) : ℝ) + s)) / (((K N - k : ℕ) : ℝ) + s + 1)) =
        ∏ s ∈ Finset.range (h₀ + 1), (1 - x N s) := by
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [Nat.cast_sub hmN, Nat.cast_sub hkK]
    have hden0 : (K N : ℝ) - k + s + 1 ≠ 0 := by linarith
    dsimp [x]; field_simp
    have hh0 : (h₀ : ℝ) = 2 * (k : ℝ) - m := by
      dsimp [h₀]; rw [Nat.cast_sub hm2k]; push_cast; rfl
    rw [hh0]; ring
  rw [hprod_x, choose_sub_choose_succ_eq hKN hN2K]
  have hKpos : (Nat.choose N (K N) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hKN)
  have hp0 : p N ≠ 0 := hpN.ne'
  dsimp [p] at hp0 ⊢
  field_simp

end BallotRatio

section MeanderUniqueness

private theorem isLatticePrefix_of_mem_latticeSequences {n : ℕ} (w : Fin n → Fin 2)
    {x : ℕ → Fin 2} (hxw : x ∈ prefixCyl w) (hxL : x ∈ latticeSequences (Fin 2)) :
    IsLatticePrefix w := by
  have heq : prependPrefix w (shiftTail n x) = x := prependPrefix_shiftTail_eq hxw
  exact isLatticePrefix_of_prependPrefix_mem_latticeSequences (heq ▸ hxL)

private def meanderRatioAt {m : ℕ} (w : Fin m → Fin 2) (N K : ℕ) : ℝ :=
  let _ := Classical.decPred (@IsLatticePrefix (Fin 2) _ N)
  let k := Multiset.count 1 (prefixMultiset w)
  let Lset := (Finset.univ : Finset (Fin N → Fin 2)).filter
    fun v ↦ IsLatticePrefix v ∧ Multiset.count 1 (prefixMultiset v) = K
  if hmN : m ≤ N then
    let Lext := (Finset.univ : Finset (Fin N → Fin 2)).filter
      fun v ↦ IsLatticePrefix v ∧ Multiset.count 1 (prefixMultiset v) = K ∧
        ∀ i : Fin m, v (Fin.castLE hmN i) = w i
    if k ≤ K ∧ K ≤ N ∧ N ≤ 2 * K then (Lext.card : ℝ) / (Lset.card : ℝ) else 0
  else 0

private def meanderRatioFun {m : ℕ} (w : Fin m → Fin 2) (N : ℕ) (x : ℕ → Fin 2) : ℝ :=
  meanderRatioAt w N (prefixCount x N 1)

private theorem measurable_meanderRatioFun {m : ℕ} (w : Fin m → Fin 2) (N : ℕ) :
    Measurable (meanderRatioFun w N) :=
  (measurable_of_countable (meanderRatioAt w N)).comp (measurable_prefixCount' N 1)

private theorem norm_meanderRatioFun_le {m : ℕ} (w : Fin m → Fin 2) (N : ℕ) (x : ℕ → Fin 2) :
    ‖meanderRatioFun w N x‖ ≤ (1 : ℝ) := by
  classical
  dsimp only [meanderRatioFun, meanderRatioAt]
  by_cases hmN : m ≤ N
  · simp only [hmN, ↓reduceDIte]
    split_ifs with hK
    · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      refine div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_card fun v hv ↦ ?_))
        (Nat.cast_nonneg _)
      obtain ⟨hv1, hv2, _⟩ := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, hv2⟩
    · simp
  · simp [hmN]

private theorem integral_meanderRatioFun_eq {μ : Measure (ℕ → Fin 2)} [IsProbabilityMeasure μ]
    (hcent : IsLatticeCentral (Fin 2) μ) {m : ℕ} {w : Fin m → Fin 2} (hw : IsLatticePrefix w)
    {N : ℕ} (hmN : m ≤ N) :
    ∫ x, meanderRatioFun w N x ∂μ = μ.real (prefixCyl w) := by
  classical
  have hcompl_μ : μ (latticeSequences (Fin 2))ᶜ = 0 := (isLatticeCentral_iff.mp hcent).1
  set k := Multiset.count 1 (prefixMultiset w)
  have hg_int : Integrable (meanderRatioFun w N) μ := (integrable_const (1 : ℝ)).mono'
    (measurable_meanderRatioFun w N).aestronglyMeasurable
    (ae_of_all _ (norm_meanderRatioFun_le w N))
  let cell : ℕ → Set (ℕ → Fin 2) := fun K ↦
    latticeSequences (Fin 2) ∩ { x | prefixCount x N 1 = K }
  have hcell_meas : ∀ K : ℕ, MeasurableSet (cell K) := fun K ↦
    measurableSet_latticeSequences.inter
      (measurableSet_eq_fun (measurable_prefixCount' N 1) measurable_const)
  have hcell_disj : (Finset.range (N + 1) : Set ℕ).PairwiseDisjoint cell :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      hne (hx₁.2.symm.trans hx₂.2)
  have hcell_union :
      (⋃ K ∈ Finset.range (N + 1), cell K) = latticeSequences (Fin 2) := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_range, cell, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, _, hxL, _⟩ ↦ hxL,
      fun hxL ↦ ⟨prefixCount x N 1, Nat.lt_succ_of_le (prefixCount_le x N 1), hxL, rfl⟩⟩
  let Lset (K : ℕ) : Finset (Fin N → Fin 2) :=
    (Finset.univ : Finset (Fin N → Fin 2)).filter
      fun v ↦ IsLatticePrefix v ∧ Multiset.count 1 (prefixMultiset v) = K
  let Lext (K : ℕ) : Finset (Fin N → Fin 2) :=
    (Finset.univ : Finset (Fin N → Fin 2)).filter
      fun v ↦ IsLatticePrefix v ∧ Multiset.count 1 (prefixMultiset v) = K ∧
        ∀ i : Fin m, v (Fin.castLE hmN i) = w i
  have hterm : ∀ K ∈ Finset.range (N + 1),
      ∫ x in cell K, meanderRatioFun w N x ∂μ = μ.real (prefixCyl w ∩ cell K) := fun K hKmem ↦ by
    have hKN : K ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hKmem)
    by_cases hN2K : N ≤ 2 * K
    · by_cases hkK : k ≤ K
      · have hconst : Set.EqOn (meanderRatioFun w N)
            (fun _ ↦ ((Lext K).card : ℝ) / ((Lset K).card : ℝ)) (cell K) := by
          intro x hx
          have hK : prefixCount x N 1 = K := hx.2
          dsimp only [meanderRatioFun, meanderRatioAt]
          rw [hK]
          simp only [hmN, ↓reduceDIte, show Multiset.count 1 (prefixMultiset w) ≤ K from hkK,
            hKN, hN2K, and_self, ↓reduceIte]
          congr 2
        rw [setIntegral_congr_fun (hcell_meas K) hconst, setIntegral_const, smul_eq_mul, mul_comm]
        have hcell_sub : cell K ⊆ ⋃ v ∈ Lset K, prefixCyl v := by
          rintro x ⟨hxL, hxK⟩
          rw [Set.mem_iUnion₂]
          refine ⟨fun i : Fin N ↦ x i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            isLatticePrefix_of_mem_latticeSequences _ (mem_prefixCyl.mpr fun _ ↦ rfl) hxL, ?_⟩,
            mem_prefixCyl.mpr fun _ ↦ rfl⟩
          rw [← wordCount_def, ← prefixCount_eq_wordCount]; exact hxK
        have hcell_sup : ∀ v ∈ Lset K, prefixCyl v ∩ latticeSequences (Fin 2) ⊆ cell K := by
          rintro v hv x ⟨hxv, hxL⟩
          refine ⟨hxL, ?_⟩
          change prefixCount x N 1 = K
          rw [prefixCount_of_mem_prefixCyl hxv 1, wordCount_def]
          exact (Finset.mem_filter.mp hv).2.2
        have hcell_ae : (cell K : Set (ℕ → Fin 2)) =ᵐ[μ] ⋃ v ∈ Lset K, prefixCyl v := by
          filter_upwards [ae_iff.mpr hcompl_μ] with x hxL
          refine ⟨fun hx ↦ hcell_sub hx, fun hxv ↦ ?_⟩
          obtain ⟨v, hv, hxmem⟩ := Set.mem_iUnion₂.mp hxv
          exact hcell_sup v hv ⟨hxmem, hxL⟩
        have hcyl_w_ae : (prefixCyl w ∩ cell K : Set (ℕ → Fin 2)) =ᵐ[μ]
            ⋃ v ∈ Lext K, prefixCyl v := by
          filter_upwards [ae_iff.mpr hcompl_μ] with x hxL
          refine ⟨fun ⟨hxw, hxC⟩ ↦ ?_, fun hxv ↦ ?_⟩
          · rw [Set.mem_iUnion₂]
            refine ⟨fun i : Fin N ↦ x i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              isLatticePrefix_of_mem_latticeSequences _ (mem_prefixCyl.mpr fun _ ↦ rfl) hxL,
              ?_, fun i ↦ mem_prefixCyl.mp hxw i⟩, mem_prefixCyl.mpr fun _ ↦ rfl⟩
            rw [← wordCount_def, ← prefixCount_eq_wordCount]; exact hxC.2
          · obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hxv
            obtain ⟨hv1, hv2, hv3⟩ := (Finset.mem_filter.mp hv).2
            have hv_mem : v ∈ Lset K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, hv2⟩
            exact ⟨mem_prefixCyl.mpr fun i ↦ (mem_prefixCyl.mp hxv _).trans (hv3 i),
              hcell_sup v hv_mem ⟨hxv, hxL⟩⟩
        have hc_pos : 0 < (Lset K).card := by
          rw [show (Lset K).card =
            ((Finset.univ : Finset (Fin N → Fin 2)).filter
              fun v ↦ IsLatticePrefix v ∧ Multiset.count 1 (prefixMultiset v) = K).card
            from rfl, card_latticePrefix_fin2_count]
          simp only [hN2K, ↓reduceIte]
          exact ballot_sub_pos hKN hN2K
        obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hc_pos
        have hv₀_lat : IsLatticePrefix v₀ := (Finset.mem_filter.mp hv₀).2.1
        have hv₀_cnt : Multiset.count 1 (prefixMultiset v₀) = K :=
          (Finset.mem_filter.mp hv₀).2.2
        have hmult_eq : ∀ v ∈ Lset K, prefixMultiset v = prefixMultiset v₀ := fun v hv ↦ by
          ext a
          have hvcnt : Multiset.count 1 (prefixMultiset v) = K := (Finset.mem_filter.mp hv).2.2
          have htot : ∀ u : Fin N → Fin 2, Multiset.count (0 : Fin 2) (prefixMultiset u) +
              Multiset.count (1 : Fin 2) (prefixMultiset u) = N := fun u ↦ by
            rw [← wordCount_def u 0, ← wordCount_def u 1, ← Fin.sum_univ_two, sum_wordCount]
          fin_cases a
          · have h0 := htot v; have h0' := htot v₀
            change Multiset.count (0 : Fin 2) _ = Multiset.count (0 : Fin 2) _; omega
          · exact hvcnt.trans hv₀_cnt.symm
        have hcyl_eq_v : ∀ v ∈ Lset K, μ.real (prefixCyl v) = μ.real (prefixCyl v₀) := by
          intro v hv
          have hv_lat := (Finset.mem_filter.mp hv).2.1
          have heq := (isLatticeCentral_iff.mp hcent).2 N v v₀ hv_lat hv₀_lat
            (hmult_eq v hv) MeasurableSet.univ
          simp only [Set.preimage_univ, Set.inter_univ] at heq
          rw [measureReal_def, measureReal_def, heq]
        have hmeas_Lset : μ.real (cell K) = (Lset K).card * μ.real (prefixCyl v₀) := by
          rw [measureReal_congr hcell_ae,
            measureReal_biUnion_finset (μ := μ) (s := Lset K)
              (prefixCyl_pairwiseDisjoint N _) fun _ _ ↦ measurableSet_prefixCyl _,
            Finset.sum_congr rfl hcyl_eq_v, Finset.sum_const, nsmul_eq_mul]
        have hmeas_Lext : μ.real (prefixCyl w ∩ cell K) =
            (Lext K).card * μ.real (prefixCyl v₀) := by
          rw [measureReal_congr hcyl_w_ae,
            measureReal_biUnion_finset (μ := μ) (s := Lext K)
              (prefixCyl_pairwiseDisjoint N _) fun _ _ ↦ measurableSet_prefixCyl _,
            Finset.sum_congr rfl fun v hv ↦ hcyl_eq_v v (by
              obtain ⟨hv1, hv2, _⟩ := (Finset.mem_filter.mp hv).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, hv2⟩),
            Finset.sum_const, nsmul_eq_mul]
        have hcard_ne : ((Lset K).card : ℝ) ≠ 0 := by exact_mod_cast hc_pos.ne'
        rw [hmeas_Lset, hmeas_Lext, div_mul_eq_mul_div,
          mul_comm _ (μ.real (prefixCyl v₀)), ← mul_assoc, mul_div_cancel_right₀ _ hcard_ne,
          mul_comm]
      · have hempty : Lext K = ∅ := by
          rw [← Finset.card_eq_zero,
            show (Lext K).card = _ from card_latticePrefix_fin2_ext_count hmN hw K]
          simp only [show ¬ Multiset.count 1 (prefixMultiset w) ≤ K from hkK, ↓reduceIte]
        have hcell_w_null : μ (prefixCyl w ∩ cell K) = 0 := by
          have hsub : prefixCyl w ∩ cell K ⊆ (latticeSequences (Fin 2))ᶜ := by
            rintro x ⟨hxw, hxL, hxK⟩
            have hbad : (fun i : Fin N ↦ x i) ∈ Lext K :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                isLatticePrefix_of_mem_latticeSequences _ (mem_prefixCyl.mpr fun _ ↦ rfl) hxL,
                by rw [← wordCount_def, ← prefixCount_eq_wordCount]; exact hxK,
                fun i ↦ mem_prefixCyl.mp hxw i⟩
            rw [hempty] at hbad
            exact False.elim (Finset.notMem_empty _ hbad)
          exact measure_mono_null hsub hcompl_μ
        have hzero : Set.EqOn (meanderRatioFun w N) 0 (cell K) := fun x hx ↦ by
          have hK : prefixCount x N 1 = K := hx.2
          dsimp only [meanderRatioFun, meanderRatioAt]
          rw [hK]
          simp [hmN, show ¬ Multiset.count 1 (prefixMultiset w) ≤ K from hkK]
        rw [setIntegral_congr_fun (hcell_meas K) hzero]
        change ∫ _ in cell K, (0 : ℝ) ∂μ = μ.real (prefixCyl w ∩ cell K)
        rw [setIntegral_const, smul_zero, measureReal_def, hcell_w_null, ENNReal.toReal_zero]
    · have hcell_empty : cell K = ∅ := by
        ext x; simp only [cell, Set.mem_inter_iff, mem_latticeSequences, isLatticeSeq_iff,
          Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hxL hcnt
        have h01 := hxL (by decide : (0 : Fin 2) < 1) N
        have hsum := sum_prefixCount x N; rw [Fin.sum_univ_two] at hsum; omega
      rw [hcell_empty, Set.inter_empty, setIntegral_empty, measureReal_empty]
  have huniv_ae : (Set.univ : Set (ℕ → Fin 2)) =ᵐ[μ] latticeSequences (Fin 2) := by
    filter_upwards [ae_iff.mpr hcompl_μ] with x hx
    exact ⟨fun _ ↦ hx, fun _ ↦ Set.mem_univ x⟩
  calc ∫ x, meanderRatioFun w N x ∂μ
      = ∫ x in (Set.univ : Set (ℕ → Fin 2)), meanderRatioFun w N x ∂μ := (setIntegral_univ).symm
    _ = ∫ x in latticeSequences (Fin 2), meanderRatioFun w N x ∂μ :=
        setIntegral_congr_set huniv_ae
    _ = ∫ x in ⋃ K ∈ Finset.range (N + 1), cell K, meanderRatioFun w N x ∂μ := by
        rw [hcell_union]
    _ = ∑ K ∈ Finset.range (N + 1), ∫ x in cell K, meanderRatioFun w N x ∂μ :=
        integral_biUnion_finset (Finset.range (N + 1)) (fun K _ ↦ hcell_meas K)
          hcell_disj fun _ _ ↦ hg_int.integrableOn
    _ = ∑ K ∈ Finset.range (N + 1), μ.real (prefixCyl w ∩ cell K) :=
        Finset.sum_congr rfl hterm
    _ = μ.real (⋃ K ∈ Finset.range (N + 1), prefixCyl w ∩ cell K) :=
        (measureReal_biUnion_finset (fun K₁ h1 K₂ h2 hne ↦
          (hcell_disj h1 h2 hne).mono Set.inter_subset_right Set.inter_subset_right)
          fun K _ ↦ (measurableSet_prefixCyl w).inter (hcell_meas K)).symm
    _ = μ.real (prefixCyl w ∩ latticeSequences (Fin 2)) := by
        rw [← Set.inter_iUnion₂, hcell_union]
    _ = μ.real (prefixCyl w) := by
        rw [measureReal_def, measure_inter_conull hcompl_μ, ← measureReal_def]

private theorem eq_meanderMeasure_of_isLatticeCentral_hasEmpiricalFreqs {μ : Measure (ℕ → Fin 2)}
    [IsProbabilityMeasure μ] (hcent : IsLatticeCentral (Fin 2) μ)
    (hfreq : HasEmpiricalFreqs μ fairFin2Freqs) :
    μ = meanderMeasure := by
  classical
  refine measure_eq_of_fin_marginals_eq fun m S _ ↦ ?_
  have hcyl_eq : ∀ w : Fin m → Fin 2, μ (prefixCyl w) = meanderMeasure (prefixCyl w) := by
    intro w
    have hcompl_μ : μ (latticeSequences (Fin 2))ᶜ = 0 := (isLatticeCentral_iff.mp hcent).1
    by_cases hw : IsLatticePrefix w
    · set k := Multiset.count 1 (prefixMultiset w)
      have hmk : m ≤ 2 * k := by
        have hle := (isLatticePrefix_fin2_iff w).mp hw m le_rfl
        have hfilt : (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < m ∧ w i = 1) =
            Finset.univ.filter fun i : Fin m ↦ w i = 1 := by ext i; simp
        rwa [hfilt, ← count_prefixMultiset] at hle
      have hkm : k ≤ m := by
        dsimp [k]; rw [count_prefixMultiset]
        exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)
      have hae_lim : ∀ᵐ x ∂μ, Tendsto (fun N : ℕ ↦ meanderRatioFun w N x) atTop
          (𝓝 (((2 * k - m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)) := by
        filter_upwards [ae_iff.mpr hcompl_μ,
          (hasEmpiricalFreqs_iff μ fairFin2Freqs).mp hfreq 1] with x hxL hxfreq
        rw [fairFin2Freqs_apply] at hxfreq
        have hK_le : ∀ᶠ N in atTop, prefixCount x N 1 ≤ N :=
          Eventually.of_forall fun N ↦ prefixCount_le x N 1
        have hN_le : ∀ᶠ N in atTop, N ≤ 2 * prefixCount x N 1 := Eventually.of_forall fun N ↦ by
          have h01 := (isLatticeSeq_iff x).mp (mem_latticeSequences.mp hxL)
            (by decide : (0 : Fin 2) < 1) N
          have hsum := sum_prefixCount x N; rw [Fin.sum_univ_two] at hsum; omega
        have hk_large : ∀ᶠ N in atTop, k ≤ prefixCount x N 1 := by
          filter_upwards [eventually_lt_K_of_tendsto (fun N ↦ prefixCount x N 1) hxfreq k]
            with N hNk
          exact_mod_cast hNk.le
        have hrat := ballotRatio_tendsto hkm hmk (fun N ↦ prefixCount x N 1) hK_le hN_le hxfreq
        refine hrat.congr' ?_
        filter_upwards [eventually_ge_atTop m, hk_large, hK_le, hN_le]
          with N hmN hkK hKN hN2K
        dsimp only [meanderRatioFun, meanderRatioAt]
        simp only [hmN, ↓reduceDIte, show Multiset.count 1 (prefixMultiset w) ≤ prefixCount x N 1
          from hkK, hKN, hN2K, and_self, ↓reduceIte]
        rw [card_latticePrefix_fin2_ext_count hmN hw,
          show ((Finset.univ : Finset (Fin N → Fin 2)).filter
            fun v ↦ IsLatticePrefix v ∧ Multiset.count 1 (prefixMultiset v) =
              prefixCount x N 1).card = _ from card_latticePrefix_fin2_count N (prefixCount x N 1)]
        simp only [hN2K, ↓reduceIte, show Multiset.count 1 (prefixMultiset w) ≤ prefixCount x N 1
          from hkK]
        congr 2
      have hlim_int : Tendsto (fun N : ℕ ↦ ∫ x, meanderRatioFun w N x ∂μ) atTop
          (𝓝 (((2 * k - m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)) := by
        simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun N ↦ (measurable_meanderRatioFun w N).aestronglyMeasurable) (integrable_const (1 : ℝ))
          (fun N ↦ ae_of_all _ (norm_meanderRatioFun_le w N)) hae_lim
      have hlim_const : Tendsto (fun N : ℕ ↦ ∫ x, meanderRatioFun w N x ∂μ) atTop
          (𝓝 (μ.real (prefixCyl w))) :=
        tendsto_const_nhds.congr'
          ((eventually_ge_atTop m).mono fun N hmN ↦ (integral_meanderRatioFun_eq hcent hw hmN).symm)
      rw [← ofReal_measureReal (measure_ne_top μ (prefixCyl w)),
        tendsto_nhds_unique hlim_const hlim_int, meanderMeasure_prefixCyl]
      simp [hw, k]
    · have hnull : prefixCyl w ⊆ (latticeSequences (Fin 2))ᶜ := fun x hxw hxL ↦
        hw (isLatticePrefix_of_mem_latticeSequences w hxw hxL)
      rw [measure_mono_null hnull hcompl_μ, meanderMeasure_prefixCyl]; simp [hw]
  have hpre : prefixProj (Fin 2) m ⁻¹' S = ⋃ w ∈ S.toFinite.toFinset, prefixCyl w := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.Finite.mem_toFinset, exists_prop,
      mem_prefixCyl]
    exact ⟨fun hx ↦ ⟨fun i ↦ x i, hx, fun _ ↦ rfl⟩,
      fun ⟨w, hw, hxw⟩ ↦ (show prefixProj (Fin 2) m x = w from funext hxw) ▸ hw⟩
  rw [Measure.map_apply (measurable_prefixProj m) S.toFinite.measurableSet,
    Measure.map_apply (measurable_prefixProj m) S.toFinite.measurableSet, hpre,
    measure_biUnion_finset (prefixCyl_pairwiseDisjoint m _) fun w _ ↦ measurableSet_prefixCyl w,
    measure_biUnion_finset (prefixCyl_pairwiseDisjoint m _) fun w _ ↦ measurableSet_prefixCyl w]
  exact Finset.sum_congr rfl fun w _ ↦ hcyl_eq w

/-- **Uniqueness of Pitman's Brownian meander (`arXiv:2210.08543`, Section 3.2)**:
any tail-ergodic lattice-central probability measure `μ` on `ℕ → Fin 2` with limiting empirical
frequency `empiricalFreq μ 1 = 1 / 2` coincides with `meanderMeasure`. -/
theorem eq_meanderMeasure_of_isLatticeCentral_isTailErgodic {μ : Measure (ℕ → Fin 2)}
    [IsProbabilityMeasure μ] (hcent : IsLatticeCentral (Fin 2) μ) (herg : IsTailErgodic μ)
    (hfreq1 : empiricalFreq μ 1 = 1 / 2) :
    μ = meanderMeasure := by
  have hsum : empiricalFreq μ 0 + empiricalFreq μ 1 = 1 := by
    simpa [Fin.sum_univ_two] using
      (isProbabilityVector_empiricalFreq_of_isLatticeCentral hcent herg).sum_eq_one
  have hfreq_eq : empiricalFreq μ = fairFin2Freqs := by
    ext a
    fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue, fairFin2Freqs_apply]; linarith
    · simp only [Fin.mk_one, Fin.isValue, fairFin2Freqs_apply, hfreq1]
  exact eq_meanderMeasure_of_isLatticeCentral_hasEmpiricalFreqs hcent
    (hfreq_eq ▸ hasEmpiricalFreqs_empiricalFreq_of_isLatticeCentral_isTailErgodic hcent herg)

private theorem isLatticeCentral_cond_tailSigma {P : Type*} [PartialOrder P] [MeasurableSpace P]
    {μ : Measure (ℕ → P)} (hcent : IsLatticeCentral P μ) {s : Set (ℕ → P)}
    (hs : MeasurableSet[tailSigma P] s) :
    IsLatticeCentral P (μ[|s]) := by
  rw [tailSigma_def] at hs
  have hs_meas : MeasurableSet s :=
    (iInf_le (fun n ↦ MeasurableSpace.comap (shiftTail n) inferInstance) 0).trans
      (measurable_shiftTail 0).comap_le s hs
  rw [isLatticeCentral_iff] at hcent ⊢
  refine ⟨?_, fun n w₁ w₂ hw₁ hw₂ hm B hB ↦ ?_⟩
  · rw [cond_apply hs_meas, measure_mono_null Set.inter_subset_right hcent.1, mul_zero]
  · have hs_n : MeasurableSet[MeasurableSpace.comap (shiftTail n) inferInstance] s :=
      (iInf_le (fun m ↦ MeasurableSpace.comap (shiftTail m) inferInstance) n) s hs
    obtain ⟨T, hT, hTs⟩ := hs_n
    rw [cond_apply hs_meas, cond_apply hs_meas]
    congr 1
    rw [← hTs]
    have hpre : ∀ w : Fin n → P,
        (shiftTail n) ⁻¹' T ∩ (prefixCyl w ∩ (shiftTail n) ⁻¹' B) =
          prefixCyl w ∩ (shiftTail n) ⁻¹' (T ∩ B) := fun w ↦ by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage]; tauto
    rw [hpre w₁, hpre w₂]
    exact hcent.2 n w₁ w₂ hw₁ hw₂ hm (hT.inter hB)

/-- **Tail ergodicity of Pitman's Brownian meander (`arXiv:2210.08543`, Section 3.2)**:
`meanderMeasure` is tail ergodic (`IsTailErgodic meanderMeasure`). -/
theorem isTailErgodic_meanderMeasure : IsTailErgodic meanderMeasure := by
  rw [isTailErgodic_iff]
  intro s hs
  by_contra! hneither
  obtain ⟨hne0, hne1⟩ := hneither
  have hs_meas : MeasurableSet s :=
    (iInf_le (fun n ↦ MeasurableSpace.comap (shiftTail n) inferInstance) 0).trans
      (measurable_shiftTail 0).comap_le s (by rwa [← tailSigma_def])
  have hs_pos : 0 < meanderMeasure s := pos_iff_ne_zero.mpr hne0
  let μs : Measure (ℕ → Fin 2) := meanderMeasure[|s]
  have hprob_s : IsProbabilityMeasure μs :=
    cond_isProbabilityMeasure_of_finite hs_pos.ne' (measure_ne_top meanderMeasure s)
  have hcent_s : IsLatticeCentral (Fin 2) μs :=
    isLatticeCentral_cond_tailSigma isLatticeCentral_meanderMeasure hs
  have hfreq_s : HasEmpiricalFreqs μs fairFin2Freqs :=
    hasEmpiricalFreqs_cond hasEmpiricalFreqs_meanderMeasure hs_meas hs_pos
      (measure_ne_top meanderMeasure s)
  have hμ_eq : μs = meanderMeasure :=
    eq_meanderMeasure_of_isLatticeCentral_hasEmpiricalFreqs hcent_s hfreq_s
  have h1 : μs s = 1 := by
    dsimp [μs]
    rw [cond_apply hs_meas, Set.inter_self,
      ENNReal.inv_mul_cancel hs_pos.ne' (measure_ne_top meanderMeasure s)]
  exact hne1 (hμ_eq ▸ h1)

/-- **Unique lattice-central measure on `Fin 2` at `(1 / 2, 1 / 2)` (`arXiv:2210.08543`,
Section 3.2)**: `meanderMeasure` is the unique lattice-central, tail-ergodic probability measure
on `ℕ → Fin 2` with fair empirical frequencies `(1 / 2, 1 / 2)`. -/
theorem existsUnique_latticeCentral_fairFin2 :
    ∃! μ : Measure (ℕ → Fin 2),
      IsProbabilityMeasure μ ∧ IsLatticeCentral (Fin 2) μ ∧
        IsTailErgodic μ ∧ empiricalFreq μ = fairFin2Freqs :=
  ⟨meanderMeasure,
    ⟨instIsProbabilityMeasureMeanderMeasure, isLatticeCentral_meanderMeasure,
      isTailErgodic_meanderMeasure,
      empiricalFreq_eq_of_hasEmpiricalFreqs hasEmpiricalFreqs_meanderMeasure⟩,
    fun _ ⟨hprob, hcent, herg, hfreq⟩ ↦
      @eq_meanderMeasure_of_isLatticeCentral_isTailErgodic _ hprob hcent herg
        (by rw [hfreq, fairFin2Freqs_apply])⟩

/-- **Unified `λ ≥ 1 / 2` uniqueness on `Fin 2` (`arXiv:2210.08543`, Section 3.2, `main.tex`, line
202)**: for every probability vector `Λ : Fin 2 → ℝ` with `1 / 2 ≤ Λ 1` (`Λ 0 ≤ Λ 1`), there is a
unique lattice-central, tail-ergodic probability measure on `ℕ → Fin 2` with empirical frequencies
`Λ` (namely `meanderMeasure` when `Λ 1 = 1 / 2` and `latticeBernoulliMeasure hΛ` when
`1 / 2 < Λ 1`). -/
theorem existsUnique_latticeCentral_fin2_ge_half {Λ : Fin 2 → ℝ} (hΛ : IsProbabilityVector Λ)
    (hge : 1 / 2 ≤ Λ 1) :
    ∃! μ : Measure (ℕ → Fin 2),
      IsProbabilityMeasure μ ∧ IsLatticeCentral (Fin 2) μ ∧
        IsTailErgodic μ ∧ empiricalFreq μ = Λ := by
  rcases eq_or_lt_of_le hge with heq | hlt
  · have hΛ_eq : Λ = fairFin2Freqs := by
      ext a
      have hsum : Λ 0 + Λ 1 = 1 := by simpa [Fin.sum_univ_two] using hΛ.sum_eq_one
      fin_cases a
      · simp only [Fin.zero_eta, Fin.isValue, fairFin2Freqs_apply]; linarith
      · simp [← heq]
    rw [hΛ_eq]
    exact existsUnique_latticeCentral_fairFin2
  · have hord : AgreesWithOrder Λ := by
      rw [agreesWithOrder_fin2_iff]
      have hsum : Λ 0 + Λ 1 = 1 := by simpa [Fin.sum_univ_two] using hΛ.sum_eq_one
      linarith
    exact existsUnique_latticeCentral_of_agreesWithOrder hΛ hord

/-- **Section 3.2 (`main.tex`, lines 181–188)**: `meanderMeasure` is distinct from every
conditioned Bernoulli measure `latticeBernoulliMeasure hΛ` on `ℕ → Fin 2`, demonstrating that
comparable-element ties fall outside the positive-Bernoulli stratum of Step 2 in Theorem 2. -/
theorem meanderMeasure_ne_latticeBernoulliMeasure {Λ : Fin 2 → ℝ} (hΛ : IsProbabilityVector Λ) :
    meanderMeasure ≠ latticeBernoulliMeasure hΛ := by
  intro hμ
  by_cases hpos : 0 < bernoulliSeqMeasure hΛ (latticeSequences (Fin 2))
  · have hfreq2 : HasEmpiricalFreqs meanderMeasure Λ := by
      rw [hμ, latticeBernoulliMeasure_def]
      exact hasEmpiricalFreqs_cond (hasEmpiricalFreqs_bernoulliSeqMeasure hΛ)
        measurableSet_latticeSequences hpos (measure_ne_top _ _)
    have hΛ_eq : Λ = fairFin2Freqs := by
      funext a
      obtain ⟨x, hx1, hx2⟩ := (Filter.Eventually.and
        ((hasEmpiricalFreqs_iff _ _).mp hasEmpiricalFreqs_meanderMeasure a)
        ((hasEmpiricalFreqs_iff _ _).mp hfreq2 a)).exists
      exact tendsto_nhds_unique hx2 hx1
    have hzero : bernoulliSeqMeasure hΛ (latticeSequences (Fin 2)) = 0 := by
      rw [show bernoulliSeqMeasure hΛ =
          bernoulliSeqMeasure isProbabilityVector_fairFin2Freqs by congr 1]
      exact bernoulliSeqMeasure_latticeSequences_fairFin2_eq_zero
    exact hpos.ne' hzero
  · have hzero : bernoulliSeqMeasure hΛ (latticeSequences (Fin 2)) = 0 :=
      le_antisymm (not_lt.mp hpos) bot_le
    have huniv : meanderMeasure Set.univ = 0 := by
      rw [hμ, latticeBernoulliMeasure_apply, Set.inter_univ, hzero]; simp
    exact one_ne_zero (measure_univ.symm.trans huniv)

end MeanderUniqueness

end Papers.arxiv_2210_08543
