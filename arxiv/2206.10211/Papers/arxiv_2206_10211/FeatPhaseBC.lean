module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majed Haddad, Piotr Wiecek, Oussama
   Habachi, Samir M. Perlaza, Shahid M. Shah, "FEAT: Fair Coordinated Iterative Water-Filling
   Algorithm", arXiv:2206.10211 (v1), https://arxiv.org/abs/2206.10211. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10211.FeatPhaseA
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Phases B and C of the FEAT Algorithm

Formalization of Phase B (greedy best-carrier assignment and water-filling marginal acceptance
check) and Phase C (single-user water-filling throughput evaluation $Q(u)$ and proportional
fairness filtering) of Algorithm 1 (`FEAT`) from `arXiv:2206.10211v1`.

## Main declarations

- `Papers.«arxiv-2206.10211».bestCarrier`: deterministic choice of a carrier $k \in \mathrm{avail}$
  maximizing normalized gain $\rho_u^k$.
- `Papers.«arxiv-2206.10211».featPhaseB`: Phase B carrier assignment and user removal loop.
- `Papers.«arxiv-2206.10211».userWaterfillRate`: closed-form single-user water-filling throughput
  $Q(u)$ on a carrier subset $S$.
- `Papers.«arxiv-2206.10211».featPhaseC`: Phase C user sorting and proportional-fairness selection.
- `Papers.«arxiv-2206.10211».featPhaseB_disjoint`,
  `Papers.«arxiv-2206.10211».featPhaseB_active_and_mono`,
  `Papers.«arxiv-2206.10211».featPhaseB_inactive`,
  `Papers.«arxiv-2206.10211».featPhaseB_iter1_quality`,
  `Papers.«arxiv-2206.10211».featPhaseC_props`: structural invariants of Phases B and C.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2206.10211v1`):
- Algorithm 1 Phase B (`arxiv.tex:317–327`): `bestCarrier`, `featPhaseB`.
- Algorithm 1 Phase C (`arxiv.tex:328–337`): `userWaterfillRate`, `featPhaseC`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2206_10211

section PhaseB

variable {N K : ℕ}

private noncomputable def bestCarrierAux {K : ℕ} (f : Fin K → ℝ) : List (Fin K) → Option (Fin K)
  | [] => none
  | k :: ks => by
    classical
    exact match bestCarrierAux f ks with
    | none => some k
    | some best => if f best ≤ f k then some k else some best

private lemma bestCarrierAux_spec {K : ℕ} (f : Fin K → ℝ) :
    ∀ (ks : List (Fin K)),
      (ks ≠ [] → (bestCarrierAux f ks).isSome) ∧
      (∀ k, bestCarrierAux f ks = some k → k ∈ ks ∧ ∀ l ∈ ks, f l ≤ f k)
  | [] => ⟨fun h ↦ absurd rfl h, fun _ h ↦ by simp [bestCarrierAux] at h⟩
  | a :: as => by
    classical
    obtain ⟨ih_some, ih_spec⟩ := bestCarrierAux_spec f as
    refine ⟨?_, ?_⟩
    · intro _
      simp only [bestCarrierAux]
      cases hprev : bestCarrierAux f as with
      | none => rfl
      | some best =>
        dsimp only
        split_ifs <;> rfl
    · intro k hk
      simp only [bestCarrierAux] at hk
      cases hprev : bestCarrierAux f as with
      | none =>
        rw [hprev] at hk
        simp only [Option.some.injEq] at hk
        subst hk
        have has_nil : as = [] := by
          by_contra hne
          have hs := ih_some hne
          simp [hprev] at hs
        subst has_nil
        exact ⟨List.mem_cons_self .., fun l hl ↦ by rw [List.mem_singleton.mp hl]⟩
      | some best =>
        rw [hprev] at hk
        dsimp only at hk
        obtain ⟨hbest_mem, hbest_max⟩ := ih_spec best hprev
        split_ifs at hk with hle
        · simp only [Option.some.injEq] at hk
          subst hk
          refine ⟨List.mem_cons_self .., fun l hl ↦ ?_⟩
          rcases List.mem_cons.mp hl with rfl | hlas
          · exact le_rfl
          · exact (hbest_max l hlas).trans hle
        · simp only [Option.some.injEq] at hk
          subst hk
          refine ⟨List.mem_cons_of_mem a hbest_mem, fun l hl ↦ ?_⟩
          rcases List.mem_cons.mp hl with rfl | hlas
          · exact le_of_not_ge hle
          · exact hbest_max l hlas

/-- Deterministic choice of a carrier $k \in \mathrm{avail}$ maximizing $\rho_u^k$ over `avail`
(`Step B.1` of Algorithm 1). -/
noncomputable def bestCarrier (rho : Fin N → Fin K → ℝ) (avail : Finset (Fin K))
    (u : Fin N) (h : avail.Nonempty) : Fin K :=
  let ks := (List.finRange K).filter (fun k ↦ decide (k ∈ avail))
  match bestCarrierAux (rho u) ks with
  | some k => k
  | none => h.choose

lemma bestCarrier_mem (rho : Fin N → Fin K → ℝ) (avail : Finset (Fin K))
    (u : Fin N) (h : avail.Nonempty) :
    bestCarrier rho avail u h ∈ avail := by
  unfold bestCarrier
  dsimp only
  set ks := (List.finRange K).filter (fun k ↦ decide (k ∈ avail))
  have hks_ne : ks ≠ [] := by
    obtain ⟨k₀, hk₀⟩ := h
    intro hemp
    have hmem : k₀ ∈ ks := List.mem_filter.mpr ⟨List.mem_finRange k₀, decide_eq_true hk₀⟩
    rw [hemp] at hmem
    simp at hmem
  cases hres : bestCarrierAux (rho u) ks with
  | none =>
    have hs := (bestCarrierAux_spec (rho u) ks).1 hks_ne
    simp [hres] at hs
  | some k =>
    have hmem := ((bestCarrierAux_spec (rho u) ks).2 k hres).1
    exact of_decide_eq_true (List.mem_filter.mp hmem).2

/-- `bestCarrier` maximizes $\rho_u^k$ over all $l \in \mathrm{avail}$. -/
theorem bestCarrier_spec (rho : Fin N → Fin K → ℝ) (avail : Finset (Fin K))
    (u : Fin N) (h : avail.Nonempty) {l : Fin K} (hl : l ∈ avail) :
    rho u l ≤ rho u (bestCarrier rho avail u h) := by
  unfold bestCarrier
  dsimp only
  set ks := (List.finRange K).filter (fun k ↦ decide (k ∈ avail))
  have hks_ne : ks ≠ [] := by
    intro hemp
    have hmem : l ∈ ks := List.mem_filter.mpr ⟨List.mem_finRange l, decide_eq_true hl⟩
    rw [hemp] at hmem
    simp at hmem
  cases hres : bestCarrierAux (rho u) ks with
  | none =>
    have hs := (bestCarrierAux_spec (rho u) ks).1 hks_ne
    simp [hres] at hs
  | some k =>
    exact ((bestCarrierAux_spec (rho u) ks).2 k hres).2 l
      (List.mem_filter.mpr ⟨List.mem_finRange l, decide_eq_true hl⟩)

/-- Under positive gains, `bestCarrier (normGain g)` maximizes raw gain $g_u^k$ over
`avail`. -/
theorem bestCarrier_gain_spec [NeZero K] {g : Fin N → Fin K → ℝ} (hg : ∀ n k, 0 < g n k)
    (avail : Finset (Fin K)) (u : Fin N) (h : avail.Nonempty) {l : Fin K} (hl : l ∈ avail) :
    g u l ≤ g u (bestCarrier (normGain g) avail u h) := by
  have hrho := bestCarrier_spec (normGain g) avail u h hl
  rw [normGain_def, normGain_def] at hrho
  have hsup : 0 < Finset.univ.sup' Finset.univ_nonempty (g u) :=
    lt_of_lt_of_le (hg u l) (Finset.le_sup' (g u) (Finset.mem_univ l))
  exact (div_le_div_iff_of_pos_right hsup).mp hrho

/-- Phase B loop of Algorithm 1: processes users in `piStar` sequentially, assigning each user's
best remaining carrier when the water-filling marginal condition holds, or removing the user
from `pi0` otherwise. Returns `(avail', L', pi0', m0')`. -/
noncomputable def featPhaseB (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ) (sigmaSq : ℝ)
    (rho : Fin N → Fin K → ℝ) :
    List (Fin N) → Finset (Fin K) → (Fin N → Finset (Fin K)) → List (Fin N) → ℕ →
      Finset (Fin K) × (Fin N → Finset (Fin K)) × List (Fin N) × ℕ
  | [], avail, L, pi0, m0 => (avail, L, pi0, m0)
  | u :: us, avail, L, pi0, m0 => by
    classical
    exact if h : avail.Nonempty then
      let k := bestCarrier rho avail u h
      if ((L u).card : ℝ) / g u k - Pbar u / sigmaSq < ∑ l ∈ L u, 1 / g u l then
        featPhaseB g Pbar sigmaSq rho us
          (avail.erase k) (Function.update L u (insert k (L u))) pi0 (m0 + 1)
      else
        featPhaseB g Pbar sigmaSq rho us avail L (pi0.erase u) m0
    else
      featPhaseB g Pbar sigmaSq rho us avail L (pi0.erase u) m0

private lemma phaseB_step_disjoint_avail (avail : Finset (Fin K)) (L : Fin N → Finset (Fin K))
    (u : Fin N) (k : Fin K)
    (hdisj : ∀ n, Disjoint (L n) avail) :
    ∀ n, Disjoint (Function.update L u (insert k (L u)) n) (avail.erase k) := by
  intro n
  by_cases hnu : n = u
  · subst hnu
    rw [Function.update_self]
    exact Finset.disjoint_insert_left.mpr
      ⟨Finset.notMem_erase k avail, (hdisj n).mono_right (Finset.erase_subset k avail)⟩
  · rw [Function.update_of_ne hnu]
    exact (hdisj n).mono_right (Finset.erase_subset k avail)

private lemma phaseB_step_disjoint (avail : Finset (Fin K)) (L : Fin N → Finset (Fin K))
    (u : Fin N) {k : Fin K} (hk_avail : k ∈ avail)
    (hpw : (Set.univ : Set (Fin N)).PairwiseDisjoint L)
    (hdisj : ∀ n, Disjoint (L n) avail) :
    let L' := Function.update L u (insert k (L u))
    let avail' := avail.erase k
    (Set.univ : Set (Fin N)).PairwiseDisjoint L' ∧
      (∀ n, Disjoint (L' n) avail') ∧
      (⋃ n, (L' n : Set (Fin K))) ∪ (avail' : Set (Fin K)) =
        (⋃ n, (L n : Set (Fin K))) ∪ (avail : Set (Fin K)) := by
  dsimp only
  have hk_notL : ∀ n, k ∉ L n := fun n ↦ Finset.disjoint_right.mp (hdisj n) hk_avail
  refine ⟨?_, phaseB_step_disjoint_avail avail L u k hdisj, ?_⟩
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    by_cases hau : a = u
    · subst hau
      rw [Function.update_self, Function.update_of_ne hab.symm]
      exact Finset.disjoint_insert_left.mpr
        ⟨hk_notL b, hpw (Set.mem_univ a) (Set.mem_univ b) hab⟩
    · by_cases hbu : b = u
      · subst hbu
        rw [Function.update_self, Function.update_of_ne hau]
        exact Finset.disjoint_insert_right.mpr
          ⟨hk_notL a, hpw (Set.mem_univ a) (Set.mem_univ b) hab⟩
      · rw [Function.update_of_ne hau, Function.update_of_ne hbu]
        exact hpw (Set.mem_univ a) (Set.mem_univ b) hab
  · ext x
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_coe, Finset.mem_erase]
    constructor
    · rintro (⟨n, hxn⟩ | ⟨_, hxav⟩)
      · by_cases hnu : n = u
        · subst hnu
          rw [Function.update_self, Finset.mem_insert] at hxn
          rcases hxn with rfl | hxu
          · exact Or.inr hk_avail
          · exact Or.inl ⟨n, hxu⟩
        · rw [Function.update_of_ne hnu] at hxn
          exact Or.inl ⟨n, hxn⟩
      · exact Or.inr hxav
    · rintro (⟨n, hxn⟩ | hxav)
      · refine Or.inl ⟨n, ?_⟩
        by_cases hnu : n = u
        · subst hnu; rw [Function.update_self]; exact Finset.mem_insert_of_mem hxn
        · rw [Function.update_of_ne hnu]; exact hxn
      · by_cases hxk : x = k
        · subst hxk
          refine Or.inl ⟨u, ?_⟩
          rw [Function.update_self]
          exact Finset.mem_insert_self _ _
        · exact Or.inr ⟨hxk, hxav⟩

theorem featPhaseB_card (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ) (sigmaSq : ℝ)
    (rho : Fin N → Fin K → ℝ) :
    ∀ (us : List (Fin N)) (avail : Finset (Fin K)) (L : Fin N → Finset (Fin K))
      (pi0 : List (Fin N)) (m0 : ℕ),
      let res := featPhaseB g Pbar sigmaSq rho us avail L pi0 m0
      res.1.card + res.2.2.2 = avail.card + m0 ∧ m0 ≤ res.2.2.2
  | [], avail, L, pi0, m0 => by dsimp only [featPhaseB]; exact ⟨rfl, le_rfl⟩
  | u :: us, avail, L, pi0, m0 => by
    classical
    dsimp only
    simp only [featPhaseB]
    split_ifs with hne hcond
    · have ih := featPhaseB_card g Pbar sigmaSq rho us
        (avail.erase (bestCarrier rho avail u hne))
        (Function.update L u (insert (bestCarrier rho avail u hne) (L u))) pi0 (m0 + 1)
      have hcard := Finset.card_erase_of_mem (bestCarrier_mem rho avail u hne)
      have hpos : 1 ≤ avail.card := Finset.one_le_card.mpr hne
      omega
    · have ih := featPhaseB_card g Pbar sigmaSq rho us avail L (pi0.erase u) m0; omega
    · have ih := featPhaseB_card g Pbar sigmaSq rho us avail L (pi0.erase u) m0; omega

theorem featPhaseB_subset (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ) (sigmaSq : ℝ)
    (rho : Fin N → Fin K → ℝ) :
    ∀ (us : List (Fin N)) (avail : Finset (Fin K)) (L : Fin N → Finset (Fin K))
      (pi0 : List (Fin N)) (m0 : ℕ),
      let res := featPhaseB g Pbar sigmaSq rho us avail L pi0 m0
      res.1 ⊆ avail ∧ ∀ n, L n ⊆ res.2.1 n
  | [], avail, L, pi0, m0 => by
    dsimp only [featPhaseB]
    exact ⟨Finset.Subset.refl _, fun _ ↦ Finset.Subset.refl _⟩
  | u :: us, avail, L, pi0, m0 => by
    classical
    dsimp only
    simp only [featPhaseB]
    split_ifs with hne hcond
    · obtain ⟨ih1, ih2⟩ := featPhaseB_subset g Pbar sigmaSq rho us
        (avail.erase (bestCarrier rho avail u hne))
        (Function.update L u (insert (bestCarrier rho avail u hne) (L u))) pi0 (m0 + 1)
      refine ⟨ih1.trans (Finset.erase_subset _ _), fun n ↦ ?_⟩
      rcases eq_or_ne n u with rfl | hnu
      · exact (Finset.subset_insert _ _).trans (by simpa using ih2 n)
      · have h := ih2 n
        rwa [Function.update_of_ne hnu] at h
    · exact featPhaseB_subset g Pbar sigmaSq rho us avail L (pi0.erase u) m0
    · exact featPhaseB_subset g Pbar sigmaSq rho us avail L (pi0.erase u) m0

theorem featPhaseB_disjoint (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ) (sigmaSq : ℝ)
    (rho : Fin N → Fin K → ℝ) :
    ∀ (us : List (Fin N)) (avail : Finset (Fin K)) (L : Fin N → Finset (Fin K))
      (pi0 : List (Fin N)) (m0 : ℕ),
      (Set.univ : Set (Fin N)).PairwiseDisjoint L →
      (∀ n, Disjoint (L n) avail) →
      let res := featPhaseB g Pbar sigmaSq rho us avail L pi0 m0
      (Set.univ : Set (Fin N)).PairwiseDisjoint res.2.1 ∧
        (∀ n, Disjoint (res.2.1 n) res.1) ∧
        (⋃ n, (res.2.1 n : Set (Fin K))) ∪ (res.1 : Set (Fin K)) =
          (⋃ n, (L n : Set (Fin K))) ∪ (avail : Set (Fin K))
  | [], avail, L, pi0, m0, hpw, hdisj => by
    dsimp only [featPhaseB]
    exact ⟨hpw, hdisj, rfl⟩
  | u :: us, avail, L, pi0, m0, hpw, hdisj => by
    classical
    dsimp only
    simp only [featPhaseB]
    split_ifs with hne hcond
    · obtain ⟨hpw', hdisj', hunion'⟩ := phaseB_step_disjoint avail L u
        (bestCarrier_mem rho avail u hne) hpw hdisj
      obtain ⟨ih1, ih2, ih3⟩ := featPhaseB_disjoint g Pbar sigmaSq rho us _ _ pi0 (m0 + 1)
        hpw' hdisj'
      exact ⟨ih1, ih2, ih3.trans hunion'⟩
    · exact featPhaseB_disjoint g Pbar sigmaSq rho us avail L (pi0.erase u) m0 hpw hdisj
    · exact featPhaseB_disjoint g Pbar sigmaSq rho us avail L (pi0.erase u) m0 hpw hdisj

theorem featPhaseB_pi0_sublist (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ) (sigmaSq : ℝ)
    (rho : Fin N → Fin K → ℝ) :
    ∀ (us : List (Fin N)) (avail : Finset (Fin K)) (L : Fin N → Finset (Fin K))
      (pi0 : List (Fin N)) (m0 : ℕ),
      (featPhaseB g Pbar sigmaSq rho us avail L pi0 m0).2.2.1.Sublist pi0
  | [], avail, L, pi0, m0 => by simp [featPhaseB]
  | u :: us, avail, L, pi0, m0 => by
    classical
    simp only [featPhaseB]
    split_ifs with hne hcond
    · exact featPhaseB_pi0_sublist g Pbar sigmaSq rho us _ _ pi0 (m0 + 1)
    · exact (featPhaseB_pi0_sublist g Pbar sigmaSq rho us avail L (pi0.erase u) m0).trans
        List.erase_sublist
    · exact (featPhaseB_pi0_sublist g Pbar sigmaSq rho us avail L (pi0.erase u) m0).trans
        List.erase_sublist

theorem featPhaseB_progress (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ) (sigmaSq : ℝ)
    (rho : Fin N → Fin K → ℝ) (us : List (Fin N)) (avail : Finset (Fin K))
    (L : Fin N → Finset (Fin K)) (pi0 : List (Fin N)) (m0 : ℕ)
    (hne_us : us ≠ []) (hsub : ∀ u ∈ us, u ∈ pi0) :
    let res := featPhaseB g Pbar sigmaSq rho us avail L pi0 m0
    1 ≤ (res.2.2.2 - m0) + (pi0.length - res.2.2.1.length) := by
  cases us with
  | nil => exact absurd rfl hne_us
  | cons u us' =>
    classical
    dsimp only
    simp only [featPhaseB]
    have hu_mem : u ∈ pi0 := hsub u (List.mem_cons_self ..)
    split_ifs with havail hcond
    · have hcard := (featPhaseB_card g Pbar sigmaSq rho us'
        (avail.erase (bestCarrier rho avail u havail))
        (Function.update L u (insert (bestCarrier rho avail u havail) (L u))) pi0 (m0 + 1)).2
      omega
    · have hsubl := featPhaseB_pi0_sublist g Pbar sigmaSq rho us' avail L (pi0.erase u) m0
      have herase_len : (pi0.erase u).length + 1 = pi0.length := by
        rw [List.length_erase_of_mem hu_mem]
        have hpos : 1 ≤ pi0.length := List.length_pos_of_mem hu_mem
        omega
      have hlen_le := hsubl.length_le
      omega
    · have hsubl := featPhaseB_pi0_sublist g Pbar sigmaSq rho us' avail L (pi0.erase u) m0
      have herase_len : (pi0.erase u).length + 1 = pi0.length := by
        rw [List.length_erase_of_mem hu_mem]
        have hpos : 1 ≤ pi0.length := List.length_pos_of_mem hu_mem
        omega
      have hlen_le := hsubl.length_le
      omega

theorem featPhaseB_active_and_mono [NeZero K] {g : Fin N → Fin K → ℝ}
    (hg : ∀ n k, 0 < g n k) (Pbar : Fin N → ℝ) (sigmaSq : ℝ) :
    ∀ (us : List (Fin N)) (avail : Finset (Fin K)) (L : Fin N → Finset (Fin K))
      (pi0 : List (Fin N)) (m0 : ℕ),
      (∀ n, Disjoint (L n) avail) →
      (∀ n, ∀ c ∈ L n, ((L n).card : ℝ) / g n c - Pbar n / sigmaSq < ∑ l ∈ L n, 1 / g n l) →
      (∀ n, ∀ c ∈ L n, ∀ k ∈ avail, g n k ≤ g n c) →
      let res := featPhaseB g Pbar sigmaSq (normGain g) us avail L pi0 m0
      (∀ n, ∀ c ∈ res.2.1 n,
        ((res.2.1 n).card : ℝ) / g n c - Pbar n / sigmaSq < ∑ l ∈ res.2.1 n, 1 / g n l) ∧
      (∀ n, ∀ c ∈ res.2.1 n, ∀ k ∈ res.1, g n k ≤ g n c)
  | [], avail, L, pi0, m0, _, hact, hmono => by
    dsimp only [featPhaseB]
    exact ⟨hact, hmono⟩
  | u :: us, avail, L, pi0, m0, hdisj, hact, hmono => by
    classical
    dsimp only
    simp only [featPhaseB]
    split_ifs with hne hcond
    · set k := bestCarrier (normGain g) avail u hne
      have hk_avail : k ∈ avail := bestCarrier_mem (normGain g) avail u hne
      have hk_notL : k ∉ L u := Finset.disjoint_right.mp (hdisj u) hk_avail
      have hdisj' := phaseB_step_disjoint_avail avail L u k hdisj
      have hact' : ∀ n, ∀ c ∈ Function.update L u (insert k (L u)) n,
          ((Function.update L u (insert k (L u)) n).card : ℝ) / g n c - Pbar n / sigmaSq <
            ∑ l ∈ Function.update L u (insert k (L u)) n, 1 / g n l := by
        intro n c hc
        rcases eq_or_ne n u with rfl | hnu
        · simp only [Function.update_self] at hc ⊢
          rw [Finset.card_insert_of_notMem hk_notL, Finset.sum_insert hk_notL, Nat.cast_add,
            Nat.cast_one, add_div]
          rcases Finset.mem_insert.mp hc with rfl | hcL
          · linarith
          · have hinv_le : 1 / g n c ≤ 1 / g n k :=
              one_div_le_one_div_of_le (hg n k) (hmono n c hcL k hk_avail)
            linarith [hact n c hcL]
        · simp only [Function.update_of_ne hnu] at hc ⊢
          exact hact n c hc
      have hmono' : ∀ n, ∀ c ∈ Function.update L u (insert k (L u)) n,
          ∀ l ∈ avail.erase k, g n l ≤ g n c := by
        intro n c hc l hl
        have hl_avail : l ∈ avail := Finset.mem_of_mem_erase hl
        rcases eq_or_ne n u with rfl | hnu
        · simp only [Function.update_self] at hc
          rcases Finset.mem_insert.mp hc with rfl | hcL
          · exact bestCarrier_gain_spec hg avail n hne hl_avail
          · exact hmono n c hcL l hl_avail
        · simp only [Function.update_of_ne hnu] at hc
          exact hmono n c hc l hl_avail
      exact featPhaseB_active_and_mono hg Pbar sigmaSq us _ _ pi0 (m0 + 1) hdisj' hact' hmono'
    · exact featPhaseB_active_and_mono hg Pbar sigmaSq us avail L (pi0.erase u) m0
        hdisj hact hmono
    · exact featPhaseB_active_and_mono hg Pbar sigmaSq us avail L (pi0.erase u) m0
        hdisj hact hmono

theorem featPhaseB_mem_pi0_of_notMem_us (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq : ℝ) (rho : Fin N → Fin K → ℝ) (us : List (Fin N)) (avail : Finset (Fin K))
    (L : Fin N → Finset (Fin K)) (pi0 : List (Fin N)) (m0 : ℕ) {n : Fin N}
    (hmem : n ∈ pi0) (hnot : n ∉ us) :
    n ∈ (featPhaseB g Pbar sigmaSq rho us avail L pi0 m0).2.2.1 := by
  induction us generalizing avail L pi0 m0 with
  | nil => simpa [featPhaseB] using hmem
  | cons u us' ih =>
    classical
    simp only [featPhaseB]
    have hnu : n ≠ u := fun h ↦ hnot (h ▸ List.mem_cons_self ..)
    have hnot' : n ∉ us' := fun h ↦ hnot (List.mem_cons_of_mem u h)
    split_ifs with hne hcond
    · exact ih _ _ _ _ hmem hnot'
    · exact ih _ _ _ _ ((List.mem_erase_of_ne hnu).mpr hmem) hnot'
    · exact ih _ _ _ _ ((List.mem_erase_of_ne hnu).mpr hmem) hnot'

private lemma notMem_erase_of_nodup {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → ∀ (a : α), a ∉ l.erase a
  | [], _, _ => by simp
  | x :: xs, hnd, a => by
    rw [List.nodup_cons] at hnd
    simp only [List.erase_cons, beq_iff_eq]
    split_ifs with hxa
    · subst hxa
      exact hnd.1
    · rw [List.mem_cons]
      rintro (rfl | hmem)
      · exact hxa rfl
      · exact notMem_erase_of_nodup hnd.2 a hmem

theorem featPhaseB_not_mem_pi0_stable (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq : ℝ) (rho : Fin N → Fin K → ℝ) (us : List (Fin N)) (avail : Finset (Fin K))
    (L : Fin N → Finset (Fin K)) (pi0 : List (Fin N)) (m0 : ℕ) {n : Fin N}
    (hnot : n ∉ pi0) (hnodup_us : us.Nodup) (hsub : ∀ u ∈ us, u ∈ pi0) :
    (featPhaseB g Pbar sigmaSq rho us avail L pi0 m0).2.1 n = L n := by
  induction us generalizing avail L pi0 m0 with
  | nil => simp [featPhaseB]
  | cons u us' ih =>
    classical
    simp only [featPhaseB]
    rw [List.nodup_cons] at hnodup_us
    have hnu : n ≠ u := fun h ↦ hnot (h ▸ hsub u (List.mem_cons_self ..))
    have hsub' : ∀ v ∈ us', v ∈ pi0.erase u := fun v hv ↦
      (List.mem_erase_of_ne fun h : v = u ↦ hnodup_us.1 (h ▸ hv)).mpr
        (hsub v (List.mem_cons_of_mem u hv))
    split_ifs with hne hcond
    · rw [ih _ _ _ _ hnot hnodup_us.2 (fun v hv ↦ hsub v (List.mem_cons_of_mem u hv))]
      exact Function.update_of_ne hnu _ _
    · exact ih _ _ _ _ (fun hmem ↦ hnot (List.mem_of_mem_erase hmem)) hnodup_us.2 hsub'
    · exact ih _ _ _ _ (fun hmem ↦ hnot (List.mem_of_mem_erase hmem)) hnodup_us.2 hsub'

theorem featPhaseB_inactive [NeZero K] {g : Fin N → Fin K → ℝ}
    (hg : ∀ n k, 0 < g n k) (Pbar : Fin N → ℝ) (sigmaSq : ℝ) :
    ∀ (us : List (Fin N)) (avail : Finset (Fin K)) (L : Fin N → Finset (Fin K))
      (pi0 : List (Fin N)) (m0 : ℕ),
      us.Nodup → pi0.Nodup → (∀ u ∈ us, u ∈ pi0) →
      ∀ {n : Fin N}, n ∈ pi0 →
      n ∉ (featPhaseB g Pbar sigmaSq (normGain g) us avail L pi0 m0).2.2.1 →
      ∀ k₀ ∈ (featPhaseB g Pbar sigmaSq (normGain g) us avail L pi0 m0).1,
        ∑ l ∈ (featPhaseB g Pbar sigmaSq (normGain g) us avail L pi0 m0).2.1 n, 1 / g n l ≤
          (((featPhaseB g Pbar sigmaSq (normGain g) us avail L pi0 m0).2.1 n).card : ℝ) /
            g n k₀ - Pbar n / sigmaSq
  | [], avail, L, pi0, m0, _, _, _, _, hmem, hnot, _, _ => by
    simp only [featPhaseB] at hnot
    exact absurd hmem hnot
  | u :: us', avail, L, pi0, m0, hnodup_us, hnodup_pi0, hsub, n, hmem, hnot, k₀, hk₀ => by
    classical
    simp only [featPhaseB] at hnot hk₀ ⊢
    rw [List.nodup_cons] at hnodup_us
    have hsub' : ∀ v ∈ us', v ∈ pi0.erase u := fun v hv ↦
      (List.mem_erase_of_ne fun h : v = u ↦ hnodup_us.1 (h ▸ hv)).mpr
        (hsub v (List.mem_cons_of_mem u hv))
    rcases eq_or_ne n u with rfl | hnu
    · split_ifs at hnot hk₀ ⊢ with hne hcond
      · exact absurd (featPhaseB_mem_pi0_of_notMem_us g Pbar sigmaSq (normGain g) us'
          _ _ pi0 (m0 + 1) hmem hnodup_us.1) hnot
      · have hnot_erase : n ∉ pi0.erase n := notMem_erase_of_nodup hnodup_pi0 n
        rw [featPhaseB_not_mem_pi0_stable g Pbar sigmaSq (normGain g) us'
          avail L (pi0.erase n) m0 hnot_erase hnodup_us.2 hsub']
        have hk₀_avail : k₀ ∈ avail :=
          (featPhaseB_subset g Pbar sigmaSq (normGain g) us' avail L (pi0.erase n) m0).1 hk₀
        have hdiv_le : ((L n).card : ℝ) / g n (bestCarrier (normGain g) avail n hne) ≤
            ((L n).card : ℝ) / g n k₀ :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (hg n k₀)
            (bestCarrier_gain_spec hg avail n hne hk₀_avail)
        linarith
      · have hk₀_avail : k₀ ∈ avail :=
          (featPhaseB_subset g Pbar sigmaSq (normGain g) us' avail L (pi0.erase n) m0).1 hk₀
        exact absurd ⟨k₀, hk₀_avail⟩ hne
    · have hmem_erase : n ∈ pi0.erase u := (List.mem_erase_of_ne hnu).mpr hmem
      split_ifs at hnot hk₀ ⊢ with hne hcond
      · exact featPhaseB_inactive hg Pbar sigmaSq us' _ _ pi0 (m0 + 1)
          hnodup_us.2 hnodup_pi0 (fun v hv ↦ hsub v (List.mem_cons_of_mem u hv)) hmem hnot k₀ hk₀
      · exact featPhaseB_inactive hg Pbar sigmaSq us' avail L (pi0.erase u) m0
          hnodup_us.2 (hnodup_pi0.erase u) hsub' hmem_erase hnot k₀ hk₀
      · exact featPhaseB_inactive hg Pbar sigmaSq us' avail L (pi0.erase u) m0
          hnodup_us.2 (hnodup_pi0.erase u) hsub' hmem_erase hnot k₀ hk₀

theorem featPhaseB_iter1_quality (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq : ℝ) (rho : Fin N → Fin K → ℝ) (alpha : ℝ)
    (hP : ∀ n, 0 < Pbar n) (hsigma : 0 < sigmaSq) :
    ∀ (us : List (Fin N)) (d : ℕ) (avail avail₀ : Finset (Fin K))
      (L : Fin N → Finset (Fin K)) (pi0 : List (Fin N)) (m0 : ℕ),
      us.Nodup →
      avail ⊆ avail₀ →
      (avail₀ \ avail).card ≤ d →
      d + us.length ≤ avail₀.card →
      (∀ i (hi : i < us.length), d + i + 1 ≤ goodCarrierCount rho avail₀ alpha us[i]) →
      (∀ u ∈ us, L u = ∅) →
      let res := featPhaseB g Pbar sigmaSq rho us avail L pi0 m0
      res.2.2.1 = pi0 ∧
        res.2.2.2 = m0 + us.length ∧
        ∀ u ∈ us, ∃ k ∈ res.2.1 u, alpha ≤ rho u k
  | [], _, avail, _, L, pi0, m0, _, _, _, _, _, _ => by
    dsimp only [featPhaseB]
    exact ⟨rfl, rfl, fun _ h ↦ by simp at h⟩
  | u :: us', d, avail, avail₀, L, pi0, m0, hnodup, hsub_av, hdiff_card, hlen_av, hrank,
      hL_empty => by
    classical
    dsimp only
    simp only [List.length_cons] at hlen_av
    rw [List.nodup_cons] at hnodup
    have havail_card : (avail₀ \ avail).card + avail.card = avail₀.card :=
      Finset.card_sdiff_add_card_eq_card hsub_av
    have hne : avail.Nonempty := by
      rw [← Finset.card_pos]
      omega
    set k := bestCarrier rho avail u hne
    have hLu : L u = ∅ := hL_empty u (List.mem_cons_self ..)
    have hcond : ((L u).card : ℝ) / g u k - Pbar u / sigmaSq < ∑ l ∈ L u, 1 / g u l := by
      rw [hLu]
      simp only [Finset.card_empty, Nat.cast_zero, zero_div, Finset.sum_empty, zero_sub]
      exact neg_lt_zero.mpr (div_pos (hP u) hsigma)
    simp only [featPhaseB]
    rw [dite_eq_left hne, ite_eq_left hcond]
    have hk_qual : alpha ≤ rho u k := by
      have hr0 : d + 1 ≤ goodCarrierCount rho avail₀ alpha u := hrank 0 (Nat.zero_lt_succ _)
      have hex_l : ∃ l ∈ avail, alpha ≤ rho u l := by
        by_contra hno
        push Not at hno
        have hle_diff : goodCarrierCount rho avail₀ alpha u ≤ (avail₀ \ avail).card :=
          goodCarrierCount_le_card_of_subset rho fun l _ hle hl_av ↦
            not_le.mpr (hno l hl_av) hle
        omega
      obtain ⟨l, hl_av, hl_le⟩ := hex_l
      exact hl_le.trans (bestCarrier_spec rho avail u hne hl_av)
    have hdiff_card' : (avail₀ \ avail.erase k).card ≤ d + 1 := by
      have hsub_ins : avail₀ \ avail.erase k ⊆ insert k (avail₀ \ avail) := by
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert] at hx ⊢
        rcases eq_or_ne x k with rfl | hxk
        · exact Or.inl rfl
        · exact Or.inr ⟨hx.1, fun hx_av ↦ hx.2 ⟨hxk, hx_av⟩⟩
      calc (avail₀ \ avail.erase k).card ≤ (insert k (avail₀ \ avail)).card :=
            Finset.card_le_card hsub_ins
        _ ≤ (avail₀ \ avail).card + 1 := Finset.card_insert_le _ _
        _ ≤ d + 1 := by omega
    have hrank' : ∀ j (hj : j < us'.length),
        (d + 1) + j + 1 ≤ goodCarrierCount rho avail₀ alpha us'[j] := fun j hj ↦ by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        hrank (j + 1) (Nat.succ_lt_succ hj)
    have hL_empty' : ∀ v ∈ us', Function.update L u (insert k (L u)) v = ∅ := fun v hv ↦ by
      rw [Function.update_of_ne fun h : v = u ↦ hnodup.1 (h ▸ hv)]
      exact hL_empty v (List.mem_cons_of_mem u hv)
    obtain ⟨ih_pi0, ih_m0, ih_qual⟩ := featPhaseB_iter1_quality g Pbar sigmaSq rho alpha hP hsigma
      us' (d + 1) (avail.erase k) avail₀ (Function.update L u (insert k (L u))) pi0 (m0 + 1)
      hnodup.2 ((Finset.erase_subset _ _).trans hsub_av) hdiff_card' (by omega) hrank' hL_empty'
    refine ⟨ih_pi0, ?_, fun v hv ↦ ?_⟩
    · rw [ih_m0, List.length_cons]
      omega
    · rcases List.mem_cons.mp hv with hvu | hv'
      · subst hvu
        refine ⟨k, ?_, hk_qual⟩
        have hk_in : k ∈ Function.update L v (insert k (L v)) v := by
          rw [Function.update_self]; exact Finset.mem_insert_self _ _
        exact (featPhaseB_subset g Pbar sigmaSq rho us' (avail.erase k)
          (Function.update L v (insert k (L v))) pi0 (m0 + 1)).2 v hk_in
      · exact ih_qual v hv'

private def bestCarrierAuxOps {K : ℕ} : List (Fin K) → ℕ
  | [] => 0
  | _ :: ks => 1 + bestCarrierAuxOps ks

private lemma bestCarrierAuxOps_eq_length {K : ℕ} :
    ∀ ks : List (Fin K), bestCarrierAuxOps ks = ks.length
  | [] => rfl
  | _ :: ks => by simp [bestCarrierAuxOps, bestCarrierAuxOps_eq_length ks, Nat.add_comm]

private def bestCarrierOps (K : ℕ) (avail : Finset (Fin K)) : ℕ :=
  K + bestCarrierAuxOps ((List.finRange K).filter (fun k ↦ decide (k ∈ avail)))

private lemma bestCarrierOps_le (K : ℕ) (avail : Finset (Fin K)) :
    bestCarrierOps K avail ≤ 2 * K := by
  unfold bestCarrierOps
  rw [bestCarrierAuxOps_eq_length]
  have hlen : ((List.finRange K).filter (fun k ↦ decide (k ∈ avail))).length ≤
      (List.finRange K).length := List.length_filter_le _ _
  rw [List.length_finRange] at hlen
  omega

/-- Executed operation count of Phase B of `FEAT` (`Algorithm 1` Phase B), tracking `bestCarrier`
scans, marginal water-filling sums over $\mathcal{L}_u$, and carrier-gain table updates. -/
noncomputable def featPhaseBExecOps (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq : ℝ) (rho : Fin N → Fin K → ℝ) :
    List (Fin N) → Finset (Fin K) → (Fin N → Finset (Fin K)) → List (Fin N) → ℕ → ℕ
  | [], _, _, _, _ => 0
  | u :: us, avail, L, pi0, m0 => by
    classical
    exact if h : avail.Nonempty then
      let k := bestCarrier rho avail u h
      let stepOps := bestCarrierOps K avail + (L u).card + N + 1
      if ((L u).card : ℝ) / g u k - Pbar u / sigmaSq < ∑ l ∈ L u, 1 / g u l then
        stepOps + featPhaseBExecOps g Pbar sigmaSq rho us
          (avail.erase k) (Function.update L u (insert k (L u))) pi0 (m0 + 1)
      else
        stepOps + featPhaseBExecOps g Pbar sigmaSq rho us avail L (pi0.erase u) m0
    else
      1 + featPhaseBExecOps g Pbar sigmaSq rho us avail L (pi0.erase u) m0

/-- Upper bound on the executed operation count of Phase B. -/
theorem featPhaseBExecOps_le (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq : ℝ) (rho : Fin N → Fin K → ℝ) :
    ∀ (us : List (Fin N)) (avail : Finset (Fin K)) (L : Fin N → Finset (Fin K))
      (pi0 : List (Fin N)) (m0 : ℕ),
      featPhaseBExecOps g Pbar sigmaSq rho us avail L pi0 m0 ≤
        us.length * (3 * K + N + 1)
  | [], _, _, _, _ => by simp [featPhaseBExecOps]
  | u :: us, avail, L, pi0, m0 => by
    classical
    dsimp only [featPhaseBExecOps]
    split_ifs with h1 h2
    · have hbc := bestCarrierOps_le K avail
      have hL : (L u).card ≤ K := by simpa [Fintype.card_fin] using Finset.card_le_univ (L u)
      have hrec := featPhaseBExecOps_le g Pbar sigmaSq rho us
        (avail.erase (bestCarrier rho avail u h1))
        (Function.update L u (insert (bestCarrier rho avail u h1) (L u))) pi0 (m0 + 1)
      simp only [List.length_cons, Nat.add_mul, one_mul]
      omega
    · have hbc := bestCarrierOps_le K avail
      have hL : (L u).card ≤ K := by simpa [Fintype.card_fin] using Finset.card_le_univ (L u)
      have hrec := featPhaseBExecOps_le g Pbar sigmaSq rho us avail L (pi0.erase u) m0
      simp only [List.length_cons, Nat.add_mul, one_mul]
      omega
    · have hrec := featPhaseBExecOps_le g Pbar sigmaSq rho us avail L (pi0.erase u) m0
      simp only [List.length_cons, Nat.add_mul, one_mul]
      omega

end PhaseB

section PhaseC

variable {N K : ℕ}

/-- Single-user water-filling throughput $Q(u)$ evaluated on carrier subset $S$ (`Step C.1` of
Algorithm 1):
$$Q(u) = \sum_{k \in S} \log_2\left[\frac{g_u^k}{|S|}\left(\frac{\overline{P}_u}{\sigma^2} +
\sum_{l \in S} \frac{1}{g_u^l}\right)\right].$$ -/
noncomputable def userWaterfillRate (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq : ℝ) (S : Finset (Fin K)) (u : Fin N) : ℝ :=
  ∑ k ∈ S, Real.logb 2
    ((g u k / (S.card : ℝ)) * (Pbar u / sigmaSq + ∑ l ∈ S, 1 / g u l))

lemma userWaterfillRate_def (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq : ℝ) (S : Finset (Fin K)) (u : Fin N) :
    userWaterfillRate g Pbar sigmaSq S u =
      ∑ k ∈ S, Real.logb 2
        ((g u k / (S.card : ℝ)) * (Pbar u / sigmaSq + ∑ l ∈ S, 1 / g u l)) := by
  unfold userWaterfillRate; rfl

private def listMax {α : Type*} (f : α → ℝ) : (xs : List α) → xs ≠ [] → ℝ
  | [x], _ => f x
  | x :: y :: ys, _ => max (f x) (listMax f (y :: ys) (List.cons_ne_nil y ys))

/-- Phase C proportional-fairness filtering (`Steps C.1–C.2` of Algorithm 1): sorts remaining users
`pi0` in ascending order of `userWaterfillRate` $Q(u)$, and returns the candidate user ordering
`piStar` for the next outer round (or `[]` when `pi0 = []` or `avail.card = 0`). -/
noncomputable def featPhaseC (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq beta : ℝ) (avail : Finset (Fin K)) (L : Fin N → Finset (Fin K))
    (pi0 : List (Fin N)) (m0 : ℕ) : List (Fin N) := by
  classical
  exact if h : pi0 ≠ [] ∧ 0 < avail.card then
    let Q := fun u ↦ userWaterfillRate g Pbar sigmaSq (L u) u
    let Qmax := listMax Q pi0 h.1
    let sorted := pi0.mergeSort (fun u v ↦ decide (Q u ≤ Q v))
    let cap := min avail.card pi0.length
    let cand := sorted.take cap
    have hsorted_ne : sorted ≠ [] := by
      intro hemp
      have hlen : sorted.length = pi0.length := (List.mergeSort_perm pi0 _).length_eq
      rw [hemp, List.length_nil] at hlen
      exact h.1 (List.eq_nil_of_length_eq_zero hlen.symm)
    if Q (sorted.head hsorted_ne) ≤ beta * Qmax ∧ 0 < m0 then
      cand.takeWhile (fun u ↦ decide (Q u ≤ beta * Qmax))
    else
      cand
  else
    []

theorem featPhaseC_nil_of_empty (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq beta : ℝ) (avail : Finset (Fin K)) (L : Fin N → Finset (Fin K))
    (pi0 : List (Fin N)) (m0 : ℕ) (hempty : pi0 = [] ∨ avail.card = 0) :
    featPhaseC g Pbar sigmaSq beta avail L pi0 m0 = [] := by
  classical
  have hnot : ¬(pi0 ≠ [] ∧ 0 < avail.card) := by
    rintro ⟨h1, h2⟩
    rcases hempty with rfl | h0
    · exact h1 rfl
    · omega
  unfold featPhaseC
  exact dite_eq_right hnot

theorem featPhaseC_props (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq beta : ℝ) (avail : Finset (Fin K)) (L : Fin N → Finset (Fin K))
    (pi0 : List (Fin N)) (m0 : ℕ) (hne : pi0 ≠ []) (hav : 0 < avail.card)
    (hnodup : pi0.Nodup) :
    let piNext := featPhaseC g Pbar sigmaSq beta avail L pi0 m0
    piNext ≠ [] ∧ piNext.length ≤ avail.card ∧ piNext.Nodup ∧ ∀ u ∈ piNext, u ∈ pi0 := by
  classical
  dsimp only
  unfold featPhaseC
  rw [dite_eq_left ⟨hne, hav⟩]
  dsimp only
  set Q := fun u ↦ userWaterfillRate g Pbar sigmaSq (L u) u
  set sorted := pi0.mergeSort (fun u v ↦ decide (Q u ≤ Q v))
  have hperm : sorted.Perm pi0 := List.mergeSort_perm pi0 _
  have hsorted_len : sorted.length = pi0.length := hperm.length_eq
  have hsorted_nodup : sorted.Nodup := hperm.nodup_iff.mpr hnodup
  have hsorted_ne : sorted ≠ [] := by
    intro hemp
    rw [hemp, List.length_nil] at hsorted_len
    exact hne (List.eq_nil_of_length_eq_zero hsorted_len.symm)
  set cap := min avail.card pi0.length
  set cand := sorted.take cap
  have hpi0_pos : 0 < pi0.length := List.length_pos_iff.mpr hne
  have hcap_pos : 1 ≤ cap := by omega
  have hcand_len : cand.length = cap := by
    simp [cand, List.length_take, hsorted_len, cap]
  have hcand_sub : cand.Sublist sorted := List.take_sublist cap sorted
  have hcand_nodup : cand.Nodup := hsorted_nodup.sublist hcand_sub
  have hcand_mem : ∀ u ∈ cand, u ∈ pi0 := fun u hu ↦ hperm.mem_iff.mp (hcand_sub.mem hu)
  split_ifs with hcond
  · set res := cand.takeWhile (fun u ↦ decide (Q u ≤ beta * listMax Q pi0 hne))
    have hres_sub : res.Sublist cand := List.takeWhile_sublist _
    have hres_ne : res ≠ [] := by
      cases hsorted_eq : sorted with
      | nil => exact absurd hsorted_eq hsorted_ne
      | cons s₀ ss =>
        have hcap_eq : cap = (cap - 1) + 1 := by omega
        have hcand_eq : cand = s₀ :: ss.take (cap - 1) := by
          dsimp only [cand]
          rw [hsorted_eq, hcap_eq, List.take_succ_cons]
          simp
        have hhead : sorted.head hsorted_ne = s₀ := by simp [hsorted_eq]
        have hpred : decide (Q s₀ ≤ beta * listMax Q pi0 hne) = true :=
          decide_eq_true (hhead ▸ hcond.1)
        simp [res, hcand_eq, hpred]
    refine ⟨hres_ne, ?_, hcand_nodup.sublist hres_sub, fun u hu ↦ hcand_mem u (hres_sub.mem hu)⟩
    calc res.length ≤ cand.length := hres_sub.length_le
      _ = cap := hcand_len
      _ ≤ avail.card := Nat.min_le_left _ _
  · have hcand_ne : cand ≠ [] := by
      intro hemp
      rw [hemp, List.length_nil] at hcand_len
      omega
    refine ⟨hcand_ne, ?_, hcand_nodup, hcand_mem⟩
    omega

/-- Executed operation count of Phase C of `FEAT` (`Algorithm 1` Phase C): evaluates
`userWaterfillRate` over $\mathcal{L}_u$ for each $u \in \pi_0$, computes $Q_{\max}$, sorts
$\pi_0$, and selects the prefix for the next outer iteration. -/
def featPhaseCExecOps (avail : Finset (Fin K)) (L : Fin N → Finset (Fin K))
    (pi0 : List (Fin N)) : ℕ :=
  if pi0 ≠ [] ∧ 0 < avail.card then
    (pi0.map (fun u ↦ (L u).card + 1)).sum + pi0.length +
      pi0.length * Nat.clog 2 (pi0.length + 2) + 2 * pi0.length
  else
    1

/-- Upper bound on the executed operation count of Phase C. -/
theorem featPhaseCExecOps_le (avail : Finset (Fin K)) (L : Fin N → Finset (Fin K))
    (pi0 : List (Fin N)) :
    featPhaseCExecOps avail L pi0 ≤
      pi0.length * (K + 4 + Nat.clog 2 (pi0.length + 2)) + 1 := by
  unfold featPhaseCExecOps
  split_ifs with h
  · have hsum : (pi0.map (fun u ↦ (L u).card + 1)).sum ≤ pi0.length * (K + 1) := by
      clear h
      induction pi0 with
      | nil => simp
      | cons u us ih =>
        have hL : (L u).card ≤ K := by simpa [Fintype.card_fin] using Finset.card_le_univ (L u)
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
        omega
    have : pi0.length * (K + 1) + pi0.length + pi0.length * Nat.clog 2 (pi0.length + 2) +
        2 * pi0.length = pi0.length * (K + 4 + Nat.clog 2 (pi0.length + 2)) := by ring
    omega
  · omega

end PhaseC

end Papers.arxiv_2206_10211
