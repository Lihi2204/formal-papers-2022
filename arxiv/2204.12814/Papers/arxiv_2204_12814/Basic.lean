module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Doyen, Marie van den Bogaard,
   "Bounds for Synchronizing Markov Decision Processes", arXiv:2204.12814,
   https://arxiv.org/abs/2204.12814. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12814.Defs
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Basic Properties of Synchronizing Markov Decision Processes

Abstraction-preserving API for `MDP`: predecessor periodicity (`Pre^k(T) = Pre^{k+r}(T)`),
finite-horizon distributions `historyDist`/`dist`, marginal-preserving Markovianization, suffix
shifts, convex combinations of strategies, support invariance of all winning regions (Section 2 of
`arXiv:2204.12814`), Table 1 (`tab:def-modes`) `inf`/`liminf`/`limsup`/`sup` characterizations,
counter-tracking products `M × [r]`, and maximal end-components.
-/

public section

namespace Papers.arxiv_2204_12814

open scoped ENNReal BigOperators

/-! ### Private `PMF` Congruence Helpers -/

private theorem pmf_bind_congr_support {α β : Type*} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

private theorem pmf_map_congr_support {α β : Type*} (p : PMF α) {f g : α → β}
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  ext b
  simp only [PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

private theorem pmf_map_pure {α β : Type*} (a : α) (f : α → β) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  ext b
  simp only [PMF.map_apply, PMF.pure_apply]
  rw [tsum_eq_single a]
  · simp
  · intro x hx; simp [hx]

private theorem pmf_map_eq_bind_pure {α β : Type*} (p : PMF α) (f : α → β) :
    p.map f = p.bind fun a => PMF.pure (f a) := by
  ext b
  simp only [PMF.map_apply, PMF.bind_apply, PMF.pure_apply]
  refine tsum_congr fun a => ?_
  by_cases h : b = f a <;> simp [h]

private theorem pmf_map_id_fun {α : Type*} (p : PMF α) : p.map (fun x => x) = p :=
  PMF.map_id p

/-! ### `apre` and `pre` API -/

section Pre

variable {Q A : Type*}

/-- `M.apre` is monotone in both arguments. -/
theorem MDP.apre_mono (M : MDP Q A) {Y₁ Y₂ X₁ X₂ : Set Q} (hY : Y₁ ⊆ Y₂) (hX : X₁ ⊆ X₂) :
    M.apre Y₁ X₁ ⊆ M.apre Y₂ X₂ := by
  intro q hq
  rw [MDP.mem_apre_iff] at hq ⊢
  rcases hq with ⟨a, haY, ⟨q', hq's, hq'X⟩⟩
  exact ⟨a, haY.trans hY, ⟨q', hq's, hX hq'X⟩⟩

/-- `M.pre` is monotone. -/
theorem MDP.pre_mono (M : MDP Q A) {Y₁ Y₂ : Set Q} (hY : Y₁ ⊆ Y₂) :
    M.pre Y₁ ⊆ M.pre Y₂ := by
  intro q hq
  rw [MDP.mem_pre_iff] at hq ⊢
  rcases hq with ⟨a, ha⟩
  exact ⟨a, ha.trans hY⟩

/-- Iterated `M.pre^[k]` is monotone. -/
theorem MDP.pre_iterate_mono (M : MDP Q A) (k : ℕ) {Y₁ Y₂ : Set Q} (hY : Y₁ ⊆ Y₂) :
    M.pre^[k] Y₁ ⊆ M.pre^[k] Y₂ := by
  induction k with
  | zero => exact hY
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact M.pre_mono ih

/-- `M.pre ∅ = ∅` since every transition distribution has nonempty support. -/
@[simp] theorem MDP.pre_empty (M : MDP Q A) : M.pre ∅ = ∅ := by
  ext q
  simp only [MDP.mem_pre_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro a hsub
  obtain ⟨q', hq'⟩ := (M.delta q a).support_nonempty
  exact hsub hq'

/-- `M.pre Set.univ = Set.univ` when `A` is nonempty. -/
@[simp] theorem MDP.pre_univ [Nonempty A] (M : MDP Q A) : M.pre Set.univ = Set.univ := by
  ext q
  simp only [MDP.mem_pre_iff, Set.subset_univ, exists_const, Set.mem_univ]

/-- The sequence `Pre^i(T)` is ultimately periodic with `0 ≤ k < 2^n` and `1 ≤ r < 2^n`
(`arXiv:2204.12814`, L535–536 & L1167–1169). -/
theorem MDP.pre_eventually_periodic [Fintype Q] [Nonempty Q] [Nonempty A]
    (M : MDP Q A) (T : Set Q) :
    ∃ k r : ℕ, k < 2 ^ Fintype.card Q ∧ 1 ≤ r ∧ r < 2 ^ Fintype.card Q ∧
      M.pre^[k] T = M.pre^[k + r] T := by
  classical
  set n := Fintype.card Q
  have hn1 : 1 ≤ n := Fintype.card_pos
  by_cases hn2 : n = 1
  · have hsub : T = ∅ ∨ T = Set.univ := by
      by_cases hne : T.Nonempty
      · right
        ext q
        simp only [Set.mem_univ, iff_true]
        obtain ⟨q₀, hq₀⟩ := hne
        have hss : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        rwa [Subsingleton.elim q q₀]
      · left; exact Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨0, 1, by rw [hn2]; norm_num, le_rfl, by rw [hn2]; norm_num, ?_⟩
    rcases hsub with rfl | rfl <;> simp
  · have hn_ge : 2 ≤ n := by omega
    have hpow : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn_ge
    by_cases hhit : ∃ k ≤ 2 ^ n - 2, M.pre^[k] T = ∅ ∨ M.pre^[k] T = Set.univ
    · obtain ⟨k, hk, hEq⟩ := hhit
      refine ⟨k, 1, by omega, le_rfl, by omega, ?_⟩
      rw [Function.iterate_succ_apply']
      rcases hEq with h0 | hu
      · rw [h0, M.pre_empty]
      · rw [hu, M.pre_univ]
    · push Not at hhit
      let Proper : Finset (Finset Q) := (Finset.univ.powerset.erase ∅).erase Finset.univ
      have hcard_proper : Proper.card = 2 ^ n - 2 := by
        have hmem_empty : (∅ : Finset Q) ∈ Finset.univ.powerset := Finset.empty_mem_powerset _
        have hmem_univ : (Finset.univ : Finset Q) ∈ (Finset.univ.powerset.erase ∅) := by
          rw [Finset.mem_erase]
          exact ⟨Finset.univ_nonempty.ne_empty, Finset.mem_powerset_self _⟩
        rw [Finset.card_erase_of_mem hmem_univ, Finset.card_erase_of_mem hmem_empty,
          Finset.card_powerset, Finset.card_univ]
        change 2 ^ n - 1 - 1 = 2 ^ n - 2
        omega
      let f : Fin (2 ^ n - 1) → Proper := fun i =>
        ⟨(M.pre^[i.val] T).toFinset, by
          have hi := hhit i.val (by omega)
          simp only [Proper, Finset.mem_erase, Finset.mem_powerset, Finset.subset_univ, and_true]
          refine ⟨?_, ?_⟩
          · intro hEq
            apply hi.2
            ext q
            have := Finset.ext_iff.mp hEq q
            simpa using this
          · intro hEq
            obtain ⟨q, hq⟩ := hi.1
            have := Finset.ext_iff.mp hEq q
            simp [hq] at this⟩
      have hcard_lt : Fintype.card Proper < Fintype.card (Fin (2 ^ n - 1)) := by
        rw [Fintype.card_coe, hcard_proper, Fintype.card_fin]
        omega
      obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
      have heq_set : M.pre^[i.val] T = M.pre^[j.val] T := by
        have hval := congrArg Subtype.val hfij
        ext q
        have := Finset.ext_iff.mp hval q
        simpa [f] using this
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · refine ⟨i.val, j.val - i.val, by omega, by omega, by omega, ?_⟩
        rw [Nat.add_sub_of_le (le_of_lt hlt)]
        exact heq_set
      · refine ⟨j.val, i.val - j.val, by omega, by omega, by omega, ?_⟩
        rw [Nat.add_sub_of_le (le_of_lt hgt)]
        exact heq_set.symm

end Pre

/-! ### `historyDist` and `dist` API -/

section Dist

variable {Q A : Type*}

/-- Every history in the support of `M.historyDist d₀ σ k` has length `k`. -/
theorem MDP.len_eq_of_mem_support_historyDist (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A)
    {k : ℕ} {ρ : History Q A} (hρ : ρ ∈ (M.historyDist d₀ σ k).support) :
    ρ.len = k := by
  induction k generalizing ρ with
  | zero =>
    simp only [MDP.historyDist_zero, PMF.mem_support_map_iff] at hρ
    rcases hρ with ⟨q, _, rfl⟩
    rfl
  | succ k ih =>
    simp only [MDP.historyDist_succ, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hρ
    rcases hρ with ⟨ρ₀, hρ₀, a, _, q', _, rfl⟩
    simp [ih hρ₀]

/-- `M.historyDist d₀ σ k` has finite support when `Q` and `A` are finite. -/
theorem MDP.finite_support_historyDist [Finite Q] [Finite A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (k : ℕ) :
    (M.historyDist d₀ σ k).support.Finite := by
  induction k with
  | zero =>
    have hsub : (M.historyDist d₀ σ 0).support ⊆ History.start '' Set.univ := by
      intro ρ hρ
      simp only [MDP.historyDist_zero, PMF.mem_support_map_iff] at hρ
      rcases hρ with ⟨q, _, rfl⟩
      exact ⟨q, trivial, rfl⟩
    exact (Set.finite_univ.image History.start).subset hsub
  | succ k ih =>
    let img := (fun p : (History Q A × A) × Q => History.step p.1.1 p.1.2 p.2) ''
      (((M.historyDist d₀ σ k).support ×ˢ (Set.univ : Set A)) ×ˢ (Set.univ : Set Q))
    have hfin : img.Finite := ((ih.prod Set.finite_univ).prod Set.finite_univ).image _
    refine hfin.subset fun ρ hρ => ?_
    simp only [MDP.historyDist_succ, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hρ
    rcases hρ with ⟨ρ₀, hρ₀, a, _, q', _, rfl⟩
    exact ⟨((ρ₀, a), q'), ⟨⟨hρ₀, trivial⟩, trivial⟩, rfl⟩

/-- `M.historyDist` weight at a history `ρ` matches `M.historyProb` (and is `0` off length `k`). -/
theorem MDP.historyDist_apply_toReal (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) :
    ∀ (k : ℕ) (ρ : History Q A),
      (M.historyDist d₀ σ k ρ).toReal = if ρ.len = k then M.historyProb d₀ σ ρ else 0
  | 0, .start q => by
    simp only [MDP.historyDist_zero, MDP.historyProb_start, History.len_start, ↓reduceIte,
      PMF.map_apply]
    rw [tsum_eq_single q]
    · simp
    · intro x hx
      simp [hx.symm]
  | 0, .step ρ a q => by
    simp only [MDP.historyDist_zero, History.len_step, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, PMF.map_apply]
    simp
  | k + 1, .start q => by
    simp only [MDP.historyDist_succ, History.len_start, Nat.zero_ne_add_one, ↓reduceIte,
      PMF.bind_apply, PMF.map_apply]
    simp
  | k + 1, .step ρ a q => by
    have hstep : M.historyDist d₀ σ (k + 1) (History.step ρ a q) =
        M.historyDist d₀ σ k ρ * (σ ρ a * M.delta ρ.last a q) := by
      simp only [MDP.historyDist_succ, PMF.bind_apply, PMF.map_apply]
      rw [tsum_eq_single ρ]
      · congr 1
        rw [tsum_eq_single a]
        · congr 1
          rw [tsum_eq_single q]
          · simp
          · intro q' hq'; simp [hq'.symm]
        · intro a₀ ha₀
          simp [ha₀.symm]
      · intro ρ₀ hρ₀
        simp [hρ₀.symm]
    rw [hstep, ENNReal.toReal_mul, ENNReal.toReal_mul,
      M.historyDist_apply_toReal d₀ σ k ρ, MDP.historyProb_step, History.len_step]
    simp only [Nat.add_right_cancel_iff]
    split_ifs <;> ring

/-- Step `0` state distribution is `d₀`. -/
@[simp] theorem MDP.dist_zero (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) :
    M.dist d₀ σ 0 = d₀ := by
  rw [MDP.dist_eq_map_last, MDP.historyDist_zero, PMF.map_comp]
  exact pmf_map_id_fun d₀

/-- `historyDist` is linear in the initial distribution `d₀`. -/
theorem MDP.historyDist_bind_init (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (k : ℕ) :
    M.historyDist d₀ σ k = d₀.bind fun q => M.historyDist (PMF.pure q) σ k := by
  induction k with
  | zero =>
    simp only [MDP.historyDist_zero, pmf_map_pure]
    exact pmf_map_eq_bind_pure d₀ History.start
  | succ k ih =>
    simp only [MDP.historyDist_succ, ih, PMF.bind_bind]

/-- `dist` is linear in the initial distribution `d₀`. -/
theorem MDP.dist_bind_init (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (k : ℕ) :
    M.dist d₀ σ k = d₀.bind fun q => M.dist (PMF.pure q) σ k := by
  simp only [MDP.dist_eq_map_last, M.historyDist_bind_init d₀ σ k, PMF.map_bind]

/-- `probMass (M.dist d₀ σ k) T` decomposes over initial states `q`. -/
theorem MDP.probMass_dist_eq_sum_init [Fintype Q] (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A)
    (k : ℕ) (T : Set Q) :
    probMass (M.dist d₀ σ k) T =
      ∑ q : Q, (d₀ q).toReal * probMass (M.dist (PMF.pure q) σ k) T := by
  rw [M.dist_bind_init, probMass_bind]

/-- Additive step decomposition for `historyDist`: advancing `i + j` steps equals advancing `i`
steps and then appending a `j`-step shifted history. -/
theorem MDP.historyDist_add (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (i j : ℕ) :
    M.historyDist d₀ σ (i + j) =
      (M.historyDist d₀ σ i).bind fun ρ =>
        (M.historyDist (PMF.pure ρ.last) (σ.shift ρ) j).map (History.append ρ) := by
  induction j with
  | zero =>
    simp only [Nat.add_zero, MDP.historyDist_zero, pmf_map_pure, History.append_start,
      PMF.bind_pure]
  | succ j ih =>
    rw [← Nat.add_assoc, MDP.historyDist_succ, ih, PMF.bind_bind]
    refine pmf_bind_congr_support _ fun ρ _ => ?_
    simp only [MDP.historyDist_succ, PMF.map_bind, PMF.bind_map, Strategy.shift_apply,
      Function.comp_def]
    refine pmf_bind_congr_support _ fun ρ' hρ' => ?_
    have hlast : (ρ.append ρ').last = ρ'.last := by
      cases ρ' with
      | start q =>
        simp only [History.append_start, History.last_start]
        have hlen := M.len_eq_of_mem_support_historyDist _ _ hρ'
        simp only [History.len_start] at hlen
        subst hlen
        simp only [MDP.historyDist_zero, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hρ'
        rcases hρ' with ⟨q₀, rfl, heq⟩
        cases heq
        rfl
      | step ρ'' a q => rfl
    rw [hlast]
    refine pmf_bind_congr_support _ fun a _ => ?_
    simp [PMF.map_comp, Function.comp_def]

/-- Additive step decomposition for state distributions `M.dist d₀ σ (i + j)`. -/
theorem MDP.dist_add (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (i j : ℕ) :
    M.dist d₀ σ (i + j) =
      (M.historyDist d₀ σ i).bind fun ρ => M.dist (PMF.pure ρ.last) (σ.shift ρ) j := by
  simp only [MDP.dist_eq_map_last, M.historyDist_add d₀ σ i j, PMF.map_bind]
  refine pmf_bind_congr_support _ fun ρ _ => ?_
  rw [PMF.map_comp]
  refine pmf_map_congr_support _ fun ρ' hρ' => ?_
  cases ρ' with
  | start q =>
    have hlen := M.len_eq_of_mem_support_historyDist _ _ hρ'
    simp only [History.len_start] at hlen
    subst hlen
    simp only [MDP.historyDist_zero, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hρ'
    rcases hρ' with ⟨q₀, rfl, heq⟩
    cases heq
    rfl
  | step _ _ _ => rfl

/-- One-step recursion for a Markov strategy `Strategy.ofMarkov f`. -/
theorem MDP.dist_ofMarkov_succ (M : MDP Q A) (d₀ : PMF Q) (f : ℕ → Q → PMF A) (k : ℕ) :
    M.dist d₀ (Strategy.ofMarkov f) (k + 1) =
      (M.dist d₀ (Strategy.ofMarkov f) k).bind fun q => (f k q).bind (M.delta q) := by
  simp only [MDP.dist_eq_map_last, MDP.historyDist_succ, PMF.map_bind, PMF.bind_map,
    Strategy.ofMarkov_apply, Function.comp_def]
  refine pmf_bind_congr_support _ fun ρ hρ => ?_
  rw [M.len_eq_of_mem_support_historyDist d₀ _ hρ]
  refine pmf_bind_congr_support _ fun a _ => ?_
  rw [PMF.map_comp]
  exact pmf_map_id_fun _

/-- Step-`k` distribution of a memoryless strategy agrees with the `k`-th power of
`M.toMarkovChain f : Cslib.Probability.MarkovChain Q`. -/
theorem MDP.dist_ofMemoryless_eq_markovChain (M : MDP Q A) (d₀ : PMF Q) (f : Q → PMF A) (k : ℕ) :
    M.dist d₀ (Strategy.ofMemoryless f) k = d₀.bind ((M.toMarkovChain f) ^ k) := by
  induction k with
  | zero =>
    rw [MDP.dist_zero, pow_zero]
    have h1 : (fun q : Q => (1 : Cslib.Probability.MarkovChain Q) q) = PMF.pure :=
      funext Cslib.Probability.MarkovChain.one_apply
    rw [show ((1 : Cslib.Probability.MarkovChain Q).step) = PMF.pure from h1, PMF.bind_pure]
  | succ k ih =>
    have hstep : M.dist d₀ (Strategy.ofMemoryless f) (k + 1) =
        (M.dist d₀ (Strategy.ofMemoryless f) k).bind (M.toMarkovChain f) := by
      rw [Strategy.ofMemoryless_eq_ofMarkov, M.dist_ofMarkov_succ]
      refine pmf_bind_congr_support _ fun q _ => (M.toMarkovChain_apply f q).symm
    rw [hstep, ih, PMF.bind_bind]
    refine pmf_bind_congr_support _ fun q _ => ?_
    exact (Cslib.Probability.MarkovChain.pow_succ_apply (M.toMarkovChain f) k q).symm

/-- Support monotonicity: if `σ₁ ⊆ σ₂`, then `Supp(M_k^{σ₁}) ⊆ Supp(M_k^{σ₂})`. -/
theorem MDP.support_dist_mono_of_supportLe (M : MDP Q A) (d₀ : PMF Q)
    {σ₁ σ₂ : Strategy Q A} (hle : σ₁.SupportLe σ₂) (k : ℕ) :
    (M.dist d₀ σ₁ k).support ⊆ (M.dist d₀ σ₂ k).support := by
  rw [Strategy.supportLe_iff] at hle
  have hhist : ∀ m, (M.historyDist d₀ σ₁ m).support ⊆ (M.historyDist d₀ σ₂ m).support := by
    intro m
    induction m with
    | zero => simp only [MDP.historyDist_zero]; exact Set.Subset.rfl
    | succ m ih =>
      intro ρ hρ
      simp only [MDP.historyDist_succ, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hρ ⊢
      rcases hρ with ⟨ρ₀, hρ₀, a, ha, q', hq', rfl⟩
      exact ⟨ρ₀, ih hρ₀, a, hle ρ₀ ha, q', hq', rfl⟩
  intro q hq
  simp only [MDP.dist_eq_map_last, PMF.mem_support_map_iff] at hq ⊢
  rcases hq with ⟨ρ, hρ, rfl⟩
  exact ⟨ρ, hhist k hρ, rfl⟩

/-- Every strategy satisfies `σ ⊆ σ_u` (support inclusion into the uniform strategy). -/
theorem Strategy.supportLe_uniform [Fintype A] [Nonempty A] (σ : Strategy Q A) :
    σ.SupportLe Strategy.uniform := by
  rw [Strategy.supportLe_iff]
  intro ρ a _
  simp [Strategy.uniform_apply, uniformOfFintype_support]

/-! ### Marginal-preserving Markovianization & Convex Combination -/

/-- Helper constructing a PMF on `A` from nonnegative `ENNReal` weights summing to `s ≠ 0, ⊤`. -/
private noncomputable def pmfOfWeighted [Fintype A] (w : A → ℝ≥0∞) (hs0 : ∑ a, w a ≠ 0)
    (hstop : ∑ a, w a ≠ ⊤) : PMF A :=
  ⟨fun a => w a / ∑ b, w b, by
    set s : ℝ≥0∞ := ∑ b, w b
    have hsum : (∑ a : A, w a / s) = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv, ENNReal.div_self hs0 hstop]
    simpa only [hsum] using hasSum_fintype (fun a : A => w a / s)⟩

private theorem pmfOfWeighted_apply [Fintype A] (w : A → ℝ≥0∞) (hs0 : ∑ a, w a ≠ 0)
    (hstop : ∑ a, w a ≠ ⊤) (a : A) :
    pmfOfWeighted w hs0 hstop a = w a / ∑ b, w b := rfl

/-- **Marginal-preserving Markovianization**: for any history-dependent strategy `σ` and initial
distribution `d₀`, there exists a time-dependent Markov strategy `f : ℕ → Q → PMF A` producing the
exact same sequence of state distributions `(M_k^σ)_{k ∈ ℕ}`. -/
theorem MDP.exists_markovStrategy_dist_eq [Finite Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) :
    ∃ f : ℕ → Q → PMF A, ∀ k : ℕ, M.dist d₀ (Strategy.ofMarkov f) k = M.dist d₀ σ k := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite A
  classical
  let w : ℕ → Q → A → ℝ≥0∞ := fun k q a =>
    ∑ ρ ∈ (M.finite_support_historyDist d₀ σ k).toFinset with ρ.last = q,
      M.historyDist d₀ σ k ρ * σ ρ a
  have hw_sum : ∀ k q, ∑ a : A, w k q a = M.dist d₀ σ k q := by
    intro k q
    simp only [w]
    rw [Finset.sum_comm]
    have h1 : ∀ ρ, ∑ a : A, M.historyDist d₀ σ k ρ * σ ρ a = M.historyDist d₀ σ k ρ := by
      intro ρ
      have hts1 : ∑ a : A, σ ρ a = 1 := by
        simpa only [tsum_fintype] using (σ ρ).tsum_coe
      rw [← Finset.mul_sum, hts1, mul_one]
    simp_rw [h1]
    rw [MDP.dist_eq_map_last, PMF.map_apply]
    have hts : (∑' ρ, if q = ρ.last then M.historyDist d₀ σ k ρ else 0) =
        ∑ ρ ∈ (M.finite_support_historyDist d₀ σ k).toFinset,
          if q = ρ.last then M.historyDist d₀ σ k ρ else 0 := by
      rw [tsum_eq_sum]
      intro ρ hρ
      rw [Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] at hρ
      simp [hρ]
    rw [hts, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    by_cases h : ρ.last = q
    · simp [h]
    · have h' : q ≠ ρ.last := Ne.symm h
      simp [h, h']
  let f : ℕ → Q → PMF A := fun k q =>
    if h0 : M.dist d₀ σ k q = 0 then Cslib.Probability.PMF.uniformOfFintype A
    else pmfOfWeighted (w k q) (by rw [hw_sum]; exact h0)
      (by rw [hw_sum]; exact pmf_apply_ne_top _ _)
  refine ⟨f, fun k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [M.dist_ofMarkov_succ, ih]
    ext q'
    simp only [PMF.bind_apply, tsum_fintype]
    have hstep : ∀ q : Q,
        M.dist d₀ σ k q * ∑ a : A, f k q a * M.delta q a q' =
          ∑ a : A, w k q a * M.delta q a q' := by
      intro q
      rw [Finset.mul_sum]
      by_cases h0 : M.dist d₀ σ k q = 0
      · have hws : ∑ a : A, w k q a = 0 := by rw [hw_sum, h0]
        have hwa : ∀ a, w k q a = 0 := fun a =>
          (Finset.sum_eq_zero_iff.mp hws) a (Finset.mem_univ a)
        simp [h0, hwa]
      · refine Finset.sum_congr rfl fun a _ => ?_
        have hfk : f k q a = w k q a / M.dist d₀ σ k q := by
          simp only [f, h0, ↓reduceDIte, pmfOfWeighted_apply, hw_sum]
        rw [hfk, ← mul_assoc, ENNReal.mul_div_cancel h0 (pmf_apply_ne_top _ _)]
    simp_rw [hstep]
    rw [MDP.dist_eq_map_last, MDP.historyDist_succ, PMF.map_bind]
    have hts : (M.historyDist d₀ σ k).bind (fun ρ =>
        ((σ ρ).bind fun a => (M.delta ρ.last a).map (History.step ρ a)).map History.last) q' =
        ∑ ρ ∈ (M.finite_support_historyDist d₀ σ k).toFinset,
          M.historyDist d₀ σ k ρ * ∑ a : A, σ ρ a * M.delta ρ.last a q' := by
      rw [PMF.bind_apply, tsum_eq_sum]
      · refine Finset.sum_congr rfl fun ρ _ => ?_
        congr 1
        simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, History.last_step,
          pmf_map_id_fun, PMF.bind_apply, tsum_fintype]
      · intro ρ hρ
        rw [Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] at hρ
        simp [hρ]
    rw [hts]
    simp only [w, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hrearr :
        (∑ a : A, ∑ q : Q, ∑ ρ ∈ (M.finite_support_historyDist d₀ σ k).toFinset with ρ.last = q,
          M.historyDist d₀ σ k ρ * σ ρ a * M.delta q a q') =
        ∑ a : A, ∑ ρ ∈ (M.finite_support_historyDist d₀ σ k).toFinset,
          M.historyDist d₀ σ k ρ * σ ρ a * M.delta ρ.last a q' := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 : ∀ q : Q,
          ∑ ρ ∈ (M.finite_support_historyDist d₀ σ k).toFinset with ρ.last = q,
            M.historyDist d₀ σ k ρ * σ ρ a * M.delta q a q' =
          ∑ ρ ∈ (M.finite_support_historyDist d₀ σ k).toFinset with ρ.last = q,
            M.historyDist d₀ σ k ρ * σ ρ a * M.delta ρ.last a q' := by
        intro q
        refine Finset.sum_congr rfl fun ρ hρ => ?_
        rw [(Finset.mem_filter.mp hρ).2]
      simp_rw [h1]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hrearr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring

/-- **Suffix shift**: starting from the step-`i` distribution `M_i^σ`, there exists a strategy `σ'`
whose step-`j` distribution equals `M_{i + j}^σ` for all `j`. -/
theorem MDP.exists_strategy_dist_shift [Finite Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (i : ℕ) :
    ∃ σ' : Strategy Q A, ∀ j : ℕ, M.dist (M.dist d₀ σ i) σ' j = M.dist d₀ σ (i + j) := by
  obtain ⟨f, hf⟩ := M.exists_markovStrategy_dist_eq d₀ σ
  refine ⟨Strategy.ofMarkov (fun j q => f (i + j) q), fun j => ?_⟩
  induction j with
  | zero => simp
  | succ j ih =>
    rw [M.dist_ofMarkov_succ, ih, ← Nat.add_assoc, ← hf (i + j + 1), M.dist_ofMarkov_succ, hf]

/-- **Convex combination of strategies**: given two strategies `σ₁, σ₂` from `d₀`, there exists a
strategy `σ` whose step-`k` distribution is the midpoint `(1/2) M_k^{σ₁} + (1/2) M_k^{σ₂}`. -/
theorem MDP.exists_strategy_dist_midpoint [Finite Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (σ₁ σ₂ : Strategy Q A) :
    ∃ σ : Strategy Q A, ∀ k : ℕ, ∀ q : Q,
      M.dist d₀ σ k q = (1 / 2 : ℝ≥0∞) * M.dist d₀ σ₁ k q + (1 / 2 : ℝ≥0∞) * M.dist d₀ σ₂ k q := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite A
  classical
  obtain ⟨f₁, hf₁⟩ := M.exists_markovStrategy_dist_eq d₀ σ₁
  obtain ⟨f₂, hf₂⟩ := M.exists_markovStrategy_dist_eq d₀ σ₂
  let h2 : ℝ≥0∞ := 1 / 2
  have hh2_add : h2 + h2 = 1 := by
    simp only [h2, one_div]
    exact ENNReal.inv_two_add_inv_two
  let w : ℕ → Q → A → ℝ≥0∞ := fun k q a =>
    h2 * M.dist d₀ σ₁ k q * f₁ k q a + h2 * M.dist d₀ σ₂ k q * f₂ k q a
  let denom : ℕ → Q → ℝ≥0∞ := fun k q => h2 * M.dist d₀ σ₁ k q + h2 * M.dist d₀ σ₂ k q
  have hw_sum : ∀ k q, ∑ a : A, w k q a = denom k q := by
    intro k q
    have hts1 : ∑ a : A, f₁ k q a = 1 := by simpa only [tsum_fintype] using (f₁ k q).tsum_coe
    have hts2 : ∑ a : A, f₂ k q a = 1 := by simpa only [tsum_fintype] using (f₂ k q).tsum_coe
    simp only [w, denom, Finset.sum_add_distrib, ← Finset.mul_sum, hts1, hts2, mul_one]
  have hdenom_ne_top : ∀ k q, denom k q ≠ ⊤ := by
    intro k q
    have h2nt : h2 ≠ ⊤ := by simp [h2]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top h2nt (pmf_apply_ne_top _ _),
        ENNReal.mul_ne_top h2nt (pmf_apply_ne_top _ _)⟩
  let f : ℕ → Q → PMF A := fun k q =>
    if h0 : denom k q = 0 then Cslib.Probability.PMF.uniformOfFintype A
    else pmfOfWeighted (w k q) (by rw [hw_sum]; exact h0) (by rw [hw_sum]; exact hdenom_ne_top k q)
  refine ⟨Strategy.ofMarkov f, fun k => ?_⟩
  induction k with
  | zero =>
    intro q
    simp only [MDP.dist_zero]
    rw [← add_mul, hh2_add, one_mul]
  | succ k ih =>
    intro q'
    rw [M.dist_ofMarkov_succ]
    simp only [PMF.bind_apply, tsum_fintype]
    have hstep : ∀ q : Q,
        M.dist d₀ (Strategy.ofMarkov f) k q * ∑ a : A, f k q a * M.delta q a q' =
          ∑ a : A, w k q a * M.delta q a q' := by
      intro q
      rw [ih q, Finset.mul_sum]
      change ∑ a : A, denom k q * (f k q a * M.delta q a q') = _
      by_cases h0 : denom k q = 0
      · have hws : ∑ a : A, w k q a = 0 := by rw [hw_sum, h0]
        have hwa : ∀ a, w k q a = 0 := fun a =>
          (Finset.sum_eq_zero_iff.mp hws) a (Finset.mem_univ a)
        simp [h0, hwa]
      · refine Finset.sum_congr rfl fun a _ => ?_
        have hfk : f k q a = w k q a / denom k q := by
          simp only [f, h0, ↓reduceDIte, pmfOfWeighted_apply, hw_sum]
        rw [hfk, ← mul_assoc, ENNReal.mul_div_cancel h0 (hdenom_ne_top k q)]
    simp_rw [hstep, w, add_mul, Finset.sum_add_distrib]
    have hexp (σi : Strategy Q A) (fi : ℕ → Q → PMF A)
        (hfi : ∀ j, M.dist d₀ (Strategy.ofMarkov fi) j = M.dist d₀ σi j) :
        (∑ q : Q, ∑ a : A, h2 * M.dist d₀ σi k q * fi k q a * M.delta q a q') =
          h2 * M.dist d₀ σi (k + 1) q' := by
      rw [← hfi (k + 1), M.dist_ofMarkov_succ, hfi k]
      simp only [PMF.bind_apply, tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [hexp σ₁ f₁ hf₁, hexp σ₂ f₂ hf₂]

/-- Real-valued probability mass version of `exists_strategy_dist_midpoint`. -/
theorem MDP.exists_strategy_probMass_midpoint [Finite Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (σ₁ σ₂ : Strategy Q A) :
    ∃ σ : Strategy Q A, ∀ k : ℕ, ∀ T : Set Q,
      probMass (M.dist d₀ σ k) T =
        (probMass (M.dist d₀ σ₁ k) T + probMass (M.dist d₀ σ₂ k) T) / 2 := by
  have := Fintype.ofFinite Q
  classical
  obtain ⟨σ, hσ⟩ := M.exists_strategy_dist_midpoint d₀ σ₁ σ₂
  refine ⟨σ, fun k T => ?_⟩
  rw [probMass_eq_sum, probMass_eq_sum, probMass_eq_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q ∈ T
  · simp only [hq, ↓reduceIte, hσ k q]
    have h2nt : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top h2nt (pmf_apply_ne_top _ _))
      (ENNReal.mul_ne_top h2nt (pmf_apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    have h2r : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by simp
    rw [h2r]; ring
  · simp [hq]

end Dist

/-! ### Support Invariance of All Winning Regions (`arXiv:2204.12814`, L846–853) -/

section SupportInvariance

variable {Q A : Type*}

/-- If `Supp(d') ⊆ Supp(d)` on finite `Q`, there exists `C > 0` with `d'(q) ≤ C * d(q)` for all `q`.
-/
theorem exists_pos_le_mul_of_support_subset [Finite Q] {d d' : PMF Q}
    (hsub : d'.support ⊆ d.support) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : Q, (d' q).toReal ≤ C * (d q).toReal := by
  have := Fintype.ofFinite Q
  refine ⟨(minPosDistProb d)⁻¹, inv_pos.mpr (minPosDistProb_pos d), fun q => ?_⟩
  by_cases hq : q ∈ d'.support
  · have hqd : q ∈ d.support := hsub hq
    have hmin := minPosDistProb_le_of_mem_support d hqd
    have hpos := minPosDistProb_pos d
    have hd'1 : (d' q).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using d'.coe_le_one q)
    have h1 : 1 ≤ (minPosDistProb d)⁻¹ * (d q).toReal := by
      rw [inv_mul_eq_div, one_le_div hpos]
      exact hmin
    exact hd'1.trans h1
  · rw [PMF.mem_support_iff, not_not] at hq
    simp only [hq, ENNReal.toReal_zero]
    exact mul_nonneg (le_of_lt (inv_pos.mpr (minPosDistProb_pos d))) ENNReal.toReal_nonneg

/-- Support monotonicity for `sure`/`almost`/`limit` winning: if `Supp(d') ⊆ Supp(d)`, then
`d ∈ winRegion mode win T → d' ∈ winRegion mode win T`. -/
theorem MDP.winRegion_mono_support_upper [Finite Q] (M : MDP Q A) (mode : SyncMode)
    (T : Set Q) {d d' : PMF Q} (hsub : d'.support ⊆ d.support) :
    (d ∈ M.winRegion mode .sure T → d' ∈ M.winRegion mode .sure T) ∧
    (d ∈ M.winRegion mode .almost T → d' ∈ M.winRegion mode .almost T) ∧
    (d ∈ M.winRegion mode .limit T → d' ∈ M.winRegion mode .limit T) := by
  have := Fintype.ofFinite Q
  obtain ⟨C, hCpos, hCle⟩ := exists_pos_le_mul_of_support_subset hsub
  have hcompl : ∀ σ k, probMass (M.dist d' σ k) Tᶜ ≤ C * probMass (M.dist d σ k) Tᶜ := by
    intro σ k
    rw [M.probMass_dist_eq_sum_init d', M.probMass_dist_eq_sum_init d, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hCle q) (probMass_nonneg _ _)
  have hpsync : ∀ σ k (ε : ℝ),
      IsPSynchronized (1 - ε / C) T (M.dist d σ k) →
      IsPSynchronized (1 - ε) T (M.dist d' σ k) := by
    intro σ k ε h
    rw [isPSynchronized_iff] at h ⊢
    have hc1 : probMass (M.dist d σ k) Tᶜ ≤ ε / C := by
      rw [probMass_compl]; linarith
    have hc2 : probMass (M.dist d' σ k) Tᶜ ≤ ε := by
      calc probMass (M.dist d' σ k) Tᶜ ≤ C * probMass (M.dist d σ k) Tᶜ := hcompl σ k
        _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left hc1 (le_of_lt hCpos)
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hCpos)
    rw [probMass_compl] at hc2
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [M.mem_winRegion_sure_iff, M.mem_winRegion_sure_iff]
    rintro ⟨σ, hσ⟩
    refine ⟨σ, hσ.mono fun k hk => ?_⟩
    have h0 := hpsync σ k 0 (by simpa using hk)
    simpa using h0
  · rw [M.mem_winRegion_almost_iff, M.mem_winRegion_almost_iff]
    rintro ⟨σ, hσ⟩
    exact ⟨σ, fun ε hε => (hσ (ε / C) (div_pos hε hCpos)).mono fun k hk => hpsync σ k ε hk⟩
  · rw [M.mem_winRegion_limit_iff, M.mem_winRegion_limit_iff]
    intro h ε hε
    obtain ⟨σ, hσ⟩ := h (ε / C) (div_pos hε hCpos)
    exact ⟨σ, hσ.mono fun k hk => hpsync σ k ε hk⟩

/-- Support monotonicity for `positive`/`bounded` winning: if `Supp(d) ⊆ Supp(d')`, then
`d ∈ winRegion mode win T → d' ∈ winRegion mode win T`. -/
theorem MDP.winRegion_mono_support_lower [Finite Q] (M : MDP Q A) (mode : SyncMode)
    (T : Set Q) {d d' : PMF Q} (hsub : d.support ⊆ d'.support) :
    (d ∈ M.winRegion mode .positive T → d' ∈ M.winRegion mode .positive T) ∧
    (d ∈ M.winRegion mode .bounded T → d' ∈ M.winRegion mode .bounded T) := by
  have := Fintype.ofFinite Q
  obtain ⟨C, hCpos, hCle⟩ := exists_pos_le_mul_of_support_subset hsub
  have hmass : ∀ σ k, probMass (M.dist d σ k) T ≤ C * probMass (M.dist d' σ k) T := by
    intro σ k
    rw [M.probMass_dist_eq_sum_init d, M.probMass_dist_eq_sum_init d', Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hCle q) (probMass_nonneg _ _)
  refine ⟨?_, ?_⟩
  · rw [M.mem_winRegion_positive_iff, M.mem_winRegion_positive_iff]
    rintro ⟨σ, hσ⟩
    refine ⟨σ, hσ.mono fun k hk => ?_⟩
    rw [isStrictlyPSynchronized_iff] at hk ⊢
    have hle := hmass σ k
    nlinarith
  · rw [M.mem_winRegion_bounded_iff, M.mem_winRegion_bounded_iff]
    rintro ⟨σ, ε, hε, hσ⟩
    refine ⟨σ, ε / C, div_pos hε hCpos, hσ.mono fun k hk => ?_⟩
    rw [isStrictlyPSynchronized_iff] at hk ⊢
    rw [div_lt_iff₀ hCpos]
    have hle := hmass σ k
    linarith

/-- **Support invariance (`arXiv:2204.12814`, L846–853)**: for every synchronizing mode `mode` and
every winning mode `win`, distributions with equal support have identical membership in
`M.winRegion mode win T`. -/
theorem MDP.winRegion_support_invariant [Finite Q] (M : MDP Q A) (mode : SyncMode)
    (win : WinMode) (T : Set Q) {d d' : PMF Q} (hsupp : d.support = d'.support) :
    d ∈ M.winRegion mode win T ↔ d' ∈ M.winRegion mode win T := by
  cases win with
  | sure =>
    exact ⟨(M.winRegion_mono_support_upper mode T hsupp.ge).1,
      (M.winRegion_mono_support_upper mode T hsupp.le).1⟩
  | almost =>
    exact ⟨(M.winRegion_mono_support_upper mode T hsupp.ge).2.1,
      (M.winRegion_mono_support_upper mode T hsupp.le).2.1⟩
  | limit =>
    exact ⟨(M.winRegion_mono_support_upper mode T hsupp.ge).2.2,
      (M.winRegion_mono_support_upper mode T hsupp.le).2.2⟩
  | positive =>
    exact ⟨(M.winRegion_mono_support_lower mode T hsupp.le).1,
      (M.winRegion_mono_support_lower mode T hsupp.ge).1⟩
  | bounded =>
    exact ⟨(M.winRegion_mono_support_lower mode T hsupp.le).2,
      (M.winRegion_mono_support_lower mode T hsupp.ge).2⟩

/-- For any distribution `d` with support `S`, `M.winSet mode win T S ↔ d ∈ M.winRegion mode win T`.
-/
theorem MDP.winSet_iff_of_support [Finite Q] (M : MDP Q A) (mode : SyncMode) (win : WinMode)
    (T : Set Q) {d : PMF Q} :
    M.winSet mode win T d.support ↔ d ∈ M.winRegion mode win T := by
  rw [M.winSet_iff]
  constructor
  · rintro ⟨d₀, hsupp, hd₀⟩
    exact (M.winRegion_support_invariant mode win T hsupp).mp hd₀
  · intro hd
    exact ⟨d, rfl, hd⟩

/-- Construct a distribution supported on any nonempty finite set `S ⊆ Q`. -/
theorem exists_pmf_support_eq [Finite Q] {S : Set Q} (hS : S.Nonempty) :
    ∃ d : PMF Q, d.support = S := by
  have := Fintype.ofFinite Q
  classical
  let w : Q → ℝ≥0∞ := fun q => if q ∈ S then 1 else 0
  have hsum_ne0 : ∑ q : Q, w q ≠ 0 := by
    obtain ⟨q₀, hq₀⟩ := hS
    intro h0
    have := (Finset.sum_eq_zero_iff.mp h0) q₀ (Finset.mem_univ q₀)
    simp [w, hq₀] at this
  have hsum_ne_top : ∑ q : Q, w q ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun q _ => by simp only [w]; split_ifs <;> simp
  refine ⟨pmfOfWeighted w hsum_ne0 hsum_ne_top, ?_⟩
  ext q
  rw [PMF.mem_support_iff, pmfOfWeighted_apply]
  by_cases hq : q ∈ S
  · simp [w, hq]
  · simp [w, hq]

end SupportInvariance

/-! ### Table 1 (`tab:def-modes`) `inf`/`liminf`/`limsup`/`sup` Equivalences -/

section Table1

variable {Q A : Type*}

/-- Table 1 (Bounded Always): `d₀ ∈ ⟨⟨1⟩⟩_bounded^always(T) ↔ ∃ σ, 0 < ⨅ i, M_i^σ(T)`. -/
theorem MDP.mem_winBound_always_iff_iInf (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) :
    d₀ ∈ M.winRegion .always .bounded T ↔
      ∃ σ : Strategy Q A, 0 < ⨅ i : ℕ, probMass (M.dist d₀ σ i) T := by
  rw [M.mem_winRegion_bounded_iff]
  constructor
  · rintro ⟨σ, ε, hε, hσ⟩
    rw [isSyncSeq_always_iff] at hσ
    refine ⟨σ, lt_of_lt_of_le hε ?_⟩
    exact le_ciInf fun i => le_of_lt ((isStrictlyPSynchronized_iff).mp (hσ i))
  · rintro ⟨σ, hpos⟩
    have hbdd : BddBelow (Set.range fun i => probMass (M.dist d₀ σ i) T) :=
      ⟨0, by rintro _ ⟨i, rfl⟩; exact probMass_nonneg _ _⟩
    refine ⟨σ, (⨅ i, probMass (M.dist d₀ σ i) T) / 2, half_pos hpos, ?_⟩
    rw [isSyncSeq_always_iff]
    intro i
    rw [isStrictlyPSynchronized_iff]
    exact lt_of_lt_of_le (half_lt_self hpos) (ciInf_le hbdd i)

/-- Table 1 (Bounded Eventually): `d₀ ∈ ⟨⟨1⟩⟩_bounded^event(T) ↔ ∃ σ, 0 < ⨆ i, M_i^σ(T)`. -/
theorem MDP.mem_winBound_event_iff_iSup (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) :
    d₀ ∈ M.winRegion .event .bounded T ↔
      ∃ σ : Strategy Q A, 0 < ⨆ i : ℕ, probMass (M.dist d₀ σ i) T := by
  rw [M.mem_winRegion_bounded_iff]
  constructor
  · rintro ⟨σ, ε, hε, hσ⟩
    rw [isSyncSeq_event_iff] at hσ
    rcases hσ with ⟨i, hi⟩
    rw [isStrictlyPSynchronized_iff] at hi
    have hbdd : BddAbove (Set.range fun j => probMass (M.dist d₀ σ j) T) :=
      ⟨1, by rintro _ ⟨j, rfl⟩; exact probMass_le_one _ _⟩
    exact ⟨σ, lt_of_lt_of_le (lt_trans hε hi) (le_ciSup hbdd i)⟩
  · rintro ⟨σ, hpos⟩
    have hne : (Set.range fun i => probMass (M.dist d₀ σ i) T).Nonempty := ⟨_, 0, rfl⟩
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := exists_lt_of_lt_csSup hne hpos
    refine ⟨σ, probMass (M.dist d₀ σ i) T / 2, half_pos hi, ?_⟩
    rw [isSyncSeq_event_iff]
    exact ⟨i, isStrictlyPSynchronized_iff.mpr (half_lt_self hi)⟩

/-- Table 1 (Bounded Strongly): `d₀ ∈ ⟨⟨1⟩⟩_bounded^strongly(T) ↔ ∃ σ, 0 < liminf M_i^σ(T)`. -/
theorem MDP.mem_winBound_strongly_iff_liminf (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) :
    d₀ ∈ M.winRegion .strongly .bounded T ↔
      ∃ σ : Strategy Q A, 0 < Filter.liminf (fun i => probMass (M.dist d₀ σ i) T) Filter.atTop := by
  rw [M.mem_winRegion_bounded_iff]
  constructor
  · rintro ⟨σ, ε, hε, hσ⟩
    rw [isSyncSeq_strongly_iff] at hσ
    rcases hσ with ⟨N, hN⟩
    refine ⟨σ, lt_of_lt_of_le hε ?_⟩
    refine Filter.le_liminf_of_le ?_ ?_
    · exact (Filter.isBoundedUnder_of
        ⟨1, fun i => probMass_le_one (M.dist d₀ σ i) T⟩).isCoboundedUnder_ge
    · exact Filter.eventually_atTop.mpr ⟨N, fun i hi =>
        le_of_lt ((isStrictlyPSynchronized_iff).mp (hN i hi))⟩
  · rintro ⟨σ, hpos⟩
    have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun i => probMass (M.dist d₀ σ i) T) :=
      Filter.isBoundedUnder_of ⟨0, fun i => probMass_nonneg _ _⟩
    have hev := Filter.eventually_lt_of_lt_liminf (half_lt_self hpos) hbdd
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    refine ⟨σ, _, half_pos hpos, ?_⟩
    rw [isSyncSeq_strongly_iff]
    exact ⟨N, fun i hi => isStrictlyPSynchronized_iff.mpr (hN i hi)⟩

/-- Table 1 (Bounded Weakly): `d₀ ∈ ⟨⟨1⟩⟩_bounded^weakly(T) ↔ ∃ σ, 0 < limsup M_i^σ(T)`. -/
theorem MDP.mem_winBound_weakly_iff_limsup (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) :
    d₀ ∈ M.winRegion .weakly .bounded T ↔
      ∃ σ : Strategy Q A, 0 < Filter.limsup (fun i => probMass (M.dist d₀ σ i) T) Filter.atTop := by
  rw [M.mem_winRegion_bounded_iff]
  constructor
  · rintro ⟨σ, ε, hε, hσ⟩
    rw [isSyncSeq_weakly_iff] at hσ
    refine ⟨σ, lt_of_lt_of_le hε ?_⟩
    refine Filter.le_limsup_of_frequently_le ?_ ?_
    · rw [Filter.frequently_atTop]
      intro N
      obtain ⟨i, hiN, hi⟩ := hσ N
      exact ⟨i, hiN, le_of_lt ((isStrictlyPSynchronized_iff).mp hi)⟩
    · exact Filter.isBoundedUnder_of ⟨1, fun i => probMass_le_one _ _⟩
  · rintro ⟨σ, hpos⟩
    have hcb : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
        (fun i => probMass (M.dist d₀ σ i) T) :=
      (Filter.isBoundedUnder_of ⟨0, fun i => probMass_nonneg (M.dist d₀ σ i) T⟩).isCoboundedUnder_le
    have hfreq := Filter.frequently_lt_of_lt_limsup hcb (half_lt_self hpos)
    rw [Filter.frequently_atTop] at hfreq
    refine ⟨σ, _, half_pos hpos, ?_⟩
    rw [isSyncSeq_weakly_iff]
    intro N
    obtain ⟨i, hiN, hi⟩ := hfreq N
    exact ⟨i, hiN, isStrictlyPSynchronized_iff.mpr hi⟩

end Table1

/-! ### Counter-Tracking Product MDP `M × [r]` -/

section TrackCounter

variable {Q A : Type*}

/-- Counter value after `k` decrements modulo `r` starting from `t : Fin r`. -/
@[expose] def counterAfter (r : ℕ) [NeZero r] (t : Fin r) (k : ℕ) : Fin r :=
  ⟨(t.val + r - k % r) % r, Nat.mod_lt _ (NeZero.pos r)⟩

/-- `counterAfter` at step `0` returns the initial counter. -/
theorem counterAfter_zero (r : ℕ) [NeZero r] (t : Fin r) : counterAfter r t 0 = t := by
  apply Fin.ext
  simp [counterAfter, Nat.mod_eq_of_lt t.2]

/-- One-step recursion for `counterAfter`. -/
theorem counterAfter_succ (r : ℕ) [NeZero r] (t : Fin r) (k : ℕ) :
    counterAfter r t (k + 1) =
      ⟨((counterAfter r t k).val + r - 1) % r, Nat.mod_lt _ (NeZero.pos r)⟩ := by
  ext
  simp only [counterAfter]
  have hr : 0 < r := NeZero.pos r
  have hmod0 : k % r < r := Nat.mod_lt _ hr
  have ht : t.val < r := t.isLt
  have hsub1 : (t.val + r - k % r) % r + r - 1 = (t.val + r - k % r) % r + (r - 1) := by omega
  rw [hsub1, Nat.add_mod ((t.val + r - k % r) % r) (r - 1) r, Nat.mod_mod, ← Nat.add_mod]
  by_cases hwrap : k % r + 1 < r
  · have hkr : (k + 1) % r = k % r + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < r)]
      exact Nat.mod_eq_of_lt hwrap
    rw [hkr]
    have heq : t.val + r - k % r + (r - 1) = (t.val + r - (k % r + 1)) + r := by omega
    rw [heq, Nat.add_mod_right]
  · have hk1 : k % r + 1 = r := by omega
    have hkr : (k + 1) % r = 0 := by
      rw [Nat.add_mod]
      by_cases hr1 : r = 1
      · subst hr1; simp [Nat.mod_one]
      · rw [Nat.mod_eq_of_lt (by omega : 1 < r), hk1, Nat.mod_self]
    rw [hkr]
    have heq : t.val + r - k % r + (r - 1) = t.val + r - 0 := by omega
    rw [heq]

/-- When `t = ⟨k % r, _⟩`, `counterAfter r t k = ⟨0, _⟩`. -/
theorem counterAfter_mod_eq_zero (r : ℕ) [NeZero r] (k : ℕ) :
    counterAfter r ⟨k % r, Nat.mod_lt _ (NeZero.pos r)⟩ k = ⟨0, NeZero.pos r⟩ := by
  ext
  simp only [counterAfter]
  have hr : 0 < r := NeZero.pos r
  have h1 : k % r + r - k % r = r := by omega
  rw [h1, Nat.mod_self]

/-- Project a history in `M × [r]` back to a history in `M` by dropping counter components. -/
@[expose] def History.projFst {r : ℕ} : History (Q × Fin r) A → History Q A
  | .start p => .start p.1
  | .step ρ a p => .step ρ.projFst a p.1

@[simp] theorem History.projFst_last {r : ℕ} (ρ : History (Q × Fin r) A) :
    ρ.projFst.last = ρ.last.1 := by
  cases ρ <;> rfl

/-- Lift a strategy `σ` in `M` to `M × [r]` by ignoring counter values. -/
def Strategy.liftTrack {r : ℕ} (σ : Strategy Q A) : Strategy (Q × Fin r) A :=
  fun ρ => σ ρ.projFst

@[simp] theorem Strategy.liftTrack_apply {r : ℕ} (σ : Strategy Q A) (ρ : History (Q × Fin r) A) :
    σ.liftTrack ρ = σ ρ.projFst := by rfl

/-- Lift a history in `M` to `M × [r]` starting at counter `t : Fin r`. -/
@[expose] def History.liftTrack (r : ℕ) [NeZero r] (t : Fin r) :
    History Q A → History (Q × Fin r) A
  | .start q => .start (q, t)
  | .step ρ a q => .step (ρ.liftTrack r t) a (q, counterAfter r t (ρ.len + 1))

/-- Base equation of `History.liftTrack`. -/
theorem History.liftTrack_start (r : ℕ) [NeZero r] (t : Fin r) (q : Q) :
    (History.start (A := A) q).liftTrack r t = .start (q, t) := rfl

/-- Step equation of `History.liftTrack`. -/
theorem History.liftTrack_step (r : ℕ) [NeZero r] (t : Fin r) (ρ : History Q A) (a : A) (q : Q) :
    (History.step ρ a q).liftTrack r t =
      .step (ρ.liftTrack r t) a (q, counterAfter r t (ρ.len + 1)) := rfl

@[simp] theorem History.projFst_liftTrack (r : ℕ) [NeZero r] (t : Fin r) (ρ : History Q A) :
    (ρ.liftTrack r t).projFst = ρ := by
  induction ρ with
  | start _ => rfl
  | step ρ a q ih => simp [History.liftTrack, History.projFst, ih]

@[simp] theorem History.last_liftTrack (r : ℕ) [NeZero r] (t : Fin r) (ρ : History Q A) :
    (ρ.liftTrack r t).last = (ρ.last, counterAfter r t ρ.len) := by
  cases ρ with
  | start q =>
    simp only [History.liftTrack, History.last_start, History.len_start, counterAfter,
      Nat.zero_mod, Nat.sub_zero, Prod.mk.injEq, true_and]
    ext
    simp [Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
  | step ρ a q => rfl

/-- Project a strategy `τ` in `M × [r]` starting from counter `t` down to a strategy in `M`. -/
def Strategy.projTrack (r : ℕ) [NeZero r] (t : Fin r) (τ : Strategy (Q × Fin r) A) :
    Strategy Q A :=
  fun ρ => τ (ρ.liftTrack r t)

@[simp] theorem Strategy.projTrack_apply (r : ℕ) [NeZero r] (t : Fin r)
    (τ : Strategy (Q × Fin r) A) (ρ : History Q A) :
    τ.projTrack r t ρ = τ (ρ.liftTrack r t) := by rfl

/-- History distribution in `M × [r]` under a lifted strategy `σ.liftTrack` is the pushforward of
`M.historyDist` along `History.liftTrack r t`. -/
theorem MDP.historyDist_trackCounter_liftTrack (M : MDP Q A) (r : ℕ) [NeZero r]
    (d₀ : PMF Q) (t : Fin r) (σ : Strategy Q A) (k : ℕ) :
    (M.trackCounter r).historyDist (distTrack d₀ t) σ.liftTrack k =
      (M.historyDist d₀ σ k).map (History.liftTrack r t) := by
  induction k with
  | zero =>
    simp [MDP.historyDist_zero, distTrack_eq_map, PMF.map_comp, Function.comp_def,
      History.liftTrack]
  | succ k ih =>
    simp only [MDP.historyDist_succ, ih, PMF.bind_map, PMF.map_bind, Function.comp_def]
    refine pmf_bind_congr_support _ fun ρ _ => ?_
    simp only [Strategy.liftTrack_apply, History.projFst_liftTrack]
    refine pmf_bind_congr_support _ fun a _ => ?_
    simp only [MDP.trackCounter_delta, History.last_liftTrack, PMF.map_comp, Function.comp_def]
    refine pmf_map_congr_support _ fun q' _ => ?_
    simp only [History.liftTrack, counterAfter_succ]

/-- State distribution in `M × [r]` under `σ.liftTrack` equals `distTrack (M.dist d₀ σ k)`. -/
theorem MDP.dist_trackCounter_liftTrack (M : MDP Q A) (r : ℕ) [NeZero r]
    (d₀ : PMF Q) (t : Fin r) (σ : Strategy Q A) (k : ℕ) :
    (M.trackCounter r).dist (distTrack d₀ t) σ.liftTrack k =
      distTrack (M.dist d₀ σ k) (counterAfter r t k) := by
  rw [MDP.dist_eq_map_last, M.historyDist_trackCounter_liftTrack, MDP.dist_eq_map_last,
    distTrack_eq_map, PMF.map_comp, PMF.map_comp]
  refine pmf_map_congr_support _ fun ρ hρ => ?_
  simp [M.len_eq_of_mem_support_historyDist d₀ σ hρ]

/-- History distribution in `M × [r]` under any strategy `τ` equals the pushforward of the
projected strategy `τ.projTrack r t` in `M`. -/
theorem MDP.historyDist_trackCounter_eq_projTrack (M : MDP Q A) (r : ℕ) [NeZero r]
    (d₀ : PMF Q) (t : Fin r) (τ : Strategy (Q × Fin r) A) (k : ℕ) :
    (M.trackCounter r).historyDist (distTrack d₀ t) τ k =
      (M.historyDist d₀ (τ.projTrack r t) k).map (History.liftTrack r t) := by
  induction k with
  | zero =>
    simp [MDP.historyDist_zero, distTrack_eq_map, PMF.map_comp, Function.comp_def,
      History.liftTrack]
  | succ k ih =>
    simp only [MDP.historyDist_succ, ih, PMF.bind_map, PMF.map_bind, Function.comp_def]
    refine pmf_bind_congr_support _ fun ρ _ => ?_
    simp only [Strategy.projTrack_apply]
    refine pmf_bind_congr_support _ fun a _ => ?_
    simp only [MDP.trackCounter_delta, History.last_liftTrack, PMF.map_comp, Function.comp_def]
    refine pmf_map_congr_support _ fun q' _ => ?_
    simp only [History.liftTrack, counterAfter_succ]

/-- State distribution in `M × [r]` under any strategy `τ` equals `distTrack` of the projected
strategy `τ.projTrack r t`. -/
theorem MDP.dist_trackCounter_eq_projTrack (M : MDP Q A) (r : ℕ) [NeZero r]
    (d₀ : PMF Q) (t : Fin r) (τ : Strategy (Q × Fin r) A) (k : ℕ) :
    (M.trackCounter r).dist (distTrack d₀ t) τ k =
      distTrack (M.dist d₀ (τ.projTrack r t) k) (counterAfter r t k) := by
  rw [MDP.dist_eq_map_last, M.historyDist_trackCounter_eq_projTrack, MDP.dist_eq_map_last,
    distTrack_eq_map, PMF.map_comp, PMF.map_comp]
  refine pmf_map_congr_support _ fun ρ hρ => ?_
  simp [M.len_eq_of_mem_support_historyDist d₀ _ hρ]

/-- Probability mass of `R × {0}` at step `k` in `M × [r]` when `t = k % r` equals `M_k^σ(R)`. -/
theorem MDP.probMass_trackCounter_zero (M : MDP Q A) (r : ℕ) [NeZero r]
    (d₀ : PMF Q) (σ : Strategy Q A) (R : Set Q) (k : ℕ) :
    probMass ((M.trackCounter r).dist (distTrack d₀ ⟨k % r, Nat.mod_lt _ (NeZero.pos r)⟩)
      σ.liftTrack k) (R ×ˢ {⟨0, NeZero.pos r⟩}) = probMass (M.dist d₀ σ k) R := by
  rw [M.dist_trackCounter_liftTrack, counterAfter_mod_eq_zero, distTrack_eq_map, probMass_map]
  congr 1
  ext q
  simp

end TrackCounter

/-! ### End-Components API -/

section EndComponents

variable {Q A : Type*}

/-- `stayActions` is monotone in the set `S`. -/
theorem MDP.stayActions_mono (M : MDP Q A) {S₁ S₂ : Set Q} (h : S₁ ⊆ S₂) (q : Q) :
    M.stayActions S₁ q ⊆ M.stayActions S₂ q := by
  intro a ha
  rw [M.mem_stayActions_iff] at ha ⊢
  exact ha.trans h

/-- `ecEdge` is monotone in the set `S`. -/
theorem MDP.ecEdge_mono (M : MDP Q A) {S₁ S₂ : Set Q} (h : S₁ ⊆ S₂) {u v : Q}
    (he : M.ecEdge S₁ u v) : M.ecEdge S₂ u v := by
  rw [M.ecEdge_iff] at he ⊢
  exact ⟨h he.1, h he.2.1, let ⟨a, ha, hv⟩ := he.2.2; ⟨a, M.stayActions_mono h u ha, hv⟩⟩

/-- The union of two intersecting end-components is an end-component. -/
theorem MDP.isEndComponent_union (M : MDP Q A) {S₁ S₂ : Set Q}
    (h₁ : M.IsEndComponent S₁) (h₂ : M.IsEndComponent S₂) (hinter : (S₁ ∩ S₂).Nonempty) :
    M.IsEndComponent (S₁ ∪ S₂) := by
  rw [M.isEndComponent_iff] at h₁ h₂ ⊢
  rw [M.isClosed_iff] at h₁ h₂ ⊢
  obtain ⟨w, hw₁, hw₂⟩ := hinter
  refine ⟨⟨w, Or.inl hw₁⟩, ?_, ?_⟩
  · intro q hq
    rcases hq with hq₁ | hq₂
    · obtain ⟨a, ha⟩ := h₁.2.1 q hq₁
      exact ⟨a, M.stayActions_mono Set.subset_union_left q ha⟩
    · obtain ⟨a, ha⟩ := h₂.2.1 q hq₂
      exact ⟨a, M.stayActions_mono Set.subset_union_right q ha⟩
  · intro u hu v hv
    have huw : Relation.ReflTransGen (M.ecEdge (S₁ ∪ S₂)) u w := by
      rcases hu with hu₁ | hu₂
      · exact Relation.ReflTransGen.mono (fun _ _ => M.ecEdge_mono Set.subset_union_left) _ _
          (h₁.2.2 u hu₁ w hw₁)
      · exact Relation.ReflTransGen.mono (fun _ _ => M.ecEdge_mono Set.subset_union_right) _ _
          (h₂.2.2 u hu₂ w hw₂)
    have hwv : Relation.ReflTransGen (M.ecEdge (S₁ ∪ S₂)) w v := by
      rcases hv with hv₁ | hv₂
      · exact Relation.ReflTransGen.mono (fun _ _ => M.ecEdge_mono Set.subset_union_left) _ _
          (h₁.2.2 w hw₁ v hv₁)
      · exact Relation.ReflTransGen.mono (fun _ _ => M.ecEdge_mono Set.subset_union_right) _ _
          (h₂.2.2 w hw₂ v hv₂)
    exact huw.trans hwv

/-- `q ∈ M.maxEndComponent q` whenever `q ∈ ℰ`. -/
theorem MDP.mem_maxEndComponent_self (M : MDP Q A) {q : Q} (hq : q ∈ M.endComponentUnion) :
    q ∈ M.maxEndComponent q := by
  rw [M.mem_endComponentUnion_iff] at hq
  rw [M.mem_maxEndComponent_iff]
  obtain ⟨S₀, hS₀, hqS₀⟩ := hq
  exact ⟨S₀, ⟨hS₀, hqS₀⟩, hqS₀⟩

/-- `M.maxEndComponent q ⊆ ℰ`. -/
theorem MDP.maxEndComponent_subset_endComponentUnion (M : MDP Q A) (q : Q) :
    M.maxEndComponent q ⊆ M.endComponentUnion := by
  intro u hu
  rw [M.mem_maxEndComponent_iff] at hu
  rw [M.mem_endComponentUnion_iff]
  rcases hu with ⟨S, ⟨hS, _⟩, huS⟩
  exact ⟨S, hS, huS⟩

/-- For any `q ∈ ℰ`, `M.maxEndComponent q` is an end-component containing `q`. -/
theorem MDP.isEndComponent_maxEndComponent (M : MDP Q A) {q : Q}
    (hq : q ∈ M.endComponentUnion) :
    M.IsEndComponent (M.maxEndComponent q) := by
  have hqM : q ∈ M.maxEndComponent q := M.mem_maxEndComponent_self hq
  rw [M.isEndComponent_iff, M.isClosed_iff]
  refine ⟨⟨q, hqM⟩, ?_, ?_⟩
  · intro u hu
    rw [M.mem_maxEndComponent_iff] at hu
    rcases hu with ⟨S, ⟨hS, hqS⟩, huS⟩
    have hsub : S ⊆ M.maxEndComponent q := fun x hx =>
      M.mem_maxEndComponent_iff.mpr ⟨S, ⟨hS, hqS⟩, hx⟩
    rw [M.isEndComponent_iff, M.isClosed_iff] at hS
    obtain ⟨a, ha⟩ := hS.2.1 u huS
    exact ⟨a, M.stayActions_mono hsub u ha⟩
  · intro u hu v hv
    rw [M.mem_maxEndComponent_iff] at hu hv
    rcases hu with ⟨Su, ⟨hSu, hqSu⟩, huSu⟩
    rcases hv with ⟨Sv, ⟨hSv, hqSv⟩, hvSv⟩
    have hsubu : Su ⊆ M.maxEndComponent q := fun x hx =>
      M.mem_maxEndComponent_iff.mpr ⟨Su, ⟨hSu, hqSu⟩, hx⟩
    have hsubv : Sv ⊆ M.maxEndComponent q := fun x hx =>
      M.mem_maxEndComponent_iff.mpr ⟨Sv, ⟨hSv, hqSv⟩, hx⟩
    rw [M.isEndComponent_iff] at hSu hSv
    have huq : Relation.ReflTransGen (M.ecEdge (M.maxEndComponent q)) u q :=
      Relation.ReflTransGen.mono (fun _ _ => M.ecEdge_mono hsubu) _ _ (hSu.2.2 u huSu q hqSu)
    have hqv : Relation.ReflTransGen (M.ecEdge (M.maxEndComponent q)) q v :=
      Relation.ReflTransGen.mono (fun _ _ => M.ecEdge_mono hsubv) _ _ (hSv.2.2 q hqSv v hvSv)
    exact huq.trans hqv

/-- Any two states in the same maximal end-component have equal maximal end-components. -/
theorem MDP.maxEndComponent_eq_of_mem (M : MDP Q A) {q u : Q}
    (hq : q ∈ M.endComponentUnion) (hu : u ∈ M.maxEndComponent q) :
    M.maxEndComponent u = M.maxEndComponent q := by
  have huE : u ∈ M.endComponentUnion := M.maxEndComponent_subset_endComponentUnion q hu
  have hMq := M.isEndComponent_maxEndComponent hq
  have hMu := M.isEndComponent_maxEndComponent huE
  ext x
  rw [M.mem_maxEndComponent_iff, M.mem_maxEndComponent_iff]
  constructor
  · intro hx
    have hxMu : x ∈ M.maxEndComponent u := M.mem_maxEndComponent_iff.mpr hx
    have hunion := M.isEndComponent_union hMq hMu ⟨u, hu, M.mem_maxEndComponent_self huE⟩
    exact ⟨M.maxEndComponent q ∪ M.maxEndComponent u,
      ⟨hunion, Or.inl (M.mem_maxEndComponent_self hq)⟩, Or.inr hxMu⟩
  · intro hx
    have hxMq : x ∈ M.maxEndComponent q := M.mem_maxEndComponent_iff.mpr hx
    exact ⟨M.maxEndComponent q, ⟨hMq, hu⟩, hxMq⟩

end EndComponents

end Papers.arxiv_2204_12814
