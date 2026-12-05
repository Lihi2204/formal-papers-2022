module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinglong Song, Jinbo Yang, "Strongly
   Continuous Domains", arXiv:2211.07163, https://arxiv.org/abs/2211.07163, DOI:
   https://doi.org/10.46298/entics.10312. Original paper copyright (c) 2022 Y. Song, J. Yang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07163.StrongLawson

/-!
# Separating Examples, Joint Non-Vacuity, and Errata Counterexamples

This module formalizes the concrete separating examples in Section 3 of Yinglong Song and Jinbo
Yang, *Strongly Continuous Domains* (`arXiv:2211.07163`), verifies joint satisfiability of the
paper's hypotheses on a non-hypercontinuous non-lattice complete semilattice, and provides
compiling counterexamples on intended-domain carriers for the three compiled-source statement
discrepancies recorded in `README.md#formalization-notes`:

1. **Flat domain (`Order.FlatNat`)**: proves `Order.FlatNat` is strongly continuous while failing
   hypercontinuity (`FlatNat.isStronglyContinuous_and_not_isHypercontinuous`), and verifies joint
   non-vacuity of all Section 3 and Section 4 hypotheses (`FlatNat.joint_nonvacuity`).
2. **Xu--Zhao poset (`XuZhaoPoset`)**: constructs the Xu--Zhao poset, characterizes its directed
   subsets and compact elements, proves it is a continuous directed-complete poset, and shows that
   $\omega_1 \not\ll_s \omega_1$, so `XuZhaoPoset` is not strongly continuous.
3. **Counterexamples for compiled-source statement discrepancies**:
   - Section 2 ($\upsilon(L) \subseteq \sigma^s(L)$): on `XuZhaoPoset`, $\emptyset \in \upsilon(L)$
     fails `IsStronglyScottOpen` (`XuZhaoPoset.not_upper_subset_stronglyScottOpen`).
   - Section 4 (`\label{pro-4.3}`(1) quantifier order): on `Order.FlatNat`, the strong-Scott open
     upper set $\{a_0, a_1\}$ lies inside no single cone $\Uparrow_s u$ with $u \in \{a_0, a_1\}$
     (`FlatNat.exists_open_upper_not_subset_single_strongWayBelowIoi`).
   - Section 4 (`\label{lem4.4}`, `\label{pro-4.6}`(1) inclusive prime/co-prime and closedness):
     on `WithStrongScott Bool`, $\bot$ is inclusively co-prime without being a filter or
     irreducible, and $\{\mathrm{true}\}$ is nonempty and irreducible yet not closed.

## Main declarations

- `Papers.arxiv_2211_07163.FlatNat.isStronglyContinuous`,
  `Papers.arxiv_2211_07163.instIsStronglyContinuousFlatNat`,
  `Papers.arxiv_2211_07163.FlatNat.isStronglyContinuous_and_not_isHypercontinuous`,
  `Papers.arxiv_2211_07163.FlatNat.joint_nonvacuity`,
  `Papers.arxiv_2211_07163.FlatNat.exists_open_upper_not_subset_single_strongWayBelowIoi`.
- `Papers.arxiv_2211_07163.XuZhaoPoset`,
  `Papers.arxiv_2211_07163.XuZhaoPoset.directedOn_iff`,
  `Papers.arxiv_2211_07163.XuZhaoPoset.directedOn_iff_subset_chainC_or_exists_max`,
  `Papers.arxiv_2211_07163.XuZhaoPoset.instIsDirectedComplete`,
  `Papers.arxiv_2211_07163.XuZhaoPoset.instIsContinuousPreorder`,
  `Papers.arxiv_2211_07163.XuZhaoPoset.not_isStronglyContinuous`,
  `Papers.arxiv_2211_07163.XuZhaoPoset.isContinuousPreorder_and_not_isStronglyContinuous`,
  `Papers.arxiv_2211_07163.XuZhaoPoset.not_upper_subset_stronglyScottOpen`.
- `Papers.arxiv_2211_07163.isStronglyContinuous_bool`,
  `Papers.arxiv_2211_07163.WithStrongScott.bot_opens_inclusive_coprime_not_filter`,
  `Papers.arxiv_2211_07163.WithStrongScott.bot_closeds_inclusive_coprime_not_irreducible`,
  `Papers.arxiv_2211_07163.WithStrongScott.singleton_true_not_isClosed_and_irreducible`.

## Source correspondence

Formalized from `Strongly_continuous_domains.tex`
(`arXiv:2211.07163`):

- Section 2, Proposition on $\upsilon(L) \subseteq \sigma^s(L)$ (lines 130--132, counterexample):
  `XuZhaoPoset.isOpen_upper_empty_and_not_isStronglyScottOpen`,
  `XuZhaoPoset.not_upper_subset_stronglyScottOpen`.
- Section 3, `\label{example3.10}` (lines 238--256): `FlatNat.strongWayBelow_elem_self`,
  `FlatNat.strongWayBelowIic_bot`, `FlatNat.strongWayBelowIic_elem`,
  `FlatNat.strongWayBelowIoi_bot`, `FlatNat.strongWayBelowIoi_elem`,
  `FlatNat.isStronglyScottOpen_singleton_elem`, `FlatNat.isStronglyContinuous`,
  `instIsStronglyContinuousFlatNat`, `FlatNat.isStronglyContinuous_and_not_isHypercontinuous`,
  `FlatNat.joint_nonvacuity`.
- Section 3, `\label{example3.12}` (lines 274--291): `XuZhaoPoset`,
  `XuZhaoPoset.directedOn_iff_subset_chainC_or_exists_max`,
  `XuZhaoPoset.instIsDirectedComplete`, `XuZhaoPoset.isCompactElement_of_ne_omega0`,
  `XuZhaoPoset.wayBelow_omega0_iff`, `XuZhaoPoset.instIsContinuousPreorder`,
  `XuZhaoPoset.not_strongWayBelow_omega_zero_self`,
  `XuZhaoPoset.not_isLUB_strongWayBelowIic_omega_zero`, `XuZhaoPoset.not_isStronglyContinuous`,
  `XuZhaoPoset.isContinuousPreorder_and_not_isStronglyContinuous`.
- Section 4, `\label{pro-4.3}`(1), and `\label{pro-4.6}`(1) (counterexamples):
  `FlatNat.exists_open_upper_not_subset_single_strongWayBelowIoi`, `isStronglyContinuous_bool`,
  `WithStrongScott.bot_opens_inclusive_coprime_not_filter`,
  `WithStrongScott.bot_closeds_inclusive_coprime_not_irreducible`,
  `WithStrongScott.singleton_true_not_isClosed_and_irreducible`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical context on the three compiled-source
discrepancies refuted in this module.
-/

public section

namespace Papers.arxiv_2211_07163

open Order Topology Set TopologicalSpace
open scoped Topology

/-! ### 1. The Flat Domain `Order.FlatNat` (Example 3.10 & Joint Non-Vacuity) -/

namespace FlatNat

open Order.FlatNat

private lemma bot_le_aux (x : Order.FlatNat) : bot ≤ x :=
  le_iff.mpr (Or.inl rfl)

private lemma le_bot_iff_aux {x : Order.FlatNat} : x ≤ bot ↔ x = bot :=
  ⟨fun h ↦ (le_iff.mp h).elim id id, fun h ↦ le_iff.mpr (Or.inl h)⟩

private lemma strongWayBelow_bot (x : Order.FlatNat) : StrongWayBelow bot x :=
  Order.FlatNat.bot_eq ▸ bot_strongWayBelow x

/-- Every nonzero element `elem n` in `Order.FlatNat` is strongly way-below itself. -/
theorem strongWayBelow_elem_self (n : ℕ) : StrongWayBelow (elem n) (elem n) := by
  rw [strongWayBelow_iff]
  intro D hDne hDdir a hsub
  by_cases hex : ∃ m : ℕ, elem m ∈ D
  · obtain ⟨m, hmD⟩ := hex
    refine ⟨elem m, hmD, fun y hy ↦ hsub ⟨mem_iInter₂.mpr fun d hdD ↦ ?_, hy.2⟩⟩
    obtain ⟨c, _, hmc, hdc⟩ := hDdir (elem m) hmD d hdD
    cases elem_le_iff.mp hmc
    exact hdc.trans hy.1
  · push Not at hex
    have hDbot : ∀ d ∈ D, d = bot := fun d hdD ↦ by
      cases d with
      | bot => rfl
      | elem m => exact absurd hdD (hex m)
    obtain ⟨d₀, hd₀⟩ := hDne
    refine ⟨d₀, hd₀, fun y hy ↦ hsub ⟨mem_iInter₂.mpr fun d hdD ↦ ?_, hy.2⟩⟩
    rw [hDbot d hdD]
    exact bot_le_aux y

/-- The strong way-below lower cone of `bot` in `Order.FlatNat` is `{bot}`. -/
@[simp]
theorem strongWayBelowIic_bot : strongWayBelowIic (bot : Order.FlatNat) = {bot} := by
  ext x
  rw [mem_strongWayBelowIic_iff, mem_singleton_iff]
  cases x with
  | bot => exact ⟨fun _ ↦ rfl, fun _ ↦ strongWayBelow_bot bot⟩
  | elem n => exact ⟨fun h ↦ absurd (le_bot_iff_aux.mp h.le) Order.FlatNat.noConfusion,
      fun h ↦ absurd h Order.FlatNat.noConfusion⟩

/-- The strong way-below lower cone of `elem n` in `Order.FlatNat` is `{bot, elem n}`. -/
@[simp]
theorem strongWayBelowIic_elem (n : ℕ) :
    strongWayBelowIic (elem n) = {bot, elem n} := by
  ext x
  rw [mem_strongWayBelowIic_iff, mem_insert_iff, mem_singleton_iff]
  cases x with
  | bot => exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ strongWayBelow_bot (elem n)⟩
  | elem m =>
    constructor
    · intro h
      exact Or.inr (elem_le_iff.mp h.le).symm
    · rintro (h | h)
      · exact absurd h Order.FlatNat.noConfusion
      · cases h
        exact strongWayBelow_elem_self n

/-- The strong way-below upper cone of `bot` in `Order.FlatNat` is `Set.univ`. -/
@[simp]
theorem strongWayBelowIoi_bot : strongWayBelowIoi (bot : Order.FlatNat) = univ := by
  ext x
  simp only [mem_strongWayBelowIoi_iff, mem_univ, iff_true]
  exact strongWayBelow_bot x

/-- The strong way-below upper cone of `elem n` in `Order.FlatNat` is `{elem n}`. -/
@[simp]
theorem strongWayBelowIoi_elem (n : ℕ) :
    strongWayBelowIoi (elem n) = {elem n} := by
  ext x
  rw [mem_strongWayBelowIoi_iff, mem_singleton_iff]
  refine ⟨fun h ↦ elem_le_iff.mp h.le, ?_⟩
  rintro rfl
  exact strongWayBelow_elem_self n

/-- Every nonzero singleton `{elem n}` in `Order.FlatNat` is strongly Scott open. -/
theorem isStronglyScottOpen_singleton_elem (n : ℕ) :
    IsStronglyScottOpen ({elem n} : Set Order.FlatNat) := by
  have heq : ({elem n} : Set Order.FlatNat) = Ici (elem n) := by
    ext x
    rw [mem_singleton_iff, mem_Ici, elem_le_iff]
  rw [heq, isStronglyScottOpen_iff]
  exact ⟨IsUpperSet.Ici (elem n), fun D hDne hDdir a hsub ↦
    (strongWayBelow_iff.mp (strongWayBelow_elem_self n)) hDne hDdir a hsub⟩

/-- `Order.FlatNat` is strongly continuous. -/
theorem isStronglyContinuous : IsStronglyContinuous Order.FlatNat := by
  rw [isStronglyContinuous_iff_strongWayBelow]
  intro x
  have hself : StrongWayBelow x x := by
    cases x with
    | bot => exact strongWayBelow_bot bot
    | elem n => exact strongWayBelow_elem_self n
  refine ⟨⟨x, mem_strongWayBelowIic_iff.mpr hself⟩, ?_,
    ⟨fun _ hy ↦ (mem_strongWayBelowIic_iff.mp hy).le,
      fun _ hb ↦ hb (mem_strongWayBelowIic_iff.mpr hself)⟩, ?_⟩
  · intro y₁ hy₁ y₂ hy₂
    exact ⟨x, mem_strongWayBelowIic_iff.mpr hself,
      (mem_strongWayBelowIic_iff.mp hy₁).le, (mem_strongWayBelowIic_iff.mp hy₂).le⟩
  · cases x with
    | bot =>
      rw [strongWayBelowIoi_bot]
      exact @isOpen_univ Order.FlatNat (strongScott Order.FlatNat)
    | elem n =>
      rw [strongWayBelowIoi_elem n]
      exact isOpen_strongScott_of_isStronglyScottOpen (isStronglyScottOpen_singleton_elem n)

end FlatNat

/-- Typeclass instance witnessing that `Order.FlatNat` is strongly continuous. -/
instance instIsStronglyContinuousFlatNat : IsStronglyContinuous Order.FlatNat :=
  FlatNat.isStronglyContinuous

namespace FlatNat

open Order.FlatNat

/-- `Order.FlatNat` is a strongly continuous domain that is not hypercontinuous, separating
`IsStronglyContinuous` from `Order.IsHypercontinuous`. -/
theorem isStronglyContinuous_and_not_isHypercontinuous :
    IsStronglyContinuous Order.FlatNat ∧ ¬ IsHypercontinuous Order.FlatNat :=
  ⟨isStronglyContinuous, not_isHypercontinuous⟩

/-- **Joint Non-Vacuity on `Order.FlatNat`**: `Order.FlatNat` is simultaneously nontrivial, lacks
upper bounds for `{elem 0, elem 1}` (hence is neither a complete lattice nor a join-semilattice),
is a strongly continuous complete semilattice that is not hypercontinuous, has a compact locally
compact sober strong Scott space, and has a compact Hausdorff strong Lawson space. -/
theorem joint_nonvacuity :
    Nontrivial Order.FlatNat ∧
      ¬ BddAbove ({elem 0, elem 1} : Set Order.FlatNat) ∧
      IsCompleteSemilattice Order.FlatNat ∧
      IsStronglyContinuous Order.FlatNat ∧
      ¬ IsHypercontinuous Order.FlatNat ∧
      CompactSpace (WithStrongScott Order.FlatNat) ∧
      LocallyCompactSpace (WithStrongScott Order.FlatNat) ∧
      QuasiSober (WithStrongScott Order.FlatNat) ∧
      T0Space (WithStrongScott Order.FlatNat) ∧
      CompactSpace (WithStrongLawson Order.FlatNat) ∧
      T2Space (WithStrongLawson Order.FlatNat) :=
  ⟨inferInstance, not_bddAbove_pair_elem, inferInstance, isStronglyContinuous,
    not_isHypercontinuous, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance⟩

/-- Counterexample showing that a strong Scott open upper set in a strongly continuous domain need
not lie inside a single strong way-below cone `strongWayBelowIoi u` with `u ∈ U`: in
`Order.FlatNat`, the set `{elem 0, elem 1}` is upper and strong Scott open, yet no single element
`u ∈ {elem 0, elem 1}` satisfies `{elem 0, elem 1} ⊆ strongWayBelowIoi u`. -/
theorem exists_open_upper_not_subset_single_strongWayBelowIoi :
    ∃ U : Set Order.FlatNat, IsUpperSet U ∧ IsOpen[strongScott Order.FlatNat] U ∧
      ¬ ∃ u ∈ U, ∀ x ∈ U, x ∈ strongWayBelowIoi u := by
  let U : Set Order.FlatNat := ({elem 0} : Set Order.FlatNat) ∪ {elem 1}
  refine ⟨U, ?_, ?_, ?_⟩
  · intro x y hxy hxU
    rcases hxU with rfl | rfl
    · exact Or.inl (elem_le_iff.mp hxy)
    · exact Or.inr (elem_le_iff.mp hxy)
  · exact @IsOpen.union Order.FlatNat _ _ (strongScott Order.FlatNat)
      (isOpen_strongScott_of_isStronglyScottOpen (isStronglyScottOpen_singleton_elem 0))
      (isOpen_strongScott_of_isStronglyScottOpen (isStronglyScottOpen_singleton_elem 1))
  · rintro ⟨u, huU, hsub⟩
    rcases huU with rfl | rfl
    · have h1 : elem 1 ∈ strongWayBelowIoi (elem 0) := hsub (elem 1) (Or.inr rfl)
      rw [strongWayBelowIoi_elem 0, mem_singleton_iff] at h1
      exact Nat.one_ne_zero (Order.FlatNat.elem.inj h1)
    · have h0 : elem 0 ∈ strongWayBelowIoi (elem 1) := hsub (elem 0) (Or.inl rfl)
      rw [strongWayBelowIoi_elem 1, mem_singleton_iff] at h0
      exact Nat.zero_ne_one (Order.FlatNat.elem.inj h0)

end FlatNat

/-! ### 2. The Xu--Zhao Poset (Example 3.12 & Erratum 1 Counterexample) -/

/-- The Xu--Zhao poset on `{a_1, a_2, ...} ∪ {omega0, b} ∪ {omega_1, omega_2, ...}` (with `a n`
representing $a_{n+1}$ and `omega n` representing $\omega_{n+1}$): an ascending chain `a n` with
least upper bound `omega0`, an isolated element `b`, and pairwise incomparable tops `omega n` above
both `b` and `a m` for `m ≤ n`. -/
inductive XuZhaoPoset : Type
  /-- Ascending chain elements $a_{n+1}$. -/
  | a : ℕ → XuZhaoPoset
  /-- Limit element $\omega_0 = \sup_n a_n$. -/
  | omega0 : XuZhaoPoset
  /-- Side element $b$ below all $\omega_n$ and incomparable with $a_m$ and $\omega_0$. -/
  | b : XuZhaoPoset
  /-- Maximal elements $\omega_{n+1}$ above $b$ and $a_m$ ($m \le n$). -/
  | omega : ℕ → XuZhaoPoset
  deriving DecidableEq

namespace XuZhaoPoset

/-- Boolean order predicate on `XuZhaoPoset`. -/
def leBool : XuZhaoPoset → XuZhaoPoset → Bool
  | a m, a n => decide (m ≤ n)
  | a _, omega0 => true
  | a m, omega n => decide (m ≤ n)
  | omega0, omega0 => true
  | b, b => true
  | b, omega _ => true
  | omega m, omega n => decide (m = n)
  | _, _ => false

/-- Partial-order structure on `XuZhaoPoset`. -/
instance instPartialOrder : PartialOrder XuZhaoPoset where
  le x y := leBool x y = true
  le_refl x := by cases x <;> simp [leBool]
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp only [leBool, decide_eq_true_eq] at hxy hyz ⊢
    all_goals first
      | exact Bool.noConfusion hxy
      | exact Bool.noConfusion hyz
      | exact Nat.le_trans hxy hyz
      | exact Eq.trans hxy hyz
      | exact hyz ▸ hxy
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp only [leBool, decide_eq_true_eq] at hxy hyx
    all_goals first
      | rfl
      | exact Bool.noConfusion hxy
      | exact Bool.noConfusion hyx
      | exact congrArg a (Nat.le_antisymm hxy hyx)
      | exact congrArg omega hxy

/-- `XuZhaoPoset` is nontrivial (`b ≠ omega0`). -/
instance instNontrivial : Nontrivial XuZhaoPoset :=
  ⟨⟨b, omega0, fun h ↦ XuZhaoPoset.noConfusion h⟩⟩

/-- Decidable inequality on `XuZhaoPoset`. -/
instance instDecidableLE : DecidableLE XuZhaoPoset :=
  fun x y ↦ decidable_of_iff (leBool x y = true) (by rfl)

@[simp] theorem a_le_a_iff {m n : ℕ} : a m ≤ a n ↔ m ≤ n := by
  change (leBool (a m) (a n) = true) ↔ m ≤ n; simp [leBool]
@[simp] theorem a_le_omega0 (m : ℕ) : a m ≤ omega0 := by change true = true; rfl
@[simp] theorem a_le_omega_iff {m n : ℕ} : a m ≤ omega n ↔ m ≤ n := by
  change (leBool (a m) (omega n) = true) ↔ m ≤ n; simp [leBool]
@[simp] theorem not_a_le_b (m : ℕ) : ¬ a m ≤ b := by change ¬ (false = true); decide
@[simp] theorem not_omega0_le_a (m : ℕ) : ¬ omega0 ≤ a m := by change ¬ (false = true); decide
@[simp] theorem not_omega0_le_b : ¬ omega0 ≤ b := by change ¬ (false = true); decide
@[simp] theorem not_omega0_le_omega (n : ℕ) : ¬ omega0 ≤ omega n := by
  change ¬ (false = true); decide
@[simp] theorem not_b_le_a (m : ℕ) : ¬ b ≤ a m := by change ¬ (false = true); decide
@[simp] theorem not_b_le_omega0 : ¬ b ≤ omega0 := by change ¬ (false = true); decide
@[simp] theorem b_le_omega (n : ℕ) : b ≤ omega n := by change true = true; rfl
@[simp] theorem not_omega_le_a (m n : ℕ) : ¬ omega m ≤ a n := by change ¬ (false = true); decide
@[simp] theorem not_omega_le_omega0 (m : ℕ) : ¬ omega m ≤ omega0 := by
  change ¬ (false = true); decide
@[simp] theorem not_omega_le_b (m : ℕ) : ¬ omega m ≤ b := by change ¬ (false = true); decide
@[simp] theorem omega_le_omega_iff {m n : ℕ} : omega m ≤ omega n ↔ m = n := by
  change (leBool (omega m) (omega n) = true) ↔ m = n; simp [leBool]

/-- The chain $C = \{a_1, a_2, \dots\} \cup \{\omega_0\}$ inside `XuZhaoPoset`. -/
def chainC : Set XuZhaoPoset :=
  range a ∪ {omega0}

/-- Definitional unfolding of `XuZhaoPoset.chainC`. -/
theorem chainC_def : chainC = range a ∪ {omega0} := by
  rfl

private lemma omega0_le_iff {x : XuZhaoPoset} : omega0 ≤ x ↔ x = omega0 := by
  cases x <;> simp

private lemma omega_le_iff {m : ℕ} {x : XuZhaoPoset} : omega m ≤ x ↔ x = omega m := by
  cases x <;> simp [eq_comm]

private lemma le_omega_iff {x : XuZhaoPoset} {n : ℕ} :
    x ≤ omega n ↔ (∃ m ≤ n, x = a m) ∨ x = b ∨ x = omega n := by
  cases x <;> simp [eq_comm]

private lemma isLUB_range_a : IsLUB (range a) omega0 := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rintro _ ⟨m, rfl⟩
    exact a_le_omega0 m
  · cases z with
    | a n => exact absurd (hz ⟨n + 1, rfl⟩) (by simp)
    | omega0 => exact le_rfl
    | b => exact absurd (hz ⟨0, rfl⟩) (by simp)
    | omega n => exact absurd (hz ⟨n + 1, rfl⟩) (by simp)

private lemma exists_max_of_subset_range_a_of_bdd {D : Set XuZhaoPoset} (hDne : D.Nonempty)
    (hDsub : D ⊆ range a) (n : ℕ) (hbdd : ∀ d ∈ D, d ≤ a n) :
    ∃ u ∈ D, ∀ d ∈ D, d ≤ u := by
  classical
  let S : Finset ℕ := (Finset.range (n + 1)).filter (fun k ↦ a k ∈ D)
  have hSne : S.Nonempty := by
    obtain ⟨d₀, hd₀⟩ := hDne
    obtain ⟨k₀, rfl⟩ := hDsub hd₀
    have hk₀ : k₀ ≤ n := a_le_a_iff.mp (hbdd (a k₀) hd₀)
    exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀), hd₀⟩⟩
  let m := S.max' hSne
  have hmS : m ∈ S := Finset.max'_mem S hSne
  refine ⟨a m, (Finset.mem_filter.mp hmS).2, fun d hd ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hDsub hd
  have hk : k ≤ n := a_le_a_iff.mp (hbdd (a k) hd)
  exact a_le_a_iff.mpr (Finset.le_max' S k
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hd⟩))

private lemma isLUB_of_subset_range_a_of_no_max {D : Set XuZhaoPoset} (hDne : D.Nonempty)
    (hDsub : D ⊆ range a) (hnomax : ¬ ∃ u ∈ D, ∀ d ∈ D, d ≤ u) :
    IsLUB D omega0 := by
  refine ⟨fun d hd ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := hDsub hd
    exact a_le_omega0 m
  · have hcofinal : ∀ n : ℕ, ∃ k : ℕ, n < k ∧ a k ∈ D := by
      intro n
      have hnot : ¬ ∀ d ∈ D, d ≤ a n := fun hall ↦
        hnomax (exists_max_of_subset_range_a_of_bdd hDne hDsub n hall)
      push Not at hnot
      obtain ⟨d, hdD, hnotle⟩ := hnot
      obtain ⟨k, rfl⟩ := hDsub hdD
      exact ⟨k, Nat.lt_of_not_ge (a_le_a_iff.not.mp hnotle), hdD⟩
    cases z with
    | a n =>
      obtain ⟨k, hnk, hkD⟩ := hcofinal n
      exact absurd (a_le_a_iff.mp (hz hkD)) (Nat.not_le_of_gt hnk)
    | omega0 => exact le_rfl
    | b =>
      obtain ⟨d, hdD⟩ := hDne
      obtain ⟨k, rfl⟩ := hDsub hdD
      exact absurd (hz hdD) (not_a_le_b k)
    | omega n =>
      obtain ⟨k, hnk, hkD⟩ := hcofinal n
      exact absurd (a_le_omega_iff.mp (hz hkD)) (Nat.not_le_of_gt hnk)

/-- A subset `D` of `XuZhaoPoset` is upward-directed if and only if either `D` has a greatest
element or `D` is contained in `Set.range XuZhaoPoset.a`. -/
theorem directedOn_iff (D : Set XuZhaoPoset) :
    DirectedOn (· ≤ ·) D ↔ (∃ u ∈ D, ∀ d ∈ D, d ≤ u) ∨ D ⊆ range a := by
  constructor
  · intro hdir
    by_cases hmax : ∃ u ∈ D, ∀ d ∈ D, d ≤ u
    · exact Or.inl hmax
    · right
      intro d hdD
      cases d with
      | a m => exact ⟨m, rfl⟩
      | omega0 =>
        exfalso
        refine hmax ⟨omega0, hdD, fun x hxD ↦ ?_⟩
        obtain ⟨c, _, hwc, hxc⟩ := hdir omega0 hdD x hxD
        cases omega0_le_iff.mp hwc
        exact hxc
      | b =>
        exfalso
        by_cases hex : ∃ n : ℕ, omega n ∈ D
        · obtain ⟨n, hnD⟩ := hex
          refine hmax ⟨omega n, hnD, fun x hxD ↦ ?_⟩
          obtain ⟨c, _, hnc, hxc⟩ := hdir (omega n) hnD x hxD
          cases omega_le_iff.mp hnc
          exact hxc
        · push Not at hex
          refine hmax ⟨b, hdD, fun x hxD ↦ ?_⟩
          obtain ⟨c, hcD, hbc, hxc⟩ := hdir b hdD x hxD
          cases c with
          | a m => exact absurd hbc (not_b_le_a m)
          | omega0 => exact absurd hbc not_b_le_omega0
          | b => exact hxc
          | omega n => exact absurd hcD (hex n)
      | omega n =>
        exfalso
        refine hmax ⟨omega n, hdD, fun x hxD ↦ ?_⟩
        obtain ⟨c, _, hnc, hxc⟩ := hdir (omega n) hdD x hxD
        cases omega_le_iff.mp hnc
        exact hxc
  · rintro (⟨u, huD, hu⟩ | hsub) x hx y hy
    · exact ⟨u, huD, hu x hx, hu y hy⟩
    · obtain ⟨m, rfl⟩ := hsub hx
      obtain ⟨n, rfl⟩ := hsub hy
      rcases le_total m n with hmn | hnm
      · exact ⟨a n, hy, a_le_a_iff.mpr hmn, le_rfl⟩
      · exact ⟨a m, hx, le_rfl, a_le_a_iff.mpr hnm⟩

/-- Equivalent characterization matching Example 3.12's statement: `D ⊆ XuZhaoPoset` is
upward-directed if and only if `D ⊆ chainC` or `D` has a greatest element. -/
theorem directedOn_iff_subset_chainC_or_exists_max (D : Set XuZhaoPoset) :
    DirectedOn (· ≤ ·) D ↔ D ⊆ chainC ∨ ∃ u ∈ D, ∀ d ∈ D, d ≤ u := by
  rw [directedOn_iff, chainC_def]
  constructor
  · rintro (hmax | hsub)
    · exact Or.inr hmax
    · exact Or.inl (hsub.trans subset_union_left)
  · rintro (hsub | hmax)
    · by_cases hw : omega0 ∈ D
      · refine Or.inl ⟨omega0, hw, fun d hd ↦ ?_⟩
        rcases hsub hd with ⟨m, rfl⟩ | rfl
        · exact a_le_omega0 m
        · exact le_rfl
      · refine Or.inr fun d hd ↦ ?_
        rcases hsub hd with ha | rfl
        · exact ha
        · exact absurd hd hw
    · exact Or.inl hmax

/-- `XuZhaoPoset` is directed-complete: every nonempty upward-directed subset has a least upper
bound. -/
instance instIsDirectedComplete : IsDirectedComplete XuZhaoPoset where
  exists_isLUB D hDne hDdir := by
    rcases (directedOn_iff D).mp hDdir with ⟨u, huD, hu⟩ | hsub
    · exact ⟨u, hu, fun _ hb ↦ hb huD⟩
    · by_cases hmax : ∃ u ∈ D, ∀ d ∈ D, d ≤ u
      · obtain ⟨u, huD, hu⟩ := hmax
        exact ⟨u, hu, fun _ hb ↦ hb huD⟩
      · exact ⟨omega0, isLUB_of_subset_range_a_of_no_max hDne hsub hmax⟩

/-- Every element of `XuZhaoPoset` other than `omega0` is compact (`IsCompactElement`). -/
theorem isCompactElement_of_ne_omega0 {x : XuZhaoPoset} (hx : x ≠ omega0) :
    IsCompactElement x := by
  intro D u hDne hDdir hDlub hxu
  rcases (directedOn_iff D).mp hDdir with ⟨m, hmD, hm⟩ | hsub
  · have hlub_m : IsLUB D m := ⟨hm, fun _ hb ↦ hb hmD⟩
    rw [hDlub.unique hlub_m] at hxu
    exact ⟨m, hmD, hxu⟩
  · by_cases hmax : ∃ m ∈ D, ∀ d ∈ D, d ≤ m
    · obtain ⟨m, hmD, hm⟩ := hmax
      have hlub_m : IsLUB D m := ⟨hm, fun _ hb ↦ hb hmD⟩
      rw [hDlub.unique hlub_m] at hxu
      exact ⟨m, hmD, hxu⟩
    · have hlub_w : IsLUB D omega0 := isLUB_of_subset_range_a_of_no_max hDne hsub hmax
      rw [hDlub.unique hlub_w] at hxu
      have hcofinal : ∀ n : ℕ, ∃ k : ℕ, n < k ∧ a k ∈ D := by
        intro n
        have hnot : ¬ ∀ d ∈ D, d ≤ a n := fun hall ↦
          hmax (exists_max_of_subset_range_a_of_bdd hDne hsub n hall)
        push Not at hnot
        obtain ⟨d, hdD, hnotle⟩ := hnot
        obtain ⟨k, rfl⟩ := hsub hdD
        exact ⟨k, Nat.lt_of_not_ge (a_le_a_iff.not.mp hnotle), hdD⟩
      cases x with
      | a m =>
        obtain ⟨k, hmk, hkD⟩ := hcofinal m
        exact ⟨a k, hkD, a_le_a_iff.mpr (Nat.le_of_lt hmk)⟩
      | omega0 => exact absurd rfl hx
      | b => exact absurd hxu not_b_le_omega0
      | omega m => exact absurd hxu (not_omega_le_omega0 m)

/-- An element `x : XuZhaoPoset` is way-below `omega0` if and only if `x = a n` for some `n : ℕ`. -/
theorem wayBelow_omega0_iff {x : XuZhaoPoset} : WayBelow x omega0 ↔ ∃ n : ℕ, x = a n := by
  constructor
  · intro h
    have hDne : (range a).Nonempty := ⟨a 0, 0, rfl⟩
    have hDdir : DirectedOn (· ≤ ·) (range a) :=
      (directedOn_iff (range a)).mpr (Or.inr Subset.rfl)
    obtain ⟨d, ⟨n, rfl⟩, hxd⟩ := (wayBelow_iff.mp h) omega0 hDne hDdir isLUB_range_a le_rfl
    cases x with
    | a m => exact ⟨m, rfl⟩
    | omega0 => exact absurd hxd (not_omega0_le_a n)
    | b => exact absurd hxd (not_b_le_a n)
    | omega m => exact absurd hxd (not_omega_le_a m n)
  · rintro ⟨n, rfl⟩
    exact (isCompactElement_of_ne_omega0 (fun h ↦ XuZhaoPoset.noConfusion h)).wayBelow_of_le
      (a_le_omega0 n)

/-- `XuZhaoPoset` is a continuous preorder. -/
instance instIsContinuousPreorder : IsContinuousPreorder XuZhaoPoset := by
  have hself : ∀ {x : XuZhaoPoset}, x ≠ omega0 → WayBelow x x :=
    fun hx ↦ (isCompactElement_of_ne_omega0 hx).wayBelow_of_le le_rfl
  refine ⟨fun x ↦ ?_, fun x y₁ hy₁ y₂ hy₂ ↦ ?_, fun x ↦ ?_⟩
  · cases x with
    | omega0 => exact ⟨a 0, wayBelow_omega0_iff.mpr ⟨0, rfl⟩⟩
    | a m => exact ⟨a m, hself (fun h ↦ XuZhaoPoset.noConfusion h)⟩
    | b => exact ⟨b, hself (fun h ↦ XuZhaoPoset.noConfusion h)⟩
    | omega m => exact ⟨omega m, hself (fun h ↦ XuZhaoPoset.noConfusion h)⟩
  · cases x with
    | omega0 =>
      obtain ⟨m, rfl⟩ := wayBelow_omega0_iff.mp hy₁
      obtain ⟨n, rfl⟩ := wayBelow_omega0_iff.mp hy₂
      exact ⟨a (max m n), wayBelow_omega0_iff.mpr ⟨max m n, rfl⟩,
        a_le_a_iff.mpr (le_max_left m n), a_le_a_iff.mpr (le_max_right m n)⟩
    | a m =>
      have hcomp := hself (x := a m) (fun h ↦ XuZhaoPoset.noConfusion h)
      exact ⟨a m, hcomp, hy₁.le_of_preorder, hy₂.le_of_preorder⟩
    | b =>
      have hcomp := hself (x := b) (fun h ↦ XuZhaoPoset.noConfusion h)
      exact ⟨b, hcomp, hy₁.le_of_preorder, hy₂.le_of_preorder⟩
    | omega m =>
      have hcomp := hself (x := omega m) (fun h ↦ XuZhaoPoset.noConfusion h)
      exact ⟨omega m, hcomp, hy₁.le_of_preorder, hy₂.le_of_preorder⟩
  · cases x with
    | omega0 =>
      have heq : {y : XuZhaoPoset | WayBelow y omega0} = range a := by
        ext y
        simp [wayBelow_omega0_iff, eq_comm]
      rw [heq]
      exact isLUB_range_a
    | a m =>
      have hcomp := hself (x := a m) (fun h ↦ XuZhaoPoset.noConfusion h)
      exact ⟨fun _ hy ↦ hy.le_of_preorder, fun _ hb ↦ hb hcomp⟩
    | b =>
      have hcomp := hself (x := b) (fun h ↦ XuZhaoPoset.noConfusion h)
      exact ⟨fun _ hy ↦ hy.le_of_preorder, fun _ hb ↦ hb hcomp⟩
    | omega m =>
      have hcomp := hself (x := omega m) (fun h ↦ XuZhaoPoset.noConfusion h)
      exact ⟨fun _ hy ↦ hy.le_of_preorder, fun _ hb ↦ hb hcomp⟩

/-- The intersection of the principal upper cones along `Set.range a` with `Set.Ici b` is empty
in `XuZhaoPoset`. -/
theorem biInter_Ici_range_a_inter_Ici_b :
    (⋂ d ∈ range a, Ici d) ∩ Ici b = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_iInter, mem_range, mem_Ici, forall_exists_index,
    forall_apply_eq_imp_iff, mem_empty_iff_false, iff_false, not_and]
  intro ha hb
  cases x with
  | a m => exact absurd hb (not_b_le_a m)
  | omega0 => exact absurd hb not_b_le_omega0
  | b => exact absurd (ha 0) (not_a_le_b 0)
  | omega n => exact absurd (a_le_omega_iff.mp (ha (n + 1))) (Nat.not_succ_le_self n)

/-- For every `n : ℕ`, the intersection `Set.Ici (a n) ∩ Set.Ici b` consists precisely of
`omega k` for `n ≤ k`. -/
theorem Ici_a_inter_Ici_b (n : ℕ) :
    Ici (a n) ∩ Ici b = {x : XuZhaoPoset | ∃ k : ℕ, n ≤ k ∧ x = omega k} := by
  ext x
  simp only [mem_inter_iff, mem_Ici, mem_ofPred_eq]
  cases x <;> simp

/-- In `XuZhaoPoset`, `omega 0` is not strongly way-below itself. -/
theorem not_strongWayBelow_omega_zero_self : ¬ StrongWayBelow (omega 0) (omega 0) := by
  intro h
  have hDne : (range a).Nonempty := ⟨a 0, 0, rfl⟩
  have hDdir : DirectedOn (· ≤ ·) (range a) :=
    (directedOn_iff (range a)).mpr (Or.inr Subset.rfl)
  have hsub : (⋂ d ∈ range a, Ici d) ∩ Ici b ⊆ Ici (omega 0) := by
    rw [biInter_Ici_range_a_inter_Ici_b]
    exact empty_subset _
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (strongWayBelow_iff.mp h) hDne hDdir b hsub
  have hmem : omega (n + 1) ∈ Ici (a n) ∩ Ici b :=
    ⟨a_le_omega_iff.mpr (Nat.le_succ n), b_le_omega (n + 1)⟩
  have hle : omega 0 ≤ omega (n + 1) := hn hmem
  exact Nat.succ_ne_zero n (omega_le_omega_iff.mp hle).symm

/-- In `XuZhaoPoset`, `omega 0` is not a least upper bound of `strongWayBelowIic (omega 0)`. -/
theorem not_isLUB_strongWayBelowIic_omega_zero :
    ¬ IsLUB (strongWayBelowIic (omega 0)) (omega 0) := by
  intro hlub
  have hsub : ∀ y ∈ strongWayBelowIic (omega 0), y ≤ omega 1 := by
    intro y hy
    have hy_le : y ≤ omega 0 := (mem_strongWayBelowIic_iff.mp hy).le
    rcases le_omega_iff.mp hy_le with ⟨m, hm, rfl⟩ | rfl | rfl
    · exact a_le_omega_iff.mpr (hm.trans (Nat.zero_le 1))
    · exact b_le_omega 1
    · exact absurd (mem_strongWayBelowIic_iff.mp hy) not_strongWayBelow_omega_zero_self
  have hle : omega 0 ≤ omega 1 := hlub.2 hsub
  exact Nat.zero_ne_one (omega_le_omega_iff.mp hle)

/-- `XuZhaoPoset` is not strongly continuous. -/
theorem not_isStronglyContinuous : ¬ IsStronglyContinuous XuZhaoPoset := by
  intro h
  exact not_isLUB_strongWayBelowIic_omega_zero
    (isStronglyContinuous_iff_strongWayBelow.mp h (omega 0)).2.2.1

/-- `XuZhaoPoset` is a continuous directed-complete poset that is not strongly continuous,
separating `Order.IsContinuousPreorder` from `IsStronglyContinuous`. -/
theorem isContinuousPreorder_and_not_isStronglyContinuous :
    IsContinuousPreorder XuZhaoPoset ∧ ¬ IsStronglyContinuous XuZhaoPoset :=
  ⟨instIsContinuousPreorder, not_isStronglyContinuous⟩

/-- On `XuZhaoPoset`, the empty set is upper-open yet fails to be strongly Scott open. -/
theorem isOpen_upper_empty_and_not_isStronglyScottOpen :
    IsOpen[upper XuZhaoPoset] (∅ : Set XuZhaoPoset) ∧
      ¬ IsStronglyScottOpen (∅ : Set XuZhaoPoset) := by
  refine ⟨@isOpen_empty XuZhaoPoset (upper XuZhaoPoset), fun h ↦ ?_⟩
  have hDne : (range a).Nonempty := ⟨a 0, 0, rfl⟩
  have hDdir : DirectedOn (· ≤ ·) (range a) :=
    (directedOn_iff (range a)).mpr (Or.inr Subset.rfl)
  have hsub : (⋂ d ∈ range a, Ici d) ∩ Ici b ⊆ (∅ : Set XuZhaoPoset) := by
    rw [biInter_Ici_range_a_inter_Ici_b]
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (isStronglyScottOpen_iff.mp h).2 hDne hDdir b hsub
  have hmem : omega n ∈ Ici (a n) ∩ Ici b := ⟨a_le_omega_iff.mpr le_rfl, b_le_omega n⟩
  exact hn hmem

/-- The upper topology on `XuZhaoPoset` is not a subset of the family of strongly Scott open sets
(witnessed by `∅`). -/
theorem not_upper_subset_stronglyScottOpen :
    ¬ (∀ U : Set XuZhaoPoset, IsOpen[upper XuZhaoPoset] U → IsStronglyScottOpen U) := by
  intro h
  have hempty := isOpen_upper_empty_and_not_isStronglyScottOpen
  exact hempty.2 (h ∅ hempty.1)

end XuZhaoPoset

/-! ### 3. Counterexamples for Inclusive Prime / Co-Prime and Irreducible Closed Conventions -/

/-- `Bool` is a strongly continuous complete lattice. -/
theorem isStronglyContinuous_bool : IsStronglyContinuous Bool :=
  isStronglyContinuous_of_isHypercontinuous isHypercontinuous_bool

namespace WithStrongScott

/-- In `TopologicalSpace.Opens (WithStrongScott Bool)`, the empty open set `⊥` satisfies the
inclusive co-prime condition `U = ⊥ ∨ SupPrime U`, yet its carrier `∅` is not a filter. -/
theorem bot_opens_inclusive_coprime_not_filter :
    ((⊥ : Opens (WithStrongScott Bool)) = ⊥ ∨
      SupPrime (⊥ : Opens (WithStrongScott Bool))) ∧
      ¬ IsPFilter ((⊥ : Opens (WithStrongScott Bool)) : Set (WithStrongScott Bool)) := by
  refine ⟨Or.inl rfl, fun hfilt ↦ ?_⟩
  obtain ⟨x, hx⟩ := hfilt.Nonempty
  exact hx

/-- In `TopologicalSpace.Closeds (WithStrongScott Bool)`, the empty closed set `⊥` satisfies the
inclusive co-prime condition `A = ⊥ ∨ SupPrime A`, its complement `⊤` satisfies the inclusive prime
condition `U = ⊤ ∨ InfPrime U`, and it vacuously satisfies the open-intersection property, yet `⊥`
is not irreducible. -/
theorem bot_closeds_inclusive_coprime_not_irreducible :
    let A : Closeds (WithStrongScott Bool) := ⊥
    (A = ⊥ ∨ SupPrime A) ∧
      (A.compl = ⊤ ∨ InfPrime A.compl) ∧
      (∀ U V : Set (WithStrongScott Bool), IsOpen U → IsOpen V →
        (U ∩ (A : Set (WithStrongScott Bool))).Nonempty →
        (V ∩ (A : Set (WithStrongScott Bool))).Nonempty →
        (U ∩ V ∩ (A : Set (WithStrongScott Bool))).Nonempty) ∧
      ¬ IsIrreducible (A : Set (WithStrongScott Bool)) := by
  refine ⟨Or.inl rfl, Or.inl ?_, fun U V _ _ hUA _ ↦ ?_, fun hIrr ↦ ?_⟩
  · ext x
    simp
  · obtain ⟨x, _, hx⟩ := hUA
    exact False.elim hx
  · obtain ⟨x, hx⟩ := hIrr.nonempty
    exact hx

/-- In `WithStrongScott Bool`, the singleton `{toStrongScott true}` is nonempty and irreducible
(hence satisfies the open-intersection property), yet is not closed. -/
theorem singleton_true_not_isClosed_and_irreducible :
    ({toStrongScott true} : Set (WithStrongScott Bool)).Nonempty ∧
      IsIrreducible ({toStrongScott true} : Set (WithStrongScott Bool)) ∧
      (∀ U V : Set (WithStrongScott Bool), IsOpen U → IsOpen V →
        (U ∩ {toStrongScott true}).Nonempty →
        (V ∩ {toStrongScott true}).Nonempty →
        (U ∩ V ∩ {toStrongScott true}).Nonempty) ∧
      ¬ IsClosed ({toStrongScott true} : Set (WithStrongScott Bool)) := by
  refine ⟨singleton_nonempty _, isIrreducible_singleton, fun U V _ _ hU hV ↦ ?_, fun hcl ↦ ?_⟩
  · obtain ⟨x, hxU, hx⟩ := hU
    obtain ⟨y, hyV, hy⟩ := hV
    rw [mem_singleton_iff] at hx hy
    subst hx hy
    exact ⟨toStrongScott true, ⟨hxU, hyV⟩, rfl⟩
  · have hmem : toStrongScott false ∈
        closure ({toStrongScott true} : Set (WithStrongScott Bool)) := by
      rw [IsStrongScott.closure_singleton, mem_Iic]
      exact toStrongScott_le_toStrongScott.mpr (Bool.false_le true)
    rw [hcl.closure_eq, mem_singleton_iff] at hmem
    exact Bool.false_ne_true (toStrongScott_inj.mp hmem)

end WithStrongScott

end Papers.arxiv_2211_07163
