module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/


public import Papers.arxiv_2210_08543.BernoulliPositivity

/-!
# Compiled Errata Disproofs and Ballot Counting on `Fin 2` (`arXiv:2210.08543`)

Lean 4 formalization of the two compiled errata disproofs in Section 2 and the two-element
ballot-counting / zero fair Bernoulli measure results in Section 3.2 of A. M. Vershik,
*One-dimensional central measures on numberings of ordered sets* (`arXiv:2210.08543v1`,
`main.tex`, lines 137, 167–169, and 187–188, before
`\end{document}`), under standard Lean axioms:

1. **Compiled errata disproofs (Section 2)**:
   - `IsStrictLatticeSeqZero`, `not_isStrictLatticeSeqZero_of_lt`, `IsStrictLatticeSeqPos`,
     `not_isStrictLatticeSeqPos_fin3`: disproving the literal strict inequality
     `prefixCount x n b < prefixCount x n a` (`main.tex`, line 137) at `n = 0` on any poset with
     a strict comparison `b < a`, and for all `n ≥ 1` on `Fin 3`.
   - `diamondEqualFreqs`, `isProbabilityVector_diamondEqualFreqs`,
     `agreesWithOrder_diamondEqualFreqs`, `not_injective_diamondEqualFreqs`,
     `diamondCentralMeasure`, `exists_ergodic_latticeCentral_not_injective_freqs`: an ergodic
     lattice-central probability measure on `Bool × Bool` whose empirical frequencies assign equal
     positive weight `1 / 5` to incomparable elements (`main.tex`, lines 167–169).
2. **Ballot counting and zero fair Bernoulli measure on `Fin 2` (Section 3.2)**:
   - `fairFin2Freqs`, `isProbabilityVector_fairFin2Freqs`, `card_latticePrefix_fin2_count`,
     `card_latticePrefix_fin2_even`, `bernoulliSeqMeasure_latticeSequences_fairFin2_eq_zero`:
     Pascal's-triangle ballot counts for two-element lattice prefixes and proof that the fair
     `(1 / 2, 1 / 2)` Bernoulli measure assigns zero mass to `latticeSequences (Fin 2)`
     (`main.tex`, lines 187–188).
-/
public section

noncomputable section

namespace Papers.arxiv_2210_08543

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Topology

/-! ### 1. Compiled errata disproofs (Section 2) -/

section ErrataDisproofs

/-- Literal strict lattice-sequence condition (`main.tex`, line 137) quantified over all `n : ℕ`,
including `n = 0`. -/
def IsStrictLatticeSeqZero {P : Type*} [PartialOrder P] (x : ℕ → P) : Prop :=
  ∀ ⦃a b : P⦄, b < a → ∀ n : ℕ, prefixCount x n b < prefixCount x n a

/-- Unfolding characterization of `IsStrictLatticeSeqZero`. -/
@[simp, grind =]
theorem isStrictLatticeSeqZero_iff {P : Type*} [PartialOrder P] (x : ℕ → P) :
    IsStrictLatticeSeqZero x ↔
      ∀ ⦃a b : P⦄, b < a → ∀ n : ℕ, prefixCount x n b < prefixCount x n a := Iff.rfl

/-- Whenever `P` has a strict comparison `b < a`, no sequence satisfies `IsStrictLatticeSeqZero`
because both prefix counts vanish at `n = 0`. -/
theorem not_isStrictLatticeSeqZero_of_lt {P : Type*} [PartialOrder P] {a b : P} (hba : b < a)
    (x : ℕ → P) : ¬ IsStrictLatticeSeqZero x := by
  intro hx
  have h0 := hx hba 0
  simp at h0

/-- Literal strict lattice-sequence condition (`main.tex`, line 137) restricted to `n ≥ 1`. -/
def IsStrictLatticeSeqPos {P : Type*} [PartialOrder P] (x : ℕ → P) : Prop :=
  ∀ ⦃a b : P⦄, b < a → ∀ n : ℕ, 1 ≤ n → prefixCount x n b < prefixCount x n a

/-- Unfolding characterization of `IsStrictLatticeSeqPos`. -/
@[simp, grind =]
theorem isStrictLatticeSeqPos_iff {P : Type*} [PartialOrder P] (x : ℕ → P) :
    IsStrictLatticeSeqPos x ↔
      ∀ ⦃a b : P⦄, b < a → ∀ n : ℕ, 1 ≤ n → prefixCount x n b < prefixCount x n a := Iff.rfl

/-- Even when restricted to `n ≥ 1`, no sequence in the 3-element chain `Fin 3` satisfies
`IsStrictLatticeSeqPos`, because at `n = 1` at most one element of `0 < 1 < 2` has positive
count. -/
theorem not_isStrictLatticeSeqPos_fin3 (x : ℕ → Fin 3) : ¬ IsStrictLatticeSeqPos x := by
  intro hx
  have h01 := hx (by decide : (0 : Fin 3) < 1) 1 le_rfl
  have h12 := hx (by decide : (1 : Fin 3) < 2) 1 le_rfl
  have hcnt : ∀ c : Fin 3, prefixCount x 1 c = if x 0 = c then 1 else 0 := fun c ↦ by simp
  rw [hcnt 0, hcnt 1] at h01
  rw [hcnt 1, hcnt 2] at h12
  rcases hx0 : x 0 with ⟨k, hk⟩
  interval_cases k <;> simp_all

/-- Order-compatible frequency vector on the diamond poset `Bool × Bool` assigning equal positive
mass `1 / 5` to the two incomparable elements `(false, true)` and `(true, false)`. -/
def diamondEqualFreqs : Bool × Bool → ℝ
  | (false, false) => 1 / 10
  | (false, true)  => 1 / 5
  | (true, false)  => 1 / 5
  | (true, true)   => 1 / 2

/-- Pointwise evaluation of `diamondEqualFreqs`. -/
@[simp]
theorem diamondEqualFreqs_apply (p : Bool × Bool) :
    diamondEqualFreqs p =
      match p with
      | (false, false) => 1 / 10
      | (false, true)  => 1 / 5
      | (true, false)  => 1 / 5
      | (true, true)   => 1 / 2 := by
  cases p with
  | mk b₁ b₂ => cases b₁ <;> cases b₂ <;> rfl

/-- `diamondEqualFreqs` is a probability vector on `Bool × Bool`. -/
theorem isProbabilityVector_diamondEqualFreqs : IsProbabilityVector diamondEqualFreqs := by
  rw [isProbabilityVector_iff]
  refine ⟨fun ⟨b₁, b₂⟩ ↦ ?_, ?_⟩
  · cases b₁ <;> cases b₂ <;> norm_num
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, diamondEqualFreqs_apply]
    norm_num

/-- `diamondEqualFreqs` strictly increases along every comparison `b < a` in `Bool × Bool`. -/
theorem agreesWithOrder_diamondEqualFreqs : AgreesWithOrder diamondEqualFreqs := by
  rw [agreesWithOrder_iff]
  intro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hba
  rw [Prod.lt_iff] at hba
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    first
    | exact absurd hba (by decide)
    | (simp only [diamondEqualFreqs_apply]; norm_num)

/-- `diamondEqualFreqs` is not injective because `(false, true)` and `(true, false)` share the
frequency `1 / 5`. -/
theorem not_injective_diamondEqualFreqs : ¬ Function.Injective diamondEqualFreqs := by
  intro hinj
  have h : diamondEqualFreqs (false, true) = diamondEqualFreqs (true, false) := by norm_num
  cases hinj h

/-- The conditioned Bernoulli central measure on `latticeSequences (Bool × Bool)` with empirical
frequencies `diamondEqualFreqs`. -/
def diamondCentralMeasure : Measure (ℕ → Bool × Bool) :=
  latticeBernoulliMeasure isProbabilityVector_diamondEqualFreqs

/-- Definitional unfolding of `diamondCentralMeasure`. -/
theorem diamondCentralMeasure_def :
    diamondCentralMeasure = latticeBernoulliMeasure isProbabilityVector_diamondEqualFreqs := by
  rfl

/-- `diamondCentralMeasure` is a probability measure. -/
instance instIsProbabilityMeasureDiamondCentralMeasure :
    IsProbabilityMeasure diamondCentralMeasure :=
  isProbabilityMeasure_latticeBernoulliMeasure
    isProbabilityVector_diamondEqualFreqs agreesWithOrder_diamondEqualFreqs

/-- `diamondCentralMeasure` is lattice-central on `Bool × Bool`. -/
theorem isLatticeCentral_diamondCentralMeasure :
    IsLatticeCentral (Bool × Bool) diamondCentralMeasure :=
  isLatticeCentral_latticeBernoulliMeasure
    isProbabilityVector_diamondEqualFreqs agreesWithOrder_diamondEqualFreqs

/-- `diamondCentralMeasure` is tail ergodic. -/
theorem isTailErgodic_diamondCentralMeasure : IsTailErgodic diamondCentralMeasure :=
  isTailErgodic_latticeBernoulliMeasure
    isProbabilityVector_diamondEqualFreqs agreesWithOrder_diamondEqualFreqs

/-- `diamondCentralMeasure` has almost-sure empirical frequencies `diamondEqualFreqs`. -/
theorem hasEmpiricalFreqs_diamondCentralMeasure :
    HasEmpiricalFreqs diamondCentralMeasure diamondEqualFreqs :=
  hasEmpiricalFreqs_latticeBernoulliMeasure
    isProbabilityVector_diamondEqualFreqs agreesWithOrder_diamondEqualFreqs

/-- Counterexample to the remark in `main.tex` (lines 167–169) that conditioned Bernoulli
measures with pairwise distinct frequencies exhaust the ergodic central measures: on the diamond
poset `Bool × Bool`, `diamondCentralMeasure` is an ergodic lattice-central probability measure
whose empirical frequencies are not injective. -/
theorem exists_ergodic_latticeCentral_not_injective_freqs :
    ∃ μ : Measure (ℕ → Bool × Bool),
      IsProbabilityMeasure μ ∧
        IsLatticeCentral (Bool × Bool) μ ∧
        IsTailErgodic μ ∧
        ∀ {Λ : Bool × Bool → ℝ} (hΛ : IsProbabilityVector Λ),
          μ = latticeBernoulliMeasure hΛ → ¬ Function.Injective Λ := by
  refine ⟨diamondCentralMeasure, inferInstance, isLatticeCentral_diamondCentralMeasure,
    isTailErgodic_diamondCentralMeasure, ?_⟩
  intro Λ hΛ hμ
  have hpos : 0 < bernoulliSeqMeasure hΛ (latticeSequences (Bool × Bool)) := by
    rw [pos_iff_ne_zero]
    intro hzero
    have huniv : diamondCentralMeasure Set.univ = 0 := by
      rw [hμ, latticeBernoulliMeasure_apply, Set.inter_univ, hzero]; simp
    exact one_ne_zero (measure_univ.symm.trans huniv)
  have hfreq1 := (hasEmpiricalFreqs_iff diamondCentralMeasure diamondEqualFreqs).mp
    hasEmpiricalFreqs_diamondCentralMeasure
  have hfreq2 : HasEmpiricalFreqs diamondCentralMeasure Λ := by
    rw [hμ, latticeBernoulliMeasure_def]
    exact hasEmpiricalFreqs_cond (hasEmpiricalFreqs_bernoulliSeqMeasure hΛ)
      measurableSet_latticeSequences hpos (measure_ne_top _ _)
  have hΛ_eq : Λ = diamondEqualFreqs := by
    funext p
    obtain ⟨x, hx1, hx2⟩ := (Filter.Eventually.and (hfreq1 p)
      ((hasEmpiricalFreqs_iff _ _).mp hfreq2 p)).exists
    exact tendsto_nhds_unique hx2 hx1
  rw [hΛ_eq]
  exact not_injective_diamondEqualFreqs

end ErrataDisproofs

/-! ### 2. Ballot counting on `Fin 2` and zero fair Bernoulli measure (Section 3.2) -/

section FairFin2ZeroMeasure

/-- The fair `(1 / 2, 1 / 2)` probability vector on `Fin 2`. -/
def fairFin2Freqs : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Pointwise evaluation of `fairFin2Freqs`. -/
@[simp]
theorem fairFin2Freqs_apply (a : Fin 2) : fairFin2Freqs a = 1 / 2 := by rfl

/-- `fairFin2Freqs` is a probability vector on `Fin 2`. -/
theorem isProbabilityVector_fairFin2Freqs : IsProbabilityVector fairFin2Freqs := by
  rw [isProbabilityVector_iff]
  refine ⟨fun _ ↦ by norm_num, ?_⟩
  simp only [Fin.sum_univ_two, fairFin2Freqs_apply]
  norm_num

/-- Any element of `Fin 2` distinct from `1` equals `0`. -/
theorem fin2_eq_zero_of_ne_one {a : Fin 2} (ha : a ≠ 1) : a = 0 := by
  fin_cases a
  · rfl
  · exact absurd rfl ha

private theorem fin_lt_filter_card {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m).card = m := by
  let emb : Fin m ↪ Fin n :=
    ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hm⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have heq : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m) = Finset.univ.map emb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Characterization of lattice prefixes in `Fin 2` via counts of `1`s in initial segments. -/
theorem isLatticePrefix_fin2_iff {n : ℕ} (w : Fin n → Fin 2) :
    IsLatticePrefix w ↔
      ∀ m ≤ n, m ≤ 2 * (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m ∧ w i = 1).card := by
  rw [isLatticePrefix_iff]
  have hsum : ∀ m ≤ n,
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m ∧ w i = 0).card +
        (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m ∧ w i = 1).card = m := by
    intro m hm
    have hunion :
        (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m ∧ w i = 0) ∪
          (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m ∧ w i = 1) =
        Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hi ↦ ?_⟩
      by_cases h1 : w i = 1
      · exact Or.inr ⟨hi, h1⟩
      · exact Or.inl ⟨hi, fin2_eq_zero_of_ne_one h1⟩
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m ∧ w i = 0)
        (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m ∧ w i = 1) := by
      rw [Finset.disjoint_filter]; intro i _ h0 h1; rw [h0.2] at h1; exact absurd h1.2 (by decide)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, fin_lt_filter_card hm]
  constructor
  · intro hw m hm
    have h01 := hw (by decide : (0 : Fin 2) < 1) m hm
    have hs := hsum m hm
    omega
  · intro hw a b hba m hm
    have hb0 : b = 0 := Fin.ext (by omega)
    have ha1 : a = 1 := Fin.ext (by omega)
    subst hb0 ha1
    have h1 := hw m hm
    have hs := hsum m hm
    omega

/-- Appending `b : Fin 2` to `v : Fin n → Fin 2` increments the `1`-count iff `b = 1`. -/
theorem count_one_prefixMultiset_snoc {n : ℕ} (v : Fin n → Fin 2) (b : Fin 2) :
    Multiset.count 1 (prefixMultiset (Fin.snoc v b : Fin (n + 1) → Fin 2)) =
      Multiset.count 1 (prefixMultiset v) + if b = 1 then 1 else 0 := by
  rw [count_prefixMultiset, count_prefixMultiset, Fin.univ_succAbove _ (Fin.last n),
    Finset.filter_cons]
  have hmap :
      ((Finset.univ.map (Fin.last n).succAboveEmb).filter
        fun i : Fin (n + 1) ↦ (Fin.snoc v b : Fin (n + 1) → Fin 2) i = 1).card =
      (Finset.univ.filter fun j : Fin n ↦ v j = 1).card := by
    have heq :
        ((Finset.univ.map (Fin.last n).succAboveEmb).filter
          fun i : Fin (n + 1) ↦ (Fin.snoc v b : Fin (n + 1) → Fin 2) i = 1) =
        (Finset.univ.filter fun j : Fin n ↦ v j = 1).map Fin.castSuccEmb := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
        Fin.succAboveEmb_apply, Fin.succAbove_last, Fin.coe_castSuccEmb]
      refine ⟨fun ⟨⟨j, hj⟩, hv⟩ ↦ ⟨j, by simpa [← hj, Fin.snoc_castSucc] using hv, hj⟩,
        fun ⟨j, hv, hj⟩ ↦ ⟨⟨j, hj⟩, by simpa [← hj, Fin.snoc_castSucc] using hv⟩⟩
    rw [heq, Finset.card_map]
  by_cases hb : b = 1
  · subst hb
    simp [hmap, Nat.add_comm]
  · simp [hb, hmap]

/-- Snoc characterization of lattice prefixes in `Fin 2`. -/
theorem isLatticePrefix_snoc_iff {n : ℕ} (v : Fin n → Fin 2) (b : Fin 2) :
    IsLatticePrefix (Fin.snoc v b : Fin (n + 1) → Fin 2) ↔
      IsLatticePrefix v ∧
        n + 1 ≤ 2 * Multiset.count 1 (prefixMultiset (Fin.snoc v b : Fin (n + 1) → Fin 2)) := by
  rw [isLatticePrefix_fin2_iff, isLatticePrefix_fin2_iff]
  have hprefix : ∀ m ≤ n,
      (Finset.univ.filter fun i : Fin (n + 1) ↦
          (i : ℕ) < m ∧ (Fin.snoc v b : Fin (n + 1) → Fin 2) i = 1).card =
        (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < m ∧ v j = 1).card := by
    intro m hm
    have heq :
        (Finset.univ.filter fun i : Fin (n + 1) ↦
          (i : ℕ) < m ∧ (Fin.snoc v b : Fin (n + 1) → Fin 2) i = 1) =
        (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < m ∧ v j = 1).map Fin.castSuccEmb := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.coe_castSuccEmb]
      refine ⟨fun ⟨him, hval⟩ ↦ ?_,
        fun ⟨j, ⟨hjm, hv⟩, hj⟩ ↦ hj ▸ ⟨hjm, by simpa [Fin.snoc_castSucc] using hv⟩⟩
      have hlt : (i : ℕ) < n := lt_of_lt_of_le him hm
      refine ⟨⟨i.1, hlt⟩, ⟨him, ?_⟩, Fin.ext rfl⟩
      have hval' : (Fin.snoc v b : Fin (n + 1) → Fin 2) (⟨i.1, hlt⟩ : Fin n).castSucc = 1 := hval
      rwa [Fin.snoc_castSucc] at hval'
    rw [heq, Finset.card_map]
  have hfull :
      (Finset.univ.filter fun i : Fin (n + 1) ↦
          (i : ℕ) < n + 1 ∧ (Fin.snoc v b : Fin (n + 1) → Fin 2) i = 1).card =
        Multiset.count 1 (prefixMultiset (Fin.snoc v b : Fin (n + 1) → Fin 2)) := by
    rw [count_prefixMultiset]
    congr 1
    ext i
    simp [Nat.le_of_lt_succ i.2]
  refine ⟨fun h ↦ ⟨fun m hm ↦ ?_, ?_⟩, fun ⟨hv, hlast⟩ m hm ↦ ?_⟩
  · rw [← hprefix m hm]; exact h m (Nat.le_succ_of_le hm)
  · rw [← hfull]; exact h (n + 1) le_rfl
  · rcases Nat.of_le_succ hm with hmn | rfl
    · rw [hprefix m hmn]; exact hv m hmn
    · rwa [hfull]

private def ballotFormula (n k : ℕ) : ℕ :=
  if n ≤ 2 * k then Nat.choose n k - Nat.choose n (k + 1) else 0

private theorem choose_succ_le_of_half : ∀ {n r : ℕ}, n < 2 * r + 1 →
    Nat.choose n (r + 1) ≤ Nat.choose n r
  | 0, _, _ => by simp
  | n + 1, 0, hr => by omega
  | n + 1, r + 1, hr => by
    rw [Nat.choose_succ_succ, Nat.choose_succ_succ]
    rcases eq_or_lt_of_le (show n + 1 ≤ 2 * (r + 1) by omega) with heq | hlt
    · have hn : n = 2 * r + 1 := by omega
      subst hn
      have hsym := Nat.choose_symm_half r
      have h2 := choose_succ_le_of_half (n := 2 * r + 1) (r := r + 1) (by omega)
      simp only [Nat.succ_eq_add_one] at *
      omega
    · have h1 := choose_succ_le_of_half (n := n) (r := r) (by omega)
      have h2 := choose_succ_le_of_half (n := n) (r := r + 1) (by omega)
      simp only [Nat.succ_eq_add_one] at *
      omega

private theorem ballotFormula_succ (n k : ℕ) :
    ballotFormula (n + 1) k =
      if n + 1 ≤ 2 * k then ballotFormula n k + (if 1 ≤ k then ballotFormula n (k - 1) else 0)
      else 0 := by
  by_cases hnk : n + 1 ≤ 2 * k
  · have hk1 : 1 ≤ k := by omega
    simp only [ballotFormula, hnk, ↓reduceIte, hk1, show n ≤ 2 * k by omega]
    have hk_eq : k = (k - 1) + 1 := by omega
    rcases lt_or_eq_of_le hnk with hlt | heq
    · simp only [show n ≤ 2 * (k - 1) by omega, ↓reduceIte]
      rw [hk_eq]
      set m := k - 1
      have hle1 : n.choose (m + 1) ≤ n.choose m :=
        choose_succ_le_of_half (n := n) (r := m) (by omega)
      have hle2 : n.choose (m + 2) ≤ n.choose (m + 1) :=
        choose_succ_le_of_half (n := n) (r := m + 1) (by omega)
      rw [Nat.choose_succ_succ n m, Nat.choose_succ_succ n (m + 1)]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at *
      rw [show m + 1 + 1 = m + 2 by omega] at *
      omega
    · simp only [show ¬ n ≤ 2 * (k - 1) by omega, ↓reduceIte, add_zero]
      rw [hk_eq]
      set m := k - 1
      have hn2 : n = 2 * m + 1 := by omega
      have hsym : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) :=
        (Nat.choose_symm_half m).symm
      have hle : (2 * m + 1).choose (m + 2) ≤ (2 * m + 1).choose (m + 1) :=
        choose_succ_le_of_half (n := 2 * m + 1) (r := m + 1) (by omega)
      rw [hn2, Nat.choose_succ_succ (2 * m + 1) m, Nat.choose_succ_succ (2 * m + 1) (m + 1)]
      simp only [Nat.succ_eq_add_one] at *
      omega
  · simp [ballotFormula, hnk]

/-- **Ballot counting theorem on `Fin 2`**: the number of lattice prefixes `w : Fin n → Fin 2`
containing `k` ones equals `Nat.choose n k - Nat.choose n (k + 1)` when `n ≤ 2 * k` and `0`
otherwise. -/
theorem card_latticePrefix_fin2_count (n k : ℕ) :
    let _ := Classical.decPred (@IsLatticePrefix (Fin 2) _ n)
    ((Finset.univ : Finset (Fin n → Fin 2)).filter
      fun w ↦ IsLatticePrefix w ∧ Multiset.count 1 (prefixMultiset w) = k).card =
      if n ≤ 2 * k then Nat.choose n k - Nat.choose n (k + 1) else 0 := by
  classical
  change ((Finset.univ : Finset (Fin n → Fin 2)).filter
    fun w ↦ IsLatticePrefix w ∧ Multiset.count 1 (prefixMultiset w) = k).card = ballotFormula n k
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have huniv : ((Finset.univ : Finset (Fin 0 → Fin 2)).filter
          fun w ↦ IsLatticePrefix w ∧ Multiset.count 1 (prefixMultiset w) = 0) = Finset.univ := by
        ext w; simp [isLatticePrefix_fin2_iff, prefixMultiset_def]
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; simp [ballotFormula]
    | succ k =>
      have hemp : ((Finset.univ : Finset (Fin 0 → Fin 2)).filter
          fun w ↦ IsLatticePrefix w ∧ Multiset.count 1 (prefixMultiset w) = k + 1) = ∅ := by
        ext w; simp [prefixMultiset_def]
      rw [hemp, Finset.card_empty]; simp [ballotFormula]
  | succ n ih =>
    rw [ballotFormula_succ]
    let e := (Fin.snocEquiv fun _ : Fin (n + 1) ↦ Fin 2).symm
    have hcard_prod :
        ((Finset.univ : Finset (Fin (n + 1) → Fin 2)).filter
          fun w ↦ IsLatticePrefix w ∧ Multiset.count 1 (prefixMultiset w) = k).card =
        ((Finset.univ : Finset (Fin 2 × (Fin n → Fin 2))).filter
          fun p ↦ IsLatticePrefix (Fin.snoc p.2 p.1 : Fin (n + 1) → Fin 2) ∧
            Multiset.count 1
              (prefixMultiset (Fin.snoc p.2 p.1 : Fin (n + 1) → Fin 2)) = k).card := by
      refine Finset.card_bij (fun w _ ↦ e w)
        (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hsnoc : (Fin.snoc (e w).2 (e w).1 : Fin (n + 1) → Fin 2) = w :=
            (Fin.snocEquiv _).apply_symm_apply w
          rw [hsnoc]; exact (Finset.mem_filter.mp hw).2⟩)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun p hp ↦ ⟨(Fin.snoc p.2 p.1 : Fin (n + 1) → Fin 2),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
          (Fin.snocEquiv fun _ : Fin (n + 1) ↦ Fin 2).symm_apply_apply p⟩)
    rw [hcard_prod]
    by_cases hnk : n + 1 ≤ 2 * k
    · simp only [hnk, ↓reduceIte]
      let f0 : (Fin n → Fin 2) ↪ Fin 2 × (Fin n → Fin 2) :=
        ⟨fun v ↦ ((0 : Fin 2), v), fun _ _ h ↦ (Prod.mk.inj h).2⟩
      let f1 : (Fin n → Fin 2) ↪ Fin 2 × (Fin n → Fin 2) :=
        ⟨fun v ↦ ((1 : Fin 2), v), fun _ _ h ↦ (Prod.mk.inj h).2⟩
      have hsplit :
          ((Finset.univ : Finset (Fin 2 × (Fin n → Fin 2))).filter
            fun p ↦ IsLatticePrefix (Fin.snoc p.2 p.1 : Fin (n + 1) → Fin 2) ∧
              Multiset.count 1
                (prefixMultiset (Fin.snoc p.2 p.1 : Fin (n + 1) → Fin 2)) = k) =
          (((Finset.univ : Finset (Fin n → Fin 2)).filter
              fun v ↦ IsLatticePrefix v ∧ Multiset.count 1 (prefixMultiset v) = k).map f0) ∪
          (if 1 ≤ k then
            ((Finset.univ : Finset (Fin n → Fin 2)).filter
              fun v ↦ IsLatticePrefix v ∧ Multiset.count 1 (prefixMultiset v) = k - 1).map f1
          else ∅) := by
        ext ⟨b, v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          isLatticePrefix_snoc_iff, count_one_prefixMultiset_snoc]
        by_cases hb : b = 1
        · subst hb
          have hk1 : 1 ≤ k := by omega
          simp only [↓reduceIte, hk1, Finset.mem_map]
          refine ⟨fun ⟨⟨hv, _⟩, hcnt⟩ ↦
            Or.inr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, by omega⟩, rfl⟩, ?_⟩
          rintro (⟨v', _, heq⟩ | ⟨v', hv', heq⟩)
          · exact absurd (Prod.mk.inj heq).1 (by decide)
          · obtain ⟨hv, hcnt⟩ := (Finset.mem_filter.mp hv').2
            rcases Prod.mk.inj heq with ⟨_, rfl⟩
            exact ⟨⟨hv, by omega⟩, by omega⟩
        · have hb0 : b = 0 := fin2_eq_zero_of_ne_one hb
          subst hb0
          simp only [zero_ne_one, ↓reduceIte, add_zero, Finset.mem_map]
          split_ifs with hk1
          · simp only [Finset.mem_map]
            refine ⟨fun ⟨⟨hv, _⟩, hcnt⟩ ↦
              Or.inl ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hcnt⟩, rfl⟩, ?_⟩
            rintro (⟨v', hv', heq⟩ | ⟨v', _, heq⟩)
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
          (((Finset.univ : Finset (Fin n → Fin 2)).filter
              fun v ↦ IsLatticePrefix v ∧ Multiset.count 1 (prefixMultiset v) = k).map f0)
          (if 1 ≤ k then
            ((Finset.univ : Finset (Fin n → Fin 2)).filter
              fun v ↦ IsLatticePrefix v ∧ Multiset.count 1 (prefixMultiset v) = k - 1).map f1
          else ∅) := by
        split_ifs
        · rw [Finset.disjoint_left]; rintro ⟨b, v⟩ h1 h2
          rcases Finset.mem_map.mp h1 with ⟨_, _, h0⟩
          rcases Finset.mem_map.mp h2 with ⟨_, _, h1'⟩
          exact absurd ((Prod.mk.inj (h0.trans h1'.symm)).1) (by decide)
        · exact Finset.disjoint_empty_right _
      rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, ih k]
      split_ifs with hk1
      · rw [Finset.card_map, ih (k - 1)]
      · simp
    · simp only [hnk, ↓reduceIte]
      have hemp : ((Finset.univ : Finset (Fin 2 × (Fin n → Fin 2))).filter
          fun p ↦ IsLatticePrefix (Fin.snoc p.2 p.1 : Fin (n + 1) → Fin 2) ∧
            Multiset.count 1
              (prefixMultiset (Fin.snoc p.2 p.1 : Fin (n + 1) → Fin 2)) = k) = ∅ := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isLatticePrefix_snoc_iff,
          Finset.notMem_empty, iff_false, not_and]
        exact fun ⟨_, hle⟩ hcnt ↦ by omega
      rw [hemp, Finset.card_empty]

private theorem choose_add_le_choose_half (m : ℕ) : ∀ d : ℕ,
    Nat.choose (2 * m) (m + d) ≤ Nat.choose (2 * m) m
  | 0 => le_rfl
  | d + 1 =>
    (choose_succ_le_of_half (n := 2 * m) (r := m + d) (by omega)).trans
      (choose_add_le_choose_half m d)

private theorem sum_Icc_choose_sub (m d : ℕ) :
    ∑ k ∈ Finset.Icc m (m + d), (Nat.choose (2 * m) k - Nat.choose (2 * m) (k + 1)) =
      Nat.choose (2 * m) m - Nat.choose (2 * m) (m + d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_Icc_succ_top (by omega), ih]
    have hle0 : (2 * m).choose (m + d + 1) ≤ (2 * m).choose m :=
      choose_add_le_choose_half m (d + 1)
    have hle2 : (2 * m).choose (m + d + 2) ≤ (2 * m).choose (m + d + 1) :=
      choose_succ_le_of_half (n := 2 * m) (r := m + d + 1) (by omega)
    change ((2 * m).choose m - (2 * m).choose (m + d + 1)) +
        ((2 * m).choose (m + d + 1) - (2 * m).choose (m + d + 2)) =
      (2 * m).choose m - (2 * m).choose (m + d + 2)
    omega

/-- Total number of lattice prefixes of even length `2 * m` in `Fin 2` equals the central
binomial coefficient `Nat.choose (2 * m) m`. -/
theorem card_latticePrefix_fin2_even (m : ℕ) :
    let _ := Classical.decPred (@IsLatticePrefix (Fin 2) _ (2 * m))
    ((Finset.univ : Finset (Fin (2 * m) → Fin 2)).filter fun w ↦ IsLatticePrefix w).card =
      Nat.choose (2 * m) m := by
  classical
  have hpart :
      ((Finset.univ : Finset (Fin (2 * m) → Fin 2)).filter fun w ↦ IsLatticePrefix w).card =
        ∑ k ∈ Finset.Icc m (2 * m),
          ((Finset.univ : Finset (Fin (2 * m) → Fin 2)).filter
            fun w ↦ IsLatticePrefix w ∧ Multiset.count 1 (prefixMultiset w) = k).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
      refine ⟨fun hw ↦ ⟨Multiset.count 1 (prefixMultiset w), ⟨?_, ?_⟩, hw, rfl⟩,
        fun ⟨_, _, hw, _⟩ ↦ hw⟩
      · have hle := (isLatticePrefix_fin2_iff w).mp hw (2 * m) le_rfl
        rw [count_prefixMultiset]
        have hfilt : (Finset.univ.filter fun i : Fin (2 * m) ↦ (i : ℕ) < 2 * m ∧ w i = 1) =
            Finset.univ.filter fun i : Fin (2 * m) ↦ w i = 1 := by ext i; simp
        rw [hfilt] at hle; omega
      · rw [count_prefixMultiset]; exact (Finset.card_filter_le _ _).trans_eq (by simp)
    · intro k₁ _ k₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_filter]; intro w _ h1 h2
      exact hne (h1.2.symm.trans h2.2)
  change ((Finset.univ : Finset (Fin (2 * m) → Fin 2)).filter fun w ↦ IsLatticePrefix w).card = _
  rw [hpart]
  have hsum :
      ∑ k ∈ Finset.Icc m (2 * m),
        ((Finset.univ : Finset (Fin (2 * m) → Fin 2)).filter
          fun w ↦ IsLatticePrefix w ∧ Multiset.count 1 (prefixMultiset w) = k).card =
      ∑ k ∈ Finset.Icc m (m + m),
        (Nat.choose (2 * m) k - Nat.choose (2 * m) (k + 1)) := by
    rw [← two_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hmk : m ≤ k := (Finset.mem_Icc.mp hk).1
    rw [card_latticePrefix_fin2_count]
    simp [show 2 * m ≤ 2 * k by omega]
  rw [hsum, sum_Icc_choose_sub, Nat.choose_eq_zero_of_lt (show 2 * m < m + m + 1 by omega),
    Nat.sub_zero]

private theorem centralBinom_div_four_pow_sq_mul_le (m : ℕ) :
    ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) ^ 2 * (2 * (m : ℝ) + 1) ≤ 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hrec_nat :
        Nat.choose (2 * (m + 1)) (m + 1) * (m + 1) =
          Nat.choose (2 * m) m * (2 * (2 * m + 1)) := by
      have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m :=
        Nat.choose_symm_half m
      have h2 := (Nat.add_one_mul_choose_eq (2 * m) m).symm
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ (2 * m + 1) m,
        hsym, ← two_mul]
      calc 2 * Nat.choose (2 * m + 1) m * (m + 1)
          = 2 * (Nat.choose (2 * m + 1) (m + 1) * (m + 1)) := by rw [hsym]; ring
        _ = 2 * ((2 * m + 1) * Nat.choose (2 * m) m) := by rw [h2]
        _ = Nat.choose (2 * m) m * (2 * (2 * m + 1)) := by ring
    have hrec_real :
        (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) =
          ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
            ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) := by
      have hcast : ((Nat.choose (2 * (m + 1)) (m + 1) * (m + 1) : ℕ) : ℝ) =
          ((Nat.choose (2 * m) m * (2 * (2 * m + 1)) : ℕ) : ℝ) := congrArg Nat.cast hrec_nat
      push_cast at hcast
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
      rw [pow_succ]; field_simp; linarith
    rw [hrec_real]
    have hquad : ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (2 * ((m : ℝ) + 1) + 1) ≤
        2 * (m : ℝ) + 1 := by
      have hm2 : (2 * (m : ℝ) + 2) ^ 2 > 0 := by positivity
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hm2]; nlinarith
    have hstep : (((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
        ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m)) ^ 2 * (2 * ((m : ℝ) + 1) + 1) ≤ 1 := by
      calc (((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
            ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m)) ^ 2 * (2 * ((m : ℝ) + 1) + 1)
          = ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) ^ 2 *
              (((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (2 * ((m : ℝ) + 1) + 1)) := by ring
        _ ≤ ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) ^ 2 * (2 * (m : ℝ) + 1) := by gcongr
        _ ≤ 1 := ih
    simpa [Nat.cast_add, Nat.cast_one] using hstep

/-- **Section 3.2 (`main.tex`, lines 187–188)**: at the fair frequency vector `(1 / 2, 1 / 2)` on
`Fin 2`, the i.i.d. Bernoulli sequence measure assigns measure `0` to `latticeSequences (Fin 2)`. -/
theorem bernoulliSeqMeasure_latticeSequences_fairFin2_eq_zero :
    bernoulliSeqMeasure isProbabilityVector_fairFin2Freqs (latticeSequences (Fin 2)) = 0 := by
  classical
  let μ₀ := bernoulliSeqMeasure isProbabilityVector_fairFin2Freqs
  have hbound : ∀ m : ℕ,
      μ₀ (latticeSequences (Fin 2)) ≤
        ENNReal.ofReal ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) := by
    intro m
    let S : Finset (Fin (2 * m) → Fin 2) :=
      (Finset.univ : Finset (Fin (2 * m) → Fin 2)).filter IsLatticePrefix
    have hsub : latticeSequences (Fin 2) ⊆ ⋃ w ∈ S, prefixCyl w := by
      intro x hx
      rw [Set.mem_iUnion₂]
      refine ⟨fun i : Fin (2 * m) ↦ x i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        mem_prefixCyl.mpr fun _ ↦ rfl⟩
      have heq : prependPrefix (fun i : Fin (2 * m) ↦ x i) (shiftTail (2 * m) x) = x :=
        prependPrefix_shiftTail_eq (mem_prefixCyl.mpr fun _ ↦ rfl)
      exact isLatticePrefix_of_prependPrefix_mem_latticeSequences (heq ▸ hx)
    calc μ₀ (latticeSequences (Fin 2))
      _ ≤ μ₀ (⋃ w ∈ S, prefixCyl w) := measure_mono hsub
      _ ≤ ∑ w ∈ S, μ₀ (prefixCyl w) := measure_biUnion_finset_le S _
      _ = ∑ _w ∈ S, ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * m)) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [bernoulliSeqMeasure_prefixCyl]; simp [fairFin2Freqs_apply, ENNReal.inv_pow]
      _ = ENNReal.ofReal ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) := by
          rw [Finset.sum_const, nsmul_eq_mul,
            show S.card = Nat.choose (2 * m) m from card_latticePrefix_fin2_even m,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          have h4 : (1 / 2 : ℝ) ^ (2 * m) = 1 / (4 : ℝ) ^ m := by
            calc (1 / 2 : ℝ) ^ (2 * m) = ((1 / 2 : ℝ) ^ 2) ^ m := pow_mul _ 2 m
              _ = (1 / 4 : ℝ) ^ m := by norm_num
              _ = 1 / (4 : ℝ) ^ m := one_div_pow 4 m
          rw [h4, mul_one_div]
  have hreal : (μ₀ (latticeSequences (Fin 2))).toReal = 0 := by
    by_contra hne
    have hpos : 0 < (μ₀ (latticeSequences (Fin 2))).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (μ₀ (latticeSequences (Fin 2))).toReal ^ 2)
    have hle_m : (μ₀ (latticeSequences (Fin 2))).toReal ≤
        (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound m)
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    have hsq : (μ₀ (latticeSequences (Fin 2))).toReal ^ 2 * (2 * (m : ℝ) + 1) ≤ 1 := by
      calc (μ₀ (latticeSequences (Fin 2))).toReal ^ 2 * (2 * (m : ℝ) + 1)
          ≤ ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) ^ 2 * (2 * (m : ℝ) + 1) := by gcongr
        _ ≤ 1 := centralBinom_div_four_pow_sq_mul_le m
    have hgt : 1 < (μ₀ (latticeSequences (Fin 2))).toReal ^ 2 * (2 * (m : ℝ) + 1) := by
      have hdiv : 1 / (μ₀ (latticeSequences (Fin 2))).toReal ^ 2 < (m : ℝ) := hm
      rw [div_lt_iff₀ (by positivity)] at hdiv; nlinarith
    linarith
  exact (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right (measure_ne_top _ _)

end FairFin2ZeroMeasure

end Papers.arxiv_2210_08543
