module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Euchner, Christian Senger, "PERIDOT
   Codes: Replacing Identifiers, Sequence Numbers and Nonces with Permutations",
   arXiv:2204.00301 (v1), https://arxiv.org/abs/2204.00301. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# PERIDOT Codes: Core Definitions and Follower-Set Characterization

Foundational definitions and basic structural properties for PERIDOT permutation codes over the
cyclic code-number alphabet `ZMod q` (`arXiv:2204.00301v1`, Sections I–III).

## Main declarations

- `Papers.arxiv_2204_00301.followerSet`: the `l`-follower set `Ω_l^σ(u)` of an element `u`
  under a permutation `σ` of `ZMod q`.
- `Papers.arxiv_2204_00301.IsProperSet`: predicate that a finite set `P` of cyclic permutations
  of `ZMod q` is `(q, l)`-proper.
- `Papers.arxiv_2204_00301.IsSameStepProperSet`: literal single-`β` variant of Definition 1,
  retained to document the quantifier-order discrepancy in `README.md#formalization-notes`.
- `Papers.arxiv_2204_00301.IsQuasiperfect` and `Papers.arxiv_2204_00301.IsPerfect`: optimality
  predicates comparing `P.card` to `⌊(q - 1) / l⌋`.
- `Papers.arxiv_2204_00301.arithPerm`, `Papers.arxiv_2204_00301.incPerm`,
  `Papers.arxiv_2204_00301.decPerm`: modular arithmetic progression permutations `ω_Δ`, `σ_inc`,
  and `σ_dec`.
- `Papers.arxiv_2204_00301.isProperSet_iff_pairwiseDisjoint_followerSet`: equivalence between
  `(q, l)`-properness and pairwise disjointness of `l`-follower sets.

## Source correspondence

- `arXiv:2204.00301v1`, Section I: cyclic permutations on `Z_q`, Example 1, Example 2.
- `arXiv:2204.00301v1`, Section II: Definition 1, Definition 2 (`l`-follower sets), Equation (1),
  and quasiperfect/perfect definitions.
- `arXiv:2204.00301v1`, Section III: Equation (4).
-/

public section

namespace Papers.arxiv_2204_00301

/-- The `l`-follower set `Ω_l^σ(u) = { σ^β(u) | 1 ≤ β ≤ l }` of `u : ZMod q` under a permutation
`σ : Equiv.Perm (ZMod q)`. -/
@[expose] def followerSet {q : ℕ} (l : ℕ) (σ : Equiv.Perm (ZMod q)) (u : ZMod q) :
    Finset (ZMod q) :=
  (Finset.Icc 1 l).image (fun β ↦ (σ ^ β) u)

theorem followerSet_def {q : ℕ} (l : ℕ) (σ : Equiv.Perm (ZMod q)) (u : ZMod q) :
    followerSet l σ u = (Finset.Icc 1 l).image (fun β ↦ (σ ^ β) u) :=
  rfl

@[simp]
theorem mem_followerSet {q : ℕ} {l : ℕ} {σ : Equiv.Perm (ZMod q)} {u v : ZMod q} :
    v ∈ followerSet l σ u ↔ ∃ β, 1 ≤ β ∧ β ≤ l ∧ (σ ^ β) u = v := by
  simp [followerSet, and_assoc]

@[simp]
theorem followerSet_zero {q : ℕ} (σ : Equiv.Perm (ZMod q)) (u : ZMod q) :
    followerSet 0 σ u = ∅ := by
  simp [followerSet]

/-- A finite set `P` of permutations of `ZMod q` is a `(q, l)`-proper set (`l < q`) if every
`σ ∈ P` is a single cycle with full orbit `ZMod q` and every ordered pair `(u, v)` is realized
as `v = σ^β(u)` with `1 ≤ β ≤ l` by at most one `σ ∈ P`. -/
def IsProperSet (q l : ℕ) (P : Finset (Equiv.Perm (ZMod q))) : Prop :=
  l < q ∧ (∀ σ ∈ P, σ.IsCycleOn Set.univ) ∧
    ∀ u v : ZMod q, ∀ σ ∈ P, ∀ π ∈ P,
      (∃ β, 1 ≤ β ∧ β ≤ l ∧ (σ ^ β) u = v) →
      (∃ β, 1 ≤ β ∧ β ≤ l ∧ (π ^ β) u = v) → σ = π

theorem isProperSet_def (q l : ℕ) (P : Finset (Equiv.Perm (ZMod q))) :
    IsProperSet q l P ↔
      l < q ∧ (∀ σ ∈ P, σ.IsCycleOn Set.univ) ∧
        ∀ u v : ZMod q, ∀ σ ∈ P, ∀ π ∈ P,
          (∃ β, 1 ≤ β ∧ β ≤ l ∧ (σ ^ β) u = v) →
          (∃ β, 1 ≤ β ∧ β ≤ l ∧ (π ^ β) u = v) → σ = π :=
  Iff.rfl

/-- Literal single-step-count variant of Definition 1 where `β` is fixed across `σ, π ∈ P`. -/
def IsSameStepProperSet (q l : ℕ) (P : Finset (Equiv.Perm (ZMod q))) : Prop :=
  l < q ∧ (∀ σ ∈ P, σ.IsCycleOn Set.univ) ∧
    ∀ u v : ZMod q, ∀ β : ℕ, 1 ≤ β → β ≤ l →
      ∀ σ ∈ P, ∀ π ∈ P, (σ ^ β) u = v → (π ^ β) u = v → σ = π

theorem isSameStepProperSet_def (q l : ℕ) (P : Finset (Equiv.Perm (ZMod q))) :
    IsSameStepProperSet q l P ↔
      l < q ∧ (∀ σ ∈ P, σ.IsCycleOn Set.univ) ∧
        ∀ u v : ZMod q, ∀ β : ℕ, 1 ≤ β → β ≤ l →
          ∀ σ ∈ P, ∀ π ∈ P, (σ ^ β) u = v → (π ^ β) u = v → σ = π :=
  Iff.rfl

/-- Every `(q, l)`-proper set satisfies the weaker single-step-count condition. -/
theorem IsProperSet.isSameStepProperSet {q l : ℕ} {P : Finset (Equiv.Perm (ZMod q))}
    (hP : IsProperSet q l P) :
    IsSameStepProperSet q l P := by
  refine ⟨hP.1, hP.2.1, fun u v β hβ1 hβl σ hσ π hπ hσv hπv ↦ ?_⟩
  exact hP.2.2 u v σ hσ π hπ ⟨β, hβ1, hβl, hσv⟩ ⟨β, hβ1, hβl, hπv⟩

/-- A `(q, l)`-proper set `P` is quasiperfect if it achieves the upper bound
`P.card = ⌊(q - 1) / l⌋`. -/
def IsQuasiperfect (q l : ℕ) (P : Finset (Equiv.Perm (ZMod q))) : Prop :=
  IsProperSet q l P ∧ P.card = (q - 1) / l

theorem isQuasiperfect_def (q l : ℕ) (P : Finset (Equiv.Perm (ZMod q))) :
    IsQuasiperfect q l P ↔ IsProperSet q l P ∧ P.card = (q - 1) / l :=
  Iff.rfl

/-- A `(q, l)`-proper set `P` is perfect if it is quasiperfect and `l` divides `q - 1`. -/
def IsPerfect (q l : ℕ) (P : Finset (Equiv.Perm (ZMod q))) : Prop :=
  IsQuasiperfect q l P ∧ l ∣ (q - 1)

theorem isPerfect_def (q l : ℕ) (P : Finset (Equiv.Perm (ZMod q))) :
    IsPerfect q l P ↔ IsQuasiperfect q l P ∧ l ∣ (q - 1) :=
  Iff.rfl

/-- The modular translation `ω_Δ : u ↦ u + Δ` on `ZMod q`. -/
@[expose] def arithPerm (q : ℕ) (Δ : ZMod q) : Equiv.Perm (ZMod q) :=
  Equiv.addRight Δ

theorem arithPerm_def (q : ℕ) (Δ : ZMod q) :
    arithPerm q Δ = Equiv.addRight Δ :=
  rfl

@[simp]
theorem arithPerm_apply (q : ℕ) (Δ u : ZMod q) :
    arithPerm q Δ u = u + Δ :=
  rfl

@[simp]
theorem arithPerm_symm_apply (q : ℕ) (Δ u : ZMod q) :
    (arithPerm q Δ).symm u = u - Δ :=
  (sub_eq_add_neg u Δ).symm

@[simp]
theorem arithPerm_pow_apply (q : ℕ) (Δ : ZMod q) (n : ℕ) (u : ZMod q) :
    (arithPerm q Δ ^ n) u = u + (n : ZMod q) * Δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, arithPerm_apply, ih, Nat.cast_succ, add_mul, one_mul,
      add_assoc]

/-- Injectivity of `Δ ↦ arithPerm q Δ`. -/
theorem arithPerm_injective (q : ℕ) :
    Function.Injective (arithPerm q) := by
  intro Δ₁ Δ₂ h
  have h0 : arithPerm q Δ₁ 0 = arithPerm q Δ₂ 0 := congrArg (fun f ↦ f 0) h
  simpa using h0

/-- The incrementing permutation `σ_inc : u ↦ u + 1` on `ZMod q`. -/
@[expose] def incPerm (q : ℕ) : Equiv.Perm (ZMod q) :=
  arithPerm q 1

theorem incPerm_def (q : ℕ) :
    incPerm q = arithPerm q 1 :=
  rfl

@[simp]
theorem incPerm_apply (q : ℕ) (u : ZMod q) :
    incPerm q u = u + 1 :=
  rfl

/-- The decrementing permutation `σ_dec : u ↦ u - 1` on `ZMod q`. -/
@[expose] def decPerm (q : ℕ) : Equiv.Perm (ZMod q) :=
  arithPerm q (-1)

theorem decPerm_def (q : ℕ) :
    decPerm q = arithPerm q (-1) :=
  rfl

@[simp]
theorem decPerm_apply (q : ℕ) (u : ZMod q) :
    decPerm q u = u - 1 :=
  (sub_eq_add_neg u 1).symm

/-- If `[NeZero q]` and `Nat.Coprime Δ.val q`, then `arithPerm q Δ` is a single cycle on all of
`ZMod q`. -/
theorem isCycleOn_arithPerm_of_coprime {q : ℕ} [NeZero q] {Δ : ZMod q}
    (hcop : Nat.Coprime Δ.val q) :
    (arithPerm q Δ).IsCycleOn Set.univ := by
  refine ⟨⟨fun _ _ ↦ Set.mem_univ _, (arithPerm q Δ).injective.injOn,
    fun y _ ↦ by obtain ⟨x, rfl⟩ := (arithPerm q Δ).surjective y; exact ⟨x, Set.mem_univ x, rfl⟩⟩,
    fun x _ y _ ↦ ?_⟩
  have hunit : IsUnit Δ := by
    simpa [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime Δ.val q).mpr hcop
  let step : ℕ := (Δ⁻¹ * (y - x)).val
  refine ⟨(step : ℤ), ?_⟩
  rw [zpow_natCast, arithPerm_pow_apply]
  have hstep : (step : ZMod q) = Δ⁻¹ * (y - x) := ZMod.natCast_zmod_val _
  rw [hstep, mul_comm (Δ⁻¹ * (y - x)) Δ, ← mul_assoc, ZMod.mul_inv_of_unit Δ hunit, one_mul,
    add_sub_cancel]

/-- For `2 ≤ q`, `arithPerm q Δ` is a single cycle on `ZMod q` if and only if
`Nat.Coprime Δ.val q`. -/
theorem isCycleOn_arithPerm_iff {q : ℕ} (hq : 2 ≤ q) (Δ : ZMod q) :
    (arithPerm q Δ).IsCycleOn Set.univ ↔ Nat.Coprime Δ.val q := by
  have : NeZero q := ⟨by omega⟩
  refine ⟨fun hcyc ↦ ?_, isCycleOn_arithPerm_of_coprime⟩
  have hcyc' : (arithPerm q Δ).IsCycleOn (Finset.univ : Finset (ZMod q)) := by
    simpa using hcyc
  have huniv : (Finset.univ : Finset (ZMod q)).card = q := ZMod.card q
  have hpow : ∀ n : ℕ, (arithPerm q Δ ^ n) 0 = 0 ↔ q ∣ n := by
    intro n
    simpa [huniv] using (hcyc'.pow_apply_eq (a := (0 : ZMod q)) (Finset.mem_univ 0) (n := n))
  rw [Nat.coprime_comm]
  refine Nat.coprime_of_dvd fun p hp hpq hpΔ ↦ ?_
  have hq_pos : 0 < q := by omega
  have hlt : q / p < q := Nat.div_lt_self hq_pos hp.one_lt
  have hdiv_zero : (arithPerm q Δ ^ (q / p)) 0 = 0 := by
    rw [arithPerm_pow_apply, zero_add]
    have hmul : (q / p) * Δ.val = q * (Δ.val / p) := by
      calc
        (q / p) * Δ.val = (q / p) * (p * (Δ.val / p)) := by rw [Nat.mul_div_cancel' hpΔ]
        _ = (q / p * p) * (Δ.val / p) := (Nat.mul_assoc _ _ _).symm
        _ = q * (Δ.val / p) := by rw [Nat.div_mul_cancel hpq]
    have hcast : (((q / p) * Δ.val : ℕ) : ZMod q) = 0 := by
      rw [hmul, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hcast
  have hdvd : q ∣ q / p := (hpow (q / p)).mp hdiv_zero
  exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd hq_pos hpq) hp.pos) hlt hdvd

/-- For every `[NeZero q]`, `incPerm q` is a single cycle on `ZMod q`. -/
theorem isCycleOn_incPerm (q : ℕ) [NeZero q] :
    (incPerm q).IsCycleOn Set.univ := by
  by_cases hq1 : q = 1
  · subst hq1
    refine ⟨⟨fun _ _ ↦ Set.mem_univ _, (incPerm 1).injective.injOn,
      fun y _ ↦ ⟨y, Set.mem_univ y, by fin_cases y; rfl⟩⟩, fun x _ y _ ↦ ?_⟩
    fin_cases x; fin_cases y; exact Equiv.Perm.SameCycle.rfl
  · refine isCycleOn_arithPerm_of_coprime ?_
    rw [ZMod.val_one'' hq1]
    exact Nat.coprime_one_left q

/-- For every `[NeZero q]`, `decPerm q` is a single cycle on `ZMod q`. -/
theorem isCycleOn_decPerm (q : ℕ) [NeZero q] :
    (decPerm q).IsCycleOn Set.univ := by
  by_cases hq1 : q = 1
  · subst hq1
    refine ⟨⟨fun _ _ ↦ Set.mem_univ _, (decPerm 1).injective.injOn,
      fun y _ ↦ ⟨y, Set.mem_univ y, by fin_cases y; rfl⟩⟩, fun x _ y _ ↦ ?_⟩
    fin_cases x; fin_cases y; exact Equiv.Perm.SameCycle.rfl
  · refine isCycleOn_arithPerm_of_coprime ?_
    have hq_pos : 0 < q := NeZero.pos q
    have hval : ((-1 : ZMod q).val) = q - 1 := by
      have hcast : (-1 : ZMod q) = ((q - 1 : ℕ) : ZMod q) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
    rw [hval]
    exact (Nat.coprime_self_sub_left hq_pos).mpr (Nat.coprime_one_left q)

/-- For a cyclic permutation `σ` of `ZMod q` and `l < q`, the `l`-follower set `followerSet l σ u`
has cardinality `l`. -/
theorem card_followerSet {q l : ℕ} [NeZero q] {σ : Equiv.Perm (ZMod q)}
    (hσ : σ.IsCycleOn Set.univ) (hl : l < q) (u : ZMod q) :
    (followerSet l σ u).card = l := by
  have hσ' : σ.IsCycleOn (Finset.univ : Finset (ZMod q)) := by simpa using hσ
  have huniv : (Finset.univ : Finset (ZMod q)).card = q := ZMod.card q
  have hinj := hσ'.injOn_pow_apply (Finset.mem_univ u)
  rw [huniv] at hinj
  rw [followerSet, Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
  intro a ha b hb hab
  rw [Finset.coe_Icc, Set.mem_Icc] at ha hb
  exact hinj (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) hab

/-- If `σ` is a cyclic permutation of `ZMod q` and `l < q`, then `u ∉ followerSet l σ u`. -/
theorem notMem_followerSet_self {q l : ℕ} [NeZero q] {σ : Equiv.Perm (ZMod q)}
    (hσ : σ.IsCycleOn Set.univ) (hl : l < q) (u : ZMod q) :
    u ∉ followerSet l σ u := by
  have hσ' : σ.IsCycleOn (Finset.univ : Finset (ZMod q)) := by simpa using hσ
  have huniv : (Finset.univ : Finset (ZMod q)).card = q := ZMod.card q
  rw [mem_followerSet]
  rintro ⟨β, hβ1, hβl, hβeq⟩
  have hdvd : q ∣ β := by
    rw [← huniv, ← hσ'.pow_apply_eq (a := u) (Finset.mem_univ u) (n := β)]
    exact hβeq
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd

/-- For a cyclic permutation `σ` of `ZMod q` and `l < q`, `followerSet l σ u` is contained in
`Finset.univ.erase u`. -/
theorem followerSet_subset_univ_erase {q l : ℕ} [NeZero q] {σ : Equiv.Perm (ZMod q)}
    (hσ : σ.IsCycleOn Set.univ) (hl : l < q) (u : ZMod q) :
    followerSet l σ u ⊆ Finset.univ.erase u := by
  intro v hv
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩
  intro hvu
  subst hvu
  exact notMem_followerSet_self hσ hl v hv

/-- Equation (1): `P` is a `(q, l)`-proper set if and only if `l < q`, every `σ ∈ P` is a cycle
on `ZMod q`, and for every `u : ZMod q`, the `l`-follower sets `{ followerSet l σ u | σ ∈ P }`
are pairwise disjoint. -/
theorem isProperSet_iff_pairwiseDisjoint_followerSet {q l : ℕ}
    (P : Finset (Equiv.Perm (ZMod q))) :
    IsProperSet q l P ↔
      l < q ∧ (∀ σ ∈ P, σ.IsCycleOn Set.univ) ∧
        ∀ u : ZMod q,
          (P : Set (Equiv.Perm (ZMod q))).PairwiseDisjoint (fun σ ↦ followerSet l σ u) := by
  rw [isProperSet_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h u σ hσ π hπ hne ↦ ?_, fun h u v σ hσ π hπ hσv hπv ↦ ?_⟩
  · change Disjoint (followerSet l σ u) (followerSet l π u)
    rw [Finset.disjoint_left]
    intro v hvσ hvπ
    exact hne (h u v σ hσ π hπ (mem_followerSet.mp hvσ) (mem_followerSet.mp hvπ))
  · by_contra hne
    have hdisj : Disjoint (followerSet l σ u) (followerSet l π u) := h u hσ hπ hne
    rw [Finset.disjoint_left] at hdisj
    exact hdisj (mem_followerSet.mpr hσv) (mem_followerSet.mpr hπv)

end Papers.arxiv_2204_00301
