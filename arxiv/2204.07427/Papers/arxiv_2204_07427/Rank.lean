module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. M. Zubairu, A. Umar, J. A. Aliyu, "On
   certain Semigroup of Order-decreasing Full Contraction Mappings of a Finite Chain",
   arXiv:2204.07427 (v1), https://arxiv.org/abs/2204.07427. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07427.StarredGreen

/-!
# Semilattice of Idempotents, Adequacy, and Rank of $\mathcal{ODCT}_n$

This module formalizes Section 4 of M. M. Zubairu, A. Umar, and J. A. Aliyu, *On certain Semigroup
of Order-decreasing Full Contraction Mappings of a Finite Chain* (`arXiv:2204.07427v1`), under
standard Lean axioms:

1. **Generating sets and semigroup rank**: `IsGeneratingSet`, `IsFinitelyGeneratedSemigroup`,
   `semigroupRank`, `IsMinimalGeneratingSet`, and `IsMinimumGeneratingFinset`.
2. **Idempotents in `ORCT n` and `ODCT n`, semilattice $E(\mathcal{ODCT}_n)$, and adequacy**:
   monotonicity and interval-clamping characterization of idempotents in `ORCT n`
   (`orct_monotone_of_isIdempotentElem`, `orct_isIdempotentElem_iff_exists_clamp`), upper-cap
   characterization of idempotents in `ODCT n` (`odct_isIdempotentElem_iff_exists_odctCap`),
   semilattice structure on `odctIdempotents n` (`odctCap_mul_odctCap`, `isCommIdempotents_odct`,
   `isSemilatticeSemigroup_odctIdempotents`), and right vs. left adequacy of `ODCT n`
   (`isRightAdequate_odct`, `not_isLeftAdequate_odct_of_three_le`,
   `isLeftAdequate_odct_iff_le_two`, `isAdequate_odct_iff_le_two`).
3. **Unique minimum generating sets in finite $\mathcal{J}$-trivial semigroups (Doyen)**:
   `irreducibleGenerators`, `closure_irreducibleGenerators_eq_top`,
   `isMinimalGeneratingSet_iff_eq_irreducibleGenerators`, `exists_unique_minimalGeneratingSet`,
   `isMinimumGeneratingFinset_iff_coe_eq_irreducibleGenerators`, and
   `semigroupRank_eq_natCard_irreducibleGenerators`.
4. **Rank strata $G_p$ and $K_p$ and the ranks of $K_{n-1}$ and $\mathcal{ODCT}_n$**:
   `odctG`, `odctK`, `odctKSubsemigroup`, upward generation `odctG_subset_closure_succ` and
   `odctG_subset_closure_sub_one`, explicit rank-`(n - 1)` generators `odctTau` and cardinality
   `natCard_odctG_sub_one`, rank of $K_{n-1}$ (`semigroupRank_odctKSubsemigroup_sub_one`), rank of
   $\mathcal{ODCT}_n$ (`semigroupRank_odct`), and a concrete dimension-`4` summary witness
   `odct_dim_four_summary`.

## Main declarations

- `Papers.arxiv_2204_07427.IsGeneratingSet`,
  `Papers.arxiv_2204_07427.IsFinitelyGeneratedSemigroup`,
  `Papers.arxiv_2204_07427.semigroupRank`,
  `Papers.arxiv_2204_07427.IsMinimalGeneratingSet`,
  `Papers.arxiv_2204_07427.IsMinimumGeneratingFinset`.
- `Papers.arxiv_2204_07427.orct_monotone_of_isIdempotentElem`,
  `Papers.arxiv_2204_07427.orct_isIdempotentElem_iff_exists_clamp`,
  `Papers.arxiv_2204_07427.odct_isIdempotentElem_iff_exists_odctCap`,
  `Papers.arxiv_2204_07427.odctCap_mul_odctCap`,
  `Papers.arxiv_2204_07427.isCommIdempotents_odct`,
  `Papers.arxiv_2204_07427.odctIdempotents`,
  `Papers.arxiv_2204_07427.isSemilatticeSemigroup_odctIdempotents`.
- `Papers.arxiv_2204_07427.isRightAdequate_odct`,
  `Papers.arxiv_2204_07427.not_isLeftAdequate_odct_of_three_le`,
  `Papers.arxiv_2204_07427.isLeftAdequate_odct_iff_le_two`,
  `Papers.arxiv_2204_07427.isAdequate_odct_iff_le_two`.
- `Papers.arxiv_2204_07427.irreducibleGenerators`,
  `Papers.arxiv_2204_07427.closure_irreducibleGenerators_eq_top`,
  `Papers.arxiv_2204_07427.exists_unique_minimalGeneratingSet`,
  `Papers.arxiv_2204_07427.semigroupRank_eq_natCard_irreducibleGenerators`.
- `Papers.arxiv_2204_07427.odctG`, `Papers.arxiv_2204_07427.odctK`,
  `Papers.arxiv_2204_07427.odctKSubsemigroup`,
  `Papers.arxiv_2204_07427.odctG_subset_closure_succ`,
  `Papers.arxiv_2204_07427.odctG_subset_closure_sub_one`,
  `Papers.arxiv_2204_07427.odctTau`, `Papers.arxiv_2204_07427.natCard_odctG_sub_one`,
  `Papers.arxiv_2204_07427.semigroupRank_odctKSubsemigroup_sub_one`,
  `Papers.arxiv_2204_07427.semigroupRank_odct`,
  `Papers.arxiv_2204_07427.odct_dim_four_summary`.

## Source correspondence

- `main.tex`, Section 4 (lines 248–383):
  - Lines 249–250: `IsGeneratingSet`, `IsFinitelyGeneratedSemigroup`, `semigroupRank`,
    `IsMinimalGeneratingSet`, `IsMinimumGeneratingFinset`.
  - Lemma 12 (, lines 255–260): `orct_monotone_of_isIdempotentElem`,
    `orct_isIdempotentElem_iff_exists_clamp`, `chainClamp_eq_const_of_eq`,
    `chainClamp_fibers_of_lt`.
  - Lemma 13 (, lines 264–271): `odct_eq_odctCap_of_isIdempotentElem`,
    `odct_isIdempotentElem_iff_exists_odctCap`, `odctPreimageNat_odctCap_of_lt`,
    `odctPreimageNat_odctCap_self`.
  - Theorem 14 (, lines 274–296): `odctCap_mul_odctCap`, `isCommIdempotents_odct`,
    `isSubsemigroupIdempotents_odct`, `odctIdempotents`, `isSemilatticeSemigroup_odctIdempotents`,
    `instCommSemigroupOdctIdempotents`.
  - Theorem 15 (lines 299–300): `isRightAdequate_odct`, `not_isLeftAdequate_odct_of_three_le`,
    `isLeftAdequate_odct_iff_le_two`, `isAdequate_odct_iff_le_two`.
  - Lemma 16 (, lines 305–307): `irreducibleGenerators`,
    `closure_irreducibleGenerators_eq_top`, `isMinimalGeneratingSet_irreducibleGenerators`,
    `isMinimalGeneratingSet_iff_eq_irreducibleGenerators`, `exists_unique_minimalGeneratingSet`,
    `unique_minimalGeneratingSet`, `isMinimumGeneratingFinset_of_isMinimalGeneratingSet`,
    `isMinimumGeneratingFinset_iff_coe_eq_irreducibleGenerators`,
    `semigroupRank_eq_natCard_irreducibleGenerators`.
  - Line 308: `odctG`, `odctGFinset`, `odctK`, `odctKFinset`, `odctK_eq_biUnion_odctG`,
    `odctKSubsemigroup`, `isJTrivial_odctKSubsemigroup`, `odctK_sub_one_eq_compl_one`.
  - Lemma 17 (, lines 310–327): `odctG_subset_closure_succ`.
  - Corollary 18 (, lines 330–336): `odctG_subset_closure_sub_one`.
  - Lemma 19 (, lines 338–347): `odctTau`, `odctTau_mem_odctG`,
    `odctTau_injective`, `exists_odctTau_of_mem_odctG_sub_one`, `natCard_odctG_sub_one`,
    `card_odctGFinset_sub_one`.
  - Lemma 20 (lines 351–374): `eq_left_of_mul_eq_of_mem_odctG_sub_one`,
    `irreducibleGenerators_odctKSubsemigroup_sub_one`,
    `semigroupRank_odctKSubsemigroup_sub_one`.
  - Theorem 21 (lines 376–382): `irreducibleGenerators_odct`, `semigroupRank_odct`.

## Formalization Notes

- **Left vs. right adequacy in Theorem 15 (`main.tex`, lines 298–300, `arXiv:2204.07427v1`)**:
  Mirroring the Section 3 left/right abundance convention between line 143 and Lemma 10, Theorem
  15 states that $\mathcal{ODCT}_n$ is "left adequate" as an immediate
  consequence of Theorem 14 ($E(\mathcal{ODCT}_n)$ is a semilattice) and Lemma 10. Under line 143's
  definitions (where right abundance requires an idempotent in each $\mathcal{L}^*$-class and left
  abundance requires an idempotent in each $\mathcal{R}^*$-class), combining Theorem 14 and Lemma 10
  establishes *right adequacy* for every $n$ (`isRightAdequate_odct`), whereas *left adequacy* fails
  for $n \ge 3$ (`not_isLeftAdequate_odct_of_three_le`) and holds if and only if $n \le 2$
  (`isLeftAdequate_odct_iff_le_two`). Note also that in the proof of Lemma 17 (,
  lines 318–325), splitting the top block $A_p$ requires $|A_p| \ge 2$ (which need not hold when an
  earlier block has size $\ge 2$, e.g. $\alpha = \binom{\{1, 2, 3\}\; 4}{1\; 2} \in G_2 \subseteq
  \mathcal{ODCT}_4$); Lemma 17 itself holds as stated and is proved in `odctG_subset_closure_succ`
  by splitting at an adjacent equal pair where $\alpha(m + 1) = \alpha(m)$.
-/

@[expose] public section

namespace Papers.arxiv_2204_07427

/-! ### 1. Generating Sets, Finitely Generated Semigroups, and Semigroup Rank -/

/-- A subset `A` of a semigroup `S` is a *generating set* if `A` is nonempty and the subsemigroup
generated by `A` is `⊤`. -/
def IsGeneratingSet {S : Type*} [Semigroup S] (A : Set S) : Prop :=
  A.Nonempty ∧ Subsemigroup.closure A = ⊤
lemma isGeneratingSet_def {S : Type*} [Semigroup S] (A : Set S) :
    IsGeneratingSet A = (A.Nonempty ∧ Subsemigroup.closure A = ⊤) := rfl
@[simp, grind =] theorem isGeneratingSet_iff {S : Type*} [Semigroup S] {A : Set S} :
    IsGeneratingSet A ↔ A.Nonempty ∧ Subsemigroup.closure A = ⊤ := Iff.rfl

/-- On a nonempty semigroup `S`, `IsGeneratingSet A` holds iff `Subsemigroup.closure A = ⊤`. -/
theorem isGeneratingSet_iff_closure_eq_top {S : Type*} [Semigroup S] [Nonempty S] {A : Set S} :
    IsGeneratingSet A ↔ Subsemigroup.closure A = ⊤ := by
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  let P : Subsemigroup S :=
    { carrier := { _x : S | A.Nonempty }
      mul_mem' := fun hx _ ↦ hx }
  have hle : Subsemigroup.closure A ≤ P := Subsemigroup.closure_le.mpr fun x hx ↦ ⟨x, hx⟩
  let ⟨s⟩ := ‹Nonempty S›
  exact (hle (h.symm ▸ Subsemigroup.mem_top s) : A.Nonempty)

/-- A semigroup `S` is *finitely generated* if it admits a finite generating set. -/
def IsFinitelyGeneratedSemigroup (S : Type*) [Semigroup S] : Prop :=
  ∃ A : Finset S, IsGeneratingSet (A : Set S)
lemma isFinitelyGeneratedSemigroup_def (S : Type*) [Semigroup S] :
    IsFinitelyGeneratedSemigroup S = ∃ A : Finset S, IsGeneratingSet (A : Set S) := rfl
@[simp, grind =] theorem isFinitelyGeneratedSemigroup_iff {S : Type*} [Semigroup S] :
    IsFinitelyGeneratedSemigroup S ↔ ∃ A : Finset S, IsGeneratingSet (A : Set S) := Iff.rfl

/-- Every finite nonempty semigroup is finitely generated. -/
theorem isFinitelyGeneratedSemigroup_of_finite (S : Type*) [Semigroup S] [Finite S] [Nonempty S] :
    IsFinitelyGeneratedSemigroup S := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  refine ⟨Finset.univ, Finset.coe_nonempty.mpr Finset.univ_nonempty, ?_⟩
  rw [Finset.coe_univ, eq_top_iff]
  intro x _
  exact Subsemigroup.subset_closure trivial

/-- The *rank* $\mathrm{rank}(S) = \min\{|A| : \langle A \rangle = S\}$ of a semigroup `S`. -/
noncomputable def semigroupRank (S : Type*) [Semigroup S] : ℕ :=
  sInf {k : ℕ | ∃ A : Finset S, IsGeneratingSet (A : Set S) ∧ A.card = k}
lemma semigroupRank_def (S : Type*) [Semigroup S] :
    semigroupRank S = sInf {k : ℕ | ∃ A : Finset S, IsGeneratingSet (A : Set S) ∧ A.card = k} :=
  rfl

/-- Every finitely generated semigroup `S` admits a finite generating set of cardinality
`semigroupRank S`. -/
theorem exists_finset_card_eq_semigroupRank {S : Type*} [Semigroup S]
    (hfg : IsFinitelyGeneratedSemigroup S) :
    ∃ A : Finset S, IsGeneratingSet (A : Set S) ∧ A.card = semigroupRank S := by
  obtain ⟨A, hA⟩ := hfg
  exact Nat.sInf_mem (s := {k : ℕ | ∃ B : Finset S, IsGeneratingSet (B : Set S) ∧ B.card = k})
    ⟨A.card, A, hA, rfl⟩

/-- Any finite generating set `A` of `S` satisfies `semigroupRank S ≤ A.card`. -/
theorem semigroupRank_le_card {S : Type*} [Semigroup S] {A : Finset S}
    (hA : IsGeneratingSet (A : Set S)) : semigroupRank S ≤ A.card :=
  Nat.sInf_le ⟨A, hA, rfl⟩

/-- Lower-bound characterization of `semigroupRank S` for a finitely generated semigroup `S`. -/
theorem le_semigroupRank_iff {S : Type*} [Semigroup S] (hfg : IsFinitelyGeneratedSemigroup S)
    {m : ℕ} :
    m ≤ semigroupRank S ↔ ∀ A : Finset S, IsGeneratingSet (A : Set S) → m ≤ A.card := by
  refine ⟨fun hm A hA ↦ hm.trans (semigroupRank_le_card hA), fun h ↦ ?_⟩
  obtain ⟨A, hA, hcard⟩ := exists_finset_card_eq_semigroupRank hfg
  exact hcard ▸ h A hA

/-- A subset `A ⊆ S` is a *minimal generating set* if `A` generates `S` and no proper subset of `A`
generates `S`. -/
def IsMinimalGeneratingSet {S : Type*} [Semigroup S] (A : Set S) : Prop :=
  IsGeneratingSet A ∧ ∀ B : Set S, B ⊂ A → ¬ IsGeneratingSet B
lemma isMinimalGeneratingSet_def {S : Type*} [Semigroup S] (A : Set S) :
    IsMinimalGeneratingSet A = (IsGeneratingSet A ∧ ∀ B : Set S, B ⊂ A → ¬ IsGeneratingSet B) :=
  rfl
@[simp, grind =] theorem isMinimalGeneratingSet_iff {S : Type*} [Semigroup S] {A : Set S} :
    IsMinimalGeneratingSet A ↔ IsGeneratingSet A ∧ ∀ B : Set S, B ⊂ A → ¬ IsGeneratingSet B :=
  Iff.rfl

/-- A finite subset `A` of `S` is a *minimum generating finset* if `A` generates `S` and has minimum
cardinality among all finite generating sets of `S`. -/
def IsMinimumGeneratingFinset {S : Type*} [Semigroup S] (A : Finset S) : Prop :=
  IsGeneratingSet (A : Set S) ∧ ∀ B : Finset S, IsGeneratingSet (B : Set S) → A.card ≤ B.card
lemma isMinimumGeneratingFinset_def {S : Type*} [Semigroup S] (A : Finset S) :
    IsMinimumGeneratingFinset A =
      (IsGeneratingSet (A : Set S) ∧
        ∀ B : Finset S, IsGeneratingSet (B : Set S) → A.card ≤ B.card) := rfl
@[simp, grind =] theorem isMinimumGeneratingFinset_iff {S : Type*} [Semigroup S] {A : Finset S} :
    IsMinimumGeneratingFinset A ↔
      IsGeneratingSet (A : Set S) ∧
        ∀ B : Finset S, IsGeneratingSet (B : Set S) → A.card ≤ B.card := Iff.rfl

/-- Every minimum generating finset `A` of `S` has cardinality `semigroupRank S`. -/
theorem IsMinimumGeneratingFinset.card_eq_semigroupRank {S : Type*} [Semigroup S] {A : Finset S}
    (hA : IsMinimumGeneratingFinset A) : A.card = semigroupRank S :=
  le_antisymm ((le_semigroupRank_iff ⟨A, hA.1⟩).mpr hA.2) (semigroupRank_le_card hA.1)

/-! ### 2. Idempotents in `\mathcal{ORCT}_n` and `\mathcal{ODCT}_n`, Semilattice Structure, and
Adequacy -/

/-- Every idempotent in `ORCT n` is monotone (order-preserving), since any antitone idempotent
self-map on a partial order is constant. -/
theorem orct_monotone_of_isIdempotentElem {n : ℕ} {ε : ORCT n} (hε : IsIdempotentElem ε) :
    Monotone (orctEval ε) := by
  rcases orctEval_monotone_or_antitone ε with hM | hA
  · exact hM
  · intro x y hxy
    have hx : orctEval ε (orctEval ε x) = orctEval ε x :=
      congrArg (fun γ : ORCT n ↦ orctEval γ x) hε.eq
    have hy : orctEval ε (orctEval ε y) = orctEval ε y :=
      congrArg (fun γ : ORCT n ↦ orctEval γ y) hε.eq
    exact hx ▸ hy ▸ hA (hA hxy)

/-- Interval-clamping characterization of idempotents in `ORCT n` for `1 ≤ n`: `ε : ORCT n` is
idempotent if and only if `orctEval ε` clamps `Chain n` onto some interval `[a + 1, a + p]` with
`1 ≤ p` and `a + p ≤ n`. -/
theorem orct_isIdempotentElem_iff_exists_clamp {n : ℕ} (hn : 1 ≤ n) {ε : ORCT n} :
    IsIdempotentElem ε ↔
      ∃ (a p : ℕ) (hp1 : 1 ≤ p) (hap : a + p ≤ n),
        ∀ x : Chain n,
          orctEval ε x =
            chainClamp (mkChain (a + 1) (by omega) (by omega))
              (mkChain (a + p) (by omega) hap) x := by
  refine ⟨fun hε ↦ ?_, fun ⟨a, p, hp1, hap, hclamp⟩ ↦ orct_ext fun x ↦ ?_⟩
  · have hM : Monotone (orctEval ε) := orct_monotone_of_isIdempotentElem hε
    have hC : IsContractionMap (orctEval ε) := orctEval_isContraction ε
    let b : Chain n := orctEval ε (chainBot hn)
    let t : Chain n := orctEval ε (chainTop hn)
    have hbt : b ≤ t := hM (chainBot_le hn (chainTop hn))
    have hb1 : 1 ≤ (b : ℕ) := one_le_val b
    have htn : (t : ℕ) ≤ n := val_le t
    have hbt_val : (b : ℕ) ≤ (t : ℕ) := hbt
    let a : ℕ := (b : ℕ) - 1
    let p : ℕ := (t : ℕ) + 1 - (b : ℕ)
    have ha_eq : a + 1 = (b : ℕ) := by omega
    have hap_eq : a + p = (t : ℕ) := by omega
    refine ⟨a, p, by omega, by omega, fun x ↦ ?_⟩
    have hb_mk : mkChain (a + 1) (by omega) (by omega) = b := Subtype.ext ha_eq
    have ht_mk : mkChain (a + p) (by omega) (by omega) = t := Subtype.ext hap_eq
    rw [hb_mk, ht_mk]
    have him := val_image_range_eq_Icc_of_isContractionMap_of_monotone hC hM hn
    have hfix : ∀ y ∈ Set.range (orctEval ε), orctEval ε y = y := by
      rintro _ ⟨z, rfl⟩
      exact congrArg (fun γ : ORCT n ↦ orctEval γ z) hε.eq
    rcases le_total x b with hxb | hbx
    · rw [chainClamp_of_le_left hbt hxb]
      exact le_antisymm ((hM hxb).trans_eq (hfix b ⟨chainBot hn, rfl⟩)) (hM (chainBot_le hn x))
    · rcases le_total x t with hxt | htx
      · rw [chainClamp_of_mem_Icc hbx hxt]
        obtain ⟨w, hw, hwx⟩ : (x : ℕ) ∈ Subtype.val '' Set.range (orctEval ε) := by
          rw [him]; exact ⟨hbx, hxt⟩
        exact hfix x (Subtype.ext hwx ▸ hw)
      · rw [chainClamp_of_right_le htx]
        exact le_antisymm (hM (le_chainTop hn x))
          ((hfix t ⟨chainTop hn, rfl⟩).symm.trans_le (hM htx))
  · simp only [orctEval_mul, hclamp, chainClamp_idem]

/-- When `p = 1`, the interval clamp onto `[a + 1, a + 1]` is the constant map `x ↦ a + 1`. -/
theorem chainClamp_eq_const_of_eq {n : ℕ} (c x : Chain n) : chainClamp c c x = c :=
  Subtype.ext (by simp only [coe_chainClamp]; omega)

/-- Fiber block decomposition of the idempotent clamp onto `[a + 1, a + p]` when `2 ≤ p`: the bottom
block is `{1, ..., a + 1}`, the interior blocks for `2 ≤ i ≤ p - 1` are singletons `{a + i}`, and
the top block is `{a + p, ..., n}`. -/
theorem chainClamp_fibers_of_lt {n a p : ℕ} (ha1 : 1 ≤ a + 1) (hap : a + p ≤ n) (hp2 : 2 ≤ p) :
    let b : Chain n := mkChain (a + 1) ha1 (by omega)
    let t : Chain n := mkChain (a + p) (by omega) hap
    ({x : Chain n | chainClamp b t x = b} = {x : Chain n | (x : ℕ) ≤ a + 1}) ∧
      (∀ (i : ℕ) (_ : 2 ≤ i) (hip : i + 1 ≤ p),
        {x : Chain n | (chainClamp b t x : ℕ) = a + i} =
          {mkChain (a + i) (by omega) (by omega)}) ∧
      ({x : Chain n | chainClamp b t x = t} = {x : Chain n | a + p ≤ (x : ℕ)}) := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_ofPred_eq, Subtype.ext_iff, coe_chainClamp, coe_mkChain]
    omega
  · intro i hi2 hip
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.ext_iff, coe_chainClamp,
      coe_mkChain]
    omega
  · ext x
    simp only [Set.mem_ofPred_eq, Subtype.ext_iff, coe_chainClamp, coe_mkChain]
    omega

/-- Every idempotent `ε : ODCT n` (`1 ≤ n`) equals the upper truncation `odctCap` at its rank. -/
theorem odct_eq_odctCap_of_isIdempotentElem {n : ℕ} (hn : 1 ≤ n) {ε : ODCT n}
    (hε : IsIdempotentElem ε) :
    ε = odctCap (mkChain (odctRank ε) (one_le_odctRank hn ε) (odctRank_le ε)) := by
  have hε_orct : IsIdempotentElem (octToORCT (odctToOCT ε)) := by
    change octToORCT (odctToOCT ε) * octToORCT (odctToOCT ε) = octToORCT (odctToOCT ε)
    rw [← map_mul, ← map_mul, hε.eq]
  obtain ⟨a, p, hp1, hap, hclamp⟩ :=
    (orct_isIdempotentElem_iff_exists_clamp hn).mp hε_orct
  have hbot := congrArg Subtype.val (hclamp (chainBot hn))
  simp only [orctEval_octToORCT, octEval_odctToOCT, odctEval_chainBot, coe_chainBot,
    coe_chainClamp, coe_mkChain] at hbot
  have ha0 : a = 0 := by omega
  subst ha0
  have hcap : ε = odctCap (mkChain p hp1 (by omega)) := odct_ext fun x ↦ Subtype.ext <| by
    have hx := congrArg Subtype.val (hclamp x)
    simp only [orctEval_octToORCT, octEval_odctToOCT, coe_chainClamp, coe_mkChain,
      Nat.zero_add] at hx
    have := one_le_val x
    change (odctEval ε x : ℕ) = min (x : ℕ) p
    omega
  have hrank : odctRank ε = p := by rw [hcap, odctRank_odctCap, coe_mkChain]
  subst hrank
  exact hcap

/-- Characterization of idempotents in `ODCT n` (`1 ≤ n`): `ε : ODCT n` is idempotent if and only if
`ε = odctCap (mkChain p hp1 hpn)` for some `1 ≤ p ≤ n`. -/
theorem odct_isIdempotentElem_iff_exists_odctCap {n : ℕ} (hn : 1 ≤ n) {ε : ODCT n} :
    IsIdempotentElem ε ↔
      ∃ (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n), ε = odctCap (mkChain p hp1 hpn) :=
  ⟨fun hε ↦ ⟨odctRank ε, one_le_odctRank hn ε, odctRank_le ε,
      odct_eq_odctCap_of_isIdempotentElem hn hε⟩,
    fun ⟨p, hp1, hpn, h⟩ ↦ h ▸ isIdempotentElem_odctCap (mkChain p hp1 hpn)⟩

/-- For `1 ≤ i < p ≤ n`, the fiber of `odctCap (mkChain p hp1 hpn)` over `i` is `{i}`. -/
theorem odctPreimageNat_odctCap_of_lt {n p i : ℕ} (hp1 : 1 ≤ p) (hpn : p ≤ n) (hi1 : 1 ≤ i)
    (hip : i < p) :
    odctPreimageNat (odctCap (mkChain p hp1 hpn)) i = {mkChain i hi1 (by omega)} := by
  ext x
  simp only [mem_odctPreimageNat_iff, odctEval_odctCap, Finset.mem_singleton, Subtype.ext_iff,
     coe_mkChain]
  change min (x : ℕ) p = i ↔ (x : ℕ) = i
  omega

/-- For `1 ≤ p ≤ n`, the top fiber of `odctCap (mkChain p hp1 hpn)` over `p` consists of all
elements `x : Chain n` with `p ≤ (x : ℕ)`. -/
theorem odctPreimageNat_odctCap_self {n p : ℕ} (hp1 : 1 ≤ p) (hpn : p ≤ n) :
    odctPreimageNat (odctCap (mkChain p hp1 hpn)) p =
      Finset.univ.filter fun x : Chain n ↦ p ≤ (x : ℕ) := by
  ext x
  simp only [mem_odctPreimageNat_iff, odctEval_odctCap, Finset.mem_filter, Finset.mem_univ,
    true_and]
  change min (x : ℕ) p = p ↔ p ≤ (x : ℕ)
  omega

/-- Upper-cap idempotents compose by taking the minimum cap:
`odctCap a * odctCap b = odctCap (min a b)`. -/
@[simp, grind =] theorem odctCap_mul_odctCap {n : ℕ} (a b : Chain n) :
    odctCap a * odctCap b = odctCap (min a b) :=
  odct_ext fun x ↦ by simp only [odctEval_mul, odctEval_odctCap, min_assoc]

/-- All idempotents of `ODCT n` commute with one another. -/
theorem isCommIdempotents_odct (n : ℕ) : IsCommIdempotents (ODCT n) := by
  intro ε η hε hη
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact odct_ext fun x ↦ isEmpty_chain_zero.elim x
  · obtain ⟨k, hk1, hkn, rfl⟩ := (odct_isIdempotentElem_iff_exists_odctCap hn).mp hε
    obtain ⟨p, hp1, hpn, rfl⟩ := (odct_isIdempotentElem_iff_exists_odctCap hn).mp hη
    rw [odctCap_mul_odctCap, odctCap_mul_odctCap, min_comm]

/-- The idempotents of `ODCT n` are closed under multiplication. -/
theorem isSubsemigroupIdempotents_odct (n : ℕ) : IsSubsemigroupIdempotents (ODCT n) :=
  (isCommIdempotents_odct n).isSubsemigroupIdempotents

/-- The subsemigroup $E(\mathcal{ODCT}_n)$ of all idempotents in `ODCT n`. -/
def odctIdempotents (n : ℕ) : Subsemigroup (ODCT n) where
  carrier := {ε : ODCT n | IsIdempotentElem ε}
  mul_mem' hε hη := isSubsemigroupIdempotents_odct n hε hη
lemma odctIdempotents_def (n : ℕ) :
    (odctIdempotents n : Set (ODCT n)) = {ε : ODCT n | IsIdempotentElem ε} := rfl
@[simp, grind =] theorem mem_odctIdempotents_iff {n : ℕ} {ε : ODCT n} :
    ε ∈ odctIdempotents n ↔ IsIdempotentElem ε := Iff.rfl

/-- The idempotent subsemigroup `odctIdempotents n` is a semilattice semigroup. -/
theorem isSemilatticeSemigroup_odctIdempotents (n : ℕ) :
    IsSemilatticeSemigroup (odctIdempotents n) :=
  ⟨fun ε ↦ Subtype.ext ε.2.eq, fun ε η ↦ Subtype.ext (isCommIdempotents_odct n ε.2 η.2)⟩

/-- Commutative semigroup instance on `odctIdempotents n`. -/
instance instCommSemigroupOdctIdempotents (n : ℕ) : CommSemigroup (odctIdempotents n) where
  mul_comm ε η := Subtype.ext (isCommIdempotents_odct n ε.2 η.2)

/-- For every `n : ℕ`, `ODCT n` is right adequate (`IsRightAbundant` with commuting idempotents). -/
theorem isRightAdequate_odct (n : ℕ) : IsRightAdequate (ODCT n) :=
  ⟨isRightAbundant_odct n, isCommIdempotents_odct n⟩

/-- For every `n ≥ 3`, `ODCT n` is not left adequate. -/
theorem not_isLeftAdequate_odct_of_three_le {n : ℕ} (hn : 3 ≤ n) : ¬ IsLeftAdequate (ODCT n) :=
  fun h ↦ not_isLeftAbundant_odct_of_three_le hn h.1

/-- `ODCT n` is left adequate if and only if `n ≤ 2`. -/
theorem isLeftAdequate_odct_iff_le_two {n : ℕ} : IsLeftAdequate (ODCT n) ↔ n ≤ 2 :=
  ⟨fun h ↦ isLeftAbundant_odct_iff_le_two.mp h.1,
    fun hn ↦ ⟨isLeftAbundant_odct_of_le_two hn, isCommIdempotents_odct n⟩⟩

/-- `ODCT n` is adequate if and only if `n ≤ 2`. -/
theorem isAdequate_odct_iff_le_two {n : ℕ} : IsAdequate (ODCT n) ↔ n ≤ 2 :=
  ⟨fun h ↦ isAbundant_odct_iff_le_two.mp h.1,
    fun hn ↦ ⟨isAbundant_odct_iff_le_two.mpr hn, isCommIdempotents_odct n⟩⟩

/-! ### 3. Minimal and Minimum Generating Sets in Finite $\mathcal{J}$-Trivial Semigroups -/

/-- The set of *indecomposable* (irreducible) elements of a semigroup `S`: elements `x : S` that do
not lie in the subsemigroup generated by `{x}ᶜ`. -/
def irreducibleGenerators (S : Type*) [Semigroup S] : Set S :=
  {x : S | x ∉ Subsemigroup.closure ({x}ᶜ : Set S)}
lemma irreducibleGenerators_def (S : Type*) [Semigroup S] :
    irreducibleGenerators S = {x : S | x ∉ Subsemigroup.closure ({x}ᶜ : Set S)} := rfl
@[simp, grind =] theorem mem_irreducibleGenerators_iff {S : Type*} [Semigroup S] {x : S} :
    x ∈ irreducibleGenerators S ↔ x ∉ Subsemigroup.closure ({x}ᶜ : Set S) := Iff.rfl

/-- Every subset `A ⊆ S` with `Subsemigroup.closure A = ⊤` contains `irreducibleGenerators S`. -/
theorem irreducibleGenerators_subset_of_closure_eq_top {S : Type*} [Semigroup S] {A : Set S}
    (hA : Subsemigroup.closure A = ⊤) : irreducibleGenerators S ⊆ A := by
  intro x hx
  by_contra hxA
  have hsub : A ⊆ ({x}ᶜ : Set S) := fun y hy hxy ↦ hxA (hxy ▸ hy)
  have htop : (⊤ : Subsemigroup S) ≤ Subsemigroup.closure ({x}ᶜ : Set S) :=
    hA ▸ Subsemigroup.closure_mono hsub
  exact hx (htop (Subsemigroup.mem_top x))

private lemma exists_greenJLE_maximal {S : Type*} [Semigroup S] [Finite S] (hJ : IsJTrivial S)
    {B : Set S} (hB : B.Nonempty) :
    ∃ m ∈ B, ∀ y ∈ B, Semigroup.GreenJLE m y → y = m := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  suffices ∀ G : Finset S, G.Nonempty → ∃ m ∈ G, ∀ y ∈ G, Semigroup.GreenJLE m y → y = m by
    obtain ⟨m, hm, hmax⟩ := this B.toFinset (Set.toFinset_nonempty.mpr hB)
    exact ⟨m, Set.mem_toFinset.mp hm, fun y hy hmy ↦ hmax y (Set.mem_toFinset.mpr hy) hmy⟩
  intro G
  induction G using Finset.cons_induction with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | cons a G ha ih =>
    intro _
    rcases G.eq_empty_or_nonempty with rfl | hG
    · refine ⟨a, Finset.mem_cons_self a ∅, fun y hy _ ↦ ?_⟩
      simpa only [Finset.mem_cons, Finset.notMem_empty, or_false] using hy
    · obtain ⟨m, hm, hmax⟩ := ih hG
      by_cases hma : Semigroup.GreenJLE m a
      · refine ⟨a, Finset.mem_cons_self a G, fun y hy hay ↦ ?_⟩
        rcases Finset.mem_cons.mp hy with rfl | hyG
        · rfl
        · have hym : y = m := hmax y hyG (hma.trans hay)
          exact hJ ⟨hym ▸ hma, hay⟩
      · refine ⟨m, Finset.mem_cons_of_mem hm, fun y hy hmy ↦ ?_⟩
        rcases Finset.mem_cons.mp hy with rfl | hyG
        · exact absurd hmy hma
        · exact hmax y hyG hmy

/-- In any finite $\mathcal{J}$-trivial semigroup `S`, `irreducibleGenerators S` generates `S`. -/
theorem closure_irreducibleGenerators_eq_top {S : Type*} [Semigroup S] [Finite S]
    (hJ : IsJTrivial S) : Subsemigroup.closure (irreducibleGenerators S) = ⊤ := by
  classical
  let C : Subsemigroup S := Subsemigroup.closure (irreducibleGenerators S)
  by_contra hne
  have hB : ({x : S | x ∉ C}).Nonempty := by
    by_contra hemp
    apply hne
    rw [eq_top_iff]
    intro x _
    by_contra hxC
    exact hemp ⟨x, hxC⟩
  obtain ⟨m, hmC, hmax⟩ := exists_greenJLE_maximal hJ hB
  have hm_not_irr : m ∉ irreducibleGenerators S :=
    fun hm_irr ↦ hmC (Subsemigroup.subset_closure hm_irr)
  have hm_cl : m ∈ Subsemigroup.closure ({m}ᶜ : Set S) :=
    not_not.mp (hm_not_irr ∘ mem_irreducibleGenerators_iff.mpr)
  let D : Subsemigroup S :=
    { carrier := {z : S | Semigroup.GreenJLE m z → z ∈ C}
      mul_mem' := fun {z₁ z₂} hz₁ hz₂ hm ↦
        C.mul_mem (hz₁ (hm.trans (Semigroup.greenJLE_mul_right z₁ z₂)))
          (hz₂ (hm.trans (Semigroup.greenJLE_mul_left z₁ z₂))) }
  have hle : Subsemigroup.closure ({m}ᶜ : Set S) ≤ D :=
    Subsemigroup.closure_le.mpr fun y hy hmy ↦ by
      by_contra hyC
      exact hy (hmax y hyC hmy)
  exact hmC (hle hm_cl (Semigroup.GreenJLE.refl m))

/-- In a finite nonempty $\mathcal{J}$-trivial semigroup `S`, `irreducibleGenerators S` is a minimal
generating set. -/
theorem isMinimalGeneratingSet_irreducibleGenerators {S : Type*} [Semigroup S] [Finite S]
    [Nonempty S] (hJ : IsJTrivial S) : IsMinimalGeneratingSet (irreducibleGenerators S) := by
  have hgen : IsGeneratingSet (irreducibleGenerators S) :=
    isGeneratingSet_iff_closure_eq_top.mpr (closure_irreducibleGenerators_eq_top hJ)
  exact ⟨hgen, fun B hBA hB ↦ hBA.2 (irreducibleGenerators_subset_of_closure_eq_top hB.2)⟩

/-- In a finite nonempty $\mathcal{J}$-trivial semigroup `S`, `A` is a minimal generating set if and
only if `A = irreducibleGenerators S`. -/
theorem isMinimalGeneratingSet_iff_eq_irreducibleGenerators {S : Type*} [Semigroup S] [Finite S]
    [Nonempty S] (hJ : IsJTrivial S) {A : Set S} :
    IsMinimalGeneratingSet A ↔ A = irreducibleGenerators S := by
  refine ⟨fun hA ↦ ?_, fun h ↦ h ▸ isMinimalGeneratingSet_irreducibleGenerators hJ⟩
  have hsub : irreducibleGenerators S ⊆ A := irreducibleGenerators_subset_of_closure_eq_top hA.1.2
  by_contra hne
  exact hA.2 (irreducibleGenerators S) (ssubset_of_subset_of_ne hsub (Ne.symm hne))
    (isMinimalGeneratingSet_irreducibleGenerators hJ).1

/-- Every finite nonempty $\mathcal{J}$-trivial semigroup admits a unique minimal generating set. -/
theorem exists_unique_minimalGeneratingSet {S : Type*} [Semigroup S] [Finite S] [Nonempty S]
    (hJ : IsJTrivial S) : ∃! A : Set S, IsMinimalGeneratingSet A :=
  ⟨irreducibleGenerators S, isMinimalGeneratingSet_irreducibleGenerators hJ,
    fun _ hA ↦ (isMinimalGeneratingSet_iff_eq_irreducibleGenerators hJ).mp hA⟩

/-- In any finite $\mathcal{J}$-trivial semigroup `S`, any two minimal generating sets are equal. -/
theorem unique_minimalGeneratingSet {S : Type*} [Semigroup S] [Finite S] (hJ : IsJTrivial S)
    {A B : Set S} (hA : IsMinimalGeneratingSet A) (hB : IsMinimalGeneratingSet B) : A = B := by
  let ⟨x, _⟩ := hA.1.1
  let _ : Nonempty S := ⟨x⟩
  exact ((isMinimalGeneratingSet_iff_eq_irreducibleGenerators hJ).mp hA).trans
    ((isMinimalGeneratingSet_iff_eq_irreducibleGenerators hJ).mp hB).symm

/-- In any finite $\mathcal{J}$-trivial semigroup, every minimal generating finset is a minimum
generating finset. -/
theorem isMinimumGeneratingFinset_of_isMinimalGeneratingSet {S : Type*} [Semigroup S] [Finite S]
    (hJ : IsJTrivial S) {A : Finset S} (hA : IsMinimalGeneratingSet (A : Set S)) :
    IsMinimumGeneratingFinset A := by
  let ⟨x, _⟩ := hA.1.1
  let _ : Nonempty S := ⟨x⟩
  have hEq : (A : Set S) = irreducibleGenerators S :=
    (isMinimalGeneratingSet_iff_eq_irreducibleGenerators hJ).mp hA
  refine ⟨hA.1, fun B hB ↦ Finset.card_le_card ?_⟩
  rw [← Finset.coe_subset, hEq]
  exact irreducibleGenerators_subset_of_closure_eq_top hB.2

/-- In a finite nonempty $\mathcal{J}$-trivial semigroup `S`, `A : Finset S` is a minimum generating
finset if and only if `(A : Set S) = irreducibleGenerators S`. -/
theorem isMinimumGeneratingFinset_iff_coe_eq_irreducibleGenerators {S : Type*} [Semigroup S]
    [Finite S] [Nonempty S] (hJ : IsJTrivial S) {A : Finset S} :
    IsMinimumGeneratingFinset A ↔ (A : Set S) = irreducibleGenerators S := by
  refine ⟨fun hA ↦ ?_, fun hEq ↦ isMinimumGeneratingFinset_of_isMinimalGeneratingSet hJ
    ((isMinimalGeneratingSet_iff_eq_irreducibleGenerators hJ).mpr hEq)⟩
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let I : Finset S := (irreducibleGenerators S).toFinset
  have hI_coe : (I : Set S) = irreducibleGenerators S := Set.coe_toFinset _
  have hsub : I ⊆ A := by
    rw [← Finset.coe_subset, hI_coe]
    exact irreducibleGenerators_subset_of_closure_eq_top hA.1.2
  have hI_gen : IsGeneratingSet (I : Set S) := by
    rw [hI_coe]
    exact (isMinimalGeneratingSet_irreducibleGenerators hJ).1
  have hEq_fin : I = A := Finset.eq_of_subset_of_card_le hsub (hA.2 I hI_gen)
  rw [← hEq_fin, hI_coe]

/-- In a finite nonempty $\mathcal{J}$-trivial semigroup `S`, `semigroupRank S` equals the
cardinality of `irreducibleGenerators S`. -/
theorem semigroupRank_eq_natCard_irreducibleGenerators {S : Type*} [Semigroup S] [Finite S]
    [Nonempty S] (hJ : IsJTrivial S) : semigroupRank S = Nat.card (irreducibleGenerators S) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let I : Finset S := (irreducibleGenerators S).toFinset
  have hI_min : IsMinimumGeneratingFinset I :=
    (isMinimumGeneratingFinset_iff_coe_eq_irreducibleGenerators hJ).mpr (Set.coe_toFinset _)
  rw [← hI_min.card_eq_semigroupRank, ← Set.coe_toFinset (irreducibleGenerators S),
    Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-! ### 4. Rank Strata $G_p$ and $K_p$ and the Ranks of $K_{n-1}$ and $\mathcal{ODCT}_n$ -/

/-- For `1 ≤ n`, the rank of any `α : ODCT n` equals `(odctEval α (chainTop hn) : ℕ)`. -/
theorem coe_odctEval_chainTop {n : ℕ} (hn : 1 ≤ n) (α : ODCT n) :
    (odctEval α (chainTop hn) : ℕ) = odctRank α := by
  have him₁ : Subtype.val '' odctIm α = Set.Icc 1 (odctRank α) := odctIm_val_eq_Icc α
  have him₂ : Subtype.val '' Set.range (odctEval α) =
      Set.Icc (odctEval α (chainBot hn) : ℕ) (odctEval α (chainTop hn) : ℕ) :=
    val_image_range_eq_Icc_of_isContractionMap_of_monotone
      (odctEval_isContraction α) (odctEval_monotone α) hn
  rw [odctEval_chainBot, coe_chainBot, ← odctIm_def, him₁] at him₂
  have h1 : odctRank α ∈ Set.Icc 1 (odctEval α (chainTop hn) : ℕ) :=
    him₂ ▸ ⟨one_le_odctRank hn α, le_rfl⟩
  have h2 : (odctEval α (chainTop hn) : ℕ) ∈ Set.Icc 1 (odctRank α) :=
    him₂.symm ▸ ⟨one_le_val _, le_rfl⟩
  exact le_antisymm h2.2 h1.2

/-- Rank stratum $G_p = \{\alpha \in \mathcal{ODCT}_n \mid |\mathrm{Im}\,\alpha| = p\}$. -/
def odctG (n p : ℕ) : Set (ODCT n) := {α | odctRank α = p}
lemma odctG_def (n p : ℕ) : odctG n p = {α | odctRank α = p} := rfl
@[simp, grind =] theorem mem_odctG_iff {n p : ℕ} {α : ODCT n} :
    α ∈ odctG n p ↔ odctRank α = p := Iff.rfl

/-- Finset version of the rank stratum $G_p$ in `ODCT n`. -/
def odctGFinset (n p : ℕ) : Finset (ODCT n) := Finset.univ.filter fun α ↦ odctRank α = p
lemma odctGFinset_def (n p : ℕ) :
    odctGFinset n p = Finset.univ.filter fun α ↦ odctRank α = p := rfl
@[simp, grind =] theorem mem_odctGFinset_iff {n p : ℕ} {α : ODCT n} :
    α ∈ odctGFinset n p ↔ odctRank α = p := by simp [odctGFinset_def]
@[simp, grind =] theorem coe_odctGFinset (n p : ℕ) :
    (odctGFinset n p : Set (ODCT n)) = odctG n p := by ext α; simp

/-- Ideal stratum $K_p = \{\alpha \in \mathcal{ODCT}_n \mid |\mathrm{Im}\,\alpha| \le p\}$. -/
def odctK (n p : ℕ) : Set (ODCT n) := {α | odctRank α ≤ p}
lemma odctK_def (n p : ℕ) : odctK n p = {α | odctRank α ≤ p} := rfl
@[simp, grind =] theorem mem_odctK_iff {n p : ℕ} {α : ODCT n} :
    α ∈ odctK n p ↔ odctRank α ≤ p := Iff.rfl

/-- Finset version of the ideal stratum $K_p$ in `ODCT n`. -/
def odctKFinset (n p : ℕ) : Finset (ODCT n) := Finset.univ.filter fun α ↦ odctRank α ≤ p
lemma odctKFinset_def (n p : ℕ) :
    odctKFinset n p = Finset.univ.filter fun α ↦ odctRank α ≤ p := rfl
@[simp, grind =] theorem mem_odctKFinset_iff {n p : ℕ} {α : ODCT n} :
    α ∈ odctKFinset n p ↔ odctRank α ≤ p := by simp [odctKFinset_def]
@[simp, grind =] theorem coe_odctKFinset (n p : ℕ) :
    (odctKFinset n p : Set (ODCT n)) = odctK n p := by ext α; simp

/-- Decomposition $K_p = \bigcup_{r \in [1, p]} G_r$ when `1 ≤ n`. -/
theorem odctK_eq_biUnion_odctG {n p : ℕ} (hn : 1 ≤ n) :
    odctK n p = ⋃ r ∈ Set.Icc 1 p, odctG n r := by
  ext α
  simp only [mem_odctK_iff, Set.mem_iUnion, Set.mem_Icc, mem_odctG_iff]
  exact ⟨fun h ↦ ⟨odctRank α, ⟨one_le_odctRank hn α, h⟩, rfl⟩,
    fun ⟨_, ⟨_, hr⟩, hEq⟩ ↦ hEq ▸ hr⟩

/-- Subsemigroup structure on $K_p \subseteq \mathcal{ODCT}_n$. -/
def odctKSubsemigroup (n p : ℕ) : Subsemigroup (ODCT n) where
  carrier := odctK n p
  mul_mem' {α β} hα _ := (odctRank_mul_le_left α β).trans hα
lemma odctKSubsemigroup_def (n p : ℕ) :
    (odctKSubsemigroup n p : Set (ODCT n)) = odctK n p := rfl
@[simp, grind =] theorem mem_odctKSubsemigroup_iff {n p : ℕ} {α : ODCT n} :
    α ∈ odctKSubsemigroup n p ↔ odctRank α ≤ p := Iff.rfl

/-- `Fintype` instance on `odctKSubsemigroup n p`. -/
instance instFintypeOdctKSubsemigroup (n p : ℕ) : Fintype (odctKSubsemigroup n p) :=
  Fintype.ofEquiv (odctKFinset n p)
    ⟨fun x ↦ ⟨x.1, mem_odctKFinset_iff.mp x.2⟩,
      fun y ↦ ⟨y.1, mem_odctKFinset_iff.mpr y.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Every subsemigroup `odctKSubsemigroup n p` is $\mathcal{J}$-trivial. -/
theorem isJTrivial_odctKSubsemigroup (n p : ℕ) : IsJTrivial (odctKSubsemigroup n p) :=
  IsJTrivial.of_injective_mulHom (MulMemClass.subtype (odctKSubsemigroup n p))
    Subtype.val_injective (isJTrivial_odct n)

/-- For `1 ≤ n`, $K_{n-1} = \mathcal{ODCT}_n \setminus \{1\}$. -/
theorem odctK_sub_one_eq_compl_one {n : ℕ} (hn : 1 ≤ n) :
    odctK n (n - 1) = ({1}ᶜ : Set (ODCT n)) := by
  ext α
  simp only [mem_odctK_iff, Set.mem_compl_iff, Set.mem_singleton_iff, odct_eq_one_iff_odctRank_eq]
  have := odctRank_le α
  omega

private lemma exists_adj_eq_of_odctRank_lt {n : ℕ} {α : ODCT n} (hlt : odctRank α < n) :
    ∃ (m : ℕ) (hm1 : 1 ≤ m) (hmn : m + 1 ≤ n),
      odctEval α (mkChain (m + 1) (by omega) hmn) =
        odctEval α (mkChain m hm1 (by omega)) := by
  by_contra hno
  push Not at hno
  have hstrict : StrictMono (odctEval α) := by
    intro x y hxy
    have hxy_val : (x : ℕ) < (y : ℕ) := hxy
    let x1 : Chain n := mkChain ((x : ℕ) + 1) (by omega) (by have := val_le y; omega)
    have hx_mk : mkChain (x : ℕ) (one_le_val x) (by have := val_le y; omega) = x :=
      Subtype.ext rfl
    have hne : odctEval α x1 ≠ odctEval α x := by
      simpa only [hx_mk] using hno (x : ℕ) (one_le_val x) (by have := val_le y; omega)
    have hle1 : odctEval α x ≤ odctEval α x1 :=
      odctEval_monotone α (show (x : ℕ) ≤ (x : ℕ) + 1 by omega)
    have hlt1 : odctEval α x < odctEval α x1 := lt_of_le_of_ne hle1 hne.symm
    exact hlt1.trans_le (odctEval_monotone α (show (x : ℕ) + 1 ≤ (y : ℕ) by omega))
  have hcard : odctRank α = n := by
    rw [odctRank_def, odctImFinset_def, Finset.card_image_of_injective _ hstrict.injective,
      Finset.card_univ, card_chain]
  omega

/-- Upward generation of rank strata: for `1 ≤ p` and `p ≤ n - 2`,
`odctG n p ⊆ Subsemigroup.closure (odctG n (p + 1))`. -/
theorem odctG_subset_closure_succ {n p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ n - 2) :
    odctG n p ⊆ Subsemigroup.closure (odctG n (p + 1)) := by
  have hp_add : p + 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  intro α hα
  rw [mem_odctG_iff] at hα
  obtain ⟨m, hm1, hmn, hmeq⟩ := exists_adj_eq_of_odctRank_lt (α := α) (by omega)
  let u : Chain n := mkChain m hm1 (by omega)
  let u' : Chain n := mkChain (m + 1) (by omega) hmn
  let k : ℕ := (odctEval α u : ℕ)
  have hu'_eq : (odctEval α u' : ℕ) = k := congrArg Subtype.val hmeq
  have hk1 : 1 ≤ k := one_le_val (odctEval α u)
  have hkm : k ≤ m := odctEval_le α u
  have hkp : k ≤ p := hα ▸ mem_odctIm_iff_val_le_odctRank.mp ⟨u, rfl⟩
  let gNat : Chain n → ℕ := fun x ↦
    if (x : ℕ) ≤ m then (odctEval α x : ℕ) else (odctEval α x : ℕ) + 1
  have hg_bounds : ∀ x : Chain n, 1 ≤ gNat x ∧ gNat x ≤ n := fun x ↦ by
    have hx1 := one_le_val (odctEval α x)
    have hxp : (odctEval α x : ℕ) ≤ p := hα ▸ mem_odctIm_iff_val_le_odctRank.mp ⟨x, rfl⟩
    dsimp only [gNat]; split_ifs <;> omega
  let g : Chain n → Chain n := fun x ↦ mkChain (gNat x) (hg_bounds x).1 (hg_bounds x).2
  have hg_CM : IsContractionMap g ∧ Monotone g := by
    rw [isContractionMap_and_monotone_iff_step]
    intro w v hwv
    obtain ⟨hstep1, hstep2⟩ := (isContractionMap_and_monotone_iff_step.mp
      ⟨odctEval_isContraction α, odctEval_monotone α⟩) w v hwv
    simp only [g, gNat, coe_mkChain]
    by_cases hwm : (w : ℕ) < m
    · have hvm : (v : ℕ) ≤ m := by omega
      have hwm' : (w : ℕ) ≤ m := by omega
      simp only [hwm', hvm, ↓reduceIte]; omega
    · by_cases hw_eq : (w : ℕ) = m
      · have hw_u : w = u := Subtype.ext hw_eq
        have hv_u' : v = u' := Subtype.ext (by change (v : ℕ) = m + 1; omega)
        have hvm : ¬ ((v : ℕ) ≤ m) := by omega
        have hwm' : (w : ℕ) ≤ m := by omega
        simp only [hwm', hvm, ↓reduceIte]
        rw [hw_u, hv_u', hu'_eq]
        exact ⟨Nat.le_succ k, le_rfl⟩
      · have hwm' : ¬ ((w : ℕ) ≤ m) := by omega
        have hvm : ¬ ((v : ℕ) ≤ m) := by omega
        simp only [hwm', hvm, ↓reduceIte]; omega
  have hg_D : IsOrderDecreasingMap g := fun x ↦ by
    change gNat x ≤ (x : ℕ)
    dsimp only [gNat]
    split_ifs with hxm
    · exact odctEval_le α x
    · have hu'x : u' ≤ x := show m + 1 ≤ (x : ℕ) by omega
      have hsub := (isContractionMap_and_monotone_iff_le_sub.mp
        ⟨odctEval_isContraction α, odctEval_monotone α⟩ u' x hu'x).2
      have hle_u' : (odctEval α u' : ℕ) ≤ (odctEval α x : ℕ) := odctEval_monotone α hu'x
      change (odctEval α x : ℕ) - (odctEval α u' : ℕ) ≤ (x : ℕ) - (m + 1) at hsub
      omega
  let δ : ODCT n := mkODCT g hg_CM.1 hg_CM.2 hg_D
  have hδ_rank : δ ∈ odctG n (p + 1) := by
    rw [mem_odctG_iff, ← coe_odctEval_chainTop hn1 δ]
    have htop_not : ¬ ((chainTop hn1 : ℕ) ≤ m) := by rw [coe_chainTop]; omega
    simp only [δ, odctEval_mkODCT, g, gNat, coe_mkChain, htop_not, ↓reduceIte,
      coe_odctEval_chainTop hn1 α, hα]
  let rNat : Chain n → ℕ := fun y ↦
    if (y : ℕ) ≤ k then (y : ℕ) else min ((y : ℕ) - 1) (p + 1)
  have hr_bounds : ∀ y : Chain n, 1 ≤ rNat y ∧ rNat y ≤ n := fun y ↦ by
    have := one_le_val y; have := val_le y
    dsimp only [rNat]; split_ifs <;> omega
  let r : Chain n → Chain n := fun y ↦ mkChain (rNat y) (hr_bounds y).1 (hr_bounds y).2
  have hr_CM : IsContractionMap r ∧ Monotone r :=
    isContractionMap_and_monotone_iff_step.mpr fun w v hwv ↦ by
      simp only [r, rNat, coe_mkChain]; split_ifs <;> omega
  have hr_D : IsOrderDecreasingMap r := fun y ↦ by
    change rNat y ≤ (y : ℕ); dsimp only [rNat]; split_ifs <;> omega
  let ρ : ODCT n := mkODCT r hr_CM.1 hr_CM.2 hr_D
  have hρ_rank : ρ ∈ odctG n (p + 1) := by
    rw [mem_odctG_iff, ← coe_odctEval_chainTop hn1 ρ]
    have hn_not_le_k : ¬ (n ≤ k) := by omega
    simp only [ρ, odctEval_mkODCT, r, rNat, coe_mkChain, coe_chainTop, hn_not_le_k, ↓reduceIte]
    omega
  have hmul : δ * ρ = α := odct_ext fun x ↦ Subtype.ext <| by
    simp only [odctEval_mul, δ, ρ, odctEval_mkODCT, g, r, coe_mkChain, rNat, gNat]
    by_cases hxm : (x : ℕ) ≤ m
    · have hfx_k : (odctEval α x : ℕ) ≤ k := odctEval_monotone α (show (x : ℕ) ≤ m from hxm)
      simp only [hxm, ↓reduceIte, hfx_k]
    · have hu'x : u' ≤ x := show m + 1 ≤ (x : ℕ) by omega
      have hfx_ge : k ≤ (odctEval α x : ℕ) := hu'_eq ▸ odctEval_monotone α hu'x
      have hfx_le : (odctEval α x : ℕ) ≤ p := hα ▸ mem_odctIm_iff_val_le_odctRank.mp ⟨x, rfl⟩
      have hnot_k : ¬ ((odctEval α x : ℕ) + 1 ≤ k) := by omega
      simp only [hxm, ↓reduceIte, hnot_k]; omega
  exact hmul ▸ Subsemigroup.mul_mem _ (Subsemigroup.subset_closure hδ_rank)
    (Subsemigroup.subset_closure hρ_rank)

/-- Every rank stratum $G_r$ (`1 ≤ r ≤ n - 1`) is contained in the subsemigroup generated by
$G_{n-1}$. -/
theorem odctG_subset_closure_sub_one {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
    odctG n r ⊆ Subsemigroup.closure (odctG n (n - 1)) := by
  suffices ∀ d : ℕ, ∀ r' : ℕ, 1 ≤ r' → r' ≤ n - 1 → (n - 1) - r' = d →
      odctG n r' ⊆ Subsemigroup.closure (odctG n (n - 1)) from
    this ((n - 1) - r) r hr1 hrn rfl
  intro d
  induction d with
  | zero =>
    intro r' _ hr'n hd
    obtain rfl : r' = n - 1 := by omega
    exact Subsemigroup.subset_closure
  | succ d ih =>
    intro r' hr'1 hr'n hd
    have hstep : odctG n r' ⊆ Subsemigroup.closure (odctG n (r' + 1)) :=
      odctG_subset_closure_succ hr'1 (by omega)
    have hnext : odctG n (r' + 1) ⊆ Subsemigroup.closure (odctG n (n - 1)) :=
      ih (r' + 1) (by omega) (by omega) (by omega)
    exact hstep.trans (Subsemigroup.closure_le.mpr hnext)

/-- Elementary rank-`(n - 1)` generator $\tau_i \in G_{n-1}$ (`1 ≤ i`, `i + 1 ≤ n`) fixing
`1, ..., i` and shifting `x > i` to `x - 1`. -/
def odctTau {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (_hin : i + 1 ≤ n) : ODCT n :=
  mkODCT
    (fun x ↦ mkChain (if (x : ℕ) ≤ i then (x : ℕ) else (x : ℕ) - 1)
      (by have := one_le_val x; split_ifs <;> omega)
      (by have := val_le x; split_ifs <;> omega))
    (isContractionMap_and_monotone_iff_step.mpr fun u v huv ↦ by
      simp only [coe_mkChain]; split_ifs <;> omega).1
    (isContractionMap_and_monotone_iff_step.mpr fun u v huv ↦ by
      simp only [coe_mkChain]; split_ifs <;> omega).2
    (fun x ↦ by
      change (mkChain _ _ _ : ℕ) ≤ (x : ℕ)
      simp only [coe_mkChain]; split_ifs <;> omega)

@[simp, grind =] theorem coe_odctEval_odctTau {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i + 1 ≤ n)
    (x : Chain n) :
    (odctEval (odctTau i hi1 hin) x : ℕ) = if (x : ℕ) ≤ i then (x : ℕ) else (x : ℕ) - 1 := rfl

/-- Each `odctTau i hi1 hin` has rank `n - 1` and thus belongs to `odctG n (n - 1)`. -/
theorem odctTau_mem_odctG {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i + 1 ≤ n) :
    odctTau i hi1 hin ∈ odctG n (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  rw [mem_odctG_iff, ← coe_odctEval_chainTop hn1, coe_odctEval_odctTau, coe_chainTop]
  have : ¬ (n ≤ i) := by omega
  simp only [this, ↓reduceIte]

/-- Distinct indices `1 ≤ i, j ≤ n - 1` determine distinct elements `odctTau`. -/
theorem odctTau_injective {n i j : ℕ} (hi1 : 1 ≤ i) (hin : i + 1 ≤ n) (hj1 : 1 ≤ j)
    (hjn : j + 1 ≤ n) (h : odctTau i hi1 hin = odctTau j hj1 hjn) : i = j := by
  by_contra hne
  let m := min i j
  have hm_eq : m = min i j := rfl
  let x : Chain n := mkChain (m + 1) (by omega) (by omega)
  have hx := congrArg (fun γ : ODCT n ↦ (odctEval γ x : ℕ)) h
  simp only [coe_odctEval_odctTau, x, coe_mkChain] at hx
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hm_i : m = i := Nat.min_eq_left hij.le
    have hnot_i : ¬ (m + 1 ≤ i) := by omega
    have hle_j : m + 1 ≤ j := by omega
    simp only [hnot_i, hle_j, ↓reduceIte] at hx
    omega
  · have hm_j : m = j := Nat.min_eq_right hji.le
    have hle_i : m + 1 ≤ i := by omega
    have hnot_j : ¬ (m + 1 ≤ j) := by omega
    simp only [hle_i, hnot_j, ↓reduceIte] at hx
    omega

/-- For `1 ≤ n`, every element `α ∈ odctG n (n - 1)` is of the form `odctTau i hi1 hin`. -/
theorem exists_odctTau_of_mem_odctG_sub_one {n : ℕ} (hn : 1 ≤ n) {α : ODCT n}
    (hα : α ∈ odctG n (n - 1)) :
    ∃ (i : ℕ) (hi1 : 1 ≤ i) (hin : i + 1 ≤ n), α = odctTau i hi1 hin := by
  rw [mem_odctG_iff] at hα
  have h1_le : 1 ≤ n - 1 := hα ▸ one_le_odctRank hn α
  have hn2 : 2 ≤ n := by omega
  let d : Chain n → ℕ := fun x ↦ (x : ℕ) - (odctEval α x : ℕ)
  have hd_mono : Monotone d := by
    intro x y hxy
    have hxy_val : (x : ℕ) ≤ (y : ℕ) := hxy
    have hsub := (isContractionMap_and_monotone_iff_le_sub.mp
      ⟨odctEval_isContraction α, odctEval_monotone α⟩ x y hxy).2
    have hfx : (odctEval α x : ℕ) ≤ (x : ℕ) := odctEval_le α x
    have hfy : (odctEval α y : ℕ) ≤ (y : ℕ) := odctEval_le α y
    have hfxy : (odctEval α x : ℕ) ≤ (odctEval α y : ℕ) := odctEval_monotone α hxy
    dsimp only [d]; omega
  have hd_bot : d (chainBot hn) = 0 := by simp only [d, odctEval_chainBot, coe_chainBot]
  have hd_top : d (chainTop hn) = 1 := by
    simp only [d, coe_chainTop, coe_odctEval_chainTop hn α, hα]; omega
  let S₀ : Finset (Chain n) := Finset.univ.filter fun x ↦ d x = 0
  have hS₀ : S₀.Nonempty := ⟨chainBot hn, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_bot⟩⟩
  let u : Chain n := S₀.max' hS₀
  have hu_mem : d u = 0 := (Finset.mem_filter.mp (Finset.max'_mem S₀ hS₀)).2
  have hu_ne_top : u ≠ chainTop hn := fun h ↦ by rw [h, hd_top] at hu_mem; omega
  have hi1 : 1 ≤ (u : ℕ) := one_le_val u
  have hin : (u : ℕ) + 1 ≤ n := by
    have := val_le u
    have hne_val : (u : ℕ) ≠ n := fun hv ↦ hu_ne_top (Subtype.ext hv)
    omega
  refine ⟨(u : ℕ), hi1, hin, odct_ext fun x ↦ Subtype.ext ?_⟩
  rw [coe_odctEval_odctTau]
  have hfx_le : (odctEval α x : ℕ) ≤ (x : ℕ) := odctEval_le α x
  have hdx_le : d x ≤ 1 := hd_top ▸ hd_mono (le_chainTop hn x)
  split_ifs with hxu
  · have hdx0 : d x = 0 := Nat.le_zero.mp (hu_mem ▸ hd_mono hxu)
    dsimp only [d] at hdx0; omega
  · have hx_not : x ∉ S₀ := fun hxS ↦ hxu (Finset.le_max' S₀ x hxS)
    have hdx_ne : d x ≠ 0 := fun h0 ↦ hx_not (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h0⟩)
    dsimp only [d] at hdx_le hdx_ne; omega

private noncomputable def finEquivOdctGSubOne {n : ℕ} (hn : 1 ≤ n) :
    Fin (n - 1) ≃ odctG n (n - 1) where
  toFun j := ⟨odctTau (j.1 + 1) (by omega) (by omega), odctTau_mem_odctG _ _ _⟩
  invFun α :=
    let h := exists_odctTau_of_mem_odctG_sub_one hn α.2
    ⟨Classical.choose h - 1, by
      have hi1 := Classical.choose (Classical.choose_spec h)
      have hin := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      omega⟩
  left_inv j := by
    ext
    dsimp only
    set h := exists_odctTau_of_mem_odctG_sub_one hn (odctTau_mem_odctG (j.1 + 1) _ _)
    have hi1 := Classical.choose (Classical.choose_spec h)
    have hin := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
    have hEq := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
    have hij := odctTau_injective (by omega) (by omega) hi1 hin hEq
    omega
  right_inv α := by
    ext1
    dsimp only
    set h := exists_odctTau_of_mem_odctG_sub_one hn α.2
    have hi1 := Classical.choose (Classical.choose_spec h)
    have hin := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
    have hEq := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
    have hsub : Classical.choose h - 1 + 1 = Classical.choose h := by omega
    refine odct_ext fun x ↦ Subtype.ext ?_
    have hL : (odctEval (odctTau (Classical.choose h - 1 + 1) (by omega) (by omega)) x : ℕ) =
        if (x : ℕ) ≤ Classical.choose h - 1 + 1 then (x : ℕ) else (x : ℕ) - 1 :=
      coe_odctEval_odctTau _ _ _ x
    have hR := (congrArg (fun γ ↦ (odctEval γ x : ℕ)) hEq).trans (coe_odctEval_odctTau _ _ _ x)
    rw [hL, hR, hsub]

/-- For `1 ≤ n`, the stratum $G_{n-1}$ of rank-`(n - 1)` elements in `ODCT n` has cardinality
`n - 1`. -/
theorem natCard_odctG_sub_one {n : ℕ} (hn : 1 ≤ n) : Nat.card (odctG n (n - 1)) = n - 1 :=
  (Nat.card_congr (finEquivOdctGSubOne hn).symm).trans (Nat.card_fin (n - 1))

/-- Finset cardinality version: for `1 ≤ n`, `(odctGFinset n (n - 1)).card = n - 1`. -/
theorem card_odctGFinset_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (odctGFinset n (n - 1)).card = n - 1 := by
  rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq, coe_odctGFinset, natCard_odctG_sub_one hn]

/-- Right multiplication by $\tau_{n-1}$ acts as a right identity on $K_{n-1}$ (`2 ≤ n`). -/
theorem mul_odctTau_sub_one_eq_self {n : ℕ} (hn : 2 ≤ n) {α : ODCT n}
    (hα : α ∈ odctK n (n - 1)) :
    α * odctTau (n - 1) (by omega) (by omega) = α :=
  odct_ext fun x ↦ Subtype.ext <| by
    have hle : (odctEval α x : ℕ) ≤ n - 1 :=
      (mem_odctIm_iff_val_le_odctRank.mp ⟨x, rfl⟩).trans hα
    simp only [odctEval_mul, coe_odctEval_odctTau, hle, ↓reduceIte]

/-- For `k + 2 ≤ n`, `odctTau j * odctTau k` has rank strictly less than `n - 1`. -/
theorem odctRank_odctTau_mul_odctTau_lt {n j k : ℕ} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n)
    (hk1 : 1 ≤ k) (hkn : k + 2 ≤ n) :
    odctRank (odctTau j hj1 hjn * odctTau k hk1 (by omega)) < n - 1 := by
  have hn1 : 1 ≤ n := by omega
  rw [← coe_odctEval_chainTop hn1, odctEval_mul, coe_odctEval_odctTau]
  have htop_j : (odctEval (odctTau j hj1 hjn) (chainTop hn1) : ℕ) = n - 1 := by
    rw [coe_odctEval_odctTau, coe_chainTop]
    have : ¬ (n ≤ j) := by omega
    simp only [this, ↓reduceIte]
  rw [htop_j]
  have : ¬ (n - 1 ≤ k) := by omega
  simp only [this, ↓reduceIte]; omega

/-- Factorization rigidity in $K_{n-1}$: if `α, β ∈ odctK n (n - 1)` and `τ ∈ odctG n (n - 1)`
satisfy `α * β = τ`, then `α = τ`. -/
theorem eq_left_of_mul_eq_of_mem_odctG_sub_one {n : ℕ} {α β τ : ODCT n}
    (hα : α ∈ odctK n (n - 1)) (hβ : β ∈ odctK n (n - 1)) (hτ : τ ∈ odctG n (n - 1))
    (hmul : α * β = τ) : α = τ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · exact odct_ext fun x ↦ isEmpty_chain_zero.elim x
  · have hrank_α : odctRank α = n - 1 :=
      le_antisymm hα (hτ ▸ hmul ▸ odctRank_mul_le_left α β)
    have hrank_β : odctRank β = n - 1 :=
      le_antisymm hβ (hτ ▸ hmul ▸ odctRank_mul_le_right α β)
    obtain ⟨j, hj1, hjn, rfl⟩ := exists_odctTau_of_mem_odctG_sub_one hn1 hrank_α
    obtain ⟨k, hk1, hkn, rfl⟩ := exists_odctTau_of_mem_odctG_sub_one hn1 hrank_β
    by_cases hkn2 : k + 2 ≤ n
    · exfalso
      have hlt := odctRank_odctTau_mul_odctTau_lt hj1 hjn hk1 hkn2
      have hEq : odctRank (odctTau j hj1 hjn * odctTau k hk1 hkn) = n - 1 := hmul.symm ▸ hτ
      omega
    · have hk_eq : k = n - 1 := by omega
      subst hk_eq
      exact (mul_odctTau_sub_one_eq_self (by omega) hα).symm.trans hmul

/-- For `1 ≤ n`, the indecomposable elements of `odctKSubsemigroup n (n - 1)` are precisely the
elements of rank `n - 1`. -/
theorem irreducibleGenerators_odctKSubsemigroup_sub_one {n : ℕ} (hn : 1 ≤ n) :
    irreducibleGenerators (odctKSubsemigroup n (n - 1)) =
      {x : odctKSubsemigroup n (n - 1) | x.1 ∈ odctG n (n - 1)} := by
  let S' := odctKSubsemigroup n (n - 1)
  let G' : Set S' := {x : S' | x.1 ∈ odctG n (n - 1)}
  have hcl : Subsemigroup.closure G' = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let C' : Subsemigroup S' := Subsemigroup.closure G'
    let Q : Subsemigroup (ODCT n) :=
      { carrier := {α : ODCT n | ∃ hα : α ∈ odctK n (n - 1), (⟨α, hα⟩ : S') ∈ C'}
        mul_mem' := fun ⟨hα, hαC⟩ ⟨hβ, hβC⟩ ↦ ⟨S'.mul_mem hα hβ, C'.mul_mem hαC hβC⟩ }
    have hle : Subsemigroup.closure (odctG n (n - 1)) ≤ Q :=
      Subsemigroup.closure_le.mpr fun α hα ↦
        ⟨le_of_eq hα, Subsemigroup.subset_closure hα⟩
    have hx_cl : x.1 ∈ Subsemigroup.closure (odctG n (n - 1)) :=
      odctG_subset_closure_sub_one (one_le_odctRank hn x.1) x.2 rfl
    obtain ⟨_, hxC⟩ := hle hx_cl
    exact hxC
  refine Set.Subset.antisymm (irreducibleGenerators_subset_of_closure_eq_top hcl) (fun t ht ↦ ?_)
  rw [mem_irreducibleGenerators_iff]
  intro ht_cl
  let P : Subsemigroup S' :=
    { carrier := ({t}ᶜ : Set S')
      mul_mem' := fun {x y} hx hy hxy ↦
        hx (Subtype.ext (eq_left_of_mul_eq_of_mem_odctG_sub_one x.2 y.2 ht
          (congrArg Subtype.val hxy))) }
  exact (Subsemigroup.closure_le.mpr (le_refl ({t}ᶜ : Set S')) ht_cl : t ∈ P) rfl

/-- When `2 ≤ n`, `odctKSubsemigroup n (n - 1)` is nonempty. -/
theorem nonempty_odctKSubsemigroup_sub_one {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (odctKSubsemigroup n (n - 1)) :=
  ⟨⟨odctTau 1 le_rfl hn, le_of_eq (odctTau_mem_odctG 1 le_rfl hn)⟩⟩

/-- When `2 ≤ n`, `odctKSubsemigroup n (n - 1)` is a finitely generated semigroup. -/
theorem isFinitelyGeneratedSemigroup_odctKSubsemigroup_sub_one {n : ℕ} (hn : 2 ≤ n) :
    IsFinitelyGeneratedSemigroup (odctKSubsemigroup n (n - 1)) := by
  let _ : Nonempty (odctKSubsemigroup n (n - 1)) := nonempty_odctKSubsemigroup_sub_one hn
  exact isFinitelyGeneratedSemigroup_of_finite (odctKSubsemigroup n (n - 1))

/-- For every `n : ℕ`, `ODCT n` is a finitely generated semigroup. -/
theorem isFinitelyGeneratedSemigroup_odct (n : ℕ) :
    IsFinitelyGeneratedSemigroup (ODCT n) :=
  isFinitelyGeneratedSemigroup_of_finite (ODCT n)

/-- When `2 ≤ n`, the stratum `{x ∈ K_{n-1} | x ∈ G_{n-1}}` is the unique minimal generating set of
`odctKSubsemigroup n (n - 1)`. -/
theorem isMinimalGeneratingSet_odctG_in_odctKSubsemigroup {n : ℕ} (hn : 2 ≤ n) :
    IsMinimalGeneratingSet {x : odctKSubsemigroup n (n - 1) | x.1 ∈ odctG n (n - 1)} := by
  let _ : Nonempty (odctKSubsemigroup n (n - 1)) := nonempty_odctKSubsemigroup_sub_one hn
  rw [← irreducibleGenerators_odctKSubsemigroup_sub_one (by omega)]
  exact isMinimalGeneratingSet_irreducibleGenerators (isJTrivial_odctKSubsemigroup n (n - 1))

/-- For `2 ≤ n`, the semigroup rank of $K_{n-1} = \mathcal{ODCT}_n \setminus \{1\}$ equals
`n - 1`. -/
theorem semigroupRank_odctKSubsemigroup_sub_one {n : ℕ} (hn : 2 ≤ n) :
    semigroupRank (odctKSubsemigroup n (n - 1)) = n - 1 := by
  let _ : Nonempty (odctKSubsemigroup n (n - 1)) := nonempty_odctKSubsemigroup_sub_one hn
  rw [semigroupRank_eq_natCard_irreducibleGenerators (isJTrivial_odctKSubsemigroup n (n - 1)),
    irreducibleGenerators_odctKSubsemigroup_sub_one (by omega)]
  let e : {x : odctKSubsemigroup n (n - 1) | x.1 ∈ odctG n (n - 1)} ≃ odctG n (n - 1) :=
    ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun y ↦ ⟨⟨y.1, le_of_eq y.2⟩, y.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (Nat.card_congr e).trans (natCard_odctG_sub_one (by omega))

/-- For `1 ≤ n`, the indecomposable elements of `ODCT n` are precisely `{1} ∪ odctG n (n - 1)`. -/
theorem irreducibleGenerators_odct {n : ℕ} (hn : 1 ≤ n) :
    irreducibleGenerators (ODCT n) = {1} ∪ odctG n (n - 1) := by
  have hcl : Subsemigroup.closure ({1} ∪ odctG n (n - 1)) = ⊤ := by
    rw [eq_top_iff]
    intro α _
    by_cases hα1 : α = 1
    · exact Subsemigroup.subset_closure (Or.inl hα1)
    · have hαK : α ∈ odctK n (n - 1) := by rw [odctK_sub_one_eq_compl_one hn]; exact hα1
      have hsub : Subsemigroup.closure (odctG n (n - 1)) ≤
          Subsemigroup.closure ({1} ∪ odctG n (n - 1)) :=
        Subsemigroup.closure_mono Set.subset_union_right
      exact hsub (odctG_subset_closure_sub_one (one_le_odctRank hn α) hαK rfl)
  refine Set.Subset.antisymm (irreducibleGenerators_subset_of_closure_eq_top hcl) (fun τ hτ ↦ ?_)
  rw [mem_irreducibleGenerators_iff]
  rcases hτ with rfl | hτG
  · intro h1_cl
    have hsub : ({1}ᶜ : Set (ODCT n)) ⊆ odctKSubsemigroup n (n - 1) := by
      rw [odctKSubsemigroup_def, odctK_sub_one_eq_compl_one hn]
    have h1_mem : (1 : ODCT n) ∈ odctKSubsemigroup n (n - 1) :=
      Subsemigroup.closure_le.mpr hsub h1_cl
    rw [mem_odctKSubsemigroup_iff, odctRank_one] at h1_mem
    omega
  · intro hτ_cl
    let P : Subsemigroup (ODCT n) :=
      { carrier := ({τ}ᶜ : Set (ODCT n))
        mul_mem' := fun {α β} hα hβ hmul ↦ by
          by_cases hα1 : α = 1
          · exact hβ (by simpa only [hα1, one_mul] using hmul)
          · by_cases hβ1 : β = 1
            · exact hα (by simpa only [hβ1, mul_one] using hmul)
            · have hαK : α ∈ odctK n (n - 1) := by rw [odctK_sub_one_eq_compl_one hn]; exact hα1
              have hβK : β ∈ odctK n (n - 1) := by rw [odctK_sub_one_eq_compl_one hn]; exact hβ1
              exact hα (eq_left_of_mul_eq_of_mem_odctG_sub_one hαK hβK hτG hmul) }
    exact (Subsemigroup.closure_le.mpr (le_refl ({τ}ᶜ : Set (ODCT n))) hτ_cl : τ ∈ P) rfl

/-- For `1 ≤ n`, `{1} ∪ odctG n (n - 1)` is the unique minimal generating set of `ODCT n`. -/
theorem isMinimalGeneratingSet_one_union_odctG_sub_one {n : ℕ} (hn : 1 ≤ n) :
    IsMinimalGeneratingSet ({1} ∪ odctG n (n - 1)) := by
  rw [← irreducibleGenerators_odct hn]
  exact isMinimalGeneratingSet_irreducibleGenerators (isJTrivial_odct n)

/-- For `1 ≤ n`, `insert 1 (odctGFinset n (n - 1))` is the unique minimum generating finset of
`ODCT n`. -/
theorem isMinimumGeneratingFinset_insert_one_odctGFinset_sub_one {n : ℕ} (hn : 1 ≤ n) :
    IsMinimumGeneratingFinset (insert (1 : ODCT n) (odctGFinset n (n - 1))) := by
  classical
  rw [isMinimumGeneratingFinset_iff_coe_eq_irreducibleGenerators (isJTrivial_odct n),
    Finset.coe_insert, coe_odctGFinset, irreducibleGenerators_odct hn, Set.singleton_union]

/-- For every `1 ≤ n`, the semigroup rank of $\mathcal{ODCT}_n$ equals `n`. -/
theorem semigroupRank_odct {n : ℕ} (hn : 1 ≤ n) : semigroupRank (ODCT n) = n := by
  classical
  have hmin := isMinimumGeneratingFinset_insert_one_odctGFinset_sub_one hn
  rw [← hmin.card_eq_semigroupRank]
  have hnot_mem : (1 : ODCT n) ∉ odctGFinset n (n - 1) := by
    rw [mem_odctGFinset_iff, odctRank_one]; omega
  rw [Finset.card_insert_of_notMem hnot_mem, card_odctGFinset_sub_one hn]
  omega

/-- For `2 ≤ n`, `semigroupRank (ODCT n) = semigroupRank (odctKSubsemigroup n (n - 1)) + 1`. -/
theorem semigroupRank_odct_eq_rank_odctKSubsemigroup_add_one {n : ℕ} (hn : 2 ≤ n) :
    semigroupRank (ODCT n) = semigroupRank (odctKSubsemigroup n (n - 1)) + 1 := by
  rw [semigroupRank_odct (by omega), semigroupRank_odctKSubsemigroup_sub_one hn]
  omega

/-- For `2 ≤ n`, `ODCT n` is nontrivial. -/
theorem nontrivial_odct_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nontrivial (ODCT n) := by
  refine ⟨⟨1, odctBot (by omega), fun h ↦ ?_⟩⟩
  have hrank := congrArg odctRank h
  have hbot_rank : odctRank (odctBot (n := n) (by omega)) = 1 := by
    rw [← coe_odctEval_chainTop (by omega), odctEval_odctBot, coe_chainBot]
  rw [odctRank_one, hbot_rank] at hrank
  omega

/-- Non-degenerate intended-domain witness on `ODCT 4` jointly verifying nontriviality,
$\mathcal{J}$-triviality, right adequacy, failure of left adequacy,
`semigroupRank (odctKSubsemigroup 4 3) = 3`, and `semigroupRank (ODCT 4) = 4`. -/
theorem odct_dim_four_summary :
    Nontrivial (ODCT 4) ∧
      IsJTrivial (ODCT 4) ∧
      IsRightAdequate (ODCT 4) ∧
      ¬ IsLeftAdequate (ODCT 4) ∧
      semigroupRank (odctKSubsemigroup 4 3) = 3 ∧
      semigroupRank (ODCT 4) = 4 :=
  ⟨nontrivial_odct_of_two_le (by omega), isJTrivial_odct 4, isRightAdequate_odct 4,
    not_isLeftAdequate_odct_of_three_le (by omega),
    semigroupRank_odctKSubsemigroup_sub_one (by omega), semigroupRank_odct (by omega)⟩

end Papers.arxiv_2204_07427
